import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part13

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd2_comb_man3_full_surf_simplices_and_int_edge_deg : ∀ (M F : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ),
      IsLocalCombMan3 M K₀ →
      Set.InjOn K₀.geomMap K₀.carrier →
      (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ ↔ K₀.geomMap '' simplexCarrier K₀.n s ⊆ F) →
      IsOrientedTriSurf2 (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) →
      annSurfCarrier (S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))) = F →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) →
      (∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
            0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                              (K₀.pos τ.2.2 - K₀.pos τ.1)) →
      (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      Function.Injective K₀.pos ∧
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) ∧
      (∀ s ∈ combManSimps K₀, s ⊆ V_S₀ → ∃ τ ∈ S₀, s ⊆ dTriFinset τ) ∧
      (∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂) ∧
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
        ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2) :=
by
  intro M F K₀ V_S₀ S₀ sideOfSimp hLoc hInjGeom hVS0_full hOri hCar hSimp3 hCoOri hSide_val hSide_mono
  rcases hLoc with ⟨_, hTetsMapNodup, hVertInTet, hTetDetPos, _, hFaceDeg, hEdgeLink, _, _, _⟩
  have hTetsNodup : K₀.tets.Nodup := List.Nodup.of_map tetFinset hTetsMapNodup
  have hTetInj : ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun t₁ ht₁ t₂ ht₂ hEq => (List.nodup_map_iff_inj_on hTetsNodup).mp hTetsMapNodup t₁ ht₁ t₂ ht₂ hEq
  have hDetDeg : ∀ u v w : R3,
      det3Vec 0 v w = 0 ∧ det3Vec u 0 w = 0 ∧ det3Vec u v 0 = 0 ∧
      det3Vec u u w = 0 ∧ det3Vec u v u = 0 ∧ det3Vec u v v = 0 := by
    intro u v w
    unfold det3Vec
    simp only [PiLp.zero_apply]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hDetOdd : ∀ A B C W : R3,
      det3Vec (B - A) (W - A) (C - A) + det3Vec (C - A) (W - A) (B - A) = 0 ∧
      det3Vec (B - A) (W - A) (C - A) + det3Vec (A - B) (W - B) (C - B) = 0 ∧
      det3Vec (B - A) (W - A) (C - A) + det3Vec (B - C) (W - C) (A - C) = 0 := by
    intro A B C W
    unfold det3Vec
    simp only [PiLp.sub_apply]
    exact ⟨by ring, by ring, by ring⟩
  have hTetCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    rintro ⟨a, b, c, d⟩ ht
    have hpos : 0 < det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) :=
      hTetDetPos (a, b, c, d) ht
    have hab : a ≠ b := by
      intro h; subst b
      rw [sub_self, (hDetDeg 0 (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a)).1] at hpos; linarith
    have hac : a ≠ c := by
      intro h; subst c
      rw [sub_self, (hDetDeg (K₀.pos b - K₀.pos a) 0 (K₀.pos d - K₀.pos a)).2.1] at hpos; linarith
    have had : a ≠ d := by
      intro h; subst d
      rw [sub_self, (hDetDeg (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) 0).2.2.1] at hpos; linarith
    have hbc : b ≠ c := by
      intro h; subst c
      rw [(hDetDeg (K₀.pos b - K₀.pos a) 0 (K₀.pos d - K₀.pos a)).2.2.2.1] at hpos; linarith
    have hbd : b ≠ d := by
      intro h; subst d
      rw [(hDetDeg (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) 0).2.2.2.2.1] at hpos; linarith
    have hcd : c ≠ d := by
      intro h; subst d
      rw [(hDetDeg (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) 0).2.2.2.2.2] at hpos; linarith
    change ({a, b, c, d} : Finset (Fin K₀.n)).card = 4
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]
  have hMemCombSimps : ∀ s : Finset (Fin K₀.n),
      K₀.isSimplexOf s ↔ s ∈ combManSimps K₀ := by
    intro s
    simp only [CombMan3.isSimplexOf, combManSimps, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨hne, t, ht, hsub⟩ => ⟨t, ht, hne, hsub⟩,
           fun ⟨t, ht, hne, hsub⟩ => ⟨hne, t, ht, hsub⟩⟩
  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin K₀.n)}, s₁ ⊆ s₂ →
      ∀ {w : Fin K₀.n → ℝ}, w ∈ simplexCarrier K₀.n s₁ → w ∈ simplexCarrier K₀.n s₂ :=
    fun hsub _ hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hsub his))⟩
  have hSingleSimp : ∀ (s : Finset (Fin K₀.n)) (u : Fin K₀.n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ simplexCarrier K₀.n s := by
    intro s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = u
      · subst h; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single u
        (fun b _ hb => Pi.single_eq_of_ne hb 1)
        (fun hnu => False.elim (hnu (Finset.mem_univ u))),
        Pi.single_eq_same]
    · intro i hi
      refine Pi.single_eq_of_ne ?_ 1
      intro h; subst h; exact hi hu
  have hSingleGeom : ∀ u : Fin K₀.n, K₀.geomMap (Pi.single u (1 : ℝ)) = K₀.pos u := by
    intro u
    unfold CombMan3.geomMap
    rw [Finset.sum_eq_single u
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun hnu => False.elim (hnu (Finset.mem_univ u))),
      Pi.single_eq_same, one_smul]
  have hGeomAdd : ∀ w₁ w₂ : Fin K₀.n → ℝ, ∀ a b : ℝ,
      K₀.geomMap (a • w₁ + b • w₂) = a • K₀.geomMap w₁ + b • K₀.geomMap w₂ := by
    intro w₁ w₂ a b
    unfold CombMan3.geomMap
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have hSimpConv : ∀ (s : Finset (Fin K₀.n)) {w₁ w₂ : Fin K₀.n → ℝ} {a b : ℝ},
      w₁ ∈ simplexCarrier K₀.n s → w₂ ∈ simplexCarrier K₀.n s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • w₁ + b • w₂ ∈ simplexCarrier K₀.n s := by
    intro s w₁ w₂ a b hw₁ hw₂ ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_,
      fun i hi => by simp [hw₁.2.2 i hi, hw₂.2.2 i hi]⟩
    calc ∑ i : Fin K₀.n, (a * w₁ i + b * w₂ i)
        = a * (∑ i : Fin K₀.n, w₁ i) + b * (∑ i : Fin K₀.n, w₂ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hw₁.2.1, hw₂.2.1]
      _ = 1 := by linarith
  have hInjPos : Function.Injective K₀.pos := by
    intro v₁ v₂ hEq
    obtain ⟨t₁, ht₁, hv₁⟩ := hVertInTet v₁
    obtain ⟨t₂, ht₂, hv₂⟩ := hVertInTet v₂
    have hc₁ : Pi.single v₁ (1 : ℝ) ∈ K₀.carrier := ⟨t₁, ht₁, hSingleSimp _ v₁ hv₁⟩
    have hc₂ : Pi.single v₂ (1 : ℝ) ∈ K₀.carrier := ⟨t₂, ht₂, hSingleSimp _ v₂ hv₂⟩
    have hGeomEq : K₀.geomMap (Pi.single v₁ (1 : ℝ)) = K₀.geomMap (Pi.single v₂ (1 : ℝ)) := by
      rw [hSingleGeom, hSingleGeom, hEq]
    have hPiEq := hInjGeom hc₁ hc₂ hGeomEq
    by_contra hne
    have hEval := congr_fun hPiEq v₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hEval
    norm_num at hEval
  have hSubS0 : ∀ s ∈ combManSimps K₀, s ⊆ V_S₀ → ∃ τ ∈ S₀, s ⊆ dTriFinset τ := by
    intro s hs hs_sub
    obtain ⟨hs_ne, t_s, ht_s, hs_tet⟩ := (hMemCombSimps s).mpr hs
    have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
    have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hc_pos
    let w_s : Fin K₀.n → ℝ := simpBarycenter K₀.n s
    have hw_s_simp : w_s ∈ simplexCarrier K₀.n s := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [w_s, simpBarycenter]
        split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hc_pos)
        · exact le_rfl
      · dsimp only [w_s, simpBarycenter]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel hc_ne]
      · intro i hi
        simp [w_s, simpBarycenter, hi]
    have hw_s_car : w_s ∈ K₀.carrier := ⟨t_s, ht_s, hSimpMono hs_tet hw_s_simp⟩
    have hy_F : K₀.geomMap w_s ∈ F :=
      ((hVS0_full s hs).mp hs_sub) ⟨w_s, hw_s_simp, rfl⟩
    rw [← hCar] at hy_F
    rcases hy_F with ⟨t_geom, ht_geom, hy_hull⟩
    rcases List.mem_map.mp ht_geom with ⟨τ, hτ, rfl⟩
    let C_τ : Set R3 := K₀.geomMap '' simplexCarrier K₀.n (dTriFinset τ)
    have hConv_C : Convex ℝ C_τ := by
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
      exact ⟨a • w₁ + b • w₂, hSimpConv (dTriFinset τ) hw₁ hw₂ ha hb hab,
        hGeomAdd w₁ w₂ a b⟩
    have hVerts_C : ({K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2} : Set R3) ⊆ C_τ := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨Pi.single τ.1 1, hSingleSimp _ _ (by simp [dTriFinset]), hSingleGeom τ.1⟩
      · exact ⟨Pi.single τ.2.1 1, hSingleSimp _ _ (by simp [dTriFinset]), hSingleGeom τ.2.1⟩
      · exact ⟨Pi.single τ.2.2 1, hSingleSimp _ _ (by simp [dTriFinset]), hSingleGeom τ.2.2⟩
    rcases convexHull_min hVerts_C hConv_C hy_hull with ⟨w_τ, hw_τ_simp, hw_τ_geom⟩
    obtain ⟨t₀, ht₀, hτ_tet, _, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
    have hw_τ_car : w_τ ∈ K₀.carrier := ⟨t₀, ht₀, hSimpMono hτ_tet hw_τ_simp⟩
    have hw_eq : w_τ = w_s := hInjGeom hw_τ_car hw_s_car hw_τ_geom
    refine ⟨τ, hτ, ?_⟩
    intro u hu
    by_contra hu_not
    have h0 : w_τ u = 0 := hw_τ_simp.2.2 u hu_not
    have hpos_u : 0 < w_s u := by
      simp only [w_s, simpBarycenter, hu, ↓reduceIte]
      exact div_pos one_pos hc_pos
    rw [hw_eq] at h0
    linarith
  let gTri : Fin K₀.n × Fin K₀.n × Fin K₀.n → AnnTri3 :=
    fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2)
  let triEdges₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n → List (Fin K₀.n × Fin K₀.n) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  let triEdgesG : Fin K₀.n × Fin K₀.n × Fin K₀.n → List (R3 × R3) :=
    fun τ => [(K₀.pos τ.1, K₀.pos τ.2.1), (K₀.pos τ.2.1, K₀.pos τ.2.2),
              (K₀.pos τ.2.2, K₀.pos τ.1)]
  have hDTriDistinct : ∀ τ ∈ S₀,
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧ (dTriFinset τ).card = 3 := by
    rintro ⟨a, b, c⟩ hτ
    have hNotCol : ¬ Collinear ℝ ({K₀.pos a, K₀.pos b, K₀.pos c} : Set R3) :=
      hOri.2.2.1 (gTri (a, b, c)) (List.mem_map.mpr ⟨(a, b, c), hτ, rfl⟩)
    have hab : a ≠ b := by
      intro h; subst h
      exact hNotCol (by convert collinear_pair ℝ (K₀.pos a) (K₀.pos c) using 1; ext z; simp)
    have hac : a ≠ c := by
      intro h; subst h
      exact hNotCol (by convert collinear_pair ℝ (K₀.pos a) (K₀.pos b) using 1; ext z; simp; tauto)
    have hbc : b ≠ c := by
      intro h; subst h
      exact hNotCol (by convert collinear_pair ℝ (K₀.pos a) (K₀.pos b) using 1; ext z; simp)
    refine ⟨hab, hac, hbc, ?_⟩
    change ({a, b, c} : Finset (Fin K₀.n)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]),
        Finset.card_singleton]
  have hDTriProps : ∀ τ ∈ S₀,
      dTriFinset τ ∈ combManSimps K₀ ∧ (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ V_S₀ := by
    intro τ hτ
    have hc3 : (dTriFinset τ).card = 3 := (hDTriDistinct τ hτ).2.2.2
    have hne : (dTriFinset τ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀, hSub_t, _, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
    have hSimp : K₀.isSimplexOf (dTriFinset τ) := ⟨hne, t₀, ht₀, hSub_t⟩
    exact ⟨(hMemCombSimps _).mp hSimp, hc3, (hSimp3 _ hc3 hSimp).mpr ⟨τ, hτ, rfl⟩⟩
  have hDisjEdges : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, τ₁ ≠ τ₂ →
      List.Disjoint (triEdgesG τ₁) (triEdgesG τ₂) := by
    have hFlat : annDirEdges (S₀.map gTri) = S₀.flatMap triEdgesG := by
      unfold annDirEdges
      rw [List.flatMap_map]
    have hNodupFlat : (S₀.flatMap triEdgesG).Nodup := hFlat ▸ hOri.2.1
    have hpw := (List.nodup_flatMap.mp hNodupFlat).2
    have : Std.Symm (Function.onFun List.Disjoint triEdgesG) :=
      ⟨fun _ _ hd => List.Disjoint.symm hd⟩
    exact hpw.forall
  have hFaceAtMost2 : ∀ (f : Finset (Fin K₀.n)), f.card = 3 → K₀.isSimplexOf f →
      ∀ t₁ ∈ K₀.tets, ∀ t₂ ∈ K₀.tets, ∀ t₃ ∈ K₀.tets,
        f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ → f ⊆ tetFinset t₃ →
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ → False := by
    intro f hf3 hfSimp t₁ ht₁ t₂ ht₂ t₃ ht₃ hs₁ hs₂ hs₃ hne12 hne13 hne23
    let L_f := K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))
    have hLen : L_f.length = 1 ∨ L_f.length = 2 := hFaceDeg f hf3 hfSimp
    have hCardLf : L_f.toFinset.card = L_f.length :=
      List.toFinset_card_of_nodup (hTetsNodup.filter _)
    have hSub3 : ({t₁, t₂, t₃} : Finset _) ⊆ L_f.toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨ht₁, hs₁⟩
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact ⟨ht₂, hs₂⟩
        · rw [Finset.mem_singleton.mp hx3]; exact ⟨ht₃, hs₃⟩
    have hCard3 : ({t₁, t₂, t₃} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]),
          Finset.card_singleton]
    have hLe := Finset.card_le_card hSub3
    omega
  have hInjDTri : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂ := by
    rintro ⟨a, b, c⟩ hτ₁ ⟨a', b', c'⟩ hτ₂ hEqSet
    obtain ⟨hab, hac, hbc, hf3⟩ := hDTriDistinct (a, b, c) hτ₁
    obtain ⟨hab', hac', hbc', _⟩ := hDTriDistinct (a', b', c') hτ₂
    let f : Finset (Fin K₀.n) := dTriFinset (a, b, c)
    obtain ⟨t_p, ht_p, hf_tp, hSide_tp, hOut_tp⟩ := hCoOri (a, b, c) hτ₁ 1 (Or.inl rfl)
    obtain ⟨t_m, ht_m, hf_tm, hSide_tm, _⟩ := hCoOri (a, b, c) hτ₁ (-1) (Or.inr rfl)
    obtain ⟨t'_p, ht'_p, hf_t'p_raw, hSide_t'p, hOut_t'p_raw⟩ :=
      hCoOri (a', b', c') hτ₂ 1 (Or.inl rfl)
    have hf_t'p : f ⊆ tetFinset t'_p := by simpa only [f, hEqSet] using hf_t'p_raw
    have hne_pm : t_p ≠ t_m := by
      intro h; subst h; linarith
    have hne_p'm : t'_p ≠ t_m := by
      intro h; subst h; linarith
    have ht_eq : t'_p = t_p := by
      by_contra hne_p'p
      have hfSimp : K₀.isSimplexOf f := ⟨⟨a, by simp [f, dTriFinset]⟩, t_p, ht_p, hf_tp⟩
      exact hFaceAtMost2 f hf3 hfSimp t'_p ht'_p t_p ht_p t_m ht_m
        hf_t'p hf_tp hf_tm hne_p'p hne_p'm hne_pm
    subst ht_eq
    have hSdiffCard : (tetFinset t'_p \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_tp, hTetCard4 t'_p ht'_p, hf3]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t'_p \ f).card)
    have hw' : w ∈ tetFinset t'_p \ dTriFinset (a', b', c') := by
      simpa only [f, hEqSet] using hw
    have hD1 : 0 < det3Vec (K₀.pos b - K₀.pos a) (K₀.pos w - K₀.pos a) (K₀.pos c - K₀.pos a) := by
      have h := (hOut_tp w hw).2; linarith
    have hD2 : 0 < det3Vec (K₀.pos b' - K₀.pos a') (K₀.pos w - K₀.pos a')
        (K₀.pos c' - K₀.pos a') := by
      have h := (hOut_t'p_raw w hw').2; linarith
    have ha'_mem : a' = a ∨ a' = b ∨ a' = c := by
      have hm : a' ∈ dTriFinset (a, b, c) := hEqSet ▸ (by simp [dTriFinset])
      simpa [dTriFinset] using hm
    have hb'_mem : b' = a ∨ b' = b ∨ b' = c := by
      have hm : b' ∈ dTriFinset (a, b, c) := hEqSet ▸ (by simp [dTriFinset])
      simpa [dTriFinset] using hm
    have hc'_mem : c' = a ∨ c' = b ∨ c' = c := by
      have hm : c' ∈ dTriFinset (a, b, c) := hEqSet ▸ (by simp [dTriFinset])
      simpa [dTriFinset] using hm
    rcases ha'_mem with ha' | ha' | ha' <;> subst a' <;>
    rcases hb'_mem with hb' | hb' | hb' <;> subst b' <;>
    rcases hc'_mem with hc' | hc' | hc' <;> subst c' <;>
    try contradiction
    · rfl
    · exfalso; linarith [(hDetOdd (K₀.pos a) (K₀.pos b) (K₀.pos c) (K₀.pos w)).1]
    · exfalso; linarith [(hDetOdd (K₀.pos a) (K₀.pos b) (K₀.pos c) (K₀.pos w)).2.1]
    · exfalso
      have hne_τ : (a, b, c) ≠ (b, c, a) := fun h => hab (Prod.mk.inj h).1
      exact hDisjEdges (a, b, c) hτ₁ (b, c, a) hτ₂ hne_τ
        (show (K₀.pos a, K₀.pos b) ∈ triEdgesG (a, b, c) by simp [triEdgesG])
        (show (K₀.pos a, K₀.pos b) ∈ triEdgesG (b, c, a) by simp [triEdgesG])
    · exfalso
      have hne_τ : (a, b, c) ≠ (c, a, b) := fun h => hac (Prod.mk.inj h).1
      exact hDisjEdges (a, b, c) hτ₁ (c, a, b) hτ₂ hne_τ
        (show (K₀.pos a, K₀.pos b) ∈ triEdgesG (a, b, c) by simp [triEdgesG])
        (show (K₀.pos a, K₀.pos b) ∈ triEdgesG (c, a, b) by simp [triEdgesG])
    · exfalso; linarith [(hDetOdd (K₀.pos a) (K₀.pos b) (K₀.pos c) (K₀.pos w)).2.2]
  have hEdgeBounds : ∀ e : Finset (Fin K₀.n), e.card = 2 →
      (∃ τ₀ ∈ S₀, e ⊆ dTriFinset τ₀) →
      1 ≤ ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card ∧
      ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card ≤ 2 := by
    intro e he_card ⟨τ₀, hτ₀, he_τ₀⟩
    let T_e := S₀.toFinset.filter (fun τ => e ⊆ dTriFinset τ)
    let F_e := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)
    have hBij : T_e.card = F_e.card := by
      refine Finset.card_bij (fun τ _ => dTriFinset τ) ?_ ?_ ?_
      · intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, he_sub⟩
        obtain ⟨hIn, hc3, hSub⟩ := hDTriProps τ (List.mem_toFinset.mp hτ_mem)
        exact Finset.mem_filter.mpr ⟨hIn, hc3, hSub, he_sub⟩
      · intro τ₁ hτ₁ τ₂ hτ₂ hEq
        exact hInjDTri τ₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₁).1)
          τ₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₂).1) hEq
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hf_in, hc3, hSub, he_sub⟩
        obtain ⟨τ, hτ, rfl⟩ := (hSimp3 f hc3 ((hMemCombSimps f).mpr hf_in)).mp hSub
        exact ⟨τ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, he_sub⟩, rfl⟩
    rw [← hBij]
    have hGe1 : 1 ≤ T_e.card :=
      Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ₀, he_τ₀⟩⟩
    rcases Finset.card_eq_two.mp he_card with ⟨v₁, v₂, hv12, rfl⟩
    have hEdgeInTri : ∀ τ : Fin K₀.n × Fin K₀.n × Fin K₀.n,
        ({v₁, v₂} : Finset (Fin K₀.n)) ⊆ dTriFinset τ →
        (v₁, v₂) ∈ triEdges₀ τ ∨ (v₂, v₁) ∈ triEdges₀ τ := by
      rintro ⟨x, y, z⟩ hsub
      have hv1 : v₁ = x ∨ v₁ = y ∨ v₁ = z := by
        simpa [dTriFinset] using hsub (by simp)
      have hv2 : v₂ = x ∨ v₂ = y ∨ v₂ = z := by
        simpa [dTriFinset] using hsub (by simp)
      rcases hv1 with rfl | rfl | rfl <;>
      rcases hv2 with rfl | rfl | rfl <;>
      try { exact absurd rfl hv12 } <;>
      simp [triEdges₀]
    let dirOf : Fin K₀.n × Fin K₀.n × Fin K₀.n → Bool :=
      fun τ => decide ((v₁, v₂) ∈ triEdges₀ τ)
    have hToG : ∀ {u₁ u₂ : Fin K₀.n} {τ : Fin K₀.n × Fin K₀.n × Fin K₀.n},
        (u₁, u₂) ∈ triEdges₀ τ → (K₀.pos u₁, K₀.pos u₂) ∈ triEdgesG τ := by
      rintro u₁ u₂ ⟨x, y, z⟩ hm
      simp only [triEdges₀, triEdgesG, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h | h <;>
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
    have hInjDir : Set.InjOn dirOf (↑T_e : Set _) := by
      intro τ₁ hτ₁ τ₂ hτ₂ hEqDir
      by_contra hne
      rcases Finset.mem_filter.mp hτ₁ with ⟨hτ₁_mem, hsub₁⟩
      rcases Finset.mem_filter.mp hτ₂ with ⟨hτ₂_mem, hsub₂⟩
      have hd := hDisjEdges τ₁ (List.mem_toFinset.mp hτ₁_mem)
        τ₂ (List.mem_toFinset.mp hτ₂_mem) hne
      by_cases h1 : (v₁, v₂) ∈ triEdges₀ τ₁
      · have h2 : (v₁, v₂) ∈ triEdges₀ τ₂ := by
          dsimp only [dirOf] at hEqDir
          rwa [decide_eq_true h1, eq_comm, decide_eq_true_eq] at hEqDir
        exact hd (hToG h1) (hToG h2)
      · have h2 : (v₁, v₂) ∉ triEdges₀ τ₂ := by
          dsimp only [dirOf] at hEqDir
          rw [decide_eq_false h1, eq_comm, decide_eq_false_iff_not] at hEqDir
          exact hEqDir
        have h1' : (v₂, v₁) ∈ triEdges₀ τ₁ := (hEdgeInTri τ₁ hsub₁).resolve_left h1
        have h2' : (v₂, v₁) ∈ triEdges₀ τ₂ := (hEdgeInTri τ₂ hsub₂).resolve_left h2
        exact hd (hToG h1') (hToG h2')
    have hLe2 : T_e.card ≤ 2 := by
      have hle : T_e.card ≤ (Finset.univ : Finset Bool).card :=
        Finset.card_le_card_of_injOn dirOf (fun _ _ => Finset.mem_univ _) hInjDir
      simpa using hle
    exact ⟨hGe1, hLe2⟩
  have hNo4 : ∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3 := by
    intro σ hσ hσ_sub
    obtain ⟨_, t_star, ht_star, hσ_tet⟩ := (hMemCombSimps σ).mpr hσ
    have hle4 : σ.card ≤ 4 := by
      calc σ.card ≤ (tetFinset t_star).card := Finset.card_le_card hσ_tet
        _ = 4 := hTetCard4 t_star ht_star
    by_contra hgt3
    have hcard4 : σ.card = 4 := by omega
    have hσ_eq : σ = tetFinset t_star :=
      Finset.eq_of_subset_of_card_le hσ_tet (by rw [hTetCard4 t_star ht_star, hcard4])
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
    let f := σ.erase v₀
    have hf3 : f.card = 3 := by rw [Finset.card_erase_of_mem hv₀, hcard4]
    have hf_sub_tet : f ⊆ tetFinset t_star :=
      hσ_eq ▸ Finset.erase_subset v₀ σ
    have hfSimp : K₀.isSimplexOf f :=
      ⟨Finset.card_pos.mp (by omega), t_star, ht_star, hf_sub_tet⟩
    have hf_VS0 : f ⊆ V_S₀ := Finset.Subset.trans (Finset.erase_subset v₀ σ) hσ_sub
    obtain ⟨τ, hτ, hτ_eq⟩ := (hSimp3 f hf3 hfSimp).mp hf_VS0
    obtain ⟨t_p, ht_p, hf_tp_raw, hSide_tp, hOut_tp_raw⟩ := hCoOri τ hτ 1 (Or.inl rfl)
    obtain ⟨t_m, ht_m, hf_tm_raw, hSide_tm, hOut_tm_raw⟩ := hCoOri τ hτ (-1) (Or.inr rfl)
    have hf_tp : f ⊆ tetFinset t_p := hτ_eq ▸ hf_tp_raw
    have hf_tm : f ⊆ tetFinset t_m := hτ_eq ▸ hf_tm_raw
    have hv₀_VS0 : v₀ ∈ V_S₀ := hσ_sub hv₀
    have hv₀_sdiff : v₀ ∈ tetFinset t_star \ dTriFinset τ := by
      rw [hτ_eq, ← hσ_eq, Finset.mem_sdiff]
      exact ⟨hv₀, Finset.notMem_erase v₀ σ⟩
    have hne_sp : t_star ≠ t_p := by
      intro h; subst h; exact (hOut_tp_raw v₀ hv₀_sdiff).1 hv₀_VS0
    have hne_sm : t_star ≠ t_m := by
      intro h; subst h; exact (hOut_tm_raw v₀ hv₀_sdiff).1 hv₀_VS0
    have hne_pm : t_p ≠ t_m := by
      intro h; subst h; linarith
    exact hFaceAtMost2 f hf3 hfSimp t_star ht_star t_p ht_p t_m ht_m
      hf_sub_tet hf_tp hf_tm hne_sp hne_sm hne_pm
  have hEdgeNe1 : ∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
      (¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
      ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card ≠ 1 := by
    intro e he he_sub he_card hNoBdry hCard1
    have heSimp : K₀.isSimplexOf e := (hMemCombSimps e).mpr he
    obtain ⟨v_e, hv_e⟩ := heSimp.1
    let F_e := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)
    let T_tets := K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))
    let lkEdges := T_tets.map (fun t => tetFinset t \ e)
    let E_set := lkEdges.toFinset
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkDegList : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
      (hEdgeLink e he_card heSimp).2.2 hNoBdry
    have hLkNodup : lkEdges.Nodup := by
      refine (List.nodup_map_iff_inj_on (hTetsNodup.filter _)).mpr ?_
      intro t₁ ht₁ t₂ ht₂ hEqSdiff
      rcases List.mem_filter.mp ht₁ with ⟨ht₁_in, he_t₁_dec⟩
      rcases List.mem_filter.mp ht₂ with ⟨ht₂_in, he_t₂_dec⟩
      have he_t₁ : e ⊆ tetFinset t₁ := of_decide_eq_true he_t₁_dec
      have he_t₂ : e ⊆ tetFinset t₂ := of_decide_eq_true he_t₂_dec
      have hEqTet : tetFinset t₁ = tetFinset t₂ := by
        rw [← Finset.union_sdiff_of_subset he_t₁, hEqSdiff, Finset.union_sdiff_of_subset he_t₂]
      exact hTetInj t₁ ht₁_in t₂ ht₂_in hEqTet
    have hLkDeg : ∀ u ∈ lkVerts, (E_set.filter (fun s => u ∈ s)).card = 2 := by
      intro u hu
      have hFilterEq : (lkEdges.filter (fun s => decide (u ∈ s))).toFinset =
          E_set.filter (fun s => u ∈ s) := by
        ext s
        simp only [E_set, List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
      rw [← hFilterEq, List.toFinset_card_of_nodup (hLkNodup.filter _)]
      exact hLkDegList u hu
    have hLkNotInE : ∀ u ∈ lkVerts, u ∉ e := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
      rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
      exact (Finset.mem_sdiff.mp hus).2
    have hSurfLkCard1 : (lkVerts ∩ V_S₀).card = 1 := by
      have hBij : (lkVerts ∩ V_S₀).card = F_e.card := by
        refine Finset.card_bij (fun u _ => insert u e) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_inter.mp hu with ⟨hu_lk, hu_VS0⟩
          rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs, hus⟩
          rcases List.mem_map.mp hs with ⟨t, ht_T, rfl⟩
          rcases List.mem_filter.mp ht_T with ⟨ht_in, he_t_dec⟩
          have he_t : e ⊆ tetFinset t := of_decide_eq_true he_t_dec
          rcases Finset.mem_sdiff.mp hus with ⟨hu_t, hu_ne⟩
          have hIns_in : insert u e ∈ combManSimps K₀ :=
            (hMemCombSimps (insert u e)).mp ⟨Finset.insert_nonempty u e, t, ht_in,
              Finset.insert_subset_iff.mpr ⟨hu_t, he_t⟩⟩
          exact Finset.mem_filter.mpr ⟨hIns_in,
            by rw [Finset.card_insert_of_notMem hu_ne, he_card],
            Finset.insert_subset_iff.mpr ⟨hu_VS0, he_sub⟩,
            Finset.subset_insert u e⟩
        · intro u₁ hu₁ u₂ _ hEqIns
          have hu₁_ne : u₁ ∉ e := hLkNotInE u₁ (Finset.mem_inter.mp hu₁).1
          have hm : u₁ ∈ insert u₂ e := hEqIns ▸ Finset.mem_insert_self u₁ e
          rcases Finset.mem_insert.mp hm with hEq | hInE
          · exact hEq
          · exact False.elim (hu₁_ne hInE)
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hf_in, hf3, hf_VS0, he_f⟩
          obtain ⟨_, t, ht_in, hf_t⟩ := (hMemCombSimps f).mpr hf_in
          have he_t : e ⊆ tetFinset t := Finset.Subset.trans he_f hf_t
          have hc1 : (f \ e).card = 1 := by
            rw [Finset.card_sdiff_of_subset he_f, hf3, he_card]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
          have hu_fe : u ∈ f \ e := hu_eq ▸ Finset.mem_singleton_self u
          rcases Finset.mem_sdiff.mp hu_fe with ⟨hu_f, hu_ne⟩
          have ht_T : t ∈ T_tets :=
            List.mem_filter.mpr ⟨ht_in, decide_eq_true he_t⟩
          have hs_lk : tetFinset t \ e ∈ lkEdges :=
            List.mem_map.mpr ⟨t, ht_T, rfl⟩
          have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            tetFinset t \ e, hs_lk, Finset.mem_sdiff.mpr ⟨hf_t hu_f, hu_ne⟩⟩
          refine ⟨u, Finset.mem_inter.mpr ⟨hu_lk, hf_VS0 hu_f⟩, ?_⟩
          calc insert u e = {u} ∪ e := by ext x; simp
            _ = (f \ e) ∪ e := by rw [hu_eq]
            _ = f := Finset.sdiff_union_of_subset he_f
      rw [hBij]
      exact hCard1
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hSurfLkCard1
    have hw₀_mem : w₀ ∈ lkVerts ∩ V_S₀ := hw₀_eq ▸ Finset.mem_singleton_self w₀
    rcases Finset.mem_inter.mp hw₀_mem with ⟨hw₀_lk, hw₀_VS0⟩
    have hw₀_ne : w₀ ∉ e := hLkNotInE w₀ hw₀_lk
    have hUniqueVS0 : ∀ u ∈ lkVerts, u ∈ V_S₀ → u = w₀ := by
      intro u hu_lk hu_VS0
      have hm : u ∈ ({w₀} : Finset _) := hw₀_eq ▸ Finset.mem_inter.mpr ⟨hu_lk, hu_VS0⟩
      exact Finset.mem_singleton.mp hm
    let f₀ := insert w₀ e
    have hf₀3 : f₀.card = 3 := by rw [Finset.card_insert_of_notMem hw₀_ne, he_card]
    have hf₀Simp : K₀.isSimplexOf f₀ := by
      rcases (Finset.mem_filter.mp hw₀_lk).2 with ⟨s, hs, hws⟩
      rcases List.mem_map.mp hs with ⟨t, ht_T, rfl⟩
      rcases List.mem_filter.mp ht_T with ⟨ht_in, he_t_dec⟩
      exact ⟨Finset.insert_nonempty w₀ e, t, ht_in,
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hws).1, of_decide_eq_true he_t_dec⟩⟩
    have hf₀_VS0 : f₀ ⊆ V_S₀ := Finset.insert_subset_iff.mpr ⟨hw₀_VS0, he_sub⟩
    obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := (hSimp3 f₀ hf₀3 hf₀Simp).mp hf₀_VS0
    obtain ⟨t_p, ht_p, hf₀_tp_raw, hSide_tp, hOut_tp_raw⟩ := hCoOri τ₀ hτ₀ 1 (Or.inl rfl)
    obtain ⟨t_m, ht_m, hf₀_tm_raw, hSide_tm, hOut_tm_raw⟩ := hCoOri τ₀ hτ₀ (-1) (Or.inr rfl)
    have hf₀_tp : f₀ ⊆ tetFinset t_p := hτ₀_eq ▸ hf₀_tp_raw
    have hf₀_tm : f₀ ⊆ tetFinset t_m := hτ₀_eq ▸ hf₀_tm_raw
    have he_tp : e ⊆ tetFinset t_p := Finset.Subset.trans (Finset.subset_insert w₀ e) hf₀_tp
    have he_tm : e ⊆ tetFinset t_m := Finset.Subset.trans (Finset.subset_insert w₀ e) hf₀_tm
    let s_p := tetFinset t_p \ e
    let s_m := tetFinset t_m \ e
    have hs_p_lk : s_p ∈ lkEdges :=
      List.mem_map.mpr ⟨t_p, List.mem_filter.mpr ⟨ht_p, decide_eq_true he_tp⟩, rfl⟩
    have hs_m_lk : s_m ∈ lkEdges :=
      List.mem_map.mpr ⟨t_m, List.mem_filter.mpr ⟨ht_m, decide_eq_true he_tm⟩, rfl⟩
    have hw₀_sp : w₀ ∈ s_p :=
      Finset.mem_sdiff.mpr ⟨hf₀_tp (Finset.mem_insert_self w₀ e), hw₀_ne⟩
    have hw₀_sm : w₀ ∈ s_m :=
      Finset.mem_sdiff.mpr ⟨hf₀_tm (Finset.mem_insert_self w₀ e), hw₀_ne⟩
    have hs_pm_ne : s_p ≠ s_m := by
      intro hEqS
      dsimp only [s_p, s_m] at hEqS
      have hEqTet : tetFinset t_p = tetFinset t_m := by
        rw [← Finset.union_sdiff_of_subset he_tp, hEqS, Finset.union_sdiff_of_subset he_tm]
      rw [hEqTet] at hSide_tp
      linarith
    have hFilterW0 : E_set.filter (fun s => w₀ ∈ s) = {s_p, s_m} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_p_lk, hw₀_sp⟩
        · rw [Finset.mem_singleton.mp hxm]
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_m_lk, hw₀_sm⟩
      · rw [hLkDeg w₀ hw₀_lk, Finset.card_pair hs_pm_ne]
    have hc_up : (tetFinset t_p \ f₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf₀_tp, hTetCard4 t_p ht_p, hf₀3]
    obtain ⟨u_p, hu_p_eq⟩ := Finset.card_eq_one.mp hc_up
    have hu_p_mem : u_p ∈ tetFinset t_p \ f₀ := hu_p_eq ▸ Finset.mem_singleton_self u_p
    rcases Finset.mem_sdiff.mp hu_p_mem with ⟨hu_p_tp, hu_p_nf₀⟩
    have hu_p_notVS0 : u_p ∉ V_S₀ :=
      (hOut_tp_raw u_p (by simpa only [hτ₀_eq] using hu_p_mem)).1
    have hu_p_ne_e : u_p ∉ e := fun h => hu_p_nf₀ (Finset.mem_insert_of_mem h)
    have hs_p_pair : s_p = {w₀, u_p} := by
      ext x
      simp only [s_p, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx_tp, hx_ne⟩
        by_cases hxw : x = w₀
        · exact Or.inl hxw
        · right
          have hx_sdiff : x ∈ tetFinset t_p \ f₀ :=
            Finset.mem_sdiff.mpr ⟨hx_tp, fun hxf₀ => by
              rcases Finset.mem_insert.mp hxf₀ with hxw' | hxe
              · exact hxw hxw'
              · exact hx_ne hxe⟩
          exact Finset.mem_singleton.mp (hu_p_eq ▸ hx_sdiff)
      · rintro (hx | hx) <;> subst x
        · exact ⟨hf₀_tp (Finset.mem_insert_self w₀ e), hw₀_ne⟩
        · exact ⟨hu_p_tp, hu_p_ne_e⟩
    have hu_p_lk : u_p ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u_p,
      s_p, hs_p_lk, hs_p_pair ▸ by simp⟩
    have hu_p_side : sideOfSimp (insert u_p e) = 1 := by
      have h1 : insert u_p e ∈ combManSimps K₀ :=
        (hMemCombSimps _).mp ⟨Finset.insert_nonempty u_p e, t_p, ht_p,
          Finset.insert_subset_iff.mpr ⟨hu_p_tp, he_tp⟩⟩
      have h2 : tetFinset t_p ∈ combManSimps K₀ :=
        (hMemCombSimps _).mp ⟨Finset.card_pos.mp (by rw [hTetCard4 t_p ht_p]; omega),
          t_p, ht_p, Finset.Subset.rfl⟩
      rw [hSide_mono (insert u_p e) h1 (tetFinset t_p) h2
        (Finset.insert_subset_iff.mpr ⟨hu_p_tp, he_tp⟩)
        ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, he_sub hv_e⟩⟩
        (fun hsub => hu_p_notVS0 (hsub (Finset.mem_insert_self u_p e)))]
      exact hSide_tp
    have hc_um : (tetFinset t_m \ f₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf₀_tm, hTetCard4 t_m ht_m, hf₀3]
    obtain ⟨u_m, hu_m_eq⟩ := Finset.card_eq_one.mp hc_um
    have hu_m_mem : u_m ∈ tetFinset t_m \ f₀ := hu_m_eq ▸ Finset.mem_singleton_self u_m
    rcases Finset.mem_sdiff.mp hu_m_mem with ⟨hu_m_tm, hu_m_nf₀⟩
    have hu_m_notVS0 : u_m ∉ V_S₀ :=
      (hOut_tm_raw u_m (by simpa only [hτ₀_eq] using hu_m_mem)).1
    have hu_m_ne_e : u_m ∉ e := fun h => hu_m_nf₀ (Finset.mem_insert_of_mem h)
    have hs_m_pair : s_m = {w₀, u_m} := by
      ext x
      simp only [s_m, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx_tm, hx_ne⟩
        by_cases hxw : x = w₀
        · exact Or.inl hxw
        · right
          have hx_sdiff : x ∈ tetFinset t_m \ f₀ :=
            Finset.mem_sdiff.mpr ⟨hx_tm, fun hxf₀ => by
              rcases Finset.mem_insert.mp hxf₀ with hxw' | hxe
              · exact hxw hxw'
              · exact hx_ne hxe⟩
          exact Finset.mem_singleton.mp (hu_m_eq ▸ hx_sdiff)
      · rintro (hx | hx) <;> subst x
        · exact ⟨hf₀_tm (Finset.mem_insert_self w₀ e), hw₀_ne⟩
        · exact ⟨hu_m_tm, hu_m_ne_e⟩
    have hu_m_side : sideOfSimp (insert u_m e) = -1 := by
      have h1 : insert u_m e ∈ combManSimps K₀ :=
        (hMemCombSimps _).mp ⟨Finset.insert_nonempty u_m e, t_m, ht_m,
          Finset.insert_subset_iff.mpr ⟨hu_m_tm, he_tm⟩⟩
      have h2 : tetFinset t_m ∈ combManSimps K₀ :=
        (hMemCombSimps _).mp ⟨Finset.card_pos.mp (by rw [hTetCard4 t_m ht_m]; omega),
          t_m, ht_m, Finset.Subset.rfl⟩
      rw [hSide_mono (insert u_m e) h1 (tetFinset t_m) h2
        (Finset.insert_subset_iff.mpr ⟨hu_m_tm, he_tm⟩)
        ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, he_sub hv_e⟩⟩
        (fun hsub => hu_m_notVS0 (hsub (Finset.mem_insert_self u_m e)))]
      exact hSide_tm
    let V_p : Finset (Fin K₀.n) :=
      @Finset.filter (Fin K₀.n) (fun u => u ∉ V_S₀ ∧ sideOfSimp (insert u e) = 1)
        (Classical.decPred _) lkVerts
    have hMemVp : ∀ u : Fin K₀.n,
        u ∈ V_p ↔ u ∈ lkVerts ∧ u ∉ V_S₀ ∧ sideOfSimp (insert u e) = 1 := by
      intro u
      exact @Finset.mem_filter _ _ (Classical.decPred _) lkVerts u
    let S_sum : ℕ := ∑ s ∈ E_set, (s ∩ V_p).card
    have hCount1 : S_sum = 2 * V_p.card := by
      dsimp only [S_sum]
      have h1 : ∀ s : Finset (Fin K₀.n),
          (s ∩ V_p).card = ∑ u ∈ V_p, (if u ∈ s then 1 else 0) := by
        intro s
        rw [show s ∩ V_p = V_p.filter (fun u => u ∈ s) by
          ext u; simp [Finset.mem_inter, Finset.mem_filter, and_comm]]
        exact Finset.card_filter (· ∈ s) V_p
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ u ∈ V_p, (∑ s ∈ E_set, if u ∈ s then 1 else 0) = 2 := by
        intro u hu
        rw [← Finset.card_filter (fun s => u ∈ s) E_set]
        exact hLkDeg u ((hMemVp u).mp hu).1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hSpVp : (s_p ∩ V_p).card = 1 := by
      have hEq : s_p ∩ V_p = {u_p} := by
        ext x
        rw [hs_p_pair, Finset.mem_inter, hMemVp, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, _, hx_notVS0, _⟩ <;> subst x
          · exact False.elim (hx_notVS0 hw₀_VS0)
          · rfl
        · intro hx; subst x
          exact ⟨Or.inr rfl, hu_p_lk, hu_p_notVS0, hu_p_side⟩
      rw [hEq, Finset.card_singleton]
    have hSmVp : (s_m ∩ V_p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [hs_m_pair, Finset.mem_inter, hMemVp, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨hx | hx, _, hx_notVS0, hx_side⟩ <;> subst x
      · exact hx_notVS0 hw₀_VS0
      · linarith [hu_m_side]
    have hEvenOther : ∀ s ∈ E_set.filter (fun s => w₀ ∉ s), 2 ∣ (s ∩ V_p).card := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_E, hw₀_ns⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hs_E) with ⟨t, ht_T, rfl⟩
      rcases List.mem_filter.mp ht_T with ⟨ht_in, he_t_dec⟩
      have he_t : e ⊆ tetFinset t := of_decide_eq_true he_t_dec
      have hs_lk : tetFinset t \ e ∈ lkEdges := List.mem_map.mpr ⟨t, ht_T, rfl⟩
      have hc2 : (tetFinset t \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he_t, hTetCard4 t ht_in, he_card]
      obtain ⟨u₁, u₂, hu12, hs_eq⟩ := Finset.card_eq_two.mp hc2
      have hu₁_s : u₁ ∈ tetFinset t \ e := hs_eq ▸ by simp
      have hu₂_s : u₂ ∈ tetFinset t \ e := hs_eq ▸ by simp
      have hu₁_t : u₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hu₁_s).1
      have hu₂_t : u₂ ∈ tetFinset t := (Finset.mem_sdiff.mp hu₂_s).1
      have hu₁_lk : u₁ ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, tetFinset t \ e, hs_lk, hu₁_s⟩
      have hu₂_lk : u₂ ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, tetFinset t \ e, hs_lk, hu₂_s⟩
      have hu₁_notVS0 : u₁ ∉ V_S₀ := fun h => hw₀_ns (hUniqueVS0 u₁ hu₁_lk h ▸ hu₁_s)
      have hu₂_notVS0 : u₂ ∉ V_S₀ := fun h => hw₀_ns (hUniqueVS0 u₂ hu₂_lk h ▸ hu₂_s)
      have htet_in : tetFinset t ∈ combManSimps K₀ :=
        (hMemCombSimps _).mp ⟨Finset.card_pos.mp (by rw [hTetCard4 t ht_in]; omega),
          t, ht_in, Finset.Subset.rfl⟩
      have htet_side : sideOfSimp (tetFinset t) = 1 ∨ sideOfSimp (tetFinset t) = -1 :=
        hSide_val (tetFinset t) htet_in
          ⟨v_e, Finset.mem_inter.mpr ⟨he_t hv_e, he_sub hv_e⟩⟩
          (fun hsub => hu₁_notVS0 (hsub hu₁_t))
      have hu₁_side : sideOfSimp (insert u₁ e) = sideOfSimp (tetFinset t) :=
        hSide_mono (insert u₁ e)
          ((hMemCombSimps _).mp ⟨Finset.insert_nonempty u₁ e, t, ht_in,
            Finset.insert_subset_iff.mpr ⟨hu₁_t, he_t⟩⟩)
          (tetFinset t) htet_in
          (Finset.insert_subset_iff.mpr ⟨hu₁_t, he_t⟩)
          ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, he_sub hv_e⟩⟩
          (fun hsub => hu₁_notVS0 (hsub (Finset.mem_insert_self u₁ e)))
      have hu₂_side : sideOfSimp (insert u₂ e) = sideOfSimp (tetFinset t) :=
        hSide_mono (insert u₂ e)
          ((hMemCombSimps _).mp ⟨Finset.insert_nonempty u₂ e, t, ht_in,
            Finset.insert_subset_iff.mpr ⟨hu₂_t, he_t⟩⟩)
          (tetFinset t) htet_in
          (Finset.insert_subset_iff.mpr ⟨hu₂_t, he_t⟩)
          ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, he_sub hv_e⟩⟩
          (fun hsub => hu₂_notVS0 (hsub (Finset.mem_insert_self u₂ e)))
      rcases htet_side with hOne | hNegOne
      · have hInterEq : (tetFinset t \ e) ∩ V_p = tetFinset t \ e := by
          refine Finset.inter_eq_left.mpr ?_
          rw [hs_eq]
          intro x hx
          rw [hMemVp]
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact ⟨hu₁_lk, hu₁_notVS0, hu₁_side.trans hOne⟩
          · rw [Finset.mem_singleton.mp hx2]
            exact ⟨hu₂_lk, hu₂_notVS0, hu₂_side.trans hOne⟩
        rw [hInterEq, hc2]
      · have hInterEmpty : (tetFinset t \ e) ∩ V_p = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hx_s, hx_Vp⟩
          have hx_side : sideOfSimp (insert x e) = 1 := ((hMemVp x).mp hx_Vp).2.2
          rw [hs_eq] at hx_s
          rcases Finset.mem_insert.mp hx_s with rfl | hx2
          · linarith [hu₁_side, hNegOne]
          · rw [Finset.mem_singleton.mp hx2] at hx_side
            linarith [hu₂_side, hNegOne]
        rw [hInterEmpty, Finset.card_empty]
        exact dvd_zero 2
    have hSplit := (Finset.sum_filter_add_sum_filter_not E_set (fun s => w₀ ∈ s)
      (fun s => (s ∩ V_p).card)).symm
    change S_sum = _ at hSplit
    rw [hFilterW0, Finset.sum_pair hs_pm_ne, hSpVp, hSmVp] at hSplit
    obtain ⟨m, hm⟩ := Finset.dvd_sum hEvenOther
    omega
  refine ⟨hInjPos, hNo4, hSubS0, hInjDTri, ?_⟩
  intro e he he_sub he_card hNoBdry
  obtain ⟨τ₀, hτ₀, he_τ₀⟩ := hSubS0 e he he_sub
  obtain ⟨hGe1, hLe2⟩ := hEdgeBounds e he_card ⟨τ₀, hτ₀, he_τ₀⟩
  have hNe1 := hEdgeNe1 e he he_sub he_card hNoBdry
  omega


theorem sd2_collar_rim_bdry_of_core_slit : ∀ (hTK : PAOrientedToolkitProp)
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
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ),
      Continuous h_tilde →
      Function.Injective h_tilde →
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3) ∧
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) ∧
      (∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ) ∧
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2))) ∧
      (∀ v ∈ V_S₀,
        let V_Γ := Finset.univ.filter
          (fun u => u ≠ v ∧ ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ ∧ u ∈ V_S₀);
        let E_Γ := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ v ∈ f);
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
            (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
            (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 0))) :=
by
  intro hTK hCutPlanes
    h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12
    hBundle
  let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
  let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
  let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
  let S_geom : List AnnTri3 := S₀.map (fun τ => (K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2))
  rcases hBundle with
    ⟨hc_shell, _, hη₀_pos, _, _, _, _, _, hLoc_K0, hInj_K0, hImg_K0, _,
     hOldBdry_K0, _, _, _, _, _, hVS0_mem, hVS0_bdry, hVS0_full, hOri_S0, hCar_S0, _,
     hSimp3_S0, hCoOri_uniq, hSide_val, hSide_mono, _, _, _, _, _, _,
     hBounds_Psi, hZero_Psi, _, hCol_inv_W, _, hCol_Psi, _, _, _, _,
     hPart_core, _, hCell_props, _⟩
  have hc_shell_pos : 0 < c_shell := by linarith [hc_shell.1]
  have hr₀_pos : 0 < r₀ := by linarith
  have hℓb_pos : 0 < ℓ_b := lt_trans hℓa_pos hℓab
  have hℓb_lt_ℓ2 : ℓ_b < ℓ₂ := lt_trans hℓb1 hℓ12
  have hCont_Φ : ∀ i : Fin 3, Continuous (fun z => Φ_step z i) := fun i => (hGPA_Φ i).1
  have hSingleSimp : ∀ (s : Finset (Fin K₀.n)) (u : Fin K₀.n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ simplexCarrier K₀.n s := by
    intro s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = u
      · subst h; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single u
        (fun b _ hb => Pi.single_eq_of_ne hb 1)
        (fun hnu => False.elim (hnu (Finset.mem_univ u))),
        Pi.single_eq_same]
    · intro i hi
      refine Pi.single_eq_of_ne ?_ 1
      intro h; subst h; exact hi hu
  have hSingleGeom : ∀ u : Fin K₀.n, K₀.geomMap (Pi.single u (1 : ℝ)) = K₀.pos u := by
    intro u
    unfold CombMan3.geomMap
    rw [Finset.sum_eq_single u
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun hnu => False.elim (hnu (Finset.mem_univ u))),
      Pi.single_eq_same, one_smul]
  have hGeomAdd : ∀ w₁ w₂ : Fin K₀.n → ℝ, ∀ a b : ℝ,
      K₀.geomMap (a • w₁ + b • w₂) = a • K₀.geomMap w₁ + b • K₀.geomMap w₂ := by
    intro w₁ w₂ a b
    unfold CombMan3.geomMap
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have hSimpConv : ∀ (s : Finset (Fin K₀.n)) {w₁ w₂ : Fin K₀.n → ℝ} {a b : ℝ},
      w₁ ∈ simplexCarrier K₀.n s → w₂ ∈ simplexCarrier K₀.n s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • w₁ + b • w₂ ∈ simplexCarrier K₀.n s := by
    intro s w₁ w₂ a b hw₁ hw₂ ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_,
      fun i hi => by simp [hw₁.2.2 i hi, hw₂.2.2 i hi]⟩
    calc ∑ i : Fin K₀.n, (a * w₁ i + b * w₂ i)
        = a * (∑ i : Fin K₀.n, w₁ i) + b * (∑ i : Fin K₀.n, w₂ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hw₁.2.1, hw₂.2.1]
      _ = 1 := by linarith
  have hCoOri : ∀ τ ∈ S₀, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn ∧
        ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀ ∧
          0 < sgn * det3Vec (K₀.pos τ.2.1 - K₀.pos τ.1) (K₀.pos w - K₀.pos τ.1)
                            (K₀.pos τ.2.2 - K₀.pos τ.1) := by
    intro τ hτ sgn hsgn
    obtain ⟨t₀, ht₀, _⟩ := hCoOri_uniq τ hτ sgn hsgn
    exact ⟨t₀, ht₀⟩
  have hSub_SW : annSurfCarrier S_geom ⊆ W_core := by
    rintro y ⟨t, ht, hy⟩
    rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
    obtain ⟨t_pos, ht_pos, hSub_t, _, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
    let C_pos : Set R3 := K₀.geomMap '' simplexCarrier K₀.n (tetFinset t_pos)
    have hConv_C : Convex ℝ C_pos := by
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
      exact ⟨a • w₁ + b • w₂, hSimpConv (tetFinset t_pos) hw₁ hw₂ ha hb hab,
        hGeomAdd w₁ w₂ a b⟩
    have hVerts_C : ({K₀.pos τ.1, K₀.pos τ.2.1, K₀.pos τ.2.2} : Set R3) ⊆ C_pos := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨Pi.single τ.1 1, hSingleSimp _ _ (hSub_t (by simp [dTriFinset])), hSingleGeom τ.1⟩
      · exact ⟨Pi.single τ.2.1 1, hSingleSimp _ _ (hSub_t (by simp [dTriFinset])), hSingleGeom τ.2.1⟩
      · exact ⟨Pi.single τ.2.2 1, hSingleSimp _ _ (hSub_t (by simp [dTriFinset])), hSingleGeom τ.2.2⟩
    have hyC : y ∈ C_pos := convexHull_min hVerts_C hConv_C hy
    rcases hyC with ⟨w, hw, rfl⟩
    have hImg_W : K₀.geomMap '' K₀.carrier = W_core := hImg_K0
    rw [← hImg_W]
    exact ⟨w, ⟨t_pos, ht_pos, hw⟩, rfl⟩
  have hCar_F : annSurfCarrier S_geom = F_core := hCar_S0
  have hCol_fwd : ∀ y ∈ annSurfCarrier S_geom, ℓ_b ≤ |Φ_step y 0| →
      |Φ_step y 0| ≤ ℓ₂ ∧
      max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r₀ ∧
      h_tilde (Φ_step y) = y := by
    intro y hyS hℓb
    have hyF : y ∈ F_core := by rwa [← hCar_F]
    have hyW : y ∈ W_core := hSub_SW hyS
    have hle2 : |Φ_step y 0| ≤ ℓ₂ := hyW.2.1
    have hrad : |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| ≤ c_shell := hyW.2.2
    have hinv : h_tilde (Φ_step y) = y := hCol_inv_W y hyW hℓb
    have hPsi0 : Ψ_K y = 0 := (hZero_Psi y hyW).mpr hyF
    have hFormula := (hCol_Psi (Φ_step y) hℓb hle2 hrad).2.2
    rw [hinv, hPsi0] at hFormula
    have hf2_nn : 0 ≤ f₂_fn y := (hBounds_Psi y hyW).1
    have h2η_pos : 0 < 2 * η₀ := by linarith
    have hdiv_nn : 0 ≤ |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) :=
      div_nonneg (abs_nonneg _) (le_of_lt h2η_pos)
    have hdiv_le : |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) ≤ 0 := by
      by_contra hgt
      have hpos : 0 < |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) :=
        not_le.mp hgt
      have hmin1 : 0 < min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y)
          (|max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀)) :=
        lt_min (by linarith) hpos
      have hmin2 : 0 < min (1 : ℝ) (min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn y)
          (|max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀))) :=
        lt_min (by norm_num) hmin1
      linarith [hFormula]
    have hdiv_zero : |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| / (2 * η₀) = 0 :=
      le_antisymm hdiv_le hdiv_nn
    have habs_zero : |max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) - r₀| = 0 := by
      rcases div_eq_zero_iff.mp hdiv_zero with h1 | h2
      · exact h1
      · linarith
    exact ⟨hle2, by linarith [abs_eq_zero.mp habs_zero], hinv⟩
  have hCol_bwd : ∀ x : R3, |x 0| = ℓ₂ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      h_tilde x ∈ annSurfCarrier S_geom ∧ Φ_step (h_tilde x) = x := by
    intro x hx0 hxm
    have hrad0 : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| = 0 := by rw [hxm, sub_self, abs_zero]
    obtain ⟨hxW, hΦx, hPsix⟩ := hCol_Psi x (by linarith) (by linarith) (by linarith)
    rw [hrad0, zero_div] at hPsix
    have hf2_nn : 0 ≤ f₂_fn (h_tilde x) := (hBounds_Psi (h_tilde x) hxW).1
    have hmin1 : min ((3 / 4 : ℝ) + (1 / 2 : ℝ) * f₂_fn (h_tilde x)) 0 = 0 :=
      min_eq_right (by linarith)
    rw [hmin1, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hPsix
    have hxF : h_tilde x ∈ F_core := (hZero_Psi (h_tilde x) hxW).mp hPsix
    rw [← hCar_F] at hxF
    exact ⟨hxF, hΦx⟩
  have hOpenShell := sd2_open_collar_shell_maps_to_int_core hTK h_tilde Φ_step W_core
    p r₀ ℓ_b ℓ₂ c_shell cells_core hCont_ht hInj_ht hc_shell_pos hℓb_lt_ℓ2
    hPart_core hCol_inv_W
    (fun x hx1 hx2 hx3 => ⟨(hCol_Psi x hx1 hx2 hx3).1, (hCol_Psi x hx1 hx2 hx3).2.1⟩)
    (fun H hH => ⟨(hCell_props H hH).2.2.1, (hCell_props H hH).2.2.2.1⟩)
  have hRimBdry := sd2_collar_rim_sub_ann_bdry_carrier hCutPlanes h_tilde Φ_step W_core
    p r₀ ℓ_b ℓ₂ cells_core S_geom hCont_ht hInj_ht hCont_Φ hr₀_pos hℓb_pos hℓb_lt_ℓ2
    hPart_core (fun H hH => (hCell_props H hH).2.2.1) hOri_S0 hSub_SW hCol_fwd hCol_bwd
  obtain ⟨hInjPos, hNo4, hSubS0, hInjDTri, hIntEdgeDeg2⟩ :=
    sd2_comb_man3_full_surf_simplices_and_int_edge_deg W_core F_core K₀ V_S₀ S₀ sideOfSimp
      hLoc_K0 hInj_K0 hVS0_full hOri_S0 hCar_S0 hSimp3_S0 hCoOri hSide_val hSide_mono
  obtain ⟨hTri3, _, hBdrySegCard1, hFan⟩ :=
    oriented_tri_surf2_bdry_seg_and_fan_euler K₀.n K₀.pos S₀ hInjPos hOri_S0
  rcases hLoc_K0 with ⟨_, _, hVertInTet, _, _, _, _, _, _, hOldBdrySub⟩
  have hMemCombSimps : ∀ s : Finset (Fin K₀.n),
      CombMan3.isSimplexOf K₀ s ↔ s ∈ combManSimps K₀ := by
    intro s
    simp only [CombMan3.isSimplexOf, combManSimps, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨hne, t, ht, hsub⟩ => ⟨t, ht, hne, hsub⟩,
           fun ⟨t, ht, hne, hsub⟩ => ⟨hne, t, ht, hsub⟩⟩
  have hDTriProps : ∀ τ ∈ S₀,
      dTriFinset τ ∈ combManSimps K₀ ∧ (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ V_S₀ := by
    intro τ hτ
    have hc3 : (dTriFinset τ).card = 3 := hTri3 τ hτ
    have hne : (dTriFinset τ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t_pos, ht_pos, hSub_t, _, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
    have hSimp : K₀.isSimplexOf (dTriFinset τ) := ⟨hne, t_pos, ht_pos, hSub_t⟩
    exact ⟨(hMemCombSimps _).mp hSimp, hc3, (hSimp3_S0 _ hc3 hSimp).mpr ⟨τ, hτ, rfl⟩⟩
  have hCardBij : ∀ (P : Finset (Fin K₀.n) → Prop) [DecidablePred P],
      (S₀.toFinset.filter (fun τ => P (dTriFinset τ))).card =
      ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ P f)).card := by
    intro P _
    refine Finset.card_bij (fun τ _ => dTriFinset τ) ?_ ?_ ?_
    · intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hP⟩
      obtain ⟨hIn, hc3, hSub⟩ := hDTriProps τ (List.mem_toFinset.mp hτ_mem)
      exact Finset.mem_filter.mpr ⟨hIn, hc3, hSub, hP⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ hEq
      exact hInjDTri τ₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₁).1)
        τ₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₂).1) hEq
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_in, hc3, hSub, hP⟩
      obtain ⟨τ, hτ, rfl⟩ := (hSimp3_S0 f hc3 ((hMemCombSimps f).mpr hf_in)).mp hSub
      exact ⟨τ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, hP⟩, rfl⟩
  have hVertInS0 : ∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := hVertInTet v
    have hv_simp : ({v} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
      (hMemCombSimps {v}).mp ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.mpr hvt⟩
    obtain ⟨τ, hτ, hsub⟩ := hSubS0 {v} hv_simp (Finset.singleton_subset_iff.mpr hv)
    exact ⟨τ, hτ, Finset.singleton_subset_iff.mp hsub⟩
  refine ⟨hTri3, hNo4, hVertInS0, ?_, ?_⟩
  · intro e he he_sub he_card
    refine ⟨?_, hIntEdgeDeg2 e he he_sub he_card⟩
    rintro ⟨f_b, hf_b, he_fb⟩
    rcases Finset.card_eq_two.mp he_card with ⟨v₁, v₂, hv12, rfl⟩
    have hv₁_e : v₁ ∈ ({v₁, v₂} : Finset (Fin K₀.n)) := by simp
    have hv₂_e : v₂ ∈ ({v₁, v₂} : Finset (Fin K₀.n)) := by simp
    have hv₁_VS0 : v₁ ∈ V_S₀ := he_sub hv₁_e
    have hfb_old : f_b ∈ K₀.oldBdry := (hOldBdry_K0 f_b).mpr hf_b
    have hfb_bdry : K₀.geomMap '' simplexCarrier K₀.n f_b ⊆ W_core \ interior W_core :=
      (hOldBdrySub f_b hfb_old).2
    have hv₁_bdry : K₀.pos v₁ ∈ W_core \ interior W_core := by
      rw [← hSingleGeom v₁]
      exact hfb_bdry ⟨Pi.single v₁ 1, hSingleSimp f_b v₁ (he_fb hv₁_e), rfl⟩
    have hv₁_ℓ2 : |Φ_step (K₀.pos v₁) 0| = ℓ₂ := (hVS0_bdry v₁ hv₁_VS0).mp hv₁_bdry
    let p_seg : ℝ → R3 := fun s => (1 - s) • K₀.pos v₁ + s • K₀.pos v₂
    have hCont_pseg : Continuous p_seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hCont_g : Continuous (fun s : ℝ => |Φ_step (p_seg s) 0|) :=
      ((hCont_Φ 0).comp hCont_pseg).abs
    obtain ⟨δ_s, hδ_s_pos, hBall_s⟩ :=
      Metric.continuousAt_iff.mp hCont_g.continuousAt (ℓ₂ - ℓ_b) (by linarith)
    let s₀ : ℝ := min (1 / 2) (δ_s / 2)
    have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by linarith)
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hdist_s₀ : dist s₀ 0 < δ_s := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hClose_s₀ := hBall_s hdist_s₀
    dsimp only at hClose_s₀
    have hp0 : p_seg 0 = K₀.pos v₁ := by simp [p_seg]
    rw [Real.dist_eq, hp0, hv₁_ℓ2] at hClose_s₀
    have hs₀_gt_ℓb : ℓ_b < |Φ_step (p_seg s₀) 0| := by linarith [(abs_lt.mp hClose_s₀).1]
    let w₀ : Fin K₀.n → ℝ := (1 - s₀) • Pi.single v₁ 1 + s₀ • Pi.single v₂ 1
    have hw₀_e : w₀ ∈ simplexCarrier K₀.n {v₁, v₂} :=
      hSimpConv {v₁, v₂} (hSingleSimp _ v₁ hv₁_e) (hSingleSimp _ v₂ hv₂_e)
        (by linarith) (by linarith) (by ring)
    have hw₀_fb : w₀ ∈ simplexCarrier K₀.n f_b :=
      ⟨hw₀_e.1, hw₀_e.2.1, fun i hi => hw₀_e.2.2 i (fun hie => hi (he_fb hie))⟩
    have hGeom_w₀ : K₀.geomMap w₀ = p_seg s₀ := by
      dsimp only [w₀, p_seg]
      rw [hGeomAdd, hSingleGeom, hSingleGeom]
    have hp_bdry_W : p_seg s₀ ∈ W_core \ interior W_core :=
      hfb_bdry ⟨w₀, hw₀_fb, hGeom_w₀⟩
    have hp_F : p_seg s₀ ∈ F_core :=
      ((hVS0_full {v₁, v₂} he).mp he_sub) ⟨w₀, hw₀_e, hGeom_w₀⟩
    have hp_S : p_seg s₀ ∈ annSurfCarrier S_geom := hCar_S0.symm ▸ hp_F
    obtain ⟨hp_le2, hp_rad, hp_inv⟩ := hCol_fwd (p_seg s₀) hp_S (le_of_lt hs₀_gt_ℓb)
    have hp_eq2 : |Φ_step (p_seg s₀) 0| = ℓ₂ := by
      rcases lt_or_eq_of_le hp_le2 with hlt | heq
      · exfalso
        have hInt : h_tilde (Φ_step (p_seg s₀)) ∈ interior W_core :=
          hOpenShell (Φ_step (p_seg s₀)) hs₀_gt_ℓb hlt
            (by rw [hp_rad, sub_self, abs_zero]; exact hc_shell_pos)
        rw [hp_inv] at hInt
        exact hp_bdry_W.2 hInt
      · exact heq
    have hp_rim : p_seg s₀ ∈ annBdryCarrier S_geom := by
      rw [← hp_inv]
      exact hRimBdry (Φ_step (p_seg s₀)) hp_eq2 hp_rad
    rw [← hCardBij (fun f => ({v₁, v₂} : Finset (Fin K₀.n)) ⊆ f)]
    exact hBdrySegCard1 v₁ v₂ hv12 (hSubS0 {v₁, v₂} he he_sub)
      ⟨s₀, ⟨hs₀_pos, hs₀_lt1⟩, hp_rim⟩
  · intro v hv
    dsimp only
    let V_Γ := Finset.univ.filter
      (fun u => u ≠ v ∧ ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ ∧ u ∈ V_S₀)
    let E_Γ := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ v ∈ f)
    let N_v := Finset.univ.filter
      (fun u : Fin K₀.n => u ≠ v ∧ ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ u ∈ dTriFinset τ)
    let T_v := S₀.toFinset.filter (fun τ => v ∈ dTriFinset τ)
    have hV_eq : V_Γ = N_v := by
      ext u
      simp only [V_Γ, N_v, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huv, he_in, hu_VS0⟩
        have he_sub : ({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact hv
          · rw [Finset.mem_singleton.mp hxu]; exact hu_VS0
        obtain ⟨τ, hτ, hsub⟩ := hSubS0 {v, u} he_in he_sub
        exact ⟨huv, τ, hτ, hsub (by simp), hsub (by simp)⟩
      · rintro ⟨huv, τ, hτ, hv_τ, hu_τ⟩
        obtain ⟨hτ_in, _, hτ_sub⟩ := hDTriProps τ hτ
        rcases Finset.mem_biUnion.mp hτ_in with ⟨t, ht, hmem⟩
        have hsub_t : dTriFinset τ ⊆ tetFinset t :=
          Finset.mem_powerset.mp (Finset.mem_erase.mp hmem).2
        have hvu_sub : ({v, u} : Finset (Fin K₀.n)) ⊆ dTriFinset τ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact hv_τ
          · rw [Finset.mem_singleton.mp hxu]; exact hu_τ
        have he_in : ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
          (hMemCombSimps {v, u}).mp ⟨Finset.insert_nonempty v {u}, t, List.mem_toFinset.mp ht,
            Finset.Subset.trans hvu_sub hsub_t⟩
        exact ⟨huv, he_in, hτ_sub hu_τ⟩
    have hE_card : T_v.card = E_Γ.card := hCardBij (fun f => v ∈ f)
    obtain ⟨hFan_bdry, hFan_int⟩ := hFan v (hVertInS0 v hv)
    refine ⟨?_, ?_⟩
    · rintro ⟨f_b, hf_b, hv_fb⟩
      have hfb_old : f_b ∈ K₀.oldBdry := (hOldBdry_K0 f_b).mpr hf_b
      have hv_bdry : K₀.pos v ∈ W_core \ interior W_core := by
        rw [← hSingleGeom v]
        exact (hOldBdrySub f_b hfb_old).2 ⟨Pi.single v 1, hSingleSimp f_b v hv_fb, rfl⟩
      have hv_ℓ2 : |Φ_step (K₀.pos v) 0| = ℓ₂ := (hVS0_bdry v hv).mp hv_bdry
      have hv_S : K₀.pos v ∈ annSurfCarrier S_geom := hCar_S0.symm ▸ (hVS0_mem v).mp hv
      obtain ⟨_, hv_rad, hv_inv⟩ := hCol_fwd (K₀.pos v) hv_S (by linarith)
      have hv_rim : K₀.pos v ∈ annBdryCarrier S_geom := by
        rw [← hv_inv]
        exact hRimBdry (Φ_step (K₀.pos v)) hv_ℓ2 hv_rad
      change (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 1
      rw [hV_eq, ← hE_card]
      exact hFan_bdry hv_rim
    · intro hNoBdry
      change (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 0
      rw [hV_eq, ← hE_card]
      apply hFan_int
      intro u hu
      change u ∈ N_v at hu
      rw [← hV_eq] at hu
      rcases Finset.mem_filter.mp hu with ⟨_, huv, he_in, hu_VS0⟩
      have he_sub : ({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxu
        · exact hv
        · rw [Finset.mem_singleton.mp hxu]; exact hu_VS0
      have he_card : ({v, u} : Finset (Fin K₀.n)).card = 2 :=
        Finset.card_pair huv.symm
      have he_no_bdry : ¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧
          ({v, u} : Finset (Fin K₀.n)) ⊆ f_b := by
        rintro ⟨f_b, hf_b, hsub⟩
        exact hNoBdry ⟨f_b, hf_b, hsub (by simp)⟩
      rw [hCardBij (fun f => ({v, u} : Finset (Fin K₀.n)) ⊆ f)]
      exact hIntEdgeDeg2 {v, u} he_in he_sub he_card he_no_bdry


theorem sd2_pre_disk2_euler_one_gives_disk2_and_cycle : ∀ (hEulerLe1 : Simplicial2EulerLeOneProp) (N : ℕ) (tris : List (Finset (Fin N))),
      IsSd2CombPreDisk2 N tris →
      (((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1) ∧
      ((((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1) →
        IsCombDisk2 N tris ∧ ∃ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc) :=
by
  intro hEulerLe1 N tris hPre
  rcases hPre with ⟨hNe, hNodup, hCard3, hEdge12, hLink, hVertConn, hBdryNe⟩
  have hRTG_symm : ∀ {α : Type} {r : α → α → Prop},
      (∀ x y : α, r x y → r y x) →
      ∀ {a b : α}, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro α r hsymm a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsymm _ _ hxy)) ih

  
  
  
  let DualRel : Finset (Fin N) → Finset (Fin N) → Prop :=
    fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2

  have hSamePair : ∀ {v u : Fin N}, v ≠ u →
      ∀ {g₁ g₂ : Finset (Fin N)}, g₁ ∈ tris → g₂ ∈ tris →
        v ∈ g₁ → u ∈ g₁ → v ∈ g₂ → u ∈ g₂ →
        Relation.ReflTransGen DualRel g₁ g₂ := by
    intro v u hvu g₁ g₂ hg₁ hg₂ hv₁ hu₁ hv₂ hu₂
    by_cases hEq : g₁ = g₂
    · subst hEq; exact Relation.ReflTransGen.refl
    · have hSub : ({v, u} : Finset (Fin N)) ⊆ g₁ ∩ g₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
      have hle2 : 2 ≤ (g₁ ∩ g₂).card := by
        have hpair : ({v, u} : Finset (Fin N)).card = 2 := Finset.card_pair hvu
        rw [← hpair]
        exact Finset.card_le_card hSub
      have hle3 : (g₁ ∩ g₂).card ≤ 3 := by
        calc (g₁ ∩ g₂).card ≤ g₁.card := Finset.card_le_card Finset.inter_subset_left
          _ = 3 := hCard3 g₁ hg₁
      have hne3 : (g₁ ∩ g₂).card ≠ 3 := by
        intro hc3
        have hIntEq : g₁ ∩ g₂ = g₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard3 g₁ hg₁, hc3])
        have hg₁_sub : g₁ ⊆ g₂ := by
          rw [← hIntEq]
          exact Finset.inter_subset_right
        have hg_eq : g₁ = g₂ :=
          Finset.eq_of_subset_of_card_le hg₁_sub (by rw [hCard3 g₁ hg₁, hCard3 g₂ hg₂])
        exact hEq hg_eq
      exact Relation.ReflTransGen.single ⟨hg₁, hg₂, by omega⟩

  have hSameVert : ∀ (v : Fin N) {g₁ g₂ : Finset (Fin N)},
      g₁ ∈ tris → g₂ ∈ tris → v ∈ g₁ → v ∈ g₂ →
      Relation.ReflTransGen DualRel g₁ g₂ := by
    intro v g₁ g₂ hg₁ hg₂ hv₁ hv₂
    have hv : v ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨g₁, hg₁, hv₁⟩⟩
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hLink v hv).1
    have hNe1 : (g₁ \ {v}).Nonempty := by
      rw [Finset.sdiff_singleton_eq_erase]
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hv₁, hCard3 g₁ hg₁]
      omega
    have hNe2 : (g₂ \ {v}).Nonempty := by
      rw [Finset.sdiff_singleton_eq_erase]
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hv₂, hCard3 g₂ hg₂]
      omega
    rcases hNe1 with ⟨u₁, hu₁⟩
    rcases hNe2 with ⟨u₂, hu₂⟩
    have hu₁_lk : u₁ ∈ lkVerts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, ⟨g₁ \ {v}, ?_, hu₁⟩⟩
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hg₁, decide_eq_true hv₁⟩)
    have hu₂_lk : u₂ ∈ lkVerts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, ⟨g₂ \ {v}, ?_, hu₂⟩⟩
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hg₂, decide_eq_true hv₂⟩)
    have hWalk : ∀ {y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₁ y →
        ∀ g_y ∈ tris, v ∈ g_y → y ∈ g_y \ {v} →
          Relation.ReflTransGen DualRel g₁ g_y := by
      intro y hPath
      induction hPath with
      | refl =>
          intro g_y hgy hv_gy hu₁_gy
          rcases Finset.mem_sdiff.mp hu₁ with ⟨hu₁_g1, hu₁_nv⟩
          have hvu₁ : v ≠ u₁ := fun h => hu₁_nv (Finset.mem_singleton.mpr h.symm)
          exact hSamePair hvu₁ hg₁ hgy hv₁ hu₁_g1 hv_gy (Finset.mem_sdiff.mp hu₁_gy).1
      | tail _ hxy ih =>
          intro g_y hgy hv_gy hy_gy
          rcases hxy with ⟨s, hs_lk, hx_s, hy_s⟩
          rcases List.mem_map.mp hs_lk with ⟨h, hh_filt, rfl⟩
          rcases List.mem_filter.mp hh_filt with ⟨hh, hv_h_dec⟩
          have hv_h : v ∈ h := of_decide_eq_true hv_h_dec
          have h1 : Relation.ReflTransGen DualRel g₁ h := ih h hh hv_h hx_s
          rcases Finset.mem_sdiff.mp hy_s with ⟨hy_h, hy_nv⟩
          have hvy : v ≠ _ := fun heq => hy_nv (Finset.mem_singleton.mpr heq.symm)
          have h2 : Relation.ReflTransGen DualRel h g_y :=
            hSamePair hvy hh hgy hv_h hy_h hv_gy (Finset.mem_sdiff.mp hy_gy).1
          exact Relation.ReflTransGen.trans h1 h2
    exact hWalk (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) g₂ hg₂ hv₂ hu₂

  have hDualConn : ∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
      Relation.ReflTransGen DualRel f₁ f₂ := by
    intro f₁ hf₁ f₂ hf₂
    have hNe1 : f₁.Nonempty := Finset.card_pos.mp (by rw [hCard3 f₁ hf₁]; omega)
    have hNe2 : f₂.Nonempty := Finset.card_pos.mp (by rw [hCard3 f₂ hf₂]; omega)
    rcases hNe1 with ⟨u₁, hu₁⟩
    rcases hNe2 with ⟨u₂, hu₂⟩
    have hu₁_V : u₁ ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, ⟨f₁, hf₁, hu₁⟩⟩
    have hu₂_V : u₂ ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, ⟨f₂, hf₂, hu₂⟩⟩
    have hVWalk : ∀ {y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) u₁ y →
        ∀ g_y ∈ tris, y ∈ g_y → Relation.ReflTransGen DualRel f₁ g_y := by
      intro y hPath
      induction hPath with
      | refl =>
          intro g_y hgy hu₁_gy
          exact hSameVert u₁ hf₁ hgy hu₁ hu₁_gy
      | tail _ hxy ih =>
          intro g_y hgy hy_gy
          rcases hxy with ⟨c, hc, hx_c, hy_c⟩
          exact Relation.ReflTransGen.trans (ih c hc hx_c) (hSameVert _ hc hgy hy_c hy_gy)
    exact hVWalk (hVertConn.2 u₁ hu₁_V u₂ hu₂_V) f₂ hf₂ hu₂

  have hChiLe1 : ((surf2Verts N tris).card : ℤ) -
      ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1 := by
    refine hEulerLe1 (surf2Verts N tris) tris hNodup ?_ hVertConn hDualConn ?_ ?_
    · intro f hf
      exact ⟨hCard3 f hf, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨f, hf, hv⟩⟩⟩
    · intro e he2 hex
      have he : e ∈ surf2Edges N tris := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, hex⟩
      rcases hEdge12 e he with h1 | h2 <;> omega
    · rcases hBdryNe with ⟨e₀, he₀⟩
      rcases Finset.mem_filter.mp he₀ with ⟨he₀_E, hlen1⟩
      exact ⟨e₀, (Finset.mem_filter.mp he₀_E).2.1, hlen1⟩

  have hBdryEdge_card2 : ∀ {e : Finset (Fin N)}, e ∈ surf2BdryEdges N tris → e.card = 2 := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1

  have hBdryVert_in_surf : ∀ {v : Fin N}, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
      v ∈ surf2Verts N tris := by
    rintro v ⟨e, he, hv_e⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2 with ⟨f, hf, he_sub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨f, hf, he_sub hv_e⟩⟩

  have hDeg2 : ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
      ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2 := by
    intro v hBdry_v
    have hv_V : v ∈ surf2Verts N tris := hBdryVert_in_surf hBdry_v
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let S_lk := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    have hSlk_card : S_lk.card = 2 := (((hLink v hv_V).2.1) hBdry_v).1
    have hLkLen : ∀ {u : Fin N}, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro f _
      dsimp only [Function.comp_apply]
      have hIff : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin N)) ⊆ f := by
        constructor
        · rintro ⟨hu_sd, hv_f⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_f
          · rw [Finset.mem_singleton.mp hx']
            exact (Finset.mem_sdiff.mp hu_sd).1
        · intro hsub
          refine ⟨Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
            fun hmem => huv (Finset.mem_singleton.mp hmem)⟩,
            hsub (Finset.mem_insert_self v {u})⟩
      by_cases h1 : u ∈ f \ {v} <;> by_cases h2 : v ∈ f <;>
        by_cases h3 : ({v, u} : Finset (Fin N)) ⊆ f <;> simp_all
    have hSlk_iff : ∀ u : Fin N, u ∈ S_lk ↔
        u ≠ v ∧ ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
      intro u
      dsimp only [S_lk, lkVerts]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨s, hs_lk, hu_s⟩, hlen1⟩
        rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_filt, rfl⟩
        rcases List.mem_filter.mp hf₀_filt with ⟨hf₀, hv_f₀_dec⟩
        have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_f₀_dec
        rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f₀, hu_nv⟩
        have huv : u ≠ v := fun h => hu_nv (Finset.mem_singleton.mpr h)
        rw [hLkLen huv] at hlen1
        have hsub₀ : ({v, u} : Finset (Fin N)) ⊆ f₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_f₀
          · rw [Finset.mem_singleton.mp hx']; exact hu_f₀
        have he_E : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, ⟨f₀, hf₀, hsub₀⟩⟩
        exact ⟨huv, Finset.mem_filter.mpr ⟨he_E, hlen1⟩⟩
      · rintro ⟨huv, he_B⟩
        rcases Finset.mem_filter.mp he_B with ⟨he_E, hlen1⟩
        rcases (Finset.mem_filter.mp he_E).2.2 with ⟨f₀, hf₀, hsub₀⟩
        have hv_f₀ : v ∈ f₀ := hsub₀ (Finset.mem_insert_self v {u})
        have hu_f₀ : u ∈ f₀ := hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hu_sd : u ∈ f₀ \ {v} :=
          Finset.mem_sdiff.mpr ⟨hu_f₀, fun h => huv (Finset.mem_singleton.mp h)⟩
        have hs_lk : f₀ \ {v} ∈ lkEdges :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hv_f₀⟩)
        rw [hLkLen huv]
        exact ⟨⟨f₀ \ {v}, hs_lk, hu_sd⟩, hlen1⟩
    have hImgEq : (surf2BdryEdges N tris).filter (fun e => v ∈ e) =
        S_lk.image (fun u => ({v, u} : Finset (Fin N))) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨he_B, hv_e⟩
        have hc1 : (e.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hv_e, hBdryEdge_card2 he_B]
        rcases Finset.card_eq_one.mp hc1 with ⟨u, hu_eq⟩
        have hu_mem : u ∈ e.erase v := by rw [hu_eq]; exact Finset.mem_singleton_self u
        have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
        have he_eq : ({v, u} : Finset (Fin N)) = e := by
          calc ({v, u} : Finset (Fin N)) = insert v {u} := rfl
            _ = insert v (e.erase v) := by rw [hu_eq]
            _ = e := Finset.insert_erase hv_e
        refine ⟨u, (hSlk_iff u).mpr ⟨huv, ?_⟩, he_eq⟩
        rwa [he_eq]
      · rintro ⟨u, hu_S, rfl⟩
        exact ⟨((hSlk_iff u).mp hu_S).2, Finset.mem_insert_self v {u}⟩
    have hInj : Set.InjOn (fun u : Fin N => ({v, u} : Finset (Fin N))) S_lk := by
      intro u₁ hu₁ u₂ _ hEq
      dsimp only at hEq
      have huv₁ : u₁ ≠ v := ((hSlk_iff u₁).mp hu₁).1
      have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact absurd rfl huv₁
      · exact Finset.mem_singleton.mp hmem'
    rw [hImgEq, Finset.card_image_of_injOn hInj, hSlk_card]

  refine ⟨hChiLe1, fun hChiEq1 => ?_⟩

  
  
  
  let B : Finset (Finset (Fin N)) := surf2BdryEdges N tris
  let adjB : Fin N → Fin N → Prop := fun a b => ∃ e ∈ B, a ∈ e ∧ b ∈ e

  have hBdryConn : ∀ u : Fin N, (∃ e ∈ B, u ∈ e) →
      ∀ v : Fin N, (∃ e ∈ B, v ∈ e) →
      Relation.ReflTransGen adjB u v := by
    intro u hu v hv
    by_contra hNotConn
    let bdryVerts : Finset (Fin N) := Finset.univ.filter (fun w => ∃ e ∈ B, w ∈ e)
    let decConn : DecidablePred (fun w : Fin N => Relation.ReflTransGen adjB u w) :=
      Classical.decPred _
    let V₁ : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun w => Relation.ReflTransGen adjB u w) decConn bdryVerts
    let B₁ : Finset (Finset (Fin N)) := B.filter (fun e => e ⊆ V₁)
    have mem_V₁_iff : ∀ {w : Fin N}, w ∈ V₁ ↔ (∃ e ∈ B, w ∈ e) ∧ Relation.ReflTransGen adjB u w := by
      intro w
      rw [@Finset.mem_filter (Fin N) _ decConn bdryVerts w]
      simp only [bdryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    have hu_V1 : u ∈ V₁ := mem_V₁_iff.mpr ⟨hu, Relation.ReflTransGen.refl⟩
    have hv_not_V1 : v ∉ V₁ := fun hv_in => hNotConn (mem_V₁_iff.mp hv_in).2
    have hEdgeClosed : ∀ {w : Fin N} {e : Finset (Fin N)},
        w ∈ V₁ → e ∈ B → w ∈ e → e ∈ B₁ := by
      intro w e hw he hw_e
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      intro z hz_e
      exact mem_V₁_iff.mpr ⟨⟨e, he, hz_e⟩,
        Relation.ReflTransGen.tail (mem_V₁_iff.mp hw).2 ⟨e, he, hw_e, hz_e⟩⟩
    have hB1_deg2 : ∀ w ∈ V₁, (B₁.filter (fun e => w ∈ e)).card = 2 := by
      intro w hw
      have hFiltEq : B₁.filter (fun e => w ∈ e) = B.filter (fun e => w ∈ e) := by
        ext e
        simp only [B₁, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩,
          fun h => ⟨⟨h.1, (Finset.mem_filter.mp (hEdgeClosed hw h.1 h.2)).2⟩, h.2⟩⟩
      rw [hFiltEq]
      exact hDeg2 w (mem_V₁_iff.mp hw).1
    have hV1_edge2 : ∀ e ∈ B₁, (V₁.filter (fun w => w ∈ e)).card = 2 := by
      intro e he
      have he_sub : e ⊆ V₁ := (Finset.mem_filter.mp he).2
      have hFiltEq : V₁.filter (fun w => w ∈ e) = e := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hw => ⟨he_sub hw, hw⟩⟩
      rw [hFiltEq]
      exact hBdryEdge_card2 (Finset.mem_filter.mp he).1
    have hSum1 : (∑ w ∈ V₁, ∑ e ∈ B₁, if w ∈ e then (1 : ℕ) else 0) = V₁.card * 2 := by
      have hEach : ∀ w ∈ V₁, (∑ e ∈ B₁, if w ∈ e then (1 : ℕ) else 0) = 2 := by
        intro w hw
        rw [← Finset.card_filter (fun e => w ∈ e) B₁]
        exact hB1_deg2 w hw
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
    have hSum2 : (∑ e ∈ B₁, ∑ w ∈ V₁, if w ∈ e then (1 : ℕ) else 0) = B₁.card * 2 := by
      have hEach : ∀ e ∈ B₁, (∑ w ∈ V₁, if w ∈ e then (1 : ℕ) else 0) = 2 := by
        intro e he
        rw [← Finset.card_filter (fun w => w ∈ e) V₁]
        exact hV1_edge2 e he
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
    have hB1_card : B₁.card = V₁.card := by
      have hComm : (∑ w ∈ V₁, ∑ e ∈ B₁, if w ∈ e then (1 : ℕ) else 0) =
          (∑ e ∈ B₁, ∑ w ∈ V₁, if w ∈ e then (1 : ℕ) else 0) := Finset.sum_comm
      rw [hSum1, hSum2] at hComm
      omega

    
    let emb : Fin N ↪ Fin (N + 1) := Fin.castSuccEmb
    let v_cone : Fin (N + 1) := Fin.last N
    have hEmb_ne_cone : ∀ x : Fin N, emb x ≠ v_cone := fun x => Fin.castSucc_ne_last x
    have hCone_not_map : ∀ s : Finset (Fin N), v_cone ∉ s.map emb := by
      intro s hmem
      rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
      exact hEmb_ne_cone x hx
    let verts' : Finset (Fin (N + 1)) := insert v_cone ((surf2Verts N tris).map emb)
    let tris_old : List (Finset (Fin (N + 1))) := tris.map (fun f => f.map emb)
    let tris_cone : List (Finset (Fin (N + 1))) :=
      B₁.toList.map (fun e => insert v_cone (e.map emb))
    let tris' : List (Finset (Fin (N + 1))) := tris_old ++ tris_cone

    have hVerts'_card : verts'.card = (surf2Verts N tris).card + 1 := by
      dsimp only [verts']
      rw [Finset.card_insert_of_notMem (hCone_not_map _), Finset.card_map]
    have hTris'_len : tris'.length = tris.length + V₁.card := by
      dsimp only [tris', tris_old, tris_cone]
      rw [List.length_append, List.length_map, List.length_map, Finset.length_toList, hB1_card]

    
    have hNodup' : tris'.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.map (Finset.map_injective emb) hNodup, ?_, ?_⟩
      · refine List.Nodup.map ?_ B₁.nodup_toList
        intro e₁ e₂ hEq
        dsimp only at hEq
        have hEr : (insert v_cone (e₁.map emb)).erase v_cone =
            (insert v_cone (e₂.map emb)).erase v_cone := by rw [hEq]
        rw [Finset.erase_insert (hCone_not_map e₁), Finset.erase_insert (hCone_not_map e₂)] at hEr
        exact Finset.map_injective emb hEr
      · intro F₁ hF₁ F₂ hF₂ hEq
        rcases List.mem_map.mp hF₁ with ⟨f, _, rfl⟩
        rcases List.mem_map.mp hF₂ with ⟨e, _, rfl⟩
        have hIn : v_cone ∈ f.map emb := by
          rw [hEq]
          exact Finset.mem_insert_self _ _
        exact hCone_not_map f hIn

    
    have hCardSub' : ∀ F ∈ tris', F.card = 3 ∧ F ⊆ verts' := by
      intro F hF
      rcases List.mem_append.mp hF with hOld | hConeF
      · rcases List.mem_map.mp hOld with ⟨f, hf, rfl⟩
        refine ⟨by rw [Finset.card_map, hCard3 f hf], ?_⟩
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hx_V : x ∈ surf2Verts N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨f, hf, hx⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx_V, rfl⟩)
      · rcases List.mem_map.mp hConeF with ⟨e, he_list, rfl⟩
        have he_B1 : e ∈ B₁ := Finset.mem_toList.mp he_list
        have he_B : e ∈ B := (Finset.mem_filter.mp he_B1).1
        refine ⟨by rw [Finset.card_insert_of_notMem (hCone_not_map e),
          Finset.card_map, hBdryEdge_card2 he_B], ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_map.mp hy' with ⟨x, hx, rfl⟩
          have hx_V : x ∈ surf2Verts N tris := hBdryVert_in_surf ⟨e, he_B, hx⟩
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx_V, rfl⟩)

    
    have hVertConn' : IsSimpleGraphConn verts' tris' := by
      refine ⟨⟨v_cone, Finset.mem_insert_self _ _⟩, ?_⟩
      let adjV' : Fin (N + 1) → Fin (N + 1) → Prop :=
        fun a b => ∃ F ∈ tris', a ∈ F ∧ b ∈ F
      have hadjV'_symm : ∀ a b : Fin (N + 1), adjV' a b → adjV' b a :=
        fun _ _ ⟨F, hF, ha, hb⟩ => ⟨F, hF, hb, ha⟩
      have hu_V : u ∈ surf2Verts N tris := hBdryVert_in_surf hu
      have hLiftRel : ∀ {x y : Fin N},
          Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) x y →
          Relation.ReflTransGen adjV' (emb x) (emb y) := by
        intro x y hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
            rcases hstep with ⟨f, hf, ha_f, hb_f⟩
            have hF_in : f.map emb ∈ tris' :=
              List.mem_append_left _ (List.mem_map_of_mem hf)
            exact Relation.ReflTransGen.tail ih
              ⟨f.map emb, hF_in, Finset.mem_map_of_mem emb ha_f, Finset.mem_map_of_mem emb hb_f⟩
      rcases hu with ⟨e_u, he_u, hu_eu⟩
      have he_u_B1 : e_u ∈ B₁ := hEdgeClosed hu_V1 he_u hu_eu
      have hFu_in : insert v_cone (e_u.map emb) ∈ tris' :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr he_u_B1))
      have hCone_to_u : Relation.ReflTransGen adjV' v_cone (emb u) :=
        Relation.ReflTransGen.single
          ⟨insert v_cone (e_u.map emb), hFu_in, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hu_eu)⟩
      have hToBase : ∀ z ∈ verts', Relation.ReflTransGen adjV' z (emb u) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hCone_to_u
        · rcases Finset.mem_map.mp hz' with ⟨x, hx, rfl⟩
          exact hLiftRel (hVertConn.2 x hx u hu_V)
      intro a ha b hb
      exact Relation.ReflTransGen.trans (hToBase a ha) (hRTG_symm hadjV'_symm (hToBase b hb))

    
    have hDualConn' : ∀ F₁ ∈ tris', ∀ F₂ ∈ tris',
        Relation.ReflTransGen
          (fun A C => A ∈ tris' ∧ C ∈ tris' ∧ (A ∩ C).card = 2) F₁ F₂ := by
      let DualRel' : Finset (Fin (N + 1)) → Finset (Fin (N + 1)) → Prop :=
        fun A C => A ∈ tris' ∧ C ∈ tris' ∧ (A ∩ C).card = 2
      have hDual'_symm : ∀ A C : Finset (Fin (N + 1)), DualRel' A C → DualRel' C A := by
        rintro A C ⟨hA, hC, hcard⟩
        rw [Finset.inter_comm] at hcard
        exact ⟨hC, hA, hcard⟩
      rcases List.exists_mem_of_ne_nil tris hNe with ⟨f₀, hf₀⟩
      have hLiftDual : ∀ {a b : Finset (Fin N)},
          Relation.ReflTransGen DualRel a b →
          Relation.ReflTransGen DualRel' (a.map emb) (b.map emb) := by
        intro a b hPath
        induction hPath with
        | refl => exact Relation.ReflTransGen.refl
        | @tail g₁ g₂ _ hstep ih =>
            rcases hstep with ⟨ha, hb, hab2⟩
            have ha' : g₁.map emb ∈ tris' := List.mem_append_left _ (List.mem_map_of_mem ha)
            have hb' : g₂.map emb ∈ tris' := List.mem_append_left _ (List.mem_map_of_mem hb)
            have hInt2 : (g₁.map emb ∩ g₂.map emb).card = 2 := by
              rw [← Finset.map_inter, Finset.card_map, hab2]
            exact Relation.ReflTransGen.tail ih ⟨ha', hb', hInt2⟩
      have hLiftOld : ∀ {f : Finset (Fin N)}, f ∈ tris →
          Relation.ReflTransGen DualRel' (f.map emb) (f₀.map emb) := by
        intro f hf
        exact hRTG_symm hDual'_symm (hLiftDual (hDualConn f₀ hf₀ f hf))
      have hToBaseF : ∀ F ∈ tris', Relation.ReflTransGen DualRel' F (f₀.map emb) := by
        intro F hF
        rcases List.mem_append.mp hF with hOld | hConeF
        · rcases List.mem_map.mp hOld with ⟨f, hf, rfl⟩
          exact hLiftOld hf
        · rcases List.mem_map.mp hConeF with ⟨e, he_list, rfl⟩
          have he_B1 : e ∈ B₁ := Finset.mem_toList.mp he_list
          have he_E : e ∈ surf2Edges N tris :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp he_B1).1).1
          rcases (Finset.mem_filter.mp he_E).2 with ⟨he_c2, f_e, hf_e, he_sub⟩
          have hIntEq : insert v_cone (e.map emb) ∩ f_e.map emb = e.map emb := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy_e, hy_fe⟩
              · exact absurd hy_fe (hCone_not_map f_e)
              · exact hy_e
            · intro hy_e
              exact ⟨Or.inr hy_e, (Finset.map_subset_map.mpr he_sub) hy_e⟩
          have hStep : DualRel' (insert v_cone (e.map emb)) (f_e.map emb) := by
            refine ⟨hF, List.mem_append_left _ (List.mem_map_of_mem hf_e), ?_⟩
            rw [hIntEq, Finset.card_map, he_c2]
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hStep) (hLiftOld hf_e)
      intro F₁ hF₁ F₂ hF₂
      exact Relation.ReflTransGen.trans (hToBaseF F₁ hF₁)
        (hRTG_symm hDual'_symm (hToBaseF F₂ hF₂))

    
    have hOldEdgeFilter : ∀ {e : Finset (Fin N)},
        (tris_old.filter (fun F => decide (e.map emb ⊆ F))).length =
        (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      dsimp only [tris_old]
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro f _
      dsimp only [Function.comp_apply]
      by_cases h : e ⊆ f
      · have hm : e.map emb ⊆ f.map emb := Finset.map_subset_map.mpr h
        simp [h, hm]
      · have hm : ¬ (e.map emb ⊆ f.map emb) := fun hm' => h (Finset.map_subset_map.mp hm')
        simp [h, hm]

    have hConeSub_iff_eq : ∀ {e e' : Finset (Fin N)},
        e.card = 2 → e' ∈ B₁ →
        (e.map emb ⊆ insert v_cone (e'.map emb) ↔ e = e') := by
      intro e e' he2 he'_B1
      constructor
      · intro hsub
        have hsub_map : e.map emb ⊆ e'.map emb := by
          intro y hy
          rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
          · exact absurd hy (hCone_not_map e)
          · exact hy'
        have hsub_e : e ⊆ e' := Finset.map_subset_map.mp hsub_map
        have he'2 : e'.card = 2 := hBdryEdge_card2 (Finset.mem_filter.mp he'_B1).1
        exact Finset.eq_of_subset_of_card_le hsub_e (by omega)
      · rintro rfl
        exact Finset.subset_insert _ _

    
    have hConeEdge_char : ∀ {E' : Finset (Fin (N + 1))},
        E'.card = 2 → (∃ F ∈ tris', E' ⊆ F) → v_cone ∈ E' →
        ∃ w₀ ∈ V₁, E' = {v_cone, emb w₀} := by
      intro E' hE'2 hex hCone
      have hc1 : (E'.erase v_cone).card = 1 := by
        rw [Finset.card_erase_of_mem hCone, hE'2]
      rcases Finset.card_eq_one.mp hc1 with ⟨y₀, hy₀_eq⟩
      have hy₀_mem : y₀ ∈ E'.erase v_cone := by rw [hy₀_eq]; exact Finset.mem_singleton_self y₀
      have hy₀_ne : y₀ ≠ v_cone := (Finset.mem_erase.mp hy₀_mem).1
      rcases Fin.eq_castSucc_of_ne_last hy₀_ne with ⟨w₀, hw₀_eq⟩
      have hy₀_emb : emb w₀ = y₀ := hw₀_eq
      have hE'_eq : E' = {v_cone, emb w₀} := by
        calc E' = insert v_cone (E'.erase v_cone) := (Finset.insert_erase hCone).symm
          _ = insert v_cone {y₀} := by rw [hy₀_eq]
          _ = {v_cone, emb w₀} := by rw [← hy₀_emb]
      rcases hex with ⟨F₀, hF₀, hSub₀⟩
      rcases List.mem_append.mp hF₀ with hOld | hConeF
      · rcases List.mem_map.mp hOld with ⟨f, _, rfl⟩
        exact absurd (hSub₀ hCone) (hCone_not_map f)
      · rcases List.mem_map.mp hConeF with ⟨e₀, he₀_list, rfl⟩
        have he₀_B1 : e₀ ∈ B₁ := Finset.mem_toList.mp he₀_list
        have hw₀_in_E' : emb w₀ ∈ E' := by
          rw [hE'_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp (hSub₀ hw₀_in_E') with hEqC | hMap
        · exact absurd hEqC (hEmb_ne_cone w₀)
        · rcases Finset.mem_map.mp hMap with ⟨x, hx_e0, hx_eq⟩
          have x_eq : x = w₀ := emb.injective hx_eq
          subst x_eq
          exact ⟨x, (Finset.mem_filter.mp he₀_B1).2 hx_e0, hE'_eq⟩

    have hNonConeEdge_char : ∀ {E' : Finset (Fin (N + 1))},
        E'.card = 2 → (∃ F ∈ tris', E' ⊆ F) → v_cone ∉ E' →
        ∃ e ∈ surf2Edges N tris, E' = e.map emb := by
      intro E' hE'2 hex hNotCone
      let e : Finset (Fin N) := Finset.univ.filter (fun x => emb x ∈ E')
      have hMapEq : e.map emb = E' := by
        ext y
        simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hy_ne : y ≠ v_cone := fun h => hNotCone (h ▸ hy)
          rcases Fin.eq_castSucc_of_ne_last hy_ne with ⟨x, hx_eq⟩
          have hx_emb : emb x = y := hx_eq
          exact ⟨x, hx_emb.symm ▸ hy, hx_emb⟩
      have he2 : e.card = 2 := by
        rw [← Finset.card_map emb, hMapEq, hE'2]
      rcases hex with ⟨F₀, hF₀, hSub₀⟩
      rw [← hMapEq] at hSub₀
      rcases List.mem_append.mp hF₀ with hOld | hConeF
      · rcases List.mem_map.mp hOld with ⟨f₀, hf₀, rfl⟩
        have he_sub : e ⊆ f₀ := Finset.map_subset_map.mp hSub₀
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, ⟨f₀, hf₀, he_sub⟩⟩, hMapEq.symm⟩
      · rcases List.mem_map.mp hConeF with ⟨e₀, he₀_list, rfl⟩
        have he₀_B1 : e₀ ∈ B₁ := Finset.mem_toList.mp he₀_list
        have he_eq : e = e₀ := (hConeSub_iff_eq he2 he₀_B1).mp hSub₀
        have he₀_E : e₀ ∈ surf2Edges N tris :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_B1).1).1
        exact ⟨e, he_eq ▸ he₀_E, hMapEq.symm⟩

    
    have hEdgeLe2' : ∀ E' : Finset (Fin (N + 1)), E'.card = 2 → (∃ F ∈ tris', E' ⊆ F) →
        (tris'.filter (fun F => decide (E' ⊆ F))).length ≤ 2 := by
      intro E' hE'2 hex
      dsimp only [tris']
      rw [List.filter_append, List.length_append]
      by_cases hCone : v_cone ∈ E'
      · rcases hConeEdge_char hE'2 hex hCone with ⟨w₀, hw₀_V1, rfl⟩
        have hOld0 : (tris_old.filter
            (fun F => decide (({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ F))).length = 0 := by
          suffices hNil : tris_old.filter
              (fun F => decide (({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ F)) = [] by
            rw [hNil]; rfl
          rw [List.eq_nil_iff_forall_not_mem]
          intro F hF
          rcases List.mem_filter.mp hF with ⟨hF_old, hsub_dec⟩
          rcases List.mem_map.mp hF_old with ⟨f, _, rfl⟩
          exact hCone_not_map f ((of_decide_eq_true hsub_dec) (Finset.mem_insert_self _ _))
        have hCone2 : (tris_cone.filter
            (fun F => decide (({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ F))).length = 2 := by
          dsimp only [tris_cone]
          rw [List.filter_map, List.length_map]
          have hCongr : B₁.toList.filter
              ((fun F => decide (({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ F)) ∘
                (fun e => insert v_cone (e.map emb))) =
              B₁.toList.filter (fun e => decide (w₀ ∈ e)) := by
            apply List.filter_congr
            intro e _
            dsimp only [Function.comp_apply]
            have hIff : ({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ insert v_cone (e.map emb) ↔
                w₀ ∈ e := by
              constructor
              · intro hsub
                have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                rcases Finset.mem_insert.mp hmem with hEq | hMap
                · exact absurd hEq (hEmb_ne_cone w₀)
                · rcases Finset.mem_map.mp hMap with ⟨x, hx, hx_eq⟩
                  rwa [emb.injective hx_eq] at hx
              · intro hw_e x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hw_e)
            by_cases h1 : ({v_cone, emb w₀} : Finset (Fin (N + 1))) ⊆ insert v_cone (e.map emb) <;>
              by_cases h2 : w₀ ∈ e <;> simp_all
          rw [hCongr]
          let L_w := B₁.toList.filter (fun e => decide (w₀ ∈ e))
          have hLw_nodup : L_w.Nodup := List.Nodup.filter _ B₁.nodup_toList
          have hLw_card : L_w.toFinset.card = L_w.length := List.toFinset_card_of_nodup hLw_nodup
          have hLw_eq : L_w.toFinset = B₁.filter (fun e => w₀ ∈ e) := by
            ext e
            simp [L_w]
          rw [← hLw_card, hLw_eq, hB1_deg2 w₀ hw₀_V1]
        omega
      · rcases hNonConeEdge_char hE'2 hex hCone with ⟨e, he_E, rfl⟩
        have he2 : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
        rw [hOldEdgeFilter]
        dsimp only [tris_cone]
        rw [List.filter_map, List.length_map]
        let L_c := B₁.toList.filter
          ((fun F => decide (e.map emb ⊆ F)) ∘ (fun e' => insert v_cone (e'.map emb)))
        change (tris.filter (fun f => decide (e ⊆ f))).length + L_c.length ≤ 2
        by_cases he_B1 : e ∈ B₁
        · have he_B : e ∈ B := (Finset.mem_filter.mp he_B1).1
          have hOld1 : (tris.filter (fun f => decide (e ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp he_B).2
          have hLc_nodup : L_c.Nodup := List.Nodup.filter _ B₁.nodup_toList
          have hLc_card : L_c.toFinset.card = L_c.length := List.toFinset_card_of_nodup hLc_nodup
          have hLc_sub : L_c.toFinset ⊆ ({e} : Finset (Finset (Fin N))) := by
            intro e' he'_mem
            have he'_Lc : e' ∈ L_c := List.mem_toFinset.mp he'_mem
            rcases List.mem_filter.mp he'_Lc with ⟨he'_list, hsub_dec⟩
            have he'_B1 : e' ∈ B₁ := Finset.mem_toList.mp he'_list
            have hsub_c : e.map emb ⊆ insert v_cone (e'.map emb) := of_decide_eq_true hsub_dec
            have heq : e = e' := (hConeSub_iff_eq he2 he'_B1).mp hsub_c
            exact Finset.mem_singleton.mpr heq.symm
          have hLc_le1 : L_c.length ≤ 1 := by
            rw [← hLc_card]
            exact le_trans (Finset.card_le_card hLc_sub) (by simp)
          omega
        · have hLc0 : L_c.length = 0 := by
            suffices hNil : L_c = [] by rw [hNil]; rfl
            rw [List.eq_nil_iff_forall_not_mem]
            intro e' he'_Lc
            rcases List.mem_filter.mp he'_Lc with ⟨he'_list, hsub_dec⟩
            have he'_B1 : e' ∈ B₁ := Finset.mem_toList.mp he'_list
            have hsub_c : e.map emb ⊆ insert v_cone (e'.map emb) := of_decide_eq_true hsub_dec
            have heq : e = e' := (hConeSub_iff_eq he2 he'_B1).mp hsub_c
            exact he_B1 (heq ▸ he'_B1)
          rcases hEdge12 e he_E with h1 | h2 <;> omega

    
    have hBdryEdge' : ∃ E₀' : Finset (Fin (N + 1)), E₀'.card = 2 ∧
        (tris'.filter (fun F => decide (E₀' ⊆ F))).length = 1 := by
      rcases hv with ⟨e₂, he₂_B, hv_e₂⟩
      have he₂_not_B1 : e₂ ∉ B₁ := by
        intro he₂_B1
        exact hv_not_V1 ((Finset.mem_filter.mp he₂_B1).2 hv_e₂)
      have he₂_c2 : e₂.card = 2 := hBdryEdge_card2 he₂_B
      refine ⟨e₂.map emb, by rw [Finset.card_map, he₂_c2], ?_⟩
      dsimp only [tris']
      rw [List.filter_append, List.length_append, hOldEdgeFilter]
      have hOld1 : (tris.filter (fun f => decide (e₂ ⊆ f))).length = 1 :=
        (Finset.mem_filter.mp he₂_B).2
      have hCone0 : (tris_cone.filter (fun F => decide (e₂.map emb ⊆ F))).length = 0 := by
        suffices hNil : tris_cone.filter (fun F => decide (e₂.map emb ⊆ F)) = [] by
          rw [hNil]; rfl
        rw [List.eq_nil_iff_forall_not_mem]
        intro F hF
        rcases List.mem_filter.mp hF with ⟨hF_cone, hsub_dec⟩
        rcases List.mem_map.mp hF_cone with ⟨e', he'_list, rfl⟩
        have he'_B1 : e' ∈ B₁ := Finset.mem_toList.mp he'_list
        have heq : e₂ = e' := (hConeSub_iff_eq he₂_c2 he'_B1).mp (of_decide_eq_true hsub_dec)
        exact he₂_not_B1 (heq ▸ he'_B1)
      omega

    
    let edgesSet' : Finset (Finset (Fin (N + 1))) :=
      (Finset.univ : Finset (Finset (Fin (N + 1)))).filter
        (fun E' => E'.card = 2 ∧ ∃ F ∈ tris', E' ⊆ F)
    have hEdges_cone : (edgesSet'.filter (fun E' => v_cone ∈ E')).card = V₁.card := by
      have hEqImg : edgesSet'.filter (fun E' => v_cone ∈ E') =
          V₁.image (fun w => ({v_cone, emb w} : Finset (Fin (N + 1)))) := by
        ext E'
        simp only [edgesSet', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hE'2, hex⟩, hCone⟩
          rcases hConeEdge_char hE'2 hex hCone with ⟨w₀, hw₀, rfl⟩
          exact ⟨w₀, hw₀, rfl⟩
        · rintro ⟨w, hw_V1, rfl⟩
          have hc2 : ({v_cone, emb w} : Finset (Fin (N + 1))).card = 2 :=
            Finset.card_pair (hEmb_ne_cone w).symm
          have hB1_ne : (B₁.filter (fun e => w ∈ e)).Nonempty := by
            apply Finset.card_pos.mp
            rw [hB1_deg2 w hw_V1]
            omega
          rcases hB1_ne with ⟨e_w, he_w_filt⟩
          rcases Finset.mem_filter.mp he_w_filt with ⟨he_w_B1, hw_ew⟩
          have hFw_in : insert v_cone (e_w.map emb) ∈ tris' :=
            List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr he_w_B1))
          have hSub_w : ({v_cone, emb w} : Finset (Fin (N + 1))) ⊆
              insert v_cone (e_w.map emb) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hy']
              exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hw_ew)
          exact ⟨⟨hc2, ⟨insert v_cone (e_w.map emb), hFw_in, hSub_w⟩⟩,
            Finset.mem_insert_self _ _⟩
      have hInj : Set.InjOn (fun w : Fin N => ({v_cone, emb w} : Finset (Fin (N + 1)))) V₁ := by
        intro w₁ _ w₂ _ hEq
        dsimp only at hEq
        have hmem : emb w₁ ∈ ({v_cone, emb w₂} : Finset (Fin (N + 1))) := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with hEqC | hSing
        · exact absurd hEqC (hEmb_ne_cone w₁)
        · exact emb.injective (Finset.mem_singleton.mp hSing)
      rw [hEqImg, Finset.card_image_of_injOn hInj]

    have hEdges_noncone : (edgesSet'.filter (fun E' => ¬ v_cone ∈ E')).card =
        (surf2Edges N tris).card := by
      have hEqImg : edgesSet'.filter (fun E' => ¬ v_cone ∈ E') =
          (surf2Edges N tris).image (fun e => e.map emb) := by
        ext E'
        simp only [edgesSet', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hE'2, hex⟩, hNotCone⟩
          rcases hNonConeEdge_char hE'2 hex hNotCone with ⟨e, he_E, rfl⟩
          exact ⟨e, he_E, rfl⟩
        · rintro ⟨e, he_E, rfl⟩
          rcases (Finset.mem_filter.mp he_E).2 with ⟨he2, f, hf, he_sub⟩
          have hF_in : f.map emb ∈ tris' := List.mem_append_left _ (List.mem_map_of_mem hf)
          exact ⟨⟨by rw [Finset.card_map, he2],
            ⟨f.map emb, hF_in, Finset.map_subset_map.mpr he_sub⟩⟩, hCone_not_map e⟩
      have hInj : Set.InjOn (fun e : Finset (Fin N) => e.map emb) (surf2Edges N tris) :=
        fun _ _ _ _ hEq => Finset.map_injective emb hEq
      rw [hEqImg, Finset.card_image_of_injOn hInj]

    have hEdges'_card : edgesSet'.card = V₁.card + (surf2Edges N tris).card := by
      have hSplit := Finset.card_filter_add_card_filter_not (s := edgesSet') (fun E' => v_cone ∈ E')
      rw [hEdges_cone, hEdges_noncone] at hSplit
      exact hSplit.symm

    have hEuler' : (verts'.card : ℤ) - (edgesSet'.card : ℤ) + (tris'.length : ℤ) ≤ 1 :=
      hEulerLe1 verts' tris' hNodup' hCardSub' hVertConn' hDualConn' hEdgeLe2' hBdryEdge'
    rw [hVerts'_card, hEdges'_card, hTris'_len] at hEuler'
    push_cast at hEuler'
    omega

  have hDisk : IsCombDisk2 N tris :=
    ⟨hNe, hNodup, hCard3, hEdge12, hLink, hVertConn, hBdryNe, hBdryConn, hChiEq1⟩

  
  
  
  let Nhd : Fin N → Finset (Fin N) :=
    fun y => Finset.univ.filter (fun z => z ≠ y ∧ ({y, z} : Finset (Fin N)) ∈ B)
  have hNhd_card : ∀ {y : Fin N}, (∃ e ∈ B, y ∈ e) → (Nhd y).card = 2 := by
    intro y hy
    have hEqImg : B.filter (fun e => y ∈ e) =
        (Nhd y).image (fun z => ({y, z} : Finset (Fin N))) := by
      ext e
      simp only [Nhd, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he_B, hy_e⟩
        have hc1 : (e.erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hy_e, hBdryEdge_card2 he_B]
        rcases Finset.card_eq_one.mp hc1 with ⟨z, hz_eq⟩
        have hz_mem : z ∈ e.erase y := by rw [hz_eq]; exact Finset.mem_singleton_self z
        have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
        have he_eq : ({y, z} : Finset (Fin N)) = e := by
          calc ({y, z} : Finset (Fin N)) = insert y {z} := rfl
            _ = insert y (e.erase y) := by rw [hz_eq]
            _ = e := Finset.insert_erase hy_e
        exact ⟨z, ⟨hzy, he_eq ▸ he_B⟩, he_eq⟩
      · rintro ⟨z, ⟨_, hyz_B⟩, rfl⟩
        exact ⟨hyz_B, Finset.mem_insert_self y {z}⟩
    have hInj : Set.InjOn (fun z : Fin N => ({y, z} : Finset (Fin N))) (Nhd y) := by
      intro z₁ hz₁ z₂ _ hEq
      dsimp only at hEq
      have hz₁_ne : z₁ ≠ y := (Finset.mem_filter.mp hz₁).2.1
      have hmem : z₁ ∈ ({y, z₂} : Finset (Fin N)) := by
        rw [← hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z₁)
      rcases Finset.mem_insert.mp hmem with rfl | hSing
      · exact absurd rfl hz₁_ne
      · exact Finset.mem_singleton.mp hSing
    have h2 := hDeg2 y hy
    rw [hEqImg, Finset.card_image_of_injOn hInj] at h2
    exact h2

  let DirE : Fin N × Fin N → Prop :=
    fun q => q.1 ≠ q.2 ∧ ({q.1, q.2} : Finset (Fin N)) ∈ B
  let S : Fin N → Fin N → Finset (Fin N) := fun x y => (Nhd y).erase x
  let rev : Fin N × Fin N → Fin N × Fin N := fun q => (q.2, q.1)
  let step : Fin N × Fin N → Fin N × Fin N :=
    fun q => (q.2, if h : (S q.1 q.2).Nonempty then (S q.1 q.2).min' h else q.2)

  have hStep_props : ∀ {q : Fin N × Fin N}, DirE q →
      DirE (step q) ∧
      (step q).2 ≠ q.1 ∧
      Nhd q.2 = {q.1, (step q).2} ∧
      step (rev (step q)) = rev q := by
    rintro ⟨x, y⟩ ⟨hxy, hxy_B⟩
    have hy_B : ∃ e ∈ B, y ∈ e :=
      ⟨{x, y}, hxy_B, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    have hx_nhd : x ∈ Nhd y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy, ?_⟩
      rwa [Finset.pair_comm]
    have hS_card1 : (S x y).card = 1 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hx_nhd, hNhd_card hy_B]
    have hS_ne : (S x y).Nonempty := Finset.card_pos.mp (by omega)
    let z : Fin N := (S x y).min' hS_ne
    have hStep_eq : step (x, y) = (y, z) := by
      dsimp only [step, z]
      simp only [hS_ne, ↓reduceDIte]
    have hz_mem : z ∈ S x y := Finset.min'_mem (S x y) hS_ne
    have hzx : z ≠ x := (Finset.mem_erase.mp hz_mem).1
    have hz_nhd : z ∈ Nhd y := (Finset.mem_erase.mp hz_mem).2
    rcases (Finset.mem_filter.mp hz_nhd).2 with ⟨hzy, hyz_B⟩
    have hS_eq : S x y = {z} := by
      symm
      exact Finset.eq_of_subset_of_card_le
        (fun w hw => (Finset.mem_singleton.mp hw) ▸ hz_mem)
        (by rw [hS_card1]; simp)
    have hNhd_eq : Nhd y = {x, z} := by
      calc Nhd y = insert x (S x y) := (Finset.insert_erase hx_nhd).symm
        _ = {x, z} := by rw [hS_eq]
    have hS_rev : S z y = {x} := by
      dsimp only [S]
      rw [hNhd_eq, Finset.pair_comm]
      exact Finset.erase_insert (fun h => hzx (Finset.mem_singleton.mp h))
    have hS_rev_ne : (S z y).Nonempty := by rw [hS_rev]; exact Finset.singleton_nonempty x
    have hMin_rev : (S z y).min' hS_rev_ne = x := by
      have hSub_x : S z y ⊆ {x} := by rw [hS_rev]
      exact Finset.mem_singleton.mp (hSub_x (Finset.min'_mem (S z y) hS_rev_ne))
    have hInv : step (rev (step (x, y))) = rev (x, y) := by
      rw [hStep_eq]
      dsimp only [rev, step]
      simp only [hS_rev_ne, ↓reduceDIte, hMin_rev]
    rw [hStep_eq]
    exact ⟨⟨hzy.symm, hyz_B⟩, hzx, hNhd_eq, by rw [← hStep_eq]; exact hInv⟩

  have hStep_inj : ∀ {q₁ q₂ : Fin N × Fin N}, DirE q₁ → DirE q₂ →
      step q₁ = step q₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hEq
    have h1 := (hStep_props hq₁).2.2.2
    have h2 := (hStep_props hq₂).2.2.2
    have h3 : step (rev (step q₁)) = step (rev (step q₂)) := by rw [hEq]
    rw [h1, h2] at h3
    exact Prod.ext (congr_arg Prod.snd h3) (congr_arg Prod.fst h3)

  rcases hBdryNe with ⟨e₀, he₀⟩
  rcases Finset.card_eq_two.mp (hBdryEdge_card2 he₀) with ⟨v₀, v₁, hv₀₁, rfl⟩
  let p₀ : Fin N × Fin N := (v₀, v₁)
  let p : ℕ → Fin N × Fin N := fun n => (step^[n]) p₀
  have hp_zero : p 0 = p₀ := rfl
  have hp_succ : ∀ n : ℕ, p (n + 1) = step (p n) :=
    fun n => Function.iterate_succ_apply' step n p₀
  have hDir_p : ∀ n : ℕ, DirE (p n) := by
    intro n
    induction n with
    | zero => exact ⟨hv₀₁, he₀⟩
    | succ n ih => rw [hp_succ]; exact (hStep_props ih).1

  have hCancel : ∀ {a d : ℕ}, p (a + d) = p a → p d = p 0 := by
    intro a
    induction a with
    | zero =>
        intro d hd
        simpa only [Nat.zero_add] using hd
    | succ a ih =>
        intro d hd
        have hd' : step (p (a + d)) = step (p a) := by
          rw [← hp_succ, ← hp_succ]
          simpa only [Nat.succ_add] using hd
        exact ih (hStep_inj (hDir_p (a + d)) (hDir_p a) hd')

  have hNoRev_fwd : ∀ d : ℕ, ∀ a : ℕ, p a ≠ rev (p (a + d)) := by
    intro d
    refine Nat.strong_induction_on d ?_
    intro d ih a hEq
    match d with
    | 0 =>
        have h1 : (p a).1 = (p a).2 := congr_arg Prod.fst hEq
        exact (hDir_p a).1 h1
    | 1 =>
        rw [hp_succ] at hEq
        have h1 : (p a).1 = (step (p a)).2 := congr_arg Prod.fst hEq
        exact (hStep_props (hDir_p a)).2.1 h1.symm
    | d' + 2 =>
        have hIdx : a + (d' + 2) = ((a + 1) + d') + 1 := by omega
        rw [hIdx, hp_succ] at hEq
        have hStepEq : p (a + 1) = rev (p ((a + 1) + d')) := by
          calc p (a + 1) = step (p a) := hp_succ a
            _ = step (rev (step (p ((a + 1) + d')))) := by rw [hEq]
            _ = rev (p ((a + 1) + d')) := (hStep_props (hDir_p ((a + 1) + d'))).2.2.2
        exact ih d' (by omega) (a + 1) hStepEq

  have hNoRev : ∀ a b : ℕ, p a ≠ rev (p b) := by
    intro a b hEq
    rcases le_or_gt a b with hab | hba
    · have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      rw [hb] at hEq
      exact hNoRev_fwd (b - a) a hEq
    · have ha : a = b + (a - b) := (Nat.add_sub_of_le (le_of_lt hba)).symm
      have hEq' : p b = rev (p a) :=
        Prod.ext (congr_arg Prod.snd hEq).symm (congr_arg Prod.fst hEq).symm
      rw [ha] at hEq'
      exact hNoRev_fwd (a - b) b hEq'

  have hex_pos : ∃ m : ℕ, 0 < m ∧ p m = p 0 := by
    rcases Finite.exists_ne_map_eq_of_infinite p with ⟨a, b, hab_ne, hab_eq⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have hb : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hlt)
      exact hCancel (by rw [hb, hab_eq])
    · exact absurd rfl hab_ne
    · refine ⟨a - b, by omega, ?_⟩
      have ha : b + (a - b) = a := Nat.add_sub_of_le (le_of_lt hgt)
      exact hCancel (by rw [ha, hab_eq])

  let M : ℕ := Nat.find hex_pos
  have hM_spec : 0 < M ∧ p M = p 0 := Nat.find_spec hex_pos
  have hM_pos : 0 < M := hM_spec.1
  have hM_per : p M = p 0 := hM_spec.2
  have hM_min : ∀ {m : ℕ}, m < M → ¬ (0 < m ∧ p m = p 0) :=
    fun hm => Nat.find_min hex_pos hm

  have hM_ge3 : 3 ≤ M := by
    have hne1 : M ≠ 1 := by
      intro h1
      have hp1 : p 1 = p 0 := h1 ▸ hM_per
      rw [hp_succ 0] at hp1
      have hf : (p 0).2 = (p 0).1 := congr_arg Prod.fst hp1
      exact (hDir_p 0).1 hf.symm
    have hne2 : M ≠ 2 := by
      intro h2
      have hp2 : p 2 = p 0 := h2 ▸ hM_per
      rw [hp_succ 1, hp_succ 0] at hp2
      have hf : (step (p 0)).2 = (p 0).1 := congr_arg Prod.fst hp2
      exact (hStep_props (hDir_p 0)).2.1 hf
    omega

  let x : ℕ → Fin N := fun n => (p n).1
  have hp_snd : ∀ n : ℕ, (p n).2 = x (n + 1) := by
    intro n
    dsimp only [x]
    rw [hp_succ]
  have hx_M : x M = x 0 := congr_arg Prod.fst hM_per
  have hx_mod_succ : ∀ i < M, x ((i + 1) % M) = x (i + 1) := by
    intro i hi
    by_cases hi1 : i + 1 < M
    · rw [Nat.mod_eq_of_lt hi1]
    · have hiM : i + 1 = M := by omega
      rw [hiM, Nat.mod_self, hx_M]

  have hPred_Nhd : ∀ {i : ℕ}, i < M →
      let i' := if i = 0 then M - 1 else i - 1
      i' < M ∧ p (i' + 1) = p i ∧ (p i').2 = x i ∧ Nhd (x i) = {x i', x (i + 1)} := by
    intro i hi
    dsimp only
    let i' := if i = 0 then M - 1 else i - 1
    have hi'_lt : i' < M := by dsimp only [i']; split_ifs <;> omega
    have hpi' : p (i' + 1) = p i := by
      dsimp only [i']
      split_ifs with h0
      · subst h0
        have hM1 : M - 1 + 1 = M := by omega
        rw [hM1, hM_per]
      · have hi1 : i - 1 + 1 = i := by omega
        rw [hi1]
    have hsnd_i' : (p i').2 = x i := by
      rw [hp_snd i']
      exact congr_arg Prod.fst hpi'
    have hstep_i' : step (p i') = p i := by
      rw [← hp_succ i', hpi']
    have hNhd_i : Nhd (x i) = {x i', x (i + 1)} := by
      rw [← hsnd_i', (hStep_props (hDir_p i')).2.2.1, hstep_i', hp_snd i]
    exact ⟨hi'_lt, hpi', hsnd_i', hNhd_i⟩

  let cyc : List (Fin N) := (List.range M).map x
  have hCyc_len : cyc.length = M := by
    dsimp only [cyc]
    rw [List.length_map, List.length_range]

  have hCyc_nodup : cyc.Nodup := by
    have hLt_ne : ∀ {i j : ℕ}, i < j → j < M → x i ≠ x j := by
      intro i j hij hj hEq_x
      obtain ⟨_, _, hsnd_i', hNhd_i⟩ := hPred_Nhd (Nat.lt_trans hij hj)
      let i' := if i = 0 then M - 1 else i - 1
      have hxj1_nhd : x (j + 1) ∈ Nhd (x j) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hp_snd j]
          exact (hDir_p j).1.symm
        · rw [← hp_snd j]
          exact (hDir_p j).2
      rw [← hEq_x, hNhd_i] at hxj1_nhd
      rcases Finset.mem_insert.mp hxj1_nhd with hEq_i' | hSing
      · have hRevEq : p j = rev (p i') := by
          apply Prod.ext
          · change x j = (p i').2
            rw [hsnd_i', hEq_x]
          · change (p j).2 = x i'
            rw [hp_snd j, hEq_i']
        exact hNoRev j i' hRevEq
      · have hEq_succ : x (j + 1) = x (i + 1) := Finset.mem_singleton.mp hSing
        have hp_eq : p j = p i := by
          apply Prod.ext
          · exact hEq_x.symm
          · rw [hp_snd j, hp_snd i, hEq_succ]
        have hj_idx : i + (j - i) = j := Nat.add_sub_of_le (le_of_lt hij)
        have hPer_ji : p (j - i) = p 0 := hCancel (by rw [hj_idx, hp_eq])
        exact hM_min (m := j - i) (by omega) ⟨by omega, hPer_ji⟩
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro i hi j hj hEq
    have hiM : i < M := List.mem_range.mp hi
    have hjM : j < M := List.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hEq (hLt_ne hlt hjM)
    · rfl
    · exact absurd hEq.symm (hLt_ne hgt hiM)

  have hCyc_edges : ∀ k : Fin cyc.length,
      ({cyc[k.val]'k.isLt,
        cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)) ∈ B := by
    intro k
    have hkM : k.val < M := hCyc_len ▸ k.isLt
    have hget0 : cyc[k.val]'k.isLt = x k.val := by
      dsimp only [cyc]
      simp [List.getElem_map, List.getElem_range]
    have hget1 : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
        x (k.val + 1) := by
      have hmod : (k.val + 1) % cyc.length = (k.val + 1) % M :=
        congr_arg ((k.val + 1) % ·) hCyc_len
      have hmap : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          x ((k.val + 1) % M) := by
        dsimp only [cyc]
        rw [List.getElem_map, List.getElem_range, hmod]
      rw [hmap, hx_mod_succ k.val hkM]
    rw [hget0, hget1, ← hp_snd k.val]
    exact (hDir_p k.val).2

  have hCyc_verts : ∀ v : Fin N, v ∈ cyc ↔ ∃ e ∈ B, v ∈ e := by
    intro v
    constructor
    · intro hv_cyc
      rcases List.mem_map.mp hv_cyc with ⟨k, _, rfl⟩
      exact ⟨{(p k).1, (p k).2}, (hDir_p k).2, Finset.mem_insert_self _ _⟩
    · intro hv_B
      have hv₀_cyc : v₀ ∈ cyc :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hM_pos, rfl⟩
      have hv₀_B : ∃ e ∈ B, v₀ ∈ e :=
        ⟨{v₀, v₁}, he₀, Finset.mem_insert_self _ _⟩
      have hCyc_step : ∀ {a b : Fin N}, a ∈ cyc → adjB a b → b ∈ cyc := by
        intro a b ha_cyc ⟨e, he_B, ha_e, hb_e⟩
        by_cases hba : b = a
        · subst hba; exact ha_cyc
        · rcases List.mem_map.mp ha_cyc with ⟨i, hi_rng, rfl⟩
          have hiM : i < M := List.mem_range.mp hi_rng
          have hab_sub : ({x i, b} : Finset (Fin N)) ⊆ e := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ha_e
            · rw [Finset.mem_singleton.mp hz']; exact hb_e
          have hab_eq : ({x i, b} : Finset (Fin N)) = e :=
            Finset.eq_of_subset_of_card_le hab_sub
              (by rw [hBdryEdge_card2 he_B, Finset.card_pair (Ne.symm hba)])
          have hb_nhd : b ∈ Nhd (x i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba, hab_eq.symm ▸ he_B⟩
          obtain ⟨hi'_lt, _, _, hNhd_i⟩ := hPred_Nhd hiM
          rw [hNhd_i] at hb_nhd
          rcases Finset.mem_insert.mp hb_nhd with rfl | hSing
          · exact List.mem_map.mpr ⟨_, List.mem_range.mpr hi'_lt, rfl⟩
          · rw [Finset.mem_singleton.mp hSing, ← hx_mod_succ i hiM]
            exact List.mem_map.mpr ⟨(i + 1) % M,
              List.mem_range.mpr (Nat.mod_lt _ hM_pos), rfl⟩
      have hWalk_cyc : ∀ {w : Fin N}, Relation.ReflTransGen adjB v₀ w → w ∈ cyc := by
        intro w hw
        induction hw with
        | refl => exact hv₀_cyc
        | tail _ hab ih => exact hCyc_step ih hab
      exact hWalk_cyc (hBdryConn v₀ hv₀_B v hv_B)

  exact ⟨hDisk, ⟨cyc, hCyc_len ▸ hM_ge3, hCyc_nodup, hCyc_verts, hCyc_edges⟩⟩


theorem sd2_edge_and_vert_link_hemisphere_pre_disks : ∀ (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
      IsLocalCombMan3 M K₀ →
      (sgn = 1 ∨ sgn = -1) →
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ v ∈ V_S₀, ∃ τ ∈ S₀, v ∈ dTriFinset τ) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) →
      (∀ τ ∈ S₀, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀) →
      (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      (∀ v ∈ V_S₀, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let lkTris_s := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
        IsSimpleGraphConn (surf2Verts K₀.n lkTris_s) lkTris_s) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2))) →
      (∀ v ∈ V_S₀,
        let V_Γ := Finset.univ.filter
          (fun u => u ≠ v ∧ ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ ∧ u ∈ V_S₀);
        let E_Γ := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ v ∈ f);
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
            (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
            (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 0))) →
      (∀ τ ∈ S₀, ∃! u_τ : Fin (combSd K₀).n,
        u_τ ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn (dTriFinset τ)) ∧
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card = 3 →
        sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1) ∧
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        sd2PosetChi K₀ V_S₀ sideOfSimp sgn e = 1 ∧
        ∃ W_e : List (Fin (combSd K₀).n),
          2 ≤ W_e.length ∧ W_e.Nodup ∧
          (∀ u : Fin (combSd K₀).n, u ∈ W_e ↔ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e) ∧
          (∀ β : Finset (Fin (combSd K₀).n), β.card = 2 →
            (β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e ↔
              ∃ (k : ℕ) (hk : k + 1 < W_e.length),
                β = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk}))) ∧
      (∀ v ∈ V_S₀,
        let D_pos := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = 1)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
        let D_neg := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = -1)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
        let D_sgn := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
        let V_γ : Finset (Fin K₀.n) := (surf2Verts K₀.n D_sgn) ∩ V_S₀;
        let S_act : Finset (Finset (Fin K₀.n)) :=
          (D_sgn.toFinset.biUnion (fun T => T.powerset.erase ∅)).filter (fun s => ¬ (s ⊆ V_γ));
        let rawChains : Finset (Finset (Finset (Fin K₀.n))) :=
          (S_act.powerset.erase ∅).filter (fun C => ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a);
        IsSd2CombPreDisk2 K₀.n D_pos ∧
        IsSd2CombPreDisk2 K₀.n D_neg ∧
        (((surf2Verts K₀.n D_pos).card : ℤ) - ((surf2Edges K₀.n D_pos).card : ℤ) +
          (D_pos.length : ℤ)) +
        (((surf2Verts K₀.n D_neg).card : ℤ) - ((surf2Edges K₀.n D_neg).card : ℤ) +
          (D_neg.length : ℤ)) = 2 ∧
        (∀ T ∈ D_sgn, ¬ (T ⊆ V_γ)) ∧
        (∀ e ∈ surf2Edges K₀.n D_sgn, e ⊆ V_γ → e ∈ surf2BdryEdges K₀.n D_sgn) ∧
        (∀ u ∈ V_γ, ∃ e ∈ surf2BdryEdges K₀.n D_sgn, u ∈ e) ∧
        ∃ ι_v : Finset (Fin K₀.n) → Fin (combSd K₀).n,
          Set.InjOn ι_v (↑S_act : Set (Finset (Fin K₀.n))) ∧
          sd2PosetSimps K₀ V_S₀ sideOfSimp sgn {v} =
            rawChains.image (fun C => C.image ι_v)) :=
by
 have part1_order_chains :
    ∀ (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
      IsLocalCombMan3 M K₀ →
      (sgn = 1 ∨ sgn = -1) →
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) →
      (∀ τ ∈ S₀, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) ∧
      (let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin;
       ∀ (σ : Finset (Fin K₀.n)) (β : Finset (Fin (combSd K₀).n)),
         β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ ↔
           β.Nonempty ∧
           β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ ∧
           ∀ u₁ ∈ β, ∀ u₂ ∈ β,
             (eV₁.symm u₁).1 ⊆ (eV₁.symm u₂).1 ∨
             (eV₁.symm u₂).1 ⊆ (eV₁.symm u₁).1) ∧
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
        ∀ s : ℝ, (s = 1 ∨ s = -1) →
          ∃ t₀ ∈ K₀.tets,
            f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
            (∀ w ∈ tetFinset t₀ \ f, w ∉ V_S₀) ∧
            ∀ t' ∈ K₀.tets, f ⊆ tetFinset t' → sideOfSimp (tetFinset t') = s → t' = t₀) ∧
      (∀ τ ∈ S₀, ∃! u_τ : Fin (combSd K₀).n,
        u_τ ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn (dTriFinset τ)) ∧
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card = 3 →
        sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1) ∧
      (∀ v ∈ V_S₀,
        let D_sgn := (K₀.tets.filter (fun t =>
          @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
        let V_γ : Finset (Fin K₀.n) := (surf2Verts K₀.n D_sgn) ∩ V_S₀;
        let S_act : Finset (Finset (Fin K₀.n)) :=
          (D_sgn.toFinset.biUnion (fun T => T.powerset.erase ∅)).filter (fun s => ¬ (s ⊆ V_γ));
        let rawChains : Finset (Finset (Finset (Fin K₀.n))) :=
          (S_act.powerset.erase ∅).filter (fun C => ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a);
        ∃ ι_v : Finset (Fin K₀.n) → Fin (combSd K₀).n,
          Set.InjOn ι_v (↑S_act : Set (Finset (Fin K₀.n))) ∧
          sd2PosetSimps K₀ V_S₀ sideOfSimp sgn {v} =
            rawChains.image (fun C => C.image ι_v)) := by
  intro M K₀ V_S₀ S₀ sideOfSimp sgn hLoc hSgn hTri3 hNo4 hSimp3 hCoOri hSideMono
  have hOfDec : ∀ {p : Prop} {inst : Decidable p}, @decide p inst = true → p :=
    fun {p} {inst} h => @of_decide_eq_true p inst h
  have hSimpIff : ∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s := by
    intro s
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, CombMan3.isSimplexOf, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨t, ht, hne, hsub⟩; exact ⟨hne, t, ht, hsub⟩
    · rintro ⟨hne, t, ht, hsub⟩; exact ⟨t, ht, hne, hsub⟩
  have hCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) :=
      hLoc.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₀.pos t.2.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₀.pos t.2.2.2 - K₀.pos t.1)
          (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.2 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by
        dsimp [det3Vec]; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
  have hStepDown : ∀ (C : Finset (Finset (Fin K₀.n)))
      (hChain : ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a)
      (k : ℕ) (hk : 1 ≤ k) (F : Finset (Fin K₀.n)) (hFcard : F.card = k + 1)
      (hFsub : ∀ a ∈ C, a.card ≤ k + 1 → a ⊆ F),
      ∃ F' : Finset (Fin K₀.n), F'.card = k ∧ F' ⊆ F ∧
        (∀ a ∈ C, a.card ≤ k → a ⊆ F') := by
    intro C hChain k hk F hFcard hFsub
    let C_le := C.filter (fun a => a.card ≤ k)
    by_cases hne : C_le.Nonempty
    · obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := C_le.exists_max_image (fun a => a.card) hne
      obtain ⟨ha₀C, ha₀_le⟩ := Finset.mem_filter.mp ha₀_mem
      have ha₀_sub : a₀ ⊆ F := hFsub a₀ ha₀C (by omega)
      have ha₀_ssub : a₀ ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨ha₀_sub, by
        intro heq; rw [heq] at ha₀_le; omega⟩
      obtain ⟨x, hxF, hxa₀⟩ := Finset.exists_of_ssubset ha₀_ssub
      refine ⟨F.erase x, ?_, Finset.erase_subset x F, ?_⟩
      · rw [Finset.card_erase_of_mem hxF]; omega
      · intro b hbC hble
        have hb_mem : b ∈ C_le := Finset.mem_filter.mpr ⟨hbC, hble⟩
        have hb_le_a₀ : b.card ≤ a₀.card := ha₀_max b hb_mem
        have hb_sub_a₀ : b ⊆ a₀ := by
          rcases hChain b hbC a₀ ha₀C with h1 | h2
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2 hb_le_a₀) ▸ Finset.Subset.rfl
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun hzx => hxa₀ (hzx ▸ hb_sub_a₀ hz), ha₀_sub (hb_sub_a₀ hz)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxF⟩ := hFne
      refine ⟨F.erase x, ?_, Finset.erase_subset x F, ?_⟩
      · rw [Finset.card_erase_of_mem hxF]; omega
      · intro b hbC hble
        have hb_mem : b ∈ C_le := Finset.mem_filter.mpr ⟨hbC, hble⟩
        simp [hne] at hb_mem
  let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
  have hTetMem4 : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) (x : Fin n),
      x ∈ tetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro n q x
    simp [tetFinset]
  have hExistsMap : ∀ {α γ : Type} {f : α → γ} {xs : List α} {P : γ → Prop} (x₀ : α),
      x₀ ∈ xs → P (f x₀) → ∃ y ∈ List.map f xs, P y :=
    fun x₀ hx₀ hP => ⟨_, List.mem_map_of_mem hx₀, hP⟩
  have hPosetSimpsIff : ∀ (σ : Finset (Fin K₀.n)) (β : Finset (Fin (combSd K₀).n)),
      β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ ↔
        β.Nonempty ∧
        β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ ∧
        ∀ u₁ ∈ β, ∀ u₂ ∈ β,
          (eV₁.symm u₁).1 ⊆ (eV₁.symm u₂).1 ∨
          (eV₁.symm u₂).1 ⊆ (eV₁.symm u₁).1 := by
    intro σ β
    constructor
    · intro hβ
      simp only [sd2PosetSimps, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_erase, Finset.mem_powerset] at hβ
      obtain ⟨⟨t₁, ht₁, hβ_ne, hβ_sub_t₁⟩, hβ_verts⟩ := hβ
      refine ⟨Finset.nonempty_iff_ne_empty.mpr hβ_ne, hβ_verts, ?_⟩
      dsimp only [combSd] at ht₁
      rcases List.mem_map.mp ht₁ with ⟨⟨F, hF⟩, _, rfl⟩
      have hIsF : IsCombFlag4 F := by
        simp only [Finset.mem_biUnion, List.mem_toFinset] at hF
        rcases hF with ⟨t, _, hFt⟩
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).2
      have hF12 : F.1 ⊆ F.2.1 := hIsF.2.2.2.2.1
      have hF23 : F.2.1 ⊆ F.2.2.1 := hIsF.2.2.2.2.2.1
      have hF34 : F.2.2.1 ⊆ F.2.2.2 := hIsF.2.2.2.2.2.2
      have hF13 : F.1 ⊆ F.2.2.1 := Finset.Subset.trans hF12 hF23
      have hF14 : F.1 ⊆ F.2.2.2 := Finset.Subset.trans hF13 hF34
      have hF24 : F.2.1 ⊆ F.2.2.2 := Finset.Subset.trans hF23 hF34
      have hInF : ∀ u ∈ β, (eV₁.symm u).1 = F.1 ∨ (eV₁.symm u).1 = F.2.1 ∨
          (eV₁.symm u).1 = F.2.2.1 ∨ (eV₁.symm u).1 = F.2.2.2 := by
        intro u hu
        have hut := hβ_sub_t₁ hu
        split_ifs at hut <;>
        · rcases (hTetMem4 _ u).mp hut with hu_eq | hu_eq | hu_eq | hu_eq
          · left
            exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
              (congrArg Subtype.val (eV₁.symm_apply_apply _))
          · first
            | (right; left; exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
                (congrArg Subtype.val (eV₁.symm_apply_apply _)))
            | (right; right; left; exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
                (congrArg Subtype.val (eV₁.symm_apply_apply _)))
          · first
            | (right; right; left; exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
                (congrArg Subtype.val (eV₁.symm_apply_apply _)))
            | (right; left; exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
                (congrArg Subtype.val (eV₁.symm_apply_apply _)))
          · right; right; right
            exact (congrArg (fun x : Fin (combSd K₀).n => (eV₁.symm x).1) hu_eq).trans
              (congrArg Subtype.val (eV₁.symm_apply_apply _))
      intro u₁ hu₁ u₂ hu₂
      rcases hInF u₁ hu₁ with h₁ | h₁ | h₁ | h₁ <;>
        rcases hInF u₂ hu₂ with h₂ | h₂ | h₂ | h₂ <;>
        rw [h₁, h₂] <;>
        first
        | exact Or.inl Finset.Subset.rfl
        | exact Or.inl hF12 | exact Or.inr hF12
        | exact Or.inl hF23 | exact Or.inr hF23
        | exact Or.inl hF34 | exact Or.inr hF34
        | exact Or.inl hF13 | exact Or.inr hF13
        | exact Or.inl hF14 | exact Or.inr hF14
        | exact Or.inl hF24 | exact Or.inr hF24
    · rintro ⟨hβ_ne, hβ_verts, hβ_chain⟩
      let η : Fin (combSd K₀).n → Finset (Fin K₀.n) := fun u => (eV₁.symm u).1
      obtain ⟨u_max, hu_max, hmax⟩ := β.exists_max_image (fun u => (η u).card) hβ_ne
      have hsub_max : ∀ u ∈ β, η u ⊆ η u_max := by
        intro u hu
        rcases hβ_chain u hu u_max hu_max with h1 | h2
        · exact h1
        · have heq : η u_max = η u := Finset.eq_of_subset_of_card_le h2 (hmax u hu)
          rw [heq]
      obtain ⟨_, t₀, ht₀, hu_max_t₀⟩ := (hSimpIff (η u_max)).mp (eV₁.symm u_max).2
      let s₄ := tetFinset t₀
      have hs₄_card : s₄.card = 4 := hCard4 t₀ ht₀
      let C := β.image η
      have hC_chain : ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
        exact hβ_chain u₁ hu₁ u₂ hu₂
      have hC_props : ∀ a ∈ C, 1 ≤ a.card ∧ a ⊆ s₄ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        have hne_u : (η u).Nonempty := ((hSimpIff (η u)).mp (eV₁.symm u).2).1
        exact ⟨Finset.card_pos.mpr hne_u, Finset.Subset.trans (hsub_max u hu) hu_max_t₀⟩
      obtain ⟨F₃, hF₃_card, hF₃_sub, hF₃_all⟩ := hStepDown C hC_chain 3 (by omega) s₄
        (by omega) (fun a ha _ => (hC_props a ha).2)
      obtain ⟨F₂, hF₂_card, hF₂_sub, hF₂_all⟩ := hStepDown C hC_chain 2 (by omega) F₃
        (by omega) hF₃_all
      obtain ⟨F₁, hF₁_card, hF₁_sub, hF₁_all⟩ := hStepDown C hC_chain 1 (by omega) F₂
        (by omega) hF₂_all
      let F := (F₁, F₂, F₃, s₄)
      have hIsF : IsCombFlag4 F :=
        ⟨hF₁_card, hF₂_card, hF₃_card, hs₄_card, hF₁_sub, hF₂_sub, hF₃_sub⟩
      have hF₁_s₄ : F₁ ⊆ s₄ := Finset.Subset.trans hF₁_sub (Finset.Subset.trans hF₂_sub hF₃_sub)
      have hF₂_s₄ : F₂ ⊆ s₄ := Finset.Subset.trans hF₂_sub hF₃_sub
      let flagsOfTet (q : Finset (Fin K₀.n)) :=
        @Finset.filter _ IsCombFlag4 (Classical.decPred _)
          (q.powerset ×ˢ (q.powerset ×ˢ (q.powerset ×ˢ {q})))
      let allFlags := K₀.tets.toFinset.biUnion (fun t => flagsOfTet (tetFinset t))
      have hF_all : F ∈ allFlags := by
        refine Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀, ?_⟩
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨?_, hIsF⟩
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨hF₁_s₄, hF₂_s₄, hF₃_sub, rfl⟩
      have ht₁_ex : ∃ t₁ ∈ (combSd K₀).tets, β ⊆ tetFinset t₁ := by
        dsimp only [combSd]
        refine hExistsMap (⟨F, hF_all⟩ : {x // x ∈ allFlags})
          (Finset.mem_toList.mpr (Finset.mem_attach _ _)) ?_
        intro u hu
        have haC : η u ∈ C := Finset.mem_image_of_mem η hu
        obtain ⟨h1_le, h_sub_s4⟩ := hC_props (η u) haC
        have h_le_4 : (η u).card ≤ 4 := hs₄_card ▸ Finset.card_le_card h_sub_s4
        have hCases : (η u).card = 1 ∨ (η u).card = 2 ∨ (η u).card = 3 ∨ (η u).card = 4 := by omega
        have hMatch : η u = F₁ ∨ η u = F₂ ∨ η u = F₃ ∨ η u = s₄ := by
          rcases hCases with hc | hc | hc | hc
          · exact Or.inl (Finset.eq_of_subset_of_card_le (hF₁_all (η u) haC (by omega)) (by omega))
          · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (hF₂_all (η u) haC (by omega)) (by omega)))
          · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (hF₃_all (η u) haC (by omega)) (by omega))))
          · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le h_sub_s4 (by omega))))
        split_ifs <;>
        · apply (hTetMem4 _ u).mpr
          dsimp only [F]
          rcases hMatch with hm | hm | hm | hm
          · left
            exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm))
          · first
            | (right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm)))
            | (right; right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm)))
          · first
            | (right; right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm)))
            | (right; left; exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm)))
          · right; right; right
            exact (eV₁.apply_symm_apply u).symm.trans (congrArg eV₁ (Subtype.ext hm))
      obtain ⟨t₁, ht₁_mem, hβ_sub_t₁⟩ := ht₁_ex
      simp only [sd2PosetSimps, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_erase, Finset.mem_powerset]
      exact ⟨⟨t₁, ht₁_mem, Finset.nonempty_iff_ne_empty.mp hβ_ne, hβ_sub_t₁⟩, hβ_verts⟩
  have hTetsNodup : K₀.tets.Nodup := List.Nodup.of_map tetFinset hLoc.2.1
  have hUniqTet3 : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ t₀ ∈ K₀.tets,
          f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
          (∀ w ∈ tetFinset t₀ \ f, w ∉ V_S₀) ∧
          ∀ t' ∈ K₀.tets, f ⊆ tetFinset t' → sideOfSimp (tetFinset t') = s → t' = t₀ := by
    intro f hf3 hf_simp hf_sub s hs
    obtain ⟨τ, hτ, rfl⟩ := (hSimp3 f hf3 hf_simp).mp hf_sub
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> [right; left] <;> norm_num
    have hs_ne : s ≠ -s := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨t₀, ht₀, hsub₀, hside₀, hout₀⟩ := hCoOri τ hτ s hs
    obtain ⟨t₁, ht₁, hsub₁, hside₁, _⟩ := hCoOri τ hτ (-s) hns
    have ht₀₁ : t₀ ≠ t₁ := fun heq => hs_ne
      (by linarith [hside₀, hside₁, congrArg (fun t => sideOfSimp (tetFinset t)) heq])
    refine ⟨t₀, ht₀, hsub₀, hside₀, hout₀, ?_⟩
    intro t' ht' hsub' hside'
    by_contra hne'
    have hne₁ : t' ≠ t₁ := fun heq => hs_ne
      (by linarith [hside', hside₁, congrArg (fun t => sideOfSimp (tetFinset t)) heq])
    let L := K₀.tets.filter (fun t => decide (dTriFinset τ ⊆ tetFinset t))
    have hL_nd : L.Nodup := hTetsNodup.filter _
    have hL_le : L.length ≤ 2 := by
      dsimp only [L]
      rcases hLoc.2.2.2.2.2.1 (dTriFinset τ) hf3 hf_simp with hlen | hlen <;> omega
    have hSub3 : ({t', t₀, t₁} : Finset _) ⊆ L.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨ht', decide_eq_true hsub'⟩
      · exact List.mem_filter.mpr ⟨ht₀, decide_eq_true hsub₀⟩
      · exact List.mem_filter.mpr ⟨ht₁, decide_eq_true hsub₁⟩
    have hCard3 : ({t', t₀, t₁} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne', hne₁]),
          Finset.card_insert_of_notMem (by simp [ht₀₁]),
          Finset.card_singleton]
    have h3_le : 3 ≤ L.length := by
      rw [← hCard3, ← List.toFinset_card_of_nodup hL_nd]
      exact Finset.card_le_card hSub3
    omega
  have hConj1 : ∀ τ ∈ S₀, ∃! u_τ : Fin (combSd K₀).n,
      u_τ ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn (dTriFinset τ) := by
    intro τ hτ
    let f := dTriFinset τ
    have hf3 : f.card = 3 := hTri3 τ hτ
    obtain ⟨t₀, ht₀, hsub₀, hside₀, _⟩ := hCoOri τ hτ sgn hSgn
    have hf_simp : K₀.isSimplexOf f := ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hsub₀⟩
    have hf_sub : f ⊆ V_S₀ := (hSimp3 f hf3 hf_simp).mpr ⟨τ, hτ, rfl⟩
    obtain ⟨t_s, ht_s, hsub_s, hside_s, _, huniq_s⟩ :=
      hUniqTet3 f hf3 hf_simp hf_sub sgn hSgn
    have hts_card : (tetFinset t_s).card = 4 := hCard4 t_s ht_s
    have hts_mem : tetFinset t_s ∈ combManSimps K₀ :=
      (hSimpIff _).mpr ⟨Finset.card_pos.mp (by omega), t_s, ht_s, Finset.Subset.rfl⟩
    let u_τ : Fin (combSd K₀).n := eV₁ ⟨tetFinset t_s, hts_mem⟩
    have hsymm_τ : (eV₁.symm u_τ).1 = tetFinset t_s :=
      congrArg Subtype.val (eV₁.symm_apply_apply ⟨tetFinset t_s, hts_mem⟩)
    refine ⟨u_τ, ?_, ?_⟩
    · simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      change f ⊂ (eV₁.symm u_τ).1 ∧ ¬ ((eV₁.symm u_τ).1 ⊆ V_S₀) ∧
        sideOfSimp (eV₁.symm u_τ).1 = sgn
      rw [hsymm_τ]
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub_s, ?_⟩, ?_, hside_s⟩
      · intro heq; rw [heq] at hf3; omega
      · intro hsubV; have := hNo4 (tetFinset t_s) hts_mem hsubV; omega
    · intro u hu
      simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hssub, _, hside_u⟩ := hu
      let η := (eV₁.symm u).1
      have hη_gt : 3 < η.card := hf3 ▸ Finset.card_lt_card hssub
      obtain ⟨_, t', ht', hη_sub⟩ := (hSimpIff η).mp (eV₁.symm u).2
      have hη_le : η.card ≤ 4 := (hCard4 t' ht') ▸ Finset.card_le_card hη_sub
      have hη_eq : η = tetFinset t' :=
        Finset.eq_of_subset_of_card_le hη_sub (by rw [hCard4 t' ht']; omega)
      have ht'_eq : t' = t_s :=
        huniq_s t' ht' (Finset.Subset.trans hssub.1 hη_sub) (hη_eq ▸ hside_u)
      apply eV₁.symm.injective
      apply Subtype.ext
      change η = (eV₁.symm u_τ).1
      rw [hsymm_τ, hη_eq, ht'_eq]
  have hConj2 : ∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card = 3 →
      sd2PosetChi K₀ V_S₀ sideOfSimp sgn σ = 1 := by
    intro σ hσ hσ_sub hσ3
    obtain ⟨τ, hτ, rfl⟩ := (hSimp3 σ hσ3 ((hSimpIff σ).mp hσ)).mp hσ_sub
    obtain ⟨u_τ, hu_τ, huniq_τ⟩ := hConj1 τ hτ
    have hVertsEq : sd2PosetVerts K₀ V_S₀ sideOfSimp sgn (dTriFinset τ) = {u_τ} := by
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun hu => huniq_τ u hu, fun h => h ▸ hu_τ⟩
    have hSimpsEq : sd2PosetSimps K₀ V_S₀ sideOfSimp sgn (dTriFinset τ) = {{u_τ}} := by
      ext β
      rw [hPosetSimpsIff, hVertsEq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hx⟩, hsub, _⟩
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun hy => Finset.mem_singleton.mp (hsub hy),
          fun hy => hy ▸ (Finset.mem_singleton.mp (hsub hx) ▸ hx)⟩
      · rintro rfl
        exact ⟨Finset.singleton_nonempty u_τ, Finset.Subset.rfl,
          fun u₁ hu₁ u₂ hu₂ => by
            rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
            exact Or.inl Finset.Subset.rfl⟩
    unfold sd2PosetChi
    rw [hSimpsEq, Finset.sum_singleton, Finset.card_singleton]
    norm_num
  have hChainBij : ∀ v ∈ V_S₀,
      let D_sgn := (K₀.tets.filter (fun t =>
        @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
      let V_γ : Finset (Fin K₀.n) := (surf2Verts K₀.n D_sgn) ∩ V_S₀;
      let S_act : Finset (Finset (Fin K₀.n)) :=
        (D_sgn.toFinset.biUnion (fun T => T.powerset.erase ∅)).filter (fun s => ¬ (s ⊆ V_γ));
      let rawChains : Finset (Finset (Finset (Fin K₀.n))) :=
        (S_act.powerset.erase ∅).filter (fun C => ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a);
      ∃ ι_v : Finset (Fin K₀.n) → Fin (combSd K₀).n,
        Set.InjOn ι_v (↑S_act : Set (Finset (Fin K₀.n))) ∧
        sd2PosetSimps K₀ V_S₀ sideOfSimp sgn {v} =
          rawChains.image (fun C => C.image ι_v) := by
    intro v hv D_sgn V_γ S_act rawChains
    obtain ⟨t_w, ht_w⟩ := List.exists_mem_of_ne_nil K₀.tets hLoc.1
    have ht_w_mem : tetFinset t_w ∈ combManSimps K₀ :=
      (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t_w ht_w]; omega), t_w, ht_w, Finset.Subset.rfl⟩
    have hn_pos : 0 < (combSd K₀).n := Finset.card_pos.mpr ⟨tetFinset t_w, ht_w_mem⟩
    let ι_v : Finset (Fin K₀.n) → Fin (combSd K₀).n := fun s =>
      if hs : insert v s ∈ combManSimps K₀ then eV₁ ⟨insert v s, hs⟩ else ⟨0, hn_pos⟩
    have hS_act_props : ∀ s ∈ S_act,
        v ∉ s ∧ insert v s ∈ combManSimps K₀ ∧
        ι_v s ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn {v} ∧
        (eV₁.symm (ι_v s)).1 = insert v s := by
      intro s hs_act
      simp only [S_act, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_erase, Finset.mem_powerset] at hs_act
      obtain ⟨⟨T, hT, hs_ne, hs_sub_T⟩, hs_not_Vg⟩ := hs_act
      rcases List.mem_map.mp hT with ⟨t₀, ht₀_filt, rfl⟩
      obtain ⟨ht₀, hdec₀⟩ := List.mem_filter.mp ht₀_filt
      obtain ⟨hv_t₀, hside_t₀⟩ := hOfDec hdec₀
      have hv_not_s : v ∉ s := fun hvs => by
        have := hs_sub_T hvs; simp at this
      have hins_sub : insert v s ⊆ tetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨hv_t₀, Finset.Subset.trans hs_sub_T Finset.sdiff_subset⟩
      have hins_mem : insert v s ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.insert_nonempty v s, t₀, ht₀, hins_sub⟩
      have hsymm : (eV₁.symm (ι_v s)).1 = insert v s := by
        dsimp only [ι_v]; rw [dif_pos hins_mem]
        exact congrArg Subtype.val (eV₁.symm_apply_apply _)
      have hs_verts : s ⊆ surf2Verts K₀.n D_sgn := by
        intro x hxs
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨tetFinset t₀ \ {v}, hT, hs_sub_T hxs⟩
      have hs_not_V : ¬ (s ⊆ V_S₀) := fun hsV =>
        hs_not_Vg (Finset.subset_inter hs_verts hsV)
      have hins_not_V : ¬ (insert v s ⊆ V_S₀) := fun hV =>
        hs_not_V (Finset.Subset.trans (Finset.subset_insert v s) hV)
      have hv_ssub : ({v} : Finset (Fin K₀.n)) ⊂ insert v s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s), ?_⟩
        intro heq
        obtain ⟨x, hxs⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
        have hxv : x = v := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hxs)
        exact hv_not_s (hxv ▸ hxs)
      have hins_inter : (insert v s ∩ V_S₀).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v s, hv⟩⟩
      have ht₀_mem : tetFinset t₀ ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₀ ht₀]; omega), t₀, ht₀, Finset.Subset.rfl⟩
      have hside_ins : sideOfSimp (insert v s) = sgn := by
        rw [hSideMono (insert v s) hins_mem (tetFinset t₀) ht₀_mem hins_sub hins_inter hins_not_V]
        exact hside_t₀
      refine ⟨hv_not_s, hins_mem, ?_, hsymm⟩
      simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      change {v} ⊂ (eV₁.symm (ι_v s)).1 ∧ ¬ ((eV₁.symm (ι_v s)).1 ⊆ V_S₀) ∧
        sideOfSimp (eV₁.symm (ι_v s)).1 = sgn
      rw [hsymm]
      exact ⟨hv_ssub, hins_not_V, hside_ins⟩
    have hInj : Set.InjOn ι_v (↑S_act : Set (Finset (Fin K₀.n))) := by
      intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨hv₁, _, _, hsymm₁⟩ := hS_act_props s₁ hs₁
      obtain ⟨hv₂, _, _, hsymm₂⟩ := hS_act_props s₂ hs₂
      have hins_eq : insert v s₁ = insert v s₂ := by
        rw [← hsymm₁, heq, hsymm₂]
      calc s₁ = (insert v s₁).erase v := (Finset.erase_insert hv₁).symm
        _ = (insert v s₂).erase v := by rw [hins_eq]
        _ = s₂ := Finset.erase_insert hv₂
    have hInvVert : ∀ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn {v},
        let s := (eV₁.symm u).1.erase v
        s ∈ S_act ∧ ι_v s = u := by
      intro u hu
      simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hv_ssub, hnot_V, hside_u⟩ := hu
      let η := (eV₁.symm u).1
      change {v} ⊂ η at hv_ssub
      change ¬ (η ⊆ V_S₀) at hnot_V
      change sideOfSimp η = sgn at hside_u
      have hv_in : v ∈ η := Finset.singleton_subset_iff.mp hv_ssub.1
      let s := η.erase v
      have hins_s : insert v s = η := Finset.insert_erase hv_in
      have hs_ne : s ≠ ∅ := by
        intro he
        apply hv_ssub.2
        rw [← hins_s, he]
        simp
      obtain ⟨_, t₀, ht₀, hη_sub⟩ := (hSimpIff η).mp (eV₁.symm u).2
      have ht₀_mem : tetFinset t₀ ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₀ ht₀]; omega), t₀, ht₀, Finset.Subset.rfl⟩
      have hη_inter : (η ∩ V_S₀).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv_in, hv⟩⟩
      have hside_t₀ : sideOfSimp (tetFinset t₀) = sgn := by
        rw [← hside_u]
        exact (hSideMono η (eV₁.symm u).2 (tetFinset t₀) ht₀_mem hη_sub hη_inter hnot_V).symm
      have hv_t₀ : v ∈ tetFinset t₀ := hη_sub hv_in
      have hT_mem : tetFinset t₀ \ {v} ∈ D_sgn := by
        refine List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, ?_⟩, rfl⟩
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨hv_t₀, hside_t₀⟩
      have hs_sub_T : s ⊆ tetFinset t₀ \ {v} := by
        intro x hxs
        obtain ⟨hxv, hxη⟩ := Finset.mem_erase.mp hxs
        exact Finset.mem_sdiff.mpr ⟨hη_sub hxη, by simp [hxv]⟩
      have hs_not_Vg : ¬ (s ⊆ V_γ) := by
        intro hsVg
        apply hnot_V
        rw [← hins_s]
        exact Finset.insert_subset_iff.mpr ⟨hv, Finset.Subset.trans hsVg Finset.inter_subset_right⟩
      have hs_act : s ∈ S_act := by
        simp only [S_act, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_erase, Finset.mem_powerset]
        exact ⟨⟨tetFinset t₀ \ {v}, hT_mem, hs_ne, hs_sub_T⟩, hs_not_Vg⟩
      refine ⟨hs_act, ?_⟩
      apply eV₁.symm.injective
      apply Subtype.ext
      rw [(hS_act_props s hs_act).2.2.2]
      exact hins_s
    refine ⟨ι_v, hInj, ?_⟩
    ext β
    rw [hPosetSimpsIff]
    constructor
    · rintro ⟨hβ_ne, hβ_verts, hβ_chain⟩
      let C := β.image (fun u => (eV₁.symm u).1.erase v)
      refine Finset.mem_image.mpr ⟨C, ?_, ?_⟩
      · simp only [rawChains, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        refine ⟨⟨Finset.nonempty_iff_ne_empty.mp (hβ_ne.image _), ?_⟩, ?_⟩
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
          exact (hInvVert u (hβ_verts hu)).1
        · intro a ha b hb
          rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
          rcases hβ_chain u₁ hu₁ u₂ hu₂ with h1 | h2
          · left; exact Finset.erase_subset_erase v h1
          · right; exact Finset.erase_subset_erase v h2
      · rw [Finset.image_image]
        ext u
        constructor
        · intro huC
          rcases Finset.mem_image.mp huC with ⟨w, hw, rfl⟩
          change ι_v ((eV₁.symm w).1.erase v) ∈ β
          rwa [(hInvVert w (hβ_verts hw)).2]
        · intro huβ
          exact Finset.mem_image.mpr ⟨u, huβ, (hInvVert u (hβ_verts huβ)).2⟩
    · intro hβ_img
      rcases Finset.mem_image.mp hβ_img with ⟨C, hC, rfl⟩
      simp only [rawChains, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset] at hC
      obtain ⟨⟨hC_ne, hC_sub⟩, hC_chain⟩ := hC
      refine ⟨(Finset.nonempty_iff_ne_empty.mpr hC_ne).image _, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
        exact (hS_act_props s (hC_sub hs)).2.2.1
      · intro u₁ hu₁ u₂ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨s₂, hs₂, rfl⟩
        rw [(hS_act_props s₁ (hC_sub hs₁)).2.2.2, (hS_act_props s₂ (hC_sub hs₂)).2.2.2]
        rcases hC_chain s₁ hs₁ s₂ hs₂ with h1 | h2
        · exact Or.inl (Finset.insert_subset_insert v h1)
        · exact Or.inr (Finset.insert_subset_insert v h2)
  exact ⟨hCard4, hPosetSimpsIff, hUniqTet3, hConj1, hConj2, hChainBij⟩

 have part4_vert_euler :
    ∀ (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (v : Fin K₀.n),
      IsLocalCombMan3 M K₀ →
      v ∈ V_S₀ →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) →
      (∀ τ ∈ S₀, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀) →
      (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2))) →
      (let V_Γ := Finset.univ.filter
         (fun u => u ≠ v ∧ ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ ∧ u ∈ V_S₀);
       let E_Γ := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ v ∈ f);
       (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
           (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 1) ∧
        ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b) →
           (V_Γ.card : ℤ) - (E_Γ.card : ℤ) = 0))) →
      let D_pos := (K₀.tets.filter (fun t =>
        @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = 1)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
      let D_neg := (K₀.tets.filter (fun t =>
        @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = -1)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
      (((surf2Verts K₀.n D_pos).card : ℤ) - ((surf2Edges K₀.n D_pos).card : ℤ) +
        (D_pos.length : ℤ)) +
      (((surf2Verts K₀.n D_neg).card : ℤ) - ((surf2Edges K₀.n D_neg).card : ℤ) +
        (D_neg.length : ℤ)) = 2 := by
  intro M K₀ V_S₀ S₀ sideOfSimp v hLoc hv hCard4 hNo4 hSimp3 hCoOri hSideVal hSideMono
    hEdgeDeg hVertGamma_v D_pos D_neg
  have hOfDec : ∀ {p : Prop} {inst : Decidable p}, @decide p inst = true → p :=
    fun {p} {inst} h => @of_decide_eq_true p inst h
  have hSimpIff : ∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s := by
    intro s
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, CombMan3.isSimplexOf, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨t, ht, hne, hsub⟩; exact ⟨hne, t, ht, hsub⟩
    · rintro ⟨hne, t, ht, hsub⟩; exact ⟨t, ht, hne, hsub⟩
  let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
  let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
    (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
  let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
  let V_Γ := Finset.univ.filter
    (fun u => u ≠ v ∧ ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ ∧ u ∈ V_S₀)
  let E_Γ := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ v ∈ f)
  have hTetSide : ∀ t ∈ K₀.tets, v ∈ tetFinset t →
      sideOfSimp (tetFinset t) = 1 ∨ sideOfSimp (tetFinset t) = -1 := by
    intro t ht hvt
    have ht_card : (tetFinset t).card = 4 := hCard4 t ht
    have ht_mem : tetFinset t ∈ combManSimps K₀ :=
      (hSimpIff _).mpr ⟨Finset.card_pos.mp (by omega), t, ht, Finset.Subset.rfl⟩
    have ht_not_V : ¬ (tetFinset t ⊆ V_S₀) := fun hV => by
      have := hNo4 (tetFinset t) ht_mem hV; omega
    exact hSideVal (tetFinset t) ht_mem ⟨v, Finset.mem_inter.mpr ⟨hvt, hv⟩⟩ ht_not_V
  have hFilterSplit : ∀ xs : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      (∀ t ∈ xs, t ∈ K₀.tets) →
      (xs.filter (fun t => @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = 1)
        (Classical.propDecidable _))).length +
      (xs.filter (fun t => @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = -1)
        (Classical.propDecidable _))).length =
      (xs.filter (fun t => decide (v ∈ tetFinset t))).length := by
    intro xs hsub
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha_mem : a ∈ K₀.tets := hsub a List.mem_cons_self
      have has_sub : ∀ t ∈ as, t ∈ K₀.tets := fun t ht => hsub t (List.mem_cons_of_mem a ht)
      have ih_as := ih has_sub
      by_cases hva : v ∈ tetFinset a
      · rcases hTetSide a ha_mem hva with hs1 | hsm1
        · have hne : sideOfSimp (tetFinset a) ≠ -1 := by linarith
          have hp1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = 1)
              (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) ⟨hva, hs1⟩
          have hpm1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = -1)
              (Classical.propDecidable _) = false :=
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (fun h => hne h.2)
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              decide_eq_true hva, hp1, hpm1]
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
          omega
        · have hne : sideOfSimp (tetFinset a) ≠ 1 := by linarith
          have hp1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = 1)
              (Classical.propDecidable _) = false :=
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (fun h => hne h.2)
          have hpm1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = -1)
              (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) ⟨hva, hsm1⟩
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              decide_eq_true hva, hp1, hpm1]
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
          omega
      · have hp1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = 1)
            (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (fun h => hva h.1)
        have hpm1 : @decide (v ∈ tetFinset a ∧ sideOfSimp (tetFinset a) = -1)
            (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (fun h => hva h.1)
        rw [List.filter_cons, List.filter_cons, List.filter_cons,
            decide_eq_false_iff_not.mpr hva, hp1, hpm1]
        simp only [Bool.false_eq_true, ite_false]
        exact ih_as
  have hLenSum : D_pos.length + D_neg.length = lkTris.length := by
    dsimp only [D_pos, D_neg, lkTris]
    rw [List.length_map, List.length_map, List.length_map]
    exact hFilterSplit K₀.tets (fun t ht => ht)
  have hMemTriIff : ∀ f : Finset (Fin K₀.n), f ∈ lkTris ↔ f ∈ D_pos ∨ f ∈ D_neg := by
    intro f
    dsimp only [lkTris, D_pos, D_neg]
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, hdec⟩, rfl⟩
      have hvt : v ∈ tetFinset t := hOfDec hdec
      rcases hTetSide t ht hvt with hs1 | hsm1
      · exact Or.inl ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) ⟨hvt, hs1⟩⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) ⟨hvt, hsm1⟩⟩, rfl⟩
    · rintro (⟨t, ⟨ht, hdec⟩, rfl⟩ | ⟨t, ⟨ht, hdec⟩, rfl⟩)
      · exact ⟨t, ⟨ht, decide_eq_true (hOfDec hdec).1⟩, rfl⟩
      · exact ⟨t, ⟨ht, decide_eq_true (hOfDec hdec).1⟩, rfl⟩
  have hVertUnion : surf2Verts K₀.n D_pos ∪ surf2Verts K₀.n D_neg = lkVerts := by
    ext u
    simp only [surf2Verts, lkVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨f, hf, huf⟩ | ⟨f, hf, huf⟩)
      · exact ⟨f, (hMemTriIff f).mpr (Or.inl hf), huf⟩
      · exact ⟨f, (hMemTriIff f).mpr (Or.inr hf), huf⟩
    · rintro ⟨f, hf, huf⟩
      rcases (hMemTriIff f).mp hf with hfp | hfn
      · exact Or.inl ⟨f, hfp, huf⟩
      · exact Or.inr ⟨f, hfn, huf⟩
  have hVertInter : surf2Verts K₀.n D_pos ∩ surf2Verts K₀.n D_neg = V_Γ := by
    ext u
    simp only [surf2Verts, V_Γ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨f₁, hf₁, huf₁⟩, ⟨f₂, hf₂, huf₂⟩⟩
      rcases List.mem_map.mp hf₁ with ⟨t₁, ht₁_f, rfl⟩
      rcases List.mem_map.mp hf₂ with ⟨t₂, ht₂_f, rfl⟩
      obtain ⟨ht₁, hdec₁⟩ := List.mem_filter.mp ht₁_f
      obtain ⟨ht₂, hdec₂⟩ := List.mem_filter.mp ht₂_f
      obtain ⟨hvt₁, hs₁⟩ := hOfDec hdec₁
      obtain ⟨hvt₂, hs₂⟩ := hOfDec hdec₂
      obtain ⟨hut₁, huv⟩ := Finset.mem_sdiff.mp huf₁
      have huv' : u ≠ v := by simpa using huv
      obtain ⟨hut₂, _⟩ := Finset.mem_sdiff.mp huf₂
      have he_sub₁ : ({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_sub₂ : ({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_mem : ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.insert_nonempty v {u}, t₁, ht₁, he_sub₁⟩
      refine ⟨huv', he_mem, ?_⟩
      by_contra hu_not_V
      have he_not_V : ¬ (({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀) := fun hV =>
        hu_not_V (hV (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
      have he_inter : (({v, u} : Finset (Fin K₀.n)) ∩ V_S₀).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v {u}, hv⟩⟩
      have ht₁_mem : tetFinset t₁ ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₁ ht₁]; omega), t₁, ht₁, Finset.Subset.rfl⟩
      have ht₂_mem : tetFinset t₂ ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₂ ht₂]; omega), t₂, ht₂, Finset.Subset.rfl⟩
      have h1 := hSideMono {v, u} he_mem (tetFinset t₁) ht₁_mem he_sub₁ he_inter he_not_V
      have h2 := hSideMono {v, u} he_mem (tetFinset t₂) ht₂_mem he_sub₂ he_inter he_not_V
      linarith
    · rintro ⟨huv, he_mem, huV⟩
      have he_sub_V : ({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_card : ({v, u} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair huv.symm
      have hF_pos : 0 < ((combManSimps K₀).filter
          (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ ({v, u} : Finset (Fin K₀.n)) ⊆ f)).card := by
        by_cases hb : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ ({v, u} : Finset _) ⊆ f_b
        · rw [(hEdgeDeg {v, u} he_mem he_sub_V he_card).1 hb]; omega
        · rw [(hEdgeDeg {v, u} he_mem he_sub_V he_card).2 hb]; omega
      obtain ⟨f, hf_mem⟩ := Finset.card_pos.mp hF_pos
      obtain ⟨h1, hf3, hfV, he_f⟩ := Finset.mem_filter.mp hf_mem
      have hf_simp : K₀.isSimplexOf f := (hSimpIff f).mp h1
      obtain ⟨τ, hτ, rfl⟩ := (hSimp3 f hf3 hf_simp).mp hfV
      obtain ⟨t₁, ht₁, hsub₁, hs₁, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
      obtain ⟨t₂, ht₂, hsub₂, hs₂, _⟩ := hCoOri τ hτ (-1) (Or.inr rfl)
      have hv_f : v ∈ dTriFinset τ := he_f (Finset.mem_insert_self v {u})
      have hu_f : u ∈ dTriFinset τ := he_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      refine ⟨⟨tetFinset t₁ \ {v}, ?_, Finset.mem_sdiff.mpr ⟨hsub₁ hu_f, by simp [huv]⟩⟩,
              ⟨tetFinset t₂ \ {v}, ?_, Finset.mem_sdiff.mpr ⟨hsub₂ hu_f, by simp [huv]⟩⟩⟩
      · exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr
          ⟨ht₁, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₁ hv_f, hs₁⟩⟩, rfl⟩
      · exact List.mem_map.mpr ⟨t₂, List.mem_filter.mpr
          ⟨ht₂, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₂ hv_f, hs₂⟩⟩, rfl⟩
  have hEdgeUnion : surf2Edges K₀.n D_pos ∪ surf2Edges K₀.n D_neg = lkEdgesSet := by
    ext e'
    simp only [surf2Edges, lkEdgesSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨he2, f, hf, hef⟩ | ⟨he2, f, hf, hef⟩)
      · exact ⟨he2, f, (hMemTriIff f).mpr (Or.inl hf), hef⟩
      · exact ⟨he2, f, (hMemTriIff f).mpr (Or.inr hf), hef⟩
    · rintro ⟨he2, f, hf, hef⟩
      rcases (hMemTriIff f).mp hf with hfp | hfn
      · exact Or.inl ⟨he2, f, hfp, hef⟩
      · exact Or.inr ⟨he2, f, hfn, hef⟩
  have hEdgeInterCard : (surf2Edges K₀.n D_pos ∩ surf2Edges K₀.n D_neg).card = E_Γ.card := by
    refine Finset.card_bij (fun e' _ => insert v e') ?_ ?_ ?_
    · intro e' he'
      obtain ⟨he_pos, he_neg⟩ := Finset.mem_inter.mp he'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_pos he_neg
      obtain ⟨he2, f₁, hf₁, hef₁⟩ := he_pos
      obtain ⟨_, f₂, hf₂, hef₂⟩ := he_neg
      rcases List.mem_map.mp hf₁ with ⟨t₁, ht₁_f, rfl⟩
      rcases List.mem_map.mp hf₂ with ⟨t₂, ht₂_f, rfl⟩
      obtain ⟨ht₁, hdec₁⟩ := List.mem_filter.mp ht₁_f
      obtain ⟨ht₂, hdec₂⟩ := List.mem_filter.mp ht₂_f
      obtain ⟨hvt₁, hs₁⟩ := hOfDec hdec₁
      obtain ⟨hvt₂, hs₂⟩ := hOfDec hdec₂
      have hv_not_e : v ∉ e' := fun hve => by
        have := hef₁ hve; simp at this
      have hins3 : (insert v e').card = 3 := by rw [Finset.card_insert_of_notMem hv_not_e, he2]
      have hins_sub₁ : insert v e' ⊆ tetFinset t₁ :=
        Finset.insert_subset_iff.mpr ⟨hvt₁, Finset.Subset.trans hef₁ Finset.sdiff_subset⟩
      have hins_sub₂ : insert v e' ⊆ tetFinset t₂ :=
        Finset.insert_subset_iff.mpr ⟨hvt₂, Finset.Subset.trans hef₂ Finset.sdiff_subset⟩
      have hins_mem : insert v e' ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.insert_nonempty v e', t₁, ht₁, hins_sub₁⟩
      have hins_V : insert v e' ⊆ V_S₀ := by
        by_contra hnot_V
        have hinter : (insert v e' ∩ V_S₀).Nonempty :=
          ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v e', hv⟩⟩
        have ht₁_mem : tetFinset t₁ ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₁ ht₁]; omega), t₁, ht₁, Finset.Subset.rfl⟩
        have ht₂_mem : tetFinset t₂ ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₂ ht₂]; omega), t₂, ht₂, Finset.Subset.rfl⟩
        have h1 := hSideMono (insert v e') hins_mem (tetFinset t₁) ht₁_mem hins_sub₁ hinter hnot_V
        have h2 := hSideMono (insert v e') hins_mem (tetFinset t₂) ht₂_mem hins_sub₂ hinter hnot_V
        linarith
      exact Finset.mem_filter.mpr ⟨hins_mem, hins3, hins_V, Finset.mem_insert_self v e'⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hnot₁ : v ∉ e₁ := by
        obtain ⟨hp, _⟩ := Finset.mem_inter.mp he₁
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨_, f₁, hf₁, hef₁⟩ := hp
        rcases List.mem_map.mp hf₁ with ⟨t₁, _, rfl⟩
        exact fun hv1 => by have := hef₁ hv1; simp at this
      have hnot₂ : v ∉ e₂ := by
        obtain ⟨hp, _⟩ := Finset.mem_inter.mp he₂
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨_, f₁, hf₁, hef₁⟩ := hp
        rcases List.mem_map.mp hf₁ with ⟨t₁, _, rfl⟩
        exact fun hv2 => by have := hef₁ hv2; simp at this
      calc e₁ = (insert v e₁).erase v := (Finset.erase_insert hnot₁).symm
        _ = (insert v e₂).erase v := by rw [heq]
        _ = e₂ := Finset.erase_insert hnot₂
    · intro f hf
      obtain ⟨hf_mem, hf3, hfV, hvf⟩ := Finset.mem_filter.mp hf
      obtain ⟨τ, hτ, rfl⟩ := (hSimp3 f hf3 ((hSimpIff f).mp hf_mem)).mp hfV
      obtain ⟨t₁, ht₁, hsub₁, hs₁, _⟩ := hCoOri τ hτ 1 (Or.inl rfl)
      obtain ⟨t₂, ht₂, hsub₂, hs₂, _⟩ := hCoOri τ hτ (-1) (Or.inr rfl)
      let e' := dTriFinset τ \ {v}
      have he2 : e'.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf), hf3, Finset.card_singleton]
      have he_pos : e' ∈ surf2Edges K₀.n D_pos := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨he2, tetFinset t₁ \ {v}, ?_, Finset.sdiff_subset_sdiff hsub₁ Finset.Subset.rfl⟩
        exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr
          ⟨ht₁, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₁ hvf, hs₁⟩⟩, rfl⟩
      have he_neg : e' ∈ surf2Edges K₀.n D_neg := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨he2, tetFinset t₂ \ {v}, ?_, Finset.sdiff_subset_sdiff hsub₂ Finset.Subset.rfl⟩
        exact List.mem_map.mpr ⟨t₂, List.mem_filter.mpr
          ⟨ht₂, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₂ hvf, hs₂⟩⟩, rfl⟩
      refine ⟨e', Finset.mem_inter.mpr ⟨he_pos, he_neg⟩, ?_⟩
      dsimp only [e']
      rw [← Finset.erase_eq, Finset.insert_erase hvf]
  have hV_add := Finset.card_union_add_card_inter (surf2Verts K₀.n D_pos) (surf2Verts K₀.n D_neg)
  rw [hVertUnion, hVertInter] at hV_add
  have hE_add := Finset.card_union_add_card_inter (surf2Edges K₀.n D_pos) (surf2Edges K₀.n D_neg)
  rw [hEdgeUnion, hEdgeInterCard] at hE_add
  dsimp only [lkTris, lkEdgesSet, lkVerts, V_Γ, E_Γ] at hLenSum hV_add hE_add
  have hLk8 := hLoc.2.2.2.2.2.2.2.1 v
  by_cases hB : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ v ∈ f_b
  · have h1 := hLk8.2.1 hB
    have h2 := hVertGamma_v.1 hB
    omega
  · have h1 := hLk8.2.2 hB
    have h2 := hVertGamma_v.2 hB
    omega

 have part2_edge_walk :
    ∀ (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (sgn : ℝ),
      IsLocalCombMan3 M K₀ →
      (sgn = 1 ∨ sgn = -1) →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ s ∈ combManSimps K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
        (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2))) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
        ∀ s : ℝ, (s = 1 ∨ s = -1) →
          ∃ t₀ ∈ K₀.tets,
            f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
            (∀ w ∈ tetFinset t₀ \ f, w ∉ V_S₀) ∧
            ∀ t' ∈ K₀.tets, f ⊆ tetFinset t' → sideOfSimp (tetFinset t') = s → t' = t₀) →
      (let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin;
       ∀ (σ : Finset (Fin K₀.n)) (β : Finset (Fin (combSd K₀).n)),
         β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn σ ↔
           β.Nonempty ∧
           β ⊆ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn σ ∧
           ∀ u₁ ∈ β, ∀ u₂ ∈ β,
             (eV₁.symm u₁).1 ⊆ (eV₁.symm u₂).1 ∨
             (eV₁.symm u₂).1 ⊆ (eV₁.symm u₁).1) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        ∀ s : ℝ, (s = 1 ∨ s = -1) →
          let lkEdges_s := (K₀.tets.filter (fun t =>
            @decide (e ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
              (Classical.propDecidable _))).map (fun t => tetFinset t \ e);
          let lkVerts_s := Finset.univ.filter (fun u => ∃ a ∈ lkEdges_s, u ∈ a);
          IsSimpleGraphConn lkVerts_s lkEdges_s ∧
          (lkVerts_s.filter (fun u =>
            (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts_s,
            (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 1 ∨
            (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 2) ∧
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        sd2PosetChi K₀ V_S₀ sideOfSimp sgn e = 1 ∧
        ∃ W_e : List (Fin (combSd K₀).n),
          2 ≤ W_e.length ∧ W_e.Nodup ∧
          (∀ u : Fin (combSd K₀).n, u ∈ W_e ↔ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e) ∧
          (∀ β : Finset (Fin (combSd K₀).n), β.card = 2 →
            (β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e ↔
              ∃ (k : ℕ) (hk : k + 1 < W_e.length),
                β = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk}))) := by
  intro M K₀ V_S₀ sideOfSimp sgn hLoc hSgn hCard4 hNo4 hSideVal hSideMono
    hEdgeDeg hUniqTet3 hPosetSimpsIff
  have hOfDec : ∀ {p : Prop} {inst : Decidable p}, @decide p inst = true → p :=
    fun {p} {inst} h => @of_decide_eq_true p inst h
  have hBoolEq : ∀ (a b : Bool), (a = true ↔ b = true) → a = b := by
    intro a b h; cases a <;> cases b <;> tauto
  have hDecIff : ∀ {p : Prop} {inst : Decidable p}, (@decide p inst = true) ↔ p :=
    fun {p} {inst} => iff_of_eq (@decide_eq_true_eq p inst)
  have hSimpIff : ∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s := by
    intro s
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, CombMan3.isSimplexOf, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨t, ht, hne, hsub⟩; exact ⟨hne, t, ht, hsub⟩
    · rintro ⟨hne, t, ht, hsub⟩; exact ⟨t, ht, hne, hsub⟩
  have hMapInj : ∀ {α β : Type} {f : α → β} {xs : List α},
      (xs.map f).Nodup → xs.Nodup ∧ ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro α β f xs hnd
    induction xs with
    | nil => exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hfa, hnd_as⟩ := hnd
      obtain ⟨has_nd, hinj_as⟩ := ih hnd_as
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hfa (List.mem_map_of_mem ha), has_nd⟩, ?_⟩
      intro x hx y hy hfxy
      rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
      · rfl
      · exact False.elim (hfa (hfxy ▸ List.mem_map_of_mem hya))
      · exact False.elim (hfa (hfxy.symm ▸ List.mem_map_of_mem hxa))
      · exact hinj_as x hxa y hya hfxy
  have hNodupMapOn : ∀ {α β : Type} {f : α → β} {xs : List α},
      xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
    intro α β f xs hnd hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      rintro ha_mem
      rcases List.mem_map.mp ha_mem with ⟨b, hb, hfb⟩
      exact hnd.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm ▸ hb)
  obtain ⟨hTetsNd, hTetInj⟩ := hMapInj hLoc.2.1
  have hArcOf : ∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let lkEdges_s := (K₀.tets.filter (fun t =>
          @decide (e ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ e);
        let lkVerts_s := Finset.univ.filter (fun u => ∃ a ∈ lkEdges_s, u ∈ a);
        let degS := fun u : Fin K₀.n => (lkEdges_s.filter (fun a => decide (u ∈ a))).length;
        lkEdges_s.Nodup ∧
        ∃ P : List (Fin K₀.n),
          2 ≤ P.length ∧
          P.Nodup ∧
          (∀ h0 : 0 < P.length, P[0]'h0 ∈ V_S₀ ∧ degS (P[0]'h0) = 1) ∧
          (∀ h1 : 1 < P.length, P[1]'h1 ∉ V_S₀) ∧
          (∀ hm : P.length - 1 < P.length, degS (P[P.length - 1]'hm) = 1) ∧
          (∀ (i : ℕ) (hi : i < P.length), 0 < i → i + 1 < P.length →
            P[i]'hi ∉ V_S₀ ∧ degS (P[i]'hi) = 2) ∧
          (∀ u : Fin K₀.n, u ∈ lkVerts_s ↔ u ∈ P) ∧
          (∀ a : Finset (Fin K₀.n), a ∈ lkEdges_s ↔
            ∃ (j : ℕ) (hj : j + 1 < P.length),
              a = {P[j]'(Nat.lt_of_succ_lt hj), P[j + 1]'hj}) := by
    intro e he heV he2 s hs lkEdges_s lkVerts_s degS
    have he_simp : K₀.isSimplexOf e := (hSimpIff e).mp he
    have hLk7 := hLoc.2.2.2.2.2.2.1 e he2 he_simp
    let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ a ∈ lkEdges, u ∈ a)
    have hLkConn_e : IsSimpleGraphConn lkVerts lkEdges := hLk7.1
    have hLkEdgesNd : lkEdges.Nodup := by
      refine hNodupMapOn (hTetsNd.filter _) ?_
      intro t₁ ht₁ t₂ ht₂ heq
      have hsub₁ : e ⊆ tetFinset t₁ := hOfDec (List.mem_filter.mp ht₁).2
      have hsub₂ : e ⊆ tetFinset t₂ := hOfDec (List.mem_filter.mp ht₂).2
      apply hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1
      rw [← Finset.union_sdiff_of_subset hsub₁, heq, Finset.union_sdiff_of_subset hsub₂]
    have hLkS_eq : lkEdges_s = lkEdges.filter (fun a =>
        @decide (sideOfSimp (e ∪ a) = s) (Classical.propDecidable _)) := by
      dsimp only [lkEdges_s, lkEdges]
      rw [List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro t _
      apply hBoolEq
      simp only [Function.comp_apply, Bool.and_eq_true, hDecIff]
      constructor
      · rintro ⟨hsub, hs_t⟩
        rw [Finset.union_sdiff_of_subset hsub]
        exact ⟨hs_t, hsub⟩
      · rintro ⟨hs_t, hsub⟩
        rw [Finset.union_sdiff_of_subset hsub] at hs_t
        exact ⟨hsub, hs_t⟩
    have hLkSNd : lkEdges_s.Nodup := hLkS_eq ▸ hLkEdgesNd.filter _
    have hEdgeProps : ∀ a ∈ lkEdges,
        a.card = 2 ∧ Disjoint a e ∧ ¬ (a ⊆ V_S₀) ∧
        ∃ t ∈ K₀.tets, e ⊆ tetFinset t ∧ a = tetFinset t \ e ∧ e ∪ a = tetFinset t := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨t, htf, rfl⟩
      obtain ⟨ht, hdec⟩ := List.mem_filter.mp htf
      have hsub : e ⊆ tetFinset t := hOfDec hdec
      have hcard : (tetFinset t \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub, hCard4 t ht, he2]
      have hnotV : ¬ (tetFinset t \ e ⊆ V_S₀) := by
        intro haV
        have htV : tetFinset t ⊆ V_S₀ := by
          rw [← Finset.union_sdiff_of_subset hsub]
          exact Finset.union_subset heV haV
        have ht_mem : tetFinset t ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t ht]; omega), t, ht, Finset.Subset.rfl⟩
        have := hNo4 (tetFinset t) ht_mem htV
        rw [hCard4 t ht] at this; omega
      exact ⟨hcard, Finset.sdiff_disjoint, hnotV, t, ht, hsub, rfl, Finset.union_sdiff_of_subset hsub⟩
    let S_surf := lkVerts ∩ V_S₀
    let F_surf := (combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)
    have hSurfCardEq : S_surf.card = F_surf.card := by
      refine Finset.card_bij (fun z _ => insert z e) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz_lk, hz_V⟩ := Finset.mem_inter.mp hz
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz_lk
        obtain ⟨a, ha, hza⟩ := hz_lk
        obtain ⟨_, hdisj, _, t, ht, hsub, rfl, _⟩ := hEdgeProps a ha
        have hze : z ∉ e := Finset.disjoint_left.mp hdisj hza
        have hins3 : (insert z e).card = 3 := by rw [Finset.card_insert_of_notMem hze, he2]
        have hins_sub : insert z e ⊆ tetFinset t :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hza).1, hsub⟩
        have hins_mem : insert z e ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.insert_nonempty z e, t, ht, hins_sub⟩
        exact Finset.mem_filter.mpr
          ⟨hins_mem, hins3, Finset.insert_subset_iff.mpr ⟨hz_V, heV⟩, Finset.subset_insert z e⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        have hze₁ : z₁ ∉ e := by
          obtain ⟨hz_lk, _⟩ := Finset.mem_inter.mp hz₁
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz_lk
          obtain ⟨a, ha, hza⟩ := hz_lk
          exact Finset.disjoint_left.mp (hEdgeProps a ha).2.1 hza
        have hze₂ : z₂ ∉ e := by
          obtain ⟨hz_lk, _⟩ := Finset.mem_inter.mp hz₂
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz_lk
          obtain ⟨a, ha, hza⟩ := hz_lk
          exact Finset.disjoint_left.mp (hEdgeProps a ha).2.1 hza
        have hz₁_in : z₁ ∈ insert z₂ e := heq ▸ Finset.mem_insert_self z₁ e
        rcases Finset.mem_insert.mp hz₁_in with rfl | h_in_e
        · rfl
        · exact False.elim (hze₁ h_in_e)
      · intro f hf
        obtain ⟨hf_mem, hf3, hfV, hef⟩ := Finset.mem_filter.mp hf
        obtain ⟨_, t, ht, hft⟩ := (hSimpIff f).mp hf_mem
        have hsdiff1 : (f \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hef, hf3, he2]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hzf_sdiff : z ∈ f \ e := hz_eq ▸ Finset.mem_singleton_self z
        obtain ⟨hzf, hze⟩ := Finset.mem_sdiff.mp hzf_sdiff
        have ha_mem : tetFinset t \ e ∈ lkEdges :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (Finset.Subset.trans hef hft)⟩, rfl⟩
        have hz_lk : z ∈ lkVerts := by
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨tetFinset t \ e, ha_mem, Finset.mem_sdiff.mpr ⟨hft hzf, hze⟩⟩
        refine ⟨z, Finset.mem_inter.mpr ⟨hz_lk, hfV hzf⟩, ?_⟩
        calc insert z e = e ∪ {z} := by rw [Finset.union_comm]; rfl
          _ = e ∪ (f \ e) := by rw [hz_eq]
          _ = f := Finset.union_sdiff_of_subset hef
    have hSurfDeg1 : ∀ z ∈ S_surf,
        ∃ a₀ ∈ lkEdges_s, z ∈ a₀ ∧ (∀ a ∈ lkEdges_s, z ∈ a → a = a₀) ∧ degS z = 1 := by
      intro z hz
      obtain ⟨hz_lk, hz_V⟩ := Finset.mem_inter.mp hz
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hz_lk
      obtain ⟨a_init, ha_init, hza_init⟩ := hz_lk
      obtain ⟨_, hdisj, _, t_init, ht_init, hsub_init, ha_eq_init, _⟩ := hEdgeProps a_init ha_init
      have hze : z ∉ e := Finset.disjoint_left.mp hdisj hza_init
      have hf3 : (insert z e).card = 3 := by rw [Finset.card_insert_of_notMem hze, he2]
      have hf_simp : K₀.isSimplexOf (insert z e) :=
        ⟨Finset.insert_nonempty z e, t_init, ht_init,
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp (ha_eq_init ▸ hza_init)).1, hsub_init⟩⟩
      have hfV : insert z e ⊆ V_S₀ := Finset.insert_subset_iff.mpr ⟨hz_V, heV⟩
      obtain ⟨t₀, ht₀, hsub₀, hs₀, _, huniq₀⟩ := hUniqTet3 (insert z e) hf3 hf_simp hfV s hs
      have he_t₀ : e ⊆ tetFinset t₀ := Finset.Subset.trans (Finset.subset_insert z e) hsub₀
      let a₀ := tetFinset t₀ \ e
      have ha₀_mem : a₀ ∈ lkEdges_s :=
        List.mem_map.mpr ⟨t₀, List.mem_filter.mpr
          ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _) ⟨he_t₀, hs₀⟩⟩, rfl⟩
      have hz_a₀ : z ∈ a₀ :=
        Finset.mem_sdiff.mpr ⟨hsub₀ (Finset.mem_insert_self z e), hze⟩
      have huniq_a : ∀ a ∈ lkEdges_s, z ∈ a → a = a₀ := by
        intro a ha hza
        rcases List.mem_map.mp ha with ⟨t', ht'_f, rfl⟩
        obtain ⟨ht', hdec'⟩ := List.mem_filter.mp ht'_f
        obtain ⟨he_t', hs_t'⟩ := hOfDec hdec'
        have hins_t' : insert z e ⊆ tetFinset t' :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hza).1, he_t'⟩
        rw [huniq₀ t' ht' hins_t' hs_t']
      have hdeg1 : degS z = 1 := by
        dsimp only [degS]
        let Lz := lkEdges_s.filter (fun a => decide (z ∈ a))
        have hLz_nd : Lz.Nodup := hLkSNd.filter _
        have hLz_fin : Lz.toFinset = {a₀} := by
          ext a
          simp only [Lz, List.mem_toFinset, List.mem_filter, hDecIff, Finset.mem_singleton]
          exact ⟨fun ⟨ha, hza⟩ => huniq_a a ha hza, fun h => h ▸ ⟨ha₀_mem, hz_a₀⟩⟩
        rw [← List.toFinset_card_of_nodup hLz_nd, hLz_fin, Finset.card_singleton]
      exact ⟨a₀, ha₀_mem, hz_a₀, huniq_a, hdeg1⟩
    have hOffSurf : ∀ w ∈ lkVerts, w ∉ V_S₀ →
        (sideOfSimp (insert w e) = 1 ∨ sideOfSimp (insert w e) = -1) ∧
        (∀ a ∈ lkEdges, w ∈ a → sideOfSimp (e ∪ a) = sideOfSimp (insert w e)) ∧
        (sideOfSimp (insert w e) = s →
          lkEdges_s.filter (fun a => decide (w ∈ a)) = lkEdges.filter (fun a => decide (w ∈ a))) := by
      intro w hw_lk hw_not_V
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hw_lk
      obtain ⟨a₀, ha₀, hwa₀⟩ := hw_lk
      obtain ⟨_, _, _, t₀, ht₀, he_t₀, rfl, _⟩ := hEdgeProps a₀ ha₀
      have hins_sub₀ : insert w e ⊆ tetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hwa₀).1, he_t₀⟩
      have hins_mem : insert w e ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.insert_nonempty w e, t₀, ht₀, hins_sub₀⟩
      obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hins_inter : (insert w e ∩ V_S₀).Nonempty :=
        ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, heV hv_e⟩⟩
      have hins_not_V : ¬ (insert w e ⊆ V_S₀) := fun hV =>
        hw_not_V (hV (Finset.mem_insert_self w e))
      have hs_val := hSideVal (insert w e) hins_mem hins_inter hins_not_V
      have hconst : ∀ a ∈ lkEdges, w ∈ a → sideOfSimp (e ∪ a) = sideOfSimp (insert w e) := by
        intro a ha hwa
        obtain ⟨_, _, _, t, ht, _, _, hunion⟩ := hEdgeProps a ha
        rw [hunion]
        have ht_mem : tetFinset t ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t ht]; omega), t, ht, Finset.Subset.rfl⟩
        have hw_t : w ∈ tetFinset t := hunion ▸ Finset.mem_union_right e hwa
        have he_t : e ⊆ tetFinset t := hunion ▸ Finset.subset_union_left
        exact (hSideMono (insert w e) hins_mem (tetFinset t) ht_mem
          (Finset.insert_subset_iff.mpr ⟨hw_t, he_t⟩) hins_inter hins_not_V).symm
      refine ⟨hs_val, hconst, ?_⟩
      intro hs_eq
      rw [hLkS_eq, List.filter_filter]
      apply List.filter_congr
      intro a ha
      apply hBoolEq
      simp only [Bool.and_eq_true, hDecIff]
      exact ⟨fun h => h.1, fun hwa => ⟨hwa, by rw [hconst a ha hwa, hs_eq]⟩⟩
    have hSurfInterEq : lkVerts_s ∩ V_S₀ = S_surf := by
      ext u
      simp only [S_surf, lkVerts_s, lkVerts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, ha_s, hua⟩, huV⟩
        rw [hLkS_eq] at ha_s
        exact ⟨⟨a, (List.mem_filter.mp ha_s).1, hua⟩, huV⟩
      · rintro ⟨hu_lk, huV⟩
        have hu_surf : u ∈ S_surf := Finset.mem_inter.mpr
          ⟨by simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu_lk, huV⟩
        obtain ⟨a₀, ha₀, hua₀, _, _⟩ := hSurfDeg1 u hu_surf
        exact ⟨⟨a₀, ha₀, hua₀⟩, huV⟩
    have hDegS_12 : ∀ u ∈ lkVerts_s, degS u = 1 ∨ degS u = 2 := by
      intro u hu_s
      by_cases huV : u ∈ V_S₀
      · have hu_surf : u ∈ S_surf := hSurfInterEq ▸ Finset.mem_inter.mpr ⟨hu_s, huV⟩
        obtain ⟨_, _, _, _, hdeg1_u⟩ := hSurfDeg1 u hu_surf
        exact Or.inl hdeg1_u
      · simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and] at hu_s
        obtain ⟨a, ha_s, hua⟩ := hu_s
        rw [hLkS_eq] at ha_s
        obtain ⟨ha_lk, hdec_s⟩ := List.mem_filter.mp ha_s
        have hs_ea : sideOfSimp (e ∪ a) = s := hOfDec hdec_s
        have hu_lk : u ∈ lkVerts := by
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, ha_lk, hua⟩
        obtain ⟨_, hconst, hfilt_eq⟩ := hOffSurf u hu_lk huV
        have hs_uw : sideOfSimp (insert u e) = s := by rw [← hconst a ha_lk hua, hs_ea]
        dsimp only [degS]
        rw [hfilt_eq hs_uw]
        by_cases hb : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b
        · exact (hLk7.2.1 hb).2 u hu_lk
        · exact Or.inr (hLk7.2.2 hb u hu_lk)
    have hSurfNonempty : S_surf.Nonempty := by
      apply Finset.card_pos.mp
      rw [hSurfCardEq]
      by_cases hb : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b
      · rw [(hEdgeDeg e he heV he2).1 hb]; omega
      · rw [(hEdgeDeg e he heV he2).2 hb]; omega
    obtain ⟨z₀, hz₀_surf⟩ := hSurfNonempty
    obtain ⟨a_start, ha_start, hz₀_a, _, hdeg_z₀⟩ := hSurfDeg1 z₀ hz₀_surf
    have ha_start_lk : a_start ∈ lkEdges := by
      rw [hLkS_eq] at ha_start; exact (List.mem_filter.mp ha_start).1
    have ha_start2 : a_start.card = 2 := (hEdgeProps a_start ha_start_lk).1
    have hw₁_card : (a_start.erase z₀).card = 1 := by
      rw [Finset.card_erase_of_mem hz₀_a, ha_start2]
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hw₁_card
    have hw₁_mem : w₁ ∈ a_start.erase z₀ := hw₁_eq ▸ Finset.mem_singleton_self w₁
    obtain ⟨hw₁_ne_z₀, hw₁_in_a⟩ := Finset.mem_erase.mp hw₁_mem
    have ha_start_pair : a_start = {z₀, w₁} := by
      calc a_start = insert z₀ (a_start.erase z₀) := (Finset.insert_erase hz₀_a).symm
        _ = insert z₀ {w₁} := by rw [hw₁_eq]
        _ = {z₀, w₁} := rfl
    have hw₁_not_V : w₁ ∉ V_S₀ := by
      intro hw₁V
      apply (hEdgeProps a_start ha_start_lk).2.2.1
      rw [ha_start_pair]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_inter.mp hz₀_surf).2
      · exact hw₁V
    let step : List (Fin K₀.n) → List (Fin K₀.n) := fun L =>
      if hL : 2 ≤ L.length then
        let prev := L[L.length - 2]'(by omega)
        let cur := L[L.length - 1]'(by omega)
        if degS cur = 2 then
          match (List.finRange K₀.n).find?
            (fun x => decide (x ≠ prev ∧ ({cur, x} : Finset (Fin K₀.n)) ∈ lkEdges_s)) with
          | some nxt => L ++ [nxt]
          | none => L
        else L
      else L
    let Inv : List (Fin K₀.n) → Prop := fun L =>
      2 ≤ L.length ∧
      L.Nodup ∧
      (∀ h0 : 0 < L.length, L[0]'h0 = z₀) ∧
      (∀ h1 : 1 < L.length, L[1]'h1 = w₁) ∧
      (∀ (j : ℕ) (hj : j + 1 < L.length),
        ({L[j]'(Nat.lt_of_succ_lt hj), L[j + 1]'hj} : Finset (Fin K₀.n)) ∈ lkEdges_s) ∧
      (∀ (i : ℕ) (hi : i < L.length), 0 < i → i + 1 < L.length → degS (L[i]'hi) = 2)
    have hInv_init : Inv [z₀, w₁] := by
      refine ⟨by simp, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
      · simp [hw₁_ne_z₀.symm]
      · intro j hj
        simp only [List.length_cons, List.length_nil] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ, ← ha_start_pair] using ha_start
      · intro i hi hpos hlt
        simp only [List.length_cons, List.length_nil] at hlt
        omega
    have hStep_pres : ∀ (L : List (Fin K₀.n)) (hInv : Inv L),
        Inv (step L) ∧
        (degS (L[L.length - 1]'(by have := hInv.1; omega)) = 2 →
          (step L).length = L.length + 1) ∧
        (degS (L[L.length - 1]'(by have := hInv.1; omega)) ≠ 2 →
          step L = L) := by
      intro L hInv
      have ⟨hL2, hL_nd, hL0, hL1, hL_edges, hL_mid⟩ := hInv
      let prev := L[L.length - 2]'(by omega)
      let cur := L[L.length - 1]'(by omega)
      by_cases hdeg2 : degS cur = 2
      · have hprev_cur : ({prev, cur} : Finset (Fin K₀.n)) ∈ lkEdges_s := by
          have hk_eq : L.length - 2 + 1 = L.length - 1 := by omega
          simpa only [prev, cur, hk_eq] using hL_edges (L.length - 2) (by omega)
        let E_cur := lkEdges_s.filter (fun a => decide (cur ∈ a))
        have hEcur_nd : E_cur.Nodup := hLkSNd.filter _
        have hEcur_len : E_cur.length = 2 := hdeg2
        have hpc_in : ({prev, cur} : Finset (Fin K₀.n)) ∈ E_cur :=
          List.mem_filter.mpr ⟨hprev_cur, decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self cur))⟩
        have hEcur_card : (E_cur.toFinset.erase {prev, cur}).card = 1 := by
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hpc_in),
              List.toFinset_card_of_nodup hEcur_nd, hEcur_len]
        obtain ⟨a₂, ha₂_eq⟩ := Finset.card_eq_one.mp hEcur_card
        have ha₂_mem_er : a₂ ∈ E_cur.toFinset.erase {prev, cur} :=
          ha₂_eq ▸ Finset.mem_singleton_self a₂
        obtain ⟨ha₂_ne, ha₂_in_fin⟩ := Finset.mem_erase.mp ha₂_mem_er
        obtain ⟨ha₂_s, hcur_a₂_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha₂_in_fin)
        have hcur_a₂ : cur ∈ a₂ := hOfDec hcur_a₂_dec
        have ha₂_lk : a₂ ∈ lkEdges := by rw [hLkS_eq] at ha₂_s; exact (List.mem_filter.mp ha₂_s).1
        have ha₂_card2 : a₂.card = 2 := (hEdgeProps a₂ ha₂_lk).1
        have hx₀_card : (a₂.erase cur).card = 1 := by
          rw [Finset.card_erase_of_mem hcur_a₂, ha₂_card2]
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hx₀_card
        obtain ⟨hx₀_ne_cur, hx₀_in_a₂⟩ := Finset.mem_erase.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)
        have ha₂_pair : a₂ = {cur, x₀} := by
          calc a₂ = insert cur (a₂.erase cur) := (Finset.insert_erase hcur_a₂).symm
            _ = insert cur {x₀} := by rw [hx₀_eq]
            _ = {cur, x₀} := rfl
        have hx₀_ne_prev : x₀ ≠ prev := by
          intro hxp
          apply ha₂_ne
          rw [ha₂_pair, hxp, Finset.pair_comm]
        have hfind_some : ((List.finRange K₀.n).find?
            (fun x => decide (x ≠ prev ∧ ({cur, x} : Finset (Fin K₀.n)) ∈ lkEdges_s))).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨x₀, List.mem_finRange x₀, decide_eq_true ⟨hx₀_ne_prev, ha₂_pair ▸ ha₂_s⟩⟩
        obtain ⟨nxt, hfind_eq⟩ := Option.isSome_iff_exists.mp hfind_some
        have hfind_p := @List.find?_some _
          (fun x => decide (x ≠ prev ∧ ({cur, x} : Finset (Fin K₀.n)) ∈ lkEdges_s)) nxt _ hfind_eq
        obtain ⟨hnxt_ne_prev, hcur_nxt_s⟩ := hOfDec hfind_p
        have hstep_eq : step L = L ++ [nxt] := by
          dsimp only [step]
          rw [dif_pos hL2, if_pos hdeg2]
          change (match (List.finRange K₀.n).find?
            (fun x => decide (x ≠ prev ∧ ({cur, x} : Finset (Fin K₀.n)) ∈ lkEdges_s)) with
            | some y => L ++ [y] | none => L) = L ++ [nxt]
          rw [hfind_eq]
        have hcur_nxt_lk : ({cur, nxt} : Finset (Fin K₀.n)) ∈ lkEdges := by
          rw [hLkS_eq] at hcur_nxt_s; exact (List.mem_filter.mp hcur_nxt_s).1
        have hcur_nxt_card2 : ({cur, nxt} : Finset (Fin K₀.n)).card = 2 :=
          (hEdgeProps _ hcur_nxt_lk).1
        have hnxt_ne_cur : nxt ≠ cur := by
          intro hnc; rw [hnc, Finset.pair_eq_singleton, Finset.card_singleton] at hcur_nxt_card2; omega
        have hnxt_not_L : nxt ∉ L := by
          intro hmem
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
          by_cases hidx0 : idx = 0
          · subst hidx0
            have hnxt_z₀ : nxt = z₀ := by rw [← hidx_eq, hL0 (by omega)]
            have h1_in : ({z₀, w₁} : Finset _) ∈ lkEdges_s.filter (fun a => decide (z₀ ∈ a)) :=
              List.mem_filter.mpr ⟨ha_start_pair ▸ ha_start,
                decide_eq_true (Finset.mem_insert_self z₀ {w₁})⟩
            have h2_in : ({cur, z₀} : Finset _) ∈ lkEdges_s.filter (fun a => decide (z₀ ∈ a)) :=
              List.mem_filter.mpr ⟨hnxt_z₀ ▸ hcur_nxt_s,
                decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₀))⟩
            obtain ⟨b₀, hb₀_eq⟩ := List.length_eq_one_iff.mp hdeg_z₀
            rw [hb₀_eq] at h1_in h2_in
            have hpair_eq : ({z₀, w₁} : Finset _) = {cur, z₀} := by
              rw [List.mem_singleton.mp h1_in, List.mem_singleton.mp h2_in]
            have hcur_in : cur ∈ ({z₀, w₁} : Finset _) :=
              hpair_eq ▸ Finset.mem_insert_self cur {z₀}
            rcases Finset.mem_insert.mp hcur_in with hcz | hcw
            · exact hnxt_ne_cur (hnxt_z₀.trans hcz.symm)
            · have hcw' : cur = L[1]'(by omega) :=
                (Finset.mem_singleton.mp hcw).trans (hL1 (by omega)).symm
              have hlen1 : L.length - 1 = 1 :=
                (hL_nd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hcw'
              have hprev0 : prev = z₀ := by
                dsimp only [prev]
                have h0 : L.length - 2 = 0 := by omega
                simp only [h0, hL0 (by omega)]
              exact hnxt_ne_prev (hnxt_z₀.trans hprev0.symm)
          · by_cases hidx_last : idx = L.length - 1
            · exact hnxt_ne_cur (by rw [← hidx_eq]; dsimp only [cur]; congr 1)
            · by_cases hidx_prev : idx = L.length - 2
              · exact hnxt_ne_prev (by rw [← hidx_eq]; dsimp only [prev]; congr 1)
              · have hidx_pos : 0 < idx := by omega
                have hidx_succ : idx + 1 < L.length := by omega
                have hdeg_idx : degS (L[idx]'hidx_lt) = 2 := hL_mid idx hidx_lt hidx_pos hidx_succ
                let eA : Finset (Fin K₀.n) := {L[idx - 1]'(by omega), L[idx]'hidx_lt}
                let eB : Finset (Fin K₀.n) := {L[idx]'hidx_lt, L[idx + 1]'hidx_succ}
                let eC : Finset (Fin K₀.n) := {cur, L[idx]'hidx_lt}
                have heA_s : eA ∈ lkEdges_s := by
                  simpa only [eA, Nat.sub_add_cancel (by omega : 1 ≤ idx)] using
                    hL_edges (idx - 1) (by omega)
                have heB_s : eB ∈ lkEdges_s := hL_edges idx hidx_succ
                have heC_s : eC ∈ lkEdges_s := by simpa only [eC, hidx_eq] using hcur_nxt_s
                have heAB : eA ≠ eB := by
                  intro hab
                  have h_in : L[idx - 1]'(by omega) ∈ eB := hab ▸ Finset.mem_insert_self _ _
                  rcases Finset.mem_insert.mp h_in with h1 | h2
                  · have := (hL_nd.getElem_inj_iff).mp h1; omega
                  · have := (hL_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
                have heAC : eA ≠ eC := by
                  intro hac
                  have h_in : cur ∈ eA := hac.symm ▸ Finset.mem_insert_self _ _
                  rcases Finset.mem_insert.mp h_in with h1 | h2
                  · have := (hL_nd.getElem_inj_iff).mp h1; omega
                  · have := (hL_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
                have heBC : eB ≠ eC := by
                  intro hbc
                  have h_in : cur ∈ eB := hbc.symm ▸ Finset.mem_insert_self _ _
                  rcases Finset.mem_insert.mp h_in with h1 | h2
                  · have := (hL_nd.getElem_inj_iff).mp h1; omega
                  · have := (hL_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
                let E_idx := lkEdges_s.filter (fun a => decide (L[idx]'hidx_lt ∈ a))
                have hEidx_nd : E_idx.Nodup := hLkSNd.filter _
                have hSub3 : ({eA, eB, eC} : Finset _) ⊆ E_idx.toFinset := by
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rw [List.mem_toFinset, List.mem_filter]
                  rcases ha with rfl | rfl | rfl
                  · exact ⟨heA_s, decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                  · exact ⟨heB_s, decide_eq_true (Finset.mem_insert_self _ _)⟩
                  · exact ⟨heC_s, decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
                have hCard3 : ({eA, eB, eC} : Finset _).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [heAB, heAC]),
                      Finset.card_insert_of_notMem (by simp [heBC]),
                      Finset.card_singleton]
                have h3_le : 3 ≤ degS (L[idx]'hidx_lt) := by
                  dsimp only [degS]
                  rw [← hCard3, ← List.toFinset_card_of_nodup hEidx_nd]
                  exact Finset.card_le_card hSub3
                omega
        refine ⟨?_, fun _ => by rw [hstep_eq, List.length_append, List.length_singleton],
          fun hne => False.elim (hne hdeg2)⟩
        rw [hstep_eq]
        refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hL_nd, List.nodup_singleton nxt, fun x hxL y hy => by
            rw [List.mem_singleton.mp hy]; exact fun hxn => hnxt_not_L (hxn ▸ hxL)⟩
        · intro _; rw [List.getElem_append_left (by omega)]; exact hL0 (by omega)
        · intro _; rw [List.getElem_append_left (by omega)]; exact hL1 (by omega)
        · intro j hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hj_lt : j + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hj_lt]
            exact hL_edges j hj_lt
          · have hj_eq : j = L.length - 1 := by omega
            subst hj_eq
            have h1_eq : (L ++ [nxt])[L.length - 1]'(by rw [List.length_append, List.length_singleton]; omega) = cur :=
              List.getElem_append_left (by omega)
            have h2_eq : (L ++ [nxt])[L.length - 1 + 1]'(by rw [List.length_append, List.length_singleton]; omega) = nxt := by
              have hidx : L.length - 1 + 1 = L.length := by omega
              simp [hidx]
            rw [h1_eq, h2_eq]
            exact hcur_nxt_s
        · intro i hi hpos hlt
          rw [List.length_append, List.length_singleton] at hlt
          have hiL : i < L.length := by omega
          rw [List.getElem_append_left hiL]
          by_cases hi_last : i = L.length - 1
          · subst hi_last; exact hdeg2
          · exact hL_mid i hiL hpos (by omega)
      · have hstep_id : step L = L := by dsimp only [step]; rw [dif_pos hL2, if_neg hdeg2]
        exact ⟨by rw [hstep_id]; exact hInv, fun h2 => False.elim (hdeg2 h2), fun _ => hstep_id⟩
    have hIterInv : ∀ n : ℕ, Inv ((step^[n]) [z₀, w₁]) := by
      intro n
      induction n with
      | zero => exact hInv_init
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hStep_pres _ ih).1
    let P := (step^[K₀.n]) [z₀, w₁]
    have hP_inv : Inv P := hIterInv K₀.n
    obtain ⟨hP_len, hP_nd, hP0, hP1, hP_consec, hP_mid_deg⟩ := hP_inv
    have hP_end_not2 : degS (P[P.length - 1]'(by omega)) ≠ 2 := by
      intro hdeg2_P
      have hAllDeg2 : ∀ m ≤ K₀.n,
          let Lm := (step^[m]) [z₀, w₁]
          degS (Lm[Lm.length - 1]'(by dsimp only [Lm]; have := (hIterInv m).1; omega)) = 2 := by
        intro m hm
        by_contra hnot2
        have hFixed : ∀ d : ℕ, (step^[m + d]) [z₀, w₁] = (step^[m]) [z₀, w₁] := by
          intro d
          induction d with
          | zero => rfl
          | succ d ih =>
            rw [Nat.add_succ, Function.iterate_succ_apply', ih]
            exact (hStep_pres _ (hIterInv m)).2.2 hnot2
        have hEqP : P = (step^[m]) [z₀, w₁] := by
          simpa only [P, Nat.add_sub_of_le hm] using hFixed (K₀.n - m)
        exact hnot2 (by simpa only [hEqP] using hdeg2_P)
      have hLenGrow : ∀ m ≤ K₀.n, ((step^[m]) [z₀, w₁]).length = 2 + m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply',
              (hStep_pres _ (hIterInv m)).2.1 (hAllDeg2 m (by omega)),
              ih (by omega)]
          omega
      have hP_len_big : P.length = K₀.n + 2 := by
        have := hLenGrow K₀.n le_rfl; dsimp only [P]; omega
      have hP_le_card : P.length ≤ K₀.n := by
        simpa only [Fintype.card_fin] using hP_nd.length_le_card
      omega
    have hP_in_verts : ∀ (i : ℕ) (hi : i < P.length), P[i]'hi ∈ lkVerts_s := by
      intro i hi
      simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi_lt : i + 1 < P.length
      · exact ⟨_, hP_consec i hi_lt, Finset.mem_insert_self _ _⟩
      · have hi_eq : i = P.length - 1 := by omega
        subst hi_eq
        refine ⟨{P[P.length - 2]'(by omega), P[P.length - 1]'hi}, ?_,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hk_eq : P.length - 2 + 1 = P.length - 1 := by omega
        simpa only [hk_eq] using hP_consec (P.length - 2) (by omega)
    have hP_end_deg1 : degS (P[P.length - 1]'(by omega)) = 1 := by
      rcases hDegS_12 _ (hP_in_verts (P.length - 1) (by omega)) with h1 | h2
      · exact h1
      · exact False.elim (hP_end_not2 h2)
    have hP_mid_notV : ∀ (i : ℕ) (hi : i < P.length), 0 < i → i + 1 < P.length →
        P[i]'hi ∉ V_S₀ := by
      intro i hi hpos hlt hiV
      have hi_surf : P[i]'hi ∈ S_surf :=
        hSurfInterEq ▸ Finset.mem_inter.mpr ⟨hP_in_verts i hi, hiV⟩
      obtain ⟨_, _, _, _, h1⟩ := hSurfDeg1 _ hi_surf
      have h2 := hP_mid_deg i hi hpos hlt
      omega
    have hIncP : ∀ (i : ℕ) (hi : i < P.length) (a : Finset (Fin K₀.n)),
        a ∈ lkEdges_s → P[i]'hi ∈ a →
        ∃ (j : ℕ) (hj : j + 1 < P.length),
          a = {P[j]'(Nat.lt_of_succ_lt hj), P[j + 1]'hj} := by
      intro i hi a ha_s hPi_a
      let Ei := lkEdges_s.filter (fun b => decide (P[i]'hi ∈ b))
      have hEi_nd : Ei.Nodup := hLkSNd.filter _
      have ha_Ei : a ∈ Ei := List.mem_filter.mpr ⟨ha_s, decide_eq_true hPi_a⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hEi_len1 : Ei.length = 1 := by
          dsimp only [Ei]; rw [hP0 (by omega)]; exact hdeg_z₀
        obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.mp hEi_len1
        have he0_Ei : ({P[0]'hi, P[1]'(by omega)} : Finset _) ∈ Ei :=
          List.mem_filter.mpr ⟨hP_consec 0 (by omega), decide_eq_true (Finset.mem_insert_self _ _)⟩
        rw [hb₀] at ha_Ei he0_Ei
        exact ⟨0, by omega, by rw [List.mem_singleton.mp ha_Ei, List.mem_singleton.mp he0_Ei]⟩
      · by_cases hi_last : i = P.length - 1
        · subst hi_last
          have hEi_len1 : Ei.length = 1 := hP_end_deg1
          obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.mp hEi_len1
          have hk_eq : P.length - 2 + 1 = P.length - 1 := by omega
          have hem_s : ({P[P.length - 2]'(by omega), P[P.length - 1]'hi} : Finset _) ∈ lkEdges_s := by
            simpa only [hk_eq] using hP_consec (P.length - 2) (by omega)
          have hem_Ei : ({P[P.length - 2]'(by omega), P[P.length - 1]'hi} : Finset _) ∈ Ei :=
            List.mem_filter.mpr ⟨hem_s, decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
          rw [hb₀] at ha_Ei hem_Ei
          refine ⟨P.length - 2, by omega, ?_⟩
          have heq_a : a = {P[P.length - 2]'(by omega), P[P.length - 1]'hi} := by
            rw [List.mem_singleton.mp ha_Ei, List.mem_singleton.mp hem_Ei]
          simpa only [hk_eq] using heq_a
        · have hpos : 0 < i := by omega
          have hlt : i + 1 < P.length := by omega
          have hEi_len2 : Ei.length = 2 := hP_mid_deg i hi hpos hlt
          let e₁ : Finset (Fin K₀.n) := {P[i - 1]'(by omega), P[i]'hi}
          let e₂ : Finset (Fin K₀.n) := {P[i]'hi, P[i + 1]'hlt}
          have he₁_s : e₁ ∈ lkEdges_s := by
            simpa only [e₁, Nat.sub_add_cancel (by omega : 1 ≤ i)] using hP_consec (i - 1) (by omega)
          have he₂_s : e₂ ∈ lkEdges_s := hP_consec i hlt
          have he₁₂ : e₁ ≠ e₂ := by
            intro hab
            have h_in : P[i - 1]'(by omega) ∈ e₂ := hab ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp h_in with h1 | h2
            · have := (hP_nd.getElem_inj_iff).mp h1; omega
            · have := (hP_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
          have hSub2 : ({e₁, e₂} : Finset _) ⊆ Ei.toFinset := by
            intro b hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rw [List.mem_toFinset, List.mem_filter]
            rcases hb with rfl | rfl
            · exact ⟨he₁_s, decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · exact ⟨he₂_s, decide_eq_true (Finset.mem_insert_self _ _)⟩
          have hEi_fin : ({e₁, e₂} : Finset _) = Ei.toFinset :=
            Finset.eq_of_subset_of_card_le hSub2
              (by rw [List.toFinset_card_of_nodup hEi_nd, hEi_len2, Finset.card_pair he₁₂])
          have ha_in12 : a ∈ ({e₁, e₂} : Finset _) := hEi_fin ▸ List.mem_toFinset.mpr ha_Ei
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in12
          rcases ha_in12 with rfl | rfl
          · refine ⟨i - 1, by omega, ?_⟩
            simp only [e₁, Nat.sub_add_cancel (by omega : 1 ≤ i)]
          · exact ⟨i, hlt, rfl⟩
    have hSurf_sub_P : S_surf ⊆ P.toFinset := by
      by_cases hb : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b
      · have hcard1 : S_surf.card = 1 := by
          rw [hSurfCardEq, (hEdgeDeg e he heV he2).1 hb]
        obtain ⟨z_only, hz_eq⟩ := Finset.card_eq_one.mp hcard1
        have hz₀_eq : z₀ = z_only := Finset.mem_singleton.mp (hz_eq ▸ hz₀_surf)
        rw [hz_eq, ← hz₀_eq, Finset.singleton_subset_iff, List.mem_toFinset]
        rw [← hP0 (by omega)]
        exact List.getElem_mem _
      · have hcard2 : S_surf.card = 2 := by
          rw [hSurfCardEq, (hEdgeDeg e he heV he2).2 hb]
        let z_end := P[P.length - 1]'(by omega)
        have hzend_in_V : z_end ∈ V_S₀ := by
          by_contra hnotV
          have hzend_s : z_end ∈ lkVerts_s := hP_in_verts (P.length - 1) (by omega)
          simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and] at hzend_s
          obtain ⟨a, ha_s, hza⟩ := hzend_s
          rw [hLkS_eq] at ha_s
          obtain ⟨ha_lk, hdec_s⟩ := List.mem_filter.mp ha_s
          have hzend_lk : z_end ∈ lkVerts := by
            simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨a, ha_lk, hza⟩
          obtain ⟨_, hconst, hfilt_eq⟩ := hOffSurf z_end hzend_lk hnotV
          have hs_z : sideOfSimp (insert z_end e) = s := by
            rw [← hconst a ha_lk hza]; exact hOfDec hdec_s
          have hdeg2_int : degS z_end = 2 := by
            dsimp only [degS]; rw [hfilt_eq hs_z]; exact hLk7.2.2 hb z_end hzend_lk
          exact absurd hP_end_deg1 (by dsimp only [z_end] at hdeg2_int; omega)
        have hzend_surf : z_end ∈ S_surf :=
          hSurfInterEq ▸ Finset.mem_inter.mpr ⟨hP_in_verts (P.length - 1) (by omega), hzend_in_V⟩
        have hz₀_ne_end : z₀ ≠ z_end := by
          rw [← hP0 (by omega)]
          exact fun heq => by have := (hP_nd.getElem_inj_iff).mp heq; omega
        have hPairEq : ({z₀, z_end} : Finset _) = S_surf := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard2, Finset.card_pair hz₀_ne_end])
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← hPairEq]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl
        · rw [← hP0 (by omega)]; exact List.getElem_mem _
        · exact List.getElem_mem _
    have hP_verts : ∀ u : Fin K₀.n, u ∈ lkVerts_s ↔ u ∈ P := by
      intro u
      constructor
      · intro hu_s
        by_contra hu_not_P
        let R := lkVerts_s \ P.toFinset
        have hu_R : u ∈ R := Finset.mem_sdiff.mpr ⟨hu_s, mt List.mem_toFinset.mp hu_not_P⟩
        have hClosedR : ∀ x y : Fin K₀.n,
            (∃ a ∈ lkEdges, x ∈ a ∧ y ∈ a) → x ∈ R → y ∈ R := by
          rintro x y ⟨a, ha_lk, hxa, hya⟩ hxR
          obtain ⟨hx_s, hx_not_P⟩ := Finset.mem_sdiff.mp hxR
          have hx_lk : x ∈ lkVerts := by
            simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨a, ha_lk, hxa⟩
          have hx_not_V : x ∉ V_S₀ := fun hxV =>
            hx_not_P (hSurf_sub_P (Finset.mem_inter.mpr ⟨hx_lk, hxV⟩))
          simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and] at hx_s
          obtain ⟨a', ha'_s, hxa'⟩ := hx_s
          rw [hLkS_eq] at ha'_s
          obtain ⟨ha'_lk, hdec'_s⟩ := List.mem_filter.mp ha'_s
          obtain ⟨_, hconst, _⟩ := hOffSurf x hx_lk hx_not_V
          have hs_x : sideOfSimp (insert x e) = s := by
            rw [← hconst a' ha'_lk hxa']; exact hOfDec hdec'_s
          have ha_s : a ∈ lkEdges_s := by
            rw [hLkS_eq]
            exact List.mem_filter.mpr ⟨ha_lk, @decide_eq_true _ (Classical.propDecidable _)
              (by rw [hconst a ha_lk hxa, hs_x])⟩
          have hy_s : y ∈ lkVerts_s := by
            simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨a, ha_s, hya⟩
          refine Finset.mem_sdiff.mpr ⟨hy_s, ?_⟩
          intro hyP
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyP)
          obtain ⟨j, hj, rfl⟩ := hIncP i hi a ha_s hya
          apply hx_not_P
          rw [List.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
          rcases hxa with rfl | rfl <;> exact List.getElem_mem _
        have hu_lk : u ∈ lkVerts := by
          simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and] at hu_s
          obtain ⟨a, ha_s, hua⟩ := hu_s
          rw [hLkS_eq] at ha_s
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, (List.mem_filter.mp ha_s).1, hua⟩
        have hz₀_lk : z₀ ∈ lkVerts := (Finset.mem_inter.mp hz₀_surf).1
        have hPath := hLkConn_e.2 u hu_lk z₀ hz₀_lk
        have hR_trans : ∀ a b : Fin K₀.n,
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) a b →
            a ∈ R → b ∈ R := by
          intro a b hrel
          induction hrel with
          | refl => exact id
          | tail _ hstep ih => exact fun haR => hClosedR _ _ hstep (ih haR)
        have hz₀_R : z₀ ∈ R := hR_trans u z₀ hPath hu_R
        exact (Finset.mem_sdiff.mp hz₀_R).2 (hSurf_sub_P hz₀_surf)
      · intro huP
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huP
        exact hP_in_verts i hi
    have hP_edges : ∀ a : Finset (Fin K₀.n), a ∈ lkEdges_s ↔
        ∃ (j : ℕ) (hj : j + 1 < P.length),
          a = {P[j]'(Nat.lt_of_succ_lt hj), P[j + 1]'hj} := by
      intro a
      constructor
      · intro ha_s
        have ha_lk : a ∈ lkEdges := by rw [hLkS_eq] at ha_s; exact (List.mem_filter.mp ha_s).1
        obtain ⟨x, hxa⟩ := Finset.card_pos.mp (by rw [(hEdgeProps a ha_lk).1]; omega)
        have hx_s : x ∈ lkVerts_s := by
          simp only [lkVerts_s, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, ha_s, hxa⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts x).mp hx_s)
        exact hIncP i hi a ha_s hxa
      · rintro ⟨j, hj, rfl⟩
        exact hP_consec j hj
    refine ⟨hLkSNd, P, hP_len, hP_nd, ?_, ?_, ?_, ?_, hP_verts, hP_edges⟩
    · intro h0; rw [hP0 h0]; exact ⟨(Finset.mem_inter.mp hz₀_surf).2, hdeg_z₀⟩
    · intro h1; rw [hP1 h1]; exact hw₁_not_V
    · intro hm; exact hP_end_deg1
    · intro i hi hpos hlt; exact ⟨hP_mid_notV i hi hpos hlt, hP_mid_deg i hi hpos hlt⟩
  refine ⟨?_, ?_⟩
  · intro e he heV he2 s hs lkEdges_s lkVerts_s
    obtain ⟨_, P, hP_len, hP_nd, hP0, _, hPm, hP_mid, hP_verts, hP_edges⟩ :=
      hArcOf e he heV he2 s hs
    have hConn : IsSimpleGraphConn lkVerts_s lkEdges_s := by
      refine ⟨⟨P[0]'(by omega), (hP_verts _).mpr (List.getElem_mem _)⟩, ?_⟩
      have hStepIdx : ∀ i d : ℕ, ∀ h : i + d < P.length,
          Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges_s, a ∈ c ∧ b ∈ c)
            (P[i]'(by omega)) (P[i + d]'h) := by
        intro i d
        induction d with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro h
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          exact ⟨{P[i + d]'(by omega), P[i + d + 1]'h},
            (hP_edges _).mpr ⟨i + d, h, rfl⟩,
            Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hSymm : ∀ a b : Fin K₀.n,
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges_s, x ∈ c ∧ y ∈ c) a b →
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges_s, x ∈ c ∧ y ∈ c) b a := by
        intro a b hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨c, hc, h1, h2⟩
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨c, hc, h2, h1⟩) ih
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts u).mp hu)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts v).mp hv)
      rcases le_total i j with hij | hji
      · simpa only [Nat.add_sub_of_le hij] using hStepIdx i (j - i) (by omega)
      · exact hSymm _ _ (by simpa only [Nat.add_sub_of_le hji] using hStepIdx j (i - j) (by omega))
    have hDeg1Set : lkVerts_s.filter
        (fun u => (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 1) =
        {P[0]'(by omega), P[P.length - 1]'(by omega)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu_s, hdeg1⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts u).mp hu_s)
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inl rfl
        · by_cases him : i = P.length - 1
          · subst him; exact Or.inr rfl
          · have h2 := (hP_mid i hi (by omega) (by omega)).2
            dsimp only [lkEdges_s] at hdeg1 h2
            omega
      · rintro (rfl | rfl)
        · exact ⟨(hP_verts _).mpr (List.getElem_mem _), (hP0 (by omega)).2⟩
        · exact ⟨(hP_verts _).mpr (List.getElem_mem _), hPm (by omega)⟩
    have hEndsNe : P[0]'(by omega) ≠ P[P.length - 1]'(by omega) :=
      fun heq => by have := (hP_nd.getElem_inj_iff).mp heq; omega
    refine ⟨hConn, ?_, ?_⟩
    · rw [hDeg1Set, Finset.card_pair hEndsNe]
    · intro u hu_s
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts u).mp hu_s)
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (hP0 (by omega)).2
      · by_cases him : i = P.length - 1
        · subst him; exact Or.inl (hPm (by omega))
        · exact Or.inr (hP_mid i hi (by omega) (by omega)).2
  · intro e he heV he2
    let eV₁ : ↥(combManSimps K₀) ≃ Fin (combSd K₀).n := (combManSimps K₀).equivFin
    let lkEdges_sgn := (K₀.tets.filter (fun t =>
      @decide (e ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
        (Classical.propDecidable _))).map (fun t => tetFinset t \ e)
    let lkVerts_sgn := Finset.univ.filter (fun u => ∃ a ∈ lkEdges_sgn, u ∈ a)
    obtain ⟨_, P, hP_len, hP_nd, hP0, hP1, _, hP_mid, hP_verts, hP_edges⟩ :=
      hArcOf e he heV he2 sgn hSgn
    let m : ℕ := P.length - 1
    have hm1 : 1 ≤ m := by omega
    have hP_len_eq : P.length = m + 1 := by omega
    have hEndV_m2 : P[m]'(by omega) ∈ V_S₀ → 2 ≤ m := by
      intro hmV
      by_contra hlt2
      have hm_eq1 : m = 1 := by omega
      have h1_in_V : P[1]'(by omega) ∈ V_S₀ := by simpa only [hm_eq1] using hmV
      exact hP1 (by omega) h1_in_V
    let N_W : ℕ := if P[m]'(by omega) ∈ V_S₀ then 2 * m - 1 else 2 * m
    have hNW_ge2 : 2 ≤ N_W := by
      dsimp only [N_W]
      split_ifs with hmV
      · have := hEndV_m2 hmV; omega
      · omega
    have hTetMem : ∀ (j : ℕ) (hj : j < m),
        let ej : Finset (Fin K₀.n) := {P[j]'(by omega), P[j + 1]'(by omega)}
        Disjoint ej e ∧ (e ∪ ej).card = 4 ∧ e ∪ ej ∈ combManSimps K₀ ∧
        e ⊂ e ∪ ej ∧ ¬ (e ∪ ej ⊆ V_S₀) ∧ sideOfSimp (e ∪ ej) = sgn := by
      intro j hj ej
      have hej_s : ej ∈ lkEdges_sgn := (hP_edges ej).mpr ⟨j, by omega, rfl⟩
      rcases List.mem_map.mp hej_s with ⟨t, htf, hej_eq⟩
      obtain ⟨ht, hdec⟩ := List.mem_filter.mp htf
      obtain ⟨he_t, hs_t⟩ := hOfDec hdec
      have hdisj : Disjoint ej e := hej_eq ▸ Finset.sdiff_disjoint
      have hunion : e ∪ ej = tetFinset t := by
        rw [← hej_eq, Finset.union_sdiff_of_subset he_t]
      have hcard4 : (e ∪ ej).card = 4 := hunion ▸ hCard4 t ht
      have hmem : e ∪ ej ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by omega), t, ht, hunion ▸ Finset.Subset.rfl⟩
      have hssub : e ⊂ e ∪ ej :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => by
          rw [← heq] at hcard4; omega⟩
      have hnotV : ¬ (e ∪ ej ⊆ V_S₀) := fun hV => by
        have := hNo4 (e ∪ ej) hmem hV; omega
      exact ⟨hdisj, hcard4, hmem, hssub, hnotV, hunion ▸ hs_t⟩
    have hTriMem : ∀ (i : ℕ) (hi : i ≤ m), 1 ≤ i → P[i]'(by omega) ∉ V_S₀ →
        P[i]'(by omega) ∉ e ∧ (insert (P[i]'(by omega)) e).card = 3 ∧
        insert (P[i]'(by omega)) e ∈ combManSimps K₀ ∧
        e ⊂ insert (P[i]'(by omega)) e ∧
        ¬ (insert (P[i]'(by omega)) e ⊆ V_S₀) ∧
        sideOfSimp (insert (P[i]'(by omega)) e) = sgn := by
      intro i hi hi1 hPi_notV
      have hj_lt : i - 1 < m := by omega
      obtain ⟨hdisj, _, hmem4, _, hnotV4, hs4⟩ := hTetMem (i - 1) hj_lt
      have hPi_in_ej : P[i]'(by omega) ∈ ({P[i - 1]'(by omega), P[i - 1 + 1]'(by omega)} : Finset _) := by
        have hidx : i - 1 + 1 = i := by omega
        simp [hidx]
      have hPi_not_e : P[i]'(by omega) ∉ e := Finset.disjoint_left.mp hdisj hPi_in_ej
      have hcard3 : (insert (P[i]'(by omega)) e).card = 3 := by
        rw [Finset.card_insert_of_notMem hPi_not_e, he2]
      have hins_sub : insert (P[i]'(by omega)) e ⊆
          e ∪ {P[i - 1]'(by omega), P[i - 1 + 1]'(by omega)} :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right e hPi_in_ej, Finset.subset_union_left⟩
      obtain ⟨_, t, ht, hsub_t⟩ := (hSimpIff _).mp hmem4
      have hmem3 : insert (P[i]'(by omega)) e ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.insert_nonempty _ e, t, ht, Finset.Subset.trans hins_sub hsub_t⟩
      have hssub3 : e ⊂ insert (P[i]'(by omega)) e :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ e, fun heq => by
          rw [← heq] at hcard3; omega⟩
      have hnotV3 : ¬ (insert (P[i]'(by omega)) e ⊆ V_S₀) := fun hV =>
        hPi_notV (hV (Finset.mem_insert_self _ e))
      obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hinter3 : (insert (P[i]'(by omega)) e ∩ V_S₀).Nonempty :=
        ⟨v_e, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv_e, heV hv_e⟩⟩
      have hs3 : sideOfSimp (insert (P[i]'(by omega)) e) = sgn := by
        rw [hSideMono _ hmem3 _ hmem4 hins_sub hinter3 hnotV3, hs4]
      exact ⟨hPi_not_e, hcard3, hmem3, hssub3, hnotV3, hs3⟩
    have hIdxBounds : ∀ r : Fin N_W,
        (r.val % 2 = 0 → r.val / 2 < m) ∧
        (r.val % 2 ≠ 0 → r.val / 2 + 1 ≤ m ∧ P[r.val / 2 + 1]'(by
          have hr := r.isLt; dsimp only [N_W] at hr; split_ifs at hr <;> omega) ∉ V_S₀) := by
      intro r
      have hr := r.isLt
      constructor
      · intro heven
        dsimp only [N_W] at hr
        split_ifs at hr <;> omega
      · intro hodd
        dsimp only [N_W] at hr
        split_ifs at hr with hmV
        · have hi_lt : r.val / 2 + 1 < m := by omega
          exact ⟨by omega, (hP_mid (r.val / 2 + 1) (by omega) (by omega) (by omega)).1⟩
        · refine ⟨by omega, ?_⟩
          by_cases hi_eq : r.val / 2 + 1 = m
          · simpa only [hi_eq] using hmV
          · exact (hP_mid (r.val / 2 + 1) (by omega) (by omega) (by omega)).1
    let wFn : Fin N_W → Fin (combSd K₀).n := fun r =>
      if hr0 : r.val % 2 = 0 then
        let j := r.val / 2
        eV₁ ⟨e ∪ {P[j]'(by have := (hIdxBounds r).1 hr0; omega),
                  P[j + 1]'(by have := (hIdxBounds r).1 hr0; omega)},
            (hTetMem j ((hIdxBounds r).1 hr0)).2.2.1⟩
      else
        let i := r.val / 2 + 1
        eV₁ ⟨insert (P[i]'(by have := (hIdxBounds r).2 hr0; omega)) e,
            (hTriMem i ((hIdxBounds r).2 hr0).1 (by omega) ((hIdxBounds r).2 hr0).2).2.2.1⟩
    let W_e : List (Fin (combSd K₀).n) := List.ofFn wFn
    have hWe_len : W_e.length = N_W := List.length_ofFn
    have hwFn_even : ∀ (r : Fin N_W) (hr0 : r.val % 2 = 0),
        (eV₁.symm (wFn r)).1 =
          e ∪ {P[r.val / 2]'(by have := (hIdxBounds r).1 hr0; omega),
               P[r.val / 2 + 1]'(by have := (hIdxBounds r).1 hr0; omega)} := by
      intro r hr0
      dsimp only [wFn]
      rw [dif_pos hr0]
      exact congrArg Subtype.val (eV₁.symm_apply_apply _)
    have hwFn_odd : ∀ (r : Fin N_W) (hr1 : r.val % 2 ≠ 0),
        (eV₁.symm (wFn r)).1 =
          insert (P[r.val / 2 + 1]'(by have := (hIdxBounds r).2 hr1; omega)) e := by
      intro r hr1
      dsimp only [wFn]
      rw [dif_neg hr1]
      exact congrArg Subtype.val (eV₁.symm_apply_apply _)
    have hWe_card : ∀ r : Fin N_W,
        (r.val % 2 = 0 → ((eV₁.symm (wFn r)).1).card = 4) ∧
        (r.val % 2 ≠ 0 → ((eV₁.symm (wFn r)).1).card = 3) := by
      intro r
      constructor
      · intro hr0
        rw [hwFn_even r hr0]
        exact (hTetMem (r.val / 2) ((hIdxBounds r).1 hr0)).2.1
      · intro hr1
        rw [hwFn_odd r hr1]
        exact (hTriMem (r.val / 2 + 1) ((hIdxBounds r).2 hr1).1 (by omega) ((hIdxBounds r).2 hr1).2).2.1
    have hWe_inj : Function.Injective wFn := by
      intro r₁ r₂ heq
      have hη_eq : (eV₁.symm (wFn r₁)).1 = (eV₁.symm (wFn r₂)).1 := by rw [heq]
      have hcard_eq : ((eV₁.symm (wFn r₁)).1).card = ((eV₁.symm (wFn r₂)).1).card := by rw [hη_eq]
      by_cases hp1 : r₁.val % 2 = 0
      · have hp2 : r₂.val % 2 = 0 := by
          by_contra hp2n
          rw [(hWe_card r₁).1 hp1, (hWe_card r₂).2 hp2n] at hcard_eq
          omega
        rw [hwFn_even r₁ hp1, hwFn_even r₂ hp2] at hη_eq
        let j₁ := r₁.val / 2
        let j₂ := r₂.val / 2
        have hdisj₁ := (hTetMem j₁ ((hIdxBounds r₁).1 hp1)).1
        have hdisj₂ := (hTetMem j₂ ((hIdxBounds r₂).1 hp2)).1
        have hej_eq : ({P[j₁]'(by have := (hIdxBounds r₁).1 hp1; omega),
                        P[j₁ + 1]'(by have := (hIdxBounds r₁).1 hp1; omega)} : Finset _) =
                      {P[j₂]'(by have := (hIdxBounds r₂).1 hp2; omega),
                       P[j₂ + 1]'(by have := (hIdxBounds r₂).1 hp2; omega)} := by
          ext x
          constructor
          · intro hx
            have hxe : x ∉ e := Finset.disjoint_left.mp hdisj₁ hx
            have hxu : x ∈ e ∪ _ := hη_eq ▸ Finset.mem_union_right e hx
            rcases Finset.mem_union.mp hxu with h1 | h2
            · exact False.elim (hxe h1)
            · exact h2
          · intro hx
            have hxe : x ∉ e := Finset.disjoint_left.mp hdisj₂ hx
            have hxu : x ∈ e ∪ _ := hη_eq.symm ▸ Finset.mem_union_right e hx
            rcases Finset.mem_union.mp hxu with h1 | h2
            · exact False.elim (hxe h1)
            · exact h2
        have h_in1 : P[j₁]'(by have := (hIdxBounds r₁).1 hp1; omega) ∈
            ({P[j₂]'(by have := (hIdxBounds r₂).1 hp2; omega),
              P[j₂ + 1]'(by have := (hIdxBounds r₂).1 hp2; omega)} : Finset _) :=
          hej_eq ▸ Finset.mem_insert_self _ _
        have h_in2 : P[j₁ + 1]'(by have := (hIdxBounds r₁).1 hp1; omega) ∈
            ({P[j₂]'(by have := (hIdxBounds r₂).1 hp2; omega),
              P[j₂ + 1]'(by have := (hIdxBounds r₂).1 hp2; omega)} : Finset _) :=
          hej_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h_in1 h_in2
        have hj1_cases : j₁ = j₂ ∨ j₁ = j₂ + 1 := by
          rcases h_in1 with h | h
          · exact Or.inl ((hP_nd.getElem_inj_iff).mp h)
          · exact Or.inr ((hP_nd.getElem_inj_iff).mp h)
        have hj1s_cases : j₁ + 1 = j₂ ∨ j₁ + 1 = j₂ + 1 := by
          rcases h_in2 with h | h
          · exact Or.inl ((hP_nd.getElem_inj_iff).mp h)
          · exact Or.inr ((hP_nd.getElem_inj_iff).mp h)
        apply Fin.ext; dsimp only [j₁, j₂] at hj1_cases hj1s_cases; omega
      · have hp2 : r₂.val % 2 ≠ 0 := by
          intro hp2e
          rw [(hWe_card r₁).2 hp1, (hWe_card r₂).1 hp2e] at hcard_eq
          omega
        rw [hwFn_odd r₁ hp1, hwFn_odd r₂ hp2] at hη_eq
        let i₁ := r₁.val / 2 + 1
        let i₂ := r₂.val / 2 + 1
        have hnot1 := (hTriMem i₁ ((hIdxBounds r₁).2 hp1).1 (by omega) ((hIdxBounds r₁).2 hp1).2).1
        have h_in : P[i₁]'(by have := (hIdxBounds r₁).2 hp1; omega) ∈
            insert (P[i₂]'(by have := (hIdxBounds r₂).2 hp2; omega)) e :=
          hη_eq ▸ Finset.mem_insert_self _ e
        rcases Finset.mem_insert.mp h_in with hPi_eq | h_in_e
        · have hi_eq : i₁ = i₂ := (hP_nd.getElem_inj_iff).mp hPi_eq
          apply Fin.ext; dsimp only [i₁, i₂] at hi_eq; omega
        · exact False.elim (hnot1 h_in_e)
    have hWe_nd : W_e.Nodup := List.nodup_ofFn.mpr hWe_inj
    have hWe_mem_iff : ∀ u : Fin (combSd K₀).n,
        u ∈ W_e ↔ u ∈ sd2PosetVerts K₀ V_S₀ sideOfSimp sgn e := by
      intro u
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨r, rfl⟩
        simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        change e ⊂ (eV₁.symm (wFn r)).1 ∧ ¬ ((eV₁.symm (wFn r)).1 ⊆ V_S₀) ∧
          sideOfSimp (eV₁.symm (wFn r)).1 = sgn
        by_cases hr0 : r.val % 2 = 0
        · rw [hwFn_even r hr0]
          obtain ⟨_, _, _, hssub, hnotV, hs_eq⟩ := hTetMem (r.val / 2) ((hIdxBounds r).1 hr0)
          exact ⟨hssub, hnotV, hs_eq⟩
        · rw [hwFn_odd r hr0]
          obtain ⟨_, _, _, hssub, hnotV, hs_eq⟩ :=
            hTriMem (r.val / 2 + 1) ((hIdxBounds r).2 hr0).1 (by omega) ((hIdxBounds r).2 hr0).2
          exact ⟨hssub, hnotV, hs_eq⟩
      · intro hu
        simp only [sd2PosetVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨he_ssub, hη_notV, hη_side⟩ := hu
        let η := (eV₁.symm u).1
        change e ⊂ η at he_ssub
        change ¬ (η ⊆ V_S₀) at hη_notV
        change sideOfSimp η = sgn at hη_side
        have hη_gt2 : 2 < η.card := he2 ▸ Finset.card_lt_card he_ssub
        obtain ⟨_, t₀, ht₀, hη_t₀⟩ := (hSimpIff η).mp (eV₁.symm u).2
        have hη_le4 : η.card ≤ 4 := (hCard4 t₀ ht₀) ▸ Finset.card_le_card hη_t₀
        have hCases : η.card = 3 ∨ η.card = 4 := by omega
        rcases hCases with hc3 | hc4
        · have hsdiff1 : (η \ e).card = 1 := by
            rw [Finset.card_sdiff_of_subset he_ssub.1, hc3, he2]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff1
          obtain ⟨hw_η, hw_not_e⟩ := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
          have hη_ins : η = insert w e := by
            calc η = e ∪ (η \ e) := (Finset.union_sdiff_of_subset he_ssub.1).symm
              _ = e ∪ {w} := by rw [hw_eq]
              _ = insert w e := by rw [Finset.union_comm]; rfl
          have hw_notV : w ∉ V_S₀ := fun hwV =>
            hη_notV (hη_ins.symm ▸ Finset.insert_subset_iff.mpr ⟨hwV, heV⟩)
          obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          have hinter : (η ∩ V_S₀).Nonempty := ⟨v_e, Finset.mem_inter.mpr ⟨he_ssub.1 hv_e, heV hv_e⟩⟩
          have ht₀_mem : tetFinset t₀ ∈ combManSimps K₀ :=
            (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t₀ ht₀]; omega), t₀, ht₀, Finset.Subset.rfl⟩
          have hs_t₀ : sideOfSimp (tetFinset t₀) = sgn := by
            rw [← hη_side]
            exact (hSideMono η (eV₁.symm u).2 (tetFinset t₀) ht₀_mem hη_t₀ hinter hη_notV).symm
          have ha_s : tetFinset t₀ \ e ∈ lkEdges_sgn :=
            List.mem_map.mpr ⟨t₀, List.mem_filter.mpr
              ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _)
                ⟨Finset.Subset.trans he_ssub.1 hη_t₀, hs_t₀⟩⟩, rfl⟩
          have hw_s : w ∈ lkVerts_sgn := by
            simp only [lkVerts_sgn, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨tetFinset t₀ \ e, ha_s, Finset.mem_sdiff.mpr ⟨hη_t₀ hw_η, hw_not_e⟩⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hP_verts w).mp hw_s)
          have hi_ne0 : i ≠ 0 := fun hi0 => by subst hi0; exact hw_notV (hP0 (by omega)).1
          have hr_lt : 2 * i - 1 < N_W := by
            dsimp only [N_W]
            split_ifs with hmV
            · have hi_ne_m : i ≠ m := fun him => by subst him; exact hw_notV hmV
              omega
            · omega
          refine ⟨⟨2 * i - 1, hr_lt⟩, ?_⟩
          have hr_odd : (2 * i - 1) % 2 ≠ 0 := by omega
          have hr_div : (2 * i - 1) / 2 + 1 = i := by omega
          apply eV₁.symm.injective
          apply Subtype.ext
          rw [hwFn_odd ⟨2 * i - 1, hr_lt⟩ hr_odd]
          change insert (P[(2 * i - 1) / 2 + 1]'(by omega)) e = η
          simpa only [hr_div] using hη_ins.symm
        · have hη_eq_t₀ : η = tetFinset t₀ :=
            Finset.eq_of_subset_of_card_le hη_t₀ (by rw [hCard4 t₀ ht₀, hc4])
          have ha_s : η \ e ∈ lkEdges_sgn := by
            rw [hη_eq_t₀]
            exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr
              ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _)
                ⟨hη_eq_t₀ ▸ he_ssub.1, hη_eq_t₀ ▸ hη_side⟩⟩, rfl⟩
          obtain ⟨j, hj, hej_eq⟩ := (hP_edges (η \ e)).mp ha_s
          have hr_lt : 2 * j < N_W := by
            dsimp only [N_W]; split_ifs <;> omega
          refine ⟨⟨2 * j, hr_lt⟩, ?_⟩
          have hr_even : (2 * j) % 2 = 0 := by omega
          have hr_div : (2 * j) / 2 = j := by omega
          apply eV₁.symm.injective
          apply Subtype.ext
          rw [hwFn_even ⟨2 * j, hr_lt⟩ hr_even]
          change e ∪ {P[(2 * j) / 2]'(by omega), P[(2 * j) / 2 + 1]'(by omega)} = η
          simp only [hr_div, ← hej_eq]
          exact Finset.union_sdiff_of_subset he_ssub.1
    have hNW_le : N_W ≤ 2 * m := by
      dsimp only [N_W]; split_ifs <;> omega
    have hWe_consec : ∀ β : Finset (Fin (combSd K₀).n), β.card = 2 →
        (β ∈ sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e ↔
          ∃ (k : ℕ) (hk : k + 1 < W_e.length),
            β = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk}) := by
      intro β hβ2
      rw [hPosetSimpsIff]
      constructor
      · rintro ⟨_, hβ_verts, hβ_chain⟩
        obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hβ2
        obtain ⟨r₁, rfl⟩ := List.mem_ofFn.mp ((hWe_mem_iff u₁).mpr (hβ_verts (Finset.mem_insert_self _ _)))
        obtain ⟨r₂, rfl⟩ := List.mem_ofFn.mp ((hWe_mem_iff u₂).mpr
          (hβ_verts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        have hr_ne : r₁ ≠ r₂ := fun heq => hu₁₂ (congrArg wFn heq)
        have hSubAdj : ∀ (a b : Fin N_W), a ≠ b →
            (eV₁.symm (wFn a)).1 ⊆ (eV₁.symm (wFn b)).1 →
            ∃ (k : ℕ) (hk : k + 1 < W_e.length),
              ({wFn a, wFn b} : Finset _) = {W_e[k]'(Nat.lt_of_succ_lt hk), W_e[k + 1]'hk} := by
          intro a b hab hsub_ab
          have hssub_ab : (eV₁.symm (wFn a)).1 ⊂ (eV₁.symm (wFn b)).1 := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, fun heq => hab (hWe_inj ?_)⟩
            apply eV₁.symm.injective; exact Subtype.ext heq
          have hlt_card : ((eV₁.symm (wFn a)).1).card < ((eV₁.symm (wFn b)).1).card :=
            Finset.card_lt_card hssub_ab
          have ha_odd : a.val % 2 ≠ 0 := by
            intro ha0
            rw [(hWe_card a).1 ha0] at hlt_card
            by_cases hb0 : b.val % 2 = 0
            · rw [(hWe_card b).1 hb0] at hlt_card; omega
            · rw [(hWe_card b).2 hb0] at hlt_card; omega
          have hb_even : b.val % 2 = 0 := by
            by_contra hb1
            rw [(hWe_card a).2 ha_odd, (hWe_card b).2 hb1] at hlt_card; omega
          rw [hwFn_odd a ha_odd, hwFn_even b hb_even] at hsub_ab
          let i := a.val / 2 + 1
          let j := b.val / 2
          have hPi_not_e := (hTriMem i ((hIdxBounds a).2 ha_odd).1 (by omega) ((hIdxBounds a).2 ha_odd).2).1
          have hPi_in_u : P[i]'(by have := (hIdxBounds a).2 ha_odd; omega) ∈
              e ∪ {P[j]'(by have := (hIdxBounds b).1 hb_even; omega),
                   P[j + 1]'(by have := (hIdxBounds b).1 hb_even; omega)} :=
            hsub_ab (Finset.mem_insert_self _ e)
          have hPi_in_ej : P[i]'(by have := (hIdxBounds a).2 ha_odd; omega) ∈
              ({P[j]'(by have := (hIdxBounds b).1 hb_even; omega),
                P[j + 1]'(by have := (hIdxBounds b).1 hb_even; omega)} : Finset _) := by
            rcases Finset.mem_union.mp hPi_in_u with h1 | h2
            · exact False.elim (hPi_not_e h1)
            · exact h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hPi_in_ej
          rcases hPi_in_ej with hij0 | hij1
          · have hij_eq : i = j := (hP_nd.getElem_inj_iff).mp hij0
            have ha_next : a.val + 1 = b.val := by dsimp only [i, j] at hij_eq; omega
            have hk : a.val + 1 < W_e.length := by rw [hWe_len, ha_next]; exact b.isLt
            refine ⟨a.val, hk, ?_⟩
            simp only [W_e, List.getElem_ofFn]
            have hb_eq : (⟨a.val + 1, by rw [ha_next]; exact b.isLt⟩ : Fin N_W) = b := Fin.ext ha_next
            rw [hb_eq]
          · have hij_eq : i = j + 1 := (hP_nd.getElem_inj_iff).mp hij1
            have hb_next : b.val + 1 = a.val := by dsimp only [i, j] at hij_eq; omega
            have hk : b.val + 1 < W_e.length := by rw [hWe_len, hb_next]; exact a.isLt
            refine ⟨b.val, hk, ?_⟩
            simp only [W_e, List.getElem_ofFn]
            have ha_eq : (⟨b.val + 1, by rw [hb_next]; exact a.isLt⟩ : Fin N_W) = a := Fin.ext hb_next
            rw [ha_eq, Finset.pair_comm]
        rcases hβ_chain (wFn r₁) (Finset.mem_insert_self _ _)
            (wFn r₂) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h12 | h21
        · exact hSubAdj r₁ r₂ hr_ne h12
        · obtain ⟨k, hk, heq⟩ := hSubAdj r₂ r₁ hr_ne.symm h21
          exact ⟨k, hk, Finset.pair_comm (wFn r₁) (wFn r₂) ▸ heq⟩
      · rintro ⟨k, hk, rfl⟩
        have hk_NW : k + 1 < N_W := by rw [← hWe_len]; exact hk
        let rk : Fin N_W := ⟨k, Nat.lt_of_succ_lt hk_NW⟩
        let rk1 : Fin N_W := ⟨k + 1, hk_NW⟩
        have hget0 : W_e[k]'(Nat.lt_of_succ_lt hk) = wFn rk := by simp [W_e, rk]
        have hget1 : W_e[k + 1]'hk = wFn rk1 := by simp [W_e, rk1]
        rw [hget0, hget1]
        have hAdjComp : (eV₁.symm (wFn rk)).1 ⊆ (eV₁.symm (wFn rk1)).1 ∨
            (eV₁.symm (wFn rk1)).1 ⊆ (eV₁.symm (wFn rk)).1 := by
          by_cases hk0 : k % 2 = 0
          · right
            have hk1_odd : (k + 1) % 2 ≠ 0 := by omega
            have hdiv : (k + 1) / 2 = k / 2 := by omega
            have hbound_k : k / 2 + 1 < P.length := by
              have := hNW_le; have := hP_len_eq; omega
            have hbound_k1 : (k + 1) / 2 + 1 < P.length := by rw [hdiv]; exact hbound_k
            rw [hwFn_even rk hk0, hwFn_odd rk1 hk1_odd]
            dsimp only [rk, rk1]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxe
            · refine Finset.mem_union_right e ?_
              have : P[(k + 1) / 2 + 1]'hbound_k1 = P[k / 2 + 1]'hbound_k := by simp [hdiv]
              rw [this]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exact Finset.mem_union_left _ hxe
          · left
            have hk1_even : (k + 1) % 2 = 0 := by omega
            have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
            have hbound_k : (k + 1) / 2 < P.length := by
              have := hNW_le; have := hP_len_eq; omega
            have hbound_k0 : k / 2 + 1 < P.length := by rw [← hdiv]; exact hbound_k
            rw [hwFn_odd rk hk0, hwFn_even rk1 hk1_even]
            dsimp only [rk, rk1]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxe
            · refine Finset.mem_union_right e ?_
              have : P[k / 2 + 1]'hbound_k0 = P[(k + 1) / 2]'hbound_k := by simp [hdiv]
              rw [this]
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_union_left _ hxe
        refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact (hWe_mem_iff _).mp (List.mem_ofFn.mpr ⟨_, rfl⟩)
        · intro u₁ hu₁ u₂ hu₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
          · exact Or.inl Finset.Subset.rfl
          · exact hAdjComp
          · exact hAdjComp.symm
          · exact Or.inl Finset.Subset.rfl
    have hChi : sd2PosetChi K₀ V_S₀ sideOfSimp sgn e = 1 := by
      let S_all := sd2PosetSimps K₀ V_S₀ sideOfSimp sgn e
      have hCard12 : ∀ β ∈ S_all, β.card = 1 ∨ β.card = 2 := by
        intro β hβ
        obtain ⟨hβ_ne, hβ_verts, hβ_chain⟩ := (hPosetSimpsIff e β).mp hβ
        have hβ_pos : 0 < β.card := Finset.card_pos.mpr hβ_ne
        have hMaps : Set.MapsTo (fun u => ((eV₁.symm u).1).card) (↑β) (↑({3, 4} : Finset ℕ)) := by
          intro u hu
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ((hWe_mem_iff u).mpr (hβ_verts hu))
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases hr0 : r.val % 2 = 0
          · exact Or.inr ((hWe_card r).1 hr0)
          · exact Or.inl ((hWe_card r).2 hr0)
        have hInjCard : Set.InjOn (fun u => ((eV₁.symm u).1).card) (↑β) := by
          intro u₁ hu₁ u₂ hu₂ hceq
          dsimp only at hceq
          apply eV₁.symm.injective
          apply Subtype.ext
          rcases hβ_chain u₁ hu₁ u₂ hu₂ with h1 | h2
          · exact Finset.eq_of_subset_of_card_le h1 (le_of_eq hceq.symm)
          · exact (Finset.eq_of_subset_of_card_le h2 (le_of_eq hceq)).symm
        have hβ_le2 : β.card ≤ 2 := by
          have hle := Finset.card_le_card_of_injOn (fun u => ((eV₁.symm u).1).card) hMaps hInjCard
          have h34 : ({3, 4} : Finset ℕ).card = 2 := by decide
          omega
        omega
      let S₁ := S_all.filter (fun β => β.card = 1)
      let S₂ := S_all.filter (fun β => β.card = 2)
      have hUnion : S₁ ∪ S₂ = S_all := by
        ext β
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (hCard12 β h).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
      have hDisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro β h1 h2
        have hc1 := (Finset.mem_filter.mp h1).2
        have hc2 := (Finset.mem_filter.mp h2).2
        omega
      have hS₁_eq : S₁ = (Finset.univ : Finset (Fin N_W)).image (fun r => {wFn r}) := by
        ext β
        simp only [S₁, S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hβ, hc1⟩
          obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
          obtain ⟨_, hsub, _⟩ := (hPosetSimpsIff e {u}).mp hβ
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ((hWe_mem_iff u).mpr (hsub (Finset.mem_singleton_self u)))
          exact ⟨r, rfl⟩
        · rintro ⟨r, rfl⟩
          refine ⟨(hPosetSimpsIff e {wFn r}).mpr ⟨Finset.singleton_nonempty _, ?_, ?_⟩,
            Finset.card_singleton _⟩
          · rw [Finset.singleton_subset_iff]
            exact (hWe_mem_iff _).mp (List.mem_ofFn.mpr ⟨r, rfl⟩)
          · intro u₁ hu₁ u₂ hu₂
            rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
            exact Or.inl Finset.Subset.rfl
      have hS₁_card : S₁.card = N_W := by
        rw [hS₁_eq, Finset.card_image_of_injOn, Finset.card_fin]
        intro r₁ _ r₂ _ heq
        exact hWe_inj (Finset.singleton_injective heq)
      let pairFn : Fin (N_W - 1) → Finset (Fin (combSd K₀).n) := fun k =>
        {W_e[k.val]'(by rw [hWe_len]; omega), W_e[k.val + 1]'(by rw [hWe_len]; omega)}
      have hS₂_eq : S₂ = (Finset.univ : Finset (Fin (N_W - 1))).image pairFn := by
        ext β
        simp only [S₂, S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hβ, hc2⟩
          obtain ⟨k, hk, rfl⟩ := (hWe_consec β hc2).mp hβ
          exact ⟨⟨k, by rw [hWe_len] at hk; omega⟩, rfl⟩
        · rintro ⟨k, rfl⟩
          have hk : k.val + 1 < W_e.length := by rw [hWe_len]; omega
          have hneq : W_e[k.val]'(Nat.lt_of_succ_lt hk) ≠ W_e[k.val + 1]'hk :=
            fun heq => by have := (hWe_nd.getElem_inj_iff).mp heq; omega
          have hc2 : (pairFn k).card = 2 := Finset.card_pair hneq
          exact ⟨(hWe_consec (pairFn k) hc2).mpr ⟨k.val, hk, rfl⟩, hc2⟩
      have hS₂_card : S₂.card = N_W - 1 := by
        rw [hS₂_eq, Finset.card_image_of_injOn, Finset.card_fin]
        intro k₁ _ k₂ _ heq
        apply Fin.ext
        by_contra hne_k
        rcases lt_or_gt_of_ne hne_k with hlt | hgt
        · have h_in : W_e[k₁.val]'(by rw [hWe_len]; omega) ∈ pairFn k₂ :=
            heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp h_in with h1 | h2
          · have := (hWe_nd.getElem_inj_iff).mp h1; omega
          · have := (hWe_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
        · have h_in : W_e[k₂.val]'(by rw [hWe_len]; omega) ∈ pairFn k₁ :=
            heq.symm ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp h_in with h1 | h2
          · have := (hWe_nd.getElem_inj_iff).mp h1; omega
          · have := (hWe_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
      unfold sd2PosetChi
      change ∑ β ∈ S_all, (-1 : ℤ) ^ (β.card - 1) = 1
      rw [← hUnion, Finset.sum_union hDisj]
      have hSum1 : ∑ β ∈ S₁, (-1 : ℤ) ^ (β.card - 1) = (N_W : ℤ) := by
        calc ∑ β ∈ S₁, (-1 : ℤ) ^ (β.card - 1)
            = ∑ _ ∈ S₁, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun β hβ => ?_
              rw [(Finset.mem_filter.mp hβ).2]; norm_num
          _ = (S₁.card : ℤ) := by simp
          _ = (N_W : ℤ) := by rw [hS₁_card]
      have hSum2 : ∑ β ∈ S₂, (-1 : ℤ) ^ (β.card - 1) = -((N_W - 1 : ℕ) : ℤ) := by
        calc ∑ β ∈ S₂, (-1 : ℤ) ^ (β.card - 1)
            = ∑ _ ∈ S₂, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun β hβ => ?_
              rw [(Finset.mem_filter.mp hβ).2]; norm_num
          _ = -(S₂.card : ℤ) := by simp
          _ = -((N_W - 1 : ℕ) : ℤ) := by rw [hS₂_card]
      rw [hSum1, hSum2]
      omega
    exact ⟨hChi, W_e, hWe_len ▸ hNW_ge2, hWe_nd, hWe_mem_iff, hWe_consec⟩

 have part3_vert_predisk :
    ∀ (M : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (v : Fin K₀.n) (s : ℝ),
      IsLocalCombMan3 M K₀ →
      v ∈ V_S₀ →
      (s = 1 ∨ s = -1) →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      (∀ τ ∈ S₀, (dTriFinset τ).card = 3) →
      (∀ σ ∈ combManSimps K₀, σ ⊆ V_S₀ → σ.card ≤ 3) →
      (∀ v' ∈ V_S₀, ∃ τ ∈ S₀, v' ∈ dTriFinset τ) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (f ⊆ V_S₀ ↔ ∃ τ ∈ S₀, dTriFinset τ = f)) →
      (∀ τ ∈ S₀, ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
        ∃ t₀ ∈ K₀.tets, dTriFinset τ ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s' ∧
          ∀ w ∈ tetFinset t₀ \ dTriFinset τ, w ∉ V_S₀) →
      (∀ s₁ ∈ combManSimps K₀, ∀ s₂ ∈ combManSimps K₀,
        s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        (((∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 1) ∧
         ((¬ ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ e ⊆ f_b) →
            ((combManSimps K₀).filter (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ e ⊆ f)).card = 2))) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
        ∃ t₀ ∈ K₀.tets,
          f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = s ∧
          (∀ w ∈ tetFinset t₀ \ f, w ∉ V_S₀) ∧
          ∀ t' ∈ K₀.tets, f ⊆ tetFinset t' → sideOfSimp (tetFinset t') = s → t' = t₀) →
      (∀ e ∈ combManSimps K₀, e ⊆ V_S₀ → e.card = 2 →
        let lkEdges_s := (K₀.tets.filter (fun t =>
          @decide (e ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
            (Classical.propDecidable _))).map (fun t => tetFinset t \ e);
        let lkVerts_s := Finset.univ.filter (fun u => ∃ a ∈ lkEdges_s, u ∈ a);
        IsSimpleGraphConn lkVerts_s lkEdges_s ∧
        (lkVerts_s.filter (fun u =>
          (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts_s,
          (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 1 ∨
          (lkEdges_s.filter (fun a => decide (u ∈ a))).length = 2) →
      (let D_s := (K₀.tets.filter (fun t =>
        @decide (v ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v});
       let V_γ : Finset (Fin K₀.n) := (surf2Verts K₀.n D_s) ∩ V_S₀;
       IsSimpleGraphConn (surf2Verts K₀.n D_s) D_s →
       IsSd2CombPreDisk2 K₀.n D_s ∧
       (∀ T ∈ D_s, ¬ (T ⊆ V_γ)) ∧
       (∀ e ∈ surf2Edges K₀.n D_s, e ⊆ V_γ → e ∈ surf2BdryEdges K₀.n D_s) ∧
       (∀ u ∈ V_γ, ∃ e ∈ surf2BdryEdges K₀.n D_s, u ∈ e)) := by
  intro M K₀ V_S₀ S₀ sideOfSimp v s hLoc hv hs hCard4 hTri3 hNo4 hVertInS0 hSimp3 hCoOri
    hSideMono hEdgeDeg hUniqTet3_s hEdgeArc_s D_s V_γ hLkConn_vs
  have hOfDec : ∀ {p : Prop} {inst : Decidable p}, @decide p inst = true → p :=
    fun {p} {inst} h => @of_decide_eq_true p inst h
  have hBoolEq : ∀ (a b : Bool), (a = true ↔ b = true) → a = b := by
    intro a b h; cases a <;> cases b <;> tauto
  have hDecIff : ∀ {p : Prop} {inst : Decidable p}, (@decide p inst = true) ↔ p :=
    fun {p} {inst} => iff_of_eq (@decide_eq_true_eq p inst)
  have hSimpIff : ∀ q : Finset (Fin K₀.n), q ∈ combManSimps K₀ ↔ K₀.isSimplexOf q := by
    intro q
    simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
      Finset.mem_powerset, CombMan3.isSimplexOf, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨t, ht, hne, hsub⟩; exact ⟨hne, t, ht, hsub⟩
    · rintro ⟨hne, t, ht, hsub⟩; exact ⟨t, ht, hne, hsub⟩
  have hMapInj : ∀ {α β : Type} {f : α → β} {xs : List α},
      (xs.map f).Nodup → xs.Nodup ∧ ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
    intro α β f xs hnd
    induction xs with
    | nil => exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hfa, hnd_as⟩ := hnd
      obtain ⟨has_nd, hinj_as⟩ := ih hnd_as
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hfa (List.mem_map_of_mem ha), has_nd⟩, ?_⟩
      intro x hx y hy hfxy
      rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
      · rfl
      · exact False.elim (hfa (hfxy ▸ List.mem_map_of_mem hya))
      · exact False.elim (hfa (hfxy.symm ▸ List.mem_map_of_mem hxa))
      · exact hinj_as x hxa y hya hfxy
  have hNodupMapOn : ∀ {α β : Type} {f : α → β} {xs : List α},
      xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
    intro α β f xs hnd hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      rintro ha_mem
      rcases List.mem_map.mp ha_mem with ⟨b, hb, hfb⟩
      exact hnd.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm ▸ hb)
  obtain ⟨hTetsNd, hTetInj⟩ := hMapInj hLoc.2.1
  have hDs_ne : D_s ≠ [] := by
    intro he
    have hne := hLkConn_vs.1
    rw [he] at hne
    simp [surf2Verts] at hne
  have hDs_nd : D_s.Nodup := by
    dsimp only [D_s]
    refine hNodupMapOn (hTetsNd.filter _) ?_
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨h₁, hd₁⟩ := List.mem_filter.mp ht₁
    obtain ⟨h₂, hd₂⟩ := List.mem_filter.mp ht₂
    have hv₁ : v ∈ tetFinset t₁ := (hOfDec hd₁).1
    have hv₂ : v ∈ tetFinset t₂ := (hOfDec hd₂).1
    apply hTetInj t₁ h₁ t₂ h₂
    calc tetFinset t₁ = insert v (tetFinset t₁ \ {v}) := by
          rw [← Finset.erase_eq, Finset.insert_erase hv₁]
      _ = insert v (tetFinset t₂ \ {v}) := by rw [heq]
      _ = tetFinset t₂ := by rw [← Finset.erase_eq, Finset.insert_erase hv₂]
  have hDs_card3 : ∀ f ∈ D_s, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, htf, rfl⟩
    obtain ⟨ht, hd⟩ := List.mem_filter.mp htf
    have hvt : v ∈ tetFinset t := (hOfDec hd).1
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvt), hCard4 t ht, Finset.card_singleton]
  have hNoTri : ∀ T ∈ D_s, ¬ (T ⊆ V_γ) := by
    intro T hT hTVg
    rcases List.mem_map.mp hT with ⟨t, htf, rfl⟩
    obtain ⟨ht, hd⟩ := List.mem_filter.mp htf
    have hvt : v ∈ tetFinset t := (hOfDec hd).1
    have htV : tetFinset t ⊆ V_S₀ := by
      intro x hxt
      by_cases hxv : x = v
      · exact hxv ▸ hv
      · exact (Finset.mem_inter.mp (hTVg (Finset.mem_sdiff.mpr ⟨hxt, by simp [hxv]⟩))).2
    have ht_mem : tetFinset t ∈ combManSimps K₀ :=
      (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t ht]; omega), t, ht, Finset.Subset.rfl⟩
    have := hNo4 (tetFinset t) ht_mem htV
    rw [hCard4 t ht] at this; omega
  have hEdgeFiltLen : ∀ e' : Finset (Fin K₀.n), v ∉ e' →
      (D_s.filter (fun f => decide (e' ⊆ f))).length =
      (K₀.tets.filter (fun t =>
        @decide (insert v e' ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
          (Classical.propDecidable _))).length := by
    intro e' hv_not_e
    dsimp only [D_s]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro t _
    apply hBoolEq
    simp only [Function.comp_apply, Bool.and_eq_true, hDecIff]
    constructor
    · rintro ⟨he_sub, hvt, hs_t⟩
      exact ⟨Finset.insert_subset_iff.mpr ⟨hvt, Finset.Subset.trans he_sub Finset.sdiff_subset⟩, hs_t⟩
    · rintro ⟨hins_sub, hs_t⟩
      refine ⟨?_, hins_sub (Finset.mem_insert_self v e'), hs_t⟩
      intro x hxe
      exact Finset.mem_sdiff.mpr ⟨hins_sub (Finset.mem_insert_of_mem hxe),
        by have hne : x ≠ v := fun hxv => hv_not_e (hxv ▸ hxe); simp [hne]⟩
  have hEdgeProps : ∀ e' ∈ surf2Edges K₀.n D_s,
      v ∉ e' ∧
      (e' ⊆ V_S₀ → (D_s.filter (fun f => decide (e' ⊆ f))).length = 1) ∧
      (¬ (e' ⊆ V_S₀) →
        (D_s.filter (fun f => decide (e' ⊆ f))).length =
          (K₀.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length ∧
        ((D_s.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
         (D_s.filter (fun f => decide (e' ⊆ f))).length = 2)) := by
    intro e' he'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨he'2, f_w, hf_w, hef_w⟩ := he'
    rcases List.mem_map.mp hf_w with ⟨t_w, ht_wf, rfl⟩
    obtain ⟨ht_w, hd_w⟩ := List.mem_filter.mp ht_wf
    obtain ⟨hvt_w, hs_w⟩ := hOfDec hd_w
    have hv_not_e : v ∉ e' := fun hve => by have := hef_w hve; simp at this
    have hf3_card : (insert v e').card = 3 := by rw [Finset.card_insert_of_notMem hv_not_e, he'2]
    have hins_sub_w : insert v e' ⊆ tetFinset t_w :=
      Finset.insert_subset_iff.mpr ⟨hvt_w, Finset.Subset.trans hef_w Finset.sdiff_subset⟩
    have hf3_simp : K₀.isSimplexOf (insert v e') :=
      ⟨Finset.insert_nonempty v e', t_w, ht_w, hins_sub_w⟩
    refine ⟨hv_not_e, ?_, ?_⟩
    · intro he'V
      rw [hEdgeFiltLen e' hv_not_e]
      obtain ⟨t₀, ht₀, hsub₀, hs₀, _, huniq₀⟩ :=
        hUniqTet3_s (insert v e') hf3_card hf3_simp (Finset.insert_subset_iff.mpr ⟨hv, he'V⟩)
      let Lf := K₀.tets.filter (fun t =>
        @decide (insert v e' ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
          (Classical.propDecidable _))
      have hLf_nd : Lf.Nodup := hTetsNd.filter _
      have hLf_fin : Lf.toFinset = {t₀} := by
        ext t
        simp only [Lf, List.mem_toFinset, List.mem_filter, hDecIff, Finset.mem_singleton]
        exact ⟨fun ⟨ht, hsub, hs_t⟩ => huniq₀ t ht hsub hs_t,
          fun h => h ▸ ⟨ht₀, hsub₀, hs₀⟩⟩
      change Lf.length = 1
      rw [← List.toFinset_card_of_nodup hLf_nd, hLf_fin, Finset.card_singleton]
    · intro he'_notV
      have hf3_mem : insert v e' ∈ combManSimps K₀ := (hSimpIff _).mpr hf3_simp
      have hinter : (insert v e' ∩ V_S₀).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v e', hv⟩⟩
      have hf3_notV : ¬ (insert v e' ⊆ V_S₀) := fun hV =>
        he'_notV (Finset.Subset.trans (Finset.subset_insert v e') hV)
      have ht_w_mem : tetFinset t_w ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t_w ht_w]; omega), t_w, ht_w, Finset.Subset.rfl⟩
      have hs_f3 : sideOfSimp (insert v e') = s := by
        rw [hSideMono (insert v e') hf3_mem (tetFinset t_w) ht_w_mem hins_sub_w hinter hf3_notV, hs_w]
      have hLenEq : (D_s.filter (fun f => decide (e' ⊆ f))).length =
          (K₀.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length := by
        rw [hEdgeFiltLen e' hv_not_e]
        congr 1
        apply List.filter_congr
        intro t ht
        apply hBoolEq
        simp only [hDecIff]
        refine ⟨fun h => h.1, fun hsub => ⟨hsub, ?_⟩⟩
        have ht_mem : tetFinset t ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t ht]; omega), t, ht, Finset.Subset.rfl⟩
        rw [← hSideMono (insert v e') hf3_mem (tetFinset t) ht_mem hsub hinter hf3_notV, hs_f3]
      exact ⟨hLenEq, hLenEq ▸ hLoc.2.2.2.2.2.1 (insert v e') hf3_card hf3_simp⟩
  have hClause4 : ∀ e' ∈ surf2Edges K₀.n D_s,
      (D_s.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
      (D_s.filter (fun f => decide (e' ⊆ f))).length = 2 := by
    intro e' he'
    by_cases he'V : e' ⊆ V_S₀
    · exact Or.inl ((hEdgeProps e' he').2.1 he'V)
    · exact ((hEdgeProps e' he').2.2 he'V).2
  have hNoIntEdge : ∀ e' ∈ surf2Edges K₀.n D_s, e' ⊆ V_γ → e' ∈ surf2BdryEdges K₀.n D_s := by
    intro e' he' he'Vg
    exact Finset.mem_filter.mpr
      ⟨he', (hEdgeProps e' he').2.1 (Finset.Subset.trans he'Vg Finset.inter_subset_right)⟩
  have hNoIntVert : ∀ u ∈ V_γ, ∃ e' ∈ surf2BdryEdges K₀.n D_s, u ∈ e' := by
    intro u huVg
    obtain ⟨hu_verts, huV⟩ := Finset.mem_inter.mp huVg
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_verts
    obtain ⟨f_w, hf_w, huf_w⟩ := hu_verts
    rcases List.mem_map.mp hf_w with ⟨t_w, ht_wf, rfl⟩
    obtain ⟨ht_w, hd_w⟩ := List.mem_filter.mp ht_wf
    have hvt_w : v ∈ tetFinset t_w := (hOfDec hd_w).1
    obtain ⟨hut_w, huv_s⟩ := Finset.mem_sdiff.mp huf_w
    have huv : u ≠ v := by simpa using huv_s
    have he_vu_sub : ({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t_w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have he_vu_mem : ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ :=
      (hSimpIff _).mpr ⟨Finset.insert_nonempty v {u}, t_w, ht_w, he_vu_sub⟩
    have he_vu_V : ({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have he_vu_2 : ({v, u} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair huv.symm
    have hF_pos : 0 < ((combManSimps K₀).filter
        (fun f => f.card = 3 ∧ f ⊆ V_S₀ ∧ ({v, u} : Finset _) ⊆ f)).card := by
      by_cases hb : ∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ ({v, u} : Finset _) ⊆ f_b
      · rw [(hEdgeDeg {v, u} he_vu_mem he_vu_V he_vu_2).1 hb]; omega
      · rw [(hEdgeDeg {v, u} he_vu_mem he_vu_V he_vu_2).2 hb]; omega
    obtain ⟨f, hf_mem_f⟩ := Finset.card_pos.mp hF_pos
    obtain ⟨hf_mem, hf3, hfV, hvu_f⟩ := Finset.mem_filter.mp hf_mem_f
    obtain ⟨t₀, ht₀, hsub₀, hs₀, _, _⟩ := hUniqTet3_s f hf3 ((hSimpIff f).mp hf_mem) hfV
    let e' := f \ {v}
    have hvf : v ∈ f := hvu_f (Finset.mem_insert_self v {u})
    have huf : u ∈ f := hvu_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have he'2 : e'.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvf), hf3, Finset.card_singleton]
    have he'_edges : e' ∈ surf2Edges K₀.n D_s := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨he'2, tetFinset t₀ \ {v}, ?_, Finset.sdiff_subset_sdiff hsub₀ Finset.Subset.rfl⟩
      exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr
        ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₀ hvf, hs₀⟩⟩, rfl⟩
    have he'_V : e' ⊆ V_S₀ := Finset.Subset.trans Finset.sdiff_subset hfV
    exact ⟨e', Finset.mem_filter.mpr ⟨he'_edges, (hEdgeProps e' he'_edges).2.1 he'_V⟩,
      Finset.mem_sdiff.mpr ⟨huf, by simp [huv]⟩⟩
  have hClause7 : (surf2BdryEdges K₀.n D_s).Nonempty := by
    obtain ⟨τ₀, hτ₀, hv_τ₀⟩ := hVertInS0 v hv
    obtain ⟨t₀, ht₀, hsub₀, hs₀, _⟩ := hCoOri τ₀ hτ₀ s hs
    let f₀ := dTriFinset τ₀
    have hf₀3 : f₀.card = 3 := hTri3 τ₀ hτ₀
    have hf₀_simp : K₀.isSimplexOf f₀ := ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hsub₀⟩
    have hf₀V : f₀ ⊆ V_S₀ := (hSimp3 f₀ hf₀3 hf₀_simp).mpr ⟨τ₀, hτ₀, rfl⟩
    let e₀ := f₀ \ {v}
    have he₀2 : e₀.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_τ₀), hf₀3, Finset.card_singleton]
    have he₀_edges : e₀ ∈ surf2Edges K₀.n D_s := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨he₀2, tetFinset t₀ \ {v}, ?_, Finset.sdiff_subset_sdiff hsub₀ Finset.Subset.rfl⟩
      exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr
        ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _) ⟨hsub₀ hv_τ₀, hs₀⟩⟩, rfl⟩
    exact ⟨e₀, Finset.mem_filter.mpr
      ⟨he₀_edges, (hEdgeProps e₀ he₀_edges).2.1 (Finset.Subset.trans Finset.sdiff_subset hf₀V)⟩⟩
  have hClause5 : ∀ u ∈ surf2Verts K₀.n D_s,
      let lkEdges := (D_s.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ q ∈ lkEdges, w ∈ q)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e' ∈ surf2BdryEdges K₀.n D_s, u ∈ e') →
        (lkVerts.filter (fun w => (lkEdges.filter (fun q => decide (w ∈ q))).length = 1)).card = 2 ∧
        ∀ w ∈ lkVerts,
          (lkEdges.filter (fun q => decide (w ∈ q))).length = 1 ∨
          (lkEdges.filter (fun q => decide (w ∈ q))).length = 2) ∧
      ((¬ ∃ e' ∈ surf2BdryEdges K₀.n D_s, u ∈ e') →
        ∀ w ∈ lkVerts, (lkEdges.filter (fun q => decide (w ∈ q))).length = 2) := by
    intro u hu_verts lkEdges_u lkVerts_u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_verts
    obtain ⟨f_w, hf_w, huf_w⟩ := hu_verts
    rcases List.mem_map.mp hf_w with ⟨t_w, ht_wf, rfl⟩
    obtain ⟨ht_w, hd_w⟩ := List.mem_filter.mp ht_wf
    obtain ⟨hvt_w, hs_w⟩ := hOfDec hd_w
    obtain ⟨hut_w, huv_s⟩ := Finset.mem_sdiff.mp huf_w
    have huv : u ≠ v := by simpa using huv_s
    have hvu_sub_w : ({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t_w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hvu_simp : K₀.isSimplexOf ({v, u} : Finset (Fin K₀.n)) :=
      ⟨Finset.insert_nonempty v {u}, t_w, ht_w, hvu_sub_w⟩
    have hvu_mem : ({v, u} : Finset (Fin K₀.n)) ∈ combManSimps K₀ := (hSimpIff _).mpr hvu_simp
    have hvu_2 : ({v, u} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair huv.symm
    have hLkEdgesEq : lkEdges_u = (K₀.tets.filter (fun t =>
        @decide (({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t ∧ sideOfSimp (tetFinset t) = s)
          (Classical.propDecidable _))).map (fun t => tetFinset t \ {v, u}) := by
      dsimp only [lkEdges_u, D_s]
      rw [List.filter_map, List.map_map, List.filter_filter]
      have hFunEq : ((fun f : Finset (Fin K₀.n) => f \ {u}) ∘ fun t => tetFinset t \ {v}) =
          (fun t => tetFinset t \ {v, u}) := by
        funext t; ext x; simp [and_assoc, and_comm, and_left_comm]
      rw [hFunEq]
      congr 1
      apply List.filter_congr
      intro t _
      apply hBoolEq
      simp only [Function.comp_apply, Bool.and_eq_true, hDecIff]
      constructor
      · rintro ⟨hu_sdiff, hvt, hs_t⟩
        refine ⟨?_, hs_t⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hvt
        · exact (Finset.mem_sdiff.mp hu_sdiff).1
      · rintro ⟨hvu_t, hs_t⟩
        refine ⟨Finset.mem_sdiff.mpr ⟨hvu_t (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
          by simp [huv]⟩, hvu_t (Finset.mem_insert_self v {u}), hs_t⟩
    by_cases huV : u ∈ V_S₀
    · have huVg : u ∈ V_γ := Finset.mem_inter.mpr
        ⟨by simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨tetFinset t_w \ {v}, hf_w, huf_w⟩, huV⟩
      have hExBdry : ∃ e' ∈ surf2BdryEdges K₀.n D_s, u ∈ e' := hNoIntVert u huVg
      have hvu_V : ({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hArc := hEdgeArc_s {v, u} hvu_mem hvu_V hvu_2
      dsimp only [lkVerts_u]
      simp only [hLkEdgesEq]
      exact ⟨hArc.1, fun _ => ⟨hArc.2.1, hArc.2.2⟩, fun hn => False.elim (hn hExBdry)⟩
    · have hinter : (({v, u} : Finset (Fin K₀.n)) ∩ V_S₀).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v {u}, hv⟩⟩
      have hvu_notV : ¬ (({v, u} : Finset (Fin K₀.n)) ⊆ V_S₀) := fun hV =>
        huV (hV (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
      have ht_w_mem : tetFinset t_w ∈ combManSimps K₀ :=
        (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t_w ht_w]; omega), t_w, ht_w, Finset.Subset.rfl⟩
      have hs_vu : sideOfSimp {v, u} = s := by
        rw [hSideMono {v, u} hvu_mem (tetFinset t_w) ht_w_mem hvu_sub_w hinter hvu_notV, hs_w]
      have hAllSideS : ∀ t ∈ K₀.tets, ({v, u} : Finset _) ⊆ tetFinset t →
          sideOfSimp (tetFinset t) = s := by
        intro t ht hsub_t
        have ht_mem : tetFinset t ∈ combManSimps K₀ :=
          (hSimpIff _).mpr ⟨Finset.card_pos.mp (by rw [hCard4 t ht]; omega), t, ht, Finset.Subset.rfl⟩
        rw [← hSideMono {v, u} hvu_mem (tetFinset t) ht_mem hsub_t hinter hvu_notV, hs_vu]
      have hLkEdgesFull : lkEdges_u = (K₀.tets.filter (fun t =>
          decide (({v, u} : Finset (Fin K₀.n)) ⊆ tetFinset t))).map
          (fun t => tetFinset t \ {v, u}) := by
        rw [hLkEdgesEq]
        congr 1
        apply List.filter_congr
        intro t ht
        apply hBoolEq
        simp only [hDecIff]
        exact ⟨fun h => h.1, fun hsub => ⟨hsub, hAllSideS t ht hsub⟩⟩
      have hBdryIff : (∃ e' ∈ surf2BdryEdges K₀.n D_s, u ∈ e') ↔
          (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ ({v, u} : Finset _) ⊆ f_b) := by
        constructor
        · rintro ⟨e', he'_b, hue'⟩
          obtain ⟨he'_edges, hlen1⟩ := Finset.mem_filter.mp he'_b
          have he'_notV : ¬ (e' ⊆ V_S₀) := fun hV => huV (hV hue')
          obtain ⟨hv_not_e, _, hnotV_props⟩ := hEdgeProps e' he'_edges
          have hlen_full : (K₀.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length = 1 := by
            rw [← (hnotV_props he'_notV).1]; exact hlen1
          have he'2 : e'.card = 2 := by
            simp only [surf2Edges, Finset.mem_filter] at he'_edges; exact he'_edges.2.1
          have hf3 : (insert v e').card = 3 := by rw [Finset.card_insert_of_notMem hv_not_e, he'2]
          refine ⟨insert v e', ⟨hf3, hlen_full⟩, ?_⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxv | hxu
          · rw [hxv]; exact Finset.mem_insert_self v e'
          · rw [hxu]; exact Finset.mem_insert_of_mem hue'
        · rintro ⟨f_b, ⟨hfb3, hfb_len1⟩, hvu_fb⟩
          obtain ⟨t_b, htb_eq⟩ := List.length_eq_one_iff.mp hfb_len1
          have htb_mem_f : t_b ∈ K₀.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) :=
            htb_eq ▸ List.mem_singleton_self t_b
          obtain ⟨ht_b, hdec_b⟩ := List.mem_filter.mp htb_mem_f
          have hfb_tb : f_b ⊆ tetFinset t_b := hOfDec hdec_b
          have hs_tb : sideOfSimp (tetFinset t_b) = s :=
            hAllSideS t_b ht_b (Finset.Subset.trans hvu_fb hfb_tb)
          have hv_fb : v ∈ f_b := hvu_fb (Finset.mem_insert_self v {u})
          have hu_fb : u ∈ f_b := hvu_fb (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          let e' := f_b \ {v}
          have he'2 : e'.card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_fb), hfb3, Finset.card_singleton]
          have he'_edges : e' ∈ surf2Edges K₀.n D_s := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨he'2, tetFinset t_b \ {v}, ?_, Finset.sdiff_subset_sdiff hfb_tb Finset.Subset.rfl⟩
            exact List.mem_map.mpr ⟨t_b, List.mem_filter.mpr
              ⟨ht_b, @decide_eq_true _ (Classical.propDecidable _) ⟨hfb_tb hv_fb, hs_tb⟩⟩, rfl⟩
          have hue' : u ∈ e' := Finset.mem_sdiff.mpr ⟨hu_fb, by simp [huv]⟩
          have he'_notV : ¬ (e' ⊆ V_S₀) := fun hV => huV (hV hue')
          have hins_e' : insert v e' = f_b := by
            dsimp only [e']; rw [← Finset.erase_eq, Finset.insert_erase hv_fb]
          have hlen1 : (D_s.filter (fun f => decide (e' ⊆ f))).length = 1 := by
            rw [((hEdgeProps e' he'_edges).2.2 he'_notV).1, hins_e', hfb_len1]
          exact ⟨e', Finset.mem_filter.mpr ⟨he'_edges, hlen1⟩, hue'⟩
      have hLk7 := hLoc.2.2.2.2.2.2.1 {v, u} hvu_2 hvu_simp
      dsimp only [lkVerts_u]
      simp only [hLkEdgesFull]
      exact ⟨hLk7.1, fun hb => hLk7.2.1 (hBdryIff.mp hb), fun hnb => hLk7.2.2 (mt hBdryIff.mpr hnb)⟩
  exact ⟨⟨hDs_ne, hDs_nd, hDs_card3, hClause4, hClause5, hLkConn_vs, hClause7⟩,
    hNoTri, hNoIntEdge, hNoIntVert⟩

 intro M K₀ V_S₀ S₀ sideOfSimp sgn hLoc hSgn hTri3 hNo4 hVertInS0 hSimp3 hCoOri
   hSideVal hSideMono hLkConn hEdgeDeg hVertGamma
 obtain ⟨hCard4, hPosetSimpsIff, hUniqTet3, hConj1, hConj2, hChainBij⟩ :=
   part1_order_chains M K₀ V_S₀ S₀ sideOfSimp sgn hLoc hSgn hTri3 hNo4 hSimp3 hCoOri hSideMono
 obtain ⟨hEdgeArc, hConj3⟩ :=
   part2_edge_walk M K₀ V_S₀ sideOfSimp sgn hLoc hSgn hCard4 hNo4 hSideVal hSideMono
     hEdgeDeg hUniqTet3 hPosetSimpsIff
 refine ⟨hConj1, hConj2, hConj3, ?_⟩
 intro v hv
 have hPrePos := (part3_vert_predisk M K₀ V_S₀ S₀ sideOfSimp v 1 hLoc hv (Or.inl rfl)
   hCard4 hTri3 hNo4 hVertInS0 hSimp3 hCoOri hSideMono hEdgeDeg
   (fun f hf3 hfs hfV => hUniqTet3 f hf3 hfs hfV 1 (Or.inl rfl))
   (fun e he heV he2 => hEdgeArc e he heV he2 1 (Or.inl rfl))
   (hLkConn v hv 1 (Or.inl rfl))).1
 have hPreNeg := (part3_vert_predisk M K₀ V_S₀ S₀ sideOfSimp v (-1) hLoc hv (Or.inr rfl)
   hCard4 hTri3 hNo4 hVertInS0 hSimp3 hCoOri hSideMono hEdgeDeg
   (fun f hf3 hfs hfV => hUniqTet3 f hf3 hfs hfV (-1) (Or.inr rfl))
   (fun e he heV he2 => hEdgeArc e he heV he2 (-1) (Or.inr rfl))
   (hLkConn v hv (-1) (Or.inr rfl))).1
 obtain ⟨_, hNoTri, hNoIntEdge, hNoIntVert⟩ :=
   part3_vert_predisk M K₀ V_S₀ S₀ sideOfSimp v sgn hLoc hv hSgn
     hCard4 hTri3 hNo4 hVertInS0 hSimp3 hCoOri hSideMono hEdgeDeg
     (fun f hf3 hfs hfV => hUniqTet3 f hf3 hfs hfV sgn hSgn)
     (fun e he heV he2 => hEdgeArc e he heV he2 sgn hSgn)
     (hLkConn v hv sgn hSgn)
 have hChiSum := part4_vert_euler M K₀ V_S₀ S₀ sideOfSimp v hLoc hv hCard4 hNo4
   hSimp3 hCoOri hSideVal hSideMono hEdgeDeg (hVertGamma v hv)
 exact ⟨hPrePos, hPreNeg, hChiSum, hNoTri, hNoIntEdge, hNoIntVert, hChainBij v hv⟩

