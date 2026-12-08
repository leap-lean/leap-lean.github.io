import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part051

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_resplice_global_vert_lift_and_buffer : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (Q_f : List (Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n))
      (t₀_f : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n)
      (ψ_f : R3 → (Fin K_f.n → ℝ))
      (φ_f : (Fin K_f.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (u_f : Fin K_f.n → ℝ)
      (c_in_g c_in_b c_out_b c_out_g : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
        π_raw B_in_raw B_out_raw →
      IsPBTCValidBuffer K_f Q_f t₀_f ψ_f φ_f A_t0 →
      (∀ t ∈ K_f.tets,
        (∃ t_q ∈ Q_f, ∃ v_q ∈ zhTetFinset t_q, v_q ∈ zhTetFinset t) →
        ∀ v ∈ zhTetFinset t, c_out_g < u_f v) →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      let K₁ := pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      ∃ (ι_f : Fin K_f.n → Fin K₁.n) (φ_buf₁ : (Fin K₁.n → ℝ) → R3),
        Function.Injective ι_f ∧
        (∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f v) 1) = Pi.single v 1) ∧
        IsPBTCValidBuffer K₁ (Q_f.map (pbtcMapTet ι_f)) (pbtcMapTet ι_f t₀_f)
          (pbtcPushLinear ι_f ∘ ψ_f) φ_buf₁ A_t0 :=
by
  
  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hne; exact Pi.single_eq_of_ne hne 1
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · have hne : i ≠ v := fun h => hi (h ▸ hvs)
      exact Pi.single_eq_of_ne hne 1

  have hSimp_pos_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ} {i : Fin n},
      w ∈ zhSimplexCarrier n s → 0 < w i → i ∈ s := by
    intro n s w i hw hpos
    by_contra hni
    have h0 : w i = 0 := hw.2.2 i hni
    linarith

  have hSimp_exists_pos : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∃ v ∈ s, 0 < w v := by
    intro n s w ⟨hw_nn, hw_sum, hw_supp⟩
    by_contra hall
    push_neg at hall
    have hz : ∀ i : Fin n, w i = 0 := by
      intro i
      by_cases hi : i ∈ s
      · exact le_antisymm (hall i hi) (hw_nn i)
      · exact hw_supp i hi
    have hsum0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ => hz i
    linarith

  have hDecomp_vec : ∀ {a : ℕ} (w : Fin a → ℝ),
      w = ∑ i : Fin a, w i • Pi.single i (1 : ℝ) := by
    intro a w
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hne
      simp [Pi.single_eq_of_ne hne.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (i : Fin a),
      pbtcPushLinear f (Pi.single i 1) = Pi.single (f i) 1 := by
    intro a b f i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_apply_of_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (w : Fin a → ℝ) (i : Fin a),
        pbtcPushLinear f w (f i) = w i := by
    intro a b f hinj w i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : f i ≠ f j := fun h => hne (hinj h).symm
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ i) h

  have hTetFinset_map : ∀ {a b : ℕ} (f : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet f t) = (zhTetFinset t).image f := by
    intro a b f t
    ext j
    simp [zhTetFinset, pbtcMapTet]

  have hMapTet_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → Function.Injective (pbtcMapTet f) := by
    intro a b f hinj t₁ t₂ hEq
    rcases t₁ with ⟨x₀, x₁, x₂, x₃⟩
    rcases t₂ with ⟨y₀, y₁, y₂, y₃⟩
    simp only [pbtcMapTet, Prod.mk.injEq] at hEq
    exact Prod.ext (hinj hEq.1)
      (Prod.ext (hinj hEq.2.1) (Prod.ext (hinj hEq.2.2.1) (hinj hEq.2.2.2)))

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his =>
        mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hPush_simplex_eq : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (s : Finset (Fin a)),
        pbtcPushLinear f '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image f) := by
    intro a b f hinj s
    ext w
    constructor
    · rintro ⟨w₀, hw₀, rfl⟩
      refine hLin_maps_simplex (pbtcPushLinear f) s (s.image f) w₀ hw₀ fun i hi => ?_
      rw [hPush_single]
      exact hSingle_mem (Finset.mem_image_of_mem f hi)
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      let w₀ : Fin a → ℝ := fun i => w (f i)
      have hw₀_nn : ∀ i : Fin a, 0 ≤ w₀ i := fun i => hw_nn (f i)
      have hw₀_supp : ∀ i : Fin a, i ∉ s → w₀ i = 0 := by
        intro i his
        apply hw_supp (f i)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i', hi's, hfi⟩
        exact his (hinj hfi ▸ hi's)
      have hw₀_sum : ∑ i : Fin a, w₀ i = 1 := by
        have h1 : ∑ i : Fin a, w (f i) = ∑ j ∈ Finset.univ.image f, w j :=
          (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
        rw [show (∑ i : Fin a, w₀ i) = ∑ i : Fin a, w (f i) from rfl, h1, ← hw_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        apply hw_supp j
        intro hjs
        rcases Finset.mem_image.mp hjs with ⟨i, _, rfl⟩
        exact hj (Finset.mem_image_of_mem f (Finset.mem_univ i))
      refine ⟨w₀, ⟨hw₀_nn, hw₀_sum, hw₀_supp⟩, ?_⟩
      ext j
      by_cases hj : ∃ i : Fin a, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact hPush_apply_of_inj hinj w₀ i
      · push_neg at hj
        have hpush0 : pbtcPushLinear f w₀ j = 0 := by
          unfold pbtcPushLinear
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : j ≠ f i := (hj i).symm
          simp [Pi.single_eq_of_ne hne]
        have hw0 : w j = 0 := by
          apply hw_supp j
          intro hjs
          rcases Finset.mem_image.mp hjs with ⟨i, _, hfi⟩
          exact hj i hfi
        rw [hpush0, hw0]

  have hPush_stdTetEmbed : ∀ {a b : ℕ} (f : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a) (u : R3),
      pbtcPushLinear f (zhStdTetEmbed a t u) = zhStdTetEmbed b (pbtcMapTet f t) u := by
    intro a b f t u
    unfold zhStdTetEmbed zhTetBaryComb pbtcMapTet
    simp only [map_add, map_smul, hPush_single]

  have hCont_lin : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)),
      Continuous L := fun L => L.continuous_of_finiteDimensional

  have hChartPA_comp : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      {X : Set R3} {ψ : R3 → (Fin a → ℝ)},
      IsZHChartPAOn X ψ → IsZHChartPAOn X (L ∘ ψ) := by
    rintro a b L X ψ ⟨hCont, cells, hPart, hAff⟩
    refine ⟨(hCont_lin L).comp_continuousOn hCont, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A_H, hEq⟩ := hAff H hH
    refine ⟨L.toAffineMap.comp A_H, fun x hx => ?_⟩
    simp only [Function.comp_apply, AffineMap.comp_apply, LinearMap.coe_toAffineMap, hEq hx]

  have hLinEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v (1 : ℝ)) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp [Pi.single_eq_same]
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hDecide_true : ∀ {p : Prop} {inst : Decidable p},
      (@decide p inst = true) ↔ p := by
    intro p inst
    cases inst with
    | isTrue hp => simp [decide, hp]
    | isFalse hnp => simp [decide, hnp]

  have hList_get_eq : ∀ {α : Type} (l : List α) {i j : ℕ}
      (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi hj rfl; rfl

  have hKstFindFin_some : ∀ {α : Type} [DecidableEq α] {l : List α} {x : α}
      {j : Fin l.length}, kstFindFin l x = some j → l[j.val]'j.isLt = x := by
    intro α _ l x j h
    unfold kstFindFin at h
    have hbeq := List.find?_some h
    exact beq_iff_eq.mp hbeq

  have hKstFindFin_of_mem : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α),
      x ∈ l → ∃ j : Fin l.length, kstFindFin l x = some j ∧ l[j.val]'j.isLt = x := by
    intro α _ l x hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    let i₀ : Fin l.length := ⟨k, hk⟩
    have hisSome : (kstFindFin l x).isSome = true :=
      List.find?_isSome.mpr ⟨i₀, List.mem_finRange i₀, beq_iff_eq.mpr hget⟩
    cases hfind : kstFindFin l x with
    | none =>
      rw [hfind] at hisSome
      simp at hisSome
    | some j =>
      exact ⟨j, rfl, hKstFindFin_some hfind⟩

  have hFilter_flatMap_eq_map : ∀ {α β : Type} (l : List α) (f : α → List β) (g : α → β)
      (P : β → Bool),
      (∀ x ∈ l, (f x).filter P = [g x].filter P) →
      (l.flatMap f).filter P = (l.map g).filter P := by
    intro α β l f g P hfg
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.filter_append, hfg hd List.mem_cons_self,
          ih (fun x hx => hfg x (List.mem_cons_of_mem hd hx)),
          List.map_cons]
      dsimp only [List.filter]
      cases P (g hd) <;> rfl

  have hOrientFix_finset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (b : Bool),
      zhTetFinset (kstOrientFix q b) = zhTetFinset q := by
    intro N q b
    cases b
    · ext y
      simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
             by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · rfl

  have hPrism3_mem_verts : ∀ {N : ℕ} (B T : Fin N × Fin N × Fin N) (b : Bool)
      (τ : Fin N × Fin N × Fin N × Fin N),
      τ ∈ kstPrism3 B T b →
      ∀ w ∈ zhTetFinset τ, w ∈ ({B.1, B.2.1, B.2.2, T.1, T.2.1, T.2.2} : Finset (Fin N)) := by
    intro N B T b τ hτ w hw
    simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl <;> {
      rw [hOrientFix_finset] at hw
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl <;> simp
    }

  have hLiftTetOpt_mem : ∀ {a b : ℕ} (g : Fin a → Option (Fin b))
      (t' : Fin a × Fin a × Fin a × Fin a)
      (τ : Fin b × Fin b × Fin b × Fin b),
      τ ∈ pfgsLiftTetOpt g t' →
      ∀ y ∈ zhTetFinset τ, ∃ z ∈ zhTetFinset t', g z = some y := by
    intro a b g t' τ hτ y hy
    unfold pfgsLiftTetOpt at hτ
    cases h0 : g t'.1 <;> cases h1 : g t'.2.1 <;> cases h2 : g t'.2.2.1 <;>
      cases h3 : g t'.2.2.2 <;> simp [h0, h1, h2, h3] at hτ
    subst hτ
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨t'.1, by simp [zhTetFinset], h0⟩
    · exact ⟨t'.2.1, by simp [zhTetFinset], h1⟩
    · exact ⟨t'.2.2.1, by simp [zhTetFinset], h2⟩
    · exact ⟨t'.2.2.2, by simp [zhTetFinset], h3⟩

  have hCollar_val_lt : ∀ {N_tot E M_bound : ℕ}
      (K_c N_r N_p : ZHCombMan3) (u_c : Fin K_c.n → ℝ) (c_b : ℝ)
      (π_r : (Fin N_r.n → ℝ) →ₗ[ℝ] (Fin K_c.n → ℝ))
      (π_p : (Fin N_p.n → ℝ) →ₗ[ℝ] (Fin N_r.n → ℝ))
      (cutList : List (Fin K_c.n × Fin K_c.n))
      (hLen : cutList.length = E)
      (secTris : List ((Fin E × Fin E × Fin E) × Bool))
      (inGuard : Fin E → Fin N_tot)
      (inNpos : Fin N_p.n → Fin N_tot)
      (isInner : Bool),
      (∀ e : Fin E, (inGuard e).val < M_bound) →
      (∀ u : Fin N_p.n, (inNpos u).val < M_bound) →
      ∀ τ ∈ @pfgsCollarTets N_tot E K_c N_r N_p u_c c_b π_r π_p cutList hLen
        secTris inGuard inNpos isInner,
      ∀ y ∈ zhTetFinset τ, y.val < M_bound := by
    intro N_tot E M_bound K_c N_r N_p u_c c_b π_r π_p cutList hLen secTris
      inGuard inNpos isInner hG hN τ hτ y hy
    unfold pfgsCollarTets at hτ
    rw [List.mem_flatMap] at hτ
    rcases hτ with ⟨⟨⟨e₀, e₁, e₂⟩, posPar⟩, _, hmatch⟩
    dsimp only at hmatch
    split at hmatch
    · simp only [List.mem_append] at hmatch
      rcases hmatch with (h31 | h22) | h13
      · split at h31
        · simp only [List.mem_singleton] at h31
          subst h31
          rw [hOrientFix_finset] at hy
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hG e₀
          · exact hG e₁
          · exact hG e₂
          · exact hN _
        · simp at h31
      · rw [List.mem_filterMap] at h22
        rcases h22 with ⟨k, _, hk_eq⟩
        split at hk_eq
        · injection hk_eq with hEq
          subst hEq
          rw [hOrientFix_finset] at hy
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hG e₀
          · exact hG e₁
          · exact hN _
          · exact hN _
        · simp at hk_eq
      · rw [List.mem_map] at h13
        rcases h13 with ⟨f, _, rfl⟩
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hG e₀
        · exact hN f.1
        · exact hN f.2.2
        · exact hN f.2.1
    · simp at hmatch

  have hCutIdx_lt : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ)
      (ab : Fin M.n × Fin M.n) (w : Fin (kstNumVerts M u₀ c)),
      kstCutIdx M u₀ c ab = some w → w.val < (kstCutEdges M u₀ c).length := by
    intro M u₀ c ab w hw
    unfold kstCutIdx at hw
    cases hfind : kstFindFin (kstCutEdges M u₀ c) ab with
    | none => rw [hfind] at hw; simp at hw
    | some i =>
      rw [hfind] at hw
      injection hw with hEq
      rw [← hEq]
      exact i.isLt

  have hKstEmit_verts : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ)
      (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (t' : Fin (kstNumVerts M u₀ c) × Fin (kstNumVerts M u₀ c) ×
            Fin (kstNumVerts M u₀ c) × Fin (kstNumVerts M u₀ c)),
      t' ∈ kstEmitTets M u₀ c t →
      ∀ z ∈ zhTetFinset t',
        z.val < (kstCutEdges M u₀ c).length ∨
        ∃ x ∈ zhTetFinset t, kstOrigIdx M u₀ c x = some z := by
    intro M u₀ c t t' ht' z hz
    have hBp_sub : ∀ x ∈ (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _)),
        x ∈ zhTetFinset t := by
      intro x hx
      simp only [List.mem_filter, hDecide_true] at hx
      exact hx.2.1
    unfold kstEmitTets at ht'
    dsimp only at ht'
    revert hBp_sub ht'
    generalize (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u₀ v < c) (Classical.propDecidable _)) = A
    generalize (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _)) = Bp
    intro ht' hBp_sub
    rcases A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩
    · rcases Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, tlB⟩⟩⟩⟩⟩
      · simp at ht'
      · simp at ht'
      · simp at ht'
      · simp at ht'
      · dsimp only at ht'
        cases h0 : kstOrigIdx M u₀ c t.1 with
        | none => simp [h0] at ht'
        | some z₀ =>
        cases h1 : kstOrigIdx M u₀ c t.2.1 with
        | none => simp [h0, h1] at ht'
        | some z₁ =>
        cases h2 : kstOrigIdx M u₀ c t.2.2.1 with
        | none => simp [h0, h1, h2] at ht'
        | some z₂ =>
        cases h3 : kstOrigIdx M u₀ c t.2.2.2 with
        | none => simp [h0, h1, h2, h3] at ht'
        | some z₃ =>
        simp only [h0, h1, h2, h3, List.mem_singleton] at ht'
        subst ht'
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨t.1, by simp [zhTetFinset], h0⟩
        · exact Or.inr ⟨t.2.1, by simp [zhTetFinset], h1⟩
        · exact Or.inr ⟨t.2.2.1, by simp [zhTetFinset], h2⟩
        · exact Or.inr ⟨t.2.2.2, by simp [zhTetFinset], h3⟩
      · simp at ht'
    · rcases Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · simp at ht'
      · simp at ht'
      · simp at ht'
      · dsimp only at ht'
        cases h0 : kstCutIdx M u₀ c (a₀, b₀) with
        | none => simp [h0] at ht'
        | some B₀ =>
        cases h1 : kstCutIdx M u₀ c (a₀, b₁) with
        | none => simp [h0, h1] at ht'
        | some B₁ =>
        cases h2 : kstCutIdx M u₀ c (a₀, b₂) with
        | none => simp [h0, h1, h2] at ht'
        | some B₂ =>
        cases h3 : kstOrigIdx M u₀ c b₀ with
        | none => simp [h0, h1, h2, h3] at ht'
        | some T₀ =>
        cases h4 : kstOrigIdx M u₀ c b₁ with
        | none => simp [h0, h1, h2, h3, h4] at ht'
        | some T₁ =>
        cases h5 : kstOrigIdx M u₀ c b₂ with
        | none => simp [h0, h1, h2, h3, h4, h5] at ht'
        | some T₂ =>
        simp only [h0, h1, h2, h3, h4, h5] at ht'
        have hmem := hPrism3_mem_verts (B₀, B₁, B₂) (T₀, T₁, T₂) _ t' ht' z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h0)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h1)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h2)
        · exact Or.inr ⟨b₀, hBp_sub b₀ (by simp), h3⟩
        · exact Or.inr ⟨b₁, hBp_sub b₁ (by simp), h4⟩
        · exact Or.inr ⟨b₂, hBp_sub b₂ (by simp), h5⟩
      · simp at ht'
    · rcases Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · simp at ht'
      · simp at ht'
      · dsimp only at ht'
        cases h0 : kstCutIdx M u₀ c (a₀, b₀) with
        | none => simp [h0] at ht'
        | some B₀ =>
        cases h1 : kstCutIdx M u₀ c (a₁, b₀) with
        | none => simp [h0, h1] at ht'
        | some B₁ =>
        cases h2 : kstOrigIdx M u₀ c b₀ with
        | none => simp [h0, h1, h2] at ht'
        | some B₂ =>
        cases h3 : kstCutIdx M u₀ c (a₀, b₁) with
        | none => simp [h0, h1, h2, h3] at ht'
        | some T₀ =>
        cases h4 : kstCutIdx M u₀ c (a₁, b₁) with
        | none => simp [h0, h1, h2, h3, h4] at ht'
        | some T₁ =>
        cases h5 : kstOrigIdx M u₀ c b₁ with
        | none => simp [h0, h1, h2, h3, h4, h5] at ht'
        | some T₂ =>
        simp only [h0, h1, h2, h3, h4, h5] at ht'
        have hmem := hPrism3_mem_verts (B₀, B₁, B₂) (T₀, T₁, T₂) _ t' ht' z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h0)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h1)
        · exact Or.inr ⟨b₀, hBp_sub b₀ (by simp), h2⟩
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h3)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h4)
        · exact Or.inr ⟨b₁, hBp_sub b₁ (by simp), h5⟩
      · simp at ht'
    · rcases Bp with _ | ⟨b, _ | ⟨b₁, tlB⟩⟩
      · simp at ht'
      · dsimp only at ht'
        cases h0 : kstCutIdx M u₀ c (a₀, b) with
        | none => simp [h0] at ht'
        | some e₀ =>
        cases h1 : kstCutIdx M u₀ c (a₁, b) with
        | none => simp [h0, h1] at ht'
        | some e₁ =>
        cases h2 : kstCutIdx M u₀ c (a₂, b) with
        | none => simp [h0, h1, h2] at ht'
        | some e₂ =>
        cases h3 : kstOrigIdx M u₀ c b with
        | none => simp [h0, h1, h2, h3] at ht'
        | some zb =>
        simp only [h0, h1, h2, h3, List.mem_singleton] at ht'
        subst ht'
        rw [hOrientFix_finset] at hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h0)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h1)
        · exact Or.inl (hCutIdx_lt M u₀ c _ _ h2)
        · exact Or.inr ⟨b, hBp_sub b (by simp), h3⟩
      · simp at ht'
    · simp at ht'

  have hKstEmit_uncut : ∀ (M : ZHCombMan3) (u₀ : Fin M.n → ℝ) (c : ℝ)
      (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (z₀ z₁ z₂ z₃ : Fin (kstNumVerts M u₀ c)),
      (zhTetFinset t).card = 4 →
      (∀ v ∈ zhTetFinset t, c < u₀ v) →
      kstOrigIdx M u₀ c t.1 = some z₀ →
      kstOrigIdx M u₀ c t.2.1 = some z₁ →
      kstOrigIdx M u₀ c t.2.2.1 = some z₂ →
      kstOrigIdx M u₀ c t.2.2.2 = some z₃ →
      kstEmitTets M u₀ c t = [(z₀, z₁, z₂, z₃)] := by
    intro M u₀ c t z₀ z₁ z₂ z₃ hcard hgt hz₀ hz₁ hz₂ hz₃
    have hA_nil : (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ u₀ v < c) (Classical.propDecidable _)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v _ hv
      rw [hDecide_true] at hv
      linarith [hgt v hv.1, hv.2]
    have hBp_nodup : ((List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _))).Nodup :=
      (List.nodup_finRange M.n).filter _
    have hBp_finset : ((List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _))).toFinset =
        zhTetFinset t := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, hDecide_true]
      exact ⟨fun h => h.1, fun hv => ⟨hv, hgt v hv⟩⟩
    have hBp_len : ((List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _))).length = 4 := by
      rw [← List.toFinset_card_of_nodup hBp_nodup, hBp_finset, hcard]
    unfold kstEmitTets
    dsimp only
    rw [hA_nil]
    rcases hBp_eq : (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _)) with
      _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, tl⟩⟩⟩⟩⟩
    · rw [hBp_eq] at hBp_len; simp at hBp_len
    · rw [hBp_eq] at hBp_len; simp at hBp_len
    · rw [hBp_eq] at hBp_len; simp at hBp_len
    · rw [hBp_eq] at hBp_len; simp at hBp_len
    · simp only [hz₀, hz₁, hz₂, hz₃]
    · rw [hBp_eq] at hBp_len; simp at hBp_len

  
  intro K_f N_raw N_pos Q_f t₀_f ψ_f φ_f A_t0 u_f
    c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
    hValid hBuf_f hBufStar_gt hSubdiv_pos
  intro K₁ π₁_f

  rcases hValid with
    ⟨hFC1_f, _hFC1_raw, hc_in_gb, hc_in_out, hc_out_bg, huv_in, huv_out,
     _, _, _, _, _, _, _, _, _, ⟨_, hN, hπ_raw_cast⟩, _⟩
  have hCard4_f : ∀ t ∈ K_f.tets, (zhTetFinset t).card = 4 := hFC1_f.2.2.1
  have hAnchor_pos : ∀ r : Fin N_raw.n, ∃! u : Fin N_pos.n,
      π_pos (Pi.single u 1) = Pi.single r 1 := hSubdiv_pos.1

  let N_tot : ℕ := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let V_in : ℕ := (kstOrigVerts K_f (-u_f) (-c_in_g)).length
  let E_in : ℕ := (kstCutEdges K_f u_f c_in_b).length
  let E_out : ℕ := (kstCutEdges K_f u_f c_out_b).length
  let V_out : ℕ := (kstOrigVerts K_f u_f c_out_g).length

  have hπ₁_origIn : ∀ j : Fin V_in,
      π₁_f (Pi.single (pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j) 1) =
        Pi.single ((kstOrigVerts K_f (-u_f) (-c_in_g))[j.val]'j.isLt) 1 := by
    intro j
    let z_j : Fin N_tot := pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_j 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have h1 : z_j.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := j.isLt
    simp only [h1, ↓reduceDIte]
    rfl

  have hπ₁_ιN : ∀ u : Fin N_pos.n,
      π₁_f (Pi.single (pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n u) 1) =
        π_raw (π_pos (Pi.single u 1)) := by
    intro u
    let z_u : Fin N_tot := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n u
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_u 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have hval : z_u.val = V_in + E_in + u.val := rfl
    have hu_lt : u.val < N_pos.n := u.isLt
    have h1 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      change ¬ z_u.val < V_in; omega
    have h2 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length := by
      change ¬ z_u.val < V_in + E_in; omega
    have h3 : z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
      change z_u.val < V_in + E_in + N_pos.n; omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hidx : (⟨z_u.val - ((kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length), by omega⟩ : Fin N_pos.n) = u :=
      Fin.ext (by change z_u.val - (V_in + E_in) = u.val; omega)
    rw [hidx]

  have hπ₁_origOut : ∀ j : Fin V_out,
      π₁_f (Pi.single (pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j) 1) =
        Pi.single ((kstOrigVerts K_f u_f c_out_g)[j.val]'j.isLt) 1 := by
    intro j
    let z_j : Fin N_tot := pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_j 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have hval : z_j.val = V_in + E_in + N_pos.n + E_out + j.val := rfl
    have hj_lt : j.val < V_out := j.isLt
    have h1 : ¬ z_j.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      change ¬ z_j.val < V_in; omega
    have h2 : ¬ z_j.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length := by
      change ¬ z_j.val < V_in + E_in; omega
    have h3 : ¬ z_j.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
      change ¬ z_j.val < V_in + E_in + N_pos.n; omega
    have h4 : ¬ z_j.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n +
        (kstCutEdges K_f u_f c_out_b).length := by
      change ¬ z_j.val < V_in + E_in + N_pos.n + E_out; omega
    simp only [h1, h2, h3, h4, ↓reduceDIte]
    congr 1
    exact hList_get_eq (kstOrigVerts K_f u_f c_out_g) _ j.isLt
      (by change z_j.val - (V_in + E_in + N_pos.n + E_out) = j.val; omega)

  have hLiftExists : ∀ v : Fin K_f.n, ∃ z : Fin N_tot,
      π₁_f (Pi.single z 1) = Pi.single v 1 ∧
      (c_out_g < u_f v →
        ∃ j : Fin V_out,
          kstFindFin (kstOrigVerts K_f u_f c_out_g) v = some j ∧
          z = pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j) := by
    intro v
    by_cases h_in : u_f v < c_in_g
    · have hv_mem : v ∈ kstOrigVerts K_f (-u_f) (-c_in_g) := by
        simp only [kstOrigVerts, List.mem_filter, List.mem_finRange, true_and,
          hDecide_true, Pi.neg_apply]
        linarith
      obtain ⟨k₀, hk₀, hget₀⟩ := List.mem_iff_getElem.mp hv_mem
      let j₀ : Fin V_in := ⟨k₀, hk₀⟩
      refine ⟨pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j₀, ?_, ?_⟩
      · rw [hπ₁_origIn j₀, hget₀]
      · intro hout; linarith
    · by_cases h_out : c_out_g < u_f v
      · have hv_mem : v ∈ kstOrigVerts K_f u_f c_out_g := by
          simp only [kstOrigVerts, List.mem_filter, List.mem_finRange, true_and,
            hDecide_true]
          exact h_out
        obtain ⟨j, hj_find, hj_get⟩ := hKstFindFin_of_mem (kstOrigVerts K_f u_f c_out_g) v hv_mem
        refine ⟨pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j, ?_, ?_⟩
        · rw [hπ₁_origOut j, hj_get]
        · intro _; exact ⟨j, hj_find, rfl⟩
      · have hc_inb : c_in_b < u_f v := (huv_in v).resolve_left h_in
        have hc_outb : u_f v < c_out_b := (huv_out v).resolve_right h_out
        let M_inb := kstCutMan K_f u_f c_in_b
        let π_inb := kstIotaCarr K_f u_f c_in_b
        let u_inb : Fin M_inb.n → ℝ := fun z => pecsLinEval u_f (π_inb (Pi.single z 1))
        have hv_inb : v ∈ kstOrigVerts K_f u_f c_in_b := by
          simp only [kstOrigVerts, List.mem_filter, List.mem_finRange, true_and,
            hDecide_true]
          exact hc_inb
        obtain ⟨k₁, hk₁, hget₁⟩ := List.mem_iff_getElem.mp hv_inb
        let z_inb_raw : Fin (kstNumVerts K_f u_f c_in_b) :=
          ⟨(kstCutEdges K_f u_f c_in_b).length + k₁, Nat.add_lt_add_left hk₁ _⟩
        let z_inb : Fin M_inb.n := z_inb_raw
        have hπ_inb_raw : (Fintype.linearCombination ℝ (kstVertCarrier K_f u_f c_in_b))
            (Pi.single z_inb_raw 1) = Pi.single v 1 := by
          rw [Fintype.linearCombination_apply_single, one_smul]
          unfold kstVertCarrier
          have hncut : ¬ z_inb_raw.val < (kstCutEdges K_f u_f c_in_b).length := by
            dsimp [z_inb_raw]; omega
          simp only [hncut, ↓reduceDIte]
          congr 1
          rw [← hget₁]
          exact hList_get_eq (kstOrigVerts K_f u_f c_in_b) _ hk₁ (by dsimp [z_inb_raw]; omega)
        have hπ_inb_z : π_inb (Pi.single z_inb 1) = Pi.single v 1 := hπ_inb_raw
        have hu_inb_z : u_inb z_inb = u_f v := by
          dsimp [u_inb]
          rw [hπ_inb_z, hLinEval_single]
        have hz_outb_mem : z_inb ∈ kstOrigVerts M_inb (-u_inb) (-c_out_b) := by
          simp only [kstOrigVerts, List.mem_filter, List.mem_finRange, true_and,
            hDecide_true, Pi.neg_apply]
          linarith
        obtain ⟨k₂, hk₂, hget₂⟩ := List.mem_iff_getElem.mp hz_outb_mem
        let M_outb := kstCutMan M_inb (-u_inb) (-c_out_b)
        let π_outb := kstIotaCarr M_inb (-u_inb) (-c_out_b)
        let z_outb_raw : Fin (kstNumVerts M_inb (-u_inb) (-c_out_b)) :=
          ⟨(kstCutEdges M_inb (-u_inb) (-c_out_b)).length + k₂, Nat.add_lt_add_left hk₂ _⟩
        let z_outb : Fin M_outb.n := z_outb_raw
        have hπ_outb_raw : (Fintype.linearCombination ℝ (kstVertCarrier M_inb (-u_inb) (-c_out_b)))
            (Pi.single z_outb_raw 1) = Pi.single z_inb 1 := by
          rw [Fintype.linearCombination_apply_single, one_smul]
          unfold kstVertCarrier
          have hncut : ¬ z_outb_raw.val < (kstCutEdges M_inb (-u_inb) (-c_out_b)).length := by
            dsimp [z_outb_raw]; omega
          simp only [hncut, ↓reduceDIte]
          congr 1
          rw [← hget₂]
          exact hList_get_eq (kstOrigVerts M_inb (-u_inb) (-c_out_b)) _ hk₂
            (by dsimp [z_outb_raw]; omega)
        have hπ_outb_z : π_outb (Pi.single z_outb 1) = Pi.single z_inb 1 := hπ_outb_raw
        let r_v : Fin N_raw.n := Fin.cast (congrArg ZHCombMan3.n hN).symm z_outb
        have hcast_rv : Fin.cast (congrArg ZHCombMan3.n hN) r_v = z_outb :=
          Fin.ext (by simp [r_v])
        have hπ_raw_rv : π_raw (Pi.single r_v 1) = Pi.single v 1 := by
          rw [hπ_raw_cast r_v, hcast_rv, hπ_outb_z, hπ_inb_z]
        obtain ⟨u_v, hu_v, _⟩ := hAnchor_pos r_v
        refine ⟨pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n u_v, ?_, ?_⟩
        · rw [hπ₁_ιN u_v, hu_v, hπ_raw_rv]
        · intro hout; exact absurd hout h_out

  let ι_f_tot : Fin K_f.n → Fin N_tot := fun v => Classical.choose (hLiftExists v)
  let ι_f : Fin K_f.n → Fin K₁.n := ι_f_tot
  have hπ₁_single_tot : ∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f_tot v) 1) = Pi.single v 1 :=
    fun v => (Classical.choose_spec (hLiftExists v)).1
  have hπ₁_single : ∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f v) 1) = Pi.single v 1 :=
    hπ₁_single_tot
  have hι_f_out : ∀ v : Fin K_f.n, c_out_g < u_f v →
      ∃ j : Fin V_out,
        kstFindFin (kstOrigVerts K_f u_f c_out_g) v = some j ∧
        ι_f_tot v = pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n j :=
    fun v => (Classical.choose_spec (hLiftExists v)).2

  have hInj_ιf_tot : Function.Injective ι_f_tot := by
    intro v₁ v₂ hEq
    have h1 : (Pi.single v₁ (1 : ℝ) : Fin K_f.n → ℝ) = Pi.single v₂ 1 := by
      rw [← hπ₁_single_tot v₁, ← hπ₁_single_tot v₂, hEq]
    have h2 : (Pi.single v₁ (1 : ℝ) : Fin K_f.n → ℝ) v₁ =
        (Pi.single v₂ (1 : ℝ) : Fin K_f.n → ℝ) v₁ := congrFun h1 v₁
    by_contra hne
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2

  have hInj_ιf : Function.Injective ι_f := hInj_ιf_tot

  have hπ₁_push_ιf_tot : ∀ w₀ : Fin K_f.n → ℝ, π₁_f (pbtcPushLinear ι_f_tot w₀) = w₀ := by
    intro w₀
    change π₁_f (∑ i : Fin K_f.n, w₀ i • Pi.single (ι_f_tot i) (1 : ℝ)) = w₀
    rw [map_sum]
    conv_rhs => rw [hDecomp_vec w₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hπ₁_single_tot i]

  have hπ₁_push_ιf : ∀ w₀ : Fin K_f.n → ℝ, π₁_f (pbtcPushLinear ι_f w₀) = w₀ :=
    hπ₁_push_ιf_tot

  have hPush_ιf_inj : Function.Injective (pbtcPushLinear ι_f) :=
    Function.LeftInverse.injective hπ₁_push_ιf

  
  let B5_start : ℕ := V_in + E_in + N_pos.n + E_out
  let ι_N := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let L_Rin : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    (kstCutMan K_f (-u_f) (-c_in_g)).tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))
  let L_ColIn : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot (kstCutEdges K_f u_f c_in_b).length
      K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      (pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) ι_N true
  let L_Npos : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    N_pos.tets.map (pbtcMapTet ι_N)
  let L_ColOut : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot (kstCutEdges K_f u_f c_out_b).length
      K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      (pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n) ι_N false
  let L_Rout : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    (kstCutMan K_f u_f c_out_g).tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))

  let emitLift : (Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n) →
      List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    fun t => (kstEmitTets K_f u_f c_out_g t).flatMap
      (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))
  have hLRout_eq : L_Rout = K_f.tets.flatMap emitLift := by
    change (K_f.tets.flatMap (kstEmitTets K_f u_f c_out_g)).flatMap _ = _
    exact List.flatMap_assoc

  have hιf_val_ge : ∀ v : Fin K_f.n, c_out_g < u_f v → B5_start ≤ (ι_f_tot v).val := by
    intro v hgt
    obtain ⟨j, _, hj_eq⟩ := hι_f_out v hgt
    rw [hj_eq]
    change V_in + E_in + N_pos.n + E_out ≤ V_in + E_in + N_pos.n + E_out + j.val
    omega

  have hRin_lt : ∀ τ ∈ L_Rin, ∀ y ∈ zhTetFinset τ, y.val < B5_start := by
    intro τ hτ y hy
    change τ ∈ (K_f.tets.flatMap (kstEmitTets K_f (-u_f) (-c_in_g))).flatMap
      (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)) at hτ
    rw [List.mem_flatMap] at hτ
    rcases hτ with ⟨t', _, hopt⟩
    obtain ⟨z, _, hz⟩ := hLiftTetOpt_mem _ t' τ hopt y hy
    unfold pfgsMapRinVert at hz
    dsimp only at hz
    split_ifs at hz with hcut
    · rcases Option.mem_map.mp hz with ⟨e, _, heq⟩
      have he := e.isLt
      rw [← heq]
      change V_in + e.val < V_in + E_in + N_pos.n + E_out
      change e.val < E_in at he
      omega
    · injection hz with heq
      rw [← heq]
      have hlt : z.val - (kstCutEdges K_f (-u_f) (-c_in_g)).length < V_in := by
        have hz_lt := z.isLt
        dsimp [kstNumVerts, V_in] at hz_lt ⊢
        omega
      change z.val - (kstCutEdges K_f (-u_f) (-c_in_g)).length <
        V_in + E_in + N_pos.n + E_out
      omega

  have hColIn_lt : ∀ τ ∈ L_ColIn, ∀ y ∈ zhTetFinset τ, y.val < B5_start := by
    refine hCollar_val_lt K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b) _ ι_N true ?_ ?_
    · intro e
      have he : e.val < E_in := e.isLt
      change V_in + e.val < V_in + E_in + N_pos.n + E_out
      omega
    · intro u
      have hu : u.val < N_pos.n := u.isLt
      change V_in + E_in + u.val < V_in + E_in + N_pos.n + E_out
      omega

  have hNpos_lt : ∀ τ ∈ L_Npos, ∀ y ∈ zhTetFinset τ, y.val < B5_start := by
    intro τ hτ y hy
    dsimp only [L_Npos] at hτ
    rw [List.mem_map] at hτ
    rcases hτ with ⟨t_N, _, rfl⟩
    rw [hTetFinset_map] at hy
    rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
    have hu : u.val < N_pos.n := u.isLt
    change V_in + E_in + u.val < V_in + E_in + N_pos.n + E_out
    omega

  have hColOut_lt : ∀ τ ∈ L_ColOut, ∀ y ∈ zhTetFinset τ, y.val < B5_start := by
    refine hCollar_val_lt K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b) _ ι_N false ?_ ?_
    · intro e
      have he : e.val < E_out := e.isLt
      change V_in + E_in + N_pos.n + e.val < V_in + E_in + N_pos.n + E_out
      omega
    · intro u
      have hu : u.val < N_pos.n := u.isLt
      change V_in + E_in + u.val < V_in + E_in + N_pos.n + E_out
      omega

  have hEmitLift_inv : ∀ (v_q : Fin K_f.n), c_out_g < u_f v_q →
      ∀ t ∈ K_f.tets, ∀ τ ∈ emitLift t,
        ι_f_tot v_q ∈ zhTetFinset τ → v_q ∈ zhTetFinset t := by
    intro v_q hgt t _ τ hτ hv_τ
    obtain ⟨j_q, hj_q_find, hj_q_eq⟩ := hι_f_out v_q hgt
    have hj_q_get : (kstOrigVerts K_f u_f c_out_g)[j_q.val]'j_q.isLt = v_q :=
      hKstFindFin_some hj_q_find
    have hb5 : B5_start ≤ (ι_f_tot v_q).val := hιf_val_ge v_q hgt
    dsimp only [emitLift] at hτ
    rw [List.mem_flatMap] at hτ
    rcases hτ with ⟨t', ht'_emit, hopt⟩
    obtain ⟨z, hz_t', hz_map⟩ := hLiftTetOpt_mem _ t' τ hopt (ι_f_tot v_q) hv_τ
    unfold pfgsMapRoutVert at hz_map
    dsimp only at hz_map
    split_ifs at hz_map with hz_cut
    · exfalso
      rcases Option.mem_map.mp hz_map with ⟨e, _, heq⟩
      have he : e.val < E_out := e.isLt
      have hval : (pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n e).val =
          (ι_f_tot v_q).val := congrArg Fin.val heq
      change V_in + E_in + N_pos.n + e.val = (ι_f_tot v_q).val at hval
      change V_in + E_in + N_pos.n + E_out ≤ (ι_f_tot v_q).val at hb5
      omega
    · injection hz_map with hz_eq
      have hz_val : (pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
          ⟨z.val - (kstCutEdges K_f u_f c_out_g).length, _⟩).val = (ι_f_tot v_q).val :=
        congrArg Fin.val hz_eq
      rw [hj_q_eq] at hz_val
      change B5_start + (z.val - (kstCutEdges K_f u_f c_out_g).length) =
        B5_start + j_q.val at hz_val
      have hdiff_eq : z.val - (kstCutEdges K_f u_f c_out_g).length = j_q.val := by omega
      rcases hKstEmit_verts K_f u_f c_out_g t t' ht'_emit z hz_t' with hlt_cut | ⟨x, hx_t, hx_orig⟩
      · exact absurd hlt_cut hz_cut
      · unfold kstOrigIdx at hx_orig
        cases hfx : kstFindFin (kstOrigVerts K_f u_f c_out_g) x with
        | none => rw [hfx] at hx_orig; simp at hx_orig
        | some j_x =>
          rw [hfx] at hx_orig
          injection hx_orig with hzx_eq
          have hzx_val : (kstCutEdges K_f u_f c_out_g).length + j_x.val = z.val :=
            congrArg Fin.val hzx_eq
          have hjx_eq : j_x.val = j_q.val := by omega
          have hx_get : (kstOrigVerts K_f u_f c_out_g)[j_x.val]'j_x.isLt = x :=
            hKstFindFin_some hfx
          have hxv : x = v_q := by
            rw [← hx_get, ← hj_q_get]
            exact hList_get_eq (kstOrigVerts K_f u_f c_out_g) j_x.isLt j_q.isLt hjx_eq
          exact hxv ▸ hx_t

  have hOrigVert_rout : ∀ x : Fin K_f.n, c_out_g < u_f x →
      ∃ z : Fin (kstNumVerts K_f u_f c_out_g),
        kstOrigIdx K_f u_f c_out_g x = some z ∧
        pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (ι_f_tot x) := by
    intro x hgt
    obtain ⟨j_x, hj_find, hj_eq⟩ := hι_f_out x hgt
    let z_x : Fin (kstNumVerts K_f u_f c_out_g) :=
      ⟨(kstCutEdges K_f u_f c_out_g).length + j_x.val, Nat.add_lt_add_left j_x.isLt _⟩
    refine ⟨z_x, ?_, ?_⟩
    · unfold kstOrigIdx
      rw [hj_find]
    · unfold pfgsMapRoutVert
      have hncut : ¬ z_x.val < (kstCutEdges K_f u_f c_out_g).length := by
        dsimp [z_x]; omega
      simp only [hncut, ↓reduceDIte]
      rw [hj_eq]
      congr 1
      apply congrArg (pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n)
      exact Fin.ext (by dsimp [z_x]; omega)

  have hEmitLift_uncut : ∀ t ∈ K_f.tets,
      (∀ v ∈ zhTetFinset t, c_out_g < u_f v) →
      emitLift t = [pbtcMapTet ι_f_tot t] := by
    intro t ht hgt
    obtain ⟨z₀, hz₀_orig, hz₀_map⟩ := hOrigVert_rout t.1 (hgt t.1 (by simp [zhTetFinset]))
    obtain ⟨z₁, hz₁_orig, hz₁_map⟩ := hOrigVert_rout t.2.1 (hgt t.2.1 (by simp [zhTetFinset]))
    obtain ⟨z₂, hz₂_orig, hz₂_map⟩ := hOrigVert_rout t.2.2.1 (hgt t.2.2.1 (by simp [zhTetFinset]))
    obtain ⟨z₃, hz₃_orig, hz₃_map⟩ := hOrigVert_rout t.2.2.2 (hgt t.2.2.2 (by simp [zhTetFinset]))
    dsimp only [emitLift]
    rw [hKstEmit_uncut K_f u_f c_out_g t z₀ z₁ z₂ z₃ (hCard4_f t ht) hgt
      hz₀_orig hz₁_orig hz₂_orig hz₃_orig]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pfgsLiftTetOpt,
      hz₀_map, hz₁_map, hz₂_map, hz₃_map, pbtcMapTet]

  have hBuf_f_tets : ∀ t ∈ Q_f, t ∈ K_f.tets := hBuf_f.1

  have hStarFilterEq_tot : ∀ t_q ∈ Q_f, ∀ v_q ∈ zhTetFinset t_q,
      ∀ (P : (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) → Bool),
        (∀ τ, P τ = true → ι_f_tot v_q ∈ zhTetFinset τ) →
        (L_Rin ++ L_ColIn ++ L_Npos ++ L_ColOut ++ L_Rout).filter P =
          (K_f.tets.map (pbtcMapTet ι_f_tot)).filter P := by
    intro t_q ht_q v_q hv_q P hP
    have ht_q_K : t_q ∈ K_f.tets := hBuf_f_tets t_q ht_q
    have hv_q_gt : c_out_g < u_f v_q :=
      hBufStar_gt t_q ht_q_K ⟨t_q, ht_q, v_q, hv_q, hv_q⟩ v_q hv_q
    have hv_q_b5 : B5_start ≤ (ι_f_tot v_q).val := hιf_val_ge v_q hv_q_gt
    have hKill : ∀ L : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot),
        (∀ τ ∈ L, ∀ y ∈ zhTetFinset τ, y.val < B5_start) → L.filter P = [] := by
      intro L hL
      rw [List.filter_eq_nil_iff]
      intro τ hτ hPτ
      have hlt := hL τ hτ (ι_f_tot v_q) (hP τ hPτ)
      omega
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
        hKill L_Rin hRin_lt, hKill L_ColIn hColIn_lt,
        hKill L_Npos hNpos_lt, hKill L_ColOut hColOut_lt]
    simp only [List.nil_append]
    rw [hLRout_eq]
    refine hFilter_flatMap_eq_map K_f.tets emitLift (pbtcMapTet ι_f_tot) P fun t ht => ?_
    by_cases hvt : v_q ∈ zhTetFinset t
    · rw [hEmitLift_uncut t ht (hBufStar_gt t ht ⟨t_q, ht_q, v_q, hv_q, hvt⟩)]
    · have h1 : (emitLift t).filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ hPτ
        exact hvt (hEmitLift_inv v_q hv_q_gt t ht τ hτ (hP τ hPτ))
      have h2 : ([pbtcMapTet ι_f_tot t]).filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ hPτ
        simp only [List.mem_singleton] at hτ
        subst hτ
        have hmem := hP _ hPτ
        rw [hTetFinset_map] at hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
        exact hvt (hInj_ιf_tot hu_eq ▸ hu)
      rw [h1, h2]

  have hStarFilterEq : ∀ t_q ∈ Q_f, ∀ v_q ∈ zhTetFinset t_q,
      ∀ (P : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool),
        (∀ τ, P τ = true → ι_f v_q ∈ zhTetFinset τ) →
        K₁.tets.filter P = (K_f.tets.map (pbtcMapTet ι_f)).filter P :=
    hStarFilterEq_tot

  have hStarMemIff : ∀ t_q ∈ Q_f, ∀ v_q ∈ zhTetFinset t_q,
      ∀ τ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        (τ ∈ K₁.tets ∧ ι_f v_q ∈ zhTetFinset τ) ↔
          ∃ t ∈ K_f.tets, v_q ∈ zhTetFinset t ∧ pbtcMapTet ι_f t = τ := by
    intro t_q ht_q v_q hv_q τ
    let P : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
      fun σ => decide (ι_f v_q ∈ zhTetFinset σ)
    have hEq := hStarFilterEq t_q ht_q v_q hv_q P (fun σ hσ => decide_eq_true_eq.mp hσ)
    have hMemEq : τ ∈ K₁.tets.filter P ↔ τ ∈ (K_f.tets.map (pbtcMapTet ι_f)).filter P := by
      rw [hEq]
    simp only [P, List.mem_filter, List.mem_map, decide_eq_true_eq] at hMemEq
    rw [hMemEq]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hmem⟩
      rw [hTetFinset_map] at hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
      exact ⟨t, ht, hInj_ιf hu_eq ▸ hu, rfl⟩
    · rintro ⟨t, ht, hvt, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by rw [hTetFinset_map]; exact Finset.mem_image_of_mem ι_f hvt⟩

  
  let B_buf_f : Set (Fin K_f.n → ℝ) :=
    {w₀ | ∃ t ∈ Q_f, w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t)}
  let E_ext_f : Set (Fin K_f.n → ℝ) :=
    {w₀ | ∃ t ∈ K_f.tets, t ∉ Q_f ∧ w₀ ∈ zhSimplexCarrier K_f.n (zhTetFinset t)}
  rcases hBuf_f with
    ⟨hQf_sub, ht0_mem, hDisj_bdry_f, hPA_ψf, hCont_φf, hMaps_ψf, hMaps_φf,
     hLeft_f, hRight_f, hInter_f, hInj_At0, hAt0_sub, hAt0_emb⟩

  let Q₁ := Q_f.map (pbtcMapTet ι_f)
  let t₀₁ := pbtcMapTet ι_f t₀_f
  let ψ₁ : R3 → (Fin K₁.n → ℝ) := pbtcPushLinear ι_f ∘ ψ_f
  let φ_buf₁ : (Fin K₁.n → ℝ) → R3 := fun w => φ_f (π₁_f w)
  let B_buf₁ : Set (Fin K₁.n → ℝ) :=
    {w | ∃ τ ∈ Q₁, w ∈ zhSimplexCarrier K₁.n (zhTetFinset τ)}
  let E_ext₁ : Set (Fin K₁.n → ℝ) :=
    {w | ∃ τ ∈ K₁.tets, τ ∉ Q₁ ∧ w ∈ zhSimplexCarrier K₁.n (zhTetFinset τ)}

  have hBbuf₁_eq : B_buf₁ = pbtcPushLinear ι_f '' B_buf_f := by
    ext w
    constructor
    · rintro ⟨τ, hτ, hw⟩
      rw [List.mem_map] at hτ
      rcases hτ with ⟨t_q, ht_q, rfl⟩
      rw [hTetFinset_map, ← hPush_simplex_eq hInj_ιf] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      exact ⟨w₀, ⟨t_q, ht_q, hw₀⟩, rfl⟩
    · rintro ⟨w₀, ⟨t_q, ht_q, hw₀⟩, rfl⟩
      refine ⟨pbtcMapTet ι_f t_q, List.mem_map_of_mem ht_q, ?_⟩
      rw [hTetFinset_map, ← hPush_simplex_eq hInj_ιf]
      exact ⟨w₀, hw₀, rfl⟩

  have hMaps_π₁ : Set.MapsTo π₁_f B_buf₁ B_buf_f := by
    intro w hw
    rw [hBbuf₁_eq] at hw
    rcases hw with ⟨w₀, hw₀, rfl⟩
    rw [hπ₁_push_ιf w₀]
    exact hw₀

  have hPush_π₁_id : ∀ w ∈ B_buf₁, pbtcPushLinear ι_f (π₁_f w) = w := by
    intro w hw
    rw [hBbuf₁_eq] at hw
    rcases hw with ⟨w₀, _, rfl⟩
    rw [hπ₁_push_ιf w₀]

  have hBuf₁_c1 : ∀ τ ∈ Q₁, τ ∈ K₁.tets := by
    intro τ hτ
    rw [List.mem_map] at hτ
    rcases hτ with ⟨t_q, ht_q, rfl⟩
    have hv_q : t_q.1 ∈ zhTetFinset t_q := by simp [zhTetFinset]
    exact ((hStarMemIff t_q ht_q t_q.1 hv_q (pbtcMapTet ι_f t_q)).mpr
      ⟨t_q, hQf_sub t_q ht_q, hv_q, rfl⟩).1

  have hBuf₁_c2 : t₀₁ ∈ Q₁ := List.mem_map_of_mem ht0_mem

  have hBuf₁_c3 : Disjoint B_buf₁ K₁.bdryCarrier := by
    rw [Set.disjoint_left]
    rintro w hw_buf ⟨f, hf_bdry, hw_f⟩
    rw [hBbuf₁_eq] at hw_buf
    rcases hw_buf with ⟨w₀, ⟨t_q, ht_q, hw₀_tq⟩, rfl⟩
    obtain ⟨v_q, hv_q, hw₀_pos⟩ := hSimp_exists_pos hw₀_tq
    have hw_pos : 0 < pbtcPushLinear ι_f w₀ (ι_f v_q) := by
      rw [hPush_apply_of_inj hInj_ιf w₀ v_q]
      exact hw₀_pos
    have hv_f : ι_f v_q ∈ f := hSimp_pos_mem hw_f hw_pos
    let P : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
      fun τ => decide (f ⊆ zhTetFinset τ)
    have hflt_eq : K₁.tets.filter P = (K_f.tets.map (pbtcMapTet ι_f)).filter P :=
      hStarFilterEq t_q ht_q v_q hv_q P fun τ hPτ =>
        (decide_eq_true_eq.mp hPτ) hv_f
    have hlen1 : ((K_f.tets.map (pbtcMapTet ι_f)).filter P).length = 1 := by
      rw [← hflt_eq]
      exact hf_bdry.2
    have hex_mem : ∃ τ₀, τ₀ ∈ (K_f.tets.map (pbtcMapTet ι_f)).filter P := by
      cases hL : (K_f.tets.map (pbtcMapTet ι_f)).filter P with
      | nil => rw [hL] at hlen1; simp at hlen1
      | cons hd tl => exact ⟨hd, List.mem_cons_self⟩
    rcases hex_mem with ⟨τ₀, hτ₀⟩
    simp only [P, List.mem_filter, List.mem_map, decide_eq_true_eq] at hτ₀
    rcases hτ₀ with ⟨⟨t₀, _, rfl⟩, hf_sub⟩
    rw [hTetFinset_map] at hf_sub
    obtain ⟨f₀, _, hf₀_img⟩ := Finset.subset_image_iff.mp hf_sub
    have hf₀_card : f₀.card = 3 := by
      have hc := Finset.card_image_of_injective f₀ hInj_ιf
      rw [hf₀_img, hf_bdry.1] at hc
      exact hc.symm
    have hv_q_f₀ : v_q ∈ f₀ := by
      rw [← hf₀_img] at hv_f
      rcases Finset.mem_image.mp hv_f with ⟨u, hu, hu_eq⟩
      exact hInj_ιf hu_eq ▸ hu
    have hpred_eq : (P ∘ pbtcMapTet ι_f) = (fun t => decide (f₀ ⊆ zhTetFinset t)) := by
      funext t
      dsimp only [Function.comp_apply, P]
      refine decide_eq_decide.mpr ?_
      rw [← hf₀_img, hTetFinset_map]
      exact Finset.image_subset_image_iff hInj_ιf
    have hf₀_len : (K_f.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))).length = 1 := by
      rw [List.filter_map, List.length_map, hpred_eq] at hlen1
      exact hlen1
    have hf₀_bdry : K_f.isBdryFace f₀ := ⟨hf₀_card, hf₀_len⟩
    have hmem_buf_f : Pi.single v_q (1 : ℝ) ∈ B_buf_f := ⟨t_q, ht_q, hSingle_mem hv_q⟩
    have hmem_bdry_f : Pi.single v_q (1 : ℝ) ∈ K_f.bdryCarrier :=
      ⟨f₀, hf₀_bdry, hSingle_mem hv_q_f₀⟩
    exact Set.disjoint_left.mp hDisj_bdry_f hmem_buf_f hmem_bdry_f

  have hBuf₁_c4 : IsZHChartPAOn (closedCube3 1) ψ₁ :=
    hChartPA_comp (pbtcPushLinear ι_f) hPA_ψf

  have hBuf₁_c5 : ContinuousOn φ_buf₁ B_buf₁ :=
    hCont_φf.comp (hCont_lin π₁_f).continuousOn hMaps_π₁

  have hBuf₁_c6 : Set.MapsTo ψ₁ (closedCube3 1) B_buf₁ := by
    intro x hx
    rw [hBbuf₁_eq]
    exact ⟨ψ_f x, hMaps_ψf hx, rfl⟩

  have hBuf₁_c7 : Set.MapsTo φ_buf₁ B_buf₁ (closedCube3 1) :=
    fun _ hw => hMaps_φf (hMaps_π₁ hw)

  have hBuf₁_c8 : ∀ x ∈ closedCube3 1, φ_buf₁ (ψ₁ x) = x := by
    intro x hx
    change φ_f (π₁_f (pbtcPushLinear ι_f (ψ_f x))) = x
    rw [hπ₁_push_ιf (ψ_f x), hLeft_f x hx]

  have hBuf₁_c9 : ∀ w ∈ B_buf₁, ψ₁ (φ_buf₁ w) = w := by
    intro w hw
    change pbtcPushLinear ι_f (ψ_f (φ_f (π₁_f w))) = w
    rw [hRight_f (π₁_f w) (hMaps_π₁ hw), hPush_π₁_id w hw]

  have hBuf₁_c10 : B_buf₁ ∩ E_ext₁ = ψ₁ '' (closedCube3 1 \ openCube3 1) := by
    have hInter₁_eq : B_buf₁ ∩ E_ext₁ = pbtcPushLinear ι_f '' (B_buf_f ∩ E_ext_f) := by
      ext w
      constructor
      · rintro ⟨hw_buf, ⟨τ_e, hτ_e_K₁, hτ_e_nQ₁, hw_τe⟩⟩
        rw [hBbuf₁_eq] at hw_buf
        rcases hw_buf with ⟨w₀, ⟨t_q, ht_q, hw₀_tq⟩, rfl⟩
        obtain ⟨v_q, hv_q, hw₀_pos⟩ := hSimp_exists_pos hw₀_tq
        have hw_pos : 0 < pbtcPushLinear ι_f w₀ (ι_f v_q) := by
          rw [hPush_apply_of_inj hInj_ιf w₀ v_q]
          exact hw₀_pos
        have hv_τe : ι_f v_q ∈ zhTetFinset τ_e := hSimp_pos_mem hw_τe hw_pos
        obtain ⟨t_e, ht_e_Kf, _, ht_e_eq⟩ :=
          (hStarMemIff t_q ht_q v_q hv_q τ_e).mp ⟨hτ_e_K₁, hv_τe⟩
        subst ht_e_eq
        have ht_e_nQf : t_e ∉ Q_f := fun h => hτ_e_nQ₁ (List.mem_map_of_mem h)
        rw [hTetFinset_map, ← hPush_simplex_eq hInj_ιf] at hw_τe
        rcases hw_τe with ⟨w₀', hw₀'_te, hw₀'_eq⟩
        have hw₀_eq : w₀ = w₀' := hPush_ιf_inj hw₀'_eq.symm
        subst hw₀_eq
        exact ⟨w₀, ⟨⟨t_q, ht_q, hw₀_tq⟩, ⟨t_e, ht_e_Kf, ht_e_nQf, hw₀'_te⟩⟩, rfl⟩
      · rintro ⟨w₀, ⟨⟨t_q, ht_q, hw₀_tq⟩, ⟨t_e, ht_e_Kf, ht_e_nQf, hw₀_te⟩⟩, rfl⟩
        obtain ⟨v_q, hv_q, hw₀_pos⟩ := hSimp_exists_pos hw₀_tq
        have hv_q_te : v_q ∈ zhTetFinset t_e := hSimp_pos_mem hw₀_te hw₀_pos
        have hτ_e_K₁ : pbtcMapTet ι_f t_e ∈ K₁.tets :=
          ((hStarMemIff t_q ht_q v_q hv_q (pbtcMapTet ι_f t_e)).mpr
            ⟨t_e, ht_e_Kf, hv_q_te, rfl⟩).1
        have hτ_e_nQ₁ : pbtcMapTet ι_f t_e ∉ Q₁ := by
          intro hmem
          exact ht_e_nQf ((List.mem_map_of_injective (hMapTet_inj hInj_ιf)).mp hmem)
        refine ⟨?_, ⟨pbtcMapTet ι_f t_e, hτ_e_K₁, hτ_e_nQ₁, ?_⟩⟩
        · rw [hBbuf₁_eq]
          exact ⟨w₀, ⟨t_q, ht_q, hw₀_tq⟩, rfl⟩
        · rw [hTetFinset_map, ← hPush_simplex_eq hInj_ιf]
          exact ⟨w₀, hw₀_te, rfl⟩
    rw [hInter₁_eq, hInter_f, ← Set.image_comp]

  have hBuf₁_c13 : ∀ u ∈ stdTetSet3, ψ₁ (A_t0 u) = zhStdTetEmbed K₁.n t₀₁ u := by
    intro u hu
    change pbtcPushLinear ι_f (ψ_f (A_t0 u)) = zhStdTetEmbed K₁.n (pbtcMapTet ι_f t₀_f) u
    rw [hAt0_emb u hu, hPush_stdTetEmbed ι_f t₀_f u]

  exact ⟨ι_f, φ_buf₁, hInj_ιf, hπ₁_single,
    ⟨hBuf₁_c1, hBuf₁_c2, hBuf₁_c3, hBuf₁_c4, hBuf₁_c5, hBuf₁_c6, hBuf₁_c7,
     hBuf₁_c8, hBuf₁_c9, hBuf₁_c10, hInj_At0, hAt0_sub, hBuf₁_c13⟩⟩


theorem pecs_guard_resplice_carrier_bij_and_buffer : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (Q_f : List (Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n))
      (t₀_f : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n)
      (ψ_f : R3 → (Fin K_f.n → ℝ))
      (φ_f : (Fin K_f.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (u_f : Fin K_f.n → ℝ)
      (c_in_g c_in_b c_out_b c_out_g : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
        π_raw B_in_raw B_out_raw →
      IsPBTCValidBuffer K_f Q_f t₀_f ψ_f φ_f A_t0 →
      (∀ t ∈ K_f.tets,
        (∃ t_q ∈ Q_f, ∃ v_q ∈ zhTetFinset t_q, v_q ∈ zhTetFinset t) →
        ∀ v ∈ zhTetFinset t, c_out_g < u_f v) →
      IsFC1CombMan3 N_pos →
      Set.InjOn π_pos N_pos.carrier →
      π_pos '' N_pos.carrier = N_raw.carrier →
      π_pos '' N_pos.bdryCarrier = N_raw.bdryCarrier →
      (∀ t' ∈ N_pos.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_pos t' t_r) →
      PFGSPosBdrySubdivSpec N_raw N_pos π_pos →
      let K₁ := pfgsSpliceMan3 K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      let ι_N := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      Set.InjOn π₁_f K₁.carrier ∧
      π₁_f '' K₁.carrier = K_f.carrier ∧
      (∀ t_N ∈ N_pos.tets, pbtcMapTet ι_N t_N ∈ K₁.tets) ∧
      (∀ t ∈ K₁.tets,
        (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), pecsLinEval u_f (π₁_f w) ≤ c_in_b) ∨
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), c_out_b ≤ pecsLinEval u_f (π₁_f w))) ∧
      (∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
        K₁.closedStar (ι_N u) = pbtcPushLinear ι_N '' (N_pos.closedStar u)) ∧
      (∃ (ι_f : Fin K_f.n → Fin K₁.n) (φ_buf₁ : (Fin K₁.n → ℝ) → R3),
        Function.Injective ι_f ∧
        (∀ v : Fin K_f.n, π₁_f (Pi.single (ι_f v) 1) = Pi.single v 1) ∧
        IsPBTCValidBuffer K₁ (Q_f.map (pbtcMapTet ι_f)) (pbtcMapTet ι_f t₀_f)
          (pbtcPushLinear ι_f ∘ ψ_f) φ_buf₁ A_t0) :=
by
  classical
  
  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · simp
    · by_cases h : i = v
      · exact absurd (h ▸ hvs) hi
      · simp [h]

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun h => hi (hsub h))⟩

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (i : Fin a),
      pbtcPushLinear f (Pi.single i 1) = Pi.single (f i) 1 := by
    intro a b f i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_apply_of_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (w : Fin a → ℝ) (i : Fin a),
        pbtcPushLinear f w (f i) = w i := by
    intro a b f hinj w i
    unfold pbtcPushLinear
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : f i ≠ f j := fun h => hne (hinj h).symm
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ i) h

  have hPush_inj : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → Function.Injective (pbtcPushLinear f) := by
    intro a b f hinj w₁ w₂ hEq
    ext i
    rw [← hPush_apply_of_inj hinj w₁ i, ← hPush_apply_of_inj hinj w₂ i, hEq]

  have hLin_comp_push : ∀ {a b d : ℕ}
      (L : (Fin b → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (f : Fin a → Fin b)
      (M : (Fin a → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
      (∀ i : Fin a, L (Pi.single (f i) 1) = M (Pi.single i 1)) →
      ∀ w : Fin a → ℝ, L (pbtcPushLinear f w) = M w := by
    intro a b d L f M hV w
    have hw : w = ∑ i : Fin a, w i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change L (∑ i : Fin a, w i • Pi.single (f i) (1 : ℝ)) = M w
    conv_rhs => rw [hw, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hV i]

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his =>
        mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hTetFinset_map : ∀ {a b : ℕ} (f : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet f t) = (zhTetFinset t).image f := by
    intro a b f t
    ext j
    simp [zhTetFinset, pbtcMapTet]

  have hPush_simplex_eq : ∀ {a b : ℕ} {f : Fin a → Fin b},
      Function.Injective f → ∀ (s : Finset (Fin a)),
        pbtcPushLinear f '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image f) := by
    intro a b f hinj s
    ext w
    constructor
    · rintro ⟨w₀, hw₀, rfl⟩
      refine hLin_maps_simplex (pbtcPushLinear f) s (s.image f) w₀ hw₀ fun i hi => ?_
      rw [hPush_single]
      exact hSingle_mem (Finset.mem_image_of_mem f hi)
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      let w₀ : Fin a → ℝ := fun i => w (f i)
      have hw₀_nn : ∀ i : Fin a, 0 ≤ w₀ i := fun i => hw_nn (f i)
      have hw₀_supp : ∀ i : Fin a, i ∉ s → w₀ i = 0 := by
        intro i his
        apply hw_supp (f i)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i', hi's, hfi⟩
        exact his (hinj hfi ▸ hi's)
      have hw₀_sum : ∑ i : Fin a, w₀ i = 1 := by
        have h1 : ∑ i : Fin a, w (f i) = ∑ j ∈ Finset.univ.image f, w j :=
          (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
        rw [show (∑ i : Fin a, w₀ i) = ∑ i : Fin a, w (f i) from rfl, h1, ← hw_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        apply hw_supp j
        intro hjs
        rcases Finset.mem_image.mp hjs with ⟨i, _, rfl⟩
        exact hj (Finset.mem_image_of_mem f (Finset.mem_univ i))
      refine ⟨w₀, ⟨hw₀_nn, hw₀_sum, hw₀_supp⟩, ?_⟩
      ext j
      by_cases hj : ∃ i : Fin a, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact hPush_apply_of_inj hinj w₀ i
      · push_neg at hj
        have hpush0 : pbtcPushLinear f w₀ j = 0 := by
          unfold pbtcPushLinear
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : j ≠ f i := (hj i).symm
          simp [Pi.single_eq_of_ne hne]
        have hw0 : w j = 0 := by
          apply hw_supp j
          intro hjs
          rcases Finset.mem_image.mp hjs with ⟨i, _, hfi⟩
          exact hj i hfi
        rw [hpush0, hw0]

  have hPush_carrier_eq : ∀ {b : ℕ} (M : ZHCombMan3) {f : Fin M.n → Fin b},
      Function.Injective f →
      pbtcPushLinear f '' M.carrier =
        {w : Fin b → ℝ | ∃ τ ∈ M.tets.map (pbtcMapTet f),
          w ∈ zhSimplexCarrier b (zhTetFinset τ)} := by
    intro b M f hinj
    ext w
    constructor
    · rintro ⟨w₀, ⟨t, ht, hw₀⟩, rfl⟩
      refine ⟨pbtcMapTet f t, List.mem_map_of_mem ht, ?_⟩
      rw [hTetFinset_map, ← hPush_simplex_eq hinj]
      exact ⟨w₀, hw₀, rfl⟩
    · rintro ⟨τ, hτ, hw⟩
      rcases List.mem_map.mp hτ with ⟨t, ht, rfl⟩
      rw [hTetFinset_map, ← hPush_simplex_eq hinj] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      exact ⟨w₀, ⟨t, ht, hw₀⟩, rfl⟩

  have hLiftTetOpt_eq_map : ∀ {a b : ℕ} (g : Fin a → Option (Fin b)) (f : Fin a → Fin b),
      (∀ z : Fin a, g z = some (f z)) →
      ∀ L : List (Fin a × Fin a × Fin a × Fin a),
        L.flatMap (pfgsLiftTetOpt g) = L.map (pbtcMapTet f) := by
    intro a b g f hg L
    induction L with
    | nil => rfl
    | cons t tl ih =>
      simp only [List.flatMap_cons, List.map_cons, pfgsLiftTetOpt,
        hg t.1, hg t.2.1, hg t.2.2.1, hg t.2.2.2, List.singleton_append, pbtcMapTet, ih]

  have hLinEval_neg : ∀ {n : ℕ} (u w : Fin n → ℝ),
      pecsLinEval (-u) w = - pecsLinEval u w := by
    intro n u w
    unfold pecsLinEval
    simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

  have hLinEval_le_of_verts : ∀ {a b : ℕ}
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (u : Fin b → ℝ)
      (s : Finset (Fin a)) (B : ℝ) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ z ∈ s, pecsLinEval u (L (Pi.single z 1)) ≤ B) →
      pecsLinEval u (L w) ≤ B := by
    intro a b L u s B w ⟨hw_nn, hw_sum, hw_supp⟩ hB
    have hw_eq : w = ∑ z ∈ s, w z • Pi.single z (1 : ℝ) := by
      ext z
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hzs : z ∈ s
      · simp [hzs]
      · simp [hzs, hw_supp z hzs]
    have hw_sum_s : ∑ z ∈ s, w z = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun z _ hzs => hw_supp z hzs
    have hLw : L w = ∑ z ∈ s, w z • L (Pi.single z 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => map_smul L (w z) (Pi.single z 1)
    have hEval_Lw : pecsLinEval u (L w) = ∑ z ∈ s, w z * pecsLinEval u (L (Pi.single z 1)) := by
      rw [hLw]
      unfold pecsLinEval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin b, u i * ∑ z ∈ s, w z * L (Pi.single z 1) i
          = ∑ i : Fin b, ∑ z ∈ s, u i * (w z * L (Pi.single z 1) i) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ z ∈ s, ∑ i : Fin b, w z * (u i * L (Pi.single z 1) i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ z ∈ s, w z * ∑ i : Fin b, u i * L (Pi.single z 1) i :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hEval_Lw]
    calc ∑ z ∈ s, w z * pecsLinEval u (L (Pi.single z 1))
        ≤ ∑ z ∈ s, w z * B :=
          Finset.sum_le_sum fun z hzs => mul_le_mul_of_nonneg_left (hB z hzs) (hw_nn z)
      _ = (∑ z ∈ s, w z) * B := (Finset.sum_mul s w B).symm
      _ = B := by rw [hw_sum_s, one_mul]

  have hLinEval_ge_of_verts : ∀ {a b : ℕ}
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (u : Fin b → ℝ)
      (s : Finset (Fin a)) (A : ℝ) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ z ∈ s, A ≤ pecsLinEval u (L (Pi.single z 1))) →
      A ≤ pecsLinEval u (L w) := by
    intro a b L u s A w hw hA
    have h := hLinEval_le_of_verts L (-u) s (-A) w hw fun z hz => by
      rw [hLinEval_neg]; linarith [hA z hz]
    rw [hLinEval_neg] at h
    linarith

  
  intro K_f N_raw N_pos Q_f t₀_f ψ_f φ_f A_t0 u_f
    c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
    hValid hBuf_f hBufStar_gt hFC1_pos hInj_pos hImg_pos _hBdry_pos _hRef_pos hSubdiv_pos
  intro K₁ π₁_f ι_N

  have hValid_copy := hValid
  rcases hValid_copy with
    ⟨hFC1_f, hFC1_raw, hc_in_gb, hc_in_out, hc_out_bg, huv_in, huv_out,
     _, _, _, _, _, hCut_ing, hCut_inb, hCut_outb, hCut_outg, _, hInj_raw, hCarr_raw, _⟩

  have hNodup_f : (K_f.tets.map zhTetFinset).Nodup := hFC1_f.2.1
  have hCard4_f : ∀ t ∈ K_f.tets, (zhTetFinset t).card = 4 := hFC1_f.2.2.1

  
  let N_tot : ℕ := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let V_in : ℕ := (kstOrigVerts K_f (-u_f) (-c_in_g)).length
  let E_in : ℕ := (kstCutEdges K_f u_f c_in_b).length
  let E_out : ℕ := (kstCutEdges K_f u_f c_out_b).length
  let R_in : ZHCombMan3 := kstCutMan K_f (-u_f) (-c_in_g)
  let R_out : ZHCombMan3 := kstCutMan K_f u_f c_out_g
  let π_ing : (Fin R_in.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) := kstIotaCarr K_f (-u_f) (-c_in_g)
  let π_outg : (Fin R_out.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ) := kstIotaCarr K_f u_f c_out_g
  let inGuardIn := pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
  let inGuardOut := pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n

  obtain ⟨⟨f_in_raw, hInj_fin_raw, hf_in_some_raw, hπ₁_fin_raw, hEval_fin_le_raw, hGuard_in_sub_raw⟩,
          ⟨f_out_raw, hInj_fout_raw, hf_out_some_raw, hπ₁_fout_raw, hEval_fout_ge_raw, hGuard_out_sub_raw⟩,
          hAnch_in, hAnch_out⟩ :=
    pecs_resplice_end_lifts_and_raw_anchors K_f N_raw N_pos u_f
      c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos hValid

  let f_in : Fin R_in.n → Fin N_tot := f_in_raw
  let f_out : Fin R_out.n → Fin N_tot := f_out_raw
  have hInj_fin : Function.Injective f_in := hInj_fin_raw
  have hf_in_some : ∀ z : Fin R_in.n,
      pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_in z) :=
    hf_in_some_raw
  have hπ₁_fin : ∀ z : Fin R_in.n,
      π₁_f (Pi.single (f_in z) 1) = π_ing (Pi.single z 1) := hπ₁_fin_raw
  have hEval_fin_le : ∀ z : Fin R_in.n,
      pecsLinEval u_f (π₁_f (Pi.single (f_in z) 1)) ≤ c_in_g := hEval_fin_le_raw
  have hGuard_in_sub : ∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∃ t_in ∈ R_in.tets,
      {inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} ⊆
        zhTetFinset (pbtcMapTet f_in t_in) := hGuard_in_sub_raw

  have hInj_fout : Function.Injective f_out := hInj_fout_raw
  have hf_out_some : ∀ z : Fin R_out.n,
      pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (f_out z) :=
    hf_out_some_raw
  have hπ₁_fout : ∀ z : Fin R_out.n,
      π₁_f (Pi.single (f_out z) 1) = π_outg (Pi.single z 1) := hπ₁_fout_raw
  have hEval_fout_ge : ∀ z : Fin R_out.n,
      c_out_g ≤ pecsLinEval u_f (π₁_f (Pi.single (f_out z) 1)) := hEval_fout_ge_raw
  have hGuard_out_sub : ∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∃ t_out ∈ R_out.tets,
      {inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} ⊆
        zhTetFinset (pbtcMapTet f_out t_out) := hGuard_out_sub_raw

  have hList_get_eq : ∀ {α : Type} (l : List α) {i j : ℕ}
      (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi hj rfl; rfl

  have hMem5 : ∀ {α : Type} (l₁ l₂ l₃ l₄ l₅ : List α) (x : α),
      x ∈ l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅ ↔
        x ∈ l₁ ∨ x ∈ l₂ ∨ x ∈ l₃ ∨ x ∈ l₄ ∨ x ∈ l₅ := by
    intro α l₁ l₂ l₃ l₄ l₅ x
    simp only [List.mem_append, or_assoc]

  
  have hInj_ιN : Function.Injective ι_N := by
    intro u₁ u₂ hEq
    have hv : (ι_N u₁).val = (ι_N u₂).val := congrArg Fin.val hEq
    dsimp [ι_N, pfgsInNpos] at hv
    exact Fin.ext (by omega)

  have hInj_inGuardIn : Function.Injective inGuardIn := by
    intro e₁ e₂ hEq
    have hv : (inGuardIn e₁).val = (inGuardIn e₂).val := congrArg Fin.val hEq
    dsimp [inGuardIn, pfgsInGuardIn] at hv
    exact Fin.ext (by omega)

  have hInj_inGuardOut : Function.Injective inGuardOut := by
    intro e₁ e₂ hEq
    have hv : (inGuardOut e₁).val = (inGuardOut e₂).val := congrArg Fin.val hEq
    dsimp [inGuardOut, pfgsInGuardOut] at hv
    exact Fin.ext (by omega)

  have hDisj_inGuardIn_N : ∀ (e : Fin E_in) (u : Fin N_pos.n), inGuardIn e ≠ ι_N u := by
    intro e u hEq
    have hv : (inGuardIn e).val = (ι_N u).val := congrArg Fin.val hEq
    have he := e.isLt
    dsimp [inGuardIn, pfgsInGuardIn, ι_N, pfgsInNpos, E_in] at hv he
    omega

  have hDisj_inGuardOut_N : ∀ (e : Fin E_out) (u : Fin N_pos.n), inGuardOut e ≠ ι_N u := by
    intro e u hEq
    have hv : (inGuardOut e).val = (ι_N u).val := congrArg Fin.val hEq
    have hu := u.isLt
    dsimp [inGuardOut, pfgsInGuardOut, ι_N, pfgsInNpos] at hv
    omega

  
  have hπ₁_inGuardIn : ∀ e : Fin E_in,
      π₁_f (Pi.single (inGuardIn e) 1) =
        pfgsEdgeCutVec u_f c_in_g ((kstCutEdges K_f u_f c_in_b)[e.val]'e.isLt) := by
    intro e
    let z_e : Fin N_tot := inGuardIn e
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_e 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have hval : z_e.val = V_in + e.val := rfl
    have he_lt : e.val < E_in := e.isLt
    have h1 : ¬ z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      change ¬ z_e.val < V_in; omega
    have h2 : z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length := by
      change z_e.val < V_in + E_in; omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    exact hList_get_eq (kstCutEdges K_f u_f c_in_b) _ e.isLt
      (by change z_e.val - V_in = e.val; omega)

  have hπ₁_ιN : ∀ u : Fin N_pos.n,
      π₁_f (Pi.single (ι_N u) 1) = π_raw (π_pos (Pi.single u 1)) := by
    intro u
    let z_u : Fin N_tot := ι_N u
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_u 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have hval : z_u.val = V_in + E_in + u.val := rfl
    have hu_lt : u.val < N_pos.n := u.isLt
    have h1 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      change ¬ z_u.val < V_in; omega
    have h2 : ¬ z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length := by
      change ¬ z_u.val < V_in + E_in; omega
    have h3 : z_u.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
      change z_u.val < V_in + E_in + N_pos.n; omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hidx : (⟨z_u.val - ((kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length), by omega⟩ : Fin N_pos.n) = u :=
      Fin.ext (by change z_u.val - (V_in + E_in) = u.val; omega)
    rw [hidx]

  have hπ₁_inGuardOut : ∀ e : Fin E_out,
      π₁_f (Pi.single (inGuardOut e) 1) =
        pfgsEdgeCutVec u_f c_out_g ((kstCutEdges K_f u_f c_out_b)[e.val]'e.isLt) := by
    intro e
    let z_e : Fin N_tot := inGuardOut e
    change (Fintype.linearCombination ℝ
      (pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos))
      (Pi.single z_e 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold pfgsVertCarr
    have hval : z_e.val = V_in + E_in + N_pos.n + e.val := rfl
    have he_lt : e.val < E_out := e.isLt
    have h1 : ¬ z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length := by
      change ¬ z_e.val < V_in; omega
    have h2 : ¬ z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length := by
      change ¬ z_e.val < V_in + E_in; omega
    have h3 : ¬ z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n := by
      change ¬ z_e.val < V_in + E_in + N_pos.n; omega
    have h4 : z_e.val < (kstOrigVerts K_f (-u_f) (-c_in_g)).length +
        (kstCutEdges K_f u_f c_in_b).length + N_pos.n +
        (kstCutEdges K_f u_f c_out_b).length := by
      change z_e.val < V_in + E_in + N_pos.n + E_out; omega
    simp only [h1, h2, h3, h4, ↓reduceDIte]
    congr 1
    exact hList_get_eq (kstCutEdges K_f u_f c_out_b) _ e.isLt
      (by change z_e.val - (V_in + E_in + N_pos.n) = e.val; omega)

  
  let ι_N' : Fin N_pos.n → Fin N_tot := ι_N
  let L_Rin : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    R_in.tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))
  let L_ColIn : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot E_in
      K_f N_raw N_pos u_f c_in_b π_raw π_pos
      (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
      inGuardIn ι_N true
  let L_Npos : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    N_pos.tets.map (pbtcMapTet ι_N')
  let L_ColOut : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    @pfgsCollarTets N_tot E_out
      K_f N_raw N_pos u_f c_out_b π_raw π_pos
      (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
      inGuardOut ι_N false
  let L_Rout : List (Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot) :=
    R_out.tets.flatMap
      (pfgsLiftTetOpt (pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n))

  have hLRin_eq : L_Rin = R_in.tets.map (pbtcMapTet f_in) :=
    hLiftTetOpt_eq_map _ f_in hf_in_some R_in.tets
  have hLRout_eq : L_Rout = R_out.tets.map (pbtcMapTet f_out) :=
    hLiftTetOpt_eq_map _ f_out hf_out_some R_out.tets

  let C_Rin : Set (Fin N_tot → ℝ) :=
    {w | ∃ τ ∈ L_Rin, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}
  let C_ColIn : Set (Fin N_tot → ℝ) :=
    {w | ∃ τ ∈ L_ColIn, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}
  let C_Npos : Set (Fin N_tot → ℝ) :=
    {w | ∃ τ ∈ L_Npos, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}
  let C_ColOut : Set (Fin N_tot → ℝ) :=
    {w | ∃ τ ∈ L_ColOut, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}
  let C_Rout : Set (Fin N_tot → ℝ) :=
    {w | ∃ τ ∈ L_Rout, w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)}

  have hK₁_carr_iff : ∀ w : Fin N_tot → ℝ,
      w ∈ K₁.carrier ↔
        w ∈ C_Rin ∨ w ∈ C_ColIn ∨ w ∈ C_Npos ∨ w ∈ C_ColOut ∨ w ∈ C_Rout := by
    intro w
    change (∃ τ ∈ L_Rin ++ L_ColIn ++ L_Npos ++ L_ColOut ++ L_Rout,
      w ∈ zhSimplexCarrier N_tot (zhTetFinset τ)) ↔ _
    constructor
    · rintro ⟨τ, hτ, hw⟩
      rcases (hMem5 L_Rin L_ColIn L_Npos L_ColOut L_Rout τ).mp hτ with h | h | h | h | h
      · exact Or.inl ⟨τ, h, hw⟩
      · exact Or.inr (Or.inl ⟨τ, h, hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨τ, h, hw⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ, h, hw⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ, h, hw⟩)))
    · rintro (⟨τ, h, hw⟩ | ⟨τ, h, hw⟩ | ⟨τ, h, hw⟩ | ⟨τ, h, hw⟩ | ⟨τ, h, hw⟩)
      · exact ⟨τ, (hMem5 _ _ _ _ _ τ).mpr (Or.inl h), hw⟩
      · exact ⟨τ, (hMem5 _ _ _ _ _ τ).mpr (Or.inr (Or.inl h)), hw⟩
      · exact ⟨τ, (hMem5 _ _ _ _ _ τ).mpr (Or.inr (Or.inr (Or.inl h))), hw⟩
      · exact ⟨τ, (hMem5 _ _ _ _ _ τ).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))), hw⟩
      · exact ⟨τ, (hMem5 _ _ _ _ _ τ).mpr (Or.inr (Or.inr (Or.inr (Or.inr h)))), hw⟩

  
  have hCRin_eq : pbtcPushLinear f_in '' R_in.carrier = C_Rin := by
    rw [hPush_carrier_eq R_in hInj_fin, ← hLRin_eq]
  have hCNpos_eq : pbtcPushLinear ι_N '' N_pos.carrier = C_Npos :=
    hPush_carrier_eq N_pos hInj_ιN
  have hCRout_eq : pbtcPushLinear f_out '' R_out.carrier = C_Rout := by
    rw [hPush_carrier_eq R_out hInj_fout, ← hLRout_eq]

  have hπ₁_push_fin : ∀ w₀ : Fin R_in.n → ℝ,
      π₁_f (pbtcPushLinear f_in w₀) = π_ing w₀ :=
    hLin_comp_push π₁_f f_in π_ing hπ₁_fin

  have hπ₁_push_ιN : ∀ w_N : Fin N_pos.n → ℝ,
      π₁_f (pbtcPushLinear ι_N w_N) = π_raw (π_pos w_N) :=
    hLin_comp_push π₁_f ι_N (π_raw.comp π_pos) hπ₁_ιN

  have hπ₁_push_fout : ∀ w₀ : Fin R_out.n → ℝ,
      π₁_f (pbtcPushLinear f_out w₀) = π_outg w₀ :=
    hLin_comp_push π₁_f f_out π_outg hπ₁_fout

  have hInj_Rin : Set.InjOn π₁_f C_Rin := by
    rw [← hCRin_eq]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hEq
    rw [hπ₁_push_fin, hπ₁_push_fin] at hEq
    rw [hCut_ing.2.1 hw₁ hw₂ hEq]

  have hImg_Rin : π₁_f '' C_Rin =
      {y ∈ K_f.carrier | pecsLinEval u_f y ≤ c_in_g} := by
    rw [← hCRin_eq, ← Set.image_comp]
    have hEq : (π₁_f ∘ pbtcPushLinear f_in) = π_ing := funext hπ₁_push_fin
    rw [hEq, hCut_ing.2.2.1]
    ext y
    simp only [Set.mem_setOf_eq, hLinEval_neg]
    exact ⟨fun ⟨hy, hle⟩ => ⟨hy, by linarith⟩, fun ⟨hy, hle⟩ => ⟨hy, by linarith⟩⟩

  have hInj_Npos : Set.InjOn π₁_f C_Npos := by
    rw [← hCNpos_eq]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hEq
    rw [hπ₁_push_ιN, hπ₁_push_ιN] at hEq
    have hz₁ : π_pos w₁ ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w₁, hw₁, rfl⟩
    have hz₂ : π_pos w₂ ∈ N_raw.carrier := by rw [← hImg_pos]; exact ⟨w₂, hw₂, rfl⟩
    rw [hInj_pos hw₁ hw₂ (hInj_raw hz₁ hz₂ hEq)]

  have hImg_Npos : π₁_f '' C_Npos =
      {y ∈ K_f.carrier | c_in_b ≤ pecsLinEval u_f y ∧ pecsLinEval u_f y ≤ c_out_b} := by
    rw [← hCNpos_eq, ← Set.image_comp]
    have hEq : (π₁_f ∘ pbtcPushLinear ι_N) = (π_raw ∘ π_pos) := funext hπ₁_push_ιN
    rw [hEq, Set.image_comp, hImg_pos, hCarr_raw]

  have hInj_Rout : Set.InjOn π₁_f C_Rout := by
    rw [← hCRout_eq]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hEq
    rw [hπ₁_push_fout, hπ₁_push_fout] at hEq
    rw [hCut_outg.2.1 hw₁ hw₂ hEq]

  have hImg_Rout : π₁_f '' C_Rout =
      {y ∈ K_f.carrier | c_out_g ≤ pecsLinEval u_f y} := by
    rw [← hCRout_eq, ← Set.image_comp]
    have hEq : (π₁_f ∘ pbtcPushLinear f_out) = π_outg := funext hπ₁_push_fout
    rw [hEq, hCut_outg.2.2.1]

  
  have hmin_in : min c_in_g c_in_b = c_in_g := min_eq_left (le_of_lt hc_in_gb)
  have hmax_in : max c_in_g c_in_b = c_in_b := max_eq_right (le_of_lt hc_in_gb)
  have huv_in' : ∀ v : Fin K_f.n,
      u_f v < min c_in_g c_in_b ∨ max c_in_g c_in_b < u_f v := by
    rw [hmin_in, hmax_in]; exact huv_in

  obtain ⟨hInj_Mcol_in, hImg_Mcol_in⟩ :=
    pecs_coarse_prism_slab_carrier_bijection K_f u_f c_in_g c_in_b
      hNodup_f hCard4_f (ne_of_lt hc_in_gb) huv_in'

  obtain ⟨hInj_ColIn, hImg_ColIn_raw, hVerts_ColIn, hAbs_ing, hAbs_inb⟩ :=
    pecs_collar_join_subdiv_carrier_bijection K_f N_raw N_pos u_f c_in_g c_in_b
      π_raw π_pos N_tot inGuardIn ι_N π₁_f true
      (ne_of_lt hc_in_gb) huv_in' hFC1_raw hFC1_pos hInj_raw hInj_pos hImg_pos hSubdiv_pos
      hInj_inGuardIn hInj_ιN hDisj_inGuardIn_N hπ₁_inGuardIn hπ₁_ιN
      hCut_inb.2.2.2.2.2.1 hAnch_in hInj_Mcol_in

  have hImg_ColIn : π₁_f '' C_ColIn =
      {y ∈ K_f.carrier | c_in_g ≤ pecsLinEval u_f y ∧ pecsLinEval u_f y ≤ c_in_b} := by
    rw [hImg_ColIn_raw, hImg_Mcol_in, hmin_in, hmax_in]

  
  have hmin_out : min c_out_g c_out_b = c_out_b := min_eq_right (le_of_lt hc_out_bg)
  have hmax_out : max c_out_g c_out_b = c_out_g := max_eq_left (le_of_lt hc_out_bg)
  have huv_out' : ∀ v : Fin K_f.n,
      u_f v < min c_out_g c_out_b ∨ max c_out_g c_out_b < u_f v := by
    rw [hmin_out, hmax_out]; exact huv_out

  obtain ⟨hInj_Mcol_out, hImg_Mcol_out⟩ :=
    pecs_coarse_prism_slab_carrier_bijection K_f u_f c_out_g c_out_b
      hNodup_f hCard4_f (ne_of_gt hc_out_bg) huv_out'

  obtain ⟨hInj_ColOut, hImg_ColOut_raw, hVerts_ColOut, hAbs_outg, hAbs_outb⟩ :=
    pecs_collar_join_subdiv_carrier_bijection K_f N_raw N_pos u_f c_out_g c_out_b
      π_raw π_pos N_tot inGuardOut ι_N π₁_f false
      (ne_of_gt hc_out_bg) huv_out' hFC1_raw hFC1_pos hInj_raw hInj_pos hImg_pos hSubdiv_pos
      hInj_inGuardOut hInj_ιN hDisj_inGuardOut_N hπ₁_inGuardOut hπ₁_ιN
      hCut_outb.2.2.2.2.2.1 hAnch_out hInj_Mcol_out

  have hImg_ColOut : π₁_f '' C_ColOut =
      {y ∈ K_f.carrier | c_out_b ≤ pecsLinEval u_f y ∧ pecsLinEval u_f y ≤ c_out_g} := by
    rw [hImg_ColOut_raw, hImg_Mcol_out, hmin_out, hmax_out]

  
  have hBound_Rin : ∀ w ∈ C_Rin, pecsLinEval u_f (π₁_f w) ≤ c_in_g := by
    intro w hw
    have hm : π₁_f w ∈ π₁_f '' C_Rin := ⟨w, hw, rfl⟩
    rw [hImg_Rin] at hm; exact hm.2

  have hBound_ColIn : ∀ w ∈ C_ColIn,
      c_in_g ≤ pecsLinEval u_f (π₁_f w) ∧ pecsLinEval u_f (π₁_f w) ≤ c_in_b := by
    intro w hw
    have hm : π₁_f w ∈ π₁_f '' C_ColIn := ⟨w, hw, rfl⟩
    rw [hImg_ColIn] at hm; exact hm.2

  have hBound_Npos : ∀ w ∈ C_Npos,
      c_in_b ≤ pecsLinEval u_f (π₁_f w) ∧ pecsLinEval u_f (π₁_f w) ≤ c_out_b := by
    intro w hw
    have hm : π₁_f w ∈ π₁_f '' C_Npos := ⟨w, hw, rfl⟩
    rw [hImg_Npos] at hm; exact hm.2

  have hBound_ColOut : ∀ w ∈ C_ColOut,
      c_out_b ≤ pecsLinEval u_f (π₁_f w) ∧ pecsLinEval u_f (π₁_f w) ≤ c_out_g := by
    intro w hw
    have hm : π₁_f w ∈ π₁_f '' C_ColOut := ⟨w, hw, rfl⟩
    rw [hImg_ColOut] at hm; exact hm.2

  have hBound_Rout : ∀ w ∈ C_Rout, c_out_g ≤ pecsLinEval u_f (π₁_f w) := by
    intro w hw
    have hm : π₁_f w ∈ π₁_f '' C_Rout := ⟨w, hw, rfl⟩
    rw [hImg_Rout] at hm; exact hm.2

  
  have hZone1 : ∀ w ∈ K₁.carrier, pecsLinEval u_f (π₁_f w) ≤ c_in_g → w ∈ C_Rin := by
    intro w hw hle
    rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
    · exact h
    · have hlo := (hBound_ColIn w h).1
      obtain ⟨tp, htp, hwtp⟩ := hAbs_ing w h (le_antisymm hle hlo)
      obtain ⟨t_in, ht_in, hsub⟩ := hGuard_in_sub tp htp
      refine ⟨pbtcMapTet f_in t_in, ?_, hSimp_mono hsub hwtp⟩
      rw [hLRin_eq]
      exact List.mem_map_of_mem ht_in
    · linarith [(hBound_Npos w h).1]
    · linarith [(hBound_ColOut w h).1]
    · linarith [hBound_Rout w h]

  have hZone2 : ∀ w ∈ K₁.carrier,
      c_in_g < pecsLinEval u_f (π₁_f w) → pecsLinEval u_f (π₁_f w) < c_in_b → w ∈ C_ColIn := by
    intro w hw hgt hlt
    rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
    · linarith [hBound_Rin w h]
    · exact h
    · linarith [(hBound_Npos w h).1]
    · linarith [(hBound_ColOut w h).1]
    · linarith [hBound_Rout w h]

  have hZone3 : ∀ w ∈ K₁.carrier,
      c_in_b ≤ pecsLinEval u_f (π₁_f w) → pecsLinEval u_f (π₁_f w) ≤ c_out_b → w ∈ C_Npos := by
    intro w hw hlo hhi
    rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
    · linarith [hBound_Rin w h]
    · have hhi' := (hBound_ColIn w h).2
      rw [← hCNpos_eq]
      exact hAbs_inb w h (le_antisymm hhi' hlo)
    · exact h
    · have hlo' := (hBound_ColOut w h).1
      rw [← hCNpos_eq]
      exact hAbs_outb w h (le_antisymm hhi hlo')
    · linarith [hBound_Rout w h]

  have hZone4 : ∀ w ∈ K₁.carrier,
      c_out_b < pecsLinEval u_f (π₁_f w) → pecsLinEval u_f (π₁_f w) < c_out_g → w ∈ C_ColOut := by
    intro w hw hgt hlt
    rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
    · linarith [hBound_Rin w h]
    · linarith [(hBound_ColIn w h).2]
    · linarith [(hBound_Npos w h).2]
    · exact h
    · linarith [hBound_Rout w h]

  have hZone5 : ∀ w ∈ K₁.carrier, c_out_g ≤ pecsLinEval u_f (π₁_f w) → w ∈ C_Rout := by
    intro w hw hge
    rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
    · linarith [hBound_Rin w h]
    · linarith [(hBound_ColIn w h).2]
    · linarith [(hBound_Npos w h).2]
    · have hhi := (hBound_ColOut w h).2
      obtain ⟨tp, htp, hwtp⟩ := hAbs_outg w h (le_antisymm hhi hge)
      obtain ⟨t_out, ht_out, hsub⟩ := hGuard_out_sub tp htp
      refine ⟨pbtcMapTet f_out t_out, ?_, hSimp_mono hsub hwtp⟩
      rw [hLRout_eq]
      exact List.mem_map_of_mem ht_out
    · exact h

  
  have hC1 : Set.InjOn π₁_f K₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEvalEq : pecsLinEval u_f (π₁_f w₂) = pecsLinEval u_f (π₁_f w₁) := by rw [hEq]
    rcases le_or_gt (pecsLinEval u_f (π₁_f w₁)) c_in_g with h1 | h1
    · exact hInj_Rin (hZone1 w₁ hw₁ h1) (hZone1 w₂ hw₂ (hEvalEq ▸ h1)) hEq
    · rcases lt_or_ge (pecsLinEval u_f (π₁_f w₁)) c_in_b with h2 | h2
      · exact hInj_ColIn (hZone2 w₁ hw₁ h1 h2)
          (hZone2 w₂ hw₂ (hEvalEq ▸ h1) (hEvalEq ▸ h2)) hEq
      · rcases le_or_gt (pecsLinEval u_f (π₁_f w₁)) c_out_b with h3 | h3
        · exact hInj_Npos (hZone3 w₁ hw₁ h2 h3)
            (hZone3 w₂ hw₂ (hEvalEq ▸ h2) (hEvalEq ▸ h3)) hEq
        · rcases lt_or_ge (pecsLinEval u_f (π₁_f w₁)) c_out_g with h4 | h4
          · exact hInj_ColOut (hZone4 w₁ hw₁ h3 h4)
              (hZone4 w₂ hw₂ (hEvalEq ▸ h3) (hEvalEq ▸ h4)) hEq
          · exact hInj_Rout (hZone5 w₁ hw₁ h4) (hZone5 w₂ hw₂ (hEvalEq ▸ h4)) hEq

  
  have hC2 : π₁_f '' K₁.carrier = K_f.carrier := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (hK₁_carr_iff w).mp hw with h | h | h | h | h
      · have hm : π₁_f w ∈ π₁_f '' C_Rin := ⟨w, h, rfl⟩
        rw [hImg_Rin] at hm; exact hm.1
      · have hm : π₁_f w ∈ π₁_f '' C_ColIn := ⟨w, h, rfl⟩
        rw [hImg_ColIn] at hm; exact hm.1
      · have hm : π₁_f w ∈ π₁_f '' C_Npos := ⟨w, h, rfl⟩
        rw [hImg_Npos] at hm; exact hm.1
      · have hm : π₁_f w ∈ π₁_f '' C_ColOut := ⟨w, h, rfl⟩
        rw [hImg_ColOut] at hm; exact hm.1
      · have hm : π₁_f w ∈ π₁_f '' C_Rout := ⟨w, h, rfl⟩
        rw [hImg_Rout] at hm; exact hm.1
    · intro hy
      rcases le_or_gt (pecsLinEval u_f y) c_in_g with h1 | h1
      · have hm : y ∈ π₁_f '' C_Rin := by rw [hImg_Rin]; exact ⟨hy, h1⟩
        rcases hm with ⟨w, hw, rfl⟩
        exact ⟨w, (hK₁_carr_iff w).mpr (Or.inl hw), rfl⟩
      · rcases le_or_gt (pecsLinEval u_f y) c_in_b with h2 | h2
        · have hm : y ∈ π₁_f '' C_ColIn := by rw [hImg_ColIn]; exact ⟨hy, le_of_lt h1, h2⟩
          rcases hm with ⟨w, hw, rfl⟩
          exact ⟨w, (hK₁_carr_iff w).mpr (Or.inr (Or.inl hw)), rfl⟩
        · rcases le_or_gt (pecsLinEval u_f y) c_out_b with h3 | h3
          · have hm : y ∈ π₁_f '' C_Npos := by rw [hImg_Npos]; exact ⟨hy, le_of_lt h2, h3⟩
            rcases hm with ⟨w, hw, rfl⟩
            exact ⟨w, (hK₁_carr_iff w).mpr (Or.inr (Or.inr (Or.inl hw))), rfl⟩
          · rcases le_or_gt (pecsLinEval u_f y) c_out_g with h4 | h4
            · have hm : y ∈ π₁_f '' C_ColOut := by rw [hImg_ColOut]; exact ⟨hy, le_of_lt h3, h4⟩
              rcases hm with ⟨w, hw, rfl⟩
              exact ⟨w, (hK₁_carr_iff w).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw)))), rfl⟩
            · have hm : y ∈ π₁_f '' C_Rout := by rw [hImg_Rout]; exact ⟨hy, le_of_lt h4⟩
              rcases hm with ⟨w, hw, rfl⟩
              exact ⟨w, (hK₁_carr_iff w).mpr (Or.inr (Or.inr (Or.inr (Or.inr hw)))), rfl⟩

  
  have hC3 : ∀ t_N ∈ N_pos.tets, pbtcMapTet ι_N t_N ∈ K₁.tets := by
    intro t_N ht_N
    change pbtcMapTet ι_N' t_N ∈ L_Rin ++ L_ColIn ++ L_Npos ++ L_ColOut ++ L_Rout
    exact (hMem5 L_Rin L_ColIn L_Npos L_ColOut L_Rout _).mpr
      (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem ht_N))))

  
  have hC4_tot : ∀ (t : Fin N_tot × Fin N_tot × Fin N_tot × Fin N_tot),
      t ∈ L_Rin ++ L_ColIn ++ L_Npos ++ L_ColOut ++ L_Rout →
      (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N' t_N) ∨
      (∀ w ∈ zhSimplexCarrier N_tot (zhTetFinset t), pecsLinEval u_f (π₁_f w) ≤ c_in_b) ∨
      (∀ w ∈ zhSimplexCarrier N_tot (zhTetFinset t), c_out_b ≤ pecsLinEval u_f (π₁_f w)) := by
    intro t ht
    rcases (hMem5 L_Rin L_ColIn L_Npos L_ColOut L_Rout t).mp ht with ht | ht | ht | ht | ht
    · right; left
      intro w hw
      rw [hLRin_eq] at ht
      rcases List.mem_map.mp ht with ⟨t', _, rfl⟩
      refine hLinEval_le_of_verts π₁_f u_f (zhTetFinset (pbtcMapTet f_in t')) c_in_b w hw ?_
      intro z hz
      rw [hTetFinset_map] at hz
      rcases Finset.mem_image.mp hz with ⟨z₀, _, rfl⟩
      linarith [hEval_fin_le z₀]
    · right; left
      intro w hw
      refine hLinEval_le_of_verts π₁_f u_f (zhTetFinset t) c_in_b w hw ?_
      intro z hz
      rcases hVerts_ColIn t ht z hz with ⟨_, _, hEq⟩ | ⟨_, _, _, hEq⟩
      · linarith
      · linarith
    · left
      rcases List.mem_map.mp ht with ⟨t_N, ht_N, heq⟩
      exact ⟨t_N, ht_N, heq.symm⟩
    · right; right
      intro w hw
      refine hLinEval_ge_of_verts π₁_f u_f (zhTetFinset t) c_out_b w hw ?_
      intro z hz
      rcases hVerts_ColOut t ht z hz with ⟨_, _, hEq⟩ | ⟨_, _, _, hEq⟩
      · linarith
      · linarith
    · right; right
      intro w hw
      rw [hLRout_eq] at ht
      rcases List.mem_map.mp ht with ⟨t', _, rfl⟩
      refine hLinEval_ge_of_verts π₁_f u_f (zhTetFinset (pbtcMapTet f_out t')) c_out_b w hw ?_
      intro z hz
      rw [hTetFinset_map] at hz
      rcases Finset.mem_image.mp hz with ⟨z₀, _, rfl⟩
      linarith [hEval_fout_ge z₀]

  have hC4 : ∀ t ∈ K₁.tets,
      (∃ t_N ∈ N_pos.tets, t = pbtcMapTet ι_N t_N) ∨
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), pecsLinEval u_f (π₁_f w) ≤ c_in_b) ∨
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t), c_out_b ≤ pecsLinEval u_f (π₁_f w)) :=
    hC4_tot

  
  have hf_in_val_lt : ∀ z : Fin R_in.n, (f_in z).val < V_in + E_in := by
    intro z
    have hsome := hf_in_some z
    dsimp only [pfgsMapRinVert] at hsome
    split_ifs at hsome with hz
    · rcases Option.mem_map.mp hsome with ⟨e, _, heq⟩
      have he := e.isLt
      rw [← heq]
      dsimp [pfgsInGuardIn, V_in, E_in] at he ⊢
      omega
    · injection hsome with heq
      have hz_lt : z.val < (kstCutEdges K_f (-u_f) (-c_in_g)).length + V_in := z.isLt
      rw [← heq]
      dsimp [pfgsInOrigIn, V_in] at hz_lt ⊢
      omega

  have hf_out_val_ge : ∀ z : Fin R_out.n, V_in + E_in + N_pos.n ≤ (f_out z).val := by
    intro z
    have hsome := hf_out_some z
    dsimp only [pfgsMapRoutVert] at hsome
    split_ifs at hsome with hz
    · rcases Option.mem_map.mp hsome with ⟨e, _, heq⟩
      rw [← heq]
      dsimp [pfgsInGuardOut, V_in, E_in]
      omega
    · injection hsome with heq
      rw [← heq]
      dsimp [pfgsInOrigOut, V_in, E_in]
      omega

  have hInj_ιN' : Function.Injective ι_N' := hInj_ιN

  have hC5_tot : ∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
      {w : Fin N_tot → ℝ |
        ∃ t ∈ L_Rin ++ L_ColIn ++ L_Npos ++ L_ColOut ++ L_Rout,
          ι_N' u ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N_tot (zhTetFinset t)} =
      pbtcPushLinear ι_N' '' (N_pos.closedStar u) := by
    intro u hu_nb
    ext w
    constructor
    · rintro ⟨t, ht, hu_t, hw⟩
      rcases (hMem5 L_Rin L_ColIn L_Npos L_ColOut L_Rout t).mp ht with ht | ht | ht | ht | ht
      · exfalso
        rw [hLRin_eq] at ht
        rcases List.mem_map.mp ht with ⟨t', _, rfl⟩
        rw [hTetFinset_map] at hu_t
        rcases Finset.mem_image.mp hu_t with ⟨z, _, hz_eq⟩
        have hlt := hf_in_val_lt z
        have hv : (f_in z).val = (ι_N u).val := congrArg Fin.val hz_eq
        dsimp [ι_N, pfgsInNpos, V_in, E_in] at hv hlt
        omega
      · exfalso
        rcases hVerts_ColIn t ht (ι_N u) hu_t with ⟨e, he_eq, _⟩ | ⟨x, hx_eq, hx_bdry, _⟩
        · exact hDisj_inGuardIn_N e u he_eq.symm
        · exact hu_nb (hInj_ιN hx_eq ▸ hx_bdry)
      · rcases List.mem_map.mp ht with ⟨t_N, ht_N, rfl⟩
        rw [hTetFinset_map] at hu_t hw
        rcases Finset.mem_image.mp hu_t with ⟨u', hu'_t, hu'_eq⟩
        have hu_mem : u ∈ zhTetFinset t_N := hInj_ιN' hu'_eq ▸ hu'_t
        rw [← hPush_simplex_eq hInj_ιN'] at hw
        rcases hw with ⟨w_N, hw_N, rfl⟩
        exact ⟨w_N, ⟨t_N, ht_N, hu_mem, hw_N⟩, rfl⟩
      · exfalso
        rcases hVerts_ColOut t ht (ι_N u) hu_t with ⟨e, he_eq, _⟩ | ⟨x, hx_eq, hx_bdry, _⟩
        · exact hDisj_inGuardOut_N e u he_eq.symm
        · exact hu_nb (hInj_ιN hx_eq ▸ hx_bdry)
      · exfalso
        rw [hLRout_eq] at ht
        rcases List.mem_map.mp ht with ⟨t', _, rfl⟩
        rw [hTetFinset_map] at hu_t
        rcases Finset.mem_image.mp hu_t with ⟨z, _, hz_eq⟩
        have hge := hf_out_val_ge z
        have hu_lt := u.isLt
        have hv : (f_out z).val = (ι_N u).val := congrArg Fin.val hz_eq
        dsimp [ι_N, pfgsInNpos, V_in, E_in] at hv hge
        omega
    · rintro ⟨w_N, ⟨t_N, ht_N, hu_t, hw_N⟩, rfl⟩
      refine ⟨pbtcMapTet ι_N' t_N,
        (hMem5 L_Rin L_ColIn L_Npos L_ColOut L_Rout _).mpr
          (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem ht_N)))),
        ?_, ?_⟩
      · rw [hTetFinset_map]
        exact Finset.mem_image_of_mem ι_N' hu_t
      · rw [hTetFinset_map, ← hPush_simplex_eq hInj_ιN']
        exact ⟨w_N, hw_N, rfl⟩

  have hC5 : ∀ u : Fin N_pos.n, Pi.single u (1 : ℝ) ∉ N_pos.bdryCarrier →
      K₁.closedStar (ι_N u) = pbtcPushLinear ι_N '' (N_pos.closedStar u) :=
    hC5_tot

  
  have hC6 :=
    pecs_resplice_global_vert_lift_and_buffer K_f N_raw N_pos Q_f t₀_f ψ_f φ_f A_t0
      u_f c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos
      hValid hBuf_f hBufStar_gt hSubdiv_pos

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6⟩


theorem pecs_resplice_remnants_and_collar_data : ∀ (K_f N_raw N_pos : ZHCombMan3)
      (u_f : Fin K_f.n → ℝ)
      (c_in_g c_in_b c_out_b c_out_g : ℝ)
      (π_raw : (Fin N_raw.n → ℝ) →ₗ[ℝ] (Fin K_f.n → ℝ))
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)),
      PFGSValidFourLevelData K_f N_raw u_f c_in_g c_in_b c_out_b c_out_g
        π_raw B_in_raw B_out_raw →
      let N_tot := pfgsSpliceNumVerts K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let R_in := kstCutMan K_f (-u_f) (-c_in_g)
      let R_out := kstCutMan K_f u_f c_out_g
      let inOrigIn := pfgsInOrigIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let inGuardIn := pfgsInGuardIn K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let ι_N := pfgsInNpos K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let inGuardOut := pfgsInGuardOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let inOrigOut := pfgsInOrigOut K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n
      let π₁_f := pfgsSpliceProj K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos
      PFGSFCollarData K_f N_raw N_pos u_f c_in_b π_raw π_pos
        (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
        inGuardIn ι_N true B_in_raw ∧
      PFGSFCollarData K_f N_raw N_pos u_f c_out_b π_raw π_pos
        (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
        inGuardOut ι_N false B_out_raw ∧
      ∃ (φ_Rin : Fin R_in.n → Fin N_tot) (φ_Rout : Fin R_out.n → Fin N_tot),
        Function.Injective φ_Rin ∧
        Function.Injective φ_Rout ∧
        (∀ z : Fin R_in.n,
          pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rin z)) ∧
        (∀ z : Fin R_out.n,
          pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rout z)) ∧
        (∀ z : Fin R_in.n,
          (kstIsCut K_f (-u_f) (-c_in_g) z = false ↔ φ_Rin z ∈ Set.range inOrigIn) ∧
          (kstIsCut K_f (-u_f) (-c_in_g) z = true ↔ φ_Rin z ∈ Set.range inGuardIn)) ∧
        Set.range φ_Rin = Set.range inOrigIn ∪ Set.range inGuardIn ∧
        (∀ z : Fin R_out.n,
          (kstIsCut K_f u_f c_out_g z = false ↔ φ_Rout z ∈ Set.range inOrigOut) ∧
          (kstIsCut K_f u_f c_out_g z = true ↔ φ_Rout z ∈ Set.range inGuardOut)) ∧
        Set.range φ_Rout = Set.range inGuardOut ∪ Set.range inOrigOut ∧
        (∀ t ∈ R_in.tets, ∃ z ∈ zhTetFinset t, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
        (∀ t ∈ R_out.tets, ∃ z ∈ zhTetFinset t, kstIsCut K_f u_f c_out_g z = false) ∧
        (∀ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R →
          ∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true) ∧
        (∀ f_R : Finset (Fin R_in.n), f_R.card = 3 →
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = true) →
          (∃ t ∈ R_in.tets, f_R ⊆ zhTetFinset t) → R_in.isBdryFace f_R) ∧
        (∀ f_R : Finset (Fin R_out.n), f_R.card = 3 →
          (∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true) →
          (∃ t ∈ R_out.tets, f_R ⊆ zhTetFinset t) → R_out.isBdryFace f_R) ∧
        (∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardIn →
          ((∃ f_R : Finset (Fin R_in.n), R_in.isBdryFace f_R ∧ f = f_R.image φ_Rin) ↔
           ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
             f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} :
                   Finset (Fin N_tot)))) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∀ t_R ∈ R_in.tets,
          ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot)) ⊆
            zhTetFinset (pbtcMapTet φ_Rin t_R) →
          if tp.2 then
            zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
              (inGuardIn tp.1.1) (inGuardIn tp.1.2.1) (inGuardIn tp.1.2.2) = true
          else
            zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
              (inGuardIn tp.1.1) (inGuardIn tp.1.2.2) (inGuardIn tp.1.2.1) = true) ∧
        (∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardOut →
          ((∃ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R ∧ f = f_R.image φ_Rout) ↔
           ∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
             f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} :
                   Finset (Fin N_tot)))) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∀ t_R ∈ R_out.tets,
          ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot)) ⊆
            zhTetFinset (pbtcMapTet φ_Rout t_R) →
          if tp.2 then
            zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
              (inGuardOut tp.1.1) (inGuardOut tp.1.2.2) (inGuardOut tp.1.2.1) = true
          else
            zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
              (inGuardOut tp.1.1) (inGuardOut tp.1.2.1) (inGuardOut tp.1.2.2) = true) ∧
        {w : Fin K_f.n → ℝ | ∃ f_R : Finset (Fin R_in.n),
          R_in.isBdryFace f_R ∧
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
          w ∈ π₁_f '' zhSimplexCarrier N_tot (f_R.image φ_Rin)} = K_f.bdryCarrier :=
by
  intro K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw B_in_raw B_out_raw π_pos hValid
  intro N_tot R_in R_out inOrigIn inGuardIn ι_N inGuardOut inOrigOut π₁_f
  have hFindFin_eq_some_iff : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
      (x : α) (i : Fin l.length),
      kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
    intro α _ l hl x i
    constructor
    · intro h
      unfold kstFindFin at h
      exact beq_iff_eq.mp
        (List.find?_some (p := fun j : Fin l.length => l[j.val]'j.isLt == x) h)
    · intro hx
      unfold kstFindFin
      have hSome : ((List.finRange l.length).find?
          (fun j : Fin l.length => l[j.val]'j.isLt == x)).isSome = true :=
        List.find?_isSome.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr hx⟩
      obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hSome
      have hx' : l[i'.val]'i'.isLt = x :=
        beq_iff_eq.mp
          (List.find?_some (p := fun j : Fin l.length => l[j.val]'j.isLt == x) hi')
      have heq_val : i'.val = i.val := (hl.getElem_inj_iff).mp (hx'.trans hx.symm)
      exact hi'.trans (congrArg some (Fin.ext heq_val))

  have hMem_iff_findFin : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (x : α),
      x ∈ l ↔ ∃ i : Fin l.length, kstFindFin l x = some i := by
    intro α _ l hl x
    constructor
    · intro hx
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
      exact ⟨⟨k, hk⟩, (hFindFin_eq_some_iff hl x ⟨k, hk⟩).mpr hkx⟩
    · rintro ⟨i, hi⟩
      rw [← (hFindFin_eq_some_iff hl x i).mp hi]
      exact List.getElem_mem i.isLt

  have hOrigNodup : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      (kstOrigVerts M u c).Nodup :=
    fun M _ _ => (List.nodup_finRange M.n).filter _

  have hOrigPairwise : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      List.Pairwise (· < ·) (kstOrigVerts M u c) :=
    fun M _ _ => (List.pairwise_lt_finRange M.n).filter _

  have hCutNodup : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      (kstCutEdges M u c).Nodup := by
    intro M u c
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange M.n).imp ?_
    intro a₁ a₂ hne p hp₁ hp₂
    rcases List.mem_map.mp hp₁ with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

  have hKstIota_single : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      ∀ z : Fin (kstCutMan M u c).n,
        kstIotaCarr M u c (Pi.single z 1) = kstVertCarrier M u c z := by
    intro M u c
    unfold kstIotaCarr kstCutMan
    dsimp only
    intro z
    rw [Fintype.linearCombination_apply_single, one_smul]

  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSingle_in_iff : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      (Pi.single v (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s → v ∈ s := by
    intro n s v hw
    by_contra hnv
    have h0 := hw.2.2 v hnv
    simp at h0

  have hBdry_sub_carr : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hwf⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen
    | cons t _ =>
      have ht_filt : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by simp [hL]
      rcases List.mem_filter.mp ht_filt with ⟨ht, hsub_dec⟩
      have hsub : f ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
      exact ⟨t, ht, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun h => hi (hsub h))⟩

  have hLin_maps_simplex : ∀ {a b : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (s : Finset (Fin a)) (s' : Finset (Fin b)) (w : Fin a → ℝ),
      w ∈ zhSimplexCarrier a s →
      (∀ i ∈ s, L (Pi.single i 1) ∈ zhSimplexCarrier b s') →
      L w ∈ zhSimplexCarrier b s' := by
    intro a b L s s' w ⟨hw_nn, hw_sum, hw_supp⟩ hVerts
    have hw_eq : w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hw_supp i his]
    have hLw : L w = ∑ i ∈ s, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L (w i) (Pi.single i 1)
    have hw_sum_s : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hLw]
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i his => mul_nonneg (hw_nn i) ((hVerts i his).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ s, ∑ j : Fin b, w i * L (Pi.single i 1) j
          = ∑ i ∈ s, w i * ∑ j : Fin b, L (Pi.single i 1) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ s, w i * 1 :=
            Finset.sum_congr rfl fun i his => by rw [(hVerts i his).2.1]
        _ = 1 := by simp [hw_sum_s]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i his => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hVerts i his).2.2 j hj, mul_zero]

  have hLinEval_single : ∀ {n : ℕ} (u : Fin n → ℝ) (v : Fin n),
      pecsLinEval u (Pi.single v 1) = u v := by
    intro n u v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hLinEval_neg : ∀ {n : ℕ} (u w : Fin n → ℝ),
      pecsLinEval (-u) w = - pecsLinEval u w := by
    intro n u w
    unfold pecsLinEval
    simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

  have hLinEval_add : ∀ {n : ℕ} (u w₁ w₂ : Fin n → ℝ),
      pecsLinEval u (w₁ + w₂) = pecsLinEval u w₁ + pecsLinEval u w₂ := by
    intro n u w₁ w₂
    unfold pecsLinEval
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

  have hLinEval_smul : ∀ {n : ℕ} (u : Fin n → ℝ) (r : ℝ) (w : Fin n → ℝ),
      pecsLinEval u (r • w) = r * pecsLinEval u w := by
    intro n u r w
    unfold pecsLinEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

  have hLinEval_comp : ∀ {a b : ℕ} (π : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (u : Fin b → ℝ) (w : Fin a → ℝ),
      pecsLinEval (fun z => pecsLinEval u (π (Pi.single z 1))) w = pecsLinEval u (π w) := by
    intro a b π u w
    have hw_eq : w = ∑ z : Fin a, w z • Pi.single z (1 : ℝ) := by
      ext z; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_eq, map_sum]
    unfold pecsLinEval
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ z : Fin a, (∑ i : Fin b, u i * π (Pi.single z 1) i) * w z
        = ∑ z : Fin a, ∑ i : Fin b, u i * (w z * π (Pi.single z 1) i) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i : Fin b, ∑ z : Fin a, u i * (w z * π (Pi.single z 1) i) := Finset.sum_comm
      _ = ∑ i : Fin b, u i * ∑ z : Fin a, w z * π (Pi.single z 1) i := by
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

  have hLinEval_edgeCut : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (ab : Fin n × Fin n),
      u ab.1 < c → c < u ab.2 →
      pecsLinEval u (pfgsEdgeCutVec u c ab) = c := by
    intro n u c ab h1 h2
    have hden : u ab.2 - u ab.1 ≠ 0 := by linarith
    unfold pfgsEdgeCutVec
    rw [hLinEval_add, hLinEval_smul, hLinEval_smul, hLinEval_single, hLinEval_single]
    field_simp [hden]
    ring

  have hLinEval_lt_of_forall : ∀ {n : ℕ} {s : Finset (Fin n)} {u w : Fin n → ℝ} {B : ℝ},
      w ∈ zhSimplexCarrier n s → (∀ v ∈ s, u v < B) → pecsLinEval u w < B := by
    intro n s u w B ⟨hw_nn, hw_sum, hw_supp⟩ hB
    have hex_pos : ∃ v ∈ s, 0 < w v := by
      by_contra hAll
      push_neg at hAll
      have h0 : ∑ i : Fin n, w i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases his : i ∈ s
        · exact le_antisymm (hAll i his) (hw_nn i)
        · exact hw_supp i his
      linarith
    obtain ⟨v₀, hv₀_s, hv₀_pos⟩ := hex_pos
    have hsum_s : pecsLinEval u w = ∑ i ∈ s, u i * w i := by
      unfold pecsLinEval
      symm
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => by rw [hw_supp i his, mul_zero]
    have hsum_w : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ his => hw_supp i his
    rw [hsum_s]
    calc ∑ i ∈ s, u i * w i
        < ∑ i ∈ s, B * w i :=
          Finset.sum_lt_sum (fun i his => mul_le_mul_of_nonneg_right (le_of_lt (hB i his)) (hw_nn i))
            ⟨v₀, hv₀_s, mul_lt_mul_of_pos_right (hB v₀ hv₀_s) hv₀_pos⟩
      _ = B * ∑ i ∈ s, w i := (Finset.mul_sum s w B).symm
      _ = B := by rw [hsum_w, mul_one]

  have hTetFinset_map : ∀ {a b : ℕ} (φ : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (pbtcMapTet φ t) = (zhTetFinset t).image φ := by
    intro a b φ t
    ext x
    simp [zhTetFinset, pbtcMapTet]

  have hOri_map_injOn : ∀ {a b : ℕ} (φ : Fin a → Fin b)
      (t : Fin a × Fin a × Fin a × Fin a) (x y z : Fin a),
      Set.InjOn φ (zhTetFinset t : Set (Fin a)) →
      x ∈ zhTetFinset t → y ∈ zhTetFinset t → z ∈ zhTetFinset t →
      zhTetHasOrientedFace (pbtcMapTet φ t) (φ x) (φ y) (φ z) =
        zhTetHasOrientedFace t x y z := by
    rintro a b φ ⟨v₀, v₁, v₂, v₃⟩ x y z hInj hx hy hz
    have hv0 : v₀ ∈ zhTetFinset (v₀, v₁, v₂, v₃) := by simp [zhTetFinset]
    have hv1 : v₁ ∈ zhTetFinset (v₀, v₁, v₂, v₃) := by simp [zhTetFinset]
    have hv2 : v₂ ∈ zhTetFinset (v₀, v₁, v₂, v₃) := by simp [zhTetFinset]
    have hv3 : v₃ ∈ zhTetFinset (v₀, v₁, v₂, v₃) := by simp [zhTetFinset]
    have heq : ∀ {p q : Fin a}, p ∈ zhTetFinset (v₀, v₁, v₂, v₃) →
        q ∈ zhTetFinset (v₀, v₁, v₂, v₃) → (φ p = φ q ↔ p = q) :=
      fun hp hq => ⟨fun h => hInj hp hq h, congrArg φ⟩
    unfold zhTetHasOrientedFace zhEvenCycle3 pbtcMapTet
    dsimp only
    simp only [heq hx hv0, heq hx hv1, heq hx hv2, heq hx hv3,
               heq hy hv0, heq hy hv1, heq hy hv2, heq hy hv3,
               heq hz hv0, heq hz hv1, heq hz hv2, heq hz hv3]

  have hLen1_eq : ∀ {α : Type} {L : List α} {p : α → Bool} {x₁ x₂ : α},
      (L.filter p).length = 1 →
      x₁ ∈ L → p x₁ = true → x₂ ∈ L → p x₂ = true → x₁ = x₂ := by
    intro α L p x₁ x₂ hlen hx₁ hp₁ hx₂ hp₂
    have hm₁ : x₁ ∈ L.filter p := List.mem_filter.mpr ⟨hx₁, hp₁⟩
    have hm₂ : x₂ ∈ L.filter p := List.mem_filter.mpr ⟨hx₂, hp₂⟩
    cases hF : L.filter p with
    | nil => simp [hF] at hlen
    | cons w tl =>
      cases tl with
      | nil =>
        rw [hF, List.mem_singleton] at hm₁ hm₂
        exact hm₁.trans hm₂.symm
      | cons _ _ => simp [hF] at hlen

  have hDistinct_card3 : ∀ {n : ℕ} {x y z : Fin n},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n)).card = 3 := by
    intro n x y z hxy hxz hyz
    have hx : x ∉ ({y, z} : Finset (Fin n)) := by simp [hxy, hxz]
    have hy : y ∉ ({z} : Finset (Fin n)) := by simp [hyz]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]

  
  have hOrigIdx_not_cut : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
      {v : Fin M.n} {z : Fin (kstNumVerts M u c)},
      kstOrigIdx M u c v = some z →
      kstIsCut M u c z = false ∧
      c < u v ∧
      kstVertCarrier M u c z = Pi.single v (1 : ℝ) := by
    intro M u c v z hOrig
    unfold kstOrigIdx at hOrig
    cases hFind : kstFindFin (kstOrigVerts M u c) v with
    | none => simp [hFind] at hOrig
    | some j =>
      simp only [hFind, Option.some.injEq] at hOrig
      have hj_eq : (kstOrigVerts M u c)[j.val]'j.isLt = v :=
        (hFindFin_eq_some_iff (hOrigNodup M u c) v j).mp hFind
      have hj_mem : v ∈ kstOrigVerts M u c := hj_eq ▸ List.getElem_mem j.isLt
      unfold kstOrigVerts at hj_mem
      have hv_gt : c < u v :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hj_mem).2
      subst hOrig
      have hnlt : ¬ ((kstCutEdges M u c).length + j.val < (kstCutEdges M u c).length) := by omega
      refine ⟨decide_eq_false hnlt, hv_gt, ?_⟩
      unfold kstVertCarrier
      rw [dif_neg hnlt]
      have hsub : (kstCutEdges M u c).length + j.val - (kstCutEdges M u c).length = j.val := by omega
      exact congrArg (fun x : Fin M.n => Pi.single x (1 : ℝ)) (by simpa [hsub] using hj_eq)

  have hCutVert_eval : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
      (z : Fin (kstNumVerts M u c)),
      kstIsCut M u c z = true →
      pecsLinEval u (kstVertCarrier M u c z) = c := by
    intro M u c z hCut
    unfold kstIsCut at hCut
    have hz_lt : z.val < (kstCutEdges M u c).length := of_decide_eq_true hCut
    unfold kstVertCarrier
    rw [dif_pos hz_lt]
    let ab := (kstCutEdges M u c)[z.val]'hz_lt
    have hab_mem : ab ∈ kstCutEdges M u c := List.getElem_mem hz_lt
    unfold kstCutEdges at hab_mem
    have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
    exact hLinEval_edgeCut u c ab hab_prop.1 hab_prop.2.1

  have hEmitTet_orig_and_dich : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
      {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n}
      {t' : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
            Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c)},
      t' ∈ kstEmitTets M u c t →
      (∃ z ∈ zhTetFinset t', kstIsCut M u c z = false) ∧
      (∀ z ∈ zhTetFinset t',
        kstIsCut M u c z = true ∨
        (∃ v ∈ zhTetFinset t, c < u v ∧ kstVertCarrier M u c z = Pi.single v (1 : ℝ))) := by
    intro M u c t t' ht'
    have hCutIdx_is_cut : ∀ {ab : Fin M.n × Fin M.n} {z : Fin (kstNumVerts M u c)},
        kstCutIdx M u c ab = some z → kstIsCut M u c z = true := by
      intro ab z hC
      unfold kstCutIdx at hC
      cases hF : kstFindFin (kstCutEdges M u c) ab with
      | none => simp [hF] at hC
      | some i =>
        simp only [hF, Option.some.injEq] at hC
        subst hC
        exact decide_eq_true i.isLt
    have hOrientFix_set : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (p : Bool),
        zhTetFinset (kstOrientFix q p) = zhTetFinset q := by
      intro N q p; cases p <;> (ext x; simp [kstOrientFix, zhTetFinset]; try tauto)
    unfold kstEmitTets at ht'
    dsimp only at ht'
    split at ht'
    · rename_i v0 v1 v2 v3 hA hBp
      split at ht'
      · rename_i z0 z1 z2 z3 hz0 hz1 hz2 hz3
        simp only [List.mem_singleton] at ht'
        subst ht'
        refine ⟨⟨z0, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hz0).1⟩, ?_⟩
        intro z hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨t.1, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hz0).2⟩
        · exact Or.inr ⟨t.2.1, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hz1).2⟩
        · exact Or.inr ⟨t.2.2.1, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hz2).2⟩
        · exact Or.inr ⟨t.2.2.2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hz3).2⟩
      · simp at ht'
    · rename_i a0 a1 a2 b hA hBp
      have hb_in : b ∈ zhTetFinset t := by
        have hm : b ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
          rw [hBp]; simp
        exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm).2).1
      split at ht'
      · rename_i e0 e1 e2 zb he0 he1 he2 hzb
        simp only [List.mem_singleton] at ht'
        subst ht'
        rw [hOrientFix_set]
        refine ⟨⟨zb, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hzb).1⟩, ?_⟩
        intro z hz
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl (hCutIdx_is_cut he0)
        · exact Or.inl (hCutIdx_is_cut he1)
        · exact Or.inl (hCutIdx_is_cut he2)
        · exact Or.inr ⟨b, hb_in, (hOrigIdx_not_cut M u c hzb).2⟩
      · simp at ht'
    · rename_i a b0 b1 b2 hA hBp
      have hb_mem : ∀ x ∈ [b0, b1, b2], x ∈ zhTetFinset t := by
        intro x hx
        have hm : x ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
          rw [hBp]; exact hx
        exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm).2).1
      split at ht'
      · rename_i B0 B1 B2 T0 T1 T2 hB0 hB1 hB2 hT0 hT1 hT2
        unfold kstPrism3 at ht'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl | rfl <;> rw [hOrientFix_set]
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inl (hCutIdx_is_cut hB1)
          · exact Or.inl (hCutIdx_is_cut hB2)
          · exact Or.inr ⟨b2, hb_mem b2 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inl (hCutIdx_is_cut hB1)
          · exact Or.inr ⟨b2, hb_mem b2 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
          · exact Or.inr ⟨b1, hb_mem b1 (by simp), (hOrigIdx_not_cut M u c hT1).2⟩
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inr ⟨b0, hb_mem b0 (by simp), (hOrigIdx_not_cut M u c hT0).2⟩
          · exact Or.inr ⟨b1, hb_mem b1 (by simp), (hOrigIdx_not_cut M u c hT1).2⟩
          · exact Or.inr ⟨b2, hb_mem b2 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
      · simp at ht'
    · rename_i a0 a1 b0 b1 hA hBp
      have hb_mem : ∀ x ∈ [b0, b1], x ∈ zhTetFinset t := by
        intro x hx
        have hm : x ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
          rw [hBp]; exact hx
        exact (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm).2).1
      split at ht'
      · rename_i B0 B1 B2 T0 T1 T2 hB0 hB1 hB2 hT0 hT1 hT2
        unfold kstPrism3 at ht'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl | rfl <;> rw [hOrientFix_set]
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inl (hCutIdx_is_cut hB1)
          · exact Or.inr ⟨b0, hb_mem b0 (by simp), (hOrigIdx_not_cut M u c hB2).2⟩
          · exact Or.inr ⟨b1, hb_mem b1 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inl (hCutIdx_is_cut hB1)
          · exact Or.inr ⟨b1, hb_mem b1 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
          · exact Or.inl (hCutIdx_is_cut hT1)
        · refine ⟨⟨T2, by simp [zhTetFinset], (hOrigIdx_not_cut M u c hT2).1⟩, fun z hz => ?_⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Or.inl (hCutIdx_is_cut hB0)
          · exact Or.inl (hCutIdx_is_cut hT0)
          · exact Or.inl (hCutIdx_is_cut hT1)
          · exact Or.inr ⟨b1, hb_mem b1 (by simp), (hOrigIdx_not_cut M u c hT2).2⟩
      · simp at ht'
    · simp at ht'

  have hPureCutBaryAndOrig : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      PFGSKstCutSpec M u c →
      let M_cut := kstCutMan M u c
      (∀ t' ∈ M_cut.tets, ∃ z ∈ zhTetFinset t', kstIsCut M u c z = false) ∧
      (∀ f_R : Finset (Fin M_cut.n), f_R.card = 3 →
        (∀ z ∈ f_R, kstIsCut M u c z = true) →
        (∃ t' ∈ M_cut.tets, f_R ⊆ zhTetFinset t') →
        M_cut.isBdryFace f_R) ∧
      ((∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → ∃ v ∈ f_M, u v ≤ c) →
        ∀ f_R : Finset (Fin M_cut.n), M_cut.isBdryFace f_R →
          ∀ z ∈ f_R, kstIsCut M u c z = true) := by
    intro M u c hSpec
    rcases hSpec with ⟨-, hInj_cut, hCarr_cut, hBdry_cut, -, -, -, -, -, -, -, hBdryDich, -, -⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
      exact (hEmitTet_orig_and_dich M u c ht'_em).1
    · intro f_R hf_card hAllCut ⟨t', ht', hf_sub⟩
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      let w_f : Fin M_cut.n → ℝ := fun i => if i ∈ f_R then (1 / 3 : ℝ) else 0
      have hw_sum : ∑ i : Fin M_cut.n, w_f i = 1 := by
        have hsub : ∑ i ∈ f_R, w_f i = ∑ i : Fin M_cut.n, w_f i :=
          Finset.sum_subset (Finset.subset_univ f_R) (fun i _ hi => if_neg hi)
        rw [← hsub]
        have hcongr : ∑ i ∈ f_R, w_f i = ∑ _i ∈ f_R, (1 / 3 : ℝ) :=
          Finset.sum_congr rfl (fun i hi => if_pos hi)
        rw [hcongr, Finset.sum_const, hf_card]
        norm_num
      have hw_fR : w_f ∈ zhSimplexCarrier M_cut.n f_R :=
        ⟨fun i => by dsimp [w_f]; split_ifs <;> norm_num,
         hw_sum,
         fun i hi => if_neg hi⟩
      have hw_carr : w_f ∈ M_cut.carrier :=
        ⟨t', ht', hw_fR.1, hw_fR.2.1, fun i hi => hw_fR.2.2 i (fun h => hi (hf_sub h))⟩
      have hw_decomp : w_f = ∑ z ∈ f_R, (1 / 3 : ℝ) • Pi.single z (1 : ℝ) := by
        ext i
        rw [Finset.sum_apply]
        simp only [w_f, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hi : i ∈ f_R
        · rw [if_pos hi, Finset.sum_eq_single i]
          · simp
          · intro z _ hne; exact if_neg hne.symm
          · intro h; exact absurd hi h
        · rw [if_neg hi]
          refine (Finset.sum_eq_zero fun z hz => ?_).symm
          have hne : i ≠ z := fun heq => hi (heq ▸ hz)
          exact if_neg hne
      have hEval_wf : pecsLinEval u (π_cut w_f) = c := by
        have hπ_sum : π_cut w_f = ∑ z ∈ f_R, (1 / 3 : ℝ) • π_cut (Pi.single z 1) := by
          conv_lhs => rw [hw_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl fun z _ => map_smul π_cut (1 / 3 : ℝ) (Pi.single z 1)
        rw [hπ_sum]
        have hLin_map : pecsLinEval u (∑ z ∈ f_R, (1 / 3 : ℝ) • π_cut (Pi.single z 1)) =
            ∑ z ∈ f_R, (1 / 3 : ℝ) * pecsLinEval u (π_cut (Pi.single z 1)) := by
          unfold pecsLinEval
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ i : Fin M.n, u i * ∑ z ∈ f_R, (1 / 3 : ℝ) * π_cut (Pi.single z 1) i
              = ∑ i : Fin M.n, ∑ z ∈ f_R, u i * ((1 / 3 : ℝ) * π_cut (Pi.single z 1) i) :=
                Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            _ = ∑ z ∈ f_R, ∑ i : Fin M.n, (1 / 3 : ℝ) * (u i * π_cut (Pi.single z 1) i) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ z ∈ f_R, (1 / 3 : ℝ) * ∑ i : Fin M.n, u i * π_cut (Pi.single z 1) i :=
                Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        rw [hLin_map]
        have hEach : ∑ z ∈ f_R, (1 / 3 : ℝ) * pecsLinEval u (π_cut (Pi.single z 1)) =
            ∑ _z ∈ f_R, (1 / 3 : ℝ) * c := by
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [hKstIota_single M u c z, hCutVert_eval M u c z (hAllCut z hz)]
        rw [hEach, Finset.sum_const, hf_card]
        simp only [nsmul_eq_mul]
        ring
      have hπ_in_M : π_cut w_f ∈ M.carrier := by
        have hm : π_cut w_f ∈ π_cut '' M_cut.carrier := ⟨w_f, hw_carr, rfl⟩
        rw [hCarr_cut] at hm
        exact hm.1
      have hπ_in_bdry : π_cut w_f ∈ π_cut '' M_cut.bdryCarrier := by
        rw [hBdry_cut]
        exact Or.inr ⟨hπ_in_M, hEval_wf⟩
      obtain ⟨w', hw'_bdry, hw'_eq⟩ := hπ_in_bdry
      have hw_eq' : w' = w_f := hInj_cut (hBdry_sub_carr M_cut hw'_bdry) hw_carr hw'_eq
      rw [hw_eq'] at hw'_bdry
      obtain ⟨f'_R, hf'_bdry, hw_f'R⟩ := hw'_bdry
      have hsub_ff' : f_R ⊆ f'_R := by
        intro z hz
        by_contra hnz
        have h0 : w_f z = 0 := hw_f'R.2.2 z hnz
        have h13 : w_f z = 1 / 3 := if_pos hz
        linarith
      have hEq_f : f_R = f'_R :=
        Finset.eq_of_subset_of_card_le hsub_ff' (by rw [hf'_bdry.1, hf_card])
      exact hEq_f ▸ hf'_bdry
    · intro hBdryLe f_R hf_R
      rcases hBdryDich f_R hf_R with hAllTrue | ⟨_, f_M, hf_M, hAllGt, _⟩
      · exact hAllTrue
      · exfalso
        obtain ⟨v, hv_fM, hv_le⟩ := hBdryLe f_M hf_M
        linarith [hAllGt v hv_fM]

  
  have hSecTriToBdryAndTet : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      PFGSKstCutSpec M u c →
      ∀ tp ∈ pfgsSecTris M u c,
        let z₀ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin (kstCutMan M u c).n :=
          ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
        (kstCutMan M u c).isBdryFace ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ∧
        ∃ t' ∈ (kstCutMan M u c).tets,
          ({z₀, z₁, z₂} : Finset (Fin (kstCutMan M u c).n)) ⊆ zhTetFinset t' ∧
          (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
           else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
    intro M u c hSpec tp htp
    let z₀ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.1.val, Nat.lt_of_lt_of_le tp.1.1.isLt (Nat.le_add_right _ _)⟩
    let z₁ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.2.1.val, Nat.lt_of_lt_of_le tp.1.2.1.isLt (Nat.le_add_right _ _)⟩
    let z₂ : Fin (kstNumVerts M u c) :=
      ⟨tp.1.2.2.val, Nat.lt_of_lt_of_le tp.1.2.2.isLt (Nat.le_add_right _ _)⟩
    have hlt_tp := hSpec.2.2.2.2.2.1 tp htp
    have hne01 : z₀ ≠ z₁ := fun h => by have := congrArg Fin.val h; exact Nat.ne_of_lt hlt_tp.1 this
    have hne12 : z₁ ≠ z₂ := fun h => by have := congrArg Fin.val h; exact Nat.ne_of_lt hlt_tp.2 this
    have hne02 : z₀ ≠ z₂ := fun h => by
      have := congrArg Fin.val h; exact Nat.ne_of_lt (lt_trans hlt_tp.1 hlt_tp.2) this
    have hf_card : ({z₀, z₁, z₂} : Finset (Fin (kstNumVerts M u c))).card = 3 :=
      hDistinct_card3 hne01 hne02 hne12
    have hf_cut : ∀ z ∈ ({z₀, z₁, z₂} : Finset (Fin (kstNumVerts M u c))),
        kstIsCut M u c z = true := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact decide_eq_true tp.1.1.isLt
      · exact decide_eq_true tp.1.2.1.isLt
      · exact decide_eq_true tp.1.2.2.isLt
    have hCutIdx_of_find : ∀ {ab : Fin M.n × Fin M.n} {e : Fin (kstCutEdges M u c).length},
        kstFindFin (kstCutEdges M u c) ab = some e →
        kstCutIdx M u c ab =
          some ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩ := by
      intro ab e hF
      unfold kstCutIdx
      rw [hF]
    have hBp_origIdx : ∀ {s : Finset (Fin M.n)} {b : Fin M.n},
        b ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _)) →
        ∃ zb : Fin (kstNumVerts M u c), kstOrigIdx M u c b = some zb := by
      intro s b hb
      have hcb : c < u b :=
        (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb).2).2
      have hb_orig : b ∈ kstOrigVerts M u c :=
        List.mem_filter.mpr ⟨List.mem_finRange b, @decide_eq_true _ (Classical.propDecidable _) hcb⟩
      obtain ⟨j, hj⟩ := (hMem_iff_findFin (hOrigNodup M u c) b).mp hb_orig
      exact ⟨⟨(kstCutEdges M u c).length + j.val, Nat.add_lt_add_left j.isLt _⟩,
        by unfold kstOrigIdx; rw [hj]⟩
    have hex_t' : ∃ t' ∈ (kstCutMan M u c).tets,
        ({z₀, z₁, z₂} : Finset (Fin (kstNumVerts M u c))) ⊆ zhTetFinset t' ∧
        (if tp.2 then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
         else zhTetHasOrientedFace t' z₀ z₁ z₂ = true) := by
      rcases List.mem_flatMap.mp htp with ⟨t, ht, htp_em⟩
      unfold pfgsEmitSecTris at htp_em
      dsimp only at htp_em
      split at htp_em
      · rename_i a0 a1 a2 b hA hBp
        have hb_mem : b ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
          rw [hBp]; simp
        obtain ⟨zb, hzb⟩ := hBp_origIdx hb_mem
        split at htp_em
        · rename_i e0 e1 e2 he0 he1 he2
          simp only [List.mem_singleton] at htp_em
          subst htp_em
          let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a0.val a1.val a2.val b.val % 2)
          let t' : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                   Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) :=
            kstOrientFix (z₀, z₁, z₂, zb) posPar
          have ht'_em : t' ∈ kstEmitTets M u c t := by
            unfold kstEmitTets
            dsimp only
            rw [hA, hBp]
            dsimp only
            rw [hCutIdx_of_find he0, hCutIdx_of_find he1, hCutIdx_of_find he2, hzb]
            exact List.mem_singleton.mpr rfl
          refine ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_em⟩, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            dsimp only [t']
            cases posPar <;> (rcases hz with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset])
          · change (if posPar then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
              else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)
            dsimp only [t']
            cases posPar <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
        · simp at htp_em
      · rename_i a b0 b1 b2 hA hBp
        obtain ⟨T0, hT0⟩ := hBp_origIdx (b := b0) (by rw [hBp]; simp)
        obtain ⟨T1, hT1⟩ := hBp_origIdx (b := b1) (by rw [hBp]; simp)
        obtain ⟨T2, hT2⟩ := hBp_origIdx (b := b2) (by rw [hBp]; simp)
        split at htp_em
        · rename_i e0 e1 e2 he0 he1 he2
          simp only [List.mem_singleton] at htp_em
          subst htp_em
          let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a.val b0.val b1.val b2.val % 2)
          let t' : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                   Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) :=
            kstOrientFix (z₀, z₁, z₂, T2) posPar
          have ht'_em : t' ∈ kstEmitTets M u c t := by
            unfold kstEmitTets
            dsimp only
            rw [hA, hBp]
            dsimp only
            rw [hCutIdx_of_find he0, hCutIdx_of_find he1, hCutIdx_of_find he2,
                hT0, hT1, hT2]
            exact List.mem_cons_self
          refine ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_em⟩, ?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            dsimp only [t']
            cases posPar <;> (rcases hz with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset])
          · change (if posPar then zhTetHasOrientedFace t' z₀ z₂ z₁ = true
              else zhTetHasOrientedFace t' z₀ z₁ z₂ = true)
            dsimp only [t']
            cases posPar <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
        · simp at htp_em
      · rename_i a0 a1 b0 b1 hA hBp
        obtain ⟨zb0, hzb0⟩ := hBp_origIdx (b := b0) (by rw [hBp]; simp)
        obtain ⟨zb1, hzb1⟩ := hBp_origIdx (b := b1) (by rw [hBp]; simp)
        split at htp_em
        · rename_i i00 i01 i10 i11 hi00 hi01 hi10 hi11
          let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a0.val a1.val b0.val b1.val % 2)
          let c00 : Fin (kstNumVerts M u c) :=
            ⟨i00.val, Nat.lt_of_lt_of_le i00.isLt (Nat.le_add_right _ _)⟩
          let c01 : Fin (kstNumVerts M u c) :=
            ⟨i01.val, Nat.lt_of_lt_of_le i01.isLt (Nat.le_add_right _ _)⟩
          let c10 : Fin (kstNumVerts M u c) :=
            ⟨i10.val, Nat.lt_of_lt_of_le i10.isLt (Nat.le_add_right _ _)⟩
          let c11 : Fin (kstNumVerts M u c) :=
            ⟨i11.val, Nat.lt_of_lt_of_le i11.isLt (Nat.le_add_right _ _)⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at htp_em
          rcases htp_em with htp0 | htp1
          · subst htp0
            let t' : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                     Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) :=
              kstOrientFix (c00, c10, zb1, c11) posPar
            have ht'_em : t' ∈ kstEmitTets M u c t := by
              unfold kstEmitTets
              dsimp only
              rw [hA, hBp]
              dsimp only
              rw [hCutIdx_of_find hi00, hCutIdx_of_find hi10, hzb0,
                  hCutIdx_of_find hi01, hCutIdx_of_find hi11, hzb1]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            refine ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_em⟩, ?_, ?_⟩
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              dsimp only [t', z₀, z₁, z₂, c00, c10, c11] at hz ⊢
              cases posPar <;> (rcases hz with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset])
            · change (if !posPar then zhTetHasOrientedFace t' c00 c11 c10 = true
                else zhTetHasOrientedFace t' c00 c10 c11 = true)
              dsimp only [t']
              cases posPar <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
          · subst htp1
            let t' : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                     Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) :=
              kstOrientFix (c00, c01, c11, zb1) posPar
            have ht'_em : t' ∈ kstEmitTets M u c t := by
              unfold kstEmitTets
              dsimp only
              rw [hA, hBp]
              dsimp only
              rw [hCutIdx_of_find hi00, hCutIdx_of_find hi10, hzb0,
                  hCutIdx_of_find hi01, hCutIdx_of_find hi11, hzb1]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
            refine ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_em⟩, ?_, ?_⟩
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              dsimp only [t', z₀, z₁, z₂, c00, c01, c11] at hz ⊢
              cases posPar <;> (rcases hz with rfl | rfl | rfl <;> simp [kstOrientFix, zhTetFinset])
            · change (if posPar then zhTetHasOrientedFace t' c00 c11 c01 = true
                else zhTetHasOrientedFace t' c00 c01 c11 = true)
              dsimp only [t']
              cases posPar <;> simp [kstOrientFix, zhTetHasOrientedFace, zhEvenCycle3]
        · simp at htp_em
      · simp at htp_em
    obtain ⟨t', ht', hf_sub, hOri⟩ := hex_t'
    exact ⟨(hPureCutBaryAndOrig M u c hSpec).2.1 _ hf_card hf_cut ⟨t', ht', hf_sub⟩,
      t', ht', hf_sub, hOri⟩

  
  have hDualEmitSecTris : ∀ (M₁ M₂ : ZHCombMan3)
      (u₁ : Fin M₁.n → ℝ) (c₁ : ℝ)
      (u₂ : Fin M₂.n → ℝ) (c₂ : ℝ)
      (t₁ : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n)
      (φ : Fin M₁.n → Fin M₂.n),
      t₁ ∈ M₁.tets →
      pbtcMapTet φ t₁ ∈ M₂.tets →
      (∀ x ∈ zhTetFinset t₁, ∀ y ∈ zhTetFinset t₁, x < y → φ x < φ y) →
      (∀ v ∈ zhTetFinset t₁, (u₁ v < c₁ ↔ c₂ < u₂ (φ v)) ∧ (c₁ < u₁ v ↔ u₂ (φ v) < c₂)) →
      let edges₁ := kstCutEdges M₁ u₁ c₁
      let edges₂ := kstCutEdges M₂ u₂ c₂
      let swapPair := fun ab : Fin M₁.n × Fin M₁.n => (φ ab.2, φ ab.1)
      (∀ tp₁ ∈ pfgsEmitSecTris M₁ u₁ c₁ t₁,
        ∃ tp₂ ∈ pfgsEmitSecTris M₂ u₂ c₂ (pbtcMapTet φ t₁),
          edges₂[tp₂.1.1.val]'tp₂.1.1.isLt = swapPair (edges₁[tp₁.1.1.val]'tp₁.1.1.isLt) ∧
          edges₂[tp₂.1.2.1.val]'tp₂.1.2.1.isLt = swapPair (edges₁[tp₁.1.2.1.val]'tp₁.1.2.1.isLt) ∧
          edges₂[tp₂.1.2.2.val]'tp₂.1.2.2.isLt = swapPair (edges₁[tp₁.1.2.2.val]'tp₁.1.2.2.isLt) ∧
          tp₂.2 = !tp₁.2) ∧
      (∀ tp₂ ∈ pfgsEmitSecTris M₂ u₂ c₂ (pbtcMapTet φ t₁),
        ∃ tp₁ ∈ pfgsEmitSecTris M₁ u₁ c₁ t₁,
          edges₂[tp₂.1.1.val]'tp₂.1.1.isLt = swapPair (edges₁[tp₁.1.1.val]'tp₁.1.1.isLt) ∧
          edges₂[tp₂.1.2.1.val]'tp₂.1.2.1.isLt = swapPair (edges₁[tp₁.1.2.1.val]'tp₁.1.2.1.isLt) ∧
          edges₂[tp₂.1.2.2.val]'tp₂.1.2.2.isLt = swapPair (edges₁[tp₁.1.2.2.val]'tp₁.1.2.2.isLt) ∧
          tp₂.2 = !tp₁.2) := by
    intro M₁ M₂ u₁ c₁ u₂ c₂ t₁ φ ht₁ ht₂ hMono hSwapLt
    let s₁ := zhTetFinset t₁
    let t₂ := pbtcMapTet φ t₁
    let s₂ := zhTetFinset t₂
    have hs₂_eq : s₂ = s₁.image φ := hTetFinset_map φ t₁
    have hInj_s₁ : ∀ {x y : Fin M₁.n}, x ∈ s₁ → y ∈ s₁ → φ x = φ y → x = y := by
      intro x y hx hy heq
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hMono x hx y hy hlt))
      · rfl
      · exact absurd heq (ne_of_gt (hMono y hy x hx hgt))
    have hLt_iff_s₁ : ∀ {x y : Fin M₁.n}, x ∈ s₁ → y ∈ s₁ →
        ((φ x).val < (φ y).val ↔ x.val < y.val) := by
      intro x y hx hy
      change φ x < φ y ↔ x < y
      refine ⟨fun hφ => ?_, hMono x hx y hy⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact hlt
      · exact absurd hφ (lt_irrefl _)
      · exact absurd (lt_trans hφ (hMono y hy x hx hgt)) (lt_irrefl _)
    have hInv4_eq : ∀ {x₀ x₁ x₂ x₃ : Fin M₁.n},
        x₀ ∈ s₁ → x₁ ∈ s₁ → x₂ ∈ s₁ → x₃ ∈ s₁ →
        kstInvCount4 (φ x₀).val (φ x₁).val (φ x₂).val (φ x₃).val =
          kstInvCount4 x₀.val x₁.val x₂.val x₃.val := by
      intro x₀ x₁ x₂ x₃ h0 h1 h2 h3
      unfold kstInvCount4
      simp only [hLt_iff_s₁ h1 h0, hLt_iff_s₁ h2 h0, hLt_iff_s₁ h3 h0,
                 hLt_iff_s₁ h2 h1, hLt_iff_s₁ h3 h1, hLt_iff_s₁ h3 h2]
    let A₁ := (List.finRange M₁.n).filter
      (fun v => @decide (v ∈ s₁ ∧ u₁ v < c₁) (Classical.propDecidable _))
    let Bp₁ := (List.finRange M₁.n).filter
      (fun v => @decide (v ∈ s₁ ∧ c₁ < u₁ v) (Classical.propDecidable _))
    let A₂ := (List.finRange M₂.n).filter
      (fun z => @decide (z ∈ s₂ ∧ u₂ z < c₂) (Classical.propDecidable _))
    let Bp₂ := (List.finRange M₂.n).filter
      (fun z => @decide (z ∈ s₂ ∧ c₂ < u₂ z) (Classical.propDecidable _))
    have hMem_A₁ : ∀ v ∈ A₁, v ∈ s₁ ∧ u₁ v < c₁ := fun v hv =>
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2
    have hMem_Bp₁ : ∀ v ∈ Bp₁, v ∈ s₁ ∧ c₁ < u₁ v := fun v hv =>
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2
    have hPair_A₁ : List.Pairwise (· < ·) A₁ := (List.pairwise_lt_finRange M₁.n).filter _
    have hPair_Bp₁ : List.Pairwise (· < ·) Bp₁ := (List.pairwise_lt_finRange M₁.n).filter _
    have hPair_A₂ : List.Pairwise (· < ·) A₂ := (List.pairwise_lt_finRange M₂.n).filter _
    have hPair_Bp₂ : List.Pairwise (· < ·) Bp₂ := (List.pairwise_lt_finRange M₂.n).filter _
    have hA₂_eq : A₂ = Bp₁.map φ := by
      have hPair_map : List.Pairwise (· < ·) (Bp₁.map φ) :=
        List.pairwise_map.mpr
          (hPair_Bp₁.imp_of_mem fun {x y} hx hy hlt =>
            hMono x (hMem_Bp₁ x hx).1 y (hMem_Bp₁ y hy).1 hlt)
      have hPerm : A₂.Perm (Bp₁.map φ) := by
        rw [List.perm_ext_iff_of_nodup hPair_A₂.nodup hPair_map.nodup]
        intro z
        constructor
        · intro hz
          rcases @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hz).2 with ⟨hz_s₂, hz_lt⟩
          rw [hs₂_eq, Finset.mem_image] at hz_s₂
          rcases hz_s₂ with ⟨v, hv_s, rfl⟩
          exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hv_s, (hSwapLt v hv_s).2.mpr hz_lt⟩⟩, rfl⟩
        · intro hz
          rcases List.mem_map.mp hz with ⟨v, hv_Bp, rfl⟩
          obtain ⟨hv_s, hv_gt⟩ := hMem_Bp₁ v hv_Bp
          have hφv_s₂ : φ v ∈ s₂ := by rw [hs₂_eq]; exact Finset.mem_image_of_mem φ hv_s
          exact List.mem_filter.mpr ⟨List.mem_finRange (φ v),
            @decide_eq_true _ (Classical.propDecidable _) ⟨hφv_s₂, (hSwapLt v hv_s).2.mp hv_gt⟩⟩
      exact hPerm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hPair_A₂ hPair_map
    have hBp₂_eq : Bp₂ = A₁.map φ := by
      have hPair_map : List.Pairwise (· < ·) (A₁.map φ) :=
        List.pairwise_map.mpr
          (hPair_A₁.imp_of_mem fun {x y} hx hy hlt =>
            hMono x (hMem_A₁ x hx).1 y (hMem_A₁ y hy).1 hlt)
      have hPerm : Bp₂.Perm (A₁.map φ) := by
        rw [List.perm_ext_iff_of_nodup hPair_Bp₂.nodup hPair_map.nodup]
        intro z
        constructor
        · intro hz
          rcases @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hz).2 with ⟨hz_s₂, hz_gt⟩
          rw [hs₂_eq, Finset.mem_image] at hz_s₂
          rcases hz_s₂ with ⟨v, hv_s, rfl⟩
          exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v,
            @decide_eq_true _ (Classical.propDecidable _) ⟨hv_s, (hSwapLt v hv_s).1.mpr hz_gt⟩⟩, rfl⟩
        · intro hz
          rcases List.mem_map.mp hz with ⟨v, hv_A, rfl⟩
          obtain ⟨hv_s, hv_lt⟩ := hMem_A₁ v hv_A
          have hφv_s₂ : φ v ∈ s₂ := by rw [hs₂_eq]; exact Finset.mem_image_of_mem φ hv_s
          exact List.mem_filter.mpr ⟨List.mem_finRange (φ v),
            @decide_eq_true _ (Classical.propDecidable _) ⟨hφv_s₂, (hSwapLt v hv_s).1.mp hv_lt⟩⟩
      exact hPerm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hPair_Bp₂ hPair_map
    have hEdge1_ex : ∀ {a b : Fin M₁.n}, a ∈ A₁ → b ∈ Bp₁ →
        ∃ e : Fin (kstCutEdges M₁ u₁ c₁).length,
          kstFindFin (kstCutEdges M₁ u₁ c₁) (a, b) = some e ∧
          (kstCutEdges M₁ u₁ c₁)[e.val]'e.isLt = (a, b) := by
      intro a b ha hb
      obtain ⟨ha_s, ha_lt⟩ := hMem_A₁ a ha
      obtain ⟨hb_s, hb_gt⟩ := hMem_Bp₁ b hb
      have hmem : (a, b) ∈ kstCutEdges M₁ u₁ c₁ := by
        unfold kstCutEdges
        rw [List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩,
          @decide_eq_true _ (Classical.propDecidable _) ⟨ha_lt, hb_gt, ⟨t₁, ht₁, ha_s, hb_s⟩⟩⟩
      obtain ⟨e, he⟩ := (hMem_iff_findFin (hCutNodup M₁ u₁ c₁) (a, b)).mp hmem
      exact ⟨e, he, (hFindFin_eq_some_iff (hCutNodup M₁ u₁ c₁) (a, b) e).mp he⟩
    have hEdge2_ex : ∀ {a b : Fin M₁.n}, a ∈ A₁ → b ∈ Bp₁ →
        ∃ j : Fin (kstCutEdges M₂ u₂ c₂).length,
          kstFindFin (kstCutEdges M₂ u₂ c₂) (φ b, φ a) = some j ∧
          (kstCutEdges M₂ u₂ c₂)[j.val]'j.isLt = (φ b, φ a) := by
      intro a b ha hb
      obtain ⟨ha_s, ha_lt⟩ := hMem_A₁ a ha
      obtain ⟨hb_s, hb_gt⟩ := hMem_Bp₁ b hb
      have hmem : (φ b, φ a) ∈ kstCutEdges M₂ u₂ c₂ := by
        unfold kstCutEdges
        rw [List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨φ b, List.mem_finRange _, List.mem_map.mpr ⟨φ a, List.mem_finRange _, rfl⟩⟩,
          @decide_eq_true _ (Classical.propDecidable _)
            ⟨(hSwapLt b hb_s).2.mp hb_gt, (hSwapLt a ha_s).1.mp ha_lt,
             ⟨t₂, ht₂, by dsimp only; rw [hTetFinset_map]; exact Finset.mem_image_of_mem φ hb_s,
                        by dsimp only; rw [hTetFinset_map]; exact Finset.mem_image_of_mem φ ha_s⟩⟩⟩
      obtain ⟨j, hj⟩ := (hMem_iff_findFin (hCutNodup M₂ u₂ c₂) (φ b, φ a)).mp hmem
      exact ⟨j, hj, (hFindFin_eq_some_iff (hCutNodup M₂ u₂ c₂) (φ b, φ a) j).mp hj⟩
    have hRawPar_eq :
        kstInvCount4 (pbtcMapTet φ t₁).1.val (pbtcMapTet φ t₁).2.1.val
          (pbtcMapTet φ t₁).2.2.1.val (pbtcMapTet φ t₁).2.2.2.val % 2 =
        kstInvCount4 t₁.1.val t₁.2.1.val t₁.2.2.1.val t₁.2.2.2.val % 2 := by
      dsimp only [pbtcMapTet]
      rw [hInv4_eq (by simp [s₁, zhTetFinset]) (by simp [s₁, zhTetFinset])
                   (by simp [s₁, zhTetFinset]) (by simp [s₁, zhTetFinset])]
    have hPar_not_of_sum3 : ∀ (r x y : ℕ), r < 2 → x + y = 3 →
        decide (r = y % 2) = !decide (r = x % 2) := by
      intro r x y hr hxy
      by_cases hrx : r = x % 2
      · have hry : ¬ (r = y % 2) := by omega
        rw [decide_eq_false hry, decide_eq_true hrx]
        rfl
      · have hry : r = y % 2 := by omega
        rw [decide_eq_true hry, decide_eq_false hrx]
        rfl
    have hDisj_AB : ∀ {a b : Fin M₁.n}, a ∈ A₁ → b ∈ Bp₁ → a.val ≠ b.val := by
      intro a b ha hb heq
      have hab : a = b := Fin.ext heq
      subst hab
      linarith [(hMem_A₁ a ha).2, (hMem_Bp₁ a hb).2]
    have hInvPair : ∀ {x y : ℕ}, x ≠ y → (if y < x then 1 else 0) + (if x < y then 1 else 0) = 1 := by
      intro x y hne
      rcases lt_trichotomy x y with h | rfl | h
      · simp [h, lt_asymm h]
      · exact absurd rfl hne
      · simp [h, lt_asymm h]
    have hInvCycle13 : ∀ {a x₀ x₁ x₂ : ℕ}, x₀ < x₁ → x₁ < x₂ → a ≠ x₀ → a ≠ x₁ → a ≠ x₂ →
        kstInvCount4 a x₀ x₁ x₂ + kstInvCount4 x₀ x₁ x₂ a = 3 := by
      intro a x₀ x₁ x₂ h01 h12 h0 h1 h2
      have h02 : x₀ < x₂ := lt_trans h01 h12
      unfold kstInvCount4
      have p0 := hInvPair h0
      have p1 := hInvPair h1
      have p2 := hInvPair h2
      simp only [not_lt_of_gt h01, not_lt_of_gt h12, not_lt_of_gt h02, ite_false]
      omega
    have hInvCycle22 : ∀ {a₀ a₁ b₀ b₁ : ℕ}, a₀ < a₁ → b₀ < b₁ →
        a₀ ≠ b₀ → a₀ ≠ b₁ → a₁ ≠ b₀ → a₁ ≠ b₁ →
        kstInvCount4 a₀ a₁ b₀ b₁ + kstInvCount4 b₀ b₁ a₀ a₁ = 4 := by
      intro a₀ a₁ b₀ b₁ ha hb h00 h01 h10 h11
      unfold kstInvCount4
      have p00 := hInvPair h00
      have p01 := hInvPair h01
      have p10 := hInvPair h10
      have p11 := hInvPair h11
      simp only [not_lt_of_gt ha, not_lt_of_gt hb, ite_false]
      omega
    dsimp only
    unfold pfgsEmitSecTris
    dsimp only
    rw [show List.filter (fun v => @decide (v ∈ zhTetFinset (pbtcMapTet φ t₁) ∧ u₂ v < c₂) (Classical.propDecidable _))
          (List.finRange M₂.n) = Bp₁.map φ from hA₂_eq,
        show List.filter (fun v => @decide (v ∈ zhTetFinset (pbtcMapTet φ t₁) ∧ c₂ < u₂ v) (Classical.propDecidable _))
          (List.finRange M₂.n) = A₁.map φ from hBp₂_eq,
        show List.filter (fun v => @decide (v ∈ zhTetFinset t₁ ∧ u₁ v < c₁) (Classical.propDecidable _))
          (List.finRange M₁.n) = A₁ from rfl,
        show List.filter (fun v => @decide (v ∈ zhTetFinset t₁ ∧ c₁ < u₁ v) (Classical.propDecidable _))
          (List.finRange M₁.n) = Bp₁ from rfl]
    rcases hA_cases : A₁ with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
      rcases hBp_cases : Bp₁ with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
    all_goals try (exact ⟨fun _ h => by dsimp only [List.map] at h; exact False.elim (List.not_mem_nil h),
                          fun _ h => by dsimp only [List.map] at h; exact False.elim (List.not_mem_nil h)⟩)
    · 
      have ha0 : a0 ∈ A₁ := by rw [hA_cases]; simp
      have hb0 : b0 ∈ Bp₁ := by rw [hBp_cases]; simp
      have hb1 : b1 ∈ Bp₁ := by rw [hBp_cases]; simp
      have hb2 : b2 ∈ Bp₁ := by rw [hBp_cases]; simp
      rw [hBp_cases] at hPair_Bp₁
      have hb01 : b0.val < b1.val := (List.pairwise_cons.mp hPair_Bp₁).1 b1 (by simp)
      have hb12 : b1.val < b2.val :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hPair_Bp₁).2).1 b2 (by simp)
      have hSum3 : kstInvCount4 a0.val b0.val b1.val b2.val +
          kstInvCount4 b0.val b1.val b2.val a0.val = 3 :=
        hInvCycle13 hb01 hb12 (hDisj_AB ha0 hb0) (hDisj_AB ha0 hb1) (hDisj_AB ha0 hb2)
      have hInv2 : kstInvCount4 (φ b0).val (φ b1).val (φ b2).val (φ a0).val =
          kstInvCount4 b0.val b1.val b2.val a0.val :=
        hInv4_eq (hMem_Bp₁ b0 hb0).1 (hMem_Bp₁ b1 hb1).1 (hMem_Bp₁ b2 hb2).1 (hMem_A₁ a0 ha0).1
      obtain ⟨e0, he0, hge0⟩ := hEdge1_ex ha0 hb0
      obtain ⟨e1, he1, hge1⟩ := hEdge1_ex ha0 hb1
      obtain ⟨e2, he2, hge2⟩ := hEdge1_ex ha0 hb2
      obtain ⟨j0, hj0, hgj0⟩ := hEdge2_ex ha0 hb0
      obtain ⟨j1, hj1, hgj1⟩ := hEdge2_ex ha0 hb1
      obtain ⟨j2, hj2, hgj2⟩ := hEdge2_ex ha0 hb2
      dsimp only [List.map]
      rw [he0, he1, he2, hj0, hj1, hj2, hRawPar_eq, hInv2]
      have hParFlip := hPar_not_of_sum3
        (kstInvCount4 t₁.1.val t₁.2.1.val t₁.2.2.1.val t₁.2.2.2.val % 2)
        (kstInvCount4 a0.val b0.val b1.val b2.val)
        (kstInvCount4 b0.val b1.val b2.val a0.val)
        (Nat.mod_lt _ (by decide)) hSum3
      refine ⟨?_, ?_⟩
      · intro tp₁ htp₁
        simp only [List.mem_singleton] at htp₁; subst htp₁
        exact ⟨_, List.mem_singleton.mpr rfl,
          by rw [hgj0, hge0], by rw [hgj1, hge1], by rw [hgj2, hge2], hParFlip⟩
      · intro tp₂ htp₂
        simp only [List.mem_singleton] at htp₂; subst htp₂
        exact ⟨_, List.mem_singleton.mpr rfl,
          by rw [hgj0, hge0], by rw [hgj1, hge1], by rw [hgj2, hge2], hParFlip⟩
    · 
      have ha0 : a0 ∈ A₁ := by rw [hA_cases]; simp
      have ha1 : a1 ∈ A₁ := by rw [hA_cases]; simp
      have hb0 : b0 ∈ Bp₁ := by rw [hBp_cases]; simp
      have hb1 : b1 ∈ Bp₁ := by rw [hBp_cases]; simp
      rw [hA_cases] at hPair_A₁
      rw [hBp_cases] at hPair_Bp₁
      have ha01 : a0.val < a1.val := (List.pairwise_cons.mp hPair_A₁).1 a1 (by simp)
      have hb01 : b0.val < b1.val := (List.pairwise_cons.mp hPair_Bp₁).1 b1 (by simp)
      have hSum4 : kstInvCount4 a0.val a1.val b0.val b1.val +
          kstInvCount4 b0.val b1.val a0.val a1.val = 4 :=
        hInvCycle22 ha01 hb01 (hDisj_AB ha0 hb0) (hDisj_AB ha0 hb1) (hDisj_AB ha1 hb0) (hDisj_AB ha1 hb1)
      have hInv2 : kstInvCount4 (φ b0).val (φ b1).val (φ a0).val (φ a1).val =
          kstInvCount4 b0.val b1.val a0.val a1.val :=
        hInv4_eq (hMem_Bp₁ b0 hb0).1 (hMem_Bp₁ b1 hb1).1 (hMem_A₁ a0 ha0).1 (hMem_A₁ a1 ha1).1
      have hModEq : kstInvCount4 b0.val b1.val a0.val a1.val % 2 =
          kstInvCount4 a0.val a1.val b0.val b1.val % 2 := by omega
      obtain ⟨i00, hi00, hgi00⟩ := hEdge1_ex ha0 hb0
      obtain ⟨i01, hi01, hgi01⟩ := hEdge1_ex ha0 hb1
      obtain ⟨i10, hi10, hgi10⟩ := hEdge1_ex ha1 hb0
      obtain ⟨i11, hi11, hgi11⟩ := hEdge1_ex ha1 hb1
      obtain ⟨j00, hj00, hgj00⟩ := hEdge2_ex ha0 hb0
      obtain ⟨j01, hj01, hgj01⟩ := hEdge2_ex ha1 hb0
      obtain ⟨j10, hj10, hgj10⟩ := hEdge2_ex ha0 hb1
      obtain ⟨j11, hj11, hgj11⟩ := hEdge2_ex ha1 hb1
      dsimp only [List.map]
      rw [hi00, hi01, hi10, hi11, hj00, hj01, hj10, hj11, hRawPar_eq, hInv2, hModEq]
      refine ⟨?_, ?_⟩
      · intro tp₁ htp₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htp₁
        rcases htp₁ with rfl | rfl
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
            by rw [hgj00, hgi00], by rw [hgj01, hgi10], by rw [hgj11, hgi11], ?_⟩
          simp
        · exact ⟨_, List.mem_cons_self,
            by rw [hgj00, hgi00], by rw [hgj10, hgi01], by rw [hgj11, hgi11], rfl⟩
      · intro tp₂ htp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htp₂
        rcases htp₂ with rfl | rfl
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
            by rw [hgj00, hgi00], by rw [hgj10, hgi01], by rw [hgj11, hgi11], rfl⟩
        · refine ⟨_, List.mem_cons_self,
            by rw [hgj00, hgi00], by rw [hgj01, hgi10], by rw [hgj11, hgi11], ?_⟩
          simp
    · 
      have ha0 : a0 ∈ A₁ := by rw [hA_cases]; simp
      have ha1 : a1 ∈ A₁ := by rw [hA_cases]; simp
      have ha2 : a2 ∈ A₁ := by rw [hA_cases]; simp
      have hb0 : b0 ∈ Bp₁ := by rw [hBp_cases]; simp
      rw [hA_cases] at hPair_A₁
      have ha01 : a0.val < a1.val := (List.pairwise_cons.mp hPair_A₁).1 a1 (by simp)
      have ha12 : a1.val < a2.val :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hPair_A₁).2).1 a2 (by simp)
      have hSum3 : kstInvCount4 a0.val a1.val a2.val b0.val +
          kstInvCount4 b0.val a0.val a1.val a2.val = 3 := by
        rw [Nat.add_comm]
        exact hInvCycle13 ha01 ha12 (hDisj_AB ha0 hb0).symm (hDisj_AB ha1 hb0).symm (hDisj_AB ha2 hb0).symm
      have hInv2 : kstInvCount4 (φ b0).val (φ a0).val (φ a1).val (φ a2).val =
          kstInvCount4 b0.val a0.val a1.val a2.val :=
        hInv4_eq (hMem_Bp₁ b0 hb0).1 (hMem_A₁ a0 ha0).1 (hMem_A₁ a1 ha1).1 (hMem_A₁ a2 ha2).1
      obtain ⟨e0, he0, hge0⟩ := hEdge1_ex ha0 hb0
      obtain ⟨e1, he1, hge1⟩ := hEdge1_ex ha1 hb0
      obtain ⟨e2, he2, hge2⟩ := hEdge1_ex ha2 hb0
      obtain ⟨j0, hj0, hgj0⟩ := hEdge2_ex ha0 hb0
      obtain ⟨j1, hj1, hgj1⟩ := hEdge2_ex ha1 hb0
      obtain ⟨j2, hj2, hgj2⟩ := hEdge2_ex ha2 hb0
      dsimp only [List.map]
      rw [he0, he1, he2, hj0, hj1, hj2, hRawPar_eq, hInv2]
      have hParFlip := hPar_not_of_sum3
        (kstInvCount4 t₁.1.val t₁.2.1.val t₁.2.2.1.val t₁.2.2.2.val % 2)
        (kstInvCount4 a0.val a1.val a2.val b0.val)
        (kstInvCount4 b0.val a0.val a1.val a2.val)
        (Nat.mod_lt _ (by decide)) hSum3
      refine ⟨?_, ?_⟩
      · intro tp₁ htp₁
        simp only [List.mem_singleton] at htp₁; subst htp₁
        exact ⟨_, List.mem_singleton.mpr rfl,
          by rw [hgj0, hge0], by rw [hgj1, hge1], by rw [hgj2, hge2], hParFlip⟩
      · intro tp₂ htp₂
        simp only [List.mem_singleton] at htp₂; subst htp₂
        exact ⟨_, List.mem_singleton.mpr rfl,
          by rw [hgj0, hge0], by rw [hgj1, hge1], by rw [hgj2, hge2], hParFlip⟩

  
  have hUncutTetSurvives : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
      (z_dflt : Fin (kstNumVerts M u c)),
      let ψ : Fin M.n → Fin (kstNumVerts M u c) :=
        fun v => (kstOrigIdx M u c v).getD z_dflt
      (∀ v : Fin M.n, c < u v →
        kstOrigIdx M u c v = some (ψ v) ∧
        kstVertCarrier M u c (ψ v) = Pi.single v (1 : ℝ)) ∧
      (∀ x y : Fin M.n, c < u x → c < u y → x < y → ψ x < ψ y) ∧
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4 →
        (∀ v ∈ zhTetFinset t, c < u v) →
        kstEmitTets M u c t = [pbtcMapTet ψ t] ∧
        pbtcMapTet ψ t ∈ (kstCutMan M u c).tets) := by
    intro M u c z_dflt ψ
    have hψ_spec : ∀ v : Fin M.n, c < u v →
        ∃ j : Fin (kstOrigVerts M u c).length,
          kstFindFin (kstOrigVerts M u c) v = some j ∧
          (kstOrigVerts M u c)[j.val]'j.isLt = v ∧
          ψ v = ⟨(kstCutEdges M u c).length + j.val, Nat.add_lt_add_left j.isLt _⟩ := by
      intro v hv
      have hmem : v ∈ kstOrigVerts M u c :=
        List.mem_filter.mpr ⟨List.mem_finRange v, @decide_eq_true _ (Classical.propDecidable _) hv⟩
      obtain ⟨j, hj⟩ := (hMem_iff_findFin (hOrigNodup M u c) v).mp hmem
      refine ⟨j, hj, (hFindFin_eq_some_iff (hOrigNodup M u c) v j).mp hj, ?_⟩
      dsimp only [ψ]
      unfold kstOrigIdx
      rw [hj]
      rfl
    have h1 : ∀ v : Fin M.n, c < u v →
        kstOrigIdx M u c v = some (ψ v) ∧
        kstVertCarrier M u c (ψ v) = Pi.single v (1 : ℝ) := by
      intro v hv
      obtain ⟨j, hj, _, hψv⟩ := hψ_spec v hv
      have hOrig : kstOrigIdx M u c v = some (ψ v) := by
        unfold kstOrigIdx; rw [hj, hψv]
      exact ⟨hOrig, (hOrigIdx_not_cut M u c hOrig).2.2⟩
    refine ⟨h1, ?_, ?_⟩
    · intro x y hx hy hxy
      obtain ⟨jx, _, hjx_eq, hψx⟩ := hψ_spec x hx
      obtain ⟨jy, _, hjy_eq, hψy⟩ := hψ_spec y hy
      have hj_lt : jx.val < jy.val := by
        rcases lt_trichotomy jx.val jy.val with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hveq : x = y := by rw [← hjx_eq, ← hjy_eq]; simp only [heq]
          exact ne_of_lt hxy hveq
        · exfalso
          have hyx : y < x := by
            rw [← hjx_eq, ← hjy_eq]
            exact (List.pairwise_iff_getElem.mp (hOrigPairwise M u c)) jy.val jx.val jy.isLt jx.isLt hgt
          exact lt_asymm hxy hyx
      rw [hψx, hψy, Fin.lt_def]
      dsimp only
      omega
    · intro t ht hcard4 hAllGt
      let s := zhTetFinset t
      let A := (List.finRange M.n).filter
        (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _))
      let Bp := (List.finRange M.n).filter
        (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _))
      have hA_nil : A = [] := by
        rw [List.filter_eq_nil_iff]
        intro v _ hdec
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hdec with ⟨hvs, hlt⟩
        linarith [hAllGt v hvs]
      have hBp_nodup : Bp.Nodup := (List.nodup_finRange M.n).filter _
      have hBp_toFinset : Bp.toFinset = s := by
        ext v
        simp only [Bp, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          @decide_eq_true_iff _ (Classical.propDecidable _)]
        exact ⟨fun h => h.1, fun hv => ⟨hv, hAllGt v hv⟩⟩
      have hBp_len : Bp.length = 4 := by
        rw [← List.toFinset_card_of_nodup hBp_nodup, hBp_toFinset]
        exact hcard4
      rcases hBp_eq : Bp with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
      all_goals try (rw [hBp_eq] at hBp_len; simp at hBp_len)
      have hEmit : kstEmitTets M u c t = [pbtcMapTet ψ t] := by
        unfold kstEmitTets
        dsimp only
        rw [show List.filter (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _))
              (List.finRange M.n) = [] from hA_nil,
            show List.filter (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _))
              (List.finRange M.n) = [v0, v1, v2, v3] from hBp_eq]
        dsimp only
        rw [(h1 t.1 (hAllGt t.1 (by simp [zhTetFinset]))).1,
            (h1 t.2.1 (hAllGt t.2.1 (by simp [zhTetFinset]))).1,
            (h1 t.2.2.1 (hAllGt t.2.2.1 (by simp [zhTetFinset]))).1,
            (h1 t.2.2.2 (hAllGt t.2.2.2 (by simp [zhTetFinset]))).1]
        rfl
      refine ⟨hEmit, ?_⟩
      exact List.mem_flatMap.mpr ⟨t, ht, by rw [hEmit]; exact List.mem_singleton.mpr rfl⟩

  have hEmitSecTris_has_AB : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ)
      {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n}
      {tp : (Fin (kstCutEdges M u c).length × Fin (kstCutEdges M u c).length ×
             Fin (kstCutEdges M u c).length) × Bool},
      tp ∈ pfgsEmitSecTris M u c t →
      (∃ a ∈ zhTetFinset t, u a < c) ∧ (∃ b ∈ zhTetFinset t, c < u b) := by
    intro M u c t tp htp
    unfold pfgsEmitSecTris at htp
    dsimp only at htp
    split at htp
    · rename_i a0 a1 a2 b hA hBp
      have ha : a0 ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _)) := by
        rw [hA]; simp
      have hb : b ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
        rw [hBp]; simp
      exact ⟨⟨a0, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha).2)⟩,
             ⟨b, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb).2)⟩⟩
    · rename_i a b0 b1 b2 hA hBp
      have ha : a ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _)) := by
        rw [hA]; simp
      have hb : b0 ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
        rw [hBp]; simp
      exact ⟨⟨a, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha).2)⟩,
             ⟨b0, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb).2)⟩⟩
    · rename_i a0 a1 b0 b1 hA hBp
      have ha : a0 ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _)) := by
        rw [hA]; simp
      have hb : b0 ∈ (List.finRange M.n).filter
          (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)) := by
        rw [hBp]; simp
      exact ⟨⟨a0, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha).2)⟩,
             ⟨b0, (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb).2)⟩⟩
    · simp at htp

  
  rcases hValid with ⟨hFC1_Kf, hFC1_Nraw, hLt_ing_inb, hLt_inb_outb, hLt_outb_outg,
    hGap_in, hGap_out, hNoSpan, hBdryLow,
    _, _, _,
    hCut_ing, hCut_inb, hCut_outb, hCut_outg,
    hCut_Nraw_pack,
    hInj_raw, _, hBdryUnion, _, hEval_Bin, hEval_Bout, _⟩

  have hBdryKf_lt : ∀ f_M : Finset (Fin K_f.n), K_f.isBdryFace f_M →
      ∀ v ∈ f_M, u_f v < c_in_g := by
    intro f_M ⟨_, hlen⟩ v hv
    cases hL : K_f.tets.filter (fun t => decide (f_M ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen
    | cons t _ =>
      have ht_filt : t ∈ K_f.tets.filter (fun t => decide (f_M ⊆ zhTetFinset t)) := by simp [hL]
      rcases List.mem_filter.mp ht_filt with ⟨ht, hsub_dec⟩
      have hsub : f_M ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
      exact hBdryLow f_M ⟨by assumption, hlen⟩ t ht ⟨v, hv, hsub hv⟩ v (hsub hv)

  have hInOrigIn_inj : Function.Injective inOrigIn := by
    intro j1 j2 h
    have hv := congrArg Fin.val h
    dsimp [inOrigIn, pfgsInOrigIn] at hv
    exact Fin.ext hv

  have hInGuardIn_inj : Function.Injective inGuardIn := by
    intro e1 e2 h
    have hv := congrArg Fin.val h
    dsimp [inGuardIn, pfgsInGuardIn] at hv
    exact Fin.ext (by omega)

  have hInNpos_inj : Function.Injective ι_N := by
    intro u1 u2 h
    have hv := congrArg Fin.val h
    dsimp [ι_N, pfgsInNpos] at hv
    exact Fin.ext (by omega)

  have hInGuardOut_inj : Function.Injective inGuardOut := by
    intro e1 e2 h
    have hv := congrArg Fin.val h
    dsimp [inGuardOut, pfgsInGuardOut] at hv
    exact Fin.ext (by omega)

  have hInOrigOut_inj : Function.Injective inOrigOut := by
    intro j1 j2 h
    have hv := congrArg Fin.val h
    dsimp [inOrigOut, pfgsInOrigOut] at hv
    exact Fin.ext (by omega)

  have hDisj_GuardIn_Npos : ∀ (e : Fin (kstCutEdges K_f u_f c_in_b).length) (u : Fin N_pos.n),
      inGuardIn e ≠ ι_N u := by
    intro e u h
    have hv := congrArg Fin.val h
    have he := e.isLt
    dsimp [inGuardIn, pfgsInGuardIn, ι_N, pfgsInNpos] at hv
    omega

  have hDisj_GuardOut_Npos : ∀ (e : Fin (kstCutEdges K_f u_f c_out_b).length) (u : Fin N_pos.n),
      inGuardOut e ≠ ι_N u := by
    intro e u h
    have hv := congrArg Fin.val h
    have hu := u.isLt
    dsimp [inGuardOut, pfgsInGuardOut, ι_N, pfgsInNpos] at hv
    omega

  
  
  
  have hCollarBoth :
      PFGSFCollarData K_f N_raw N_pos u_f c_in_b π_raw π_pos
        (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
        inGuardIn ι_N true B_in_raw ∧
      PFGSFCollarData K_f N_raw N_pos u_f c_out_b π_raw π_pos
        (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
        inGuardOut ι_N false B_out_raw := by
    clear π₁_f
    rcases hCut_Nraw_pack with ⟨hCut_Nraw, hN, hπ_raw_single⟩
    subst hN
    let M_inb := kstCutMan K_f u_f c_in_b
    let π_inb := kstIotaCarr K_f u_f c_in_b
    let u_inb : Fin M_inb.n → ℝ := fun z => pecsLinEval u_f (π_inb (Pi.single z 1))
    let N_r := kstCutMan M_inb (-u_inb) (-c_out_b)
    let π_Nraw := kstIotaCarr M_inb (-u_inb) (-c_out_b)

    have hπ_raw_vert : ∀ r : Fin N_r.n,
        π_raw (Pi.single r 1) = π_inb (kstVertCarrier M_inb (-u_inb) (-c_out_b) r) := by
      intro r
      have hr := hπ_raw_single r
      change π_raw (Pi.single r 1) =
        π_inb (kstIotaCarr M_inb (-u_inb) (-c_out_b) (Pi.single r 1)) at hr
      rwa [hKstIota_single M_inb (-u_inb) (-c_out_b) r] at hr

    have hSingle_Nraw_carr : ∀ r : Fin N_r.n, Pi.single r (1 : ℝ) ∈ N_r.carrier := by
      intro r
      obtain ⟨t_r, ht_r, hr_t⟩ := hFC1_Nraw.2.2.2.1 r
      have hw := hSingle_mem hr_t
      exact ⟨t_r, ht_r, hw.1, hw.2.1, hw.2.2⟩

    have hAnchorVert_unique : ∀ (r : Fin N_r.n) (target : Fin K_f.n → ℝ),
        π_raw (Pi.single r 1) = target →
        pfgsAnchorVert π_raw target = some r := by
      intro r target hEq
      unfold pfgsAnchorVert
      have hSome : ((List.finRange N_r.n).find?
          (fun x : Fin N_r.n => @decide (π_raw (Pi.single x 1) = target) (Classical.propDecidable _))).isSome = true :=
        List.find?_isSome.mpr ⟨r, List.mem_finRange r, @decide_eq_true _ (Classical.propDecidable _) hEq⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hSome
      have hEq' : π_raw (Pi.single r' 1) = target :=
        @of_decide_eq_true _ (Classical.propDecidable _)
          (List.find?_some (p := fun x : Fin N_r.n =>
            @decide (π_raw (Pi.single x 1) = target) (Classical.propDecidable _)) hr')
      have hSingleEq : (Pi.single r' (1 : ℝ) : Fin N_r.n → ℝ) = Pi.single r (1 : ℝ) :=
        hInj_raw (hSingle_Nraw_carr r') (hSingle_Nraw_carr r) (hEq'.trans hEq.symm)
      have hr_mem : r' ∈ ({r} : Finset (Fin N_r.n)) := by
        have hm := hSingle_mem (Finset.mem_singleton_self r)
        rw [← hSingleEq] at hm
        exact hSingle_in_iff hm
      exact hr'.trans (congrArg some (Finset.mem_singleton.mp hr_mem))

    
    have hFaceDich : ∀ F_r : Finset (Fin N_r.n), N_r.isBdryFace F_r →
        (zhSimplexCarrier N_r.n F_r ⊆ B_in_raw ∧ Disjoint (zhSimplexCarrier N_r.n F_r) B_out_raw) ∨
        (zhSimplexCarrier N_r.n F_r ⊆ B_out_raw ∧ Disjoint (zhSimplexCarrier N_r.n F_r) B_in_raw) := by
      intro F_r hF_r
      have hSubBdry : zhSimplexCarrier N_r.n F_r ⊆ B_in_raw ∪ B_out_raw := by
        rw [hBdryUnion]
        intro w hw
        exact ⟨F_r, hF_r, hw⟩
      have hNoBoth : ∀ {w₁ w₂ : Fin N_r.n → ℝ},
          w₁ ∈ zhSimplexCarrier N_r.n F_r → w₁ ∈ B_in_raw →
          w₂ ∈ zhSimplexCarrier N_r.n F_r → w₂ ∈ B_out_raw → False := by
        intro w₁ w₂ hw₁_F hw₁_in hw₂_F hw₂_out
        let m : Fin N_r.n → ℝ := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
        have hm_F : m ∈ zhSimplexCarrier N_r.n F_r := by
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · dsimp [m]; linarith [hw₁_F.1 i, hw₂_F.1 i]
          · simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hw₁_F.2.1, hw₂_F.2.1]
            norm_num
          · simp [m, hw₁_F.2.2 i hi, hw₂_F.2.2 i hi]
        have hm_eval : pecsLinEval u_f (π_raw m) = (1 / 2 : ℝ) * c_in_b + (1 / 2 : ℝ) * c_out_b := by
          dsimp [m]
          rw [map_add, map_smul, map_smul, hLinEval_add, hLinEval_smul, hLinEval_smul,
              hEval_Bin w₁ hw₁_in, hEval_Bout w₂ hw₂_out]
        rcases hSubBdry hm_F with hm_in | hm_out
        · linarith [hEval_Bin m hm_in, hm_eval, hLt_inb_outb]
        · linarith [hEval_Bout m hm_out, hm_eval, hLt_inb_outb]
      by_cases hExIn : ∃ w₁ ∈ zhSimplexCarrier N_r.n F_r, w₁ ∈ B_in_raw
      · obtain ⟨w₁, hw₁_F, hw₁_in⟩ := hExIn
        refine Or.inl ⟨fun w hw => ?_, Set.disjoint_left.mpr fun w hw_F hw_out =>
          hNoBoth hw₁_F hw₁_in hw_F hw_out⟩
        rcases hSubBdry hw with h_in | h_out
        · exact h_in
        · exact False.elim (hNoBoth hw₁_F hw₁_in hw h_out)
      · refine Or.inr ⟨fun w hw => ?_, Set.disjoint_left.mpr fun w hw_F hw_in =>
          hExIn ⟨w, hw_F, hw_in⟩⟩
        rcases hSubBdry hw with h_in | h_out
        · exact False.elim (hExIn ⟨w, hw, h_in⟩)
        · exact h_out

    
    have hz_dflt_ex : Nonempty (Fin M_inb.n) := by
      cases hT : M_inb.tets with
      | nil => exact absurd hT hCut_inb.1.1
      | cons t₀ _ => exact ⟨t₀.1⟩
    let z_dflt : Fin M_inb.n := Classical.choice hz_dflt_ex
    let φ_inb : Fin K_f.n → Fin M_inb.n :=
      fun v => (kstOrigIdx K_f u_f c_in_b v).getD z_dflt
    obtain ⟨hφ_inb_spec, hφ_inb_mono, hφ_inb_tet⟩ := hUncutTetSurvives K_f u_f c_in_b z_dflt

    
    have hCollarIn : PFGSFCollarData K_f N_r N_pos u_f c_in_b π_raw π_pos
        (kstCutEdges K_f u_f c_in_b) rfl (pfgsSecTris K_f u_f c_in_b)
        inGuardIn ι_N true B_in_raw := by
      have hr_dflt_ex : Nonempty (Fin N_r.n) := by
        cases hT : N_r.tets with
        | nil => exact absurd hT hFC1_Nraw.1
        | cons t₀ _ => exact ⟨t₀.1⟩
      let r_dflt : Fin N_r.n := Classical.choice hr_dflt_ex
      let ψ_raw : Fin M_inb.n → Fin N_r.n :=
        fun z => (kstOrigIdx M_inb (-u_inb) (-c_out_b) z).getD r_dflt
      obtain ⟨hψ_spec, hψ_mono, hψ_tet⟩ := hUncutTetSurvives M_inb (-u_inb) (-c_out_b) r_dflt

      let E_in := (kstCutEdges K_f u_f c_in_b).length
      let z_in : Fin E_in → Fin M_inb.n :=
        fun e => ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩
      let r_in : Fin E_in → Fin N_r.n := fun e => ψ_raw (z_in e)

      have hz_in_eval : ∀ e : Fin E_in, u_inb (z_in e) = c_in_b := by
        intro e
        dsimp [u_inb, π_inb]
        rw [hKstIota_single K_f u_f c_in_b (z_in e)]
        exact hCutVert_eval K_f u_f c_in_b (z_in e) (decide_eq_true e.isLt)

      have hz_in_lt : ∀ e : Fin E_in, -c_out_b < (-u_inb) (z_in e) := by
        intro e
        simp only [Pi.neg_apply, neg_lt_neg_iff, hz_in_eval e]
        exact hLt_inb_outb

      have hr_in_inj : Function.Injective r_in := by
        intro e1 e2 heq
        rcases lt_trichotomy e1 e2 with hlt | rfl | hgt
        · have h12 : z_in e1 < z_in e2 := hlt
          exact absurd heq (ne_of_lt (hψ_mono (z_in e1) (z_in e2) (hz_in_lt e1) (hz_in_lt e2) h12))
        · rfl
        · have h21 : z_in e2 < z_in e1 := hgt
          exact absurd heq (ne_of_gt (hψ_mono (z_in e2) (z_in e1) (hz_in_lt e2) (hz_in_lt e1) h21))

      have hr_in_carr : ∀ e : Fin E_in,
          π_raw (Pi.single (r_in e) 1) =
            pfgsEdgeCutVec u_f c_in_b ((kstCutEdges K_f u_f c_in_b)[e.val]'e.isLt) := by
        intro e
        rw [hπ_raw_vert (r_in e), (hψ_spec (z_in e) (hz_in_lt e)).2,
            hKstIota_single K_f u_f c_in_b (z_in e)]
        unfold kstVertCarrier pfgsEdgeCutVec
        dsimp only [z_in]
        rw [dif_pos e.isLt]

      
      have hMinbTet_below_out : ∀ t' ∈ M_inb.tets,
          (∃ z₀ ∈ zhTetFinset t', kstIsCut K_f u_f c_in_b z₀ = true) →
          ∀ z ∈ zhTetFinset t', -c_out_b < (-u_inb) z := by
        intro t' ht' ⟨z₀, hz₀_in, hz₀_cut⟩
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        have hHasA : ∃ v₁ ∈ zhTetFinset t, u_f v₁ < c_in_b := by
          by_contra hNoA
          have hAllGt : ∀ v ∈ zhTetFinset t, c_in_b < u_f v := by
            intro v hv
            rcases hGap_in v with hlt | hgt
            · exact absurd ⟨v, hv, lt_trans hlt hLt_ing_inb⟩ hNoA
            · exact hgt
          have hEmit := (hφ_inb_tet t ht (hFC1_Kf.2.2.1 t ht) hAllGt).1
          have ht'_eq : t' = pbtcMapTet φ_inb t := List.mem_singleton.mp (hEmit ▸ ht'_em)
          subst ht'_eq
          rw [hTetFinset_map, Finset.mem_image] at hz₀_in
          rcases hz₀_in with ⟨v, hv_t, rfl⟩
          have hNotCut := (hOrigIdx_not_cut K_f u_f c_in_b (hφ_inb_spec v (hAllGt v hv_t)).1).1
          exact Bool.false_ne_true (hNotCut.symm.trans hz₀_cut)
        have hAllLtOut : ∀ v ∈ zhTetFinset t, u_f v < c_out_b := by
          intro v hv
          rcases hGap_out v with hlt | hgt
          · exact hlt
          · exact False.elim (hNoSpan t ht ⟨hHasA, ⟨v, hv, lt_trans hLt_outb_outg hgt⟩⟩)
        intro z hz
        simp only [Pi.neg_apply, neg_lt_neg_iff]
        rcases (hEmitTet_orig_and_dich K_f u_f c_in_b ht'_em).2 z hz with hCut | ⟨v, hv_t, _, hCarr⟩
        · dsimp [u_inb, π_inb]
          rw [hKstIota_single K_f u_f c_in_b z, hCutVert_eval K_f u_f c_in_b z hCut]
          exact hLt_inb_outb
        · dsimp [u_inb, π_inb]
          rw [hKstIota_single K_f u_f c_in_b z, hCarr, hLinEval_single]
          exact hAllLtOut v hv_t

      
      have hSecFwd_in : ∀ tp ∈ pfgsSecTris K_f u_f c_in_b,
          let r₀ := r_in tp.1.1
          let r₁ := r_in tp.1.2.1
          let r₂ := r_in tp.1.2.2
          N_r.isBdryFace ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ∧
          zhSimplexCarrier N_r.n ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ⊆ B_in_raw ∧
          ∃ t_r ∈ N_r.tets,
            if tp.2 then zhTetHasOrientedFace t_r r₀ r₂ r₁ = true
            else zhTetHasOrientedFace t_r r₀ r₁ r₂ = true := by
        intro tp htp
        let z₀ := z_in tp.1.1
        let z₁ := z_in tp.1.2.1
        let z₂ := z_in tp.1.2.2
        let r₀ := r_in tp.1.1
        let r₁ := r_in tp.1.2.1
        let r₂ := r_in tp.1.2.2
        obtain ⟨hfM_bdry, t', ht', hfM_sub, ht'_ori⟩ :=
          hSecTriToBdryAndTet K_f u_f c_in_b hCut_inb tp htp
        change M_inb.isBdryFace {z₀, z₁, z₂} at hfM_bdry
        change ({z₀, z₁, z₂} : Finset (Fin M_inb.n)) ⊆ zhTetFinset t' at hfM_sub
        have ht'_below : ∀ z ∈ zhTetFinset t', -c_out_b < (-u_inb) z :=
          hMinbTet_below_out t' ht' ⟨z₀, hfM_sub (by simp), decide_eq_true tp.1.1.isLt⟩
        have hfM_below : ∀ z ∈ ({z₀, z₁, z₂} : Finset (Fin M_inb.n)), -c_out_b < (-u_inb) z :=
          fun z hz => ht'_below z (hfM_sub hz)
        obtain ⟨F'_r, hF'r_bdry, _, hF'r_carr⟩ :=
          hCut_Nraw.2.2.2.2.2.2.2.2.2.2.2.2.1 {z₀, z₁, z₂} hfM_bdry hfM_below
        have hMemF' : ∀ e ∈ ([tp.1.1, tp.1.2.1, tp.1.2.2] : List (Fin E_in)), r_in e ∈ F'_r := by
          intro e he
          have hz_mem : z_in e ∈ ({z₀, z₁, z₂} : Finset (Fin M_inb.n)) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> simp [z₀, z₁, z₂]
          have hImg : Pi.single (z_in e) (1 : ℝ) ∈ π_Nraw '' zhSimplexCarrier N_r.n F'_r := by
            rw [hF'r_carr]
            exact hSingle_mem hz_mem
          rcases hImg with ⟨w', hw'_F, hw'_eq⟩
          have hw'_carr : w' ∈ N_r.carrier := hBdry_sub_carr N_r ⟨F'_r, hF'r_bdry, hw'_F⟩
          have hr_eq_π : π_Nraw (Pi.single (r_in e) 1) = Pi.single (z_in e) (1 : ℝ) := by
            rw [hKstIota_single M_inb (-u_inb) (-c_out_b) (r_in e)]
            exact (hψ_spec (z_in e) (hz_in_lt e)).2
          have hw'_eq_single : w' = Pi.single (r_in e) (1 : ℝ) :=
            hCut_Nraw.2.1 hw'_carr (hSingle_Nraw_carr (r_in e)) (hw'_eq.trans hr_eq_π.symm)
          rw [hw'_eq_single] at hw'_F
          exact hSingle_in_iff hw'_F
        have hlt_tp := hCut_inb.2.2.2.2.2.1 tp htp
        have hCard3 : ({r₀, r₁, r₂} : Finset (Fin N_r.n)).card = 3 :=
          hDistinct_card3
            (fun h => ne_of_lt hlt_tp.1 (hr_in_inj h))
            (fun h => ne_of_lt (lt_trans hlt_tp.1 hlt_tp.2) (hr_in_inj h))
            (fun h => ne_of_lt hlt_tp.2 (hr_in_inj h))
        have hSubF' : ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ⊆ F'_r := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact hMemF' tp.1.1 (by simp)
          · exact hMemF' tp.1.2.1 (by simp)
          · exact hMemF' tp.1.2.2 (by simp)
        have hEqF : ({r₀, r₁, r₂} : Finset (Fin N_r.n)) = F'_r :=
          Finset.eq_of_subset_of_card_le hSubF' (by rw [hF'r_bdry.1, hCard3])
        have hBdry_F : N_r.isBdryFace ({r₀, r₁, r₂} : Finset (Fin N_r.n)) := hEqF ▸ hF'r_bdry
        have hSub_Bin : zhSimplexCarrier N_r.n ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ⊆ B_in_raw := by
          have hw₀_F : Pi.single r₀ (1 : ℝ) ∈ zhSimplexCarrier N_r.n {r₀, r₁, r₂} :=
            hSingle_mem (by simp)
          have hw₀_eval : pecsLinEval u_f (π_raw (Pi.single r₀ 1)) = c_in_b := by
            rw [hr_in_carr tp.1.1]
            let ab := (kstCutEdges K_f u_f c_in_b)[tp.1.1.val]'tp.1.1.isLt
            have hab_mem : ab ∈ kstCutEdges K_f u_f c_in_b := List.getElem_mem tp.1.1.isLt
            unfold kstCutEdges at hab_mem
            have hab_p := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
            exact hLinEval_edgeCut u_f c_in_b ab hab_p.1 hab_p.2.1
          rcases hFaceDich {r₀, r₁, r₂} hBdry_F with ⟨hIn, _⟩ | ⟨hOut, _⟩
          · exact hIn
          · exfalso
            linarith [hEval_Bout _ (hOut hw₀_F), hw₀_eval, hLt_inb_outb]
        have ht_r_mem : pbtcMapTet ψ_raw t' ∈ N_r.tets :=
          (hψ_tet t' ht' (hCut_inb.1.2.2.1 t' ht') ht'_below).2
        have hψ_inj_t' : Set.InjOn ψ_raw (zhTetFinset t' : Set (Fin M_inb.n)) := by
          intro x hx y hy heq
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact absurd heq (ne_of_lt (hψ_mono x y (ht'_below x hx) (ht'_below y hy) hlt))
          · rfl
          · exact absurd heq (ne_of_gt (hψ_mono y x (ht'_below y hy) (ht'_below x hx) hgt))
        refine ⟨hBdry_F, hSub_Bin, pbtcMapTet ψ_raw t', ht_r_mem, ?_⟩
        have hz0_t' : z₀ ∈ zhTetFinset t' := hfM_sub (by simp)
        have hz1_t' : z₁ ∈ zhTetFinset t' := hfM_sub (by simp)
        have hz2_t' : z₂ ∈ zhTetFinset t' := hfM_sub (by simp)
        cases hpar : tp.2
        · simp only [Bool.false_eq_true, ↓reduceIte, hpar] at ht'_ori ⊢
          exact (hOri_map_injOn ψ_raw t' z₀ z₁ z₂ hψ_inj_t' hz0_t' hz1_t' hz2_t').trans ht'_ori
        · simp only [↓reduceIte, hpar] at ht'_ori ⊢
          exact (hOri_map_injOn ψ_raw t' z₀ z₂ z₁ hψ_inj_t' hz0_t' hz2_t' hz1_t').trans ht'_ori

      refine ⟨hInGuardIn_inj, hInNpos_inj, hDisj_GuardIn_Npos,
        hCut_inb.2.2.2.2.2.1,
        hCut_inb.2.2.2.2.2.2.1,
        hCut_inb.2.2.2.2.2.2.2.1,
        hCut_inb.2.2.2.2.2.2.2.2.1,
        hCut_inb.2.2.2.2.2.2.2.2.2.1,
        hCut_inb.2.2.2.2.2.2.2.2.2.2.1,
        hBdryUnion ▸ Set.subset_union_left,
        fun F_r hF_r => (hFaceDich F_r hF_r).imp (fun h => h.1) (fun h => h.2),
        ⟨r_in, hr_in_inj, ?_, ?_, ?_⟩⟩
      · intro e
        obtain ⟨tp, htp, he_tp⟩ := hCut_inb.2.2.2.2.2.2.2.1 e
        have hSub_tp := (hSecFwd_in tp htp).2.1
        have hr_in_tp : r_in e ∈ ({r_in tp.1.1, r_in tp.1.2.1, r_in tp.1.2.2} : Finset (Fin N_r.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_tp ⊢
          rcases he_tp with rfl | rfl | rfl <;> simp
        exact ⟨hAnchorVert_unique (r_in e) _ (hr_in_carr e),
               hr_in_carr e,
               hSub_tp (hSingle_mem hr_in_tp)⟩
      · intro tp htp
        simpa using hSecFwd_in tp htp
      · intro F_r hF_r hSub_Bin
        rcases hCut_Nraw.2.2.2.2.2.2.2.2.2.2.2.1 F_r hF_r with hAllCut | ⟨_, f_M, hf_M, hf_M_lt, hCarrEq⟩
        · exfalso
          obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [hF_r.1]; decide)
          have hCut_eval := hCutVert_eval M_inb (-u_inb) (-c_out_b) r₀ (hAllCut r₀ hr₀)
          rw [hLinEval_neg] at hCut_eval
          have hEval_u_inb : pecsLinEval u_inb (kstVertCarrier M_inb (-u_inb) (-c_out_b) r₀) = c_out_b := by
            linarith
          have hEval_uf : pecsLinEval u_f (π_raw (Pi.single r₀ 1)) = c_out_b := by
            rw [hπ_raw_vert r₀, ← hLinEval_comp π_inb u_f]
            exact hEval_u_inb
          have hr₀_Bin : Pi.single r₀ (1 : ℝ) ∈ B_in_raw := hSub_Bin (hSingle_mem hr₀)
          linarith [hEval_Bin _ hr₀_Bin, hEval_uf, hLt_inb_outb]
        · have hfM_cut : ∀ z ∈ f_M, kstIsCut K_f u_f c_in_b z = true := by
            rcases hCut_inb.2.2.2.2.2.2.2.2.2.2.2.1 f_M hf_M with hAllTrue | ⟨_, f_K, hf_K, hGt, _⟩
            · exact hAllTrue
            · exfalso
              obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hf_K.1]; decide)
              linarith [hBdryKf_lt f_K hf_K v hv, hGt v hv, hLt_ing_inb]
          obtain ⟨tp, htp, hfM_eq, _⟩ :=
            (hCut_inb.2.2.2.2.2.2.2.2.2.2.2.2.2 f_M).mp ⟨hf_M, hfM_cut⟩
          refine ⟨tp, htp, ?_⟩
          have hMemFr : ∀ e ∈ ([tp.1.1, tp.1.2.1, tp.1.2.2] : List (Fin E_in)), r_in e ∈ F_r := by
            intro e he
            have hz_mem : z_in e ∈ f_M := by
              rw [hfM_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl <;> simp [z_in]
            have hImg : Pi.single (z_in e) (1 : ℝ) ∈ π_Nraw '' zhSimplexCarrier N_r.n F_r := by
              rw [hCarrEq]
              exact hSingle_mem hz_mem
            rcases hImg with ⟨w', hw'_F, hw'_eq⟩
            have hw'_carr : w' ∈ N_r.carrier := hBdry_sub_carr N_r ⟨F_r, hF_r, hw'_F⟩
            have hr_eq_π : π_Nraw (Pi.single (r_in e) 1) = Pi.single (z_in e) (1 : ℝ) := by
              rw [hKstIota_single M_inb (-u_inb) (-c_out_b) (r_in e)]
              exact (hψ_spec (z_in e) (hz_in_lt e)).2
            have hw'_eq_single : w' = Pi.single (r_in e) (1 : ℝ) :=
              hCut_Nraw.2.1 hw'_carr (hSingle_Nraw_carr (r_in e)) (hw'_eq.trans hr_eq_π.symm)
            rw [hw'_eq_single] at hw'_F
            exact hSingle_in_iff hw'_F
          have hlt_tp := hCut_inb.2.2.2.2.2.1 tp htp
          have hCard3 : ({r_in tp.1.1, r_in tp.1.2.1, r_in tp.1.2.2} : Finset (Fin N_r.n)).card = 3 :=
            hDistinct_card3
              (fun h => ne_of_lt hlt_tp.1 (hr_in_inj h))
              (fun h => ne_of_lt (lt_trans hlt_tp.1 hlt_tp.2) (hr_in_inj h))
              (fun h => ne_of_lt hlt_tp.2 (hr_in_inj h))
          have hSubFr : ({r_in tp.1.1, r_in tp.1.2.1, r_in tp.1.2.2} : Finset (Fin N_r.n)) ⊆ F_r := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact hMemFr tp.1.1 (by simp)
            · exact hMemFr tp.1.2.1 (by simp)
            · exact hMemFr tp.1.2.2 (by simp)
          exact (Finset.eq_of_subset_of_card_le hSubFr (by rw [hF_r.1, hCard3])).symm

    
    have hCollarOut : PFGSFCollarData K_f N_r N_pos u_f c_out_b π_raw π_pos
        (kstCutEdges K_f u_f c_out_b) rfl (pfgsSecTris K_f u_f c_out_b)
        inGuardOut ι_N false B_out_raw := by
      
      have hTetAboveInb_of_Outb : ∀ t ∈ K_f.tets,
          (∃ v₂ ∈ zhTetFinset t, c_out_b < u_f v₂) →
          (∀ v ∈ zhTetFinset t, c_in_b < u_f v) ∧
          kstEmitTets K_f u_f c_in_b t = [pbtcMapTet φ_inb t] ∧
          pbtcMapTet φ_inb t ∈ M_inb.tets := by
        intro t ht ⟨v₂, hv₂_t, hv₂_gt⟩
        have hAllGt : ∀ v ∈ zhTetFinset t, c_in_b < u_f v := by
          intro v hv
          rcases hGap_in v with hlt | hgt
          · exact False.elim (hNoSpan t ht ⟨⟨v, hv, lt_trans hlt hLt_ing_inb⟩, ⟨v₂, hv₂_t, hv₂_gt⟩⟩)
          · exact hgt
        exact ⟨hAllGt, hφ_inb_tet t ht (hFC1_Kf.2.2.1 t ht) hAllGt⟩

      have hu_inb_φ : ∀ v : Fin K_f.n, c_in_b < u_f v → u_inb (φ_inb v) = u_f v := by
        intro v hv
        dsimp [u_inb, π_inb]
        rw [hKstIota_single K_f u_f c_in_b (φ_inb v), (hφ_inb_spec v hv).2, hLinEval_single]

      let cutOut := kstCutEdges K_f u_f c_out_b
      let cutNraw := kstCutEdges M_inb (-u_inb) (-c_out_b)
      let E_out := cutOut.length

      
      have hCutOut_to_Nraw : ∀ e : Fin E_out,
          let ab := cutOut[e.val]'e.isLt
          c_in_b < u_f ab.1 ∧ c_in_b < u_f ab.2 ∧
          u_f ab.1 < c_out_b ∧ c_out_b < u_f ab.2 ∧
          (φ_inb ab.2, φ_inb ab.1) ∈ cutNraw := by
        intro e
        let ab := cutOut[e.val]'e.isLt
        have hab_mem : ab ∈ cutOut := List.getElem_mem e.isLt
        dsimp only [cutOut] at hab_mem
        unfold kstCutEdges at hab_mem
        rcases @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2 with
          ⟨ha_lt, hb_gt, ⟨t, ht, ha_t, hb_t⟩⟩
        obtain ⟨hAllGt, _, ht_inb⟩ := hTetAboveInb_of_Outb t ht ⟨ab.2, hb_t, hb_gt⟩
        have ha_inb : c_in_b < u_f ab.1 := hAllGt ab.1 ha_t
        have hb_inb : c_in_b < u_f ab.2 := hAllGt ab.2 hb_t
        refine ⟨ha_inb, hb_inb, ha_lt, hb_gt, ?_⟩
        dsimp only [cutNraw]
        unfold kstCutEdges
        rw [List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨φ_inb ab.2, List.mem_finRange _,
          List.mem_map.mpr ⟨φ_inb ab.1, List.mem_finRange _, rfl⟩⟩,
          @decide_eq_true _ (Classical.propDecidable _) ⟨?_, ?_, ?_⟩⟩
        · dsimp only
          simp only [Pi.neg_apply, neg_lt_neg_iff]
          rw [hu_inb_φ ab.2 hb_inb]
          exact hb_gt
        · dsimp only
          simp only [Pi.neg_apply, neg_lt_neg_iff]
          rw [hu_inb_φ ab.1 ha_inb]
          exact ha_lt
        · exact ⟨pbtcMapTet φ_inb t, ht_inb,
            by dsimp only; rw [hTetFinset_map]; exact Finset.mem_image_of_mem φ_inb hb_t,
            by dsimp only; rw [hTetFinset_map]; exact Finset.mem_image_of_mem φ_inb ha_t⟩

      have hσ_out_ex : ∀ e : Fin E_out,
          ∃ j : Fin cutNraw.length,
            cutNraw[j.val]'j.isLt =
              (φ_inb (cutOut[e.val]'e.isLt).2, φ_inb (cutOut[e.val]'e.isLt).1) := by
        intro e
        have hm := (hCutOut_to_Nraw e).2.2.2.2
        obtain ⟨j, hj⟩ := (hMem_iff_findFin (hCutNodup M_inb (-u_inb) (-c_out_b)) _).mp hm
        exact ⟨j, (hFindFin_eq_some_iff (hCutNodup M_inb (-u_inb) (-c_out_b)) _ j).mp hj⟩

      let σ_out : Fin E_out → Fin cutNraw.length := fun e => Classical.choose (hσ_out_ex e)
      have hσ_out_eq : ∀ e : Fin E_out,
          cutNraw[(σ_out e).val]'(σ_out e).isLt =
            (φ_inb (cutOut[e.val]'e.isLt).2, φ_inb (cutOut[e.val]'e.isLt).1) :=
        fun e => Classical.choose_spec (hσ_out_ex e)

      let r_out : Fin E_out → Fin N_r.n :=
        fun e => ⟨(σ_out e).val, Nat.lt_of_lt_of_le (σ_out e).isLt (Nat.le_add_right _ _)⟩

      have hφ_inb_inj_above : ∀ {x y : Fin K_f.n},
          c_in_b < u_f x → c_in_b < u_f y → φ_inb x = φ_inb y → x = y := by
        intro x y hx hy heq
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hφ_inb_mono x y hx hy hlt))
        · rfl
        · exact absurd heq (ne_of_gt (hφ_inb_mono y x hy hx hgt))

      have hr_out_inj : Function.Injective r_out := by
        intro e1 e2 heq
        have hval : (r_out e1).val = (r_out e2).val := congrArg Fin.val heq
        have hσ_eq : σ_out e1 = σ_out e2 := Fin.ext hval
        have hpair : (φ_inb (cutOut[e1.val]'e1.isLt).2, φ_inb (cutOut[e1.val]'e1.isLt).1) =
            (φ_inb (cutOut[e2.val]'e2.isLt).2, φ_inb (cutOut[e2.val]'e2.isLt).1) := by
          rw [← hσ_out_eq e1, ← hσ_out_eq e2, hσ_eq]
        obtain ⟨ha1, hb1, _, _, _⟩ := hCutOut_to_Nraw e1
        obtain ⟨ha2, hb2, _, _, _⟩ := hCutOut_to_Nraw e2
        have hb_eq := hφ_inb_inj_above hb1 hb2 (Prod.mk.inj hpair).1
        have ha_eq := hφ_inb_inj_above ha1 ha2 (Prod.mk.inj hpair).2
        have hab_eq : cutOut[e1.val]'e1.isLt = cutOut[e2.val]'e2.isLt := Prod.ext ha_eq hb_eq
        exact Fin.ext (((hCutNodup K_f u_f c_out_b).getElem_inj_iff).mp hab_eq)

      have hr_out_carr : ∀ e : Fin E_out,
          π_raw (Pi.single (r_out e) 1) =
            pfgsEdgeCutVec u_f c_out_b (cutOut[e.val]'e.isLt) := by
        intro e
        obtain ⟨ha_inb, hb_inb, ha_lt, hb_gt, _⟩ := hCutOut_to_Nraw e
        let ab := cutOut[e.val]'e.isLt
        have hden : u_f ab.2 - u_f ab.1 ≠ 0 := by linarith
        have hden' : -u_f ab.1 + u_f ab.2 ≠ 0 := by linarith
        rw [hπ_raw_vert (r_out e)]
        unfold kstVertCarrier pfgsEdgeCutVec
        dsimp only [r_out]
        rw [dif_pos (σ_out e).isLt]
        have hget : (kstCutEdges M_inb (-u_inb) (-c_out_b))[(σ_out e).val]'(σ_out e).isLt =
            (φ_inb ab.2, φ_inb ab.1) := hσ_out_eq e
        simp only [hget, Pi.neg_apply, hu_inb_φ ab.1 ha_inb, hu_inb_φ ab.2 hb_inb]
        rw [map_add, map_smul, map_smul]
        have hπ_b : π_inb (Pi.single (φ_inb ab.2) 1) = Pi.single ab.2 (1 : ℝ) := by
          dsimp [π_inb]
          rw [hKstIota_single K_f u_f c_in_b (φ_inb ab.2)]
          exact (hφ_inb_spec ab.2 hb_inb).2
        have hπ_a : π_inb (Pi.single (φ_inb ab.1) 1) = Pi.single ab.1 (1 : ℝ) := by
          dsimp [π_inb]
          rw [hKstIota_single K_f u_f c_in_b (φ_inb ab.1)]
          exact (hφ_inb_spec ab.1 ha_inb).2
        rw [hπ_b, hπ_a]
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hc1 : (-u_f ab.1 - -c_out_b) / (-u_f ab.1 - -u_f ab.2) =
            (c_out_b - u_f ab.1) / (u_f ab.2 - u_f ab.1) := by field_simp [hden, hden']; ring
        have hc2 : (-c_out_b - -u_f ab.2) / (-u_f ab.1 - -u_f ab.2) =
            (u_f ab.2 - c_out_b) / (u_f ab.2 - u_f ab.1) := by field_simp [hden, hden']; ring
        rw [hc1, hc2]
        ring

      
      have hSecFwd_out : ∀ tp₁ ∈ pfgsSecTris K_f u_f c_out_b,
          let r₀ := r_out tp₁.1.1
          let r₁ := r_out tp₁.1.2.1
          let r₂ := r_out tp₁.1.2.2
          N_r.isBdryFace ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ∧
          zhSimplexCarrier N_r.n ({r₀, r₁, r₂} : Finset (Fin N_r.n)) ⊆ B_out_raw ∧
          ∃ t_r ∈ N_r.tets,
            if (!tp₁.2) then zhTetHasOrientedFace t_r r₀ r₂ r₁ = true
            else zhTetHasOrientedFace t_r r₀ r₁ r₂ = true := by
        intro tp₁ htp₁
        rcases List.mem_flatMap.mp htp₁ with ⟨t₁, ht₁, htp₁_em⟩
        obtain ⟨_, hex_b⟩ := hEmitSecTris_has_AB K_f u_f c_out_b htp₁_em
        obtain ⟨hAllGt, _, ht₂_mem⟩ := hTetAboveInb_of_Outb t₁ ht₁ hex_b
        have hMono_t₁ : ∀ x ∈ zhTetFinset t₁, ∀ y ∈ zhTetFinset t₁, x < y → φ_inb x < φ_inb y :=
          fun x hx y hy hxy => hφ_inb_mono x y (hAllGt x hx) (hAllGt y hy) hxy
        have hSwap_t₁ : ∀ v ∈ zhTetFinset t₁,
            (u_f v < c_out_b ↔ -c_out_b < (-u_inb) (φ_inb v)) ∧
            (c_out_b < u_f v ↔ (-u_inb) (φ_inb v) < -c_out_b) := by
          intro v hv
          simp [Pi.neg_apply, neg_lt_neg_iff, hu_inb_φ v (hAllGt v hv)]
        obtain ⟨tp₂, htp₂_em, heq0, heq1, heq2, hpar2⟩ :=
          (hDualEmitSecTris K_f M_inb u_f c_out_b (-u_inb) (-c_out_b) t₁ φ_inb
            ht₁ ht₂_mem hMono_t₁ hSwap_t₁).1 tp₁ htp₁_em
        have htp₂ : tp₂ ∈ pfgsSecTris M_inb (-u_inb) (-c_out_b) :=
          List.mem_flatMap.mpr ⟨pbtcMapTet φ_inb t₁, ht₂_mem, htp₂_em⟩
        have hIdxEq : ∀ {j : Fin cutNraw.length} {e : Fin E_out},
            cutNraw[j.val]'j.isLt =
              (φ_inb (cutOut[e.val]'e.isLt).2, φ_inb (cutOut[e.val]'e.isLt).1) →
            (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ : Fin N_r.n) = r_out e := by
          intro j e hj
          have hv : j.val = (σ_out e).val :=
            ((hCutNodup M_inb (-u_inb) (-c_out_b)).getElem_inj_iff).mp (hj.trans (hσ_out_eq e).symm)
          exact Fin.ext hv
        have hr0_eq := hIdxEq heq0
        have hr1_eq := hIdxEq heq1
        have hr2_eq := hIdxEq heq2
        obtain ⟨hBdry2, t_r, ht_r, _, hOri2⟩ :=
          hSecTriToBdryAndTet M_inb (-u_inb) (-c_out_b) hCut_Nraw tp₂ htp₂
        rw [hr0_eq, hr1_eq, hr2_eq] at hBdry2 hOri2
        rw [hpar2] at hOri2
        have hSub_Bout : zhSimplexCarrier N_r.n
            ({r_out tp₁.1.1, r_out tp₁.1.2.1, r_out tp₁.1.2.2} : Finset (Fin N_r.n)) ⊆ B_out_raw := by
          have hw₀_F : Pi.single (r_out tp₁.1.1) (1 : ℝ) ∈
              zhSimplexCarrier N_r.n {r_out tp₁.1.1, r_out tp₁.1.2.1, r_out tp₁.1.2.2} :=
            hSingle_mem (by simp)
          have hw₀_eval : pecsLinEval u_f (π_raw (Pi.single (r_out tp₁.1.1) 1)) = c_out_b := by
            rw [hr_out_carr tp₁.1.1]
            obtain ⟨_, _, ha_lt, hb_gt, _⟩ := hCutOut_to_Nraw tp₁.1.1
            exact hLinEval_edgeCut u_f c_out_b _ ha_lt hb_gt
          rcases hFaceDich _ hBdry2 with ⟨hIn, _⟩ | ⟨hOut, _⟩
          · exfalso
            linarith [hEval_Bin _ (hIn hw₀_F), hw₀_eval, hLt_inb_outb]
          · exact hOut
        exact ⟨hBdry2, hSub_Bout, t_r, ht_r, hOri2⟩

      refine ⟨hInGuardOut_inj, hInNpos_inj, hDisj_GuardOut_Npos,
        hCut_outb.2.2.2.2.2.1,
        hCut_outb.2.2.2.2.2.2.1,
        hCut_outb.2.2.2.2.2.2.2.1,
        hCut_outb.2.2.2.2.2.2.2.2.1,
        hCut_outb.2.2.2.2.2.2.2.2.2.1,
        hCut_outb.2.2.2.2.2.2.2.2.2.2.1,
        hBdryUnion ▸ Set.subset_union_right,
        fun F_r hF_r => (hFaceDich F_r hF_r).symm.imp (fun h => h.1) (fun h => h.2),
        ⟨r_out, hr_out_inj, ?_, ?_, ?_⟩⟩
      · intro e
        obtain ⟨tp₁, htp₁, he_tp₁⟩ := hCut_outb.2.2.2.2.2.2.2.1 e
        have hSub_tp₁ := (hSecFwd_out tp₁ htp₁).2.1
        have hr_in_tp₁ : r_out e ∈
            ({r_out tp₁.1.1, r_out tp₁.1.2.1, r_out tp₁.1.2.2} : Finset (Fin N_r.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_tp₁ ⊢
          rcases he_tp₁ with rfl | rfl | rfl <;> simp
        exact ⟨hAnchorVert_unique (r_out e) _ (hr_out_carr e),
               hr_out_carr e,
               hSub_tp₁ (hSingle_mem hr_in_tp₁)⟩
      · intro tp₁ htp₁
        simpa using hSecFwd_out tp₁ htp₁
      · intro F_r hF_r hSub_Bout
        have hAllCut : ∀ r ∈ F_r, kstIsCut M_inb (-u_inb) (-c_out_b) r = true := by
          rcases hCut_Nraw.2.2.2.2.2.2.2.2.2.2.2.1 F_r hF_r with hAll | ⟨_, f_M, _, hfM_gt, hCarrEq⟩
          · exact hAll
          · exfalso
            obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [hF_r.1]; decide)
            have hw_M : π_Nraw (Pi.single r₀ 1) ∈ zhSimplexCarrier M_inb.n f_M := by
              rw [← hCarrEq]
              exact ⟨Pi.single r₀ 1, hSingle_mem hr₀, rfl⟩
            have hfM_lt : ∀ z ∈ f_M, u_inb z < c_out_b := by
              intro z hz
              have h := hfM_gt z hz
              simp only [Pi.neg_apply, neg_lt_neg_iff] at h
              exact h
            have hLt := hLinEval_lt_of_forall hw_M hfM_lt
            have hEval_uf : pecsLinEval u_f (π_raw (Pi.single r₀ 1)) < c_out_b := by
              rw [hπ_raw_vert r₀, ← hLinEval_comp π_inb u_f,
                  ← hKstIota_single M_inb (-u_inb) (-c_out_b) r₀]
              exact hLt
            linarith [hEval_Bout _ (hSub_Bout (hSingle_mem hr₀)), hEval_uf]
        obtain ⟨tp₂, htp₂, hFr_eq, _⟩ :=
          (hCut_Nraw.2.2.2.2.2.2.2.2.2.2.2.2.2 F_r).mp ⟨hF_r, hAllCut⟩
        rcases List.mem_flatMap.mp htp₂ with ⟨t₂, ht₂, htp₂_em⟩
        obtain ⟨⟨z₂, hz₂_t₂, hz₂_neg⟩, _⟩ := hEmitSecTris_has_AB M_inb (-u_inb) (-c_out_b) htp₂_em
        simp only [Pi.neg_apply, neg_lt_neg_iff] at hz₂_neg
        rcases List.mem_flatMap.mp ht₂ with ⟨t₁, ht₁, ht₂_em⟩
        have hex_b : ∃ v₂ ∈ zhTetFinset t₁, c_out_b < u_f v₂ := by
          rcases (hEmitTet_orig_and_dich K_f u_f c_in_b ht₂_em).2 z₂ hz₂_t₂ with
            hCut_z₂ | ⟨v₂, hv₂_t₁, _, hCarr_z₂⟩
          · exfalso
            have hev : u_inb z₂ = c_in_b := by
              dsimp [u_inb, π_inb]
              rw [hKstIota_single K_f u_f c_in_b z₂]
              exact hCutVert_eval K_f u_f c_in_b z₂ hCut_z₂
            linarith [hz₂_neg, hev, hLt_inb_outb]
          · refine ⟨v₂, hv₂_t₁, ?_⟩
            have hev : u_inb z₂ = u_f v₂ := by
              dsimp [u_inb, π_inb]
              rw [hKstIota_single K_f u_f c_in_b z₂, hCarr_z₂, hLinEval_single]
            linarith [hz₂_neg, hev]
        obtain ⟨hAllGt, hEmit_t₁, ht₁_map_mem⟩ := hTetAboveInb_of_Outb t₁ ht₁ hex_b
        rw [hEmit_t₁, List.mem_singleton] at ht₂_em
        subst ht₂_em
        have hMono_t₁ : ∀ x ∈ zhTetFinset t₁, ∀ y ∈ zhTetFinset t₁, x < y → φ_inb x < φ_inb y :=
          fun x hx y hy hxy => hφ_inb_mono x y (hAllGt x hx) (hAllGt y hy) hxy
        have hSwap_t₁ : ∀ v ∈ zhTetFinset t₁,
            (u_f v < c_out_b ↔ -c_out_b < (-u_inb) (φ_inb v)) ∧
            (c_out_b < u_f v ↔ (-u_inb) (φ_inb v) < -c_out_b) := by
          intro v hv
          simp [Pi.neg_apply, neg_lt_neg_iff, hu_inb_φ v (hAllGt v hv)]
        obtain ⟨tp₁, htp₁_em, heq0, heq1, heq2, _⟩ :=
          (hDualEmitSecTris K_f M_inb u_f c_out_b (-u_inb) (-c_out_b) t₁ φ_inb
            ht₁ ht₁_map_mem hMono_t₁ hSwap_t₁).2 tp₂ htp₂_em
        have hIdxEq : ∀ {j : Fin cutNraw.length} {e : Fin E_out},
            cutNraw[j.val]'j.isLt =
              (φ_inb (cutOut[e.val]'e.isLt).2, φ_inb (cutOut[e.val]'e.isLt).1) →
            (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ : Fin N_r.n) = r_out e := by
          intro j e hj
          have hv : j.val = (σ_out e).val :=
            ((hCutNodup M_inb (-u_inb) (-c_out_b)).getElem_inj_iff).mp (hj.trans (hσ_out_eq e).symm)
          exact Fin.ext hv
        refine ⟨tp₁, List.mem_flatMap.mpr ⟨t₁, ht₁, htp₁_em⟩, ?_⟩
        rw [hFr_eq, hIdxEq heq0, hIdxEq heq1, hIdxEq heq2]

    exact ⟨hCollarIn, hCollarOut⟩

  
  
  
  have hRemnants :
      ∃ (φ_Rin : Fin R_in.n → Fin N_tot) (φ_Rout : Fin R_out.n → Fin N_tot),
        Function.Injective φ_Rin ∧
        Function.Injective φ_Rout ∧
        (∀ z : Fin R_in.n,
          pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rin z)) ∧
        (∀ z : Fin R_out.n,
          pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rout z)) ∧
        (∀ z : Fin R_in.n,
          (kstIsCut K_f (-u_f) (-c_in_g) z = false ↔ φ_Rin z ∈ Set.range inOrigIn) ∧
          (kstIsCut K_f (-u_f) (-c_in_g) z = true ↔ φ_Rin z ∈ Set.range inGuardIn)) ∧
        Set.range φ_Rin = Set.range inOrigIn ∪ Set.range inGuardIn ∧
        (∀ z : Fin R_out.n,
          (kstIsCut K_f u_f c_out_g z = false ↔ φ_Rout z ∈ Set.range inOrigOut) ∧
          (kstIsCut K_f u_f c_out_g z = true ↔ φ_Rout z ∈ Set.range inGuardOut)) ∧
        Set.range φ_Rout = Set.range inGuardOut ∪ Set.range inOrigOut ∧
        (∀ t ∈ R_in.tets, ∃ z ∈ zhTetFinset t, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
        (∀ t ∈ R_out.tets, ∃ z ∈ zhTetFinset t, kstIsCut K_f u_f c_out_g z = false) ∧
        (∀ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R →
          ∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true) ∧
        (∀ f_R : Finset (Fin R_in.n), f_R.card = 3 →
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = true) →
          (∃ t ∈ R_in.tets, f_R ⊆ zhTetFinset t) → R_in.isBdryFace f_R) ∧
        (∀ f_R : Finset (Fin R_out.n), f_R.card = 3 →
          (∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true) →
          (∃ t ∈ R_out.tets, f_R ⊆ zhTetFinset t) → R_out.isBdryFace f_R) ∧
        (∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardIn →
          ((∃ f_R : Finset (Fin R_in.n), R_in.isBdryFace f_R ∧ f = f_R.image φ_Rin) ↔
           ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
             f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} :
                   Finset (Fin N_tot)))) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∀ t_R ∈ R_in.tets,
          ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot)) ⊆
            zhTetFinset (pbtcMapTet φ_Rin t_R) →
          if tp.2 then
            zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
              (inGuardIn tp.1.1) (inGuardIn tp.1.2.1) (inGuardIn tp.1.2.2) = true
          else
            zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
              (inGuardIn tp.1.1) (inGuardIn tp.1.2.2) (inGuardIn tp.1.2.1) = true) ∧
        (∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardOut →
          ((∃ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R ∧ f = f_R.image φ_Rout) ↔
           ∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
             f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} :
                   Finset (Fin N_tot)))) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∀ t_R ∈ R_out.tets,
          ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot)) ⊆
            zhTetFinset (pbtcMapTet φ_Rout t_R) →
          if tp.2 then
            zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
              (inGuardOut tp.1.1) (inGuardOut tp.1.2.2) (inGuardOut tp.1.2.1) = true
          else
            zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
              (inGuardOut tp.1.1) (inGuardOut tp.1.2.1) (inGuardOut tp.1.2.2) = true) ∧
        {w : Fin K_f.n → ℝ | ∃ f_R : Finset (Fin R_in.n),
          R_in.isBdryFace f_R ∧
          (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
          w ∈ π₁_f '' zhSimplexCarrier N_tot (f_R.image φ_Rin)} = K_f.bdryCarrier := by

    
    let cutRin := kstCutEdges K_f (-u_f) (-c_in_g)
    let cutInb := kstCutEdges K_f u_f c_in_b
    let origRin := kstOrigVerts K_f (-u_f) (-c_in_g)

    have hSwapIn_iff : ∀ v : Fin K_f.n,
        ((-u_f) v < -c_in_g ↔ c_in_b < u_f v) ∧
        (-c_in_g < (-u_f) v ↔ u_f v < c_in_b) := by
      intro v
      simp only [Pi.neg_apply, neg_lt_neg_iff]
      refine ⟨⟨fun hgt => ?_, fun hgt => lt_trans hLt_ing_inb hgt⟩,
              ⟨fun hlt => lt_trans hlt hLt_ing_inb, fun hlt => ?_⟩⟩
      · rcases hGap_in v with h | h
        · linarith
        · exact h
      · rcases hGap_in v with h | h
        · exact h
        · linarith

    have hCutRin_to_Inb : ∀ ba : Fin K_f.n × Fin K_f.n,
        ba ∈ cutRin ↔ (ba.2, ba.1) ∈ cutInb := by
      intro ⟨b, a⟩
      dsimp only [cutRin, cutInb]
      unfold kstCutEdges
      simp only [List.mem_filter]
      constructor
      · rintro ⟨_, hdec⟩
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hdec with ⟨hb, ha, t, ht, hbt, hat⟩
        exact ⟨List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩,
          @decide_eq_true _ (Classical.propDecidable _)
            ⟨(hSwapIn_iff a).2.mp ha, (hSwapIn_iff b).1.mp hb, ⟨t, ht, hat, hbt⟩⟩⟩
      · rintro ⟨_, hdec⟩
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hdec with ⟨ha, hb, t, ht, hat, hbt⟩
        exact ⟨List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩,
          @decide_eq_true _ (Classical.propDecidable _)
            ⟨(hSwapIn_iff b).1.mpr hb, (hSwapIn_iff a).2.mpr ha, ⟨t, ht, hbt, hat⟩⟩⟩

    have hσ_in_ex : ∀ i : Fin cutRin.length,
        ∃ e : Fin cutInb.length,
          kstFindFin cutInb ((cutRin[i.val]'i.isLt).2, (cutRin[i.val]'i.isLt).1) = some e ∧
          cutInb[e.val]'e.isLt = ((cutRin[i.val]'i.isLt).2, (cutRin[i.val]'i.isLt).1) := by
      intro i
      have hm := (hCutRin_to_Inb (cutRin[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
      obtain ⟨e, he⟩ := (hMem_iff_findFin (hCutNodup K_f u_f c_in_b) _).mp hm
      exact ⟨e, he, (hFindFin_eq_some_iff (hCutNodup K_f u_f c_in_b) _ e).mp he⟩

    let σ_in : Fin cutRin.length → Fin cutInb.length := fun i => Classical.choose (hσ_in_ex i)
    have hσ_in_find : ∀ i : Fin cutRin.length,
        kstFindFin cutInb ((cutRin[i.val]'i.isLt).2, (cutRin[i.val]'i.isLt).1) = some (σ_in i) :=
      fun i => (Classical.choose_spec (hσ_in_ex i)).1
    have hσ_in_eq : ∀ i : Fin cutRin.length,
        cutInb[(σ_in i).val]'(σ_in i).isLt =
          ((cutRin[i.val]'i.isLt).2, (cutRin[i.val]'i.isLt).1) :=
      fun i => (Classical.choose_spec (hσ_in_ex i)).2

    have hσ_in_inj : Function.Injective σ_in := by
      intro i1 i2 heq
      have hpair : ((cutRin[i1.val]'i1.isLt).2, (cutRin[i1.val]'i1.isLt).1) =
          ((cutRin[i2.val]'i2.isLt).2, (cutRin[i2.val]'i2.isLt).1) := by
        rw [← hσ_in_eq i1, ← hσ_in_eq i2, heq]
      have hba : cutRin[i1.val]'i1.isLt = cutRin[i2.val]'i2.isLt :=
        Prod.ext (Prod.mk.inj hpair).2 (Prod.mk.inj hpair).1
      exact Fin.ext (((hCutNodup K_f (-u_f) (-c_in_g)).getElem_inj_iff).mp hba)

    have hσ_in_surj : Function.Surjective σ_in := by
      intro e
      have hm := (hCutRin_to_Inb ((cutInb[e.val]'e.isLt).2, (cutInb[e.val]'e.isLt).1)).mpr
        (List.getElem_mem e.isLt)
      obtain ⟨i, hi⟩ := (hMem_iff_findFin (hCutNodup K_f (-u_f) (-c_in_g)) _).mp hm
      have hi_eq := (hFindFin_eq_some_iff (hCutNodup K_f (-u_f) (-c_in_g)) _ i).mp hi
      have hget_eq : cutInb[(σ_in i).val]'(σ_in i).isLt = cutInb[e.val]'e.isLt := by
        rw [hσ_in_eq i, hi_eq]
      exact ⟨i, Fin.ext (((hCutNodup K_f u_f c_in_b).getElem_inj_iff).mp hget_eq)⟩

    let φ_Rin : Fin R_in.n → Fin N_tot := fun z =>
      if h : z.val < cutRin.length then
        inGuardIn (σ_in ⟨z.val, h⟩)
      else
        inOrigIn ⟨z.val - cutRin.length, by
          have hz := z.isLt
          dsimp [R_in, kstCutMan, cutRin, kstNumVerts] at h hz ⊢
          omega⟩

    have hMapRin : ∀ z : Fin R_in.n,
        pfgsMapRinVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rin z) := by
      intro z
      dsimp only [R_in, kstCutMan] at z
      unfold pfgsMapRinVert
      dsimp only [φ_Rin]
      by_cases h : z.val < cutRin.length
      · rw [dif_pos h, dif_pos h, hσ_in_find ⟨z.val, h⟩]
        rfl
      · rw [dif_neg h, dif_neg h]

    have hDisj_OrigIn_GuardIn : ∀ j e, inOrigIn j ≠ inGuardIn e := by
      intro j e h
      have hv := congrArg Fin.val h
      have hj := j.isLt
      dsimp [inOrigIn, pfgsInOrigIn, inGuardIn, pfgsInGuardIn] at hv
      omega

    have hφRin_inj : Function.Injective φ_Rin := by
      intro z1 z2 heq
      dsimp only [φ_Rin] at heq
      by_cases h1 : z1.val < cutRin.length <;> by_cases h2 : z2.val < cutRin.length
      · rw [dif_pos h1, dif_pos h2] at heq
        have hi := hσ_in_inj (hInGuardIn_inj heq)
        have hv : (⟨z1.val, h1⟩ : Fin cutRin.length).val =
            (⟨z2.val, h2⟩ : Fin cutRin.length).val := congrArg Fin.val hi
        exact Fin.ext hv
      · rw [dif_pos h1, dif_neg h2] at heq
        exact False.elim (hDisj_OrigIn_GuardIn _ _ heq.symm)
      · rw [dif_neg h1, dif_pos h2] at heq
        exact False.elim (hDisj_OrigIn_GuardIn _ _ heq)
      · rw [dif_neg h1, dif_neg h2] at heq
        have hj := congrArg Fin.val (hInOrigIn_inj heq)
        dsimp only at hj
        exact Fin.ext (by omega)

    have hφRin_ranges : (∀ z : Fin R_in.n,
        (kstIsCut K_f (-u_f) (-c_in_g) z = false ↔ φ_Rin z ∈ Set.range inOrigIn) ∧
        (kstIsCut K_f (-u_f) (-c_in_g) z = true ↔ φ_Rin z ∈ Set.range inGuardIn)) ∧
        Set.range φ_Rin = Set.range inOrigIn ∪ Set.range inGuardIn := by
      have hEach : ∀ z : Fin R_in.n,
          (kstIsCut K_f (-u_f) (-c_in_g) z = false ↔ φ_Rin z ∈ Set.range inOrigIn) ∧
          (kstIsCut K_f (-u_f) (-c_in_g) z = true ↔ φ_Rin z ∈ Set.range inGuardIn) := by
        intro z
        unfold kstIsCut
        by_cases h : z.val < cutRin.length
        · have hdec : decide (z.val < cutRin.length) = true := decide_eq_true h
          have hφ : φ_Rin z = inGuardIn (σ_in ⟨z.val, h⟩) := dif_pos h
          refine ⟨⟨fun hf => False.elim (Bool.false_ne_true (hf.symm.trans hdec)), ?_⟩,
                  ⟨fun _ => ⟨σ_in ⟨z.val, h⟩, hφ.symm⟩, fun _ => hdec⟩⟩
          rintro ⟨j, hj⟩
          exact False.elim (hDisj_OrigIn_GuardIn j _ (hj.trans hφ))
        · have hdec : decide (z.val < cutRin.length) = false := decide_eq_false h
          have hφ : φ_Rin z = inOrigIn ⟨z.val - cutRin.length, _⟩ := dif_neg h
          refine ⟨⟨fun _ => ⟨_, hφ.symm⟩, fun _ => hdec⟩,
                  ⟨fun ht => False.elim (Bool.false_ne_true (hdec.symm.trans ht)), ?_⟩⟩
          rintro ⟨e, he⟩
          exact False.elim (hDisj_OrigIn_GuardIn _ e (hφ.symm.trans he.symm))
      refine ⟨hEach, Set.Subset.antisymm ?_ ?_⟩
      · rintro y ⟨z, rfl⟩
        by_cases h : z.val < cutRin.length
        · exact Or.inr ((hEach z).2.mp (decide_eq_true h))
        · exact Or.inl ((hEach z).1.mp (decide_eq_false h))
      · rintro y (⟨j, rfl⟩ | ⟨e, rfl⟩)
        · let z : Fin R_in.n := ⟨cutRin.length + j.val, by
            dsimp [R_in, kstCutMan, kstNumVerts]; exact Nat.add_lt_add_left j.isLt _⟩
          refine ⟨z, ?_⟩
          have hnlt : ¬ (z.val < cutRin.length) := by dsimp [z]; omega
          dsimp only [φ_Rin]
          rw [dif_neg hnlt]
          congr 1
          ext
          dsimp [z]
          omega
        · obtain ⟨i, rfl⟩ := hσ_in_surj e
          let z : Fin R_in.n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
          refine ⟨z, ?_⟩
          dsimp only [φ_Rin]
          rw [dif_pos i.isLt]

    
    have hSwapOut_iff : ∀ v : Fin K_f.n,
        (u_f v < c_out_g ↔ u_f v < c_out_b) ∧
        (c_out_g < u_f v ↔ c_out_b < u_f v) := by
      intro v
      refine ⟨⟨fun hlt => ?_, fun hlt => lt_trans hlt hLt_outb_outg⟩,
              ⟨fun hgt => lt_trans hLt_outb_outg hgt, fun hgt => ?_⟩⟩
      · rcases hGap_out v with h | h
        · exact h
        · linarith
      · rcases hGap_out v with h | h
        · linarith
        · exact h

    have hCutOut_eq : kstCutEdges K_f u_f c_out_g = kstCutEdges K_f u_f c_out_b := by
      unfold kstCutEdges
      refine List.filter_congr fun ab _ => ?_
      have hiff : (u_f ab.1 < c_out_g ∧ c_out_g < u_f ab.2 ∧
            ∃ t ∈ K_f.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) ↔
          (u_f ab.1 < c_out_b ∧ c_out_b < u_f ab.2 ∧
            ∃ t ∈ K_f.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) := by
        rw [(hSwapOut_iff ab.1).1, (hSwapOut_iff ab.2).2]
      by_cases hp : u_f ab.1 < c_out_b ∧ c_out_b < u_f ab.2 ∧
          ∃ t ∈ K_f.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t
      · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hp),
            @decide_eq_true _ (Classical.propDecidable _) hp]
      · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hp (hiff.mp h)),
            @decide_eq_false _ (Classical.propDecidable _) hp]

    have hLenOut : (kstCutEdges K_f u_f c_out_g).length =
        (kstCutEdges K_f u_f c_out_b).length := congrArg List.length hCutOut_eq

    let cutRout := kstCutEdges K_f u_f c_out_g
    let cutOutb := kstCutEdges K_f u_f c_out_b
    let origRout := kstOrigVerts K_f u_f c_out_g

    let φ_Rout : Fin R_out.n → Fin N_tot := fun z =>
      if h : z.val < cutRout.length then
        inGuardOut ⟨z.val, hLenOut ▸ h⟩
      else
        inOrigOut ⟨z.val - cutRout.length, by
          have hz := z.isLt
          dsimp [R_out, kstCutMan, cutRout, kstNumVerts] at h hz ⊢
          omega⟩

    have hMapRout : ∀ z : Fin R_out.n,
        pfgsMapRoutVert K_f u_f c_in_g c_in_b c_out_b c_out_g N_pos.n z = some (φ_Rout z) := by
      intro z
      dsimp only [R_out, kstCutMan] at z
      unfold pfgsMapRoutVert
      dsimp only [φ_Rout]
      by_cases h : z.val < cutRout.length
      · rw [dif_pos h, dif_pos h]
        have heq_ab : cutOutb[z.val]'(hLenOut ▸ h) = cutRout[z.val]'h := by
          dsimp only [cutOutb, cutRout]
          simp only [hCutOut_eq]
        have hfind : kstFindFin cutOutb (cutRout[z.val]'h) = some ⟨z.val, hLenOut ▸ h⟩ :=
          (hFindFin_eq_some_iff (hCutNodup K_f u_f c_out_b) _ ⟨z.val, hLenOut ▸ h⟩).mpr heq_ab
        dsimp only [cutRout, cutOutb] at hfind ⊢
        rw [hfind]
        rfl
      · rw [dif_neg h, dif_neg h]

    have hDisj_GuardOut_OrigOut : ∀ e j, inGuardOut e ≠ inOrigOut j := by
      intro e j h
      have hv := congrArg Fin.val h
      have he := e.isLt
      dsimp [inGuardOut, pfgsInGuardOut, inOrigOut, pfgsInOrigOut] at hv
      omega

    have hφRout_inj : Function.Injective φ_Rout := by
      intro z1 z2 heq
      dsimp only [φ_Rout] at heq
      by_cases h1 : z1.val < cutRout.length <;> by_cases h2 : z2.val < cutRout.length
      · rw [dif_pos h1, dif_pos h2] at heq
        have hv : (⟨z1.val, hLenOut ▸ h1⟩ : Fin cutOutb.length).val =
            (⟨z2.val, hLenOut ▸ h2⟩ : Fin cutOutb.length).val :=
          congrArg Fin.val (hInGuardOut_inj heq)
        exact Fin.ext hv
      · rw [dif_pos h1, dif_neg h2] at heq
        exact False.elim (hDisj_GuardOut_OrigOut _ _ heq)
      · rw [dif_neg h1, dif_pos h2] at heq
        exact False.elim (hDisj_GuardOut_OrigOut _ _ heq.symm)
      · rw [dif_neg h1, dif_neg h2] at heq
        have hj := congrArg Fin.val (hInOrigOut_inj heq)
        dsimp only at hj
        exact Fin.ext (by omega)

    have hφRout_ranges : (∀ z : Fin R_out.n,
        (kstIsCut K_f u_f c_out_g z = false ↔ φ_Rout z ∈ Set.range inOrigOut) ∧
        (kstIsCut K_f u_f c_out_g z = true ↔ φ_Rout z ∈ Set.range inGuardOut)) ∧
        Set.range φ_Rout = Set.range inGuardOut ∪ Set.range inOrigOut := by
      have hEach : ∀ z : Fin R_out.n,
          (kstIsCut K_f u_f c_out_g z = false ↔ φ_Rout z ∈ Set.range inOrigOut) ∧
          (kstIsCut K_f u_f c_out_g z = true ↔ φ_Rout z ∈ Set.range inGuardOut) := by
        intro z
        unfold kstIsCut
        by_cases h : z.val < cutRout.length
        · have hdec : decide (z.val < cutRout.length) = true := decide_eq_true h
          have hφ : φ_Rout z = inGuardOut ⟨z.val, hLenOut ▸ h⟩ := dif_pos h
          refine ⟨⟨fun hf => False.elim (Bool.false_ne_true (hf.symm.trans hdec)), ?_⟩,
                  ⟨fun _ => ⟨_, hφ.symm⟩, fun _ => hdec⟩⟩
          rintro ⟨j, hj⟩
          exact False.elim (hDisj_GuardOut_OrigOut _ j (hφ.symm.trans hj.symm))
        · have hdec : decide (z.val < cutRout.length) = false := decide_eq_false h
          have hφ : φ_Rout z = inOrigOut ⟨z.val - cutRout.length, _⟩ := dif_neg h
          refine ⟨⟨fun _ => ⟨_, hφ.symm⟩, fun _ => hdec⟩,
                  ⟨fun ht => False.elim (Bool.false_ne_true (hdec.symm.trans ht)), ?_⟩⟩
          rintro ⟨e, he⟩
          exact False.elim (hDisj_GuardOut_OrigOut e _ (he.trans hφ))
      refine ⟨hEach, Set.Subset.antisymm ?_ ?_⟩
      · rintro y ⟨z, rfl⟩
        by_cases h : z.val < cutRout.length
        · exact Or.inl ((hEach z).2.mp (decide_eq_true h))
        · exact Or.inr ((hEach z).1.mp (decide_eq_false h))
      · rintro y (⟨e, rfl⟩ | ⟨j, rfl⟩)
        · have he' : e.val < cutRout.length := hLenOut.symm ▸ e.isLt
          let z : Fin R_out.n := ⟨e.val, Nat.lt_of_lt_of_le he' (Nat.le_add_right _ _)⟩
          refine ⟨z, ?_⟩
          dsimp only [φ_Rout]
          rw [dif_pos he']
        · let z : Fin R_out.n := ⟨cutRout.length + j.val, by
            dsimp [R_out, kstCutMan, kstNumVerts]; exact Nat.add_lt_add_left j.isLt _⟩
          refine ⟨z, ?_⟩
          have hnlt : ¬ (z.val < cutRout.length) := by dsimp [z]; omega
          dsimp only [φ_Rout]
          rw [dif_neg hnlt]
          congr 1
          ext
          dsimp [z]
          omega

    
    have hPure_in := hPureCutBaryAndOrig K_f (-u_f) (-c_in_g) hCut_ing
    have hPure_out := hPureCutBaryAndOrig K_f u_f c_out_g hCut_outg

    have hC11 : ∀ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R →
        ∀ z ∈ f_R, kstIsCut K_f u_f c_out_g z = true := by
      refine hPure_out.2.2 fun f_M hf_M => ?_
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hf_M.1]; decide)
      exact ⟨v, hv, le_of_lt (lt_trans (lt_trans (hBdryKf_lt f_M hf_M v hv) hLt_ing_inb)
        (lt_trans hLt_inb_outb hLt_outb_outg))⟩

    
    have hSecDual_Rin :
        (∀ tp' ∈ pfgsSecTris K_f (-u_f) (-c_in_g),
          ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
            tp.1.1 = σ_in tp'.1.1 ∧ tp.1.2.1 = σ_in tp'.1.2.1 ∧
            tp.1.2.2 = σ_in tp'.1.2.2 ∧ tp.2 = !tp'.2) ∧
        (∀ tp ∈ pfgsSecTris K_f u_f c_in_b,
          ∃ tp' ∈ pfgsSecTris K_f (-u_f) (-c_in_g),
            tp.1.1 = σ_in tp'.1.1 ∧ tp.1.2.1 = σ_in tp'.1.2.1 ∧
            tp.1.2.2 = σ_in tp'.1.2.2 ∧ tp.2 = !tp'.2) := by
      have hpbtc_id : ∀ t : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n,
          pbtcMapTet id t = t := fun ⟨_, _, _, _⟩ => rfl
      have hIdxEq : ∀ {e : Fin cutInb.length} {i : Fin cutRin.length},
          cutInb[e.val]'e.isLt = ((cutRin[i.val]'i.isLt).2, (cutRin[i.val]'i.isLt).1) →
          e = σ_in i := by
        intro e i h
        exact Fin.ext (((hCutNodup K_f u_f c_in_b).getElem_inj_iff).mp (h.trans (hσ_in_eq i).symm))
      refine ⟨?_, ?_⟩
      · intro tp' htp'
        rcases List.mem_flatMap.mp htp' with ⟨t, ht, htp'_em⟩
        have ht_id : pbtcMapTet id t ∈ K_f.tets := by rw [hpbtc_id]; exact ht
        obtain ⟨tp, htp_em, h0, h1, h2, hpar⟩ :=
          (hDualEmitSecTris K_f K_f (-u_f) (-c_in_g) u_f c_in_b t id
            ht ht_id (fun _ _ _ _ h => h) (fun v _ => hSwapIn_iff v)).1 tp' htp'_em
        rw [hpbtc_id] at htp_em
        exact ⟨tp, List.mem_flatMap.mpr ⟨t, ht, htp_em⟩,
          hIdxEq h0, hIdxEq h1, hIdxEq h2, hpar⟩
      · intro tp htp
        rcases List.mem_flatMap.mp htp with ⟨t, ht, htp_em⟩
        have ht_id : pbtcMapTet id t ∈ K_f.tets := by rw [hpbtc_id]; exact ht
        have htp_em' : tp ∈ pfgsEmitSecTris K_f u_f c_in_b (pbtcMapTet id t) := by
          rw [hpbtc_id]; exact htp_em
        obtain ⟨tp', htp'_em, h0, h1, h2, hpar⟩ :=
          (hDualEmitSecTris K_f K_f (-u_f) (-c_in_g) u_f c_in_b t id
            ht ht_id (fun _ _ _ _ h => h) (fun v _ => hSwapIn_iff v)).2 tp htp_em'
        exact ⟨tp', List.mem_flatMap.mpr ⟨t, ht, htp'_em⟩,
          hIdxEq h0, hIdxEq h1, hIdxEq h2, hpar⟩

    have hC14 : ∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardIn →
        ((∃ f_R : Finset (Fin R_in.n), R_in.isBdryFace f_R ∧ f = f_R.image φ_Rin) ↔
         ∃ tp ∈ pfgsSecTris K_f u_f c_in_b,
           f = ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot))) := by
      intro f hf_sub
      constructor
      · rintro ⟨f_R, hfR_bdry, rfl⟩
        have hfR_cut : ∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = true := by
          intro z hz
          exact (hφRin_ranges.1 z).2.mpr (hf_sub (Finset.mem_image_of_mem φ_Rin hz))
        obtain ⟨tp', htp', hfR_eq, _⟩ :=
          (hCut_ing.2.2.2.2.2.2.2.2.2.2.2.2.2 f_R).mp ⟨hfR_bdry, hfR_cut⟩
        obtain ⟨tp, htp, h0, h1, h2, _⟩ := hSecDual_Rin.1 tp' htp'
        refine ⟨tp, htp, ?_⟩
        rw [hfR_eq]
        simp only [Finset.image_insert, Finset.image_singleton]
        have hz0 : φ_Rin ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩ =
            inGuardIn tp.1.1 := by dsimp [φ_Rin]; rw [dif_pos tp'.1.1.isLt, h0]
        have hz1 : φ_Rin ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩ =
            inGuardIn tp.1.2.1 := by dsimp [φ_Rin]; rw [dif_pos tp'.1.2.1.isLt, h1]
        have hz2 : φ_Rin ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩ =
            inGuardIn tp.1.2.2 := by dsimp [φ_Rin]; rw [dif_pos tp'.1.2.2.isLt, h2]
        rw [hz0, hz1, hz2]
      · rintro ⟨tp, htp, rfl⟩
        obtain ⟨tp', htp', h0, h1, h2, _⟩ := hSecDual_Rin.2 tp htp
        obtain ⟨hfR_bdry, _⟩ := hSecTriToBdryAndTet K_f (-u_f) (-c_in_g) hCut_ing tp' htp'
        let z₀ : Fin R_in.n := ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin R_in.n := ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin R_in.n := ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
        refine ⟨{z₀, z₁, z₂}, hfR_bdry, ?_⟩
        simp only [Finset.image_insert, Finset.image_singleton]
        have hz0 : φ_Rin z₀ = inGuardIn tp.1.1 := by dsimp [φ_Rin, z₀]; rw [dif_pos tp'.1.1.isLt, h0]
        have hz1 : φ_Rin z₁ = inGuardIn tp.1.2.1 := by dsimp [φ_Rin, z₁]; rw [dif_pos tp'.1.2.1.isLt, h1]
        have hz2 : φ_Rin z₂ = inGuardIn tp.1.2.2 := by dsimp [φ_Rin, z₂]; rw [dif_pos tp'.1.2.2.isLt, h2]
        rw [hz0, hz1, hz2]

    have hC15 : ∀ tp ∈ pfgsSecTris K_f u_f c_in_b, ∀ t_R ∈ R_in.tets,
        ({inGuardIn tp.1.1, inGuardIn tp.1.2.1, inGuardIn tp.1.2.2} : Finset (Fin N_tot)) ⊆
          zhTetFinset (pbtcMapTet φ_Rin t_R) →
        if tp.2 then
          zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
            (inGuardIn tp.1.1) (inGuardIn tp.1.2.1) (inGuardIn tp.1.2.2) = true
        else
          zhTetHasOrientedFace (pbtcMapTet φ_Rin t_R)
            (inGuardIn tp.1.1) (inGuardIn tp.1.2.2) (inGuardIn tp.1.2.1) = true := by
      intro tp htp t_R ht_R hSub
      obtain ⟨tp', htp', h0, h1, h2, hpar⟩ := hSecDual_Rin.2 tp htp
      obtain ⟨hfR_bdry, t', ht', hfR_sub, hOri⟩ :=
        hSecTriToBdryAndTet K_f (-u_f) (-c_in_g) hCut_ing tp' htp'
      let z₀ : Fin R_in.n := ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
      let z₁ : Fin R_in.n := ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
      let z₂ : Fin R_in.n := ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
      have hz0 : φ_Rin z₀ = inGuardIn tp.1.1 := by dsimp [φ_Rin, z₀]; rw [dif_pos tp'.1.1.isLt, h0]
      have hz1 : φ_Rin z₁ = inGuardIn tp.1.2.1 := by dsimp [φ_Rin, z₁]; rw [dif_pos tp'.1.2.1.isLt, h1]
      have hz2 : φ_Rin z₂ = inGuardIn tp.1.2.2 := by dsimp [φ_Rin, z₂]; rw [dif_pos tp'.1.2.2.isLt, h2]
      have hfR_sub_tR : ({z₀, z₁, z₂} : Finset (Fin R_in.n)) ⊆ zhTetFinset t_R := by
        intro z hz
        have hφz : φ_Rin z ∈ zhTetFinset (pbtcMapTet φ_Rin t_R) := by
          apply hSub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> simp [hz0, hz1, hz2]
        rw [hTetFinset_map, Finset.mem_image] at hφz
        rcases hφz with ⟨w, hw, hweq⟩
        exact hφRin_inj hweq ▸ hw
      have ht_eq : t_R = t' :=
        hLen1_eq hfR_bdry.2 ht_R (decide_eq_true hfR_sub_tR) ht' (decide_eq_true hfR_sub)
      subst ht_eq
      rw [← hz0, ← hz1, ← hz2, hpar]
      have hz0_in : z₀ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      have hz1_in : z₁ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      have hz2_in : z₂ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      cases hp' : tp'.2
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, hp'] at hOri ⊢
        rw [hOri_map_injOn φ_Rin t_R z₀ z₁ z₂ hφRin_inj.injOn hz0_in hz1_in hz2_in]
        exact hOri
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp'] at hOri ⊢
        rw [hOri_map_injOn φ_Rin t_R z₀ z₂ z₁ hφRin_inj.injOn hz0_in hz2_in hz1_in]
        exact hOri

    
    have hSecEq_Rout :
        pfgsSecTris K_f u_f c_out_b =
          (pfgsSecTris K_f u_f c_out_g).map (fun tp =>
            ((Fin.cast hLenOut tp.1.1, Fin.cast hLenOut tp.1.2.1, Fin.cast hLenOut tp.1.2.2), tp.2)) := by
      let emitAux (t : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n)
          (A Bp : List (Fin K_f.n)) (edges : List (Fin K_f.n × Fin K_f.n)) :
          List ((Fin edges.length × Fin edges.length × Fin edges.length) × Bool) :=
        let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
        match A, Bp with
        | [a₀, a₁, a₂], [b] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
            match kstFindFin edges (a₀, b), kstFindFin edges (a₁, b), kstFindFin edges (a₂, b) with
            | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
            | _, _, _ => []
        | [a], [b₀, b₁, b₂] =>
            let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
            match kstFindFin edges (a, b₀), kstFindFin edges (a, b₁), kstFindFin edges (a, b₂) with
            | some e₀, some e₁, some e₂ => [((e₀, e₁, e₂), posPar)]
            | _, _, _ => []
        | [a₀, a₁], [b₀, b₁] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
            match kstFindFin edges (a₀, b₀), kstFindFin edges (a₀, b₁),
                  kstFindFin edges (a₁, b₀), kstFindFin edges (a₁, b₁) with
            | some i₀₀, some i₀₁, some i₁₀, some i₁₁ =>
                [((i₀₀, i₁₀, i₁₁), !posPar), ((i₀₀, i₀₁, i₁₁), posPar)]
            | _, _, _, _ => []
        | _, _ => []
      have hEmitCast : ∀ (t : Fin K_f.n × Fin K_f.n × Fin K_f.n × Fin K_f.n)
          (A₁ A₂ Bp₁ Bp₂ : List (Fin K_f.n))
          (E₁ E₂ : List (Fin K_f.n × Fin K_f.n))
          (hA : A₁ = A₂) (hBp : Bp₁ = Bp₂) (hE : E₁ = E₂),
          emitAux t A₂ Bp₂ E₂ =
            (emitAux t A₁ Bp₁ E₁).map (fun tp =>
              ((Fin.cast (congrArg List.length hE) tp.1.1,
                Fin.cast (congrArg List.length hE) tp.1.2.1,
                Fin.cast (congrArg List.length hE) tp.1.2.2), tp.2)) := by
        intro t A₁ A₂ Bp₁ Bp₂ E₁ E₂ hA hBp hE
        subst hA; subst hBp; subst hE
        simp
      unfold pfgsSecTris
      rw [List.map_flatMap]
      refine List.flatMap_congr fun t _ => ?_
      have hA_eq : (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_out_g) (Classical.propDecidable _)) =
          (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ u_f v < c_out_b) (Classical.propDecidable _)) := by
        refine List.filter_congr fun v _ => ?_
        by_cases hp : v ∈ zhTetFinset t ∧ u_f v < c_out_b
        · rw [@decide_eq_true _ (Classical.propDecidable _) ⟨hp.1, (hSwapOut_iff v).1.mpr hp.2⟩,
              @decide_eq_true _ (Classical.propDecidable _) hp]
        · rw [@decide_eq_false _ (Classical.propDecidable _)
                (fun h => hp ⟨h.1, (hSwapOut_iff v).1.mp h.2⟩),
              @decide_eq_false _ (Classical.propDecidable _) hp]
      have hBp_eq : (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c_out_g < u_f v) (Classical.propDecidable _)) =
          (List.finRange K_f.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c_out_b < u_f v) (Classical.propDecidable _)) := by
        refine List.filter_congr fun v _ => ?_
        by_cases hp : v ∈ zhTetFinset t ∧ c_out_b < u_f v
        · rw [@decide_eq_true _ (Classical.propDecidable _) ⟨hp.1, (hSwapOut_iff v).2.mpr hp.2⟩,
              @decide_eq_true _ (Classical.propDecidable _) hp]
        · rw [@decide_eq_false _ (Classical.propDecidable _)
                (fun h => hp ⟨h.1, (hSwapOut_iff v).2.mp h.2⟩),
              @decide_eq_false _ (Classical.propDecidable _) hp]
      exact hEmitCast t _ _ _ _ _ _ hA_eq hBp_eq hCutOut_eq

    have hC16 : ∀ f : Finset (Fin N_tot), (f : Set (Fin N_tot)) ⊆ Set.range inGuardOut →
        ((∃ f_R : Finset (Fin R_out.n), R_out.isBdryFace f_R ∧ f = f_R.image φ_Rout) ↔
         ∃ tp ∈ pfgsSecTris K_f u_f c_out_b,
           f = ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot))) := by
      intro f hf_sub
      constructor
      · rintro ⟨f_R, hfR_bdry, rfl⟩
        obtain ⟨tp', htp', hfR_eq, _⟩ :=
          (hCut_outg.2.2.2.2.2.2.2.2.2.2.2.2.2 f_R).mp ⟨hfR_bdry, hC11 f_R hfR_bdry⟩
        let tp := ((Fin.cast hLenOut tp'.1.1, Fin.cast hLenOut tp'.1.2.1, Fin.cast hLenOut tp'.1.2.2), tp'.2)
        have htp : tp ∈ pfgsSecTris K_f u_f c_out_b := by
          rw [hSecEq_Rout]
          exact List.mem_map_of_mem htp'
        refine ⟨tp, htp, ?_⟩
        rw [hfR_eq]
        simp only [Finset.image_insert, Finset.image_singleton]
        have hz0 : φ_Rout ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩ =
            inGuardOut tp.1.1 := by
          dsimp [φ_Rout, tp]; rw [dif_pos tp'.1.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        have hz1 : φ_Rout ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩ =
            inGuardOut tp.1.2.1 := by
          dsimp [φ_Rout, tp]; rw [dif_pos tp'.1.2.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        have hz2 : φ_Rout ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩ =
            inGuardOut tp.1.2.2 := by
          dsimp [φ_Rout, tp]; rw [dif_pos tp'.1.2.2.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        rw [hz0, hz1, hz2]
      · rintro ⟨tp, htp, rfl⟩
        rw [hSecEq_Rout, List.mem_map] at htp
        rcases htp with ⟨tp', htp', rfl⟩
        obtain ⟨hfR_bdry, _⟩ := hSecTriToBdryAndTet K_f u_f c_out_g hCut_outg tp' htp'
        let z₀ : Fin R_out.n := ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
        let z₁ : Fin R_out.n := ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
        let z₂ : Fin R_out.n := ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
        refine ⟨{z₀, z₁, z₂}, hfR_bdry, ?_⟩
        simp only [Finset.image_insert, Finset.image_singleton]
        have hz0 : φ_Rout z₀ = inGuardOut (Fin.cast hLenOut tp'.1.1) := by
          dsimp [φ_Rout, z₀]; rw [dif_pos tp'.1.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        have hz1 : φ_Rout z₁ = inGuardOut (Fin.cast hLenOut tp'.1.2.1) := by
          dsimp [φ_Rout, z₁]; rw [dif_pos tp'.1.2.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        have hz2 : φ_Rout z₂ = inGuardOut (Fin.cast hLenOut tp'.1.2.2) := by
          dsimp [φ_Rout, z₂]; rw [dif_pos tp'.1.2.2.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
        rw [hz0, hz1, hz2]

    have hC17 : ∀ tp ∈ pfgsSecTris K_f u_f c_out_b, ∀ t_R ∈ R_out.tets,
        ({inGuardOut tp.1.1, inGuardOut tp.1.2.1, inGuardOut tp.1.2.2} : Finset (Fin N_tot)) ⊆
          zhTetFinset (pbtcMapTet φ_Rout t_R) →
        if tp.2 then
          zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
            (inGuardOut tp.1.1) (inGuardOut tp.1.2.2) (inGuardOut tp.1.2.1) = true
        else
          zhTetHasOrientedFace (pbtcMapTet φ_Rout t_R)
            (inGuardOut tp.1.1) (inGuardOut tp.1.2.1) (inGuardOut tp.1.2.2) = true := by
      intro tp htp t_R ht_R hSub
      rw [hSecEq_Rout, List.mem_map] at htp
      rcases htp with ⟨tp', htp', rfl⟩
      obtain ⟨hfR_bdry, t', ht', hfR_sub, hOri⟩ :=
        hSecTriToBdryAndTet K_f u_f c_out_g hCut_outg tp' htp'
      let z₀ : Fin R_out.n := ⟨tp'.1.1.val, Nat.lt_of_lt_of_le tp'.1.1.isLt (Nat.le_add_right _ _)⟩
      let z₁ : Fin R_out.n := ⟨tp'.1.2.1.val, Nat.lt_of_lt_of_le tp'.1.2.1.isLt (Nat.le_add_right _ _)⟩
      let z₂ : Fin R_out.n := ⟨tp'.1.2.2.val, Nat.lt_of_lt_of_le tp'.1.2.2.isLt (Nat.le_add_right _ _)⟩
      have hz0 : φ_Rout z₀ = inGuardOut (Fin.cast hLenOut tp'.1.1) := by
        dsimp [φ_Rout, z₀]; rw [dif_pos tp'.1.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
      have hz1 : φ_Rout z₁ = inGuardOut (Fin.cast hLenOut tp'.1.2.1) := by
        dsimp [φ_Rout, z₁]; rw [dif_pos tp'.1.2.1.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
      have hz2 : φ_Rout z₂ = inGuardOut (Fin.cast hLenOut tp'.1.2.2) := by
        dsimp [φ_Rout, z₂]; rw [dif_pos tp'.1.2.2.isLt]; exact congrArg inGuardOut (Fin.ext rfl)
      have hfR_sub_tR : ({z₀, z₁, z₂} : Finset (Fin R_out.n)) ⊆ zhTetFinset t_R := by
        intro z hz
        have hφz : φ_Rout z ∈ zhTetFinset (pbtcMapTet φ_Rout t_R) := by
          apply hSub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> simp [hz0, hz1, hz2]
        rw [hTetFinset_map, Finset.mem_image] at hφz
        rcases hφz with ⟨w, hw, hweq⟩
        exact hφRout_inj hweq ▸ hw
      have ht_eq : t_R = t' :=
        hLen1_eq hfR_bdry.2 ht_R (decide_eq_true hfR_sub_tR) ht' (decide_eq_true hfR_sub)
      subst ht_eq
      rw [← hz0, ← hz1, ← hz2]
      have hz0_in : z₀ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      have hz1_in : z₁ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      have hz2_in : z₂ ∈ zhTetFinset t_R := hfR_sub_tR (by simp)
      cases hp' : tp'.2
      · simp only [Bool.false_eq_true, ↓reduceIte, hp'] at hOri ⊢
        rw [hOri_map_injOn φ_Rout t_R z₀ z₁ z₂ hφRout_inj.injOn hz0_in hz1_in hz2_in]
        exact hOri
      · simp only [↓reduceIte, hp'] at hOri ⊢
        rw [hOri_map_injOn φ_Rout t_R z₀ z₂ z₁ hφRout_inj.injOn hz0_in hz2_in hz1_in]
        exact hOri

    
    have hπ1_single : ∀ x : Fin N_tot,
        π₁_f (Pi.single x 1) =
          pfgsVertCarr K_f N_raw N_pos u_f c_in_g c_in_b c_out_b c_out_g π_raw π_pos x := by
      dsimp only [π₁_f, N_tot]
      unfold pfgsSpliceProj
      intro x
      rw [Fintype.linearCombination_apply_single, one_smul]

    have hπ1_orig_eq : ∀ z : Fin R_in.n,
        kstIsCut K_f (-u_f) (-c_in_g) z = false →
        π₁_f (Pi.single (φ_Rin z) 1) = kstIotaCarr K_f (-u_f) (-c_in_g) (Pi.single z 1) := by
      intro z hNotCut
      unfold kstIsCut at hNotCut
      have hnlt : ¬ (z.val < cutRin.length) := of_decide_eq_false hNotCut
      rw [hπ1_single (φ_Rin z), hKstIota_single K_f (-u_f) (-c_in_g) z]
      dsimp only [φ_Rin]
      rw [dif_neg hnlt]
      have hlt_orig : z.val - cutRin.length < origRin.length := by
        have hz : z.val < cutRin.length + origRin.length := z.isLt
        omega
      unfold pfgsVertCarr kstVertCarrier
      dsimp only [inOrigIn, pfgsInOrigIn]
      trans Pi.single ((kstOrigVerts K_f (-u_f) (-c_in_g))[z.val - cutRin.length]'hlt_orig) (1 : ℝ)
      · exact dif_pos hlt_orig
      · symm
        have hnlt' : ¬ ((z : Fin (kstNumVerts K_f (-u_f) (-c_in_g))).val <
            (kstCutEdges K_f (-u_f) (-c_in_g)).length) := hnlt
        exact dif_neg hnlt'

    have hImgSimplex_eq : ∀ f_R : Finset (Fin R_in.n),
        (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) →
        π₁_f '' zhSimplexCarrier N_tot (f_R.image φ_Rin) =
          kstIotaCarr K_f (-u_f) (-c_in_g) '' zhSimplexCarrier R_in.n f_R := by
      intro f_R hNoCut
      let L : (Fin R_in.n → ℝ) →ₗ[ℝ] (Fin N_tot → ℝ) :=
        Fintype.linearCombination ℝ (fun z : Fin R_in.n => Pi.single (φ_Rin z) (1 : ℝ))
      have hL_single : ∀ z : Fin R_in.n, L (Pi.single z 1) = Pi.single (φ_Rin z) (1 : ℝ) := by
        dsimp only [L]
        intro z
        rw [Fintype.linearCombination_apply_single, one_smul]
      have hπ1_L : ∀ w_R ∈ zhSimplexCarrier R_in.n f_R,
          π₁_f (L w_R) = kstIotaCarr K_f (-u_f) (-c_in_g) w_R := by
        intro w_R hw_R
        have hw_eq : w_R = ∑ z ∈ f_R, w_R z • Pi.single z (1 : ℝ) := by
          ext i
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases his : i ∈ f_R
          · simp [his]
          · simp [his, hw_R.2.2 i his]
        conv_lhs => rw [hw_eq]
        conv_rhs => rw [hw_eq]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [map_smul, map_smul, map_smul, hL_single z, hπ1_orig_eq z (hNoCut z hz)]
      ext w
      constructor
      · rintro ⟨w_N, hw_N, rfl⟩
        let w_R : Fin R_in.n → ℝ := fun z => if z ∈ f_R then w_N (φ_Rin z) else 0
        have hw_R_mem : w_R ∈ zhSimplexCarrier R_in.n f_R := by
          refine ⟨fun z => ?_, ?_, fun z hz => if_neg hz⟩
          · dsimp [w_R]; split_ifs with hz
            · exact hw_N.1 (φ_Rin z)
            · norm_num
          · have hsub : ∑ z ∈ f_R, w_R z = ∑ z : Fin R_in.n, w_R z :=
              Finset.sum_subset (Finset.subset_univ f_R) fun z _ hz => if_neg hz
            rw [← hsub]
            have hcongr : ∑ z ∈ f_R, w_R z = ∑ z ∈ f_R, w_N (φ_Rin z) :=
              Finset.sum_congr rfl fun z hz => if_pos hz
            rw [hcongr, ← Finset.sum_image (fun x _ y _ h => hφRin_inj h)]
            have hsubN : ∑ y ∈ f_R.image φ_Rin, w_N y = ∑ y : Fin N_tot, w_N y :=
              Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hw_N.2.2 y hy
            rw [hsubN, hw_N.2.1]
        have hLw_eq : L w_R = w_N := by
          have hwR_sum : w_R = ∑ z ∈ f_R, w_N (φ_Rin z) • Pi.single z (1 : ℝ) := by
            ext z
            rw [Finset.sum_apply]
            simp only [w_R, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
            by_cases hz : z ∈ f_R
            · simp [hz]
            · simp [hz]
          have hwN_sum : w_N = ∑ y ∈ f_R.image φ_Rin, w_N y • Pi.single y (1 : ℝ) := by
            ext y
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
            by_cases hy : y ∈ f_R.image φ_Rin
            · simp [hy]
            · simp [hy, hw_N.2.2 y hy]
          conv_lhs => rw [hwR_sum, map_sum]
          conv_rhs => rw [hwN_sum, Finset.sum_image (fun x _ y _ h => hφRin_inj h)]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_smul, hL_single z]
        refine ⟨w_R, hw_R_mem, ?_⟩
        rw [← hπ1_L w_R hw_R_mem, hLw_eq]
      · rintro ⟨w_R, hw_R, rfl⟩
        have hLw_mem : L w_R ∈ zhSimplexCarrier N_tot (f_R.image φ_Rin) :=
          hLin_maps_simplex L f_R (f_R.image φ_Rin) w_R hw_R fun z hz => by
            rw [hL_single z]
            exact hSingle_mem (Finset.mem_image_of_mem φ_Rin hz)
        exact ⟨L w_R, hLw_mem, hπ1_L w_R hw_R⟩

    have hC18 : {w : Fin K_f.n → ℝ | ∃ f_R : Finset (Fin R_in.n),
        R_in.isBdryFace f_R ∧
        (∀ z ∈ f_R, kstIsCut K_f (-u_f) (-c_in_g) z = false) ∧
        w ∈ π₁_f '' zhSimplexCarrier N_tot (f_R.image φ_Rin)} = K_f.bdryCarrier := by
      ext w
      constructor
      · rintro ⟨f_R, hf_R, hNoCut, hw_img⟩
        rw [hImgSimplex_eq f_R hNoCut] at hw_img
        rcases hCut_ing.2.2.2.2.2.2.2.2.2.2.2.1 f_R hf_R with hAllCut | ⟨_, f_M, hf_M, _, hEqM⟩
        · exfalso
          obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hf_R.1]; decide)
          exact Bool.false_ne_true ((hNoCut z₀ hz₀).symm.trans (hAllCut z₀ hz₀))
        · rw [hEqM] at hw_img
          exact ⟨f_M, hf_M, hw_img⟩
      · rintro ⟨f_M, hf_M, hw_fM⟩
        have hGtNeg : ∀ v ∈ f_M, -c_in_g < (-u_f) v := by
          intro v hv
          simp only [Pi.neg_apply, neg_lt_neg_iff]
          exact hBdryKf_lt f_M hf_M v hv
        obtain ⟨f_R, hf_R, hNoCut, hEqM⟩ :=
          hCut_ing.2.2.2.2.2.2.2.2.2.2.2.2.1 f_M hf_M hGtNeg
        refine ⟨f_R, hf_R, hNoCut, ?_⟩
        rw [hImgSimplex_eq f_R hNoCut, hEqM]
        exact hw_fM

    exact ⟨φ_Rin, φ_Rout, hφRin_inj, hφRout_inj, hMapRin, hMapRout,
      hφRin_ranges.1, hφRin_ranges.2, hφRout_ranges.1, hφRout_ranges.2,
      hPure_in.1, hPure_out.1, hC11, hPure_in.2.1, hPure_out.2.1,
      hC14, hC15, hC16, hC17, hC18⟩

  exact ⟨hCollarBoth.1, hCollarBoth.2, hRemnants⟩


theorem pecs_pos_bdry_faces_closed_and_edge_chain_rev (N_raw N_pos : ZHCombMan3)
    (π_pos : (Fin N_pos.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ)) :
    IsFC1CombMan3 N_pos →
    Set.InjOn π_pos N_pos.carrier →
    (((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
     ∀ S : Finset (Fin N_pos.n), N_pos.isBdryFace S →
       ∃! f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
         f ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriFinset f = S) ∧
    (∀ x y : Fin N_pos.n, x ≠ y →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ x ∈ f_N ∧ y ∈ f_N) →
      (∃! f₁ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₁ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₁ x y = true) ∧
      (∃! f₂ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₂ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₂ y x = true)) ∧
    (∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse) :=
by
  intro hFC1 hInj_pos
  have hClassDec : ∀ {P : Prop}, @decide P (Classical.propDecidable P) = true ↔ P :=
    fun {P} => @decide_eq_true_iff P (Classical.propDecidable P)
  
  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
  have hDistinct_card3 : ∀ {n₀ : ℕ} {a b c : Fin n₀},
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin n₀)).card = 3 := by
    intro n₀ a b c hab hac hbc
    have ha : a ∉ ({b, c} : Finset (Fin n₀)) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset (Fin n₀)) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
  have hCard3_distinct : ∀ {n₀ : ℕ} {a b c : Fin n₀},
      ({a, b, c} : Finset (Fin n₀)).card = 3 → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro n₀ a b c h3
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c} : Finset (Fin n₀)) = {a, a, c} := by ext z; simp
      rw [← hsub] at h3
      have hle : ({a, c} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({a, b} : Finset (Fin n₀)) = {a, b, a} := by ext z; simp; tauto
      rw [← hsub] at h3
      have hle : ({a, b} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
    · have hsub : ({a, b} : Finset (Fin n₀)) = {a, b, b} := by ext z; simp
      rw [← hsub] at h3
      have hle : ({a, b} : Finset (Fin n₀)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      omega
  have hTetFacesProps : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      ∀ f ∈ pfgsTetOrientedFaces t,
        (pbtcTriFinset f).card = 3 ∧
        pbtcTriFinset f ⊆ zhTetFinset t ∧
        zhTetHasOrientedFace t f.1 f.2.1 f.2.2 = true := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ h4 f hf
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
    simp only [pfgsTetOrientedFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨hDistinct_card3 hne12 hne13 hne23, ?_, ?_⟩
      · intro u hu; simp [pbtcTriFinset, zhTetFinset] at hu ⊢; tauto
      · unfold zhTetHasOrientedFace zhEvenCycle3; simp
    · refine ⟨hDistinct_card3 hne03 hne02 hne23.symm, ?_, ?_⟩
      · intro u hu; simp [pbtcTriFinset, zhTetFinset] at hu ⊢; tauto
      · unfold zhTetHasOrientedFace zhEvenCycle3; simp
    · refine ⟨hDistinct_card3 hne01 hne03 hne13, ?_, ?_⟩
      · intro u hu; simp [pbtcTriFinset, zhTetFinset] at hu ⊢; tauto
      · unfold zhTetHasOrientedFace zhEvenCycle3; simp
    · refine ⟨hDistinct_card3 hne02 hne01 hne12.symm, ?_, ?_⟩
      · intro u hu; simp [pbtcTriFinset, zhTetFinset] at hu ⊢; tauto
      · unfold zhTetHasOrientedFace zhEvenCycle3; simp
  have hTetFaceFiber : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      ∀ S : Finset (Fin n₀), S.card = 3 →
        (¬ S ⊆ zhTetFinset t →
          (pfgsTetOrientedFaces t).filter (fun f => decide (pbtcTriFinset f = S)) = []) ∧
        (S ⊆ zhTetFinset t →
          ∃ f, (pfgsTetOrientedFaces t).filter (fun f' => decide (pbtcTriFinset f' = S)) = [f]) := by
    rintro n₀ ⟨v₀, v₁, v₂, v₃⟩ h4 S hS3
    constructor
    · intro hNotSub
      rw [List.filter_eq_nil_iff]
      intro f hf hdec
      have hEq : pbtcTriFinset f = S := of_decide_eq_true hdec
      exact hNotSub (hEq ▸ (hTetFacesProps (v₀, v₁, v₂, v₃) h4 f hf).2.1)
    · intro hSub
      obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
      have hNotAll : ¬ (v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧ v₃ ∈ S) := by
        rintro ⟨h0, h1, h2, h3⟩
        have hAllSub : zhTetFinset (v₀, v₁, v₂, v₃) ⊆ S := by
          intro u hu
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hAllSub
        omega
      by_cases hv0 : v₀ ∈ S
      · by_cases hv1 : v₁ ∈ S
        · by_cases hv2 : v₂ ∈ S
          · have hv3 : v₃ ∉ S := fun hv3 => hNotAll ⟨hv0, hv1, hv2, hv3⟩
            have hSub3 : S ⊆ ({v₀, v₂, v₁} : Finset (Fin n₀)) := by
              intro u hu
              have hut := hSub hu
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
              rcases hut with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd hu hv3
            have hEq3 : pbtcTriFinset (v₀, v₂, v₁) = S :=
              (Finset.eq_of_subset_of_card_le hSub3
                (by rw [show ({v₀, v₂, v₁} : Finset (Fin n₀)).card = 3 from
                  hDistinct_card3 hne02 hne01 hne12.symm, hS3])).symm
            have hNe0 : pbtcTriFinset (v₁, v₂, v₃) ≠ S := fun h => hv3 (h ▸ by simp [pbtcTriFinset])
            have hNe1 : pbtcTriFinset (v₀, v₃, v₂) ≠ S := fun h => hv3 (h ▸ by simp [pbtcTriFinset])
            have hNe2 : pbtcTriFinset (v₀, v₁, v₃) ≠ S := fun h => hv3 (h ▸ by simp [pbtcTriFinset])
            exact ⟨(v₀, v₂, v₁), by simp [pfgsTetOrientedFaces, hEq3, hNe0, hNe1, hNe2]⟩
          · have hSub2 : S ⊆ ({v₀, v₁, v₃} : Finset (Fin n₀)) := by
              intro u hu
              have hut := hSub hu
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
              rcases hut with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hu hv2
              · simp
            have hEq2 : pbtcTriFinset (v₀, v₁, v₃) = S :=
              (Finset.eq_of_subset_of_card_le hSub2
                (by rw [show ({v₀, v₁, v₃} : Finset (Fin n₀)).card = 3 from
                  hDistinct_card3 hne01 hne03 hne13, hS3])).symm
            have hNe0 : pbtcTriFinset (v₁, v₂, v₃) ≠ S := fun h => hv2 (h ▸ by simp [pbtcTriFinset])
            have hNe1 : pbtcTriFinset (v₀, v₃, v₂) ≠ S := fun h => hv2 (h ▸ by simp [pbtcTriFinset])
            have hNe3 : pbtcTriFinset (v₀, v₂, v₁) ≠ S := fun h => hv2 (h ▸ by simp [pbtcTriFinset])
            exact ⟨(v₀, v₁, v₃), by simp [pfgsTetOrientedFaces, hEq2, hNe0, hNe1, hNe3]⟩
        · have hSub1 : S ⊆ ({v₀, v₃, v₂} : Finset (Fin n₀)) := by
            intro u hu
            have hut := hSub hu
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
            rcases hut with rfl | rfl | rfl | rfl
            · simp
            · exact absurd hu hv1
            · simp
            · simp
          have hEq1 : pbtcTriFinset (v₀, v₃, v₂) = S :=
            (Finset.eq_of_subset_of_card_le hSub1
              (by rw [show ({v₀, v₃, v₂} : Finset (Fin n₀)).card = 3 from
                hDistinct_card3 hne03 hne02 hne23.symm, hS3])).symm
          have hNe0 : pbtcTriFinset (v₁, v₂, v₃) ≠ S := fun h => hv1 (h ▸ by simp [pbtcTriFinset])
          have hNe2 : pbtcTriFinset (v₀, v₁, v₃) ≠ S := fun h => hv1 (h ▸ by simp [pbtcTriFinset])
          have hNe3 : pbtcTriFinset (v₀, v₂, v₁) ≠ S := fun h => hv1 (h ▸ by simp [pbtcTriFinset])
          exact ⟨(v₀, v₃, v₂), by simp [pfgsTetOrientedFaces, hEq1, hNe0, hNe2, hNe3]⟩
      · have hSub0 : S ⊆ ({v₁, v₂, v₃} : Finset (Fin n₀)) := by
          intro u hu
          have hut := hSub hu
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hut
          rcases hut with rfl | rfl | rfl | rfl
          · exact absurd hu hv0
          · simp
          · simp
          · simp
        have hEq0 : pbtcTriFinset (v₁, v₂, v₃) = S :=
          (Finset.eq_of_subset_of_card_le hSub0
            (by rw [show ({v₁, v₂, v₃} : Finset (Fin n₀)).card = 3 from
              hDistinct_card3 hne12 hne13 hne23, hS3])).symm
        have hNe1 : pbtcTriFinset (v₀, v₃, v₂) ≠ S := fun h => hv0 (h ▸ by simp [pbtcTriFinset])
        have hNe2 : pbtcTriFinset (v₀, v₁, v₃) ≠ S := fun h => hv0 (h ▸ by simp [pbtcTriFinset])
        have hNe3 : pbtcTriFinset (v₀, v₂, v₁) ≠ S := fun h => hv0 (h ▸ by simp [pbtcTriFinset])
        exact ⟨(v₁, v₂, v₃), by simp [pfgsTetOrientedFaces, hEq0, hNe1, hNe2, hNe3]⟩
  have hFlatMapFiber : ∀ (L : List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)),
      (∀ t ∈ L, (zhTetFinset t).card = 4) →
      ∀ S : Finset (Fin N_pos.n), S.card = 3 →
        (L.flatMap pfgsTetOrientedFaces).filter (fun f => decide (pbtcTriFinset f = S)) =
        (L.filter (fun t => decide (S ⊆ zhTetFinset t))).flatMap
          (fun t => (pfgsTetOrientedFaces t).filter (fun f => decide (pbtcTriFinset f = S))) := by
    intro L hL4 S hS3
    induction L with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, List.filter_append, ih (fun t' ht' => hL4 t' (List.mem_cons_of_mem _ ht'))]
      by_cases hSub : S ⊆ zhTetFinset t
      · simp [List.filter, hSub]
      · rw [(hTetFaceFiber t (hL4 t (List.mem_cons_self)) S hS3).1 hSub]
        simp [List.filter, hSub]

  
  let allFaces := N_pos.tets.flatMap pfgsTetOrientedFaces
  let isBF : (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) → Bool :=
    fun f => @decide (N_pos.isBdryFace {f.1, f.2.1, f.2.2}) (Classical.propDecidable _)
  have hBdryEq : pfgsOrientedBdryFaces N_pos = allFaces.filter isBF := rfl
  have hBdryFiberSingleton : ∀ S : Finset (Fin N_pos.n), N_pos.isBdryFace S →
      ∃ f₀, (pfgsOrientedBdryFaces N_pos).filter (fun f => decide (pbtcTriFinset f = S)) = [f₀] := by
    intro S hBS
    have hLen1 : (N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t))).length = 1 := hBS.2
    cases hFilt : N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t)) with
    | nil => rw [hFilt] at hLen1; simp at hLen1
    | cons t₀ tl =>
      cases tl with
      | cons _ _ => rw [hFilt] at hLen1; simp at hLen1
      | nil =>
        have ht₀_mem : t₀ ∈ N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t)) := by
          rw [hFilt]; simp
        rcases List.mem_filter.mp ht₀_mem with ⟨ht₀, hSub₀_dec⟩
        have hSub₀ : S ⊆ zhTetFinset t₀ := of_decide_eq_true hSub₀_dec
        obtain ⟨f₀, hf₀⟩ := (hTetFaceFiber t₀ (hFC1.2.2.1 t₀ ht₀) S hBS.1).2 hSub₀
        refine ⟨f₀, ?_⟩
        rw [hBdryEq, List.filter_filter]
        have hCongr : allFaces.filter (fun f => decide (pbtcTriFinset f = S) && isBF f) =
            allFaces.filter (fun f => decide (pbtcTriFinset f = S)) := by
          refine List.filter_congr fun f _ => ?_
          by_cases hEq : pbtcTriFinset f = S
          · have hBf : isBF f = true := by
              dsimp only [isBF]
              rw [hClassDec]
              change N_pos.isBdryFace (pbtcTriFinset f)
              rwa [hEq]
            simp [hEq, hBf]
          · simp [hEq]
        rw [hCongr]
        dsimp only [allFaces]
        rw [hFlatMapFiber N_pos.tets hFC1.2.2.1 S hBS.1, hFilt, List.flatMap_singleton, hf₀]
  have hUniqueLift : ∀ S : Finset (Fin N_pos.n), N_pos.isBdryFace S →
      ∃! f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriFinset f = S := by
    intro S hBS
    obtain ⟨f₀, hf₀⟩ := hBdryFiberSingleton S hBS
    have hf₀_mem : f₀ ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f => decide (pbtcTriFinset f = S)) := by
      rw [hf₀]; simp
    rcases List.mem_filter.mp hf₀_mem with ⟨hf₀_B, hf₀_S⟩
    refine ⟨f₀, ⟨hf₀_B, of_decide_eq_true hf₀_S⟩, ?_⟩
    rintro f' ⟨hf'_B, hf'_S⟩
    have hf'_mem : f' ∈ (pfgsOrientedBdryFaces N_pos).filter (fun f => decide (pbtcTriFinset f = S)) :=
      List.mem_filter.mpr ⟨hf'_B, decide_eq_true hf'_S⟩
    rw [hf₀, List.mem_singleton] at hf'_mem
    exact hf'_mem
  have hBdryFiberLe1 : ∀ S : Finset (Fin N_pos.n),
      ((pfgsOrientedBdryFaces N_pos).filter (fun f => decide (pbtcTriFinset f = S))).length ≤ 1 := by
    intro S
    by_cases hBS : N_pos.isBdryFace S
    · obtain ⟨f₀, hf₀⟩ := hBdryFiberSingleton S hBS
      rw [hf₀]; simp
    · have hNil : (pfgsOrientedBdryFaces N_pos).filter (fun f => decide (pbtcTriFinset f = S)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hdec
        have hEq : pbtcTriFinset f = S := of_decide_eq_true hdec
        rw [hBdryEq, List.mem_filter] at hf
        have hBf : N_pos.isBdryFace (pbtcTriFinset f) := hClassDec.mp hf.2
        exact hBS (hEq ▸ hBf)
      rw [hNil]; simp
  have hNodupFromLe1 : ∀ (M : List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)),
      (∀ S, (M.filter (fun f => decide (pbtcTriFinset f = S))).length ≤ 1) →
      (M.map pbtcTriFinset).Nodup := by
    intro M hLe
    induction M with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (fun S => ?_)⟩
      · intro hMem
        rcases List.mem_map.mp hMem with ⟨b, hb, hba⟩
        have hb_filt : b ∈ as.filter (fun f => decide (pbtcTriFinset f = pbtcTriFinset a)) :=
          List.mem_filter.mpr ⟨hb, decide_eq_true hba⟩
        have hpos : 0 < (as.filter (fun f => decide (pbtcTriFinset f = pbtcTriFinset a))).length :=
          List.length_pos_of_mem hb_filt
        have htop := hLe (pbtcTriFinset a)
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at htop
        omega
      · have htop := hLe S
        by_cases ha : pbtcTriFinset a = S
        · simp only [List.filter_cons, ha, decide_true, ↓reduceIte, List.length_cons] at htop
          omega
        · have hdec : decide (pbtcTriFinset a = S) = false := decide_eq_false ha
          simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte] at htop
          exact htop
  have hConj1 : ((pfgsOrientedBdryFaces N_pos).map pbtcTriFinset).Nodup ∧
      ∀ S : Finset (Fin N_pos.n), N_pos.isBdryFace S →
        ∃! f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
          f ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriFinset f = S :=
    ⟨hNodupFromLe1 _ hBdryFiberLe1, hUniqueLift⟩

  
  have hDirEdgeMem : ∀ {n₀ : ℕ} (f : Fin n₀ × Fin n₀ × Fin n₀) (a b : Fin n₀),
      pbtcTriHasDirEdge f a b = true → a ∈ pbtcTriFinset f ∧ b ∈ pbtcTriFinset f := by
    intro n₀ f a b h
    unfold pbtcTriHasDirEdge at h
    unfold pbtcTriFinset
    rw [decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hSingleTetSymm : ∀ (t : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n),
      (zhTetFinset t).card = 4 →
      ∀ x y : Fin N_pos.n, x ≠ y →
        ((pfgsTetOrientedFaces t).filter (fun f => pbtcTriHasDirEdge f x y)).length =
        ((pfgsTetOrientedFaces t).filter (fun f => pbtcTriHasDirEdge f y x)).length := by
    rintro ⟨v₀, v₁, v₂, v₃⟩ h4 x y hxy
    by_cases hxy_in : x ∈ zhTetFinset (v₀, v₁, v₂, v₃) ∧ y ∈ zhTetFinset (v₀, v₁, v₂, v₃)
    · obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
      rcases hxy_in with ⟨hx, hy⟩
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | simp [pfgsTetOrientedFaces, pbtcTriHasDirEdge,
            hne01, hne01.symm, hne02, hne02.symm, hne03, hne03.symm,
            hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm]
    · have hNil1 : (pfgsTetOrientedFaces (v₀, v₁, v₂, v₃)).filter
          (fun f => pbtcTriHasDirEdge f x y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hdec
        rcases hDirEdgeMem f x y hdec with ⟨hx, hy⟩
        have hSub := (hTetFacesProps (v₀, v₁, v₂, v₃) h4 f hf).2.1
        exact hxy_in ⟨hSub hx, hSub hy⟩
      have hNil2 : (pfgsTetOrientedFaces (v₀, v₁, v₂, v₃)).filter
          (fun f => pbtcTriHasDirEdge f y x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hdec
        rcases hDirEdgeMem f y x hdec with ⟨hy, hx⟩
        have hSub := (hTetFacesProps (v₀, v₁, v₂, v₃) h4 f hf).2.1
        exact hxy_in ⟨hSub hx, hSub hy⟩
      rw [hNil1, hNil2]
  have hAllFacesSymm : ∀ x y : Fin N_pos.n, x ≠ y →
      (allFaces.filter (fun f => pbtcTriHasDirEdge f x y)).length =
      (allFaces.filter (fun f => pbtcTriHasDirEdge f y x)).length := by
    intro x y hxy
    dsimp only [allFaces]
    have hInd : ∀ (L : List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)),
        (∀ t ∈ L, (zhTetFinset t).card = 4) →
        ((L.flatMap pfgsTetOrientedFaces).filter (fun f => pbtcTriHasDirEdge f x y)).length =
        ((L.flatMap pfgsTetOrientedFaces).filter (fun f => pbtcTriHasDirEdge f y x)).length := by
      intro L hL4
      induction L with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.filter_append,
          List.length_append, List.length_append,
          hSingleTetSymm t (hL4 t List.mem_cons_self) x y hxy,
          ih (fun t' ht' => hL4 t' (List.mem_cons_of_mem _ ht'))]
    exact hInd N_pos.tets hFC1.2.2.1
  have hPartBool : ∀ {α : Type} (M : List α) (b p : α → Bool),
      (M.filter p).length =
      ((M.filter b).filter p).length + ((M.filter (fun z => !b z)).filter p).length := by
    intro α M b p
    induction M with
    | nil => rfl
    | cons hd tl ih =>
      cases h1 : b hd <;> cases h2 : p hd <;>
        simp only [List.filter, h1, h2, Bool.not_true, Bool.not_false, List.length_cons, ih] <;>
        omega
  have hFiberLen : ∀ (K : List (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)),
      K.length = ∑ S : Finset (Fin N_pos.n),
        (K.filter (fun f => decide (pbtcTriFinset f = S))).length := by
    intro K
    induction K with
    | nil => simp
    | cons hd tl ih =>
      have hstep : ∀ S : Finset (Fin N_pos.n),
          ((hd :: tl).filter (fun f => decide (pbtcTriFinset f = S))).length =
          (if pbtcTriFinset hd = S then 1 else 0) +
            (tl.filter (fun f => decide (pbtcTriFinset f = S))).length := by
        intro S
        by_cases h : pbtcTriFinset hd = S <;> simp [List.filter, h, Nat.add_comm]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← ih, List.length_cons]
      have h1 : (∑ S : Finset (Fin N_pos.n), if pbtcTriFinset hd = S then (1 : ℕ) else 0) = 1 := by
        simp [Finset.sum_ite_eq]
      omega
  have hOriRot : ∀ (t : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)
      (a b c : Fin N_pos.n),
      zhTetHasOrientedFace t b c a = zhTetHasOrientedFace t a b c := by
    intro t a b c
    have hCyc : ∀ p q r : Fin N_pos.n, zhEvenCycle3 p q r b c a = zhEvenCycle3 p q r a b c := by
      intro p q r
      unfold zhEvenCycle3
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      tauto
    unfold zhTetHasOrientedFace
    rw [hCyc, hCyc, hCyc, hCyc]
  have hFilterComm : ∀ {α : Type} (M : List α) (p q : α → Bool),
      (M.filter p).filter q = (M.filter q).filter p := by
    intro α M p q
    rw [List.filter_filter, List.filter_filter]
    congr 1; ext z; exact Bool.and_comm _ _
  have hSymm : ∀ x y : Fin N_pos.n, x ≠ y →
      ((pfgsOrientedBdryFaces N_pos).filter (fun f => pbtcTriHasDirEdge f x y)).length =
      ((pfgsOrientedBdryFaces N_pos).filter (fun f => pbtcTriHasDirEdge f y x)).length := by
    intro x y hxy
    let intFaces := allFaces.filter (fun f => !isBF f)
    have hSplitXY := hPartBool allFaces isBF (fun f => pbtcTriHasDirEdge f x y)
    have hSplitYX := hPartBool allFaces isBF (fun f => pbtcTriHasDirEdge f y x)
    have hIntSymm : (intFaces.filter (fun f => pbtcTriHasDirEdge f x y)).length =
        (intFaces.filter (fun f => pbtcTriHasDirEdge f y x)).length := by
      rw [hFiberLen (intFaces.filter (fun f => pbtcTriHasDirEdge f x y)),
          hFiberLen (intFaces.filter (fun f => pbtcTriHasDirEdge f y x))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hFilterComm intFaces (fun f => pbtcTriHasDirEdge f x y) (fun f => decide (pbtcTriFinset f = S)),
          hFilterComm intFaces (fun f => pbtcTriHasDirEdge f y x) (fun f => decide (pbtcTriFinset f = S))]
      let F_S := intFaces.filter (fun f => decide (pbtcTriFinset f = S))
      change (F_S.filter (fun f => pbtcTriHasDirEdge f x y)).length =
        (F_S.filter (fun f => pbtcTriHasDirEdge f y x)).length
      cases hFS : F_S with
      | nil => rfl
      | cons f₀ tl =>
        have hf₀_FS : f₀ ∈ F_S := by rw [hFS]; simp
        rcases List.mem_filter.mp hf₀_FS with ⟨hf₀_int, hf₀_S_dec⟩
        have hf₀_S : pbtcTriFinset f₀ = S := of_decide_eq_true hf₀_S_dec
        rcases List.mem_filter.mp hf₀_int with ⟨hf₀_all, hf₀_notB⟩
        have hNotBdryS : ¬ N_pos.isBdryFace S := by
          intro hBS
          have hBf : isBF f₀ = true := by
            dsimp only [isBF]
            rw [hClassDec]
            change N_pos.isBdryFace (pbtcTriFinset f₀)
            rwa [hf₀_S]
          rw [hBf] at hf₀_notB
          contradiction
        rcases List.mem_flatMap.mp hf₀_all with ⟨t₀, ht₀, hf₀_t₀⟩
        obtain ⟨hf₀_card3, hf₀_sub, _⟩ := hTetFacesProps t₀ (hFC1.2.2.1 t₀ ht₀) f₀ hf₀_t₀
        have hS_card : S.card = 3 := hf₀_S ▸ hf₀_card3
        have hS_sub : S ⊆ zhTetFinset t₀ := hf₀_S ▸ hf₀_sub
        have hFS_eq_all : F_S = allFaces.filter (fun f => decide (pbtcTriFinset f = S)) := by
          dsimp only [F_S, intFaces]
          rw [List.filter_filter]
          refine List.filter_congr fun f _ => ?_
          by_cases hEq : pbtcTriFinset f = S
          · have hNotBf : (!isBF f) = true := by
              cases hbf : isBF f
              · rfl
              · exfalso
                have hBS : N_pos.isBdryFace (pbtcTriFinset f) := hClassDec.mp hbf
                exact hNotBdryS (hEq ▸ hBS)
            simp [hEq, hNotBf]
          · simp [hEq]
        have hLen2 : (N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t))).length = 2 := by
          rcases hFC1.2.2.2.2.1 S hS_card ⟨t₀, ht₀, hS_sub⟩ with h1 | h2
          · exact absurd ⟨hS_card, h1⟩ hNotBdryS
          · exact h2
        cases hTetsS : N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t)) with
        | nil => rw [hTetsS] at hLen2; simp at hLen2
        | cons t₁ tl₁ =>
          cases tl₁ with
          | nil => rw [hTetsS] at hLen2; simp at hLen2
          | cons t₂ tl₂ =>
            cases tl₂ with
            | cons _ _ => rw [hTetsS] at hLen2; simp at hLen2
            | nil =>
              have hNodupTets : N_pos.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
              have hNodupFilt : (N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t))).Nodup :=
                List.Nodup.filter _ hNodupTets
              rw [hTetsS, List.nodup_cons, List.mem_singleton] at hNodupFilt
              have ht12_ne : t₁ ≠ t₂ := hNodupFilt.1
              have ht₁_mem : t₁ ∈ N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t)) := by
                rw [hTetsS]; simp
              have ht₂_mem : t₂ ∈ N_pos.tets.filter (fun t => decide (S ⊆ zhTetFinset t)) := by
                rw [hTetsS]; simp
              rcases List.mem_filter.mp ht₁_mem with ⟨ht₁, hSub₁_dec⟩
              rcases List.mem_filter.mp ht₂_mem with ⟨ht₂, hSub₂_dec⟩
              obtain ⟨f₁, hf₁⟩ :=
                (hTetFaceFiber t₁ (hFC1.2.2.1 t₁ ht₁) S hS_card).2 (of_decide_eq_true hSub₁_dec)
              obtain ⟨f₂, hf₂⟩ :=
                (hTetFaceFiber t₂ (hFC1.2.2.1 t₂ ht₂) S hS_card).2 (of_decide_eq_true hSub₂_dec)
              have hFS_pair : F_S = [f₁, f₂] := by
                rw [hFS_eq_all]
                dsimp only [allFaces]
                rw [hFlatMapFiber N_pos.tets hFC1.2.2.1 S hS_card, hTetsS,
                  List.flatMap_cons, List.flatMap_singleton, hf₁, hf₂]
                rfl
              have hf₁_in_filt : f₁ ∈ (pfgsTetOrientedFaces t₁).filter
                  (fun f => decide (pbtcTriFinset f = S)) := by rw [hf₁]; simp
              have hf₂_in_filt : f₂ ∈ (pfgsTetOrientedFaces t₂).filter
                  (fun f => decide (pbtcTriFinset f = S)) := by rw [hf₂]; simp
              rcases List.mem_filter.mp hf₁_in_filt with ⟨hf₁_in, hf₁_S_dec⟩
              rcases List.mem_filter.mp hf₂_in_filt with ⟨hf₂_in, hf₂_S_dec⟩
              have hf₁_S : pbtcTriFinset f₁ = S := of_decide_eq_true hf₁_S_dec
              have hf₂_S : pbtcTriFinset f₂ = S := of_decide_eq_true hf₂_S_dec
              obtain ⟨_, _, hOri₁⟩ := hTetFacesProps t₁ (hFC1.2.2.1 t₁ ht₁) f₁ hf₁_in
              obtain ⟨hf₂_card3, _, hOri₂⟩ := hTetFacesProps t₂ (hFC1.2.2.1 t₂ ht₂) f₂ hf₂_in
              rcases f₁ with ⟨u₀, u₁, u₂⟩
              rcases f₂ with ⟨w₀, w₁, w₂⟩
              dsimp only [pbtcTriFinset] at hf₁_S hf₂_S hf₂_card3 hOri₁ hOri₂
              obtain ⟨hw01, hw02, hw12⟩ := hCard3_distinct hf₂_card3
              have hSetEq : ({w₀, w₁, w₂} : Finset (Fin N_pos.n)) = {u₀, u₁, u₂} :=
                hf₂_S.trans hf₁_S.symm
              have hw0_u : w₀ = u₀ ∨ w₀ = u₁ ∨ w₀ = u₂ := by
                have hm : w₀ ∈ ({w₀, w₁, w₂} : Finset (Fin N_pos.n)) := by simp
                rw [hSetEq] at hm; simpa using hm
              have hw1_u : w₁ = u₀ ∨ w₁ = u₁ ∨ w₁ = u₂ := by
                have hm : w₁ ∈ ({w₀, w₁, w₂} : Finset (Fin N_pos.n)) := by simp
                rw [hSetEq] at hm; simpa using hm
              have hw2_u : w₂ = u₀ ∨ w₂ = u₁ ∨ w₂ = u₂ := by
                have hm : w₂ ∈ ({w₀, w₁, w₂} : Finset (Fin N_pos.n)) := by simp
                rw [hSetEq] at hm; simpa using hm
              have hFlip : ∀ a b : Fin N_pos.n,
                  pbtcTriHasDirEdge (w₀, w₁, w₂) a b = pbtcTriHasDirEdge (u₀, u₁, u₂) b a := by
                rcases hw0_u with rfl | rfl | rfl <;>
                rcases hw1_u with rfl | rfl | rfl <;>
                rcases hw2_u with rfl | rfl | rfl
                · exact absurd rfl hw01
                · exact absurd rfl hw01
                · exact absurd rfl hw01
                · exact absurd rfl hw02
                · exact absurd rfl hw12
                · exfalso
                  exact hFC1.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht12_ne w₀ w₁ w₂ ⟨hOri₁, hOri₂⟩
                · exact absurd rfl hw02
                · intro a b
                  unfold pbtcTriHasDirEdge
                  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                  tauto
                · exact absurd rfl hw12
                · exact absurd rfl hw12
                · exact absurd rfl hw02
                · intro a b
                  unfold pbtcTriHasDirEdge
                  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                  tauto
                · exact absurd rfl hw01
                · exact absurd rfl hw01
                · exact absurd rfl hw01
                · exfalso
                  rw [hOriRot t₂ w₂ w₀ w₁] at hOri₂
                  exact hFC1.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht12_ne w₂ w₀ w₁ ⟨hOri₁, hOri₂⟩
                · exact absurd rfl hw02
                · exact absurd rfl hw12
                · exact absurd rfl hw12
                · exfalso
                  rw [← hOriRot t₂ w₀ w₁ w₂] at hOri₂
                  exact hFC1.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht12_ne w₁ w₂ w₀ ⟨hOri₁, hOri₂⟩
                · exact absurd rfl hw02
                · intro a b
                  unfold pbtcTriHasDirEdge
                  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                  tauto
                · exact absurd rfl hw12
                · exact absurd rfl hw02
                · exact absurd rfl hw01
                · exact absurd rfl hw01
                · exact absurd rfl hw01
              rw [← hFS, hFS_pair]
              have hPairLen : ∀ (g₁ g₂ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n)
                  (p : (Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) → Bool),
                  ([g₁, g₂].filter p).length = (if p g₁ then 1 else 0) + (if p g₂ then 1 else 0) := by
                intro g₁ g₂ p
                cases h1 : p g₁ <;> cases h2 : p g₂ <;> simp [List.filter, h1, h2]
              rw [hPairLen, hPairLen, hFlip x y, hFlip y x, Nat.add_comm]
    have hAllEq := hAllFacesSymm x y hxy
    dsimp only [intFaces] at hIntSymm
    rw [hBdryEq]
    omega

  
  have hTriDich : ∀ (f : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n) (x y : Fin N_pos.n),
      (pbtcTriFinset f).card = 3 → x ≠ y →
      x ∈ pbtcTriFinset f → y ∈ pbtcTriFinset f →
      (pbtcTriHasDirEdge f x y = true ∧ pbtcTriHasDirEdge f y x = false) ∨
      (pbtcTriHasDirEdge f x y = false ∧ pbtcTriHasDirEdge f y x = true) := by
    rintro ⟨u₀, u₁, u₂⟩ x y h3 hxy hx hy
    obtain ⟨hu01, hu02, hu12⟩ := hCard3_distinct h3
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (simp [pbtcTriHasDirEdge, hu01, hu01.symm, hu02, hu02.symm, hu12, hu12.symm])
  have hConj2 : ∀ x y : Fin N_pos.n, x ≠ y →
      (∃ f_N : Finset (Fin N_pos.n), N_pos.isBdryFace f_N ∧ x ∈ f_N ∧ y ∈ f_N) →
      (∃! f₁ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₁ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₁ x y = true) ∧
      (∃! f₂ : Fin N_pos.n × Fin N_pos.n × Fin N_pos.n,
        f₂ ∈ pfgsOrientedBdryFaces N_pos ∧ pbtcTriHasDirEdge f₂ y x = true) := by
    intro x y hxy ⟨f_N, hf_N, hx_fN, hy_fN⟩
    let lkTris := (N_pos.tets.filter (fun t => decide (x ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {x})
    obtain ⟨hDisk, hBdryE, _⟩ := (hFC1.2.2.2.2.2.2 x).2 ⟨f_N, hf_N, hx_fN⟩
    let e₀ : Finset (Fin N_pos.n) := f_N \ {x}
    have he₀_card : e₀.card = 2 := by
      dsimp only [e₀]
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx_fN, hf_N.1]
    have hx_not_e₀ : x ∉ e₀ := by simp [e₀]
    have hins_e₀ : insert x e₀ = f_N := by
      dsimp only [e₀]
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hx_fN]
    have he₀_bdry : e₀ ∈ surf2BdryEdges N_pos.n lkTris :=
      (hBdryE e₀).mpr ⟨he₀_card, hx_not_e₀, hins_e₀.symm ▸ hf_N⟩
    have hy_e₀ : y ∈ e₀ := by simp [e₀, hy_fN, hxy.symm]
    have hy_vert : y ∈ surf2Verts N_pos.n lkTris := by
      have he₀_ed : e₀ ∈ surf2Edges N_pos.n lkTris := (Finset.mem_filter.mp he₀_bdry).1
      rcases (Finset.mem_filter.mp he₀_ed).2.2 with ⟨T₀, hT₀, he₀_sub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀, hT₀, he₀_sub hy_e₀⟩
    let lkEdges := (lkTris.filter (fun T => decide (y ∈ T))).map (fun T => T \ {y})
    have hDiskY := (hDisk.2.2.2.2.1 y hy_vert).2.1 ⟨e₀, he₀_bdry, hy_e₀⟩
    obtain ⟨z₁, z₂, hz12, hZ_eq⟩ := Finset.card_eq_two.mp hDiskY.1
    have hLkEdgeLen : ∀ z : Fin N_pos.n, z ≠ y →
        (lkEdges.filter (fun s => decide (z ∈ s))).length =
        (lkTris.filter (fun T => decide ({y, z} ⊆ T))).length := by
      intro z hzy
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun T _ => ?_
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hzT, _⟩, hyT⟩ => ⟨hyT, hzT⟩, fun ⟨hyT, hzT⟩ => ⟨⟨hzT, hzy⟩, hyT⟩⟩
    have hZ_fwd : ∀ z : Fin N_pos.n,
        (∃ s ∈ lkEdges, z ∈ s) →
        (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 →
        z ≠ x ∧ z ≠ y ∧ N_pos.isBdryFace {x, y, z} := by
      intro z ⟨s, hs, hzs⟩ hlen1
      rcases List.mem_map.mp hs with ⟨T, hT_filt, rfl⟩
      rcases List.mem_filter.mp hT_filt with ⟨hT_lk, hyT_dec⟩
      have hyT : y ∈ T := of_decide_eq_true hyT_dec
      rcases Finset.mem_sdiff.mp hzs with ⟨hzT, hzy_s⟩
      have hzy : z ≠ y := Finset.notMem_singleton.mp hzy_s
      rcases List.mem_map.mp hT_lk with ⟨t, _, hT_eq⟩
      have hzx : z ≠ x := by
        rw [← hT_eq] at hzT
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hzT).2
      have hyz_sub : ({y, z} : Finset (Fin N_pos.n)) ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨hyT, Finset.singleton_subset_iff.mpr hzT⟩
      have hyz_ed : ({y, z} : Finset (Fin N_pos.n)) ∈ surf2Edges N_pos.n lkTris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hzy.symm, T, hT_lk, hyz_sub⟩
      have hyz_bdry : ({y, z} : Finset (Fin N_pos.n)) ∈ surf2BdryEdges N_pos.n lkTris :=
        Finset.mem_filter.mpr ⟨hyz_ed, by rw [← hLkEdgeLen z hzy]; exact hlen1⟩
      exact ⟨hzx, hzy, ((hBdryE {y, z}).mp hyz_bdry).2.2⟩
    have hZ_bwd : ∀ z : Fin N_pos.n,
        z ≠ x → z ≠ y → N_pos.isBdryFace {x, y, z} →
        (∃ s ∈ lkEdges, z ∈ s) ∧ (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 := by
      intro z hzx hzy hBxyz
      have hx_not_yz : x ∉ ({y, z} : Finset (Fin N_pos.n)) := by simp [hxy, hzx.symm]
      have hyz_bdry : ({y, z} : Finset (Fin N_pos.n)) ∈ surf2BdryEdges N_pos.n lkTris :=
        (hBdryE {y, z}).mpr ⟨Finset.card_pair hzy.symm, hx_not_yz, hBxyz⟩
      rcases Finset.mem_filter.mp hyz_bdry with ⟨hyz_ed, hyz_len1⟩
      rcases (Finset.mem_filter.mp hyz_ed).2.2 with ⟨T, hT_lk, hyz_sub⟩
      have hyT : y ∈ T := hyz_sub (by simp)
      have hzT : z ∈ T := hyz_sub (by simp)
      have hs_mem : T \ {y} ∈ lkEdges :=
        List.mem_map.mpr ⟨T, List.mem_filter.mpr ⟨hT_lk, decide_eq_true hyT⟩, rfl⟩
      have hzs : z ∈ T \ {y} := by simp [hzT, hzy]
      exact ⟨⟨T \ {y}, hs_mem, hzs⟩, by rw [hLkEdgeLen z hzy]; exact hyz_len1⟩
    have hz1_in : z₁ ∈ ({z₁, z₂} : Finset (Fin N_pos.n)) := by simp
    have hz2_in : z₂ ∈ ({z₁, z₂} : Finset (Fin N_pos.n)) := by simp
    rw [← hZ_eq, Finset.mem_filter, Finset.mem_filter] at hz1_in hz2_in
    obtain ⟨hz1x, hz1y, hBS1⟩ := hZ_fwd z₁ hz1_in.1.2 hz1_in.2
    obtain ⟨hz2x, hz2y, hBS2⟩ := hZ_fwd z₂ hz2_in.1.2 hz2_in.2
    let S₁ : Finset (Fin N_pos.n) := {x, y, z₁}
    let S₂ : Finset (Fin N_pos.n) := {x, y, z₂}
    have hS12_ne : S₁ ≠ S₂ := by
      intro hEq
      have hm : z₁ ∈ S₁ := by simp [S₁]
      rw [hEq] at hm
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hz1x rfl
      · exact hz1y rfl
      · exact hz12 rfl
    have hExhS : ∀ S : Finset (Fin N_pos.n),
        N_pos.isBdryFace S → x ∈ S → y ∈ S → S = S₁ ∨ S = S₂ := by
      intro S hBS hxS hyS
      have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
      have hCard1 : ((S.erase x).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxS, hBS.1]
      obtain ⟨z, hz_sing⟩ := Finset.card_eq_one.mp hCard1
      have hz_er2 : z ∈ (S.erase x).erase y := by rw [hz_sing]; simp
      rcases Finset.mem_erase.mp hz_er2 with ⟨hzy, hz_er1⟩
      rcases Finset.mem_erase.mp hz_er1 with ⟨hzx, _⟩
      have hS_xyz : S = {x, y, z} := by
        calc S = insert x (S.erase x) := (Finset.insert_erase hxS).symm
          _ = insert x (insert y ((S.erase x).erase y)) := by rw [Finset.insert_erase hy_er]
          _ = {x, y, z} := by rw [hz_sing]
      obtain ⟨hz_lkV, hz_len1⟩ := hZ_bwd z hzx hzy (hS_xyz ▸ hBS)
      have hz_Z : z ∈ ({z₁, z₂} : Finset (Fin N_pos.n)) := by
        rw [← hZ_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lkV⟩, hz_len1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_Z
      rcases hz_Z with rfl | rfl
      · exact Or.inl hS_xyz
      · exact Or.inr hS_xyz
    obtain ⟨f_a, ⟨hfa_B, hfa_S⟩, hfa_uniq⟩ := hUniqueLift S₁ hBS1
    obtain ⟨f_b, ⟨hfb_B, hfb_S⟩, hfb_uniq⟩ := hUniqueLift S₂ hBS2
    have hAllInAB : ∀ f ∈ pfgsOrientedBdryFaces N_pos,
        x ∈ pbtcTriFinset f → y ∈ pbtcTriFinset f → f = f_a ∨ f = f_b := by
      intro f hf_B hx_f hy_f
      have hBf : N_pos.isBdryFace (pbtcTriFinset f) := by
        rw [hBdryEq, List.mem_filter] at hf_B
        exact hClassDec.mp hf_B.2
      rcases hExhS (pbtcTriFinset f) hBf hx_f hy_f with h1 | h2
      · exact Or.inl (hfa_uniq f ⟨hf_B, h1⟩)
      · exact Or.inr (hfb_uniq f ⟨hf_B, h2⟩)
    have hDichA := hTriDich f_a x y (hfa_S.symm ▸ hBS1.1) hxy
      (hfa_S.symm ▸ by simp [S₁]) (hfa_S.symm ▸ by simp [S₁])
    have hDichB := hTriDich f_b x y (hfb_S.symm ▸ hBS2.1) hxy
      (hfb_S.symm ▸ by simp [S₂]) (hfb_S.symm ▸ by simp [S₂])
    have hCountEq := hSymm x y hxy
    rcases hDichA with ⟨ha_xy, ha_yx⟩ | ⟨ha_xy, ha_yx⟩ <;>
    rcases hDichB with ⟨hb_xy, hb_yx⟩ | ⟨hb_xy, hb_yx⟩
    · exfalso
      have hNilYX : (pfgsOrientedBdryFaces N_pos).filter (fun f => pbtcTriHasDirEdge f y x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hdec
        rcases hDirEdgeMem f y x hdec with ⟨hy_f, hx_f⟩
        rcases hAllInAB f hf hx_f hy_f with rfl | rfl
        · rw [ha_yx] at hdec; contradiction
        · rw [hb_yx] at hdec; contradiction
      have hPosXY : 0 < ((pfgsOrientedBdryFaces N_pos).filter
          (fun f => pbtcTriHasDirEdge f x y)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hfa_B, ha_xy⟩)
      rw [hNilYX, List.length_nil] at hCountEq
      omega
    · refine ⟨⟨f_a, ⟨hfa_B, ha_xy⟩, ?_⟩, ⟨f_b, ⟨hfb_B, hb_yx⟩, ?_⟩⟩
      · rintro f' ⟨hf'_B, hf'_xy⟩
        rcases hDirEdgeMem f' x y hf'_xy with ⟨hx_f', hy_f'⟩
        rcases hAllInAB f' hf'_B hx_f' hy_f' with rfl | rfl
        · rfl
        · rw [hb_xy] at hf'_xy; contradiction
      · rintro f' ⟨hf'_B, hf'_yx⟩
        rcases hDirEdgeMem f' y x hf'_yx with ⟨hy_f', hx_f'⟩
        rcases hAllInAB f' hf'_B hx_f' hy_f' with rfl | rfl
        · rw [ha_yx] at hf'_yx; contradiction
        · rfl
    · refine ⟨⟨f_b, ⟨hfb_B, hb_xy⟩, ?_⟩, ⟨f_a, ⟨hfa_B, ha_yx⟩, ?_⟩⟩
      · rintro f' ⟨hf'_B, hf'_xy⟩
        rcases hDirEdgeMem f' x y hf'_xy with ⟨hx_f', hy_f'⟩
        rcases hAllInAB f' hf'_B hx_f' hy_f' with rfl | rfl
        · rw [ha_xy] at hf'_xy; contradiction
        · rfl
      · rintro f' ⟨hf'_B, hf'_yx⟩
        rcases hDirEdgeMem f' y x hf'_yx with ⟨hy_f', hx_f'⟩
        rcases hAllInAB f' hf'_B hx_f' hy_f' with rfl | rfl
        · rfl
        · rw [hb_yx] at hf'_yx; contradiction
    · exfalso
      have hNilXY : (pfgsOrientedBdryFaces N_pos).filter (fun f => pbtcTriHasDirEdge f x y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hdec
        rcases hDirEdgeMem f x y hdec with ⟨hx_f, hy_f⟩
        rcases hAllInAB f hf hx_f hy_f with rfl | rfl
        · rw [ha_xy] at hdec; contradiction
        · rw [hb_xy] at hdec; contradiction
      have hPosYX : 0 < ((pfgsOrientedBdryFaces N_pos).filter
          (fun f => pbtcTriHasDirEdge f y x)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hfa_B, ha_yx⟩)
      rw [hNilXY, List.length_nil] at hCountEq
      omega

  
  have hSingleCarr : ∀ v : Fin N_pos.n,
      (Pi.single v (1 : ℝ) : Fin N_pos.n → ℝ) ∈ N_pos.carrier := by
    intro v
    obtain ⟨t, ht, hv⟩ := hFC1.2.2.2.1 v
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro i hi
      have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [hne]
  have hConj3 : ∀ r₁ r₂ : Fin N_raw.n, r₁ ≠ r₂ →
      pfgsEdgeChain N_raw N_pos π_pos r₁ r₂ =
        (pfgsEdgeChain N_raw N_pos π_pos r₂ r₁).reverse := by
    intro r₁ r₂ hr
    unfold pfgsEdgeChain
    rw [Finset.pair_comm r₂ r₁]
    let L := (List.finRange N_pos.n).filter (fun x =>
      @decide ((∃ f : Finset (Fin N_pos.n), N_pos.isBdryFace f ∧ x ∈ f) ∧
        π_pos (Pi.single x 1) ∈ zhSimplexCarrier N_raw.n {r₁, r₂})
        (Classical.propDecidable _))
    let w : Fin N_pos.n → (Fin N_raw.n → ℝ) := fun x => π_pos (Pi.single x 1)
    let le₂ : Fin N_pos.n → Fin N_pos.n → Bool :=
      fun x y => @decide (w x r₂ ≤ w y r₂) (Classical.propDecidable _)
    let le₁ : Fin N_pos.n → Fin N_pos.n → Bool :=
      fun x y => @decide (w x r₁ ≤ w y r₁) (Classical.propDecidable _)
    change L.mergeSort le₂ = (L.mergeSort le₁).reverse
    have hw_carr : ∀ x ∈ L, w x ∈ zhSimplexCarrier N_raw.n {r₁, r₂} := by
      intro x hx
      have hdec := (List.mem_filter.mp hx).2
      exact (hClassDec.mp hdec).2
    have hw_sum : ∀ x ∈ L, w x r₁ + w x r₂ = 1 := by
      intro x hx
      rcases hw_carr x hx with ⟨_, hsum1, hzero⟩
      rw [← Finset.sum_pair hr,
        Finset.sum_subset (Finset.subset_univ {r₁, r₂}) (fun i _ hi => hzero i hi), hsum1]
    have hw_inj : ∀ a ∈ L, ∀ b ∈ L, w a r₂ = w b r₂ → a = b := by
      intro a ha b hb heq2
      have heq1 : w a r₁ = w b r₁ := by linarith [hw_sum a ha, hw_sum b hb]
      rcases hw_carr a ha with ⟨_, _, hzero_a⟩
      rcases hw_carr b hb with ⟨_, _, hzero_b⟩
      have hw_eq : w a = w b := by
        funext i
        by_cases hi1 : i = r₁
        · subst hi1; exact heq1
        · by_cases hi2 : i = r₂
          · subst hi2; exact heq2
          · have hnot : i ∉ ({r₁, r₂} : Finset (Fin N_raw.n)) := by simp [hi1, hi2]
            rw [hzero_a i hnot, hzero_b i hnot]
      have hSingleEq := hInj_pos (hSingleCarr a) (hSingleCarr b) hw_eq
      by_contra hab
      have h10 := congrFun hSingleEq a
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hab] at h10
      norm_num at h10
    have hp₂ : (L.mergeSort le₂).Perm L := List.mergeSort_perm L le₂
    have hp₁ : (L.mergeSort le₁).Perm L := List.mergeSort_perm L le₁
    have hrev : (L.mergeSort le₁).reverse.Perm (L.mergeSort le₁) := List.reverse_perm _
    have hPerm : (L.mergeSort le₂).Perm (L.mergeSort le₁).reverse :=
      hp₂.trans (hp₁.symm.trans hrev.symm)
    have hPW₂_bool : List.Pairwise (fun a b => le₂ a b = true) (L.mergeSort le₂) := by
      refine List.pairwise_mergeSort (le := le₂) ?_ ?_ L
      · intro a b c hab hbc
        dsimp only [le₂] at hab hbc ⊢
        rw [@decide_eq_true_iff] at hab hbc ⊢
        exact le_trans hab hbc
      · intro a b
        dsimp only [le₂]
        rw [Bool.or_eq_true, @decide_eq_true_iff, @decide_eq_true_iff]
        exact le_total (w a r₂) (w b r₂)
    have hPW₂ : List.Pairwise (fun a b => w a r₂ ≤ w b r₂) (L.mergeSort le₂) :=
      hPW₂_bool.imp (fun h => (@decide_eq_true_iff _ (Classical.propDecidable _)).mp h)
    have hPW₁_bool : List.Pairwise (fun a b => le₁ a b = true) (L.mergeSort le₁) := by
      refine List.pairwise_mergeSort (le := le₁) ?_ ?_ L
      · intro a b c hab hbc
        dsimp only [le₁] at hab hbc ⊢
        rw [@decide_eq_true_iff] at hab hbc ⊢
        exact le_trans hab hbc
      · intro a b
        dsimp only [le₁]
        rw [Bool.or_eq_true, @decide_eq_true_iff, @decide_eq_true_iff]
        exact le_total (w a r₁) (w b r₁)
    have hPW₁_rev : List.Pairwise (fun a b => w b r₂ ≤ w a r₂) (L.mergeSort le₁) := by
      refine List.Pairwise.imp_of_mem ?_ hPW₁_bool
      intro a b ha hb hab
      have haL : a ∈ L := hp₁.subset ha
      have hbL : b ∈ L := hp₁.subset hb
      have h1 : w a r₁ ≤ w b r₁ := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hab
      linarith [hw_sum a haL, hw_sum b hbL]
    have hPW₁ : List.Pairwise (fun a b => w a r₂ ≤ w b r₂) (L.mergeSort le₁).reverse :=
      List.pairwise_reverse.mpr hPW₁_rev
    refine List.Perm.eq_of_pairwise ?_ hPW₂ hPW₁ hPerm
    intro a b ha hb hab hba
    have haL : a ∈ L := hp₂.subset ha
    have hbL : b ∈ L := hp₁.subset (List.mem_reverse.mp hb)
    exact hw_inj a haL b hbL (le_antisymm hab hba)

  exact ⟨hConj1, hConj2, hConj3⟩

