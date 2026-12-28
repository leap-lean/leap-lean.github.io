import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_r0l_hlk_comb_presurf_rays_and_chi : ∀ (K₀ : CombMan3) (W_core F_core : Set R3) (V_S₀ : Finset (Fin K₀.n)) (v₀ : Fin K₀.n)
      (P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool),
      (K₀.tets.map tetFinset).Nodup →
      (∀ v : Fin K₀.n, ∃ t ∈ K₀.tets, v ∈ tetFinset t) →
      (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) →
      Set.InjOn K₀.geomMap K₀.carrier →
      K₀.geomMap '' K₀.carrier = W_core →
      v₀ ∈ V_S₀ →
      (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) →
      (∀ t ∈ K₀.tets, P_tet t = true → t.1 = v₀) →
      csus_r0l_hlk_CombPreSurfAndChiSpec K₀ W_core F_core v₀ P_tet :=
by
  intro K₀ W_core F_core V_S₀ v₀ P_tet
    hMapNodup hEveryVert hDetPos hInj hImg hv₀_mem hFull hFirst
  let p₀ : R3 := K₀.pos v₀
  let tets_filt := K₀.tets.filter P_tet
  let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
  let δ : Fin K₀.n → Fin K₀.n → ℝ := fun x i => if i = x then 1 else 0
  have hCard3_le : ∀ a b c : Fin K₀.n, ({a, b, c} : Finset (Fin K₀.n)).card ≤ 3 := by
    intro a b c
    have hbc : ({b, c} : Finset (Fin K₀.n)).card ≤ 2 := by
      calc ({b, c} : Finset (Fin K₀.n)).card
          ≤ ({c} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le b {c}
        _ = 2 := by rw [Finset.card_singleton]
    calc ({a, b, c} : Finset (Fin K₀.n)).card
        ≤ ({b, c} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ 3 := Nat.succ_le_succ hbc
  have hδ_nonneg : ∀ x i, 0 ≤ δ x i := by
    intro x i; dsimp only [δ]; split_ifs <;> norm_num
  have hδ_sum : ∀ x, (∑ i : Fin K₀.n, δ x i) = 1 := by
    intro x; dsimp only [δ]
    simp [Finset.sum_ite_eq']
  have hδ_simp : ∀ (x : Fin K₀.n) (s : Finset (Fin K₀.n)), x ∈ s →
      δ x ∈ simplexCarrier K₀.n s := by
    intro x s hx
    refine ⟨hδ_nonneg x, hδ_sum x, fun i hi => ?_⟩
    dsimp only [δ]
    split_ifs with h
    · exfalso; exact hi (h ▸ hx)
    · rfl
  have hδ_geom : ∀ x : Fin K₀.n, K₀.geomMap (δ x) = K₀.pos x := by
    intro x
    unfold CombMan3.geomMap
    dsimp only [δ]
    simp [ite_smul, Finset.sum_ite_eq']
  have hGeom_add : ∀ w₁ w₂ : Fin K₀.n → ℝ,
      K₀.geomMap (fun i => w₁ i + w₂ i) = K₀.geomMap w₁ + K₀.geomMap w₂ := by
    intro w₁ w₂
    unfold CombMan3.geomMap
    simp only [add_smul, Finset.sum_add_distrib]
  have hGeom_smul : ∀ (c : ℝ) (w : Fin K₀.n → ℝ),
      K₀.geomMap (fun i => c * w i) = c • K₀.geomMap w := by
    intro c w
    unfold CombMan3.geomMap
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul c (w i) (K₀.pos i)
  have hGeom_lin2 : ∀ (a b : ℝ) (w₁ w₂ : Fin K₀.n → ℝ),
      K₀.geomMap (fun i => a * w₁ i + b * w₂ i) = a • K₀.geomMap w₁ + b • K₀.geomMap w₂ := by
    intro a b w₁ w₂
    rw [hGeom_add, hGeom_smul, hGeom_smul]
  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin K₀.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₀.n s₁ ⊆ simplexCarrier K₀.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩
  have hSimp_conv : ∀ {s : Finset (Fin K₀.n)} {w₁ w₂ : Fin K₀.n → ℝ} {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 →
      w₁ ∈ simplexCarrier K₀.n s → w₂ ∈ simplexCarrier K₀.n s →
      (fun i => a * w₁ i + b * w₂ i) ∈ simplexCarrier K₀.n s := by
    intro s w₁ w₂ a b ha hb hab hw₁ hw₂
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp [hw₁.2.2 i hi, hw₂.2.2 i hi]

  
  have hInjPos : Function.Injective K₀.pos := by
    intro u v huv
    obtain ⟨t_u, htu_mem, hu_in⟩ := hEveryVert u
    obtain ⟨t_v, htv_mem, hv_in⟩ := hEveryVert v
    have hδu_car : δ u ∈ K₀.carrier := ⟨t_u, htu_mem, hδ_simp u _ hu_in⟩
    have hδv_car : δ v ∈ K₀.carrier := ⟨t_v, htv_mem, hδ_simp v _ hv_in⟩
    have hEq_δ : δ u = δ v := hInj hδu_car hδv_car (by rw [hδ_geom, hδ_geom, huv])
    have hEval := congr_fun hEq_δ u
    dsimp only [δ] at hEval
    by_contra hne
    simp [hne] at hEval

  
  have hTetDist : ∀ t ∈ K₀.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hNe : det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) ≠ 0 :=
      ne_of_gt (hDetPos t ht)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply hNe; rw [h]; simp [det3Vec]
    · intro h; apply hNe; rw [h]; simp [det3Vec]
    · intro h; apply hNe; rw [h]; simp [det3Vec]
    · intro h; apply hNe; rw [h]; unfold det3Vec; ring
    · intro h; apply hNe; rw [h]; unfold det3Vec; ring
    · intro h; apply hNe; rw [h]; unfold det3Vec; ring

  have hCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
    intro t ht
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDist t ht
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]

  have hTetsNodup : K₀.tets.Nodup := hMapNodup.of_map tetFinset
  have hFiltNodup : tets_filt.Nodup := hTetsNodup.filter P_tet
  have hFiltMem : ∀ {t}, t ∈ tets_filt → t ∈ K₀.tets ∧ t.1 = v₀ := by
    intro t ht
    have hm := List.mem_filter.mp ht
    exact ⟨hm.1, hFirst t hm.1 hm.2⟩

  
  have hNodup_L : L_raw.Nodup := by
    refine List.Nodup.map_on ?_ hFiltNodup
    intro t_a hta t_b htb hEq
    rcases Prod.mk.inj hEq with ⟨h1, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨h2, h3⟩
    have ha1 := (hFiltMem hta).2
    have hb1 := (hFiltMem htb).2
    exact Prod.ext (ha1.trans hb1.symm)
      (Prod.ext (hInjPos h1) (Prod.ext (hInjPos h2) (hInjPos h3)))

  
  have hNonCol : ∀ τ ∈ L_raw, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
    intro τ hτ hCol
    obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hτ
    have ht_mem : t ∈ K₀.tets := (hFiltMem ht_filt).1
    let A := K₀.pos t.2.1
    let B := K₀.pos t.2.2.1
    let C := K₀.pos t.2.2.2
    let P := K₀.pos t.1
    have hA_in : A ∈ ({A, B, C} : Set R3) := Set.mem_insert A _
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hA_in).mp hCol
    obtain ⟨r_b, hB_eq⟩ := hv B (Set.mem_insert_of_mem A (Set.mem_insert B _))
    obtain ⟨r_c, hC_eq⟩ := hv C (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C)))
    rw [vadd_eq_add] at hB_eq hC_eq
    have hBP : B - P = r_b • v + (A - P) := by rw [hB_eq]; abel
    have hCP : C - P = r_c • v + (A - P) := by rw [hC_eq]; abel
    have hZero : det3Vec (A - P) (B - P) (C - P) = 0 := by
      rw [hBP, hCP]
      simp [det3Vec]
      ring
    exact (ne_of_gt (hDetPos t ht_mem)) hZero

  
  let triIdxEdges : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n → List (Fin K₀.n × Fin K₀.n) :=
    fun t => [(t.2.1, t.2.2.1), (t.2.2.1, t.2.2.2), (t.2.2.2, t.2.1)]
  let idxDirEdges : List (Fin K₀.n × Fin K₀.n) := tets_filt.flatMap triIdxEdges
  let φ : Fin K₀.n × Fin K₀.n → R3 × R3 := fun e => (K₀.pos e.1, K₀.pos e.2)
  have hInj_φ : Function.Injective φ := by
    intro e₁ e₂ hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (hInjPos h1) (hInjPos h2)
  have hDirMap : annDirEdges L_raw = idxDirEdges.map φ := by
    dsimp only [L_raw, csus_r0l_hlk_emitRaw, annDirEdges, idxDirEdges, triIdxEdges, φ, tets_filt]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hIdxNodup : idxDirEdges.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨_, _, _, h23, h24, h34⟩ := hTetDist t (hFiltMem ht).1
      dsimp only [triIdxEdges]
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => h23 (Prod.mk.inj h).1, fun h => h24 (Prod.mk.inj h).1⟩
      · simp only [List.mem_singleton]
        exact fun h => h34 (Prod.mk.inj h).1
    · refine hFiltNodup.imp_of_mem ?_
      intro t_a t_b hta htb hne e hea heb
      apply hne
      rcases e with ⟨u, w⟩
      have hExtract : ∀ t ∈ tets_filt, (u, w) ∈ triIdxEdges t →
          ∃ z : Fin K₀.n,
            tetFinset t = {v₀, u, w, z} ∧
            z ∉ ({v₀, u, w} : Finset (Fin K₀.n)) ∧
            0 < det3Vec (K₀.pos u - p₀) (K₀.pos w - p₀) (K₀.pos z - p₀) := by
        intro t ht huw
        obtain ⟨ht_mem, ht1⟩ := hFiltMem ht
        have hc4 := hCard4 t ht_mem
        have hDet0 := hDetPos t ht_mem
        dsimp only [p₀]
        rw [← ht1]
        have hNotIn : ∀ z : Fin K₀.n, tetFinset t = {t.1, u, w, z} →
            z ∉ ({t.1, u, w} : Finset (Fin K₀.n)) := by
          intro z htf hz
          have hsub : tetFinset t ⊆ ({t.1, u, w} : Finset (Fin K₀.n)) := by
            rw [htf]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz ⊢
            rcases hx with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact hz
          have hle := le_trans (Finset.card_le_card hsub) (hCard3_le t.1 u w)
          omega
        dsimp only [triIdxEdges] at huw
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huw
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have htf : tetFinset t = {t.1, t.2.1, t.2.2.1, t.2.2.2} := rfl
          exact ⟨t.2.2.2, htf, hNotIn _ htf, hDet0⟩
        · have htf : tetFinset t = {t.1, t.2.2.1, t.2.2.2, t.2.1} := by
            ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hCyc : det3Vec (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)
              (K₀.pos t.2.1 - K₀.pos t.1) =
              det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
              (K₀.pos t.2.2.2 - K₀.pos t.1) := by
            unfold det3Vec; ring
          exact ⟨t.2.1, htf, hNotIn _ htf, hCyc ▸ hDet0⟩
        · have htf : tetFinset t = {t.1, t.2.2.2, t.2.1, t.2.2.1} := by
            ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hCyc : det3Vec (K₀.pos t.2.2.2 - K₀.pos t.1) (K₀.pos t.2.1 - K₀.pos t.1)
              (K₀.pos t.2.2.1 - K₀.pos t.1) =
              det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
              (K₀.pos t.2.2.2 - K₀.pos t.1) := by
            unfold det3Vec; ring
          exact ⟨t.2.2.1, htf, hNotIn _ htf, hCyc ▸ hDet0⟩
      obtain ⟨z_a, htfa, hza_not, hDa⟩ := hExtract t_a hta hea
      obtain ⟨z_b, htfb, hzb_not, hDb⟩ := hExtract t_b htb heb
      let e₁ : R3 := K₀.pos u - p₀
      let e₂ : R3 := K₀.pos w - p₀
      let d_a : R3 := K₀.pos z_a - p₀
      let d_b : R3 := K₀.pos z_b - p₀
      let D_a : ℝ := det3Vec e₁ e₂ d_a
      let D_b : ℝ := det3Vec e₁ e₂ d_b
      let α₁ : ℝ := det3Vec d_b e₂ d_a
      let α₂ : ℝ := det3Vec e₁ d_b d_a
      have hCramer : D_a • d_b = α₁ • e₁ + α₂ • e₂ + D_b • d_a := by
        ext j
        fin_cases j <;> simp [D_a, D_b, α₁, α₂, det3Vec] <;> ring
      let p₁ : ℝ := max 0 α₁
      let n₁ : ℝ := max 0 (-α₁)
      let p₂ : ℝ := max 0 α₂
      let n₂ : ℝ := max 0 (-α₂)
      have hp₁0 : 0 ≤ p₁ := le_max_left 0 α₁
      have hn₁0 : 0 ≤ n₁ := le_max_left 0 (-α₁)
      have hp₂0 : 0 ≤ p₂ := le_max_left 0 α₂
      have hn₂0 : 0 ≤ n₂ := le_max_left 0 (-α₂)
      have hα₁_split : p₁ - n₁ = α₁ := by
        dsimp only [p₁, n₁]
        rcases le_total 0 α₁ with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hα₂_split : p₂ - n₂ = α₂ := by
        dsimp only [p₂, n₂]
        rcases le_total 0 α₂ with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hShift : n₁ • e₁ + n₂ • e₂ + D_a • d_b = p₁ • e₁ + p₂ • e₂ + D_b • d_a := by
        ext j
        have hCj := congr_fun (congr_arg WithLp.ofLp hCramer) j
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hCj ⊢
        linarith [congr_arg (· * e₁ j) hα₁_split, congr_arg (· * e₂ j) hα₂_split]
      let S_L : ℝ := n₁ + n₂ + D_a
      let S_R : ℝ := p₁ + p₂ + D_b
      let S : ℝ := max S_L S_R
      have hSL_pos : 0 < S_L := by dsimp only [S_L, D_a]; linarith
      have hS_pos : 0 < S := lt_of_lt_of_le hSL_pos (le_max_left S_L S_R)
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      have hSL_le : S_L ≤ S := le_max_left S_L S_R
      have hSR_le : S_R ≤ S := le_max_right S_L S_R
      let w_b : Fin K₀.n → ℝ := fun i =>
        ((S - S_L) / S) * δ v₀ i + (n₁ / S) * δ u i + (n₂ / S) * δ w i + (D_a / S) * δ z_b i
      let w_a : Fin K₀.n → ℝ := fun i =>
        ((S - S_R) / S) * δ v₀ i + (p₁ / S) * δ u i + (p₂ / S) * δ w i + (D_b / S) * δ z_a i
      have hMake4 : ∀ (c₀ c₁ c₂ c₃ : ℝ) (z : Fin K₀.n) (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
          0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
          tetFinset t = {v₀, u, w, z} → t ∈ K₀.tets →
          (fun i => c₀ * δ v₀ i + c₁ * δ u i + c₂ * δ w i + c₃ * δ z i) ∈ K₀.carrier ∧
          K₀.geomMap (fun i => c₀ * δ v₀ i + c₁ * δ u i + c₂ * δ w i + c₃ * δ z i) =
            p₀ + c₁ • e₁ + c₂ • e₂ + c₃ • (K₀.pos z - p₀) := by
        intro c₀ c₁ c₂ c₃ z t hc₀ hc₁ hc₂ hc₃ hcsum htf ht_mem
        refine ⟨⟨t, ht_mem, ?_⟩, ?_⟩
        · refine ⟨fun i => add_nonneg (add_nonneg (add_nonneg
              (mul_nonneg hc₀ (hδ_nonneg v₀ i)) (mul_nonneg hc₁ (hδ_nonneg u i)))
              (mul_nonneg hc₂ (hδ_nonneg w i))) (mul_nonneg hc₃ (hδ_nonneg z i)), ?_, ?_⟩
          · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hδ_sum, mul_one, hcsum]
          · intro i hi
            rw [htf] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rcases hi with ⟨hi0, hiu, hiw, hiz⟩
            dsimp only [δ]
            simp [hi0, hiu, hiw, hiz]
        · have hg : K₀.geomMap (fun i => c₀ * δ v₀ i + c₁ * δ u i + c₂ * δ w i + c₃ * δ z i) =
              c₀ • K₀.pos v₀ + c₁ • K₀.pos u + c₂ • K₀.pos w + c₃ • K₀.pos z := by
            rw [show (fun i => c₀ * δ v₀ i + c₁ * δ u i + c₂ * δ w i + c₃ * δ z i) =
              (fun i => (c₀ * δ v₀ i + c₁ * δ u i) + (c₂ * δ w i + c₃ * δ z i)) from
              funext fun _ => by ring]
            rw [hGeom_add, hGeom_lin2, hGeom_lin2, hδ_geom, hδ_geom, hδ_geom, hδ_geom]
            abel
          rw [hg]
          ext j
          have hc₀_eq : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
          simp only [p₀, e₁, e₂, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc₀_eq]
          ring
      obtain ⟨hwb_car, hwb_geom⟩ := hMake4 ((S - S_L) / S) (n₁ / S) (n₂ / S) (D_a / S) z_b t_b
        (div_nonneg (by linarith) (le_of_lt hS_pos))
        (div_nonneg hn₁0 (le_of_lt hS_pos))
        (div_nonneg hn₂0 (le_of_lt hS_pos))
        (div_nonneg (le_of_lt hDa) (le_of_lt hS_pos))
        (by dsimp only [S_L]; field_simp; ring)
        htfb (hFiltMem htb).1
      obtain ⟨hwa_car, hwa_geom⟩ := hMake4 ((S - S_R) / S) (p₁ / S) (p₂ / S) (D_b / S) z_a t_a
        (div_nonneg (by linarith) (le_of_lt hS_pos))
        (div_nonneg hp₁0 (le_of_lt hS_pos))
        (div_nonneg hp₂0 (le_of_lt hS_pos))
        (div_nonneg (le_of_lt hDb) (le_of_lt hS_pos))
        (by dsimp only [S_R]; field_simp; ring)
        htfa (hFiltMem hta).1
      have hGeomEq : K₀.geomMap w_b = K₀.geomMap w_a := by
        dsimp only [w_b, w_a]
        rw [hwb_geom, hwa_geom]
        ext j
        have hSj := congr_fun (congr_arg WithLp.ofLp hShift) j
        simp only [d_a, d_b, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, div_eq_mul_inv] at hSj ⊢
        linear_combination S⁻¹ * hSj
      have hwEq : w_b = w_a := hInj hwb_car hwa_car hGeomEq
      have hEval_zb := congr_fun hwEq z_b
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzb_not
      rcases hzb_not with ⟨hzb_v0, hzb_u, hzb_w⟩
      dsimp only [w_b, w_a, δ] at hEval_zb
      have hzb_eq_za : z_b = z_a := by
        by_contra hne_z
        simp only [hzb_v0, hzb_u, hzb_w, hne_z, ↓reduceIte, mul_zero, mul_one, add_zero,
          zero_add] at hEval_zb
        linarith [div_pos hDa hS_pos]
      have htfEq : tetFinset t_a = tetFinset t_b := by
        rw [htfa, htfb, hzb_eq_za]
      exact (List.nodup_map_iff_inj_on hTetsNodup).mp hMapNodup
        t_a (hFiltMem hta).1 t_b (hFiltMem htb).1 htfEq

  have hNodup_dir : (annDirEdges L_raw).Nodup := by
    rw [hDirMap]
    exact hIdxNodup.map hInj_φ

  
  have hSimpHull : ∀ s : Finset (Fin K₀.n),
      K₀.geomMap '' simplexCarrier K₀.n s = convexHull ℝ (K₀.pos '' (s : Set (Fin K₀.n))) := by
    intro s
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hsum_s : (∑ i ∈ s, w i) = 1 := by
        rw [Finset.sum_subset s.subset_univ (fun i _ hi => hw.2.2 i hi)]
        exact hw.2.1
      have hgeom_s : K₀.geomMap w = ∑ i ∈ s, w i • K₀.pos i := by
        unfold CombMan3.geomMap
        symm
        exact Finset.sum_subset s.subset_univ (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])
      rw [hgeom_s]
      exact (convex_convexHull ℝ (K₀.pos '' (s : Set (Fin K₀.n)))).sum_mem
        (fun i _ => hw.1 i) hsum_s
        (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem K₀.pos hi))
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨δ i, hδ_simp i s hi, hδ_geom i⟩
      · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
        exact ⟨fun i => a * w₁ i + b * w₂ i, hSimp_conv ha hb hab hw₁ hw₂,
          hGeom_lin2 a b w₁ w₂⟩

  let oppFace : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n → Finset (Fin K₀.n) :=
    fun t => {t.2.1, t.2.2.1, t.2.2.2}
  have hOppSub : ∀ t, oppFace t ⊆ tetFinset t := by
    intro t x hx
    simp only [oppFace, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact Or.inr hx
  have hTetInsert : ∀ t ∈ tets_filt, tetFinset t = insert v₀ (oppFace t) := by
    intro t ht
    rw [← (hFiltMem ht).2]
    rfl
  have hv₀_not_opp : ∀ t ∈ tets_filt, v₀ ∉ oppFace t := by
    intro t ht hv₀_in
    have hc4 := hCard4 t (hFiltMem ht).1
    rw [hTetInsert t ht, Finset.insert_eq_of_mem hv₀_in] at hc4
    have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
    dsimp only [oppFace] at hc4
    omega
  have hOppImg : ∀ t, K₀.pos '' (oppFace t : Set (Fin K₀.n)) =
      ({K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2} : Set R3) := by
    intro t
    ext y
    simp [oppFace]
  have hTriSetEq : ∀ t, annTriSet (K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2) =
      K₀.geomMap '' simplexCarrier K₀.n (oppFace t) := by
    intro t
    unfold annTriSet
    rw [hSimpHull (oppFace t), hOppImg t]
  have hSurfMem : ∀ y : R3, y ∈ annSurfCarrier L_raw ↔
      ∃ t ∈ tets_filt, ∃ w ∈ simplexCarrier K₀.n (oppFace t), K₀.geomMap w = y := by
    intro y
    unfold annSurfCarrier
    simp only [Set.mem_ofPred_eq, L_raw, csus_r0l_hlk_emitRaw, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      rw [hTriSetEq t] at hy
      rcases hy with ⟨w, hw, rfl⟩
      exact ⟨t, ht, w, hw, rfl⟩
    · rintro ⟨t, ht, w, hw, rfl⟩
      refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
      rw [hTriSetEq t]
      exact ⟨w, hw, rfl⟩

  
  have hConf : ∀ τ₁ ∈ L_raw, ∀ τ₂ ∈ L_raw,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hτ₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hτ₂
    rw [hTriSetEq t₁, hTriSetEq t₂, ← hOppImg t₁, ← hOppImg t₂,
      ← Set.image_inter hInjPos, ← Finset.coe_inter, ← hSimpHull (oppFace t₁ ∩ oppFace t₂)]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
      have hw₁_car : w₁ ∈ K₀.carrier := ⟨t₁, (hFiltMem ht₁).1, hSimp_mono (hOppSub t₁) hw₁⟩
      have hw₂_car : w₂ ∈ K₀.carrier := ⟨t₂, (hFiltMem ht₂).1, hSimp_mono (hOppSub t₂) hw₂⟩
      have hwEq : w₁ = w₂ := hInj hw₁_car hw₂_car hEq.symm
      refine ⟨w₁, ⟨hw₁.1, hw₁.2.1, fun i hi => ?_⟩, rfl⟩
      rw [Finset.mem_inter, not_and_or] at hi
      rcases hi with hi₁ | hi₂
      · exact hw₁.2.2 i hi₁
      · rw [hwEq]; exact hw₂.2.2 i hi₂
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hSimp_mono Finset.inter_subset_left hw, rfl⟩,
        ⟨w, hSimp_mono Finset.inter_subset_right hw, rfl⟩⟩

  
  have hp₀_not : p₀ ∉ annSurfCarrier L_raw := by
    intro hp
    obtain ⟨t, ht, w, hw, hw_eq⟩ := (hSurfMem p₀).mp hp
    have hw_car : w ∈ K₀.carrier := ⟨t, (hFiltMem ht).1, hSimp_mono (hOppSub t) hw⟩
    have hv₀_in_tet : v₀ ∈ tetFinset t := by rw [hTetInsert t ht]; exact Finset.mem_insert_self _ _
    have hδ_car : δ v₀ ∈ K₀.carrier := ⟨t, (hFiltMem ht).1, hδ_simp v₀ _ hv₀_in_tet⟩
    have hwEq : w = δ v₀ := hInj hw_car hδ_car (by rw [hw_eq, hδ_geom])
    have hEval := congr_fun hwEq v₀
    rw [hw.2.2 v₀ (hv₀_not_opp t ht)] at hEval
    dsimp only [δ] at hEval
    simp at hEval

  
  have hRayLe1 : ∀ y₁ ∈ annSurfCarrier L_raw, ∀ y₂ ∈ annSurfCarrier L_raw, ∀ s : ℝ,
      0 < s → s ≤ 1 → y₂ - p₀ = s • (y₁ - p₀) → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ s hs0 hs1 hray
    obtain ⟨t₁, ht₁, w₁, hw₁, rfl⟩ := (hSurfMem y₁).mp hy₁
    obtain ⟨t₂, ht₂, w₂, hw₂, rfl⟩ := (hSurfMem y₂).mp hy₂
    have hv₀_in₁ : v₀ ∈ tetFinset t₁ := by rw [hTetInsert t₁ ht₁]; exact Finset.mem_insert_self _ _
    let z₁ : Fin K₀.n → ℝ := fun i => (1 - s) * δ v₀ i + s * w₁ i
    have hz₁_simp : z₁ ∈ simplexCarrier K₀.n (tetFinset t₁) :=
      hSimp_conv (by linarith) (le_of_lt hs0) (by ring)
        (hδ_simp v₀ _ hv₀_in₁) (hSimp_mono (hOppSub t₁) hw₁)
    have hz₁_car : z₁ ∈ K₀.carrier := ⟨t₁, (hFiltMem ht₁).1, hz₁_simp⟩
    have hw₂_car : w₂ ∈ K₀.carrier := ⟨t₂, (hFiltMem ht₂).1, hSimp_mono (hOppSub t₂) hw₂⟩
    have hz₁_geom : K₀.geomMap z₁ = K₀.geomMap w₂ := by
      dsimp only [z₁]
      rw [hGeom_lin2, hδ_geom]
      have hsub : (1 - s) • p₀ + s • K₀.geomMap w₁ = p₀ + s • (K₀.geomMap w₁ - p₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, ← hray]
      abel
    have hEq_zw : z₁ = w₂ := hInj hz₁_car hw₂_car hz₁_geom
    have hEval := congr_fun hEq_zw v₀
    dsimp only [z₁, δ] at hEval
    rw [hw₁.2.2 v₀ (hv₀_not_opp t₁ ht₁), hw₂.2.2 v₀ (hv₀_not_opp t₂ ht₂)] at hEval
    simp only [↓reduceIte, mul_one, mul_zero, add_zero] at hEval
    have hs_eq1 : s = 1 := by linarith
    rw [hs_eq1, one_smul] at hray
    exact (sub_left_inj.mp hray).symm

  have hRayUniq : ∀ y₁ ∈ annSurfCarrier L_raw, ∀ y₂ ∈ annSurfCarrier L_raw, ∀ s : ℝ,
      0 < s → y₂ - p₀ = s • (y₁ - p₀) → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ s hs hray
    rcases le_total s 1 with hs1 | h1s
    · exact hRayLe1 y₁ hy₁ y₂ hy₂ s hs hs1 hray
    · have hinv0 : 0 < s⁻¹ := inv_pos.mpr hs
      have hinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1s
      have hray_inv : y₁ - p₀ = s⁻¹ • (y₂ - p₀) := by
        rw [hray, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
      exact (hRayLe1 y₂ hy₂ y₁ hy₁ s⁻¹ hinv0 hinv1 hray_inv).symm

  
  have hSub_W : annSurfCarrier L_raw ⊆ W_core := by
    intro y hy
    obtain ⟨t, ht, w, hw, rfl⟩ := (hSurfMem y).mp hy
    rw [← hImg]
    exact ⟨w, ⟨t, (hFiltMem ht).1, hSimp_mono (hOppSub t) hw⟩, rfl⟩

  
  have hFinal : ∀ (D_tets : Finset (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (D_verts : Finset (Fin K₀.n)) (D_edges : Finset (Finset (Fin K₀.n))),
      (∀ t, t ∈ D_tets ↔ t ∈ tets_filt) →
      D_tets.card = tets_filt.length →
      (∀ w, w ∈ D_verts ↔ w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t) →
      (∀ e, e ∈ D_edges ↔ e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets, e ⊆ tetFinset t) →
      annNegTwoChi L_raw = (-2 : ℤ) * ((D_verts.card : ℤ) - (D_edges.card : ℤ) + (D_tets.card : ℤ)) ∧
      (∀ y ∈ annSurfCarrier L_raw,
        (y ∈ F_core → ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∧
        (y ∉ F_core → ∃ t₀ ∈ D_tets, ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
          ∃ z ∈ simplexCarrier K₀.n (tetFinset t₀),
            K₀.geomMap z = (1 - θ) • p₀ + θ • y ∧ K₀.geomMap z ∈ W_core \ F_core)) ∧
      (∀ t₀ ∈ D_tets, ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
        K₀.geomMap z ≠ p₀ →
        ∃ y ∈ annSurfCarrier L_raw, ∃ Λ ∈ Set.Ioc (0 : ℝ) 1,
          K₀.geomMap z - p₀ = Λ • (y - p₀)) := by
    intro D_tets D_verts D_edges hDtets_mem hDtets_card hDverts_mem hDedges_mem
    refine ⟨?_, ?_, ?_⟩
    · 
      have hLen_L : L_raw.length = D_tets.card := by
        dsimp only [L_raw, csus_r0l_hlk_emitRaw]
        rw [List.length_map, hDtets_card]
      have hLen_V : (annSurfVerts L_raw).length = D_verts.card := by
        have hNodup_ann : (annSurfVerts L_raw).Nodup := by
          unfold annSurfVerts
          exact @List.nodup_dedup R3 (Classical.decEq R3) _
        let V_list : List R3 := D_verts.toList.map K₀.pos
        have hNodup_V : V_list.Nodup := (Finset.nodup_toList D_verts).map hInjPos
        have hPerm : (annSurfVerts L_raw).Perm V_list := by
          rw [List.perm_ext_iff_of_nodup hNodup_ann hNodup_V]
          intro q
          have hL : q ∈ annSurfVerts L_raw ↔
              ∃ t ∈ tets_filt, q ∈ [K₀.pos t.2.1, K₀.pos t.2.2.1, K₀.pos t.2.2.2] := by
            unfold annSurfVerts
            rw [@List.mem_dedup R3 (Classical.decEq R3)]
            simp [L_raw, tets_filt, csus_r0l_hlk_emitRaw, List.mem_flatMap, List.mem_map]
          rw [hL]
          simp only [V_list, List.mem_map, Finset.mem_toList, hDverts_mem]
          constructor
          · rintro ⟨t, ht, hq⟩
            have htD : t ∈ D_tets := (hDtets_mem t).mpr ht
            have hv0_not := hv₀_not_opp t ht
            simp only [oppFace, Finset.mem_insert, Finset.mem_singleton, not_or] at hv0_not
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact ⟨t.2.1, ⟨Ne.symm hv0_not.1, t, htD, by simp [tetFinset]⟩, rfl⟩
            · exact ⟨t.2.2.1, ⟨Ne.symm hv0_not.2.1, t, htD, by simp [tetFinset]⟩, rfl⟩
            · exact ⟨t.2.2.2, ⟨Ne.symm hv0_not.2.2, t, htD, by simp [tetFinset]⟩, rfl⟩
          · rintro ⟨w, ⟨hw_ne, t, htD, hw_tet⟩, rfl⟩
            have ht : t ∈ tets_filt := (hDtets_mem t).mp htD
            rw [hTetInsert t ht, Finset.mem_insert] at hw_tet
            rcases hw_tet with rfl | hw_opp
            · exact absurd rfl hw_ne
            · simp only [oppFace, Finset.mem_insert, Finset.mem_singleton] at hw_opp
              refine ⟨t, ht, ?_⟩
              rcases hw_opp with rfl | rfl | rfl <;> simp
        calc (annSurfVerts L_raw).length
            = V_list.length := hPerm.length_eq
          _ = D_verts.card := by simp [V_list]
      have hIdxLen : ∀ l : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
          (l.flatMap triIdxEdges).length = 3 * l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          have h3 : (triIdxEdges hd).length = 3 := rfl
          simp only [List.flatMap_cons, List.length_append, h3, List.length_cons, ih]
          omega
      let E_dir : Finset (Fin K₀.n × Fin K₀.n) := idxDirEdges.toFinset
      let E_bdry : Finset (Fin K₀.n × Fin K₀.n) := E_dir.filter (fun e => (e.2, e.1) ∉ E_dir)
      have hEdir_mem : ∀ e, e ∈ E_dir ↔ e ∈ idxDirEdges := fun _ => List.mem_toFinset
      have hEdir_card : E_dir.card = 3 * D_tets.card := by
        rw [List.toFinset_card_of_nodup hIdxNodup, hIdxLen tets_filt, hDtets_card]
      have hBdryLen : (annBdryEdges L_raw).length = E_bdry.card := by
        let idxBdryList := idxDirEdges.filter
          (fun e => @decide (((φ e).2, (φ e).1) ∉ idxDirEdges.map φ) (Classical.propDecidable _))
        have hLen1 : (annBdryEdges L_raw).length = idxBdryList.length := by
          unfold annBdryEdges
          rw [hDirMap, List.filter_map, List.length_map]
          rfl
        have hPermB : idxBdryList.Perm E_bdry.toList := by
          rw [List.perm_ext_iff_of_nodup (hIdxNodup.filter _) (Finset.nodup_toList E_bdry)]
          intro e
          simp only [E_bdry, List.mem_filter, Finset.mem_toList, Finset.mem_filter,
            hEdir_mem, @decide_eq_true_iff _ (Classical.propDecidable _)]
          have hSwap : ((φ e).2, (φ e).1) = φ (e.2, e.1) := rfl
          rw [hSwap, List.mem_map_of_injective hInj_φ]
        rw [hLen1, hPermB.length_eq, Finset.length_toList]
      let toPair : Fin K₀.n × Fin K₀.n → Finset (Fin K₀.n) := fun e => {e.1, e.2}
      have hEdgeProps : ∀ e ∈ E_dir, e.1 ≠ e.2 ∧ v₀ ∉ toPair e ∧
          ∃ t ∈ D_tets, toPair e ⊆ tetFinset t := by
        intro e he
        rw [hEdir_mem] at he
        obtain ⟨t, ht, he_tri⟩ := List.mem_flatMap.mp he
        have htD : t ∈ D_tets := (hDtets_mem t).mpr ht
        obtain ⟨_, _, _, h23, h24, h34⟩ := hTetDist t (hFiltMem ht).1
        have hv0_not := hv₀_not_opp t ht
        simp only [oppFace, Finset.mem_insert, Finset.mem_singleton, not_or] at hv0_not
        dsimp only [triIdxEdges] at he_tri
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_tri
        rcases he_tri with rfl | rfl | rfl
        · refine ⟨h23, by simp [toPair, hv0_not.1, hv0_not.2.1], t, htD, ?_⟩
          intro x hx; simp only [toPair, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · refine ⟨h34, by simp [toPair, hv0_not.2.1, hv0_not.2.2], t, htD, ?_⟩
          intro x hx; simp only [toPair, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · refine ⟨h24.symm, by simp [toPair, hv0_not.2.2, hv0_not.1], t, htD, ?_⟩
          intro x hx; simp only [toPair, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hMaps_dir : ∀ e ∈ E_dir, toPair e ∈ D_edges := by
        intro e he
        obtain ⟨hne, hv0_not, t, htD, hsub⟩ := hEdgeProps e he
        exact (hDedges_mem (toPair e)).mpr ⟨Finset.card_pair hne, hv0_not, t, htD, hsub⟩
      have hMaps_bdry : ∀ e ∈ E_bdry, toPair e ∈ D_edges :=
        fun e he => hMaps_dir e (Finset.filter_subset _ _ he)
      have hFiberTwo : ∀ s ∈ D_edges,
          (E_dir.filter (fun e => toPair e = s)).card +
            (E_bdry.filter (fun e => toPair e = s)).card = 2 := by
        intro s hs
        obtain ⟨hs_card, hv0_not_s, t, htD, hs_sub⟩ := (hDedges_mem s).mp hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
        have ht : t ∈ tets_filt := (hDtets_mem t).mp htD
        have ha_tet : a ∈ tetFinset t := hs_sub (by simp)
        have hb_tet : b ∈ tetFinset t := hs_sub (by simp)
        rw [hTetInsert t ht] at ha_tet hb_tet
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv0_not_s
        have ha_opp : a ∈ oppFace t := by
          rcases Finset.mem_insert.mp ha_tet with rfl | h
          · exact absurd rfl hv0_not_s.1
          · exact h
        have hb_opp : b ∈ oppFace t := by
          rcases Finset.mem_insert.mp hb_tet with rfl | h
          · exact absurd rfl hv0_not_s.2
          · exact h
        have hEither : (a, b) ∈ E_dir ∨ (b, a) ∈ E_dir := by
          simp only [hEdir_mem, idxDirEdges, List.mem_flatMap]
          simp only [oppFace, Finset.mem_insert, Finset.mem_singleton] at ha_opp hb_opp
          rcases ha_opp with rfl | rfl | rfl <;> rcases hb_opp with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨t, ht, by simp [triIdxEdges]⟩
          · exact Or.inr ⟨t, ht, by simp [triIdxEdges]⟩
          · exact Or.inr ⟨t, ht, by simp [triIdxEdges]⟩
          · exact absurd rfl hab
          · exact Or.inl ⟨t, ht, by simp [triIdxEdges]⟩
          · exact Or.inl ⟨t, ht, by simp [triIdxEdges]⟩
          · exact Or.inr ⟨t, ht, by simp [triIdxEdges]⟩
          · exact absurd rfl hab
        have hPairIff : ∀ e ∈ E_dir, toPair e = {a, b} ↔ e = (a, b) ∨ e = (b, a) := by
          intro e he
          have hne_e : e.1 ≠ e.2 := (hEdgeProps e he).1
          constructor
          · intro hEq
            have he1 : e.1 ∈ ({a, b} : Finset (Fin K₀.n)) := by rw [← hEq]; simp [toPair]
            have he2 : e.2 ∈ ({a, b} : Finset (Fin K₀.n)) := by rw [← hEq]; simp [toPair]
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
            rcases he1 with h1a | h1b <;> rcases he2 with h2a | h2b
            · exfalso; exact hne_e (h1a.trans h2a.symm)
            · exact Or.inl (Prod.ext h1a h2b)
            · exact Or.inr (Prod.ext h1b h2a)
            · exfalso; exact hne_e (h1b.trans h2b.symm)
          · rintro (rfl | rfl)
            · rfl
            · exact Finset.pair_comm b a
        have hab_pair_ne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
        by_cases hab_in : (a, b) ∈ E_dir <;> by_cases hba_in : (b, a) ∈ E_dir
        · have hF1 : E_dir.filter (fun e => toPair e = {a, b}) = {(a, b), (b, a)} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨he, hp⟩ => (hPairIff e he).mp hp,
              fun h => by
                rcases h with rfl | rfl
                · exact ⟨hab_in, rfl⟩
                · exact ⟨hba_in, Finset.pair_comm b a⟩⟩
          have hF2 : E_bdry.filter (fun e => toPair e = {a, b}) = ∅ := by
            ext e
            simp only [E_bdry, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro ⟨he_in, he_not⟩ hp
            rcases (hPairIff e he_in).mp hp with rfl | rfl
            · exact he_not hba_in
            · exact he_not hab_in
          rw [hF1, hF2, Finset.card_pair hab_pair_ne, Finset.card_empty]
        · have hF1 : E_dir.filter (fun e => toPair e = {a, b}) = {(a, b)} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨he, hp⟩ => by
              rcases (hPairIff e he).mp hp with rfl | rfl
              · rfl
              · exact absurd he hba_in,
              fun h => by subst h; exact ⟨hab_in, rfl⟩⟩
          have hF2 : E_bdry.filter (fun e => toPair e = {a, b}) = {(a, b)} := by
            ext e
            simp only [E_bdry, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨⟨he, _⟩, hp⟩ => by
              rcases (hPairIff e he).mp hp with rfl | rfl
              · rfl
              · exact absurd he hba_in,
              fun h => by subst h; exact ⟨⟨hab_in, hba_in⟩, rfl⟩⟩
          rw [hF1, hF2, Finset.card_singleton]
        · have hF1 : E_dir.filter (fun e => toPair e = {a, b}) = {(b, a)} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨he, hp⟩ => by
              rcases (hPairIff e he).mp hp with rfl | rfl
              · exact absurd he hab_in
              · rfl,
              fun h => by subst h; exact ⟨hba_in, Finset.pair_comm b a⟩⟩
          have hF2 : E_bdry.filter (fun e => toPair e = {a, b}) = {(b, a)} := by
            ext e
            simp only [E_bdry, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨⟨he, _⟩, hp⟩ => by
              rcases (hPairIff e he).mp hp with rfl | rfl
              · exact absurd he hab_in
              · rfl,
              fun h => by subst h; exact ⟨⟨hba_in, hab_in⟩, Finset.pair_comm b a⟩⟩
          rw [hF1, hF2, Finset.card_singleton]
        · exact absurd hEither (not_or.mpr ⟨hab_in, hba_in⟩)
      have hSum_dir : (∑ s ∈ D_edges, (E_dir.filter (fun e => toPair e = s)).card) = E_dir.card := by
        simpa only [Finset.card_eq_sum_ones] using
          Finset.sum_fiberwise_of_maps_to hMaps_dir (fun _ => (1 : ℕ))
      have hSum_bdry : (∑ s ∈ D_edges, (E_bdry.filter (fun e => toPair e = s)).card) = E_bdry.card := by
        simpa only [Finset.card_eq_sum_ones] using
          Finset.sum_fiberwise_of_maps_to hMaps_bdry (fun _ => (1 : ℕ))
      have hDouble : 3 * D_tets.card + (annBdryEdges L_raw).length = 2 * D_edges.card := by
        rw [← hEdir_card, hBdryLen, ← hSum_dir, ← hSum_bdry, ← Finset.sum_add_distrib]
        calc (∑ s ∈ D_edges, ((E_dir.filter (fun e => toPair e = s)).card +
                (E_bdry.filter (fun e => toPair e = s)).card))
            = ∑ _s ∈ D_edges, 2 := Finset.sum_congr rfl hFiberTwo
          _ = D_edges.card * 2 := by simp
          _ = 2 * D_edges.card := Nat.mul_comm _ _
      have hDoubleZ : (3 : ℤ) * (D_tets.card : ℤ) + ((annBdryEdges L_raw).length : ℤ) =
          (2 : ℤ) * (D_edges.card : ℤ) := by exact_mod_cast hDouble
      unfold annNegTwoChi
      rw [hLen_L, hLen_V]
      linarith
    · 
      intro y hy
      obtain ⟨t₀, ht₀, w_y, hwy_simp, rfl⟩ := (hSurfMem y).mp hy
      have ht₀_D : t₀ ∈ D_tets := (hDtets_mem t₀).mpr ht₀
      have ht₀_mem : t₀ ∈ K₀.tets := (hFiltMem ht₀).1
      have hv₀_in₀ : v₀ ∈ tetFinset t₀ := by
        rw [hTetInsert t₀ ht₀]; exact Finset.mem_insert_self _ _
      have hwy_car : w_y ∈ K₀.carrier := ⟨t₀, ht₀_mem, hSimp_mono (hOppSub t₀) hwy_simp⟩
      let z_ray : ℝ → Fin K₀.n → ℝ := fun θ i => (1 - θ) * δ v₀ i + θ * w_y i
      have hz_simp : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          z_ray θ ∈ simplexCarrier K₀.n (tetFinset t₀) := fun θ hθ =>
        hSimp_conv (by linarith [hθ.2]) hθ.1 (by ring)
          (hδ_simp v₀ _ hv₀_in₀) (hSimp_mono (hOppSub t₀) hwy_simp)
      have hz_geom : ∀ θ : ℝ, K₀.geomMap (z_ray θ) = (1 - θ) • p₀ + θ • K₀.geomMap w_y := by
        intro θ
        dsimp only [z_ray]
        rw [hGeom_lin2, hδ_geom]
      refine ⟨?_, ?_⟩
      · intro hy_F θ hθ
        rw [← hz_geom θ]
        refine (hFull (z_ray θ) ⟨t₀, ht₀_mem, hz_simp θ hθ⟩).mpr ?_
        intro v hv_pos
        by_cases hv : v = v₀
        · exact hv ▸ hv₀_mem
        · dsimp only [z_ray, δ] at hv_pos
          simp only [hv, ↓reduceIte, mul_zero, zero_add] at hv_pos
          have hwy_v_pos : 0 < w_y v := by
            rcases lt_or_eq_of_le (hwy_simp.1 v) with hpos | hzero
            · exact hpos
            · rw [← hzero, mul_zero] at hv_pos; exact absurd hv_pos (lt_irrefl 0)
          exact (hFull w_y hwy_car).mp hy_F v hwy_v_pos
      · intro hy_notF
        refine ⟨t₀, ht₀_D, fun θ hθ => ?_⟩
        have hθ_cc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hθ.1, hθ.2⟩
        have hz_car : z_ray θ ∈ K₀.carrier := ⟨t₀, ht₀_mem, hz_simp θ hθ_cc⟩
        refine ⟨z_ray θ, hz_simp θ hθ_cc, hz_geom θ, ?_⟩
        refine ⟨hImg ▸ ⟨z_ray θ, hz_car, rfl⟩, ?_⟩
        have hNotAll : ¬ ∀ v : Fin K₀.n, 0 < w_y v → v ∈ V_S₀ :=
          fun hAll => hy_notF ((hFull w_y hwy_car).mpr hAll)
        simp only [not_forall] at hNotAll
        obtain ⟨v_star, hv_pos, hv_not_VS⟩ := hNotAll
        intro hz_inF
        have hz_v_pos : 0 < z_ray θ v_star := by
          dsimp only [z_ray]
          have h1 : 0 ≤ (1 - θ) * δ v₀ v_star :=
            mul_nonneg (by linarith [hθ.2]) (hδ_nonneg v₀ v_star)
          have h2 : 0 < θ * w_y v_star := mul_pos hθ.1 hv_pos
          linarith
        exact hv_not_VS ((hFull (z_ray θ) hz_car).mp hz_inF v_star hz_v_pos)
    · 
      intro t₀ ht₀_D z hz hz_ne
      have ht₀ : t₀ ∈ tets_filt := (hDtets_mem t₀).mp ht₀_D
      let S₀ := oppFace t₀
      have hv₀_not_S₀ : v₀ ∉ S₀ := hv₀_not_opp t₀ ht₀
      have hSumTet : (∑ i ∈ tetFinset t₀, z i) = 1 := by
        rw [Finset.sum_subset (tetFinset t₀).subset_univ (fun i _ hi => hz.2.2 i hi)]
        exact hz.2.1
      rw [hTetInsert t₀ ht₀, Finset.sum_insert hv₀_not_S₀] at hSumTet
      let Λ : ℝ := ∑ i ∈ S₀, z i
      have hΛ_eq : z v₀ + Λ = 1 := hSumTet
      have hΛ_le1 : Λ ≤ 1 := by linarith [hz.1 v₀]
      have hΛ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun i _ => hz.1 i
      have hΛ_ne : Λ ≠ 0 := by
        intro hΛ0
        have hz_S₀ : ∀ i ∈ S₀, z i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz.1 i)).mp hΛ0
        have hz_eq_δ : z = δ v₀ := by
          ext i
          dsimp only [δ]
          by_cases hiv : i = v₀
          · simp only [hiv, ↓reduceIte]; linarith
          · simp only [hiv, ↓reduceIte]
            by_cases hiS : i ∈ S₀
            · exact hz_S₀ i hiS
            · refine hz.2.2 i ?_
              rw [hTetInsert t₀ ht₀, Finset.mem_insert]
              exact not_or.mpr ⟨hiv, hiS⟩
        exact hz_ne (by rw [hz_eq_δ, hδ_geom])
      have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ_nonneg hΛ_ne.symm
      let w_y : Fin K₀.n → ℝ := fun i => if i = v₀ then 0 else Λ⁻¹ * z i
      have hwy_simp : w_y ∈ simplexCarrier K₀.n S₀ := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · dsimp only [w_y]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hΛ_pos)) (hz.1 i)
        · have hsub : (∑ i : Fin K₀.n, w_y i) = ∑ i ∈ S₀, w_y i := by
            symm
            refine Finset.sum_subset S₀.subset_univ (fun i _ hi => ?_)
            dsimp only [w_y]
            split_ifs with hiv
            · rfl
            · rw [hz.2.2 i (by rw [hTetInsert t₀ ht₀, Finset.mem_insert]; exact not_or.mpr ⟨hiv, hi⟩),
                mul_zero]
          rw [hsub]
          have hcongr : (∑ i ∈ S₀, w_y i) = ∑ i ∈ S₀, Λ⁻¹ * z i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            dsimp only [w_y]
            split_ifs with hiv
            · exfalso; exact hv₀_not_S₀ (hiv ▸ hi)
            · rfl
          rw [hcongr, ← Finset.mul_sum, inv_mul_cancel₀ hΛ_ne]
        · dsimp only [w_y]
          split_ifs with hiv
          · rfl
          · rw [hz.2.2 i (by rw [hTetInsert t₀ ht₀, Finset.mem_insert]; exact not_or.mpr ⟨hiv, hi⟩),
              mul_zero]
      let y : R3 := K₀.geomMap w_y
      have hy_surf : y ∈ annSurfCarrier L_raw := (hSurfMem y).mpr ⟨t₀, ht₀, w_y, hwy_simp, rfl⟩
      have hz_decomp : z = fun i => (1 - Λ) * δ v₀ i + Λ * w_y i := by
        ext i
        dsimp only [δ, w_y]
        by_cases hiv : i = v₀
        · simp [hiv]; linarith
        · simp [hiv, mul_inv_cancel_left₀ hΛ_ne]
      refine ⟨y, hy_surf, Λ, ⟨hΛ_pos, hΛ_le1⟩, ?_⟩
      conv_lhs => rw [hz_decomp]
      rw [hGeom_lin2, hδ_geom]
      dsimp only [p₀, y]
      rw [sub_smul, one_smul, smul_sub]
      abel

  dsimp only [csus_r0l_hlk_CombPreSurfAndChiSpec]
  let D_tets_tgt := @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) tets_filt
  let D_verts_tgt := @Finset.filter _
    (fun w : Fin K₀.n => w ≠ v₀ ∧ ∃ t ∈ D_tets_tgt, w ∈ tetFinset t)
    (fun _ => Classical.propDecidable _) Finset.univ
  let D_edges_tgt := @Finset.filter _
    (fun e : Finset (Fin K₀.n) => e.card = 2 ∧ v₀ ∉ e ∧ ∃ t ∈ D_tets_tgt, e ⊆ tetFinset t)
    (fun _ => Classical.propDecidable _) Finset.univ
  obtain ⟨hChi, hR5a, hR5b⟩ := hFinal D_tets_tgt D_verts_tgt D_edges_tgt
    (fun _ => @List.mem_toFinset _ (fun a b => Classical.propDecidable (a = b)) _ _)
    (@List.toFinset_card_of_nodup _ (fun a b => Classical.propDecidable (a = b)) _ hFiltNodup)
    (fun _ => by simp only [D_verts_tgt, Finset.mem_filter, Finset.mem_univ, true_and])
    (fun _ => by simp only [D_edges_tgt, Finset.mem_filter, Finset.mem_univ, true_and])
  exact ⟨hInjPos, hCard4, hNodup_L, hNodup_dir, hNonCol, hConf,
    hChi, hp₀_not, hRayUniq, hSub_W, hR5a, hR5b⟩


theorem csus_r0l_hlk_digraph_fan_from_tet_conn : ∀ (K₀ : CombMan3) (v₀ : Fin K₀.n)
      (P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool),
      Function.Injective K₀.pos →
      (K₀.tets.map tetFinset).Nodup →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      (∀ t ∈ K₀.tets, P_tet t = true → t.1 = v₀) →
      (annDirEdges (csus_r0l_hlk_emitRaw K₀ P_tet)).Nodup →
      (letI := Classical.propDecidable
       let D_tets := (K₀.tets.filter P_tet).toFinset
       let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
         (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
       ∀ w ∈ D_verts, csus_r0l_hlk_TetConnAt K₀ D_tets w) →
      ∀ p ∈ annSurfVerts (csus_r0l_hlk_emitRaw K₀ P_tet),
        IsValidVertexFan (annLinkArrows (csus_r0l_hlk_emitRaw K₀ P_tet) p) p :=
by
  intro K₀ v₀ P_tet hInjPos hMapNodup hCard4 hFirst hNodupDir hConn p hp
  have hConnAt : ∀ w : Fin K₀.n, w ≠ v₀ →
      (∃ t ∈ K₀.tets.filter P_tet, w ∈ tetFinset t) →
      ∀ t_a ∈ K₀.tets.filter P_tet, ∀ t_b ∈ K₀.tets.filter P_tet,
        w ∈ tetFinset t_a → w ∈ tetFinset t_b →
        Relation.ReflTransGen
          (fun x y => x ∈ K₀.tets.filter P_tet ∧ y ∈ K₀.tets.filter P_tet ∧
            w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
            3 ≤ (tetFinset x ∩ tetFinset y).card)
          t_a t_b := by
    intro w hw_ne ⟨t₀, ht₀, hw₀⟩ t_a hta t_b htb hwa hwb
    let decTet : DecidableEq (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
      fun a b => Classical.propDecidable (a = b)
    let D_tets := @List.toFinset _ decTet (K₀.tets.filter P_tet)
    let D_verts := @Finset.filter (Fin K₀.n)
      (fun u => u ≠ v₀ ∧ ∃ t ∈ D_tets, u ∈ tetFinset t)
      (fun u => Classical.propDecidable _) Finset.univ
    have hw_D : w ∈ D_verts := by
      rw [@Finset.mem_filter _ _ (fun u => Classical.propDecidable _)]
      exact ⟨Finset.mem_univ w, hw_ne, t₀, (@List.mem_toFinset _ decTet _ _).mpr ht₀, hw₀⟩
    have hRT : Relation.ReflTransGen
        (fun x y => x ∈ D_tets ∧ y ∈ D_tets ∧ w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
          3 ≤ (tetFinset x ∩ tetFinset y).card) t_a t_b :=
      hConn w hw_D t_a ((@List.mem_toFinset _ decTet _ _).mpr hta)
        t_b ((@List.mem_toFinset _ decTet _ _).mpr htb) hwa hwb
    clear htb hwb
    induction hRT with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact ih.tail ⟨(@List.mem_toFinset _ decTet _ _).mp hstep.1,
          (@List.mem_toFinset _ decTet _ _).mp hstep.2.1,
          hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
  have hDist4 : ∀ t ∈ K₀.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hc := hCard4 t ht
    dsimp only [tetFinset] at hc
    have hle3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card ≤ 3 := by
      calc ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card
          ≤ ({t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({t.2.2.2} : Finset (Fin K₀.n)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by rw [Finset.card_singleton]
    have hle2 : ({t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card ≤ 2 := by
      calc ({t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card
          ≤ ({t.2.2.2} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]
    have hn1 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    rw [Finset.card_insert_of_notMem hn1] at hc
    have hc3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card = 3 := by omega
    have hn2 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc3
      omega
    rw [Finset.card_insert_of_notMem hn2] at hc3
    have hc2 : ({t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)).card = 2 := by omega
    have hn3 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin K₀.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm, Finset.card_singleton] at hc2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn1 hn2 hn3
    exact ⟨hn1.1, hn1.2.1, hn1.2.2, hn2.1, hn2.2, hn3⟩
  have hSubArrows : ∀ (L : List AnnTri3) (q : R3),
      List.Sublist ((annLinkArrows L q).map (fun e => (q, e.1))) (annDirEdges L) ∧
      List.Sublist ((annLinkArrows L q).map (fun e => (e.2, q))) (annDirEdges L) := by
    intro L q
    induction L with
    | nil =>
        simp [annLinkArrows, annDirEdges]
    | cons τ Ls ih =>
        rcases ih with ⟨ih1, ih2⟩
        have hConsArrow : annLinkArrows (τ :: Ls) q = annLinkArrows [τ] q ++ annLinkArrows Ls q := by
          unfold annLinkArrows
          rw [← List.filterMap_append]
          rfl
        have hConsDir : annDirEdges (τ :: Ls) =
            [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ++ annDirEdges Ls := rfl
        have hHead :
            List.Sublist ((annLinkArrows [τ] q).map (fun e => (q, e.1)))
              [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
            List.Sublist ((annLinkArrows [τ] q).map (fun e => (e.2, q)))
              [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
          by_cases h1 : q = τ.1
          · have hA1 : annLinkArrows [τ] q = [(τ.2.1, τ.2.2)] := by
              unfold annLinkArrows
              dsimp only [List.filterMap_cons, List.filterMap_nil]
              rw [@decide_eq_true _ (Classical.propDecidable _) h1]
              rfl
            rw [hA1, h1]
            exact ⟨List.Sublist.cons_cons _ (List.nil_sublist _),
              List.Sublist.cons _ (List.Sublist.cons _
                (List.Sublist.cons_cons _ (List.nil_sublist _)))⟩
          · by_cases h2 : q = τ.2.1
            · have hA2 : annLinkArrows [τ] q = [(τ.2.2, τ.1)] := by
                unfold annLinkArrows
                dsimp only [List.filterMap_cons, List.filterMap_nil]
                rw [@decide_eq_false _ (Classical.propDecidable _) h1,
                  @decide_eq_true _ (Classical.propDecidable _) h2]
                rfl
              rw [hA2, h2]
              exact ⟨List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)),
                List.Sublist.cons_cons _ (List.nil_sublist _)⟩
            · by_cases h3 : q = τ.2.2
              · have hA3 : annLinkArrows [τ] q = [(τ.1, τ.2.1)] := by
                  unfold annLinkArrows
                  dsimp only [List.filterMap_cons, List.filterMap_nil]
                  rw [@decide_eq_false _ (Classical.propDecidable _) h1,
                    @decide_eq_false _ (Classical.propDecidable _) h2,
                    @decide_eq_true _ (Classical.propDecidable _) h3]
                  rfl
                rw [hA3, h3]
                exact ⟨List.Sublist.cons _ (List.Sublist.cons _
                    (List.Sublist.cons_cons _ (List.nil_sublist _))),
                  List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))⟩
              · have hA4 : annLinkArrows [τ] q = [] := by
                  unfold annLinkArrows
                  dsimp only [List.filterMap_cons, List.filterMap_nil]
                  rw [@decide_eq_false _ (Classical.propDecidable _) h1,
                    @decide_eq_false _ (Classical.propDecidable _) h2,
                    @decide_eq_false _ (Classical.propDecidable _) h3]
                  rfl
                rw [hA4]
                exact ⟨List.nil_sublist _, List.nil_sublist _⟩
        rw [hConsArrow, List.map_append, List.map_append, hConsDir]
        exact ⟨hHead.1.append ih1, hHead.2.append ih2⟩
  
  let tets_filt := K₀.tets.filter P_tet
  let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
  have hp_flat : p ∈ L_raw.flatMap (fun τ => [τ.1, τ.2.1, τ.2.2]) := by
    unfold annSurfVerts at hp
    exact (@List.mem_dedup R3 (Classical.decEq R3) p _).mp hp
  obtain ⟨τ₀, hτ₀_mem, hp_τ₀⟩ := List.mem_flatMap.mp hp_flat
  obtain ⟨t₀, ht₀_filt, rfl⟩ := List.mem_map.mp hτ₀_mem
  have hw_ex : ∃ w : Fin K₀.n,
      (w = t₀.2.1 ∨ w = t₀.2.2.1 ∨ w = t₀.2.2.2) ∧ p = K₀.pos w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_τ₀
    rcases hp_τ₀ with h | h | h
    · exact ⟨t₀.2.1, Or.inl rfl, h⟩
    · exact ⟨t₀.2.2.1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨t₀.2.2.2, Or.inr (Or.inr rfl), h⟩
  obtain ⟨w, hw_t₀_cases, rfl⟩ := hw_ex
  have ht₀_mem : t₀ ∈ K₀.tets := (List.mem_filter.mp ht₀_filt).1
  have ht₀_Pt : P_tet t₀ = true := (List.mem_filter.mp ht₀_filt).2
  have ht₀_first : t₀.1 = v₀ := hFirst t₀ ht₀_mem ht₀_Pt
  have ht₀_dist := hDist4 t₀ ht₀_mem
  have hw_ne_v₀ : w ≠ v₀ := by
    rcases hw_t₀_cases with rfl | rfl | rfl
    · rw [← ht₀_first]; exact ht₀_dist.1.symm
    · rw [← ht₀_first]; exact ht₀_dist.2.1.symm
    · rw [← ht₀_first]; exact ht₀_dist.2.2.1.symm
  have hw_in_t₀ : w ∈ tetFinset t₀ := by
    dsimp only [tetFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw_t₀_cases with rfl | rfl | rfl <;> tauto
  
  let idxStep : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Option (Fin K₀.n × Fin K₀.n) :=
    fun t =>
      if w = t.2.1 then some (t.2.2.1, t.2.2.2)
      else if w = t.2.2.1 then some (t.2.2.2, t.2.1)
      else if w = t.2.2.2 then some (t.2.1, t.2.2.1)
      else none
  let A : List (Fin K₀.n × Fin K₀.n) := tets_filt.filterMap idxStep
  have hStepProps : ∀ t ∈ tets_filt, ∀ e : Fin K₀.n × Fin K₀.n,
      idxStep t = some e →
      e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w ∧ tetFinset t = {v₀, w, e.1, e.2} := by
    intro t ht e he
    have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
    have ht_Pt : P_tet t = true := (List.mem_filter.mp ht).2
    have ht1 : t.1 = v₀ := hFirst t ht_mem ht_Pt
    rcases hDist4 t ht_mem with ⟨_, _, _, hd23, hd24, hd34⟩
    dsimp only [idxStep] at he
    by_cases h1 : w = t.2.1
    · simp only [h1, ↓reduceIte] at he
      injection he with he'
      rw [← he']
      exact ⟨hd34, by rw [h1]; exact hd23.symm, by rw [h1]; exact hd24.symm, by
        ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, ht1, h1]⟩
    · simp only [h1, ↓reduceIte] at he
      by_cases h2 : w = t.2.2.1
      · simp only [h2, ↓reduceIte] at he
        injection he with he'
        rw [← he']
        exact ⟨hd24.symm, by rw [h2]; exact hd34.symm, by rw [h2]; exact hd23, by
          ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, ht1, h2]; tauto⟩
      · simp only [h2, ↓reduceIte] at he
        by_cases h3 : w = t.2.2.2
        · simp only [h3, ↓reduceIte] at he
          injection he with he'
          rw [← he']
          exact ⟨hd23, by rw [h3]; exact hd24, by rw [h3]; exact hd34, by
            ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, ht1, h3]; tauto⟩
        · simp only [h3, ↓reduceIte] at he
          cases he
  have hStepTotal : ∀ t ∈ tets_filt, w ∈ tetFinset t →
      ∃ e : Fin K₀.n × Fin K₀.n, idxStep t = some e := by
    intro t ht hwt
    have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
    have ht_Pt : P_tet t = true := (List.mem_filter.mp ht).2
    have ht1 : t.1 = v₀ := hFirst t ht_mem ht_Pt
    dsimp only [tetFinset] at hwt
    simp only [Finset.mem_insert, Finset.mem_singleton, ht1] at hwt
    dsimp only [idxStep]
    by_cases h1 : w = t.2.1
    · exact ⟨(t.2.2.1, t.2.2.2), by simp only [h1, ↓reduceIte]⟩
    · by_cases h2 : w = t.2.2.1
      · refine ⟨(t.2.2.2, t.2.1), ?_⟩
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
      · have h3 : w = t.2.2.2 := by
          rcases hwt with rfl | h | h | h
          · exact False.elim (hw_ne_v₀ rfl)
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact h
        refine ⟨(t.2.1, t.2.2.1), ?_⟩
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        simp only [h3, ↓reduceIte]
  have hArrowsEq : annLinkArrows L_raw (K₀.pos w) =
      A.map (fun e => (K₀.pos e.1, K₀.pos e.2)) := by
    dsimp only [L_raw, csus_r0l_hlk_emitRaw, annLinkArrows, A]
    rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext t
    dsimp only [Function.comp_apply, idxStep]
    by_cases h1 : w = t.2.1
    · subst h1; simp
    · have hp1 : K₀.pos w ≠ K₀.pos t.2.1 := fun h => h1 (hInjPos h)
      by_cases h2 : w = t.2.2.1
      · subst h2; simp [h1, hp1]
      · have hp2 : K₀.pos w ≠ K₀.pos t.2.2.1 := fun h => h2 (hInjPos h)
        by_cases h3 : w = t.2.2.2
        · subst h3; simp [h1, h2, hp1, hp2]
        · have hp3 : K₀.pos w ≠ K₀.pos t.2.2.2 := fun h => h3 (hInjPos h)
          simp [h1, h2, h3, hp1, hp2, hp3]
  
  have hANonempty : ∃ e₀ : Fin K₀.n × Fin K₀.n, e₀ ∈ A := by
    obtain ⟨e₀, he₀⟩ := hStepTotal t₀ ht₀_filt hw_in_t₀
    exact ⟨e₀, List.mem_filterMap.mpr ⟨t₀, ht₀_filt, he₀⟩⟩
  have hALoopW : ∀ e ∈ A, e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w := by
    intro e he
    obtain ⟨t, ht, het⟩ := List.mem_filterMap.mp he
    have hsp := hStepProps t ht e het
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  have hFstNodup : (A.map Prod.fst).Nodup := by
    have hSub1 := (hSubArrows L_raw (K₀.pos w)).1
    have hNd1 : ((annLinkArrows L_raw (K₀.pos w)).map (fun e => (K₀.pos w, e.1))).Nodup :=
      hNodupDir.sublist hSub1
    rw [hArrowsEq, List.map_map] at hNd1
    have hEqMap : A.map ((fun e : R3 × R3 => (K₀.pos w, e.1)) ∘
        fun e : Fin K₀.n × Fin K₀.n => (K₀.pos e.1, K₀.pos e.2)) =
        (A.map Prod.fst).map (fun x => (K₀.pos w, K₀.pos x)) := by
      rw [List.map_map]; rfl
    rw [hEqMap] at hNd1
    exact List.Nodup.of_map _ hNd1
  have hSndNodup : (A.map Prod.snd).Nodup := by
    have hSub2 := (hSubArrows L_raw (K₀.pos w)).2
    have hNd2 : ((annLinkArrows L_raw (K₀.pos w)).map (fun e => (e.2, K₀.pos w))).Nodup :=
      hNodupDir.sublist hSub2
    rw [hArrowsEq, List.map_map] at hNd2
    have hEqMap : A.map ((fun e : R3 × R3 => (e.2, K₀.pos w)) ∘
        fun e : Fin K₀.n × Fin K₀.n => (K₀.pos e.1, K₀.pos e.2)) =
        (A.map Prod.snd).map (fun y => (K₀.pos y, K₀.pos w)) := by
      rw [List.map_map]; rfl
    rw [hEqMap] at hNd2
    exact List.Nodup.of_map _ hNd2
  have hANodup : A.Nodup := List.Nodup.of_map Prod.fst hFstNodup
  have hOutUnique : ∀ x y₁ y₂ : Fin K₀.n, (x, y₁) ∈ A → (x, y₂) ∈ A → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    have hInj := (List.nodup_map_iff_inj_on hANodup).mp hFstNodup
    have heq : (x, y₁) = (x, y₂) := hInj (x, y₁) h1 (x, y₂) h2 rfl
    exact (Prod.mk.inj heq).2
  have hInUnique : ∀ x₁ x₂ y : Fin K₀.n, (x₁, y) ∈ A → (x₂, y) ∈ A → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    have hInj := (List.nodup_map_iff_inj_on hANodup).mp hSndNodup
    have heq : (x₁, y) = (x₂, y) := hInj (x₁, y) h1 (x₂, y) h2 rfl
    exact (Prod.mk.inj heq).1
  have hNo2 : ∀ x y : Fin K₀.n, (x, y) ∈ A → (y, x) ∉ A := by
    intro x y hxy hyx
    obtain ⟨t₁, ht₁, he₁⟩ := List.mem_filterMap.mp hxy
    obtain ⟨t₂, ht₂, he₂⟩ := List.mem_filterMap.mp hyx
    have hp₁ := hStepProps t₁ ht₁ (x, y) he₁
    have hp₂ := hStepProps t₂ ht₂ (y, x) he₂
    have hSetEq : tetFinset t₁ = tetFinset t₂ := by
      rw [hp₁.2.2.2, hp₂.2.2.2]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hTetsNodup : K₀.tets.Nodup := List.Nodup.of_map tetFinset hMapNodup
    have hTetEq : t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hTetsNodup).mp hMapNodup
        t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hSetEq
    rw [hTetEq] at he₁
    rw [he₁] at he₂
    injection he₂ with hpair
    exact hp₁.1 (Prod.mk.inj hpair).1
  let SymRel : Fin K₀.n → Fin K₀.n → Prop := fun a b => (a, b) ∈ A ∨ (b, a) ∈ A
  have hWeak : ∀ e₁ ∈ A, ∀ e₂ ∈ A, Relation.ReflTransGen SymRel e₁.1 e₂.1 := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨t_a, hta, hea⟩ := List.mem_filterMap.mp he₁
    obtain ⟨t_b, htb, heb⟩ := List.mem_filterMap.mp he₂
    have hwa : w ∈ tetFinset t_a := by
      rw [(hStepProps t_a hta e₁ hea).2.2.2]; simp
    have hwb : w ∈ tetFinset t_b := by
      rw [(hStepProps t_b htb e₂ heb).2.2.2]; simp
    have hRT := hConnAt w hw_ne_v₀ ⟨t₀, ht₀_filt, hw_in_t₀⟩ t_a hta t_b htb hwa hwb
    have hInd : ∀ x : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        Relation.ReflTransGen
          (fun x y => x ∈ tets_filt ∧ y ∈ tets_filt ∧ w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
            3 ≤ (tetFinset x ∩ tetFinset y).card) x t_b →
        ∀ e_x : Fin K₀.n × Fin K₀.n, x ∈ tets_filt → idxStep x = some e_x →
          Relation.ReflTransGen SymRel e_x.1 e₂.1 := by
      intro x hxRT
      induction hxRT using Relation.ReflTransGen.head_induction_on with
      | refl =>
          intro e_x _ hex
          rw [hex] at heb
          injection heb with heq
          rw [heq]
      | @head a c hstep _ ih =>
          intro e_x hx_filt hex
          rcases hstep with ⟨_, hc_filt, _, hwc, hcard3⟩
          obtain ⟨e_c, hec⟩ := hStepTotal c hc_filt hwc
          have hex_A : e_x ∈ A := List.mem_filterMap.mpr ⟨a, hx_filt, hex⟩
          have hec_A : e_c ∈ A := List.mem_filterMap.mpr ⟨c, hc_filt, hec⟩
          have hSetX := (hStepProps a hx_filt e_x hex).2.2.2
          have hSetC := (hStepProps c hc_filt e_c hec).2.2.2
          have hExZ : ∃ z ∈ tetFinset a ∩ tetFinset c, z ≠ v₀ ∧ z ≠ w := by
            by_contra hNoZ
            have hSubVW : tetFinset a ∩ tetFinset c ⊆ ({v₀, w} : Finset (Fin K₀.n)) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hzv : z = v₀
              · exact Or.inl hzv
              · by_cases hzw : z = w
                · exact Or.inr hzw
                · exact False.elim (hNoZ ⟨z, hz, hzv, hzw⟩)
            have hCardLe2 : ({v₀, w} : Finset (Fin K₀.n)).card ≤ 2 := by
              calc ({v₀, w} : Finset (Fin K₀.n)).card
                  ≤ ({w} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le _ _
                _ = 2 := by rw [Finset.card_singleton]
            have hCardLe := Finset.card_le_card hSubVW
            omega
          obtain ⟨z, hz_inter, hz_v₀, hz_w⟩ := hExZ
          have hz_x : z = e_x.1 ∨ z = e_x.2 := by
            have hzx := (Finset.mem_inter.mp hz_inter).1
            rw [hSetX] at hzx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzx
            rcases hzx with rfl | rfl | h | h
            · exact False.elim (hz_v₀ rfl)
            · exact False.elim (hz_w rfl)
            · exact Or.inl h
            · exact Or.inr h
          have hz_c : z = e_c.1 ∨ z = e_c.2 := by
            have hzc := (Finset.mem_inter.mp hz_inter).2
            rw [hSetC] at hzc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzc
            rcases hzc with rfl | rfl | h | h
            · exact False.elim (hz_v₀ rfl)
            · exact False.elim (hz_w rfl)
            · exact Or.inl h
            · exact Or.inr h
          have hStepXZ : Relation.ReflTransGen SymRel e_x.1 z := by
            rcases hz_x with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single (Or.inl hex_A)
          have hStepZC : Relation.ReflTransGen SymRel z e_c.1 := by
            rcases hz_c with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single (Or.inr hec_A)
          exact hStepXZ.trans (hStepZC.trans (ih e_c hc_filt hec))
    exact hInd t_a hRT e₁ hta hea
  
  let nextOf : Fin K₀.n → Option (Fin K₀.n) :=
    fun u => (A.find? (fun e => decide (e.1 = u))).map Prod.snd
  let stepFn : Fin K₀.n → Fin K₀.n :=
    fun u => (nextOf u).getD u
  have hNextSome : ∀ u v : Fin K₀.n, (u, v) ∈ A ↔ nextOf u = some v := by
    intro u v
    constructor
    · intro huv
      dsimp only [nextOf]
      rcases hopt : A.find? (fun e => decide (e.1 = u)) with _ | e
      · exfalso
        have hfalse := List.find?_eq_none.mp hopt (u, v) huv
        exact hfalse (decide_eq_true rfl)
      · have he_mem : e ∈ A := List.mem_of_find?_eq_some hopt
        have hp_true := List.find?_some hopt
        have he_u : e.1 = u := of_decide_eq_true hp_true
        have huv' : (u, e.2) ∈ A := by
          rcases e with ⟨a, b⟩
          dsimp only at he_u ⊢
          subst he_u
          exact he_mem
        have hv_eq : v = e.2 := hOutUnique u v e.2 huv huv'
        rw [hopt, hv_eq]
        rfl
    · intro hsome
      dsimp only [nextOf] at hsome
      rw [Option.map_eq_some_iff] at hsome
      obtain ⟨e, he_find, rfl⟩ := hsome
      have he_mem : e ∈ A := List.mem_of_find?_eq_some he_find
      have hp_true := List.find?_some he_find
      have he_u : e.1 = u := of_decide_eq_true hp_true
      rcases e with ⟨a, b⟩
      dsimp only at he_u ⊢
      subst he_u
      exact he_mem
  have hNextNone : ∀ u : Fin K₀.n, nextOf u = none ↔ ∀ v : Fin K₀.n, (u, v) ∉ A := by
    intro u
    constructor
    · intro hnone v huv
      have hs := (hNextSome u v).mp huv
      rw [hnone] at hs
      cases hs
    · intro hall
      rcases h : nextOf u with _ | v
      · rfl
      · exact False.elim (hall v ((hNextSome u v).mpr h))
  
  by_cases hNoSrc : ∀ e ∈ A, e.1 ∈ A.map Prod.snd
  · 
    let S₁ : Finset (Fin K₀.n) := (A.map Prod.fst).toFinset
    let S₂ : Finset (Fin K₀.n) := (A.map Prod.snd).toFinset
    have hCardS₁ : S₁.card = A.length := by
      dsimp only [S₁]
      rw [List.toFinset_card_of_nodup hFstNodup, List.length_map]
    have hCardS₂ : S₂.card = A.length := by
      dsimp only [S₂]
      rw [List.toFinset_card_of_nodup hSndNodup, List.length_map]
    have hSubS : S₁ ⊆ S₂ := by
      intro x hx
      dsimp only [S₁, S₂] at hx ⊢
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact List.mem_toFinset.mpr (hNoSrc e he)
    have hEqS : S₁ = S₂ :=
      Finset.eq_of_subset_of_card_le hSubS (by rw [hCardS₁, hCardS₂])
    have hSndSubFst : ∀ x : Fin K₀.n, x ∈ A.map Prod.snd → x ∈ A.map Prod.fst := by
      intro x hx
      have hx2 : x ∈ S₂ := List.mem_toFinset.mpr hx
      rw [← hEqS] at hx2
      exact List.mem_toFinset.mp hx2
    obtain ⟨e₀, he₀⟩ := hANonempty
    let u₀ : Fin K₀.n := e₀.1
    let orb : ℕ → Fin K₀.n := fun k => (stepFn^[k]) u₀
    have hOrbStep : ∀ k : ℕ, orb (k + 1) = stepFn (orb k) :=
      fun k => Function.iterate_succ_apply' stepFn k u₀
    have hOrbMem : ∀ k : ℕ, orb k ∈ A.map Prod.fst ∧ (orb k, orb (k + 1)) ∈ A := by
      intro k
      induction k with
      | zero =>
          have hu₀_fst : orb 0 ∈ A.map Prod.fst := List.mem_map.mpr ⟨e₀, he₀, rfl⟩
          obtain ⟨e, he, he1⟩ := List.mem_map.mp hu₀_fst
          have hpair : (orb 0, e.2) ∈ A := by
            rcases e with ⟨a, b⟩; dsimp only at he1 ⊢; subst he1; exact he
          have hns := (hNextSome (orb 0) e.2).mp hpair
          have horb1 : orb 1 = e.2 := by
            rw [hOrbStep 0]; dsimp only [stepFn]; rw [hns]; rfl
          rw [horb1]
          exact ⟨hu₀_fst, hpair⟩
      | succ k ih =>
          have hk1_snd : orb (k + 1) ∈ A.map Prod.snd :=
            List.mem_map.mpr ⟨(orb k, orb (k + 1)), ih.2, rfl⟩
          have hk1_fst : orb (k + 1) ∈ A.map Prod.fst := hSndSubFst _ hk1_snd
          obtain ⟨e, he, he1⟩ := List.mem_map.mp hk1_fst
          have hpair : (orb (k + 1), e.2) ∈ A := by
            rcases e with ⟨a, b⟩; dsimp only at he1 ⊢; subst he1; exact he
          have hns := (hNextSome (orb (k + 1)) e.2).mp hpair
          have horb2 : orb (k + 1 + 1) = e.2 := by
            rw [hOrbStep (k + 1)]; dsimp only [stepFn]; rw [hns]; rfl
          rw [horb2]
          exact ⟨hk1_fst, hpair⟩
    have hBackCancel : ∀ (d i : ℕ), orb i = orb (i + d) → orb 0 = orb d := by
      intro d i
      induction i with
      | zero =>
          simp
      | succ i ih =>
          intro heq
          have h1 : (orb i, orb (i + 1)) ∈ A := (hOrbMem i).2
          have h2 : (orb (i + d), orb (i + d + 1)) ∈ A := (hOrbMem (i + d)).2
          have hidx : i + 1 + d = i + d + 1 := by omega
          rw [← hidx, ← heq] at h2
          exact ih (hInUnique (orb i) (orb (i + d)) (orb (i + 1)) h1 h2)
    have hExPer : ∃ m : ℕ, 0 < m ∧ orb m = u₀ := by
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite orb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨b - a, by omega, ?_⟩
        have hb : b = a + (b - a) := by omega
        rw [hb] at hab_eq
        exact (hBackCancel (b - a) a hab_eq).symm
      · exact False.elim (hab_ne rfl)
      · refine ⟨a - b, by omega, ?_⟩
        have ha : a = b + (a - b) := by omega
        rw [ha] at hab_eq
        exact (hBackCancel (a - b) b hab_eq.symm).symm
    let m : ℕ := Nat.find hExPer
    have hm_spec : 0 < m ∧ orb m = u₀ := Nat.find_spec hExPer
    have hm_pos : 0 < m := hm_spec.1
    have hm_eq : orb m = u₀ := hm_spec.2
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt3
      have hm_cases : m = 1 ∨ m = 2 := by omega
      rcases hm_cases with hm1 | hm2
      · have h01 : (orb 0, orb 1) ∈ A := (hOrbMem 0).2
        have heq1 : orb 1 = u₀ := by rw [← hm1]; exact hm_eq
        rw [heq1] at h01
        exact (hALoopW (u₀, u₀) h01).1 rfl
      · have h01 : (orb 0, orb 1) ∈ A := (hOrbMem 0).2
        have h12 : (orb 1, orb 2) ∈ A := (hOrbMem 1).2
        have heq2 : orb 2 = u₀ := by rw [← hm2]; exact hm_eq
        rw [heq2] at h12
        exact hNo2 u₀ (orb 1) h01 h12
    let us_idx : List (Fin K₀.n) := (List.range m).map orb
    have hus_len : us_idx.length = m := by simp [us_idx]
    have hus_nodup : us_idx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [us_idx, List.getElem_map, List.getElem_range] at hij
      rw [hus_len] at hi hj
      ext
      dsimp only
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hj_eq : j = i + (j - i) := by omega
        rw [hj_eq] at hij
        have hd_eq : orb (j - i) = u₀ := (hBackCancel (j - i) i hij).symm
        exact Nat.find_min hExPer (by omega : j - i < m) ⟨by omega, hd_eq⟩
      · rfl
      · exfalso
        have hi_eq : i = j + (i - j) := by omega
        rw [hi_eq] at hij
        have hd_eq : orb (i - j) = u₀ := (hBackCancel (i - j) j hij.symm).symm
        exact Nat.find_min hExPer (by omega : i - j < m) ⟨by omega, hd_eq⟩
    have hw_not_idx : w ∉ us_idx := by
      intro hmem
      simp only [us_idx, List.mem_map, List.mem_range] at hmem
      obtain ⟨r, _, hrw⟩ := hmem
      exact (hALoopW (orb r, orb (r + 1)) (hOrbMem r).2).2.1 hrw
    let C_idx : List (Fin K₀.n × Fin K₀.n) :=
      (List.finRange us_idx.length).map fun i =>
        (us_idx[i.val]'i.isLt,
         us_idx[(i.val + 1) % us_idx.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hCycInA : ∀ r : ℕ, (hr : r < us_idx.length) →
        (us_idx[r]'hr, us_idx[(r + 1) % us_idx.length]'(Nat.mod_lt _ (by omega))) ∈ A := by
      intro r hr
      have hrm : r < m := by omega
      by_cases hr1 : r + 1 < m
      · have hmod : (r + 1) % us_idx.length = r + 1 := by
          rw [hus_len]; exact Nat.mod_eq_of_lt hr1
        simp only [us_idx, List.getElem_map, List.getElem_range, hmod]
        exact (hOrbMem r).2
      · have hrm_eq : r + 1 = m := by omega
        have hmod : (r + 1) % us_idx.length = 0 := by
          rw [hus_len, hrm_eq]; exact Nat.mod_self m
        simp only [us_idx, List.getElem_map, List.getElem_range, hmod]
        have horb0 : orb 0 = orb (r + 1) := by
          change u₀ = orb (r + 1); rw [hrm_eq, hm_eq]
        rw [horb0]
        exact (hOrbMem r).2
    have hSymClosed : ∀ a b : Fin K₀.n, a ∈ us_idx → SymRel a b → b ∈ us_idx := by
      intro a b ha hsym
      have ha' := ha
      simp only [us_idx, List.mem_map, List.mem_range] at ha'
      obtain ⟨r, hr, rfl⟩ := ha'
      rcases hsym with hab | hba
      · have hcyc := hCycInA r (by omega)
        have hur : us_idx[r]'(by omega) = orb r := by simp [us_idx]
        rw [hur] at hcyc
        have hb_eq : b = us_idx[(r + 1) % us_idx.length]'(Nat.mod_lt _ (by omega)) :=
          hOutUnique (orb r) b _ hab hcyc
        rw [hb_eq]
        exact List.getElem_mem _
      · by_cases hr0 : r = 0
        · subst hr0
          have hm1_in : (orb (m - 1), u₀) ∈ A := by
            have hstep := (hOrbMem (m - 1)).2
            have hm1 : m - 1 + 1 = m := by omega
            rw [hm1, hm_eq] at hstep
            exact hstep
          have hb_eq : b = orb (m - 1) := hInUnique b (orb (m - 1)) u₀ hba hm1_in
          rw [hb_eq]
          simp only [us_idx, List.mem_map, List.mem_range]
          exact ⟨m - 1, by omega, rfl⟩
        · have hr1_in : (orb (r - 1), orb r) ∈ A := by
            have hstep := (hOrbMem (r - 1)).2
            have hr1 : r - 1 + 1 = r := by omega
            rw [hr1] at hstep
            exact hstep
          have hb_eq : b = orb (r - 1) := hInUnique b (orb (r - 1)) (orb r) hba hr1_in
          rw [hb_eq]
          simp only [us_idx, List.mem_map, List.mem_range]
          exact ⟨r - 1, by omega, rfl⟩
    have hExhaust : ∀ x y : Fin K₀.n, Relation.ReflTransGen SymRel x y →
        x ∈ us_idx → y ∈ us_idx := by
      intro x y hrt
      induction hrt using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hstep _ ih =>
          intro hx
          exact ih (hSymClosed _ _ hx hstep)
    have hCNodup : C_idx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [C_idx, List.length_map, List.length_finRange] at hi hj
      simp only [C_idx, List.getElem_map, List.getElem_finRange] at hij
      have h1 := (Prod.mk.inj hij).1
      have hinj := List.nodup_iff_injective_getElem.mp hus_nodup h1
      ext
      exact Fin.mk.inj hinj
    have hPermIdx : A.Perm C_idx := by
      rw [List.perm_ext_iff_of_nodup hANodup hCNodup]
      intro e
      constructor
      · intro he
        have he0_in : e₀.1 ∈ us_idx := by
          simp only [us_idx, List.mem_map, List.mem_range]
          exact ⟨0, hm_pos, rfl⟩
        have he1_in : e.1 ∈ us_idx := hExhaust e₀.1 e.1 (hWeak e₀ he₀ e he) he0_in
        obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp he1_in
        have hcyc := hCycInA r hr
        have he_pair : (us_idx[r]'hr, e.2) ∈ A := by
          rcases e with ⟨a, b⟩; dsimp only at hr_eq ⊢; rw [hr_eq]; exact he
        have he2_eq : e.2 = us_idx[(r + 1) % us_idx.length]'(Nat.mod_lt _ (by omega)) :=
          hOutUnique (us_idx[r]'hr) e.2 _ he_pair hcyc
        simp only [C_idx, List.mem_map]
        exact ⟨⟨r, hr⟩, List.mem_finRange _, Prod.ext hr_eq he2_eq.symm⟩
      · intro heC
        simp only [C_idx, List.mem_map] at heC
        obtain ⟨i, _, rfl⟩ := heC
        exact hCycInA i.val i.isLt
    
    let us : List R3 := us_idx.map K₀.pos
    refine ⟨us, hus_nodup.map hInjPos, ?_, Or.inl ⟨by simpa [us, hus_len] using hm_ge3, ?_⟩⟩
    · intro hmem
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
      exact hw_not_idx (hInjPos heq ▸ hu)
    · rw [hArrowsEq]
      have hMapEq : ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          C_idx.map (fun e => (K₀.pos e.1, K₀.pos e.2)) := by
        apply List.ext_getElem
        · simp [us, C_idx]
        · intro k hk1 hk2
          simp [us, C_idx, List.getElem_finRange]
      rw [hMapEq]
      exact hPermIdx.map (fun e => (K₀.pos e.1, K₀.pos e.2))
  · 
    obtain ⟨e₀, hne₀⟩ := Classical.not_forall.mp hNoSrc
    obtain ⟨he₀, hu₀_not_snd⟩ := Classical.not_imp.mp hne₀
    let u₀ : Fin K₀.n := e₀.1
    have hNoInU₀ : ∀ z : Fin K₀.n, (z, u₀) ∉ A := by
      intro z hz
      exact hu₀_not_snd (List.mem_map.mpr ⟨(z, u₀), hz, rfl⟩)
    let orb : ℕ → Fin K₀.n := fun k => (stepFn^[k]) u₀
    have hOrbStep : ∀ k : ℕ, orb (k + 1) = stepFn (orb k) :=
      fun k => Function.iterate_succ_apply' stepFn k u₀
    have hStepFromNotNone : ∀ k : ℕ, nextOf (orb k) ≠ none → (orb k, orb (k + 1)) ∈ A := by
      intro k hne
      rcases hopt : nextOf (orb k) with _ | v
      · exact False.elim (hne hopt)
      · have horb1 : orb (k + 1) = v := by
          rw [hOrbStep k]; dsimp only [stepFn]; rw [hopt]; rfl
        rw [horb1]
        exact (hNextSome (orb k) v).mpr hopt
    have hExSink : ∃ s : ℕ, nextOf (orb s) = none := by
      by_contra hAllSome
      have hAllStep : ∀ k : ℕ, (orb k, orb (k + 1)) ∈ A :=
        fun k => hStepFromNotNone k (fun hk => hAllSome ⟨k, hk⟩)
      have hInjLt : ∀ i j : ℕ, i < j → orb i ≠ orb j := by
        intro i
        induction i with
        | zero =>
            intro j hj heq
            have hj1 : j - 1 + 1 = j := by omega
            have hstep := hAllStep (j - 1)
            rw [hj1, ← heq] at hstep
            exact hNoInU₀ (orb (j - 1)) hstep
        | succ i ih =>
            intro j hj heq
            have hj1 : j - 1 + 1 = j := by omega
            have h1 := hAllStep i
            have h2 := hAllStep (j - 1)
            rw [hj1, ← heq] at h2
            exact ih (j - 1) (by omega) (hInUnique (orb i) (orb (j - 1)) (orb (i + 1)) h1 h2)
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite orb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hInjLt a b hlt hab_eq
      · exact hab_ne rfl
      · exact hInjLt b a hgt hab_eq.symm
    let s : ℕ := Nat.find hExSink
    have hs_none : nextOf (orb s) = none := Nat.find_spec hExSink
    have hs_sink : ∀ z : Fin K₀.n, (orb s, z) ∉ A := (hNextNone (orb s)).mp hs_none
    have hs_step : ∀ k < s, (orb k, orb (k + 1)) ∈ A :=
      fun k hk => hStepFromNotNone k (Nat.find_min hExSink hk)
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_eq0 : s = 0 := by omega
      have he₀_pair : (u₀, e₀.2) ∈ A := by
        rcases e₀ with ⟨a, b⟩; exact he₀
      have hns := (hNextSome u₀ e₀.2).mp he₀_pair
      have h0 : nextOf u₀ = none := by rw [hs_eq0] at hs_none; exact hs_none
      rw [h0] at hns
      cases hns
    have hInjBound : ∀ i j : ℕ, i < j → j ≤ s → orb i ≠ orb j := by
      intro i
      induction i with
      | zero =>
          intro j hj hjs heq
          have hstep := hs_step (j - 1) (by omega)
          have hj1 : j - 1 + 1 = j := by omega
          rw [hj1, ← heq] at hstep
          exact hNoInU₀ (orb (j - 1)) hstep
      | succ i ih =>
          intro j hj hjs heq
          have h1 := hs_step i (by omega)
          have h2 := hs_step (j - 1) (by omega)
          have hj1 : j - 1 + 1 = j := by omega
          rw [hj1, ← heq] at h2
          exact ih (j - 1) (by omega) (by omega)
            (hInUnique (orb i) (orb (j - 1)) (orb (i + 1)) h1 h2)
    let us_idx : List (Fin K₀.n) := (List.range (s + 1)).map orb
    have hus_len : us_idx.length = s + 1 := by simp [us_idx]
    have hus_nodup : us_idx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [us_idx, List.getElem_map, List.getElem_range] at hij
      rw [hus_len] at hi hj
      ext
      dsimp only
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hInjBound i j hlt (by omega) hij)
      · rfl
      · exact False.elim (hInjBound j i hgt (by omega) hij.symm)
    have hw_not_idx : w ∉ us_idx := by
      intro hmem
      simp only [us_idx, List.mem_map, List.mem_range] at hmem
      obtain ⟨r, hr, hrw⟩ := hmem
      by_cases hr0 : r = 0
      · subst hr0
        exact (hALoopW (orb 0, orb 1) (hs_step 0 hs_pos)).2.1 hrw
      · have hstep := hs_step (r - 1) (by omega)
        have hr1 : r - 1 + 1 = r := by omega
        rw [hr1] at hstep
        exact (hALoopW (orb (r - 1), orb r) hstep).2.2 hrw
    let E_idx : List (Fin K₀.n × Fin K₀.n) :=
      (List.finRange (us_idx.length - 1)).map fun i =>
        (us_idx[i.val]'(by omega), us_idx[i.val + 1]'(by omega))
    have hChnInA : ∀ r : ℕ, (hr : r < us_idx.length - 1) →
        (us_idx[r]'(by omega), us_idx[r + 1]'(by omega)) ∈ A := by
      intro r hr
      simp only [us_idx, List.getElem_map, List.getElem_range]
      exact hs_step r (by omega)
    have hSymClosed : ∀ a b : Fin K₀.n, a ∈ us_idx → SymRel a b → b ∈ us_idx := by
      intro a b ha hsym
      simp only [us_idx, List.mem_map, List.mem_range] at ha ⊢
      obtain ⟨r, hr, rfl⟩ := ha
      rcases hsym with hab | hba
      · have hrs : r ≠ s := by
          intro hrs
          rw [hrs] at hab
          exact hs_sink b hab
        have hstep := hs_step r (by omega)
        have hb_eq : b = orb (r + 1) := hOutUnique (orb r) b (orb (r + 1)) hab hstep
        exact ⟨r + 1, by omega, hb_eq.symm⟩
      · have hr0 : r ≠ 0 := by
          intro hr0
          rw [hr0] at hba
          exact hNoInU₀ b hba
        have hstep := hs_step (r - 1) (by omega)
        have hr1 : r - 1 + 1 = r := by omega
        rw [hr1] at hstep
        have hb_eq : b = orb (r - 1) := hInUnique b (orb (r - 1)) (orb r) hba hstep
        exact ⟨r - 1, by omega, hb_eq.symm⟩
    have hExhaust : ∀ x y : Fin K₀.n, Relation.ReflTransGen SymRel x y →
        x ∈ us_idx → y ∈ us_idx := by
      intro x y hrt
      induction hrt using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hstep _ ih =>
          intro hx
          exact ih (hSymClosed _ _ hx hstep)
    have hENodup : E_idx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [E_idx, List.length_map, List.length_finRange] at hi hj
      simp only [E_idx, us_idx, List.getElem_map, List.getElem_finRange, List.getElem_range] at hij
      have h1 : orb i = orb j := (Prod.mk.inj hij).1
      ext
      dsimp only
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hInjBound i j hlt (by omega) h1)
      · rfl
      · exact False.elim (hInjBound j i hgt (by omega) h1.symm)
    have hPermIdx : A.Perm E_idx := by
      rw [List.perm_ext_iff_of_nodup hANodup hENodup]
      intro e
      constructor
      · intro he
        have he0_in : e₀.1 ∈ us_idx := by
          simp only [us_idx, List.mem_map, List.mem_range]
          exact ⟨0, by omega, rfl⟩
        have he1_in : e.1 ∈ us_idx := hExhaust e₀.1 e.1 (hWeak e₀ he₀ e he) he0_in
        obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp he1_in
        have he_pair : (us_idx[r]'hr, e.2) ∈ A := by
          rcases e with ⟨a, b⟩; dsimp only at hr_eq ⊢; rw [hr_eq]; exact he
        have hur_orb : us_idx[r]'hr = orb r := by simp [us_idx]
        have hrs : r ≠ s := by
          intro hrs
          rw [hur_orb, hrs] at he_pair
          exact hs_sink e.2 he_pair
        have hr_lt : r < us_idx.length - 1 := by omega
        have hchn := hChnInA r hr_lt
        have he2_eq : e.2 = us_idx[r + 1]'(by omega) :=
          hOutUnique (us_idx[r]'hr) e.2 _ he_pair hchn
        simp only [E_idx, List.mem_map]
        exact ⟨⟨r, hr_lt⟩, List.mem_finRange _, Prod.ext hr_eq he2_eq.symm⟩
      · intro heE
        simp only [E_idx, List.mem_map] at heE
        obtain ⟨i, _, rfl⟩ := heE
        exact hChnInA i.val i.isLt
    
    let us : List R3 := us_idx.map K₀.pos
    refine ⟨us, hus_nodup.map hInjPos, ?_, Or.inr ⟨by simp [us, hus_len]; omega, ?_⟩⟩
    · intro hmem
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
      exact hw_not_idx (hInjPos heq ▸ hu)
    · rw [hArrowsEq]
      have hMapEq : ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) =
          E_idx.map (fun e => (K₀.pos e.1, K₀.pos e.2)) := by
        apply List.ext_getElem
        · simp [us, E_idx]
        · intro k hk1 hk2
          simp [us, E_idx, List.getElem_finRange]
      rw [hMapEq]
      exact hPermIdx.map (fun e => (K₀.pos e.1, K₀.pos e.2))


theorem csus_r0l_hlk_arr_flags_bdry_and_rk23_conn : ∀ (V_out O_sub : Set R3) (Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ),
      ArrPosetDiamondAndCarrierSpec planes R_box 1 →
      0 < R_box →
      compCoreShell V_out O_sub Φ_col r₁ r₂ ⊆ openCube3 R_box →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      v₀ ∈ V_S₀ →
      arrRank planes (arrVertOf planes R_box chambers v₀) = 0 →
      (sgn = 1 ∨ sgn = -1) →
      (letI := Classical.propDecidable
       let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
       let K₀ := arrBuildCombMan3 planes R_box chambers
       let p₀ := K₀.pos v₀
       let P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool :=
         fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
       let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
       let D_tets := (K₀.tets.filter P_tet).toFinset
       let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
         (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
       (∀ t ∈ K₀.tets, v₀ ∈ tetFinset t ↔ t.1 = v₀) ∧
       (∀ w ∈ D_verts,
         arrRank planes (arrVertOf planes R_box chambers w) = 1 ∨
         arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
         arrRank planes (arrVertOf planes R_box chambers w) = 3) ∧
       L_raw ≠ [] ∧
       (∀ τ ∈ L_raw, ∃ σ₃ ∈ chambers, ∃ t₀ ∈ D_tets,
         p₀ ∈ arrClosedFace planes R_box σ₃ ∧
         annTriSet τ ⊆ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ∧
         K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃) ∧
       ((annDirEdges L_raw).Nodup →
         ∀ y ∈ annBdryCarrier L_raw,
           (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∨
           (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ W_core \ interior W_core)) ∧
       (∀ w ∈ D_verts,
         (arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
          arrRank planes (arrVertOf planes R_box chambers w) = 3) →
         csus_r0l_hlk_TetConnAt K₀ D_tets w)) :=
by
  have hOpenConvexLinePreconn : ∀ (B : Set R3) (q₀ d : R3),
      IsOpen B → Convex ℝ B → d ≠ 0 →
      IsPreconnected (B \ {x : R3 | ∃ s : ℝ, x = q₀ + s • d}) := by
    intro B q₀ d hOpenB hConvB hd_ne
    let L : Set R3 := {x : R3 | ∃ s : ℝ, x = q₀ + s • d}
    let S : Set R3 := B \ L
    change IsPreconnected S
    intro U V hOpenU hOpenV hSUV ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
    suffices hConnXY : ∃ C : Set R3, IsPreconnected C ∧ C ⊆ S ∧ x ∈ C ∧ y ∈ C by
      rcases hConnXY with ⟨C, hPreC, hC_sub, hxC, hyC⟩
      obtain ⟨z, hzC, hzUV⟩ :=
        hPreC U V hOpenU hOpenV (Set.Subset.trans hC_sub hSUV) ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
      exact ⟨z, hC_sub hzC, hzUV⟩
    by_cases hHit : ∃ m ∈ segment ℝ x y, m ∈ L
    · rcases hHit with ⟨m, hm_seg, s₀, hm_eq⟩
      have hm_B : m ∈ B := hConvB.segment_subset hxS.1 hyS.1 hm_seg
      rcases hm_seg with ⟨a, b, ha, hb, hab, hm_comb⟩
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb with rfl | hpos
        · exfalso
          have ha1 : a = 1 := by linarith
          have hmx : x = m := by rw [← hm_comb, ha1, one_smul, zero_smul, add_zero]
          exact hxS.2 ⟨s₀, hmx.trans hm_eq⟩
        · exact hpos
      let u : R3 := x - m
      let vp : R3 := crossR3 u d
      have hSd_pos : 0 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
        by_contra hle
        have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        have hd1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        have hd2 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        apply hd_ne
        ext i
        fin_cases i
        · change d 0 = 0; exact hd0
        · change d 1 = 0; exact hd1
        · change d 2 = 0; exact hd2
      have hvp_ne : vp ≠ 0 := by
        intro hvp0
        have hc0 : u 1 * d 2 - u 2 * d 1 = 0 := by
          simpa [vp, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 0) hvp0
        have hc1 : u 2 * d 0 - u 0 * d 2 = 0 := by
          simpa [vp, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 1) hvp0
        have hc2 : u 0 * d 1 - u 1 * d 0 = 0 := by
          simpa [vp, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 2) hvp0
        let S_d : ℝ := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2
        have hSd_ne : S_d ≠ 0 := ne_of_gt hSd_pos
        let t₀ : ℝ := (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) / S_d
        have hb0 : S_d * u 0 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 0 = 0 := by
          calc S_d * u 0 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 0
              = d 1 * (u 0 * d 1 - u 1 * d 0) - d 2 * (u 2 * d 0 - u 0 * d 2) := by
                dsimp [S_d]; ring
            _ = 0 := by rw [hc2, hc1]; ring
        have hb1 : S_d * u 1 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 1 = 0 := by
          calc S_d * u 1 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 1
              = d 2 * (u 1 * d 2 - u 2 * d 1) - d 0 * (u 0 * d 1 - u 1 * d 0) := by
                dsimp [S_d]; ring
            _ = 0 := by rw [hc0, hc2]; ring
        have hb2 : S_d * u 2 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 2 = 0 := by
          calc S_d * u 2 - (u 0 * d 0 + u 1 * d 1 + u 2 * d 2) * d 2
              = d 0 * (u 2 * d 0 - u 0 * d 2) - d 1 * (u 1 * d 2 - u 2 * d 1) := by
                dsimp [S_d]; ring
            _ = 0 := by rw [hc1, hc0]; ring
        have hu_eq : u = t₀ • d := by
          ext i
          fin_cases i
          · change u 0 = t₀ * d 0
            dsimp [t₀]
            rw [div_mul_eq_mul_div, eq_div_iff hSd_ne]
            linarith
          · change u 1 = t₀ * d 1
            dsimp [t₀]
            rw [div_mul_eq_mul_div, eq_div_iff hSd_ne]
            linarith
          · change u 2 = t₀ * d 2
            dsimp [t₀]
            rw [div_mul_eq_mul_div, eq_div_iff hSd_ne]
            linarith
        have hx_eq : x = q₀ + (s₀ + t₀) • d := by
          calc x = m + u := (add_sub_cancel m x).symm
            _ = (q₀ + s₀ • d) + t₀ • d := by rw [hm_eq, hu_eq]
            _ = q₀ + (s₀ + t₀) • d := by rw [add_smul, add_assoc]
        exact hxS.2 ⟨s₀ + t₀, hx_eq⟩
      have hvp_u : inner ℝ vp u = 0 := by
        simp [vp, PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3]
        ring
      have hvp_d : inner ℝ vp d = 0 := by
        simp [vp, PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3]
        ring
      have hvp_ym : inner ℝ vp (y - m) = 0 := by
        have hlin : a • u + b • (y - m) = 0 := by
          dsimp [u]
          calc a • (x - m) + b • (y - m)
              = (a • x + b • y) - (a + b) • m := by
                rw [smul_sub, smul_sub, add_smul]
                abel
            _ = m - (1 : ℝ) • m := by rw [hm_comb, hab]
            _ = 0 := by rw [one_smul, sub_self]
        have h0 : inner ℝ vp (a • u + b • (y - m)) = 0 := by
          rw [hlin, inner_zero_right]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hvp_u, mul_zero, zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hb_pos)
      have hvp_norm_pos : 0 < ‖vp‖ := norm_pos_iff.mpr hvp_ne
      have hvp_self_pos : 0 < inner ℝ vp vp := by
        rw [real_inner_self_eq_norm_sq]
        positivity
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpenB m hm_B
      let η : ℝ := r / (2 * ‖vp‖)
      have hη_pos : 0 < η := div_pos hr_pos (by positivity)
      let z_star : R3 := m + η • vp
      have hz_B : z_star ∈ B := by
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : z_star - m = η • vp := add_sub_cancel_left m (η • vp)
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
        have hhalf : η * ‖vp‖ = r / 2 := by
          dsimp [η]
          field_simp [ne_of_gt hvp_norm_pos]
        linarith
      have hLineOrth : ∀ q ∈ L, inner ℝ vp (q - m) = 0 := by
        rintro q ⟨s, rfl⟩
        have hqm : (q₀ + s • d) - m = (s - s₀) • d := by
          rw [hm_eq, sub_smul]
          abel
        rw [hqm, inner_smul_right, hvp_d, mul_zero]
      let C : Set R3 := segment ℝ x z_star ∪ segment ℝ z_star y
      have hPreC : IsPreconnected C :=
        (convex_segment x z_star).isPreconnected.union z_star
          (right_mem_segment ℝ x z_star) (left_mem_segment ℝ z_star y)
          (convex_segment z_star y).isPreconnected
      refine ⟨C, hPreC, ?_, Or.inl (left_mem_segment ℝ x z_star),
        Or.inr (right_mem_segment ℝ z_star y)⟩
      intro p hpC
      rcases hpC with hp1 | hp2
      · refine ⟨hConvB.segment_subset hxS.1 hz_B hp1, ?_⟩
        rcases hp1 with ⟨α, β, hα, hβ, hαβ, rfl⟩
        rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          rw [hα1, one_smul, zero_smul, add_zero]
          exact hxS.2
        · intro hpL
          have h0 := hLineOrth _ hpL
          have hpm : (α • x + β • z_star) - m = α • u + (β * η) • vp := by
            dsimp [z_star, u]
            calc (α • x + β • (m + η • vp)) - m
                = (α • x + β • (m + η • vp)) - (α + β) • m := by rw [hαβ, one_smul]
              _ = α • (x - m) + (β * η) • vp := by
                  rw [smul_add, add_smul, smul_sub, mul_smul]
                  abel
          rw [hpm, inner_add_right, inner_smul_right, inner_smul_right,
              hvp_u, mul_zero, zero_add] at h0
          have hpos : 0 < (β * η) * inner ℝ vp vp := by positivity
          linarith
      · refine ⟨hConvB.segment_subset hz_B hyS.1 hp2, ?_⟩
        rcases hp2 with ⟨α, β, hα, hβ, hαβ, rfl⟩
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [zero_smul, zero_add, hβ1, one_smul]
          exact hyS.2
        · intro hpL
          have h0 := hLineOrth _ hpL
          have hpm : (α • z_star + β • y) - m = (α * η) • vp + β • (y - m) := by
            dsimp [z_star]
            calc (α • (m + η • vp) + β • y) - m
                = (α • (m + η • vp) + β • y) - (α + β) • m := by rw [hαβ, one_smul]
              _ = (α * η) • vp + β • (y - m) := by
                  rw [smul_add, add_smul, smul_sub, mul_smul]
                  abel
          rw [hpm, inner_add_right, inner_smul_right, inner_smul_right,
              hvp_ym, mul_zero, add_zero] at h0
          have hpos : 0 < (α * η) * inner ℝ vp vp := by positivity
          linarith
    · refine ⟨segment ℝ x y, (convex_segment x y).isPreconnected, ?_,
        left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
      intro p hp
      exact ⟨hConvB.segment_subset hxS.1 hyS.1 hp, fun hpL => hHit ⟨p, hp, hpL⟩⟩

  have hDisjFlat : ∀ {α β : Type} {xs : List α} {g : α → List β},
      xs.Nodup → (xs.flatMap g).Nodup →
      ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ e ∈ g x, e ∉ g y := by
    intro α β xs g hnd hnd_fm
    induction xs with
    | nil =>
      intro x hx
      cases hx
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.Nodup, List.pairwise_append] at hnd_fm
      intro x hx y hy hxy e he hy_e
      rcases List.mem_cons.mp hx with rfl | hx_tl <;>
        rcases List.mem_cons.mp hy with rfl | hy_tl
      · exact hxy rfl
      · exact hnd_fm.2.2 e he e (List.mem_flatMap.mpr ⟨y, hy_tl, hy_e⟩) rfl
      · exact hnd_fm.2.2 e hy_e e (List.mem_flatMap.mpr ⟨x, hx_tl, he⟩) rfl
      · exact ih hnd.2 hnd_fm.2.1 x hx_tl y hy_tl hxy e he hy_e

  have hOtherOfCardTwo : ∀ {α : Type} [DecidableEq α] {s : Finset α} {x : α},
      s.card = 2 → x ∈ s → ∃ y ∈ s, y ≠ x := by
    intro α _ s x hcard hx
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases Finset.mem_insert.mp hx with rfl | hx_b
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab.symm⟩
    · rw [Finset.mem_singleton.mp hx_b]
      exact ⟨a, Finset.mem_insert_self a {b}, hab⟩

  have hCard3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset α).card = 3 := by
    intro α _ a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]),
        Finset.card_singleton]

  have hCard4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset α).card = 4 := by
    intro α _ a b c d hab hac had hbc hbd hcd
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]

  have hTetSwap : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, c, b, d} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hMem2_1 : ∀ {α : Type} [DecidableEq α] (a b : α), a ∈ ({a, b} : Finset α) := by
    intro α _ a b; simp
  have hMem2_2 : ∀ {α : Type} [DecidableEq α] (a b : α), b ∈ ({a, b} : Finset α) := by
    intro α _ a b; simp
  have hMem3_1 : ∀ {α : Type} [DecidableEq α] (a b c : α), a ∈ ({a, b, c} : Finset α) := by
    intro α _ a b c; simp
  have hMem3_2 : ∀ {α : Type} [DecidableEq α] (a b c : α), b ∈ ({a, b, c} : Finset α) := by
    intro α _ a b c; simp
  have hMem3_3 : ∀ {α : Type} [DecidableEq α] (a b c : α), c ∈ ({a, b, c} : Finset α) := by
    intro α _ a b c; simp
  have hMem4_1 : ∀ {α : Type} [DecidableEq α] (a b c d : α), a ∈ ({a, b, c, d} : Finset α) := by
    intro α _ a b c d; simp
  have hMem4_2 : ∀ {α : Type} [DecidableEq α] (a b c d : α), b ∈ ({a, b, c, d} : Finset α) := by
    intro α _ a b c d; simp
  have hMem4_3 : ∀ {α : Type} [DecidableEq α] (a b c d : α), c ∈ ({a, b, c, d} : Finset α) := by
    intro α _ a b c d; simp
  have hMem4_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α), d ∈ ({a, b, c, d} : Finset α) := by
    intro α _ a b c d; simp

  intro V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
    hPoset _hR_pos hW_box hF_sub_W hFlag hSideSpec hv₀_mem hv₀_rk0 hsgn

  have hMemFilter : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
      {s : Finset α} {a : α},
      a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
    fun {_} {_} {inst} {_} {_} => @Finset.mem_filter _ _ inst _ _

  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let p₀ := K₀.pos v₀
  let P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool :=
    letI := Classical.propDecidable
    fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
  let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
  let D_tets :=
    letI := Classical.propDecidable
    (K₀.tets.filter P_tet).toFinset
  let D_verts :=
    letI := Classical.propDecidable
    (Finset.univ : Finset (Fin K₀.n)).filter
      (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)

  change
    (∀ t ∈ K₀.tets, v₀ ∈ tetFinset t ↔ t.1 = v₀) ∧
    (∀ w ∈ D_verts,
      arrRank planes (arrVertOf planes R_box chambers w) = 1 ∨
      arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
      arrRank planes (arrVertOf planes R_box chambers w) = 3) ∧
    L_raw ≠ [] ∧
    (∀ τ ∈ L_raw, ∃ σ₃ ∈ chambers, ∃ t₀ ∈ D_tets,
      p₀ ∈ arrClosedFace planes R_box σ₃ ∧
      annTriSet τ ⊆ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ∧
      K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃) ∧
    ((annDirEdges L_raw).Nodup →
      ∀ y ∈ annBdryCarrier L_raw,
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∨
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ W_core \ interior W_core)) ∧
    (∀ w ∈ D_verts,
      (arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
       arrRank planes (arrVertOf planes R_box chambers w) = 3) →
      csus_r0l_hlk_TetConnAt K₀ D_tets w)

  obtain ⟨hLeRefl, hLeTrans, hu_p1, hu_p2, hClosedIff, hFaceSubIff,
      hFaceProps, hLtRank, hu_p3, hBaryProps, hu_p4, hRk3Props,
      hOpenCubeUp, hu_p5, hu_p6, hu_p7, hu_p8, hD02, hD13, hD23,
      hCombSpec⟩ := id hPoset

  obtain ⟨hu_f1, hu_f2, hCh_ne, hCh_props, hCh_iff, hu_f3,
      hu_f4, hu_f5, hu_f6, hu_f7, hK0_carr,
      hu_f8, hu_f9, hu_f10, hu_f11, hu_f12, hu_f13,
      hVS0_mem, hVS0_rk2, hu_f14, hVS0_pure2, hu_f15⟩ := id hFlag

  obtain ⟨hu_s1, hu_s2, hu_s3, hu_s4, hC5, hC6, hu_s5⟩ := id hSideSpec

  obtain ⟨hActIff, hInjVert, hImgVert, hPosVert, hu_c1, hMapNodup,
      hEveryVert, hDetPos, hInjGeom, hu_c2, hu_c3, hu_c4,
      hTetChar, hu_c5⟩ :=
    hCombSpec chambers hCh_ne (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)

  clear hPoset hFlag hSideSpec hCombSpec
    hu_p1 hu_p2 hu_p3 hu_p4 hu_p5 hu_p6 hu_p7 hu_p8
    hu_f1 hu_f2 hu_f3 hu_f4 hu_f5 hu_f6 hu_f7 hu_f8 hu_f9 hu_f10 hu_f11 hu_f12 hu_f13 hu_f14 hu_f15
    hu_s1 hu_s2 hu_s3 hu_s4 hu_s5
    hu_c1 hu_c2 hu_c3 hu_c4 hu_c5

  have hv₀_real : arrVertOf planes R_box chambers v₀ ∈ arrRealizable planes R_box :=
    ((hActIff (arrVertOf planes R_box chambers v₀)).mp (hPosVert v₀).1).1

  have hMemDtets : ∀ t, t ∈ D_tets ↔
      t ∈ K₀.tets ∧ v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn := by
    intro t
    simp only [D_tets, P_tet, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have hMemFiltTets : ∀ t, t ∈ D_tets ↔ t ∈ K₀.tets.filter P_tet := by
    intro t
    simp only [D_tets, List.mem_toFinset]
  have hMemDverts : ∀ w, w ∈ D_verts ↔ w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t := by
    intro w
    simp only [D_verts, Finset.mem_filter, Finset.mem_univ, true_and]

  have hTetFlag : ∀ t ∈ K₀.tets,
      ∃ (u₀ u₁ u₂ u₃ : Fin K₀.n),
        IsArrFlag4 planes R_box chambers
          (arrVertOf planes R_box chambers u₀,
           arrVertOf planes R_box chambers u₁,
           arrVertOf planes R_box chambers u₂,
           arrVertOf planes R_box chambers u₃) ∧
        (t = (u₀, u₁, u₂, u₃) ∨ t = (u₀, u₂, u₁, u₃)) := by
    intro t ht
    let V_act := arrActiveVerts planes R_box chambers
    let eV : ↥V_act ≃ Fin K₀.n := V_act.equivFin
    change t ∈ (arrBuildCombMan3 planes R_box chambers).tets at ht
    dsimp only [arrBuildCombMan3] at ht
    rcases List.mem_map.mp ht with ⟨⟨F, hF⟩, _, hmk⟩
    have hFlagF : IsArrFlag4 planes R_box chambers F := by
      simpa [arrFlags] using hF
    have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    let u₀ : Fin K₀.n := eV ⟨F.1, h0⟩
    let u₁ : Fin K₀.n := eV ⟨F.2.1, h1⟩
    let u₂ : Fin K₀.n := eV ⟨F.2.2.1, h2⟩
    let u₃ : Fin K₀.n := eV ⟨F.2.2.2, h3⟩
    have hv0 : arrVertOf planes R_box chambers u₀ = F.1 :=
      congrArg Subtype.val (eV.symm_apply_apply ⟨F.1, h0⟩)
    have hv1 : arrVertOf planes R_box chambers u₁ = F.2.1 :=
      congrArg Subtype.val (eV.symm_apply_apply ⟨F.2.1, h1⟩)
    have hv2 : arrVertOf planes R_box chambers u₂ = F.2.2.1 :=
      congrArg Subtype.val (eV.symm_apply_apply ⟨F.2.2.1, h2⟩)
    have hv3 : arrVertOf planes R_box chambers u₃ = F.2.2.2 :=
      congrArg Subtype.val (eV.symm_apply_apply ⟨F.2.2.2, h3⟩)
    refine ⟨u₀, u₁, u₂, u₃, ?_, ?_⟩
    · rw [hv0, hv1, hv2, hv3]
      exact hFlagF
    · split_ifs at hmk
      · exact Or.inl hmk.symm
      · exact Or.inr hmk.symm

  have hNeByRank : ∀ {u v : Fin K₀.n},
      arrRank planes (arrVertOf planes R_box chambers u) ≠
        arrRank planes (arrVertOf planes R_box chambers v) → u ≠ v := by
    intro u v hne hEq
    exact hne (by rw [hEq])

  have hRk3NotVS0 : ∀ u : Fin K₀.n,
      arrRank planes (arrVertOf planes R_box chambers u) = 3 → u ∉ V_S₀ := by
    intro u hrk3 hu_in
    have hle2 := (hVS0_rk2 u hu_in).1
    omega

  have hMkTetFromFlag : ∀ (τ₁ τ₂ τ₃ : ArrSign planes.length),
      IsArrFlag4 planes R_box chambers (arrVertOf planes R_box chambers v₀, τ₁, τ₂, τ₃) →
      ∃ (w₁ w₂ w₃ : Fin K₀.n) (t' : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
        arrVertOf planes R_box chambers w₁ = τ₁ ∧
        arrVertOf planes R_box chambers w₂ = τ₂ ∧
        arrVertOf planes R_box chambers w₃ = τ₃ ∧
        t' ∈ K₀.tets ∧ tetFinset t' = {v₀, w₁, w₂, w₃} := by
    intro τ₁ τ₂ τ₃ hFl
    let F' := (arrVertOf planes R_box chambers v₀, τ₁, τ₂, τ₃)
    have hF'_mem : F' ∈ arrFlags planes R_box chambers := by
      dsimp only [arrFlags]
      exact hMemFilter.mpr ⟨Finset.mem_univ _, hFl⟩
    have hτ₁_act : τ₁ ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F', hF'_mem, by simp [F']⟩
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F', hF'_mem, by simp [F']⟩
    have hτ₃_act : τ₃ ∈ arrActiveVerts planes R_box chambers :=
      Finset.mem_biUnion.mpr ⟨F', hF'_mem, by simp [F']⟩
    rw [← hImgVert] at hτ₁_act hτ₂_act hτ₃_act
    obtain ⟨w₁, _, hw₁⟩ := Finset.mem_image.mp hτ₁_act
    obtain ⟨w₂, _, hw₂⟩ := Finset.mem_image.mp hτ₂_act
    obtain ⟨w₃, _, hw₃⟩ := Finset.mem_image.mp hτ₃_act
    have hrk_w1 : arrRank planes (arrVertOf planes R_box chambers w₁) = 1 := by
      rw [hw₁]; exact hFl.2.2.2.2.2.1
    have hrk_w2 : arrRank planes (arrVertOf planes R_box chambers w₂) = 2 := by
      rw [hw₂]; exact hFl.2.2.2.2.2.2.1
    have hrk_w3 : arrRank planes (arrVertOf planes R_box chambers w₃) = 3 := by
      rw [hw₃]; exact hFl.2.2.2.2.2.2.2.1
    let s' : Finset (Fin K₀.n) := {v₀, w₁, w₂, w₃}
    have hs'_card : s'.card = 4 :=
      hCard4 v₀ w₁ w₂ w₃
        (hNeByRank (by omega)) (hNeByRank (by omega)) (hNeByRank (by omega))
        (hNeByRank (by omega)) (hNeByRank (by omega)) (hNeByRank (by omega))
    have hs'_img : s'.image (arrVertOf planes R_box chambers) = {F'.1, F'.2.1, F'.2.2.1, F'.2.2.2} := by
      dsimp only [s', F']
      rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          hw₁, hw₂, hw₃]
    have hs'_mem : s' ∈ K₀.tets.map tetFinset :=
      (hTetChar s').mpr ⟨hs'_card, F', hF'_mem, hs'_img⟩
    obtain ⟨t', ht'_mem, ht'_eq⟩ := List.mem_map.mp hs'_mem
    exact ⟨w₁, w₂, w₃, t', hw₁, hw₂, hw₃, ht'_mem, ht'_eq⟩

  have hSideBridge : ∀ {t₁ t₂ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n} {u_out : Fin K₀.n},
      t₁ ∈ K₀.tets → t₂ ∈ K₀.tets →
      v₀ ∈ tetFinset t₁ → v₀ ∈ tetFinset t₂ →
      u_out ∉ V_S₀ → u_out ∈ tetFinset t₁ → u_out ∈ tetFinset t₂ →
      sideOfSimp (tetFinset t₁) = sideOfSimp (tetFinset t₂) := by
    intro t₁ t₂ u_out ht₁ ht₂ hv₁ hv₂ hu_out hu₁ hu₂
    let e : Finset (Fin K₀.n) := {v₀, u_out}
    have he_sub1 : e ⊆ tetFinset t₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₁
      · rw [Finset.mem_singleton.mp hx']; exact hu₁
    have he_sub2 : e ⊆ tetFinset t₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv₂
      · rw [Finset.mem_singleton.mp hx']; exact hu₂
    have he_sd : e ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hMem2_1 v₀ u_out⟩, t₁, ht₁, he_sub1⟩
    have ht₁_sd : tetFinset t₁ ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hv₁⟩, t₁, ht₁, Finset.Subset.refl _⟩
    have ht₂_sd : tetFinset t₂ ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hv₂⟩, t₂, ht₂, Finset.Subset.refl _⟩
    have he_inter : (e ∩ V_S₀).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hMem2_1 v₀ u_out, hv₀_mem⟩⟩
    have he_not_sub : ¬ (e ⊆ V_S₀) := fun hsub => hu_out (hsub (hMem2_2 v₀ u_out))
    calc sideOfSimp (tetFinset t₁)
        = sideOfSimp e := (hC5 e he_sd (tetFinset t₁) ht₁_sd he_sub1 he_inter he_not_sub).symm
      _ = sideOfSimp (tetFinset t₂) :=
          hC5 e he_sd (tetFinset t₂) ht₂_sd he_sub2 he_inter he_not_sub

  have hPosInFace : ∀ (u : Fin K₀.n) (σ : ArrSign planes.length),
      σ ∈ arrRealizable planes R_box →
      arrSignLe (arrVertOf planes R_box chambers u) σ →
      K₀.pos u ∈ arrClosedFace planes R_box σ := by
    intro u σ hσ_real hle
    have hu_real : arrVertOf planes R_box chambers u ∈ arrRealizable planes R_box :=
      ((hActIff (arrVertOf planes R_box chambers u)).mp (hPosVert u).1).1
    have hbary_rel : arrBary planes R_box (arrVertOf planes R_box chambers u) ∈
        arrRelInt planes R_box (arrVertOf planes R_box chambers u) :=
      (hBaryProps (arrVertOf planes R_box chambers u) hu_real).2.2.1
    have hbary_cl : arrBary planes R_box (arrVertOf planes R_box chambers u) ∈
        arrClosedFace planes R_box (arrVertOf planes R_box chambers u) := by
      rw [(hBaryProps (arrVertOf planes R_box chambers u) hu_real).2.2.2]
      exact subset_closure hbary_rel
    have hsub : arrClosedFace planes R_box (arrVertOf planes R_box chambers u) ⊆
        arrClosedFace planes R_box σ :=
      (hFaceSubIff (arrVertOf planes R_box chambers u) hu_real σ hσ_real).mpr hle
    rw [(hPosVert u).2]
    exact hsub hbary_cl

  have hTetSubFace : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
      (σ : ArrSign planes.length),
      σ ∈ arrRealizable planes R_box →
      (∀ u ∈ tetFinset t, arrSignLe (arrVertOf planes R_box chambers u) σ) →
      K₀.geomMap '' simplexCarrier K₀.n (tetFinset t) ⊆ arrClosedFace planes R_box σ := by
    intro t σ hσ_real hle
    rintro y ⟨z, hz, rfl⟩
    have hsum_one : ∑ i ∈ tetFinset t, z i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (tetFinset t))
        (fun i _ hi => hz.2.2 i hi)]
      exact hz.2.1
    have hgeom_eq : K₀.geomMap z = ∑ i ∈ tetFinset t, z i • K₀.pos i := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ (tetFinset t))
        (fun i _ hi => by rw [hz.2.2 i hi, zero_smul])).symm
    rw [hgeom_eq]
    exact (hFaceProps σ hσ_real).2.2.1.sum_mem
      (fun i _ => hz.1 i) hsum_one
      (fun i hi => hPosInFace i σ hσ_real (hle i hi))

  let δ_vert : Fin K₀.n → (Fin K₀.n → ℝ) := fun u i => if i = u then 1 else 0
  have hGeomDelta : ∀ u : Fin K₀.n, K₀.geomMap (δ_vert u) = K₀.pos u := by
    intro u
    unfold CombMan3.geomMap
    simp (config := { zeta := false, proj := false }) only
      [δ_vert, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hMemDelta : ∀ (s : Finset (Fin K₀.n)) (u : Fin K₀.n),
      u ∈ s → δ_vert u ∈ simplexCarrier K₀.n s := by
    intro s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [δ_vert]
      split_ifs <;> norm_num
    · dsimp only [δ_vert]
      simp (config := { zeta := false, proj := false }) only
        [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro i hi
      dsimp only [δ_vert]
      rw [if_neg]
      rintro rfl
      exact hi hu
  have hGeomLinear : ∀ (a b : ℝ) (x y : Fin K₀.n → ℝ),
      K₀.geomMap (a • x + b • y) = a • K₀.geomMap x + b • K₀.geomMap y := by
    intro a b x y
    unfold CombMan3.geomMap
    simp (config := { zeta := false, proj := false }) only
      [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
       Finset.sum_add_distrib, Finset.smul_sum]
  have hGeomAdd : ∀ (x y : Fin K₀.n → ℝ),
      K₀.geomMap (x + y) = K₀.geomMap x + K₀.geomMap y := by
    intro x y
    unfold CombMan3.geomMap
    simp (config := { zeta := false, proj := false }) only
      [Pi.add_apply, add_smul, Finset.sum_add_distrib]

  
  have hFirst_iff : ∀ t ∈ K₀.tets, v₀ ∈ tetFinset t ↔ t.1 = v₀ := by
    intro t ht
    constructor
    · intro hv
      obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t ht
      have hrk1 : arrRank planes (arrVertOf planes R_box chambers u₁) = 1 := hFl.2.2.2.2.2.1
      have hrk2 : arrRank planes (arrVertOf planes R_box chambers u₂) = 2 := hFl.2.2.2.2.2.2.1
      have hrk3 : arrRank planes (arrVertOf planes R_box chambers u₃) = 3 := hFl.2.2.2.2.2.2.2.1
      have hne1 : v₀ ≠ u₁ := hNeByRank (by omega)
      have hne2 : v₀ ≠ u₂ := hNeByRank (by omega)
      have hne3 : v₀ ≠ u₃ := hNeByRank (by omega)
      rcases hbr with rfl | rfl
      · simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd rfl hne1
        · exact absurd rfl hne2
        · exact absurd rfl hne3
      · simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd rfl hne2
        · exact absurd rfl hne1
        · exact absurd rfl hne3
    · intro h1
      rw [← h1]
      exact hMem4_1 t.1 t.2.1 t.2.2.1 t.2.2.2

  
  have hRanks_123 : ∀ w ∈ D_verts,
      arrRank planes (arrVertOf planes R_box chambers w) = 1 ∨
      arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
      arrRank planes (arrVertOf planes R_box chambers w) = 3 := by
    intro w hw
    obtain ⟨hw_ne, t, ht_D, hw_in⟩ := (hMemDverts w).mp hw
    obtain ⟨ht_mem, hv₀_in, _⟩ := (hMemDtets t).mp ht_D
    have ht1 : t.1 = v₀ := (hFirst_iff t ht_mem).mp hv₀_in
    obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t ht_mem
    have hrk1 : arrRank planes (arrVertOf planes R_box chambers u₁) = 1 := hFl.2.2.2.2.2.1
    have hrk2 : arrRank planes (arrVertOf planes R_box chambers u₂) = 2 := hFl.2.2.2.2.2.2.1
    have hrk3 : arrRank planes (arrVertOf planes R_box chambers u₃) = 3 := hFl.2.2.2.2.2.2.2.1
    rcases hbr with rfl | rfl
    · dsimp only at ht1
      simp (config := { zeta := false, proj := false }) only
        [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl | rfl
      · exact absurd ht1 hw_ne
      · exact Or.inl hrk1
      · exact Or.inr (Or.inl hrk2)
      · exact Or.inr (Or.inr hrk3)
    · dsimp only at ht1
      simp (config := { zeta := false, proj := false }) only
        [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl | rfl
      · exact absurd ht1 hw_ne
      · exact Or.inr (Or.inl hrk2)
      · exact Or.inl hrk1
      · exact Or.inr (Or.inr hrk3)

  
  have hNe : L_raw ≠ [] := by
    obtain ⟨t_init, ht_init, hv₀_init⟩ := hEveryVert v₀
    have hv₀_sd : ({v₀} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀,
        t_init, ht_init, Finset.singleton_subset_iff.mpr hv₀_init⟩
    obtain ⟨f, hf_card, hf_simp, hv₀_f, hf_sub⟩ :=
      hVS0_pure2 {v₀} hv₀_sd (Finset.singleton_subset_iff.mpr hv₀_mem)
    obtain ⟨t₀, ⟨ht₀_mem, hf_t₀, ht₀_side⟩, _⟩ :=
      hC6 f hf_card hf_simp hf_sub sgn hsgn
    have hv₀_t₀ : v₀ ∈ tetFinset t₀ := hf_t₀ (Finset.singleton_subset_iff.mp hv₀_f)
    have ht₀_filt : t₀ ∈ K₀.tets.filter P_tet :=
      (hMemFiltTets t₀).mp ((hMemDtets t₀).mpr ⟨ht₀_mem, hv₀_t₀, ht₀_side⟩)
    intro hEmpty
    have hτ_in : (K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2) ∈ L_raw :=
      List.mem_map.mpr ⟨t₀, ht₀_filt, rfl⟩
    rw [hEmpty] at hτ_in
    cases hτ_in

  
  have hR6 : ∀ τ ∈ L_raw, ∃ σ₃ ∈ chambers, ∃ t₀ ∈ D_tets,
      p₀ ∈ arrClosedFace planes R_box σ₃ ∧
      annTriSet τ ⊆ K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ∧
      K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) ⊆ arrClosedFace planes R_box σ₃ := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨t₀, ht₀_filt, rfl⟩
    have ht₀_D : t₀ ∈ D_tets := (hMemFiltTets t₀).mpr ht₀_filt
    obtain ⟨ht₀_mem, hv₀_t₀, _⟩ := (hMemDtets t₀).mp ht₀_D
    obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t₀ ht₀_mem
    let σ₃ := arrVertOf planes R_box chambers u₃
    have hσ₃_ch : σ₃ ∈ chambers := hFl.2.2.2.1
    have hσ₃_real : σ₃ ∈ arrRealizable planes R_box := (hCh_props σ₃ hσ₃_ch).1
    have hle03 : arrSignLe (arrVertOf planes R_box chambers u₀) σ₃ :=
      hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.1
        (hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2)
    have hle13 : arrSignLe (arrVertOf planes R_box chambers u₁) σ₃ :=
      hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2
    have hle23 : arrSignLe (arrVertOf planes R_box chambers u₂) σ₃ := hFl.2.2.2.2.2.2.2.2.2.2
    have hle_all : ∀ u ∈ tetFinset t₀, arrSignLe (arrVertOf planes R_box chambers u) σ₃ := by
      intro u hu
      rcases hbr with rfl | rfl
      · simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hle03
        · exact hle13
        · exact hle23
        · exact hLeRefl σ₃
      · simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hle03
        · exact hle23
        · exact hle13
        · exact hLeRefl σ₃
    have hSubFace := hTetSubFace t₀ σ₃ hσ₃_real hle_all
    have hp₀_face : p₀ ∈ arrClosedFace planes R_box σ₃ :=
      hPosInFace v₀ σ₃ hσ₃_real (hle_all v₀ hv₀_t₀)
    have hConvCarrImg : Convex ℝ (K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀)) := by
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
      refine ⟨a • z₁ + b • z₂, ?_, hGeomLinear a b z₁ z₂⟩
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hz₁.1 i)) (mul_nonneg hb (hz₂.1 i)), ?_, ?_⟩
      · simp (config := { zeta := false, proj := false }) only
          [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
           ← Finset.mul_sum, hz₁.2.1, hz₂.2.1, mul_one, hab]
      · intro i hi
        simp (config := { zeta := false, proj := false }) only
          [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₁.2.2 i hi, hz₂.2.2 i hi,
           mul_zero, add_zero]
    have hTriSub : annTriSet (K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2) ⊆
        K₀.geomMap '' simplexCarrier K₀.n (tetFinset t₀) := by
      refine convexHull_min ?_ hConvCarrImg
      intro q hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨δ_vert t₀.2.1, hMemDelta _ _ (hMem4_2 t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2), hGeomDelta _⟩
      · exact ⟨δ_vert t₀.2.2.1, hMemDelta _ _ (hMem4_3 t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2), hGeomDelta _⟩
      · exact ⟨δ_vert t₀.2.2.2, hMemDelta _ _ (hMem4_4 t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2), hGeomDelta _⟩
    exact ⟨σ₃, hσ₃_ch, t₀, ht₀_D, hp₀_face, hTriSub, hSubFace⟩

  
  have hR7_imp : (annDirEdges L_raw).Nodup →
      ∀ y ∈ annBdryCarrier L_raw,
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ F_core) ∨
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • p₀ + θ • y ∈ W_core \ interior W_core) := by
    intro hNodup_dir y hy_bdry
    rcases hy_bdry with ⟨e, he_bdry, hy_seg⟩
    have he_filt := List.mem_filter.mp he_bdry
    have he_dir : e ∈ annDirEdges L_raw := he_filt.1
    have he_rev_not : (e.2, e.1) ∉ annDirEdges L_raw :=
      @of_decide_eq_true _ (Classical.propDecidable _) he_filt.2
    let tets_filt := K₀.tets.filter P_tet
    have hNodup_tets : K₀.tets.Nodup := List.Nodup.of_map tetFinset hMapNodup
    have hNodup_filt : tets_filt.Nodup := hNodup_tets.filter P_tet
    let emitEdges : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → List (R3 × R3) :=
      fun t => [(K₀.pos t.2.1, K₀.pos t.2.2.1),
                (K₀.pos t.2.2.1, K₀.pos t.2.2.2),
                (K₀.pos t.2.2.2, K₀.pos t.2.1)]
    have hDirEq : annDirEdges L_raw = tets_filt.flatMap emitEdges := by
      dsimp only [annDirEdges, L_raw, csus_r0l_hlk_emitRaw, tets_filt, emitEdges]
      rw [List.flatMap_map]
    have hNodup_fm : (tets_filt.flatMap emitEdges).Nodup := hDirEq ▸ hNodup_dir
    obtain ⟨t₀, ht₀_filt, he_in_t₀⟩ := List.mem_flatMap.mp (hDirEq ▸ he_dir)
    have ht₀_D : t₀ ∈ D_tets := (hMemFiltTets t₀).mpr ht₀_filt
    obtain ⟨ht₀_mem, hv₀_t₀, ht₀_side⟩ := (hMemDtets t₀).mp ht₀_D
    have ht₀_1 : t₀.1 = v₀ := (hFirst_iff t₀ ht₀_mem).mp hv₀_t₀
    obtain ⟨a, b, hab_mem, rfl⟩ : ∃ a b : Fin K₀.n,
        (a, b) ∈ [(t₀.2.1, t₀.2.2.1), (t₀.2.2.1, t₀.2.2.2), (t₀.2.2.2, t₀.2.1)] ∧
        e = (K₀.pos a, K₀.pos b) := by
      dsimp only [emitEdges] at he_in_t₀
      simp (config := { zeta := false, proj := false }) only
        [List.mem_cons, List.not_mem_nil, or_false] at he_in_t₀
      rcases he_in_t₀ with rfl | rfl | rfl
      · exact ⟨t₀.2.1, t₀.2.2.1, List.mem_cons_self, rfl⟩
      · exact ⟨t₀.2.2.1, t₀.2.2.2, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨t₀.2.2.2, t₀.2.1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t₀ ht₀_mem
    have hu₀_eq : u₀ = v₀ := by
      rcases hbr with rfl | rfl <;> exact ht₀_1
    subst u₀
    have hrk1 : arrRank planes (arrVertOf planes R_box chambers u₁) = 1 := hFl.2.2.2.2.2.1
    have hrk2 : arrRank planes (arrVertOf planes R_box chambers u₂) = 2 := hFl.2.2.2.2.2.2.1
    have hrk3 : arrRank planes (arrVertOf planes R_box chambers u₃) = 3 := hFl.2.2.2.2.2.2.2.1
    have hab_set : a ∈ ({u₁, u₂, u₃} : Finset (Fin K₀.n)) ∧
        b ∈ ({u₁, u₂, u₃} : Finset (Fin K₀.n)) ∧ a ≠ b := by
      have h12 : u₁ ≠ u₂ := hNeByRank (by omega)
      have h13 : u₁ ≠ u₃ := hNeByRank (by omega)
      have h23 : u₂ ≠ u₃ := hNeByRank (by omega)
      rcases hbr with hbr_eq | hbr_eq
      · rw [hbr_eq] at hab_mem
        dsimp only at hab_mem
        simp (config := { zeta := false, proj := false }) only
          [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_mem
        rcases hab_mem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
        · exact ⟨hMem3_1 u₁ u₂ u₃, hMem3_2 u₁ u₂ u₃, h12⟩
        · exact ⟨hMem3_2 u₁ u₂ u₃, hMem3_3 u₁ u₂ u₃, h23⟩
        · exact ⟨hMem3_3 u₁ u₂ u₃, hMem3_1 u₁ u₂ u₃, h13.symm⟩
      · rw [hbr_eq] at hab_mem
        dsimp only at hab_mem
        simp (config := { zeta := false, proj := false }) only
          [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_mem
        rcases hab_mem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
        · exact ⟨hMem3_2 u₁ u₂ u₃, hMem3_1 u₁ u₂ u₃, h12.symm⟩
        · exact ⟨hMem3_1 u₁ u₂ u₃, hMem3_3 u₁ u₂ u₃, h13⟩
        · exact ⟨hMem3_3 u₁ u₂ u₃, hMem3_2 u₁ u₂ u₃, h23.symm⟩
    obtain ⟨ha_u123, hb_u123, hab_ne⟩ := hab_set
    have ha_ne_v0 : a ≠ v₀ := by
      have ha' := ha_u123
      simp (config := { zeta := false, proj := false }) only
        [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with ha | ha | ha <;> rw [ha] <;> exact hNeByRank (by omega)
    have hb_ne_v0 : b ≠ v₀ := by
      have hb' := hb_u123
      simp (config := { zeta := false, proj := false }) only
        [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with hb | hb | hb <;> rw [hb] <;> exact hNeByRank (by omega)

    have hUniq_ab : ∀ t₀' ∈ D_tets, a ∈ tetFinset t₀' → b ∈ tetFinset t₀' → t₀' = t₀ := by
      intro t₀' ht₀'_D ha_in hb_in
      by_contra hne_tet
      have ht₀'_filt : t₀' ∈ tets_filt := (hMemFiltTets t₀').mp ht₀'_D
      obtain ⟨ht₀'_mem, hv₀_t₀', _⟩ := (hMemDtets t₀').mp ht₀'_D
      have ht₀'_1 : t₀'.1 = v₀ := (hFirst_iff t₀' ht₀'_mem).mp hv₀_t₀'
      have ha_pos3 : a = t₀'.2.1 ∨ a = t₀'.2.2.1 ∨ a = t₀'.2.2.2 := by
        simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with h | h | h | h
        · exact absurd (h.trans ht₀'_1) ha_ne_v0
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hb_pos3 : b = t₀'.2.1 ∨ b = t₀'.2.2.1 ∨ b = t₀'.2.2.2 := by
        simp (config := { zeta := false, proj := false }) only
          [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with h | h | h | h
        · exact absurd (h.trans ht₀'_1) hb_ne_v0
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hCycOrRev : (K₀.pos a, K₀.pos b) ∈ emitEdges t₀' ∨
          (K₀.pos b, K₀.pos a) ∈ emitEdges t₀' := by
        rcases ha_pos3 with rfl | rfl | rfl <;> rcases hb_pos3 with hbeq | hbeq | hbeq
        · exact absurd hbeq.symm hab_ne
        · rw [hbeq]; exact Or.inl List.mem_cons_self
        · rw [hbeq]; exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [hbeq]; exact Or.inr List.mem_cons_self
        · exact absurd hbeq.symm hab_ne
        · rw [hbeq]; exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [hbeq]; exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [hbeq]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact absurd hbeq.symm hab_ne
      rcases hCycOrRev with hSame | hRev
      · exact hDisjFlat hNodup_filt hNodup_fm t₀' ht₀'_filt t₀ ht₀_filt hne_tet
          (K₀.pos a, K₀.pos b) hSame he_in_t₀
      · apply he_rev_not
        rw [hDirEq]
        exact List.mem_flatMap.mpr ⟨t₀', ht₀'_filt, hRev⟩

    have ht₀_finset : tetFinset t₀ = {v₀, u₁, u₂, u₃} := by
      rcases hbr with rfl | rfl
      · rfl
      · exact hTetSwap v₀ u₁ u₂ u₃

    let τ₀ := arrVertOf planes R_box chambers v₀
    let σ₁ := arrVertOf planes R_box chambers u₁
    let σ₂ := arrVertOf planes R_box chambers u₂
    let σ₃ := arrVertOf planes R_box chambers u₃
    have hσ₁_real : σ₁ ∈ arrRealizable planes R_box := hFl.2.1
    have hσ₂_real : σ₂ ∈ arrRealizable planes R_box := hFl.2.2.1
    have hσ₃_ch : σ₃ ∈ chambers := hFl.2.2.2.1
    have hσ₃_real : σ₃ ∈ arrRealizable planes R_box := (hCh_props σ₃ hσ₃_ch).1
    have hle01 : arrSignLe τ₀ σ₁ := hFl.2.2.2.2.2.2.2.2.1
    have hle12 : arrSignLe σ₁ σ₂ := hFl.2.2.2.2.2.2.2.2.2.1
    have hle23 : arrSignLe σ₂ σ₃ := hFl.2.2.2.2.2.2.2.2.2.2
    have hle02 : arrSignLe τ₀ σ₂ := hLeTrans _ _ _ hle01 hle12
    have hle13 : arrSignLe σ₁ σ₃ := hLeTrans _ _ _ hle12 hle23
    have hu₃_not_VS0 : u₃ ∉ V_S₀ := hRk3NotVS0 u₃ hrk3

    have hu₃_not_ab : a ≠ u₃ ∧ b ≠ u₃ := by
      have hNot13 : ¬ (({a, b} : Finset (Fin K₀.n)) = {u₁, u₃}) := by
        intro hEq13
        have hσ₂_in : σ₂ ∈ @Finset.filter _
            (fun τ₂ => arrRank planes τ₂ = 2 ∧ arrSignLe σ₁ τ₂ ∧ arrSignLe τ₂ σ₃)
            (Classical.decPred _) (arrRealizable planes R_box) :=
          hMemFilter.mpr ⟨hσ₂_real, hrk2, hle12, hle23⟩
        obtain ⟨σ₂', hσ₂'_in, hσ₂'_ne⟩ :=
          hOtherOfCardTwo (hD13 σ₁ hσ₁_real σ₃ hσ₃_real hrk1 hrk3 hle13) hσ₂_in
        obtain ⟨hσ₂'_real, hrk2', hle12', hle23'⟩ := hMemFilter.mp hσ₂'_in
        have hFl' : IsArrFlag4 planes R_box chambers (τ₀, σ₁, σ₂', σ₃) :=
          ⟨hv₀_real, hσ₁_real, hσ₂'_real, hσ₃_ch, hv₀_rk0, hrk1, hrk2', hrk3,
           hle01, hle12', hle23'⟩
        obtain ⟨w₁, w₂, w₃, t₀', hw₁, hw₂, hw₃, ht₀'_mem, ht₀'_fin⟩ :=
          hMkTetFromFlag σ₁ σ₂' σ₃ hFl'
        have hw₁_eq : w₁ = u₁ := hInjVert hw₁
        have hw₃_eq : w₃ = u₃ := hInjVert hw₃
        rw [hw₁_eq, hw₃_eq] at ht₀'_fin
        have hv₀_t₀' : v₀ ∈ tetFinset t₀' := by rw [ht₀'_fin]; exact hMem4_1 v₀ u₁ w₂ u₃
        have hu₃_t₀' : u₃ ∈ tetFinset t₀' := by rw [ht₀'_fin]; exact hMem4_4 v₀ u₁ w₂ u₃
        have hside' : sideOfSimp (tetFinset t₀') = sgn := by
          rw [← ht₀_side]
          exact (hSideBridge ht₀_mem ht₀'_mem hv₀_t₀ hv₀_t₀'
            hu₃_not_VS0 (by rw [ht₀_finset]; exact hMem4_4 v₀ u₁ u₂ u₃) hu₃_t₀').symm
        have ht₀'_D : t₀' ∈ D_tets := (hMemDtets t₀').mpr ⟨ht₀'_mem, hv₀_t₀', hside'⟩
        have hab_sub' : ({a, b} : Finset (Fin K₀.n)) ⊆ tetFinset t₀' := by
          rw [hEq13, ht₀'_fin]
          intro x hx
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx <;> rw [hx]
          · exact hMem4_2 v₀ u₁ w₂ u₃
          · exact hMem4_4 v₀ u₁ w₂ u₃
        have ht_eq := hUniq_ab t₀' ht₀'_D (hab_sub' (hMem2_1 a b)) (hab_sub' (hMem2_2 a b))
        have hw₂_in : w₂ ∈ tetFinset t₀ := by rw [← ht_eq, ht₀'_fin]; exact hMem4_3 v₀ u₁ w₂ u₃
        rw [ht₀_finset] at hw₂_in
        have hrk_w₂ : arrRank planes (arrVertOf planes R_box chambers w₂) = 2 := by
          rw [hw₂]; exact hrk2'
        simp (config := { zeta := false, proj := false }) only
          [Finset.mem_insert, Finset.mem_singleton] at hw₂_in
        rcases hw₂_in with hw₂_eq | hw₂_eq | hw₂_eq | hw₂_eq
        · rw [hw₂_eq] at hrk_w₂; omega
        · rw [hw₂_eq] at hrk_w₂; omega
        · rw [hw₂_eq] at hw₂; exact hσ₂'_ne hw₂.symm
        · rw [hw₂_eq] at hrk_w₂; omega
      have hNot23 : ¬ (({a, b} : Finset (Fin K₀.n)) = {u₂, u₃}) := by
        intro hEq23
        have hσ₁_in : σ₁ ∈ @Finset.filter _
            (fun τ₁ => arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ σ₂)
            (Classical.decPred _) (arrRealizable planes R_box) :=
          hMemFilter.mpr ⟨hσ₁_real, hrk1, hle01, hle12⟩
        obtain ⟨σ₁', hσ₁'_in, hσ₁'_ne⟩ :=
          hOtherOfCardTwo (hD02 τ₀ hv₀_real σ₂ hσ₂_real hv₀_rk0 hrk2 hle02) hσ₁_in
        obtain ⟨hσ₁'_real, hrk1', hle01', hle12'⟩ := hMemFilter.mp hσ₁'_in
        have hFl' : IsArrFlag4 planes R_box chambers (τ₀, σ₁', σ₂, σ₃) :=
          ⟨hv₀_real, hσ₁'_real, hσ₂_real, hσ₃_ch, hv₀_rk0, hrk1', hrk2, hrk3,
           hle01', hle12', hle23⟩
        obtain ⟨w₁, w₂, w₃, t₀', hw₁, hw₂, hw₃, ht₀'_mem, ht₀'_fin⟩ :=
          hMkTetFromFlag σ₁' σ₂ σ₃ hFl'
        have hw₂_eq : w₂ = u₂ := hInjVert hw₂
        have hw₃_eq : w₃ = u₃ := hInjVert hw₃
        rw [hw₂_eq, hw₃_eq] at ht₀'_fin
        have hv₀_t₀' : v₀ ∈ tetFinset t₀' := by rw [ht₀'_fin]; exact hMem4_1 v₀ w₁ u₂ u₃
        have hu₃_t₀' : u₃ ∈ tetFinset t₀' := by rw [ht₀'_fin]; exact hMem4_4 v₀ w₁ u₂ u₃
        have hside' : sideOfSimp (tetFinset t₀') = sgn := by
          rw [← ht₀_side]
          exact (hSideBridge ht₀_mem ht₀'_mem hv₀_t₀ hv₀_t₀'
            hu₃_not_VS0 (by rw [ht₀_finset]; exact hMem4_4 v₀ u₁ u₂ u₃) hu₃_t₀').symm
        have ht₀'_D : t₀' ∈ D_tets := (hMemDtets t₀').mpr ⟨ht₀'_mem, hv₀_t₀', hside'⟩
        have hab_sub' : ({a, b} : Finset (Fin K₀.n)) ⊆ tetFinset t₀' := by
          rw [hEq23, ht₀'_fin]
          intro x hx
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx <;> rw [hx]
          · exact hMem4_3 v₀ w₁ u₂ u₃
          · exact hMem4_4 v₀ w₁ u₂ u₃
        have ht_eq := hUniq_ab t₀' ht₀'_D (hab_sub' (hMem2_1 a b)) (hab_sub' (hMem2_2 a b))
        have hw₁_in : w₁ ∈ tetFinset t₀ := by rw [← ht_eq, ht₀'_fin]; exact hMem4_2 v₀ w₁ u₂ u₃
        rw [ht₀_finset] at hw₁_in
        have hrk_w₁ : arrRank planes (arrVertOf planes R_box chambers w₁) = 1 := by
          rw [hw₁]; exact hrk1'
        simp (config := { zeta := false, proj := false }) only
          [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
        rcases hw₁_in with hw₁_eq | hw₁_eq | hw₁_eq | hw₁_eq
        · rw [hw₁_eq] at hrk_w₁; omega
        · rw [hw₁_eq] at hw₁; exact hσ₁'_ne hw₁.symm
        · rw [hw₁_eq] at hrk_w₁; omega
        · rw [hw₁_eq] at hrk_w₁; omega
      have ha' := ha_u123
      have hb' := hb_u123
      simp (config := { zeta := false, proj := false }) only
        [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      refine ⟨?_, ?_⟩
      · intro ha3
        rcases hb' with hb | hb | hb
        · apply hNot13; rw [ha3, hb]; exact Finset.pair_comm u₃ u₁
        · apply hNot23; rw [ha3, hb]; exact Finset.pair_comm u₃ u₂
        · exact hab_ne (ha3.trans hb.symm)
      · intro hb3
        rcases ha' with ha | ha | ha
        · apply hNot13; rw [ha, hb3]
        · apply hNot23; rw [ha, hb3]
        · exact hab_ne (ha.trans hb3.symm)

    have ha_in12 : a = u₁ ∨ a = u₂ := by
      simp (config := { zeta := false, proj := false }) only
        [Finset.mem_insert, Finset.mem_singleton] at ha_u123
      rcases ha_u123 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hu₃_not_ab.1
    have hb_in12 : b = u₁ ∨ b = u₂ := by
      simp (config := { zeta := false, proj := false }) only
        [Finset.mem_insert, Finset.mem_singleton] at hb_u123
      rcases hb_u123 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hu₃_not_ab.2

    have hp₀_face2 : p₀ ∈ arrClosedFace planes R_box σ₂ :=
      hPosInFace v₀ σ₂ hσ₂_real hle02
    have ha_face2 : K₀.pos a ∈ arrClosedFace planes R_box σ₂ := by
      rcases ha_in12 with ha | ha <;> rw [ha]
      · exact hPosInFace u₁ σ₂ hσ₂_real hle12
      · exact hPosInFace u₂ σ₂ hσ₂_real (hLeRefl σ₂)
    have hb_face2 : K₀.pos b ∈ arrClosedFace planes R_box σ₂ := by
      rcases hb_in12 with hb | hb <;> rw [hb]
      · exact hPosInFace u₁ σ₂ hσ₂_real hle12
      · exact hPosInFace u₂ σ₂ hσ₂_real (hLeRefl σ₂)
    have hConvFace2 : Convex ℝ (arrClosedFace planes R_box σ₂) :=
      (hFaceProps σ₂ hσ₂_real).2.2.1
    have hy_face2 : y ∈ arrClosedFace planes R_box σ₂ :=
      hConvFace2.segment_subset ha_face2 hb_face2 hy_seg
    have hRay_face2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 - θ) • p₀ + θ • y ∈ arrClosedFace planes R_box σ₂ := by
      intro θ ⟨hθ0, hθ1⟩
      exact hConvFace2 hp₀_face2 hy_face2 (by linarith) hθ0 (by ring)

    have hp₀_cube : arrBary planes R_box τ₀ ∈ openCube3 R_box := by
      rw [← (hPosVert v₀).2]
      exact hW_box (hF_sub_W ((hVS0_mem v₀).mp hv₀_mem))
    have hσ₂_cube : arrBary planes R_box σ₂ ∈ openCube3 R_box :=
      hOpenCubeUp τ₀ hv₀_real σ₂ hσ₂_real hle02 hp₀_cube
    have hσ₃_in : σ₃ ∈ @Finset.filter _
        (fun τ₃ => arrRank planes τ₃ = 3 ∧ arrSignLe σ₂ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box) :=
      hMemFilter.mpr ⟨hσ₃_real, hrk3, hle23⟩
    obtain ⟨σ₃', hσ₃'_in, hσ₃'_ne⟩ :=
      hOtherOfCardTwo (hD23 σ₂ hσ₂_real hrk2 hσ₂_cube) hσ₃_in
    obtain ⟨hσ₃'_real, hrk3', hle23'⟩ := hMemFilter.mp hσ₃'_in

    by_cases hσ₃'_ch : σ₃' ∈ chambers
    · left
      have hFl' : IsArrFlag4 planes R_box chambers (τ₀, σ₁, σ₂, σ₃') :=
        ⟨hv₀_real, hσ₁_real, hσ₂_real, hσ₃'_ch, hv₀_rk0, hrk1, hrk2, hrk3',
         hle01, hle12, hle23'⟩
      obtain ⟨w₁, w₂, w₃, t₀', hw₁, hw₂, hw₃, ht₀'_mem, ht₀'_fin⟩ :=
        hMkTetFromFlag σ₁ σ₂ σ₃' hFl'
      have hw₁_eq : w₁ = u₁ := hInjVert hw₁
      have hw₂_eq : w₂ = u₂ := hInjVert hw₂
      rw [hw₁_eq, hw₂_eq] at ht₀'_fin
      have ht₀'_ne : t₀' ≠ t₀ := by
        intro hEq
        have hw₃_in : w₃ ∈ tetFinset t₀ := by rw [← hEq, ht₀'_fin]; exact hMem4_4 v₀ u₁ u₂ w₃
        rw [ht₀_finset] at hw₃_in
        have hrk_w₃ : arrRank planes (arrVertOf planes R_box chambers w₃) = 3 := by
          rw [hw₃]; exact hrk3'
        simp (config := { zeta := false, proj := false }) only
          [Finset.mem_insert, Finset.mem_singleton] at hw₃_in
        rcases hw₃_in with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · exact hσ₃'_ne hw₃.symm
      have ht₀'_not_D : t₀' ∉ D_tets := by
        intro ht₀'_D
        have ha_in' : a ∈ tetFinset t₀' := by
          rw [ht₀'_fin]
          rcases ha_in12 with ha | ha <;> rw [ha]
          · exact hMem4_2 v₀ u₁ u₂ w₃
          · exact hMem4_3 v₀ u₁ u₂ w₃
        have hb_in' : b ∈ tetFinset t₀' := by
          rw [ht₀'_fin]
          rcases hb_in12 with hb | hb <;> rw [hb]
          · exact hMem4_2 v₀ u₁ u₂ w₃
          · exact hMem4_3 v₀ u₁ u₂ w₃
        exact ht₀'_ne (hUniq_ab t₀' ht₀'_D ha_in' hb_in')
      have hv₀_t₀' : v₀ ∈ tetFinset t₀' := by rw [ht₀'_fin]; exact hMem4_1 v₀ u₁ u₂ w₃
      have hside_ne : sideOfSimp (tetFinset t₀') ≠ sgn := fun hs =>
        ht₀'_not_D ((hMemDtets t₀').mpr ⟨ht₀'_mem, hv₀_t₀', hs⟩)
      let f₀ : Finset (Fin K₀.n) := {v₀, u₁, u₂}
      have hf₀_sub_VS0 : f₀ ⊆ V_S₀ := by
        by_contra hnot_sub
        have hf₀_sub1 : f₀ ⊆ tetFinset t₀ := by
          rw [ht₀_finset]
          intro x hx
          dsimp only [f₀] at hx
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx <;> rw [hx]
          · exact hMem4_1 v₀ u₁ u₂ u₃
          · exact hMem4_2 v₀ u₁ u₂ u₃
          · exact hMem4_3 v₀ u₁ u₂ u₃
        have hf₀_sub2 : f₀ ⊆ tetFinset t₀' := by
          rw [ht₀'_fin]
          intro x hx
          dsimp only [f₀] at hx
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx <;> rw [hx]
          · exact hMem4_1 v₀ u₁ u₂ w₃
          · exact hMem4_2 v₀ u₁ u₂ w₃
          · exact hMem4_3 v₀ u₁ u₂ w₃
        have hf₀_sd : f₀ ∈ sdVertFinset K₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hMem3_1 v₀ u₁ u₂⟩, t₀, ht₀_mem, hf₀_sub1⟩
        have ht₀_sd : tetFinset t₀ ∈ sdVertFinset K₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hv₀_t₀⟩, t₀, ht₀_mem, Finset.Subset.refl _⟩
        have ht₀'_sd : tetFinset t₀' ∈ sdVertFinset K₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, hv₀_t₀'⟩, t₀', ht₀'_mem, Finset.Subset.refl _⟩
        have hf₀_inter : (f₀ ∩ V_S₀).Nonempty :=
          ⟨v₀, Finset.mem_inter.mpr ⟨hMem3_1 v₀ u₁ u₂, hv₀_mem⟩⟩
        have hEqSide : sideOfSimp (tetFinset t₀') = sgn := by
          calc sideOfSimp (tetFinset t₀')
              = sideOfSimp f₀ := (hC5 f₀ hf₀_sd (tetFinset t₀') ht₀'_sd hf₀_sub2 hf₀_inter hnot_sub).symm
            _ = sideOfSimp (tetFinset t₀) :=
                hC5 f₀ hf₀_sd (tetFinset t₀) ht₀_sd hf₀_sub1 hf₀_inter hnot_sub
            _ = sgn := ht₀_side
        exact hside_ne hEqSide
      have hu₂_VS0 : u₂ ∈ V_S₀ := hf₀_sub_VS0 (hMem3_3 v₀ u₁ u₂)
      have hFace2_Fcore : arrClosedFace planes R_box σ₂ ⊆ F_core :=
        (hVS0_rk2 u₂ hu₂_VS0).2
      intro θ hθ
      exact hFace2_Fcore (hRay_face2 θ hθ)
    · right
      intro θ hθ
      have hq_f2 : (1 - θ) • p₀ + θ • y ∈ arrClosedFace planes R_box σ₂ := hRay_face2 θ hθ
      have hSub3 : arrClosedFace planes R_box σ₂ ⊆ arrClosedFace planes R_box σ₃ :=
        (hFaceSubIff σ₂ hσ₂_real σ₃ hσ₃_real).mpr hle23
      have hSub3' : arrClosedFace planes R_box σ₂ ⊆ arrClosedFace planes R_box σ₃' :=
        (hFaceSubIff σ₂ hσ₂_real σ₃' hσ₃'_real).mpr hle23'
      have hq_W : (1 - θ) • p₀ + θ • y ∈ W_core :=
        (hCh_props σ₃ hσ₃_ch).2.2 (hSub3 hq_f2)
      refine ⟨hq_W, ?_⟩
      intro hq_int
      have hq_cl : (1 - θ) • p₀ + θ • y ∈ closure (arrRelInt planes R_box σ₃') := by
        rw [← (hBaryProps σ₃' hσ₃'_real).2.2.2]
        exact hSub3' hq_f2
      obtain ⟨z, hz_int, hz_rel⟩ :=
        mem_closure_iff.mp hq_cl (interior W_core) isOpen_interior hq_int
      exact hσ₃'_ch (hCh_iff σ₃' hσ₃'_real hrk3' ⟨z, hz_rel, interior_subset hz_int⟩)

  
  have hConn_rk23 : ∀ w ∈ D_verts,
      (arrRank planes (arrVertOf planes R_box chambers w) = 2 ∨
       arrRank planes (arrVertOf planes R_box chambers w) = 3) →
      csus_r0l_hlk_TetConnAt K₀ D_tets w := by
    rintro w hw (hrk_w2 | hrk_w3)
    · 
      intro t_a ht_a_D t_b ht_b_D hw_a hw_b
      obtain ⟨ht_a_mem, hv₀_a, hside_a⟩ := (hMemDtets t_a).mp ht_a_D
      obtain ⟨ht_b_mem, hv₀_b, _⟩ := (hMemDtets t_b).mp ht_b_D
      have ht_a1 : t_a.1 = v₀ := (hFirst_iff t_a ht_a_mem).mp hv₀_a
      have ht_b1 : t_b.1 = v₀ := (hFirst_iff t_b ht_b_mem).mp hv₀_b
      obtain ⟨u₀_a, u₁_a, u₂_a, u₃_a, hFl_a, hbr_a⟩ := hTetFlag t_a ht_a_mem
      obtain ⟨u₀_b, u₁_b, u₂_b, u₃_b, hFl_b, hbr_b⟩ := hTetFlag t_b ht_b_mem
      have hu₀_a_eq : u₀_a = v₀ := by rcases hbr_a with rfl | rfl <;> exact ht_a1
      have hu₀_b_eq : u₀_b = v₀ := by rcases hbr_b with rfl | rfl <;> exact ht_b1
      subst u₀_a
      subst u₀_b
      have ht_a_fin : tetFinset t_a = {v₀, u₁_a, u₂_a, u₃_a} := by
        rcases hbr_a with rfl | rfl
        · rfl
        · exact hTetSwap v₀ u₁_a u₂_a u₃_a
      have ht_b_fin : tetFinset t_b = {v₀, u₁_b, u₂_b, u₃_b} := by
        rcases hbr_b with rfl | rfl
        · rfl
        · exact hTetSwap v₀ u₁_b u₂_b u₃_b
      have hrk1_a : arrRank planes (arrVertOf planes R_box chambers u₁_a) = 1 := hFl_a.2.2.2.2.2.1
      have hrk2_a : arrRank planes (arrVertOf planes R_box chambers u₂_a) = 2 := hFl_a.2.2.2.2.2.2.1
      have hrk3_a : arrRank planes (arrVertOf planes R_box chambers u₃_a) = 3 := hFl_a.2.2.2.2.2.2.2.1
      have hrk1_b : arrRank planes (arrVertOf planes R_box chambers u₁_b) = 1 := hFl_b.2.2.2.2.2.1
      have hrk2_b : arrRank planes (arrVertOf planes R_box chambers u₂_b) = 2 := hFl_b.2.2.2.2.2.2.1
      have hrk3_b : arrRank planes (arrVertOf planes R_box chambers u₃_b) = 3 := hFl_b.2.2.2.2.2.2.2.1
      have hu₂_a_eq : u₂_a = w := by
        rw [ht_a_fin] at hw_a
        simp (config := { zeta := false, proj := false }) only
          [Finset.mem_insert, Finset.mem_singleton] at hw_a
        rcases hw_a with h | h | h | h
        · exfalso; rw [h] at hrk_w2; omega
        · exfalso; rw [h] at hrk_w2; omega
        · exact h.symm
        · exfalso; rw [h] at hrk_w2; omega
      have hu₂_b_eq : u₂_b = w := by
        rw [ht_b_fin] at hw_b
        simp (config := { zeta := false, proj := false }) only
          [Finset.mem_insert, Finset.mem_singleton] at hw_b
        rcases hw_b with h | h | h | h
        · exfalso; rw [h] at hrk_w2; omega
        · exfalso; rw [h] at hrk_w2; omega
        · exact h.symm
        · exfalso; rw [h] at hrk_w2; omega
      subst u₂_a
      subst u₂_b
      have hFl_br : IsArrFlag4 planes R_box chambers
          (arrVertOf planes R_box chambers v₀,
           arrVertOf planes R_box chambers u₁_b,
           arrVertOf planes R_box chambers w,
           arrVertOf planes R_box chambers u₃_a) :=
        ⟨hv₀_real, hFl_b.2.1, hFl_a.2.2.1, hFl_a.2.2.2.1,
         hv₀_rk0, hrk1_b, hrk_w2, hrk3_a,
         hFl_b.2.2.2.2.2.2.2.2.1, hFl_b.2.2.2.2.2.2.2.2.2.1, hFl_a.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨w₁, w₂, w₃, t_br, hw₁, hw₂, hw₃, ht_br_mem, ht_br_fin⟩ :=
        hMkTetFromFlag
          (arrVertOf planes R_box chambers u₁_b)
          (arrVertOf planes R_box chambers w)
          (arrVertOf planes R_box chambers u₃_a) hFl_br
      rw [hInjVert hw₁, hInjVert hw₂, hInjVert hw₃] at ht_br_fin
      have hv₀_br : v₀ ∈ tetFinset t_br := by rw [ht_br_fin]; exact hMem4_1 v₀ u₁_b w u₃_a
      have hw_br : w ∈ tetFinset t_br := by rw [ht_br_fin]; exact hMem4_3 v₀ u₁_b w u₃_a
      have hu₃_a_not : u₃_a ∉ V_S₀ := hRk3NotVS0 u₃_a hrk3_a
      have hside_br : sideOfSimp (tetFinset t_br) = sgn := by
        rw [← hside_a]
        exact (hSideBridge ht_a_mem ht_br_mem hv₀_a hv₀_br
          hu₃_a_not
          (by rw [ht_a_fin]; exact hMem4_4 v₀ u₁_a w u₃_a)
          (by rw [ht_br_fin]; exact hMem4_4 v₀ u₁_b w u₃_a)).symm
      have ht_br_D : t_br ∈ D_tets := (hMemDtets t_br).mpr ⟨ht_br_mem, hv₀_br, hside_br⟩
      have hcard_a_br : 3 ≤ (tetFinset t_a ∩ tetFinset t_br).card := by
        have hsub : ({v₀, w, u₃_a} : Finset (Fin K₀.n)) ⊆ tetFinset t_a ∩ tetFinset t_br := by
          intro x hx
          rw [Finset.mem_inter, ht_a_fin, ht_br_fin]
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx <;> rw [hx]
          · exact ⟨hMem4_1 v₀ u₁_a w u₃_a, hMem4_1 v₀ u₁_b w u₃_a⟩
          · exact ⟨hMem4_3 v₀ u₁_a w u₃_a, hMem4_3 v₀ u₁_b w u₃_a⟩
          · exact ⟨hMem4_4 v₀ u₁_a w u₃_a, hMem4_4 v₀ u₁_b w u₃_a⟩
        have hc3 : ({v₀, w, u₃_a} : Finset (Fin K₀.n)).card = 3 :=
          hCard3 v₀ w u₃_a (hNeByRank (by omega)) (hNeByRank (by omega)) (hNeByRank (by omega))
        exact hc3 ▸ Finset.card_le_card hsub
      have hcard_br_b : 3 ≤ (tetFinset t_br ∩ tetFinset t_b).card := by
        have hsub : ({v₀, u₁_b, w} : Finset (Fin K₀.n)) ⊆ tetFinset t_br ∩ tetFinset t_b := by
          intro x hx
          rw [Finset.mem_inter, ht_br_fin, ht_b_fin]
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx <;> rw [hx]
          · exact ⟨hMem4_1 v₀ u₁_b w u₃_a, hMem4_1 v₀ u₁_b w u₃_b⟩
          · exact ⟨hMem4_2 v₀ u₁_b w u₃_a, hMem4_2 v₀ u₁_b w u₃_b⟩
          · exact ⟨hMem4_3 v₀ u₁_b w u₃_a, hMem4_3 v₀ u₁_b w u₃_b⟩
        have hc3 : ({v₀, u₁_b, w} : Finset (Fin K₀.n)).card = 3 :=
          hCard3 v₀ u₁_b w (hNeByRank (by omega)) (hNeByRank (by omega)) (hNeByRank (by omega))
        exact hc3 ▸ Finset.card_le_card hsub
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨ht_a_D, ht_br_D, hw_a, hw_br, hcard_a_br⟩)
        (Relation.ReflTransGen.single ⟨ht_br_D, ht_b_D, hw_br, hw_b, hcard_br_b⟩)
    · 
      let σ_w := arrVertOf planes R_box chambers w
      obtain ⟨hw_ne_v0, t_star, ht_star_D, hw_star⟩ := (hMemDverts w).mp hw
      obtain ⟨ht_star_mem, hv₀_star, hside_star⟩ := (hMemDtets t_star).mp ht_star_D
      obtain ⟨hσw_real, τ₃_sup, hτ₃_sup_ch, hle_w_sup⟩ := (hActIff σ_w).mp (hPosVert w).1
      have hσw_eq_sup : σ_w = τ₃_sup := by
        by_contra hne
        have hlt := hLtRank σ_w hσw_real τ₃_sup (hCh_props τ₃_sup hτ₃_sup_ch).1 ⟨hle_w_sup, hne⟩
        have hsup3 := (hCh_props τ₃_sup hτ₃_sup_ch).2.1
        dsimp only [σ_w] at hlt
        omega
      have hσw_ch : σ_w ∈ chambers := hσw_eq_sup ▸ hτ₃_sup_ch
      have hw_not_VS0 : w ∉ V_S₀ := hRk3NotVS0 w hrk_w3

      have hStarInD : ∀ t ∈ K₀.tets, v₀ ∈ tetFinset t → w ∈ tetFinset t → t ∈ D_tets := by
        intro t ht hv₀_t hw_t
        have hside_t : sideOfSimp (tetFinset t) = sgn := by
          rw [← hside_star]
          exact (hSideBridge ht_star_mem ht hv₀_star hv₀_t hw_not_VS0 hw_star hw_t).symm
        exact (hMemDtets t).mpr ⟨ht, hv₀_t, hside_t⟩

      let d : R3 := K₀.pos w - p₀
      have hd_ne : d ≠ 0 := by
        intro hd0
        have hpos_eq : K₀.pos w = p₀ := sub_eq_zero.mp hd0
        have hw_rel : K₀.pos w ∈ arrRelInt planes R_box σ_w := by
          rw [(hPosVert w).2]
          exact (hBaryProps σ_w hσw_real).2.2.1
        have hv0_rel : p₀ ∈ arrRelInt planes R_box (arrVertOf planes R_box chambers v₀) := by
          dsimp only [p₀]
          rw [(hPosVert v₀).2]
          exact (hBaryProps (arrVertOf planes R_box chambers v₀) hv₀_real).2.2.1
        have hsign_eq : σ_w = arrVertOf planes R_box chambers v₀ := by
          rw [← hw_rel.2, hpos_eq, hv0_rel.2]
        have hrk_eq : arrRank planes σ_w = arrRank planes (arrVertOf planes R_box chambers v₀) := by
          rw [hsign_eq]
        dsimp only [σ_w] at hrk_eq
        omega

      have hClosedSimp : ∀ s : Finset (Fin K₀.n),
          IsClosed (K₀.geomMap '' simplexCarrier K₀.n s) := by
        intro s
        let boxS : Set (Fin K₀.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
        have hCompBox : IsCompact boxS := isCompact_univ_pi (fun _ => isCompact_Icc)
        have hClosedCarr : IsClosed (simplexCarrier K₀.n s) := by
          have hEq : simplexCarrier K₀.n s =
              (⋂ i : Fin K₀.n, {z : Fin K₀.n → ℝ | 0 ≤ z i}) ∩
              {z : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, z i = 1} ∩
              (⋂ i : Fin K₀.n, ⋂ (_ : i ∉ s), {z : Fin K₀.n → ℝ | z i = 0}) := by
            ext z
            simp (config := { zeta := false, proj := false }) only
              [simplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
          rw [hEq]
          exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
            (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)
        have hSubBox : simplexCarrier K₀.n s ⊆ boxS := by
          intro z hz i _
          refine ⟨hz.1 i, ?_⟩
          calc z i ≤ ∑ j : Fin K₀.n, z j :=
                Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
            _ = 1 := hz.2.1
        have hCompCarr : IsCompact (simplexCarrier K₀.n s) :=
          hCompBox.of_isClosed_subset hClosedCarr hSubBox
        have hContGeom : Continuous K₀.geomMap :=
          continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
        exact (hCompCarr.image hContGeom).isClosed

      let Δ_of : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Set R3 :=
        fun t => K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)
      let K_non := K₀.tets.toFinset.filter (fun t => v₀ ∉ tetFinset t)
      have hp₀_not_non : p₀ ∉ ⋃ t ∈ K_non, Δ_of t := by
        intro hp_in
        rcases Set.mem_iUnion₂.mp hp_in with ⟨t, ht_non, z, hz_simp, hz_eq⟩
        obtain ⟨ht_mem_fin, hv₀_not⟩ := Finset.mem_filter.mp ht_non
        have ht_mem : t ∈ K₀.tets := List.mem_toFinset.mp ht_mem_fin
        have hz_carr : z ∈ K₀.carrier := ⟨t, ht_mem, hz_simp⟩
        have hδ_carr : δ_vert v₀ ∈ K₀.carrier :=
          ⟨t_star, ht_star_mem, hMemDelta _ _ hv₀_star⟩
        have hz_eq_δ : z = δ_vert v₀ :=
          hInjGeom hz_carr hδ_carr (hz_eq.trans (hGeomDelta v₀).symm)
        have hz0 : z v₀ = 0 := hz_simp.2.2 v₀ hv₀_not
        have hδ1 : δ_vert v₀ v₀ = 1 := if_pos rfl
        rw [hz_eq_δ] at hz0
        linarith

      have hOpenCube : IsOpen (openCube3 R_box) := by
        have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
          ext x
          simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
      have hClosedNon : IsClosed (⋃ t ∈ K_non, Δ_of t) :=
        K_non.finite_toSet.isClosed_biUnion fun t _ => hClosedSimp (tetFinset t)
      have hp₀_cube : p₀ ∈ openCube3 R_box :=
        hW_box (hF_sub_W ((hVS0_mem v₀).mp hv₀_mem))
      obtain ⟨δ₀, hδ₀_pos, hBall_δ₀⟩ :=
        Metric.isOpen_iff.mp (hOpenCube.inter hClosedNon.isOpen_compl)
          p₀ ⟨hp₀_cube, hp₀_not_non⟩

      let B₃ : Set R3 := Metric.ball p₀ δ₀ ∩ arrRelInt planes R_box σ_w
      let L₀₃ : Set R3 := {x : R3 | ∃ s : ℝ, x = p₀ + s • d}
      let U₃ : Set R3 := B₃ \ L₀₃
      have hOpenB3 : IsOpen B₃ :=
        Metric.isOpen_ball.inter (hRk3Props σ_w hσw_real hrk_w3).2.1
      have hConvB3 : Convex ℝ B₃ :=
        (convex_ball p₀ δ₀).inter (hFaceProps σ_w hσw_real).2.2.2
      have hPreU3 : IsPreconnected U₃ :=
        hOpenConvexLinePreconn B₃ p₀ d hOpenB3 hConvB3 hd_ne

      let T_w := D_tets.filter (fun t => w ∈ tetFinset t)
      have hCoverU3 : U₃ ⊆ ⋃ t ∈ T_w, Δ_of t := by
        rintro y ⟨⟨hy_ball, hy_rel⟩, _⟩
        have hy_cl : y ∈ arrClosedFace planes R_box σ_w := by
          rw [(hBaryProps σ_w hσw_real).2.2.2]
          exact subset_closure hy_rel
        have hy_W : y ∈ W_core := (hCh_props σ_w hσw_ch).2.2 hy_cl
        dsimp only [W_core] at hy_W
        rw [← hK0_carr] at hy_W
        rcases hy_W with ⟨z, ⟨t, ht_mem, hz_simp⟩, rfl⟩
        have hv₀_in_t : v₀ ∈ tetFinset t := by
          by_contra hv₀_not
          have ht_non : t ∈ K_non :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_mem, hv₀_not⟩
          exact (hBall_δ₀ hy_ball).2 (Set.mem_iUnion₂.mpr ⟨t, ht_non, z, hz_simp, rfl⟩)
        obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t ht_mem
        have hσ₃_t_real : arrVertOf planes R_box chambers u₃ ∈ arrRealizable planes R_box :=
          (hCh_props (arrVertOf planes R_box chambers u₃) hFl.2.2.2.1).1
        have hrk3_t : arrRank planes (arrVertOf planes R_box chambers u₃) = 3 :=
          hFl.2.2.2.2.2.2.2.1
        have hle_t_all : ∀ u ∈ tetFinset t,
            arrSignLe (arrVertOf planes R_box chambers u)
              (arrVertOf planes R_box chambers u₃) := by
          intro u hu
          have h03 := hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.1
            (hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2)
          have h13 := hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2
          have h23 := hFl.2.2.2.2.2.2.2.2.2.2
          rcases hbr with rfl | rfl <;>
          · simp (config := { zeta := false, proj := false }) only
              [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact h03
            · exact by first | exact h13 | exact h23
            · exact by first | exact h23 | exact h13
            · exact hLeRefl _
        have hy_face_t : K₀.geomMap z ∈ arrClosedFace planes R_box
            (arrVertOf planes R_box chambers u₃) :=
          hTetSubFace t (arrVertOf planes R_box chambers u₃) hσ₃_t_real hle_t_all ⟨z, hz_simp, rfl⟩
        have hle_w_u3 : arrSignLe σ_w (arrVertOf planes R_box chambers u₃) := by
          rw [← hy_rel.2]
          exact (hClosedIff (arrVertOf planes R_box chambers u₃) hσ₃_t_real _ hy_rel.1).mp hy_face_t
        have hσw_eq_u3 : σ_w = arrVertOf planes R_box chambers u₃ := by
          by_contra hne
          have hlt := hLtRank σ_w hσw_real (arrVertOf planes R_box chambers u₃)
            hσ₃_t_real ⟨hle_w_u3, hne⟩
          dsimp only [σ_w] at hlt
          omega
        have hw_eq_u3 : w = u₃ := hInjVert hσw_eq_u3
        have hw_in_t : w ∈ tetFinset t := by
          rw [hw_eq_u3]
          rcases hbr with rfl | rfl
          · exact hMem4_4 u₀ u₁ u₂ u₃
          · exact hMem4_4 u₀ u₂ u₁ u₃
        have ht_Tw : t ∈ T_w :=
          Finset.mem_filter.mpr ⟨hStarInD t ht_mem hv₀_in_t hw_in_t, hw_in_t⟩
        exact Set.mem_iUnion₂.mpr ⟨t, ht_Tw, z, hz_simp, rfl⟩

      have hWitnessU3 : ∀ t ∈ T_w, (U₃ ∩ Δ_of t).Nonempty := by
        intro t ht_Tw
        obtain ⟨ht_D, hw_in_t⟩ := Finset.mem_filter.mp ht_Tw
        obtain ⟨ht_mem, hv₀_in_t, _⟩ := (hMemDtets t).mp ht_D
        have ht1 : t.1 = v₀ := (hFirst_iff t ht_mem).mp hv₀_in_t
        obtain ⟨u₀, u₁, u₂, u₃, hFl, hbr⟩ := hTetFlag t ht_mem
        have hu₀_eq : u₀ = v₀ := by rcases hbr with rfl | rfl <;> exact ht1
        subst u₀
        have hrk1_t : arrRank planes (arrVertOf planes R_box chambers u₁) = 1 := hFl.2.2.2.2.2.1
        have hrk2_t : arrRank planes (arrVertOf planes R_box chambers u₂) = 2 := hFl.2.2.2.2.2.2.1
        have ht4 : t.2.2.2 = u₃ := by rcases hbr with rfl | rfl <;> rfl
        have hu₃_eq_w : u₃ = w := by
          rcases hbr with hbr_eq | hbr_eq <;>
          · rw [hbr_eq] at hw_in_t
            dsimp only [tetFinset] at hw_in_t
            simp (config := { zeta := false, proj := false }) only
              [Finset.mem_insert, Finset.mem_singleton] at hw_in_t
            rcases hw_in_t with h | h | h | h
            · exfalso; rw [h] at hrk_w3; omega
            · exfalso; rw [h] at hrk_w3; omega
            · exfalso; rw [h] at hrk_w3; omega
            · exact h.symm
        have ht4_w : t.2.2.2 = w := ht4.trans hu₃_eq_w
        rw [hu₃_eq_w] at hFl hbr
        let e₁ : R3 := K₀.pos t.2.1 - p₀
        let e₂ : R3 := K₀.pos t.2.2.1 - p₀
        let V_sum : R3 := e₁ + e₂ + d
        let ε : ℝ := (1 / 2 : ℝ) * min (1 / 4 : ℝ) (δ₀ / (‖V_sum‖ + 1))
        have hV_denom_pos : 0 < ‖V_sum‖ + 1 := by linarith [norm_nonneg V_sum]
        have hε_pos : 0 < ε := by
          dsimp only [ε]
          exact mul_pos (by norm_num) (lt_min (by norm_num) (div_pos hδ₀_pos hV_denom_pos))
        have hε_le_18 : ε ≤ 1 / 8 := by
          dsimp only [ε]
          linarith [min_le_left (1 / 4 : ℝ) (δ₀ / (‖V_sum‖ + 1))]
        have hε_lt_ball : ε < δ₀ / (‖V_sum‖ + 1) := by
          have hmin_pos : 0 < min (1 / 4 : ℝ) (δ₀ / (‖V_sum‖ + 1)) :=
            lt_min (by norm_num) (div_pos hδ₀_pos hV_denom_pos)
          have hle := min_le_right (1 / 4 : ℝ) (δ₀ / (‖V_sum‖ + 1))
          dsimp only [ε]
          linarith
        let z_ε : Fin K₀.n → ℝ :=
          ((1 - 3 * ε) • δ_vert v₀ + ε • δ_vert t.2.1) +
          (ε • δ_vert t.2.2.1 + ε • δ_vert w)
        let q_ε : R3 := K₀.geomMap z_ε
        have hq_eq : q_ε =
            (1 - 3 * ε) • p₀ + ε • K₀.pos t.2.1 + ε • K₀.pos t.2.2.1 + ε • K₀.pos w := by
          dsimp only [q_ε, z_ε]
          rw [hGeomAdd, hGeomLinear, hGeomLinear,
              hGeomDelta, hGeomDelta, hGeomDelta, hGeomDelta, ← add_assoc]
        have hz_simp : z_ε ∈ simplexCarrier K₀.n (tetFinset t) := by
          have h13_nonneg : 0 ≤ 1 - 3 * ε := by linarith
          have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
          have hd0 := hMemDelta (tetFinset t) v₀ hv₀_in_t
          have hd1 := hMemDelta (tetFinset t) t.2.1 (hMem4_2 t.1 t.2.1 t.2.2.1 t.2.2.2)
          have hd2 := hMemDelta (tetFinset t) t.2.2.1 (hMem4_3 t.1 t.2.1 t.2.2.1 t.2.2.2)
          have hd3 := hMemDelta (tetFinset t) w hw_in_t
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp only [z_ε]
            exact add_nonneg
              (add_nonneg (mul_nonneg h13_nonneg (hd0.1 i)) (mul_nonneg hε_nonneg (hd1.1 i)))
              (add_nonneg (mul_nonneg hε_nonneg (hd2.1 i)) (mul_nonneg hε_nonneg (hd3.1 i)))
          · dsimp only [z_ε]
            simp (config := { zeta := false, proj := false }) only
              [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
               ← Finset.mul_sum, hd0.2.1, hd1.2.1, hd2.2.1, hd3.2.1, mul_one]
            ring
          · intro i hi
            dsimp only [z_ε]
            simp (config := { zeta := false, proj := false }) only
              [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               hd0.2.2 i hi, hd1.2.2 i hi, hd2.2.2 i hi, hd3.2.2 i hi, mul_zero, add_zero]
        have hq_Δ : q_ε ∈ Δ_of t := ⟨z_ε, hz_simp, rfl⟩
        have hq_diff : q_ε - p₀ = ε • V_sum := by
          rw [hq_eq]
          dsimp only [V_sum, e₁, e₂, d]
          ext j
          simp (config := { zeta := false, proj := false })
          ring
        have hq_ball : q_ε ∈ Metric.ball p₀ δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm, hq_diff, norm_smul,
              Real.norm_eq_abs, abs_of_pos hε_pos]
          have h1 : ε * (‖V_sum‖ + 1) < δ₀ := (lt_div_iff₀ hV_denom_pos).mp hε_lt_ball
          nlinarith [norm_nonneg V_sum]
        have hq_cube : q_ε ∈ closedCube3 R_box :=
          fun j => le_of_lt ((hBall_δ₀ hq_ball).1 j)
        have hle_t_w : ∀ u ∈ tetFinset t, arrSignLe (arrVertOf planes R_box chambers u) σ_w := by
          intro u hu
          have h03 := hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.1
            (hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2)
          have h13 := hLeTrans _ _ _ hFl.2.2.2.2.2.2.2.2.2.1 hFl.2.2.2.2.2.2.2.2.2.2
          have h23 := hFl.2.2.2.2.2.2.2.2.2.2
          rcases hbr with hbr_eq | hbr_eq <;>
          · rw [hbr_eq] at hu
            dsimp only [tetFinset] at hu
            simp (config := { zeta := false, proj := false }) only
              [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu | hu | hu | hu <;> rw [hu]
            · exact h03
            · exact by first | exact h13 | exact h23
            · exact by first | exact h23 | exact h13
            · exact hLeRefl σ_w
        have hp₀_fw : p₀ ∈ arrClosedFace planes R_box σ_w :=
          hPosInFace v₀ σ_w hσw_real (hle_t_w v₀ hv₀_in_t)
        have hp1_fw : K₀.pos t.2.1 ∈ arrClosedFace planes R_box σ_w :=
          hPosInFace t.2.1 σ_w hσw_real (hle_t_w t.2.1 (hMem4_2 t.1 t.2.1 t.2.2.1 t.2.2.2))
        have hp2_fw : K₀.pos t.2.2.1 ∈ arrClosedFace planes R_box σ_w :=
          hPosInFace t.2.2.1 σ_w hσw_real (hle_t_w t.2.2.1 (hMem4_3 t.1 t.2.1 t.2.2.1 t.2.2.2))
        have hpw_rel : K₀.pos w ∈ arrRelInt planes R_box σ_w := by
          rw [(hPosVert w).2]
          exact (hBaryProps σ_w hσw_real).2.2.1
        have hq_rel : q_ε ∈ arrRelInt planes R_box σ_w := by
          refine ⟨hq_cube, ?_⟩
          funext i
          let pl := planes[i.val]'i.isLt
          have h_ne1 : σ_w i ≠ 1 := (hRk3Props σ_w hσw_real hrk_w3).1 i
          have hi_lt : (σ_w i).val < 3 := (σ_w i).isLt
          have hi_ne1 : (σ_w i).val ≠ 1 := fun h => h_ne1 (Fin.ext h)
          have hsign_w : arrPtSign planes (K₀.pos w) i = σ_w i :=
            congrFun hpw_rel.2 i
          have hinner_q : inner ℝ pl.1 q_ε =
              (1 - 3 * ε) * inner ℝ pl.1 p₀ +
              ε * inner ℝ pl.1 (K₀.pos t.2.1) +
              ε * inner ℝ pl.1 (K₀.pos t.2.2.1) +
              ε * inner ℝ pl.1 (K₀.pos w) := by
            rw [hq_eq]
            simp (config := { zeta := false, proj := false }) only
              [inner_add_right, inner_smul_right]
          have h02 : σ_w i = 0 ∨ σ_w i = 2 := by
            rcases (show (σ_w i).val = 0 ∨ (σ_w i).val = 2 by omega) with h0 | h2
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h2)
          rcases h02 with h0 | h2
          · have hne2 : σ_w i ≠ 2 := by rw [h0]; decide
            have hle0 : inner ℝ pl.1 p₀ ≤ pl.2 := (hp₀_fw.2 i).1 hne2
            have hle1 : inner ℝ pl.1 (K₀.pos t.2.1) ≤ pl.2 := (hp1_fw.2 i).1 hne2
            have hle2 : inner ℝ pl.1 (K₀.pos t.2.2.1) ≤ pl.2 := (hp2_fw.2 i).1 hne2
            have hlt_w : inner ℝ pl.1 (K₀.pos w) < pl.2 := by
              by_contra hnot
              dsimp only [arrPtSign] at hsign_w
              rw [if_neg hnot, h0] at hsign_w
              split_ifs at hsign_w <;> exact absurd (congrArg Fin.val hsign_w) (by decide)
            have hlt_q : inner ℝ pl.1 q_ε < pl.2 := by nlinarith
            dsimp only [arrPtSign]
            rw [if_pos hlt_q, h0]
          · have hne0 : σ_w i ≠ 0 := by rw [h2]; decide
            have hge0 : pl.2 ≤ inner ℝ pl.1 p₀ := (hp₀_fw.2 i).2 hne0
            have hge1 : pl.2 ≤ inner ℝ pl.1 (K₀.pos t.2.1) := (hp1_fw.2 i).2 hne0
            have hge2 : pl.2 ≤ inner ℝ pl.1 (K₀.pos t.2.2.1) := (hp2_fw.2 i).2 hne0
            have hgt_w : pl.2 < inner ℝ pl.1 (K₀.pos w) := by
              by_contra hnot
              have hle_w : inner ℝ pl.1 (K₀.pos w) ≤ pl.2 := not_lt.mp hnot
              dsimp only [arrPtSign] at hsign_w
              rcases lt_or_eq_of_le hle_w with hlt | heq
              · rw [if_pos hlt, h2] at hsign_w
                exact absurd (congrArg Fin.val hsign_w) (by decide)
              · rw [if_neg (by linarith), if_pos heq, h2] at hsign_w
                exact absurd (congrArg Fin.val hsign_w) (by decide)
            have hgt_q : pl.2 < inner ℝ pl.1 q_ε := by nlinarith
            dsimp only [arrPtSign]
            rw [if_neg (by linarith), if_neg (by linarith), h2]
        have hq_not_L : q_ε ∉ L₀₃ := by
          rintro ⟨s, hs_eq⟩
          have hvec : ε • V_sum = s • d := by
            rw [← hq_diff, hs_eq, add_sub_cancel_left]
          have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
          let lam : ℝ := (s - ε) / ε
          have he1_eq : e₁ = -e₂ + lam • d := by
            have hlam : ε + ε * lam = s := by
              dsimp only [lam]
              field_simp [hε_ne]
              ring
            have hmul : ε • (e₁ + e₂ - lam • d) = 0 := by
              ext j
              have hj := congrArg (fun v : R3 => v j) hvec
              dsimp only [V_sum] at hj
              simp (config := { zeta := false, proj := false }) [-mul_eq_zero] at hj ⊢
              linear_combination hj - d.ofLp j * hlam
            have hzero : e₁ + e₂ - lam • d = 0 :=
              (smul_eq_zero.mp hmul).resolve_left hε_ne
            calc e₁ = (e₁ + e₂ - lam • d) - e₂ + lam • d := by abel
              _ = -e₂ + lam • d := by rw [hzero, zero_sub]
          have hdet_pos : 0 < det3Vec e₁ e₂ d := by
            dsimp only [e₁, e₂, d, p₀]
            rw [← ht1, ← ht4_w]
            exact hDetPos t ht_mem
          have hdet_zero : det3Vec e₁ e₂ d = 0 := by
            rw [he1_eq]
            simp (config := { zeta := false, proj := false }) [det3Vec]
            ring
          linarith
        exact ⟨q_ε, ⟨⟨hq_ball, hq_rel⟩, hq_not_L⟩, hq_Δ⟩

      have hOverlapCard3 : ∀ t₁ ∈ T_w, ∀ t₂ ∈ T_w,
          (U₃ ∩ Δ_of t₁ ∩ Δ_of t₂).Nonempty →
          3 ≤ (tetFinset t₁ ∩ tetFinset t₂).card := by
        rintro t₁ ht₁_Tw t₂ ht₂_Tw ⟨y, ⟨⟨_, hy_not_L⟩, ⟨z₁, hz₁, rfl⟩⟩, ⟨z₂, hz₂, hz_eq⟩⟩
        obtain ⟨ht₁_D, hw_t₁⟩ := Finset.mem_filter.mp ht₁_Tw
        obtain ⟨ht₂_D, hw_t₂⟩ := Finset.mem_filter.mp ht₂_Tw
        obtain ⟨ht₁_mem, hv₀_t₁, _⟩ := (hMemDtets t₁).mp ht₁_D
        obtain ⟨ht₂_mem, hv₀_t₂, _⟩ := (hMemDtets t₂).mp ht₂_D
        have hz12 : z₁ = z₂ :=
          hInjGeom ⟨t₁, ht₁_mem, hz₁⟩ ⟨t₂, ht₂_mem, hz₂⟩ hz_eq.symm
        have hExOther : ∃ u_star : Fin K₀.n, u_star ≠ v₀ ∧ u_star ≠ w ∧ z₁ u_star ≠ 0 := by
          by_contra hall0
          push_neg at hall0
          have hsub0 : ∀ i : Fin K₀.n, i ∉ ({v₀, w} : Finset (Fin K₀.n)) → z₁ i = 0 := by
            intro i hi
            simp (config := { zeta := false, proj := false }) only
              [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hall0 i hi.1 hi.2
          have hsum2 : z₁ v₀ + z₁ w = 1 := by
            rw [← Finset.sum_pair hw_ne_v0.symm,
                Finset.sum_subset (Finset.subset_univ ({v₀, w} : Finset (Fin K₀.n)))
                  (fun i _ hi => hsub0 i hi)]
            exact hz₁.2.1
          have hgeom2 : K₀.geomMap z₁ = p₀ + z₁ w • d := by
            unfold CombMan3.geomMap
            rw [← Finset.sum_subset (Finset.subset_univ ({v₀, w} : Finset (Fin K₀.n)))
              (fun i _ hi => by rw [hsub0 i hi, zero_smul]),
              Finset.sum_pair hw_ne_v0.symm]
            have hz_v0 : z₁ v₀ = 1 - z₁ w := by linarith
            dsimp only [p₀, d]
            rw [hz_v0, sub_smul, one_smul, smul_sub]
            abel
          exact hy_not_L ⟨z₁ w, hgeom2⟩
        obtain ⟨u_star, hu_ne_v0, hu_ne_w, hzu_ne⟩ := hExOther
        have hu_in1 : u_star ∈ tetFinset t₁ := by
          by_contra hnin
          exact hzu_ne (hz₁.2.2 u_star hnin)
        have hu_in2 : u_star ∈ tetFinset t₂ := by
          by_contra hnin
          exact hzu_ne (hz12 ▸ hz₂.2.2 u_star hnin)
        have hsub3 : ({u_star, v₀, w} : Finset (Fin K₀.n)) ⊆ tetFinset t₁ ∩ tetFinset t₂ := by
          intro x hx
          rw [Finset.mem_inter]
          simp (config := { zeta := false, proj := false }) only
            [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨hu_in1, hu_in2⟩
          · exact ⟨hv₀_t₁, hv₀_t₂⟩
          · exact ⟨hw_t₁, hw_t₂⟩
        have hc3 : ({u_star, v₀, w} : Finset (Fin K₀.n)).card = 3 :=
          hCard3 u_star v₀ w hu_ne_v0 hu_ne_w hw_ne_v0.symm
        exact hc3 ▸ Finset.card_le_card hsub3

      intro t_a ht_a_D t_b ht_b_D hw_a hw_b
      let R_step : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) →
          (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop :=
        fun x y => x ∈ D_tets ∧ y ∈ D_tets ∧ w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
          3 ≤ (tetFinset x ∩ tetFinset y).card
      change Relation.ReflTransGen R_step t_a t_b
      let T_reach := @Finset.filter _ (fun t => Relation.ReflTransGen R_step t_a t)
        (Classical.decPred _) T_w
      let T_unreach := @Finset.filter _ (fun t => ¬ Relation.ReflTransGen R_step t_a t)
        (Classical.decPred _) T_w
      let C₁ : Set R3 := ⋃ t ∈ T_reach, Δ_of t
      let C₂ : Set R3 := ⋃ t ∈ T_unreach, Δ_of t
      have hClosedC1 : IsClosed C₁ :=
        T_reach.finite_toSet.isClosed_biUnion fun t _ => hClosedSimp (tetFinset t)
      have hClosedC2 : IsClosed C₂ :=
        T_unreach.finite_toSet.isClosed_biUnion fun t _ => hClosedSimp (tetFinset t)
      have hCover12 : U₃ ⊆ C₁ ∪ C₂ := by
        intro y hy
        obtain ⟨t, ht_Tw, hy_t⟩ := Set.mem_iUnion₂.mp (hCoverU3 hy)
        by_cases hreach : Relation.ReflTransGen R_step t_a t
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, hMemFilter.mpr ⟨ht_Tw, hreach⟩, hy_t⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, hMemFilter.mpr ⟨ht_Tw, hreach⟩, hy_t⟩)
      have hDisj12 : U₃ ∩ (C₁ ∩ C₂) = ∅ := by
        ext y
        simp (config := { zeta := false, proj := false }) only
          [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyU hy1 hy2
        obtain ⟨t₁, ht₁_r, hy_t₁⟩ := Set.mem_iUnion₂.mp hy1
        obtain ⟨t₂, ht₂_u, hy_t₂⟩ := Set.mem_iUnion₂.mp hy2
        obtain ⟨ht₁_Tw, hreach1⟩ := hMemFilter.mp ht₁_r
        obtain ⟨ht₂_Tw, hunreach2⟩ := hMemFilter.mp ht₂_u
        obtain ⟨ht₁_D, hw_t₁⟩ := Finset.mem_filter.mp ht₁_Tw
        obtain ⟨ht₂_D, hw_t₂⟩ := Finset.mem_filter.mp ht₂_Tw
        have hc3 := hOverlapCard3 t₁ ht₁_Tw t₂ ht₂_Tw ⟨y, ⟨hyU, hy_t₁⟩, hy_t₂⟩
        exact hunreach2 (Relation.ReflTransGen.tail hreach1 ⟨ht₁_D, ht₂_D, hw_t₁, hw_t₂, hc3⟩)
      have hCases :=
        (isPreconnected_iff_subset_of_disjoint_closed.mp hPreU3)
          C₁ C₂ hClosedC1 hClosedC2 hCover12 hDisj12
      have ht_a_Tw : t_a ∈ T_w := Finset.mem_filter.mpr ⟨ht_a_D, hw_a⟩
      have ht_b_Tw : t_b ∈ T_w := Finset.mem_filter.mpr ⟨ht_b_D, hw_b⟩
      obtain ⟨q_a, hqa_U3, hqa_Δ⟩ := hWitnessU3 t_a ht_a_Tw
      have hqa_C1 : q_a ∈ C₁ :=
        Set.mem_iUnion₂.mpr ⟨t_a, hMemFilter.mpr ⟨ht_a_Tw, Relation.ReflTransGen.refl⟩, hqa_Δ⟩
      have hSubC1 : U₃ ⊆ C₁ := by
        rcases hCases with h1 | h2
        · exact h1
        · exfalso
          have hmem : q_a ∈ U₃ ∩ (C₁ ∩ C₂) := ⟨hqa_U3, hqa_C1, h2 hqa_U3⟩
          rw [hDisj12] at hmem
          exact hmem
      obtain ⟨q_b, hqb_U3, hqb_Δ⟩ := hWitnessU3 t_b ht_b_Tw
      by_contra hnot_reach
      have hqb_C2 : q_b ∈ C₂ :=
        Set.mem_iUnion₂.mpr ⟨t_b, hMemFilter.mpr ⟨ht_b_Tw, hnot_reach⟩, hqb_Δ⟩
      have hmem : q_b ∈ U₃ ∩ (C₁ ∩ C₂) := ⟨hqb_U3, hSubC1 hqb_U3, hqb_C2⟩
      rw [hDisj12] at hmem
      exact hmem

  exact ⟨hFirst_iff, hRanks_123, hNe, hR6, hR7_imp, hConn_rk23⟩


theorem csus_r0l_hlk_rk1_tet_conn : PAOrientedToolkitProp →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ)
      (v₀ : Fin (arrBuildCombMan3 planes R_box chambers).n) (sgn : ℝ),
      ArrPosetDiamondAndCarrierSpec planes R_box 1 →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      v₀ ∈ V_S₀ →
      arrRank planes (arrVertOf planes R_box chambers v₀) = 0 →
      (sgn = 1 ∨ sgn = -1) →
      (letI := Classical.propDecidable
       let K₀ := arrBuildCombMan3 planes R_box chambers
       let P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool :=
         fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
       let D_tets := (K₀.tets.filter P_tet).toFinset
       let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
         (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
       ∀ w ∈ D_verts, arrRank planes (arrVertOf planes R_box chambers w) = 1 →
         csus_r0l_hlk_TetConnAt K₀ D_tets w) :=
by
  intro hTK V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
    hPoset hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hInv_βout hInv_βin hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hF_sub_W hSideSpec hv₀_S hv₀_rk0 hsgn
    K₀ P_tet D_tets D_verts
  have hMemFilter : ∀ {α : Type} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α},
      a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
    fun {_ _ _ inst _} => @Finset.mem_filter _ _ inst _ _
  have hMemToFinset : ∀ {α : Type} {l : List α} {inst : DecidableEq α} {a : α},
      a ∈ @List.toFinset α inst l ↔ a ∈ l :=
    fun {_ _ inst _} => @List.mem_toFinset _ inst _ _
  have hOfDecide : ∀ {p : Prop} {inst : Decidable p}, @decide p inst = true → p :=
    fun {_ inst} h => @of_decide_eq_true _ inst h
  have hDecideTrue : ∀ {p : Prop} {inst : Decidable p}, p → @decide p inst = true :=
    fun {_ inst} hp => @decide_eq_true _ inst hp
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let vertOf := arrVertOf planes R_box chambers
  let HasLocalChamberCover : Finset (ArrSign planes.length) → ArrSign planes.length → Prop :=
    fun chSet σ_w =>
      ∃ U : Set R3,
        U ⊆ closedCube3 R_box ∧
        IsPreconnected U ∧
        (∀ y ∈ U, arrSignLe σ_w (arrPtSign planes y)) ∧
        (∀ y ∈ U, arrPtSign planes y ≠ σ_w) ∧
        U ⊆ (⋃ τ₃ ∈ chSet, arrClosedFace planes R_box τ₃) ∧
        (∀ τ₃ ∈ chSet, (U ∩ arrClosedFace planes R_box τ₃).Nonempty)
  let IsChamberGraphConn : Finset (ArrSign planes.length) → ArrSign planes.length → Prop :=
    fun chSet σ =>
      ∀ a ∈ chSet, ∀ b ∈ chSet, arrSignLe σ a → arrSignLe σ b →
        Relation.ReflTransGen
          (fun x y => x ∈ chSet ∧ y ∈ chSet ∧
            ∃ τ₂ ∈ arrRealizable planes R_box,
              arrRank planes τ₂ = 2 ∧ arrSignLe σ τ₂ ∧ arrSignLe τ₂ x ∧ arrSignLe τ₂ y) a b
  let incChambers : ArrSign planes.length → Finset (ArrSign planes.length) :=
    fun σ_w => @Finset.filter _ (fun τ₃ => arrSignLe σ_w τ₃) (Classical.decPred _) chambers
  let Cw : ArrSign planes.length → Finset (ArrSign planes.length) :=
    fun σ_w => @Finset.filter _ (fun τ₃ =>
      arrSignLe σ_w τ₃ ∧
      ∃ v₃ : Fin K₀.n, arrVertOf planes R_box chambers v₃ = τ₃ ∧
        sideOfSimp ({v₀, v₃} : Finset (Fin K₀.n)) = sgn) (Classical.decPred _) chambers
  obtain ⟨_, hW_box, _, _, hInt_W, _, _, _, _, hBeta_id, _⟩ := hTrim
  obtain ⟨_, _, hCh_ne, hCh_props, _, hCh_aff_full, _, _, _, _, hK0_img,
      _, _, _, _, _, _, hVS0_mem, hVS0_rk_face, _, _, hVS0_full, _⟩ := hFlag
  obtain ⟨_, _, _, _, hC5, _, _, _, hC9⟩ := hSideSpec
  have hCh_aff : ∀ τ ∈ chambers, ∃ g_r : R3 →ᵃ[ℝ] ℝ,
      Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (arrClosedFace planes R_box τ) :=
    fun τ hτ => (hCh_aff_full τ hτ).2.1
  obtain ⟨hLe_refl, hLe_trans, _, hPtSign_real, hMemClosed_iff, hSubClosed_iff, hFaceProps,
      hLt_rank, hPosetBall, hBaryProps, _, hRk3Props, _, _, _, _, hD01, _, hD13, _, hCombManSpec⟩ :=
    id hPoset
  obtain ⟨hAct_iff, hInj_vertOf, hImg_vertOf, hPos_vertOf, _, _, hEveryVert, _,
      hK0_inj, hK0_union, _, _, hTet_iff, _⟩ :=
    hCombManSpec chambers hCh_ne (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
  have hCh_union : (⋃ τ ∈ chambers, arrClosedFace planes R_box τ) = W_core :=
    hK0_union.symm.trans hK0_img
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpen_cube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  
  have hTetDecomp : ∀ t ∈ K₀.tets, ∃ u₀ u₁ u₂ u₃ : Fin K₀.n,
      tetFinset t = {u₀, u₁, u₂, u₃} ∧
      IsArrFlag4 planes R_box chambers (vertOf u₀, vertOf u₁, vertOf u₂, vertOf u₃) := by
    intro t ht
    obtain ⟨_, F, hF_mem, hImg_eq⟩ := (hTet_iff (tetFinset t)).mp (List.mem_map_of_mem ht)
    have hF : IsArrFlag4 planes R_box chambers F := by
      unfold arrFlags at hF_mem
      exact (hMemFilter.mp hF_mem).2
    have h0 : F.1 ∈ (tetFinset t).image vertOf := by dsimp [vertOf]; rw [hImg_eq]; simp
    have h1 : F.2.1 ∈ (tetFinset t).image vertOf := by dsimp [vertOf]; rw [hImg_eq]; simp
    have h2 : F.2.2.1 ∈ (tetFinset t).image vertOf := by dsimp [vertOf]; rw [hImg_eq]; simp
    have h3 : F.2.2.2 ∈ (tetFinset t).image vertOf := by dsimp [vertOf]; rw [hImg_eq]; simp
    obtain ⟨u₀, hu₀_t, hu₀_eq⟩ := Finset.mem_image.mp h0
    obtain ⟨u₁, hu₁_t, hu₁_eq⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂_t, hu₂_eq⟩ := Finset.mem_image.mp h2
    obtain ⟨u₃, hu₃_t, hu₃_eq⟩ := Finset.mem_image.mp h3
    refine ⟨u₀, u₁, u₂, u₃, ?_, by rwa [hu₀_eq, hu₁_eq, hu₂_eq, hu₃_eq]⟩
    ext x
    constructor
    · intro hx
      have hfx : vertOf x ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
        rw [← hImg_eq]; exact Finset.mem_image_of_mem (arrVertOf planes R_box chambers) hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfx ⊢
      rcases hfx with h | h | h | h
      · left; exact hInj_vertOf (h.trans hu₀_eq.symm)
      · right; left; exact hInj_vertOf (h.trans hu₁_eq.symm)
      · right; right; left; exact hInj_vertOf (h.trans hu₂_eq.symm)
      · right; right; right; exact hInj_vertOf (h.trans hu₃_eq.symm)
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hFlagToTet : ∀ u₀ u₁ u₂ u₃ : Fin K₀.n,
      IsArrFlag4 planes R_box chambers (vertOf u₀, vertOf u₁, vertOf u₂, vertOf u₃) →
      ∃ t ∈ K₀.tets, tetFinset t = {u₀, u₁, u₂, u₃} := by
    intro u₀ u₁ u₂ u₃ hF
    obtain ⟨_, _, _, _, hr0, hr1, hr2, hr3, _, _, _⟩ := id hF
    dsimp only at hr0 hr1 hr2 hr3
    have hne01 : u₀ ≠ u₁ := by intro h; rw [h] at hr0; omega
    have hne02 : u₀ ≠ u₂ := by intro h; rw [h] at hr0; omega
    have hne03 : u₀ ≠ u₃ := by intro h; rw [h] at hr0; omega
    have hne12 : u₁ ≠ u₂ := by intro h; rw [h] at hr1; omega
    have hne13 : u₁ ≠ u₃ := by intro h; rw [h] at hr1; omega
    have hne23 : u₂ ≠ u₃ := by intro h; rw [h] at hr2; omega
    let s : Finset (Fin K₀.n) := {u₀, u₁, u₂, u₃}
    have hcard4 : s.card = 4 := by
      dsimp [s]
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]),
          Finset.card_singleton]
    have hF_mem : (vertOf u₀, vertOf u₁, vertOf u₂, vertOf u₃) ∈ arrFlags planes R_box chambers := by
      unfold arrFlags
      exact hMemFilter.mpr ⟨Finset.mem_univ _, hF⟩
    have hs_img : s.image (arrVertOf planes R_box chambers) =
        {vertOf u₀, vertOf u₁, vertOf u₂, vertOf u₃} := by
      dsimp [s, vertOf]; simp
    have hs_map : s ∈ K₀.tets.map tetFinset :=
      (hTet_iff s).mpr ⟨hcard4, _, hF_mem, hs_img⟩
    obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hs_map
    exact ⟨t, ht, hEq⟩
  have hSidePair : ∀ t ∈ K₀.tets, ∀ a b : Fin K₀.n,
      a ∈ tetFinset t → b ∈ tetFinset t → a ∈ V_S₀ → b ∉ V_S₀ →
      sideOfSimp ({a, b} : Finset (Fin K₀.n)) = sideOfSimp (tetFinset t) := by
    intro t ht a b ha_t hb_t ha_S hb_nS
    have hs1_sub : ({a, b} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hs1_sd : ({a, b} : Finset (Fin K₀.n)) ∈ sdVertFinset K₀ := by
      unfold sdVertFinset
      exact hMemFilter.mpr ⟨Finset.mem_univ _, ⟨a, by simp⟩, t, ht, hs1_sub⟩
    have hs2_sd : tetFinset t ∈ sdVertFinset K₀ := by
      unfold sdVertFinset
      exact hMemFilter.mpr ⟨Finset.mem_univ _, ⟨a, ha_t⟩, t, ht, Finset.Subset.rfl⟩
    exact hC5 _ hs1_sd _ hs2_sd hs1_sub
      ⟨a, Finset.mem_inter.mpr ⟨by simp, ha_S⟩⟩ (fun hsub => hb_nS (hsub (by simp)))
  have hRk3_not_VS0 : ∀ u₃ : Fin K₀.n, arrRank planes (vertOf u₃) = 3 → u₃ ∉ V_S₀ := by
    intro u₃ hr3 hu₃_S
    have := (hVS0_rk_face u₃ hu₃_S).1
    dsimp [vertOf] at hr3
    omega
  
  have hCoverToConn : ∀ (chSet : Finset (ArrSign planes.length)) (σ_w : ArrSign planes.length),
      chSet ⊆ chambers →
      σ_w ∈ arrRealizable planes R_box →
      arrRank planes σ_w = 1 →
      HasLocalChamberCover chSet σ_w →
      IsChamberGraphConn chSet σ_w := by
    intro chSet σ_w hch_sub hσw_real hrk_σw hCover a ha b hb _ha_le _hb_le
    obtain ⟨U, hU_cube, hU_pre, hU_ge, hU_ne, hU_cov, hU_meet⟩ := hCover
    let R_step : ArrSign planes.length → ArrSign planes.length → Prop := fun x y =>
      x ∈ chSet ∧ y ∈ chSet ∧
      ∃ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₂ = 2 ∧ arrSignLe σ_w τ₂ ∧ arrSignLe τ₂ x ∧ arrSignLe τ₂ y
    let S_reach := @Finset.filter _ (fun x => Relation.ReflTransGen R_step a x) (Classical.decPred _) chSet
    let S_unreach := @Finset.filter _ (fun x => ¬ Relation.ReflTransGen R_step a x) (Classical.decPred _) chSet
    let A_cl : Set R3 := ⋃ x ∈ S_reach, arrClosedFace planes R_box x
    let B_cl : Set R3 := ⋃ z ∈ S_unreach, arrClosedFace planes R_box z
    have hClosed_face : ∀ τ ∈ chSet, IsClosed (arrClosedFace planes R_box τ) := fun τ hτ =>
      (hFaceProps τ (hCh_props τ (hch_sub hτ)).1).2.1.isClosed
    have hClosed_A : IsClosed A_cl :=
      S_reach.finite_toSet.isClosed_biUnion fun x hx =>
        hClosed_face x (hMemFilter.mp hx).1
    have hClosed_B : IsClosed B_cl :=
      S_unreach.finite_toSet.isClosed_biUnion fun z hz =>
        hClosed_face z (hMemFilter.mp hz).1
    have hU_AB : U ⊆ A_cl ∪ B_cl := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (hU_cov hy) with ⟨τ₃, hτ₃, hy_cl⟩
      by_cases hreach : Relation.ReflTransGen R_step a τ₃
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨τ₃, hMemFilter.mpr ⟨hτ₃, hreach⟩, hy_cl⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨τ₃, hMemFilter.mpr ⟨hτ₃, hreach⟩, hy_cl⟩)
    have hDisj_AB : U ∩ (A_cl ∩ B_cl) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hyU, hyA, hyB⟩
      rcases Set.mem_iUnion₂.mp hyA with ⟨x, hx_mem, hy_x⟩
      rcases Set.mem_iUnion₂.mp hyB with ⟨z, hz_mem, hy_z⟩
      obtain ⟨hx_ch, hx_reach⟩ := hMemFilter.mp hx_mem
      obtain ⟨hz_ch, hz_unreach⟩ := hMemFilter.mp hz_mem
      have hxz_ne : x ≠ z := fun hEq => hz_unreach (hEq ▸ hx_reach)
      obtain ⟨hx_real, hrk_x, _⟩ := hCh_props x (hch_sub hx_ch)
      obtain ⟨hz_real, hrk_z, _⟩ := hCh_props z (hch_sub hz_ch)
      have hy_cube : y ∈ closedCube3 R_box := hU_cube hyU
      let μ := arrPtSign planes y
      have hμ_real : μ ∈ arrRealizable planes R_box := (hPtSign_real y hy_cube).1
      have hle_μx : arrSignLe μ x := (hMemClosed_iff x hx_real y hy_cube).mp hy_x
      have hle_μz : arrSignLe μ z := (hMemClosed_iff z hz_real y hy_cube).mp hy_z
      have hlt_σw_μ : arrSignLt σ_w μ := ⟨hU_ge y hyU, Ne.symm (hU_ne y hyU)⟩
      have hrk_gt1 : 1 < arrRank planes μ := by
        rw [← hrk_σw]
        exact hLt_rank σ_w hσw_real μ hμ_real hlt_σw_μ
      have hrk_lt3 : arrRank planes μ < 3 := by
        by_cases hμx : μ = x
        · have hμz : μ ≠ z := hμx ▸ hxz_ne
          rw [← hrk_z]
          exact hLt_rank μ hμ_real z hz_real ⟨hle_μz, hμz⟩
        · rw [← hrk_x]
          exact hLt_rank μ hμ_real x hx_real ⟨hle_μx, hμx⟩
      have hrk_μ2 : arrRank planes μ = 2 := by omega
      have hstep : R_step x z :=
        ⟨hx_ch, hz_ch, μ, hμ_real, hrk_μ2, hU_ge y hyU, hle_μx, hle_μz⟩
      exact hz_unreach (Relation.ReflTransGen.tail hx_reach hstep)
    have hSub_or :=
      isPreconnected_iff_subset_of_disjoint_closed.mp hU_pre A_cl B_cl hClosed_A hClosed_B hU_AB hDisj_AB
    have ha_reach : a ∈ S_reach := hMemFilter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
    obtain ⟨ya, hyaU, hya_a⟩ := hU_meet a ha
    have hya_A : ya ∈ A_cl := Set.mem_iUnion₂.mpr ⟨a, ha_reach, hya_a⟩
    have hU_sub_A : U ⊆ A_cl := by
      rcases hSub_or with hA | hB
      · exact hA
      · exfalso
        exact Set.eq_empty_iff_forall_notMem.mp hDisj_AB ya ⟨hyaU, hya_A, hB hyaU⟩
    by_contra hb_not
    have hb_unreach : b ∈ S_unreach := hMemFilter.mpr ⟨hb, hb_not⟩
    obtain ⟨yb, hybU, hyb_b⟩ := hU_meet b hb
    have hyb_B : yb ∈ B_cl := Set.mem_iUnion₂.mpr ⟨b, hb_unreach, hyb_b⟩
    exact Set.eq_empty_iff_forall_notMem.mp hDisj_AB yb ⟨hybU, hU_sub_A hybU, hyb_B⟩
  
  have hPart_s3 : ∀ σ_w : ArrSign planes.length,
      σ_w ∈ arrRealizable planes R_box →
      arrRank planes σ_w = 1 →
      arrBary planes R_box σ_w ∈ interior W_core →
      HasLocalChamberCover (incChambers σ_w) σ_w := by
    intro σ_w hσw_real hrk_σw hp₁_int
    let crossR3_loc : R3 → R3 → R3 := fun u v =>
      BraidClosure.mkR3
        (u 1 * v 2 - u 2 * v 1)
        (u 2 * v 0 - u 0 * v 2)
        (u 0 * v 1 - u 1 * v 0)
    let p₁ := arrBary planes R_box σ_w
    have hp₁_rel : p₁ ∈ arrRelInt planes R_box σ_w := (hBaryProps σ_w hσw_real).2.2.1
    obtain ⟨r_int, hr_int_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior p₁ hp₁_int
    obtain ⟨ε_p, hε_p_pos, hBall_poset, _⟩ := hPosetBall σ_w hσw_real p₁ hp₁_rel
    let δ₁ := min ε_p r_int
    have hδ₁_pos : 0 < δ₁ := lt_min hε_p_pos hr_int_pos
    let B₁ := Metric.ball p₁ δ₁
    have hB₁_sub_int : B₁ ⊆ interior W_core :=
      Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hBall_int
    have hB₁_sub_W : B₁ ⊆ W_core := Set.Subset.trans hB₁_sub_int interior_subset
    have hB₁_sub_cube : B₁ ⊆ closedCube3 R_box :=
      fun y hy i => le_of_lt (hW_box (hB₁_sub_W hy) i)
    have hdw_ex : ∃ d_w : R3, d_w ∈ arrDirSubmod planes σ_w ∧ d_w ≠ 0 ∧
        ∀ u ∈ arrDirSubmod planes σ_w, ∃ s : ℝ, u = s • d_w := by
      obtain ⟨v, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hrk_σw
      refine ⟨v.1, v.2, fun h0 => hv_ne (Subtype.ext h0), fun u hu => ?_⟩
      obtain ⟨c_s, hc_s⟩ := hv_span ⟨u, hu⟩
      exact ⟨c_s, (congrArg Subtype.val hc_s).symm⟩
    obtain ⟨d_w, hdw_mem, hdw_ne, hdw_span⟩ := hdw_ex
    let L_w : Set R3 := {q : R3 | ∃ s : ℝ, q = p₁ + s • d_w}
    let U₁ : Set R3 := B₁ \ L_w
    have hPre_U₁ : IsPreconnected U₁ := by
      rw [isPreconnected_iff_subset_of_disjoint_closed]
      intro C₁ C₂ hC₁ hC₂ hU_cov hU_disj
      by_contra hNot
      obtain ⟨hNot1, hNot2⟩ := not_or.mp hNot
      obtain ⟨x, hxU, hxnotC₁⟩ := Set.not_subset.mp hNot1
      obtain ⟨y, hyU, hynotC₂⟩ := Set.not_subset.mp hNot2
      let segFn : ℝ → R3 := fun θ => (1 - θ) • x + θ • y
      have hCont_seg : ∀ a b : R3, Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) := fun a b =>
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hSeg_B₁ : ∀ {a b : R3}, a ∈ B₁ → b ∈ B₁ → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (1 - θ) • a + θ • b ∈ B₁ := fun ha hb θ hθ =>
        (convex_ball p₁ δ₁) ha hb (by linarith [hθ.2]) hθ.1 (by ring)
      by_cases hHit : ∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, segFn θ₀ ∈ L_w
      · obtain ⟨θ₀, hθ₀, s₀, hm_eq⟩ := hHit
        let m := segFn θ₀
        have hm_B₁ : m ∈ B₁ := hSeg_B₁ hxU.1 hyU.1 θ₀ hθ₀
        have hθ₀_ne0 : θ₀ ≠ 0 := by
          intro h0
          apply hxU.2
          have : m = x := by dsimp [m, segFn]; rw [h0]; simp
          exact ⟨s₀, this.symm.trans hm_eq⟩
        let u := x - m
        let v_perp := crossR3_loc u d_w
        have hBac : ∀ i : Fin 3,
            (d_w 0 ^ 2 + d_w 1 ^ 2 + d_w 2 ^ 2) * u i -
              (u 0 * d_w 0 + u 1 * d_w 1 + u 2 * d_w 2) * d_w i =
              (crossR3_loc d_w v_perp) i := by
          intro i
          fin_cases i <;> simp [crossR3_loc, BraidClosure.mkR3, v_perp] <;> ring
        have hv_ne : v_perp ≠ 0 := by
          intro hv0
          have hdw_pos : 0 < ‖d_w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdw_ne)
          have hdw_sq : ‖d_w‖ ^ 2 = d_w 0 ^ 2 + d_w 1 ^ 2 + d_w 2 ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            simp [Real.norm_eq_abs, sq_abs]
          let D_sq : ℝ := d_w 0 ^ 2 + d_w 1 ^ 2 + d_w 2 ^ 2
          have hD_pos : 0 < D_sq := by dsimp [D_sq]; linarith [hdw_pos, hdw_sq]
          have hD_ne : D_sq ≠ 0 := ne_of_gt hD_pos
          let c_lin : ℝ := (u 0 * d_w 0 + u 1 * d_w 1 + u 2 * d_w 2) / D_sq
          have hu_eq : u = c_lin • d_w := by
            ext i
            have hi := hBac i
            have hcr0 : (crossR3_loc d_w v_perp) i = 0 := by
              rw [hv0]; fin_cases i <;> simp [crossR3_loc, BraidClosure.mkR3]
            rw [hcr0] at hi
            change D_sq * u i - (u 0 * d_w 0 + u 1 * d_w 1 + u 2 * d_w 2) * d_w i = 0 at hi
            change u i = c_lin * d_w i
            dsimp only [c_lin]
            field_simp [hD_ne]
            linarith
          apply hxU.2
          refine ⟨s₀ + c_lin, ?_⟩
          calc x = m + u := by dsimp [u]; abel
            _ = (p₁ + s₀ • d_w) + c_lin • d_w := by dsimp only [m]; rw [hm_eq, hu_eq]
            _ = p₁ + (s₀ + c_lin) • d_w := by module
        have hOrth_u : inner ℝ v_perp (x - m) = 0 := by
          change inner ℝ v_perp u = 0
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [v_perp, crossR3_loc, BraidClosure.mkR3]
          ring
        have hOrth_dw : inner ℝ v_perp d_w = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [v_perp, crossR3_loc, BraidClosure.mkR3]
          ring
        have hOrth_ym : inner ℝ v_perp (y - m) = 0 := by
          have hcomb : (1 - θ₀) • (x - m) + θ₀ • (y - m) = 0 := by
            dsimp [m, segFn]; module
          have h0 : inner ℝ v_perp ((1 - θ₀) • (x - m) + θ₀ • (y - m)) = 0 := by
            rw [hcomb, inner_zero_right]
          rw [inner_add_right, inner_smul_right, inner_smul_right, hOrth_u, mul_zero, zero_add,
            mul_eq_zero] at h0
          exact h0.resolve_left hθ₀_ne0
        obtain ⟨r_m, hr_m_pos, hBall_m⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball m hm_B₁
        have hv_norm_pos : 0 < ‖v_perp‖ := norm_pos_iff.mpr hv_ne
        have hv_inner_pos : 0 < inner ℝ v_perp v_perp := real_inner_self_pos.mpr hv_ne
        let η_det := r_m / (2 * ‖v_perp‖)
        have hη_det_pos : 0 < η_det := div_pos hr_m_pos (by linarith)
        let z_star := m + η_det • v_perp
        have hz_B₁ : z_star ∈ B₁ := by
          apply hBall_m
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : z_star - m = η_det • v_perp := by dsimp [z_star]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hη_det_pos)]
          have : η_det * ‖v_perp‖ = r_m / 2 := by
            dsimp [η_det]; field_simp [ne_of_gt hv_norm_pos]
          linarith
        have hLeg : ∀ a ∈ U₁, inner ℝ v_perp (a - m) = 0 →
            ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) • a + τ • z_star ∈ U₁ := by
          intro a haU ha_orth τ hτ
          refine ⟨hSeg_B₁ haU.1 hz_B₁ τ hτ, ?_⟩
          rintro ⟨s, hs⟩
          by_cases hτ0 : τ = 0
          · apply haU.2
            refine ⟨s, ?_⟩
            simpa [hτ0] using hs
          · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
            let q := (1 - τ) • a + τ • z_star
            have hq1 : q - m = (1 - τ) • (a - m) + (τ * η_det) • v_perp := by
              dsimp [q, z_star]; module
            have hq2 : q - m = (s - s₀) • d_w := by
              dsimp only [q, m]
              rw [hs, hm_eq]; module
            have hi1 : 0 < inner ℝ v_perp (q - m) := by
              rw [hq1, inner_add_right, inner_smul_right, inner_smul_right, ha_orth,
                mul_zero, zero_add]
              exact mul_pos (mul_pos hτ_pos hη_det_pos) hv_inner_pos
            have hi2 : inner ℝ v_perp (q - m) = 0 := by
              rw [hq2, inner_smul_right, hOrth_dw, mul_zero]
            linarith
        let S₁ := (fun τ : ℝ => (1 - τ) • x + τ • z_star) '' Set.Icc (0 : ℝ) 1
        let S₂ := (fun τ : ℝ => (1 - τ) • y + τ • z_star) '' Set.Icc (0 : ℝ) 1
        have hPre_S₁ : IsPreconnected S₁ :=
          isPreconnected_Icc.image _ (hCont_seg x z_star).continuousOn
        have hPre_S₂ : IsPreconnected S₂ :=
          isPreconnected_Icc.image _ (hCont_seg y z_star).continuousOn
        have hz_S₁ : z_star ∈ S₁ := ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
        have hz_S₂ : z_star ∈ S₂ := ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
        have hPre_U : IsPreconnected (S₁ ∪ S₂) := hPre_S₁.union z_star hz_S₁ hz_S₂ hPre_S₂
        have hSub_U₁ : S₁ ∪ S₂ ⊆ U₁ := by
          rintro q (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
          · exact hLeg x hxU hOrth_u τ hτ
          · exact hLeg y hyU hOrth_ym τ hτ
        have hx_mem : x ∈ S₁ ∪ S₂ := Or.inl ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
        have hy_mem : y ∈ S₁ ∪ S₂ := Or.inr ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
        have hDisj_sub : (S₁ ∪ S₂) ∩ (C₁ ∩ C₂) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            Set.eq_empty_iff_forall_notMem.mp hU_disj q ⟨hSub_U₁ hq.1, hq.2⟩
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_U C₁ C₂ hC₁ hC₂
            (Set.Subset.trans hSub_U₁ hU_cov) hDisj_sub with h1 | h2
        · exact hxnotC₁ (h1 hx_mem)
        · exact hynotC₂ (h2 hy_mem)
      · have hHit' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, segFn θ ∉ L_w :=
          fun θ hθ hmem => hHit ⟨θ, hθ, hmem⟩
        let S_xy := segFn '' Set.Icc (0 : ℝ) 1
        have hPre_xy : IsPreconnected S_xy :=
          isPreconnected_Icc.image _ (hCont_seg x y).continuousOn
        have hSub_U₁ : S_xy ⊆ U₁ := by
          rintro q ⟨θ, hθ, rfl⟩
          exact ⟨hSeg_B₁ hxU.1 hyU.1 θ hθ, hHit' θ hθ⟩
        have hx_mem : x ∈ S_xy := ⟨0, ⟨by norm_num, by norm_num⟩, by simp [segFn]⟩
        have hy_mem : y ∈ S_xy := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [segFn]⟩
        have hDisj_sub : S_xy ∩ (C₁ ∩ C₂) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            Set.eq_empty_iff_forall_notMem.mp hU_disj q ⟨hSub_U₁ hq.1, hq.2⟩
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_xy C₁ C₂ hC₁ hC₂
            (Set.Subset.trans hSub_U₁ hU_cov) hDisj_sub with h1 | h2
        · exact hxnotC₁ (h1 hx_mem)
        · exact hynotC₂ (h2 hy_mem)
    have hGe_σw : ∀ y ∈ U₁, arrSignLe σ_w (arrPtSign planes y) := fun y hy =>
      hBall_poset y ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hB₁_sub_cube hy.1⟩
    have hPtSign_eq1 : ∀ x : R3, ∀ i : Fin planes.length,
        arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i
      dsimp [arrPtSign]
      split_ifs with hlt heq
      · simp [ne_of_lt hlt]
      · simp [heq]
      · simp [heq]
    have hNe_σw : ∀ y ∈ U₁, arrPtSign planes y ≠ σ_w := by
      intro y hy hEq
      apply hy.2
      have hsub_dir : y - p₁ ∈ arrDirSubmod planes σ_w := by
        intro i hi
        have hy_i : arrPtSign planes y i = 1 := by rw [hEq, hi]
        have hp_i : arrPtSign planes p₁ i = 1 := by rw [hp₁_rel.2, hi]
        rw [inner_sub_right, (hPtSign_eq1 y i).mp hy_i, (hPtSign_eq1 p₁ i).mp hp_i, sub_self]
      obtain ⟨s, hs⟩ := hdw_span (y - p₁) hsub_dir
      exact ⟨s, by rw [← hs]; abel⟩
    have hCov_U₁ : U₁ ⊆ ⋃ τ₃ ∈ incChambers σ_w, arrClosedFace planes R_box τ₃ := by
      intro y hy
      have hy_W : y ∈ W_core := hB₁_sub_W hy.1
      rw [← hCh_union] at hy_W
      rcases Set.mem_iUnion₂.mp hy_W with ⟨τ₃, hτ₃_ch, hy_cl⟩
      have hτ₃_real : τ₃ ∈ arrRealizable planes R_box := (hCh_props τ₃ hτ₃_ch).1
      have hle_y_τ₃ : arrSignLe (arrPtSign planes y) τ₃ :=
        (hMemClosed_iff τ₃ hτ₃_real y (hB₁_sub_cube hy.1)).mp hy_cl
      have hτ₃_inc : τ₃ ∈ incChambers σ_w := by
        dsimp only [incChambers]
        exact hMemFilter.mpr ⟨hτ₃_ch, hLe_trans σ_w (arrPtSign planes y) τ₃ (hGe_σw y hy) hle_y_τ₃⟩
      exact Set.mem_iUnion₂.mpr ⟨τ₃, hτ₃_inc, hy_cl⟩
    have hEx_i0 : ∃ i₀ : Fin planes.length, σ_w i₀ = 1 := by
      by_contra hNo_ex
      have hNo : ∀ i : Fin planes.length, σ_w i ≠ 1 := forall_not_of_not_exists hNo_ex
      have hTop : arrDirSubmod planes σ_w = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro i hi
        exact absurd hi (hNo i)
      have h3 : arrRank planes σ_w = 3 := by
        unfold arrRank
        rw [hTop, finrank_top, finrank_euclideanSpace_fin]
      omega
    obtain ⟨i₀, hi₀⟩ := hEx_i0
    have hMeet_U₁ : ∀ τ₃ ∈ incChambers σ_w,
        (U₁ ∩ arrClosedFace planes R_box τ₃).Nonempty := by
      intro τ₃ hτ₃_inc
      dsimp only [incChambers] at hτ₃_inc
      obtain ⟨hτ₃_ch, hle_τ₃⟩ := hMemFilter.mp hτ₃_inc
      obtain ⟨hτ₃_real, hrk3, _⟩ := hCh_props τ₃ hτ₃_ch
      have hp₁_cl_σw : p₁ ∈ arrClosedFace planes R_box σ_w := by
        rw [(hBaryProps σ_w hσw_real).2.2.2]
        exact subset_closure hp₁_rel
      have hp₁_cl_τ₃ : p₁ ∈ closure (arrRelInt planes R_box τ₃) := by
        rw [← (hBaryProps τ₃ hτ₃_real).2.2.2]
        exact (hSubClosed_iff σ_w hσw_real τ₃ hτ₃_real).mpr hle_τ₃ hp₁_cl_σw
      obtain ⟨q, hq_B₁, hq_rel⟩ :=
        mem_closure_iff.mp hp₁_cl_τ₃ B₁ Metric.isOpen_ball (Metric.mem_ball_self hδ₁_pos)
      have hq_not_Lw : q ∉ L_w := by
        rintro ⟨s, rfl⟩
        have hp_eq : inner ℝ (planes[i₀.val]'i₀.isLt).1 p₁ = (planes[i₀.val]'i₀.isLt).2 :=
          (hPtSign_eq1 p₁ i₀).mp (by rw [hp₁_rel.2, hi₀])
        have hd_eq : inner ℝ (planes[i₀.val]'i₀.isLt).1 d_w = 0 := hdw_mem i₀ hi₀
        have hq_eq : inner ℝ (planes[i₀.val]'i₀.isLt).1 (p₁ + s • d_w) = (planes[i₀.val]'i₀.isLt).2 := by
          rw [inner_add_right, inner_smul_right, hp_eq, hd_eq, mul_zero, add_zero]
        have hq_i0 : arrPtSign planes (p₁ + s • d_w) i₀ = 1 := (hPtSign_eq1 _ i₀).mpr hq_eq
        rw [hq_rel.2] at hq_i0
        exact (hRk3Props τ₃ hτ₃_real hrk3).1 i₀ hq_i0
      have hq_cl : q ∈ arrClosedFace planes R_box τ₃ := by
        rw [(hBaryProps τ₃ hτ₃_real).2.2.2]
        exact subset_closure hq_rel
      exact ⟨q, ⟨hq_B₁, hq_not_Lw⟩, hq_cl⟩
    exact ⟨U₁, hB₁_sub_cube.trans' Set.sdiff_subset, hPre_U₁, hGe_σw, hNe_σw, hCov_U₁, hMeet_U₁⟩
  
  have hPart_s4 : ∀ σ_w : ArrSign planes.length,
      σ_w ∈ arrRealizable planes R_box →
      arrRank planes σ_w = 1 →
      (∃ τ₃_0 ∈ chambers, arrSignLe σ_w τ₃_0) →
      (plTorusDist (Φ_col (arrBary planes R_box σ_w)) = r₁ ∨
       plTorusDist (Φ_col (arrBary planes R_box σ_w)) = r₂) →
      HasLocalChamberCover (incChambers σ_w) σ_w := by
    intro σ_w hσw_real hrk_σw hEx_τ3 hBdry_r
    let p₁ := arrBary planes R_box σ_w
    let u₁ := Φ_col p₁
    have hp₁_rel : p₁ ∈ arrRelInt planes R_box σ_w := (hBaryProps σ_w hσw_real).2.2.1
    have hp₁_cl_σw : p₁ ∈ arrClosedFace planes R_box σ_w := by
      rw [(hBaryProps σ_w hσw_real).2.2.2]; exact subset_closure hp₁_rel
    obtain ⟨τ₃_0, hτ₃_0_ch, hle_0⟩ := hEx_τ3
    have hτ₃_0_real : τ₃_0 ∈ arrRealizable planes R_box := (hCh_props τ₃_0 hτ₃_0_ch).1
    have hFace_sub_τ30 : arrClosedFace planes R_box σ_w ⊆ arrClosedFace planes R_box τ₃_0 :=
      (hSubClosed_iff σ_w hσw_real τ₃_0 hτ₃_0_real).mpr hle_0
    have hFace_sub_W : arrClosedFace planes R_box σ_w ⊆ W_core :=
      Set.Subset.trans hFace_sub_τ30 (hCh_props τ₃_0 hτ₃_0_ch).2.2
    have hp₁_W : p₁ ∈ W_core := hFace_sub_W hp₁_cl_σw
    obtain ⟨r_cube, hr_cube_pos, hBall_cube⟩ :=
      Metric.isOpen_iff.mp hOpen_cube p₁ (hW_box hp₁_W)
    obtain ⟨r_poset, hr_poset_pos, hBall_poset, _⟩ := hPosetBall σ_w hσw_real p₁ hp₁_rel
    let ε_poset := min r_poset r_cube
    have hε_poset_pos : 0 < ε_poset := lt_min hr_poset_pos hr_cube_pos
    have hBall_sub_cube : Metric.ball p₁ ε_poset ⊆ closedCube3 R_box :=
      fun y hy i => le_of_lt (hBall_cube (Metric.ball_subset_ball (min_le_right _ _) hy) i)
    have hBall_ge_σw : ∀ y ∈ Metric.ball p₁ ε_poset, arrSignLe σ_w (arrPtSign planes y) :=
      fun y hy => hBall_poset y ⟨Metric.ball_subset_ball (min_le_left _ _) hy, hBall_sub_cube hy⟩
    have hDisj_int_σw : Disjoint (interior W_core) (arrClosedFace planes R_box σ_w) := by
      obtain ⟨g_r, hg_r⟩ := hCh_aff τ₃_0 hτ₃_0_ch
      have hg_on_σw : ∀ y ∈ arrClosedFace planes R_box σ_w, plTorusDist (Φ_col y) = g_r y :=
        fun y hy => hg_r (hFace_sub_τ30 hy)
      obtain ⟨ν_a, ν_b, hν_ne, hV0_eq⟩ := Finset.card_eq_two.mp (hD01 σ_w hσw_real hrk_σw)
      let q_a := arrRepPt planes R_box ν_a
      let q_b := arrRepPt planes R_box ν_b
      have hFace_hull : arrClosedFace planes R_box σ_w = convexHull ℝ ({q_a, q_b} : Set R3) := by
        rw [(hBaryProps σ_w hσw_real).2.1, hV0_eq]
        simp [q_a, q_b]
      have hqa_cl : q_a ∈ arrClosedFace planes R_box σ_w := by
        rw [hFace_hull]; exact subset_convexHull ℝ {q_a, q_b} (by simp)
      have hqb_cl : q_b ∈ arrClosedFace planes R_box σ_w := by
        rw [hFace_hull]; exact subset_convexHull ℝ {q_a, q_b} (by simp)
      have hqa_W : q_a ∈ W_core := hFace_sub_W hqa_cl
      have hqb_W : q_b ∈ W_core := hFace_sub_W hqb_cl
      have hqa_lo : r₁ ≤ g_r q_a := hg_on_σw q_a hqa_cl ▸ hqa_W.2.1
      have hqa_hi : g_r q_a ≤ r₂ := hg_on_σw q_a hqa_cl ▸ hqa_W.2.2
      have hqb_lo : r₁ ≤ g_r q_b := hg_on_σw q_b hqb_cl ▸ hqb_W.2.1
      have hqb_hi : g_r q_b ≤ r₂ := hg_on_σw q_b hqb_cl ▸ hqb_W.2.2
      have hp₁_line : p₁ = AffineMap.lineMap q_a q_b (1 / 2 : ℝ) := by
        dsimp [p₁]
        unfold arrBary
        dsimp only
        rw [hV0_eq, Finset.card_pair hν_ne, Finset.sum_pair hν_ne, AffineMap.lineMap_apply_module]
        norm_num
        module
      have hgp₁ : g_r p₁ = (1 / 2 : ℝ) * g_r q_a + (1 / 2 : ℝ) * g_r q_b := by
        rw [hp₁_line, g_r.apply_lineMap, AffineMap.lineMap_apply_module]
        dsimp only [smul_eq_mul]
        ring
      have hg_p₁_eq : g_r p₁ = plTorusDist u₁ := (hg_on_σw p₁ hp₁_cl_σw).symm
      let r_star := plTorusDist u₁
      have hqa_eq : g_r q_a = r_star := by
        rcases hBdry_r with hr1 | hr2 <;> linarith
      have hqb_eq : g_r q_b = r_star := by
        rcases hBdry_r with hr1 | hr2 <;> linarith
      have hSub_const : arrClosedFace planes R_box σ_w ⊆ g_r ⁻¹' {r_star} := by
        rw [hFace_hull]
        refine convexHull_min ?_ ((convex_singleton r_star).affine_preimage g_r)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hqa_eq
        · exact hqb_eq
      rw [Set.disjoint_left]
      intro y hy_int hy_cl
      rw [hInt_W] at hy_int
      have hy_r : plTorusDist (Φ_col y) = r_star :=
        (hg_on_σw y hy_cl).trans (hSub_const hy_cl)
      rcases hBdry_r with hr1 | hr2 <;> linarith [hy_int.2.1, hy_int.2.2, hy_r]
    let radialScale : R3 → ℝ → R3 := fun u lam =>
      let M := max (max (|u 0|) (|u 1|)) (3 / 2)
      let c_sc := (2 + lam * (M - 2)) / M
      BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hCont_rad : Continuous (Function.uncurry radialScale) := by
      let M_fn : R3 × ℝ → ℝ := fun p => max (max (|p.1 0|) (|p.1 1|)) (3 / 2)
      have hCont_M : Continuous M_fn :=
        (((hCont_coord 0).comp continuous_fst).abs.max
          ((hCont_coord 1).comp continuous_fst).abs).max continuous_const
      have hM_ne : ∀ p : R3 × ℝ, M_fn p ≠ 0 := fun p => by
        have : (3 / 2 : ℝ) ≤ M_fn p := le_max_right _ _
        linarith
      let c_fn : R3 × ℝ → ℝ := fun p => (2 + p.2 * (M_fn p - 2)) / M_fn p
      have hCont_c : Continuous c_fn :=
        (continuous_const.add (continuous_snd.mul (hCont_M.sub continuous_const))).div
          hCont_M hM_ne
      have h0 : Continuous (fun p : R3 × ℝ => c_fn p * p.1 0) :=
        hCont_c.mul ((hCont_coord 0).comp continuous_fst)
      have h1 : Continuous (fun p : R3 × ℝ => c_fn p * p.1 1) :=
        hCont_c.mul ((hCont_coord 1).comp continuous_fst)
      have h2 : Continuous (fun p : R3 × ℝ => p.2 * p.1 2) :=
        continuous_snd.mul ((hCont_coord 2).comp continuous_fst)
      change Continuous (fun p : R3 × ℝ =>
        BraidClosure.mkR3 (c_fn p * p.1 0) (c_fn p * p.1 1) (p.2 * p.1 2))
      unfold BraidClosure.mkR3
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp [h0, h1, h2]
    have hRad_props : ∀ u ∈ plSolidTorus (1 / 2), ∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        (lam = 1 → radialScale u lam = u) ∧
        plTorusDist (radialScale u lam) = lam * plTorusDist u ∧
        dist (radialScale u lam) u ≤ |lam - 1| := by
      intro u hu lam ⟨hlam_lo, hlam_hi⟩
      have hu_d : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hu
      let M_raw := max (|u 0|) (|u 1|)
      have hM_diff : |M_raw - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu_d
      have hu2_abs : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hu_d
      have hM_ge : 3 / 2 ≤ M_raw := by linarith [(abs_le.mp hM_diff).1]
      have hM_pos : 0 < M_raw := by linarith
      have hM_eq : max M_raw (3 / 2) = M_raw := max_eq_left hM_ge
      let c_sc := (2 + lam * (M_raw - 2)) / M_raw
      have hc_num_pos : 0 < 2 + lam * (M_raw - 2) := by
        have := (abs_le.mp hM_diff).1
        have := (abs_le.mp hM_diff).2
        nlinarith
      have hc_pos : 0 < c_sc := div_pos hc_num_pos hM_pos
      have hrad_eq : radialScale u lam = BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2) := by
        dsimp [radialScale]; rw [hM_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro h1
        rw [hrad_eq]
        have hc1 : c_sc = 1 := by
          dsimp [c_sc]; rw [h1]; field_simp [ne_of_gt hM_pos]; ring
        rw [hc1]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, h1]
      · rw [hrad_eq]
        unfold plTorusDist
        have hc0 : |(BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)) 0| = c_sc * |u 0| := by
          simp [BraidClosure.mkR3, abs_mul, abs_of_pos hc_pos]
        have hc1 : |(BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)) 1| = c_sc * |u 1| := by
          simp [BraidClosure.mkR3, abs_mul, abs_of_pos hc_pos]
        have hc2 : |(BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)) 2| = lam * |u 2| := by
          simp [BraidClosure.mkR3, abs_mul, abs_of_pos (by linarith : 0 < lam)]
        rw [hc0, hc1, hc2, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
        have hcM : c_sc * M_raw = 2 + lam * (M_raw - 2) :=
          div_mul_cancel₀ _ (ne_of_gt hM_pos)
        change max (|c_sc * M_raw - 2|) (lam * |u 2|) = _
        rw [hcM]
        have hsub : 2 + lam * (M_raw - 2) - 2 = lam * (M_raw - 2) := by ring
        rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < lam),
            ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ lam)]
      · rw [dist_eq_norm, hrad_eq]
        have hc_sub : c_sc - 1 = (lam - 1) * (M_raw - 2) / M_raw := by
          dsimp [c_sc]; field_simp [ne_of_gt hM_pos]; ring
        have hcoord_bd : ∀ t : ℝ, |t| ≤ M_raw → |c_sc * t - t| ≤ (1 / 2 : ℝ) * |lam - 1| := by
          intro t ht_le
          have hdiv_le : |t| / M_raw ≤ 1 := (div_le_one hM_pos).mpr ht_le
          have hrew : c_sc * t - t = (lam - 1) * (M_raw - 2) * (t / M_raw) := by
            calc c_sc * t - t
                = (c_sc - 1) * t := by ring
              _ = ((lam - 1) * (M_raw - 2) / M_raw) * t := by rw [hc_sub]
              _ = (lam - 1) * (M_raw - 2) * (t / M_raw) := by ring
          rw [hrew, abs_mul, abs_mul, abs_div, abs_of_pos hM_pos]
          calc |lam - 1| * |M_raw - 2| * (|t| / M_raw)
              ≤ |lam - 1| * |M_raw - 2| * 1 :=
                mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ ≤ (1 / 2 : ℝ) * |lam - 1| := by nlinarith [abs_nonneg (lam - 1)]
        have h0_bd : |c_sc * u 0 - u 0| ≤ (1 / 2 : ℝ) * |lam - 1| := hcoord_bd (u 0) (le_max_left _ _)
        have h1_bd : |c_sc * u 1 - u 1| ≤ (1 / 2 : ℝ) * |lam - 1| := hcoord_bd (u 1) (le_max_right _ _)
        have h2_bd : |lam * u 2 - u 2| ≤ (1 / 2 : ℝ) * |lam - 1| := by
          have hrew : lam * u 2 - u 2 = (lam - 1) * u 2 := by ring
          rw [hrew, abs_mul]
          nlinarith [abs_nonneg (lam - 1)]
        have hnsq : ‖BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2) - u‖ ^ 2 =
            |c_sc * u 0 - u 0| ^ 2 + |c_sc * u 1 - u 1| ^ 2 + |lam * u 2 - u 2| ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp [BraidClosure.mkR3, Real.norm_eq_abs]
        have h0_pos : 0 ≤ |c_sc * u 0 - u 0| := abs_nonneg _
        have h1_pos : 0 ≤ |c_sc * u 1 - u 1| := abs_nonneg _
        have h2_pos : 0 ≤ |lam * u 2 - u 2| := abs_nonneg _
        have hn_pos : 0 ≤ ‖BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2) - u‖ :=
          norm_nonneg _
        have hl_pos : 0 ≤ |lam - 1| := abs_nonneg _
        nlinarith
    have hCompactShell : ∀ a b : ℝ, 0 ≤ b → IsCompact (plTorusShell a b) := by
      intro a b hb
      let B := 2 + b
      have hClosedCube : IsClosed (closedCube3 B) := by
        have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      have hCompCube : IsCompact (closedCube3 B) := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosedCube ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hB0 : 0 ≤ B := by dsimp [B]; linarith
        have hnsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
        rw [Fin.sum_univ_three] at hnsq
        simp only [Real.norm_eq_abs] at hnsq
        have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
        have ha0 := abs_nonneg (x 0); have ha1 := abs_nonneg (x 1); have ha2 := abs_nonneg (x 2)
        have hn0 := norm_nonneg x
        nlinarith
      have hClosedShell : IsClosed (plTorusShell a b) :=
        (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
      refine IsCompact.of_isClosed_subset hCompCube hClosedShell ?_
      intro x hx i
      have hd : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ b := hx.2
      have h1 : |max (|x 0|) (|x 1|) - 2| ≤ b := le_trans (le_max_left _ _) hd
      have h2 : |x 2| ≤ b := le_trans (le_max_right _ _) hd
      have hm : max (|x 0|) (|x 1|) ≤ B := by dsimp [B]; linarith [(abs_le.mp h1).2]
      fin_cases i
      · exact le_trans (le_max_left _ _) hm
      · exact le_trans (le_max_right _ _) hm
      · dsimp [B]; linarith
    have hUnifiedSweep :
        ∀ (r_lo r_hi d_sign : ℝ) (β : R3 → R3),
          1 / 4 ≤ r_lo →
          r_lo < plTorusDist u₁ →
          plTorusDist u₁ < r_hi →
          r_hi ≤ 1 / 2 →
          HasOrientedPAOn σ_ori (plTorusShell r_lo r_hi) β →
          Set.InjOn β (plTorusShell r_lo r_hi) →
          Set.MapsTo β (plTorusShell r_lo r_hi) (V_out \ O_sub) →
          (∀ v ∈ plTorusShell r_lo r_hi, Φ_col (β v) = v) →
          β u₁ = p₁ →
          |d_sign| = 1 →
          (∀ η : ℝ, 0 < η → η ≤ (r₂ - r₁) / 2 →
            r₁ < (1 + d_sign * η) * plTorusDist u₁ ∧
            (1 + d_sign * η) * plTorusDist u₁ < r₂) →
          HasLocalChamberCover (incChambers σ_w) σ_w := by
      intro r_lo r_hi d_sign β hr_lo hu₁_gt hu₁_lt hr_hi
        hOri_β hInj_β hMaps_β hInv_β hβ_u₁ hdsign_abs hTarget_in
      have hPA_β : IsPiecewiseAffineMapOn (plTorusShell r_lo r_hi) β := by
        rcases hOri_β with ⟨hCont, cells, hPart, hAff⟩
        exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩
      let O_sh : Set R3 := {v : R3 | r_lo < plTorusDist v ∧ plTorusDist v < r_hi}
      have hOpen_Osh : IsOpen O_sh :=
        (isOpen_lt continuous_const hCont_dist).inter (isOpen_lt hCont_dist continuous_const)
      have hOsh_sub_shell : O_sh ⊆ plTorusShell r_lo r_hi :=
        fun v hv => ⟨le_of_lt hv.1, le_of_lt hv.2⟩
      have hOsh_sub_int : O_sh ⊆ interior (plTorusShell r_lo r_hi) :=
        interior_maximal hOsh_sub_shell hOpen_Osh
      have hShell_sub_half : plTorusShell r_lo r_hi ⊆ plSolidTorus (1 / 2) :=
        fun v hv => le_trans hv.2 hr_hi
      have hu₁_Osh : u₁ ∈ O_sh := ⟨hu₁_gt, hu₁_lt⟩
      have hu₁_shell : u₁ ∈ plTorusShell r_lo r_hi := hOsh_sub_shell hu₁_Osh
      obtain ⟨r_os, hr_os_pos, hBall_Osh⟩ := Metric.isOpen_iff.mp hOpen_Osh u₁ hu₁_Osh
      obtain ⟨r_cb, hr_cb_pos, hBall_cb⟩ :=
        Metric.continuousOn_iff.mp hOri_β.1 u₁ hu₁_shell ε_poset hε_poset_pos
      let δ_big := min r_os r_cb
      have hδ_big_pos : 0 < δ_big := lt_min hr_os_pos hr_cb_pos
      have hBig_Osh : Metric.ball u₁ δ_big ⊆ O_sh :=
        Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hBall_Osh
      have hBig_β_poset : ∀ v ∈ Metric.ball u₁ δ_big, β v ∈ Metric.ball p₁ ε_poset := by
        intro v hv
        have hv_sh : v ∈ plTorusShell r_lo r_hi := hOsh_sub_shell (hBig_Osh hv)
        have hv_rcb : dist v u₁ < r_cb := Metric.ball_subset_ball (min_le_right _ _) hv
        simpa [hβ_u₁] using hBall_cb v hv_sh hv_rcb
      have hr12_gap : 0 < (r₂ - r₁) / 2 := by linarith
      let η := min (1 / 4 : ℝ) (min (δ_big / 3) ((r₂ - r₁) / 2))
      have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by linarith) hr12_gap)
      have hη_le_qtr : η ≤ 1 / 4 := min_le_left _ _
      have hη_le_big3 : η ≤ δ_big / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_le_gap : η ≤ (r₂ - r₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let d_sc := d_sign * η
      have hdsc_abs : |d_sc| = η := by
        dsimp [d_sc]; rw [abs_mul, hdsign_abs, one_mul, abs_of_pos hη_pos]
      have hLam_in_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 + s * d_sc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
        intro s hs
        have hmul : |s * d_sc| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg hs.1, hdsc_abs]
          nlinarith [hs.2]
        exact ⟨by linarith [(abs_le.mp hmul).1], by linarith [(abs_le.mp hmul).2]⟩
      have hu₁_half : u₁ ∈ plSolidTorus (1 / 2) := hShell_sub_half hu₁_shell
      have hLam1_Icc : 1 + d_sc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
        simpa using hLam_in_Icc 1 ⟨by norm_num, by norm_num⟩
      let O_tgt : Set R3 := {u : R3 |
        r₁ < plTorusDist (radialScale u (1 + d_sc)) ∧
        plTorusDist (radialScale u (1 + d_sc)) < r₂}
      have hCont_rad1 : Continuous (fun u : R3 => radialScale u (1 + d_sc)) :=
        hCont_rad.comp (continuous_id.prodMk continuous_const)
      have hOpen_Otgt : IsOpen O_tgt :=
        (isOpen_lt continuous_const (hCont_dist.comp hCont_rad1)).inter
          (isOpen_lt (hCont_dist.comp hCont_rad1) continuous_const)
      have hu₁_Otgt : u₁ ∈ O_tgt := by
        dsimp [O_tgt]
        rw [(hRad_props u₁ hu₁_half (1 + d_sc) hLam1_Icc).2.1]
        exact hTarget_in η hη_pos hη_le_gap
      obtain ⟨δ_d, hδ_d_pos, hBall_Otgt⟩ := Metric.isOpen_iff.mp hOpen_Otgt u₁ hu₁_Otgt
      let δ_u := min (δ_big / 3) δ_d
      have hδ_u_pos : 0 < δ_u := lt_min (by linarith) hδ_d_pos
      have hδu_le_big3 : δ_u ≤ δ_big / 3 := min_le_left _ _
      have hBallu_Otgt : Metric.ball u₁ δ_u ⊆ O_tgt :=
        Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hBall_Otgt
      have hBallu_big : Metric.ball u₁ δ_u ⊆ Metric.ball u₁ δ_big :=
        Metric.ball_subset_ball (by linarith)
      let V_open : Set R3 := β '' Metric.ball u₁ δ_u
      have hOpen_V : IsOpen V_open :=
        hTK.2.2.1 (plTorusShell r_lo r_hi) (Metric.ball u₁ δ_u) β
          (hCompactShell r_lo r_hi (by linarith)) hPA_β hInj_β Metric.isOpen_ball
          (Set.Subset.trans hBallu_big (Set.Subset.trans hBig_Osh hOsh_sub_int))
      have hp₁_Vopen : p₁ ∈ V_open := ⟨u₁, Metric.mem_ball_self hδ_u_pos, hβ_u₁⟩
      let B₀ : Set R3 := {u : R3 | u ∈ Metric.ball u₁ δ_u ∧ r₁ < plTorusDist u ∧ plTorusDist u < r₂}
      let T_ball : Set R3 := (fun u => radialScale u (1 + d_sc)) '' Metric.ball u₁ δ_u
      let P_of : R3 → Set R3 := fun u =>
        (fun s : ℝ => radialScale u (1 + s * d_sc)) '' Set.Icc (0 : ℝ) 1
      let W_dom : Set R3 := T_ball ∪ ⋃ u ∈ B₀, P_of u
      let U_rad : Set R3 := β '' W_dom
      have hStep_in_big_and_Ioo : ∀ u ∈ Metric.ball u₁ δ_u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (s = 1 ∨ (r₁ < plTorusDist u ∧ plTorusDist u < r₂)) →
          radialScale u (1 + s * d_sc) ∈ Metric.ball u₁ δ_big ∧
          r₁ < plTorusDist (radialScale u (1 + s * d_sc)) ∧
          plTorusDist (radialScale u (1 + s * d_sc)) < r₂ := by
        intro u hu_ball s hs hcond
        have hu_half : u ∈ plSolidTorus (1 / 2) :=
          hShell_sub_half (hOsh_sub_shell (hBig_Osh (hBallu_big hu_ball)))
        have hlam_Icc := hLam_in_Icc s hs
        obtain ⟨_, hd_eq, hlip⟩ := hRad_props u hu_half (1 + s * d_sc) hlam_Icc
        have hdist_big : dist (radialScale u (1 + s * d_sc)) u₁ < δ_big := by
          have htri := dist_triangle (radialScale u (1 + s * d_sc)) u u₁
          have h1 : |1 + s * d_sc - 1| ≤ η := by
            have : 1 + s * d_sc - 1 = s * d_sc := by ring
            rw [this, abs_mul, abs_of_nonneg hs.1, hdsc_abs]
            nlinarith [hs.2]
          have hu_d : dist u u₁ < δ_u := hu_ball
          linarith
        have h_tgt := hBallu_Otgt hu_ball
        have hd1_eq := (hRad_props u hu_half (1 + d_sc) hLam1_Icc).2.1
        have hb_lo : r₁ < (1 + d_sc) * plTorusDist u := hd1_eq ▸ h_tgt.1
        have hb_hi : (1 + d_sc) * plTorusDist u < r₂ := hd1_eq ▸ h_tgt.2
        refine ⟨hdist_big, ?_⟩
        rcases hcond with rfl | ⟨ha_lo, ha_hi⟩
        · dsimp only [O_tgt] at h_tgt
          rwa [one_mul]
        · rw [hd_eq]
          have hconv : (1 + s * d_sc) * plTorusDist u =
              (1 - s) * plTorusDist u + s * ((1 + d_sc) * plTorusDist u) := by ring
          rw [hconv]
          have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          let m_lo := min (plTorusDist u) ((1 + d_sc) * plTorusDist u)
          let m_hi := max (plTorusDist u) ((1 + d_sc) * plTorusDist u)
          have hm_lo : r₁ < m_lo := lt_min ha_lo hb_lo
          have hm_hi : m_hi < r₂ := max_lt ha_hi hb_hi
          have hlo1 : (1 - s) * m_lo ≤ (1 - s) * plTorusDist u :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) h1s
          have hlo2 : s * m_lo ≤ s * ((1 + d_sc) * plTorusDist u) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hs.1
          have hhi1 : (1 - s) * plTorusDist u ≤ (1 - s) * m_hi :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) h1s
          have hhi2 : s * ((1 + d_sc) * plTorusDist u) ≤ s * m_hi :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1
          have hm_lo_id : (1 - s) * m_lo + s * m_lo = m_lo := by ring
          have hm_hi_id : (1 - s) * m_hi + s * m_hi = m_hi := by ring
          exact ⟨by linarith, by linarith⟩
      have hWdom_props : ∀ v ∈ W_dom,
          v ∈ Metric.ball u₁ δ_big ∧ r₁ < plTorusDist v ∧ plTorusDist v < r₂ := by
        rintro v (⟨u, hu, rfl⟩ | hv_union)
        · simpa using hStep_in_big_and_Ioo u hu 1 ⟨by norm_num, by norm_num⟩ (Or.inl rfl)
        · rcases Set.mem_iUnion₂.mp hv_union with ⟨u, hu_B0, s, hs, rfl⟩
          exact hStep_in_big_and_Ioo u hu_B0.1 s hs (Or.inr hu_B0.2)
      have hWdom_shell : W_dom ⊆ plTorusShell r_lo r_hi :=
        fun v hv => hOsh_sub_shell (hBig_Osh (hWdom_props v hv).1)
      have hUrad_sub : U_rad ⊆ interior W_core ∩ Metric.ball p₁ ε_poset := by
        rintro y ⟨v, hv_W, rfl⟩
        obtain ⟨hv_big, hv_gt, hv_lt⟩ := hWdom_props v hv_W
        have hv_sh : v ∈ plTorusShell r_lo r_hi := hOsh_sub_shell (hBig_Osh hv_big)
        refine ⟨?_, hBig_β_poset v hv_big⟩
        rw [hInt_W]
        refine ⟨hMaps_β hv_sh, ?_, ?_⟩
        · rwa [hInv_β v hv_sh]
        · rwa [hInv_β v hv_sh]
      have hPre_Wdom : IsPreconnected W_dom := by
        rw [isPreconnected_iff_subset_of_disjoint_closed]
        intro A B hA hB hcov hdisj
        have hPre_T : IsPreconnected T_ball :=
          (convex_ball u₁ δ_u).isPreconnected.image _ hCont_rad1.continuousOn
        have hT_sub : T_ball ⊆ W_dom := Set.subset_union_left
        have hT_disj : T_ball ∩ (A ∩ B) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            Set.eq_empty_iff_forall_notMem.mp hdisj q ⟨hT_sub hq.1, hq.2⟩
        have hPre_Pu : ∀ u ∈ B₀, IsPreconnected (P_of u) := fun u _ =>
          isPreconnected_Icc.image _
            (hCont_rad.comp (continuous_const.prodMk
              (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_T A B hA hB
            (Set.Subset.trans hT_sub hcov) hT_disj with hTA | hTB
        · left
          rintro v (hvT | hvP)
          · exact hTA hvT
          · rcases Set.mem_iUnion₂.mp hvP with ⟨u, hu_B0, hv_Pu⟩
            have hPu_sub : P_of u ⊆ W_dom :=
              Set.Subset.trans (Set.subset_biUnion_of_mem hu_B0) Set.subset_union_right
            have hPu_disj : P_of u ∩ (A ∩ B) = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
                Set.eq_empty_iff_forall_notMem.mp hdisj q ⟨hPu_sub hq.1, hq.2⟩
            rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hPre_Pu u hu_B0) A B hA hB
                (Set.Subset.trans hPu_sub hcov) hPu_disj with hPA | hPB
            · exact hPA hv_Pu
            · exfalso
              let v₁ := radialScale u (1 + d_sc)
              have hv₁_T : v₁ ∈ T_ball := ⟨u, hu_B0.1, rfl⟩
              have hv₁_P : v₁ ∈ P_of u := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [v₁]⟩
              exact Set.eq_empty_iff_forall_notMem.mp hdisj v₁
                ⟨hT_sub hv₁_T, hTA hv₁_T, hPB hv₁_P⟩
        · right
          rintro v (hvT | hvP)
          · exact hTB hvT
          · rcases Set.mem_iUnion₂.mp hvP with ⟨u, hu_B0, hv_Pu⟩
            have hPu_sub : P_of u ⊆ W_dom :=
              Set.Subset.trans (Set.subset_biUnion_of_mem hu_B0) Set.subset_union_right
            have hPu_disj : P_of u ∩ (A ∩ B) = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
                Set.eq_empty_iff_forall_notMem.mp hdisj q ⟨hPu_sub hq.1, hq.2⟩
            rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hPre_Pu u hu_B0) A B hA hB
                (Set.Subset.trans hPu_sub hcov) hPu_disj with hPA | hPB
            · exfalso
              let v₁ := radialScale u (1 + d_sc)
              have hv₁_T : v₁ ∈ T_ball := ⟨u, hu_B0.1, rfl⟩
              have hv₁_P : v₁ ∈ P_of u := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [v₁]⟩
              exact Set.eq_empty_iff_forall_notMem.mp hdisj v₁
                ⟨hT_sub hv₁_T, hPA hv₁_P, hTB hv₁_T⟩
            · exact hPB hv_Pu
      have hPre_Urad : IsPreconnected U_rad :=
        hPre_Wdom.image β (hOri_β.1.mono hWdom_shell)
      have hUrad_cube : U_rad ⊆ closedCube3 R_box :=
        fun y hy => hBall_sub_cube (hUrad_sub hy).2
      have hUrad_ge : ∀ y ∈ U_rad, arrSignLe σ_w (arrPtSign planes y) :=
        fun y hy => hBall_ge_σw y (hUrad_sub hy).2
      have hUrad_ne : ∀ y ∈ U_rad, arrPtSign planes y ≠ σ_w := by
        intro y hy hEq
        have hy_rel : y ∈ arrRelInt planes R_box σ_w := ⟨hUrad_cube hy, hEq⟩
        have hy_cl : y ∈ arrClosedFace planes R_box σ_w := by
          rw [(hBaryProps σ_w hσw_real).2.2.2]; exact subset_closure hy_rel
        exact Set.disjoint_left.mp hDisj_int_σw (hUrad_sub hy).1 hy_cl
      have hUrad_cov : U_rad ⊆ ⋃ τ₃ ∈ incChambers σ_w, arrClosedFace planes R_box τ₃ := by
        intro y hy
        have hy_W : y ∈ W_core := interior_subset (hUrad_sub hy).1
        rw [← hCh_union] at hy_W
        rcases Set.mem_iUnion₂.mp hy_W with ⟨τ₃, hτ₃_ch, hy_cl⟩
        have hτ₃_real : τ₃ ∈ arrRealizable planes R_box := (hCh_props τ₃ hτ₃_ch).1
        have hle_y_3 : arrSignLe (arrPtSign planes y) τ₃ :=
          (hMemClosed_iff τ₃ hτ₃_real y (hUrad_cube hy)).mp hy_cl
        have hτ₃_inc : τ₃ ∈ incChambers σ_w := by
          dsimp only [incChambers]
          exact hMemFilter.mpr ⟨hτ₃_ch, hLe_trans _ _ _ (hUrad_ge y hy) hle_y_3⟩
        exact Set.mem_iUnion₂.mpr ⟨τ₃, hτ₃_inc, hy_cl⟩
      have hUrad_meet : ∀ τ₃ ∈ incChambers σ_w,
          (U_rad ∩ arrClosedFace planes R_box τ₃).Nonempty := by
        intro τ₃ hτ₃_inc
        dsimp only [incChambers] at hτ₃_inc
        obtain ⟨hτ₃_ch, hle_3⟩ := hMemFilter.mp hτ₃_inc
        obtain ⟨hτ₃_real, hrk3, hτ₃_sub_W⟩ := hCh_props τ₃ hτ₃_ch
        have hp₁_cl3 : p₁ ∈ closure (arrRelInt planes R_box τ₃) := by
          rw [← (hBaryProps τ₃ hτ₃_real).2.2.2]
          exact (hSubClosed_iff σ_w hσw_real τ₃ hτ₃_real).mpr hle_3 hp₁_cl_σw
        obtain ⟨q, hq_Vopen, hq_rel⟩ := mem_closure_iff.mp hp₁_cl3 V_open hOpen_V hp₁_Vopen
        have hq_cl3 : q ∈ arrClosedFace planes R_box τ₃ := by
          rw [(hBaryProps τ₃ hτ₃_real).2.2.2]; exact subset_closure hq_rel
        have hRel_sub_W : arrRelInt planes R_box τ₃ ⊆ W_core := by
          intro x hx
          apply hτ₃_sub_W
          rw [(hBaryProps τ₃ hτ₃_real).2.2.2]
          exact subset_closure hx
        have hq_intW : q ∈ interior W_core :=
          interior_maximal hRel_sub_W (hRk3Props τ₃ hτ₃_real hrk3).2.1 hq_rel
        rcases hq_Vopen with ⟨u_q, hu_q_ball, rfl⟩
        have hu_q_sh : u_q ∈ plTorusShell r_lo r_hi :=
          hOsh_sub_shell (hBig_Osh (hBallu_big hu_q_ball))
        have hu_q_half : u_q ∈ plSolidTorus (1 / 2) := hShell_sub_half hu_q_sh
        rw [hInt_W] at hq_intW
        have hu_q_B0 : u_q ∈ B₀ := by
          refine ⟨hu_q_ball, ?_, ?_⟩
          · simpa [hInv_β u_q hu_q_sh] using hq_intW.2.1
          · simpa [hInv_β u_q hu_q_sh] using hq_intW.2.2
        have hu_q_P : u_q ∈ P_of u_q := by
          refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
          simpa using (hRad_props u_q hu_q_half 1 ⟨by norm_num, by norm_num⟩).1 rfl
        have hu_q_Wdom : u_q ∈ W_dom :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨u_q, hu_q_B0, hu_q_P⟩)
        exact ⟨β u_q, ⟨u_q, hu_q_Wdom, rfl⟩, hq_cl3⟩
      exact ⟨U_rad, hUrad_cube, hPre_Urad, hUrad_ge, hUrad_ne, hUrad_cov, hUrad_meet⟩
    rcases hBdry_r with hr1 | hr2
    · have hrB_gt : r₁ < csus_rB r₁' δ_col := by unfold csus_rB; linarith
      have hrB_lt : csus_rB r₁' δ_col < 5 / 16 := by unfold csus_rB; linarith
      have hβ_eq : β_in u₁ = p₁ := (hBeta_id p₁ hp₁_W).1 (by linarith [hr1])
      refine hUnifiedSweep (1 / 4) (5 / 16) 1 β_in
        (by norm_num) (by linarith [hr1]) (by linarith [hr1, hrB_gt, hrB_lt]) (by norm_num)
        hOri_βin hInj_βin hMaps_βin hInv_βin hβ_eq (by norm_num) ?_
      intro η hη_pos hη_le
      rw [hr1]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hrC_gt : 7 / 16 < csus_rC r₂' δ_col := by unfold csus_rC; linarith
      have hrC_lt : csus_rC r₂' δ_col < r₂ := by unfold csus_rC; linarith
      have hβ_eq : β_out u₁ = p₁ := (hBeta_id p₁ hp₁_W).2 (by linarith [hr2])
      refine hUnifiedSweep (7 / 16) (1 / 2) (-1) β_out
        (by norm_num) (by linarith [hr2, hrC_gt, hrC_lt]) (by linarith [hr2]) (by norm_num)
        hOri_βout hInj_βout hMaps_βout hInv_βout hβ_eq (by norm_num) ?_
      intro η hη_pos hη_le
      rw [hr2]
      exact ⟨by nlinarith, by nlinarith⟩
  
  have hPart_s2 : ∀ w : Fin K₀.n,
      arrSignLe (vertOf v₀) (vertOf w) →
      arrRank planes (vertOf w) = 1 →
      w ∈ V_S₀ →
      HasLocalChamberCover (Cw (vertOf w)) (vertOf w) := by
    intro w hle_v0_w hrk_w hw_S
    let σ_w := vertOf w
    let C_w := Cw σ_w
    let p₁ := K₀.pos w
    have hp₁_bary : p₁ = arrBary planes R_box σ_w := (hPos_vertOf w).2
    have hσw_real : σ_w ∈ arrRealizable planes R_box :=
      ((hAct_iff σ_w).mp (hPos_vertOf w).1).1
    have hτ0_real : vertOf v₀ ∈ arrRealizable planes R_box :=
      ((hAct_iff (vertOf v₀)).mp (hPos_vertOf v₀).1).1
    have hp₁_rel : p₁ ∈ arrRelInt planes R_box σ_w := by
      rw [hp₁_bary]; exact (hBaryProps σ_w hσw_real).2.2.1
    have hp₁_F : p₁ ∈ F_core := (hVS0_mem w).mp hw_S
    have hp₁_open : p₁ ∈ openCube3 R_box := hW_box (hF_sub_W hp₁_F)
    obtain ⟨r_cube, hr_cube_pos, hBall_cube⟩ := Metric.isOpen_iff.mp hOpen_cube p₁ hp₁_open
    obtain ⟨ε_poset, hε_poset_pos, hBall_poset, _⟩ := hPosetBall σ_w hσw_real p₁ hp₁_rel
    let T_far := K₀.tets.toFinset.filter (fun t => w ∉ tetFinset t)
    let B_far : Set R3 := ⋃ t ∈ T_far, K₀.geomMap '' simplexCarrier K₀.n (tetFinset t)
    have hCont_geom : Continuous K₀.geomMap := by
      unfold CombMan3.geomMap
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    have hComp_simp : ∀ s : Finset (Fin K₀.n), IsCompact (simplexCarrier K₀.n s) := by
      intro s
      have hComp_box : IsCompact (Set.univ.pi fun _ : Fin K₀.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hClosed_s : IsClosed (simplexCarrier K₀.n s) := by
        have hEq : simplexCarrier K₀.n s =
            (⋂ i : Fin K₀.n, {z : Fin K₀.n → ℝ | 0 ≤ z i}) ∩
            ({z : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, z i = 1} ∩
             ⋂ i : Fin K₀.n, {z : Fin K₀.n → ℝ | i ∉ s → z i = 0}) := by
          ext z; simp [simplexCarrier]
        rw [hEq]
        refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
            continuous_const).inter (isClosed_iInter fun i => ?_))
        by_cases hi : i ∈ s
        · have hEq_i : {z : Fin K₀.n → ℝ | i ∉ s → z i = 0} = Set.univ := by ext z; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {z : Fin K₀.n → ℝ | i ∉ s → z i = 0} = {z | z i = 0} := by ext z; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hClosed_s ?_
      intro z hz i _
      refine ⟨hz.1 i, ?_⟩
      rw [← hz.2.1]
      exact Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
    have hClosed_Bfar : IsClosed B_far :=
      (T_far.isCompact_biUnion fun t _ => (hComp_simp (tetFinset t)).image hCont_geom).isClosed
    have hp₁_not_Bfar : p₁ ∉ B_far := by
      intro hp_in
      rcases Set.mem_iUnion₂.mp hp_in with ⟨t_f, ht_f_mem, z_f, hz_f, hgeom_eq⟩
      obtain ⟨ht_f_to, hw_not_tf⟩ := Finset.mem_filter.mp ht_f_mem
      have ht_f_tets : t_f ∈ K₀.tets := List.mem_toFinset.mp ht_f_to
      obtain ⟨t_w, ht_w_tets, hw_tw⟩ := hEveryVert w
      let δ_w : Fin K₀.n → ℝ := fun i => if i = w then 1 else 0
      have hδ_carr : δ_w ∈ K₀.carrier := by
        refine ⟨t_w, ht_w_tets, ?_, ?_, ?_⟩
        · intro i; dsimp [δ_w]; split_ifs <;> norm_num
        · simp [δ_w]
        · intro i hi; have hne : i ≠ w := fun h => hi (h ▸ hw_tw); simp [δ_w, hne]
      have hδ_geom : K₀.geomMap δ_w = p₁ := by
        simp [CombMan3.geomMap, δ_w, p₁]
      have hzf_carr : z_f ∈ K₀.carrier := ⟨t_f, ht_f_tets, hz_f⟩
      have hEq_fn : δ_w = z_f := hK0_inj hδ_carr hzf_carr (hδ_geom.trans hgeom_eq.symm)
      have h1 : δ_w w = 1 := by simp [δ_w]
      have h0 : z_f w = 0 := hz_f.2.2 w hw_not_tf
      rw [hEq_fn] at h1
      linarith
    obtain ⟨r_iso, hr_iso_pos, hBall_iso⟩ :=
      Metric.isOpen_iff.mp hClosed_Bfar.isOpen_compl p₁ hp₁_not_Bfar
    let ε₁ := min ε_poset (min r_cube r_iso)
    have hε₁_pos : 0 < ε₁ := lt_min hε_poset_pos (lt_min hr_cube_pos hr_iso_pos)
    obtain ⟨V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
        hOpen_Vp, hp₁_Vp, hVp_ball, _, hVp_split, hCalib,
        hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos,
        hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg⟩ := hC9 p₁ hp₁_F ε₁ hε₁_pos
    have hEx_U : ∃ (U_s : Set R3) (y_s : R3) (H_s : ℝ × R3 → R3),
        U_s ⊆ V_p ∩ (W_core \ F_core) ∧
        y_s ∈ U_s ∧
        ContinuousOn H_s (Set.Icc (0 : ℝ) 1 ×ˢ U_s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_s, H_s (s, y) ∈ U_s) ∧
        (∀ y ∈ U_s, H_s (0, y) = y ∧ H_s (1, y) = y_s) ∧
        (∀ t₀ ∈ K₀.tets, (tetFinset t₀ ∩ V_S₀).Nonempty →
          ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
            K₀.geomMap z ∈ V_p ∩ (W_core \ F_core) →
            (sideOfSimp (tetFinset t₀) = sgn ↔ K₀.geomMap z ∈ U_s)) := by
      rcases hsgn with rfl | rfl
      · refine ⟨U_pos, y_pos, H_pos, ?_, hy_pos, hCont_Hpos, hMaps_Hpos, hEnd_Hpos, ?_⟩
        · rw [hVp_split]; exact Set.subset_union_left
        · intro t₀ ht₀ hne z hz hgz; exact (hCalib t₀ ht₀ hne z hz hgz).1
      · refine ⟨U_neg, y_neg, H_neg, ?_, hy_neg, hCont_Hneg, hMaps_Hneg, hEnd_Hneg, ?_⟩
        · rw [hVp_split]; exact Set.subset_union_right
        · intro t₀ ht₀ hne z hz hgz; exact (hCalib t₀ ht₀ hne z hz hgz).2
    obtain ⟨U_s, y_s, H_s, hUs_sub, hy_s, hCont_Hs, hMaps_Hs, hEnd_Hs, hCalib_s⟩ := hEx_U
    have hVp_poset : V_p ⊆ Metric.ball p₁ ε_poset :=
      Set.Subset.trans hVp_ball (Metric.ball_subset_ball (min_le_left _ _))
    have hVp_cube : V_p ⊆ openCube3 R_box :=
      Set.Subset.trans hVp_ball
        (Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)))
          hBall_cube)
    have hVp_iso : V_p ⊆ B_farᶜ :=
      Set.Subset.trans hVp_ball
        (Set.Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)))
          hBall_iso)
    have hUs_cube : U_s ⊆ closedCube3 R_box :=
      fun y hy i => le_of_lt (hVp_cube (hUs_sub hy).1 i)
    have hUs_pre : IsPreconnected U_s := by
      rw [isPreconnected_iff_subset_of_disjoint_closed]
      intro A B hA hB hcov hdisj
      have hPath : ∀ y ∈ U_s,
          let P_y := (fun s : ℝ => H_s (s, y)) '' Set.Icc (0 : ℝ) 1
          P_y ⊆ A ∨ P_y ⊆ B := by
        intro y hy
        let P_y := (fun s : ℝ => H_s (s, y)) '' Set.Icc (0 : ℝ) 1
        have hCont_py : ContinuousOn (fun s : ℝ => H_s (s, y)) (Set.Icc (0 : ℝ) 1) :=
          hCont_Hs.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun s hs => ⟨hs, hy⟩)
        have hPre_py : IsPreconnected P_y := isPreconnected_Icc.image _ hCont_py
        have hSub_py : P_y ⊆ U_s := by
          rintro q ⟨s, hs, rfl⟩; exact hMaps_Hs s hs y hy
        have hDisj_py : P_y ∩ (A ∩ B) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            Set.eq_empty_iff_forall_notMem.mp hdisj q ⟨hSub_py hq.1, hq.2⟩
        exact isPreconnected_iff_subset_of_disjoint_closed.mp hPre_py A B hA hB
          (Set.Subset.trans hSub_py hcov) hDisj_py
      rcases hcov hy_s with hysA | hysB
      · left
        intro y hy
        rcases hPath y hy with hpyA | hpyB
        · exact hpyA ⟨0, ⟨by norm_num, by norm_num⟩, (hEnd_Hs y hy).1⟩
        · exfalso
          have hys_py : y_s ∈ (fun s : ℝ => H_s (s, y)) '' Set.Icc (0 : ℝ) 1 :=
            ⟨1, ⟨by norm_num, by norm_num⟩, (hEnd_Hs y hy).2⟩
          exact Set.eq_empty_iff_forall_notMem.mp hdisj y_s ⟨hy_s, hysA, hpyB hys_py⟩
      · right
        intro y hy
        rcases hPath y hy with hpyA | hpyB
        · exfalso
          have hys_py : y_s ∈ (fun s : ℝ => H_s (s, y)) '' Set.Icc (0 : ℝ) 1 :=
            ⟨1, ⟨by norm_num, by norm_num⟩, (hEnd_Hs y hy).2⟩
          exact Set.eq_empty_iff_forall_notMem.mp hdisj y_s ⟨hy_s, hpyA hys_py, hysB⟩
        · exact hpyB ⟨0, ⟨by norm_num, by norm_num⟩, (hEnd_Hs y hy).1⟩
    have hUs_ge : ∀ y ∈ U_s, arrSignLe σ_w (arrPtSign planes y) := fun y hy =>
      hBall_poset y ⟨hVp_poset (hUs_sub hy).1, hUs_cube hy⟩
    have hUs_ne : ∀ y ∈ U_s, arrPtSign planes y ≠ σ_w := by
      intro y hy hEq
      have hy_rel : y ∈ arrRelInt planes R_box σ_w := ⟨hUs_cube hy, hEq⟩
      have hy_cl : y ∈ arrClosedFace planes R_box σ_w := by
        rw [(hBaryProps σ_w hσw_real).2.2.2]; exact subset_closure hy_rel
      have hy_F : y ∈ F_core := (hVS0_rk_face w hw_S).2 hy_cl
      exact (hUs_sub hy).2.2 hy_F
    have hPos_in_closed : ∀ v : Fin K₀.n, ∀ τ ∈ arrRealizable planes R_box,
        vertOf v ∈ arrRealizable planes R_box → arrSignLe (vertOf v) τ →
        K₀.pos v ∈ arrClosedFace planes R_box τ := by
      intro v τ hτ_real hv_real hle
      have hrel : K₀.pos v ∈ arrRelInt planes R_box (vertOf v) := by
        rw [(hPos_vertOf v).2]; exact (hBaryProps (vertOf v) hv_real).2.2.1
      have hcl : K₀.pos v ∈ arrClosedFace planes R_box (vertOf v) := by
        rw [(hBaryProps (vertOf v) hv_real).2.2.2]; exact subset_closure hrel
      exact (hSubClosed_iff (vertOf v) hv_real τ hτ_real).mpr hle hcl
    have hGeom_in_face : ∀ s : Finset (Fin K₀.n), ∀ τ ∈ arrRealizable planes R_box,
        (∀ v ∈ s, K₀.pos v ∈ arrClosedFace planes R_box τ) →
        ∀ z ∈ simplexCarrier K₀.n s, K₀.geomMap z ∈ arrClosedFace planes R_box τ := by
      intro s τ hτ_real hv_mem z hz
      have hsum_eq : K₀.geomMap z = ∑ i ∈ s, z i • K₀.pos i := by
        unfold CombMan3.geomMap
        exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
          rw [hz.2.2 i hi, zero_smul]).symm
      have hsum_one : ∑ i ∈ s, z i = 1 := by
        rw [← hz.2.1]
        exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz.2.2 i hi
      rw [hsum_eq]
      exact (hFaceProps τ hτ_real).2.2.1.sum_mem (fun i _ => hz.1 i) hsum_one hv_mem
    have hBridge_v0_w : ∀ t₀ ∈ K₀.tets, w ∈ tetFinset t₀ →
        ∃ u₂ u₃ : Fin K₀.n,
          vertOf u₃ ∈ chambers ∧
          arrRank planes (vertOf u₃) = 3 ∧
          arrSignLe σ_w (vertOf u₃) ∧
          u₃ ∈ tetFinset t₀ ∧
          (∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
            K₀.geomMap z ∈ arrClosedFace planes R_box (vertOf u₃)) ∧
          sideOfSimp (tetFinset t₀) = sideOfSimp ({v₀, u₃} : Finset _) := by
      intro t₀ ht₀ hw_t0
      obtain ⟨u₀, u₁, u₂, u₃, htet0, hF0⟩ := hTetDecomp t₀ ht₀
      obtain ⟨hu0_r, hu1_r, hu2_r, hu3_ch, hr0, hr1, hr2, hr3, hle01, hle12, hle23⟩ := hF0
      dsimp only at hu0_r hu1_r hu2_r hu3_ch hr0 hr1 hr2 hr3 hle01 hle12 hle23
      have hu1_w : u₁ = w := by
        have hw' : w ∈ ({u₀, u₁, u₂, u₃} : Finset _) := htet0 ▸ hw_t0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with h | h | h | h
        · exfalso; rw [← h] at hr0; omega
        · exact h.symm
        · exfalso; rw [← h] at hr2; omega
        · exfalso; rw [← h] at hr3; omega
      rw [hu1_w] at htet0 hu1_r hle01 hle12
      have hu3_r : vertOf u₃ ∈ arrRealizable planes R_box := (hCh_props _ hu3_ch).1
      have hle_w3 : arrSignLe σ_w (vertOf u₃) := hLe_trans _ _ _ hle12 hle23
      have hle_03 : arrSignLe (vertOf u₀) (vertOf u₃) := hLe_trans _ _ _ hle01 hle_w3
      have hgeom_u3 : ∀ z ∈ simplexCarrier K₀.n (tetFinset t₀),
          K₀.geomMap z ∈ arrClosedFace planes R_box (vertOf u₃) := by
        apply hGeom_in_face (tetFinset t₀) (vertOf u₃) hu3_r
        intro v hv
        rw [htet0] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv_eq | hv_eq | hv_eq | hv_eq
        · rw [hv_eq]; exact hPos_in_closed u₀ _ hu3_r hu0_r hle_03
        · rw [hv_eq]; exact hPos_in_closed w _ hu3_r hu1_r hle_w3
        · rw [hv_eq]; exact hPos_in_closed u₂ _ hu3_r hu2_r hle23
        · rw [hv_eq]; exact hPos_in_closed u₃ _ hu3_r hu3_r (hLe_refl _)
      have hF_br : IsArrFlag4 planes R_box chambers (vertOf v₀, σ_w, vertOf u₂, vertOf u₃) :=
        ⟨hτ0_real, hσw_real, hu2_r, hu3_ch, hv₀_rk0, hrk_w, hr2, hr3, hle_v0_w, hle12, hle23⟩
      obtain ⟨t', ht', ht'_eq⟩ := hFlagToTet v₀ w u₂ u₃ hF_br
      have hu3_nS : u₃ ∉ V_S₀ := hRk3_not_VS0 u₃ hr3
      have hs1 := hSidePair t₀ ht₀ w u₃ hw_t0 (by rw [htet0]; simp) hw_S hu3_nS
      have hs2 := hSidePair t' ht' w u₃ (by rw [ht'_eq]; simp) (by rw [ht'_eq]; simp) hw_S hu3_nS
      have hs3 := hSidePair t' ht' v₀ u₃ (by rw [ht'_eq]; simp) (by rw [ht'_eq]; simp) hv₀_S hu3_nS
      exact ⟨u₂, u₃, hu3_ch, hr3, hle_w3, by rw [htet0]; simp, hgeom_u3, by linarith⟩
    have hUs_cov : U_s ⊆ ⋃ τ₃ ∈ C_w, arrClosedFace planes R_box τ₃ := by
      intro y hy
      have hy_sub := hUs_sub hy
      have hy_W : y ∈ K₀.geomMap '' K₀.carrier := hK0_img.symm ▸ hy_sub.2.1
      rcases hy_W with ⟨z, ⟨t₀, ht₀, hz⟩, rfl⟩
      have hw_t0 : w ∈ tetFinset t₀ := by
        by_contra hw_not
        have ht0_far : t₀ ∈ T_far :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₀, hw_not⟩
        exact hVp_iso hy_sub.1 (Set.mem_iUnion₂.mpr ⟨t₀, ht0_far, ⟨z, hz, rfl⟩⟩)
      obtain ⟨_, u₃, hu3_ch, _, hle_w3, _, hgeom_u3, hside_br⟩ := hBridge_v0_w t₀ ht₀ hw_t0
      have hne_inter : (tetFinset t₀ ∩ V_S₀).Nonempty :=
        ⟨w, Finset.mem_inter.mpr ⟨hw_t0, hw_S⟩⟩
      have hside_t0 : sideOfSimp (tetFinset t₀) = sgn :=
        (hCalib_s t₀ ht₀ hne_inter z hz hy_sub).mpr hy
      have hu3_Cw : vertOf u₃ ∈ C_w := by
        dsimp only [C_w, Cw]
        exact hMemFilter.mpr ⟨hu3_ch, hle_w3, u₃, rfl, hside_br.symm.trans hside_t0⟩
      exact Set.mem_iUnion₂.mpr ⟨vertOf u₃, hu3_Cw, hgeom_u3 z hz⟩
    have hDisj_rel_F : ∀ τ₃ ∈ chambers, Disjoint (arrRelInt planes R_box τ₃) F_core := by
      intro τ₃ hτ₃_ch
      rw [Set.disjoint_left]
      intro q hq_rel hq_F
      obtain ⟨hτ₃_real, hrk_τ₃, _⟩ := hCh_props τ₃ hτ₃_ch
      have hq_W : q ∈ K₀.geomMap '' K₀.carrier := hK0_img.symm ▸ hF_sub_W hq_F
      rcases hq_W with ⟨z_q, ⟨t_f, ht_f, hzq_s⟩, hq_eq⟩
      have hzq_carr : z_q ∈ K₀.carrier := ⟨t_f, ht_f, hzq_s⟩
      have hsupp_S : ∀ v : Fin K₀.n, 0 < z_q v → v ∈ V_S₀ :=
        (hVS0_full z_q hzq_carr).mp (hq_eq ▸ hq_F)
      obtain ⟨a₀, a₁, a₂, a₃, htet_f, hF_f⟩ := hTetDecomp t_f ht_f
      obtain ⟨ha0_r, ha1_r, ha2_r, _, _, _, hra2, hra3, hle_a01, hle_a12, _⟩ := hF_f
      dsimp only at ha0_r ha1_r ha2_r hra2 hra3 hle_a01 hle_a12
      have hzq_a3 : z_q a₃ = 0 := by
        rcases lt_or_eq_of_le (hzq_s.1 a₃) with hpos | hzero
        · exfalso; exact hRk3_not_VS0 a₃ hra3 (hsupp_S a₃ hpos)
        · exact hzero.symm
      have hzq_sub3 : z_q ∈ simplexCarrier K₀.n {a₀, a₁, a₂} := by
        refine ⟨hzq_s.1, hzq_s.2.1, fun i hi => ?_⟩
        by_cases hia3 : i = a₃
        · exact hia3 ▸ hzq_a3
        · apply hzq_s.2.2 i
          intro hit
          rw [htet_f] at hit
          simp only [Finset.mem_insert, Finset.mem_singleton] at hit hi
          rcases hit with rfl | rfl | rfl | rfl
          · exact hi (Or.inl rfl)
          · exact hi (Or.inr (Or.inl rfl))
          · exact hi (Or.inr (Or.inr rfl))
          · exact hia3 rfl
      have hq_in_a2 : q ∈ arrClosedFace planes R_box (vertOf a₂) := by
        rw [← hq_eq]
        refine hGeom_in_face {a₀, a₁, a₂} (vertOf a₂) ha2_r (fun v hv => ?_) z_q hzq_sub3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv_eq | hv_eq | hv_eq
        · rw [hv_eq]; exact hPos_in_closed a₀ _ ha2_r ha0_r (hLe_trans _ _ _ hle_a01 hle_a12)
        · rw [hv_eq]; exact hPos_in_closed a₁ _ ha2_r ha1_r hle_a12
        · rw [hv_eq]; exact hPos_in_closed a₂ _ ha2_r ha2_r (hLe_refl _)
      have hle_τ3_a2 : arrSignLe τ₃ (vertOf a₂) := by
        rw [← hq_rel.2]
        exact (hMemClosed_iff (vertOf a₂) ha2_r q hq_rel.1).mp hq_in_a2
      by_cases hEq : τ₃ = vertOf a₂
      · have : arrRank planes τ₃ = arrRank planes (vertOf a₂) := congrArg (arrRank planes) hEq
        omega
      · have := hLt_rank τ₃ hτ₃_real (vertOf a₂) ha2_r ⟨hle_τ3_a2, hEq⟩
        omega
    have hUs_meet : ∀ τ₃ ∈ C_w, (U_s ∩ arrClosedFace planes R_box τ₃).Nonempty := by
      intro τ₃ hτ₃_Cw
      dsimp only [C_w, Cw] at hτ₃_Cw
      obtain ⟨hτ₃_ch, hle_w3, v₃, hv₃_eq, hside_v0_v3⟩ := hMemFilter.mp hτ₃_Cw
      obtain ⟨hτ₃_real, hrk_τ₃, hτ₃_sub_W⟩ := hCh_props τ₃ hτ₃_ch
      have hp₁_cl_w : p₁ ∈ arrClosedFace planes R_box σ_w := by
        rw [(hBaryProps σ_w hσw_real).2.2.2]; exact subset_closure hp₁_rel
      have hp₁_cl_3 : p₁ ∈ closure (arrRelInt planes R_box τ₃) := by
        rw [← (hBaryProps τ₃ hτ₃_real).2.2.2]
        exact (hSubClosed_iff σ_w hσw_real τ₃ hτ₃_real).mpr hle_w3 hp₁_cl_w
      obtain ⟨q, hq_Vp, hq_rel⟩ := mem_closure_iff.mp hp₁_cl_3 V_p hOpen_Vp hp₁_Vp
      have hq_cl3 : q ∈ arrClosedFace planes R_box τ₃ := by
        rw [(hBaryProps τ₃ hτ₃_real).2.2.2]; exact subset_closure hq_rel
      have hq_not_F : q ∉ F_core :=
        Set.disjoint_left.mp (hDisj_rel_F τ₃ hτ₃_ch) hq_rel
      have hq_Vp_WF : q ∈ V_p ∩ (W_core \ F_core) :=
        ⟨hq_Vp, hτ₃_sub_W hq_cl3, hq_not_F⟩
      have hq_W : q ∈ K₀.geomMap '' K₀.carrier := hK0_img.symm ▸ hτ₃_sub_W hq_cl3
      rcases hq_W with ⟨z, ⟨t_q, ht_q, hz_q⟩, hq_eq⟩
      have hw_tq : w ∈ tetFinset t_q := by
        by_contra hw_not
        have htq_far : t_q ∈ T_far :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_q, hw_not⟩
        exact hVp_iso hq_Vp (hq_eq ▸ Set.mem_iUnion₂.mpr ⟨t_q, htq_far, ⟨z, hz_q, rfl⟩⟩)
      obtain ⟨_, b₃, hb3_ch, _, _, _, hgeom_b3, hside_br⟩ := hBridge_v0_w t_q ht_q hw_tq
      have hq_cl_b3 : q ∈ arrClosedFace planes R_box (vertOf b₃) := hq_eq ▸ hgeom_b3 z hz_q
      have hb3_real : vertOf b₃ ∈ arrRealizable planes R_box := (hCh_props _ hb3_ch).1
      have hle_3_b3 : arrSignLe τ₃ (vertOf b₃) := by
        rw [← hq_rel.2]
        exact (hMemClosed_iff (vertOf b₃) hb3_real q hq_rel.1).mp hq_cl_b3
      have hτ3_eq_b3 : τ₃ = vertOf b₃ := by
        by_contra hne
        have := hLt_rank τ₃ hτ₃_real (vertOf b₃) hb3_real ⟨hle_3_b3, hne⟩
        omega
      have hb3_eq_v3 : b₃ = v₃ := hInj_vertOf (hτ3_eq_b3.symm.trans hv₃_eq.symm)
      rw [hb3_eq_v3] at hside_br
      have hside_tq : sideOfSimp (tetFinset t_q) = sgn := hside_br.trans hside_v0_v3
      have hne_inter : (tetFinset t_q ∩ V_S₀).Nonempty :=
        ⟨w, Finset.mem_inter.mpr ⟨hw_tq, hw_S⟩⟩
      have hq_Us : q ∈ U_s :=
        hq_eq ▸ (hCalib_s t_q ht_q hne_inter z hz_q (hq_eq.symm ▸ hq_Vp_WF)).mp hside_tq
      exact ⟨q, hq_Us, hq_cl3⟩
    exact ⟨U_s, hUs_cube, hUs_pre, hUs_ge, hUs_ne, hUs_cov, hUs_meet⟩
  
  intro w hw_D hrk_w
  let σ_w := vertOf w
  let C_w := Cw σ_w
  obtain ⟨_, _, t_star, ht_star_D, hw_tstar⟩ := hMemFilter.mp hw_D
  have ht_star_filt : t_star ∈ K₀.tets.filter P_tet := hMemToFinset.mp ht_star_D
  obtain ⟨ht_star_tets, hPt_star⟩ := List.mem_filter.mp ht_star_filt
  obtain ⟨hv₀_tstar, hside_tstar⟩ := hOfDecide hPt_star
  obtain ⟨u₀_s, u₁_s, u₂_s, u₃_s, htet_star_eq, hF_star⟩ := hTetDecomp t_star ht_star_tets
  obtain ⟨h0_real, h1_real, _, h3_ch, hr0_s, hr1_s, hr2_s, hr3_s, hle01_s, hle12_s, hle23_s⟩ := hF_star
  dsimp only at h0_real h1_real h3_ch hr0_s hr1_s hr2_s hr3_s hle01_s hle12_s hle23_s
  have hvv_rk0 : arrRank planes (vertOf v₀) = 0 := hv₀_rk0
  have hu₀_eq_v₀ : u₀_s = v₀ := by
    have hv : v₀ ∈ ({u₀_s, u₁_s, u₂_s, u₃_s} : Finset _) := htet_star_eq ▸ hv₀_tstar
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact h.symm
    · exfalso; rw [← h] at hr1_s; omega
    · exfalso; rw [← h] at hr2_s; omega
    · exfalso; rw [← h] at hr3_s; omega
  have hu₁_eq_w : u₁_s = w := by
    have hw : w ∈ ({u₀_s, u₁_s, u₂_s, u₃_s} : Finset _) := htet_star_eq ▸ hw_tstar
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · exfalso; rw [← h] at hr0_s; dsimp [vertOf] at hr0_s; omega
    · exact h.symm
    · exfalso; rw [← h] at hr2_s; dsimp [vertOf] at hr2_s; omega
    · exfalso; rw [← h] at hr3_s; dsimp [vertOf] at hr3_s; omega
  rw [hu₀_eq_v₀] at h0_real hle01_s
  rw [hu₁_eq_w] at h1_real hle01_s hle12_s
  have hle_v0_w : arrSignLe (vertOf v₀) σ_w := hle01_s
  have hσw_real : σ_w ∈ arrRealizable planes R_box := h1_real
  have hle_w_u3s : arrSignLe σ_w (vertOf u₃_s) := hLe_trans _ _ _ hle12_s hle23_s
  have hCw_eq : w ∉ V_S₀ → C_w = incChambers σ_w := by
    intro hw_nS
    ext τ₃
    dsimp only [C_w, Cw, incChambers]
    rw [hMemFilter, hMemFilter]
    constructor
    · rintro ⟨hch, hle, _⟩
      exact ⟨hch, hle⟩
    · rintro ⟨hch, hle⟩
      refine ⟨hch, hle, ?_⟩
      obtain ⟨hτ₃_real, hrk_τ₃, _⟩ := hCh_props τ₃ hch
      have hcard2 := hD13 σ_w hσw_real τ₃ hτ₃_real hrk_w hrk_τ₃ hle
      have hne_f : (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
          arrRank planes τ₂ = 2 ∧ arrSignLe σ_w τ₂ ∧ arrSignLe τ₂ τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨τ₂, hτ₂_f⟩ := hne_f
      obtain ⟨hτ₂_real, hrk_τ₂, hle_w2, hle_23⟩ := hMemFilter.mp hτ₂_f
      have hτ₂_act : τ₂ ∈ Finset.univ.image (arrVertOf planes R_box chambers) := by
        rw [hImg_vertOf, hAct_iff]
        exact ⟨hτ₂_real, τ₃, hch, hle_23⟩
      have hτ₃_act : τ₃ ∈ Finset.univ.image (arrVertOf planes R_box chambers) := by
        rw [hImg_vertOf, hAct_iff]
        exact ⟨hτ₃_real, τ₃, hch, hLe_refl τ₃⟩
      obtain ⟨v₂, _, hv₂_eq⟩ := Finset.mem_image.mp hτ₂_act
      obtain ⟨v₃, _, hv₃_eq⟩ := Finset.mem_image.mp hτ₃_act
      have hF_new : IsArrFlag4 planes R_box chambers (vertOf v₀, σ_w, vertOf v₂, vertOf v₃) := by
        dsimp only [vertOf]
        rw [hv₂_eq, hv₃_eq]
        exact ⟨h0_real, hσw_real, hτ₂_real, hch, hv₀_rk0, hrk_w, hrk_τ₂, hrk_τ₃,
          hle_v0_w, hle_w2, hle_23⟩
      obtain ⟨t', ht', ht'_eq⟩ := hFlagToTet v₀ w v₂ v₃ hF_new
      have hv₃_rk3 : arrRank planes (vertOf v₃) = 3 := by dsimp [vertOf]; rw [hv₃_eq]; exact hrk_τ₃
      have h1 : sideOfSimp ({v₀, w} : Finset _) = sideOfSimp (tetFinset t_star) :=
        hSidePair t_star ht_star_tets v₀ w hv₀_tstar hw_tstar hv₀_S hw_nS
      have h2 : sideOfSimp ({v₀, w} : Finset _) = sideOfSimp (tetFinset t') :=
        hSidePair t' ht' v₀ w (by rw [ht'_eq]; simp) (by rw [ht'_eq]; simp) hv₀_S hw_nS
      have h3 : sideOfSimp ({v₀, v₃} : Finset _) = sideOfSimp (tetFinset t') :=
        hSidePair t' ht' v₀ v₃ (by rw [ht'_eq]; simp) (by rw [ht'_eq]; simp)
          hv₀_S (hRk3_not_VS0 v₃ hv₃_rk3)
      exact ⟨v₃, hv₃_eq, by linarith [hside_tstar]⟩
  
  have hCover_Cw : HasLocalChamberCover C_w σ_w := by
    by_cases hw_S : w ∈ V_S₀
    · exact hPart_s2 w hle_v0_w hrk_w hw_S
    · rw [hCw_eq hw_S]
      let p₁ := arrBary planes R_box σ_w
      have hp₁_rel : p₁ ∈ arrRelInt planes R_box σ_w := (hBaryProps σ_w hσw_real).2.2.1
      have hp₁_cl : p₁ ∈ arrClosedFace planes R_box σ_w := by
        rw [(hBaryProps σ_w hσw_real).2.2.2]; exact subset_closure hp₁_rel
      have h3_real : vertOf u₃_s ∈ arrRealizable planes R_box := (hCh_props _ h3_ch).1
      have hp₁_W : p₁ ∈ W_core :=
        (hCh_props _ h3_ch).2.2 ((hSubClosed_iff σ_w hσw_real _ h3_real).mpr hle_w_u3s hp₁_cl)
      rcases lt_or_eq_of_le hp₁_W.2.1 with hgt1 | heq1
      · rcases lt_or_eq_of_le hp₁_W.2.2 with hlt2 | heq2
        · have hp₁_int : p₁ ∈ interior W_core := by
            rw [hInt_W]; exact ⟨hp₁_W.1, hgt1, hlt2⟩
          exact hPart_s3 σ_w hσw_real hrk_w hp₁_int
        · exact hPart_s4 σ_w hσw_real hrk_w ⟨vertOf u₃_s, h3_ch, hle_w_u3s⟩ (Or.inr heq2)
      · exact hPart_s4 σ_w hσw_real hrk_w ⟨vertOf u₃_s, h3_ch, hle_w_u3s⟩ (Or.inl heq1.symm)
  have hCw_sub : C_w ⊆ chambers := fun τ hτ => by
    dsimp only [C_w, Cw] at hτ
    exact (hMemFilter.mp hτ).1
  have hGraphConn : IsChamberGraphConn C_w σ_w :=
    hCoverToConn C_w σ_w hCw_sub hσw_real hrk_w hCover_Cw
  
  intro t_a hta_D t_b htb_D hwa hwb
  let Step_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) →
      (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop :=
    fun x y => x ∈ D_tets ∧ y ∈ D_tets ∧ w ∈ tetFinset x ∧ w ∈ tetFinset y ∧
      3 ≤ (tetFinset x ∩ tetFinset y).card
  have hTetPin : ∀ t ∈ D_tets, w ∈ tetFinset t →
      ∃ u₂ u₃ : Fin K₀.n,
        tetFinset t = {v₀, w, u₂, u₃} ∧
        arrRank planes (vertOf u₃) = 3 ∧
        vertOf u₃ ∈ C_w ∧
        arrSignLe σ_w (vertOf u₃) := by
    intro t ht_D hw_t
    obtain ⟨ht_tets, hPt⟩ := List.mem_filter.mp (hMemToFinset.mp ht_D)
    obtain ⟨hv₀_t, hside_t⟩ := hOfDecide hPt
    obtain ⟨a₀, a₁, a₂, a₃, htet_eq, hF_t⟩ := hTetDecomp t ht_tets
    obtain ⟨_, _, _, ha3_ch, hra0, hra1, hra2, hra3, _, hle12_t, hle23_t⟩ := hF_t
    dsimp only at ha3_ch hra0 hra1 hra2 hra3 hle12_t hle23_t
    have ha0 : a₀ = v₀ := by
      have hv : v₀ ∈ ({a₀, a₁, a₂, a₃} : Finset _) := htet_eq ▸ hv₀_t
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      · exact h.symm
      · exfalso; rw [← h] at hra1; omega
      · exfalso; rw [← h] at hra2; omega
      · exfalso; rw [← h] at hra3; omega
    have ha1 : a₁ = w := by
      have hw' : w ∈ ({a₀, a₁, a₂, a₃} : Finset _) := htet_eq ▸ hw_t
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with h | h | h | h
      · exfalso; rw [← h] at hra0; dsimp [vertOf] at hra0; omega
      · exact h.symm
      · exfalso; rw [← h] at hra2; dsimp [vertOf] at hra2; omega
      · exfalso; rw [← h] at hra3; dsimp [vertOf] at hra3; omega
    rw [ha0] at htet_eq
    rw [ha1] at htet_eq hle12_t
    have hle_w3 : arrSignLe σ_w (vertOf a₃) := hLe_trans _ _ _ hle12_t hle23_t
    have hside_pair : sideOfSimp ({v₀, a₃} : Finset _) = sgn := by
      rw [hSidePair t ht_tets v₀ a₃ hv₀_t (by rw [htet_eq]; simp) hv₀_S (hRk3_not_VS0 a₃ hra3)]
      exact hside_t
    have ha3_Cw : vertOf a₃ ∈ C_w := by
      dsimp only [C_w, Cw]
      exact hMemFilter.mpr ⟨ha3_ch, hle_w3, a₃, rfl, hside_pair⟩
    exact ⟨a₂, a₃, htet_eq, hra3, ha3_Cw, hle_w3⟩
  have hIntra : ∀ t₁ ∈ D_tets, ∀ t₂ ∈ D_tets,
      w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
      ∀ u₃ : Fin K₀.n, arrRank planes (vertOf u₃) = 3 →
        u₃ ∈ tetFinset t₁ → u₃ ∈ tetFinset t₂ →
        Relation.ReflTransGen Step_tet t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂ hw₁ hw₂ u₃ hr3 hu₃_1 hu₃_2
    obtain ⟨_, _, htet1, _, _, _⟩ := hTetPin t₁ ht₁ hw₁
    have hv₀_1 : v₀ ∈ tetFinset t₁ := by rw [htet1]; simp
    obtain ⟨_, _, htet2, _, _, _⟩ := hTetPin t₂ ht₂ hw₂
    have hv₀_2 : v₀ ∈ tetFinset t₂ := by rw [htet2]; simp
    have hne01 : v₀ ≠ w := by intro h; rw [h] at hvv_rk0; dsimp [vertOf] at hvv_rk0; omega
    have hne03 : v₀ ≠ u₃ := by intro h; rw [h] at hvv_rk0; omega
    have hne13 : w ≠ u₃ := by intro h; rw [← h] at hr3; dsimp [vertOf] at hr3; omega
    have hsub : ({v₀, w, u₃} : Finset _) ⊆ tetFinset t₁ ∩ tetFinset t₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_inter.mpr ?_
      rcases hz with rfl | rfl | rfl
      · exact ⟨hv₀_1, hv₀_2⟩
      · exact ⟨hw₁, hw₂⟩
      · exact ⟨hu₃_1, hu₃_2⟩
    have hcard3 : ({v₀, w, u₃} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne03]),
          Finset.card_insert_of_notMem (by simp [hne13]),
          Finset.card_singleton]
    exact Relation.ReflTransGen.single
      ⟨ht₁, ht₂, hw₁, hw₂, hcard3 ▸ Finset.card_le_card hsub⟩
  let R_cw : ArrSign planes.length → ArrSign planes.length → Prop := fun x y =>
    x ∈ C_w ∧ y ∈ C_w ∧
    ∃ τ₂ ∈ arrRealizable planes R_box,
      arrRank planes τ₂ = 2 ∧ arrSignLe σ_w τ₂ ∧ arrSignLe τ₂ x ∧ arrSignLe τ₂ y
  have hLift : ∀ x y : ArrSign planes.length,
      Relation.ReflTransGen R_cw x y →
      ∀ t₁ ∈ D_tets, w ∈ tetFinset t₁ →
        (∃ u₃ ∈ tetFinset t₁, arrRank planes (vertOf u₃) = 3 ∧ vertOf u₃ = x) →
      ∀ t₂ ∈ D_tets, w ∈ tetFinset t₂ →
        (∃ u₃' ∈ tetFinset t₂, arrRank planes (vertOf u₃') = 3 ∧ vertOf u₃' = y) →
      Relation.ReflTransGen Step_tet t₁ t₂ := by
    intro x y hrel
    induction hrel with
    | refl =>
      intro t₁ ht₁ hw₁ ⟨u₃, hu₃_1, hr3, hx_eq⟩ t₂ ht₂ hw₂ ⟨u₃', hu₃_2, _, hy_eq⟩
      have hu_eq : u₃' = u₃ := hInj_vertOf (hy_eq.trans hx_eq.symm)
      rw [hu_eq] at hu₃_2
      exact hIntra t₁ ht₁ t₂ ht₂ hw₁ hw₂ u₃ hr3 hu₃_1 hu₃_2
    | @tail b_mid c_end _ hstep ih =>
      intro t₁ ht₁ hw₁ hex₁ t₂ ht₂ hw₂ ⟨u₃_end, hu₃_end_2, hr3_end, hc_eq⟩
      obtain ⟨hb_Cw, hc_Cw, τ₂, hτ₂_real, hrk_τ₂, hle_w2, hle_2b, hle_2c⟩ := hstep
      dsimp only [C_w, Cw] at hb_Cw hc_Cw
      obtain ⟨hb_ch, _, v₃_b, hv₃_b_eq, hside_b⟩ := hMemFilter.mp hb_Cw
      obtain ⟨hc_ch, _, v₃_c, hv₃_c_eq, hside_c⟩ := hMemFilter.mp hc_Cw
      have hτ₂_act : τ₂ ∈ Finset.univ.image (arrVertOf planes R_box chambers) := by
        rw [hImg_vertOf, hAct_iff]
        exact ⟨hτ₂_real, b_mid, hb_ch, hle_2b⟩
      obtain ⟨v₂, _, hv₂_eq⟩ := Finset.mem_image.mp hτ₂_act
      have hrk_b : arrRank planes (vertOf v₃_b) = 3 := by
        dsimp [vertOf]; rw [hv₃_b_eq]; exact (hCh_props b_mid hb_ch).2.1
      have hrk_c : arrRank planes (vertOf v₃_c) = 3 := by
        dsimp [vertOf]; rw [hv₃_c_eq]; exact (hCh_props c_end hc_ch).2.1
      have hF_b : IsArrFlag4 planes R_box chambers (vertOf v₀, σ_w, vertOf v₂, vertOf v₃_b) := by
        dsimp only [vertOf]
        rw [hv₂_eq, hv₃_b_eq]
        exact ⟨h0_real, hσw_real, hτ₂_real, hb_ch, hv₀_rk0, hrk_w, hrk_τ₂,
          (hCh_props b_mid hb_ch).2.1, hle_v0_w, hle_w2, hle_2b⟩
      have hF_c : IsArrFlag4 planes R_box chambers (vertOf v₀, σ_w, vertOf v₂, vertOf v₃_c) := by
        dsimp only [vertOf]
        rw [hv₂_eq, hv₃_c_eq]
        exact ⟨h0_real, hσw_real, hτ₂_real, hc_ch, hv₀_rk0, hrk_w, hrk_τ₂,
          (hCh_props c_end hc_ch).2.1, hle_v0_w, hle_w2, hle_2c⟩
      obtain ⟨tb_m, htb_m_tets, htb_m_eq⟩ := hFlagToTet v₀ w v₂ v₃_b hF_b
      obtain ⟨tc_m, htc_m_tets, htc_m_eq⟩ := hFlagToTet v₀ w v₂ v₃_c hF_c
      have htb_m_D : tb_m ∈ D_tets := by
        rw [hMemToFinset, List.mem_filter]
        refine ⟨htb_m_tets, hDecideTrue ⟨by rw [htb_m_eq]; simp, ?_⟩⟩
        rw [← hSidePair tb_m htb_m_tets v₀ v₃_b (by rw [htb_m_eq]; simp)
          (by rw [htb_m_eq]; simp) hv₀_S (hRk3_not_VS0 v₃_b hrk_b)]
        exact hside_b
      have htc_m_D : tc_m ∈ D_tets := by
        rw [hMemToFinset, List.mem_filter]
        refine ⟨htc_m_tets, hDecideTrue ⟨by rw [htc_m_eq]; simp, ?_⟩⟩
        rw [← hSidePair tc_m htc_m_tets v₀ v₃_c (by rw [htc_m_eq]; simp)
          (by rw [htc_m_eq]; simp) hv₀_S (hRk3_not_VS0 v₃_c hrk_c)]
        exact hside_c
      have hpath1 := ih t₁ ht₁ hw₁ hex₁ tb_m htb_m_D (by rw [htb_m_eq]; simp)
        ⟨v₃_b, by rw [htb_m_eq]; simp, hrk_b, hv₃_b_eq⟩
      have hstep_bc : Step_tet tb_m tc_m := by
        refine ⟨htb_m_D, htc_m_D, by rw [htb_m_eq]; simp, by rw [htc_m_eq]; simp, ?_⟩
        have hsub : ({v₀, w, v₂} : Finset _) ⊆ tetFinset tb_m ∩ tetFinset tc_m := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [htb_m_eq, htc_m_eq, Finset.mem_inter]
          rcases hz with rfl | rfl | rfl <;> simp
        have hrk_v2 : arrRank planes (vertOf v₂) = 2 := by dsimp [vertOf]; rw [hv₂_eq]; exact hrk_τ₂
        have hne01 : v₀ ≠ w := by intro h; rw [h] at hvv_rk0; dsimp [vertOf] at hvv_rk0; omega
        have hne02 : v₀ ≠ v₂ := by intro h; rw [h] at hvv_rk0; omega
        have hne12 : w ≠ v₂ := by intro h; rw [← h] at hrk_v2; dsimp [vertOf] at hrk_v2; omega
        have hcard3 : ({v₀, w, v₂} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
              Finset.card_insert_of_notMem (by simp [hne12]),
              Finset.card_singleton]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hu_c_eq : u₃_end = v₃_c := hInj_vertOf (hc_eq.trans hv₃_c_eq.symm)
      rw [← hu_c_eq] at htc_m_eq
      have hpath3 := hIntra tc_m htc_m_D t₂ ht₂ (by rw [htc_m_eq]; simp) hw₂
        u₃_end hr3_end (by rw [htc_m_eq]; simp) hu₃_end_2
      exact (Relation.ReflTransGen.tail hpath1 hstep_bc).trans hpath3
  obtain ⟨_, u₃_a, htet_a, hr3_a, hu3a_Cw, hle_a⟩ := hTetPin t_a hta_D hwa
  obtain ⟨_, u₃_b, htet_b, hr3_b, hu3b_Cw, hle_b⟩ := hTetPin t_b htb_D hwb
  have hrel_ab := hGraphConn (vertOf u₃_a) hu3a_Cw (vertOf u₃_b) hu3b_Cw hle_a hle_b
  exact hLift (vertOf u₃_a) (vertOf u₃_b) hrel_ab
    t_a hta_D hwa ⟨u₃_a, by rw [htet_a]; simp, hr3_a, rfl⟩
    t_b htb_D hwb ⟨u₃_b, by rw [htet_b]; simp, hr3_b, rfl⟩


theorem csus_r0l_raw_half_link_surf_and_chi : PAOrientedToolkitProp →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg) →
      (∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        (plTorusDist (Φ_col p) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col p)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (V_p O_pos O_neg U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsCollarHalfChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ K_fcore p ε
              V_p O_pos O_neg U_pos U_neg y_pos y_neg H_pos H_neg) →
      csus_tsl_IsCoherentSideSpec V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      ∀ v₀ ∈ V_S₀, arrRank planes (arrVertOf planes R_box chambers v₀) = 0 →
        ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃ L_raw : List AnnTri3,
            csus_r0l_IsRawHalfLinkSpec V_out O_sub Φ_col r₁ r₂ R_box K
              planes chambers sideOfSimp v₀ sgn L_raw :=
by
  intro hTK hArr
    V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp
    _hσ_ori
    hOri_βout hInj_βout hMaps_βout
    hOri_βin hInj_βin hMaps_βin
    _hPA_Φcol _hMaps_Φcol hInv_βout hInv_βin
    _hc hδ_pos hδ_le
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hF_sub_W _hIntCone _hColCharts hSideSpec
    v₀ hv₀_mem hv₀_rk0 sgn hsgn
  letI := Classical.propDecidable
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧
    r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₀ := arrBuildCombMan3 planes R_box chambers
  let P_tet : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Bool :=
    fun t => decide (v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn)
  let L_raw := csus_r0l_hlk_emitRaw K₀ P_tet
  let D_tets := (K₀.tets.filter P_tet).toFinset
  let D_verts := (Finset.univ : Finset (Fin K₀.n)).filter
    (fun w => w ≠ v₀ ∧ ∃ t ∈ D_tets, w ∈ tetFinset t)
  obtain ⟨hR_pos, hW_box, _⟩ := id hTrim
  obtain ⟨hGrid, _, hCh_ne, hCh_props, _, _,
      _, hK0_nodup, hK0_det, hK0_inj, hK0_img,
      _, _, _, _, _,
      _, _, _, _, _, hVS0_full, _⟩ := id hFlag
  have hPoset : ArrPosetDiamondAndCarrierSpec planes R_box 1 :=
    hArr planes R_box 1 hGrid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCombManSpec⟩ := id hPoset
  have hCM := hCombManSpec chambers hCh_ne
    (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
  obtain ⟨_, _, _, _, _, _, hEveryVert, _⟩ := id hCM
  obtain ⟨hFirst_iff, hRanks_123, hNe, hR6, hR7_imp, hConn_rk23⟩ :=
    csus_r0l_hlk_arr_flags_bdry_and_rk23_conn
      V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
      hPoset hR_pos hW_box hF_sub_W hFlag hSideSpec hv₀_mem hv₀_rk0 hsgn
  have hFirst : ∀ t ∈ K₀.tets, P_tet t = true → t.1 = v₀ := by
    intro t ht hPt
    have hDec : v₀ ∈ tetFinset t ∧ sideOfSimp (tetFinset t) = sgn := of_decide_eq_true hPt
    exact (hFirst_iff t ht).mp hDec.1
  obtain ⟨hInjPos, hCard4, hNodup_L, hNodup_dir, hNonCol, hConf,
      hChi, hp₀_not, hRayUniq, hSub_W, hR5a, hR5b⟩ :=
    csus_r0l_hlk_comb_presurf_rays_and_chi
      K₀ W_core F_core V_S₀ v₀ P_tet
      hK0_nodup hEveryVert hK0_det hK0_inj hK0_img hv₀_mem hVS0_full hFirst
  have hConn_rk1 :=
    csus_r0l_hlk_rk1_tet_conn
      hTK V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
      K K_fcore planes chambers V_S₀ sideOfSimp v₀ sgn
      hPoset
      hOri_βout hInj_βout hMaps_βout
      hOri_βin hInj_βin hMaps_βin
      hInv_βout hInv_βin
      hδ_pos hδ_le
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hF_sub_W hSideSpec hv₀_mem hv₀_rk0 hsgn
  have hConn_all : ∀ w ∈ D_verts, csus_r0l_hlk_TetConnAt K₀ D_tets w := by
    intro w hw
    rcases hRanks_123 w hw with hr1 | hr2 | hr3
    · exact hConn_rk1 w hw hr1
    · exact hConn_rk23 w hw (Or.inl hr2)
    · exact hConn_rk23 w hw (Or.inr hr3)
  have hFans : ∀ p ∈ annSurfVerts L_raw, IsValidVertexFan (annLinkArrows L_raw p) p :=
    csus_r0l_hlk_digraph_fan_from_tet_conn
      K₀ v₀ P_tet hInjPos hK0_nodup hCard4 hFirst hNodup_dir hConn_all
  have hOri : IsOrientedTriSurf2 L_raw :=
    ⟨hNodup_L, hNodup_dir, hNonCol, hConf, hFans⟩
  have hR7 := hR7_imp hNodup_dir
  exact ⟨L_raw, hNe, hOri, hChi, hp₀_not, hRayUniq, hSub_W, hR5a, hR5b, hR6, hR7⟩

