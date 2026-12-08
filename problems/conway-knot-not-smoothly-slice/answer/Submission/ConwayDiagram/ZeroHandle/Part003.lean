import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_star_cone_geom_and_bdry_carrier : ∀ (M : ZHCombMan3) (C₀ : Set (Fin M.n → ℝ)) (δ_mesh : ℝ) (K_raw : ZHLoopMan3 M.n),
      C₀ ⊆ M.carrier →
      ZHRawStarRefinementSpec M C₀ δ_mesh K_raw →
      ZHStarConeGeomSpec M K_raw ∧
      (∀ w ∈ K_raw.carrier, K_raw.baseMap w ∈ M.bdryCarrier ↔ w ∈ K_raw.bdryCarrier) :=
by
  classical
  intro M C₀ δ_mesh K_raw hC₀_sub hRaw
  rcases hRaw with ⟨hTets_ne, hTets_nodup, hCard4, hVert_cov, _hOri_cancel,
    _hInj_base, hImg_base, _hMesh_raw, hStar⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun v : R3 => v i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have r3_sum_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → R3) (i : Fin 3),
      (∑ y ∈ s, f y) i = ∑ y ∈ s, (f y) i := by
    intro ι s f i
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

  have r3_inner_sum_right : ∀ {ι : Type} (u : R3) (s : Finset ι) (c : ι → ℝ) (f : ι → R3),
      inner ℝ u (∑ y ∈ s, c y • f y) = ∑ y ∈ s, c y * inner ℝ u (f y) := by
    intro ι u s c f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_add_right, inner_smul_right, ih]

  have hInner_cross : ∀ x y z : R3, inner ℝ (crossR3 x y) z = det3Vec x y z := by
    intro x y z
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change z 0 * (x 1 * y 2 - x 2 * y 1) + z 1 * (x 2 * y 0 - x 0 * y 2) +
      z 2 * (x 0 * y 1 - x 1 * y 0) =
      x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
      x 2 * (y 0 * z 1 - y 1 * z 0)
    ring

  have hLagrange : ∀ x y : R3,
      crossR3 (crossR3 x y) x = (inner ℝ x x) • y - (inner ℝ x y) • x := by
    intro x y
    ext i
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · change (x 2 * y 0 - x 0 * y 2) * x 2 - (x 0 * y 1 - x 1 * y 0) * x 1 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 0 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 0
      ring
    · change (x 0 * y 1 - x 1 * y 0) * x 0 - (x 1 * y 2 - x 2 * y 1) * x 2 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 1 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 1
      ring
    · change (x 1 * y 2 - x 2 * y 1) * x 1 - (x 2 * y 0 - x 0 * y 2) * x 0 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 2 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 2
      ring

  have hCramer : ∀ x y z v : R3,
      (det3Vec x y z) • v =
        (det3Vec v y z) • x + (det3Vec x v z) • y + (det3Vec x y v) • z := by
    intro x y z v
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3Vec]
    fin_cases i <;> dsimp <;> ring

  have hDet_lin : ∀ (x y z : R3) (c₀ c₁ c₂ : ℝ),
      let v := c₀ • x + c₁ • y + c₂ • z
      det3Vec v y z = c₀ * det3Vec x y z ∧
      det3Vec x v z = c₁ * det3Vec x y z ∧
      det3Vec x y v = c₂ * det3Vec x y z := by
    intro x y z c₀ c₁ c₂
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hDet_self : ∀ x y : R3, det3Vec x y x = 0 ∧ det3Vec x y y = 0 := by
    intro x y
    constructor <;> simp only [det3Vec] <;> ring

  have hSum3 : ∀ {n : ℕ} {M_add : Type} [AddCommMonoid M_add] {a b d : Fin n}
      (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (g : Fin n → M_add),
      ∑ y ∈ ({a, b, d} : Finset (Fin n)), g y = g a + g b + g d := by
    intro n M_add _ a b d hab had hbd g
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton, ← add_assoc]

  have hLin_triple : ∀ {n : ℕ} {r : Fin n → R3} {f : Finset (Fin n)} {a b d : Fin n},
      a ≠ b → a ≠ d → b ≠ d → f = {a, b, d} →
      (∀ c : Fin n → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      ∀ c₀ c₁ c₂ : ℝ, c₀ • r a + c₁ • r b + c₂ • r d = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro n r f a b d hab had hbd hf hLin c₀ c₁ c₂ h0
    let c : Fin n → ℝ := fun y =>
      if y = a then c₀ else if y = b then c₁ else if y = d then c₂ else 0
    have hsum : ∑ y ∈ f, c y • r y = 0 := by
      rw [hf, hSum3 hab had hbd]
      have hca : c a = c₀ := by simp [c]
      have hcb : c b = c₁ := by simp [c, hab.symm]
      have hcd : c d = c₂ := by simp [c, had.symm, hbd.symm]
      rw [hca, hcb, hcd]
      exact h0
    have ha0 := hLin c hsum a (by rw [hf]; simp)
    have hb0 := hLin c hsum b (by rw [hf]; simp)
    have hd0 := hLin c hsum d (by rw [hf]; simp)
    simp only [c, ↓reduceIte, hab.symm, had.symm, hbd.symm] at ha0 hb0 hd0
    exact ⟨ha0, hb0, hd0⟩

  have hLin3Det : ∀ {x y z : R3},
      (∀ c₀ c₁ c₂ : ℝ, c₀ • x + c₁ • y + c₂ • z = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) →
      x ≠ 0 ∧ crossR3 x y ≠ 0 ∧ det3Vec x y z ≠ 0 := by
    intro x y z hLin
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h1 := (hLin 1 0 0 (by simp [hx0])).1
      norm_num at h1
    have hn_ne : crossR3 x y ≠ 0 := by
      intro hn0
      have hL := hLagrange x y
      rw [hn0] at hL
      have hc0 : crossR3 0 x = 0 := by
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
      rw [hc0] at hL
      have hcomb : (-(inner ℝ x y)) • x + (inner ℝ x x) • y + (0 : ℝ) • z = 0 := by
        rw [neg_smul, zero_smul, add_zero]
        calc -(inner ℝ x y • x) + inner ℝ x x • y
            = inner ℝ x x • y - inner ℝ x y • x := by abel
          _ = 0 := hL.symm
      have hxx0 : inner ℝ x x = 0 := (hLin _ _ _ hcomb).2.1
      rw [real_inner_self_eq_norm_sq] at hxx0
      exact hx_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hxx0))
    refine ⟨hx_ne, hn_ne, ?_⟩
    intro hdet0
    let nv := crossR3 x y
    have hCr := hCramer x y nv z
    have hdet_n : det3Vec x y nv = inner ℝ nv nv := by
      rw [← hInner_cross x y nv]
    rw [hdet_n, hdet0, zero_smul] at hCr
    have hcomb : (det3Vec z y nv) • x + (det3Vec x z nv) • y + (-(inner ℝ nv nv)) • z = 0 := by
      rw [neg_smul]
      calc det3Vec z y nv • x + det3Vec x z nv • y + -(inner ℝ nv nv • z)
          = (det3Vec z y nv • x + det3Vec x z nv • y + (0 : R3)) - inner ℝ nv nv • z := by abel
        _ = 0 := by rw [← hCr, sub_self]
    have hnn0 : -(inner ℝ nv nv) = 0 := (hLin _ _ _ hcomb).2.2
    have hnn_eq : inner ℝ nv nv = 0 := by linarith
    rw [real_inner_self_eq_norm_sq] at hnn_eq
    exact hn_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnn_eq))

  have hConeClosed3 : ∀ {n : ℕ} (r : Fin n → R3) (f : Finset (Fin n)),
      f.card = 3 →
      (∀ c : Fin n → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      ∀ s : Finset (Fin n), s ⊆ f → IsClosed (zhRayCone r s) := by
    intro n r f hf3 hLin s hsf
    obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp hf3
    have hLin3 := hLin_triple hab had hbd hf_eq hLin
    have hD_ne : det3Vec (r a) (r b) (r d) ≠ 0 := (hLin3Det hLin3).2.2
    set D : ℝ := det3Vec (r a) (r b) (r d)
    let lam0 : R3 → ℝ := fun v => det3Vec v (r b) (r d) / D
    let lam1 : R3 → ℝ := fun v => det3Vec (r a) v (r d) / D
    let lam2 : R3 → ℝ := fun v => det3Vec (r a) (r b) v / D
    have hCont_det0 : Continuous (fun v : R3 => det3Vec v (r b) (r d)) := by
      simp only [det3Vec]
      fun_prop
    have hCont_det1 : Continuous (fun v : R3 => det3Vec (r a) v (r d)) := by
      simp only [det3Vec]
      fun_prop
    have hCont_det2 : Continuous (fun v : R3 => det3Vec (r a) (r b) v) := by
      simp only [det3Vec]
      fun_prop
    have hCont0 : Continuous lam0 := hCont_det0.div_const D
    have hCont1 : Continuous lam1 := hCont_det1.div_const D
    have hCont2 : Continuous lam2 := hCont_det2.div_const D
    let condSet (mem : Bool) (φ : R3 → ℝ) : Set R3 :=
      if mem then {v : R3 | 0 ≤ φ v} else {v : R3 | φ v = 0}
    have hCl_cond : ∀ (mem : Bool) (φ : R3 → ℝ), Continuous φ → IsClosed (condSet mem φ) := by
      intro mem φ hCφ
      cases mem
      · exact isClosed_eq hCφ continuous_const
      · exact isClosed_le continuous_const hCφ
    have hEqSet : zhRayCone r s =
        condSet (decide (a ∈ s)) lam0 ∩
        condSet (decide (b ∈ s)) lam1 ∩
        condSet (decide (d ∈ s)) lam2 := by
      ext v
      simp only [zhRayCone, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨w, hw_nn, rfl⟩
        let w' : Fin n → ℝ := fun y => if y ∈ s then w y else 0
        have hsum_eq : ∑ y ∈ s, w y • r y = w' a • r a + w' b • r b + w' d • r d := by
          have hsub : ∑ y ∈ s, w y • r y = ∑ y ∈ f, w' y • r y := by
            calc ∑ y ∈ s, w y • r y
                = ∑ y ∈ s, w' y • r y :=
                  Finset.sum_congr rfl (fun y hy => by simp [w', hy])
              _ = ∑ y ∈ f, w' y • r y :=
                  Finset.sum_subset hsf (fun y _ hys => by simp [w', hys])
          rw [hsub, hf_eq, hSum3 hab had hbd]
        obtain ⟨hl0, hl1, hl2⟩ := hDet_lin (r a) (r b) (r d) (w' a) (w' b) (w' d)
        have h0_eq : lam0 (∑ y ∈ s, w y • r y) = w' a := by
          dsimp [lam0]; rw [hsum_eq, hl0, mul_div_cancel_right₀ _ hD_ne]
        have h1_eq : lam1 (∑ y ∈ s, w y • r y) = w' b := by
          dsimp [lam1]; rw [hsum_eq, hl1, mul_div_cancel_right₀ _ hD_ne]
        have h2_eq : lam2 (∑ y ∈ s, w y • r y) = w' d := by
          dsimp [lam2]; rw [hsum_eq, hl2, mul_div_cancel_right₀ _ hD_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · by_cases ha : a ∈ s <;> simp [condSet, ha, h0_eq, w', hw_nn]
        · by_cases hb : b ∈ s <;> simp [condSet, hb, h1_eq, w', hw_nn]
        · by_cases hd : d ∈ s <;> simp [condSet, hd, h2_eq, w', hw_nn]
      · rintro ⟨⟨hc0, hc1⟩, hc2⟩
        let w : Fin n → ℝ := fun y =>
          if y = a then lam0 v else if y = b then lam1 v else if y = d then lam2 v else 0
        have hwa : w a = lam0 v := by simp [w]
        have hwb : w b = lam1 v := by simp [w, hab.symm]
        have hwd : w d = lam2 v := by simp [w, had.symm, hbd.symm]
        refine ⟨w, ?_, ?_⟩
        · intro y hy
          have hyf : y ∈ ({a, b, d} : Finset (Fin n)) := hf_eq ▸ hsf hy
          rcases Finset.mem_insert.mp hyf with rfl | hybd
          · rw [hwa]; simpa [condSet, hy] using hc0
          · rcases Finset.mem_insert.mp hybd with rfl | hyd
            · rw [hwb]; simpa [condSet, hy] using hc1
            · rcases Finset.mem_singleton.mp hyd with rfl
              rw [hwd]; simpa [condSet, hy] using hc2
        · have hsum_sf : ∑ y ∈ s, w y • r y = ∑ y ∈ f, w y • r y := by
            refine Finset.sum_subset hsf (fun y hyf hys => ?_)
            have hy_abd : y ∈ ({a, b, d} : Finset (Fin n)) := hf_eq ▸ hyf
            rcases Finset.mem_insert.mp hy_abd with rfl | hybd
            · have h0 : lam0 v = 0 := by simpa [condSet, hys] using hc0
              rw [hwa, h0, zero_smul]
            · rcases Finset.mem_insert.mp hybd with rfl | hyd
              · have h1 : lam1 v = 0 := by simpa [condSet, hys] using hc1
                rw [hwb, h1, zero_smul]
              · rw [Finset.mem_singleton.mp hyd] at hys ⊢
                have h2 : lam2 v = 0 := by simpa [condSet, hys] using hc2
                rw [hwd, h2, zero_smul]
          rw [hsum_sf, hf_eq, hSum3 hab had hbd, hwa, hwb, hwd]
          have hCr := hCramer (r a) (r b) (r d) v
          apply smul_right_injective R3 hD_ne
          dsimp only
          rw [hCr, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          dsimp only [lam0, lam1, lam2]
          rw [mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne]
    rw [hEqSet]
    exact ((hCl_cond _ _ hCont0).inter (hCl_cond _ _ hCont1)).inter (hCl_cond _ _ hCont2)

  have hCone1 : ∀ u : Fin K_raw.n,
      let lkTris := (K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))).map
        (fun t => tetFinset t \ {u})
      lkTris ≠ [] ∧
      lkTris.Nodup ∧
      (∀ f ∈ lkTris, f.card = 3 ∧ u ∉ f ∧
        ∀ c : Fin K_raw.n → ℝ, (∑ y ∈ f, c y • zhRayVec K_raw u y = 0) → ∀ y ∈ f, c y = 0) ∧
      (∀ f ∈ lkTris, ∀ s : Finset (Fin K_raw.n), s ⊆ f →
        IsClosed (zhRayCone (zhRayVec K_raw u) s)) ∧
      (∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
        zhRayCone (zhRayVec K_raw u) f₁ ∩ zhRayCone (zhRayVec K_raw u) f₂ ⊆
          zhRayCone (zhRayVec K_raw u) (f₁ ∩ f₂)) ∧
      (K_raw.baseVert u ∉ M.bdryCarrier →
        ∀ v : R3, ∃ f ∈ lkTris, v ∈ zhRayCone (zhRayVec K_raw u) f) ∧
      (K_raw.baseVert u ∈ M.bdryCarrier →
        (∀ f ∈ lkTris, ∀ y ∈ f, 0 ≤ (zhRayVec K_raw u y) 2) ∧
        (∀ v : R3, 0 ≤ v 2 → ∃ f ∈ lkTris, v ∈ zhRayCone (zhRayVec K_raw u) f)) := by
    intro u
    set L_u := K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))
    set lkTris := L_u.map (fun t => tetFinset t \ {u})
    set p_u : R3 := K_raw.starPos u u
    set r : Fin K_raw.n → R3 := zhRayVec K_raw u
    obtain ⟨hInj_star, hInt_ball, hBdry_ball⟩ := hStar u

    have hIns_sdiff : ∀ (s : Finset (Fin K_raw.n)), u ∈ s → insert u (s \ {u}) = s := by
      intro s hus
      ext x
      by_cases hxu : x = u <;> simp [hxu, hus]

    have hLk_mem : ∀ f ∈ lkTris,
        f.card = 3 ∧ u ∉ f ∧ ∃ t ∈ K_raw.tets, u ∈ tetFinset t ∧
          f = tetFinset t \ {u} ∧ insert u f = tetFinset t := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨t, htL, rfl⟩
      rcases List.mem_filter.mp htL with ⟨ht, hu_dec⟩
      have hu_t : u ∈ tetFinset t := of_decide_eq_true hu_dec
      have hu_not : u ∉ tetFinset t \ {u} := by simp
      have hIns : insert u (tetFinset t \ {u}) = tetFinset t := hIns_sdiff _ hu_t
      have hcard : (tetFinset t \ {u}).card = 3 := by
        have hc4 := hCard4 t ht
        rw [← hIns, Finset.card_insert_of_notMem hu_not] at hc4
        omega
      exact ⟨hcard, hu_not, t, ht, hu_t, rfl, hIns⟩

    have hLk_ne : lkTris ≠ [] := by
      obtain ⟨t₀, ht₀, hu₀⟩ := hVert_cov u
      intro hnil
      have hmem : tetFinset t₀ \ {u} ∈ lkTris :=
        List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hu₀⟩, rfl⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

    have hLk_nodup : lkTris.Nodup := by
      have hSub_nodup : (L_u.map tetFinset).Nodup :=
        hTets_nodup.sublist (List.filter_sublist.map tetFinset)
      have hMap_eq : lkTris.map (insert u) = L_u.map tetFinset := by
        dsimp [lkTris]
        rw [List.map_map]
        refine List.map_congr_left (fun t htL => ?_)
        exact hIns_sdiff _ (of_decide_eq_true (List.mem_filter.mp htL).2)
      rw [← hMap_eq] at hSub_nodup
      exact List.Nodup.of_map (insert u) hSub_nodup

    have hBuildStar : ∀ (f : Finset (Fin K_raw.n)) (hf : f ∈ lkTris)
        (γ : Fin K_raw.n → ℝ) (hγ : ∀ x ∈ f, 0 ≤ γ x) (S_oth : ℝ) (hS_oth : 0 ≤ S_oth),
        let S := ∑ x ∈ f, γ x
        let M_tot := 1 + S + S_oth
        let w : Fin K_raw.n → ℝ := fun x =>
          if x = u then (1 + S_oth) / M_tot else if x ∈ f then γ x / M_tot else 0
        w ∈ K_raw.closedStar u ∧
        M_tot • K_raw.starGeom u w = M_tot • p_u + ∑ x ∈ f, γ x • r x := by
      intro f hf γ hγ S_oth hS_oth S M_tot w
      obtain ⟨_, hu_not_f, t, ht, hu_t, _, hIns⟩ := hLk_mem f hf
      have hS_nn : 0 ≤ S := Finset.sum_nonneg hγ
      have hM_pos : 0 < M_tot := by dsimp [M_tot]; linarith
      have hM_ne : M_tot ≠ 0 := ne_of_gt hM_pos
      have hw_u : w u = (1 + S_oth) / M_tot := by simp [w]
      have hw_f : ∀ x ∈ f, w x = γ x / M_tot := by
        intro x hxf
        have hxu : x ≠ u := fun h => hu_not_f (h ▸ hxf)
        simp [w, hxu, hxf]
      have hw_out : ∀ x : Fin K_raw.n, x ∉ insert u f → w x = 0 := by
        intro x hx
        have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_insert_self u f)
        have hxf : x ∉ f := fun h => hx (Finset.mem_insert_of_mem h)
        simp [w, hxu, hxf]
      refine ⟨⟨t, ht, hu_t, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp [w]
        split_ifs with h1 h2
        · exact div_nonneg (by linarith) (le_of_lt hM_pos)
        · exact div_nonneg (hγ i h2) (le_of_lt hM_pos)
        · exact le_rfl
      · have hsum_sub : (∑ i : Fin K_raw.n, w i) = ∑ i ∈ insert u f, w i :=
          (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hw_out x hx)).symm
        rw [hsum_sub, Finset.sum_insert hu_not_f, hw_u,
          Finset.sum_congr rfl (fun x hx => hw_f x hx), ← Finset.sum_div]
        change (1 + S_oth) / M_tot + S / M_tot = 1
        rw [← add_div, show (1 + S_oth) + S = M_tot by dsimp [M_tot]; ring, div_self hM_ne]
      · intro i hi
        exact hw_out i (hIns.symm ▸ hi)
      · have hgeom_sub : K_raw.starGeom u w = ∑ x ∈ insert u f, w x • K_raw.starPos u x := by
          dsimp [ZHLoopMan3.starGeom]
          exact (Finset.sum_subset (Finset.subset_univ _)
            (fun x _ hx => by rw [hw_out x hx, zero_smul])).symm
        rw [hgeom_sub, Finset.sum_insert hu_not_f, hw_u, smul_add, smul_smul,
          mul_div_cancel₀ _ hM_ne, Finset.smul_sum]
        have hsum_f : (∑ x ∈ f, M_tot • (w x • K_raw.starPos u x)) =
            S • p_u + ∑ x ∈ f, γ x • r x := by
          have h1 : (∑ x ∈ f, M_tot • (w x • K_raw.starPos u x)) =
              ∑ x ∈ f, (γ x • p_u + γ x • r x) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [hw_f x hx, smul_smul, mul_div_cancel₀ _ hM_ne, ← smul_add]
            congr 1
            dsimp [p_u, r, zhRayVec]
            abel
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul]
        rw [hsum_f, ← add_assoc, ← add_smul,
          show (1 + S_oth) + S = M_tot by dsimp [M_tot]; ring]

    have hRayEq : ∀ {f₁ f₂ : Finset (Fin K_raw.n)}, f₁ ∈ lkTris → f₂ ∈ lkTris →
        ∀ {α β : Fin K_raw.n → ℝ},
          (∀ a ∈ f₁, 0 ≤ α a) → (∀ b ∈ f₂, 0 ≤ β b) →
          ∑ a ∈ f₁, α a • r a = ∑ b ∈ f₂, β b • r b →
          (∀ a ∈ f₁, a ∉ f₂ → α a = 0) ∧ (∀ a ∈ f₁ ∩ f₂, α a = β a) := by
      intro f₁ f₂ hf₁ hf₂ α β hα hβ hEqSum
      obtain ⟨_, hu_not₁, _⟩ := hLk_mem f₁ hf₁
      obtain ⟨_, hu_not₂, _⟩ := hLk_mem f₂ hf₂
      let S₁ := ∑ a ∈ f₁, α a
      let S₂ := ∑ b ∈ f₂, β b
      have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg hα
      have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg hβ
      obtain ⟨hw₁_star, hw₁_geom⟩ := hBuildStar f₁ hf₁ α hα S₂ hS₂
      obtain ⟨hw₂_star, hw₂_geom⟩ := hBuildStar f₂ hf₂ β hβ S₁ hS₁
      set M₁ := 1 + S₁ + S₂
      have hM_eq : 1 + S₂ + S₁ = M₁ := by dsimp [M₁]; ring
      have hM_pos : 0 < M₁ := by dsimp [M₁]; linarith
      have hM_ne : M₁ ≠ 0 := ne_of_gt hM_pos
      let w₁ : Fin K_raw.n → ℝ := fun x =>
        if x = u then (1 + S₂) / M₁ else if x ∈ f₁ then α x / M₁ else 0
      let w₂ : Fin K_raw.n → ℝ := fun x =>
        if x = u then (1 + S₁) / (1 + S₂ + S₁) else if x ∈ f₂ then β x / (1 + S₂ + S₁) else 0
      have hGeomEq : M₁ • K_raw.starGeom u w₁ = M₁ • K_raw.starGeom u w₂ := by
        calc M₁ • K_raw.starGeom u w₁
            = M₁ • p_u + ∑ a ∈ f₁, α a • r a := hw₁_geom
          _ = M₁ • p_u + ∑ b ∈ f₂, β b • r b := by rw [hEqSum]
          _ = (1 + S₂ + S₁) • p_u + ∑ b ∈ f₂, β b • r b := by rw [hM_eq]
          _ = (1 + S₂ + S₁) • K_raw.starGeom u w₂ := hw₂_geom.symm
          _ = M₁ • K_raw.starGeom u w₂ := by rw [hM_eq]
      have hw_eq : w₁ = w₂ :=
        hInj_star hw₁_star hw₂_star (smul_right_injective R3 hM_ne hGeomEq)
      refine ⟨?_, ?_⟩
      · intro a ha₁ ha₂
        have hau : a ≠ u := fun h => hu_not₁ (h ▸ ha₁)
        have hval := congrFun hw_eq a
        simp only [w₁, w₂, hau, ↓reduceIte, ha₁, ha₂] at hval
        exact (div_eq_zero_iff.mp hval).resolve_right hM_ne
      · intro a ha₁₂
        rcases Finset.mem_inter.mp ha₁₂ with ⟨ha₁, ha₂⟩
        have hau : a ≠ u := fun h => hu_not₁ (h ▸ ha₁)
        have hval := congrFun hw_eq a
        simp only [w₁, w₂, hau, ↓reduceIte, ha₁, ha₂, hM_eq] at hval
        exact (div_left_inj' hM_ne).mp hval

    have hTriProps : ∀ f ∈ lkTris, f.card = 3 ∧ u ∉ f ∧
        ∀ c : Fin K_raw.n → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0 := by
      intro f hf
      obtain ⟨hf3, hu_not, _⟩ := hLk_mem f hf
      refine ⟨hf3, hu_not, fun c hsum y hy => ?_⟩
      let α : Fin K_raw.n → ℝ := fun z => max (c z) 0
      let β : Fin K_raw.n → ℝ := fun z => max (-c z) 0
      have hα_nn : ∀ z ∈ f, 0 ≤ α z := fun z _ => le_max_right _ _
      have hβ_nn : ∀ z ∈ f, 0 ≤ β z := fun z _ => le_max_right _ _
      have hdiff : ∀ z : Fin K_raw.n, α z - β z = c z := by
        intro z
        dsimp [α, β]
        rcases le_total 0 (c z) with hle | hge
        · rw [max_eq_left hle, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right hge, max_eq_left (by linarith), zero_sub, neg_neg]
      have hEqAB : ∑ z ∈ f, α z • r z = ∑ z ∈ f, β z • r z := by
        apply sub_eq_zero.mp
        rw [← Finset.sum_sub_distrib]
        have hcongr : (∑ z ∈ f, (α z • r z - β z • r z)) = ∑ z ∈ f, c z • r z :=
          Finset.sum_congr rfl (fun z _ => by rw [← sub_smul, hdiff z])
        rw [hcongr, hsum]
      have heq_y := (hRayEq hf hf hα_nn hβ_nn hEqAB).2 y (Finset.mem_inter.mpr ⟨hy, hy⟩)
      have hd := hdiff y
      linarith

    have hClosedSub : ∀ f ∈ lkTris, ∀ s : Finset (Fin K_raw.n), s ⊆ f →
        IsClosed (zhRayCone r s) :=
      fun f hf s hsf => hConeClosed3 r f (hTriProps f hf).1 (hTriProps f hf).2.2 s hsf

    have hInterCone : ∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
        zhRayCone r f₁ ∩ zhRayCone r f₂ ⊆ zhRayCone r (f₁ ∩ f₂) := by
      rintro f₁ hf₁ f₂ hf₂ v ⟨⟨α, hα, rfl⟩, ⟨β, hβ, hEq⟩⟩
      obtain ⟨hZeroOut, _⟩ := hRayEq hf₁ hf₂ hα hβ hEq
      refine ⟨α, fun a ha => hα a (Finset.mem_of_mem_inter_left ha), ?_⟩
      exact (Finset.sum_subset Finset.inter_subset_left (fun a ha₁ ha₁₂ => by
        have ha₂ : a ∉ f₂ := fun ha₂ => ha₁₂ (Finset.mem_inter.mpr ⟨ha₁, ha₂⟩)
        rw [hZeroOut a ha₁ ha₂, zero_smul])).symm

    have hStarToCone : ∀ w ∈ K_raw.closedStar u,
        ∃ f ∈ lkTris, K_raw.starGeom u w - p_u ∈ zhRayCone r f := by
      rintro w ⟨t, ht, hu_t, hw_nn, hw_sum, hw_out⟩
      let f := tetFinset t \ {u}
      have hf : f ∈ lkTris :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩, rfl⟩
      refine ⟨f, hf, w, fun y _ => hw_nn y, ?_⟩
      have hp_eq : p_u = ∑ i : Fin K_raw.n, w i • p_u := by
        rw [← Finset.sum_smul, hw_sum, one_smul]
      calc K_raw.starGeom u w - p_u
          = (∑ i : Fin K_raw.n, w i • K_raw.starPos u i) - ∑ i : Fin K_raw.n, w i • p_u := by
            rw [← hp_eq]; rfl
        _ = ∑ i : Fin K_raw.n, w i • r i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun i _ => (smul_sub _ _ _).symm)
        _ = ∑ y ∈ f, w y • r y := by
            refine (Finset.sum_subset (Finset.subset_univ f) (fun i _ hif => ?_)).symm
            by_cases hiu : i = u
            · rw [hiu]; simp [r, zhRayVec]
            · have hi_not_t : i ∉ tetFinset t := fun hit =>
                hif (Finset.mem_sdiff.mpr ⟨hit, Finset.notMem_singleton.mpr hiu⟩)
              rw [hw_out i hi_not_t, zero_smul]

    have hScaleCone : ∀ {f : Finset (Fin K_raw.n)} {c : ℝ} {v : R3},
        0 < c → c • v ∈ zhRayCone r f → v ∈ zhRayCone r f := by
      rintro f c v hc ⟨w, hw_nn, hEq⟩
      refine ⟨fun y => c⁻¹ * w y, fun y hy => mul_nonneg (inv_nonneg.mpr (le_of_lt hc)) (hw_nn y hy), ?_⟩
      calc v = c⁻¹ • (c • v) := (inv_smul_smul₀ (ne_of_gt hc) v).symm
        _ = c⁻¹ • ∑ y ∈ f, w y • r y := by rw [hEq]
        _ = ∑ y ∈ f, (c⁻¹ * w y) • r y := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl (fun y _ => (mul_smul _ _ _).symm)

    have hZeroCone : ∃ f ∈ lkTris, (0 : R3) ∈ zhRayCone r f := by
      obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil lkTris hLk_ne
      exact ⟨f₀, hf₀, fun _ => 0, fun _ _ => le_rfl, by simp⟩

    refine ⟨hLk_ne, hLk_nodup, hTriProps, hClosedSub, hInterCone, ?_, ?_⟩
    · intro hz_not_bdry v
      by_cases hv0 : v = 0
      · subst hv0; exact hZeroCone
      · obtain ⟨r_b, hr_b, hBall⟩ := hInt_ball hz_not_bdry
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let κ : ℝ := r_b / (2 * ‖v‖)
        have hκ_pos : 0 < κ := div_pos hr_b (by linarith)
        have hmem_ball : p_u + κ • v ∈ Metric.ball p_u r_b := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hκ_pos)]
          have hcalc : κ * ‖v‖ = r_b / 2 := by
            dsimp [κ]; field_simp [ne_of_gt hv_pos]
          linarith
        rcases hBall hmem_ball with ⟨w, hw_star, hw_eq⟩
        obtain ⟨f, hf, hcone⟩ := hStarToCone w hw_star
        rw [hw_eq, add_sub_cancel_left] at hcone
        exact ⟨f, hf, hScaleCone hκ_pos hcone⟩
    · intro hz_bdry
      obtain ⟨hp_u2, hStar_w, r_b, hr_b, hHalfBall⟩ := hBdry_ball hz_bdry
      refine ⟨?_, ?_⟩
      · intro f hf y hy
        obtain ⟨_, _, t, ht, hu_t, rfl, _⟩ := hLk_mem f hf
        have hy_t : y ∈ tetFinset t := (Finset.mem_sdiff.mp hy).1
        let δ_y : Fin K_raw.n → ℝ := fun i => if i = y then 1 else 0
        have hδ_star : δ_y ∈ K_raw.closedStar u := by
          refine ⟨t, ht, hu_t, fun i => ?_, ?_, fun i hi => ?_⟩
          · dsimp [δ_y]; split_ifs <;> norm_num
          · simp [δ_y]
          · have hiy : i ≠ y := fun h => hi (h ▸ hy_t)
            simp [δ_y, hiy]
        have hgeom_δ : K_raw.starGeom u δ_y = K_raw.starPos u y := by
          simp [ZHLoopMan3.starGeom, δ_y]
        have hnn := (hStar_w δ_y hδ_star).1
        rw [hgeom_δ] at hnn
        change 0 ≤ (K_raw.starPos u y) 2 - p_u 2
        linarith
      · intro v hv2
        by_cases hv0 : v = 0
        · subst hv0; exact hZeroCone
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let κ : ℝ := r_b / (2 * ‖v‖)
          have hκ_pos : 0 < κ := div_pos hr_b (by linarith)
          have hmem_half : p_u + κ • v ∈ {x ∈ Metric.ball p_u r_b | 0 ≤ x 2} := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (le_of_lt hκ_pos)]
              have hcalc : κ * ‖v‖ = r_b / 2 := by
                dsimp [κ]; field_simp [ne_of_gt hv_pos]
              linarith
            · change 0 ≤ p_u 2 + κ * v 2
              rw [hp_u2, zero_add]
              exact mul_nonneg (le_of_lt hκ_pos) hv2
          rcases hHalfBall hmem_half with ⟨w, hw_star, hw_eq⟩
          obtain ⟨f, hf, hcone⟩ := hStarToCone w hw_star
          rw [hw_eq, add_sub_cancel_left] at hcone
          exact ⟨f, hf, hScaleCone hκ_pos hcone⟩

  have hFanFaceMult : ∀ {n : ℕ} (r : Fin n → R3) (lkTris : List (Finset (Fin n))),
      lkTris ≠ [] →
      lkTris.Nodup →
      (∀ f ∈ lkTris, f.card = 3 ∧
        ∀ c : Fin n → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      (∀ f ∈ lkTris, ∀ s : Finset (Fin n), s ⊆ f → IsClosed (zhRayCone r s)) →
      (∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
        zhRayCone r f₁ ∩ zhRayCone r f₂ ⊆ zhRayCone r (f₁ ∩ f₂)) →
      ∀ e : Finset (Fin n), e.card = 2 → (∃ f₀ ∈ lkTris, e ⊆ f₀) →
        (((∀ v : R3, ∃ f ∈ lkTris, v ∈ zhRayCone r f) →
          (lkTris.filter (fun g => decide (e ⊆ g))).length = 2) ∧
         ((∀ f ∈ lkTris, ∀ y ∈ f, 0 ≤ (r y) 2) →
          (∀ v : R3, 0 ≤ v 2 → ∃ f ∈ lkTris, v ∈ zhRayCone r f) →
          (((lkTris.filter (fun g => decide (e ⊆ g))).length = 1 ∨
            (lkTris.filter (fun g => decide (e ⊆ g))).length = 2) ∧
           ((lkTris.filter (fun g => decide (e ⊆ g))).length = 1 ↔
            ∀ y ∈ e, (r y) 2 = 0)))) := by
    intro n r lkTris _hLk_ne hLk_nodup hTri hClosed hInter e he2 ⟨f₀, hf₀_mem, he_sub₀⟩
    obtain ⟨b, c, hbc, he_eq⟩ := Finset.card_eq_two.mp he2
    set L_e := lkTris.filter (fun g => decide (e ⊆ g))
    have hLe_nodup : L_e.Nodup := hLk_nodup.filter _
    have hf₀_Le : f₀ ∈ L_e := List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true he_sub₀⟩

    have hThirdVert : ∀ g ∈ lkTris, e ⊆ g →
        ∃ d : Fin n, b ≠ d ∧ c ≠ d ∧ g = {b, c, d} := by
      intro g hg heg
      have hb_g : b ∈ g := heg (by rw [he_eq]; simp)
      have hc_g : c ∈ g := heg (by rw [he_eq]; simp)
      have hc_er : c ∈ g.erase b := Finset.mem_erase.mpr ⟨hbc.symm, hc_g⟩
      have hcard1 : ((g.erase b).erase c).card = 1 := by
        rw [Finset.card_erase_of_mem hc_er, Finset.card_erase_of_mem hb_g, (hTri g hg).1]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
      have hd_mem : d ∈ (g.erase b).erase c := by rw [hd_eq]; simp
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
      have hd_erb : d ∈ g.erase b := (Finset.mem_erase.mp hd_mem).2
      have hdb : d ≠ b := (Finset.mem_erase.mp hd_erb).1
      have hd_g : d ∈ g := (Finset.mem_erase.mp hd_erb).2
      have hsub : ({b, c, d} : Finset (Fin n)) ⊆ g := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hb_g
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hc_g
          · rw [Finset.mem_singleton.mp hx'']; exact hd_g
      have hcard3 : ({b, c, d} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
          Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
      exact ⟨d, hdb.symm, hdc.symm,
        (Finset.eq_of_subset_of_card_le hsub (by rw [(hTri g hg).1, hcard3])).symm⟩

    let orientSign : Finset (Fin n) → ℝ := fun g => ∑ y ∈ g, det3Vec (r b) (r c) (r y)
    have hOrient_eq : ∀ g d, b ≠ d → c ≠ d → g = {b, c, d} →
        orientSign g = det3Vec (r b) (r c) (r d) := by
      intro g d hbd hcd hg_eq
      dsimp [orientSign]
      rw [hg_eq, hSum3 hbc hbd hcd, (hDet_self (r b) (r c)).1, (hDet_self (r b) (r c)).2,
        zero_add, zero_add]

    obtain ⟨d₀, hbd₀, hcd₀, hf₀_eq⟩ := hThirdVert f₀ hf₀_mem he_sub₀
    have hn_bc_ne : crossR3 (r b) (r c) ≠ 0 :=
      (hLin3Det (hLin_triple hbc hbd₀ hcd₀ hf₀_eq (hTri f₀ hf₀_mem).2)).2.1
    set n_bc : R3 := crossR3 (r b) (r c)
    have hn_norm_pos : 0 < ‖n_bc‖ := norm_pos_iff.mpr hn_bc_ne
    have hn_inn_pos : 0 < inner ℝ n_bc n_bc := by
      rw [real_inner_self_eq_norm_sq]; exact pow_pos hn_norm_pos 2

    have hOrient_ne : ∀ g ∈ L_e, orientSign g ≠ 0 := by
      intro g hgL
      rcases List.mem_filter.mp hgL with ⟨hg, heg_dec⟩
      obtain ⟨d, hbd, hcd, hg_eq⟩ := hThirdVert g hg (of_decide_eq_true heg_dec)
      rw [hOrient_eq g d hbd hcd hg_eq]
      exact (hLin3Det (hLin_triple hbc hbd hcd hg_eq (hTri g hg).2)).2.2

    have hUniqueSign : ∀ {g₁ g₂ : Finset (Fin n)} {σ : ℝ},
        g₁ ∈ L_e → g₂ ∈ L_e → (σ = 1 ∨ σ = -1) →
        0 < σ * orientSign g₁ → 0 < σ * orientSign g₂ → g₁ = g₂ := by
      intro g₁ g₂ σ hg₁L hg₂L hσ hpos₁ hpos₂
      rcases List.mem_filter.mp hg₁L with ⟨hg₁, he₁_dec⟩
      rcases List.mem_filter.mp hg₂L with ⟨hg₂, he₂_dec⟩
      obtain ⟨d₁, hbd₁, hcd₁, hg₁_eq⟩ := hThirdVert g₁ hg₁ (of_decide_eq_true he₁_dec)
      obtain ⟨d₂, hbd₂, hcd₂, hg₂_eq⟩ := hThirdVert g₂ hg₂ (of_decide_eq_true he₂_dec)
      rw [hOrient_eq g₁ d₁ hbd₁ hcd₁ hg₁_eq] at hpos₁
      rw [hOrient_eq g₂ d₂ hbd₂ hcd₂ hg₂_eq] at hpos₂
      set D₁ := det3Vec (r b) (r c) (r d₁)
      set D₂ := det3Vec (r b) (r c) (r d₂)
      have hD₁_ne : D₁ ≠ 0 := fun h => by rw [h, mul_zero] at hpos₁; exact lt_irrefl 0 hpos₁
      have hD₂_ne : D₂ ≠ 0 := fun h => by rw [h, mul_zero] at hpos₂; exact lt_irrefl 0 hpos₂
      have hExpand : ∀ (d : Fin n),
          let D := det3Vec (r b) (r c) (r d)
          D ≠ 0 → 0 < σ * D →
          ∃ μ_b μ_c μ_d : ℝ, 0 < μ_d ∧
            σ • n_bc = μ_b • r b + μ_c • r c + μ_d • r d := by
        intro d D hD hposD
        let μ_b := det3Vec (σ • n_bc) (r c) (r d) / D
        let μ_c := det3Vec (r b) (σ • n_bc) (r d) / D
        let μ_d := (σ * inner ℝ n_bc n_bc) / D
        have hμd_pos : 0 < μ_d := by
          dsimp [μ_d]
          rcases hσ with rfl | rfl
          · rw [one_mul] at hposD ⊢; exact div_pos hn_inn_pos hposD
          · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        refine ⟨μ_b, μ_c, μ_d, hμd_pos, ?_⟩
        apply smul_right_injective R3 hD
        dsimp only
        have hCr := hCramer (r b) (r c) (r d) (σ • n_bc)
        have hdet3 : det3Vec (r b) (r c) (σ • n_bc) = σ * inner ℝ n_bc n_bc := by
          rw [← hInner_cross, inner_smul_right]
        rw [hCr, hdet3, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        dsimp [μ_b, μ_c, μ_d]
        rw [mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD]
      obtain ⟨μ1b, μ1c, μ1d, hμ1d, hExp1⟩ := hExpand d₁ hD₁_ne hpos₁
      obtain ⟨μ2b, μ2c, μ2d, hμ2d, hExp2⟩ := hExpand d₂ hD₂_ne hpos₂
      let ε : ℝ := min (1 / (|μ1b| + |μ1c| + 1)) (1 / (|μ2b| + |μ2c| + 1))
      have h1_den : 0 < |μ1b| + |μ1c| + 1 := by positivity
      have h2_den : 0 < |μ2b| + |μ2c| + 1 := by positivity
      have hε_pos : 0 < ε := lt_min (div_pos zero_lt_one h1_den) (div_pos zero_lt_one h2_den)
      have hε_bd1 : ε * (|μ1b| + |μ1c| + 1) ≤ 1 := by
        have hle : ε ≤ 1 / (|μ1b| + |μ1c| + 1) := min_le_left _ _
        exact (le_div_iff₀ h1_den).mp hle
      have hε_bd2 : ε * (|μ2b| + |μ2c| + 1) ≤ 1 := by
        have hle : ε ≤ 1 / (|μ2b| + |μ2c| + 1) := min_le_right _ _
        exact (le_div_iff₀ h2_den).mp hle
      let u_pert : R3 := r b + r c + ε • (σ • n_bc)
      have hInCone : ∀ (g : Finset (Fin n)) (d : Fin n) (hbd : b ≠ d) (hcd : c ≠ d)
          (hg_eq : g = {b, c, d}) (μ_b μ_c μ_d : ℝ),
          0 < μ_d → ε * (|μ_b| + |μ_c| + 1) ≤ 1 →
          σ • n_bc = μ_b • r b + μ_c • r c + μ_d • r d →
          ∃ w : Fin n → ℝ, (∀ y ∈ g, 0 ≤ w y) ∧ w d = ε * μ_d ∧
            u_pert = ∑ y ∈ g, w y • r y := by
        intro g d hbd hcd hg_eq μ_b μ_c μ_d hμd hε_bd hExp
        let w : Fin n → ℝ := fun y =>
          if y = b then 1 + ε * μ_b else if y = c then 1 + ε * μ_c
          else if y = d then ε * μ_d else 0
        have hwb : w b = 1 + ε * μ_b := by simp [w]
        have hwc : w c = 1 + ε * μ_c := by simp [w, hbc.symm]
        have hwd : w d = ε * μ_d := by simp [w, hbd.symm, hcd.symm]
        have hwb_nn : 0 ≤ 1 + ε * μ_b := by
          have h1 : -|μ_b| ≤ μ_b := neg_abs_le μ_b
          nlinarith [abs_nonneg μ_c]
        have hwc_nn : 0 ≤ 1 + ε * μ_c := by
          have h1 : -|μ_c| ≤ μ_c := neg_abs_le μ_c
          nlinarith [abs_nonneg μ_b]
        have hwd_nn : 0 ≤ ε * μ_d := mul_nonneg (le_of_lt hε_pos) (le_of_lt hμd)
        refine ⟨w, ?_, hwd, ?_⟩
        · intro y hy
          rw [hg_eq] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [hwb]; exact hwb_nn
          · rcases Finset.mem_insert.mp hy' with rfl | hy''
            · rw [hwc]; exact hwc_nn
            · rw [Finset.mem_singleton.mp hy'', hwd]; exact hwd_nn
        · rw [hg_eq, hSum3 hbc hbd hcd, hwb, hwc, hwd]
          dsimp [u_pert]
          rw [hExp, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_smul, add_smul, one_smul, one_smul]
          abel
      obtain ⟨w₁, hw₁_nn, hw₁_d, hw₁_eq⟩ := hInCone g₁ d₁ hbd₁ hcd₁ hg₁_eq μ1b μ1c μ1d hμ1d hε_bd1 hExp1
      obtain ⟨w₂, hw₂_nn, _, hw₂_eq⟩ := hInCone g₂ d₂ hbd₂ hcd₂ hg₂_eq μ2b μ2c μ2d hμ2d hε_bd2 hExp2
      have hu_inter : u_pert ∈ zhRayCone r (g₁ ∩ g₂) :=
        hInter g₁ hg₁ g₂ hg₂ ⟨⟨w₁, hw₁_nn, hw₁_eq⟩, ⟨w₂, hw₂_nn, hw₂_eq⟩⟩
      rcases hu_inter with ⟨α, _, hα_eq⟩
      let α' : Fin n → ℝ := fun y => if y ∈ g₁ ∩ g₂ then α y else 0
      have hα'_sum : u_pert = ∑ y ∈ g₁, α' y • r y := by
        rw [hα_eq]
        calc ∑ y ∈ g₁ ∩ g₂, α y • r y
            = ∑ y ∈ g₁ ∩ g₂, α' y • r y :=
              Finset.sum_congr rfl (fun y hy => by dsimp only [α']; rw [ite_eq_left hy])
          _ = ∑ y ∈ g₁, α' y • r y :=
              Finset.sum_subset Finset.inter_subset_left
                (fun y _ hy => by dsimp only [α']; rw [ite_eq_right hy, zero_smul])
      have hdiff_zero : ∑ y ∈ g₁, (w₁ y - α' y) • r y = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hw₁_eq, ← hα'_sum, sub_self]
      have hd₁_eq : w₁ d₁ - α' d₁ = 0 :=
        (hTri g₁ hg₁).2 _ hdiff_zero d₁ (by rw [hg₁_eq]; simp)
      have hα'_pos : 0 < α' d₁ := by
        have : α' d₁ = ε * μ1d := by linarith [hw₁_d]
        rw [this]; exact mul_pos hε_pos hμ1d
      have hd₁_mem : d₁ ∈ g₁ ∩ g₂ := by
        by_contra hnot
        dsimp only [α'] at hα'_pos
        rw [ite_eq_right hnot] at hα'_pos
        exact lt_irrefl 0 hα'_pos
      have hd₁_g₂ : d₁ ∈ ({b, c, d₂} : Finset (Fin n)) :=
        hg₂_eq ▸ (Finset.mem_inter.mp hd₁_mem).2
      rcases Finset.mem_insert.mp hd₁_g₂ with h1 | h2
      · exact absurd h1.symm hbd₁
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact absurd h3.symm hcd₁
        · rw [hg₁_eq, hg₂_eq, Finset.mem_singleton.mp h4]

    have hLen1or2 : L_e.length = 1 ∨ L_e.length = 2 := by
      match L_e with
      | [] => exact absurd hf₀_Le List.not_mem_nil
      | [_] => exact Or.inl rfl
      | [_, _] => exact Or.inr rfl
      | g₁ :: g₂ :: g₃ :: rest =>
        exfalso
        rcases List.nodup_cons.mp hLe_nodup with ⟨hg₁_not, hnod₂⟩
        rcases List.nodup_cons.mp hnod₂ with ⟨hg₂_not, _⟩
        have hne12 : g₁ ≠ g₂ := fun h => hg₁_not (h ▸ List.mem_cons_self)
        have hne13 : g₁ ≠ g₃ := fun h => hg₁_not (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hne23 : g₂ ≠ g₃ := fun h => hg₂_not (h ▸ List.mem_cons_self)
        have hg₁L : g₁ ∈ g₁ :: g₂ :: g₃ :: rest := List.mem_cons_self
        have hg₂L : g₂ ∈ g₁ :: g₂ :: g₃ :: rest := List.mem_cons_of_mem _ List.mem_cons_self
        have hg₃L : g₃ ∈ g₁ :: g₂ :: g₃ :: rest :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hs1 : 0 < (1 : ℝ) * orientSign g₁ ∨ 0 < (-1 : ℝ) * orientSign g₁ := by
          rcases lt_or_gt_of_ne (hOrient_ne g₁ hg₁L) with hlt | hgt
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        have hs2 : 0 < (1 : ℝ) * orientSign g₂ ∨ 0 < (-1 : ℝ) * orientSign g₂ := by
          rcases lt_or_gt_of_ne (hOrient_ne g₂ hg₂L) with hlt | hgt
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        have hs3 : 0 < (1 : ℝ) * orientSign g₃ ∨ 0 < (-1 : ℝ) * orientSign g₃ := by
          rcases lt_or_gt_of_ne (hOrient_ne g₃ hg₃L) with hlt | hgt
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        rcases hs1 with h1p | h1n <;> rcases hs2 with h2p | h2n <;> rcases hs3 with h3p | h3n
        · exact hne12 (hUniqueSign hg₁L hg₂L (Or.inl rfl) h1p h2p)
        · exact hne12 (hUniqueSign hg₁L hg₂L (Or.inl rfl) h1p h2p)
        · exact hne13 (hUniqueSign hg₁L hg₃L (Or.inl rfl) h1p h3p)
        · exact hne23 (hUniqueSign hg₂L hg₃L (Or.inr rfl) h2n h3n)
        · exact hne23 (hUniqueSign hg₂L hg₃L (Or.inl rfl) h2p h3p)
        · exact hne13 (hUniqueSign hg₁L hg₃L (Or.inr rfl) h1n h3n)
        · exact hne12 (hUniqueSign hg₁L hg₂L (Or.inr rfl) h1n h2n)
        · exact hne12 (hUniqueSign hg₁L hg₂L (Or.inr rfl) h1n h2n)

    have hLen2_of_both : (∃ g_p ∈ L_e, 0 < orientSign g_p) →
        (∃ g_m ∈ L_e, orientSign g_m < 0) → L_e.length = 2 := by
      rintro ⟨g_p, hgpL, hgp⟩ ⟨g_m, hgmL, hgm⟩
      have hne_pm : g_p ≠ g_m := fun h => by rw [h] at hgp; linarith
      rcases hLen1or2 with h1 | h2
      · exfalso
        match L_e with
        | [] => simp at h1
        | [x] =>
          rw [List.mem_singleton.mp hgpL, List.mem_singleton.mp hgmL] at hne_pm
          exact hne_pm rfl
        | _ :: _ :: _ => simp at h1
      · exact h2

    let Z_other : Set R3 := ⋃ g ∈ lkTris.toFinset.filter (fun g => ¬ (e ⊆ g)), zhRayCone r g
    have hClosed_Z : IsClosed Z_other := by
      refine isClosed_biUnion_finset (fun g hg => ?_)
      have hg_mem : g ∈ lkTris := List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg)
      exact hClosed g hg_mem g Finset.Subset.rfl
    set v_star : R3 := r b + r c
    have hv_star_f₀ : v_star ∈ zhRayCone r f₀ := by
      let w : Fin n → ℝ := fun y => if y = b then 1 else if y = c then 1 else 0
      refine ⟨w, fun y _ => by dsimp [w]; split_ifs <;> norm_num, ?_⟩
      rw [hf₀_eq, hSum3 hbc hbd₀ hcd₀]
      simp [w, hbc.symm, hbd₀.symm, hcd₀.symm, v_star]
    have hv_star_not_Z : v_star ∉ Z_other := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨g, hg_filt, hv_g⟩
      rcases Finset.mem_filter.mp hg_filt with ⟨hg_tf, hnot_sub⟩
      have hg : g ∈ lkTris := List.mem_toFinset.mp hg_tf
      obtain ⟨α, _, hα_eq⟩ := hInter f₀ hf₀_mem g hg ⟨hv_star_f₀, hv_g⟩
      let α' : Fin n → ℝ := fun y => if y ∈ f₀ ∩ g then α y else 0
      have hα'_sum : v_star = ∑ y ∈ f₀, α' y • r y := by
        rw [hα_eq]
        calc ∑ y ∈ f₀ ∩ g, α y • r y
            = ∑ y ∈ f₀ ∩ g, α' y • r y :=
              Finset.sum_congr rfl (fun y hy => by dsimp only [α']; rw [ite_eq_left hy])
          _ = ∑ y ∈ f₀, α' y • r y :=
              Finset.sum_subset Finset.inter_subset_left
                (fun y _ hy => by dsimp only [α']; rw [ite_eq_right hy, zero_smul])
      rw [hf₀_eq, hSum3 hbc hbd₀ hcd₀] at hα'_sum
      have hcomb : (1 - α' b) • r b + (1 - α' c) • r c + (-α' d₀) • r d₀ = 0 := by
        rw [sub_smul, sub_smul, neg_smul, one_smul, one_smul]
        calc (r b - α' b • r b) + (r c - α' c • r c) + -(α' d₀ • r d₀)
            = v_star - (α' b • r b + α' c • r c + α' d₀ • r d₀) := by dsimp [v_star]; abel
          _ = 0 := by rw [← hα'_sum, sub_self]
      obtain ⟨hb1, hc1, _⟩ := hLin_triple hbc hbd₀ hcd₀ hf₀_eq (hTri f₀ hf₀_mem).2 _ _ _ hcomb
      have hb_mem : b ∈ f₀ ∩ g := by
        by_contra hnb
        dsimp only [α'] at hb1
        rw [ite_eq_right hnb, sub_zero] at hb1
        norm_num at hb1
      have hc_mem : c ∈ f₀ ∩ g := by
        by_contra hnc
        dsimp only [α'] at hc1
        rw [ite_eq_right hnc, sub_zero] at hc1
        norm_num at hc1
      apply hnot_sub
      rw [he_eq]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_inter.mp hb_mem).2
      · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_inter.mp hc_mem).2
    obtain ⟨δ, hδ_pos, hBall_Z⟩ :=
      Metric.isOpen_iff.mp hClosed_Z.isOpen_compl v_star hv_star_not_Z

    have hPertSign : ∀ (τ : ℝ) (g : Finset (Fin n)),
        g ∈ lkTris → |τ| * ‖n_bc‖ < δ →
        v_star + τ • n_bc ∈ zhRayCone r g →
        g ∈ L_e ∧ ((0 < τ → 0 < orientSign g) ∧ (τ < 0 → orientSign g < 0)) := by
      intro τ g hg hdist hcone
      have h_in_ball : v_star + τ • n_bc ∈ Metric.ball v_star δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact hdist
      have hnot_Z : v_star + τ • n_bc ∉ Z_other := hBall_Z h_in_ball
      have heg : e ⊆ g := by
        by_contra hnsub
        apply hnot_Z
        exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, hnsub⟩, hcone⟩
      have hgL : g ∈ L_e := List.mem_filter.mpr ⟨hg, decide_eq_true heg⟩
      obtain ⟨d, hbd, hcd, hg_eq⟩ := hThirdVert g hg heg
      rcases hcone with ⟨α, hα_nn, hα_eq⟩
      have hInn_lhs : inner ℝ n_bc (v_star + τ • n_bc) = τ * inner ℝ n_bc n_bc := by
        dsimp [v_star]
        rw [inner_add_right, inner_add_right, inner_smul_right,
          hInner_cross (r b) (r c) (r b), hInner_cross (r b) (r c) (r c),
          (hDet_self (r b) (r c)).1, (hDet_self (r b) (r c)).2, add_zero, zero_add]
      have hInn_rhs : inner ℝ n_bc (v_star + τ • n_bc) = α d * orientSign g := by
        rw [hOrient_eq g d hbd hcd hg_eq, hα_eq, r3_inner_sum_right, hg_eq, hSum3 hbc hbd hcd,
          hInner_cross (r b) (r c) (r b), hInner_cross (r b) (r c) (r c),
          hInner_cross (r b) (r c) (r d),
          (hDet_self (r b) (r c)).1, (hDet_self (r b) (r c)).2,
          mul_zero, mul_zero, zero_add, zero_add]
      have hEqProd : τ * inner ℝ n_bc n_bc = α d * orientSign g := hInn_lhs.symm.trans hInn_rhs
      have hαd_nn : 0 ≤ α d := hα_nn d (by rw [hg_eq]; simp)
      refine ⟨hgL, ?_, ?_⟩
      · intro hτ_pos
        have hprod_pos : 0 < α d * orientSign g := by
          rw [← hEqProd]; exact mul_pos hτ_pos hn_inn_pos
        by_contra hle
        linarith [mul_nonpos_of_nonneg_of_nonpos hαd_nn (not_lt.mp hle)]
      · intro hτ_neg
        have hprod_neg : α d * orientSign g < 0 := by
          rw [← hEqProd]; exact mul_neg_of_neg_of_pos hτ_neg hn_inn_pos
        by_contra hge
        linarith [mul_nonneg hαd_nn (not_lt.mp hge)]

    refine ⟨?_, ?_⟩
    · intro hCoverAll
      let ε : ℝ := δ / (2 * ‖n_bc‖)
      have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
      have hε_dist : |ε| * ‖n_bc‖ < δ := by
        rw [abs_of_pos hε_pos]
        have hcalc : ε * ‖n_bc‖ = δ / 2 := by dsimp [ε]; field_simp [ne_of_gt hn_norm_pos]
        linarith
      have hmε_dist : |-ε| * ‖n_bc‖ < δ := by rw [abs_neg]; exact hε_dist
      obtain ⟨g_p, hgp, hcone_p⟩ := hCoverAll (v_star + ε • n_bc)
      obtain ⟨g_m, hgm, hcone_m⟩ := hCoverAll (v_star + (-ε) • n_bc)
      obtain ⟨hgpL, hgp_sgn, _⟩ := hPertSign ε g_p hgp hε_dist hcone_p
      obtain ⟨hgmL, _, hgm_sgn⟩ := hPertSign (-ε) g_m hgm hmε_dist hcone_m
      exact hLen2_of_both ⟨g_p, hgpL, hgp_sgn hε_pos⟩ ⟨g_m, hgmL, hgm_sgn (by linarith)⟩
    · intro hNonnegZ hCoverHalf
      refine ⟨hLen1or2, ?_⟩
      constructor
      · intro hLen1
        by_contra hNotAll0
        push Not at hNotAll0
        rcases hNotAll0 with ⟨y₀, hy₀_e, hy₀_ne⟩
        have hrb2_nn : 0 ≤ (r b) 2 := hNonnegZ f₀ hf₀_mem b (he_sub₀ (by rw [he_eq]; simp))
        have hrc2_nn : 0 ≤ (r c) 2 := hNonnegZ f₀ hf₀_mem c (he_sub₀ (by rw [he_eq]; simp))
        have hv_star2_pos : 0 < v_star 2 := by
          change 0 < (r b) 2 + (r c) 2
          rw [he_eq] at hy₀_e
          rcases Finset.mem_insert.mp hy₀_e with rfl | hyc
          · have : 0 < (r y₀) 2 := lt_of_le_of_ne hrb2_nn hy₀_ne.symm
            linarith
          · rw [Finset.mem_singleton.mp hyc] at hy₀_ne
            have : 0 < (r c) 2 := lt_of_le_of_ne hrc2_nn hy₀_ne.symm
            linarith
        let ε : ℝ := min (δ / (2 * ‖n_bc‖)) (v_star 2 / (2 * (|n_bc 2| + 1)))
        have hden2 : 0 < 2 * (|n_bc 2| + 1) := by positivity
        have hε_pos : 0 < ε := lt_min (div_pos hδ_pos (by linarith)) (div_pos hv_star2_pos hden2)
        have hε_dist : |ε| * ‖n_bc‖ < δ := by
          rw [abs_of_pos hε_pos]
          calc ε * ‖n_bc‖ ≤ (δ / (2 * ‖n_bc‖)) * ‖n_bc‖ :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hn_norm_pos)
            _ = δ / 2 := by field_simp [ne_of_gt hn_norm_pos]
            _ < δ := by linarith
        have hmε_dist : |-ε| * ‖n_bc‖ < δ := by rw [abs_neg]; exact hε_dist
        have hε_z : ε * |n_bc 2| ≤ v_star 2 / 2 := by
          have hle : ε ≤ v_star 2 / (2 * (|n_bc 2| + 1)) := min_le_right _ _
          have hm := (le_div_iff₀ hden2).mp hle
          nlinarith [le_of_lt hε_pos]
        have hp_z : 0 ≤ (v_star + ε • n_bc) 2 := by
          change 0 ≤ v_star 2 + ε * n_bc 2
          have h1 : -|n_bc 2| ≤ n_bc 2 := neg_abs_le _
          nlinarith
        have hm_z : 0 ≤ (v_star + (-ε) • n_bc) 2 := by
          change 0 ≤ v_star 2 + (-ε) * n_bc 2
          have h1 : n_bc 2 ≤ |n_bc 2| := le_abs_self _
          nlinarith
        obtain ⟨g_p, hgp, hcone_p⟩ := hCoverHalf _ hp_z
        obtain ⟨g_m, hgm, hcone_m⟩ := hCoverHalf _ hm_z
        obtain ⟨hgpL, hgp_sgn, _⟩ := hPertSign ε g_p hgp hε_dist hcone_p
        obtain ⟨hgmL, _, hgm_sgn⟩ := hPertSign (-ε) g_m hgm hmε_dist hcone_m
        have hLen2 := hLen2_of_both ⟨g_p, hgpL, hgp_sgn hε_pos⟩ ⟨g_m, hgmL, hgm_sgn (by linarith)⟩
        omega
      · intro hAll0
        have hrb2 : (r b) 2 = 0 := hAll0 b (by rw [he_eq]; simp)
        have hrc2 : (r c) 2 = 0 := hAll0 c (by rw [he_eq]; simp)
        have hOrient_prod : ∀ g ∈ L_e, ∃ d ∈ g, orientSign g = (n_bc 2) * (r d) 2 := by
          intro g hgL
          rcases List.mem_filter.mp hgL with ⟨hg, heg_dec⟩
          obtain ⟨d, hbd, hcd, hg_eq⟩ := hThirdVert g hg (of_decide_eq_true heg_dec)
          refine ⟨d, by rw [hg_eq]; simp, ?_⟩
          rw [hOrient_eq g d hbd hcd hg_eq]
          change _ = ((r b) 0 * (r c) 1 - (r b) 1 * (r c) 0) * (r d) 2
          simp only [det3Vec, hrb2, hrc2]
          ring
        obtain ⟨d_f₀, _, hf₀_prod⟩ := hOrient_prod f₀ hf₀_Le
        have hnbc2_ne : n_bc 2 ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hf₀_prod
          exact hOrient_ne f₀ hf₀_Le hf₀_prod
        let σ : ℝ := if 0 < n_bc 2 then 1 else -1
        have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hσ_nbc2 : 0 < σ * n_bc 2 := by
          dsimp [σ]
          split_ifs with hp
          · linarith
          · have hneg : n_bc 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) hnbc2_ne
            linarith
        have hAllSameSign : ∀ g ∈ L_e, 0 < σ * orientSign g := by
          intro g hgL
          obtain ⟨d, hdg, hprod⟩ := hOrient_prod g hgL
          have hg_mem : g ∈ lkTris := (List.mem_filter.mp hgL).1
          have hrd2_nn : 0 ≤ (r d) 2 := hNonnegZ g hg_mem d hdg
          have hrd2_ne : (r d) 2 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hprod; exact hOrient_ne g hgL hprod
          have hrd2_pos : 0 < (r d) 2 := lt_of_le_of_ne hrd2_nn hrd2_ne.symm
          rw [hprod, ← mul_assoc]
          exact mul_pos hσ_nbc2 hrd2_pos
        match L_e with
        | [] => exact absurd hf₀_Le List.not_mem_nil
        | [_] => rfl
        | g₁ :: g₂ :: rest =>
          exfalso
          have hne12 : g₁ ≠ g₂ := fun h => (List.nodup_cons.mp hLe_nodup).1 (h ▸ List.mem_cons_self)
          have hg₁L : g₁ ∈ g₁ :: g₂ :: rest := List.mem_cons_self
          have hg₂L : g₂ ∈ g₁ :: g₂ :: rest := List.mem_cons_of_mem _ List.mem_cons_self
          exact hne12 (hUniqueSign hg₁L hg₂L hσ_cases (hAllSameSign g₁ hg₁L) (hAllSameSign g₂ hg₂L))

  have hFanHalfBdry : ∀ {n : ℕ} (r : Fin n → R3) (lkTris : List (Finset (Fin n))),
      lkTris ≠ [] →
      lkTris.Nodup →
      (∀ f ∈ lkTris, f.card = 3 ∧
        ∀ c : Fin n → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      (∀ f ∈ lkTris, ∀ s : Finset (Fin n), s ⊆ f → IsClosed (zhRayCone r s)) →
      (∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
        zhRayCone r f₁ ∩ zhRayCone r f₂ ⊆ zhRayCone r (f₁ ∩ f₂)) →
      (∀ f ∈ lkTris, ∀ y ∈ f, 0 ≤ (r y) 2) →
      (∀ v : R3, 0 ≤ v 2 → ∃ f ∈ lkTris, v ∈ zhRayCone r f) →
      (∃ e : Finset (Fin n), e.card = 2 ∧ (∃ f₀ ∈ lkTris, e ⊆ f₀) ∧ ∀ y ∈ e, (r y) 2 = 0) ∧
      (∀ w : Fin n, (∃ f₀ ∈ lkTris, w ∈ f₀) → (r w) 2 = 0 →
        (Finset.univ.filter (fun z : Fin n =>
          z ≠ w ∧ (r z) 2 = 0 ∧ ∃ g ∈ lkTris, ({w, z} : Finset (Fin n)) ⊆ g)).card = 2) := by
    intro n r lkTris _hLk_ne _hLk_nodup hTri hClosed hInter hNonnegZ hCoverHalf
    refine ⟨?_, ?_⟩
    · let slopes : Finset ℝ := (Finset.univ : Finset (Fin n)).image (fun y => (r y 1) / (r y 0))
      let cands : Finset ℝ := (Finset.range (n + 1)).image (fun k : ℕ => (k : ℝ))
      have hslopes_le : slopes.card ≤ n := by
        calc slopes.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Finset.card_fin n
      have hcands_eq : cands.card = n + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      obtain ⟨x₀, hx₀_sdiff⟩ :=
        Finset.sdiff_nonempty_of_card_lt_card (show slopes.card < cands.card by omega)
      have hx₀_not : x₀ ∉ slopes := (Finset.mem_sdiff.mp hx₀_sdiff).2
      let q : R3 := BraidClosure.mkR3 1 x₀ 0
      have hq0 : q 0 = 1 := rfl
      have hq1 : q 1 = x₀ := rfl
      have hq2 : q 2 = 0 := rfl
      obtain ⟨g, hg, α, hα_nn, hq_eq⟩ := hCoverHalf q (by rw [hq2])
      let S_q : Finset (Fin n) := g.filter (fun y => 0 < α y)
      have hSq_sub : S_q ⊆ g := Finset.filter_subset _ g
      have hSq_sum : q = ∑ y ∈ S_q, α y • r y := by
        rw [hq_eq]
        refine (Finset.sum_subset hSq_sub (fun y hyg hyS => ?_)).symm
        have hle : α y ≤ 0 := not_lt.mp (fun hpos => hyS (Finset.mem_filter.mpr ⟨hyg, hpos⟩))
        have h0 : α y = 0 := le_antisymm hle (hα_nn y hyg)
        rw [h0, zero_smul]
      have hSq_z0 : ∀ y ∈ S_q, (r y) 2 = 0 := by
        have hsum2 : ∑ y ∈ g, α y * (r y 2) = 0 := by
          have h := congrArg (fun v : R3 => v 2) hq_eq
          rw [hq2, r3_sum_apply] at h
          simpa only [PiLp.smul_apply, smul_eq_mul] using h.symm
        have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun y hy => mul_nonneg (hα_nn y hy) (hNonnegZ g hg y hy))).mp hsum2
        intro y hyS
        rcases Finset.mem_filter.mp hyS with ⟨hyg, hα_pos⟩
        exact (mul_eq_zero.mp (hAll0 y hyg)).resolve_left (ne_of_gt hα_pos)
      have hSq_le3 : S_q.card ≤ 3 :=
        (hTri g hg).1 ▸ Finset.card_le_card hSq_sub
      have hSq_ne0 : S_q.card ≠ 0 := by
        intro hc0
        rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hSq_sum
        have h1 : (1 : ℝ) = 0 := by rw [← hq0, hSq_sum]; rfl
        norm_num at h1
      have hSq_ne1 : S_q.card ≠ 1 := by
        intro hc1
        obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hc1
        rw [hy₀_eq, Finset.sum_singleton] at hSq_sum
        have hc0_eq : (1 : ℝ) = α y₀ * (r y₀ 0) := by
          have h := congrArg (fun v : R3 => v 0) hSq_sum
          simpa only [hq0, PiLp.smul_apply, smul_eq_mul] using h
        have hc1_eq : x₀ = α y₀ * (r y₀ 1) := by
          have h := congrArg (fun v : R3 => v 1) hSq_sum
          simpa only [hq1, PiLp.smul_apply, smul_eq_mul] using h
        have hry0_ne : r y₀ 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc0_eq; norm_num at hc0_eq
        have hx₀_div : (r y₀ 1) / (r y₀ 0) = x₀ := by
          rw [div_eq_iff hry0_ne]
          calc r y₀ 1 = 1 * r y₀ 1 := (one_mul _).symm
            _ = (α y₀ * r y₀ 0) * r y₀ 1 := by rw [← hc0_eq]
            _ = (α y₀ * r y₀ 1) * r y₀ 0 := by ring
            _ = x₀ * r y₀ 0 := by rw [← hc1_eq]
        exact hx₀_not (Finset.mem_image.mpr ⟨y₀, Finset.mem_univ y₀, hx₀_div⟩)
      have hSq_ne3 : S_q.card ≠ 3 := by
        intro hc3
        have hSq_eq_g : S_q = g := Finset.eq_of_subset_of_card_le hSq_sub (by rw [(hTri g hg).1, hc3])
        obtain ⟨a, b, d, hab, had, hbd, hg_eq⟩ := Finset.card_eq_three.mp (hTri g hg).1
        have hD_ne : det3Vec (r a) (r b) (r d) ≠ 0 :=
          (hLin3Det (hLin_triple hab had hbd hg_eq (hTri g hg).2)).2.2
        have ha2 : (r a) 2 = 0 := hSq_z0 a (by rw [hSq_eq_g, hg_eq]; simp)
        have hb2 : (r b) 2 = 0 := hSq_z0 b (by rw [hSq_eq_g, hg_eq]; simp)
        have hd2 : (r d) 2 = 0 := hSq_z0 d (by rw [hSq_eq_g, hg_eq]; simp)
        apply hD_ne
        simp [det3Vec, ha2, hb2, hd2]
      exact ⟨S_q, by omega, ⟨g, hg, hSq_sub⟩, hSq_z0⟩

    · intro w ⟨f₀, hf₀_mem, hw_f₀⟩ hrw2
      let P_set := Finset.univ.filter (fun z : Fin n =>
        z ≠ w ∧ (r z) 2 = 0 ∧ ∃ g ∈ lkTris, ({w, z} : Finset (Fin n)) ⊆ g)
      have hrw_ne : r w ≠ 0 := by
        intro h0
        let c : Fin n → ℝ := fun y => if y = w then 1 else 0
        have hsum : ∑ y ∈ f₀, c y • r y = 0 := by
          refine Finset.sum_eq_zero (fun y _ => ?_)
          dsimp [c]; split_ifs with hyw
          · rw [hyw, h0, smul_zero]
          · rw [zero_smul]
        have hc1 := (hTri f₀ hf₀_mem).2 c hsum w hw_f₀
        simp [c] at hc1
      have hrw01_ne : ¬ (r w 0 = 0 ∧ r w 1 = 0) := by
        rintro ⟨h0, h1⟩
        apply hrw_ne
        ext i; fin_cases i
        · exact h0
        · exact h1
        · exact hrw2
      set N_sq : ℝ := (r w 0) ^ 2 + (r w 1) ^ 2
      have hNsq_pos : 0 < N_sq := by
        dsimp [N_sq]
        rcases not_and_or.mp hrw01_ne with h0 | h1
        · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (r w 1)]
        · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (r w 0)]
      let n_perp : R3 := BraidClosure.mkR3 (-(r w 1)) (r w 0) 0
      have hn_perp2 : n_perp 2 = 0 := rfl
      have hn_perp_inn : inner ℝ n_perp n_perp = N_sq := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change (-(r w 1)) * (-(r w 1)) + (r w 0) * (r w 0) + (0 : ℝ) * 0 = (r w 0) ^ 2 + (r w 1) ^ 2
        ring
      have hn_perp_pos : 0 < ‖n_perp‖ := by
        have hsq : ‖n_perp‖ ^ 2 = N_sq := by
          rw [← real_inner_self_eq_norm_sq, hn_perp_inn]
        have hne : ‖n_perp‖ ≠ 0 := fun h0 => by rw [h0] at hsq; norm_num at hsq; linarith
        exact lt_of_le_of_ne (norm_nonneg _) hne.symm
      have hrw_orth : inner ℝ n_perp (r w) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change (r w 0) * (-(r w 1)) + (r w 1) * (r w 0) + (r w 2) * 0 = 0
        ring
      have hOrthoDecomp2D : ∀ v : R3, v 2 = 0 →
          N_sq • v = (inner ℝ v (r w)) • r w + (inner ℝ n_perp v) • n_perp := by
        intro v hv2
        ext i
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases i
        · change ((r w 0) ^ 2 + (r w 1) ^ 2) * v 0 =
            (r w 0 * v 0 + r w 1 * v 1 + r w 2 * v 2) * r w 0 +
            (v 0 * (-(r w 1)) + v 1 * r w 0 + v 2 * 0) * (-(r w 1))
          rw [hv2, hrw2]; ring
        · change ((r w 0) ^ 2 + (r w 1) ^ 2) * v 1 =
            (r w 0 * v 0 + r w 1 * v 1 + r w 2 * v 2) * r w 1 +
            (v 0 * (-(r w 1)) + v 1 * r w 0 + v 2 * 0) * r w 0
          rw [hv2, hrw2]; ring
        · change ((r w 0) ^ 2 + (r w 1) ^ 2) * v 2 =
            (r w 0 * v 0 + r w 1 * v 1 + r w 2 * v 2) * r w 2 +
            (v 0 * (-(r w 1)) + v 1 * r w 0 + v 2 * 0) * 0
          rw [hv2, hrw2]; ring

      let Z_notw : Set R3 := ⋃ g ∈ lkTris.toFinset.filter (fun g => w ∉ g), zhRayCone r g
      have hClosed_Znotw : IsClosed Z_notw := by
        refine isClosed_biUnion_finset (fun g hg => ?_)
        have hg_mem : g ∈ lkTris := List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg)
        exact hClosed g hg_mem g Finset.Subset.rfl
      have hrw_f₀ : r w ∈ zhRayCone r f₀ := by
        refine ⟨fun y => if y = w then 1 else 0, fun y _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp [Finset.sum_ite_eq', hw_f₀]
      have hrw_not_Z : r w ∉ Z_notw := by
        intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨g, hg_filt, hrw_g⟩
        rcases Finset.mem_filter.mp hg_filt with ⟨hg_tf, hw_not_g⟩
        have hg : g ∈ lkTris := List.mem_toFinset.mp hg_tf
        obtain ⟨α, _, hα_eq⟩ := hInter f₀ hf₀_mem g hg ⟨hrw_f₀, hrw_g⟩
        let α' : Fin n → ℝ := fun y => if y ∈ f₀ ∩ g then α y else 0
        have hα'_sum : r w = ∑ y ∈ f₀, α' y • r y := by
          rw [hα_eq]
          calc ∑ y ∈ f₀ ∩ g, α y • r y
              = ∑ y ∈ f₀ ∩ g, α' y • r y :=
                Finset.sum_congr rfl (fun y hy => by dsimp only [α']; rw [ite_eq_left hy])
            _ = ∑ y ∈ f₀, α' y • r y :=
                Finset.sum_subset Finset.inter_subset_left
                  (fun y _ hy => by dsimp only [α']; rw [ite_eq_right hy, zero_smul])
        let δ_w : Fin n → ℝ := fun y => if y = w then 1 else 0
        have hδ_sum : r w = ∑ y ∈ f₀, δ_w y • r y := by
          simp [δ_w, Finset.sum_ite_eq', hw_f₀]
        have hdiff0 : ∑ y ∈ f₀, (δ_w y - α' y) • r y = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, ← hδ_sum, ← hα'_sum, sub_self]
        have hw1 := (hTri f₀ hf₀_mem).2 _ hdiff0 w hw_f₀
        have hα'w : α' w = 1 := by simp [δ_w] at hw1; linarith
        have hw_mem : w ∈ f₀ ∩ g := by
          by_contra hnw
          dsimp only [α'] at hα'w
          rw [ite_eq_right hnw] at hα'w
          norm_num at hα'w
        exact hw_not_g (Finset.mem_inter.mp hw_mem).2
      obtain ⟨δ, hδ_pos, hBall_Znotw⟩ :=
        Metric.isOpen_iff.mp hClosed_Znotw.isOpen_compl (r w) hrw_not_Z
      let η₀ : ℝ := δ / (2 * ‖n_perp‖)
      have hη₀_pos : 0 < η₀ := div_pos hδ_pos (by linarith)

      have hBuildSide : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          ∃ (g_s : Finset (Fin n)) (z_s d_s : Fin n),
            g_s ∈ lkTris ∧
            r w + (σ * η₀) • n_perp ∈ zhRayCone r g_s ∧
            z_s ∈ P_set ∧
            0 < σ * inner ℝ n_perp (r z_s) ∧
            0 < (r d_s) 2 ∧
            g_s = {w, z_s, d_s} := by
        intro σ hσ
        have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        let v_s : R3 := r w + (σ * η₀) • n_perp
        have hvs_ball : v_s ∈ Metric.ball (r w) δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hη₀_pos]
          have hcalc : η₀ * ‖n_perp‖ = δ / 2 := by
            dsimp [η₀]; field_simp [ne_of_gt hn_perp_pos]
          linarith
        have hvs_z : v_s 2 = 0 := by
          change (r w) 2 + (σ * η₀) * (n_perp 2) = 0
          rw [hrw2, hn_perp2, mul_zero, add_zero]
        obtain ⟨g_s, hg_s, α_s, hα_nn, hvs_eq⟩ := hCoverHalf v_s (by rw [hvs_z])
        have hw_gs : w ∈ g_s := by
          by_contra hnw
          exact hBall_Znotw hvs_ball
            (Set.mem_iUnion₂.mpr ⟨g_s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_s, hnw⟩,
              ⟨α_s, hα_nn, hvs_eq⟩⟩)
        have hα_z0 : ∀ y ∈ g_s, 0 < α_s y → (r y) 2 = 0 := by
          have hsum2 : ∑ y ∈ g_s, α_s y * (r y 2) = 0 := by
            have h := congrArg (fun v : R3 => v 2) hvs_eq
            rw [hvs_z, r3_sum_apply] at h
            simpa only [PiLp.smul_apply, smul_eq_mul] using h.symm
          have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun y hy => mul_nonneg (hα_nn y hy) (hNonnegZ g_s hg_s y hy))).mp hsum2
          intro y hy hpos
          exact (mul_eq_zero.mp (hAll0 y hy)).resolve_left (ne_of_gt hpos)
        have hInn_pos : 0 < ∑ y ∈ g_s, α_s y * (σ * inner ℝ n_perp (r y)) := by
          have h1 : inner ℝ n_perp v_s = (σ * η₀) * N_sq := by
            dsimp [v_s]
            rw [inner_add_right, inner_smul_right, hrw_orth, hn_perp_inn, zero_add]
          have h2 : inner ℝ n_perp v_s = ∑ y ∈ g_s, α_s y * inner ℝ n_perp (r y) := by
            rw [hvs_eq, r3_inner_sum_right]
          have h3 : σ * (∑ y ∈ g_s, α_s y * inner ℝ n_perp (r y)) = η₀ * N_sq := by
            rw [← h2, h1]
            calc σ * (σ * η₀ * N_sq) = (σ * σ) * (η₀ * N_sq) := by ring
              _ = η₀ * N_sq := by rw [hσ_sq, one_mul]
          have h4 : σ * (∑ y ∈ g_s, α_s y * inner ℝ n_perp (r y)) =
              ∑ y ∈ g_s, α_s y * (σ * inner ℝ n_perp (r y)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y _ => by ring)
          rw [← h4, h3]
          exact mul_pos hη₀_pos hNsq_pos
        have hex_z : ∃ z_s ∈ g_s, 0 < α_s z_s * (σ * inner ℝ n_perp (r z_s)) := by
          by_contra hall_le
          push Not at hall_le
          linarith [Finset.sum_nonpos hall_le]
        obtain ⟨z_s, hzs_gs, hzs_prod⟩ := hex_z
        have hα_zs_pos : 0 < α_s z_s := by
          rcases lt_or_eq_of_le (hα_nn z_s hzs_gs) with hp | h0
          · exact hp
          · rw [← h0, zero_mul] at hzs_prod; exact absurd hzs_prod (lt_irrefl 0)
        have hzs_sgn : 0 < σ * inner ℝ n_perp (r z_s) := by
          by_contra hle
          linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα_zs_pos) (not_lt.mp hle)]
        have hzs_z0 : (r z_s) 2 = 0 := hα_z0 z_s hzs_gs hα_zs_pos
        have hzs_ne_w : z_s ≠ w := fun hEq => by
          rw [hEq, hrw_orth, mul_zero] at hzs_sgn; exact lt_irrefl 0 hzs_sgn
        have hzs_er : z_s ∈ g_s.erase w := Finset.mem_erase.mpr ⟨hzs_ne_w, hzs_gs⟩
        have hcard1 : ((g_s.erase w).erase z_s).card = 1 := by
          rw [Finset.card_erase_of_mem hzs_er, Finset.card_erase_of_mem hw_gs, (hTri g_s hg_s).1]
        obtain ⟨d_s, hds_eq⟩ := Finset.card_eq_one.mp hcard1
        have hds_mem : d_s ∈ (g_s.erase w).erase z_s := by rw [hds_eq]; simp
        have hds_ne_z : d_s ≠ z_s := (Finset.mem_erase.mp hds_mem).1
        have hds_erw : d_s ∈ g_s.erase w := (Finset.mem_erase.mp hds_mem).2
        have hds_ne_w : d_s ≠ w := (Finset.mem_erase.mp hds_erw).1
        have hds_gs : d_s ∈ g_s := (Finset.mem_erase.mp hds_erw).2
        have hgs_eq : g_s = {w, z_s, d_s} := by
          have hsub : ({w, z_s, d_s} : Finset (Fin n)) ⊆ g_s := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hw_gs
            · rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact hzs_gs
              · rw [Finset.mem_singleton.mp hx'']; exact hds_gs
          have hcard3 : ({w, z_s, d_s} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hzs_ne_w.symm, hds_ne_w.symm]),
              Finset.card_insert_of_notMem (by simp [hds_ne_z.symm]), Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [(hTri g_s hg_s).1, hcard3])).symm
        have hds_z_pos : 0 < (r d_s) 2 := by
          have hnn := hNonnegZ g_s hg_s d_s hds_gs
          rcases lt_or_eq_of_le hnn with hp | h0
          · exact hp
          · exfalso
            have hD_ne := (hLin3Det (hLin_triple hzs_ne_w.symm hds_ne_w.symm hds_ne_z.symm
              hgs_eq (hTri g_s hg_s).2)).2.2
            apply hD_ne
            simp [det3Vec, hrw2, hzs_z0, ← h0]
        have hzs_P : z_s ∈ P_set := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z_s, hzs_ne_w, hzs_z0, g_s, hg_s, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hw_gs
          · rw [Finset.mem_singleton.mp hx']; exact hzs_gs
        exact ⟨g_s, z_s, d_s, hg_s, ⟨α_s, hα_nn, hvs_eq⟩, hzs_P, hzs_sgn, hds_z_pos, hgs_eq⟩

      have hUniqueRay : ∀ (z : Fin n) (σ : ℝ) (g_s : Finset (Fin n)) (z_s d_s : Fin n),
          z ∈ P_set → (σ = 1 ∨ σ = -1) →
          0 < σ * inner ℝ n_perp (r z) →
          g_s ∈ lkTris →
          r w + (σ * η₀) • n_perp ∈ zhRayCone r g_s →
          0 < (r d_s) 2 →
          g_s = {w, z_s, d_s} →
          z = z_s := by
        intro z σ g_s z_s d_s hz_P hσ hKz_pos hg_s hvs_cone hds_z_pos hgs_eq
        rcases Finset.mem_filter.mp hz_P with ⟨_, hzw, hrz2, g, hg, hwz_g⟩
        have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        set K_z : ℝ := σ * inner ℝ n_perp (r z)
        have hKz_ne : K_z ≠ 0 := ne_of_gt hKz_pos
        set M_zw : ℝ := inner ℝ (r z) (r w)
        have hExp_n : σ • n_perp = (N_sq / K_z) • r z - (M_zw / K_z) • r w := by
          apply smul_right_injective R3 hKz_ne
          dsimp only
          rw [smul_sub, smul_smul, smul_smul, smul_smul,
            mul_div_cancel₀ _ hKz_ne, mul_div_cancel₀ _ hKz_ne]
          have hσK : K_z * σ = inner ℝ n_perp (r z) := by
            dsimp [K_z]
            calc (σ * inner ℝ n_perp (r z)) * σ = (σ * σ) * inner ℝ n_perp (r z) := by ring
              _ = inner ℝ n_perp (r z) := by rw [hσ_sq, one_mul]
          rw [hσK]
          have h2d := hOrthoDecomp2D (r z) hrz2
          dsimp [M_zw]; rw [h2d]; abel
        let η' : ℝ := min η₀ (K_z / (2 * (|M_zw| + 1)))
        have hden : 0 < 2 * (|M_zw| + 1) := by positivity
        have hη'_pos : 0 < η' := lt_min hη₀_pos (div_pos hKz_pos hden)
        have hη'_le : η' ≤ η₀ := min_le_left _ _
        have hη'_M : η' * |M_zw| < K_z := by
          have hle : η' ≤ K_z / (2 * (|M_zw| + 1)) := min_le_right _ _
          have hm := (le_div_iff₀ hden).mp hle
          nlinarith [le_of_lt hη'_pos]
        let u' : R3 := r w + η' • (σ • n_perp)
        have hu'_gs : u' ∈ zhRayCone r g_s := by
          rcases hvs_cone with ⟨α_s, hαs_nn, hvs_eq⟩
          let θ : ℝ := η' / η₀
          have hθ_nn : 0 ≤ θ := div_nonneg (le_of_lt hη'_pos) (le_of_lt hη₀_pos)
          have h1θ_nn : 0 ≤ 1 - θ := by
            have hle1 : θ ≤ 1 := (div_le_one hη₀_pos).mpr hη'_le
            linarith
          have hw_gs : w ∈ g_s := by rw [hgs_eq]; simp
          let β : Fin n → ℝ := fun y => (if y = w then 1 - θ else 0) + θ * α_s y
          refine ⟨β, fun y hy => ?_, ?_⟩
          · dsimp [β]
            refine add_nonneg ?_ (mul_nonneg hθ_nn (hαs_nn y hy))
            split_ifs <;> [exact h1θ_nn; exact le_rfl]
          · have hsum_β : (∑ y ∈ g_s, β y • r y) =
                (1 - θ) • r w + θ • (r w + (σ * η₀) • n_perp) := by
              simp only [β, add_smul, Finset.sum_add_distrib]
              have hs1 : (∑ y ∈ g_s, (if y = w then 1 - θ else 0) • r y) = (1 - θ) • r w := by
                have hite : ∀ y, (if y = w then 1 - θ else (0 : ℝ)) • r y =
                    if y = w then (1 - θ) • r w else 0 := by
                  intro y; split_ifs with h <;> simp [h]
                simp [hite, Finset.sum_ite_eq', hw_gs]
              have hs2 : (∑ y ∈ g_s, (θ * α_s y) • r y) = θ • (r w + (σ * η₀) • n_perp) := by
                rw [hvs_eq, Finset.smul_sum]
                exact Finset.sum_congr rfl (fun y _ => mul_smul θ (α_s y) (r y))
              rw [hs1, hs2]
            rw [hsum_β]
            dsimp [u', θ]
            rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul]
            have hmul : (η' / η₀) * (σ * η₀) = η' * σ := by
              field_simp [ne_of_gt hη₀_pos]
            rw [hmul]
            abel
        let cw : ℝ := 1 - η' * (M_zw / K_z)
        let cz : ℝ := η' * (N_sq / K_z)
        have hcw_nn : 0 ≤ cw := by
          dsimp [cw]
          rw [← mul_div_assoc]
          have hlt1 : (η' * M_zw) / K_z < 1 := by
            rw [div_lt_one hKz_pos]
            exact lt_of_le_of_lt (by nlinarith [le_abs_self M_zw, le_of_lt hη'_pos]) hη'_M
          linarith
        have hcz_pos : 0 < cz := mul_pos hη'_pos (div_pos hNsq_pos hKz_pos)
        let γ : Fin n → ℝ := fun y => if y = w then cw else if y = z then cz else 0
        have hu'_g : u' = ∑ y ∈ g, γ y • r y := by
          have hw_g : w ∈ g := hwz_g (by simp)
          have hz_g : z ∈ g := hwz_g (by simp)
          have hsub_wz : ({w, z} : Finset (Fin n)) ⊆ g := hwz_g
          have hsum_wz : ∑ y ∈ g, γ y • r y = ∑ y ∈ ({w, z} : Finset (Fin n)), γ y • r y := by
            refine (Finset.sum_subset hsub_wz (fun y _ hy => ?_)).symm
            have hyw : y ≠ w := fun h => hy (by rw [h]; simp)
            have hyz : y ≠ z := fun h => hy (by rw [h]; simp)
            simp [γ, hyw, hyz]
          rw [hsum_wz, Finset.sum_pair hzw.symm]
          simp only [γ, ↓reduceIte, hzw]
          dsimp [u', cw, cz]
          rw [hExp_n, smul_sub, smul_smul, smul_smul, sub_smul, one_smul]
          abel
        have hu'_cone_g : u' ∈ zhRayCone r g := by
          refine ⟨γ, fun y _ => ?_, hu'_g⟩
          dsimp [γ]
          split_ifs
          · exact hcw_nn
          · exact le_of_lt hcz_pos
          · exact le_rfl
        obtain ⟨ξ, _, hξ_eq⟩ := hInter g hg g_s hg_s ⟨hu'_cone_g, hu'_gs⟩
        let ξ' : Fin n → ℝ := fun y => if y ∈ g ∩ g_s then ξ y else 0
        have hξ'_sum : u' = ∑ y ∈ g, ξ' y • r y := by
          rw [hξ_eq]
          calc ∑ y ∈ g ∩ g_s, ξ y • r y
              = ∑ y ∈ g ∩ g_s, ξ' y • r y :=
                Finset.sum_congr rfl (fun y hy => by dsimp only [ξ']; rw [ite_eq_left hy])
            _ = ∑ y ∈ g, ξ' y • r y :=
                Finset.sum_subset Finset.inter_subset_left
                  (fun y _ hy => by dsimp only [ξ']; rw [ite_eq_right hy, zero_smul])
        have hdiff0 : ∑ y ∈ g, (γ y - ξ' y) • r y = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, ← hu'_g, ← hξ'_sum, sub_self]
        have hz_zero := (hTri g hg).2 _ hdiff0 z (hwz_g (by simp))
        have hγz : γ z = cz := by simp [γ, hzw]
        have hξ'z_pos : 0 < ξ' z := by linarith [hcz_pos]
        have hz_mem_inter : z ∈ g ∩ g_s := by
          by_contra hnot
          dsimp only [ξ'] at hξ'z_pos
          rw [ite_eq_right hnot] at hξ'z_pos
          exact lt_irrefl 0 hξ'z_pos
        have hz_gs : z ∈ ({w, z_s, d_s} : Finset (Fin n)) :=
          hgs_eq ▸ (Finset.mem_inter.mp hz_mem_inter).2
        rcases Finset.mem_insert.mp hz_gs with h1 | h2
        · exact absurd h1 hzw
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · exact h3
          · exfalso
            rw [Finset.mem_singleton.mp h4] at hrz2
            linarith

      obtain ⟨gp, zp, dp, hgp, hvp_cone, hzp_P, hzp_sgn, hdp_z, hgp_eq⟩ :=
        hBuildSide 1 (Or.inl rfl)
      obtain ⟨gm, zm, dm, hgm, hvm_cone, hzm_P, hzm_sgn, hdm_z, hgm_eq⟩ :=
        hBuildSide (-1) (Or.inr rfl)
      have hzp_ne_zm : zp ≠ zm := fun hEq => by
        rw [hEq] at hzp_sgn; linarith
      have hP_eq : P_set = {zp, zm} := by
        ext z
        constructor
        · intro hz_P
          rcases Finset.mem_filter.mp hz_P with ⟨_, hzw, hrz2, g, hg, hwz_g⟩
          have hInn_ne : inner ℝ n_perp (r z) ≠ 0 := by
            intro h0
            have h2d := hOrthoDecomp2D (r z) hrz2
            rw [h0, zero_smul, add_zero] at h2d
            let c : Fin n → ℝ := fun y =>
              if y = z then N_sq else if y = w then -inner ℝ (r z) (r w) else 0
            have hsum0 : ∑ y ∈ g, c y • r y = 0 := by
              have hsub_wz : ({w, z} : Finset (Fin n)) ⊆ g := hwz_g
              have hsum_wz : ∑ y ∈ g, c y • r y = ∑ y ∈ ({w, z} : Finset (Fin n)), c y • r y := by
                refine (Finset.sum_subset hsub_wz (fun y _ hy => ?_)).symm
                have hyw : y ≠ w := fun h => hy (by rw [h]; simp)
                have hyz : y ≠ z := fun h => hy (by rw [h]; simp)
                simp [c, hyw, hyz]
              rw [hsum_wz, Finset.sum_pair hzw.symm]
              simp only [c, ↓reduceIte, hzw.symm, neg_smul]
              rw [h2d]; abel
            have hcz0 := (hTri g hg).2 c hsum0 z (hwz_g (by simp))
            simp [c] at hcz0
            linarith
          rcases lt_or_gt_of_ne hInn_ne with hneg | hpos
          · have hz_eq := hUniqueRay z (-1) gm zm dm hz_P (Or.inr rfl) (by linarith)
              hgm hvm_cone hdm_z hgm_eq
            rw [hz_eq]; simp
          · have hz_eq := hUniqueRay z 1 gp zp dp hz_P (Or.inl rfl) (by linarith)
              hgp hvp_cone hdp_z hgp_eq
            rw [hz_eq]; simp
        · intro hz_pair
          rcases Finset.mem_insert.mp hz_pair with rfl | hzm
          · exact hzp_P
          · rw [Finset.mem_singleton.mp hzm]; exact hzm_P
      change P_set.card = 2
      rw [hP_eq, Finset.card_pair hzp_ne_zm]

  let lkTrisOf (u : Fin K_raw.n) : List (Finset (Fin K_raw.n)) :=
    (K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})

  have hTetLkLen : ∀ (u : Fin K_raw.n) (f : Finset (Fin K_raw.n)), u ∈ f →
      (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length =
        ((lkTrisOf u).filter (fun g => decide (f \ {u} ⊆ g))).length := by
    intro u f hu
    dsimp [lkTrisOf]
    rw [List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (List.filter_congr (fun t _ => ?_))
    rw [Function.comp_apply]
    suffices hiff : (f ⊆ tetFinset t) ↔ (f \ {u} ⊆ tetFinset t \ {u} ∧ u ∈ tetFinset t) by
      by_cases h1 : f \ {u} ⊆ tetFinset t \ {u} <;> by_cases h2 : u ∈ tetFinset t <;>
        simp [hiff, h1, h2]
    constructor
    · intro hsub
      refine ⟨fun x hx => ?_, hsub hu⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxf, hxnot⟩
      exact Finset.mem_sdiff.mpr ⟨hsub hxf, hxnot⟩
    · rintro ⟨hsub, hut⟩ x hxf
      by_cases hxu : x = u
      · exact hxu ▸ hut
      · exact (Finset.mem_sdiff.mp
          (hsub (Finset.mem_sdiff.mpr ⟨hxf, Finset.notMem_singleton.mpr hxu⟩))).1

  have hCone2 : ∀ f : Finset (Fin K_raw.n), f.card = 3 → K_raw.isSimplexOf f →
      ((K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
       (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      (∀ u ∈ f, K_raw.isBdryFace f ↔
        (K_raw.baseVert u ∈ M.bdryCarrier ∧ ∀ y ∈ f, (zhRayVec K_raw u y) 2 = 0)) := by
    intro f hf3 ⟨hf_ne, t₀, ht₀, hf_sub₀⟩
    have hPerVert : ∀ u ∈ f,
        let len := (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length
        (len = 1 ∨ len = 2) ∧
        (len = 1 ↔ (K_raw.baseVert u ∈ M.bdryCarrier ∧ ∀ y ∈ f, (zhRayVec K_raw u y) 2 = 0)) := by
      intro u hu len
      obtain ⟨hLk_ne, hLk_nd, hTri_u, hCl_u, hInt_u, hCovAll_u, hCovHalf_u⟩ := hCone1 u
      let e := f \ {u}
      have hu_not_e : u ∉ e := by simp [e]
      have hIns_e : insert u e = f := by
        ext x; by_cases hxu : x = u <;> simp [e, hxu, hu]
      have he2 : e.card = 2 := by
        have hc3 := hf3
        rw [← hIns_e, Finset.card_insert_of_notMem hu_not_e] at hc3
        omega
      have heg₀ : ∃ g₀ ∈ lkTrisOf u, e ⊆ g₀ := by
        refine ⟨tetFinset t₀ \ {u}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true (hf_sub₀ hu)⟩, rfl⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxf, hxnot⟩
          exact Finset.mem_sdiff.mpr ⟨hf_sub₀ hxf, hxnot⟩
      have hTri_u' : ∀ g ∈ lkTrisOf u, g.card = 3 ∧
          ∀ c : Fin K_raw.n → ℝ, (∑ y ∈ g, c y • zhRayVec K_raw u y = 0) → ∀ y ∈ g, c y = 0 :=
        fun g hg => ⟨(hTri_u g hg).1, (hTri_u g hg).2.2⟩
      obtain ⟨hFullMult, hHalfMult⟩ :=
        hFanFaceMult (zhRayVec K_raw u) (lkTrisOf u) hLk_ne hLk_nd hTri_u' hCl_u hInt_u e he2 heg₀
      have hLenEq : len = ((lkTrisOf u).filter (fun g => decide (e ⊆ g))).length :=
        hTetLkLen u f hu
      have hRayZ_iff : (∀ y ∈ e, (zhRayVec K_raw u y) 2 = 0) ↔
          (∀ y ∈ f, (zhRayVec K_raw u y) 2 = 0) := by
        constructor
        · intro he_z y hyf
          by_cases hyu : y = u
          · rw [hyu]; simp [zhRayVec]
          · exact he_z y (Finset.mem_sdiff.mpr ⟨hyf, Finset.notMem_singleton.mpr hyu⟩)
        · intro hf_z y hye
          exact hf_z y (Finset.mem_sdiff.mp hye).1
      by_cases hbu : K_raw.baseVert u ∈ M.bdryCarrier
      · obtain ⟨hNN, hCH⟩ := hCovHalf_u hbu
        obtain ⟨h12, h1_iff⟩ := hHalfMult hNN hCH
        rw [← hLenEq] at h12 h1_iff
        exact ⟨h12, by rw [h1_iff, hRayZ_iff]; exact ⟨fun h => ⟨hbu, h⟩, fun h => h.2⟩⟩
      · have h2 := hFullMult (hCovAll_u hbu)
        rw [← hLenEq] at h2
        refine ⟨Or.inr h2, ?_⟩
        rw [h2]
        exact ⟨fun h => by norm_num at h, fun h => absurd h.1 hbu⟩
    obtain ⟨u₀, hu₀⟩ := hf_ne
    refine ⟨(hPerVert u₀ hu₀).1, fun u hu => ?_⟩
    dsimp [ZHLoopMan3.isBdryFace]
    rw [← (hPerVert u hu).2]
    exact ⟨fun h => h.2, fun h => ⟨hf3, h⟩⟩

  have hCone3 : ∀ u : Fin K_raw.n,
      (∃ f : Finset (Fin K_raw.n), K_raw.isBdryFace f ∧ u ∈ f) ↔
        K_raw.baseVert u ∈ M.bdryCarrier := by
    intro u
    constructor
    · rintro ⟨f, ⟨hf3, hlen1⟩, hu⟩
      have hpos : 0 < (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
        rw [hlen1]; norm_num
      obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
      rcases List.mem_filter.mp ht_filt with ⟨ht, hf_dec⟩
      have hSimp : K_raw.isSimplexOf f := ⟨⟨u, hu⟩, t, ht, of_decide_eq_true hf_dec⟩
      exact (((hCone2 f hf3 hSimp).2 u hu).mp ⟨hf3, hlen1⟩).1
    · intro hbu
      obtain ⟨hLk_ne, hLk_nd, hTri_u, hCl_u, hInt_u, _, hCovHalf_u⟩ := hCone1 u
      obtain ⟨hNN, hCH⟩ := hCovHalf_u hbu
      have hTri_u' : ∀ g ∈ lkTrisOf u, g.card = 3 ∧
          ∀ c : Fin K_raw.n → ℝ, (∑ y ∈ g, c y • zhRayVec K_raw u y = 0) → ∀ y ∈ g, c y = 0 :=
        fun g hg => ⟨(hTri_u g hg).1, (hTri_u g hg).2.2⟩
      obtain ⟨⟨e, he2, ⟨g₀, hg₀, he_g₀⟩, he_z0⟩, _⟩ :=
        hFanHalfBdry (zhRayVec K_raw u) (lkTrisOf u) hLk_ne hLk_nd hTri_u' hCl_u hInt_u hNN hCH
      rcases List.mem_map.mp hg₀ with ⟨t₀, ht₀_filt, rfl⟩
      rcases List.mem_filter.mp ht₀_filt with ⟨ht₀, hu_dec⟩
      have hu_t₀ : u ∈ tetFinset t₀ := of_decide_eq_true hu_dec
      have hu_not_e : u ∉ e := fun hue => by
        have := he_g₀ hue; simp at this
      let f := insert u e
      have hf3 : f.card = 3 := by
        dsimp [f]; rw [Finset.card_insert_of_notMem hu_not_e, he2]
      have hf_sub : f ⊆ tetFinset t₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact hu_t₀
        · exact (Finset.mem_sdiff.mp (he_g₀ hxe)).1
      have hSimp : K_raw.isSimplexOf f :=
        ⟨⟨u, Finset.mem_insert_self u e⟩, t₀, ht₀, hf_sub⟩
      have hf_bdry : K_raw.isBdryFace f := by
        refine ((hCone2 f hf3 hSimp).2 u (Finset.mem_insert_self u e)).mpr ⟨hbu, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hye
        · simp [zhRayVec]
        · exact he_z0 y hye
      exact ⟨f, hf_bdry, Finset.mem_insert_self u e⟩

  have hCone4 : ∀ u : Fin K_raw.n, K_raw.baseVert u ∈ M.bdryCarrier →
      ∀ w : Fin K_raw.n, w ≠ u → K_raw.isSimplexOf ({u, w} : Finset (Fin K_raw.n)) →
        (zhRayVec K_raw u w) 2 = 0 →
        (Finset.univ.filter (fun z : Fin K_raw.n =>
          ({u, w, z} : Finset (Fin K_raw.n)).card = 3 ∧
          (K_raw.tets.filter (fun t =>
            decide (({u, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t))).length = 1)).card = 2 := by
    intro u hbu w hwu ⟨_, t₀, ht₀, huw_sub⟩ hrw2
    obtain ⟨hLk_ne, hLk_nd, hTri_u, hCl_u, hInt_u, _, hCovHalf_u⟩ := hCone1 u
    obtain ⟨hNN, hCH⟩ := hCovHalf_u hbu
    have hTri_u' : ∀ g ∈ lkTrisOf u, g.card = 3 ∧
        ∀ c : Fin K_raw.n → ℝ, (∑ y ∈ g, c y • zhRayVec K_raw u y = 0) → ∀ y ∈ g, c y = 0 :=
      fun g hg => ⟨(hTri_u g hg).1, (hTri_u g hg).2.2⟩
    have hu_t₀ : u ∈ tetFinset t₀ := huw_sub (by simp)
    have hw_t₀ : w ∈ tetFinset t₀ := huw_sub (by simp)
    have hw_in_lk : ∃ f₀ ∈ lkTrisOf u, w ∈ f₀ :=
      ⟨tetFinset t₀ \ {u},
       List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hu_t₀⟩, rfl⟩,
       Finset.mem_sdiff.mpr ⟨hw_t₀, Finset.notMem_singleton.mpr hwu⟩⟩
    have hCard2 := (hFanHalfBdry (zhRayVec K_raw u) (lkTrisOf u) hLk_ne hLk_nd
      hTri_u' hCl_u hInt_u hNN hCH).2 w hw_in_lk hrw2
    have hCongr : Finset.univ.filter (fun z : Fin K_raw.n =>
          ({u, w, z} : Finset (Fin K_raw.n)).card = 3 ∧
          (K_raw.tets.filter (fun t =>
            decide (({u, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t))).length = 1) =
        Finset.univ.filter (fun z : Fin K_raw.n =>
          z ≠ w ∧ (zhRayVec K_raw u z) 2 = 0 ∧
          ∃ g ∈ lkTrisOf u, ({w, z} : Finset (Fin K_raw.n)) ⊆ g) := by
      refine Finset.filter_congr (fun z _ => ?_)
      let f := ({u, w, z} : Finset (Fin K_raw.n))
      constructor
      · rintro ⟨hf3, hlen1⟩
        have hzw : z ≠ w := by
          intro hEq
          have hf3' : ({u, w, z} : Finset (Fin K_raw.n)).card = 3 := hf3
          rw [hEq, show ({u, w, w} : Finset (Fin K_raw.n)) = {u, w} by ext x; simp] at hf3'
          have hle := Finset.card_insert_le u ({w} : Finset (Fin K_raw.n))
          simp only [Finset.card_singleton] at hle
          omega
        have hzu : z ≠ u := by
          intro hEq
          have hf3' : ({u, w, z} : Finset (Fin K_raw.n)).card = 3 := hf3
          rw [hEq, show ({u, w, u} : Finset (Fin K_raw.n)) = {u, w} by ext x; simp [or_comm]] at hf3'
          have hle := Finset.card_insert_le u ({w} : Finset (Fin K_raw.n))
          simp only [Finset.card_singleton] at hle
          omega
        have hpos : 0 < (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
          rw [hlen1]; norm_num
        obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
        rcases List.mem_filter.mp ht_filt with ⟨ht, hf_dec⟩
        have hf_sub : f ⊆ tetFinset t := of_decide_eq_true hf_dec
        have hSimp : K_raw.isSimplexOf f := ⟨⟨u, by simp [f]⟩, t, ht, hf_sub⟩
        have hrz2 : (zhRayVec K_raw u z) 2 = 0 :=
          (((hCone2 f hf3 hSimp).2 u (by simp [f])).mp ⟨hf3, hlen1⟩).2 z (by simp [f])
        refine ⟨hzw, hrz2, tetFinset t \ {u},
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hf_sub (by simp [f]))⟩, rfl⟩,
          ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_sdiff.mpr ⟨hf_sub (by simp [f]), Finset.notMem_singleton.mpr hwu⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_sdiff.mpr ⟨hf_sub (by simp [f]), Finset.notMem_singleton.mpr hzu⟩
      · rintro ⟨hzw, hrz2, g, hg, hwz_g⟩
        rcases List.mem_map.mp hg with ⟨t, ht_filt, rfl⟩
        rcases List.mem_filter.mp ht_filt with ⟨ht, hu_dec⟩
        have hu_t : u ∈ tetFinset t := of_decide_eq_true hu_dec
        have hz_sdiff : z ∈ tetFinset t \ {u} := hwz_g (by simp)
        have hzu : z ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hz_sdiff).2
        have hf3 : f.card = 3 := by
          dsimp [f]
          rw [Finset.card_insert_of_notMem (by simp [hwu.symm, hzu.symm]),
            Finset.card_pair hzw.symm]
        have hf_sub : f ⊆ tetFinset t := by
          intro x hx
          dsimp [f] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu_t
          · exact (Finset.mem_sdiff.mp (hwz_g hx')).1
        have hSimp : K_raw.isSimplexOf f := ⟨⟨u, by simp [f]⟩, t, ht, hf_sub⟩
        have hf_bdry : K_raw.isBdryFace f := by
          refine ((hCone2 f hf3 hSimp).2 u (by simp [f])).mpr ⟨hbu, fun y hy => ?_⟩
          dsimp [f] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · simp [zhRayVec]
          · rcases Finset.mem_insert.mp hy' with rfl | hy''
            · exact hrw2
            · rw [Finset.mem_singleton.mp hy'']; exact hrz2
        exact hf_bdry
    rw [hCongr]
    exact hCard2

  have hConeSpec : ZHStarConeGeomSpec M K_raw := ⟨hCone1, hCone2, hCone3, hCone4⟩

  have hBV_mem : ∀ y : Fin K_raw.n, K_raw.baseVert y ∈ M.carrier := by
    intro y
    obtain ⟨t_y, ht_y, hy_t⟩ := hVert_cov y
    let δ_y : Fin K_raw.n → ℝ := fun i => if i = y then 1 else 0
    have hδ_carr : δ_y ∈ K_raw.carrier := by
      refine ⟨t_y, ht_y, fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp [δ_y]; split_ifs <;> norm_num
      · simp [δ_y]
      · have hiy : i ≠ y := fun h => hi (h ▸ hy_t)
        simp [δ_y, hiy]
    have hmap_δ : K_raw.baseMap δ_y = K_raw.baseVert y := by
      ext j
      simp only [ZHLoopMan3.baseMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        δ_y, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    apply hC₀_sub
    rw [← hImg_base, ← hmap_δ]
    exact ⟨δ_y, hδ_carr, rfl⟩

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin K_raw.n)} {w : Fin K_raw.n → ℝ},
      s₁ ⊆ s₂ → w ∈ simplexCarrier K_raw.n s₁ → w ∈ simplexCarrier K_raw.n s₂ :=
    fun hsub hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hi₁ => hi (hsub hi₁))⟩

  refine ⟨hConeSpec, fun w hw_carr => ?_⟩
  constructor
  · intro hbw_bdry
    rcases hw_carr with ⟨t, ht, hw_t⟩
    rcases hw_t with ⟨hw_nn, hw_sum, hw_out⟩
    rcases hbw_bdry with ⟨f_M, hf_M_bdry, hbw_fM⟩
    let S : Finset (Fin K_raw.n) := (tetFinset t).filter (fun y => 0 < w y)
    have hS_sub : S ⊆ tetFinset t := Finset.filter_subset _ _
    have hw_S : w ∈ simplexCarrier K_raw.n S := by
      refine ⟨hw_nn, hw_sum, fun i hi => ?_⟩
      by_cases hit : i ∈ tetFinset t
      · have hle : w i ≤ 0 := not_lt.mp (fun hp => hi (Finset.mem_filter.mpr ⟨hit, hp⟩))
        exact le_antisymm hle (hw_nn i)
      · exact hw_out i hit
    have hS_ne : S.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have h0 : (∑ i : Fin K_raw.n, w i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hw_S.2.2 i (by rw [hEmpty]; simp))
      linarith
    obtain ⟨u₀, hu₀_S⟩ := hS_ne
    have hu₀_t : u₀ ∈ tetFinset t := hS_sub hu₀_S
    have hwu₀_pos : 0 < w u₀ := (Finset.mem_filter.mp hu₀_S).2
    have hw_star_u₀ : w ∈ K_raw.closedStar u₀ := ⟨t, ht, hu₀_t, hw_nn, hw_sum, hw_out⟩

    have hbu₀ : K_raw.baseVert u₀ ∈ M.bdryCarrier := by
      rcases hBV_mem u₀ with ⟨_, _, hbv₀_nn, hbv₀_sum, _⟩
      refine ⟨f_M, hf_M_bdry, hbv₀_nn, hbv₀_sum, fun j hj_not => ?_⟩
      have hsum_j : ∑ i : Fin K_raw.n, w i * K_raw.baseVert i j = 0 := by
        have hj0 := hbw_fM.2.2 j hj_not
        simpa only [ZHLoopMan3.baseMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj0
      have hall_nn : ∀ i ∈ (Finset.univ : Finset (Fin K_raw.n)), 0 ≤ w i * K_raw.baseVert i j := by
        intro i _
        rcases hBV_mem i with ⟨_, _, hbvi_nn, _, _⟩
        exact mul_nonneg (hw_nn i) (hbvi_nn j)
      have hu₀_mul0 := (Finset.sum_eq_zero_iff_of_nonneg hall_nn).mp hsum_j u₀ (Finset.mem_univ u₀)
      exact (mul_eq_zero.mp hu₀_mul0).resolve_left (ne_of_gt hwu₀_pos)

    obtain ⟨hp_u₀2, hStar_w₀, _⟩ := (hStar u₀).2.2 hbu₀
    have hGeom2_0 : (K_raw.starGeom u₀ w) 2 = 0 :=
      ((hStar_w₀ w hw_star_u₀).2).mpr ⟨f_M, hf_M_bdry, hbw_fM⟩
    have hRay_t_nn : ∀ y ∈ tetFinset t, 0 ≤ (zhRayVec K_raw u₀ y) 2 := by
      intro y hyt
      by_cases hyu : y = u₀
      · rw [hyu]; simp [zhRayVec]
      · have hmem_lk : tetFinset t \ {u₀} ∈ lkTrisOf u₀ :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hu₀_t⟩, rfl⟩
        exact ((hCone1 u₀).2.2.2.2.2.2 hbu₀).1 _ hmem_lk y
          (Finset.mem_sdiff.mpr ⟨hyt, Finset.notMem_singleton.mpr hyu⟩)
    have hS_z0 : ∀ y ∈ S, (zhRayVec K_raw u₀ y) 2 = 0 := by
      have hsum_ray : ∑ y ∈ tetFinset t, w y * (zhRayVec K_raw u₀ y) 2 = 0 := by
        have h1 : (K_raw.starGeom u₀ w) 2 = ∑ i : Fin K_raw.n, w i * (K_raw.starPos u₀ i) 2 := by
          dsimp [ZHLoopMan3.starGeom]
          rw [r3_sum_apply]
          exact Finset.sum_congr rfl (fun i _ => by simp [PiLp.smul_apply])
        have h2 : (∑ i : Fin K_raw.n, w i * (K_raw.starPos u₀ i) 2) =
            ∑ y ∈ tetFinset t, w y * (zhRayVec K_raw u₀ y) 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t))
            (fun i _ hit => by rw [hw_out i hit, zero_mul])]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          congr 1
          change (K_raw.starPos u₀ y) 2 = (K_raw.starPos u₀ y) 2 - (K_raw.starPos u₀ u₀) 2
          rw [hp_u₀2, sub_zero]
        rw [← h2, ← h1, hGeom2_0]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y hyt => mul_nonneg (hw_nn y) (hRay_t_nn y hyt))).mp hsum_ray
      intro y hyS
      rcases Finset.mem_filter.mp hyS with ⟨hyt, hwy_pos⟩
      exact (mul_eq_zero.mp (hall0 y hyt)).resolve_left (ne_of_gt hwy_pos)

    have hS_ge1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, hu₀_S⟩
    have hS_le4 : S.card ≤ 4 := hCard4 t ht ▸ Finset.card_le_card hS_sub
    have hCases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hCases with hc1 | hc2 | hc3 | hc4
    · have hS_eq : S = {u₀} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu₀_S)
          (by rw [hc1, Finset.card_singleton])).symm
      obtain ⟨f, hf_bdry, hu₀_f⟩ := (hCone3 u₀).mpr hbu₀
      refine ⟨f, hf_bdry, hSimpMono ?_ hw_S⟩
      rw [hS_eq]; exact Finset.singleton_subset_iff.mpr hu₀_f
    · have hcard_er : (S.erase u₀).card = 1 := by
        rw [Finset.card_erase_of_mem hu₀_S, hc2]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hb_er : b ∈ S.erase u₀ := by rw [hb_eq]; simp
      have hbu₀_ne : b ≠ u₀ := (Finset.mem_erase.mp hb_er).1
      have hb_S : b ∈ S := (Finset.mem_erase.mp hb_er).2
      have hS_eq : S = {u₀, b} := by
        have h := Finset.insert_erase hu₀_S
        rw [hb_eq] at h
        exact h.symm
      have hSimp_ub : K_raw.isSimplexOf ({u₀, b} : Finset (Fin K_raw.n)) :=
        ⟨⟨u₀, by simp⟩, t, ht, hS_eq ▸ hS_sub⟩
      have hCardZ := hCone4 u₀ hbu₀ b hbu₀_ne hSimp_ub (hS_z0 b hb_S)
      obtain ⟨z, hz_filt⟩ := Finset.card_pos.mp (show 0 < _ by rw [hCardZ]; norm_num)
      have hf_bdry : K_raw.isBdryFace ({u₀, b, z} : Finset (Fin K_raw.n)) :=
        (Finset.mem_filter.mp hz_filt).2
      refine ⟨{u₀, b, z}, hf_bdry, hSimpMono ?_ hw_S⟩
      rw [hS_eq]
      intro x hx; simp at hx ⊢; tauto
    · have hSimp_S : K_raw.isSimplexOf S := ⟨⟨u₀, hu₀_S⟩, t, ht, hS_sub⟩
      have hf_bdry : K_raw.isBdryFace S :=
        ((hCone2 S hc3 hSimp_S).2 u₀ hu₀_S).mpr ⟨hbu₀, hS_z0⟩
      exact ⟨S, hf_bdry, hw_S⟩
    · exfalso
      have hS_eq_t : S = tetFinset t :=
        Finset.eq_of_subset_of_card_le hS_sub (by rw [hCard4 t ht, hc4])
      let g₀ := tetFinset t \ {u₀}
      have hg₀ : g₀ ∈ lkTrisOf u₀ :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hu₀_t⟩, rfl⟩
      obtain ⟨hg₀3, _, hg₀_lin⟩ := (hCone1 u₀).2.2.1 g₀ hg₀
      obtain ⟨a, b, d, hab, had, hbd, hg₀_eq⟩ := Finset.card_eq_three.mp hg₀3
      have hD_ne := (hLin3Det (hLin_triple hab had hbd hg₀_eq hg₀_lin)).2.2
      have ha_S : a ∈ S := by
        rw [hS_eq_t]; exact (Finset.mem_sdiff.mp (by rw [hg₀_eq]; simp : a ∈ g₀)).1
      have hb_S : b ∈ S := by
        rw [hS_eq_t]; exact (Finset.mem_sdiff.mp (by rw [hg₀_eq]; simp : b ∈ g₀)).1
      have hd_S : d ∈ S := by
        rw [hS_eq_t]; exact (Finset.mem_sdiff.mp (by rw [hg₀_eq]; simp : d ∈ g₀)).1
      apply hD_ne
      simp [det3Vec, hS_z0 a ha_S, hS_z0 b hb_S, hS_z0 d hd_S]

  · rintro ⟨f, ⟨hf3, hlen1⟩, hw_f⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < f.card by rw [hf3]; norm_num)
    have hpos : 0 < (K_raw.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
      rw [hlen1]; norm_num
    obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
    rcases List.mem_filter.mp ht_filt with ⟨ht, hf_dec⟩
    have hf_sub : f ⊆ tetFinset t := of_decide_eq_true hf_dec
    have hSimp : K_raw.isSimplexOf f := ⟨⟨u, hu⟩, t, ht, hf_sub⟩
    obtain ⟨hbu, hf_z0⟩ := ((hCone2 f hf3 hSimp).2 u hu).mp ⟨hf3, hlen1⟩
    have hw_star : w ∈ K_raw.closedStar u :=
      ⟨t, ht, hf_sub hu, hSimpMono hf_sub hw_f⟩
    obtain ⟨hp_u2, hStar_w, _⟩ := (hStar u).2.2 hbu
    refine ((hStar_w w hw_star).2).mp ?_
    dsimp [ZHLoopMan3.starGeom]
    rw [r3_sum_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul]
    by_cases hif : i ∈ f
    · have hi2 : (K_raw.starPos u i) 2 = 0 := by
        have hray := hf_z0 i hif
        change (K_raw.starPos u i) 2 - (K_raw.starPos u u) 2 = 0 at hray
        linarith
      rw [hi2, mul_zero]
    · rw [hw_f.2.2 i hif, zero_mul]


theorem zh_star_links_conn_orient_and_edges : ZHR3LineAvoidProp →
    ∀ (M : ZHCombMan3) (C₀ : Set (Fin M.n → ℝ)) (δ_mesh : ℝ) (K_raw : ZHLoopMan3 M.n),
      ZHRawStarRefinementSpec M C₀ δ_mesh K_raw →
      ZHStarConeGeomSpec M K_raw →
      let K₀ := zhNormalizeLoopMan3 K_raw
      (∀ v : Fin K₀.n,
        (∀ t ∈ K₀.tets, v ∈ tetFinset t →
          0 < det3Vec (K₀.starPos v t.2.1 - K₀.starPos v t.1)
            (K₀.starPos v t.2.2.1 - K₀.starPos v t.1)
            (K₀.starPos v t.2.2.2 - K₀.starPos v t.1)) ∧
        Set.InjOn (K₀.starGeom v) (K₀.closedStar v)) ∧
      (∀ e : Finset (Fin K₀.n), e.card = 2 → K₀.isSimplexOf e →
        let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ v : Fin K₀.n,
        let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris) :=
by
  classical
  intro hAvoid M C₀ δ_mesh K_raw hRaw hCone
  dsimp only
  
  have hLagrange : ∀ x y : R3,
      crossR3 (crossR3 x y) x = (inner ℝ x x) • y - (inner ℝ x y) • x := by
    intro x y
    ext i
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · change (x 2 * y 0 - x 0 * y 2) * x 2 - (x 0 * y 1 - x 1 * y 0) * x 1 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 0 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 0
      ring
    · change (x 0 * y 1 - x 1 * y 0) * x 0 - (x 1 * y 2 - x 2 * y 1) * x 2 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 1 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 1
      ring
    · change (x 1 * y 2 - x 2 * y 1) * x 1 - (x 2 * y 0 - x 0 * y 2) * x 0 =
        (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * y 2 - (y 0 * x 0 + y 1 * x 1 + y 2 * x 2) * x 2
      ring
  have hCross_zero_left : ∀ y : R3, crossR3 0 y = 0 := by
    intro y; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
  have hCrossDet : ∀ x y : R3,
      det3Vec x y (crossR3 x y) = inner ℝ (crossR3 x y) (crossR3 x y) := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * (y 1 * (x 0 * y 1 - x 1 * y 0) - y 2 * (x 2 * y 0 - x 0 * y 2)) -
      x 1 * (y 0 * (x 0 * y 1 - x 1 * y 0) - y 2 * (x 1 * y 2 - x 2 * y 1)) +
      x 2 * (y 0 * (x 2 * y 0 - x 0 * y 2) - y 1 * (x 1 * y 2 - x 2 * y 1)) =
      (x 1 * y 2 - x 2 * y 1) * (x 1 * y 2 - x 2 * y 1) +
      (x 2 * y 0 - x 0 * y 2) * (x 2 * y 0 - x 0 * y 2) +
      (x 0 * y 1 - x 1 * y 0) * (x 0 * y 1 - x 1 * y 0)
    ring
  have hCramer : ∀ x y z w : R3,
      (det3Vec x y z) • w =
        (det3Vec w y z) • x + (det3Vec x w z) • y + (det3Vec x y w) • z := by
    intro x y z w
    ext i
    fin_cases i
    · change det3Vec x y z * w 0 =
        det3Vec w y z * x 0 + det3Vec x w z * y 0 + det3Vec x y w * z 0
      dsimp only [det3Vec]; ring
    · change det3Vec x y z * w 1 =
        det3Vec w y z * x 1 + det3Vec x w z * y 1 + det3Vec x y w * z 1
      dsimp only [det3Vec]; ring
    · change det3Vec x y z * w 2 =
        det3Vec w y z * x 2 + det3Vec x w z * y 2 + det3Vec x y w * z 2
      dsimp only [det3Vec]; ring
  have hOpenPosZ : IsOpen {x : R3 | 0 < x 2} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hConvPosZ : Convex ℝ {x : R3 | 0 < x 2} := by
    intro x hx y hy a b ha hb hab
    change 0 < a * x 2 + b * y 2
    have hx' : 0 < x 2 := hx
    have hy' : 0 < y 2 := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have hax : 0 < a * x 2 := mul_pos ha_pos hx'
      have hby : 0 ≤ b * y 2 := mul_nonneg hb (le_of_lt hy')
      linarith

  
  have hSum3 : ∀ {a b d : Fin K_raw.n} (f : Fin K_raw.n → R3),
      a ≠ b → a ≠ d → b ≠ d →
      ∑ y ∈ ({a, b, d} : Finset (Fin K_raw.n)), f y = f a + f b + f d := by
    intro a b d f hab had hbd
    have ha_not : a ∉ ({b, d} : Finset (Fin K_raw.n)) := by simp [hab, had]
    have hb_not : b ∉ ({d} : Finset (Fin K_raw.n)) := by simp [hbd]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton, ← add_assoc]
  have hMemCone3 : ∀ (r : Fin K_raw.n → R3) {a b d : Fin K_raw.n} {c₀ c₁ c₂ : ℝ},
      a ≠ b → a ≠ d → b ≠ d → 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ →
      c₀ • r a + c₁ • r b + c₂ • r d ∈ zhRayCone r ({a, b, d} : Finset (Fin K_raw.n)) := by
    intro r a b d c₀ c₁ c₂ hab had hbd hc₀ hc₁ hc₂
    refine ⟨fun y => if y = a then c₀ else if y = b then c₁ else c₂, ?_, ?_⟩
    · intro y _; dsimp only; split_ifs <;> assumption
    · dsimp only
      rw [hSum3 (fun y => (if y = a then c₀ else if y = b then c₁ else c₂) • r y) hab had hbd]
      simp [hab.symm, had.symm, hbd.symm]
  have hLin3 : ∀ (u : Fin K_raw.n) {a b d : Fin K_raw.n},
      a ≠ b → a ≠ d → b ≠ d →
      ({a, b, d} : Finset (Fin K_raw.n)) ∈
        (K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u}) →
      ∀ {c₀ c₁ c₂ : ℝ},
        c₀ • zhRayVec K_raw u a + c₁ • zhRayVec K_raw u b + c₂ • zhRayVec K_raw u d = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro u a b d hab had hbd hmem c₀ c₁ c₂ hComb
    let c : Fin K_raw.n → ℝ := fun y => if y = a then c₀ else if y = b then c₁ else c₂
    have hSum0 : ∑ y ∈ ({a, b, d} : Finset (Fin K_raw.n)), c y • zhRayVec K_raw u y = 0 := by
      rw [hSum3 (fun y => c y • zhRayVec K_raw u y) hab had hbd]
      simpa [c, hab.symm, had.symm, hbd.symm] using hComb
    have hall := ((hCone.1 u).2.2.1 ({a, b, d} : Finset (Fin K_raw.n)) hmem).2.2 c hSum0
    have ha0 := hall a (by simp)
    have hb0 := hall b (by simp)
    have hd0 := hall d (by simp)
    simpa [c, hab.symm, had.symm, hbd.symm] using And.intro ha0 (And.intro hb0 hd0)
  have hNo3ZeroZ : ∀ (u : Fin K_raw.n) {a b d : Fin K_raw.n},
      a ≠ b → a ≠ d → b ≠ d →
      ({a, b, d} : Finset (Fin K_raw.n)) ∈
        (K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u}) →
      ¬ ((zhRayVec K_raw u a) 2 = 0 ∧ (zhRayVec K_raw u b) 2 = 0 ∧
         (zhRayVec K_raw u d) 2 = 0) := by
    intro u a b d hab had hbd hmem ⟨ha2, hb2, hd2⟩
    let r := zhRayVec K_raw u
    change (r a) 2 = 0 at ha2; change (r b) 2 = 0 at hb2; change (r d) 2 = 0 at hd2
    let D_ab : ℝ := r a 0 * r b 1 - r a 1 * r b 0
    let D_bd : ℝ := r b 0 * r d 1 - r b 1 * r d 0
    let D_da : ℝ := r d 0 * r a 1 - r d 1 * r a 0
    have hDep3 : D_bd • r a + D_da • r b + D_ab • r d = 0 := by
      ext i
      fin_cases i
      · change D_bd * r a 0 + D_da * r b 0 + D_ab * r d 0 = 0; dsimp [D_ab, D_bd, D_da]; ring
      · change D_bd * r a 1 + D_da * r b 1 + D_ab * r d 1 = 0; dsimp [D_ab, D_bd, D_da]; ring
      · change D_bd * r a 2 + D_da * r b 2 + D_ab * r d 2 = 0; simp [ha2, hb2, hd2]
    have hD_ab : D_ab = 0 := (hLin3 u hab had hbd hmem hDep3).2.2
    have hDep0 : (-(r b 0)) • r a + (r a 0) • r b + (0 : ℝ) • r d = 0 := by
      ext i
      fin_cases i
      · change -(r b 0) * r a 0 + r a 0 * r b 0 + 0 * r d 0 = 0; ring
      · change -(r b 0) * r a 1 + r a 0 * r b 1 + 0 * r d 1 = 0; dsimp [D_ab] at hD_ab; linarith
      · change -(r b 0) * r a 2 + r a 0 * r b 2 + 0 * r d 2 = 0; simp [ha2, hb2]
    have hra0 : r a 0 = 0 := (hLin3 u hab had hbd hmem hDep0).2.1
    have hDep1 : (-(r b 1)) • r a + (r a 1) • r b + (0 : ℝ) • r d = 0 := by
      ext i
      fin_cases i
      · change -(r b 1) * r a 0 + r a 1 * r b 0 + 0 * r d 0 = 0; dsimp [D_ab] at hD_ab; linarith
      · change -(r b 1) * r a 1 + r a 1 * r b 1 + 0 * r d 1 = 0; ring
      · change -(r b 1) * r a 2 + r a 1 * r b 2 + 0 * r d 2 = 0; simp [ha2, hb2]
    have hra1 : r a 1 = 0 := (hLin3 u hab had hbd hmem hDep1).2.1
    have hra_zero : r a = 0 := by
      ext i; fin_cases i <;> [exact hra0; exact hra1; exact ha2]
    have hOne0 : (1 : ℝ) • r a + (0 : ℝ) • r b + (0 : ℝ) • r d = 0 := by simp [hra_zero]
    have h1 : (1 : ℝ) = 0 := (hLin3 u hab had hbd hmem hOne0).1
    norm_num at h1

  
  
  
  have hVertLinks : ∀ v : Fin K_raw.n,
      let lkTris := (K_raw.tets.filter (fun t => decide (v ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      (∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ lkTris ∧ g₂ ∈ lkTris ∧ (g₁ ∩ g₂).card = 2) f₁ f₂) ∧
      IsSimpleGraphConn lkVerts lkTris := by
    intro v
    let lkTris := (K_raw.tets.filter (fun t => decide (v ∈ tetFinset t))).map
      (fun t => tetFinset t \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
    let r := zhRayVec K_raw v
    obtain ⟨hLk_ne, hLk_nodup, hLk_tri, hLk_closed, hLk_inter, hLk_int_cov, hLk_bdry⟩ :=
      hCone.1 v
    let W_0 : Set R3 := if K_raw.baseVert v ∈ M.bdryCarrier then {x : R3 | 0 < x 2} else Set.univ
    have hOpen_W0 : IsOpen W_0 := by
      dsimp only [W_0]
      split_ifs
      · exact hOpenPosZ
      · exact isOpen_univ
    have hPre_W0 : IsPreconnected W_0 := by
      dsimp only [W_0]; split_ifs
      · exact hConvPosZ.isPreconnected
      · exact convex_univ.isPreconnected
    have hCov_W0 : ∀ x ∈ W_0, ∃ g ∈ lkTris, x ∈ zhRayCone r g := by
      intro x hx
      dsimp only [W_0] at hx
      split_ifs at hx with hBdry
      · exact (hLk_bdry hBdry).2 x (le_of_lt hx)
      · exact hLk_int_cov hBdry x
    let lines_1d : List (R3 × R3) :=
      ((0 : R3), (0 : R3)) :: (List.finRange K_raw.n).map (fun y => ((0 : R3), r y))
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines_1d, ∃ t : ℝ, x = l.1 + t • l.2}
    let S_star : Set R3 := W_0 \ L_set
    have hPre_S : IsPreconnected S_star := hAvoid.2.2 W_0 lines_1d hOpen_W0 hPre_W0
    have hCone_le1 : ∀ (s : Finset (Fin K_raw.n)), s.card ≤ 1 →
        ∀ x ∈ zhRayCone r s, x ∈ L_set := by
      rintro s hs x ⟨w, _, rfl⟩
      have h01 : s.card = 0 ∨ s.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        exact ⟨((0 : R3), (0 : R3)), List.mem_cons_self, 0, by simp⟩
      · rcases Finset.card_eq_one.mp h1 with ⟨y, rfl⟩
        rw [Finset.sum_singleton]
        refine ⟨((0 : R3), r y),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩), w y, ?_⟩
        simp
    have hWitness : ∀ f ∈ lkTris, ∃ x_f : R3, x_f ∈ S_star ∧ x_f ∈ zhRayCone r f := by
      intro f hf
      obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp (hLk_tri f hf).1
      let bary_f : R3 := ∑ y ∈ f, (1 : ℝ) • r y
      have hbary_cone : bary_f ∈ zhRayCone r f :=
        ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
      have hbary_sum : bary_f = r a + r b + r d := by
        dsimp only [bary_f]
        rw [hf_eq, hSum3 (fun y => (1 : ℝ) • r y) hab had hbd, one_smul, one_smul, one_smul]
      have hbary_W0 : bary_f ∈ W_0 := by
        dsimp only [W_0]
        split_ifs with hBdry
        · change 0 < bary_f 2
          have ha_nn : 0 ≤ (r a) 2 := (hLk_bdry hBdry).1 f hf a (hf_eq ▸ by simp)
          have hb_nn : 0 ≤ (r b) 2 := (hLk_bdry hBdry).1 f hf b (hf_eq ▸ by simp)
          have hd_nn : 0 ≤ (r d) 2 := (hLk_bdry hBdry).1 f hf d (hf_eq ▸ by simp)
          have hNotAll0 := hNo3ZeroZ v hab had hbd (hf_eq ▸ hf)
          have hb2 : bary_f 2 = (r a) 2 + (r b) 2 + (r d) 2 := by
            rw [hbary_sum]; rfl
          rw [hb2]
          by_contra hle
          exact hNotAll0 ⟨by linarith, by linarith, by linarith⟩
        · exact Set.mem_univ _
      have hbary_uniq : ∀ g ∈ lkTris, bary_f ∈ zhRayCone r g → g = f := by
        intro g hg hbg
        obtain ⟨w, _, hw_eq⟩ := hLk_inter f hf g hg ⟨hbary_cone, hbg⟩
        have hfg_eq : f ∩ g = f.filter (· ∈ g) := by ext y; simp
        have hSum_fg : ∑ y ∈ f ∩ g, w y • r y =
            ∑ y ∈ f, (if y ∈ g then w y else 0) • r y := by
          rw [hfg_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
        have hDiff0 : ∑ y ∈ f, ((1 : ℝ) - if y ∈ g then w y else 0) • r y = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib]
          change bary_f - ∑ y ∈ f, (if y ∈ g then w y else 0) • r y = 0
          rw [← hSum_fg, ← hw_eq, sub_self]
        have hZero := (hLk_tri f hf).2.2 _ hDiff0
        have hf_sub_g : f ⊆ g := by
          intro y hy
          have hy0 := hZero y hy
          by_contra hny
          simp only [hny, ↓reduceIte, sub_zero] at hy0
          norm_num at hy0
        exact (Finset.eq_of_subset_of_card_le hf_sub_g
          (by rw [(hLk_tri f hf).1, (hLk_tri g hg).1])).symm
      let Z_other : Set R3 := ⋃ g ∈ lkTris.toFinset.erase f, zhRayCone r g
      have hClosed_Z : IsClosed Z_other := by
        refine (lkTris.toFinset.erase f).finite_toSet.isClosed_biUnion fun g hg => ?_
        have hg_mem : g ∈ lkTris := List.mem_toFinset.mp (Finset.mem_of_mem_erase hg)
        exact hLk_closed g hg_mem g Finset.Subset.rfl
      have hbary_not_Z : bary_f ∉ Z_other := by
        intro hInZ
        rcases Set.mem_iUnion₂.mp hInZ with ⟨g, hg_er, hbg⟩
        have hg_ne : g ≠ f := Finset.ne_of_mem_erase hg_er
        have hg_mem : g ∈ lkTris := List.mem_toFinset.mp (Finset.mem_of_mem_erase hg_er)
        exact hg_ne (hbary_uniq g hg_mem hbg)
      obtain ⟨ρ_f, hρ_pos, hBall_sub⟩ :=
        Metric.isOpen_iff.mp (hOpen_W0.inter hClosed_Z.isOpen_compl) bary_f ⟨hbary_W0, hbary_not_Z⟩
      obtain ⟨x_f, hx_ball, hx_avoid⟩ := hAvoid.2.1 bary_f ρ_f lines_1d hρ_pos
      have hx_W0_Z : x_f ∈ W_0 ∧ x_f ∉ Z_other := hBall_sub hx_ball
      have hx_not_L : x_f ∉ L_set := by
        rintro ⟨l, hl, t, hEq⟩
        exact hx_avoid l hl t hEq
      obtain ⟨g, hg_lk, hxg⟩ := hCov_W0 x_f hx_W0_Z.1
      have hgf : g = f := by
        by_contra hne
        exact hx_W0_Z.2 (Set.mem_iUnion₂.mpr
          ⟨g, Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hg_lk⟩, hxg⟩)
      exact ⟨x_f, ⟨hx_W0_Z.1, hx_not_L⟩, hgf ▸ hxg⟩
    let dualAdj : Finset (Fin K_raw.n) → Finset (Fin K_raw.n) → Prop :=
      fun g₁ g₂ => g₁ ∈ lkTris ∧ g₂ ∈ lkTris ∧ (g₁ ∩ g₂).card = 2
    have hDualSymm : ∀ {g₁ g₂}, dualAdj g₁ g₂ → dualAdj g₂ g₁ :=
      fun ⟨h1, h2, hc⟩ => ⟨h2, h1, by rwa [Finset.inter_comm]⟩
    have hRTGSymm : ∀ {g₁ g₂},
        Relation.ReflTransGen dualAdj g₁ g₂ → Relation.ReflTransGen dualAdj g₂ g₁ := by
      intro g₁ g₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.trans (.single (hDualSymm hstep)) ih
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil lkTris hLk_ne
    have hReachAll : ∀ f ∈ lkTris, Relation.ReflTransGen dualAdj f₀ f := by
      intro f_tgt hf_tgt
      by_contra hUnreach
      let T_reach := lkTris.toFinset.filter (fun g => Relation.ReflTransGen dualAdj f₀ g)
      let T_unreach := lkTris.toFinset.filter (fun g => ¬ Relation.ReflTransGen dualAdj f₀ g)
      let F₁ : Set R3 := ⋃ g ∈ T_reach, zhRayCone r g
      let F₂ : Set R3 := ⋃ g ∈ T_unreach, zhRayCone r g
      have hClosed_F1 : IsClosed F₁ :=
        T_reach.finite_toSet.isClosed_biUnion fun g hg =>
          hLk_closed g (List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg)) g Finset.Subset.rfl
      have hClosed_F2 : IsClosed F₂ :=
        T_unreach.finite_toSet.isClosed_biUnion fun g hg =>
          hLk_closed g (List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg)) g Finset.Subset.rfl
      have hSub_F12 : S_star ⊆ F₁ ∪ F₂ := by
        intro x hx
        obtain ⟨g, hg_lk, hxg⟩ := hCov_W0 x hx.1
        by_cases hR : Relation.ReflTransGen dualAdj f₀ g
        · exact Or.inl (Set.mem_iUnion₂.mpr
            ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_lk, hR⟩, hxg⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr
            ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_lk, hR⟩, hxg⟩)
      obtain ⟨x₀, hx₀_S, hx₀_c⟩ := hWitness f₀ hf₀
      obtain ⟨x_t, hxt_S, hxt_c⟩ := hWitness f_tgt hf_tgt
      have hNe1 : (S_star ∩ F₁).Nonempty :=
        ⟨x₀, hx₀_S, Set.mem_iUnion₂.mpr
          ⟨f₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf₀, .refl⟩, hx₀_c⟩⟩
      have hNe2 : (S_star ∩ F₂).Nonempty :=
        ⟨x_t, hxt_S, Set.mem_iUnion₂.mpr
          ⟨f_tgt, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf_tgt, hUnreach⟩, hxt_c⟩⟩
      obtain ⟨x, hx_S, hx_F12⟩ :=
        isPreconnected_closed_iff.mp hPre_S F₁ F₂ hClosed_F1 hClosed_F2 hSub_F12 hNe1 hNe2
      rcases Set.mem_iUnion₂.mp hx_F12.1 with ⟨g₁, hg₁_R, hxg₁⟩
      rcases Set.mem_iUnion₂.mp hx_F12.2 with ⟨g₂, hg₂_U, hxg₂⟩
      obtain ⟨hg₁_tf, hg₁_reach⟩ := Finset.mem_filter.mp hg₁_R
      obtain ⟨hg₂_tf, hg₂_unreach⟩ := Finset.mem_filter.mp hg₂_U
      have hg₁_lk : g₁ ∈ lkTris := List.mem_toFinset.mp hg₁_tf
      have hg₂_lk : g₂ ∈ lkTris := List.mem_toFinset.mp hg₂_tf
      have hg_ne : g₁ ≠ g₂ := fun hEq => hg₂_unreach (hEq ▸ hg₁_reach)
      have hx_inter : x ∈ zhRayCone r (g₁ ∩ g₂) :=
        hLk_inter g₁ hg₁_lk g₂ hg₂_lk ⟨hxg₁, hxg₂⟩
      have hCard_gt1 : 1 < (g₁ ∩ g₂).card := by
        by_contra hle1
        exact hx_S.2 (hCone_le1 (g₁ ∩ g₂) (Nat.le_of_not_lt hle1) x hx_inter)
      have hCard_le3 : (g₁ ∩ g₂).card ≤ 3 := by
        rw [← (hLk_tri g₁ hg₁_lk).1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hCard_ne3 : (g₁ ∩ g₂).card ≠ 3 := by
        intro hc3
        have hEq1 : g₁ ∩ g₂ = g₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [(hLk_tri g₁ hg₁_lk).1, hc3])
        have hEq2 : g₁ ∩ g₂ = g₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [(hLk_tri g₂ hg₂_lk).1, hc3])
        exact hg_ne (hEq1.symm.trans hEq2)
      have hc2 : (g₁ ∩ g₂).card = 2 := by omega
      exact hg₂_unreach (Relation.ReflTransGen.tail hg₁_reach ⟨hg₁_lk, hg₂_lk, hc2⟩)
    have hDualConn : ∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris, Relation.ReflTransGen dualAdj f₁ f₂ :=
      fun f₁ hf₁ f₂ hf₂ =>
        Relation.ReflTransGen.trans (hRTGSymm (hReachAll f₁ hf₁)) (hReachAll f₂ hf₂)
    refine ⟨hDualConn, ?_, ?_⟩
    · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [(hLk_tri f₀ hf₀).1]; decide)
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hu₀⟩⟩
    · have hWalkVerts : ∀ {g₁ g₂}, Relation.ReflTransGen dualAdj g₁ g₂ → g₁ ∈ lkTris →
          ∀ a ∈ g₁, ∀ b ∈ g₂,
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) a b := by
        intro g₁ g₂ hWalk
        induction hWalk with
        | refl =>
          intro hg₁ a ha b hb
          exact .single ⟨g₁, hg₁, ha, hb⟩
        | tail _ hStep ih =>
          intro hg₁ a ha b hb
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hStep.2.2]; decide)
          rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
          exact Relation.ReflTransGen.tail (ih hg₁ a ha z hz1) ⟨_, hStep.2.1, hz2, hb⟩
      intro u₁ hu₁ u₂ hu₂
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨f₁, hf₁, hu₁_f⟩
      rcases (Finset.mem_filter.mp hu₂).2 with ⟨f₂, hf₂, hu₂_f⟩
      exact hWalkVerts (hDualConn f₁ hf₁ f₂ hf₂) hf₁ u₁ hu₁_f u₂ hu₂_f

  
  
  
  have hCl6 : ∀ v : Fin K_raw.n,
      let K₀ := zhNormalizeLoopMan3 K_raw
      (∀ t ∈ K₀.tets, v ∈ tetFinset t →
        0 < det3Vec (K₀.starPos v t.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.2 - K₀.starPos v t.1)) ∧
      Set.InjOn (K₀.starGeom v) (K₀.closedStar v) := by
    obtain ⟨_, hTets_map_nodup, hCard4, _, hOri_cancel, _, _, _, hRaw_star⟩ := hRaw
    have hTets_nodup : K_raw.tets.Nodup := List.Nodup.of_map tetFinset hTets_map_nodup
    have hTetFinset_inj : ∀ t₁ ∈ K_raw.tets, ∀ t₂ ∈ K_raw.tets,
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hTets_nodup).mp hTets_map_nodup
    have hCard3_le : ∀ x y z : Fin K_raw.n, ({x, y, z} : Finset (Fin K_raw.n)).card ≤ 3 := by
      intro x y z
      calc ({x, y, z} : Finset _).card
          ≤ ({y, z} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({z} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hCard4_dist : ∀ x₀ x₁ x₂ x₃ : Fin K_raw.n,
        ({x₀, x₁, x₂, x₃} : Finset (Fin K_raw.n)).card = 4 →
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
      intro x₀ x₁ x₂ x₃ hc4
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; subst h; have hle := hCard3_le x₀ x₂ x₃
        have heq : ({x₀, x₀, x₂, x₃} : Finset _) = {x₀, x₂, x₃} := by ext z; simp
        rw [heq] at hc4; omega
      · intro h; subst h; have hle := hCard3_le x₀ x₁ x₃
        have heq : ({x₀, x₁, x₀, x₃} : Finset _) = {x₀, x₁, x₃} := by ext z; simp; tauto
        rw [heq] at hc4; omega
      · intro h; subst h; have hle := hCard3_le x₀ x₁ x₂
        have heq : ({x₀, x₁, x₂, x₀} : Finset _) = {x₀, x₁, x₂} := by ext z; simp; tauto
        rw [heq] at hc4; omega
      · intro h; subst h; have hle := hCard3_le x₀ x₁ x₃
        have heq : ({x₀, x₁, x₁, x₃} : Finset _) = {x₀, x₁, x₃} := by ext z; simp
        rw [heq] at hc4; omega
      · intro h; subst h; have hle := hCard3_le x₀ x₁ x₂
        have heq : ({x₀, x₁, x₂, x₁} : Finset _) = {x₀, x₁, x₂} := by ext z; simp; tauto
        rw [heq] at hc4; omega
      · intro h; subst h; have hle := hCard3_le x₀ x₁ x₂
        have heq : ({x₀, x₁, x₂, x₂} : Finset _) = {x₀, x₁, x₂} := by ext z; simp
        rw [heq] at hc4; omega
    have hEvenRot : ∀ (x y z a b c : Fin K_raw.n),
        zhEvenCycle3 x y z a b c = zhEvenCycle3 y z x a b c := by
      intro x y z a b c
      rw [Bool.eq_iff_iff]
      simp only [zhEvenCycle3, decide_eq_true_eq]
      tauto
    let v4_1 := fun q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n =>
      (q.2.1, q.1, q.2.2.2, q.2.2.1)
    let v4_2 := fun q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n =>
      (q.2.2.1, q.2.2.2, q.1, q.2.1)
    have hFin_v4_1 : ∀ q, tetFinset (v4_1 q) = tetFinset q := by
      rintro ⟨x₀, x₁, x₂, x₃⟩; ext z; simp [v4_1, tetFinset]; tauto
    have hFin_v4_2 : ∀ q, tetFinset (v4_2 q) = tetFinset q := by
      rintro ⟨x₀, x₁, x₂, x₃⟩; ext z; simp [v4_2, tetFinset]; tauto
    have hOri_v4_1 : ∀ q a b c,
        zhTetHasOrientedFace (v4_1 q) a b c = zhTetHasOrientedFace q a b c := by
      rintro ⟨x₀, x₁, x₂, x₃⟩ a b c
      dsimp only [v4_1, zhTetHasOrientedFace]
      rw [hEvenRot x₁ x₀ x₂ a b c, hEvenRot x₁ x₃ x₀ a b c, hEvenRot x₃ x₀ x₁ a b c]
      cases zhEvenCycle3 x₁ x₂ x₃ a b c <;>
      cases zhEvenCycle3 x₀ x₃ x₂ a b c <;>
      cases zhEvenCycle3 x₀ x₁ x₃ a b c <;>
      cases zhEvenCycle3 x₀ x₂ x₁ a b c <;> rfl
    have hOri_v4_2 : ∀ q a b c,
        zhTetHasOrientedFace (v4_2 q) a b c = zhTetHasOrientedFace q a b c := by
      rintro ⟨x₀, x₁, x₂, x₃⟩ a b c
      dsimp only [v4_2, zhTetHasOrientedFace]
      rw [hEvenRot x₃ x₀ x₁ a b c, hEvenRot x₂ x₁ x₀ a b c, hEvenRot x₁ x₀ x₂ a b c,
          hEvenRot x₂ x₃ x₁ a b c, hEvenRot x₃ x₁ x₂ a b c, hEvenRot x₂ x₀ x₃ a b c]
      cases zhEvenCycle3 x₁ x₂ x₃ a b c <;>
      cases zhEvenCycle3 x₀ x₃ x₂ a b c <;>
      cases zhEvenCycle3 x₀ x₁ x₃ a b c <;>
      cases zhEvenCycle3 x₀ x₂ x₁ a b c <;> rfl
    have hReflInvol : Function.Involutive zhReflectX3 := by
      intro p; ext i; fin_cases i <;> simp [zhReflectX3, BraidClosure.mkR3]
    have hReflInj : Function.Injective zhReflectX3 := hReflInvol.injective
    let reflLin : R3 →ₗ[ℝ] R3 :=
      { toFun := zhReflectX3
        map_add' := fun x y => by ext i; (fin_cases i <;> simp [zhReflectX3, BraidClosure.mkR3]); ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [zhReflectX3, BraidClosure.mkR3] }
    have hReflDet : ∀ x y z w : R3,
        det3Vec (zhReflectX3 x - zhReflectX3 w) (zhReflectX3 y - zhReflectX3 w)
          (zhReflectX3 z - zhReflectX3 w) =
        - det3Vec (x - w) (y - w) (z - w) := by
      intro x y z w
      change (-(x 0) - -(w 0)) * ((y 1 - w 1) * (z 2 - w 2) - (y 2 - w 2) * (z 1 - w 1)) -
        (x 1 - w 1) * ((-(y 0) - -(w 0)) * (z 2 - w 2) - (y 2 - w 2) * (-(z 0) - -(w 0))) +
        (x 2 - w 2) * ((-(y 0) - -(w 0)) * (z 1 - w 1) - (y 1 - w 1) * (-(z 0) - -(w 0))) =
        - ((x 0 - w 0) * ((y 1 - w 1) * (z 2 - w 2) - (y 2 - w 2) * (z 1 - w 1)) -
           (x 1 - w 1) * ((y 0 - w 0) * (z 2 - w 2) - (y 2 - w 2) * (z 0 - w 0)) +
           (x 2 - w 2) * ((y 0 - w 0) * (z 1 - w 1) - (y 1 - w 1) * (z 0 - w 0)))
      ring
    intro v
    let K₀ := zhNormalizeLoopMan3 K_raw
    let r := zhRayVec K_raw v
    let lkTris := (K_raw.tets.filter (fun t => decide (v ∈ tetFinset t))).map
      (fun t => tetFinset t \ {v})
    obtain ⟨_, _, hLk_tri, _, hLk_inter, _, _⟩ := hCone.1 v
    have hr_v : r v = 0 := sub_self (K_raw.starPos v v)
    have hStarDiff : ∀ a b : Fin K_raw.n, K_raw.starPos v a - K_raw.starPos v b = r a - r b := by
      intro a b; dsimp only [r, zhRayVec]; abel
    let detRaw := fun q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n =>
      det3Vec (r q.2.1 - r q.1) (r q.2.2.1 - r q.1) (r q.2.2.2 - r q.1)
    have hDetRaw_eq : ∀ q,
        det3Vec (K_raw.starPos v q.2.1 - K_raw.starPos v q.1)
          (K_raw.starPos v q.2.2.1 - K_raw.starPos v q.1)
          (K_raw.starPos v q.2.2.2 - K_raw.starPos v q.1) = detRaw q := by
      intro q; simp only [detRaw, hStarDiff]
    have hDet_v4_1 : ∀ q, detRaw (v4_1 q) = detRaw q := by
      rintro ⟨x₀, x₁, x₂, x₃⟩
      dsimp only [v4_1, detRaw, det3Vec, PiLp.sub_apply]; ring
    have hDet_v4_2 : ∀ q, detRaw (v4_2 q) = detRaw q := by
      rintro ⟨x₀, x₁, x₂, x₃⟩
      dsimp only [v4_2, detRaw, det3Vec, PiLp.sub_apply]; ring
    have hBase6 : ∀ (y₁ y₂ y₃ b c d : Fin K_raw.n),
        (tetFinset (v, y₁, y₂, y₃)).card = 4 →
        tetFinset (v, y₁, y₂, y₃) = ({v, b, c, d} : Finset (Fin K_raw.n)) →
        ∃ sgn : Bool,
          if sgn then
            zhTetHasOrientedFace (v, y₁, y₂, y₃) v c b = true ∧
            detRaw (v, y₁, y₂, y₃) = det3Vec (r b) (r c) (r d)
          else
            zhTetHasOrientedFace (v, y₁, y₂, y₃) v b c = true ∧
            detRaw (v, y₁, y₂, y₃) = - det3Vec (r b) (r c) (r d) := by
      intro y₁ y₂ y₃ b c d hc4 hEqSet
      obtain ⟨hvy1, hvy2, hvy3, hy12, hy13, hy23⟩ := hCard4_dist v y₁ y₂ y₃ hc4
      have hy1_mem : y₁ ∈ ({v, b, c, d} : Finset (Fin K_raw.n)) :=
        hEqSet ▸ (by simp [tetFinset])
      have hy2_mem : y₂ ∈ ({v, b, c, d} : Finset (Fin K_raw.n)) :=
        hEqSet ▸ (by simp [tetFinset])
      have hy3_mem : y₃ ∈ ({v, b, c, d} : Finset (Fin K_raw.n)) :=
        hEqSet ▸ (by simp [tetFinset])
      have hy1_cases : y₁ = b ∨ y₁ = c ∨ y₁ = d := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
        rcases hy1_mem with h | h | h | h
        · exact absurd h.symm hvy1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hy2_cases : y₂ = b ∨ y₂ = c ∨ y₂ = d := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2_mem
        rcases hy2_mem with h | h | h | h
        · exact absurd h.symm hvy2
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hy3_cases : y₃ = b ∨ y₃ = c ∨ y₃ = d := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy3_mem
        rcases hy3_mem with h | h | h | h
        · exact absurd h.symm hvy3
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases hy1_cases with rfl | rfl | rfl <;>
      rcases hy2_cases with rfl | rfl | rfl <;>
      rcases hy3_cases with rfl | rfl | rfl
      · exact absurd rfl hy12
      · exact absurd rfl hy12
      · exact absurd rfl hy12
      · exact absurd rfl hy13
      · exact absurd rfl hy23
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]
      · exact absurd rfl hy13
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]; dsimp only [det3Vec]; ring
      · exact absurd rfl hy23
      · exact absurd rfl hy23
      · exact absurd rfl hy13
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]; dsimp only [det3Vec]; ring
      · exact absurd rfl hy12
      · exact absurd rfl hy12
      · exact absurd rfl hy12
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]; dsimp only [det3Vec]; ring
      · exact absurd rfl hy13
      · exact absurd rfl hy23
      · exact absurd rfl hy23
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]; dsimp only [det3Vec]; ring
      · exact absurd rfl hy13
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [zhTetHasOrientedFace, zhEvenCycle3], ?_⟩
        dsimp only [detRaw]; rw [hr_v, sub_zero, sub_zero, sub_zero]; dsimp only [det3Vec]; ring
      · exact absurd rfl hy23
      · exact absurd rfl hy13
      · exact absurd rfl hy12
      · exact absurd rfl hy12
      · exact absurd rfl hy12
    have hTupleSign : ∀ (q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
        (b c d : Fin K_raw.n),
        (tetFinset q).card = 4 →
        tetFinset q = ({v, b, c, d} : Finset (Fin K_raw.n)) →
        ∃ sgn : Bool,
          if sgn then
            zhTetHasOrientedFace q v c b = true ∧ detRaw q = det3Vec (r b) (r c) (r d)
          else
            zhTetHasOrientedFace q v b c = true ∧ detRaw q = - det3Vec (r b) (r c) (r d) := by
      rintro ⟨x₀, x₁, x₂, x₃⟩ b c d hc4 hEqSet
      have hv_mem : v ∈ tetFinset (x₀, x₁, x₂, x₃) := hEqSet ▸ (by simp)
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl | rfl | rfl
      · exact hBase6 x₁ x₂ x₃ b c d hc4 hEqSet
      · obtain ⟨sgn, hsgn⟩ := hBase6 x₀ x₃ x₂ b c d
          (by rwa [← hFin_v4_1 (x₀, v, x₂, x₃)] at hc4)
          (by rwa [← hFin_v4_1 (x₀, v, x₂, x₃)] at hEqSet)
        refine ⟨sgn, ?_⟩
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn ⊢
        · rw [← hOri_v4_1 (x₀, v, x₂, x₃), ← hDet_v4_1 (x₀, v, x₂, x₃)]; exact hsgn
        · rw [← hOri_v4_1 (x₀, v, x₂, x₃), ← hDet_v4_1 (x₀, v, x₂, x₃)]; exact hsgn
      · obtain ⟨sgn, hsgn⟩ := hBase6 x₃ x₀ x₁ b c d
          (by rwa [← hFin_v4_2 (x₀, x₁, v, x₃)] at hc4)
          (by rwa [← hFin_v4_2 (x₀, x₁, v, x₃)] at hEqSet)
        refine ⟨sgn, ?_⟩
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn ⊢
        · rw [← hOri_v4_2 (x₀, x₁, v, x₃), ← hDet_v4_2 (x₀, x₁, v, x₃)]; exact hsgn
        · rw [← hOri_v4_2 (x₀, x₁, v, x₃), ← hDet_v4_2 (x₀, x₁, v, x₃)]; exact hsgn
      · have hFin3 : tetFinset (v, x₂, x₁, x₀) = tetFinset (x₀, x₁, x₂, v) := by
          change tetFinset (v4_1 (v4_2 (x₀, x₁, x₂, v))) = _
          rw [hFin_v4_1, hFin_v4_2]
        have hOri3 : ∀ α β γ,
            zhTetHasOrientedFace (v, x₂, x₁, x₀) α β γ =
              zhTetHasOrientedFace (x₀, x₁, x₂, v) α β γ := by
          intro α β γ
          change zhTetHasOrientedFace (v4_1 (v4_2 (x₀, x₁, x₂, v))) α β γ = _
          rw [hOri_v4_1, hOri_v4_2]
        have hDet3 : detRaw (v, x₂, x₁, x₀) = detRaw (x₀, x₁, x₂, v) := by
          change detRaw (v4_1 (v4_2 (x₀, x₁, x₂, v))) = _
          rw [hDet_v4_1, hDet_v4_2]
        obtain ⟨sgn, hsgn⟩ := hBase6 x₂ x₁ x₀ b c d
          (by rwa [hFin3]) (by rwa [hFin3])
        refine ⟨sgn, ?_⟩
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn ⊢
        · rw [← hOri3, ← hDet3]; exact hsgn
        · rw [← hOri3, ← hDet3]; exact hsgn
    have hNormalCramer : ∀ {b c d : Fin K_raw.n},
        b ≠ c → b ≠ d → c ≠ d →
        ({b, c, d} : Finset (Fin K_raw.n)) ∈ lkTris →
        0 < inner ℝ (crossR3 (r b) (r c)) (crossR3 (r b) (r c)) ∧
        det3Vec (r b) (r c) (r d) ≠ 0 ∧
        (inner ℝ (crossR3 (r b) (r c)) (crossR3 (r b) (r c))) • r d =
          (det3Vec (r d) (r c) (crossR3 (r b) (r c))) • r b +
          (det3Vec (r b) (r d) (crossR3 (r b) (r c))) • r c +
          (det3Vec (r b) (r c) (r d)) • crossR3 (r b) (r c) := by
      intro b c d hbc hbd hcd hmem
      have hrb_ne : r b ≠ 0 := by
        intro h0
        have h10 : (1 : ℝ) • r b + (0 : ℝ) • r c + (0 : ℝ) • r d = 0 := by simp [h0]
        have h1 : (1 : ℝ) = 0 := (hLin3 v hbc hbd hcd hmem h10).1
        norm_num at h1
      let n := crossR3 (r b) (r c)
      have hn_ne : n ≠ 0 := by
        intro hn0
        have hLag := hLagrange (r b) (r c)
        change crossR3 n (r b) = _ at hLag
        rw [hn0, hCross_zero_left] at hLag
        have hDep : (-(inner ℝ (r b) (r c))) • r b + (inner ℝ (r b) (r b)) • r c +
            (0 : ℝ) • r d = 0 := by
          rw [neg_smul, zero_smul, add_zero]
          calc -(inner ℝ (r b) (r c) • r b) + inner ℝ (r b) (r b) • r c
              = inner ℝ (r b) (r b) • r c - inner ℝ (r b) (r c) • r b := by abel
            _ = 0 := hLag.symm
        have hbb0 : inner ℝ (r b) (r b) = 0 := (hLin3 v hbc hbd hcd hmem hDep).2.1
        rw [real_inner_self_eq_norm_sq] at hbb0
        exact hrb_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hbb0))
      have hnn_pos : 0 < inner ℝ n n := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.mpr hn_ne) 2
      have hExp : (inner ℝ n n) • r d =
          (det3Vec (r d) (r c) n) • r b +
          (det3Vec (r b) (r d) n) • r c +
          (det3Vec (r b) (r c) (r d)) • n := by
        have hCr := hCramer (r b) (r c) n (r d)
        rwa [hCrossDet (r b) (r c)] at hCr
      have hDet_ne : det3Vec (r b) (r c) (r d) ≠ 0 := by
        intro hD0
        have hDep : (det3Vec (r d) (r c) n) • r b + (det3Vec (r b) (r d) n) • r c +
            (-(inner ℝ n n)) • r d = 0 := by
          rw [neg_smul, hExp, hD0, zero_smul, add_zero]; abel
        have hnn0 : -(inner ℝ n n) = 0 := (hLin3 v hbc hbd hcd hmem hDep).2.2
        linarith
      exact ⟨hnn_pos, hDet_ne, hExp⟩
    have hDetRaw_ne : ∀ t ∈ K_raw.tets, v ∈ tetFinset t → detRaw t ≠ 0 := by
      intro t ht hv
      have hf_lk : tetFinset t \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv⟩, rfl⟩
      obtain ⟨b, c, d, hbc, hbd, hcd, hf_eq⟩ := Finset.card_eq_three.mp (hLk_tri _ hf_lk).1
      have hTet_eq : tetFinset t = ({v, b, c, d} : Finset (Fin K_raw.n)) := by
        calc tetFinset t = insert v (tetFinset t \ {v}) := by
              ext x; by_cases hx : x = v <;> simp [hx, hv]
          _ = {v, b, c, d} := by rw [hf_eq]
      obtain ⟨sgn, hsgn⟩ := hTupleSign t b c d (hCard4 t ht) hTet_eq
      have hD_ne := (hNormalCramer hbc hbd hcd (hf_eq ▸ hf_lk)).2.1
      cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn
      · rw [hsgn.2]; exact neg_ne_zero.mpr hD_ne
      · rw [hsgn.2]; exact hD_ne
    have hStepPos : ∀ t₁ ∈ K_raw.tets, v ∈ tetFinset t₁ →
        ∀ t₂ ∈ K_raw.tets, v ∈ tetFinset t₂ →
        ((tetFinset t₁ \ {v}) ∩ (tetFinset t₂ \ {v})).card = 2 →
        0 < detRaw t₁ * detRaw t₂ := by
      intro t₁ ht₁ hv₁ t₂ ht₂ hv₂ hInter2
      let f₁ := tetFinset t₁ \ {v}
      let f₂ := tetFinset t₂ \ {v}
      have hf₁_lk : f₁ ∈ lkTris :=
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₁⟩, rfl⟩
      have hf₂_lk : f₂ ∈ lkTris :=
        List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₂⟩, rfl⟩
      have ht_ne : t₁ ≠ t₂ := by
        intro hEq; subst hEq
        have hc3 : (f₁ ∩ f₁).card = 3 := by rw [Finset.inter_self]; exact (hLk_tri f₁ hf₁_lk).1
        change (f₁ ∩ f₁).card = 2 at hInter2
        omega
      obtain ⟨b, c, hbc, hInter_eq⟩ := Finset.card_eq_two.mp hInter2
      have hbc_sub1 : ({b, c} : Finset (Fin K_raw.n)) ⊆ f₁ :=
        hInter_eq ▸ Finset.inter_subset_left
      have hbc_sub2 : ({b, c} : Finset (Fin K_raw.n)) ⊆ f₂ :=
        hInter_eq ▸ Finset.inter_subset_right
      have hCard_sd1 : (f₁ \ {b, c}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hbc_sub1, (hLk_tri f₁ hf₁_lk).1,
            ← hInter_eq, hInter2]
      have hCard_sd2 : (f₂ \ {b, c}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hbc_sub2, (hLk_tri f₂ hf₂_lk).1,
            ← hInter_eq, hInter2]
      obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hCard_sd1
      obtain ⟨d₂, hd₂_eq⟩ := Finset.card_eq_one.mp hCard_sd2
      have hd₁_mem : d₁ ∈ f₁ \ {b, c} := hd₁_eq ▸ Finset.mem_singleton_self d₁
      have hd₂_mem : d₂ ∈ f₂ \ {b, c} := hd₂_eq ▸ Finset.mem_singleton_self d₂
      have hbd₁ : b ≠ d₁ := fun h => (Finset.mem_sdiff.mp hd₁_mem).2 (by simp [h])
      have hcd₁ : c ≠ d₁ := fun h => (Finset.mem_sdiff.mp hd₁_mem).2 (by simp [h])
      have hbd₂ : b ≠ d₂ := fun h => (Finset.mem_sdiff.mp hd₂_mem).2 (by simp [h])
      have hcd₂ : c ≠ d₂ := fun h => (Finset.mem_sdiff.mp hd₂_mem).2 (by simp [h])
      have hf₁_eq : f₁ = ({b, c, d₁} : Finset (Fin K_raw.n)) := by
        calc f₁ = (f₁ \ {b, c}) ∪ {b, c} := (Finset.sdiff_union_of_subset hbc_sub1).symm
          _ = ({d₁} : Finset _) ∪ {b, c} := by rw [hd₁_eq]
          _ = {b, c, d₁} := by ext z; simp; tauto
      have hf₂_eq : f₂ = ({b, c, d₂} : Finset (Fin K_raw.n)) := by
        calc f₂ = (f₂ \ {b, c}) ∪ {b, c} := (Finset.sdiff_union_of_subset hbc_sub2).symm
          _ = ({d₂} : Finset _) ∪ {b, c} := by rw [hd₂_eq]
          _ = {b, c, d₂} := by ext z; simp; tauto
      have hTet1_eq : tetFinset t₁ = ({v, b, c, d₁} : Finset (Fin K_raw.n)) := by
        calc tetFinset t₁ = insert v f₁ := by
              ext z; by_cases hz : z = v <;> simp [f₁, hz, hv₁]
          _ = {v, b, c, d₁} := by rw [hf₁_eq]
      have hTet2_eq : tetFinset t₂ = ({v, b, c, d₂} : Finset (Fin K_raw.n)) := by
        calc tetFinset t₂ = insert v f₂ := by
              ext z; by_cases hz : z = v <;> simp [f₂, hz, hv₂]
          _ = {v, b, c, d₂} := by rw [hf₂_eq]
      obtain ⟨sgn₁, hsgn₁⟩ := hTupleSign t₁ b c d₁ (hCard4 t₁ ht₁) hTet1_eq
      obtain ⟨sgn₂, hsgn₂⟩ := hTupleSign t₂ b c d₂ (hCard4 t₂ ht₂) hTet2_eq
      let D₁ := det3Vec (r b) (r c) (r d₁)
      let D₂ := det3Vec (r b) (r c) (r d₂)
      obtain ⟨hnn_pos, hD1_ne, hExp1⟩ := hNormalCramer hbc hbd₁ hcd₁ (hf₁_eq ▸ hf₁_lk)
      obtain ⟨_, hD2_ne, hExp2⟩ := hNormalCramer hbc hbd₂ hcd₂ (hf₂_eq ▸ hf₂_lk)
      have hProdEq : detRaw t₁ * detRaw t₂ = -(D₁ * D₂) := by
        cases sgn₁ <;> cases sgn₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hsgn₁ hsgn₂
        · exfalso; exact hOri_cancel t₁ ht₁ t₂ ht₂ ht_ne v b c ⟨hsgn₁.1, hsgn₂.1⟩
        · dsimp only [D₁, D₂]; rw [hsgn₁.2, hsgn₂.2]; ring
        · dsimp only [D₁, D₂]; rw [hsgn₁.2, hsgn₂.2]; ring
        · exfalso; exact hOri_cancel t₁ ht₁ t₂ ht₂ ht_ne v c b ⟨hsgn₁.1, hsgn₂.1⟩
      have hD12_neg : D₁ * D₂ < 0 := by
        rcases lt_trichotomy (D₁ * D₂) 0 with hneg | hzero | hpos
        · exact hneg
        · exact absurd hzero (mul_ne_zero hD1_ne hD2_ne)
        · exfalso
          let n := crossR3 (r b) (r c)
          let μb1 : ℝ := -(det3Vec (r d₁) (r c) n)
          let μc1 : ℝ := -(det3Vec (r b) (r d₁) n)
          let μd1 : ℝ := inner ℝ n n
          let q12 : ℝ := D₁ / D₂
          let μb2 : ℝ := -(q12 * det3Vec (r d₂) (r c) n)
          let μc2 : ℝ := -(q12 * det3Vec (r b) (r d₂) n)
          let μd2 : ℝ := q12 * inner ℝ n n
          have hq12_pos : 0 < q12 := by
            have hqEq : q12 * (D₂ * D₂) = D₁ * D₂ := by dsimp [q12]; field_simp [hD2_ne]
            have hD2sq : 0 < D₂ * D₂ := mul_self_pos.mpr hD2_ne
            exact (mul_pos_iff_of_pos_right hD2sq).mp (hqEq ▸ hpos)
          have hμd1_pos : 0 < μd1 := hnn_pos
          have hμd2_pos : 0 < μd2 := mul_pos hq12_pos hnn_pos
          have hN1 : D₁ • n = μb1 • r b + μc1 • r c + μd1 • r d₁ := by
            dsimp only [D₁, n, μb1, μc1, μd1]
            rw [neg_smul, neg_smul, hExp1]; abel
          have hN2 : D₁ • n = μb2 • r b + μc2 • r c + μd2 • r d₂ := by
            have h2 : D₂ • n = (-(det3Vec (r d₂) (r c) n)) • r b +
                (-(det3Vec (r b) (r d₂) n)) • r c + (inner ℝ n n) • r d₂ := by
              dsimp only [D₂, n]
              rw [neg_smul, neg_smul, hExp2]; abel
            calc D₁ • n = (q12 * D₂) • n := by
                    dsimp [q12]; rw [div_mul_cancel₀ _ hD2_ne]
              _ = q12 • (D₂ • n) := mul_smul q12 D₂ n
              _ = μb2 • r b + μc2 • r c + μd2 • r d₂ := by
                    rw [h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
                    simp only [mul_neg, μb2, μc2, μd2]
          let denom : ℝ := |μb1| + |μc1| + |μb2| + |μc2| + 1
          have hdenom_pos : 0 < denom := by
            dsimp [denom]; positivity
          let ε : ℝ := 1 / denom
          have hε_pos : 0 < ε := div_pos zero_lt_one hdenom_pos
          have hε_mul : ε * denom = 1 := div_mul_cancel₀ 1 (ne_of_gt hdenom_pos)
          have h1_b1 : 0 ≤ 1 + ε * μb1 := by
            have : -(denom) < μb1 := by
              dsimp [denom]
              linarith [neg_abs_le μb1, abs_nonneg μc1, abs_nonneg μb2, abs_nonneg μc2]
            have hm := mul_lt_mul_of_pos_left this hε_pos
            nlinarith
          have h1_c1 : 0 ≤ 1 + ε * μc1 := by
            have : -(denom) < μc1 := by
              dsimp [denom]
              linarith [abs_nonneg μb1, neg_abs_le μc1, abs_nonneg μb2, abs_nonneg μc2]
            have hm := mul_lt_mul_of_pos_left this hε_pos
            nlinarith
          have h1_b2 : 0 ≤ 1 + ε * μb2 := by
            have : -(denom) < μb2 := by
              dsimp [denom]
              linarith [abs_nonneg μb1, abs_nonneg μc1, neg_abs_le μb2, abs_nonneg μc2]
            have hm := mul_lt_mul_of_pos_left this hε_pos
            nlinarith
          have h1_c2 : 0 ≤ 1 + ε * μc2 := by
            have : -(denom) < μc2 := by
              dsimp [denom]
              linarith [abs_nonneg μb1, abs_nonneg μc1, abs_nonneg μb2, neg_abs_le μc2]
            have hm := mul_lt_mul_of_pos_left this hε_pos
            nlinarith
          let p : R3 := r b + r c + ε • (D₁ • n)
          have hp_eq1 : p = (1 + ε * μb1) • r b + (1 + ε * μc1) • r c + (ε * μd1) • r d₁ := by
            dsimp only [p]
            rw [hN1, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                add_smul, add_smul, one_smul, one_smul]
            abel
          have hp_eq2 : p = (1 + ε * μb2) • r b + (1 + ε * μc2) • r c + (ε * μd2) • r d₂ := by
            dsimp only [p]
            rw [hN2, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                add_smul, add_smul, one_smul, one_smul]
            abel
          have hp_f1 : p ∈ zhRayCone r f₁ := by
            rw [hf₁_eq, hp_eq1]
            exact hMemCone3 r hbc hbd₁ hcd₁ h1_b1 h1_c1 (le_of_lt (mul_pos hε_pos hμd1_pos))
          have hp_f2 : p ∈ zhRayCone r f₂ := by
            rw [hf₂_eq, hp_eq2]
            exact hMemCone3 r hbc hbd₂ hcd₂ h1_b2 h1_c2 (le_of_lt (mul_pos hε_pos hμd2_pos))
          have hp_bc : p ∈ zhRayCone r ({b, c} : Finset (Fin K_raw.n)) := by
            rw [← hInter_eq]
            exact hLk_inter f₁ hf₁_lk f₂ hf₂_lk ⟨hp_f1, hp_f2⟩
          obtain ⟨w₀, _, hw₀_eq⟩ := hp_bc
          rw [Finset.sum_pair hbc] at hw₀_eq
          have hDep : (1 + ε * μb1 - w₀ b) • r b + (1 + ε * μc1 - w₀ c) • r c +
              (ε * μd1) • r d₁ = 0 := by
            simp only [sub_smul]
            calc (1 + ε * μb1) • r b - w₀ b • r b + ((1 + ε * μc1) • r c - w₀ c • r c) +
                  (ε * μd1) • r d₁
                = ((1 + ε * μb1) • r b + (1 + ε * μc1) • r c + (ε * μd1) • r d₁) -
                    (w₀ b • r b + w₀ c • r c) := by abel
              _ = p - p := by rw [← hp_eq1, ← hw₀_eq]
              _ = 0 := sub_self p
          have hZero_d1 : ε * μd1 = 0 :=
            (hLin3 v hbc hbd₁ hcd₁ (hf₁_eq ▸ hf₁_lk) hDep).2.2
          linarith [mul_pos hε_pos hμd1_pos]
      rw [hProdEq]
      linarith
    have hAllPairsPos : ∀ t₁ ∈ K_raw.tets, v ∈ tetFinset t₁ →
        ∀ t₂ ∈ K_raw.tets, v ∈ tetFinset t₂ → 0 < detRaw t₁ * detRaw t₂ := by
      let dualAdj : Finset (Fin K_raw.n) → Finset (Fin K_raw.n) → Prop :=
        fun g₁ g₂ => g₁ ∈ lkTris ∧ g₂ ∈ lkTris ∧ (g₁ ∩ g₂).card = 2
      have hWalkSign : ∀ {g₁ g₂}, Relation.ReflTransGen dualAdj g₁ g₂ →
          ∀ t₁ ∈ K_raw.tets, v ∈ tetFinset t₁ → tetFinset t₁ \ {v} = g₁ →
          ∀ t₂ ∈ K_raw.tets, v ∈ tetFinset t₂ → tetFinset t₂ \ {v} = g₂ →
          0 < detRaw t₁ * detRaw t₂ := by
        intro g₁ g₂ hWalk
        induction hWalk with
        | refl =>
          intro t₁ ht₁ hv₁ hg₁ t₂ ht₂ hv₂ hg₂
          have hSameFin : tetFinset t₁ = tetFinset t₂ := by
            calc tetFinset t₁ = insert v (tetFinset t₁ \ {v}) := by
                  ext z; by_cases hz : z = v <;> simp [hz, hv₁]
              _ = insert v (tetFinset t₂ \ {v}) := by rw [hg₁, ← hg₂]
              _ = tetFinset t₂ := by ext z; by_cases hz : z = v <;> simp [hz, hv₂]
          rw [hTetFinset_inj t₁ ht₁ t₂ ht₂ hSameFin]
          exact mul_self_pos.mpr (hDetRaw_ne t₂ ht₂ hv₂)
        | tail _ hStep ih =>
          intro t₁ ht₁ hv₁ hg₁ t₂ ht₂ hv₂ hg₂
          rcases List.mem_map.mp hStep.1 with ⟨t_mid, ht_mid_f, ht_mid_eq⟩
          rcases List.mem_filter.mp ht_mid_f with ⟨ht_mid, hv_mid_dec⟩
          have hv_mid : v ∈ tetFinset t_mid := of_decide_eq_true hv_mid_dec
          have h1 := ih t₁ ht₁ hv₁ hg₁ t_mid ht_mid hv_mid ht_mid_eq
          have h2 : 0 < detRaw t_mid * detRaw t₂ :=
            hStepPos t_mid ht_mid hv_mid t₂ ht₂ hv₂ (by rw [ht_mid_eq, hg₂]; exact hStep.2.2)
          have hSq : 0 < detRaw t_mid * detRaw t_mid :=
            mul_self_pos.mpr (hDetRaw_ne t_mid ht_mid hv_mid)
          have hProd : (detRaw t₁ * detRaw t₂) * (detRaw t_mid * detRaw t_mid) =
              (detRaw t₁ * detRaw t_mid) * (detRaw t_mid * detRaw t₂) := by ring
          exact (mul_pos_iff_of_pos_right hSq).mp (hProd ▸ mul_pos h1 h2)
      intro t₁ ht₁ hv₁ t₂ ht₂ hv₂
      have hf₁ : tetFinset t₁ \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₁⟩, rfl⟩
      have hf₂ : tetFinset t₂ \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₂⟩, rfl⟩
      exact hWalkSign ((hVertLinks v).1 _ hf₁ _ hf₂) t₁ ht₁ hv₁ rfl t₂ ht₂ hv₂ rfl
    let P_pos : Prop := ∃ t ∈ K_raw.tets, v ∈ tetFinset t ∧
      0 < det3Vec (K_raw.starPos v t.2.1 - K_raw.starPos v t.1)
        (K_raw.starPos v t.2.2.1 - K_raw.starPos v t.1)
        (K_raw.starPos v t.2.2.2 - K_raw.starPos v t.1)
    by_cases hP : P_pos
    · have hDecT : @decide P_pos (Classical.propDecidable _) = true :=
        @decide_eq_true P_pos (Classical.propDecidable _) hP
      have hStarEq : ∀ w : Fin K_raw.n, K₀.starPos v w = K_raw.starPos v w := by
        intro w
        dsimp only [K₀, zhNormalizeLoopMan3]
        change (if @decide P_pos (Classical.propDecidable _) = true then _ else _) = _
        rw [hDecT]; rfl
      have hGeomEq : K₀.starGeom v = K_raw.starGeom v := by
        funext w
        change ∑ i : Fin K_raw.n, (w i) • K₀.starPos v i =
          ∑ i : Fin K_raw.n, (w i) • K_raw.starPos v i
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hStarEq i]
      refine ⟨?_, ?_⟩
      · intro t ht hv
        obtain ⟨t₀, ht₀, hv₀, hPos₀⟩ := hP
        rw [hDetRaw_eq] at hPos₀
        change 0 < det3Vec (K₀.starPos v t.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.2 - K₀.starPos v t.1)
        rw [hStarEq t.2.1, hStarEq t.1, hStarEq t.2.2.1, hStarEq t.2.2.2, hDetRaw_eq]
        exact (mul_pos_iff_of_pos_left hPos₀).mp (hAllPairsPos t₀ ht₀ hv₀ t ht hv)
      · change Set.InjOn (K₀.starGeom v) (K_raw.closedStar v)
        rw [hGeomEq]
        exact (hRaw_star v).1
    · have hDecF : @decide P_pos (Classical.propDecidable _) = false :=
        @decide_eq_false P_pos (Classical.propDecidable _) hP
      have hStarRefl : ∀ w : Fin K_raw.n, K₀.starPos v w = zhReflectX3 (K_raw.starPos v w) := by
        intro w
        dsimp only [K₀, zhNormalizeLoopMan3]
        change (if @decide P_pos (Classical.propDecidable _) = true then _ else _) = _
        rw [hDecF]; rfl
      have hGeomRefl : K₀.starGeom v = zhReflectX3 ∘ K_raw.starGeom v := by
        funext w
        change ∑ i : Fin K_raw.n, (w i) • K₀.starPos v i =
          reflLin (∑ i : Fin K_raw.n, (w i) • K_raw.starPos v i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hStarRefl i]; rfl
      refine ⟨?_, ?_⟩
      · intro t ht hv
        have hNotPos : ¬ 0 < detRaw t := by
          intro hPos
          exact hP ⟨t, ht, hv, by rwa [hDetRaw_eq]⟩
        have hNeg : detRaw t < 0 :=
          lt_of_le_of_ne (not_lt.mp hNotPos) (hDetRaw_ne t ht hv)
        change 0 < det3Vec (K₀.starPos v t.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.1 - K₀.starPos v t.1)
          (K₀.starPos v t.2.2.2 - K₀.starPos v t.1)
        rw [hStarRefl t.2.1, hStarRefl t.1, hStarRefl t.2.2.1, hStarRefl t.2.2.2,
            hReflDet, hDetRaw_eq]
        exact neg_pos.mpr hNeg
      · change Set.InjOn (K₀.starGeom v) (K_raw.closedStar v)
        rw [hGeomRefl]
        exact hReflInj.comp_injOn (hRaw_star v).1

  
  
  
  have hCl8 : ∀ e : Finset (Fin K_raw.n), e.card = 2 → K_raw.isSimplexOf e →
      let lkEdges := (K_raw.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ f : Finset (Fin K_raw.n), K_raw.isBdryFace f ∧ e ⊆ f) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ f : Finset (Fin K_raw.n), K_raw.isBdryFace f ∧ e ⊆ f) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro e he2 he_simp
    let tets_e := K_raw.tets.filter (fun t => decide (e ⊆ tetFinset t))
    let lkEdges := tets_e.map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
    obtain ⟨u, w, huw, he_eq⟩ := Finset.card_eq_two.mp he2
    have ⟨_, t₀, ht₀, ht₀_sub⟩ := he_simp
    let r := zhRayVec K_raw u
    let lkTris := (K_raw.tets.filter (fun t => decide (u ∈ tetFinset t))).map
      (fun t => tetFinset t \ {u})
    obtain ⟨_, _, hLk_tri, hLk_closed, hLk_inter, hLk_int_cov, hLk_bdry⟩ := hCone.1 u
    let G_e := lkTris.filter (fun g => decide (w ∈ g))
    have hGe_eq : G_e = tets_e.map (fun t => tetFinset t \ {u}) := by
      dsimp only [G_e, lkTris, tets_e]
      rw [List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro t _
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        he_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hw, _⟩, hu⟩ => ⟨hu, hw⟩, fun ⟨hu, hw⟩ => ⟨⟨hw, huw.symm⟩, hu⟩⟩
    have hLkEdges_eq : lkEdges = G_e.map (fun g => g \ {w}) := by
      rw [hGe_eq, List.map_map]
      dsimp only [lkEdges]
      congr 1
      funext t
      dsimp only [Function.comp_apply]
      rw [he_eq]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hg₀_Ge : tetFinset t₀ \ {u} ∈ G_e := by
      rw [hGe_eq]
      exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true ht₀_sub⟩, rfl⟩
    have hGe_sub_lk : ∀ g ∈ G_e, g ∈ lkTris ∧ w ∈ g := by
      intro g hg
      rcases List.mem_filter.mp hg with ⟨h1, h2⟩
      exact ⟨h1, of_decide_eq_true h2⟩
    let g₀ := tetFinset t₀ \ {u}
    obtain ⟨hg₀_lk, hw_g₀⟩ := hGe_sub_lk g₀ hg₀_Ge
    have hrw_cone0 : r w ∈ zhRayCone r g₀ := by
      refine ⟨fun y => if y = w then 1 else 0, ?_, ?_⟩
      · intro y _; dsimp only; split_ifs <;> norm_num
      · have hIte : ∑ y ∈ g₀, (if y = w then (1 : ℝ) else 0) • r y =
            ∑ y ∈ g₀, if y = w then r y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> simp
        rw [hIte, Finset.sum_ite_eq']
        simp [hw_g₀]
    let Z_nonw : Set R3 := ⋃ g ∈ lkTris.toFinset.filter (fun g => w ∉ g), zhRayCone r g
    have hClosed_Znonw : IsClosed Z_nonw := by
      refine (lkTris.toFinset.filter (fun g => w ∉ g)).finite_toSet.isClosed_biUnion fun g hg => ?_
      exact hLk_closed g (List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg)) g Finset.Subset.rfl
    have hrw_not_Z : r w ∉ Z_nonw := by
      intro hIn
      rcases Set.mem_iUnion₂.mp hIn with ⟨g, hg_f, hrg⟩
      obtain ⟨hg_tf, hnw_g⟩ := Finset.mem_filter.mp hg_f
      have hg_lk : g ∈ lkTris := List.mem_toFinset.mp hg_tf
      obtain ⟨c, _, hc_eq⟩ := hLk_inter g₀ hg₀_lk g hg_lk ⟨hrw_cone0, hrg⟩
      have hfg_eq : g₀ ∩ g = g₀.filter (· ∈ g) := by ext y; simp
      have hSum_fg : ∑ y ∈ g₀ ∩ g, c y • r y =
          ∑ y ∈ g₀, (if y ∈ g then c y else 0) • r y := by
        rw [hfg_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> simp
      have hIte0 : r w = ∑ y ∈ g₀, (if y = w then (1 : ℝ) else 0) • r y := by
        have h1 : ∑ y ∈ g₀, (if y = w then (1 : ℝ) else 0) • r y =
            ∑ y ∈ g₀, if y = w then r y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> simp
        rw [h1, Finset.sum_ite_eq']
        simp [hw_g₀]
      have hDiff0 : ∑ y ∈ g₀,
          ((if y = w then (1 : ℝ) else 0) - (if y ∈ g then c y else 0)) • r y = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← hIte0, ← hSum_fg, ← hc_eq, sub_self]
      have hw0 := (hLk_tri g₀ hg₀_lk).2.2 _ hDiff0 w hw_g₀
      simp only [↓reduceIte, hnw_g, sub_zero] at hw0
      norm_num at hw0
    obtain ⟨δ, hδ_pos, hBall_δ⟩ :=
      Metric.isOpen_iff.mp hClosed_Znonw.isOpen_compl (r w) hrw_not_Z
    let B_w : Set R3 :=
      if K_raw.baseVert u ∈ M.bdryCarrier then Metric.ball (r w) δ ∩ {x : R3 | 0 < x 2}
      else Metric.ball (r w) δ
    have hOpen_Bw : IsOpen B_w := by
      dsimp only [B_w]; split_ifs
      · exact Metric.isOpen_ball.inter hOpenPosZ
      · exact Metric.isOpen_ball
    have hPre_Bw : IsPreconnected B_w := by
      dsimp only [B_w]; split_ifs
      · exact ((convex_ball (r w) δ).inter hConvPosZ).isPreconnected
      · exact (convex_ball (r w) δ).isPreconnected
    have hCov_Bw : ∀ x ∈ B_w, ∃ g ∈ G_e, x ∈ zhRayCone r g := by
      intro x hx
      have hx_ball_and_lk : x ∈ Metric.ball (r w) δ ∧ ∃ g ∈ lkTris, x ∈ zhRayCone r g := by
        dsimp only [B_w] at hx
        split_ifs at hx with hBdry
        · exact ⟨hx.1, (hLk_bdry hBdry).2 x (le_of_lt hx.2)⟩
        · exact ⟨hx, hLk_int_cov hBdry x⟩
      obtain ⟨hx_ball, g, hg_lk, hxg⟩ := hx_ball_and_lk
      have hw_in_g : w ∈ g := by
        by_contra hnw
        exact hBall_δ hx_ball (Set.mem_iUnion₂.mpr
          ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_lk, hnw⟩, hxg⟩)
      exact ⟨g, List.mem_filter.mpr ⟨hg_lk, decide_eq_true hw_in_g⟩, hxg⟩
    let L_w : List (R3 × R3) := [((0 : R3), r w)]
    let L_w_set : Set R3 := {x : R3 | ∃ l ∈ L_w, ∃ t : ℝ, x = l.1 + t • l.2}
    let S_w : Set R3 := B_w \ L_w_set
    have hPre_Sw : IsPreconnected S_w := hAvoid.2.2 B_w L_w hOpen_Bw hPre_Bw
    have hEdgeWitness : ∀ g ∈ G_e, ∃ p_g : R3, p_g ∈ S_w ∧ p_g ∈ zhRayCone r g := by
      intro g hg_Ge
      obtain ⟨hg_lk, hw_g⟩ := hGe_sub_lk g hg_Ge
      have hCard_gw : (g \ {w}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_g),
            (hLk_tri g hg_lk).1, Finset.card_singleton]
      obtain ⟨a, b, hab, hgw_eq⟩ := Finset.card_eq_two.mp hCard_gw
      have ha_gw : a ∈ g \ {w} := hgw_eq ▸ (by simp)
      have hb_gw : b ∈ g \ {w} := hgw_eq ▸ (by simp)
      have hwa : w ≠ a := fun h => (Finset.mem_sdiff.mp ha_gw).2 (by simp [h])
      have hwb : w ≠ b := fun h => (Finset.mem_sdiff.mp hb_gw).2 (by simp [h])
      have hg_eq : g = ({w, a, b} : Finset (Fin K_raw.n)) := by
        calc g = (g \ {w}) ∪ {w} :=
              (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hw_g)).symm
          _ = ({a, b} : Finset _) ∪ {w} := by rw [hgw_eq]
          _ = {w, a, b} := by ext z; simp; tauto
      let denom : ℝ := 2 * ‖r a + r b‖ + 1
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      let ε : ℝ := δ / denom
      have hε_pos : 0 < ε := div_pos hδ_pos hdenom_pos
      let p_g : R3 := r w + ε • (r a + r b)
      have hpg_ball : p_g ∈ Metric.ball (r w) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [p_g]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hmul : ε * denom = δ := div_mul_cancel₀ δ (ne_of_gt hdenom_pos)
        dsimp only [denom] at hmul
        nlinarith [norm_nonneg (r a + r b)]
      have hpg_Bw : p_g ∈ B_w := by
        dsimp only [B_w]
        split_ifs with hBdry
        · refine ⟨hpg_ball, ?_⟩
          change 0 < (r w) 2 + ε * ((r a) 2 + (r b) 2)
          have hw_nn : 0 ≤ (r w) 2 := (hLk_bdry hBdry).1 g hg_lk w hw_g
          have ha_nn : 0 ≤ (r a) 2 := (hLk_bdry hBdry).1 g hg_lk a (Finset.mem_sdiff.mp ha_gw).1
          have hb_nn : 0 ≤ (r b) 2 := (hLk_bdry hBdry).1 g hg_lk b (Finset.mem_sdiff.mp hb_gw).1
          have hNot0 := hNo3ZeroZ u hwa hwb hab (hg_eq ▸ hg_lk)
          rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
          · have hab_pos : 0 < (r a) 2 + (r b) 2 := by
              by_contra hle
              exact hNot0 ⟨hw0.symm, by linarith, by linarith⟩
            have hmul_pos : 0 < ε * ((r a) 2 + (r b) 2) := mul_pos hε_pos hab_pos
            linarith
          · have hmul_nn : 0 ≤ ε * ((r a) 2 + (r b) 2) :=
              mul_nonneg (le_of_lt hε_pos) (by linarith)
            linarith
        · exact hpg_ball
      have hpg_not_Lw : p_g ∉ L_w_set := by
        rintro ⟨l, hl, t, hEq⟩
        rw [List.mem_singleton.mp hl, zero_add] at hEq
        have hDep : (1 - t) • r w + ε • r a + ε • r b = 0 := by
          rw [sub_smul, one_smul]
          calc r w - t • r w + ε • r a + ε • r b
              = (r w + ε • (r a + r b)) - t • r w := by rw [smul_add]; abel
            _ = p_g - t • r w := rfl
            _ = 0 := sub_eq_zero.mpr hEq
        have hε0 : ε = 0 := (hLin3 u hwa hwb hab (hg_eq ▸ hg_lk) hDep).2.1
        linarith
      have hpg_cone : p_g ∈ zhRayCone r g := by
        have hpg_exp : p_g = (1 : ℝ) • r w + ε • r a + ε • r b := by
          dsimp only [p_g]; rw [one_smul, smul_add, add_assoc]
        rw [hg_eq, hpg_exp]
        exact hMemCone3 r hwa hwb hab zero_le_one (le_of_lt hε_pos) (le_of_lt hε_pos)
      exact ⟨p_g, ⟨hpg_Bw, hpg_not_Lw⟩, hpg_cone⟩
    let edgeAdj : Finset (Fin K_raw.n) → Finset (Fin K_raw.n) → Prop :=
      fun g₁ g₂ => g₁ ∈ G_e ∧ g₂ ∈ G_e ∧ (g₁ ∩ g₂).card = 2
    have hEdgeSymm : ∀ {g₁ g₂}, edgeAdj g₁ g₂ → edgeAdj g₂ g₁ :=
      fun ⟨h1, h2, hc⟩ => ⟨h2, h1, by rwa [Finset.inter_comm]⟩
    have hEdgeRTGSymm : ∀ {g₁ g₂},
        Relation.ReflTransGen edgeAdj g₁ g₂ → Relation.ReflTransGen edgeAdj g₂ g₁ := by
      intro g₁ g₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.trans (.single (hEdgeSymm hstep)) ih
    have hEdgeReachAll : ∀ g ∈ G_e, Relation.ReflTransGen edgeAdj g₀ g := by
      intro g_tgt hg_tgt
      by_contra hUnreach
      let E_reach := G_e.toFinset.filter (fun g => Relation.ReflTransGen edgeAdj g₀ g)
      let E_unreach := G_e.toFinset.filter (fun g => ¬ Relation.ReflTransGen edgeAdj g₀ g)
      let F₁ : Set R3 := ⋃ g ∈ E_reach, zhRayCone r g
      let F₂ : Set R3 := ⋃ g ∈ E_unreach, zhRayCone r g
      have hClosed_F1 : IsClosed F₁ :=
        E_reach.finite_toSet.isClosed_biUnion fun g hg =>
          hLk_closed g (hGe_sub_lk g (List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg))).1
            g Finset.Subset.rfl
      have hClosed_F2 : IsClosed F₂ :=
        E_unreach.finite_toSet.isClosed_biUnion fun g hg =>
          hLk_closed g (hGe_sub_lk g (List.mem_toFinset.mp (Finset.mem_of_mem_filter g hg))).1
            g Finset.Subset.rfl
      have hSub_F12 : S_w ⊆ F₁ ∪ F₂ := by
        intro x hx
        obtain ⟨g, hg_Ge, hxg⟩ := hCov_Bw x hx.1
        by_cases hR : Relation.ReflTransGen edgeAdj g₀ g
        · exact Or.inl (Set.mem_iUnion₂.mpr
            ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_Ge, hR⟩, hxg⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr
            ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_Ge, hR⟩, hxg⟩)
      obtain ⟨p₀, hp₀_S, hp₀_c⟩ := hEdgeWitness g₀ hg₀_Ge
      obtain ⟨p_t, hpt_S, hpt_c⟩ := hEdgeWitness g_tgt hg_tgt
      have hNe1 : (S_w ∩ F₁).Nonempty :=
        ⟨p₀, hp₀_S, Set.mem_iUnion₂.mpr
          ⟨g₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg₀_Ge, .refl⟩, hp₀_c⟩⟩
      have hNe2 : (S_w ∩ F₂).Nonempty :=
        ⟨p_t, hpt_S, Set.mem_iUnion₂.mpr
          ⟨g_tgt, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_tgt, hUnreach⟩, hpt_c⟩⟩
      obtain ⟨x, hx_S, hx_F12⟩ :=
        isPreconnected_closed_iff.mp hPre_Sw F₁ F₂ hClosed_F1 hClosed_F2 hSub_F12 hNe1 hNe2
      rcases Set.mem_iUnion₂.mp hx_F12.1 with ⟨g₁, hg₁_R, hxg₁⟩
      rcases Set.mem_iUnion₂.mp hx_F12.2 with ⟨g₂, hg₂_U, hxg₂⟩
      obtain ⟨hg₁_tf, hg₁_reach⟩ := Finset.mem_filter.mp hg₁_R
      obtain ⟨hg₂_tf, hg₂_unreach⟩ := Finset.mem_filter.mp hg₂_U
      have hg₁_Ge : g₁ ∈ G_e := List.mem_toFinset.mp hg₁_tf
      have hg₂_Ge : g₂ ∈ G_e := List.mem_toFinset.mp hg₂_tf
      obtain ⟨hg₁_lk, hw₁⟩ := hGe_sub_lk g₁ hg₁_Ge
      obtain ⟨hg₂_lk, hw₂⟩ := hGe_sub_lk g₂ hg₂_Ge
      have hg_ne : g₁ ≠ g₂ := fun hEq => hg₂_unreach (hEq ▸ hg₁_reach)
      have hx_inter : x ∈ zhRayCone r (g₁ ∩ g₂) :=
        hLk_inter g₁ hg₁_lk g₂ hg₂_lk ⟨hxg₁, hxg₂⟩
      have hw_inter : w ∈ g₁ ∩ g₂ := Finset.mem_inter.mpr ⟨hw₁, hw₂⟩
      have hCard_ge1 : 1 ≤ (g₁ ∩ g₂).card :=
        Finset.card_pos.mpr ⟨w, hw_inter⟩
      have hCard_le3 : (g₁ ∩ g₂).card ≤ 3 := by
        rw [← (hLk_tri g₁ hg₁_lk).1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hCard_ne3 : (g₁ ∩ g₂).card ≠ 3 := by
        intro hc3
        have hEq1 : g₁ ∩ g₂ = g₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [(hLk_tri g₁ hg₁_lk).1, hc3])
        have hEq2 : g₁ ∩ g₂ = g₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [(hLk_tri g₂ hg₂_lk).1, hc3])
        exact hg_ne (hEq1.symm.trans hEq2)
      have hCard_ne1 : (g₁ ∩ g₂).card ≠ 1 := by
        intro hc1
        obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hw_z₀ : w = z₀ := Finset.mem_singleton.mp (hz₀_eq ▸ hw_inter)
        rw [hz₀_eq, ← hw_z₀] at hx_inter
        obtain ⟨c_w, _, rfl⟩ := hx_inter
        rw [Finset.sum_singleton] at hx_S
        exact hx_S.2 ⟨((0 : R3), r w), List.mem_singleton.mpr rfl, c_w w, by simp⟩
      have hc2 : (g₁ ∩ g₂).card = 2 := by omega
      exact hg₂_unreach (Relation.ReflTransGen.tail hg₁_reach ⟨hg₁_Ge, hg₂_Ge, hc2⟩)
    have hEdgeConn : IsSimpleGraphConn lkVerts lkEdges := by
      refine ⟨?_, ?_⟩
      · have hCard_g0w : (g₀ \ {w}).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_g₀),
              (hLk_tri g₀ hg₀_lk).1, Finset.card_singleton]
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hCard_g0w]; decide)
        refine ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₀ \ {w}, ?_, hz₀⟩⟩
        rw [hLkEdges_eq]
        exact List.mem_map_of_mem hg₀_Ge
      · have hWalkE : ∀ {g₁ g₂}, Relation.ReflTransGen edgeAdj g₁ g₂ → g₁ ∈ G_e →
            ∀ a ∈ g₁ \ {w}, ∀ b ∈ g₂ \ {w},
              Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b := by
          intro g₁ g₂ hWalk
          induction hWalk with
          | refl =>
            intro hg₁ a ha b hb
            refine .single ⟨g₁ \ {w}, ?_, ha, hb⟩
            rw [hLkEdges_eq]; exact List.mem_map_of_mem hg₁
          | @tail g_mid g_end _ hStep ih =>
            intro hg₁ a ha b hb
            have hw_m : w ∈ g_mid := (hGe_sub_lk g_mid hStep.1).2
            have hw_2 : w ∈ g_end := (hGe_sub_lk g_end hStep.2.1).2
            have hCard1 : ((g_mid ∩ g_end) \ {w}).card = 1 := by
              rw [Finset.card_sdiff_of_subset
                  (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hw_m, hw_2⟩)),
                  hStep.2.2, Finset.card_singleton]
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hCard1]; decide)
            rcases Finset.mem_sdiff.mp hz with ⟨hz_int, hzw⟩
            rcases Finset.mem_inter.mp hz_int with ⟨hz1, hz2⟩
            refine Relation.ReflTransGen.tail
              (ih hg₁ a ha z (Finset.mem_sdiff.mpr ⟨hz1, hzw⟩))
              ⟨g_end \ {w}, ?_, Finset.mem_sdiff.mpr ⟨hz2, hzw⟩, hb⟩
            rw [hLkEdges_eq]; exact List.mem_map_of_mem hStep.2.1
        intro z₁ hz₁ z₂ hz₂
        rcases (Finset.mem_filter.mp hz₁).2 with ⟨s₁, hs₁, hz₁_s⟩
        rcases (Finset.mem_filter.mp hz₂).2 with ⟨s₂, hs₂, hz₂_s⟩
        rw [hLkEdges_eq] at hs₁ hs₂
        rcases List.mem_map.mp hs₁ with ⟨g₁, hg₁_Ge, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨g₂, hg₂_Ge, rfl⟩
        have hWalk12 := Relation.ReflTransGen.trans
          (hEdgeRTGSymm (hEdgeReachAll g₁ hg₁_Ge)) (hEdgeReachAll g₂ hg₂_Ge)
        exact hWalkE hWalk12 hg₁_Ge z₁ hz₁_s z₂ hz₂_s

    
    have hLenEq : ∀ z : Fin K_raw.n, z ∉ e →
        (lkEdges.filter (fun s => decide (z ∈ s))).length =
        (K_raw.tets.filter (fun t =>
          decide (({u, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t))).length := by
      intro z hzne
      dsimp only [lkEdges, tets_e]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro t _
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      rw [he_eq] at hzne ⊢
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hz, _⟩, hu_t, hw_t⟩ => ⟨hu_t, hw_t, hz⟩,
             fun ⟨hu_t, hw_t, hz⟩ => ⟨⟨hz, hzne⟩, hu_t, hw_t⟩⟩
    have hVertProps : ∀ z ∈ lkVerts,
        z ∉ e ∧
        ({u, w, z} : Finset (Fin K_raw.n)).card = 3 ∧
        K_raw.isSimplexOf ({u, w, z} : Finset (Fin K_raw.n)) ∧
        ((lkEdges.filter (fun s => decide (z ∈ s))).length = 1 ∨
         (lkEdges.filter (fun s => decide (z ∈ s))).length = 2) := by
      intro z hz_lk
      rcases (Finset.mem_filter.mp hz_lk).2 with ⟨s, hs_lk, hz_s⟩
      rcases List.mem_map.mp hs_lk with ⟨t, ht_e, rfl⟩
      rcases List.mem_filter.mp ht_e with ⟨ht_mem, he_sub_dec⟩
      have he_sub_t : e ⊆ tetFinset t := of_decide_eq_true he_sub_dec
      rcases Finset.mem_sdiff.mp hz_s with ⟨hz_t, hzne⟩
      have hzu : u ≠ z := fun h => hzne (he_eq ▸ by simp [h])
      have hzw : w ≠ z := fun h => hzne (he_eq ▸ by simp [h])
      have hc3 : ({u, w, z} : Finset (Fin K_raw.n)).card = 3 :=
        Finset.card_eq_three.mpr ⟨u, w, z, huw, hzu, hzw, rfl⟩
      have hSub_uwz : ({u, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact he_sub_t (he_eq ▸ by simp)
        · exact he_sub_t (he_eq ▸ by simp)
        · exact hz_t
      have hSimp_uwz : K_raw.isSimplexOf ({u, w, z} : Finset (Fin K_raw.n)) :=
        ⟨⟨u, by simp⟩, t, ht_mem, hSub_uwz⟩
      have h12 := (hCone.2.1 ({u, w, z} : Finset (Fin K_raw.n)) hc3 hSimp_uwz).1
      rw [← hLenEq z hzne] at h12
      exact ⟨hzne, hc3, hSimp_uwz, h12⟩
    refine ⟨hEdgeConn, ?_, ?_⟩
    · rintro ⟨f_b, hf_bdry, he_sub_fb⟩
      refine ⟨?_, fun z hz => (hVertProps z hz).2.2.2⟩
      obtain ⟨t_b, ht_b_f⟩ := List.length_pos_iff_exists_mem.mp (by rw [hf_bdry.2]; decide)
      rcases List.mem_filter.mp ht_b_f with ⟨ht_b, hfb_sub_dec⟩
      have hSimp_fb : K_raw.isSimplexOf f_b :=
        ⟨Finset.card_pos.mp (by rw [hf_bdry.1]; decide), t_b, ht_b, of_decide_eq_true hfb_sub_dec⟩
      have hu_fb : u ∈ f_b := he_sub_fb (he_eq ▸ by simp)
      have hw_fb : w ∈ f_b := he_sub_fb (he_eq ▸ by simp)
      obtain ⟨hBase_u, hr_zero⟩ := ((hCone.2.1 f_b hf_bdry.1 hSimp_fb).2 u hu_fb).mp hf_bdry
      have hCard2 := hCone.2.2.2 u hBase_u w huw.symm (he_eq ▸ he_simp) (hr_zero w hw_fb)
      convert hCard2 using 2
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hz_ex, hlen1⟩
        have hz_lk : z ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ex⟩
        obtain ⟨hzne, hc3, _⟩ := hVertProps z hz_lk
        exact ⟨hc3, (hLenEq z hzne) ▸ hlen1⟩
      · rintro ⟨hc3, hlen1⟩
        have hzne : z ∉ e := by
          rw [he_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · have heq : ({z, w, z} : Finset _) = {z, w} := by ext y; simp; tauto
            rw [heq] at hc3
            have := Finset.card_insert_le z ({w} : Finset (Fin K_raw.n))
            simp only [Finset.card_singleton] at this; omega
          · have heq : ({u, z, z} : Finset _) = {u, z} := by ext y; simp
            rw [heq] at hc3
            have := Finset.card_insert_le u ({z} : Finset (Fin K_raw.n))
            simp only [Finset.card_singleton] at this; omega
        obtain ⟨t_z, ht_z_f⟩ := List.length_pos_iff_exists_mem.mp (by rw [hlen1]; decide)
        rcases List.mem_filter.mp ht_z_f with ⟨ht_z, huwz_dec⟩
        have huwz_sub : ({u, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t_z :=
          of_decide_eq_true huwz_dec
        have he_sub_tz : e ⊆ tetFinset t_z := by
          rw [he_eq]
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact huwz_sub (by simp)
        have hz_ex : ∃ s ∈ lkEdges, z ∈ s := by
          refine ⟨tetFinset t_z \ e, ?_, Finset.mem_sdiff.mpr ⟨huwz_sub (by simp), hzne⟩⟩
          exact List.mem_map.mpr ⟨t_z, List.mem_filter.mpr ⟨ht_z, decide_eq_true he_sub_tz⟩, rfl⟩
        exact ⟨hz_ex, (hLenEq z hzne).trans hlen1⟩
    · intro hNoBdry z hz_lk
      obtain ⟨hzne, hc3, _, h12⟩ := hVertProps z hz_lk
      rcases h12 with h1 | h2
      · exfalso
        have hBdry_uwz : K_raw.isBdryFace ({u, w, z} : Finset (Fin K_raw.n)) :=
          ⟨hc3, (hLenEq z hzne) ▸ h1⟩
        have he_sub_uwz : e ⊆ ({u, w, z} : Finset (Fin K_raw.n)) := by
          rw [he_eq]
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl <;> tauto
        exact hNoBdry ⟨{u, w, z}, hBdry_uwz, he_sub_uwz⟩
      · exact h2

  
  exact ⟨hCl6, hCl8, fun v => (hVertLinks v).2⟩


theorem zh_cone_euler_two_and_vert_link_chi : ZHR3LineAvoidProp →
    ∀ (M : ZHCombMan3) (K_raw : ZHLoopMan3 M.n),
      ZHStarConeGeomSpec M K_raw →
      ∀ v : Fin K_raw.n,
        let lkTris := (K_raw.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K_raw.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        ((∃ f : Finset (Fin K_raw.n), K_raw.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K_raw.n), K_raw.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  classical
  intro hAvoid
  have hSum3 : ∀ {β M : Type} [DecidableEq β] [AddCommMonoid M]
      {a b d : β} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (g : β → M),
      ∑ u ∈ ({a, b, d} : Finset β), g u = g a + g b + g d := by
    intro β M _ _ a b d hab had hbd g
    have ha : a ∉ ({b, d} : Finset β) := by simp [hab, had]
    have hb : b ∉ ({d} : Finset β) := by simp [hbd]
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, add_assoc]

  have hSumExtend : ∀ {β : Type} [DecidableEq β] {s t : Finset β} (hst : s ⊆ t)
      (w : β → ℝ) (rv : β → R3),
      ∑ y ∈ s, w y • rv y = ∑ y ∈ t, (if y ∈ s then w y else 0) • rv y := by
    intro β _ s t hst w rv
    have h1 : ∑ y ∈ s, w y • rv y = ∑ y ∈ s, (if y ∈ s then w y else 0) • rv y :=
      Finset.sum_congr rfl fun y hy => by rw [if_pos hy]
    rw [h1]
    refine Finset.sum_subset hst fun y _ hy_not => ?_
    rw [if_neg hy_not, zero_smul]

  have hLagrange : ∀ x y : R3,
      crossR3 (crossR3 x y) x = (inner ℝ x x) • y - (inner ℝ x y) • x := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCrossZero : ∀ x : R3, crossR3 0 x = 0 := by
    intro x; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]

  have hCrossBasis : ∀ x y z : R3,
      let n := crossR3 x y
      (det3Vec y z n) • x + (det3Vec z x n) • y + (inner ℝ n n) • z =
        (det3Vec x y z) • n := by
    intro x y z
    dsimp only
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [crossR3, det3Vec, BraidClosure.mkR3] <;> ring

  have hCramer3 : ∀ x y z q : R3,
      (det3Vec x y z) • q =
        (det3Vec q y z) • x + (det3Vec x q z) • y + (det3Vec x y q) • z := by
    intro x y z q
    ext i
    fin_cases i <;> simp [det3Vec] <;> ring

  have hInnerCross : ∀ x y q : R3, inner ℝ (crossR3 x y) q = det3Vec x y q := by
    intro x y q
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, det3Vec, BraidClosure.mkR3]
    ring

  have hDetCyc1 : ∀ x y q : R3, det3Vec q x y = det3Vec x y q := by
    intro x y q; simp [det3Vec]; ring

  have hDetSwap2 : ∀ x y q : R3, det3Vec x q y = - det3Vec x y q := by
    intro x y q; simp [det3Vec]; ring

  have hLinIndep3 : ∀ {β : Type} [DecidableEq β] (r : β → R3) (f : Finset β),
      (∀ c : β → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      (∀ x ∈ f, r x ≠ 0) ∧
      (∀ x ∈ f, ∀ y ∈ f, x ≠ y → crossR3 (r x) (r y) ≠ 0) ∧
      (∀ a b d : β, a ≠ b → a ≠ d → b ≠ d → f = {a, b, d} →
        det3Vec (r a) (r b) (r d) ≠ 0) := by
    intro β _ r f hInd
    have hRayNe : ∀ x ∈ f, r x ≠ 0 := by
      intro x hx h0
      let c : β → ℝ := fun u => if u = x then 1 else 0
      have hSum : ∑ u ∈ f, c u • r u = 0 := by
        have hEq : ∀ u ∈ f, c u • r u = if u = x then (1 : ℝ) • r x else 0 := by
          intro u _; dsimp [c]; split_ifs with hux
          · rw [hux]
          · simp
        rw [Finset.sum_congr rfl hEq, Finset.sum_ite_eq' f x, if_pos hx, one_smul, h0]
      have h10 : c x = 0 := hInd c hSum x hx
      dsimp [c] at h10
      norm_num at h10
    have hCrossNe : ∀ x ∈ f, ∀ y ∈ f, x ≠ y → crossR3 (r x) (r y) ≠ 0 := by
      intro x hx y hy hxy h0
      have hLag := hLagrange (r x) (r y)
      rw [h0, hCrossZero] at hLag
      let c : β → ℝ := fun u =>
        if u = y then inner ℝ (r x) (r x)
        else if u = x then - inner ℝ (r x) (r y)
        else 0
      have hSum : ∑ u ∈ f, c u • r u = 0 := by
        have hSub : ({x, y} : Finset β) ⊆ f := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hSub (by
          intro u _ hu_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
          simp [c, hu_not.1, hu_not.2])]
        rw [Finset.sum_pair hxy]
        dsimp [c]
        simp only [hxy, ↓reduceIte, neg_smul]
        calc -(inner ℝ (r x) (r y) • r x) + inner ℝ (r x) (r x) • r y
            = inner ℝ (r x) (r x) • r y - inner ℝ (r x) (r y) • r x := by abel
          _ = 0 := hLag.symm
      have hy0 : c y = 0 := hInd c hSum y hy
      dsimp [c] at hy0
      simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hy0
      have hNorm0 : ‖r x‖ = 0 := by nlinarith [norm_nonneg (r x)]
      exact hRayNe x hx (norm_eq_zero.mp hNorm0)
    refine ⟨hRayNe, hCrossNe, ?_⟩
    intro a b d hab had hbd hf hDet0
    have ha_f : a ∈ f := by rw [hf]; simp
    have hb_f : b ∈ f := by rw [hf]; simp
    have hd_f : d ∈ f := by rw [hf]; simp
    let n := crossR3 (r a) (r b)
    have hn_ne : n ≠ 0 := hCrossNe a ha_f b hb_f hab
    have hCB := hCrossBasis (r a) (r b) (r d)
    dsimp only at hCB
    rw [hDet0, zero_smul] at hCB
    let c : β → ℝ := fun u =>
      if u = a then det3Vec (r b) (r d) n
      else if u = b then det3Vec (r d) (r a) n
      else inner ℝ n n
    have hSum : ∑ u ∈ f, c u • r u = 0 := by
      rw [hf, hSum3 hab had hbd]
      dsimp [c]
      simp only [↓reduceIte, Ne.symm hab, Ne.symm had, Ne.symm hbd]
      exact hCB
    have hd0 : c d = 0 := hInd c hSum d hd_f
    dsimp [c] at hd0
    simp only [Ne.symm had, Ne.symm hbd, ↓reduceIte, real_inner_self_eq_norm_sq] at hd0
    have hNorm0 : ‖n‖ = 0 := by nlinarith [norm_nonneg n]
    exact hn_ne (norm_eq_zero.mp hNorm0)

  
  have hFullEuler : ∀ {α : Type} [DecidableEq α] (V : Finset α) (r : α → R3) (F : Finset (Finset α)),
      let E := F.biUnion (fun f => f.powersetCard 2)
      V.Nonempty →
      (∀ f ∈ F, f.card = 3 ∧ f ⊆ V) →
      (∀ w ∈ V, ∃ f ∈ F, w ∈ f) →
      (∀ e ∈ E, (F.filter (fun f => e ⊆ f)).card = 2) →
      (∀ f ∈ F, ∀ c : α → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      (∀ f₁ ∈ F, ∀ f₂ ∈ F, zhRayCone r f₁ ∩ zhRayCone r f₂ ⊆ zhRayCone r (f₁ ∩ f₂)) →
      (∀ x : R3, ∃ f ∈ F, x ∈ zhRayCone r f) →
      (V.card : ℤ) - (E.card : ℤ) + (F.card : ℤ) = 2 := by
    intro α _ V r F E _hV_ne hC2 hC3 hC4 hC5 hC6 hC7
    have hHandshake : 2 * E.card = 3 * F.card := by
      have hLHS : (∑ e ∈ E, ∑ f ∈ F, if e ⊆ f then (1 : ℕ) else 0) = E.card * 2 := by
        have hEach : ∀ e ∈ E, (∑ f ∈ F, if e ⊆ f then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [← Finset.card_filter]
          exact hC4 e he
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      have hRHS : (∑ f ∈ F, ∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0) = F.card * 3 := by
        have hEach : ∀ f ∈ F, (∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0) = 3 := by
          intro f hf
          rw [← Finset.card_filter]
          have hEq : E.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
            ext e
            simp only [Finset.mem_filter, E, Finset.mem_biUnion, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨g, _, _, hc⟩, hsub⟩
              exact ⟨hsub, hc⟩
            · rintro ⟨hsub, hc⟩
              exact ⟨⟨f, hf, hsub, hc⟩, hsub⟩
          rw [hEq, Finset.card_powersetCard, (hC2 f hf).1]
          decide
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      have hComm : (∑ e ∈ E, ∑ f ∈ F, if e ⊆ f then (1 : ℕ) else 0) =
          ∑ f ∈ F, ∑ e ∈ E, if e ⊆ f then (1 : ℕ) else 0 := Finset.sum_comm
      omega

    have hSpan : ∀ f ∈ F, ∀ q : R3, ∃ w : α → ℝ, q = ∑ u ∈ f, w u • r u := by
      intro f hf q
      obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp (hC2 f hf).1
      have hD : det3Vec (r a) (r b) (r d) ≠ 0 :=
        (hLinIndep3 r f (hC5 f hf)).2.2 a b d hab had hbd hf_eq
      let D := det3Vec (r a) (r b) (r d)
      refine ⟨fun u =>
        if u = a then det3Vec q (r b) (r d) / D
        else if u = b then det3Vec (r a) q (r d) / D
        else det3Vec (r a) (r b) q / D, ?_⟩
      rw [hf_eq, hSum3 hab had hbd]
      simp only [↓reduceIte, Ne.symm hab, Ne.symm had, Ne.symm hbd]
      simp only [div_eq_inv_mul, mul_smul, ← smul_add]
      rw [← hCramer3 (r a) (r b) (r d) q, inv_smul_smul₀ hD]

    let coneCoord : Finset α → R3 → α → ℝ := fun f q =>
      if hf : f ∈ F then Classical.choose (hSpan f hf q) else 0

    have hE1 : ∀ f ∈ F, ∀ q : R3, q = ∑ u ∈ f, (coneCoord f q u) • r u := by
      intro f hf q
      dsimp only [coneCoord]
      rw [dif_pos hf]
      exact Classical.choose_spec (hSpan f hf q)

    have hE2 : ∀ f ∈ F, ∀ q : R3, ∀ w : α → ℝ,
        q = ∑ u ∈ f, w u • r u → ∀ u ∈ f, w u = coneCoord f q u := by
      intro f hf q w hw u hu
      have hDiff : ∑ x ∈ f, (w x - coneCoord f q x) • r x = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hw, ← hE1 f hf q, sub_self]
      exact sub_eq_zero.mp (hC5 f hf _ hDiff u hu)

    have hE3 : ∀ f ∈ F, ∀ s₁ s₂ : ℝ, ∀ q₁ q₂ : R3, ∀ u ∈ f,
        coneCoord f (s₁ • q₁ + s₂ • q₂) u = s₁ * coneCoord f q₁ u + s₂ * coneCoord f q₂ u := by
      intro f hf s₁ s₂ q₁ q₂ u hu
      symm
      refine hE2 f hf (s₁ • q₁ + s₂ • q₂) (fun x => s₁ * coneCoord f q₁ x + s₂ * coneCoord f q₂ x) ?_ u hu
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← hE1 f hf q₁, ← hE1 f hf q₂]

    have hE4 : ∀ f ∈ F, ∀ w ∈ f, ∀ u ∈ f,
        coneCoord f (r w) u = if u = w then 1 else 0 := by
      intro f hf w hw u hu
      symm
      refine hE2 f hf (r w) (fun x => if x = w then 1 else 0) ?_ u hu
      have hEq : ∀ x ∈ f, (if x = w then (1 : ℝ) else 0) • r x = if x = w then r w else 0 := by
        intro x _; split_ifs with hxw
        · rw [hxw, one_smul]
        · simp
      rw [Finset.sum_congr rfl hEq, Finset.sum_ite_eq' f w, if_pos hw]

    have hE5 : ∀ f ∈ F, ∀ q : R3, q ∈ zhRayCone r f ↔ ∀ u ∈ f, 0 ≤ coneCoord f q u := by
      intro f hf q
      constructor
      · rintro ⟨w, hw0, hq⟩ u hu
        rw [← hE2 f hf q w hq u hu]
        exact hw0 u hu
      · intro hnn
        exact ⟨coneCoord f q, hnn, hE1 f hf q⟩

    have hCramerCoord : ∀ f ∈ F, ∀ a b d : α,
        a ≠ b → a ≠ d → b ≠ d → f = {a, b, d} → ∀ q : R3,
        let D := det3Vec (r a) (r b) (r d)
        coneCoord f q a = det3Vec q (r b) (r d) / D ∧
        coneCoord f q b = det3Vec (r a) q (r d) / D ∧
        coneCoord f q d = det3Vec (r a) (r b) q / D := by
      intro f hf a b d hab had hbd hf_eq q
      let D := det3Vec (r a) (r b) (r d)
      have hD : D ≠ 0 := (hLinIndep3 r f (hC5 f hf)).2.2 a b d hab had hbd hf_eq
      let w : α → ℝ := fun u =>
        if u = a then det3Vec q (r b) (r d) / D
        else if u = b then det3Vec (r a) q (r d) / D
        else det3Vec (r a) (r b) q / D
      have hw_sum : q = ∑ u ∈ f, w u • r u := by
        rw [hf_eq, hSum3 hab had hbd]
        dsimp [w]
        simp only [↓reduceIte, Ne.symm hab, Ne.symm had, Ne.symm hbd]
        simp only [div_eq_inv_mul, mul_smul, ← smul_add]
        rw [← hCramer3 (r a) (r b) (r d) q, inv_smul_smul₀ hD]
      have ha_f : a ∈ f := by rw [hf_eq]; simp
      have hb_f : b ∈ f := by rw [hf_eq]; simp
      have hd_f : d ∈ f := by rw [hf_eq]; simp
      have hwa := hE2 f hf q w hw_sum a ha_f
      have hwb := hE2 f hf q w hw_sum b hb_f
      have hwd := hE2 f hf q w hw_sum d hd_f
      dsimp [w] at hwa hwb hwd
      simp only [↓reduceIte, Ne.symm hab, Ne.symm had, Ne.symm hbd] at hwa hwb hwd
      exact ⟨hwa.symm, hwb.symm, hwd.symm⟩

    have hClosedCone : ∀ f ∈ F, IsClosed (zhRayCone r f) := by
      intro f hf
      obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp (hC2 f hf).1
      have hContCoord : ∀ i : Fin 3, Continuous (fun q : R3 => q i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hContDet1 : ∀ v w : R3, Continuous (fun q : R3 => det3Vec q v w) := by
        intro v w
        unfold det3Vec
        exact (((hContCoord 0).mul continuous_const).sub
          ((hContCoord 1).mul continuous_const)).add ((hContCoord 2).mul continuous_const)
      have hContDet2 : ∀ u w : R3, Continuous (fun q : R3 => det3Vec u q w) := by
        intro u w
        unfold det3Vec
        exact ((continuous_const.mul (((hContCoord 1).mul continuous_const).sub
          ((hContCoord 2).mul continuous_const))).sub
          (continuous_const.mul (((hContCoord 0).mul continuous_const).sub
            ((hContCoord 2).mul continuous_const)))).add
          (continuous_const.mul (((hContCoord 0).mul continuous_const).sub
            ((hContCoord 1).mul continuous_const)))
      have hContDet3 : ∀ u v : R3, Continuous (fun q : R3 => det3Vec u v q) := by
        intro u v
        unfold det3Vec
        exact ((continuous_const.mul ((continuous_const.mul (hContCoord 2)).sub
          (continuous_const.mul (hContCoord 1)))).sub
          (continuous_const.mul ((continuous_const.mul (hContCoord 2)).sub
            (continuous_const.mul (hContCoord 0))))).add
          (continuous_const.mul ((continuous_const.mul (hContCoord 1)).sub
            (continuous_const.mul (hContCoord 0))))
      have hCont_u : ∀ u ∈ f, Continuous (fun q : R3 => coneCoord f q u) := by
        intro u hu
        have hu' : u = a ∨ u = b ∨ u = d := by
          rw [hf_eq] at hu
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hu' with rfl | rfl | rfl
        · have hEq : (fun q => coneCoord f q u) =
              fun q => det3Vec q (r b) (r d) / det3Vec (r u) (r b) (r d) :=
            funext fun q => (hCramerCoord f hf u b d hab had hbd hf_eq q).1
          rw [hEq]
          exact (hContDet1 (r b) (r d)).div_const _
        · have hEq : (fun q => coneCoord f q u) =
              fun q => det3Vec (r a) q (r d) / det3Vec (r a) (r u) (r d) :=
            funext fun q => (hCramerCoord f hf a u d hab had hbd hf_eq q).2.1
          rw [hEq]
          exact (hContDet2 (r a) (r d)).div_const _
        · have hEq : (fun q => coneCoord f q u) =
              fun q => det3Vec (r a) (r b) q / det3Vec (r a) (r b) (r u) :=
            funext fun q => (hCramerCoord f hf a b u hab had hbd hf_eq q).2.2
          rw [hEq]
          exact (hContDet3 (r a) (r b)).div_const _
      have ha_f : a ∈ f := by rw [hf_eq]; simp
      have hb_f : b ∈ f := by rw [hf_eq]; simp
      have hd_f : d ∈ f := by rw [hf_eq]; simp
      have hSetEq : zhRayCone r f =
          ({q : R3 | 0 ≤ coneCoord f q a} ∩ {q : R3 | 0 ≤ coneCoord f q b}) ∩
            {q : R3 | 0 ≤ coneCoord f q d} := by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hE5 f hf q]
        rw [hf_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        tauto
      rw [hSetEq]
      exact ((isClosed_le continuous_const (hCont_u a ha_f)).inter
        (isClosed_le continuous_const (hCont_u b hb_f))).inter
        (isClosed_le continuous_const (hCont_u d hd_f))

    let triples : List (Finset α × α × α) :=
      (F.toList.flatMap fun f => V.toList.flatMap fun x => V.toList.map fun y => (f, x, y)).filter
        (fun t => decide (t.2.1 ∈ t.1 ∧ t.2.2 ∈ t.1 ∧ t.2.1 ≠ t.2.2))
    let planes_E : List (R3 × ℝ) :=
      triples.map (fun t => (crossR3 (r t.2.1) (r t.2.2), (0 : ℝ)))
    have hPlanes_ne : ∀ p ∈ planes_E, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
      rw [List.mem_filter] at ht
      have ht_dec : t.2.1 ∈ t.1 ∧ t.2.2 ∈ t.1 ∧ t.2.1 ≠ t.2.2 := of_decide_eq_true ht.2
      have ht_prod := ht.1
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at ht_prod
      rcases ht_prod with ⟨f, hf, x, _, y, _, rfl⟩
      exact (hLinIndep3 r f (hC5 f hf)).2.1 x ht_dec.1 y ht_dec.2.1 ht_dec.2.2
    obtain ⟨τ, _, hτ_avoid⟩ :=
      hAvoid.1 (BraidClosure.mkR3 1 0 0) (1 / 2) planes_E (by norm_num) hPlanes_ne
    have hDetTauNe : ∀ f ∈ F, ∀ x ∈ f, ∀ y ∈ f, x ≠ y → det3Vec (r x) (r y) τ ≠ 0 := by
      intro f hf x hx y hy hxy
      rw [← hInnerCross]
      have hxV : x ∈ V := (hC2 f hf).2 hx
      have hyV : y ∈ V := (hC2 f hf).2 hy
      have ht_mem : (f, x, y) ∈ triples := by
        rw [List.mem_filter]
        refine ⟨?_, decide_eq_true ⟨hx, hy, hxy⟩⟩
        simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList]
        exact ⟨f, hf, x, hxV, y, hyV, rfl⟩
      exact hτ_avoid (crossR3 (r x) (r y), 0) (List.mem_map.mpr ⟨(f, x, y), ht_mem, rfl⟩)
    have hTauCoordNe : ∀ f ∈ F, ∀ u ∈ f, coneCoord f τ u ≠ 0 := by
      intro f hf u hu
      obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp (hC2 f hf).1
      have hD : det3Vec (r a) (r b) (r d) ≠ 0 :=
        (hLinIndep3 r f (hC5 f hf)).2.2 a b d hab had hbd hf_eq
      have ha_f : a ∈ f := by rw [hf_eq]; simp
      have hb_f : b ∈ f := by rw [hf_eq]; simp
      have hd_f : d ∈ f := by rw [hf_eq]; simp
      obtain ⟨hca, hcb, hcd⟩ := hCramerCoord f hf a b d hab had hbd hf_eq τ
      have hu' : u = a ∨ u = b ∨ u = d := by
        rw [hf_eq] at hu
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
      rcases hu' with rfl | rfl | rfl
      · rw [hca, hDetCyc1]
        exact div_ne_zero (hDetTauNe f hf b hb_f d hd_f hbd) hD
      · rw [hcb, hDetSwap2]
        exact div_ne_zero (neg_ne_zero.mpr (hDetTauNe f hf a ha_f d hd_f had)) hD
      · rw [hcd]
        exact div_ne_zero (hDetTauNe f hf a ha_f b hb_f hab) hD

    have hIntUnique : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ q : R3,
        (∀ u ∈ f₁, 0 < coneCoord f₁ q u) →
        (∀ u ∈ f₂, 0 ≤ coneCoord f₂ q u) →
        f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ q hq₁ hq₂
      have hq_in₁ : q ∈ zhRayCone r f₁ := (hE5 f₁ hf₁ q).mpr (fun u hu => le_of_lt (hq₁ u hu))
      have hq_in₂ : q ∈ zhRayCone r f₂ := (hE5 f₂ hf₂ q).mpr hq₂
      obtain ⟨γ, _, hq_inter⟩ := hC6 f₁ hf₁ f₂ hf₂ ⟨hq_in₁, hq_in₂⟩
      let γ' : α → ℝ := fun u => if u ∈ f₁ ∩ f₂ then γ u else 0
      have hq_f₁ : q = ∑ u ∈ f₁, γ' u • r u := by
        rw [hq_inter]
        exact hSumExtend Finset.inter_subset_left γ r
      have hSub : f₁ ⊆ f₂ := by
        intro u hu
        by_contra hu_not₂
        have hu_not : u ∉ f₁ ∩ f₂ := fun h => hu_not₂ (Finset.mem_inter.mp h).2
        have hEq := hE2 f₁ hf₁ q γ' hq_f₁ u hu
        dsimp [γ'] at hEq
        rw [if_neg hu_not] at hEq
        linarith [hq₁ u hu]
      exact Finset.eq_of_subset_of_card_le hSub (by rw [(hC2 f₁ hf₁).1, (hC2 f₂ hf₂).1])

    let sgnBool : Bool → ℝ := fun b => if b then 1 else -1
    let B₂ : Finset Bool := {true, false}
    let AlgHit : α → Bool → Finset α → Prop := fun w b f =>
      w ∈ f ∧ ∀ u ∈ f \ {w}, 0 < sgnBool b * coneCoord f τ u

    have hSgnNe : ∀ b : Bool, sgnBool b ≠ 0 := by intro b; cases b <;> norm_num [sgnBool]
    have hSgnAbs : ∀ b : Bool, |sgnBool b| = 1 := by intro b; cases b <;> norm_num [sgnBool]

    have hHitCardOne : ∀ w ∈ V, ∀ b : Bool, (F.filter (fun f => AlgHit w b f)).card = 1 := by
      intro w hw b
      let F_nw := F.filter (fun g => w ∉ g)
      let Z_nw : Set R3 := ⋃ g ∈ (F_nw : Set (Finset α)), zhRayCone r g
      have hClosed_Z : IsClosed Z_nw :=
        Set.Finite.isClosed_biUnion F_nw.finite_toSet fun g hg =>
          hClosedCone g (Finset.mem_filter.mp hg).1
      have hrw_not_Z : r w ∈ Z_nwᶜ := by
        change r w ∉ Z_nw
        simp only [Z_nw, Set.mem_iUnion, Finset.mem_coe, F_nw, Finset.mem_filter, not_exists]
        rintro g ⟨hg, hw_ng⟩ hrw_g
        obtain ⟨f₀, hf₀, hw_f₀⟩ := hC3 w hw
        have hrw_f₀ : r w ∈ zhRayCone r f₀ := by
          rw [hE5 f₀ hf₀]
          intro u hu
          rw [hE4 f₀ hf₀ w hw_f₀ u hu]
          split_ifs <;> norm_num
        obtain ⟨γ, _, hrw_inter⟩ := hC6 f₀ hf₀ g hg ⟨hrw_f₀, hrw_g⟩
        let γ' : α → ℝ := fun u => if u ∈ f₀ ∩ g then γ u else 0
        have hrw_sum : r w = ∑ u ∈ f₀, γ' u • r u := by
          rw [hrw_inter]
          exact hSumExtend Finset.inter_subset_left γ r
        have h10 := hE2 f₀ hf₀ (r w) γ' hrw_sum w hw_f₀
        rw [hE4 f₀ hf₀ w hw_f₀ w hw_f₀, if_pos rfl] at h10
        have hw_not_inter : w ∉ f₀ ∩ g := fun h => hw_ng (Finset.mem_inter.mp h).2
        dsimp [γ'] at h10
        rw [if_neg hw_not_inter] at h10
        norm_num at h10
      obtain ⟨δ_w, hδ_w, hBall_w⟩ := Metric.isOpen_iff.mp hClosed_Z.isOpen_compl (r w) hrw_not_Z
      have hDenPos : 0 < 2 * ‖τ‖ + 1 := by linarith [norm_nonneg τ]
      let ε : ℝ := δ_w / (2 * ‖τ‖ + 1)
      have hε_pos : 0 < ε := div_pos hδ_w hDenPos
      let q : R3 := (1 : ℝ) • r w + (ε * sgnBool b) • τ
      have hq_ball : q ∈ Metric.ball (r w) δ_w := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hSub : q - r w = (ε * sgnBool b) • τ := by dsimp [q]; rw [one_smul]; abel
        rw [hSub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos, hSgnAbs b, mul_one]
        have hMul : ε * (2 * ‖τ‖ + 1) = δ_w := div_mul_cancel₀ δ_w (ne_of_gt hDenPos)
        nlinarith [norm_nonneg τ]
      have hq_not_Z : q ∉ Z_nw := hBall_w hq_ball
      obtain ⟨f₀, hf₀, hq_f₀⟩ := hC7 q
      have hw_f₀ : w ∈ f₀ := by
        by_contra hw_not
        apply hq_not_Z
        exact Set.mem_iUnion₂.mpr ⟨f₀, Finset.mem_filter.mpr ⟨hf₀, hw_not⟩, hq_f₀⟩
      have hHit₀ : AlgHit w b f₀ := by
        refine ⟨hw_f₀, fun u hu => ?_⟩
        obtain ⟨hu_f₀, hu_ne⟩ := Finset.mem_sdiff.mp hu
        rw [Finset.mem_singleton] at hu_ne
        have hnn : 0 ≤ coneCoord f₀ q u := (hE5 f₀ hf₀ q).mp hq_f₀ u hu_f₀
        rw [hE3 f₀ hf₀ 1 (ε * sgnBool b) (r w) τ u hu_f₀,
            hE4 f₀ hf₀ w hw_f₀ u hu_f₀, if_neg hu_ne, mul_zero, zero_add, mul_assoc] at hnn
        have hge0 : 0 ≤ sgnBool b * coneCoord f₀ τ u :=
          nonneg_of_mul_nonneg_right hnn hε_pos
        have hne0 : sgnBool b * coneCoord f₀ τ u ≠ 0 :=
          mul_ne_zero (hSgnNe b) (hTauCoordNe f₀ hf₀ u hu_f₀)
        exact lt_of_le_of_ne hge0 hne0.symm
      have hUniq : ∀ f₁ ∈ F, ∀ _ : AlgHit w b f₁, f₁ = f₀ := by
        intro f₁ hf₁ h₁
        let M_w : ℝ := |coneCoord f₁ τ w| + |coneCoord f₀ τ w| + 2
        have hM_pos : 0 < M_w := by
          dsimp [M_w]
          linarith [abs_nonneg (coneCoord f₁ τ w), abs_nonneg (coneCoord f₀ τ w)]
        let ε' : ℝ := 1 / M_w
        have hε'_pos : 0 < ε' := div_pos zero_lt_one hM_pos
        let q' : R3 := (1 : ℝ) • r w + (ε' * sgnBool b) • τ
        have hPos_on : ∀ g ∈ F, AlgHit w b g →
            |coneCoord g τ w| < M_w → ∀ u ∈ g, 0 < coneCoord g q' u := by
          intro g hg hHit hLt u hu
          rw [hE3 g hg 1 (ε' * sgnBool b) (r w) τ u hu,
              hE4 g hg w hHit.1 u hu]
          by_cases huw : u = w
          · subst huw
            simp only [↓reduceIte, mul_one]
            have hAbs : |(ε' * sgnBool b) * coneCoord g τ u| < 1 := by
              rw [abs_mul, abs_mul, abs_of_pos hε'_pos, hSgnAbs b, mul_one]
              dsimp [ε']
              rw [one_div_mul_eq_div, div_lt_one hM_pos]
              exact hLt
            linarith [(abs_lt.mp hAbs).1]
          · simp only [huw, ↓reduceIte, mul_zero, zero_add, mul_assoc]
            have hu_sdiff : u ∈ g \ {w} :=
              Finset.mem_sdiff.mpr ⟨hu, Finset.notMem_singleton.mpr huw⟩
            exact mul_pos hε'_pos (hHit.2 u hu_sdiff)
        have hq'₁ : ∀ u ∈ f₁, 0 < coneCoord f₁ q' u :=
          hPos_on f₁ hf₁ h₁ (by dsimp [M_w]; linarith [abs_nonneg (coneCoord f₀ τ w)])
        have hq'₀ : ∀ u ∈ f₀, 0 ≤ coneCoord f₀ q' u := fun u hu =>
          le_of_lt (hPos_on f₀ hf₀ hHit₀
            (by dsimp [M_w]; linarith [abs_nonneg (coneCoord f₁ τ w)]) u hu)
        exact hIntUnique f₁ hf₁ f₀ hf₀ q' hq'₁ hq'₀
      rw [Finset.card_eq_one]
      refine ⟨f₀, ?_⟩
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hg => hUniq g hg.1 hg.2, fun h => h ▸ ⟨hf₀, hHit₀⟩⟩

    have hDoubleCount : 2 * V.card = F.card + 4 := by
      have hB₂_sum : ∀ g : Bool → ℕ, ∑ b ∈ B₂, g b = g true + g false := by
        intro g
        dsimp [B₂]
        rw [Finset.sum_pair (by decide)]
      have hLHS : (∑ w ∈ V, ∑ b ∈ B₂, ∑ f ∈ F, if AlgHit w b f then (1 : ℕ) else 0) = V.card * 2 := by
        have hEachW : ∀ w ∈ V, (∑ b ∈ B₂, ∑ f ∈ F, if AlgHit w b f then (1 : ℕ) else 0) = 2 := by
          intro w hw
          rw [hB₂_sum]
          have ht : (∑ f ∈ F, if AlgHit w true f then (1 : ℕ) else 0) = 1 := by
            rw [← Finset.card_filter]; exact hHitCardOne w hw true
          have hf : (∑ f ∈ F, if AlgHit w false f then (1 : ℕ) else 0) = 1 := by
            rw [← Finset.card_filter]; exact hHitCardOne w hw false
          omega
        rw [Finset.sum_congr rfl hEachW, Finset.sum_const, smul_eq_mul]

      obtain ⟨f_pos, hf_pos, hτ_pos_in⟩ := hC7 τ
      have hf_pos_coord : ∀ u ∈ f_pos, 0 < coneCoord f_pos τ u := by
        intro u hu
        exact lt_of_le_of_ne ((hE5 f_pos hf_pos τ).mp hτ_pos_in u hu)
          (hTauCoordNe f_pos hf_pos u hu).symm
      obtain ⟨f_neg, hf_neg, hτ_neg_in⟩ := hC7 ((-1 : ℝ) • τ)
      have hf_neg_coord : ∀ u ∈ f_neg, coneCoord f_neg τ u < 0 := by
        intro u hu
        have hnn : 0 ≤ coneCoord f_neg ((-1 : ℝ) • τ + (0 : ℝ) • τ) u := by
          simpa using (hE5 f_neg hf_neg ((-1 : ℝ) • τ)).mp hτ_neg_in u hu
        rw [hE3 f_neg hf_neg (-1) 0 τ τ u hu] at hnn
        have hle : coneCoord f_neg τ u ≤ 0 := by linarith
        exact lt_of_le_of_ne hle (hTauCoordNe f_neg hf_neg u hu)
      have hPosNeNeg : f_pos ≠ f_neg := by
        intro hEq
        have hCardPos : 0 < f_pos.card := by rw [(hC2 f_pos hf_pos).1]; decide
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hCardPos
        have h1 := hf_pos_coord u₀ hu₀
        have h2 : coneCoord f_pos τ u₀ < 0 := hEq ▸ hf_neg_coord u₀ (hEq ▸ hu₀)
        linarith

      have hRHS : (∑ f ∈ F, ∑ w ∈ V, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0) = F.card + 4 := by
        have hEachF : ∀ f ∈ F,
            (∑ w ∈ V, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0) =
              1 + (if f = f_pos then 2 else 0) + (if f = f_neg then 2 else 0) := by
          intro f hf
          have hSubV : (∑ w ∈ V, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0) =
              ∑ w ∈ f, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0 := by
            symm
            refine Finset.sum_subset (hC2 f hf).2 ?_
            intro w _ hw_not
            rw [hB₂_sum]
            have hnt : ¬ AlgHit w true f := fun h => hw_not h.1
            have hnf : ¬ AlgHit w false f := fun h => hw_not h.1
            simp [hnt, hnf]
          rw [hSubV]
          obtain ⟨a, b, d, hab, had, hbd, hf_eq⟩ := Finset.card_eq_three.mp (hC2 f hf).1
          have ha_f : a ∈ f := by rw [hf_eq]; simp
          have hb_f : b ∈ f := by rw [hf_eq]; simp
          have hd_f : d ∈ f := by rw [hf_eq]; simp
          let la := coneCoord f τ a
          let lb := coneCoord f τ b
          let ld := coneCoord f τ d
          have hla : la ≠ 0 := hTauCoordNe f hf a ha_f
          have hlb : lb ≠ 0 := hTauCoordNe f hf b hb_f
          have hld : ld ≠ 0 := hTauCoordNe f hf d hd_f
          have hSdiff_a : f \ {a} = {b, d} := by
            rw [hf_eq]; ext u
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact absurd rfl hne
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), Ne.symm hab⟩
              · exact ⟨Or.inr (Or.inr rfl), Ne.symm had⟩
          have hSdiff_b : f \ {b} = {a, d} := by
            rw [hf_eq]; ext u
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hab⟩
              · exact ⟨Or.inr (Or.inr rfl), Ne.symm hbd⟩
          have hSdiff_d : f \ {d} = {a, b} := by
            rw [hf_eq]; ext u
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hne
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, had⟩
              · exact ⟨Or.inr (Or.inl rfl), hbd⟩
          have hHit_a : ∀ s : Bool,
              AlgHit a s f ↔ (0 < sgnBool s * lb ∧ 0 < sgnBool s * ld) := by
            intro s
            dsimp only [AlgHit, lb, ld]
            rw [hSdiff_a]
            simp only [ha_f, true_and, Finset.mem_insert, Finset.mem_singleton,
              forall_eq_or_imp, forall_eq]
          have hHit_b : ∀ s : Bool,
              AlgHit b s f ↔ (0 < sgnBool s * la ∧ 0 < sgnBool s * ld) := by
            intro s
            dsimp only [AlgHit, la, ld]
            rw [hSdiff_b]
            simp only [hb_f, true_and, Finset.mem_insert, Finset.mem_singleton,
              forall_eq_or_imp, forall_eq]
          have hHit_d : ∀ s : Bool,
              AlgHit d s f ↔ (0 < sgnBool s * la ∧ 0 < sgnBool s * lb) := by
            intro s
            dsimp only [AlgHit, la, lb]
            rw [hSdiff_d]
            simp only [hd_f, true_and, Finset.mem_insert, Finset.mem_singleton,
              forall_eq_or_imp, forall_eq]
          have hLHS_f := hSum3 hab had hbd (fun w => ∑ s ∈ B₂, if AlgHit w s f then (1 : ℕ) else 0)
          rw [← hf_eq] at hLHS_f
          rw [hLHS_f, hB₂_sum, hB₂_sum, hB₂_sum]
          simp only [hHit_a, hHit_b, hHit_d, sgnBool, ↓reduceIte, one_mul, neg_one_mul]
          have hNotPos_of_lt : ∀ u ∈ f, coneCoord f τ u < 0 → f ≠ f_pos := by
            intro u hu hlt hEq
            have hp := hf_pos_coord u (hEq ▸ hu)
            rw [← hEq] at hp
            linarith
          have hNotNeg_of_gt : ∀ u ∈ f, 0 < coneCoord f τ u → f ≠ f_neg := by
            intro u hu hgt hEq
            have hn := hf_neg_coord u (hEq ▸ hu)
            rw [← hEq] at hn
            linarith
          rcases lt_or_gt_of_ne hla with hla_lt | hla_gt <;>
            rcases lt_or_gt_of_ne hlb with hlb_lt | hlb_gt <;>
            rcases lt_or_gt_of_ne hld with hld_lt | hld_gt
          · have hf_eq_neg : f = f_neg := by
              refine hIntUnique f hf f_neg hf_neg ((-1 : ℝ) • τ) ?_ ?_
              · intro u hu
                have hEq : coneCoord f ((-1 : ℝ) • τ) u = - coneCoord f τ u := by
                  have := hE3 f hf (-1) 0 τ τ u hu
                  simpa using this
                rw [hEq]
                rw [hf_eq] at hu
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · linarith
                · rcases Finset.mem_insert.mp hu' with rfl | hu''
                  · linarith
                  · rw [Finset.mem_singleton.mp hu'']; linarith
              · intro u hu
                have hEq : coneCoord f_neg ((-1 : ℝ) • τ) u = - coneCoord f_neg τ u := by
                  have := hE3 f_neg hf_neg (-1) 0 τ τ u hu
                  simpa using this
                rw [hEq]; linarith [hf_neg_coord u hu]
            have na : ¬ (0 < la) := not_lt.mpr (le_of_lt hla_lt)
            have nb : ¬ (0 < lb) := not_lt.mpr (le_of_lt hlb_lt)
            have nd : ¬ (0 < ld) := not_lt.mpr (le_of_lt hld_lt)
            simp [hf_eq_neg, hPosNeNeg.symm, hla_lt, hlb_lt, hld_lt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt a ha_f hla_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt d hd_f hld_gt
            have na : ¬ (0 < la) := not_lt.mpr (le_of_lt hla_lt)
            have nb : ¬ (0 < lb) := not_lt.mpr (le_of_lt hlb_lt)
            have nd : ¬ (ld < 0) := not_lt.mpr (le_of_lt hld_gt)
            simp [h1, h2, hla_lt, hlb_lt, hld_gt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt a ha_f hla_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt b hb_f hlb_gt
            have na : ¬ (0 < la) := not_lt.mpr (le_of_lt hla_lt)
            have nb : ¬ (lb < 0) := not_lt.mpr (le_of_lt hlb_gt)
            have nd : ¬ (0 < ld) := not_lt.mpr (le_of_lt hld_lt)
            simp [h1, h2, hla_lt, hlb_gt, hld_lt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt a ha_f hla_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt b hb_f hlb_gt
            have na : ¬ (0 < la) := not_lt.mpr (le_of_lt hla_lt)
            have nb : ¬ (lb < 0) := not_lt.mpr (le_of_lt hlb_gt)
            have nd : ¬ (ld < 0) := not_lt.mpr (le_of_lt hld_gt)
            simp [h1, h2, hla_lt, hlb_gt, hld_gt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt b hb_f hlb_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt a ha_f hla_gt
            have na : ¬ (la < 0) := not_lt.mpr (le_of_lt hla_gt)
            have nb : ¬ (0 < lb) := not_lt.mpr (le_of_lt hlb_lt)
            have nd : ¬ (0 < ld) := not_lt.mpr (le_of_lt hld_lt)
            simp [h1, h2, hla_gt, hlb_lt, hld_lt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt b hb_f hlb_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt a ha_f hla_gt
            have na : ¬ (la < 0) := not_lt.mpr (le_of_lt hla_gt)
            have nb : ¬ (0 < lb) := not_lt.mpr (le_of_lt hlb_lt)
            have nd : ¬ (ld < 0) := not_lt.mpr (le_of_lt hld_gt)
            simp [h1, h2, hla_gt, hlb_lt, hld_gt, na, nb, nd]
          · have h1 : f ≠ f_pos := hNotPos_of_lt d hd_f hld_lt
            have h2 : f ≠ f_neg := hNotNeg_of_gt a ha_f hla_gt
            have na : ¬ (la < 0) := not_lt.mpr (le_of_lt hla_gt)
            have nb : ¬ (lb < 0) := not_lt.mpr (le_of_lt hlb_gt)
            have nd : ¬ (0 < ld) := not_lt.mpr (le_of_lt hld_lt)
            simp [h1, h2, hla_gt, hlb_gt, hld_lt, na, nb, nd]
          · have hf_eq_pos : f = f_pos := by
              refine hIntUnique f hf f_pos hf_pos τ ?_ (fun u hu => le_of_lt (hf_pos_coord u hu))
              intro u hu
              rw [hf_eq] at hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hla_gt
              · rcases Finset.mem_insert.mp hu' with rfl | hu''
                · exact hlb_gt
                · rw [Finset.mem_singleton.mp hu'']; exact hld_gt
            have na : ¬ (la < 0) := not_lt.mpr (le_of_lt hla_gt)
            have nb : ¬ (lb < 0) := not_lt.mpr (le_of_lt hlb_gt)
            have nd : ¬ (ld < 0) := not_lt.mpr (le_of_lt hld_gt)
            simp [hf_eq_pos, hPosNeNeg, hla_gt, hlb_gt, hld_gt, na, nb, nd]
        rw [Finset.sum_congr rfl hEachF, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_ite_eq' F f_pos, if_pos hf_pos,
            Finset.sum_ite_eq' F f_neg, if_pos hf_neg]
      have hSwap : (∑ w ∈ V, ∑ b ∈ B₂, ∑ f ∈ F, if AlgHit w b f then (1 : ℕ) else 0) =
          ∑ f ∈ F, ∑ w ∈ V, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0 := by
        calc (∑ w ∈ V, ∑ b ∈ B₂, ∑ f ∈ F, if AlgHit w b f then (1 : ℕ) else 0)
            = ∑ w ∈ V, ∑ f ∈ F, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ f ∈ F, ∑ w ∈ V, ∑ b ∈ B₂, if AlgHit w b f then (1 : ℕ) else 0 :=
              Finset.sum_comm
      omega

    omega

  
  have hHalfEuler : ∀ {α : Type} [DecidableEq α]
      (V V_bdry : Finset α) (r : α → R3) (F E_bdry : Finset (Finset α)),
      let E := F.biUnion (fun f => f.powersetCard 2)
      V.Nonempty →
      E_bdry.Nonempty →
      (∀ f ∈ F, f.card = 3 ∧ f ⊆ V) →
      (∀ w ∈ V, ∃ f ∈ F, w ∈ f) →
      (∀ w : α, w ∈ V_bdry ↔ w ∈ V ∧ (r w) 2 = 0) →
      (∀ e : Finset α, e ∈ E_bdry ↔ e ∈ E ∧ ∀ y ∈ e, (r y) 2 = 0) →
      (∀ e ∈ E,
        (e ∈ E_bdry → (F.filter (fun f => e ⊆ f)).card = 1) ∧
        (e ∉ E_bdry → (F.filter (fun f => e ⊆ f)).card = 2)) →
      (∀ w ∈ V_bdry, (E_bdry.filter (fun e => w ∈ e)).card = 2) →
      (∀ f ∈ F, ∀ c : α → ℝ, (∑ y ∈ f, c y • r y = 0) → ∀ y ∈ f, c y = 0) →
      (∀ f₁ ∈ F, ∀ f₂ ∈ F, zhRayCone r f₁ ∩ zhRayCone r f₂ ⊆ zhRayCone r (f₁ ∩ f₂)) →
      (∀ f ∈ F, ∀ y ∈ f, 0 ≤ (r y) 2) →
      (∀ x : R3, 0 ≤ x 2 → ∃ f ∈ F, x ∈ zhRayCone r f) →
      (V.card : ℤ) - (E.card : ℤ) + (F.card : ℤ) = 1 := by
    intro α _ V V_bdry r F E_bdry E _hH1 hH2 hH3 hH4 hH5 hH6 hH7 hH8 hH9 hH10 hH11 hH12
    have hVbdry_sub : V_bdry ⊆ V := fun w hw => ((hH5 w).mp hw).1
    have hE_props : ∀ e ∈ E, e.card = 2 ∧ e ⊆ V ∧ ∃ f ∈ F, e ⊆ f := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨f, hf, he_pow⟩
      rcases Finset.mem_powersetCard.mp he_pow with ⟨he_sub, he_card⟩
      exact ⟨he_card, Finset.Subset.trans he_sub (hH3 f hf).2, f, hf, he_sub⟩
    have hEbdry_props : ∀ e ∈ E_bdry, e.card = 2 ∧ e ⊆ V_bdry ∧ ∃ f ∈ F, e ⊆ f := by
      intro e he
      obtain ⟨heE, hz0⟩ := (hH6 e).mp he
      obtain ⟨he_card, he_subV, hf_ex⟩ := hE_props e heE
      refine ⟨he_card, fun y hy => (hH5 y).mpr ⟨he_subV hy, hz0 y hy⟩, hf_ex⟩

    have hCardBdry : V_bdry.card = E_bdry.card := by
      have hLHS : (∑ w ∈ V_bdry, ∑ e ∈ E_bdry, if w ∈ e then (1 : ℕ) else 0) = V_bdry.card * 2 := by
        have hEach : ∀ w ∈ V_bdry, (∑ e ∈ E_bdry, if w ∈ e then (1 : ℕ) else 0) = 2 := by
          intro w hw
          rw [← Finset.card_filter]
          exact hH8 w hw
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      have hRHS : (∑ e ∈ E_bdry, ∑ w ∈ V_bdry, if w ∈ e then (1 : ℕ) else 0) = E_bdry.card * 2 := by
        have hEach : ∀ e ∈ E_bdry, (∑ w ∈ V_bdry, if w ∈ e then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [← Finset.card_filter]
          have hEq : V_bdry.filter (fun w => w ∈ e) = e := by
            ext w
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hw => ⟨(hEbdry_props e he).2.1 hw, hw⟩⟩
          rw [hEq]
          exact (hEbdry_props e he).1
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
      have hComm : (∑ w ∈ V_bdry, ∑ e ∈ E_bdry, if w ∈ e then (1 : ℕ) else 0) =
          ∑ e ∈ E_bdry, ∑ w ∈ V_bdry, if w ∈ e then (1 : ℕ) else 0 := Finset.sum_comm
      omega

    have hSubConeInter : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ s₁ ⊆ f₁, ∀ s₂ ⊆ f₂,
        zhRayCone r s₁ ∩ zhRayCone r s₂ ⊆ zhRayCone r (s₁ ∩ s₂) := by
      rintro f₁ hf₁ f₂ hf₂ s₁ hs₁ s₂ hs₂ x ⟨⟨α₁, hα₁_nn, hx₁⟩, ⟨α₂, hα₂_nn, hx₂⟩⟩
      let α₁' : α → ℝ := fun y => if y ∈ s₁ then α₁ y else 0
      let α₂' : α → ℝ := fun y => if y ∈ s₂ then α₂ y else 0
      have hx_f₁ : x = ∑ y ∈ f₁, α₁' y • r y := hx₁.trans (hSumExtend hs₁ α₁ r)
      have hx_f₂ : x = ∑ y ∈ f₂, α₂' y • r y := hx₂.trans (hSumExtend hs₂ α₂ r)
      have h_in₁ : x ∈ zhRayCone r f₁ :=
        ⟨α₁', fun y _ => by dsimp [α₁']; split_ifs with h; exact hα₁_nn y h; norm_num, hx_f₁⟩
      have h_in₂ : x ∈ zhRayCone r f₂ :=
        ⟨α₂', fun y _ => by dsimp [α₂']; split_ifs with h; exact hα₂_nn y h; norm_num, hx_f₂⟩
      obtain ⟨γ, hγ_nn, hx_inter⟩ := hH10 f₁ hf₁ f₂ hf₂ ⟨h_in₁, h_in₂⟩
      let γ' : α → ℝ := fun y => if y ∈ f₁ ∩ f₂ then γ y else 0
      have hγ'_f₁ : x = ∑ y ∈ f₁, γ' y • r y := hx_inter.trans (hSumExtend Finset.inter_subset_left γ r)
      have hγ'_f₂ : x = ∑ y ∈ f₂, γ' y • r y := hx_inter.trans (hSumExtend Finset.inter_subset_right γ r)
      have hEq₁ : ∀ y ∈ f₁, γ' y = α₁' y := by
        intro y hy
        refine sub_eq_zero.mp (hH9 f₁ hf₁ (fun u => γ' u - α₁' u) ?_ y hy)
        simp only [sub_smul, Finset.sum_sub_distrib, ← hγ'_f₁, ← hx_f₁, sub_self]
      have hEq₂ : ∀ y ∈ f₂, γ' y = α₂' y := by
        intro y hy
        refine sub_eq_zero.mp (hH9 f₂ hf₂ (fun u => γ' u - α₂' u) ?_ y hy)
        simp only [sub_smul, Finset.sum_sub_distrib, ← hγ'_f₂, ← hx_f₂, sub_self]
      refine ⟨γ, fun y hy => hγ_nn y (Finset.inter_subset_inter hs₁ hs₂ hy), ?_⟩
      rw [hx_inter]
      refine (Finset.sum_subset (Finset.inter_subset_inter hs₁ hs₂) ?_).symm
      intro y hy_f12 hy_not_s12
      obtain ⟨hy_f1, hy_f2⟩ := Finset.mem_inter.mp hy_f12
      by_cases hy_s1 : y ∈ s₁
      · have hy_not_s2 : y ∉ s₂ := fun hy_s2 => hy_not_s12 (Finset.mem_inter.mpr ⟨hy_s1, hy_s2⟩)
        have h0 : γ y = 0 := by
          have := hEq₂ y hy_f2
          dsimp [γ', α₂'] at this
          rwa [if_pos hy_f12, if_neg hy_not_s2] at this
        simp [h0]
      · have h0 : γ y = 0 := by
          have := hEq₁ y hy_f1
          dsimp [γ', α₁'] at this
          rwa [if_pos hy_f12, if_neg hy_s1] at this
        simp [h0]

    let southPole : R3 := BraidClosure.mkR3 0 0 (-1)
    let r_ext : Option α → R3 := fun z =>
      match z with
      | some y => r y
      | none => southPole
    let coord2 : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun q => q 2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hSouth2 : coord2 southPole = -1 := rfl

    let liftSet : Finset α → Finset (Option α) := fun s => s.image Option.some
    let coneSet : Finset α → Finset (Option α) := fun e => insert none (liftSet e)
    have hInjSome : Function.Injective (@Option.some α) := Option.some_injective α
    have hInjLift : Function.Injective liftSet := Finset.image_injective hInjSome
    have hNoneNotLift : ∀ s : Finset α, none ∉ liftSet s := by intro s; simp [liftSet]
    have hCardLift : ∀ s : Finset α, (liftSet s).card = s.card :=
      fun s => Finset.card_image_of_injective s hInjSome
    have hCardCone : ∀ s : Finset α, (coneSet s).card = s.card + 1 := by
      intro s
      dsimp [coneSet]
      rw [Finset.card_insert_of_notMem (hNoneNotLift s), hCardLift s]
    have hInjCone : Function.Injective coneSet := by
      intro s₁ s₂ hEq
      have hEr := congrArg (fun t => t.erase none) hEq
      dsimp [coneSet] at hEr
      rw [Finset.erase_insert (hNoneNotLift s₁), Finset.erase_insert (hNoneNotLift s₂)] at hEr
      exact hInjLift hEr
    have hLiftInter : ∀ s₁ s₂ : Finset α, liftSet (s₁ ∩ s₂) = liftSet s₁ ∩ liftSet s₂ :=
      fun s₁ s₂ => Finset.image_inter s₁ s₂ hInjSome

    let V_ext : Finset (Option α) := coneSet V
    let F_top : Finset (Finset (Option α)) := F.image liftSet
    let F_bot : Finset (Finset (Option α)) := E_bdry.image coneSet
    let F_ext : Finset (Finset (Option α)) := F_top ∪ F_bot
    let E_ext : Finset (Finset (Option α)) := F_ext.biUnion (fun f' => f'.powersetCard 2)
    let E_top : Finset (Finset (Option α)) := E.image liftSet
    let E_cone : Finset (Finset (Option α)) := V_bdry.image (fun w => ({none, some w} : Finset (Option α)))

    have hDisj_F : Disjoint F_top F_bot := by
      rw [Finset.disjoint_left]
      intro f' hf_top hf_bot
      rcases Finset.mem_image.mp hf_top with ⟨f, _, rfl⟩
      rcases Finset.mem_image.mp hf_bot with ⟨e, _, hEq⟩
      have hn : none ∈ coneSet e := Finset.mem_insert_self none (liftSet e)
      rw [hEq] at hn
      exact hNoneNotLift f hn
    have hCard_Vext : V_ext.card = V.card + 1 := hCardCone V
    have hCard_Fext : F_ext.card = F.card + E_bdry.card := by
      rw [Finset.card_union_of_disjoint hDisj_F,
          Finset.card_image_of_injective F hInjLift,
          Finset.card_image_of_injective E_bdry hInjCone]

    have hEext_eq : E_ext = E_top ∪ E_cone := by
      ext s
      simp only [E_ext, F_ext, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_union]
      constructor
      · rintro ⟨f', hf' | hf', hs_sub, hs_card⟩
        · rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
          let e := f.filter (fun y => some y ∈ s)
          have hLift_e : liftSet e = s := by
            ext z
            simp only [liftSet, e, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨y, ⟨_, hy_s⟩, rfl⟩; exact hy_s
            · intro hz
              rcases Finset.mem_image.mp (hs_sub hz) with ⟨y, hy_f, rfl⟩
              exact ⟨y, ⟨hy_f, hz⟩, rfl⟩
          have he_card : e.card = 2 := by rw [← hCardLift e, hLift_e, hs_card]
          have he_E : e ∈ E :=
            Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ f, he_card⟩⟩
          exact Or.inl (Finset.mem_image.mpr ⟨e, he_E, hLift_e⟩)
        · rcases Finset.mem_image.mp hf' with ⟨e, he_bdry, rfl⟩
          by_cases hnone : none ∈ s
          · have hErCard : (s.erase none).card = 1 := by
              rw [Finset.card_erase_of_mem hnone, hs_card]
            obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hErCard
            have hz_mem : z ∈ s.erase none := by rw [hz_eq]; simp
            obtain ⟨hz_ne, hz_s⟩ := Finset.mem_erase.mp hz_mem
            have hs_eq : s = {none, z} := by
              rw [← Finset.insert_erase hnone, hz_eq]
            have hz_cone : z ∈ coneSet e := hs_sub hz_s
            rcases Finset.mem_insert.mp hz_cone with rfl | hz_lift
            · exact absurd rfl hz_ne
            · rcases Finset.mem_image.mp hz_lift with ⟨w, hw_e, rfl⟩
              have hw_bdry : w ∈ V_bdry := (hEbdry_props e he_bdry).2.1 hw_e
              exact Or.inr (Finset.mem_image.mpr ⟨w, hw_bdry, hs_eq.symm⟩)
          · have hs_lift : s ⊆ liftSet e := by
              intro z hz
              rcases Finset.mem_insert.mp (hs_sub hz) with rfl | hz_l
              · exact absurd hz hnone
              · exact hz_l
            have hs_eq : s = liftSet e :=
              Finset.eq_of_subset_of_card_le hs_lift
                (by rw [hCardLift e, (hEbdry_props e he_bdry).1, hs_card])
            exact Or.inl (Finset.mem_image.mpr ⟨e, ((hH6 e).mp he_bdry).1, hs_eq.symm⟩)
      · rintro (hs_top | hs_cone)
        · rcases Finset.mem_image.mp hs_top with ⟨e, he_E, rfl⟩
          obtain ⟨he_card, _, f, hf, he_sub⟩ := hE_props e he_E
          refine ⟨liftSet f, Or.inl (Finset.mem_image_of_mem _ hf), ?_, ?_⟩
          · exact Finset.image_subset_image he_sub
          · rw [hCardLift e, he_card]
        · rcases Finset.mem_image.mp hs_cone with ⟨w, hw_bdry, rfl⟩
          have hPos : 0 < (E_bdry.filter (fun e => w ∈ e)).card := by
            rw [hH8 w hw_bdry]; decide
          obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hPos
          obtain ⟨he_bdry, hw_e⟩ := Finset.mem_filter.mp he_mem
          refine ⟨coneSet e, Or.inr (Finset.mem_image_of_mem _ he_bdry), ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_insert_self none (liftSet e)
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw_e)
          · exact Finset.card_pair (by simp)

    have hCard_Eext : E_ext.card = E.card + V_bdry.card := by
      have hDisj_E : Disjoint E_top E_cone := by
        rw [Finset.disjoint_left]
        intro s hs_top hs_cone
        rcases Finset.mem_image.mp hs_top with ⟨e, _, rfl⟩
        rcases Finset.mem_image.mp hs_cone with ⟨w, _, hEq⟩
        have hn : none ∈ ({none, some w} : Finset (Option α)) := by simp
        rw [hEq] at hn
        exact hNoneNotLift e hn
      have hInjPair : Function.Injective (fun w : α => ({none, some w} : Finset (Option α))) := by
        intro w₁ w₂ hEq
        have hEq' : coneSet {w₁} = coneSet {w₂} := by simpa [coneSet, liftSet] using hEq
        exact Finset.singleton_injective (hInjCone hEq')
      rw [hEext_eq, Finset.card_union_of_disjoint hDisj_E,
          Finset.card_image_of_injective E hInjLift,
          Finset.card_image_of_injective V_bdry hInjPair]

    have hLiftCone : ∀ s : Finset α, ∀ x : R3,
        x ∈ zhRayCone r_ext (liftSet s) ↔ x ∈ zhRayCone r s := by
      intro s x
      constructor
      · rintro ⟨w, hw_nn, hx⟩
        refine ⟨fun y => w (some y), fun y hy => hw_nn (some y) (Finset.mem_image_of_mem _ hy), ?_⟩
        rw [hx]
        exact Finset.sum_image (f := fun z => w z • r_ext z) (fun _ _ _ _ h => hInjSome h)
      · rintro ⟨α_w, hα_nn, hx⟩
        let w : Option α → ℝ := fun z => match z with | some y => α_w y | none => 0
        refine ⟨w, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact hα_nn y hy
        · rw [hx]
          symm
          exact Finset.sum_image (f := fun z => w z • r_ext z) (fun _ _ _ _ h => hInjSome h)

    have hBotCone : ∀ e : Finset α, ∀ x : R3,
        x ∈ zhRayCone r_ext (coneSet e) ↔
          ∃ (t : ℝ) (u : R3), 0 ≤ t ∧ u ∈ zhRayCone r e ∧ x = t • southPole + u := by
      intro e x
      constructor
      · rintro ⟨w, hw_nn, hx⟩
        dsimp [coneSet] at hx
        rw [Finset.sum_insert (hNoneNotLift e)] at hx
        refine ⟨w none, ∑ z ∈ liftSet e, w z • r_ext z,
          hw_nn none (Finset.mem_insert_self _ _), ?_, hx⟩
        rw [← hLiftCone e]
        exact ⟨w, fun z hz => hw_nn z (Finset.mem_insert_of_mem hz), rfl⟩
      · rintro ⟨t, u, ht_nn, ⟨α_u, hα_nn, hu_eq⟩, rfl⟩
        let w : Option α → ℝ := fun z => match z with | some y => α_u y | none => t
        refine ⟨w, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz_lift
          · exact ht_nn
          · rcases Finset.mem_image.mp hz_lift with ⟨y, hy, rfl⟩
            exact hα_nn y hy
        · dsimp [coneSet]
          rw [Finset.sum_insert (hNoneNotLift e)]
          congr 1
          rw [hu_eq]
          symm
          exact Finset.sum_image (f := fun z => w z • r_ext z) (fun _ _ _ _ h => hInjSome h)

    have hCoord2_nonneg_of_F : ∀ f ∈ F, ∀ x ∈ zhRayCone r f, 0 ≤ coord2 x := by
      rintro f hf x ⟨α_w, hα_nn, rfl⟩
      rw [map_sum]
      refine Finset.sum_nonneg fun y hy => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hα_nn y hy) (hH11 f hf y hy)

    have hCoord2_zero_of_Ebdry : ∀ e ∈ E_bdry, ∀ u ∈ zhRayCone r e, coord2 u = 0 := by
      rintro e he u ⟨α_w, _, rfl⟩
      rw [map_sum]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [map_smul, smul_eq_mul]
      have hz0 : coord2 (r y) = 0 := ((hH6 e).mp he).2 y hy
      rw [hz0, mul_zero]

    have hExtEuler : (V_ext.card : ℤ) - (E_ext.card : ℤ) + (F_ext.card : ℤ) = 2 := by
      refine hFullEuler V_ext r_ext F_ext ⟨none, Finset.mem_insert_self _ _⟩ ?_ ?_ ?_ ?_ ?_ ?_
      · intro f' hf'
        rcases Finset.mem_union.mp hf' with hf_top | hf_bot
        · rcases Finset.mem_image.mp hf_top with ⟨f, hf, rfl⟩
          refine ⟨by rw [hCardLift, (hH3 f hf).1], ?_⟩
          intro z hz
          exact Finset.mem_insert_of_mem (Finset.image_subset_image (hH3 f hf).2 hz)
        · rcases Finset.mem_image.mp hf_bot with ⟨e, he, rfl⟩
          refine ⟨by rw [hCardCone, (hEbdry_props e he).1], ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz_l
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.image_subset_image (Finset.Subset.trans (hEbdry_props e he).2.1 hVbdry_sub) hz_l)
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz_l
        · obtain ⟨e₀, he₀⟩ := hH2
          exact ⟨coneSet e₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₀),
            Finset.mem_insert_self _ _⟩
        · rcases Finset.mem_image.mp hz_l with ⟨w, hw, rfl⟩
          obtain ⟨f, hf, hw_f⟩ := hH4 w hw
          exact ⟨liftSet f, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf),
            Finset.mem_image_of_mem _ hw_f⟩
      · intro s hs
        change (F_ext.filter (fun f' => s ⊆ f')).card = 2
        have hDisjFilt : Disjoint (F_top.filter (fun f' => s ⊆ f'))
            (F_bot.filter (fun f' => s ⊆ f')) :=
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hDisj_F
        rw [show F_ext = F_top ∪ F_bot from rfl, Finset.filter_union,
            Finset.card_union_of_disjoint hDisjFilt]
        change s ∈ E_ext at hs
        rw [hEext_eq] at hs
        rcases Finset.mem_union.mp hs with hs_top | hs_cone
        · rcases Finset.mem_image.mp hs_top with ⟨e, heE, rfl⟩
          have hTopEq : F_top.filter (fun f' => liftSet e ⊆ f') =
              (F.filter (fun f => e ⊆ f)).image liftSet := by
            ext f'
            simp only [F_top, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
              exact ⟨f, ⟨hf, (Finset.image_subset_image_iff hInjSome).mp hsub⟩, rfl⟩
            · rintro ⟨f, ⟨hf, hsub⟩, rfl⟩
              exact ⟨⟨f, hf, rfl⟩, Finset.image_subset_image hsub⟩
          have hBotEq : F_bot.filter (fun f' => liftSet e ⊆ f') =
              (E_bdry.filter (fun e' => e = e')).image coneSet := by
            ext f'
            simp only [F_bot, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e', he', rfl⟩, hsub⟩
              have hSubLift : liftSet e ⊆ liftSet e' := by
                intro z hz
                rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
                · exact absurd hz (hNoneNotLift e)
                · exact hz'
              have he_sub : e ⊆ e' := (Finset.image_subset_image_iff hInjSome).mp hSubLift
              have he_eq : e = e' :=
                Finset.eq_of_subset_of_card_le he_sub
                  (by rw [(hE_props e heE).1, (hEbdry_props e' he').1])
              exact ⟨e', ⟨he', he_eq⟩, rfl⟩
            · rintro ⟨e', ⟨he', rfl⟩, rfl⟩
              exact ⟨⟨e, he', rfl⟩, Finset.subset_insert none (liftSet e)⟩
          rw [hTopEq, hBotEq,
              Finset.card_image_of_injective _ hInjLift,
              Finset.card_image_of_injective _ hInjCone]
          by_cases he_bdry : e ∈ E_bdry
          · have hSing : E_bdry.filter (fun e' => e = e') = {e} := by
              ext e'
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · intro h; exact h.2.symm
              · rintro rfl; exact ⟨he_bdry, rfl⟩
            rw [(hH7 e heE).1 he_bdry, hSing, Finset.card_singleton]
          · have hEmp : E_bdry.filter (fun e' => e = e') = ∅ := by
              ext e'
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro he' hEq
              exact he_bdry (hEq ▸ he')
            rw [(hH7 e heE).2 he_bdry, hEmp, Finset.card_empty]
        · rcases Finset.mem_image.mp hs_cone with ⟨w, hw_bdry, rfl⟩
          have hTopEmp : F_top.filter (fun f' => ({none, some w} : Finset (Option α)) ⊆ f') = ∅ := by
            ext f'
            simp only [F_top, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty,
              iff_false, not_and]
            rintro ⟨f, _, rfl⟩ hsub
            exact hNoneNotLift f (hsub (by simp))
          have hBotEq : F_bot.filter (fun f' => ({none, some w} : Finset (Option α)) ⊆ f') =
              (E_bdry.filter (fun e' => w ∈ e')).image coneSet := by
            ext f'
            simp only [F_bot, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨e', he', rfl⟩, hsub⟩
              have hsw : some w ∈ coneSet e' := hsub (by simp)
              rcases Finset.mem_insert.mp hsw with h_abs | h_in
              · cases h_abs
              · rcases Finset.mem_image.mp h_in with ⟨y, hy, hEq⟩
                cases hInjSome hEq
                exact ⟨e', ⟨he', hy⟩, rfl⟩
            · rintro ⟨e', ⟨he', hw_e'⟩, rfl⟩
              refine ⟨⟨e', he', rfl⟩, fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw_e')
          rw [hTopEmp, hBotEq, Finset.card_empty, zero_add,
              Finset.card_image_of_injective _ hInjCone, hH8 w hw_bdry]
      · intro f' hf' c hSum0 z hz
        rcases Finset.mem_union.mp hf' with hf_top | hf_bot
        · rcases Finset.mem_image.mp hf_top with ⟨f, hf, rfl⟩
          rw [Finset.sum_image (fun _ _ _ _ h => hInjSome h)] at hSum0
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact hH9 f hf (fun u => c (some u)) hSum0 y hy
        · rcases Finset.mem_image.mp hf_bot with ⟨e, he, rfl⟩
          dsimp [coneSet] at hSum0
          rw [Finset.sum_insert (hNoneNotLift e),
              Finset.sum_image (fun _ _ _ _ h => hInjSome h)] at hSum0
          have h2 := congrArg coord2 hSum0
          rw [map_add, map_smul, hSouth2, smul_eq_mul, map_sum, map_zero] at h2
          have hSum2_0 : ∑ x ∈ e, coord2 (c (some x) • r_ext (some x)) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            change coord2 (c (some x) • r x) = 0
            rw [map_smul, smul_eq_mul]
            have hz0 : coord2 (r x) = 0 := ((hH6 e).mp he).2 x hx
            rw [hz0, mul_zero]
          rw [hSum2_0, add_zero] at h2
          have hc_none : c none = 0 := by linarith
          rcases Finset.mem_insert.mp hz with rfl | hz_l
          · exact hc_none
          · rcases Finset.mem_image.mp hz_l with ⟨y, hy_e, rfl⟩
            rw [hc_none, zero_smul, zero_add] at hSum0
            change ∑ x ∈ e, c (some x) • r x = 0 at hSum0
            obtain ⟨_, _, f, hf, he_sub⟩ := hEbdry_props e he
            let c' : α → ℝ := fun u => if u ∈ e then c (some u) else 0
            have hSum_f : ∑ u ∈ f, c' u • r u = 0 :=
              (hSumExtend he_sub (fun u => c (some u)) r).symm.trans hSum0
            have hy0 := hH9 f hf c' hSum_f y (he_sub hy_e)
            dsimp [c'] at hy0
            rwa [if_pos hy_e] at hy0
      · have hTB : ∀ f₁ ∈ F, ∀ e₂ ∈ E_bdry,
            zhRayCone r_ext (liftSet f₁) ∩ zhRayCone r_ext (coneSet e₂) ⊆
              zhRayCone r_ext (liftSet f₁ ∩ coneSet e₂) := by
          rintro f₁ hf₁ e₂ he₂ x ⟨hx₁, hx₂⟩
          rw [hLiftCone] at hx₁
          obtain ⟨t, u, _, hu_e₂, hx_eq⟩ := (hBotCone e₂ x).mp hx₂
          have hx2_nn : 0 ≤ coord2 x := hCoord2_nonneg_of_F f₁ hf₁ x hx₁
          have hx2_val : coord2 x = -t := by
            rw [hx_eq, map_add, map_smul, hSouth2, smul_eq_mul,
                hCoord2_zero_of_Ebdry e₂ he₂ u hu_e₂]
            ring
          have ht0 : t = 0 := by linarith
          rw [ht0, zero_smul, zero_add] at hx_eq
          subst hx_eq
          obtain ⟨_, _, f₂, hf₂, he₂_sub⟩ := hEbdry_props e₂ he₂
          have hx_inter : x ∈ zhRayCone r (f₁ ∩ e₂) :=
            hSubConeInter f₁ hf₁ f₂ hf₂ f₁ Finset.Subset.rfl e₂ he₂_sub ⟨hx₁, hu_e₂⟩
          have hSetInter : liftSet f₁ ∩ coneSet e₂ = liftSet (f₁ ∩ e₂) := by
            rw [hLiftInter]
            ext z
            simp only [coneSet, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hz₁, rfl | hz₂⟩
              · exact absurd hz₁ (hNoneNotLift f₁)
              · exact ⟨hz₁, hz₂⟩
            · rintro ⟨hz₁, hz₂⟩
              exact ⟨hz₁, Or.inr hz₂⟩
          rw [hSetInter, hLiftCone]
          exact hx_inter
        intro f₁' hf₁' f₂' hf₂'
        rcases Finset.mem_union.mp hf₁' with hf₁_top | hf₁_bot <;>
          rcases Finset.mem_union.mp hf₂' with hf₂_top | hf₂_bot
        · rcases Finset.mem_image.mp hf₁_top with ⟨f₁, hf₁, rfl⟩
          rcases Finset.mem_image.mp hf₂_top with ⟨f₂, hf₂, rfl⟩
          intro x ⟨hx₁, hx₂⟩
          rw [← hLiftInter, hLiftCone]
          exact hH10 f₁ hf₁ f₂ hf₂ ⟨(hLiftCone f₁ x).mp hx₁, (hLiftCone f₂ x).mp hx₂⟩
        · rcases Finset.mem_image.mp hf₁_top with ⟨f₁, hf₁, rfl⟩
          rcases Finset.mem_image.mp hf₂_bot with ⟨e₂, he₂, rfl⟩
          exact hTB f₁ hf₁ e₂ he₂
        · rcases Finset.mem_image.mp hf₁_bot with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp hf₂_top with ⟨f₂, hf₂, rfl⟩
          rw [Set.inter_comm, Finset.inter_comm]
          exact hTB f₂ hf₂ e₁ he₁
        · rcases Finset.mem_image.mp hf₁_bot with ⟨e₁, he₁, rfl⟩
          rcases Finset.mem_image.mp hf₂_bot with ⟨e₂, he₂, rfl⟩
          rintro x ⟨hx₁, hx₂⟩
          obtain ⟨t₁, u₁, ht₁_nn, hu₁, hx₁_eq⟩ := (hBotCone e₁ x).mp hx₁
          obtain ⟨t₂, u₂, _, hu₂, hx₂_eq⟩ := (hBotCone e₂ x).mp hx₂
          have h1 : coord2 x = -t₁ := by
            rw [hx₁_eq, map_add, map_smul, hSouth2, smul_eq_mul,
                hCoord2_zero_of_Ebdry e₁ he₁ u₁ hu₁]; ring
          have h2 : coord2 x = -t₂ := by
            rw [hx₂_eq, map_add, map_smul, hSouth2, smul_eq_mul,
                hCoord2_zero_of_Ebdry e₂ he₂ u₂ hu₂]; ring
          have ht_eq : t₁ = t₂ := by linarith
          subst ht_eq
          have hu_eq : u₁ = u₂ := add_left_cancel (hx₁_eq.symm.trans hx₂_eq)
          subst hu_eq
          obtain ⟨_, _, f₁, hf₁, he₁_sub⟩ := hEbdry_props e₁ he₁
          obtain ⟨_, _, f₂, hf₂, he₂_sub⟩ := hEbdry_props e₂ he₂
          have hu_inter : u₁ ∈ zhRayCone r (e₁ ∩ e₂) :=
            hSubConeInter f₁ hf₁ f₂ hf₂ e₁ he₁_sub e₂ he₂_sub ⟨hu₁, hu₂⟩
          have hConeInter : coneSet e₁ ∩ coneSet e₂ = coneSet (e₁ ∩ e₂) := by
            ext z
            simp only [coneSet, hLiftInter, Finset.mem_inter, Finset.mem_insert]
            tauto
          rw [hConeInter, hBotCone]
          exact ⟨t₁, u₁, ht₁_nn, hu_inter, hx₁_eq⟩
      · intro x
        by_cases hx2 : 0 ≤ x 2
        · obtain ⟨f, hf, hx_f⟩ := hH12 x hx2
          exact ⟨liftSet f, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf),
            (hLiftCone f x).mpr hx_f⟩
        · let x_proj : R3 := BraidClosure.mkR3 (x 0) (x 1) 0
          have hx_decomp : x = (- x 2) • southPole + x_proj := by
            ext i; fin_cases i <;> simp [southPole, x_proj, BraidClosure.mkR3]
          have hx_proj2 : 0 ≤ x_proj 2 := by change (0 : ℝ) ≤ 0; norm_num
          obtain ⟨g, hg, α_w, hα_nn, hx_proj_eq⟩ := hH12 x_proj hx_proj2
          let S := g.filter (fun y => 0 < α_w y)
          have hx_proj_S : x_proj ∈ zhRayCone r S := by
            refine ⟨α_w, fun y hy => hα_nn y (Finset.mem_filter.mp hy).1, ?_⟩
            rw [hx_proj_eq]
            refine (Finset.sum_subset (Finset.filter_subset _ g) ?_).symm
            intro y hy_g hy_not_S
            have hle : α_w y ≤ 0 := not_lt.mp fun hlt => hy_not_S (Finset.mem_filter.mpr ⟨hy_g, hlt⟩)
            have h0 : α_w y = 0 := le_antisymm hle (hα_nn y hy_g)
            simp [h0]
          have hS_z0 : ∀ y ∈ S, (r y) 2 = 0 := by
            have h2 := congrArg coord2 hx_proj_eq
            have hx_p0 : coord2 x_proj = 0 := rfl
            rw [hx_p0, map_sum] at h2
            have hAll0 : ∀ y ∈ g, coord2 (α_w y • r y) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => by
                rw [map_smul, smul_eq_mul]
                exact mul_nonneg (hα_nn y hy) (hH11 g hg y hy))).mp h2.symm
            intro y hy_S
            obtain ⟨hy_g, hα_pos⟩ := Finset.mem_filter.mp hy_S
            have hy_mul := hAll0 y hy_g
            rw [map_smul, smul_eq_mul] at hy_mul
            exact (mul_eq_zero.mp hy_mul).resolve_left (ne_of_gt hα_pos)
          have hS_bdry : S ⊆ V_bdry := fun y hy =>
            (hH5 y).mpr ⟨(hH3 g hg).2 (Finset.mem_filter.mp hy).1, hS_z0 y hy⟩
          have hS_le3 : S.card ≤ 3 :=
            (hH3 g hg).1 ▸ Finset.card_le_card (Finset.filter_subset _ g)
          have hS_ne3 : S.card ≠ 3 := by
            intro h3
            have hSg : S = g :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ g) (by rw [(hH3 g hg).1, h3])
            obtain ⟨a, b, d, hab, had, hbd, hg_eq⟩ := Finset.card_eq_three.mp (hH3 g hg).1
            have ha2 : (r a) 2 = 0 := hS_z0 a (by rw [hSg, hg_eq]; simp)
            have hb2 : (r b) 2 = 0 := hS_z0 b (by rw [hSg, hg_eq]; simp)
            have hd2 : (r d) 2 = 0 := hS_z0 d (by rw [hSg, hg_eq]; simp)
            have hDet0 : det3Vec (r a) (r b) (r d) = 0 := by
              simp [det3Vec, ha2, hb2, hd2]
            exact (hLinIndep3 r g (hH9 g hg)).2.2 a b d hab had hbd hg_eq hDet0
          have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
          have hConeMono : ∀ {s₁ s₂ : Finset α}, s₁ ⊆ s₂ → zhRayCone r s₁ ⊆ zhRayCone r s₂ := by
            rintro s₁ s₂ hsub u ⟨β_w, hβ_nn, rfl⟩
            refine ⟨fun y => if y ∈ s₁ then β_w y else 0, ?_, hSumExtend hsub β_w r⟩
            intro y _
            dsimp only
            split_ifs with h
            · exact hβ_nn y h
            · norm_num
          rcases hS_cases with hc0 | hc1 | hc2
          · obtain ⟨e₀, he₀⟩ := hH2
            have hS_emp : S = ∅ := Finset.card_eq_zero.mp hc0
            refine ⟨coneSet e₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₀),
              (hBotCone e₀ x).mpr ⟨- x 2, x_proj, by linarith, ?_, hx_decomp⟩⟩
            exact hConeMono (hS_emp ▸ Finset.empty_subset e₀) hx_proj_S
          · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
            have hw_bdry : w ∈ V_bdry := hS_bdry (by rw [hw_eq]; simp)
            have hPos : 0 < (E_bdry.filter (fun e => w ∈ e)).card := by
              rw [hH8 w hw_bdry]; decide
            obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hPos
            obtain ⟨he_bdry, hw_e⟩ := Finset.mem_filter.mp he_mem
            refine ⟨coneSet e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he_bdry),
              (hBotCone e x).mpr ⟨- x 2, x_proj, by linarith, ?_, hx_decomp⟩⟩
            exact hConeMono (hw_eq ▸ Finset.singleton_subset_iff.mpr hw_e) hx_proj_S
          · have hS_E : S ∈ E :=
              Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ g, hc2⟩⟩
            have hS_Ebdry : S ∈ E_bdry := (hH6 S).mpr ⟨hS_E, hS_z0⟩
            exact ⟨coneSet S, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS_Ebdry),
              (hBotCone S x).mpr ⟨- x 2, x_proj, by linarith, hx_proj_S, hx_decomp⟩⟩

    omega

  
  intro M K_raw hCone v lkTris lkEdgesSet lkVerts
  obtain ⟨hStar, hFace2, hBdryVertIff, hBdryRayDeg2⟩ := hCone
  obtain ⟨hNe, hNodup, hTri3, _hClosed, hInter, hCovInt, hCovBdry⟩ := hStar v
  let r := zhRayVec K_raw v
  let F_v := lkTris.toFinset
  let E_v := F_v.biUnion (fun f => f.powersetCard 2)

  have hCardF : F_v.card = lkTris.length := List.toFinset_card_of_nodup hNodup
  have hEqE : lkEdgesSet = E_v := by
    ext s
    simp only [lkEdgesSet, E_v, F_v, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hc, f, hf, hsub⟩; exact ⟨f, hf, hsub, hc⟩
    · rintro ⟨f, hf, hsub, hc⟩; exact ⟨hc, f, hf, hsub⟩
  have hVertsNe : lkVerts.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil lkTris hNe
    have hPos : 0 < f₀.card := by rw [(hTri3 f₀ hf₀).1]; decide
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hPos
    exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, f₀, hf₀, hw₀⟩⟩
  have hFv_card_sub : ∀ f ∈ F_v, f.card = 3 ∧ f ⊆ lkVerts := by
    intro f hf
    have hf_lk : f ∈ lkTris := List.mem_toFinset.mp hf
    refine ⟨(hTri3 f hf_lk).1, fun u hu => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf_lk, hu⟩
  have hVert_cov : ∀ w ∈ lkVerts, ∃ f ∈ F_v, w ∈ f := by
    intro w hw
    obtain ⟨_, f, hf, hwf⟩ := Finset.mem_filter.mp hw
    exact ⟨f, List.mem_toFinset.mpr hf, hwf⟩

  have hEdgeMult : ∀ e' ∈ E_v,
      v ∉ e' ∧
      (insert v e').card = 3 ∧
      K_raw.isSimplexOf (insert v e') ∧
      (F_v.filter (fun f => e' ⊆ f)).card =
        (K_raw.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length := by
    intro e' he'
    rcases Finset.mem_biUnion.mp he' with ⟨f₀, hf₀_Fv, he'_pow⟩
    have hf₀ : f₀ ∈ lkTris := List.mem_toFinset.mp hf₀_Fv
    obtain ⟨he'_sub, he'_card⟩ := Finset.mem_powersetCard.mp he'_pow
    have hv_not_e' : v ∉ e' := fun hve => (hTri3 f₀ hf₀).2.1 (he'_sub hve)
    have hInsCard : (insert v e').card = 3 := by
      rw [Finset.card_insert_of_notMem hv_not_e', he'_card]
    have hInsSimp : K_raw.isSimplexOf (insert v e') := by
      refine ⟨Finset.insert_nonempty v e', ?_⟩
      rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀_filt, hf₀_eq⟩
      obtain ⟨ht₀_mem, hv_t₀⟩ := List.mem_filter.mp ht₀_filt
      have hv_in_t₀ : v ∈ tetFinset t₀ := of_decide_eq_true hv_t₀
      refine ⟨t₀, ht₀_mem, Finset.insert_subset_iff.mpr ⟨hv_in_t₀, ?_⟩⟩
      exact Finset.Subset.trans he'_sub (hf₀_eq ▸ Finset.sdiff_subset)
    have hFiltEq : F_v.filter (fun f => e' ⊆ f) =
        (lkTris.filter (fun f => decide (e' ⊆ f))).toFinset := by
      ext f
      simp [F_v]
    have hCardLen : (F_v.filter (fun f => e' ⊆ f)).card =
        (lkTris.filter (fun f => decide (e' ⊆ f))).length := by
      rw [hFiltEq]
      exact List.toFinset_card_of_nodup (hNodup.filter _)
    have hSubIff : ∀ t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
        (decide (e' ⊆ tetFinset t \ {v}) && decide (v ∈ tetFinset t)) =
          decide (insert v e' ⊆ tetFinset t) := by
      intro t
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.insert_subset_iff]
      constructor
      · rintro ⟨hsub, hv_t⟩
        exact ⟨hv_t, Finset.Subset.trans hsub Finset.sdiff_subset⟩
      · rintro ⟨hv_t, hsub⟩
        refine ⟨fun y hy => Finset.mem_sdiff.mpr ⟨hsub hy, ?_⟩, hv_t⟩
        rw [Finset.mem_singleton]
        exact fun hyv => hv_not_e' (hyv ▸ hy)
    have hListLen : (lkTris.filter (fun f => decide (e' ⊆ f))).length =
        (K_raw.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length := by
      dsimp only [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      exact congrArg List.length (List.filter_congr fun t _ => hSubIff t)
    exact ⟨hv_not_e', hInsCard, hInsSimp, hCardLen.trans hListLen⟩

  constructor
  · intro hExBdry
    have hv_bdry : K_raw.baseVert v ∈ M.bdryCarrier := (hBdryVertIff v).mp hExBdry
    let V_bdry := lkVerts.filter (fun w => (r w) 2 = 0)
    let E_bdry := E_v.filter (fun e' => ∀ y ∈ e', (r y) 2 = 0)
    have hEbdry_iff_face : ∀ e' ∈ E_v, e' ∈ E_bdry ↔ K_raw.isBdryFace (insert v e') := by
      intro e' he'
      obtain ⟨_, hIns3, hInsSimp, _⟩ := hEdgeMult e' he'
      have hChar := (hFace2 (insert v e') hIns3 hInsSimp).2 v (Finset.mem_insert_self v e')
      have hrv0 : (zhRayVec K_raw v v) 2 = 0 := by simp [zhRayVec]
      rw [hChar]
      dsimp only [E_bdry, r]
      simp only [Finset.mem_filter, he', true_and, hv_bdry, Finset.mem_insert,
        forall_eq_or_imp, hrv0]
    have hEbdry_ne : E_bdry.Nonempty := by
      obtain ⟨f₀, ⟨hf₀_card, hf₀_len⟩, hv_f₀⟩ := hExBdry
      have hPos : 0 < (K_raw.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length := by
        rw [hf₀_len]; decide
      obtain ⟨t₀, ht₀_filt⟩ := List.length_pos_iff_exists_mem.mp hPos
      obtain ⟨ht₀_mem, hf₀_sub_dec⟩ := List.mem_filter.mp ht₀_filt
      have hf₀_sub : f₀ ⊆ tetFinset t₀ := of_decide_eq_true hf₀_sub_dec
      let e₀ := f₀ \ {v}
      have hIns_e₀ : insert v e₀ = f₀ := by
        dsimp [e₀]
        rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_f₀]
      have he₀_card : e₀.card = 2 := by
        dsimp [e₀]
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_f₀, hf₀_card]
      have he₀_Ev : e₀ ∈ E_v := by
        refine Finset.mem_biUnion.mpr ⟨tetFinset t₀ \ {v}, ?_, ?_⟩
        · rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨t₀,
            List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true (hf₀_sub hv_f₀)⟩, rfl⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hf₀_sub Finset.Subset.rfl, he₀_card⟩
      refine ⟨e₀, (hEbdry_iff_face e₀ he₀_Ev).mpr ?_⟩
      rw [hIns_e₀]
      exact ⟨hf₀_card, hf₀_len⟩
    have hDeg2 : ∀ w ∈ V_bdry, (E_bdry.filter (fun e' => w ∈ e')).card = 2 := by
      intro w hw_bdry
      obtain ⟨hw_lk, hrw0⟩ := Finset.mem_filter.mp hw_bdry
      obtain ⟨_, f_w, hf_w, hw_fw⟩ := Finset.mem_filter.mp hw_lk
      have hw_ne_v : w ≠ v := fun heq => (hTri3 f_w hf_w).2.1 (heq ▸ hw_fw)
      have hSimp_vw : K_raw.isSimplexOf ({v, w} : Finset (Fin K_raw.n)) := by
        refine ⟨by simp, ?_⟩
        rcases List.mem_map.mp hf_w with ⟨t_w, ht_w_filt, hf_w_eq⟩
        obtain ⟨ht_w_mem, hv_tw_dec⟩ := List.mem_filter.mp ht_w_filt
        have hv_tw : v ∈ tetFinset t_w := of_decide_eq_true hv_tw_dec
        have hw_tw : w ∈ tetFinset t_w := Finset.sdiff_subset (hf_w_eq ▸ hw_fw)
        refine ⟨t_w, ht_w_mem, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv_tw
        · rw [Finset.mem_singleton.mp hu']; exact hw_tw
      let Z_w := Finset.univ.filter (fun z : Fin K_raw.n =>
        ({v, w, z} : Finset (Fin K_raw.n)).card = 3 ∧
        (K_raw.tets.filter (fun t => decide (({v, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t))).length = 1)
      have hZw_card : Z_w.card = 2 := hBdryRayDeg2 v hv_bdry w hw_ne_v hSimp_vw hrw0
      rw [← hZw_card]
      symm
      refine Finset.card_bij (fun (z : Fin K_raw.n) (_ : z ∈ Z_w) => ({w, z} : Finset (Fin K_raw.n))) ?_ ?_ ?_
      · intro z hz
        obtain ⟨_, hvwz3, hvwz_len⟩ := Finset.mem_filter.mp hz
        have hw_ne_z : w ≠ z := by
          intro hEq; subst hEq
          have hle : ({v, w, w} : Finset (Fin K_raw.n)).card ≤ 2 := by
            rw [show ({v, w, w} : Finset _) = {v, w} by ext x; simp]
            exact Finset.card_le_two
          omega
        have hv_ne_z : v ≠ z := by
          intro hEq; subst hEq
          have hle : ({v, w, v} : Finset (Fin K_raw.n)).card ≤ 2 := by
            rw [show ({v, w, v} : Finset _) = {v, w} by ext x; simp; tauto]
            exact Finset.card_le_two
          omega
        have hPos : 0 < (K_raw.tets.filter (fun t =>
            decide (({v, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t))).length := by
          rw [hvwz_len]; decide
        obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hPos
        obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht_filt
        have hsub : ({v, w, z} : Finset (Fin K_raw.n)) ⊆ tetFinset t := of_decide_eq_true hsub_dec
        have hv_t : v ∈ tetFinset t := hsub (by simp)
        have hwz_Ev : ({w, z} : Finset (Fin K_raw.n)) ∈ E_v := by
          refine Finset.mem_biUnion.mpr ⟨tetFinset t \ {v}, ?_, ?_⟩
          · rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true hv_t⟩, rfl⟩
          · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hw_ne_z⟩
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hw_ne_v⟩
            · rw [Finset.mem_singleton.mp hu']
              exact Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hv_ne_z.symm⟩
        have hwz_Ebdry : ({w, z} : Finset (Fin K_raw.n)) ∈ E_bdry :=
          (hEbdry_iff_face {w, z} hwz_Ev).mpr ⟨hvwz3, hvwz_len⟩
        exact Finset.mem_filter.mpr ⟨hwz_Ebdry, by simp⟩
      · intro z₁ hz₁ z₂ _ hEq
        have hz₁_mem : z₁ ∈ ({w, z₂} : Finset (Fin K_raw.n)) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hz₁_mem with rfl | hz₁_eq
        · exfalso
          obtain ⟨_, h3, _⟩ := Finset.mem_filter.mp hz₁
          have hle : ({v, z₁, z₁} : Finset (Fin K_raw.n)).card ≤ 2 := by
            rw [show ({v, z₁, z₁} : Finset _) = {v, z₁} by ext x; simp]
            exact Finset.card_le_two
          omega
        · exact Finset.mem_singleton.mp hz₁_eq
      · intro e' he'_filt
        obtain ⟨he'_bdry, hw_e'⟩ := Finset.mem_filter.mp he'_filt
        have he'_Ev : e' ∈ E_v := (Finset.mem_filter.mp he'_bdry).1
        have he'_card : e'.card = 2 := by
          rcases Finset.mem_biUnion.mp he'_Ev with ⟨_, _, hpow⟩
          exact (Finset.mem_powersetCard.mp hpow).2
        have hEr1 : (e'.erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hw_e', he'_card]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hEr1
        have he'_pair : e' = {w, z} := by
          rw [← Finset.insert_erase hw_e', hz_eq]
        have hBdryIns : K_raw.isBdryFace (insert v e') :=
          (hEbdry_iff_face e' he'_Ev).mp he'_bdry
        rw [he'_pair] at hBdryIns
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hBdryIns.1, hBdryIns.2⟩, he'_pair.symm⟩

    have hChi1 : (lkVerts.card : ℤ) - (E_v.card : ℤ) + (F_v.card : ℤ) = 1 := by
      refine hHalfEuler lkVerts V_bdry r F_v E_bdry hVertsNe hEbdry_ne
        hFv_card_sub hVert_cov
        (fun w => Finset.mem_filter)
        (fun e' => Finset.mem_filter)
        ?_ hDeg2
        (fun f hf => (hTri3 f (List.mem_toFinset.mp hf)).2.2)
        (fun f₁ hf₁ f₂ hf₂ => hInter f₁ (List.mem_toFinset.mp hf₁) f₂ (List.mem_toFinset.mp hf₂))
        (fun f hf => (hCovBdry hv_bdry).1 f (List.mem_toFinset.mp hf))
        (fun x hx2 => by
          obtain ⟨f, hf, hxf⟩ := (hCovBdry hv_bdry).2 x hx2
          exact ⟨f, List.mem_toFinset.mpr hf, hxf⟩)
      intro e' he'
      obtain ⟨_, hIns3, hInsSimp, hMultEq⟩ := hEdgeMult e' he'
      have h12 := (hFace2 (insert v e') hIns3 hInsSimp).1
      rw [hMultEq]
      constructor
      · intro he'_in
        exact ((hEbdry_iff_face e' he').mp he'_in).2
      · intro he'_out
        have hNot1 : (K_raw.tets.filter (fun t => decide (insert v e' ⊆ tetFinset t))).length ≠ 1 :=
          fun h1 => he'_out ((hEbdry_iff_face e' he').mpr ⟨hIns3, h1⟩)
        rcases h12 with h1 | h2
        · exact absurd h1 hNot1
        · exact h2
    rw [hEqE, ← hCardF]
    exact hChi1

  · intro hNotBdry
    have hv_int : K_raw.baseVert v ∉ M.bdryCarrier :=
      fun hv => hNotBdry ((hBdryVertIff v).mpr hv)
    have hChi2 : (lkVerts.card : ℤ) - (E_v.card : ℤ) + (F_v.card : ℤ) = 2 := by
      refine hFullEuler lkVerts r F_v hVertsNe hFv_card_sub hVert_cov ?_
        (fun f hf => (hTri3 f (List.mem_toFinset.mp hf)).2.2)
        (fun f₁ hf₁ f₂ hf₂ => hInter f₁ (List.mem_toFinset.mp hf₁) f₂ (List.mem_toFinset.mp hf₂))
        (fun x => by
          obtain ⟨f, hf, hxf⟩ := hCovInt hv_int x
          exact ⟨f, List.mem_toFinset.mpr hf, hxf⟩)
      intro e' he'
      obtain ⟨_, hIns3, hInsSimp, hMultEq⟩ := hEdgeMult e' he'
      have h12 := (hFace2 (insert v e') hIns3 hInsSimp).1
      rw [hMultEq]
      rcases h12 with h1 | h2
      · exfalso
        exact hNotBdry ⟨insert v e', ⟨hIns3, h1⟩, Finset.mem_insert_self v e'⟩
      · exact h2
    rw [hEqE, ← hCardF]
    exact hChi2


theorem zh_star_cone_links_and_euler : ∀ (M : ZHCombMan3) (C₀ : Set (Fin M.n → ℝ)) (δ_mesh : ℝ) (K_raw : ZHLoopMan3 M.n),
      C₀ ⊆ M.carrier →
      IsPreconnected C₀ →
      ZHRawStarRefinementSpec M C₀ δ_mesh K_raw →
      ∃ K₀ : ZHLoopMan3 M.n,
        IsValidZHLoopMan3 M.carrier M.bdryCarrier K₀ ∧
        Set.InjOn K₀.baseMap K₀.carrier ∧
        K₀.baseMap '' K₀.carrier = C₀ ∧
        (∀ w ∈ K₀.carrier, K₀.baseMap w ∈ M.bdryCarrier ↔ w ∈ K₀.bdryCarrier) ∧
        (∀ f_b : Finset (Fin K₀.n), f_b ∈ K₀.oldBdry ↔ K₀.isBdryFace f_b) ∧
        (∀ t ∈ K₀.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
          ‖K₀.baseVert u - K₀.baseVert v‖ < δ_mesh) :=
by
  classical
  intro M C₀ δ_mesh K_raw hC₀_sub hC₀_pre hRaw
  have hAvoid_planes : ∀ (c : R3) (ρ : ℝ) (planes : List (R3 × ℝ)),
      0 < ρ →
      (∀ p ∈ planes, p.1 ≠ 0) →
      ∃ x ∈ Metric.ball c ρ, ∀ p ∈ planes, inner ℝ p.1 x ≠ p.2 := by
    intro c ρ planes hρ
    induction planes with
    | nil =>
      intro _
      exact ⟨c, Metric.mem_ball_self hρ, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons p ps ih =>
      intro hne
      have hp_ne : p.1 ≠ 0 := hne p List.mem_cons_self
      obtain ⟨x₀, hx₀_ball, hx₀_ps⟩ := ih (fun q hq => hne q (List.mem_cons_of_mem p hq))
      by_cases hp0 : inner ℝ p.1 x₀ = p.2
      · let O_ps : Set R3 := Metric.ball c ρ ∩ ⋂ q ∈ ps.toFinset, {x : R3 | inner ℝ q.1 x ≠ q.2}
        have hOpen_Ops : IsOpen O_ps := by
          refine Metric.isOpen_ball.inter (ps.toFinset.finite_toSet.isOpen_biInter fun q _ => ?_)
          exact isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
        have hx₀_Ops : x₀ ∈ O_ps := by
          refine ⟨hx₀_ball, Set.mem_iInter₂.mpr fun q hq => ?_⟩
          exact hx₀_ps q (List.mem_toFinset.mp hq)
        obtain ⟨r₀, hr₀, hSub_Ops⟩ := Metric.isOpen_iff.mp hOpen_Ops x₀ hx₀_Ops
        have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
        let t₀ : ℝ := r₀ / (2 * ‖p.1‖)
        have ht₀_pos : 0 < t₀ := div_pos hr₀ (by linarith)
        let x₁ : R3 := x₀ + t₀ • p.1
        have hx₁_r₀ : x₁ ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht₀_pos)]
          have hcalc : t₀ * ‖p.1‖ = r₀ / 2 := by
            dsimp [t₀]
            field_simp [ne_of_gt hnorm_pos]
          rw [hcalc]
          linarith
        have hx₁_Ops : x₁ ∈ O_ps := hSub_Ops hx₁_r₀
        refine ⟨x₁, hx₁_Ops.1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq_ps
        · rw [hqp]
          intro hEq
          have hExpand : inner ℝ p.1 x₁ = p.2 + t₀ * ‖p.1‖ ^ 2 := by
            dsimp [x₁]
            rw [inner_add_right, inner_smul_right, hp0, real_inner_self_eq_norm_sq]
          have hPos : 0 < t₀ * ‖p.1‖ ^ 2 := mul_pos ht₀_pos (pow_pos hnorm_pos 2)
          linarith
        · exact Set.mem_iInter₂.mp hx₁_Ops.2 q (List.mem_toFinset.mpr hq_ps)
      · refine ⟨x₀, hx₀_ball, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq_ps
        · rwa [hqp]
        · exact hx₀_ps q hq_ps
  let perpVec : R3 → R3 := fun u =>
    if u 0 = 0 ∧ u 1 = 0 then BraidClosure.mkR3 1 0 0 else BraidClosure.mkR3 (-(u 1)) (u 0) 0
  have hPerp_ne : ∀ u : R3, perpVec u ≠ 0 := by
    intro u h0
    have hc0 : (perpVec u) 0 = 0 := by rw [h0]; rfl
    have hc1 : (perpVec u) 1 = 0 := by rw [h0]; rfl
    dsimp only [perpVec] at hc0 hc1
    split_ifs at hc0 hc1 with h
    · change (1 : ℝ) = 0 at hc0
      norm_num at hc0
    · change -(u 1) = 0 at hc0
      change u 0 = 0 at hc1
      exact h ⟨hc1, by linarith⟩
  have hPerp_orth : ∀ u : R3, inner ℝ (perpVec u) u = 0 := by
    intro u
    dsimp only [perpVec]
    split_ifs with h
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      change u 0 * 1 + u 1 * 0 + u 2 * 0 = 0
      rw [h.1]
      ring
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      change u 0 * (-(u 1)) + u 1 * (u 0) + u 2 * 0 = 0
      ring
  have hAvoid_lines : ∀ (c : R3) (ρ : ℝ) (lines : List (R3 × R3)),
      0 < ρ →
      ∃ x ∈ Metric.ball c ρ, ∀ l ∈ lines, ∀ t : ℝ, x ≠ l.1 + t • l.2 := by
    intro c ρ lines hρ
    let planes_L : List (R3 × ℝ) :=
      lines.map (fun l => (perpVec l.2, inner ℝ (perpVec l.2) l.1))
    have hPlanes_ne : ∀ p ∈ planes_L, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨l, _, rfl⟩
      exact hPerp_ne l.2
    obtain ⟨x, hx_ball, hx_avoid⟩ := hAvoid_planes c ρ planes_L hρ hPlanes_ne
    refine ⟨x, hx_ball, fun l hl t hEq => ?_⟩
    have hmem : (perpVec l.2, inner ℝ (perpVec l.2) l.1) ∈ planes_L :=
      List.mem_map.mpr ⟨l, hl, rfl⟩
    apply hx_avoid _ hmem
    dsimp only
    rw [hEq, inner_add_right, inner_smul_right, hPerp_orth l.2, mul_zero, add_zero]
  have hCross_orth1 : ∀ u d : R3, inner ℝ (crossR3 u d) u = 0 := by
    intro u d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change u 0 * (u 1 * d 2 - u 2 * d 1) + u 1 * (u 2 * d 0 - u 0 * d 2) +
      u 2 * (u 0 * d 1 - u 1 * d 0) = 0
    ring
  have hCross_orth2 : ∀ u d : R3, inner ℝ (crossR3 u d) d = 0 := by
    intro u d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change d 0 * (u 1 * d 2 - u 2 * d 1) + d 1 * (u 2 * d 0 - u 0 * d 2) +
      d 2 * (u 0 * d 1 - u 1 * d 0) = 0
    ring
  have hCross_zero_left : ∀ d : R3, crossR3 0 d = 0 := by
    intro d
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
  have hLagrange : ∀ u d : R3,
      crossR3 (crossR3 u d) u = (inner ℝ u u) • d - (inner ℝ u d) • u := by
    intro u d
    ext i
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · change (u 2 * d 0 - u 0 * d 2) * u 2 - (u 0 * d 1 - u 1 * d 0) * u 1 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * d 0 - (d 0 * u 0 + d 1 * u 1 + d 2 * u 2) * u 0
      ring
    · change (u 0 * d 1 - u 1 * d 0) * u 0 - (u 1 * d 2 - u 2 * d 1) * u 2 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * d 1 - (d 0 * u 0 + d 1 * u 1 + d 2 * u 2) * u 1
      ring
    · change (u 1 * d 2 - u 2 * d 1) * u 1 - (u 2 * d 0 - u 0 * d 2) * u 0 =
        (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * d 2 - (d 0 * u 0 + d 1 * u 1 + d 2 * u 2) * u 2
      ring
  have hPre_from_pairs : ∀ {S : Set R3},
      (∀ a ∈ S, ∀ b ∈ S, ∃ P : Set R3, P ⊆ S ∧ IsPreconnected P ∧ a ∈ P ∧ b ∈ P) →
      IsPreconnected S := by
    intro S hPairs U V hOpenU hOpenV hSub ⟨a, haS, haU⟩ ⟨b, hbS, hbV⟩
    obtain ⟨P, hPS, hPreP, haP, hbP⟩ := hPairs a haS b hbS
    obtain ⟨x, hxP, hxUV⟩ :=
      hPreP U V hOpenU hOpenV (Set.Subset.trans hPS hSub) ⟨a, haP, haU⟩ ⟨b, hbP, hbV⟩
    exact ⟨x, hPS hxP, hxUV⟩
  have hBall_diff_pre : ∀ (c : R3) (r : ℝ) (lines : List (R3 × R3)),
      0 < r →
      IsPreconnected (Metric.ball c r \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}) := by
    intro c r lines hr
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}
    let avoidNormal : R3 → R3 × R3 → R3 := fun q l =>
      if crossR3 (q - l.1) l.2 = 0 then perpVec (q - l.1) else crossR3 (q - l.1) l.2
    have hNorm_props : ∀ q : R3, q ∉ L_set → ∀ l ∈ lines,
        avoidNormal q l ≠ 0 ∧
        inner ℝ (avoidNormal q l) (q - l.1) = 0 ∧
        inner ℝ (avoidNormal q l) l.2 = 0 := by
      intro q hq l hl
      have hql_ne : q - l.1 ≠ 0 := by
        intro h0
        apply hq
        refine ⟨l, hl, 0, ?_⟩
        rw [zero_smul, add_zero, sub_eq_zero.mp h0]
      dsimp only [avoidNormal]
      split_ifs with hc
      · refine ⟨hPerp_ne (q - l.1), hPerp_orth (q - l.1), ?_⟩
        have hLag := hLagrange (q - l.1) l.2
        rw [hc, hCross_zero_left] at hLag
        have hEq_smul : (inner ℝ (q - l.1) (q - l.1)) • l.2 =
            (inner ℝ (q - l.1) l.2) • (q - l.1) :=
          sub_eq_zero.mp hLag.symm
        by_cases hIn : inner ℝ (q - l.1) l.2 = 0
        · rw [hIn, zero_smul] at hEq_smul
          have hPos_uu : inner ℝ (q - l.1) (q - l.1) ≠ 0 := by
            rw [real_inner_self_eq_norm_sq]
            exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hql_ne)
          have hl2_zero : l.2 = 0 := (smul_eq_zero.mp hEq_smul).resolve_left hPos_uu
          rw [hl2_zero, inner_zero_right]
        · exfalso
          apply hq
          refine ⟨l, hl, inner ℝ (q - l.1) (q - l.1) / inner ℝ (q - l.1) l.2, ?_⟩
          have hq_sub : q - l.1 =
              (inner ℝ (q - l.1) (q - l.1) / inner ℝ (q - l.1) l.2) • l.2 := by
            rw [div_eq_inv_mul, mul_smul, hEq_smul, inv_smul_smul₀ hIn]
          calc q = l.1 + (q - l.1) := by abel
            _ = l.1 + (inner ℝ (q - l.1) (q - l.1) / inner ℝ (q - l.1) l.2) • l.2 :=
                congrArg (l.1 + ·) hq_sub
      · exact ⟨hc, hCross_orth1 (q - l.1) l.2, hCross_orth2 (q - l.1) l.2⟩
    refine hPre_from_pairs (fun a ha b hb => ?_)
    let planes_ab : List (R3 × ℝ) :=
      lines.map (fun l => (avoidNormal a l, inner ℝ (avoidNormal a l) l.1)) ++
      lines.map (fun l => (avoidNormal b l, inner ℝ (avoidNormal b l) l.1))
    have hPlanes_ab_ne : ∀ p ∈ planes_ab, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_append.mp hp with hp_a | hp_b
      · rcases List.mem_map.mp hp_a with ⟨l, hl, rfl⟩
        exact (hNorm_props a ha.2 l hl).1
      · rcases List.mem_map.mp hp_b with ⟨l, hl, rfl⟩
        exact (hNorm_props b hb.2 l hl).1
    obtain ⟨z, hz_ball, hz_avoid⟩ := hAvoid_planes c r planes_ab hr hPlanes_ab_ne
    have hSeg_avoid : ∀ q : R3, q ∈ Metric.ball c r \ L_set →
        (∀ l ∈ lines, inner ℝ (avoidNormal q l) z ≠ inner ℝ (avoidNormal q l) l.1) →
        segment ℝ q z ⊆ Metric.ball c r \ L_set := by
      intro q hq hqz x hx
      refine ⟨(convex_ball c r).segment_subset hq.1 hz_ball hx, ?_⟩
      rintro ⟨l, hl, t, hEq⟩
      rcases hx with ⟨α, β, hα, hβ, hαβ, rfl⟩
      obtain ⟨_, hOrth_q, hOrth_l2⟩ := hNorm_props q hq.2 l hl
      have hSub_eq : α • (q - l.1) + β • (z - l.1) = t • l.2 := by
        calc α • (q - l.1) + β • (z - l.1)
            = (α • q + β • z) - (α + β) • l.1 := by
                rw [smul_sub, smul_sub, add_smul]; abel
          _ = (l.1 + t • l.2) - (1 : ℝ) • l.1 := by rw [hEq, hαβ]
          _ = t • l.2 := by rw [one_smul]; abel
      have hInn := congrArg (inner ℝ (avoidNormal q l)) hSub_eq
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hOrth_q, hOrth_l2, mul_zero, mul_zero, zero_add, inner_sub_right] at hInn
      have hDiff_ne : inner ℝ (avoidNormal q l) z - inner ℝ (avoidNormal q l) l.1 ≠ 0 :=
        sub_ne_zero.mpr (hqz l hl)
      have hβ0 : β = 0 := (mul_eq_zero.mp hInn).resolve_right hDiff_ne
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, one_smul, zero_smul, add_zero] at hEq
      exact hq.2 ⟨l, hl, t, hEq⟩
    have hSeg_a : segment ℝ a z ⊆ Metric.ball c r \ L_set := by
      refine hSeg_avoid a ha (fun l hl => ?_)
      exact hz_avoid _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    have hSeg_b : segment ℝ z b ⊆ Metric.ball c r \ L_set := by
      rw [segment_symm]
      refine hSeg_avoid b hb (fun l hl => ?_)
      exact hz_avoid _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    refine ⟨segment ℝ a z ∪ segment ℝ z b, Set.union_subset hSeg_a hSeg_b, ?_,
      Or.inl (left_mem_segment ℝ a z), Or.inr (right_mem_segment ℝ z b)⟩
    exact (convex_segment a z).isPreconnected.union z
      (right_mem_segment ℝ a z) (left_mem_segment ℝ z b)
      (convex_segment z b).isPreconnected
  have hAvoid : ZHR3LineAvoidProp := by
    refine ⟨hAvoid_planes, hAvoid_lines, ?_⟩
    intro W lines hOpenW hPreW
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}
    refine hPre_from_pairs (fun x₀ hx₀ y₀ hy₀ => ?_)
    let C : Set R3 :=
      {y ∈ W \ L_set | ∃ S : Set R3, S ⊆ W \ L_set ∧ IsPreconnected S ∧ x₀ ∈ S ∧ y ∈ S}
    have hx₀_C : x₀ ∈ C :=
      ⟨hx₀, {x₀}, Set.singleton_subset_iff.mpr hx₀, isPreconnected_singleton, rfl, rfl⟩
    let rad : R3 → ℝ := fun w =>
      if hw : w ∈ W then Classical.choose (Metric.isOpen_iff.mp hOpenW w hw) else 1
    have hRad : ∀ w ∈ W, 0 < rad w ∧ Metric.ball w (rad w) ⊆ W := by
      intro w hw
      dsimp only [rad]
      split_ifs
      exact Classical.choose_spec (Metric.isOpen_iff.mp hOpenW w hw)
    let B' : R3 → Set R3 := fun w => Metric.ball w (rad w) \ L_set
    let U₁ : Set R3 := ⋃ (w : R3) (_ : w ∈ W ∧ (B' w ∩ C).Nonempty), Metric.ball w (rad w)
    let U₂ : Set R3 := ⋃ (w : R3) (_ : w ∈ W ∧ ¬ (B' w ∩ C).Nonempty), Metric.ball w (rad w)
    have hOpen_U₁ : IsOpen U₁ := isOpen_iUnion fun w => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hOpen_U₂ : IsOpen U₂ := isOpen_iUnion fun w => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hSub_W : W ⊆ U₁ ∪ U₂ := by
      intro w hw
      have hw_self : w ∈ Metric.ball w (rad w) := Metric.mem_ball_self (hRad w hw).1
      by_cases hne : (B' w ∩ C).Nonempty
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hne⟩, hw_self⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hne⟩, hw_self⟩)
    have hx₀_U₁ : (W ∩ U₁).Nonempty := by
      refine ⟨x₀, hx₀.1, Set.mem_iUnion₂.mpr ⟨x₀, ⟨hx₀.1, ?_⟩,
        Metric.mem_ball_self (hRad x₀ hx₀.1).1⟩⟩
      exact ⟨x₀, ⟨Metric.mem_ball_self (hRad x₀ hx₀.1).1, hx₀.2⟩, hx₀_C⟩
    have hDisj_U : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases Set.mem_iUnion₂.mp hz₁ with ⟨w₁, ⟨hw₁, ⟨q₁, hq₁_B, hq₁_C⟩⟩, hz_b₁⟩
      rcases Set.mem_iUnion₂.mp hz₂ with ⟨w₂, ⟨hw₂, hEmpty₂⟩, hz_b₂⟩
      have hOpen_inter : IsOpen (Metric.ball w₁ (rad w₁) ∩ Metric.ball w₂ (rad w₂)) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      obtain ⟨ρ, hρ, hSub_ρ⟩ :=
        Metric.isOpen_iff.mp hOpen_inter z ⟨hz_b₁, hz_b₂⟩
      obtain ⟨p, hp_ρ, hp_avoid⟩ := hAvoid_lines z ρ lines hρ
      have hp_not_L : p ∉ L_set := by
        rintro ⟨l, hl, t, hEq⟩
        exact hp_avoid l hl t hEq
      have hp_b₁₂ := hSub_ρ hp_ρ
      have hp_B₁ : p ∈ B' w₁ := ⟨hp_b₁₂.1, hp_not_L⟩
      have hp_B₂ : p ∈ B' w₂ := ⟨hp_b₁₂.2, hp_not_L⟩
      rcases hq₁_C with ⟨_, S₁, hS₁_sub, hPre_S₁, hx₀_S₁, hq₁_S₁⟩
      have hB₁_sub : B' w₁ ⊆ W \ L_set :=
        fun y hy => ⟨(hRad w₁ hw₁).2 hy.1, hy.2⟩
      have hPre_B₁ : IsPreconnected (B' w₁) :=
        hBall_diff_pre w₁ (rad w₁) lines (hRad w₁ hw₁).1
      have hp_C : p ∈ C := by
        refine ⟨hB₁_sub hp_B₁, S₁ ∪ B' w₁, Set.union_subset hS₁_sub hB₁_sub, ?_,
          Or.inl hx₀_S₁, Or.inr hp_B₁⟩
        exact hPre_S₁.union q₁ hq₁_S₁ hq₁_B hPre_B₁
      exact hEmpty₂ ⟨p, hp_B₂, hp_C⟩
    have hW_in_U₁ : W ⊆ U₁ :=
      hPreW.subset_left_of_subset_union hOpen_U₁ hOpen_U₂ hDisj_U hSub_W hx₀_U₁
    rcases Set.mem_iUnion₂.mp (hW_in_U₁ hy₀.1) with ⟨w, ⟨hw, ⟨q, hq_B, hq_C⟩⟩, hy₀_b⟩
    have hy₀_B : y₀ ∈ B' w := ⟨hy₀_b, hy₀.2⟩
    rcases hq_C with ⟨_, S_q, hSq_sub, hPre_Sq, hx₀_Sq, hq_Sq⟩
    have hBw_sub : B' w ⊆ W \ L_set := fun y hy => ⟨(hRad w hw).2 hy.1, hy.2⟩
    have hPre_Bw : IsPreconnected (B' w) := hBall_diff_pre w (rad w) lines (hRad w hw).1
    refine ⟨S_q ∪ B' w, Set.union_subset hSq_sub hBw_sub, ?_, Or.inl hx₀_Sq, Or.inr hy₀_B⟩
    exact hPre_Sq.union q hq_Sq hq_B hPre_Bw
  have ⟨hTets_ne, hTets_nodup, hCard4, hVert_cov, hOri_cancel, hInj_base,
    hImg_base, hMesh_raw, _⟩ := hRaw
  let baseMapLin : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
    { toFun := K_raw.baseMap
      map_add' := fun x y => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hCont_base : Continuous K_raw.baseMap :=
    baseMapLin.continuous_of_finiteDimensional
  have hComp_simp : ∀ s : Finset (Fin K_raw.n), IsCompact (simplexCarrier K_raw.n s) := by
    intro s
    let B_unit : Set (Fin K_raw.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_B : IsCompact B_unit := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_s : IsClosed (simplexCarrier K_raw.n s) := by
      have hEq : simplexCarrier K_raw.n s =
          (⋂ i : Fin K_raw.n, {w : Fin K_raw.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K_raw.n → ℝ | (∑ i : Fin K_raw.n, w i) = 1} ∩
          (⋂ i : Fin K_raw.n, if i ∈ s then Set.univ else {w : Fin K_raw.n → ℝ | w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h0, h1, hs⟩
          refine ⟨⟨h0, h1⟩, fun i => ?_⟩
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, hs i hi]
        · rintro ⟨⟨h0, h1⟩, hs⟩
          refine ⟨h0, h1, fun i hi => ?_⟩
          have hsi := hs i
          simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hsi
          exact hsi
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter ?_
      · exact isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
      · refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · simp [hi, isClosed_univ]
        · simp [hi, isClosed_eq (continuous_apply i) continuous_const]
    refine IsCompact.of_isClosed_subset hComp_B hClosed_s (fun w hw i _ => ?_)
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K_raw.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hComp_carr : IsCompact K_raw.carrier := by
    have hEq_carr : K_raw.carrier =
        ⋃ t ∈ K_raw.tets.toFinset, simplexCarrier K_raw.n (tetFinset t) := by
      ext w
      simp [ZHLoopMan3.carrier]
    rw [hEq_carr]
    exact K_raw.tets.toFinset.finite_toSet.isCompact_biUnion (fun t _ => hComp_simp (tetFinset t))
  have hPre_carr : IsPreconnected K_raw.carrier := by
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hClosedU hClosedV hSubUV hDisjUV
    let K_U : Set (Fin K_raw.n → ℝ) := K_raw.carrier ∩ U
    let K_V : Set (Fin K_raw.n → ℝ) := K_raw.carrier ∩ V
    let F_U : Set (Fin M.n → ℝ) := K_raw.baseMap '' K_U
    let F_V : Set (Fin M.n → ℝ) := K_raw.baseMap '' K_V
    have hClosed_FU : IsClosed F_U := ((hComp_carr.inter_right hClosedU).image hCont_base).isClosed
    have hClosed_FV : IsClosed F_V := ((hComp_carr.inter_right hClosedV).image hCont_base).isClosed
    have hC₀_sub_F : C₀ ⊆ F_U ∪ F_V := by
      intro z hz
      rw [← hImg_base] at hz
      rcases hz with ⟨w, hw_carr, rfl⟩
      rcases hSubUV hw_carr with hwU | hwV
      · exact Or.inl ⟨w, ⟨hw_carr, hwU⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw_carr, hwV⟩, rfl⟩
    have hC₀_disj_F : C₀ ∩ (F_U ∩ F_V) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq_base⟩⟩
      have hw_eq : w₁ = w₂ := hInj_base hw₁.1 hw₂.1 hEq_base.symm
      have hmem : w₁ ∈ K_raw.carrier ∩ (U ∩ V) := ⟨hw₁.1, hw₁.2, hw_eq ▸ hw₂.2⟩
      rw [hDisjUV] at hmem
      exact hmem
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hC₀_pre)
        F_U F_V hClosed_FU hClosed_FV hC₀_sub_F hC₀_disj_F with hInU | hInV
    · left
      intro w hw_carr
      have hz : K_raw.baseMap w ∈ F_U := by
        apply hInU
        rw [← hImg_base]
        exact ⟨w, hw_carr, rfl⟩
      rcases hz with ⟨w', hw', hEq⟩
      exact (hInj_base hw'.1 hw_carr hEq) ▸ hw'.2
    · right
      intro w hw_carr
      have hz : K_raw.baseMap w ∈ F_V := by
        apply hInV
        rw [← hImg_base]
        exact ⟨w, hw_carr, rfl⟩
      rcases hz with ⟨w', hw', hEq⟩
      exact (hInj_base hw'.1 hw_carr hEq) ▸ hw'.2
  let K₀ : ZHLoopMan3 M.n := zhNormalizeLoopMan3 K_raw
  obtain ⟨hCone, hBdryIff⟩ :=
    zh_star_cone_geom_and_bdry_carrier M C₀ δ_mesh K_raw hC₀_sub hRaw
  obtain ⟨hCl6, hCl8, hCl9a⟩ :=
    zh_star_links_conn_orient_and_edges hAvoid M C₀ δ_mesh K_raw hRaw hCone
  have hCl9bc := zh_cone_euler_two_and_vert_link_chi hAvoid M K_raw hCone
  have hOldBdry : ∀ f_b : Finset (Fin K₀.n), f_b ∈ K₀.oldBdry ↔ K₀.isBdryFace f_b := by
    intro f_b
    dsimp only [K₀, zhNormalizeLoopMan3, ZHLoopMan3.isBdryFace]
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ f_b, h⟩⟩
  have hCl11 : Set.MapsTo K₀.baseMap K₀.carrier M.carrier := by
    intro w hw
    apply hC₀_sub
    rw [← hImg_base]
    exact ⟨w, hw, rfl⟩
  have hCl12 : ∀ f ∈ K₀.oldBdry,
      K₀.isBdryFace f ∧ K₀.baseMap '' (simplexCarrier K₀.n f) ⊆ M.bdryCarrier := by
    intro f hf
    have hf_bdry : K₀.isBdryFace f := (hOldBdry f).mp hf
    refine ⟨hf_bdry, ?_⟩
    rintro _ ⟨w, hw_f, rfl⟩
    have hLen_pos : 0 < (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
      rw [hf_bdry.2]
      exact Nat.zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.length_pos_iff_exists_mem.mp hLen_pos
    rw [List.mem_filter] at ht_mem
    have hf_sub : f ⊆ tetFinset t := of_decide_eq_true ht_mem.2
    have hw_carr : w ∈ K₀.carrier :=
      ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩
    have hw_bdry : w ∈ K₀.bdryCarrier := ⟨f, hf_bdry, hw_f⟩
    exact (hBdryIff w hw_carr).mpr hw_bdry
  have hVal₀ : IsValidZHLoopMan3 M.carrier M.bdryCarrier K₀ := by
    refine ⟨hTets_ne, hTets_nodup, hCard4, hVert_cov, hOri_cancel, hCl6, ?_, hCl8, ?_,
      hPre_carr, hCl11, hCl12⟩
    · intro f hf3 hSimp
      exact (hCone.2.1 f hf3 hSimp).1
    · intro v
      exact ⟨hCl9a v, (hCl9bc v).1, (hCl9bc v).2⟩
  exact ⟨K₀, hVal₀, hInj_base, hImg_base, hBdryIff, hOldBdry, hMesh_raw⟩

