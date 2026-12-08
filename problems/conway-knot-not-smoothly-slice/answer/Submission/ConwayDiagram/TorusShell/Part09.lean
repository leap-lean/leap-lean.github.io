import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07
import Submission.ConwayDiagram.SharedPL.Part84
import Submission.ConwayDiagram.SharedPL.Part85
import Submission.ConwayDiagram.SharedPL.Part91

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem planar_pa_tri_surf_orient_pos02 : ∀ (X : Set R3) (domTris : List AnnTri3) (f : R3 → R3),
      X.Nonempty →
      IsPreconnected X →
      (∀ u ∈ X, u 1 = 0) →
      IsPAOnTriSurf domTris X f →
      ∃ domTris' : List AnnTri3,
        IsPAOnTriSurf domTris' X f ∧
        ∀ d ∈ domTris', 0 < annTriDet02 d :=
by
  intro X domTris f _hNe hPre hPlanar hPA
  have hPA_orig : IsPAOnTriSurf domTris X f := hPA
  rcases hPA with ⟨hSurf, hCar, hCont, hAff⟩

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hGetCongr : ∀ (l : List R3) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro l i j hi hj hij
    subst hij
    rfl

  
  have hTriDist : ∀ {t : AnnTri3},
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hNC
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq]; tauto
      rw [hset] at hNC
      exact hNC (collinear_pair ℝ t.2.1 t.2.2)
    · intro heq
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq]; tauto
      rw [hset] at hNC
      exact hNC (collinear_pair ℝ t.1 t.2.2)
    · intro heq
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, heq]; tauto
      rw [hset] at hNC
      exact hNC (collinear_pair ℝ t.1 t.2.1)

  
  let swap23 : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)
  have hSwap23_inv : ∀ t : AnnTri3, swap23 (swap23 t) = t := by
    rintro ⟨p₀, p₁, p₂⟩; rfl
  have hSwap23_inj : Function.Injective swap23 := by
    intro t₁ t₂ h
    calc t₁ = swap23 (swap23 t₁) := (hSwap23_inv t₁).symm
      _ = swap23 (swap23 t₂) := congrArg swap23 h
      _ = t₂ := hSwap23_inv t₂
  have hVertSwap : ∀ t : AnnTri3,
      ({(swap23 t).1, (swap23 t).2.1, (swap23 t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
    intro t
    ext z; simp only [swap23, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hTriSetSwap : ∀ t : AnnTri3, annTriSet (swap23 t) = annTriSet t := by
    intro t; unfold annTriSet; rw [hVertSwap t]

  have hDirEdgesPerm : ∀ L : List AnnTri3,
      (annDirEdges (L.map swap23)).Perm ((annDirEdges L).map Prod.swap) := by
    intro L
    induction L with
    | nil => simp [annDirEdges]
    | cons t rest ih =>
      simp only [List.map_cons, annDirEdges, List.flatMap_cons, List.map_append,
        List.map_nil, Prod.swap_prod_mk, swap23]
      have h3 : ([(t.1, t.2.2), (t.2.2, t.2.1), (t.2.1, t.1)] : List (R3 × R3)).Perm
          [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)] :=
        List.reverse_perm [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)]
      exact h3.append ih

  have hLinkArrowsSwap : ∀ {K : List AnnTri3},
      (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
      ∀ v : R3, annLinkArrows (K.map swap23) v = (annLinkArrows K v).map Prod.swap := by
    intro K hNC v
    unfold annLinkArrows
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun t ht => ?_
    obtain ⟨h12, h23, h31⟩ := hTriDist (hNC t ht)
    rcases t with ⟨t₀, t₁, t₂⟩
    dsimp only [Function.comp_apply, swap23]
    simp only [decide_eq_true_eq]
    by_cases hv1 : v = t₀
    · rw [ite_cond_eq_true _ _ (eq_true hv1), ite_cond_eq_true _ _ (eq_true hv1)]; rfl
    · by_cases hv2 : v = t₁
      · have hv3 : v ≠ t₂ := by rw [hv2]; exact h23
        rw [ite_cond_eq_false _ _ (eq_false hv1), ite_cond_eq_false _ _ (eq_false hv3),
            ite_cond_eq_true _ _ (eq_true hv2), ite_cond_eq_false _ _ (eq_false hv1),
            ite_cond_eq_true _ _ (eq_true hv2)]
        rfl
      · by_cases hv3 : v = t₂
        · rw [ite_cond_eq_false _ _ (eq_false hv1), ite_cond_eq_true _ _ (eq_true hv3),
              ite_cond_eq_false _ _ (eq_false hv1), ite_cond_eq_false _ _ (eq_false hv2),
              ite_cond_eq_true _ _ (eq_true hv3)]
          rfl
        · rw [ite_cond_eq_false _ _ (eq_false hv1), ite_cond_eq_false _ _ (eq_false hv3),
              ite_cond_eq_false _ _ (eq_false hv2), ite_cond_eq_false _ _ (eq_false hv1),
              ite_cond_eq_false _ _ (eq_false hv2), ite_cond_eq_false _ _ (eq_false hv3)]
          rfl

  have hFinRangeCongr : ∀ {M N : ℕ} (hMN : M = N)
      (g₁ : Fin M → R3 × R3) (g₂ : Fin N → R3 × R3),
      (∀ (k : ℕ) (hkM : k < M) (hkN : k < N), g₁ ⟨k, hkM⟩ = g₂ ⟨k, hkN⟩) →
      (List.finRange M).map g₁ = (List.finRange N).map g₂ := by
    intro M N hMN g₁ g₂ hg
    subst hMN
    exact List.map_congr_left fun i _ => hg i.val i.isLt i.isLt

  have hSwap23Surf : ∀ {K : List AnnTri3},
      IsOrientedTriSurf2 K →
      IsOrientedTriSurf2 (K.map swap23) ∧
      annSurfCarrier (K.map swap23) = annSurfCarrier K := by
    intro K hSK
    rcases hSK with ⟨hNodup, hDirNodup, hNonCol, hInter, hFan⟩
    refine ⟨⟨hNodup.map hSwap23_inj, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (hDirEdgesPerm K).nodup_iff.mpr (hDirNodup.map Prod.swap_injective)
    · intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hVertSwap t]
      exact hNonCol t ht
    · intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hTriSetSwap t₁, hTriSetSwap t₂, hVertSwap t₁, hVertSwap t₂]
      exact hInter t₁ ht₁ t₂ ht₂
    · intro v hv
      have hvK : v ∈ annSurfVerts K := by
        unfold annSurfVerts at hv ⊢
        rw [@List.mem_dedup R3 (Classical.decEq R3)] at hv ⊢
        rcases List.mem_flatMap.mp hv with ⟨t', ht', hv_t'⟩
        rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
        refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
        simp only [swap23, List.mem_cons, List.not_mem_nil, or_false] at hv_t' ⊢
        tauto
      obtain ⟨us, hus_nodup, hv_not, hFanCases⟩ := hFan v hvK
      refine ⟨us.reverse, List.nodup_reverse.mpr hus_nodup,
        fun hm => hv_not (List.mem_reverse.mp hm), ?_⟩
      rw [hLinkArrowsSwap hNonCol v]
      rcases hFanCases with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · left
        refine ⟨by rw [List.length_reverse]; exact h3, ?_⟩
        let L := us.length
        have hL : 0 < L := by omega
        let σ : Fin L → Fin L := fun i =>
          ⟨L - 1 - (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩
        have hσ_succ : ∀ i : Fin L, ((σ i).val + 1) % L = L - 1 - i.val := by
          intro i
          have hi := i.isLt
          by_cases hlt : i.val + 1 < L
          · have hm : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
            have h1 : (σ i).val + 1 = L - 1 - i.val := by dsimp [σ]; rw [hm]; omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          · have heq : i.val + 1 = L := by omega
            have hm : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
            have h1 : (σ i).val + 1 = L := by dsimp [σ]; rw [hm]; omega
            rw [h1, Nat.mod_self]; omega
        have hσ_inv : ∀ i : Fin L, σ (σ i) = i := by
          intro i
          apply Fin.ext
          have hi := i.isLt
          dsimp [σ]
          rw [hσ_succ i]
          omega
        have hσ_inj : Function.Injective σ := by
          intro a b hab
          calc a = σ (σ a) := (hσ_inv a).symm
            _ = σ (σ b) := congrArg σ hab
            _ = b := hσ_inv b
        have hPermIdx : (List.finRange L).Perm ((List.finRange L).map σ) := by
          rw [List.perm_ext_iff_of_nodup (List.nodup_finRange L)
            ((List.nodup_finRange L).map hσ_inj)]
          intro j
          simp only [List.mem_finRange, List.mem_map, true_iff]
          exact ⟨σ j, trivial, hσ_inv j⟩
        let g₀ : Fin L → R3 × R3 := fun j =>
          (us[(j.val + 1) % L]'(Nat.mod_lt _ hL), us[j.val]'j.isLt)
        have hMapSwap : ((List.finRange L).map fun i : Fin L =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map Prod.swap =
            (List.finRange L).map g₀ := by
          rw [List.map_map]; rfl
        have hMapRev : (List.finRange us.reverse.length).map (fun i =>
            (us.reverse[i.val]'i.isLt,
             us.reverse[(i.val + 1) % us.reverse.length]'(Nat.mod_lt _
               (Nat.zero_lt_of_lt i.isLt)))) =
            ((List.finRange L).map σ).map g₀ := by
          rw [List.map_map]
          refine hFinRangeCongr List.length_reverse _ _ fun k hkM hkN => ?_
          dsimp only [Function.comp_apply, g₀]
          refine Prod.ext ?_ ?_
          · refine (List.getElem_reverse hkM).trans (hGetCongr us _ _ ?_)
            exact (hσ_succ ⟨k, hkN⟩).symm
          · have hk1M : (k + 1) % us.reverse.length < us.reverse.length :=
              Nat.mod_lt _ (Nat.zero_lt_of_lt hkM)
            refine (List.getElem_reverse hk1M).trans (hGetCongr us _ _ ?_)
            dsimp only [σ, L]
            rw [List.length_reverse]
        exact (hPerm.map Prod.swap).trans (by rw [hMapSwap, hMapRev]; exact hPermIdx.map g₀)
      · right
        refine ⟨by rw [List.length_reverse]; exact h2, ?_⟩
        let L := us.length
        let m := L - 1
        let τ : Fin m → Fin m := fun i => ⟨m - 1 - i.val, by have := i.isLt; omega⟩
        have hτ_inv : ∀ i : Fin m, τ (τ i) = i := by
          intro i; apply Fin.ext; have := i.isLt; dsimp [τ]; omega
        have hτ_inj : Function.Injective τ := by
          intro a b hab
          calc a = τ (τ a) := (hτ_inv a).symm
            _ = τ (τ b) := congrArg τ hab
            _ = b := hτ_inv b
        have hPermIdx : (List.finRange m).Perm ((List.finRange m).map τ) := by
          rw [List.perm_ext_iff_of_nodup (List.nodup_finRange m)
            ((List.nodup_finRange m).map hτ_inj)]
          intro j
          simp only [List.mem_finRange, List.mem_map, true_iff]
          exact ⟨τ j, trivial, hτ_inv j⟩
        let g₁ : Fin m → R3 × R3 := fun j =>
          (us[j.val + 1]'(by have := j.isLt; omega), us[j.val]'(by have := j.isLt; omega))
        have hMapSwap : ((List.finRange m).map fun i : Fin m =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))).map Prod.swap =
            (List.finRange m).map g₁ := by
          rw [List.map_map]; rfl
        have hMapRev : (List.finRange (us.reverse.length - 1)).map (fun i =>
            (us.reverse[i.val]'(by omega), us.reverse[i.val + 1]'(by omega))) =
            ((List.finRange m).map τ).map g₁ := by
          rw [List.map_map]
          refine hFinRangeCongr (by rw [List.length_reverse]) _ _ fun k hkM hkN => ?_
          dsimp only [Function.comp_apply, g₁, τ]
          have hkRev0 : k < us.reverse.length := by omega
          have hkRev1 : k + 1 < us.reverse.length := by omega
          refine Prod.ext ?_ ?_
          · exact (List.getElem_reverse hkRev0).trans (hGetCongr us _ _ (by dsimp [m, L]; omega))
          · exact (List.getElem_reverse hkRev1).trans (hGetCongr us _ _ (by dsimp [m, L]; omega))
        exact (hPerm.map Prod.swap).trans (by rw [hMapSwap, hMapRev]; exact hPermIdx.map g₁)
    · ext y
      simp only [annSurfCarrier, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        rw [hTriSetSwap t] at hy
        exact ⟨t, ht, hy⟩
      · rintro ⟨t, ht, hy⟩
        refine ⟨swap23 t, ⟨t, ht, rfl⟩, ?_⟩
        rwa [hTriSetSwap t]

  
  have hDetCyc1 : ∀ x y z : R3, annTriDet02 (y, z, x) = annTriDet02 (x, y, z) := by
    intro x y z; unfold annTriDet02; dsimp only; ring
  have hDetCyc2 : ∀ x y z : R3, annTriDet02 (z, x, y) = annTriDet02 (x, y, z) := by
    intro x y z; unfold annTriDet02; dsimp only; ring

  have hIVT0 : ∀ (m : ℕ) (g : ℕ → ℝ),
      (∀ r ≤ m, g r ≠ 0) → g 0 * g m < 0 → ∃ k < m, g k * g (k + 1) < 0 := by
    intro m
    induction m with
    | zero =>
      intro g _ h00
      exfalso
      linarith [mul_self_nonneg (g 0)]
    | succ n ih =>
      intro g hne h0n1
      by_cases h0n : g 0 * g n < 0
      · obtain ⟨k, hk, hneg⟩ := ih g (fun r hr => hne r (Nat.le_succ_of_le hr)) h0n
        exact ⟨k, Nat.lt_succ_of_lt hk, hneg⟩
      · have hg0_ne : g 0 ≠ 0 := hne 0 (Nat.zero_le _)
        have hgn_ne : g n ≠ 0 := hne n (Nat.le_succ n)
        have h0n_ne : g 0 * g n ≠ 0 := mul_ne_zero hg0_ne hgn_ne
        have h0n_pos : 0 < g 0 * g n :=
          lt_of_le_of_ne (not_lt.mp h0n) h0n_ne.symm
        have hprod_neg : (g 0 * g n) * (g 0 * g (n + 1)) < 0 :=
          mul_neg_of_pos_of_neg h0n_pos h0n1
        have hsq_nonneg : 0 ≤ g 0 * g 0 := mul_self_nonneg (g 0)
        refine ⟨n, Nat.lt_succ_self n, ?_⟩
        by_contra hnot
        have hnn1_nonneg : 0 ≤ g n * g (n + 1) := not_lt.mp hnot
        have hprod_nonneg : 0 ≤ (g 0 * g 0) * (g n * g (n + 1)) :=
          mul_nonneg hsq_nonneg hnn1_nonneg
        have hid : (g 0 * g n) * (g 0 * g (n + 1)) = (g 0 * g 0) * (g n * g (n + 1)) := by ring
        linarith

  have hIVT : ∀ (N : ℕ) (g : ℕ → ℝ) (i_pos i_neg : ℕ),
      (∀ r ≤ N, g r ≠ 0) → i_pos ≤ N → i_neg ≤ N →
      0 < g i_pos → g i_neg < 0 → ∃ k < N, g k * g (k + 1) < 0 := by
    intro N g i_pos i_neg hne hi_pos hi_neg hpos hneg
    rcases lt_or_gt_of_ne (hne 0 (Nat.zero_le N)) with hg0_neg | hg0_pos
    · obtain ⟨k, hk, hsign⟩ :=
        hIVT0 i_pos g (fun r hr => hne r (le_trans hr hi_pos))
          (mul_neg_of_neg_of_pos hg0_neg hpos)
      exact ⟨k, lt_of_lt_of_le hk hi_pos, hsign⟩
    · obtain ⟨k, hk, hsign⟩ :=
        hIVT0 i_neg g (fun r hr => hne r (le_trans hr hi_neg))
          (mul_neg_of_pos_of_neg hg0_pos hneg)
      exact ⟨k, lt_of_lt_of_le hk hi_neg, hsign⟩

  have hEmitArrow : ∀ {K : List AnnTri3} {d : AnnTri3} {v : R3},
      d ∈ K → v ∈ ({d.1, d.2.1, d.2.2} : Set R3) →
      ∃ e ∈ annLinkArrows K v, annTriDet02 (v, e.1, e.2) = annTriDet02 d := by
    intro K d v hd hv
    unfold annLinkArrows
    by_cases h1 : v = d.1
    · refine ⟨(d.2.1, d.2.2), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, ?_⟩
      · simp only [decide_eq_true_eq, ite_cond_eq_true _ _ (eq_true h1)]
      · rw [h1]
    · by_cases h2 : v = d.2.1
      · refine ⟨(d.2.2, d.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, ?_⟩
        · simp only [decide_eq_true_eq, ite_cond_eq_false _ _ (eq_false h1),
            ite_cond_eq_true _ _ (eq_true h2)]
        · rw [h2]; exact hDetCyc1 d.1 d.2.1 d.2.2
      · have h3 : v = d.2.2 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · contradiction
          · contradiction
          · rfl
        refine ⟨(d.1, d.2.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, ?_⟩
        · simp only [decide_eq_true_eq, ite_cond_eq_false _ _ (eq_false h1),
            ite_cond_eq_false _ _ (eq_false h2), ite_cond_eq_true _ _ (eq_true h3)]
        · rw [h3]; exact hDetCyc2 d.1 d.2.1 d.2.2

  have hUnpackArrow : ∀ {K : List AnnTri3} {v : R3} {e : R3 × R3},
      e ∈ annLinkArrows K v →
      ∃ t ∈ K, ({t.1, t.2.1, t.2.2} : Set R3) = {v, e.1, e.2} ∧
        annTriDet02 (v, e.1, e.2) = annTriDet02 t := by
    intro K v e he
    unfold annLinkArrows at he
    rcases List.mem_filterMap.mp he with ⟨t, ht, hopt⟩
    simp only [decide_eq_true_eq] at hopt
    by_cases h1 : v = t.1
    · rw [ite_cond_eq_true _ _ (eq_true h1), Option.some.injEq] at hopt
      subst hopt
      refine ⟨t, ht, ?_, ?_⟩
      · ext z; simp only [h1, Set.mem_insert_iff, Set.mem_singleton_iff]
      · rw [h1]
    · by_cases h2 : v = t.2.1
      · rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_true _ _ (eq_true h2),
          Option.some.injEq] at hopt
        subst hopt
        refine ⟨t, ht, ?_, ?_⟩
        · ext z; simp only [h2, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · rw [h2]; exact hDetCyc1 t.1 t.2.1 t.2.2
      · by_cases h3 : v = t.2.2
        · rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2),
            ite_cond_eq_true _ _ (eq_true h3), Option.some.injEq] at hopt
          subst hopt
          refine ⟨t, ht, ?_, ?_⟩
          · ext z; simp only [h3, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          · rw [h3]; exact hDetCyc2 t.1 t.2.1 t.2.2
        · rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2),
            ite_cond_eq_false _ _ (eq_false h3)] at hopt
          nomatch hopt

  have hFanSplit : ∀ {K : List AnnTri3} {v : R3} {d₁ d₂ : AnnTri3},
      IsOrientedTriSurf2 K →
      (∀ d ∈ K, annTriDet02 d ≠ 0) →
      d₁ ∈ K → d₂ ∈ K →
      0 < annTriDet02 d₁ →
      annTriDet02 d₂ < 0 →
      v ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) →
      v ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) →
      ∃ (a b c : R3) (t₁ t₂ : AnnTri3),
        t₁ ∈ K ∧ t₂ ∈ K ∧
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {v, a, b} ∧
        ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {v, b, c} ∧
        a ∉ ({v, b, c} : Set R3) ∧
        annTriDet02 (v, a, b) * annTriDet02 (v, b, c) < 0 := by
    intro K v d₁ d₂ hSK hDetNeK hd₁ hd₂ hPos₁ hNeg₂ hv₁ hv₂
    obtain ⟨e_pos, he_pos, hdet_pos⟩ := hEmitArrow hd₁ hv₁
    obtain ⟨e_neg, he_neg, hdet_neg⟩ := hEmitArrow hd₂ hv₂
    have he_pos_gt : 0 < annTriDet02 (v, e_pos.1, e_pos.2) := by linarith
    have he_neg_lt : annTriDet02 (v, e_neg.1, e_neg.2) < 0 := by linarith
    have he_ne : e_pos ≠ e_neg := fun h => by rw [h] at he_pos_gt; linarith
    have hv_verts : v ∈ annSurfVerts K := by
      unfold annSurfVerts
      rw [@List.mem_dedup R3 (Classical.decEq R3)]
      refine List.mem_flatMap.mpr ⟨d₁, hd₁, ?_⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff,
        List.mem_cons, List.not_mem_nil, or_false] using hv₁
    obtain ⟨us, hus_nodup, hv_not, hFanCases⟩ := hSK.2.2.2.2 v hv_verts
    have hArrPair : ∃ a b c : R3,
        (a, b) ∈ annLinkArrows K v ∧
        (b, c) ∈ annLinkArrows K v ∧
        a ∉ ({v, b, c} : Set R3) ∧
        annTriDet02 (v, a, b) * annTriDet02 (v, b, c) < 0 := by
      rcases hFanCases with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · let L := us.length
        have hL : 0 < L := by omega
        let N := L - 1
        let arr : ℕ → R3 × R3 := fun r =>
          if hr : r < L then (us[r]'hr, us[(r + 1) % L]'(Nat.mod_lt _ hL)) else (v, v)
        let g : ℕ → ℝ := fun r => annTriDet02 (v, (arr r).1, (arr r).2)
        have harr_mem : ∀ r ≤ N, arr r ∈ annLinkArrows K v := by
          intro r hr
          have hrL : r < L := by omega
          refine hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨r, hrL⟩, List.mem_finRange _, ?_⟩)
          simp only [arr, L, hrL, ↓reduceDIte]
        have hg_ne : ∀ r ≤ N, g r ≠ 0 := by
          intro r hr
          obtain ⟨t, ht, _, hdet⟩ := hUnpackArrow (harr_mem r hr)
          dsimp only [g]
          rw [hdet]
          exact hDetNeK t ht
        rcases List.mem_map.mp (hPerm.mem_iff.mp he_pos) with ⟨j_pos, _, hj_pos⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp he_neg) with ⟨j_neg, _, hj_neg⟩
        have hg_pos : 0 < g j_pos.val := by
          have hj : j_pos.val < L := j_pos.isLt
          have h_eq : arr j_pos.val = e_pos := by
            simp only [arr, L, hj, ↓reduceDIte]
            exact hj_pos
          dsimp only [g]
          rw [h_eq]
          exact he_pos_gt
        have hg_neg : g j_neg.val < 0 := by
          have hj : j_neg.val < L := j_neg.isLt
          have h_eq : arr j_neg.val = e_neg := by
            simp only [arr, L, hj, ↓reduceDIte]
            exact hj_neg
          dsimp only [g]
          rw [h_eq]
          exact he_neg_lt
        obtain ⟨k, hkN, hk_sign⟩ :=
          hIVT N g j_pos.val j_neg.val hg_ne (by have := j_pos.isLt; omega)
            (by have := j_neg.isLt; omega) hg_pos hg_neg
        have hkL : k < L := by omega
        have hk1L : k + 1 < L := by omega
        let a := us[k]'hkL
        let b := us[k + 1]'hk1L
        let c := us[(k + 2) % L]'(Nat.mod_lt _ hL)
        have harr_k : arr k = (a, b) := by
          simp only [arr, hkL, ↓reduceDIte, a, b]
          refine Prod.ext rfl (hGetCongr us _ _ (Nat.mod_eq_of_lt hk1L))
        have harr_k1 : arr (k + 1) = (b, c) := by
          simp only [arr, hk1L, ↓reduceDIte, b, c]
        have hab_in : (a, b) ∈ annLinkArrows K v := by
          have hm := harr_mem k (by omega)
          rwa [harr_k] at hm
        have hbc_in : (b, c) ∈ annLinkArrows K v := by
          have hm := harr_mem (k + 1) (by omega)
          rwa [harr_k1] at hm
        refine ⟨a, b, c, hab_in, hbc_in, ?_, ?_⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_, ?_⟩
          · intro hav
            have hamem : a ∈ us := List.getElem_mem hkL
            rw [hav] at hamem
            exact hv_not hamem
          · intro hab
            have hidx := (hus_nodup.getElem_inj_iff (hi := hkL) (hj := hk1L)).mp hab
            omega
          · intro hac
            have hidx := (hus_nodup.getElem_inj_iff (hi := hkL) (hj := Nat.mod_lt _ hL)).mp hac
            by_cases hk2 : k + 2 < L
            · rw [Nat.mod_eq_of_lt hk2] at hidx; omega
            · have hk2_eq : k + 2 = L := by omega
              rw [hk2_eq, Nat.mod_self] at hidx; omega
        · dsimp only [g] at hk_sign
          rwa [harr_k, harr_k1] at hk_sign
      · let L := us.length
        let m := L - 1
        rcases List.mem_map.mp (hPerm.mem_iff.mp he_pos) with ⟨j_pos, _, hj_pos⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp he_neg) with ⟨j_neg, _, hj_neg⟩
        have hj_ne : j_pos.val ≠ j_neg.val := by
          intro hval
          have hj_eq : j_pos = j_neg := Fin.ext hval
          subst hj_eq
          exact he_ne (hj_pos.symm.trans hj_neg)
        have hm2 : 2 ≤ m := by
          have := j_pos.isLt; have := j_neg.isLt; omega
        let N := m - 1
        let arr : ℕ → R3 × R3 := fun r =>
          if hr : r + 1 < L then (us[r]'(Nat.lt_of_succ_lt hr), us[r + 1]'hr) else (v, v)
        let g : ℕ → ℝ := fun r => annTriDet02 (v, (arr r).1, (arr r).2)
        have harr_mem : ∀ r ≤ N, arr r ∈ annLinkArrows K v := by
          intro r hr
          have hr_m : r < m := by omega
          have hr1L : r + 1 < L := by omega
          refine hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨r, hr_m⟩, List.mem_finRange _, ?_⟩)
          simp only [arr, hr1L, ↓reduceDIte]
        have hg_ne : ∀ r ≤ N, g r ≠ 0 := by
          intro r hr
          obtain ⟨t, ht, _, hdet⟩ := hUnpackArrow (harr_mem r hr)
          dsimp only [g]
          rw [hdet]
          exact hDetNeK t ht
        have hg_pos : 0 < g j_pos.val := by
          have hj1L : j_pos.val + 1 < L := by have := j_pos.isLt; omega
          simp only [g, arr, hj1L, ↓reduceDIte, hj_pos]
          exact he_pos_gt
        have hg_neg : g j_neg.val < 0 := by
          have hj1L : j_neg.val + 1 < L := by have := j_neg.isLt; omega
          simp only [g, arr, hj1L, ↓reduceDIte, hj_neg]
          exact he_neg_lt
        obtain ⟨k, hkN, hk_sign⟩ :=
          hIVT N g j_pos.val j_neg.val hg_ne (by have := j_pos.isLt; omega)
            (by have := j_neg.isLt; omega) hg_pos hg_neg
        have hk2L : k + 2 < L := by omega
        have hk1L : k + 1 < L := by omega
        have hkL : k < L := by omega
        let a := us[k]'hkL
        let b := us[k + 1]'hk1L
        let c := us[k + 2]'hk2L
        have harr_k : arr k = (a, b) := by
          simp only [arr, hk1L, ↓reduceDIte, a, b]
        have harr_k1 : arr (k + 1) = (b, c) := by
          simp only [arr, hk2L, ↓reduceDIte, b, c]
        have hab_in : (a, b) ∈ annLinkArrows K v := by
          have hm := harr_mem k (by omega)
          rwa [harr_k] at hm
        have hbc_in : (b, c) ∈ annLinkArrows K v := by
          have hm := harr_mem (k + 1) (by omega)
          rwa [harr_k1] at hm
        refine ⟨a, b, c, hab_in, hbc_in, ?_, ?_⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_, ?_⟩
          · intro hav
            have hamem : a ∈ us := List.getElem_mem hkL
            rw [hav] at hamem
            exact hv_not hamem
          · intro hab
            have hidx := (hus_nodup.getElem_inj_iff (hi := hkL) (hj := hk1L)).mp hab
            omega
          · intro hac
            have hidx := (hus_nodup.getElem_inj_iff (hi := hkL) (hj := hk2L)).mp hac
            omega
        · dsimp only [g] at hk_sign
          rwa [harr_k, harr_k1] at hk_sign
    obtain ⟨a, b, c, hab_mem, hbc_mem, ha_not, hOpp⟩ := hArrPair
    obtain ⟨t₁, ht₁, hVt₁, _⟩ := hUnpackArrow hab_mem
    obtain ⟨t₂, ht₂, hVt₂, _⟩ := hUnpackArrow hbc_mem
    exact ⟨a, b, c, t₁, t₂, ht₁, ht₂, hVt₁, hVt₂, ha_not, hOpp⟩

  
  have hPlanarDetNe : ∀ d : AnnTri3,
      d.1 1 = 0 → d.2.1 1 = 0 → d.2.2 1 = 0 →
      ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) →
      annTriDet02 d ≠ 0 := by
    intro d hp0 hp1 hp2 hNC h0
    apply hNC
    let p₀ := d.1
    let p₁ := d.2.1
    let p₂ := d.2.2
    have hdet : (p₁ 0 - p₀ 0) * (p₂ 2 - p₀ 2) - (p₁ 2 - p₀ 2) * (p₂ 0 - p₀ 0) = 0 := h0
    rw [collinear_iff_of_mem (show p₀ ∈ ({p₀, p₁, p₂} : Set R3) by simp)]
    by_cases hu0 : p₁ 0 - p₀ 0 = 0
    · by_cases hu2 : p₁ 2 - p₀ 2 = 0
      · refine ⟨p₂ - p₀, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · refine ⟨0, ?_⟩
          rw [vadd_eq_add, zero_smul, zero_add]
          exact hR3_ext (by linarith) (by dsimp [p₀, p₁]; linarith [hp0, hp1]) (by linarith)
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      · refine ⟨p₁ - p₀, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
        · refine ⟨(p₂ 2 - p₀ 2) / (p₁ 2 - p₀ 2), ?_⟩
          rw [vadd_eq_add]
          refine hR3_ext ?_ ?_ ?_
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hu2]
            linarith [hdet]
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            dsimp only [p₀, p₁, p₂]
            rw [hp0, hp1, hp2]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hu2]
            ring
    · refine ⟨p₁ - p₀, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      · refine ⟨(p₂ 0 - p₀ 0) / (p₁ 0 - p₀ 0), ?_⟩
        rw [vadd_eq_add]
        refine hR3_ext ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hu0]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          dsimp only [p₀, p₁, p₂]
          rw [hp0, hp1, hp2]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hu0]
          linarith [hdet]

  have hHull3 : ∀ (x₀ x₁ x₂ : R3) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) := by
    intro x₀ x₁ x₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
    let pts : Fin 3 → R3 := ![x₀, x₁, x₂]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> assumption
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp [w]; linarith
    have hpts_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        pts i ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) := by
      intro i _
      apply subset_convexHull ℝ
      fin_cases i <;> simp [pts]
    have hmem := (convex_convexHull ℝ ({x₀, x₁, x₂} : Set R3)).sum_mem hw_nonneg hw_sum hpts_mem
    rw [Fin.sum_univ_three] at hmem
    exact hmem

  have hFoldedOverlap : ∀ (v a b c : R3),
      v 1 = 0 → a 1 = 0 → b 1 = 0 → c 1 = 0 →
      annTriDet02 (v, a, b) * annTriDet02 (v, b, c) < 0 →
      ∃ z : R3,
        z ∈ convexHull ℝ ({v, a, b} : Set R3) ∧
        z ∈ convexHull ℝ ({v, b, c} : Set R3) ∧
        z ∉ convexHull ℝ ({v, b} : Set R3) := by
    intro v a b c hv1 ha1 hb1 hc1 hOpp
    let D : R3 → R3 → ℝ := fun x y =>
      (x 0 - v 0) * (y 2 - v 2) - (x 2 - v 2) * (y 0 - v 0)
    have hD_ab : annTriDet02 (v, a, b) = -D b a := by
      unfold annTriDet02; dsimp only [D]; ring
    have hD_bc : annTriDet02 (v, b, c) = D b c := rfl
    have hProdPos : 0 < D b a * D b c := by
      rw [hD_ab, hD_bc] at hOpp; linarith
    have hΔ_ne : D b a ≠ 0 := by
      intro hzero; rw [hzero, zero_mul] at hProdPos; linarith
    let α : ℝ := D c a / D b a
    let β : ℝ := D b c / D b a
    have hβ_pos : 0 < β := by
      dsimp only [β]
      rcases lt_or_gt_of_ne hΔ_ne with hneg | hpos
      · have hbc_neg : D b c < 0 := by
          by_contra hge
          have hle : D b a * D b c ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (not_lt.mp hge)
          linarith
        exact div_pos_of_neg_of_neg hbc_neg hneg
      · have hbc_pos : 0 < D b c := by
          by_contra hle
          have hnp : D b a * D b c ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (not_lt.mp hle)
          linarith
        exact div_pos hbc_pos hpos
    have hc_eq : c = (1 - α - β) • v + α • b + β • a := by
      refine hR3_ext ?_ ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [α, β]
        field_simp [hΔ_ne]
        dsimp only [D]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv1, ha1, hb1, hc1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [α, β]
        field_simp [hΔ_ne]
        dsimp only [D]
        ring
    let denom : ℝ := 4 * (|α| + β + 1)
    have hα_abs : 0 ≤ |α| := abs_nonneg α
    have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
    let μ_c : ℝ := 1 / denom
    let μ_b : ℝ := 1 / 2
    let μ_v : ℝ := 1 - μ_b - μ_c
    let z : R3 := μ_v • v + μ_b • b + μ_c • c
    have hμc_pos : 0 < μ_c := one_div_pos.mpr hdenom_pos
    have hμc_denom : μ_c * denom = 1 := one_div_mul_cancel (ne_of_gt hdenom_pos)
    have h_unit : 4 * (μ_c * |α|) + 4 * (μ_c * β) + 4 * μ_c = 1 := by
      calc 4 * (μ_c * |α|) + 4 * (μ_c * β) + 4 * μ_c
          = μ_c * denom := by dsimp only [denom]; ring
        _ = 1 := hμc_denom
    have hμc_abs_nonneg : 0 ≤ μ_c * |α| := mul_nonneg (le_of_lt hμc_pos) hα_abs
    have hμc_β_pos : 0 < μ_c * β := mul_pos hμc_pos hβ_pos
    have hμv_nonneg : 0 ≤ μ_v := by
      dsimp only [μ_v, μ_b]; linarith
    have hz_vbc : z ∈ convexHull ℝ ({v, b, c} : Set R3) :=
      hHull3 v b c μ_v μ_b μ_c hμv_nonneg (by norm_num) (le_of_lt hμc_pos)
        (by dsimp only [μ_v]; ring)
    let s : ℝ := 1 / 2 + μ_c * α
    let t : ℝ := μ_c * β
    let r : ℝ := 1 - t - s
    have hz_vab_eq : z = r • v + t • a + s • b := by
      ext i
      dsimp only [z, r, t, s, μ_v, μ_b]
      rw [hc_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hα_lo : -(μ_c * |α|) ≤ μ_c * α := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le α) (le_of_lt hμc_pos)
      linarith
    have hα_hi : μ_c * α ≤ μ_c * |α| :=
      mul_le_mul_of_nonneg_left (le_abs_self α) (le_of_lt hμc_pos)
    have hs_nonneg : 0 ≤ s := by dsimp only [s]; linarith
    have hr_nonneg : 0 ≤ r := by dsimp only [r, t, s]; linarith
    have hz_vab : z ∈ convexHull ℝ ({v, a, b} : Set R3) := by
      rw [hz_vab_eq]
      exact hHull3 v a b r t s hr_nonneg (le_of_lt hμc_β_pos) hs_nonneg
        (by dsimp only [r]; ring)
    have hz_not_vb : z ∉ convexHull ℝ ({v, b} : Set R3) := by
      let H : Set R3 := {w : R3 | D b w = 0}
      have hSubH : convexHull ℝ ({v, b} : Set R3) ⊆ H := by
        refine convexHull_min ?_ ?_
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · change D b w = 0; rw [hw]; dsimp only [D]; ring
          · change D b w = 0; rw [hw]; dsimp only [D]; ring
        · intro w₁ hw₁ w₂ hw₂ p q hp hq hpq
          change D b (p • w₁ + q • w₂) = 0
          have hw₁0 : D b w₁ = 0 := hw₁
          have hw₂0 : D b w₂ = 0 := hw₂
          have hc0 : (p • w₁ + q • w₂) 0 - v 0 = p * (w₁ 0 - v 0) + q * (w₂ 0 - v 0) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc p * w₁ 0 + q * w₂ 0 - v 0
                = p * w₁ 0 + q * w₂ 0 - (p + q) * v 0 := by rw [hpq, one_mul]
              _ = p * (w₁ 0 - v 0) + q * (w₂ 0 - v 0) := by ring
          have hc2 : (p • w₁ + q • w₂) 2 - v 2 = p * (w₁ 2 - v 2) + q * (w₂ 2 - v 2) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc p * w₁ 2 + q * w₂ 2 - v 2
                = p * w₁ 2 + q * w₂ 2 - (p + q) * v 2 := by rw [hpq, one_mul]
              _ = p * (w₁ 2 - v 2) + q * (w₂ 2 - v 2) := by ring
          calc D b (p • w₁ + q • w₂)
              = (b 0 - v 0) * ((p • w₁ + q • w₂) 2 - v 2) -
                (b 2 - v 2) * ((p • w₁ + q • w₂) 0 - v 0) := rfl
            _ = (b 0 - v 0) * (p * (w₁ 2 - v 2) + q * (w₂ 2 - v 2)) -
                (b 2 - v 2) * (p * (w₁ 0 - v 0) + q * (w₂ 0 - v 0)) := by rw [hc0, hc2]
            _ = p * D b w₁ + q * D b w₂ := by dsimp only [D]; ring
            _ = 0 := by rw [hw₁0, hw₂0]; ring
      intro hz_mem
      have hzH : D b z = 0 := hSubH hz_mem
      have hsum_rts : r + t + s = 1 := by dsimp only [r]; ring
      have hz0 : z 0 - v 0 = t * (a 0 - v 0) + s * (b 0 - v 0) := by
        rw [hz_vab_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc r * v 0 + t * a 0 + s * b 0 - v 0
            = r * v 0 + t * a 0 + s * b 0 - (r + t + s) * v 0 := by rw [hsum_rts, one_mul]
          _ = t * (a 0 - v 0) + s * (b 0 - v 0) := by ring
      have hz2 : z 2 - v 2 = t * (a 2 - v 2) + s * (b 2 - v 2) := by
        rw [hz_vab_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc r * v 2 + t * a 2 + s * b 2 - v 2
            = r * v 2 + t * a 2 + s * b 2 - (r + t + s) * v 2 := by rw [hsum_rts, one_mul]
          _ = t * (a 2 - v 2) + s * (b 2 - v 2) := by ring
      have hDbz : D b z = t * D b a := by
        calc D b z
            = (b 0 - v 0) * (z 2 - v 2) - (b 2 - v 2) * (z 0 - v 0) := rfl
          _ = (b 0 - v 0) * (t * (a 2 - v 2) + s * (b 2 - v 2)) -
              (b 2 - v 2) * (t * (a 0 - v 0) + s * (b 0 - v 0)) := by rw [hz0, hz2]
          _ = t * D b a := by dsimp only [D]; ring
      rw [hDbz] at hzH
      exact mul_ne_zero (ne_of_gt hμc_β_pos) hΔ_ne hzH
    exact ⟨z, hz_vab, hz_vbc, hz_not_vb⟩

  
  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by
        ext y; simp [annSurfCarrier]
      rw [hEmpty]
      exact isClosed_empty
    | cons d rest ih =>
      have hCons : annSurfCarrier (d :: rest) = annTriSet d ∪ annSurfCarrier rest := by
        ext y
        simp only [annSurfCarrier, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨t, rfl | ht, hy⟩
          · exact Or.inl hy
          · exact Or.inr ⟨t, ht, hy⟩
        · rintro (hy | ⟨t, ht, hy⟩)
          · exact ⟨d, Or.inl rfl, hy⟩
          · exact ⟨t, Or.inr ht, hy⟩
      rw [hCons]
      have hFin : ({d.1, d.2.1, d.2.2} : Set R3).Finite :=
        ((Set.finite_singleton d.2.2).insert d.2.1).insert d.1
      have hComp : IsCompact (annTriSet d) := Set.Finite.isCompact_convexHull ℝ hFin
      exact hComp.isClosed.union ih

  have hVertPlanar : ∀ d ∈ domTris, ∀ u ∈ ({d.1, d.2.1, d.2.2} : Set R3), u 1 = 0 := by
    intro d hd u hu
    have hu_car : u ∈ annSurfCarrier domTris :=
      ⟨d, hd, subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) hu⟩
    rw [hCar] at hu_car
    exact hPlanar u hu_car

  have hDetNeDom : ∀ d ∈ domTris, annTriDet02 d ≠ 0 := by
    intro d hd
    exact hPlanarDetNe d
      (hVertPlanar d hd d.1 (by simp))
      (hVertPlanar d hd d.2.1 (by simp))
      (hVertPlanar d hd d.2.2 (by simp))
      (hSurf.2.2.1 d hd)

  let T_pos : List AnnTri3 :=
    domTris.filter (fun d => @decide (0 < annTriDet02 d) (Classical.propDecidable _))
  let T_neg : List AnnTri3 :=
    domTris.filter (fun d => @decide (annTriDet02 d < 0) (Classical.propDecidable _))
  let A_pos : Set R3 := annSurfCarrier T_pos
  let A_neg : Set R3 := annSurfCarrier T_neg

  have hX_union : X = A_pos ∪ A_neg := by
    rw [← hCar]
    ext y
    simp only [annSurfCarrier, A_pos, A_neg, T_pos, T_neg, Set.mem_ofPred_eq,
      Set.mem_union, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, hy⟩
      rcases lt_or_gt_of_ne (hDetNeDom d hd) with hlt | hgt
      · exact Or.inr ⟨d, ⟨hd, hlt⟩, hy⟩
      · exact Or.inl ⟨d, ⟨hd, hgt⟩, hy⟩
    · rintro (⟨d, ⟨hd, _⟩, hy⟩ | ⟨d, ⟨hd, _⟩, hy⟩) <;> exact ⟨d, hd, hy⟩

  have hDisjA : Disjoint A_pos A_neg := by
    rw [Set.disjoint_left]
    intro y hy_pos hy_neg
    rcases hy_pos with ⟨d₁, hd₁_f, hy₁⟩
    rcases hy_neg with ⟨d₂, hd₂_f, hy₂⟩
    have hd₁ : d₁ ∈ domTris := (List.mem_filter.mp hd₁_f).1
    have hpos₁ : 0 < annTriDet02 d₁ := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hd₁_f).2
    have hd₂ : d₂ ∈ domTris := (List.mem_filter.mp hd₂_f).1
    have hneg₂ : annTriDet02 d₂ < 0 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hd₂_f).2
    by_cases hV : (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2}).Nonempty
    · obtain ⟨v, hv₁, hv₂⟩ := hV
      obtain ⟨a, b, c, t₁, t₂, ht₁, ht₂, hVt₁, hVt₂, ha_not, hOpp⟩ :=
        hFanSplit hSurf hDetNeDom hd₁ hd₂ hpos₁ hneg₂ hv₁ hv₂
      have hv_pl : v 1 = 0 := hVertPlanar t₁ ht₁ v (by rw [hVt₁]; simp)
      have ha_pl : a 1 = 0 := hVertPlanar t₁ ht₁ a (by rw [hVt₁]; simp)
      have hb_pl : b 1 = 0 := hVertPlanar t₁ ht₁ b (by rw [hVt₁]; simp)
      have hc_pl : c 1 = 0 := hVertPlanar t₂ ht₂ c (by rw [hVt₂]; simp)
      obtain ⟨z, hz_vab, hz_vbc, hz_not_vb⟩ :=
        hFoldedOverlap v a b c hv_pl ha_pl hb_pl hc_pl hOpp
      have hz_inter : z ∈ annTriSet t₁ ∩ annTriSet t₂ := by
        unfold annTriSet
        rw [hVt₁, hVt₂]
        exact ⟨hz_vab, hz_vbc⟩
      rw [hSurf.2.2.2.1 t₁ ht₁ t₂ ht₂, hVt₁, hVt₂] at hz_inter
      have hInterVB : ({v, a, b} : Set R3) ∩ {v, b, c} = {v, b} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · exfalso; exact ha_not (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h2)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      rw [hInterVB] at hz_inter
      exact hz_not_vb hz_inter
    · have hV_empty : ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ {d₂.1, d₂.2.1, d₂.2.2} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hV
      have hy_inter : y ∈ annTriSet d₁ ∩ annTriSet d₂ := ⟨hy₁, hy₂⟩
      rw [hSurf.2.2.2.1 d₁ hd₁ d₂ hd₂, hV_empty, convexHull_empty] at hy_inter
      exact hy_inter

  have hSplitX : X ⊆ A_pos ∨ X ⊆ A_neg := by
    by_contra h
    rw [not_or, Set.not_subset, Set.not_subset] at h
    rcases h with ⟨⟨x₁, hx₁X, hx₁NotPos⟩, ⟨x₂, hx₂X, hx₂NotNeg⟩⟩
    have hx₁U : x₁ ∈ A_pos ∪ A_neg := by rwa [← hX_union]
    have hx₂U : x₂ ∈ A_pos ∪ A_neg := by rwa [← hX_union]
    have hx₁Neg : x₁ ∈ A_neg := hx₁U.resolve_left hx₁NotPos
    have hx₂Pos : x₂ ∈ A_pos := hx₂U.resolve_right hx₂NotNeg
    have hSubOpen : X ⊆ A_negᶜ ∪ A_posᶜ := by
      intro z hz
      have hzU : z ∈ A_pos ∪ A_neg := by rwa [← hX_union]
      rcases hzU with hzP | hzN
      · exact Or.inl (Set.disjoint_left.mp hDisjA hzP)
      · exact Or.inr (Set.disjoint_right.mp hDisjA hzN)
    obtain ⟨w, hwX, hwNc, hwPc⟩ :=
      hPre A_negᶜ A_posᶜ (hClosedCarrier T_neg).isOpen_compl
        (hClosedCarrier T_pos).isOpen_compl hSubOpen
        ⟨x₂, hx₂X, Set.disjoint_left.mp hDisjA hx₂Pos⟩
        ⟨x₁, hx₁X, Set.disjoint_right.mp hDisjA hx₁Neg⟩
    have hwU : w ∈ A_pos ∪ A_neg := by rwa [← hX_union]
    rcases hwU with hwP | hwN
    · exact hwPc hwP
    · exact hwNc hwN

  rcases hSplitX with hSubPos | hSubNeg
  · refine ⟨domTris, hPA_orig, ?_⟩
    intro d hd
    rcases lt_or_gt_of_ne (hDetNeDom d hd) with hlt | hgt
    · exfalso
      have hd1_tri : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd1_X : d.1 ∈ X := by rw [← hCar]; exact ⟨d, hd, hd1_tri⟩
      have hd1_neg : d.1 ∈ A_neg :=
        ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hlt⟩, hd1_tri⟩
      exact Set.disjoint_left.mp hDisjA (hSubPos hd1_X) hd1_neg
    · exact hgt
  · have hAllNeg : ∀ d ∈ domTris, annTriDet02 d < 0 := by
      intro d hd
      rcases lt_or_gt_of_ne (hDetNeDom d hd) with hlt | hgt
      · exact hlt
      · exfalso
        have hd1_tri : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have hd1_X : d.1 ∈ X := by rw [← hCar]; exact ⟨d, hd, hd1_tri⟩
        have hd1_pos : d.1 ∈ A_pos :=
          ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true hgt⟩, hd1_tri⟩
        exact Set.disjoint_left.mp hDisjA hd1_pos (hSubNeg hd1_X)
    obtain ⟨hSurf', hCar'⟩ := hSwap23Surf hSurf
    refine ⟨domTris.map swap23, ⟨hSurf', hCar'.trans hCar, hCont, ?_⟩, ?_⟩
    · intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      rw [hTriSetSwap d]
      exact hAff d hd
    · intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      have hneg := hAllNeg d hd
      have hflip : annTriDet02 (swap23 d) = -annTriDet02 d := by
        unfold annTriDet02; dsimp only [swap23]; ring
      linarith


theorem model_core_strip_seam_geom_and_angle : ∀ (b_top : Bool),
      let y_strip : ℝ := if b_top then 1 else 0
      let r_seam : ℝ := if b_top then 57 / 128 else 39 / 128
      let X_col : Set R3 := if b_top then annModelOut else annModelIn
      let cornerFn : Fin 4 → R3 := if b_top then modelCoreCornerOut else modelCoreCornerIn
      Continuous (fun x : ℝ => modelCoreStripMap (x, y_strip)) ∧
      (∀ x : ℝ, modelCoreStripMap (x + 4, y_strip) = modelCoreStripMap (x, y_strip)) ∧
      Set.range (fun x : ℝ => modelCoreStripMap (x, y_strip)) =
        {u : R3 | u ∈ plTorusBdry r_seam ∧ 0 ≤ u 0 ∧ u 1 = 0} ∧
      (∀ x₁ x₂ : ℝ,
        modelCoreStripMap (x₁, y_strip) = modelCoreStripMap (x₂, y_strip) ↔
          ∃ q : ℤ, x₁ - x₂ = 4 * (q : ℝ)) ∧
      (∀ (k : ℤ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        let j : Fin 4 := ⟨(k % 4).toNat, by
          have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          have h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
          omega⟩
        modelCoreStripMap ((k : ℝ) + s, y_strip) =
          (1 - s) • cornerFn j + s • cornerFn (nextCornerIdx j)) ∧
      (∀ (domTris : List AnnTri3) (k : ℤ) (x_lo x_hi : ℝ),
        IsOrientedTriSurf2 domTris →
        annSurfCarrier domTris = X_col →
        (k : ℝ) ≤ x_lo → x_lo < x_hi → x_hi ≤ (k : ℝ) + 1 →
        (∀ x ∈ Set.Ioo x_lo x_hi, modelCoreStripMap (x, y_strip) ∉ annSurfVerts domTris) →
        ∃ d ∈ domTris,
          segment ℝ (modelCoreStripMap (x_lo, y_strip)) (modelCoreStripMap (x_hi, y_strip)) ⊆
            annTriSet d) ∧
      (∀ (c : ℝ) (x : ℝ), c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
        let p := modelCoreStripMap (x, y_strip)
        let u_c := BraidClosure.mkR3 (p 0) c (p 2)
        u_c ∈ plTorusBdry r_seam ∧ 0 ≤ u_c 0 ∧ u_c 1 = c ∧
        (modelTorusProj u_c).2 = QuotientAddGroup.mk (x / 4)) :=
by
  intro b_top
  dsimp only
  let y_strip : ℝ := if b_top then 1 else 0
  let r_seam : ℝ := if b_top then 57 / 128 else 39 / 128
  let X_col : Set R3 := if b_top then annModelOut else annModelIn
  let cornerFn : Fin 4 → R3 := if b_top then modelCoreCornerOut else modelCoreCornerIn
  let f : ℝ → R3 := fun x => modelCoreStripMap (x, y_strip)

  
  have hr_pos : 0 < r_seam := by dsimp [r_seam]; cases b_top <;> norm_num
  have hr_lo : 39 / 128 ≤ r_seam := by dsimp [r_seam]; cases b_top <;> norm_num
  have hr_hi : r_seam ≤ 57 / 128 := by dsimp [r_seam]; cases b_top <;> norm_num
  have hr_ne : r_seam ≠ 0 := ne_of_gt hr_pos

  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := fun _ _ _ => rfl

  have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCornerEq : ∀ j : Fin 4,
      cornerFn j = BraidClosure.mkR3 (2 + r_seam * (stdCorner2 j).1) 0
        (r_seam * (stdCorner2 j).2) := by
    intro j
    dsimp [cornerFn, r_seam, modelCoreCornerOut, modelCoreCornerIn]
    cases b_top <;> rfl

  let ϕ : Fin 4 → ℝ → R3 := fun j t =>
    (1 - t) • cornerFn j + t • cornerFn (nextCornerIdx j)
  let w₂ : Fin 4 → ℝ → ℝ × ℝ := fun j t =>
    ((1 - t) * (stdCorner2 j).1 + t * (stdCorner2 (nextCornerIdx j)).1,
     (1 - t) * (stdCorner2 j).2 + t * (stdCorner2 (nextCornerIdx j)).2)

  have hϕ0 : ∀ (j : Fin 4) (t : ℝ), (ϕ j t) 0 = 2 + r_seam * (w₂ j t).1 := by
    intro j t
    dsimp only [ϕ, w₂]
    rw [hCornerEq j, hCornerEq (nextCornerIdx j)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
    ring

  have hϕ1 : ∀ (j : Fin 4) (t : ℝ), (ϕ j t) 1 = 0 := by
    intro j t
    dsimp only [ϕ]
    rw [hCornerEq j, hCornerEq (nextCornerIdx j)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
    ring

  have hϕ2 : ∀ (j : Fin 4) (t : ℝ), (ϕ j t) 2 = r_seam * (w₂ j t).2 := by
    intro j t
    dsimp only [ϕ, w₂]
    rw [hCornerEq j, hCornerEq (nextCornerIdx j)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
    ring

  have hϕ_aff : ∀ (j : Fin 4) (t₁ t₂ α β : ℝ), α + β = 1 →
      α • ϕ j t₁ + β • ϕ j t₂ = ϕ j (α * t₁ + β * t₂) := by
    intro j t₁ t₂ α β hαβ
    have hα : α = 1 - β := by linarith
    subst hα
    dsimp only [ϕ]
    module

  have hStd0 : stdCorner2 ⟨0, by decide⟩ = (1, -1) := rfl
  have hStd1 : stdCorner2 ⟨1, by decide⟩ = (1, 1) := rfl
  have hStd2 : stdCorner2 ⟨2, by decide⟩ = (-1, 1) := rfl
  have hStd3 : stdCorner2 ⟨3, by decide⟩ = (-1, -1) := rfl
  have hNext0 : nextCornerIdx ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
  have hNext1 : nextCornerIdx ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
  have hNext2 : nextCornerIdx ⟨2, by decide⟩ = ⟨3, by decide⟩ := rfl
  have hNext3 : nextCornerIdx ⟨3, by decide⟩ = ⟨0, by decide⟩ := rfl

  have hw₂_0 : ∀ t : ℝ, w₂ ⟨0, by decide⟩ t = (1, -1 + 2 * t) := by
    intro t
    dsimp only [w₂]
    rw [hNext0, hStd0, hStd1]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  have hw₂_1 : ∀ t : ℝ, w₂ ⟨1, by decide⟩ t = (1 - 2 * t, 1) := by
    intro t
    dsimp only [w₂]
    rw [hNext1, hStd1, hStd2]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  have hw₂_2 : ∀ t : ℝ, w₂ ⟨2, by decide⟩ t = (-1, 1 - 2 * t) := by
    intro t
    dsimp only [w₂]
    rw [hNext2, hStd2, hStd3]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  have hw₂_3 : ∀ t : ℝ, w₂ ⟨3, by decide⟩ t = (-1 + 2 * t, -1) := by
    intro t
    dsimp only [w₂]
    rw [hNext3, hStd3, hStd0]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

  
  have hMatchMod4 : ∀ n : ℕ,
      let idx : Fin 4 :=
        match n with
        | 0 => ⟨0, by decide⟩
        | 1 => ⟨1, by decide⟩
        | 2 => ⟨2, by decide⟩
        | _ => ⟨3, by decide⟩
      ∀ hn : n < 4, idx = ⟨n, hn⟩ := by
    intro n
    dsimp only
    intro hn
    have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> rfl

  have hEvalLt1 : ∀ (m : ℤ) (t : ℝ), 0 ≤ t → t < 1 →
      let jm : Fin 4 := ⟨(m % 4).toNat, by
        have _h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
        have _h1 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
        omega⟩
      f ((m : ℝ) + t) = ϕ jm t := by
    intro m t ht0 ht1
    dsimp only [f]
    have hfl : Int.floor ((m : ℝ) + t) = m :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hm_lt : (m % 4).toNat < 4 := by
      have _h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      have _h1 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
      omega
    unfold modelCoreStripMap
    dsimp only
    rw [hfl, add_sub_cancel_left]
    change _ = ϕ ⟨(m % 4).toNat, hm_lt⟩ t
    revert hm_lt
    generalize (m % 4).toNat = mn
    intro hm_lt
    have hc : mn = 0 ∨ mn = 1 ∨ mn = 2 ∨ mn = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      (dsimp only [ϕ, y_strip, cornerFn];
       cases b_top
       · simp only [Bool.false_eq_true, ↓reduceIte, ht0, sub_zero, zero_smul, add_zero]
       · have hnot : ¬ ((1 : ℝ) ≤ t) := not_le.mpr ht1
         simp only [↓reduceIte, hnot, sub_self, zero_smul, zero_add]
         module)

  have hUnit : ∀ (k : ℤ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      let j : Fin 4 := ⟨(k % 4).toNat, by
        have _h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
        have _h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
        omega⟩
      f ((k : ℝ) + s) = (1 - s) • cornerFn j + s • cornerFn (nextCornerIdx j) := by
    intro k s hs
    dsimp only
    let j : Fin 4 := ⟨(k % 4).toNat, by
      have _h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
      have _h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
      omega⟩
    change f ((k : ℝ) + s) = ϕ j s
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hk1_eq : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) + 0 := by push_cast; ring
      rw [hk1_eq, hEvalLt1 (k + 1) 0 le_rfl zero_lt_one]
      let j1 : Fin 4 := ⟨((k + 1) % 4).toNat, by
        have _h0 : 0 ≤ (k + 1) % 4 := Int.emod_nonneg (k + 1) (by decide)
        have _h1 : (k + 1) % 4 < 4 := Int.emod_lt_of_pos (k + 1) (by decide)
        omega⟩
      have hj1_eq : j1 = nextCornerIdx j := by
        apply Fin.ext
        dsimp only [j1, j, nextCornerIdx]
        have _hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
        have _hk1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
        have hmod : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
        rw [hmod]
        omega
      change ϕ j1 0 = ϕ j 1
      rw [hj1_eq]
      dsimp only [ϕ]
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
    · exact hEvalLt1 k s hs.1 hs_lt

  
  have hPer : ∀ x : ℝ, f (x + 4) = f x := by
    intro x
    let k : ℤ := Int.floor x
    let s : ℝ := x - (k : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le x)
    have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, le_of_lt hs1⟩
    have hx : x = (k : ℝ) + s := by dsimp [s]; ring
    have hx4 : x + 4 = ((k + 4 : ℤ) : ℝ) + s := by dsimp [s]; push_cast; ring
    have hmod : (k + 4) % 4 = k % 4 := by omega
    have hj_eq : (⟨((k + 4) % 4).toNat, by
        have _h0 : 0 ≤ (k + 4) % 4 := Int.emod_nonneg (k + 4) (by decide)
        have _h1 : (k + 4) % 4 < 4 := Int.emod_lt_of_pos (k + 4) (by decide)
        omega⟩ : Fin 4) =
      ⟨(k % 4).toNat, by
        have _h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
        have _h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
        omega⟩ := by
      apply Fin.ext
      simp only [hmod]
    rw [hx4, hUnit (k + 4) s hs, hx, hUnit k s hs, hj_eq]

  have hPerNat : ∀ (x : ℝ) (n : ℕ), f (x + 4 * (n : ℝ)) = f x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : x + 4 * ((n + 1 : ℕ) : ℝ) = (x + 4 * (n : ℝ)) + 4 := by push_cast; ring
      rw [hstep, hPer, ih]

  have hPerZ : ∀ (x : ℝ) (q : ℤ), f (x + 4 * (q : ℝ)) = f x := by
    intro x q
    rcases q with n | n
    · simpa using hPerNat x n
    · have hrev := hPerNat (x + 4 * (Int.negSucc n : ℝ)) (n + 1)
      have hcancel : (x + 4 * (Int.negSucc n : ℝ)) + 4 * ((n + 1 : ℕ) : ℝ) = x := by
        push_cast; ring
      rw [hcancel] at hrev
      exact hrev.symm

  have hContIcc : ∀ m : ℤ, ContinuousOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m
    let jm : Fin 4 := ⟨(m % 4).toNat, by
      have _h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      have _h1 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
      omega⟩
    let gm : ℝ → R3 := fun x =>
      (1 - (x - (m : ℝ))) • cornerFn jm + (x - (m : ℝ)) • cornerFn (nextCornerIdx jm)
    have hCont_gm : Continuous gm :=
      (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
        ((continuous_id.sub continuous_const).smul continuous_const))
    refine hCont_gm.continuousOn.congr ?_
    intro x hx
    have hs : x - (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_eq : x = (m : ℝ) + (x - (m : ℝ)) := by ring
    conv_lhs => rw [hx_eq]
    exact hUnit m (x - (m : ℝ)) hs

  have hCont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let k : ℤ := Int.floor x₀
    have hc1 : ContinuousOn f (Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)) := by
      have heq : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
      simpa only [heq] using hContIcc (k - 1)
    have hc2 : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := hContIcc k
    have hcu : ContinuousOn f (Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1)) := by
      have hunion : Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) =
          Set.Icc ((k - 1 : ℤ) : ℝ) ((k : ℝ) + 1) :=
        Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)
      rw [← hunion]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    refine hcu.continuousAt (Icc_mem_nhds ?_ ?_)
    · have hk_le : (k : ℝ) ≤ x₀ := Int.floor_le x₀
      push_cast; linarith
    · exact Int.lt_floor_add_one x₀

  
  have hSqSide : ∀ (j : Fin 4) (s : ℝ), 0 ≤ s → s < 1 →
      |(w₂ j s).1| ≤ 1 ∧ |(w₂ j s).2| ≤ 1 ∧
      max (|(w₂ j s).1|) (|(w₂ j s).2|) = 1 ∧
      (sqPerimCoord (w₂ j s).1 (w₂ j s).2).2 = 2 * (j.val : ℝ) + 2 * s := by
    intro j s hs0 hs1
    have h1_ne : (1 : ℝ) ≠ 0 := one_ne_zero
    fin_cases j
    · rw [hw₂_0 s]
      dsimp only
      have hb : |-1 + 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|(1 : ℝ)|) (|-1 + 2 * s|) = 1 := by
        rw [abs_one]; exact max_eq_left hb
      refine ⟨by rw [abs_one], hb, hmax, ?_⟩
      unfold sqPerimCoord
      dsimp only
      rw [hmax, if_neg h1_ne, if_pos ⟨rfl, by linarith⟩]
      push_cast; ring
    · rw [hw₂_1 s]
      dsimp only
      have hb : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|1 - 2 * s|) (|(1 : ℝ)|) = 1 := by
        rw [abs_one]; exact max_eq_right hb
      refine ⟨hb, by rw [abs_one], hmax, ?_⟩
      unfold sqPerimCoord
      dsimp only
      have hnc1 : ¬ (1 - 2 * s = 1 ∧ (1 : ℝ) < 1) := fun h => lt_irrefl 1 h.2
      rw [hmax, if_neg h1_ne, if_neg hnc1, if_pos ⟨rfl, by linarith⟩]
      push_cast; ring
    · rw [hw₂_2 s]
      dsimp only
      have hb : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|(-1 : ℝ)|) (|1 - 2 * s|) = 1 := by
        rw [abs_neg, abs_one]; exact max_eq_left hb
      refine ⟨by rw [abs_neg, abs_one], hb, hmax, ?_⟩
      unfold sqPerimCoord
      dsimp only
      have hnc1 : ¬ ((-1 : ℝ) = 1 ∧ 1 - 2 * s < 1) := by norm_num
      have hnc2 : ¬ (1 - 2 * s = 1 ∧ (-1 : ℝ) < -1) := fun h => lt_irrefl (-1) h.2
      rw [hmax, if_neg h1_ne, if_neg hnc1, if_neg hnc2, if_pos ⟨rfl, by linarith⟩]
      push_cast; ring
    · rw [hw₂_3 s]
      dsimp only
      have hb : |-1 + 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|-1 + 2 * s|) (|(-1 : ℝ)|) = 1 := by
        rw [abs_neg, abs_one]; exact max_eq_right hb
      refine ⟨hb, by rw [abs_neg, abs_one], hmax, ?_⟩
      unfold sqPerimCoord
      dsimp only
      have hnc1 : ¬ (-1 + 2 * s = 1 ∧ (-1 : ℝ) < 1) := fun h => by linarith [h.1]
      have hnc2 : ¬ ((-1 : ℝ) = 1 ∧ (-1 : ℝ) < -1 + 2 * s) := by norm_num
      have hnc3 : ¬ (-1 + 2 * s = -1 ∧ (-1 : ℝ) < -1) := fun h => lt_irrefl (-1) h.2
      rw [hmax, if_neg h1_ne, if_neg hnc1, if_neg hnc2, if_neg hnc3]
      push_cast; ring

  have hSqEval : ∀ x : ℝ,
      let p := f x
      199 / 128 ≤ p 0 ∧
      p 1 = 0 ∧
      plTorusDist p = r_seam ∧
      (sqPerimCoord ((p 0 - 2) / r_seam) (p 2 / r_seam)).2 =
        2 * (x - 4 * ((Int.floor x / 4 : ℤ) : ℝ)) := by
    intro x
    dsimp only
    let m : ℤ := Int.floor x
    let s : ℝ := x - (m : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le x)
    have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    let j : Fin 4 := ⟨(m % 4).toNat, by
      have _h0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      have _h1 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
      omega⟩
    have hx_eq : x = (m : ℝ) + s := by dsimp [s]; ring
    have hp_eq : f x = ϕ j s := by
      conv_lhs => rw [hx_eq]
      exact hUnit m s ⟨hs0, le_of_lt hs1⟩
    obtain ⟨hw1_le, _, hw_max, hw_sq⟩ := hSqSide j s hs0 hs1
    have hp0 : (f x) 0 = 2 + r_seam * (w₂ j s).1 := by rw [hp_eq, hϕ0]
    have hp1 : (f x) 1 = 0 := by rw [hp_eq, hϕ1]
    have hp2 : (f x) 2 = r_seam * (w₂ j s).2 := by rw [hp_eq, hϕ2]
    have hw1_lo : -1 ≤ (w₂ j s).1 := (abs_le.mp hw1_le).1
    have hp0_lo : 199 / 128 ≤ (f x) 0 := by
      rw [hp0]
      nlinarith
    have hp0_nonneg : 0 ≤ (f x) 0 := by linarith
    have hdist : plTorusDist (f x) = r_seam := by
      unfold plTorusDist
      rw [hp1, abs_zero, abs_of_nonneg hp0_nonneg, max_eq_left hp0_nonneg, hp0, hp2,
          show 2 + r_seam * (w₂ j s).1 - 2 = r_seam * (w₂ j s).1 by ring,
          abs_mul, abs_mul, abs_of_pos hr_pos,
          mul_comm r_seam, mul_comm r_seam (|(w₂ j s).2|),
          ← max_mul_of_nonneg _ _ (le_of_lt hr_pos), hw_max, one_mul]
    have hdiv1 : ((f x) 0 - 2) / r_seam = (w₂ j s).1 := by
      rw [hp0]; field_simp [hr_ne]; ring
    have hdiv2 : (f x) 2 / r_seam = (w₂ j s).2 := by
      rw [hp2]; field_simp [hr_ne]
    have hj_cast : (j.val : ℝ) = ((m % 4 : ℤ) : ℝ) := by
      have hm0 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      have htonat : ((m % 4).toNat : ℤ) = m % 4 := Int.toNat_of_nonneg hm0
      exact_mod_cast htonat
    have hdiv_mod : (m % 4 : ℤ) + 4 * (m / 4) = m := Int.emod_add_mul_ediv m 4
    have hm_mod_real : ((m % 4 : ℤ) : ℝ) = (m : ℝ) - 4 * ((m / 4 : ℤ) : ℝ) := by
      have hcast : ((m % 4 : ℤ) : ℝ) + 4 * ((m / 4 : ℤ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hdiv_mod
      linarith
    refine ⟨hp0_lo, hp1, hdist, ?_⟩
    rw [hdiv1, hdiv2, hw_sq, hj_cast, hm_mod_real]
    dsimp only [s, m]
    ring

  
  have hRange : Set.range f = {u : R3 | u ∈ plTorusBdry r_seam ∧ 0 ≤ u 0 ∧ u 1 = 0} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq, plTorusBdry]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hp0_lo, hp1, hdist, _⟩ := hSqEval x
      exact ⟨hdist, by linarith, hp1⟩
    · rintro ⟨hdist, hu0, hu1⟩
      have hmax_u : max (|u 0 - 2|) (|u 2|) = r_seam := by
        unfold plTorusDist at hdist
        rwa [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0] at hdist
      let q₁ : ℝ := (u 0 - 2) / r_seam
      let q₂ : ℝ := u 2 / r_seam
      have hq1_abs : |q₁| ≤ 1 := by
        dsimp [q₁]
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        exact hmax_u ▸ le_max_left _ _
      have hq2_abs : |q₂| ≤ 1 := by
        dsimp [q₂]
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        exact hmax_u ▸ le_max_right _ _
      rcases abs_le.mp hq1_abs with ⟨hq1_lo, hq1_hi⟩
      rcases abs_le.mp hq2_abs with ⟨hq2_lo, hq2_hi⟩
      rcases max_choice (|u 0 - 2|) (|u 2|) with hch | hch
      · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax_u) with hpos | hneg
        · let s : ℝ := (q₂ + 1) / 2
          have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          refine ⟨((0 : ℤ) : ℝ) + s, ?_⟩
          rw [hUnit 0 s hs]
          change ϕ ⟨0, by decide⟩ s = u
          refine hExtR3 _ _ ?_ ?_ ?_
          · rw [hϕ0, hw₂_0]; dsimp; linarith
          · rw [hϕ1, hu1]
          · rw [hϕ2, hw₂_0]; dsimp [s, q₂]; field_simp [hr_ne]; ring
        · let s : ℝ := (1 - q₂) / 2
          have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          refine ⟨((2 : ℤ) : ℝ) + s, ?_⟩
          rw [hUnit 2 s hs]
          change ϕ ⟨2, by decide⟩ s = u
          refine hExtR3 _ _ ?_ ?_ ?_
          · rw [hϕ0, hw₂_2]; dsimp; linarith
          · rw [hϕ1, hu1]
          · rw [hϕ2, hw₂_2]; dsimp [s, q₂]; field_simp [hr_ne]; ring
      · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax_u) with hpos | hneg
        · let s : ℝ := (1 - q₁) / 2
          have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          refine ⟨((1 : ℤ) : ℝ) + s, ?_⟩
          rw [hUnit 1 s hs]
          change ϕ ⟨1, by decide⟩ s = u
          refine hExtR3 _ _ ?_ ?_ ?_
          · rw [hϕ0, hw₂_1]; dsimp [s, q₁]; field_simp [hr_ne]; ring
          · rw [hϕ1, hu1]
          · rw [hϕ2, hw₂_1]; dsimp; linarith
        · let s : ℝ := (q₁ + 1) / 2
          have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          refine ⟨((3 : ℤ) : ℝ) + s, ?_⟩
          rw [hUnit 3 s hs]
          change ϕ ⟨3, by decide⟩ s = u
          refine hExtR3 _ _ ?_ ?_ ?_
          · rw [hϕ0, hw₂_3]; dsimp [s, q₁]; field_simp [hr_ne]; ring
          · rw [hϕ1, hu1]
          · rw [hϕ2, hw₂_3]; dsimp; linarith

  have hMod4 : ∀ x₁ x₂ : ℝ, f x₁ = f x₂ ↔ ∃ q : ℤ, x₁ - x₂ = 4 * (q : ℝ) := by
    intro x₁ x₂
    constructor
    · intro hEq
      have hsq := congr_arg
        (fun p : R3 => (sqPerimCoord ((p 0 - 2) / r_seam) (p 2 / r_seam)).2) hEq
      dsimp only at hsq
      rw [(hSqEval x₁).2.2.2, (hSqEval x₂).2.2.2] at hsq
      refine ⟨Int.floor x₁ / 4 - Int.floor x₂ / 4, ?_⟩
      push_cast
      linarith
    · rintro ⟨q, hq⟩
      have hx₁ : x₁ = x₂ + 4 * (q : ℝ) := by linarith
      rw [hx₁]
      exact hPerZ x₂ q

  have hAngle : ∀ (c : ℝ) (x : ℝ), c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      let p := f x
      let u_c := BraidClosure.mkR3 (p 0) c (p 2)
      u_c ∈ plTorusBdry r_seam ∧ 0 ≤ u_c 0 ∧ u_c 1 = c ∧
      (modelTorusProj u_c).2 = QuotientAddGroup.mk (x / 4) := by
    intro c x hc
    dsimp only
    let p := f x
    let u_c := BraidClosure.mkR3 (p 0) c (p 2)
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    obtain ⟨hp0_lo, _, hp_dist, hp_sq⟩ := hSqEval x
    have hu0 : u_c 0 = p 0 := rfl
    have hu1 : u_c 1 = c := rfl
    have hu2 : u_c 2 = p 2 := rfl
    have hp0_nonneg : 0 ≤ p 0 := by linarith
    have hmax_uc : max (|u_c 0|) (|u_c 1|) = p 0 := by
      rw [hu0, hu1, abs_of_nonneg hp0_nonneg]
      exact max_eq_left (by linarith)
    have hdist_uc : plTorusDist u_c = r_seam := by
      unfold plTorusDist at hp_dist ⊢
      rw [hmax_uc, hu2]
      have hmax_p : max (|p 0|) (|p 1|) = p 0 := by
        rw [(hSqEval x).2.1, abs_zero, abs_of_nonneg hp0_nonneg, max_eq_left hp0_nonneg]
      rwa [← hmax_p]
    refine ⟨hdist_uc, by rw [hu0]; exact hp0_nonneg, hu1, ?_⟩
    unfold modelTorusProj sqCircleInv
    dsimp only
    rw [hmax_uc, hdist_uc, hu2, hp_sq]
    refine QuotientAddGroup.eq.mpr ⟨Int.floor x / 4, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    ring

  
  let ℓ : Fin 4 → R3 → ℝ := fun i z =>
    if i.val = 0 then (z 0 - 2) - r_seam
    else if i.val = 1 then z 2 - r_seam
    else if i.val = 2 then -(z 0 - 2) - r_seam
    else -z 2 - r_seam
  let τ : Fin 4 → R3 → ℝ := fun i z =>
    if i.val = 0 then z 2
    else if i.val = 1 then z 0 - 2
    else if i.val = 2 then z 2
    else z 0 - 2
  let t_of : Fin 4 → R3 → ℝ := fun i z =>
    if i.val = 0 then (z 2 / r_seam + 1) / 2
    else if i.val = 1 then (1 - (z 0 - 2) / r_seam) / 2
    else if i.val = 2 then (1 - z 2 / r_seam) / 2
    else ((z 0 - 2) / r_seam + 1) / 2

  have hℓ0 : ∀ z : R3, ℓ ⟨0, by decide⟩ z = (z 0 - 2) - r_seam := fun _ => rfl
  have hℓ1 : ∀ z : R3, ℓ ⟨1, by decide⟩ z = z 2 - r_seam := fun _ => rfl
  have hℓ2 : ∀ z : R3, ℓ ⟨2, by decide⟩ z = -(z 0 - 2) - r_seam := fun _ => rfl
  have hℓ3 : ∀ z : R3, ℓ ⟨3, by decide⟩ z = -z 2 - r_seam := fun _ => rfl

  have hτ0 : ∀ z : R3, τ ⟨0, by decide⟩ z = z 2 := fun _ => rfl
  have hτ1 : ∀ z : R3, τ ⟨1, by decide⟩ z = z 0 - 2 := fun _ => rfl
  have hτ2 : ∀ z : R3, τ ⟨2, by decide⟩ z = z 2 := fun _ => rfl
  have hτ3 : ∀ z : R3, τ ⟨3, by decide⟩ z = z 0 - 2 := fun _ => rfl

  have ht_of0 : ∀ z : R3, t_of ⟨0, by decide⟩ z = (z 2 / r_seam + 1) / 2 := fun _ => rfl
  have ht_of1 : ∀ z : R3, t_of ⟨1, by decide⟩ z = (1 - (z 0 - 2) / r_seam) / 2 := fun _ => rfl
  have ht_of2 : ∀ z : R3, t_of ⟨2, by decide⟩ z = (1 - z 2 / r_seam) / 2 := fun _ => rfl
  have ht_of3 : ∀ z : R3, t_of ⟨3, by decide⟩ z = ((z 0 - 2) / r_seam + 1) / 2 := fun _ => rfl

  have hℓ_aff2 : ∀ (i : Fin 4) (x y : R3) (α β : ℝ), α + β = 1 →
      ℓ i (α • x + β • y) = α * ℓ i x + β * ℓ i y := by
    intro i x y α β hαβ
    have hα : α = 1 - β := by linarith
    subst hα
    fin_cases i
    · simp only [hℓ0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hτ_aff2 : ∀ (i : Fin 4) (x y : R3) (α β : ℝ), α + β = 1 →
      τ i (α • x + β • y) = α * τ i x + β * τ i y := by
    intro i x y α β hαβ
    have hα : α = 1 - β := by linarith
    subst hα
    fin_cases i
    · simp only [hτ0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [hτ1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hτ2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [hτ3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hℓ_aff3 : ∀ (i : Fin 4) (x₀ x₁ x₂ : R3) (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 →
      ℓ i (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) =
        a₀ * ℓ i x₀ + a₁ * ℓ i x₁ + a₂ * ℓ i x₂ := by
    intro i x₀ x₁ x₂ a₀ a₁ a₂ ha
    have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
    subst ha₀
    fin_cases i
    · simp only [hℓ0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hℓ3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hNormEq : ∀ (i : Fin 4) (z : R3),
      max (|z 0 - 2|) (|z 2|) = max (|ℓ i z + r_seam|) (|τ i z|) := by
    intro i z
    fin_cases i
    · rw [hℓ0, hτ0, sub_add_cancel]
    · rw [hℓ1, hτ1, sub_add_cancel, max_comm]
    · rw [hℓ2, hτ2, sub_add_cancel, abs_neg]
    · rw [hℓ3, hτ3, sub_add_cancel, abs_neg, max_comm]

  have hℓ_ϕ : ∀ (i : Fin 4) (s : ℝ), ℓ i (ϕ i s) = 0 := by
    intro i s
    fin_cases i
    · rw [hℓ0, hϕ0, hw₂_0]; dsimp only; ring
    · rw [hℓ1, hϕ2, hw₂_1]; dsimp only; ring
    · rw [hℓ2, hϕ0, hw₂_2]; dsimp only; ring
    · rw [hℓ3, hϕ2, hw₂_3]; dsimp only; ring

  have hτ_ϕ_lt : ∀ (i : Fin 4) (s : ℝ), 0 < s → s < 1 → |τ i (ϕ i s)| < r_seam := by
    intro i s hs0 hs1
    fin_cases i
    · rw [hτ0, hϕ2, hw₂_0]; dsimp only
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [hτ1, hϕ0, hw₂_1]; dsimp only
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [hτ2, hϕ2, hw₂_2]; dsimp only
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [hτ3, hϕ0, hw₂_3]; dsimp only
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

  have hLineLeft : ∀ (i : Fin 4) (t : ℝ), t_of i (ϕ i t) = t := by
    intro i t
    fin_cases i
    · rw [ht_of0, hϕ2, hw₂_0]; dsimp only; field_simp [hr_ne]; ring
    · rw [ht_of1, hϕ0, hw₂_1]; dsimp only; field_simp [hr_ne]; ring
    · rw [ht_of2, hϕ2, hw₂_2]; dsimp only; field_simp [hr_ne]; ring
    · rw [ht_of3, hϕ0, hw₂_3]; dsimp only; field_simp [hr_ne]; ring

  have hLineRight : ∀ (i : Fin 4) (z : R3), z 1 = 0 → ℓ i z = 0 → ϕ i (t_of i z) = z := by
    intro i z hz1 hl
    fin_cases i
    · rw [hℓ0] at hl
      refine hExtR3 _ _ ?_ ?_ ?_
      · rw [hϕ0, hw₂_0]; dsimp only; linarith
      · rw [hϕ1, hz1]
      · rw [hϕ2, hw₂_0, ht_of0]; dsimp only; field_simp [hr_ne]; ring
    · rw [hℓ1] at hl
      refine hExtR3 _ _ ?_ ?_ ?_
      · rw [hϕ0, hw₂_1, ht_of1]; dsimp only; field_simp [hr_ne]; ring
      · rw [hϕ1, hz1]
      · rw [hϕ2, hw₂_1]; dsimp only; linarith
    · rw [hℓ2] at hl
      refine hExtR3 _ _ ?_ ?_ ?_
      · rw [hϕ0, hw₂_2]; dsimp only; linarith
      · rw [hϕ1, hz1]
      · rw [hϕ2, hw₂_2, ht_of2]; dsimp only; field_simp [hr_ne]; ring
    · rw [hℓ3] at hl
      refine hExtR3 _ _ ?_ ?_ ?_
      · rw [hϕ0, hw₂_3, ht_of3]; dsimp only; field_simp [hr_ne]; ring
      · rw [hϕ1, hz1]
      · rw [hϕ2, hw₂_3]; dsimp only; linarith

  have hLineCollinear : ∀ (i : Fin 4) (S : Set R3),
      S ⊆ {z : R3 | z 1 = 0 ∧ ℓ i z = 0} → Collinear ℝ S := by
    intro i S hS
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨cornerFn i, cornerFn (nextCornerIdx i) - cornerFn i, ?_⟩
    intro z hz
    obtain ⟨hz1, hl⟩ := hS hz
    refine ⟨t_of i z, ?_⟩
    conv_lhs => rw [← hLineRight i z hz1 hl]
    dsimp only [ϕ]
    simp only [vadd_eq_add]
    module

  have hSingleTri : ∀ (domTris : List AnnTri3) (k : ℤ) (x_lo x_hi : ℝ),
      IsOrientedTriSurf2 domTris →
      annSurfCarrier domTris = X_col →
      (k : ℝ) ≤ x_lo → x_lo < x_hi → x_hi ≤ (k : ℝ) + 1 →
      (∀ x ∈ Set.Ioo x_lo x_hi, f x ∉ annSurfVerts domTris) →
      ∃ d ∈ domTris, segment ℝ (f x_lo) (f x_hi) ⊆ annTriSet d := by
    intro domTris k x_lo x_hi hSurf hCar hk_lo hlo_hi hhi_k hAvoid
    let s_lo : ℝ := x_lo - (k : ℝ)
    let s_hi : ℝ := x_hi - (k : ℝ)
    let s_mid : ℝ := (s_lo + s_hi) / 2
    let x_mid : ℝ := (x_lo + x_hi) / 2
    let j : Fin 4 := ⟨(k % 4).toNat, by
      have _h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
      have _h1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
      omega⟩
    have hs_lo0 : 0 ≤ s_lo := by dsimp [s_lo]; linarith
    have hs_lo_mid : s_lo < s_mid := by dsimp [s_mid, s_lo, s_hi]; linarith
    have hs_mid_hi : s_mid < s_hi := by dsimp [s_mid, s_lo, s_hi]; linarith
    have hs_hi1 : s_hi ≤ 1 := by dsimp [s_hi]; linarith
    have hs_mid0 : 0 < s_mid := lt_of_le_of_lt hs_lo0 hs_lo_mid
    have hs_mid1 : s_mid < 1 := lt_of_lt_of_le hs_mid_hi hs_hi1
    have hx_lo_eq : x_lo = (k : ℝ) + s_lo := by dsimp [s_lo]; ring
    have hx_hi_eq : x_hi = (k : ℝ) + s_hi := by dsimp [s_hi]; ring
    have hx_mid_eq : x_mid = (k : ℝ) + s_mid := by dsimp [x_mid, s_mid, s_lo, s_hi]; ring
    have hx_mid_mem : x_mid ∈ Set.Ioo x_lo x_hi :=
      ⟨by dsimp [x_mid]; linarith, by dsimp [x_mid]; linarith⟩
    have hf_lo : f x_lo = ϕ j s_lo := by
      rw [hx_lo_eq]; exact hUnit k s_lo ⟨hs_lo0, by linarith⟩
    have hf_hi : f x_hi = ϕ j s_hi := by
      rw [hx_hi_eq]; exact hUnit k s_hi ⟨by linarith, hs_hi1⟩
    let q_mid : R3 := f x_mid
    have hq_mid_eq : q_mid = ϕ j s_mid := by
      dsimp only [q_mid]; rw [hx_mid_eq]; exact hUnit k s_mid ⟨le_of_lt hs_mid0, le_of_lt hs_mid1⟩

    
    have hq_in_X : q_mid ∈ X_col := by
      obtain ⟨hq0_lo, hq1, hq_dist, _⟩ := hSqEval x_mid
      have hq0_nonneg : 0 ≤ q_mid 0 := by linarith
      have hq_mid_zone : q_mid ∈ annModelMid := by
        refine ⟨⟨⟨by linarith, by linarith⟩, hq0_nonneg, ?_⟩, by linarith, by linarith, hq1⟩
        rw [hq1, abs_zero]; norm_num
      dsimp only [X_col, r_seam] at hq_dist ⊢
      cases b_top
      · exact ⟨hq_mid_zone, le_of_eq hq_dist⟩
      · exact ⟨hq_mid_zone, le_of_eq hq_dist.symm⟩

    rw [← hCar] at hq_in_X
    rcases hq_in_X with ⟨d, hd_mem, hq_in_d⟩
    refine ⟨d, hd_mem, ?_⟩

    have hSub_d : annTriSet d ⊆ X_col := fun z hz => hCar ▸ ⟨d, hd_mem, hz⟩
    have hMid_d : ∀ z ∈ annTriSet d,
        0 ≤ z 0 ∧ z 1 = 0 ∧ plTorusDist z = max (|z 0 - 2|) (|z 2|) := by
      intro z hz
      have hzX := hSub_d hz
      have hzM : z ∈ annModelMid := by
        dsimp only [X_col] at hzX
        cases b_top <;> exact hzX.1
      have hz0 : 0 ≤ z 0 := hzM.1.2.1
      have hz1 : z 1 = 0 := hzM.2.2.2
      refine ⟨hz0, hz1, ?_⟩
      unfold plTorusDist
      rw [hz1, abs_zero, abs_of_nonneg hz0, max_eq_left hz0]

    have hℓ_qmid : ℓ j q_mid = 0 := by
      rw [hq_mid_eq]; exact hℓ_ϕ j s_mid
    have hτ_qmid : |τ j q_mid| < r_seam := by
      rw [hq_mid_eq]; exact hτ_ϕ_lt j s_mid hs_mid0 hs_mid1

    
    let σ_col : ℝ := if b_top then 1 else -1
    have hσ_ne : σ_col ≠ 0 := by dsimp [σ_col]; cases b_top <;> norm_num

    have hSignDef : ∀ z ∈ annTriSet d, 0 ≤ σ_col * ℓ j z := by
      intro z hz
      have hzX := hSub_d hz
      have hz_dist_eq := (hMid_d z hz).2.2
      rw [hNormEq j z] at hz_dist_eq
      dsimp only [σ_col, X_col, r_seam] at hzX hz_dist_eq ⊢
      cases b_top
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzX hz_dist_eq ⊢
        have hle_r : max (|ℓ j z + 39 / 128|) (|τ j z|) ≤ 39 / 128 :=
          hz_dist_eq ▸ hzX.2
        have h1 : ℓ j z + 39 / 128 ≤ 39 / 128 :=
          le_trans (le_abs_self _) (le_trans (le_max_left _ _) hle_r)
        change 0 ≤ (-1 : ℝ) * ℓ j z
        linarith
      · simp only [↓reduceIte, one_mul] at hzX hz_dist_eq ⊢
        by_contra hneg
        have hlt_neg : ℓ j z < 0 := not_le.mp hneg
        let D₁ : ℝ := -ℓ j z + 1
        let D₂ : ℝ := 2 * (|τ j z - τ j q_mid| + 1)
        have hD₁_pos : 0 < D₁ := by dsimp [D₁]; linarith
        have hD₂_pos : 0 < D₂ := by dsimp [D₂]; linarith [abs_nonneg (τ j z - τ j q_mid)]
        have hgap_τ : 0 < r_seam - |τ j q_mid| := sub_pos.mpr hτ_qmid
        let ε : ℝ := min (1 / 2) (min (r_seam / D₁) ((r_seam - |τ j q_mid|) / D₂))
        have hε_pos : 0 < ε :=
          lt_min (by norm_num) (lt_min (div_pos hr_pos hD₁_pos) (div_pos hgap_τ hD₂_pos))
        have hε_half : ε ≤ 1 / 2 := min_le_left _ _
        have hε_le1 : ε ≤ r_seam / D₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hε_le2 : ε ≤ (r_seam - |τ j q_mid|) / D₂ :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hεD₁ : ε * D₁ ≤ r_seam := (le_div_iff₀ hD₁_pos).mp hε_le1
        have hεD₂ : ε * D₂ ≤ r_seam - |τ j q_mid| := (le_div_iff₀ hD₂_pos).mp hε_le2
        let y : R3 := (1 - ε) • q_mid + ε • z
        have hy_in_d : y ∈ annTriSet d :=
          (convex_convexHull ℝ _) hq_in_d hz (by linarith) (le_of_lt hε_pos) (by ring)
        have hy_out : y ∈ annModelOut := by
          have hyX := hSub_d hy_in_d
          simpa only [X_col, ↓reduceIte] using hyX
        have hy_ge : r_seam ≤ max (|ℓ j y + r_seam|) (|τ j y|) := by
          have hy_d := (hMid_d y hy_in_d).2.2
          rw [hNormEq j y] at hy_d
          have hr_eq : r_seam = 57 / 128 := rfl
          linarith [hy_out.2]
        have hℓ_y : ℓ j y = ε * ℓ j z := by
          dsimp only [y]
          rw [hℓ_aff2 j q_mid z (1 - ε) ε (by ring), hℓ_qmid]
          ring
        have hℓ_y_lt0 : ℓ j y < 0 := by rw [hℓ_y]; nlinarith
        have hℓ_y_gt : -r_seam < ℓ j y := by
          rw [hℓ_y]; dsimp [D₁] at hεD₁; nlinarith
        have habs_ℓ : |ℓ j y + r_seam| < r_seam :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        have hτ_y : τ j y = τ j q_mid + ε * (τ j z - τ j q_mid) := by
          dsimp only [y]
          rw [hτ_aff2 j q_mid z (1 - ε) ε (by ring)]
          ring
        have habs_τ : |τ j y| < r_seam := by
          rw [hτ_y]
          have htri : |τ j q_mid + ε * (τ j z - τ j q_mid)| ≤
              |τ j q_mid| + |ε * (τ j z - τ j q_mid)| := abs_add_le _ _
          rw [abs_mul, abs_of_pos hε_pos] at htri
          dsimp [D₂] at hεD₂
          nlinarith [abs_nonneg (τ j z - τ j q_mid)]
        have hy_lt : max (|ℓ j y + r_seam|) (|τ j y|) < r_seam := max_lt habs_ℓ habs_τ
        linarith

    
    rcases d with ⟨v₀, v₁, v₂⟩
    let B : Set R3 := {y : R3 | ∃ a₀ a₁ a₂ : ℝ,
      0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
      y = a₀ • v₀ + a₁ • v₁ + a₂ • v₂}
    have hB_sub : annTriSet (v₀, v₁, v₂) ⊆ B := by
      refine convexHull_min ?_ ?_
      · rintro y (hy | hy | hy) <;> subst y
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      · rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          add_nonneg (mul_nonneg hα ha₀) (mul_nonneg hβ hb₀),
          add_nonneg (mul_nonneg hα ha₁) (mul_nonneg hβ hb₁),
          add_nonneg (mul_nonneg hα ha₂) (mul_nonneg hβ hb₂),
          by linear_combination α * hsum_a + β * hsum_b + (by linarith : α + β - 1 = 0),
          by module⟩
    obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, hq_bary⟩ := hB_sub hq_in_d

    have hv_in_d : ∀ v ∈ ({v₀, v₁, v₂} : Set R3), v ∈ annTriSet (v₀, v₁, v₂) :=
      fun _ hv => subset_convexHull ℝ _ hv
    have hv_in_verts : ∀ v ∈ ({v₀, v₁, v₂} : Set R3), v ∈ annSurfVerts domTris := by
      intro v hv
      unfold annSurfVerts
      refine (@List.mem_dedup R3 (Classical.decEq R3)).mpr
        (List.mem_flatMap.mpr ⟨(v₀, v₁, v₂), hd_mem, ?_⟩)
      rcases hv with rfl | rfl | rfl <;> simp

    have hs0_v₀ : 0 ≤ σ_col * ℓ j v₀ := hSignDef v₀ (hv_in_d v₀ (by simp))
    have hs0_v₁ : 0 ≤ σ_col * ℓ j v₁ := hSignDef v₁ (hv_in_d v₁ (by simp))
    have hs0_v₂ : 0 ≤ σ_col * ℓ j v₂ := hSignDef v₂ (hv_in_d v₂ (by simp))

    have hsum_ℓ0 : a₀ * (σ_col * ℓ j v₀) + a₁ * (σ_col * ℓ j v₁) + a₂ * (σ_col * ℓ j v₂) = 0 := by
      have h1 : ℓ j q_mid = a₀ * ℓ j v₀ + a₁ * ℓ j v₁ + a₂ * ℓ j v₂ := by
        rw [hq_bary, hℓ_aff3 j v₀ v₁ v₂ a₀ a₁ a₂ hsum_a]
      have h2 : σ_col * ℓ j q_mid = 0 := by rw [hℓ_qmid, mul_zero]
      rw [h1] at h2
      linarith

    have ht0 : a₀ * (σ_col * ℓ j v₀) = 0 := by
      nlinarith [mul_nonneg ha₀ hs0_v₀, mul_nonneg ha₁ hs0_v₁, mul_nonneg ha₂ hs0_v₂]
    have ht1 : a₁ * (σ_col * ℓ j v₁) = 0 := by
      nlinarith [mul_nonneg ha₀ hs0_v₀, mul_nonneg ha₁ hs0_v₁, mul_nonneg ha₂ hs0_v₂]
    have ht2 : a₂ * (σ_col * ℓ j v₂) = 0 := by
      nlinarith [mul_nonneg ha₀ hs0_v₀, mul_nonneg ha₁ hs0_v₁, mul_nonneg ha₂ hs0_v₂]

    have hpos_imp0 : (0 < a₀ → ℓ j v₀ = 0) ∧ (0 < a₁ → ℓ j v₁ = 0) ∧ (0 < a₂ → ℓ j v₂ = 0) := by
      refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_left (ne_of_gt hp))).resolve_left hσ_ne
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp ht1).resolve_left (ne_of_gt hp))).resolve_left hσ_ne
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp ht2).resolve_left (ne_of_gt hp))).resolve_left hσ_ne

    have hOneZero : a₀ = 0 ∨ a₁ = 0 ∨ a₂ = 0 := by
      by_contra hAll
      rcases not_or.mp hAll with ⟨ha0_ne, hAll12⟩
      rcases not_or.mp hAll12 with ⟨ha1_ne, ha2_ne⟩
      have hp₀ : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha0_ne)
      have hp₁ : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha1_ne)
      have hp₂ : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm ha2_ne)
      have hCol : Collinear ℝ ({v₀, v₁, v₂} : Set R3) := by
        refine hLineCollinear j _ ?_
        rintro z (hz | hz | hz) <;> subst z
        · exact ⟨(hMid_d v₀ (hv_in_d v₀ (by simp))).2.1, hpos_imp0.1 hp₀⟩
        · exact ⟨(hMid_d v₁ (hv_in_d v₁ (by simp))).2.1, hpos_imp0.2.1 hp₁⟩
        · exact ⟨(hMid_d v₂ (hv_in_d v₂ (by simp))).2.1, hpos_imp0.2.2 hp₂⟩
      exact hSurf.2.2.1 (v₀, v₁, v₂) hd_mem hCol

    have hTwoVerts : ∃ v_a ∈ ({v₀, v₁, v₂} : Set R3), ∃ v_b ∈ ({v₀, v₁, v₂} : Set R3),
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
          (0 < α → ℓ j v_a = 0) ∧ (0 < β → ℓ j v_b = 0) ∧
          q_mid = α • v_a + β • v_b := by
      rcases hOneZero with rfl | rfl | rfl
      · exact ⟨v₁, by simp, v₂, by simp, a₁, a₂, ha₁, ha₂, by linarith,
          hpos_imp0.2.1, hpos_imp0.2.2, by rw [hq_bary]; simp⟩
      · exact ⟨v₀, by simp, v₂, by simp, a₀, a₂, ha₀, ha₂, by linarith,
          hpos_imp0.1, hpos_imp0.2.2, by rw [hq_bary]; simp⟩
      · exact ⟨v₀, by simp, v₁, by simp, a₀, a₁, ha₀, ha₁, by linarith,
          hpos_imp0.1, hpos_imp0.2.1, by rw [hq_bary]; simp⟩

    obtain ⟨v_a, hva_mem, v_b, hvb_mem, α, β, hα0, hβ0, hαβ, hα_imp, hβ_imp, hq_ab⟩ := hTwoVerts

    have hq_not_vert : q_mid ∉ annSurfVerts domTris := hAvoid x_mid hx_mid_mem
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · exfalso
        have hβ1 : β = 1 := by linarith
        rw [zero_smul, hβ1, one_smul, zero_add] at hq_ab
        rw [hq_ab] at hq_not_vert
        exact hq_not_vert (hv_in_verts v_b hvb_mem)
      · exact hpos
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ0 with rfl | hpos
      · exfalso
        have hα1 : α = 1 := by linarith
        rw [hα1, one_smul, zero_smul, add_zero] at hq_ab
        rw [hq_ab] at hq_not_vert
        exact hq_not_vert (hv_in_verts v_a hva_mem)
      · exact hpos

    have hl_va : ℓ j v_a = 0 := hα_imp hα_pos
    have hl_vb : ℓ j v_b = 0 := hβ_imp hβ_pos
    have hy_va : v_a 1 = 0 := (hMid_d v_a (hv_in_d v_a hva_mem)).2.1
    have hy_vb : v_b 1 = 0 := (hMid_d v_b (hv_in_d v_b hvb_mem)).2.1

    let t_a : ℝ := t_of j v_a
    let t_b : ℝ := t_of j v_b
    have hva_ϕ : ϕ j t_a = v_a := hLineRight j v_a hy_va hl_va
    have hvb_ϕ : ϕ j t_b = v_b := hLineRight j v_b hy_vb hl_vb

    have hsmid_comb : s_mid = α * t_a + β * t_b := by
      have h1 : ϕ j s_mid = ϕ j (α * t_a + β * t_b) := by
        rw [← hq_mid_eq, hq_ab, ← hva_ϕ, ← hvb_ϕ, hϕ_aff j t_a t_b α β hαβ]
      have h2 := congr_arg (t_of j) h1
      rwa [hLineLeft j, hLineLeft j] at h2

    have hta_ne_tb : t_a ≠ t_b := by
      intro heq
      have hsmid_eq : s_mid = t_a := by rw [hsmid_comb, ← heq]; linear_combination t_a * hαβ
      have hq_eq : q_mid = v_a := by rw [hq_mid_eq, hsmid_eq, hva_ϕ]
      exact hq_not_vert (hq_eq ▸ hv_in_verts v_a hva_mem)

    have hNotInIoo : ∀ (v : R3) (t_v : ℝ),
        v ∈ annSurfVerts domTris → ϕ j t_v = v → t_v ∉ Set.Ioo s_lo s_hi := by
      intro v t_v hv hϕv hmem
      have htv_icc : t_v ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hktv_ioo : (k : ℝ) + t_v ∈ Set.Ioo x_lo x_hi :=
        ⟨by dsimp [s_lo] at hmem; linarith [hmem.1],
         by dsimp [s_hi] at hmem; linarith [hmem.2]⟩
      have hf_tv : f ((k : ℝ) + t_v) = v := by
        rw [hUnit k t_v htv_icc]
        exact hϕv
      exact hAvoid ((k : ℝ) + t_v) hktv_ioo (hf_tv ▸ hv)

    have hta_out : t_a ∉ Set.Ioo s_lo s_hi :=
      hNotInIoo v_a t_a (hv_in_verts v_a hva_mem) hva_ϕ
    have htb_out : t_b ∉ Set.Ioo s_lo s_hi :=
      hNotInIoo v_b t_b (hv_in_verts v_b hvb_mem) hvb_ϕ

    have hmin_lt_mid : min t_a t_b < s_mid := by
      rcases lt_or_gt_of_ne hta_ne_tb with hlt | hgt
      · rw [min_eq_left (le_of_lt hlt), hsmid_comb]; nlinarith
      · rw [min_eq_right (le_of_lt hgt), hsmid_comb]; nlinarith
    have hmid_lt_max : s_mid < max t_a t_b := by
      rcases lt_or_gt_of_ne hta_ne_tb with hlt | hgt
      · rw [max_eq_right (le_of_lt hlt), hsmid_comb]; nlinarith
      · rw [max_eq_left (le_of_lt hgt), hsmid_comb]; nlinarith

    have hmin_out : min t_a t_b ∉ Set.Ioo s_lo s_hi := by
      rcases min_choice t_a t_b with h | h <;> rw [h]
      · exact hta_out
      · exact htb_out
    have hmax_out : max t_a t_b ∉ Set.Ioo s_lo s_hi := by
      rcases max_choice t_a t_b with h | h <;> rw [h]
      · exact hta_out
      · exact htb_out

    have hmin_le_slo : min t_a t_b ≤ s_lo := by
      by_contra hgt
      exact hmin_out ⟨not_le.mp hgt, lt_trans hmin_lt_mid hs_mid_hi⟩
    have hshi_le_max : s_hi ≤ max t_a t_b := by
      by_contra hgt
      exact hmax_out ⟨lt_trans hs_lo_mid hmid_lt_max, not_le.mp hgt⟩

    have hPtInTri : ∀ s : ℝ, min t_a t_b ≤ s → s ≤ max t_a t_b →
        ϕ j s ∈ annTriSet (v₀, v₁, v₂) := by
      intro s hlo_s hhi_s
      let θ : ℝ := (s - t_a) / (t_b - t_a)
      have hθ01 : 0 ≤ θ ∧ θ ≤ 1 := by
        rcases lt_or_gt_of_ne hta_ne_tb with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at hlo_s
          rw [max_eq_right (le_of_lt hlt)] at hhi_s
          have hden : 0 < t_b - t_a := sub_pos.mpr hlt
          exact ⟨div_nonneg (by linarith) (le_of_lt hden),
            (div_le_one hden).mpr (by linarith)⟩
        · rw [min_eq_right (le_of_lt hgt)] at hlo_s
          rw [max_eq_left (le_of_lt hgt)] at hhi_s
          have hden : 0 < t_a - t_b := sub_pos.mpr hgt
          have hθ_eq : θ = (t_a - s) / (t_a - t_b) := by
            dsimp [θ]
            field_simp [ne_of_gt hden, sub_ne_zero.mpr (ne_of_lt hgt)]
            ring
          rw [hθ_eq]
          exact ⟨div_nonneg (by linarith) (le_of_lt hden),
            (div_le_one hden).mpr (by linarith)⟩
      have hs_aff : (1 - θ) * t_a + θ * t_b = s := by
        dsimp [θ]
        field_simp [sub_ne_zero.mpr hta_ne_tb.symm]
        ring
      have hϕ_s : ϕ j s = (1 - θ) • v_a + θ • v_b := by
        rw [← hs_aff, ← hϕ_aff j t_a t_b (1 - θ) θ (by ring), hva_ϕ, hvb_ϕ]
      rw [hϕ_s]
      exact (convex_convexHull ℝ _) (hv_in_d v_a hva_mem) (hv_in_d v_b hvb_mem)
        (by linarith [hθ01.2]) hθ01.1 (by ring)

    have hp_lo : f x_lo ∈ annTriSet (v₀, v₁, v₂) := by
      rw [hf_lo]
      exact hPtInTri s_lo hmin_le_slo (le_trans (le_of_lt (lt_trans hs_lo_mid hs_mid_hi)) hshi_le_max)
    have hp_hi : f x_hi ∈ annTriSet (v₀, v₁, v₂) := by
      rw [hf_hi]
      exact hPtInTri s_hi (le_trans hmin_le_slo (le_of_lt (lt_trans hs_lo_mid hs_mid_hi))) hshi_le_max
    exact (convex_convexHull ℝ _).segment_subset hp_lo hp_hi

  exact ⟨hCont, hPer, hRange, hMod4, hUnit, hSingleTri, hAngle⟩


theorem simple_poly_periodic_strip_calibration : ∀ (γ : ℝ → R3) (C : List R3) (hPos : 0 < C.length),
      3 ≤ C.length →
      C.Nodup →
      Continuous γ →
      (∀ x : ℝ, γ (x + 4) = γ x) →
      (∀ x₁ x₂ : ℝ, γ x₁ = γ x₂ ↔ ∃ q : ℤ, x₁ - x₂ = 4 * (q : ℝ)) →
      (⋃ i : Fin C.length,
        segment ℝ (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) = Set.range γ →
      (∀ i j : Fin C.length,
        let a₁ := C[i.val]'i.isLt
        let b₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos)
        let a₂ := C[j.val]'j.isLt
        let b₂ := C[(j.val + 1) % C.length]'(Nat.mod_lt _ hPos)
        segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ =
          convexHull ℝ (({a₁, b₁} : Set R3) ∩ {a₂, b₂})) →
      (∀ (i : Fin C.length) (k : ℤ),
        γ (k : ℝ) ∉ openSegment ℝ (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) →
      (∀ (i : Fin C.length) (k : ℤ) (a b : ℝ),
        let p := C[i.val]'i.isLt
        let q := C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos)
        a ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
        b ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
        γ a = p → γ b = q →
        γ '' Set.Ioo (min a b) (max a b) ⊆ openSegment ℝ p q →
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          γ ((1 - lam) * a + lam * b) = (1 - lam) • p + lam • q) →
      ∃ (x_seq : ℤ → ℝ) (ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧
        (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε * (x_seq m₂ - x_seq m₁)) ∧
        (∀ m : ℤ, x_seq (m + (C.length : ℤ)) = x_seq m + 4 * ε) ∧
        (∀ k : ℤ, ∃ m : ℤ, x_seq m = (k : ℝ)) ∧
        (∀ m : ℤ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          γ ((1 - lam) * x_seq m + lam * x_seq (m + 1)) =
            (1 - lam) • cycGet C hPos m + lam • cycGet C hPos (m + 1)) :=
by
  intro γ C hPos hLen3 hNodup hCont _hPer4 hMod4 hUnion hSegInter hAvoidInt hCondAff
  classical
  let M : ℕ := C.length
  have hM3 : 3 ≤ M := hLen3
  let vPt : Fin M → R3 := fun i => C[i.val]'i.isLt
  let nextIdx : Fin M → Fin M := fun i => ⟨(i.val + 1) % M, Nat.mod_lt _ hPos⟩
  let edgeSeg : Fin M → Set R3 := fun i => segment ℝ (vPt i) (vPt (nextIdx i))
  let edgeOpen : Fin M → Set R3 := fun i => openSegment ℝ (vPt i) (vPt (nextIdx i))
  let otherSegs : Fin M → Set R3 := fun i => ⋃ j ∈ Finset.univ.erase i, edgeSeg j

  have hVInj : Function.Injective vPt := by
    intro i j hij
    exact Fin.ext ((hNodup.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp hij)

  have hNextNe : ∀ i : Fin M, nextIdx i ≠ i := by
    intro i heq
    have hval : (i.val + 1) % M = i.val := congr_arg Fin.val heq
    have hi_lt : i.val < M := i.isLt
    by_cases hlast : i.val + 1 < M
    · rw [Nat.mod_eq_of_lt hlast] at hval
      omega
    · have hlast' : i.val + 1 = M := by omega
      rw [hlast', Nat.mod_self] at hval
      omega

  have hEndsNe : ∀ i : Fin M, vPt i ≠ vPt (nextIdx i) :=
    fun i h => hNextNe i (hVInj h).symm

  have hNotSubPair : ∀ i j : Fin M, j ≠ i →
      ¬ (({vPt i, vPt (nextIdx i)} : Set R3) ⊆ {vPt j, vPt (nextIdx j)}) := by
    intro i j hji hsub
    have hp_mem : vPt i ∈ ({vPt j, vPt (nextIdx j)} : Set R3) :=
      hsub (Set.mem_insert _ _)
    have hq_mem : vPt (nextIdx i) ∈ ({vPt j, vPt (nextIdx j)} : Set R3) :=
      hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases Set.mem_insert_iff.mp hp_mem with hp_j | hp_nj
    · exact hji (hVInj hp_j).symm
    · have hp_eq : vPt i = vPt (nextIdx j) := Set.mem_singleton_iff.mp hp_nj
      have hi_eq : i = nextIdx j := hVInj hp_eq
      have hi_val : i.val = (j.val + 1) % M := congr_arg Fin.val hi_eq
      rcases Set.mem_insert_iff.mp hq_mem with hq_j | hq_nj
      · have hj_eq : nextIdx i = j := hVInj hq_j
        have hj_val : (i.val + 1) % M = j.val := congr_arg Fin.val hj_eq
        have hi_lt : i.val < M := i.isLt
        have hj_lt : j.val < M := j.isLt
        by_cases hj1 : j.val + 1 < M <;> by_cases hi1 : i.val + 1 < M
        · rw [Nat.mod_eq_of_lt hj1] at hi_val
          rw [Nat.mod_eq_of_lt hi1] at hj_val
          omega
        · rw [Nat.mod_eq_of_lt hj1] at hi_val
          have hi1' : i.val + 1 = M := by omega
          rw [hi1', Nat.mod_self] at hj_val
          omega
        · have hj1' : j.val + 1 = M := by omega
          rw [hj1', Nat.mod_self] at hi_val
          rw [Nat.mod_eq_of_lt hi1] at hj_val
          omega
        · have hj1' : j.val + 1 = M := by omega
          rw [hj1', Nat.mod_self] at hi_val
          have hi1' : i.val + 1 = M := by omega
          omega
      · have hq_eq : vPt (nextIdx i) = vPt (nextIdx j) := Set.mem_singleton_iff.mp hq_nj
        exact hEndsNe i (hp_eq.trans hq_eq.symm)

  have hInterSub : ∀ i j : Fin M, j ≠ i →
      edgeSeg i ∩ edgeSeg j ⊆ ({vPt i, vPt (nextIdx i)} : Set R3) := by
    intro i j hji
    have hseg : edgeSeg i ∩ edgeSeg j =
        convexHull ℝ (({vPt i, vPt (nextIdx i)} : Set R3) ∩ {vPt j, vPt (nextIdx j)}) :=
      hSegInter i j
    rw [hseg]
    let S_ij : Set R3 := ({vPt i, vPt (nextIdx i)} : Set R3) ∩ {vPt j, vPt (nextIdx j)}
    change convexHull ℝ S_ij ⊆ _
    by_cases hp : vPt i ∈ ({vPt j, vPt (nextIdx j)} : Set R3)
    · have hnq : vPt (nextIdx i) ∉ ({vPt j, vPt (nextIdx j)} : Set R3) := by
        intro hq
        apply hNotSubPair i j hji
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact hp
        · rw [Set.mem_singleton_iff.mp hz']
          exact hq
      have hS : S_ij = {vPt i} := by
        ext z
        simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hz2⟩
          · rfl
          · exact False.elim (hnq (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz2))
        · rintro rfl
          exact ⟨Or.inl rfl, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp⟩
      rw [hS, convexHull_singleton]
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    · by_cases hq : vPt (nextIdx i) ∈ ({vPt j, vPt (nextIdx j)} : Set R3)
      · have hS : S_ij = {vPt (nextIdx i)} := by
          ext z
          simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hz2⟩
            · exact False.elim (hp (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz2))
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq⟩
        rw [hS, convexHull_singleton]
        exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · have hS : S_ij = ∅ := by
          ext z
          simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) hz2
          · exact hp (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz2)
          · exact hq (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz2)
        rw [hS, convexHull_empty]
        exact Set.empty_subset _

  have hSubEndpoints : ∀ i : Fin M,
      edgeSeg i ∩ otherSegs i ⊆ ({vPt i, vPt (nextIdx i)} : Set R3) := by
    intro i y ⟨hy_i, hy_other⟩
    simp only [otherSegs, Set.mem_iUnion] at hy_other
    rcases hy_other with ⟨j, hj_mem, hy_j⟩
    exact hInterSub i j (Finset.ne_of_mem_erase hj_mem) ⟨hy_i, hy_j⟩

  have hCoverRange : ∀ i : Fin M, edgeSeg i ∪ otherSegs i = Set.range γ := by
    intro i
    rw [← hUnion]
    ext y
    simp only [otherSegs, Set.mem_union, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (hy | ⟨j, _, hy⟩)
      · exact ⟨i, hy⟩
      · exact ⟨j, hy⟩
    · rintro ⟨j, hy⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl hy
      · exact Or.inr ⟨j, hji, hy⟩

  have hSegDecomp : ∀ i : Fin M,
      edgeSeg i = insert (vPt i) (insert (vPt (nextIdx i)) (edgeOpen i)) :=
    fun i => (insert_endpoints_openSegment ℝ (vPt i) (vPt (nextIdx i))).symm

  have hLeftNotOpen : ∀ i : Fin M, vPt i ∉ edgeOpen i :=
    fun i h => hEndsNe i (left_mem_openSegment_iff.mp h)

  have hRightNotOpen : ∀ i : Fin M, vPt (nextIdx i) ∉ edgeOpen i :=
    fun i h => hEndsNe i (right_mem_openSegment_iff.mp h)

  have hDisjOpenOther : ∀ i : Fin M, Disjoint (edgeOpen i) (otherSegs i) := by
    intro i
    rw [Set.disjoint_left]
    intro y hy_open hy_other
    have hy_ends : y ∈ ({vPt i, vPt (nextIdx i)} : Set R3) :=
      hSubEndpoints i ⟨openSegment_subset_segment ℝ _ _ hy_open, hy_other⟩
    rcases Set.mem_insert_iff.mp hy_ends with rfl | hy_q
    · exact hLeftNotOpen i hy_open
    · rw [Set.mem_singleton_iff.mp hy_q] at hy_open
      exact hRightNotOpen i hy_open

  have hClosedSeg : ∀ j : Fin M, IsClosed (edgeSeg j) := by
    intro j
    have hEqImg : edgeSeg j =
        (fun θ : ℝ => (1 - θ) • vPt j + θ • vPt (nextIdx j)) '' Set.Icc (0 : ℝ) 1 := by
      ext z
      simp only [edgeSeg, segment, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have ha' : a = 1 - b := by linarith
        rw [ha']
      · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
        exact ⟨1 - θ, θ, by linarith, h0, by ring, rfl⟩
    rw [hEqImg]
    exact (isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).isClosed

  have hClosedOther : ∀ i : Fin M, IsClosed (otherSegs i) :=
    fun i => isClosed_biUnion_finset (fun j _ => hClosedSeg j)

  have hInjUnit : ∀ k : ℤ, Set.InjOn γ (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨q, hq⟩ := (hMod4 x₁ x₂).mp hEq
    have hlo_r : (-1 : ℝ) < (q : ℝ) := by linarith [hx₁.1, hx₂.2]
    have hhi_r : (q : ℝ) < (1 : ℝ) := by linarith [hx₁.2, hx₂.1]
    have hlo_z : (-1 : ℤ) < q := by exact_mod_cast hlo_r
    have hhi_z : q < (1 : ℤ) := by exact_mod_cast hhi_r
    have hq0 : q = 0 := by omega
    rw [hq0, Int.cast_zero, mul_zero] at hq
    linarith

  have hConnOpen : ∀ (i : Fin M) (J : Set ℝ) (x₀ : ℝ),
      IsPreconnected J →
      x₀ ∈ J →
      γ x₀ ∈ edgeOpen i →
      (∀ x ∈ J, γ x ≠ vPt i ∧ γ x ≠ vPt (nextIdx i)) →
      ∀ x ∈ J, γ x ∈ edgeOpen i := by
    intro i J x₀ hPreJ hx₀ hγx₀ hAvoidEnds x₁ hx₁
    by_contra hx₁_not
    let F₁ : Set ℝ := γ ⁻¹' (edgeSeg i)
    let F₂ : Set ℝ := γ ⁻¹' (otherSegs i)
    have hF₁ : IsClosed F₁ := (hClosedSeg i).preimage hCont
    have hF₂ : IsClosed F₂ := (hClosedOther i).preimage hCont
    have hx₁_F1c : x₁ ∈ F₁ᶜ := by
      intro hx₁_F1
      have hmem : γ x₁ ∈ edgeSeg i := hx₁_F1
      rw [hSegDecomp i] at hmem
      rcases Set.mem_insert_iff.mp hmem with h1 | hmem'
      · exact (hAvoidEnds x₁ hx₁).1 h1
      · rcases Set.mem_insert_iff.mp hmem' with h2 | hopen
        · exact (hAvoidEnds x₁ hx₁).2 h2
        · exact hx₁_not hopen
    have hx₀_F2c : x₀ ∈ F₂ᶜ :=
      fun hx₀_F2 => Set.disjoint_left.mp (hDisjOpenOther i) hγx₀ hx₀_F2
    have hSubUV : J ⊆ F₂ᶜ ∪ F₁ᶜ := by
      intro z hz
      by_cases hz2 : z ∈ F₂
      · right
        intro hz1
        have hends : γ z ∈ ({vPt i, vPt (nextIdx i)} : Set R3) :=
          hSubEndpoints i ⟨hz1, hz2⟩
        rcases Set.mem_insert_iff.mp hends with h1 | h2
        · exact (hAvoidEnds z hz).1 h1
        · exact (hAvoidEnds z hz).2 (Set.mem_singleton_iff.mp h2)
      · exact Or.inl hz2
    obtain ⟨z, _, hz_F2c, hz_F1c⟩ :=
      hPreJ (F₂ᶜ) (F₁ᶜ) hF₂.isOpen_compl hF₁.isOpen_compl hSubUV
        ⟨x₀, hx₀, hx₀_F2c⟩ ⟨x₁, hx₁, hx₁_F1c⟩
    have hγz : γ z ∈ edgeSeg i ∪ otherSegs i := by
      rw [hCoverRange i]
      exact ⟨z, rfl⟩
    rcases hγz with h1 | h2
    · exact hz_F1c h1
    · exact hz_F2c h2

  have hEdgeCalib : ∀ i : Fin M, ∃ a b : ℝ,
      γ a = vPt i ∧
      γ b = vPt (nextIdx i) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - lam) * a + lam * b) = (1 - lam) • vPt i + lam • vPt (nextIdx i) := by
    intro i
    let p : R3 := vPt i
    let q : R3 := vPt (nextIdx i)
    let mid : R3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    have hMidOpen : mid ∈ edgeOpen i :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hMidRange : mid ∈ Set.range γ := by
      rw [← hCoverRange i]
      exact Or.inl (openSegment_subset_segment ℝ _ _ hMidOpen)
    obtain ⟨x₀, hγx₀⟩ := hMidRange
    have hx₀_open : γ x₀ ∈ edgeOpen i := by rwa [hγx₀]
    let k : ℤ := Int.floor x₀
    have hk_le : (k : ℝ) ≤ x₀ := Int.floor_le x₀
    have hx₀_lt : x₀ < (k : ℝ) + 1 := Int.lt_floor_add_one x₀
    have hx₀_le : x₀ ≤ (k : ℝ) + 1 := le_of_lt hx₀_lt
    have hExL : ∃ u_L ∈ Set.Icc (k : ℝ) x₀, γ u_L = p ∨ γ u_L = q := by
      by_contra hNoL
      have hAvoidL : ∀ x ∈ Set.Icc (k : ℝ) x₀, γ x ≠ p ∧ γ x ≠ q :=
        fun x hx => ⟨fun hp => hNoL ⟨x, hx, Or.inl hp⟩, fun hq => hNoL ⟨x, hx, Or.inr hq⟩⟩
      have hk_open : γ (k : ℝ) ∈ edgeOpen i :=
        hConnOpen i (Set.Icc (k : ℝ) x₀) x₀ isPreconnected_Icc ⟨hk_le, le_rfl⟩ hx₀_open
          hAvoidL (k : ℝ) ⟨le_rfl, hk_le⟩
      exact hAvoidInt i k hk_open
    have hExR : ∃ u_R ∈ Set.Icc x₀ ((k : ℝ) + 1), γ u_R = p ∨ γ u_R = q := by
      by_contra hNoR
      have hAvoidR : ∀ x ∈ Set.Icc x₀ ((k : ℝ) + 1), γ x ≠ p ∧ γ x ≠ q :=
        fun x hx => ⟨fun hp => hNoR ⟨x, hx, Or.inl hp⟩, fun hq => hNoR ⟨x, hx, Or.inr hq⟩⟩
      have hk1_open : γ ((k : ℝ) + 1) ∈ edgeOpen i :=
        hConnOpen i (Set.Icc x₀ ((k : ℝ) + 1)) x₀ isPreconnected_Icc ⟨le_rfl, hx₀_le⟩ hx₀_open
          hAvoidR ((k : ℝ) + 1) ⟨hx₀_le, le_rfl⟩
      have hk1_cast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [← hk1_cast] at hk1_open
      exact hAvoidInt i (k + 1) hk1_open
    obtain ⟨u_L, hu_L_mem, hu_L_pq⟩ := hExL
    obtain ⟨u_R, hu_R_mem, hu_R_pq⟩ := hExR
    have hγx₀_ne_p : γ x₀ ≠ p := by
      intro h
      have hopen : p ∈ edgeOpen i := h ▸ hx₀_open
      exact hLeftNotOpen i hopen
    have hγx₀_ne_q : γ x₀ ≠ q := by
      intro h
      have hopen : q ∈ edgeOpen i := h ▸ hx₀_open
      exact hRightNotOpen i hopen
    have hu_L_ne_x₀ : u_L ≠ x₀ := by
      rintro rfl
      rcases hu_L_pq with hp | hq
      · exact hγx₀_ne_p hp
      · exact hγx₀_ne_q hq
    have hu_R_ne_x₀ : u_R ≠ x₀ := by
      rintro rfl
      rcases hu_R_pq with hp | hq
      · exact hγx₀_ne_p hp
      · exact hγx₀_ne_q hq
    have hu_L_lt : u_L < x₀ := lt_of_le_of_ne hu_L_mem.2 hu_L_ne_x₀
    have hu_R_gt : x₀ < u_R := lt_of_le_of_ne hu_R_mem.1 hu_R_ne_x₀.symm
    have hu_L_unit : u_L ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨hu_L_mem.1, by linarith⟩
    have hu_R_unit : u_R ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith, hu_R_mem.2⟩
    have hu_LR_lt : u_L < u_R := lt_trans hu_L_lt hu_R_gt
    have hγ_LR_ne : γ u_L ≠ γ u_R :=
      fun hEq => (ne_of_lt hu_LR_lt) (hInjUnit k hu_L_unit hu_R_unit hEq)
    have hAssign : ∃ a b : ℝ,
        a ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) ∧
        b ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) ∧
        γ a = p ∧ γ b = q ∧
        min a b = u_L ∧ max a b = u_R ∧
        (a = u_L ∨ a = u_R) ∧ (b = u_L ∨ b = u_R) := by
      rcases hu_L_pq with hLp | hLq <;> rcases hu_R_pq with hRp | hRq
      · exfalso; exact hγ_LR_ne (hLp.trans hRp.symm)
      · exact ⟨u_L, u_R, hu_L_unit, hu_R_unit, hLp, hRq,
          min_eq_left (le_of_lt hu_LR_lt), max_eq_right (le_of_lt hu_LR_lt),
          Or.inl rfl, Or.inr rfl⟩
      · exact ⟨u_R, u_L, hu_R_unit, hu_L_unit, hRp, hLq,
          min_eq_right (le_of_lt hu_LR_lt), max_eq_left (le_of_lt hu_LR_lt),
          Or.inr rfl, Or.inl rfl⟩
      · exfalso; exact hγ_LR_ne (hLq.trans hRq.symm)
    obtain ⟨a, b, ha_unit, hb_unit, hγa, hγb, hmin_ab, hmax_ab, ha_or, hb_or⟩ := hAssign
    have hOpenSub : γ '' Set.Ioo (min a b) (max a b) ⊆ edgeOpen i := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hmin_ab, hmax_ab] at hx
      refine hConnOpen i (Set.Ioo u_L u_R) x₀ isPreconnected_Ioo ⟨hu_L_lt, hu_R_gt⟩ hx₀_open ?_ x hx
      intro z hz
      have hz_unit : z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨by linarith [hu_L_unit.1, hz.1], by linarith [hu_R_unit.2, hz.2]⟩
      have hz_ne_a : z ≠ a := by
        rcases ha_or with rfl | rfl <;> intro hEq <;> linarith [hz.1, hz.2]
      have hz_ne_b : z ≠ b := by
        rcases hb_or with rfl | rfl <;> intro hEq <;> linarith [hz.1, hz.2]
      exact ⟨fun hzp => hz_ne_a (hInjUnit k hz_unit ha_unit (hzp.trans hγa.symm)),
             fun hzq => hz_ne_b (hInjUnit k hz_unit hb_unit (hzq.trans hγb.symm))⟩
    exact ⟨a, b, hγa, hγb, hCondAff i k a b ha_unit hb_unit hγa hγb hOpenSub⟩

  let a_fn : Fin M → ℝ := fun i => Classical.choose (hEdgeCalib i)
  let b_fn : Fin M → ℝ := fun i => Classical.choose (Classical.choose_spec (hEdgeCalib i))
  have ha_spec : ∀ i : Fin M, γ (a_fn i) = vPt i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).1
  have hb_spec : ∀ i : Fin M, γ (b_fn i) = vPt (nextIdx i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).2.1
  have hab_aff : ∀ (i : Fin M), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      γ ((1 - lam) * a_fn i + lam * b_fn i) = (1 - lam) • vPt i + lam • vPt (nextIdx i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).2.2
  have hab_ne : ∀ i : Fin M, a_fn i ≠ b_fn i :=
    fun i hEq => hEndsNe i (by rw [← ha_spec i, ← hb_spec i, hEq])

  let δ : Fin M → ℝ := fun i => b_fn i - a_fn i
  have hδ_ne : ∀ i : Fin M, δ i ≠ 0 :=
    fun i => sub_ne_zero.mpr (hab_ne i).symm
  let pref : ℕ → ℝ := fun r =>
    a_fn ⟨0, hPos⟩ + ∑ j ∈ Finset.range r, (if hj : j < M then δ ⟨j, hj⟩ else 0)
  let S_tot : ℝ := ∑ j ∈ Finset.range M, (if hj : j < M then δ ⟨j, hj⟩ else 0)
  let x_seq : ℤ → ℝ := fun m =>
    pref (m % (M : ℤ)).toNat + ((m / (M : ℤ) : ℤ) : ℝ) * S_tot

  have hPref0 : pref 0 = a_fn ⟨0, hPos⟩ := by
    simp [pref]
  have hPrefM : pref M = a_fn ⟨0, hPos⟩ + S_tot := rfl
  have hPrefSucc : ∀ (r : ℕ) (hr : r < M), pref (r + 1) = pref r + δ ⟨r, hr⟩ := by
    intro r hr
    simp only [pref, Finset.sum_range_succ, hr, ↓reduceDIte]
    ring

  have hM_zpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hPos
  have hM_zne : (M : ℤ) ≠ 0 := ne_of_gt hM_zpos

  have hEdivMod : ∀ m : ℤ,
      let r : ℕ := (m % (M : ℤ)).toNat
      r < M ∧ (r : ℤ) = m % (M : ℤ) ∧ m = (r : ℤ) + (m / (M : ℤ)) * (M : ℤ) := by
    intro m
    dsimp only
    have hr0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m hM_zne
    have hr1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m hM_zpos
    have hcast : ((m % (M : ℤ)).toNat : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg hr0
    have hlt : (m % (M : ℤ)).toNat < M := by omega
    have hdiv : m % (M : ℤ) + (M : ℤ) * (m / (M : ℤ)) = m := Int.emod_add_mul_ediv m (M : ℤ)
    exact ⟨hlt, hcast, by linarith⟩

  have hPer_raw : ∀ m : ℤ, x_seq (m + (M : ℤ)) = x_seq m + S_tot := by
    intro m
    have hm1 : m + (M : ℤ) = m + 1 * (M : ℤ) := by ring
    have hmod : (m + (M : ℤ)) % (M : ℤ) = m % (M : ℤ) := by
      rw [hm1, Int.add_mul_emod_self_right]
    have hdiv : (m + (M : ℤ)) / (M : ℤ) = m / (M : ℤ) + 1 := by
      rw [hm1, Int.add_mul_ediv_right _ _ hM_zne]
    dsimp only [x_seq]
    rw [hmod, hdiv]
    push_cast
    ring

  have hStep_x : ∀ m : ℤ,
      let r : ℕ := (m % (M : ℤ)).toNat
      ∀ hr : r < M,
        ((m + 1) % (M : ℤ)).toNat = (r + 1) % M ∧
        x_seq (m + 1) - x_seq m = δ ⟨r, hr⟩ := by
    intro m r hr
    obtain ⟨_, hr_cast, hm_eq⟩ := hEdivMod m
    set d : ℤ := m / (M : ℤ)
    by_cases hr1 : r + 1 < M
    · have hm1 : m + 1 = ((r + 1 : ℕ) : ℤ) + d * (M : ℤ) := by
        push_cast; linarith
      have hr1_0 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
      have hr1_lt : ((r + 1 : ℕ) : ℤ) < (M : ℤ) := Nat.cast_lt.mpr hr1
      have hmod1 : (m + 1) % (M : ℤ) = ((r + 1 : ℕ) : ℤ) := by
        rw [hm1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr1_0 hr1_lt]
      have hdiv1 : (m + 1) / (M : ℤ) = d := by
        rw [hm1, Int.add_mul_ediv_right _ _ hM_zne, Int.ediv_eq_zero_of_lt hr1_0 hr1_lt, zero_add]
      have htoNat : ((m + 1) % (M : ℤ)).toNat = r + 1 := by
        rw [hmod1]; omega
      refine ⟨htoNat.trans (Nat.mod_eq_of_lt hr1).symm, ?_⟩
      change pref ((m + 1) % (M : ℤ)).toNat + (((m + 1) / (M : ℤ) : ℤ) : ℝ) * S_tot -
        (pref r + (d : ℝ) * S_tot) = δ ⟨r, hr⟩
      rw [htoNat, hdiv1, hPrefSucc r hr]
      ring
    · have hrM : r + 1 = M := by omega
      have hm1 : m + 1 = 0 + (d + 1) * (M : ℤ) := by
        have hMZ : ((r : ℤ) + 1) = (M : ℤ) := by exact_mod_cast hrM
        linarith
      have hmod1 : (m + 1) % (M : ℤ) = 0 := by
        rw [hm1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt le_rfl hM_zpos]
      have hdiv1 : (m + 1) / (M : ℤ) = d + 1 := by
        rw [hm1, Int.add_mul_ediv_right _ _ hM_zne, Int.ediv_eq_zero_of_lt le_rfl hM_zpos, zero_add]
      have htoNat : ((m + 1) % (M : ℤ)).toNat = 0 := by
        rw [hmod1]; rfl
      refine ⟨by rw [htoNat, hrM, Nat.mod_self], ?_⟩
      have hsumM : pref r + δ ⟨r, hr⟩ = a_fn ⟨0, hPos⟩ + S_tot := by
        rw [← hPrefSucc r hr, hrM, hPrefM]
      change pref ((m + 1) % (M : ℤ)).toNat + (((m + 1) / (M : ℤ) : ℤ) : ℝ) * S_tot -
        (pref r + (d : ℝ) * S_tot) = δ ⟨r, hr⟩
      rw [htoNat, hdiv1, hPref0]
      push_cast
      linarith [hsumM]

  have hPrefMod4 : ∀ r : ℕ, r ≤ M →
      ∃ Q : ℤ, pref r = a_fn ⟨r % M, Nat.mod_lt _ hPos⟩ + 4 * (Q : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have h0mod : (⟨0 % M, Nat.mod_lt _ hPos⟩ : Fin M) = ⟨0, hPos⟩ :=
        Fin.ext (Nat.zero_mod M)
      rw [hPref0, h0mod]
      simp
    | succ r ih =>
      intro hr1
      have hr : r < M := Nat.lt_of_succ_le hr1
      obtain ⟨Q_r, hQ_r⟩ := ih (le_of_lt hr)
      have hrmod : (⟨r % M, Nat.mod_lt _ hPos⟩ : Fin M) = ⟨r, hr⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hrmod] at hQ_r
      have hγ_eq : γ (b_fn ⟨r, hr⟩) = γ (a_fn ⟨(r + 1) % M, Nat.mod_lt _ hPos⟩) := by
        rw [hb_spec ⟨r, hr⟩, ha_spec ⟨(r + 1) % M, Nat.mod_lt _ hPos⟩]
      obtain ⟨q_r, hq_r⟩ := (hMod4 _ _).mp hγ_eq
      refine ⟨Q_r + q_r, ?_⟩
      rw [hPrefSucc r hr, hQ_r]
      dsimp only [δ]
      push_cast
      linarith

  obtain ⟨Q_tot, hQ_tot_raw⟩ := hPrefMod4 M le_rfl
  have hTotMod4 : S_tot = 4 * (Q_tot : ℝ) := by
    have hMmod : (⟨M % M, Nat.mod_lt _ hPos⟩ : Fin M) = ⟨0, hPos⟩ :=
      Fin.ext (Nat.mod_self M)
    rw [hPrefM, hMmod] at hQ_tot_raw
    linarith

  have hSegCalib : ∀ m : ℤ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      γ ((1 - lam) * x_seq m + lam * x_seq (m + 1)) =
        (1 - lam) • cycGet C hPos m + lam • cycGet C hPos (m + 1) := by
    intro m lam hlam
    set r : ℕ := (m % (M : ℤ)).toNat
    obtain ⟨hr, _, _⟩ := hEdivMod m
    obtain ⟨hNextMod, hDiff⟩ := hStep_x m hr
    obtain ⟨Q_r, hQ_r⟩ := hPrefMod4 r (le_of_lt hr)
    have hrmod : (⟨r % M, Nat.mod_lt _ hPos⟩ : Fin M) = ⟨r, hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    rw [hrmod] at hQ_r
    set d : ℤ := m / (M : ℤ)
    let N_m : ℤ := Q_r + d * Q_tot
    have hx_m : x_seq m = a_fn ⟨r, hr⟩ + 4 * (N_m : ℝ) := by
      change pref r + (d : ℝ) * S_tot = _
      rw [hQ_r, hTotMod4]
      dsimp only [N_m]
      push_cast
      ring
    have hx_m1 : x_seq (m + 1) = b_fn ⟨r, hr⟩ + 4 * (N_m : ℝ) := by
      have hd' : x_seq (m + 1) = x_seq m + (b_fn ⟨r, hr⟩ - a_fn ⟨r, hr⟩) := by
        linarith [hDiff]
      rw [hd', hx_m]
      ring
    have hγ_shift : γ ((1 - lam) * x_seq m + lam * x_seq (m + 1)) =
        γ ((1 - lam) * a_fn ⟨r, hr⟩ + lam * b_fn ⟨r, hr⟩) := by
      refine (hMod4 _ _).mpr ⟨N_m, ?_⟩
      rw [hx_m, hx_m1]
      ring
    have hCyc0 : vPt ⟨r, hr⟩ = cycGet C hPos m := rfl
    have hCyc1 : vPt (nextIdx ⟨r, hr⟩) = cycGet C hPos (m + 1) := by
      dsimp only [vPt, nextIdx, cycGet]
      congr 1
      exact hNextMod.symm
    rw [hγ_shift, hab_aff ⟨r, hr⟩ lam hlam, hCyc0, hCyc1]

  let Δ : ℤ → ℝ := fun m => x_seq (m + 1) - x_seq m
  have hΔ_eq : ∀ m : ℤ, ∀ hr : (m % (M : ℤ)).toNat < M,
      Δ m = δ ⟨(m % (M : ℤ)).toNat, hr⟩ :=
    fun m hr => (hStep_x m hr).2
  have hΔ_ne : ∀ m : ℤ, Δ m ≠ 0 := by
    intro m
    obtain ⟨hr, _, _⟩ := hEdivMod m
    rw [hΔ_eq m hr]
    exact hδ_ne _

  have hNoFold : ∀ m : ℤ,
      ¬ (0 < (x_seq m - x_seq (m + 1)) * (x_seq (m + 2) - x_seq (m + 1))) := by
    intro m hpos
    let u₁ : ℝ := x_seq m - x_seq (m + 1)
    let u₂ : ℝ := x_seq (m + 2) - x_seq (m + 1)
    have hu_prod : 0 < u₁ * u₂ := hpos
    let σ_s : ℝ := if 0 < u₁ then 1 else -1
    have hσ_sq : σ_s * σ_s = 1 := by
      dsimp only [σ_s]; split_ifs <;> norm_num
    have hσu₁ : 0 < σ_s * u₁ := by
      dsimp only [σ_s]
      split_ifs with h1
      · linarith
      · have hu1_ne : u₁ ≠ 0 := by
          dsimp only [u₁]
          intro h0
          exact hΔ_ne m (by dsimp only [Δ]; linarith)
        have hu1_neg : u₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hu1_ne
        linarith
    have hσu₂ : 0 < σ_s * u₂ := by
      have hprod' : 0 < (σ_s * u₁) * (σ_s * u₂) := by
        calc (0 : ℝ) < u₁ * u₂ := hu_prod
          _ = (σ_s * σ_s) * (u₁ * u₂) := by rw [hσ_sq, one_mul]
          _ = (σ_s * u₁) * (σ_s * u₂) := by ring
      nlinarith
    let t : ℝ := (1 / 2 : ℝ) * min (σ_s * u₁) (σ_s * u₂)
    have ht_pos : 0 < t := mul_pos (by norm_num) (lt_min hσu₁ hσu₂)
    have ht_le1 : 2 * t ≤ σ_s * u₁ := by
      have hm : min (σ_s * u₁) (σ_s * u₂) ≤ σ_s * u₁ := min_le_left _ _
      dsimp only [t]; linarith
    have ht_le2 : 2 * t ≤ σ_s * u₂ := by
      have hm : min (σ_s * u₁) (σ_s * u₂) ≤ σ_s * u₂ := min_le_right _ _
      dsimp only [t]; linarith
    let z : ℝ := x_seq (m + 1) + σ_s * t
    let μ₁ : ℝ := t / (σ_s * u₁)
    let lam₁ : ℝ := 1 - μ₁
    let lam₂ : ℝ := t / (σ_s * u₂)
    have hμ₁_0 : 0 < μ₁ := div_pos ht_pos hσu₁
    have hμ₁_1 : μ₁ < 1 := (div_lt_one hσu₁).mpr (by linarith)
    have hlam₁_0 : 0 < lam₁ := by dsimp only [lam₁]; linarith
    have hlam₁_1 : lam₁ < 1 := by dsimp only [lam₁]; linarith
    have hlam₂_0 : 0 < lam₂ := div_pos ht_pos hσu₂
    have hlam₂_1 : lam₂ < 1 := (div_lt_one hσu₂).mpr (by linarith)
    have hz1 : (1 - lam₁) * x_seq m + lam₁ * x_seq (m + 1) = z := by
      have hcancel : μ₁ * (σ_s * u₁) = t := div_mul_cancel₀ t (ne_of_gt hσu₁)
      calc (1 - lam₁) * x_seq m + lam₁ * x_seq (m + 1)
          = x_seq (m + 1) + μ₁ * u₁ := by dsimp only [lam₁, u₁]; ring
        _ = x_seq (m + 1) + σ_s * (μ₁ * (σ_s * u₁)) := by
            have : σ_s * (μ₁ * (σ_s * u₁)) = (σ_s * σ_s) * (μ₁ * u₁) := by ring
            rw [this, hσ_sq, one_mul]
        _ = z := by rw [hcancel]
    have hz2 : (1 - lam₂) * x_seq (m + 1) + lam₂ * x_seq (m + 1 + 1) = z := by
      have hcancel : lam₂ * (σ_s * u₂) = t := div_mul_cancel₀ t (ne_of_gt hσu₂)
      have hm2 : m + 1 + 1 = m + 2 := by omega
      rw [hm2]
      calc (1 - lam₂) * x_seq (m + 1) + lam₂ * x_seq (m + 2)
          = x_seq (m + 1) + lam₂ * u₂ := by dsimp only [u₂]; ring
        _ = x_seq (m + 1) + σ_s * (lam₂ * (σ_s * u₂)) := by
            have : σ_s * (lam₂ * (σ_s * u₂)) = (σ_s * σ_s) * (lam₂ * u₂) := by ring
            rw [this, hσ_sq, one_mul]
        _ = z := by rw [hcancel]
    obtain ⟨hr0, _, _⟩ := hEdivMod m
    obtain ⟨hr1, _, _⟩ := hEdivMod (m + 1)
    obtain ⟨hNext0, _⟩ := hStep_x m hr0
    obtain ⟨hNext1, _⟩ := hStep_x (m + 1) hr1
    let r₀ : Fin M := ⟨(m % (M : ℤ)).toNat, hr0⟩
    let r₁ : Fin M := ⟨((m + 1) % (M : ℤ)).toNat, hr1⟩
    have hr1_eq : r₁ = nextIdx r₀ := Fin.ext hNext0
    have hγz1 := hSegCalib m lam₁ ⟨le_of_lt hlam₁_0, le_of_lt hlam₁_1⟩
    rw [hz1] at hγz1
    have hCyc_m : cycGet C hPos m = vPt r₀ := rfl
    have hCyc_m1 : cycGet C hPos (m + 1) = vPt (nextIdx r₀) := by
      dsimp only [cycGet, vPt, nextIdx, r₀]
      congr 1
    have hγz_open0 : γ z ∈ edgeOpen r₀ := by
      rw [hγz1, hCyc_m, hCyc_m1]
      exact ⟨1 - lam₁, lam₁, by linarith, hlam₁_0, by ring, rfl⟩
    have hγz2 := hSegCalib (m + 1) lam₂ ⟨le_of_lt hlam₂_0, le_of_lt hlam₂_1⟩
    rw [hz2] at hγz2
    have hCyc_m1' : cycGet C hPos (m + 1) = vPt r₁ := rfl
    have hCyc_m2 : cycGet C hPos (m + 1 + 1) = vPt (nextIdx r₁) := by
      dsimp only [cycGet, vPt, nextIdx, r₁]
      congr 1
    have hγz_open1 : γ z ∈ edgeOpen r₁ := by
      rw [hγz2, hCyc_m1', hCyc_m2]
      exact ⟨1 - lam₂, lam₂, by linarith, hlam₂_0, by ring, rfl⟩
    have hγz_other0 : γ z ∈ otherSegs r₀ := by
      simp only [otherSegs, Set.mem_iUnion]
      refine ⟨r₁, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        openSegment_subset_segment ℝ _ _ hγz_open1⟩
      rw [hr1_eq]
      exact hNextNe r₀
    exact Set.disjoint_left.mp (hDisjOpenOther r₀) hγz_open0 hγz_other0

  let ε : ℝ := if 0 < Δ 0 then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]; split_ifs with h <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hε_sq : ε * ε = 1 := by
    rcases hε_cases with h | h <;> rw [h] <;> norm_num
  have hε_ne : ε ≠ 0 := by
    rcases hε_cases with h | h <;> rw [h] <;> norm_num
  have hε_Δ0 : 0 < ε * Δ 0 := by
    dsimp only [ε]
    split_ifs with h
    · linarith
    · have hlt : Δ 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hΔ_ne 0)
      linarith

  have hε_Δ_nat : ∀ n : ℕ, 0 < ε * Δ (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using hε_Δ0
    | succ n ih =>
      by_contra hnot
      have hne_prod : ε * Δ ((n : ℤ) + 1) ≠ 0 := mul_ne_zero hε_ne (hΔ_ne ((n : ℤ) + 1))
      have hneg : ε * Δ ((n : ℤ) + 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp (by push_cast at hnot; exact hnot)) hne_prod
      have hfold : 0 < (x_seq (n : ℤ) - x_seq ((n : ℤ) + 1)) *
          (x_seq ((n : ℤ) + 2) - x_seq ((n : ℤ) + 1)) := by
        have h1 : x_seq (n : ℤ) - x_seq ((n : ℤ) + 1) = -Δ (n : ℤ) := by dsimp [Δ]; ring
        have h2 : x_seq ((n : ℤ) + 2) - x_seq ((n : ℤ) + 1) = Δ ((n : ℤ) + 1) := by
          dsimp [Δ]; ring
        rw [h1, h2]
        have hprod_neg : (ε * Δ (n : ℤ)) * (ε * Δ ((n : ℤ) + 1)) < 0 :=
          mul_neg_of_pos_of_neg ih hneg
        have hid : (-Δ (n : ℤ)) * Δ ((n : ℤ) + 1) =
            -((ε * Δ (n : ℤ)) * (ε * Δ ((n : ℤ) + 1))) := by
          calc (-Δ (n : ℤ)) * Δ ((n : ℤ) + 1)
              = -(ε * ε) * (Δ (n : ℤ) * Δ ((n : ℤ) + 1)) := by rw [hε_sq]; ring
            _ = -((ε * Δ (n : ℤ)) * (ε * Δ ((n : ℤ) + 1))) := by ring
        linarith
      exact hNoFold (n : ℤ) hfold

  have hε_Δ_all : ∀ m : ℤ, 0 < ε * Δ m := by
    intro m
    set r : ℕ := (m % (M : ℤ)).toNat
    obtain ⟨hr, _, _⟩ := hEdivMod m
    have hr_mod : ((r : ℤ) % (M : ℤ)).toNat = r := by
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr)]
      omega
    have hr_lt : ((r : ℤ) % (M : ℤ)).toNat < M := by omega
    have hEqΔ : Δ m = Δ (r : ℤ) := by
      rw [hΔ_eq m hr, hΔ_eq (r : ℤ) hr_lt]
      congr 1
      exact Fin.ext hr_mod.symm
    rw [hEqΔ]
    exact hε_Δ_nat r

  let g : ℤ → ℝ := fun m => ε * x_seq m
  have hg_mono : StrictMono g := by
    refine strictMono_int_of_lt_succ fun m => ?_
    have hpos := hε_Δ_all m
    dsimp only [g, Δ] at hpos ⊢
    linarith

  have hMono_ε : ∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε * (x_seq m₂ - x_seq m₁) := by
    intro m₁ m₂ hm
    have hlt : g m₁ < g m₂ := hg_mono hm
    dsimp only [g] at hlt
    linarith

  let q_ε : ℤ := if ε = 1 then Q_tot else -Q_tot
  have hS_qε : S_tot = 4 * ε * (q_ε : ℝ) := by
    rw [hTotMod4]
    dsimp only [q_ε]
    split_ifs with h
    · rw [h]; ring
    · rcases hε_cases with h1 | hm1
      · exact False.elim (h h1)
      · rw [hm1]; push_cast; ring
  have hεS_qε : ε * S_tot = 4 * (q_ε : ℝ) := by
    calc ε * S_tot = (ε * ε) * (4 * (q_ε : ℝ)) := by rw [hS_qε]; ring
      _ = 4 * (q_ε : ℝ) := by rw [hε_sq, one_mul]
  have hqε_pos : 1 ≤ q_ε := by
    have hpos_M : 0 < ε * (x_seq (M : ℤ) - x_seq 0) := hMono_ε 0 (M : ℤ) hM_zpos
    have hdiff_M : x_seq (M : ℤ) - x_seq 0 = S_tot := by
      have hp := hPer_raw 0
      rw [zero_add] at hp
      linarith
    rw [hdiff_M, hεS_qε] at hpos_M
    have hqr : (0 : ℝ) < (q_ε : ℝ) := by linarith
    have hqz : (0 : ℤ) < q_ε := by exact_mod_cast hqr
    omega

  have hDiscreteIVT : ∀ (w : ℝ) (n : ℕ),
      1 ≤ n → g 0 < w → w < g (n : ℤ) →
      ∃ r : ℕ, r < n ∧ g (r : ℤ) ≤ w ∧ w < g ((r : ℤ) + 1) := by
    intro w n
    induction n with
    | zero => intro h1; omega
    | succ n ih =>
      intro _ hg0 hgn1
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, Nat.zero_lt_one, le_of_lt hg0, by simpa using hgn1⟩
      · have hn1 : 1 ≤ n := by omega
        rcases lt_or_ge w (g (n : ℤ)) with hlt | hge
        · obtain ⟨r, hr, hlo, hhi⟩ := ih hn1 hg0 hlt
          exact ⟨r, Nat.lt_succ_of_lt hr, hlo, hhi⟩
        · exact ⟨n, Nat.lt_succ_self n, hge, by push_cast at hgn1; exact hgn1⟩

  have hqε_le1 : q_ε ≤ 1 := by
    by_contra hgt1
    have hq2 : (2 : ℝ) ≤ (q_ε : ℝ) := by
      have h2z : 2 ≤ q_ε := by omega
      exact_mod_cast h2z
    let w_star : ℝ := g 0 + 4
    have hw_lo : g 0 < w_star := by dsimp only [w_star]; linarith
    have hw_hi : w_star < g (M : ℤ) := by
      have hgM : g (M : ℤ) = g 0 + 4 * (q_ε : ℝ) := by
        dsimp only [g]
        have hp := hPer_raw 0
        rw [zero_add] at hp
        rw [hp, mul_add, hεS_qε]
      dsimp only [w_star]
      linarith
    obtain ⟨r, hr, hgr_lo, hgr_hi⟩ := hDiscreteIVT w_star M (by omega) hw_lo hw_hi
    let z_star : ℝ := x_seq 0 + 4 * ε
    have hz_eq_εw : ε * w_star = z_star := by
      dsimp only [w_star, z_star, g]
      calc ε * (ε * x_seq 0 + 4) = (ε * ε) * x_seq 0 + 4 * ε := by ring
        _ = x_seq 0 + 4 * ε := by rw [hε_sq, one_mul]
    have hγ_x0 : γ (x_seq 0) = vPt ⟨0, hPos⟩ := by
      have h0 := hSegCalib 0 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, add_zero] at h0
      exact h0
    have hγ_zstar : γ z_star = vPt ⟨0, hPos⟩ := by
      have hmod_z : γ z_star = γ (x_seq 0) := by
        refine (hMod4 z_star (x_seq 0)).mpr ⟨if ε = 1 then 1 else -1, ?_⟩
        dsimp only [z_star]
        split_ifs with h
        · rw [h]; push_cast; ring
        · rcases hε_cases with h1 | hm1
          · exact False.elim (h h1)
          · rw [hm1]; push_cast; ring
      exact hmod_z.trans hγ_x0
    have hr_mod : ((r : ℤ) % (M : ℤ)).toNat = r := by
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr)]
      omega
    rcases lt_or_eq_of_le hgr_lo with hgr_lt | hgr_eq
    · let lam : ℝ := (w_star - g (r : ℤ)) / (g ((r : ℤ) + 1) - g (r : ℤ))
      have hden_pos : 0 < g ((r : ℤ) + 1) - g (r : ℤ) := by linarith
      have hlam0 : 0 < lam := div_pos (by linarith) hden_pos
      have hlam1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have hg_comb : (1 - lam) * g (r : ℤ) + lam * g ((r : ℤ) + 1) = w_star := by
        have hcancel : lam * (g ((r : ℤ) + 1) - g (r : ℤ)) = w_star - g (r : ℤ) :=
          div_mul_cancel₀ _ (ne_of_gt hden_pos)
        linarith
      have hx_comb : (1 - lam) * x_seq (r : ℤ) + lam * x_seq ((r : ℤ) + 1) = z_star := by
        calc (1 - lam) * x_seq (r : ℤ) + lam * x_seq ((r : ℤ) + 1)
            = (ε * ε) * ((1 - lam) * x_seq (r : ℤ) + lam * x_seq ((r : ℤ) + 1)) := by
                rw [hε_sq, one_mul]
          _ = ε * ((1 - lam) * g (r : ℤ) + lam * g ((r : ℤ) + 1)) := by
                dsimp only [g]; ring
          _ = z_star := by rw [hg_comb, hz_eq_εw]
      have hseg_r := hSegCalib (r : ℤ) lam ⟨le_of_lt hlam0, le_of_lt hlam1⟩
      rw [hx_comb, hγ_zstar] at hseg_r
      have hr_lt' : ((r : ℤ) % (M : ℤ)).toNat < M := by omega
      obtain ⟨hNext_r, _⟩ := hStep_x (r : ℤ) hr_lt'
      have hCyc_r0 : cycGet C hPos (r : ℤ) = vPt ⟨r, hr⟩ := by
        dsimp only [cycGet, vPt]
        congr 1
      have hCyc_r1 : cycGet C hPos ((r : ℤ) + 1) = vPt (nextIdx ⟨r, hr⟩) := by
        dsimp only [cycGet, vPt, nextIdx]
        congr 1
      have hv0_open : vPt ⟨0, hPos⟩ ∈ edgeOpen ⟨r, hr⟩ := by
        rw [hseg_r, hCyc_r0, hCyc_r1]
        exact ⟨1 - lam, lam, by linarith, hlam0, by ring, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0
        exact hLeftNotOpen ⟨0, hPos⟩ hv0_open
      · have hv0_other : vPt ⟨0, hPos⟩ ∈ otherSegs ⟨r, hr⟩ := by
          simp only [otherSegs, Set.mem_iUnion]
          refine ⟨⟨0, hPos⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            left_mem_segment ℝ _ _⟩
          intro hfin
          exact hr0 (congr_arg Fin.val hfin).symm
        exact Set.disjoint_left.mp (hDisjOpenOther ⟨r, hr⟩) hv0_open hv0_other
    · have hr_ne0 : r ≠ 0 := by
        rintro rfl
        rw [Nat.cast_zero] at hgr_eq
        linarith
      have hxr_eq : x_seq (r : ℤ) = z_star := by
        calc x_seq (r : ℤ) = (ε * ε) * x_seq (r : ℤ) := by rw [hε_sq, one_mul]
          _ = ε * g (r : ℤ) := by dsimp only [g]; ring
          _ = z_star := by rw [hgr_eq, hz_eq_εw]
      have hseg_r0 := hSegCalib (r : ℤ) 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, add_zero,
          hxr_eq, hγ_zstar] at hseg_r0
      have hCyc_r0 : cycGet C hPos (r : ℤ) = vPt ⟨r, hr⟩ := by
        dsimp only [cycGet, vPt]
        congr 1
      rw [hCyc_r0] at hseg_r0
      exact hr_ne0 (congr_arg Fin.val (hVInj hseg_r0.symm))

  have hqε_eq1 : q_ε = 1 := le_antisymm hqε_le1 hqε_pos
  have hS_eq : S_tot = 4 * ε := by
    rw [hS_qε, hqε_eq1, Int.cast_one, mul_one]
  have hPer_ε : ∀ m : ℤ, x_seq (m + (C.length : ℤ)) = x_seq m + 4 * ε := by
    intro m
    rw [← hS_eq]
    exact hPer_raw m

  have hSurj_int : ∀ k : ℤ, ∃ m : ℤ, x_seq m = (k : ℝ) := by
    intro k
    have hk_mem : γ (k : ℝ) ∈ ⋃ i : Fin C.length, edgeSeg i := by
      rw [hUnion]
      exact ⟨(k : ℝ), rfl⟩
    rw [Set.mem_iUnion] at hk_mem
    obtain ⟨i, hki⟩ := hk_mem
    rw [hSegDecomp i] at hki
    have hex_idx : ∃ idx : Fin M, γ (k : ℝ) = vPt idx := by
      rcases Set.mem_insert_iff.mp hki with h1 | hki'
      · exact ⟨i, h1⟩
      · rcases Set.mem_insert_iff.mp hki' with h2 | hopen
        · exact ⟨nextIdx i, h2⟩
        · exact False.elim (hAvoidInt i k hopen)
    obtain ⟨idx, hγ_idx⟩ := hex_idx
    have hidx_mod : ((idx.val : ℤ) % (M : ℤ)) = (idx.val : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr idx.isLt)
    have hidx_div : ((idx.val : ℤ) / (M : ℤ)) = 0 :=
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr idx.isLt)
    have hidx_toNat : ((idx.val : ℤ) % (M : ℤ)).toNat = idx.val := by
      rw [hidx_mod]; omega
    have hx_idx : x_seq (idx.val : ℤ) = pref idx.val := by
      dsimp only [x_seq]
      rw [hidx_toNat, hidx_div, Int.cast_zero, zero_mul, add_zero]
    have hγ_xidx : γ (x_seq (idx.val : ℤ)) = vPt idx := by
      have h0 := hSegCalib (idx.val : ℤ) 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul, add_zero] at h0
      have hCyc_idx : cycGet C hPos (idx.val : ℤ) = vPt idx := by
        dsimp only [cycGet, vPt]
        congr 1
      exact h0.trans hCyc_idx
    obtain ⟨q, hq⟩ := (hMod4 (k : ℝ) (x_seq (idx.val : ℤ))).mp (hγ_idx.trans hγ_xidx.symm)
    let q' : ℤ := if ε = 1 then q else -q
    let m : ℤ := (idx.val : ℤ) + q' * (M : ℤ)
    have hm_mod : (m % (M : ℤ)).toNat = idx.val := by
      dsimp only [m]
      rw [Int.add_mul_emod_self_right]
      exact hidx_toNat
    have hm_div : m / (M : ℤ) = q' := by
      dsimp only [m]
      rw [Int.add_mul_ediv_right _ _ hM_zne, hidx_div, zero_add]
    have hq'_S : (q' : ℝ) * S_tot = 4 * (q : ℝ) := by
      rw [hS_eq]
      dsimp only [q']
      split_ifs with h
      · rw [h]; ring
      · rcases hε_cases with h1 | hm1
        · exact False.elim (h h1)
        · rw [hm1]; push_cast; ring
    refine ⟨m, ?_⟩
    change pref (m % (M : ℤ)).toNat + ((m / (M : ℤ) : ℤ) : ℝ) * S_tot = (k : ℝ)
    rw [hm_mod, hm_div, ← hx_idx, hq'_S]
    linarith

  exact ⟨x_seq, ε, hε_cases, hMono_ε, hPer_ε, hSurj_int, hSegCalib⟩


theorem oriented_tri_surf_to_comb_surf_lift : ∀ (K : List AnnTri3) (C_out C_in : List R3),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      annNegTwoChi K = 0 →
      (∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w) →
      IsBdryCycleDecomposition K C_out C_in →
      ∃ (n_core : ℕ) (tris_core : List (CombTri n_core)) (pos_core : Fin n_core → R3)
        (cyc_in cyc_out : List (Fin n_core)),
        IsCombOrientedSurf2 n_core tris_core ∧
        combNegTwoChi n_core tris_core = 0 ∧
        combGeomEval pos_core '' combCarrier n_core tris_core = annSurfCarrier K ∧
        Set.InjOn (combGeomEval pos_core) (combCarrier n_core tris_core) ∧
        cyc_in.map pos_core = C_in ∧
        cyc_out.map pos_core = C_out ∧
        3 ≤ cyc_in.length ∧ 3 ≤ cyc_out.length ∧ cyc_in.Nodup ∧ cyc_out.Nodup ∧
        Disjoint ({v : Fin n_core | v ∈ cyc_in}) ({v : Fin n_core | v ∈ cyc_out}) ∧
        (combBdryEdges tris_core).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) :=
by
  intro K C_out C_in hKne hK_surf hK_chi hSkelConn hDecomp
  obtain ⟨hK_nodup, hEdgesK_nodup, hK_noncoll, hK_inter, hK_fans⟩ := hK_surf
  obtain ⟨hCout_len, hCin_len, hCout_nodup, hCin_nodup, hC_disj, hBdryK_perm⟩ := hDecomp

  
  
  
  let verts : List R3 := annSurfVerts K
  let n_core : ℕ := verts.length

  have hVerts_nodup : verts.Nodup :=
    @List.nodup_dedup R3 (Classical.decEq R3) _

  have hMem_verts : ∀ x : R3, x ∈ verts ↔ ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro x
    change x ∈ @List.dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have ht_verts : ∀ t ∈ K, t.1 ∈ verts ∧ t.2.1 ∈ verts ∧ t.2.2 ∈ verts := by
    intro t ht
    exact ⟨(hMem_verts t.1).mpr ⟨t, ht, Or.inl rfl⟩,
           (hMem_verts t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
           (hMem_verts t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩

  have hn_pos : 0 < n_core := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K hKne
    exact List.length_pos_of_mem (ht_verts t₀ ht₀).1

  let pos_core : Fin n_core → R3 := fun u => verts[u.val]'u.isLt

  have hPos_mem : ∀ u : Fin n_core, pos_core u ∈ verts :=
    fun u => List.getElem_mem u.isLt

  have hPos_inj : Function.Injective pos_core := by
    intro u₁ u₂ hEq
    exact Fin.ext ((hVerts_nodup.getElem_inj_iff (hi := u₁.isLt) (hj := u₂.isLt)).mp hEq)

  have hInj_pp : Function.Injective (Prod.map pos_core pos_core) :=
    hPos_inj.prodMap hPos_inj

  let idx : R3 → Fin n_core := fun x =>
    @dite (Fin n_core) (x ∈ verts) (Classical.propDecidable _)
      (fun hx =>
        let h := List.mem_iff_getElem.mp hx
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      (fun _ => ⟨0, hn_pos⟩)

  have hPos_idx : ∀ {x : R3}, x ∈ verts → pos_core (idx x) = x := by
    intro x hx
    dsimp only [idx, pos_core]
    simp only [hx, ↓reduceDIte]
    exact (Classical.choose_spec (List.mem_iff_getElem.mp hx)).2

  have hIdx_pos : ∀ u : Fin n_core, idx (pos_core u) = u :=
    fun u => hPos_inj (hPos_idx (hPos_mem u))

  have he_verts : ∀ e ∈ annDirEdges K, e.1 ∈ verts ∧ e.2 ∈ verts := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, hm⟩
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  have hArrow_verts : ∀ (v : R3) (p : R3 × R3),
      p ∈ annLinkArrows K v → p.1 ∈ verts ∧ p.2 ∈ verts := by
    intro v p hp
    rw [annLinkArrows, List.mem_filterMap] at hp
    rcases hp with ⟨t, ht, hopt⟩
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    split_ifs at hopt with hc1 hc2 hc3
    · injection hopt with hEq; subst hEq; exact ⟨h2, h3⟩
    · injection hopt with hEq; subst hEq; exact ⟨h3, h1⟩
    · injection hopt with hEq; subst hEq; exact ⟨h1, h2⟩

  have hCout_verts : ∀ x ∈ C_out, x ∈ verts := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    let i_fin : Fin C_out.length := ⟨i, hi⟩
    have hmem_cyc :
        (C_out[i], C_out[(i + 1) % C_out.length]'(Nat.mod_lt _ (by omega))) ∈
          cycleDirEdges C_out :=
      List.mem_map.mpr ⟨i_fin, List.mem_finRange i_fin, rfl⟩
    have hmem_bdry :
        (C_out[i], C_out[(i + 1) % C_out.length]'(Nat.mod_lt _ (by omega))) ∈
          annBdryEdges K :=
      hBdryK_perm.mem_iff.mpr (List.mem_append_left _ hmem_cyc)
    exact (he_verts _ (List.mem_of_mem_filter hmem_bdry)).1

  have hCin_verts : ∀ x ∈ C_in, x ∈ verts := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    let i_fin : Fin C_in.length := ⟨i, hi⟩
    have hmem_cyc :
        (C_in[i], C_in[(i + 1) % C_in.length]'(Nat.mod_lt _ (by omega))) ∈
          cycleDirEdges C_in :=
      List.mem_map.mpr ⟨i_fin, List.mem_finRange i_fin, rfl⟩
    have hmem_bdry :
        (C_in[i], C_in[(i + 1) % C_in.length]'(Nat.mod_lt _ (by omega))) ∈
          annBdryEdges K :=
      hBdryK_perm.mem_iff.mpr (List.mem_append_right _ hmem_cyc)
    exact (he_verts _ (List.mem_of_mem_filter hmem_bdry)).1

  let tris_core : List (CombTri n_core) := K.map fun t => (idx t.1, idx t.2.1, idx t.2.2)
  let cyc_in : List (Fin n_core) := C_in.map idx
  let cyc_out : List (Fin n_core) := C_out.map idx
  let mapTriPos : CombTri n_core → AnnTri3 :=
    fun τ => (pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2)

  have hTris_map : tris_core.map mapTriPos = K := by
    dsimp only [tris_core, mapTriPos]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id K]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    exact Prod.ext (hPos_idx h1) (Prod.ext (hPos_idx h2) (hPos_idx h3))

  have hCin_map : cyc_in.map pos_core = C_in := by
    dsimp only [cyc_in]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id C_in]
    exact List.map_congr_left fun x hx => hPos_idx (hCin_verts x hx)

  have hCout_map : cyc_out.map pos_core = C_out := by
    dsimp only [cyc_out]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id C_out]
    exact List.map_congr_left fun x hx => hPos_idx (hCout_verts x hx)

  have hDir_push : ∀ L : List (CombTri n_core),
      (combDirEdges L).map (Prod.map pos_core pos_core) = annDirEdges (L.map mapTriPos) := by
    intro L
    dsimp only [annDirEdges, combDirEdges, mapTriPos]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hDir_map : (combDirEdges tris_core).map (Prod.map pos_core pos_core) = annDirEdges K := by
    rw [hDir_push tris_core, hTris_map]

  have hDir_mem : ∀ e : Fin n_core × Fin n_core,
      (pos_core e.1, pos_core e.2) ∈ annDirEdges K ↔ e ∈ combDirEdges tris_core := by
    intro e
    rw [← hDir_map]
    exact List.mem_map_of_injective hInj_pp

  have hBdry_map :
      (combBdryEdges tris_core).map (Prod.map pos_core pos_core) = annBdryEdges K := by
    have hOuter : annBdryEdges K =
        ((combDirEdges tris_core).map (Prod.map pos_core pos_core)).filter
          (fun e => @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)) := by
      unfold annBdryEdges
      congr 1
      exact hDir_map.symm
    rw [hOuter, List.filter_map]
    unfold combBdryEdges
    congr 1
    refine List.filter_congr fun e _ => ?_
    dsimp only [Function.comp, Prod.map]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact not_congr (hDir_mem (e.2, e.1)).symm

  have hArrows_push : ∀ (L : List (CombTri n_core)) (v : Fin n_core),
      (combLinkArrows L v).map (Prod.map pos_core pos_core) =
        annLinkArrows (L.map mapTriPos) (pos_core v) := by
    intro L v
    dsimp only [combLinkArrows, annLinkArrows, mapTriPos]
    rw [List.map_filterMap, List.filterMap_map]
    refine List.filterMap_congr fun τ _ => ?_
    dsimp only [Function.comp]
    simp only [decide_eq_true_eq, hPos_inj.eq_iff]
    split_ifs <;> rfl

  have hArrows_map : ∀ v : Fin n_core,
      (combLinkArrows tris_core v).map (Prod.map pos_core pos_core) =
        annLinkArrows K (pos_core v) := by
    intro v
    rw [hArrows_push tris_core v, hTris_map]

  
  
  
  have hTris_ne : tris_core ≠ [] := by
    intro hNil
    have : K = [] := by rw [← hTris_map, hNil]; rfl
    exact hKne this

  have hTris_nodup : tris_core.Nodup :=
    List.Nodup.of_map mapTriPos (hTris_map.symm ▸ hK_nodup)

  have hDir_nodup : (combDirEdges tris_core).Nodup :=
    List.Nodup.of_map (Prod.map pos_core pos_core) (hDir_map.symm ▸ hEdgesK_nodup)

  have hTris_distinct : ∀ τ ∈ tris_core, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have ht_K : mapTriPos τ ∈ K := hTris_map ▸ List.mem_map_of_mem hτ
    have hnc := hK_noncoll (mapTriPos τ) ht_K
    dsimp only [mapTriPos] at hnc
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hnc
      have hSet : ({pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2} : Set R3) =
          {pos_core τ.2.1, pos_core τ.2.2} := by
        ext x; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ (pos_core τ.2.1) (pos_core τ.2.2)
    · intro hEq
      apply hnc
      have hSet : ({pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2} : Set R3) =
          {pos_core τ.1, pos_core τ.2.2} := by
        ext x; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ (pos_core τ.1) (pos_core τ.2.2)
    · intro hEq
      apply hnc
      have hSet : ({pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2} : Set R3) =
          {pos_core τ.1, pos_core τ.2.1} := by
        ext x; simp [hEq]; exact or_comm
      rw [hSet]
      exact collinear_pair ℝ (pos_core τ.1) (pos_core τ.2.1)

  have hVert_cov : ∀ v : Fin n_core, ∃ τ ∈ tris_core, v ∈ combTriFinset τ := by
    intro v
    rcases (hMem_verts (pos_core v)).mp (hPos_mem v) with ⟨t, ht, hcases⟩
    refine ⟨(idx t.1, idx t.2.1, idx t.2.2), List.mem_map_of_mem ht, ?_⟩
    dsimp only [combTriFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h1 | h2 | h3
    · left; rw [← h1, hIdx_pos v]
    · right; left; rw [← h2, hIdx_pos v]
    · right; right; rw [← h3, hIdx_pos v]

  have hFanCyc_map : ∀ (L_fin : List (Fin n_core)) (L_R3 : List R3),
      L_fin.map pos_core = L_R3 →
      (((List.finRange L_fin.length).map fun i =>
        (L_fin[i.val]'i.isLt,
         L_fin[(i.val + 1) % L_fin.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
        (Prod.map pos_core pos_core)) =
      (List.finRange L_R3.length).map fun i =>
        (L_R3[i.val]'i.isLt,
         L_R3[(i.val + 1) % L_R3.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    rintro L_fin _ rfl
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp

  have hFanLin_map : ∀ (L_fin : List (Fin n_core)) (L_R3 : List R3),
      L_fin.map pos_core = L_R3 →
      (((List.finRange (L_fin.length - 1)).map fun i =>
        (L_fin[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         L_fin[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).map
        (Prod.map pos_core pos_core)) =
      (List.finRange (L_R3.length - 1)).map fun i =>
        (L_R3[i.val]'(by omega), L_R3[i.val + 1]'(by omega)) := by
    rintro L_fin _ rfl
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp

  have hFans_comb : ∀ v : Fin n_core, IsValidCombFan (combLinkArrows tris_core v) v := by
    intro v
    obtain ⟨us_R3, hus_nd, hv_not, hBranch⟩ := hK_fans (pos_core v) (hPos_mem v)
    have hus_verts : ∀ w ∈ us_R3, w ∈ verts := by
      intro w hw
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
      rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
      · let j_fin : Fin us_R3.length := ⟨j, hj⟩
        have hmem_pair :
            (us_R3[j], us_R3[(j + 1) % us_R3.length]'(Nat.mod_lt _ (by omega))) ∈
              annLinkArrows K (pos_core v) :=
          hPerm_cyc.mem_iff.mpr (List.mem_map.mpr ⟨j_fin, List.mem_finRange j_fin, rfl⟩)
        exact (hArrow_verts (pos_core v) _ hmem_pair).1
      · by_cases hj_lt : j < us_R3.length - 1
        · let j_fin : Fin (us_R3.length - 1) := ⟨j, hj_lt⟩
          have hmem_pair : (us_R3[j], us_R3[j + 1]'(by omega)) ∈
              annLinkArrows K (pos_core v) :=
            hPerm_chn.mem_iff.mpr (List.mem_map.mpr ⟨j_fin, List.mem_finRange j_fin, rfl⟩)
          exact (hArrow_verts (pos_core v) _ hmem_pair).1
        · let jp_fin : Fin (us_R3.length - 1) := ⟨j - 1, by omega⟩
          have hmem_pair :
              (us_R3[j - 1]'(by omega), us_R3[(j - 1) + 1]'(by omega)) ∈
                annLinkArrows K (pos_core v) :=
            hPerm_chn.mem_iff.mpr (List.mem_map.mpr ⟨jp_fin, List.mem_finRange jp_fin, rfl⟩)
          have h2 := (hArrow_verts (pos_core v) _ hmem_pair).2
          simpa only [show j - 1 + 1 = j by omega] using h2
    let us : List (Fin n_core) := us_R3.map idx
    have hus_map : us.map pos_core = us_R3 := by
      dsimp only [us]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id us_R3]
      exact List.map_congr_left fun w hw => hPos_idx (hus_verts w hw)
    refine ⟨us, List.Nodup.of_map pos_core (hus_map.symm ▸ hus_nd), ?_, ?_⟩
    · intro hv_in
      exact hv_not (hus_map ▸ List.mem_map_of_mem hv_in)
    · rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
      · left
        refine ⟨by simpa [us] using hlen3, (List.map_perm_map_iff hInj_pp).mp ?_⟩
        rw [hArrows_map v, hFanCyc_map us us_R3 hus_map]
        exact hPerm_cyc
      · right
        refine ⟨by simpa [us] using hlen2, (List.map_perm_map_iff hInj_pp).mp ?_⟩
        rw [hArrows_map v, hFanLin_map us us_R3 hus_map]
        exact hPerm_chn

  have hTri_conn : ∀ u w : Fin n_core,
      Relation.ReflTransGen
        (fun a b => ∃ τ ∈ tris_core, a ∈ combTriFinset τ ∧ b ∈ combTriFinset τ) u w := by
    let R_K := fun x y : R3 => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K
    let R_tri := fun a b : Fin n_core =>
      ∃ τ ∈ tris_core, a ∈ combTriFinset τ ∧ b ∈ combTriFinset τ
    have hEdge_to_tri : ∀ a b : Fin n_core,
        (a, b) ∈ combDirEdges tris_core → R_tri a b ∧ R_tri b a := by
      intro a b hab
      rcases List.mem_flatMap.mp hab with ⟨τ, hτ, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩,
               ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩⟩
      · exact ⟨⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩,
               ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩⟩
      · exact ⟨⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩,
               ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩⟩
    have hLift : ∀ {x y : R3}, Relation.ReflTransGen R_K x y → x ∈ verts →
        y ∈ verts ∧ Relation.ReflTransGen R_tri (idx x) (idx y) := by
      intro x y hRT hx
      induction hRT with
      | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
      | @tail y' z' _ hyz ih =>
        obtain ⟨hy_v, hRT_tri⟩ := ih
        rcases hyz with h1 | h2
        · have hz_v : z' ∈ verts := (he_verts _ h1).2
          have hmem : (idx y', idx z') ∈ combDirEdges tris_core := by
            apply (hDir_mem (idx y', idx z')).mp
            simpa only [hPos_idx hy_v, hPos_idx hz_v] using h1
          exact ⟨hz_v, Relation.ReflTransGen.tail hRT_tri (hEdge_to_tri _ _ hmem).1⟩
        · have hz_v : z' ∈ verts := (he_verts _ h2).1
          have hmem : (idx z', idx y') ∈ combDirEdges tris_core := by
            apply (hDir_mem (idx z', idx y')).mp
            simpa only [hPos_idx hz_v, hPos_idx hy_v] using h2
          exact ⟨hz_v, Relation.ReflTransGen.tail hRT_tri (hEdge_to_tri _ _ hmem).2⟩
    intro u w
    have h := (hLift (hSkelConn (pos_core u) (hPos_mem u) (pos_core w) (hPos_mem w))
      (hPos_mem u)).2
    rwa [hIdx_pos u, hIdx_pos w] at h

  have hCombSurf : IsCombOrientedSurf2 n_core tris_core :=
    ⟨hTris_ne, hTris_nodup, hDir_nodup, hTris_distinct,
     fun v => ⟨hVert_cov v, hFans_comb v⟩, hTri_conn⟩

  
  
  
  have hSimpImg : ∀ s : Finset (Fin n_core),
      combGeomEval pos_core '' simplexCarrier n_core s =
        convexHull ℝ (pos_core '' (s : Set (Fin n_core))) := by
    intro s
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
      have hsum_s : ∑ i ∈ s, w i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)]
        exact hw1
      have heval_s : combGeomEval pos_core w = ∑ i ∈ s, w i • pos_core i := by
        dsimp only [combGeomEval]
        rw [← Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by rw [hws i hi, zero_smul])]
      rw [heval_s]
      exact (convex_convexHull ℝ (pos_core '' (s : Set (Fin n_core)))).sum_mem
        (fun i _ => hw0 i) hsum_s
        (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem pos_core hi))
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨i₀, hi₀, rfl⟩
        refine ⟨Pi.single i₀ (1 : ℝ), ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          by_cases h : i = i₀ <;> simp [h]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i hi
          have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
          simp [hne]
        · dsimp only [combGeomEval]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
      · rintro _ ⟨w₁, ⟨hw₁_0, hw₁_1, hw₁_s⟩, rfl⟩ _ ⟨w₂, ⟨hw₂_0, hw₂_1, hw₂_s⟩, rfl⟩ a b ha hb hab
        let w : Fin n_core → ℝ := fun i => a * w₁ i + b * w₂ i
        refine ⟨w, ⟨fun i => add_nonneg (mul_nonneg ha (hw₁_0 i)) (mul_nonneg hb (hw₂_0 i)),
          ?_, ?_⟩, ?_⟩
        · dsimp only [w]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_1, hw₂_1, mul_one]
          exact hab
        · intro i hi
          dsimp only [w]
          rw [hw₁_s i hi, hw₂_s i hi]
          ring
        · dsimp only [combGeomEval, w]
          simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

  have hTriSetImg : ∀ τ : CombTri n_core,
      pos_core '' (combTriFinset τ : Set (Fin n_core)) =
        ({pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2} : Set R3) := by
    intro τ
    ext y
    simp only [combTriFinset, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]

  have hTriCarrierImg : ∀ τ : CombTri n_core,
      combGeomEval pos_core '' simplexCarrier n_core (combTriFinset τ) =
        annTriSet (mapTriPos τ) := by
    intro τ
    rw [hSimpImg (combTriFinset τ), hTriSetImg τ]
    rfl

  have hCarrier_eq :
      combGeomEval pos_core '' combCarrier n_core tris_core = annSurfCarrier K := by
    ext y
    constructor
    · rintro ⟨w, ⟨τ, hτ, hw⟩, rfl⟩
      have hy_tri : combGeomEval pos_core w ∈ annTriSet (mapTriPos τ) := by
        rw [← hTriCarrierImg τ]
        exact Set.mem_image_of_mem _ hw
      exact ⟨mapTriPos τ, hTris_map ▸ List.mem_map_of_mem hτ, hy_tri⟩
    · rintro ⟨t, ht, hy⟩
      rcases List.mem_map.mp (hTris_map.symm ▸ ht) with ⟨τ, hτ, rfl⟩
      rw [← hTriCarrierImg τ] at hy
      rcases hy with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨τ, hτ, hw⟩, rfl⟩

  have hSingleSimpInj : ∀ τ ∈ tris_core,
      ∀ u ∈ simplexCarrier n_core (combTriFinset τ),
      ∀ v ∈ simplexCarrier n_core (combTriFinset τ),
        combGeomEval pos_core u = combGeomEval pos_core v → u = v := by
    intro τ hτ u ⟨hu0, hu1, hus⟩ v ⟨hv0, hv1, hvs⟩ heval
    obtain ⟨h12, h23, h31⟩ := hTris_distinct τ hτ
    have ht_K : mapTriPos τ ∈ K := hTris_map ▸ List.mem_map_of_mem hτ
    have hnc : ¬ Collinear ℝ ({pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2} : Set R3) :=
      hK_noncoll (mapTriPos τ) ht_K
    let p : Fin 3 → R3 := ![pos_core τ.1, pos_core τ.2.1, pos_core τ.2.2]
    have hAff : AffineIndependent ℝ p :=
      (affineIndependent_iff_not_collinear_set).mpr hnc
    have hnot1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin n_core)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h31.symm⟩
    have hnot2 : τ.2.1 ∉ ({τ.2.2} : Finset (Fin n_core)) := by
      simp only [Finset.mem_singleton]
      exact h23
    have hu_sum3 : u τ.1 + u τ.2.1 + u τ.2.2 = 1 := by
      have h := Finset.sum_subset (Finset.subset_univ (combTriFinset τ)) (fun i _ hi => hus i hi)
      rw [hu1] at h
      dsimp only [combTriFinset] at h
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, ← add_assoc] at h
      exact h
    have hv_sum3 : v τ.1 + v τ.2.1 + v τ.2.2 = 1 := by
      have h := Finset.sum_subset (Finset.subset_univ (combTriFinset τ)) (fun i _ hi => hvs i hi)
      rw [hv1] at h
      dsimp only [combTriFinset] at h
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, ← add_assoc] at h
      exact h
    have hu_eval3 :
        u τ.1 • pos_core τ.1 + u τ.2.1 • pos_core τ.2.1 + u τ.2.2 • pos_core τ.2.2 =
          combGeomEval pos_core u := by
      dsimp only [combGeomEval]
      rw [← Finset.sum_subset (Finset.subset_univ (combTriFinset τ))
        (fun i _ hi => by rw [hus i hi, zero_smul])]
      dsimp only [combTriFinset]
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, ← add_assoc]
    have hv_eval3 :
        v τ.1 • pos_core τ.1 + v τ.2.1 • pos_core τ.2.1 + v τ.2.2 • pos_core τ.2.2 =
          combGeomEval pos_core v := by
      dsimp only [combGeomEval]
      rw [← Finset.sum_subset (Finset.subset_univ (combTriFinset τ))
        (fun i _ hi => by rw [hvs i hi, zero_smul])]
      dsimp only [combTriFinset]
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, ← add_assoc]
    let δ : Fin 3 → ℝ := ![u τ.1 - v τ.1, u τ.2.1 - v τ.2.1, u τ.2.2 - v τ.2.2]
    have hp0 : p 0 = pos_core τ.1 := rfl
    have hp1 : p 1 = pos_core τ.2.1 := rfl
    have hp2 : p 2 = pos_core τ.2.2 := rfl
    have hδ_0 : δ 0 = u τ.1 - v τ.1 := rfl
    have hδ_1 : δ 1 = u τ.2.1 - v τ.2.1 := rfl
    have hδ_2 : δ 2 = u τ.2.2 - v τ.2.2 := rfl
    have hsum0 : ∑ k ∈ (Finset.univ : Finset (Fin 3)), δ k = 0 := by
      rw [Fin.sum_univ_three, hδ_0, hδ_1, hδ_2]
      linarith
    have hcomb0 : ∑ k ∈ (Finset.univ : Finset (Fin 3)), δ k • p k = 0 := by
      rw [Fin.sum_univ_three, hδ_0, hδ_1, hδ_2, hp0, hp1, hp2]
      simp only [sub_smul]
      calc (u τ.1 • pos_core τ.1 - v τ.1 • pos_core τ.1) +
            (u τ.2.1 • pos_core τ.2.1 - v τ.2.1 • pos_core τ.2.1) +
            (u τ.2.2 • pos_core τ.2.2 - v τ.2.2 • pos_core τ.2.2)
          = (u τ.1 • pos_core τ.1 + u τ.2.1 • pos_core τ.2.1 + u τ.2.2 • pos_core τ.2.2) -
            (v τ.1 • pos_core τ.1 + v τ.2.1 • pos_core τ.2.1 + v τ.2.2 • pos_core τ.2.2) := by
              abel
        _ = combGeomEval pos_core u - combGeomEval pos_core v := by rw [hu_eval3, hv_eval3]
        _ = 0 := by rw [heval, sub_self]
    have hδ0 := affineIndependent_iff.mp hAff Finset.univ δ hsum0 hcomb0 0 (Finset.mem_univ 0)
    have hδ1 := affineIndependent_iff.mp hAff Finset.univ δ hsum0 hcomb0 1 (Finset.mem_univ 1)
    have hδ2 := affineIndependent_iff.mp hAff Finset.univ δ hsum0 hcomb0 2 (Finset.mem_univ 2)
    rw [hδ_0] at hδ0
    rw [hδ_1] at hδ1
    rw [hδ_2] at hδ2
    have heq1 : u τ.1 = v τ.1 := by linarith
    have heq2 : u τ.2.1 = v τ.2.1 := by linarith
    have heq3 : u τ.2.2 = v τ.2.2 := by linarith
    funext i
    by_cases hi : i ∈ combTriFinset τ
    · simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact heq1
      · exact heq2
      · exact heq3
    · rw [hus i hi, hvs i hi]

  have hInjOn : Set.InjOn (combGeomEval pos_core) (combCarrier n_core tris_core) := by
    rintro w₁ ⟨τ₁, hτ₁, hw₁⟩ w₂ ⟨τ₂, hτ₂, hw₂⟩ heq
    let y : R3 := combGeomEval pos_core w₁
    have hy1 : y ∈ annTriSet (mapTriPos τ₁) := by
      rw [← hTriCarrierImg τ₁]
      exact Set.mem_image_of_mem _ hw₁
    have hy2 : y ∈ annTriSet (mapTriPos τ₂) := by
      change combGeomEval pos_core w₁ ∈ annTriSet (mapTriPos τ₂)
      rw [heq, ← hTriCarrierImg τ₂]
      exact Set.mem_image_of_mem _ hw₂
    have ht₁_K : mapTriPos τ₁ ∈ K := hTris_map ▸ List.mem_map_of_mem hτ₁
    have ht₂_K : mapTriPos τ₂ ∈ K := hTris_map ▸ List.mem_map_of_mem hτ₂
    have hy_inter : y ∈ annTriSet (mapTriPos τ₁) ∩ annTriSet (mapTriPos τ₂) := ⟨hy1, hy2⟩
    rw [hK_inter (mapTriPos τ₁) ht₁_K (mapTriPos τ₂) ht₂_K] at hy_inter
    dsimp only [mapTriPos] at hy_inter
    rw [← hTriSetImg τ₁, ← hTriSetImg τ₂, ← Set.image_inter hPos_inj,
        ← Finset.coe_inter, ← hSimpImg (combTriFinset τ₁ ∩ combTriFinset τ₂)] at hy_inter
    rcases hy_inter with ⟨w₀, ⟨hw₀_0, hw₀_1, hw₀_s⟩, hw₀_eval⟩
    have hw₀_in1 : w₀ ∈ simplexCarrier n_core (combTriFinset τ₁) :=
      ⟨hw₀_0, hw₀_1, fun i hi => hw₀_s i (fun h => hi (Finset.mem_inter.mp h).1)⟩
    have hw₀_in2 : w₀ ∈ simplexCarrier n_core (combTriFinset τ₂) :=
      ⟨hw₀_0, hw₀_1, fun i hi => hw₀_s i (fun h => hi (Finset.mem_inter.mp h).2)⟩
    have h10 : w₁ = w₀ := hSingleSimpInj τ₁ hτ₁ w₁ hw₁ w₀ hw₀_in1 hw₀_eval.symm
    have h02 : w₀ = w₂ := hSingleSimpInj τ₂ hτ₂ w₀ hw₀_in2 w₂ hw₂ (hw₀_eval.trans heq)
    exact h10.trans h02

  
  
  
  have hChi_comb : combNegTwoChi n_core tris_core = 0 := by
    have hLenT : tris_core.length = K.length := by simp [tris_core]
    have hLenB : (combBdryEdges tris_core).length = (annBdryEdges K).length := by
      rw [← hBdry_map, List.length_map]
    unfold combNegTwoChi
    rw [hLenT, hLenB]
    exact hK_chi

  have h3_in : 3 ≤ cyc_in.length := by simpa [cyc_in] using hCin_len
  have h3_out : 3 ≤ cyc_out.length := by simpa [cyc_out] using hCout_len
  have hNodup_in : cyc_in.Nodup := List.Nodup.of_map pos_core (hCin_map.symm ▸ hCin_nodup)
  have hNodup_out : cyc_out.Nodup := List.Nodup.of_map pos_core (hCout_map.symm ▸ hCout_nodup)

  have hDisj_cyc : Disjoint ({v : Fin n_core | v ∈ cyc_in}) ({v : Fin n_core | v ∈ cyc_out}) := by
    rw [Set.disjoint_left]
    intro v hvin hvout
    exact hC_disj (pos_core v)
      (hCout_map ▸ List.mem_map_of_mem hvout)
      (hCin_map ▸ List.mem_map_of_mem hvin)

  have hCycEdges_map : ∀ (L_fin : List (Fin n_core)) (C : List R3),
      L_fin.map pos_core = C →
      (cycEdgeList L_fin).map (Prod.map pos_core pos_core) = cycleDirEdges C := by
    rintro L_fin _ rfl
    refine List.ext_getElem (by simp [cycEdgeList, cycleDirEdges]) fun i h₁ h₂ => ?_
    simp [cycEdgeList, cycleDirEdges]

  have hPerm_bdry :
      (combBdryEdges tris_core).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) := by
    have hPerm_out_in :
        (combBdryEdges tris_core).Perm (cycEdgeList cyc_out ++ cycEdgeList cyc_in) := by
      apply (List.map_perm_map_iff hInj_pp).mp
      rw [hBdry_map, List.map_append,
          hCycEdges_map cyc_out C_out hCout_map,
          hCycEdges_map cyc_in C_in hCin_map]
      exact hBdryK_perm
    exact hPerm_out_in.trans List.perm_append_comm

  exact ⟨n_core, tris_core, pos_core, cyc_in, cyc_out,
    hCombSurf, hChi_comb, hCarrier_eq, hInjOn,
    hCin_map, hCout_map, h3_in, h3_out, hNodup_in, hNodup_out,
    hDisj_cyc, hPerm_bdry⟩


theorem core_annulus_seam_sync_and_comb_lifting : ∀ (β_out β_in Φ_col : R3 → R3) (c : ℝ) (K_core domTris_in domTris_out : List AnnTri3),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      K_core ≠ [] →
      IsOrientedTriSurf2 K_core →
      IsPreconnected (annSurfCarrier K_core) →
      annNegTwoChi K_core = 0 →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      annBdryCarrier K_core =
        (β_out '' {u : R3 | u ∈ plTorusBdry (57 / 128) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
        (β_in '' {v : R3 | v ∈ plTorusBdry (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}) →
      IsPAOnTriSurf domTris_in annModelIn
        (fun v => β_in (BraidClosure.mkR3 (v 0) c (v 2))) →
      IsPAOnTriSurf domTris_out annModelOut
        (fun u => β_out (BraidClosure.mkR3 (u 0) c (u 2))) →
      ∃ (domTris_in' domTris_out' : List AnnTri3)
        (n_core : ℕ) (tris_core : List (CombTri n_core)) (pos_core : Fin n_core → R3)
        (cyc_in cyc_out : List (Fin n_core)) (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
        (x_in x_out : ℤ → ℝ) (ε_out : ℝ),
        IsPAOnTriSurf domTris_in' annModelIn
          (fun v => β_in (BraidClosure.mkR3 (v 0) c (v 2))) ∧
        (∀ d ∈ domTris_in', 0 < annTriDet02 d) ∧
        IsPAOnTriSurf domTris_out' annModelOut
          (fun u => β_out (BraidClosure.mkR3 (u 0) c (u 2))) ∧
        (∀ d ∈ domTris_out', 0 < annTriDet02 d) ∧
        IsCombOrientedSurf2 n_core tris_core ∧
        combNegTwoChi n_core tris_core = 0 ∧
        combGeomEval pos_core '' combCarrier n_core tris_core = annSurfCarrier K_core ∧
        Set.InjOn (combGeomEval pos_core) (combCarrier n_core tris_core) ∧
        3 ≤ cyc_in.length ∧ 3 ≤ cyc_out.length ∧ cyc_in.Nodup ∧ cyc_out.Nodup ∧
        Disjoint ({v : Fin n_core | v ∈ cyc_in}) ({v : Fin n_core | v ∈ cyc_out}) ∧
        (combBdryEdges tris_core).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) ∧
        StrictMono x_in ∧
        (∀ m : ℤ, x_in (m + (cyc_in.length : ℤ)) = x_in m + 4) ∧
        (∀ k : ℤ, ∃ m : ℤ, x_in m = (k : ℝ)) ∧
        (ε_out = 1 ∨ ε_out = -1) ∧
        (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε_out * (x_out m₂ - x_out m₁)) ∧
        (∀ m : ℤ, x_out (m + (cyc_out.length : ℤ)) = x_out m + 4 * ε_out) ∧
        (∀ k : ℤ, ∃ m : ℤ, x_out m = (k : ℝ)) ∧
        (∀ m : ℤ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let p := modelCoreStripMap ((1 - lam) * x_in m + lam * x_in (m + 1), 0)
          β_in (BraidClosure.mkR3 (p 0) c (p 2)) =
            (1 - lam) • pos_core (cycGet cyc_in hIn m) +
            lam • pos_core (cycGet cyc_in hIn (m + 1))) ∧
        (∀ m : ℤ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let p := modelCoreStripMap ((1 - lam) * x_out m + lam * x_out (m + 1), 1)
          let hRev : 0 < cyc_out.reverse.length :=
            Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
          β_out (BraidClosure.mkR3 (p 0) c (p 2)) =
            (1 - lam) • pos_core (cycGet cyc_out.reverse hRev m) +
            lam • pos_core (cycGet cyc_out.reverse hRev (m + 1))) ∧
        (∀ x : ℝ,
          let p := modelCoreStripMap (x, 0)
          (modelTorusProj (Φ_col (β_in (BraidClosure.mkR3 (p 0) c (p 2))))).2 =
            QuotientAddGroup.mk (x / 4)) ∧
        (∀ x : ℝ,
          let p := modelCoreStripMap (x, 1)
          (modelTorusProj (Φ_col (β_out (BraidClosure.mkR3 (p 0) c (p 2))))).2 =
            QuotientAddGroup.mk (x / 4)) :=
by
  intro β_out β_in Φ_col c K_core domTris_in domTris_out
    hc hK_ne hK_surf hK_conn hK_chi
    hCont_out hInj_out hCont_in hInj_in hDisj
    hInv_out hInv_in hBdry hPA_in hPA_out
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  let ι_c : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) c (u 2)
  let g_in : R3 → R3 := fun v => β_in (ι_c v)
  let g_out : R3 → R3 := fun u => β_out (ι_c u)

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCont_ιc : Continuous ι_c := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [ι_c, BraidClosure.mkR3]
    · exact hCont_coord 0
    · exact continuous_const
    · exact hCont_coord 2

  have hClosedCube3 : IsClosed (closedCube3 3) := by
    have hEq : closedCube3 3 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 3} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube3 : IsCompact (closedCube3 3) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClosedCube3 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (3 : ℝ) ^ 2 := by
      intro i
      have hi : |x i| ≤ 3 := hx i
      nlinarith [abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    nlinarith [norm_nonneg x]

  have hConvLo : ∀ {α β a d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ d₁ → a ≤ d₂ →
      a ≤ α * d₁ + β * d₂ := by
    intro α β a d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * d₁ + β * d₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)

  have hConvHi : ∀ {α β b d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → d₁ ≤ b → d₂ ≤ b →
      α * d₁ + β * d₂ ≤ b := by
    intro α β b d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc α * d₁ + β * d₂
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩

  let frameSet : ℝ → ℝ → ℝ → Set R3 := fun r₁ r₂ y₀ =>
    {u : R3 | r₁ ≤ plTorusDist u ∧ plTorusDist u ≤ r₂ ∧ 0 ≤ u 0 ∧ u 1 = y₀}

  have hFrameProps : ∀ (r₁ r₂ y₀ : ℝ),
      1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 → |y₀| < 1 / 64 →
      (frameSet r₁ r₂ y₀).Nonempty ∧
      IsCompact (frameSet r₁ r₂ y₀) ∧
      IsPreconnected (frameSet r₁ r₂ y₀) := by
    intro r₁ r₂ y₀ hr₁ hr₁₂ hr₂ hy₀
    let B_E : Set R3 := {u : R3 | 2 + r₁ ≤ u 0 ∧ u 0 ≤ 2 + r₂ ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₀ ∧ -r₂ ≤ u 2 ∧ u 2 ≤ r₂}
    let B_N : Set R3 := {u : R3 | 2 - r₂ ≤ u 0 ∧ u 0 ≤ 2 + r₂ ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₀ ∧ r₁ ≤ u 2 ∧ u 2 ≤ r₂}
    let B_W : Set R3 := {u : R3 | 2 - r₂ ≤ u 0 ∧ u 0 ≤ 2 - r₁ ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₀ ∧ -r₂ ≤ u 2 ∧ u 2 ≤ r₂}
    let B_S : Set R3 := {u : R3 | 2 - r₂ ≤ u 0 ∧ u 0 ≤ 2 + r₂ ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₀ ∧ -r₂ ≤ u 2 ∧ u 2 ≤ -r₁}
    have hEqBoxes : frameSet r₁ r₂ y₀ = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext u
      simp only [frameSet, plTorusDist, B_E, B_N, B_W, B_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hd_lo, hd_hi, hu0_nonneg, hu1_eq⟩
        have h1 : |max (|u 0|) (|u 1|) - 2| ≤ r₂ :=
          le_trans (le_max_left _ _) hd_hi
        have h2 : |u 2| ≤ r₂ :=
          le_trans (le_max_right _ _) hd_hi
        have hm_lo : 2 - r₂ ≤ max (|u 0|) (|u 1|) := by
          linarith [(abs_le.mp h1).1]
        have hu1_lt : |u 1| < 1 / 64 := by rwa [hu1_eq]
        have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
          rcases max_choice (|u 0|) (|u 1|) with h | h
          · rw [h, abs_of_nonneg hu0_nonneg]
          · exfalso; linarith
        rw [hmax_u0] at hd_lo h1
        rcases abs_le.mp h1 with ⟨hu0_lo_sub, hu0_hi_sub⟩
        rcases abs_le.mp h2 with ⟨hu2_lo, hu2_hi⟩
        have hu0_lo : 2 - r₂ ≤ u 0 := by linarith
        have hu0_hi : u 0 ≤ 2 + r₂ := by linarith
        rcases le_max_iff.mp hd_lo with h0_big | h2_big
        · rcases le_abs.mp h0_big with hpos | hneg
          · left; left; left
            exact ⟨by linarith, hu0_hi, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
          · left; right
            exact ⟨hu0_lo, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
        · rcases le_abs.mp h2_big with hpos | hneg
          · left; left; right
            exact ⟨hu0_lo, hu0_hi, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hpos, hu2_hi⟩
          · right
            exact ⟨hu0_lo, hu0_hi, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, by linarith⟩
      · intro hu
        have hB : 2 - r₂ ≤ u 0 ∧ u 0 ≤ 2 + r₂ ∧ u 1 = y₀ ∧ -r₂ ≤ u 2 ∧ u 2 ≤ r₂ ∧
            (2 + r₁ ≤ u 0 ∨ r₁ ≤ u 2 ∨ u 0 ≤ 2 - r₁ ∨ u 2 ≤ -r₁) := by
          rcases hu with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b, Or.inl h0a⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b, Or.inr (Or.inl h2a)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b, Or.inr (Or.inr (Or.inl h0b))⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith, Or.inr (Or.inr (Or.inr h2b))⟩
        rcases hB with ⟨hu0_lo, hu0_hi, hu1_eq, hu2_lo, hu2_hi, hSide⟩
        have hu0_nonneg : 0 ≤ u 0 := by linarith
        have hu1_lt : |u 1| < 1 / 64 := by rwa [hu1_eq]
        have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
          rw [abs_of_nonneg hu0_nonneg]
          exact max_eq_left (by linarith)
        rw [hmax_u0]
        have hle_max : max (|u 0 - 2|) (|u 2|) ≤ r₂ :=
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hu2_lo, hu2_hi⟩)
        have hge_max : r₁ ≤ max (|u 0 - 2|) (|u 2|) := by
          rcases hSide with h0p | h2p | h0m | h2m
          · exact le_trans (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _)
          · exact le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _)
          · exact le_trans (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _)
          · exact le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _)
        exact ⟨hge_max, hle_max, hu0_nonneg, hu1_eq⟩
    have hp_NE_E : BraidClosure.mkR3 (2 + r₂) y₀ r₂ ∈ B_E := by
      dsimp [B_E, BraidClosure.mkR3]
      exact ⟨by linarith, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hp_NE_N : BraidClosure.mkR3 (2 + r₂) y₀ r₂ ∈ B_N := by
      dsimp [B_N, BraidClosure.mkR3]
      exact ⟨by linarith, le_rfl, le_rfl, le_rfl, hr₁₂, le_rfl⟩
    have hp_NW_N : BraidClosure.mkR3 (2 - r₂) y₀ r₂ ∈ B_N := by
      dsimp [B_N, BraidClosure.mkR3]
      exact ⟨le_rfl, by linarith, le_rfl, le_rfl, hr₁₂, le_rfl⟩
    have hp_NW_W : BraidClosure.mkR3 (2 - r₂) y₀ r₂ ∈ B_W := by
      dsimp [B_W, BraidClosure.mkR3]
      exact ⟨le_rfl, by linarith, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hp_SW_W : BraidClosure.mkR3 (2 - r₂) y₀ (-r₂) ∈ B_W := by
      dsimp [B_W, BraidClosure.mkR3]
      exact ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, by linarith⟩
    have hp_SW_S : BraidClosure.mkR3 (2 - r₂) y₀ (-r₂) ∈ B_S := by
      dsimp [B_S, BraidClosure.mkR3]
      exact ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, by linarith⟩
    have hNe : (frameSet r₁ r₂ y₀).Nonempty := by
      rw [hEqBoxes]
      exact ⟨BraidClosure.mkR3 (2 + r₂) y₀ r₂, Or.inl (Or.inl (Or.inl hp_NE_E))⟩
    have hPre : IsPreconnected (frameSet r₁ r₂ y₀) := by
      have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hEN : IsPreconnected (B_E ∪ B_N) :=
        hPE.union (BraidClosure.mkR3 (2 + r₂) y₀ r₂) hp_NE_E hp_NE_N hPN
      have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) :=
        hEN.union (BraidClosure.mkR3 (2 - r₂) y₀ r₂) (Or.inr hp_NW_N) hp_NW_W hPW
      have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
        hENW.union (BraidClosure.mkR3 (2 - r₂) y₀ (-r₂)) (Or.inr hp_SW_W) hp_SW_S hPS
      rwa [hEqBoxes]
    have hClosed : IsClosed (frameSet r₁ r₂ y₀) :=
      (isClosed_le continuous_const hCont_dist).inter
        ((isClosed_le hCont_dist continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 0)).inter
            (isClosed_eq (hCont_coord 1) continuous_const)))
    have hComp : IsCompact (frameSet r₁ r₂ y₀) := by
      refine IsCompact.of_isClosed_subset hCompactCube3 hClosed ?_
      intro u hu i
      rw [hEqBoxes] at hu
      have hB : 2 - r₂ ≤ u 0 ∧ u 0 ≤ 2 + r₂ ∧ u 1 = y₀ ∧ -r₂ ≤ u 2 ∧ u 2 ≤ r₂ := by
        rcases hu with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith⟩
      rcases hB with ⟨hu0_lo, hu0_hi, hu1_eq, hu2_lo, hu2_hi⟩
      fin_cases i
      · change |u 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 1| ≤ 3; rw [hu1_eq]; linarith [le_of_lt hy₀]
      · change |u 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hNe, hComp, hPre⟩

  have hEq_modIn : annModelIn = frameSet (19 / 64) (39 / 128) 0 := by
    ext v
    simp only [annModelIn, annModelMid, shellPieceAnn, plTorusShell, frameSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨_, hv0, _⟩, h19, _, hv1⟩, h39⟩
      exact ⟨h19, h39, hv0, hv1⟩
    · rintro ⟨h19, h39, hv0, hv1⟩
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, hv0, ?_⟩, h19, by linarith, hv1⟩, h39⟩
      rw [hv1, abs_zero]; norm_num

  have hEq_modOut : annModelOut = frameSet (57 / 128) (29 / 64) 0 := by
    ext u
    simp only [annModelOut, annModelMid, shellPieceAnn, plTorusShell, frameSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨_, hu0, _⟩, _, h29, hu1⟩, h57⟩
      exact ⟨h57, h29, hu0, hu1⟩
    · rintro ⟨h57, h29, hu0, hu1⟩
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, hu0, ?_⟩, by linarith, h29, hu1⟩, h57⟩
      rw [hu1, abs_zero]; norm_num

  let S_in_c : Set R3 := {v : R3 | v ∈ plTorusBdry (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}
  let S_out_c : Set R3 := {u : R3 | u ∈ plTorusBdry (57 / 128) ∧ 0 ≤ u 0 ∧ u 1 = c}

  have hEq_Sin : S_in_c = frameSet (39 / 128) (39 / 128) c := by
    ext v
    simp only [S_in_c, plTorusBdry, frameSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, h0, h1⟩ => ⟨le_of_eq h.symm, le_of_eq h, h0, h1⟩,
      fun ⟨hlo, hhi, h0, h1⟩ => ⟨le_antisymm hhi hlo, h0, h1⟩⟩

  have hEq_Sout : S_out_c = frameSet (57 / 128) (57 / 128) c := by
    ext u
    simp only [S_out_c, plTorusBdry, frameSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, h0, h1⟩ => ⟨le_of_eq h.symm, le_of_eq h, h0, h1⟩,
      fun ⟨hlo, hhi, h0, h1⟩ => ⟨le_antisymm hhi hlo, h0, h1⟩⟩

  obtain ⟨hNe_modIn, _, hPre_modIn⟩ :
      annModelIn.Nonempty ∧ IsCompact annModelIn ∧ IsPreconnected annModelIn := by
    rw [hEq_modIn]
    exact hFrameProps (19 / 64) (39 / 128) 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_zero]; norm_num)
  obtain ⟨hNe_modOut, _, hPre_modOut⟩ :
      annModelOut.Nonempty ∧ IsCompact annModelOut ∧ IsPreconnected annModelOut := by
    rw [hEq_modOut]
    exact hFrameProps (57 / 128) (29 / 64) 0 (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_zero]; norm_num)
  obtain ⟨hNe_Sin, hComp_Sin, hPre_Sin⟩ :
      S_in_c.Nonempty ∧ IsCompact S_in_c ∧ IsPreconnected S_in_c := by
    rw [hEq_Sin]
    exact hFrameProps (39 / 128) (39 / 128) c (by norm_num) le_rfl (by norm_num) hc_abs
  obtain ⟨hNe_Sout, hComp_Sout, hPre_Sout⟩ :
      S_out_c.Nonempty ∧ IsCompact S_out_c ∧ IsPreconnected S_out_c := by
    rw [hEq_Sout]
    exact hFrameProps (57 / 128) (57 / 128) c (by norm_num) le_rfl (by norm_num) hc_abs

  have hSub_Sin : S_in_c ⊆ plTorusShell (1 / 4) (5 / 16) := by
    intro v hv
    have hd : plTorusDist v = 39 / 128 := hv.1
    exact ⟨by linarith, by linarith⟩
  have hSub_Sout : S_out_c ⊆ plTorusShell (7 / 16) (1 / 2) := by
    intro u hu
    have hd : plTorusDist u = 57 / 128 := hu.1
    exact ⟨by linarith, by linarith⟩

  let Γ_in : Set R3 := β_in '' S_in_c
  let Γ_out : Set R3 := β_out '' S_out_c

  have hCl_Γin : IsClosed Γ_in :=
    (hComp_Sin.image_of_continuousOn (hCont_in.mono hSub_Sin)).isClosed
  have hCl_Γout : IsClosed Γ_out :=
    (hComp_Sout.image_of_continuousOn (hCont_out.mono hSub_Sout)).isClosed
  have hNe_Γin : Γ_in.Nonempty := hNe_Sin.image β_in
  have hNe_Γout : Γ_out.Nonempty := hNe_Sout.image β_out
  have hPre_Γin : IsPreconnected Γ_in := hPre_Sin.image β_in (hCont_in.mono hSub_Sin)
  have hPre_Γout : IsPreconnected Γ_out := hPre_Sout.image β_out (hCont_out.mono hSub_Sout)
  have hDisj_Γ : Disjoint Γ_out Γ_in :=
    hDisj.mono (Set.image_mono hSub_Sout) (Set.image_mono hSub_Sin)

  
  obtain ⟨domTris_in', hPA_in', hDet_in'⟩ :=
    planar_pa_tri_surf_orient_pos02 annModelIn domTris_in g_in
      hNe_modIn hPre_modIn (fun v hv => hv.1.2.2.2) hPA_in
  obtain ⟨domTris_out', hPA_out', hDet_out'⟩ :=
    planar_pa_tri_surf_orient_pos02 annModelOut domTris_out g_out
      hNe_modOut hPre_modOut (fun u hu => hu.1.2.2.2) hPA_out

  
  obtain ⟨markPts, hMark_inCorner, hMark_outCorner, hMark_inVert, hMark_outVert⟩ :
      ∃ markPts : List R3,
        (∀ j : Fin 4, g_in (modelCoreCornerIn j) ∈ markPts) ∧
        (∀ j : Fin 4, g_out (modelCoreCornerOut j) ∈ markPts) ∧
        (∀ v ∈ annSurfVerts domTris_in, g_in v ∈ markPts) ∧
        (∀ u ∈ annSurfVerts domTris_out, g_out u ∈ markPts) := by
    refine ⟨(List.finRange 4).map (fun j => g_in (modelCoreCornerIn j)) ++
        (List.finRange 4).map (fun j => g_out (modelCoreCornerOut j)) ++
        (annSurfVerts domTris_in).map g_in ++
        (annSurfVerts domTris_out).map g_out,
      fun j => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
      fun j => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
      fun v hv => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨v, hv, rfl⟩)))),
      fun u hu => List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩))⟩

  have hRefined : ∃ K_ref : List AnnTri3,
      K_ref ≠ [] ∧
      IsOrientedTriSurf2 K_ref ∧
      annSurfCarrier K_ref = annSurfCarrier K_core ∧
      annBdryCarrier K_ref = annBdryCarrier K_core ∧
      annNegTwoChi K_ref = 0 ∧
      (∀ y ∈ markPts, ∀ e ∈ annDirEdges K_ref, y ∉ openSegment ℝ e.1 e.2) := by
    let axisVec : Fin 3 → R3 := fun j =>
      if j.val = 0 then BraidClosure.mkR3 1 0 0
      else if j.val = 1 then BraidClosure.mkR3 0 1 0
      else BraidClosure.mkR3 0 0 1
    have h_inner_axis : ∀ (i : Fin 3) (z : R3), inner ℝ (axisVec i) z = z i := by
      intro i z
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i
      · change z 0 * 1 + z 1 * 0 + z 2 * 0 = z 0; ring
      · change z 0 * 0 + z 1 * 1 + z 2 * 0 = z 1; ring
      · change z 0 * 0 + z 1 * 0 + z 2 * 1 = z 2; ring
    let planesOfPt : R3 → List (R3 × ℝ) := fun y =>
      (List.finRange 3).map (fun i => (axisVec i, y i))
    obtain ⟨planes_seam, hPlanes_mem⟩ : ∃ planes_seam : List (R3 × ℝ),
        ∀ y ∈ markPts, ∀ i : Fin 3, (axisVec i, y i) ∈ planes_seam :=
      ⟨markPts.flatMap planesOfPt, fun y hy i =>
        List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩⟩
    have hCut := cut_surf_by_planes_preserves_surf_and_chi planes_seam K_core hK_surf
    dsimp only at hCut
    obtain ⟨K_ref, hK_ref_eq⟩ : ∃ K_ref : List AnnTri3,
        K_ref = cutSurfByPlanes planes_seam K_core := ⟨_, rfl⟩
    rw [← hK_ref_eq] at hCut
    clear hK_ref_eq
    obtain ⟨hNe_ref_imp, hSurf_ref, hCar_ref, hBdry_ref, hChi_ref, _, hPlanes_ref⟩ := hCut
    refine ⟨K_ref, hNe_ref_imp hK_ne, hSurf_ref, hCar_ref, hBdry_ref,
      hChi_ref.trans hK_chi, ?_⟩
    intro y hy e he hy_open
    obtain ⟨t', ht', he_t⟩ : ∃ t' ∈ K_ref,
        e = (t'.1, t'.2.1) ∨ e = (t'.2.1, t'.2.2) ∨ e = (t'.2.2, t'.1) := by
      rcases List.mem_flatMap.mp he with ⟨t', ht', hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact ⟨t', ht', hm⟩
    have hnc : ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := hSurf_ref.2.2.1 t' ht'
    have he_mem : e.1 ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧
        e.2 ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ e.1 ≠ e.2 := by
      rcases he_t with rfl | rfl | rfl
      · refine ⟨by simp only [Set.mem_insert_iff, true_or],
          by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true],
          fun h => hnc ?_⟩
        dsimp only at h
        have hset : ({t'.1, t'.2.1, t'.2.2} : Set R3) = {t'.1, t'.2.2} := by
          rw [← h, Set.insert_idem]
        rw [hset]; exact collinear_pair ℝ _ _
      · refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true],
          by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true],
          fun h => hnc ?_⟩
        dsimp only at h
        have hset : ({t'.1, t'.2.1, t'.2.2} : Set R3) = {t'.1, t'.2.1} := by
          rw [← h, Set.pair_eq_singleton]
        rw [hset]; exact collinear_pair ℝ _ _
      · refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true],
          by simp only [Set.mem_insert_iff, true_or],
          fun h => hnc ?_⟩
        dsimp only at h
        have hset : ({t'.1, t'.2.1, t'.2.2} : Set R3) = {t'.1, t'.2.1} := by
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]
          tauto
        rw [hset]; exact collinear_pair ℝ _ _
    rcases he_mem with ⟨he1_v, he2_v, hne_e⟩
    have he1_tri : e.1 ∈ annTriSet t' := subset_convexHull ℝ _ he1_v
    have he2_tri : e.2 ∈ annTriSet t' := subset_convexHull ℝ _ he2_v
    have h_ex_coord : ∃ i : Fin 3, e.1 i ≠ e.2 i := by
      by_contra h
      apply hne_e
      ext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi_ne⟩ := h_ex_coord
    have hside := hPlanes_ref t' ht' (axisVec i, y i) (hPlanes_mem y hy i)
    rcases hy_open with ⟨α, β, hα, hβ, hαβ, hy_eq⟩
    have hy_i : y i = α * e.1 i + β * e.2 i := by
      rw [← hy_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hStrict_lo_hi : (e.1 i < y i ∧ y i < e.2 i) ∨ (e.2 i < y i ∧ y i < e.1 i) := by
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · left
        have hpa : 0 < β * (e.2 i - e.1 i) := mul_pos hβ (sub_pos.mpr hlt)
        have hpb : 0 < α * (e.2 i - e.1 i) := mul_pos hα (sub_pos.mpr hlt)
        have ha1 : (α + β) * e.1 i = e.1 i := by rw [hαβ, one_mul]
        have hb1 : (α + β) * e.2 i = e.2 i := by rw [hαβ, one_mul]
        exact ⟨by linarith, by linarith⟩
      · right
        have hpa : 0 < α * (e.1 i - e.2 i) := mul_pos hα (sub_pos.mpr hgt)
        have hpb : 0 < β * (e.1 i - e.2 i) := mul_pos hβ (sub_pos.mpr hgt)
        have ha1 : (α + β) * e.1 i = e.1 i := by rw [hαβ, one_mul]
        have hb1 : (α + β) * e.2 i = e.2 i := by rw [hαβ, one_mul]
        exact ⟨by linarith, by linarith⟩
    rcases hside with hle | hge
    · have h1 : e.1 i ≤ y i := by simpa only [h_inner_axis i] using hle e.1 he1_tri
      have h2 : e.2 i ≤ y i := by simpa only [h_inner_axis i] using hle e.2 he2_tri
      rcases hStrict_lo_hi with ⟨_, hlt2⟩ | ⟨_, hlt1⟩ <;> linarith
    · have h1 : y i ≤ e.1 i := by simpa only [h_inner_axis i] using hge e.1 he1_tri
      have h2 : y i ≤ e.2 i := by simpa only [h_inner_axis i] using hge e.2 he2_tri
      rcases hStrict_lo_hi with ⟨hlt1, _⟩ | ⟨hlt2, _⟩ <;> linarith
  obtain ⟨K_ref, hNe_ref, hSurf_ref, hCar_ref, hBdry_ref, hChi_ref0, hMarkAvoid_ref⟩ := hRefined

  
  obtain ⟨hSkel_ref, C₀, C₁, hDecomp_ref⟩ :=
    tri_surf_two_bdry_cycles_and_skel_conn K_ref Γ_out Γ_in
      hNe_ref hSurf_ref (hCar_ref.symm ▸ hK_conn)
      hCl_Γout hCl_Γin hNe_Γout hNe_Γin hPre_Γout hPre_Γin hDisj_Γ
      (hBdry_ref.trans hBdry)

  let cycCarrier : List R3 → Set R3 := fun C =>
    if hPos : 0 < C.length then
      ⋃ i : Fin C.length,
        segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))
    else ∅

  have hCycCarrierProps : ∀ C : List R3, 0 < C.length →
      (cycCarrier C).Nonempty ∧ IsPreconnected (cycCarrier C) := by
    intro C hPos
    have hEqC : cycCarrier C = ⋃ i : Fin C.length,
        segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos)) := by
      simp only [cycCarrier, hPos, ↓reduceDIte]
    rw [hEqC]
    have hNe : (⋃ i : Fin C.length,
        segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))).Nonempty :=
      ⟨C[0]'hPos, Set.mem_iUnion.mpr ⟨⟨0, hPos⟩, left_mem_segment ℝ _ _⟩⟩
    have hPref : ∀ m : ℕ, m < C.length →
        IsPreconnected (⋃ (i : Fin C.length) (_ : i.val ≤ m),
          segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) := by
      intro m hm
      induction m with
      | zero =>
        have hEq0 : (⋃ (i : Fin C.length) (_ : i.val ≤ 0),
            segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) =
            segment ℝ (C[0]'hPos) (C[1 % C.length]'(Nat.mod_lt _ hPos)) := by
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, hi, hx⟩
            have hi0 : i = ⟨0, hPos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
            subst hi0
            exact hx
          · intro hx
            exact ⟨⟨0, hPos⟩, le_rfl, hx⟩
        rw [hEq0]
        exact (convex_segment _ _).isPreconnected
      | succ k ih =>
        have hk_lt : k < C.length := Nat.lt_of_succ_lt hm
        let P_k := ⋃ (i : Fin C.length) (_ : i.val ≤ k),
          segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))
        let S_k1 := segment ℝ (C[k + 1]'hm) (C[(k + 2) % C.length]'(Nat.mod_lt _ hPos))
        have hEqS : (⋃ (i : Fin C.length) (_ : i.val ≤ k + 1),
            segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) =
            P_k ∪ S_k1 := by
          ext x
          simp only [P_k, S_k1, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.of_le_succ hi with hle | heq
            · exact Or.inl ⟨i, hle, hx⟩
            · have hik : i = ⟨k + 1, hm⟩ := Fin.ext heq
              subst hik
              exact Or.inr hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
            · exact ⟨⟨k + 1, hm⟩, le_rfl, hx⟩
        rw [hEqS]
        refine (ih hk_lt).union (C[k + 1]'hm) ?_ (left_mem_segment ℝ _ _)
          (convex_segment _ _).isPreconnected
        simp only [P_k, Set.mem_iUnion]
        refine ⟨⟨k, hk_lt⟩, le_rfl, ?_⟩
        have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hm
        have hget : C[(k + 1) % C.length]'(Nat.mod_lt _ hPos) = C[k + 1]'hm := by
          simp only [hmod]
        rw [hget]
        exact right_mem_segment ℝ _ _
    have hAll : (⋃ i : Fin C.length,
        segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) =
        ⋃ (i : Fin C.length) (_ : i.val ≤ C.length - 1),
          segment ℝ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos)) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hx⟩ => ⟨i, by omega, hx⟩, fun ⟨i, _, hx⟩ => ⟨i, hx⟩⟩
    refine ⟨hNe, ?_⟩
    rw [hAll]
    exact hPref (C.length - 1) (by omega)

  have hPreconnSplit : ∀ {S A B : Set R3},
      IsPreconnected S → IsClosed A → IsClosed B → Disjoint A B → S ⊆ A ∪ B →
      S ⊆ A ∨ S ⊆ B := by
    intro S A B hPre hClA hClB hDisjAB hSub
    by_contra h
    rw [not_or, Set.not_subset, Set.not_subset] at h
    rcases h with ⟨⟨x, hxS, hxNotA⟩, ⟨y, hyS, hyNotB⟩⟩
    have hxB : x ∈ B := (hSub hxS).resolve_left hxNotA
    have hyA : y ∈ A := (hSub hyS).resolve_right hyNotB
    have hSubOpen : S ⊆ Bᶜ ∪ Aᶜ := by
      intro z hz
      rcases hSub hz with hzA | hzB
      · exact Or.inl (Set.disjoint_left.mp hDisjAB hzA)
      · exact Or.inr (Set.disjoint_right.mp hDisjAB hzB)
    obtain ⟨z, hzS, hzBc, hzAc⟩ := hPre Bᶜ Aᶜ hClB.isOpen_compl hClA.isOpen_compl hSubOpen
      ⟨y, hyS, Set.disjoint_left.mp hDisjAB hyA⟩
      ⟨x, hxS, Set.disjoint_right.mp hDisjAB hxB⟩
    rcases hSub hzS with hzA | hzB
    · exact hzAc hzA
    · exact hzBc hzB

  have hBdryEqCyc : cycCarrier C₀ ∪ cycCarrier C₁ = Γ_out ∪ Γ_in := by
    have hPos0 : 0 < C₀.length := by linarith [hDecomp_ref.1]
    have hPos1 : 0 < C₁.length := by linarith [hDecomp_ref.2.1]
    rw [← hBdry, ← hBdry_ref]
    ext y
    simp only [cycCarrier, hPos0, hPos1, ↓reduceDIte, Set.mem_union, Set.mem_iUnion,
      annBdryCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, hy⟩ | ⟨i, hy⟩)
      · refine ⟨(C₀[i.val]'i.isLt, C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ hPos0)), ?_, hy⟩
        exact hDecomp_ref.2.2.2.2.2.mem_iff.mpr
          (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
      · refine ⟨(C₁[i.val]'i.isLt, C₁[(i.val + 1) % C₁.length]'(Nat.mod_lt _ hPos1)), ?_, hy⟩
        exact hDecomp_ref.2.2.2.2.2.mem_iff.mpr
          (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
    · rintro ⟨e, he, hy⟩
      rcases List.mem_append.mp (hDecomp_ref.2.2.2.2.2.mem_iff.mp he) with he0 | he1
      · rcases List.mem_map.mp he0 with ⟨i, _, rfl⟩
        exact Or.inl ⟨i, hy⟩
      · rcases List.mem_map.mp he1 with ⟨i, _, rfl⟩
        exact Or.inr ⟨i, hy⟩

  have hMatchCycles : ∃ C_out_0 C_in_0 : List R3,
      IsBdryCycleDecomposition K_ref C_out_0 C_in_0 ∧
      cycCarrier C_out_0 = Γ_out ∧
      cycCarrier C_in_0 = Γ_in := by
    have hPos0 : 0 < C₀.length := by linarith [hDecomp_ref.1]
    have hPos1 : 0 < C₁.length := by linarith [hDecomp_ref.2.1]
    obtain ⟨hNe0, hPre0⟩ := hCycCarrierProps C₀ hPos0
    obtain ⟨hNe1, hPre1⟩ := hCycCarrierProps C₁ hPos1
    have hSub0 : cycCarrier C₀ ⊆ Γ_out ∪ Γ_in :=
      fun y hy => hBdryEqCyc ▸ Or.inl hy
    have hSub1 : cycCarrier C₁ ⊆ Γ_out ∪ Γ_in :=
      fun y hy => hBdryEqCyc ▸ Or.inr hy
    rcases hPreconnSplit hPre0 hCl_Γout hCl_Γin hDisj_Γ hSub0 with h0_out | h0_in <;>
      rcases hPreconnSplit hPre1 hCl_Γout hCl_Γin hDisj_Γ hSub1 with h1_out | h1_in
    · exfalso
      obtain ⟨y, hy⟩ := hNe_Γin
      have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ := hBdryEqCyc.symm ▸ Or.inr hy
      rcases hy_u with hy0 | hy1
      · exact Set.disjoint_left.mp hDisj_Γ (h0_out hy0) hy
      · exact Set.disjoint_left.mp hDisj_Γ (h1_out hy1) hy
    · refine ⟨C₀, C₁, hDecomp_ref, Set.Subset.antisymm h0_out ?_, Set.Subset.antisymm h1_in ?_⟩
      · intro y hy
        have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ :=
          hBdryEqCyc.symm ▸ (Or.inl hy : y ∈ Γ_out ∪ Γ_in)
        rcases hy_u with hy0 | hy1
        · exact hy0
        · exfalso; exact Set.disjoint_left.mp hDisj_Γ hy (h1_in hy1)
      · intro y hy
        have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ :=
          hBdryEqCyc.symm ▸ (Or.inr hy : y ∈ Γ_out ∪ Γ_in)
        rcases hy_u with hy0 | hy1
        · exfalso; exact Set.disjoint_left.mp hDisj_Γ (h0_out hy0) hy
        · exact hy1
    · refine ⟨C₁, C₀, ?_, Set.Subset.antisymm h1_out ?_, Set.Subset.antisymm h0_in ?_⟩
      · exact ⟨hDecomp_ref.2.1, hDecomp_ref.1, hDecomp_ref.2.2.2.1, hDecomp_ref.2.2.1,
          fun x hx1 hx0 => hDecomp_ref.2.2.2.2.1 x hx0 hx1,
          hDecomp_ref.2.2.2.2.2.trans List.perm_append_comm⟩
      · intro y hy
        have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ :=
          hBdryEqCyc.symm ▸ (Or.inl hy : y ∈ Γ_out ∪ Γ_in)
        rcases hy_u with hy0 | hy1
        · exfalso; exact Set.disjoint_left.mp hDisj_Γ hy (h0_in hy0)
        · exact hy1
      · intro y hy
        have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ :=
          hBdryEqCyc.symm ▸ (Or.inr hy : y ∈ Γ_out ∪ Γ_in)
        rcases hy_u with hy0 | hy1
        · exact hy0
        · exfalso; exact Set.disjoint_left.mp hDisj_Γ (h1_out hy1) hy
    · exfalso
      obtain ⟨y, hy⟩ := hNe_Γout
      have hy_u : y ∈ cycCarrier C₀ ∪ cycCarrier C₁ :=
        hBdryEqCyc.symm ▸ (Or.inl hy : y ∈ Γ_out ∪ Γ_in)
      rcases hy_u with hy0 | hy1
      · exact Set.disjoint_left.mp hDisj_Γ hy (h0_in hy0)
      · exact Set.disjoint_left.mp hDisj_Γ hy (h1_in hy1)

  obtain ⟨C_out_0, C_in_0, hDecomp_0, hCar_Cout0, hCar_Cin0⟩ := hMatchCycles

  have hTriSubInter : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ {A B : Set R3},
        A ⊆ ({p₀, p₁, p₂} : Set R3) →
        B ⊆ ({p₀, p₁, p₂} : Set R3) →
        convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
    intro p₀ p₁ p₂ hnc A B hA hB
    let f : Fin 3 → R3 := ![p₀, p₁, p₂]
    have hf_range : Set.range f = ({p₀, p₁, p₂} : Set R3) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hAff : AffineIndependent ℝ f :=
      (affineIndependent_iff_not_collinear_set).mpr hnc
    let barySet : Set R3 → Set R3 := fun S =>
      {x : R3 | ∃ w : Fin 3 → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        (∀ i, 0 < w i → f i ∈ S) ∧ ∑ i, w i • f i = x}
    have hHullSub : ∀ {S : Set R3}, S ⊆ ({p₀, p₁, p₂} : Set R3) → convexHull ℝ S ⊆ barySet S := by
      intro S hS
      refine convexHull_min ?_ ?_
      · intro y hy
        obtain ⟨i₀, rfl⟩ : y ∈ Set.range f := hf_range.symm ▸ hS hy
        refine ⟨Pi.single i₀ (1 : ℝ), ?_, ?_, ?_, ?_⟩
        · intro i; by_cases h : i = i₀ <;> simp [h]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i hi
          by_cases h : i = i₀
          · subst h; exact hy
          · simp [h] at hi
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
      · rintro x₁ ⟨w₁, hw₁_0, hw₁_1, hw₁_S, rfl⟩ x₂ ⟨w₂, hw₂_0, hw₂_1, hw₂_S, rfl⟩ a b ha hb hab
        refine ⟨fun i => a * w₁ i + b * w₂ i,
          fun i => add_nonneg (mul_nonneg ha (hw₁_0 i)) (mul_nonneg hb (hw₂_0 i)),
          by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_1, hw₂_1, mul_one]; exact hab,
          ?_,
          by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
        intro i hi
        dsimp only at hi
        by_contra hnot
        have h1 : w₁ i ≤ 0 := not_lt.mp fun hpos => hnot (hw₁_S i hpos)
        have h2 : w₂ i ≤ 0 := not_lt.mp fun hpos => hnot (hw₂_S i hpos)
        have hw1z : w₁ i = 0 := le_antisymm h1 (hw₁_0 i)
        have hw2z : w₂ i = 0 := le_antisymm h2 (hw₂_0 i)
        rw [hw1z, hw2z] at hi
        linarith
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro x ⟨hxA, hxB⟩
    obtain ⟨w₁, hw₁_0, hw₁_1, hw₁_A, hw₁_eq⟩ := hHullSub hA hxA
    obtain ⟨w₂, hw₂_0, hw₂_1, hw₂_B, hw₂_eq⟩ := hHullSub hB hxB
    have hw_eq : ∀ i : Fin 3, w₁ i = w₂ i := by
      have hsum0 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (w₁ i - w₂ i) = 0 := by
        rw [Finset.sum_sub_distrib, hw₁_1, hw₂_1, sub_self]
      have hcomb0 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (w₁ i - w₂ i) • f i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hw₁_eq, hw₂_eq, sub_self]
      intro i
      have hd := affineIndependent_iff.mp hAff Finset.univ (fun j => w₁ j - w₂ j) hsum0 hcomb0 i
        (Finset.mem_univ i)
      linarith
    let supp : Finset (Fin 3) :=
      Finset.univ.filter (fun i => @decide (0 < w₁ i) (Classical.propDecidable _))
    have hzero_outside : ∀ i : Fin 3, i ∉ supp → w₁ i = 0 := by
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact le_antisymm (not_lt.mp hi) (hw₁_0 i)
    have hsum_supp : ∑ i ∈ supp, w₁ i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ supp) (fun i _ hi => hzero_outside i hi)]
      exact hw₁_1
    have hcomb_supp : ∑ i ∈ supp, w₁ i • f i = x := by
      rw [Finset.sum_subset (Finset.subset_univ supp)
        (fun i _ hi => by rw [hzero_outside i hi, zero_smul])]
      exact hw₁_eq
    rw [← hcomb_supp]
    refine (convex_convexHull ℝ (A ∩ B)).sum_mem (fun i _ => hw₁_0 i) hsum_supp ?_
    intro i hi
    have hpos : 0 < w₁ i := by
      simpa only [supp, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hi
    have hpos2 : 0 < w₂ i := hw_eq i ▸ hpos
    exact subset_convexHull ℝ (A ∩ B) ⟨hw₁_A i hpos, hw₂_B i hpos2⟩

  have hSurfSegInter : ∀ {S : List AnnTri3}, IsOrientedTriSurf2 S →
      ∀ e₁ ∈ annDirEdges S, ∀ e₂ ∈ annDirEdges S,
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
          convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
    intro S hS e₁ he₁ e₂ he₂
    have hex : ∀ e ∈ annDirEdges S, ∃ t ∈ S,
        ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      refine ⟨t, ht, ?_⟩
      rcases hm with rfl | rfl | rfl <;>
        (intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
    obtain ⟨t₁, ht₁, hsub₁⟩ := hex e₁ he₁
    obtain ⟨t₂, ht₂, hsub₂⟩ := hex e₂ he₂
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hseg₁_sub : convexHull ℝ ({e₁.1, e₁.2} : Set R3) ⊆ annTriSet t₁ :=
      convexHull_mono hsub₁
    have hseg₂_sub : convexHull ℝ ({e₂.1, e₂.2} : Set R3) ⊆ annTriSet t₂ :=
      convexHull_mono hsub₂
    rw [← convexHull_pair, ← convexHull_pair]
    calc convexHull ℝ ({e₁.1, e₁.2} : Set R3) ∩ convexHull ℝ ({e₂.1, e₂.2} : Set R3)
        = (convexHull ℝ ({e₁.1, e₁.2} : Set R3) ∩ annTriSet t₁) ∩
          (annTriSet t₂ ∩ convexHull ℝ ({e₂.1, e₂.2} : Set R3)) := by
            rw [Set.inter_eq_left.mpr hseg₁_sub, Set.inter_eq_right.mpr hseg₂_sub]
      _ = (convexHull ℝ ({e₁.1, e₁.2} : Set R3) ∩ (annTriSet t₁ ∩ annTriSet t₂)) ∩
          convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
            ext z; simp only [Set.mem_inter_iff]; tauto
      _ = (convexHull ℝ ({e₁.1, e₁.2} : Set R3) ∩ convexHull ℝ (V₁ ∩ V₂)) ∩
          convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
            rw [hS.2.2.2.1 t₁ ht₁ t₂ ht₂]
      _ = convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ (V₁ ∩ V₂)) ∩
          convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
            rw [hTriSubInter (hS.2.2.1 t₁ ht₁) hsub₁ Set.inter_subset_left]
      _ = convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ V₂) ∩
          convexHull ℝ ({e₂.1, e₂.2} : Set R3) := by
            have hset : ({e₁.1, e₁.2} : Set R3) ∩ (V₁ ∩ V₂) = ({e₁.1, e₁.2} : Set R3) ∩ V₂ := by
              ext z
              simp only [Set.mem_inter_iff]
              exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub₁ h1, h2⟩⟩
            rw [hset]
      _ = convexHull ℝ ((({e₁.1, e₁.2} : Set R3) ∩ V₂) ∩ {e₂.1, e₂.2}) :=
            hTriSubInter (hS.2.2.1 t₂ ht₂) Set.inter_subset_right hsub₂
      _ = convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2}) := by
            have hset : (({e₁.1, e₁.2} : Set R3) ∩ V₂) ∩ {e₂.1, e₂.2} =
                ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} := by
              ext z
              simp only [Set.mem_inter_iff]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hsub₂ h2⟩, h2⟩⟩
            rw [hset]

  
  have hStrip0 := model_core_strip_seam_geom_and_angle false
  dsimp only at hStrip0
  simp only [Bool.false_eq_true, ↓reduceIte] at hStrip0
  obtain ⟨hCont_strip0, hPer_strip0, hRange_strip0, hMod4_strip0,
      hUnit_strip0, hSingleTri_in, hAng_strip0⟩ := hStrip0
  have hStrip1 := model_core_strip_seam_geom_and_angle true
  dsimp only at hStrip1
  simp only [↓reduceIte] at hStrip1
  obtain ⟨hCont_strip1, hPer_strip1, hRange_strip1, hMod4_strip1,
      hUnit_strip1, hSingleTri_out, hAng_strip1⟩ := hStrip1

  let γ_in : ℝ → R3 := fun x => g_in (modelCoreStripMap (x, 0))
  let γ_out : ℝ → R3 := fun x => g_out (modelCoreStripMap (x, 1))

  have hAffComb : ∀ (A : R3 →ᵃ[ℝ] R3) (p q : R3) (lam : ℝ),
      A ((1 - lam) • p + lam • q) = (1 - lam) • A p + lam • A q := by
    intro A p q lam
    have h1 : (1 - lam) • p + lam • q = lam • (q -ᵥ p) +ᵥ p := by
      simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [h1, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub]
    simp only [vsub_eq_sub, vadd_eq_add]; module

  have hCont_γin : Continuous γ_in := by
    refine hCont_in.comp_continuous (hCont_ιc.comp hCont_strip0) fun x => ?_
    exact hSub_Sin ⟨(hAng_strip0 c x hc).1, (hAng_strip0 c x hc).2.1, (hAng_strip0 c x hc).2.2.1⟩

  have hCont_γout : Continuous γ_out := by
    refine hCont_out.comp_continuous (hCont_ιc.comp hCont_strip1) fun x => ?_
    exact hSub_Sout ⟨(hAng_strip1 c x hc).1, (hAng_strip1 c x hc).2.1, (hAng_strip1 c x hc).2.2.1⟩

  have hPer_γin : ∀ x : ℝ, γ_in (x + 4) = γ_in x :=
    fun x => congr_arg g_in (hPer_strip0 x)
  have hPer_γout : ∀ x : ℝ, γ_out (x + 4) = γ_out x :=
    fun x => congr_arg g_out (hPer_strip1 x)

  have hMod4_γin : ∀ x₁ x₂ : ℝ, γ_in x₁ = γ_in x₂ ↔ ∃ q : ℤ, x₁ - x₂ = 4 * (q : ℝ) := by
    intro x₁ x₂
    rw [← hMod4_strip0 x₁ x₂]
    constructor
    · intro hEq
      have hu₁ : ι_c (modelCoreStripMap (x₁, 0)) ∈ plTorusShell (1 / 4) (5 / 16) :=
        hSub_Sin ⟨(hAng_strip0 c x₁ hc).1, (hAng_strip0 c x₁ hc).2.1, (hAng_strip0 c x₁ hc).2.2.1⟩
      have hu₂ : ι_c (modelCoreStripMap (x₂, 0)) ∈ plTorusShell (1 / 4) (5 / 16) :=
        hSub_Sin ⟨(hAng_strip0 c x₂ hc).1, (hAng_strip0 c x₂ hc).2.1, (hAng_strip0 c x₂ hc).2.2.1⟩
      have hι := hInj_in hu₁ hu₂ hEq
      have hp₁_mem : modelCoreStripMap (x₁, 0) ∈ Set.range (fun x => modelCoreStripMap (x, 0)) := ⟨x₁, rfl⟩
      have hp₂_mem : modelCoreStripMap (x₂, 0) ∈ Set.range (fun x => modelCoreStripMap (x, 0)) := ⟨x₂, rfl⟩
      rw [hRange_strip0] at hp₁_mem hp₂_mem
      ext i
      fin_cases i
      · simpa [ι_c, BraidClosure.mkR3] using congr_arg (fun z : R3 => z 0) hι
      · exact hp₁_mem.2.2.trans hp₂_mem.2.2.symm
      · simpa [ι_c, BraidClosure.mkR3] using congr_arg (fun z : R3 => z 2) hι
    · intro hp
      exact congr_arg g_in hp

  have hMod4_γout : ∀ x₁ x₂ : ℝ, γ_out x₁ = γ_out x₂ ↔ ∃ q : ℤ, x₁ - x₂ = 4 * (q : ℝ) := by
    intro x₁ x₂
    rw [← hMod4_strip1 x₁ x₂]
    constructor
    · intro hEq
      have hu₁ : ι_c (modelCoreStripMap (x₁, 1)) ∈ plTorusShell (7 / 16) (1 / 2) :=
        hSub_Sout ⟨(hAng_strip1 c x₁ hc).1, (hAng_strip1 c x₁ hc).2.1, (hAng_strip1 c x₁ hc).2.2.1⟩
      have hu₂ : ι_c (modelCoreStripMap (x₂, 1)) ∈ plTorusShell (7 / 16) (1 / 2) :=
        hSub_Sout ⟨(hAng_strip1 c x₂ hc).1, (hAng_strip1 c x₂ hc).2.1, (hAng_strip1 c x₂ hc).2.2.1⟩
      have hι := hInj_out hu₁ hu₂ hEq
      have hp₁_mem : modelCoreStripMap (x₁, 1) ∈ Set.range (fun x => modelCoreStripMap (x, 1)) := ⟨x₁, rfl⟩
      have hp₂_mem : modelCoreStripMap (x₂, 1) ∈ Set.range (fun x => modelCoreStripMap (x, 1)) := ⟨x₂, rfl⟩
      rw [hRange_strip1] at hp₁_mem hp₂_mem
      ext i
      fin_cases i
      · simpa [ι_c, BraidClosure.mkR3] using congr_arg (fun z : R3 => z 0) hι
      · exact hp₁_mem.2.2.trans hp₂_mem.2.2.symm
      · simpa [ι_c, BraidClosure.mkR3] using congr_arg (fun z : R3 => z 2) hι
    · intro hp
      exact congr_arg g_out hp

  have hRange_γin : Set.range γ_in = Γ_in := by
    change Set.range (g_in ∘ fun x => modelCoreStripMap (x, 0)) = _
    rw [Set.range_comp, hRange_strip0]
    ext y
    constructor
    · rintro ⟨v, ⟨hv_b, hv0, hv1⟩, rfl⟩
      refine ⟨ι_c v, ⟨?_, hv0, rfl⟩, rfl⟩
      have hm_v : max (|v 0|) (|v 1|) = v 0 := by
        rw [hv1, abs_zero, abs_of_nonneg hv0, max_eq_left hv0]
      have hv_d : max (|v 0 - 2|) (|v 2|) = 39 / 128 := by
        simpa only [plTorusBdry, plTorusDist, Set.mem_ofPred_eq, hm_v] using hv_b
      have hv0_lo : 89 / 64 ≤ v 0 := by
        have h1 : |v 0 - 2| ≤ 39 / 128 := hv_d ▸ le_max_left _ _
        linarith [(abs_le.mp h1).1]
      change max (|max (|(ι_c v) 0|) (|(ι_c v) 1|) - 2|) (|(ι_c v) 2|) = 39 / 128
      have h0 : (ι_c v) 0 = v 0 := rfl
      have h1 : (ι_c v) 1 = c := rfl
      have h2 : (ι_c v) 2 = v 2 := rfl
      have hm_c : max (v 0) (|c|) = v 0 := max_eq_left (by linarith)
      rw [h0, h1, h2, abs_of_nonneg hv0, hm_c, hv_d]
    · rintro ⟨w, ⟨hw_b, hw0, hw1⟩, rfl⟩
      let v : R3 := BraidClosure.mkR3 (w 0) 0 (w 2)
      have hw1_lt : |w 1| < 1 / 64 := by rwa [hw1]
      have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 39 / 128 := hw_b ▸ le_max_left _ _
      have hm_lo : 89 / 64 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
      have hm_w : max (|w 0|) (|w 1|) = w 0 := by
        rcases max_choice (|w 0|) (|w 1|) with hch | hch
        · rw [hch, abs_of_nonneg hw0]
        · exfalso; linarith
      have hv_b : v ∈ plTorusBdry (39 / 128) := by
        change max (|max (|v 0|) (|v 1|) - 2|) (|v 2|) = 39 / 128
        have hv0 : v 0 = w 0 := rfl
        have hv1 : v 1 = 0 := rfl
        have hv2 : v 2 = w 2 := rfl
        have hm0 : max (w 0) 0 = w 0 := max_eq_left hw0
        rw [hv0, hv1, hv2, abs_zero, abs_of_nonneg hw0, hm0]
        simpa only [plTorusBdry, plTorusDist, Set.mem_ofPred_eq, hm_w] using hw_b
      have hιv : ι_c v = w := by
        ext i; fin_cases i
        · rfl
        · exact hw1.symm
        · rfl
      exact ⟨v, ⟨hv_b, hw0, rfl⟩, by dsimp [g_in]; rw [hιv]⟩

  have hRange_γout : Set.range γ_out = Γ_out := by
    change Set.range (g_out ∘ fun x => modelCoreStripMap (x, 1)) = _
    rw [Set.range_comp, hRange_strip1]
    ext y
    constructor
    · rintro ⟨u, ⟨hu_b, hu0, hu1⟩, rfl⟩
      refine ⟨ι_c u, ⟨?_, hu0, rfl⟩, rfl⟩
      have hm_u : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]
      have hu_d : max (|u 0 - 2|) (|u 2|) = 57 / 128 := by
        simpa only [plTorusBdry, plTorusDist, Set.mem_ofPred_eq, hm_u] using hu_b
      have hu0_lo : 199 / 128 ≤ u 0 := by
        have h1 : |u 0 - 2| ≤ 57 / 128 := hu_d ▸ le_max_left _ _
        linarith [(abs_le.mp h1).1]
      change max (|max (|(ι_c u) 0|) (|(ι_c u) 1|) - 2|) (|(ι_c u) 2|) = 57 / 128
      have h0 : (ι_c u) 0 = u 0 := rfl
      have h1 : (ι_c u) 1 = c := rfl
      have h2 : (ι_c u) 2 = u 2 := rfl
      have hm_c : max (u 0) (|c|) = u 0 := max_eq_left (by linarith)
      rw [h0, h1, h2, abs_of_nonneg hu0, hm_c, hu_d]
    · rintro ⟨w, ⟨hw_b, hw0, hw1⟩, rfl⟩
      let u : R3 := BraidClosure.mkR3 (w 0) 0 (w 2)
      have hw1_lt : |w 1| < 1 / 64 := by rwa [hw1]
      have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 57 / 128 := hw_b ▸ le_max_left _ _
      have hm_lo : 199 / 128 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
      have hm_w : max (|w 0|) (|w 1|) = w 0 := by
        rcases max_choice (|w 0|) (|w 1|) with hch | hch
        · rw [hch, abs_of_nonneg hw0]
        · exfalso; linarith
      have hu_b : u ∈ plTorusBdry (57 / 128) := by
        change max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 57 / 128
        have hu0 : u 0 = w 0 := rfl
        have hu1 : u 1 = 0 := rfl
        have hu2 : u 2 = w 2 := rfl
        have hm0 : max (w 0) 0 = w 0 := max_eq_left hw0
        rw [hu0, hu1, hu2, abs_zero, abs_of_nonneg hw0, hm0]
        simpa only [plTorusBdry, plTorusDist, Set.mem_ofPred_eq, hm_w] using hw_b
      have hιu : ι_c u = w := by
        ext i; fin_cases i
        · rfl
        · exact hw1.symm
        · rfl
      exact ⟨u, ⟨hu_b, hw0, rfl⟩, by dsimp [g_out]; rw [hιu]⟩

  
  have hPos_Cin0 : 0 < C_in_0.length := by linarith [hDecomp_0.2.1]
  have hEdgeIn0_in_dir : ∀ i : Fin C_in_0.length,
      (C_in_0[i.val]'i.isLt, C_in_0[(i.val + 1) % C_in_0.length]'(Nat.mod_lt _ hPos_Cin0)) ∈
        annDirEdges K_ref := by
    intro i
    have hmem_cyc : (C_in_0[i.val]'i.isLt,
        C_in_0[(i.val + 1) % C_in_0.length]'(Nat.mod_lt _ hPos_Cin0)) ∈ cycleDirEdges C_in_0 :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hmem_bdry : (C_in_0[i.val]'i.isLt,
        C_in_0[(i.val + 1) % C_in_0.length]'(Nat.mod_lt _ hPos_Cin0)) ∈ annBdryEdges K_ref :=
      hDecomp_0.2.2.2.2.2.mem_iff.mpr (List.mem_append.mpr (Or.inr hmem_cyc))
    exact (List.mem_filter.mp hmem_bdry).1

  obtain ⟨x_in_0, ε_in, hε_in_cases, hMono_xin0, hPer_xin0, hSurj_xin0, hSeg_xin0⟩ :=
    simple_poly_periodic_strip_calibration γ_in C_in_0 hPos_Cin0
      hDecomp_0.2.1 hDecomp_0.2.2.2.1 hCont_γin hPer_γin hMod4_γin
      (by
        have hEq : (⋃ i : Fin C_in_0.length,
            segment ℝ (C_in_0[i.val]'i.isLt)
              (C_in_0[(i.val + 1) % C_in_0.length]'(Nat.mod_lt _ hPos_Cin0))) =
            cycCarrier C_in_0 := by
          simp only [cycCarrier, hPos_Cin0, ↓reduceDIte]
        rw [hEq, hCar_Cin0, hRange_γin])
      (fun i j => hSurfSegInter hSurf_ref _ (hEdgeIn0_in_dir i) _ (hEdgeIn0_in_dir j))
      (fun i k => by
        have h0 := hUnit_strip0 k 0 ⟨le_rfl, zero_le_one⟩
        rw [add_zero, sub_zero, one_smul, zero_smul, add_zero] at h0
        let j : Fin 4 := ⟨(k % 4).toNat, by
          have hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          have hk1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
          omega⟩
        have hmark : γ_in (k : ℝ) ∈ markPts := by
          change g_in (modelCoreStripMap ((k : ℝ), 0)) ∈ markPts
          rw [h0]
          exact hMark_inCorner j
        exact hMarkAvoid_ref _ hmark _ (hEdgeIn0_in_dir i))
      (fun i k a b ha hb hγa hγb hOpenSub lam hlam => by
        let p := C_in_0[i.val]'i.isLt
        let q := C_in_0[(i.val + 1) % C_in_0.length]'(Nat.mod_lt _ hPos_Cin0)
        have hpq_ne : p ≠ q := by
          intro heq
          have hidx_eq := (hDecomp_0.2.2.2.1.getElem_inj_iff
            (hi := i.isLt) (hj := Nat.mod_lt _ hPos_Cin0)).mp heq
          have h3 := hDecomp_0.2.1
          have hi_lt := i.isLt
          by_cases hlast : i.val + 1 < C_in_0.length
          · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; omega
          · have hlast' : i.val + 1 = C_in_0.length := by omega
            rw [hlast', Nat.mod_self] at hidx_eq; omega
        have hab_ne : a ≠ b := fun h => hpq_ne (by dsimp [p, q]; rw [← hγa, ← hγb, h])
        have hlt_mm : min a b < max a b := by
          rcases lt_or_gt_of_ne hab_ne with h | h
          · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
          · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        have hk_lo : (k : ℝ) ≤ min a b := le_min ha.1 hb.1
        have hk_hi : max a b ≤ (k : ℝ) + 1 := max_le ha.2 hb.2
        have hNoVert : ∀ x ∈ Set.Ioo (min a b) (max a b),
            modelCoreStripMap (x, 0) ∉ annSurfVerts domTris_in := by
          intro x hx hv
          have hmark : γ_in x ∈ markPts := hMark_inVert _ hv
          exact hMarkAvoid_ref _ hmark _ (hEdgeIn0_in_dir i)
            (hOpenSub (Set.mem_image_of_mem γ_in hx))
        obtain ⟨d, hd_mem, hd_sub⟩ :=
          hSingleTri_in domTris_in k (min a b) (max a b) hPA_in.1 hPA_in.2.1
            hk_lo hlt_mm hk_hi hNoVert
        have hseg_ab : segment ℝ (modelCoreStripMap (a, 0)) (modelCoreStripMap (b, 0)) ⊆
            annTriSet d := by
          rcases le_total a b with hle | hge
          · simpa only [min_eq_left hle, max_eq_right hle] using hd_sub
          · rw [segment_symm]
            simpa only [min_eq_right hge, max_eq_left hge] using hd_sub
        let sa : ℝ := a - (k : ℝ)
        let sb : ℝ := b - (k : ℝ)
        have hsa : sa ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [sa]; linarith [ha.1], by dsimp [sa]; linarith [ha.2]⟩
        have hsb : sb ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [sb]; linarith [hb.1], by dsimp [sb]; linarith [hb.2]⟩
        let slam : ℝ := (1 - lam) * sa + lam * sb
        have hslam : slam ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hConvLo (by linarith [hlam.2]) hlam.1 (by ring) hsa.1 hsb.1,
           hConvHi (by linarith [hlam.2]) hlam.1 (by ring) hsa.2 hsb.2⟩
        have hmap_aff : modelCoreStripMap ((1 - lam) * a + lam * b, 0) =
            (1 - lam) • modelCoreStripMap (a, 0) + lam • modelCoreStripMap (b, 0) := by
          have ha_eq : a = (k : ℝ) + sa := by dsimp [sa]; ring
          have hb_eq : b = (k : ℝ) + sb := by dsimp [sb]; ring
          have hlam_eq : (1 - lam) * a + lam * b = (k : ℝ) + slam := by dsimp [slam, sa, sb]; ring
          rw [hlam_eq, hUnit_strip0 k slam hslam,
              ha_eq, hUnit_strip0 k sa hsa,
              hb_eq, hUnit_strip0 k sb hsb]
          dsimp only [slam]
          module
        obtain ⟨A_d, hA_d⟩ := hPA_in.2.2.2 d hd_mem
        have hpa_in_d : modelCoreStripMap (a, 0) ∈ annTriSet d :=
          hseg_ab (left_mem_segment ℝ _ _)
        have hpb_in_d : modelCoreStripMap (b, 0) ∈ annTriSet d :=
          hseg_ab (right_mem_segment ℝ _ _)
        have hplam_in_d : (1 - lam) • modelCoreStripMap (a, 0) + lam • modelCoreStripMap (b, 0) ∈
            annTriSet d :=
          hseg_ab ⟨1 - lam, lam, by linarith [hlam.2], hlam.1, by ring, rfl⟩
        change (fun v => β_in (BraidClosure.mkR3 (v 0) c (v 2)))
            (modelCoreStripMap ((1 - lam) * a + lam * b, 0)) = (1 - lam) • p + lam • q
        rw [hmap_aff, hA_d hplam_in_d, hAffComb A_d, ← hA_d hpa_in_d, ← hA_d hpb_in_d]
        exact congr_arg₂ (· + ·) (congr_arg _ hγa) (congr_arg _ hγb))

  
  have hCycGet_rev : ∀ (L : List R3) (hL : 0 < L.length)
      (hRev : 0 < L.reverse.length) (m : ℤ),
      cycGet L.reverse hRev m = cycGet L hL (-1 - m) := by
    intro L hL hRev m
    dsimp only [cycGet]
    rw [List.getElem_reverse]
    congr 1
    simp only [List.length_reverse]
    set M : ℕ := L.length
    have hM : (0 : ℤ) < (M : ℤ) := by omega
    have hr0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by omega)
    have hr1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m hM
    set r : ℕ := (m % (M : ℤ)).toNat
    have hr_cast : (r : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg hr0
    have hr_lt : r < M := by omega
    have hdecomp : m % (M : ℤ) + (M : ℤ) * (m / (M : ℤ)) = m := Int.emod_add_mul_ediv m (M : ℤ)
    have hneg : -1 - m = ((M - 1 - r : ℕ) : ℤ) + (M : ℤ) * (-(m / (M : ℤ)) - 1) := by
      have hsub : ((M - 1 - r : ℕ) : ℤ) = (M : ℤ) - 1 - (r : ℤ) := by omega
      rw [hsub, hr_cast]
      linarith [hdecomp]
    have hmod : (-1 - m) % (M : ℤ) = ((M - 1 - r : ℕ) : ℤ) := by
      rw [hneg, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    omega

  have hRevIdxPair : ∀ (L : List R3) (hPos : 0 < L.length)
      (hRev : 0 < L.reverse.length) (i : Fin L.reverse.length),
      (L.reverse[(i.val + 1) % L.reverse.length]'(Nat.mod_lt _ hRev),
       L.reverse[i.val]'i.isLt) ∈ cycleDirEdges L := by
    intro L hPos hRev i
    have hi_lt : i.val < L.length := by simpa only [List.length_reverse] using i.isLt
    let r : ℕ := L.length - 1 - (i.val + 1) % L.length
    have hr_lt : r < L.length := by
      have hmod_lt : (i.val + 1) % L.length < L.length := Nat.mod_lt _ hPos
      dsimp only [r]; omega
    have hr_next : (r + 1) % L.length = L.length - 1 - i.val := by
      by_cases hlast : i.val + 1 < L.length
      · have hm : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hr1 : r + 1 = L.length - 1 - i.val := by dsimp only [r]; rw [hm]; omega
        rw [hr1, Nat.mod_eq_of_lt (by omega)]
      · have hlast' : i.val + 1 = L.length := by omega
        have hm : (i.val + 1) % L.length = 0 := by rw [hlast', Nat.mod_self]
        have hr1 : r + 1 = L.length := by dsimp only [r]; rw [hm]; omega
        rw [hr1, Nat.mod_self]; omega
    refine List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, ?_⟩
    ext <;> simp only [List.getElem_reverse, List.length_reverse]
    · simp only [r]
    · simp only [hr_next]

  have hCycCarrier_rev : ∀ (L : List R3), 0 < L.length →
      cycCarrier L.reverse = cycCarrier L := by
    intro L hPos
    have hRev : 0 < L.reverse.length := by simpa only [List.length_reverse] using hPos
    simp only [cycCarrier, hPos, hRev, ↓reduceDIte]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hy⟩
      have hmem := hRevIdxPair L hPos hRev i
      rcases List.mem_map.mp hmem with ⟨j, _, hj_eq⟩
      have h1 : L[j.val]'j.isLt = L.reverse[(i.val + 1) % L.reverse.length]'(Nat.mod_lt _ hRev) :=
        congr_arg Prod.fst hj_eq
      have h2 : L[(j.val + 1) % L.length]'(Nat.mod_lt _ hPos) = L.reverse[i.val]'i.isLt :=
        congr_arg Prod.snd hj_eq
      refine ⟨j, ?_⟩
      rw [h1, h2, segment_symm]
      exact hy
    · rintro ⟨j, hy⟩
      have hj_rev : j.val < L.reverse.length := by simpa only [List.length_reverse] using j.isLt
      let i_val : ℕ := L.length - 1 - (j.val + 1) % L.length
      have hi_lt : i_val < L.reverse.length := by
        rw [List.length_reverse]
        have := Nat.mod_lt (j.val + 1) hPos
        dsimp only [i_val]; omega
      have hi_next : (i_val + 1) % L.reverse.length = L.length - 1 - j.val := by
        rw [List.length_reverse]
        by_cases hlast : j.val + 1 < L.length
        · have hm : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt hlast
          have hr1 : i_val + 1 = L.length - 1 - j.val := by dsimp only [i_val]; rw [hm]; omega
          rw [hr1, Nat.mod_eq_of_lt (by omega)]
        · have hlast' : j.val + 1 = L.length := by omega
          have hm : (j.val + 1) % L.length = 0 := by rw [hlast', Nat.mod_self]
          have hr1 : i_val + 1 = L.length := by dsimp only [i_val]; rw [hm]; omega
          rw [hr1, Nat.mod_self]; omega
      refine ⟨⟨i_val, hi_lt⟩, ?_⟩
      have ha : L.reverse[i_val]'hi_lt = L[(j.val + 1) % L.length]'(Nat.mod_lt _ hPos) := by
        simp only [List.getElem_reverse, i_val]
        congr 1
        have := Nat.mod_lt (j.val + 1) hPos
        omega
      have hb : L.reverse[(i_val + 1) % L.reverse.length]'(Nat.mod_lt _ hRev) = L[j.val]'j.isLt := by
        simp only [List.getElem_reverse, hi_next]
        congr 1
        have := j.isLt
        omega
      rw [ha, hb, segment_symm]
      exact hy

  have hNormIn : ∃ (K_norm : List AnnTri3) (C_out C_in : List R3)
      (hPos_in : 0 < C_in.length) (x_in : ℤ → ℝ),
      K_norm ≠ [] ∧
      IsOrientedTriSurf2 K_norm ∧
      annSurfCarrier K_norm = annSurfCarrier K_core ∧
      annNegTwoChi K_norm = 0 ∧
      (∀ u ∈ annSurfVerts K_norm, ∀ w ∈ annSurfVerts K_norm,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K_norm ∨ (y, x) ∈ annDirEdges K_norm) u w) ∧
      IsBdryCycleDecomposition K_norm C_out C_in ∧
      cycCarrier C_out = Γ_out ∧
      (∀ y ∈ markPts, ∀ e ∈ annDirEdges K_norm, y ∉ openSegment ℝ e.1 e.2) ∧
      StrictMono x_in ∧
      (∀ m : ℤ, x_in (m + (C_in.length : ℤ)) = x_in m + 4) ∧
      (∀ k : ℤ, ∃ m : ℤ, x_in m = (k : ℝ)) ∧
      (∀ m : ℤ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        γ_in ((1 - lam) * x_in m + lam * x_in (m + 1)) =
          (1 - lam) • cycGet C_in hPos_in m + lam • cycGet C_in hPos_in (m + 1)) := by
    rcases hε_in_cases with hε_pos | hε_neg
    · refine ⟨K_ref, C_out_0, C_in_0, hPos_Cin0, x_in_0,
        hNe_ref, hSurf_ref, hCar_ref, hChi_ref0, hSkel_ref, hDecomp_0,
        hCar_Cout0, hMarkAvoid_ref, ?_, ?_, hSurj_xin0, hSeg_xin0⟩
      · intro m₁ m₂ hm
        have hp := hMono_xin0 m₁ m₂ hm
        rw [hε_pos, one_mul] at hp
        linarith
      · intro m
        have hp := hPer_xin0 m
        rw [hε_pos, mul_one] at hp
        exact hp
    · obtain ⟨hNe_sw, hSurf_sw, hCar_sw, _, hChi_sw, hSkel_sw, hDecomp_sw⟩ :=
        tri_surf_swap23_reverses_bdry_cycles K_ref C_out_0 C_in_0
          hNe_ref hSurf_ref hSkel_ref hDecomp_0
      let K_norm := K_ref.map (fun t => (t.1, t.2.2, t.2.1))
      have hPos_Cout0 : 0 < C_out_0.length := by linarith [hDecomp_0.1]
      have hPos_Cin_rev : 0 < C_in_0.reverse.length := by
        simpa only [List.length_reverse] using hPos_Cin0
      let x_in : ℤ → ℝ := fun m => x_in_0 (-1 - m)
      refine ⟨K_norm, C_out_0.reverse, C_in_0.reverse, hPos_Cin_rev, x_in,
        hNe_sw, hSurf_sw, hCar_sw.trans hCar_ref, hChi_sw.trans hChi_ref0,
        hSkel_sw, hDecomp_sw,
        (hCycCarrier_rev C_out_0 hPos_Cout0).trans hCar_Cout0, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy e he
        have he_swap : (e.2, e.1) ∈ annDirEdges K_ref := by
          rcases List.mem_flatMap.mp he with ⟨t', ht', hm⟩
          rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
          refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl | rfl <;> simp only [true_or, or_true]
        rw [openSegment_symm]
        exact hMarkAvoid_ref y hy (e.2, e.1) he_swap
      · intro m₁ m₂ hm
        have hp := hMono_xin0 (-1 - m₂) (-1 - m₁) (by omega)
        rw [hε_neg] at hp
        dsimp only [x_in]
        linarith
      · intro m
        dsimp only [x_in]
        rw [List.length_reverse]
        have hp := hPer_xin0 (-1 - (m + (C_in_0.length : ℤ)))
        rw [show -1 - (m + (C_in_0.length : ℤ)) + (C_in_0.length : ℤ) = -1 - m by ring,
            hε_neg] at hp
        linarith
      · intro k
        obtain ⟨m₀, hm₀⟩ := hSurj_xin0 k
        refine ⟨-1 - m₀, ?_⟩
        dsimp only [x_in]
        rw [show -1 - (-1 - m₀) = m₀ by ring, hm₀]
      · intro m lam hlam
        let μ : ℝ := 1 - lam
        have hμ : μ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp [μ]; linarith [hlam.2], by dsimp [μ]; linarith [hlam.1]⟩
        have hseg := hSeg_xin0 (-2 - m) μ hμ
        have hx_eq : (1 - lam) * x_in m + lam * x_in (m + 1) =
            (1 - μ) * x_in_0 (-2 - m) + μ * x_in_0 (-2 - m + 1) := by
          dsimp only [x_in, μ]
          rw [show -2 - m + 1 = -1 - m by ring, show -1 - (m + 1) = -2 - m by ring]
          ring
        rw [hx_eq, hseg,
            hCycGet_rev C_in_0 hPos_Cin0 hPos_Cin_rev m,
            hCycGet_rev C_in_0 hPos_Cin0 hPos_Cin_rev (m + 1),
            show -1 - (m + 1) = -2 - m by ring,
            show -2 - m + 1 = -1 - m by ring]
        dsimp only [μ]
        module

  obtain ⟨K_norm, C_out, C_in, hPos_Cin, x_in,
    hNe_norm, hSurf_norm, hCar_norm, hChi_norm0, hSkel_norm, hDecomp_norm,
    hCar_Cout, hMarkAvoid_norm, hMono_xin, hPer_xin, hSurj_xin, hSeg_xin⟩ := hNormIn

  
  have hPos_Cout : 0 < C_out.length := by linarith [hDecomp_norm.1]
  have hPos_CoutRev : 0 < C_out.reverse.length := by
    simpa only [List.length_reverse] using hPos_Cout
  have h3_CoutRev : 3 ≤ C_out.reverse.length := by
    simpa only [List.length_reverse] using hDecomp_norm.1
  have hNodup_CoutRev : C_out.reverse.Nodup :=
    List.nodup_reverse.mpr hDecomp_norm.2.2.1

  have hEdgeOutRev_swap_in_dir : ∀ i : Fin C_out.reverse.length,
      (C_out.reverse[(i.val + 1) % C_out.reverse.length]'(Nat.mod_lt _ hPos_CoutRev),
       C_out.reverse[i.val]'i.isLt) ∈ annDirEdges K_norm := by
    intro i
    have hmem_cyc := hRevIdxPair C_out hPos_Cout hPos_CoutRev i
    have hmem_bdry : (C_out.reverse[(i.val + 1) % C_out.reverse.length]'(Nat.mod_lt _ hPos_CoutRev),
        C_out.reverse[i.val]'i.isLt) ∈ annBdryEdges K_norm :=
      hDecomp_norm.2.2.2.2.2.mem_iff.mpr (List.mem_append.mpr (Or.inl hmem_cyc))
    exact (List.mem_filter.mp hmem_bdry).1

  obtain ⟨x_out, ε_out, hε_out_cases, hMono_xout, hPer_xout, hSurj_xout, hSeg_xout⟩ :=
    simple_poly_periodic_strip_calibration γ_out C_out.reverse hPos_CoutRev
      h3_CoutRev hNodup_CoutRev hCont_γout hPer_γout hMod4_γout
      (by
        have hEq : (⋃ i : Fin C_out.reverse.length,
            segment ℝ (C_out.reverse[i.val]'i.isLt)
              (C_out.reverse[(i.val + 1) % C_out.reverse.length]'(Nat.mod_lt _ hPos_CoutRev))) =
            cycCarrier C_out.reverse := by
          simp only [cycCarrier, hPos_CoutRev, ↓reduceDIte]
        rw [hEq, hCycCarrier_rev C_out hPos_Cout, hCar_Cout, hRange_γout])
      (fun i j => by
        dsimp only
        rw [segment_symm ℝ (C_out.reverse[i.val]'i.isLt),
            segment_symm ℝ (C_out.reverse[j.val]'j.isLt),
            hSurfSegInter hSurf_norm _ (hEdgeOutRev_swap_in_dir i) _ (hEdgeOutRev_swap_in_dir j),
            Set.pair_comm (C_out.reverse[(i.val + 1) % C_out.reverse.length]'_),
            Set.pair_comm (C_out.reverse[(j.val + 1) % C_out.reverse.length]'_)])
      (fun i k => by
        have h1 := hUnit_strip1 k 0 ⟨le_rfl, zero_le_one⟩
        rw [add_zero, sub_zero, one_smul, zero_smul, add_zero] at h1
        let j : Fin 4 := ⟨(k % 4).toNat, by
          have hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          have hk1 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
          omega⟩
        have hmark : γ_out (k : ℝ) ∈ markPts := by
          change g_out (modelCoreStripMap ((k : ℝ), 1)) ∈ markPts
          rw [h1]
          exact hMark_outCorner j
        rw [openSegment_symm]
        exact hMarkAvoid_norm _ hmark _ (hEdgeOutRev_swap_in_dir i))
      (fun i k a b ha hb hγa hγb hOpenSub lam hlam => by
        let p := C_out.reverse[i.val]'i.isLt
        let q := C_out.reverse[(i.val + 1) % C_out.reverse.length]'(Nat.mod_lt _ hPos_CoutRev)
        have hpq_ne : p ≠ q := by
          intro heq
          have hidx_eq := (hNodup_CoutRev.getElem_inj_iff
            (hi := i.isLt) (hj := Nat.mod_lt _ hPos_CoutRev)).mp heq
          have hi_lt := i.isLt
          by_cases hlast : i.val + 1 < C_out.reverse.length
          · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; omega
          · have hlast' : i.val + 1 = C_out.reverse.length := by omega
            rw [hlast', Nat.mod_self] at hidx_eq; omega
        have hab_ne : a ≠ b := fun h => hpq_ne (by dsimp [p, q]; rw [← hγa, ← hγb, h])
        have hlt_mm : min a b < max a b := by
          rcases lt_or_gt_of_ne hab_ne with h | h
          · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
          · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        have hk_lo : (k : ℝ) ≤ min a b := le_min ha.1 hb.1
        have hk_hi : max a b ≤ (k : ℝ) + 1 := max_le ha.2 hb.2
        have hNoVert : ∀ x ∈ Set.Ioo (min a b) (max a b),
            modelCoreStripMap (x, 1) ∉ annSurfVerts domTris_out := by
          intro x hx hu
          have hmark : γ_out x ∈ markPts := hMark_outVert _ hu
          have hopen_qp : γ_out x ∈ openSegment ℝ q p := by
            rw [openSegment_symm]
            exact hOpenSub (Set.mem_image_of_mem γ_out hx)
          exact hMarkAvoid_norm _ hmark _ (hEdgeOutRev_swap_in_dir i) hopen_qp
        obtain ⟨d, hd_mem, hd_sub⟩ :=
          hSingleTri_out domTris_out k (min a b) (max a b) hPA_out.1 hPA_out.2.1
            hk_lo hlt_mm hk_hi hNoVert
        have hseg_ab : segment ℝ (modelCoreStripMap (a, 1)) (modelCoreStripMap (b, 1)) ⊆
            annTriSet d := by
          rcases le_total a b with hle | hge
          · simpa only [min_eq_left hle, max_eq_right hle] using hd_sub
          · rw [segment_symm]
            simpa only [min_eq_right hge, max_eq_left hge] using hd_sub
        let sa : ℝ := a - (k : ℝ)
        let sb : ℝ := b - (k : ℝ)
        have hsa : sa ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [sa]; linarith [ha.1], by dsimp [sa]; linarith [ha.2]⟩
        have hsb : sb ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [sb]; linarith [hb.1], by dsimp [sb]; linarith [hb.2]⟩
        let slam : ℝ := (1 - lam) * sa + lam * sb
        have hslam : slam ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hConvLo (by linarith [hlam.2]) hlam.1 (by ring) hsa.1 hsb.1,
           hConvHi (by linarith [hlam.2]) hlam.1 (by ring) hsa.2 hsb.2⟩
        have hmap_aff : modelCoreStripMap ((1 - lam) * a + lam * b, 1) =
            (1 - lam) • modelCoreStripMap (a, 1) + lam • modelCoreStripMap (b, 1) := by
          have ha_eq : a = (k : ℝ) + sa := by dsimp [sa]; ring
          have hb_eq : b = (k : ℝ) + sb := by dsimp [sb]; ring
          have hlam_eq : (1 - lam) * a + lam * b = (k : ℝ) + slam := by dsimp [slam, sa, sb]; ring
          rw [hlam_eq, hUnit_strip1 k slam hslam,
              ha_eq, hUnit_strip1 k sa hsa,
              hb_eq, hUnit_strip1 k sb hsb]
          dsimp only [slam]
          module
        obtain ⟨A_d, hA_d⟩ := hPA_out.2.2.2 d hd_mem
        have hpa_in_d : modelCoreStripMap (a, 1) ∈ annTriSet d :=
          hseg_ab (left_mem_segment ℝ _ _)
        have hpb_in_d : modelCoreStripMap (b, 1) ∈ annTriSet d :=
          hseg_ab (right_mem_segment ℝ _ _)
        have hplam_in_d : (1 - lam) • modelCoreStripMap (a, 1) + lam • modelCoreStripMap (b, 1) ∈
            annTriSet d :=
          hseg_ab ⟨1 - lam, lam, by linarith [hlam.2], hlam.1, by ring, rfl⟩
        change (fun u => β_out (BraidClosure.mkR3 (u 0) c (u 2)))
            (modelCoreStripMap ((1 - lam) * a + lam * b, 1)) = (1 - lam) • p + lam • q
        rw [hmap_aff, hA_d hplam_in_d, hAffComb A_d, ← hA_d hpa_in_d, ← hA_d hpb_in_d]
        exact congr_arg₂ (· + ·) (congr_arg _ hγa) (congr_arg _ hγb))

  
  obtain ⟨n_core, tris_core, pos_core, cyc_in, cyc_out,
    hComb_core, hChi_comb0, hImg_comb, hInj_comb,
    hMap_cyc_in, hMap_cyc_out,
    h3_cyc_in, h3_cyc_out, hNodup_cyc_in, hNodup_cyc_out,
    hDisj_cyc, hPerm_cyc⟩ :=
    oriented_tri_surf_to_comb_surf_lift K_norm C_out C_in
      hNe_norm hSurf_norm hChi_norm0 hSkel_norm hDecomp_norm

  have hIn : 0 < cyc_in.length := by omega
  have hOut : 0 < cyc_out.length := by omega

  have hMapCycGet : ∀ (cyc : List (Fin n_core)) (C : List R3)
      (hL : 0 < cyc.length) (hC : 0 < C.length),
      cyc.map pos_core = C →
      ∀ m : ℤ, pos_core (cycGet cyc hL m) = cycGet C hC m := by
    intro cyc C hL hC hMap m
    subst hMap
    simp only [cycGet, List.length_map, List.getElem_map]

  have hLen_cyc_in : cyc_in.length = C_in.length := by
    rw [← hMap_cyc_in, List.length_map]
  have hLen_cyc_out : cyc_out.length = C_out.length := by
    rw [← hMap_cyc_out, List.length_map]

  refine ⟨domTris_in', domTris_out', n_core, tris_core, pos_core,
    cyc_in, cyc_out, hIn, hOut, x_in, x_out, ε_out,
    hPA_in', hDet_in', hPA_out', hDet_out',
    hComb_core, hChi_comb0, hImg_comb.trans hCar_norm, hInj_comb,
    h3_cyc_in, h3_cyc_out, hNodup_cyc_in, hNodup_cyc_out,
    hDisj_cyc, hPerm_cyc,
    hMono_xin,
    by rw [hLen_cyc_in]; exact hPer_xin,
    hSurj_xin,
    hε_out_cases,
    hMono_xout,
    by rw [hLen_cyc_out, ← List.length_reverse]; exact hPer_xout,
    hSurj_xout,
    ?_, ?_, ?_, ?_⟩
  · intro m lam hlam
    dsimp only
    rw [hMapCycGet cyc_in C_in hIn hPos_Cin hMap_cyc_in m,
        hMapCycGet cyc_in C_in hIn hPos_Cin hMap_cyc_in (m + 1)]
    exact hSeg_xin m lam hlam
  · intro m lam hlam
    dsimp only
    let hRev : 0 < cyc_out.reverse.length :=
      Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
    have hMap_rev : cyc_out.reverse.map pos_core = C_out.reverse := by
      rw [List.map_reverse, hMap_cyc_out]
    rw [hMapCycGet cyc_out.reverse C_out.reverse hRev hPos_CoutRev hMap_rev m,
        hMapCycGet cyc_out.reverse C_out.reverse hRev hPos_CoutRev hMap_rev (m + 1)]
    exact hSeg_xout m lam hlam
  · intro x
    dsimp only
    let p := modelCoreStripMap (x, 0)
    let u_c := BraidClosure.mkR3 (p 0) c (p 2)
    obtain ⟨hb_uc, h0_uc, h1_uc, hang_uc⟩ := hAng_strip0 c x hc
    have hsh_uc : u_c ∈ plTorusShell (1 / 4) (5 / 16) :=
      hSub_Sin ⟨hb_uc, h0_uc, h1_uc⟩
    rw [hInv_in u_c hsh_uc]
    exact hang_uc
  · intro x
    dsimp only
    let p := modelCoreStripMap (x, 1)
    let u_c := BraidClosure.mkR3 (p 0) c (p 2)
    obtain ⟨hb_uc, h0_uc, h1_uc, hang_uc⟩ := hAng_strip1 c x hc
    have hsh_uc : u_c ∈ plTorusShell (7 / 16) (1 / 2) :=
      hSub_Sout ⟨hb_uc, h0_uc, h1_uc⟩
    rw [hInv_out u_c hsh_uc]
    exact hang_uc


theorem exists_shortest_seam_slit_data : ∀ (n : ℕ) (tris : List (CombTri n)) (cyc_in cyc_out : List (Fin n))
      (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length),
      IsCombOrientedSurf2 n tris →
      3 ≤ cyc_in.length → 3 ≤ cyc_out.length →
      cyc_in.Nodup → cyc_out.Nodup →
      Disjoint ({v : Fin n | v ∈ cyc_in}) ({v : Fin n | v ∈ cyc_out}) →
      (combBdryEdges tris).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) →
      ∃ (k s_in s_out : ℕ) (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
        (plusVerts minusVerts : Fin (k + 1) → List (Fin n)),
        IsValidAnnulusSlitData n k s_in s_out tris cyc_in cyc_out hIn hOut
          alpha hk_len plusVerts minusVerts :=
by
  classical
  intro n tris cyc_in cyc_out hIn hOut hSurf h3In h3Out _hNodupIn _hNodupOut hDisj hPerm
  obtain ⟨_hNe, _hTriNodup, _hDirNodup, hTriNe, hFan, hConn⟩ := hSurf

  
  have hGetCongr : ∀ (L : List (Fin n)) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i _ hi hj rfl; rfl

  have hLinArrLen : ∀ (L : List (Fin n)), (combLinFanArrows L).length = L.length - 1 := by
    intro L; simp [combLinFanArrows]

  have hLinArrGet : ∀ (L : List (Fin n)) (m : ℕ) (hm : m < (combLinFanArrows L).length),
      (combLinFanArrows L)[m]'hm =
        (L[m]'(by simp [combLinFanArrows] at hm; omega),
         L[m + 1]'(by simp [combLinFanArrows] at hm; omega)) := by
    intro L m hm
    simp [combLinFanArrows]

  have hCycArrLen : ∀ (L : List (Fin n)), (cycEdgeList L).length = L.length := by
    intro L; simp [cycEdgeList]

  have hCycArrGet : ∀ (L : List (Fin n)) (m : ℕ) (hm : m < (cycEdgeList L).length),
      (cycEdgeList L)[m]'hm =
        (L[m]'(by simp [cycEdgeList] at hm; omega),
         L[(m + 1) % L.length]'(Nat.mod_lt _ (by simp [cycEdgeList] at hm; omega))) := by
    intro L m hm
    simp [cycEdgeList]

  have hCycGetNat : ∀ (L : List (Fin n)) (hL : 0 < L.length) (m : ℕ),
      cycGet L hL (m : ℤ) = L[m % L.length]'(Nat.mod_lt _ hL) := by
    intro L hL m
    unfold cycGet
    apply hGetCongr L
    rw [← Int.natCast_emod, Int.toNat_natCast]

  have hBdryMem : ∀ a b : Fin n,
      (a, b) ∈ combBdryEdges tris ↔
        (a, b) ∈ combDirEdges tris ∧ (b, a) ∉ combDirEdges tris := by
    intro a b
    simp [combBdryEdges]

  have hCycEdgeEnds : ∀ (L : List (Fin n)) (e : Fin n × Fin n),
      e ∈ cycEdgeList L → e.1 ∈ L ∧ e.2 ∈ L := by
    intro L e he
    simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨i, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  
  
  
  have hDirFst : ∀ v x : Fin n,
      (v, x) ∈ combDirEdges tris ↔ x ∈ (combLinkArrows tris v).map Prod.fst := by
    intro v x
    simp only [combDirEdges, combLinkArrows, List.mem_flatMap, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨h12, h23, h31⟩ := hTriNe t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.1, t.2.2), ⟨t, ht, by simp⟩, rfl⟩
      · exact ⟨(t.2.2, t.1), ⟨t, ht, by simp [Ne.symm h12]⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), ⟨t, ht, by simp [h31, Ne.symm h23]⟩, rfl⟩
    · rintro ⟨p, ⟨t, ht, hfm⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      split_ifs at hfm with hv1 hv2 hv3
      · injection hfm with hfm; subst hfm; subst hv1; simp
      · injection hfm with hfm; subst hfm; subst hv2; simp
      · injection hfm with hfm; subst hfm; subst hv3; simp

  have hDirSnd : ∀ v x : Fin n,
      (x, v) ∈ combDirEdges tris ↔ x ∈ (combLinkArrows tris v).map Prod.snd := by
    intro v x
    simp only [combDirEdges, combLinkArrows, List.mem_flatMap, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨h12, h23, h31⟩ := hTriNe t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.2, t.1), ⟨t, ht, by simp [Ne.symm h12]⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), ⟨t, ht, by simp [h31, Ne.symm h23]⟩, rfl⟩
      · exact ⟨(t.2.1, t.2.2), ⟨t, ht, by simp⟩, rfl⟩
    · rintro ⟨p, ⟨t, ht, hfm⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      split_ifs at hfm with hv1 hv2 hv3
      · injection hfm with hfm; subst hfm; subst hv1; simp
      · injection hfm with hfm; subst hfm; subst hv2; simp
      · injection hfm with hfm; subst hfm; subst hv3; simp

  have hFanDichotomy : ∀ v : Fin n,
      ((∃ x : Fin n, (v, x) ∈ combBdryEdges tris) →
        ∃ (us : List (Fin n)) (h2 : 2 ≤ us.length),
          us.Nodup ∧
          v ∉ us ∧
          (combLinkArrows tris v).Perm (combLinFanArrows us) ∧
          (∀ x : Fin n, (v, x) ∈ combBdryEdges tris → x = us[0]'(by omega)) ∧
          (∀ x : Fin n, (x, v) ∈ combBdryEdges tris → x = us[us.length - 1]'(by omega)) ∧
          (∀ x : Fin n,
            (v, x) ∈ combDirEdges tris →
            (x, v) ∈ combDirEdges tris →
            ∃ (r : ℕ) (hr : r < us.length),
              0 < r ∧ r + 1 < us.length ∧ x = us[r]'hr)) ∧
      ((∀ x : Fin n, (v, x) ∉ combBdryEdges tris) →
        ∃ us : List (Fin n),
          3 ≤ us.length ∧
          us.Nodup ∧
          v ∉ us ∧
          (combLinkArrows tris v).Perm (cycEdgeList us) ∧
          (∀ x : Fin n, (v, x) ∈ combDirEdges tris → x ∈ us)) := by
    intro v
    obtain ⟨us, hNodup, hv_not, hBranch⟩ := (hFan v).2
    rcases hBranch with ⟨h3, hPermCyc⟩ | ⟨h2, hPermLin⟩
    · have hPermCyc' : (combLinkArrows tris v).Perm (cycEdgeList us) := hPermCyc
      have hOutIff : ∀ x : Fin n, (v, x) ∈ combDirEdges tris ↔ x ∈ us := by
        intro x
        rw [hDirFst, (hPermCyc'.map Prod.fst).mem_iff]
        simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact List.getElem_mem _
        · intro hx
          rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
          exact ⟨(_, _), ⟨⟨m, hm⟩, rfl⟩, rfl⟩
      have hInIff : ∀ x : Fin n, (x, v) ∈ combDirEdges tris ↔ x ∈ us := by
        intro x
        rw [hDirSnd, (hPermCyc'.map Prod.snd).mem_iff]
        simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact List.getElem_mem _
        · intro hx
          rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
          let d := us.length
          have hd_pos : 0 < d := by omega
          let idx := (m + d - 1) % d
          have hidx : idx < d := Nat.mod_lt _ hd_pos
          have hmod : (idx + 1) % d = m := by
            dsimp only [idx]
            rw [Nat.mod_add_mod]
            have hadd : m + d - 1 + 1 = m + d := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
          refine ⟨(us[idx]'hidx, us[(idx + 1) % d]'(Nat.mod_lt _ hd_pos)), ⟨⟨idx, hidx⟩, rfl⟩, ?_⟩
          exact hGetCongr us _ hm hmod
      have hNoOutBdry : ∀ x : Fin n, (v, x) ∉ combBdryEdges tris := by
        intro x hxB
        rw [hBdryMem, hOutIff, hInIff] at hxB
        exact hxB.2 hxB.1
      refine ⟨fun ⟨x, hxB⟩ => absurd hxB (hNoOutBdry x), fun _ => ?_⟩
      exact ⟨us, h3, hNodup, hv_not, hPermCyc', fun x hx => (hOutIff x).mp hx⟩
    · have hPermLin' : (combLinkArrows tris v).Perm (combLinFanArrows us) := hPermLin
      have hOutIff : ∀ x : Fin n,
          (v, x) ∈ combDirEdges tris ↔
            ∃ (r : ℕ) (hr : r + 1 < us.length), us[r]'(Nat.lt_of_succ_lt hr) = x := by
        intro x
        rw [hDirFst, (hPermLin'.map Prod.fst).mem_iff]
        simp only [combLinFanArrows, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
          exact ⟨i.val, Nat.add_lt_of_lt_sub i.isLt, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨(_, _), ⟨⟨r, by omega⟩, rfl⟩, rfl⟩
      have hInIff : ∀ x : Fin n,
          (x, v) ∈ combDirEdges tris ↔
            ∃ (q : ℕ) (hq : q < us.length), 0 < q ∧ us[q]'hq = x := by
        intro x
        rw [hDirSnd, (hPermLin'.map Prod.snd).mem_iff]
        simp only [combLinFanArrows, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
          exact ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt, Nat.succ_pos _, rfl⟩
        · rintro ⟨q, hq, hq0, rfl⟩
          refine ⟨(_, _), ⟨⟨q - 1, by omega⟩, rfl⟩, ?_⟩
          dsimp only
          exact hGetCongr us _ hq (by omega)
      have hFirstBdry : (v, us[0]'(by omega)) ∈ combBdryEdges tris := by
        rw [hBdryMem, hOutIff, hInIff]
        refine ⟨⟨0, by omega, rfl⟩, ?_⟩
        rintro ⟨q, hq, hq0, hEq⟩
        have hq_eq : q = 0 := (hNodup.getElem_inj_iff (hi := hq) (hj := by omega)).mp hEq
        omega
      refine ⟨fun _ => ⟨us, h2, hNodup, hv_not, hPermLin', ?_, ?_, ?_⟩,
        fun hNo => absurd hFirstBdry (hNo _)⟩
      · intro x hxB
        rw [hBdryMem, hOutIff, hInIff] at hxB
        rcases hxB.1 with ⟨r, hr, rfl⟩
        by_cases hr0 : 0 < r
        · exfalso; exact hxB.2 ⟨r, Nat.lt_of_succ_lt hr, hr0, rfl⟩
        · exact hGetCongr us _ _ (by omega)
      · intro x hxB
        rw [hBdryMem, hInIff, hOutIff] at hxB
        rcases hxB.1 with ⟨q, hq, hq0, rfl⟩
        by_cases hq1 : q + 1 < us.length
        · exfalso; exact hxB.2 ⟨q, hq1, rfl⟩
        · exact hGetCongr us hq _ (by omega)
      · intro x hxOut hxIn
        rw [hOutIff] at hxOut
        rw [hInIff] at hxIn
        rcases hxOut with ⟨r, hr, hrx⟩
        rcases hxIn with ⟨q, hq, hq0, hqx⟩
        have hrq : r = q :=
          (hNodup.getElem_inj_iff (hi := Nat.lt_of_succ_lt hr) (hj := hq)).mp (hrx.trans hqx.symm)
        subst hrq
        exact ⟨r, Nat.lt_of_succ_lt hr, hq0, hr, hrx.symm⟩

  
  
  
  let Adj : Fin n → Fin n → Prop :=
    fun a b => ∃ t ∈ tris, a ∈ combTriFinset t ∧ b ∈ combTriFinset t
  let SeamWalk : ℕ → Prop := fun m =>
    ∃ (L : List (Fin n)) (hL : L.length = m + 1),
      L[0]'(by omega) ∈ cyc_in ∧
      L[m]'(by omega) ∈ cyc_out ∧
      ∀ (r : ℕ) (hr : r < m),
        Adj (L[r]'(by omega)) (L[r + 1]'(by omega))

  have hWalkFromRT : ∀ (u w : Fin n), Relation.ReflTransGen Adj u w →
      ∃ (m : ℕ) (L : List (Fin n)) (hL : L.length = m + 1),
        L[0]'(by omega) = u ∧
        L[m]'(by omega) = w ∧
        ∀ (r : ℕ) (hr : r < m),
          Adj (L[r]'(by omega)) (L[r + 1]'(by omega)) := by
    intro u w hRT
    refine Relation.ReflTransGen.head_induction_on hRT ?_ ?_
    · exact ⟨0, [w], rfl, rfl, rfl, fun r hr => by omega⟩
    · intro a c hac _ ih
      rcases ih with ⟨m, L, hL, h0, hm, hadj⟩
      refine ⟨m + 1, a :: L, by simp [hL], rfl, ?_, ?_⟩
      · simpa using hm
      · intro r hr
        cases r with
        | zero =>
          change Adj a (L[0]'(by omega))
          rwa [h0]
        | succ r0 =>
          exact hadj r0 (by omega)

  have hExWalk : ∃ m : ℕ, SeamWalk m := by
    obtain ⟨m, L, hL, h0, hm, hadj⟩ := hWalkFromRT (cyc_in[0]'hIn) (cyc_out[0]'hOut)
      (hConn (cyc_in[0]'hIn) (cyc_out[0]'hOut))
    exact ⟨m, L, hL, h0 ▸ List.getElem_mem _, hm ▸ List.getElem_mem _, hadj⟩

  let k : ℕ := Nat.find hExWalk
  obtain ⟨alpha, hk_len, h_in0, h_outk, h_adj⟩ : SeamWalk k := Nat.find_spec hExWalk
  have h_min : ∀ m : ℕ, m < k → ¬ SeamWalk m := fun m hm => Nat.find_min hExWalk hm

  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    have h_eq : alpha[0]'(by omega) = alpha[k]'(by omega) := hGetCongr alpha _ _ hkz.symm
    have hin : alpha[0]'(by omega) ∈ ({v : Fin n | v ∈ cyc_in}) := h_in0
    have hout : alpha[0]'(by omega) ∈ ({v : Fin n | v ∈ cyc_out}) := h_eq ▸ h_outk
    exact Set.disjoint_left.mp hDisj hin hout

  have hNodup_alpha : alpha.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj_len hEqOpt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj_len,
        Option.some.injEq] at hEqOpt
    let beta : List (Fin n) := alpha.take i ++ alpha.drop j
    let m' : ℕ := i + k - j
    have hm'_lt : m' < k := by omega
    have hbeta_len : beta.length = m' + 1 := by
      simp only [beta, List.length_append, List.length_take, List.length_drop, hk_len]
      omega
    have hbeta_get : ∀ (b : ℕ) (hb : b < m' + 1),
        beta[b]'(by omega) =
          if hbi : b < i then alpha[b]'(by omega)
          else alpha[j + (b - i)]'(by omega) := by
      intro b hb
      have htake_len : (alpha.take i).length = i := by simp [hk_len]; omega
      by_cases hbi : b < i
      · simp only [hbi, ↓reduceDIte, beta]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      · simp only [hbi, ↓reduceDIte, beta]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        exact hGetCongr alpha _ _ (by omega)
    refine h_min m' hm'_lt ⟨beta, hbeta_len, ?_, ?_, ?_⟩
    · rw [hbeta_get 0 (by omega)]
      split_ifs with h0i
      · exact h_in0
      · have hi0 : i = 0 := by omega
        have hj_eq : alpha[j + (0 - i)]'(by omega) = alpha[0]'(by omega) := by
          calc alpha[j + (0 - i)]'(by omega)
              = alpha[j]'hj_len := hGetCongr alpha _ _ (by omega)
            _ = alpha[i]'(by omega) := hEqOpt.symm
            _ = alpha[0]'(by omega) := hGetCongr alpha _ _ hi0
        rwa [hj_eq]
    · rw [hbeta_get m' (by omega)]
      have hni : ¬ (m' < i) := by omega
      simp only [hni, ↓reduceDIte]
      have h_end : alpha[j + (m' - i)]'(by omega) = alpha[k]'(by omega) :=
        hGetCongr alpha _ _ (by omega)
      rwa [h_end]
    · intro r hr
      rw [hbeta_get r (by omega), hbeta_get (r + 1) (by omega)]
      by_cases hr1 : r + 1 < i
      · have hr0 : r < i := by omega
        simp only [hr0, hr1, ↓reduceDIte]
        exact h_adj r (by omega)
      · by_cases hr0 : r < i
        · simp only [hr0, hr1, ↓reduceDIte]
          have hri : r + 1 = i := by omega
          have heq_r1 : alpha[j + (r + 1 - i)]'(by omega) = alpha[r + 1]'(by omega) := by
            calc alpha[j + (r + 1 - i)]'(by omega)
                = alpha[j]'hj_len := hGetCongr alpha _ _ (by omega)
              _ = alpha[i]'(by omega) := hEqOpt.symm
              _ = alpha[r + 1]'(by omega) := hGetCongr alpha _ _ hri.symm
          rw [heq_r1]
          exact h_adj r (by omega)
        · simp only [hr0, hr1, ↓reduceDIte]
          have hstep : alpha[j + (r + 1 - i)]'(by omega) =
              alpha[j + (r - i) + 1]'(by omega) := hGetCongr alpha _ _ (by omega)
          rw [hstep]
          exact h_adj (j + (r - i)) (by omega)

  have hIn_iff : ∀ i : Fin (k + 1),
      alpha[i.val]'(by have := i.isLt; omega) ∈ cyc_in ↔ i.val = 0 := by
    intro i
    have hi := i.isLt
    constructor
    · intro hmem
      by_contra hne
      let beta := alpha.drop i.val
      let m' := k - i.val
      have hm'_lt : m' < k := by omega
      have hbeta_len : beta.length = m' + 1 := by simp [beta, hk_len]; omega
      refine h_min m' hm'_lt ⟨beta, hbeta_len, ?_, ?_, ?_⟩
      · simp only [beta, List.getElem_drop, Nat.add_zero]
        exact hmem
      · simp only [beta, List.getElem_drop]
        have heq_k : alpha[i.val + m']'(by omega) = alpha[k]'(by omega) :=
          hGetCongr alpha _ _ (by omega)
        rwa [heq_k]
      · intro r hr
        simp only [beta, List.getElem_drop]
        have heq_r1 : alpha[i.val + (r + 1)]'(by omega) = alpha[i.val + r + 1]'(by omega) :=
          hGetCongr alpha _ _ (by omega)
        rw [heq_r1]
        exact h_adj (i.val + r) (by omega)
    · intro h0
      rw [hGetCongr alpha _ (by omega) h0]
      exact h_in0

  have hOut_iff : ∀ i : Fin (k + 1),
      alpha[i.val]'(by have := i.isLt; omega) ∈ cyc_out ↔ i.val = k := by
    intro i
    have hi := i.isLt
    constructor
    · intro hmem
      by_contra hne
      let beta := alpha.take (i.val + 1)
      let m' := i.val
      have hm'_lt : m' < k := by omega
      have hbeta_len : beta.length = m' + 1 := by simp [beta, hk_len]; omega
      refine h_min m' hm'_lt ⟨beta, hbeta_len, ?_, ?_, ?_⟩
      · simp only [beta, List.getElem_take]
        exact h_in0
      · simp only [beta, List.getElem_take]
        exact hmem
      · intro r hr
        simp only [beta, List.getElem_take]
        exact h_adj r (by omega)
    · intro hk_eq
      rw [hGetCongr alpha _ (by omega) hk_eq]
      exact h_outk

  have hChordless : ∀ i j : Fin (k + 1), i.val + 2 ≤ j.val →
      ∀ t ∈ tris, ¬ (alpha[i.val]'(by have := i.isLt; omega) ∈ combTriFinset t ∧
                     alpha[j.val]'(by have := j.isLt; omega) ∈ combTriFinset t) := by
    intro i j hij t ht ⟨hmem_i, hmem_j⟩
    have hi := i.isLt
    have hj := j.isLt
    have hChord : Adj (alpha[i.val]'(by omega)) (alpha[j.val]'(by omega)) :=
      ⟨t, ht, hmem_i, hmem_j⟩
    let beta : List (Fin n) := alpha.take (i.val + 1) ++ alpha.drop j.val
    let m' : ℕ := i.val + 1 + k - j.val
    have hm'_lt : m' < k := by omega
    have hbeta_len : beta.length = m' + 1 := by
      simp only [beta, List.length_append, List.length_take, List.length_drop, hk_len]
      omega
    have hbeta_get : ∀ (b : ℕ) (hb : b < m' + 1),
        beta[b]'(by omega) =
          if hbi : b < i.val + 1 then alpha[b]'(by omega)
          else alpha[j.val + (b - (i.val + 1))]'(by omega) := by
      intro b hb
      have htake_len : (alpha.take (i.val + 1)).length = i.val + 1 := by simp [hk_len]; omega
      by_cases hbi : b < i.val + 1
      · simp only [hbi, ↓reduceDIte, beta]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      · simp only [hbi, ↓reduceDIte, beta]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        exact hGetCongr alpha _ _ (by omega)
    refine h_min m' hm'_lt ⟨beta, hbeta_len, ?_, ?_, ?_⟩
    · rw [hbeta_get 0 (by omega)]
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      exact h_in0
    · rw [hbeta_get m' (by omega)]
      have hni : ¬ (m' < i.val + 1) := by omega
      simp only [hni, ↓reduceDIte]
      have h_end : alpha[j.val + (m' - (i.val + 1))]'(by omega) = alpha[k]'(by omega) :=
        hGetCongr alpha _ _ (by omega)
      rwa [h_end]
    · intro r hr
      rw [hbeta_get r (by omega), hbeta_get (r + 1) (by omega)]
      by_cases hr_lt : r < i.val
      · have hr0 : r < i.val + 1 := by omega
        have hr1 : r + 1 < i.val + 1 := by omega
        simp only [hr0, hr1, ↓reduceDIte]
        exact h_adj r (by omega)
      · by_cases hr_eq : r = i.val
        · have hr0 : r < i.val + 1 := by omega
          have hr1 : ¬ (r + 1 < i.val + 1) := by omega
          simp only [hr0, hr1, ↓reduceDIte]
          have h_left : alpha[r]'(by omega) = alpha[i.val]'(by omega) := hGetCongr alpha _ _ hr_eq
          have h_right : alpha[j.val + (r + 1 - (i.val + 1))]'(by omega) = alpha[j.val]'(by omega) :=
            hGetCongr alpha _ _ (by omega)
          rw [h_left, h_right]
          exact hChord
        · have hr0 : ¬ (r < i.val + 1) := by omega
          have hr1 : ¬ (r + 1 < i.val + 1) := by omega
          simp only [hr0, hr1, ↓reduceDIte]
          have hstep : alpha[j.val + (r + 1 - (i.val + 1))]'(by omega) =
              alpha[j.val + (r - (i.val + 1)) + 1]'(by omega) := hGetCongr alpha _ _ (by omega)
          rw [hstep]
          exact h_adj (j.val + (r - (i.val + 1))) (by omega)

  have hInt_edges : ∀ i : Fin k,
      (alpha[i.val]'(by have := i.isLt; omega),
       alpha[i.val + 1]'(by have := i.isLt; omega)) ∈ combDirEdges tris ∧
      (alpha[i.val + 1]'(by have := i.isLt; omega),
       alpha[i.val]'(by have := i.isLt; omega)) ∈ combDirEdges tris := by
    intro i
    have hi := i.isLt
    let u := alpha[i.val]'(by omega)
    let v := alpha[i.val + 1]'(by omega)
    have huv_ne : u ≠ v := by
      intro heq
      have hidx := (hNodup_alpha.getElem_inj_iff (hi := by omega) (hj := by omega)).mp heq
      omega
    have hEitherDir : (u, v) ∈ combDirEdges tris ∨ (v, u) ∈ combDirEdges tris := by
      obtain ⟨t, ht, hu_t, hv_t⟩ := h_adj i.val hi
      change u ∈ combTriFinset t at hu_t
      change v ∈ combTriFinset t at hv_t
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_t hv_t
      rcases hu_t with hu1 | hu2 | hu3 <;> rcases hv_t with hv1 | hv2 | hv3
      · exact absurd (hu1.trans hv1.symm) huv_ne
      · left; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu1, hv2]⟩
      · right; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu1, hv3]⟩
      · right; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu2, hv1]⟩
      · exact absurd (hu2.trans hv2.symm) huv_ne
      · left; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu2, hv3]⟩
      · left; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu3, hv1]⟩
      · right; exact List.mem_flatMap.mpr ⟨t, ht, by simp [hu3, hv2]⟩
      · exact absurd (hu3.trans hv3.symm) huv_ne
    have hNotIn_v : v ∉ cyc_in := by
      intro hv_in
      have h := (hIn_iff ⟨i.val + 1, by omega⟩).mp hv_in
      dsimp only at h
      omega
    have hNotOut_u : u ∉ cyc_out := by
      intro hu_out
      have h := (hOut_iff ⟨i.val, by omega⟩).mp hu_out
      dsimp only at h
      omega
    have hNoBdry_uv : (u, v) ∉ combBdryEdges tris := by
      intro hB
      rcases List.mem_append.mp (hPerm.mem_iff.mp hB) with hInE | hOutE
      · exact hNotIn_v (hCycEdgeEnds cyc_in (u, v) hInE).2
      · exact hNotOut_u (hCycEdgeEnds cyc_out (u, v) hOutE).1
    have hNoBdry_vu : (v, u) ∉ combBdryEdges tris := by
      intro hB
      rcases List.mem_append.mp (hPerm.mem_iff.mp hB) with hInE | hOutE
      · exact hNotIn_v (hCycEdgeEnds cyc_in (v, u) hInE).1
      · exact hNotOut_u (hCycEdgeEnds cyc_out (v, u) hOutE).2
    rcases hEitherDir with huv | hvu
    · refine ⟨huv, ?_⟩
      by_contra hnvu
      exact hNoBdry_uv ((hBdryMem u v).mpr ⟨huv, hnvu⟩)
    · refine ⟨?_, hvu⟩
      by_contra hnuv
      exact hNoBdry_vu ((hBdryMem v u).mpr ⟨hvu, hnuv⟩)

  
  
  
  have hLinSplit : ∀ (v : Fin n) (us : List (Fin n)) (r : ℕ) (hr : r < us.length),
      us.Nodup →
      v ∉ us →
      0 < r →
      r + 1 < us.length →
      us[r]'hr ∈ alpha →
      let sideA := us.take (r + 1)
      let sideB := us.drop r
      2 ≤ sideA.length ∧ sideA.Nodup ∧ v ∉ sideA ∧
      2 ≤ sideB.length ∧ sideB.Nodup ∧ v ∉ sideB ∧
      combLinFanArrows us = combLinFanArrows sideA ++ combLinFanArrows sideB ∧
      (∀ u : Fin n, u ∉ alpha → ¬ (u ∈ sideA ∧ u ∈ sideB)) ∧
      (∀ hA : 0 < sideA.length, ∀ hB : 0 < sideB.length,
        sideA[0]'hA = us[0]'(by omega) ∧
        sideA[sideA.length - 1]'(Nat.sub_lt hA Nat.zero_lt_one) = us[r]'hr ∧
        sideB[0]'hB = us[r]'hr ∧
        sideB[sideB.length - 1]'(Nat.sub_lt hB Nat.zero_lt_one) =
          us[us.length - 1]'(by omega)) := by
    intro v us r hr hNodup hv_not hr0 hr1 hr_alpha
    dsimp only
    have hLenA : (us.take (r + 1)).length = r + 1 := by simp; omega
    have hLenB : (us.drop r).length = us.length - r := by simp
    refine ⟨by omega, hNodup.sublist (List.take_sublist _ _),
      fun hm => hv_not (List.mem_of_mem_take hm),
      by omega, hNodup.sublist (List.drop_sublist _ _),
      fun hm => hv_not (List.mem_of_mem_drop hm), ?_, ?_, ?_⟩
    · have hArrLenA : (combLinFanArrows (us.take (r + 1))).length = r := by
        rw [hLinArrLen, hLenA]; omega
      have hArrLenB : (combLinFanArrows (us.drop r)).length = us.length - r - 1 := by
        rw [hLinArrLen, hLenB]
      refine List.ext_getElem ?_ ?_
      · rw [List.length_append, hLinArrLen, hArrLenA, hArrLenB]; omega
      · intro m hm1 hm2
        have hm_lt : m < us.length - 1 := hLinArrLen us ▸ hm1
        rw [hLinArrGet us m hm1]
        by_cases hmr : m < r
        · rw [List.getElem_append_left (by omega), hLinArrGet (us.take (r + 1)) m (by omega)]
          simp only [List.getElem_take]
        · rw [List.getElem_append_right (by omega), hLinArrGet (us.drop r) _ (by omega)]
          simp only [List.getElem_drop]
          exact Prod.ext (hGetCongr us _ _ (by omega)) (hGetCongr us _ _ (by omega))
    · intro u hu_not ⟨huA, huB⟩
      rcases List.mem_iff_getElem.mp huA with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp huB with ⟨b, hb, hEqB⟩
      simp only [List.getElem_take] at hEqB hu_not
      simp only [List.getElem_drop] at hEqB
      have hab : r + b = a :=
        (hNodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hEqB
      have har : a = r := by omega
      rw [hGetCongr us _ hr har] at hu_not
      exact hu_not hr_alpha
    · intro hA hB
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simp only [List.getElem_take]
        exact hGetCongr us _ hr (by omega)
      · simp only [List.getElem_drop]
        exact hGetCongr us _ hr (by omega)
      · simp only [List.getElem_drop]
        exact hGetCongr us _ _ (by omega)

  have hCycSplit : ∀ (v w_next w_prev : Fin n) (us : List (Fin n)),
      3 ≤ us.length →
      us.Nodup →
      v ∉ us →
      w_next ∈ us →
      w_prev ∈ us →
      w_next ≠ w_prev →
      w_next ∈ alpha →
      w_prev ∈ alpha →
      ∃ pv mv : List (Fin n),
        2 ≤ pv.length ∧ pv.Nodup ∧ v ∉ pv ∧
        2 ≤ mv.length ∧ mv.Nodup ∧ v ∉ mv ∧
        (cycEdgeList us).Perm (combLinFanArrows pv ++ combLinFanArrows mv) ∧
        (∀ u : Fin n, u ∉ alpha → ¬ (u ∈ pv ∧ u ∈ mv)) ∧
        (∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
          pv[0]'hp = w_next ∧
          pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = w_prev ∧
          mv[0]'hm = w_prev ∧
          mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = w_next) := by
    intro v w_next w_prev us h3 hNodup hv_not hw_next hw_prev hw_ne hnext_a hprev_a
    have hd_pos : 0 < us.length := by omega
    obtain ⟨p, rfl⟩ : ∃ p, p = us.idxOf w_next := ⟨_, rfl⟩
    clear * - hGetCongr hLinArrLen hLinArrGet hCycArrLen hCycArrGet
      h3 hNodup hv_not hw_next hw_prev hw_ne hnext_a hprev_a hd_pos
    obtain ⟨p0, hp0_def⟩ : ∃ p0 : ℕ, us.idxOf w_next = p0 := ⟨_, rfl⟩
    have hp_lt : p0 < us.length := hp0_def ▸ List.idxOf_lt_length_of_mem hw_next
    have hus_p : us[p0]'hp_lt = w_next := by
      have h := List.getElem_idxOf (hp0_def.symm ▸ hp_lt)
      exact (hGetCongr us hp_lt _ hp0_def.symm).trans h
    obtain ⟨us_rot, hrot_def⟩ : ∃ us_rot : List (Fin n), us.drop p0 ++ us.take p0 = us_rot :=
      ⟨_, rfl⟩
    have hLen_rot : us_rot.length = us.length := by
      rw [← hrot_def, List.length_append, List.length_drop, List.length_take]
      omega
    have hPerm_rot : us_rot.Perm us := by
      rw [← hrot_def]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hNodup_rot : us_rot.Nodup := hPerm_rot.nodup_iff.mpr hNodup
    have hv_not_rot : v ∉ us_rot := fun hm => hv_not (hPerm_rot.mem_iff.mp hm)
    have hw_prev_rot : w_prev ∈ us_rot := hPerm_rot.mem_iff.mpr hw_prev
    have hRotGet : ∀ (m : ℕ) (hm : m < us.length),
        us_rot[m]'(by omega) = us[(p0 + m) % us.length]'(Nat.mod_lt _ hd_pos) := by
      intro m hm
      have hdrop_len : (us.drop p0).length = us.length - p0 := List.length_drop
      have h_lhs : us_rot[m]'(by omega) = (us.drop p0 ++ us.take p0)[m]'(by rw [hrot_def]; omega) := by
        subst hrot_def; rfl
      rw [h_lhs]
      by_cases hmp : m < us.length - p0
      · rw [List.getElem_append_left (by omega), List.getElem_drop]
        exact hGetCongr us _ _ (Nat.mod_eq_of_lt (by omega)).symm
      · rw [List.getElem_append_right (by omega), List.getElem_take]
        apply hGetCongr us
        rw [hdrop_len]
        have hsum : p0 + m = (m - (us.length - p0)) + us.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hRot0 : us_rot[0]'(by omega) = w_next := by
      rw [hRotGet 0 hd_pos]
      have hp_mod : (p0 + 0) % us.length = p0 := by rw [Nat.add_zero, Nat.mod_eq_of_lt hp_lt]
      exact (hGetCongr us _ hp_lt hp_mod).trans hus_p
    have hCycNodupOf : ∀ (L : List (Fin n)), L.Nodup → (cycEdgeList L).Nodup := by
      intro L hLN
      have hMapEq : (cycEdgeList L).map Prod.fst = L := by
        refine List.ext_getElem (by simp [cycEdgeList]) ?_
        intro m hm1 hm2
        simp [cycEdgeList]
      exact List.Nodup.of_map Prod.fst (hMapEq.symm ▸ hLN)
    have hCycPerm : (cycEdgeList us).Perm (cycEdgeList us_rot) := by
      rw [List.perm_ext_iff_of_nodup (hCycNodupOf us hNodup) (hCycNodupOf us_rot hNodup_rot)]
      intro e
      simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨idx, rfl⟩
        let m := (idx.val + us.length - p0) % us.length
        have hm : m < us.length := Nat.mod_lt _ hd_pos
        have hpm : (p0 + m) % us.length = idx.val := by
          dsimp only [m]
          rw [Nat.add_comm p0 _, Nat.mod_add_mod]
          have hadd : idx.val + us.length - p0 + p0 = idx.val + us.length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        have hpm1 : (p0 + (m + 1) % us.length) % us.length = (idx.val + 1) % us.length := by
          rw [Nat.add_comm p0 _, Nat.mod_add_mod, Nat.add_comm _ p0, ← Nat.add_assoc,
              ← Nat.mod_add_mod, hpm]
        refine ⟨⟨m, by omega⟩, ?_⟩
        dsimp only
        have h1 : us_rot[m]'(by omega) = us[idx.val]'idx.isLt :=
          (hRotGet m hm).trans (hGetCongr us _ _ hpm)
        have h2 : us_rot[(m + 1) % us_rot.length]'(Nat.mod_lt _ (by omega)) =
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ hd_pos) := by
          have hm1 : (m + 1) % us_rot.length < us.length :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hLen_rot
          calc us_rot[(m + 1) % us_rot.length]'(Nat.mod_lt _ (by omega))
              = us[(p0 + (m + 1) % us_rot.length) % us.length]'(Nat.mod_lt _ hd_pos) := hRotGet _ hm1
            _ = us[(idx.val + 1) % us.length]'(Nat.mod_lt _ hd_pos) := by
                apply hGetCongr us; simpa only [hLen_rot] using hpm1
        exact Prod.ext h1 h2
      · rintro ⟨m, rfl⟩
        have hm_d : m.val < us.length := by omega
        let idx := (p0 + m.val) % us.length
        have hidx : idx < us.length := Nat.mod_lt _ hd_pos
        have hpm1 : (p0 + (m.val + 1) % us.length) % us.length = (idx + 1) % us.length := by
          dsimp only [idx]
          rw [Nat.add_comm p0 _, Nat.mod_add_mod, Nat.add_comm _ p0, ← Nat.add_assoc,
              ← Nat.mod_add_mod]
        refine ⟨⟨idx, hidx⟩, ?_⟩
        dsimp only
        have h1 : us[idx]'hidx = us_rot[m.val]'m.isLt := (hRotGet m.val hm_d).symm
        have h2 : us[(idx + 1) % us.length]'(Nat.mod_lt _ hd_pos) =
            us_rot[(m.val + 1) % us_rot.length]'(Nat.mod_lt _ (by omega)) := by
          have hm1 : (m.val + 1) % us_rot.length < us.length :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hLen_rot
          symm
          calc us_rot[(m.val + 1) % us_rot.length]'(Nat.mod_lt _ (by omega))
              = us[(p0 + (m.val + 1) % us_rot.length) % us.length]'(Nat.mod_lt _ hd_pos) := hRotGet _ hm1
            _ = us[(idx + 1) % us.length]'(Nat.mod_lt _ hd_pos) := by
                apply hGetCongr us
                have hlen_mod : (m.val + 1) % us_rot.length = (m.val + 1) % us.length := by
                  congr 1
                rw [hlen_mod]
                exact hpm1
        exact Prod.ext h1 h2
    obtain ⟨q0, hq0_def⟩ : ∃ q0 : ℕ, us_rot.idxOf w_prev = q0 := ⟨_, rfl⟩
    have hq_lt_rot : q0 < us_rot.length := hq0_def ▸ List.idxOf_lt_length_of_mem hw_prev_rot
    have hq_lt : q0 < us.length := by omega
    have hrot_q : us_rot[q0]'hq_lt_rot = w_prev := by
      have h := List.getElem_idxOf (hq0_def.symm ▸ hq_lt_rot)
      exact (hGetCongr us_rot hq_lt_rot _ hq0_def.symm).trans h
    have hq_pos : 0 < q0 := by
      by_contra hq0
      have hqz : q0 = 0 := by omega
      have heq : w_next = w_prev := hRot0.symm.trans ((hGetCongr us_rot _ _ hqz.symm).trans hrot_q)
      exact hw_ne heq
    have hTakeQ_len : (us_rot.take (q0 + 1)).length = q0 + 1 := by simp; omega
    have hDropQ_len : (us_rot.drop q0).length = us.length - q0 := by simp [hLen_rot]
    have hMv_len : (us_rot.drop q0 ++ [w_next]).length = us.length - q0 + 1 := by
      rw [List.length_append, hDropQ_len, List.length_singleton]
    have hv_ne_next : v ≠ w_next := fun h => hv_not (h ▸ hw_next)
    have hNodup_mv : (us_rot.drop q0 ++ [w_next]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hNodup_rot.sublist (List.drop_sublist _ _), List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      rcases List.mem_iff_getElem.mp ha with ⟨r, hr, hEq⟩
      simp only [List.getElem_drop] at hEq
      have hidx := (hNodup_rot.getElem_inj_iff (hi := by omega) (hj := by omega)).mp
        (hEq.trans hRot0.symm)
      omega
    have hv_not_mv : v ∉ (us_rot.drop q0 ++ [w_next]) := by
      simp only [List.mem_append, List.mem_singleton]
      rintro (h1 | h2)
      · exact hv_not_rot (List.mem_of_mem_drop h1)
      · exact hv_ne_next h2
    have hCycSplitEq : cycEdgeList us_rot =
        combLinFanArrows (us_rot.take (q0 + 1)) ++ combLinFanArrows (us_rot.drop q0 ++ [w_next]) := by
      have hArrPv : (combLinFanArrows (us_rot.take (q0 + 1))).length = q0 := by
        rw [hLinArrLen, hTakeQ_len]; omega
      have hArrMv : (combLinFanArrows (us_rot.drop q0 ++ [w_next])).length = us.length - q0 := by
        rw [hLinArrLen, hMv_len]; omega
      refine List.ext_getElem ?_ ?_
      · rw [hCycArrLen, hLen_rot, List.length_append, hArrPv, hArrMv]; omega
      · intro m hm1 hm2
        have hm_lt : m < us.length := ((hCycArrLen us_rot).trans hLen_rot) ▸ hm1
        rw [hCycArrGet us_rot m hm1]
        by_cases hmq : m < q0
        · rw [List.getElem_append_left (by omega), hLinArrGet (us_rot.take (q0 + 1)) m (by omega)]
          simp only [List.getElem_take]
          refine Prod.ext rfl (hGetCongr us_rot _ _ ?_)
          rw [hLen_rot, Nat.mod_eq_of_lt (by omega)]
        · rw [List.getElem_append_right (by omega),
              hLinArrGet (us_rot.drop q0 ++ [w_next]) _ (by omega)]
          obtain ⟨idx_m, hidx_def⟩ :
              ∃ idx_m : ℕ, m - (combLinFanArrows (us_rot.take (q0 + 1))).length = idx_m := ⟨_, rfl⟩
          have hidx_eq : idx_m = m - q0 := by omega
          by_cases hm_last : m + 1 < us.length
          · have hm_sub1 : idx_m < (us_rot.drop q0).length := by omega
            have hm_sub2 : idx_m + 1 < (us_rot.drop q0).length := by omega
            have hmv1 : (us_rot.drop q0 ++ [w_next])[idx_m]'(by omega) = us_rot[m]'(by omega) := by
              rw [List.getElem_append_left hm_sub1, List.getElem_drop]
              exact hGetCongr us_rot _ _ (by omega)
            have hmv2 : (us_rot.drop q0 ++ [w_next])[idx_m + 1]'(by omega) =
                us_rot[(m + 1) % us_rot.length]'(Nat.mod_lt _ (by omega)) := by
              rw [List.getElem_append_left hm_sub2, List.getElem_drop]
              apply hGetCongr us_rot
              rw [hLen_rot, Nat.mod_eq_of_lt hm_last]
              omega
            simpa only [hidx_def] using Prod.ext hmv1.symm hmv2.symm
          · have hm_eq : m = us.length - 1 := by omega
            have hm_sub1 : idx_m < (us_rot.drop q0).length := by omega
            have hm_sub2 : (us_rot.drop q0).length ≤ idx_m + 1 := by omega
            have hmv1 : (us_rot.drop q0 ++ [w_next])[idx_m]'(by omega) = us_rot[m]'(by omega) := by
              rw [List.getElem_append_left hm_sub1, List.getElem_drop]
              exact hGetCongr us_rot _ _ (by omega)
            have hmv2 : (us_rot.drop q0 ++ [w_next])[idx_m + 1]'(by omega) =
                us_rot[(m + 1) % us_rot.length]'(Nat.mod_lt _ (by omega)) := by
              rw [List.getElem_append_right hm_sub2]
              have hsing : ([w_next])[idx_m + 1 - (us_rot.drop q0).length]'(by simp; omega) = w_next := by
                simp
              rw [hsing]
              refine hRot0.symm.trans (hGetCongr us_rot _ _ ?_)
              rw [hLen_rot, show m + 1 = us.length by omega, Nat.mod_self]
            simpa only [hidx_def] using Prod.ext hmv1.symm hmv2.symm
    refine ⟨us_rot.take (q0 + 1), us_rot.drop q0 ++ [w_next],
      by omega, hNodup_rot.sublist (List.take_sublist _ _),
      fun hm => hv_not_rot (List.mem_of_mem_take hm),
      by omega, hNodup_mv, hv_not_mv,
      hCycSplitEq ▸ hCycPerm, ?_, ?_⟩
    · intro u hu_not ⟨huP, huM⟩
      simp only [List.mem_append, List.mem_singleton] at huM
      rcases huM with huDrop | rfl
      · rcases List.mem_iff_getElem.mp huP with ⟨a, ha, rfl⟩
        rcases List.mem_iff_getElem.mp huDrop with ⟨b, hb, hEqB⟩
        simp only [List.getElem_take] at hEqB hu_not
        simp only [List.getElem_drop] at hEqB
        have hab : q0 + b = a :=
          (hNodup_rot.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hEqB
        have haq : a = q0 := by omega
        rw [(hGetCongr us_rot _ hq_lt_rot haq).trans hrot_q] at hu_not
        exact hu_not hprev_a
      · exact hu_not hnext_a
    · intro hp hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.getElem_take]; exact hRot0
      · simp only [List.getElem_take]
        exact (hGetCongr us_rot _ hq_lt_rot (by omega)).trans hrot_q
      · rw [List.getElem_append_left (by omega), List.getElem_drop]
        exact (hGetCongr us_rot _ hq_lt_rot (by omega)).trans hrot_q
      · have hge : (us_rot.drop q0).length ≤ (us_rot.drop q0 ++ [w_next]).length - 1 := by omega
        rw [List.getElem_append_right hge]
        simp

  
  
  
  let v_0 : Fin n := alpha[0]'(by omega)
  let v_k : Fin n := alpha[k]'(by omega)
  let M_in : ℕ := cyc_in.length
  let M_out : ℕ := cyc_out.length
  let hRev : 0 < cyc_out.reverse.length :=
    Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm

  let s_in : ℕ := cyc_in.idxOf v_0
  have hs_in : s_in < M_in := List.idxOf_lt_length_of_mem h_in0
  have hcyc_sin : cyc_in[s_in]'hs_in = v_0 := List.getElem_idxOf hs_in
  have hget_in : cycGet cyc_in hIn (s_in : ℤ) = v_0 := by
    rw [hCycGetNat cyc_in hIn s_in]
    exact (hGetCongr cyc_in _ hs_in (Nat.mod_eq_of_lt hs_in)).trans hcyc_sin

  have hBdry_in_out : (v_0, cycGet cyc_in hIn ((s_in : ℤ) + 1)) ∈ combBdryEdges tris := by
    refine hPerm.mem_iff.mpr (List.mem_append_left _ ?_)
    simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
    refine ⟨⟨s_in, hs_in⟩, Prod.ext hcyc_sin ?_⟩
    have hcast : ((s_in : ℤ) + 1) = ((s_in + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hCycGetNat cyc_in hIn (s_in + 1)]

  have hBdry_in_in :
      (cycGet cyc_in hIn ((s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ)), v_0) ∈ combBdryEdges tris := by
    refine hPerm.mem_iff.mpr (List.mem_append_left _ ?_)
    simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
    let idx := (s_in + (M_in - 1)) % M_in
    have hidx : idx < M_in := Nat.mod_lt _ hIn
    refine ⟨⟨idx, hidx⟩, Prod.ext ?_ ?_⟩
    · have hcast : (s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ) = ((s_in + (M_in - 1) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hCycGetNat cyc_in hIn (s_in + (M_in - 1))]
    · have hmod : (idx + 1) % M_in = s_in := by
        dsimp only [idx]
        rw [Nat.mod_add_mod, show s_in + (M_in - 1) + 1 = s_in + M_in by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs_in]
      exact (hGetCongr cyc_in _ hs_in hmod).trans hcyc_sin

  have hvk_rev : v_k ∈ cyc_out.reverse := List.mem_reverse.mpr h_outk
  let s_out : ℕ := cyc_out.reverse.idxOf v_k
  have hs_out_rev : s_out < cyc_out.reverse.length := List.idxOf_lt_length_of_mem hvk_rev
  have hs_out : s_out < M_out := by simpa only [List.length_reverse] using hs_out_rev
  have hrev_sout : (cyc_out.reverse)[s_out]'hs_out_rev = v_k := List.getElem_idxOf hs_out_rev
  have hget_out : cycGet cyc_out.reverse hRev (s_out : ℤ) = v_k := by
    rw [hCycGetNat cyc_out.reverse hRev s_out]
    exact (hGetCongr cyc_out.reverse _ hs_out_rev (Nat.mod_eq_of_lt hs_out_rev)).trans hrev_sout

  let p_out : ℕ := M_out - 1 - s_out
  have hp_out : p_out < M_out := by omega
  have hcyc_pout : cyc_out[p_out]'hp_out = v_k := by
    have hrev_eq : (cyc_out.reverse)[s_out]'hs_out_rev = cyc_out[M_out - 1 - s_out]'hp_out :=
      List.getElem_reverse hs_out_rev
    exact hrev_eq.symm.trans hrev_sout

  have hBdry_out_out :
      (v_k, cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - 1 : ℕ) : ℤ))) ∈
        combBdryEdges tris := by
    refine hPerm.mem_iff.mpr (List.mem_append_right _ ?_)
    simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
    refine ⟨⟨p_out, hp_out⟩, Prod.ext hcyc_pout ?_⟩
    have hcast : (s_out : ℤ) + ((M_out - 1 : ℕ) : ℤ) = ((s_out + (M_out - 1) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, hCycGetNat cyc_out.reverse hRev (s_out + (M_out - 1)), List.getElem_reverse]
    symm
    apply hGetCongr cyc_out
    simp only [List.length_reverse]
    dsimp only [M_out, p_out] at hs_out ⊢
    by_cases hs0 : s_out = 0
    · have h1 : (s_out + (cyc_out.length - 1)) % cyc_out.length = cyc_out.length - 1 := by
        rw [hs0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (cyc_out.length - 1 - s_out + 1) % cyc_out.length = 0 := by
        rw [show cyc_out.length - 1 - s_out + 1 = cyc_out.length by omega, Nat.mod_self]
      rw [h1, h2]
      omega
    · have h1 : (s_out + (cyc_out.length - 1)) % cyc_out.length = s_out - 1 := by
        rw [show s_out + (cyc_out.length - 1) = (s_out - 1) + cyc_out.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (cyc_out.length - 1 - s_out + 1) % cyc_out.length = cyc_out.length - s_out := by
        rw [show cyc_out.length - 1 - s_out + 1 = cyc_out.length - s_out by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      omega

  have hBdry_out_in :
      (cycGet cyc_out.reverse hRev ((s_out : ℤ) + 1), v_k) ∈ combBdryEdges tris := by
    refine hPerm.mem_iff.mpr (List.mem_append_right _ ?_)
    simp only [cycEdgeList, List.mem_map, List.mem_finRange, true_and]
    let q_out : ℕ := M_out - 1 - (s_out + 1) % M_out
    have hq_out : q_out < M_out := by
      have hmod : (s_out + 1) % M_out < M_out := Nat.mod_lt _ hOut
      omega
    refine ⟨⟨q_out, hq_out⟩, Prod.ext ?_ ?_⟩
    · have hcast : (s_out : ℤ) + 1 = ((s_out + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hCycGetNat cyc_out.reverse hRev (s_out + 1), List.getElem_reverse]
      apply hGetCongr cyc_out
      simp [q_out, M_out]
    · have hq_mod : (q_out + 1) % M_out = p_out := by
        by_cases hlast : s_out + 1 = M_out
        · have hm0 : (s_out + 1) % M_out = 0 := by rw [hlast, Nat.mod_self]
          have hq1 : q_out + 1 = M_out := by dsimp [q_out]; omega
          rw [hq1, Nat.mod_self]
          dsimp [p_out]; omega
        · have hmlt : (s_out + 1) % M_out = s_out + 1 := Nat.mod_eq_of_lt (by omega)
          have hq1 : q_out + 1 = p_out := by dsimp [q_out, p_out]; omega
          rw [hq1, Nat.mod_eq_of_lt hp_out]
      exact (hGetCongr cyc_out _ hp_out hq_mod).trans hcyc_pout

  
  have hExSectors : ∀ i : Fin (k + 1),
      let v_i := alpha[i.val]'(by have := i.isLt; omega)
      ∃ pv mv : List (Fin n),
        2 ≤ pv.length ∧ pv.Nodup ∧ v_i ∉ pv ∧
        2 ≤ mv.length ∧ mv.Nodup ∧ v_i ∉ mv ∧
        (combLinkArrows tris v_i).Perm (combLinFanArrows pv ++ combLinFanArrows mv) ∧
        (∀ u : Fin n, u ∉ alpha → ¬ (u ∈ pv ∧ u ∈ mv)) ∧
        (∀ _h0 : i.val = 0, ∀ _hk1 : 1 ≤ k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
          pv[0]'hp = alpha[1]'(by omega) ∧
          pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) =
            cycGet cyc_in hIn ((s_in : ℤ) + ((cyc_in.length - 1 : ℕ) : ℤ)) ∧
          mv[0]'hm = cycGet cyc_in hIn ((s_in : ℤ) + 1) ∧
          mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = alpha[1]'(by omega)) ∧
        (∀ hmid : 0 < i.val ∧ i.val < k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
          pv[0]'hp = alpha[i.val + 1]'(by omega) ∧
          pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = alpha[i.val - 1]'(by omega) ∧
          mv[0]'hm = alpha[i.val - 1]'(by omega) ∧
          mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = alpha[i.val + 1]'(by omega)) ∧
        (∀ _hk_eq : i.val = k, ∀ hp : 0 < pv.length, ∀ hm : 0 < mv.length,
          pv[0]'hp = cycGet cyc_out.reverse hRev
            ((s_out : ℤ) + ((cyc_out.length - 1 : ℕ) : ℤ)) ∧
          pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = alpha[k - 1]'(by omega) ∧
          mv[0]'hm = alpha[k - 1]'(by omega) ∧
          mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) =
            cycGet cyc_out.reverse hRev ((s_out : ℤ) + 1)) := by
    intro i
    have hi_lt := i.isLt
    by_cases h0 : i.val = 0
    · dsimp only
      have hvi_eq : alpha[i.val]'(by omega) = v_0 := hGetCongr alpha _ _ h0
      rw [hvi_eq]
      obtain ⟨us, h2_us, hNodup_us, hv0_not_us, hPerm_us, hOut_us, hIn_us, hInt_us⟩ :=
        (hFanDichotomy v_0).1 ⟨_, hBdry_in_out⟩
      obtain ⟨hDir01, hDir10⟩ := hInt_edges ⟨0, hk1⟩
      obtain ⟨r, hr, hr0, hr1, ha1_eq⟩ := hInt_us (alpha[1]'(by omega)) hDir01 hDir10
      have hr_alpha : us[r]'hr ∈ alpha := ha1_eq ▸ List.getElem_mem _
      obtain ⟨h2A, hNodA, hvA, h2B, hNodB, hvB, hArrEq, hDisjAB, hEndsAB⟩ :=
        hLinSplit v_0 us r hr hNodup_us hv0_not_us hr0 hr1 hr_alpha
      refine ⟨us.drop r, us.take (r + 1), h2B, hNodB, hvB, h2A, hNodA, hvA, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hArrEq ▸ hPerm_us).trans List.perm_append_comm
      · intro u hu_not ⟨huB, huA⟩
        exact hDisjAB u hu_not ⟨huA, huB⟩
      · intro _ _ hp hm
        obtain ⟨hA0, hAend, hB0, hBend⟩ := hEndsAB hm hp
        exact ⟨hB0.trans ha1_eq.symm,
          hBend.trans (hIn_us _ hBdry_in_in).symm,
          hA0.trans (hOut_us _ hBdry_in_out).symm,
          hAend.trans ha1_eq.symm⟩
      · intro hmid; omega
      · intro hk_eq; omega
    · by_cases hk_eq : i.val = k
      · dsimp only
        have hvi_eq : alpha[i.val]'(by omega) = v_k := hGetCongr alpha _ _ hk_eq
        rw [hvi_eq]
        obtain ⟨zs, h2_zs, hNodup_zs, hvk_not_zs, hPerm_zs, hOut_zs, hIn_zs, hInt_zs⟩ :=
          (hFanDichotomy v_k).1 ⟨_, hBdry_out_out⟩
        obtain ⟨hDir_km1, hDir_rev⟩ := hInt_edges ⟨k - 1, by omega⟩
        have h_ak : alpha[k - 1 + 1]'(by omega) = v_k := hGetCongr alpha _ _ (by omega)
        rw [h_ak] at hDir_km1 hDir_rev
        obtain ⟨s, hs, hs0, hs1, hakm1_eq⟩ := hInt_zs (alpha[k - 1]'(by omega)) hDir_rev hDir_km1
        have hs_alpha : zs[s]'hs ∈ alpha := hakm1_eq ▸ List.getElem_mem _
        obtain ⟨h2A, hNodA, hvA, h2B, hNodB, hvB, hArrEq, hDisjAB, hEndsAB⟩ :=
          hLinSplit v_k zs s hs hNodup_zs hvk_not_zs hs0 hs1 hs_alpha
        refine ⟨zs.take (s + 1), zs.drop s, h2A, hNodA, hvA, h2B, hNodB, hvB,
          hArrEq ▸ hPerm_zs, hDisjAB, ?_, ?_, ?_⟩
        · intro hi0; exact absurd hi0 h0
        · intro hmid; omega
        · intro _ hp hm
          obtain ⟨hA0, hAend, hB0, hBend⟩ := hEndsAB hp hm
          exact ⟨hA0.trans (hOut_zs _ hBdry_out_out).symm,
            hAend.trans hakm1_eq.symm,
            hB0.trans hakm1_eq.symm,
            hBend.trans (hIn_zs _ hBdry_out_in).symm⟩
      · dsimp only
        let v_i := alpha[i.val]'(by omega)
        have hmid_i : 0 < i.val ∧ i.val < k := ⟨by omega, by omega⟩
        have hNoBdry_vi : ∀ x : Fin n, (v_i, x) ∉ combBdryEdges tris := by
          intro x hxB
          rcases List.mem_append.mp (hPerm.mem_iff.mp hxB) with hInE | hOutE
          · exact h0 ((hIn_iff i).mp (hCycEdgeEnds cyc_in (v_i, x) hInE).1)
          · exact hk_eq ((hOut_iff i).mp (hCycEdgeEnds cyc_out (v_i, x) hOutE).1)
        obtain ⟨us, h3_us, hNodup_us, hvi_not_us, hPerm_us, hMem_us⟩ :=
          (hFanDichotomy v_i).2 hNoBdry_vi
        let w_next := alpha[i.val + 1]'(by omega)
        let w_prev := alpha[i.val - 1]'(by omega)
        have hwnext_us : w_next ∈ us :=
          hMem_us w_next (hInt_edges ⟨i.val, hmid_i.2⟩).1
        have hwprev_us : w_prev ∈ us := by
          obtain ⟨_, hRevEdge⟩ := hInt_edges ⟨i.val - 1, by omega⟩
          have h_idx : alpha[i.val - 1 + 1]'(by omega) = v_i := hGetCongr alpha _ _ (by omega)
          rw [h_idx] at hRevEdge
          exact hMem_us w_prev hRevEdge
        have hw_ne : w_next ≠ w_prev := by
          intro heq
          have hidx := (hNodup_alpha.getElem_inj_iff (hi := by omega) (hj := by omega)).mp heq
          omega
        obtain ⟨pv, mv, h2p, hNodP, hvP, h2m, hNodM, hvM, hPermCycSplit, hDisjPM, hEndsPM⟩ :=
          hCycSplit v_i w_next w_prev us h3_us hNodup_us hvi_not_us
            hwnext_us hwprev_us hw_ne (List.getElem_mem _) (List.getElem_mem _)
        refine ⟨pv, mv, h2p, hNodP, hvP, h2m, hNodM, hvM,
          hPerm_us.trans hPermCycSplit, hDisjPM,
          fun hi0 => absurd hi0 h0,
          fun _ hp hm => hEndsPM hp hm,
          fun hik => absurd hik hk_eq⟩

  let plusVerts : Fin (k + 1) → List (Fin n) := fun i => Classical.choose (hExSectors i)
  let minusVerts : Fin (k + 1) → List (Fin n) :=
    fun i => Classical.choose (Classical.choose_spec (hExSectors i))

  exact ⟨k, s_in, s_out, alpha, hk_len, plusVerts, minusVerts,
    hk1, hNodup_alpha, hs_in, hget_in, hs_out, hget_out,
    hIn_iff, hOut_iff, hInt_edges, hChordless,
    fun i => Classical.choose_spec (Classical.choose_spec (hExSectors i))⟩

