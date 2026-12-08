import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part056

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_one_plane_crease_split_step : ∀ (K : ZHCombMan3) (ℓ : Fin K.n → ℝ),
      K.tets ≠ [] →
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      ∃ (K' : ZHCombMan3) (π₁ : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
        K'.tets ≠ [] ∧
        (K'.tets.map zhTetFinset).Nodup ∧
        (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
        (∀ z : Fin K'.n, ∃ t' ∈ K'.tets, z ∈ zhTetFinset t') ∧
        Set.InjOn π₁ K'.carrier ∧
        π₁ '' K'.carrier = K.carrier ∧
        (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
          pecsTetRefinesPos π₁ t' t ∧
          ((∀ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t'), pecsLinEval ℓ (π₁ w') ≤ 0) ∨
           (∀ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 0 ≤ pecsLinEval ℓ (π₁ w')))) :=
by
  have hMinMaxId : ∀ {p₀ p₁ q₀ q₁ : ℝ}, p₀ ≤ p₁ → q₀ ≤ q₁ →
      max 0 (min p₁ q₁ - max p₀ q₀) =
        min p₁ q₁ - min p₁ q₀ - min p₀ q₁ + min p₀ q₀ := by
    intro p₀ p₁ q₀ q₁ hp hq
    rcases le_total p₁ q₀ with h1 | h1
    · have hm1 : min p₁ q₁ = p₁ := min_eq_left (le_trans h1 hq)
      have hm2 : min p₁ q₀ = p₁ := min_eq_left h1
      have hm3 : min p₀ q₁ = p₀ := min_eq_left (le_trans hp (le_trans h1 hq))
      have hm4 : min p₀ q₀ = p₀ := min_eq_left (le_trans hp h1)
      have hmx : max p₀ q₀ = q₀ := max_eq_right (le_trans hp h1)
      rw [hm1, hm2, hm3, hm4, hmx, max_eq_left (by linarith)]
      ring
    · rcases le_total q₁ p₀ with h2 | h2
      · have hm1 : min p₁ q₁ = q₁ := min_eq_right (le_trans h2 hp)
        have hm2 : min p₁ q₀ = q₀ := min_eq_right h1
        have hm3 : min p₀ q₁ = q₁ := min_eq_right h2
        have hm4 : min p₀ q₀ = q₀ := min_eq_right (le_trans hq h2)
        have hmx : max p₀ q₀ = p₀ := max_eq_left (le_trans hq h2)
        rw [hm1, hm2, hm3, hm4, hmx, max_eq_left (by linarith)]
        ring
      · have hm2 : min p₁ q₀ = q₀ := min_eq_right h1
        have hm3 : min p₀ q₁ = p₀ := min_eq_left h2
        have hle : max p₀ q₀ ≤ min p₁ q₁ := max_le (le_min hp h2) (le_min h1 hq)
        have hmam : min p₀ q₀ + max p₀ q₀ = p₀ + q₀ := min_add_max p₀ q₀
        rw [hm2, hm3, max_eq_right (by linarith)]
        linarith

  have hFinTelescope : ∀ (f : ℕ → ℝ) (n : ℕ),
      ∑ k : Fin n, (f (k.val + 1) - f k.val) = f n - f 0 := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

  have hNWEngine :
      ∀ {r c : ℕ} (rowW : Fin r → ℝ) (colW : Fin c → ℝ),
        (∀ i, 0 ≤ rowW i) →
        (∀ j, 0 ≤ colW j) →
        (∑ i, rowW i = ∑ j, colW j) →
        let P_hat : ℕ → ℝ := fun I => ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < I), rowW i
        let Q_hat : ℕ → ℝ := fun J => ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.val < J), colW j
        let M_nw : Fin r → Fin c → ℝ := fun i j =>
          max 0 (min (P_hat (i.val + 1)) (Q_hat (j.val + 1)) - max (P_hat i.val) (Q_hat j.val))
        (∀ i j, 0 ≤ M_nw i j) ∧
        (∀ i, ∑ j, M_nw i j = rowW i) ∧
        (∀ j, ∑ i, M_nw i j = colW j) ∧
        (∀ i₁ i₂ j₁ j₂, i₁ < i₂ → j₂ < j₁ → M_nw i₁ j₁ = 0 ∨ M_nw i₂ j₂ = 0) ∧
        (∀ M' : Fin r → Fin c → ℝ,
          (∀ i j, 0 ≤ M' i j) →
          (∀ i, ∑ j, M' i j = rowW i) →
          (∀ j, ∑ i, M' i j = colW j) →
          (∀ i₁ i₂ j₁ j₂, i₁ < i₂ → j₂ < j₁ → M' i₁ j₁ = 0 ∨ M' i₂ j₂ = 0) →
          ∀ i j, M' i j = M_nw i j) := by
    intro r c rowW colW hRowNN hColNN hTotEq P_hat Q_hat M_nw
    have hP_zero : P_hat 0 = 0 := by simp [P_hat]
    have hQ_zero : Q_hat 0 = 0 := by simp [Q_hat]
    have hP_top : P_hat r = ∑ i, rowW i := by
      dsimp only [P_hat]
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi i.isLt
    have hQ_top : Q_hat c = ∑ j, colW j := by
      dsimp only [Q_hat]
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj j.isLt
    have hP_mono : ∀ {I₁ I₂ : ℕ}, I₁ ≤ I₂ → P_hat I₁ ≤ P_hat I₂ := by
      intro I₁ I₂ hle
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hRowNN i)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hQ_mono : ∀ {J₁ J₂ : ℕ}, J₁ ≤ J₂ → Q_hat J₁ ≤ Q_hat J₂ := by
      intro J₁ J₂ hle
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hColNN j)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have hP_nn : ∀ I : ℕ, 0 ≤ P_hat I := fun I => hP_zero ▸ hP_mono (Nat.zero_le I)
    have hQ_nn : ∀ J : ℕ, 0 ≤ Q_hat J := fun J => hQ_zero ▸ hQ_mono (Nat.zero_le J)
    have hP_le_top : ∀ I : ℕ, P_hat I ≤ P_hat r := by
      intro I; rw [hP_top]; exact Finset.sum_le_univ_sum_of_nonneg hRowNN
    have hQ_le_top : ∀ J : ℕ, Q_hat J ≤ Q_hat c := by
      intro J; rw [hQ_top]; exact Finset.sum_le_univ_sum_of_nonneg hColNN
    have hFiltSuccR : ∀ i : Fin r,
        Finset.univ.filter (fun i' : Fin r => i'.val < i.val + 1) =
          insert i (Finset.univ.filter (fun i' : Fin r => i'.val < i.val)) := by
      intro i; ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hFiltSuccC : ∀ j : Fin c,
        Finset.univ.filter (fun j' : Fin c => j'.val < j.val + 1) =
          insert j (Finset.univ.filter (fun j' : Fin c => j'.val < j.val)) := by
      intro j; ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hP_succ : ∀ i : Fin r, P_hat (i.val + 1) = P_hat i.val + rowW i := by
      intro i; dsimp only [P_hat]; rw [hFiltSuccR i, Finset.sum_insert (by simp)]; ring
    have hQ_succ : ∀ j : Fin c, Q_hat (j.val + 1) = Q_hat j.val + colW j := by
      intro j; dsimp only [Q_hat]; rw [hFiltSuccC j, Finset.sum_insert (by simp)]; ring
    have hM_alt : ∀ i : Fin r, ∀ j : Fin c,
        M_nw i j = min (P_hat (i.val + 1)) (Q_hat (j.val + 1)) -
          min (P_hat (i.val + 1)) (Q_hat j.val) -
          min (P_hat i.val) (Q_hat (j.val + 1)) +
          min (P_hat i.val) (Q_hat j.val) :=
      fun i j => hMinMaxId (hP_mono (Nat.le_succ _)) (hQ_mono (Nat.le_succ _))
    refine ⟨fun _ _ => le_max_left _ _, ?_, ?_, ?_, ?_⟩
    · intro i
      let f : ℕ → ℝ := fun J => min (P_hat (i.val + 1)) (Q_hat J) - min (P_hat i.val) (Q_hat J)
      have hcongr : ∀ j : Fin c, M_nw i j = f (j.val + 1) - f j.val := by
        intro j; rw [hM_alt i j]; dsimp only [f]; ring
      simp_rw [hcongr]
      rw [hFinTelescope f c]
      dsimp only [f]
      have hQc_ge1 : P_hat (i.val + 1) ≤ Q_hat c := by
        rw [hQ_top, ← hTotEq, ← hP_top]; exact hP_le_top (i.val + 1)
      have hQc_ge0 : P_hat i.val ≤ Q_hat c := by
        rw [hQ_top, ← hTotEq, ← hP_top]; exact hP_le_top i.val
      rw [min_eq_left hQc_ge1, min_eq_left hQc_ge0, hQ_zero,
        min_eq_right (hP_nn (i.val + 1)), min_eq_right (hP_nn i.val), hP_succ i]
      ring
    · intro j
      let g : ℕ → ℝ := fun I => min (P_hat I) (Q_hat (j.val + 1)) - min (P_hat I) (Q_hat j.val)
      have hcongr : ∀ i : Fin r, M_nw i j = g (i.val + 1) - g i.val := by
        intro i; rw [hM_alt i j]; dsimp only [g]; ring
      simp_rw [hcongr]
      rw [hFinTelescope g r]
      dsimp only [g]
      have hPr_ge1 : Q_hat (j.val + 1) ≤ P_hat r := by
        rw [hP_top, hTotEq, ← hQ_top]; exact hQ_le_top (j.val + 1)
      have hPr_ge0 : Q_hat j.val ≤ P_hat r := by
        rw [hP_top, hTotEq, ← hQ_top]; exact hQ_le_top j.val
      rw [min_eq_right hPr_ge1, min_eq_right hPr_ge0, hP_zero,
        min_eq_left (hQ_nn (j.val + 1)), min_eq_left (hQ_nn j.val), hQ_succ j]
      ring
    · intro i₁ i₂ j₁ j₂ hi hj
      by_cases h1 : M_nw i₁ j₁ = 0
      · exact Or.inl h1
      · by_cases h2 : M_nw i₂ j₂ = 0
        · exact Or.inr h2
        · exfalso
          have hpos1 : 0 < M_nw i₁ j₁ := lt_of_le_of_ne (le_max_left _ _) (Ne.symm h1)
          have hpos2 : 0 < M_nw i₂ j₂ := lt_of_le_of_ne (le_max_left _ _) (Ne.symm h2)
          dsimp only [M_nw] at hpos1 hpos2
          have hlt1 : max (P_hat i₁.val) (Q_hat j₁.val) < min (P_hat (i₁.val + 1)) (Q_hat (j₁.val + 1)) := by
            by_contra hle; rw [max_eq_left (by linarith)] at hpos1; linarith
          have hlt2 : max (P_hat i₂.val) (Q_hat j₂.val) < min (P_hat (i₂.val + 1)) (Q_hat (j₂.val + 1)) := by
            by_contra hle; rw [max_eq_left (by linarith)] at hpos2; linarith
          have hPi : P_hat (i₁.val + 1) ≤ P_hat i₂.val := hP_mono (Nat.succ_le_of_lt hi)
          have hQj : Q_hat (j₂.val + 1) ≤ Q_hat j₁.val := hQ_mono (Nat.succ_le_of_lt hj)
          linarith [le_max_right (P_hat i₁.val) (Q_hat j₁.val),
            min_le_left (P_hat (i₁.val + 1)) (Q_hat (j₁.val + 1)),
            le_max_left (P_hat i₂.val) (Q_hat j₂.val),
            min_le_right (P_hat (i₂.val + 1)) (Q_hat (j₂.val + 1))]
    · intro M' hM'NN hM'Row hM'Col hM'Anti
      let F : ℕ → ℕ → ℝ := fun I J =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < I),
          ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.val < J), M' i j
      have hF_eq : ∀ I J : ℕ, F I J = min (P_hat I) (Q_hat J) := by
        intro I J
        let R_lt := Finset.univ.filter (fun i : Fin r => i.val < I)
        let R_ge := Finset.univ.filter (fun i : Fin r => ¬ i.val < I)
        let C_lt := Finset.univ.filter (fun j : Fin c => j.val < J)
        let C_ge := Finset.univ.filter (fun j : Fin c => ¬ j.val < J)
        let A_TR := ∑ i ∈ R_lt, ∑ j ∈ C_ge, M' i j
        let A_BL := ∑ i ∈ R_ge, ∑ j ∈ C_lt, M' i j
        have hTR_nn : 0 ≤ A_TR :=
          Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM'NN i j))
        have hBL_nn : 0 ≤ A_BL :=
          Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM'NN i j))
        have hRowSplit : F I J + A_TR = P_hat I := by
          dsimp only [F, A_TR, R_lt, C_lt, C_ge, P_hat]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_filter_add_sum_filter_not, hM'Row i]
        have hColSplit : F I J + A_BL = Q_hat J := by
          have hc1 : F I J = ∑ j ∈ C_lt, ∑ i ∈ R_lt, M' i j := Finset.sum_comm
          have hc2 : A_BL = ∑ j ∈ C_lt, ∑ i ∈ R_ge, M' i j := Finset.sum_comm
          rw [hc1, hc2, ← Finset.sum_add_distrib]
          dsimp only [R_lt, R_ge, C_lt, Q_hat]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_filter_add_sum_filter_not, hM'Col j]
        have hZeroOr : A_TR = 0 ∨ A_BL = 0 := by
          by_cases htr0 : A_TR = 0
          · exact Or.inl htr0
          · by_cases hbl0 : A_BL = 0
            · exact Or.inr hbl0
            · exfalso
              obtain ⟨i₁, hi₁, hsum₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr0
              obtain ⟨j₁, hj₁, hm₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum₁
              obtain ⟨i₂, hi₂, hsum₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbl0
              obtain ⟨j₂, hj₂, hm₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum₂
              simp only [R_lt, R_ge, C_lt, C_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hj₁ hi₂ hj₂
              have hi12 : i₁ < i₂ := Fin.lt_def.mpr (by omega)
              have hj21 : j₂ < j₁ := Fin.lt_def.mpr (by omega)
              rcases hM'Anti i₁ i₂ j₁ j₂ hi12 hj21 with h0 | h0
              · exact hm₁ h0
              · exact hm₂ h0
        rcases hZeroOr with h0 | h0
        · have h1 : F I J = P_hat I := by linarith
          have h2 : P_hat I ≤ Q_hat J := by linarith
          rw [h1, min_eq_left h2]
        · have h1 : F I J = Q_hat J := by linarith
          have h2 : Q_hat J ≤ P_hat I := by linarith
          rw [h1, min_eq_right h2]
      intro i j
      have hIE : M' i j = F (i.val + 1) (j.val + 1) - F (i.val + 1) j.val -
          F i.val (j.val + 1) + F i.val j.val := by
        dsimp only [F]
        rw [hFiltSuccR i, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), hFiltSuccC j,
          Finset.sum_insert (by simp)]
        have hSubSum :
            ∑ x ∈ Finset.univ.filter (fun i' : Fin r => i'.val < i.val),
              ∑ j' ∈ insert j (Finset.univ.filter (fun j' : Fin c => j'.val < j.val)), M' x j' =
            (∑ x ∈ Finset.univ.filter (fun i' : Fin r => i'.val < i.val), M' x j) +
            (∑ x ∈ Finset.univ.filter (fun i' : Fin r => i'.val < i.val),
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin c => j'.val < j.val), M' x j') := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => Finset.sum_insert (by simp))
        rw [hSubSum]
        ring
      rw [hIE, hF_eq, hF_eq, hF_eq, hF_eq, ← hM_alt i j]

  obtain ⟨gp, hgp_zero, hgp_succ⟩ :
      ∃ gp : ℕ → ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ)),
        (∀ i₀ j₀ dx dy, gp 0 i₀ j₀ dx dy = if dx = 0 ∧ dy = 0 then [[(i₀, j₀)]] else []) ∧
        (∀ n i₀ j₀ dx dy, gp (n + 1) i₀ j₀ dx dy =
          (if 0 < dx then (gp n (i₀ + 1) j₀ (dx - 1) dy).map ((i₀, j₀) :: ·) else []) ++
          (if 0 < dy then (gp n i₀ (j₀ + 1) dx (dy - 1)).map ((i₀, j₀) :: ·) else [])) := by
    refine ⟨Nat.rec (fun i₀ j₀ dx dy => if dx = 0 ∧ dy = 0 then [[(i₀, j₀)]] else [])
      (fun n rec i₀ j₀ dx dy =>
        (if 0 < dx then (rec (i₀ + 1) j₀ (dx - 1) dy).map ((i₀, j₀) :: ·) else []) ++
        (if 0 < dy then (rec i₀ (j₀ + 1) dx (dy - 1)).map ((i₀, j₀) :: ·) else [])),
      fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

  have hgp_spec : ∀ (n i₀ j₀ dx dy : ℕ), dx + dy = n →
      ∀ L ∈ gp n i₀ j₀ dx dy,
        L.length = n + 1 ∧
        ∀ (s : ℕ) (hs : s < L.length),
          i₀ ≤ (L[s]'hs).1 ∧ (L[s]'hs).1 ≤ i₀ + dx ∧
          j₀ ≤ (L[s]'hs).2 ∧ (L[s]'hs).2 ≤ j₀ + dy ∧
          (L[s]'hs).1 + (L[s]'hs).2 = i₀ + j₀ + s := by
    intro n
    induction n with
    | zero =>
      intro i₀ j₀ dx dy hsum L hL
      have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      subst hdx0; subst hdy0
      rw [hgp_zero] at hL
      simp only [and_self, ↓reduceIte, List.mem_singleton] at hL
      subst hL
      refine ⟨rfl, fun s hs => ?_⟩
      have hs0 : s = 0 := by simp at hs; omega
      subst hs0
      simp
    | succ n ih =>
      intro i₀ j₀ dx dy hsum L hL
      rw [hgp_succ, List.mem_append] at hL
      rcases hL with hL1 | hL2
      · split_ifs at hL1 with hdx
        · rcases List.mem_map.mp hL1 with ⟨tl, htl, rfl⟩
          obtain ⟨hlen, hidx⟩ := ih (i₀ + 1) j₀ (dx - 1) dy (by omega) tl htl
          refine ⟨by simp [hlen], fun s hs => ?_⟩
          cases s with
          | zero => simp
          | succ s' =>
            have hs' : s' < tl.length := by simp at hs; omega
            have h := hidx s' hs'
            simp only [List.getElem_cons_succ]
            omega
        · simp at hL1
      · split_ifs at hL2 with hdy
        · rcases List.mem_map.mp hL2 with ⟨tl, htl, rfl⟩
          obtain ⟨hlen, hidx⟩ := ih i₀ (j₀ + 1) dx (dy - 1) (by omega) tl htl
          refine ⟨by simp [hlen], fun s hs => ?_⟩
          cases s with
          | zero => simp
          | succ s' =>
            have hs' : s' < tl.length := by simp at hs; omega
            have h := hidx s' hs'
            simp only [List.getElem_cons_succ]
            omega
        · simp at hL2

  have hgp_mem_bounds : ∀ {n i₀ j₀ dx dy : ℕ}, dx + dy = n →
      ∀ {L}, L ∈ gp n i₀ j₀ dx dy → ∀ p ∈ L,
        i₀ ≤ p.1 ∧ p.1 ≤ i₀ + dx ∧ j₀ ≤ p.2 ∧ p.2 ≤ j₀ + dy := by
    intro n i₀ j₀ dx dy hsum L hL p hp
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hp
    have h := (hgp_spec n i₀ j₀ dx dy hsum L hL).2 s hs
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

  have hgp_nodup : ∀ {n i₀ j₀ dx dy : ℕ}, dx + dy = n →
      ∀ {L}, L ∈ gp n i₀ j₀ dx dy → L.Nodup := by
    intro n i₀ j₀ dx dy hsum L hL
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    change L[s₁]'hs₁ = L[s₂]'hs₂ at heq
    have h1 := ((hgp_spec n i₀ j₀ dx dy hsum L hL).2 s₁ hs₁).2.2.2.2
    have h2 := ((hgp_spec n i₀ j₀ dx dy hsum L hL).2 s₂ hs₂).2.2.2.2
    rw [heq] at h1
    simp only [Fin.ext_iff]
    omega

  have hgp_last : ∀ {n i₀ j₀ dx dy : ℕ}, dx + dy = n →
      ∀ {L}, L ∈ gp n i₀ j₀ dx dy → (i₀ + dx, j₀ + dy) ∈ L := by
    intro n i₀ j₀ dx dy hsum L hL
    obtain ⟨hlen, hidx⟩ := hgp_spec n i₀ j₀ dx dy hsum L hL
    have hn : n < L.length := by omega
    have h := hidx n hn
    have heq : L[n]'hn = (i₀ + dx, j₀ + dy) := Prod.ext (by omega) (by omega)
    rw [← heq]
    exact List.getElem_mem hn

  have hgp_row_col : ∀ (n i₀ j₀ dx dy : ℕ), dx + dy = n →
      ∀ L ∈ gp n i₀ j₀ dx dy,
        (∀ i, i₀ ≤ i → i ≤ i₀ + dx → ∃ p ∈ L, p.1 = i) ∧
        (∀ j, j₀ ≤ j → j ≤ j₀ + dy → ∃ p ∈ L, p.2 = j) := by
    intro n
    induction n with
    | zero =>
      intro i₀ j₀ dx dy hsum L hL
      have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      subst hdx0; subst hdy0
      rw [hgp_zero] at hL
      simp only [and_self, ↓reduceIte, List.mem_singleton] at hL
      subst hL
      refine ⟨fun i hi1 hi2 => ⟨(i₀, j₀), by simp, by omega⟩,
              fun j hj1 hj2 => ⟨(i₀, j₀), by simp, by omega⟩⟩
    | succ n ih =>
      intro i₀ j₀ dx dy hsum L hL
      rw [hgp_succ, List.mem_append] at hL
      rcases hL with hL1 | hL2
      · split_ifs at hL1 with hdx
        · rcases List.mem_map.mp hL1 with ⟨tl, htl, rfl⟩
          obtain ⟨ihR, ihC⟩ := ih (i₀ + 1) j₀ (dx - 1) dy (by omega) tl htl
          refine ⟨fun i hi1 hi2 => ?_, fun j hj1 hj2 => ?_⟩
          · by_cases hi0 : i = i₀
            · exact ⟨(i₀, j₀), List.mem_cons_self, hi0.symm⟩
            · obtain ⟨p, hp, hp1⟩ := ihR i (by omega) (by omega)
              exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩
          · obtain ⟨p, hp, hp2⟩ := ihC j hj1 hj2
            exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
        · simp at hL1
      · split_ifs at hL2 with hdy
        · rcases List.mem_map.mp hL2 with ⟨tl, htl, rfl⟩
          obtain ⟨ihR, ihC⟩ := ih i₀ (j₀ + 1) dx (dy - 1) (by omega) tl htl
          refine ⟨fun i hi1 hi2 => ?_, fun j hj1 hj2 => ?_⟩
          · obtain ⟨p, hp, hp1⟩ := ihR i hi1 hi2
            exact ⟨p, List.mem_cons_of_mem _ hp, hp1⟩
          · by_cases hj0 : j = j₀
            · exact ⟨(i₀, j₀), List.mem_cons_self, hj0.symm⟩
            · obtain ⟨p, hp, hp2⟩ := ihC j (by omega) (by omega)
              exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
        · simp at hL2

  have hgp_chain : ∀ (n i₀ j₀ dx dy : ℕ), dx + dy = n →
      ∀ L ∈ gp n i₀ j₀ dx dy, ∀ p ∈ L, ∀ q ∈ L, ¬ (p.1 < q.1 ∧ q.2 < p.2) := by
    intro n
    induction n with
    | zero =>
      intro i₀ j₀ dx dy hsum L hL p hp q hq
      have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      subst hdx0; subst hdy0
      rw [hgp_zero] at hL
      simp only [and_self, ↓reduceIte, List.mem_singleton] at hL
      subst hL; simp at hp hq; subst hp; subst hq; omega
    | succ n ih =>
      intro i₀ j₀ dx dy hsum L hL p hp q hq
      rw [hgp_succ, List.mem_append] at hL
      rcases hL with hL1 | hL2
      · split_ifs at hL1 with hdx
        · rcases List.mem_map.mp hL1 with ⟨tl, htl, rfl⟩
          rcases List.mem_cons.mp hp with rfl | hp_tl
          · rcases List.mem_cons.mp hq with rfl | hq_tl
            · omega
            · have hb := hgp_mem_bounds (by omega) htl q hq_tl; omega
          · rcases List.mem_cons.mp hq with rfl | hq_tl
            · have hb := hgp_mem_bounds (by omega) htl p hp_tl; omega
            · exact ih (i₀ + 1) j₀ (dx - 1) dy (by omega) tl htl p hp_tl q hq_tl
        · simp at hL1
      · split_ifs at hL2 with hdy
        · rcases List.mem_map.mp hL2 with ⟨tl, htl, rfl⟩
          rcases List.mem_cons.mp hp with rfl | hp_tl
          · rcases List.mem_cons.mp hq with rfl | hq_tl
            · omega
            · have hb := hgp_mem_bounds (by omega) htl q hq_tl; omega
          · rcases List.mem_cons.mp hq with rfl | hq_tl
            · have hb := hgp_mem_bounds (by omega) htl p hp_tl; omega
            · exact ih i₀ (j₀ + 1) dx (dy - 1) (by omega) tl htl p hp_tl q hq_tl
        · simp at hL2

  have hgp_toFinset_nodup : ∀ (n i₀ j₀ dx dy : ℕ), dx + dy = n →
      ((gp n i₀ j₀ dx dy).map List.toFinset).Nodup := by
    intro n
    induction n with
    | zero =>
      intro i₀ j₀ dx dy hsum
      have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      subst hdx0; subst hdy0
      rw [hgp_zero]; simp
    | succ n ih =>
      intro i₀ j₀ dx dy hsum
      rw [hgp_succ, List.map_append, List.nodup_append]
      have hConsInj : ∀ {i₁ j₁ dx₁ dy₁ : ℕ}, dx₁ + dy₁ = n → i₀ + j₀ < i₁ + j₁ →
          (((gp n i₁ j₁ dx₁ dy₁).map ((i₀, j₀) :: ·)).map List.toFinset).Nodup := by
        intro i₁ j₁ dx₁ dy₁ hsum1 hlt
        rw [List.map_map]
        have hBase := ih i₁ j₁ dx₁ dy₁ hsum1
        refine List.Nodup.map_on ?_ hBase.of_map
        intro tl₁ htl₁ tl₂ htl₂ heq
        have hnot1 : (i₀, j₀) ∉ tl₁.toFinset := by
          rw [List.mem_toFinset]; intro hm
          have hb := hgp_mem_bounds hsum1 htl₁ (i₀, j₀) hm; omega
        have hnot2 : (i₀, j₀) ∉ tl₂.toFinset := by
          rw [List.mem_toFinset]; intro hm
          have hb := hgp_mem_bounds hsum1 htl₂ (i₀, j₀) hm; omega
        have her : (((i₀, j₀) :: tl₁).toFinset).erase (i₀, j₀) =
            (((i₀, j₀) :: tl₂).toFinset).erase (i₀, j₀) := congrArg (·.erase (i₀, j₀)) heq
        simp only [List.toFinset_cons, Finset.erase_insert hnot1,
          Finset.erase_insert hnot2] at her
        exact List.inj_on_of_nodup_map hBase htl₁ htl₂ her
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with hdx
        · exact hConsInj (by omega) (by omega)
        · simp
      · split_ifs with hdy
        · exact hConsInj (by omega) (by omega)
        · simp
      · intro s₁ hs₁ s₂ hs₂ heq
        split_ifs at hs₁ with hdx
        · split_ifs at hs₂ with hdy
          · rcases List.mem_map.mp hs₁ with ⟨L₁, hL₁, rfl⟩
            rcases List.mem_map.mp hL₁ with ⟨tl₁, htl₁, rfl⟩
            rcases List.mem_map.mp hs₂ with ⟨L₂, hL₂, rfl⟩
            rcases List.mem_map.mp hL₂ with ⟨tl₂, htl₂, rfl⟩
            obtain ⟨hlen1, hidx1⟩ := hgp_spec n (i₀ + 1) j₀ (dx - 1) dy (by omega) tl₁ htl₁
            have h0 : 0 < tl₁.length := by omega
            have hhd1 : tl₁[0]'h0 = (i₀ + 1, j₀) := by
              have h := hidx1 0 h0; exact Prod.ext (by omega) (by omega)
            have hmem1 : (i₀ + 1, j₀) ∈ ((i₀, j₀) :: tl₁).toFinset := by
              rw [List.mem_toFinset]; exact List.mem_cons_of_mem _ (hhd1 ▸ List.getElem_mem h0)
            rw [heq, List.mem_toFinset] at hmem1
            rcases List.mem_cons.mp hmem1 with heq0 | hmem2
            · have := congrArg Prod.fst heq0; dsimp at this; omega
            · have hb := hgp_mem_bounds (by omega) htl₂ (i₀ + 1, j₀) hmem2; omega
          · simp at hs₂
        · simp at hs₁

  have hgp_extend : ∀ (n i₀ j₀ dx dy : ℕ), dx + dy = n →
      ∀ (S : Set (ℕ × ℕ)),
        (∀ p ∈ S, i₀ ≤ p.1 ∧ p.1 ≤ i₀ + dx ∧ j₀ ≤ p.2 ∧ p.2 ≤ j₀ + dy) →
        (∀ p ∈ S, ∀ q ∈ S, ¬ (p.1 < q.1 ∧ q.2 < p.2)) →
        ∃ L ∈ gp n i₀ j₀ dx dy, ∀ p ∈ S, p ∈ L := by
    intro n
    induction n with
    | zero =>
      intro i₀ j₀ dx dy hsum S hBnd _
      have hdx0 : dx = 0 := by omega
      have hdy0 : dy = 0 := by omega
      subst hdx0; subst hdy0
      refine ⟨[(i₀, j₀)], by rw [hgp_zero]; simp, fun p hp => ?_⟩
      have hb := hBnd p hp
      have heq : p = (i₀, j₀) := Prod.ext (by omega) (by omega)
      rw [heq]; simp
    | succ n ih =>
      intro i₀ j₀ dx dy hsum S hBnd hAnti
      let S' : Set (ℕ × ℕ) := {p ∈ S | p ≠ (i₀, j₀)}
      have hAnti' : ∀ p ∈ S', ∀ q ∈ S', ¬ (p.1 < q.1 ∧ q.2 < p.2) :=
        fun p hp q hq => hAnti p hp.1 q hq.1
      by_cases hRow0 : ∃ p ∈ S', p.1 = i₀
      · obtain ⟨p₀, ⟨hp₀S, hp₀ne⟩, hp₀1⟩ := hRow0
        have hbp₀ := hBnd p₀ hp₀S
        have hp₀2_gt : j₀ + 1 ≤ p₀.2 := by
          by_cases hj : p₀.2 = j₀
          · exfalso; exact hp₀ne (Prod.ext hp₀1 hj)
          · omega
        have hdy : 0 < dy := by omega
        have hBnd' : ∀ q ∈ S', i₀ ≤ q.1 ∧ q.1 ≤ i₀ + dx ∧
            (j₀ + 1) ≤ q.2 ∧ q.2 ≤ (j₀ + 1) + (dy - 1) := by
          intro q ⟨hqS, hqne⟩
          have hbq := hBnd q hqS
          have hq2_gt : j₀ + 1 ≤ q.2 := by
            by_contra hlt
            have hq2_eq : q.2 = j₀ := by omega
            have hq1_gt : i₀ < q.1 := by
              by_cases hi : q.1 = i₀
              · exfalso; exact hqne (Prod.ext hi hq2_eq)
              · omega
            exact hAnti p₀ hp₀S q hqS ⟨by omega, by omega⟩
          exact ⟨hbq.1, hbq.2.1, hq2_gt, by omega⟩
        obtain ⟨tl, htl, hsub⟩ := ih i₀ (j₀ + 1) dx (dy - 1) (by omega) S' hBnd' hAnti'
        refine ⟨(i₀, j₀) :: tl, ?_, fun p hp => ?_⟩
        · rw [hgp_succ]; exact List.mem_append_right _ (by simp [hdy, htl])
        · by_cases hpeq : p = (i₀, j₀)
          · rw [hpeq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub p ⟨hp, hpeq⟩)
      · have hRow0' : ∀ q ∈ S', q.1 ≠ i₀ := fun q hq heq => hRow0 ⟨q, hq, heq⟩
        by_cases hdx : 0 < dx
        · have hBnd' : ∀ q ∈ S', (i₀ + 1) ≤ q.1 ∧ q.1 ≤ (i₀ + 1) + (dx - 1) ∧
              j₀ ≤ q.2 ∧ q.2 ≤ j₀ + dy := by
            intro q hq
            have hbq := hBnd q hq.1
            have hne1 : q.1 ≠ i₀ := hRow0' q hq
            exact ⟨by omega, by omega, hbq.2.2.1, hbq.2.2.2⟩
          obtain ⟨tl, htl, hsub⟩ := ih (i₀ + 1) j₀ (dx - 1) dy (by omega) S' hBnd' hAnti'
          refine ⟨(i₀, j₀) :: tl, ?_, fun p hp => ?_⟩
          · rw [hgp_succ]; exact List.mem_append_left _ (by simp [hdx, htl])
          · by_cases hpeq : p = (i₀, j₀)
            · rw [hpeq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub p ⟨hp, hpeq⟩)
        · have hdx0 : dx = 0 := by omega
          have hdy : 0 < dy := by omega
          obtain ⟨tl, htl, _⟩ := ih i₀ (j₀ + 1) 0 (dy - 1) (by omega) ∅
            (fun _ h => False.elim h) (fun _ h => False.elim h)
          refine ⟨(i₀, j₀) :: tl, ?_, fun p hp => ?_⟩
          · rw [hgp_succ]; subst hdx0; exact List.mem_append_right _ (by simp [hdy, htl])
          · by_cases hpeq : p = (i₀, j₀)
            · rw [hpeq]; exact List.mem_cons_self
            · exfalso
              have hbq := hBnd p hp
              have hne1 : p.1 ≠ i₀ := hRow0' p ⟨hp, hpeq⟩
              omega

  have hDet3ZeroKer : ∀ (v₁ v₂ v₃ : R3),
      det3Vec v₁ v₂ v₃ = 0 →
      ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0 := by
    intro v₁ v₂ v₃ hdet
    unfold det3Vec at hdet
    by_cases hd01 : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0
    · refine ⟨v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0, -(v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0),
        v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0, Or.inr (Or.inr hd01), ?_⟩
      ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      · change _ * v₁ 0 + _ * v₂ 0 + _ * v₃ 0 = 0; ring
      · change _ * v₁ 1 + _ * v₂ 1 + _ * v₃ 1 = 0; ring
      · change _ * v₁ 2 + _ * v₂ 2 + _ * v₃ 2 = 0; linarith
    · by_cases hd02 : v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0 ≠ 0
      · refine ⟨v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0, -(v₁ 0 * v₃ 2 - v₁ 2 * v₃ 0),
          v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0, Or.inr (Or.inr hd02), ?_⟩
        ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        · change _ * v₁ 0 + _ * v₂ 0 + _ * v₃ 0 = 0; ring
        · change _ * v₁ 1 + _ * v₂ 1 + _ * v₃ 1 = 0; linarith
        · change _ * v₁ 2 + _ * v₂ 2 + _ * v₃ 2 = 0; ring
      · by_cases hd12 : v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1 ≠ 0
        · refine ⟨v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1, -(v₁ 1 * v₃ 2 - v₁ 2 * v₃ 1),
            v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, Or.inr (Or.inr hd12), ?_⟩
          ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          · change _ * v₁ 0 + _ * v₂ 0 + _ * v₃ 0 = 0; linarith
          · change _ * v₁ 1 + _ * v₂ 1 + _ * v₃ 1 = 0; ring
          · change _ * v₁ 2 + _ * v₂ 2 + _ * v₃ 2 = 0; ring
        · have hz01 : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := not_ne_iff.mp hd01
          have hz02 : v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0 = 0 := not_ne_iff.mp hd02
          have hz12 : v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1 = 0 := not_ne_iff.mp hd12
          by_cases hv0 : v₁ 0 ≠ 0
          · refine ⟨-v₂ 0, v₁ 0, 0, Or.inr (Or.inl hv0), ?_⟩
            ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            · change -v₂ 0 * v₁ 0 + v₁ 0 * v₂ 0 + 0 * v₃ 0 = 0; ring
            · change -v₂ 0 * v₁ 1 + v₁ 0 * v₂ 1 + 0 * v₃ 1 = 0; linarith
            · change -v₂ 0 * v₁ 2 + v₁ 0 * v₂ 2 + 0 * v₃ 2 = 0; linarith
          · by_cases hv1 : v₁ 1 ≠ 0
            · refine ⟨-v₂ 1, v₁ 1, 0, Or.inr (Or.inl hv1), ?_⟩
              ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
              · change -v₂ 1 * v₁ 0 + v₁ 1 * v₂ 0 + 0 * v₃ 0 = 0; linarith
              · change -v₂ 1 * v₁ 1 + v₁ 1 * v₂ 1 + 0 * v₃ 1 = 0; ring
              · change -v₂ 1 * v₁ 2 + v₁ 1 * v₂ 2 + 0 * v₃ 2 = 0; linarith
            · by_cases hv2 : v₁ 2 ≠ 0
              · refine ⟨-v₂ 2, v₁ 2, 0, Or.inr (Or.inl hv2), ?_⟩
                ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
                · change -v₂ 2 * v₁ 0 + v₁ 2 * v₂ 0 + 0 * v₃ 0 = 0; linarith
                · change -v₂ 2 * v₁ 1 + v₁ 2 * v₂ 1 + 0 * v₃ 1 = 0; linarith
                · change -v₂ 2 * v₁ 2 + v₁ 2 * v₂ 2 + 0 * v₃ 2 = 0; ring
              · have z0 : v₁ 0 = 0 := not_ne_iff.mp hv0
                have z1 : v₁ 1 = 0 := not_ne_iff.mp hv1
                have z2 : v₁ 2 = 0 := not_ne_iff.mp hv2
                refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
                ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
                · change 1 * v₁ 0 + 0 * v₂ 0 + 0 * v₃ 0 = 0; linarith
                · change 1 * v₁ 1 + 0 * v₂ 1 + 0 * v₃ 1 = 0; linarith
                · change 1 * v₁ 2 + 0 * v₂ 2 + 0 * v₃ 2 = 0; linarith

  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    have hle3 : ∀ (x y z : Fin n₀), ({x, y, z} : Finset (Fin n₀)).card ≤ 3 := fun x y z =>
      le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hs : ({a, c, d} : Finset (Fin n₀)) = {a, a, c, d} := by ext x; simp
      have := hle3 a c d; rw [hs] at this; omega
    · have hs : ({a, b, d} : Finset (Fin n₀)) = {a, b, a, d} := by ext x; simp; tauto
      have := hle3 a b d; rw [hs] at this; omega
    · have hs : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, a} := by ext x; simp; tauto
      have := hle3 a b c; rw [hs] at this; omega
    · have hs : ({a, b, d} : Finset (Fin n₀)) = {a, b, b, d} := by ext x; simp
      have := hle3 a b d; rw [hs] at this; omega
    · have hs : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, b} := by ext x; simp; tauto
      have := hle3 a b c; rw [hs] at this; omega
    · have hs : ({a, b, c} : Finset (Fin n₀)) = {a, b, c, c} := by ext x; simp
      have := hle3 a b c; rw [hs] at this; omega

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀), ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v (fun i _ hi => Pi.single_eq_of_ne hi 1)
      (fun hv => absurd (Finset.mem_univ v) hv), Pi.single_eq_same]

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, fun i hi => ?_⟩
    have hne : i ≠ v := fun heq => hi (heq.symm ▸ hv)
    exact Pi.single_eq_of_ne hne 1

  have hDet3NeZero : ∀ {a₀ b₀ : ℕ}
      (π : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ))
      (q : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀)
      (t : Fin b₀ × Fin b₀ × Fin b₀ × Fin b₀),
      (zhTetFinset q).card = 4 →
      (zhTetFinset t).card = 4 →
      π '' zhSimplexCarrier a₀ (zhTetFinset q) ⊆ zhSimplexCarrier b₀ (zhTetFinset t) →
      Set.InjOn π (zhSimplexCarrier a₀ (zhTetFinset q)) →
      let p : (Fin b₀ → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
      let q₀ := p (π (Pi.single q.1 1))
      let q₁ := p (π (Pi.single q.2.1 1))
      let q₂ := p (π (Pi.single q.2.2.1 1))
      let q₃ := p (π (Pi.single q.2.2.2 1))
      det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) ≠ 0 := by
    intro a₀ b₀ π q t hq4 ht4 hSub hInj p q₀ q₁ q₂ q₃ hdet0
    obtain ⟨hq01, hq02, hq03, hq12, hq13, hq23⟩ := hCard4_distinct q hq4
    obtain ⟨ht01, ht02, ht03, _, _, _⟩ := hCard4_distinct t ht4
    obtain ⟨c₁, c₂, c₃, hc_ne, hcomb⟩ := hDet3ZeroKer (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) hdet0
    let c₀ : ℝ := -(c₁ + c₂ + c₃)
    let z₀ := π (Pi.single q.1 1)
    let z₁ := π (Pi.single q.2.1 1)
    let z₂ := π (Pi.single q.2.2.1 1)
    let z₃ := π (Pi.single q.2.2.2 1)
    have hz₀ : z₀ ∈ zhSimplexCarrier b₀ (zhTetFinset t) :=
      hSub ⟨Pi.single q.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
    have hz₁ : z₁ ∈ zhSimplexCarrier b₀ (zhTetFinset t) :=
      hSub ⟨Pi.single q.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
    have hz₂ : z₂ ∈ zhSimplexCarrier b₀ (zhTetFinset t) :=
      hSub ⟨Pi.single q.2.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
    have hz₃ : z₃ ∈ zhSimplexCarrier b₀ (zhTetFinset t) :=
      hSub ⟨Pi.single q.2.2.2 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
    let δ : Fin a₀ → ℝ :=
      c₀ • Pi.single q.1 (1 : ℝ) + c₁ • Pi.single q.2.1 (1 : ℝ) +
      c₂ • Pi.single q.2.2.1 (1 : ℝ) + c₃ • Pi.single q.2.2.2 (1 : ℝ)
    have hπδ_eq : π δ = c₁ • (z₁ - z₀) + c₂ • (z₂ - z₀) + c₃ • (z₃ - z₀) := by
      dsimp only [δ, c₀, z₀, z₁, z₂, z₃]
      simp only [map_add, map_smul, map_neg, neg_smul, add_smul, smul_sub]
      abel
    have hCoord0 : (π δ) t.2.1 = 0 ∧ (π δ) t.2.2.1 = 0 ∧ (π δ) t.2.2.2 = 0 := by
      have h0 := congrArg (fun x : R3 => x 0) hcomb
      have h1 := congrArg (fun x : R3 => x 1) hcomb
      have h2 := congrArg (fun x : R3 => x 2) hcomb
      simp only [q₀, q₁, q₂, q₃, p, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
      dsimp at h0 h1 h2
      rw [hπδ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact ⟨h0, h1, h2⟩
    have hOut0 : ∀ j : Fin b₀, j ≠ t.1 → (π δ) j = 0 := by
      intro j hj0
      by_cases hj1 : j = t.2.1
      · subst hj1; exact hCoord0.1
      · by_cases hj2 : j = t.2.2.1
        · subst hj2; exact hCoord0.2.1
        · by_cases hj3 : j = t.2.2.2
          · subst hj3; exact hCoord0.2.2
          · have hjn : j ∉ zhTetFinset t := by simp [zhTetFinset, hj0, hj1, hj2, hj3]
            rw [hπδ_eq]
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              hz₀.2.2 j hjn, hz₁.2.2 j hjn, hz₂.2.2 j hjn, hz₃.2.2 j hjn, sub_self, mul_zero, add_zero]
    have hSumπδ : ∑ j : Fin b₀, (π δ) j = 0 := by
      rw [hπδ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hz₀.2.1, hz₁.2.1, hz₂.2.1, hz₃.2.1,
        sub_self, mul_zero, add_zero]
    have ht1_0 : (π δ) t.1 = 0 := by
      have hs := Finset.sum_eq_single t.1 (fun j _ hj => hOut0 j hj)
        (fun ht1 => absurd (Finset.mem_univ t.1) ht1)
      linarith
    have hπδ_zero : π δ = 0 := by
      ext j
      by_cases hj : j = t.1
      · subst hj; exact ht1_0
      · exact hOut0 j hj
    let b_q : Fin a₀ → ℝ := (1 / 4 : ℝ) •
      (Pi.single q.1 1 + Pi.single q.2.1 1 + Pi.single q.2.2.1 1 + Pi.single q.2.2.2 1)
    let M_c : ℝ := |c₀| + |c₁| + |c₂| + |c₃| + 1
    have hMc_pos : 0 < M_c := by
      dsimp only [M_c]; positivity
    let ε : ℝ := 1 / (8 * M_c)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hbq_mem : b_q ∈ zhSimplexCarrier a₀ (zhTetFinset q) := by
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [b_q]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have := hSingle_nn q.1 i; have := hSingle_nn q.2.1 i
        have := hSingle_nn q.2.2.1 i; have := hSingle_nn q.2.2.2 i
        linarith
      · dsimp only [b_q]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, hSingle_sum]
        norm_num
      · have hi0 : i ≠ q.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi1 : i ≠ q.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi2 : i ≠ q.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi3 : i ≠ q.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
        dsimp only [b_q]
        simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
          Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    have hbqδ_mem : b_q + ε • δ ∈ zhSimplexCarrier a₀ (zhTetFinset q) := by
      have hBound : ∀ c : ℝ, |c| ≤ M_c → 0 ≤ (1 / 4 : ℝ) + ε * c := by
        intro c hc
        have h1 : -M_c ≤ c := (abs_le.mp hc).1
        have h2 : -(1 / 8 : ℝ) ≤ ε * c := by
          dsimp only [ε]
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          linarith
        linarith
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · by_cases hi0 : i = q.1
        · subst hi0
          simp only [b_q, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hq01, Pi.single_eq_of_ne hq02, Pi.single_eq_of_ne hq03]
          linarith [hBound c₀ (by dsimp [M_c]; linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃])]
        · by_cases hi1 : i = q.2.1
          · subst hi1
            simp only [b_q, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hq01.symm, Pi.single_eq_of_ne hq12, Pi.single_eq_of_ne hq13]
            linarith [hBound c₁ (by dsimp [M_c]; linarith [abs_nonneg c₀, abs_nonneg c₂, abs_nonneg c₃])]
          · by_cases hi2 : i = q.2.2.1
            · subst hi2
              simp only [b_q, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                Pi.single_eq_of_ne hq02.symm, Pi.single_eq_of_ne hq12.symm, Pi.single_eq_of_ne hq23]
              linarith [hBound c₂ (by dsimp [M_c]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₃])]
            · by_cases hi3 : i = q.2.2.2
              · subst hi3
                simp only [b_q, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                  Pi.single_eq_of_ne hq03.symm, Pi.single_eq_of_ne hq13.symm, Pi.single_eq_of_ne hq23.symm]
                linarith [hBound c₃ (by dsimp [M_c]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂])]
              · have hin : i ∉ zhTetFinset q := by simp [zhTetFinset, hi0, hi1, hi2, hi3]
                rw [Pi.add_apply, hbq_mem.2.2 i hin, Pi.smul_apply]
                simp [δ, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          hbq_mem.2.1, ← Finset.mul_sum]
        have hsumδ : ∑ i : Fin a₀, δ i = 0 := by
          dsimp only [δ, c₀]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingle_sum, mul_one]
          ring
        rw [hsumδ, mul_zero, add_zero]
      · have hi0 : i ≠ q.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi1 : i ≠ q.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi2 : i ≠ q.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have hi3 : i ≠ q.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
        rw [Pi.add_apply, hbq_mem.2.2 i hi]
        simp [δ, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
          Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    have hπ_eq : π (b_q + ε • δ) = π b_q := by
      rw [map_add, π.map_smul ε δ, hπδ_zero, smul_zero, add_zero]
    have heq_bq : b_q + ε • δ = b_q := hInj hbqδ_mem hbq_mem hπ_eq
    have hδ_zero : ∀ i : Fin a₀, δ i = 0 := by
      intro i
      have hi := congrFun heq_bq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      nlinarith
    have hc10 : c₁ = 0 := by
      have h := hδ_zero q.2.1
      simp only [δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hq01.symm, Pi.single_eq_of_ne hq12, Pi.single_eq_of_ne hq13] at h
      linarith
    have hc20 : c₂ = 0 := by
      have h := hδ_zero q.2.2.1
      simp only [δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hq02.symm, Pi.single_eq_of_ne hq12.symm, Pi.single_eq_of_ne hq23] at h
      linarith
    have hc30 : c₃ = 0 := by
      have h := hδ_zero q.2.2.2
      simp only [δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hq03.symm, Pi.single_eq_of_ne hq13.symm, Pi.single_eq_of_ne hq23.symm] at h
      linarith
    rcases hc_ne with h | h | h
    · exact h hc10
    · exact h hc20
    · exact h hc30

  have hDet3Swap12 : ∀ (u v w : R3), det3Vec v u w = -det3Vec u v w := by
    intro u v w; unfold det3Vec; ring

  intro K ℓ hNe hNodup hCard4 hVcov
  obtain ⟨t_base, ht_base⟩ := List.exists_mem_of_ne_nil K.tets hNe
  have hKn_pos : 0 < K.n := Nat.zero_lt_of_lt t_base.1.isLt

  obtain ⟨IsCutPair, hIsCutPair_iff⟩ :
      ∃ IsCutPair : Fin K.n × Fin K.n → Prop,
        ∀ ab, IsCutPair ab ↔
          (ℓ ab.1 < 0 ∧ 0 < ℓ ab.2 ∧ ∃ t ∈ K.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) :=
    ⟨fun ab => ℓ ab.1 < 0 ∧ 0 < ℓ ab.2 ∧ ∃ t ∈ K.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t,
     fun _ => Iff.rfl⟩

  obtain ⟨R, edgeOf, hEdgeInj, hEdgeSpec, hEdgeSurj⟩ :
      ∃ (R : ℕ) (edgeOf : Fin R → Fin K.n × Fin K.n),
        Function.Injective edgeOf ∧
        (∀ r : Fin R, IsCutPair (edgeOf r)) ∧
        (∀ ab : Fin K.n × Fin K.n, IsCutPair ab → ∃ r : Fin R, edgeOf r = ab) := by
    let allPairs : List (Fin K.n × Fin K.n) :=
      (List.finRange K.n).flatMap (fun a => (List.finRange K.n).map (fun b => (a, b)))
    have hAllNodup : allPairs.Nodup := by
      dsimp only [allPairs]
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => (List.nodup_finRange K.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange K.n).pairwise_of_forall_ne ?_
      intro a₁ _ a₂ _ hne x hx hy
      dsimp only at hx hy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    let E_list : List (Fin K.n × Fin K.n) :=
      allPairs.filter (fun ab => @decide (IsCutPair ab) (Classical.propDecidable _))
    have hENodup : E_list.Nodup := hAllNodup.filter _
    refine ⟨E_list.length, fun r => E_list[r.val]'r.isLt,
      List.nodup_iff_injective_getElem.mp hENodup, fun r => ?_, fun ab hab => ?_⟩
    · have hm : E_list[r.val]'r.isLt ∈ E_list := List.getElem_mem r.isLt
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hm).2
    · have hm_all : ab ∈ allPairs := by
        dsimp only [allPairs]
        exact List.mem_flatMap.mpr ⟨ab.1, List.mem_finRange ab.1,
          List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, Prod.eta ab⟩⟩
      have hm_E : ab ∈ E_list := List.mem_filter.mpr
        ⟨hm_all, @decide_eq_true _ (Classical.propDecidable _) hab⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm_E
      exact ⟨⟨idx, hidx⟩, heq⟩

  obtain ⟨N', hN'_eq⟩ : ∃ N' : ℕ, N' = R + K.n := ⟨R + K.n, rfl⟩
  have hN'_pos : 0 < N' := by omega
  let z_def : Fin N' := ⟨0, hN'_pos⟩

  obtain ⟨C_idx, O_idx, cutV, suppRaw, vertCarr,
          hC_inj, hO_inj, hCO_ne, hVertCases,
          hCutV_spec, hSupp_C, hSupp_O, hSupp_inj,
          hCarr_C, hCarr_O⟩ :
      ∃ (C_idx : Fin R → Fin N')
        (O_idx : Fin K.n → Fin N')
        (cutV : Fin K.n → Fin K.n → Fin N')
        (suppRaw : Fin N' → Finset (Fin K.n))
        (vertCarr : Fin N' → (Fin K.n → ℝ)),
        Function.Injective C_idx ∧
        Function.Injective O_idx ∧
        (∀ (r : Fin R) (v : Fin K.n), C_idx r ≠ O_idx v) ∧
        (∀ z : Fin N', (∃ r : Fin R, z = C_idx r) ∨ (∃ v : Fin K.n, z = O_idx v)) ∧
        (∀ a b : Fin K.n, IsCutPair (a, b) →
          ∃ r : Fin R, edgeOf r = (a, b) ∧ cutV a b = C_idx r) ∧
        (∀ r : Fin R, suppRaw (C_idx r) = {(edgeOf r).1, (edgeOf r).2}) ∧
        (∀ v : Fin K.n, suppRaw (O_idx v) = {v}) ∧
        Function.Injective suppRaw ∧
        (∀ r : Fin R, vertCarr (C_idx r) =
          (ℓ (edgeOf r).2 / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) • Pi.single (edgeOf r).1 (1 : ℝ) +
          ((-ℓ (edgeOf r).1) / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) • Pi.single (edgeOf r).2 (1 : ℝ)) ∧
        (∀ v : Fin K.n, vertCarr (O_idx v) = Pi.single v (1 : ℝ)) := by
    let eqv : Fin R ⊕ Fin K.n ≃ Fin N' :=
      finSumFinEquiv.trans (finCongr hN'_eq.symm)
    let C_fn : Fin R → Fin N' := fun r => eqv (Sum.inl r)
    let O_fn : Fin K.n → Fin N' := fun v => eqv (Sum.inr v)
    let cut_fn : Fin K.n → Fin K.n → Fin N' := fun a b =>
      @dite _ (IsCutPair (a, b)) (Classical.propDecidable _)
        (fun h => C_fn (Classical.choose (hEdgeSurj (a, b) h)))
        (fun _ => z_def)
    let supp_fn : Fin N' → Finset (Fin K.n) := fun z =>
      match eqv.symm z with
      | Sum.inl r => {(edgeOf r).1, (edgeOf r).2}
      | Sum.inr v => {v}
    let carr_fn : Fin N' → (Fin K.n → ℝ) := fun z =>
      match eqv.symm z with
      | Sum.inl r =>
          (ℓ (edgeOf r).2 / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) • Pi.single (edgeOf r).1 (1 : ℝ) +
          ((-ℓ (edgeOf r).1) / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) • Pi.single (edgeOf r).2 (1 : ℝ)
      | Sum.inr v => Pi.single v (1 : ℝ)
    have hC_i : Function.Injective C_fn := fun r₁ r₂ h => Sum.inl.inj (eqv.injective h)
    have hO_i : Function.Injective O_fn := fun v₁ v₂ h => Sum.inr.inj (eqv.injective h)
    have hCO : ∀ r v, C_fn r ≠ O_fn v := fun r v h => Sum.inl_ne_inr (eqv.injective h)
    have hCases : ∀ z : Fin N', (∃ r, z = C_fn r) ∨ (∃ v, z = O_fn v) := by
      intro z
      rcases eqv.surjective z with ⟨r | v, rfl⟩
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨v, rfl⟩
    have hSC : ∀ r, supp_fn (C_fn r) = {(edgeOf r).1, (edgeOf r).2} := by
      intro r; dsimp only [supp_fn, C_fn]; rw [eqv.symm_apply_apply]
    have hSO : ∀ v, supp_fn (O_fn v) = {v} := by
      intro v; dsimp only [supp_fn, O_fn]; rw [eqv.symm_apply_apply]
    refine ⟨C_fn, O_fn, cut_fn, supp_fn, carr_fn,
      hC_i, hO_i, hCO, hCases, ?_, hSC, hSO, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [cut_fn]
      rw [dif_pos hab]
      exact ⟨Classical.choose (hEdgeSurj (a, b) hab),
        Classical.choose_spec (hEdgeSurj (a, b) hab), rfl⟩
    · intro z₁ z₂ heq
      rcases hCases z₁ with ⟨r₁, rfl⟩ | ⟨v₁, rfl⟩ <;>
        rcases hCases z₂ with ⟨r₂, rfl⟩ | ⟨v₂, rfl⟩
      · rw [hSC, hSC] at heq
        obtain ⟨ha1, hb1, _⟩ := (hIsCutPair_iff (edgeOf r₁)).mp (hEdgeSpec r₁)
        obtain ⟨ha2, hb2, _⟩ := (hIsCutPair_iff (edgeOf r₂)).mp (hEdgeSpec r₂)
        have hm1 : (edgeOf r₁).1 ∈ ({(edgeOf r₂).1, (edgeOf r₂).2} : Finset (Fin K.n)) := by
          rw [← heq]; simp
        have hm2 : (edgeOf r₁).2 ∈ ({(edgeOf r₂).1, (edgeOf r₂).2} : Finset (Fin K.n)) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have he1 : (edgeOf r₁).1 = (edgeOf r₂).1 := by
          rcases hm1 with h | h
          · exact h
          · exfalso; rw [h] at ha1; linarith
        have he2 : (edgeOf r₁).2 = (edgeOf r₂).2 := by
          rcases hm2 with h | h
          · exfalso; rw [h] at hb1; linarith
          · exact h
        exact congrArg C_fn (hEdgeInj (Prod.ext he1 he2))
      · rw [hSC, hSO] at heq
        obtain ⟨ha1, hb1, _⟩ := (hIsCutPair_iff (edgeOf r₁)).mp (hEdgeSpec r₁)
        have hm1 : (edgeOf r₁).1 ∈ ({v₂} : Finset (Fin K.n)) := by rw [← heq]; simp
        have hm2 : (edgeOf r₁).2 ∈ ({v₂} : Finset (Fin K.n)) := by rw [← heq]; simp
        simp only [Finset.mem_singleton] at hm1 hm2
        rw [hm1] at ha1; rw [hm2] at hb1; linarith
      · rw [hSO, hSC] at heq
        obtain ⟨ha2, hb2, _⟩ := (hIsCutPair_iff (edgeOf r₂)).mp (hEdgeSpec r₂)
        have hm1 : (edgeOf r₂).1 ∈ ({v₁} : Finset (Fin K.n)) := by rw [heq]; simp
        have hm2 : (edgeOf r₂).2 ∈ ({v₁} : Finset (Fin K.n)) := by rw [heq]; simp
        simp only [Finset.mem_singleton] at hm1 hm2
        rw [hm1] at ha2; rw [hm2] at hb2; linarith
      · rw [hSO, hSO] at heq
        exact congrArg O_fn (Finset.singleton_injective heq)
    · intro r; dsimp only [carr_fn, C_fn]; rw [eqv.symm_apply_apply]
    · intro v; dsimp only [carr_fn, O_fn]; rw [eqv.symm_apply_apply]

  have hCarr_nn : ∀ (z : Fin N') (i : Fin K.n), 0 ≤ vertCarr z i := by
    intro z i
    rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
    · rw [hCarr_C]
      obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
      have hc1 : 0 ≤ ℓ (edgeOf r).2 / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1) :=
        div_nonneg (le_of_lt hb) (by linarith)
      have hc2 : 0 ≤ (-ℓ (edgeOf r).1) / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1) :=
        div_nonneg (by linarith) (by linarith)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc1 (hSingle_nn _ i)) (mul_nonneg hc2 (hSingle_nn _ i))
    · rw [hCarr_O]; exact hSingle_nn v i

  have hCarr_sum : ∀ z : Fin N', ∑ i : Fin K.n, vertCarr z i = 1 := by
    intro z
    rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
    · rw [hCarr_C]
      obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
      have hne : ℓ (edgeOf r).2 - ℓ (edgeOf r).1 ≠ 0 := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one]
      field_simp [hne]; ring
    · rw [hCarr_O]; exact hSingle_sum v

  have hCarr_zero : ∀ (z : Fin N') (i : Fin K.n), i ∉ suppRaw z → vertCarr z i = 0 := by
    intro z i hi
    rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
    · rw [hSupp_C] at hi
      have hne1 : i ≠ (edgeOf r).1 := fun h => hi (by simp [h])
      have hne2 : i ≠ (edgeOf r).2 := fun h => hi (by simp [h])
      rw [hCarr_C]
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · rw [hSupp_O] at hi
      have hne : i ≠ v := fun h => hi (by simp [h])
      rw [hCarr_O, Pi.single_eq_of_ne hne]

  have hEvalSingle : ∀ v : Fin K.n, pecsLinEval ℓ (Pi.single v (1 : ℝ)) = ℓ v := by
    intro v
    unfold pecsLinEval
    rw [Finset.sum_eq_single v (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun hv => absurd (Finset.mem_univ v) hv), Pi.single_eq_same, mul_one]

  have hCarr_eval_C : ∀ r : Fin R, pecsLinEval ℓ (vertCarr (C_idx r)) = 0 := by
    intro r
    obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
    have hne : ℓ (edgeOf r).2 - ℓ (edgeOf r).1 ≠ 0 := by linarith
    unfold pecsLinEval
    rw [hCarr_C]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ x : Fin K.n, ℓ x * ((ℓ (edgeOf r).2 / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) *
        (Pi.single (edgeOf r).1 (1 : ℝ) : Fin K.n → ℝ) x) =
        ℓ (edgeOf r).1 * (ℓ (edgeOf r).2 / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) := by
      rw [Finset.sum_eq_single (edgeOf r).1
        (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    have hs2 : ∑ x : Fin K.n, ℓ x * (((-ℓ (edgeOf r).1) / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) *
        (Pi.single (edgeOf r).2 (1 : ℝ) : Fin K.n → ℝ) x) =
        ℓ (edgeOf r).2 * ((-ℓ (edgeOf r).1) / (ℓ (edgeOf r).2 - ℓ (edgeOf r).1)) := by
      rw [Finset.sum_eq_single (edgeOf r).2
        (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    rw [hs1, hs2]
    field_simp [hne]; ring

  have hCarr_eval_O : ∀ v : Fin K.n, pecsLinEval ℓ (vertCarr (O_idx v)) = ℓ v := by
    intro v; rw [hCarr_O]; exact hEvalSingle v

  obtain ⟨π₁, hπ₁_apply, hπ₁_single⟩ :
      ∃ π₁ : (Fin N' → ℝ) →ₗ[ℝ] (Fin K.n → ℝ),
        (∀ w' : Fin N' → ℝ, π₁ w' = ∑ z : Fin N', w' z • vertCarr z) ∧
        (∀ z : Fin N', π₁ (Pi.single z 1) = vertCarr z) :=
    ⟨Fintype.linearCombination ℝ vertCarr,
     fun w' => Fintype.linearCombination_apply ℝ vertCarr w',
     fun z => by rw [Fintype.linearCombination_apply_single, one_smul]⟩

  have hπ₁_sum_coords : ∀ w' : Fin N' → ℝ, ∑ i : Fin K.n, (π₁ w') i = ∑ z : Fin N', w' z := by
    intro w'
    rw [hπ₁_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z _ => by rw [← Finset.mul_sum, hCarr_sum z, mul_one])

  have hπ₁_eval : ∀ w' : Fin N' → ℝ,
      pecsLinEval ℓ (π₁ w') = ∑ z : Fin N', w' z * pecsLinEval ℓ (vertCarr z) := by
    intro w'
    unfold pecsLinEval
    rw [hπ₁_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    exact Finset.sum_congr rfl (fun i _ => by ring)

  have hπ₁_simplex_sub : ∀ {s' : Finset (Fin N')} {s : Finset (Fin K.n)},
      s'.biUnion suppRaw ⊆ s →
      π₁ '' zhSimplexCarrier N' s' ⊆ zhSimplexCarrier K.n s := by
    rintro s' s hbi _ ⟨w', hw', rfl⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [hπ₁_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw'.1 z) (hCarr_nn z i))
    · rw [hπ₁_sum_coords, hw'.2.1]
    · rw [hπ₁_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero (fun z _ => ?_)
      by_cases hz : z ∈ s'
      · have hni : i ∉ suppRaw z := fun his =>
          hi (hbi (Finset.mem_biUnion.mpr ⟨z, hz, his⟩))
        rw [hCarr_zero z i hni, mul_zero]
      · rw [hw'.2.2 z hz, zero_mul]

  have hπ₁_sign_neg : ∀ {s' : Finset (Fin N')},
      (∀ z ∈ s', pecsLinEval ℓ (vertCarr z) ≤ 0) →
      ∀ w' ∈ zhSimplexCarrier N' s', pecsLinEval ℓ (π₁ w') ≤ 0 := by
    intro s' hle w' hw'
    rw [hπ₁_eval]
    refine Finset.sum_nonpos (fun z _ => ?_)
    by_cases hz : z ∈ s'
    · exact mul_nonpos_of_nonneg_of_nonpos (hw'.1 z) (hle z hz)
    · rw [hw'.2.2 z hz, zero_mul]

  have hπ₁_sign_pos : ∀ {s' : Finset (Fin N')},
      (∀ z ∈ s', 0 ≤ pecsLinEval ℓ (vertCarr z)) →
      ∀ w' ∈ zhSimplexCarrier N' s', 0 ≤ pecsLinEval ℓ (π₁ w') := by
    intro s' hge w' hw'
    rw [hπ₁_eval]
    refine Finset.sum_nonneg (fun z _ => ?_)
    by_cases hz : z ∈ s'
    · exact mul_nonneg (hw'.1 z) (hge z hz)
    · rw [hw'.2.2 z hz, zero_mul]

  obtain ⟨A_of, Z_of, B_of, hAZB_spec⟩ :
      ∃ (A_of Z_of B_of : Fin K.n × Fin K.n × Fin K.n × Fin K.n → List (Fin K.n)),
        ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
          (A_of t).Nodup ∧ (Z_of t).Nodup ∧ (B_of t).Nodup ∧
          List.Pairwise (· < ·) (A_of t) ∧
          List.Pairwise (· < ·) (Z_of t) ∧
          List.Pairwise (· < ·) (B_of t) ∧
          (∀ v, v ∈ A_of t ↔ v ∈ zhTetFinset t ∧ ℓ v < 0) ∧
          (∀ v, v ∈ Z_of t ↔ v ∈ zhTetFinset t ∧ ℓ v = 0) ∧
          (∀ v, v ∈ B_of t ↔ v ∈ zhTetFinset t ∧ 0 < ℓ v) ∧
          ((A_of t).toFinset ∪ (Z_of t).toFinset ∪ (B_of t).toFinset = zhTetFinset t) ∧
          ((zhTetFinset t).card = 4 → (A_of t).length + (Z_of t).length + (B_of t).length = 4) := by
    let Af := fun t => (List.finRange K.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ ℓ v < 0) (Classical.propDecidable _))
    let Zf := fun t => (List.finRange K.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ ℓ v = 0) (Classical.propDecidable _))
    let Bf := fun t => (List.finRange K.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ 0 < ℓ v) (Classical.propDecidable _))
    refine ⟨Af, Zf, Bf, fun t => ?_⟩
    have hAn : (Af t).Nodup := (List.nodup_finRange K.n).filter _
    have hZn : (Zf t).Nodup := (List.nodup_finRange K.n).filter _
    have hBn : (Bf t).Nodup := (List.nodup_finRange K.n).filter _
    have hAp : List.Pairwise (· < ·) (Af t) := (List.pairwise_lt_finRange K.n).filter _
    have hZp : List.Pairwise (· < ·) (Zf t) := (List.pairwise_lt_finRange K.n).filter _
    have hBp : List.Pairwise (· < ·) (Bf t) := (List.pairwise_lt_finRange K.n).filter _
    have hAm : ∀ v, v ∈ Af t ↔ v ∈ zhTetFinset t ∧ ℓ v < 0 := fun v => by
      simp only [Af, List.mem_filter, List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hZm : ∀ v, v ∈ Zf t ↔ v ∈ zhTetFinset t ∧ ℓ v = 0 := fun v => by
      simp only [Zf, List.mem_filter, List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hBm : ∀ v, v ∈ Bf t ↔ v ∈ zhTetFinset t ∧ 0 < ℓ v := fun v => by
      simp only [Bf, List.mem_filter, List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hU : (Af t).toFinset ∪ (Zf t).toFinset ∪ (Bf t).toFinset = zhTetFinset t := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hAm, hZm, hBm]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases lt_trichotomy (ℓ v) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hv, hlt⟩)
        · exact Or.inl (Or.inr ⟨hv, heq⟩)
        · exact Or.inr ⟨hv, hgt⟩
    refine ⟨hAn, hZn, hBn, hAp, hZp, hBp, hAm, hZm, hBm, hU, fun hc4 => ?_⟩
    have hdAZ : Disjoint (Af t).toFinset (Zf t).toFinset := by
      rw [Finset.disjoint_left]; intro v hvA hvZ
      rw [List.mem_toFinset, hAm] at hvA; rw [List.mem_toFinset, hZm] at hvZ; linarith
    have hdAZB : Disjoint ((Af t).toFinset ∪ (Zf t).toFinset) (Bf t).toFinset := by
      rw [Finset.disjoint_left]; intro v hvAZ hvB
      rw [List.mem_toFinset, hBm] at hvB
      simp only [Finset.mem_union, List.mem_toFinset, hAm, hZm] at hvAZ
      rcases hvAZ with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hcard := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hdAZB, Finset.card_union_of_disjoint hdAZ,
      List.toFinset_card_of_nodup hAn, List.toFinset_card_of_nodup hZn,
      List.toFinset_card_of_nodup hBn, hc4] at hcard
    exact hcard

  obtain ⟨listToTet4, hListToTet4_finset⟩ :
      ∃ listToTet4 : List (Fin N') → Fin N' × Fin N' × Fin N' × Fin N',
        ∀ (L : List (Fin N')), L.length = 4 → zhTetFinset (listToTet4 L) = L.toFinset := by
    refine ⟨fun L => match L with
      | u₀ :: u₁ :: u₂ :: u₃ :: _ => (u₀, u₁, u₂, u₃)
      | _ => (z_def, z_def, z_def, z_def), ?_⟩
    intro L hlen
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
    ext x; simp [zhTetFinset]

  obtain ⟨orientTetFor, hOrientFinset, hOrientDetPos⟩ :
      ∃ orientTetFor : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
          (Fin N' × Fin N' × Fin N' × Fin N') → (Fin N' × Fin N' × Fin N' × Fin N'),
        (∀ t q, zhTetFinset (orientTetFor t q) = zhTetFinset q) ∧
        (∀ t q,
          (let p : (Fin K.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
           let q₀ := p (π₁ (Pi.single q.1 1))
           let q₁ := p (π₁ (Pi.single q.2.1 1))
           let q₂ := p (π₁ (Pi.single q.2.2.1 1))
           let q₃ := p (π₁ (Pi.single q.2.2.2 1))
           det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) ≠ 0) →
          (let p : (Fin K.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
           let t' := orientTetFor t q
           let q₀ := p (π₁ (Pi.single t'.1 1))
           let q₁ := p (π₁ (Pi.single t'.2.1 1))
           let q₂ := p (π₁ (Pi.single t'.2.2.1 1))
           let q₃ := p (π₁ (Pi.single t'.2.2.2 1))
           0 < det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀))) := by
    let ofn := fun (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (q : Fin N' × Fin N' × Fin N' × Fin N') =>
      let p : (Fin K.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
      let q₀ := p (π₁ (Pi.single q.1 1))
      let q₁ := p (π₁ (Pi.single q.2.1 1))
      let q₂ := p (π₁ (Pi.single q.2.2.1 1))
      let q₃ := p (π₁ (Pi.single q.2.2.2 1))
      if @decide (0 < det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)) (Classical.propDecidable _)
      then q else (q.1, q.2.2.1, q.2.1, q.2.2.2)
    refine ⟨ofn, fun t q => ?_, fun t q hne => ?_⟩
    · dsimp only [ofn]
      split_ifs
      · rfl
      · ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases eq_or_ne x q.1 with rfl | h1
        · simp
        · simp only [h1, false_or]
          rcases eq_or_ne x q.2.1 with rfl | h2
          · simp
          · rcases eq_or_ne x q.2.2.1 with rfl | h3
            · simp
            · simp [h2, h3]
    · dsimp only [ofn]
      split_ifs with hdec
      · exact @of_decide_eq_true _ (Classical.propDecidable _) hdec
      · have hnot : ¬ 0 < det3Vec _ _ _ :=
          fun hp => hdec (@decide_eq_true _ (Classical.propDecidable _) hp)
        have hlt : det3Vec _ _ _ < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne
        dsimp only
        rw [hDet3Swap12]
        linarith

  let ν_neg : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℕ × ℕ → Fin N' := fun t p =>
    if hi : p.1 < (A_of t).length then
      if hj : p.2 < (B_of t).length then cutV ((A_of t)[p.1]'hi) ((B_of t)[p.2]'hj)
      else O_idx ((A_of t)[p.1]'hi)
    else z_def

  let ν_pos : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℕ × ℕ → Fin N' := fun t p =>
    if hj : p.1 < (B_of t).length then
      if hi : p.2 < (A_of t).length then cutV ((A_of t)[p.2]'hi) ((B_of t)[p.1]'hj)
      else O_idx ((B_of t)[p.1]'hj)
    else z_def

  obtain ⟨rawEmitTets, hRawCase0, hRawCross⟩ :
      ∃ rawEmitTets : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
          List (Fin N' × Fin N' × Fin N' × Fin N'),
        (∀ t, ((A_of t).length = 0 ∨ (B_of t).length = 0) →
          rawEmitTets t = [(O_idx t.1, O_idx t.2.1, O_idx t.2.2.1, O_idx t.2.2.2)]) ∧
        (∀ t, 0 < (A_of t).length → 0 < (B_of t).length →
          rawEmitTets t =
            (gp ((A_of t).length - 1 + (B_of t).length) 0 0 ((A_of t).length - 1) (B_of t).length).map
              (fun L => listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)) ++
            (gp ((B_of t).length - 1 + (A_of t).length) 0 0 ((B_of t).length - 1) (A_of t).length).map
              (fun L => listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx))) := by
    let rfn := fun t =>
      if (A_of t).length = 0 ∨ (B_of t).length = 0 then
        [(O_idx t.1, O_idx t.2.1, O_idx t.2.2.1, O_idx t.2.2.2)]
      else
        (gp ((A_of t).length - 1 + (B_of t).length) 0 0 ((A_of t).length - 1) (B_of t).length).map
          (fun L => listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)) ++
        (gp ((B_of t).length - 1 + (A_of t).length) 0 0 ((B_of t).length - 1) (A_of t).length).map
          (fun L => listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx))
    refine ⟨rfn, fun t h0 => if_pos h0, fun t hA hB => if_neg (by omega)⟩

  have hNuNeg_spec : ∀ {t}, t ∈ K.tets →
      ∀ {i j : ℕ} (hi : i < (A_of t).length) (hj : j ≤ (B_of t).length),
        (if hlt : j < (B_of t).length then
          ∃ r : Fin R, edgeOf r = ((A_of t)[i]'hi, (B_of t)[j]'hlt) ∧
            ν_neg t (i, j) = C_idx r ∧
            suppRaw (ν_neg t (i, j)) = {(A_of t)[i]'hi, (B_of t)[j]'hlt} ∧
            pecsLinEval ℓ (vertCarr (ν_neg t (i, j))) = 0
         else
          ν_neg t (i, j) = O_idx ((A_of t)[i]'hi) ∧
          suppRaw (ν_neg t (i, j)) = {(A_of t)[i]'hi} ∧
          pecsLinEval ℓ (vertCarr (ν_neg t (i, j))) = ℓ ((A_of t)[i]'hi)) := by
    intro t ht i j hi hj
    obtain ⟨_, _, _, _, _, _, hAm, _, hBm, _, _⟩ := hAZB_spec t
    dsimp only [ν_neg]
    rw [dif_pos hi]
    split_ifs with hlt
    · have ha := (hAm _).mp (List.getElem_mem hi)
      have hb := (hBm _).mp (List.getElem_mem hlt)
      have hcp : IsCutPair ((A_of t)[i]'hi, (B_of t)[j]'hlt) :=
        (hIsCutPair_iff _).mpr ⟨ha.2, hb.2, t, ht, ha.1, hb.1⟩
      obtain ⟨r, hr_eq, hcv⟩ := hCutV_spec _ _ hcp
      refine ⟨r, hr_eq, hcv, ?_, ?_⟩
      · rw [hcv, hSupp_C, hr_eq]
      · rw [hcv, hCarr_eval_C]
    · exact ⟨rfl, hSupp_O _, hCarr_eval_O _⟩

  have hNuPos_spec : ∀ {t}, t ∈ K.tets →
      ∀ {j i : ℕ} (hj : j < (B_of t).length) (hi : i ≤ (A_of t).length),
        (if hlt : i < (A_of t).length then
          ∃ r : Fin R, edgeOf r = ((A_of t)[i]'hlt, (B_of t)[j]'hj) ∧
            ν_pos t (j, i) = C_idx r ∧
            suppRaw (ν_pos t (j, i)) = {(A_of t)[i]'hlt, (B_of t)[j]'hj} ∧
            pecsLinEval ℓ (vertCarr (ν_pos t (j, i))) = 0
         else
          ν_pos t (j, i) = O_idx ((B_of t)[j]'hj) ∧
          suppRaw (ν_pos t (j, i)) = {(B_of t)[j]'hj} ∧
          pecsLinEval ℓ (vertCarr (ν_pos t (j, i))) = ℓ ((B_of t)[j]'hj)) := by
    intro t ht j i hj hi
    obtain ⟨_, _, _, _, _, _, hAm, _, hBm, _, _⟩ := hAZB_spec t
    dsimp only [ν_pos]
    rw [dif_pos hj]
    split_ifs with hlt
    · have ha := (hAm _).mp (List.getElem_mem hlt)
      have hb := (hBm _).mp (List.getElem_mem hj)
      have hcp : IsCutPair ((A_of t)[i]'hlt, (B_of t)[j]'hj) :=
        (hIsCutPair_iff _).mpr ⟨ha.2, hb.2, t, ht, ha.1, hb.1⟩
      obtain ⟨r, hr_eq, hcv⟩ := hCutV_spec _ _ hcp
      refine ⟨r, hr_eq, hcv, ?_, ?_⟩
      · rw [hcv, hSupp_C, hr_eq]
      · rw [hcv, hCarr_eval_C]
    · exact ⟨rfl, hSupp_O _, hCarr_eval_O _⟩

  have hNuNeg_inj : ∀ {t}, t ∈ K.tets →
      ∀ {p₁ p₂ : ℕ × ℕ},
        p₁.1 < (A_of t).length → p₁.2 ≤ (B_of t).length →
        p₂.1 < (A_of t).length → p₂.2 ≤ (B_of t).length →
        ν_neg t p₁ = ν_neg t p₂ → p₁ = p₂ := by
    intro t ht ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hi1 hj1 hi2 hj2 heq
    obtain ⟨hAn, _, hBn, _, _, _, hAm, _, hBm, _, _⟩ := hAZB_spec t
    have hAi_inj := List.nodup_iff_injective_getElem.mp hAn
    have hBj_inj := List.nodup_iff_injective_getElem.mp hBn
    have hs1 := hNuNeg_spec ht hi1 hj1
    have hs2 := hNuNeg_spec ht hi2 hj2
    have hsupp_eq : suppRaw (ν_neg t (i₁, j₁)) = suppRaw (ν_neg t (i₂, j₂)) := congrArg suppRaw heq
    have ha1 := ((hAm _).mp (List.getElem_mem hi1)).2
    have ha2 := ((hAm _).mp (List.getElem_mem hi2)).2
    split_ifs at hs1 with hlt1 <;> split_ifs at hs2 with hlt2
    · obtain ⟨_, _, _, hsp1, _⟩ := hs1
      obtain ⟨_, _, _, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have hb1 := ((hBm _).mp (List.getElem_mem hlt1)).2
      have hb2 := ((hBm _).mp (List.getElem_mem hlt2)).2
      have hm1 : (A_of t)[i₁]'hi1 ∈ ({(A_of t)[i₂]'hi2, (B_of t)[j₂]'hlt2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      have hm2 : (B_of t)[j₁]'hlt1 ∈ ({(A_of t)[i₂]'hi2, (B_of t)[j₂]'hlt2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hei : i₁ = i₂ := by
        rcases hm1 with h | h
        · exact congrArg Fin.val (@hAi_inj ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ h)
        · exfalso; rw [h] at ha1; linarith
      have hej : j₁ = j₂ := by
        rcases hm2 with h | h
        · exfalso; rw [h] at hb1; linarith
        · exact congrArg Fin.val (@hBj_inj ⟨j₁, hlt1⟩ ⟨j₂, hlt2⟩ h)
      exact Prod.ext hei hej
    · obtain ⟨_, _, _, hsp1, _⟩ := hs1
      obtain ⟨_, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have hb1 := ((hBm _).mp (List.getElem_mem hlt1)).2
      have hm2 : (B_of t)[j₁]'hlt1 ∈ ({(A_of t)[i₂]'hi2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      rw [Finset.mem_singleton] at hm2; rw [hm2] at hb1; linarith
    · obtain ⟨_, hsp1, _⟩ := hs1
      obtain ⟨_, _, _, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have hb2 := ((hBm _).mp (List.getElem_mem hlt2)).2
      have hm2 : (B_of t)[j₂]'hlt2 ∈ ({(A_of t)[i₁]'hi1} : Finset (Fin K.n)) := by
        rw [hsupp_eq]; simp
      rw [Finset.mem_singleton] at hm2; rw [hm2] at hb2; linarith
    · obtain ⟨_, hsp1, _⟩ := hs1
      obtain ⟨_, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have hei : i₁ = i₂ := congrArg Fin.val (@hAi_inj ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ (Finset.singleton_injective hsupp_eq))
      exact Prod.ext hei (by omega)

  have hNuPos_inj : ∀ {t}, t ∈ K.tets →
      ∀ {p₁ p₂ : ℕ × ℕ},
        p₁.1 < (B_of t).length → p₁.2 ≤ (A_of t).length →
        p₂.1 < (B_of t).length → p₂.2 ≤ (A_of t).length →
        ν_pos t p₁ = ν_pos t p₂ → p₁ = p₂ := by
    intro t ht ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hj1 hi1 hj2 hi2 heq
    obtain ⟨hAn, _, hBn, _, _, _, hAm, _, hBm, _, _⟩ := hAZB_spec t
    have hAi_inj := List.nodup_iff_injective_getElem.mp hAn
    have hBj_inj := List.nodup_iff_injective_getElem.mp hBn
    have hs1 := hNuPos_spec ht hj1 hi1
    have hs2 := hNuPos_spec ht hj2 hi2
    have hsupp_eq : suppRaw (ν_pos t (j₁, i₁)) = suppRaw (ν_pos t (j₂, i₂)) := congrArg suppRaw heq
    have hb1 := ((hBm _).mp (List.getElem_mem hj1)).2
    have hb2 := ((hBm _).mp (List.getElem_mem hj2)).2
    split_ifs at hs1 with hlt1 <;> split_ifs at hs2 with hlt2
    · obtain ⟨_, _, _, hsp1, _⟩ := hs1
      obtain ⟨_, _, _, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have ha1 := ((hAm _).mp (List.getElem_mem hlt1)).2
      have ha2 := ((hAm _).mp (List.getElem_mem hlt2)).2
      have hm1 : (A_of t)[i₁]'hlt1 ∈ ({(A_of t)[i₂]'hlt2, (B_of t)[j₂]'hj2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      have hm2 : (B_of t)[j₁]'hj1 ∈ ({(A_of t)[i₂]'hlt2, (B_of t)[j₂]'hj2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hei : i₁ = i₂ := by
        rcases hm1 with h | h
        · exact congrArg Fin.val (@hAi_inj ⟨i₁, hlt1⟩ ⟨i₂, hlt2⟩ h)
        · exfalso; rw [h] at ha1; linarith
      have hej : j₁ = j₂ := by
        rcases hm2 with h | h
        · exfalso; rw [h] at hb1; linarith
        · exact congrArg Fin.val (@hBj_inj ⟨j₁, hj1⟩ ⟨j₂, hj2⟩ h)
      exact Prod.ext hej hei
    · obtain ⟨_, _, _, hsp1, _⟩ := hs1
      obtain ⟨_, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have ha1 := ((hAm _).mp (List.getElem_mem hlt1)).2
      have hm1 : (A_of t)[i₁]'hlt1 ∈ ({(B_of t)[j₂]'hj2} : Finset (Fin K.n)) := by
        rw [← hsupp_eq]; simp
      rw [Finset.mem_singleton] at hm1; rw [hm1] at ha1; linarith
    · obtain ⟨_, hsp1, _⟩ := hs1
      obtain ⟨_, _, _, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have ha2 := ((hAm _).mp (List.getElem_mem hlt2)).2
      have hm1 : (A_of t)[i₂]'hlt2 ∈ ({(B_of t)[j₁]'hj1} : Finset (Fin K.n)) := by
        rw [hsupp_eq]; simp
      rw [Finset.mem_singleton] at hm1; rw [hm1] at ha2; linarith
    · obtain ⟨_, hsp1, _⟩ := hs1
      obtain ⟨_, hsp2, _⟩ := hs2
      rw [hsp1, hsp2] at hsupp_eq
      have hej : j₁ = j₂ := congrArg Fin.val (@hBj_inj ⟨j₁, hj1⟩ ⟨j₂, hj2⟩ (Finset.singleton_injective hsupp_eq))
      exact Prod.ext hej (by omega)

  have hRawTetProps : ∀ {t}, t ∈ K.tets →
      rawEmitTets t ≠ [] ∧
      ((rawEmitTets t).map zhTetFinset).Nodup ∧
      ∀ q ∈ rawEmitTets t,
        (zhTetFinset q).card = 4 ∧
        (zhTetFinset q).biUnion suppRaw = zhTetFinset t ∧
        ((∀ z ∈ zhTetFinset q, pecsLinEval ℓ (vertCarr z) ≤ 0) ∨
         (∀ z ∈ zhTetFinset q, 0 ≤ pecsLinEval ℓ (vertCarr z))) := by
    intro t ht
    have hc4 := hCard4 t ht
    obtain ⟨_, hZn, _, _, _, _, hAm, hZm, hBm, hU_azb, hLenSum⟩ := hAZB_spec t
    have hLen4 := hLenSum hc4
    by_cases h0 : (A_of t).length = 0 ∨ (B_of t).length = 0
    · rw [hRawCase0 t h0]
      have hFinEq : zhTetFinset (O_idx t.1, O_idx t.2.1, O_idx t.2.2.1, O_idx t.2.2.2) =
          (zhTetFinset t).image O_idx := by
        ext z; simp [zhTetFinset]
      refine ⟨by simp, by simp, fun q hq => ?_⟩
      rw [List.mem_singleton] at hq; subst hq
      refine ⟨?_, ?_, ?_⟩
      · rw [hFinEq, Finset.card_image_of_injective _ hO_inj]; exact hc4
      · rw [hFinEq]; ext v
        simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and,
          hSupp_O, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, heq⟩ => heq ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
      · rcases h0 with hA0 | hB0
        · right; intro z hz
          rw [hFinEq, Finset.mem_image] at hz
          rcases hz with ⟨v, hv, rfl⟩
          rw [hCarr_eval_O]
          by_contra hlt; push_neg at hlt
          have hvA : v ∈ A_of t := (hAm v).mpr ⟨hv, hlt⟩
          have := List.length_pos_of_mem hvA; omega
        · left; intro z hz
          rw [hFinEq, Finset.mem_image] at hz
          rcases hz with ⟨v, hv, rfl⟩
          rw [hCarr_eval_O]
          by_contra hgt; push_neg at hgt
          have hvB : v ∈ B_of t := (hBm v).mpr ⟨hv, hgt⟩
          have := List.length_pos_of_mem hvB; omega
    · have hApos : 0 < (A_of t).length := by omega
      have hBpos : 0 < (B_of t).length := by omega
      rw [hRawCross t hApos hBpos]
      set m := (A_of t).length
      set k := (B_of t).length
      have hNegVerts : ∀ {L}, L ∈ gp (m - 1 + k) 0 0 (m - 1) k →
          let q := listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)
          zhTetFinset q = (L.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset ∧
          (zhTetFinset q).card = 4 ∧
          (zhTetFinset q).biUnion suppRaw = zhTetFinset t ∧
          (∀ z ∈ zhTetFinset q, pecsLinEval ℓ (vertCarr z) ≤ 0) ∧
          O_idx ((A_of t)[m - 1]'(by omega)) ∈ zhTetFinset q ∧
          (∀ p ∈ L, p.1 < m ∧ p.2 ≤ k) ∧
          (∀ z ∈ (L.map (ν_neg t)).toFinset, z ∉ ((Z_of t).map O_idx).toFinset) := by
        intro L hL q
        obtain ⟨hL_len, _⟩ := hgp_spec (m - 1 + k) 0 0 (m - 1) k rfl L hL
        have hBndL : ∀ p ∈ L, p.1 < m ∧ p.2 ≤ k := fun p hp => by
          have hb := hgp_mem_bounds rfl hL p hp; exact ⟨by omega, by omega⟩
        have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
          simp only [List.length_append, List.length_map]; omega
        have hq_fs : zhTetFinset q = (L.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset :=
          hListToTet4_finset _ hTotLen
        have hDisjLZ : ∀ x ∈ L.map (ν_neg t), ∀ y ∈ (Z_of t).map O_idx, x ≠ y := by
          intro x hx y hy heq
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hy with ⟨zv, hzv, rfl⟩
          have hbp := hBndL p hp
          have hsp := hNuNeg_spec ht hbp.1 hbp.2
          have hzv0 := ((hZm zv).mp hzv).2
          have ha_lt := ((hAm _).mp (List.getElem_mem hbp.1)).2
          have hseq := congrArg suppRaw heq
          rw [hSupp_O] at hseq
          split_ifs at hsp with hlt
          · obtain ⟨_, _, _, hsp', _⟩ := hsp
            rw [hsp'] at hseq
            have hm : (A_of t)[p.1]'hbp.1 ∈ ({zv} : Finset (Fin K.n)) := by rw [← hseq]; simp
            rw [Finset.mem_singleton] at hm; rw [hm] at ha_lt; linarith
          · obtain ⟨_, hsp', _⟩ := hsp
            rw [hsp'] at hseq
            have hm := Finset.singleton_injective hseq
            rw [hm] at ha_lt; linarith
        have hNodupTot : (L.map (ν_neg t) ++ (Z_of t).map O_idx).Nodup := by
          rw [List.nodup_append]
          refine ⟨List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq =>
              hNuNeg_inj ht (hBndL p₁ hp₁).1 (hBndL p₁ hp₁).2 (hBndL p₂ hp₂).1 (hBndL p₂ hp₂).2 heq)
            (hgp_nodup rfl hL), hZn.map hO_inj, hDisjLZ⟩
        have hCard4_q : (zhTetFinset q).card = 4 := by
          rw [hq_fs, List.toFinset_card_of_nodup hNodupTot, hTotLen]
        have hBiU : (zhTetFinset q).biUnion suppRaw = zhTetFinset t := by
          rw [hq_fs]
          apply Finset.Subset.antisymm
          · intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨z, hz, hvz⟩
            rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
            rcases hz with hzL | hzZ
            · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
              have hbp := hBndL p hp
              have hsp := hNuNeg_spec ht hbp.1 hbp.2
              split_ifs at hsp with hlt
              · obtain ⟨_, _, _, hsp', _⟩ := hsp
                rw [hsp'] at hvz
                rcases Finset.mem_insert.mp hvz with rfl | hvz'
                · exact ((hAm _).mp (List.getElem_mem hbp.1)).1
                · rw [Finset.mem_singleton.mp hvz']
                  exact ((hBm _).mp (List.getElem_mem hlt)).1
              · obtain ⟨_, hsp', _⟩ := hsp
                rw [hsp'] at hvz
                rw [Finset.mem_singleton.mp hvz]
                exact ((hAm _).mp (List.getElem_mem hbp.1)).1
            · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
              rw [hSupp_O, Finset.mem_singleton] at hvz
              rw [hvz]; exact ((hZm zv).mp hzv).1
          · intro v hv
            rw [← hU_azb] at hv
            obtain ⟨ihR, ihC⟩ := hgp_row_col (m - 1 + k) 0 0 (m - 1) k rfl L hL
            simp only [Finset.mem_union, List.mem_toFinset] at hv
            rcases hv with (hvA | hvZ) | hvB
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
              obtain ⟨p, hp, hp1⟩ := ihR i (Nat.zero_le _) (by omega)
              have hbp := hBndL p hp
              refine Finset.mem_biUnion.mpr ⟨ν_neg t p, ?_, ?_⟩
              · rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp)
              · have hsp := hNuNeg_spec ht hbp.1 hbp.2
                subst hp1
                split_ifs at hsp with hlt
                · rcases hsp with ⟨_, _, _, hsp', _⟩; rw [hsp']; simp
                · rw [hsp.2.1]; simp
            · refine Finset.mem_biUnion.mpr ⟨O_idx v, ?_, by rw [hSupp_O]; simp⟩
              rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
              exact Or.inr (List.mem_map_of_mem hvZ)
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
              obtain ⟨p, hp, hp2⟩ := ihC j (Nat.zero_le _) (by omega)
              have hbp := hBndL p hp
              refine Finset.mem_biUnion.mpr ⟨ν_neg t p, ?_, ?_⟩
              · rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp)
              · have hsp := hNuNeg_spec ht hbp.1 hbp.2
                subst hp2
                rw [dif_pos hj] at hsp
                rcases hsp with ⟨_, _, _, hsp', _⟩; rw [hsp']; simp
        have hEvalLe : ∀ z ∈ zhTetFinset q, pecsLinEval ℓ (vertCarr z) ≤ 0 := by
          intro z hz
          rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
          rcases hz with hzL | hzZ
          · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
            have hbp := hBndL p hp
            have hsp := hNuNeg_spec ht hbp.1 hbp.2
            split_ifs at hsp with hlt
            · rcases hsp with ⟨_, _, _, _, hsp'⟩; linarith [hsp']
            · linarith [hsp.2.2, ((hAm _).mp (List.getElem_mem hbp.1)).2]
          · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
            rw [hCarr_eval_O]; linarith [((hZm zv).mp hzv).2]
        have hLastMem : O_idx ((A_of t)[m - 1]'(by omega)) ∈ zhTetFinset q := by
          have hp_last : (m - 1, k) ∈ L := by
            simpa using hgp_last (n := m - 1 + k) (i₀ := 0) (j₀ := 0) (dx := m - 1) (dy := k) rfl hL
          have hsp := hNuNeg_spec ht (show m - 1 < m by omega) (le_rfl : k ≤ k)
          rw [dif_neg (Nat.lt_irrefl k)] at hsp
          rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, ← hsp.1]
          exact Or.inl (List.mem_map_of_mem hp_last)
        refine ⟨hq_fs, hCard4_q, hBiU, hEvalLe, hLastMem, hBndL, ?_⟩
        intro z hzL hzZ
        rw [List.mem_toFinset] at hzL hzZ
        exact hDisjLZ z hzL z hzZ rfl

      have hPosVerts : ∀ {L}, L ∈ gp (k - 1 + m) 0 0 (k - 1) m →
          let q := listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)
          zhTetFinset q = (L.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset ∧
          (zhTetFinset q).card = 4 ∧
          (zhTetFinset q).biUnion suppRaw = zhTetFinset t ∧
          (∀ z ∈ zhTetFinset q, 0 ≤ pecsLinEval ℓ (vertCarr z)) ∧
          (∀ p ∈ L, p.1 < k ∧ p.2 ≤ m) ∧
          (∀ z ∈ (L.map (ν_pos t)).toFinset, z ∉ ((Z_of t).map O_idx).toFinset) := by
        intro L hL q
        obtain ⟨hL_len, _⟩ := hgp_spec (k - 1 + m) 0 0 (k - 1) m rfl L hL
        have hBndL : ∀ p ∈ L, p.1 < k ∧ p.2 ≤ m := fun p hp => by
          have hb := hgp_mem_bounds rfl hL p hp; exact ⟨by omega, by omega⟩
        have hTotLen : (L.map (ν_pos t) ++ (Z_of t).map O_idx).length = 4 := by
          simp only [List.length_append, List.length_map]; omega
        have hq_fs : zhTetFinset q = (L.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset :=
          hListToTet4_finset _ hTotLen
        have hDisjLZ : ∀ x ∈ L.map (ν_pos t), ∀ y ∈ (Z_of t).map O_idx, x ≠ y := by
          intro x hx y hy heq
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hy with ⟨zv, hzv, rfl⟩
          have hbp := hBndL p hp
          have hsp := hNuPos_spec ht hbp.1 hbp.2
          have hzv0 := ((hZm zv).mp hzv).2
          have hb_gt := ((hBm _).mp (List.getElem_mem hbp.1)).2
          have hseq := congrArg suppRaw heq
          rw [hSupp_O] at hseq
          split_ifs at hsp with hlt
          · obtain ⟨_, _, _, hsp', _⟩ := hsp
            rw [hsp'] at hseq
            have hm : (B_of t)[p.1]'hbp.1 ∈ ({zv} : Finset (Fin K.n)) := by rw [← hseq]; simp
            rw [Finset.mem_singleton] at hm; rw [hm] at hb_gt; linarith
          · obtain ⟨_, hsp', _⟩ := hsp
            rw [hsp'] at hseq
            have hm := Finset.singleton_injective hseq
            rw [hm] at hb_gt; linarith
        have hNodupTot : (L.map (ν_pos t) ++ (Z_of t).map O_idx).Nodup := by
          rw [List.nodup_append]
          refine ⟨List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq =>
              hNuPos_inj ht (hBndL p₁ hp₁).1 (hBndL p₁ hp₁).2 (hBndL p₂ hp₂).1 (hBndL p₂ hp₂).2 heq)
            (hgp_nodup rfl hL), hZn.map hO_inj, hDisjLZ⟩
        have hCard4_q : (zhTetFinset q).card = 4 := by
          rw [hq_fs, List.toFinset_card_of_nodup hNodupTot, hTotLen]
        have hBiU : (zhTetFinset q).biUnion suppRaw = zhTetFinset t := by
          rw [hq_fs]
          apply Finset.Subset.antisymm
          · intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨z, hz, hvz⟩
            rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
            rcases hz with hzL | hzZ
            · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
              have hbp := hBndL p hp
              have hsp := hNuPos_spec ht hbp.1 hbp.2
              split_ifs at hsp with hlt
              · obtain ⟨_, _, _, hsp', _⟩ := hsp
                rw [hsp'] at hvz
                rcases Finset.mem_insert.mp hvz with rfl | hvz'
                · exact ((hAm _).mp (List.getElem_mem hlt)).1
                · rw [Finset.mem_singleton.mp hvz']
                  exact ((hBm _).mp (List.getElem_mem hbp.1)).1
              · obtain ⟨_, hsp', _⟩ := hsp
                rw [hsp'] at hvz
                rw [Finset.mem_singleton.mp hvz]
                exact ((hBm _).mp (List.getElem_mem hbp.1)).1
            · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
              rw [hSupp_O, Finset.mem_singleton] at hvz
              rw [hvz]; exact ((hZm zv).mp hzv).1
          · intro v hv
            rw [← hU_azb] at hv
            obtain ⟨ihR, ihC⟩ := hgp_row_col (k - 1 + m) 0 0 (k - 1) m rfl L hL
            simp only [Finset.mem_union, List.mem_toFinset] at hv
            rcases hv with (hvA | hvZ) | hvB
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
              obtain ⟨p, hp, hp2⟩ := ihC i (Nat.zero_le _) (by omega)
              have hbp := hBndL p hp
              refine Finset.mem_biUnion.mpr ⟨ν_pos t p, ?_, ?_⟩
              · rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp)
              · have hsp := hNuPos_spec ht hbp.1 hbp.2
                subst hp2
                rw [dif_pos hi] at hsp
                rcases hsp with ⟨_, _, _, hsp', _⟩; rw [hsp']; simp
            · refine Finset.mem_biUnion.mpr ⟨O_idx v, ?_, by rw [hSupp_O]; simp⟩
              rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
              exact Or.inr (List.mem_map_of_mem hvZ)
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
              obtain ⟨p, hp, hp1⟩ := ihR j (Nat.zero_le _) (by omega)
              have hbp := hBndL p hp
              refine Finset.mem_biUnion.mpr ⟨ν_pos t p, ?_, ?_⟩
              · rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp)
              · have hsp := hNuPos_spec ht hbp.1 hbp.2
                subst hp1
                split_ifs at hsp with hlt
                · rcases hsp with ⟨_, _, _, hsp', _⟩; rw [hsp']; simp
                · rw [hsp.2.1]; simp
        have hEvalGe : ∀ z ∈ zhTetFinset q, 0 ≤ pecsLinEval ℓ (vertCarr z) := by
          intro z hz
          rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
          rcases hz with hzL | hzZ
          · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
            have hbp := hBndL p hp
            have hsp := hNuPos_spec ht hbp.1 hbp.2
            split_ifs at hsp with hlt
            · rcases hsp with ⟨_, _, _, _, hsp'⟩; linarith [hsp']
            · linarith [hsp.2.2, ((hBm _).mp (List.getElem_mem hbp.1)).2]
          · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
            rw [hCarr_eval_O]; linarith [((hZm zv).mp hzv).2]
        refine ⟨hq_fs, hCard4_q, hBiU, hEvalGe, hBndL, ?_⟩
        intro z hzL hzZ
        rw [List.mem_toFinset] at hzL hzZ
        exact hDisjLZ z hzL z hzZ rfl

      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨L₀, hL₀, _⟩ := hgp_extend (m - 1 + k) 0 0 (m - 1) k rfl ∅
          (fun _ h => False.elim h) (fun _ h => False.elim h)
        intro hnil
        rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at hnil
        rw [hnil.1] at hL₀; cases hL₀
      · rw [List.map_append, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_map]
          have hBase := hgp_toFinset_nodup (m - 1 + k) 0 0 (m - 1) k rfl
          refine List.Nodup.map_on ?_ hBase.of_map
          intro L₁ hL₁ L₂ hL₂ heq
          obtain ⟨hfs1, _, _, _, _, hBnd1, hDisj1⟩ := hNegVerts hL₁
          obtain ⟨hfs2, _, _, _, _, hBnd2, hDisj2⟩ := hNegVerts hL₂
          simp only [Function.comp_apply] at heq
          rw [hfs1, hfs2] at heq
          have hToEq : L₁.toFinset = L₂.toFinset := by
            ext p
            simp only [List.mem_toFinset]
            constructor
            · intro hp1
              have hmem : ν_neg t p ∈ (L₁.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset := by
                rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp1)
              rw [heq, List.toFinset_append, Finset.mem_union] at hmem
              rcases hmem with hmL2 | hmZ
              · rw [List.mem_toFinset] at hmL2
                rcases List.mem_map.mp hmL2 with ⟨p₂, hp₂, heqp⟩
                have := hNuNeg_inj ht (hBnd2 p₂ hp₂).1 (hBnd2 p₂ hp₂).2
                  (hBnd1 p hp1).1 (hBnd1 p hp1).2 heqp
                rwa [← this]
              · exfalso
                exact hDisj1 (ν_neg t p) (List.mem_toFinset.mpr (List.mem_map_of_mem hp1)) hmZ
            · intro hp2
              have hmem : ν_neg t p ∈ (L₂.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset := by
                rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp2)
              rw [← heq, List.toFinset_append, Finset.mem_union] at hmem
              rcases hmem with hmL1 | hmZ
              · rw [List.mem_toFinset] at hmL1
                rcases List.mem_map.mp hmL1 with ⟨p₁, hp₁, heqp⟩
                have := hNuNeg_inj ht (hBnd1 p₁ hp₁).1 (hBnd1 p₁ hp₁).2
                  (hBnd2 p hp2).1 (hBnd2 p hp2).2 heqp
                rwa [← this]
              · exfalso
                exact hDisj2 (ν_neg t p) (List.mem_toFinset.mpr (List.mem_map_of_mem hp2)) hmZ
          exact List.inj_on_of_nodup_map hBase hL₁ hL₂ hToEq
        · rw [List.map_map]
          have hBase := hgp_toFinset_nodup (k - 1 + m) 0 0 (k - 1) m rfl
          refine List.Nodup.map_on ?_ hBase.of_map
          intro L₁ hL₁ L₂ hL₂ heq
          obtain ⟨hfs1, _, _, _, hBnd1, hDisj1⟩ := hPosVerts hL₁
          obtain ⟨hfs2, _, _, _, hBnd2, hDisj2⟩ := hPosVerts hL₂
          simp only [Function.comp_apply] at heq
          rw [hfs1, hfs2] at heq
          have hToEq : L₁.toFinset = L₂.toFinset := by
            ext p
            simp only [List.mem_toFinset]
            constructor
            · intro hp1
              have hmem : ν_pos t p ∈ (L₁.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset := by
                rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp1)
              rw [heq, List.toFinset_append, Finset.mem_union] at hmem
              rcases hmem with hmL2 | hmZ
              · rw [List.mem_toFinset] at hmL2
                rcases List.mem_map.mp hmL2 with ⟨p₂, hp₂, heqp⟩
                have := hNuPos_inj ht (hBnd2 p₂ hp₂).1 (hBnd2 p₂ hp₂).2
                  (hBnd1 p hp1).1 (hBnd1 p hp1).2 heqp
                rwa [← this]
              · exfalso
                exact hDisj1 (ν_pos t p) (List.mem_toFinset.mpr (List.mem_map_of_mem hp1)) hmZ
            · intro hp2
              have hmem : ν_pos t p ∈ (L₂.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset := by
                rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
                exact Or.inl (List.mem_map_of_mem hp2)
              rw [← heq, List.toFinset_append, Finset.mem_union] at hmem
              rcases hmem with hmL1 | hmZ
              · rw [List.mem_toFinset] at hmL1
                rcases List.mem_map.mp hmL1 with ⟨p₁, hp₁, heqp⟩
                have := hNuPos_inj ht (hBnd1 p₁ hp₁).1 (hBnd1 p₁ hp₁).2
                  (hBnd2 p hp2).1 (hBnd2 p hp2).2 heqp
                rwa [← this]
              · exfalso
                exact hDisj2 (ν_pos t p) (List.mem_toFinset.mpr (List.mem_map_of_mem hp2)) hmZ
          exact List.inj_on_of_nodup_map hBase hL₁ hL₂ hToEq
        · intro fs₁ hfs₁ fs₂ hfs₂ heq
          rcases List.mem_map.mp hfs₁ with ⟨q₁, hq₁, rfl⟩
          rcases List.mem_map.mp hq₁ with ⟨L₁, hL₁, rfl⟩
          rcases List.mem_map.mp hfs₂ with ⟨q₂, hq₂, rfl⟩
          rcases List.mem_map.mp hq₂ with ⟨L₂, hL₂, rfl⟩
          obtain ⟨_, _, _, _, hLast1, _, _⟩ := hNegVerts hL₁
          obtain ⟨_, _, _, hGe2, _, _⟩ := hPosVerts hL₂
          rw [heq] at hLast1
          have hge := hGe2 _ hLast1
          rw [hCarr_eval_O] at hge
          have hlt := ((hAm _).mp (List.getElem_mem (show m - 1 < m by omega))).2
          linarith
      · intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq1 | hq2
        · rcases List.mem_map.mp hq1 with ⟨L, hL, rfl⟩
          obtain ⟨_, hc4_q, hbi_q, hle_q, _, _, _⟩ := hNegVerts hL
          exact ⟨hc4_q, hbi_q, Or.inl hle_q⟩
        · rcases List.mem_map.mp hq2 with ⟨L, hL, rfl⟩
          obtain ⟨_, hc4_q, hbi_q, hge_q, _, _⟩ := hPosVerts hL
          exact ⟨hc4_q, hbi_q, Or.inr hge_q⟩

  let emitTets : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin N' × Fin N' × Fin N' × Fin N') :=
    fun t => (rawEmitTets t).map (orientTetFor t)

  let K' : ZHCombMan3 := { n := N', tets := K.tets.flatMap emitTets }

  have hEmitFinsetMap : ∀ t, (emitTets t).map zhTetFinset = (rawEmitTets t).map zhTetFinset := by
    intro t
    dsimp only [emitTets]
    rw [List.map_map]
    exact List.map_congr_left (fun q _ => hOrientFinset t q)

  have hNe_K' : K'.tets ≠ [] := by
    dsimp only [K']
    intro hnil
    rw [List.flatMap_eq_nil_iff] at hnil
    have hrem : emitTets t_base ≠ [] := by
      dsimp only [emitTets]
      rw [List.ne_nil_iff_length_pos, List.length_map, ← List.ne_nil_iff_length_pos]
      exact (hRawTetProps ht_base).1
    exact hrem (hnil t_base ht_base)

  have hNodup_K' : (K'.tets.map zhTetFinset).Nodup := by
    dsimp only [K']
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [hEmitFinsetMap t]; exact (hRawTetProps ht).2.1
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt fs hfs₁ hfs₂
      have ht₁ : K.tets[i₁]'hi₁ ∈ K.tets := List.getElem_mem hi₁
      have ht₂ : K.tets[i₂]'hi₂ ∈ K.tets := List.getElem_mem hi₂
      dsimp only at hfs₁ hfs₂
      rw [hEmitFinsetMap] at hfs₁ hfs₂
      rcases List.mem_map.mp hfs₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hfs₂ with ⟨q₂, hq₂, heq_fs⟩
      have hbi1 := ((hRawTetProps ht₁).2.2 q₁ hq₁).2.1
      have hbi2 := ((hRawTetProps ht₂).2.2 q₂ hq₂).2.1
      have ht_eq : zhTetFinset (K.tets[i₁]'hi₁) = zhTetFinset (K.tets[i₂]'hi₂) := by
        rw [← hbi1, ← hbi2, heq_fs]
      have hMapInj := List.nodup_iff_injective_getElem.mp hNodup
      have hi1m : i₁ < (K.tets.map zhTetFinset).length := by simp [hi₁]
      have hi2m : i₂ < (K.tets.map zhTetFinset).length := by simp [hi₂]
      have hIdxEq : (⟨i₁, hi1m⟩ : Fin (K.tets.map zhTetFinset).length) = ⟨i₂, hi2m⟩ := by
        apply hMapInj
        simpa using ht_eq
      have : i₁ = i₂ := Fin.val_eq_of_eq hIdxEq
      omega

  have hCard4_K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
    rcases List.mem_map.mp ht'_em with ⟨q, hq, rfl⟩
    rw [hOrientFinset]
    exact ((hRawTetProps ht).2.2 q hq).1

  have hVcov_K' : ∀ z : Fin K'.n, ∃ t' ∈ K'.tets, z ∈ zhTetFinset t' := by
    intro z
    change ∃ t' ∈ K.tets.flatMap emitTets, z ∈ zhTetFinset t'
    rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨ha, hb, t, ht, ha_t, hb_t⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
      obtain ⟨_, _, _, _, _, _, hAm, _, hBm, _, _⟩ := hAZB_spec t
      have ha_mem : (edgeOf r).1 ∈ A_of t := (hAm _).mpr ⟨ha_t, ha⟩
      have hb_mem : (edgeOf r).2 ∈ B_of t := (hBm _).mpr ⟨hb_t, hb⟩
      have hApos : 0 < (A_of t).length := List.length_pos_of_mem ha_mem
      have hBpos : 0 < (B_of t).length := List.length_pos_of_mem hb_mem
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ha_mem
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hb_mem
      obtain ⟨L, hL, hpL⟩ := hgp_extend ((A_of t).length - 1 + (B_of t).length) 0 0
        ((A_of t).length - 1) (B_of t).length rfl {(i, j)}
        (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
        (fun p hp q hq => by rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq]; omega)
      let q := listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)
      have hq_mem : q ∈ rawEmitTets t := by
        rw [hRawCross t hApos hBpos]
        exact List.mem_append_left _ (List.mem_map_of_mem hL)
      refine ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq_mem⟩, ?_⟩
      rw [hOrientFinset]
      obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
      have hLenSum := (hAZB_spec t).2.2.2.2.2.2.2.2.2.2 (hCard4 t ht)
      have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
        simp only [List.length_append, List.length_map]; omega
      rw [hListToTet4_finset _ hTotLen, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
      left
      have hsp := hNuNeg_spec ht hi (le_of_lt hj)
      rw [dif_pos hj] at hsp
      obtain ⟨r', hr'_eq, hnu_eq, _, _⟩ := hsp
      have hr_eq : r' = r := hEdgeInj (by rw [hr'_eq, hi_eq, hj_eq])
      rw [← hr_eq, ← hnu_eq]
      exact List.mem_map_of_mem (hpL (i, j) rfl)
    · obtain ⟨t, ht, hv_t⟩ := hVcov v
      obtain ⟨_, _, _, _, _, _, hAm, hZm, hBm, _, hLenSum⟩ := hAZB_spec t
      have hLen4 := hLenSum (hCard4 t ht)
      by_cases h0 : (A_of t).length = 0 ∨ (B_of t).length = 0
      · let q := (O_idx t.1, O_idx t.2.1, O_idx t.2.2.1, O_idx t.2.2.2)
        have hq_mem : q ∈ rawEmitTets t := by rw [hRawCase0 t h0]; simp [q]
        refine ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq_mem⟩, ?_⟩
        rw [hOrientFinset]
        dsimp only [q, zhTetFinset]
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t ⊢
        rcases hv_t with rfl | rfl | rfl | rfl <;> simp
      · have hApos : 0 < (A_of t).length := by omega
        have hBpos : 0 < (B_of t).length := by omega
        rcases lt_trichotomy (ℓ v) 0 with hlt | heq | hgt
        · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ((hAm v).mpr ⟨hv_t, hlt⟩)
          obtain ⟨L, hL, hpL⟩ := hgp_extend ((A_of t).length - 1 + (B_of t).length) 0 0
            ((A_of t).length - 1) (B_of t).length rfl {(i, (B_of t).length)}
            (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
            (fun p hp q hq => by rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq]; omega)
          let q := listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)
          have hq_mem : q ∈ rawEmitTets t := by
            rw [hRawCross t hApos hBpos]; exact List.mem_append_left _ (List.mem_map_of_mem hL)
          refine ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq_mem⟩, ?_⟩
          rw [hOrientFinset]
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          rw [hListToTet4_finset _ hTotLen, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
          left
          have hsp := hNuNeg_spec ht hi (le_rfl : (B_of t).length ≤ (B_of t).length)
          rw [dif_neg (Nat.lt_irrefl _)] at hsp
          rw [← hi_eq, ← hsp.1]
          exact List.mem_map_of_mem (hpL _ rfl)
        · have hvZ : v ∈ Z_of t := (hZm v).mpr ⟨hv_t, heq⟩
          obtain ⟨L, hL, _⟩ := hgp_extend ((A_of t).length - 1 + (B_of t).length) 0 0
            ((A_of t).length - 1) (B_of t).length rfl ∅
            (fun _ h => False.elim h) (fun _ h => False.elim h)
          let q := listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)
          have hq_mem : q ∈ rawEmitTets t := by
            rw [hRawCross t hApos hBpos]; exact List.mem_append_left _ (List.mem_map_of_mem hL)
          refine ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq_mem⟩, ?_⟩
          rw [hOrientFinset]
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          rw [hListToTet4_finset _ hTotLen, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.mem_toFinset]
          exact Or.inr (List.mem_map_of_mem hvZ)
        · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((hBm v).mpr ⟨hv_t, hgt⟩)
          obtain ⟨L, hL, hpL⟩ := hgp_extend ((B_of t).length - 1 + (A_of t).length) 0 0
            ((B_of t).length - 1) (A_of t).length rfl {(j, (A_of t).length)}
            (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
            (fun p hp q hq => by rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq]; omega)
          let q := listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)
          have hq_mem : q ∈ rawEmitTets t := by
            rw [hRawCross t hApos hBpos]; exact List.mem_append_right _ (List.mem_map_of_mem hL)
          refine ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq_mem⟩, ?_⟩
          rw [hOrientFinset]
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_pos t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          rw [hListToTet4_finset _ hTotLen, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
          left
          have hsp := hNuPos_spec ht hj (le_rfl : (A_of t).length ≤ (A_of t).length)
          rw [dif_neg (Nat.lt_irrefl _)] at hsp
          rw [← hj_eq, ← hsp.1]
          exact List.mem_map_of_mem (hpL _ rfl)

  
  let p_wt : Fin K.n → ℝ := fun x => max 0 (-ℓ x)
  let q_wt : Fin K.n → ℝ := fun y => max 0 (ℓ y)
  let P_lt : (Fin K.n → ℝ) → Fin K.n → ℝ :=
    fun w a => ∑ x ∈ Finset.univ.filter (· < a), w x * p_wt x
  let P_le : (Fin K.n → ℝ) → Fin K.n → ℝ := fun w a => P_lt w a + w a * p_wt a
  let Q_lt : (Fin K.n → ℝ) → Fin K.n → ℝ :=
    fun w b => ∑ y ∈ Finset.univ.filter (· < b), w y * q_wt y
  let Q_le : (Fin K.n → ℝ) → Fin K.n → ℝ := fun w b => Q_lt w b + w b * q_wt b
  let S_neg : (Fin K.n → ℝ) → ℝ := fun w => ∑ x : Fin K.n, w x * p_wt x
  let S_pos : (Fin K.n → ℝ) → ℝ := fun w => ∑ y : Fin K.n, w y * q_wt y

  obtain ⟨σ_inv, hσ_C, hσ_O⟩ :
      ∃ σ_inv : (Fin K.n → ℝ) → (Fin N' → ℝ),
        (∀ (w : Fin K.n → ℝ) (r : Fin R),
          σ_inv w (C_idx r) =
            (((-ℓ (edgeOf r).1) + ℓ (edgeOf r).2) / ((-ℓ (edgeOf r).1) * ℓ (edgeOf r).2)) *
              max 0 (min (P_le w (edgeOf r).1) (Q_le w (edgeOf r).2) -
                     max (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2))) ∧
        (∀ (w : Fin K.n → ℝ) (v : Fin K.n),
          σ_inv w (O_idx v) =
            if ℓ v < 0 then (-ℓ v)⁻¹ * max 0 (P_le w v - max (P_lt w v) (S_pos w))
            else if 0 < ℓ v then (ℓ v)⁻¹ * max 0 (Q_le w v - max (Q_lt w v) (S_neg w))
            else w v) := by
    let sfn : (Fin K.n → ℝ) → (Fin N' → ℝ) := fun w z =>
      @dite _ (∃ r : Fin R, z = C_idx r) (Classical.propDecidable _)
        (fun h =>
          let r := Classical.choose h
          (((-ℓ (edgeOf r).1) + ℓ (edgeOf r).2) / ((-ℓ (edgeOf r).1) * ℓ (edgeOf r).2)) *
            max 0 (min (P_le w (edgeOf r).1) (Q_le w (edgeOf r).2) -
                   max (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2)))
        (fun h =>
          have hv : ∃ v : Fin K.n, z = O_idx v := by
            rcases hVertCases z with hc | ho
            · exact absurd hc h
            · exact ho
          let v := Classical.choose hv
          if ℓ v < 0 then (-ℓ v)⁻¹ * max 0 (P_le w v - max (P_lt w v) (S_pos w))
          else if 0 < ℓ v then (ℓ v)⁻¹ * max 0 (Q_le w v - max (Q_lt w v) (S_neg w))
          else w v)
    refine ⟨sfn, fun w r => ?_, fun w v => ?_⟩
    · have hex : ∃ r' : Fin R, C_idx r = C_idx r' := ⟨r, rfl⟩
      dsimp only [sfn]
      rw [dif_pos hex]
      have hr : Classical.choose hex = r := hC_inj (Classical.choose_spec hex).symm
      rw [hr]
    · have hno : ¬ ∃ r : Fin R, O_idx v = C_idx r := by
        rintro ⟨r, heq⟩; exact hCO_ne r v heq.symm
      dsimp only [sfn]
      rw [dif_neg hno]
      have hv_ex : ∃ v' : Fin K.n, O_idx v = O_idx v' := ⟨v, rfl⟩
      have hv_eq : Classical.choose hv_ex = v := hO_inj (Classical.choose_spec hv_ex).symm
      rw [hv_eq]

  have hσ_nn : ∀ {w : Fin K.n → ℝ}, (∀ i, 0 ≤ w i) → ∀ z : Fin N', 0 ≤ σ_inv w z := by
    intro w hw z
    rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
    · rw [hσ_C]
      obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
      have h1 : 0 < (-ℓ (edgeOf r).1) + ℓ (edgeOf r).2 := by linarith
      have h2 : 0 < (-ℓ (edgeOf r).1) * ℓ (edgeOf r).2 := mul_pos (by linarith) hb
      exact mul_nonneg (le_of_lt (div_pos h1 h2)) (le_max_left _ _)
    · rw [hσ_O]
      split_ifs with hlt hgt
      · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (le_max_left _ _)
      · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (le_max_left _ _)
      · exact hw v

  have hσ_zero_C : ∀ {w : Fin K.n → ℝ} (r : Fin R),
      (w (edgeOf r).1 = 0 ∨ w (edgeOf r).2 = 0) → σ_inv w (C_idx r) = 0 := by
    intro w r h0
    rw [hσ_C]
    rcases h0 with ha0 | hb0
    · have hPe : P_le w (edgeOf r).1 = P_lt w (edgeOf r).1 := by
        dsimp only [P_le]; rw [ha0, zero_mul, add_zero]
      have hle : min (P_le w (edgeOf r).1) (Q_le w (edgeOf r).2) -
          max (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2) ≤ 0 := by
        rw [hPe]
        linarith [min_le_left (P_lt w (edgeOf r).1) (Q_le w (edgeOf r).2),
          le_max_left (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2)]
      rw [max_eq_left hle, mul_zero]
    · have hQe : Q_le w (edgeOf r).2 = Q_lt w (edgeOf r).2 := by
        dsimp only [Q_le]; rw [hb0, zero_mul, add_zero]
      have hle : min (P_le w (edgeOf r).1) (Q_le w (edgeOf r).2) -
          max (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2) ≤ 0 := by
        rw [hQe]
        linarith [min_le_right (P_le w (edgeOf r).1) (Q_lt w (edgeOf r).2),
          le_max_right (P_lt w (edgeOf r).1) (Q_lt w (edgeOf r).2)]
      rw [max_eq_left hle, mul_zero]

  have hσ_zero_O : ∀ {w : Fin K.n → ℝ} (v : Fin K.n),
      w v = 0 → σ_inv w (O_idx v) = 0 := by
    intro w v hwv
    rw [hσ_O]
    split_ifs with hlt hgt
    · have hPe : P_le w v = P_lt w v := by dsimp only [P_le]; rw [hwv, zero_mul, add_zero]
      rw [hPe, max_eq_left (by linarith [le_max_left (P_lt w v) (S_pos w)]), mul_zero]
    · have hQe : Q_le w v = Q_lt w v := by dsimp only [Q_le]; rw [hwv, zero_mul, add_zero]
      rw [hQe, max_eq_left (by linarith [le_max_left (Q_lt w v) (S_neg w)]), mul_zero]
    · exact hwv

  have hSortedSumEq : ∀ (wt : Fin K.n → ℝ) (s : Finset (Fin K.n)) (L_v : List (Fin K.n))
      (w : Fin K.n → ℝ),
      (∀ i ∉ s, w i = 0) →
      (∀ i, 0 ≤ wt i) →
      List.Pairwise (· < ·) L_v →
      (∀ v, v ∈ L_v ↔ v ∈ s ∧ 0 < wt v) →
      let fIdx : Fin L_v.length → Fin K.n := fun idx => L_v[idx.val]'idx.isLt
      Function.Injective fIdx ∧
      (∑ x : Fin K.n, w x * wt x = ∑ idx : Fin L_v.length, w (fIdx idx) * wt (fIdx idx)) ∧
      (∀ idx : Fin L_v.length,
        ∑ x ∈ Finset.univ.filter (· < fIdx idx), w x * wt x =
        ∑ idx' ∈ Finset.univ.filter (fun idx' : Fin L_v.length => idx'.val < idx.val),
          w (fIdx idx') * wt (fIdx idx')) := by
    intro wt s L_v w hwOut hwtNN hPair hMem fIdx
    have hMono : ∀ i₁ i₂ : Fin L_v.length, i₁.val < i₂.val → fIdx i₁ < fIdx i₂ :=
      fun i₁ i₂ hlt => (List.pairwise_iff_getElem.mp hPair) i₁.val i₂.val i₁.isLt i₂.isLt hlt
    have hInj : Function.Injective fIdx := by
      intro i₁ i₂ heq
      rcases lt_trichotomy i₁.val i₂.val with h | h | h
      · exact absurd heq (ne_of_lt (hMono i₁ i₂ h))
      · exact Fin.ext h
      · exact absurd heq (ne_of_gt (hMono i₂ i₁ h))
    have hZeroOut : ∀ x : Fin K.n, x ∉ (Finset.univ : Finset (Fin L_v.length)).image fIdx →
        w x * wt x = 0 := by
      intro x hx
      by_cases hxs : x ∈ s
      · by_cases hwtx : 0 < wt x
        · exfalso; apply hx
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ((hMem x).mpr ⟨hxs, hwtx⟩)
          exact Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, heq⟩
        · have hwt0 : wt x = 0 := le_antisymm (le_of_not_gt hwtx) (hwtNN x)
          rw [hwt0, mul_zero]
      · rw [hwOut x hxs, zero_mul]
    refine ⟨hInj, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin L_v.length)).image fIdx))
        (fun x _ hx => hZeroOut x hx), Finset.sum_image (fun a _ b _ h => hInj h)]
    · intro idx
      let S_lt := (Finset.univ.filter (fun idx' : Fin L_v.length => idx'.val < idx.val)).image fIdx
      have hSub : S_lt ⊆ Finset.univ.filter (· < fIdx idx) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx', hidx', rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx' ⊢
        exact hMono idx' idx hidx'
      rw [← Finset.sum_subset hSub, Finset.sum_image (fun a _ b _ h => hInj h)]
      intro x hx hnx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases himg : x ∈ (Finset.univ : Finset (Fin L_v.length)).image fIdx
      · rcases Finset.mem_image.mp himg with ⟨idx', _, rfl⟩
        exfalso; apply hnx
        refine Finset.mem_image.mpr ⟨idx', ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have : idx' = idx := Fin.ext heq.symm
          subst this; exact lt_irrefl _ hx
        · exact lt_asymm hx (hMono idx idx' hgt)
      · exact hZeroOut x himg

  
  have hTetBij : ∀ {t}, t ∈ K.tets →
      (∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
        (∃ q ∈ rawEmitTets t, σ_inv w ∈ zhSimplexCarrier N' (zhTetFinset q)) ∧
        π₁ (σ_inv w) = w) ∧
      (∀ q ∈ rawEmitTets t, ∀ w' ∈ zhSimplexCarrier N' (zhTetFinset q),
        σ_inv (π₁ w') = w') := by
    intro t ht
    have hc4 := hCard4 t ht
    obtain ⟨hAn, hZn, hBn, hAp, _, hBp, hAm, hZm, hBm, hU_azb, hLenSum⟩ := hAZB_spec t
    have hLen4 := hLenSum hc4
    by_cases h0 : (A_of t).length = 0 ∨ (B_of t).length = 0
    · let q₀ := (O_idx t.1, O_idx t.2.1, O_idx t.2.2.1, O_idx t.2.2.2)
      have hFinEq : zhTetFinset q₀ = (zhTetFinset t).image O_idx := by
        ext z; simp [q₀, zhTetFinset]
      have hCase0Eval : ∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
          (∀ r : Fin R, σ_inv w (C_idx r) = 0) ∧
          (∀ v : Fin K.n, σ_inv w (O_idx v) = w v) ∧
          π₁ (σ_inv w) = w := by
        intro w hw
        have hCR0 : ∀ r : Fin R, σ_inv w (C_idx r) = 0 := by
          intro r
          obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
          apply hσ_zero_C
          rcases h0 with hA0 | hB0
          · left; apply hw.2.2; intro hmem
            have := List.length_pos_of_mem ((hAm _).mpr ⟨hmem, ha⟩); omega
          · right; apply hw.2.2; intro hmem
            have := List.length_pos_of_mem ((hBm _).mpr ⟨hmem, hb⟩); omega
        have hOV : ∀ v : Fin K.n, σ_inv w (O_idx v) = w v := by
          intro v
          by_cases hvt : v ∈ zhTetFinset t
          · rcases h0 with hA0 | hB0
            · have hSneg0 : S_neg w = 0 := by
                dsimp only [S_neg]
                refine Finset.sum_eq_zero (fun x _ => ?_)
                by_cases hxt : x ∈ zhTetFinset t
                · have hx_ge : 0 ≤ ℓ x := by
                    by_contra hlt; push_neg at hlt
                    have := List.length_pos_of_mem ((hAm x).mpr ⟨hxt, hlt⟩); omega
                  have hp0 : p_wt x = 0 := max_eq_left (by linarith)
                  rw [hp0, mul_zero]
                · rw [hw.2.2 x hxt, zero_mul]
              have hv_ge : 0 ≤ ℓ v := by
                by_contra hlt; push_neg at hlt
                have := List.length_pos_of_mem ((hAm v).mpr ⟨hvt, hlt⟩); omega
              rw [hσ_O, if_neg (not_lt_of_ge hv_ge)]
              split_ifs with hv_pos
              · have hQlt_nn : 0 ≤ Q_lt w v :=
                  Finset.sum_nonneg (fun y _ => mul_nonneg (hw.1 y) (le_max_left _ _))
                have hmx : max (Q_lt w v) (S_neg w) = Q_lt w v := by rw [hSneg0]; exact max_eq_left hQlt_nn
                have hdiff : Q_le w v - Q_lt w v = w v * ℓ v := by
                  dsimp only [Q_le, q_wt]; rw [max_eq_right (le_of_lt hv_pos)]; ring
                rw [hmx, hdiff, max_eq_right (mul_nonneg (hw.1 v) (le_of_lt hv_pos))]
                field_simp [ne_of_gt hv_pos]
              · rfl
            · have hSpos0 : S_pos w = 0 := by
                dsimp only [S_pos]
                refine Finset.sum_eq_zero (fun y _ => ?_)
                by_cases hyt : y ∈ zhTetFinset t
                · have hy_le : ℓ y ≤ 0 := by
                    by_contra hgt; push_neg at hgt
                    have := List.length_pos_of_mem ((hBm y).mpr ⟨hyt, hgt⟩); omega
                  have hq0 : q_wt y = 0 := max_eq_left hy_le
                  rw [hq0, mul_zero]
                · rw [hw.2.2 y hyt, zero_mul]
              have hv_le : ℓ v ≤ 0 := by
                by_contra hgt; push_neg at hgt
                have := List.length_pos_of_mem ((hBm v).mpr ⟨hvt, hgt⟩); omega
              rw [hσ_O]
              split_ifs with hv_neg hv_pos
              · have hPlt_nn : 0 ≤ P_lt w v :=
                  Finset.sum_nonneg (fun x _ => mul_nonneg (hw.1 x) (le_max_left _ _))
                have hmx : max (P_lt w v) (S_pos w) = P_lt w v := by rw [hSpos0]; exact max_eq_left hPlt_nn
                have hdiff : P_le w v - P_lt w v = w v * (-ℓ v) := by
                  dsimp only [P_le, p_wt]; rw [max_eq_right (by linarith)]; ring
                rw [hmx, hdiff, max_eq_right (mul_nonneg (hw.1 v) (by linarith))]
                have hne : -ℓ v ≠ 0 := by linarith
                rw [mul_comm (w v), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
              · exfalso; linarith
              · rfl
          · rw [hσ_zero_O v (hw.2.2 v hvt), hw.2.2 v hvt]
        refine ⟨hCR0, hOV, ?_⟩
        ext i
        rw [hπ₁_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hSubO : ∑ z : Fin N', σ_inv w z * vertCarr z i =
            ∑ z ∈ Finset.univ.image O_idx, σ_inv w z * vertCarr z i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
          rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
          · rw [hCR0 r, zero_mul]
          · exfalso; exact hz (Finset.mem_image_of_mem O_idx (Finset.mem_univ v))
        rw [hSubO, Finset.sum_image (fun a _ b _ h => hO_inj h)]
        simp_rw [hOV, hCarr_O]
        rw [Finset.sum_eq_single i (fun v _ hvi => by rw [Pi.single_eq_of_ne hvi.symm, mul_zero])
          (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, mul_one]
      rw [hRawCase0 t h0]
      refine ⟨fun w hw => ?_, fun q hq w' hw' => ?_⟩
      · obtain ⟨hCR0, hOV, hπw⟩ := hCase0Eval w hw
        refine ⟨⟨q₀, by simp [q₀], ?_⟩, hπw⟩
        refine ⟨hσ_nn hw.1, ?_, fun z hz => ?_⟩
        · rw [← hπ₁_sum_coords, hπw, hw.2.1]
        · rw [hFinEq] at hz
          rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
          · exact hCR0 r
          · have hvn : v ∉ zhTetFinset t := fun hv => hz (Finset.mem_image_of_mem O_idx hv)
            rw [hOV v, hw.2.2 v hvn]
      · rw [List.mem_singleton] at hq; subst hq
        have hw_mem : π₁ w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          have hbi := ((hRawTetProps ht).2.2 q₀ (by rw [hRawCase0 t h0]; simp [q₀])).2.1
          exact hπ₁_simplex_sub (le_of_eq hbi) ⟨w', hw', rfl⟩
        obtain ⟨hCR0, hOV, _⟩ := hCase0Eval (π₁ w') hw_mem
        ext z
        rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
        · rw [hCR0 r]
          symm; apply hw'.2.2
          rw [hFinEq]; intro hm
          rcases Finset.mem_image.mp hm with ⟨v, _, heq⟩
          exact hCO_ne r v heq.symm
        · rw [hOV v, hπ₁_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hSubO : ∑ z' : Fin N', w' z' * vertCarr z' v =
              ∑ z' ∈ (zhTetFinset t).image O_idx, w' z' * vertCarr z' v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) (fun z' _ hz' => ?_)
            rw [← hFinEq] at hz'
            rw [hw'.2.2 z' hz', zero_mul]
          rw [hSubO, Finset.sum_image (fun a _ b _ h => hO_inj h)]
          simp_rw [hCarr_O]
          by_cases hvt : v ∈ zhTetFinset t
          · rw [Finset.sum_eq_single v (fun u _ huv => by rw [Pi.single_eq_of_ne huv.symm, mul_zero])
              (fun h => absurd hvt h), Pi.single_eq_same, mul_one]
          · rw [Finset.sum_eq_zero (fun u hu => by
              have hne : v ≠ u := fun heq => hvt (heq ▸ hu)
              rw [Pi.single_eq_of_ne hne, mul_zero])]
            symm; apply hw'.2.2
            rw [hFinEq]; intro hm
            rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
            exact hvt (hO_inj heq ▸ hu)

    · 
      have hApos : 0 < (A_of t).length := by omega
      have hBpos : 0 < (B_of t).length := by omega
      set m := (A_of t).length
      set k := (B_of t).length
      let aOf : Fin m → Fin K.n := fun i => (A_of t)[i.val]'i.isLt
      let bOf : Fin k → Fin K.n := fun j => (B_of t)[j.val]'j.isLt
      let κ : Fin m → Fin k → ℝ := fun i j =>
        ((-ℓ (aOf i)) * ℓ (bOf j)) / ((-ℓ (aOf i)) + ℓ (bOf j))

      have ha_lt0 : ∀ i : Fin m, ℓ (aOf i) < 0 :=
        fun i => ((hAm _).mp (List.getElem_mem i.isLt)).2
      have hb_gt0 : ∀ j : Fin k, 0 < ℓ (bOf j) :=
        fun j => ((hBm _).mp (List.getElem_mem j.isLt)).2
      have ha_mem_t : ∀ i : Fin m, aOf i ∈ zhTetFinset t :=
        fun i => ((hAm _).mp (List.getElem_mem i.isLt)).1
      have hb_mem_t : ∀ j : Fin k, bOf j ∈ zhTetFinset t :=
        fun j => ((hBm _).mp (List.getElem_mem j.isLt)).1
      have hκ_pos : ∀ (i : Fin m) (j : Fin k), 0 < κ i j := by
        intro i j; dsimp only [κ]
        exact div_pos (mul_pos (by linarith [ha_lt0 i]) (hb_gt0 j))
          (by linarith [ha_lt0 i, hb_gt0 j])

      have hCutPair_ij : ∀ (i : Fin m) (j : Fin k),
          ∃ r : Fin R, edgeOf r = (aOf i, bOf j) ∧ cutV (aOf i) (bOf j) = C_idx r := by
        intro i j
        exact hCutV_spec _ _ ((hIsCutPair_iff _).mpr
          ⟨ha_lt0 i, hb_gt0 j, t, ht, ha_mem_t i, hb_mem_t j⟩)

      have haOf_inj : Function.Injective aOf := List.nodup_iff_injective_getElem.mp hAn
      have hbOf_inj : Function.Injective bOf := List.nodup_iff_injective_getElem.mp hBn

      have hCutIJ_inj : Function.Injective (fun p : Fin m × Fin k => cutV (aOf p.1) (bOf p.2)) := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
        dsimp only at heq
        obtain ⟨r₁, hr₁_eq, hcv₁⟩ := hCutPair_ij i₁ j₁
        obtain ⟨r₂, hr₂_eq, hcv₂⟩ := hCutPair_ij i₂ j₂
        rw [hcv₁, hcv₂] at heq
        have hr : r₁ = r₂ := hC_inj heq
        subst hr
        rw [hr₁_eq] at hr₂_eq
        exact Prod.ext (haOf_inj (Prod.mk.inj hr₂_eq).1)
          (hbOf_inj (Prod.mk.inj hr₂_eq).2)

      let C_act : Finset (Fin N') :=
        (Finset.univ : Finset (Fin m × Fin k)).image (fun p => cutV (aOf p.1) (bOf p.2))
      let O_act : Finset (Fin N') := (zhTetFinset t).image O_idx
      let V_act : Finset (Fin N') := C_act ∪ O_act

      have hDisj_CO_act : Disjoint C_act O_act := by
        rw [Finset.disjoint_left]
        intro z hzC hzO
        rcases Finset.mem_image.mp hzC with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hzO with ⟨v, _, heq⟩
        obtain ⟨r, _, hcv⟩ := hCutPair_ij p.1 p.2
        rw [hcv] at heq
        exact hCO_ne r v heq.symm

      have hVact_eqs : ∀ w' : Fin N' → ℝ,
          (∀ z ∉ V_act, w' z = 0) →
          (∀ i : Fin m, ((π₁ w') (aOf i)) * (-ℓ (aOf i)) =
            (∑ j : Fin k, w' (cutV (aOf i) (bOf j)) * κ i j) +
              w' (O_idx (aOf i)) * (-ℓ (aOf i))) ∧
          (∀ j : Fin k, ((π₁ w') (bOf j)) * ℓ (bOf j) =
            (∑ i : Fin m, w' (cutV (aOf i) (bOf j)) * κ i j) +
              w' (O_idx (bOf j)) * ℓ (bOf j)) ∧
          (∀ zv ∈ Z_of t, (π₁ w') zv = w' (O_idx zv)) ∧
          (∀ v ∉ zhTetFinset t, (π₁ w') v = 0) := by
        intro w' hw'Out
        have hπ_split : ∀ v : Fin K.n,
            (π₁ w') v =
              (∑ i : Fin m, ∑ j : Fin k, w' (cutV (aOf i) (bOf j)) * vertCarr (cutV (aOf i) (bOf j)) v) +
              (∑ u ∈ zhTetFinset t, w' (O_idx u) * vertCarr (O_idx u) v) := by
          intro v
          rw [hπ₁_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ V_act) (fun z _ hz => by rw [hw'Out z hz, zero_mul]),
            Finset.sum_union hDisj_CO_act,
            Finset.sum_image (fun p₁ _ p₂ _ h => hCutIJ_inj h),
            Finset.sum_image (fun u₁ _ u₂ _ h => hO_inj h),
            Fintype.sum_prod_type]
        refine ⟨fun i₀ => ?_, fun j₀ => ?_, fun zv hzv => ?_, fun v hvn => ?_⟩
        · rw [hπ_split (aOf i₀)]
          have hO_part : ∑ u ∈ zhTetFinset t, w' (O_idx u) * vertCarr (O_idx u) (aOf i₀) =
              w' (O_idx (aOf i₀)) := by
            simp_rw [hCarr_O]
            rw [Finset.sum_eq_single (aOf i₀)
              (fun u _ hu => by rw [Pi.single_eq_of_ne hu.symm, mul_zero])
              (fun h => absurd (ha_mem_t i₀) h), Pi.single_eq_same, mul_one]
          have hC_part : ∑ i : Fin m, ∑ j : Fin k,
              w' (cutV (aOf i) (bOf j)) * vertCarr (cutV (aOf i) (bOf j)) (aOf i₀) =
              ∑ j : Fin k, w' (cutV (aOf i₀) (bOf j)) *
                (ℓ (bOf j) / (ℓ (bOf j) - ℓ (aOf i₀))) := by
            rw [Finset.sum_eq_single i₀]
            · refine Finset.sum_congr rfl (fun j _ => ?_)
              obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i₀ j
              have hne_ab : aOf i₀ ≠ bOf j := fun h => by
                have h1 := ha_lt0 i₀; have h2 := hb_gt0 j; rw [h] at h1; linarith
              rw [hcv, hCarr_C, hr_eq]
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_ab]
            · intro i _ hii₀
              refine Finset.sum_eq_zero (fun j _ => ?_)
              obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j
              have hne1 : aOf i₀ ≠ aOf i := fun h => hii₀ (haOf_inj h).symm
              have hne2 : aOf i₀ ≠ bOf j := fun h => by
                have h1 := ha_lt0 i₀; have h2 := hb_gt0 j; rw [h] at h1; linarith
              rw [hcv, hCarr_C, hr_eq]
              simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hO_part, hC_part, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          dsimp only [κ]
          have hne : ℓ (bOf j) - ℓ (aOf i₀) ≠ 0 := by linarith [ha_lt0 i₀, hb_gt0 j]
          have hne2 : -ℓ (aOf i₀) + ℓ (bOf j) ≠ 0 := by linarith [ha_lt0 i₀, hb_gt0 j]
          field_simp [hne, hne2]; ring
        · rw [hπ_split (bOf j₀)]
          have hO_part : ∑ u ∈ zhTetFinset t, w' (O_idx u) * vertCarr (O_idx u) (bOf j₀) =
              w' (O_idx (bOf j₀)) := by
            simp_rw [hCarr_O]
            rw [Finset.sum_eq_single (bOf j₀)
              (fun u _ hu => by rw [Pi.single_eq_of_ne hu.symm, mul_zero])
              (fun h => absurd (hb_mem_t j₀) h), Pi.single_eq_same, mul_one]
          have hC_part : ∑ i : Fin m, ∑ j : Fin k,
              w' (cutV (aOf i) (bOf j)) * vertCarr (cutV (aOf i) (bOf j)) (bOf j₀) =
              ∑ i : Fin m, w' (cutV (aOf i) (bOf j₀)) *
                ((-ℓ (aOf i)) / (ℓ (bOf j₀) - ℓ (aOf i))) := by
            rw [Finset.sum_comm, Finset.sum_eq_single j₀]
            · refine Finset.sum_congr rfl (fun i _ => ?_)
              obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j₀
              have hne_ba : bOf j₀ ≠ aOf i := fun h => by
                have h1 := ha_lt0 i; have h2 := hb_gt0 j₀; rw [← h] at h1; linarith
              rw [hcv, hCarr_C, hr_eq]
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_ba]
            · intro j _ hjj₀
              refine Finset.sum_eq_zero (fun i _ => ?_)
              obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j
              have hne1 : bOf j₀ ≠ aOf i := fun h => by
                have h1 := ha_lt0 i; have h2 := hb_gt0 j₀; rw [← h] at h1; linarith
              have hne2 : bOf j₀ ≠ bOf j := fun h => hjj₀ (hbOf_inj h).symm
              rw [hcv, hCarr_C, hr_eq]
              simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hO_part, hC_part, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only [κ]
          have hne : ℓ (bOf j₀) - ℓ (aOf i) ≠ 0 := by linarith [ha_lt0 i, hb_gt0 j₀]
          have hne2 : -ℓ (aOf i) + ℓ (bOf j₀) ≠ 0 := by linarith [ha_lt0 i, hb_gt0 j₀]
          field_simp [hne, hne2]; ring
        · rw [hπ_split zv]
          obtain ⟨hzv_t, hzv_0⟩ := (hZm zv).mp hzv
          have hO_part : ∑ u ∈ zhTetFinset t, w' (O_idx u) * vertCarr (O_idx u) zv = w' (O_idx zv) := by
            simp_rw [hCarr_O]
            rw [Finset.sum_eq_single zv
              (fun u _ hu => by rw [Pi.single_eq_of_ne hu.symm, mul_zero])
              (fun h => absurd hzv_t h), Pi.single_eq_same, mul_one]
          have hC_part : ∑ i : Fin m, ∑ j : Fin k,
              w' (cutV (aOf i) (bOf j)) * vertCarr (cutV (aOf i) (bOf j)) zv = 0 := by
            refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
            obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j
            have hne1 : zv ≠ aOf i := fun h => by have := ha_lt0 i; rw [← h] at this; linarith
            have hne2 : zv ≠ bOf j := fun h => by have := hb_gt0 j; rw [← h] at this; linarith
            rw [hcv, hCarr_C, hr_eq]
            simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
          rw [hC_part, hO_part, zero_add]
        · rw [hπ_split v]
          have hO_part : ∑ u ∈ zhTetFinset t, w' (O_idx u) * vertCarr (O_idx u) v = 0 := by
            refine Finset.sum_eq_zero (fun u hu => ?_)
            have hne : v ≠ u := fun h => hvn (h.symm ▸ hu)
            rw [hCarr_O, Pi.single_eq_of_ne hne, mul_zero]
          have hC_part : ∑ i : Fin m, ∑ j : Fin k,
              w' (cutV (aOf i) (bOf j)) * vertCarr (cutV (aOf i) (bOf j)) v = 0 := by
            refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
            obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j
            have hne1 : v ≠ aOf i := fun h => hvn (h ▸ ha_mem_t i)
            have hne2 : v ≠ bOf j := fun h => hvn (h ▸ hb_mem_t j)
            rw [hcv, hCarr_C, hr_eq]
            simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
          rw [hC_part, hO_part, add_zero]

      have hσ_out_Vact : ∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
          ∀ z ∉ V_act, σ_inv w z = 0 := by
        intro w hw z hz
        rcases hVertCases z with ⟨r, rfl⟩ | ⟨v, rfl⟩
        · by_cases hab_t : (edgeOf r).1 ∈ zhTetFinset t ∧ (edgeOf r).2 ∈ zhTetFinset t
          · exfalso; apply hz
            obtain ⟨ha, hb, _⟩ := (hIsCutPair_iff (edgeOf r)).mp (hEdgeSpec r)
            obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem ((hAm _).mpr ⟨hab_t.1, ha⟩)
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((hBm _).mpr ⟨hab_t.2, hb⟩)
            obtain ⟨r', hr'_eq, hcv⟩ := hCutPair_ij ⟨i, hi⟩ ⟨j, hj⟩
            have hrr : r' = r := hEdgeInj (by dsimp [aOf, bOf] at hr'_eq; rw [hr'_eq, hi_eq, hj_eq])
            rw [← hrr, ← hcv]
            exact Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨i, hi⟩, ⟨j, hj⟩) : Fin m × Fin k)))
          · apply hσ_zero_C
            by_cases ha_t : (edgeOf r).1 ∈ zhTetFinset t
            · exact Or.inr (hw.2.2 _ (fun hb_t => hab_t ⟨ha_t, hb_t⟩))
            · exact Or.inl (hw.2.2 _ ha_t)
        · have hvt : v ∉ zhTetFinset t := fun hv =>
            hz (Finset.mem_union_right _ (Finset.mem_image_of_mem O_idx hv))
          exact hσ_zero_O v (hw.2.2 v hvt)

      have hp_wt_pos_iff : ∀ v, v ∈ A_of t ↔ v ∈ zhTetFinset t ∧ 0 < p_wt v := by
        intro v; rw [hAm]
        constructor
        · rintro ⟨hv, hlt⟩; exact ⟨hv, by dsimp [p_wt]; rw [max_eq_right (by linarith)]; linarith⟩
        · rintro ⟨hv, hpos⟩; refine ⟨hv, ?_⟩
          by_contra hge; have hp0 : p_wt v = 0 := max_eq_left (by linarith); linarith

      have hq_wt_pos_iff : ∀ v, v ∈ B_of t ↔ v ∈ zhTetFinset t ∧ 0 < q_wt v := by
        intro v; rw [hBm]
        constructor
        · rintro ⟨hv, hgt⟩; exact ⟨hv, by dsimp [q_wt]; rw [max_eq_right (le_of_lt hgt)]; exact hgt⟩
        · rintro ⟨hv, hpos⟩; refine ⟨hv, ?_⟩
          by_contra hle; have hq0 : q_wt v = 0 := max_eq_left (le_of_not_gt hle); linarith

      have hp_wt_aOf : ∀ i : Fin m, p_wt (aOf i) = -ℓ (aOf i) :=
        fun i => max_eq_right (by linarith [ha_lt0 i])
      have hq_wt_bOf : ∀ j : Fin k, q_wt (bOf j) = ℓ (bOf j) :=
        fun j => max_eq_right (le_of_lt (hb_gt0 j))

      have hσ_cut_mass : ∀ (w : Fin K.n → ℝ) (i : Fin m) (j : Fin k),
          σ_inv w (cutV (aOf i) (bOf j)) * κ i j =
            max 0 (min (P_le w (aOf i)) (Q_le w (bOf j)) - max (P_lt w (aOf i)) (Q_lt w (bOf j))) := by
        intro w i j
        obtain ⟨r, hr_eq, hcv⟩ := hCutPair_ij i j
        rw [hcv, hσ_C, hr_eq]
        dsimp only [κ]
        have h1 : (-ℓ (aOf i)) + ℓ (bOf j) ≠ 0 := by linarith [ha_lt0 i, hb_gt0 j]
        have ha : ℓ (aOf i) ≠ 0 := ne_of_lt (ha_lt0 i)
        have hb : ℓ (bOf j) ≠ 0 := ne_of_gt (hb_gt0 j)
        field_simp [h1, ha, hb]

      have hSneg_aOf : ∀ w₀ : Fin K.n → ℝ, (∀ v ∉ zhTetFinset t, w₀ v = 0) →
          S_neg w₀ = ∑ i : Fin m, w₀ (aOf i) * (-ℓ (aOf i)) := by
        intro w₀ hw₀
        dsimp only [S_neg]
        rw [(hSortedSumEq p_wt (zhTetFinset t) (A_of t) w₀ hw₀ (fun _ => le_max_left _ _) hAp hp_wt_pos_iff).2.1]
        exact Finset.sum_congr rfl (fun i _ => by change w₀ (aOf i) * p_wt (aOf i) = _; rw [hp_wt_aOf])

      have hPlt_aOf : ∀ w₀ : Fin K.n → ℝ, (∀ v ∉ zhTetFinset t, w₀ v = 0) →
          ∀ i : Fin m, P_lt w₀ (aOf i) =
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin m => i'.val < i.val), w₀ (aOf i') * (-ℓ (aOf i')) := by
        intro w₀ hw₀ i
        dsimp only [P_lt]
        rw [(hSortedSumEq p_wt (zhTetFinset t) (A_of t) w₀ hw₀ (fun _ => le_max_left _ _) hAp hp_wt_pos_iff).2.2 i]
        exact Finset.sum_congr rfl (fun i' _ => by change w₀ (aOf i') * p_wt (aOf i') = _; rw [hp_wt_aOf])

      have hSpos_bOf : ∀ w₀ : Fin K.n → ℝ, (∀ v ∉ zhTetFinset t, w₀ v = 0) →
          S_pos w₀ = ∑ j : Fin k, w₀ (bOf j) * ℓ (bOf j) := by
        intro w₀ hw₀
        dsimp only [S_pos]
        rw [(hSortedSumEq q_wt (zhTetFinset t) (B_of t) w₀ hw₀ (fun _ => le_max_left _ _) hBp hq_wt_pos_iff).2.1]
        exact Finset.sum_congr rfl (fun j _ => by change w₀ (bOf j) * q_wt (bOf j) = _; rw [hq_wt_bOf])

      have hQlt_bOf : ∀ w₀ : Fin K.n → ℝ, (∀ v ∉ zhTetFinset t, w₀ v = 0) →
          ∀ j : Fin k, Q_lt w₀ (bOf j) =
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin k => j'.val < j.val), w₀ (bOf j') * ℓ (bOf j') := by
        intro w₀ hw₀ j
        dsimp only [Q_lt]
        rw [(hSortedSumEq q_wt (zhTetFinset t) (B_of t) w₀ hw₀ (fun _ => le_max_left _ _) hBp hq_wt_pos_iff).2.2 j]
        exact Finset.sum_congr rfl (fun j' _ => by change w₀ (bOf j') * q_wt (bOf j') = _; rw [hq_wt_bOf])

      refine ⟨fun w hw => ?_, fun q hq w' hw' => ?_⟩
      · 
        have hSneg_eq := hSneg_aOf w hw.2.2
        have hPlt_eq := hPlt_aOf w hw.2.2
        have hSpos_eq := hSpos_bOf w hw.2.2
        have hQlt_eq := hQlt_bOf w hw.2.2
        obtain ⟨hEqA, hEqB, hEqZ, hEqOut⟩ := hVact_eqs (σ_inv w) (hσ_out_Vact w hw)
        rcases le_total (S_pos w) (S_neg w) with hPosLeNeg | hNegLePos
        · 
          let rowW : Fin m → ℝ := fun i => w (aOf i) * (-ℓ (aOf i))
          let colW : Fin (k + 1) → ℝ := fun j =>
            if hj : j.val < k then w (bOf ⟨j.val, hj⟩) * ℓ (bOf ⟨j.val, hj⟩)
            else S_neg w - S_pos w
          have hRowNN : ∀ i, 0 ≤ rowW i := fun i => mul_nonneg (hw.1 _) (by linarith [ha_lt0 i])
          have hColNN : ∀ j, 0 ≤ colW j := by
            intro j; dsimp only [colW]; split_ifs with hj
            · exact mul_nonneg (hw.1 _) (le_of_lt (hb_gt0 _))
            · linarith
          have hColSum : ∑ j : Fin (k + 1), colW j = S_neg w := by
            rw [Fin.sum_univ_castSucc]
            have h1 : ∑ j : Fin k, colW j.castSucc = S_pos w := by
              rw [hSpos_eq]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos j.isLt]
            have h2 : colW (Fin.last k) = S_neg w - S_pos w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl k)]
            rw [h1, h2]; ring
          have hRowSum : ∑ i : Fin m, rowW i = S_neg w := hSneg_eq.symm
          obtain ⟨_, hNW_row, hNW_col, hNW_anti, _⟩ :=
            hNWEngine rowW colW hRowNN hColNN (by rw [hRowSum, hColSum])
          set P_hat : ℕ → ℝ := fun I => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < I), rowW i
          set Q_hat : ℕ → ℝ := fun J => ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < J), colW j
          set M_nw : Fin m → Fin (k + 1) → ℝ := fun i j =>
            max 0 (min (P_hat (i.val + 1)) (Q_hat (j.val + 1)) - max (P_hat i.val) (Q_hat j.val))
          have hPhat_i : ∀ i : Fin m, P_hat i.val = P_lt w (aOf i) ∧ P_hat (i.val + 1) = P_le w (aOf i) := by
            intro i
            have hlt : P_hat i.val = P_lt w (aOf i) := (hPlt_eq i).symm
            have hfl : Finset.univ.filter (fun i' : Fin m => i'.val < i.val + 1) =
                insert i (Finset.univ.filter (fun i' : Fin m => i'.val < i.val)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [P_hat, P_le]; rw [hfl, Finset.sum_insert (by simp), hp_wt_aOf]; linarith
          have hQhat_j : ∀ j : Fin k, Q_hat j.val = Q_lt w (bOf j) ∧ Q_hat (j.val + 1) = Q_le w (bOf j) := by
            intro j
            have hlt : Q_hat j.val = Q_lt w (bOf j) := by
              rw [hQlt_eq j]
              dsimp only [Q_hat]
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩)
                (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
                (fun x₁ _ x₂ _ h => by simp only [Fin.ext_iff] at h ⊢; exact h)
                (fun y hy => ⟨y.castSucc, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hy ⊢; exact hy,
                  Fin.ext (Fin.val_castSucc y)⟩)
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  dsimp only [colW]; rw [dif_pos (lt_trans hx j.isLt)])
            have hfl : Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < j.val + 1) =
                insert j.castSucc (Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < j.val)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_castSucc]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [Q_hat, Q_le]
            rw [hfl, Finset.sum_insert (by simp), hq_wt_bOf]
            have hcw : colW j.castSucc = w (bOf j) * ℓ (bOf j) := by
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos j.isLt]
            linarith
          have hQhat_k : Q_hat k = S_pos w ∧ Q_hat (k + 1) = S_neg w := by
            have hk1 : Q_hat (k + 1) = S_neg w := by
              rw [← hColSum]; dsimp only [Q_hat]
              exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
                exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj j.isLt)
            have hfl : Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < k + 1) =
                insert (Fin.last k) (Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < k)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_last]; omega
            have hsp : Q_hat (k + 1) = colW (Fin.last k) + Q_hat k := by
              dsimp only [Q_hat]; rw [hfl, Finset.sum_insert (by simp)]
            have hcl : colW (Fin.last k) = S_neg w - S_pos w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl k)]
            exact ⟨by linarith, hk1⟩
          have hMnw_cut : ∀ (i : Fin m) (j : Fin k),
              M_nw i j.castSucc = σ_inv w (cutV (aOf i) (bOf j)) * κ i j := by
            intro i j
            rw [hσ_cut_mass]
            dsimp only [M_nw, Fin.val_castSucc]
            rw [(hPhat_i i).1, (hPhat_i i).2, (hQhat_j j).1, (hQhat_j j).2]
          have hMnw_origA : ∀ i : Fin m,
              M_nw i (Fin.last k) = σ_inv w (O_idx (aOf i)) * (-ℓ (aOf i)) := by
            intro i
            have hPle_le : P_le w (aOf i) ≤ S_neg w := by
              rw [← (hPhat_i i).2, ← hRowSum]
              exact Finset.sum_le_univ_sum_of_nonneg hRowNN
            rw [hσ_O, if_pos (ha_lt0 i)]
            have hne : -ℓ (aOf i) ≠ 0 := by linarith [ha_lt0 i]
            have hcancel : ((-ℓ (aOf i))⁻¹ * max 0 (P_le w (aOf i) - max (P_lt w (aOf i)) (S_pos w))) *
                (-ℓ (aOf i)) = max 0 (P_le w (aOf i) - max (P_lt w (aOf i)) (S_pos w)) := by
              rw [mul_comm ((-ℓ (aOf i))⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
            rw [hcancel]
            dsimp only [M_nw, Fin.val_last]
            rw [(hPhat_i i).1, (hPhat_i i).2, hQhat_k.1, hQhat_k.2, min_eq_left hPle_le]
          have hσ_origB0 : ∀ j : Fin k, σ_inv w (O_idx (bOf j)) = 0 := by
            intro j
            have hQle_le : Q_le w (bOf j) ≤ S_pos w := by
              rw [← (hQhat_j j).2, ← hQhat_k.1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
                (fun x _ _ => hColNN x)
            rw [hσ_O, if_neg (not_lt_of_gt (hb_gt0 j)), if_pos (hb_gt0 j),
              max_eq_left (by linarith [le_max_right (Q_lt w (bOf j)) (S_neg w)]), mul_zero]
          have hπw_eq : π₁ (σ_inv w) = w := by
            ext v
            by_cases hvt : v ∈ zhTetFinset t
            · rw [← hU_azb] at hvt
              simp only [Finset.mem_union, List.mem_toFinset] at hvt
              rcases hvt with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                have hrow := hNW_row ⟨i, hi⟩
                rw [Fin.sum_univ_castSucc] at hrow
                simp_rw [hMnw_cut ⟨i, hi⟩, hMnw_origA ⟨i, hi⟩] at hrow
                have h1 := hEqA ⟨i, hi⟩
                have hne : -ℓ (aOf ⟨i, hi⟩) ≠ 0 := by linarith [ha_lt0 ⟨i, hi⟩]
                exact mul_right_cancel₀ hne (h1.trans hrow)
              · rw [hEqZ v hvZ, hσ_O, if_neg (by linarith [((hZm v).mp hvZ).2]),
                  if_neg (by linarith [((hZm v).mp hvZ).2])]
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                have hcol := hNW_col (Fin.castSucc ⟨j, hj⟩)
                simp_rw [hMnw_cut _ ⟨j, hj⟩] at hcol
                have hcw : colW (Fin.castSucc ⟨j, hj⟩) = w (bOf ⟨j, hj⟩) * ℓ (bOf ⟨j, hj⟩) := by
                  dsimp only [colW, Fin.val_castSucc]; rw [dif_pos hj]
                rw [hcw] at hcol
                have h1 := hEqB ⟨j, hj⟩
                rw [hσ_origB0 ⟨j, hj⟩, zero_mul, add_zero] at h1
                exact mul_right_cancel₀ (ne_of_gt (hb_gt0 ⟨j, hj⟩)) (h1.trans hcol)
            · rw [hEqOut v hvt, hw.2.2 v hvt]
          
          let S_supp : Set (ℕ × ℕ) :=
            {p | ∃ (hi : p.1 < m) (hj : p.2 < k + 1), M_nw ⟨p.1, hi⟩ ⟨p.2, hj⟩ ≠ 0}
          obtain ⟨L, hL, hSubL⟩ := hgp_extend (m - 1 + k) 0 0 (m - 1) k rfl S_supp
            (fun p ⟨hi, hj, _⟩ => ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
            (fun p₁ ⟨hi1, hj1, hne1⟩ p₂ ⟨hi2, hj2, hne2⟩ ⟨hlt1, hlt2⟩ => by
              rcases hNW_anti ⟨p₁.1, hi1⟩ ⟨p₂.1, hi2⟩ ⟨p₁.2, hj1⟩ ⟨p₂.2, hj2⟩
                (Fin.lt_def.mpr hlt1) (Fin.lt_def.mpr hlt2) with h0 | h0
              · exact hne1 h0
              · exact hne2 h0)
          let q := listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)
          have hq_mem : q ∈ rawEmitTets t := by
            rw [hRawCross t hApos hBpos]; exact List.mem_append_left _ (List.mem_map_of_mem hL)
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          have hq_fs : zhTetFinset q = (L.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset :=
            hListToTet4_finset _ hTotLen
          refine ⟨⟨q, hq_mem, hσ_nn hw.1, by rw [← hπ₁_sum_coords, hπw_eq, hw.2.1], ?_⟩, hπw_eq⟩
          intro z hz_not
          by_cases hzv : z ∈ V_act
          · simp only [V_act, C_act, O_act, Finset.mem_union, Finset.mem_image] at hzv
            rcases hzv with ⟨⟨i, j⟩, _, rfl⟩ | ⟨v, hv_t, rfl⟩
            · by_contra hnz
              apply hz_not
              have hmnz : M_nw i j.castSucc ≠ 0 := by
                rw [hMnw_cut]; exact mul_ne_zero hnz (ne_of_gt (hκ_pos i j))
              have hp_in : (i.val, j.val) ∈ L := hSubL (i.val, j.val) ⟨i.isLt, by omega, hmnz⟩
              have hnu_eq : ν_neg t (i.val, j.val) = cutV (aOf i) (bOf j) := by
                dsimp only [ν_neg]; rw [dif_pos i.isLt, dif_pos j.isLt]
              rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, ← hnu_eq]
              exact Or.inl (List.mem_map_of_mem hp_in)
            · rw [← hU_azb] at hv_t
              simp only [Finset.mem_union, List.mem_toFinset] at hv_t
              rcases hv_t with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                by_contra hnz
                apply hz_not
                have hmnz : M_nw ⟨i, hi⟩ (Fin.last k) ≠ 0 := by
                  rw [hMnw_origA]; exact mul_ne_zero hnz (by linarith [ha_lt0 ⟨i, hi⟩])
                have hp_in : (i, k) ∈ L := hSubL (i, k) ⟨hi, Nat.lt_succ_self k, hmnz⟩
                have hnu_eq : ν_neg t (i, k) = O_idx ((A_of t)[i]'hi) := by
                  dsimp only [ν_neg]; rw [dif_pos hi, dif_neg (Nat.lt_irrefl k)]
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, ← hnu_eq]
                exact Or.inl (List.mem_map_of_mem hp_in)
              · exfalso; apply hz_not
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
                exact Or.inr (List.mem_map_of_mem hvZ)
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                exact hσ_origB0 ⟨j, hj⟩
          · exact hσ_out_Vact w hw z hzv

        · 
          let rowW : Fin k → ℝ := fun j => w (bOf j) * ℓ (bOf j)
          let colW : Fin (m + 1) → ℝ := fun i =>
            if hi : i.val < m then w (aOf ⟨i.val, hi⟩) * (-ℓ (aOf ⟨i.val, hi⟩))
            else S_pos w - S_neg w
          have hRowNN : ∀ j, 0 ≤ rowW j := fun j => mul_nonneg (hw.1 _) (le_of_lt (hb_gt0 j))
          have hColNN : ∀ i, 0 ≤ colW i := by
            intro i; dsimp only [colW]; split_ifs with hi
            · exact mul_nonneg (hw.1 _) (by linarith [ha_lt0 ⟨i.val, hi⟩])
            · linarith
          have hColSum : ∑ i : Fin (m + 1), colW i = S_pos w := by
            rw [Fin.sum_univ_castSucc]
            have h1 : ∑ i : Fin m, colW i.castSucc = S_neg w := by
              rw [hSneg_eq]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos i.isLt]
            have h2 : colW (Fin.last m) = S_pos w - S_neg w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl m)]
            rw [h1, h2]; ring
          have hRowSum : ∑ j : Fin k, rowW j = S_pos w := hSpos_eq.symm
          obtain ⟨_, hNW_row, hNW_col, hNW_anti, _⟩ :=
            hNWEngine rowW colW hRowNN hColNN (by rw [hRowSum, hColSum])
          set Q_hat : ℕ → ℝ := fun J => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < J), rowW j
          set P_hat : ℕ → ℝ := fun I => ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < I), colW i
          set M_nw : Fin k → Fin (m + 1) → ℝ := fun j i =>
            max 0 (min (Q_hat (j.val + 1)) (P_hat (i.val + 1)) - max (Q_hat j.val) (P_hat i.val))
          have hQhat_j : ∀ j : Fin k, Q_hat j.val = Q_lt w (bOf j) ∧ Q_hat (j.val + 1) = Q_le w (bOf j) := by
            intro j
            have hlt : Q_hat j.val = Q_lt w (bOf j) := (hQlt_eq j).symm
            have hfl : Finset.univ.filter (fun j' : Fin k => j'.val < j.val + 1) =
                insert j (Finset.univ.filter (fun j' : Fin k => j'.val < j.val)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [Q_hat, Q_le]; rw [hfl, Finset.sum_insert (by simp), hq_wt_bOf]; linarith
          have hPhat_i : ∀ i : Fin m, P_hat i.val = P_lt w (aOf i) ∧ P_hat (i.val + 1) = P_le w (aOf i) := by
            intro i
            have hlt : P_hat i.val = P_lt w (aOf i) := by
              rw [hPlt_eq i]
              dsimp only [P_hat]
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩)
                (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
                (fun x₁ _ x₂ _ h => by simp only [Fin.ext_iff] at h ⊢; exact h)
                (fun y hy => ⟨y.castSucc, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hy ⊢; exact hy,
                  Fin.ext (Fin.val_castSucc y)⟩)
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  dsimp only [colW]; rw [dif_pos (lt_trans hx i.isLt)])
            have hfl : Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < i.val + 1) =
                insert i.castSucc (Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < i.val)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_castSucc]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [P_hat, P_le]
            rw [hfl, Finset.sum_insert (by simp), hp_wt_aOf]
            have hcw : colW i.castSucc = w (aOf i) * (-ℓ (aOf i)) := by
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos i.isLt]
            linarith
          have hPhat_m : P_hat m = S_neg w ∧ P_hat (m + 1) = S_pos w := by
            have hm1 : P_hat (m + 1) = S_pos w := by
              rw [← hColSum]; dsimp only [P_hat]
              exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
                exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi i.isLt)
            have hfl : Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < m + 1) =
                insert (Fin.last m) (Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < m)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_last]; omega
            have hsp : P_hat (m + 1) = colW (Fin.last m) + P_hat m := by
              dsimp only [P_hat]; rw [hfl, Finset.sum_insert (by simp)]
            have hcl : colW (Fin.last m) = S_pos w - S_neg w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl m)]
            exact ⟨by linarith, hm1⟩
          have hMnw_cut : ∀ (j : Fin k) (i : Fin m),
              M_nw j i.castSucc = σ_inv w (cutV (aOf i) (bOf j)) * κ i j := by
            intro j i
            rw [hσ_cut_mass]
            dsimp only [M_nw, Fin.val_castSucc]
            rw [(hQhat_j j).1, (hQhat_j j).2, (hPhat_i i).1, (hPhat_i i).2, min_comm, max_comm (Q_lt w (bOf j))]
          have hMnw_origB : ∀ j : Fin k,
              M_nw j (Fin.last m) = σ_inv w (O_idx (bOf j)) * ℓ (bOf j) := by
            intro j
            have hQle_le : Q_le w (bOf j) ≤ S_pos w := by
              rw [← (hQhat_j j).2, ← hRowSum]
              exact Finset.sum_le_univ_sum_of_nonneg hRowNN
            rw [hσ_O, if_neg (not_lt_of_gt (hb_gt0 j)), if_pos (hb_gt0 j)]
            have hne : ℓ (bOf j) ≠ 0 := ne_of_gt (hb_gt0 j)
            have hcancel : ((ℓ (bOf j))⁻¹ * max 0 (Q_le w (bOf j) - max (Q_lt w (bOf j)) (S_neg w))) *
                ℓ (bOf j) = max 0 (Q_le w (bOf j) - max (Q_lt w (bOf j)) (S_neg w)) := by
              rw [mul_comm ((ℓ (bOf j))⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
            rw [hcancel]
            dsimp only [M_nw, Fin.val_last]
            rw [(hQhat_j j).1, (hQhat_j j).2, hPhat_m.1, hPhat_m.2, min_eq_left hQle_le]
          have hσ_origA0 : ∀ i : Fin m, σ_inv w (O_idx (aOf i)) = 0 := by
            intro i
            have hPle_le : P_le w (aOf i) ≤ S_neg w := by
              rw [← (hPhat_i i).2, ← hPhat_m.1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
                (fun x _ _ => hColNN x)
            rw [hσ_O, if_pos (ha_lt0 i),
              max_eq_left (by linarith [le_max_right (P_lt w (aOf i)) (S_pos w)]), mul_zero]
          have hπw_eq : π₁ (σ_inv w) = w := by
            ext v
            by_cases hvt : v ∈ zhTetFinset t
            · rw [← hU_azb] at hvt
              simp only [Finset.mem_union, List.mem_toFinset] at hvt
              rcases hvt with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                have hcol := hNW_col (Fin.castSucc ⟨i, hi⟩)
                simp_rw [hMnw_cut _ ⟨i, hi⟩] at hcol
                have hcw : colW (Fin.castSucc ⟨i, hi⟩) = w (aOf ⟨i, hi⟩) * (-ℓ (aOf ⟨i, hi⟩)) := by
                  dsimp only [colW, Fin.val_castSucc]; rw [dif_pos hi]
                rw [hcw] at hcol
                have h1 := hEqA ⟨i, hi⟩
                rw [hσ_origA0 ⟨i, hi⟩, zero_mul, add_zero] at h1
                have hne : -ℓ (aOf ⟨i, hi⟩) ≠ 0 := by linarith [ha_lt0 ⟨i, hi⟩]
                exact mul_right_cancel₀ hne (h1.trans hcol)
              · rw [hEqZ v hvZ, hσ_O, if_neg (by linarith [((hZm v).mp hvZ).2]),
                  if_neg (by linarith [((hZm v).mp hvZ).2])]
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                have hrow := hNW_row ⟨j, hj⟩
                rw [Fin.sum_univ_castSucc] at hrow
                simp_rw [hMnw_cut ⟨j, hj⟩, hMnw_origB ⟨j, hj⟩] at hrow
                have h1 := hEqB ⟨j, hj⟩
                exact mul_right_cancel₀ (ne_of_gt (hb_gt0 ⟨j, hj⟩)) (h1.trans hrow)
            · rw [hEqOut v hvt, hw.2.2 v hvt]
          let S_supp : Set (ℕ × ℕ) :=
            {p | ∃ (hj : p.1 < k) (hi : p.2 < m + 1), M_nw ⟨p.1, hj⟩ ⟨p.2, hi⟩ ≠ 0}
          obtain ⟨L, hL, hSubL⟩ := hgp_extend (k - 1 + m) 0 0 (k - 1) m rfl S_supp
            (fun p ⟨hj, hi, _⟩ => ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩)
            (fun p₁ ⟨hj1, hi1, hne1⟩ p₂ ⟨hj2, hi2, hne2⟩ ⟨hlt1, hlt2⟩ => by
              rcases hNW_anti ⟨p₁.1, hj1⟩ ⟨p₂.1, hj2⟩ ⟨p₁.2, hi1⟩ ⟨p₂.2, hi2⟩
                (Fin.lt_def.mpr hlt1) (Fin.lt_def.mpr hlt2) with h0 | h0
              · exact hne1 h0
              · exact hne2 h0)
          let q := listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)
          have hq_mem : q ∈ rawEmitTets t := by
            rw [hRawCross t hApos hBpos]; exact List.mem_append_right _ (List.mem_map_of_mem hL)
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_pos t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          have hq_fs : zhTetFinset q = (L.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset :=
            hListToTet4_finset _ hTotLen
          refine ⟨⟨q, hq_mem, hσ_nn hw.1, by rw [← hπ₁_sum_coords, hπw_eq, hw.2.1], ?_⟩, hπw_eq⟩
          intro z hz_not
          by_cases hzv : z ∈ V_act
          · simp only [V_act, C_act, O_act, Finset.mem_union, Finset.mem_image] at hzv
            rcases hzv with ⟨⟨i, j⟩, _, rfl⟩ | ⟨v, hv_t, rfl⟩
            · by_contra hnz
              apply hz_not
              have hmnz : M_nw j i.castSucc ≠ 0 := by
                rw [hMnw_cut]; exact mul_ne_zero hnz (ne_of_gt (hκ_pos i j))
              have hp_in : (j.val, i.val) ∈ L := hSubL (j.val, i.val) ⟨j.isLt, by omega, hmnz⟩
              have hnu_eq : ν_pos t (j.val, i.val) = cutV (aOf i) (bOf j) := by
                dsimp only [ν_pos]; rw [dif_pos j.isLt, dif_pos i.isLt]
              rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, ← hnu_eq]
              exact Or.inl (List.mem_map_of_mem hp_in)
            · rw [← hU_azb] at hv_t
              simp only [Finset.mem_union, List.mem_toFinset] at hv_t
              rcases hv_t with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                exact hσ_origA0 ⟨i, hi⟩
              · exfalso; apply hz_not
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
                exact Or.inr (List.mem_map_of_mem hvZ)
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                by_contra hnz
                apply hz_not
                have hmnz : M_nw ⟨j, hj⟩ (Fin.last m) ≠ 0 := by
                  rw [hMnw_origB]; exact mul_ne_zero hnz (ne_of_gt (hb_gt0 ⟨j, hj⟩))
                have hp_in : (j, m) ∈ L := hSubL (j, m) ⟨hj, Nat.lt_succ_self m, hmnz⟩
                have hnu_eq : ν_pos t (j, m) = O_idx ((B_of t)[j]'hj) := by
                  dsimp only [ν_pos]; rw [dif_pos hj, dif_neg (Nat.lt_irrefl m)]
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, ← hnu_eq]
                exact Or.inl (List.mem_map_of_mem hp_in)
          · exact hσ_out_Vact w hw z hzv

      · 
        set w := π₁ w'
        have hw_mem : w ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          have hbi := ((hRawTetProps ht).2.2 q hq).2.1
          exact hπ₁_simplex_sub (le_of_eq hbi) ⟨w', hw', rfl⟩
        have hSneg_eq := hSneg_aOf w hw_mem.2.2
        have hPlt_eq := hPlt_aOf w hw_mem.2.2
        have hSpos_eq := hSpos_bOf w hw_mem.2.2
        have hQlt_eq := hQlt_bOf w hw_mem.2.2
        rw [hRawCross t hApos hBpos, List.mem_append] at hq
        rcases hq with hq_neg | hq_pos
        · 
          rcases List.mem_map.mp hq_neg with ⟨L, hL, rfl⟩
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_neg t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          have hq_fs : zhTetFinset (listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)) =
              (L.map (ν_neg t) ++ (Z_of t).map O_idx).toFinset :=
            hListToTet4_finset _ hTotLen
          have hq_sub_Vact : zhTetFinset (listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)) ⊆ V_act := by
            intro z hz
            rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
            rcases hz with hzL | hzZ
            · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
              have hbp := hgp_mem_bounds rfl hL p hp
              have hi : p.1 < m := by omega
              dsimp only [ν_neg]; rw [dif_pos hi]
              split_ifs with hj
              · exact Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨p.1, hi⟩, ⟨p.2, hj⟩) : Fin m × Fin k)))
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem O_idx (ha_mem_t ⟨p.1, hi⟩))
            · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem O_idx ((hZm zv).mp hzv).1)
          have hw'_out : ∀ z ∉ V_act, w' z = 0 := fun z hz =>
            hw'.2.2 z (fun hzq => hz (hq_sub_Vact hzq))
          obtain ⟨hEqA, hEqB, hEqZ, _⟩ := hVact_eqs w' hw'_out
          have hw'_origB0 : ∀ j : Fin k, w' (O_idx (bOf j)) = 0 := by
            intro j; apply hw'.2.2
            rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
            rintro (hmL | hmZ)
            · rcases List.mem_map.mp hmL with ⟨p, hp, heq⟩
              have hbp := hgp_mem_bounds rfl hL p hp
              have hsp := hNuNeg_spec ht (show p.1 < m by omega) (show p.2 ≤ k by omega)
              split_ifs at hsp with hlt
              · obtain ⟨r, _, hcv, _, _⟩ := hsp; rw [hcv] at heq; exact hCO_ne r _ heq
              · have heq2 := hO_inj (hsp.1.symm.trans heq)
                have h1 := ha_lt0 ⟨p.1, by omega⟩; have h2 := hb_gt0 j
                dsimp [aOf] at h1; rw [heq2] at h1; linarith
            · rcases List.mem_map.mp hmZ with ⟨zv, hzv, heq⟩
              have heq2 := hO_inj heq
              have h1 := ((hZm zv).mp hzv).2; have h2 := hb_gt0 j
              rw [heq2] at h1; linarith
          let M' : Fin m → Fin (k + 1) → ℝ := fun i j =>
            if hj : j.val < k then w' (cutV (aOf i) (bOf ⟨j.val, hj⟩)) * κ i ⟨j.val, hj⟩
            else w' (O_idx (aOf i)) * (-ℓ (aOf i))
          have hM'NN : ∀ i j, 0 ≤ M' i j := by
            intro i j; dsimp only [M']; split_ifs with hj
            · exact mul_nonneg (hw'.1 _) (le_of_lt (hκ_pos i ⟨j.val, hj⟩))
            · exact mul_nonneg (hw'.1 _) (by linarith [ha_lt0 i])
          let rowW : Fin m → ℝ := fun i => w (aOf i) * (-ℓ (aOf i))
          let colW : Fin (k + 1) → ℝ := fun j =>
            if hj : j.val < k then w (bOf ⟨j.val, hj⟩) * ℓ (bOf ⟨j.val, hj⟩)
            else S_neg w - S_pos w
          have hM'Row : ∀ i : Fin m, ∑ j : Fin (k + 1), M' i j = rowW i := by
            intro i
            rw [Fin.sum_univ_castSucc]
            have h1 : ∑ j : Fin k, M' i j.castSucc = ∑ j : Fin k, w' (cutV (aOf i) (bOf j)) * κ i j :=
              Finset.sum_congr rfl (fun j _ => by dsimp only [M', Fin.val_castSucc]; rw [dif_pos j.isLt])
            have h2 : M' i (Fin.last k) = w' (O_idx (aOf i)) * (-ℓ (aOf i)) := by
              dsimp only [M', Fin.val_last]; rw [dif_neg (Nat.lt_irrefl k)]
            rw [h1, h2, ← hEqA i]
          have hM'Col_lt : ∀ j : Fin k, ∑ i : Fin m, M' i j.castSucc = w (bOf j) * ℓ (bOf j) := by
            intro j
            have h1 : ∑ i : Fin m, M' i j.castSucc = ∑ i : Fin m, w' (cutV (aOf i) (bOf j)) * κ i j :=
              Finset.sum_congr rfl (fun i _ => by dsimp only [M', Fin.val_castSucc]; rw [dif_pos j.isLt])
            rw [h1]
            have h2 := hEqB j
            rw [hw'_origB0 j, zero_mul, add_zero] at h2
            exact h2.symm
          have hM'Col_last : ∑ i : Fin m, M' i (Fin.last k) = S_neg w - S_pos w := by
            have htot1 : ∑ i : Fin m, ∑ j : Fin (k + 1), M' i j = S_neg w := by
              simp_rw [hM'Row]; exact hSneg_eq.symm
            rw [Finset.sum_comm, Fin.sum_univ_castSucc] at htot1
            have hsub : ∑ j : Fin k, ∑ i : Fin m, M' i j.castSucc = S_pos w := by
              simp_rw [hM'Col_lt]; exact hSpos_eq.symm
            linarith
          have hPosLeNeg : S_pos w ≤ S_neg w := by
            have hnn : 0 ≤ ∑ i : Fin m, M' i (Fin.last k) :=
              Finset.sum_nonneg (fun i _ => hM'NN i (Fin.last k))
            linarith
          have hM'Col : ∀ j : Fin (k + 1), ∑ i : Fin m, M' i j = colW j := by
            intro j; dsimp only [colW]; split_ifs with hj
            · exact hM'Col_lt ⟨j.val, hj⟩
            · have := j.isLt
              have hjeq : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
              rw [hjeq]; exact hM'Col_last
          have hM'Anti : ∀ i₁ i₂ j₁ j₂, i₁ < i₂ → j₂ < j₁ → M' i₁ j₁ = 0 ∨ M' i₂ j₂ = 0 := by
            intro i₁ i₂ j₁ j₂ hi hj
            by_cases hm1 : M' i₁ j₁ = 0
            · exact Or.inl hm1
            · right; by_contra hm2
              have hMemL : ∀ (i : Fin m) (j : Fin (k + 1)), M' i j ≠ 0 → (i.val, j.val) ∈ L := by
                intro i j hmnz
                have hw'nz : w' (ν_neg t (i.val, j.val)) ≠ 0 := by
                  dsimp only [ν_neg]; rw [dif_pos i.isLt]
                  dsimp only [M'] at hmnz
                  split_ifs at hmnz with hjk
                  · rw [dif_pos hjk]; exact left_ne_zero_of_mul hmnz
                  · rw [dif_neg hjk]; exact left_ne_zero_of_mul hmnz
                have hzq : ν_neg t (i.val, j.val) ∈
                    zhTetFinset (listToTet4 (L.map (ν_neg t) ++ (Z_of t).map O_idx)) := by
                  by_contra hni; exact hw'nz (hw'.2.2 _ hni)
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hzq
                rcases hzq with hzL | hzZ
                · rcases List.mem_map.mp hzL with ⟨p, hp, heqp⟩
                  have hbp := hgp_mem_bounds rfl hL p hp
                  have hpeq := hNuNeg_inj ht (by omega) (by omega) i.isLt (by omega) heqp
                  rwa [← hpeq]
                · exfalso
                  rcases List.mem_map.mp hzZ with ⟨zv, hzv, heqz⟩
                  have hsp := hNuNeg_spec ht i.isLt (show j.val ≤ k by omega)
                  split_ifs at hsp with hlt
                  · obtain ⟨r, _, hcv, _, _⟩ := hsp; rw [hcv] at heqz; exact hCO_ne r zv heqz.symm
                  · have heq2 := hO_inj (heqz.trans hsp.1)
                    have h1 := ha_lt0 i; have h2 := ((hZm zv).mp hzv).2
                    dsimp [aOf] at h1; rw [← heq2] at h1; linarith
              exact hgp_chain _ 0 0 _ _ rfl L hL (i₁.val, j₁.val) (hMemL i₁ j₁ hm1)
                (i₂.val, j₂.val) (hMemL i₂ j₂ hm2) ⟨Fin.lt_def.mp hi, Fin.lt_def.mp hj⟩
          have hRowNN : ∀ i, 0 ≤ rowW i := fun i => mul_nonneg (hw_mem.1 _) (by linarith [ha_lt0 i])
          have hColNN : ∀ j, 0 ≤ colW j := by
            intro j; rw [← hM'Col j]; exact Finset.sum_nonneg (fun i _ => hM'NN i j)
          have hTotEq : ∑ i, rowW i = ∑ j, colW j := by
            simp_rw [← hM'Row, ← hM'Col]; exact Finset.sum_comm
          have hUniq := (hNWEngine rowW colW hRowNN hColNN hTotEq).2.2.2.2 M' hM'NN hM'Row hM'Col hM'Anti
          set P_hat : ℕ → ℝ := fun I => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < I), rowW i
          set Q_hat : ℕ → ℝ := fun J => ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < J), colW j
          have hPhat_i : ∀ i : Fin m, P_hat i.val = P_lt w (aOf i) ∧ P_hat (i.val + 1) = P_le w (aOf i) := by
            intro i
            have hlt : P_hat i.val = P_lt w (aOf i) := (hPlt_eq i).symm
            have hfl : Finset.univ.filter (fun i' : Fin m => i'.val < i.val + 1) =
                insert i (Finset.univ.filter (fun i' : Fin m => i'.val < i.val)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [P_hat, P_le]; rw [hfl, Finset.sum_insert (by simp), hp_wt_aOf]; linarith
          have hQhat_j : ∀ j : Fin k, Q_hat j.val = Q_lt w (bOf j) ∧ Q_hat (j.val + 1) = Q_le w (bOf j) := by
            intro j
            have hlt : Q_hat j.val = Q_lt w (bOf j) := by
              rw [hQlt_eq j]; dsimp only [Q_hat]
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩)
                (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
                (fun x₁ _ x₂ _ h => by simp only [Fin.ext_iff] at h ⊢; exact h)
                (fun y hy => ⟨y.castSucc, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hy ⊢; exact hy,
                  Fin.ext (Fin.val_castSucc y)⟩)
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  dsimp only [colW]; rw [dif_pos (lt_trans hx j.isLt)])
            have hfl : Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < j.val + 1) =
                insert j.castSucc (Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < j.val)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_castSucc]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [Q_hat, Q_le]; rw [hfl, Finset.sum_insert (by simp), hq_wt_bOf]
            have hcw : colW j.castSucc = w (bOf j) * ℓ (bOf j) := by
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos j.isLt]
            linarith
          have hQhat_k : Q_hat k = S_pos w ∧ Q_hat (k + 1) = S_neg w := by
            have hk1 : Q_hat (k + 1) = S_neg w := by
              have hcs : ∑ j : Fin (k + 1), colW j = S_neg w := by
                rw [← hTotEq]; exact hSneg_eq.symm
              rw [← hcs]; dsimp only [Q_hat]
              exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
                exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj j.isLt)
            have hfl : Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < k + 1) =
                insert (Fin.last k) (Finset.univ.filter (fun j' : Fin (k + 1) => j'.val < k)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_last]; omega
            have hsp : Q_hat (k + 1) = colW (Fin.last k) + Q_hat k := by
              dsimp only [Q_hat]; rw [hfl, Finset.sum_insert (by simp)]
            have hcl : colW (Fin.last k) = S_neg w - S_pos w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl k)]
            exact ⟨by linarith, hk1⟩
          ext z
          by_cases hzv : z ∈ V_act
          · simp only [V_act, C_act, O_act, Finset.mem_union, Finset.mem_image] at hzv
            rcases hzv with ⟨⟨i, j⟩, _, rfl⟩ | ⟨v, hv_t, rfl⟩
            · have hu := hUniq i j.castSucc
              dsimp only [M', Fin.val_castSucc] at hu
              rw [dif_pos j.isLt] at hu
              have hsc := hσ_cut_mass w i j
              rw [(hPhat_i i).1, (hPhat_i i).2, (hQhat_j j).1, (hQhat_j j).2] at hu
              exact mul_right_cancel₀ (ne_of_gt (hκ_pos i j)) (hsc.trans hu.symm)
            · rw [← hU_azb] at hv_t
              simp only [Finset.mem_union, List.mem_toFinset] at hv_t
              rcases hv_t with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                have hu := hUniq ⟨i, hi⟩ (Fin.last k)
                dsimp only [M', Fin.val_last] at hu
                rw [dif_neg (Nat.lt_irrefl k)] at hu
                have hPle_le : P_le w (aOf ⟨i, hi⟩) ≤ S_neg w := by
                  rw [← (hPhat_i ⟨i, hi⟩).2, hSneg_eq]
                  exact Finset.sum_le_univ_sum_of_nonneg hRowNN
                rw [(hPhat_i ⟨i, hi⟩).1, (hPhat_i ⟨i, hi⟩).2, hQhat_k.1, hQhat_k.2, min_eq_left hPle_le] at hu
                rw [hσ_O, if_pos (ha_lt0 ⟨i, hi⟩)]
                have hne : -ℓ (aOf ⟨i, hi⟩) ≠ 0 := by linarith [ha_lt0 ⟨i, hi⟩]
                apply mul_right_cancel₀ hne
                have hcancel : ((-ℓ (aOf ⟨i, hi⟩))⁻¹ * max 0 (P_le w (aOf ⟨i, hi⟩) - max (P_lt w (aOf ⟨i, hi⟩)) (S_pos w))) *
                    (-ℓ (aOf ⟨i, hi⟩)) = max 0 (P_le w (aOf ⟨i, hi⟩) - max (P_lt w (aOf ⟨i, hi⟩)) (S_pos w)) := by
                  rw [mul_comm ((-ℓ (aOf ⟨i, hi⟩))⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
                exact hcancel.trans hu.symm
              · rw [hσ_O, if_neg (by linarith [((hZm v).mp hvZ).2]),
                  if_neg (by linarith [((hZm v).mp hvZ).2])]
                exact hEqZ v hvZ
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                rw [hw'_origB0 ⟨j, hj⟩]
                have hQle_le : Q_le w (bOf ⟨j, hj⟩) ≤ S_pos w := by
                  rw [← (hQhat_j ⟨j, hj⟩).2, ← hQhat_k.1]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
                    (fun x _ _ => hColNN x)
                rw [hσ_O, if_neg (not_lt_of_gt (hb_gt0 ⟨j, hj⟩)), if_pos (hb_gt0 ⟨j, hj⟩),
                  max_eq_left (by linarith [le_max_right (Q_lt w (bOf ⟨j, hj⟩)) (S_neg w)]), mul_zero]
          · rw [hσ_out_Vact w hw_mem z hzv, hw'_out z hzv]

        · 
          rcases List.mem_map.mp hq_pos with ⟨L, hL, rfl⟩
          obtain ⟨hL_len, _⟩ := hgp_spec _ 0 0 _ _ rfl L hL
          have hTotLen : (L.map (ν_pos t) ++ (Z_of t).map O_idx).length = 4 := by
            simp only [List.length_append, List.length_map]; omega
          have hq_fs : zhTetFinset (listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)) =
              (L.map (ν_pos t) ++ (Z_of t).map O_idx).toFinset :=
            hListToTet4_finset _ hTotLen
          have hq_sub_Vact : zhTetFinset (listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)) ⊆ V_act := by
            intro z hz
            rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hz
            rcases hz with hzL | hzZ
            · rcases List.mem_map.mp hzL with ⟨p, hp, rfl⟩
              have hbp := hgp_mem_bounds rfl hL p hp
              have hj : p.1 < k := by omega
              dsimp only [ν_pos]; rw [dif_pos hj]
              split_ifs with hi
              · exact Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨p.2, hi⟩, ⟨p.1, hj⟩) : Fin m × Fin k)))
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem O_idx (hb_mem_t ⟨p.1, hj⟩))
            · rcases List.mem_map.mp hzZ with ⟨zv, hzv, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem O_idx ((hZm zv).mp hzv).1)
          have hw'_out : ∀ z ∉ V_act, w' z = 0 := fun z hz =>
            hw'.2.2 z (fun hzq => hz (hq_sub_Vact hzq))
          obtain ⟨hEqA, hEqB, hEqZ, _⟩ := hVact_eqs w' hw'_out
          have hw'_origA0 : ∀ i : Fin m, w' (O_idx (aOf i)) = 0 := by
            intro i; apply hw'.2.2
            rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
            rintro (hmL | hmZ)
            · rcases List.mem_map.mp hmL with ⟨p, hp, heq⟩
              have hbp := hgp_mem_bounds rfl hL p hp
              have hsp := hNuPos_spec ht (show p.1 < k by omega) (show p.2 ≤ m by omega)
              split_ifs at hsp with hlt
              · obtain ⟨r, _, hcv, _, _⟩ := hsp; rw [hcv] at heq; exact hCO_ne r _ heq
              · have heq2 := hO_inj (hsp.1.symm.trans heq)
                have h1 := hb_gt0 ⟨p.1, by omega⟩; have h2 := ha_lt0 i
                dsimp [bOf] at h1; rw [heq2] at h1; linarith
            · rcases List.mem_map.mp hmZ with ⟨zv, hzv, heq⟩
              have heq2 := hO_inj heq
              have h1 := ((hZm zv).mp hzv).2; have h2 := ha_lt0 i
              rw [heq2] at h1; linarith
          let M' : Fin k → Fin (m + 1) → ℝ := fun j i =>
            if hi : i.val < m then w' (cutV (aOf ⟨i.val, hi⟩) (bOf j)) * κ ⟨i.val, hi⟩ j
            else w' (O_idx (bOf j)) * ℓ (bOf j)
          have hM'NN : ∀ j i, 0 ≤ M' j i := by
            intro j i; dsimp only [M']; split_ifs with hi
            · exact mul_nonneg (hw'.1 _) (le_of_lt (hκ_pos ⟨i.val, hi⟩ j))
            · exact mul_nonneg (hw'.1 _) (le_of_lt (hb_gt0 j))
          let rowW : Fin k → ℝ := fun j => w (bOf j) * ℓ (bOf j)
          let colW : Fin (m + 1) → ℝ := fun i =>
            if hi : i.val < m then w (aOf ⟨i.val, hi⟩) * (-ℓ (aOf ⟨i.val, hi⟩))
            else S_pos w - S_neg w
          have hM'Row : ∀ j : Fin k, ∑ i : Fin (m + 1), M' j i = rowW j := by
            intro j
            rw [Fin.sum_univ_castSucc]
            have h1 : ∑ i : Fin m, M' j i.castSucc = ∑ i : Fin m, w' (cutV (aOf i) (bOf j)) * κ i j :=
              Finset.sum_congr rfl (fun i _ => by dsimp only [M', Fin.val_castSucc]; rw [dif_pos i.isLt])
            have h2 : M' j (Fin.last m) = w' (O_idx (bOf j)) * ℓ (bOf j) := by
              dsimp only [M', Fin.val_last]; rw [dif_neg (Nat.lt_irrefl m)]
            rw [h1, h2, ← hEqB j]
          have hM'Col_lt : ∀ i : Fin m, ∑ j : Fin k, M' j i.castSucc = w (aOf i) * (-ℓ (aOf i)) := by
            intro i
            have h1 : ∑ j : Fin k, M' j i.castSucc = ∑ j : Fin k, w' (cutV (aOf i) (bOf j)) * κ i j :=
              Finset.sum_congr rfl (fun j _ => by dsimp only [M', Fin.val_castSucc]; rw [dif_pos i.isLt])
            rw [h1]
            have h2 := hEqA i
            rw [hw'_origA0 i, zero_mul, add_zero] at h2
            exact h2.symm
          have hM'Col_last : ∑ j : Fin k, M' j (Fin.last m) = S_pos w - S_neg w := by
            have htot1 : ∑ j : Fin k, ∑ i : Fin (m + 1), M' j i = S_pos w := by
              simp_rw [hM'Row]; exact hSpos_eq.symm
            rw [Finset.sum_comm, Fin.sum_univ_castSucc] at htot1
            have hsub : ∑ i : Fin m, ∑ j : Fin k, M' j i.castSucc = S_neg w := by
              simp_rw [hM'Col_lt]; exact hSneg_eq.symm
            linarith
          have hNegLePos : S_neg w ≤ S_pos w := by
            have hnn : 0 ≤ ∑ j : Fin k, M' j (Fin.last m) :=
              Finset.sum_nonneg (fun j _ => hM'NN j (Fin.last m))
            linarith
          have hM'Col : ∀ i : Fin (m + 1), ∑ j : Fin k, M' j i = colW i := by
            intro i; dsimp only [colW]; split_ifs with hi
            · exact hM'Col_lt ⟨i.val, hi⟩
            · have := i.isLt
              have hieq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
              rw [hieq]; exact hM'Col_last
          have hM'Anti : ∀ j₁ j₂ i₁ i₂, j₁ < j₂ → i₂ < i₁ → M' j₁ i₁ = 0 ∨ M' j₂ i₂ = 0 := by
            intro j₁ j₂ i₁ i₂ hj hi
            by_cases hm1 : M' j₁ i₁ = 0
            · exact Or.inl hm1
            · right; by_contra hm2
              have hMemL : ∀ (j : Fin k) (i : Fin (m + 1)), M' j i ≠ 0 → (j.val, i.val) ∈ L := by
                intro j i hmnz
                have hw'nz : w' (ν_pos t (j.val, i.val)) ≠ 0 := by
                  dsimp only [ν_pos]; rw [dif_pos j.isLt]
                  dsimp only [M'] at hmnz
                  split_ifs at hmnz with him
                  · rw [dif_pos him]; exact left_ne_zero_of_mul hmnz
                  · rw [dif_neg him]; exact left_ne_zero_of_mul hmnz
                have hzq : ν_pos t (j.val, i.val) ∈
                    zhTetFinset (listToTet4 (L.map (ν_pos t) ++ (Z_of t).map O_idx)) := by
                  by_contra hni; exact hw'nz (hw'.2.2 _ hni)
                rw [hq_fs, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hzq
                rcases hzq with hzL | hzZ
                · rcases List.mem_map.mp hzL with ⟨p, hp, heqp⟩
                  have hbp := hgp_mem_bounds rfl hL p hp
                  have hpeq := hNuPos_inj ht (by omega) (by omega) j.isLt (by omega) heqp
                  rwa [← hpeq]
                · exfalso
                  rcases List.mem_map.mp hzZ with ⟨zv, hzv, heqz⟩
                  have hsp := hNuPos_spec ht j.isLt (show i.val ≤ m by omega)
                  split_ifs at hsp with hlt
                  · obtain ⟨r, _, hcv, _, _⟩ := hsp; rw [hcv] at heqz; exact hCO_ne r zv heqz.symm
                  · have heq2 := hO_inj (heqz.trans hsp.1)
                    have h1 := hb_gt0 j; have h2 := ((hZm zv).mp hzv).2
                    dsimp [bOf] at h1; rw [← heq2] at h1; linarith
              exact hgp_chain _ 0 0 _ _ rfl L hL (j₁.val, i₁.val) (hMemL j₁ i₁ hm1)
                (j₂.val, i₂.val) (hMemL j₂ i₂ hm2) ⟨Fin.lt_def.mp hj, Fin.lt_def.mp hi⟩
          have hRowNN : ∀ j, 0 ≤ rowW j := fun j => mul_nonneg (hw_mem.1 _) (le_of_lt (hb_gt0 j))
          have hColNN : ∀ i, 0 ≤ colW i := by
            intro i; rw [← hM'Col i]; exact Finset.sum_nonneg (fun j _ => hM'NN j i)
          have hTotEq : ∑ j, rowW j = ∑ i, colW i := by
            simp_rw [← hM'Row, ← hM'Col]; exact Finset.sum_comm
          have hUniq := (hNWEngine rowW colW hRowNN hColNN hTotEq).2.2.2.2 M' hM'NN hM'Row hM'Col hM'Anti
          set Q_hat : ℕ → ℝ := fun J => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < J), rowW j
          set P_hat : ℕ → ℝ := fun I => ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < I), colW i
          have hQhat_j : ∀ j : Fin k, Q_hat j.val = Q_lt w (bOf j) ∧ Q_hat (j.val + 1) = Q_le w (bOf j) := by
            intro j
            have hlt : Q_hat j.val = Q_lt w (bOf j) := (hQlt_eq j).symm
            have hfl : Finset.univ.filter (fun j' : Fin k => j'.val < j.val + 1) =
                insert j (Finset.univ.filter (fun j' : Fin k => j'.val < j.val)) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [Q_hat, Q_le]; rw [hfl, Finset.sum_insert (by simp), hq_wt_bOf]; linarith
          have hPhat_i : ∀ i : Fin m, P_hat i.val = P_lt w (aOf i) ∧ P_hat (i.val + 1) = P_le w (aOf i) := by
            intro i
            have hlt : P_hat i.val = P_lt w (aOf i) := by
              rw [hPlt_eq i]; dsimp only [P_hat]
              refine Finset.sum_bij (fun x hx => ⟨x.val, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩)
                (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
                (fun x₁ _ x₂ _ h => by simp only [Fin.ext_iff] at h ⊢; exact h)
                (fun y hy => ⟨y.castSucc, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hy ⊢; exact hy,
                  Fin.ext (Fin.val_castSucc y)⟩)
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  dsimp only [colW]; rw [dif_pos (lt_trans hx i.isLt)])
            have hfl : Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < i.val + 1) =
                insert i.castSucc (Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < i.val)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_castSucc]; omega
            refine ⟨hlt, ?_⟩
            dsimp only [P_hat, P_le]; rw [hfl, Finset.sum_insert (by simp), hp_wt_aOf]
            have hcw : colW i.castSucc = w (aOf i) * (-ℓ (aOf i)) := by
              dsimp only [colW, Fin.val_castSucc]; rw [dif_pos i.isLt]
            linarith
          have hPhat_m : P_hat m = S_neg w ∧ P_hat (m + 1) = S_pos w := by
            have hm1 : P_hat (m + 1) = S_pos w := by
              have hcs : ∑ i : Fin (m + 1), colW i = S_pos w := by
                rw [← hTotEq]; exact hSpos_eq.symm
              rw [← hcs]; dsimp only [P_hat]
              exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
                exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi i.isLt)
            have hfl : Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < m + 1) =
                insert (Fin.last m) (Finset.univ.filter (fun i' : Fin (m + 1) => i'.val < m)) := by
              ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, Fin.val_last]; omega
            have hsp : P_hat (m + 1) = colW (Fin.last m) + P_hat m := by
              dsimp only [P_hat]; rw [hfl, Finset.sum_insert (by simp)]
            have hcl : colW (Fin.last m) = S_pos w - S_neg w := by
              dsimp only [colW, Fin.val_last]; rw [dif_neg (Nat.lt_irrefl m)]
            exact ⟨by linarith, hm1⟩
          ext z
          by_cases hzv : z ∈ V_act
          · simp only [V_act, C_act, O_act, Finset.mem_union, Finset.mem_image] at hzv
            rcases hzv with ⟨⟨i, j⟩, _, rfl⟩ | ⟨v, hv_t, rfl⟩
            · have hu := hUniq j i.castSucc
              dsimp only [M', Fin.val_castSucc] at hu
              rw [dif_pos i.isLt] at hu
              have hsc := hσ_cut_mass w i j
              rw [(hQhat_j j).1, (hQhat_j j).2, (hPhat_i i).1, (hPhat_i i).2, min_comm,
                max_comm (Q_lt w (bOf j))] at hu
              exact mul_right_cancel₀ (ne_of_gt (hκ_pos i j)) (hsc.trans hu.symm)
            · rw [← hU_azb] at hv_t
              simp only [Finset.mem_union, List.mem_toFinset] at hv_t
              rcases hv_t with (hvA | hvZ) | hvB
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvA
                rw [hw'_origA0 ⟨i, hi⟩]
                have hPle_le : P_le w (aOf ⟨i, hi⟩) ≤ S_neg w := by
                  rw [← (hPhat_i ⟨i, hi⟩).2, ← hPhat_m.1]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
                    (fun x _ _ => hColNN x)
                rw [hσ_O, if_pos (ha_lt0 ⟨i, hi⟩),
                  max_eq_left (by linarith [le_max_right (P_lt w (aOf ⟨i, hi⟩)) (S_pos w)]), mul_zero]
              · rw [hσ_O, if_neg (by linarith [((hZm v).mp hvZ).2]),
                  if_neg (by linarith [((hZm v).mp hvZ).2])]
                exact hEqZ v hvZ
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvB
                have hu := hUniq ⟨j, hj⟩ (Fin.last m)
                dsimp only [M', Fin.val_last] at hu
                rw [dif_neg (Nat.lt_irrefl m)] at hu
                have hQle_le : Q_le w (bOf ⟨j, hj⟩) ≤ S_pos w := by
                  rw [← (hQhat_j ⟨j, hj⟩).2, hSpos_eq]
                  exact Finset.sum_le_univ_sum_of_nonneg hRowNN
                rw [(hQhat_j ⟨j, hj⟩).1, (hQhat_j ⟨j, hj⟩).2, hPhat_m.1, hPhat_m.2, min_eq_left hQle_le] at hu
                rw [hσ_O, if_neg (not_lt_of_gt (hb_gt0 ⟨j, hj⟩)), if_pos (hb_gt0 ⟨j, hj⟩)]
                have hne : ℓ (bOf ⟨j, hj⟩) ≠ 0 := ne_of_gt (hb_gt0 ⟨j, hj⟩)
                apply mul_right_cancel₀ hne
                have hcancel : ((ℓ (bOf ⟨j, hj⟩))⁻¹ * max 0 (Q_le w (bOf ⟨j, hj⟩) - max (Q_lt w (bOf ⟨j, hj⟩)) (S_neg w))) *
                    ℓ (bOf ⟨j, hj⟩) = max 0 (Q_le w (bOf ⟨j, hj⟩) - max (Q_lt w (bOf ⟨j, hj⟩)) (S_neg w)) := by
                  rw [mul_comm ((ℓ (bOf ⟨j, hj⟩))⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
                exact hcancel.trans hu.symm
          · rw [hσ_out_Vact w hw_mem z hzv, hw'_out z hzv]

  
  have hLeftInv_all : ∀ w' ∈ K'.carrier, σ_inv (π₁ w') = w' := by
    rintro w' ⟨t', ht', hw'⟩
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
    rcases List.mem_map.mp ht'_em with ⟨q, hq, rfl⟩
    rw [hOrientFinset] at hw'
    exact (hTetBij ht).2 q hq w' hw'

  have hInj_K' : Set.InjOn π₁ K'.carrier := by
    intro w₁' hw₁' w₂' hw₂' heq
    calc w₁' = σ_inv (π₁ w₁') := (hLeftInv_all w₁' hw₁').symm
      _ = σ_inv (π₁ w₂') := by rw [heq]
      _ = w₂' := hLeftInv_all w₂' hw₂'

  have hImg_K' : π₁ '' K'.carrier = K.carrier := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w', ⟨t', ht', hw'⟩, rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      rcases List.mem_map.mp ht'_em with ⟨q, hq, rfl⟩
      rw [hOrientFinset] at hw'
      have hbi := ((hRawTetProps ht).2.2 q hq).2.1
      exact ⟨t, ht, hπ₁_simplex_sub (le_of_eq hbi) ⟨w', hw', rfl⟩⟩
    · rintro w ⟨t, ht, hw⟩
      obtain ⟨⟨q, hq, hσ_mem⟩, hπw⟩ := (hTetBij ht).1 w hw
      refine ⟨σ_inv w, ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq⟩, ?_⟩, hπw⟩
      rwa [hOrientFinset]

  refine ⟨K', π₁, hNe_K', hNodup_K', hCard4_K', hVcov_K', hInj_K', hImg_K', ?_⟩
  intro t' ht'
  rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
  rcases List.mem_map.mp ht'_em with ⟨q, hq, rfl⟩
  obtain ⟨hc4_q, hbi_q, hSign_q⟩ := (hRawTetProps ht).2.2 q hq
  have hSub_q : π₁ '' zhSimplexCarrier N' (zhTetFinset q) ⊆ zhSimplexCarrier K.n (zhTetFinset t) :=
    hπ₁_simplex_sub (le_of_eq hbi_q)
  have hSub_t' : π₁ '' zhSimplexCarrier K'.n (zhTetFinset (orientTetFor t q)) ⊆
      zhSimplexCarrier K.n (zhTetFinset t) := by
    change π₁ '' zhSimplexCarrier N' (zhTetFinset (orientTetFor t q)) ⊆ _
    rwa [hOrientFinset]
  have hInj_q : Set.InjOn π₁ (zhSimplexCarrier N' (zhTetFinset q)) := by
    intro w₁' hw₁' w₂' hw₂' heq
    have hm1 : w₁' ∈ K'.carrier :=
      ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq⟩, by rwa [hOrientFinset]⟩
    have hm2 : w₂' ∈ K'.carrier :=
      ⟨orientTetFor t q, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hq⟩, by rwa [hOrientFinset]⟩
    exact hInj_K' hm1 hm2 heq
  have hDetNe :
      (let p : (Fin K.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
       let q₀ := p (π₁ (Pi.single q.1 1))
       let q₁ := p (π₁ (Pi.single q.2.1 1))
       let q₂ := p (π₁ (Pi.single q.2.2.1 1))
       let q₃ := p (π₁ (Pi.single q.2.2.2 1))
       det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) ≠ 0) :=
    hDet3NeZero π₁ q t hc4_q (hCard4 t ht) hSub_q hInj_q
  have hDetPos := hOrientDetPos t q hDetNe
  refine ⟨t, ht, ⟨hSub_t', hDetPos⟩, ?_⟩
  rcases hSign_q with hle | hge
  · left
    intro w' hw'
    change w' ∈ zhSimplexCarrier N' (zhTetFinset (orientTetFor t q)) at hw'
    rw [hOrientFinset] at hw'
    exact hπ₁_sign_neg hle w' hw'
  · right
    intro w' hw'
    change w' ∈ zhSimplexCarrier N' (zhTetFinset (orientTetFor t q)) at hw'
    rw [hOrientFinset] at hw'
    exact hπ₁_sign_pos hge w' hw'


theorem pecs_pos_refinement_transfers_coherent_orient : ∀ (M M' : ZHCombMan3) (π : (Fin M'.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ a b c : Fin M.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      (M'.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ M'.tets, (zhTetFinset t').card = 4) →
      Set.InjOn π M'.carrier →
      (∀ t' ∈ M'.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π t' t) →
      ∀ t₁' ∈ M'.tets, ∀ t₂' ∈ M'.tets, t₁' ≠ t₂' → ∀ a b c : Fin M'.n,
        ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) :=
by
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
    fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
    fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
    fun _ _ _ => by simp [BraidClosure.mkR3]

  have hNodupMapNe : ∀ {α β : Type} (L : List α) (f : α → β) (x y : α),
      (L.map f).Nodup → x ∈ L → y ∈ L → x ≠ y → f x ≠ f y := by
    intro α β L f x y hNodup hx hy hne hfeq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < (L.map f).length := by simp [hi]
    have hj' : j < (L.map f).length := by simp [hj]
    have hget : (L.map f)[i]'hi' = (L.map f)[j]'hj' := by simp [hfeq]
    have hij : i = j := (List.Nodup.getElem_inj_iff hNodup).mp hget
    subst hij
    exact hne rfl

  have hSumFour : ∀ {m : ℕ} (q₀ q₁ q₂ q₃ : Fin m) (s : Finset (Fin m)) (f : Fin m → ℝ),
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₀ ≠ q₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      s = {q₀, q₁, q₂, q₃} →
      (∀ q : Fin m, q ∉ s → f q = 0) →
      (∑ q : Fin m, f q) = f q₀ + f q₁ + f q₂ + f q₃ := by
    intro m q₀ q₁ q₂ q₃ s f h01 h02 h03 h12 h13 h23 hs hzero
    have hsub : (∑ q : Fin m, f q) = ∑ q ∈ s, f q :=
      (Finset.sum_subset (Finset.subset_univ s) (fun q _ hq => hzero q hq)).symm
    rw [hsub, hs]
    have hm0 : q₀ ∉ ({q₁, q₂, q₃} : Finset (Fin m)) := by simp [h01, h02, h03]
    have hm1 : q₁ ∉ ({q₂, q₃} : Finset (Fin m)) := by simp [h12, h13]
    have hm2 : q₂ ∉ ({q₃} : Finset (Fin m)) := by simp [h23]
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
    ring

  have hCard4Dist : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro m ⟨q₀, q₁, q₂, q₃⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({q₀, q₂, q₃} : Finset (Fin m)) = {q₀, q₀, q₂, q₃} := by ext z; simp
      rw [← hsub] at h4
      have hle : ({q₀, q₂, q₃} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · have hsub : ({q₀, q₁, q₃} : Finset (Fin m)) = {q₀, q₁, q₀, q₃} := by ext z; simp; tauto
      rw [← hsub] at h4
      have hle : ({q₀, q₁, q₃} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · have hsub : ({q₀, q₁, q₂} : Finset (Fin m)) = {q₀, q₁, q₂, q₀} := by ext z; simp; tauto
      rw [← hsub] at h4
      have hle : ({q₀, q₁, q₂} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · have hsub : ({q₀, q₁, q₃} : Finset (Fin m)) = {q₀, q₁, q₁, q₃} := by ext z; simp
      rw [← hsub] at h4
      have hle : ({q₀, q₁, q₃} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · have hsub : ({q₀, q₁, q₂} : Finset (Fin m)) = {q₀, q₁, q₂, q₁} := by ext z; simp; tauto
      rw [← hsub] at h4
      have hle : ({q₀, q₁, q₂} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · have hsub : ({q₀, q₁, q₂} : Finset (Fin m)) = {q₀, q₁, q₂, q₂} := by ext z; simp
      rw [← hsub] at h4
      have hle : ({q₀, q₁, q₂} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
      omega

  have hFourDist : ∀ {α : Type} (f : α → R3) (q₀ q₁ q₂ q₃ : α),
      det3Vec (f q₁ - f q₀) (f q₂ - f q₀) (f q₃ - f q₀) ≠ 0 →
      q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₀ ≠ q₃ ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
    intro α f q₀ q₁ q₂ q₃ hdet
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> apply hdet <;>
      simp only [det3Vec, PiLp.sub_apply] <;> ring

  have hSingle_nn : ∀ {m : ℕ} (v i : Fin m),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin m → ℝ) i := by
    intro m v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {m : ℕ} (v : Fin m),
      ∑ i : Fin m, (Pi.single v (1 : ℝ) : Fin m → ℝ) i = 1 := by
    intro m v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimpSingle : ∀ {m : ℕ} {s : Finset (Fin m)} {v : Fin m},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hCombInSimplex : ∀ {m : ℕ} {s : Finset (Fin m)} {v₀ v₁ v₂ v₃ : Fin m}
      {c₀ c₁ c₂ c₃ : ℝ},
      v₀ ∈ s → v₁ ∈ s → v₂ ∈ s → v₃ ∈ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      (c₀ • Pi.single v₀ (1 : ℝ) + c₁ • Pi.single v₁ (1 : ℝ) +
        c₂ • Pi.single v₂ (1 : ℝ) + c₃ • Pi.single v₃ (1 : ℝ) : Fin m → ℝ) ∈
        zhSimplexCarrier m s := by
    intro m s v₀ v₁ v₂ v₃ c₀ c₁ c₂ c₃ hv₀ hv₁ hv₂ hv₃ hc₀ hc₁ hc₂ hc₃ hcsum
    have hs₀ := hSimpSingle hv₀
    have hs₁ := hSimpSingle hv₁
    have hs₂ := hSimpSingle hv₂
    have hs₃ := hSimpSingle hv₃
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc₀ (hs₀.1 i))
        (mul_nonneg hc₁ (hs₁.1 i))) (mul_nonneg hc₂ (hs₂.1 i))) (mul_nonneg hc₃ (hs₃.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hs₀.2.1, hs₁.2.1, hs₂.2.1, hs₃.2.1, mul_one]
      exact hcsum
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hs₀.2.2 i hi, hs₁.2.2 i hi, hs₂.2.2 i hi, hs₃.2.2 i hi, mul_zero, add_zero]

  have hFaceSign : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m)
      (x : Fin m → R3),
      zhTetHasOrientedFace t a b c = true →
      ∃ d : Fin m,
        zhTetFinset t = {a, b, c, d} ∧
        det3Vec (x b - x a) (x c - x a) (x d - x a) =
          - det3Vec (x t.2.1 - x t.1) (x t.2.2.1 - x t.1) (x t.2.2.2 - x t.1) := by
    rintro m ⟨q₀, q₁, q₂, q₃⟩ a b c x hFace
    unfold zhTetHasOrientedFace zhEvenCycle3 at hFace
    simp only [Bool.or_eq_true, decide_eq_true_iff] at hFace
    rcases hFace with ((c1 | c2) | c3) | c4
    · refine ⟨q₀, ?_, ?_⟩
      · rcases c1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext z; simp [zhTetFinset]; tauto)
      · rcases c1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [det3Vec, PiLp.sub_apply]; ring)
    · refine ⟨q₁, ?_, ?_⟩
      · rcases c2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext z; simp [zhTetFinset]; tauto)
      · rcases c2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [det3Vec, PiLp.sub_apply]; ring)
    · refine ⟨q₂, ?_, ?_⟩
      · rcases c3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext z; simp [zhTetFinset]; tauto)
      · rcases c3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [det3Vec, PiLp.sub_apply]; ring)
    · refine ⟨q₃, ?_, ?_⟩
      · rcases c4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext z; simp [zhTetFinset]; tauto)
      · rcases c4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [det3Vec, PiLp.sub_apply]; ring)

  have hEvenDichot : ∀ {m : ℕ} (x y z v₀ v₁ v₂ : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      ({x, y, z} : Finset (Fin m)) = {v₀, v₁, v₂} →
      zhEvenCycle3 x y z v₀ v₁ v₂ = true ∨ zhEvenCycle3 x y z v₀ v₂ v₁ = true := by
    intro m x y z v₀ v₁ v₂ hv01 hv02 hv12 hset
    have hm0 : v₀ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hset]; simp
    have hm1 : v₁ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hset]; simp
    have hm2 : v₂ ∈ ({x, y, z} : Finset (Fin m)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    unfold zhEvenCycle3
    simp only [decide_eq_true_iff]
    rcases hm0 with rfl | rfl | rfl <;>
      rcases hm1 with rfl | rfl | rfl <;>
      rcases hm2 with rfl | rfl | rfl <;>
      (try contradiction) <;> simp

  have hFaceDichot : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (v₀ v₁ v₂ u : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      u ∉ ({v₀, v₁, v₂} : Finset (Fin m)) →
      zhTetFinset t = {v₀, v₁, v₂, u} →
      zhTetHasOrientedFace t v₀ v₁ v₂ = true ∨ zhTetHasOrientedFace t v₀ v₂ v₁ = true := by
    rintro m ⟨q₀, q₁, q₂, q₃⟩ v₀ v₁ v₂ u hv01 hv02 hv12 hu_not hset
    have huv0 : u ≠ v₀ := fun h => hu_not (by simp [h])
    have huv1 : u ≠ v₁ := fun h => hu_not (by simp [h])
    have huv2 : u ≠ v₂ := fun h => hu_not (by simp [h])
    have hc4 : (zhTetFinset (q₀, q₁, q₂, q₃)).card = 4 := by
      rw [hset]
      have hn0 : v₀ ∉ ({v₁, v₂, u} : Finset (Fin m)) := by simp [hv01, hv02, huv0.symm]
      have hn1 : v₁ ∉ ({v₂, u} : Finset (Fin m)) := by simp [hv12, huv1.symm]
      have hn2 : v₂ ∉ ({u} : Finset (Fin m)) := by simp [huv2.symm]
      rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    obtain ⟨hq01, hq02, hq03, hq12, hq13, hq23⟩ := hCard4Dist (q₀, q₁, q₂, q₃) hc4
    have hu_in : u ∈ zhTetFinset (q₀, q₁, q₂, q₃) := by rw [hset]; simp
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl | rfl | rfl
    · have h3 : ({q₁, q₂, q₃} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have h4 := Finset.ext_iff.mp hset z
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h4 hu_not ⊢
        by_cases hzu : z = u
        · subst hzu; tauto
        · tauto
      rcases hEvenDichot q₁ q₂ q₃ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hev | hod
      · left; unfold zhTetHasOrientedFace; simp [hev]
      · right; unfold zhTetHasOrientedFace; simp [hod]
    · have h3 : ({q₀, q₃, q₂} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have h4 := Finset.ext_iff.mp hset z
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h4 hu_not ⊢
        by_cases hzu : z = u
        · subst hzu; tauto
        · tauto
      rcases hEvenDichot q₀ q₃ q₂ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hev | hod
      · left; unfold zhTetHasOrientedFace; simp [hev]
      · right; unfold zhTetHasOrientedFace; simp [hod]
    · have h3 : ({q₀, q₁, q₃} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have h4 := Finset.ext_iff.mp hset z
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h4 hu_not ⊢
        by_cases hzu : z = u
        · subst hzu; tauto
        · tauto
      rcases hEvenDichot q₀ q₁ q₃ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hev | hod
      · left; unfold zhTetHasOrientedFace; simp [hev]
      · right; unfold zhTetHasOrientedFace; simp [hod]
    · have h3 : ({q₀, q₂, q₁} : Finset (Fin m)) = {v₀, v₁, v₂} := by
        ext z
        have h4 := Finset.ext_iff.mp hset z
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h4 hu_not ⊢
        by_cases hzu : z = u
        · subst hzu; tauto
        · tauto
      rcases hEvenDichot q₀ q₂ q₁ v₀ v₁ v₂ hv01 hv02 hv12 h3 with hev | hod
      · left; unfold zhTetHasOrientedFace; simp [hev]
      · right; unfold zhTetHasOrientedFace; simp [hod]

  have hDetLinComb : ∀ (A₁ A₂ A₃ u v w : R3),
      det3Vec
        (u 0 • A₁ + u 1 • A₂ + u 2 • A₃)
        (v 0 • A₁ + v 1 • A₂ + v 2 • A₃)
        (w 0 • A₁ + w 1 • A₂ + w 2 • A₃) =
      det3Vec A₁ A₂ A₃ * det3Vec u v w := by
    intro A₁ A₂ A₃ u v w
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hCramerId : ∀ (V₁ V₂ W₁ W₂ : R3),
      (- det3Vec V₁ V₂ W₂) • W₁ + (- det3Vec W₂ V₂ W₁) • V₁ + (- det3Vec V₁ W₂ W₁) • V₂ =
      (- det3Vec V₁ V₂ W₁) • W₂ := by
    intro V₁ V₂ W₁ W₂
    ext k
    fin_cases k
    · change (((-det3Vec V₁ V₂ W₂) • W₁ + (-det3Vec W₂ V₂ W₁) • V₁ +
          (-det3Vec V₁ W₂ W₁) • V₂) : R3) 0 = (((-det3Vec V₁ V₂ W₁) • W₂) : R3) 0
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change (((-det3Vec V₁ V₂ W₂) • W₁ + (-det3Vec W₂ V₂ W₁) • V₁ +
          (-det3Vec V₁ W₂ W₁) • V₂) : R3) 1 = (((-det3Vec V₁ V₂ W₁) • W₂) : R3) 1
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change (((-det3Vec V₁ V₂ W₂) • W₁ + (-det3Vec W₂ V₂ W₁) • V₁ +
          (-det3Vec V₁ W₂ W₁) • V₂) : R3) 2 = (((-det3Vec V₁ V₂ W₁) • W₂) : R3) 2
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hInterThreeApices : ∀ {m : ℕ} (s₁ s₂ : Finset (Fin m)),
      s₁.card = 4 → s₂.card = 4 → s₁ ≠ s₂ → (s₁ ∩ s₂).card = 3 →
      ∃ v₀ v₁ v₂ u₁ u₂ : Fin m,
        v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
        u₁ ∉ s₁ ∩ s₂ ∧ u₂ ∉ s₁ ∩ s₂ ∧
        u₁ ∉ ({v₀, v₁, v₂} : Finset (Fin m)) ∧
        u₂ ∉ ({v₀, v₁, v₂} : Finset (Fin m)) ∧
        u₁ ≠ u₂ ∧
        u₁ ≠ v₀ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧
        u₂ ≠ v₀ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧
        u₁ ∉ s₂ ∧ u₂ ∉ s₁ ∧
        s₁ = {v₀, v₁, v₂, u₁} ∧ s₂ = {v₀, v₁, v₂, u₂} := by
    intro m s₁ s₂ hc1 hc2 hne12 hc3
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hσ_eq⟩ := Finset.card_eq_three.mp hc3
    have hsdiff₁ : (s₁ \ (s₁ ∩ s₂)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hc1, hc3]
    have hsdiff₂ : (s₂ \ (s₁ ∩ s₂)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hc2, hc3]
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hsdiff₁
    obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hsdiff₂
    have hu₁_sdiff : u₁ ∈ s₁ \ (s₁ ∩ s₂) := by rw [hu₁_eq]; simp
    have hu₂_sdiff : u₂ ∈ s₂ \ (s₁ ∩ s₂) := by rw [hu₂_eq]; simp
    have hu₁_in : u₁ ∈ s₁ := (Finset.mem_sdiff.mp hu₁_sdiff).1
    have hu₁_not_σ : u₁ ∉ s₁ ∩ s₂ := (Finset.mem_sdiff.mp hu₁_sdiff).2
    have hu₂_in : u₂ ∈ s₂ := (Finset.mem_sdiff.mp hu₂_sdiff).1
    have hu₂_not_σ : u₂ ∉ s₁ ∩ s₂ := (Finset.mem_sdiff.mp hu₂_sdiff).2
    have hu₁_not3 : u₁ ∉ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hu₁_not_σ
    have hu₂_not3 : u₂ ∉ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hu₂_not_σ
    have hs₁_eq : s₁ = {v₀, v₁, v₂, u₁} := by
      ext z
      by_cases hz : z ∈ s₁ ∩ s₂
      · have hz3 : z ∈ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hz
        have hzs₁ : z ∈ s₁ := Finset.inter_subset_left hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
        tauto
      · constructor
        · intro hzs₁
          have hzs : z ∈ s₁ \ (s₁ ∩ s₂) := Finset.mem_sdiff.mpr ⟨hzs₁, hz⟩
          rw [hu₁_eq, Finset.mem_singleton] at hzs
          simp [hzs]
        · intro hz4
          have hz3 : z ∉ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exfalso; exact hz3 (Or.inl rfl)
          · exfalso; exact hz3 (Or.inr (Or.inl rfl))
          · exfalso; exact hz3 (Or.inr (Or.inr rfl))
          · exact hu₁_in
    have hs₂_eq : s₂ = {v₀, v₁, v₂, u₂} := by
      ext z
      by_cases hz : z ∈ s₁ ∩ s₂
      · have hz3 : z ∈ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hz
        have hzs₂ : z ∈ s₂ := Finset.inter_subset_right hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
        tauto
      · constructor
        · intro hzs₂
          have hzs : z ∈ s₂ \ (s₁ ∩ s₂) := Finset.mem_sdiff.mpr ⟨hzs₂, hz⟩
          rw [hu₂_eq, Finset.mem_singleton] at hzs
          simp [hzs]
        · intro hz4
          have hz3 : z ∉ ({v₀, v₁, v₂} : Finset (Fin m)) := hσ_eq ▸ hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exfalso; exact hz3 (Or.inl rfl)
          · exfalso; exact hz3 (Or.inr (Or.inl rfl))
          · exfalso; exact hz3 (Or.inr (Or.inr rfl))
          · exact hu₂_in
    have hu₁₂_ne : u₁ ≠ u₂ := fun heq => hne12 (by rw [hs₁_eq, hs₂_eq, heq])
    have hu₁_ne_v₀ : u₁ ≠ v₀ := fun h => hu₁_not3 (by simp [h])
    have hu₁_ne_v₁ : u₁ ≠ v₁ := fun h => hu₁_not3 (by simp [h])
    have hu₁_ne_v₂ : u₁ ≠ v₂ := fun h => hu₁_not3 (by simp [h])
    have hu₂_ne_v₀ : u₂ ≠ v₀ := fun h => hu₂_not3 (by simp [h])
    have hu₂_ne_v₁ : u₂ ≠ v₁ := fun h => hu₂_not3 (by simp [h])
    have hu₂_ne_v₂ : u₂ ≠ v₂ := fun h => hu₂_not3 (by simp [h])
    have hu₁_not_s₂ : u₁ ∉ s₂ := fun h => hu₁_not_σ (Finset.mem_inter.mpr ⟨hu₁_in, h⟩)
    have hu₂_not_s₁ : u₂ ∉ s₁ := fun h => hu₂_not_σ (Finset.mem_inter.mpr ⟨h, hu₂_in⟩)
    exact ⟨v₀, v₁, v₂, u₁, u₂, hv01, hv02, hv12, hu₁_not_σ, hu₂_not_σ, hu₁_not3, hu₂_not3,
      hu₁₂_ne, hu₁_ne_v₀, hu₁_ne_v₁, hu₁_ne_v₂, hu₂_ne_v₀, hu₂_ne_v₁, hu₂_ne_v₂,
      hu₁_not_s₂, hu₂_not_s₁, hs₁_eq, hs₂_eq⟩

  intro M M' π hNodup_M hCard4_M hNoClash_M hNodup_M' _hCard4_M' hInj_π hRefPos
    t₁' ht₁' t₂' ht₂' hne' a b c ⟨hFace₁, hFace₂⟩

  let coordProj : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → ((Fin M.n → ℝ) →ₗ[ℝ] R3) :=
    fun t => {
      toFun := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
    }

  have hProjInj : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 →
      ∀ w₁ ∈ zhSimplexCarrier M.n (zhTetFinset t),
      ∀ w₂ ∈ zhSimplexCarrier M.n (zhTetFinset t),
        coordProj t w₁ = coordProj t w₂ → w₁ = w₂ := by
    intro t ht4 w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist t ht4
    have hc0 : (coordProj t w₁) 0 = (coordProj t w₂) 0 := congrArg (fun v : R3 => v 0) heq
    have hc1 : (coordProj t w₁) 1 = (coordProj t w₂) 1 := congrArg (fun v : R3 => v 1) heq
    have hc2 : (coordProj t w₁) 2 = (coordProj t w₂) 2 := congrArg (fun v : R3 => v 2) heq
    dsimp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk] at hc0 hc1 hc2
    rw [hMkR3_0, hMkR3_0] at hc0
    rw [hMkR3_1, hMkR3_1] at hc1
    rw [hMkR3_2, hMkR3_2] at hc2
    have hs₁ : w₁ t.1 + w₁ t.2.1 + w₁ t.2.2.1 + w₁ t.2.2.2 = 1 := by
      rw [← hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t) w₁
        hd01 hd02 hd03 hd12 hd13 hd23 rfl hw₁.2.2, hw₁.2.1]
    have hs₂ : w₂ t.1 + w₂ t.2.1 + w₂ t.2.2.1 + w₂ t.2.2.2 = 1 := by
      rw [← hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t) w₂
        hd01 hd02 hd03 hd12 hd13 hd23 rfl hw₂.2.2, hw₂.2.1]
    have ht0 : w₁ t.1 = w₂ t.1 := by linarith
    funext j
    by_cases hj0 : j = t.1
    · subst hj0; exact ht0
    · by_cases hj1 : j = t.2.1
      · subst hj1; exact hc0
      · by_cases hj2 : j = t.2.2.1
        · subst hj2; exact hc1
        · by_cases hj3 : j = t.2.2.2
          · subst hj3; exact hc2
          · have hnj : j ∉ zhTetFinset t := by
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                hj0, hj1, hj2, hj3, or_self, not_false_eq_true]
            rw [hw₁.2.2 j hnj, hw₂.2.2 j hnj]

  have hDiffBasis : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 →
      ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
      ∀ w₀ ∈ zhSimplexCarrier M.n (zhTetFinset t),
        let δ : R3 := coordProj t w - coordProj t w₀
        w - w₀ =
          δ 0 • (Pi.single t.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
          δ 1 • (Pi.single t.2.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
          δ 2 • (Pi.single t.2.2.2 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) := by
    intro t ht4 w hw w₀ hw₀
    obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist t ht4
    have hsw : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      rw [← hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t) w
        hd01 hd02 hd03 hd12 hd13 hd23 rfl hw.2.2, hw.2.1]
    have hsw₀ : w₀ t.1 + w₀ t.2.1 + w₀ t.2.2.1 + w₀ t.2.2.2 = 1 := by
      rw [← hSumFour t.1 t.2.1 t.2.2.1 t.2.2.2 (zhTetFinset t) w₀
        hd01 hd02 hd03 hd12 hd13 hd23 rfl hw₀.2.2, hw₀.2.1]
    intro δ
    have hδ0 : δ 0 = w t.2.1 - w₀ t.2.1 := by
      simp only [δ, PiLp.sub_apply, coordProj, LinearMap.coe_mk, AddHom.coe_mk, hMkR3_0]
    have hδ1 : δ 1 = w t.2.2.1 - w₀ t.2.2.1 := by
      simp only [δ, PiLp.sub_apply, coordProj, LinearMap.coe_mk, AddHom.coe_mk, hMkR3_1]
    have hδ2 : δ 2 = w t.2.2.2 - w₀ t.2.2.2 := by
      simp only [δ, PiLp.sub_apply, coordProj, LinearMap.coe_mk, AddHom.coe_mk, hMkR3_2]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ0, hδ1, hδ2]
    by_cases hj0 : j = t.1
    · subst hj0
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd01, Pi.single_eq_of_ne hd02,
        Pi.single_eq_of_ne hd03]
      linarith
    · by_cases hj1 : j = t.2.1
      · subst hj1
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd01.symm, Pi.single_eq_of_ne hd12,
          Pi.single_eq_of_ne hd13]
        ring
      · by_cases hj2 : j = t.2.2.1
        · subst hj2
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd02.symm, Pi.single_eq_of_ne hd12.symm,
            Pi.single_eq_of_ne hd23]
          ring
        · by_cases hj3 : j = t.2.2.2
          · subst hj3
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd03.symm,
              Pi.single_eq_of_ne hd13.symm, Pi.single_eq_of_ne hd23.symm]
            ring
          · have hnj : j ∉ zhTetFinset t := by
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                hj0, hj1, hj2, hj3, or_self, not_false_eq_true]
            rw [hw.2.2 j hnj, hw₀.2.2 j hnj]
            simp only [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1,
              Pi.single_eq_of_ne hj2, Pi.single_eq_of_ne hj3]
            ring

  obtain ⟨t₁, ht₁, hSub₁, hPos₁⟩ := hRefPos t₁' ht₁'
  obtain ⟨t₂, ht₂, hSub₂, hPos₂⟩ := hRefPos t₂' ht₂'

  let x₁ : Fin M'.n → R3 := fun q => coordProj t₁ (π (Pi.single q 1))
  let x₂ : Fin M'.n → R3 := fun q => coordProj t₂ (π (Pi.single q 1))

  have hBase₁ : 0 < det3Vec (x₁ t₁'.2.1 - x₁ t₁'.1) (x₁ t₁'.2.2.1 - x₁ t₁'.1)
      (x₁ t₁'.2.2.2 - x₁ t₁'.1) := hPos₁
  have hBase₂ : 0 < det3Vec (x₂ t₂'.2.1 - x₂ t₂'.1) (x₂ t₂'.2.2.1 - x₂ t₂'.1)
      (x₂ t₂'.2.2.2 - x₂ t₂'.1) := hPos₂

  obtain ⟨d₁', hSet₁', hSign₁⟩ := hFaceSign t₁' a b c x₁ hFace₁
  obtain ⟨d₂', hSet₂', hSign₂⟩ := hFaceSign t₂' a b c x₂ hFace₂

  have hNeg₁ : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁' - x₁ a) < 0 := by
    linarith [hBase₁, hSign₁]
  have hNeg₂ : det3Vec (x₂ b - x₂ a) (x₂ c - x₂ a) (x₂ d₂' - x₂ a) < 0 := by
    linarith [hBase₂, hSign₂]

  obtain ⟨hab, hac, had₁', hbc, hbd₁', hcd₁'⟩ := hFourDist x₁ a b c d₁' (ne_of_lt hNeg₁)
  obtain ⟨_, _, had₂', _, hbd₂', hcd₂'⟩ := hFourDist x₂ a b c d₂' (ne_of_lt hNeg₂)

  have hSetNe' : zhTetFinset t₁' ≠ zhTetFinset t₂' :=
    hNodupMapNe M'.tets zhTetFinset t₁' t₂' hNodup_M' ht₁' ht₂' hne'
  have hd₁₂_ne : d₁' ≠ d₂' := fun heq => hSetNe' (by rw [hSet₁', hSet₂', heq])

  have ha_in₁ : a ∈ zhTetFinset t₁' := by
    rw [hSet₁']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have hb_in₁ : b ∈ zhTetFinset t₁' := by
    rw [hSet₁']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hc_in₁ : c ∈ zhTetFinset t₁' := by
    rw [hSet₁']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hd₁_in₁ : d₁' ∈ zhTetFinset t₁' := by
    rw [hSet₁']; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have ha_in₂ : a ∈ zhTetFinset t₂' := by
    rw [hSet₂']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have hb_in₂ : b ∈ zhTetFinset t₂' := by
    rw [hSet₂']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hc_in₂ : c ∈ zhTetFinset t₂' := by
    rw [hSet₂']; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hd₂_in₂ : d₂' ∈ zhTetFinset t₂' := by
    rw [hSet₂']; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]

  by_cases hEq_t : t₁ = t₂
  · 
    subst hEq_t
    have hNeg₂' : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₂' - x₁ a) < 0 := hNeg₂
    let V₁ : R3 := x₁ b - x₁ a
    let V₂ : R3 := x₁ c - x₁ a
    let W₁ : R3 := x₁ d₁' - x₁ a
    let W₂ : R3 := x₁ d₂' - x₁ a
    let D₁ : ℝ := - det3Vec V₁ V₂ W₁
    let D₂ : ℝ := - det3Vec V₁ V₂ W₂
    let α₁ : ℝ := - det3Vec W₂ V₂ W₁
    let α₂ : ℝ := - det3Vec V₁ W₂ W₁
    have hD₁_pos : 0 < D₁ := by dsimp only [D₁, V₁, V₂, W₁]; linarith [hNeg₁]
    have hD₂_pos : 0 < D₂ := by dsimp only [D₂, V₁, V₂, W₂]; linarith [hNeg₂']
    have hCramerPoly : D₂ • W₁ + α₁ • V₁ + α₂ • V₂ = D₁ • W₂ :=
      hCramerId V₁ V₂ W₁ W₂
    let M_bd : ℝ := 1 + D₁ + D₂ + |α₁| + |α₂|
    have hM_bd_gt1 : 1 < M_bd := by
      dsimp only [M_bd]
      linarith [hD₁_pos, hD₂_pos, abs_nonneg α₁, abs_nonneg α₂]
    have h6M_pos : 0 < 6 * M_bd := by linarith
    let η : ℝ := 1 / (6 * M_bd)
    have hη_pos : 0 < η := one_div_pos.mpr h6M_pos
    have hηM : η * M_bd = 1 / 6 := by
      dsimp only [η]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < M_bd)]
    let c₁₀ : ℝ := 1 / 3 - η * (D₂ + α₁ + α₂)
    let c₁₁ : ℝ := 1 / 3 + η * α₁
    let c₁₂ : ℝ := 1 / 3 + η * α₂
    let c₁₃ : ℝ := η * D₂
    let c₂₀ : ℝ := 1 / 3 - η * D₁
    let c₂₁ : ℝ := 1 / 3
    let c₂₂ : ℝ := 1 / 3
    let c₂₃ : ℝ := η * D₁
    have hc₁₀_nn : 0 ≤ c₁₀ := by
      have hbd : D₂ + α₁ + α₂ < M_bd := by
        dsimp only [M_bd]
        linarith [hD₁_pos, le_abs_self α₁, le_abs_self α₂]
      have hmul : η * (D₂ + α₁ + α₂) < 1 / 6 := by
        calc η * (D₂ + α₁ + α₂) < η * M_bd := mul_lt_mul_of_pos_left hbd hη_pos
          _ = 1 / 6 := hηM
      dsimp only [c₁₀]
      linarith
    have hc₁₁_nn : 0 ≤ c₁₁ := by
      have hbd : -M_bd < α₁ := by
        dsimp only [M_bd]
        linarith [hD₁_pos, hD₂_pos, neg_le_abs α₁, abs_nonneg α₂]
      have hmul : -(1 / 6 : ℝ) < η * α₁ := by
        calc -(1 / 6 : ℝ) = -(η * M_bd) := by rw [hηM]
          _ = η * (-M_bd) := by ring
          _ < η * α₁ := mul_lt_mul_of_pos_left hbd hη_pos
      dsimp only [c₁₁]
      linarith
    have hc₁₂_nn : 0 ≤ c₁₂ := by
      have hbd : -M_bd < α₂ := by
        dsimp only [M_bd]
        linarith [hD₁_pos, hD₂_pos, abs_nonneg α₁, neg_le_abs α₂]
      have hmul : -(1 / 6 : ℝ) < η * α₂ := by
        calc -(1 / 6 : ℝ) = -(η * M_bd) := by rw [hηM]
          _ = η * (-M_bd) := by ring
          _ < η * α₂ := mul_lt_mul_of_pos_left hbd hη_pos
      dsimp only [c₁₂]
      linarith
    have hc₁₃_pos : 0 < c₁₃ := mul_pos hη_pos hD₂_pos
    have hc₂₀_nn : 0 ≤ c₂₀ := by
      have hbd : D₁ < M_bd := by
        dsimp only [M_bd]
        linarith [hD₂_pos, abs_nonneg α₁, abs_nonneg α₂]
      have hmul : η * D₁ < 1 / 6 := by
        calc η * D₁ < η * M_bd := mul_lt_mul_of_pos_left hbd hη_pos
          _ = 1 / 6 := hηM
      dsimp only [c₂₀]
      linarith
    have hc₂₃_pos : 0 < c₂₃ := mul_pos hη_pos hD₁_pos
    let z₁ : Fin M'.n → ℝ :=
      c₁₀ • Pi.single a 1 + c₁₁ • Pi.single b 1 + c₁₂ • Pi.single c 1 + c₁₃ • Pi.single d₁' 1
    let z₂ : Fin M'.n → ℝ :=
      c₂₀ • Pi.single a 1 + c₂₁ • Pi.single b 1 + c₂₂ • Pi.single c 1 + c₂₃ • Pi.single d₂' 1
    have hz₁_simp : z₁ ∈ zhSimplexCarrier M'.n (zhTetFinset t₁') :=
      hCombInSimplex ha_in₁ hb_in₁ hc_in₁ hd₁_in₁
        hc₁₀_nn hc₁₁_nn hc₁₂_nn (le_of_lt hc₁₃_pos)
        (by dsimp only [c₁₀, c₁₁, c₁₂, c₁₃]; ring)
    have hz₂_simp : z₂ ∈ zhSimplexCarrier M'.n (zhTetFinset t₂') :=
      hCombInSimplex ha_in₂ hb_in₂ hc_in₂ hd₂_in₂
        hc₂₀_nn (by norm_num) (by norm_num) (le_of_lt hc₂₃_pos)
        (by dsimp only [c₂₀, c₂₁, c₂₂, c₂₃]; ring)
    have hz₁₂_ne : z₁ ≠ z₂ := by
      intro hz_eq
      have heval : z₁ d₁' = z₂ d₁' := congrFun hz_eq d₁'
      have hz₁_d : z₁ d₁' = c₁₃ := by
        simp only [z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne had₁'.symm, Pi.single_eq_of_ne hbd₁'.symm,
          Pi.single_eq_of_ne hcd₁'.symm]
        ring
      have hz₂_d : z₂ d₁' = 0 := by
        simp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne had₁'.symm, Pi.single_eq_of_ne hbd₁'.symm,
          Pi.single_eq_of_ne hcd₁'.symm, Pi.single_eq_of_ne hd₁₂_ne]
        ring
      linarith [hc₁₃_pos, heval, hz₁_d, hz₂_d]
    let L₁ : (Fin M'.n → ℝ) →ₗ[ℝ] R3 := (coordProj t₁).comp π
    have hL₁_single : ∀ q : Fin M'.n, L₁ (Pi.single q 1) = x₁ q := fun _ => rfl
    have hLz₁ : L₁ z₁ = (1 / 3 : ℝ) • (x₁ a + x₁ b + x₁ c) +
        η • (D₂ • W₁ + α₁ • V₁ + α₂ • V₂) := by
      dsimp only [z₁]
      simp only [map_add, map_smul, hL₁_single]
      ext k
      simp only [c₁₀, c₁₁, c₁₂, c₁₃, V₁, V₂, W₁, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hLz₂ : L₁ z₂ = (1 / 3 : ℝ) • (x₁ a + x₁ b + x₁ c) + η • (D₁ • W₂) := by
      dsimp only [z₂]
      simp only [map_add, map_smul, hL₁_single]
      ext k
      simp only [c₂₀, c₂₁, c₂₂, c₂₃, W₂, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hProj_eq : coordProj t₁ (π z₁) = coordProj t₁ (π z₂) := by
      change L₁ z₁ = L₁ z₂
      rw [hLz₁, hCramerPoly, hLz₂]
    have hπz₁ : π z₁ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := hSub₁ ⟨z₁, hz₁_simp, rfl⟩
    have hπz₂ : π z₂ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := hSub₂ ⟨z₂, hz₂_simp, rfl⟩
    have hπ_eq : π z₁ = π z₂ := hProjInj t₁ (hCard4_M t₁ ht₁) (π z₁) hπz₁ (π z₂) hπz₂ hProj_eq
    exact hz₁₂_ne (hInj_π ⟨t₁', ht₁', hz₁_simp⟩ ⟨t₂', ht₂', hz₂_simp⟩ hπ_eq)

  · 
    let w_a : Fin M.n → ℝ := π (Pi.single a 1)
    let w_b : Fin M.n → ℝ := π (Pi.single b 1)
    let w_c : Fin M.n → ℝ := π (Pi.single c 1)
    let w_d₁' : Fin M.n → ℝ := π (Pi.single d₁' 1)
    let w_d₂' : Fin M.n → ℝ := π (Pi.single d₂' 1)
    have hwa₁ : w_a ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
      hSub₁ ⟨Pi.single a 1, hSimpSingle ha_in₁, rfl⟩
    have hwb₁ : w_b ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
      hSub₁ ⟨Pi.single b 1, hSimpSingle hb_in₁, rfl⟩
    have hwc₁ : w_c ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
      hSub₁ ⟨Pi.single c 1, hSimpSingle hc_in₁, rfl⟩
    have hwd₁' : w_d₁' ∈ zhSimplexCarrier M.n (zhTetFinset t₁) :=
      hSub₁ ⟨Pi.single d₁' 1, hSimpSingle hd₁_in₁, rfl⟩
    have hwa₂ : w_a ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
      hSub₂ ⟨Pi.single a 1, hSimpSingle ha_in₂, rfl⟩
    have hwb₂ : w_b ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
      hSub₂ ⟨Pi.single b 1, hSimpSingle hb_in₂, rfl⟩
    have hwc₂ : w_c ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
      hSub₂ ⟨Pi.single c 1, hSimpSingle hc_in₂, rfl⟩
    have hwd₂' : w_d₂' ∈ zhSimplexCarrier M.n (zhTetFinset t₂) :=
      hSub₂ ⟨Pi.single d₂' 1, hSimpSingle hd₂_in₂, rfl⟩

    let σ : Finset (Fin M.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have ht₁_c4 : (zhTetFinset t₁).card = 4 := hCard4_M t₁ ht₁
    have ht₂_c4 : (zhTetFinset t₂).card = 4 := hCard4_M t₂ ht₂
    have hSet_ne12 : zhTetFinset t₁ ≠ zhTetFinset t₂ :=
      hNodupMapNe M.tets zhTetFinset t₁ t₂ hNodup_M ht₁ ht₂ hEq_t

    have hCardσ_le3 : σ.card ≤ 3 := by
      have hle4 : σ.card ≤ 4 := ht₁_c4 ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hgt3
      have h1 : σ = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : σ = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hSet_ne12 (h1.symm.trans h2)

    have hOutσ : ∀ w : Fin M.n → ℝ,
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₁) →
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₂) →
        ∀ j : Fin M.n, j ∉ σ → w j = 0 := by
      intro w hw₁ hw₂ j hj
      rw [Finset.mem_inter, not_and_or] at hj
      rcases hj with hj1 | hj2
      · exact hw₁.2.2 j hj1
      · exact hw₂.2.2 j hj2

    have hSumσ : ∀ w : Fin M.n → ℝ,
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₁) →
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₂) →
        (∑ j ∈ σ, w j) = 1 := by
      intro w hw₁ hw₂
      calc (∑ j ∈ σ, w j)
          = ∑ j : Fin M.n, w j :=
            Finset.sum_subset (Finset.subset_univ σ) (fun j _ hj => hOutσ w hw₁ hw₂ j hj)
        _ = 1 := hw₁.2.1

    have hCardσ_ne0 : σ.card ≠ 0 := by
      intro hc0
      have hEmpty : σ = ∅ := Finset.card_eq_zero.mp hc0
      have h1 := hSumσ w_a hwa₁ hwa₂
      rw [hEmpty, Finset.sum_empty] at h1
      norm_num at h1

    have hCardσ_ne1 : σ.card ≠ 1 := by
      intro hc1
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
      have hw_eq : w_b = w_a := by
        have hsa := hSumσ w_a hwa₁ hwa₂
        have hsb := hSumσ w_b hwb₁ hwb₂
        rw [hv₀, Finset.sum_singleton] at hsa hsb
        funext j
        by_cases hj : j = v₀
        · subst hj; linarith
        · have hjσ : j ∉ σ := by rw [hv₀, Finset.mem_singleton]; exact hj
          rw [hOutσ w_b hwb₁ hwb₂ j hjσ, hOutσ w_a hwa₁ hwa₂ j hjσ]
      have hx_eq : x₁ b = x₁ a := congrArg (coordProj t₁) hw_eq
      have hdet0 : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁' - x₁ a) = 0 := by
        rw [hx_eq]
        simp only [det3Vec, PiLp.sub_apply]
        ring
      linarith [hNeg₁, hdet0]

    have hCardσ_ne2 : σ.card ≠ 2 := by
      intro hc2
      obtain ⟨v₀, v₁, hv01, hv01_eq⟩ := Finset.card_eq_two.mp hc2
      have hw_diff : ∀ w : Fin M.n → ℝ,
          w ∈ zhSimplexCarrier M.n (zhTetFinset t₁) →
          w ∈ zhSimplexCarrier M.n (zhTetFinset t₂) →
          w - w_a = (w v₁ - w_a v₁) • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ)) := by
        intro w hw₁ hw₂
        have hsw := hSumσ w hw₁ hw₂
        have hsa := hSumσ w_a hwa₁ hwa₂
        rw [hv01_eq, Finset.sum_pair hv01] at hsw hsa
        ext j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj0 : j = v₀
        · subst hj0
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hv01]
          linarith
        · by_cases hj1 : j = v₁
          · subst hj1
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hv01.symm]
            ring
          · have hjσ : j ∉ σ := by
              rw [hv01_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, hj0, hj1, or_self,
                not_false_eq_true]
            rw [hOutσ w hw₁ hw₂ j hjσ, hOutσ w_a hwa₁ hwa₂ j hjσ]
            simp only [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
            ring
      let dir : R3 := coordProj t₁ (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ))
      have hxb : x₁ b - x₁ a = (w_b v₁ - w_a v₁) • dir := by
        change coordProj t₁ w_b - coordProj t₁ w_a = (w_b v₁ - w_a v₁) • dir
        rw [← map_sub, hw_diff w_b hwb₁ hwb₂, map_smul]
      have hxc : x₁ c - x₁ a = (w_c v₁ - w_a v₁) • dir := by
        change coordProj t₁ w_c - coordProj t₁ w_a = (w_c v₁ - w_a v₁) • dir
        rw [← map_sub, hw_diff w_c hwc₁ hwc₂, map_smul]
      have hdet0 : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁' - x₁ a) = 0 := by
        rw [hxb, hxc]
        simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
        ring
      linarith [hNeg₁, hdet0]

    have hCardσ_eq3 : (zhTetFinset t₁ ∩ zhTetFinset t₂).card = 3 := by
      change σ.card = 3; omega

    obtain ⟨v₀, v₁, v₂, u₁, u₂, hv01, hv02, hv12,
        hu₁_not_σ, hu₂_not_σ, hu₁_not3, hu₂_not3,
        hu₁₂_ne, hu₁_ne_v₀, hu₁_ne_v₁, hu₁_ne_v₂,
        hu₂_ne_v₀, hu₂_ne_v₁, hu₂_ne_v₂,
        hu₁_not_t₂, hu₂_not_t₁, ht₁_set, ht₂_set⟩ :=
      hInterThreeApices (zhTetFinset t₁) (zhTetFinset t₂) ht₁_c4 ht₂_c4 hSet_ne12 hCardσ_eq3

    have hDich₁ := hFaceDichot t₁ v₀ v₁ v₂ u₁ hv01 hv02 hv12 hu₁_not3 ht₁_set
    have hDich₂ := hFaceDichot t₂ v₀ v₁ v₂ u₂ hv01 hv02 hv12 hu₂_not3 ht₂_set

    let b₁ : Bool := zhTetHasOrientedFace t₁ v₀ v₁ v₂
    let b₂ : Bool := zhTetHasOrientedFace t₂ v₀ v₁ v₂
    let s₁ : ℝ := if b₁ = true then -1 else 1
    let s₂ : ℝ := if b₂ = true then -1 else 1

    have hs_prod : s₁ * s₂ = -1 := by
      cases hb₁ : b₁ <;> cases hb₂ : b₂
      · exfalso
        have hf₁ : zhTetHasOrientedFace t₁ v₀ v₂ v₁ = true := by
          rcases hDich₁ with h | h
          · rw [show zhTetHasOrientedFace t₁ v₀ v₁ v₂ = b₁ from rfl, hb₁] at h; cases h
          · exact h
        have hf₂ : zhTetHasOrientedFace t₂ v₀ v₂ v₁ = true := by
          rcases hDich₂ with h | h
          · rw [show zhTetHasOrientedFace t₂ v₀ v₁ v₂ = b₂ from rfl, hb₂] at h; cases h
          · exact h
        exact hNoClash_M t₁ ht₁ t₂ ht₂ hEq_t v₀ v₂ v₁ ⟨hf₁, hf₂⟩
      · dsimp only [s₁, s₂]; rw [hb₁, hb₂]; norm_num
      · dsimp only [s₁, s₂]; rw [hb₁, hb₂]; norm_num
      · exfalso
        exact hNoClash_M t₁ ht₁ t₂ ht₂ hEq_t v₀ v₁ v₂ ⟨hb₁, hb₂⟩

    let E : (Fin M.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (s₁ * w u₁ + s₂ * w u₂)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
    }
    let x_E : Fin M.n → R3 := fun q => E (Pi.single q 1)

    have hxE_v₀ : x_E v₀ = BraidClosure.mkR3 0 0 0 := by
      dsimp only [x_E, E, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv02.symm,
        Pi.single_eq_of_ne hu₁_ne_v₀, Pi.single_eq_of_ne hu₂_ne_v₀, mul_zero, add_zero]
    have hxE_v₁ : x_E v₁ = BraidClosure.mkR3 1 0 0 := by
      dsimp only [x_E, E, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hv12.symm,
        Pi.single_eq_of_ne hu₁_ne_v₁, Pi.single_eq_of_ne hu₂_ne_v₁, mul_zero, add_zero]
    have hxE_v₂ : x_E v₂ = BraidClosure.mkR3 0 1 0 := by
      dsimp only [x_E, E, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.single_eq_of_ne hv12, Pi.single_eq_same,
        Pi.single_eq_of_ne hu₁_ne_v₂, Pi.single_eq_of_ne hu₂_ne_v₂, mul_zero, add_zero]
    have hxE_u₁ : x_E u₁ = BraidClosure.mkR3 0 0 s₁ := by
      dsimp only [x_E, E, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.single_eq_of_ne hu₁_ne_v₁.symm, Pi.single_eq_of_ne hu₁_ne_v₂.symm,
        Pi.single_eq_same, Pi.single_eq_of_ne hu₁₂_ne.symm, mul_one, mul_zero, add_zero]
    have hxE_u₂ : x_E u₂ = BraidClosure.mkR3 0 0 s₂ := by
      dsimp only [x_E, E, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.single_eq_of_ne hu₂_ne_v₁.symm, Pi.single_eq_of_ne hu₂_ne_v₂.symm,
        Pi.single_eq_of_ne hu₁₂_ne, Pi.single_eq_same, mul_zero, mul_one, zero_add]

    have hDetStdNeg :
        det3Vec (BraidClosure.mkR3 1 0 0 - BraidClosure.mkR3 0 0 0)
          (BraidClosure.mkR3 0 1 0 - BraidClosure.mkR3 0 0 0)
          (BraidClosure.mkR3 0 0 (-1) - BraidClosure.mkR3 0 0 0) = -1 ∧
        det3Vec (BraidClosure.mkR3 0 1 0 - BraidClosure.mkR3 0 0 0)
          (BraidClosure.mkR3 1 0 0 - BraidClosure.mkR3 0 0 0)
          (BraidClosure.mkR3 0 0 1 - BraidClosure.mkR3 0 0 0) = -1 := by
      constructor <;> {
        simp only [det3Vec, PiLp.sub_apply, hMkR3_0, hMkR3_1, hMkR3_2]
        norm_num
      }

    have hEDetUnit : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : Fin M.n) (s : ℝ),
        u ∉ ({v₀, v₁, v₂} : Finset (Fin M.n)) →
        u ≠ v₀ → u ≠ v₁ → u ≠ v₂ →
        zhTetFinset t = {v₀, v₁, v₂, u} →
        s = (if zhTetHasOrientedFace t v₀ v₁ v₂ = true then -1 else 1) →
        x_E u = BraidClosure.mkR3 0 0 s →
        det3Vec (x_E t.2.1 - x_E t.1) (x_E t.2.2.1 - x_E t.1) (x_E t.2.2.2 - x_E t.1) = 1 := by
      intro t u s hu_not hu0 hu1 hu2 ht_set hs_def hxE_u
      have hDich := hFaceDichot t v₀ v₁ v₂ u hv01 hv02 hv12 hu_not ht_set
      by_cases hb : zhTetHasOrientedFace t v₀ v₁ v₂ = true
      · obtain ⟨d, hd_set, hd_det⟩ := hFaceSign t v₀ v₁ v₂ x_E hb
        have hdu : u = d := by
          have hu_mem : u ∈ ({v₀, v₁, v₂, d} : Finset (Fin M.n)) := by
            rw [← hd_set, ht_set]
            simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact absurd h hu0
          · exact absurd h hu1
          · exact absurd h hu2
          · exact h
        subst hdu
        have hs_val : s = -1 := by rw [hs_def, if_pos hb]
        rw [hxE_v₀, hxE_v₁, hxE_v₂, hxE_u, hs_val, hDetStdNeg.1] at hd_det
        linarith
      · have hb' : zhTetHasOrientedFace t v₀ v₂ v₁ = true := by
          rcases hDich with h | h
          · exact absurd h hb
          · exact h
        obtain ⟨d, hd_set, hd_det⟩ := hFaceSign t v₀ v₂ v₁ x_E hb'
        have hdu : u = d := by
          have hu_mem : u ∈ ({v₀, v₂, v₁, d} : Finset (Fin M.n)) := by
            rw [← hd_set, ht_set]
            simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact absurd h hu0
          · exact absurd h hu2
          · exact absurd h hu1
          · exact h
        subst hdu
        have hs_val : s = 1 := by rw [hs_def, if_neg hb]
        rw [hxE_v₀, hxE_v₁, hxE_v₂, hxE_u, hs_val, hDetStdNeg.2] at hd_det
        linarith

    have hUnit₁ : det3Vec (x_E t₁.2.1 - x_E t₁.1) (x_E t₁.2.2.1 - x_E t₁.1)
        (x_E t₁.2.2.2 - x_E t₁.1) = 1 :=
      hEDetUnit t₁ u₁ s₁ hu₁_not3 hu₁_ne_v₀ hu₁_ne_v₁ hu₁_ne_v₂ ht₁_set rfl hxE_u₁
    have hUnit₂ : det3Vec (x_E t₂.2.1 - x_E t₂.1) (x_E t₂.2.2.1 - x_E t₂.1)
        (x_E t₂.2.2.2 - x_E t₂.1) = 1 :=
      hEDetUnit t₂ u₂ s₂ hu₂_not3 hu₂_ne_v₀ hu₂_ne_v₁ hu₂_ne_v₂ ht₂_set rfl hxE_u₂

    have hE_diff : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        (zhTetFinset t).card = 4 →
        w_a ∈ zhSimplexCarrier M.n (zhTetFinset t) →
        ∀ q : Fin M'.n,
          π (Pi.single q 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) →
          let δ : R3 := coordProj t (π (Pi.single q 1)) - coordProj t w_a
          E (π (Pi.single q 1)) - E w_a =
            δ 0 • (x_E t.2.1 - x_E t.1) +
            δ 1 • (x_E t.2.2.1 - x_E t.1) +
            δ 2 • (x_E t.2.2.2 - x_E t.1) := by
      intro t ht4 hwa_t q hq_t
      have hdb := hDiffBasis t ht4 (π (Pi.single q 1)) hq_t w_a hwa_t
      dsimp only at hdb ⊢
      rw [← map_sub E, hdb]
      simp only [map_add, map_smul, map_sub, x_E]

    have hAmb₁_eq : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁' - E w_a) =
        det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁' - x₁ a) := by
      have hb_d := hE_diff t₁ ht₁_c4 hwa₁ b hwb₁
      have hc_d := hE_diff t₁ ht₁_c4 hwa₁ c hwc₁
      have hd_d := hE_diff t₁ ht₁_c4 hwa₁ d₁' hwd₁'
      dsimp only at hb_d hc_d hd_d
      change det3Vec (E (π (Pi.single b 1)) - E w_a) (E (π (Pi.single c 1)) - E w_a)
        (E (π (Pi.single d₁' 1)) - E w_a) = _
      rw [hb_d, hc_d, hd_d, hDetLinComb, hUnit₁, one_mul]

    have hAmb₂_eq : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂' - E w_a) =
        det3Vec (x₂ b - x₂ a) (x₂ c - x₂ a) (x₂ d₂' - x₂ a) := by
      have hb_d := hE_diff t₂ ht₂_c4 hwa₂ b hwb₂
      have hc_d := hE_diff t₂ ht₂_c4 hwa₂ c hwc₂
      have hd_d := hE_diff t₂ ht₂_c4 hwa₂ d₂' hwd₂'
      dsimp only at hb_d hc_d hd_d
      change det3Vec (E (π (Pi.single b 1)) - E w_a) (E (π (Pi.single c 1)) - E w_a)
        (E (π (Pi.single d₂' 1)) - E w_a) = _
      rw [hb_d, hc_d, hd_d, hDetLinComb, hUnit₂, one_mul]

    let D_amb1 : ℝ := det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁' - E w_a)
    let D_amb2 : ℝ := det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂' - E w_a)
    have hAmb₁_neg : D_amb1 < 0 := by dsimp only [D_amb1]; linarith [hAmb₁_eq, hNeg₁]
    have hAmb₂_neg : D_amb2 < 0 := by dsimp only [D_amb2]; linarith [hAmb₂_eq, hNeg₂]

    have hE_z0 : ∀ w : Fin M.n → ℝ,
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₁) →
        w ∈ zhSimplexCarrier M.n (zhTetFinset t₂) →
        (E w) 2 = 0 := by
      intro w hw₁ hw₂
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hMkR3_2, hOutσ w hw₁ hw₂ u₁ hu₁_not_σ, hOutσ w hw₁ hw₂ u₂ hu₂_not_σ]
      ring

    have hEwa_2 : (E w_a) 2 = 0 := hE_z0 w_a hwa₁ hwa₂
    have hEwb_2 : (E w_b) 2 = 0 := hE_z0 w_b hwb₁ hwb₂
    have hEwc_2 : (E w_c) 2 = 0 := hE_z0 w_c hwc₁ hwc₂

    have hEwd₁_2 : (E w_d₁') 2 = s₁ * w_d₁' u₁ := by
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hMkR3_2, hwd₁'.2.2 u₂ hu₂_not_t₁]
      ring
    have hEwd₂_2 : (E w_d₂') 2 = s₂ * w_d₂' u₂ := by
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hMkR3_2, hwd₂'.2.2 u₁ hu₁_not_t₂]
      ring

    let J_abc : ℝ :=
      ((E w_b) 0 - (E w_a) 0) * ((E w_c) 1 - (E w_a) 1) -
      ((E w_b) 1 - (E w_a) 1) * ((E w_c) 0 - (E w_a) 0)

    have hD1_fac : D_amb1 = J_abc * (s₁ * w_d₁' u₁) := by
      dsimp only [D_amb1, J_abc]
      simp only [det3Vec, PiLp.sub_apply, hEwa_2, hEwb_2, hEwc_2, hEwd₁_2]
      ring
    have hD2_fac : D_amb2 = J_abc * (s₂ * w_d₂' u₂) := by
      dsimp only [D_amb2, J_abc]
      simp only [det3Vec, PiLp.sub_apply, hEwa_2, hEwb_2, hEwc_2, hEwd₂_2]
      ring

    have hProd_pos : 0 < D_amb1 * D_amb2 := mul_pos_of_neg_of_neg hAmb₁_neg hAmb₂_neg
    have hProd_eq : D_amb1 * D_amb2 = - (J_abc ^ 2 * w_d₁' u₁ * w_d₂' u₂) := by
      rw [hD1_fac, hD2_fac]
      calc (J_abc * (s₁ * w_d₁' u₁)) * (J_abc * (s₂ * w_d₂' u₂))
          = (s₁ * s₂) * (J_abc ^ 2 * w_d₁' u₁ * w_d₂' u₂) := by ring
        _ = (-1) * (J_abc ^ 2 * w_d₁' u₁ * w_d₂' u₂) := by rw [hs_prod]
        _ = - (J_abc ^ 2 * w_d₁' u₁ * w_d₂' u₂) := by ring
    have hNonneg : 0 ≤ J_abc ^ 2 * w_d₁' u₁ * w_d₂' u₂ :=
      mul_nonneg (mul_nonneg (sq_nonneg J_abc) (hwd₁'.1 u₁)) (hwd₂'.1 u₂)
    linarith


theorem pecs_crease_list_and_linear_star_cones : ∀ (M : ZHCombMan3),
      IsZHOrientablePLMan3 M →
      ∃ Λ_creases : List (Fin M.n → ℝ),
        ∀ (M_aff : ZHCombMan3) (π_aff : (Fin M_aff.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
          (∀ u' : Fin M_aff.n, ∃ t' ∈ M_aff.tets, u' ∈ zhTetFinset t') →
          Set.InjOn π_aff M_aff.carrier →
          π_aff '' M_aff.carrier = M.carrier →
          (∀ t' ∈ M_aff.tets, ∃ t ∈ M.tets,
            π_aff '' zhSimplexCarrier M_aff.n (zhTetFinset t') ⊆
              zhSimplexCarrier M.n (zhTetFinset t)) →
          (∀ ℓ ∈ Λ_creases, ∀ t' ∈ M_aff.tets,
            (∀ w' ∈ zhSimplexCarrier M_aff.n (zhTetFinset t'), pecsLinEval ℓ (π_aff w') ≤ 0) ∨
            (∀ w' ∈ zhSimplexCarrier M_aff.n (zhTetFinset t'), 0 ≤ pecsLinEval ℓ (π_aff w'))) →
          let isBdryV : Fin M_aff.n → Prop := fun u' => π_aff (Pi.single u' 1) ∈ M.bdryCarrier
          let B_set : Set (Fin M_aff.n → ℝ) := π_aff ⁻¹' M.bdryCarrier ∩ M_aff.carrier
          (∀ w' ∈ B_set, ∀ i : Fin M_aff.n, 0 < w' i → isBdryV i) ∧
          ∃ L_star : Fin M_aff.n → ((Fin M_aff.n → ℝ) →ₗ[ℝ] R3),
            ∀ u' : Fin M_aff.n,
              L_star u' (Pi.single u' 1) = 0 ∧
              Set.InjOn (L_star u') (M_aff.closedStar u') ∧
              (¬ isBdryV u' →
                ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_star u' '' M_aff.closedStar u') ∧
              (isBdryV u' →
                (∀ w' ∈ M_aff.closedStar u',
                  0 ≤ (L_star u' w') 2 ∧ ((L_star u' w') 2 = 0 ↔ w' ∈ B_set)) ∧
                ∃ r : ℝ, 0 < r ∧
                  {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_star u' '' M_aff.closedStar u') :=
by
  classical
  intro M hMan
  have hCard4_M : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
  have hCharts_M := hMan.2.2.2.2.2.2
  let isCoarseBdryV : Fin M.n → Prop := fun v =>
    ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f
  let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}

  have hExChart : ∀ v : Fin M.n,
      ∃ (φ_v : (Fin M.n → ℝ) → R3) (ψ_v : R3 → (Fin M.n → ℝ)),
        ContinuousOn φ_v (M.closedStar v) ∧
        (∀ t ∈ M.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M.n t)) ∧
        (∀ w ∈ M.closedStar v, ψ_v (φ_v w) = w) ∧
        (¬ isCoarseBdryV v →
          Set.MapsTo φ_v (M.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (M.closedStar v) ∧
          (∀ y ∈ closedCube3 1, φ_v (ψ_v y) = y) ∧
          φ_v '' {w ∈ M.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
        (isCoarseBdryV v →
          Set.MapsTo φ_v (M.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (M.closedStar v) ∧
          (∀ y ∈ H_plus, φ_v (ψ_v y) = y) ∧
          φ_v '' (M.closedStar v ∩ M.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ M.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) := by
    intro v
    by_cases hbv : isCoarseBdryV v
    · obtain ⟨φ_v, ψ_v, hCont, _, hPA, hMapsφ, hMapsψ, hLeft, hRight, _, hBdryImg, hLinkImg⟩ :=
        (hCharts_M v).2 hbv
      exact ⟨φ_v, ψ_v, hCont, hPA, hLeft, fun hnb => absurd hbv hnb,
        fun _ => ⟨hMapsφ, hMapsψ, hRight, hBdryImg, hLinkImg⟩⟩
    · have hNoBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f :=
        fun f hf hvf => hbv ⟨f, hf, hvf⟩
      obtain ⟨φ_v, ψ_v, hCont, _, hPA, hMapsφ, hMapsψ, hLeft, hRight, _, hLinkImg⟩ :=
        (hCharts_M v).1 hNoBdry
      exact ⟨φ_v, ψ_v, hCont, hPA, hLeft,
        fun _ => ⟨hMapsφ, hMapsψ, hRight, hLinkImg⟩, fun hb => absurd hb hbv⟩
  choose φ_M ψ_M hChart_M using hExChart

  have hInj_φM : ∀ v : Fin M.n, Set.InjOn (φ_M v) (M.closedStar v) := by
    intro v w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = ψ_M v (φ_M v w₁) := ((hChart_M v).2.2.1 w₁ hw₁).symm
      _ = ψ_M v (φ_M v w₂) := by rw [hEq]
      _ = w₂ := (hChart_M v).2.2.1 w₂ hw₂

  have hExCells : ∀ (v : Fin M.n) (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      ∃ cells : List PolyCell3,
        t ∈ M.tets → v ∈ zhTetFinset t →
          IsPolyCellPartition stdTetSet3 cells ∧
          ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
            Set.EqOn (φ_M v ∘ zhStdTetEmbed M.n t) A (polyCellSet H) := by
    intro v t
    by_cases hvt : t ∈ M.tets ∧ v ∈ zhTetFinset t
    · obtain ⟨cells, hPart, hAff⟩ := ((hChart_M v).2.1 t hvt.1 hvt.2).2
      exact ⟨cells, fun _ _ => ⟨hPart, hAff⟩⟩
    · exact ⟨[], fun ht hv => absurd ⟨ht, hv⟩ hvt⟩
  choose cells_M hCells_M using hExCells

  let mkCrease : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → (R3 × ℝ) → (Fin M.n → ℝ) :=
    fun t p j =>
      (if j = t.2.1 then p.1 0 else 0) +
      (if j = t.2.2.1 then p.1 1 else 0) +
      (if j = t.2.2.2 then p.1 2 else 0) - p.2

  let Λ_creases : List (Fin M.n → ℝ) :=
    (List.finRange M.n).flatMap (fun v =>
      M.tets.flatMap (fun t =>
        (cells_M v t).flatMap (fun H =>
          H.map (fun p => mkCrease t p))))

  have hMem_creases : ∀ (v : Fin M.n) (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (H : PolyCell3) (p : R3 × ℝ),
      t ∈ M.tets → H ∈ cells_M v t → p ∈ H → mkCrease t p ∈ Λ_creases := by
    intro v t H p ht hH hp
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
      List.mem_flatMap.mpr ⟨t, ht,
        List.mem_flatMap.mpr ⟨H, hH, List.mem_map_of_mem hp⟩⟩⟩

  refine ⟨Λ_creases, ?_⟩

  let p_t : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → ((Fin M.n → ℝ) →ₗ[ℝ] R3) :=
    fun t =>
      { toFun := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        map_add' := fun x y => by
          ext k; fin_cases k <;> simp [BraidClosure.mkR3]
        map_smul' := fun r x => by
          ext k; fin_cases k <;> simp [BraidClosure.mkR3, smul_eq_mul] }

  have hCreaseEval : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (p : R3 × ℝ)
      (w : Fin M.n → ℝ),
      ∑ j : Fin M.n, w j = 1 →
      pecsLinEval (mkCrease t p) w = inner ℝ p.1 (p_t t w) - p.2 := by
    intro t p w hw_sum
    have hTerm : ∀ (i₀ : Fin M.n) (c : ℝ),
        ∑ j : Fin M.n, (if j = i₀ then c else 0) * w j = c * w i₀ := by
      intro i₀ c
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ i₀) habs
    have hConst : ∑ j : Fin M.n, p.2 * w j = p.2 := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    have hLHS : pecsLinEval (mkCrease t p) w =
        (p.1 0) * w t.2.1 + (p.1 1) * w t.2.2.1 + (p.1 2) * w t.2.2.2 - p.2 := by
      unfold pecsLinEval
      dsimp only [mkCrease]
      have hDist : ∀ j : Fin M.n,
          ((if j = t.2.1 then p.1 0 else 0) +
           (if j = t.2.2.1 then p.1 1 else 0) +
           (if j = t.2.2.2 then p.1 2 else 0) - p.2) * w j =
          (if j = t.2.1 then p.1 0 else 0) * w j +
          (if j = t.2.2.1 then p.1 1 else 0) * w j +
          (if j = t.2.2.2 then p.1 2 else 0) * w j - p.2 * w j := fun j => by ring
      simp_rw [hDist]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hTerm t.2.1 (p.1 0), hTerm t.2.2.1 (p.1 1), hTerm t.2.2.2 (p.1 2), hConst]
    have hRHS : inner ℝ p.1 (p_t t w) - p.2 =
        (p.1 0) * w t.2.1 + (p.1 1) * w t.2.2.1 + (p.1 2) * w t.2.2.2 - p.2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp only [p_t, LinearMap.coe_mk, AddHom.coe_mk]
      simp [BraidClosure.mkR3]
      ring
    exact hLHS.trans hRHS.symm

  have hCard4_distinct : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro ⟨a, b, c, d⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({a, c, d} : Finset (Fin M.n)) = {a, a, c, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, c, d} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin M.n)) = {a, b, a, d} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin M.n)) = {a, b, c, a} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, d} : Finset (Fin M.n)) = {a, b, b, d} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, d} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin M.n)) = {a, b, c, b} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({a, b, c} : Finset (Fin M.n)) = {a, b, c, c} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({a, b, c} : Finset (Fin M.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hPt_mem_and_sec : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      t ∈ M.tets →
      ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
        p_t t w ∈ stdTetSet3 ∧ zhStdTetEmbed M.n t (p_t t w) = w := by
    intro t ht w hw
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t (hCard4_M t ht)
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      have h1 : ∑ i : Fin M.n, w i = ∑ i ∈ zhTetFinset t, w i :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)).symm
      rw [hw.2.1] at h1
      dsimp only [zhTetFinset] at h1
      have hm0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by
        simp [hne01, hne02, hne03]
      have hm1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by simp [hne12, hne13]
      have hm2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin M.n)) := by simp [hne23]
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton] at h1
      linarith
    have hp0 : (p_t t w) 0 = w t.2.1 := by
      dsimp only [p_t, LinearMap.coe_mk, AddHom.coe_mk]; simp [BraidClosure.mkR3]
    have hp1 : (p_t t w) 1 = w t.2.2.1 := by
      dsimp only [p_t, LinearMap.coe_mk, AddHom.coe_mk]; simp [BraidClosure.mkR3]
    have hp2 : (p_t t w) 2 = w t.2.2.2 := by
      dsimp only [p_t, LinearMap.coe_mk, AddHom.coe_mk]; simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hp0]; exact hw.1 t.2.1, by rw [hp1]; exact hw.1 t.2.2.1,
        by rw [hp2]; exact hw.1 t.2.2.2, ?_⟩
      rw [hp0, hp1, hp2]
      linarith [hw.1 t.1]
    · ext j
      unfold zhStdTetEmbed zhTetBaryComb
      rw [hp0, hp1, hp2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j = t.1
      · subst hj0
        simp [Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne03]
        linarith
      · by_cases hj1 : j = t.2.1
        · subst hj1
          simp [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
        · by_cases hj2 : j = t.2.2.1
          · subst hj2
            simp [Pi.single_eq_of_ne hne02.symm, Pi.single_eq_of_ne hne12.symm,
              Pi.single_eq_of_ne hne23]
          · by_cases hj3 : j = t.2.2.2
            · subst hj3
              simp [Pi.single_eq_of_ne hne03.symm, Pi.single_eq_of_ne hne13.symm,
                Pi.single_eq_of_ne hne23.symm]
            · have hnj : j ∉ zhTetFinset t := by simp [zhTetFinset, hj0, hj1, hj2, hj3]
              rw [hw.2.2 j hnj]
              simp [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1,
                Pi.single_eq_of_ne hj2, Pi.single_eq_of_ne hj3]

  intro M_aff π_aff hVcov_aff hInj_aff hImg_aff hRef_aff hSign_aff isBdryV B_set

  have hSingle_nn : ∀ {n₀ : ℕ} (q i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single q (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ q i
    by_cases h : i = q
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (q : Fin n₀),
      ∑ i : Fin n₀, (Pi.single q (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ q
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro habs; exact absurd (Finset.mem_univ q) habs

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {q : Fin n₀},
      q ∈ s → (Pi.single q (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s q hq
    refine ⟨hSingle_nn q, hSingle_sum q, ?_⟩
    intro i hi
    have hne : i ≠ q := fun heq => hi (heq ▸ hq)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_supp : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} (w : Fin n₀ → ℝ),
      w ∈ zhSimplexCarrier n₀ s →
      (∑ q ∈ s, w q = 1) ∧ w = ∑ q ∈ s, w q • (Pi.single q (1 : ℝ) : Fin n₀ → ℝ) := by
    intro n₀ s w hw
    refine ⟨?_, ?_⟩
    · calc ∑ q ∈ s, w q
          = ∑ q : Fin n₀, w q :=
            Finset.sum_subset (Finset.subset_univ s) (fun q _ hq => hw.2.2 q hq)
        _ = 1 := hw.2.1
    · ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hqj; simp [Pi.single_eq_of_ne hqj.symm]
        · intro habs; exact absurd hj habs
      · rw [hw.2.2 j hj]
        symm
        refine Finset.sum_eq_zero (fun q hq => ?_)
        have hne : j ≠ q := fun heq => hj (heq ▸ hq)
        simp [Pi.single_eq_of_ne hne]

  have hBdrySupp : ∀ w' ∈ B_set, ∀ i : Fin M_aff.n, 0 < w' i → isBdryV i := by
    intro w' hw' i hwi_pos
    rcases hw' with ⟨⟨f₀, hf₀_bdry, hπw'_f₀⟩, ⟨t', ht', hw'_t'⟩⟩
    let S' : Finset (Fin M_aff.n) := zhTetFinset t'
    have hi_S' : i ∈ S' := by
      by_contra hni
      have h0 := hw'_t'.2.2 i hni
      linarith
    obtain ⟨t, ht, hSub_t⟩ := hRef_aff t' ht'
    have hVert_in_t : ∀ q ∈ S', π_aff (Pi.single q 1) ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
      fun q hq => hSub_t ⟨Pi.single q 1, hSimp_single hq, rfl⟩
    have hi_t := hVert_in_t i hi_S'
    refine ⟨f₀, hf₀_bdry, hi_t.1, hi_t.2.1, ?_⟩
    intro k hk_nf₀
    have hπw'_k0 : (π_aff w') k = 0 := hπw'_f₀.2.2 k hk_nf₀
    have hSum_k : (π_aff w') k = ∑ q ∈ S', w' q * (π_aff (Pi.single q 1)) k := by
      conv_lhs => rw [(hDecomp_supp w' hw'_t').2]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hSum_k] at hπw'_k0
    have hTerm_nn : ∀ q ∈ S', 0 ≤ w' q * (π_aff (Pi.single q 1)) k :=
      fun q hq => mul_nonneg (hw'_t'.1 q) ((hVert_in_t q hq).1 k)
    have hLe0 : w' i * (π_aff (Pi.single i 1)) k ≤ 0 := by
      linarith [Finset.single_le_sum hTerm_nn hi_S']
    have hGe0 : 0 ≤ w' i * (π_aff (Pi.single i 1)) k := hTerm_nn i hi_S'
    have hEq0 : w' i * (π_aff (Pi.single i 1)) k = 0 := le_antisymm hLe0 hGe0
    rcases mul_eq_zero.mp hEq0 with hwi0 | hik0
    · exfalso; linarith
    · exact hik0

  have hAffOnFineTet : ∀ (t' : Fin M_aff.n × Fin M_aff.n × Fin M_aff.n × Fin M_aff.n),
      t' ∈ M_aff.tets →
      ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        t ∈ M.tets →
        π_aff '' zhSimplexCarrier M_aff.n (zhTetFinset t') ⊆
          zhSimplexCarrier M.n (zhTetFinset t) →
        ∀ v ∈ zhTetFinset t,
          ∀ w' ∈ zhSimplexCarrier M_aff.n (zhTetFinset t'),
            φ_M v (π_aff w') =
              ∑ q ∈ zhTetFinset t', w' q • φ_M v (π_aff (Pi.single q 1)) := by
    intro t' ht' t ht hSub_t v hv_t
    let S' : Finset (Fin M_aff.n) := zhTetFinset t'
    let b' : Fin M_aff.n → ℝ :=
      (1 / 4 : ℝ) • Pi.single t'.1 (1 : ℝ) +
      (1 / 4 : ℝ) • Pi.single t'.2.1 (1 : ℝ) +
      (1 / 4 : ℝ) • Pi.single t'.2.2.1 (1 : ℝ) +
      (1 / 4 : ℝ) • Pi.single t'.2.2.2 (1 : ℝ)
    have hb'_mem : b' ∈ zhSimplexCarrier M_aff.n S' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [b', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h0 := hSingle_nn t'.1 i
        have h1 := hSingle_nn t'.2.1 i
        have h2 := hSingle_nn t'.2.2.1 i
        have h3 := hSingle_nn t'.2.2.2 i
        linarith
      · dsimp only [b']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum]
        norm_num
      · intro i hi
        have hne0 : i ≠ t'.1 := fun heq => hi (by subst heq; simp [S', zhTetFinset])
        have hne1 : i ≠ t'.2.1 := fun heq => hi (by subst heq; simp [S', zhTetFinset])
        have hne2 : i ≠ t'.2.2.1 := fun heq => hi (by subst heq; simp [S', zhTetFinset])
        have hne3 : i ≠ t'.2.2.2 := fun heq => hi (by subst heq; simp [S', zhTetFinset])
        dsimp only [b']
        simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]
    have hπb'_mem : π_aff b' ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
      hSub_t ⟨b', hb'_mem, rfl⟩
    have hpt_b' : p_t t (π_aff b') ∈ stdTetSet3 :=
      (hPt_mem_and_sec t ht (π_aff b') hπb'_mem).1
    obtain ⟨hPart_vt, hAff_vt⟩ := hCells_M v t ht hv_t
    have hExH₀ : ∃ H₀ ∈ cells_M v t, p_t t (π_aff b') ∈ polyCellSet H₀ := by
      have hmem := hpt_b'
      rw [hPart_vt.2.2] at hmem
      exact hmem
    obtain ⟨H₀, hH₀_mem, hb'_H₀⟩ := hExH₀
    obtain ⟨A₀, hA₀_eq⟩ := hAff_vt H₀ hH₀_mem
    have hz'_H₀ : ∀ z' ∈ zhSimplexCarrier M_aff.n S', p_t t (π_aff z') ∈ polyCellSet H₀ := by
      intro z' hz' p hp
      let ℓ₀ : Fin M.n → ℝ := mkCrease t p
      let evalℓ : (Fin M.n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := pecsLinEval ℓ₀
          map_add' := fun x y => by
            unfold pecsLinEval
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            unfold pecsLinEval
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring) }
      let g : (Fin M_aff.n → ℝ) →ₗ[ℝ] ℝ := evalℓ.comp π_aff
      have hgb'_le : g b' ≤ 0 := by
        change pecsLinEval (mkCrease t p) (π_aff b') ≤ 0
        rw [hCreaseEval t p (π_aff b') hπb'_mem.2.1]
        linarith [hb'_H₀ p hp]
      have hgz'_le : g z' ≤ 0 := by
        rcases hSign_aff (mkCrease t p) (hMem_creases v t H₀ p ht hH₀_mem hp) t' ht' with
            hle | hge
        · exact hle z' hz'
        · have hs0 : 0 ≤ g (Pi.single t'.1 1) :=
            hge (Pi.single t'.1 1) (hSimp_single (by simp [zhTetFinset]))
          have hs1 : 0 ≤ g (Pi.single t'.2.1 1) :=
            hge (Pi.single t'.2.1 1) (hSimp_single (by simp [zhTetFinset]))
          have hs2 : 0 ≤ g (Pi.single t'.2.2.1 1) :=
            hge (Pi.single t'.2.2.1 1) (hSimp_single (by simp [zhTetFinset]))
          have hs3 : 0 ≤ g (Pi.single t'.2.2.2 1) :=
            hge (Pi.single t'.2.2.2 1) (hSimp_single (by simp [zhTetFinset]))
          have hgb'_eq : g b' =
              (1 / 4 : ℝ) * g (Pi.single t'.1 1) +
              (1 / 4 : ℝ) * g (Pi.single t'.2.1 1) +
              (1 / 4 : ℝ) * g (Pi.single t'.2.2.1 1) +
              (1 / 4 : ℝ) * g (Pi.single t'.2.2.2 1) := by
            dsimp only [b']
            simp only [map_add, map_smul, smul_eq_mul]
          have hq0 : ∀ q ∈ S', g (Pi.single q 1) = 0 := by
            intro q hq
            simp only [S', zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> linarith
          have hgz'_0 : g z' = 0 := by
            conv_lhs => rw [(hDecomp_supp z' hz').2]
            rw [map_sum]
            refine Finset.sum_eq_zero (fun q hq => ?_)
            rw [map_smul, smul_eq_mul, hq0 q hq, mul_zero]
          linarith
      have hπz'_mem : π_aff z' ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hSub_t ⟨z', hz', rfl⟩
      have hgz'_eval : pecsLinEval (mkCrease t p) (π_aff z') ≤ 0 := hgz'_le
      rw [hCreaseEval t p (π_aff z') hπz'_mem.2.1] at hgz'_eval
      linarith
    have hVal : ∀ z' ∈ zhSimplexCarrier M_aff.n S',
        φ_M v (π_aff z') = A₀.linear (p_t t (π_aff z')) + A₀ 0 := by
      intro z' hz'
      have hπz'_mem : π_aff z' ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hSub_t ⟨z', hz', rfl⟩
      have hSec := (hPt_mem_and_sec t ht (π_aff z') hπz'_mem).2
      have hEqA : φ_M v (zhStdTetEmbed M.n t (p_t t (π_aff z'))) = A₀ (p_t t (π_aff z')) :=
        hA₀_eq (hz'_H₀ z' hz')
      rw [hSec] at hEqA
      have hVadd : A₀ (p_t t (π_aff z')) = A₀.linear (p_t t (π_aff z')) + A₀ 0 := by
        simpa [vadd_eq_add] using A₀.map_vadd (0 : R3) (p_t t (π_aff z'))
      exact hEqA.trans hVadd
    intro w' hw'
    calc φ_M v (π_aff w')
        = A₀.linear (p_t t (π_aff w')) + A₀ 0 := hVal w' hw'
      _ = A₀.linear (p_t t (π_aff (∑ q ∈ S', w' q • Pi.single q 1))) +
            (∑ q ∈ S', w' q) • A₀ 0 := by
            rw [← (hDecomp_supp w' hw').2, (hDecomp_supp w' hw').1, one_smul]
      _ = (∑ q ∈ S', w' q • A₀.linear (p_t t (π_aff (Pi.single q 1)))) +
            (∑ q ∈ S', w' q • A₀ 0) := by
            rw [map_sum, map_sum, map_sum, Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [map_smul, map_smul, map_smul]
      _ = ∑ q ∈ S', w' q • (A₀.linear (p_t t (π_aff (Pi.single q 1))) + A₀ 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun q _ => (smul_add _ _ _).symm)
      _ = ∑ q ∈ S', w' q • φ_M v (π_aff (Pi.single q 1)) := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            rw [← hVal (Pi.single q 1) (hSimp_single hq)]

  have hSimp_compact : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hBox : IsCompact (Set.pi Set.univ (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
          (⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w : Fin n₀ → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      exact ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
          continuous_const)).inter
        (isClosed_iInter (fun i =>
          isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const)))
    refine IsCompact.of_isClosed_subset hBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n₀, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCont_coord : ∀ k : Fin 3, Continuous (fun x : R3 => x k) :=
    fun k => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ k : Fin 3, {x : R3 | |x k| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite (fun k => isOpen_lt (hCont_coord k).abs continuous_const)

  have hOpenSubClosed1 : openCube3 1 ⊆ closedCube3 1 :=
    fun _ hx k => le_of_lt (hx k)

  have hExStar : ∀ u' : Fin M_aff.n,
      ∃ L_u : (Fin M_aff.n → ℝ) →ₗ[ℝ] R3,
        L_u (Pi.single u' 1) = 0 ∧
        Set.InjOn L_u (M_aff.closedStar u') ∧
        (¬ isBdryV u' →
          ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_u '' M_aff.closedStar u') ∧
        (isBdryV u' →
          (∀ w' ∈ M_aff.closedStar u',
            0 ≤ (L_u w') 2 ∧ ((L_u w') 2 = 0 ↔ w' ∈ B_set)) ∧
          ∃ r : ℝ, 0 < r ∧
            {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_u '' M_aff.closedStar u') := by
    intro u'
    obtain ⟨t'₀, ht'₀, hu'_t'₀⟩ := hVcov_aff u'
    have heu'_carr : (Pi.single u' (1 : ℝ) : Fin M_aff.n → ℝ) ∈ M_aff.carrier :=
      ⟨t'₀, ht'₀, hSimp_single hu'_t'₀⟩
    let w₀ : Fin M.n → ℝ := π_aff (Pi.single u' 1)
    obtain ⟨t₀, ht₀, hSub_t₀⟩ := hRef_aff t'₀ ht'₀
    have hw₀_t₀ : w₀ ∈ zhSimplexCarrier M.n (zhTetFinset t₀) :=
      hSub_t₀ ⟨Pi.single u' 1, hSimp_single hu'_t'₀, rfl⟩
    have hw₀_sum_ne : ∑ k : Fin M.n, w₀ k ≠ 0 := by rw [hw₀_t₀.2.1]; norm_num
    obtain ⟨v₀, _, hv₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw₀_sum_ne
    have hw₀_v₀_pos : 0 < w₀ v₀ := lt_of_le_of_ne (hw₀_t₀.1 v₀) (Ne.symm hv₀_ne)
    have hv₀_t₀ : v₀ ∈ zhTetFinset t₀ := by
      by_contra hnv₀
      have h0 := hw₀_t₀.2.2 v₀ hnv₀
      linarith
    have hw₀_star : w₀ ∈ M.closedStar v₀ := ⟨t₀, ht₀, hv₀_t₀, hw₀_t₀⟩

    let p₀ : R3 := φ_M v₀ w₀
    let L_u : (Fin M_aff.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w' => ∑ i : Fin M_aff.n, w' i • (φ_M v₀ (π_aff (Pi.single i 1)) - p₀)
        map_add' := fun x y => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

    have hLu_zero : L_u (Pi.single u' 1) = 0 := by
      dsimp only [L_u, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single u']
      · simp [p₀, w₀]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro habs; exact absurd (Finset.mem_univ u') habs

    have hLu_star : ∀ w' ∈ M_aff.closedStar u',
        π_aff w' ∈ M.closedStar v₀ ∧ L_u w' = φ_M v₀ (π_aff w') - p₀ := by
      rintro w' ⟨t', ht', hu'_t', hw'_t'⟩
      obtain ⟨t, ht, hSub_t⟩ := hRef_aff t' ht'
      have hw₀_t : w₀ ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hSub_t ⟨Pi.single u' 1, hSimp_single hu'_t', rfl⟩
      have hv₀_t : v₀ ∈ zhTetFinset t := by
        by_contra hnv₀
        have h0 := hw₀_t.2.2 v₀ hnv₀
        linarith
      have hπw'_t : π_aff w' ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        hSub_t ⟨w', hw'_t', rfl⟩
      refine ⟨⟨t, ht, hv₀_t, hπw'_t⟩, ?_⟩
      let S' : Finset (Fin M_aff.n) := zhTetFinset t'
      have hSum_S' : L_u w' = ∑ q ∈ S', w' q • (φ_M v₀ (π_aff (Pi.single q 1)) - p₀) := by
        dsimp only [L_u, LinearMap.coe_mk, AddHom.coe_mk]
        symm
        refine Finset.sum_subset (Finset.subset_univ S') (fun q _ hnq => ?_)
        rw [hw'_t'.2.2 q hnq, zero_smul]
      rw [hSum_S']
      calc ∑ q ∈ S', w' q • (φ_M v₀ (π_aff (Pi.single q 1)) - p₀)
          = (∑ q ∈ S', w' q • φ_M v₀ (π_aff (Pi.single q 1))) -
              (∑ q ∈ S', w' q • p₀) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun q _ => smul_sub _ _ _)
        _ = φ_M v₀ (π_aff w') - (∑ q ∈ S', w' q) • p₀ := by
              rw [hAffOnFineTet t' ht' t ht hSub_t v₀ hv₀_t w' hw'_t', ← Finset.sum_smul]
        _ = φ_M v₀ (π_aff w') - p₀ := by
              rw [(hDecomp_supp w' hw'_t').1, one_smul]

    have hStar_sub_carr_aff : M_aff.closedStar u' ⊆ M_aff.carrier :=
      fun _ ⟨t', ht', _, hw'⟩ => ⟨t', ht', hw'⟩

    have hLu_inj : Set.InjOn L_u (M_aff.closedStar u') := by
      intro w'₁ hw'₁ w'₂ hw'₂ hEq
      obtain ⟨hπ₁_star, hLu₁⟩ := hLu_star w'₁ hw'₁
      obtain ⟨hπ₂_star, hLu₂⟩ := hLu_star w'₂ hw'₂
      rw [hLu₁, hLu₂] at hEq
      have hφ_eq : φ_M v₀ (π_aff w'₁) = φ_M v₀ (π_aff w'₂) := sub_left_inj.mp hEq
      have hπ_eq : π_aff w'₁ = π_aff w'₂ := hInj_φM v₀ hπ₁_star hπ₂_star hφ_eq
      exact hInj_aff (hStar_sub_carr_aff hw'₁) (hStar_sub_carr_aff hw'₂) hπ_eq

    let Z_noninc : Set (Fin M_aff.n → ℝ) :=
      {w' : Fin M_aff.n → ℝ | ∃ t' ∈ M_aff.tets,
        u' ∉ zhTetFinset t' ∧ w' ∈ zhSimplexCarrier M_aff.n (zhTetFinset t')}
    have hZ_sub_carr : Z_noninc ⊆ M_aff.carrier :=
      fun _ ⟨t', ht', _, hw'⟩ => ⟨t', ht', hw'⟩
    have hZ_compact : IsCompact Z_noninc := by
      let F_z := (M_aff.tets.filter (fun t' => decide (u' ∉ zhTetFinset t'))).toFinset
      have hEq : Z_noninc = ⋃ t' ∈ F_z, zhSimplexCarrier M_aff.n (zhTetFinset t') := by
        ext w'
        simp [Z_noninc, F_z, and_assoc]
      rw [hEq]
      exact F_z.finite_toSet.isCompact_biUnion
        (fun t' _ => hSimp_compact M_aff.n (zhTetFinset t'))

    have hStarM_compact : IsCompact (M.closedStar v₀) := by
      let F_m := (M.tets.filter (fun t => decide (v₀ ∈ zhTetFinset t))).toFinset
      have hEq : M.closedStar v₀ = ⋃ t ∈ F_m, zhSimplexCarrier M.n (zhTetFinset t) := by
        ext w
        simp [ZHCombMan3.closedStar, F_m, and_assoc]
      rw [hEq]
      exact F_m.finite_toSet.isCompact_biUnion
        (fun t _ => hSimp_compact M.n (zhTetFinset t))

    let S_bad : Set (Fin M.n → ℝ) := M.closedStar v₀ ∩ (π_aff '' Z_noninc)
    let Y_bad : Set R3 := φ_M v₀ '' S_bad
    have hSbad_compact : IsCompact S_bad :=
      (hZ_compact.image π_aff.continuous_of_finiteDimensional).inter_left hStarM_compact.isClosed
    have hYbad_closed : IsClosed Y_bad :=
      (hSbad_compact.image_of_continuousOn
        ((hChart_M v₀).1.mono Set.inter_subset_left)).isClosed

    have hp₀_not_Ybad : p₀ ∉ Y_bad := by
      rintro ⟨z, ⟨hz_star, ⟨z', hz'_Z, rfl⟩⟩, hφ_eq⟩
      have hz_eq_w₀ : π_aff z' = w₀ := hInj_φM v₀ hz_star hw₀_star hφ_eq
      have hz'_eq : z' = Pi.single u' 1 :=
        hInj_aff (hZ_sub_carr hz'_Z) heu'_carr hz_eq_w₀
      rw [hz'_eq] at hz'_Z
      rcases hz'_Z with ⟨t', _, hnu', hsingle_t'⟩
      have h0 := hsingle_t'.2.2 u' hnu'
      simp at h0

    have hLiftPt : ∀ x : R3,
        p₀ + x ∉ Y_bad →
        ψ_M v₀ (p₀ + x) ∈ M.closedStar v₀ →
        φ_M v₀ (ψ_M v₀ (p₀ + x)) = p₀ + x →
        x ∈ L_u '' M_aff.closedStar u' := by
      intro x hny hz_star hφz
      let z := ψ_M v₀ (p₀ + x)
      have hz_carr : z ∈ M.carrier := by
        rcases hz_star with ⟨t, ht, _, hzt⟩
        exact ⟨t, ht, hzt⟩
      rw [← hImg_aff] at hz_carr
      rcases hz_carr with ⟨w', hw'_carr, hπw'_eq⟩
      have hw'_not_Z : w' ∉ Z_noninc := by
        intro hw'_Z
        have hz_Sbad : z ∈ S_bad := ⟨hz_star, ⟨w', hw'_Z, hπw'_eq⟩⟩
        exact hny ⟨z, hz_Sbad, hφz⟩
      have hw'_star : w' ∈ M_aff.closedStar u' := by
        rcases hw'_carr with ⟨t', ht', hw'_t'⟩
        by_cases hu'_in : u' ∈ zhTetFinset t'
        · exact ⟨t', ht', hu'_in, hw'_t'⟩
        · exfalso; exact hw'_not_Z ⟨t', ht', hu'_in, hw'_t'⟩
      refine ⟨w', hw'_star, ?_⟩
      rw [(hLu_star w' hw'_star).2, hπw'_eq, hφz, add_sub_cancel_left]

    refine ⟨L_u, hLu_zero, hLu_inj, ?_, ?_⟩
    · intro hNotBdry
      by_cases hb₀ : isCoarseBdryV v₀
      · obtain ⟨hMapsφ, hMapsψ, hRight, hBdryImg, hLinkImg⟩ := (hChart_M v₀).2.2.2.2 hb₀
        have hp₀_Hplus : p₀ ∈ H_plus := hMapsφ hw₀_star
        have hp₀_open1 : p₀ ∈ openCube3 1 := by
          by_contra hno
          have hp₀_bdryCube : p₀ ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
            ⟨⟨hp₀_Hplus.1, hno⟩, hp₀_Hplus.2⟩
          rw [← hLinkImg] at hp₀_bdryCube
          rcases hp₀_bdryCube with ⟨w₁, ⟨hw₁_star, hw₁_v₀⟩, hφ_eq⟩
          have heq : w₁ = w₀ := hInj_φM v₀ hw₁_star hw₀_star hφ_eq
          rw [heq] at hw₁_v₀
          linarith
        have hp₀_z_ne : p₀ 2 ≠ 0 := by
          intro hz0
          have hp₀_z0 : p₀ ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := ⟨hp₀_Hplus.1, hz0⟩
          rw [← hBdryImg] at hp₀_z0
          rcases hp₀_z0 with ⟨w₁, ⟨hw₁_star, hw₁_bdry⟩, hφ_eq⟩
          have heq : w₁ = w₀ := hInj_φM v₀ hw₁_star hw₀_star hφ_eq
          rw [heq] at hw₁_bdry
          exact hNotBdry hw₁_bdry
        have hp₀_z_pos : 0 < p₀ 2 := lt_of_le_of_ne hp₀_Hplus.2 (Ne.symm hp₀_z_ne)
        let U_plus : Set R3 := (openCube3 1 ∩ {z : R3 | 0 < z 2}) \ Y_bad
        have hOpen_Uplus : IsOpen U_plus :=
          (hOpenCube1.inter (isOpen_lt continuous_const (hCont_coord 2))).sdiff hYbad_closed
        have hp₀_Uplus : p₀ ∈ U_plus := ⟨⟨hp₀_open1, hp₀_z_pos⟩, hp₀_not_Ybad⟩
        obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Uplus p₀ hp₀_Uplus
        refine ⟨r, hr_pos, ?_⟩
        intro x hx
        have hy_ball : p₀ + x ∈ Metric.ball p₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          rwa [Metric.mem_ball, dist_zero_right] at hx
        have hy_U := hBall hy_ball
        have hy_Hplus : p₀ + x ∈ H_plus :=
          ⟨hOpenSubClosed1 hy_U.1.1, le_of_lt hy_U.1.2⟩
        exact hLiftPt x hy_U.2 (hMapsψ hy_Hplus) (hRight (p₀ + x) hy_Hplus)
      · obtain ⟨hMapsφ, hMapsψ, hRight, hLinkImg⟩ := (hChart_M v₀).2.2.2.1 hb₀
        have hp₀_cl1 : p₀ ∈ closedCube3 1 := hMapsφ hw₀_star
        have hp₀_open1 : p₀ ∈ openCube3 1 := by
          by_contra hno
          have hp₀_diff : p₀ ∈ closedCube3 1 \ openCube3 1 := ⟨hp₀_cl1, hno⟩
          rw [← hLinkImg] at hp₀_diff
          rcases hp₀_diff with ⟨w₁, ⟨hw₁_star, hw₁_v₀⟩, hφ_eq⟩
          have heq : w₁ = w₀ := hInj_φM v₀ hw₁_star hw₀_star hφ_eq
          rw [heq] at hw₁_v₀
          linarith
        let U_int : Set R3 := openCube3 1 \ Y_bad
        have hOpen_Uint : IsOpen U_int := hOpenCube1.sdiff hYbad_closed
        have hp₀_Uint : p₀ ∈ U_int := ⟨hp₀_open1, hp₀_not_Ybad⟩
        obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Uint p₀ hp₀_Uint
        refine ⟨r, hr_pos, ?_⟩
        intro x hx
        have hy_ball : p₀ + x ∈ Metric.ball p₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          rwa [Metric.mem_ball, dist_zero_right] at hx
        have hy_U := hBall hy_ball
        have hy_cl1 : p₀ + x ∈ closedCube3 1 := hOpenSubClosed1 hy_U.1
        exact hLiftPt x hy_U.2 (hMapsψ hy_cl1) (hRight (p₀ + x) hy_cl1)
    · intro hIsBdry
      have hb₀ : isCoarseBdryV v₀ := by
        rcases hIsBdry with ⟨f₀, hf₀_bdry, hw₀_f₀⟩
        refine ⟨f₀, hf₀_bdry, ?_⟩
        by_contra hnv₀
        have h0 := hw₀_f₀.2.2 v₀ hnv₀
        linarith
      obtain ⟨hMapsφ, hMapsψ, hRight, hBdryImg, hLinkImg⟩ := (hChart_M v₀).2.2.2.2 hb₀
      have hp₀_bdrySet : p₀ ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
        rw [← hBdryImg]
        exact ⟨w₀, ⟨hw₀_star, hIsBdry⟩, rfl⟩
      have hp₀_z0 : p₀ 2 = 0 := hp₀_bdrySet.2
      have hp₀_open1 : p₀ ∈ openCube3 1 := by
        by_contra hno
        have hp₀_bdryCube : p₀ ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
          ⟨⟨hp₀_bdrySet.1, hno⟩, le_of_eq hp₀_z0.symm⟩
        rw [← hLinkImg] at hp₀_bdryCube
        rcases hp₀_bdryCube with ⟨w₁, ⟨hw₁_star, hw₁_v₀⟩, hφ_eq⟩
        have heq : w₁ = w₀ := hInj_φM v₀ hw₁_star hw₀_star hφ_eq
        rw [heq] at hw₁_v₀
        linarith
      refine ⟨?_, ?_⟩
      · intro w' hw'_star
        obtain ⟨hπw'_star, hLu_eq⟩ := hLu_star w' hw'_star
        have hφw'_Hplus : φ_M v₀ (π_aff w') ∈ H_plus := hMapsφ hπw'_star
        have hLu_z : (L_u w') 2 = (φ_M v₀ (π_aff w')) 2 := by
          rw [hLu_eq]
          simp [hp₀_z0]
        rw [hLu_z]
        refine ⟨hφw'_Hplus.2, ?_⟩
        constructor
        · intro hz0
          have hmem_z0 : φ_M v₀ (π_aff w') ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} :=
            ⟨hφw'_Hplus.1, hz0⟩
          rw [← hBdryImg] at hmem_z0
          rcases hmem_z0 with ⟨z₁, ⟨hz₁_star, hz₁_bdry⟩, hφ_eq⟩
          have hz_eq : z₁ = π_aff w' := hInj_φM v₀ hz₁_star hπw'_star hφ_eq
          rw [hz_eq] at hz₁_bdry
          exact ⟨hz₁_bdry, hStar_sub_carr_aff hw'_star⟩
        · intro hw'_B
          have hmem_img : φ_M v₀ (π_aff w') ∈ φ_M v₀ '' (M.closedStar v₀ ∩ M.bdryCarrier) :=
            ⟨π_aff w', ⟨hπw'_star, hw'_B.1⟩, rfl⟩
          rw [hBdryImg] at hmem_img
          exact hmem_img.2
      · let U_bdry : Set R3 := openCube3 1 \ Y_bad
        have hOpen_Ubdry : IsOpen U_bdry := hOpenCube1.sdiff hYbad_closed
        have hp₀_Ubdry : p₀ ∈ U_bdry := ⟨hp₀_open1, hp₀_not_Ybad⟩
        obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Ubdry p₀ hp₀_Ubdry
        refine ⟨r, hr_pos, ?_⟩
        rintro x ⟨hx_ball, hx_z0⟩
        have hy_ball : p₀ + x ∈ Metric.ball p₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          rwa [Metric.mem_ball, dist_zero_right] at hx_ball
        have hy_U := hBall hy_ball
        have hy_z : 0 ≤ (p₀ + x) 2 := by
          have hadd : (p₀ + x) 2 = p₀ 2 + x 2 := by simp
          rw [hadd, hp₀_z0, zero_add]
          exact hx_z0
        have hy_Hplus : p₀ + x ∈ H_plus := ⟨hOpenSubClosed1 hy_U.1, hy_z⟩
        exact hLiftPt x hy_U.2 (hMapsψ hy_Hplus) (hRight (p₀ + x) hy_Hplus)

  choose L_star hL_star using hExStar
  exact ⟨hBdrySupp, L_star, hL_star⟩


theorem pecs_orientable_man3_crease_split_star_affine : SSBCStarAffineUpgradeProp →
    ∀ (M : ZHCombMan3),
      IsZHOrientablePLMan3 M →
      ∃ (M_aff : ZHCombMan3)
        (π_aff : (Fin M_aff.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
        IsPECSStarAffineMan3 M_aff ∧
        Set.InjOn π_aff M_aff.carrier ∧
        π_aff '' M_aff.carrier = M.carrier ∧
        π_aff '' M_aff.bdryCarrier = M.bdryCarrier ∧
        (∀ t' ∈ M_aff.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_aff t' t) :=
by
  classical
  intro _hUpgrade M hMan
  have hNe_M : M.tets ≠ [] := hMan.1
  have hNodup_M : (M.tets.map zhTetFinset).Nodup := hMan.2.1
  have hCard4_M : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
  have hVcov_M : ∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t := hMan.2.2.2.1
  have hNoClash_M : ∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ a b c : Fin M.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) :=
    hMan.2.2.2.2.2.1

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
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

  have hDecomp_vec : ∀ {m₁ : ℕ} (u : Fin m₁ → ℝ),
      u = ∑ i : Fin m₁, u i • Pi.single i (1 : ℝ) := by
    intro m₁ u
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hLinEval_comp : ∀ {a₀ b₀ : ℕ} (π : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ))
      (u : Fin b₀ → ℝ) (w : Fin a₀ → ℝ),
      pecsLinEval (fun j => pecsLinEval u (π (Pi.single j 1))) w = pecsLinEval u (π w) := by
    intro a₀ b₀ π u w
    have hπw : π w = ∑ j : Fin a₀, w j • π (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul π (w j) _)
    dsimp only [pecsLinEval]
    rw [hπw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin a₀, (∑ i : Fin b₀, u i * (π (Pi.single j 1)) i) * w j
        = ∑ j : Fin a₀, ∑ i : Fin b₀, u i * (w j * (π (Pi.single j 1)) i) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin b₀, ∑ j : Fin a₀, u i * (w j * (π (Pi.single j 1)) i) := Finset.sum_comm
      _ = ∑ i : Fin b₀, u i * ∑ j : Fin a₀, w j * (π (Pi.single j 1)) i :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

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

  have hRefinesPos_id : ∀ t ∈ M.tets,
      pecsTetRefinesPos (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) t t := by
    intro t ht
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t (hCard4_M t ht)
    refine ⟨by simp, ?_⟩
    let p_t : (Fin M.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
    change 0 < det3Vec
      (p_t (Pi.single t.2.1 1) - p_t (Pi.single t.1 1))
      (p_t (Pi.single t.2.2.1 1) - p_t (Pi.single t.1 1))
      (p_t (Pi.single t.2.2.2 1) - p_t (Pi.single t.1 1))
    have hq0 : p_t (Pi.single t.1 1) = BraidClosure.mkR3 0 0 0 := by
      dsimp only [p_t]
      rw [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne02.symm,
        Pi.single_eq_of_ne hne03.symm]
    have hq1 : p_t (Pi.single t.2.1 1) = BraidClosure.mkR3 1 0 0 := by
      dsimp only [p_t]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne12.symm, Pi.single_eq_of_ne hne13.symm]
    have hq2 : p_t (Pi.single t.2.2.1 1) = BraidClosure.mkR3 0 1 0 := by
      dsimp only [p_t]
      rw [Pi.single_eq_of_ne hne12, Pi.single_eq_same, Pi.single_eq_of_ne hne23.symm]
    have hq3 : p_t (Pi.single t.2.2.2 1) = BraidClosure.mkR3 0 0 1 := by
      dsimp only [p_t]
      rw [Pi.single_eq_of_ne hne13, Pi.single_eq_of_ne hne23, Pi.single_eq_same]
    rw [hq0, hq1, hq2, hq3]
    simp [det3Vec, BraidClosure.mkR3]

  have hRefinesPos_trans : ∀ {a₀ b₀ c₀ : ℕ}
      {π₁ : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ)}
      {π₂ : (Fin b₀ → ℝ) →ₗ[ℝ] (Fin c₀ → ℝ)}
      {t'' : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀}
      {t' : Fin b₀ × Fin b₀ × Fin b₀ × Fin b₀}
      {t : Fin c₀ × Fin c₀ × Fin c₀ × Fin c₀},
      (zhTetFinset t').card = 4 →
      pecsTetRefinesPos π₁ t'' t' →
      pecsTetRefinesPos π₂ t' t →
      pecsTetRefinesPos (π₂.comp π₁) t'' t := by
    intro a₀ b₀ c₀ π₁ π₂ t'' t' t hCard4 hRef1 hRef2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hRef2.1 ⟨π₁ w, hRef1.1 ⟨w, hw, rfl⟩, rfl⟩
    · obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t' hCard4
      have hz_diff : ∀ z w : Fin b₀ → ℝ,
          z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          w ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          z - w =
            (z t'.2.1 - w t'.2.1) • (Pi.single t'.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.1 - w t'.2.2.1) • (Pi.single t'.2.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.2 - w t'.2.2.2) • (Pi.single t'.2.2.2 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) := by
        intro z w hz hw
        have hsum4 : ∀ u : Fin b₀ → ℝ, u ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
            u t'.1 + u t'.2.1 + u t'.2.2.1 + u t'.2.2.2 = 1 := by
          intro u hu
          have h1 : ∑ i : Fin b₀, u i = ∑ i ∈ zhTetFinset t', u i :=
            (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)).symm
          rw [hu.2.1] at h1
          dsimp only [zhTetFinset] at h1
          have hm0 : t'.1 ∉ ({t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by
            simp [hne01, hne02, hne03]
          have hm1 : t'.2.1 ∉ ({t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by simp [hne12, hne13]
          have hm2 : t'.2.2.1 ∉ ({t'.2.2.2} : Finset (Fin b₀)) := by simp [hne23]
          rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
            Finset.sum_singleton] at h1
          linarith
        have hzs := hsum4 z hz
        have hws := hsum4 w hw
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = t'.1
        · subst hi0
          simp [Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne03]
          linarith
        · by_cases hi1 : i = t'.2.1
          · subst hi1
            simp [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
          · by_cases hi2 : i = t'.2.2.1
            · subst hi2
              simp [Pi.single_eq_of_ne hne02.symm, Pi.single_eq_of_ne hne12.symm,
                Pi.single_eq_of_ne hne23]
            · by_cases hi3 : i = t'.2.2.2
              · subst hi3
                simp [Pi.single_eq_of_ne hne03.symm, Pi.single_eq_of_ne hne13.symm,
                  Pi.single_eq_of_ne hne23.symm]
              · have hni : i ∉ zhTetFinset t' := by
                  simp [zhTetFinset, hi0, hi1, hi2, hi3]
                rw [hz.2.2 i hni, hw.2.2 i hni]
                simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
      let z₀ := π₁ (Pi.single t''.1 1)
      let z₁ := π₁ (Pi.single t''.2.1 1)
      let z₂ := π₁ (Pi.single t''.2.2.1 1)
      let z₃ := π₁ (Pi.single t''.2.2.2 1)
      have hz₀ : z₀ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₁ : z₁ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₂ : z₂ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₃ : z₃ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.2 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      let p_t : (Fin c₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t.2.1) (u t.2.2.1) (u t.2.2.2)
      let p_t' : (Fin b₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t'.2.1) (u t'.2.2.1) (u t'.2.2.2)
      let U₁ : R3 := p_t (π₂ (Pi.single t'.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₂ : R3 := p_t (π₂ (Pi.single t'.2.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₃ : R3 := p_t (π₂ (Pi.single t'.2.2.2 1)) - p_t (π₂ (Pi.single t'.1 1))
      let d₁ : R3 := p_t' z₁ - p_t' z₀
      let d₂ : R3 := p_t' z₂ - p_t' z₀
      let d₃ : R3 := p_t' z₃ - p_t' z₀
      have hDet_U : 0 < det3Vec U₁ U₂ U₃ := hRef2.2
      have hDet_d : 0 < det3Vec d₁ d₂ d₃ := hRef1.2
      have hCol : ∀ z : Fin b₀ → ℝ, z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          p_t (π₂ z) - p_t (π₂ z₀) =
            (z t'.2.1 - z₀ t'.2.1) • U₁ +
            (z t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
            (z t'.2.2.2 - z₀ t'.2.2.2) • U₃ := by
        intro z hz
        have hπ_sub : π₂ z - π₂ z₀ =
            (z t'.2.1 - z₀ t'.2.1) • (π₂ (Pi.single t'.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.1 - z₀ t'.2.2.1) • (π₂ (Pi.single t'.2.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.2 - z₀ t'.2.2.2) • (π₂ (Pi.single t'.2.2.2 1) - π₂ (Pi.single t'.1 1)) := by
          rw [← map_sub, hz_diff z z₀ hz hz₀]
          simp only [map_add, map_smul, map_sub]
        ext k
        fin_cases k <;> {
          dsimp only [p_t, U₁, U₂, U₃, BraidClosure.mkR3]
          have hk := congrFun hπ_sub
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          simp [hk]
        }
      change 0 < det3Vec (p_t (π₂ z₁) - p_t (π₂ z₀))
        (p_t (π₂ z₂) - p_t (π₂ z₀)) (p_t (π₂ z₃) - p_t (π₂ z₀))
      rw [hCol z₁ hz₁, hCol z₂ hz₂, hCol z₃ hz₃]
      have hPoly :
          det3Vec
            ((z₁ t'.2.1 - z₀ t'.2.1) • U₁ + (z₁ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₁ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₂ t'.2.1 - z₀ t'.2.1) • U₁ + (z₂ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₂ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₃ t'.2.1 - z₀ t'.2.1) • U₁ + (z₃ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₃ t'.2.2.2 - z₀ t'.2.2.2) • U₃) =
          det3Vec U₁ U₂ U₃ * det3Vec d₁ d₂ d₃ := by
        simp [det3Vec, d₁, d₂, d₃, p_t', BraidClosure.mkR3]
        ring
      rw [hPoly]
      exact mul_pos hDet_U hDet_d

  obtain ⟨Λ_creases, hCreaseCones⟩ := pecs_crease_list_and_linear_star_cones M hMan

  have hFold : ∀ (Λ : List (Fin M.n → ℝ)),
      ∃ (K : ZHCombMan3) (π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
        K.tets ≠ [] ∧
        (K.tets.map zhTetFinset).Nodup ∧
        (∀ t' ∈ K.tets, (zhTetFinset t').card = 4) ∧
        (∀ z : Fin K.n, ∃ t' ∈ K.tets, z ∈ zhTetFinset t') ∧
        Set.InjOn π K.carrier ∧
        π '' K.carrier = M.carrier ∧
        (∀ t' ∈ K.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π t' t) ∧
        (∀ ℓ ∈ Λ, ∀ t' ∈ K.tets,
          (∀ w' ∈ zhSimplexCarrier K.n (zhTetFinset t'), pecsLinEval ℓ (π w') ≤ 0) ∨
          (∀ w' ∈ zhSimplexCarrier K.n (zhTetFinset t'), 0 ≤ pecsLinEval ℓ (π w'))) := by
    intro Λ
    induction Λ with
    | nil =>
      refine ⟨M, LinearMap.id, hNe_M, hNodup_M, hCard4_M, hVcov_M,
        fun _ _ _ _ h => h, by simp, fun t ht => ⟨t, ht, hRefinesPos_id t ht⟩, ?_⟩
      intro ℓ hℓ
      cases hℓ
    | cons ℓ₀ Λ ih =>
      obtain ⟨K, π, hNe_K, hNodup_K, hCard4_K, hVcov_K, hInj_π, hImg_π, hRef_π, hSign_Λ⟩ := ih
      let ℓ_K : Fin K.n → ℝ := fun v => pecsLinEval ℓ₀ (π (Pi.single v 1))
      have hℓ_K_eval : ∀ z : Fin K.n → ℝ, pecsLinEval ℓ_K z = pecsLinEval ℓ₀ (π z) :=
        hLinEval_comp π ℓ₀
      obtain ⟨K', π₁, hNe_K', hNodup_K', hCard4_K', hVcov_K', hInj_π₁, hImg_π₁, hStep_K'⟩ :=
        pecs_one_plane_crease_split_step K ℓ_K hNe_K hNodup_K hCard4_K hVcov_K
      have hMaps_π₁ : Set.MapsTo π₁ K'.carrier K.carrier := by
        intro w' hw'; rw [← hImg_π₁]; exact ⟨w', hw', rfl⟩
      refine ⟨K', π.comp π₁, hNe_K', hNodup_K', hCard4_K', hVcov_K',
        hInj_π.comp hInj_π₁ hMaps_π₁,
        by rw [LinearMap.coe_comp, Set.image_comp, hImg_π₁, hImg_π], ?_, ?_⟩
      · intro t'' ht''
        obtain ⟨t', ht', hRef1, _⟩ := hStep_K' t'' ht''
        obtain ⟨t, ht, hRef2⟩ := hRef_π t' ht'
        exact ⟨t, ht, hRefinesPos_trans (hCard4_K t' ht') hRef1 hRef2⟩
      · intro ℓ hℓ t'' ht''
        obtain ⟨t', ht', hRef1, hSign0⟩ := hStep_K' t'' ht''
        rcases List.mem_cons.mp hℓ with rfl | hℓ_tail
        · rcases hSign0 with hle | hge
          · left
            intro w' hw'
            simpa only [LinearMap.comp_apply, ← hℓ_K_eval] using hle w' hw'
          · right
            intro w' hw'
            simpa only [LinearMap.comp_apply, ← hℓ_K_eval] using hge w' hw'
        · rcases hSign_Λ ℓ hℓ_tail t' ht' with hle | hge
          · left
            intro w' hw'
            exact hle (π₁ w') (hRef1.1 ⟨w', hw', rfl⟩)
          · right
            intro w' hw'
            exact hge (π₁ w') (hRef1.1 ⟨w', hw', rfl⟩)

  obtain ⟨M_aff, π_aff, hNe_aff, hNodup_aff, hCard4_aff, hVcov_aff,
      hInj_aff, hImg_aff, hRefPos_aff, hSign_aff⟩ := hFold Λ_creases

  have hRef_sub : ∀ t' ∈ M_aff.tets, ∃ t ∈ M.tets,
      π_aff '' zhSimplexCarrier M_aff.n (zhTetFinset t') ⊆
        zhSimplexCarrier M.n (zhTetFinset t) := by
    intro t' ht'
    obtain ⟨t, ht, hpos⟩ := hRefPos_aff t' ht'
    exact ⟨t, ht, hpos.1⟩

  have hNoClash_aff :=
    pecs_pos_refinement_transfers_coherent_orient M M_aff π_aff
      hNodup_M hCard4_M hNoClash_M hNodup_aff hCard4_aff hInj_aff hRefPos_aff

  let isBdryV : Fin M_aff.n → Prop := fun u' => π_aff (Pi.single u' 1) ∈ M.bdryCarrier
  let B_set : Set (Fin M_aff.n → ℝ) := π_aff ⁻¹' M.bdryCarrier ∩ M_aff.carrier

  obtain ⟨hBdrySupp, L_star, hL_star⟩ :=
    hCreaseCones M_aff π_aff hVcov_aff hInj_aff hImg_aff hRef_sub hSign_aff

  obtain ⟨hMan_aff, hBdryEq_aff, _⟩ :=
    mhe_linear_star_man3_to_orientable_pl
      star_shaped_simplicial_cone_cube_and_halfcube_charts
      M_aff isBdryV B_set L_star
      hNe_aff hNodup_aff hCard4_aff hVcov_aff hNoClash_aff
      Set.inter_subset_right hBdrySupp hL_star

  have hBdryImg_aff : π_aff '' M_aff.bdryCarrier = M.bdryCarrier := by
    rw [hBdryEq_aff]
    apply Set.Subset.antisymm
    · rintro _ ⟨w', hw', rfl⟩
      exact hw'.1
    · intro w hw
      have hw_carr : w ∈ M.carrier := hBdry_sub_carr M hw
      rw [← hImg_aff] at hw_carr
      rcases hw_carr with ⟨w', hw'_c, rfl⟩
      exact ⟨w', ⟨hw, hw'_c⟩, rfl⟩

  have hAff_M_aff : IsPECSStarAffineMan3 M_aff := by
    refine ⟨hMan_aff, ?_⟩
    intro v
    refine ⟨fun i => L_star v (Pi.single i 1), ?_⟩
    have hStarMap_eq :
        (fun w : Fin M_aff.n → ℝ => ∑ i : Fin M_aff.n, w i • L_star v (Pi.single i 1)) =
        ⇑(L_star v) := by
      funext w
      conv_rhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun i _ => map_smul (L_star v) (w i) _)).symm
    obtain ⟨hLv0, hLv_inj, hLv_int, hLv_bdry⟩ := hL_star v
    have hBdryV_iff : (∃ f : Finset (Fin M_aff.n), M_aff.isBdryFace f ∧ v ∈ f) ↔ isBdryV v := by
      constructor
      · rintro ⟨f, hf_bdry, hvf⟩
        have hmem_bdry : (Pi.single v (1 : ℝ) : Fin M_aff.n → ℝ) ∈ M_aff.bdryCarrier :=
          ⟨f, hf_bdry, hSimp_single hvf⟩
        rw [hBdryEq_aff] at hmem_bdry
        exact hmem_bdry.1
      · intro hb
        obtain ⟨t', ht', hvt'⟩ := hVcov_aff v
        have hmem_B : (Pi.single v (1 : ℝ) : Fin M_aff.n → ℝ) ∈ B_set :=
          ⟨hb, ⟨t', ht', hSimp_single hvt'⟩⟩
        rw [← hBdryEq_aff] at hmem_B
        rcases hmem_B with ⟨f, hf_bdry, hsingle_f⟩
        refine ⟨f, hf_bdry, ?_⟩
        by_contra hvnf
        have h0 := hsingle_f.2.2 v hvnf
        simp at h0
    refine ⟨hLv0, ?_, ?_, ?_⟩
    · dsimp only
      rw [hStarMap_eq]
      exact hLv_inj
    · intro hNoBdry
      dsimp only
      rw [hStarMap_eq]
      have hnb : ¬ isBdryV v := fun hb =>
        let ⟨f, hf, hvf⟩ := hBdryV_iff.mpr hb
        hNoBdry f hf hvf
      obtain ⟨r, hr_pos, hBall⟩ := hLv_int hnb
      exact ⟨r, hr_pos, hBall⟩
    · intro hExBdry
      dsimp only
      rw [hStarMap_eq]
      have hb : isBdryV v := hBdryV_iff.mp hExBdry
      obtain ⟨hZ, r, hr_pos, hHalfBall⟩ := hLv_bdry hb
      have hStarMap_apply : ∀ w : Fin M_aff.n → ℝ,
          (∑ i : Fin M_aff.n, w i • L_star v (Pi.single i 1)) = L_star v w :=
        congrFun hStarMap_eq
      refine ⟨?_, ?_, r, hr_pos, ?_⟩
      · intro w hw
        rw [hStarMap_apply w]
        exact (hZ w hw).1
      · intro w hw
        rw [hStarMap_apply w, hBdryEq_aff]
        exact (hZ w hw).2
      · intro x hx
        apply hHalfBall
        refine ⟨?_, hx.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact hx.1

  exact ⟨M_aff, π_aff, hAff_M_aff, hInj_aff, hImg_aff, hBdryImg_aff, hRefPos_aff⟩

