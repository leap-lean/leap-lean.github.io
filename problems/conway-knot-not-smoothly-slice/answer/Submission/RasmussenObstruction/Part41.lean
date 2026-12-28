import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part35
import Submission.RasmussenObstruction.Part38
import Submission.RasmussenObstruction.Part40

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem morse_steps_propagation (L L' : CheckerboardLink) (dchi : ℤ)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hMorse :
      (dchi = 1 ∧ ∃ cR : Bool,
        L' = { L with
          numFree := L.numFree + 1
          freeRightColor := L.freeRightColor ++ [cR]
          numSecondComps := L.numSecondComps + 1
          freeSurfComp := L.freeSurfComp ++ [L.numSecondComps + 1] }) ∨
      (dchi = 1 ∧ 1 ≤ L.numFree ∧
        (1 ≤ L.crossings.length ∨ 2 ≤ L.numFree) ∧
        L.freeSurfComp.getD (L.numFree - 1) 0 ∈ L.portSurfComp ++ L.freeSurfComp.take (L.numFree - 1) ∧
        L' = { L with
          numFree := L.numFree - 1
          freeRightColor := L.freeRightColor.take (L.numFree - 1)
          freeSurfComp := L.freeSurfComp.take (L.numFree - 1) }) ∨
      (dchi = -1 ∧ ∃ pA pB : ℕ,
        pA < 4 * L.crossings.length ∧
        pB < 4 * L.crossings.length ∧
        refPortIn L.crossings pA = false ∧
        refPortIn L.crossings pB = false ∧
        (diagramAllArcsFlat L.crossings).getD pA 0 ≠ (diagramAllArcsFlat L.crossings).getD pB 0 ∧
        L.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
          L.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false ∧
        L' = applyMorseSaddle L pA pB)) :
    HasStepLeePropagation L L' dchi :=
by
  have h_stage1 : ∀ (M₁ M₂ : CheckerboardLink),
      IsValidCheckerboardLink M₁ →
      IsValidCheckerboardLink M₂ →
      ((∃ cR : Bool,
          M₂ = { M₁ with
            numFree := M₁.numFree + 1
            freeRightColor := M₁.freeRightColor ++ [cR]
            numSecondComps := M₁.numSecondComps + 1
            freeSurfComp := M₁.freeSurfComp ++ [M₁.numSecondComps + 1] }) ∨
        (1 ≤ M₁.numFree ∧
          (1 ≤ M₁.crossings.length ∨ 2 ≤ M₁.numFree) ∧
          M₁.freeSurfComp.getD (M₁.numFree - 1) 0 ∈ M₁.portSurfComp ++ M₁.freeSurfComp.take (M₁.numFree - 1) ∧
          M₂ = { M₁ with
            numFree := M₁.numFree - 1
            freeRightColor := M₁.freeRightColor.take (M₁.numFree - 1)
            freeSurfComp := M₁.freeSurfComp.take (M₁.numFree - 1) })) →
      HasStepLeePropagation M₁ M₂ 1 := by
    clear L L' dchi hL hL' hMorse
    intro L L' hL hL' hBD
    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_getD_ge : ∀ {α : Type} (l : List α) (i : ℕ) (d : α),
        l.length ≤ i → l.getD i d = d := by
      intro α l i d hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl

    have h_getD_append_left : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
      intro α l₁ l₂ i d hi
      rw [h_getD_lt (l₁ ++ l₂) i d (by simp; omega), h_getD_lt l₁ i d hi,
        List.getElem_append_left hi]

    have h_getD_append_right : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        l₁.length ≤ i → (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
      intro α l₁ l₂ i d hge
      by_cases hi : i < (l₁ ++ l₂).length
      · have hi₂ : i - l₁.length < l₂.length := by simp at hi; omega
        rw [h_getD_lt (l₁ ++ l₂) i d hi, h_getD_lt l₂ (i - l₁.length) d hi₂,
          List.getElem_append_right hge]
      · have hi₂ : l₂.length ≤ i - l₁.length := by simp at hi; omega
        rw [h_getD_ge (l₁ ++ l₂) i d (by omega), h_getD_ge l₂ (i - l₁.length) d hi₂]

    have h_getD_take : ∀ {α : Type} (l : List α) (k i : ℕ) (d : α),
        i < k → (l.take k).getD i d = l.getD i d := by
      intro α l k i d hik
      by_cases hi : i < l.length
      · have hit : i < (l.take k).length := by simp [hi, hik]
        rw [h_getD_lt (l.take k) i d hit, h_getD_lt l i d hi, List.getElem_take]
      · rw [h_getD_ge (l.take k) i d (by simp; omega), h_getD_ge l i d (by omega)]

    have h_split_last : ∀ (l : List Bool) (k : ℕ),
        l.length = k + 1 → l = l.take k ++ [l.getD k false] := by
      intro l k hlen
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        have htlen : (l.take k).length = k := by simp [hlen]
        by_cases hik : i < k
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · have hik_eq : i = k := by omega
          subst hik_eq
          rw [List.getElem_append_right (by omega)]
          simp only [htlen, Nat.sub_self, List.getElem_singleton]
          exact (h_getD_lt l i false hi₁).symm

    have h_bool_lists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero =>
          refine ⟨by simp [allBoolLists], ?_⟩
          intro bs
          simp [allBoolLists, List.length_eq_zero_iff]
      | succ k ih =>
          unfold allBoolLists
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih.1,
                    List.Nodup.map (fun _ _ h => by injection h) ih.1, ?_⟩
            intro a ha b hb heq
            rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
            cases heq
          · intro bs
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih.2 tl).mp htl]
            · intro hlen
              cases bs with
              | nil => simp at hlen
              | cons b tl =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                  have htl := (ih.2 tl).mpr hlen
                  cases b
                  · exact Or.inl ⟨tl, htl, rfl⟩
                  · exact Or.inr ⟨tl, htl, rfl⟩

    have h_sum_zero : ∀ {α : Type} (xs : List α) (fn : α → ℚ),
        (∀ x ∈ xs, fn x = 0) → (xs.map fn).sum = 0 := by
      intro α xs fn hzero
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
          exact ih (fun x hx => hzero x (by simp [hx]))

    have h_sum_single : ∀ {α : Type} (xs : List α) (x₀ : α) (fn : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → fn x = 0) →
        (xs.map fn).sum = fn x₀ := by
      intro α xs x₀ fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : x₀ = hd
          · subst heq
            rw [h_sum_zero tl fn (fun x hx => hzero x (by simp [hx]) (fun h => hhd_not (h ▸ hx))),
              add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [hzero hd (by simp) (Ne.symm heq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_link_gens_cont : ∀ (M : CheckerboardLink) (g : LinkLeeGen),
        (allValidLinkLeeGens M).contains g = true ↔
          (allValidLeeGens M.crossings).contains (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree := by
      intro M ⟨v, fp, ff⟩
      rw [List.contains_iff_mem, List.contains_iff_mem]
      unfold allValidLinkLeeGens
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨v', fp'⟩, hg₀, ff', hff', rfl, rfl, rfl⟩
        exact ⟨hg₀, ((h_bool_lists M.numFree).2 ff').mp hff'⟩
      · rintro ⟨hg₀, hff⟩
        exact ⟨(v, fp), hg₀, ff, ((h_bool_lists M.numFree).2 ff).mpr hff, rfl, rfl, rfl⟩

    have h_link_diff_slice : ∀ (M : CheckerboardLink) (w : LinkLeeGen → ℚ) (g' : LinkLeeGen),
        linkLeeDiff M w g' =
          if (allValidLinkLeeGens M).contains g' then
            leeDiff M.crossings (fun g₀ => w (g₀.1, g₀.2, g'.2.2)) (g'.1, g'.2.1)
          else 0 := by
      intro M w ⟨v', fp', ff'⟩
      unfold linkLeeDiff
      split_ifs with hcont
      · obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont M (v', fp', ff')).mp hcont
        have hff'_mem : ff' ∈ allBoolLists M.numFree := ((h_bool_lists M.numFree).2 ff').mpr hff'_len
        unfold leeDiff
        rw [hg₀_cont, if_pos rfl]
        unfold allValidLinkLeeGens
        rw [List.map_flatMap]
        have h_flat_sum : ∀ {α : Type} (xs : List α) (F : α → List ℚ),
            (xs.flatMap F).sum = (xs.map (fun x => (F x).sum)).sum := by
          intro α xs F
          induction xs with
          | nil => rfl
          | cons _ _ ih => simp [List.sum_append, ih]
        rw [h_flat_sum]
        congr 1
        apply List.map_congr_left
        intro g₀ _
        rw [List.map_map]
        change ((allBoolLists M.numFree).map (fun ff =>
          w (g₀.1, g₀.2, ff) * (linkLeeDiffCoeffInt M (g₀.1, g₀.2, ff) (v', fp', ff') : ℚ))).sum = _
        rw [h_sum_single (allBoolLists M.numFree) ff'
          (fun ff => w (g₀.1, g₀.2, ff) * (linkLeeDiffCoeffInt M (g₀.1, g₀.2, ff) (v', fp', ff') : ℚ))
          (h_bool_lists M.numFree).1 hff'_mem
          (fun ff _ hne => by
            unfold linkLeeDiffCoeffInt
            have hbeq : (ff == ff') = false := beq_false_of_ne hne
            simp [hbeq])]
        unfold linkLeeDiffCoeffInt
        simp
      · rfl

    have h_lin_sum : ∀ {α : Type} (Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)),
        (∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂) →
        Φ 0 = 0 →
        ∀ (xs : List α) (c : α → ℚ) (u : α → LinkLeeGen → ℚ),
          Φ ((xs.map (fun x => c x • u x)).sum) = (xs.map (fun x => c x • Φ (u x))).sum := by
      intro α Φ hlin h0 xs c u
      induction xs with
      | nil => simpa using h0
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hstep := hlin (u hd) ((tl.map (fun x => c x • u x)).sum) (c hd) 1
          simp only [one_smul] at hstep
          rw [hstep, ih]

    have h_diff_zero : ∀ M : CheckerboardLink, linkLeeDiff M 0 = 0 := by
      intro M
      funext g'
      rw [h_link_diff_slice]
      split_ifs
      · unfold leeDiff
        split_ifs
        · exact h_sum_zero (allValidLeeGens M.crossings) _ (fun _ _ => by simp)
        · rfl
      · rfl

    have h_chain_zero : ∀ (M : CheckerboardLink) (i : ℤ), IsLinkLeeChain M i 0 := by
      intro M i g hne
      exact False.elim (hne rfl)

    have h_surf_le : ∀ (ls : List ℕ) (ub : ℕ),
        (∀ α ∈ ls, α ≤ ub) → ∀ idx : ℕ, ls.getD idx 0 ≤ ub := by
      intro ls ub hub idx
      by_cases hlt : idx < ls.length
      · rw [h_getD_lt ls idx 0 hlt]
        exact hub (ls[idx]'hlt) (List.getElem_mem hlt)
      · rw [h_getD_ge ls idx 0 (by omega)]
        omega

    rcases hBD with ⟨cR, hEq⟩ | ⟨hf_pos, _, _, hEq⟩
    · 
      have hL'_cr : L'.crossings = L.crossings := by rw [hEq]
      have hL'_nf : L'.numFree = L.numFree + 1 := by rw [hEq]
      have hL'_frc : L'.freeRightColor = L.freeRightColor ++ [cR] := by rw [hEq]
      have hL'_ns : L'.numSecondComps = L.numSecondComps + 1 := by rw [hEq]
      have hL'_psc : L'.portSurfComp = L.portSurfComp := by rw [hEq]
      have hL'_fsc : L'.freeSurfComp = L.freeSurfComp ++ [L.numSecondComps + 1] := by rw [hEq]
      have hL'_cc : L'.cornerColor = L.cornerColor := by rw [hEq]
      rcases hL with ⟨_, _, hlen_frc, _, hlen_fsc, _, _, _, _, hub_psc, hub_fsc, _⟩

      let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z g' =>
        if (allValidLinkLeeGens L').contains g' && (g'.2.2.getD L.numFree false == true) then
          z (g'.1, g'.2.1, g'.2.2.take L.numFree)
        else 0

      have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
        intro g₁ g₂ a b
        funext g'
        dsimp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring

      have hΦ_zero : Φ 0 = 0 := by
        funext g'; dsimp only [Φ, Pi.zero_apply]; split_ifs <;> rfl

      refine ⟨Φ, hΦ_lin, ?_, ?_, ?_, ?_⟩
      · 
        intro i z hz g' hne
        dsimp only [Φ] at hne
        cases hcond : ((allValidLinkLeeGens L').contains g' && (g'.2.2.getD L.numFree false == true)) with
        | false => rw [hcond] at hne; exact False.elim (hne rfl)
        | true =>
            rw [hcond] at hne
            simp only [↓reduceIte] at hne
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hgr := (hz (g'.1, g'.2.1, g'.2.2.take L.numFree) hne).2
            refine ⟨hcond.1, ?_⟩
            unfold linkLeeHomGrading at hgr ⊢
            rw [hL'_cr]
            exact hgr
      · 
        intro z
        funext ⟨v', fp', ff'⟩
        rw [h_link_diff_slice]
        dsimp only [Φ]
        by_cases hcont : (allValidLinkLeeGens L').contains (v', fp', ff') = true
        · obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont L' (v', fp', ff')).mp hcont
          dsimp only at hg₀_cont hff'_len
          rw [hL'_cr] at hg₀_cont
          rw [hL'_nf] at hff'_len
          by_cases hbf_bool : ff'.getD L.numFree false = true
          · have hbf' : (ff'.getD L.numFree false == true) = true := beq_iff_eq.mpr hbf_bool
            simp only [hcont, hbf', Bool.and_self, ↓reduceIte]
            let ff₀ := ff'.take L.numFree
            have hff₀_len : ff₀.length = L.numFree := by simp [ff₀, hff'_len]
            have hcont_L : (allValidLinkLeeGens L).contains (v', fp', ff₀) = true :=
              (h_link_gens_cont L (v', fp', ff₀)).mpr ⟨hg₀_cont, hff₀_len⟩
            rw [h_link_diff_slice L z (v', fp', ff₀), hcont_L]
            simp only [↓reduceIte]
            unfold leeDiff
            rw [hL'_cr, hg₀_cont]
            simp only [↓reduceIte]
            congr 1
            apply List.map_congr_left
            intro g₀ hg₀_mem
            have hg₀_c : (allValidLeeGens L.crossings).contains g₀ = true :=
              List.contains_iff_mem.mpr hg₀_mem
            have hcont_g₀' : (allValidLinkLeeGens L').contains (g₀.1, g₀.2, ff') = true := by
              rw [h_link_gens_cont, hL'_cr, hL'_nf]
              exact ⟨hg₀_c, hff'_len⟩
            simp only [hcont_g₀', Bool.and_self, ↓reduceIte]
            rfl
          · have hbf_beq : (ff'.getD L.numFree false == true) = false := beq_false_of_ne hbf_bool
            simp only [hcont, hbf_beq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            unfold leeDiff
            rw [hL'_cr, hg₀_cont]
            simp only [↓reduceIte]
            apply h_sum_zero (allValidLeeGens L.crossings)
            intro g₀ _
            simp only [zero_mul]
        · have hcont_f : (allValidLinkLeeGens L').contains (v', fp', ff') = false :=
            Bool.eq_false_iff.mpr hcont
          rw [hcont_f]
          simp
      · 
        intro q₀ z _ hq ⟨v', fp', ff'⟩ hne
        dsimp only [Φ] at hne
        cases hcond : ((allValidLinkLeeGens L').contains (v', fp', ff') &&
            (ff'.getD L.numFree false == true)) with
        | false => rw [hcond] at hne; exact False.elim (hne rfl)
        | true =>
            rw [hcond] at hne
            simp only [↓reduceIte] at hne
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨_, hff'_len⟩ := (h_link_gens_cont L' (v', fp', ff')).mp hcond.1
            dsimp only at hff'_len
            rw [hL'_nf] at hff'_len
            have hq_base := hq (v', fp', ff'.take L.numFree) hne
            have hff'_eq : ff' = ff'.take L.numFree ++ [true] := by
              have hsp := h_split_last ff' L.numFree hff'_len
              rw [hcond.2] at hsp
              exact hsp
            unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading at hq_base ⊢
            dsimp only at hq_base ⊢
            rw [hL'_cr, hff'_eq, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, ↓reduceIte, List.sum_cons, List.sum_nil, add_zero]
            omega
      · 
        intro rootPos coeffs hcoeffs
        let coeffs' : List Bool → ℚ := fun σ' =>
          (if σ'.getD L.numSecondComps false == cR then (1 / 2 : ℚ) else (-1 / 2 : ℚ)) *
            coeffs (σ'.take L.numSecondComps)
        refine ⟨coeffs', 0, ?_, h_chain_zero L' (-1), ?_⟩
        · intro σ' hσ'_len
          rw [hL'_ns] at hσ'_len
          have htake_len : (σ'.take L.numSecondComps).length = L.numSecondComps := by simp [hσ'_len]
          have hc_ne : coeffs (σ'.take L.numSecondComps) ≠ 0 := hcoeffs (σ'.take L.numSecondComps) htake_len
          dsimp only [coeffs']
          split_ifs with h_eq <;> intro hmul
          · rcases mul_eq_zero.mp hmul with hhalf | hc0
            · norm_num at hhalf
            · exact hc_ne hc0
          · rcases mul_eq_zero.mp hmul with hhalf | hc0
            · norm_num at hhalf
            · exact hc_ne hc0
        · rw [h_diff_zero, add_zero, h_lin_sum Φ hΦ_lin hΦ_zero]
          have h_signs_lt : ∀ (σ : List Bool) (b : Bool) (α : ℕ),
              σ.length = L.numSecondComps → α ≤ L.numSecondComps →
              (rootPos :: (σ ++ [b])).getD α false = (rootPos :: σ).getD α false := by
            intro σ b α hσ_len hα
            change ((rootPos :: σ) ++ [b]).getD α false = (rootPos :: σ).getD α false
            exact h_getD_append_left (rootPos :: σ) [b] α false (by simp [hσ_len]; omega)
          have h_signs_top : ∀ (σ : List Bool) (b : Bool),
              σ.length = L.numSecondComps →
              (rootPos :: (σ ++ [b])).getD (L.numSecondComps + 1) false = b := by
            intro σ b hσ_len
            change ((rootPos :: σ) ++ [b]).getD (L.numSecondComps + 1) false = b
            rw [h_getD_append_right (rootPos :: σ) [b] (L.numSecondComps + 1) false (by simp [hσ_len])]
            have hsub : L.numSecondComps + 1 - (rootPos :: σ).length = 0 := by simp [hσ_len]
            rw [hsub]
            rfl
          have h_ori_ext : ∀ (σ : List Bool) (b : Bool),
              σ.length = L.numSecondComps →
              let o := permissibleOri L rootPos σ
              let o' := permissibleOri L' rootPos (σ ++ [b])
              o'.1 = o.1 ∧ o'.2 = o.2 ++ [b] := by
            intro σ b hσ_len
            dsimp only [permissibleOri]
            refine ⟨?_, ?_⟩
            · rw [hL'_cr, hL'_psc]
              apply List.map_congr_left
              intro p _
              rw [h_signs_lt σ b (L.portSurfComp.getD p 0) hσ_len
                (h_surf_le L.portSurfComp L.numSecondComps hub_psc p)]
            · rw [hL'_nf, List.range_succ, List.map_append, List.map_singleton]
              congr 1
              · apply List.map_congr_left
                intro u hu
                have hu_lt : u < L.freeSurfComp.length := by
                  rw [hlen_fsc]; exact List.mem_range.mp hu
                rw [hL'_fsc, h_getD_append_left L.freeSurfComp [L.numSecondComps + 1] u 0 hu_lt]
                exact h_signs_lt σ b (L.freeSurfComp.getD u 0) hσ_len
                  (h_surf_le L.freeSurfComp L.numSecondComps hub_fsc u)
              · rw [hL'_fsc, h_getD_append_right L.freeSurfComp [L.numSecondComps + 1] L.numFree 0
                  (by rw [hlen_fsc])]
                rw [hlen_fsc, Nat.sub_self]
                change [(rootPos :: (σ ++ [b])).getD (L.numSecondComps + 1) false] = [b]
                exact congrArg (· :: []) (h_signs_top σ b hσ_len)
          have h_cocycle_ext : ∀ (σ : List Bool) (b : Bool) (g' : LinkLeeGen),
              σ.length = L.numSecondComps →
              canonicalCocycle L' (permissibleOri L' rootPos (σ ++ [b])) g' =
                if (allValidLinkLeeGens L').contains g' then
                  canonicalCocycle L (permissibleOri L rootPos σ) (g'.1, g'.2.1, g'.2.2.take L.numFree) *
                    (if (!(b == cR)) && g'.2.2.getD L.numFree false then (-1 : ℚ) else 1)
                else 0 := by
            intro σ b ⟨v, fp, ff'⟩ hσ_len
            let o := permissibleOri L rootPos σ
            let o' := permissibleOri L' rootPos (σ ++ [b])
            have ⟨ho1, ho2⟩ := h_ori_ext σ b hσ_len
            have ho2_len : o.2.length = L.numFree := by simp [o, permissibleOri]
            have hori_res : oriRes L' o' = oriRes L o := by
              unfold oriRes; rw [hL'_cr, ho1]
            have hport_col : ∀ p : ℕ, portRightCol L' o' p = portRightCol L o p := by
              intro p; unfold portRightCol; rw [ho1, hL'_cc]
            by_cases hcont : (allValidLinkLeeGens L').contains (v, fp, ff') = true
            · obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont L' (v, fp, ff')).mp hcont
              dsimp only at hg₀_cont hff'_len
              rw [hL'_cr] at hg₀_cont
              rw [hL'_nf] at hff'_len
              have hcont_L : (allValidLinkLeeGens L).contains (v, fp, ff'.take L.numFree) = true :=
                (h_link_gens_cont L (v, fp, ff'.take L.numFree)).mpr ⟨hg₀_cont, by simp [hff'_len]⟩
              unfold canonicalCocycle
              change (if (allValidLinkLeeGens L').contains (v, fp, ff') && (v == oriRes L' o') then _ else 0) =
                if (allValidLinkLeeGens L').contains (v, fp, ff') then
                  (if (allValidLinkLeeGens L).contains (v, fp, ff'.take L.numFree) && (v == oriRes L o) then _ else 0) * _
                else 0
              rw [hcont, hcont_L, hori_res]
              by_cases hv : (v == oriRes L o) = true
              · rw [hv]
                simp only [Bool.and_self, ↓reduceIte, hL'_cr, hL'_nf]
                have hp_eq : ((circleRepsFlat L.crossings v).map (fun p =>
                      if (!portRightCol L' o' p) && fp.getD p false then (-1 : ℚ) else 1)).prod =
                    ((circleRepsFlat L.crossings v).map (fun p =>
                      if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)).prod := by
                  congr 1; apply List.map_congr_left; intro p _; rw [hport_col p]
                rw [hp_eq, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
                  List.prod_singleton]
                have hf_pre : ((List.range L.numFree).map (fun u =>
                      if (!freeRightCol L' o' u) && ff'.getD u false then (-1 : ℚ) else 1)).prod =
                    ((List.range L.numFree).map (fun u =>
                      if (!freeRightCol L o u) && (ff'.take L.numFree).getD u false then (-1 : ℚ) else 1)).prod := by
                  congr 1
                  apply List.map_congr_left
                  intro u hu
                  have hu_lt : u < L.numFree := List.mem_range.mp hu
                  have hfrc_u : freeRightCol L' o' u = freeRightCol L o u := by
                    unfold freeRightCol
                    rw [ho2, hL'_frc,
                      h_getD_append_left o.2 [b] u false (by rw [ho2_len]; exact hu_lt),
                      h_getD_append_left L.freeRightColor [cR] u false (by rw [hlen_frc]; exact hu_lt)]
                  rw [hfrc_u, h_getD_take ff' L.numFree u false hu_lt]
                have hfrc_top : freeRightCol L' o' L.numFree = (b == cR) := by
                  unfold freeRightCol
                  rw [ho2, hL'_frc,
                    h_getD_append_right o.2 [b] L.numFree false (by rw [ho2_len]),
                    h_getD_append_right L.freeRightColor [cR] L.numFree false (by rw [hlen_frc]),
                    ho2_len, hlen_frc, Nat.sub_self]
                  rfl
                rw [hf_pre, hfrc_top, ← mul_assoc]
              · have hv_f : (v == oriRes L o) = false := Bool.eq_false_iff.mpr hv
                rw [hv_f]
                simp
            · have hcont_f : (allValidLinkLeeGens L').contains (v, fp, ff') = false :=
                Bool.eq_false_iff.mpr hcont
              unfold canonicalCocycle
              rw [hcont_f]
              simp
          have h_pair_eq : ∀ σ ∈ allBoolLists L.numSecondComps,
              coeffs σ • Φ (canonicalCocycle L (permissibleOri L rootPos σ)) =
                coeffs' (σ ++ [cR]) • canonicalCocycle L' (permissibleOri L' rootPos (σ ++ [cR])) +
                coeffs' (σ ++ [!cR]) • canonicalCocycle L' (permissibleOri L' rootPos (σ ++ [!cR])) := by
            intro σ hσ_mem
            have hσ_len : σ.length = L.numSecondComps := ((h_bool_lists L.numSecondComps).2 σ).mp hσ_mem
            have htake_self : σ.take L.numSecondComps = σ := List.take_of_length_le (by rw [hσ_len])
            have hc1 : coeffs' (σ ++ [cR]) = (1 / 2 : ℚ) * coeffs σ := by
              dsimp only [coeffs']
              rw [h_getD_append_right σ [cR] L.numSecondComps false (by rw [hσ_len]),
                List.take_append_of_le_length (by rw [hσ_len]), htake_self, hσ_len, Nat.sub_self]
              simp
            have hc2 : coeffs' (σ ++ [!cR]) = (-1 / 2 : ℚ) * coeffs σ := by
              dsimp only [coeffs']
              rw [h_getD_append_right σ [!cR] L.numSecondComps false (by rw [hσ_len]),
                List.take_append_of_le_length (by rw [hσ_len]), htake_self, hσ_len, Nat.sub_self]
              have hneq : (([!cR] : List Bool).getD 0 false == cR) = false := by cases cR <;> rfl
              rw [hneq]
              simp
            funext g'
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc1, hc2,
              h_cocycle_ext σ cR g' hσ_len, h_cocycle_ext σ (!cR) g' hσ_len]
            dsimp only [Φ]
            by_cases hcont : (allValidLinkLeeGens L').contains g' = true
            · rw [hcont]
              have h1 : (!(cR == cR)) = false := by cases cR <;> rfl
              have h2 : (!((!cR) == cR)) = true := by cases cR <;> rfl
              rw [h1, h2]
              by_cases hbf : g'.2.2.getD L.numFree false = true
              · rw [hbf]; simp; ring
              · have hbf_f : g'.2.2.getD L.numFree false = false := Bool.eq_false_iff.mpr hbf
                rw [hbf_f]; simp; ring
            · have hcont_f : (allValidLinkLeeGens L').contains g' = false :=
                Bool.eq_false_iff.mpr hcont
              rw [hcont_f]
              simp
          let flatList := (allBoolLists L.numSecondComps).flatMap (fun σ => [σ ++ [cR], σ ++ [!cR]])
          have h_flat_nodup : flatList.Nodup := by
            dsimp only [flatList]
            rw [List.nodup_flatMap]
            refine ⟨?_, ?_⟩
            · intro σ _
              simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                List.nodup_nil, and_self, and_true]
              intro heq
              have hrev := congrArg List.reverse heq
              simp at hrev
            · refine List.Pairwise.imp ?_ (h_bool_lists L.numSecondComps).1
              intro σ₁ σ₂ hne x hx₁ hx₂
              have h1 : x = σ₁ ++ [cR] ∨ x = σ₁ ++ [!cR] := by simpa using hx₁
              have h2 : x = σ₂ ++ [cR] ∨ x = σ₂ ++ [!cR] := by simpa using hx₂
              have hdr : ∀ (u : List Bool) (b : Bool), (u ++ [b]).dropLast = u := by
                intro u b; simp
              rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
              all_goals
                have hd := congrArg List.dropLast heq
                rw [hdr, hdr] at hd
                exact hne hd
          have h_perm_birth : (allBoolLists (L.numSecondComps + 1)).Perm flatList := by
            rw [List.perm_ext_iff_of_nodup (h_bool_lists (L.numSecondComps + 1)).1 h_flat_nodup]
            intro σ'
            rw [(h_bool_lists (L.numSecondComps + 1)).2]
            dsimp only [flatList]
            simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro hlen
              refine ⟨σ'.take L.numSecondComps, ((h_bool_lists L.numSecondComps).2 _).mpr (by simp [hlen]), ?_⟩
              have hsp := h_split_last σ' L.numSecondComps hlen
              cases hb : σ'.getD L.numSecondComps false <;> rw [hb] at hsp
              · cases cR
                · exact Or.inl hsp
                · exact Or.inr hsp
              · cases cR
                · exact Or.inr hsp
                · exact Or.inl hsp
            · rintro ⟨σ, hσ, rfl | rfl⟩
              · have hσ_len := ((h_bool_lists L.numSecondComps).2 σ).mp hσ; simp [hσ_len]
              · have hσ_len := ((h_bool_lists L.numSecondComps).2 σ).mp hσ; simp [hσ_len]
          rw [hL'_ns, (h_perm_birth.map (fun σ' =>
            coeffs' σ' • canonicalCocycle L' (permissibleOri L' rootPos σ'))).sum_eq]
          dsimp only [flatList]
          rw [List.map_flatMap]
          have h_flat_sum_vec : ∀ {α : Type} (xs : List α) (F : α → List (LinkLeeGen → ℚ)),
              (xs.flatMap F).sum = (xs.map (fun x => (F x).sum)).sum := by
            intro α xs F
            induction xs with
            | nil => rfl
            | cons _ _ ih => simp [List.sum_append, ih]
          rw [h_flat_sum_vec]
          congr 1
          apply List.map_congr_left
          intro σ hσ
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact h_pair_eq σ hσ
    · 
      let f' := L.numFree - 1
      have hf_succ : L.numFree = f' + 1 := by omega
      have hL'_cr : L'.crossings = L.crossings := by rw [hEq]
      have hL'_nf : L'.numFree = f' := by rw [hEq]
      have hL'_frc : L'.freeRightColor = L.freeRightColor.take f' := by rw [hEq]
      have hL'_ns : L'.numSecondComps = L.numSecondComps := by rw [hEq]
      have hL'_psc : L'.portSurfComp = L.portSurfComp := by rw [hEq]
      have hL'_fsc : L'.freeSurfComp = L.freeSurfComp.take f' := by rw [hEq]
      have hL'_cc : L'.cornerColor = L.cornerColor := by rw [hEq]

      let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := fun z g' =>
        if (allValidLinkLeeGens L').contains g' then
          z (g'.1, g'.2.1, g'.2.2 ++ [false])
        else 0

      have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
        intro g₁ g₂ a b
        funext g'
        dsimp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring

      have hΦ_zero : Φ 0 = 0 := by
        funext g'; dsimp only [Φ, Pi.zero_apply]; split_ifs <;> rfl

      refine ⟨Φ, hΦ_lin, ?_, ?_, ?_, ?_⟩
      · 
        intro i z hz g' hne
        dsimp only [Φ] at hne
        cases hcont : (allValidLinkLeeGens L').contains g' with
        | false => rw [hcont] at hne; exact False.elim (hne rfl)
        | true =>
            rw [hcont] at hne
            simp only [↓reduceIte] at hne
            have hgr := (hz (g'.1, g'.2.1, g'.2.2 ++ [false]) hne).2
            refine ⟨rfl, ?_⟩
            unfold linkLeeHomGrading at hgr ⊢
            rw [hL'_cr]
            exact hgr
      · 
        intro z
        funext ⟨v', fp', ff'⟩
        rw [h_link_diff_slice]
        dsimp only [Φ]
        by_cases hcont : (allValidLinkLeeGens L').contains (v', fp', ff') = true
        · rw [hcont]
          simp only [↓reduceIte]
          obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont L' (v', fp', ff')).mp hcont
          dsimp only at hg₀_cont hff'_len
          rw [hL'_cr] at hg₀_cont
          rw [hL'_nf] at hff'_len
          have hcont_L : (allValidLinkLeeGens L).contains (v', fp', ff' ++ [false]) = true := by
            rw [h_link_gens_cont, hf_succ]
            exact ⟨hg₀_cont, by simp [hff'_len]⟩
          rw [h_link_diff_slice L z (v', fp', ff' ++ [false]), hcont_L]
          simp only [↓reduceIte]
          unfold leeDiff
          rw [hL'_cr, hg₀_cont]
          simp only [↓reduceIte]
          congr 1
          apply List.map_congr_left
          intro g₀ hg₀_mem
          have hcont_g₀' : (allValidLinkLeeGens L').contains (g₀.1, g₀.2, ff') = true := by
            rw [h_link_gens_cont, hL'_cr, hL'_nf]
            exact ⟨List.contains_iff_mem.mpr hg₀_mem, hff'_len⟩
          rw [hcont_g₀']
          rfl
        · have hcont_f : (allValidLinkLeeGens L').contains (v', fp', ff') = false :=
            Bool.eq_false_iff.mpr hcont
          rw [hcont_f]
          simp
      · 
        intro q₀ z _ hq ⟨v', fp', ff'⟩ hne
        dsimp only [Φ] at hne
        cases hcont : (allValidLinkLeeGens L').contains (v', fp', ff') with
        | false => rw [hcont] at hne; exact False.elim (hne rfl)
        | true =>
            rw [hcont] at hne
            simp only [↓reduceIte] at hne
            have hq_base := hq (v', fp', ff' ++ [false]) hne
            unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading at hq_base ⊢
            dsimp only at hq_base ⊢
            rw [hL'_cr]
            rw [List.map_append, List.sum_append] at hq_base
            simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
              List.sum_cons, List.sum_nil, add_zero] at hq_base
            omega
      · 
        intro rootPos coeffs hcoeffs
        refine ⟨coeffs, 0, ?_, h_chain_zero L' (-1), ?_⟩
        · intro σ' hσ'_len
          rw [hL'_ns] at hσ'_len
          exact hcoeffs σ' hσ'_len
        · rw [h_diff_zero, add_zero, h_lin_sum Φ hΦ_lin hΦ_zero, hL'_ns]
          congr 1
          apply List.map_congr_left
          intro σ _
          congr 1
          funext ⟨v, fp, ff'⟩
          let o := permissibleOri L rootPos σ
          let o' := permissibleOri L' rootPos σ
          have ho1 : o'.1 = o.1 := by
            dsimp only [o', o, permissibleOri]
            rw [hL'_cr, hL'_psc]
          have hori_res : oriRes L' o' = oriRes L o := by
            unfold oriRes; rw [hL'_cr, ho1]
          have hport_col : ∀ p : ℕ, portRightCol L' o' p = portRightCol L o p := by
            intro p; unfold portRightCol; rw [ho1, hL'_cc]
          have hfrc_lt : ∀ u < f', freeRightCol L' o' u = freeRightCol L o u := by
            intro u hu
            unfold freeRightCol
            have ho2_u : o'.2.getD u false = o.2.getD u false := by
              dsimp only [o', o, permissibleOri]
              rw [hL'_nf, hL'_fsc]
              rw [h_getD_lt _ u false (by simp; exact hu),
                h_getD_lt _ u false (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range]
              rw [h_getD_take L.freeSurfComp f' u 0 hu]
            rw [ho2_u, hL'_frc, h_getD_take L.freeRightColor f' u false hu]
          dsimp only [Φ]
          by_cases hcont : (allValidLinkLeeGens L').contains (v, fp, ff') = true
          · rw [hcont]
            simp only [↓reduceIte]
            obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont L' (v, fp, ff')).mp hcont
            dsimp only at hg₀_cont hff'_len
            rw [hL'_cr] at hg₀_cont
            rw [hL'_nf] at hff'_len
            have hcont_L : (allValidLinkLeeGens L).contains (v, fp, ff' ++ [false]) = true := by
              rw [h_link_gens_cont, hf_succ]
              exact ⟨hg₀_cont, by simp [hff'_len]⟩
            unfold canonicalCocycle
            change (if (allValidLinkLeeGens L).contains (v, fp, ff' ++ [false]) && (v == oriRes L o) then _ else 0) =
              if (allValidLinkLeeGens L').contains (v, fp, ff') && (v == oriRes L' o') then _ else 0
            rw [hcont_L, hcont, hori_res]
            by_cases hv : (v == oriRes L o) = true
            · rw [hv]
              simp only [Bool.and_self, ↓reduceIte, hf_succ, hL'_cr, hL'_nf]
              have hp_eq : ((circleRepsFlat L.crossings v).map (fun p =>
                    if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)).prod =
                  ((circleRepsFlat L.crossings v).map (fun p =>
                    if (!portRightCol L' o' p) && fp.getD p false then (-1 : ℚ) else 1)).prod := by
                congr 1; apply List.map_congr_left; intro p _; rw [hport_col p]
              rw [hp_eq, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
                List.prod_singleton]
              have hf_top : (if (!freeRightCol L o f') && (ff' ++ [false]).getD f' false then (-1 : ℚ) else 1) = 1 := by
                rw [h_getD_append_right ff' [false] f' false (by rw [hff'_len]), hff'_len, Nat.sub_self]
                simp
              rw [hf_top, mul_one]
              congr 2
              apply List.map_congr_left
              intro u hu
              have hu_lt : u < f' := List.mem_range.mp hu
              rw [hfrc_lt u hu_lt,
                h_getD_append_left ff' [false] u false (by rw [hff'_len]; exact hu_lt)]
            · have hv_f : (v == oriRes L o) = false := Bool.eq_false_iff.mpr hv
              rw [hv_f]
              simp
          · have hcont_f : (allValidLinkLeeGens L').contains (v, fp, ff') = false :=
              Bool.eq_false_iff.mpr hcont
            unfold canonicalCocycle
            rw [hcont_f]
            simp

  have h_stage2 :
      (∀ D : PlanarDiagram, IsWellFormedDiagram D → DiagramCircleSpec D) ∧
      (∀ (M : CheckerboardLink), IsValidCheckerboardLink M → 1 ≤ M.crossings.length →
        DiagramCircleSpec M.crossings →
        ∀ v : List Bool, v.length = M.crossings.length →
        ∀ r < M.crossings.length, v.getD r false = false →
          BinaryCircleSurgery M.crossings M.crossings v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) ∧
      (∀ (M₁ M₂ : CheckerboardLink) (pA pB : ℕ),
        IsValidCheckerboardLink M₁ → IsValidCheckerboardLink M₂ →
        pA < 4 * M₁.crossings.length → pB < 4 * M₁.crossings.length →
        refPortIn M₁.crossings pA = false → refPortIn M₁.crossings pB = false →
        (diagramAllArcsFlat M₁.crossings).getD pA 0 ≠ (diagramAllArcsFlat M₁.crossings).getD pB 0 →
        M₁.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
          M₁.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false →
        M₂ = applyMorseSaddle M₁ pA pB →
        DiagramCircleSpec M₁.crossings → DiagramCircleSpec M₂.crossings →
        M₂.crossings.length = M₁.crossings.length ∧
        numPosCrossings M₂.crossings = numPosCrossings M₁.crossings ∧
        numNegCrossings M₂.crossings = numNegCrossings M₁.crossings ∧
        (∀ p : ℕ, refPortIn M₂.crossings p = refPortIn M₁.crossings p) ∧
        (∀ v : List Bool, v.length = M₁.crossings.length →
          BinaryCircleSurgery M₁.crossings M₂.crossings v v pA pB pA pB)) := by
    clear L L' dchi hL hL' hMorse h_stage1
    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_bool_lists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero =>
          refine ⟨by simp [allBoolLists], ?_⟩
          intro bs
          simp [allBoolLists, List.length_eq_zero_iff]
      | succ k ih =>
          unfold allBoolLists
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih.1,
                    List.Nodup.map (fun _ _ h => by injection h) ih.1, ?_⟩
            intro a ha b hb heq
            rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
            cases heq
          · intro bs
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih.2 tl).mp htl]
            · intro hlen
              cases bs with
              | nil => simp at hlen
              | cons b tl =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                  have htl := (ih.2 tl).mpr hlen
                  cases b
                  · exact Or.inl ⟨tl, htl, rfl⟩
                  · exact Or.inr ⟨tl, htl, rfl⟩

    
    have h_spec : ∀ D : PlanarDiagram, IsWellFormedDiagram D → DiagramCircleSpec D := by
      intro D hWF
      let n := D.length
      have h_wf_parts : 1 ≤ n ∧
          sortNatList (diagramAllArcsFlat D) =
            (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := by
        unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hWF
        exact hWF

      have h_insert_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
        intro x ys
        induction ys with
        | nil => simp [insertSortedNat]
        | cons y tl ih =>
            unfold insertSortedNat
            split_ifs
            · exact List.Perm.refl _
            · exact (ih.cons y).trans (List.Perm.swap x y tl)

      have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
        intro xs
        induction xs with
        | nil => simp [sortNatList]
        | cons x tl ih => exact (h_insert_perm x (sortNatList tl)).trans (ih.cons x)

      have h_arcs_len : (diagramAllArcsFlat D).length = 4 * n := by
        have h_gen : ∀ D₀ : PlanarDiagram, (diagramAllArcsFlat D₀).length = 4 * D₀.length := by
          intro D₀
          induction D₀ with
          | nil => rfl
          | cons c tl ih =>
              simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
                List.length_nil] at ih ⊢
              omega
        exact h_gen D

      have h_model_count : ∀ (m a : ℕ),
          ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
            if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
        intro m a
        induction m with
        | zero => simp; omega
        | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.count_append, ih]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.count_cons, List.count_nil, beq_iff_eq]
            split_ifs <;> omega

      have h_map_count_filter : ∀ (xs : List ℕ) (fn : ℕ → ℕ) (lbl : ℕ),
          (xs.map fn).count lbl = (xs.filter (fun q => fn q == lbl)).length := by
        intro xs fn lbl
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
            simp only [List.map_cons, List.count_cons, List.filter_cons, beq_iff_eq]
            by_cases h : fn hd = lbl <;> simp [h, ih]

      let arcs := diagramAllArcsFlat D
      have h_arcs_eq_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
        apply List.ext_getElem
        · simp [arcs, h_arcs_len]
        · intro i hi₁ _
          simp only [List.getElem_map, List.getElem_range]
          exact (h_getD_lt arcs i 0 hi₁).symm

      have h_arcs_filter_len : ∀ lbl : ℕ,
          ((List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)).length =
            if 1 ≤ lbl ∧ lbl ≤ 2 * n then 2 else 0 := by
        intro lbl
        rw [← h_map_count_filter, ← h_arcs_eq_map]
        have h_cnt := (h_sort_perm arcs).count_eq (a := lbl)
        rw [h_wf_parts.2, h_model_count] at h_cnt
        exact h_cnt.symm

      have h_arc_pair : ∀ p < 4 * n,
          ∃ q < 4 * n, q ≠ p ∧ arcs.getD q 0 = arcs.getD p 0 ∧
            ∀ w < 4 * n, w ≠ p → arcs.getD w 0 = arcs.getD p 0 → w = q := by
        intro p hp
        let lbl := arcs.getD p 0
        let qs := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
        have hp_mem : p ∈ qs := by simp [qs, hp, lbl]
        have hqs_pos : 1 ≤ qs.length := by
          cases hq : qs with
          | nil => simp [hq] at hp_mem
          | cons _ _ => simp
        have hqs_len : qs.length = 2 := by
          have hlen := h_arcs_filter_len lbl
          change qs.length = _ at hlen
          split_ifs at hlen
          · exact hlen
          · omega
        have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range
        rcases hqs_eq : qs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · simp [hqs_eq] at hqs_len
        · simp [hqs_eq] at hqs_len
        · rw [hqs_eq] at hp_mem hqs_nodup
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true] at hqs_nodup
          have h_qs_iff : ∀ w : ℕ, w ∈ [a, b] ↔ w < 4 * n ∧ arcs.getD w 0 = lbl := by
            intro w; rw [← hqs_eq]; simp [qs, beq_iff_eq]
          have ha_prop := (h_qs_iff a).mp (by simp)
          have hb_prop := (h_qs_iff b).mp (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl
          · refine ⟨b, hb_prop.1, Ne.symm hqs_nodup, hb_prop.2, ?_⟩
            intro w hw hwne hwlbl
            rcases List.mem_cons.mp ((h_qs_iff w).mpr ⟨hw, hwlbl⟩) with rfl | hwb
            · exact False.elim (hwne rfl)
            · simpa using hwb
          · refine ⟨a, ha_prop.1, hqs_nodup, ha_prop.2, ?_⟩
            intro w hw hwne hwlbl
            rcases List.mem_cons.mp ((h_qs_iff w).mpr ⟨hw, hwlbl⟩) with rfl | hwb
            · rfl
            · simp only [List.mem_singleton] at hwb
              exact False.elim (hwne hwb)
        · simp [hqs_eq] at hqs_len

      have h_arc_eval : ∀ p q : ℕ, p < 4 * n → q < 4 * n → p ≠ q →
          arcs.getD p 0 = arcs.getD q 0 → sigmaArcFlat D p = q := by
        intro p q hp hq hpq heq
        obtain ⟨q₀, _, _, _, huniq⟩ := h_arc_pair p hp
        have hq_eq : q = q₀ := huniq q hq (Ne.symm hpq) heq.symm
        subst hq_eq
        unfold sigmaArcFlat
        change (match (List.range (4 * n)).find? (fun w => (w != p) && (arcs.getD w 0 == arcs.getD p 0)) with
          | some w => w
          | none => p) = q
        cases hfind : (List.range (4 * n)).find? (fun w => (w != p) && (arcs.getD w 0 == arcs.getD p 0)) with
        | none =>
            exfalso
            have hnone := (List.find?_eq_none.mp hfind) q (List.mem_range.mpr hq)
            exact hnone (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (Ne.symm hpq), beq_iff_eq.mpr heq.symm⟩)
        | some w =>
            have hw_lt : w < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpred
            exact huniq w hw_lt hpred.1 hpred.2

      have h_arc_full : ∀ p < 4 * n,
          sigmaArcFlat D p < 4 * n ∧
          sigmaArcFlat D p ≠ p ∧
          sigmaArcFlat D (sigmaArcFlat D p) = p ∧
          arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 := by
        intro p hp
        obtain ⟨q, hq_lt, hqp, hqlbl, _⟩ := h_arc_pair p hp
        have hpq_sig : sigmaArcFlat D p = q := h_arc_eval p q hp hq_lt (Ne.symm hqp) hqlbl.symm
        have hqp_sig : sigmaArcFlat D q = p := h_arc_eval q p hq_lt hp hqp hqlbl
        rw [hpq_sig]
        exact ⟨hq_lt, hqp, hqp_sig, hqlbl⟩

      have h_res : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
          sigmaResFlat v p < 4 * n ∧ sigmaResFlat v (sigmaResFlat v p) = p := by
        intro v p hp
        have hr : p / 4 < n := by omega
        have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        rcases hj with hj | hj | hj | hj <;> cases hv : v.getD (p / 4) false
        all_goals
          dsimp only [sigmaResFlat]
          rw [hv, hj]
          simp only [Bool.false_eq_true, ite_false, ite_true]
          refine ⟨by omega, ?_⟩
          have hd : (4 * (p / 4) + 3) / 4 = p / 4 ∧ (4 * (p / 4) + 2) / 4 = p / 4 ∧
              (4 * (p / 4) + 1) / 4 = p / 4 ∧ (4 * (p / 4) + 0) / 4 = p / 4 := by omega
          have hm : (4 * (p / 4) + 3) % 4 = 3 ∧ (4 * (p / 4) + 2) % 4 = 2 ∧
              (4 * (p / 4) + 1) % 4 = 1 ∧ (4 * (p / 4) + 0) % 4 = 0 := by omega
          try rw [hd.1, hm.1, hv]
          try rw [hd.2.1, hm.2.1, hv]
          try rw [hd.2.2.1, hm.2.2.1, hv]
          try rw [hd.2.2.2, hm.2.2.2, hv]
          simp only [Bool.false_eq_true, ite_false, ite_true]
          omega

      have h_dedup_mem : ∀ (xs : List ℕ) (x : ℕ), x ∈ dedupNat xs ↔ x ∈ xs := by
        intro xs
        induction xs with
        | nil => intro x; simp [dedupNat]
        | cons hd tl ih =>
            intro x
            unfold dedupNat
            dsimp only
            split_ifs with hcont
            · have h_in : hd ∈ dedupNat tl := List.contains_iff_mem.mp hcont
              simp only [List.mem_cons]
              exact ⟨fun hx => Or.inr ((ih x).mp hx),
                fun hx => hx.elim (fun heq => heq ▸ h_in) (ih x).mpr⟩
            · simp only [List.mem_cons, ih x]

      have h_circle : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
          p ∈ circleOfFlat D v p ∧
          (∀ x ∈ circleOfFlat D v p,
            x < 4 * n ∧
            sigmaArcFlat D x ∈ circleOfFlat D v p ∧
            sigmaResFlat v x ∈ circleOfFlat D v p) ∧
          (∀ S : Set ℕ, p ∈ S →
            (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
            ∀ x ∈ circleOfFlat D v p, x ∈ S) := by
        intro v p hp
        let F : Finset ℕ → Finset ℕ := fun A =>
          A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
        have h_step_finset : ∀ M : List ℕ,
            (leeStepPortFlat D v M).toFinset = F M.toFinset := by
          intro M
          ext x
          simp only [leeStepPortFlat, List.mem_toFinset, h_dedup_mem, List.mem_append, List.mem_map,
            F, Finset.mem_union, Finset.mem_image]
        have h_iter_finset : ∀ k : ℕ,
            (((leeStepPortFlat D v)^[k]) [p]).toFinset = (F^[k]) {p} := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_finset, ih]
        let A : ℕ → Finset ℕ := fun k => (F^[k]) {p}
        have hA_sub_succ : ∀ k : ℕ, A k ⊆ A (k + 1) := by
          intro k x hx
          dsimp only [A] at hx ⊢
          rw [Function.iterate_succ_apply']
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        have hA_p : ∀ k : ℕ, p ∈ A k := by
          intro k
          induction k with
          | zero => simp [A]
          | succ k ih => exact hA_sub_succ k ih
        have hA_range : ∀ k : ℕ, A k ⊆ Finset.range (4 * n) := by
          intro k
          induction k with
          | zero =>
              intro x hx
              simp only [A, Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
              subst hx
              exact Finset.mem_range.mpr hp
          | succ k ih =>
              intro x hx
              dsimp only [A] at hx
              rw [Function.iterate_succ_apply'] at hx
              dsimp only [F] at hx
              simp only [Finset.mem_union, Finset.mem_image] at hx
              rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
              · exact ih hx
              · exact Finset.mem_range.mpr (h_arc_full y (Finset.mem_range.mp (ih hy))).1
              · exact Finset.mem_range.mpr (h_res v y (Finset.mem_range.mp (ih hy))).1
        have h_exists_stab : ∃ k₀ < 4 * n, A (k₀ + 1) = A k₀ := by
          by_contra h_all
          simp only [not_exists, not_and] at h_all
          have h_card_lb : ∀ k ≤ 4 * n, k + 1 ≤ (A k).card := by
            intro k hk
            induction k with
            | zero => simp [A]
            | succ k ih =>
                have hk_lt : k < 4 * n := by omega
                have h_ssub : A k ⊂ A (k + 1) :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_succ k, fun heq => h_all k hk_lt heq.symm⟩
                have h_lt : (A k).card < (A (k + 1)).card := Finset.card_lt_card h_ssub
                have h_prev := ih (by omega)
                omega
          have h_4n_lb := h_card_lb (4 * n) (le_refl _)
          have h_4n_ub : (A (4 * n)).card ≤ 4 * n := by
            have h := Finset.card_le_card (hA_range (4 * n))
            simpa using h
          omega
        rcases h_exists_stab with ⟨k₀, _, hk₀_eq⟩
        have hk₀_F : F (A k₀) = A k₀ := by
          dsimp only [A] at hk₀_eq ⊢
          rwa [Function.iterate_succ_apply'] at hk₀_eq
        have h_stab_add : ∀ d : ℕ, A (k₀ + d) = A k₀ := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
              have h_idx : k₀ + (d + 1) = (k₀ + d) + 1 := by omega
              rw [h_idx]
              dsimp only [A] at ih ⊢
              rw [Function.iterate_succ_apply', ih, hk₀_F]
        have hF_4n : F (A (4 * n)) = A (4 * n) := by
          have hA_4n_eq : A (4 * n) = A k₀ := by
            have h_sum : 4 * n = k₀ + (4 * n - k₀) := by omega
            rw [h_sum, h_stab_add]
          rw [hA_4n_eq, hk₀_F]
        have h_mem_iff : ∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ A (4 * n) := by
          intro x
          unfold circleOfFlat
          rw [← List.mem_toFinset]
          change x ∈ (((leeStepPortFlat D v)^[4 * n]) [p]).toFinset ↔ x ∈ A (4 * n)
          rw [h_iter_finset]
        refine ⟨(h_mem_iff p).mpr (hA_p (4 * n)), ?_, ?_⟩
        · intro x hx
          have hxA : x ∈ A (4 * n) := (h_mem_iff x).mp hx
          refine ⟨Finset.mem_range.mp (hA_range (4 * n) hxA), ?_, ?_⟩
          · rw [h_mem_iff, ← hF_4n]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxA))
          · rw [h_mem_iff, ← hF_4n]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxA)
        · intro S hpS hS_closed x hx
          have h_ind : ∀ k : ℕ, ∀ y ∈ A k, y ∈ S := by
            intro k
            induction k with
            | zero =>
                intro y hy
                simp only [A, Function.iterate_zero, id_eq, Finset.mem_singleton] at hy
                subst hy; exact hpS
            | succ k ih =>
                intro y hy
                dsimp only [A] at hy
                rw [Function.iterate_succ_apply'] at hy
                dsimp only [F] at hy
                simp only [Finset.mem_union, Finset.mem_image] at hy
                rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
                · exact ih y hy
                · exact (hS_closed z (ih z hz) (Finset.mem_range.mp (hA_range k hz))).1
                · exact (hS_closed z (ih z hz) (Finset.mem_range.mp (hA_range k hz))).2
          exact h_ind (4 * n) x ((h_mem_iff x).mp hx)

      have h_same_iff : ∀ (v : List Bool) (a b : ℕ),
          sameCircleFlat D v a b = true ↔ b ∈ circleOfFlat D v a := by
        intro v a b; unfold sameCircleFlat; exact List.contains_iff_mem

      have h_same_trans : ∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
          sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
          sameCircleFlat D v p w = true := by
        intro v p q w hp hpq hqw
        rw [h_same_iff] at hpq hqw ⊢
        have hcp := h_circle v p hp
        have hcq := h_circle v q (hcp.2.1 q hpq).1
        exact hcq.2.2 {x | x ∈ circleOfFlat D v p} hpq
          (fun x hx _ => ⟨(hcp.2.1 x hx).2.1, (hcp.2.1 x hx).2.2⟩) w hqw

      have h_same_symm_imp : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
          sameCircleFlat D v p q = true → sameCircleFlat D v q p = true := by
        intro v p q hp hq hpq
        rw [h_same_iff] at hpq ⊢
        by_contra hnot
        have hcp := h_circle v p hp
        have hcq := h_circle v q hq
        let S : Set ℕ := {x | x < 4 * n ∧ x ∉ circleOfFlat D v q}
        have h_sub := hcp.2.2 S ⟨hp, hnot⟩ (by
          intro x hx _
          refine ⟨⟨(h_arc_full x hx.1).1, ?_⟩, ⟨(h_res v x hx.1).1, ?_⟩⟩
          · intro h_in
            have h_back := (hcq.2.1 (sigmaArcFlat D x) h_in).2.1
            rw [(h_arc_full x hx.1).2.2.1] at h_back
            exact hx.2 h_back
          · intro h_in
            have h_back := (hcq.2.1 (sigmaResFlat v x) h_in).2.2
            rw [(h_res v x hx.1).2] at h_back
            exact hx.2 h_back)
        exact (h_sub q hpq).2 hcq.1

      have h_same_symm : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
          sameCircleFlat D v p q = sameCircleFlat D v q p := by
        intro v p q hp hq
        cases h1 : sameCircleFlat D v p q <;> cases h2 : sameCircleFlat D v q p
        · rfl
        · exfalso; have h := h_same_symm_imp v q p hq hp h2; rw [h1] at h; cases h
        · exfalso; have h := h_same_symm_imp v p q hp hq h1; rw [h2] at h; cases h
        · rfl

      have h_same_fn_eq : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
          sameCircleFlat D v p q = true →
          (fun w => sameCircleFlat D v p w) = (fun w => sameCircleFlat D v q w) := by
        intro v p q hp hq hpq
        have hqp := h_same_symm_imp v p q hp hq hpq
        funext w
        cases h1 : sameCircleFlat D v p w <;> cases h2 : sameCircleFlat D v q w
        · rfl
        · exfalso; have h := h_same_trans v p q w hp hpq h2; rw [h1] at h; cases h
        · exfalso; have h := h_same_trans v q p w hq hqp h1; rw [h2] at h; cases h
        · rfl

      have h_reps : ∀ v : List Bool,
          (circleRepsFlat D v).Nodup ∧
          (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
          (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
            sameCircleFlat D v r₁ r₂ = false) ∧
          (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true) := by
        intro v
        refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_, ?_⟩
        · intro r hr; unfold circleRepsFlat at hr; exact List.mem_range.mp (List.mem_filter.mp hr).1
        · intro r₁ hr₁ r₂ hr₂ hne
          cases hsame : sameCircleFlat D v r₁ r₂ with
          | false => rfl
          | true =>
              exfalso
              unfold circleRepsFlat at hr₁ hr₂
              have hf₁ := List.mem_filter.mp hr₁
              have hf₂ := List.mem_filter.mp hr₂
              have heq₁ : (List.range (4 * n)).find? (fun q => sameCircleFlat D v r₁ q) = some r₁ :=
                beq_iff_eq.mp hf₁.2
              have heq₂ : (List.range (4 * n)).find? (fun q => sameCircleFlat D v r₂ q) = some r₂ :=
                beq_iff_eq.mp hf₂.2
              rw [h_same_fn_eq v r₁ r₂ (List.mem_range.mp hf₁.1) (List.mem_range.mp hf₂.1) hsame,
                heq₂] at heq₁
              injection heq₁ with h_eq
              exact hne h_eq.symm
        · intro q hq
          let ports := List.range (4 * n)
          cases hfind : ports.find? (fun w => sameCircleFlat D v q w) with
          | none =>
              exfalso
              have hqq : sameCircleFlat D v q q = true := (h_same_iff v q q).mpr (h_circle v q hq).1
              exact (List.find?_eq_none.mp hfind) q (List.mem_range.mpr hq) hqq
          | some r =>
              have hr_lt : r < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
              have hqr : sameCircleFlat D v q r = true := List.find?_some hfind
              have hrq : sameCircleFlat D v r q = true := h_same_symm_imp v q r hq hr_lt hqr
              refine ⟨r, ?_, hrq⟩
              unfold circleRepsFlat
              rw [List.mem_filter]
              refine ⟨List.mem_range.mpr hr_lt, beq_iff_eq.mpr ?_⟩
              change ports.find? (fun w => sameCircleFlat D v r w) = some r
              rw [h_same_fn_eq v r q hr_lt hq hrq]
              exact hfind

      have h_valid_iff : ∀ v f : List Bool, isValidLeeGen D (v, f) = true ↔
          (v.length = n ∧ f.length = 4 * n ∧
            ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false) := by
        intro v f
        unfold isValidLeeGen
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        constructor
        · rintro ⟨⟨hv, hf⟩, hall⟩
          refine ⟨hv, hf, ?_⟩
          intro p hp x hx
          exact (h_circle v p hp).2.2 {z | f.getD z false = f.getD p false} rfl
            (fun z hz hz_lt => ⟨(hall z hz_lt).1.trans hz, (hall z hz_lt).2.trans hz⟩) x hx
        · rintro ⟨hv, hf, hconst⟩
          refine ⟨⟨hv, hf⟩, ?_⟩
          intro p hp
          have hcp := h_circle v p hp
          exact ⟨hconst p hp _ (hcp.2.1 p hcp.1).2.1, hconst p hp _ (hcp.2.1 p hcp.1).2.2⟩

      have h_setC_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
          (setCircleLabelFlat n C b f).length = 4 * n := by
        intro C b f; simp [setCircleLabelFlat]

      have h_setC_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * n →
          (setCircleLabelFlat n C b f).getD p false =
            if C.contains p then b else f.getD p false := by
        intro C b f p hp
        rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp)]
        simp [setCircleLabelFlat]

      let foldStep : List Bool → ℕ → List (List Bool) → List (List Bool) :=
        fun v rep acc =>
          let c := circleOfFlat D v rep
          acc.map (fun f => setCircleLabelFlat n c false f) ++
          acc.map (fun f => setCircleLabelFlat n c true f)

      have h_fold_lbls : ∀ (v : List Bool) (rs : List ℕ),
          rs.Nodup → (∀ r ∈ rs, r ∈ circleRepsFlat D v) →
          let L_rs := rs.foldr (foldStep v) [List.replicate (4 * n) false]
          L_rs.Nodup ∧
          ∀ f : List Bool, f ∈ L_rs ↔
            f.length = 4 * n ∧
            (∀ r ∈ rs, ∀ x ∈ circleOfFlat D v r, f.getD x false = f.getD r false) ∧
            (∀ q < 4 * n, (∀ r ∈ rs, q ∉ circleOfFlat D v r) → f.getD q false = false) := by
        intro v rs
        induction rs with
        | nil =>
            intro _ _
            dsimp only [List.foldr_nil]
            refine ⟨List.nodup_singleton _, ?_⟩
            intro f
            simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
            constructor
            · rintro rfl
              refine ⟨by simp, ?_⟩
              intro q hq _
              rw [h_getD_lt _ q false (by simp [hq])]; simp
            · rintro ⟨hlen, hzero⟩
              apply List.ext_getElem
              · simp [hlen]
              · intro i hi₁ _
                have h := hzero i (by simpa [hlen] using hi₁)
                rw [h_getD_lt f i false hi₁] at h
                simpa using h
        | cons r₀ tl ih =>
            intro hnodup hsub
            rw [List.nodup_cons] at hnodup
            rcases hnodup with ⟨hr₀_not_tl, htl_nodup⟩
            have htl_sub : ∀ r ∈ tl, r ∈ circleRepsFlat D v := fun r hr => hsub r (by simp [hr])
            obtain ⟨ih_nodup, ih_mem⟩ := ih htl_nodup htl_sub
            have hr₀_rep : r₀ ∈ circleRepsFlat D v := hsub r₀ (by simp)
            have hr₀_lt : r₀ < 4 * n := (h_reps v).2.1 r₀ hr₀_rep
            have hr₀_self : r₀ ∈ circleOfFlat D v r₀ := (h_circle v r₀ hr₀_lt).1
            have h_disj : ∀ r ∈ tl, ∀ x ∈ circleOfFlat D v r₀, x ∉ circleOfFlat D v r := by
              intro r hr x hx₀ hxr
              have hr_rep : r ∈ circleRepsFlat D v := htl_sub r hr
              have hr_lt : r < 4 * n := (h_reps v).2.1 r hr_rep
              have hne : r₀ ≠ r := fun heq => hr₀_not_tl (heq ▸ hr)
              have hfalse := (h_reps v).2.2.1 r₀ hr₀_rep r hr_rep hne
              have hx_lt : x < 4 * n := ((h_circle v r₀ hr₀_lt).2.1 x hx₀).1
              have h1 : sameCircleFlat D v r₀ x = true := (h_same_iff v r₀ x).mpr hx₀
              have h2 : sameCircleFlat D v x r = true :=
                h_same_symm_imp v r x hr_lt hx_lt ((h_same_iff v r x).mpr hxr)
              have h3 := h_same_trans v r₀ x r hr₀_lt h1 h2
              rw [hfalse] at h3; cases h3
            let c₀ := circleOfFlat D v r₀
            have h_left_inv : ∀ (b : Bool) (g : List Bool),
                g.length = 4 * n →
                (∀ x ∈ c₀, g.getD x false = false) →
                setCircleLabelFlat n c₀ false (setCircleLabelFlat n c₀ b g) = g := by
              intro b g hglen hg_c₀
              apply List.ext_getElem
              · rw [h_setC_len, hglen]
              · intro p hp₁ hp₂
                rw [h_setC_len] at hp₁
                have h_lhs := h_setC_getD c₀ false (setCircleLabelFlat n c₀ b g) p hp₁
                rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp₁)] at h_lhs
                rw [h_lhs, ← h_getD_lt g p false hp₂]
                cases hcont : c₀.contains p with
                | true => exact (hg_c₀ p (List.contains_iff_mem.mp hcont)).symm
                | false => rw [h_setC_getD c₀ b g p hp₁, hcont]; rfl
            have hg_zero_on_c₀ : ∀ g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false],
                g.length = 4 * n ∧ ∀ x ∈ c₀, g.getD x false = false := by
              intro g hg
              have ⟨hglen, _, hg_out⟩ := (ih_mem g).mp hg
              refine ⟨hglen, fun x hx => hg_out x (((h_circle v r₀ hr₀_lt).2.1 x hx).1)
                (fun r hr => h_disj r hr x hx)⟩
            dsimp only [List.foldr_cons, foldStep]
            refine ⟨?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨?_, ?_, ?_⟩
              · refine List.Nodup.map_on ?_ ih_nodup
                intro g₁ hg₁ g₂ hg₂ heq
                have ⟨hl₁, hz₁⟩ := hg_zero_on_c₀ g₁ hg₁
                have ⟨hl₂, hz₂⟩ := hg_zero_on_c₀ g₂ hg₂
                have h := congrArg (setCircleLabelFlat n c₀ false) heq
                rwa [h_left_inv false g₁ hl₁ hz₁, h_left_inv false g₂ hl₂ hz₂] at h
              · refine List.Nodup.map_on ?_ ih_nodup
                intro g₁ hg₁ g₂ hg₂ heq
                have ⟨hl₁, hz₁⟩ := hg_zero_on_c₀ g₁ hg₁
                have ⟨hl₂, hz₂⟩ := hg_zero_on_c₀ g₂ hg₂
                have h := congrArg (setCircleLabelFlat n c₀ false) heq
                rwa [h_left_inv true g₁ hl₁ hz₁, h_left_inv true g₂ hl₂ hz₂] at h
              · intro a ha b hb heq
                rcases List.mem_map.mp ha with ⟨g₁, _, rfl⟩
                rcases List.mem_map.mp hb with ⟨g₂, _, rfl⟩
                have h_eval := congrArg (fun l => l.getD r₀ false) heq
                have hc₀_r₀ : c₀.contains r₀ = true := List.contains_iff_mem.mpr hr₀_self
                rw [h_setC_getD c₀ false g₁ r₀ hr₀_lt, h_setC_getD c₀ true g₂ r₀ hr₀_lt, hc₀_r₀] at h_eval
                simp at h_eval
            · intro f
              simp only [List.mem_append, List.mem_map]
              have h_branch : ∀ (b : Bool) (g : List Bool),
                  g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false] →
                  let fb := setCircleLabelFlat n c₀ b g
                  fb.length = 4 * n ∧
                  (∀ r ∈ r₀ :: tl, ∀ x ∈ circleOfFlat D v r, fb.getD x false = fb.getD r false) ∧
                  (∀ q < 4 * n, (∀ r ∈ r₀ :: tl, q ∉ circleOfFlat D v r) → fb.getD q false = false) := by
                intro b g hg
                have ⟨hglen, hg_const, hg_out⟩ := (ih_mem g).mp hg
                refine ⟨h_setC_len c₀ b g, ?_, ?_⟩
                · intro r hr x hx
                  have hr_lt : r < 4 * n := (h_reps v).2.1 r (hsub r hr)
                  have hx_lt : x < 4 * n := ((h_circle v r hr_lt).2.1 x hx).1
                  rw [h_setC_getD c₀ b g x hx_lt, h_setC_getD c₀ b g r hr_lt]
                  rcases List.mem_cons.mp hr with rfl | hrtl
                  · rw [List.contains_iff_mem.mpr hx, List.contains_iff_mem.mpr hr₀_self]
                    rfl
                  · have hx_not : c₀.contains x = false :=
                      Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl x (List.contains_iff_mem.mp hc) hx)
                    have hr_not : c₀.contains r = false :=
                      Bool.eq_false_iff.mpr (fun hc =>
                        h_disj r hrtl r (List.contains_iff_mem.mp hc) (h_circle v r hr_lt).1)
                    rw [hx_not, hr_not]
                    exact hg_const r hrtl x hx
                · intro q hq hq_not
                  rw [h_setC_getD c₀ b g q hq]
                  have hq_not_c₀ : c₀.contains q = false :=
                    Bool.eq_false_iff.mpr (fun hc => hq_not r₀ (by simp) (List.contains_iff_mem.mp hc))
                  rw [hq_not_c₀]
                  exact hg_out q hq (fun r hr => hq_not r (by simp [hr]))
              constructor
              · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
                · exact h_branch false g hg
                · exact h_branch true g hg
              · rintro ⟨hflen, hf_const, hf_out⟩
                let g := setCircleLabelFlat n c₀ false f
                have hg_mem : g ∈ tl.foldr (foldStep v) [List.replicate (4 * n) false] := by
                  rw [ih_mem]
                  refine ⟨h_setC_len c₀ false f, ?_, ?_⟩
                  · intro r hrtl x hx
                    have hr_lt : r < 4 * n := (h_reps v).2.1 r (htl_sub r hrtl)
                    have hx_lt : x < 4 * n := ((h_circle v r hr_lt).2.1 x hx).1
                    have hx_not : c₀.contains x = false :=
                      Bool.eq_false_iff.mpr (fun hc => h_disj r hrtl x (List.contains_iff_mem.mp hc) hx)
                    have hr_not : c₀.contains r = false :=
                      Bool.eq_false_iff.mpr (fun hc =>
                        h_disj r hrtl r (List.contains_iff_mem.mp hc) (h_circle v r hr_lt).1)
                    rw [h_setC_getD c₀ false f x hx_lt, h_setC_getD c₀ false f r hr_lt, hx_not, hr_not]
                    exact hf_const r (by simp [hrtl]) x hx
                  · intro q hq hq_not
                    rw [h_setC_getD c₀ false f q hq]
                    cases hcont : c₀.contains q with
                    | true => rfl
                    | false =>
                        exact hf_out q hq (fun r hr => by
                          rcases List.mem_cons.mp hr with rfl | hrtl
                          · exact fun hmem => by rw [List.contains_iff_mem.mpr hmem] at hcont; cases hcont
                          · exact hq_not r hrtl)
                let b := f.getD r₀ false
                have h_rec : setCircleLabelFlat n c₀ b g = f := by
                  apply List.ext_getElem
                  · rw [h_setC_len, hflen]
                  · intro p hp₁ hp₂
                    rw [h_setC_len] at hp₁
                    have h_lhs := h_setC_getD c₀ b g p hp₁
                    rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp₁)] at h_lhs
                    rw [h_lhs, ← h_getD_lt f p false hp₂]
                    cases hcont : c₀.contains p with
                    | true => exact (hf_const r₀ (by simp) p (List.contains_iff_mem.mp hcont)).symm
                    | false => rw [h_setC_getD c₀ false f p hp₁, hcont]; simp
                cases hb : b
                · rw [hb] at h_rec; exact Or.inl ⟨g, hg_mem, h_rec⟩
                · rw [hb] at h_rec; exact Or.inr ⟨g, hg_mem, h_rec⟩

      have h_lbls : ∀ v : List Bool,
          (allCircleLabelingsFlat D v).Nodup ∧
          (v.length = n → ∀ f : List Bool, f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true) := by
        intro v
        have hfl := h_fold_lbls v (circleRepsFlat D v) (h_reps v).1 (fun _ h => h)
        refine ⟨hfl.1, ?_⟩
        intro hvlen f
        have h_iff := hfl.2 f
        change (f ∈ allCircleLabelingsFlat D v ↔ _) at h_iff
        rw [h_iff, h_valid_iff]
        constructor
        · rintro ⟨hflen, hf_const, _⟩
          refine ⟨hvlen, hflen, ?_⟩
          intro p hp x hx
          obtain ⟨r, hr_mem, hrp⟩ := (h_reps v).2.2.2 p hp
          have hp_in : p ∈ circleOfFlat D v r := (h_same_iff v r p).mp hrp
          have hx_in : x ∈ circleOfFlat D v r :=
            (h_same_iff v r x).mp (h_same_trans v r p x ((h_reps v).2.1 r hr_mem) hrp
              ((h_same_iff v p x).mpr hx))
          rw [hf_const r hr_mem x hx_in, hf_const r hr_mem p hp_in]
        · rintro ⟨_, hflen, hf_const⟩
          refine ⟨hflen, ?_, ?_⟩
          · intro r hr x hx
            exact hf_const r ((h_reps v).2.1 r hr) x hx
          · intro q hq hq_none
            obtain ⟨r, hr_mem, hrq⟩ := (h_reps v).2.2.2 q hq
            exact False.elim (hq_none r hr_mem ((h_same_iff v r q).mp hrq))

      have h_gens_nodup : (allValidLeeGens D).Nodup := by
        unfold allValidLeeGens
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro v _
          exact List.Nodup.map (fun _ _ h => by injection h) (h_lbls v).1
        · refine List.Pairwise.imp ?_ (h_bool_lists n).1
          intro v₁ v₂ hne g hg₁ hg₂
          rcases List.mem_map.mp hg₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hg₂ with ⟨_, _, heq⟩
          injection heq with hv _
          exact hne hv.symm

      have h_gens_mem : ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true := by
        intro ⟨v, f⟩
        unfold allValidLeeGens
        simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨v', hv', f', hf', rfl, rfl⟩
          exact ((h_lbls v').2 (((h_bool_lists n).2 v').mp hv') f').mp hf'
        · intro hval
          have hvlen : v.length = n := ((h_valid_iff v f).mp hval).1
          exact ⟨v, ((h_bool_lists n).2 v).mpr hvlen, f, ((h_lbls v).2 hvlen f).mpr hval, rfl, rfl⟩

      exact ⟨h_wf_parts.1, h_arcs_len, h_arc_full, h_arc_eval, h_res, h_circle,
        h_same_symm, h_same_trans, h_reps, h_valid_iff, h_lbls, h_gens_nodup, h_gens_mem⟩

    
    have h_reps_merge_split : ∀ (D_m D_s : PlanarDiagram) (v_m v_s : List Bool) (z₁ z₂ : ℕ),
        DiagramCircleSpec D_m → DiagramCircleSpec D_s →
        D_m.length = D_s.length →
        z₁ < 4 * D_s.length → z₂ < 4 * D_s.length →
        sameCircleFlat D_s v_s z₁ z₂ = false →
        (∀ p : ℕ, p ∈ circleOfFlat D_m v_m z₁ ↔
          p ∈ circleOfFlat D_s v_s z₁ ∨ p ∈ circleOfFlat D_s v_s z₂) →
        (∀ q < 4 * D_s.length, q ∉ circleOfFlat D_m v_m z₁ →
          ∀ p : ℕ, p ∈ circleOfFlat D_m v_m q ↔ p ∈ circleOfFlat D_s v_s q) →
        (circleRepsFlat D_m v_m).length + 1 = (circleRepsFlat D_s v_s).length := by
      intro D_m D_s v_m v_s z₁ z₂ hSm hSs hlen hz₁ hz₂ hdisj hunion huntouched
      let n := D_s.length
      have hzm₁ : z₁ < 4 * D_m.length := by rw [hlen]; exact hz₁
      rcases hSm with ⟨_, _, _, _, _, hCm, hSym_m, hTr_m, hReps_m, _, _, _, _⟩
      rcases hSs with ⟨_, _, _, _, _, hCs, hSym_s, hTr_s, hReps_s, _, _, _, _⟩
      obtain ⟨r_m, hrm_mem, hrm_z₁⟩ := (hReps_m v_m).2.2.2 z₁ hzm₁
      obtain ⟨r₁, hr₁_mem, hr₁_z₁⟩ := (hReps_s v_s).2.2.2 z₁ hz₁
      obtain ⟨r₂, hr₂_mem, hr₂_z₂⟩ := (hReps_s v_s).2.2.2 z₂ hz₂
      have hrm_lt : r_m < 4 * n := by
        dsimp only [n]; rw [← hlen]; exact (hReps_m v_m).2.1 r_m hrm_mem
      have hr₁_lt : r₁ < 4 * n := (hReps_s v_s).2.1 r₁ hr₁_mem
      have hr₂_lt : r₂ < 4 * n := (hReps_s v_s).2.1 r₂ hr₂_mem
      have hr₁_ne_r₂ : r₁ ≠ r₂ := by
        intro heq; subst heq
        have h12 : sameCircleFlat D_s v_s z₁ z₂ = true :=
          hTr_s v_s z₁ r₁ z₂ hz₁ (by rw [hSym_s v_s z₁ r₁ hz₁ hr₁_lt]; exact hr₁_z₁) hr₂_z₂
        rw [hdisj] at h12; cases h12
      have hrm_in_Cm : r_m ∈ circleOfFlat D_m v_m z₁ := by
        have hs : sameCircleFlat D_m v_m z₁ r_m = true := by
          rw [hSym_m v_m z₁ r_m hzm₁ (by rw [hlen]; exact hrm_lt)]; exact hrm_z₁
        exact List.contains_iff_mem.mp hs
      have hr₁_in_Cm : r₁ ∈ circleOfFlat D_m v_m z₁ := by
        rw [hunion]
        left
        have hs : sameCircleFlat D_s v_s z₁ r₁ = true := by
          rw [hSym_s v_s z₁ r₁ hz₁ hr₁_lt]; exact hr₁_z₁
        exact List.contains_iff_mem.mp hs
      have hr₂_in_Cm : r₂ ∈ circleOfFlat D_m v_m z₁ := by
        rw [hunion]
        right
        have hs : sameCircleFlat D_s v_s z₂ r₂ = true := by
          rw [hSym_s v_s z₂ r₂ hz₂ hr₂_lt]; exact hr₂_z₂
        exact List.contains_iff_mem.mp hs
      have h_rep_m_act : ∀ r ∈ circleRepsFlat D_m v_m, r ∈ circleOfFlat D_m v_m z₁ → r = r_m := by
        intro r hr hr_in
        by_contra hne
        have hr_lt : r < 4 * D_m.length := (hReps_m v_m).2.1 r hr
        have h1 : sameCircleFlat D_m v_m r z₁ = true := by
          rw [hSym_m v_m r z₁ hr_lt hzm₁]; exact List.contains_iff_mem.mpr hr_in
        have h2 : sameCircleFlat D_m v_m r r_m = true :=
          hTr_m v_m r z₁ r_m hr_lt h1 (List.contains_iff_mem.mpr hrm_in_Cm)
        rw [(hReps_m v_m).2.2.1 r hr r_m hrm_mem hne] at h2; cases h2
      have h_rep_s_act : ∀ r ∈ circleRepsFlat D_s v_s, r ∈ circleOfFlat D_m v_m z₁ → r = r₁ ∨ r = r₂ := by
        intro r hr hr_in
        have hr_lt : r < 4 * n := (hReps_s v_s).2.1 r hr
        rcases (hunion r).mp hr_in with h_in1 | h_in2
        · left
          by_contra hne
          have h1 : sameCircleFlat D_s v_s r z₁ = true := by
            rw [hSym_s v_s r z₁ hr_lt hz₁]; exact List.contains_iff_mem.mpr h_in1
          have h2 : sameCircleFlat D_s v_s r r₁ = true := by
            refine hTr_s v_s r z₁ r₁ hr_lt h1 ?_
            rw [hSym_s v_s z₁ r₁ hz₁ hr₁_lt]; exact hr₁_z₁
          rw [(hReps_s v_s).2.2.1 r hr r₁ hr₁_mem hne] at h2; cases h2
        · right
          by_contra hne
          have h1 : sameCircleFlat D_s v_s r z₂ = true := by
            rw [hSym_s v_s r z₂ hr_lt hz₂]; exact List.contains_iff_mem.mpr h_in2
          have h2 : sameCircleFlat D_s v_s r r₂ = true := by
            refine hTr_s v_s r z₂ r₂ hr_lt h1 ?_
            rw [hSym_s v_s z₂ r₂ hz₂ hr₂_lt]; exact hr₂_z₂
          rw [(hReps_s v_s).2.2.1 r hr r₂ hr₂_mem hne] at h2; cases h2
      have h_inact_iff : ∀ p < 4 * n, p ∉ circleOfFlat D_m v_m z₁ →
          (p ∈ circleRepsFlat D_m v_m ↔ p ∈ circleRepsFlat D_s v_s) := by
        intro p hp hp_not
        unfold circleRepsFlat
        rw [hlen]
        simp only [List.mem_filter, List.mem_range, beq_iff_eq]
        have hfn : (fun q => sameCircleFlat D_m v_m p q) = (fun q => sameCircleFlat D_s v_s p q) := by
          funext q
          unfold sameCircleFlat
          have hiff := huntouched p hp hp_not q
          cases h1 : (circleOfFlat D_m v_m p).contains q <;>
            cases h2 : (circleOfFlat D_s v_s p).contains q
          · rfl
          · exfalso; exact Bool.eq_false_iff.mp h1 (List.contains_iff_mem.mpr (hiff.mpr (List.contains_iff_mem.mp h2)))
          · exfalso; exact Bool.eq_false_iff.mp h2 (List.contains_iff_mem.mpr (hiff.mp (List.contains_iff_mem.mp h1)))
          · rfl
        rw [hfn]
      let rest := (circleRepsFlat D_s v_s).filter (fun p => !((circleOfFlat D_m v_m z₁).contains p))
      have h_cont_false : ∀ (l : List ℕ) (x : ℕ), l.contains x = false ↔ x ∉ l :=
        fun l x => Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)
      have hrest_nodup : rest.Nodup := List.Nodup.filter _ (hReps_s v_s).1
      have hrm_not_rest : r_m ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hrm_in_Cm] at hf; simp at hf
      have hr₁_not_rest : r₁ ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hr₁_in_Cm] at hf; simp at hf
      have hr₂_not_rest : r₂ ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hr₂_in_Cm] at hf; simp at hf
      have hperm_m : (circleRepsFlat D_m v_m).Perm (r_m :: rest) := by
        rw [List.perm_ext_iff_of_nodup (hReps_m v_m).1 (List.nodup_cons.mpr ⟨hrm_not_rest, hrest_nodup⟩)]
        intro p
        simp only [List.mem_cons, rest, List.mem_filter, Bool.not_eq_true', h_cont_false]
        constructor
        · intro hp
          by_cases h_in : p ∈ circleOfFlat D_m v_m z₁
          · exact Or.inl (h_rep_m_act p hp h_in)
          · have hp_lt : p < 4 * n := by dsimp only [n]; rw [← hlen]; exact (hReps_m v_m).2.1 p hp
            exact Or.inr ⟨(h_inact_iff p hp_lt h_in).mp hp, h_in⟩
        · rintro (rfl | ⟨hp_s, hp_not⟩)
          · exact hrm_mem
          · exact (h_inact_iff p ((hReps_s v_s).2.1 p hp_s) hp_not).mpr hp_s
      have hperm_s : (circleRepsFlat D_s v_s).Perm (r₁ :: r₂ :: rest) := by
        have hnod_s' : (r₁ :: r₂ :: rest).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hr₁_ne_r₂, hr₁_not_rest],
            List.nodup_cons.mpr ⟨hr₂_not_rest, hrest_nodup⟩⟩
        rw [List.perm_ext_iff_of_nodup (hReps_s v_s).1 hnod_s']
        intro p
        simp only [List.mem_cons, rest, List.mem_filter, Bool.not_eq_true', h_cont_false]
        constructor
        · intro hp
          by_cases h_in : p ∈ circleOfFlat D_m v_m z₁
          · rcases h_rep_s_act p hp h_in with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hp, h_in⟩)
        · rintro (rfl | rfl | ⟨hp_s, _⟩)
          · exact hr₁_mem
          · exact hr₂_mem
          · exact hp_s
      rw [hperm_m.length_eq, hperm_s.length_eq]
      simp

    
    have h_inv_surgery : ∀ (n : ℕ) (α₁ α₂ β : ℕ → ℕ) (col : ℕ → Bool) (C₁ C₂ : ℕ → List ℕ) (u w : ℕ),
        1 ≤ n →
        (∀ p < 4 * n, α₁ p < 4 * n ∧ α₁ (α₁ p) = p ∧ col (α₁ p) = !col p) →
        (∀ p < 4 * n, α₂ p < 4 * n ∧ α₂ (α₂ p) = p ∧ col (α₂ p) = !col p) →
        (∀ p < 4 * n, β p < 4 * n ∧ β (β p) = p ∧ col (β p) = !col p) →
        (∀ p < 4 * n, p ∈ C₁ p ∧
          (∀ x ∈ C₁ p, x < 4 * n ∧ α₁ x ∈ C₁ p ∧ β x ∈ C₁ p) ∧
          (∀ S : Set ℕ, p ∈ S → (∀ x ∈ S, x < 4 * n → α₁ x ∈ S ∧ β x ∈ S) → ∀ x ∈ C₁ p, x ∈ S)) →
        (∀ p < 4 * n, p ∈ C₂ p ∧
          (∀ x ∈ C₂ p, x < 4 * n ∧ α₂ x ∈ C₂ p ∧ β x ∈ C₂ p) ∧
          (∀ S : Set ℕ, p ∈ S → (∀ x ∈ S, x < 4 * n → α₂ x ∈ S ∧ β x ∈ S) → ∀ x ∈ C₂ p, x ∈ S)) →
        (∀ p q : ℕ, p < 4 * n → q < 4 * n → (q ∈ C₁ p ↔ p ∈ C₁ q)) →
        (∀ p q r : ℕ, p < 4 * n → q ∈ C₁ p → r ∈ C₁ q → r ∈ C₁ p) →
        (∀ p q : ℕ, p < 4 * n → q < 4 * n → (q ∈ C₂ p ↔ p ∈ C₂ q)) →
        (∀ p q r : ℕ, p < 4 * n → q ∈ C₂ p → r ∈ C₂ q → r ∈ C₂ p) →
        u < 4 * n → w < 4 * n → u ≠ w → col u = col w →
        α₂ u = α₁ w → α₂ w = α₁ u →
        (∀ z < 4 * n, col z = col u → z ≠ u → z ≠ w → α₂ z = α₁ z) →
        (w ∉ C₁ u →
          (∀ p : ℕ, p ∈ C₂ u ↔ p ∈ C₁ u ∨ p ∈ C₁ w) ∧
          (∀ q < 4 * n, q ∉ C₂ u → ∀ p : ℕ, p ∈ C₂ q ↔ p ∈ C₁ q)) ∧
        (w ∈ C₁ u →
          w ∉ C₂ u ∧
          (∀ p : ℕ, p ∈ C₁ u ↔ p ∈ C₂ u ∨ p ∈ C₂ w) ∧
          (∀ q < 4 * n, q ∉ C₁ u → ∀ p : ℕ, p ∈ C₂ q ↔ p ∈ C₁ q)) := by
      intro n α₁ α₂ β col C₁ C₂ u w _ hα₁ hα₂ hβ hC₁ hC₂ hSym₁ hTr₁ hSym₂ hTr₂
        hu hw huw hcol_uw hα₂_u hα₂_w hα₂_same
      let q₁ := α₁ u
      let q₂ := α₁ w
      have hq₁_lt : q₁ < 4 * n := (hα₁ u hu).1
      have hq₂_lt : q₂ < 4 * n := (hα₁ w hw).1
      have hα₂_q₂ : α₂ q₂ = u := by
        dsimp only [q₂]; rw [← hα₂_u, (hα₂ u hu).2.1]
      have hα₂_q₁ : α₂ q₁ = w := by
        dsimp only [q₁]; rw [← hα₂_w, (hα₂ w hw).2.1]
      have hα₂_other : ∀ z < 4 * n, z ≠ u → z ≠ w → z ≠ q₁ → z ≠ q₂ → α₂ z = α₁ z := by
        intro z hz hzu hzw hzq₁ hzq₂
        by_cases hcz : col z = col u
        · exact hα₂_same z hz hcz hzu hzw
        · have hcz' : col z = !col u := by
            cases h1 : col z <;> cases h2 : col u <;> simp_all
          let x := α₂ z
          have hx_lt : x < 4 * n := (hα₂ z hz).1
          have hcx : col x = col u := by
            dsimp only [x]; rw [(hα₂ z hz).2.2, hcz', Bool.not_not]
          have hxu : x ≠ u := by
            intro heq
            have hz_eq : z = α₂ u := by rw [← (hα₂ z hz).2.1]; exact congrArg α₂ heq
            exact hzq₂ (hz_eq.trans hα₂_u)
          have hxw : x ≠ w := by
            intro heq
            have hz_eq : z = α₂ w := by rw [← (hα₂ z hz).2.1]; exact congrArg α₂ heq
            exact hzq₁ (hz_eq.trans hα₂_w)
          have h_eq : α₂ x = α₁ x := hα₂_same x hx_lt hcx hxu hxw
          have hzx : α₂ x = z := (hα₂ z hz).2.1
          rw [hzx] at h_eq
          have h1 : α₁ z = x := by rw [h_eq, (hα₁ x hx_lt).2.1]
          exact h1.symm

      
      have h_act_union : ∀ p : ℕ, (p ∈ C₂ u ∨ p ∈ C₂ w) ↔ (p ∈ C₁ u ∨ p ∈ C₁ w) := by
        have h_sub12 : ∀ p : ℕ, p ∈ C₂ u ∨ p ∈ C₂ w → p ∈ C₁ u ∨ p ∈ C₁ w := by
          let U₁ : Set ℕ := {x | x ∈ C₁ u ∨ x ∈ C₁ w}
          have hu_U₁ : u ∈ U₁ := Or.inl (hC₁ u hu).1
          have hw_U₁ : w ∈ U₁ := Or.inr (hC₁ w hw).1
          have hq₁_U₁ : q₁ ∈ U₁ := Or.inl ((hC₁ u hu).2.1 u (hC₁ u hu).1).2.1
          have hq₂_U₁ : q₂ ∈ U₁ := Or.inr ((hC₁ w hw).2.1 w (hC₁ w hw).1).2.1
          have hU₁_closed : ∀ x ∈ U₁, x < 4 * n → α₂ x ∈ U₁ ∧ β x ∈ U₁ := by
            intro x hx hx_lt
            refine ⟨?_, ?_⟩
            · by_cases hxu : x = u
              · rw [hxu, hα₂_u]; exact hq₂_U₁
              · by_cases hxw : x = w
                · rw [hxw, hα₂_w]; exact hq₁_U₁
                · by_cases hxq₁ : x = q₁
                  · rw [hxq₁, hα₂_q₁]; exact hw_U₁
                  · by_cases hxq₂ : x = q₂
                    · rw [hxq₂, hα₂_q₂]; exact hu_U₁
                    · rw [hα₂_other x hx_lt hxu hxw hxq₁ hxq₂]
                      rcases hx with hxu₁ | hxw₁
                      · exact Or.inl ((hC₁ u hu).2.1 x hxu₁).2.1
                      · exact Or.inr ((hC₁ w hw).2.1 x hxw₁).2.1
            · rcases hx with hxu₁ | hxw₁
              · exact Or.inl ((hC₁ u hu).2.1 x hxu₁).2.2
              · exact Or.inr ((hC₁ w hw).2.1 x hxw₁).2.2
          intro p hp
          rcases hp with hpu | hpw
          · exact (hC₂ u hu).2.2 U₁ hu_U₁ hU₁_closed p hpu
          · exact (hC₂ w hw).2.2 U₁ hw_U₁ hU₁_closed p hpw
        have h_sub21 : ∀ p : ℕ, p ∈ C₁ u ∨ p ∈ C₁ w → p ∈ C₂ u ∨ p ∈ C₂ w := by
          let U₂ : Set ℕ := {x | x ∈ C₂ u ∨ x ∈ C₂ w}
          have hu_U₂ : u ∈ U₂ := Or.inl (hC₂ u hu).1
          have hw_U₂ : w ∈ U₂ := Or.inr (hC₂ w hw).1
          have hq₂_U₂ : q₂ ∈ U₂ := by
            have h := ((hC₂ u hu).2.1 u (hC₂ u hu).1).2.1
            rw [hα₂_u] at h; exact Or.inl h
          have hq₁_U₂ : q₁ ∈ U₂ := by
            have h := ((hC₂ w hw).2.1 w (hC₂ w hw).1).2.1
            rw [hα₂_w] at h; exact Or.inr h
          have hU₂_closed : ∀ x ∈ U₂, x < 4 * n → α₁ x ∈ U₂ ∧ β x ∈ U₂ := by
            intro x hx hx_lt
            refine ⟨?_, ?_⟩
            · by_cases hxu : x = u
              · rw [hxu]; exact hq₁_U₂
              · by_cases hxw : x = w
                · rw [hxw]; exact hq₂_U₂
                · by_cases hxq₁ : x = q₁
                  · rw [hxq₁]; dsimp only [q₁]; rw [(hα₁ u hu).2.1]; exact hu_U₂
                  · by_cases hxq₂ : x = q₂
                    · rw [hxq₂]; dsimp only [q₂]; rw [(hα₁ w hw).2.1]; exact hw_U₂
                    · rw [← hα₂_other x hx_lt hxu hxw hxq₁ hxq₂]
                      rcases hx with hxu₂ | hxw₂
                      · exact Or.inl ((hC₂ u hu).2.1 x hxu₂).2.1
                      · exact Or.inr ((hC₂ w hw).2.1 x hxw₂).2.1
            · rcases hx with hxu₂ | hxw₂
              · exact Or.inl ((hC₂ u hu).2.1 x hxu₂).2.2
              · exact Or.inr ((hC₂ w hw).2.1 x hxw₂).2.2
          intro p hp
          rcases hp with hpu | hpw
          · exact (hC₁ u hu).2.2 U₂ hu_U₂ hU₂_closed p hpu
          · exact (hC₁ w hw).2.2 U₂ hw_U₂ hU₂_closed p hpw
        intro p
        exact ⟨h_sub12 p, h_sub21 p⟩

      
      have h_untouched : ∀ q < 4 * n, ¬(q ∈ C₁ u ∨ q ∈ C₁ w) → ∀ p : ℕ, p ∈ C₂ q ↔ p ∈ C₁ q := by
        intro q hq hq_not p
        have h_disj1 : ∀ x ∈ C₁ q, x ≠ u ∧ x ≠ w ∧ x ≠ q₁ ∧ x ≠ q₂ := by
          intro x hx
          have hx_lt : x < 4 * n := ((hC₁ q hq).2.1 x hx).1
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hxu; rw [hxu] at hx; exact hq_not (Or.inl ((hSym₁ q u hq hu).mp hx))
          · intro hxw; rw [hxw] at hx; exact hq_not (Or.inr ((hSym₁ q w hq hw).mp hx))
          · intro hxq₁; rw [hxq₁] at hx
            have hu_in : u ∈ C₁ q := by
              have h := ((hC₁ q hq).2.1 q₁ hx).2.1
              dsimp only [q₁] at h; rwa [(hα₁ u hu).2.1] at h
            exact hq_not (Or.inl ((hSym₁ q u hq hu).mp hu_in))
          · intro hxq₂; rw [hxq₂] at hx
            have hw_in : w ∈ C₁ q := by
              have h := ((hC₁ q hq).2.1 q₂ hx).2.1
              dsimp only [q₂] at h; rwa [(hα₁ w hw).2.1] at h
            exact hq_not (Or.inr ((hSym₁ q w hq hw).mp hw_in))
        have h_sub21 : ∀ x ∈ C₂ q, x ∈ C₁ q := by
          refine (hC₂ q hq).2.2 {z | z ∈ C₁ q} (hC₁ q hq).1 ?_
          intro x hx hx_lt
          obtain ⟨h1, h2, h3, h4⟩ := h_disj1 x hx
          rw [hα₂_other x hx_lt h1 h2 h3 h4]
          exact ⟨((hC₁ q hq).2.1 x hx).2.1, ((hC₁ q hq).2.1 x hx).2.2⟩
        have h_sub12 : ∀ x ∈ C₁ q, x ∈ C₂ q := by
          refine (hC₁ q hq).2.2 {z | z ∈ C₂ q} (hC₂ q hq).1 ?_
          intro x hx hx_lt
          have hx1 : x ∈ C₁ q := h_sub21 x hx
          obtain ⟨h1, h2, h3, h4⟩ := h_disj1 x hx1
          rw [← hα₂_other x hx_lt h1 h2 h3 h4]
          exact ⟨((hC₂ q hq).2.1 x hx).2.1, ((hC₂ q hq).2.1 x hx).2.2⟩
        exact ⟨h_sub21 p, h_sub12 p⟩

      
      let τ₁ : ℕ → ℕ := fun z => β (α₁ z)
      let τ₂ : ℕ → ℕ := fun z => β (α₂ z)
      have hτ₁_props : ∀ z < 4 * n, τ₁ z < 4 * n ∧ col (τ₁ z) = col z ∧ α₁ (β (τ₁ z)) = z := by
        intro z hz
        have h1 := hα₁ z hz
        have h2 := hβ (α₁ z) h1.1
        refine ⟨h2.1, ?_, ?_⟩
        · dsimp only [τ₁]; rw [h2.2.2, h1.2.2, Bool.not_not]
        · dsimp only [τ₁]; rw [h2.2.1, h1.2.1]
      have hτ₁_iter : ∀ (k : ℕ) (z : ℕ), z < 4 * n →
          (τ₁^[k]) z < 4 * n ∧ col ((τ₁^[k]) z) = col z ∧
          (∀ y < 4 * n, (τ₁^[k]) z = (τ₁^[k]) y → z = y) := by
        intro k
        induction k with
        | zero =>
            intro z _
            exact ⟨by assumption, rfl, fun _ _ h => h⟩
        | succ k ih =>
            intro z hz
            have ⟨hz_lt, hz_col, hz_inj⟩ := ih z hz
            have ⟨hnext_lt, hnext_col, _⟩ := hτ₁_props ((τ₁^[k]) z) hz_lt
            rw [Function.iterate_succ_apply']
            refine ⟨hnext_lt, hnext_col.trans hz_col, ?_⟩
            intro y hy heq
            rw [Function.iterate_succ_apply'] at heq
            have ⟨hy_lt, _, _⟩ := ih y hy
            have h_inv_z := (hτ₁_props ((τ₁^[k]) z) hz_lt).2.2
            have h_inv_y := (hτ₁_props ((τ₁^[k]) y) hy_lt).2.2
            have h_mid : (τ₁^[k]) z = (τ₁^[k]) y := by
              rw [← h_inv_z, ← h_inv_y, heq]
            exact hz_inj y hy h_mid

      have hτ₁_period : ∀ x < 4 * n, ∃ m : ℕ, 1 ≤ m ∧ (τ₁^[m]) x = x := by
        intro x hx
        have h_not_inj : ¬ Function.Injective (fun k : Fin (4 * n + 1) =>
            (⟨(τ₁^[k.val]) x, (hτ₁_iter k.val x hx).1⟩ : Fin (4 * n))) := by
          intro hinj
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hcard
          omega
        rw [Function.not_injective_iff] at h_not_inj
        rcases h_not_inj with ⟨a, b, hab_eq, hab_ne⟩
        injection hab_eq with hab_val
        have hlt_or_gt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne)
        rcases hlt_or_gt with hlt | hgt
        · refine ⟨b.val - a.val, by omega, ?_⟩
          have hsum : b.val = a.val + (b.val - a.val) := by omega
          rw [hsum, Function.iterate_add_apply] at hab_val
          exact ((hτ₁_iter a.val ((τ₁^[b.val - a.val]) x)
            (hτ₁_iter (b.val - a.val) x hx).1).2.2 x hx hab_val.symm)
        · refine ⟨a.val - b.val, by omega, ?_⟩
          have hsum : a.val = b.val + (a.val - b.val) := by omega
          rw [hsum, Function.iterate_add_apply] at hab_val
          exact ((hτ₁_iter b.val ((τ₁^[a.val - b.val]) x)
            (hτ₁_iter (a.val - b.val) x hx).1).2.2 x hx hab_val)

      have hC₁_orb : ∀ x < 4 * n, ∀ y < 4 * n, col y = col x →
          (y ∈ C₁ x ↔ ∃ k : ℕ, 1 ≤ k ∧ (τ₁^[k]) x = y) := by
        intro x hx y _ hcol_yx
        constructor
        · intro hy_in
          obtain ⟨m₀, hm₀_pos, hm₀_eq⟩ := hτ₁_period x hx
          let Orb : Set ℕ := {z | ∃ k : ℕ, 1 ≤ k ∧ (τ₁^[k]) x = z}
          let Full : Set ℕ := Orb ∪ (α₁ '' Orb)
          have hx_Full : x ∈ Full := Or.inl ⟨m₀, hm₀_pos, hm₀_eq⟩
          have hFull_closed : ∀ z ∈ Full, z < 4 * n → α₁ z ∈ Full ∧ β z ∈ Full := by
            intro z hz hz_lt
            refine ⟨?_, ?_⟩
            · rcases hz with hz_orb | ⟨w₀, hw₀_orb, rfl⟩
              · exact Or.inr ⟨z, hz_orb, rfl⟩
              · rcases hw₀_orb with ⟨k, _, rfl⟩
                rw [(hα₁ ((τ₁^[k]) x) (hτ₁_iter k x hx).1).2.1]
                exact Or.inl ⟨k, by assumption, rfl⟩
            · rcases hz with ⟨k, hk_pos, rfl⟩ | ⟨w₀, ⟨k, hk_pos, rfl⟩, rfl⟩
              · by_cases hk1 : k = 1
                · subst hk1
                  simp only [Function.iterate_one]
                  rw [← hm₀_eq]
                  dsimp only [τ₁]
                  have ha_lt := (hα₁ ((τ₁^[m₀]) x) (hτ₁_iter m₀ x hx).1).1
                  rw [(hβ (α₁ ((τ₁^[m₀]) x)) ha_lt).2.1]
                  exact Or.inr ⟨(τ₁^[m₀]) x, ⟨m₀, hm₀_pos, rfl⟩, rfl⟩
                · have hk_pred : k = (k - 1) + 1 := by omega
                  rw [hk_pred, Function.iterate_succ_apply']
                  dsimp only [τ₁]
                  have ha_lt := (hα₁ ((τ₁^[k - 1]) x) (hτ₁_iter (k - 1) x hx).1).1
                  rw [(hβ (α₁ ((τ₁^[k - 1]) x)) ha_lt).2.1]
                  exact Or.inr ⟨(τ₁^[k - 1]) x, ⟨k - 1, by omega, rfl⟩, rfl⟩
              · exact Or.inl ⟨k + 1, by omega, by rw [Function.iterate_succ_apply']⟩
          rcases (hC₁ x hx).2.2 Full hx_Full hFull_closed y hy_in with hy_orb | ⟨w₀, ⟨k, _, rfl⟩, rfl⟩
          · exact hy_orb
          · exfalso
            have hcw := (hτ₁_iter k x hx).2.1
            have hca := (hα₁ ((τ₁^[k]) x) (hτ₁_iter k x hx).1).2.2
            rw [hcw, hcol_yx] at hca
            cases col x <;> simp at hca
        · rintro ⟨k, hk_pos, rfl⟩
          clear hcol_yx hk_pos
          have h_gen : ∀ m : ℕ, (τ₁^[m]) x ∈ C₁ x := by
            intro m
            induction m with
            | zero => exact (hC₁ x hx).1
            | succ m ih =>
                rw [Function.iterate_succ_apply']
                dsimp only [τ₁]
                have ha := ((hC₁ x hx).2.1 _ ih).2.1
                exact ((hC₁ x hx).2.1 _ ha).2.2
          exact h_gen k

      have hτ₂_in_C₂ : ∀ (k : ℕ) (x : ℕ), x < 4 * n → (τ₂^[k]) x ∈ C₂ x := by
        intro k x hx
        induction k with
        | zero => exact (hC₂ x hx).1
        | succ k ih =>
            rw [Function.iterate_succ_apply']
            dsimp only [τ₂]
            have ha := ((hC₂ x hx).2.1 _ ih).2.1
            exact ((hC₂ x hx).2.1 _ ha).2.2

      refine ⟨?_, ?_⟩
      · 
        intro hw_not_C₁
        have hw_in_C₂ : w ∈ C₂ u := by
          have hex_m := hτ₁_period w hw
          classical
          let m := Nat.find hex_m
          have hm_spec : 1 ≤ m ∧ (τ₁^[m]) w = w := Nat.find_spec hex_m
          have h_walk : ∀ d : ℕ, d < m → (τ₂^[d + 1]) u = (τ₁^[d + 1]) w := by
            intro d
            induction d with
            | zero =>
                intro _
                simp only [Nat.zero_add, Function.iterate_one]
                dsimp only [τ₂, τ₁]
                rw [hα₂_u]
            | succ d ih =>
                intro hd_lt
                have hd_prev := ih (by omega)
                let y := (τ₁^[d + 1]) w
                have hy_lt : y < 4 * n := (hτ₁_iter (d + 1) w hw).1
                have hy_col : col y = col u := (hτ₁_iter (d + 1) w hw).2.1.trans hcol_uw.symm
                have hy_ne_w : y ≠ w := by
                  intro hyw
                  exact Nat.find_min hex_m (show d + 1 < m by omega) ⟨by omega, hyw⟩
                have hy_ne_u : y ≠ u := by
                  intro hyu
                  have hu_in_w : u ∈ C₁ w :=
                    (hC₁_orb w hw u hu hcol_uw).mpr ⟨d + 1, by omega, hyu⟩
                  exact hw_not_C₁ ((hSym₁ w u hw hu).mp hu_in_w)
                have hτ_eq : τ₂ y = τ₁ y := by
                  dsimp only [τ₂, τ₁]
                  rw [hα₂_same y hy_lt hy_col hy_ne_u hy_ne_w]
                rw [Function.iterate_succ_apply' τ₂ (d + 1) u, hd_prev]
                change τ₂ y = (τ₁^[d + 1 + 1]) w
                rw [Function.iterate_succ_apply' τ₁ (d + 1) w]
                exact hτ_eq
          have hm_eq : (τ₂^[m]) u = w := by
            have hm_pred : m = (m - 1) + 1 := by omega
            have hstep := h_walk (m - 1) (by omega)
            rw [← hm_pred] at hstep
            exact hstep.trans hm_spec.2
          rw [← hm_eq]
          exact hτ₂_in_C₂ m u hu
        have hC₂_uw_eq : ∀ p : ℕ, p ∈ C₂ u ↔ p ∈ C₁ u ∨ p ∈ C₁ w := by
          intro p
          rw [← h_act_union p]
          constructor
          · exact Or.inl
          · rintro (hpu | hpw)
            · exact hpu
            · exact hTr₂ u w p hu hw_in_C₂ hpw
        refine ⟨hC₂_uw_eq, ?_⟩
        intro q hq hq_not
        apply h_untouched q hq
        rwa [← hC₂_uw_eq q]
      · 
        intro hw_in_C₁
        have hex_s : ∃ s : ℕ, 1 ≤ s ∧ (τ₁^[s]) u = w :=
          (hC₁_orb u hu w hw hcol_uw.symm).mp hw_in_C₁
        classical
        let s := Nat.find hex_s
        have hs_spec : 1 ≤ s ∧ (τ₁^[s]) u = w := Nat.find_spec hex_s
        let B_S : Set ℕ := {x | ∃ k : ℕ, 1 ≤ k ∧ k ≤ s ∧ (τ₁^[k]) u = x}
        let B_full : Set ℕ := B_S ∪ (α₂ '' B_S)
        have hw_BS : w ∈ B_S := ⟨s, hs_spec.1, le_refl s, hs_spec.2⟩
        have hu_not_BS : u ∉ B_S := by
          rintro ⟨k, hk1, hks, hku⟩
          have hk_lt_s : k < s := by
            by_contra hge
            have hkeq : k = s := by omega
            rw [hkeq, hs_spec.2] at hku
            exact huw hku.symm
          have h_diff : (τ₁^[s - k]) u = w := by
            have h1 : (τ₁^[s - k]) ((τ₁^[k]) u) = (τ₁^[s]) u := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
            rw [hku, hs_spec.2] at h1
            exact h1
          exact Nat.find_min hex_s (show s - k < s by omega) ⟨by omega, h_diff⟩
        have hu_not_Bfull : u ∉ B_full := by
          rintro (hu_in | ⟨x, ⟨k, _, _, rfl⟩, hax⟩)
          · exact hu_not_BS hu_in
          · have hx_lt : (τ₁^[k]) u < 4 * n := (hτ₁_iter k u hu).1
            have hx_col : col ((τ₁^[k]) u) = col u := (hτ₁_iter k u hu).2.1
            have hca := (hα₂ ((τ₁^[k]) u) hx_lt).2.2
            rw [hax, hx_col] at hca
            cases col u <;> simp at hca
        have hBS_fwd : ∀ x ∈ B_S, τ₂ x ∈ B_S := by
          rintro x ⟨k, hk1, hks, rfl⟩
          by_cases hk_eq : k = s
          · rw [hk_eq, hs_spec.2]
            refine ⟨1, le_refl 1, hs_spec.1, ?_⟩
            simp only [Function.iterate_one]
            dsimp only [τ₁, τ₂]
            rw [hα₂_w]
          · have hk_lt : k < s := by omega
            let y := (τ₁^[k]) u
            have hy_lt : y < 4 * n := (hτ₁_iter k u hu).1
            have hy_col : col y = col u := (hτ₁_iter k u hu).2.1
            have hy_ne_u : y ≠ u := fun heq => hu_not_BS ⟨k, hk1, hks, heq⟩
            have hy_ne_w : y ≠ w := fun heq => Nat.find_min hex_s hk_lt ⟨hk1, heq⟩
            have hτ_eq : τ₂ y = τ₁ y := by
              dsimp only [τ₂, τ₁]
              rw [hα₂_same y hy_lt hy_col hy_ne_u hy_ne_w]
            refine ⟨k + 1, by omega, by omega, ?_⟩
            rw [Function.iterate_succ_apply']
            exact hτ_eq.symm
        have hBS_bwd : ∀ z ∈ B_S, ∃ y ∈ B_S, τ₂ y = z := by
          rintro z ⟨k, hk1, hks, rfl⟩
          by_cases hk_one : k = 1
          · subst hk_one
            refine ⟨w, hw_BS, ?_⟩
            simp only [Function.iterate_one]
            dsimp only [τ₂, τ₁]
            rw [hα₂_w]
          · have hk_pred_lt : k - 1 < s := by omega
            let y := (τ₁^[k - 1]) u
            have hy_BS : y ∈ B_S := ⟨k - 1, by omega, by omega, rfl⟩
            have hy_lt : y < 4 * n := (hτ₁_iter (k - 1) u hu).1
            have hy_col : col y = col u := (hτ₁_iter (k - 1) u hu).2.1
            have hy_ne_u : y ≠ u := fun heq => hu_not_BS (heq ▸ hy_BS)
            have hy_ne_w : y ≠ w := fun heq => Nat.find_min hex_s hk_pred_lt ⟨by omega, heq⟩
            refine ⟨y, hy_BS, ?_⟩
            have hτ_eq : τ₂ y = τ₁ y := by
              dsimp only [τ₂, τ₁]
              rw [hα₂_same y hy_lt hy_col hy_ne_u hy_ne_w]
            rw [hτ_eq]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, Function.iterate_succ_apply']
        have hBfull_closed : ∀ x ∈ B_full, x < 4 * n → α₂ x ∈ B_full ∧ β x ∈ B_full := by
          intro x hx hx_lt
          refine ⟨?_, ?_⟩
          · rcases hx with hx_BS | ⟨y, hy_BS, rfl⟩
            · exact Or.inr ⟨x, hx_BS, rfl⟩
            · rcases hy_BS with ⟨k, hk1, hks, rfl⟩
              rw [(hα₂ ((τ₁^[k]) u) (hτ₁_iter k u hu).1).2.1]
              exact Or.inl ⟨k, hk1, hks, rfl⟩
          · rcases hx with hx_BS | ⟨y, hy_BS, rfl⟩
            · obtain ⟨y, hy_BS, hy_eq⟩ := hBS_bwd x hx_BS
              rw [← hy_eq]
              dsimp only [τ₂]
              rcases hy_BS with ⟨k, hk1, hks, rfl⟩
              have ha_lt := (hα₂ ((τ₁^[k]) u) (hτ₁_iter k u hu).1).1
              rw [(hβ (α₂ ((τ₁^[k]) u)) ha_lt).2.1]
              exact Or.inr ⟨(τ₁^[k]) u, ⟨k, hk1, hks, rfl⟩, rfl⟩
            · exact Or.inl (hBS_fwd y hy_BS)
        have hw_not_C₂u : w ∉ C₂ u := by
          intro hw_in
          have hu_in_w : u ∈ C₂ w := (hSym₂ u w hu hw).mp hw_in
          have hu_in_Bfull : u ∈ B_full :=
            (hC₂ w hw).2.2 B_full (Or.inl hw_BS) hBfull_closed u hu_in_w
          exact hu_not_Bfull hu_in_Bfull
        have hC₁u_eq : ∀ p : ℕ, p ∈ C₁ u ↔ p ∈ C₂ u ∨ p ∈ C₂ w := by
          intro p
          rw [h_act_union p]
          constructor
          · exact Or.inl
          · rintro (hpu | hpw)
            · exact hpu
            · exact hTr₁ u w p hu hw_in_C₁ hpw
        refine ⟨hw_not_C₂u, hC₁u_eq, ?_⟩
        intro q hq hq_not
        apply h_untouched q hq
        rintro (hqu | hqw)
        · exact hq_not hqu
        · exact hq_not (hTr₁ u w q hu hw_in_C₁ hqw)

    
    have h_cb_flips : ∀ M : CheckerboardLink, IsValidCheckerboardLink M → 1 ≤ M.crossings.length →
        DiagramCircleSpec M.crossings →
        let D := M.crossings
        let n := D.length
        let cb := fun p => M.cornerColor.getD p false
        (∀ p < 4 * n, M.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false = !cb p) ∧
        (∀ p < 4 * n, cb (sigmaArcFlat D p) = !cb p) ∧
        (∀ (v : List Bool) (p : ℕ), p < 4 * n → cb (sigmaResFlat v p) = !cb p) ∧
        (∀ r < n, cb (4 * r + 2) = cb (4 * r)) := by
      intro M hM _ _
      let D := M.crossings
      let n := D.length
      let cb := fun p => M.cornerColor.getD p false
      rcases hM with ⟨_, _, _, _, _, hCB1, hCB2, _, _, _, _, _⟩
      have h_prev : ∀ p < 4 * n, M.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false = !cb p := by
        intro p hp
        have hr : p / 4 < n := by omega
        let j3 := (p % 4 + 3) % 4
        have hj3 : j3 < 4 := by omega
        have hstep := hCB1 (p / 4) hr j3 hj3
        have hmod : 4 * (p / 4) + (j3 + 1) % 4 = p := by dsimp only [j3]; omega
        rw [hmod] at hstep
        dsimp only [cb]
        rw [hstep, Bool.not_not]
      have h_arc_cb : ∀ p < 4 * n, cb (sigmaArcFlat D p) = !cb p := by
        intro p hp
        have hr : p / 4 < n := by omega
        have hj : p % 4 < 4 := by omega
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        have h2 := hCB2 (p / 4) hr (p % 4) hj
        rw [hp_eq] at h2
        dsimp only [cb]
        exact h2.trans (h_prev p hp)
      have h_cb_r : ∀ r < n,
          cb (4 * r + 1) = !cb (4 * r) ∧ cb (4 * r + 2) = cb (4 * r) ∧ cb (4 * r + 3) = !cb (4 * r) := by
        intro r hr
        have h0 := hCB1 r hr 0 (by omega)
        have h1 := hCB1 r hr 1 (by omega)
        have h2 := hCB1 r hr 2 (by omega)
        dsimp only [cb] at *
        simp only [Nat.reduceAdd, Nat.reduceMod, add_zero] at h0 h1 h2
        refine ⟨h0, ?_, ?_⟩
        · rw [h1, h0, Bool.not_not]
        · rw [h2, h1, h0, Bool.not_not]
      have h_res_cb : ∀ (v : List Bool) (p : ℕ), p < 4 * n → cb (sigmaResFlat v p) = !cb p := by
        intro v p hp
        have hr : p / 4 < n := by omega
        obtain ⟨hc1, hc2, hc3⟩ := h_cb_r (p / 4) hr
        have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        rcases hj with hj | hj | hj | hj <;> cases hv : v.getD (p / 4) false
        all_goals
          have hp_eq : p = 4 * (p / 4) + p % 4 := by omega
          dsimp only [sigmaResFlat]
          rw [hv, hj]
          rw [hj] at hp_eq
          simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hp_eq ⊢
          conv_rhs => rw [hp_eq]
          try rw [hc1]
          try rw [hc2]
          try rw [hc3]
          try rw [Bool.not_not]
      exact ⟨h_prev, h_arc_cb, h_res_cb, fun r hr => (h_cb_r r hr).2.1⟩

    
    have h_flip : ∀ (M : CheckerboardLink), IsValidCheckerboardLink M → 1 ≤ M.crossings.length →
        DiagramCircleSpec M.crossings →
        ∀ v : List Bool, v.length = M.crossings.length →
        ∀ r < M.crossings.length, v.getD r false = false →
          BinaryCircleSurgery M.crossings M.crossings v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) := by
      intro M hM hn hSpec v hv_len r hr hvr
      let D := M.crossings
      let n := D.length
      let v' := v.set r true
      let cb := fun p => M.cornerColor.getD p false
      obtain ⟨_, h_arc_cb, h_res_cb, h_cb_02⟩ := h_cb_flips M hM hn hSpec
      have hSpec_keep : DiagramCircleSpec D := hSpec
      rcases hSpec with ⟨_, _, h_arc_full, _, h_res, h_circle, h_same_symm, h_same_trans, _, _, _, _, _⟩
      have hv'_len : v'.length = n := by dsimp only [v', n, D]; simp [hv_len]
      have hv'_r : v'.getD r false = true := by
        dsimp only [v']
        rw [h_getD_lt _ r false (by simp [hv_len]; exact hr)]
        simp
      have h4r : 4 * r < 4 * n := by dsimp only [n, D]; omega
      have h4r1 : 4 * r + 1 < 4 * n := by dsimp only [n, D]; omega
      have h4r2 : 4 * r + 2 < 4 * n := by dsimp only [n, D]; omega
      have h_res_v_0 : sigmaResFlat v (4 * r) = 4 * r + 1 := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * r) / 4 = r ∧ (4 * r) % 4 = 0 := by omega
        rw [hd.1, hd.2, hvr]; simp
      have h_res_v_2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 2) / 4 = r ∧ (4 * r + 2) % 4 = 2 := by omega
        rw [hd.1, hd.2, hvr]; simp
      have h_res_v'_0 : sigmaResFlat v' (4 * r) = 4 * r + 3 := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * r) / 4 = r ∧ (4 * r) % 4 = 0 := by omega
        rw [hd.1, hd.2, hv'_r]; simp
      have h_res_v'_2 : sigmaResFlat v' (4 * r + 2) = 4 * r + 1 := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 2) / 4 = r ∧ (4 * r + 2) % 4 = 2 := by omega
        rw [hd.1, hd.2, hv'_r]; simp
      have h_res_same : ∀ z < 4 * n, cb z = cb (4 * r) → z ≠ 4 * r → z ≠ 4 * r + 2 →
          sigmaResFlat v' z = sigmaResFlat v z := by
        intro z hz hcz hne0 hne2
        have hzr_ne : z / 4 ≠ r := by
          intro heq
          have hj : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
          rcases hj with hj | hj | hj | hj
          · exact hne0 (by omega)
          · have hz_eq : z = 4 * r + 1 := by omega
            have hc1 : cb (4 * r + 1) = !cb (4 * r) := by
              rw [← h_res_v_0]; exact h_res_cb v (4 * r) h4r
            rw [hz_eq, hc1] at hcz
            cases cb (4 * r) <;> simp at hcz
          · exact hne2 (by omega)
          · have hz_eq : z = 4 * r + 3 := by omega
            have hc3 : cb (4 * r + 3) = !cb (4 * r + 2) := by
              rw [← h_res_v_2]; exact h_res_cb v (4 * r + 2) h4r2
            have h02 : cb (4 * r + 2) = cb (4 * r) := h_cb_02 r hr
            rw [hz_eq, hc3, h02] at hcz
            cases cb (4 * r) <;> simp at hcz
        unfold sigmaResFlat
        dsimp only
        have hget_eq : v'.getD (z / 4) false = v.getD (z / 4) false := by
          by_cases hlt : z / 4 < v.length
          · dsimp only [v']
            rw [h_getD_lt _ (z / 4) false (by simp [hlt]), h_getD_lt v (z / 4) false hlt,
              List.getElem_set_ne (Ne.symm hzr_ne)]
          · have hge' : v'.length ≤ z / 4 := by simp [v']; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge',
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rw [hget_eq]
      have h_sym_mem : ∀ (u₀ : List Bool) (a b : ℕ), a < 4 * n → b < 4 * n →
          (b ∈ circleOfFlat D u₀ a ↔ a ∈ circleOfFlat D u₀ b) := by
        intro u₀ a b ha hb
        rw [← List.contains_iff_mem, ← List.contains_iff_mem]
        change sameCircleFlat D u₀ a b = true ↔ sameCircleFlat D u₀ b a = true
        rw [h_same_symm u₀ a b ha hb]
      have h_tr_mem : ∀ (u₀ : List Bool) (a b c : ℕ), a < 4 * n →
          b ∈ circleOfFlat D u₀ a → c ∈ circleOfFlat D u₀ b → c ∈ circleOfFlat D u₀ a := by
        intro u₀ a b c ha hab hbc
        rw [← List.contains_iff_mem] at hab hbc ⊢
        exact h_same_trans u₀ a b c ha hab hbc
      have h_surg := h_inv_surgery n (sigmaResFlat v) (sigmaResFlat v') (sigmaArcFlat D) cb
        (circleOfFlat D v) (circleOfFlat D v') (4 * r) (4 * r + 2) hn
        (fun p hp => ⟨(h_res v p hp).1, (h_res v p hp).2, h_res_cb v p hp⟩)
        (fun p hp => ⟨(h_res v' p hp).1, (h_res v' p hp).2, h_res_cb v' p hp⟩)
        (fun p hp => ⟨(h_arc_full p hp).1, (h_arc_full p hp).2.2.1, h_arc_cb p hp⟩)
        (fun p hp => ⟨(h_circle v p hp).1,
          fun x hx => ⟨((h_circle v p hp).2.1 x hx).1, ((h_circle v p hp).2.1 x hx).2.2,
            ((h_circle v p hp).2.1 x hx).2.1⟩,
          fun S hpS hSc => (h_circle v p hp).2.2 S hpS (fun x hx hlt => ⟨(hSc x hx hlt).2, (hSc x hx hlt).1⟩)⟩)
        (fun p hp => ⟨(h_circle v' p hp).1,
          fun x hx => ⟨((h_circle v' p hp).2.1 x hx).1, ((h_circle v' p hp).2.1 x hx).2.2,
            ((h_circle v' p hp).2.1 x hx).2.1⟩,
          fun S hpS hSc => (h_circle v' p hp).2.2 S hpS (fun x hx hlt => ⟨(hSc x hx hlt).2, (hSc x hx hlt).1⟩)⟩)
        (h_sym_mem v) (h_tr_mem v) (h_sym_mem v') (h_tr_mem v')
        h4r h4r2 (by omega) (h_cb_02 r hr).symm
        (h_res_v'_0.trans h_res_v_2.symm) (h_res_v'_2.trans h_res_v_0.symm) h_res_same
      have h_4r2_in_4r1 : 4 * r + 2 ∈ circleOfFlat D v' (4 * r + 1) := by
        have h1_in_2 : 4 * r + 1 ∈ circleOfFlat D v' (4 * r + 2) := by
          rw [← h_res_v'_2]
          exact ((h_circle v' (4 * r + 2) h4r2).2.1 _ (h_circle v' (4 * r + 2) h4r2).1).2.2
        exact (h_sym_mem v' (4 * r + 2) (4 * r + 1) h4r2 h4r1).mp h1_in_2
      have h_c1_eq_c2 : ∀ p : ℕ, p ∈ circleOfFlat D v' (4 * r + 1) ↔ p ∈ circleOfFlat D v' (4 * r + 2) := by
        intro p
        constructor
        · intro hp; exact h_tr_mem v' (4 * r + 2) (4 * r + 1) p h4r2
            ((h_sym_mem v' (4 * r + 1) (4 * r + 2) h4r1 h4r2).mp h_4r2_in_4r1) hp
        · intro hp; exact h_tr_mem v' (4 * r + 1) (4 * r + 2) p h4r1 h_4r2_in_4r1 hp
      refine ⟨rfl, hv_len, hv'_len, h4r, h4r2, h4r, h4r1, (h_circle v' (4 * r) h4r).1, h_4r2_in_4r1, ?_, ?_⟩
      · intro hsame_f
        have hw_not : 4 * r + 2 ∉ circleOfFlat D v (4 * r) := by
          intro hin
          have hs : sameCircleFlat D v (4 * r) (4 * r + 2) = true := List.contains_iff_mem.mpr hin
          rw [hsame_f] at hs; cases hs
        obtain ⟨hunion, hunt⟩ := h_surg.1 hw_not
        refine ⟨hunion, hunt, ?_⟩
        exact h_reps_merge_split D D v' v (4 * r) (4 * r + 2) hSpec_keep hSpec_keep rfl h4r h4r2
          hsame_f hunion hunt
      · intro hsame_t
        have hw_in : 4 * r + 2 ∈ circleOfFlat D v (4 * r) := List.contains_iff_mem.mp hsame_t
        obtain ⟨hw_not', hunion', hunt'⟩ := h_surg.2 hw_in
        have hdisj' : sameCircleFlat D v' (4 * r) (4 * r + 1) = false := by
          apply Bool.eq_false_iff.mpr
          intro hs
          have h1 : 4 * r + 1 ∈ circleOfFlat D v' (4 * r) := List.contains_iff_mem.mp hs
          exact hw_not' (h_tr_mem v' (4 * r) (4 * r + 1) (4 * r + 2) h4r h1 h_4r2_in_4r1)
        have hunion_4r1 : ∀ p : ℕ, p ∈ circleOfFlat D v (4 * r) ↔
            p ∈ circleOfFlat D v' (4 * r) ∨ p ∈ circleOfFlat D v' (4 * r + 1) := by
          intro p
          rw [hunion' p, h_c1_eq_c2 p]
        have hlen_eq : (circleRepsFlat D v).length + 1 = (circleRepsFlat D v').length :=
          h_reps_merge_split D D v v' (4 * r) (4 * r + 1) hSpec_keep hSpec_keep rfl h4r h4r1
            hdisj' hunion_4r1 (fun q hq hq_not p => (hunt' q hq hq_not p).symm)
        exact ⟨hdisj', hunion_4r1, hunt', hlen_eq.symm⟩

    
    have h_set_port : ∀ (M_cr : PlanarDiagram) (p a : ℕ), p < 4 * M_cr.length →
        (setDiagramPort M_cr p a).length = M_cr.length ∧
        (∀ r : ℕ, (hr₁ : r < M_cr.length) → (hr₂ : r < (setDiagramPort M_cr p a).length) →
          crossingIsPos ((setDiagramPort M_cr p a)[r]'hr₂) = crossingIsPos (M_cr[r]'hr₁)) ∧
        (∀ x < 4 * M_cr.length,
          (diagramAllArcsFlat (setDiagramPort M_cr p a)).getD x 0 =
            if x = p then a else (diagramAllArcsFlat M_cr).getD x 0) := by
      intro M_cr p a hp
      have hr_lt : p / 4 < M_cr.length := by omega
      have hlen_eq : (setDiagramPort M_cr p a).length = M_cr.length := by
        unfold setDiagramPort; dsimp only; rw [dif_pos hr_lt]; simp
      have hpos_eq : ∀ r : ℕ, (hr₁ : r < M_cr.length) → (hr₂ : r < (setDiagramPort M_cr p a).length) →
          crossingIsPos ((setDiagramPort M_cr p a)[r]'hr₂) = crossingIsPos (M_cr[r]'hr₁) := by
        intro r hr₁ hr₂
        have h_eq_set : (setDiagramPort M_cr p a)[r]'hr₂ =
            (M_cr.set (p / 4) (setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a))[r]'(by simp [hr₁]) := by
          have hdef : setDiagramPort M_cr p a =
              M_cr.set (p / 4) (setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a) := by
            unfold setDiagramPort; dsimp only; rw [dif_pos hr_lt]
          simp [hdef]
        rw [h_eq_set]
        by_cases hrr : r = p / 4
        · subst hrr
          rw [List.getElem_set_self]
          have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
          rcases hj with hj | hj | hj | hj <;> simp [setCrossingPort, crossingIsPos, hj]
        · rw [List.getElem_set_ne (Ne.symm hrr)]
      have harcs_get : ∀ (D₀ : PlanarDiagram) (x : ℕ) (hx_cr : x / 4 < D₀.length),
          (diagramAllArcsFlat D₀).getD x 0 =
            let c := D₀[x / 4]'hx_cr
            ([c.1, c.2.1, c.2.2.1, c.2.2.2.1]).getD (x % 4) 0 := by
        intro D₀
        induction D₀ with
        | nil => intro x hx; simp at hx
        | cons c₀ tl ih =>
            intro x hx_cr
            unfold diagramAllArcsFlat
            rw [List.flatMap_cons]
            change ([c₀.1, c₀.2.1, c₀.2.2.1, c₀.2.2.2.1] ++ diagramAllArcsFlat tl).getD x 0 = _
            by_cases hx4 : x < 4
            · have hdiv : x / 4 = 0 := by omega
              have hmod : x % 4 = x := by omega
              have hlen4 : ([c₀.1, c₀.2.1, c₀.2.2.1, c₀.2.2.2.1] : List ℕ).length = 4 := rfl
              rw [h_getD_lt _ x 0 (by simp; omega),
                List.getElem_append_left (by rw [hlen4]; exact hx4),
                ← h_getD_lt _ x 0 (by rw [hlen4]; exact hx4)]
              simp [hdiv, hmod]
            · have hsub_div : (x - 4) / 4 = x / 4 - 1 := by omega
              have hsub_mod : (x - 4) % 4 = x % 4 := by omega
              have hdiv_pos : 1 ≤ x / 4 := by omega
              have hx_sub_lt : (x - 4) / 4 < tl.length := by simp at hx_cr; omega
              have hlen_tl : (diagramAllArcsFlat tl).length = 4 * tl.length := by
                clear ih hx_cr hx_sub_lt
                induction tl with
                | nil => rfl
                | cons _ _ iht =>
                    simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append,
                      List.length_cons, List.length_nil] at iht ⊢; omega
              have hlen4 : ([c₀.1, c₀.2.1, c₀.2.2.1, c₀.2.2.2.1] : List ℕ).length = 4 := rfl
              have hx_tot : x < ([c₀.1, c₀.2.1, c₀.2.2.1, c₀.2.2.2.1] ++ diagramAllArcsFlat tl).length := by
                rw [List.length_append, hlen4, hlen_tl]; simp at hx_cr; omega
              rw [h_getD_lt _ x 0 hx_tot, List.getElem_append_right (by rw [hlen4]; omega)]
              simp only [hlen4]
              change (diagramAllArcsFlat tl)[x - 4]'(by rw [hlen_tl]; omega) = _
              rw [← h_getD_lt (diagramAllArcsFlat tl) (x - 4) 0 (by rw [hlen_tl]; omega),
                ih (x - 4) hx_sub_lt, hsub_mod]
              have hdiv_succ : x / 4 = (x - 4) / 4 + 1 := by omega
              simp [hdiv_succ]
      refine ⟨hlen_eq, hpos_eq, ?_⟩
      intro x hx
      have hxr : x / 4 < M_cr.length := by omega
      have hxr' : x / 4 < (setDiagramPort M_cr p a).length := by rw [hlen_eq]; exact hxr
      rw [harcs_get (setDiagramPort M_cr p a) x hxr', harcs_get M_cr x hxr]
      dsimp only
      have hdef : setDiagramPort M_cr p a =
          M_cr.set (p / 4) (setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a) := by
        unfold setDiagramPort; dsimp only; rw [dif_pos hr_lt]
      have h_elem_eq : (setDiagramPort M_cr p a)[x / 4]'hxr' =
          (M_cr.set (p / 4) (setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a))[x / 4]'(by simp [hxr]) := by
        simp [hdef]
      rw [h_elem_eq]
      by_cases hdiv_eq : x / 4 = p / 4
      · have hget_set : (M_cr.set (p / 4) (setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a))[x / 4]'(by simp [hxr]) =
            setCrossingPort (M_cr[p / 4]'hr_lt) (p % 4) a := by
          simp [hdiv_eq]
        rw [hget_set]
        have h_same_cr : M_cr[x / 4]'hxr = M_cr[p / 4]'hr_lt := by congr 1
        rw [h_same_cr]
        have hjx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        have hjp : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        by_cases hxp : x = p
        · subst hxp
          rw [if_pos rfl]
          rcases hjp with hjp | hjp | hjp | hjp <;> rw [hjp] <;> rfl
        · rw [if_neg hxp]
          have hmod_ne : x % 4 ≠ p % 4 := fun h => hxp (by omega)
          rcases hjx with hjx | hjx | hjx | hjx <;> rcases hjp with hjp | hjp | hjp | hjp
          all_goals
            first
            | exact False.elim (hmod_ne (hjx.trans hjp.symm))
            | (rw [hjx, hjp]; rfl)
      · rw [List.getElem_set_ne (Ne.symm hdiv_eq)]
        have hx_ne_p : x ≠ p := fun heq => hdiv_eq (congrArg (· / 4) heq)
        simp [hx_ne_p]

    have h_pos_neg_eq : ∀ D₁ D₂ : PlanarDiagram,
        D₁.length = D₂.length →
        (∀ r : ℕ, (hr₁ : r < D₁.length) → (hr₂ : r < D₂.length) →
          crossingIsPos (D₁[r]'hr₁) = crossingIsPos (D₂[r]'hr₂)) →
        numPosCrossings D₁ = numPosCrossings D₂ ∧ numNegCrossings D₁ = numNegCrossings D₂ := by
      intro D₁
      induction D₁ with
      | nil =>
          intro D₂ hlen _
          cases D₂ with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hlen
      | cons c₁ tl₁ ih =>
          intro D₂ hlen hcr
          cases D₂ with
          | nil => simp at hlen
          | cons c₂ tl₂ =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hc0 : crossingIsPos c₁ = crossingIsPos c₂ :=
                hcr 0 (by simp) (by simp)
              have htl := ih tl₂ hlen (fun r hr₁ hr₂ =>
                hcr (r + 1) (Nat.succ_lt_succ hr₁) (Nat.succ_lt_succ hr₂))
              unfold numPosCrossings numNegCrossings at htl ⊢
              simp only [List.filter_cons, hc0]
              cases crossingIsPos c₂ <;> simp [htl.1, htl.2]

    have h_saddle : ∀ (L L' : CheckerboardLink) (pA pB : ℕ),
        IsValidCheckerboardLink L → IsValidCheckerboardLink L' →
        pA < 4 * L.crossings.length → pB < 4 * L.crossings.length →
        refPortIn L.crossings pA = false → refPortIn L.crossings pB = false →
        (diagramAllArcsFlat L.crossings).getD pA 0 ≠ (diagramAllArcsFlat L.crossings).getD pB 0 →
        L.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
          L.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false →
        L' = applyMorseSaddle L pA pB →
        DiagramCircleSpec L.crossings → DiagramCircleSpec L'.crossings →
        L'.crossings.length = L.crossings.length ∧
        numPosCrossings L'.crossings = numPosCrossings L.crossings ∧
        numNegCrossings L'.crossings = numNegCrossings L.crossings ∧
        (∀ p : ℕ, refPortIn L'.crossings p = refPortIn L.crossings p) ∧
        (∀ v : List Bool, v.length = L.crossings.length →
          BinaryCircleSurgery L.crossings L'.crossings v v pA pB pA pB) := by
      intro L L' pA pB hL _ hpA hpB hOutA hOutB hDist hCol hSad hSpecL hSpecL'
      let D := L.crossings
      let D' := L'.crossings
      let n := D.length
      have hn : 1 ≤ n := by dsimp only [n, D]; omega
      let aA := (diagramAllArcsFlat D).getD pA 0
      let aB := (diagramAllArcsFlat D).getD pB 0
      let qA := sigmaArcFlat D pA
      let qB := sigmaArcFlat D pB
      have hD'_eq : D' = setDiagramPort (setDiagramPort D qA aB) qB aA := by
        dsimp only [D', D, aA, aB, qA, qB]
        rw [hSad]
        unfold applyMorseSaddle
        dsimp only
        split_ifs <;> rfl
      have hSpecL_keep := hSpecL
      have hSpecL'_keep := hSpecL'
      rcases hSpecL with ⟨_, _, h_arc_L, _, h_res_L, h_circ_L, h_sym_L, h_tr_L, _, _, _, _, _⟩
      rcases hSpecL' with ⟨_, _, h_arc_L', h_eval_L', _, h_circ_L', h_sym_L', h_tr_L', _, _, _, _, _⟩
      have hqA_lt : qA < 4 * n := (h_arc_L pA hpA).1
      have hqB_lt : qB < 4 * n := (h_arc_L pB hpB).1
      have hsp1 := h_set_port D qA aB hqA_lt
      let D₁ := setDiagramPort D qA aB
      have hqB_lt1 : qB < 4 * D₁.length := by rw [hsp1.1]; exact hqB_lt
      have hsp2 := h_set_port D₁ qB aA hqB_lt1
      have hlen_D' : D'.length = n := by rw [hD'_eq, hsp2.1, hsp1.1]
      have hcr_pos : ∀ r : ℕ, (hr₁ : r < D'.length) → (hr₂ : r < D.length) →
          crossingIsPos (D'[r]'hr₁) = crossingIsPos (D[r]'hr₂) := by
        intro r hr₁ hr₂
        have hr_m : r < D₁.length := by rw [hsp1.1]; exact hr₂
        have hr_m2 : r < (setDiagramPort D₁ qB aA).length := by rw [hsp2.1]; exact hr_m
        have h2 := hsp2.2.1 r hr_m hr_m2
        have h1 := hsp1.2.1 r hr₂ hr_m
        have h_idx : D'[r]'hr₁ = (setDiagramPort D₁ qB aA)[r]'hr_m2 := by
          dsimp only [D₁]
          simp [hD'_eq]
        rw [h_idx, h2, h1]
      obtain ⟨hpos_eq, hneg_eq⟩ := h_pos_neg_eq D' D hlen_D' hcr_pos
      have href_eq : ∀ p : ℕ, refPortIn D' p = refPortIn D p := by
        intro p
        unfold refPortIn
        dsimp only
        by_cases hr : p / 4 < D.length
        · have hr' : p / 4 < D'.length := by rw [hlen_D']; exact hr
          rw [dif_pos hr', dif_pos hr, hcr_pos (p / 4) hr' hr]
        · have hr' : ¬(p / 4 < D'.length) := by rw [hlen_D']; exact hr
          rw [dif_neg hr', dif_neg hr]
      refine ⟨hlen_D', hpos_eq, hneg_eq, href_eq, ?_⟩

      
      have hRefAlt : ∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
        rcases hL.1 with ⟨hn0, _⟩ | ⟨_, halt⟩
        · exfalso; dsimp only [n, D] at hn; omega
        · exact halt
      have hIn_qA : refPortIn D qA = true := by
        dsimp only [qA]; rw [hRefAlt pA hpA, hOutA]; rfl
      have hIn_qB : refPortIn D qB = true := by
        dsimp only [qB]; rw [hRefAlt pB hpB, hOutB]; rfl
      have hpA_ne_pB : pA ≠ pB := fun heq => hDist (by rw [heq])
      have hqA_lbl : (diagramAllArcsFlat D).getD qA 0 = aA := (h_arc_L pA hpA).2.2.2
      have hqB_lbl : (diagramAllArcsFlat D).getD qB 0 = aB := (h_arc_L pB hpB).2.2.2
      have hqA_ne_qB : qA ≠ qB := fun heq => hDist (by
        have h : aA = aB := by rw [← hqA_lbl, ← hqB_lbl, heq]
        exact h)
      have hpA_ne_qA : pA ≠ qA := fun heq => by rw [heq, hIn_qA] at hOutA; cases hOutA
      have hpA_ne_qB : pA ≠ qB := fun heq => by rw [heq, hIn_qB] at hOutA; cases hOutA
      have hpB_ne_qA : pB ≠ qA := fun heq => by rw [heq, hIn_qA] at hOutB; cases hOutB
      have hpB_ne_qB : pB ≠ qB := fun heq => by rw [heq, hIn_qB] at hOutB; cases hOutB

      have harcs_D' : ∀ x < 4 * n,
          (diagramAllArcsFlat D').getD x 0 =
            if x = qB then aA else if x = qA then aB else (diagramAllArcsFlat D).getD x 0 := by
        intro x hx
        have hx1 : x < 4 * D₁.length := by rw [hsp1.1]; exact hx
        rw [hD'_eq, hsp2.2.2 x hx1, hsp1.2.2 x hx]
      have h_sig'_pA : sigmaArcFlat D' pA = qB := by
        apply h_eval_L' pA qB (by rw [hlen_D']; exact hpA) (by rw [hlen_D']; exact hqB_lt) hpA_ne_qB
        rw [harcs_D' pA hpA, harcs_D' qB hqB_lt, if_neg hpA_ne_qB, if_neg hpA_ne_qA, if_pos rfl]
      have h_sig'_pB : sigmaArcFlat D' pB = qA := by
        apply h_eval_L' pB qA (by rw [hlen_D']; exact hpB) (by rw [hlen_D']; exact hqA_lt) hpB_ne_qA
        rw [harcs_D' pB hpB, harcs_D' qA hqA_lt, if_neg hpB_ne_qB, if_neg hpB_ne_qA,
          if_neg hqA_ne_qB, if_pos rfl]

      let cb := fun p => L.cornerColor.getD p false
      obtain ⟨h_prev_cb, h_arc_cb_L, h_res_cb_L, _⟩ := h_cb_flips L hL hn hSpecL_keep
      have hcb_AB : cb pA = cb pB := by
        have h1 : L.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false = !cb pA := h_prev_cb pA hpA
        have h2 : L.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false = !cb pB := h_prev_cb pB hpB
        have heq_not : (!cb pA) = (!cb pB) := h1.symm.trans (hCol.trans h2)
        exact Bool.not_inj heq_not
      have h_sig'_same : ∀ z < 4 * n, cb z = cb pA → z ≠ pA → z ≠ pB →
          sigmaArcFlat D' z = sigmaArcFlat D z := by
        intro z hz hcz hzpA hzpB
        have hzqA : z ≠ qA := by
          rintro rfl
          have hc : cb qA = !cb pA := h_arc_cb_L pA hpA
          rw [hc] at hcz
          cases cb pA <;> simp at hcz
        have hzqB : z ≠ qB := by
          rintro rfl
          have hc : cb qB = !cb pB := h_arc_cb_L pB hpB
          rw [hc, ← hcb_AB] at hcz
          cases cb pA <;> simp at hcz
        let y := sigmaArcFlat D z
        have hy_lt : y < 4 * n := (h_arc_L z hz).1
        have hy_ne_z : z ≠ y := Ne.symm (h_arc_L z hz).2.1
        have hy_ne_qA : y ≠ qA := by
          intro heq
          have h_ap := congrArg (sigmaArcFlat D) heq
          dsimp only [y, qA, D] at h_ap
          rw [(h_arc_L z hz).2.2.1, (h_arc_L pA hpA).2.2.1] at h_ap
          exact hzpA h_ap
        have hy_ne_qB : y ≠ qB := by
          intro heq
          have h_ap := congrArg (sigmaArcFlat D) heq
          dsimp only [y, qB, D] at h_ap
          rw [(h_arc_L z hz).2.2.1, (h_arc_L pB hpB).2.2.1] at h_ap
          exact hzpB h_ap
        apply h_eval_L' z y (by rw [hlen_D']; exact hz) (by rw [hlen_D']; exact hy_lt) hy_ne_z
        rw [harcs_D' z hz, harcs_D' y hy_lt]
        simp [hzqB, hzqA, hy_ne_qB, hy_ne_qA]
        exact ((h_arc_L z hz).2.2.2).symm
      have h_arc_cb_L' : ∀ p < 4 * n, cb (sigmaArcFlat D' p) = !cb p := by
        intro p hp
        have h_cb_qA : cb qA = !cb pA := h_arc_cb_L pA hpA
        have h_cb_qB : cb qB = !cb pB := h_arc_cb_L pB hpB
        by_cases hp1 : p = pA
        · rw [hp1, h_sig'_pA, h_cb_qB, hcb_AB]
        · by_cases hp2 : p = pB
          · rw [hp2, h_sig'_pB, h_cb_qA, hcb_AB]
          · by_cases hp3 : p = qA
            · have h_inv : sigmaArcFlat D' qA = pB := by
                rw [← h_sig'_pB]; exact (h_arc_L' pB (by rw [hlen_D']; exact hpB)).2.2.1
              rw [hp3, h_inv, h_cb_qA, Bool.not_not, hcb_AB]
            · by_cases hp4 : p = qB
              · have h_inv : sigmaArcFlat D' qB = pA := by
                  rw [← h_sig'_pA]; exact (h_arc_L' pA (by rw [hlen_D']; exact hpA)).2.2.1
                rw [hp4, h_inv, h_cb_qB, Bool.not_not, hcb_AB]
              · let y := sigmaArcFlat D p
                have hy_lt : y < 4 * n := (h_arc_L p hp).1
                have hy_ne_qA : y ≠ qA := by
                  intro heq
                  have h_ap := congrArg (sigmaArcFlat D) heq
                  dsimp only [y, qA, D] at h_ap
                  rw [(h_arc_L p hp).2.2.1, (h_arc_L pA hpA).2.2.1] at h_ap
                  exact hp1 h_ap
                have hy_ne_qB : y ≠ qB := by
                  intro heq
                  have h_ap := congrArg (sigmaArcFlat D) heq
                  dsimp only [y, qB, D] at h_ap
                  rw [(h_arc_L p hp).2.2.1, (h_arc_L pB hpB).2.2.1] at h_ap
                  exact hp2 h_ap
                have hsig_eq : sigmaArcFlat D' p = y := by
                  apply h_eval_L' p y (by rw [hlen_D']; exact hp) (by rw [hlen_D']; exact hy_lt)
                    (Ne.symm (h_arc_L p hp).2.1)
                  rw [harcs_D' p hp, harcs_D' y hy_lt]
                  simp [hp4, hp3, hy_ne_qB, hy_ne_qA]
                  exact ((h_arc_L p hp).2.2.2).symm
                rw [hsig_eq]
                exact h_arc_cb_L p hp

      intro v hv_len
      have hpA' : pA < 4 * D'.length := by rw [hlen_D']; exact hpA
      have hpB' : pB < 4 * D'.length := by rw [hlen_D']; exact hpB
      have h_sym_mem_L : ∀ a b : ℕ, a < 4 * n → b < 4 * n →
          (b ∈ circleOfFlat D v a ↔ a ∈ circleOfFlat D v b) := by
        intro a b ha hb
        rw [← List.contains_iff_mem, ← List.contains_iff_mem]
        change sameCircleFlat D v a b = true ↔ sameCircleFlat D v b a = true
        rw [h_sym_L v a b ha hb]
      have h_tr_mem_L : ∀ a b c : ℕ, a < 4 * n →
          b ∈ circleOfFlat D v a → c ∈ circleOfFlat D v b → c ∈ circleOfFlat D v a := by
        intro a b c ha hab hbc
        rw [← List.contains_iff_mem] at hab hbc ⊢
        exact h_tr_L v a b c ha hab hbc
      have h_sym_mem_L' : ∀ a b : ℕ, a < 4 * n → b < 4 * n →
          (b ∈ circleOfFlat D' v a ↔ a ∈ circleOfFlat D' v b) := by
        intro a b ha hb
        rw [← List.contains_iff_mem, ← List.contains_iff_mem]
        change sameCircleFlat D' v a b = true ↔ sameCircleFlat D' v b a = true
        rw [h_sym_L' v a b (by rw [hlen_D']; exact ha) (by rw [hlen_D']; exact hb)]
      have h_tr_mem_L' : ∀ a b c : ℕ, a < 4 * n →
          b ∈ circleOfFlat D' v a → c ∈ circleOfFlat D' v b → c ∈ circleOfFlat D' v a := by
        intro a b c ha hab hbc
        rw [← List.contains_iff_mem] at hab hbc ⊢
        exact h_tr_L' v a b c (by rw [hlen_D']; exact ha) hab hbc
      have h_surg := h_inv_surgery n (sigmaArcFlat D) (sigmaArcFlat D') (sigmaResFlat v) cb
        (circleOfFlat D v) (circleOfFlat D' v) pA pB hn
        (fun p hp => ⟨(h_arc_L p hp).1, (h_arc_L p hp).2.2.1, h_arc_cb_L p hp⟩)
        (fun p hp => ⟨by have h := (h_arc_L' p (by rw [hlen_D']; exact hp)).1; rwa [hlen_D'] at h,
          (h_arc_L' p (by rw [hlen_D']; exact hp)).2.2.1, h_arc_cb_L' p hp⟩)
        (fun p hp => ⟨(h_res_L v p hp).1, (h_res_L v p hp).2, h_res_cb_L v p hp⟩)
        (h_circ_L v)
        (fun p hp => by
          have hc := h_circ_L' v p (by rw [hlen_D']; exact hp)
          refine ⟨hc.1, fun x hx => ?_, fun S hpS hSc => hc.2.2 S hpS (fun x hx hlt =>
            hSc x hx (by rwa [hlen_D'] at hlt))⟩
          have hstep := hc.2.1 x hx
          exact ⟨by have h := hstep.1; rwa [hlen_D'] at h, hstep.2.1, hstep.2.2⟩)
        h_sym_mem_L h_tr_mem_L h_sym_mem_L' h_tr_mem_L'
        hpA hpB hpA_ne_pB hcb_AB h_sig'_pA h_sig'_pB h_sig'_same
      refine ⟨hlen_D', hv_len, hv_len, hpA, hpB, hpA, hpB,
        (h_circ_L' v pA hpA').1, (h_circ_L' v pB hpB').1, ?_, ?_⟩
      · intro hsame_f
        have hw_not : pB ∉ circleOfFlat D v pA := by
          intro hin
          have hs : sameCircleFlat D v pA pB = true := List.contains_iff_mem.mpr hin
          rw [hsame_f] at hs; cases hs
        obtain ⟨hunion, hunt⟩ := h_surg.1 hw_not
        refine ⟨hunion, hunt, ?_⟩
        exact h_reps_merge_split D' D v v pA pB hSpecL'_keep hSpecL_keep hlen_D' hpA hpB
          hsame_f hunion hunt
      · intro hsame_t
        have hw_in : pB ∈ circleOfFlat D v pA := List.contains_iff_mem.mp hsame_t
        obtain ⟨hw_not', hunion', hunt'⟩ := h_surg.2 hw_in
        have hdisj' : sameCircleFlat D' v pA pB = false :=
          Bool.eq_false_iff.mpr (fun hs => hw_not' (List.contains_iff_mem.mp hs))
        have hlen_eq : (circleRepsFlat D v).length + 1 = (circleRepsFlat D' v).length :=
          h_reps_merge_split D D' v v pA pB hSpecL_keep hSpecL'_keep hlen_D'.symm hpA' hpB'
            hdisj' hunion' (fun q hq hq_not p => (hunt' q (by rwa [hlen_D'] at hq) hq_not p).symm)
        exact ⟨hdisj', hunion', hunt', hlen_eq.symm⟩

    exact ⟨h_spec, h_flip, h_saddle⟩

  have h_stage3 : ∀ (D D' : PlanarDiagram) (pA pB : ℕ),
      D'.length = D.length →
      numPosCrossings D' = numPosCrossings D →
      numNegCrossings D' = numNegCrossings D →
      pA < 4 * D.length →
      pB < 4 * D.length →
      DiagramCircleSpec D →
      DiagramCircleSpec D' →
      (∀ v : List Bool, v.length = D.length →
        ∀ r < D.length, v.getD r false = false →
          BinaryCircleSurgery D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) →
      (∀ v : List Bool, v.length = D'.length →
        ∀ r < D'.length, v.getD r false = false →
          BinaryCircleSurgery D' D' v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) →
      (∀ v : List Bool, v.length = D.length →
        BinaryCircleSurgery D D' v v pA pB pA pB) →
      LeeSaddleMapProps D D' pA pB := by
    clear L L' dchi hL hL' hMorse h_stage1 h_stage2
    intro D D' pA pB hlen hpos hneg hpA hpB hSpecD hSpecD' hFlipD hFlipD' hSad
    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_cont_false : ∀ (l : List ℕ) (x : ℕ), l.contains x = false ↔ x ∉ l :=
      fun l x => Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)

    have h_bne_eq_false : ∀ a b : Bool, a = b → (a != b) = false := by
      rintro a _ rfl; cases a <;> rfl

    have h_bool_lists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero =>
          refine ⟨by simp [allBoolLists], ?_⟩
          intro bs; simp [allBoolLists, List.length_eq_zero_iff]
      | succ k ih =>
          unfold allBoolLists
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih.1,
                    List.Nodup.map (fun _ _ h => by injection h) ih.1, ?_⟩
            intro a ha b hb heq
            rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
            cases heq
          · intro bs
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih.2 tl).mp htl]
            · intro hlen₀
              cases bs with
              | nil => simp at hlen₀
              | cons b tl =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen₀
                  have htl := (ih.2 tl).mpr hlen₀
                  cases b
                  · exact Or.inl ⟨tl, htl, rfl⟩
                  · exact Or.inr ⟨tl, htl, rfl⟩

    have h_sum_zero : ∀ {α : Type} (xs : List α) (fn : α → ℚ),
        (∀ x ∈ xs, fn x = 0) → (xs.map fn).sum = 0 := by
      intro α xs fn hzero
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
          exact ih (fun x hx => hzero x (by simp [hx]))

    have h_sum_single : ∀ {α : Type} (xs : List α) (x₀ : α) (fn : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → fn x = 0) →
        (xs.map fn).sum = fn x₀ := by
      intro α xs x₀ fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : x₀ = hd
          · subst heq
            rw [h_sum_zero tl fn (fun x hx => hzero x (by simp [hx]) (fun h => hhd_not (h ▸ hx))),
              add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [hzero hd (by simp) (Ne.symm heq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_sum_two : ∀ {α : Type} (xs : List α) (x₁ x₂ : α) (fn : α → ℚ),
        xs.Nodup → x₁ ∈ xs → x₂ ∈ xs → x₁ ≠ x₂ →
        (∀ x ∈ xs, x ≠ x₁ → x ≠ x₂ → fn x = 0) →
        (xs.map fn).sum = fn x₁ + fn x₂ := by
      intro α xs x₁ x₂ fn hnod hx₁ hx₂ hne12 hzero
      classical
      let fn₁ : α → ℚ := fun x => if x = x₁ then fn x else 0
      let fn₂ : α → ℚ := fun x => if x = x₂ then fn x else 0
      have h_split_fn : xs.map fn = xs.map (fun x => fn₁ x + fn₂ x) := by
        apply List.map_congr_left
        intro x hx
        dsimp only [fn₁, fn₂]
        by_cases h1 : x = x₁
        · subst h1; simp [hne12]
        · by_cases h2 : x = x₂
          · subst h2; simp [h1]
          · simp [h1, h2, hzero x hx h1 h2]
      rw [h_split_fn, List.sum_map_add]
      rw [h_sum_single xs x₁ fn₁ hnod hx₁ (fun x _ h => by simp [fn₁, h]),
          h_sum_single xs x₂ fn₂ hnod hx₂ (fun x _ h => by simp [fn₂, h])]
      simp [fn₁, fn₂]

    have h_flatMap_single : ∀ {α β : Type} (xs : List α) (x₀ : α) (G : α → List β) (fn : α → β → ℚ),
        xs.Nodup → x₀ ∈ xs →
        (∀ u ∈ xs, u ≠ x₀ → ∀ b ∈ G u, fn u b = 0) →
        ((xs.flatMap (fun u => (G u).map (fn u)))).sum = ((G x₀).map (fn x₀)).sum := by
      intro α β xs x₀ G fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.flatMap_cons, List.sum_append]
          by_cases heq : x₀ = hd
          · subst heq
            have h_tl : ((tl.flatMap (fun u => (G u).map (fn u)))).sum = 0 := by
              have h_all : ∀ y ∈ tl.flatMap (fun u => (G u).map (fn u)), y = 0 := by
                intro y hy
                rcases List.mem_flatMap.mp hy with ⟨u, hu, hy_u⟩
                rcases List.mem_map.mp hy_u with ⟨b, hb, rfl⟩
                exact hzero u (by simp [hu]) (fun h => hhd_not (h ▸ hu)) b hb
              revert h_all
              induction (tl.flatMap (fun u => (G u).map (fn u))) with
              | nil => intro _; rfl
              | cons z zs ihz =>
                  intro h_all
                  rw [List.sum_cons, h_all z (by simp), zero_add]
                  exact ihz (fun w hw => h_all w (by simp [hw]))
            rw [h_tl, add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [h_sum_zero (G hd) (fn hd) (fun b hb => hzero hd (by simp) (Ne.symm heq) b hb), zero_add]
            exact ih htl_nodup hx₀_tl (fun u hu hne b hb => hzero u (by simp [hu]) hne b hb)

    have h_rat_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (fn : α → ℚ),
        (xs.map (fun x => c * fn x)).sum = c * (xs.map fn).sum := by
      intro α c xs fn
      induction xs with
      | nil => simp
      | cons _ _ ih => simp [mul_add, ih]

    have h_setC_len : ∀ (n : ℕ) (C : List ℕ) (b : Bool) (f : List Bool),
        (setCircleLabelFlat n C b f).length = 4 * n := by
      intro n C b f; simp [setCircleLabelFlat]

    have h_setC_getD : ∀ (n : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * n →
        (setCircleLabelFlat n C b f).getD p false =
          if C.contains p then b else f.getD p false := by
      intro n C b f p hp
      rw [h_getD_lt _ p false (by rw [h_setC_len]; exact hp)]
      simp [setCircleLabelFlat]

    
    have h_reps_perm : ∀ (D_m D_s : PlanarDiagram) (v_m v_s : List Bool) (w_m z₁ z₂ : ℕ),
        DiagramCircleSpec D_m → DiagramCircleSpec D_s →
        D_m.length = D_s.length →
        w_m < 4 * D_s.length → z₁ < 4 * D_s.length → z₂ < 4 * D_s.length →
        sameCircleFlat D_s v_s z₁ z₂ = false →
        (∀ p : ℕ, p ∈ circleOfFlat D_m v_m w_m ↔
          p ∈ circleOfFlat D_s v_s z₁ ∨ p ∈ circleOfFlat D_s v_s z₂) →
        (∀ q < 4 * D_s.length, q ∉ circleOfFlat D_m v_m w_m →
          ∀ p : ℕ, p ∈ circleOfFlat D_m v_m q ↔ p ∈ circleOfFlat D_s v_s q) →
        ∃ (r_m r₁ r₂ : ℕ) (rest : List ℕ),
          r_m ∈ circleOfFlat D_m v_m w_m ∧ r_m < 4 * D_s.length ∧
          r₁ ∈ circleOfFlat D_s v_s z₁ ∧ r₁ < 4 * D_s.length ∧
          r₂ ∈ circleOfFlat D_s v_s z₂ ∧ r₂ < 4 * D_s.length ∧
          (∀ p ∈ rest, p < 4 * D_s.length ∧ p ∉ circleOfFlat D_m v_m w_m) ∧
          (circleRepsFlat D_m v_m).Perm (r_m :: rest) ∧
          (circleRepsFlat D_s v_s).Perm (r₁ :: r₂ :: rest) := by
      intro D_m D_s v_m v_s w_m z₁ z₂ hSm hSs hlen_ms hwm hz₁ hz₂ hdisj hunion huntouched
      have hwm' : w_m < 4 * D_m.length := by rw [hlen_ms]; exact hwm
      rcases hSm with ⟨_, _, _, _, _, _, hSym_m, hTr_m, hReps_m, _, _, _, _⟩
      rcases hSs with ⟨_, _, _, _, _, _, hSym_s, hTr_s, hReps_s, _, _, _, _⟩
      obtain ⟨r_m, hrm_mem, hrm_wm⟩ := (hReps_m v_m).2.2.2 w_m hwm'
      obtain ⟨r₁, hr₁_mem, hr₁_z₁⟩ := (hReps_s v_s).2.2.2 z₁ hz₁
      obtain ⟨r₂, hr₂_mem, hr₂_z₂⟩ := (hReps_s v_s).2.2.2 z₂ hz₂
      have hrm_lt : r_m < 4 * D_s.length := by rw [← hlen_ms]; exact (hReps_m v_m).2.1 r_m hrm_mem
      have hr₁_lt : r₁ < 4 * D_s.length := (hReps_s v_s).2.1 r₁ hr₁_mem
      have hr₂_lt : r₂ < 4 * D_s.length := (hReps_s v_s).2.1 r₂ hr₂_mem
      have hr₁_ne_r₂ : r₁ ≠ r₂ := by
        intro heq; subst heq
        have h12 : sameCircleFlat D_s v_s z₁ z₂ = true :=
          hTr_s v_s z₁ r₁ z₂ hz₁ (by rw [hSym_s v_s z₁ r₁ hz₁ hr₁_lt]; exact hr₁_z₁) hr₂_z₂
        rw [hdisj] at h12; cases h12
      have hrm_in_Cm : r_m ∈ circleOfFlat D_m v_m w_m := by
        have hs : sameCircleFlat D_m v_m w_m r_m = true := by
          rw [hSym_m v_m w_m r_m hwm' (by rw [hlen_ms]; exact hrm_lt)]; exact hrm_wm
        exact List.contains_iff_mem.mp hs
      have hr₁_in_Cs : r₁ ∈ circleOfFlat D_s v_s z₁ := by
        have hs : sameCircleFlat D_s v_s z₁ r₁ = true := by
          rw [hSym_s v_s z₁ r₁ hz₁ hr₁_lt]; exact hr₁_z₁
        exact List.contains_iff_mem.mp hs
      have hr₂_in_Cs : r₂ ∈ circleOfFlat D_s v_s z₂ := by
        have hs : sameCircleFlat D_s v_s z₂ r₂ = true := by
          rw [hSym_s v_s z₂ r₂ hz₂ hr₂_lt]; exact hr₂_z₂
        exact List.contains_iff_mem.mp hs
      have hr₁_in_Cm : r₁ ∈ circleOfFlat D_m v_m w_m := (hunion r₁).mpr (Or.inl hr₁_in_Cs)
      have hr₂_in_Cm : r₂ ∈ circleOfFlat D_m v_m w_m := (hunion r₂).mpr (Or.inr hr₂_in_Cs)
      have h_rep_m_act : ∀ r ∈ circleRepsFlat D_m v_m, r ∈ circleOfFlat D_m v_m w_m → r = r_m := by
        intro r hr hr_in
        by_contra hne
        have hr_lt : r < 4 * D_m.length := (hReps_m v_m).2.1 r hr
        have h1 : sameCircleFlat D_m v_m r w_m = true := by
          rw [hSym_m v_m r w_m hr_lt hwm']; exact List.contains_iff_mem.mpr hr_in
        have h2 := hTr_m v_m r w_m r_m hr_lt h1 (List.contains_iff_mem.mpr hrm_in_Cm)
        rw [(hReps_m v_m).2.2.1 r hr r_m hrm_mem hne] at h2; cases h2
      have h_rep_s_act : ∀ r ∈ circleRepsFlat D_s v_s, r ∈ circleOfFlat D_m v_m w_m → r = r₁ ∨ r = r₂ := by
        intro r hr hr_in
        have hr_lt : r < 4 * D_s.length := (hReps_s v_s).2.1 r hr
        rcases (hunion r).mp hr_in with h_in1 | h_in2
        · left; by_contra hne
          have h1 : sameCircleFlat D_s v_s r z₁ = true := by
            rw [hSym_s v_s r z₁ hr_lt hz₁]; exact List.contains_iff_mem.mpr h_in1
          have h2 := hTr_s v_s r z₁ r₁ hr_lt h1 (List.contains_iff_mem.mpr hr₁_in_Cs)
          rw [(hReps_s v_s).2.2.1 r hr r₁ hr₁_mem hne] at h2; cases h2
        · right; by_contra hne
          have h1 : sameCircleFlat D_s v_s r z₂ = true := by
            rw [hSym_s v_s r z₂ hr_lt hz₂]; exact List.contains_iff_mem.mpr h_in2
          have h2 := hTr_s v_s r z₂ r₂ hr_lt h1 (List.contains_iff_mem.mpr hr₂_in_Cs)
          rw [(hReps_s v_s).2.2.1 r hr r₂ hr₂_mem hne] at h2; cases h2
      have h_inact_iff : ∀ p < 4 * D_s.length, p ∉ circleOfFlat D_m v_m w_m →
          (p ∈ circleRepsFlat D_m v_m ↔ p ∈ circleRepsFlat D_s v_s) := by
        intro p hp hp_not
        unfold circleRepsFlat
        rw [hlen_ms]
        simp only [List.mem_filter, List.mem_range, beq_iff_eq]
        have hfn : (fun q => sameCircleFlat D_m v_m p q) = (fun q => sameCircleFlat D_s v_s p q) := by
          funext q
          unfold sameCircleFlat
          have hiff := huntouched p hp hp_not q
          cases h1 : (circleOfFlat D_m v_m p).contains q <;>
            cases h2 : (circleOfFlat D_s v_s p).contains q
          · rfl
          · exfalso; exact Bool.eq_false_iff.mp h1 (List.contains_iff_mem.mpr (hiff.mpr (List.contains_iff_mem.mp h2)))
          · exfalso; exact Bool.eq_false_iff.mp h2 (List.contains_iff_mem.mpr (hiff.mp (List.contains_iff_mem.mp h1)))
          · rfl
        rw [hfn]
      let rest := (circleRepsFlat D_s v_s).filter (fun p => !((circleOfFlat D_m v_m w_m).contains p))
      have hrest_nodup : rest.Nodup := List.Nodup.filter _ (hReps_s v_s).1
      have hrm_not_rest : r_m ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hrm_in_Cm] at hf; simp at hf
      have hr₁_not_rest : r₁ ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hr₁_in_Cm] at hf; simp at hf
      have hr₂_not_rest : r₂ ∉ rest := by
        intro hmem; have hf := (List.mem_filter.mp hmem).2
        rw [List.contains_iff_mem.mpr hr₂_in_Cm] at hf; simp at hf
      have hperm_m : (circleRepsFlat D_m v_m).Perm (r_m :: rest) := by
        rw [List.perm_ext_iff_of_nodup (hReps_m v_m).1 (List.nodup_cons.mpr ⟨hrm_not_rest, hrest_nodup⟩)]
        intro p
        simp only [List.mem_cons, rest, List.mem_filter, Bool.not_eq_true', h_cont_false]
        constructor
        · intro hp
          by_cases h_in : p ∈ circleOfFlat D_m v_m w_m
          · exact Or.inl (h_rep_m_act p hp h_in)
          · have hp_lt : p < 4 * D_s.length := by rw [← hlen_ms]; exact (hReps_m v_m).2.1 p hp
            exact Or.inr ⟨(h_inact_iff p hp_lt h_in).mp hp, h_in⟩
        · rintro (rfl | ⟨hp_s, hp_not⟩)
          · exact hrm_mem
          · exact (h_inact_iff p ((hReps_s v_s).2.1 p hp_s) hp_not).mpr hp_s
      have hperm_s : (circleRepsFlat D_s v_s).Perm (r₁ :: r₂ :: rest) := by
        have hnod_s' : (r₁ :: r₂ :: rest).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hr₁_ne_r₂, hr₁_not_rest],
            List.nodup_cons.mpr ⟨hr₂_not_rest, hrest_nodup⟩⟩
        rw [List.perm_ext_iff_of_nodup (hReps_s v_s).1 hnod_s']
        intro p
        simp only [List.mem_cons, rest, List.mem_filter, Bool.not_eq_true', h_cont_false]
        constructor
        · intro hp
          by_cases h_in : p ∈ circleOfFlat D_m v_m w_m
          · rcases h_rep_s_act p hp h_in with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hp, h_in⟩)
        · rintro (rfl | rfl | ⟨hp_s, _⟩)
          · exact hr₁_mem
          · exact hr₂_mem
          · exact hp_s
      refine ⟨r_m, r₁, r₂, rest, hrm_in_Cm, hrm_lt, hr₁_in_Cs, hr₁_lt, hr₂_in_Cs, hr₂_lt, ?_,
        hperm_m, hperm_s⟩
      intro p hp
      obtain ⟨hp_s, hp_not⟩ := List.mem_filter.mp hp
      simp only [Bool.not_eq_true', h_cont_false] at hp_not
      exact ⟨(hReps_s v_s).2.1 p hp_s, hp_not⟩

    
    have h_frob_pgr : ∀ (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (x₁ x₂ y₁ y₂ : ℕ) (f f' : List Bool),
        DiagramCircleSpec D₁ → DiagramCircleSpec D₂ →
        BinaryCircleSurgery D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ →
        isValidLeeGen D₁ (v₁, f) = true →
        frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f f' ≠ 0 →
        leePGrading D₁ (v₁, f) - 1 ≤ leePGrading D₂ (v₂, f') := by
      intro D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f f' hS₁ hS₂ hSurg hf_val hne
      have hS₁_keep := hS₁
      have hS₂_keep := hS₂
      rcases hSurg with ⟨hlen12, _, _, hx₁, hx₂, hy₁, hy₂, _, _, hMerge, hSplit⟩
      have hf_const := ((hS₁.2.2.2.2.2.2.2.2.2.1 v₁ f).mp hf_val).2.2
      let pVal : List Bool → ℕ → ℤ := fun u p => if u.getD p false then (1 : ℤ) else -1
      unfold frobStepCoeff at hne
      dsimp only at hne
      cases hsame : sameCircleFlat D₁ v₁ x₁ x₂ with
      | false =>
          rw [hsame] at hne
          simp only [Bool.not_false, ↓reduceIte] at hne
          have hf'_eq : f' = setCircleLabelFlat D₁.length (circleOfFlat D₂ v₂ y₁) (f.getD x₁ false == f.getD x₂ false) f := by
            by_contra h
            rw [beq_false_of_ne h] at hne
            simp at hne
          subst hf'_eq
          obtain ⟨hunion, hunt, _⟩ := hMerge hsame
          obtain ⟨r_m, r₁, r₂, rest, hrm_in, hrm_lt, hr₁_in, _, hr₂_in, _, hrest, hperm_m, hperm_s⟩ :=
            h_reps_perm D₂ D₁ v₂ v₁ y₁ x₁ x₂ hS₂_keep hS₁_keep hlen12 hy₁ hx₁ hx₂ hsame hunion hunt
          let cm := circleOfFlat D₂ v₂ y₁
          let fout := setCircleLabelFlat D₁.length cm (f.getD x₁ false == f.getD x₂ false) f
          unfold leePGrading
          dsimp only
          rw [(hperm_s.map (pVal f)).sum_eq, (hperm_m.map (pVal fout)).sum_eq]
          simp only [List.map_cons, List.sum_cons]
          have hrest_eq : (rest.map (pVal fout)).sum = (rest.map (pVal f)).sum := by
            congr 1
            apply List.map_congr_left
            intro p hp
            obtain ⟨hp_lt, hp_not⟩ := hrest p hp
            dsimp only [pVal, fout]
            rw [h_setC_getD D₁.length cm _ f p hp_lt, (h_cont_false _ _).mpr hp_not]
            rfl
          rw [hrest_eq]
          have hf_r₁ : f.getD r₁ false = f.getD x₁ false := hf_const x₁ hx₁ r₁ hr₁_in
          have hf_r₂ : f.getD r₂ false = f.getD x₂ false := hf_const x₂ hx₂ r₂ hr₂_in
          have hfout_rm : fout.getD r_m false = (f.getD x₁ false == f.getD x₂ false) := by
            dsimp only [fout]
            rw [h_setC_getD D₁.length cm _ f r_m hrm_lt, List.contains_iff_mem.mpr hrm_in]
            rfl
          dsimp only [pVal]
          rw [hf_r₁, hf_r₂, hfout_rm]
          have h_beq_eval :
              (false == false) = true ∧ (false == true) = false ∧
              (true == false) = false ∧ (true == true) = true := ⟨rfl, rfl, rfl, rfl⟩
          cases f.getD x₁ false <;> cases f.getD x₂ false <;>
            simp only [h_beq_eval.1, h_beq_eval.2.1, h_beq_eval.2.2.1, h_beq_eval.2.2.2,
              Bool.false_eq_true, ↓reduceIte] <;> omega
      | true =>
          rw [hsame] at hne
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne
          obtain ⟨hdisj', hunion', hunt', _⟩ := hSplit hsame
          have hy₁' : y₁ < 4 * D₂.length := by rw [hlen12]; exact hy₁
          have hy₂' : y₂ < 4 * D₂.length := by rw [hlen12]; exact hy₂
          have hx₁' : x₁ < 4 * D₂.length := by rw [hlen12]; exact hx₁
          obtain ⟨r_m, s₁, s₂, rest, hrm_in, hrm_lt', hs₁_in, hs₁_lt', hs₂_in, hs₂_lt', hrest, hperm_m, hperm_s⟩ :=
            h_reps_perm D₁ D₂ v₁ v₂ x₁ y₁ y₂ hS₁_keep hS₂_keep hlen12.symm hx₁' hy₁' hy₂' hdisj' hunion'
              (fun q hq hq_not p => (hunt' q (by rwa [hlen12] at hq) hq_not p).symm)
          rw [hlen12] at hrm_lt' hs₁_lt' hs₂_lt'
          let c1 := circleOfFlat D₂ v₂ y₁
          let c2 := circleOfFlat D₂ v₂ y₂
          have hc12_disj : ∀ p : ℕ, p ∈ c1 → p ∉ c2 := by
            intro p hp1 hp2
            have hp_lt : p < 4 * D₂.length := ((hS₂.2.2.2.2.2.1 v₂ y₁ hy₁').2.1 p hp1).1
            have h1 : sameCircleFlat D₂ v₂ y₁ p = true := List.contains_iff_mem.mpr hp1
            have h2 : sameCircleFlat D₂ v₂ p y₂ = true := by
              rw [hS₂.2.2.2.2.2.2.1 v₂ p y₂ hp_lt hy₂']; exact List.contains_iff_mem.mpr hp2
            have h3 := hS₂.2.2.2.2.2.2.2.1 v₂ y₁ p y₂ hy₁' h1 h2
            rw [hdisj'] at h3; cases h3
          have hf_rm : f.getD r_m false = f.getD x₁ false := hf_const x₁ hx₁ r_m hrm_in
          have h_two_lbl : ∀ b1' b2' : Bool,
              let fb := setCircleLabelFlat D₁.length c1 b1' (setCircleLabelFlat D₁.length c2 b2' f)
              fb.getD s₁ false = b1' ∧ fb.getD s₂ false = b2' ∧
                (rest.map (pVal fb)).sum = (rest.map (pVal f)).sum := by
            intro b1' b2' fb
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [fb]
              rw [h_setC_getD D₁.length c1 b1' _ s₁ hs₁_lt', List.contains_iff_mem.mpr hs₁_in]
              rfl
            · dsimp only [fb]
              rw [h_setC_getD D₁.length c1 b1' _ s₂ hs₂_lt',
                (h_cont_false _ _).mpr (fun h => hc12_disj s₂ h hs₂_in),
                if_neg Bool.false_ne_true,
                h_setC_getD D₁.length c2 b2' f s₂ hs₂_lt', List.contains_iff_mem.mpr hs₂_in]
              rfl
            · congr 1
              apply List.map_congr_left
              intro p hp
              obtain ⟨hp_lt', hp_not⟩ := hrest p hp
              rw [hlen12] at hp_lt'
              have hp_not1 : p ∉ c1 := fun h => hp_not ((hunion' p).mpr (Or.inl h))
              have hp_not2 : p ∉ c2 := fun h => hp_not ((hunion' p).mpr (Or.inr h))
              dsimp only [pVal, fb]
              rw [h_setC_getD D₁.length c1 b1' _ p hp_lt', (h_cont_false _ _).mpr hp_not1,
                if_neg Bool.false_ne_true,
                h_setC_getD D₁.length c2 b2' f p hp_lt', (h_cont_false _ _).mpr hp_not2,
                if_neg Bool.false_ne_true]
          unfold leePGrading
          dsimp only
          rw [(hperm_m.map (pVal f)).sum_eq, (hperm_s.map (pVal f')).sum_eq]
          simp only [List.map_cons, List.sum_cons]
          cases hb1 : f.getD x₁ false
          · rw [hb1] at hne hf_rm
            simp only [Bool.false_eq_true, ↓reduceIte] at hne
            have h_or : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 false f) ∨
                f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 true f) := by
              by_cases h1 : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 false f)
              · exact Or.inl h1
              · by_cases h2 : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 true f)
                · exact Or.inr h2
                · dsimp only [c1, c2] at h1 h2
                  rw [beq_false_of_ne h1, beq_false_of_ne h2] at hne
                  simp at hne
            rcases h_or with rfl | rfl
            · obtain ⟨hg1, hg2, hgr⟩ := h_two_lbl false false
              rw [hgr]; dsimp only [pVal]; rw [hf_rm, hg1, hg2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · obtain ⟨hg1, hg2, hgr⟩ := h_two_lbl true true
              rw [hgr]; dsimp only [pVal]; rw [hf_rm, hg1, hg2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · rw [hb1] at hne hf_rm
            simp only [↓reduceIte] at hne
            have h_or : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 false f) ∨
                f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 true f) := by
              by_cases h1 : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 false f)
              · exact Or.inl h1
              · by_cases h2 : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 true f)
                · exact Or.inr h2
                · dsimp only [c1, c2] at h1 h2
                  rw [beq_false_of_ne h1, beq_false_of_ne h2] at hne
                  simp at hne
            rcases h_or with rfl | rfl
            · obtain ⟨hg1, hg2, hgr⟩ := h_two_lbl true false
              rw [hgr]; dsimp only [pVal]; rw [hf_rm, hg1, hg2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · obtain ⟨hg1, hg2, hgr⟩ := h_two_lbl false true
              rw [hgr]; dsimp only [pVal]; rw [hf_rm, hg1, hg2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

    
    let chi : Bool → Bool → ℚ := fun a b => if (!a) && b then (-1 : ℚ) else 1
    have h_psi_val : ∀ (M : PlanarDiagram) (v κ f : List Bool),
        DiagramCircleSpec M → isValidLeeGen M (v, f) = true →
        purePsi M v κ (v, f) =
          ((circleRepsFlat M v).map (fun p => chi (κ.getD p false) (f.getD p false))).prod := by
      intro M v κ f hSM hf_val
      unfold purePsi
      have hcont : (allValidLeeGens M).contains (v, f) = true :=
        List.contains_iff_mem.mpr ((hSM.2.2.2.2.2.2.2.2.2.2.2.2 (v, f)).mpr hf_val)
      rw [hcont]
      simp [chi]

    have h_frob_psi : ∀ (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (x₁ x₂ y₁ y₂ : ℕ) (κ : List Bool),
        DiagramCircleSpec D₁ → DiagramCircleSpec D₂ →
        BinaryCircleSurgery D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ →
        isValidLeeGen D₁ (v₁, κ) = true →
        (κ.getD x₁ false = κ.getD x₂ false → isValidLeeGen D₂ (v₂, κ) = true) ∧
        (∀ f' : List Bool, isValidLeeGen D₂ (v₂, f') = true →
          ((allCircleLabelingsFlat D₁ v₁).map (fun f =>
            purePsi D₁ v₁ κ (v₁, f) * (frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f f' : ℚ))).sum =
          (if κ.getD x₁ false != κ.getD x₂ false then 0
            else if !sameCircleFlat D₁ v₁ x₁ x₂ then
              (if κ.getD x₁ false then (2 : ℚ) else -2)
            else 1) * purePsi D₂ v₂ κ (v₂, f')) := by
      intro D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ κ hS₁ hS₂ hSurg hκ_val
      have hS₁_keep := hS₁
      have hS₂_keep := hS₂
      rcases hSurg with ⟨hlen12, hv₁_len, hv₂_len, hx₁, hx₂, hy₁, hy₂, hx₁_y₁, hx₂_y₂, hMerge, hSplit⟩
      obtain ⟨_, hκ_len, hκ_const⟩ := (hS₁.2.2.2.2.2.2.2.2.2.1 v₁ κ).mp hκ_val
      have h_valid_ext : ∀ g₁ g₂ : List Bool,
          isValidLeeGen D₁ (v₁, g₁) = true → isValidLeeGen D₁ (v₁, g₂) = true →
          (∀ p < 4 * D₁.length, g₁.getD p false = g₂.getD p false) → g₁ = g₂ := by
        intro g₁ g₂ hg₁ hg₂ heq
        have hl₁ := ((hS₁.2.2.2.2.2.2.2.2.2.1 v₁ g₁).mp hg₁).2.1
        have hl₂ := ((hS₁.2.2.2.2.2.2.2.2.2.1 v₁ g₂).mp hg₂).2.1
        apply List.ext_getElem (hl₁.trans hl₂.symm)
        intro p hp₁ hp₂
        have hp_lt : p < 4 * D₁.length := by omega
        rw [← h_getD_lt g₁ p false hp₁, ← h_getD_lt g₂ p false hp₂]
        exact heq p hp_lt
      have h_valid2_ext : ∀ g₁ g₂ : List Bool,
          g₁.length = 4 * D₁.length → g₂.length = 4 * D₁.length →
          (∀ p < 4 * D₁.length, g₁.getD p false = g₂.getD p false) → g₁ = g₂ := by
        intro g₁ g₂ hl₁ hl₂ heq
        apply List.ext_getElem (hl₁.trans hl₂.symm)
        intro p hp₁ hp₂
        have hp_lt : p < 4 * D₁.length := by omega
        rw [← h_getD_lt g₁ p false hp₁, ← h_getD_lt g₂ p false hp₂]
        exact heq p hp_lt

      have hκ_valid2 : κ.getD x₁ false = κ.getD x₂ false → isValidLeeGen D₂ (v₂, κ) = true := by
        intro hκ_eq
        rw [hS₂.2.2.2.2.2.2.2.2.2.1 v₂ κ]
        refine ⟨by rw [hlen12]; exact hv₂_len, by rw [hlen12]; exact hκ_len, ?_⟩
        intro p hp' x hx
        have hp : p < 4 * D₁.length := by rwa [hlen12] at hp'
        have hx_lt : x < 4 * D₁.length := by
          have h := ((hS₂.2.2.2.2.2.1 v₂ p hp').2.1 x hx).1
          rwa [hlen12] at h
        cases hsame : sameCircleFlat D₁ v₁ x₁ x₂ with
        | false =>
            obtain ⟨hunion, hunt, _⟩ := hMerge hsame
            by_cases hp_in : p ∈ circleOfFlat D₂ v₂ y₁
            · have hx_in : x ∈ circleOfFlat D₂ v₂ y₁ := by
                have hs1 : sameCircleFlat D₂ v₂ y₁ p = true := List.contains_iff_mem.mpr hp_in
                have hs2 : sameCircleFlat D₂ v₂ p x = true := List.contains_iff_mem.mpr hx
                exact List.contains_iff_mem.mp (hS₂.2.2.2.2.2.2.2.1 v₂ y₁ p x (by rw [hlen12]; exact hy₁) hs1 hs2)
              have h_val_on_cm : ∀ z : ℕ, z ∈ circleOfFlat D₂ v₂ y₁ → κ.getD z false = κ.getD x₁ false := by
                intro z hz
                rcases (hunion z).mp hz with hz1 | hz2
                · exact hκ_const x₁ hx₁ z hz1
                · exact (hκ_const x₂ hx₂ z hz2).trans hκ_eq.symm
              rw [h_val_on_cm x hx_in, h_val_on_cm p hp_in]
            · exact hκ_const p hp x ((hunt p hp hp_in x).mp hx)
        | true =>
            obtain ⟨_, hunion', hunt', _⟩ := hSplit hsame
            by_cases hp_in : p ∈ circleOfFlat D₁ v₁ x₁
            · have hx_in : x ∈ circleOfFlat D₁ v₁ x₁ := by
                rcases (hunion' p).mp hp_in with hpy1 | hpy2
                · have hx_y1 : x ∈ circleOfFlat D₂ v₂ y₁ :=
                    List.contains_iff_mem.mp (hS₂.2.2.2.2.2.2.2.1 v₂ y₁ p x (by rw [hlen12]; exact hy₁)
                      (List.contains_iff_mem.mpr hpy1) (List.contains_iff_mem.mpr hx))
                  exact (hunion' x).mpr (Or.inl hx_y1)
                · have hx_y2 : x ∈ circleOfFlat D₂ v₂ y₂ :=
                    List.contains_iff_mem.mp (hS₂.2.2.2.2.2.2.2.1 v₂ y₂ p x (by rw [hlen12]; exact hy₂)
                      (List.contains_iff_mem.mpr hpy2) (List.contains_iff_mem.mpr hx))
                  exact (hunion' x).mpr (Or.inr hx_y2)
              rw [hκ_const x₁ hx₁ x hx_in, hκ_const x₁ hx₁ p hp_in]
            · exact hκ_const p hp x ((hunt' p hp hp_in x).mp hx)

      refine ⟨hκ_valid2, ?_⟩
      intro f' hf'_val
      obtain ⟨_, hf'_len', hf'_const⟩ := (hS₂.2.2.2.2.2.2.2.2.2.1 v₂ f').mp hf'_val
      have hf'_len : f'.length = 4 * D₁.length := by rwa [hlen12] at hf'_len'
      have hlbls1 := hS₁.2.2.2.2.2.2.2.2.2.2.1 v₁
      cases hsame : sameCircleFlat D₁ v₁ x₁ x₂ with
      | false =>
          obtain ⟨hunion, hunt, _⟩ := hMerge hsame
          let cA := circleOfFlat D₁ v₁ x₁
          let cB := circleOfFlat D₁ v₁ x₂
          let cm := circleOfFlat D₂ v₂ y₁
          have hcAB_disj : ∀ p : ℕ, p ∈ cA → p ∉ cB := by
            intro p hpA0 hpB0
            have hp_lt : p < 4 * D₁.length := ((hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).2.1 p hpA0).1
            have h1 : sameCircleFlat D₁ v₁ x₁ p = true := List.contains_iff_mem.mpr hpA0
            have h2 : sameCircleFlat D₁ v₁ p x₂ = true := by
              rw [hS₁.2.2.2.2.2.2.1 v₁ p x₂ hp_lt hx₂]; exact List.contains_iff_mem.mpr hpB0
            have h3 := hS₁.2.2.2.2.2.2.2.1 v₁ x₁ p x₂ hx₁ h1 h2
            rw [hsame] at h3; cases h3
          let b_out := f'.getD y₁ false
          let mkPre : Bool → Bool → List Bool := fun b1 b2 =>
            setCircleLabelFlat D₁.length cA b1 (setCircleLabelFlat D₁.length cB b2 f')
          have h_mkPre_getD : ∀ (b1 b2 : Bool) (p : ℕ), p < 4 * D₁.length →
              (mkPre b1 b2).getD p false =
                if p ∈ cA then b1 else if p ∈ cB then b2 else f'.getD p false := by
            intro b1 b2 p hp
            dsimp only [mkPre]
            rw [h_setC_getD D₁.length cA b1 _ p hp, h_setC_getD D₁.length cB b2 f' p hp]
            by_cases hA : p ∈ cA
            · rw [List.contains_iff_mem.mpr hA, if_pos hA]; rfl
            · rw [(h_cont_false _ _).mpr hA, if_neg hA]
              by_cases hB : p ∈ cB
              · rw [List.contains_iff_mem.mpr hB, if_pos hB]; rfl
              · rw [(h_cont_false _ _).mpr hB, if_neg hB]; rfl
          have h_mkPre_val : ∀ b1 b2 : Bool, isValidLeeGen D₁ (v₁, mkPre b1 b2) = true := by
            intro b1 b2
            rw [hS₁.2.2.2.2.2.2.2.2.2.1 v₁ (mkPre b1 b2)]
            refine ⟨hv₁_len, h_setC_len D₁.length cA b1 _, ?_⟩
            intro p hp x hx
            have hx_lt : x < 4 * D₁.length := ((hS₁.2.2.2.2.2.1 v₁ p hp).2.1 x hx).1
            rw [h_mkPre_getD b1 b2 x hx_lt, h_mkPre_getD b1 b2 p hp]
            by_cases hpA0 : p ∈ cA
            · have hxA0 : x ∈ cA := List.contains_iff_mem.mp
                (hS₁.2.2.2.2.2.2.2.1 v₁ x₁ p x hx₁ (List.contains_iff_mem.mpr hpA0) (List.contains_iff_mem.mpr hx))
              rw [if_pos hxA0, if_pos hpA0]
            · rw [if_neg hpA0]
              have hx_notA : x ∉ cA := by
                intro hxA0
                have hx_p : p ∈ circleOfFlat D₁ v₁ x := by
                  have hs : sameCircleFlat D₁ v₁ x p = true := by
                    rw [hS₁.2.2.2.2.2.2.1 v₁ x p hx_lt hp]; exact List.contains_iff_mem.mpr hx
                  exact List.contains_iff_mem.mp hs
                exact hpA0 (List.contains_iff_mem.mp
                  (hS₁.2.2.2.2.2.2.2.1 v₁ x₁ x p hx₁ (List.contains_iff_mem.mpr hxA0) (List.contains_iff_mem.mpr hx_p)))
              rw [if_neg hx_notA]
              by_cases hpB0 : p ∈ cB
              · have hxB0 : x ∈ cB := List.contains_iff_mem.mp
                  (hS₁.2.2.2.2.2.2.2.1 v₁ x₂ p x hx₂ (List.contains_iff_mem.mpr hpB0) (List.contains_iff_mem.mpr hx))
                rw [if_pos hxB0, if_pos hpB0]
              · rw [if_neg hpB0]
                have hx_notB : x ∉ cB := by
                  intro hxB0
                  have hx_p : p ∈ circleOfFlat D₁ v₁ x := by
                    have hs : sameCircleFlat D₁ v₁ x p = true := by
                      rw [hS₁.2.2.2.2.2.2.1 v₁ x p hx_lt hp]; exact List.contains_iff_mem.mpr hx
                    exact List.contains_iff_mem.mp hs
                  exact hpB0 (List.contains_iff_mem.mp
                    (hS₁.2.2.2.2.2.2.2.1 v₁ x₂ x p hx₂ (List.contains_iff_mem.mpr hxB0) (List.contains_iff_mem.mpr hx_p)))
                rw [if_neg hx_notB]
                have hp_not_cm : p ∉ cm := fun h => (hunion p).mp h |>.elim hpA0 hpB0
                exact hf'_const p (by rw [hlen12]; exact hp) x ((hunt p hp hp_not_cm x).mpr hx)

          let fa := mkPre false (!b_out)
          let fb := mkPre true b_out
          have hfa_mem : fa ∈ allCircleLabelingsFlat D₁ v₁ := (hlbls1.2 hv₁_len fa).mpr (h_mkPre_val false (!b_out))
          have hfb_mem : fb ∈ allCircleLabelingsFlat D₁ v₁ := (hlbls1.2 hv₁_len fb).mpr (h_mkPre_val true b_out)
          have hfa_ne_fb : fa ≠ fb := by
            intro heq
            have hg := congrArg (fun l => l.getD x₁ false) heq
            have hx₁_cA : x₁ ∈ cA := (hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).1
            rw [h_mkPre_getD false (!b_out) x₁ hx₁, h_mkPre_getD true b_out x₁ hx₁,
              if_pos hx₁_cA, if_pos hx₁_cA] at hg
            cases hg
          have h_coeff_pre : ∀ (b1 b2 : Bool), (b1 == b2) = b_out →
              frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ (mkPre b1 b2) f' = 1 := by
            intro b1 b2 hbeq
            unfold frobStepCoeff
            dsimp only
            rw [hsame]
            simp only [Bool.not_false, ↓reduceIte]
            have hg1 : (mkPre b1 b2).getD x₁ false = b1 := by
              rw [h_mkPre_getD b1 b2 x₁ hx₁, if_pos (hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).1]
            have hg2 : (mkPre b1 b2).getD x₂ false = b2 := by
              have hx₂_notA : x₂ ∉ cA := fun h => hcAB_disj x₂ h (hS₁.2.2.2.2.2.1 v₁ x₂ hx₂).1
              rw [h_mkPre_getD b1 b2 x₂ hx₂, if_neg hx₂_notA, if_pos (hS₁.2.2.2.2.2.1 v₁ x₂ hx₂).1]
            rw [hg1, hg2, hbeq]
            have hf'_eq : f' = setCircleLabelFlat D₁.length cm b_out (mkPre b1 b2) := by
              apply h_valid2_ext f' _ hf'_len (h_setC_len D₁.length cm b_out _)
              intro p hp
              rw [h_setC_getD D₁.length cm b_out _ p hp]
              by_cases hp_in : p ∈ cm
              · rw [List.contains_iff_mem.mpr hp_in, if_pos rfl]
                exact hf'_const y₁ (by rw [hlen12]; exact hy₁) p hp_in
              · rw [(h_cont_false _ _).mpr hp_in, if_neg Bool.false_ne_true]
                have hp_notA : p ∉ cA := fun h => hp_in ((hunion p).mpr (Or.inl h))
                have hp_notB : p ∉ cB := fun h => hp_in ((hunion p).mpr (Or.inr h))
                rw [h_mkPre_getD b1 b2 p hp, if_neg hp_notA, if_neg hp_notB]
            dsimp only [cm] at hf'_eq
            rw [← hf'_eq]
            simp
          have hcoeff_fa : frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ fa f' = 1 :=
            h_coeff_pre false (!b_out) (by cases b_out <;> rfl)
          have hcoeff_fb : frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ fb f' = 1 :=
            h_coeff_pre true b_out (by cases b_out <;> rfl)
          have hcoeff_other : ∀ f ∈ allCircleLabelingsFlat D₁ v₁, f ≠ fa → f ≠ fb →
              frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f f' = 0 := by
            intro f hf_mem hne_a hne_b
            have hf_val1 : isValidLeeGen D₁ (v₁, f) = true := (hlbls1.2 hv₁_len f).mp hf_mem
            have hf_c1 := ((hS₁.2.2.2.2.2.2.2.2.2.1 v₁ f).mp hf_val1).2.2
            unfold frobStepCoeff
            dsimp only
            rw [hsame]
            simp only [Bool.not_false, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false, beq_iff_eq]
            intro hf'_eq
            have hy₁_in_cm : y₁ ∈ cm := (hS₂.2.2.2.2.2.1 v₂ y₁ (by rw [hlen12]; exact hy₁)).1
            have hb_prod : (f.getD x₁ false == f.getD x₂ false) = b_out := by
              have hg := congrArg (fun l => l.getD y₁ false) hf'_eq
              rw [h_setC_getD D₁.length cm _ f y₁ hy₁, List.contains_iff_mem.mpr hy₁_in_cm] at hg
              exact hg.symm
            have hf_out : ∀ p < 4 * D₁.length, p ∉ cA → p ∉ cB → f.getD p false = f'.getD p false := by
              intro p hp hpA0 hpB0
              have hp_not_cm : p ∉ cm := fun h => (hunion p).mp h |>.elim hpA0 hpB0
              rw [hf'_eq, h_setC_getD D₁.length cm _ f p hp, (h_cont_false _ _).mpr hp_not_cm]
              rfl
            cases hb1 : f.getD x₁ false
            · have hb2 : f.getD x₂ false = !b_out := by
                rw [hb1] at hb_prod
                revert hb_prod
                generalize f.getD x₂ false = bx
                generalize b_out = bo
                intro hbp
                cases bx <;> cases bo <;> cases hbp <;> rfl
              apply hne_a
              apply h_valid_ext f fa hf_val1 (h_mkPre_val false (!b_out))
              intro p hp
              rw [h_mkPre_getD false (!b_out) p hp]
              by_cases hpA0 : p ∈ cA
              · rw [if_pos hpA0, hf_c1 x₁ hx₁ p hpA0, hb1]
              · rw [if_neg hpA0]
                by_cases hpB0 : p ∈ cB
                · rw [if_pos hpB0, hf_c1 x₂ hx₂ p hpB0, hb2]
                · rw [if_neg hpB0, hf_out p hp hpA0 hpB0]
            · have hb2 : f.getD x₂ false = b_out := by
                rw [hb1] at hb_prod
                revert hb_prod
                generalize f.getD x₂ false = bx
                generalize b_out = bo
                intro hbp
                cases bx <;> cases bo <;> cases hbp <;> rfl
              apply hne_b
              apply h_valid_ext f fb hf_val1 (h_mkPre_val true b_out)
              intro p hp
              rw [h_mkPre_getD true b_out p hp]
              by_cases hpA0 : p ∈ cA
              · rw [if_pos hpA0, hf_c1 x₁ hx₁ p hpA0, hb1]
              · rw [if_neg hpA0]
                by_cases hpB0 : p ∈ cB
                · rw [if_pos hpB0, hf_c1 x₂ hx₂ p hpB0, hb2]
                · rw [if_neg hpB0, hf_out p hp hpA0 hpB0]

          rw [h_sum_two (allCircleLabelingsFlat D₁ v₁) fa fb _ hlbls1.1 hfa_mem hfb_mem hfa_ne_fb
            (fun f hf h1 h2 => by rw [hcoeff_other f hf h1 h2]; simp)]
          rw [hcoeff_fa, hcoeff_fb]
          simp only [Int.cast_one, mul_one, Bool.not_false, ↓reduceIte]
          obtain ⟨r_m, r₁, r₂, rest, hrm_in, _, hr₁_in, _, hr₂_in, _, hrest, hperm_m, hperm_s⟩ :=
            h_reps_perm D₂ D₁ v₂ v₁ y₁ x₁ x₂ hS₂_keep hS₁_keep hlen12 hy₁ hx₁ hx₂ hsame hunion hunt
          rw [h_psi_val D₁ v₁ κ fa hS₁_keep (h_mkPre_val false (!b_out)),
              h_psi_val D₁ v₁ κ fb hS₁_keep (h_mkPre_val true b_out),
              h_psi_val D₂ v₂ κ f' hS₂_keep hf'_val]
          rw [(hperm_s.map (fun p => chi (κ.getD p false) (fa.getD p false))).prod_eq,
              (hperm_s.map (fun p => chi (κ.getD p false) (fb.getD p false))).prod_eq,
              (hperm_m.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod_eq]
          simp only [List.map_cons, List.prod_cons]
          have h_rest_prod : ∀ b1 b2 : Bool,
              (rest.map (fun p => chi (κ.getD p false) ((mkPre b1 b2).getD p false))).prod =
                (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod := by
            intro b1 b2
            congr 1; apply List.map_congr_left
            intro p hp
            obtain ⟨hp_lt, hp_not⟩ := hrest p hp
            have hp_notA : p ∉ cA := fun h => hp_not ((hunion p).mpr (Or.inl h))
            have hp_notB : p ∉ cB := fun h => hp_not ((hunion p).mpr (Or.inr h))
            rw [h_mkPre_getD b1 b2 p hp_lt, if_neg hp_notA, if_neg hp_notB]
          rw [h_rest_prod false (!b_out), h_rest_prod true b_out]
          have hfa_r₁ : fa.getD r₁ false = false := by
            rw [h_mkPre_getD false (!b_out) r₁ ((hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).2.1 r₁ hr₁_in).1, if_pos hr₁_in]
          have hfa_r₂ : fa.getD r₂ false = !b_out := by
            have hr₂_notA : r₂ ∉ cA := fun h => hcAB_disj r₂ h hr₂_in
            rw [h_mkPre_getD false (!b_out) r₂ ((hS₁.2.2.2.2.2.1 v₁ x₂ hx₂).2.1 r₂ hr₂_in).1,
              if_neg hr₂_notA, if_pos hr₂_in]
          have hfb_r₁ : fb.getD r₁ false = true := by
            rw [h_mkPre_getD true b_out r₁ ((hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).2.1 r₁ hr₁_in).1, if_pos hr₁_in]
          have hfb_r₂ : fb.getD r₂ false = b_out := by
            have hr₂_notA : r₂ ∉ cA := fun h => hcAB_disj r₂ h hr₂_in
            rw [h_mkPre_getD true b_out r₂ ((hS₁.2.2.2.2.2.1 v₁ x₂ hx₂).2.1 r₂ hr₂_in).1,
              if_neg hr₂_notA, if_pos hr₂_in]
          have hκ_r₁ : κ.getD r₁ false = κ.getD x₁ false := hκ_const x₁ hx₁ r₁ hr₁_in
          have hκ_r₂ : κ.getD r₂ false = κ.getD x₂ false := hκ_const x₂ hx₂ r₂ hr₂_in
          have hf'_rm : f'.getD r_m false = b_out :=
            hf'_const y₁ (by rw [hlen12]; exact hy₁) r_m hrm_in
          rw [hfa_r₁, hfa_r₂, hfb_r₁, hfb_r₂, hκ_r₁, hκ_r₂, hf'_rm]
          by_cases hκ_eq : κ.getD x₁ false = κ.getD x₂ false
          · have hκ_bne : (κ.getD x₁ false != κ.getD x₂ false) = false := h_bne_eq_false _ _ hκ_eq
            have hκ_val2' := hκ_valid2 hκ_eq
            have hκ_c2 := ((hS₂.2.2.2.2.2.2.2.2.2.1 v₂ κ).mp hκ_val2').2.2
            have hκ_rm : κ.getD r_m false = κ.getD x₁ false :=
              (hκ_c2 y₁ (by rw [hlen12]; exact hy₁) r_m hrm_in).trans
                (hκ_c2 y₁ (by rw [hlen12]; exact hy₁) x₁ hx₁_y₁).symm
            rw [hκ_bne, hκ_rm, ← hκ_eq]
            cases κ.getD x₁ false <;> cases b_out <;> simp [chi] <;> ring
          · have hκ_bne : (κ.getD x₁ false != κ.getD x₂ false) = true := bne_iff_ne.mpr hκ_eq
            rw [hκ_bne]
            revert hκ_eq
            generalize κ.getD x₁ false = k1
            generalize κ.getD x₂ false = k2
            generalize b_out = bo
            intro hne_k
            cases k1 <;> cases k2 <;> try (exact False.elim (hne_k rfl))
            all_goals (cases bo <;> simp [chi] <;> ring)
      | true =>
          obtain ⟨hdisj', hunion', hunt', _⟩ := hSplit hsame
          have hκ_eq : κ.getD x₁ false = κ.getD x₂ false :=
            (hκ_const x₁ hx₁ x₂ (List.contains_iff_mem.mp hsame)).symm
          have hκ_bne : (κ.getD x₁ false != κ.getD x₂ false) = false := h_bne_eq_false _ _ hκ_eq
          let c0 := circleOfFlat D₁ v₁ x₁
          let c1 := circleOfFlat D₂ v₂ y₁
          let c2 := circleOfFlat D₂ v₂ y₂
          have hy₁' : y₁ < 4 * D₂.length := by rw [hlen12]; exact hy₁
          have hy₂' : y₂ < 4 * D₂.length := by rw [hlen12]; exact hy₂
          have hx₁' : x₁ < 4 * D₂.length := by rw [hlen12]; exact hx₁
          have hc12_disj : ∀ p : ℕ, p ∈ c1 → p ∉ c2 := by
            intro p hp1 hp2
            have hp_lt : p < 4 * D₂.length := ((hS₂.2.2.2.2.2.1 v₂ y₁ hy₁').2.1 p hp1).1
            have h1 : sameCircleFlat D₂ v₂ y₁ p = true := List.contains_iff_mem.mpr hp1
            have h2 : sameCircleFlat D₂ v₂ p y₂ = true := by
              rw [hS₂.2.2.2.2.2.2.1 v₂ p y₂ hp_lt hy₂']; exact List.contains_iff_mem.mpr hp2
            have h3 := hS₂.2.2.2.2.2.2.2.1 v₂ y₁ p y₂ hy₁' h1 h2
            rw [hdisj'] at h3; cases h3
          let b1' := f'.getD y₁ false
          let b2' := f'.getD y₂ false
          let b_in := (b1' != b2')
          let f₀ := setCircleLabelFlat D₁.length c0 b_in f'
          have hf₀_val : isValidLeeGen D₁ (v₁, f₀) = true := by
            rw [hS₁.2.2.2.2.2.2.2.2.2.1 v₁ f₀]
            refine ⟨hv₁_len, h_setC_len D₁.length c0 b_in f', ?_⟩
            intro p hp x hx
            have hx_lt : x < 4 * D₁.length := ((hS₁.2.2.2.2.2.1 v₁ p hp).2.1 x hx).1
            dsimp only [f₀]
            rw [h_setC_getD D₁.length c0 b_in f' x hx_lt, h_setC_getD D₁.length c0 b_in f' p hp]
            by_cases hp0 : p ∈ c0
            · have hx0 : x ∈ c0 := List.contains_iff_mem.mp
                (hS₁.2.2.2.2.2.2.2.1 v₁ x₁ p x hx₁ (List.contains_iff_mem.mpr hp0) (List.contains_iff_mem.mpr hx))
              rw [List.contains_iff_mem.mpr hx0, List.contains_iff_mem.mpr hp0, if_pos rfl, if_pos rfl]
            · have hx_not0 : x ∉ c0 := by
                intro hx0
                have hx_p : p ∈ circleOfFlat D₁ v₁ x := by
                  have hs : sameCircleFlat D₁ v₁ x p = true := by
                    rw [hS₁.2.2.2.2.2.2.1 v₁ x p hx_lt hp]; exact List.contains_iff_mem.mpr hx
                  exact List.contains_iff_mem.mp hs
                exact hp0 (List.contains_iff_mem.mp
                  (hS₁.2.2.2.2.2.2.2.1 v₁ x₁ x p hx₁ (List.contains_iff_mem.mpr hx0) (List.contains_iff_mem.mpr hx_p)))
              rw [(h_cont_false _ _).mpr hx_not0, (h_cont_false _ _).mpr hp0,
                if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
              exact hf'_const p (by rw [hlen12]; exact hp) x ((hunt' p hp hp0 x).mpr hx)
          have hf₀_mem : f₀ ∈ allCircleLabelingsFlat D₁ v₁ := (hlbls1.2 hv₁_len f₀).mpr hf₀_val
          have hy₁_c1 : y₁ ∈ c1 := (hS₂.2.2.2.2.2.1 v₂ y₁ hy₁').1
          have hy₂_c2 : y₂ ∈ c2 := (hS₂.2.2.2.2.2.1 v₂ y₂ hy₂').1
          have hy₁_not_c2 : y₁ ∉ c2 := hc12_disj y₁ hy₁_c1

          have h_fout_get : ∀ (u : List Bool) (a1 a2 : Bool),
              let fo := setCircleLabelFlat D₁.length c1 a1 (setCircleLabelFlat D₁.length c2 a2 u)
              fo.getD y₁ false = a1 ∧ fo.getD y₂ false = a2 := by
            intro u a1 a2 fo
            refine ⟨?_, ?_⟩
            · dsimp only [fo]
              rw [h_setC_getD D₁.length c1 a1 _ y₁ hy₁, List.contains_iff_mem.mpr hy₁_c1]; rfl
            · dsimp only [fo]
              rw [h_setC_getD D₁.length c1 a1 _ y₂ hy₂,
                (h_cont_false _ _).mpr (fun h => hc12_disj y₂ h hy₂_c2),
                if_neg Bool.false_ne_true,
                h_setC_getD D₁.length c2 a2 u y₂ hy₂, List.contains_iff_mem.mpr hy₂_c2]; rfl

          have h_f'_eq_split : setCircleLabelFlat D₁.length c1 b1'
              (setCircleLabelFlat D₁.length c2 b2' f₀) = f' := by
            apply h_valid2_ext _ f' (h_setC_len D₁.length c1 b1' _) hf'_len
            intro p hp
            rw [h_setC_getD D₁.length c1 b1' _ p hp]
            by_cases hp1 : p ∈ c1
            · rw [List.contains_iff_mem.mpr hp1, if_pos rfl]
              exact (hf'_const y₁ hy₁' p hp1).symm
            · rw [(h_cont_false _ _).mpr hp1, if_neg Bool.false_ne_true,
                h_setC_getD D₁.length c2 b2' f₀ p hp]
              by_cases hp2 : p ∈ c2
              · rw [List.contains_iff_mem.mpr hp2, if_pos rfl]
                exact (hf'_const y₂ hy₂' p hp2).symm
              · rw [(h_cont_false _ _).mpr hp2, if_neg Bool.false_ne_true]
                have hp_not0 : p ∉ c0 := fun h => (hunion' p).mp h |>.elim hp1 hp2
                dsimp only [f₀]
                rw [h_setC_getD D₁.length c0 b_in f' p hp, (h_cont_false _ _).mpr hp_not0,
                  if_neg Bool.false_ne_true]

          have hcoeff_f₀ : frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f₀ f' = 1 := by
            unfold frobStepCoeff
            dsimp only
            rw [hsame]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hf₀_x₁ : f₀.getD x₁ false = b_in := by
              dsimp only [f₀]
              rw [h_setC_getD D₁.length c0 b_in f' x₁ hx₁,
                List.contains_iff_mem.mpr (hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).1]; rfl
            rw [hf₀_x₁]
            have hb1_or : b1' = false ∨ b1' = true := by cases b1' <;> simp
            have hb2_or : b2' = false ∨ b2' = true := by cases b2' <;> simp
            rcases hb1_or with hb1_val | hb1_val <;> rcases hb2_or with hb2_val | hb2_val
            · 
              have hb_in : ¬(b_in = true) := by dsimp only [b_in]; rw [hb1_val, hb2_val]; decide
              rw [if_neg hb_in]
              have h1_eq : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 false f₀) := by
                have heq := h_f'_eq_split; rw [hb1_val, hb2_val] at heq; exact heq.symm
              have h2_ne : f' ≠ setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 true f₀) := by
                intro heq
                have hg := congrArg (fun l => l.getD y₁ false) heq
                rw [(h_fout_get f₀ true true).1] at hg
                change b1' = true at hg; rw [hb1_val] at hg; cases hg
              dsimp only [c1, c2] at h1_eq h2_ne
              rw [← h1_eq, beq_self_eq_true, beq_false_of_ne h2_ne]
              rfl
            · 
              have hb_in : b_in = true := by dsimp only [b_in]; rw [hb1_val, hb2_val]; rfl
              rw [if_pos hb_in]
              have h2_eq : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 true f₀) := by
                have heq := h_f'_eq_split; rw [hb1_val, hb2_val] at heq; exact heq.symm
              have h1_ne : f' ≠ setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 false f₀) := by
                intro heq
                have hg := congrArg (fun l => l.getD y₁ false) heq
                rw [(h_fout_get f₀ true false).1] at hg
                change b1' = true at hg; rw [hb1_val] at hg; cases hg
              dsimp only [c1, c2] at h2_eq h1_ne
              rw [beq_false_of_ne h1_ne, ← h2_eq, beq_self_eq_true]
              rfl
            · 
              have hb_in : b_in = true := by dsimp only [b_in]; rw [hb1_val, hb2_val]; rfl
              rw [if_pos hb_in]
              have h1_eq : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 false f₀) := by
                have heq := h_f'_eq_split; rw [hb1_val, hb2_val] at heq; exact heq.symm
              have h2_ne : f' ≠ setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 true f₀) := by
                intro heq
                have hg := congrArg (fun l => l.getD y₁ false) heq
                rw [(h_fout_get f₀ false true).1] at hg
                change b1' = false at hg; rw [hb1_val] at hg; cases hg
              dsimp only [c1, c2] at h1_eq h2_ne
              rw [← h1_eq, beq_self_eq_true, beq_false_of_ne h2_ne]
              rfl
            · 
              have hb_in : ¬(b_in = true) := by dsimp only [b_in]; rw [hb1_val, hb2_val]; decide
              rw [if_neg hb_in]
              have h2_eq : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 true f₀) := by
                have heq := h_f'_eq_split; rw [hb1_val, hb2_val] at heq; exact heq.symm
              have h1_ne : f' ≠ setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 false f₀) := by
                intro heq
                have hg := congrArg (fun l => l.getD y₁ false) heq
                rw [(h_fout_get f₀ false false).1] at hg
                change b1' = false at hg; rw [hb1_val] at hg; cases hg
              dsimp only [c1, c2] at h2_eq h1_ne
              rw [beq_false_of_ne h1_ne, ← h2_eq, beq_self_eq_true]
              rfl

          have hcoeff_other : ∀ f ∈ allCircleLabelingsFlat D₁ v₁, f ≠ f₀ →
              frobStepCoeff D₁ D₂ v₁ v₂ x₁ x₂ y₁ y₂ f f' = 0 := by
            intro f hf_mem hne_0
            have hf_val1 : isValidLeeGen D₁ (v₁, f) = true := (hlbls1.2 hv₁_len f).mp hf_mem
            have hf_c1 := ((hS₁.2.2.2.2.2.2.2.2.2.1 v₁ f).mp hf_val1).2.2
            unfold frobStepCoeff
            dsimp only
            rw [hsame]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_contra hne_z
            have h_extract : ∀ a1 a2 : Bool,
                f' = setCircleLabelFlat D₁.length c1 a1 (setCircleLabelFlat D₁.length c2 a2 f) →
                b1' = a1 ∧ b2' = a2 ∧
                  (∀ p < 4 * D₁.length, p ∉ c0 → f.getD p false = f'.getD p false) := by
              intro a1 a2 heq
              refine ⟨?_, ?_, ?_⟩
              · have hg := congrArg (fun l => l.getD y₁ false) heq
                rw [(h_fout_get f a1 a2).1] at hg; exact hg
              · have hg := congrArg (fun l => l.getD y₂ false) heq
                rw [(h_fout_get f a1 a2).2] at hg; exact hg
              · intro p hp hp_not0
                have hp1 : p ∉ c1 := fun h => hp_not0 ((hunion' p).mpr (Or.inl h))
                have hp2 : p ∉ c2 := fun h => hp_not0 ((hunion' p).mpr (Or.inr h))
                rw [heq, h_setC_getD D₁.length c1 a1 _ p hp, (h_cont_false _ _).mpr hp1,
                  if_neg Bool.false_ne_true, h_setC_getD D₁.length c2 a2 f p hp,
                  (h_cont_false _ _).mpr hp2, if_neg Bool.false_ne_true]
            have hf_eq_f₀ : f.getD x₁ false = b_in ∧
                (∀ p < 4 * D₁.length, p ∉ c0 → f.getD p false = f'.getD p false) := by
              cases hfx : f.getD x₁ false
              · rw [hfx] at hne_z
                simp only [Bool.false_eq_true, ↓reduceIte] at hne_z
                by_cases h1 : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 false f)
                · obtain ⟨hb1_e, hb2_e, hout⟩ := h_extract false false h1
                  exact ⟨by dsimp only [b_in]; rw [hb1_e, hb2_e]; rfl, hout⟩
                · by_cases h2 : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 true f)
                  · obtain ⟨hb1_e, hb2_e, hout⟩ := h_extract true true h2
                    exact ⟨by dsimp only [b_in]; rw [hb1_e, hb2_e]; rfl, hout⟩
                  · dsimp only [c1, c2] at h1 h2
                    rw [beq_false_of_ne h1, beq_false_of_ne h2] at hne_z
                    simp at hne_z
              · rw [hfx] at hne_z
                simp only [↓reduceIte] at hne_z
                by_cases h1 : f' = setCircleLabelFlat D₁.length c1 true (setCircleLabelFlat D₁.length c2 false f)
                · obtain ⟨hb1_e, hb2_e, hout⟩ := h_extract true false h1
                  exact ⟨by dsimp only [b_in]; rw [hb1_e, hb2_e]; rfl, hout⟩
                · by_cases h2 : f' = setCircleLabelFlat D₁.length c1 false (setCircleLabelFlat D₁.length c2 true f)
                  · obtain ⟨hb1_e, hb2_e, hout⟩ := h_extract false true h2
                    exact ⟨by dsimp only [b_in]; rw [hb1_e, hb2_e]; rfl, hout⟩
                  · dsimp only [c1, c2] at h1 h2
                    rw [beq_false_of_ne h1, beq_false_of_ne h2] at hne_z
                    simp at hne_z
            apply hne_0
            apply h_valid_ext f f₀ hf_val1 hf₀_val
            intro p hp
            dsimp only [f₀]
            rw [h_setC_getD D₁.length c0 b_in f' p hp]
            by_cases hp0 : p ∈ c0
            · rw [List.contains_iff_mem.mpr hp0, if_pos rfl, hf_c1 x₁ hx₁ p hp0, hf_eq_f₀.1]
            · rw [(h_cont_false _ _).mpr hp0, if_neg Bool.false_ne_true, hf_eq_f₀.2 p hp hp0]

          rw [h_sum_single (allCircleLabelingsFlat D₁ v₁) f₀ _ hlbls1.1 hf₀_mem
            (fun f hf hne => by rw [hcoeff_other f hf hne]; simp)]
          rw [hcoeff_f₀, hκ_bne]
          simp only [Int.cast_one, mul_one, Bool.false_eq_true, ↓reduceIte, Bool.not_true, one_mul]
          obtain ⟨r_m, s₁, s₂, rest, hrm_in, _, hs₁_in, _, hs₂_in, _, hrest, hperm_m, hperm_s⟩ :=
            h_reps_perm D₁ D₂ v₁ v₂ x₁ y₁ y₂ hS₁_keep hS₂_keep hlen12.symm hx₁' hy₁' hy₂' hdisj' hunion'
              (fun q hq hq_not p => (hunt' q (by rwa [hlen12] at hq) hq_not p).symm)
          rw [h_psi_val D₁ v₁ κ f₀ hS₁_keep hf₀_val, h_psi_val D₂ v₂ κ f' hS₂_keep hf'_val]
          rw [(hperm_m.map (fun p => chi (κ.getD p false) (f₀.getD p false))).prod_eq,
              (hperm_s.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod_eq]
          simp only [List.map_cons, List.prod_cons]
          have h_rest_prod : (rest.map (fun p => chi (κ.getD p false) (f₀.getD p false))).prod =
              (rest.map (fun p => chi (κ.getD p false) (f'.getD p false))).prod := by
            congr 1; apply List.map_congr_left
            intro p hp
            obtain ⟨hp_lt', hp_not0⟩ := hrest p hp
            rw [hlen12] at hp_lt'
            dsimp only [f₀]
            rw [h_setC_getD D₁.length c0 b_in f' p hp_lt', (h_cont_false _ _).mpr hp_not0,
              if_neg Bool.false_ne_true]
          rw [h_rest_prod]
          have hf₀_rm : f₀.getD r_m false = b_in := by
            dsimp only [f₀]
            rw [h_setC_getD D₁.length c0 b_in f' r_m ((hS₁.2.2.2.2.2.1 v₁ x₁ hx₁).2.1 r_m hrm_in).1,
              List.contains_iff_mem.mpr hrm_in]; rfl
          have hf'_s₁ : f'.getD s₁ false = b1' := hf'_const y₁ hy₁' s₁ hs₁_in
          have hf'_s₂ : f'.getD s₂ false = b2' := hf'_const y₂ hy₂' s₂ hs₂_in
          have hκ_val2' := hκ_valid2 hκ_eq
          have hκ_c2 := ((hS₂.2.2.2.2.2.2.2.2.2.1 v₂ κ).mp hκ_val2').2.2
          have hκ_rm : κ.getD r_m false = κ.getD x₁ false := hκ_const x₁ hx₁ r_m hrm_in
          have hκ_s₁ : κ.getD s₁ false = κ.getD x₁ false :=
            (hκ_c2 y₁ hy₁' s₁ hs₁_in).trans (hκ_c2 y₁ hy₁' x₁ hx₁_y₁).symm
          have hκ_s₂ : κ.getD s₂ false = κ.getD x₁ false :=
            ((hκ_c2 y₂ hy₂' s₂ hs₂_in).trans (hκ_c2 y₂ hy₂' x₂ hx₂_y₂).symm).trans hκ_eq.symm
          rw [hf₀_rm, hf'_s₁, hf'_s₂, hκ_rm, hκ_s₁, hκ_s₂]
          dsimp only [b_in]
          cases κ.getD x₁ false <;> cases b1' <;> cases b2' <;> simp [chi] <;> ring

    
    have hSad_lin : ∀ u₁ u₂ : LeeGen → ℚ, ∀ a b : ℚ,
        leeSaddleMap D D' pA pB (a • u₁ + b • u₂) =
          a • leeSaddleMap D D' pA pB u₁ + b • leeSaddleMap D D' pA pB u₂ := by
      intro u₁ u₂ a b
      funext g'
      unfold leeSaddleMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · simp only [add_mul, List.sum_map_add, mul_assoc, h_rat_sum_mul]
      · simp

    have hSad_zero : leeSaddleMap D D' pA pB 0 = 0 := by
      funext g'
      unfold leeSaddleMap
      split_ifs
      · exact h_sum_zero _ _ (fun _ _ => by simp)
      · rfl

    have hDiff_lin : ∀ (M : PlanarDiagram) (u₁ u₂ : LeeGen → ℚ) (a b : ℚ),
        leeDiff M (a • u₁ + b • u₂) = a • leeDiff M u₁ + b • leeDiff M u₂ := by
      intro M u₁ u₂ a b
      funext g'
      unfold leeDiff
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · simp only [add_mul, List.sum_map_add, mul_assoc, h_rat_sum_mul]
      · simp

    have hDiff_zero : ∀ M : PlanarDiagram, leeDiff M 0 = 0 := by
      intro M
      funext g'
      unfold leeDiff
      split_ifs
      · exact h_sum_zero _ _ (fun _ _ => by simp)
      · rfl

    have h_lin_sum2D : ∀ {α : Type} (Ψ : (LeeGen → ℚ) → (LeeGen → ℚ)),
        (∀ u₁ u₂ : LeeGen → ℚ, ∀ a b : ℚ, Ψ (a • u₁ + b • u₂) = a • Ψ u₁ + b • Ψ u₂) →
        Ψ 0 = 0 →
        ∀ (xs : List α) (c : α → ℚ) (u : α → LeeGen → ℚ),
          Ψ ((xs.map (fun x => c x • u x)).sum) = (xs.map (fun x => c x • Ψ (u x))).sum := by
      intro α Ψ hlin h0 xs c u
      induction xs with
      | nil => simpa using h0
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hstep := hlin (u hd) ((tl.map (fun x => c x • u x)).sum) (c hd) 1
          simp only [one_smul] at hstep
          rw [hstep, ih]

    have h_eval_sum2D : ∀ {α : Type} (xs : List α) (F : α → LeeGen → ℚ) (g₀ : LeeGen),
        ((xs.map F).sum) g₀ = (xs.map (fun x => F x g₀)).sum := by
      intro α xs F g₀
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [Pi.add_apply, ih]

    
    have hSad_chain : ∀ i : ℤ, ∀ u : LeeGen → ℚ,
        IsLeeChain D i u → IsLeeChain D' i (leeSaddleMap D D' pA pB u) := by
      intro i u hu g' hne
      unfold leeSaddleMap at hne
      cases hcont' : (allValidLeeGens D').contains g' with
      | false => rw [hcont'] at hne; exact False.elim (hne rfl)
      | true =>
          rw [hcont', if_pos rfl] at hne
          refine ⟨rfl, ?_⟩
          have hex : ∃ g ∈ allValidLeeGens D, u g * (leeSaddleCoeffInt D D' pA pB g g' : ℚ) ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hne (h_sum_zero _ _ hall)
          rcases hex with ⟨g, _, hprod_ne⟩
          have hug_ne : u g ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul])
          have hc_ne : leeSaddleCoeffInt D D' pA pB g g' ≠ 0 :=
            fun h0 => hprod_ne (by rw [h0]; simp)
          unfold leeSaddleCoeffInt at hc_ne
          cases hcond : (isValidLeeGen D g && (g.1 == g'.1)) with
          | false => rw [hcond] at hc_ne; exact False.elim (hc_ne rfl)
          | true =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              have hgr := (hu g hug_ne).2
              unfold leeHomGrading at hgr ⊢
              rw [← hcond.2, hneg]
              exact hgr

    
    have hSad_qgr : ∀ q₀ : ℤ, ∀ u : LeeGen → ℚ,
        (∀ g : LeeGen, u g ≠ 0 → q₀ ≤ leeQuantumGrading D g) →
        ∀ g' : LeeGen, leeSaddleMap D D' pA pB u g' ≠ 0 → q₀ - 1 ≤ leeQuantumGrading D' g' := by
      intro q₀ u hq ⟨v', f'⟩ hne
      unfold leeSaddleMap at hne
      cases hcont' : (allValidLeeGens D').contains (v', f') with
      | false => rw [hcont'] at hne; exact False.elim (hne rfl)
      | true =>
          rw [hcont', if_pos rfl] at hne
          have hex : ∃ g ∈ allValidLeeGens D,
              u g * (leeSaddleCoeffInt D D' pA pB g (v', f') : ℚ) ≠ 0 := by
            by_contra hall; push_neg at hall; exact hne (h_sum_zero _ _ hall)
          rcases hex with ⟨⟨v, f⟩, _, hprod_ne⟩
          have hug_ne : u (v, f) ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul])
          have hc_ne : leeSaddleCoeffInt D D' pA pB (v, f) (v', f') ≠ 0 :=
            fun h0 => hprod_ne (by rw [h0]; simp)
          unfold leeSaddleCoeffInt at hc_ne
          cases hcond : (isValidLeeGen D (v, f) && (v == v')) with
          | false => rw [hcond] at hc_ne; exact False.elim (hc_ne rfl)
          | true =>
              rw [hcond, if_pos rfl] at hc_ne
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨hvf_val, rfl⟩
              have hv_len : v.length = D.length := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v f).mp hvf_val).1
              have hfrob_ne : frobStepCoeff D D' v v pA pB pA pB f f' ≠ 0 := by
                intro h0
                apply hc_ne
                unfold frobStepCoeff at h0
                dsimp only at h0 ⊢
                have hpair_eq : ∀ u₀ : List Bool, ((v, f') == (v, u₀)) = (f' == u₀) := by
                  intro u₀
                  by_cases hfe : f' = u₀
                  · subst hfe; simp
                  · have hne_p : (v, f') ≠ (v, u₀) := fun h => hfe (Prod.mk.inj h).2
                    rw [beq_false_of_ne hne_p, beq_false_of_ne hfe]
                cases hs_ab : sameCircleFlat D v pA pB <;> cases hf_a : f.getD pA false <;>
                  simp only [hs_ab, hf_a, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpair_eq] at h0 ⊢ <;>
                  exact h0
              have hp_shift := h_frob_pgr D D' v v pA pB pA pB f f' hSpecD hSpecD'
                (hSad v hv_len) hvf_val hfrob_ne
              have hq_base := hq (v, f) hug_ne
              unfold leeQuantumGrading leeHomGrading at hq_base ⊢
              dsimp only at hq_base ⊢
              rw [hpos, hneg]
              omega

    
    have hSad_psi : ∀ v κ : List Bool, isValidLeeGen D (v, κ) = true →
        leeSaddleMap D D' pA pB (purePsi D v κ) = saddleScalar D v κ pA pB • purePsi D' v κ := by
      intro v κ hvκ
      have hv_len : v.length = D.length := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v κ).mp hvκ).1
      have hv_mem : v ∈ allBoolLists D.length := ((h_bool_lists D.length).2 v).mpr hv_len
      have hfrob := h_frob_psi D D' v v pA pB pA pB κ hSpecD hSpecD' (hSad v hv_len) hvκ
      funext ⟨v', f'⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold leeSaddleMap
      by_cases hcont' : (allValidLeeGens D').contains (v', f') = true
      · rw [hcont', if_pos rfl]
        have hvf'_val : isValidLeeGen D' (v', f') = true :=
          (hSpecD'.2.2.2.2.2.2.2.2.2.2.2.2 (v', f')).mp (List.contains_iff_mem.mp hcont')
        unfold allValidLeeGens
        rw [List.map_flatMap]
        have h_rw : (fun u =>
            List.map (fun g => purePsi D v κ g * (leeSaddleCoeffInt D D' pA pB g (v', f') : ℚ))
              (List.map (fun f => (u, f)) (allCircleLabelingsFlat D u))) =
            (fun u => (allCircleLabelingsFlat D u).map (fun f =>
              purePsi D v κ (u, f) * (leeSaddleCoeffInt D D' pA pB (u, f) (v', f') : ℚ))) := by
          funext u; rw [List.map_map]; rfl
        rw [h_rw]
        rw [h_flatMap_single (allBoolLists D.length) v (allCircleLabelingsFlat D)
          (fun u f => purePsi D v κ (u, f) * (leeSaddleCoeffInt D D' pA pB (u, f) (v', f') : ℚ))
          (h_bool_lists D.length).1 hv_mem
          (fun u _ hne f _ => by
            unfold purePsi
            have hbeq : ((u, f).1 == v) = false := beq_false_of_ne hne
            rw [hbeq]; simp)]
        by_cases hvv' : v' = v
        · rw [hvv'] at hvf'_val ⊢
          have h_coeff_eq : ∀ f ∈ allCircleLabelingsFlat D v,
              leeSaddleCoeffInt D D' pA pB (v, f) (v, f') =
                frobStepCoeff D D' v v pA pB pA pB f f' := by
            intro f hf_mem
            have hf_val : isValidLeeGen D (v, f) = true :=
              ((hSpecD.2.2.2.2.2.2.2.2.2.2.1 v).2 hv_len f).mp hf_mem
            unfold leeSaddleCoeffInt
            have hcond : (isValidLeeGen D (v, f) && ((v, f).1 == (v, f').1)) = true := by simp [hf_val]
            rw [hcond, if_pos rfl]
            unfold frobStepCoeff
            dsimp only
            have hpair_eq : ∀ u₀ : List Bool, ((v, f') == (v, u₀)) = (f' == u₀) := by
              intro u₀
              by_cases hfe : f' = u₀
              · subst hfe; simp
              · have hne_p : (v, f') ≠ (v, u₀) := fun h => hfe (Prod.mk.inj h).2
                rw [beq_false_of_ne hne_p, beq_false_of_ne hfe]
            cases sameCircleFlat D v pA pB <;> cases f.getD pA false <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpair_eq]
          have h_map_eq : (allCircleLabelingsFlat D v).map (fun f =>
                purePsi D v κ (v, f) * (leeSaddleCoeffInt D D' pA pB (v, f) (v, f') : ℚ)) =
              (allCircleLabelingsFlat D v).map (fun f =>
                purePsi D v κ (v, f) * (frobStepCoeff D D' v v pA pB pA pB f f' : ℚ)) := by
            apply List.map_congr_left
            intro f hf_mem; rw [h_coeff_eq f hf_mem]
          rw [h_map_eq, hfrob.2 f' hvf'_val]
          rfl
        · unfold purePsi
          have hbeq' : ((v', f').1 == v) = false := beq_false_of_ne hvv'
          rw [hbeq']
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          apply h_sum_zero (allCircleLabelingsFlat D v)
          intro f _
          unfold leeSaddleCoeffInt
          have hbeq2 : ((v, f).1 == (v', f').1) = false := beq_false_of_ne (Ne.symm hvv')
          rw [hbeq2]; simp
      · have hcont_f : (allValidLeeGens D').contains (v', f') = false := Bool.eq_false_iff.mpr hcont'
        unfold purePsi
        rw [hcont_f]; simp

    
    have hDiff_psi : ∀ (M : PlanarDiagram),
        DiagramCircleSpec M →
        (∀ v : List Bool, v.length = M.length →
          ∀ r < M.length, v.getD r false = false →
            BinaryCircleSurgery M M v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) →
        ∀ v κ : List Bool, isValidLeeGen M (v, κ) = true →
        leeDiff M (purePsi M v κ) =
          ((List.range M.length).map (fun r =>
            muEdgeCoeff M v κ r • purePsi M (v.set r true) κ)).sum := by
      intro M hSM hFlipM v κ hvκ
      have hv_len : v.length = M.length := ((hSM.2.2.2.2.2.2.2.2.2.1 v κ).mp hvκ).1
      have hv_mem : v ∈ allBoolLists M.length := ((h_bool_lists M.length).2 v).mpr hv_len
      funext ⟨v', f'⟩
      rw [h_eval_sum2D]
      unfold leeDiff
      by_cases hcont' : (allValidLeeGens M).contains (v', f') = true
      · rw [hcont', if_pos rfl]
        have hvf'_val : isValidLeeGen M (v', f') = true :=
          (hSM.2.2.2.2.2.2.2.2.2.2.2.2 (v', f')).mp (List.contains_iff_mem.mp hcont')
        unfold allValidLeeGens
        rw [List.map_flatMap]
        have h_rw : (fun u =>
            List.map (fun g => purePsi M v κ g * (leeDiffCoeffInt M g (v', f') : ℚ))
              (List.map (fun f => (u, f)) (allCircleLabelingsFlat M u))) =
            (fun u => (allCircleLabelingsFlat M u).map (fun f =>
              purePsi M v κ (u, f) * (leeDiffCoeffInt M (u, f) (v', f') : ℚ))) := by
          funext u; rw [List.map_map]; rfl
        rw [h_rw]
        rw [h_flatMap_single (allBoolLists M.length) v (allCircleLabelingsFlat M)
          (fun u f => purePsi M v κ (u, f) * (leeDiffCoeffInt M (u, f) (v', f') : ℚ))
          (h_bool_lists M.length).1 hv_mem
          (fun u _ hne f _ => by
            unfold purePsi
            have hbeq : ((u, f).1 == v) = false := beq_false_of_ne hne
            rw [hbeq]; simp)]
        
        have h_sum_comm : ∀ (xs : List (List Bool)) (ys : List ℕ) (fn : List Bool → ℕ → ℚ),
            (xs.map (fun x => (ys.map (fun y => fn x y)).sum)).sum =
              (ys.map (fun y => (xs.map (fun x => fn x y)).sum)).sum := by
          intro xs ys fn
          induction xs with
          | nil =>
              simp only [List.map_nil, List.sum_nil]
              symm; exact h_sum_zero ys _ (fun _ _ => rfl)
          | cons _ _ ih =>
              simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
        have h_expand_f : (allCircleLabelingsFlat M v).map (fun f =>
              purePsi M v κ (v, f) * (leeDiffCoeffInt M (v, f) (v', f') : ℚ)) =
            (allCircleLabelingsFlat M v).map (fun f =>
              ((List.range M.length).map (fun r =>
                purePsi M v κ (v, f) * (leeEdgeCoeffInt M (v, f) (v', f') r : ℚ))).sum) := by
          apply List.map_congr_left
          intro f hf_mem
          have hf_val : isValidLeeGen M (v, f) = true :=
            ((hSM.2.2.2.2.2.2.2.2.2.2.1 v).2 hv_len f).mp hf_mem
          unfold leeDiffCoeffInt
          rw [hf_val, if_pos rfl, Int.cast_list_sum, ← h_rat_sum_mul]
          congr 1; rw [List.map_map]; rfl
        rw [h_expand_f, h_sum_comm]
        congr 1
        apply List.map_congr_left
        intro r hr_mem
        have hr_lt : r < M.length := List.mem_range.mp hr_mem
        simp only [Pi.smul_apply, smul_eq_mul]
        cases hvr : v.getD r false
        · 
          by_cases hvv' : v' = v.set r true
          · subst hvv'
            have h_edge_eq : ∀ f ∈ allCircleLabelingsFlat M v,
                (leeEdgeCoeffInt M (v, f) (v.set r true, f') r : ℚ) =
                  (koszulSignInt v r : ℚ) *
                    (frobStepCoeff M M v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) f f' : ℚ) := by
              intro f _
              unfold leeEdgeCoeffInt
              dsimp only
              rw [hvr]
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold frobStepCoeff
              dsimp only
              have hpair_eq : ∀ u₀ : List Bool, ((v.set r true, f') == (v.set r true, u₀)) = (f' == u₀) := by
                intro u₀
                by_cases hfe : f' = u₀
                · subst hfe; simp
                · have hne_p : (v.set r true, f') ≠ (v.set r true, u₀) := fun h => hfe (Prod.mk.inj h).2
                  rw [beq_false_of_ne hne_p, beq_false_of_ne hfe]
              cases sameCircleFlat M v (4 * r) (4 * r + 2) <;> cases f.getD (4 * r) false <;>
                simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpair_eq] <;>
                split_ifs <;> push_cast <;> ring
            have h_map_r : (allCircleLabelingsFlat M v).map (fun f =>
                  purePsi M v κ (v, f) * (leeEdgeCoeffInt M (v, f) (v.set r true, f') r : ℚ)) =
                (allCircleLabelingsFlat M v).map (fun f =>
                  (koszulSignInt v r : ℚ) *
                    (purePsi M v κ (v, f) *
                      (frobStepCoeff M M v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) f f' : ℚ))) := by
              apply List.map_congr_left
              intro f hf_mem; rw [h_edge_eq f hf_mem]; ring
            rw [h_map_r, h_rat_sum_mul]
            have hfrob := h_frob_psi M M v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) κ
              hSM hSM (hFlipM v hv_len r hr_lt hvr) hvκ
            rw [hfrob.2 f' hvf'_val]
            unfold muEdgeCoeff
            rw [if_pos hr_lt, hvr]
            simp only [Bool.false_or]
            by_cases hκ_ne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true
            · rw [hκ_ne]; simp
            · have hκ_ne_f : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false :=
                Bool.eq_false_iff.mpr hκ_ne
              rw [hκ_ne_f]
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases sameCircleFlat M v (4 * r) (4 * r + 2) <;> simp <;> ring
          · 
            have h_rhs0 : purePsi M (v.set r true) κ (v', f') = 0 := by
              unfold purePsi
              have hbeq : ((v', f').1 == v.set r true) = false := beq_false_of_ne hvv'
              rw [hbeq]; simp
            rw [h_rhs0, mul_zero]
            apply h_sum_zero (allCircleLabelingsFlat M v)
            intro f _
            have he0 : leeEdgeCoeffInt M (v, f) (v', f') r = 0 := by
              unfold leeEdgeCoeffInt
              dsimp only
              rw [hvr]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hp_ne : ∀ u₀ : List Bool, ((v', f') == (v.set r true, u₀)) = false :=
                fun u₀ => beq_false_of_ne (fun h => hvv' (Prod.mk.inj h).1)
              cases sameCircleFlat M v (4 * r) (4 * r + 2) <;> cases f.getD (4 * r) false <;>
                simp [hp_ne]
            rw [he0]; simp
        · 
          have hmu0 : muEdgeCoeff M v κ r = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr_lt, hvr]; simp
          rw [hmu0, zero_mul]
          apply h_sum_zero (allCircleLabelingsFlat M v)
          intro f _
          have he0 : leeEdgeCoeffInt M (v, f) (v', f') r = 0 := by
            unfold leeEdgeCoeffInt; dsimp only; rw [hvr]; simp
          rw [he0]; simp
      · have hcont_f : (allValidLeeGens M).contains (v', f') = false := Bool.eq_false_iff.mpr hcont'
        rw [if_neg hcont']
        symm
        apply h_sum_zero (List.range M.length)
        intro r _
        simp only [Pi.smul_apply, smul_eq_mul]
        unfold purePsi
        rw [hcont_f]; simp

    
    have h_chi_col : ∀ x y : Bool,
        chi false x * chi false y + chi true x * chi true y = if x = y then 2 else 0 := by
      intro x y; cases x <;> cases y <;> norm_num [chi]

    let foldStepD : List Bool → ℕ → List (List Bool) → List (List Bool) :=
      fun v rep acc =>
        let c := circleOfFlat D v rep
        acc.map (fun f => setCircleLabelFlat D.length c false f) ++
        acc.map (fun f => setCircleLabelFlat D.length c true f)

    have h_col_orth : ∀ (v f₀ f : List Bool) (rs : List ℕ),
        rs.Nodup → (∀ r ∈ rs, r ∈ circleRepsFlat D v) →
        let foldLbls := rs.foldr (foldStepD v) [List.replicate (4 * D.length) false]
        let prodF := fun (κ u : List Bool) =>
          (rs.map (fun p => chi (κ.getD p false) (u.getD p false))).prod
        (foldLbls.map (fun κ => prodF κ f₀ * prodF κ f)).sum =
          if (∀ p ∈ rs, f₀.getD p false = f.getD p false) then (2 : ℚ) ^ rs.length else 0 := by
      intro v f₀ f rs
      induction rs with
      | nil => intro _ _; simp
      | cons r₀ tl ih =>
          intro hnod hsub
          rw [List.nodup_cons] at hnod
          rcases hnod with ⟨hr₀_not, htl_nod⟩
          have htl_sub : ∀ r ∈ tl, r ∈ circleRepsFlat D v := fun r hr => hsub r (by simp [hr])
          have h_ih := ih htl_nod htl_sub
          dsimp only at h_ih ⊢
          have hr₀_rep : r₀ ∈ circleRepsFlat D v := hsub r₀ (by simp)
          have hr₀_lt : r₀ < 4 * D.length := (hSpecD.2.2.2.2.2.2.2.2.1 v).2.1 r₀ hr₀_rep
          have hr₀_self : r₀ ∈ circleOfFlat D v r₀ := (hSpecD.2.2.2.2.2.1 v r₀ hr₀_lt).1
          let c₀ := circleOfFlat D v r₀
          have hc₀_r₀ : c₀.contains r₀ = true := List.contains_iff_mem.mpr hr₀_self
          have hc₀_tl : ∀ p ∈ tl, c₀.contains p = false := by
            intro p hp
            have hne : r₀ ≠ p := fun heq => hr₀_not (heq ▸ hp)
            exact (hSpecD.2.2.2.2.2.2.2.2.1 v).2.2.1 r₀ hr₀_rep p (htl_sub p hp) hne
          let L_tl := tl.foldr (foldStepD v) [List.replicate (4 * D.length) false]
          let prodTl := fun (κ u : List Bool) =>
            (tl.map (fun p => chi (κ.getD p false) (u.getD p false))).prod
          have h_prod_cons : ∀ (b : Bool) (κ u : List Bool),
              ((r₀ :: tl).map (fun p =>
                chi ((setCircleLabelFlat D.length c₀ b κ).getD p false) (u.getD p false))).prod =
              chi b (u.getD r₀ false) * prodTl κ u := by
            intro b κ u
            simp only [List.map_cons, List.prod_cons]
            rw [h_setC_getD D.length c₀ b κ r₀ hr₀_lt, hc₀_r₀, if_pos rfl]
            congr 1; congr 1
            apply List.map_congr_left
            intro p hp
            have hp_lt : p < 4 * D.length := (hSpecD.2.2.2.2.2.2.2.2.1 v).2.1 p (htl_sub p hp)
            rw [h_setC_getD D.length c₀ b κ p hp_lt, hc₀_tl p hp, if_neg Bool.false_ne_true]
          simp only [List.foldr_cons, foldStepD, List.map_append, List.sum_append, List.map_map]
          have h_map_b : ∀ b : Bool,
              (L_tl.map ((fun κ =>
                ((r₀ :: tl).map (fun p => chi (κ.getD p false) (f₀.getD p false))).prod *
                ((r₀ :: tl).map (fun p => chi (κ.getD p false) (f.getD p false))).prod) ∘
                (fun κ => setCircleLabelFlat D.length c₀ b κ))).sum =
              (chi b (f₀.getD r₀ false) * chi b (f.getD r₀ false)) *
                (L_tl.map (fun κ => prodTl κ f₀ * prodTl κ f)).sum := by
            intro b
            have h_fn : ((fun κ : List Bool =>
                ((r₀ :: tl).map (fun p => chi (κ.getD p false) (f₀.getD p false))).prod *
                ((r₀ :: tl).map (fun p => chi (κ.getD p false) (f.getD p false))).prod) ∘
                (fun κ => setCircleLabelFlat D.length c₀ b κ)) =
                (fun κ => (chi b (f₀.getD r₀ false) * chi b (f.getD r₀ false)) *
                  (prodTl κ f₀ * prodTl κ f)) := by
              funext κ; simp only [Function.comp_apply, h_prod_cons]; ring
            rw [h_fn]; exact h_rat_sum_mul _ L_tl _
          change (L_tl.map (_ ∘ _)).sum + (L_tl.map (_ ∘ _)).sum = _
          rw [h_map_b false, h_map_b true, ← add_mul, h_chi_col, h_ih]
          by_cases h0 : f₀.getD r₀ false = f.getD r₀ false
          · by_cases hrest : ∀ p ∈ tl, f₀.getD p false = f.getD p false
            · simp only [List.forall_mem_cons, h0, eq_true hrest, and_self, ↓reduceIte, List.length_cons, pow_succ]
              ring
            · simp only [List.forall_mem_cons, h0, eq_false hrest, and_false, ↓reduceIte]; ring
          · simp only [List.forall_mem_cons, h0, false_and, ↓reduceIte]; ring

    
    have h_comm_psi : ∀ v κ : List Bool, isValidLeeGen D (v, κ) = true →
        leeDiff D' (leeSaddleMap D D' pA pB (purePsi D v κ)) =
          leeSaddleMap D D' pA pB (leeDiff D (purePsi D v κ)) := by
      intro v κ hvκ
      have hv_len : v.length = D.length := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v κ).mp hvκ).1
      have hκ_const_D := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v κ).mp hvκ).2.2
      rw [hSad_psi v κ hvκ]
      
      have h_diff_smul : ∀ (M : PlanarDiagram) (c : ℚ) (w : LeeGen → ℚ),
          leeDiff M (c • w) = c • leeDiff M w := by
        intro M c w; simpa using hDiff_lin M w 0 c 0
      have h_sad_smul : ∀ (c : ℚ) (w : LeeGen → ℚ),
          leeSaddleMap D D' pA pB (c • w) = c • leeSaddleMap D D' pA pB w := by
        intro c w; simpa using hSad_lin w 0 c 0
      rw [h_diff_smul]
      rw [hDiff_psi D hSpecD hFlipD v κ hvκ]
      rw [h_lin_sum2D (leeSaddleMap D D' pA pB) hSad_lin hSad_zero]
      by_cases hκ_AB : κ.getD pA false = κ.getD pB false
      · 
        have hvκ' : isValidLeeGen D' (v, κ) = true :=
          (h_frob_psi D D' v v pA pB pA pB κ hSpecD hSpecD' (hSad v hv_len) hvκ).1 hκ_AB
        rw [hDiff_psi D' hSpecD' hFlipD' v κ hvκ', hlen]
        
        have h_smul_sum : ∀ (c : ℚ) (xs : List ℕ) (F : ℕ → LeeGen → ℚ),
            c • (xs.map F).sum = (xs.map (fun r => c • F r)).sum := by
          intro c xs F
          induction xs with
          | nil => simp
          | cons _ _ ih => simp [smul_add, ih]
        rw [h_smul_sum]
        congr 1
        apply List.map_congr_left
        intro r hr_mem
        have hr_lt : r < D.length := List.mem_range.mp hr_mem
        cases hvr : v.getD r false
        · 
          by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
          · 
            have hv1_val_D : isValidLeeGen D (v.set r true, κ) = true :=
              (h_frob_psi D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) κ
                hSpecD hSpecD (hFlipD v hv_len r hr_lt hvr) hvκ).1 hκ_r
            rw [hSad_psi (v.set r true) κ hv1_val_D, smul_smul, smul_smul]
            congr 1
            
            
            
            unfold saddleScalar muEdgeCoeff
            have hκ_AB_bne : (κ.getD pA false != κ.getD pB false) = false := h_bne_eq_false _ _ hκ_AB
            have hκ_r_bne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false := h_bne_eq_false _ _ hκ_r
            have hr_lt' : r < D'.length := by rw [hlen]; exact hr_lt
            rw [hκ_AB_bne, if_pos hr_lt', if_pos hr_lt, hvr, hκ_r_bne]
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            
            
            have hs0 : BinaryCircleSurgery D D' v v pA pB pA pB := hSad v hv_len
            have hs1 : BinaryCircleSurgery D D' (v.set r true) (v.set r true) pA pB pA pB :=
              hSad (v.set r true) (by simp [hv_len])
            have hf0 : BinaryCircleSurgery D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) :=
              hFlipD v hv_len r hr_lt hvr
            have hf1 : BinaryCircleSurgery D' D' v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) :=
              hFlipD' v (by rw [hlen]; exact hv_len) r hr_lt' hvr
            by_cases hc_eq : κ.getD (4 * r) false = κ.getD pA false
            · rw [hc_eq]
              have hk_sad0 : (if sameCircleFlat D v pA pB then
                  (circleRepsFlat D' v).length = (circleRepsFlat D v).length + 1
                else (circleRepsFlat D' v).length + 1 = (circleRepsFlat D v).length) := by
                cases hs_b : sameCircleFlat D v pA pB
                · simp [(hs0.2.2.2.2.2.2.2.2.2.1 hs_b).2.2]
                · simp [(hs0.2.2.2.2.2.2.2.2.2.2 hs_b).2.2.2]
              have hk_sad1 : (if sameCircleFlat D (v.set r true) pA pB then
                  (circleRepsFlat D' (v.set r true)).length = (circleRepsFlat D (v.set r true)).length + 1
                else (circleRepsFlat D' (v.set r true)).length + 1 = (circleRepsFlat D (v.set r true)).length) := by
                cases hs_b : sameCircleFlat D (v.set r true) pA pB
                · simp [(hs1.2.2.2.2.2.2.2.2.2.1 hs_b).2.2]
                · simp [(hs1.2.2.2.2.2.2.2.2.2.2 hs_b).2.2.2]
              have hk_flp0 : (if sameCircleFlat D v (4 * r) (4 * r + 2) then
                  (circleRepsFlat D (v.set r true)).length = (circleRepsFlat D v).length + 1
                else (circleRepsFlat D (v.set r true)).length + 1 = (circleRepsFlat D v).length) := by
                cases hf_b : sameCircleFlat D v (4 * r) (4 * r + 2)
                · simp [(hf0.2.2.2.2.2.2.2.2.2.1 hf_b).2.2]
                · simp [(hf0.2.2.2.2.2.2.2.2.2.2 hf_b).2.2.2]
              have hk_flp1 : (if sameCircleFlat D' v (4 * r) (4 * r + 2) then
                  (circleRepsFlat D' (v.set r true)).length = (circleRepsFlat D' v).length + 1
                else (circleRepsFlat D' (v.set r true)).length + 1 = (circleRepsFlat D' v).length) := by
                cases hf_b : sameCircleFlat D' v (4 * r) (4 * r + 2)
                · simp [(hf1.2.2.2.2.2.2.2.2.2.1 hf_b).2.2]
                · simp [(hf1.2.2.2.2.2.2.2.2.2.2 hf_b).2.2.2]
              cases b1 : sameCircleFlat D v pA pB <;>
                cases b2 : sameCircleFlat D' v (4 * r) (4 * r + 2) <;>
                cases b3 : sameCircleFlat D v (4 * r) (4 * r + 2) <;>
                cases b4 : sameCircleFlat D (v.set r true) pA pB <;>
                simp only [b1, b2, b3, b4, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk_sad0 hk_sad1 hk_flp0 hk_flp1 ⊢
              all_goals
                first
                | (exfalso; omega)
                | ring
            · 
              have h4r_lt : 4 * r < 4 * D.length := by omega
              have h4r_not_pA : 4 * r ∉ circleOfFlat D v pA :=
                fun hin => hc_eq (hκ_const_D pA hpA (4 * r) hin)
              have h4r_not_pB : 4 * r ∉ circleOfFlat D v pB :=
                fun hin => hc_eq ((hκ_const_D pB hpB (4 * r) hin).trans hκ_AB.symm)
              have hpA_not_4r : pA ∉ circleOfFlat D v (4 * r) :=
                fun hin => hc_eq (hκ_const_D (4 * r) h4r_lt pA hin).symm
              have hpA_not_4r2 : pA ∉ circleOfFlat D v (4 * r + 2) :=
                fun hin => hc_eq ((hκ_const_D (4 * r + 2) (by omega) pA hin).trans hκ_r.symm).symm
              have h_same_D' : sameCircleFlat D' v (4 * r) (4 * r + 2) = sameCircleFlat D v (4 * r) (4 * r + 2) := by
                unfold sameCircleFlat
                have hiff : 4 * r + 2 ∈ circleOfFlat D' v (4 * r) ↔ 4 * r + 2 ∈ circleOfFlat D v (4 * r) := by
                  cases hs_b : sameCircleFlat D v pA pB
                  · obtain ⟨hunion, hunt, _⟩ := hs0.2.2.2.2.2.2.2.2.2.1 hs_b
                    exact hunt (4 * r) h4r_lt (fun h => (hunion (4 * r)).mp h |>.elim h4r_not_pA h4r_not_pB) (4 * r + 2)
                  · obtain ⟨_, _, hunt', _⟩ := hs0.2.2.2.2.2.2.2.2.2.2 hs_b
                    exact hunt' (4 * r) h4r_lt h4r_not_pA (4 * r + 2)
                cases h1 : (circleOfFlat D' v (4 * r)).contains (4 * r + 2) <;>
                  cases h2 : (circleOfFlat D v (4 * r)).contains (4 * r + 2)
                · rfl
                · exfalso; exact Bool.eq_false_iff.mp h1 (List.contains_iff_mem.mpr (hiff.mpr (List.contains_iff_mem.mp h2)))
                · exfalso; exact Bool.eq_false_iff.mp h2 (List.contains_iff_mem.mpr (hiff.mp (List.contains_iff_mem.mp h1)))
                · rfl
              have h_same_v1 : sameCircleFlat D (v.set r true) pA pB = sameCircleFlat D v pA pB := by
                unfold sameCircleFlat
                have hiff : pB ∈ circleOfFlat D (v.set r true) pA ↔ pB ∈ circleOfFlat D v pA := by
                  cases hf_b : sameCircleFlat D v (4 * r) (4 * r + 2)
                  · obtain ⟨hunion, hunt, _⟩ := hf0.2.2.2.2.2.2.2.2.2.1 hf_b
                    exact hunt pA hpA (fun h => (hunion pA).mp h |>.elim hpA_not_4r hpA_not_4r2) pB
                  · obtain ⟨_, _, hunt', _⟩ := hf0.2.2.2.2.2.2.2.2.2.2 hf_b
                    exact hunt' pA hpA hpA_not_4r pB
                cases h1 : (circleOfFlat D (v.set r true) pA).contains pB <;>
                  cases h2 : (circleOfFlat D v pA).contains pB
                · rfl
                · exfalso; exact Bool.eq_false_iff.mp h1 (List.contains_iff_mem.mpr (hiff.mpr (List.contains_iff_mem.mp h2)))
                · exfalso; exact Bool.eq_false_iff.mp h2 (List.contains_iff_mem.mpr (hiff.mp (List.contains_iff_mem.mp h1)))
                · rfl
              rw [h_same_D', h_same_v1]
              ring
          · 
            have hκ_r_bne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true := bne_iff_ne.mpr hκ_r
            have hmu_D : muEdgeCoeff D v κ r = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr_lt, hκ_r_bne]; simp
            have hmu_D' : muEdgeCoeff D' v κ r = 0 := by
              unfold muEdgeCoeff; rw [if_pos (by rw [hlen]; exact hr_lt), hκ_r_bne]; simp
            rw [hmu_D, hmu_D']; simp
        · 
          have hmu_D : muEdgeCoeff D v κ r = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr_lt, hvr]; simp
          have hmu_D' : muEdgeCoeff D' v κ r = 0 := by
            unfold muEdgeCoeff; rw [if_pos (by rw [hlen]; exact hr_lt), hvr]; simp
          rw [hmu_D, hmu_D']; simp
      · 
        have hκ_AB_bne : (κ.getD pA false != κ.getD pB false) = true := bne_iff_ne.mpr hκ_AB
        have hs0_zero : saddleScalar D v κ pA pB = 0 := by
          unfold saddleScalar; rw [hκ_AB_bne]; simp
        rw [hs0_zero, zero_smul]
        symm
        funext g'
        rw [h_eval_sum2D]
        apply h_sum_zero (List.range D.length)
        intro r hr_mem
        have hr_lt : r < D.length := List.mem_range.mp hr_mem
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        cases hvr : v.getD r false
        · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
          · have hv1_val : isValidLeeGen D (v.set r true, κ) = true :=
              (h_frob_psi D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1) κ
                hSpecD hSpecD (hFlipD v hv_len r hr_lt hvr) hvκ).1 hκ_r
            rw [hSad_psi (v.set r true) κ hv1_val]
            have hs1_zero : saddleScalar D (v.set r true) κ pA pB = 0 := by
              unfold saddleScalar; rw [hκ_AB_bne]; simp
            rw [hs1_zero]; simp
          · have hmu0 : muEdgeCoeff D v κ r = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr_lt, bne_iff_ne.mpr hκ_r]; simp
            rw [hmu0, zero_mul]
        · have hmu0 : muEdgeCoeff D v κ r = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr_lt, hvr]; simp
          rw [hmu0, zero_mul]

    
    have hSad_comm : ∀ u : LeeGen → ℚ,
        leeDiff D' (leeSaddleMap D D' pA pB u) = leeSaddleMap D D' pA pB (leeDiff D u) := by
      intro u
      let u₀ : LeeGen → ℚ := fun g => if (allValidLeeGens D).contains g then u g else 0
      have h_sad_u₀ : leeSaddleMap D D' pA pB u = leeSaddleMap D D' pA pB u₀ := by
        funext g'
        unfold leeSaddleMap
        split_ifs
        · congr 1; apply List.map_congr_left
          intro g hg; dsimp only [u₀]; rw [List.contains_iff_mem.mpr hg, if_pos rfl]
        · rfl
      have h_diff_u₀ : leeDiff D u = leeDiff D u₀ := by
        funext g'
        unfold leeDiff
        split_ifs
        · congr 1; apply List.map_congr_left
          intro g hg; dsimp only [u₀]; rw [List.contains_iff_mem.mpr hg, if_pos rfl]
        · rfl
      rw [h_sad_u₀, h_diff_u₀]
      
      let coeff : LeeGen → ℚ := fun vk =>
        ((2 : ℚ) ^ (circleRepsFlat D vk.1).length)⁻¹ *
          ((allCircleLabelingsFlat D vk.1).map (fun f₀ =>
            u (vk.1, f₀) * purePsi D vk.1 vk.2 (vk.1, f₀))).sum
      have hu₀_span : u₀ = ((allValidLeeGens D).map (fun vk => coeff vk • purePsi D vk.1 vk.2)).sum := by
        funext ⟨v₀, f⟩
        rw [h_eval_sum2D]
        dsimp only [u₀]
        by_cases hcont : (allValidLeeGens D).contains (v₀, f) = true
        · rw [hcont, if_pos rfl]
          have hvf_val : isValidLeeGen D (v₀, f) = true :=
            (hSpecD.2.2.2.2.2.2.2.2.2.2.2.2 (v₀, f)).mp (List.contains_iff_mem.mp hcont)
          have hv₀_len : v₀.length = D.length := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v₀ f).mp hvf_val).1
          have hv₀_mem : v₀ ∈ allBoolLists D.length := ((h_bool_lists D.length).2 v₀).mpr hv₀_len
          have hf_mem : f ∈ allCircleLabelingsFlat D v₀ :=
            ((hSpecD.2.2.2.2.2.2.2.2.2.2.1 v₀).2 hv₀_len f).mpr hvf_val
          unfold allValidLeeGens
          rw [List.map_flatMap]
          have h_rw : (fun u_v =>
              List.map (fun vk : LeeGen => (coeff vk • purePsi D vk.1 vk.2) (v₀, f))
                (List.map (fun κ => (u_v, κ)) (allCircleLabelingsFlat D u_v))) =
              (fun u_v => (allCircleLabelingsFlat D u_v).map (fun κ =>
                coeff (u_v, κ) * purePsi D u_v κ (v₀, f))) := by
            funext u_v; rw [List.map_map]; rfl
          rw [h_rw]
          rw [h_flatMap_single (allBoolLists D.length) v₀ (allCircleLabelingsFlat D)
            (fun u_v κ => coeff (u_v, κ) * purePsi D u_v κ (v₀, f))
            (h_bool_lists D.length).1 hv₀_mem
            (fun u_v _ hne κ _ => by
              unfold purePsi
              have hbeq : ((v₀, f).1 == u_v) = false := beq_false_of_ne (Ne.symm hne)
              rw [hbeq]; simp)]
          let denom : ℚ := (2 : ℚ) ^ (circleRepsFlat D v₀).length
          have h_denom_ne : denom ≠ 0 := pow_ne_zero _ (by norm_num)
          have h_sum_comm : ∀ (xs ys : List (List Bool)) (fn : List Bool → List Bool → ℚ),
              (xs.map (fun x => (ys.map (fun y => fn x y)).sum)).sum =
                (ys.map (fun y => (xs.map (fun x => fn x y)).sum)).sum := by
            intro xs ys fn
            induction xs with
            | nil =>
                simp only [List.map_nil, List.sum_nil]
                symm; exact h_sum_zero ys _ (fun _ _ => rfl)
            | cons _ _ ih =>
                simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
          have h_expand : ((allCircleLabelingsFlat D v₀).map (fun κ =>
                coeff (v₀, κ) * purePsi D v₀ κ (v₀, f))).sum =
              denom⁻¹ * ((allCircleLabelingsFlat D v₀).map (fun κ =>
                ((allCircleLabelingsFlat D v₀).map (fun f₀ =>
                  u (v₀, f₀) * (purePsi D v₀ κ (v₀, f₀) * purePsi D v₀ κ (v₀, f)))).sum)).sum := by
            rw [← h_rat_sum_mul]
            congr 1; apply List.map_congr_left
            intro κ _
            dsimp only [coeff, denom]
            rw [mul_assoc]
            congr 1
            rw [mul_comm _ (purePsi D v₀ κ (v₀, f)), ← h_rat_sum_mul]
            congr 1; apply List.map_congr_left
            intro f₀ _; ring
          rw [h_expand, h_sum_comm]
          have h_inner : ∀ f₀ ∈ allCircleLabelingsFlat D v₀,
              ((allCircleLabelingsFlat D v₀).map (fun κ =>
                u (v₀, f₀) * (purePsi D v₀ κ (v₀, f₀) * purePsi D v₀ κ (v₀, f)))).sum =
              if f₀ = f then u (v₀, f) * denom else 0 := by
            intro f₀ hf₀_mem
            have hf₀_val : isValidLeeGen D (v₀, f₀) = true :=
              ((hSpecD.2.2.2.2.2.2.2.2.2.2.1 v₀).2 hv₀_len f₀).mp hf₀_mem
            rw [h_rat_sum_mul]
            have h_psi_rw : (allCircleLabelingsFlat D v₀).map (fun κ =>
                  purePsi D v₀ κ (v₀, f₀) * purePsi D v₀ κ (v₀, f)) =
                (allCircleLabelingsFlat D v₀).map (fun κ =>
                  ((circleRepsFlat D v₀).map (fun p => chi (κ.getD p false) (f₀.getD p false))).prod *
                  ((circleRepsFlat D v₀).map (fun p => chi (κ.getD p false) (f.getD p false))).prod) := by
              apply List.map_congr_left
              intro κ _
              rw [h_psi_val D v₀ κ f₀ hSpecD hf₀_val, h_psi_val D v₀ κ f hSpecD hvf_val]
            rw [h_psi_rw]
            have horth := h_col_orth v₀ f₀ f (circleRepsFlat D v₀)
              (hSpecD.2.2.2.2.2.2.2.2.1 v₀).1 (fun _ h => h)
            dsimp only at horth
            change ((allCircleLabelingsFlat D v₀).map _).sum = _ at horth
            rw [horth]
            by_cases heq_f : f₀ = f
            · subst heq_f; simp [denom]
            · have hnot_all : ¬(∀ p ∈ circleRepsFlat D v₀, f₀.getD p false = f.getD p false) := by
                intro hall
                apply heq_f
                have hl₀ := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v₀ f₀).mp hf₀_val).2.1
                have hlf := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v₀ f).mp hvf_val).2.1
                have hc₀ := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v₀ f₀).mp hf₀_val).2.2
                have hcf := ((hSpecD.2.2.2.2.2.2.2.2.2.1 v₀ f).mp hvf_val).2.2
                apply List.ext_getElem (hl₀.trans hlf.symm)
                intro q hq₁ hq₂
                have hq_lt : q < 4 * D.length := by omega
                obtain ⟨r, hr_mem, hrq⟩ := (hSpecD.2.2.2.2.2.2.2.2.1 v₀).2.2.2 q hq_lt
                have hr_lt : r < 4 * D.length := (hSpecD.2.2.2.2.2.2.2.2.1 v₀).2.1 r hr_mem
                have hq_in : q ∈ circleOfFlat D v₀ r := List.contains_iff_mem.mp hrq
                rw [← h_getD_lt f₀ q false hq₁, ← h_getD_lt f q false hq₂,
                  hc₀ r hr_lt q hq_in, hcf r hr_lt q hq_in, hall r hr_mem]
              rw [if_neg hnot_all, if_neg heq_f, mul_zero]
          have h_map_f₀ : (allCircleLabelingsFlat D v₀).map (fun f₀ =>
                ((allCircleLabelingsFlat D v₀).map (fun κ =>
                  u (v₀, f₀) * (purePsi D v₀ κ (v₀, f₀) * purePsi D v₀ κ (v₀, f)))).sum) =
              (allCircleLabelingsFlat D v₀).map (fun f₀ =>
                if f₀ = f then u (v₀, f) * denom else 0) := by
            apply List.map_congr_left
            intro f₀ hf₀_mem; exact h_inner f₀ hf₀_mem
          rw [h_map_f₀]
          rw [h_sum_single (allCircleLabelingsFlat D v₀) f
            (fun f₀ => if f₀ = f then u (v₀, f) * denom else 0)
            (hSpecD.2.2.2.2.2.2.2.2.2.2.1 v₀).1 hf_mem (fun _ _ hne => by simp [hne])]
          simp only [↓reduceIte]
          rw [mul_comm (u (v₀, f)) denom, ← mul_assoc, inv_mul_cancel₀ h_denom_ne, one_mul]
        · have hcont_f : (allValidLeeGens D).contains (v₀, f) = false := Bool.eq_false_iff.mpr hcont
          rw [hcont_f, if_neg Bool.false_ne_true]
          symm
          apply h_sum_zero (allValidLeeGens D)
          intro vk _
          simp only [Pi.smul_apply, smul_eq_mul]
          unfold purePsi
          rw [hcont_f]; simp

      rw [hu₀_span]
      rw [h_lin_sum2D (leeSaddleMap D D' pA pB) hSad_lin hSad_zero,
          h_lin_sum2D (leeDiff D') (hDiff_lin D') (hDiff_zero D'),
          h_lin_sum2D (leeDiff D) (hDiff_lin D) (hDiff_zero D),
          h_lin_sum2D (leeSaddleMap D D' pA pB) hSad_lin hSad_zero]
      congr 1; apply List.map_congr_left
      intro ⟨v, κ⟩ hvk_mem
      have hvk_val : isValidLeeGen D (v, κ) = true :=
        (hSpecD.2.2.2.2.2.2.2.2.2.2.2.2 (v, κ)).mp hvk_mem
      rw [h_comm_psi v κ hvk_val]

    exact ⟨hSad_lin, hSad_chain, hSad_comm, hSad_qgr, hSad_psi⟩

  have h_stage4 : ∀ (M₁ M₂ : CheckerboardLink) (pA pB : ℕ),
      IsValidCheckerboardLink M₁ →
      pA < 4 * M₁.crossings.length →
      pB < 4 * M₁.crossings.length →
      refPortIn M₁.crossings pA = false →
      refPortIn M₁.crossings pB = false →
      M₁.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
        M₁.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false →
      M₂ = applyMorseSaddle M₁ pA pB →
      M₂.crossings.length = M₁.crossings.length →
      (∀ p : ℕ, refPortIn M₂.crossings p = refPortIn M₁.crossings p) →
      DiagramCircleSpec M₁.crossings →
      LeeSaddleMapProps M₁.crossings M₂.crossings pA pB →
      HasStepLeePropagation M₁ M₂ (-1) := by
    clear L L' dchi hL hL' hMorse h_stage1 h_stage2 h_stage3
    intro L L' pA pB hL hpA hpB hOutA hOutB hCol hSad hLen hRef hSpecL hMap
    have h_getD_lt : ∀ {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length),
        l.getD i d = l[i]'hi := by
      intro α l i d hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl

    have h_getD_ge : ∀ {α : Type} (l : List α) (i : ℕ) (d : α),
        l.length ≤ i → l.getD i d = d := by
      intro α l i d hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl

    have h_getD_append_left : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
      intro α l₁ l₂ i d hi
      rw [h_getD_lt (l₁ ++ l₂) i d (by simp; omega), h_getD_lt l₁ i d hi,
        List.getElem_append_left hi]

    have h_getD_append_right : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α),
        l₁.length ≤ i → (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
      intro α l₁ l₂ i d hge
      by_cases hi : i < (l₁ ++ l₂).length
      · have hi₂ : i - l₁.length < l₂.length := by simp at hi; omega
        rw [h_getD_lt (l₁ ++ l₂) i d hi, h_getD_lt l₂ (i - l₁.length) d hi₂,
          List.getElem_append_right hge]
      · have hi₂ : l₂.length ≤ i - l₁.length := by simp at hi; omega
        rw [h_getD_ge (l₁ ++ l₂) i d (by omega), h_getD_ge l₂ (i - l₁.length) d hi₂]

    have h_getD_take : ∀ {α : Type} (l : List α) (k i : ℕ) (d : α),
        i < k → (l.take k).getD i d = l.getD i d := by
      intro α l k i d hik
      by_cases hi : i < l.length
      · have hit : i < (l.take k).length := by simp [hi, hik]
        rw [h_getD_lt (l.take k) i d hit, h_getD_lt l i d hi, List.getElem_take]
      · rw [h_getD_ge (l.take k) i d (by simp; omega), h_getD_ge l i d (by omega)]

    have h_getD_drop : ∀ {α : Type} (l : List α) (k i : ℕ) (d : α),
        (l.drop k).getD i d = l.getD (k + i) d := by
      intro α l k i d
      by_cases hi : k + i < l.length
      · have hid : i < (l.drop k).length := by simp; omega
        rw [h_getD_lt (l.drop k) i d hid, h_getD_lt l (k + i) d hi, List.getElem_drop]
      · rw [h_getD_ge (l.drop k) i d (by simp; omega), h_getD_ge l (k + i) d (by omega)]

    have h_bool_lists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero => refine ⟨by simp [allBoolLists], fun bs => by simp [allBoolLists, List.length_eq_zero_iff]⟩
      | succ k ih =>
          unfold allBoolLists
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih.1,
                    List.Nodup.map (fun _ _ h => by injection h) ih.1, ?_⟩
            intro a ha b hb heq
            rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
            cases heq
          · intro bs
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [(ih.2 tl).mp htl]
            · intro hlen₀
              cases bs with
              | nil => simp at hlen₀
              | cons b tl =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen₀
                  have htl := (ih.2 tl).mpr hlen₀
                  cases b
                  · exact Or.inl ⟨tl, htl, rfl⟩
                  · exact Or.inr ⟨tl, htl, rfl⟩

    have h_sum_zero : ∀ {α : Type} (xs : List α) (fn : α → ℚ),
        (∀ x ∈ xs, fn x = 0) → (xs.map fn).sum = 0 := by
      intro α xs fn hzero
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
          exact ih (fun x hx => hzero x (by simp [hx]))

    have h_sum_single : ∀ {α : Type} (xs : List α) (x₀ : α) (fn : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → fn x = 0) →
        (xs.map fn).sum = fn x₀ := by
      intro α xs x₀ fn hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : x₀ = hd
          · subst heq
            rw [h_sum_zero tl fn (fun x hx => hzero x (by simp [hx]) (fun h => hhd_not (h ▸ hx))),
              add_zero]
          · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
            rw [hzero hd (by simp) (Ne.symm heq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_link_gens_cont : ∀ (M : CheckerboardLink) (g : LinkLeeGen),
        (allValidLinkLeeGens M).contains g = true ↔
          (allValidLeeGens M.crossings).contains (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree := by
      intro M ⟨v, fp, ff⟩
      rw [List.contains_iff_mem, List.contains_iff_mem]
      unfold allValidLinkLeeGens
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨v', fp'⟩, hg₀, ff', hff', rfl, rfl, rfl⟩
        exact ⟨hg₀, ((h_bool_lists M.numFree).2 ff').mp hff'⟩
      · rintro ⟨hg₀, hff⟩
        exact ⟨(v, fp), hg₀, ff, ((h_bool_lists M.numFree).2 ff).mpr hff, rfl, rfl, rfl⟩

    have h_link_diff_slice : ∀ (M : CheckerboardLink) (w : LinkLeeGen → ℚ) (g' : LinkLeeGen),
        linkLeeDiff M w g' =
          if (allValidLinkLeeGens M).contains g' then
            leeDiff M.crossings (fun g₀ => w (g₀.1, g₀.2, g'.2.2)) (g'.1, g'.2.1)
          else 0 := by
      intro M w ⟨v', fp', ff'⟩
      unfold linkLeeDiff
      split_ifs with hcont
      · obtain ⟨hg₀_cont, hff'_len⟩ := (h_link_gens_cont M (v', fp', ff')).mp hcont
        have hff'_mem : ff' ∈ allBoolLists M.numFree := ((h_bool_lists M.numFree).2 ff').mpr hff'_len
        unfold leeDiff
        rw [hg₀_cont, if_pos rfl]
        unfold allValidLinkLeeGens
        rw [List.map_flatMap]
        have h_flat_sum : ∀ {α : Type} (xs : List α) (F : α → List ℚ),
            (xs.flatMap F).sum = (xs.map (fun x => (F x).sum)).sum := by
          intro α xs F
          induction xs with
          | nil => rfl
          | cons _ _ ih => simp [List.sum_append, ih]
        rw [h_flat_sum]
        congr 1; apply List.map_congr_left
        intro g₀ _
        rw [List.map_map]
        change ((allBoolLists M.numFree).map (fun ff =>
          w (g₀.1, g₀.2, ff) * (linkLeeDiffCoeffInt M (g₀.1, g₀.2, ff) (v', fp', ff') : ℚ))).sum = _
        rw [h_sum_single (allBoolLists M.numFree) ff'
          (fun ff => w (g₀.1, g₀.2, ff) * (linkLeeDiffCoeffInt M (g₀.1, g₀.2, ff) (v', fp', ff') : ℚ))
          (h_bool_lists M.numFree).1 hff'_mem
          (fun ff _ hne => by
            unfold linkLeeDiffCoeffInt
            rw [beq_false_of_ne hne]; simp)]
        unfold linkLeeDiffCoeffInt; simp
      · rfl

    have h_lin_sum : ∀ {α : Type} (Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)),
        (∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂) →
        Φ 0 = 0 →
        ∀ (xs : List α) (c : α → ℚ) (u : α → LinkLeeGen → ℚ),
          Φ ((xs.map (fun x => c x • u x)).sum) = (xs.map (fun x => c x • Φ (u x))).sum := by
      intro α Φ hlin h0 xs c u
      induction xs with
      | nil => simpa using h0
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hstep := hlin (u hd) ((tl.map (fun x => c x • u x)).sum) (c hd) 1
          simp only [one_smul] at hstep
          rw [hstep, ih]

    have h_diff_zero : ∀ M : CheckerboardLink, linkLeeDiff M 0 = 0 := by
      intro M; funext g'; rw [h_link_diff_slice]
      split_ifs
      · unfold leeDiff; split_ifs; exact h_sum_zero _ _ (fun _ _ => by simp); rfl
      · rfl

    have h_chain_zero : ∀ (M : CheckerboardLink) (i : ℤ), IsLinkLeeChain M i 0 := by
      intro M i g hne; exact False.elim (hne rfl)

    
    have hL'_nf : L'.numFree = L.numFree := by
      rw [hSad]; unfold applyMorseSaddle; dsimp only; split_ifs <;> rfl
    have hL'_cc : L'.cornerColor = L.cornerColor := by
      rw [hSad]; unfold applyMorseSaddle; dsimp only; split_ifs <;> rfl
    have hL'_frc : L'.freeRightColor = L.freeRightColor := by
      rw [hSad]; unfold applyMorseSaddle; dsimp only; split_ifs <;> rfl

    rcases hMap with ⟨hMap_lin, hMap_ch, hMap_diff, hMap_qgr, hMap_psi⟩
    have hMap_zero : leeSaddleMap L.crossings L'.crossings pA pB 0 = 0 := by
      simpa using hMap_lin 0 0 0 0
    have hMap_smul : ∀ (c : ℚ) (u : LeeGen → ℚ),
        leeSaddleMap L.crossings L'.crossings pA pB (c • u) =
          c • leeSaddleMap L.crossings L'.crossings pA pB u := by
      intro c u; simpa using hMap_lin u 0 c 0

    let Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ) := phiSaddle L L' pA pB

    have hΦ_lin : ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
      intro g₁ g₂ a b
      funext ⟨v', fp', ff'⟩
      dsimp only [Φ, phiSaddle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have h := congrFun (hMap_lin (fun g₀ => g₁ (g₀.1, g₀.2, ff')) (fun g₀ => g₂ (g₀.1, g₀.2, ff')) a b) (v', fp')
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        exact h
      · ring

    have hΦ_zero : Φ 0 = 0 := by
      funext ⟨v', fp', ff'⟩
      dsimp only [Φ, phiSaddle, Pi.zero_apply]
      split_ifs
      · exact congrFun hMap_zero (v', fp')
      · rfl

    refine ⟨Φ, hΦ_lin, ?_, ?_, ?_, ?_⟩
    · 
      intro i z hz ⟨v', fp', ff'⟩ hne
      dsimp only [Φ, phiSaddle] at hne
      by_cases hff_c : (allBoolLists L'.numFree).contains ff' = true
      · rw [if_pos hff_c] at hne
        have hff_len : ff'.length = L'.numFree :=
          ((h_bool_lists L'.numFree).2 ff').mp (List.contains_iff_mem.mp hff_c)
        have hslice_ch : IsLeeChain L.crossings i (fun g₀ => z (g₀.1, g₀.2, ff')) := by
          intro ⟨v, fp⟩ hzne
          obtain ⟨hc, hgr⟩ := hz (v, fp, ff') hzne
          exact ⟨((h_link_gens_cont L (v, fp, ff')).mp hc).1, hgr⟩
        obtain ⟨hc', hgr'⟩ := hMap_ch i _ hslice_ch (v', fp') hne
        exact ⟨(h_link_gens_cont L' (v', fp', ff')).mpr ⟨hc', hff_len⟩, hgr'⟩
      · rw [if_neg hff_c] at hne; exact False.elim (hne rfl)
    · 
      intro z
      funext ⟨v', fp', ff'⟩
      rw [h_link_diff_slice]
      dsimp only [Φ, phiSaddle]
      by_cases hff_c : (allBoolLists L'.numFree).contains ff' = true
      · rw [if_pos hff_c]
        have hff_len : ff'.length = L'.numFree :=
          ((h_bool_lists L'.numFree).2 ff').mp (List.contains_iff_mem.mp hff_c)
        have hff_len_L : ff'.length = L.numFree := hff_len.trans hL'_nf
        by_cases hg₀'_c : (allValidLeeGens L'.crossings).contains (v', fp') = true
        · have hcont' : (allValidLinkLeeGens L').contains (v', fp', ff') = true :=
            (h_link_gens_cont L' (v', fp', ff')).mpr ⟨hg₀'_c, hff_len⟩
          rw [if_pos hcont']
          have h_lhs : leeDiff L'.crossings
              (fun g₀ => if (allBoolLists L'.numFree).contains ff' then
                leeSaddleMap L.crossings L'.crossings pA pB (fun h₀ => z (h₀.1, h₀.2, ff')) g₀ else 0)
              (v', fp') =
              leeDiff L'.crossings
                (leeSaddleMap L.crossings L'.crossings pA pB (fun h₀ => z (h₀.1, h₀.2, ff'))) (v', fp') := by
            have hfn : (fun g₀ : LeeGen => if (allBoolLists L'.numFree).contains ff' then
                leeSaddleMap L.crossings L'.crossings pA pB (fun h₀ => z (h₀.1, h₀.2, ff')) g₀ else 0) =
                leeSaddleMap L.crossings L'.crossings pA pB (fun h₀ => z (h₀.1, h₀.2, ff')) := by
              funext g₀; exact if_pos hff_c
            rw [hfn]
          have h_rhs : leeSaddleMap L.crossings L'.crossings pA pB
              (fun g₀ => linkLeeDiff L z (g₀.1, g₀.2, ff')) (v', fp') =
              leeSaddleMap L.crossings L'.crossings pA pB
                (leeDiff L.crossings (fun h₀ => z (h₀.1, h₀.2, ff'))) (v', fp') := by
            unfold leeSaddleMap
            rw [if_pos hg₀'_c, if_pos hg₀'_c]
            congr 1; apply List.map_congr_left
            intro g₀ hg₀_mem
            dsimp only
            have hcont_L : (allValidLinkLeeGens L).contains (g₀.1, g₀.2, ff') = true :=
              (h_link_gens_cont L (g₀.1, g₀.2, ff')).mpr ⟨List.contains_iff_mem.mpr hg₀_mem, hff_len_L⟩
            rw [h_link_diff_slice L z (g₀.1, g₀.2, ff'), if_pos hcont_L]
          rw [h_lhs, h_rhs]
          exact congrFun (hMap_diff (fun h₀ => z (h₀.1, h₀.2, ff'))) (v', fp')
        · have hcont_n : ¬((allValidLinkLeeGens L').contains (v', fp', ff') = true) := by
            intro hc
            exact hg₀'_c ((h_link_gens_cont L' (v', fp', ff')).mp hc).1
          rw [if_neg hcont_n]
          unfold leeSaddleMap
          rw [if_neg hg₀'_c]
      · have hcont_n : ¬((allValidLinkLeeGens L').contains (v', fp', ff') = true) := by
          intro hc
          have hlen_ff := ((h_link_gens_cont L' (v', fp', ff')).mp hc).2
          have hmem_ff := ((h_bool_lists L'.numFree).2 ff').mpr hlen_ff
          exact hff_c (List.contains_iff_mem.mpr hmem_ff)
        rw [if_neg hcont_n, if_neg hff_c]
    · 
      intro q₀ z _ hq ⟨v', fp', ff'⟩ hne
      dsimp only [Φ, phiSaddle] at hne
      by_cases hff_c : (allBoolLists L'.numFree).contains ff' = true
      · rw [if_pos hff_c] at hne
        let f_sum : ℤ := (ff'.map (fun b => if b then (1 : ℤ) else -1)).sum
        have hq_slice : ∀ g₀ : LeeGen, z (g₀.1, g₀.2, ff') ≠ 0 →
            q₀ - f_sum ≤ leeQuantumGrading L.crossings g₀ := by
          intro ⟨v, fp⟩ hzne
          have hqb := hq (v, fp, ff') hzne
          unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading at hqb
          unfold leeQuantumGrading
          dsimp only [f_sum] at hqb ⊢
          omega
        have hshift := hMap_qgr (q₀ - f_sum) (fun g₀ => z (g₀.1, g₀.2, ff')) hq_slice (v', fp') hne
        unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading
        unfold leeQuantumGrading at hshift
        dsimp only [f_sum] at hshift ⊢
        omega
      · rw [if_neg hff_c] at hne; exact False.elim (hne rfl)
    · 
      intro rootPos coeffs hcoeffs
      let n := L.crossings.length
      have hn : 1 ≤ n := by dsimp only [n]; omega
      rcases hL with ⟨hL_wf_or, hlen_cc, hlen_frc, hlen_psc, hlen_fsc,
        hCB1, hCB2, hPSC_arc, hPSC_opp, hub_psc, hub_fsc, _⟩
      have hRefAlt : ∀ p < 4 * n, refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p := by
        rcases hL_wf_or with ⟨hn0, _⟩ | ⟨_, halt⟩
        · exfalso; dsimp only [n] at hn; omega
        · exact halt
      have h_prev_cb : ∀ p < 4 * n,
          L.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false = !L.cornerColor.getD p false := by
        intro p hp
        let j3 := (p % 4 + 3) % 4
        have hstep := hCB1 (p / 4) (by omega) j3 (by omega)
        have hmod : 4 * (p / 4) + (j3 + 1) % 4 = p := by dsimp only [j3]; omega
        rw [hmod] at hstep
        rw [hstep, Bool.not_not]
      have h_arc_cb : ∀ p < 4 * n,
          L.cornerColor.getD (sigmaArcFlat L.crossings p) false = !L.cornerColor.getD p false := by
        intro p hp
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        have h2 := hCB2 (p / 4) (by omega) (p % 4) (by omega)
        rw [hp_eq] at h2
        exact h2.trans (h_prev_cb p hp)
      have h_cb_r : ∀ r < n,
          L.cornerColor.getD (4 * r + 1) false = !L.cornerColor.getD (4 * r) false ∧
          L.cornerColor.getD (4 * r + 2) false = L.cornerColor.getD (4 * r) false ∧
          L.cornerColor.getD (4 * r + 3) false = !L.cornerColor.getD (4 * r) false := by
        intro r hr
        have h0 := hCB1 r hr 0 (by omega)
        have h1 := hCB1 r hr 1 (by omega)
        have h2 := hCB1 r hr 2 (by omega)
        simp only [Nat.reduceAdd, Nat.reduceMod, add_zero] at h0 h1 h2
        exact ⟨h0, by rw [h1, h0, Bool.not_not], by rw [h2, h1, h0, Bool.not_not]⟩

      
      have h_prc_beq : ∀ (o : List Bool × List Bool) (p : ℕ), p < 4 * n →
          portRightCol L o p = (o.1.getD p false == L.cornerColor.getD p false) := by
        intro o p hp
        unfold portRightCol
        rw [h_prev_cb p hp]
        cases o.1.getD p false <;> cases L.cornerColor.getD p false <;> rfl

      
      let mkKappa : (List Bool × List Bool) → List Bool := fun o =>
        (List.range (4 * n)).map (portRightCol L o)
      have h_kappa_getD : ∀ (o : List Bool × List Bool) (p : ℕ), p < 4 * n →
          (mkKappa o).getD p false = portRightCol L o p := by
        intro o p hp
        dsimp only [mkKappa]
        rw [h_getD_lt _ p false (by simp; exact hp)]
        simp

      have h_perm_kappa_valid : ∀ σ : List Bool,
          let o := permissibleOri L rootPos σ
          isValidLeeGen L.crossings (oriRes L o, mkKappa o) = true := by
        intro σ o
        have ho1_get : ∀ p < 4 * n,
            o.1.getD p false = (refPortIn L.crossings p == (rootPos :: σ).getD (L.portSurfComp.getD p 0) false) := by
          intro p hp
          dsimp only [o, permissibleOri]
          rw [h_getD_lt _ p false (by simp; exact hp)]
          simp
        have ho1_arc : ∀ p < 4 * n,
            o.1.getD (sigmaArcFlat L.crossings p) false = !o.1.getD p false := by
          intro p hp
          have hsig_lt : sigmaArcFlat L.crossings p < 4 * n := (hSpecL.2.2.1 p hp).1
          rw [ho1_get _ hsig_lt, ho1_get p hp, hRefAlt p hp, hPSC_arc p hp]
          cases refPortIn L.crossings p <;> cases (rootPos :: σ).getD (L.portSurfComp.getD p 0) false <;> rfl
        have href_opp : ∀ r < n, ∀ j < 4,
            refPortIn L.crossings (4 * r + (j + 2) % 4) = !refPortIn L.crossings (4 * r + j) := by
          intro r hr j hj
          unfold refPortIn
          dsimp only
          have hd1 : (4 * r + (j + 2) % 4) / 4 = r := by omega
          have hm1 : (4 * r + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
          have hd2 : (4 * r + j) / 4 = r := by omega
          have hm2 : (4 * r + j) % 4 = j := by omega
          rw [dif_pos (by rw [hd1]; exact hr), dif_pos (by rw [hd2]; exact hr)]
          have hcr_eq : L.crossings[(4 * r + (j + 2) % 4) / 4]'(by rw [hd1]; exact hr) =
              L.crossings[(4 * r + j) / 4]'(by rw [hd2]; exact hr) := by congr 1; omega
          rw [hcr_eq, hm1, hm2]
          have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj4 with rfl | rfl | rfl | rfl <;>
            cases crossingIsPos (L.crossings[(4 * r + _) / 4]'_) <;> rfl
        have ho1_opp : ∀ r < n,
            o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false ∧
            o.1.getD (4 * r + 3) false = !o.1.getD (4 * r + 1) false := by
          intro r hr
          have h0 := href_opp r hr 0 (by omega)
          have h1 := href_opp r hr 1 (by omega)
          have hs0 := hPSC_opp r hr 0 (by omega)
          have hs1 := hPSC_opp r hr 1 (by omega)
          simp only [Nat.reduceAdd, Nat.reduceMod, add_zero] at h0 h1 hs0 hs1
          refine ⟨?_, ?_⟩
          · rw [ho1_get (4 * r + 2) (by omega), ho1_get (4 * r) (by omega), h0, hs0]
            cases refPortIn L.crossings (4 * r) <;>
              cases (rootPos :: σ).getD (L.portSurfComp.getD (4 * r) 0) false <;> rfl
          · rw [ho1_get (4 * r + 3) (by omega), ho1_get (4 * r + 1) (by omega), h1, hs1]
            cases refPortIn L.crossings (4 * r + 1) <;>
              cases (rootPos :: σ).getD (L.portSurfComp.getD (4 * r + 1) 0) false <;> rfl
        unfold isValidLeeGen
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨by simp [oriRes], by simp [mkKappa, n]⟩, ?_⟩
        intro p hp
        have hp_lt : p < 4 * n := hp
        have hsig_lt : sigmaArcFlat L.crossings p < 4 * n := (hSpecL.2.2.1 p hp_lt).1
        have hres_lt : sigmaResFlat (oriRes L o) p < 4 * n := (hSpecL.2.2.2.2.1 (oriRes L o) p hp_lt).1
        refine ⟨?_, ?_⟩
        · rw [h_kappa_getD o _ hsig_lt, h_kappa_getD o p hp_lt,
            h_prc_beq o _ hsig_lt, h_prc_beq o p hp_lt,
            ho1_arc p hp_lt, h_arc_cb p hp_lt]
          cases o.1.getD p false <;> cases L.cornerColor.getD p false <;> rfl
        · rw [h_kappa_getD o _ hres_lt, h_kappa_getD o p hp_lt,
            h_prc_beq o _ hres_lt, h_prc_beq o p hp_lt]
          let r := p / 4
          have hr : r < n := by dsimp only [r]; omega
          obtain ⟨hc1, hc2, hc3⟩ := h_cb_r r hr
          obtain ⟨ho2, ho3⟩ := ho1_opp r hr
          have hori_r : (oriRes L o).getD r false = (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) := by
            unfold oriRes
            rw [h_getD_lt _ r false (by simp; exact hr)]
            simp [r]
          unfold sigmaResFlat
          dsimp only
          change _ = (o.1.getD p false == L.cornerColor.getD p false)
          rw [show p / 4 = r from rfl, hori_r]
          have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
          have hp_eq : p = 4 * r + p % 4 := by dsimp only [r]; omega
          have h_beq_eval :
              (false == false) = true ∧ (false == true) = false ∧
              (true == false) = false ∧ (true == true) = true := ⟨rfl, rfl, rfl, rfl⟩
          rcases hj with hj | hj | hj | hj
          all_goals
            rw [hj] at hp_eq ⊢
            conv_rhs => rw [hp_eq]
            simp only [add_zero]
            cases hb0 : o.1.getD (4 * r) false <;> cases hb1 : o.1.getD (4 * r + 1) false
            all_goals
              simp only [h_beq_eval.1, h_beq_eval.2.1, h_beq_eval.2.2.1, h_beq_eval.2.2.2,
                Bool.false_eq_true, ↓reduceIte, add_zero, ho2, ho3, hc1, hc2, hc3, hb0, hb1]
              cases L.cornerColor.getD (4 * r) false <;> rfl

      
      have h_cocycle_slice : ∀ (M : CheckerboardLink) (o : List Bool × List Bool) (v fp ff : List Bool),
          canonicalCocycle M o (v, fp, ff) =
            if (allBoolLists M.numFree).contains ff then
              (((List.range M.numFree).map (fun u =>
                if (!freeRightCol M o u) && ff.getD u false then (-1 : ℚ) else 1)).prod) *
                purePsi M.crossings (oriRes M o)
                  ((List.range (4 * M.crossings.length)).map (portRightCol M o)) (v, fp)
            else 0 := by
        intro M o v fp ff
        unfold canonicalCocycle purePsi
        by_cases hff_c : (allBoolLists M.numFree).contains ff = true
        · rw [if_pos hff_c]
          have hff_len : ff.length = M.numFree :=
            ((h_bool_lists M.numFree).2 ff).mp (List.contains_iff_mem.mp hff_c)
          have hcont_eq : (allValidLinkLeeGens M).contains (v, fp, ff) =
              (allValidLeeGens M.crossings).contains (v, fp) := by
            cases h1 : (allValidLinkLeeGens M).contains (v, fp, ff) <;>
              cases h2 : (allValidLeeGens M.crossings).contains (v, fp)
            · rfl
            · exfalso
              have hc := (h_link_gens_cont M (v, fp, ff)).mpr ⟨h2, hff_len⟩
              rw [h1] at hc; cases hc
            · exfalso
              have hc := ((h_link_gens_cont M (v, fp, ff)).mp h1).1
              rw [h2] at hc; cases hc
            · rfl
          dsimp only
          rw [hcont_eq]
          by_cases hcond : ((allValidLeeGens M.crossings).contains (v, fp) && (v == oriRes M o)) = true
          · rw [if_pos hcond, if_pos hcond]
            have hv_eq : v = oriRes M o := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
            subst hv_eq
            rw [mul_comm]
            congr 1; congr 1
            apply List.map_congr_left
            intro p hp_rep
            unfold circleRepsFlat at hp_rep
            have hp_lt : p < 4 * M.crossings.length := List.mem_range.mp (List.mem_filter.mp hp_rep).1
            rw [h_getD_lt ((List.range (4 * M.crossings.length)).map (portRightCol M o)) p false (by simp [hp_lt])]
            simp
          · rw [if_neg hcond, if_neg hcond, mul_zero]
        · have hcont_n : ¬((allValidLinkLeeGens M).contains (v, fp, ff) = true) := by
            intro hc
            have hlen0 := ((h_link_gens_cont M (v, fp, ff)).mp hc).2
            exact hff_c (List.contains_iff_mem.mpr (((h_bool_lists M.numFree).2 ff).mpr hlen0))
          have hcond_n : ¬(((allValidLinkLeeGens M).contains (v, fp, ff) && (v == oriRes M o)) = true) := by
            intro h; exact hcont_n (Bool.and_eq_true_iff.mp h).1
          rw [if_neg hff_c, if_neg hcond_n]

      
      let muSigma : List Bool → ℚ := fun σ =>
        let o := permissibleOri L rootPos σ
        saddleScalar L.crossings (oriRes L o) (mkKappa o) pA pB

      have hΦ_on_cocycle : ∀ σ : List Bool,
          let o := permissibleOri L rootPos σ
          Φ (canonicalCocycle L o) = muSigma σ • canonicalCocycle L' o := by
        intro σ o
        have hvκ_val : isValidLeeGen L.crossings (oriRes L o, mkKappa o) = true :=
          h_perm_kappa_valid σ
        have hori_eq : oriRes L' o = oriRes L o := by unfold oriRes; rw [hLen]
        have hprc_eq : portRightCol L' o = portRightCol L o := by
          funext p; unfold portRightCol; rw [hL'_cc]
        have hfrc_eq : freeRightCol L' o = freeRightCol L o := by
          funext u; unfold freeRightCol; rw [hL'_frc]
        have hkappa_eq : (List.range (4 * L'.crossings.length)).map (portRightCol L' o) = mkKappa o := by
          rw [hLen, hprc_eq]
        funext ⟨v', fp', ff'⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h_cocycle_slice L' o v' fp' ff', hkappa_eq, hori_eq, hfrc_eq, hL'_nf]
        dsimp only [Φ, phiSaddle]
        rw [hL'_nf]
        by_cases hff_c : (allBoolLists L.numFree).contains ff' = true
        · rw [if_pos hff_c, if_pos hff_c]
          let fProd_val : ℚ := ((List.range L.numFree).map (fun u =>
            if (!freeRightCol L o u) && ff'.getD u false then (-1 : ℚ) else 1)).prod
          have h_fn_eq : (fun g₀ : LeeGen => canonicalCocycle L o (g₀.1, g₀.2, ff')) =
              fProd_val • purePsi L.crossings (oriRes L o) (mkKappa o) := by
            funext ⟨v, fp⟩
            rw [h_cocycle_slice L o v fp ff', if_pos hff_c]
            rfl
          rw [h_fn_eq, hMap_smul, hMap_psi (oriRes L o) (mkKappa o) hvκ_val]
          simp only [Pi.smul_apply, smul_eq_mul]
          dsimp only [muSigma, o, fProd_val]
          ring
        · rw [if_neg hff_c, if_neg hff_c, mul_zero]

      
      let α₁ := L.portSurfComp.getD pA 0
      let α₂ := L.portSurfComp.getD pB 0
      have hcb_AB : L.cornerColor.getD pA false = L.cornerColor.getD pB false := by
        have h1 := h_prev_cb pA hpA
        have h2 := h_prev_cb pB hpB
        have heq_not : (!L.cornerColor.getD pA false) = (!L.cornerColor.getD pB false) :=
          h1.symm.trans (hCol.trans h2)
        exact Bool.not_inj heq_not

      have h_kappa_AB_iff : ∀ σ : List Bool,
          let o := permissibleOri L rootPos σ
          ((mkKappa o).getD pA false == (mkKappa o).getD pB false) =
            ((rootPos :: σ).getD α₁ false == (rootPos :: σ).getD α₂ false) := by
        intro σ o
        rw [h_kappa_getD o pA hpA, h_kappa_getD o pB hpB,
          h_prc_beq o pA hpA, h_prc_beq o pB hpB]
        have hoA : o.1.getD pA false = (false == (rootPos :: σ).getD α₁ false) := by
          dsimp only [o, permissibleOri]
          rw [h_getD_lt _ pA false (by simp; exact hpA)]
          simp [hOutA, α₁]
        have hoB : o.1.getD pB false = (false == (rootPos :: σ).getD α₂ false) := by
          dsimp only [o, permissibleOri]
          rw [h_getD_lt _ pB false (by simp; exact hpB)]
          simp [hOutB, α₂]
        rw [hoA, hoB, hcb_AB]
        cases (rootPos :: σ).getD α₁ false <;> cases (rootPos :: σ).getD α₂ false <;>
          cases L.cornerColor.getD pB false <;> rfl

      have h_bne_not_beq : ∀ x y : Bool, (x != y) = !(x == y) := by decide

      have h_mu_nonzero : ∀ σ : List Bool,
          (rootPos :: σ).getD α₁ false = (rootPos :: σ).getD α₂ false →
          muSigma σ ≠ 0 := by
        intro σ h_eq
        dsimp only [muSigma]
        unfold saddleScalar
        rw [h_bne_not_beq, h_kappa_AB_iff σ, beq_iff_eq.mpr h_eq]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases sameCircleFlat L.crossings (oriRes L (permissibleOri L rootPos σ)) pA pB <;>
          cases (mkKappa (permissibleOri L rootPos σ)).getD pA false <;> norm_num

      have h_mu_zero : ∀ σ : List Bool,
          (rootPos :: σ).getD α₁ false ≠ (rootPos :: σ).getD α₂ false →
          muSigma σ = 0 := by
        intro σ h_ne
        dsimp only [muSigma]
        unfold saddleScalar
        rw [h_bne_not_beq, h_kappa_AB_iff σ, beq_false_of_ne h_ne]
        rfl

      by_cases hα_eq : α₁ = α₂
      · 
        have hα_beq : (L.portSurfComp.getD pA 0 == L.portSurfComp.getD pB 0) = true := by
          dsimp only [α₁, α₂] at hα_eq; exact beq_iff_eq.mpr hα_eq
        have hL'_ns : L'.numSecondComps = L.numSecondComps := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_pos hα_beq]
        have hL'_psc : L'.portSurfComp = L.portSurfComp := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_pos hα_beq]
        have hL'_fsc : L'.freeSurfComp = L.freeSurfComp := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_pos hα_beq]
        have hori_same : ∀ σ : List Bool, permissibleOri L' rootPos σ = permissibleOri L rootPos σ := by
          intro σ
          unfold permissibleOri
          dsimp only
          rw [hLen, hL'_psc, hL'_nf, hL'_fsc]
          refine Prod.ext ?_ rfl
          apply List.map_congr_left
          intro p _; rw [hRef p]
        refine ⟨fun σ' => muSigma σ' * coeffs σ', 0, ?_, h_chain_zero L' (-1), ?_⟩
        · intro σ' hσ'_len
          rw [hL'_ns] at hσ'_len
          exact mul_ne_zero (h_mu_nonzero σ' (by rw [hα_eq])) (hcoeffs σ' hσ'_len)
        · rw [h_diff_zero, add_zero, h_lin_sum Φ hΦ_lin hΦ_zero, hL'_ns]
          congr 1; apply List.map_congr_left
          intro σ _
          rw [hΦ_on_cocycle σ, hori_same σ, smul_smul, mul_comm]
      · 
        have hα_nbeq : ¬((L.portSurfComp.getD pA 0 == L.portSurfComp.getD pB 0) = true) := by
          intro h; exact hα_eq (beq_iff_eq.mp h)
        let q := L.numSecondComps
        have hα₁_le : α₁ ≤ q := by
          dsimp only [α₁]
          have hpA_psc : pA < L.portSurfComp.length := by rw [hlen_psc]; exact hpA
          rw [h_getD_lt L.portSurfComp pA 0 hpA_psc]
          exact hub_psc _ (List.getElem_mem hpA_psc)
        have hα₂_le : α₂ ≤ q := by
          dsimp only [α₂]
          have hpB_psc : pB < L.portSurfComp.length := by rw [hlen_psc]; exact hpB
          rw [h_getD_lt L.portSurfComp pB 0 hpB_psc]
          exact hub_psc _ (List.getElem_mem hpB_psc)
        let lo := min α₁ α₂
        let hi := max α₁ α₂
        have hlo_lt_hi : lo < hi := by dsimp only [lo, hi]; omega
        have hhi_pos : 1 ≤ hi := by dsimp only [lo, hi] at hlo_lt_hi ⊢; omega
        have hhi_le : hi ≤ q := by dsimp only [hi]; omega
        have hq_pos : 1 ≤ q := by omega
        have hL'_ns : L'.numSecondComps = q - 1 := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_neg hα_nbeq]
        have hL'_psc : L'.portSurfComp = L.portSurfComp.map (mergeSurfIdx α₁ α₂) := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_neg hα_nbeq]
        have hL'_fsc : L'.freeSurfComp = L.freeSurfComp.map (mergeSurfIdx α₁ α₂) := by
          rw [hSad]; unfold applyMorseSaddle; dsimp only; rw [if_neg hα_nbeq]

        let liftSigma : List Bool → List Bool := fun σ' =>
          σ'.take (hi - 1) ++ [(rootPos :: σ').getD lo false] ++ σ'.drop (hi - 1)
        let projSigma : List Bool → List Bool := fun σ =>
          σ.take (hi - 1) ++ σ.drop hi

        have h_lift_len : ∀ σ' : List Bool, σ'.length = q - 1 → (liftSigma σ').length = q := by
          intro σ' hσ'_len
          dsimp only [liftSigma]
          simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
          omega

        have h_signs_lift_eq : ∀ σ' : List Bool,
            rootPos :: liftSigma σ' =
              (rootPos :: σ').take hi ++ [(rootPos :: σ').getD lo false] ++ (rootPos :: σ').drop hi := by
          intro σ'
          have hhi_succ : hi = (hi - 1) + 1 := by omega
          conv_rhs => rw [hhi_succ, List.take_succ_cons, List.drop_succ_cons]
          rfl

        have h_signs_merge : ∀ (σ' : List Bool) (β : ℕ),
            σ'.length = q - 1 → β ≤ q →
            (rootPos :: liftSigma σ').getD β false =
              (rootPos :: σ').getD (mergeSurfIdx α₁ α₂ β) false := by
          intro σ' β hσ'_len hβ_le
          rw [h_signs_lift_eq σ']
          let signs' := rootPos :: σ'
          have hs'_len : signs'.length = q := by dsimp only [signs']; simp [hσ'_len]; omega
          have ht_len : (signs'.take hi).length = hi := by simp [hs'_len, hhi_le]
          unfold mergeSurfIdx
          change (signs'.take hi ++ [signs'.getD lo false] ++ signs'.drop hi).getD β false =
            signs'.getD (if β == hi then lo else if hi < β then β - 1 else β) false
          by_cases hβ_lt : β < hi
          · have hb_ne : (β == hi) = false := beq_false_of_ne (by omega)
            have hb_nlt : ¬(hi < β) := by omega
            rw [hb_ne, if_neg Bool.false_ne_true, if_neg hb_nlt, List.append_assoc,
              h_getD_append_left (signs'.take hi) _ β false (by rw [ht_len]; exact hβ_lt),
              h_getD_take signs' hi β false hβ_lt]
          · by_cases hβ_eq : β = hi
            · rw [hβ_eq]
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [List.append_assoc,
                h_getD_append_right (signs'.take hi) _ hi false (by rw [ht_len]),
                ht_len, Nat.sub_self]
              rfl
            · have hβ_gt : hi < β := by omega
              have hb_ne : (β == hi) = false := beq_false_of_ne hβ_eq
              rw [hb_ne, if_neg Bool.false_ne_true, if_pos hβ_gt]
              have hmid_len : (signs'.take hi ++ [signs'.getD lo false]).length = hi + 1 := by
                simp [ht_len]
              rw [h_getD_append_right (signs'.take hi ++ [signs'.getD lo false]) (signs'.drop hi) β false
                (by rw [hmid_len]; omega),
                hmid_len, h_getD_drop signs' hi (β - (hi + 1)) false]
              congr 1; omega

        have h_merge_α : mergeSurfIdx α₁ α₂ α₁ = lo ∧ mergeSurfIdx α₁ α₂ α₂ = lo := by
          unfold mergeSurfIdx
          change (if α₁ == hi then lo else if hi < α₁ then α₁ - 1 else α₁) = lo ∧
            (if α₂ == hi then lo else if hi < α₂ then α₂ - 1 else α₂) = lo
          have hor : (α₁ = lo ∧ α₂ = hi) ∨ (α₁ = hi ∧ α₂ = lo) := by dsimp only [lo, hi]; omega
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, beq_false_of_ne (by omega), if_neg Bool.false_ne_true,
              if_neg (by omega), beq_self_eq_true, if_pos rfl]
            exact ⟨rfl, rfl⟩
          · rw [h1, h2, beq_self_eq_true, if_pos rfl, beq_false_of_ne (by omega),
              if_neg Bool.false_ne_true, if_neg (by omega)]
            exact ⟨rfl, rfl⟩

        have h_lift_compat : ∀ σ' : List Bool, σ'.length = q - 1 →
            (rootPos :: liftSigma σ').getD α₁ false = (rootPos :: liftSigma σ').getD α₂ false := by
          intro σ' hσ'_len
          rw [h_signs_merge σ' α₁ hσ'_len hα₁_le, h_signs_merge σ' α₂ hσ'_len hα₂_le,
            h_merge_α.1, h_merge_α.2]

        have h_take_exact : ∀ (l₁ l₂ : List Bool) (k : ℕ), l₁.length = k → (l₁ ++ l₂).take k = l₁ := by
          intro l₁ l₂ k hk; subst hk; rw [List.take_append_of_le_length (le_refl _), List.take_length]

        have h_drop_exact : ∀ (l₁ l₂ : List Bool) (k : ℕ), l₁.length = k → (l₁ ++ l₂).drop k = l₂ := by
          intro l₁ l₂ k hk; subst hk; exact List.drop_left

        have h_proj_lift : ∀ σ' : List Bool, σ'.length = q - 1 → projSigma (liftSigma σ') = σ' := by
          intro σ' hσ'_len
          dsimp only [projSigma, liftSigma]
          have ht_len : (σ'.take (hi - 1)).length = hi - 1 := by simp [hσ'_len]; omega
          have hmid_len : (σ'.take (hi - 1) ++ [(rootPos :: σ').getD lo false]).length = hi := by
            simp [ht_len]; omega
          have h1 : (σ'.take (hi - 1) ++ [(rootPos :: σ').getD lo false] ++ σ'.drop (hi - 1)).take (hi - 1) =
              σ'.take (hi - 1) := by
            rw [List.append_assoc]
            exact h_take_exact (σ'.take (hi - 1)) _ (hi - 1) ht_len
          have h2 : (σ'.take (hi - 1) ++ [(rootPos :: σ').getD lo false] ++ σ'.drop (hi - 1)).drop hi =
              σ'.drop (hi - 1) :=
            h_drop_exact (σ'.take (hi - 1) ++ [(rootPos :: σ').getD lo false]) (σ'.drop (hi - 1)) hi hmid_len
          rw [h1, h2, List.take_append_drop]

        have h_lift_proj : ∀ σ : List Bool, σ.length = q →
            (rootPos :: σ).getD α₁ false = (rootPos :: σ).getD α₂ false →
            (projSigma σ).length = q - 1 ∧ liftSigma (projSigma σ) = σ := by
          intro σ hσ_len h_eq
          have hp_len : (projSigma σ).length = q - 1 := by
            dsimp only [projSigma]
            simp only [List.length_append, List.length_take, List.length_drop, hσ_len]
            omega
          refine ⟨hp_len, ?_⟩
          have h_hi_eq_lo : (rootPos :: σ).getD hi false = (rootPos :: σ).getD lo false := by
            have hor : (α₁ = lo ∧ α₂ = hi) ∨ (α₁ = hi ∧ α₂ = lo) := by dsimp only [lo, hi]; omega
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
            · exact h_eq.symm
            · exact h_eq
          have h_lo_proj : (rootPos :: projSigma σ).getD lo false = (rootPos :: σ).getD lo false := by
            by_cases hlo0 : lo = 0
            · rw [hlo0]; rfl
            · have hlo_pos : 1 ≤ lo := by omega
              have hlo_sub_lt : lo - 1 < (σ.take (hi - 1)).length := by simp [hσ_len]; omega
              have h_cons_get : ∀ (xs : List Bool) (k : ℕ), 1 ≤ k →
                  (rootPos :: xs).getD k false = xs.getD (k - 1) false := by
                intro xs k hk
                have hk_succ : k = (k - 1) + 1 := by omega
                rw [hk_succ]; rfl
              rw [h_cons_get (projSigma σ) lo hlo_pos, h_cons_get σ lo hlo_pos]
              dsimp only [projSigma]
              rw [h_getD_append_left (σ.take (hi - 1)) (σ.drop hi) (lo - 1) false hlo_sub_lt,
                h_getD_take σ (hi - 1) (lo - 1) false (by omega)]
          have h_hi_val : (rootPos :: σ).getD hi false = σ.getD (hi - 1) false := by
            have hhi_succ : hi = (hi - 1) + 1 := by omega
            conv_lhs => rw [hhi_succ]
            rfl
          have h_bit : (rootPos :: projSigma σ).getD lo false = σ.getD (hi - 1) false :=
            h_lo_proj.trans (h_hi_eq_lo.symm.trans h_hi_val)
          dsimp only [liftSigma]
          rw [h_bit]
          have ht_len : (σ.take (hi - 1)).length = hi - 1 := by simp [hσ_len]; omega
          have h1 : (projSigma σ).take (hi - 1) = σ.take (hi - 1) :=
            h_take_exact (σ.take (hi - 1)) (σ.drop hi) (hi - 1) ht_len
          have h2 : (projSigma σ).drop (hi - 1) = σ.drop hi :=
            h_drop_exact (σ.take (hi - 1)) (σ.drop hi) (hi - 1) ht_len
          rw [h1, h2]
          apply List.ext_getElem
          · simp [hσ_len]; omega
          · intro i hi₁ hi₂
            rw [← h_getD_lt _ i false hi₁, ← h_getD_lt σ i false hi₂]
            by_cases hi_lt : i < hi - 1
            · rw [List.append_assoc,
                h_getD_append_left (σ.take (hi - 1)) _ i false (by rw [ht_len]; exact hi_lt),
                h_getD_take σ (hi - 1) i false hi_lt]
            · by_cases hi_eq : i = hi - 1
              · subst hi_eq
                rw [List.append_assoc,
                  h_getD_append_right (σ.take (hi - 1)) _ (hi - 1) false (by rw [ht_len]),
                  ht_len, Nat.sub_self]
                rfl
              · have hmid_len : (σ.take (hi - 1) ++ [σ.getD (hi - 1) false]).length = hi := by
                  simp [ht_len]; omega
                rw [h_getD_append_right (σ.take (hi - 1) ++ [σ.getD (hi - 1) false]) (σ.drop hi) i false
                  (by rw [hmid_len]; omega),
                  hmid_len, h_getD_drop σ hi (i - hi) false]
                congr 1; omega

        have h_ori_lift : ∀ σ' : List Bool, σ'.length = q - 1 →
            permissibleOri L' rootPos σ' = permissibleOri L rootPos (liftSigma σ') := by
          intro σ' hσ'_len
          unfold permissibleOri
          rw [hLen, hL'_nf]
          refine Prod.ext ?_ ?_
          · apply List.map_congr_left
            intro p hp
            have hp_lt : p < 4 * n := List.mem_range.mp hp
            have hp_psc : p < L.portSurfComp.length := by rw [hlen_psc]; exact hp_lt
            have hpsc_map : L'.portSurfComp.getD p 0 = mergeSurfIdx α₁ α₂ (L.portSurfComp.getD p 0) := by
              rw [hL'_psc, h_getD_lt _ p 0 (by simp [hp_psc]), h_getD_lt L.portSurfComp p 0 hp_psc]
              simp
            have hpsc_le : L.portSurfComp.getD p 0 ≤ q := by
              rw [h_getD_lt L.portSurfComp p 0 hp_psc]
              exact hub_psc _ (List.getElem_mem hp_psc)
            rw [hRef p, hpsc_map, ← h_signs_merge σ' (L.portSurfComp.getD p 0) hσ'_len hpsc_le]
          · apply List.map_congr_left
            intro u hu
            have hu_lt : u < L.numFree := List.mem_range.mp hu
            have hu_fsc : u < L.freeSurfComp.length := by rw [hlen_fsc]; exact hu_lt
            have hfsc_map : L'.freeSurfComp.getD u 0 = mergeSurfIdx α₁ α₂ (L.freeSurfComp.getD u 0) := by
              rw [hL'_fsc, h_getD_lt _ u 0 (by simp [hu_fsc]), h_getD_lt L.freeSurfComp u 0 hu_fsc]
              simp
            have hfsc_le : L.freeSurfComp.getD u 0 ≤ q := by
              rw [h_getD_lt L.freeSurfComp u 0 hu_fsc]
              exact hub_fsc _ (List.getElem_mem hu_fsc)
            rw [hfsc_map, ← h_signs_merge σ' (L.freeSurfComp.getD u 0) hσ'_len hfsc_le]

        let compatPred : List Bool → Bool := fun σ =>
          (rootPos :: σ).getD α₁ false == (rootPos :: σ).getD α₂ false
        let compatList := (allBoolLists q).filter compatPred
        let liftedList := (allBoolLists (q - 1)).map liftSigma
        have hlifted_nodup : liftedList.Nodup := by
          dsimp only [liftedList]
          refine List.Nodup.map_on ?_ (h_bool_lists (q - 1)).1
          intro σ₁' h1 σ₂' h2 heq
          have hl1 := ((h_bool_lists (q - 1)).2 σ₁').mp h1
          have hl2 := ((h_bool_lists (q - 1)).2 σ₂').mp h2
          have h := congrArg projSigma heq
          rwa [h_proj_lift σ₁' hl1, h_proj_lift σ₂' hl2] at h
        have h_perm_compat : compatList.Perm liftedList := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ (h_bool_lists q).1) hlifted_nodup]
          intro σ
          dsimp only [compatList, liftedList, compatPred]
          simp only [List.mem_filter, List.mem_map, beq_iff_eq]
          constructor
          · rintro ⟨hσ_mem, h_eq⟩
            have hσ_len := ((h_bool_lists q).2 σ).mp hσ_mem
            obtain ⟨hp_len, hp_rec⟩ := h_lift_proj σ hσ_len h_eq
            exact ⟨projSigma σ, ((h_bool_lists (q - 1)).2 _).mpr hp_len, hp_rec⟩
          · rintro ⟨σ', hσ'_mem, rfl⟩
            have hσ'_len := ((h_bool_lists (q - 1)).2 σ').mp hσ'_mem
            exact ⟨((h_bool_lists q).2 _).mpr (h_lift_len σ' hσ'_len), h_lift_compat σ' hσ'_len⟩

        let coeffs' : List Bool → ℚ := fun σ' =>
          muSigma (liftSigma σ') * coeffs (liftSigma σ')
        refine ⟨coeffs', 0, ?_, h_chain_zero L' (-1), ?_⟩
        · intro σ' hσ'_len
          rw [hL'_ns] at hσ'_len
          exact mul_ne_zero (h_mu_nonzero (liftSigma σ') (h_lift_compat σ' hσ'_len))
            (hcoeffs (liftSigma σ') (h_lift_len σ' hσ'_len))
        · rw [h_diff_zero, add_zero, h_lin_sum Φ hΦ_lin hΦ_zero, hL'_ns]
          
          have h_filter_sum : ∀ (xs : List (List Bool)) (F : List Bool → LinkLeeGen → ℚ),
              (∀ σ ∈ xs, compatPred σ = false → F σ = 0) →
              (xs.map F).sum = ((xs.filter compatPred).map F).sum := by
            intro xs F hvan
            induction xs with
            | nil => simp
            | cons hd tl ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                cases hc : compatPred hd
                · rw [hvan hd (by simp) hc, zero_add]
                  exact ih (fun σ hσ => hvan σ (by simp [hσ]))
                · simp only [↓reduceIte, List.map_cons, List.sum_cons]
                  rw [ih (fun σ hσ => hvan σ (by simp [hσ]))]
          change ((allBoolLists q).map (fun σ =>
            coeffs σ • Φ (canonicalCocycle L (permissibleOri L rootPos σ)))).sum = _
          rw [h_filter_sum (allBoolLists q)
            (fun σ => coeffs σ • Φ (canonicalCocycle L (permissibleOri L rootPos σ)))
            (fun σ _ hc => by
              have hne : (rootPos :: σ).getD α₁ false ≠ (rootPos :: σ).getD α₂ false := by
                intro heq
                change ((rootPos :: σ).getD α₁ false == (rootPos :: σ).getD α₂ false) = false at hc
                rw [beq_iff_eq.mpr heq] at hc
                cases hc
              rw [hΦ_on_cocycle σ, h_mu_zero σ hne, zero_smul, smul_zero])]
          change (compatList.map (fun σ =>
            coeffs σ • Φ (canonicalCocycle L (permissibleOri L rootPos σ)))).sum = _
          rw [(h_perm_compat.map (fun σ =>
            coeffs σ • Φ (canonicalCocycle L (permissibleOri L rootPos σ)))).sum_eq]
          dsimp only [liftedList]
          rw [List.map_map]
          congr 1; apply List.map_congr_left
          intro σ' hσ'_mem
          have hσ'_len := ((h_bool_lists (q - 1)).2 σ').mp hσ'_mem
          simp only [Function.comp_apply]
          rw [hΦ_on_cocycle (liftSigma σ'), ← h_ori_lift σ' hσ'_len, smul_smul]
          dsimp only [coeffs']
          rw [mul_comm]

  rcases hMorse with ⟨rfl, cR, hEq⟩ | ⟨rfl, hf_pos, h_or_len, h_mem_sc, hEq⟩ |
    ⟨rfl, pA, pB, hpA, hpB, hOutA, hOutB, hNeArc, hCol, hSad⟩
  · exact h_stage1 L L' hL hL' (Or.inl ⟨cR, hEq⟩)
  · exact h_stage1 L L' hL hL' (Or.inr ⟨hf_pos, h_or_len, h_mem_sc, hEq⟩)
  · have hnL : 1 ≤ L.crossings.length := by omega
    have hLen_cr : L'.crossings.length = L.crossings.length := by
      have h_sdp : ∀ (D : PlanarDiagram) (p a : ℕ), (setDiagramPort D p a).length = D.length := by
        intro D p a; unfold setDiagramPort; dsimp only; split_ifs <;> simp
      rw [hSad]; unfold applyMorseSaddle; dsimp only; split_ifs <;> simp [h_sdp]
    have hnL' : 1 ≤ L'.crossings.length := by omega
    have hWF_L : IsWellFormedDiagram L.crossings := by
      rcases hL.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
      · omega
      · exact hwf
    have hWF_L' : IsWellFormedDiagram L'.crossings := by
      rcases hL'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
      · omega
      · exact hwf
    have hSpecL : DiagramCircleSpec L.crossings := h_stage2.1 L.crossings hWF_L
    have hSpecL' : DiagramCircleSpec L'.crossings := h_stage2.1 L'.crossings hWF_L'
    have hFlipL := h_stage2.2.1 L hL hnL hSpecL
    have hFlipL' := h_stage2.2.1 L' hL' hnL' hSpecL'
    obtain ⟨hLen, hPos, hNeg, hRef, hSadSurg⟩ :=
      h_stage2.2.2 L L' pA pB hL hL' hpA hpB hOutA hOutB hNeArc hCol hSad hSpecL hSpecL'
    have hMap : LeeSaddleMapProps L.crossings L'.crossings pA pB :=
      h_stage3 L.crossings L'.crossings pA pB hLen hPos hNeg hpA hpB hSpecL hSpecL' hFlipL hFlipL' hSadSurg
    exact h_stage4 L L' pA pB hL hpA hpB hOutA hOutB hCol hSad hLen hRef hSpecL hMap


theorem movie_step_lee_propagation (L L' : CheckerboardLink) (dchi : ℤ)
    (hL : IsValidCheckerboardLink L)
    (hL' : IsValidCheckerboardLink L')
    (hStep : ElementaryMovieStep L L' dchi) :
    ∃ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ),
      (∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂) ∧
      (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L i z → IsLinkLeeChain L' i (Φ z)) ∧
      (∀ z : LinkLeeGen → ℚ, linkLeeDiff L' (Φ z) = Φ (linkLeeDiff L z)) ∧
      (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
        IsLinkLeeChain L 0 z →
        (∀ g : LinkLeeGen, z g ≠ 0 → q₀ ≤ linkLeeQuantumGrading L g) →
        ∀ g' : LinkLeeGen, Φ z g' ≠ 0 → q₀ + dchi ≤ linkLeeQuantumGrading L' g') ∧
      (∀ (rootPos : Bool) (coeffs : List Bool → ℚ),
        (∀ σ : List Bool, σ.length = L.numSecondComps → coeffs σ ≠ 0) →
        ∃ (coeffs' : List Bool → ℚ) (w : LinkLeeGen → ℚ),
          (∀ σ' : List Bool, σ'.length = L'.numSecondComps → coeffs' σ' ≠ 0) ∧
          IsLinkLeeChain L' (-1) w ∧
          Φ (((allBoolLists L.numSecondComps).map (fun σ =>
            coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum) =
          ((allBoolLists L'.numSecondComps).map (fun σ' =>
            coeffs' σ' • canonicalCocycle L' (permissibleOri L' rootPos σ'))).sum +
            linkLeeDiff L' w) :=
by
  change HasStepLeePropagation L L' dchi
  cases hStep with
  | arcRelabel _ π hBij =>
      exact relabel_and_curl_step_propagation L _ hL hL' (Or.inl ⟨π, hBij, rfl⟩)
  | swapCrossings _ r hr =>
      exact relabel_and_curl_step_propagation L _ hL hL' (Or.inr (Or.inl ⟨r, hr, rfl⟩))
  | swapFreeCircles _ u hu =>
      exact relabel_and_curl_step_propagation L _ hL hL'
        (Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩)))
  | swapSecondComps _ α hα1 hα2 =>
      exact relabel_and_curl_step_propagation L _ hL hL'
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, hα1, hα2, rfl⟩))))
  | freeCurl _ cOut hf =>
      exact relabel_and_curl_step_propagation L _ hL hL'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cOut, hf, rfl⟩)))))
  | curlFree _ _ cOut hf hRev =>
      exact relabel_and_curl_step_propagation L L' hL hL'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cOut, hf, hRev⟩)))))
  | r1Add _ v hn =>
      exact ext_homotopy_to_step_propagation L _ hL hL'
        ((r1_and_r2_ext_homotopy L _ hL hL' hn (Or.inl ⟨v, rfl⟩)
          filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).1)
  | r1Rem _ _ v hn hRev =>
      exact ext_homotopy_to_step_propagation L L' hL hL'
        ((r1_and_r2_ext_homotopy L' L hL' hL hn (Or.inl ⟨v, hRev⟩)
          filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).2)
  | r2Add _ v hn hCol =>
      exact ext_homotopy_to_step_propagation L _ hL hL'
        ((r1_and_r2_ext_homotopy L _ hL hL' hn (Or.inr ⟨v, hCol, rfl⟩)
          filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).1)
  | r2Rem _ _ v hn hCol hRev =>
      exact ext_homotopy_to_step_propagation L L' hL hL'
        ((r1_and_r2_ext_homotopy L' L hL' hL hn (Or.inr ⟨v, hCol, hRev⟩)
          filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).2)
  | r3Slide base _ _ a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ hm hPair =>
      rcases hPair with hLR | hRL
      · exact ext_homotopy_to_step_propagation L L' hL hL'
          ((r3_slide_ext_homotopy base L L' a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
            hL hL' hm hLR filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).1)
      · exact ext_homotopy_to_step_propagation L L' hL hL'
          ((r3_slide_ext_homotopy base L' L a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
            hL' hL hm hRL filtered_gauss_and_lee_valid.1 filtered_gauss_and_lee_valid.2).2)
  | morseBirth _ cR =>
      exact morse_steps_propagation L _ 1 hL hL' (Or.inl ⟨rfl, cR, rfl⟩)
  | morseDeath _ hf hNonEmpty hKeep =>
      exact morse_steps_propagation L _ 1 hL hL'
        (Or.inr (Or.inl ⟨rfl, hf, hNonEmpty, hKeep, rfl⟩))
  | morseSaddle _ pA pB hpA hpB hOutA hOutB hDistArcs hCol =>
      exact morse_steps_propagation L _ (-1) hL hL'
        (Or.inr (Or.inr ⟨rfl, pA, pB, hpA, hpB, hOutA, hOutB, hDistArcs, hCol, rfl⟩))


theorem rasmussen_slice_obstruction (K : Knot) (D : PlanarDiagram)
    (hD : RepresentsDiagram K D)
    (hK : K.SmoothlySlice) :
    ¬ HasNonzeroLeeClassAtLeast D 3 :=
by
  
  rcases hD with ⟨Φ, Ktilde, h_img, h_proj⟩
  rcases hK with ⟨Δ, hΔ_smooth, hΔ_inj, hΔ_nonneg, hΔ_zero, hΔ_imm, hΔ_bdy⟩
  let F : R3 × ℝ → R3 × ℝ := fun q => (Φ.H 1 q.1, q.2)
  let G : R3 × ℝ → R3 × ℝ := fun q => (Φ.Hinv 1 q.1, q.2)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (Φ.smooth.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    (Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  have hGF_id : G ∘ F = id := by
    funext q
    exact Prod.ext (Φ.inv_left 1 q.1) rfl
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by simp)
  have hG_diff : Differentiable ℝ G := hG_smooth.differentiable (by simp)
  have hΔ_diff : Differentiable ℝ Δ := hΔ_smooth.differentiable (by simp)
  have hKtilde : Ktilde.SmoothlySlice := by
    refine ⟨F ∘ Δ, hF_smooth.comp hΔ_smooth, ?_, ?_, ?_, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      apply hΔ_inj hp₁ hp₂
      have h := congrArg G heq
      simpa [F, G, Φ.inv_left] using h
    · intro p hp
      exact hΔ_nonneg p hp
    · intro p hp
      exact hΔ_zero p hp
    · intro p hp v₁ v₂ hv
      have hcomp1 : fderiv ℝ (F ∘ Δ) p = (fderiv ℝ F (Δ p)).comp (fderiv ℝ Δ p) :=
        fderiv_comp p (hF_diff (Δ p)) (hΔ_diff p)
      have hcomp2 : (fderiv ℝ G (F (Δ p))).comp (fderiv ℝ F (Δ p)) =
          ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        rw [← fderiv_comp (Δ p) (hG_diff (F (Δ p))) (hF_diff (Δ p)), hGF_id, fderiv_id]
      rw [hcomp1] at hv
      have hv' := congrArg (fderiv ℝ G (F (Δ p))) hv
      have hleft1 : fderiv ℝ G (F (Δ p)) ((fderiv ℝ F (Δ p)).comp (fderiv ℝ Δ p) v₁) =
          fderiv ℝ Δ p v₁ := by
        change ((fderiv ℝ G (F (Δ p))).comp (fderiv ℝ F (Δ p))) (fderiv ℝ Δ p v₁) = _
        rw [hcomp2]
        rfl
      have hleft2 : fderiv ℝ G (F (Δ p)) ((fderiv ℝ F (Δ p)).comp (fderiv ℝ Δ p) v₂) =
          fderiv ℝ Δ p v₂ := by
        change ((fderiv ℝ G (F (Δ p))).comp (fderiv ℝ F (Δ p))) (fderiv ℝ Δ p v₂) = _
        rw [hcomp2]
        rfl
      rw [hleft1, hleft2] at hv'
      exact hΔ_imm p hp hv'
    · change ((Φ.H 1) ∘ (fun p => (Δ p).1)) '' circle1 = Set.range Ktilde.curve
      rw [Set.image_comp, hΔ_bdy, h_img]

  
  intro h_lee
  rcases h_lee with ⟨_, z₀, hz₀_chain, hz₀_q, hz₀_ker, hz₀_not_cob⟩
  obtain ⟨R, X, hPL⟩ := smooth_slice_to_locally_flat_pl_disk Ktilde D h_proj hKtilde
  obtain ⟨L₀, L_end, hL₀_cr, hL₀_nf, hL₀_ns, hLend_cr, hLend_nf, hLend_ns,
    hL₀_val, hLend_val, hMovie⟩ :=
    locally_flat_pl_disk_to_checkerboard_movie D R X hPL

  
  have h_rat_list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_diff_zero : ∀ N : CheckerboardLink, linkLeeDiff N 0 = 0 := by
    intro N
    funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs
    · induction (allValidLinkLeeGens N) with
      | nil => rfl
      | cons _ _ _ => simp
    · rfl

  have h_diff_add : ∀ (N : CheckerboardLink) (u v : LinkLeeGen → ℚ),
      linkLeeDiff N (u + v) = linkLeeDiff N u + linkLeeDiff N v := by
    intro N u v
    funext g'
    simp only [linkLeeDiff, Pi.add_apply]
    split_ifs
    · simp only [add_mul, List.sum_map_add]
    · simp

  have h_diff_smul : ∀ (N : CheckerboardLink) (c : ℚ) (u : LinkLeeGen → ℚ),
      linkLeeDiff N (c • u) = c • linkLeeDiff N u := by
    intro N c u
    funext g'
    simp only [linkLeeDiff, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [mul_assoc]
      exact h_rat_list_sum_mul c (allValidLinkLeeGens N)
        (fun g => u g * (linkLeeDiffCoeffInt N g g' : ℚ))
    · simp

  have h_chain_zero : ∀ (N : CheckerboardLink) (i : ℤ), IsLinkLeeChain N i 0 :=
    fun _ _ _ hg => False.elim (hg rfl)

  have h_chain_add : ∀ (N : CheckerboardLink) (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsLinkLeeChain N i u → IsLinkLeeChain N i v → IsLinkLeeChain N i (u + v) := by
    intro N i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug

  have h_chain_smul : ∀ (N : CheckerboardLink) (i : ℤ) (c : ℚ) (u : LinkLeeGen → ℚ),
      IsLinkLeeChain N i u → IsLinkLeeChain N i (c • u) := by
    intro N i c u hu g hne
    apply hu g
    intro hug
    simp [Pi.smul_apply, hug] at hne

  
  have h_gens_L₀ : allValidLinkLeeGens L₀ =
      (allValidLeeGens D).map (fun g₀ => (g₀.1, g₀.2, ([] : List Bool))) := by
    unfold allValidLinkLeeGens
    rw [hL₀_cr, hL₀_nf]
    change (allValidLeeGens D).flatMap (fun g₀ => [(g₀.1, g₀.2, ([] : List Bool))]) = _
    induction (allValidLeeGens D) with
    | nil => rfl
    | cons hd tl ih => simp [ih]

  have h_cont_L₀ : ∀ (v fp ff : List Bool),
      (allValidLinkLeeGens L₀).contains (v, fp, ff) =
        ((allValidLeeGens D).contains (v, fp) && decide (ff = [])) := by
    intro v fp ff
    rw [h_gens_L₀]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map, Bool.and_eq_true, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨v', fp'⟩, hmem, rfl, rfl, hff⟩
      exact ⟨hmem, hff.symm⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨(v, fp), hmem, rfl, rfl, rfl⟩

  have h_diff_proj_L₀ : ∀ (u : LinkLeeGen → ℚ) (g₀' : LeeGen),
      linkLeeDiff L₀ u (g₀'.1, g₀'.2, []) =
        leeDiff D (fun g₀ => u (g₀.1, g₀.2, [])) g₀' := by
    intro u ⟨v', fp'⟩
    unfold linkLeeDiff leeDiff
    have hc : (allValidLinkLeeGens L₀).contains (v', fp', []) =
        (allValidLeeGens D).contains (v', fp') := by
      simpa using h_cont_L₀ v' fp' []
    rw [hc]
    split_ifs with hmem
    · rw [h_gens_L₀, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨v, fp⟩ _
      dsimp only [Function.comp, linkLeeDiffCoeffInt]
      rw [hL₀_cr]
      simp
    · rfl

  let z_init : LinkLeeGen → ℚ := fun g => if g.2.2 = [] then z₀ (g.1, g.2.1) else 0
  have hz_init_chain : IsLinkLeeChain L₀ 0 z_init := by
    intro ⟨v, fp, ff⟩ hne
    dsimp only [z_init] at hne
    split_ifs at hne with hff
    · subst hff
      obtain ⟨hcont, hgr⟩ := hz₀_chain (v, fp) hne
      refine ⟨?_, ?_⟩
      · rw [h_cont_L₀, hcont]; rfl
      · unfold linkLeeHomGrading; rw [hL₀_cr]; exact hgr
    · exact False.elim (hne rfl)

  have hz_init_q : ∀ g : LinkLeeGen, z_init g ≠ 0 → 3 ≤ linkLeeQuantumGrading L₀ g := by
    intro ⟨v, fp, ff⟩ hne
    dsimp only [z_init] at hne
    split_ifs at hne with hff
    · subst hff
      have hq := hz₀_q (v, fp) hne
      unfold leeQuantumGrading at hq
      unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading
      rw [hL₀_cr]
      simpa using hq
    · exact False.elim (hne rfl)

  have hz_init_ker : linkLeeDiff L₀ z_init = 0 := by
    funext ⟨v', fp', ff'⟩
    by_cases hff' : ff' = []
    · subst hff'
      have hproj : (fun g₀ : LeeGen => z_init (g₀.1, g₀.2, [])) = z₀ := by
        funext ⟨v, fp⟩; rfl
      rw [h_diff_proj_L₀ z_init (v', fp'), hproj, hz₀_ker]
      rfl
    · unfold linkLeeDiff
      have hc : (allValidLinkLeeGens L₀).contains (v', fp', ff') = false := by
        rw [h_cont_L₀]; simp [hff']
      rw [hc]
      simp

  
  have hSingle_L₀ : isSingleKnotDiagramBool L₀.crossings = true := by
    rw [hL₀_cr]; exact h_proj.1
  obtain ⟨c₁, c₂, b₀, hb₀_chain, hz_init_eq⟩ :=
    (checkerboard_lee_canonical_basis L₀ hL₀_val).1 hL₀_nf hSingle_L₀ hL₀_ns
      z_init hz_init_chain hz_init_ker

  have hc_not_both_zero : ¬ (c₁ = 0 ∧ c₂ = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hz₀_not_cob
    let y₀ : LeeGen → ℚ := fun g₀ => b₀ (g₀.1, g₀.2, [])
    refine ⟨y₀, ?_, ?_⟩
    · intro ⟨v, fp⟩ hne
      obtain ⟨hcont, hgr⟩ := hb₀_chain (v, fp, []) hne
      rw [h_cont_L₀] at hcont
      simp only [decide_true, Bool.and_true] at hcont
      unfold linkLeeHomGrading at hgr
      rw [hL₀_cr] at hgr
      exact ⟨hcont, hgr⟩
    · funext ⟨v', fp'⟩
      have heval := congrFun hz_init_eq (v', fp', [])
      simp only [zero_smul, zero_add] at heval
      rw [← h_diff_proj_L₀ b₀ (v', fp'), ← heval]
      rfl

  
  have h_movie_prop : ∀ {M₁ M₃ : CheckerboardLink} {d : ℤ},
      CheckerboardMovie M₁ M₃ d → IsValidCheckerboardLink M₃ →
      HasStepLeePropagation M₁ M₃ d := by
    intro M₁ M₃ d hm
    induction hm with
    | refl M hM =>
        intro _
        refine ⟨id, ?_, ?_, ?_, ?_, ?_⟩
        · intro g₁ g₂ a b; rfl
        · intro i z hz; exact hz
        · intro z; rfl
        · intro q₀ z _ hq g' hne
          simpa using hq g' hne
        · intro rootPos coeffs hc
          refine ⟨coeffs, 0, hc, h_chain_zero M (-1), ?_⟩
          rw [h_diff_zero M, add_zero]
          rfl
    | step M₁ M₂ M₃ d₁ d₂ hM₁ hM₂ hStep hRest ih =>
        intro hM₃
        obtain ⟨Φ₁, hΦ₁_lin, hΦ₁_ch, hΦ₁_diff, hΦ₁_q, hΦ₁_can⟩ :=
          movie_step_lee_propagation M₁ M₂ d₁ hM₁ hM₂ hStep
        obtain ⟨Φ₂, hΦ₂_lin, hΦ₂_ch, hΦ₂_diff, hΦ₂_q, hΦ₂_can⟩ := ih hM₃
        refine ⟨fun z => Φ₂ (Φ₁ z), ?_, ?_, ?_, ?_, ?_⟩
        · intro g₁ g₂ a b
          dsimp only
          rw [hΦ₁_lin, hΦ₂_lin]
        · intro i z hz
          exact hΦ₂_ch i (Φ₁ z) (hΦ₁_ch i z hz)
        · intro z
          dsimp only
          rw [hΦ₂_diff, hΦ₁_diff]
        · intro q₀ z hz hq g' hne
          have hq₁ : ∀ g₂ : LinkLeeGen, Φ₁ z g₂ ≠ 0 → q₀ + d₁ ≤ linkLeeQuantumGrading M₂ g₂ :=
            hΦ₁_q q₀ z hz hq
          have hq₂ := hΦ₂_q (q₀ + d₁) (Φ₁ z) (hΦ₁_ch 0 z hz) hq₁ g' hne
          omega
        · intro rootPos coeffs hc
          obtain ⟨coeffs₁, w₁, hc₁, hw₁, heq₁⟩ := hΦ₁_can rootPos coeffs hc
          obtain ⟨coeffs₂, w₂, hc₂, hw₂, heq₂⟩ := hΦ₂_can rootPos coeffs₁ hc₁
          refine ⟨coeffs₂, w₂ + Φ₂ w₁, hc₂,
            h_chain_add M₃ (-1) w₂ (Φ₂ w₁) hw₂ (hΦ₂_ch (-1) w₁ hw₁), ?_⟩
          dsimp only
          have hΦ₂_add : ∀ u v : LinkLeeGen → ℚ, Φ₂ (u + v) = Φ₂ u + Φ₂ v := by
            intro u v
            simpa using hΦ₂_lin u v 1 1
          rw [heq₁, hΦ₂_add, heq₂, ← hΦ₂_diff w₁, h_diff_add, add_assoc]

  obtain ⟨Φ_S, hΦS_lin, hΦS_ch, hΦS_diff, hΦS_q, hΦS_can⟩ :=
    h_movie_prop hMovie hLend_val
  have hΦS_add : ∀ u v : LinkLeeGen → ℚ, Φ_S (u + v) = Φ_S u + Φ_S v := by
    intro u v; simpa using hΦS_lin u v 1 1
  have hΦS_smul : ∀ (a : ℚ) (u : LinkLeeGen → ℚ), Φ_S (a • u) = a • Φ_S u := by
    intro a u; simpa using hΦS_lin u 0 a 0

  
  have h_gens_Lend : allValidLinkLeeGens L_end =
      [([], [], [false]), ([], [], [true])] := by
    unfold allValidLinkLeeGens
    rw [hLend_cr, hLend_nf]
    rfl
  have hq_false : linkLeeQuantumGrading L_end ([], [], [false]) = -1 := by
    unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading
    rw [hLend_cr]
    decide
  have hq_true : linkLeeQuantumGrading L_end ([], [], [true]) = 1 := by
    unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading
    rw [hLend_cr]
    decide
  have hΦS_z_zero : Φ_S z_init = 0 := by
    funext g'
    simp only [Pi.zero_apply]
    by_contra hne
    have hg'_cont : (allValidLinkLeeGens L_end).contains g' = true :=
      (hΦS_ch 0 z_init hz_init_chain g' hne).1
    have hq_ge : 3 + 0 ≤ linkLeeQuantumGrading L_end g' :=
      hΦS_q 3 z_init hz_init_chain hz_init_q g' hne
    rw [h_gens_Lend, List.contains_iff_mem] at hg'_cont
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'_cont
    rcases hg'_cont with rfl | rfl
    · rw [hq_false] at hq_ge; omega
    · rw [hq_true] at hq_ge; omega

  
  let o_pos := permissibleOri L_end true []
  let o_neg := permissibleOri L_end false []
  have h_fsc0 : L_end.freeSurfComp.getD 0 0 = 0 := by
    rcases hLend_val with ⟨_, _, _, _, hfsc_len, _, _, _, _, _, hfsc_le, _⟩
    have hlen1 : 0 < L_end.freeSurfComp.length := by omega
    have hmem : L_end.freeSurfComp[0]'hlen1 ∈ L_end.freeSurfComp := List.getElem_mem hlen1
    have hle0 : L_end.freeSurfComp[0]'hlen1 ≤ 0 := by
      have := hfsc_le _ hmem
      omega
    rw [List.getD_eq_getElem L_end.freeSurfComp 0 hlen1]
    omega
  have ho_pos_eq : o_pos = ([], [true]) := by
    dsimp only [o_pos, permissibleOri]
    rw [hLend_cr, hLend_nf]
    change ((List.range 0).map _, [([true].getD (L_end.freeSurfComp.getD 0 0) false)]) = _
    rw [h_fsc0]
    rfl
  have ho_neg_eq : o_neg = ([], [false]) := by
    dsimp only [o_neg, permissibleOri]
    rw [hLend_cr, hLend_nf]
    change ((List.range 0).map _, [([false].getD (L_end.freeSurfComp.getD 0 0) false)]) = _
    rw [h_fsc0]
    rfl
  have ho_ne : o_pos ≠ o_neg := by
    rw [ho_pos_eq, ho_neg_eq]
    decide
  have ho_pos_val : IsValidLinkOri L_end o_pos := by
    rw [ho_pos_eq]
    refine ⟨by simp [hLend_cr], by simp [hLend_nf], ?_, ?_⟩
    · intro p hp; simp [hLend_cr] at hp
    · intro r hr; simp [hLend_cr] at hr
  have ho_neg_val : IsValidLinkOri L_end o_neg := by
    rw [ho_neg_eq]
    refine ⟨by simp [hLend_cr], by simp [hLend_nf], ?_, ?_⟩
    · intro p hp; simp [hLend_cr] at hp
    · intro r hr; simp [hLend_cr] at hr

  obtain ⟨cf_pos, w_pos, hcf_pos, hw_pos, heq_pos⟩ :=
    hΦS_can true (fun _ => 1) (fun _ _ => one_ne_zero)
  obtain ⟨cf_neg, w_neg, hcf_neg, hw_neg, heq_neg⟩ :=
    hΦS_can false (fun _ => 1) (fun _ _ => one_ne_zero)
  rw [hL₀_ns, hLend_ns] at heq_pos heq_neg
  simp only [allBoolLists, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_smul] at heq_pos heq_neg
  have hcf_pos_ne : cf_pos [] ≠ 0 := hcf_pos [] (by simp [hLend_ns])
  have hcf_neg_ne : cf_neg [] ≠ 0 := hcf_neg [] (by simp [hLend_ns])
  have h_apply := congrArg Φ_S hz_init_eq
  rw [hΦS_z_zero, hΦS_add, hΦS_add, hΦS_smul, hΦS_smul, ← hΦS_diff b₀,
    heq_pos, heq_neg] at h_apply
  let b_end : LinkLeeGen → ℚ := (-1 : ℚ) • (c₁ • w_pos + c₂ • w_neg + Φ_S b₀)
  have hb_end_ch : IsLinkLeeChain L_end (-1) b_end :=
    h_chain_smul L_end (-1) (-1) _
      (h_chain_add L_end (-1) _ _
        (h_chain_add L_end (-1) _ _
          (h_chain_smul L_end (-1) c₁ w_pos hw_pos)
          (h_chain_smul L_end (-1) c₂ w_neg hw_neg))
        (hΦS_ch (-1) b₀ hb₀_chain))
  let coeffs_end : (List Bool × List Bool) → ℚ :=
    fun o => if o = o_pos then c₁ * cf_pos [] else c₂ * cf_neg []
  have h_comb_eq :
      ([o_pos, o_neg].map (fun o => coeffs_end o • canonicalCocycle L_end o)).sum =
        linkLeeDiff L_end b_end := by
    have h_diff_bend : linkLeeDiff L_end b_end =
        (-1 : ℚ) • (c₁ • linkLeeDiff L_end w_pos + c₂ • linkLeeDiff L_end w_neg +
          linkLeeDiff L_end (Φ_S b₀)) := by
      dsimp only [b_end]
      rw [h_diff_smul, h_diff_add, h_diff_add, h_diff_smul, h_diff_smul]
    rw [h_diff_bend]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coeffs_end, ↓reduceIte, Ne.symm ho_ne]
    funext g'
    have hg' := congrFun h_apply g'
    dsimp only [o_pos, o_neg] at hg' ⊢
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hg' ⊢
    linarith
  have h_indep := (checkerboard_lee_canonical_basis L_end hLend_val).2
    [o_pos, o_neg] coeffs_end b_end
    (by simp [ho_ne])
    (by
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact ho_pos_val
      · exact ho_neg_val)
    hb_end_ch h_comb_eq
  have hc₁_mul : c₁ * cf_pos [] = 0 := by
    have h := h_indep o_pos (by simp)
    simpa [coeffs_end] using h
  have hc₂_mul : c₂ * cf_neg [] = 0 := by
    have h := h_indep o_neg (by simp)
    simpa [coeffs_end, Ne.symm ho_ne] using h
  exact hc_not_both_zero
    ⟨(mul_eq_zero.mp hc₁_mul).resolve_right hcf_pos_ne,
     (mul_eq_zero.mp hc₂_mul).resolve_right hcf_neg_ne⟩

