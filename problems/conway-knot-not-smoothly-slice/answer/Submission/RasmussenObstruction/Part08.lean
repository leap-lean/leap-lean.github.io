import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tail_align_and_midpoint_elimination : ∀ (polys₁ polys₂ : List (List R3)),
      RegularTriangleExpand polys₁ polys₂ →
      ∃ (polys₀ polys₂' : List (List R3))
        (hlen : polys₀.length = polys₂'.length)
        (i : Fin polys₀.length) (M : List R3) (A B C : R3),
        Relation.ReflTransGen SymAtomicRegularStep polys₁ polys₀ ∧
        Relation.ReflTransGen SymAtomicRegularStep polys₂ polys₂' ∧
        IsRegularPolygonalLink polys₀ ∧
        IsRegularPolygonalLink polys₂' ∧
        1 ≤ M.length ∧
        polys₀[i.val]'i.isLt = M ++ [A, C] ∧
        polys₂'[i.val]'(hlen ▸ i.isLt) = M ++ [A, B, C] ∧
        (∀ j : Fin polys₀.length, j ≠ i →
          polys₀[j.val]'j.isLt = polys₂'[j.val]'(hlen ▸ j.isLt) ∧
          ¬ AllMidpointsCollinear (polys₀[j.val]'j.isLt)) ∧
        det2XY A B C ≠ 0 ∧
        plPolyImage (polys₀[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C ∧
        (∀ j : Fin polys₀.length, j ≠ i →
          Disjoint (plPolyImage (polys₀[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) :=
by
  have rotPoly_zero : ∀ P : List R3, rotPoly P 0 = P := by
    intro P
    simp [rotPoly]

  have rotPoly_append_len : ∀ U V : List R3, rotPoly (U ++ V) U.length = V ++ U := by
    intro U V
    unfold rotPoly
    rw [List.drop_left' rfl, List.take_left' rfl]

  have unrot_rotPoly : ∀ (P : List R3) (k : ℕ),
      rotPoly (rotPoly P k) (P.length - k) = P := by
    intro P k
    have hdrop_len : (P.drop k).length = P.length - k := by simp
    change rotPoly (P.drop k ++ P.take k) (P.length - k) = P
    rw [← hdrop_len, rotPoly_append_len, List.take_append_drop]

  intro polys₁ polys₂ hExp
  rcases hExp with ⟨hReg₁, hReg₂, hlen₁₂, i₁, hOther₁₂, L₁, A, B, C, L₂,
    hP₁, hP₂, hDet, hInt₁, hDisj₁⟩

  set M : List R3 := L₂ ++ L₁
  have hM_len : 1 ≤ M.length := by
    have hS : IsSimplePoly (polys₁[i₁.val]'i₁.isLt) :=
      hReg₁.1.2.1 _ (List.getElem_mem i₁.isLt)
    have h3 : 3 ≤ (polys₁[i₁.val]'i₁.isLt).length := hS.1
    rw [hP₁] at h3
    simp only [M, List.length_append, List.length_cons, List.length_nil] at h3 ⊢
    omega

  have hABC_fin : ({A, B, C} : Set R3).Finite :=
    Set.Finite.insert A (Set.Finite.insert B (Set.finite_singleton C))
  have hK_compact : IsCompact (convexHull ℝ ({A, B, C} : Set R3)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) hABC_fin
  set K_avoid : Set R3 := convexHull ℝ ({A, B, C} : Set R3)

  
  let rot_init₁ : Fin polys₁.length → ℕ := fun c =>
    if c.val = i₁.val then L₁.length + 2 else 0
  let rot_init₂ : Fin polys₂.length → ℕ := fun c =>
    if c.val = i₁.val then L₁.length + 3 else 0
  obtain ⟨hReg_a₀, hImg_a₀, hCh_a₀⟩ := cyclic_shift_multi_rotation polys₁ rot_init₁ hReg₁
  obtain ⟨hReg_b₀, _, hCh_b₀⟩ := cyclic_shift_multi_rotation polys₂ rot_init₂ hReg₂
  set L_a₀ := rotLink polys₁ rot_init₁
  set L_b₀ := rotLink polys₂ rot_init₂
  have hlen₀ : L_a₀.length = L_b₀.length := by
    simp [L_a₀, L_b₀, rotLink, hlen₁₂]
  let i₀ : Fin L_a₀.length := ⟨i₁.val, by simp [L_a₀, rotLink]⟩

  have hPa₀ : L_a₀[i₀.val]'i₀.isLt = M ++ [A, C] := by
    have hget : L_a₀[i₀.val]'i₀.isLt = rotPoly (polys₁[i₁.val]'i₁.isLt) (L₁.length + 2) := by
      simp [L_a₀, rotLink, i₀, rot_init₁]
    rw [hget, hP₁]
    have hlenU : (L₁ ++ [A, C]).length = L₁.length + 2 := by simp
    rw [← hlenU, rotPoly_append_len]
    simp [M, List.append_assoc]

  have hPb₀ : L_b₀[i₀.val]'(hlen₀ ▸ i₀.isLt) = M ++ [A, B, C] := by
    have hi₂ : i₁.val < polys₂.length := hlen₁₂ ▸ i₁.isLt
    have hget : L_b₀[i₀.val]'(hlen₀ ▸ i₀.isLt) =
        rotPoly (polys₂[i₁.val]'hi₂) (L₁.length + 3) := by
      simp [L_b₀, rotLink, i₀, rot_init₂]
    rw [hget, hP₂]
    have hlenU : (L₁ ++ [A, B, C]).length = L₁.length + 3 := by simp
    rw [← hlenU, rotPoly_append_len]
    simp [M, List.append_assoc]

  have hOther₀ : ∀ j : Fin L_a₀.length, j ≠ i₀ →
      L_a₀[j.val]'j.isLt = L_b₀[j.val]'(hlen₀ ▸ j.isLt) := by
    intro j hj
    have hj_ne : j.val ≠ i₁.val := fun heq => hj (Fin.ext heq)
    have hj₁ : j.val < polys₁.length := by simpa [L_a₀, rotLink] using j.isLt
    have hj₂ : j.val < polys₂.length := hlen₁₂ ▸ hj₁
    have h1 : L_a₀[j.val]'j.isLt = polys₁[j.val]'hj₁ := by
      simp [L_a₀, rotLink, rot_init₁, hj_ne, rotPoly_zero]
    have h2 : L_b₀[j.val]'(hlen₀ ▸ j.isLt) = polys₂[j.val]'hj₂ := by
      simp [L_b₀, rotLink, rot_init₂, hj_ne, rotPoly_zero]
    rw [h1, h2]
    exact hOther₁₂ ⟨j.val, hj₁⟩ (fun heq => hj_ne (congrArg Fin.val heq))

  have hInt₀ : plPolyImage (L_a₀[i₀.val]'i₀.isLt) ∩ K_avoid = segment ℝ A C := by
    have himg : plPolyImage (L_a₀[i₀.val]'i₀.isLt) = plPolyImage (polys₁[i₁.val]'i₁.isLt) :=
      hImg_a₀ i₁
    rw [himg]
    exact hInt₁

  have hDisj₀ : ∀ j : Fin L_a₀.length, j ≠ i₀ →
      Disjoint (plPolyImage (L_a₀[j.val]'j.isLt)) K_avoid := by
    intro j hj
    let j₁ : Fin polys₁.length := ⟨j.val, by simpa [L_a₀, rotLink] using j.isLt⟩
    have himg : plPolyImage (L_a₀[j.val]'j.isLt) = plPolyImage (polys₁[j₁.val]'j₁.isLt) :=
      hImg_a₀ j₁
    rw [himg]
    exact hDisj₁ j₁ (fun heq => by
      have hv := congrArg Fin.val heq
      exact hj (Fin.ext hv))

  
  classical
  let badFinset : ∀ (L : List (List R3)), Fin L.length → Finset (Fin L.length) :=
    fun L i => Finset.univ.filter (fun c : Fin L.length =>
      c ≠ i ∧ AllMidpointsCollinear (L[c.val]'c.isLt))

  have elim_bad : ∀ (b : ℕ) (L_a L_b : List (List R3)) (hlen : L_a.length = L_b.length)
      (i : Fin L_a.length),
      IsRegularPolygonalLink L_a →
      IsRegularPolygonalLink L_b →
      L_a[i.val]'i.isLt = M ++ [A, C] →
      L_b[i.val]'(hlen ▸ i.isLt) = M ++ [A, B, C] →
      (∀ j : Fin L_a.length, j ≠ i → L_a[j.val]'j.isLt = L_b[j.val]'(hlen ▸ j.isLt)) →
      plPolyImage (L_a[i.val]'i.isLt) ∩ K_avoid = segment ℝ A C →
      (∀ j : Fin L_a.length, j ≠ i → Disjoint (plPolyImage (L_a[j.val]'j.isLt)) K_avoid) →
      (badFinset L_a i).card ≤ b →
      ∃ (polys₀ polys₂' : List (List R3))
        (hlen' : polys₀.length = polys₂'.length)
        (i' : Fin polys₀.length),
        Relation.ReflTransGen SymAtomicRegularStep L_a polys₀ ∧
        Relation.ReflTransGen SymAtomicRegularStep L_b polys₂' ∧
        IsRegularPolygonalLink polys₀ ∧
        IsRegularPolygonalLink polys₂' ∧
        polys₀[i'.val]'i'.isLt = M ++ [A, C] ∧
        polys₂'[i'.val]'(hlen' ▸ i'.isLt) = M ++ [A, B, C] ∧
        (∀ j : Fin polys₀.length, j ≠ i' →
          polys₀[j.val]'j.isLt = polys₂'[j.val]'(hlen' ▸ j.isLt) ∧
          ¬ AllMidpointsCollinear (polys₀[j.val]'j.isLt)) ∧
        plPolyImage (polys₀[i'.val]'i'.isLt) ∩ K_avoid = segment ℝ A C ∧
        (∀ j : Fin polys₀.length, j ≠ i' →
          Disjoint (plPolyImage (polys₀[j.val]'j.isLt)) K_avoid) := by
    intro b
    induction b with
    | zero =>
        intro L_a L_b hlen i hReg_a hReg_b hPa hPb hOther hInt hDisj hcard
        have hemp : badFinset L_a i = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        refine ⟨L_a, L_b, hlen, i, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
          hReg_a, hReg_b, hPa, hPb, ?_, hInt, hDisj⟩
        intro j hj
        refine ⟨hOther j hj, ?_⟩
        intro hCol
        have hmem : j ∈ badFinset L_a i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hCol⟩
        simp [hemp] at hmem
    | succ k ih =>
        intro L_a L_b hlen i hReg_a hReg_b hPa hPb hOther hInt hDisj hcard
        by_cases hne : (badFinset L_a i).Nonempty
        · rcases hne with ⟨c₀, hc₀_mem⟩
          obtain ⟨_, hc₀_ne, hc₀_col⟩ := Finset.mem_filter.mp hc₀_mem
          obtain ⟨c_star, rot₁, rot₂, W_prev, U_s, V_s, P_suf,
            hc_star_ne, hc_star_col, hPsuf_len, hRot_cstar, hRot₂_cstar,
            hRot₁_other, hRot₂_other⟩ :=
            collinear_midpoints_unblocked_edge L_a L_b hlen i hReg_a hReg_b hOther
              ⟨c₀, hc₀_ne, hc₀_col⟩
          have hc_star_mem : c_star ∈ badFinset L_a i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c_star, hc_star_ne, hc_star_col⟩

          obtain ⟨hReg_X₁, hImg_X₁, hCh_X₁⟩ := cyclic_shift_multi_rotation L_a rot₁ hReg_a
          obtain ⟨hReg_X₂, _, hCh_X₂⟩ := cyclic_shift_multi_rotation L_b rot₂ hReg_b
          set X₁ := rotLink L_a rot₁
          set X₂ := rotLink L_b rot₂
          have hlen_X : X₁.length = X₂.length := by
            simp [X₁, X₂, rotLink, hlen]
          let c_star_X : Fin X₁.length := ⟨c_star.val, by simp [X₁, rotLink]⟩

          have hX₁_cstar : X₁[c_star_X.val]'c_star_X.isLt = [W_prev, U_s, V_s] ++ P_suf := by
            simpa [X₁, rotLink, c_star_X] using hRot_cstar

          have hX₂_cstar :
              X₂[c_star_X.val]'(hlen_X ▸ c_star_X.isLt) = [W_prev, U_s, V_s] ++ P_suf := by
            have hget : X₂[c_star_X.val]'(hlen_X ▸ c_star_X.isLt) =
                rotPoly (L_b[c_star.val]'(hlen ▸ c_star.isLt))
                  (rot₂ ⟨c_star.val, hlen ▸ c_star.isLt⟩) := by
              simp [X₂, rotLink, c_star_X]
            rw [hget, hRot₂_cstar, ← hOther c_star hc_star_ne]
            exact hRot_cstar

          have hDisj_cstar : Disjoint (plPolyImage ([W_prev, U_s, V_s] ++ P_suf)) K_avoid := by
            rw [← hX₁_cstar]
            have himg : plPolyImage (X₁[c_star_X.val]'c_star_X.isLt) =
                plPolyImage (L_a[c_star.val]'c_star.isLt) := hImg_X₁ c_star
            rw [himg]
            exact hDisj c_star hc_star_ne

          have hMid_X₁ : ∀ c : Fin X₁.length, c ≠ c_star_X →
              polyEdgeMid2D (X₁[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s) := by
            intro c hc
            let c_a : Fin L_a.length := ⟨c.val, by simpa [X₁, rotLink] using c.isLt⟩
            have hca_ne : c_a ≠ c_star := fun heq => by
              have hv := congrArg Fin.val heq
              exact hc (Fin.ext hv)
            have hget : X₁[c.val]'c.isLt = rotPoly (L_a[c_a.val]'c_a.isLt) (rot₁ c_a) := by
              simp [X₁, rotLink, c_a]
            rw [hget]
            exact (hRot₁_other c_a hca_ne).2

          have hMid_X₂ : ∀ c : Fin X₂.length, c.val ≠ c_star_X.val →
              polyEdgeMid2D (X₂[c.val]'c.isLt) 0 ∉ segment ℝ (projXY U_s) (projXY V_s) := by
            intro c hc
            let c_b : Fin L_b.length := ⟨c.val, by simpa [X₂, rotLink] using c.isLt⟩
            have hget : X₂[c.val]'c.isLt = rotPoly (L_b[c_b.val]'c_b.isLt) (rot₂ c_b) := by
              simp [X₂, rotLink, c_b]
            rw [hget]
            exact (hRot₂_other c_b hc).2

          obtain ⟨M_s, hStep_Y₁, hStep_Y₂, hReg_Y₁, hReg_Y₂, hNotCol_Pnew, hDisj_Pnew⟩ :=
            simultaneous_preserving_tri_midpoint_nudge X₁ X₂ hlen_X c_star_X W_prev U_s V_s P_suf
              K_avoid hReg_X₁ hReg_X₂ hPsuf_len hK_compact hX₁_cstar hX₂_cstar hDisj_cstar
              hMid_X₁ hMid_X₂
          set P_new : List R3 := [W_prev, U_s, M_s, V_s] ++ P_suf
          set Y₁ := X₁.set c_star_X.val P_new
          set Y₂ := X₂.set c_star_X.val P_new

          have hY₁_len : Y₁.length = L_a.length := by simp [Y₁, X₁, rotLink]
          have hY₂_len : Y₂.length = L_b.length := by simp [Y₂, X₂, rotLink]
          let unrot₁ : Fin Y₁.length → ℕ := fun c =>
            if c.val = c_star.val then 0
            else
              let c_a : Fin L_a.length := ⟨c.val, hY₁_len ▸ c.isLt⟩
              (L_a[c_a.val]'c_a.isLt).length - rot₁ c_a
          let unrot₂ : Fin Y₂.length → ℕ := fun c =>
            if c.val = c_star.val then 0
            else
              let c_b : Fin L_b.length := ⟨c.val, hY₂_len ▸ c.isLt⟩
              (L_b[c_b.val]'c_b.isLt).length - rot₂ c_b
          obtain ⟨hReg_a', _, hCh_unrot₁⟩ := cyclic_shift_multi_rotation Y₁ unrot₁ hReg_Y₁
          obtain ⟨hReg_b', _, hCh_unrot₂⟩ := cyclic_shift_multi_rotation Y₂ unrot₂ hReg_Y₂
          set L_a' := rotLink Y₁ unrot₁
          set L_b' := rotLink Y₂ unrot₂

          have hLa'_len : L_a'.length = L_a.length := by simp [L_a', rotLink, hY₁_len]
          have hLb'_len : L_b'.length = L_b.length := by simp [L_b', rotLink, hY₂_len]
          have hlen_ab' : L_a'.length = L_b'.length := by rw [hLa'_len, hLb'_len, hlen]
          let i' : Fin L_a'.length := ⟨i.val, hLa'_len.symm ▸ i.isLt⟩

          have hLa'_cstar : ∀ (c : Fin L_a'.length), c.val = c_star.val →
              L_a'[c.val]'c.isLt = P_new := by
            intro c hce
            have hcY : c.val < Y₁.length := by simpa [L_a', rotLink] using c.isLt
            have hget : L_a'[c.val]'c.isLt = rotPoly (Y₁[c.val]'hcY) 0 := by
              simp [L_a', rotLink, unrot₁, hce]
            rw [hget, rotPoly_zero]
            simp [Y₁, c_star_X, hce]

          have hLb'_cstar : ∀ (c : Fin L_b'.length), c.val = c_star.val →
              L_b'[c.val]'c.isLt = P_new := by
            intro c hce
            have hcY : c.val < Y₂.length := by simpa [L_b', rotLink] using c.isLt
            have hget : L_b'[c.val]'c.isLt = rotPoly (Y₂[c.val]'hcY) 0 := by
              simp [L_b', rotLink, unrot₂, hce]
            rw [hget, rotPoly_zero]
            simp [Y₂, c_star_X, hce]

          have hLa'_ne : ∀ (c : Fin L_a'.length), c.val ≠ c_star.val →
              L_a'[c.val]'c.isLt = L_a[c.val]'(hLa'_len ▸ c.isLt) := by
            intro c hcne
            have hcY : c.val < Y₁.length := by simpa [L_a', rotLink] using c.isLt
            have hcX : c.val < X₁.length := by simpa [Y₁] using hcY
            let c_a : Fin L_a.length := ⟨c.val, hLa'_len ▸ c.isLt⟩
            have hne_symm : c_star_X.val ≠ c.val := Ne.symm hcne
            have hY_eq : Y₁[c.val]'hcY = rotPoly (L_a[c_a.val]'c_a.isLt) (rot₁ c_a) := by
              simp [Y₁, List.getElem_set_ne hne_symm, X₁, rotLink, c_a]
            have hget : L_a'[c.val]'c.isLt =
                rotPoly (Y₁[c.val]'hcY) ((L_a[c_a.val]'c_a.isLt).length - rot₁ c_a) := by
              simp [L_a', rotLink, unrot₁, hcne, c_a]
            rw [hget, hY_eq, unrot_rotPoly]

          have hLb'_ne : ∀ (c : Fin L_b'.length), c.val ≠ c_star.val →
              L_b'[c.val]'c.isLt = L_b[c.val]'(hLb'_len ▸ c.isLt) := by
            intro c hcne
            have hcY : c.val < Y₂.length := by simpa [L_b', rotLink] using c.isLt
            have hcX : c.val < X₂.length := by simpa [Y₂] using hcY
            let c_b : Fin L_b.length := ⟨c.val, hLb'_len ▸ c.isLt⟩
            have hne_symm : c_star_X.val ≠ c.val := Ne.symm hcne
            have hY_eq : Y₂[c.val]'hcY = rotPoly (L_b[c_b.val]'c_b.isLt) (rot₂ c_b) := by
              simp [Y₂, List.getElem_set_ne hne_symm, X₂, rotLink, c_b]
            have hget : L_b'[c.val]'c.isLt =
                rotPoly (Y₂[c.val]'hcY) ((L_b[c_b.val]'c_b.isLt).length - rot₂ c_b) := by
              simp [L_b', rotLink, unrot₂, hcne, c_b]
            rw [hget, hY_eq, unrot_rotPoly]

          have hi'_ne_cstar : i'.val ≠ c_star.val := fun heq => hc_star_ne (Fin.ext heq.symm)

          have hPa' : L_a'[i'.val]'i'.isLt = M ++ [A, C] := by
            rw [hLa'_ne i' hi'_ne_cstar]
            exact hPa

          have hPb' : L_b'[i'.val]'(hlen_ab' ▸ i'.isLt) = M ++ [A, B, C] := by
            let i_b' : Fin L_b'.length := ⟨i'.val, hlen_ab' ▸ i'.isLt⟩
            have h1 : L_b'[i'.val]'(hlen_ab' ▸ i'.isLt) = L_b'[i_b'.val]'i_b'.isLt := rfl
            rw [h1, hLb'_ne i_b' hi'_ne_cstar]
            exact hPb

          have hOther' : ∀ j : Fin L_a'.length, j ≠ i' →
              L_a'[j.val]'j.isLt = L_b'[j.val]'(hlen_ab' ▸ j.isLt) := by
            intro j hj
            let j_b' : Fin L_b'.length := ⟨j.val, hlen_ab' ▸ j.isLt⟩
            by_cases hje : j.val = c_star.val
            · rw [hLa'_cstar j hje, show L_b'[j.val]'(hlen_ab' ▸ j.isLt) = P_new from
                hLb'_cstar j_b' hje]
            · rw [hLa'_ne j hje, show L_b'[j.val]'(hlen_ab' ▸ j.isLt) =
                  L_b[j.val]'(hLb'_len ▸ j_b'.isLt) from hLb'_ne j_b' hje]
              exact hOther ⟨j.val, hLa'_len ▸ j.isLt⟩ (fun heq => by
                have hv := congrArg Fin.val heq
                exact hj (Fin.ext hv))

          have hInt' : plPolyImage (L_a'[i'.val]'i'.isLt) ∩ K_avoid = segment ℝ A C := by
            rw [hLa'_ne i' hi'_ne_cstar]
            exact hInt

          have hDisj' : ∀ j : Fin L_a'.length, j ≠ i' →
              Disjoint (plPolyImage (L_a'[j.val]'j.isLt)) K_avoid := by
            intro j hj
            by_cases hje : j.val = c_star.val
            · rw [hLa'_cstar j hje]
              exact hDisj_Pnew
            · rw [hLa'_ne j hje]
              exact hDisj ⟨j.val, hLa'_len ▸ j.isLt⟩ (fun heq => by
                have hv := congrArg Fin.val heq
                exact hj (Fin.ext hv))

          have hcard' : (badFinset L_a' i').card ≤ k := by
            let φ : Fin L_a'.length → Fin L_a.length := fun c => ⟨c.val, hLa'_len ▸ c.isLt⟩
            have hφ_inj : Function.Injective φ := fun x y hxy => by
              have hv := congrArg Fin.val hxy
              exact Fin.ext hv
            have hsub : (badFinset L_a' i').image φ ⊆ (badFinset L_a i).erase c_star := by
              intro d hd
              rcases Finset.mem_image.mp hd with ⟨c, hc_mem, rfl⟩
              obtain ⟨_, hc_ne_i, hc_col⟩ := Finset.mem_filter.mp hc_mem
              have hc_ne_cstar : c.val ≠ c_star.val := by
                intro hce
                rw [hLa'_cstar c hce] at hc_col
                exact hNotCol_Pnew hc_col
              refine Finset.mem_erase.mpr ⟨fun heq => hc_ne_cstar (congrArg Fin.val heq), ?_⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro heq
                have hv := congrArg Fin.val heq
                exact hc_ne_i (Fin.ext hv)
              · simpa [φ, ← hLa'_ne c hc_ne_cstar] using hc_col
            have h1 : (badFinset L_a' i').card = ((badFinset L_a' i').image φ).card :=
              (Finset.card_image_of_injective _ hφ_inj).symm
            have h2 : ((badFinset L_a' i').image φ).card ≤ ((badFinset L_a i).erase c_star).card :=
              Finset.card_le_card hsub
            have h3 : ((badFinset L_a i).erase c_star).card = (badFinset L_a i).card - 1 :=
              Finset.card_erase_of_mem hc_star_mem
            have hpos : 1 ≤ (badFinset L_a i).card :=
              Finset.card_pos.mpr ⟨c_star, hc_star_mem⟩
            omega

          have hCh_step₁ : Relation.ReflTransGen SymAtomicRegularStep L_a L_a' :=
            Relation.ReflTransGen.trans hCh_X₁
              (Relation.ReflTransGen.trans
                (Relation.ReflTransGen.single (Or.inl hStep_Y₁)) hCh_unrot₁)
          have hCh_step₂ : Relation.ReflTransGen SymAtomicRegularStep L_b L_b' :=
            Relation.ReflTransGen.trans hCh_X₂
              (Relation.ReflTransGen.trans
                (Relation.ReflTransGen.single (Or.inl hStep_Y₂)) hCh_unrot₂)

          obtain ⟨polys₀, polys₂', hlen_f, i_f, hCh_f₁, hCh_f₂,
            hReg_f₁, hReg_f₂, hPf₁, hPf₂, hOther_f, hInt_f, hDisj_f⟩ :=
            ih L_a' L_b' hlen_ab' i' hReg_a' hReg_b' hPa' hPb' hOther' hInt' hDisj' hcard'
          exact ⟨polys₀, polys₂', hlen_f, i_f,
            Relation.ReflTransGen.trans hCh_step₁ hCh_f₁,
            Relation.ReflTransGen.trans hCh_step₂ hCh_f₂,
            hReg_f₁, hReg_f₂, hPf₁, hPf₂, hOther_f, hInt_f, hDisj_f⟩
        · have hemp : badFinset L_a i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          exact ih L_a L_b hlen i hReg_a hReg_b hPa hPb hOther hInt hDisj (by simp [hemp])

  obtain ⟨polys₀, polys₂', hlen_out, i_out, hCh_elim₁, hCh_elim₂,
    hReg_out₁, hReg_out₂, hP_out₁, hP_out₂, hOther_out, hInt_out, hDisj_out⟩ :=
    elim_bad (badFinset L_a₀ i₀).card L_a₀ L_b₀ hlen₀ i₀
      hReg_a₀ hReg_b₀ hPa₀ hPb₀ hOther₀ hInt₀ hDisj₀ le_rfl

  exact ⟨polys₀, polys₂', hlen_out, i_out, M, A, B, C,
    Relation.ReflTransGen.trans hCh_a₀ hCh_elim₁,
    Relation.ReflTransGen.trans hCh_b₀ hCh_elim₂,
    hReg_out₁, hReg_out₂, hM_len, hP_out₁, hP_out₂, hOther_out,
    hDet, hInt_out, hDisj_out⟩


theorem cyclic_shift_and_bg_midpoint_align : (∀ (L : List (List R3)) (i : Fin L.length) (pre suf : List R3),
      IsRegularPolygonalLink L →
      L[i.val]'i.isLt = pre ++ suf →
      IsRegularPolygonalLink (L.set i.val (suf ++ pre)) ∧
      (∀ j : Fin L.length,
        plPolyImage ((L.set i.val (suf ++ pre))[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) =
          plPolyImage (L[j.val]'j.isLt)) ∧
      Relation.ReflTransGen SymAtomicRegularStep L (L.set i.val (suf ++ pre)) ∧
      Relation.ReflTransGen SymAtomicRegularStep (L.set i.val (suf ++ pre)) L) ∧
    (∀ (polys : List (List R3)) (i : Fin polys.length) (U W V : R3),
      IsRegularPolygonalLink polys →
      det2XY U W V ≠ 0 →
      (∀ c : Fin polys.length, c ≠ i → ¬ AllMidpointsCollinear (polys[c.val]'c.isLt)) →
      ∃ (polys_al : List (List R3)) (hlen : polys_al.length = polys.length) (τ_mid : ℝ),
        0 < τ_mid ∧
        IsRegularPolygonalLink polys_al ∧
        polys_al[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) = polys[i.val]'i.isLt ∧
        (∀ j : Fin polys.length,
          plPolyImage (polys_al[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)) =
            plPolyImage (polys[j.val]'j.isLt)) ∧
        (∀ c : Fin polys_al.length, c.val ≠ i.val →
          let Pc := polys_al[c.val]'c.isLt
          let a := projXY (Pc.getD 0 0)
          let b := projXY (Pc.getD 1 0)
          baryCoordB (projXY U) (projXY W) (projXY V) ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉
            Set.Icc (0 : ℝ) τ_mid) ∧
        Relation.ReflTransGen SymAtomicRegularStep polys polys_al ∧
        (∀ P_new : List R3,
          IsRegularPolygonalLink (polys_al.set i.val P_new) →
          IsRegularPolygonalLink (polys.set i.val P_new) ∧
          Relation.ReflTransGen SymAtomicRegularStep
            (polys_al.set i.val P_new) (polys.set i.val P_new))) :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have getElem_congr_list : ∀ {A B : List (List R3)} (h : A = B) (k : ℕ)
      (hkA : k < A.length) (hkB : k < B.length),
      A[k]'hkA = B[k]'hkB := by
    intro A B h k hkA hkB
    subst h
    rfl

  have set_set_same : ∀ (A : List (List R3)) (k : ℕ) (x y : List R3),
      (A.set k x).set k y = A.set k y := by
    intro A k x y
    apply List.ext_getElem (by simp)
    intro n hn₁ hn₂
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]

  have set_self_eq : ∀ (A : List (List R3)) (k : ℕ) (hk : k < A.length) (x : List R3),
      A[k]'hk = x → A.set k x = A := by
    intro A k hk x hx
    apply List.ext_getElem (by simp)
    intro n hn₁ hn₂
    by_cases hkn : k = n
    · subst hkn; simpa using hx.symm
    · simp [hkn]

  have sym_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SymAtomicRegularStep X Y →
      Relation.ReflTransGen SymAtomicRegularStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hbc.symm) ih

  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
      (vs ++ [v]).getD (m % (vs.length + 1)) 0 =
        (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
    intro v vs m
    set n := vs.length + 1
    have h1 : m % n < (vs ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.mod_lt m (Nat.succ_pos vs.length)
    have h2 : (m + 1) % n < (v :: vs).length :=
      Nat.mod_lt (m + 1) (Nat.succ_pos vs.length)
    rw [← getElem_eq_getD_zero _ _ h1, ← getElem_eq_getD_zero _ _ h2]
    by_cases hr : m % n < vs.length
    · have hmod1 : (m + 1) % n = m % n + 1 := by
        rw [← Nat.mod_add_mod m n 1, Nat.mod_eq_of_lt (by omega : m % n + 1 < n)]
      simp only [List.getElem_append_left hr, hmod1, List.getElem_cons_succ]
    · have hr_eq : m % n = vs.length := by
        have := Nat.mod_lt m (show 0 < n by omega)
        omega
      have hmod1 : (m + 1) % n = 0 := by
        rw [← Nat.mod_add_mod m n 1, hr_eq]
        exact Nat.mod_self n
      simp only [hr_eq, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
        List.getElem_cons_zero, hmod1]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  let shiftParam : ℕ → ℝ → ℝ := fun n s =>
    if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
  let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
    if 1 ≤ t then t - 1 else t - 1 + (n : ℝ)

  have shiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn s ⟨hs0, hsn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [shiftParam]
    split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩

  have unshiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn t ⟨ht0, htn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [unshiftParam]
    split_ifs with hle <;> exact ⟨by linarith, by linarith⟩

  have unshift_shift : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n (shiftParam n s) = s := by
    intro n hn s ⟨hs0, hsn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shift_unshift : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n (unshiftParam n t) = t := by
    intro n hn t ⟨ht0, htn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shiftParam_nat : ∀ {n : ℕ} (k : ℕ), k < n →
      shiftParam n (k : ℝ) = (((k + 1) % n : ℕ) : ℝ) := by
    intro n k hk
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk1_r : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk1
      rw [if_pos hk1_r, Nat.mod_eq_of_lt hk1]
      push_cast
      ring
    · have hkeq : k + 1 = n := by omega
      have hnot : ¬ ((k : ℝ) + 1 < (n : ℝ)) := by
        have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        linarith
      rw [if_neg hnot, hkeq, Nat.mod_self]
      have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      simp [this]

  have shiftParam_Ioo : ∀ {n : ℕ} (k : ℕ), k < n → ∀ {s : ℝ},
      s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) →
      shiftParam n s ∈
        Set.Ioo (((k + 1) % n : ℕ) : ℝ) ((((k + 1) % n : ℕ) : ℝ) + 1) := by
    intro n k hk s ⟨hlo, hhi⟩
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      rw [if_pos (by linarith), Nat.mod_eq_of_lt hk1]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have hkeq : k + 1 = n := by omega
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      rw [if_neg (by linarith), hkeq, Nat.mod_self]
      push_cast
      exact ⟨by linarith, by linarith⟩

  have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
      plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
    intro v vs s hs
    set n := vs.length + 1
    have hlen₂ : (vs ++ [v]).length = n := by simp [n]
    have hlen₁ : (v :: vs).length = n := by simp [n]
    have hn_ne₂ : (vs ++ [v]).length ≠ 0 := by omega
    have hn_ne₁ : (v :: vs).length ≠ 0 := by omega
    have hs_mem₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by simpa [hlen₂] using hs
    have hsh_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem (by omega) hs
    have hsh_mem₁ : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      simpa [hlen₁] using hsh_mem
    rw [plCurve_Ico_eq (vs ++ [v]) hn_ne₂ s hs_mem₂,
        plCurve_Ico_eq (v :: vs) hn_ne₁ (shiftParam n s) hsh_mem₁]
    have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hz_lt : Int.floor s < (n : ℤ) := by
      rw [Int.floor_lt]
      simpa using hs.2
    set k : ℕ := (Int.floor s).toNat
    have hk_cast_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
    have hk_lt : k < n := by omega
    have hk_le_s : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    have hs_lt_k1 : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    dsimp only [shiftParam]
    by_cases hlt : s + 1 < (n : ℝ)
    · rw [if_pos hlt]
      have hfl1 : (Int.floor (s + 1)).toNat = k + 1 := by
        rw [Int.floor_add_one, ← hk_cast_z]
        omega
      have hα : s + 1 - (((Int.floor (s + 1)).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hfl1]
        push_cast
        ring
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1)).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs k
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1)).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs (k + 1)
      rw [hα, hv0, hv1]
    · rw [if_neg hlt]
      have hkeq : k + 1 = n := by
        by_contra hne
        have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        linarith
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨by linarith, by linarith⟩
      have hnat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by simp [hfl0]
      have hα : s + 1 - (n : ℝ) - (((Int.floor (s + 1 - (n : ℝ))).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hnat0]
        simp only [Nat.cast_zero, sub_zero]
        linarith
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1 - (n : ℝ))).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, ← hkeq]
        have h := getD_cyclicShift_mod v vs k
        simpa only [n, hkeq, Nat.mod_self, Nat.zero_mod] using h
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1 - (n : ℝ))).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, hkeq, Nat.mod_self]
        simpa only [n, Nat.zero_mod, Nat.zero_add] using getD_cyclicShift_mod v vs 0
      rw [hα, hv0, hv1]

  have single_cyclic_shift : ∀ (A : List (List R3)) (i : Fin A.length) (v : R3) (vs : List R3),
      IsRegularPolygonalLink A →
      A[i.val]'i.isLt = v :: vs →
      IsRegularPolygonalLink (A.set i.val (vs ++ [v])) ∧
      (∀ j : Fin A.length,
        plPolyImage ((A.set i.val (vs ++ [v]))[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) =
          plPolyImage (A[j.val]'j.isLt)) ∧
      AtomicRegularStep A (A.set i.val (vs ++ [v])) := by
    intro A i v vs hRegA hAi
    let B := A.set i.val (vs ++ [v])
    have hlen : A.length = B.length := List.length_set.symm
    have hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt) := by
      intro j hj
      have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [B, hne]
    have hBi : B[i.val]'(hlen ▸ i.isLt) = vs ++ [v] := by simp [B]
    have hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt)) :=
      ⟨v, vs, hAi, hBi⟩
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen_comp : ∀ j : Fin B.length,
        (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
      intro j
      by_cases hj : j.val = i.val
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        simp [hA_eq, hB_eq]
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
    have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
    let Φ : Fin B.length → ℝ → ℝ := fun j s =>
      if j.val = i.val then shiftParam n s else s
    let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
      if j.val = i.val then unshiftParam n t else t
    have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        simpa [hA_eq] using shiftParam_mem hn1 hs'
      · simpa [hlen_comp j] using hs
    have hΦ_inv_mem : ∀ (j : Fin A.length) {t : ℝ},
        t ∈ Set.Ico (0 : ℝ) ((A[j.val]'j.isLt).length : ℝ) →
        Φ_inv j t ∈ Set.Ico (0 : ℝ) ((B[j.val]'(hlen ▸ j.isLt)).length : ℝ) := by
      intro j t ht
      dsimp only [Φ_inv]
      split_ifs with hj
      · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hA_eq : (A[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_A
          simpa [hA_eq] using ht
        have hB_eq : (B[j.val]'(hlen ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_B
        simpa [hB_eq] using unshiftParam_mem hn1 ht'
      · have hne : j ≠ i := fun heq => hj (congrArg Fin.val heq)
        simpa [← hOther j hne] using ht
    have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
      intro j s hs
      dsimp only [Φ, Φ_inv]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        exact unshift_shift hn1 hs'
      · rfl
    have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        plCurve (B[j.val]'j.isLt) s =
          plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
        rw [hB_eq, hA_eq]
        exact plCurve_cyclicShift_Ico v vs s hs'
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hΦ_img : ∀ (j : Fin B.length),
        plPolyImage (B[j.val]'j.isLt) = plPolyImage (A[j.val]'(hlen.symm ▸ j.isLt)) := by
      intro j
      ext x
      simp only [plPolyImage, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Φ j s, hΦ_mem j hs, (hΦ_curve j hs).symm⟩
      · rintro ⟨t, ht, rfl⟩
        let jA : Fin A.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
        let s := Φ_inv jA t
        have hs : s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) := hΦ_inv_mem jA ht
        refine ⟨s, hs, ?_⟩
        rw [hΦ_curve j hs]
        have h_inv_r : Φ j s = t := by
          dsimp only [Φ, s, Φ_inv, jA]
          split_ifs with hj
          · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
              simpa [hA_eq] using ht
            exact shift_unshift hn1 ht'
          · rfl
        rw [h_inv_r]
    let κ : ∀ (j : Fin B.length), Fin (B[j.val]'j.isLt).length →
        Fin (A[j.val]'(hlen.symm ▸ j.isLt)).length := fun j k =>
      if _hj : j.val = i.val then
        ⟨(k.val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length,
          Nat.mod_lt _ (by rw [← hlen_comp j]; exact Nat.zero_lt_of_lt k.isLt)⟩
      else
        ⟨k.val, hlen_comp j ▸ k.isLt⟩
    have hκ_vert : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[k.val]'k.isLt =
          (A[j.val]'(hlen.symm ▸ j.isLt))[(κ j k).val]'(κ j k).isLt := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD kv 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hk_lt_n : kv < n := by simpa [kv, hB_eq, n] using k.isLt
        have hmod : kv % n = kv := Nat.mod_eq_of_lt hk_lt_n
        rw [hB_eq, hA_eq]
        simpa only [List.length_cons, n, hmod] using getD_cyclicShift_mod v vs kv
      · change (B[j.val]'j.isLt).getD kv 0 = (A[j.val]'(hlen.symm ▸ j.isLt)).getD kv 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_next : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[(k.val + 1) % (B[j.val]'j.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          (A[j.val]'(hlen.symm ▸ j.isLt))[((κ j k).val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κ j k).isLt)) := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD
            (((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length + 1) %
              (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hmod2 : ((kv + 1) % n + 1) % n = (kv + 1 + 1) % n := Nat.mod_add_mod (kv + 1) n 1
        rw [hB_eq, hA_eq]
        have hlen_app : (vs ++ [v]).length = n := by simp [n]
        have hlen_cons : (v :: vs).length = n := by simp [n]
        rw [hlen_app, hlen_cons, hmod2]
        exact getD_cyclicShift_mod v vs (kv + 1)
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i :=
          fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_param : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        ((κ j k).val : ℝ) = Φ j (k.val : ℝ) := by
      intro j k
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using (shiftParam_nat k.val hk_n).symm
      · rfl
    have hκ_Ioo : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length) {s : ℝ},
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        Φ j s ∈ Set.Ioo (((κ j k).val : ℝ)) (((κ j k).val : ℝ) + 1) := by
      intro j k s hs
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using shiftParam_Ioo k.val hk_n hs
      · exact hs
    have hRegB : IsRegularPolygonalLink B := by
      rcases hRegA with ⟨⟨hLen1, hSimpleA, hDisjA⟩, hNonVertA, hVertAvoidA, hTransA⟩
      refine ⟨⟨hlen ▸ hLen1, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
        let j : Fin B.length := ⟨m, hm⟩
        have hSA := hSimpleA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _)
        refine ⟨(hlen_comp j).symm ▸ hSA.1, ?_⟩
        intro s hs t ht heq
        rw [hΦ_curve j hs, hΦ_curve j ht] at heq
        have hΦ_eq := hSA.2 (Φ j s) (hΦ_mem j hs) (Φ j t) (hΦ_mem j ht) heq
        have hinv := congrArg (Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩) hΦ_eq
        rwa [hΦ_left j hs, hΦ_left j ht] at hinv
      · intro j₁ j₂ hjne
        rw [hΦ_img j₁, hΦ_img j₂]
        exact hDisjA ⟨j₁.val, hlen.symm ▸ j₁.isLt⟩ ⟨j₂.val, hlen.symm ▸ j₂.isLt⟩
          (fun heq => by
            have hv := congrArg Fin.val heq
            exact hjne (Fin.ext hv))
      · intro P hP k
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
        let j : Fin B.length := ⟨m, hm⟩
        rw [hκ_vert j k, hκ_next j k]
        exact hNonVertA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _) (κ j k)
      · intro a k b s hs hxy
        rw [hκ_vert a k, hΦ_curve b hs] at hxy
        obtain ⟨habA, hs_eq⟩ := hVertAvoidA
          ⟨a.val, hlen.symm ▸ a.isLt⟩ (κ a k)
          ⟨b.val, hlen.symm ▸ b.isLt⟩ (Φ b s) (hΦ_mem b hs) hxy
        have hab : a = b := by
          have hv := congrArg Fin.val habA
          exact Fin.ext hv
        subst hab
        rw [hκ_param a k] at hs_eq
        have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((B[a.val]'a.isLt).length : ℝ) :=
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
        have hinv := congrArg (Φ_inv ⟨a.val, hlen.symm ▸ a.isLt⟩) hs_eq.symm
        rw [hΦ_left a hs, hΦ_left a hk_mem] at hinv
        exact ⟨rfl, hinv.symm⟩
      · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
        have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((B[i₁.val]'i₁.isLt).length : ℝ) := by
          have hk₁_r : (k₁.val : ℝ) + 1 ≤ ((B[i₁.val]'i₁.isLt).length : ℝ) := by
            exact_mod_cast k₁.isLt
          exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_r⟩
        have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((B[i₂.val]'i₂.isLt).length : ℝ) := by
          have hk₂_r : (k₂.val : ℝ) + 1 ≤ ((B[i₂.val]'i₂.isLt).length : ℝ) := by
            exact_mod_cast k₂.isLt
          exact ⟨le_trans (Nat.cast_nonneg _) hs₂.1.le, lt_of_lt_of_le hs₂.2 hk₂_r⟩
        have hne' : (i₁.val, Φ i₁ s₁) ≠ (i₂.val, Φ i₂ s₂) := by
          intro heq
          apply hne
          have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
          subst hi_eq
          have hinv := congrArg (Φ_inv ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩) (Prod.mk.inj heq).2
          rw [hΦ_left i₁ hs₁_Ico, hΦ_left i₁ hs₂_Ico] at hinv
          exact Prod.ext rfl hinv
        rw [hΦ_curve i₁ hs₁_Ico, hΦ_curve i₂ hs₂_Ico] at hxy
        obtain ⟨hdet, h3⟩ := hTransA
          ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩ ⟨i₂.val, hlen.symm ▸ i₂.isLt⟩
          (κ i₁ k₁) (κ i₂ k₂)
          (Φ i₁ s₁) (hκ_Ioo i₁ k₁ hs₁)
          (Φ i₂ s₂) (hκ_Ioo i₂ k₂ hs₂)
          hne' hxy
        refine ⟨?_, ?_⟩
        · simpa only [hκ_vert i₁ k₁, hκ_next i₁ k₁, hκ_vert i₂ k₂, hκ_next i₂ k₂] using hdet
        · intro i₃ s₃ hs₃ hxy₃
          rw [hΦ_curve i₃ hs₃, hΦ_curve i₁ hs₁_Ico] at hxy₃
          rcases h3 ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩ (Φ i₃ s₃) (hΦ_mem i₃ hs₃) hxy₃ with
            ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
          · left
            have hi₃₁ : i₃ = i₁ := by
              have hv := congrArg Fin.val hi_eq
              exact Fin.ext hv
            subst hi₃₁
            have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
            rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₁_Ico] at hinv
            exact ⟨rfl, hinv⟩
          · right
            have hi₃₂ : i₃ = i₂ := by
              have hv := congrArg Fin.val hi_eq
              exact Fin.ext hv
            subst hi₃₂
            have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
            rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₂_Ico] at hinv
            exact ⟨rfl, hinv⟩
    refine ⟨hRegB, ?_, AtomicRegularStep.cyclicShift hRegA hRegB hlen i hOther hShift⟩
    intro j
    exact hΦ_img ⟨j.val, Nat.lt_of_lt_of_eq j.isLt List.length_set.symm⟩

  have hPart1 : ∀ (pre : List R3) (L : List (List R3)) (i : Fin L.length) (suf : List R3),
      IsRegularPolygonalLink L →
      L[i.val]'i.isLt = pre ++ suf →
      IsRegularPolygonalLink (L.set i.val (suf ++ pre)) ∧
      (∀ j : Fin L.length,
        plPolyImage ((L.set i.val (suf ++ pre))[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) =
          plPolyImage (L[j.val]'j.isLt)) ∧
      Relation.ReflTransGen SymAtomicRegularStep L (L.set i.val (suf ++ pre)) ∧
      Relation.ReflTransGen SymAtomicRegularStep (L.set i.val (suf ++ pre)) L := by
    intro pre
    induction pre with
    | nil =>
        intro L i suf hReg hLi
        have h_eq : L.set i.val (suf ++ []) = L := by
          rw [List.append_nil]
          exact set_self_eq L i.val i.isLt suf (by simpa using hLi)
        refine ⟨h_eq.symm ▸ hReg, ?_, ?_, ?_⟩
        · intro j
          rw [getElem_congr_list h_eq j.val (Nat.lt_of_lt_of_eq j.isLt List.length_set.symm) j.isLt]
        · rw [h_eq]
        · rw [h_eq]
    | cons v vs ih =>
        intro L i suf hReg hLi
        have hLi_cons : L[i.val]'i.isLt = v :: (vs ++ suf) := by
          simpa [List.cons_append] using hLi
        obtain ⟨hReg₁, hImg₁, hAtom₁⟩ := single_cyclic_shift L i v (vs ++ suf) hReg hLi_cons
        let L₁ := L.set i.val ((vs ++ suf) ++ [v])
        let i₁ : Fin L₁.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt List.length_set.symm⟩
        have hL₁_i : L₁[i₁.val]'i₁.isLt = vs ++ (suf ++ [v]) := by
          simp [L₁, i₁, List.append_assoc]
        obtain ⟨hReg₂, hImg₂, hFwd₂, _⟩ := ih L₁ i₁ (suf ++ [v]) hReg₁ hL₁_i
        have hL₂_eq : L₁.set i₁.val ((suf ++ [v]) ++ vs) = L.set i.val (suf ++ (v :: vs)) := by
          dsimp only [L₁, i₁]
          rw [set_set_same]
          simp [List.append_assoc]
        have hFwd : Relation.ReflTransGen SymAtomicRegularStep L (L.set i.val (suf ++ (v :: vs))) := by
          rw [← hL₂_eq]
          exact Relation.ReflTransGen.head (Or.inl hAtom₁) hFwd₂
        refine ⟨hL₂_eq ▸ hReg₂, ?_, hFwd, sym_chain_symm hFwd⟩
        intro j
        let j₁ : Fin L₁.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt List.length_set.symm⟩
        rw [← getElem_congr_list hL₂_eq j.val
              (Nat.lt_of_lt_of_eq j₁.isLt List.length_set.symm)
              (Nat.lt_of_lt_of_eq j.isLt List.length_set.symm),
            hImg₂ j₁, hImg₁ j]

  have multi_shift : ∀ (L : List (List R3)) (pre_f suf_f : Fin L.length → List R3),
      IsRegularPolygonalLink L →
      (∀ c : Fin L.length, L[c.val]'c.isLt = pre_f c ++ suf_f c) →
      let L' := List.ofFn (fun c : Fin L.length => suf_f c ++ pre_f c)
      IsRegularPolygonalLink L' ∧
      (∀ j : Fin L.length,
        plPolyImage (L'[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm)) =
          plPolyImage (L[j.val]'j.isLt)) ∧
      Relation.ReflTransGen SymAtomicRegularStep L L' := by
    intro L pre_f suf_f hReg hSplit L'
    let partialLink : ℕ → List (List R3) := fun k =>
      List.ofFn (fun c : Fin L.length => if c.val < k then suf_f c ++ pre_f c else L[c.val]'c.isLt)
    have h_ind : ∀ k : ℕ, k ≤ L.length →
        IsRegularPolygonalLink (partialLink k) ∧
        (∀ j : Fin L.length,
          plPolyImage ((partialLink k)[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm)) =
            plPolyImage (L[j.val]'j.isLt)) ∧
        Relation.ReflTransGen SymAtomicRegularStep L (partialLink k) := by
      intro k
      induction k with
      | zero =>
          intro _
          have h0 : partialLink 0 = L := by
            apply List.ext_getElem (by simp [partialLink])
            intro m hm₁ hm₂
            simp [partialLink]
          refine ⟨h0.symm ▸ hReg, ?_, ?_⟩
          · intro j
            rw [getElem_congr_list h0 j.val (Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm) j.isLt]
          · rw [h0]
      | succ k ih =>
          intro hk1
          have hk : k < L.length := Nat.lt_of_succ_le hk1
          obtain ⟨hReg_k, hImg_k, hCh_k⟩ := ih (Nat.le_of_lt hk)
          let ck : Fin L.length := ⟨k, hk⟩
          let ik : Fin (partialLink k).length := ⟨k, by simp [partialLink, hk]⟩
          have hPk_i : (partialLink k)[ik.val]'ik.isLt = pre_f ck ++ suf_f ck := by
            simp [partialLink, ik, ck, hSplit ck]
          obtain ⟨hReg_next, hImg_next, hCh_next, _⟩ :=
            hPart1 (pre_f ck) (partialLink k) ik (suf_f ck) hReg_k hPk_i
          have h_step_eq : (partialLink k).set ik.val (suf_f ck ++ pre_f ck) = partialLink (k + 1) := by
            apply List.ext_getElem (by simp [partialLink])
            intro m hm₁ hm₂
            by_cases hmk : k = m
            · subst hmk
              simp only [ik, List.getElem_set_self, partialLink, List.getElem_ofFn,
                Nat.lt_succ_self, ↓reduceIte]
              rfl
            · simp only [ik, List.getElem_set_ne hmk, partialLink, List.getElem_ofFn]
              have hiff : (m < k) ↔ (m < k + 1) := ⟨fun h => by omega, fun h => by omega⟩
              by_cases hlt : m < k
              · have hlt1 : m < k + 1 := hiff.mp hlt
                simp [hlt, hlt1]
              · have hlt1 : ¬ (m < k + 1) := fun h => hlt (hiff.mpr h)
                simp [hlt, hlt1]
          refine ⟨h_step_eq ▸ hReg_next, ?_,
            Relation.ReflTransGen.trans hCh_k (h_step_eq ▸ hCh_next)⟩
          intro j
          let jk : Fin (partialLink k).length :=
            ⟨j.val, Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm⟩
          rw [← getElem_congr_list h_step_eq j.val
                (Nat.lt_of_lt_of_eq jk.isLt List.length_set.symm)
                (Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm),
              hImg_next jk, hImg_k j]
    obtain ⟨hReg_end, hImg_end, hCh_end⟩ := h_ind L.length le_rfl
    have h_end_eq : partialLink L.length = L' := by
      apply List.ext_getElem (by simp [partialLink, L'])
      intro m hm₁ hm₂
      simp [partialLink, L']
    refine ⟨h_end_eq ▸ hReg_end, ?_, h_end_eq ▸ hCh_end⟩
    intro j
    rw [← getElem_congr_list h_end_eq j.val
          (Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm)
          (Nat.lt_of_lt_of_eq j.isLt List.length_ofFn.symm)]
    exact hImg_end j

  refine ⟨fun L i pre suf hReg hLi => hPart1 pre L i suf hReg hLi, ?_⟩

  intro polys i U W V hReg hDet hNoCol
  set u := projXY U
  set w := projXY W
  set v := projXY V

  have huv : u ≠ v := by
    intro heq
    apply hDet
    unfold det2XY
    change (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) = 0
    rw [heq]
    ring

  have exists_rot_bary_ne_zero : ∀ (P : List R3),
      3 ≤ P.length →
      ¬ AllMidpointsCollinear P →
      ∃ r : ℕ,
        let Pc := P.drop r ++ P.take r
        let a := projXY (Pc.getD 0 0)
        let b := projXY (Pc.getD 1 0)
        baryCoordB u w v ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ≠ 0 := by
    intro P hP3 hNC
    have hex_edge : ∃ r : ℕ, r < P.length ∧
        let a := projXY (P.getD r 0)
        let b := projXY (P.getD ((r + 1) % P.length) 0)
        det2D (v - u) (((a.1 + b.1) / 2, (a.2 + b.2) / 2) - u) ≠ 0 := by
      by_contra h_none
      apply hNC
      refine ⟨u, v, huv, ?_⟩
      intro k hk
      dsimp only
      by_contra hne
      exact h_none ⟨k, hk, hne⟩
    obtain ⟨r, hr, hdet_r⟩ := hex_edge
    refine ⟨r, ?_⟩
    set P_rot := P.drop r ++ P.take r
    have hdrop_len : (P.drop r).length = P.length - r := List.length_drop
    have htake_len : (P.take r).length = r := by
      simp [List.length_take, Nat.le_of_lt hr]
    have hProt_len : P_rot.length = P.length := by
      simp only [P_rot, List.length_append, hdrop_len, htake_len]
      omega
    have h0_eq : P_rot.getD 0 0 = P.getD r 0 := by
      rw [← getElem_eq_getD_zero P_rot 0 (by omega), ← getElem_eq_getD_zero P r hr]
      dsimp only [P_rot]
      rw [List.getElem_append_left (by omega), List.getElem_drop]
      congr 1
    have hmod_lt : (r + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
    have h1_eq : P_rot.getD 1 0 = P.getD ((r + 1) % P.length) 0 := by
      rw [← getElem_eq_getD_zero P_rot 1 (by omega),
          ← getElem_eq_getD_zero P ((r + 1) % P.length) hmod_lt]
      by_cases hr1 : r + 1 < P.length
      · dsimp only [P_rot]
        rw [List.getElem_append_left (by omega), List.getElem_drop]
        congr 1
        rw [Nat.mod_eq_of_lt hr1]
      · have hreq : r + 1 = P.length := by omega
        dsimp only [P_rot]
        rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1
        rw [hreq, Nat.mod_self]
        omega
    dsimp only
    change baryCoordB u w v
      (((projXY (P_rot.getD 0 0)).1 + (projXY (P_rot.getD 1 0)).1) / 2,
       ((projXY (P_rot.getD 0 0)).2 + (projXY (P_rot.getD 1 0)).2) / 2) ≠ 0
    rw [h0_eq, h1_eq]
    set a_r := projXY (P.getD r 0)
    set b_r := projXY (P.getD ((r + 1) % P.length) 0)
    set m_r : ℝ × ℝ := ((a_r.1 + b_r.1) / 2, (a_r.2 + b_r.2) / 2)
    have hnum_ne : det2D (m_r - u) (v - u) ≠ 0 := by
      have hskew : det2D (m_r - u) (v - u) = - det2D (v - u) (m_r - u) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hskew]
      exact neg_ne_zero.mpr hdet_r
    have hden_ne : det2D (w - u) (v - u) ≠ 0 := hDet
    exact div_ne_zero hnum_ne hden_ne

  have hLen3 : ∀ c : Fin polys.length, 3 ≤ (polys[c.val]'c.isLt).length :=
    fun c => (hReg.1.2.1 _ (List.getElem_mem c.isLt)).1

  let rot : Fin polys.length → ℕ := fun c =>
    if hc : c ≠ i then
      Classical.choose (exists_rot_bary_ne_zero (polys[c.val]'c.isLt) (hLen3 c) (hNoCol c hc))
    else 0

  have hrot_i : rot i = 0 := by simp [rot]

  have hrot_spec : ∀ c : Fin polys.length, c ≠ i →
      let Pc := (polys[c.val]'c.isLt).drop (rot c) ++ (polys[c.val]'c.isLt).take (rot c)
      let a := projXY (Pc.getD 0 0)
      let b := projXY (Pc.getD 1 0)
      baryCoordB u w v ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ≠ 0 := by
    intro c hc
    have h_ch := Classical.choose_spec
      (exists_rot_bary_ne_zero (polys[c.val]'c.isLt) (hLen3 c) (hNoCol c hc))
    simpa only [rot, dif_pos hc] using h_ch

  let pre₁ : Fin polys.length → List R3 := fun c => (polys[c.val]'c.isLt).take (rot c)
  let suf₁ : Fin polys.length → List R3 := fun c => (polys[c.val]'c.isLt).drop (rot c)

  have hSplit₁ : ∀ c : Fin polys.length, polys[c.val]'c.isLt = pre₁ c ++ suf₁ c :=
    fun c => (List.take_append_drop (rot c) (polys[c.val]'c.isLt)).symm

  let polys_al : List (List R3) := List.ofFn (fun c : Fin polys.length => suf₁ c ++ pre₁ c)
  have hlen : polys_al.length = polys.length := List.length_ofFn

  obtain ⟨hReg_al, hImg_al, hCh_al⟩ := multi_shift polys pre₁ suf₁ hReg hSplit₁

  have hPi_al : polys_al[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) = polys[i.val]'i.isLt := by
    simp [polys_al, suf₁, pre₁, hrot_i]

  let fVal : ℕ → ℝ := fun m =>
    if hm : m < polys_al.length then
      if m ≠ i.val then
        let Pc := polys_al[m]'hm
        let a := projXY (Pc.getD 0 0)
        let b := projXY (Pc.getD 1 0)
        baryCoordB u w v ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
      else -1
    else -1

  let posGap : ℕ → ℝ :=
    Nat.rec 1 (fun k acc => if 0 < fVal k then min acc (fVal k / 2) else acc)

  have hGap_pos : ∀ k : ℕ, 0 < posGap k := by
    intro k
    induction k with
    | zero => exact zero_lt_one
    | succ k ih =>
        change 0 < (if 0 < fVal k then min (posGap k) (fVal k / 2) else posGap k)
        split_ifs with hfk
        · exact lt_min ih (half_pos hfk)
        · exact ih

  have hGap_le : ∀ k : ℕ, posGap (k + 1) ≤ posGap k := by
    intro k
    change (if 0 < fVal k then min (posGap k) (fVal k / 2) else posGap k) ≤ posGap k
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

  have hGap_lt : ∀ k m : ℕ, m < k → 0 < fVal m → posGap k < fVal m := by
    intro k
    induction k with
    | zero =>
        intro m hm
        omega
    | succ k ih =>
        intro m hm hfm
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
        · exact lt_of_le_of_lt (hGap_le k) (ih m hlt hfm)
        · change (if 0 < fVal m then min (posGap m) (fVal m / 2) else posGap m) < fVal m
          rw [if_pos hfm]
          have hle : min (posGap m) (fVal m / 2) ≤ fVal m / 2 := min_le_right _ _
          linarith

  let τ_mid : ℝ := posGap polys_al.length

  refine ⟨polys_al, hlen, τ_mid, hGap_pos polys_al.length, hReg_al, hPi_al, hImg_al, ?_, hCh_al, ?_⟩
  · intro c hc_ne
    dsimp only
    set Pc := polys_al[c.val]'c.isLt
    set a := projXY (Pc.getD 0 0)
    set b := projXY (Pc.getD 1 0)
    set lam := baryCoordB u w v ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
    let c₀ : Fin polys.length := ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hlen⟩
    have hc₀_ne : c₀ ≠ i := fun heq => hc_ne (congrArg Fin.val heq)
    have hPc_eq : Pc = (polys[c₀.val]'c₀.isLt).drop (rot c₀) ++ (polys[c₀.val]'c₀.isLt).take (rot c₀) := by
      simp [Pc, polys_al, suf₁, pre₁, c₀]
    have hlam_ne : lam ≠ 0 := by
      have hsp := hrot_spec c₀ hc₀_ne
      simpa only [lam, a, b, hPc_eq] using hsp
    rintro ⟨h0, hle⟩
    have hlam_pos : 0 < lam := lt_of_le_of_ne h0 hlam_ne.symm
    have hf_eq : fVal c.val = lam := by
      simp [fVal, c.isLt, hc_ne, Pc, a, b, lam]
    have hlt_tau : τ_mid < lam := by
      rw [← hf_eq]
      exact hGap_lt polys_al.length c.val c.isLt (hf_eq.symm ▸ hlam_pos)
    linarith
  · intro P_new hReg_M
    let M := polys_al.set i.val P_new
    have hM_len : M.length = polys.length := List.length_set.trans hlen
    let pre₂ : Fin M.length → List R3 := fun c =>
      if c.val = i.val then [] else suf₁ ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM_len⟩
    let suf₂ : Fin M.length → List R3 := fun c =>
      if c.val = i.val then P_new else pre₁ ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM_len⟩
    have hSplit₂ : ∀ c : Fin M.length, M[c.val]'c.isLt = pre₂ c ++ suf₂ c := by
      intro c
      dsimp only [M, pre₂, suf₂]
      by_cases hci : c.val = i.val
      · have hi_al : i.val < polys_al.length := Nat.lt_of_lt_of_eq i.isLt hlen.symm
        have hget : (polys_al.set i.val P_new)[c.val]'c.isLt = P_new := by
          simp [hci]
        rw [if_pos hci, if_pos hci, hget, List.nil_append]
      · have hne : i.val ≠ c.val := Ne.symm hci
        rw [if_neg hci, if_neg hci, List.getElem_set_ne hne]
        simp [polys_al]
    obtain ⟨hReg_rest, _, hCh_rest⟩ := multi_shift M pre₂ suf₂ hReg_M hSplit₂
    have hTarget_eq : List.ofFn (fun c : Fin M.length => suf₂ c ++ pre₂ c) =
        polys.set i.val P_new := by
      apply List.ext_getElem (by simp [hM_len])
      intro m hm₁ hm₂
      simp only [List.getElem_ofFn, pre₂, suf₂]
      by_cases hmi : m = i.val
      · subst hmi
        simp
      · have hne : i.val ≠ m := Ne.symm hmi
        simp only [if_neg hmi, List.getElem_set_ne hne]
        exact List.take_append_drop (rot ⟨m, _⟩) (polys[m]'(Nat.lt_of_lt_of_eq hm₂ List.length_set))
    exact ⟨hTarget_eq ▸ hReg_rest, hTarget_eq ▸ hCh_rest⟩


theorem sliver_strip_clearance_and_crossings : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ : List R3) (U W V : R3) (L₂ : List R3) (K : ℕ),
      IsRegularPolygonalLink polys →
      1 ≤ L₁.length →
      3 ≤ K →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      ∃ (τ_base M_slope : ℝ) (S_cross : Set ℝ),
        SliverStripClearSpec polys i L₁ U W V K τ_base M_slope S_cross :=
by
  intro polys i L₁ U W V L₂ K hReg hL₁ hK hPi hDet
  set u := projXY U
  set w := projXY W
  set v := projXY V
  set m_idx := L₁.length
  set Pi := polys[i.val]'i.isLt
  set u_prev := projXY (Pi.getD (m_idx - 1) 0)
  set v_next := projXY (Pi.getD ((m_idx + 2) % Pi.length) 0)
  have hDet2D : det2D (w - u) (v - u) ≠ 0 := hDet

  
  
  
  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have lin_div_eq : ∀ (x y₁ a₁ y₂ a₂ d target : ℝ),
      d ≠ 0 → x * d + y₁ * a₁ + y₂ * a₂ = target * d →
      target = x + (y₁ / d) * a₁ + (y₂ / d) * a₂ := by
    intro x y₁ a₁ y₂ a₂ d target hd h
    apply mul_right_cancel₀ hd
    calc target * d
        = x * d + y₁ * a₁ + y₂ * a₂ := h.symm
      _ = x * d + (y₁ / d * d) * a₁ + (y₂ / d * d) * a₂ := by
          rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
      _ = (x + (y₁ / d) * a₁ + (y₂ / d) * a₂) * d := by ring

  have bary_decomp_2D : ∀ p : ℝ × ℝ,
      p = u + baryCoordB u w v p • (w - u) + baryCoordC u w v p • (v - u) := by
    intro p
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hDet2D
    ext <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact lin_div_eq _ _ _ _ _ _ _ hdet' (by ring)

  have bary_unique_2D : ∀ (p : ℝ × ℝ) (β γ : ℝ),
      p = u + β • (w - u) + γ • (v - u) →
      baryCoordB u w v p = β ∧ baryCoordC u w v p = γ := by
    intro p β γ hp
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hDet2D
    subst hp
    constructor <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact (div_eq_iff hdet').mpr (by ring)

  have bary_affine_2D : ∀ (p q : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 →
      baryCoordB u w v (t₁ • p + t₂ • q) = t₁ * baryCoordB u w v p + t₂ * baryCoordB u w v q ∧
      baryCoordC u w v (t₁ • p + t₂ • q) = t₁ * baryCoordC u w v p + t₂ * baryCoordC u w v q ∧
      baryCoordA u w v (t₁ • p + t₂ • q) = t₁ * baryCoordA u w v p + t₂ * baryCoordA u w v q := by
    intro p q t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    have hB : baryCoordB u w v (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordB u w v p + (1 - t₁) * baryCoordB u w v q := by
      dsimp only [baryCoordB, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hC : baryCoordC u w v (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordC u w v p + (1 - t₁) * baryCoordC u w v q := by
      dsimp only [baryCoordC, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨hB, hC, ?_⟩
    dsimp only [baryCoordA]
    rw [hB, hC]
    ring

  have bary_diff_B : ∀ q₀ q₁ : ℝ × ℝ,
      baryCoordB u w v q₁ - baryCoordB u w v q₀ =
        det2D (q₁ - q₀) (v - u) / det2D (w - u) (v - u) := by
    intro q₀ q₁
    dsimp only [baryCoordB, det2D, Prod.fst_sub, Prod.snd_sub]
    ring

  have hbary_u : baryCoordB u w v u = 0 ∧ baryCoordC u w v u = 0 ∧ baryCoordA u w v u = 1 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D u 0 0 (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  have hbary_w : baryCoordB u w v w = 1 ∧ baryCoordC u w v w = 0 ∧ baryCoordA u w v w = 0 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D w 1 0 (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  have hbary_v : baryCoordB u w v v = 0 ∧ baryCoordC u w v v = 1 ∧ baryCoordA u w v v = 0 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D v 0 1 (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  have convex_bary_halfspace_2D : ∀ (α₀ αA αB αC : ℝ),
      Convex ℝ {q : ℝ × ℝ |
        α₀ + αA * baryCoordA u w v q + αB * baryCoordB u w v q + αC * baryCoordC u w v q ≤ 0} := by
    intro α₀ αA αB αC p hp q hq t₁ t₂ ht₁ ht₂ ht
    simp only [Set.mem_setOf_eq] at hp hq ⊢
    obtain ⟨hB, hC, hA⟩ := bary_affine_2D p q t₁ t₂ ht
    rw [hA, hB, hC]
    have hlin : α₀ + αA * (t₁ * baryCoordA u w v p + t₂ * baryCoordA u w v q) +
        αB * (t₁ * baryCoordB u w v p + t₂ * baryCoordB u w v q) +
        αC * (t₁ * baryCoordC u w v p + t₂ * baryCoordC u w v q) =
      t₁ * (α₀ + αA * baryCoordA u w v p + αB * baryCoordB u w v p + αC * baryCoordC u w v p) +
      t₂ * (α₀ + αA * baryCoordA u w v q + αB * baryCoordB u w v q + αC * baryCoordC u w v q) := by
      linear_combination α₀ * ht.symm
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁ hp) (mul_nonpos_of_nonneg_of_nonpos ht₂ hq)

  have triHull2D_bary_le : ∀ (p₁ p₂ p₃ : ℝ × ℝ) (α₀ αA αB αC : ℝ),
      α₀ + αA * baryCoordA u w v p₁ + αB * baryCoordB u w v p₁ + αC * baryCoordC u w v p₁ ≤ 0 →
      α₀ + αA * baryCoordA u w v p₂ + αB * baryCoordB u w v p₂ + αC * baryCoordC u w v p₂ ≤ 0 →
      α₀ + αA * baryCoordA u w v p₃ + αB * baryCoordB u w v p₃ + αC * baryCoordC u w v p₃ ≤ 0 →
      ∀ q ∈ triHull2D (p₁, p₂, p₃),
        α₀ + αA * baryCoordA u w v q + αB * baryCoordB u w v q + αC * baryCoordC u w v q ≤ 0 := by
    intro p₁ p₂ p₃ α₀ αA αB αC h₁ h₂ h₃ q hq
    have hSub : triHull2D (p₁, p₂, p₃) ⊆
        {z : ℝ × ℝ |
          α₀ + αA * baryCoordA u w v z + αB * baryCoordB u w v z + αC * baryCoordC u w v z ≤ 0} := by
      unfold triHull2D
      apply convexHull_min _ (convex_bary_halfspace_2D α₀ αA αB αC)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
    exact hSub hq

  have sliverStrip_bary : ∀ {τ : ℝ} {q : ℝ × ℝ},
      q ∈ sliverStrip2D u w v τ →
      0 ≤ baryCoordA u w v q ∧ 0 ≤ baryCoordB u w v q ∧
        baryCoordB u w v q ≤ τ ∧ 0 ≤ baryCoordC u w v q := by
    intro τ q ⟨hq_tri, hq_le⟩
    have hA0 : 0 + (-1 : ℝ) * baryCoordA u w v q + 0 * baryCoordB u w v q + 0 * baryCoordC u w v q ≤ 0 :=
      triHull2D_bary_le u w v 0 (-1) 0 0
        (by rw [hbary_u.2.2]; linarith)
        (by rw [hbary_w.2.2]; linarith)
        (by rw [hbary_v.2.2]; linarith) q hq_tri
    have hB0 : 0 + 0 * baryCoordA u w v q + (-1 : ℝ) * baryCoordB u w v q + 0 * baryCoordC u w v q ≤ 0 :=
      triHull2D_bary_le u w v 0 0 (-1) 0
        (by rw [hbary_u.1]; linarith)
        (by rw [hbary_w.1]; linarith)
        (by rw [hbary_v.1]; linarith) q hq_tri
    have hC0 : 0 + 0 * baryCoordA u w v q + 0 * baryCoordB u w v q + (-1 : ℝ) * baryCoordC u w v q ≤ 0 :=
      triHull2D_bary_le u w v 0 0 0 (-1)
        (by rw [hbary_u.2.1]; linarith)
        (by rw [hbary_w.2.1]; linarith)
        (by rw [hbary_v.2.1]; linarith) q hq_tri
    exact ⟨by linarith, by linarith, hq_le, by linarith⟩

  have mem_seg_uv_of_bary : ∀ q : ℝ × ℝ,
      baryCoordB u w v q = 0 → 0 ≤ baryCoordC u w v q → baryCoordC u w v q ≤ 1 →
      q ∈ segment ℝ u v := by
    intro q hB hC0 hC1
    rw [segment_eq_image]
    refine ⟨baryCoordC u w v q, ⟨hC0, hC1⟩, ?_⟩
    have hdec := bary_decomp_2D q
    rw [hB] at hdec
    ext
    · have h1 := congrArg Prod.fst hdec
      dsimp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢
      linarith
    · have h2 := congrArg Prod.snd hdec
      dsimp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢
      linarith

  have exists_pos_le_finset : ∀ {α : Type} (S : Finset α) (f : α → ℝ),
      (∀ x ∈ S, 0 < f x) → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ f x := by
    intro α S f hf
    letI : DecidableEq ℝ := Classical.decEq ℝ
    by_cases hne : S.Nonempty
    · let img := S.image f
      have himg : img.Nonempty := hne.image f
      refine ⟨img.min' himg, ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hf x hx
      · intro x hx
        exact Finset.min'_le img (f x) (Finset.mem_image_of_mem f hx)
    · exact ⟨1, one_pos, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

  
  
  
  rcases hReg with ⟨⟨_hPolysLen, hSimple, _hDisj3D⟩, hNonVert, hVertAvoid, hTrans⟩

  have getD_nil_eq : ∀ (c : ℕ) (hc : c < polys.length),
      polys.getD c [] = polys[c]'hc := by
    intro c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_edge_getD : ∀ (V : List R3) (r : ℕ) (hr : r < V.length)
      (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      (r : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((r : ℝ) + α) =
        (1 - α) • V.getD r 0 + α • V.getD ((r + 1) % V.length) 0 := by
    intro V r hr α ⟨hα0, hα1⟩
    have hr1_le : (r : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
    have ht_mem : (r : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    refine ⟨ht_mem, ?_⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne ((r : ℝ) + α) ht_mem]
    have hfl : Int.floor ((r : ℝ) + α) = (r : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((r : ℝ) + α)).toNat = r := by
      rw [hfl]
      exact Int.toNat_natCast r
    have hmod0 : r % V.length = r := Nat.mod_eq_of_lt hr
    have hsub : (r : ℝ) + α - (r : ℝ) = α := by ring
    rw [hnat, hmod0, hsub]

  have nat_eq_of_add_Ico : ∀ {r₁ r₂ : ℕ} {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (r₁ : ℝ) + α₁ = (r₂ : ℝ) + α₂ → r₁ = r₂ := by
    intro r₁ r₂ α₁ α₂ ⟨h10, h11⟩ ⟨h20, h21⟩ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith

  have vert_not_mem_seg : ∀ (c_v k_v c r : ℕ),
      c_v < polys.length →
      k_v < (polys.getD c_v []).length →
      c < polys.length →
      r < (polys.getD c []).length →
      (c_v, k_v) ≠ (c, r) →
      (c_v, k_v) ≠ (c, (r + 1) % (polys.getD c []).length) →
      projXY ((polys.getD c_v []).getD k_v 0) ∉ polyEdgeSeg2D polys c r := by
    intro c_v k_v c r hc_v hk_v hc hr hne0 hne1 hmem
    unfold polyEdgeSeg2D at hmem
    dsimp only at hmem
    rw [segment_eq_image] at hmem
    rcases hmem with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    dsimp only at hα_eq
    have hk_v' : k_v < (polys[c_v]'hc_v).length := by rwa [← getD_nil_eq c_v hc_v]
    have hr' : r < (polys[c]'hc).length := by rwa [← getD_nil_eq c hc]
    have hv_lhs : projXY ((polys[c_v]'hc_v)[k_v]'hk_v') =
        projXY ((polys.getD c_v []).getD k_v 0) := by
      rw [getD_nil_eq c_v hc_v, getElem_eq_getD_zero]
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · obtain ⟨hs_mem, hpl⟩ := plCurve_edge_getD (polys[c]'hc) r hr' α ⟨hα0, hα_lt⟩
      have hxy : projXY ((polys[c_v]'hc_v)[k_v]'hk_v') =
          projXY (plCurve (polys[c]'hc) ((r : ℝ) + α)) := by
        rw [hv_lhs, ← hα_eq, hpl, projXY_add, projXY_smul, projXY_smul, getD_nil_eq c hc]
      obtain ⟨hfin_eq, hs_eq⟩ := hVertAvoid ⟨c_v, hc_v⟩ ⟨k_v, hk_v'⟩ ⟨c, hc⟩ ((r : ℝ) + α) hs_mem hxy
      have hc_eq : c_v = c := congrArg Fin.val hfin_eq
      have hk_eq : k_v = r :=
        (nat_eq_of_add_Ico ⟨hα0, hα_lt⟩ ⟨le_rfl, zero_lt_one⟩ (by linarith)).symm
      exact hne0 (Prod.ext hc_eq hk_eq)
    · set r1 := (r + 1) % (polys[c]'hc).length
      have hr1_lt : r1 < (polys[c]'hc).length := Nat.mod_lt _ (by omega)
      obtain ⟨hs_mem, hpl⟩ := plCurve_edge_getD (polys[c]'hc) r1 hr1_lt 0 ⟨le_rfl, zero_lt_one⟩
      have hxy : projXY ((polys[c_v]'hc_v)[k_v]'hk_v') =
          projXY (plCurve (polys[c]'hc) ((r1 : ℝ) + 0)) := by
        rw [hv_lhs, ← hα_eq, hpl, getD_nil_eq c hc]
        simp [r1]
      obtain ⟨hfin_eq, hs_eq⟩ := hVertAvoid ⟨c_v, hc_v⟩ ⟨k_v, hk_v'⟩ ⟨c, hc⟩ ((r1 : ℝ) + 0) hs_mem hxy
      have hc_eq : c_v = c := congrArg Fin.val hfin_eq
      have hk_eq : k_v = r1 :=
        (nat_eq_of_add_Ico ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩ (by linarith)).symm
      apply hne1
      rw [getD_nil_eq c hc]
      exact Prod.ext hc_eq hk_eq

  
  have hPi_len : Pi.length = m_idx + 2 + L₂.length := by
    rw [hPi]
    simp [List.length_append, m_idx]
    omega

  have hPi_getD : polys.getD i.val [] = Pi := getD_nil_eq i.val i.isLt

  have hm_lt : m_idx < Pi.length := by omega
  have hm1_lt : m_idx + 1 < Pi.length := by omega
  have hm_prev_lt : m_idx - 1 < Pi.length := by omega

  have hPi_U : Pi.getD m_idx 0 = U := by
    rw [← getElem_eq_getD_zero Pi m_idx hm_lt]
    have h1 : Pi = L₁ ++ ([U, V] ++ L₂) := by
      rw [hPi, List.append_assoc]
    simp only [h1]
    rw [List.getElem_append_right (le_refl L₁.length)]
    simp

  have hPi_V : Pi.getD (m_idx + 1) 0 = V := by
    rw [← getElem_eq_getD_zero Pi (m_idx + 1) hm1_lt]
    have h1 : Pi = L₁ ++ ([U, V] ++ L₂) := by
      rw [hPi, List.append_assoc]
    simp only [h1]
    rw [List.getElem_append_right (Nat.le_succ L₁.length)]
    simp

  have hmod_m1 : (m_idx + 1) % Pi.length = m_idx + 1 := Nat.mod_eq_of_lt hm1_lt

  have hSeg_uv_eq : polyEdgeSeg2D polys i.val m_idx = segment ℝ u v := by
    unfold polyEdgeSeg2D
    dsimp only
    rw [hPi_getD, hmod_m1, hPi_U, hPi_V]

  have hmod_prev : (m_idx - 1 + 1) % Pi.length = m_idx := by
    have hadd : m_idx - 1 + 1 = m_idx := by omega
    rw [hadd, Nat.mod_eq_of_lt hm_lt]

  have hSeg_prev_eq : polyEdgeSeg2D polys i.val (m_idx - 1) = segment ℝ u_prev u := by
    unfold polyEdgeSeg2D
    dsimp only
    rw [hPi_getD, hmod_prev, hPi_U]

  have hu_prev_ne : u_prev ≠ u := by
    have hnv := hNonVert Pi (List.getElem_mem i.isLt) ⟨m_idx - 1, hm_prev_lt⟩
    dsimp only at hnv
    rw [getElem_eq_getD_zero, getElem_eq_getD_zero, hmod_prev, hPi_U] at hnv
    exact hnv.symm

  have hu_prev_not_uv : u_prev ∉ segment ℝ u v := by
    rw [← hSeg_uv_eq]
    have h := vert_not_mem_seg i.val (m_idx - 1) i.val m_idx i.isLt
      (by rw [hPi_getD]; exact hm_prev_lt) i.isLt (by rw [hPi_getD]; exact hm_lt)
      (by intro heq; have := (Prod.mk.inj heq).2; omega)
      (by rw [hPi_getD, hmod_m1]; intro heq; have := (Prod.mk.inj heq).2; omega)
    rw [hPi_getD] at h
    exact h

  have hv_not_uprev : v ∉ segment ℝ u_prev u := by
    rw [← hSeg_prev_eq]
    have h := vert_not_mem_seg i.val (m_idx + 1) i.val (m_idx - 1) i.isLt
      (by rw [hPi_getD]; exact hm1_lt) i.isLt (by rw [hPi_getD]; exact hm_prev_lt)
      (by intro heq; have := (Prod.mk.inj heq).2; omega)
      (by rw [hPi_getD, hmod_prev]; intro heq; have := (Prod.mk.inj heq).2; omega)
    rw [hPi_getD, hPi_V] at h
    exact h

  have hSeg_next_eq : polyEdgeSeg2D polys i.val (m_idx + 1) = segment ℝ v v_next := by
    unfold polyEdgeSeg2D
    dsimp only
    have hadd : m_idx + 1 + 1 = m_idx + 2 := by omega
    rw [hPi_getD, hadd, hPi_V]

  have hv_next_ne : v_next ≠ v := by
    have hnv := hNonVert Pi (List.getElem_mem i.isLt) ⟨m_idx + 1, hm1_lt⟩
    dsimp only at hnv
    have hadd : m_idx + 1 + 1 = m_idx + 2 := by omega
    rw [getElem_eq_getD_zero, getElem_eq_getD_zero, hadd, hPi_V] at hnv
    exact hnv

  have hrnext_ne : (m_idx + 2) % Pi.length ≠ m_idx ∧ (m_idx + 2) % Pi.length ≠ m_idx + 1 := by
    rcases lt_or_eq_of_le (show m_idx + 2 ≤ Pi.length by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
      exact ⟨by omega, by omega⟩
    · rw [← heq, Nat.mod_self]
      have : 1 ≤ m_idx := hL₁
      exact ⟨by omega, by omega⟩

  have hrnext_lt : (m_idx + 2) % Pi.length < Pi.length := Nat.mod_lt _ (by omega)

  have hv_next_not_uv : v_next ∉ segment ℝ u v := by
    rw [← hSeg_uv_eq]
    have h := vert_not_mem_seg i.val ((m_idx + 2) % Pi.length) i.val m_idx i.isLt
      (by rw [hPi_getD]; exact hrnext_lt) i.isLt (by rw [hPi_getD]; exact hm_lt)
      (by intro heq; exact hrnext_ne.1 (Prod.mk.inj heq).2)
      (by rw [hPi_getD, hmod_m1]; intro heq; exact hrnext_ne.2 (Prod.mk.inj heq).2)
    rw [hPi_getD] at h
    exact h

  have hu_not_vnext : u ∉ segment ℝ v v_next := by
    rw [← hSeg_next_eq]
    have h := vert_not_mem_seg i.val m_idx i.val (m_idx + 1) i.isLt
      (by rw [hPi_getD]; exact hm_lt) i.isLt (by rw [hPi_getD]; exact hm1_lt)
      (by intro heq; have := (Prod.mk.inj heq).2; omega)
      (by
        have hadd : m_idx + 1 + 1 = m_idx + 2 := by omega
        rw [hPi_getD, hadd]
        intro heq
        exact hrnext_ne.1 (Prod.mk.inj heq).2.symm)
    rw [hPi_getD, hPi_U] at h
    exact h

  
  have noninc_endpts_clear : ∀ c r : ℕ, IsNonIncBgEdgeIdx polys i m_idx c r →
      let P := polys.getD c []
      (c, (r + 1) % P.length) ≠ (i.val, m_idx) ∧
      (c, (r + 1) % P.length) ≠ (i.val, m_idx + 1) ∧
      projXY (P.getD r 0) ∉ segment ℝ u v ∧
      projXY (P.getD ((r + 1) % P.length) 0) ∉ segment ℝ u v ∧
      u ∉ polyEdgeSeg2D polys c r ∧
      v ∉ polyEdgeSeg2D polys c r := by
    intro c r ⟨hc, hr, hne_prev, hne_cur, hne_next⟩
    dsimp only
    set P := polys.getD c []
    have hr1_ne_m : (c, (r + 1) % P.length) ≠ (i.val, m_idx) := by
      rintro heq
      obtain ⟨rfl, hmod_eq⟩ := Prod.mk.inj heq
      have hP_eq : P = Pi := hPi_getD
      rw [hP_eq] at hr hmod_eq
      rcases lt_or_eq_of_le (show r + 1 ≤ Pi.length by omega) with hlt | hlast
      · rw [Nat.mod_eq_of_lt hlt] at hmod_eq
        have : 1 ≤ m_idx := hL₁
        exact hne_prev (Prod.ext rfl (by omega))
      · rw [hlast, Nat.mod_self] at hmod_eq
        have : 1 ≤ m_idx := hL₁
        omega
    have hr1_ne_m1 : (c, (r + 1) % P.length) ≠ (i.val, m_idx + 1) := by
      rintro heq
      obtain ⟨rfl, hmod_eq⟩ := Prod.mk.inj heq
      have hP_eq : P = Pi := hPi_getD
      rw [hP_eq] at hr hmod_eq
      rcases lt_or_eq_of_le (show r + 1 ≤ Pi.length by omega) with hlt | hlast
      · rw [Nat.mod_eq_of_lt hlt] at hmod_eq
        exact hne_cur (Prod.ext rfl (by omega))
      · rw [hlast, Nat.mod_self] at hmod_eq
        have : 1 ≤ m_idx := hL₁
        omega
    have hr1_lt : (r + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
    have ha_not : projXY (P.getD r 0) ∉ segment ℝ u v := by
      rw [← hSeg_uv_eq]
      exact vert_not_mem_seg c r i.val m_idx hc hr i.isLt (by rw [hPi_getD]; exact hm_lt)
        hne_cur (by rw [hPi_getD, hmod_m1]; exact hne_next)
    have hb_not : projXY (P.getD ((r + 1) % P.length) 0) ∉ segment ℝ u v := by
      rw [← hSeg_uv_eq]
      exact vert_not_mem_seg c ((r + 1) % P.length) i.val m_idx hc hr1_lt i.isLt
        (by rw [hPi_getD]; exact hm_lt) hr1_ne_m (by rw [hPi_getD, hmod_m1]; exact hr1_ne_m1)
    have hu_not : u ∉ polyEdgeSeg2D polys c r := by
      have h := vert_not_mem_seg i.val m_idx c r i.isLt (by rw [hPi_getD]; exact hm_lt) hc hr
        hne_cur.symm hr1_ne_m.symm
      rw [hPi_getD, hPi_U] at h
      exact h
    have hv_not : v ∉ polyEdgeSeg2D polys c r := by
      have h := vert_not_mem_seg i.val (m_idx + 1) c r i.isLt (by rw [hPi_getD]; exact hm1_lt) hc hr
        hne_next.symm hr1_ne_m1.symm
      rw [hPi_getD, hPi_V] at h
      exact h
    exact ⟨hr1_ne_m, hr1_ne_m1, ha_not, hb_not, hu_not, hv_not⟩

  have noninc_inter_uv : ∀ c r : ℕ, IsNonIncBgEdgeIdx polys i m_idx c r →
      let P := polys.getD c []
      let a := projXY (P.getD r 0)
      let b := projXY (P.getD ((r + 1) % P.length) 0)
      ∀ x ∈ polyEdgeSeg2D polys c r ∩ segment ℝ u v,
        x ∈ openSegment ℝ u v ∧ det2D (b - a) (v - u) ≠ 0 ∧
        (∀ c₂ r₂ : ℕ, IsNonIncBgEdgeIdx polys i m_idx c₂ r₂ → (c, r) ≠ (c₂, r₂) →
          x ∉ polyEdgeSeg2D polys c₂ r₂) := by
    intro c r hBg
    obtain ⟨_, _, ha_not, hb_not, hu_not, hv_not⟩ := noninc_endpts_clear c r hBg
    rcases hBg with ⟨hc, hr, hne_prev, hne_cur, hne_next⟩
    dsimp only
    intro x ⟨hx_ab, hx_uv⟩
    have hx_ab' : x ∈ segment ℝ (projXY ((polys.getD c []).getD r 0))
        (projXY ((polys.getD c []).getD ((r + 1) % (polys.getD c []).length) 0)) := hx_ab
    rw [segment_eq_image] at hx_ab' hx_uv
    rcases hx_ab' with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    rcases hx_uv with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
    dsimp only at hα_eq hs_eq
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hα_eq
        rw [hα_eq, ← hs_eq] at ha_not
        exact ha_not (by rw [segment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩)
      · exact hpos
    have hα_lt1 : α < 1 := by
      rcases lt_or_eq_of_le hα1 with hlt | rfl
      · exact hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at hα_eq
        rw [hα_eq, ← hs_eq] at hb_not
        exact hb_not (by rw [segment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with rfl | hpos
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
        rw [hs_eq] at hu_not
        exact hu_not hx_ab
      · exact hpos
    have hs_lt1 : s < 1 := by
      rcases lt_or_eq_of_le hs1 with hlt | rfl
      · exact hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at hs_eq
        rw [hs_eq] at hv_not
        exact hv_not hx_ab
    have hx_open : x ∈ openSegment ℝ u v := by
      rw [openSegment_eq_image]
      exact ⟨s, ⟨hs_pos, hs_lt1⟩, hs_eq⟩
    have hr' : r < (polys[c]'hc).length := by rwa [← getD_nil_eq c hc]
    obtain ⟨_, hpl₁⟩ := plCurve_edge_getD (polys[c]'hc) r hr' α ⟨hα0, hα_lt1⟩
    obtain ⟨_, hpl₂⟩ := plCurve_edge_getD Pi m_idx hm_lt s ⟨hs0, hs_lt1⟩
    have hs₁_ioo : (r : ℝ) + α ∈ Set.Ioo (r : ℝ) ((r : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hs₂_ioo : (m_idx : ℝ) + s ∈ Set.Ioo (m_idx : ℝ) ((m_idx : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hne_param : (c, (r : ℝ) + α) ≠ (i.val, (m_idx : ℝ) + s) := by
      intro heq
      obtain ⟨hc_eq, hr_eq⟩ := Prod.mk.inj heq
      have hr_nat : r = m_idx :=
        nat_eq_of_add_Ico ⟨hα0, hα_lt1⟩ ⟨hs0, hs_lt1⟩ hr_eq
      exact hne_cur (Prod.ext hc_eq hr_nat)
    have hxy_eq : projXY (plCurve (polys[c]'hc) ((r : ℝ) + α)) =
        projXY (plCurve (polys[i.val]'i.isLt) ((m_idx : ℝ) + s)) := by
      rw [hpl₁, projXY_add, projXY_smul, projXY_smul, ← getD_nil_eq c hc, hα_eq]
      change x = projXY (plCurve Pi ((m_idx : ℝ) + s))
      rw [hpl₂, projXY_add, projXY_smul, projXY_smul, hmod_m1, hPi_U, hPi_V, hs_eq]
    obtain ⟨hdet_tr, h3⟩ := hTrans ⟨c, hc⟩ i ⟨r, hr'⟩ ⟨m_idx, hm_lt⟩
      ((r : ℝ) + α) hs₁_ioo ((m_idx : ℝ) + s) hs₂_ioo hne_param hxy_eq
    have hdet_ba_vu : det2D
        (projXY ((polys.getD c []).getD ((r + 1) % (polys.getD c []).length) 0) -
          projXY ((polys.getD c []).getD r 0))
        (v - u) ≠ 0 := by
      have hd₁ : projXY ((polys[c]'hc)[(r + 1) % (polys[c]'hc).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr'))) -
          projXY ((polys[c]'hc)[r]'hr') =
          projXY ((polys.getD c []).getD ((r + 1) % (polys.getD c []).length) 0) -
          projXY ((polys.getD c []).getD r 0) := by
        rw [getElem_eq_getD_zero, getElem_eq_getD_zero, ← getD_nil_eq c hc]
      have hd₂ : projXY (Pi[(m_idx + 1) % Pi.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt))) -
          projXY (Pi[m_idx]'hm_lt) = v - u := by
        rw [getElem_eq_getD_zero, getElem_eq_getD_zero, hmod_m1, hPi_V, hPi_U]
      change det2D
          (projXY ((polys[c]'hc)[(r + 1) % (polys[c]'hc).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr'))) -
            projXY ((polys[c]'hc)[r]'hr'))
          (projXY (Pi[(m_idx + 1) % Pi.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt))) -
            projXY (Pi[m_idx]'hm_lt)) ≠ 0 at hdet_tr
      rwa [hd₁, hd₂] at hdet_tr
    refine ⟨hx_open, hdet_ba_vu, ?_⟩
    intro c₂ r₂ hBg₂ hne₁₂ hx₂
    obtain ⟨_, _, ha₂_not, hb₂_not, _, _⟩ := noninc_endpts_clear c₂ r₂ hBg₂
    rcases hBg₂ with ⟨hc₂, hr₂, _, hne₂_cur, _⟩
    have hx₂' := hx₂
    unfold polyEdgeSeg2D at hx₂'
    dsimp only at hx₂'
    rw [segment_eq_image] at hx₂'
    rcases hx₂' with ⟨α₂, ⟨hα₂0, hα₂1⟩, hα₂_eq⟩
    dsimp only at hα₂_eq
    have hx_in_uv : x ∈ segment ℝ u v := by
      rw [segment_eq_image]
      exact ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
    have hα₂_lt1 : α₂ < 1 := by
      rcases lt_or_eq_of_le hα₂1 with hlt | rfl
      · exact hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at hα₂_eq
        rw [hα₂_eq] at hb₂_not
        exact hb₂_not hx_in_uv
    have hr₂' : r₂ < (polys[c₂]'hc₂).length := by rwa [← getD_nil_eq c₂ hc₂]
    obtain ⟨hs₃_mem, hpl₃⟩ := plCurve_edge_getD (polys[c₂]'hc₂) r₂ hr₂' α₂ ⟨hα₂0, hα₂_lt1⟩
    have hxy₃ : projXY (plCurve (polys[c₂]'hc₂) ((r₂ : ℝ) + α₂)) =
        projXY (plCurve (polys[c]'hc) ((r : ℝ) + α)) := by
      rw [hpl₃, projXY_add, projXY_smul, projXY_smul, ← getD_nil_eq c₂ hc₂, hα₂_eq,
          hpl₁, projXY_add, projXY_smul, projXY_smul, ← getD_nil_eq c hc, hα_eq]
    rcases h3 ⟨c₂, hc₂⟩ ((r₂ : ℝ) + α₂) hs₃_mem hxy₃ with ⟨hfin₁, hs_eq₁⟩ | ⟨hfin₂, hs_eq₂⟩
    · have hc_eq : c₂ = c := congrArg Fin.val hfin₁
      have hr_eq : r₂ = r :=
        nat_eq_of_add_Ico ⟨hα₂0, hα₂_lt1⟩ ⟨hα0, hα_lt1⟩ hs_eq₁
      exact hne₁₂ (Prod.ext hc_eq.symm hr_eq.symm)
    · have hc_eq : c₂ = i.val := congrArg Fin.val hfin₂
      have hr_eq : r₂ = m_idx :=
        nat_eq_of_add_Ico ⟨hα₂0, hα₂_lt1⟩ ⟨hs0, hs_lt1⟩ hs_eq₂
      exact hne₂_cur (Prod.ext hc_eq hr_eq)

  
  letI : DecidablePred (fun p : ℕ × ℕ =>
      0 < baryCoordB u w v (projXY ((polys.getD p.1 []).getD p.2 0))) :=
    fun _ => Classical.propDecidable _
  let V_all : Finset (ℕ × ℕ) :=
    (Finset.range polys.length).biUnion (fun c =>
      (Finset.range (polys.getD c []).length).image (fun k => (c, k)))
  let V_pos : Finset (ℕ × ℕ) :=
    V_all.filter (fun p => 0 < baryCoordB u w v (projXY ((polys.getD p.1 []).getD p.2 0)))
  obtain ⟨τ_vert, hτ_vert_pos, hτ_vert_le⟩ :=
    exists_pos_le_finset V_pos
      (fun p : ℕ × ℕ => baryCoordB u w v (projXY ((polys.getD p.1 []).getD p.2 0)) / 2)
      (fun p hp => by
        have hpos := (Finset.mem_filter.mp hp).2
        linarith)

  have hVert_clear : ∀ τ : ℝ, 0 < τ → τ ≤ τ_vert →
      ∀ c < polys.length, ∀ k < (polys.getD c []).length,
        (c, k) ≠ (i.val, m_idx) → (c, k) ≠ (i.val, m_idx + 1) →
        projXY ((polys.getD c []).getD k 0) ∉ sliverStrip2D u w v τ := by
    intro τ _hτ_pos hτ_le c hc k hk hne0 hne1 hmem
    set q := projXY ((polys.getD c []).getD k 0)
    have hq_not_uv : q ∉ segment ℝ u v := by
      rw [← hSeg_uv_eq]
      exact vert_not_mem_seg c k i.val m_idx hc hk i.isLt (by rw [hPi_getD]; exact hm_lt)
        hne0 (by rw [hPi_getD, hmod_m1]; exact hne1)
    obtain ⟨hA0, hB0, hB_le, hC0⟩ := sliverStrip_bary hmem
    rcases eq_or_lt_of_le hB0 with hB_zero | hB_pos
    · have hB_eq0 : baryCoordB u w v q = 0 := hB_zero.symm
      have hC_le1 : baryCoordC u w v q ≤ 1 := by
        dsimp only [baryCoordA] at hA0
        linarith
      exact hq_not_uv (mem_seg_uv_of_bary q hB_eq0 hC0 hC_le1)
    · have hp_mem : (c, k) ∈ V_pos := by
        refine Finset.mem_filter.mpr ⟨?_, hB_pos⟩
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr hc,
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
      have hle := hτ_vert_le (c, k) hp_mem
      dsimp only at hle
      linarith

  
  
  
  set c_K : ℝ := 39 / (80 * (K : ℝ))
  have hc_K_pos : 0 < c_K := by
    dsimp only [c_K]
    have : 0 < K := by omega
    positivity
  have hc_K_lt1 : c_K < 1 := by
    dsimp only [c_K]
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_lt_one (by linarith)]
    linarith

  set b_U := baryCoordB u w v u_prev
  set c_U := baryCoordC u w v u_prev
  set b_V := baryCoordB u w v v_next
  set a_V := baryCoordA u w v v_next

  have hbU_zero_imp : b_U = 0 → c_U < 0 := by
    intro hbU
    have hdec := bary_decomp_2D u_prev
    change u_prev = u + b_U • (w - u) + c_U • (v - u) at hdec
    rw [hbU, zero_smul, add_zero] at hdec
    have h_aff : u_prev = (1 - c_U) • u + c_U • v := by
      ext
      · have h1 := congrArg Prod.fst hdec
        dsimp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd hdec
        dsimp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢
        linarith
    by_contra hnot
    have hcU0 : 0 ≤ c_U := le_of_not_gt hnot
    rcases eq_or_lt_of_le hcU0 with hcU_eq0 | hcU_pos
    · apply hu_prev_ne
      rw [h_aff, ← hcU_eq0]
      simp
    · rcases le_or_gt c_U 1 with hcU_le1 | hcU_gt1
      · apply hu_prev_not_uv
        rw [segment_eq_image]
        exact ⟨c_U, ⟨hcU0, hcU_le1⟩, h_aff.symm⟩
      · apply hv_not_uprev
        rw [segment_eq_image]
        have hcU_ne : c_U ≠ 0 := ne_of_gt hcU_pos
        have h1_div_pos : 0 < 1 / c_U := one_div_pos.mpr hcU_pos
        have h1_div_lt1 : 1 / c_U < 1 := (div_lt_one hcU_pos).mpr hcU_gt1
        refine ⟨1 - 1 / c_U, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [h_aff]
        ext <;>
        · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hcU_ne]
          ring

  have hbV_zero_imp : b_V = 0 → a_V < 0 := by
    intro hbV
    have hcV : baryCoordC u w v v_next = 1 - a_V := by
      dsimp only [a_V, baryCoordA]
      change baryCoordC u w v v_next = 1 - (1 - b_V - baryCoordC u w v v_next)
      rw [hbV]
      ring
    have hdec := bary_decomp_2D v_next
    change v_next = u + b_V • (w - u) + baryCoordC u w v v_next • (v - u) at hdec
    rw [hbV, hcV, zero_smul, add_zero] at hdec
    have h_aff : v_next = a_V • u + (1 - a_V) • v := by
      ext
      · have h1 := congrArg Prod.fst hdec
        dsimp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd hdec
        dsimp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢
        linarith
    by_contra hnot
    have haV0 : 0 ≤ a_V := le_of_not_gt hnot
    rcases eq_or_lt_of_le haV0 with haV_eq0 | haV_pos
    · apply hv_next_ne
      rw [h_aff, ← haV_eq0]
      simp
    · rcases le_or_gt a_V 1 with haV_le1 | haV_gt1
      · apply hv_next_not_uv
        rw [segment_eq_image]
        refine ⟨1 - a_V, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [h_aff]
        ext <;>
        · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      · apply hu_not_vnext
        rw [segment_eq_image]
        have haV_ne : a_V ≠ 0 := ne_of_gt haV_pos
        have h1_div_pos : 0 < 1 / a_V := one_div_pos.mpr haV_pos
        have h1_div_lt1 : 1 / a_V < 1 := (div_lt_one haV_pos).mpr haV_gt1
        refine ⟨1 / a_V, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [h_aff]
        ext <;>
        · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [haV_ne]
          ring

  letI : Decidable (0 < b_U ∧ 0 < c_U) := Classical.propDecidable _
  letI : Decidable (0 < b_V ∧ 0 < a_V) := Classical.propDecidable _
  let τ_U : ℝ := if 0 < b_U ∧ 0 < c_U then (c_K * b_U) / (2 * c_U) else 1
  let τ_V : ℝ := if 0 < b_V ∧ 0 < a_V then (c_K * b_V) / (2 * a_V) else 1
  let τ_inc : ℝ := min τ_U τ_V

  have hτ_U_pos : 0 < τ_U := by
    dsimp only [τ_U]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      positivity
    · exact one_pos

  have hτ_V_pos : 0 < τ_V := by
    dsimp only [τ_V]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      positivity
    · exact one_pos

  have hτ_inc_pos : 0 < τ_inc := lt_min hτ_U_pos hτ_V_pos

  have hKeyU : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_inc → 0 < b_U → 0 < c_K * b_U - τ * c_U := by
    intro τ hτ_pos hτ_le hbU_pos
    have hτ_le_U : τ ≤ τ_U := le_trans hτ_le (min_le_left _ _)
    by_cases hcU_pos : 0 < c_U
    · have hτU_eq : τ_U = (c_K * b_U) / (2 * c_U) := if_pos ⟨hbU_pos, hcU_pos⟩
      rw [hτU_eq] at hτ_le_U
      have hmul : τ * c_U ≤ ((c_K * b_U) / (2 * c_U)) * c_U :=
        mul_le_mul_of_nonneg_right hτ_le_U hcU_pos.le
      have hsimp : ((c_K * b_U) / (2 * c_U)) * c_U = (c_K * b_U) / 2 := by
        have hcU_ne : c_U ≠ 0 := ne_of_gt hcU_pos
        field_simp [hcU_ne]
      rw [hsimp] at hmul
      have hprod_pos : 0 < c_K * b_U := mul_pos hc_K_pos hbU_pos
      linarith
    · have hcU_le0 : c_U ≤ 0 := le_of_not_gt hcU_pos
      have hmul : τ * c_U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ_pos.le hcU_le0
      have hprod_pos : 0 < c_K * b_U := mul_pos hc_K_pos hbU_pos
      linarith

  have hKeyV : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_inc → 0 < b_V → 0 < c_K * b_V - τ * a_V := by
    intro τ hτ_pos hτ_le hbV_pos
    have hτ_le_V : τ ≤ τ_V := le_trans hτ_le (min_le_right _ _)
    by_cases haV_pos : 0 < a_V
    · have hτV_eq : τ_V = (c_K * b_V) / (2 * a_V) := if_pos ⟨hbV_pos, haV_pos⟩
      rw [hτV_eq] at hτ_le_V
      have hmul : τ * a_V ≤ ((c_K * b_V) / (2 * a_V)) * a_V :=
        mul_le_mul_of_nonneg_right hτ_le_V haV_pos.le
      have hsimp : ((c_K * b_V) / (2 * a_V)) * a_V = (c_K * b_V) / 2 := by
        have haV_ne : a_V ≠ 0 := ne_of_gt haV_pos
        field_simp [haV_ne]
      rw [hsimp] at hmul
      have hprod_pos : 0 < c_K * b_V := mul_pos hc_K_pos hbV_pos
      linarith
    · have haV_le0 : a_V ≤ 0 := le_of_not_gt haV_pos
      have hmul : τ * a_V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ_pos.le haV_le0
      have hprod_pos : 0 < c_K * b_V := mul_pos hc_K_pos hbV_pos
      linarith

  have hIncU1 : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_inc →
      ∀ p_b ∈ sliverStrip2D u w v τ,
        0 < baryCoordB u w v p_b →
        c_K ≤ baryCoordC u w v p_b →
        segment ℝ u_prev u ∩ triHull2D (u, p_b, v) = {u} := by
    intro τ hτ_pos hτ_le p_b hp_b hb_pos hc_ge
    obtain ⟨_, _, hb_le_τ, _⟩ := sliverStrip_bary hp_b
    apply Set.Subset.antisymm
    · rintro x ⟨hx_seg, hx_tri⟩
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      dsimp only at hx_tri ⊢
      set s := 1 - α
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · have hα_eq1 : α = 1 := by dsimp [s] at hs_zero; linarith
        rw [← hs_zero, hα_eq1]
        simp
      · exfalso
        obtain ⟨hBx, hCx, _⟩ := bary_affine_2D u_prev u s α (by dsimp [s]; ring)
        rw [hbary_u.1, mul_zero, add_zero] at hBx
        rw [hbary_u.2.1, mul_zero, add_zero] at hCx
        rcases lt_trichotomy b_U 0 with hbU_neg | hbU_zero | hbU_pos
        · have hxB_neg : baryCoordB u w v (s • u_prev + α • u) < 0 := by
            rw [hBx]; exact mul_neg_of_pos_of_neg hs_pos hbU_neg
          have hxB_nonneg := triHull2D_bary_le u p_b v 0 0 (-1) 0
            (by rw [hbary_u.1]; linarith)
            (by linarith)
            (by rw [hbary_v.1]; linarith)
            (s • u_prev + α • u) hx_tri
          linarith
        · have hcU_neg : c_U < 0 := hbU_zero_imp hbU_zero
          have hxC_neg : baryCoordC u w v (s • u_prev + α • u) < 0 := by
            rw [hCx]; exact mul_neg_of_pos_of_neg hs_pos hcU_neg
          have hxC_nonneg := triHull2D_bary_le u p_b v 0 0 0 (-1)
            (by rw [hbary_u.2.1]; linarith)
            (by linarith)
            (by rw [hbary_v.2.1]; linarith)
            (s • u_prev + α • u) hx_tri
          linarith
        · have hHU_pb : c_K * baryCoordB u w v p_b - τ * baryCoordC u w v p_b ≤ 0 := by
            have h1 : c_K * baryCoordB u w v p_b ≤ c_K * τ :=
              mul_le_mul_of_nonneg_left hb_le_τ hc_K_pos.le
            have h2 : τ * c_K ≤ τ * baryCoordC u w v p_b :=
              mul_le_mul_of_nonneg_left hc_ge hτ_pos.le
            linarith
          have hHU_le := triHull2D_bary_le u p_b v 0 0 c_K (-τ)
            (by rw [hbary_u.1, hbary_u.2.1]; linarith)
            (by linarith)
            (by rw [hbary_v.1, hbary_v.2.1]; linarith)
            (s • u_prev + α • u) hx_tri
          have hHU_pos : 0 < c_K * baryCoordB u w v (s • u_prev + α • u) -
              τ * baryCoordC u w v (s • u_prev + α • u) := by
            rw [hBx, hCx]
            have hlin : c_K * (s * b_U) - τ * (s * c_U) = s * (c_K * b_U - τ * c_U) := by ring
            rw [hlin]
            exact mul_pos hs_pos (hKeyU hτ_pos hτ_le hbU_pos)
          linarith
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨right_mem_segment ℝ u_prev u, subset_convexHull ℝ _ (by simp)⟩

  have hIncU2 : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_inc →
      ∀ p_a ∈ sliverStrip2D u w v τ, ∀ p_b ∈ sliverStrip2D u w v τ,
        c_K ≤ baryCoordC u w v p_a →
        c_K ≤ baryCoordC u w v p_b →
        Disjoint (segment ℝ u_prev u) (triHull2D (p_a, p_b, v)) := by
    intro τ hτ_pos hτ_le p_a hp_a p_b hp_b hc_a hc_b
    obtain ⟨_, hb_a0, hb_a_le, _⟩ := sliverStrip_bary hp_a
    obtain ⟨_, hb_b0, hb_b_le, _⟩ := sliverStrip_bary hp_b
    rw [Set.disjoint_left]
    intro x hx_seg hx_tri
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only at hx_tri
    set s := 1 - α
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    obtain ⟨hBx, hCx, _⟩ := bary_affine_2D u_prev u s α (by dsimp [s]; ring)
    rw [hbary_u.1, mul_zero, add_zero] at hBx
    rw [hbary_u.2.1, mul_zero, add_zero] at hCx
    have hxC_ge : c_K + 0 * baryCoordA u w v (s • u_prev + α • u) +
        0 * baryCoordB u w v (s • u_prev + α • u) +
        (-1 : ℝ) * baryCoordC u w v (s • u_prev + α • u) ≤ 0 :=
      triHull2D_bary_le p_a p_b v c_K 0 0 (-1)
        (by linarith)
        (by linarith)
        (by rw [hbary_v.2.1]; linarith)
        (s • u_prev + α • u) hx_tri
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with hs_zero | hpos
      · exfalso
        have h0 : s * baryCoordC u w v u_prev = 0 := by rw [← hs_zero, zero_mul]
        linarith
      · exact hpos
    rcases lt_trichotomy b_U 0 with hbU_neg | hbU_zero | hbU_pos
    · have hxB_neg : baryCoordB u w v (s • u_prev + α • u) < 0 := by
        rw [hBx]; exact mul_neg_of_pos_of_neg hs_pos hbU_neg
      have hxB_nonneg := triHull2D_bary_le p_a p_b v 0 0 (-1) 0
        (by linarith)
        (by linarith)
        (by rw [hbary_v.1]; linarith)
        (s • u_prev + α • u) hx_tri
      linarith
    · have hcU_neg : c_U < 0 := hbU_zero_imp hbU_zero
      have hxC_neg : baryCoordC u w v (s • u_prev + α • u) < 0 := by
        rw [hCx]; exact mul_neg_of_pos_of_neg hs_pos hcU_neg
      linarith
    · have hHU_pa : c_K * baryCoordB u w v p_a - τ * baryCoordC u w v p_a ≤ 0 := by
        have h1 : c_K * baryCoordB u w v p_a ≤ c_K * τ :=
          mul_le_mul_of_nonneg_left hb_a_le hc_K_pos.le
        have h2 : τ * c_K ≤ τ * baryCoordC u w v p_a :=
          mul_le_mul_of_nonneg_left hc_a hτ_pos.le
        linarith
      have hHU_pb : c_K * baryCoordB u w v p_b - τ * baryCoordC u w v p_b ≤ 0 := by
        have h1 : c_K * baryCoordB u w v p_b ≤ c_K * τ :=
          mul_le_mul_of_nonneg_left hb_b_le hc_K_pos.le
        have h2 : τ * c_K ≤ τ * baryCoordC u w v p_b :=
          mul_le_mul_of_nonneg_left hc_b hτ_pos.le
        linarith
      have hHU_le := triHull2D_bary_le p_a p_b v 0 0 c_K (-τ)
        (by linarith)
        (by linarith)
        (by rw [hbary_v.1, hbary_v.2.1]; linarith)
        (s • u_prev + α • u) hx_tri
      have hHU_pos : 0 < c_K * baryCoordB u w v (s • u_prev + α • u) -
          τ * baryCoordC u w v (s • u_prev + α • u) := by
        rw [hBx, hCx]
        have hlin : c_K * (s * b_U) - τ * (s * c_U) = s * (c_K * b_U - τ * c_U) := by ring
        rw [hlin]
        exact mul_pos hs_pos (hKeyU hτ_pos hτ_le hbU_pos)
      linarith

  have hIncV : ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_inc →
      ∀ p_a ∈ sliverStrip2D u w v τ, ∀ p_b ∈ sliverStrip2D u w v τ,
        0 < baryCoordB u w v p_b →
        c_K ≤ baryCoordA u w v p_a →
        c_K ≤ baryCoordA u w v p_b →
        segment ℝ v v_next ∩ triHull2D (p_a, p_b, v) = {v} := by
    intro τ hτ_pos hτ_le p_a hp_a p_b hp_b _hb_pos ha_a ha_b
    obtain ⟨_, hb_a0, hb_a_le, _⟩ := sliverStrip_bary hp_a
    obtain ⟨_, hb_b0, hb_b_le, _⟩ := sliverStrip_bary hp_b
    apply Set.Subset.antisymm
    · rintro x ⟨hx_seg, hx_tri⟩
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      dsimp only at hx_tri ⊢
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp
      · exfalso
        obtain ⟨hBx, _, hAx⟩ := bary_affine_2D v v_next (1 - s) s (by ring)
        rw [hbary_v.1, mul_zero, zero_add] at hBx
        rw [hbary_v.2.2, mul_zero, zero_add] at hAx
        rcases lt_trichotomy b_V 0 with hbV_neg | hbV_zero | hbV_pos
        · have hxB_neg : baryCoordB u w v ((1 - s) • v + s • v_next) < 0 := by
            rw [hBx]; exact mul_neg_of_pos_of_neg hs_pos hbV_neg
          have hxB_nonneg := triHull2D_bary_le p_a p_b v 0 0 (-1) 0
            (by linarith)
            (by linarith)
            (by rw [hbary_v.1]; linarith)
            ((1 - s) • v + s • v_next) hx_tri
          linarith
        · have haV_neg : a_V < 0 := hbV_zero_imp hbV_zero
          have hxA_neg : baryCoordA u w v ((1 - s) • v + s • v_next) < 0 := by
            rw [hAx]; exact mul_neg_of_pos_of_neg hs_pos haV_neg
          have hxA_nonneg := triHull2D_bary_le p_a p_b v 0 (-1) 0 0
            (by linarith)
            (by linarith)
            (by rw [hbary_v.2.2]; linarith)
            ((1 - s) • v + s • v_next) hx_tri
          linarith
        · have hHV_pa : c_K * baryCoordB u w v p_a - τ * baryCoordA u w v p_a ≤ 0 := by
            have h1 : c_K * baryCoordB u w v p_a ≤ c_K * τ :=
              mul_le_mul_of_nonneg_left hb_a_le hc_K_pos.le
            have h2 : τ * c_K ≤ τ * baryCoordA u w v p_a :=
              mul_le_mul_of_nonneg_left ha_a hτ_pos.le
            linarith
          have hHV_pb : c_K * baryCoordB u w v p_b - τ * baryCoordA u w v p_b ≤ 0 := by
            have h1 : c_K * baryCoordB u w v p_b ≤ c_K * τ :=
              mul_le_mul_of_nonneg_left hb_b_le hc_K_pos.le
            have h2 : τ * c_K ≤ τ * baryCoordA u w v p_b :=
              mul_le_mul_of_nonneg_left ha_b hτ_pos.le
            linarith
          have hHV_le := triHull2D_bary_le p_a p_b v 0 (-τ) c_K 0
            (by linarith)
            (by linarith)
            (by rw [hbary_v.1, hbary_v.2.2]; linarith)
            ((1 - s) • v + s • v_next) hx_tri
          have hHV_pos : 0 < c_K * baryCoordB u w v ((1 - s) • v + s • v_next) -
              τ * baryCoordA u w v ((1 - s) • v + s • v_next) := by
            rw [hBx, hAx]
            have hlin : c_K * (s * b_V) - τ * (s * a_V) = s * (c_K * b_V - τ * a_V) := by ring
            rw [hlin]
            exact mul_pos hs_pos (hKeyV hτ_pos hτ_le hbV_pos)
          linarith
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨left_mem_segment ℝ v v_next, subset_convexHull ℝ _ (by simp)⟩

  
  
  
  have single_seg_dichotomy : ∀ (q₀ q₁ : ℝ × ℝ),
      q₀ ∉ segment ℝ u v →
      q₁ ∉ segment ℝ u v →
      (∀ x ∈ segment ℝ q₀ q₁ ∩ segment ℝ u v,
        x ∈ openSegment ℝ u v ∧ det2D (q₁ - q₀) (v - u) ≠ 0) →
      ∃ (τ_e s_e κ_e : ℝ),
        0 < τ_e ∧
        (¬ (segment ℝ q₀ q₁ ∩ segment ℝ u v).Nonempty →
          ∀ τ : ℝ, 0 < τ → τ ≤ τ_e →
            Disjoint (segment ℝ q₀ q₁) (sliverStrip2D u w v τ)) ∧
        ((segment ℝ q₀ q₁ ∩ segment ℝ u v).Nonempty →
          s_e ∈ Set.Ioo (0 : ℝ) 1 ∧
          (1 - s_e) • u + s_e • v ∈ segment ℝ q₀ q₁ ∩ segment ℝ u v ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ τ_e →
            (∀ x ∈ segment ℝ q₀ q₁,
              baryCoordC u w v x = s_e + κ_e * baryCoordB u w v x) ∧
            (∀ y ∈ Set.Icc (0 : ℝ) τ,
              u + y • (w - u) + (s_e + κ_e * y) • (v - u) ∈ segment ℝ q₀ q₁)) := by
    intro q₀ q₁ hq₀ hq₁ hCross
    set b₀ := baryCoordB u w v q₀
    set c₀ := baryCoordC u w v q₀
    set b₁ := baryCoordB u w v q₁
    set c₁ := baryCoordC u w v q₁
    have hbary_seg : ∀ α : ℝ,
        baryCoordB u w v ((1 - α) • q₀ + α • q₁) = b₀ + α * (b₁ - b₀) ∧
        baryCoordC u w v ((1 - α) • q₀ + α • q₁) = c₀ + α * (c₁ - c₀) := by
      intro α
      obtain ⟨hB, hC, _⟩ := bary_affine_2D q₀ q₁ (1 - α) α (by ring)
      exact ⟨by linarith, by linarith⟩
    by_cases h_ne : (segment ℝ q₀ q₁ ∩ segment ℝ u v).Nonempty
    · 
      let x₀ := Classical.choose h_ne
      have hx₀_mem : x₀ ∈ segment ℝ q₀ q₁ ∩ segment ℝ u v := Classical.choose_spec h_ne
      obtain ⟨hx₀_open, hdet_quv⟩ := hCross x₀ hx₀_mem
      rw [openSegment_eq_image] at hx₀_open
      rcases hx₀_open with ⟨s_e, ⟨hs_e_pos, hs_e_lt1⟩, hs_e_eq⟩
      dsimp only at hs_e_eq
      have hx₀_bary : baryCoordB u w v x₀ = 0 ∧ baryCoordC u w v x₀ = s_e := by
        apply bary_unique_2D x₀ 0 s_e
        rw [← hs_e_eq]
        ext <;>
        · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      have hx₀_seg_q : x₀ ∈ segment ℝ q₀ q₁ := hx₀_mem.1
      rw [segment_eq_image] at hx₀_seg_q
      rcases hx₀_seg_q with ⟨α₀, ⟨hα₀_0, hα₀_1⟩, hα₀_eq⟩
      dsimp only at hα₀_eq
      have hα₀_pos : 0 < α₀ := by
        rcases eq_or_lt_of_le hα₀_0 with rfl | hpos
        · exfalso
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hα₀_eq
          rw [← hα₀_eq] at hx₀_mem
          exact hq₀ hx₀_mem.2
        · exact hpos
      have hα₀_lt1 : α₀ < 1 := by
        rcases lt_or_eq_of_le hα₀_1 with hlt | rfl
        · exact hlt
        · exfalso
          simp only [sub_self, zero_smul, one_smul, zero_add] at hα₀_eq
          rw [← hα₀_eq] at hx₀_mem
          exact hq₁ hx₀_mem.2
      have hb_diff_ne : b₁ - b₀ ≠ 0 := by
        have hdiff := bary_diff_B q₀ q₁
        change b₁ - b₀ = _ at hdiff
        rw [hdiff]
        exact div_ne_zero hdet_quv hDet2D
      have hb_x0 : b₀ + α₀ * (b₁ - b₀) = 0 := by
        have h := (hbary_seg α₀).1
        rw [hα₀_eq, hx₀_bary.1] at h
        exact h.symm
      have hc_x0 : c₀ + α₀ * (c₁ - c₀) = s_e := by
        have h := (hbary_seg α₀).2
        rw [hα₀_eq, hx₀_bary.2] at h
        exact h.symm
      have hmax_pos : 0 < max b₀ b₁ := by
        by_contra hnot
        have hle : max b₀ b₁ ≤ 0 := le_of_not_gt hnot
        have hb0_le : b₀ ≤ 0 := le_trans (le_max_left b₀ b₁) hle
        have hb1_le : b₁ ≤ 0 := le_trans (le_max_right b₀ b₁) hle
        have hcomb : (1 - α₀) * b₀ + α₀ * b₁ = 0 := by linarith
        have h1 : (1 - α₀) * b₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hb0_le
        have h2 : α₀ * b₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₀_pos.le hb1_le
        have hb0_z : b₀ = 0 := by
          have : (1 - α₀) * b₀ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (by linarith)
        have hb1_z : b₁ = 0 := by
          have : α₀ * b₁ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hα₀_pos.ne'
        exact hb_diff_ne (by linarith)
      have hmin_neg : min b₀ b₁ < 0 := by
        by_contra hnot
        have hge : 0 ≤ min b₀ b₁ := le_of_not_gt hnot
        have hb0_ge : 0 ≤ b₀ := le_trans hge (min_le_left b₀ b₁)
        have hb1_ge : 0 ≤ b₁ := le_trans hge (min_le_right b₀ b₁)
        have hcomb : (1 - α₀) * b₀ + α₀ * b₁ = 0 := by linarith
        have h1 : 0 ≤ (1 - α₀) * b₀ := mul_nonneg (by linarith) hb0_ge
        have h2 : 0 ≤ α₀ * b₁ := mul_nonneg hα₀_pos.le hb1_ge
        have hb0_z : b₀ = 0 := by
          have : (1 - α₀) * b₀ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (by linarith)
        have hb1_z : b₁ = 0 := by
          have : α₀ * b₁ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hα₀_pos.ne'
        exact hb_diff_ne (by linarith)
      set κ_e := (c₁ - c₀) / (b₁ - b₀)
      have h_lin_seg : ∀ x ∈ segment ℝ q₀ q₁,
          baryCoordC u w v x = s_e + κ_e * baryCoordB u w v x := by
        intro x hx
        rw [segment_eq_image] at hx
        rcases hx with ⟨α, _, rfl⟩
        dsimp only
        obtain ⟨hBx, hCx⟩ := hbary_seg α
        rw [hBx, hCx]
        have hBx' : b₀ + α * (b₁ - b₀) = (α - α₀) * (b₁ - b₀) := by linarith
        have hCx' : c₀ + α * (c₁ - c₀) = s_e + (α - α₀) * (c₁ - c₀) := by linarith
        rw [hBx', hCx']
        have hκ_mul : κ_e * ((α - α₀) * (b₁ - b₀)) = (α - α₀) * (c₁ - c₀) := by
          dsimp only [κ_e]
          calc ((c₁ - c₀) / (b₁ - b₀)) * ((α - α₀) * (b₁ - b₀))
              = (α - α₀) * (((c₁ - c₀) / (b₁ - b₀)) * (b₁ - b₀)) := by ring
            _ = (α - α₀) * (c₁ - c₀) := by rw [div_mul_cancel₀ _ hb_diff_ne]
        linarith
      refine ⟨max b₀ b₁ / 2, s_e, κ_e, by linarith,
        fun h_abs => False.elim (h_abs h_ne), ?_⟩
      intro _
      refine ⟨⟨hs_e_pos, hs_e_lt1⟩, by rwa [hs_e_eq], ?_⟩
      intro τ _hτ_pos hτ_le
      refine ⟨h_lin_seg, ?_⟩
      intro y ⟨hy0, hy_τ⟩
      have hy_lo : min b₀ b₁ ≤ y := le_trans hmin_neg.le hy0
      have hy_hi : y ≤ max b₀ b₁ := by linarith
      set α_y := (y - b₀) / (b₁ - b₀)
      have h1_sub_αy : 1 - α_y = (b₁ - y) / (b₁ - b₀) := by
        dsimp only [α_y]
        field_simp [hb_diff_ne]
        ring
      have hαy_mem : α_y ∈ Set.Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne (Ne.symm hb_diff_ne) with hlt | hgt
        · have hmin_eq : min b₀ b₁ = b₀ := min_eq_left (by linarith)
          have hmax_eq : max b₀ b₁ = b₁ := max_eq_right (by linarith)
          rw [hmin_eq] at hy_lo
          rw [hmax_eq] at hy_hi
          have h0 : 0 ≤ α_y := div_nonneg (by linarith) (by linarith)
          have h1 : 0 ≤ 1 - α_y := by
            rw [h1_sub_αy]
            exact div_nonneg (by linarith) (by linarith)
          exact ⟨h0, by linarith⟩
        · have hmin_eq : min b₀ b₁ = b₁ := min_eq_right (by linarith)
          have hmax_eq : max b₀ b₁ = b₀ := max_eq_left (by linarith)
          rw [hmin_eq] at hy_lo
          rw [hmax_eq] at hy_hi
          have h0 : 0 ≤ α_y := div_nonneg_of_nonpos (by linarith) (by linarith)
          have h1 : 0 ≤ 1 - α_y := by
            rw [h1_sub_αy]
            exact div_nonneg_of_nonpos (by linarith) (by linarith)
          exact ⟨h0, by linarith⟩
      set z := (1 - α_y) • q₀ + α_y • q₁
      have hz_seg : z ∈ segment ℝ q₀ q₁ := by
        rw [segment_eq_image]
        exact ⟨α_y, hαy_mem, rfl⟩
      have hz_B : baryCoordB u w v z = y := by
        have hB := (hbary_seg α_y).1
        change baryCoordB u w v z = b₀ + α_y * (b₁ - b₀) at hB
        rw [hB]
        dsimp only [α_y]
        rw [div_mul_cancel₀ _ hb_diff_ne]
        ring
      have hz_C : baryCoordC u w v z = s_e + κ_e * y := by
        rw [h_lin_seg z hz_seg, hz_B]
      have hz_eq : z = u + y • (w - u) + (s_e + κ_e * y) • (v - u) := by
        have hdec := bary_decomp_2D z
        rwa [hz_B, hz_C] at hdec
      rwa [← hz_eq]
    · 
      have h_no_bary0 : ∀ x ∈ segment ℝ q₀ q₁,
          baryCoordB u w v x = 0 → ¬ (0 ≤ baryCoordC u w v x ∧ baryCoordC u w v x ≤ 1) := by
        intro x hx hBx ⟨hCx0, hCx1⟩
        exact h_ne ⟨x, hx, mem_seg_uv_of_bary x hBx hCx0 hCx1⟩
      by_cases h_both_nonpos : b₀ ≤ 0 ∧ b₁ ≤ 0
      · 
        refine ⟨1, 1 / 2, 0, one_pos, ?_, fun h_abs => False.elim (h_ne h_abs)⟩
        intro _ τ _ _
        rw [Set.disjoint_left]
        intro x hx_seg hx_strip
        obtain ⟨hAx0, hBx0, _, hCx0⟩ := sliverStrip_bary hx_strip
        have hx_seg' := hx_seg
        rw [segment_eq_image] at hx_seg'
        rcases hx_seg' with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        dsimp only at hAx0 hBx0 hCx0 hx_seg
        have hBx_eq : baryCoordB u w v ((1 - α) • q₀ + α • q₁) = (1 - α) * b₀ + α * b₁ := by
          have := (hbary_seg α).1; linarith
        have hBx_le0 : baryCoordB u w v ((1 - α) • q₀ + α • q₁) ≤ 0 := by
          rw [hBx_eq]
          exact add_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) h_both_nonpos.1)
            (mul_nonpos_of_nonneg_of_nonpos hα0 h_both_nonpos.2)
        have hBx_z : baryCoordB u w v ((1 - α) • q₀ + α • q₁) = 0 := by linarith
        have hCx_le1 : baryCoordC u w v ((1 - α) • q₀ + α • q₁) ≤ 1 := by
          dsimp only [baryCoordA] at hAx0
          linarith
        exact h_no_bary0 _ hx_seg hBx_z ⟨hCx0, hCx_le1⟩
      · by_cases h_both_pos : 0 < b₀ ∧ 0 < b₁
        · 
          have hmin_pos : 0 < min b₀ b₁ := lt_min h_both_pos.1 h_both_pos.2
          refine ⟨min b₀ b₁ / 2, 1 / 2, 0, by linarith, ?_, fun h_abs => False.elim (h_ne h_abs)⟩
          intro _ τ _ hτ_le
          rw [Set.disjoint_left]
          intro x hx_seg hx_strip
          obtain ⟨_, _, hBx_le, _⟩ := sliverStrip_bary hx_strip
          rw [segment_eq_image] at hx_seg
          rcases hx_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
          dsimp only at hBx_le
          have hBx_eq : baryCoordB u w v ((1 - α) • q₀ + α • q₁) = (1 - α) * b₀ + α * b₁ := by
            have := (hbary_seg α).1; linarith
          have h1 : (1 - α) * min b₀ b₁ ≤ (1 - α) * b₀ :=
            mul_le_mul_of_nonneg_left (min_le_left b₀ b₁) (by linarith)
          have h2 : α * min b₀ b₁ ≤ α * b₁ :=
            mul_le_mul_of_nonneg_left (min_le_right b₀ b₁) hα0
          linarith
        · 
          have h_opp : (b₀ ≤ 0 ∧ 0 < b₁) ∨ (b₁ ≤ 0 ∧ 0 < b₀) := by
            by_cases hb0 : b₀ ≤ 0
            · left
              refine ⟨hb0, ?_⟩
              by_contra hb1
              exact h_both_nonpos ⟨hb0, le_of_not_gt hb1⟩
            · right
              have hb0_pos : 0 < b₀ := lt_of_not_ge hb0
              refine ⟨?_, hb0_pos⟩
              by_contra hb1
              exact h_both_pos ⟨hb0_pos, lt_of_not_ge hb1⟩
          have hb_diff_ne : b₁ - b₀ ≠ 0 := by
            rcases h_opp with ⟨hb0, hb1⟩ | ⟨hb1, hb0⟩ <;> linarith
          have hb_abs_pos : 0 < |b₁ - b₀| := abs_pos.mpr hb_diff_ne
          set α₀ := -b₀ / (b₁ - b₀)
          have h1_sub_α0 : 1 - α₀ = b₁ / (b₁ - b₀) := by
            dsimp only [α₀]
            field_simp [hb_diff_ne]
            ring
          have hα0_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 := by
            rcases h_opp with ⟨hb0, hb1⟩ | ⟨hb1, hb0⟩
            · have h0 : 0 ≤ α₀ := div_nonneg (by linarith) (by linarith)
              have h1 : 0 ≤ 1 - α₀ := by
                rw [h1_sub_α0]
                exact div_nonneg hb1.le (by linarith)
              exact ⟨h0, by linarith⟩
            · have h0 : 0 ≤ α₀ := div_nonneg_of_nonpos (by linarith) (by linarith)
              have h1 : 0 ≤ 1 - α₀ := by
                rw [h1_sub_α0]
                exact div_nonneg_of_nonpos hb1 (by linarith)
              exact ⟨h0, by linarith⟩
          set x₀ := (1 - α₀) • q₀ + α₀ • q₁
          have hx₀_seg : x₀ ∈ segment ℝ q₀ q₁ := by
            rw [segment_eq_image]
            exact ⟨α₀, hα0_mem, rfl⟩
          have hx₀_B : baryCoordB u w v x₀ = 0 := by
            have hB := (hbary_seg α₀).1
            change baryCoordB u w v x₀ = b₀ + α₀ * (b₁ - b₀) at hB
            rw [hB]
            dsimp only [α₀]
            rw [div_mul_cancel₀ _ hb_diff_ne]
            ring
          set c_at_0 := baryCoordC u w v x₀
          have hc_at_0_eq : c_at_0 = c₀ + α₀ * (c₁ - c₀) := (hbary_seg α₀).2
          have hc_out : c_at_0 < 0 ∨ 1 < c_at_0 := by
            by_contra hnot
            push_neg at hnot
            exact h_no_bary0 x₀ hx₀_seg hx₀_B hnot
          set gap := min |c_at_0| |c_at_0 - 1|
          have hgap_pos : 0 < gap := by
            have h1 : c_at_0 ≠ 0 := by rcases hc_out with h | h <;> linarith
            have h2 : c_at_0 - 1 ≠ 0 := by rcases hc_out with h | h <;> linarith
            exact lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
          set τ_e := (gap * |b₁ - b₀|) / (2 * (|c₁ - c₀| + 1))
          have hden_pos : 0 < 2 * (|c₁ - c₀| + 1) := by positivity
          have hτ_e_pos : 0 < τ_e := by
            dsimp only [τ_e]
            positivity
          refine ⟨τ_e, 1 / 2, 0, hτ_e_pos, ?_, fun h_abs => False.elim (h_ne h_abs)⟩
          intro _ τ _ hτ_le
          rw [Set.disjoint_left]
          intro x hx_seg hx_strip
          obtain ⟨hAx0, hBx0, hBx_le, hCx0⟩ := sliverStrip_bary hx_strip
          rw [segment_eq_image] at hx_seg
          rcases hx_seg with ⟨α, _, rfl⟩
          dsimp only at hAx0 hBx0 hBx_le hCx0
          obtain ⟨hBx_eq, hCx_eq⟩ := hbary_seg α
          have hBx_diff : baryCoordB u w v ((1 - α) • q₀ + α • q₁) = (α - α₀) * (b₁ - b₀) := by
            have hb0_rel : b₀ + α₀ * (b₁ - b₀) = 0 := by
              have hB := (hbary_seg α₀).1
              change baryCoordB u w v x₀ = _ at hB
              linarith [hx₀_B]
            linarith
          have hCx_diff : baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0 =
              (α - α₀) * (c₁ - c₀) := by
            linarith
          have hprod_eq : (baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0) * (b₁ - b₀) =
              baryCoordB u w v ((1 - α) • q₀ + α • q₁) * (c₁ - c₀) := by
            rw [hCx_diff, hBx_diff]
            ring
          have habs_eq : |baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0| * |b₁ - b₀| =
              baryCoordB u w v ((1 - α) • q₀ + α • q₁) * |c₁ - c₀| := by
            calc |baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0| * |b₁ - b₀|
                = |(baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0) * (b₁ - b₀)| :=
                  (abs_mul _ _).symm
              _ = |baryCoordB u w v ((1 - α) • q₀ + α • q₁) * (c₁ - c₀)| := by rw [hprod_eq]
              _ = |baryCoordB u w v ((1 - α) • q₀ + α • q₁)| * |c₁ - c₀| := abs_mul _ _
              _ = baryCoordB u w v ((1 - α) • q₀ + α • q₁) * |c₁ - c₀| := by
                  rw [abs_of_nonneg hBx0]
          have hBx_le_e : baryCoordB u w v ((1 - α) • q₀ + α • q₁) ≤ τ_e :=
            le_trans hBx_le hτ_le
          have hprod_le : baryCoordB u w v ((1 - α) • q₀ + α • q₁) * |c₁ - c₀| ≤
              (gap / 2) * |b₁ - b₀| := by
            have h1 : baryCoordB u w v ((1 - α) • q₀ + α • q₁) * |c₁ - c₀| ≤
                τ_e * (|c₁ - c₀| + 1) :=
              mul_le_mul hBx_le_e (by linarith) (abs_nonneg _) hτ_e_pos.le
            have h2 : τ_e * (|c₁ - c₀| + 1) = (gap / 2) * |b₁ - b₀| := by
              dsimp only [τ_e]
              have hne : |c₁ - c₀| + 1 ≠ 0 := by positivity
              field_simp [hne]
            linarith
          rw [← habs_eq] at hprod_le
          have hdiff_le : |baryCoordC u w v ((1 - α) • q₀ + α • q₁) - c_at_0| ≤ gap / 2 :=
            le_of_mul_le_mul_right hprod_le hb_abs_pos
          obtain ⟨hlo_c, hhi_c⟩ := abs_le.mp hdiff_le
          rcases hc_out with hc_neg | hc_gt1
          · have hgap_le : gap ≤ -c_at_0 := by
              have h1 : gap ≤ |c_at_0| := min_le_left _ _
              rwa [abs_of_neg hc_neg] at h1
            linarith
          · have hgap_le : gap ≤ c_at_0 - 1 := by
              have h1 : gap ≤ |c_at_0 - 1| := min_le_right _ _
              rwa [abs_of_pos (by linarith)] at h1
            dsimp only [baryCoordA] at hAx0
            linarith

  
  have noninc_edge_data : ∀ p : ℕ × ℕ, IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 →
      ∃ (τ_e s_e κ_e : ℝ),
        0 < τ_e ∧
        (¬ (polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty →
          ∀ τ : ℝ, 0 < τ → τ ≤ τ_e →
            Disjoint (polyEdgeSeg2D polys p.1 p.2) (sliverStrip2D u w v τ)) ∧
        ((polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty →
          s_e ∈ Set.Ioo (0 : ℝ) 1 ∧
          (1 - s_e) • u + s_e • v ∈ polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ τ_e →
            (∀ x ∈ polyEdgeSeg2D polys p.1 p.2,
              baryCoordC u w v x = s_e + κ_e * baryCoordB u w v x) ∧
            (∀ y ∈ Set.Icc (0 : ℝ) τ,
              u + y • (w - u) + (s_e + κ_e * y) • (v - u) ∈ polyEdgeSeg2D polys p.1 p.2)) := by
    intro p hp
    obtain ⟨_, _, ha_not, hb_not, _, _⟩ := noninc_endpts_clear p.1 p.2 hp
    have h_inter := noninc_inter_uv p.1 p.2 hp
    exact single_seg_dichotomy
      (projXY ((polys.getD p.1 []).getD p.2 0))
      (projXY ((polys.getD p.1 []).getD ((p.2 + 1) % (polys.getD p.1 []).length) 0))
      ha_not hb_not (fun x hx => ⟨(h_inter x hx).1, (h_inter x hx).2.1⟩)

  letI : DecidablePred (fun p : ℕ × ℕ => IsNonIncBgEdgeIdx polys i m_idx p.1 p.2) :=
    fun _ => Classical.propDecidable _
  letI : DecidablePred (fun p : ℕ × ℕ =>
      (polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty) :=
    fun _ => Classical.propDecidable _
  letI : DecidableEq ℝ := Classical.decEq ℝ

  let τ_fn : ℕ × ℕ → ℝ := fun p =>
    if hp : IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 then
      Classical.choose (noninc_edge_data p hp)
    else 1
  let s_fn : ℕ × ℕ → ℝ := fun p =>
    if hp : IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 then
      Classical.choose (Classical.choose_spec (noninc_edge_data p hp))
    else 1 / 2
  let κ_fn : ℕ × ℕ → ℝ := fun p =>
    if hp : IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (noninc_edge_data p hp)))
    else 0

  have hData_spec : ∀ p : ℕ × ℕ, IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 →
      0 < τ_fn p ∧
      (¬ (polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty →
        ∀ τ : ℝ, 0 < τ → τ ≤ τ_fn p →
          Disjoint (polyEdgeSeg2D polys p.1 p.2) (sliverStrip2D u w v τ)) ∧
      ((polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty →
        s_fn p ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 - s_fn p) • u + s_fn p • v ∈ polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ_fn p →
          (∀ x ∈ polyEdgeSeg2D polys p.1 p.2,
            baryCoordC u w v x = s_fn p + κ_fn p * baryCoordB u w v x) ∧
          (∀ y ∈ Set.Icc (0 : ℝ) τ,
            u + y • (w - u) + (s_fn p + κ_fn p * y) • (v - u) ∈ polyEdgeSeg2D polys p.1 p.2)) := by
    intro p hp
    have h := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (noninc_edge_data p hp)))
    simp only [τ_fn, s_fn, κ_fn, dif_pos hp]
    exact h

  let E_all : Finset (ℕ × ℕ) :=
    V_all.filter (fun p => IsNonIncBgEdgeIdx polys i m_idx p.1 p.2)
  have hE_all_iff : ∀ p : ℕ × ℕ, p ∈ E_all ↔ IsNonIncBgEdgeIdx polys i m_idx p.1 p.2 := by
    intro p
    simp only [E_all, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro hp
      refine ⟨?_, hp⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr hp.1,
        Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr hp.2.1, Prod.eta p⟩⟩

  let E_cross : Finset (ℕ × ℕ) :=
    E_all.filter (fun p => (polyEdgeSeg2D polys p.1 p.2 ∩ segment ℝ u v).Nonempty)
  let S_cross : Set ℝ := (E_cross.image s_fn : Set ℝ)
  let M_slope : ℝ := 1 + ∑ p ∈ E_cross, |κ_fn p|

  have hS_cross_fin : S_cross.Finite := (E_cross.image s_fn).finite_toSet

  have hS_cross_sub : S_cross ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, hp_cr, rfl⟩
    obtain ⟨hp_all, hp_ne⟩ := Finset.mem_filter.mp hp_cr
    have hp_bg := (hE_all_iff p).mp hp_all
    exact ((hData_spec p hp_bg).2.2 hp_ne).1

  have hM_slope_pos : 0 < M_slope := by
    have hsum_nonneg : 0 ≤ ∑ p ∈ E_cross, |κ_fn p| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [M_slope]
    linarith

  have hκ_le_M : ∀ p ∈ E_cross, |κ_fn p| ≤ M_slope := by
    intro p hp
    have hle : |κ_fn p| ≤ ∑ q ∈ E_cross, |κ_fn q| :=
      Finset.single_le_sum (f := fun q => |κ_fn q|) (fun q _ => abs_nonneg (κ_fn q)) hp
    dsimp only [M_slope]
    linarith

  obtain ⟨τ_1, hτ_1_pos, hτ_1_le⟩ :=
    exists_pos_le_finset E_all τ_fn
      (fun p hp => (hData_spec p ((hE_all_iff p).mp hp)).1)

  let Pairs : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (E_cross ×ˢ E_cross).filter (fun q => q.1 ≠ q.2)

  obtain ⟨gap_pair, hgap_pair_pos, hgap_pair_le⟩ :=
    exists_pos_le_finset Pairs (fun q => |s_fn q.1 - s_fn q.2|)
      (fun q hq => by
        obtain ⟨hq_prod, hne_q⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1_cr, hq2_cr⟩ := Finset.mem_product.mp hq_prod
        obtain ⟨hq1_all, hq1_ne⟩ := Finset.mem_filter.mp hq1_cr
        obtain ⟨hq2_all, hq2_ne⟩ := Finset.mem_filter.mp hq2_cr
        have hbg1 := (hE_all_iff q.1).mp hq1_all
        have hbg2 := (hE_all_iff q.2).mp hq2_all
        have hx1 := ((hData_spec q.1 hbg1).2.2 hq1_ne).2.1
        have hx2 := ((hData_spec q.2 hbg2).2.2 hq2_ne).2.1
        apply abs_pos.mpr
        apply sub_ne_zero.mpr
        intro hs_eq
        rw [hs_eq] at hx1
        exact (noninc_inter_uv q.1.1 q.1.2 hbg1 _ hx1).2.2 q.2.1 q.2.2 hbg2 hne_q hx2.1)

  let τ_edge : ℝ := min τ_1 (gap_pair / (4 * M_slope))
  have hτ_edge_pos : 0 < τ_edge := lt_min hτ_1_pos (by positivity)

  
  
  
  let τ_base : ℝ := min τ_vert (min τ_inc τ_edge)
  have hτ_base_pos : 0 < τ_base := lt_min hτ_vert_pos (lt_min hτ_inc_pos hτ_edge_pos)
  have hτ_le_vert : τ_base ≤ τ_vert := min_le_left _ _
  have hτ_le_inc : τ_base ≤ τ_inc := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ_le_edge : τ_base ≤ τ_edge := le_trans (min_le_right _ _) (min_le_right _ _)
  have hτ_le_1 : τ_base ≤ τ_1 := le_trans hτ_le_edge (min_le_left _ _)
  have hτ_le_gap : τ_base ≤ gap_pair / (4 * M_slope) := le_trans hτ_le_edge (min_le_right _ _)

  refine ⟨τ_base, M_slope, S_cross,
    hτ_base_pos, hM_slope_pos, hS_cross_fin, hS_cross_sub,
    hVert_clear τ_base hτ_base_pos hτ_le_vert,
    ⟨hu_prev_ne, hIncU1 hτ_base_pos hτ_le_inc⟩,
    hIncU2 hτ_base_pos hτ_le_inc,
    ⟨hv_next_ne, hIncV hτ_base_pos hτ_le_inc⟩,
    ?_, ?_⟩
  · 
    intro c r hBg
    let p : ℕ × ℕ := (c, r)
    have hp_all : p ∈ E_all := (hE_all_iff p).mpr hBg
    have hτ_le_p : τ_base ≤ τ_fn p := le_trans hτ_le_1 (hτ_1_le p hp_all)
    obtain ⟨_, hDisjA, hCrossB⟩ := hData_spec p hBg
    by_cases h_ne : (polyEdgeSeg2D polys c r ∩ segment ℝ u v).Nonempty
    · right
      have hp_cr : p ∈ E_cross := Finset.mem_filter.mpr ⟨hp_all, h_ne⟩
      have hs_mem : s_fn p ∈ S_cross := Finset.mem_image_of_mem s_fn hp_cr
      obtain ⟨_, _, hProps⟩ := hCrossB h_ne
      obtain ⟨hLin, hParam⟩ := hProps τ_base hτ_base_pos hτ_le_p
      exact ⟨s_fn p, hs_mem, κ_fn p, hκ_le_M p hp_cr,
        fun x hx => hLin x hx.1, hParam⟩
    · left
      exact hDisjA h_ne τ_base hτ_base_pos hτ_le_p
  · 
    intro c₁ r₁ c₂ r₂ hBg₁ hBg₂ hne₁₂
    rw [Set.disjoint_left]
    rintro x ⟨hx_seg₁, hx_strip₁⟩ ⟨hx_seg₂, _hx_strip₂⟩
    let p₁ : ℕ × ℕ := (c₁, r₁)
    let p₂ : ℕ × ℕ := (c₂, r₂)
    have hp₁_all : p₁ ∈ E_all := (hE_all_iff p₁).mpr hBg₁
    have hp₂_all : p₂ ∈ E_all := (hE_all_iff p₂).mpr hBg₂
    have hτ_le_p₁ : τ_base ≤ τ_fn p₁ := le_trans hτ_le_1 (hτ_1_le p₁ hp₁_all)
    have hτ_le_p₂ : τ_base ≤ τ_fn p₂ := le_trans hτ_le_1 (hτ_1_le p₂ hp₂_all)
    by_cases h_ne₁ : (polyEdgeSeg2D polys c₁ r₁ ∩ segment ℝ u v).Nonempty
    · by_cases h_ne₂ : (polyEdgeSeg2D polys c₂ r₂ ∩ segment ℝ u v).Nonempty
      · have hp₁_cr : p₁ ∈ E_cross := Finset.mem_filter.mpr ⟨hp₁_all, h_ne₁⟩
        have hp₂_cr : p₂ ∈ E_cross := Finset.mem_filter.mpr ⟨hp₂_all, h_ne₂⟩
        have hpair_mem : (p₁, p₂) ∈ Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁_cr, hp₂_cr⟩, hne₁₂⟩
        have hgap_12 : gap_pair ≤ |s_fn p₁ - s_fn p₂| := hgap_pair_le (p₁, p₂) hpair_mem
        have hLin₁ := (((hData_spec p₁ hBg₁).2.2 h_ne₁).2.2 τ_base hτ_base_pos hτ_le_p₁).1 x hx_seg₁
        have hLin₂ := (((hData_spec p₂ hBg₂).2.2 h_ne₂).2.2 τ_base hτ_base_pos hτ_le_p₂).1 x hx_seg₂
        obtain ⟨_, hBx0, hBx_le, _⟩ := sliverStrip_bary hx_strip₁
        have hs_diff : s_fn p₁ - s_fn p₂ = (κ_fn p₂ - κ_fn p₁) * baryCoordB u w v x := by
          linarith
        have habs_diff : |s_fn p₁ - s_fn p₂| = |κ_fn p₂ - κ_fn p₁| * baryCoordB u w v x := by
          rw [hs_diff, abs_mul, abs_of_nonneg hBx0]
        have hκ1 : |κ_fn p₁| ≤ M_slope := hκ_le_M p₁ hp₁_cr
        have hκ2 : |κ_fn p₂| ≤ M_slope := hκ_le_M p₂ hp₂_cr
        have hκ_sub : |κ_fn p₂ - κ_fn p₁| ≤ 2 * M_slope := by
          have htri := abs_sub (κ_fn p₂) (κ_fn p₁)
          linarith
        have hprod_le : |κ_fn p₂ - κ_fn p₁| * baryCoordB u w v x ≤
            (2 * M_slope) * (gap_pair / (4 * M_slope)) :=
          mul_le_mul hκ_sub (le_trans hBx_le hτ_le_gap) hBx0 (by linarith)
        have hsimp_rhs : (2 * M_slope) * (gap_pair / (4 * M_slope)) = gap_pair / 2 := by
          have hM_ne : M_slope ≠ 0 := ne_of_gt hM_slope_pos
          field_simp [hM_ne]
          ring
        linarith
      · have hDisj₂ := (hData_spec p₂ hBg₂).2.1 h_ne₂ τ_base hτ_base_pos hτ_le_p₂
        exact Set.disjoint_left.mp hDisj₂ hx_seg₂ _hx_strip₂
    · have hDisj₁ := (hData_spec p₁ hBg₁).2.1 h_ne₁ τ_base hτ_base_pos hτ_le_p₁
      exact Set.disjoint_left.mp hDisj₁ hx_seg₁ hx_strip₁


theorem sequential_bary_gp_subdivision_pts : ∀ (polys polys₀ : List (List R3)) (i : Fin polys.length) (i₀ : Fin polys₀.length)
      (m₀ K : ℕ) (L₁ : List R3) (U W V : R3)
      (bPt : ℝ × ℝ) (anchorPts : Set (ℝ × ℝ))
      (η_max τ_base τ_mid M_slope : ℝ) (S_cross : Set ℝ),
      IsRegularPolygonalLink polys →
      IsRegularPolygonalLink polys₀ →
      3 ≤ K →
      0 < η_max →
      0 < τ_base →
      0 < τ_mid →
      0 < M_slope →
      anchorPts.Finite →
      S_cross.Finite →
      S_cross ⊆ Set.Ioo (0 : ℝ) 1 →
      det2XY U W V ≠ 0 →
      ∃ (t : ℕ → ℝ) (μ η : ℝ) (pts : ℕ → R3),
        2 * η ≤ τ_mid ∧
        ValidSliverPts polys i L₁ U W V K τ_base M_slope S_cross t μ η pts ∧
        (∀ k : ℕ, 1 ≤ k → k < K →
          |baryCoordC (projXY U) (projXY W) (projXY V) (projXY (pts k)) - (k : ℝ) / (K : ℝ)| <
            1 / (40 * (K : ℝ)) ∧
          baryCoordB (projXY U) (projXY W) (projXY V) (projXY (pts k)) ∈ Set.Ioo (0 : ℝ) η_max ∧
          projXY (pts k) ∉ anchorPts ∧
          IsBgClearPt2D polys₀ i₀ m₀ bPt (projXY (pts k)) ∧
          (∀ q : ℝ × ℝ, (q ∈ anchorPts ∨ ∃ j ≤ K, q = projXY (pts j)) →
            q ≠ projXY (pts k) →
            IsBgClearChord2D polys₀ i₀ m₀ bPt q (projXY (pts k)) ∧
            IsBgClearChord2D polys₀ i₀ m₀ bPt (projXY (pts k)) q)) :=
by
  intro polys polys₀ i i₀ m₀ K L₁ U W V bPt anchorPts η_max τ_base τ_mid M_slope S_cross
    hReg hReg₀ hK hη_max hτ_base hτ_mid hM_slope hAnchor_fin hS_fin hS_sub hDet

  set u := projXY U
  set w := projXY W
  set v := projXY V
  set m_idx := L₁.length

  have hDet2D : det2D (w - u) (v - u) ≠ 0 := hDet
  have hK_pos_nat : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  set invK : ℝ := (K : ℝ)⁻¹
  have hinvK_pos : 0 < invK := inv_pos.mpr hK_pos

  have div_mul_K : ∀ a b : ℝ, a / (b * (K : ℝ)) = (a / b) * invK := by
    intro a b
    rw [div_mul_eq_div_div, div_eq_mul_inv]

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have lin_div_eq : ∀ (x y₁ a₁ y₂ a₂ d target : ℝ),
      d ≠ 0 → x * d + y₁ * a₁ + y₂ * a₂ = target * d →
      target = x + (y₁ / d) * a₁ + (y₂ / d) * a₂ := by
    intro x y₁ a₁ y₂ a₂ d target hd h
    apply mul_right_cancel₀ hd
    calc target * d
        = x * d + y₁ * a₁ + y₂ * a₂ := h.symm
      _ = x * d + (y₁ / d * d) * a₁ + (y₂ / d * d) * a₂ := by
          rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
      _ = (x + (y₁ / d) * a₁ + (y₂ / d) * a₂) * d := by ring

  have bary_decomp_2D : ∀ p : ℝ × ℝ,
      p = u + baryCoordB u w v p • (w - u) + baryCoordC u w v p • (v - u) := by
    intro p
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hDet2D
    ext <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact lin_div_eq _ _ _ _ _ _ _ hdet' (by ring)

  have bary_unique_2D : ∀ (p : ℝ × ℝ) (β γ : ℝ),
      p = u + β • (w - u) + γ • (v - u) →
      baryCoordB u w v p = β ∧ baryCoordC u w v p = γ := by
    intro p β γ hp
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hDet2D
    subst hp
    constructor <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact (div_eq_iff hdet').mpr (by ring)

  have projXY_lift : ∀ p : ℝ × ℝ, projXY (liftTriPlane U W V p) = p := by
    intro p
    unfold liftTriPlane
    rw [projXY_add, projXY_add, projXY_smul, projXY_smul, projXY_smul]
    change baryCoordA u w v p • u + baryCoordB u w v p • w + baryCoordC u w v p • v = p
    have h_eq : baryCoordA u w v p • u + baryCoordB u w v p • w + baryCoordC u w v p • v =
        u + baryCoordB u w v p • (w - u) + baryCoordC u w v p • (v - u) := by
      unfold baryCoordA
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    rw [h_eq]
    exact (bary_decomp_2D p).symm

  have lift_mem_convexHull : ∀ p : ℝ × ℝ,
      0 < baryCoordA u w v p →
      0 < baryCoordB u w v p →
      0 < baryCoordC u w v p →
      liftTriPlane U W V p ∈ convexHull ℝ ({U, W, V} : Set R3) := by
    intro p hα hβ hγ
    set α := baryCoordA u w v p
    set β := baryCoordB u w v p
    set γ := baryCoordC u w v p
    have hsum : α + β + γ = 1 := by dsimp [α, β, γ, baryCoordA]; ring
    set s := β + γ
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hConv := convex_convexHull ℝ ({U, W, V} : Set R3)
    have hU : U ∈ convexHull ℝ ({U, W, V} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hW : W ∈ convexHull ℝ ({U, W, V} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hV : V ∈ convexHull ℝ ({U, W, V} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hQ : (β / s) • W + (γ / s) • V ∈ convexHull ℝ ({U, W, V} : Set R3) :=
      hConv hW hV (div_nonneg hβ.le hs_pos.le) (div_nonneg hγ.le hs_pos.le)
        (by rw [← add_div, div_self hs_ne])
    have hP : α • U + s • ((β / s) • W + (γ / s) • V) ∈ convexHull ℝ ({U, W, V} : Set R3) :=
      hConv hU hQ hα.le hs_pos.le (by dsimp [s]; linarith)
    have h_comb : α • U + s • ((β / s) • W + (γ / s) • V) = liftTriPlane U W V p := by
      unfold liftTriPlane
      change α • U + s • ((β / s) • W + (γ / s) • V) = α • U + β • W + γ • V
      rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ β hs_ne, mul_div_cancel₀ γ hs_ne, ← add_assoc]
    rwa [h_comb] at hP

  have finite_pos_lower_bound : ∀ (α : Type) (A : Set α), A.Finite →
      ∀ f : α → ℝ, (∀ x ∈ A, 0 < f x) → ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ A, μ ≤ f x := by
    intro α A hA f
    refine Set.Finite.induction_on
      (motive := fun S _ => (∀ x ∈ S, 0 < f x) → ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ S, μ ≤ f x)
      A hA ?_ ?_
    · intro _
      exact ⟨1, one_pos, fun _ hx => False.elim hx⟩
    · intro a s _ _ ih hpos
      obtain ⟨μ₀, hμ₀, hle₀⟩ := ih (fun x hx => hpos x (Set.mem_insert_of_mem a hx))
      have hfa : 0 < f a := hpos a (Set.mem_insert a s)
      refine ⟨min μ₀ (f a), lt_min hμ₀ hfa, ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxs
      · exact min_le_right μ₀ (f x)
      · exact le_trans (min_le_left μ₀ (f a)) (hle₀ x hxs)

  let δ_t : ℝ := 1 / (160 * (K : ℝ))
  have hδ_t_eq : δ_t = (1 / 160 : ℝ) * invK := div_mul_K 1 160
  have hδ_t_pos : 0 < δ_t := by dsimp [δ_t]; positivity

  have ht_cand_ne : ∀ k : ℕ,
      (Set.Ioo ((k : ℝ) / (K : ℝ) - δ_t) ((k : ℝ) / (K : ℝ) + δ_t) \ S_cross).Nonempty := by
    intro k
    exact ((Set.Ioo_infinite (by linarith)).sdiff hS_fin).nonempty

  let t : ℕ → ℝ := fun k =>
    if 1 ≤ k ∧ k < K then Classical.choose (ht_cand_ne k)
    else if k = 0 then 0
    else 1

  have ht0 : t 0 = 0 := by simp [t]
  have htK : t K = 1 := by
    have hKne0 : K ≠ 0 := by omega
    simp [t, hKne0]

  have ht_int : ∀ k : ℕ, 1 ≤ k → k < K →
      t k ∈ Set.Ioo ((k : ℝ) / (K : ℝ) - δ_t) ((k : ℝ) / (K : ℝ) + δ_t) ∧ t k ∉ S_cross := by
    intro k hk1 hkK
    have hmem := Classical.choose_spec (ht_cand_ne k)
    simpa [t, hk1, hkK, Set.mem_sdiff] using hmem

  have ht_abs_160 : ∀ k : ℕ, 1 ≤ k → k < K →
      |t k - (k : ℝ) / (K : ℝ)| < 1 / (160 * (K : ℝ)) := by
    intro k hk1 hkK
    obtain ⟨⟨hlo, hhi⟩, _⟩ := ht_int k hk1 hkK
    exact abs_sub_lt_iff.mpr ⟨by dsimp [δ_t] at hhi; linarith, by dsimp [δ_t] at hlo; linarith⟩

  have ht_step : ∀ k : ℕ, k < K → 79 / (80 * (K : ℝ)) < t (k + 1) - t k := by
    intro k hkK
    rw [div_mul_K 79 80]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨⟨hlo, _⟩, _⟩ := ht_int 1 (by omega) (by omega)
      have h1 : ((1 : ℕ) : ℝ) / (K : ℝ) = 1 * invK := by
        simp [invK, div_eq_mul_inv]
      rw [ht0]
      linarith [hδ_t_eq, h1, hinvK_pos]
    · by_cases hk1K : k + 1 < K
      · obtain ⟨⟨_, hhi_k⟩, _⟩ := ht_int k hk_pos hkK
        obtain ⟨⟨hlo_k1, _⟩, _⟩ := ht_int (k + 1) (by omega) hk1K
        have hk_div : (k : ℝ) / (K : ℝ) = (k : ℝ) * invK := div_eq_mul_inv _ _
        have hk1_div : ((k + 1 : ℕ) : ℝ) / (K : ℝ) = (k : ℝ) * invK + 1 * invK := by
          push_cast
          rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
        linarith [hδ_t_eq, hk_div, hk1_div, hinvK_pos]
      · have hk1_eq : k + 1 = K := by omega
        obtain ⟨⟨_, hhi_k⟩, _⟩ := ht_int k hk_pos hkK
        have hk_r : (k : ℝ) = (K : ℝ) - 1 := by
          have : (k : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hk1_eq
          linarith
        have hk_div : (k : ℝ) / (K : ℝ) = 1 - 1 * invK := by
          rw [hk_r, sub_div, div_self hK_ne, div_eq_mul_inv]
        rw [hk1_eq, htK]
        linarith [hδ_t_eq, hk_div, hinvK_pos]

  have ht_strict_mono : ∀ k : ℕ, k < K → t k < t (k + 1) := by
    intro k hkK
    have hstep := ht_step k hkK
    have hpos : 0 < 79 / (80 * (K : ℝ)) := by positivity
    linarith

  let A_gap : Set (ℝ × ℕ) := S_cross ×ˢ {k : ℕ | k ≤ K}
  have hA_gap_fin : A_gap.Finite := hS_fin.prod (Set.finite_le_nat K)
  have hA_gap_pos : ∀ p ∈ A_gap, 0 < |p.1 - t p.2| := by
    rintro ⟨s, k⟩ ⟨hs_mem, hk_le⟩
    change k ≤ K at hk_le
    dsimp only
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := hS_sub hs_mem
    have hne : s ≠ t k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [ht0]; linarith [hs_ioo.1]
      · rcases lt_or_eq_of_le hk_le with hk_lt | rfl
        · intro heq
          exact (ht_int k hk_pos hk_lt).2 (heq ▸ hs_mem)
        · rw [htK]; linarith [hs_ioo.2]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)

  obtain ⟨μ, hμ_pos, hμ_le_pair⟩ :=
    finite_pos_lower_bound (ℝ × ℕ) A_gap hA_gap_fin (fun p : ℝ × ℕ => |p.1 - t p.2|) hA_gap_pos
  have hμ_gap : ∀ s ∈ S_cross, ∀ k ≤ K, μ ≤ |s - t k| :=
    fun s hs k hk => hμ_le_pair (s, k) ⟨hs, hk⟩

  have isBgClearChord2D_symm : ∀ (L : List (List R3)) (idx : Fin L.length) (m : ℕ)
      (bPt₀ q₁ q₂ : ℝ × ℝ),
      IsBgClearChord2D L idx m bPt₀ q₁ q₂ → IsBgClearChord2D L idx m bPt₀ q₂ q₁ := by
    intro L idx m bPt₀ q₁ q₂ ⟨hne, hV, hE, hX⟩
    refine ⟨hne.symm, ?_, ?_, ?_⟩
    · intro z hz hzq₂ hzq₁
      have h := hV z hz hzq₁ hzq₂
      have heq : det2D (q₁ - q₂) (z - q₂) = -det2D (q₂ - q₁) (z - q₁) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]
      exact neg_ne_zero.mpr h
    · intro c k hbg
      have h := hE c k hbg
      dsimp only at h ⊢
      have heq : ∀ d : ℝ × ℝ, det2D (q₁ - q₂) d = -det2D (q₂ - q₁) d := by
        intro d; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]
      exact neg_ne_zero.mpr h
    · intro c₁ k₁ c₂ k₂ hbg₁ hbg₂ hne_ck x hx₁ hx₂ hxq₂ hxq₁
      have h := hX c₁ k₁ c₂ k₂ hbg₁ hbg₂ hne_ck x hx₁ hx₂ hxq₁ hxq₂
      have heq : det2D (q₁ - q₂) (x - q₂) = -det2D (q₂ - q₁) (x - q₁) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]
      exact neg_ne_zero.mpr h

  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_open_edge_projXY : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 →
      projXY (plCurve P ((k : ℝ) + α)) =
        (1 - α) • projXY (P.getD k 0) + α • projXY (P.getD ((k + 1) % P.length) 0) := by
    intro P k hk α ⟨hα0, hα1⟩
    have hP_ne : P.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hP_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have hk1_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    set s : ℝ := (k : ℝ) + α
    have hs0 : 0 ≤ s := by dsimp [s]; positivity
    have hs_lt : s < (P.length : ℝ) := by dsimp [s]; linarith
    have hfl0 : Int.floor (s / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hs0 hP_pos.le, (div_lt_one hP_pos).mpr hs_lt⟩
    have hfl_s : Int.floor s = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by dsimp [s]; push_cast; linarith, by dsimp [s]; push_cast; linarith⟩
    have hnat_s : (Int.floor s).toNat = k := by
      rw [hfl_s]; exact Int.toNat_natCast k
    have hk_mod : k % P.length = k := Nat.mod_eq_of_lt hk
    have hsub_s : s - (k : ℝ) = α := by dsimp [s]; ring
    have hcurve : plCurve P s =
        (1 - α) • P.getD k 0 + α • P.getD ((k + 1) % P.length) 0 := by
      unfold plCurve
      simp only [hP_ne, ↓reduceDIte]
      have hs_red : s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) = s := by
        rw [hfl0]; simp
      simp only [hs_red, getElem_eq_getD_zero]
      rw [hnat_s, hk_mod, hsub_s]
    change projXY (plCurve P s) = _
    rw [hcurve, projXY_add, projXY_smul, projXY_smul]

  have edge_inter_subsingleton : ∀ (L : List (List R3)), IsRegularPolygonalLink L →
      ∀ (c₁ k₁ c₂ k₂ : ℕ),
        c₁ < L.length → k₁ < (L.getD c₁ []).length →
        c₂ < L.length → k₂ < (L.getD c₂ []).length →
        (c₁, k₁) ≠ (c₂, k₂) →
        (polyEdgeSeg2D L c₁ k₁ ∩ polyEdgeSeg2D L c₂ k₂).Subsingleton := by
    intro L hRegL c₁ k₁ c₂ k₂ hc₁ hk₁ hc₂ hk₂ hne_ck x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
    by_contra hxy
    set P₁ := L.getD c₁ []
    set P₂ := L.getD c₂ []
    set u₁ := projXY (P₁.getD k₁ 0)
    set w₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0)
    set u₂ := projXY (P₂.getD k₂ 0)
    set w₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0)
    change x ∈ segment ℝ u₁ w₁ at hx₁
    change y ∈ segment ℝ u₁ w₁ at hy₁
    change x ∈ segment ℝ u₂ w₂ at hx₂
    change y ∈ segment ℝ u₂ w₂ at hy₂
    rw [segment_eq_image] at hx₁ hy₁ hx₂ hy₂
    rcases hx₁ with ⟨α₁, ⟨hα₁0, hα₁1⟩, hx₁_eq⟩
    rcases hy₁ with ⟨β₁, ⟨hβ₁0, hβ₁1⟩, hy₁_eq⟩
    rcases hx₂ with ⟨α₂, ⟨hα₂0, hα₂1⟩, hx₂_eq⟩
    rcases hy₂ with ⟨β₂, ⟨hβ₂0, hβ₂1⟩, hy₂_eq⟩
    dsimp only at hx₁_eq hy₁_eq hx₂_eq hy₂_eq
    have hαβ₁ : α₁ ≠ β₁ := by
      intro heq
      apply hxy
      rw [← hx₁_eq, ← hy₁_eq, heq]
    have hαβ₂ : α₂ ≠ β₂ := by
      intro heq
      apply hxy
      rw [← hx₂_eq, ← hy₂_eq, heq]
    set γ₁ : ℝ := (α₁ + β₁) / 2
    set γ₂ : ℝ := (α₂ + β₂) / 2
    have hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [γ₁]
      rcases lt_or_gt_of_ne hαβ₁ with hlt | hgt <;> exact ⟨by linarith, by linarith⟩
    have hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [γ₂]
      rcases lt_or_gt_of_ne hαβ₂ with hlt | hgt <;> exact ⟨by linarith, by linarith⟩
    set mid : ℝ × ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hmid₁ : mid = (1 - γ₁) • u₁ + γ₁ • w₁ := by
      dsimp only [mid, γ₁]
      rw [← hx₁_eq, ← hy₁_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hmid₂ : mid = (1 - γ₂) • u₂ + γ₂ • w₂ := by
      dsimp only [mid, γ₂]
      rw [← hx₂_eq, ← hy₂_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    set s₁ : ℝ := (k₁ : ℝ) + γ₁
    set s₂ : ℝ := (k₂ : ℝ) + γ₂
    have hs₁_ioo : s₁ ∈ Set.Ioo (k₁ : ℝ) ((k₁ : ℝ) + 1) :=
      ⟨by dsimp [s₁]; linarith [hγ₁.1], by dsimp [s₁]; linarith [hγ₁.2]⟩
    have hs₂_ioo : s₂ ∈ Set.Ioo (k₂ : ℝ) ((k₂ : ℝ) + 1) :=
      ⟨by dsimp [s₂]; linarith [hγ₂.1], by dsimp [s₂]; linarith [hγ₂.2]⟩
    have hcs_ne : (c₁, s₁) ≠ (c₂, s₂) := by
      intro heq
      apply hne_ck
      have hc_eq : c₁ = c₂ := (Prod.mk.inj heq).1
      have hs_eq : s₁ = s₂ := (Prod.mk.inj heq).2
      have hk₁_lt : (k₁ : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by
        push_cast; dsimp [s₁, s₂] at hs_eq; linarith [hγ₁.1, hγ₂.2]
      have hk₂_lt : (k₂ : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by
        push_cast; dsimp [s₁, s₂] at hs_eq; linarith [hγ₂.1, hγ₁.2]
      have hk₁_lt_nat : k₁ < k₂ + 1 := Nat.cast_lt.mp hk₁_lt
      have hk₂_lt_nat : k₂ < k₁ + 1 := Nat.cast_lt.mp hk₂_lt
      exact Prod.ext hc_eq (by omega)
    have hP₁_eq : P₁ = L[c₁]'hc₁ := getD_nil_eq L c₁ hc₁
    have hP₂_eq : P₂ = L[c₂]'hc₂ := getD_nil_eq L c₂ hc₂
    have hk₁' : k₁ < (L[c₁]'hc₁).length := hP₁_eq ▸ hk₁
    have hk₂' : k₂ < (L[c₂]'hc₂).length := hP₂_eq ▸ hk₂
    have hcurve_eq : projXY (plCurve (L[c₁]'hc₁) s₁) = projXY (plCurve (L[c₂]'hc₂) s₂) := by
      rw [← hP₁_eq, ← hP₂_eq,
          plCurve_open_edge_projXY P₁ k₁ hk₁ γ₁ hγ₁,
          plCurve_open_edge_projXY P₂ k₂ hk₂ γ₂ hγ₂]
      exact hmid₁.symm.trans hmid₂
    obtain ⟨hdet_ne, _⟩ := hRegL.2.2.2
      ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩ s₁ hs₁_ioo s₂ hs₂_ioo hcs_ne hcurve_eq
    have hd₁_eq :
        projXY ((L[c₁]'hc₁)[(k₁ + 1) % (L[c₁]'hc₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁'))) -
          projXY ((L[c₁]'hc₁)[k₁]'hk₁') = w₁ - u₁ := by
      simp only [getElem_eq_getD_zero, ← hP₁_eq, u₁, w₁]
    have hd₂_eq :
        projXY ((L[c₂]'hc₂)[(k₂ + 1) % (L[c₂]'hc₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂'))) -
          projXY ((L[c₂]'hc₂)[k₂]'hk₂') = w₂ - u₂ := by
      simp only [getElem_eq_getD_zero, ← hP₂_eq, u₂, w₂]
    dsimp only at hdet_ne
    rw [hd₁_eq, hd₂_eq] at hdet_ne
    have hyx₁ : y - x = (β₁ - α₁) • (w₁ - u₁) := by
      rw [← hx₁_eq, ← hy₁_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hyx₂ : y - x = (β₂ - α₂) • (w₂ - u₂) := by
      rw [← hx₂_eq, ← hy₂_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hprod_zero :
        (β₁ - α₁) * (β₂ - α₂) *
          ((w₁ - u₁).1 * (w₂ - u₂).2 - (w₁ - u₁).2 * (w₂ - u₂).1) = 0 := by
      calc (β₁ - α₁) * (β₂ - α₂) *
              ((w₁ - u₁).1 * (w₂ - u₂).2 - (w₁ - u₁).2 * (w₂ - u₂).1)
          = ((β₁ - α₁) • (w₁ - u₁)).1 * ((β₂ - α₂) • (w₂ - u₂)).2 -
            ((β₁ - α₁) • (w₁ - u₁)).2 * ((β₂ - α₂) • (w₂ - u₂)).1 := by
              dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        _ = (y - x).1 * (y - x).2 - (y - x).2 * (y - x).1 := by
              rw [← hyx₁, ← hyx₂]
        _ = 0 := by ring
    exact mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hαβ₁.symm) (sub_ne_zero.mpr hαβ₂.symm))
      hdet_ne hprod_zero

  have regular_link_gp_avoidance_sets :
      ∀ (L : List (List R3)) (idx : Fin L.length) (m : ℕ) (bPt₀ : ℝ × ℝ) (F : Set (ℝ × ℝ)),
        IsRegularPolygonalLink L → F.Finite →
        ∃ (P_bad : Set (ℝ × ℝ)) (L_bad : Set ((ℝ × ℝ) × (ℝ × ℝ))),
          P_bad.Finite ∧ L_bad.Finite ∧
          (∀ l ∈ L_bad, l.2 ≠ (0, 0)) ∧
          (∀ p : ℝ × ℝ, p ∉ P_bad → (∀ l ∈ L_bad, det2D l.2 (p - l.1) ≠ 0) →
            p ∉ F ∧ IsBgClearPt2D L idx m bPt₀ p ∧
            (∀ q ∈ F, IsBgClearChord2D L idx m bPt₀ q p ∧ IsBgClearChord2D L idx m bPt₀ p q)) := by
    intro L idx m bPt₀ F hRegL hF_fin
    let Idx : Set (ℕ × ℕ) :=
      ⋃ c ∈ {c : ℕ | c < L.length}, (fun k : ℕ => (c, k)) '' {k : ℕ | k < (L.getD c []).length}
    have hIdx_fin : Idx.Finite :=
      (Set.finite_lt_nat L.length).biUnion (fun c _ =>
        (Set.finite_lt_nat (L.getD c []).length).image (fun k => (c, k)))
    have mem_Idx : ∀ e : ℕ × ℕ, e ∈ Idx ↔ e.1 < L.length ∧ e.2 < (L.getD e.1 []).length := by
      intro ⟨c, k⟩
      simp [Idx, and_comm]
    let BgIdx : Set (ℕ × ℕ) := {e ∈ Idx | e ≠ (idx.val, m)}
    have hBgIdx_fin : BgIdx.Finite := hIdx_fin.subset (fun _ h => h.1)
    let PairIdx : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {r ∈ Idx ×ˢ Idx | r.1 ≠ r.2}
    have hPairIdx_fin : PairIdx.Finite := (hIdx_fin.prod hIdx_fin).subset (fun _ h => h.1)
    let V_bg : Set (ℝ × ℝ) :=
      insert bPt₀ ((fun e : ℕ × ℕ => projXY ((L.getD e.1 []).getD e.2 0)) '' Idx)
    have hV_bg_fin : V_bg.Finite := (hIdx_fin.image _).insert bPt₀
    have mem_V_bg : ∀ z : ℝ × ℝ, IsBgVertOrB2D L bPt₀ z → z ∈ V_bg := by
      intro z hz
      rcases hz with h_eq | ⟨c, hc, k, hk, rfl⟩
      · rw [h_eq]; exact Set.mem_insert bPt₀ _
      · exact Set.mem_insert_of_mem bPt₀ ⟨(c, k), (mem_Idx (c, k)).mpr ⟨hc, hk⟩, rfl⟩
    let X_cross : Set (ℝ × ℝ) :=
      ⋃ r ∈ PairIdx, (polyEdgeSeg2D L r.1.1 r.1.2 ∩ polyEdgeSeg2D L r.2.1 r.2.2)
    have hX_cross_fin : X_cross.Finite := by
      apply hPairIdx_fin.biUnion
      rintro ⟨e₁, e₂⟩ ⟨⟨he₁, he₂⟩, hne⟩
      obtain ⟨hc₁, hk₁⟩ := (mem_Idx e₁).mp he₁
      obtain ⟨hc₂, hk₂⟩ := (mem_Idx e₂).mp he₂
      exact (edge_inter_subsingleton L hRegL e₁.1 e₁.2 e₂.1 e₂.2 hc₁ hk₁ hc₂ hk₂ hne).finite
    let edgeLine : ℕ × ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun e =>
      let P := L.getD e.1 []
      (projXY (P.getD e.2 0),
       projXY (P.getD ((e.2 + 1) % P.length) 0) - projXY (P.getD e.2 0))
    let D_edges : Set ((ℝ × ℝ) × (ℝ × ℝ)) := edgeLine '' BgIdx
    have hD_edges_fin : D_edges.Finite := hBgIdx_fin.image edgeLine
    have hD_edges_ne : ∀ l ∈ D_edges, l.2 ≠ (0, 0) := by
      rintro _ ⟨⟨c, k⟩, ⟨he_idx, _⟩, rfl⟩
      obtain ⟨hc, hk⟩ := (mem_Idx (c, k)).mp he_idx
      have hP_eq : L.getD c [] = L[c]'hc := getD_nil_eq L c hc
      have hk' : k < (L[c]'hc).length := hP_eq ▸ hk
      have hne_pt := hRegL.2.1 (L[c]'hc) (List.getElem_mem hc) ⟨k, hk'⟩
      dsimp only [edgeLine]
      rw [hP_eq]
      simp only [getElem_eq_getD_zero] at hne_pt
      exact sub_ne_zero.mpr hne_pt
    let fanAt : (ℝ × ℝ) → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun q =>
      ((fun z => (q, z - q)) '' {z ∈ V_bg | z ≠ q}) ∪
      ((fun l => (q, l.2)) '' D_edges) ∪
      ((fun x => (q, x - q)) '' {x ∈ X_cross | x ≠ q})
    have hfan_fin : ∀ q : ℝ × ℝ, (fanAt q).Finite := by
      intro q
      exact (((hV_bg_fin.subset (fun _ h => h.1)).image _).union
        (hD_edges_fin.image _)).union
        ((hX_cross_fin.subset (fun _ h => h.1)).image _)
    let P_bad : Set (ℝ × ℝ) := F ∪ V_bg
    let L_bad : Set ((ℝ × ℝ) × (ℝ × ℝ)) := D_edges ∪ (⋃ q ∈ F, fanAt q)
    refine ⟨P_bad, L_bad, hF_fin.union hV_bg_fin, hD_edges_fin.union (hF_fin.biUnion fun q _ => hfan_fin q), ?_, ?_⟩
    · intro l hl
      rcases hl with hlD | hlF
      · exact hD_edges_ne l hlD
      · rw [Set.mem_iUnion₂] at hlF
        rcases hlF with ⟨q, _, hfan⟩
        rcases hfan with (⟨z, ⟨_, hzq⟩, rfl⟩ | ⟨e, heD, rfl⟩) | ⟨x, ⟨_, hxq⟩, rfl⟩
        · exact sub_ne_zero.mpr hzq
        · exact hD_edges_ne e heD
        · exact sub_ne_zero.mpr hxq
    · intro p hp_not_bad hp_lines
      have hp_not_F : p ∉ F := fun hpF => hp_not_bad (Or.inl hpF)
      have hp_not_V : ¬ IsBgVertOrB2D L bPt₀ p :=
        fun hpV => hp_not_bad (Or.inr (mem_V_bg p hpV))
      have hp_clear_pt : IsBgClearPt2D L idx m bPt₀ p := by
        refine ⟨hp_not_V, ?_⟩
        intro c k ⟨hc, hk, hne_ck⟩
        have hl_mem : edgeLine (c, k) ∈ L_bad :=
          Or.inl ⟨(c, k), ⟨(mem_Idx (c, k)).mpr ⟨hc, hk⟩, hne_ck⟩, rfl⟩
        exact hp_lines (edgeLine (c, k)) hl_mem
      refine ⟨hp_not_F, hp_clear_pt, ?_⟩
      intro q hqF
      have hqp : q ≠ p := fun heq => hp_not_F (heq ▸ hqF)
      have h_fwd : IsBgClearChord2D L idx m bPt₀ q p := by
        refine ⟨hqp, ?_, ?_, ?_⟩
        · intro z hz hzq _
          have hl_mem : (q, z - q) ∈ L_bad := by
            right
            rw [Set.mem_iUnion₂]
            exact ⟨q, hqF, Or.inl (Or.inl ⟨z, ⟨mem_V_bg z hz, hzq⟩, rfl⟩)⟩
          have h := hp_lines (q, z - q) hl_mem
          have heq : det2D (p - q) (z - q) = -det2D (z - q) (p - q) := by
            dsimp only [det2D]; ring
          rw [heq]
          exact neg_ne_zero.mpr h
        · intro c k ⟨hc, hk, hne_ck⟩
          have heD : edgeLine (c, k) ∈ D_edges :=
            ⟨(c, k), ⟨(mem_Idx (c, k)).mpr ⟨hc, hk⟩, hne_ck⟩, rfl⟩
          have hl_mem : (q, (edgeLine (c, k)).2) ∈ L_bad := by
            right
            rw [Set.mem_iUnion₂]
            exact ⟨q, hqF, Or.inl (Or.inr ⟨edgeLine (c, k), heD, rfl⟩)⟩
          have h := hp_lines (q, (edgeLine (c, k)).2) hl_mem
          dsimp only [edgeLine] at h ⊢
          have heq : ∀ d : ℝ × ℝ, det2D (p - q) d = -det2D d (p - q) := by
            intro d; dsimp only [det2D]; ring
          rw [heq]
          exact neg_ne_zero.mpr h
        · intro c₁ k₁ c₂ k₂ ⟨hc₁, hk₁, _⟩ ⟨hc₂, hk₂, _⟩ hne_ck x hx₁ hx₂ hxq _
          have hx_mem : x ∈ X_cross := by
            rw [Set.mem_iUnion₂]
            exact ⟨((c₁, k₁), (c₂, k₂)),
              ⟨⟨(mem_Idx (c₁, k₁)).mpr ⟨hc₁, hk₁⟩, (mem_Idx (c₂, k₂)).mpr ⟨hc₂, hk₂⟩⟩, hne_ck⟩,
              ⟨hx₁, hx₂⟩⟩
          have hl_mem : (q, x - q) ∈ L_bad := by
            right
            rw [Set.mem_iUnion₂]
            exact ⟨q, hqF, Or.inr ⟨x, ⟨hx_mem, hxq⟩, rfl⟩⟩
          have h := hp_lines (q, x - q) hl_mem
          have heq : det2D (p - q) (x - q) = -det2D (x - q) (p - q) := by
            dsimp only [det2D]; ring
          rw [heq]
          exact neg_ne_zero.mpr h
      exact ⟨h_fwd, isBgClearChord2D_symm L idx m bPt₀ q p h_fwd⟩

  have cramer_nondeg : ∀ d : ℝ × ℝ, d ≠ (0, 0) →
      det2D d (w - u) ≠ 0 ∨ det2D d (v - u) ≠ 0 := by
    intro d hd_ne
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    rcases hboth with ⟨hmB, hmC⟩
    apply hd_ne
    ext
    · have hid : -d.1 * det2D (w - u) (v - u) =
          (v.1 - u.1) * det2D d (w - u) - (w.1 - u.1) * det2D d (v - u) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hmB, hmC, mul_zero, mul_zero, sub_zero] at hid
      have := (mul_eq_zero.mp hid).resolve_right hDet2D
      dsimp only; linarith
    · have hid : -d.2 * det2D (w - u) (v - u) =
          (v.2 - u.2) * det2D d (w - u) - (w.2 - u.2) * det2D d (v - u) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hmB, hmC, mul_zero, mul_zero, sub_zero] at hid
      have := (mul_eq_zero.mp hid).resolve_right hDet2D
      dsimp only; linarith

  let ClearBoth : Set (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun F q =>
    q ∉ F ∧
    IsBgClearPt2D polys i m_idx u q ∧
    IsBgClearPt2D polys₀ i₀ m₀ bPt q ∧
    (∀ z ∈ F,
      IsBgClearChord2D polys i m_idx u z q ∧
      IsBgClearChord2D polys i m_idx u q z ∧
      IsBgClearChord2D polys₀ i₀ m₀ bPt z q ∧
      IsBgClearChord2D polys₀ i₀ m₀ bPt q z)

  have exists_skew_gp_pt : ∀ (F : Set (ℝ × ℝ)) (γ₁ γ₂ m₁ m₂ : ℝ),
      F.Finite → γ₁ < γ₂ → γ₂ < 1 → m₁ < m₂ →
      ∃ q : ℝ × ℝ,
        baryCoordC u w v q ∈ Set.Ioo γ₁ γ₂ ∧
        baryCoordB u w v q / (1 - baryCoordC u w v q) ∈ Set.Ioo m₁ m₂ ∧
        ClearBoth F q := by
    intro F γ₁ γ₂ m₁ m₂ hF_fin hγ_lt hγ₂_lt1 hm_lt
    obtain ⟨P₁, L₁_bad, hP₁_fin, hL₁_fin, hL₁_ne, hClr₁⟩ :=
      regular_link_gp_avoidance_sets polys i m_idx u F hReg hF_fin
    obtain ⟨P₂, L₂_bad, hP₂_fin, hL₂_fin, hL₂_ne, hClr₂⟩ :=
      regular_link_gp_avoidance_sets polys₀ i₀ m₀ bPt F hReg₀ hF_fin
    let P_bad := P₁ ∪ P₂
    let L_bad := L₁_bad ∪ L₂_bad
    have hP_fin : P_bad.Finite := hP₁_fin.union hP₂_fin
    have hL_fin : L_bad.Finite := hL₁_fin.union hL₂_fin
    have hL_ne : ∀ l ∈ L_bad, l.2 ≠ (0, 0) := by
      intro l hl
      rcases hl with hl₁ | hl₂
      · exact hL₁_ne l hl₁
      · exact hL₂_ne l hl₂
    let Bad_γ : Set ℝ :=
      (baryCoordC u w v '' P_bad) ∪
      ((fun l : (ℝ × ℝ) × (ℝ × ℝ) => -det2D l.2 (u - l.1) / det2D l.2 (v - u)) '' L_bad)
    have hBad_γ_fin : Bad_γ.Finite := (hP_fin.image _).union (hL_fin.image _)
    obtain ⟨γ, hγ_ioo, hγ_not_bad⟩ :=
      ((Set.Ioo_infinite hγ_lt).sdiff hBad_γ_fin).nonempty
    have h1γ_pos : 0 < 1 - γ := by linarith [hγ_ioo.2]
    have hβ_lt : m₁ * (1 - γ) < m₂ * (1 - γ) := mul_lt_mul_of_pos_right hm_lt h1γ_pos
    let Bad_β : Set ℝ :=
      (fun l : (ℝ × ℝ) × (ℝ × ℝ) =>
        -(det2D l.2 (u - l.1) + γ * det2D l.2 (v - u)) / det2D l.2 (w - u)) '' L_bad
    have hBad_β_fin : Bad_β.Finite := hL_fin.image _
    obtain ⟨β, hβ_ioo, hβ_not_bad⟩ :=
      ((Set.Ioo_infinite hβ_lt).sdiff hBad_β_fin).nonempty
    let q : ℝ × ℝ := u + β • (w - u) + γ • (v - u)
    obtain ⟨hqB, hqC⟩ := bary_unique_2D q β γ rfl
    have hq_not_P : q ∉ P_bad := by
      intro hqP
      apply hγ_not_bad
      left
      exact ⟨q, hqP, hqC⟩
    have hq_lines : ∀ l ∈ L_bad, det2D l.2 (q - l.1) ≠ 0 := by
      intro l hl hzero
      have hexp : det2D l.2 (q - l.1) =
          det2D l.2 (u - l.1) + β * det2D l.2 (w - u) + γ * det2D l.2 (v - u) := by
        dsimp only [q, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hexp] at hzero
      by_cases hmB : det2D l.2 (w - u) = 0
      · have hmC : det2D l.2 (v - u) ≠ 0 :=
          (cramer_nondeg l.2 (hL_ne l hl)).resolve_left (not_not.mpr hmB)
        rw [hmB, mul_zero, add_zero] at hzero
        have hγ_eq : γ = -det2D l.2 (u - l.1) / det2D l.2 (v - u) :=
          eq_div_of_mul_eq hmC (by linarith)
        exact hγ_not_bad (Or.inr ⟨l, hl, hγ_eq.symm⟩)
      · have hβ_eq : β = -(det2D l.2 (u - l.1) + γ * det2D l.2 (v - u)) / det2D l.2 (w - u) :=
          eq_div_of_mul_eq hmB (by linarith)
        exact hβ_not_bad ⟨l, hl, hβ_eq.symm⟩
    obtain ⟨hq_not_F, hpt₁, hch₁⟩ :=
      hClr₁ q (fun h => hq_not_P (Or.inl h)) (fun l hl => hq_lines l (Or.inl hl))
    obtain ⟨_, hpt₂, hch₂⟩ :=
      hClr₂ q (fun h => hq_not_P (Or.inr h)) (fun l hl => hq_lines l (Or.inr hl))
    refine ⟨q, ?_, ?_, ⟨hq_not_F, hpt₁, hpt₂, ?_⟩⟩
    · rwa [hqC]
    · rw [hqB, hqC]
      exact ⟨(lt_div_iff₀ h1γ_pos).mpr hβ_ioo.1, (div_lt_iff₀ h1γ_pos).mpr hβ_ioo.2⟩
    · intro z hz
      exact ⟨(hch₁ z hz).1, (hch₁ z hz).2, (hch₂ z hz).1, (hch₂ z hz).2⟩

  let η : ℝ :=
    min η_max (min (τ_mid / 2) (min (τ_base / 2) (min (μ / (16 * M_slope)) (1 / (160 * (K : ℝ))))))
  let δ_V : ℝ := min (1 / (160 * (K : ℝ))) (μ / 8)
  let δ_m : ℝ := η / (8 * (K : ℝ))

  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min hη_max (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hη_le_max : η ≤ η_max := min_le_left _ _
  have hη_le_mid : η ≤ τ_mid / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_base : η ≤ τ_base / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_le_slope : η ≤ μ / (16 * M_slope) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη_le_160K : η ≤ 1 / (160 * (K : ℝ)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))

  have h2η_mid : 2 * η ≤ τ_mid := by linarith
  have h2η_base : 2 * η ≤ τ_base := by linarith
  have h2η_slope : 2 * η * M_slope < μ / 4 := by
    have h1 : 2 * η * M_slope ≤ 2 * (μ / (16 * M_slope)) * M_slope :=
      mul_le_mul_of_nonneg_right (by linarith) hM_slope.le
    have h2 : 2 * (μ / (16 * M_slope)) * M_slope = μ / 8 := by
      have hM_ne : M_slope ≠ 0 := hM_slope.ne'
      field_simp [hM_ne]
      ring
    linarith [hμ_pos]

  have hδ_V_pos : 0 < δ_V := lt_min (by positivity) (by positivity)
  have hδ_V_le_160K : δ_V ≤ (1 / 160 : ℝ) * invK := by
    rw [← div_mul_K 1 160]
    exact min_le_left _ _
  have hδ_V_le_μ8 : δ_V ≤ μ / 8 := min_le_right _ _
  have hδ_m_pos : 0 < δ_m := by dsimp [δ_m]; positivity
  have hδ_m_eq : δ_m = (1 / 8 : ℝ) * (η * invK) := by
    dsimp [δ_m]
    rw [div_mul_K η 8]
    ring

  have ht_bounds : ∀ k : ℕ, 1 ≤ k → k < K →
      (159 / 160 : ℝ) * invK < t k ∧ t k < 1 - (159 / 160 : ℝ) * invK := by
    intro k hk1 hkK
    obtain ⟨⟨hlo, hhi⟩, _⟩ := ht_int k hk1 hkK
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_le_Km1 : (k : ℝ) ≤ (K : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hkK
      linarith
    have hdiv_lo : 1 * invK ≤ (k : ℝ) / (K : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hk_ge1 hinvK_pos.le
    have hdiv_hi : (k : ℝ) / (K : ℝ) ≤ 1 - 1 * invK := by
      have h1 : (k : ℝ) / (K : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) :=
        div_le_div_of_nonneg_right hk_le_Km1 hK_pos.le
      have h2 : ((K : ℝ) - 1) / (K : ℝ) = 1 - 1 * invK := by
        rw [sub_div, div_self hK_ne, div_eq_mul_inv]
      linarith
    exact ⟨by linarith [hδ_t_eq], by linarith [hδ_t_eq]⟩

  let F₀ : Set (ℝ × ℝ) := insert u (insert v anchorPts)
  have hF₀_fin : F₀.Finite := (hAnchor_fin.insert v).insert u

  have chain_prefix : ∀ n : ℕ, n ≤ K →
      ∃ p : ℕ → ℝ × ℝ, ∀ k : ℕ, 1 ≤ k → k < n →
        baryCoordC u w v (p k) ∈ Set.Ioo (t k - δ_V) (t k + δ_V) ∧
        baryCoordB u w v (p k) / (1 - baryCoordC u w v (p k)) ∈
          Set.Ioo (η * t k - δ_m) (η * t k + δ_m) ∧
        ClearBoth (F₀ ∪ p '' {j : ℕ | 1 ≤ j ∧ j < k}) (p k) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨fun _ => (0, 0), fun k _ hk0 => False.elim (Nat.not_lt_zero k hk0)⟩
    | succ n ih =>
        intro hn1K
        have hnK : n < K := Nat.lt_of_succ_le hn1K
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · exact ⟨fun _ => (0, 0), fun k hk1 hk1' => by omega⟩
        · obtain ⟨p_prev, hp_prev⟩ := ih (le_of_lt hnK)
          let Fn : Set (ℝ × ℝ) := F₀ ∪ p_prev '' {j : ℕ | 1 ≤ j ∧ j < n}
          have hFn_fin : Fn.Finite :=
            hF₀_fin.union (((Set.finite_lt_nat n).subset (fun _ h => h.2)).image p_prev)
          have hγn_hi_lt1 : t n + δ_V < 1 := by
            have htn := (ht_bounds n hn_pos hnK).2
            linarith [hδ_V_le_160K, hinvK_pos]
          obtain ⟨qn, hqn_γ, hqn_m, hqn_clr⟩ :=
            exists_skew_gp_pt Fn (t n - δ_V) (t n + δ_V) (η * t n - δ_m) (η * t n + δ_m)
              hFn_fin (by linarith) hγn_hi_lt1 (by linarith)
          let p_next : ℕ → ℝ × ℝ := fun r => if r = n then qn else p_prev r
          have himg_eq : ∀ k : ℕ, k ≤ n →
              p_next '' {j : ℕ | 1 ≤ j ∧ j < k} = p_prev '' {j : ℕ | 1 ≤ j ∧ j < k} := by
            intro k hkn
            apply Set.image_congr
            intro j ⟨_, hjk⟩
            have hjn : j ≠ n := by omega
            simp [p_next, hjn]
          refine ⟨p_next, ?_⟩
          intro k hk1 hk_lt
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hkn | rfl
          · have hkn_ne : k ≠ n := ne_of_lt hkn
            rw [himg_eq k (le_of_lt hkn)]
            simpa only [p_next, hkn_ne, ↓reduceIte] using hp_prev k hk1 hkn
          · rw [himg_eq k (le_refl k)]
            simpa only [p_next, ↓reduceIte] using ⟨hqn_γ, hqn_m, hqn_clr⟩

  obtain ⟨p, hp⟩ := chain_prefix K (le_refl K)

  let pts : ℕ → R3 := fun k =>
    if k = 0 then U else if k = K then V else liftTriPlane U W V (p k)

  have hpts0 : pts 0 = U := by simp [pts]
  have hptsK : pts K = V := by
    have hKne0 : K ≠ 0 := by omega
    simp [pts, hKne0]
  have hpts_int : ∀ k : ℕ, 1 ≤ k → k < K → pts k = liftTriPlane U W V (p k) := by
    intro k hk1 hkK
    have hk0 : k ≠ 0 := by omega
    have hkK' : k ≠ K := by omega
    simp [pts, hk0, hkK']
  have hpts_proj : ∀ k : ℕ, 1 ≤ k → k < K → projXY (pts k) = p k := by
    intro k hk1 hkK
    rw [hpts_int k hk1 hkK, projXY_lift]

  have h_int_bounds : ∀ k : ℕ, 1 ≤ k → k < K →
      |baryCoordC u w v (p k) - t k| < min (1 / (80 * (K : ℝ))) (μ / 4) ∧
      |t k - (k : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) ∧
      |baryCoordC u w v (p k) - (k : ℝ) / (K : ℝ)| < 1 / (40 * (K : ℝ)) ∧
      39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (p k) ∧
      39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (p k) ∧
      baryCoordB u w v (p k) ∈ Set.Ioo (0 : ℝ) η ∧
      baryCoordB u w v (p k) / (1 - baryCoordC u w v (p k)) ∈ Set.Ioo (0 : ℝ) η := by
    intro k hk1 hkK
    obtain ⟨hγ_ioo, hm_ioo, _⟩ := hp k hk1 hkK
    obtain ⟨ht_lo, ht_hi⟩ := ht_bounds k hk1 hkK
    set γk := baryCoordC u w v (p k)
    set βk := baryCoordB u w v (p k)
    set αk := baryCoordA u w v (p k)
    set mk := βk / (1 - γk)
    have hγ_abs : |γk - t k| < δ_V :=
      abs_sub_lt_iff.mpr ⟨by linarith [hγ_ioo.2], by linarith [hγ_ioo.1]⟩
    have ht_abs := ht_abs_160 k hk1 hkK
    have h160_eq : 1 / (160 * (K : ℝ)) = (1 / 160 : ℝ) * invK := div_mul_K 1 160
    have h80_eq : 1 / (80 * (K : ℝ)) = (1 / 80 : ℝ) * invK := div_mul_K 1 80
    have h40_eq : 1 / (40 * (K : ℝ)) = (1 / 40 : ℝ) * invK := div_mul_K 1 40
    have h39_eq : 39 / (80 * (K : ℝ)) = (39 / 80 : ℝ) * invK := div_mul_K 39 80
    have hγ_min : |γk - t k| < min (1 / (80 * (K : ℝ))) (μ / 4) := by
      apply lt_min
      · linarith [hδ_V_le_160K, h80_eq, hinvK_pos]
      · linarith [hδ_V_le_μ8, hμ_pos]
    have ht_80 : |t k - (k : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) := by
      linarith [h160_eq, h80_eq, hinvK_pos]
    have hγ_40 : |γk - (k : ℝ) / (K : ℝ)| < 1 / (40 * (K : ℝ)) := by
      have htri : |γk - (k : ℝ) / (K : ℝ)| ≤ |γk - t k| + |t k - (k : ℝ) / (K : ℝ)| := by
        have : γk - (k : ℝ) / (K : ℝ) = (γk - t k) + (t k - (k : ℝ) / (K : ℝ)) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith [hδ_V_le_160K, h160_eq, h40_eq, hinvK_pos]
    have hγ_lo : (158 / 160 : ℝ) * invK < γk := by
      linarith [hγ_ioo.1, ht_lo, hδ_V_le_160K]
    have hγ_hi : γk < 1 - (158 / 160 : ℝ) * invK := by
      linarith [hγ_ioo.2, ht_hi, hδ_V_le_160K]
    have hγ_ge_39 : 39 / (80 * (K : ℝ)) ≤ γk := by
      linarith [h39_eq, hinvK_pos]
    have h1γ_pos : 0 < 1 - γk := by linarith [hinvK_pos]
    have h1γ_lt1 : 1 - γk < 1 := by linarith [hinvK_pos]
    have hη_t_lo : (159 / 160 : ℝ) * (η * invK) < η * t k := by
      have := mul_lt_mul_of_pos_left ht_lo hη_pos
      linarith
    have hη_t_hi : η * t k < η - (159 / 160 : ℝ) * (η * invK) := by
      have := mul_lt_mul_of_pos_left ht_hi hη_pos
      linarith
    have hη_invK_pos : 0 < η * invK := mul_pos hη_pos hinvK_pos
    have hmk_pos : 0 < mk := by
      have := hm_ioo.1
      linarith [hδ_m_eq]
    have hmk_lt_η : mk < η := by
      have := hm_ioo.2
      linarith [hδ_m_eq]
    have hβk_eq : βk = mk * (1 - γk) := by
      dsimp [mk]
      exact (div_mul_cancel₀ βk h1γ_pos.ne').symm
    have hβk_pos : 0 < βk := by
      rw [hβk_eq]
      exact mul_pos hmk_pos h1γ_pos
    have hβk_lt_η : βk < η := by
      rw [hβk_eq]
      nlinarith
    have hαk_ge_39 : 39 / (80 * (K : ℝ)) ≤ αk := by
      have hα_def : αk = 1 - βk - γk := rfl
      have hη_le : η ≤ (1 / 160 : ℝ) * invK := by rwa [← h160_eq]
      linarith [h39_eq, hinvK_pos]
    exact ⟨hγ_min, ht_80, hγ_40, hγ_ge_39, hαk_ge_39, ⟨hβk_pos, hβk_lt_η⟩, ⟨hmk_pos, hmk_lt_η⟩⟩

  have both_links_chord_clear : ∀ (k : ℕ), 1 ≤ k → k < K →
      ∀ q : ℝ × ℝ, (q ∈ anchorPts ∨ ∃ j ≤ K, q = projXY (pts j)) →
        q ≠ p k →
        IsBgClearChord2D polys i m_idx u q (p k) ∧
        IsBgClearChord2D polys i m_idx u (p k) q ∧
        IsBgClearChord2D polys₀ i₀ m₀ bPt q (p k) ∧
        IsBgClearChord2D polys₀ i₀ m₀ bPt (p k) q := by
    intro k hk1 hkK q hq hq_ne
    have hclr_k := (hp k hk1 hkK).2.2.2.2.2
    rcases hq with hq_anc | ⟨j, hjK, rfl⟩
    · exact hclr_k q (Or.inl (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v hq_anc)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [hpts0]
        exact hclr_k u (Or.inl (Set.mem_insert u _))
      · rcases lt_or_eq_of_le hjK with hj_lt | rfl
        · rw [hpts_proj j hj1 hj_lt] at hq_ne ⊢
          have hjk_ne : j ≠ k := fun heq => hq_ne (heq ▸ rfl)
          rcases lt_or_gt_of_ne hjk_ne with hjk | hkj
          · exact hclr_k (p j) (Or.inr ⟨j, ⟨hj1, hjk⟩, rfl⟩)
          · have hclr_j := (hp j hj1 hj_lt).2.2.2.2.2 (p k) (Or.inr ⟨k, ⟨hk1, hkj⟩, rfl⟩)
            exact ⟨hclr_j.2.1, hclr_j.1, hclr_j.2.2.2, hclr_j.2.2.1⟩
        · rw [hptsK]
          exact hclr_k v (Or.inl (Set.mem_insert_of_mem u (Set.mem_insert v anchorPts)))

  refine ⟨t, μ, η, pts, h2η_mid, ?_, ?_⟩
  · refine ⟨hpts0, hptsK, ht0, htK, hμ_pos, hη_pos, h2η_base, h2η_slope,
      hμ_gap, ht_strict_mono, ?_, ?_, ?_⟩
    · intro k hk1 hkK
      obtain ⟨hγ_min, ht_80, _, hγ_39, hα_39, hβ_ioo, _⟩ := h_int_bounds k hk1 hkK
      have hα_pos : 0 < baryCoordA u w v (p k) :=
        lt_of_lt_of_le (by positivity) hα_39
      have hγ_pos : 0 < baryCoordC u w v (p k) :=
        lt_of_lt_of_le (by positivity) hγ_39
      have hconv_k : pts k ∈ convexHull ℝ ({U, W, V} : Set R3) := by
        rw [hpts_int k hk1 hkK]
        exact lift_mem_convexHull (p k) hα_pos hβ_ioo.1 hγ_pos
      rw [hpts_proj k hk1 hkK]
      exact ⟨hpts_int k hk1 hkK, hconv_k, hγ_min, ht_80, hγ_39, hα_39, hβ_ioo,
        (hp k hk1 hkK).2.2.2.1⟩
    · intro j hj1K
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [hpts0, hpts_proj 1 (by omega) hj1K]
        have hbB_u : baryCoordB u w v u = 0 := by
          have h0 : det2D (u - u) (v - u) = 0 := by
            dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          unfold baryCoordB
          rw [h0, zero_div]
        change baryCoordB u w v u / (1 - baryCoordC u w v u) < _ ∧ _
        rw [hbB_u, zero_div]
        exact (h_int_bounds 1 (by omega) hj1K).2.2.2.2.2.2
      · have hjK : j < K := Nat.lt_of_succ_lt hj1K
        rw [hpts_proj j hj_pos hjK, hpts_proj (j + 1) (by omega) hj1K]
        have hm_j := (hp j hj_pos hjK).2.1.2
        have hm_j1 := (hp (j + 1) (by omega) hj1K).2.1.1
        have hm_j1_lt_η := (h_int_bounds (j + 1) (by omega) hj1K).2.2.2.2.2.2.2
        have ht_diff := ht_step j hjK
        rw [div_mul_K 79 80] at ht_diff
        have hη_diff : (79 / 80 : ℝ) * (η * invK) < η * (t (j + 1) - t j) := by
          have := mul_lt_mul_of_pos_left ht_diff hη_pos
          linarith
        have hη_invK_pos : 0 < η * invK := mul_pos hη_pos hinvK_pos
        exact ⟨by linarith [hδ_m_eq], hm_j1_lt_η⟩
    · intro j₁ hj₁K j₂ hj₂K h_int_or hne_proj
      rcases h_int_or with ⟨hj₁_1, hj₁_lt⟩ | ⟨hj₂_1, hj₂_lt⟩
      · have h := both_links_chord_clear j₁ hj₁_1 hj₁_lt (projXY (pts j₂))
          (Or.inr ⟨j₂, hj₂K, rfl⟩)
          (by rwa [← hpts_proj j₁ hj₁_1 hj₁_lt, ne_comm])
        rw [hpts_proj j₁ hj₁_1 hj₁_lt]
        exact h.2.1
      · have h := both_links_chord_clear j₂ hj₂_1 hj₂_lt (projXY (pts j₁))
          (Or.inr ⟨j₁, hj₁K, rfl⟩)
          (by rwa [← hpts_proj j₂ hj₂_1 hj₂_lt])
        rw [hpts_proj j₂ hj₂_1 hj₂_lt]
        exact h.1
  · intro k hk1 hkK
    obtain ⟨_, _, hγ_40, _, _, hβ_ioo, _⟩ := h_int_bounds k hk1 hkK
    rw [hpts_proj k hk1 hkK]
    refine ⟨hγ_40, ⟨hβ_ioo.1, lt_of_lt_of_le hβ_ioo.2 hη_le_max⟩, ?_,
      (hp k hk1 hkK).2.2.2.2.1, ?_⟩
    · intro hanc
      exact (hp k hk1 hkK).2.2.1
        (Or.inl (Set.mem_insert_of_mem u (Set.mem_insert_of_mem v hanc)))
    · intro q hq hq_ne
      have h := both_links_chord_clear k hk1 hkK q hq hq_ne
      exact ⟨h.2.2.1, h.2.2.2⟩


theorem monotone_bary_chain_embedded : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ : List R3) (U W V : R3) (L₂ C : List R3),
      IsEmbeddedPolygonalLink polys →
      1 ≤ L₁.length →
      3 ≤ C.length →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({U, W, V} : Set R3) = segment ℝ U V →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({U, W, V} : Set R3))) →
      (∀ h0 : 0 < C.length, C[0]'h0 = U) →
      (∀ hlast : C.length - 1 < C.length, C[C.length - 1]'hlast = V) →
      (∀ r : Fin C.length, C[r.val]'r.isLt ∈ convexHull ℝ ({U, W, V} : Set R3)) →
      (∀ (r : ℕ) (hr : r + 1 < C.length), 1 ≤ r →
        0 < baryCoordB (projXY U) (projXY W) (projXY V) (projXY (C[r]'(Nat.lt_of_succ_lt hr)))) →
      (∀ (r : ℕ) (hr : r + 1 < C.length),
        baryCoordC (projXY U) (projXY W) (projXY V) (projXY (C[r]'(Nat.lt_of_succ_lt hr))) <
          baryCoordC (projXY U) (projXY W) (projXY V) (projXY (C[r + 1]'hr))) →
      IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ C ++ L₂)) ∧
      (∀ x ∈ plPolyImage (L₁ ++ C ++ L₂), x ∈ convexHull ℝ ({U, W, V} : Set R3) →
        ∃ (r : ℕ) (hr : r + 1 < C.length),
          x ∈ segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr)) :=
by
  intro polys i L₁ U W V L₂ C
    hEmb hL₁ hC_len hPi _hDet hInt hDisj hC0 hClast hC_conv _hbB_pos hc_mono

  set P₀ : List R3 := L₁ ++ [U, V] ++ L₂
  set P' : List R3 := L₁ ++ C ++ L₂
  set m : ℕ := L₁.length
  set c_len : ℕ := C.length
  set q : ℕ := c_len - 1
  set d : ℕ := c_len - 2
  set N₀ : ℕ := P₀.length
  set N' : ℕ := P'.length

  have hN₀_eq : N₀ = m + 2 + L₂.length := by
    simp [N₀, P₀, m]
  have hN'_eq : N' = m + c_len + L₂.length := by
    simp [N', P', m, c_len]
  have hN'_N₀ : N' = N₀ + d := by
    omega

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_unit_eval : ∀ (P : List R3) (k : ℕ) (hk : k < P.length)
      (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      plCurve P ((k : ℝ) + α) =
        (1 - α) • P.getD k 0 + α • P.getD ((k + 1) % P.length) 0 := by
    intro P k hk α ⟨hα0, hα1⟩
    have hk1_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hk)
    have ht_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    refine ⟨ht_mem, ?_⟩
    have hP_ne : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have hfl_div : Int.floor (((k : ℝ) + α) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr ht_mem.2⟩
    unfold plCurve
    rw [dif_neg hP_ne]
    dsimp only
    simp only [getElem_eq_getD_zero]
    have hs_eq : (k : ℝ) + α - (P.length : ℝ) *
        (Int.floor (((k : ℝ) + α) / (P.length : ℝ)) : ℝ) = (k : ℝ) + α := by
      rw [hfl_div]
      simp
    have hfl_k : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat_k : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl_k]
      exact Int.toNat_natCast k
    have hmod_k : k % P.length = k := Nat.mod_eq_of_lt hk
    have hsub_α : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hs_eq, hnat_k, hmod_k, hsub_α]

  have ico_range_decomp : ∀ (a b : ℕ) (t : ℝ),
      t ∈ Set.Ico (a : ℝ) (b : ℝ) →
      ∃ (k : ℕ) (α : ℝ), a ≤ k ∧ k < b ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧ t = (k : ℝ) + α := by
    intro a b t ⟨hta, htb⟩
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg a) hta
    have hz0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hzb : Int.floor t < (b : ℤ) := Int.floor_lt.mpr htb
    set k : ℕ := (Int.floor t).toNat
    have hk_z : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hz0
    have hk_b : k < b := by omega
    have hk_le_t : (k : ℝ) ≤ t := by
      have h := Int.floor_le t
      exact_mod_cast (hk_z.symm ▸ h)
    have ht_lt_k1 : t < (k : ℝ) + 1 := by
      have h := Int.lt_floor_add_one t
      exact_mod_cast (hk_z.symm ▸ h)
    have ha_lt_k1 : (a : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have ha_le_k : a ≤ k := by
      have h : a < k + 1 := Nat.cast_lt.mp ha_lt_k1
      omega
    refine ⟨k, t - (k : ℝ), ha_le_k, hk_b, ⟨by linarith, by linarith⟩, by ring⟩

  have hP₀_pre : ∀ (k : ℕ) (hk : k < m), P₀.getD k 0 = L₁[k]'hk := by
    intro k hk
    rw [← getElem_eq_getD_zero P₀ k (by omega)]
    dsimp only [P₀]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]

  have hP'_pre : ∀ (k : ℕ) (hk : k < m), P'.getD k 0 = L₁[k]'hk := by
    intro k hk
    rw [← getElem_eq_getD_zero P' k (by omega)]
    dsimp only [P']
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]

  have hP'_zero : P'.getD 0 0 = P₀.getD 0 0 := by
    rw [hP'_pre 0 (by omega), hP₀_pre 0 (by omega)]

  have hP₀_m : P₀.getD m 0 = U := by
    rw [← getElem_eq_getD_zero P₀ m (by omega)]
    dsimp only [P₀]
    rw [List.getElem_append_left (by simp [m]), List.getElem_append_right (le_refl m)]
    simp [m]

  have hP₀_m1 : P₀.getD (m + 1) 0 = V := by
    rw [← getElem_eq_getD_zero P₀ (m + 1) (by omega)]
    dsimp only [P₀]
    rw [List.getElem_append_left (by simp [m]), List.getElem_append_right (Nat.le_succ m)]
    simp [m]

  have hP'_ch : ∀ (r : ℕ) (hr : r < c_len), P'.getD (m + r) 0 = C[r]'hr := by
    intro r hr
    rw [← getElem_eq_getD_zero P' (m + r) (by omega)]
    dsimp only [P']
    rw [List.getElem_append_left (by simp [m]; omega),
        List.getElem_append_right (Nat.le_add_right m r)]
    rw [getElem_eq_getD_zero, getElem_eq_getD_zero, Nat.add_sub_cancel_left]

  have hP'_m : P'.getD m 0 = U := by
    have h := hP'_ch 0 (by omega)
    simpa [hC0 (by omega)] using h

  have hP'_mq : P'.getD (m + q) 0 = V := by
    have h := hP'_ch q (by omega)
    have hCq : C[q]'(by omega) = V := hClast (by omega)
    simpa [hCq] using h

  have hP₀_suf : ∀ (j : ℕ) (hj : j < L₂.length), P₀.getD (m + 2 + j) 0 = L₂[j]'hj := by
    intro j hj
    rw [← getElem_eq_getD_zero P₀ (m + 2 + j) (by omega)]
    dsimp only [P₀]
    have hge : (L₁ ++ [U, V]).length ≤ m + 2 + j := by simp [m]
    have hsub : m + 2 + j - (L₁ ++ [U, V]).length = j := by simp [m]
    rw [List.getElem_append_right hge, getElem_eq_getD_zero, getElem_eq_getD_zero, hsub]

  have hP'_suf : ∀ (j : ℕ) (hj : j < L₂.length), P'.getD (m + c_len + j) 0 = L₂[j]'hj := by
    intro j hj
    rw [← getElem_eq_getD_zero P' (m + c_len + j) (by omega)]
    dsimp only [P']
    have hge : (L₁ ++ C).length ≤ m + c_len + j := by simp [m, c_len]
    have hsub : m + c_len + j - (L₁ ++ C).length = j := by simp [m, c_len]
    rw [List.getElem_append_right hge, getElem_eq_getD_zero, getElem_eq_getD_zero, hsub]

  have hP'_tail : ∀ (k : ℕ), m + q ≤ k → k < N' → P'.getD k 0 = P₀.getD (k - d) 0 := by
    intro k hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hkd : m + q - d = m + 1 := by omega
      rw [hkd, hP'_mq, hP₀_m1]
    · set j : ℕ := k - (m + c_len)
      have hj : j < L₂.length := by omega
      have hk1 : k = m + c_len + j := by omega
      have hk2 : k - d = m + 2 + j := by omega
      rw [hk2, hk1, hP'_suf j hj, hP₀_suf j hj]

  have hP'_tail_next : ∀ (k : ℕ), m + q ≤ k → k < N' →
      P'.getD ((k + 1) % N') 0 = P₀.getD (((k - d) + 1) % N₀) 0 := by
    intro k hlo hhi
    by_cases hk1 : k + 1 < N'
    · have hk0_lt : (k - d) + 1 < N₀ := by omega
      have hmod1 : (k + 1) % N' = k + 1 := Nat.mod_eq_of_lt hk1
      have hmod0 : ((k - d) + 1) % N₀ = (k + 1) - d := by
        rw [Nat.mod_eq_of_lt hk0_lt]
        omega
      rw [hmod1, hmod0]
      exact hP'_tail (k + 1) (by omega) hk1
    · have hk_eq : k + 1 = N' := by omega
      have hk0_eq : (k - d) + 1 = N₀ := by omega
      rw [hk_eq, hk0_eq, Nat.mod_self, Nat.mod_self]
      exact hP'_zero

  have plCurve_ch : ∀ (t : ℝ),
      t ∈ Set.Ico (m : ℝ) ((m + q : ℕ) : ℝ) →
      ∃ (r : ℕ) (hr : r + 1 < c_len) (α : ℝ),
        α ∈ Set.Ico (0 : ℝ) 1 ∧
        t = ((m + r : ℕ) : ℝ) + α ∧
        plCurve P' t = (1 - α) • C[r]'(Nat.lt_of_succ_lt hr) + α • C[r + 1]'hr := by
    intro t ht
    obtain ⟨k, α, hmk, hk_mq, hα, rfl⟩ := ico_range_decomp m (m + q) t ht
    set r : ℕ := k - m
    have hr : r + 1 < c_len := by omega
    have hk_eq : k = m + r := by omega
    have hk_lt : k < N' := by omega
    have hk1_lt : k + 1 < N' := by omega
    refine ⟨r, hr, α, hα, by rw [hk_eq], ?_⟩
    rw [(plCurve_unit_eval P' k hk_lt α hα).2]
    have hmod1 : (k + 1) % N' = m + (r + 1) := by
      rw [Nat.mod_eq_of_lt hk1_lt]
      omega
    rw [hmod1, hk_eq, hP'_ch r (Nat.lt_of_succ_lt hr), hP'_ch (r + 1) hr]

  let Φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t else t - (d : ℝ)

  have ext_curve_spec : ∀ (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (N' : ℝ) →
      (t < (m : ℝ) ∨ ((m + q : ℕ) : ℝ) ≤ t) →
      Φ t ∈ Set.Ico (0 : ℝ) (N₀ : ℝ) ∧
      (Φ t < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ Φ t) ∧
      plCurve P' t = plCurve P₀ (Φ t) := by
    intro t ht hext
    rcases hext with hlt | hge
    · have hΦ : Φ t = t := if_pos hlt
      rw [hΦ]
      have hm_lt_N₀ : (m : ℝ) < (N₀ : ℝ) := by
        exact_mod_cast (show m < N₀ by omega)
      refine ⟨⟨ht.1, lt_trans hlt hm_lt_N₀⟩, Or.inl hlt, ?_⟩
      have ht_pre : t ∈ Set.Ico ((0 : ℕ) : ℝ) (m : ℝ) := by
        simpa using (⟨ht.1, hlt⟩ : t ∈ Set.Ico (0 : ℝ) (m : ℝ))
      obtain ⟨k, α, _, hk_m, hα, rfl⟩ := ico_range_decomp 0 m t ht_pre
      have hk_N' : k < N' := by omega
      have hk_N₀ : k < N₀ := by omega
      have hk1_N' : k + 1 < N' := by omega
      have hk1_N₀ : k + 1 < N₀ := by omega
      rw [(plCurve_unit_eval P' k hk_N' α hα).2,
          (plCurve_unit_eval P₀ k hk_N₀ α hα).2,
          Nat.mod_eq_of_lt hk1_N', Nat.mod_eq_of_lt hk1_N₀,
          hP'_pre k hk_m, hP₀_pre k hk_m]
      by_cases hk1_m : k + 1 < m
      · rw [hP'_pre (k + 1) hk1_m, hP₀_pre (k + 1) hk1_m]
      · have hkeq : k + 1 = m := by omega
        rw [hkeq, hP'_m, hP₀_m]
    · have hm_le_mq : (m : ℝ) ≤ ((m + q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_add_right m q)
      have hnot_lt : ¬ (t < (m : ℝ)) := by linarith
      have hΦ : Φ t = t - (d : ℝ) := if_neg hnot_lt
      rw [hΦ]
      obtain ⟨k, α, hmq_k, hk_N', hα, rfl⟩ := ico_range_decomp (m + q) N' t ⟨hge, ht.2⟩
      set k₀ : ℕ := k - d
      have hk₀_lo : m + 1 ≤ k₀ := by omega
      have hk₀_lt : k₀ < N₀ := by omega
      have hk_eq : k = k₀ + d := by omega
      have hk_cast : (k : ℝ) = (k₀ : ℝ) + (d : ℝ) := by exact_mod_cast hk_eq
      have hsub_eq : (k : ℝ) + α - (d : ℝ) = (k₀ : ℝ) + α := by linarith
      rw [hsub_eq]
      obtain ⟨hk₀_mem, hk₀_eval⟩ := plCurve_unit_eval P₀ k₀ hk₀_lt α hα
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) + α := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_lo
        linarith [hα.1]
      refine ⟨hk₀_mem, Or.inr hm1_le, ?_⟩
      rw [(plCurve_unit_eval P' k hk_N' α hα).2, hk₀_eval,
          hP'_tail k hmq_k hk_N', hP'_tail_next k hmq_k hk_N']

  have ext_Φ_inj : ∀ {s t : ℝ},
      (s < (m : ℝ) ∨ ((m + q : ℕ) : ℝ) ≤ s) →
      (t < (m : ℝ) ∨ ((m + q : ℕ) : ℝ) ≤ t) →
      Φ s = Φ t → s = t := by
    intro s t hs ht hΦ
    have hmq_eq : ((m + q : ℕ) : ℝ) = (m : ℝ) + (d : ℝ) + 1 := by
      have hqd : m + q = m + d + 1 := by omega
      exact_mod_cast hqd
    dsimp only [Φ] at hΦ
    rcases hs with hs_lt | hs_ge
    · rw [if_pos hs_lt] at hΦ
      rcases ht with ht_lt | ht_ge
      · rwa [if_pos ht_lt] at hΦ
      · rw [if_neg (by linarith : ¬ (t < (m : ℝ)))] at hΦ
        linarith
    · rw [if_neg (by linarith : ¬ (s < (m : ℝ)))] at hΦ
      rcases ht with ht_lt | ht_ge
      · rw [if_pos ht_lt] at hΦ
        linarith
      · rw [if_neg (by linarith : ¬ (t < (m : ℝ)))] at hΦ
        linarith

  have hSimp₀ : IsSimplePoly P₀ := by
    have hmem : polys[i.val]'i.isLt ∈ polys := List.getElem_mem i.isLt
    have h := hEmb.2.1 _ hmem
    rwa [hPi] at h

  have hInt₀ : plPolyImage P₀ ∩ convexHull ℝ ({U, W, V} : Set R3) = segment ℝ U V := by
    simpa [P₀, hPi] using hInt

  have ext_hit_V : ∀ (s₀ : ℝ),
      s₀ ∈ Set.Ico (0 : ℝ) (N₀ : ℝ) →
      (s₀ < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ s₀) →
      plCurve P₀ s₀ ∈ convexHull ℝ ({U, W, V} : Set R3) →
      plCurve P₀ s₀ = V := by
    intro s₀ hs₀ hs₀_out hs₀_conv
    have hs₀_seg : plCurve P₀ s₀ ∈ segment ℝ U V := by
      rw [← hInt₀]
      exact ⟨⟨s₀, hs₀, rfl⟩, hs₀_conv⟩
    rw [segment_eq_image] at hs₀_seg
    rcases hs₀_seg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    dsimp only at hβ_eq
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · exfalso
      obtain ⟨hs'_mem, hs'_eval⟩ := plCurve_unit_eval P₀ m (by omega) β ⟨hβ0, hβ_lt⟩
      have hmod_m1 : (m + 1) % N₀ = m + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod_m1, hP₀_m, hP₀_m1, hβ_eq] at hs'_eval
      have hs_eq : (m : ℝ) + β = s₀ := hSimp₀.2 ((m : ℝ) + β) hs'_mem s₀ hs₀ hs'_eval
      rcases hs₀_out with hlo | hhi
      · linarith
      · have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        linarith
    · rw [← hβ_eq]
      simp

  set u := projXY U
  set w := projXY W
  set v := projXY V
  let f : R3 → ℝ := fun z => baryCoordC u w v (projXY z)

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (a : ℝ) (x : R3), projXY (a • x) = a • projXY x := by
    intro a x
    ext <;> simp [projXY]

  have f_affine : ∀ (x y : R3) (α : ℝ),
      f ((1 - α) • x + α • y) = (1 - α) * f x + α * f y := by
    intro x y α
    dsimp only [f]
    rw [projXY_add, projXY_smul, projXY_smul]
    dsimp only [baryCoordC, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have c_strictMono : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < c_len) (hr₂ : r₂ < c_len),
      r₁ < r₂ → f (C[r₁]'hr₁) < f (C[r₂]'hr₂) := by
    intro r₁ r₂
    induction r₂ with
    | zero =>
        intro _ _ hlt
        omega
    | succ k ih =>
        intro hr₁ hr₂ hlt
        have hstep : f (C[k]'(Nat.lt_of_succ_lt hr₂)) < f (C[k + 1]'hr₂) := hc_mono k hr₂
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
        · exact hstep
        · exact lt_trans (ih hr₁ (Nat.lt_of_succ_lt hr₂) hlt') hstep

  have c_mono_le : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < c_len) (hr₂ : r₂ < c_len),
      r₁ ≤ r₂ → f (C[r₁]'hr₁) ≤ f (C[r₂]'hr₂) := by
    intro r₁ r₂ hr₁ hr₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (c_strictMono hr₁ hr₂ hlt)

  have chain_seg_props : ∀ (r : ℕ) (hr : r + 1 < c_len) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      let x := (1 - α) • C[r]'(Nat.lt_of_succ_lt hr) + α • C[r + 1]'hr
      x ∈ segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr) ∧
      x ∈ convexHull ℝ ({U, W, V} : Set R3) ∧
      f (C[r]'(Nat.lt_of_succ_lt hr)) ≤ f x ∧
      f x < f (C[r + 1]'hr) ∧
      f x < f V := by
    intro r hr α ⟨hα0, hα1⟩
    dsimp only
    set x := (1 - α) • C[r]'(Nat.lt_of_succ_lt hr) + α • C[r + 1]'hr
    have hx_seg : x ∈ segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr) := by
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, hα1.le⟩, rfl⟩
    have hx_conv : x ∈ convexHull ℝ ({U, W, V} : Set R3) :=
      (convex_convexHull ℝ ({U, W, V} : Set R3)).segment_subset
        (hC_conv ⟨r, Nat.lt_of_succ_lt hr⟩) (hC_conv ⟨r + 1, hr⟩) hx_seg
    have hfx : f x = (1 - α) * f (C[r]'(Nat.lt_of_succ_lt hr)) + α * f (C[r + 1]'hr) :=
      f_affine _ _ α
    have hstep : f (C[r]'(Nat.lt_of_succ_lt hr)) < f (C[r + 1]'hr) := hc_mono r hr
    have hlo : f (C[r]'(Nat.lt_of_succ_lt hr)) ≤ f x := by
      have hmul : 0 ≤ α * (f (C[r + 1]'hr) - f (C[r]'(Nat.lt_of_succ_lt hr))) :=
        mul_nonneg hα0 (by linarith)
      linarith
    have hhi : f x < f (C[r + 1]'hr) := by
      have hmul : 0 < (1 - α) * (f (C[r + 1]'hr) - f (C[r]'(Nat.lt_of_succ_lt hr))) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hr1_le_V : f (C[r + 1]'hr) ≤ f V := by
      have hlast_lt : c_len - 1 < c_len := by omega
      have hle := c_mono_le hr hlast_lt (by omega)
      rwa [hClast hlast_lt] at hle
    exact ⟨hx_seg, hx_conv, hlo, hhi, lt_of_lt_of_le hhi hr1_le_V⟩

  have param_split : ∀ (t : ℝ),
      t ∈ Set.Ico (m : ℝ) ((m + q : ℕ) : ℝ) ∨
      (t < (m : ℝ) ∨ ((m + q : ℕ) : ℝ) ≤ t) := by
    intro t
    by_cases h1 : (m : ℝ) ≤ t
    · by_cases h2 : t < ((m + q : ℕ) : ℝ)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr (not_lt.mp h2))
    · exact Or.inr (Or.inl (not_le.mp h1))

  have hSeg_loc : ∀ x ∈ plPolyImage P', x ∈ convexHull ℝ ({U, W, V} : Set R3) →
      ∃ (r : ℕ) (hr : r + 1 < c_len),
        x ∈ segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr) := by
    rintro _ ⟨t, ht, rfl⟩ hx_conv
    rcases param_split t with ht_ch | ht_ext
    · obtain ⟨r, hr, α, hα, _, hval⟩ := plCurve_ch t ht_ch
      rw [hval]
      exact ⟨r, hr, (chain_seg_props r hr α hα).1⟩
    · obtain ⟨hΦ_mem, hΦ_out, hcurve⟩ := ext_curve_spec t ht ht_ext
      rw [hcurve] at hx_conv ⊢
      rw [ext_hit_V (Φ t) hΦ_mem hΦ_out hx_conv]
      have hr : (c_len - 2) + 1 < c_len := by omega
      refine ⟨c_len - 2, hr, ?_⟩
      have hCr1 : C[(c_len - 2) + 1]'hr = V := by
        have hidx : (c_len - 2) + 1 = c_len - 1 := by omega
        have hlast_lt : c_len - 1 < c_len := by omega
        rw [getElem_eq_getD_zero C _ hr, hidx, ← getElem_eq_getD_zero C _ hlast_lt]
        exact hClast hlast_lt
      rw [hCr1]
      exact right_mem_segment ℝ _ V

  have ch_ne_ext : ∀ (s : ℝ), s ∈ Set.Ico (m : ℝ) ((m + q : ℕ) : ℝ) →
      ∀ (t : ℝ), t ∈ Set.Ico (0 : ℝ) (N' : ℝ) →
      (t < (m : ℝ) ∨ ((m + q : ℕ) : ℝ) ≤ t) →
      plCurve P' s ≠ plCurve P' t := by
    intro s hs_ch t ht ht_ext heq
    obtain ⟨r, hr, α, hα, _, hs_val⟩ := plCurve_ch s hs_ch
    obtain ⟨_, hs_conv, _, _, hs_lt_V⟩ := chain_seg_props r hr α hα
    obtain ⟨hΦ_mem, hΦ_out, ht_curve⟩ := ext_curve_spec t ht ht_ext
    have hΦ_conv : plCurve P₀ (Φ t) ∈ convexHull ℝ ({U, W, V} : Set R3) := by
      rwa [← ht_curve, ← heq, hs_val]
    have hΦ_V : plCurve P₀ (Φ t) = V := ext_hit_V (Φ t) hΦ_mem hΦ_out hΦ_conv
    have hs_eq_V : (1 - α) • C[r]'(Nat.lt_of_succ_lt hr) + α • C[r + 1]'hr = V := by
      rw [← hs_val, heq, ht_curve, hΦ_V]
    rw [hs_eq_V] at hs_lt_V
    exact lt_irrefl (f V) hs_lt_V

  have hSimp' : IsSimplePoly P' := by
    refine ⟨by omega, ?_⟩
    intro s hs t ht heq
    rcases param_split s with hs_ch | hs_ext
    · rcases param_split t with ht_ch | ht_ext
      · obtain ⟨r₁, hr₁, α₁, hα₁, hs_eq, hs_val⟩ := plCurve_ch s hs_ch
        obtain ⟨r₂, hr₂, α₂, hα₂, ht_eq, ht_val⟩ := plCurve_ch t ht_ch
        obtain ⟨_, _, hlo₁, hhi₁, _⟩ := chain_seg_props r₁ hr₁ α₁ hα₁
        obtain ⟨_, _, hlo₂, hhi₂, _⟩ := chain_seg_props r₂ hr₂ α₂ hα₂
        have hf_eq : f ((1 - α₁) • C[r₁]'(Nat.lt_of_succ_lt hr₁) + α₁ • C[r₁ + 1]'hr₁) =
            f ((1 - α₂) • C[r₂]'(Nat.lt_of_succ_lt hr₂) + α₂ • C[r₂ + 1]'hr₂) := by
          rw [← hs_val, ← ht_val, heq]
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle := c_mono_le hr₁ (Nat.lt_of_succ_lt hr₂) (Nat.succ_le_of_lt hlt)
            linarith
          · have hle := c_mono_le hr₂ (Nat.lt_of_succ_lt hr₁) (Nat.succ_le_of_lt hgt)
            linarith
        subst hr_eq
        rw [f_affine, f_affine] at hf_eq
        have hstep : f (C[r₁]'(Nat.lt_of_succ_lt hr₁)) < f (C[r₁ + 1]'hr₁) := hc_mono r₁ hr₁
        have hmul_zero : (α₁ - α₂) * (f (C[r₁ + 1]'hr₁) - f (C[r₁]'(Nat.lt_of_succ_lt hr₁))) = 0 := by
          linarith
        have hdiff_ne : f (C[r₁ + 1]'hr₁) - f (C[r₁]'(Nat.lt_of_succ_lt hr₁)) ≠ 0 := by
          linarith
        have hα_sub : α₁ - α₂ = 0 := (mul_eq_zero.mp hmul_zero).resolve_right hdiff_ne
        have hα_eq : α₁ = α₂ := by linarith
        rw [hs_eq, ht_eq, hα_eq]
      · exact False.elim (ch_ne_ext s hs_ch t ht ht_ext heq)
    · rcases param_split t with ht_ch | ht_ext
      · exact False.elim (ch_ne_ext t ht_ch s hs hs_ext heq.symm)
      · obtain ⟨hΦs_mem, _, hs_c⟩ := ext_curve_spec s hs hs_ext
        obtain ⟨hΦt_mem, _, ht_c⟩ := ext_curve_spec t ht ht_ext
        rw [hs_c, ht_c] at heq
        exact ext_Φ_inj hs_ext ht_ext (hSimp₀.2 (Φ s) hΦs_mem (Φ t) hΦt_mem heq)

  have hSub_img : plPolyImage P' ⊆ plPolyImage P₀ ∪ convexHull ℝ ({U, W, V} : Set R3) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases param_split t with ht_ch | ht_ext
    · obtain ⟨r, hr, α, hα, _, hval⟩ := plCurve_ch t ht_ch
      rw [hval]
      exact Or.inr (chain_seg_props r hr α hα).2.1
    · obtain ⟨hΦ_mem, _, hcurve⟩ := ext_curve_spec t ht ht_ext
      exact Or.inl ⟨Φ t, hΦ_mem, hcurve.symm⟩

  have hDisj_P' : ∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage P') (plPolyImage (polys[j.val]'j.isLt)) := by
    intro j hj
    have h1 : Disjoint (plPolyImage P₀) (plPolyImage (polys[j.val]'j.isLt)) := by
      simpa [P₀, hPi] using hEmb.2.2 i j hj.symm
    have h2 : Disjoint (convexHull ℝ ({U, W, V} : Set R3))
        (plPolyImage (polys[j.val]'j.isLt)) := (hDisj j hj).symm
    exact Disjoint.mono_left hSub_img (Disjoint.union_left h1 h2)

  refine ⟨⟨by rw [List.length_set]; exact hEmb.1, ?_, ?_⟩, hSeg_loc⟩
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hP
    by_cases hci : c = i.val
    · subst hci
      simpa using hSimp'
    · have hne : i.val ≠ c := Ne.symm hci
      rw [List.getElem_set_ne hne]
      exact hEmb.2.1 _ (List.getElem_mem _)
  · intro j₁ j₂ hj₁₂
    let j₁' : Fin polys.length := ⟨j₁.val, Nat.lt_of_lt_of_eq j₁.isLt List.length_set⟩
    let j₂' : Fin polys.length := ⟨j₂.val, Nat.lt_of_lt_of_eq j₂.isLt List.length_set⟩
    have hj_ne : j₁' ≠ j₂' := by
      intro heq
      apply hj₁₂
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    by_cases hj₁i : j₁.val = i.val
    · have hj₁'_eq : j₁' = i := Fin.ext hj₁i
      have hj₂'_ne : j₂' ≠ i := by
        rw [← hj₁'_eq]
        exact hj_ne.symm
      have hne₂ : i.val ≠ j₂.val := fun hv => hj₂'_ne (Fin.ext hv.symm)
      have hg₁ : (polys.set i.val P')[j₁.val]'j₁.isLt = P' := by
        simp [hj₁i]
      have hg₂ : (polys.set i.val P')[j₂.val]'j₂.isLt = polys[j₂'.val]'j₂'.isLt := by
        simp [j₂', hne₂]
      rw [hg₁, hg₂]
      exact hDisj_P' j₂' hj₂'_ne
    · by_cases hj₂i : j₂.val = i.val
      · have hj₂'_eq : j₂' = i := Fin.ext hj₂i
        have hj₁'_ne : j₁' ≠ i := by
          rw [← hj₂'_eq]
          exact hj_ne
        have hne₁ : i.val ≠ j₁.val := fun hv => hj₁'_ne (Fin.ext hv.symm)
        have hg₁ : (polys.set i.val P')[j₁.val]'j₁.isLt = polys[j₁'.val]'j₁'.isLt := by
          simp [j₁', hne₁]
        have hg₂ : (polys.set i.val P')[j₂.val]'j₂.isLt = P' := by
          simp [hj₂i]
        rw [hg₁, hg₂]
        exact (hDisj_P' j₁' hj₁'_ne).symm
      · have hne₁ : i.val ≠ j₁.val := Ne.symm hj₁i
        have hne₂ : i.val ≠ j₂.val := Ne.symm hj₂i
        have hg₁ : (polys.set i.val P')[j₁.val]'j₁.isLt = polys[j₁'.val]'j₁'.isLt := by
          simp [j₁', hne₁]
        have hg₂ : (polys.set i.val P')[j₂.val]'j₂.isLt = polys[j₂'.val]'j₂'.isLt := by
          simp [j₂', hne₂]
        rw [hg₁, hg₂]
        exact hEmb.2.2 j₁' j₂' hj_ne


theorem monotone_bary_chain_regular : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ : List R3) (U W V : R3) (L₂ C : List R3) (τ_base : ℝ),
      IsRegularPolygonalLink polys →
      1 ≤ L₁.length →
      3 ≤ C.length →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      (∀ c < polys.length, ∀ k < (polys.getD c []).length,
        (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
        projXY ((polys.getD c []).getD k 0) ∉ sliverStrip2D (projXY U) (projXY W) (projXY V) τ_base) →
      IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ C ++ L₂)) →
      (∀ h0 : 0 < C.length, C[0]'h0 = U) →
      (∀ hlast : C.length - 1 < C.length, C[C.length - 1]'hlast = V) →
      (∀ r : Fin C.length,
        projXY (C[r.val]'r.isLt) ∈ sliverStrip2D (projXY U) (projXY W) (projXY V) τ_base) →
      (∀ (r : ℕ) (hr : r + 1 < C.length),
        baryCoordC (projXY U) (projXY W) (projXY V) (projXY (C[r]'(Nat.lt_of_succ_lt hr))) <
          baryCoordC (projXY U) (projXY W) (projXY V) (projXY (C[r + 1]'hr))) →
      (∀ (r : ℕ) (hr : r + 1 < C.length), 1 ≤ r →
        IsBgClearPt2D polys i L₁.length (projXY U) (projXY (C[r]'(Nat.lt_of_succ_lt hr)))) →
      (∀ (r : ℕ) (hr : r + 1 < C.length),
        IsBgClearChord2D polys i L₁.length (projXY U)
          (projXY (C[r]'(Nat.lt_of_succ_lt hr))) (projXY (C[r + 1]'hr))) →
      IsRegularPolygonalLink (polys.set i.val (L₁ ++ C ++ L₂)) :=
by
  intro polys i L₁ U W V L₂ C τ_base
    hReg hL₁ hC_len hPi _hDet hStripVert hEmb hC0 hClast hCstrip hCmono hCclrPt hCchords

  set u := projXY U
  set w := projXY W
  set v := projXY V
  set m_idx := L₁.length
  set d := C.length - 2
  set P_orig := L₁ ++ [U, V] ++ L₂
  set P_new := L₁ ++ C ++ L₂
  set M := polys.set i.val P_new

  have hM_len : M.length = polys.length := List.length_set

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (a : ℝ) (x : R3), projXY (a • x) = a • projXY x := by
    intro a x
    ext <;> simp [projXY]

  have projXY_affine : ∀ (α : ℝ) (x y : R3),
      projXY ((1 - α) • x + α • y) = (1 - α) • projXY x + α • projXY y := by
    intro α x y
    rw [projXY_add, projXY_smul, projXY_smul]

  have getD_eq_getElem : ∀ {α : Type} (L : List α) (n : ℕ) (hn : n < L.length) (d₀ : α),
      L.getD n d₀ = L[n]'hn := by
    intro α L n hn d₀
    simp [List.getD, List.getElem?_eq_getElem hn]

  have getElem_eq_getD_zero : ∀ (P : List R3) (n : ℕ) (hn : n < P.length),
      P[n]'hn = P.getD n 0 :=
    fun P n hn => (getD_eq_getElem P n hn 0).symm

  have getElem_append3_left : ∀ (A B D : List R3) (k : ℕ)
      (hk : k < (A ++ B ++ D).length) (h1 : k < A.length),
      (A ++ B ++ D)[k]'hk = A[k]'h1 := by
    intro A B D k hk h1
    have h12 : k < (A ++ B).length := by simp; omega
    rw [List.getElem_append_left h12, List.getElem_append_left h1]

  have getElem_append3_mid : ∀ (A B D : List R3) (k : ℕ)
      (hk : k < (A ++ B ++ D).length) (h1 : A.length ≤ k) (h2 : k < A.length + B.length),
      (A ++ B ++ D)[k]'hk = B[k - A.length]'(by omega) := by
    intro A B D k hk h1 h2
    have h12 : k < (A ++ B).length := by simp; omega
    rw [List.getElem_append_left h12, List.getElem_append_right h1]

  have getElem_append3_right : ∀ (A B D : List R3) (k : ℕ)
      (hk : k < (A ++ B ++ D).length) (h12 : A.length + B.length ≤ k),
      (A ++ B ++ D)[k]'hk = D[k - (A.length + B.length)]'(by simp at hk; omega) := by
    intro A B D k hk h12
    have hge : (A ++ B).length ≤ k := by simp; omega
    rw [List.getElem_append_right hge]
    congr 1
    simp

  have nat_add_ico_inj : ∀ (a b : ℕ) (α β : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 → β ∈ Set.Ico (0 : ℝ) 1 →
      (a : ℝ) + α = (b : ℝ) + β → a = b ∧ α = β := by
    intro a b α β ⟨hα0, hα1⟩ ⟨hβ0, hβ1⟩ heq
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        linarith
      · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        linarith
    subst hab
    exact ⟨rfl, by linarith⟩

  have plCurve_split : ∀ (P : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
      ∃ (k : Fin P.length) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ s = (k.val : ℝ) + α := by
    intro P s hs
    have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hzl : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr hs.2
    let kn : ℕ := (Int.floor s).toNat
    have hkn_z : (kn : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
    have hkn_lt : kn < P.length := by omega
    have hlo : (kn : ℝ) ≤ s := by
      have h := Int.floor_le s
      exact_mod_cast (hkn_z.symm ▸ h)
    have hhi : s < (kn : ℝ) + 1 := by
      have h := Int.lt_floor_add_one s
      exact_mod_cast (hkn_z.symm ▸ h)
    exact ⟨⟨kn, hkn_lt⟩, s - (kn : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

  have plCurve_edge : ∀ (P : List R3) (k : Fin P.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      (k.val : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      plCurve P ((k.val : ℝ) + α) =
        (1 - α) • (P[k.val]'k.isLt) +
        α • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro P k α ⟨hα0, hα1⟩
    have hk1_le : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    have ht_mem : (k.val : ℝ) + α ∈ Set.Ico (0 : ℝ) (P.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    refine ⟨ht_mem, ?_⟩
    have hP_ne : P.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)
    have hP_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP_ne)
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht_mem.1 hP_pos.le, (div_lt_one hP_pos).mpr ht_mem.2⟩
    unfold plCurve
    rw [dif_neg hP_ne]
    dsimp only
    have hs_eq : (k.val : ℝ) + α - (P.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (P.length : ℝ)) : ℝ) = (k.val : ℝ) + α := by
      rw [hfl_div]
      simp
    simp only [hs_eq, getElem_eq_getD_zero]
    have hfl_k : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat_k : (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
      rw [hfl_k]
      exact Int.toNat_natCast k.val
    have hmod_k : k.val % P.length = k.val := Nat.mod_eq_of_lt k.isLt
    have hsub : (k.val : ℝ) + α - (k.val : ℝ) = α := by ring
    rw [hnat_k, hmod_k, hsub]

  
  let q : Fin C.length → ℝ × ℝ := fun r => projXY (C[r.val]'r.isLt)
  let f : Fin C.length → ℝ := fun r => baryCoordC u w v (q r)

  have baryB_aff : ∀ (p₀ p₁ : ℝ × ℝ) (α : ℝ),
      baryCoordB u w v ((1 - α) • p₀ + α • p₁) =
        (1 - α) * baryCoordB u w v p₀ + α * baryCoordB u w v p₁ := by
    intro p₀ p₁ α
    dsimp only [baryCoordB, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have baryC_aff : ∀ (p₀ p₁ : ℝ × ℝ) (α : ℝ),
      baryCoordC u w v ((1 - α) • p₀ + α • p₁) =
        (1 - α) * baryCoordC u w v p₀ + α * baryCoordC u w v p₁ := by
    intro p₀ p₁ α
    dsimp only [baryCoordC, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have f_strictMono_nat : ∀ (r₁ r₂ : ℕ) (h12 : r₁ < r₂) (h2 : r₂ < C.length),
      f ⟨r₁, Nat.lt_trans h12 h2⟩ < f ⟨r₂, h2⟩ := by
    intro r₁ r₂
    induction r₂ with
    | zero =>
        intro h12 _
        omega
    | succ m ih =>
        intro h12 hm1
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ h12) with rfl | hlt
        · exact hCmono r₁ hm1
        · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hm1)) (hCmono m hm1)

  have f_mono_nat : ∀ (r₁ r₂ : ℕ) (h12 : r₁ ≤ r₂) (h2 : r₂ < C.length),
      f ⟨r₁, Nat.lt_of_le_of_lt h12 h2⟩ ≤ f ⟨r₂, h2⟩ := by
    intro r₁ r₂ h12 h2
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (f_strictMono_nat r₁ r₂ hlt h2)

  have q_adj_ne : ∀ (r : ℕ) (hr : r + 1 < C.length),
      q ⟨r + 1, hr⟩ ≠ q ⟨r, Nat.lt_of_succ_lt hr⟩ := by
    intro r hr heq
    have hlt : f ⟨r, Nat.lt_of_succ_lt hr⟩ < f ⟨r + 1, hr⟩ := hCmono r hr
    have hf_eq : f ⟨r + 1, hr⟩ = f ⟨r, Nat.lt_of_succ_lt hr⟩ := congrArg (baryCoordC u w v) heq
    linarith

  have q_seg_strip : ∀ (r : ℕ) (hr : r + 1 < C.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • q ⟨r, Nat.lt_of_succ_lt hr⟩ + α • q ⟨r + 1, hr⟩ ∈
        sliverStrip2D u w v τ_base := by
    intro r hr α ⟨hα0, hα1⟩
    have h0 := hCstrip ⟨r, Nat.lt_of_succ_lt hr⟩
    have h1 := hCstrip ⟨r + 1, hr⟩
    refine ⟨?_, ?_⟩
    · exact (convex_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)))
        h0.1 h1.1 (by linarith) hα0 (by ring)
    · rw [baryB_aff]
      have hb0 : baryCoordB u w v (q ⟨r, Nat.lt_of_succ_lt hr⟩) ≤ τ_base := h0.2
      have hb1 : baryCoordB u w v (q ⟨r + 1, hr⟩) ≤ τ_base := h1.2
      nlinarith

  have q_vert_hit : ∀ (r_v : ℕ) (hr_v : r_v < C.length) (r_e : ℕ) (hr_e : r_e + 1 < C.length)
      (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      q ⟨r_v, hr_v⟩ = (1 - α) • q ⟨r_e, Nat.lt_of_succ_lt hr_e⟩ + α • q ⟨r_e + 1, hr_e⟩ →
      r_v = r_e ∧ α = 0 := by
    intro r_v hr_v r_e hr_e α ⟨hα0, hα1⟩ heq
    have hf_eq : f ⟨r_v, hr_v⟩ =
        (1 - α) * f ⟨r_e, Nat.lt_of_succ_lt hr_e⟩ + α * f ⟨r_e + 1, hr_e⟩ := by
      have h := congrArg (baryCoordC u w v) heq
      simpa only [f, baryC_aff] using h
    have hf_step : f ⟨r_e, Nat.lt_of_succ_lt hr_e⟩ < f ⟨r_e + 1, hr_e⟩ := hCmono r_e hr_e
    have hr_eq : r_v = r_e := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_lt : f ⟨r_v, hr_v⟩ < f ⟨r_e, Nat.lt_of_succ_lt hr_e⟩ :=
          f_strictMono_nat r_v r_e hlt (Nat.lt_of_succ_lt hr_e)
        nlinarith
      · have h_le : f ⟨r_e + 1, hr_e⟩ ≤ f ⟨r_v, hr_v⟩ :=
          f_mono_nat (r_e + 1) r_v (Nat.succ_le_of_lt hgt) hr_v
        nlinarith
    subst hr_eq
    exact ⟨rfl, by nlinarith⟩

  have q_open_hit : ∀ (r₁ : ℕ) (hr₁ : r₁ + 1 < C.length) (r₂ : ℕ) (hr₂ : r₂ + 1 < C.length)
      (α₁ α₂ : ℝ), α₁ ∈ Set.Ioo (0 : ℝ) 1 → α₂ ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - α₁) • q ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ • q ⟨r₁ + 1, hr₁⟩ =
        (1 - α₂) • q ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ • q ⟨r₂ + 1, hr₂⟩ →
      r₁ = r₂ ∧ α₁ = α₂ := by
    intro r₁ hr₁ r₂ hr₂ α₁ α₂ ⟨hα₁0, hα₁1⟩ ⟨hα₂0, hα₂1⟩ heq
    have hf_eq :
        (1 - α₁) * f ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ * f ⟨r₁ + 1, hr₁⟩ =
          (1 - α₂) * f ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ * f ⟨r₂ + 1, hr₂⟩ := by
      have h := congrArg (baryCoordC u w v) heq
      simpa only [f, baryC_aff] using h
    have hf₁ : f ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ < f ⟨r₁ + 1, hr₁⟩ := hCmono r₁ hr₁
    have hf₂ : f ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ < f ⟨r₂ + 1, hr₂⟩ := hCmono r₂ hr₂
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_le : f ⟨r₁ + 1, hr₁⟩ ≤ f ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ :=
          f_mono_nat (r₁ + 1) r₂ (Nat.succ_le_of_lt hlt) (Nat.lt_of_succ_lt hr₂)
        nlinarith
      · have h_le : f ⟨r₂ + 1, hr₂⟩ ≤ f ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ :=
          f_mono_nat (r₂ + 1) r₁ (Nat.succ_le_of_lt hgt) (Nat.lt_of_succ_lt hr₁)
        nlinarith
    subst hr_eq
    exact ⟨rfl, by nlinarith⟩

  
  have seg_inj_2D : ∀ (p₀ p₁ : ℝ × ℝ) (α₁ α₂ : ℝ),
      p₁ ≠ p₀ →
      (1 - α₁) • p₀ + α₁ • p₁ = (1 - α₂) • p₀ + α₂ • p₁ →
      α₁ = α₂ := by
    intro p₀ p₁ α₁ α₂ hne heq
    have hx : (1 - α₁) * p₀.1 + α₁ * p₁.1 = (1 - α₂) * p₀.1 + α₂ * p₁.1 := by
      simpa using congrArg Prod.fst heq
    have hy : (1 - α₁) * p₀.2 + α₁ * p₁.2 = (1 - α₂) * p₀.2 + α₂ * p₁.2 := by
      simpa using congrArg Prod.snd heq
    have hx' : (α₁ - α₂) * (p₁.1 - p₀.1) = 0 := by linarith
    have hy' : (α₁ - α₂) * (p₁.2 - p₀.2) = 0 := by linarith
    by_contra hα
    have hα_sub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα
    have hp1 : p₁.1 = p₀.1 := sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_left hα_sub)
    have hp2 : p₁.2 = p₀.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hα_sub)
    exact hne (Prod.ext hp1 hp2)

  have clrPt_avoid : ∀ (q₀ : ℝ × ℝ),
      IsBgClearPt2D polys i m_idx u q₀ →
      ∀ (c k : ℕ), IsBgEdgeIdx polys i m_idx c k →
        ∀ α : ℝ,
          let P := polys.getD c []
          q₀ ≠ (1 - α) • projXY (P.getD k 0) + α • projXY (P.getD ((k + 1) % P.length) 0) := by
    intro q₀ hClr c k hBg α
    dsimp only
    intro heq
    have hdet_ne := hClr.2 c k hBg
    dsimp only at hdet_ne
    apply hdet_ne
    rw [heq]
    dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have clrChord_trans : ∀ (q₁ q₂ : ℝ × ℝ),
      IsBgClearChord2D polys i m_idx u q₁ q₂ →
      ∀ (c k : ℕ), IsBgEdgeIdx polys i m_idx c k →
        let P := polys.getD c []
        let d_bg := projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0)
        let d_ch := q₂ - q₁
        d_ch.1 * d_bg.2 - d_ch.2 * d_bg.1 ≠ 0 ∧
        d_bg.1 * d_ch.2 - d_bg.2 * d_ch.1 ≠ 0 := by
    intro q₁ q₂ hClrCh c k hBg
    dsimp only
    have h1 : det2D (q₂ - q₁)
        (projXY ((polys.getD c []).getD ((k + 1) % (polys.getD c []).length) 0) -
          projXY ((polys.getD c []).getD k 0)) ≠ 0 :=
      hClrCh.2.2.1 c k hBg
    dsimp only [det2D] at h1
    refine ⟨h1, ?_⟩
    intro h2
    apply h1
    linarith

  have clrChord_excl : ∀ (q₁ q₂ : ℝ × ℝ),
      IsBgClearChord2D polys i m_idx u q₁ q₂ →
      ∀ (α_ch : ℝ), α_ch ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (c₁ k₁ c₂ k₂ : ℕ) (α₁ α₂ : ℝ),
        IsBgEdgeIdx polys i m_idx c₁ k₁ →
        IsBgEdgeIdx polys i m_idx c₂ k₂ →
        α₁ ∈ Set.Icc (0 : ℝ) 1 →
        α₂ ∈ Set.Icc (0 : ℝ) 1 →
        let P₁ := polys.getD c₁ []
        let P₂ := polys.getD c₂ []
        let pt := (1 - α_ch) • q₁ + α_ch • q₂
        pt = (1 - α₁) • projXY (P₁.getD k₁ 0) + α₁ • projXY (P₁.getD ((k₁ + 1) % P₁.length) 0) →
        pt = (1 - α₂) • projXY (P₂.getD k₂ 0) + α₂ • projXY (P₂.getD ((k₂ + 1) % P₂.length) 0) →
        (c₁, k₁) = (c₂, k₂) := by
    intro q₁ q₂ hClrCh α_ch ⟨hα0, hα1⟩ c₁ k₁ c₂ k₂ α₁ α₂ hBg₁ hBg₂ hα₁ hα₂
    dsimp only
    intro hpt₁ hpt₂
    set pt : ℝ × ℝ := (1 - α_ch) • q₁ + α_ch • q₂
    have hSeg₁ : pt ∈ polyEdgeSeg2D polys c₁ k₁ := by
      unfold polyEdgeSeg2D
      rw [segment_eq_image]
      exact ⟨α₁, hα₁, hpt₁.symm⟩
    have hSeg₂ : pt ∈ polyEdgeSeg2D polys c₂ k₂ := by
      unfold polyEdgeSeg2D
      rw [segment_eq_image]
      exact ⟨α₂, hα₂, hpt₂.symm⟩
    have hq_ne : q₂ ≠ q₁ := Ne.symm hClrCh.1
    have hpt_ne₁ : pt ≠ q₁ := by
      intro heq
      have h0 : (1 - α_ch) • q₁ + α_ch • q₂ = (1 - (0 : ℝ)) • q₁ + (0 : ℝ) • q₂ := by
        simpa [pt] using heq
      have hα_eq := seg_inj_2D q₁ q₂ α_ch 0 hq_ne h0
      linarith
    have hpt_ne₂ : pt ≠ q₂ := by
      intro heq
      have h1 : (1 - α_ch) • q₁ + α_ch • q₂ = (1 - (1 : ℝ)) • q₁ + (1 : ℝ) • q₂ := by
        simpa [pt] using heq
      have hα_eq := seg_inj_2D q₁ q₂ α_ch 1 hq_ne h1
      linarith
    have hdet0 : det2D (q₂ - q₁) (pt - q₁) = 0 := by
      dsimp only [pt, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    by_contra hne
    exact hClrCh.2.2.2 c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne pt hSeg₁ hSeg₂ hpt_ne₁ hpt_ne₂ hdet0

  
  let isChainEdge : Fin M.length → ℕ → Prop := fun b k_val =>
    b.val = i.val ∧ m_idx ≤ k_val ∧ k_val < m_idx + C.length - 1
  let phiEdge : ℕ → ℕ → ℕ := fun b_val k_val =>
    if b_val = i.val then (if k_val < m_idx then k_val else k_val - d) else k_val
  let isIntChainVert : Fin M.length → ℕ → Prop := fun a k_val =>
    a.val = i.val ∧ m_idx < k_val ∧ k_val < m_idx + C.length - 1
  let psiVert : ℕ → ℕ → ℕ := fun a_val k_val =>
    if a_val = i.val then (if k_val ≤ m_idx then k_val else k_val - d) else k_val

  have hPorig_len : P_orig.length = m_idx + 2 + L₂.length := by
    simp [P_orig, m_idx]
    omega

  have hPnew_len : P_new.length = m_idx + C.length + L₂.length := by
    simp [P_new, m_idx]
    omega

  have edge_split_chain : ∀ (b : Fin M.length) (k_b : Fin (M[b.val]'b.isLt).length),
      isChainEdge b k_b.val →
      ∃ (r : ℕ) (hr : r + 1 < C.length),
        k_b.val = m_idx + r ∧
        (M[b.val]'b.isLt)[k_b.val]'k_b.isLt = C[r]'(Nat.lt_of_succ_lt hr) ∧
        (M[b.val]'b.isLt)[(k_b.val + 1) % (M[b.val]'b.isLt).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt k_b.isLt)) = C[r + 1]'hr := by
    rintro b ⟨kv, hkv_lt⟩ ⟨hb_i, hlo, hhi⟩
    dsimp only at hlo hhi ⊢
    set r := kv - m_idx
    have hr : r + 1 < C.length := by omega
    have hk_eq : kv = m_idx + r := by omega
    have hMb : M[b.val]'b.isLt = P_new := by
      simp [M, hb_i]
    have hk_lt_new : kv < P_new.length := by simpa [hMb] using hkv_lt
    have hk1_lt_new : kv + 1 < P_new.length := by
      rw [hPnew_len]
      omega
    have hmod : (kv + 1) % (M[b.val]'b.isLt).length = m_idx + (r + 1) := by
      rw [hMb, Nat.mod_eq_of_lt hk1_lt_new, hk_eq]
      omega
    refine ⟨r, hr, hk_eq, ?_, ?_⟩
    · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) kv hkv_lt, hMb,
          getD_eq_getElem P_new kv hk_lt_new 0]
      have hmid := getElem_append3_mid L₁ C L₂ kv hk_lt_new hlo (by omega)
      simpa [P_new, m_idx, r] using hmid
    · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _, hmod, hMb,
          getD_eq_getElem P_new (m_idx + (r + 1)) (by rw [hPnew_len]; omega) 0]
      have hmid := getElem_append3_mid L₁ C L₂ (m_idx + (r + 1))
        (by simp [m_idx]; omega)
        (by dsimp [m_idx]; omega) (by dsimp [m_idx]; omega)
      have hsub : m_idx + (r + 1) - L₁.length = r + 1 := by dsimp [m_idx]; omega
      simpa [P_new, hsub] using hmid

  have edge_split_bg : ∀ (b : Fin M.length) (k_b : Fin (M[b.val]'b.isLt).length),
      ¬ isChainEdge b k_b.val →
      let r' := phiEdge b.val k_b.val
      ∃ (hb : b.val < polys.length) (hr' : r' < (polys[b.val]'hb).length),
        IsBgEdgeIdx polys i m_idx b.val r' ∧
        (M[b.val]'b.isLt)[k_b.val]'k_b.isLt = (polys[b.val]'hb)[r']'hr' ∧
        (M[b.val]'b.isLt)[(k_b.val + 1) % (M[b.val]'b.isLt).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt k_b.isLt)) =
          (polys[b.val]'hb)[(r' + 1) % (polys[b.val]'hb).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt hr')) := by
    rintro b ⟨kv, hkv_lt⟩ hnot
    dsimp only at hnot ⊢
    have hb : b.val < polys.length := by simpa [hM_len] using b.isLt
    by_cases hbi : b.val = i.val
    · have hMb : M[b.val]'b.isLt = P_new := by simp [M, hbi]
      have hPb : polys[b.val]'hb = P_orig := by simpa [hbi] using hPi
      have hk_new : kv < P_new.length := by simpa [hMb] using hkv_lt
      have hk_cases : kv < m_idx ∨ m_idx + C.length - 1 ≤ kv := by
        dsimp [isChainEdge] at hnot
        omega
      rcases hk_cases with hk_lo | hk_hi
      · have hr'_eq : phiEdge b.val kv = kv := by simp [phiEdge, hbi, hk_lo]
        have hr'_orig : kv < P_orig.length := by rw [hPorig_len]; omega
        have hr' : phiEdge b.val kv < (polys[b.val]'hb).length := by
          simpa [hr'_eq, hPb] using hr'_orig
        refine ⟨hb, hr', ?_, ?_, ?_⟩
        · refine ⟨hb, ?_, ?_⟩
          · rw [getD_eq_getElem polys b.val hb []]
            exact hr'
          · rw [hr'_eq]
            intro heq
            have hk_eq_m : kv = m_idx := (Prod.mk.inj heq).2
            omega
        · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
              getElem_eq_getD_zero (polys[b.val]'hb) _ _,
              hMb, hPb, hr'_eq,
              getD_eq_getElem P_new kv hk_new 0,
              getD_eq_getElem P_orig kv hr'_orig 0,
              getElem_append3_left L₁ C L₂ kv hk_new hk_lo,
              getElem_append3_left L₁ [U, V] L₂ kv hr'_orig hk_lo]
        · have hk1_new : kv + 1 < P_new.length := by rw [hPnew_len]; omega
          have hk1_orig : kv + 1 < P_orig.length := by rw [hPorig_len]; omega
          have hmod_new : (kv + 1) % (M[b.val]'b.isLt).length = kv + 1 := by
            rw [hMb, Nat.mod_eq_of_lt hk1_new]
          have hmod_orig : (phiEdge b.val kv + 1) % (polys[b.val]'hb).length = kv + 1 := by
            rw [hr'_eq, hPb, Nat.mod_eq_of_lt hk1_orig]
          rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
              getElem_eq_getD_zero (polys[b.val]'hb) _ _,
              hmod_new, hmod_orig, hMb, hPb,
              getD_eq_getElem P_new (kv + 1) hk1_new 0,
              getD_eq_getElem P_orig (kv + 1) hk1_orig 0]
          by_cases hk1_lt_m : kv + 1 < m_idx
          · rw [getElem_append3_left L₁ C L₂ (kv + 1) hk1_new hk1_lt_m,
                getElem_append3_left L₁ [U, V] L₂ (kv + 1) hk1_orig hk1_lt_m]
          · have hk1_eq_m : kv + 1 = m_idx := by omega
            have h_lhs : P_new[kv + 1]'hk1_new = U := by
              rw [getElem_append3_mid L₁ C L₂ (kv + 1) hk1_new
                  (by dsimp [m_idx] at hk1_eq_m; omega) (by dsimp [m_idx] at hk1_eq_m; omega)]
              have hsub0 : kv + 1 - L₁.length = 0 := by dsimp [m_idx] at hk1_eq_m; omega
              simpa [hsub0] using hC0 (by omega)
            have h_rhs : P_orig[kv + 1]'hk1_orig = U := by
              rw [getElem_append3_mid L₁ [U, V] L₂ (kv + 1) hk1_orig
                  (by dsimp [m_idx] at hk1_eq_m; omega) (by simp; dsimp [m_idx] at hk1_eq_m; omega)]
              have hsub0 : kv + 1 - L₁.length = 0 := by dsimp [m_idx] at hk1_eq_m; omega
              simp [hsub0]
            rw [h_lhs, h_rhs]
      · have hnot_lo : ¬ (kv < m_idx) := by omega
        have hr'_eq : phiEdge b.val kv = kv - d := by simp [phiEdge, hbi, hnot_lo]
        have hr'_orig : kv - d < P_orig.length := by
          rw [hPorig_len]; rw [hPnew_len] at hk_new; dsimp [d]; omega
        have hr' : phiEdge b.val kv < (polys[b.val]'hb).length := by
          simpa [hr'_eq, hPb] using hr'_orig
        refine ⟨hb, hr', ?_, ?_, ?_⟩
        · refine ⟨hb, ?_, ?_⟩
          · rw [getD_eq_getElem polys b.val hb []]
            exact hr'
          · rw [hr'_eq]
            intro heq
            have hk_eq_m : kv - d = m_idx := (Prod.mk.inj heq).2
            dsimp [d] at hk_eq_m
            omega
        · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
              getElem_eq_getD_zero (polys[b.val]'hb) _ _,
              hMb, hPb, hr'_eq,
              getD_eq_getElem P_new kv hk_new 0,
              getD_eq_getElem P_orig (kv - d) hr'_orig 0]
          by_cases hk_eq_end : kv = m_idx + C.length - 1
          · have h_lhs : P_new[kv]'hk_new = V := by
              rw [getElem_append3_mid L₁ C L₂ kv hk_new
                  (by dsimp [m_idx] at hk_eq_end; omega) (by dsimp [m_idx] at hk_eq_end; omega)]
              have hsub_last : kv - L₁.length = C.length - 1 := by
                dsimp [m_idx] at hk_eq_end; omega
              simpa [hsub_last] using hClast (by omega)
            have h_rhs : P_orig[kv - d]'hr'_orig = V := by
              rw [getElem_append3_mid L₁ [U, V] L₂ (kv - d) hr'_orig
                  (by dsimp [m_idx, d] at hk_eq_end ⊢; omega)
                  (by simp; dsimp [m_idx, d] at hk_eq_end ⊢; omega)]
              have hsub1 : kv - d - L₁.length = 1 := by
                dsimp [m_idx, d] at hk_eq_end ⊢; omega
              simp [hsub1]
            rw [h_lhs, h_rhs]
          · have hk_ge_L2 : L₁.length + C.length ≤ kv := by
              dsimp [m_idx] at hk_hi hk_eq_end; omega
            have hr'_ge_L2 : L₁.length + ([U, V] : List R3).length ≤ kv - d := by
              simp only [List.length_cons, List.length_nil]
              dsimp [m_idx, d] at hk_hi hk_eq_end ⊢
              omega
            rw [getElem_append3_right L₁ C L₂ kv hk_new hk_ge_L2,
                getElem_append3_right L₁ [U, V] L₂ (kv - d) hr'_orig hr'_ge_L2]
            congr 1
            simp only [List.length_cons, List.length_nil]
            dsimp [d]
            omega
        · by_cases hk1_lt : kv + 1 < P_new.length
          · have hr'1_lt : kv - d + 1 < P_orig.length := by
              rw [hPorig_len]; rw [hPnew_len] at hk1_lt; dsimp [d]; omega
            have hmod_new : (kv + 1) % (M[b.val]'b.isLt).length = kv + 1 := by
              rw [hMb, Nat.mod_eq_of_lt hk1_lt]
            have hmod_orig : (phiEdge b.val kv + 1) % (polys[b.val]'hb).length =
                kv - d + 1 := by
              rw [hr'_eq, hPb, Nat.mod_eq_of_lt hr'1_lt]
            rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
                getElem_eq_getD_zero (polys[b.val]'hb) _ _,
                hmod_new, hmod_orig, hMb, hPb,
                getD_eq_getElem P_new (kv + 1) hk1_lt 0,
                getD_eq_getElem P_orig (kv - d + 1) hr'1_lt 0]
            have hk1_ge : L₁.length + C.length ≤ kv + 1 := by
              dsimp [m_idx] at hk_hi; omega
            have hr'1_ge : L₁.length + ([U, V] : List R3).length ≤ kv - d + 1 := by
              simp only [List.length_cons, List.length_nil]
              dsimp [m_idx, d] at hk_hi ⊢
              omega
            rw [getElem_append3_right L₁ C L₂ (kv + 1) hk1_lt hk1_ge,
                getElem_append3_right L₁ [U, V] L₂ (kv - d + 1) hr'1_lt hr'1_ge]
            congr 1
            simp only [List.length_cons, List.length_nil]
            dsimp [d]
            omega
          · have hk1_eq : kv + 1 = P_new.length := by omega
            have hr'1_eq : kv - d + 1 = P_orig.length := by
              rw [hPorig_len]; rw [hPnew_len] at hk1_eq; dsimp [d]; omega
            have hmod_new : (kv + 1) % (M[b.val]'b.isLt).length = 0 := by
              rw [hMb, hk1_eq, Nat.mod_self]
            have hmod_orig : (phiEdge b.val kv + 1) % (polys[b.val]'hb).length = 0 := by
              rw [hr'_eq, hPb, hr'1_eq, Nat.mod_self]
            have h0_new : 0 < P_new.length := by rw [hPnew_len]; omega
            have h0_orig : 0 < P_orig.length := by rw [hPorig_len]; omega
            rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
                getElem_eq_getD_zero (polys[b.val]'hb) _ _,
                hmod_new, hmod_orig, hMb, hPb,
                getD_eq_getElem P_new 0 h0_new 0,
                getD_eq_getElem P_orig 0 h0_orig 0,
                getElem_append3_left L₁ C L₂ 0 h0_new (by omega),
                getElem_append3_left L₁ [U, V] L₂ 0 h0_orig (by omega)]
    · have hne_i : i.val ≠ b.val := Ne.symm hbi
      have hMb : M[b.val]'b.isLt = polys[b.val]'hb := by simp [M, hne_i]
      have hr'_eq : phiEdge b.val kv = kv := by simp [phiEdge, hbi]
      have hr' : phiEdge b.val kv < (polys[b.val]'hb).length := by
        simpa [hr'_eq, hMb] using hkv_lt
      refine ⟨hb, hr', ?_, ?_, ?_⟩
      · refine ⟨hb, ?_, ?_⟩
        · rw [getD_eq_getElem polys b.val hb []]
          exact hr'
        · intro heq
          exact hbi (Prod.mk.inj heq).1
      · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
            getElem_eq_getD_zero (polys[b.val]'hb) _ _,
            hMb, hr'_eq]
      · rw [getElem_eq_getD_zero (M[b.val]'b.isLt) _ _,
            getElem_eq_getD_zero (polys[b.val]'hb) _ _,
            hMb, hr'_eq]

  have phiEdge_inj : ∀ (b₁ b₂ : Fin M.length)
      (k₁ : Fin (M[b₁.val]'b₁.isLt).length) (k₂ : Fin (M[b₂.val]'b₂.isLt).length),
      ¬ isChainEdge b₁ k₁.val →
      ¬ isChainEdge b₂ k₂.val →
      (b₁.val, phiEdge b₁.val k₁.val) = (b₂.val, phiEdge b₂.val k₂.val) →
      b₁ = b₂ ∧ k₁.val = k₂.val := by
    rintro b₁ b₂ ⟨k₁v, _⟩ ⟨k₂v, _⟩ hnot₁ hnot₂ heq
    dsimp only at hnot₁ hnot₂ heq ⊢
    obtain ⟨hb_eq, hphi_eq⟩ := Prod.mk.inj heq
    refine ⟨Fin.ext hb_eq, ?_⟩
    dsimp only [phiEdge] at hphi_eq
    rw [← hb_eq] at hphi_eq
    by_cases hbi : b₁.val = i.val
    · rw [if_pos hbi, if_pos hbi] at hphi_eq
      have h1_cases : k₁v < m_idx ∨ m_idx + C.length - 1 ≤ k₁v := by
        dsimp [isChainEdge] at hnot₁; omega
      have h2_cases : k₂v < m_idx ∨ m_idx + C.length - 1 ≤ k₂v := by
        dsimp [isChainEdge] at hnot₂; omega
      have hd_eq : d = C.length - 2 := rfl
      split_ifs at hphi_eq <;> omega
    · simpa [hbi] using hphi_eq

  have vert_split_int : ∀ (a : Fin M.length) (k : Fin (M[a.val]'a.isLt).length),
      isIntChainVert a k.val →
      ∃ (r : ℕ) (hr : r + 1 < C.length),
        1 ≤ r ∧
        k.val = m_idx + r ∧
        (M[a.val]'a.isLt)[k.val]'k.isLt = C[r]'(Nat.lt_of_succ_lt hr) := by
    rintro a ⟨kv, hkv_lt⟩ ⟨ha_i, hlo, hhi⟩
    dsimp only at hlo hhi ⊢
    set r := kv - m_idx
    have hr1 : 1 ≤ r := by omega
    have hr : r + 1 < C.length := by omega
    have hk_eq : kv = m_idx + r := by omega
    have hMa : M[a.val]'a.isLt = P_new := by simp [M, ha_i]
    have hk_new : kv < P_new.length := by simpa [hMa] using hkv_lt
    refine ⟨r, hr, hr1, hk_eq, ?_⟩
    rw [getElem_eq_getD_zero (M[a.val]'a.isLt) _ _, hMa,
        getD_eq_getElem P_new kv hk_new 0]
    have hmid := getElem_append3_mid L₁ C L₂ kv hk_new
      (by dsimp [m_idx] at hlo; omega) (by dsimp [m_idx] at hhi; omega)
    simpa [P_new, m_idx, r] using hmid

  have vert_split_orig : ∀ (a : Fin M.length) (k : Fin (M[a.val]'a.isLt).length),
      ¬ isIntChainVert a k.val →
      let k' := psiVert a.val k.val
      ∃ (ha : a.val < polys.length) (hk' : k' < (polys[a.val]'ha).length),
        (M[a.val]'a.isLt)[k.val]'k.isLt = (polys[a.val]'ha)[k']'hk' ∧
        ((a.val, k') = (i.val, m_idx) ↔ a.val = i.val ∧ k.val = m_idx) ∧
        ((a.val, k') = (i.val, m_idx + 1) ↔ a.val = i.val ∧ k.val = m_idx + C.length - 1) ∧
        (∀ (b : Fin M.length) (k_b : Fin (M[b.val]'b.isLt).length),
          ¬ isChainEdge b k_b.val →
          (a.val, k') = (b.val, phiEdge b.val k_b.val) →
          a = b ∧ k.val = k_b.val) := by
    rintro a ⟨kv, hkv_lt⟩ hnot
    dsimp only at hnot ⊢
    have ha : a.val < polys.length := by simpa [hM_len] using a.isLt
    by_cases hai : a.val = i.val
    · have hMa : M[a.val]'a.isLt = P_new := by simp [M, hai]
      have hPa : polys[a.val]'ha = P_orig := by simpa [hai] using hPi
      have hk_new : kv < P_new.length := by simpa [hMa] using hkv_lt
      have hk_cases : kv ≤ m_idx ∨ m_idx + C.length - 1 ≤ kv := by
        dsimp [isIntChainVert] at hnot
        omega
      have hk'_orig : psiVert a.val kv < P_orig.length := by
        dsimp [psiVert]
        rw [if_pos hai, hPorig_len]
        rw [hPnew_len] at hk_new
        rcases hk_cases with hle | hge
        · rw [if_pos hle]; omega
        · rw [if_neg (by omega : ¬ (kv ≤ m_idx))]; dsimp [d]; omega
      have hk' : psiVert a.val kv < (polys[a.val]'ha).length := by
        simpa [hPa] using hk'_orig
      refine ⟨ha, hk', ?_, ?_, ?_, ?_⟩
      · rw [getElem_eq_getD_zero (M[a.val]'a.isLt) _ _,
            getElem_eq_getD_zero (polys[a.val]'ha) _ _,
            hMa, hPa,
            getD_eq_getElem P_new kv hk_new 0,
            getD_eq_getElem P_orig (psiVert a.val kv) hk'_orig 0]
        rcases hk_cases with hle | hge
        · have hpsi_eq : psiVert a.val kv = kv := by simp [psiVert, hai, hle]
          rcases lt_or_eq_of_le hle with hlt | h_eq_m
          · have hk_orig_lt : kv < P_orig.length := by simpa [hpsi_eq] using hk'_orig
            rw [getElem_eq_getD_zero P_orig _ _, hpsi_eq,
                getD_eq_getElem P_orig kv hk_orig_lt 0,
                getElem_append3_left L₁ C L₂ kv hk_new hlt,
                getElem_append3_left L₁ [U, V] L₂ kv hk_orig_lt hlt]
          · have h_lhs : P_new[kv]'hk_new = U := by
              rw [getElem_append3_mid L₁ C L₂ kv hk_new
                  (by dsimp [m_idx] at h_eq_m; omega) (by dsimp [m_idx] at h_eq_m; omega)]
              have hsub0 : kv - L₁.length = 0 := by dsimp [m_idx] at h_eq_m; omega
              simpa [hsub0] using hC0 (by omega)
            have h_rhs : P_orig[psiVert a.val kv]'hk'_orig = U := by
              rw [getElem_append3_mid L₁ [U, V] L₂ (psiVert a.val kv) hk'_orig
                  (by rw [hpsi_eq]; dsimp [m_idx] at h_eq_m; omega)
                  (by simp [hpsi_eq]; dsimp [m_idx] at h_eq_m; omega)]
              have hsub0 : psiVert a.val kv - L₁.length = 0 := by
                rw [hpsi_eq]; dsimp [m_idx] at h_eq_m; omega
              simp [hsub0]
            rw [h_lhs, h_rhs]
        · have hpsi_eq : psiVert a.val kv = kv - d := by
            simp [psiVert, hai, show ¬ (kv ≤ m_idx) by omega]
          by_cases hk_eq_end : kv = m_idx + C.length - 1
          · have h_lhs : P_new[kv]'hk_new = V := by
              rw [getElem_append3_mid L₁ C L₂ kv hk_new
                  (by dsimp [m_idx] at hk_eq_end; omega) (by dsimp [m_idx] at hk_eq_end; omega)]
              have hsubL : kv - L₁.length = C.length - 1 := by
                dsimp [m_idx] at hk_eq_end; omega
              simpa [hsubL] using hClast (by omega)
            have h_rhs : P_orig[psiVert a.val kv]'hk'_orig = V := by
              rw [getElem_append3_mid L₁ [U, V] L₂ (psiVert a.val kv) hk'_orig
                  (by rw [hpsi_eq]; dsimp [m_idx, d] at hk_eq_end ⊢; omega)
                  (by simp [hpsi_eq]; dsimp [m_idx, d] at hk_eq_end ⊢; omega)]
              have hsub1 : psiVert a.val kv - L₁.length = 1 := by
                rw [hpsi_eq]; dsimp [m_idx, d] at hk_eq_end ⊢; omega
              simp [hsub1]
            rw [h_lhs, h_rhs]
          · have hk_ge_L2 : L₁.length + C.length ≤ kv := by
              dsimp [m_idx] at hge hk_eq_end; omega
            have hpsi_ge_L2 : L₁.length + ([U, V] : List R3).length ≤ psiVert a.val kv := by
              rw [hpsi_eq]
              simp only [List.length_cons, List.length_nil]
              dsimp [m_idx, d] at hge hk_eq_end ⊢
              omega
            rw [getElem_append3_right L₁ C L₂ kv hk_new hk_ge_L2,
                getElem_append3_right L₁ [U, V] L₂ (psiVert a.val kv) hk'_orig hpsi_ge_L2]
            congr 1
            rw [hpsi_eq]
            simp only [List.length_cons, List.length_nil]
            dsimp [d]
            omega
      · simp only [Prod.mk.injEq, psiVert, if_pos hai]
        constructor
        · rintro ⟨_, hk'_eq⟩
          refine ⟨hai, ?_⟩
          split_ifs at hk'_eq with hle
          · exact hk'_eq
          · dsimp [d] at hk'_eq; omega
        · rintro ⟨_, rfl⟩
          exact ⟨hai, by simp⟩
      · simp only [Prod.mk.injEq, psiVert, if_pos hai]
        constructor
        · rintro ⟨_, hk'_eq⟩
          refine ⟨hai, ?_⟩
          split_ifs at hk'_eq with hle
          · omega
          · dsimp [d] at hk'_eq; omega
        · rintro ⟨_, rfl⟩
          refine ⟨hai, ?_⟩
          rw [if_neg (by omega : ¬ (m_idx + C.length - 1 ≤ m_idx))]
          dsimp [d]
          omega
      · intro b k_b hnot_b heq
        obtain ⟨hab_val, hidx_eq⟩ := Prod.mk.inj heq
        have hbi : b.val = i.val := hab_val.symm.trans hai
        refine ⟨Fin.ext hab_val, ?_⟩
        dsimp only [psiVert, phiEdge] at hidx_eq
        rw [if_pos hai, if_pos hbi] at hidx_eq
        have hb_cases : k_b.val < m_idx ∨ m_idx + C.length - 1 ≤ k_b.val := by
          dsimp [isChainEdge] at hnot_b; omega
        have hd_eq : d = C.length - 2 := rfl
        split_ifs at hidx_eq <;> omega
    · have hne_i : i.val ≠ a.val := Ne.symm hai
      have hMa : M[a.val]'a.isLt = polys[a.val]'ha := by simp [M, hne_i]
      have hpsi_eq : psiVert a.val kv = kv := by simp [psiVert, hai]
      have hk' : psiVert a.val kv < (polys[a.val]'ha).length := by
        simpa [hpsi_eq, hMa] using hkv_lt
      refine ⟨ha, hk', ?_, ?_, ?_, ?_⟩
      · rw [getElem_eq_getD_zero (M[a.val]'a.isLt) _ _,
            getElem_eq_getD_zero (polys[a.val]'ha) _ _,
            hMa, hpsi_eq]
      · simp [Prod.mk.injEq, hai]
      · simp [Prod.mk.injEq, hai]
      · intro b k_b _ heq
        obtain ⟨hab_val, hidx_eq⟩ := Prod.mk.inj heq
        have hbi : b.val ≠ i.val := hab_val ▸ hai
        refine ⟨Fin.ext hab_val, ?_⟩
        simpa [psiVert, phiEdge, hai, hbi] using hidx_eq

  
  have hNonVert_M : ∀ P ∈ M, ∀ k : Fin P.length,
      projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
        projXY (P[k.val]'k.isLt) := by
    intro P hP k
    obtain ⟨b_val, hb_lt, rfl⟩ := List.mem_iff_getElem.mp hP
    let b : Fin M.length := ⟨b_val, hb_lt⟩
    by_cases hch : isChainEdge b k.val
    · obtain ⟨r, hr, _, hv0, hv1⟩ := edge_split_chain b k hch
      change projXY ((M[b.val]'b.isLt)[(k.val + 1) % (M[b.val]'b.isLt).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k.isLt))) ≠ projXY ((M[b.val]'b.isLt)[k.val]'k.isLt)
      rw [hv1, hv0]
      exact q_adj_ne r hr
    · obtain ⟨hb, hr', _, hv0, hv1⟩ := edge_split_bg b k hch
      change projXY ((M[b.val]'b.isLt)[(k.val + 1) % (M[b.val]'b.isLt).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k.isLt))) ≠ projXY ((M[b.val]'b.isLt)[k.val]'k.isLt)
      rw [hv1, hv0]
      exact hReg.2.1 (polys[b.val]'hb) (List.getElem_mem hb) ⟨phiEdge b.val k.val, hr'⟩

  
  have hVertAvoid_M : ∀ a : Fin M.length, ∀ k : Fin (M[a.val]'a.isLt).length,
      ∀ b : Fin M.length, ∀ s ∈ Set.Ico (0 : ℝ) ((M[b.val]'b.isLt).length : ℝ),
        projXY ((M[a.val]'a.isLt)[k.val]'k.isLt) = projXY (plCurve (M[b.val]'b.isLt) s) →
        a = b ∧ s = (k.val : ℝ) := by
    intro a k b s hs hxy
    obtain ⟨k_b, α, hα, rfl⟩ := plCurve_split (M[b.val]'b.isLt) s hs
    rw [(plCurve_edge (M[b.val]'b.isLt) k_b α hα).2, projXY_affine] at hxy
    by_cases hv_int : isIntChainVert a k.val
    · obtain ⟨r, hr, hr1, hk_eq, hv_eq⟩ := vert_split_int a k hv_int
      rw [hv_eq] at hxy
      by_cases he_ch : isChainEdge b k_b.val
      · obtain ⟨r_b, hr_b, hkb_eq, he0, he1⟩ := edge_split_chain b k_b he_ch
        rw [he0, he1] at hxy
        obtain ⟨rfl, rfl⟩ := q_vert_hit r (Nat.lt_of_succ_lt hr) r_b hr_b α hα hxy
        refine ⟨Fin.ext (hv_int.1.trans he_ch.1.symm), ?_⟩
        rw [hkb_eq, hk_eq]
        ring
      · exfalso
        obtain ⟨hb, hr', hBg, he0, he1⟩ := edge_split_bg b k_b he_ch
        rw [he0, he1] at hxy
        have hP_getD : polys.getD b.val [] = polys[b.val]'hb := getD_eq_getElem polys b.val hb []
        have h0_eq : (polys[b.val]'hb)[phiEdge b.val k_b.val]'hr' =
            (polys.getD b.val []).getD (phiEdge b.val k_b.val) 0 := by
          rw [hP_getD, getD_eq_getElem (polys[b.val]'hb) _ hr' 0]
        have h1_eq : (polys[b.val]'hb)[(phiEdge b.val k_b.val + 1) % (polys[b.val]'hb).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt hr')) =
            (polys.getD b.val []).getD
              ((phiEdge b.val k_b.val + 1) % (polys.getD b.val []).length) 0 := by
          simp only [hP_getD]
          exact (getD_eq_getElem (polys[b.val]'hb) _ _ 0).symm
        rw [h0_eq, h1_eq] at hxy
        exact clrPt_avoid _ (hCclrPt r hr hr1) b.val (phiEdge b.val k_b.val) hBg α hxy
    · obtain ⟨ha, hk', hv_eq, hiff_U, hiff_V, hcompat⟩ := vert_split_orig a k hv_int
      rw [hv_eq] at hxy
      by_cases he_ch : isChainEdge b k_b.val
      · obtain ⟨r_b, hr_b, hkb_eq, he0, he1⟩ := edge_split_chain b k_b he_ch
        rw [he0, he1] at hxy
        by_cases h_is_U : (a.val, psiVert a.val k.val) = (i.val, m_idx)
        · obtain ⟨ha_i, hk_m⟩ := hiff_U.mp h_is_U
          have hvert_U : (polys[a.val]'ha)[psiVert a.val k.val]'hk' = C[0]'(by omega) := by
            have hPa : polys[a.val]'ha = P_orig := by simpa [ha_i] using hPi
            have hpsi_m : psiVert a.val k.val = m_idx := (Prod.mk.inj h_is_U).2
            rw [getElem_eq_getD_zero (polys[a.val]'ha) _ _, hPa, hpsi_m,
                getD_eq_getElem P_orig m_idx (by rw [hPorig_len]; omega) 0,
                getElem_append3_mid L₁ [U, V] L₂ m_idx (by rw [hPorig_len]; omega)
                  (le_refl L₁.length) (by simp [m_idx])]
            simpa [m_idx] using (hC0 (by omega)).symm
          rw [hvert_U] at hxy
          obtain ⟨hr0, rfl⟩ := q_vert_hit 0 (by omega) r_b hr_b α hα hxy
          subst hr0
          refine ⟨Fin.ext (ha_i.trans he_ch.1.symm), ?_⟩
          rw [hkb_eq, hk_m]
          ring
        · by_cases h_is_V : (a.val, psiVert a.val k.val) = (i.val, m_idx + 1)
          · exfalso
            obtain ⟨ha_i, _⟩ := hiff_V.mp h_is_V
            have hvert_V : (polys[a.val]'ha)[psiVert a.val k.val]'hk' =
                C[C.length - 1]'(by omega) := by
              have hPa : polys[a.val]'ha = P_orig := by simpa [ha_i] using hPi
              have hpsi_m1 : psiVert a.val k.val = m_idx + 1 := (Prod.mk.inj h_is_V).2
              rw [getElem_eq_getD_zero (polys[a.val]'ha) _ _, hPa, hpsi_m1,
                  getD_eq_getElem P_orig (m_idx + 1) (by rw [hPorig_len]; omega) 0,
                  getElem_append3_mid L₁ [U, V] L₂ (m_idx + 1) (by rw [hPorig_len]; omega)
                    (by dsimp [m_idx]; omega) (by simp [m_idx])]
              have hsub1 : m_idx + 1 - L₁.length = 1 := by dsimp [m_idx]; omega
              simpa [hsub1] using (hClast (by omega)).symm
            rw [hvert_V] at hxy
            obtain ⟨hr_last, _⟩ := q_vert_hit (C.length - 1) (by omega) r_b hr_b α hα hxy
            omega
          · exfalso
            have h_in_strip : projXY ((polys[a.val]'ha)[psiVert a.val k.val]'hk') ∈
                sliverStrip2D u w v τ_base := by
              rw [hxy]
              exact q_seg_strip r_b hr_b α ⟨hα.1, le_of_lt hα.2⟩
            have hP_getD : polys.getD a.val [] = polys[a.val]'ha := getD_eq_getElem polys a.val ha []
            have hk'_len : psiVert a.val k.val < (polys.getD a.val []).length := by
              rw [hP_getD]
              exact hk'
            have hgetD_v : (polys.getD a.val []).getD (psiVert a.val k.val) 0 =
                (polys[a.val]'ha)[psiVert a.val k.val]'hk' := by
              simp only [hP_getD]
              exact getD_eq_getElem (polys[a.val]'ha) _ hk' 0
            exact hStripVert a.val ha (psiVert a.val k.val) hk'_len h_is_U h_is_V
              (hgetD_v.symm ▸ h_in_strip)
      · obtain ⟨hb, hr', _, he0, he1⟩ := edge_split_bg b k_b he_ch
        rw [he0, he1] at hxy
        set r' := phiEdge b.val k_b.val
        obtain ⟨ht'_mem, ht'_curve⟩ := plCurve_edge (polys[b.val]'hb) ⟨r', hr'⟩ α hα
        have hxy_orig : projXY ((polys[a.val]'ha)[psiVert a.val k.val]'hk') =
            projXY (plCurve (polys[b.val]'hb) ((r' : ℝ) + α)) := by
          rw [ht'_curve, projXY_affine]
          exact hxy
        obtain ⟨hab_fin, ht'_eq⟩ := hReg.2.2.1
          ⟨a.val, ha⟩ ⟨psiVert a.val k.val, hk'⟩ ⟨b.val, hb⟩ ((r' : ℝ) + α) ht'_mem hxy_orig
        have hab_val : a.val = b.val := congrArg (fun z : Fin polys.length => z.val) hab_fin
        obtain ⟨hr'_k', rfl⟩ := nat_add_ico_inj r' (psiVert a.val k.val) α 0
          hα ⟨le_rfl, zero_lt_one⟩ (by linarith)
        obtain ⟨rfl, hk_eq_kb⟩ := hcompat b k_b he_ch (Prod.ext hab_val hr'_k'.symm)
        exact ⟨rfl, by simp [hk_eq_kb]⟩

  
  have same_edge_inj : ∀ (b : Fin M.length) (k_b : Fin (M[b.val]'b.isLt).length)
      {t₁ t₂ : ℝ},
      t₁ ∈ Set.Ioo (k_b.val : ℝ) ((k_b.val : ℝ) + 1) →
      t₂ ∈ Set.Ioo (k_b.val : ℝ) ((k_b.val : ℝ) + 1) →
      projXY (plCurve (M[b.val]'b.isLt) t₁) = projXY (plCurve (M[b.val]'b.isLt) t₂) →
      t₁ = t₂ := by
    intro b k_b t₁ t₂ ht₁ ht₂ heq
    set α₁ := t₁ - (k_b.val : ℝ)
    set α₂ := t₂ - (k_b.val : ℝ)
    have hα₁ : α₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α₁]; linarith [ht₁.1], by dsimp [α₁]; linarith [ht₁.2]⟩
    have hα₂ : α₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α₂]; linarith [ht₂.1], by dsimp [α₂]; linarith [ht₂.2]⟩
    have ht₁_eq : t₁ = (k_b.val : ℝ) + α₁ := by dsimp [α₁]; ring
    have ht₂_eq : t₂ = (k_b.val : ℝ) + α₂ := by dsimp [α₂]; ring
    rw [ht₁_eq, ht₂_eq,
        (plCurve_edge (M[b.val]'b.isLt) k_b α₁ hα₁).2,
        (plCurve_edge (M[b.val]'b.isLt) k_b α₂ hα₂).2,
        projXY_affine, projXY_affine] at heq
    have hne_end := hNonVert_M (M[b.val]'b.isLt) (List.getElem_mem b.isLt) k_b
    have hα_eq := seg_inj_2D _ _ α₁ α₂ hne_end heq
    linarith

  have third_hit_open : ∀ (i₁ i₃ : Fin M.length) (k₁ : Fin (M[i₁.val]'i₁.isLt).length)
      {s₁ s₃ : ℝ},
      s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1) →
      s₃ ∈ Set.Ico (0 : ℝ) ((M[i₃.val]'i₃.isLt).length : ℝ) →
      projXY (plCurve (M[i₃.val]'i₃.isLt) s₃) = projXY (plCurve (M[i₁.val]'i₁.isLt) s₁) →
      ∃ (k₃ : Fin (M[i₃.val]'i₃.isLt).length) (α₃ : ℝ),
        α₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ s₃ = (k₃.val : ℝ) + α₃ := by
    intro i₁ i₃ k₁ s₁ s₃ hs₁ hs₃ hxy₃
    obtain ⟨k₃, α₃, hα₃, rfl⟩ := plCurve_split (M[i₃.val]'i₃.isLt) s₃ hs₃
    refine ⟨k₃, α₃, ⟨?_, hα₃.2⟩, rfl⟩
    rcases eq_or_lt_of_le hα₃.1 with rfl | hpos
    · exfalso
      have hs₃_0 : plCurve (M[i₃.val]'i₃.isLt) ((k₃.val : ℝ) + 0) =
          (M[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt := by
        rw [(plCurve_edge (M[i₃.val]'i₃.isLt) k₃ 0 ⟨le_rfl, zero_lt_one⟩).2]
        simp
      rw [hs₃_0] at hxy₃
      have hs₁_ico : s₁ ∈ Set.Ico (0 : ℝ) ((M[i₁.val]'i₁.isLt).length : ℝ) := by
        have hk₁_le : (k₁.val : ℝ) + 1 ≤ ((M[i₁.val]'i₁.isLt).length : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt k₁.isLt)
        exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_le⟩
      obtain ⟨_, hs₁_eq⟩ := hVertAvoid_M i₃ k₃ i₁ s₁ hs₁_ico hxy₃
      by_cases hle : k₃.val ≤ k₁.val
      · have hcast : (k₃.val : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_le.mpr hle
        linarith [hs₁.1]
      · have hcast : (k₁.val : ℝ) + 1 ≤ (k₃.val : ℝ) := by
          exact_mod_cast (show k₁.val + 1 ≤ k₃.val by omega)
        linarith [hs₁.2]
    · exact hpos

  
  refine ⟨hEmb, hNonVert_M, hVertAvoid_M, ?_⟩
  intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
  set α₁ := s₁ - (k₁.val : ℝ)
  set α₂ := s₂ - (k₂.val : ℝ)
  have hα₁_ioo : α₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [α₁]; linarith [hs₁.1], by dsimp [α₁]; linarith [hs₁.2]⟩
  have hα₂_ioo : α₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [α₂]; linarith [hs₂.1], by dsimp [α₂]; linarith [hs₂.2]⟩
  have hα₁_ico : α₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₁_ioo.1.le, hα₁_ioo.2⟩
  have hα₂_ico : α₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₂_ioo.1.le, hα₂_ioo.2⟩
  have hs₁_eq : s₁ = (k₁.val : ℝ) + α₁ := by dsimp [α₁]; ring
  have hs₂_eq : s₂ = (k₂.val : ℝ) + α₂ := by dsimp [α₂]; ring

  have hne_edge : ¬ (i₁ = i₂ ∧ k₁.val = k₂.val) := by
    rintro ⟨rfl, hk_eq⟩
    have hk_fin : k₁ = k₂ := Fin.ext hk_eq
    subst hk_fin
    exact hne (congrArg (Prod.mk i₁.val) (same_edge_inj i₁ k₁ hs₁ hs₂ hxy))

  have hcurve₁ : projXY (plCurve (M[i₁.val]'i₁.isLt) s₁) =
      (1 - α₁) • projXY ((M[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) +
      α₁ • projXY ((M[i₁.val]'i₁.isLt)[(k₁.val + 1) % (M[i₁.val]'i₁.isLt).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k₁.isLt))) := by
    rw [hs₁_eq, (plCurve_edge (M[i₁.val]'i₁.isLt) k₁ α₁ hα₁_ico).2, projXY_affine]

  have hcurve₂ : projXY (plCurve (M[i₂.val]'i₂.isLt) s₂) =
      (1 - α₂) • projXY ((M[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) +
      α₂ • projXY ((M[i₂.val]'i₂.isLt)[(k₂.val + 1) % (M[i₂.val]'i₂.isLt).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt k₂.isLt))) := by
    rw [hs₂_eq, (plCurve_edge (M[i₂.val]'i₂.isLt) k₂ α₂ hα₂_ico).2, projXY_affine]

  by_cases hch₁ : isChainEdge i₁ k₁.val
  · obtain ⟨r₁, hr₁, hk₁_eq, hv₁_0, hv₁_1⟩ := edge_split_chain i₁ k₁ hch₁
    by_cases hch₂ : isChainEdge i₂ k₂.val
    · exfalso
      obtain ⟨r₂, hr₂, hk₂_eq, hv₂_0, hv₂_1⟩ := edge_split_chain i₂ k₂ hch₂
      have hxy_q :
          (1 - α₁) • q ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ • q ⟨r₁ + 1, hr₁⟩ =
          (1 - α₂) • q ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ • q ⟨r₂ + 1, hr₂⟩ := by
        have h := hxy
        rw [hcurve₁, hcurve₂, hv₁_0, hv₁_1, hv₂_0, hv₂_1] at h
        exact h
      obtain ⟨rfl, _⟩ := q_open_hit r₁ hr₁ r₂ hr₂ α₁ α₂ hα₁_ioo hα₂_ioo hxy_q
      exact hne_edge ⟨Fin.ext (hch₁.1.trans hch₂.1.symm), hk₁_eq.trans hk₂_eq.symm⟩
    · obtain ⟨hi₂', hr'₂, hBg₂, hv₂_0, hv₂_1⟩ := edge_split_bg i₂ k₂ hch₂
      set r'₂ := phiEdge i₂.val k₂.val
      have hP₂_getD : polys.getD i₂.val [] = polys[i₂.val]'hi₂' := getD_eq_getElem polys i₂.val hi₂' []
      have hg₂_0 : (polys[i₂.val]'hi₂')[r'₂]'hr'₂ =
          (polys.getD i₂.val []).getD r'₂ 0 := by
        rw [hP₂_getD, getD_eq_getElem (polys[i₂.val]'hi₂') r'₂ hr'₂ 0]
      have hg₂_1 : (polys[i₂.val]'hi₂')[(r'₂ + 1) % (polys[i₂.val]'hi₂').length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hr'₂)) =
          (polys.getD i₂.val []).getD ((r'₂ + 1) % (polys.getD i₂.val []).length) 0 := by
        simp only [hP₂_getD]
        exact (getD_eq_getElem (polys[i₂.val]'hi₂') _ _ 0).symm
      refine ⟨?_, ?_⟩
      · rw [hv₁_0, hv₁_1, hv₂_0, hv₂_1, hg₂_0, hg₂_1]
        exact (clrChord_trans _ _ (hCchords r₁ hr₁) i₂.val r'₂ hBg₂).1
      · intro i₃ s₃ hs₃ hxy₃
        obtain ⟨k₃, α₃, hα₃_ioo, hs₃_eq⟩ := third_hit_open i₁ i₃ k₁ hs₁ hs₃ hxy₃
        have hα₃_ico : α₃ ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩
        have hcurve₃ : projXY (plCurve (M[i₃.val]'i₃.isLt) s₃) =
            (1 - α₃) • projXY ((M[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt) +
            α₃ • projXY ((M[i₃.val]'i₃.isLt)[(k₃.val + 1) % (M[i₃.val]'i₃.isLt).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt k₃.isLt))) := by
          rw [hs₃_eq, (plCurve_edge (M[i₃.val]'i₃.isLt) k₃ α₃ hα₃_ico).2, projXY_affine]
        by_cases hch₃ : isChainEdge i₃ k₃.val
        · left
          obtain ⟨r₃, hr₃, hk₃_eq, hv₃_0, hv₃_1⟩ := edge_split_chain i₃ k₃ hch₃
          have hxy_q :
              (1 - α₃) • q ⟨r₃, Nat.lt_of_succ_lt hr₃⟩ + α₃ • q ⟨r₃ + 1, hr₃⟩ =
              (1 - α₁) • q ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ • q ⟨r₁ + 1, hr₁⟩ := by
            have h := hxy₃
            rw [hcurve₃, hcurve₁, hv₃_0, hv₃_1, hv₁_0, hv₁_1] at h
            exact h
          obtain ⟨rfl, rfl⟩ := q_open_hit r₃ hr₃ r₁ hr₁ α₃ α₁ hα₃_ioo hα₁_ioo hxy_q
          refine ⟨Fin.ext (hch₃.1.trans hch₁.1.symm), ?_⟩
          rw [hs₃_eq, hs₁_eq, hk₃_eq, hk₁_eq]
        · right
          obtain ⟨hi₃', hr'₃, hBg₃, hv₃_0, hv₃_1⟩ := edge_split_bg i₃ k₃ hch₃
          set r'₃ := phiEdge i₃.val k₃.val
          have hP₃_getD : polys.getD i₃.val [] = polys[i₃.val]'hi₃' :=
            getD_eq_getElem polys i₃.val hi₃' []
          have hg₃_0 : (polys[i₃.val]'hi₃')[r'₃]'hr'₃ =
              (polys.getD i₃.val []).getD r'₃ 0 := by
            rw [hP₃_getD, getD_eq_getElem (polys[i₃.val]'hi₃') r'₃ hr'₃ 0]
          have hg₃_1 : (polys[i₃.val]'hi₃')[(r'₃ + 1) % (polys[i₃.val]'hi₃').length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt hr'₃)) =
              (polys.getD i₃.val []).getD ((r'₃ + 1) % (polys.getD i₃.val []).length) 0 := by
            simp only [hP₃_getD]
            exact (getD_eq_getElem (polys[i₃.val]'hi₃') _ _ 0).symm
          have hpt_3 :
              (1 - α₁) • q ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ • q ⟨r₁ + 1, hr₁⟩ =
              (1 - α₃) • projXY ((polys.getD i₃.val []).getD r'₃ 0) +
              α₃ • projXY ((polys.getD i₃.val []).getD
                ((r'₃ + 1) % (polys.getD i₃.val []).length) 0) := by
            have h := hxy₃.symm
            rw [hcurve₁, hcurve₃, hv₁_0, hv₁_1, hv₃_0, hv₃_1, hg₃_0, hg₃_1] at h
            exact h
          have hpt_2 :
              (1 - α₁) • q ⟨r₁, Nat.lt_of_succ_lt hr₁⟩ + α₁ • q ⟨r₁ + 1, hr₁⟩ =
              (1 - α₂) • projXY ((polys.getD i₂.val []).getD r'₂ 0) +
              α₂ • projXY ((polys.getD i₂.val []).getD
                ((r'₂ + 1) % (polys.getD i₂.val []).length) 0) := by
            have h := hxy
            rw [hcurve₁, hcurve₂, hv₁_0, hv₁_1, hv₂_0, hv₂_1, hg₂_0, hg₂_1] at h
            exact h
          have hbg_eq := clrChord_excl _ _ (hCchords r₁ hr₁) α₁ hα₁_ioo
            i₃.val r'₃ i₂.val r'₂ α₃ α₂ hBg₃ hBg₂
            ⟨hα₃_ioo.1.le, hα₃_ioo.2.le⟩ ⟨hα₂_ioo.1.le, hα₂_ioo.2.le⟩ hpt_3 hpt_2
          obtain ⟨rfl, hk₃₂_val⟩ := phiEdge_inj i₃ i₂ k₃ k₂ hch₃ hch₂ hbg_eq
          have hk₃₂ : k₃ = k₂ := Fin.ext hk₃₂_val
          subst hk₃₂
          have hs₃_ioo : s₃ ∈ Set.Ioo (k₃.val : ℝ) ((k₃.val : ℝ) + 1) :=
            ⟨by rw [hs₃_eq]; linarith [hα₃_ioo.1], by rw [hs₃_eq]; linarith [hα₃_ioo.2]⟩
          exact ⟨rfl, same_edge_inj i₃ k₃ hs₃_ioo hs₂ (hxy₃.trans hxy)⟩
  · obtain ⟨hi₁', hr'₁, hBg₁, hv₁_0, hv₁_1⟩ := edge_split_bg i₁ k₁ hch₁
    set r'₁ := phiEdge i₁.val k₁.val
    have hP₁_getD : polys.getD i₁.val [] = polys[i₁.val]'hi₁' := getD_eq_getElem polys i₁.val hi₁' []
    have hg₁_0 : (polys[i₁.val]'hi₁')[r'₁]'hr'₁ =
        (polys.getD i₁.val []).getD r'₁ 0 := by
      rw [hP₁_getD, getD_eq_getElem (polys[i₁.val]'hi₁') r'₁ hr'₁ 0]
    have hg₁_1 : (polys[i₁.val]'hi₁')[(r'₁ + 1) % (polys[i₁.val]'hi₁').length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr'₁)) =
        (polys.getD i₁.val []).getD ((r'₁ + 1) % (polys.getD i₁.val []).length) 0 := by
      simp only [hP₁_getD]
      exact (getD_eq_getElem (polys[i₁.val]'hi₁') _ _ 0).symm
    by_cases hch₂ : isChainEdge i₂ k₂.val
    · obtain ⟨r₂, hr₂, hk₂_eq, hv₂_0, hv₂_1⟩ := edge_split_chain i₂ k₂ hch₂
      refine ⟨?_, ?_⟩
      · rw [hv₁_0, hv₁_1, hv₂_0, hv₂_1, hg₁_0, hg₁_1]
        exact (clrChord_trans _ _ (hCchords r₂ hr₂) i₁.val r'₁ hBg₁).2
      · intro i₃ s₃ hs₃ hxy₃
        obtain ⟨k₃, α₃, hα₃_ioo, hs₃_eq⟩ := third_hit_open i₁ i₃ k₁ hs₁ hs₃ hxy₃
        have hα₃_ico : α₃ ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩
        have hcurve₃ : projXY (plCurve (M[i₃.val]'i₃.isLt) s₃) =
            (1 - α₃) • projXY ((M[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt) +
            α₃ • projXY ((M[i₃.val]'i₃.isLt)[(k₃.val + 1) % (M[i₃.val]'i₃.isLt).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt k₃.isLt))) := by
          rw [hs₃_eq, (plCurve_edge (M[i₃.val]'i₃.isLt) k₃ α₃ hα₃_ico).2, projXY_affine]
        by_cases hch₃ : isChainEdge i₃ k₃.val
        · right
          obtain ⟨r₃, hr₃, hk₃_eq, hv₃_0, hv₃_1⟩ := edge_split_chain i₃ k₃ hch₃
          have hxy_q :
              (1 - α₃) • q ⟨r₃, Nat.lt_of_succ_lt hr₃⟩ + α₃ • q ⟨r₃ + 1, hr₃⟩ =
              (1 - α₂) • q ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ • q ⟨r₂ + 1, hr₂⟩ := by
            have h := hxy₃.trans hxy
            rw [hcurve₃, hcurve₂, hv₃_0, hv₃_1, hv₂_0, hv₂_1] at h
            exact h
          obtain ⟨rfl, rfl⟩ := q_open_hit r₃ hr₃ r₂ hr₂ α₃ α₂ hα₃_ioo hα₂_ioo hxy_q
          refine ⟨Fin.ext (hch₃.1.trans hch₂.1.symm), ?_⟩
          rw [hs₃_eq, hs₂_eq, hk₃_eq, hk₂_eq]
        · left
          obtain ⟨hi₃', hr'₃, hBg₃, hv₃_0, hv₃_1⟩ := edge_split_bg i₃ k₃ hch₃
          set r'₃ := phiEdge i₃.val k₃.val
          have hP₃_getD : polys.getD i₃.val [] = polys[i₃.val]'hi₃' :=
            getD_eq_getElem polys i₃.val hi₃' []
          have hg₃_0 : (polys[i₃.val]'hi₃')[r'₃]'hr'₃ =
              (polys.getD i₃.val []).getD r'₃ 0 := by
            rw [hP₃_getD, getD_eq_getElem (polys[i₃.val]'hi₃') r'₃ hr'₃ 0]
          have hg₃_1 : (polys[i₃.val]'hi₃')[(r'₃ + 1) % (polys[i₃.val]'hi₃').length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt hr'₃)) =
              (polys.getD i₃.val []).getD ((r'₃ + 1) % (polys.getD i₃.val []).length) 0 := by
            simp only [hP₃_getD]
            exact (getD_eq_getElem (polys[i₃.val]'hi₃') _ _ 0).symm
          have hpt_3 :
              (1 - α₂) • q ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ • q ⟨r₂ + 1, hr₂⟩ =
              (1 - α₃) • projXY ((polys.getD i₃.val []).getD r'₃ 0) +
              α₃ • projXY ((polys.getD i₃.val []).getD
                ((r'₃ + 1) % (polys.getD i₃.val []).length) 0) := by
            have h := (hxy₃.trans hxy).symm
            rw [hcurve₂, hcurve₃, hv₂_0, hv₂_1, hv₃_0, hv₃_1, hg₃_0, hg₃_1] at h
            exact h
          have hpt_1 :
              (1 - α₂) • q ⟨r₂, Nat.lt_of_succ_lt hr₂⟩ + α₂ • q ⟨r₂ + 1, hr₂⟩ =
              (1 - α₁) • projXY ((polys.getD i₁.val []).getD r'₁ 0) +
              α₁ • projXY ((polys.getD i₁.val []).getD
                ((r'₁ + 1) % (polys.getD i₁.val []).length) 0) := by
            have h := hxy.symm
            rw [hcurve₂, hcurve₁, hv₂_0, hv₂_1, hv₁_0, hv₁_1, hg₁_0, hg₁_1] at h
            exact h
          have hbg_eq := clrChord_excl _ _ (hCchords r₂ hr₂) α₂ hα₂_ioo
            i₃.val r'₃ i₁.val r'₁ α₃ α₁ hBg₃ hBg₁
            ⟨hα₃_ioo.1.le, hα₃_ioo.2.le⟩ ⟨hα₁_ioo.1.le, hα₁_ioo.2.le⟩ hpt_3 hpt_1
          obtain ⟨rfl, hk₃₁_val⟩ := phiEdge_inj i₃ i₁ k₃ k₁ hch₃ hch₁ hbg_eq
          have hk₃₁ : k₃ = k₁ := Fin.ext hk₃₁_val
          subst hk₃₁
          have hs₃_ioo : s₃ ∈ Set.Ioo (k₃.val : ℝ) ((k₃.val : ℝ) + 1) :=
            ⟨by rw [hs₃_eq]; linarith [hα₃_ioo.1], by rw [hs₃_eq]; linarith [hα₃_ioo.2]⟩
          exact ⟨rfl, same_edge_inj i₃ k₃ hs₃_ioo hs₁ hxy₃⟩
    · obtain ⟨hi₂', hr'₂, hBg₂, hv₂_0, hv₂_1⟩ := edge_split_bg i₂ k₂ hch₂
      set r'₂ := phiEdge i₂.val k₂.val
      have hne_bg : (i₁.val, r'₁) ≠ (i₂.val, r'₂) := by
        intro heq
        exact hne_edge (phiEdge_inj i₁ i₂ k₁ k₂ hch₁ hch₂ heq)
      set t'₁ := (r'₁ : ℝ) + α₁
      set t'₂ := (r'₂ : ℝ) + α₂
      have ht'₁_ioo : t'₁ ∈ Set.Ioo (r'₁ : ℝ) ((r'₁ : ℝ) + 1) :=
        ⟨by dsimp [t'₁]; linarith [hα₁_ioo.1], by dsimp [t'₁]; linarith [hα₁_ioo.2]⟩
      have ht'₂_ioo : t'₂ ∈ Set.Ioo (r'₂ : ℝ) ((r'₂ : ℝ) + 1) :=
        ⟨by dsimp [t'₂]; linarith [hα₂_ioo.1], by dsimp [t'₂]; linarith [hα₂_ioo.2]⟩
      have hne_orig : (i₁.val, t'₁) ≠ (i₂.val, t'₂) := by
        intro heq
        obtain ⟨hi_eq, ht_eq⟩ := Prod.mk.inj heq
        obtain ⟨hr_eq, _⟩ := nat_add_ico_inj r'₁ r'₂ α₁ α₂ hα₁_ico hα₂_ico ht_eq
        exact hne_bg (Prod.ext hi_eq hr_eq)
      have hc_orig₁ : plCurve (polys[i₁.val]'hi₁') t'₁ = plCurve (M[i₁.val]'i₁.isLt) s₁ := by
        rw [(plCurve_edge (polys[i₁.val]'hi₁') ⟨r'₁, hr'₁⟩ α₁ hα₁_ico).2,
            hs₁_eq, (plCurve_edge (M[i₁.val]'i₁.isLt) k₁ α₁ hα₁_ico).2, hv₁_0, hv₁_1]
      have hc_orig₂ : plCurve (polys[i₂.val]'hi₂') t'₂ = plCurve (M[i₂.val]'i₂.isLt) s₂ := by
        rw [(plCurve_edge (polys[i₂.val]'hi₂') ⟨r'₂, hr'₂⟩ α₂ hα₂_ico).2,
            hs₂_eq, (plCurve_edge (M[i₂.val]'i₂.isLt) k₂ α₂ hα₂_ico).2, hv₂_0, hv₂_1]
      have hxy_orig : projXY (plCurve (polys[i₁.val]'hi₁') t'₁) =
          projXY (plCurve (polys[i₂.val]'hi₂') t'₂) := by
        rw [hc_orig₁, hc_orig₂, hxy]
      obtain ⟨hdet_orig, h3_orig⟩ := hReg.2.2.2
        ⟨i₁.val, hi₁'⟩ ⟨i₂.val, hi₂'⟩ ⟨r'₁, hr'₁⟩ ⟨r'₂, hr'₂⟩
        t'₁ ht'₁_ioo t'₂ ht'₂_ioo hne_orig hxy_orig
      refine ⟨?_, ?_⟩
      · rw [hv₁_0, hv₁_1, hv₂_0, hv₂_1]
        exact hdet_orig
      · intro i₃ s₃ hs₃ hxy₃
        obtain ⟨k₃, α₃, hα₃_ioo, hs₃_eq⟩ := third_hit_open i₁ i₃ k₁ hs₁ hs₃ hxy₃
        have hα₃_ico : α₃ ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₃_ioo.1.le, hα₃_ioo.2⟩
        have hcurve₃ : projXY (plCurve (M[i₃.val]'i₃.isLt) s₃) =
            (1 - α₃) • projXY ((M[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt) +
            α₃ • projXY ((M[i₃.val]'i₃.isLt)[(k₃.val + 1) % (M[i₃.val]'i₃.isLt).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt k₃.isLt))) := by
          rw [hs₃_eq, (plCurve_edge (M[i₃.val]'i₃.isLt) k₃ α₃ hα₃_ico).2, projXY_affine]
        by_cases hch₃ : isChainEdge i₃ k₃.val
        · exfalso
          obtain ⟨r₃, hr₃, _, hv₃_0, hv₃_1⟩ := edge_split_chain i₃ k₃ hch₃
          have hP₂_getD : polys.getD i₂.val [] = polys[i₂.val]'hi₂' :=
            getD_eq_getElem polys i₂.val hi₂' []
          have hg₂_0 : (polys[i₂.val]'hi₂')[r'₂]'hr'₂ =
              (polys.getD i₂.val []).getD r'₂ 0 := by
            rw [hP₂_getD, getD_eq_getElem (polys[i₂.val]'hi₂') r'₂ hr'₂ 0]
          have hg₂_1 : (polys[i₂.val]'hi₂')[(r'₂ + 1) % (polys[i₂.val]'hi₂').length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt hr'₂)) =
              (polys.getD i₂.val []).getD ((r'₂ + 1) % (polys.getD i₂.val []).length) 0 := by
            simp only [hP₂_getD]
            exact (getD_eq_getElem (polys[i₂.val]'hi₂') _ _ 0).symm
          have hpt_1 :
              (1 - α₃) • q ⟨r₃, Nat.lt_of_succ_lt hr₃⟩ + α₃ • q ⟨r₃ + 1, hr₃⟩ =
              (1 - α₁) • projXY ((polys.getD i₁.val []).getD r'₁ 0) +
              α₁ • projXY ((polys.getD i₁.val []).getD
                ((r'₁ + 1) % (polys.getD i₁.val []).length) 0) := by
            have h := hxy₃
            rw [hcurve₃, hcurve₁, hv₃_0, hv₃_1, hv₁_0, hv₁_1, hg₁_0, hg₁_1] at h
            exact h
          have hpt_2 :
              (1 - α₃) • q ⟨r₃, Nat.lt_of_succ_lt hr₃⟩ + α₃ • q ⟨r₃ + 1, hr₃⟩ =
              (1 - α₂) • projXY ((polys.getD i₂.val []).getD r'₂ 0) +
              α₂ • projXY ((polys.getD i₂.val []).getD
                ((r'₂ + 1) % (polys.getD i₂.val []).length) 0) := by
            have h := hxy₃.trans hxy
            rw [hcurve₃, hcurve₂, hv₃_0, hv₃_1, hv₂_0, hv₂_1, hg₂_0, hg₂_1] at h
            exact h
          exact hne_bg (clrChord_excl _ _ (hCchords r₃ hr₃) α₃ hα₃_ioo
            i₁.val r'₁ i₂.val r'₂ α₁ α₂ hBg₁ hBg₂
            ⟨hα₁_ioo.1.le, hα₁_ioo.2.le⟩ ⟨hα₂_ioo.1.le, hα₂_ioo.2.le⟩ hpt_1 hpt_2)
        · obtain ⟨hi₃', hr'₃, _, hv₃_0, hv₃_1⟩ := edge_split_bg i₃ k₃ hch₃
          set r'₃ := phiEdge i₃.val k₃.val
          obtain ⟨ht'₃_ico, hc₃⟩ := plCurve_edge (polys[i₃.val]'hi₃') ⟨r'₃, hr'₃⟩ α₃ hα₃_ico
          have hc_orig₃ : plCurve (polys[i₃.val]'hi₃') ((r'₃ : ℝ) + α₃) =
              plCurve (M[i₃.val]'i₃.isLt) s₃ := by
            rw [hc₃, hs₃_eq, (plCurve_edge (M[i₃.val]'i₃.isLt) k₃ α₃ hα₃_ico).2, hv₃_0, hv₃_1]
          have hxy₃_orig : projXY (plCurve (polys[i₃.val]'hi₃') ((r'₃ : ℝ) + α₃)) =
              projXY (plCurve (polys[i₁.val]'hi₁') t'₁) := by
            rw [hc_orig₃, hc_orig₁, hxy₃]
          rcases h3_orig ⟨i₃.val, hi₃'⟩ ((r'₃ : ℝ) + α₃) ht'₃_ico hxy₃_orig with
            ⟨hi₃₁_fin, ht₃₁⟩ | ⟨hi₃₂_fin, ht₃₂⟩
          · left
            have hi₃₁_val : i₃.val = i₁.val := congrArg (fun z : Fin polys.length => z.val) hi₃₁_fin
            obtain ⟨hr₃₁, rfl⟩ := nat_add_ico_inj r'₃ r'₁ α₃ α₁ hα₃_ico hα₁_ico ht₃₁
            obtain ⟨rfl, hk₃₁_val⟩ := phiEdge_inj i₃ i₁ k₃ k₁ hch₃ hch₁ (Prod.ext hi₃₁_val hr₃₁)
            exact ⟨rfl, by rw [hs₃_eq, hs₁_eq, hk₃₁_val]⟩
          · right
            have hi₃₂_val : i₃.val = i₂.val := congrArg (fun z : Fin polys.length => z.val) hi₃₂_fin
            obtain ⟨hr₃₂, rfl⟩ := nat_add_ico_inj r'₃ r'₂ α₃ α₂ hα₃_ico hα₂_ico ht₃₂
            obtain ⟨rfl, hk₃₂_val⟩ := phiEdge_inj i₃ i₂ k₃ k₂ hch₃ hch₂ (Prod.ext hi₃₂_val hr₃₂)
            exact ⟨rfl, by rw [hs₃_eq, hs₂_eq, hk₃₂_val]⟩


theorem sliver_subtriangle_2d_geometry : ∀ (u w v : ℝ × ℝ) (K : ℕ) (τ_base M_slope : ℝ) (S_cross : Set ℝ)
      (t : ℕ → ℝ) (μ η : ℝ) (p : ℕ → ℝ × ℝ),
      3 ≤ K →
      det2D (w - u) (v - u) ≠ 0 →
      S_cross ⊆ Set.Ioo (0 : ℝ) 1 →
      p 0 = u →
      p K = v →
      t 0 = 0 →
      t K = 1 →
      0 < μ →
      0 < η →
      2 * η ≤ τ_base →
      2 * η * M_slope < μ / 4 →
      (∀ s ∈ S_cross, ∀ k ≤ K, μ ≤ |s - t k|) →
      (∀ k : ℕ, 1 ≤ k → k < K →
        p k ∈ triHull2D (u, w, v) ∧
        |baryCoordC u w v (p k) - t k| < min (1 / (80 * (K : ℝ))) (μ / 4) ∧
        |t k - (k : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (p k) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (p k) ∧
        baryCoordB u w v (p k) ∈ Set.Ioo (0 : ℝ) η) →
      (∀ j : ℕ, j + 1 < K →
        baryCoordB u w v (p j) / (1 - baryCoordC u w v (p j)) <
          baryCoordB u w v (p (j + 1)) / (1 - baryCoordC u w v (p (j + 1))) ∧
        baryCoordB u w v (p (j + 1)) / (1 - baryCoordC u w v (p (j + 1))) < η) →
      ∀ m : ℕ, m + 1 < K →
        let Δ := triHull2D (p m, p (m + 1), v)
        det2D (p (m + 1) - p m) (v - p m) ≠ 0 ∧
        Δ ⊆ sliverStrip2D u w v (2 * η) ∧
        sliverStrip2D u w v (2 * η) ⊆ sliverStrip2D u w v τ_base ∧
        (∀ r < m, p r ∉ Δ) ∧
        (∀ r < m, ∀ x ∈ segment ℝ (p r) (p (r + 1)), x ∈ Δ →
          r + 1 = m ∧ x = p m) ∧
        (∀ (E : Set (ℝ × ℝ)) (s_E κ_E : ℝ),
          s_E ∈ S_cross →
          |κ_E| ≤ M_slope →
          (∀ x ∈ E ∩ sliverStrip2D u w v τ_base,
            baryCoordC u w v x = s_E + κ_E * baryCoordB u w v x) →
          (∀ y ∈ Set.Icc (0 : ℝ) τ_base,
            u + y • (w - u) + (s_E + κ_E * y) • (v - u) ∈ E) →
          (E ∩ Δ).Nonempty →
          (E ∩ openSegment ℝ (p m) v).Nonempty ∧
          (E ∩ (openSegment ℝ (p m) (p (m + 1)) ∪ openSegment ℝ (p (m + 1)) v)).Nonempty) :=
by
  intro u w v K τ_base M_slope S_cross t μ η p
    hK hDet hS_sub hp0 _hpK ht0 htK hμ hη h2η_base h2η_slope
    hGap hInt hSlopeMono m hm1
  dsimp only
  set Δ := triHull2D (p m, p (m + 1), v)
  have hm_lt : m < K := Nat.lt_of_succ_lt hm1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)

  have lin_div_eq : ∀ (x y₁ a₁ y₂ a₂ d target : ℝ),
      d ≠ 0 → x * d + y₁ * a₁ + y₂ * a₂ = target * d →
      target = x + (y₁ / d) * a₁ + (y₂ / d) * a₂ := by
    intro x y₁ a₁ y₂ a₂ d target hd h
    apply mul_right_cancel₀ hd
    calc target * d
        = x * d + y₁ * a₁ + y₂ * a₂ := h.symm
      _ = x * d + (y₁ / d * d) * a₁ + (y₂ / d * d) * a₂ := by
          rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
      _ = (x + (y₁ / d) * a₁ + (y₂ / d) * a₂) * d := by ring

  have bary_decomp : ∀ q : ℝ × ℝ,
      q = u + baryCoordB u w v q • (w - u) + baryCoordC u w v q • (v - u) := by
    intro q
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hDet
    ext <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact lin_div_eq _ _ _ _ _ _ _ hdet' (by ring)

  have bary_affine : ∀ (q₁ q₂ : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 →
      baryCoordB u w v (t₁ • q₁ + t₂ • q₂) =
        t₁ * baryCoordB u w v q₁ + t₂ * baryCoordB u w v q₂ ∧
      baryCoordC u w v (t₁ • q₁ + t₂ • q₂) =
        t₁ * baryCoordC u w v q₁ + t₂ * baryCoordC u w v q₂ := by
    intro q₁ q₂ t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    constructor <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

  have hbB_u : baryCoordB u w v u = 0 := by
    have hnum : det2D (u - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hbC_u : baryCoordC u w v u = 0 := by
    have hnum : det2D (w - u) (u - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    unfold baryCoordC
    rw [hnum, zero_div]

  have hbB_w : baryCoordB u w v w = 1 := by
    unfold baryCoordB
    exact div_self hDet

  have hbB_v : baryCoordB u w v v = 0 := by
    have hnum : det2D (v - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hbC_v : baryCoordC u w v v = 1 := by
    unfold baryCoordC
    exact div_self hDet

  have hTri_nonnegB : ∀ q ∈ triHull2D (u, w, v), 0 ≤ baryCoordB u w v q := by
    have hConv : Convex ℝ {q : ℝ × ℝ | 0 ≤ baryCoordB u w v q} := by
      intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
      simp only [Set.mem_setOf_eq] at hq₁ hq₂ ⊢
      rw [(bary_affine q₁ q₂ t₁ t₂ ht).1]
      exact add_nonneg (mul_nonneg ht₁ hq₁) (mul_nonneg ht₂ hq₂)
    have hSub : triHull2D (u, w, v) ⊆ {q : ℝ × ℝ | 0 ≤ baryCoordB u w v q} := by
      unfold triHull2D
      apply convexHull_min _ hConv
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · simp [hbB_u]
      · simp [hbB_w]
      · simp [hbB_v]
    exact fun q hq => hSub hq

  have hp_props : ∀ r : ℕ, r < K →
      p r ∈ triHull2D (u, w, v) ∧
      0 ≤ baryCoordB u w v (p r) ∧
      baryCoordB u w v (p r) < η ∧
      0 < 1 - baryCoordC u w v (p r) ∧
      baryCoordB u w v (p r) / (1 - baryCoordC u w v (p r)) < η ∧
      |baryCoordC u w v (p r) - t r| < μ / 4 := by
    intro r hrK
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [hp0, ht0, hbB_u, hbC_u]
      refine ⟨subset_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)) (by simp),
        le_rfl, hη, by norm_num, ?_, ?_⟩
      · simpa using hη
      · rw [sub_zero, abs_zero]
        linarith
    · obtain ⟨h_tri, h_ct, _, _, h_a_lo, h_b_ioo⟩ := hInt r hr_pos hrK
      have h39_pos : (0 : ℝ) < 39 / (80 * (K : ℝ)) := by positivity
      have hb_pos : 0 < baryCoordB u w v (p r) := h_b_ioo.1
      have h1mC_pos : 0 < 1 - baryCoordC u w v (p r) := by
        dsimp only [baryCoordA] at h_a_lo
        linarith
      have h_slope_lt : baryCoordB u w v (p r) / (1 - baryCoordC u w v (p r)) < η := by
        have h_sub : r - 1 + 1 = r := by omega
        have h_sm := (hSlopeMono (r - 1) (by omega)).2
        rwa [h_sub] at h_sm
      exact ⟨h_tri, hb_pos.le, h_b_ioo.2, h1mC_pos, h_slope_lt,
        lt_of_lt_of_le h_ct (min_le_right _ _)⟩

  have hSlope_trans : ∀ k : ℕ, k < K → ∀ r < k,
      baryCoordB u w v (p r) / (1 - baryCoordC u w v (p r)) <
        baryCoordB u w v (p k) / (1 - baryCoordC u w v (p k)) := by
    intro k
    induction k with
    | zero =>
        intro _ r hr
        exact False.elim (Nat.not_lt_zero r hr)
    | succ k ih =>
        intro hk1 r hrk1
        have h_step := (hSlopeMono k hk1).1
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hrk1) with hrk | rfl
        · exact lt_trans (ih (Nat.lt_of_succ_lt hk1) r hrk) h_step
        · exact h_step

  have hStrip_mono : ∀ {τ₁ τ₂ : ℝ}, τ₁ ≤ τ₂ →
      sliverStrip2D u w v τ₁ ⊆ sliverStrip2D u w v τ₂ :=
    fun hle _ hq => ⟨hq.1, le_trans hq.2 hle⟩

  have hConv_strip : ∀ τ : ℝ, Convex ℝ (sliverStrip2D u w v τ) := by
    intro τ q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
    refine ⟨(convex_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ))) hq₁.1 hq₂.1 ht₁ ht₂ ht, ?_⟩
    rw [(bary_affine q₁ q₂ t₁ t₂ ht).1]
    calc t₁ * baryCoordB u w v q₁ + t₂ * baryCoordB u w v q₂
        ≤ t₁ * τ + t₂ * τ := add_le_add
          (mul_le_mul_of_nonneg_left hq₁.2 ht₁)
          (mul_le_mul_of_nonneg_left hq₂.2 ht₂)
      _ = (t₁ + t₂) * τ := by ring
      _ = τ := by rw [ht, one_mul]

  have hΔ_sub_η : Δ ⊆ sliverStrip2D u w v η := by
    dsimp only [Δ]
    unfold triHull2D
    apply convexHull_min _ (hConv_strip η)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | hzv
    · exact ⟨(hp_props m hm_lt).1, (hp_props m hm_lt).2.2.1.le⟩
    · exact ⟨(hp_props (m + 1) hm1).1, (hp_props (m + 1) hm1).2.2.1.le⟩
    · rw [hzv]
      exact ⟨subset_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)) (by simp),
        by rw [hbB_v]; exact hη.le⟩

  have hΔ_sub_2η : Δ ⊆ sliverStrip2D u w v (2 * η) :=
    Set.Subset.trans hΔ_sub_η (hStrip_mono (by linarith))

  have hStrip_2η_base : sliverStrip2D u w v (2 * η) ⊆ sliverStrip2D u w v τ_base :=
    hStrip_mono h2η_base

  set β_m := baryCoordB u w v (p m)
  set γ_m := baryCoordC u w v (p m)
  set β_m1 := baryCoordB u w v (p (m + 1))
  set γ_m1 := baryCoordC u w v (p (m + 1))
  have hpm_eq : p m = u + β_m • (w - u) + γ_m • (v - u) := bary_decomp (p m)
  have hpm1_eq : p (m + 1) = u + β_m1 • (w - u) + γ_m1 • (v - u) := bary_decomp (p (m + 1))

  let L_fn : ℝ × ℝ → ℝ := fun q =>
    (1 - γ_m) * baryCoordB u w v q - β_m * (1 - baryCoordC u w v q)

  have hL_affine : ∀ (q₁ q₂ : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 → L_fn (t₁ • q₁ + t₂ • q₂) = t₁ * L_fn q₁ + t₂ * L_fn q₂ := by
    intro q₁ q₂ t₁ t₂ ht
    obtain ⟨hB, hC⟩ := bary_affine q₁ q₂ t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    dsimp only [L_fn]
    rw [hB, hC, ht₂]
    ring

  have hL_pm : L_fn (p m) = 0 := by
    dsimp only [L_fn]
    ring

  have hL_v : L_fn v = 0 := by
    dsimp only [L_fn]
    rw [hbB_v, hbC_v]
    ring

  have hL_pm1_pos : 0 < L_fn (p (m + 1)) := by
    have h1m : 0 < 1 - γ_m := (hp_props m hm_lt).2.2.2.1
    have h1m1 : 0 < 1 - γ_m1 := (hp_props (m + 1) hm1).2.2.2.1
    have h_sl : β_m / (1 - γ_m) < β_m1 / (1 - γ_m1) := (hSlopeMono m hm1).1
    have h_mul := (div_lt_div_iff₀ h1m h1m1).mp h_sl
    dsimp only [L_fn]
    linarith

  have hDet_sub : det2D (p (m + 1) - p m) (v - p m) ≠ 0 := by
    have hL_pm1_eq : L_fn (p (m + 1)) = (1 - γ_m) * β_m1 - β_m * (1 - γ_m1) := rfl
    have hdet_eq : det2D (p (m + 1) - p m) (v - p m) =
        L_fn (p (m + 1)) * det2D (w - u) (v - u) := by
      rw [hL_pm1_eq, hpm1_eq, hpm_eq]
      dsimp only [det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (ne_of_gt hL_pm1_pos) hDet

  have hΔ_L_nonneg : ∀ q ∈ Δ, 0 ≤ L_fn q := by
    have hConvL : Convex ℝ {q : ℝ × ℝ | 0 ≤ L_fn q} := by
      intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
      simp only [Set.mem_setOf_eq] at hq₁ hq₂ ⊢
      rw [hL_affine q₁ q₂ t₁ t₂ ht]
      exact add_nonneg (mul_nonneg ht₁ hq₁) (mul_nonneg ht₂ hq₂)
    have hSub : Δ ⊆ {q : ℝ × ℝ | 0 ≤ L_fn q} := by
      dsimp only [Δ]
      unfold triHull2D
      apply convexHull_min _ hConvL
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · simp [hL_pm]
      · exact hL_pm1_pos.le
      · simp [hL_v]
    exact fun q hq => hSub hq

  have hL_pr_neg : ∀ r < m, L_fn (p r) < 0 := by
    intro r hrm
    have hrK : r < K := Nat.lt_trans hrm hm_lt
    have h1r : 0 < 1 - baryCoordC u w v (p r) := (hp_props r hrK).2.2.2.1
    have h1m : 0 < 1 - γ_m := (hp_props m hm_lt).2.2.2.1
    have h_sl : baryCoordB u w v (p r) / (1 - baryCoordC u w v (p r)) <
        β_m / (1 - γ_m) := hSlope_trans m hm_lt r hrm
    have h_mul := (div_lt_div_iff₀ h1r h1m).mp h_sl
    dsimp only [L_fn]
    linarith

  have hPrev_vert_avoid : ∀ r < m, p r ∉ Δ := by
    intro r hrm hmem
    have h_ge := hΔ_L_nonneg (p r) hmem
    have h_lt := hL_pr_neg r hrm
    linarith

  have hPrev_seg_touch : ∀ r < m, ∀ x ∈ segment ℝ (p r) (p (r + 1)), x ∈ Δ →
      r + 1 = m ∧ x = p m := by
    intro r hrm x hx_seg hx_Δ
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    dsimp only at hθ_eq
    have hLx_nonneg : 0 ≤ L_fn x := hΔ_L_nonneg x hx_Δ
    have hLx_eq : L_fn x = (1 - θ) * L_fn (p r) + θ * L_fn (p (r + 1)) := by
      rw [← hθ_eq]
      exact hL_affine (p r) (p (r + 1)) (1 - θ) θ (by ring)
    have hL_r : L_fn (p r) < 0 := hL_pr_neg r hrm
    by_cases hr1_lt : r + 1 < m
    · exfalso
      have hL_r1 : L_fn (p (r + 1)) < 0 := hL_pr_neg (r + 1) hr1_lt
      have h1 : 0 ≤ (1 - θ) * (-L_fn (p r)) := mul_nonneg (by linarith) (by linarith)
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at hLx_eq
        linarith
      · have h2_pos : 0 < θ * (-L_fn (p (r + 1))) := mul_pos hθ_pos (by linarith)
        have h_id : (1 - θ) * (-L_fn (p r)) + θ * (-L_fn (p (r + 1))) =
            -((1 - θ) * L_fn (p r) + θ * L_fn (p (r + 1))) := by ring
        linarith
    · have hr1_eq : r + 1 = m := by omega
      refine ⟨hr1_eq, ?_⟩
      rw [hr1_eq, hL_pm, mul_zero, add_zero] at hLx_eq
      have hθ_one : θ = 1 := by
        by_contra hne
        have h1θ_pos : 0 < 1 - θ := by linarith [lt_of_le_of_ne hθ1 hne]
        have h_pos : 0 < (1 - θ) * (-L_fn (p r)) := mul_pos h1θ_pos (by linarith)
        have h_id : (1 - θ) * (-L_fn (p r)) = -((1 - θ) * L_fn (p r)) := by ring
        linarith
      rw [← hθ_eq, hr1_eq, hθ_one]
      simp

  refine ⟨hDet_sub, hΔ_sub_2η, hStrip_2η_base, hPrev_vert_avoid, hPrev_seg_touch, ?_⟩
  intro E s_E κ_E hsE hκ hE_eq hE_param hE_hit

  have hM_nonneg : 0 ≤ M_slope := le_trans (abs_nonneg κ_E) hκ

  have h_drift : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * η → |κ_E * y| < μ / 4 := by
    intro y hy0 hy2η
    calc |κ_E * y|
        = |κ_E| * y := by rw [abs_mul, abs_of_nonneg hy0]
      _ ≤ M_slope * y := mul_le_mul_of_nonneg_right hκ hy0
      _ ≤ M_slope * (2 * η) := mul_le_mul_of_nonneg_left hy2η hM_nonneg
      _ = 2 * η * M_slope := by ring
      _ < μ / 4 := h2η_slope

  obtain ⟨hsE_pos, hsE_lt1⟩ := hS_sub hsE
  have hsE_lo : μ ≤ s_E := by
    have h0 := hGap s_E hsE 0 (Nat.zero_le K)
    rw [ht0, sub_zero, abs_of_pos hsE_pos] at h0
    exact h0
  have hsE_hi : s_E ≤ 1 - μ := by
    have hK_gap := hGap s_E hsE K le_rfl
    rw [htK, abs_of_neg (by linarith)] at hK_gap
    linarith

  have hγ_m_le_m1 : γ_m ≤ γ_m1 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hγ0 : γ_m = 0 := by
        dsimp only [γ_m]
        rw [hm0, hp0, hbC_u]
      have hγ1_lo : 39 / (80 * (K : ℝ)) ≤ γ_m1 := by
        dsimp only [γ_m1]
        rw [hm0]
        exact (hInt 1 le_rfl (by omega)).2.2.2.1
      have h39_pos : (0 : ℝ) < 39 / (80 * (K : ℝ)) := by positivity
      linarith
    · have h1_ct : |γ_m - t m| < 1 / (80 * (K : ℝ)) :=
        lt_of_lt_of_le (hInt m hm_pos hm_lt).2.1 (min_le_left _ _)
      have h1_tk : |t m - (m : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) :=
        (hInt m hm_pos hm_lt).2.2.1
      have h2_ct : |γ_m1 - t (m + 1)| < 1 / (80 * (K : ℝ)) :=
        lt_of_lt_of_le (hInt (m + 1) (by omega) hm1).2.1 (min_le_left _ _)
      have h2_tk : |t (m + 1) - ((m + 1 : ℕ) : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) :=
        (hInt (m + 1) (by omega) hm1).2.2.1
      have h80K_pos : (0 : ℝ) < 1 / (80 * (K : ℝ)) := by positivity
      have h_step : ((m + 1 : ℕ) : ℝ) / (K : ℝ) - (m : ℝ) / (K : ℝ) =
          80 * (1 / (80 * (K : ℝ))) := by
        have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
        push_cast
        field_simp [hK_ne]
        ring
      linarith [(abs_lt.mp h1_ct).2, (abs_lt.mp h1_tk).2,
                (abs_lt.mp h2_ct).1, (abs_lt.mp h2_tk).1]

  have hΔ_C_ge : ∀ q ∈ Δ, γ_m ≤ baryCoordC u w v q := by
    have hConvC : Convex ℝ {q : ℝ × ℝ | γ_m ≤ baryCoordC u w v q} := by
      intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
      simp only [Set.mem_setOf_eq] at hq₁ hq₂ ⊢
      rw [(bary_affine q₁ q₂ t₁ t₂ ht).2]
      calc γ_m = (t₁ + t₂) * γ_m := by rw [ht, one_mul]
        _ = t₁ * γ_m + t₂ * γ_m := by ring
        _ ≤ t₁ * baryCoordC u w v q₁ + t₂ * baryCoordC u w v q₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hq₁ ht₁)
            (mul_le_mul_of_nonneg_left hq₂ ht₂)
    have hSub : Δ ⊆ {q : ℝ × ℝ | γ_m ≤ baryCoordC u w v q} := by
      dsimp only [Δ]
      unfold triHull2D
      apply convexHull_min _ hConvC
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | hzv
      · simp only [Set.mem_setOf_eq]; exact le_rfl
      · simp only [Set.mem_setOf_eq]; exact hγ_m_le_m1
      · rw [hzv]
        simp only [Set.mem_setOf_eq, hbC_v]
        have h1m : 0 < 1 - γ_m := (hp_props m hm_lt).2.2.2.1
        linarith
    exact fun q hq => hSub hq

  rcases hE_hit with ⟨x₀, hx₀E, hx₀Δ⟩
  have hx₀_strip_η : x₀ ∈ sliverStrip2D u w v η := hΔ_sub_η hx₀Δ
  have hx₀_B_nonneg : 0 ≤ baryCoordB u w v x₀ := hTri_nonnegB x₀ hx₀_strip_η.1
  have hx₀_B_le_η : baryCoordB u w v x₀ ≤ η := hx₀_strip_η.2
  have hx₀_strip_base : x₀ ∈ sliverStrip2D u w v τ_base :=
    ⟨hx₀_strip_η.1, le_trans hx₀_B_le_η (by linarith)⟩
  have hx₀_C_eq : baryCoordC u w v x₀ = s_E + κ_E * baryCoordB u w v x₀ :=
    hE_eq x₀ ⟨hx₀E, hx₀_strip_base⟩
  have hx₀_drift :=
    (abs_lt.mp (h_drift (baryCoordB u w v x₀) hx₀_B_nonneg (by linarith))).2
  have hx₀_C_ge : γ_m ≤ baryCoordC u w v x₀ := hΔ_C_ge x₀ hx₀Δ
  have hγ_m_lo := (abs_lt.mp (hp_props m hm_lt).2.2.2.2.2).1
  have hsE_gt_near : t m - μ / 2 < s_E := by linarith
  have hm_gap : μ ≤ |s_E - t m| := hGap s_E hsE m (by omega)
  have hsE_ge_tm : t m + μ ≤ s_E := by
    by_cases hlt : s_E < t m
    · rw [abs_of_neg (by linarith)] at hm_gap
      linarith
    · rw [abs_of_nonneg (by linarith)] at hm_gap
      linarith

  have ray_hit : ∀ r : ℕ, r < K → t r + μ ≤ s_E →
      (E ∩ openSegment ℝ (p r) v).Nonempty := by
    intro r hrK hr_gap
    set β := baryCoordB u w v (p r)
    set γ := baryCoordC u w v (p r)
    have hp_r_dec : p r = u + β • (w - u) + γ • (v - u) := bary_decomp (p r)
    obtain ⟨_, hβ0, _, h1γ, hσ_lt, hγ_approx⟩ := hp_props r hrK
    set σ := β / (1 - γ)
    have hσ0 : 0 ≤ σ := div_nonneg hβ0 h1γ.le
    have hσκ_abs : |σ * κ_E| < 1 / 16 := by
      have h1 : |σ * κ_E| = σ * |κ_E| := by
        rw [abs_mul, abs_of_nonneg hσ0]
      have h2 : σ * |κ_E| ≤ σ * M_slope :=
        mul_le_mul_of_nonneg_left hκ hσ0
      have h3 : σ * M_slope ≤ η * M_slope :=
        mul_le_mul_of_nonneg_right hσ_lt.le hM_nonneg
      have h4 : 2 * (η * M_slope) = 2 * η * M_slope := by ring
      linarith
    set D := 1 + σ * κ_E
    have hD_gt_half : 1 / 2 < D := by
      have h_lo := (abs_lt.mp hσκ_abs).1
      dsimp only [D]
      linarith
    have hD_pos : 0 < D := by linarith
    set y_star := σ * (1 - s_E) / D
    have h1s_pos : 0 < 1 - s_E := by linarith
    have hy_nonneg : 0 ≤ y_star :=
      div_nonneg (mul_nonneg hσ0 h1s_pos.le) hD_pos.le
    have hy_lt_2η : y_star < 2 * η := by
      dsimp only [y_star]
      rw [div_lt_iff₀ hD_pos]
      have h_num : σ * (1 - s_E) ≤ σ := by
        have h_sub : σ - σ * (1 - s_E) = σ * s_E := by ring
        have h_prod : 0 ≤ σ * s_E := mul_nonneg hσ0 (by linarith)
        linarith
      have h_den : η < 2 * η * D := by
        have h_pos_diff : 0 < (2 * η) * (D - 1 / 2) :=
          mul_pos (by linarith) (by linarith)
        linarith [show (2 * η) * (D - 1 / 2) = 2 * η * D - η by ring]
      linarith
    set c_star := s_E + κ_E * y_star
    set θ_star := (c_star - γ) / (1 - γ)
    have h_ky := abs_lt.mp (h_drift y_star hy_nonneg hy_lt_2η.le)
    have hγ_lt := (abs_lt.mp hγ_approx).2
    have hc_gt_γ : 0 < c_star - γ := by
      dsimp only [c_star]
      linarith
    have hc_lt1 : c_star - γ < 1 - γ := by
      dsimp only [c_star]
      linarith
    have hθ_pos : 0 < θ_star := div_pos hc_gt_γ h1γ
    have hθ_lt1 : θ_star < 1 := (div_lt_one h1γ).mpr hc_lt1
    set q_star := u + y_star • (w - u) + c_star • (v - u)
    have hq_E : q_star ∈ E :=
      hE_param y_star ⟨hy_nonneg, le_trans hy_lt_2η.le h2η_base⟩
    have hθ_mul : θ_star * (1 - γ) = c_star - γ :=
      div_mul_cancel₀ (c_star - γ) h1γ.ne'
    have hy_mul : y_star * D = σ * (1 - s_E) :=
      div_mul_cancel₀ (σ * (1 - s_E)) hD_pos.ne'
    have hσ_mul : σ * (1 - γ) = β :=
      div_mul_cancel₀ β h1γ.ne'
    have hc_coeff : (1 - θ_star) * γ + θ_star = c_star := by
      calc (1 - θ_star) * γ + θ_star
          = γ + θ_star * (1 - γ) := by ring
        _ = γ + (c_star - γ) := by rw [hθ_mul]
        _ = c_star := by ring
    have hy_c : y_star = σ * (1 - c_star) := by
      calc y_star
          = y_star * D - y_star * (σ * κ_E) := by dsimp only [D]; ring
        _ = σ * (1 - s_E) - y_star * (σ * κ_E) := by rw [hy_mul]
        _ = σ * (1 - c_star) := by dsimp only [c_star]; ring
    have h1c : 1 - c_star = (1 - θ_star) * (1 - γ) := by
      calc 1 - c_star
          = (1 - γ) - (c_star - γ) := by ring
        _ = (1 - γ) - θ_star * (1 - γ) := by rw [← hθ_mul]
        _ = (1 - θ_star) * (1 - γ) := by ring
    have hy_coeff : (1 - θ_star) * β = y_star := by
      calc (1 - θ_star) * β
          = (1 - θ_star) * (σ * (1 - γ)) := by rw [← hσ_mul]
        _ = σ * ((1 - θ_star) * (1 - γ)) := by ring
        _ = σ * (1 - c_star) := by rw [← h1c]
        _ = y_star := hy_c.symm
    have hq_open : q_star ∈ openSegment ℝ (p r) v := by
      rw [openSegment_eq_image]
      refine ⟨θ_star, ⟨hθ_pos, hθ_lt1⟩, ?_⟩
      dsimp only
      rw [hp_r_dec]
      dsimp only [q_star]
      rw [← hy_coeff, ← hc_coeff]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    exact ⟨q_star, hq_E, hq_open⟩

  refine ⟨ray_hit m hm_lt hsE_ge_tm, ?_⟩
  have hm1_gap : μ ≤ |s_E - t (m + 1)| := hGap s_E hsE (m + 1) (by omega)
  by_cases hlt1 : t (m + 1) ≤ s_E
  · rw [abs_of_nonneg (by linarith)] at hm1_gap
    obtain ⟨q, hqE, hq_open⟩ := ray_hit (m + 1) hm1 (by linarith)
    exact ⟨q, hqE, Or.inr hq_open⟩
  · rw [abs_of_neg (by linarith)] at hm1_gap
    have hsE_le_tm1 : s_E ≤ t (m + 1) - μ := by linarith
    have hβ_m1_pos : 0 < β_m1 :=
      (hInt (m + 1) (by omega) hm1).2.2.2.2.2.1
    have hβ_m0 : 0 ≤ β_m := (hp_props m hm_lt).2.1
    have hβ_m_lt : β_m < η := (hp_props m hm_lt).2.2.1
    have hβ_m1_lt : β_m1 < η := (hp_props (m + 1) hm1).2.2.1
    have hγ_m_approx : |γ_m - t m| < μ / 4 := (hp_props m hm_lt).2.2.2.2.2
    have hγ_m1_approx : |γ_m1 - t (m + 1)| < μ / 4 :=
      (hp_props (m + 1) hm1).2.2.2.2.2
    have h_between : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * η →
        γ_m < s_E + κ_E * y ∧ s_E + κ_E * y < γ_m1 := by
      intro y hy0 hy2η
      have h_ky := abs_lt.mp (h_drift y hy0 hy2η)
      have h_a := (abs_lt.mp hγ_m_approx).2
      have h_b := (abs_lt.mp hγ_m1_approx).1
      exact ⟨by linarith, by linarith⟩
    have hΔγ : 0 < γ_m1 - γ_m := by
      obtain ⟨h1, h2⟩ := h_between 0 le_rfl (by linarith)
      linarith
    let θ_fn : ℝ → ℝ := fun y => (s_E + κ_E * y - γ_m) / (γ_m1 - γ_m)
    have hθ_fn_ioo : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * η → θ_fn y ∈ Set.Ioo (0 : ℝ) 1 := by
      intro y hy0 hy2η
      obtain ⟨h1, h2⟩ := h_between y hy0 hy2η
      exact ⟨div_pos (by linarith) hΔγ, (div_lt_one hΔγ).mpr (by linarith)⟩
    let h_fn : ℝ → ℝ := fun y => y - ((1 - θ_fn y) * β_m + θ_fn y * β_m1)
    have hh0_neg : h_fn 0 < 0 := by
      obtain ⟨hθ0_pos, hθ0_lt1⟩ := hθ_fn_ioo 0 le_rfl (by linarith)
      have h1 : 0 ≤ (1 - θ_fn 0) * β_m := mul_nonneg (by linarith) hβ_m0
      have h2 : 0 < θ_fn 0 * β_m1 := mul_pos hθ0_pos hβ_m1_pos
      dsimp only [h_fn]
      linarith
    have hh2η_pos : 0 < h_fn (2 * η) := by
      obtain ⟨hθ1_pos, hθ1_lt1⟩ := hθ_fn_ioo (2 * η) (by linarith) le_rfl
      have h1 : 0 < (1 - θ_fn (2 * η)) * (η - β_m) :=
        mul_pos (by linarith) (by linarith)
      have h2 : 0 < θ_fn (2 * η) * (η - β_m1) :=
        mul_pos hθ1_pos (by linarith)
      have h_sum : (1 - θ_fn (2 * η)) * (η - β_m) + θ_fn (2 * η) * (η - β_m1) =
          η - ((1 - θ_fn (2 * η)) * β_m + θ_fn (2 * η) * β_m1) := by ring
      dsimp only [h_fn]
      linarith
    have hh_diff_pos : 0 < h_fn (2 * η) - h_fn 0 := by linarith
    set lam := (-h_fn 0) / (h_fn (2 * η) - h_fn 0)
    have hlam_pos : 0 < lam := div_pos (by linarith) hh_diff_pos
    have hlam_lt1 : lam < 1 := (div_lt_one hh_diff_pos).mpr (by linarith)
    set y_sharp := lam * (2 * η)
    have hy_sharp_pos : 0 < y_sharp := mul_pos hlam_pos (by linarith)
    have hy_sharp_lt : y_sharp < 2 * η := by
      have h_pos : 0 < (1 - lam) * (2 * η) := mul_pos (by linarith) (by linarith)
      dsimp only [y_sharp]
      linarith [show (1 - lam) * (2 * η) = 2 * η - lam * (2 * η) by ring]
    have hh_aff : h_fn y_sharp = h_fn 0 + lam * (h_fn (2 * η) - h_fn 0) := by
      dsimp only [y_sharp, h_fn, θ_fn]
      ring
    have hh_zero : h_fn y_sharp = 0 := by
      rw [hh_aff]
      dsimp only [lam]
      rw [div_mul_cancel₀ (-h_fn 0) hh_diff_pos.ne']
      ring
    set θ_sharp := θ_fn y_sharp
    have hθ_sharp_ioo : θ_sharp ∈ Set.Ioo (0 : ℝ) 1 :=
      hθ_fn_ioo y_sharp hy_sharp_pos.le hy_sharp_lt.le
    have hy_sharp_coeff : (1 - θ_sharp) * β_m + θ_sharp * β_m1 = y_sharp := by
      dsimp only [h_fn] at hh_zero
      dsimp only [θ_sharp]
      linarith
    have hθ_sharp_mul : θ_sharp * (γ_m1 - γ_m) = s_E + κ_E * y_sharp - γ_m :=
      div_mul_cancel₀ (s_E + κ_E * y_sharp - γ_m) hΔγ.ne'
    have hc_sharp_coeff : (1 - θ_sharp) * γ_m + θ_sharp * γ_m1 = s_E + κ_E * y_sharp := by
      calc (1 - θ_sharp) * γ_m + θ_sharp * γ_m1
          = γ_m + θ_sharp * (γ_m1 - γ_m) := by ring
        _ = γ_m + (s_E + κ_E * y_sharp - γ_m) := by rw [hθ_sharp_mul]
        _ = s_E + κ_E * y_sharp := by ring
    set q_sharp := u + y_sharp • (w - u) + (s_E + κ_E * y_sharp) • (v - u)
    have hq_sharp_E : q_sharp ∈ E :=
      hE_param y_sharp ⟨hy_sharp_pos.le, le_trans hy_sharp_lt.le h2η_base⟩
    have hq_sharp_open : q_sharp ∈ openSegment ℝ (p m) (p (m + 1)) := by
      rw [openSegment_eq_image]
      refine ⟨θ_sharp, hθ_sharp_ioo, ?_⟩
      dsimp only
      rw [hpm_eq, hpm1_eq]
      dsimp only [q_sharp]
      rw [← hc_sharp_coeff, ← hy_sharp_coeff]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    exact ⟨q_sharp, hq_sharp_E, Or.inl hq_sharp_open⟩

