import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part05
import Submission.ConwayDiagram.SharedPL.Part06
import Submission.ConwayDiagram.SharedPL.Part43

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem comb_man3_stellar_rim_band_subdivision : ∀ (M O_B : Set R3) (V : CombMan3) (tris_bdry : List (Finset (Fin V.n)))
      (Z₀ : Finset (Fin V.n)),
      IsValidCombMan3 M V →
      (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) →
      IsClosedCombSurf2 V.n tris_bdry →
      HasTrivialSurf2ZMod2H1 V.n tris_bdry →
      Z₀.Nonempty →
      Z₀ ⊆ surf2Verts V.n tris_bdry →
      (∀ f_b : Finset (Fin V.n), V.isBdryFace f_b → (f_b ∩ Z₀).Nonempty →
        f_b ∈ V.oldBdry ∧ V.geomMap '' (simplexCarrier V.n f_b) ⊆ O_B) →
      ∃ (K : CombMan3) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb : Fin V.n → Fin K.n) (midVerts : Finset (Fin K.n))
        (tris_K : List (Finset (Fin K.n))),
        Function.Injective emb ∧
        IsValidCombMan3 M K ∧
        IsSubmanifoldInclusion K V ι_K ∧
        (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
        (∀ f : Finset (Fin K.n), f ∈ tris_K ↔ K.isBdryFace f) ∧
        IsClosedCombSurf2 K.n tris_K ∧
        HasTrivialSurf2ZMod2H1 K.n tris_K ∧
        Disjoint (Z₀.image emb) midVerts ∧
        (∀ f ∈ tris_K, ¬ (f ⊆ Z₀.image emb)) ∧
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_K ∈ tris_K, s.image emb ⊆ f_K) ∧
        (∀ f ∈ tris_K, ∀ a ∈ f, ∀ u ∈ f,
          a ∈ Z₀.image emb → u ∉ Z₀.image emb → u ∈ midVerts) ∧
        (∀ m ∈ midVerts,
          (∃ a ∈ Z₀.image emb, ∃ f ∈ tris_K, a ∈ f ∧ m ∈ f) ∧
          (let tris_Dcomp := tris_K.filter (fun f => decide (Disjoint f (Z₀.image emb)))
           m ∈ surf2Verts K.n tris_Dcomp ∧
           let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
           let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
           IsSimpleGraphConn lkVerts lkEdges ∧
           (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
           ∀ u ∈ lkVerts,
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
          (f_b ∩ (Z₀.image emb ∪ midVerts)).Nonempty →
          f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) :=
by
  intro M O_B V tris_bdry Z₀ hValid_V hMem_V hSurf_V hTriv_V _hZ0_ne _hZ0_sub hZ_oldB
  have hIncRefl : IsSubmanifoldInclusion V V LinearMap.id := by
    refine ⟨Set.mapsTo_id _, Set.injOn_id _, fun _ => rfl, ?_, fun _ _ hw => hw,
      fun _ hw hnew => ⟨hw, hnew⟩⟩
    intro t ht
    exact ⟨t, ht, by simp⟩
  have hIncTrans : ∀ {K₃ K₂ K₁ : CombMan3}
      {ι₂₃ : (Fin K₃.n → ℝ) →ₗ[ℝ] (Fin K₂.n → ℝ)}
      {ι₁₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)},
      IsSubmanifoldInclusion K₃ K₂ ι₂₃ →
      IsSubmanifoldInclusion K₂ K₁ ι₁₂ →
      IsSubmanifoldInclusion K₃ K₁ (ι₁₂.comp ι₂₃) := by
    rintro K₃ K₂ K₁ ι₂₃ ι₁₂
      ⟨hMaps₂₃, hInj₂₃, hGeom₂₃, hSimp₂₃, hBdry₂₃, hOld₂₃⟩
      ⟨hMaps₁₂, hInj₁₂, hGeom₁₂, hSimp₁₂, hBdry₁₂, hOld₁₂⟩
    refine ⟨hMaps₁₂.comp hMaps₂₃, hInj₁₂.comp hInj₂₃ hMaps₂₃, ?_, ?_, ?_, ?_⟩
    · intro w
      change K₁.geomMap (ι₁₂ (ι₂₃ w)) = K₃.geomMap w
      rw [hGeom₁₂ (ι₂₃ w), hGeom₂₃ w]
    · intro t₃ ht₃
      obtain ⟨t₂, ht₂, hSub₂⟩ := hSimp₂₃ t₃ ht₃
      obtain ⟨t₁, ht₁, hSub₁⟩ := hSimp₁₂ t₂ ht₂
      refine ⟨t₁, ht₁, ?_⟩
      rintro x ⟨w, hw, rfl⟩
      exact hSub₁ (Set.mem_image_of_mem _ (hSub₂ (Set.mem_image_of_mem _ hw)))
    · intro w hw hBdry₁
      exact hBdry₂₃ w hw (hBdry₁₂ (ι₂₃ w) (hMaps₂₃ hw) hBdry₁)
    · intro w hw hNotNew₃
      have h₂ := hOld₂₃ w hw hNotNew₃
      exact hOld₁₂ (ι₂₃ w) h₂.1 h₂.2
  have hStepSubdiv : ∀ (W : CombMan3) (tris_W : List (Finset (Fin W.n))) (σ : Finset (Fin W.n)),
      IsValidCombMan3 M W →
      (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
      IsClosedCombSurf2 W.n tris_W →
      HasTrivialSurf2ZMod2H1 W.n tris_W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ ∈ tris_W, σ ⊆ f₀) →
      let W' := rimSubdivMan W σ
      let ι := rimSubdivIncl W.n σ
      let tris_W' := rimSubdivTris W.n tris_W σ
      IsValidCombMan3 M W' ∧
      IsSubmanifoldInclusion W' W ι ∧
      (∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
      (∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f') ∧
      IsClosedCombSurf2 W'.n tris_W' ∧
      HasTrivialSurf2ZMod2H1 W'.n tris_W' ∧
      (∀ f' ∈ tris_W',
        (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
          W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f)) ∨
        (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
          W'.geomMap '' (simplexCarrier W'.n f') ⊆ W.geomMap '' (simplexCarrier W.n f))) := by
    intro W tris_W σ hValid hMem hSurf hTriv hCard hInTri
    rcases hInTri with ⟨f₀, hf₀_mem, hσ_f₀⟩
    have hf₀_bdry : W.isBdryFace f₀ := (hMem f₀).mp hf₀_mem
    obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC9, hC10, hC11, hInc, hSingle, hMem', hParent⟩ :=
      rim_subdiv_geom_bdry_and_inclusion M W tris_W σ hValid hMem hCard ⟨f₀, hf₀_mem, hσ_f₀⟩
    have hC7 := rim_subdiv_preserves_3d_edge_links M W σ hValid hCard ⟨f₀, hf₀_bdry, hσ_f₀⟩
    have hC8 := rim_subdiv_preserves_3d_vertex_links M W σ hValid hCard ⟨f₀, hf₀_bdry, hσ_f₀⟩
    obtain ⟨hSurf', hTriv'⟩ :=
      rim_subdiv_surf2_closed_and_f2_h1 W.n tris_W σ hSurf hTriv hCard ⟨f₀, hf₀_mem, hσ_f₀⟩
    exact ⟨⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11⟩,
      hInc, hSingle, hMem', hSurf', hTriv', hParent⟩
  have hPhase1 : ∀ c₁ : ℕ,
      ∀ (W : CombMan3) (ι_W : (Fin W.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb_W : Fin V.n → Fin W.n) (tris_W : List (Finset (Fin W.n))),
        (tris_W.filter (fun f => decide (f ⊆ Z₀.image emb_W))).length = c₁ →
        Function.Injective emb_W →
        IsValidCombMan3 M W →
        IsSubmanifoldInclusion W V ι_W →
        (∀ v : Fin V.n, ι_W (Pi.single (emb_W v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
        (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
        IsClosedCombSurf2 W.n tris_W →
        HasTrivialSurf2ZMod2H1 W.n tris_W →
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_W ∈ tris_W, s.image emb_W ⊆ f_W) →
        (∀ f_b : Finset (Fin W.n), W.isBdryFace f_b →
          (f_b ∩ Z₀.image emb_W).Nonempty →
          f_b ∈ W.oldBdry ∧ W.geomMap '' (simplexCarrier W.n f_b) ⊆ O_B) →
        ∃ (V₁ : CombMan3) (ι₁ : (Fin V₁.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
          (emb₁ : Fin V.n → Fin V₁.n) (tris₁ : List (Finset (Fin V₁.n))),
          Function.Injective emb₁ ∧
          IsValidCombMan3 M V₁ ∧
          IsSubmanifoldInclusion V₁ V ι₁ ∧
          (∀ v : Fin V.n, ι₁ (Pi.single (emb₁ v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
          (∀ f : Finset (Fin V₁.n), f ∈ tris₁ ↔ V₁.isBdryFace f) ∧
          IsClosedCombSurf2 V₁.n tris₁ ∧
          HasTrivialSurf2ZMod2H1 V₁.n tris₁ ∧
          (∀ f ∈ tris₁, ¬ (f ⊆ Z₀.image emb₁)) ∧
          (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
            ∃ f₁ ∈ tris₁, s.image emb₁ ⊆ f₁) ∧
          (∀ f_b : Finset (Fin V₁.n), V₁.isBdryFace f_b →
            (f_b ∩ Z₀.image emb₁).Nonempty →
            f_b ∈ V₁.oldBdry ∧ V₁.geomMap '' (simplexCarrier V₁.n f_b) ⊆ O_B) := by
    intro c₁
    refine Nat.strongRecOn c₁ ?_
    intro c₁ ih W ι_W emb_W tris_W hc₁ hEmb hValid hInc hSingle hMem hSurf hTriv hPresS hOldB
    let Z_W : Finset (Fin W.n) := Z₀.image emb_W
    cases hBad : tris_W.filter (fun f => decide (f ⊆ Z_W)) with
    | nil =>
      refine ⟨W, ι_W, emb_W, tris_W, hEmb, hValid, hInc, hSingle, hMem, hSurf, hTriv, ?_, hPresS, hOldB⟩
      intro f hf_mem hf_sub
      have hf_in : f ∈ tris_W.filter (fun g => decide (g ⊆ Z_W)) :=
        List.mem_filter.mpr ⟨hf_mem, decide_eq_true hf_sub⟩
      rw [hBad] at hf_in
      nomatch hf_in
    | cons f₀ rest =>
      have hf₀_filt : f₀ ∈ tris_W.filter (fun f => decide (f ⊆ Z_W)) := by
        rw [hBad]; exact List.mem_cons_self
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hf₀_sub_dec⟩
      have hf₀_sub : f₀ ⊆ Z_W := of_decide_eq_true hf₀_sub_dec
      have hf₀_card : f₀.card = 3 := hSurf.2.2.1 f₀ hf₀_mem
      obtain ⟨hValid', hInc_step, hSingle_step, hMem', hSurf', hTriv', hParent⟩ :=
        hStepSubdiv W tris_W f₀ hValid hMem hSurf hTriv (Or.inr hf₀_card)
          ⟨f₀, hf₀_mem, Finset.Subset.rfl⟩
      let W' := rimSubdivMan W f₀
      let ι_W' : (Fin W'.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ) := ι_W.comp (rimSubdivIncl W.n f₀)
      let emb_W' : Fin V.n → Fin W'.n := Fin.castSucc ∘ emb_W
      let tris_W' := rimSubdivTris W.n tris_W f₀
      have hZW_img : Z₀.image emb_W' = Z_W.image Fin.castSucc := by
        dsimp only [Z_W, emb_W']
        exact Finset.image_image.symm
      have hSub_cast : ∀ f : Finset (Fin W.n),
          decide (f.image Fin.castSucc ⊆ Z_W.image Fin.castSucc) = decide (f ⊆ Z_W) := by
        intro f
        refine decide_eq_decide.mpr ⟨?_, Finset.image_subset_image⟩
        intro h x hx
        have hx' : Fin.castSucc x ∈ Z_W.image Fin.castSucc := h (Finset.mem_image_of_mem _ hx)
        rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
        exact (Fin.castSucc_injective W.n hyx) ▸ hy
      have hNotSub_subst : ∀ (f : Finset (Fin W.n)) (c : Fin W.n), c ∈ f →
          decide (f.image (rimSubst W.n c) ⊆ Z_W.image Fin.castSucc) = false := by
        intro f c hc
        refine decide_eq_false ?_
        intro hsub
        have hlast_f : Fin.last W.n ∈ f.image (rimSubst W.n c) := by
          refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
          simp [rimSubst]
        rcases Finset.mem_image.mp (hsub hlast_f) with ⟨y, _, hy⟩
        exact Fin.castSucc_ne_last y hy
      have hFilt_notMem : ∀ L : List (Finset (Fin W.n)),
          f₀ ∉ L → (∀ f ∈ L, f.card = 3) →
          ((rimSubdivTris W.n L f₀).filter (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))).length =
            (L.filter (fun f => decide (f ⊆ Z_W))).length := by
        intro L
        induction L with
        | nil => intros; rfl
        | cons g gs ihL =>
          intro hnot hcards
          have hne_gf : g ≠ f₀ := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot_gs : f₀ ∉ gs := fun h => hnot (List.mem_cons_of_mem _ h)
          have hg_card : g.card = 3 := hcards g List.mem_cons_self
          have hnot_sub : ¬ (f₀ ⊆ g) := by
            intro hsub
            exact hne_gf (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hrec := ihL hnot_gs (fun f hf => hcards f (List.mem_cons_of_mem _ hf))
          simp only [rimSubdivTris, List.flatMap_cons, hnot_sub, ↓reduceIte,
            List.singleton_append, List.filter_cons, hSub_cast]
          cases decide (g ⊆ Z_W) <;> simp [rimSubdivTris] at hrec ⊢ <;> exact hrec
      have hFilt_mem : ∀ L : List (Finset (Fin W.n)),
          L.Nodup → (∀ f ∈ L, f.card = 3) → f₀ ∈ L →
          ((rimSubdivTris W.n L f₀).filter (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))).length + 1 =
            (L.filter (fun f => decide (f ⊆ Z_W))).length := by
        intro L
        induction L with
        | nil => intro _ _ hf; nomatch hf
        | cons g gs ihL =>
          intro hnodup hcards hf_in
          rcases List.nodup_cons.mp hnodup with ⟨hg_not_gs, hgs_nodup⟩
          by_cases hge : g = f₀
          · subst hge
            have hSub_self : g ⊆ g := Finset.Subset.rfl
            have hHeadEmpty :
                (((g.sort (· ≤ ·)).map (fun c => g.image (rimSubst W.n c))).filter
                  (fun f' => decide (f' ⊆ Z_W.image Fin.castSucc))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro f' hf'
              rcases List.mem_map.mp hf' with ⟨c, hc_sort, rfl⟩
              have hc_g : c ∈ g := (Finset.mem_sort (· ≤ ·)).mp hc_sort
              rw [hNotSub_subst g c hc_g]
              decide
            have hTail := hFilt_notMem gs hg_not_gs (fun f hf => hcards f (List.mem_cons_of_mem _ hf))
            simp only [rimSubdivTris, List.flatMap_cons, hSub_self, ↓reduceIte,
              List.filter_append, hHeadEmpty, List.nil_append, List.filter_cons,
              decide_eq_true hf₀_sub, List.length_cons]
            exact congrArg (· + 1) hTail
          · have hf_gs : f₀ ∈ gs := (List.mem_cons.mp hf_in).resolve_left (Ne.symm hge)
            have hg_card : g.card = 3 := hcards g List.mem_cons_self
            have hnot_sub : ¬ (f₀ ⊆ g) := by
              intro hsub
              exact hge (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            have hrec := ihL hgs_nodup (fun f hf => hcards f (List.mem_cons_of_mem _ hf)) hf_gs
            simp only [rimSubdivTris, List.flatMap_cons, hnot_sub, ↓reduceIte,
              List.singleton_append, List.filter_cons, hSub_cast]
            cases decide (g ⊆ Z_W) <;> simp [rimSubdivTris] at hrec ⊢ <;> omega
      let c₁' := (tris_W'.filter (fun f' => decide (f' ⊆ Z₀.image emb_W'))).length
      have hc₁'_lt : c₁' < c₁ := by
        have hEq1 : c₁' + 1 = c₁ := by
          rw [← hc₁]
          dsimp only [c₁', tris_W', Z_W]
          rw [hZW_img]
          exact hFilt_mem tris_W hSurf.2.1 hSurf.2.2.1 hf₀_mem
        omega
      refine ih c₁' hc₁'_lt W' ι_W' emb_W' tris_W' rfl
        ((Fin.castSucc_injective W.n).comp hEmb)
        hValid'
        (hIncTrans hInc_step hInc)
        (fun v => by
          change ι_W ((rimSubdivIncl W.n f₀) (Pi.single (Fin.castSucc (emb_W v)) 1)) = Pi.single v 1
          rw [hSingle_step (emb_W v), hSingle v])
        hMem' hSurf' hTriv' ?_ ?_
      · intro s hs_card hs_sub hs_ex
        obtain ⟨f_W, hf_W, hs_fW⟩ := hPresS s hs_card hs_sub hs_ex
        let s' : Finset (Fin W.n) := s.image emb_W
        have hs'_img : s.image emb_W' = s'.image Fin.castSucc := by
          dsimp only [s', emb_W']
          exact Finset.image_image.symm
        rw [hs'_img]
        by_cases hsub0 : f₀ ⊆ f_W
        · have hs'_card : s'.card ≤ 2 := le_trans Finset.card_image_le hs_card
          have hnot_f0_s' : ¬ (f₀ ⊆ s') := by
            intro hbad_sub
            have hle := Finset.card_le_card hbad_sub
            omega
          obtain ⟨c, hc_f0, hc_not_s'⟩ := Finset.not_subset.mp hnot_f0_s'
          refine ⟨f_W.image (rimSubst W.n c), ?_, ?_⟩
          · dsimp only [tris_W', rimSubdivTris]
            rw [List.mem_flatMap]
            refine ⟨f_W, hf_W, ?_⟩
            simp only [hsub0, ↓reduceIte, List.mem_map]
            exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_f0, rfl⟩
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx_s', rfl⟩
            have hxc : x ≠ c := fun h => hc_not_s' (h ▸ hx_s')
            refine Finset.mem_image.mpr ⟨x, hs_fW hx_s', ?_⟩
            simp [rimSubst, hxc]
        · refine ⟨f_W.image Fin.castSucc, ?_, Finset.image_subset_image hs_fW⟩
          dsimp only [tris_W', rimSubdivTris]
          rw [List.mem_flatMap]
          refine ⟨f_W, hf_W, ?_⟩
          simp [hsub0]
      · intro f'_b hf'_bdry hf'_inter
        have hf'_mem : f'_b ∈ tris_W' := (hMem' f'_b).mpr hf'_bdry
        rw [hZW_img] at hf'_inter
        rcases hParent f'_b hf'_mem with
          ⟨f_b, hf_b_mem, hnot_sub, rfl, hImg_sub⟩ |
          ⟨f_b, hf_b_mem, c, hc_f0, hsub0, rfl, hImg_sub⟩
        · rcases hf'_inter with ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hy_fb, hy_ZW⟩
          rcases Finset.mem_image.mp hy_fb with ⟨u, hu_fb, rfl⟩
          rcases Finset.mem_image.mp hy_ZW with ⟨u', hu'_ZW, hu_eq⟩
          have hu' : u = u' := Fin.castSucc_injective W.n hu_eq.symm
          subst hu'
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem)
            ⟨u, Finset.mem_inter.mpr ⟨hu_fb, hu'_ZW⟩⟩
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry f₀
          rw [rimSubdivTris, List.mem_flatMap]
          exact ⟨f_b, hf_old, by simp [hnot_sub]⟩
        · have hc_inter : (f_b ∩ Z_W).Nonempty :=
            ⟨c, Finset.mem_inter.mpr ⟨hsub0 hc_f0, hf₀_sub hc_f0⟩⟩
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem) hc_inter
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry f₀
          rw [rimSubdivTris, List.mem_flatMap]
          refine ⟨f_b, hf_old, ?_⟩
          simp only [hsub0, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_f0, rfl⟩
  obtain ⟨V₁, ι₁, emb₁, tris₁, hEmb₁, hValid₁, hInc₁, hSingle₁, hMem₁,
      hSurf₁, hTriv₁, hNoAllZ₁, hPresS₁, hOldB₁⟩ :=
    hPhase1 _ V LinearMap.id id tris_bdry rfl Function.injective_id hValid_V hIncRefl
      (fun _ => rfl) hMem_V hSurf_V hTriv_V
      (fun s _ _ ⟨f₀, hf₀, hs⟩ => ⟨f₀, hf₀, by simpa using hs⟩)
      (fun f_b hfb hinter => hZ_oldB f_b hfb (by simpa using hinter))
  let badMixedEdges : ∀ (N : ℕ), List (Finset (Fin N)) → Finset (Fin N) → Finset (Fin N) →
      Finset (Finset (Fin N)) :=
    fun N tris Z M_mid =>
      (surf2Edges N tris).filter (fun e =>
        @decide (∃ a ∈ e, ∃ b ∈ e, a ∈ Z ∧ b ∉ Z ∧ b ∉ M_mid) (Classical.propDecidable _))
  have hPhase2 : ∀ c₂ : ℕ,
      ∀ (W : CombMan3) (ι_W : (Fin W.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (emb_W : Fin V.n → Fin W.n) (M_W : Finset (Fin W.n))
        (tris_W : List (Finset (Fin W.n))),
        (badMixedEdges W.n tris_W (Z₀.image emb_W) M_W).card = c₂ →
        Function.Injective emb_W →
        IsValidCombMan3 M W →
        IsSubmanifoldInclusion W V ι_W →
        (∀ v : Fin V.n, ι_W (Pi.single (emb_W v) (1 : ℝ)) = Pi.single v (1 : ℝ)) →
        (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
        IsClosedCombSurf2 W.n tris_W →
        HasTrivialSurf2ZMod2H1 W.n tris_W →
        Disjoint (Z₀.image emb_W) M_W →
        (∀ f ∈ tris_W, ¬ (f ⊆ Z₀.image emb_W)) →
        (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
          ∃ f_W ∈ tris_W, s.image emb_W ⊆ f_W) →
        HasRimMidArcDecomp W.n tris_W (Z₀.image emb_W) M_W →
        (∀ f_b : Finset (Fin W.n), W.isBdryFace f_b →
          (f_b ∩ (Z₀.image emb_W ∪ M_W)).Nonempty →
          f_b ∈ W.oldBdry ∧ W.geomMap '' (simplexCarrier W.n f_b) ⊆ O_B) →
        ∃ (K : CombMan3) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
          (emb : Fin V.n → Fin K.n) (midVerts : Finset (Fin K.n))
          (tris_K : List (Finset (Fin K.n))),
          Function.Injective emb ∧
          IsValidCombMan3 M K ∧
          IsSubmanifoldInclusion K V ι_K ∧
          (∀ v : Fin V.n, ι_K (Pi.single (emb v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
          (∀ f : Finset (Fin K.n), f ∈ tris_K ↔ K.isBdryFace f) ∧
          IsClosedCombSurf2 K.n tris_K ∧
          HasTrivialSurf2ZMod2H1 K.n tris_K ∧
          Disjoint (Z₀.image emb) midVerts ∧
          (∀ f ∈ tris_K, ¬ (f ⊆ Z₀.image emb)) ∧
          (∀ s : Finset (Fin V.n), s.card ≤ 2 → s ⊆ Z₀ → (∃ f₀ ∈ tris_bdry, s ⊆ f₀) →
            ∃ f_K ∈ tris_K, s.image emb ⊆ f_K) ∧
          (∀ f ∈ tris_K, ∀ a ∈ f, ∀ u ∈ f,
            a ∈ Z₀.image emb → u ∉ Z₀.image emb → u ∈ midVerts) ∧
          (∀ m ∈ midVerts,
            (∃ a ∈ Z₀.image emb, ∃ f ∈ tris_K, a ∈ f ∧ m ∈ f) ∧
            (let tris_Dcomp := tris_K.filter (fun f => decide (Disjoint f (Z₀.image emb)))
             m ∈ surf2Verts K.n tris_Dcomp ∧
             let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
             let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
             IsSimpleGraphConn lkVerts lkEdges ∧
             (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
             ∀ u ∈ lkVerts,
               (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
               (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
            (f_b ∩ (Z₀.image emb ∪ midVerts)).Nonempty →
            f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) := by
    intro c₂
    refine Nat.strongRecOn c₂ ?_
    intro c₂ ih W ι_W emb_W M_W tris_W hc₂ hEmb hValid hInc hSingle hMem hSurf hTriv
      hDisj hNoAllZ hPresS hArc hOldB
    let Z_W : Finset (Fin W.n) := Z₀.image emb_W
    by_cases hBadNe : (badMixedEdges W.n tris_W Z_W M_W).Nonempty
    · obtain ⟨e₀, he₀_bad⟩ := hBadNe
      have he₀_filt := Finset.mem_filter.mp he₀_bad
      have he₀_edge : e₀ ∈ surf2Edges W.n tris_W := he₀_filt.1
      have he₀_mix : ∃ a ∈ e₀, ∃ b ∈ e₀, a ∈ Z_W ∧ b ∉ Z_W ∧ b ∉ M_W :=
        @of_decide_eq_true _ (Classical.propDecidable _) he₀_filt.2
      rcases he₀_mix with ⟨a₀, ha₀_e, b₀, hb₀_e, ha₀_Z, hb₀_nZ, hb₀_nM⟩
      rcases (Finset.mem_filter.mp he₀_edge).2 with ⟨he₀_card, he₀_in⟩
      obtain ⟨hValid', hInc_step, hSingle_step, hMem', hSurf', hTriv', hParent⟩ :=
        hStepSubdiv W tris_W e₀ hValid hMem hSurf hTriv (Or.inl he₀_card) he₀_in
      let W' := rimSubdivMan W e₀
      let ι_W' : (Fin W'.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ) := ι_W.comp (rimSubdivIncl W.n e₀)
      let emb_W' : Fin V.n → Fin W'.n := Fin.castSucc ∘ emb_W
      let M_W' : Finset (Fin W'.n) := insert (Fin.last W.n) (M_W.image Fin.castSucc)
      let tris_W' := rimSubdivTris W.n tris_W e₀
      have hZW_img : Z₀.image emb_W' = Z_W.image Fin.castSucc := by
        dsimp only [Z_W, emb_W']
        exact Finset.image_image.symm
      have hDisj' : Disjoint (Z₀.image emb_W') M_W' := by
        rw [hZW_img, Finset.disjoint_left]
        intro x hx_Z hx_M
        rcases Finset.mem_image.mp hx_Z with ⟨u, hu_Z, rfl⟩
        rcases Finset.mem_insert.mp hx_M with hlast | hx_Mimg
        · exact Fin.castSucc_ne_last u hlast
        · rcases Finset.mem_image.mp hx_Mimg with ⟨v, hv_M, hvu⟩
          have huv : u = v := Fin.castSucc_injective W.n hvu.symm
          exact Finset.disjoint_left.mp hDisj hu_Z (huv ▸ hv_M)
      have hNoAllZ' : ∀ f' ∈ tris_W', ¬ (f' ⊆ Z₀.image emb_W') := by
        intro f' hf' hsub
        rw [hZW_img] at hsub
        rcases hParent f' hf' with
          ⟨f, hf_mem, _, rfl, _⟩ |
          ⟨f, _, c, hc_e0, he0_f, rfl, _⟩
        · refine hNoAllZ f hf_mem (fun x hx => ?_)
          have hx' : Fin.castSucc x ∈ Z_W.image Fin.castSucc :=
            hsub (Finset.mem_image_of_mem _ hx)
          rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
          exact (Fin.castSucc_injective W.n hyx) ▸ hy
        · have hlast_in : Fin.last W.n ∈ f.image (rimSubst W.n c) := by
            refine Finset.mem_image.mpr ⟨c, he0_f hc_e0, ?_⟩
            simp [rimSubst]
          rcases Finset.mem_image.mp (hsub hlast_in) with ⟨y, _, hy⟩
          exact Fin.castSucc_ne_last y hy
      have hArc' : HasRimMidArcDecomp W'.n tris_W' (Z₀.image emb_W') M_W' := by
        rw [hZW_img]
        exact rim_subdiv_midvert_arc_invariant.2.1 W.n tris_W Z_W M_W e₀
          hSurf hDisj hArc he₀_edge ⟨a₀, ha₀_e, b₀, hb₀_e, ha₀_Z, hb₀_nZ, hb₀_nM⟩
      let B := badMixedEdges W.n tris_W Z_W M_W
      let B' := badMixedEdges W'.n tris_W' (Z₀.image emb_W') M_W'
      have hSub_bad : B' ⊆ (B.erase e₀).image (Finset.image Fin.castSucc) := by
        intro e' he'
        have he'_filt := Finset.mem_filter.mp he'
        rcases (Finset.mem_filter.mp he'_filt.1).2 with ⟨he'_card, f', hf'_mem, he'_f'⟩
        have he'_mix : ∃ a' ∈ e', ∃ b' ∈ e',
            a' ∈ Z₀.image emb_W' ∧ b' ∉ Z₀.image emb_W' ∧ b' ∉ M_W' :=
          @of_decide_eq_true _ (Classical.propDecidable _) he'_filt.2
        rcases he'_mix with ⟨a', ha'_e, b', hb'_e, ha'_Z, hb'_nZ, hb'_nM⟩
        rw [hZW_img] at ha'_Z hb'_nZ
        rcases Finset.mem_image.mp ha'_Z with ⟨a, ha_Z, rfl⟩
        have hb'_cases : b' = Fin.last W.n ∨ ∃ b : Fin W.n, b' = Fin.castSucc b :=
          Fin.lastCases (Or.inl rfl) (fun b => Or.inr ⟨b, rfl⟩) b'
        rcases hb'_cases with rfl | ⟨b, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hb'_nM
        · have hb_nZ : b ∉ Z_W := fun hb => hb'_nZ (Finset.mem_image_of_mem _ hb)
          have hb_nM : b ∉ M_W := fun hb =>
            hb'_nM (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
          have hab_ne : a ≠ b := fun h => hb_nZ (h ▸ ha_Z)
          have hab'_ne : Fin.castSucc a ≠ Fin.castSucc b := fun h =>
            hab_ne (Fin.castSucc_injective W.n h)
          let e : Finset (Fin W.n) := {a, b}
          have he_card : e.card = 2 := Finset.card_pair hab_ne
          have he'_eq : e' = e.image Fin.castSucc := by
            have hsub_pair : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)) ⊆ e' :=
              Finset.insert_subset_iff.mpr ⟨ha'_e, Finset.singleton_subset_iff.mpr hb'_e⟩
            have hpair_card : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)).card = 2 :=
              Finset.card_pair hab'_ne
            have hEq_pair : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin W'.n)) = e' :=
              Finset.eq_of_subset_of_card_le hsub_pair (by omega)
            rw [← hEq_pair]
            ext x
            simp [e]
          have he_f_and_ne : (∃ f ∈ tris_W, e ⊆ f) ∧ e ≠ e₀ := by
            rw [he'_eq] at he'_f'
            rcases hParent f' hf'_mem with
              ⟨f, hf_mem, hnot_e0_f, rfl, _⟩ |
              ⟨f, hf_mem, c, hc_e0, he0_f, rfl, _⟩
            · have he_sub_f : e ⊆ f := by
                intro u hu
                have hu' : Fin.castSucc u ∈ f.image Fin.castSucc :=
                  he'_f' (Finset.mem_image_of_mem _ hu)
                rcases Finset.mem_image.mp hu' with ⟨v, hv, hvu⟩
                exact (Fin.castSucc_injective W.n hvu) ▸ hv
              exact ⟨⟨f, hf_mem, he_sub_f⟩, fun hEq => hnot_e0_f (hEq ▸ he_sub_f)⟩
            · have he_sub_and_not_c : ∀ u ∈ e, u ∈ f ∧ u ≠ c := by
                intro u hu
                have hu' : Fin.castSucc u ∈ f.image (rimSubst W.n c) :=
                  he'_f' (Finset.mem_image_of_mem _ hu)
                rcases Finset.mem_image.mp hu' with ⟨v, hv_f, hvu⟩
                by_cases hvc : v = c
                · subst hvc
                  simp only [rimSubst, ↓reduceIte] at hvu
                  exact absurd hvu.symm (Fin.castSucc_ne_last u)
                · simp only [rimSubst, hvc, ↓reduceIte] at hvu
                  have huv : v = u := Fin.castSucc_injective W.n hvu
                  exact ⟨huv ▸ hv_f, huv ▸ hvc⟩
              exact ⟨⟨f, hf_mem, fun u hu => (he_sub_and_not_c u hu).1⟩,
                fun hEq => (he_sub_and_not_c c (hEq.symm ▸ hc_e0)).2 rfl⟩
          have he_in_B : e ∈ B := by
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, he_f_and_ne.1⟩
            · exact @decide_eq_true _ (Classical.propDecidable _)
                ⟨a, by simp [e], b, by simp [e], ha_Z, hb_nZ, hb_nM⟩
          exact Finset.mem_image.mpr
            ⟨e, Finset.mem_erase.mpr ⟨he_f_and_ne.2, he_in_B⟩, he'_eq.symm⟩
      have hc₂'_lt : B'.card < c₂ := by
        have h1 : B'.card ≤ ((B.erase e₀).image (Finset.image Fin.castSucc)).card :=
          Finset.card_le_card hSub_bad
        have h2 : ((B.erase e₀).image (Finset.image Fin.castSucc)).card ≤ (B.erase e₀).card :=
          Finset.card_image_le
        have h3 : (B.erase e₀).card < c₂ := by
          rw [← hc₂]
          exact Finset.card_erase_lt_of_mem he₀_bad
        omega
      refine ih B'.card hc₂'_lt W' ι_W' emb_W' M_W' tris_W' rfl
        ((Fin.castSucc_injective W.n).comp hEmb)
        hValid'
        (hIncTrans hInc_step hInc)
        (fun v => by
          change ι_W ((rimSubdivIncl W.n e₀) (Pi.single (Fin.castSucc (emb_W v)) 1)) = Pi.single v 1
          rw [hSingle_step (emb_W v), hSingle v])
        hMem' hSurf' hTriv' hDisj' hNoAllZ' ?_ hArc' ?_
      · intro s hs_card hs_sub hs_ex
        obtain ⟨f_W, hf_W, hs_fW⟩ := hPresS s hs_card hs_sub hs_ex
        let s' : Finset (Fin W.n) := s.image emb_W
        have hs'_Z : s' ⊆ Z_W := Finset.image_subset_image hs_sub
        have hs'_img : s.image emb_W' = s'.image Fin.castSucc := by
          dsimp only [s', emb_W']
          exact Finset.image_image.symm
        rw [hs'_img]
        by_cases he0_fW : e₀ ⊆ f_W
        · refine ⟨f_W.image (rimSubst W.n b₀), ?_, ?_⟩
          · dsimp only [tris_W', rimSubdivTris]
            rw [List.mem_flatMap]
            refine ⟨f_W, hf_W, ?_⟩
            simp only [he0_fW, ↓reduceIte, List.mem_map]
            exact ⟨b₀, (Finset.mem_sort (· ≤ ·)).mpr hb₀_e, rfl⟩
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx_s', rfl⟩
            have hxb : x ≠ b₀ := fun h => hb₀_nZ (h ▸ hs'_Z hx_s')
            refine Finset.mem_image.mpr ⟨x, hs_fW hx_s', ?_⟩
            simp [rimSubst, hxb]
        · refine ⟨f_W.image Fin.castSucc, ?_, Finset.image_subset_image hs_fW⟩
          dsimp only [tris_W', rimSubdivTris]
          rw [List.mem_flatMap]
          exact ⟨f_W, hf_W, by simp [he0_fW]⟩
      · intro f'_b hf'_bdry hf'_inter
        have hf'_mem : f'_b ∈ tris_W' := (hMem' f'_b).mpr hf'_bdry
        rw [hZW_img] at hf'_inter
        rcases hParent f'_b hf'_mem with
          ⟨f_b, hf_b_mem, hnot_e0, rfl, hImg_sub⟩ |
          ⟨f_b, hf_b_mem, c, hc_e0, he0_fb, rfl, hImg_sub⟩
        · rcases hf'_inter with ⟨y, hy⟩
          rcases Finset.mem_inter.mp hy with ⟨hy_fb, hy_ZM⟩
          rcases Finset.mem_image.mp hy_fb with ⟨u, hu_fb, rfl⟩
          have hu_ZM : u ∈ Z_W ∪ M_W := by
            rcases Finset.mem_union.mp hy_ZM with hy_Z | hy_M
            · rcases Finset.mem_image.mp hy_Z with ⟨u', hu'_Z, hu_eq⟩
              exact Finset.mem_union_left _ ((Fin.castSucc_injective W.n hu_eq.symm) ▸ hu'_Z)
            · rcases Finset.mem_insert.mp hy_M with hlast | hy_Mimg
              · exact absurd hlast (Fin.castSucc_ne_last u)
              · rcases Finset.mem_image.mp hy_Mimg with ⟨u', hu'_M, hu_eq⟩
                exact Finset.mem_union_right _ ((Fin.castSucc_injective W.n hu_eq.symm) ▸ hu'_M)
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem)
            ⟨u, Finset.mem_inter.mpr ⟨hu_fb, hu_ZM⟩⟩
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry e₀
          rw [rimSubdivTris, List.mem_flatMap]
          exact ⟨f_b, hf_old, by simp [hnot_e0]⟩
        · have ha0_inter : (f_b ∩ (Z_W ∪ M_W)).Nonempty :=
            ⟨a₀, Finset.mem_inter.mpr ⟨he0_fb ha₀_e, Finset.mem_union_left _ ha₀_Z⟩⟩
          obtain ⟨hf_old, hf_OB⟩ := hOldB f_b ((hMem f_b).mp hf_b_mem) ha0_inter
          refine ⟨?_, hImg_sub.trans hf_OB⟩
          change f_b.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry e₀
          rw [rimSubdivTris, List.mem_flatMap]
          refine ⟨f_b, hf_old, ?_⟩
          simp only [he0_fb, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_e0, rfl⟩
    · have hSep : ∀ f ∈ tris_W, ∀ a ∈ f, ∀ u ∈ f,
          a ∈ Z_W → u ∉ Z_W → u ∈ M_W := by
        intro f hf a ha_f u hu_f ha_Z hu_nZ
        by_contra hu_nM
        have hau_ne : a ≠ u := fun h => hu_nZ (h ▸ ha_Z)
        have he_edge : ({a, u} : Finset (Fin W.n)) ∈ surf2Edges W.n tris_W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hau_ne, f, hf, ?_⟩
          exact Finset.insert_subset_iff.mpr ⟨ha_f, Finset.singleton_subset_iff.mpr hu_f⟩
        have he_bad : ({a, u} : Finset (Fin W.n)) ∈ badMixedEdges W.n tris_W Z_W M_W :=
          Finset.mem_filter.mpr ⟨he_edge,
            @decide_eq_true _ (Classical.propDecidable _)
              ⟨a, by simp, u, by simp, ha_Z, hu_nZ, hu_nM⟩⟩
        exact hBadNe ⟨{a, u}, he_bad⟩
      have hMidProps :=
        rim_subdiv_midvert_arc_invariant.2.2 W.n tris_W Z_W M_W hSurf hDisj hArc hSep
      exact ⟨W, ι_W, emb_W, M_W, tris_W,
        hEmb, hValid, hInc, hSingle, hMem, hSurf, hTriv,
        hDisj, hNoAllZ, hPresS, hSep, hMidProps, hOldB⟩
  exact hPhase2 _ V₁ ι₁ emb₁ ∅ tris₁ rfl hEmb₁ hValid₁ hInc₁ hSingle₁
    hMem₁ hSurf₁ hTriv₁ (Finset.disjoint_empty_right _) hNoAllZ₁ hPresS₁
    (rim_subdiv_midvert_arc_invariant.1 V₁.n tris₁ (Z₀.image emb₁))
    (fun f_b hfb hinter => hOldB₁ f_b hfb (by simpa using hinter))


theorem essential_bdry_cap_disk_extraction : CombDisk2SquareParamProp →
    ∀ (M O_B : Set R3) (m : ℕ) (V : CombMan3) (f_V : GridVert m → Fin V.n)
      (tris_bdry : List (Finset (Fin V.n))),
      IsOpen O_B →
      IsValidCombMan3 M V →
      IsValidGridDiskMap M O_B m V f_V →
      (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) →
      IsClosedCombSurf2 V.n tris_bdry →
      HasTrivialSurf2ZMod2H1 V.n tris_bdry →
      ∃ (K : CombMan3) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin V.n → ℝ))
        (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
        IsValidCombMan3 M K ∧
        IsSubmanifoldInclusion K V ι_K ∧
        (∀ f ∈ tris_D, K.isBdryFace f) ∧
        IsCombDisk2 K.n tris_D ∧
        IsBdryCycleWalk2 K.n tris_D cyc_D ∧
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
          f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) ∧
        ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
          (fun t => K.geomMap (polyCycleLoop cyc_D t)) :=
by
  classical
  intro hDiskParam M O_B m V f_V tris_bdry _hOpen_OB hValid_V hDisk_V hMem_V hSurf_V hTriv_V
  
  have hFactor : ∀ {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β]
      [TopologicalSpace γ] [T2Space β] {Q : Set α} {X : Set β}
      {q : α → β} {h : α → γ} {g : β → γ},
      IsCompact Q → IsClosed Q → q '' Q = X →
      ContinuousOn q Q → ContinuousOn h Q →
      (∀ z ∈ Q, g (q z) = h z) →
      ContinuousOn g X := by
    intro α β γ _ _ _ _ Q X q h g hCompQ hClosedQ hImg hq hh hEq
    rw [continuousOn_iff_isClosed]
    intro C hClosedC
    let K₀ : Set α := Q ∩ h ⁻¹' C
    have hClosedK₀ : IsClosed K₀ := hh.preimage_isClosed_of_isClosed hClosedQ hClosedC
    have hCompK₀ : IsCompact K₀ := IsCompact.of_isClosed_subset hCompQ hClosedK₀ Set.inter_subset_left
    have hCompImg : IsCompact (q '' K₀) := hCompK₀.image_of_continuousOn (hq.mono Set.inter_subset_left)
    refine ⟨q '' K₀, hCompImg.isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxC, hxX⟩
      have hxQ : x ∈ q '' Q := by rwa [hImg]
      rcases hxQ with ⟨z, hzQ, rfl⟩
      refine ⟨⟨z, ⟨hzQ, ?_⟩, rfl⟩, hxX⟩
      change h z ∈ C
      rw [← hEq z hzQ]
      exact hxC
    · rintro ⟨⟨z, ⟨hzQ, hhzC⟩, rfl⟩, hxX⟩
      refine ⟨?_, hxX⟩
      change g (q z) ∈ C
      rw [hEq z hzQ]
      exact hhzC
  
  have hClosedSimp : ∀ (N : ℕ) (f : Finset (Fin N)), IsClosed (simplexCarrier N f) := by
    intro N f
    have hEq : simplexCarrier N f =
        (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
        ({w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
         (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0})) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hEq]
    have h1 : IsClosed (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    have h3 : IsClosed (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0}) := by
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ f
      · have hUniv : {w : Fin N → ℝ | i ∉ f → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin N → ℝ | i ∉ f → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    exact h1.inter (h2.inter h3)
  have hClosedSurf : ∀ (N : ℕ) (tris : List (Finset (Fin N))), IsClosed (surf2Carrier N tris) := by
    intro N tris
    induction tris with
    | nil =>
      have hEmpty : surf2Carrier N [] = ∅ := by
        ext w; simp [surf2Carrier]
      rw [hEmpty]
      exact isClosed_empty
    | cons f fs ih =>
      have hCons : surf2Carrier N (f :: fs) = simplexCarrier N f ∪ surf2Carrier N fs := by
        ext w
        simp only [surf2Carrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨g, rfl | hg, hw⟩
          · exact Or.inl hw
          · exact Or.inr ⟨g, hg, hw⟩
        · rintro (hw | ⟨g, hg, hw⟩)
          · exact ⟨f, Or.inl rfl, hw⟩
          · exact ⟨g, Or.inr hg, hw⟩
      rw [hCons]
      exact (hClosedSimp N f).union ih
  have hBdrySubSurf : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
    intro N tris w hw
    rcases hw with ⟨e, he_bdry, hw_e⟩
    have he_edge : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
    rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_mem, he_sub⟩
    refine ⟨f, hf_mem, hw_e.1, hw_e.2.1, ?_⟩
    intro i hi_not_f
    exact hw_e.2.2 i (fun hi_e => hi_not_f (he_sub hi_e))
  
  let p_perim : ℝ → ℝ × ℝ := fun t => sqPerimParam 1 (8 * t)
  have hPerim_u : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (8 * t) - (8 * (1 : ℝ)) * (Int.floor ((8 * t) / (8 * (1 : ℝ))) : ℝ) = 8 * t := by
    intro t ht0 ht1
    have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    rw [hdiv]
    have hfl : Int.floor t = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨ht0, ht1⟩
    rw [hfl]
    ring
  have hPerim_q1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), p_perim t = (1, -1 + 8 * t) := by
    rintro t ⟨ht0, ht14⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t ht0 (by linarith)]
    rcases lt_or_eq_of_le ht14 with hlt | rfl
    · have hu2 : 8 * t < 2 * (1 : ℝ) := by linarith
      simp only [hu2, ↓reduceIte]
    · norm_num
  have hPerim_q2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), p_perim t = (3 - 8 * t, 1) := by
    rintro t ⟨ht14, ht12⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht12 with hlt | rfl
    · have hu4 : 8 * t < 4 * (1 : ℝ) := by linarith
      simp only [hnu2, hu4, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), p_perim t = (-1, 5 - 8 * t) := by
    rintro t ⟨ht12, ht34⟩
    dsimp only [p_perim]
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte]
    rw [hPerim_u t (by linarith) (by linarith)]
    have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
    have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
    rcases lt_or_eq_of_le ht34 with hlt | rfl
    · have hu6 : 8 * t < 6 * (1 : ℝ) := by linarith
      simp only [hnu2, hnu4, hu6, ↓reduceIte]
      norm_num
    · norm_num
  have hPerim_q4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, p_perim t = (-7 + 8 * t, -1) := by
    rintro t ⟨ht34, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · dsimp only [p_perim]
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hr, ↓reduceIte]
      rw [hPerim_u t (by linarith) hlt]
      have hnu2 : ¬ (8 * t < 2 * (1 : ℝ)) := by linarith
      have hnu4 : ¬ (8 * t < 4 * (1 : ℝ)) := by linarith
      have hnu6 : ¬ (8 * t < 6 * (1 : ℝ)) := by linarith
      simp only [hnu2, hnu4, hnu6, ↓reduceIte]
      norm_num
    · dsimp only [p_perim]
      unfold sqPerimParam
      norm_num
  have hIccSplit : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      Set.Icc a c = Set.Icc a b ∪ Set.Icc b c := by
    intro a b c hab hbc
    ext x
    simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hxa, hxc⟩
      rcases le_total x b with hxb | hbx
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr ⟨hbx, hxc⟩
    · rintro (⟨hxa, hxb⟩ | ⟨hbx, hxc⟩)
      · exact ⟨hxa, le_trans hxb hbc⟩
      · exact ⟨le_trans hab hbx, hxc⟩
  have hCont_perim : ContinuousOn p_perim (Set.Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn p_perim (Set.Icc (0 : ℝ) (1 / 4)) :=
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hPerim_q1
    have hc2 : ContinuousOn p_perim (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr hPerim_q2
    have hc3 : ContinuousOn p_perim (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hPerim_q3
    have hc4 : ContinuousOn p_perim (Set.Icc (3 / 4 : ℝ) 1) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr hPerim_q4
    have hc12 : ContinuousOn p_perim (Set.Icc (0 : ℝ) (1 / 2)) := by
      rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hc34 : ContinuousOn p_perim (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [hIccSplit (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      exact hc3.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
    rw [hIccSplit (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hc12.union_of_isClosed hc34 isClosed_Icc isClosed_Icc
  have hPerim_quarters : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∨
      t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) ∨ t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    rintro t ⟨ht0, ht1⟩
    rcases le_total t (1 / 4) with h1 | h1
    · exact Or.inl ⟨ht0, h1⟩
    · rcases le_total t (1 / 2) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases le_total t (3 / 4) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, ht1⟩))
  have hPerim_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|(p_perim t).1|) (|(p_perim t).2|) = 1 := by
    intro t ht
    rcases hPerim_quarters t ht with hq | hq | hq | hq
    · rw [hPerim_q1 t hq]
      have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      simp only [abs_one, max_eq_left habs]
    · rw [hPerim_q2 t hq]
      have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
      simp only [abs_one, max_eq_right habs]
    · rw [hPerim_q3 t hq]
      have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
      have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
      rw [hneg1, max_eq_left habs]
    · rw [hPerim_q4 t hq]
      have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
      rw [hneg1, max_eq_right habs]
  have hPerim_surj : ∀ y : ℝ × ℝ, max (|y.1|) (|y.2|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, p_perim t = y := by
    intro y hy
    have hy1_le : |y.1| ≤ 1 := by rw [← hy]; exact le_max_left _ _
    have hy2_le : |y.2| ≤ 1 := by rw [← hy]; exact le_max_right _ _
    rcases abs_le.mp hy1_le with ⟨hy1_lo, hy1_hi⟩
    rcases abs_le.mp hy2_le with ⟨hy2_lo, hy2_hi⟩
    have hmax_or : |y.1| = 1 ∨ |y.2| = 1 := by
      rcases max_choice (|y.1|) (|y.2|) with h | h <;> [left; right] <;> linarith
    rcases hmax_or with h1_abs | h2_abs
    · rcases eq_or_eq_neg_of_abs_eq h1_abs with hy1 | hy1
      · refine ⟨(y.2 + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_q1 ((y.2 + 1) / 8) ⟨by linarith, by linarith⟩]
        ext
        · exact hy1.symm
        · dsimp only; ring
      · refine ⟨(5 - y.2) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_q3 ((5 - y.2) / 8) ⟨by linarith, by linarith⟩]
        ext
        · exact hy1.symm
        · dsimp only; ring
    · rcases eq_or_eq_neg_of_abs_eq h2_abs with hy2 | hy2
      · refine ⟨(3 - y.1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_q2 ((3 - y.1) / 8) ⟨by linarith, by linarith⟩]
        ext
        · dsimp only; ring
        · exact hy2.symm
      · refine ⟨(7 + y.1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_q4 ((7 + y.1) / 8) ⟨by linarith, by linarith⟩]
        ext
        · dsimp only; ring
        · exact hy2.symm
  have hPerim_inj : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      p_perim t₁ = p_perim t₂ → t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases hPerim_quarters t₁ ht₁ with hq₁ | hq₁ | hq₁ | hq₁ <;>
      rcases hPerim_quarters t₂ ht₂ with hq₂ | hq₂ | hq₂ | hq₂
    · rw [hPerim_q1 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q1 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q1 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; linarith
    · rw [hPerim_q1 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq
      right; left; exact ⟨by linarith, by linarith⟩
    · rw [hPerim_q2 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q2 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q2 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q2 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; linarith
    · rw [hPerim_q3 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq; linarith
    · rw [hPerim_q3 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q3 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q3 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q4 t₁ hq₁, hPerim_q1 t₂ hq₂, Prod.mk.injEq] at heq
      right; right; exact ⟨by linarith, by linarith⟩
    · rw [hPerim_q4 t₁ hq₁, hPerim_q2 t₂ hq₂, Prod.mk.injEq] at heq; linarith
    · rw [hPerim_q4 t₁ hq₁, hPerim_q3 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
    · rw [hPerim_q4 t₁ hq₁, hPerim_q4 t₂ hq₂, Prod.mk.injEq] at heq; left; linarith
  
  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hCompQ : IsCompact Q_sq := isCompact_Icc.prod isCompact_Icc
  have hClosedQ : IsClosed Q_sq := isClosed_Icc.prod isClosed_Icc
  let rad : ℝ × ℝ → ℝ × ℝ := fun z => ((1 - z.1) * (p_perim z.2).1, (1 - z.1) * (p_perim z.2).2)
  have hCont_rad : ContinuousOn rad Q_sq := by
    have h1s : ContinuousOn (fun z : ℝ × ℝ => 1 - z.1) Q_sq :=
      (continuous_const.sub continuous_fst).continuousOn
    have hp : ContinuousOn (fun z : ℝ × ℝ => p_perim z.2) Q_sq :=
      hCont_perim.comp continuous_snd.continuousOn (fun z hz => hz.2)
    exact (h1s.mul (continuous_fst.continuousOn.comp hp (Set.mapsTo_univ _ _))).prodMk
      (h1s.mul (continuous_snd.continuousOn.comp hp (Set.mapsTo_univ _ _)))
  have hRad_norm : ∀ z ∈ Q_sq, max (|(rad z).1|) (|(rad z).2|) = 1 - z.1 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    have h1s : 0 ≤ 1 - s := by linarith
    dsimp only [rad]
    rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s, hPerim_norm t ht, mul_one]
  have hRad_maps : Set.MapsTo rad Q_sq (closedSquare2 1) := by
    intro z hz
    have hnorm := hRad_norm z hz
    have hle1 : 1 - z.1 ≤ 1 := by linarith [hz.1.1]
    exact ⟨le_trans (le_max_left _ _) (by linarith), le_trans (le_max_right _ _) (by linarith)⟩
  have hRad_img : rad '' Q_sq = closedSquare2 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hRad_maps hz
    · intro hx
      let r : ℝ := max (|x.1|) (|x.2|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
      have hr1 : r ≤ 1 := max_le hx.1 hx.2
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · have hx1 : |x.1| ≤ 0 := by rw [hr_zero]; exact le_max_left _ _
        have hx2 : |x.2| ≤ 0 := by rw [hr_zero]; exact le_max_right _ _
        have hx_eq : x = (0, 0) := by
          ext
          · exact abs_eq_zero.mp (le_antisymm hx1 (abs_nonneg _))
          · exact abs_eq_zero.mp (le_antisymm hx2 (abs_nonneg _))
        refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
        rw [hx_eq]
        dsimp only [rad]
        simp
      · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        let y : ℝ × ℝ := (x.1 / r, x.2 / r)
        have hy_norm : max (|y.1|) (|y.2|) = 1 := by
          dsimp only [y]
          rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
            ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr_pos))]
          change r * r⁻¹ = 1
          exact mul_inv_cancel₀ hr_ne
        obtain ⟨t, ht, hpt⟩ := hPerim_surj y hy_norm
        refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
        dsimp only [rad]
        rw [hpt]
        dsimp only [y]
        have h1r : 1 - (1 - r) = r := by ring
        rw [h1r]
        ext <;> exact mul_div_cancel₀ _ hr_ne
  
  obtain ⟨Z₀, Z_edges, hZ0_ne, hZ0_sub, hZ_conn, hZ_edges, hZ_oldB, hLoop_lift⟩ :=
    grid_disk_perim_graph_and_loop M O_B m V f_V tris_bdry hValid_V hDisk_V hMem_V
  
  obtain ⟨K, ι_K, emb, midVerts, tris_K, hEmb_inj, hValid_K, hInc_K, hι_emb, hMem_K,
      hSurf_K, hTriv_K, hDisj_ZM, hNoAllZ, hPres_Z, hSep_M, hMid_props, hOldB_K⟩ :=
    comb_man3_stellar_rim_band_subdivision M O_B V tris_bdry Z₀
      hValid_V hMem_V hSurf_V hTriv_V hZ0_ne hZ0_sub hZ_oldB
  
  let Z_K : Finset (Fin K.n) := Z₀.image emb
  let Z_edges_K : List (Finset (Fin K.n)) := Z_edges.map (Finset.image emb)
  have hZK_sub : Z_K ⊆ surf2Verts K.n tris_K := by
    intro v' hv'
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hv_surf : v ∈ surf2Verts V.n tris_bdry := hZ0_sub hv
    rcases (Finset.mem_filter.mp hv_surf).2 with ⟨f₀, hf₀, hv_f₀⟩
    obtain ⟨f_K, hf_K, hs_fK⟩ := hPres_Z {v} (by simp)
      (Finset.singleton_subset_iff.mpr hv) ⟨f₀, hf₀, Finset.singleton_subset_iff.mpr hv_f₀⟩
    rw [surf2Verts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, f_K, hf_K, hs_fK ?_⟩
    simp
  have hZK_conn : IsSimpleGraphConn Z_K Z_edges_K := by
    have hMapRel : ∀ {u v : Fin V.n},
        Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges, a ∈ c ∧ b ∈ c) u v →
        Relation.ReflTransGen (fun a b => ∃ c ∈ Z_edges_K, a ∈ c ∧ b ∈ c) (emb u) (emb v) := by
      intro u v hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he_mem, hb_e, hc_e⟩
        exact Relation.ReflTransGen.tail ih
          ⟨e.image emb, List.mem_map_of_mem he_mem,
            Finset.mem_image_of_mem emb hb_e, Finset.mem_image_of_mem emb hc_e⟩
    refine ⟨hZ0_ne.image emb, ?_⟩
    intro u' hu' v' hv'
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    exact hMapRel (hZ_conn.2 u hu v hv)
  have hZ_edges_K : ∀ e' ∈ Z_edges_K, e'.card = 2 ∧ e' ⊆ Z_K ∧ ∃ f_K ∈ tris_K, e' ⊆ f_K := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he_mem, rfl⟩
    obtain ⟨he_card, he_sub, f₀, hf₀, he_f₀⟩ := hZ_edges e he_mem
    refine ⟨?_, Finset.image_subset_image he_sub, ?_⟩
    · rw [Finset.card_image_of_injective e hEmb_inj, he_card]
    · exact hPres_Z e (by omega) he_sub ⟨f₀, hf₀, he_f₀⟩
  obtain ⟨tris_Sig, tris_A, caps, tris_punc, cyc_punc, _hCaps_ne, hSig_sub, hA_sub, hA_pres,
      hCar_union, hCar_disj, hCar_inter, hCaps_disk, hDisk_punc, hWalk_punc,
      hPunc_sub_Sig, hA_sub_punc⟩ :=
    closed_surf2_f2_triv_cap_disks_and_puncture K.n tris_K Z_K midVerts Z_edges_K
      hSurf_K hTriv_K hDisj_ZM hZK_sub hZK_conn hZ_edges_K hNoAllZ hSep_M hMid_props
  
  let L_K : (Fin K.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := K.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
        RingHom.id_apply]
  }
  have hCont_LK : Continuous L_K := L_K.continuous_of_finiteDimensional
  let Y : Set R3 := O_B ∩ (M \ interior M)
  have hMaps_A : Set.MapsTo L_K (surf2Carrier K.n tris_A) Y := by
    rintro w ⟨f, hf_A, hw_f⟩
    obtain ⟨hf_Sig, hf_interZ⟩ := hA_sub f hf_A
    have hf_K : f ∈ tris_K := hSig_sub f hf_Sig
    have hf_bdry : K.isBdryFace f := (hMem_K f).mp hf_K
    have hf_interZM : (f ∩ (Z_K ∪ midVerts)).Nonempty := by
      rcases hf_interZ with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hx_f, hx_Z⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hx_f, Finset.mem_union_left _ hx_Z⟩⟩
    obtain ⟨hf_old, hf_OB⟩ := hOldB_K f hf_bdry hf_interZM
    have hf_bdryM : K.geomMap '' (simplexCarrier K.n f) ⊆ M \ interior M :=
      (hValid_K.2.2.2.2.2.2.2.2.2.2 f hf_old).2
    exact ⟨hf_OB (Set.mem_image_of_mem _ hw_f), hf_bdryM (Set.mem_image_of_mem _ hw_f)⟩
  let ℓ_K : ℝ → (Fin K.n → ℝ) :=
    fun t => gridDiskBary m (emb ∘ f_V) (sqPerimParam 1 (8 * t))
  obtain ⟨hCont_ℓK, hPer_ℓK, hNat_ℓK, hSupp_ℓK⟩ := hLoop_lift K.n emb
  have hMaps_ℓK : Set.MapsTo ℓ_K (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n tris_A) := by
    intro t ht
    obtain ⟨s, hs_ne, hs_card, hs_sub, ⟨f₀, hf₀, hs_f₀⟩, hℓ_mem⟩ := hSupp_ℓK t ht
    obtain ⟨f_K, hf_K, hs_fK⟩ := hPres_Z s hs_card hs_sub ⟨f₀, hf₀, hs_f₀⟩
    obtain ⟨f_A, hf_A, hs_fA⟩ := hA_pres (s.image emb) (hs_ne.image emb)
      (Finset.image_subset_image hs_sub) ⟨f_K, hf_K, hs_fK⟩
    refine ⟨f_A, hf_A, hℓ_mem.1, hℓ_mem.2.1, ?_⟩
    intro i hi_not_fA
    exact hℓ_mem.2.2 i (fun hi_s => hi_not_fA (hs_fA hi_s))
  have hEss_ℓK : ¬ IsNullhomotopicLoopIn Y (fun t => L_K (ℓ_K t)) := by
    have hLoopEq : (fun t : ℝ => L_K (ℓ_K t)) =
        (fun t : ℝ => V.geomMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) := by
      funext t
      change K.geomMap (ℓ_K t) = V.geomMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))
      rw [← hInc_K.2.2.1 (ℓ_K t), hNat_ℓK ι_K hι_emb t]
    rw [hLoopEq]
    exact hDisk_V.2.2.2.2.2.2
  
  have hExistsEssCap : ∃ dc ∈ caps, ¬ IsNullhomotopicLoopIn Y
      (fun t => L_K (polyCycleLoop dc.2 t)) := by
    by_contra hNoEss_raw
    have hNoEss : ∀ dc ∈ caps, IsNullhomotopicLoopIn Y
        (fun t => L_K (polyCycleLoop dc.2 t)) :=
      fun dc hdc => Classical.not_not.mp (fun h => hNoEss_raw ⟨dc, hdc, h⟩)
    
    have hCapExt : ∀ i : Fin caps.length,
        ∃ G_i : (Fin K.n → ℝ) → R3,
          ContinuousOn G_i (surf2Carrier K.n caps[i].1) ∧
          Set.MapsTo G_i (surf2Carrier K.n caps[i].1) Y ∧
          (∀ w ∈ surf2BdryCarrier K.n caps[i].1, G_i w = L_K w) := by
      intro i
      let dc := caps[i]
      have hdc_mem : dc ∈ caps := List.getElem_mem i.isLt
      obtain ⟨_, hDisk_dc, hWalk_dc, _⟩ := hCaps_disk dc hdc_mem
      obtain ⟨_sqTris_dc, Φ, θ, _, hCont_Φ, hInj_Φ, hImg_Φ, _, hProp_Φ,
          hCont_θ, hθ0, hθ1, hMaps_θ, hEq_loop⟩ :=
        hDiskParam K.n dc.1 dc.2 hDisk_dc hWalk_dc
      obtain ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩ := hNoEss dc hdc_mem
      let q_map : ℝ × ℝ → (Fin K.n → ℝ) := fun z => Φ (rad z)
      let H' : ℝ × ℝ → R3 := fun z => H (z.1, θ z.2)
      have hCont_q : ContinuousOn q_map Q_sq := hCont_Φ.comp hCont_rad hRad_maps
      have hImg_q : q_map '' Q_sq = surf2Carrier K.n dc.1 := by
        change (Φ ∘ rad) '' Q_sq = surf2Carrier K.n dc.1
        rw [Set.image_comp, hRad_img, hImg_Φ]
      have hCont_H' : ContinuousOn H' Q_sq := by
        have hSub : ContinuousOn (fun z : ℝ × ℝ => (z.1, θ z.2)) Q_sq :=
          continuous_fst.continuousOn.prodMk
            (hCont_θ.comp continuous_snd.continuousOn (fun z hz => hz.2))
        have hMapsSub : Set.MapsTo (fun z : ℝ × ℝ => (z.1, θ z.2)) Q_sq Q_sq :=
          fun z hz => ⟨hz.1, hMaps_θ z.2 hz.2⟩
        exact hCont_H.comp hSub hMapsSub
      have hCompat : ∀ z₁ ∈ Q_sq, ∀ z₂ ∈ Q_sq, q_map z₁ = q_map z₂ → H' z₁ = H' z₂ := by
        intro z₁ hz₁ z₂ hz₂ hq_eq
        have hrad_eq : rad z₁ = rad z₂ := hInj_Φ (hRad_maps hz₁) (hRad_maps hz₂) hq_eq
        have hnorm1 := hRad_norm z₁ hz₁
        have hnorm2 := hRad_norm z₂ hz₂
        rw [hrad_eq] at hnorm1
        have hs_eq : z₁.1 = z₂.1 := by linarith
        rcases eq_or_lt_of_le hz₁.1.2 with hs1 | hs_lt1
        · have hs2 : z₂.1 = 1 := hs_eq.symm.trans hs1
          dsimp only [H']
          rw [hs1, hs2, (hEnd_H (θ z₁.2) (hMaps_θ z₁.2 hz₁.2)).2,
            (hEnd_H (θ z₂.2) (hMaps_θ z₂.2 hz₂.2)).2]
        · have h1s_ne : 1 - z₁.1 ≠ 0 := by linarith
          have hp_eq : p_perim z₁.2 = p_perim z₂.2 := by
            dsimp only [rad] at hrad_eq
            rw [← hs_eq, Prod.mk.injEq] at hrad_eq
            ext
            · exact mul_left_cancel₀ h1s_ne hrad_eq.1
            · exact mul_left_cancel₀ h1s_ne hrad_eq.2
          rcases hPerim_inj z₁.2 hz₁.2 z₂.2 hz₂.2 hp_eq with ht_eq | ⟨ht10, ht21⟩ | ⟨ht11, ht20⟩
          · dsimp only [H']; rw [hs_eq, ht_eq]
          · dsimp only [H']; rw [hs_eq, ht10, ht21, hθ0, hθ1, hPer_H z₂.1 hz₂.1]
          · dsimp only [H']; rw [hs_eq, ht11, ht20, hθ1, hθ0, (hPer_H z₂.1 hz₂.1).symm]
      let G_i : (Fin K.n → ℝ) → R3 := fun w =>
        if hw : ∃ z ∈ Q_sq, q_map z = w then H' (Classical.choose hw) else 0
      have hG_eq : ∀ z ∈ Q_sq, G_i (q_map z) = H' z := by
        intro z hz
        have hex : ∃ z' ∈ Q_sq, q_map z' = q_map z := ⟨z, hz, rfl⟩
        dsimp only [G_i]
        simp only [hex, ↓reduceDIte]
        obtain ⟨hz', hqz'⟩ := Classical.choose_spec hex
        exact hCompat _ hz' z hz hqz'
      have hCont_Gi : ContinuousOn G_i (surf2Carrier K.n dc.1) :=
        hFactor hCompQ hClosedQ hImg_q hCont_q hCont_H' hG_eq
      have hMaps_Gi : Set.MapsTo G_i (surf2Carrier K.n dc.1) Y := by
        intro w hw
        rw [← hImg_q] at hw
        rcases hw with ⟨z, hz, rfl⟩
        rw [hG_eq z hz]
        exact hMaps_H z.1 hz.1 (θ z.2) (hMaps_θ z.2 hz.2)
      have hBdry_Gi : ∀ w ∈ surf2BdryCarrier K.n dc.1, G_i w = L_K w := by
        intro w hw_bdry
        have hw_car : w ∈ surf2Carrier K.n dc.1 := hBdrySubSurf K.n dc.1 hw_bdry
        rw [← hImg_q] at hw_car
        rcases hw_car with ⟨z, hz, rfl⟩
        have hmax1 : max (|(rad z).1|) (|(rad z).2|) = 1 :=
          (hProp_Φ (rad z) (hRad_maps hz)).mp hw_bdry
        rw [hRad_norm z hz] at hmax1
        have hs0 : z.1 = 0 := by linarith
        have hrad0 : rad z = sqPerimParam 1 (8 * z.2) := by
          dsimp only [rad, p_perim]; rw [hs0]; simp
        rw [hG_eq z hz]
        dsimp only [H', q_map]
        rw [hs0, (hEnd_H (θ z.2) (hMaps_θ z.2 hz.2)).1]
        dsimp only
        rw [hrad0, hEq_loop z.2 hz.2]
      exact ⟨G_i, hCont_Gi, hMaps_Gi, hBdry_Gi⟩
    let G_cap : Fin caps.length → (Fin K.n → ℝ) → R3 := fun i => Classical.choose (hCapExt i)
    have hGcap_spec : ∀ i : Fin caps.length,
        ContinuousOn (G_cap i) (surf2Carrier K.n caps[i].1) ∧
        Set.MapsTo (G_cap i) (surf2Carrier K.n caps[i].1) Y ∧
        (∀ w ∈ surf2BdryCarrier K.n caps[i].1, G_cap i w = L_K w) :=
      fun i => Classical.choose_spec (hCapExt i)
    
    let G_all : (Fin K.n → ℝ) → R3 := fun w =>
      if w ∈ surf2Carrier K.n tris_A then L_K w
      else if h : ∃ i : Fin caps.length, w ∈ surf2Carrier K.n caps[i].1 then
        G_cap (Classical.choose h) w
      else 0
    have hEqOn_A : Set.EqOn G_all L_K (surf2Carrier K.n tris_A) := by
      intro w hw
      dsimp only [G_all]
      simp only [hw, ↓reduceIte]
    have hEqOn_cap : ∀ i : Fin caps.length,
        Set.EqOn G_all (G_cap i) (surf2Carrier K.n caps[i].1) := by
      intro i w hw
      dsimp only [G_all]
      by_cases hwA : w ∈ surf2Carrier K.n tris_A
      · simp only [hwA, ↓reduceIte]
        have hw_bdry : w ∈ surf2BdryCarrier K.n caps[i].1 :=
          hCar_inter caps[i] (List.getElem_mem i.isLt) ⟨hwA, hw⟩
        exact ((hGcap_spec i).2.2 w hw_bdry).symm
      · have hex : ∃ j : Fin caps.length, w ∈ surf2Carrier K.n caps[j].1 := ⟨i, hw⟩
        simp only [hwA, hex, ↓reduceIte, ↓reduceDIte]
        let j := Classical.choose hex
        have hj : w ∈ surf2Carrier K.n caps[j].1 := Classical.choose_spec hex
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hCar_disj j i hne) hj hw
        change G_cap j w = G_cap i w
        rw [hji]
    let capPref : ℕ → Set (Fin K.n → ℝ) :=
      Nat.rec (surf2Carrier K.n tris_A) (fun k acc =>
        if hk : k < caps.length then acc ∪ surf2Carrier K.n caps[k].1 else acc)
    have hPrefProps : ∀ k : ℕ,
        IsClosed (capPref k) ∧
        ContinuousOn G_all (capPref k) ∧
        Set.MapsTo G_all (capPref k) Y := by
      intro k
      induction k with
      | zero =>
        refine ⟨hClosedSurf K.n tris_A, hCont_LK.continuousOn.congr hEqOn_A, ?_⟩
        intro w hw
        rw [hEqOn_A hw]
        exact hMaps_A hw
      | succ k ih =>
        dsimp only [capPref]
        by_cases hk : k < caps.length
        · simp only [hk, ↓reduceDIte]
          let idx : Fin caps.length := ⟨k, hk⟩
          have hClosed_k : IsClosed (surf2Carrier K.n caps[k].1) := hClosedSurf K.n caps[k].1
          have hCont_k : ContinuousOn G_all (surf2Carrier K.n caps[k].1) :=
            (hGcap_spec idx).1.congr (hEqOn_cap idx)
          refine ⟨ih.1.union hClosed_k,
            ih.2.1.union_of_isClosed hCont_k ih.1 hClosed_k, ?_⟩
          rintro w (hw_acc | hw_k)
          · exact ih.2.2 hw_acc
          · rw [hEqOn_cap idx hw_k]
            exact (hGcap_spec idx).2.1 hw_k
        · simp only [hk, ↓reduceDIte]
          exact ih
    have hPrefMono : ∀ {a b : ℕ}, a ≤ b → capPref a ⊆ capPref b := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step m _ ih =>
        refine ih.trans ?_
        dsimp only [capPref]
        by_cases hm : m < caps.length
        · simp only [hm, ↓reduceDIte]; exact Set.subset_union_left
        · simp only [hm, ↓reduceDIte]; exact Set.Subset.rfl
    have hSigma_sub_Pref : surf2Carrier K.n tris_Sig ⊆ capPref caps.length := by
      rw [hCar_union]
      rintro w (hwA | hwCaps)
      · exact hPrefMono (Nat.zero_le _) hwA
      · rw [Set.mem_iUnion₂] at hwCaps
        rcases hwCaps with ⟨dc, hdc_mem, hw_dc⟩
        rcases List.mem_iff_getElem.mp hdc_mem with ⟨k, hk, hget⟩
        have hw_succ : w ∈ capPref (k + 1) := by
          dsimp only [capPref]
          simp only [hk, ↓reduceDIte]
          right
          rwa [hget]
        exact hPrefMono hk hw_succ
    have hCont_Gall : ContinuousOn G_all (surf2Carrier K.n tris_Sig) :=
      (hPrefProps caps.length).2.1.mono hSigma_sub_Pref
    have hMaps_Gall : Set.MapsTo G_all (surf2Carrier K.n tris_Sig) Y :=
      (hPrefProps caps.length).2.2.mono_left hSigma_sub_Pref
    
    obtain ⟨_sqTris_P, Ψ, _θ_P, _, hCont_Ψ, hInj_Ψ, hImg_Ψ, _, _, _, _, _, _, _⟩ :=
      hDiskParam K.n tris_punc cyc_punc hDisk_punc hWalk_punc
    have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hSqEq]; exact isCompact_Icc.prod isCompact_Icc
    have hClosedSq : IsClosed (closedSquare2 1) := by
      rw [hSqEq]; exact isClosed_Icc.prod isClosed_Icc
    have hConvSq : Convex ℝ (closedSquare2 1) := by
      rw [hSqEq]; exact (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
    let Ψ_inv : (Fin K.n → ℝ) → ℝ × ℝ := fun w =>
      if hw : ∃ p ∈ closedSquare2 1, Ψ p = w then Classical.choose hw else (0, 0)
    have hΨ_left_inv : ∀ p ∈ closedSquare2 1, Ψ_inv (Ψ p) = p := by
      intro p hp
      have hex : ∃ p' ∈ closedSquare2 1, Ψ p' = Ψ p := ⟨p, hp, rfl⟩
      dsimp only [Ψ_inv]
      simp only [hex, ↓reduceDIte]
      obtain ⟨hp', hEq⟩ := Classical.choose_spec hex
      exact hInj_Ψ hp' hp hEq
    have hCont_Ψinv : ContinuousOn Ψ_inv (surf2Carrier K.n tris_punc) :=
      hFactor hCompSq hClosedSq hImg_Ψ hCont_Ψ continuousOn_id hΨ_left_inv
    have hΨ_right_inv : ∀ w ∈ surf2Carrier K.n tris_punc,
        Ψ_inv w ∈ closedSquare2 1 ∧ Ψ (Ψ_inv w) = w := by
      intro w hw
      rw [← hImg_Ψ] at hw
      rcases hw with ⟨p, hp, rfl⟩
      rw [hΨ_left_inv p hp]
      exact ⟨hp, rfl⟩
    let ℓ_sq : ℝ → ℝ × ℝ := fun t => Ψ_inv (ℓ_K t)
    have hMaps_ℓpunc : Set.MapsTo ℓ_K (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n tris_punc) :=
      fun t ht => hA_sub_punc (hMaps_ℓK ht)
    have hCont_ℓsq : ContinuousOn ℓ_sq (Set.Icc (0 : ℝ) 1) :=
      hCont_Ψinv.comp hCont_ℓK hMaps_ℓpunc
    have hMaps_ℓsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ_sq t ∈ closedSquare2 1 :=
      fun t ht => (hΨ_right_inv (ℓ_K t) (hMaps_ℓpunc ht)).1
    have hRight_ℓsq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ (ℓ_sq t) = ℓ_K t :=
      fun t ht => (hΨ_right_inv (ℓ_K t) (hMaps_ℓpunc ht)).2
    let H_lin : ℝ × ℝ → ℝ × ℝ := fun z => (1 - z.1) • ℓ_sq z.2 + z.1 • ℓ_sq 0
    have hCont_Hlin : ContinuousOn H_lin Q_sq :=
      (((continuous_const.sub continuous_fst).continuousOn).smul
        (hCont_ℓsq.comp continuous_snd.continuousOn (fun z hz => hz.2))).add
        (continuous_fst.continuousOn.smul continuousOn_const)
    have hMaps_Hlin : Set.MapsTo H_lin Q_sq (closedSquare2 1) := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact hConvSq (hMaps_ℓsq t ht) (hMaps_ℓsq 0 ⟨le_rfl, zero_le_one⟩)
        (by linarith) hs0 (by ring)
    have hMaps_Ψpunc : Set.MapsTo Ψ (closedSquare2 1) (surf2Carrier K.n tris_Sig) := by
      intro p hp
      apply hPunc_sub_Sig
      rw [← hImg_Ψ]
      exact Set.mem_image_of_mem Ψ hp
    let H_bad : ℝ × ℝ → R3 := fun z => G_all (Ψ (H_lin z))
    have hCont_Hbad : ContinuousOn H_bad Q_sq :=
      hCont_Gall.comp (hCont_Ψ.comp hCont_Hlin hMaps_Hlin)
        (hMaps_Ψpunc.comp hMaps_Hlin)
    refine hEss_ℓK ⟨H_bad, hCont_Hbad, ?_, ?_, ?_⟩
    · intro s hs t ht
      exact hMaps_Gall (hMaps_Ψpunc (hMaps_Hlin ⟨hs, ht⟩))
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_bad, H_lin]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [hRight_ℓsq t ht, hEqOn_A (hMaps_ℓK ht)]
      · dsimp only [H_bad, H_lin]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [hRight_ℓsq 0 ⟨le_rfl, zero_le_one⟩,
          hEqOn_A (hMaps_ℓK ⟨le_rfl, zero_le_one⟩)]
    · intro s _hs
      have hℓ01 : ℓ_K 0 = ℓ_K 1 := hPer_ℓK
      dsimp only [H_bad, H_lin, ℓ_sq]
      rw [hℓ01]
  
  obtain ⟨dc, hdc_mem, hEss_dc⟩ := hExistsEssCap
  obtain ⟨hdc_tris, hDisk_dc, hWalk_dc, hdc_mid⟩ := hCaps_disk dc hdc_mem
  refine ⟨K, ι_K, dc.1, dc.2, hValid_K, hInc_K, ?_, hDisk_dc, hWalk_dc, ?_, hEss_dc⟩
  · intro f hf
    exact (hMem_K f).mp (hdc_tris f hf)
  · rintro f_b hf_b ⟨v, hv_cyc, hv_fb⟩
    exact hOldB_K f_b hf_b
      ⟨v, Finset.mem_inter.mpr ⟨hv_fb, Finset.mem_union_right _ (hdc_mid v hv_cyc)⟩⟩


theorem slice_tris_edges_and_bdry_spec : ∀ (M : Set R3) (K : CombMan3) (tris_D : List (Finset (Fin K.n))),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
        (∃ a ∈ sdIntVerts K.n tris_D, a ⊆ f_b) → f_b ∈ tris_D) →
      (∀ e_S : Finset (Fin (sliceN K tris_D)),
        e_S ∈ surf2BdryEdges (sliceN K tris_D) (sliceTris K tris_D) ↔
          ∃ (σ₀ σ₁ f : Finset (Fin K.n)),
            f ∈ tris_D ∧
            σ₀ ∈ sdBdryVerts K.n tris_D ∧
            σ₀.card = 1 ∧ σ₁.card = 2 ∧
            σ₀ ⊂ σ₁ ∧ σ₁ ⊂ f ∧
            ((∃ (h₁ : (f, σ₀) ∈ sdMidpointFinset K tris_D)
                (h₂ : (f, σ₁) ∈ sdMidpointFinset K tris_D),
                σ₁ ∈ sdBdryVerts K.n tris_D ∧
                e_S = {sliceEquiv K tris_D ⟨(f, σ₀), h₁⟩,
                       sliceEquiv K tris_D ⟨(f, σ₁), h₂⟩}) ∨
             (∃ (h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K tris_D)
                (h₂ : (f, σ₀) ∈ sdMidpointFinset K tris_D),
                σ₁ ∈ sdIntVerts K.n tris_D ∧
                e_S = {sliceEquiv K tris_D ⟨(σ₁, σ₀), h₁⟩,
                       sliceEquiv K tris_D ⟨(f, σ₀), h₂⟩}))) ∧
      sliceTris K tris_D ≠ [] ∧
      (sliceTris K tris_D).Nodup ∧
      (∀ f ∈ sliceTris K tris_D, f.card = 3) ∧
      (∀ e ∈ surf2Edges (sliceN K tris_D) (sliceTris K tris_D),
        ((sliceTris K tris_D).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((sliceTris K tris_D).filter (fun f => decide (e ⊆ f))).length = 2) :=
by
  intro M K tris_D hValid hFaces hDisk hIso
  
  let N_S : ℕ := sliceN K tris_D
  let tris_S : List (Finset (Fin N_S)) := sliceTris K tris_D
  let I₀ : Finset (Finset (Fin K.n)) := sdIntVerts K.n tris_D
  let pairOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
    fun j => ((sliceEquiv K tris_D).symm j).val
  let mkMid : ∀ (a b : Finset (Fin K.n)), (a, b) ∈ sdMidpointFinset K tris_D → Fin N_S :=
    fun a b h => sliceEquiv K tris_D ⟨(a, b), h⟩

  have hDetZero1 : ∀ v w : R3, det3Vec 0 v w = 0 := by
    intro v w; unfold det3Vec; simp
  have hDetZero2 : ∀ u w : R3, det3Vec u 0 w = 0 := by
    intro u w; unfold det3Vec; simp
  have hDetZero3 : ∀ u v : R3, det3Vec u v 0 = 0 := by
    intro u v; unfold det3Vec; simp
  have hDetEq12 : ∀ u w : R3, det3Vec u u w = 0 := by
    intro u w; unfold det3Vec; ring
  have hDetEq13 : ∀ u v : R3, det3Vec u v u = 0 := by
    intro u v; unfold det3Vec; ring
  have hDetEq23 : ∀ u v : R3, det3Vec u v v = 0 := by
    intro u v; unfold det3Vec; ring

  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have h01 : t.1 ≠ t.2.1 := by
      intro h; rw [← h, sub_self, hDetZero1] at hdet; linarith
    have h02 : t.1 ≠ t.2.2.1 := by
      intro h; rw [← h, sub_self, hDetZero2] at hdet; linarith
    have h03 : t.1 ≠ t.2.2.2 := by
      intro h; rw [← h, sub_self, hDetZero3] at hdet; linarith
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h, hDetEq12] at hdet; linarith
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h, hDetEq13] at hdet; linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h, hDetEq23] at hdet; linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]

  have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g → ∃ t ∈ K.tets, g ⊆ tetFinset t := by
    intro g hg
    have hlen := hg.2
    cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
    | nil => rw [hL] at hlen; simp at hlen
    | cons t rest =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rcases List.mem_filter.mp ht_mem with ⟨ht, hdec⟩
      exact ⟨t, ht, of_decide_eq_true hdec⟩

  have hPairInj : Function.Injective pairOf :=
    Subtype.val_injective.comp (sliceEquiv K tris_D).symm.injective

  have hPairMk : ∀ a b (h : (a, b) ∈ sdMidpointFinset K tris_D), pairOf (mkMid a b h) = (a, b) := by
    intro a b h
    dsimp only [pairOf, mkMid]
    rw [Equiv.symm_apply_apply]

  have hMkPair : ∀ (j : Fin N_S) {a b : Finset (Fin K.n)},
      (pairOf j).1 = a → (pairOf j).2 = b →
      ∀ (h : (a, b) ∈ sdMidpointFinset K tris_D), mkMid a b h = j := by
    intro j a b ha hb h
    dsimp only [mkMid]
    have hsub : (⟨(a, b), h⟩ : ↥(sdMidpointFinset K tris_D)) = (sliceEquiv K tris_D).symm j := by
      apply Subtype.ext
      exact Prod.ext ha.symm hb.symm
    rw [hsub, Equiv.apply_symm_apply]

  have hPairOpt : ∀ a b (h : (a, b) ∈ sdMidpointFinset K tris_D),
      slicePairOpt K tris_D a b = some (mkMid a b h) := by
    intro a b h
    simp only [slicePairOpt, mkMid, h, ↓reduceDIte]

  have hMidMemIff : ∀ a b : Finset (Fin K.n),
      (a, b) ∈ sdMidpointFinset K tris_D ↔
        a ∈ I₀ ∧ b ∈ combSimplices K ∧ b ∉ I₀ ∧ (a ⊂ b ∨ b ⊂ a) := by
    intro a b
    dsimp only [sdMidpointFinset, I₀]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨ha, hb, hbI⟩, hss⟩ => ⟨ha, hb, hbI, hss⟩,
           fun ⟨ha, hb, hbI, hss⟩ => ⟨⟨ha, hb, hbI⟩, hss⟩⟩

  have hPairMem : ∀ j : Fin N_S,
      (pairOf j).1 ∈ I₀ ∧ (pairOf j).2 ∈ combSimplices K ∧ (pairOf j).2 ∉ I₀ ∧
      ((pairOf j).1 ⊂ (pairOf j).2 ∨ (pairOf j).2 ⊂ (pairOf j).1) := by
    intro j
    exact (hMidMemIff (pairOf j).1 (pairOf j).2).mp ((sliceEquiv K tris_D).symm j).2

  have hI0Card : ∀ a ∈ I₀, 1 ≤ a.card ∧ a.card ≤ 3 := by
    intro a ha
    have ha_disk : a ∈ sdDiskVerts K.n tris_D := (Finset.mem_sdiff.mp ha).1
    rcases (Finset.mem_filter.mp ha_disk).2 with ⟨ha_ne, f, hf, ha_sub⟩
    refine ⟨Finset.card_pos.mpr ha_ne, ?_⟩
    exact hDisk.2.2.1 f hf ▸ Finset.card_le_card ha_sub

  have hCard4NotI0 : ∀ s : Finset (Fin K.n), s.card = 4 → s ∉ I₀ := by
    intro s hs4 hsI
    have hc := (hI0Card s hsI).2
    omega

  have hFaceInI0 : ∀ f ∈ tris_D, f ∈ I₀ := by
    intro f hf
    have hf3 : f.card = 3 := hDisk.2.2.1 f hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    have hf_disk : f ∈ sdDiskVerts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne, f, hf, Finset.Subset.rfl⟩
    refine Finset.mem_sdiff.mpr ⟨hf_disk, ?_⟩
    intro hf_bdry
    rcases (Finset.mem_filter.mp hf_bdry).2 with ⟨_, e, he_bdry, hf_sub_e⟩
    have he_edge : e ∈ surf2Edges K.n tris_D := (Finset.mem_filter.mp he_bdry).1
    have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
    have hle : f.card ≤ e.card := Finset.card_le_card hf_sub_e
    omega

  have hBdryInCombOutI0 : ∀ b ∈ sdBdryVerts K.n tris_D, b ∈ combSimplices K ∧ b ∉ I₀ := by
    intro b hb
    refine ⟨?_, fun hbI => (Finset.mem_sdiff.mp hbI).2 hb⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨hb_ne, e, he_bdry, hb_sub_e⟩
    have he_edge : e ∈ surf2Edges K.n tris_D := (Finset.mem_filter.mp he_bdry).1
    rcases (Finset.mem_filter.mp he_edge).2 with ⟨_, f, hf, he_sub_f⟩
    obtain ⟨t, ht, hf_sub_t⟩ := hBdryHasTet f (hFaces f hf)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t, ht,
      hb_sub_e.trans (he_sub_f.trans hf_sub_t)⟩

  have hBdryDown : ∀ {s b : Finset (Fin K.n)},
      s.Nonempty → s ⊆ b → b ∈ sdBdryVerts K.n tris_D → s ∈ sdBdryVerts K.n tris_D := by
    intro s b hs_ne hsb hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨_, e, he_bdry, hb_sub_e⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ne, e, he_bdry, hsb.trans hb_sub_e⟩

  
  let flagSet : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
      Finset (Finset (Fin K.n)) :=
    fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}

  let comp : Finset (Fin N_S) → Finset (Finset (Fin K.n)) :=
    fun S => S.biUnion (fun j => {(pairOf j).1, (pairOf j).2})

  let flagEmit : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
      List (Finset (Fin N_S)) :=
    fun fl =>
      let I₀ := sdIntVerts K.n tris_D
      let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
      let A := L.filter (fun s => decide (s ∈ I₀))
      let B := L.filter (fun s => decide (s ∉ I₀))
      match A, B with
      | [a₀], [b₀, b₁, b₂] =>
          sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
      | [a₀, a₁, a₂], [b₀] =>
          sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
      | [a₀, a₁], [b₀, b₁] =>
          sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
          sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
      | _, _ => []

  have hTrisEq : tris_S = (sliceFlagsFinset K).toList.flatMap flagEmit := rfl

  have hCompMono : ∀ {S₁ S₂ : Finset (Fin N_S)}, S₁ ⊆ S₂ → comp S₁ ⊆ comp S₂ := by
    intro S₁ S₂ hSub x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hx_j⟩
    exact Finset.mem_biUnion.mpr ⟨j, hSub hj, hx_j⟩

  have hCompPair : ∀ j₁ j₂ : Fin N_S,
      comp {j₁, j₂} = {(pairOf j₁).1, (pairOf j₂).1} ∪ {(pairOf j₁).2, (pairOf j₂).2} := by
    intro j₁ j₂
    ext s
    simp only [comp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨j, rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨j₁, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨j₂, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨j₁, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨j₂, Or.inr rfl, Or.inr rfl⟩

  have hCompTri : ∀ j₁ j₂ j₃ : Fin N_S,
      comp {j₁, j₂, j₃} =
        {(pairOf j₁).1, (pairOf j₁).2, (pairOf j₂).1, (pairOf j₂).2, (pairOf j₃).1, (pairOf j₃).2} := by
    intro j₁ j₂ j₃
    ext s
    simp only [comp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨j₁, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨j₁, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨j₂, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨j₂, Or.inr (Or.inl rfl), Or.inr rfl⟩
      · exact ⟨j₃, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨j₃, Or.inr (Or.inr rfl), Or.inr rfl⟩

  have hFlagProps : ∀ fl ∈ sliceFlagsFinset K,
      fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 ∧
      fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2.1 ∧ fl.2.2.1 ⊂ fl.2.2.2 ∧
      (flagSet fl).card = 4 ∧
      (∀ s ∈ flagSet fl, s ∈ combSimplices K) := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨h0_ne, h01, h12, h23, h3_map⟩
    dsimp only at h0_ne h01 h12 h23 h3_map ⊢
    rcases List.mem_map.mp h3_map with ⟨t, ht, ht_eq⟩
    have hc0_pos : 1 ≤ σ₀.card := Finset.card_pos.mpr h0_ne
    have hc01 : σ₀.card < σ₁.card := Finset.card_lt_card h01
    have hc12 : σ₁.card < σ₂.card := Finset.card_lt_card h12
    have hc23 : σ₂.card < σ₃.card := Finset.card_lt_card h23
    have hc3 : σ₃.card = 4 := by rw [← ht_eq]; exact hTetCard4 t ht
    have hc0 : σ₀.card = 1 := by omega
    have hc1 : σ₁.card = 2 := by omega
    have hc2 : σ₂.card = 3 := by omega
    have hne01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
    have hne02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
    have hne03 : σ₀ ≠ σ₃ := fun h => by rw [h] at hc0; omega
    have hne12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
    have hne13 : σ₁ ≠ σ₃ := fun h => by rw [h] at hc1; omega
    have hne23 : σ₂ ≠ σ₃ := fun h => by rw [h] at hc2; omega
    have hfcard : (flagSet (σ₀, σ₁, σ₂, σ₃)).card = 4 := by
      dsimp only [flagSet]
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]),
          Finset.card_singleton]
    refine ⟨hc0, hc1, hc2, hc3, h01, h12, h23, hfcard, ?_⟩
    intro s hs
    dsimp only [flagSet] at hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht,
        h01.1.trans (h12.1.trans (h23.1.trans (ht_eq.symm ▸ Finset.Subset.rfl)))⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht,
          h12.1.trans (h23.1.trans (ht_eq.symm ▸ Finset.Subset.rfl))⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht,
            h23.1.trans (ht_eq.symm ▸ Finset.Subset.rfl)⟩
        · rw [Finset.mem_singleton.mp hs]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht,
            ht_eq.symm ▸ Finset.Subset.rfl⟩

  have hMatchRank : ∀ fl ∈ sliceFlagsFinset K, ∀ s ∈ flagSet fl,
      (s.card = 1 → s = fl.1) ∧
      (s.card = 2 → s = fl.2.1) ∧
      (s.card = 3 → s = fl.2.2.1) ∧
      (s.card = 4 → s = fl.2.2.2) := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl s hs
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl
    dsimp only at hc0 hc1 hc2 hc3
    dsimp only [flagSet] at hs ⊢
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
        · rw [Finset.mem_singleton.mp hs]
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩

  have hFlagSetInj : ∀ fl₁ ∈ sliceFlagsFinset K, ∀ fl₂ ∈ sliceFlagsFinset K,
      flagSet fl₁ = flagSet fl₂ → fl₁ = fl₂ := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl₁ ⟨τ₀, τ₁, τ₂, τ₃⟩ hfl₂ hEq
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl₁
    have hm0 : σ₀ ∈ flagSet (τ₀, τ₁, τ₂, τ₃) := hEq ▸ (by simp [flagSet])
    have hm1 : σ₁ ∈ flagSet (τ₀, τ₁, τ₂, τ₃) := hEq ▸ (by simp [flagSet])
    have hm2 : σ₂ ∈ flagSet (τ₀, τ₁, τ₂, τ₃) := hEq ▸ (by simp [flagSet])
    have hm3 : σ₃ ∈ flagSet (τ₀, τ₁, τ₂, τ₃) := hEq ▸ (by simp [flagSet])
    have e0 : σ₀ = τ₀ := (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl₂ σ₀ hm0).1 hc0
    have e1 : σ₁ = τ₁ := (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl₂ σ₁ hm1).2.1 hc1
    have e2 : σ₂ = τ₂ := (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl₂ σ₂ hm2).2.2.1 hc2
    have e3 : σ₃ = τ₃ := (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl₂ σ₃ hm3).2.2.2 hc3
    rw [e0, e1, e2, e3]

  have hPartL : ∀ L : List (Finset (Fin K.n)),
      (L.filter (fun s => decide (s ∈ I₀))).length +
        (L.filter (fun s => decide (s ∉ I₀))).length = L.length ∧
      (∀ x, x ∈ L.filter (fun s => decide (s ∈ I₀)) ↔ x ∈ L ∧ x ∈ I₀) ∧
      (∀ x, x ∈ L.filter (fun s => decide (s ∉ I₀)) ↔ x ∈ L ∧ x ∉ I₀) := by
    intro L
    refine ⟨?_, fun x => by simp, fun x => by simp⟩
    induction L with
    | nil => simp
    | cons s rest ih =>
      by_cases hs : s ∈ I₀
      · simp only [List.filter_cons, hs, not_true_eq_false, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, hs, not_false_eq_true, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

  have hFlagCases : ∀ fl ∈ sliceFlagsFinset K,
      let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
      let A := L.filter (fun s => decide (s ∈ I₀))
      let B := L.filter (fun s => decide (s ∉ I₀))
      (A = [] ∧ flagEmit fl = []) ∨
      (∃ (a₀ b₀ b₁ b₂ : Finset (Fin K.n))
          (h0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h1 : (a₀, b₁) ∈ sdMidpointFinset K tris_D)
          (h2 : (a₀, b₂) ∈ sdMidpointFinset K tris_D),
          A = [a₀] ∧ B = [b₀, b₁, b₂] ∧ [b₀, b₁, b₂].Nodup ∧
          flagSet fl = {a₀, b₀, b₁, b₂} ∧
          flagEmit fl = [{mkMid a₀ b₀ h0, mkMid a₀ b₁ h1, mkMid a₀ b₂ h2}]) ∨
      (∃ (a₀ a₁ a₂ b₀ : Finset (Fin K.n))
          (h0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h1 : (a₁, b₀) ∈ sdMidpointFinset K tris_D)
          (h2 : (a₂, b₀) ∈ sdMidpointFinset K tris_D),
          A = [a₀, a₁, a₂] ∧ B = [b₀] ∧ [a₀, a₁, a₂].Nodup ∧
          flagSet fl = {a₀, a₁, a₂, b₀} ∧
          flagEmit fl = [{mkMid a₀ b₀ h0, mkMid a₁ b₀ h1, mkMid a₂ b₀ h2}]) ∨
      (∃ (a₀ a₁ b₀ b₁ : Finset (Fin K.n))
          (h00 : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h01 : (a₀, b₁) ∈ sdMidpointFinset K tris_D)
          (h10 : (a₁, b₀) ∈ sdMidpointFinset K tris_D)
          (h11 : (a₁, b₁) ∈ sdMidpointFinset K tris_D),
          A = [a₀, a₁] ∧ B = [b₀, b₁] ∧ a₀ ≠ a₁ ∧ b₀ ≠ b₁ ∧
          flagSet fl = {a₀, a₁, b₀, b₁} ∧
          flagEmit fl = [{mkMid a₀ b₀ h00, mkMid a₀ b₁ h01, mkMid a₁ b₁ h11},
                         {mkMid a₀ b₀ h00, mkMid a₁ b₀ h10, mkMid a₁ b₁ h11}]) := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
    obtain ⟨hc0, hc1, hc2, hc3, h01, h12, h23, _, hComb⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl
    dsimp only at hc0 hc1 hc2 hc3 h01 h12 h23
    let L := [σ₀, σ₁, σ₂, σ₃]
    let A := L.filter (fun s => decide (s ∈ I₀))
    let B := L.filter (fun s => decide (s ∉ I₀))
    obtain ⟨hLenAB, hMemA, hMemB⟩ := hPartL L
    have hLenAB4 : A.length + B.length = 4 := hLenAB
    change (A = [] ∧ flagEmit (σ₀, σ₁, σ₂, σ₃) = []) ∨ _
    have hLNodup : L.Nodup := by
      dsimp only [L]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl) <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> omega
      · simp only [List.mem_singleton]; rintro rfl; omega
    have hANodup : A.Nodup := hLNodup.filter _
    have hBNodup : B.Nodup := hLNodup.filter _
    have hσ₃_B : σ₃ ∈ B := (hMemB σ₃).mpr ⟨by simp [L], hCard4NotI0 σ₃ hc3⟩
    have hB_pos : 1 ≤ B.length := List.length_pos_of_mem hσ₃_B
    have hMidAB : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∈ sdMidpointFinset K tris_D := by
      intro a ha b hb
      rcases (hMemA a).mp ha with ⟨haL, haI⟩
      rcases (hMemB b).mp hb with ⟨hbL, hbNotI⟩
      have haFlag : a ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by
        dsimp only [L] at haL; dsimp only [flagSet]; simpa using haL
      have hbFlag : b ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by
        dsimp only [L] at hbL; dsimp only [flagSet]; simpa using hbL
      have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
      have hCompAB : a ⊂ b ∨ b ⊂ a := by
        dsimp only [L] at haL hbL
        have h02 : σ₀ ⊂ σ₂ := h01.trans h12
        have h03 : σ₀ ⊂ σ₃ := h02.trans h23
        have h13 : σ₁ ⊂ σ₃ := h12.trans h23
        simp only [List.mem_cons, List.not_mem_nil, or_false] at haL hbL
        rcases haL with rfl | rfl | rfl | rfl <;> rcases hbL with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab_ne | exact Or.inl ‹_› | exact Or.inr ‹_›
      exact (hMidMemIff a b).mpr ⟨haI, hComb b hbFlag, hbNotI, hCompAB⟩
    have hUnionAB : ∀ s : Finset (Fin K.n), s ∈ flagSet (σ₀, σ₁, σ₂, σ₃) ↔ s ∈ A ∨ s ∈ B := by
      intro s
      have hsL : s ∈ flagSet (σ₀, σ₁, σ₂, σ₃) ↔ s ∈ L := by
        dsimp only [flagSet, L]; simp
      rw [hsL, hMemA, hMemB]
      constructor
      · intro hs
        by_cases hsI : s ∈ I₀
        · exact Or.inl ⟨hs, hsI⟩
        · exact Or.inr ⟨hs, hsI⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, A_rest⟩⟩⟩⟩
    · left
      refine ⟨rfl, ?_⟩
      change (match A, B with
        | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => []) = []
      rw [hA_eq]
    · right; left
      have hB_len3 : B.length = 3 := by
        have hAlen : A.length = 1 := by rw [hA_eq]; rfl
        omega
      rcases hB_eq : B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
      all_goals try (rw [hB_eq] at hB_len3; simp at hB_len3)
      have h0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      have h1 : (a₀, b₁) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₁ (by rw [hB_eq]; simp)
      have h2 : (a₀, b₂) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₂ (by rw [hB_eq]; simp)
      refine ⟨a₀, b₀, b₁, b₂, h0, h1, h2, hA_eq, hB_eq, hB_eq ▸ hBNodup, ?_, ?_⟩
      · ext s
        rw [hUnionAB s, hA_eq, hB_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      · change (match A, B with
          | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
          | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
          | [a₀, a₁], [b₀, b₁] =>
              sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
              sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
          | _, _ => []) = _
        rw [hA_eq, hB_eq]
        dsimp only [sliceTriOpt]
        rw [hPairOpt a₀ b₀ h0, hPairOpt a₀ b₁ h1, hPairOpt a₀ b₂ h2]
    · right; right; right
      have hB_len2 : B.length = 2 := by
        have hAlen : A.length = 2 := by rw [hA_eq]; rfl
        omega
      rcases hB_eq : B with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩
      all_goals try (rw [hB_eq] at hB_len2; simp at hB_len2)
      have h00 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      have h01' : (a₀, b₁) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₁ (by rw [hB_eq]; simp)
      have h10 : (a₁, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₁ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      have h11 : (a₁, b₁) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₁ (by rw [hA_eq]; simp) b₁ (by rw [hB_eq]; simp)
      have ha_ne : a₀ ≠ a₁ := by
        rw [hA_eq] at hANodup; simpa using (List.nodup_cons.mp hANodup).1
      have hb_ne : b₀ ≠ b₁ := by
        rw [hB_eq] at hBNodup; simpa using (List.nodup_cons.mp hBNodup).1
      refine ⟨a₀, a₁, b₀, b₁, h00, h01', h10, h11, hA_eq, hB_eq, ha_ne, hb_ne, ?_, ?_⟩
      · ext s
        rw [hUnionAB s, hA_eq, hB_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      · change (match A, B with
          | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
          | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
          | [a₀, a₁], [b₀, b₁] =>
              sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
              sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
          | _, _ => []) = _
        rw [hA_eq, hB_eq]
        dsimp only [sliceTriOpt]
        rw [hPairOpt a₀ b₀ h00, hPairOpt a₀ b₁ h01', hPairOpt a₁ b₀ h10, hPairOpt a₁ b₁ h11]
        rfl
    · right; right; left
      have hB_len1 : B.length = 1 := by
        have hAlen : A.length = 3 := by rw [hA_eq]; rfl
        omega
      rcases hB_eq : B with _ | ⟨b₀, _ | _⟩
      all_goals try (rw [hB_eq] at hB_len1; simp at hB_len1)
      have h0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₀ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      have h1 : (a₁, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₁ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      have h2 : (a₂, b₀) ∈ sdMidpointFinset K tris_D :=
        hMidAB a₂ (by rw [hA_eq]; simp) b₀ (by rw [hB_eq]; simp)
      refine ⟨a₀, a₁, a₂, b₀, h0, h1, h2, hA_eq, hB_eq, hA_eq ▸ hANodup, ?_, ?_⟩
      · ext s
        rw [hUnionAB s, hA_eq, hB_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      · change (match A, B with
          | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
          | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
          | [a₀, a₁], [b₀, b₁] =>
              sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
              sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
          | _, _ => []) = _
        rw [hA_eq, hB_eq]
        dsimp only [sliceTriOpt]
        rw [hPairOpt a₀ b₀ h0, hPairOpt a₁ b₀ h1, hPairOpt a₂ b₀ h2]
    · exfalso
      have hAlen : 4 ≤ A.length := by rw [hA_eq]; simp
      omega

  have hEmitProps : ∀ fl ∈ sliceFlagsFinset K,
      (flagEmit fl).Nodup ∧
      (∀ T ∈ flagEmit fl, T.card = 3 ∧ comp T = flagSet fl) ∧
      ((∃ a ∈ flagSet fl, a ∈ I₀) → flagEmit fl ≠ []) := by
    intro fl hfl
    rcases hFlagCases fl hfl with
      ⟨hA_nil, hEm⟩ |
      ⟨a₀, b₀, b₁, b₂, h0, h1, h2, _, _, hBNod, hFS, hEm⟩ |
      ⟨a₀, a₁, a₂, b₀, h0, h1, h2, _, _, hANod, hFS, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, h00, h01, h10, h11, _, _, ha_ne, hb_ne, hFS, hEm⟩
    · rw [hEm]
      refine ⟨List.nodup_nil, fun _ h => by simp at h, ?_⟩
      rintro ⟨a, haFS, haI⟩
      have haL : a ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] := by
        dsimp only [flagSet] at haFS; simpa using haFS
      have haA : a ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∈ I₀)) :=
        List.mem_filter.mpr ⟨haL, decide_eq_true haI⟩
      rw [hA_nil] at haA
      simp at haA
    · rw [hEm]
      rcases List.nodup_cons.mp hBNod with ⟨hb0_not, hBNod1⟩
      rcases List.nodup_cons.mp hBNod1 with ⟨hb1_not, _⟩
      have hb01 : b₀ ≠ b₁ := fun h => hb0_not (by simp [h])
      have hb02 : b₀ ≠ b₂ := fun h => hb0_not (by simp [h])
      have hb12 : b₁ ≠ b₂ := fun h => hb1_not (by simp [h])
      have hm01 : mkMid a₀ b₀ h0 ≠ mkMid a₀ b₁ h1 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact hb01 (Prod.mk.inj hp).2
      have hm02 : mkMid a₀ b₀ h0 ≠ mkMid a₀ b₂ h2 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact hb02 (Prod.mk.inj hp).2
      have hm12 : mkMid a₀ b₁ h1 ≠ mkMid a₀ b₂ h2 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact hb12 (Prod.mk.inj hp).2
      refine ⟨List.nodup_singleton _, ?_, by simp⟩
      intro T hT
      rw [List.mem_singleton.mp hT]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]),
            Finset.card_insert_of_notMem (by simp [hm12]),
            Finset.card_singleton]
      · rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
        ext s
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
    · rw [hEm]
      rcases List.nodup_cons.mp hANod with ⟨ha0_not, hANod1⟩
      rcases List.nodup_cons.mp hANod1 with ⟨ha1_not, _⟩
      have ha01 : a₀ ≠ a₁ := fun h => ha0_not (by simp [h])
      have ha02 : a₀ ≠ a₂ := fun h => ha0_not (by simp [h])
      have ha12 : a₁ ≠ a₂ := fun h => ha1_not (by simp [h])
      have hm01 : mkMid a₀ b₀ h0 ≠ mkMid a₁ b₀ h1 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact ha01 (Prod.mk.inj hp).1
      have hm02 : mkMid a₀ b₀ h0 ≠ mkMid a₂ b₀ h2 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact ha02 (Prod.mk.inj hp).1
      have hm12 : mkMid a₁ b₀ h1 ≠ mkMid a₂ b₀ h2 := fun h => by
        have hp := congrArg pairOf h; rw [hPairMk, hPairMk] at hp; exact ha12 (Prod.mk.inj hp).1
      refine ⟨List.nodup_singleton _, ?_, by simp⟩
      intro T hT
      rw [List.mem_singleton.mp hT]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]),
            Finset.card_insert_of_notMem (by simp [hm12]),
            Finset.card_singleton]
      · rw [hCompTri, hPairMk, hPairMk, hPairMk, hFS]
        ext s
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
    · let m00 := mkMid a₀ b₀ h00
      let m01 := mkMid a₀ b₁ h01
      let m10 := mkMid a₁ b₀ h10
      let m11 := mkMid a₁ b₁ h11
      have hEm' : flagEmit fl = [{m00, m01, m11}, {m00, m10, m11}] := hEm
      rw [hEm']
      have h_00_01 : m00 ≠ m01 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m00, m01] at hp
        rw [hPairMk, hPairMk] at hp; exact hb_ne (Prod.mk.inj hp).2
      have h_00_10 : m00 ≠ m10 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m00, m10] at hp
        rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
      have h_00_11 : m00 ≠ m11 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m00, m11] at hp
        rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
      have h_01_10 : m01 ≠ m10 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m01, m10] at hp
        rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
      have h_01_11 : m01 ≠ m11 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m01, m11] at hp
        rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
      have h_10_11 : m10 ≠ m11 := fun h => by
        have hp := congrArg pairOf h; dsimp only [m10, m11] at hp
        rw [hPairMk, hPairMk] at hp; exact hb_ne (Prod.mk.inj hp).2
      have hT_ne : ({m00, m01, m11} : Finset (Fin N_S)) ≠ {m00, m10, m11} := by
        intro hEq
        have hm : m01 ∈ ({m00, m10, m11} : Finset (Fin N_S)) := by
          rw [← hEq]; simp
        simp [h_00_01.symm, h_01_10, h_01_11] at hm
      refine ⟨List.nodup_cons.mpr ⟨by simpa using hT_ne, List.nodup_singleton _⟩, ?_, by simp⟩
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT2
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [h_00_01, h_00_11]),
              Finset.card_insert_of_notMem (by simp [h_01_11]),
              Finset.card_singleton]
        · rw [hCompTri]
          dsimp only [m00, m01, m11]
          rw [hPairMk, hPairMk, hPairMk, hFS]
          ext s
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [List.mem_singleton.mp hT2]
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [h_00_10, h_00_11]),
              Finset.card_insert_of_notMem (by simp [h_10_11]),
              Finset.card_singleton]
        · rw [hCompTri]
          dsimp only [m00, m10, m11]
          rw [hPairMk, hPairMk, hPairMk, hFS]
          ext s
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp

  
  have hMemTrisIff : ∀ T : Finset (Fin N_S),
      T ∈ tris_S ↔ ∃ fl ∈ sliceFlagsFinset K, T ∈ flagEmit fl := by
    intro T
    rw [hTrisEq, List.mem_flatMap]
    simp only [Finset.mem_toList]

  have hCard3 : ∀ f ∈ tris_S, f.card = 3 := by
    intro f hf
    obtain ⟨fl, hfl, hf_em⟩ := (hMemTrisIff f).mp hf
    exact ((hEmitProps fl hfl).2.1 f hf_em).1

  have hNodup : tris_S.Nodup := by
    rw [hTrisEq, List.nodup_flatMap]
    refine ⟨fun fl hfl => (hEmitProps fl (Finset.mem_toList.mp hfl)).1, ?_⟩
    have hListMem : ∀ {fl}, fl ∈ (sliceFlagsFinset K).toList → fl ∈ sliceFlagsFinset K :=
      fun h => Finset.mem_toList.mp h
    have hPairNe : List.Pairwise (fun fl₁ fl₂ =>
        fl₁ ∈ sliceFlagsFinset K ∧ fl₂ ∈ sliceFlagsFinset K ∧ fl₁ ≠ fl₂)
        (sliceFlagsFinset K).toList := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      refine ⟨hListMem (List.getElem_mem _), hListMem (List.getElem_mem _), ?_⟩
      exact (List.pairwise_iff_getElem.mp (Finset.nodup_toList (sliceFlagsFinset K))) i j hi hj hij
    refine List.Pairwise.imp ?_ hPairNe
    rintro fl₁ fl₂ ⟨hfl₁, hfl₂, hne⟩ T hT₁ hT₂
    have hc1 := ((hEmitProps fl₁ hfl₁).2.1 T hT₁).2
    have hc2 := ((hEmitProps fl₂ hfl₂).2.1 T hT₂).2
    exact hne (hFlagSetInj fl₁ hfl₁ fl₂ hfl₂ (hc1.symm.trans hc2))

  have hNe : tris_S ≠ [] := by
    cases hD : tris_D with
    | nil => exact absurd hD hDisk.1
    | cons f₀ rest_D =>
      have hf₀ : f₀ ∈ tris_D := by rw [hD]; exact List.mem_cons_self
      have hf₀_bdry : K.isBdryFace f₀ := hFaces f₀ hf₀
      obtain ⟨t₀, ht₀, hf₀_sub⟩ := hBdryHasTet f₀ hf₀_bdry
      obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf₀_eq⟩ := Finset.card_eq_three.mp hf₀_bdry.1
      let fl₀ := (({v₀} : Finset (Fin K.n)), ({v₀, v₁} : Finset (Fin K.n)), f₀, tetFinset t₀)
      have hss01 : ({v₀} : Finset (Fin K.n)) ⊂ {v₀, v₁} := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro x hx; simp at hx; simp [hx], ?_⟩
        intro hEq
        have hm : v₁ ∈ ({v₀} : Finset (Fin K.n)) := by rw [hEq]; simp
        exact hv01 (Finset.mem_singleton.mp hm).symm
      have hss12 : ({v₀, v₁} : Finset (Fin K.n)) ⊂ f₀ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by rw [hf₀_eq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp, ?_⟩
        intro hEq
        have hc := congrArg Finset.card hEq
        rw [Finset.card_pair hv01, hf₀_bdry.1] at hc
        omega
      have hss23 : f₀ ⊂ tetFinset t₀ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hf₀_sub, ?_⟩
        intro hEq
        have hc := congrArg Finset.card hEq
        rw [hf₀_bdry.1, hTetCard4 t₀ ht₀] at hc
        omega
      have hfl₀ : fl₀ ∈ sliceFlagsFinset K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀,
          hss01, hss12, hss23, List.mem_map.mpr ⟨t₀, ht₀, rfl⟩⟩
      have hEmNe : flagEmit fl₀ ≠ [] :=
        (hEmitProps fl₀ hfl₀).2.2 ⟨f₀, by simp [fl₀, flagSet], hFaceInI0 f₀ hf₀⟩
      intro hNil
      rw [hTrisEq, List.flatMap_eq_nil_iff] at hNil
      exact hEmNe (hNil fl₀ (Finset.mem_toList.mpr hfl₀))

  
  have hDegEqCard : ∀ e : Finset (Fin N_S),
      (tris_S.filter (fun f => decide (e ⊆ f))).length =
        (tris_S.toFinset.filter (fun f => e ⊆ f)).card := by
    intro e
    have hSubNodup : (tris_S.filter (fun f => decide (e ⊆ f))).Nodup := hNodup.filter _
    rw [← List.toFinset_card_of_nodup hSubNodup]
    congr 1
    ext f
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]

  have hCompCard2 : ∀ e : Finset (Fin N_S), e.card = 2 →
      ∀ j₁ j₂ : Fin N_S, j₁ ≠ j₂ → e = {j₁, j₂} →
        (((pairOf j₁).1 ≠ (pairOf j₂).1 ∧ (pairOf j₁).2 ≠ (pairOf j₂).2 ∧ (comp e).card = 4) ∨
         ((((pairOf j₁).1 = (pairOf j₂).1 ∧ (pairOf j₁).2 ≠ (pairOf j₂).2) ∨
           ((pairOf j₁).1 ≠ (pairOf j₂).1 ∧ (pairOf j₁).2 = (pairOf j₂).2)) ∧
          (comp e).card = 3)) := by
    intro e _ j₁ j₂ hj12 he_eq
    have hp_ne : pairOf j₁ ≠ pairOf j₂ := fun h => hj12 (hPairInj h)
    have hDisj : Disjoint ({(pairOf j₁).1, (pairOf j₂).1} : Finset (Finset (Fin K.n)))
        {(pairOf j₁).2, (pairOf j₂).2} := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hsI : s ∈ I₀ := by
        rcases Finset.mem_insert.mp hs1 with rfl | hs1'
        · exact (hPairMem j₁).1
        · rw [Finset.mem_singleton.mp hs1']; exact (hPairMem j₂).1
      have hsNotI : s ∉ I₀ := by
        rcases Finset.mem_insert.mp hs2 with rfl | hs2'
        · exact (hPairMem j₁).2.2.1
        · rw [Finset.mem_singleton.mp hs2']; exact (hPairMem j₂).2.2.1
      exact hsNotI hsI
    have hCardSum : (comp e).card =
        ({(pairOf j₁).1, (pairOf j₂).1} : Finset _).card +
        ({(pairOf j₁).2, (pairOf j₂).2} : Finset _).card := by
      rw [he_eq, hCompPair j₁ j₂, Finset.card_union_of_disjoint hDisj]
    by_cases ha : (pairOf j₁).1 = (pairOf j₂).1
    · have hb : (pairOf j₁).2 ≠ (pairOf j₂).2 := fun hb => hp_ne (Prod.ext ha hb)
      right
      refine ⟨Or.inl ⟨ha, hb⟩, ?_⟩
      rw [hCardSum, ha, Finset.card_pair hb]
      simp
    · by_cases hb : (pairOf j₁).2 = (pairOf j₂).2
      · right
        refine ⟨Or.inr ⟨ha, hb⟩, ?_⟩
        rw [hCardSum, Finset.card_pair ha, hb]
        simp
      · left
        refine ⟨ha, hb, ?_⟩
        rw [hCardSum, Finset.card_pair ha, Finset.card_pair hb]

  have hDiagDeg2 : ∀ e ∈ surf2Edges N_S tris_S, (comp e).card = 4 →
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he_edge hce4
    rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
    obtain ⟨fl₀, hfl₀, hT₀_em⟩ := (hMemTrisIff T₀).mp hT₀_mem
    obtain ⟨j₁, j₂, hj12, he_eq⟩ := Finset.card_eq_two.mp he2
    rcases hCompCard2 e he2 j₁ j₂ hj12 he_eq with ⟨ha12, hb12, _⟩ | ⟨_, hce3⟩
    · have hCompT₀ : comp T₀ = flagSet fl₀ := ((hEmitProps fl₀ hfl₀).2.1 T₀ hT₀_em).2
      have hFS4 : (flagSet fl₀).card = 4 := (hFlagProps fl₀ hfl₀).2.2.2.2.2.2.2.1
      have hCompEqFS : comp e = flagSet fl₀ :=
        Finset.eq_of_subset_of_card_le (hCompT₀ ▸ hCompMono he_sub_T₀) (by omega)
      have ha1_L : (pairOf j₁).1 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2] := by
        have hm : (pairOf j₁).1 ∈ flagSet fl₀ := by rw [← hCompEqFS, he_eq, hCompPair]; simp
        dsimp only [flagSet] at hm; simpa using hm
      have ha2_L : (pairOf j₂).1 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2] := by
        have hm : (pairOf j₂).1 ∈ flagSet fl₀ := by rw [← hCompEqFS, he_eq, hCompPair]; simp
        dsimp only [flagSet] at hm; simpa using hm
      have hb1_L : (pairOf j₁).2 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2] := by
        have hm : (pairOf j₁).2 ∈ flagSet fl₀ := by rw [← hCompEqFS, he_eq, hCompPair]; simp
        dsimp only [flagSet] at hm; simpa using hm
      have hb2_L : (pairOf j₂).2 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2] := by
        have hm : (pairOf j₂).2 ∈ flagSet fl₀ := by rw [← hCompEqFS, he_eq, hCompPair]; simp
        dsimp only [flagSet] at hm; simpa using hm
      have ha1_A : (pairOf j₁).1 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2].filter (fun s => decide (s ∈ I₀)) :=
        List.mem_filter.mpr ⟨ha1_L, decide_eq_true (hPairMem j₁).1⟩
      have ha2_A : (pairOf j₂).1 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2].filter (fun s => decide (s ∈ I₀)) :=
        List.mem_filter.mpr ⟨ha2_L, decide_eq_true (hPairMem j₂).1⟩
      have hb1_B : (pairOf j₁).2 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2].filter (fun s => decide (s ∉ I₀)) :=
        List.mem_filter.mpr ⟨hb1_L, decide_eq_true (hPairMem j₁).2.2.1⟩
      have hb2_B : (pairOf j₂).2 ∈ [fl₀.1, fl₀.2.1, fl₀.2.2.1, fl₀.2.2.2].filter (fun s => decide (s ∉ I₀)) :=
        List.mem_filter.mpr ⟨hb2_L, decide_eq_true (hPairMem j₂).2.2.1⟩
      rcases hFlagCases fl₀ hfl₀ with
        ⟨_, hEm⟩ |
        ⟨a₀, _, _, _, _, _, _, hA_eq, _, _, _, _⟩ |
        ⟨_, _, _, b₀, _, _, _, _, hB_eq, _, _, _⟩ |
        ⟨a₀, a₁', b₀, b₁', h00, h01, h10, h11, _, _, ha_ne, hb_ne, _, hEm⟩
      · rw [hEm] at hT₀_em; simp at hT₀_em
      · rw [hA_eq] at ha1_A ha2_A
        exact absurd ((List.mem_singleton.mp ha1_A).trans (List.mem_singleton.mp ha2_A).symm) ha12
      · rw [hB_eq] at hb1_B hb2_B
        exact absurd ((List.mem_singleton.mp hb1_B).trans (List.mem_singleton.mp hb2_B).symm) hb12
      · let m00 := mkMid a₀ b₀ h00
        let m01 := mkMid a₀ b₁' h01
        let m10 := mkMid a₁' b₀ h10
        let m11 := mkMid a₁' b₁' h11
        let T₁ : Finset (Fin N_S) := {m00, m01, m11}
        let T₂ : Finset (Fin N_S) := {m00, m10, m11}
        have hEm' : flagEmit fl₀ = [T₁, T₂] := hEm
        have hPairDiff : ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
            (pairOf x).1 ≠ (pairOf y).1 ∧ (pairOf x).2 ≠ (pairOf y).2 := by
          intro x hx y hy hxy
          rw [he_eq] at hx hy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · rw [Finset.mem_singleton.mp hy']; exact ⟨ha12, hb12⟩
          · rw [Finset.mem_singleton.mp hx']; exact ⟨ha12.symm, hb12.symm⟩
          · exact absurd ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm) hxy
        have hOtherInE : ∀ x ∈ e, ∃ y ∈ e, y ≠ x := by
          intro x _
          by_cases hxj : j₁ = x
          · exact ⟨j₂, by rw [he_eq]; simp, fun h => hj12 (hxj.trans h.symm)⟩
          · exact ⟨j₁, by rw [he_eq]; simp, hxj⟩
        have he_sub_diag : e ⊆ {m00, m11} := by
          rw [hEm'] at hT₀_em
          rcases List.mem_cons.mp hT₀_em with rfl | hT₀_2
          · intro x hx
            have hxT : x ∈ T₁ := he_sub_T₀ hx
            dsimp only [T₁] at hxT
            rcases Finset.mem_insert.mp hxT with rfl | hxT'
            · simp
            · rcases Finset.mem_insert.mp hxT' with rfl | hxT''
              · exfalso
                obtain ⟨y, hy, hy_ne⟩ := hOtherInE m01 hx
                have hyT : y ∈ T₁ := he_sub_T₀ hy
                have hdiff := hPairDiff m01 hx y hy hy_ne.symm
                dsimp only [T₁] at hyT
                rcases Finset.mem_insert.mp hyT with rfl | hyT'
                · exact hdiff.1 (by dsimp only [m01, m00]; rw [hPairMk, hPairMk])
                · rcases Finset.mem_insert.mp hyT' with rfl | hyT''
                  · exact hy_ne rfl
                  · rw [Finset.mem_singleton.mp hyT''] at hdiff
                    exact hdiff.2 (by dsimp only [m01, m11]; rw [hPairMk, hPairMk])
              · exact Finset.mem_insert_of_mem hxT''
          · rw [List.mem_singleton.mp hT₀_2] at he_sub_T₀
            intro x hx
            have hxT : x ∈ T₂ := he_sub_T₀ hx
            dsimp only [T₂] at hxT
            rcases Finset.mem_insert.mp hxT with rfl | hxT'
            · simp
            · rcases Finset.mem_insert.mp hxT' with rfl | hxT''
              · exfalso
                obtain ⟨y, hy, hy_ne⟩ := hOtherInE m10 hx
                have hyT : y ∈ T₂ := he_sub_T₀ hy
                have hdiff := hPairDiff m10 hx y hy hy_ne.symm
                dsimp only [T₂] at hyT
                rcases Finset.mem_insert.mp hyT with rfl | hyT'
                · exact hdiff.2 (by dsimp only [m10, m00]; rw [hPairMk, hPairMk])
                · rcases Finset.mem_insert.mp hyT' with rfl | hyT''
                  · exact hy_ne rfl
                  · rw [Finset.mem_singleton.mp hyT''] at hdiff
                    exact hdiff.1 (by dsimp only [m10, m11]; rw [hPairMk, hPairMk])
              · exact Finset.mem_insert_of_mem hxT''
        have he_diag : e = {m00, m11} :=
          Finset.eq_of_subset_of_card_le he_sub_diag
            (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
        have hFilterEq : tris_S.toFinset.filter (fun f => e ⊆ f) = {T₁, T₂} := by
          ext T
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hT_mem, heT⟩
            obtain ⟨fl, hfl, hT_em⟩ := (hMemTrisIff T).mp hT_mem
            have hCompT : comp T = flagSet fl := ((hEmitProps fl hfl).2.1 T hT_em).2
            have hFS4' : (flagSet fl).card = 4 := (hFlagProps fl hfl).2.2.2.2.2.2.2.1
            have hFS_eq : flagSet fl₀ = flagSet fl :=
              hCompEqFS.symm.trans
                (Finset.eq_of_subset_of_card_le (hCompT ▸ hCompMono heT) (by omega))
            have hfl_eq : fl = fl₀ := hFlagSetInj fl hfl fl₀ hfl₀ hFS_eq.symm
            rw [hfl_eq, hEm'] at hT_em
            simpa using hT_em
          · rintro (rfl | rfl)
            · refine ⟨(hMemTrisIff T₁).mpr ⟨fl₀, hfl₀, by rw [hEm']; simp⟩, ?_⟩
              rw [he_diag]; intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hz']; simp [T₁]
            · refine ⟨(hMemTrisIff T₂).mpr ⟨fl₀, hfl₀, by rw [hEm']; simp⟩, ?_⟩
              rw [he_diag]; intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hz']; simp [T₂]
        have hT12_ne : T₁ ≠ T₂ := by
          have hNodEm := (hEmitProps fl₀ hfl₀).1
          rw [hEm'] at hNodEm
          simpa using (List.nodup_cons.mp hNodEm).1
        rw [hDegEqCard e, hFilterEq, Finset.card_pair hT12_ne]
    · omega

  
  have hCount3 : ∀ e : Finset (Fin N_S), e.card = 2 → (comp e).card = 3 →
      (tris_S.filter (fun f => decide (e ⊆ f))).length =
        ((sliceFlagsFinset K).filter (fun fl => comp e ⊆ flagSet fl)).card := by
    intro e he2 hce3
    obtain ⟨j₁, j₂, hj12, he_eq⟩ := Finset.card_eq_two.mp he2
    have hAB3 : ((pairOf j₁).1 = (pairOf j₂).1 ∧ (pairOf j₁).2 ≠ (pairOf j₂).2) ∨
        ((pairOf j₁).1 ≠ (pairOf j₂).1 ∧ (pairOf j₁).2 = (pairOf j₂).2) := by
      rcases hCompCard2 e he2 j₁ j₂ hj12 he_eq with ⟨_, _, h4⟩ | ⟨h3, _⟩
      · omega
      · exact h3
    have hUniqueTriInFlag : ∀ fl ∈ sliceFlagsFinset K, comp e ⊆ flagSet fl →
        (∃ T ∈ flagEmit fl, e ⊆ T) ∧
        (∀ Tₐ ∈ flagEmit fl, ∀ T_b ∈ flagEmit fl, e ⊆ Tₐ → e ⊆ T_b → Tₐ = T_b) := by
      intro fl hfl hSubFS
      have ha1_L : (pairOf j₁).1 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] := by
        have hm : (pairOf j₁).1 ∈ flagSet fl := hSubFS (by rw [he_eq, hCompPair]; simp)
        dsimp only [flagSet] at hm; simpa using hm
      have ha2_L : (pairOf j₂).1 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] := by
        have hm : (pairOf j₂).1 ∈ flagSet fl := hSubFS (by rw [he_eq, hCompPair]; simp)
        dsimp only [flagSet] at hm; simpa using hm
      have hb1_L : (pairOf j₁).2 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] := by
        have hm : (pairOf j₁).2 ∈ flagSet fl := hSubFS (by rw [he_eq, hCompPair]; simp)
        dsimp only [flagSet] at hm; simpa using hm
      have hb2_L : (pairOf j₂).2 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] := by
        have hm : (pairOf j₂).2 ∈ flagSet fl := hSubFS (by rw [he_eq, hCompPair]; simp)
        dsimp only [flagSet] at hm; simpa using hm
      have ha1_A : (pairOf j₁).1 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∈ I₀)) :=
        List.mem_filter.mpr ⟨ha1_L, decide_eq_true (hPairMem j₁).1⟩
      have ha2_A : (pairOf j₂).1 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∈ I₀)) :=
        List.mem_filter.mpr ⟨ha2_L, decide_eq_true (hPairMem j₂).1⟩
      have hb1_B : (pairOf j₁).2 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∉ I₀)) :=
        List.mem_filter.mpr ⟨hb1_L, decide_eq_true (hPairMem j₁).2.2.1⟩
      have hb2_B : (pairOf j₂).2 ∈ [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∉ I₀)) :=
        List.mem_filter.mpr ⟨hb2_L, decide_eq_true (hPairMem j₂).2.2.1⟩
      rcases hFlagCases fl hfl with
        ⟨hA_nil, _⟩ |
        ⟨a₀, b₀, b₁', b₂', h0, h1, h2, hA_eq, hB_eq, _, _, hEm⟩ |
        ⟨a₀, a₁', a₂', b₀, h0, h1, h2, hA_eq, hB_eq, _, _, hEm⟩ |
        ⟨a₀, a₁', b₀, b₁', h00, h01, h10, h11, hA_eq, hB_eq, ha_ne, hb_ne, hFS_eq, hEm⟩
      · rw [hA_nil] at ha1_A; simp at ha1_A
      · rw [hEm]
        rw [hA_eq] at ha1_A ha2_A
        rw [hB_eq] at hb1_B hb2_B
        have ha1_eq : (pairOf j₁).1 = a₀ := List.mem_singleton.mp ha1_A
        have ha2_eq : (pairOf j₂).1 = a₀ := List.mem_singleton.mp ha2_A
        let T : Finset (Fin N_S) := {mkMid a₀ b₀ h0, mkMid a₀ b₁' h1, mkMid a₀ b₂' h2}
        have hj1_T : j₁ ∈ T := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1_B
          rcases hb1_B with hb | hb | hb
          · rw [← hMkPair j₁ ha1_eq hb h0]; simp [T]
          · rw [← hMkPair j₁ ha1_eq hb h1]; simp [T]
          · rw [← hMkPair j₁ ha1_eq hb h2]; simp [T]
        have hj2_T : j₂ ∈ T := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2_B
          rcases hb2_B with hb | hb | hb
          · rw [← hMkPair j₂ ha2_eq hb h0]; simp [T]
          · rw [← hMkPair j₂ ha2_eq hb h1]; simp [T]
          · rw [← hMkPair j₂ ha2_eq hb h2]; simp [T]
        refine ⟨⟨T, List.mem_singleton_self _, ?_⟩, ?_⟩
        · rw [he_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hj1_T
          · rw [Finset.mem_singleton.mp hz']; exact hj2_T
        · intro Tₐ hTa T_b hTb _ _
          rw [List.mem_singleton.mp hTa, List.mem_singleton.mp hTb]
      · rw [hEm]
        rw [hA_eq] at ha1_A ha2_A
        rw [hB_eq] at hb1_B hb2_B
        have hb1_eq : (pairOf j₁).2 = b₀ := List.mem_singleton.mp hb1_B
        have hb2_eq : (pairOf j₂).2 = b₀ := List.mem_singleton.mp hb2_B
        let T : Finset (Fin N_S) := {mkMid a₀ b₀ h0, mkMid a₁' b₀ h1, mkMid a₂' b₀ h2}
        have hj1_T : j₁ ∈ T := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1_A
          rcases ha1_A with ha | ha | ha
          · rw [← hMkPair j₁ ha hb1_eq h0]; simp [T]
          · rw [← hMkPair j₁ ha hb1_eq h1]; simp [T]
          · rw [← hMkPair j₁ ha hb1_eq h2]; simp [T]
        have hj2_T : j₂ ∈ T := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2_A
          rcases ha2_A with ha | ha | ha
          · rw [← hMkPair j₂ ha hb2_eq h0]; simp [T]
          · rw [← hMkPair j₂ ha hb2_eq h1]; simp [T]
          · rw [← hMkPair j₂ ha hb2_eq h2]; simp [T]
        refine ⟨⟨T, List.mem_singleton_self _, ?_⟩, ?_⟩
        · rw [he_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hj1_T
          · rw [Finset.mem_singleton.mp hz']; exact hj2_T
        · intro Tₐ hTa T_b hTb _ _
          rw [List.mem_singleton.mp hTa, List.mem_singleton.mp hTb]
      · let m00 := mkMid a₀ b₀ h00
        let m01 := mkMid a₀ b₁' h01
        let m10 := mkMid a₁' b₀ h10
        let m11 := mkMid a₁' b₁' h11
        let T₁ : Finset (Fin N_S) := {m00, m01, m11}
        let T₂ : Finset (Fin N_S) := {m00, m10, m11}
        have hEm' : flagEmit fl = [T₁, T₂] := hEm
        rw [hEm']
        rw [hA_eq] at ha1_A ha2_A
        rw [hB_eq] at hb1_B hb2_B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1_A ha2_A hb1_B hb2_B
        refine ⟨?_, ?_⟩
        · rcases hAB3 with ⟨ha_same, _⟩ | ⟨_, hb_same⟩
          · rcases ha1_A with ha1_0 | ha1_1
            · refine ⟨T₁, by simp, ?_⟩
              have ha2_0 : (pairOf j₂).1 = a₀ := ha_same.symm.trans ha1_0
              rw [he_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hzj | hz'
              · rw [hzj]
                rcases hb1_B with hb | hb
                · rw [← hMkPair j₁ ha1_0 hb h00]; simp [T₁, m00]
                · rw [← hMkPair j₁ ha1_0 hb h01]; simp [T₁, m01]
              · rw [Finset.mem_singleton.mp hz']
                rcases hb2_B with hb | hb
                · rw [← hMkPair j₂ ha2_0 hb h00]; simp [T₁, m00]
                · rw [← hMkPair j₂ ha2_0 hb h01]; simp [T₁, m01]
            · refine ⟨T₂, by simp, ?_⟩
              have ha2_1 : (pairOf j₂).1 = a₁' := ha_same.symm.trans ha1_1
              rw [he_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hzj | hz'
              · rw [hzj]
                rcases hb1_B with hb | hb
                · rw [← hMkPair j₁ ha1_1 hb h10]; simp [T₂, m10]
                · rw [← hMkPair j₁ ha1_1 hb h11]; simp [T₂, m11]
              · rw [Finset.mem_singleton.mp hz']
                rcases hb2_B with hb | hb
                · rw [← hMkPair j₂ ha2_1 hb h10]; simp [T₂, m10]
                · rw [← hMkPair j₂ ha2_1 hb h11]; simp [T₂, m11]
          · rcases hb1_B with hb1_0 | hb1_1
            · refine ⟨T₂, by simp, ?_⟩
              have hb2_0 : (pairOf j₂).2 = b₀ := hb_same.symm.trans hb1_0
              rw [he_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hzj | hz'
              · rw [hzj]
                rcases ha1_A with ha | ha
                · rw [← hMkPair j₁ ha hb1_0 h00]; simp [T₂, m00]
                · rw [← hMkPair j₁ ha hb1_0 h10]; simp [T₂, m10]
              · rw [Finset.mem_singleton.mp hz']
                rcases ha2_A with ha | ha
                · rw [← hMkPair j₂ ha hb2_0 h00]; simp [T₂, m00]
                · rw [← hMkPair j₂ ha hb2_0 h10]; simp [T₂, m10]
            · refine ⟨T₁, by simp, ?_⟩
              have hb2_1 : (pairOf j₂).2 = b₁' := hb_same.symm.trans hb1_1
              rw [he_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with hzj | hz'
              · rw [hzj]
                rcases ha1_A with ha | ha
                · rw [← hMkPair j₁ ha hb1_1 h01]; simp [T₁, m01]
                · rw [← hMkPair j₁ ha hb1_1 h11]; simp [T₁, m11]
              · rw [Finset.mem_singleton.mp hz']
                rcases ha2_A with ha | ha
                · rw [← hMkPair j₂ ha hb2_1 h01]; simp [T₁, m01]
                · rw [← hMkPair j₂ ha hb2_1 h11]; simp [T₁, m11]
        · intro Tₐ hTa T_b hTb heTa heTb
          have hBothImpFalse : e ⊆ T₁ → e ⊆ T₂ → False := by
            intro he1 he2'
            have hm01_not_T₂ : m01 ∉ T₂ := by
              intro hm
              dsimp only [T₂] at hm
              rcases Finset.mem_insert.mp hm with h | hm'
              · have hp := congrArg pairOf h; dsimp only [m01, m00] at hp
                rw [hPairMk, hPairMk] at hp; exact hb_ne (Prod.mk.inj hp).2.symm
              · rcases Finset.mem_insert.mp hm' with h | hm''
                · have hp := congrArg pairOf h; dsimp only [m01, m10] at hp
                  rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
                · have hp := congrArg pairOf (Finset.mem_singleton.mp hm'')
                  dsimp only [m01, m11] at hp
                  rw [hPairMk, hPairMk] at hp; exact ha_ne (Prod.mk.inj hp).1
            have he_sub_diag : e ⊆ {m00, m11} := by
              intro z hz
              have hz1 : z ∈ T₁ := he1 hz
              have hz2 : z ∈ T₂ := he2' hz
              dsimp only [T₁] at hz1
              rcases Finset.mem_insert.mp hz1 with rfl | hz1'
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp hz1' with rfl | hz1''
                · exact absurd hz2 hm01_not_T₂
                · exact Finset.mem_insert_of_mem hz1''
            have he_diag : e = {m00, m11} :=
              Finset.eq_of_subset_of_card_le he_sub_diag
                (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
            have hCompDiag : comp e = flagSet fl := by
              rw [he_diag, hCompPair, hFS_eq]
              dsimp only [m00, m11]
              rw [hPairMk, hPairMk]
              ext s
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
              · rintro (rfl | rfl | rfl | rfl) <;> simp
            have hFS4 : (flagSet fl).card = 4 := (hFlagProps fl hfl).2.2.2.2.2.2.2.1
            rw [hCompDiag] at hce3
            omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hTa hTb
          rcases hTa with rfl | rfl <;> rcases hTb with rfl | rfl
          · rfl
          · exact absurd (hBothImpFalse heTa heTb) False.elim
          · exact absurd (hBothImpFalse heTb heTa) False.elim
          · rfl

    let T_fin := tris_S.toFinset.filter (fun T => e ⊆ T)
    let F_fin := (sliceFlagsFinset K).filter (fun fl => comp e ⊆ flagSet fl)
    have hInjFS : Set.InjOn flagSet (F_fin : Set _) := by
      intro fl₁ hfl₁ fl₂ hfl₂ hEq
      exact hFlagSetInj fl₁ (Finset.mem_filter.mp hfl₁).1 fl₂ (Finset.mem_filter.mp hfl₂).1 hEq
    have hCardBij : T_fin.card = (F_fin.image flagSet).card := by
      refine Finset.card_bij (fun T _ => comp T) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hT_mem, heT⟩
        obtain ⟨fl, hfl, hT_em⟩ := (hMemTrisIff T).mp (List.mem_toFinset.mp hT_mem)
        have hCompT : comp T = flagSet fl := ((hEmitProps fl hfl).2.1 T hT_em).2
        have hfl_F : fl ∈ F_fin :=
          Finset.mem_filter.mpr ⟨hfl, hCompT ▸ hCompMono heT⟩
        exact Finset.mem_image.mpr ⟨fl, hfl_F, hCompT.symm⟩
      · intro T₁ hT₁ T₂ hT₂ hEqComp
        rcases Finset.mem_filter.mp hT₁ with ⟨hT₁_mem, heT₁⟩
        rcases Finset.mem_filter.mp hT₂ with ⟨hT₂_mem, heT₂⟩
        obtain ⟨fl₁, hfl₁, hT₁_em⟩ := (hMemTrisIff T₁).mp (List.mem_toFinset.mp hT₁_mem)
        obtain ⟨fl₂, hfl₂, hT₂_em⟩ := (hMemTrisIff T₂).mp (List.mem_toFinset.mp hT₂_mem)
        have hc1 : comp T₁ = flagSet fl₁ := ((hEmitProps fl₁ hfl₁).2.1 T₁ hT₁_em).2
        have hc2 : comp T₂ = flagSet fl₂ := ((hEmitProps fl₂ hfl₂).2.1 T₂ hT₂_em).2
        have hfl_eq : fl₁ = fl₂ := hFlagSetInj fl₁ hfl₁ fl₂ hfl₂ (hc1.symm.trans (hEqComp.trans hc2))
        rw [← hfl_eq] at hT₂_em
        exact (hUniqueTriInFlag fl₁ hfl₁ (hc1 ▸ hCompMono heT₁)).2 T₁ hT₁_em T₂ hT₂_em heT₁ heT₂
      · intro S hS
        rcases Finset.mem_image.mp hS with ⟨fl, hfl_F, rfl⟩
        rcases Finset.mem_filter.mp hfl_F with ⟨hfl, hSubFS⟩
        obtain ⟨T, hT_em, heT⟩ := (hUniqueTriInFlag fl hfl hSubFS).1
        have hT_mem : T ∈ T_fin := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((hMemTrisIff T).mpr ⟨fl, hfl, hT_em⟩), heT⟩
        exact ⟨T, hT_mem, ((hEmitProps fl hfl).2.1 T hT_em).2⟩
    rw [hDegEqCard e, hCardBij, Finset.card_image_of_injOn hInjFS]

  
  have hBetweenTwo : ∀ (s_lo s_hi : Finset (Fin K.n)),
      s_lo ⊆ s_hi → (s_hi \ s_lo).card = 2 →
      ∃ u v : Fin K.n,
        u ≠ v ∧
        insert u s_lo ≠ insert v s_lo ∧
        (insert u s_lo).Nonempty ∧ (insert v s_lo).Nonempty ∧
        (s_lo.Nonempty → s_lo ⊂ insert u s_lo ∧ s_lo ⊂ insert v s_lo) ∧
        insert u s_lo ⊂ s_hi ∧ insert v s_lo ⊂ s_hi ∧
        (∀ τ : Finset (Fin K.n), s_lo ⊆ τ → τ ⊆ s_hi → τ.card = s_lo.card + 1 →
          τ = insert u s_lo ∨ τ = insert v s_lo) := by
    intro s_lo s_hi h_sub h_diff
    have h_hi_card : s_hi.card = s_lo.card + 2 := by
      have hle : s_lo.card ≤ s_hi.card := Finset.card_le_card h_sub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub] at h_diff
      omega
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h_diff
    have hu_mem : u ∈ s_hi \ s_lo := by rw [huv_eq]; simp
    have hv_mem : v ∈ s_hi \ s_lo := by rw [huv_eq]; simp
    rcases Finset.mem_sdiff.mp hu_mem with ⟨hu_hi, hu_not⟩
    rcases Finset.mem_sdiff.mp hv_mem with ⟨hv_hi, hv_not⟩
    have hins_ne : insert u s_lo ≠ insert v s_lo := by
      intro hEq
      have hm : u ∈ insert v s_lo := by rw [← hEq]; exact Finset.mem_insert_self u s_lo
      rcases Finset.mem_insert.mp hm with rfl | hu_lo
      · exact huv rfl
      · exact hu_not hu_lo
    have hcu : (insert u s_lo).card = s_lo.card + 1 := Finset.card_insert_of_notMem hu_not
    have hcv : (insert v s_lo).card = s_lo.card + 1 := Finset.card_insert_of_notMem hv_not
    have hss_u_hi : insert u s_lo ⊂ s_hi := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hu_hi, h_sub⟩, ?_⟩
      intro hEq; rw [hEq] at hcu; omega
    have hss_v_hi : insert v s_lo ⊂ s_hi := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hv_hi, h_sub⟩, ?_⟩
      intro hEq; rw [hEq] at hcv; omega
    refine ⟨u, v, huv, hins_ne, Finset.insert_nonempty u s_lo, Finset.insert_nonempty v s_lo,
      ?_, hss_u_hi, hss_v_hi, ?_⟩
    · intro _
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert u s_lo,
        fun h => by have hc := congrArg Finset.card h; omega⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert v s_lo,
        fun h => by have hc := congrArg Finset.card h; omega⟩⟩
    · intro τ h_lo_τ h_τ_hi h_τ_card
      have h_τ_diff : (τ \ s_lo).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_lo_τ, h_τ_card]
        omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h_τ_diff
      have hx_mem : x ∈ τ \ s_lo := by rw [hx_eq]; simp
      have hx_uv : x ∈ ({u, v} : Finset (Fin K.n)) := by
        rw [← huv_eq]
        exact Finset.sdiff_subset_sdiff h_τ_hi Finset.Subset.rfl hx_mem
      have hτ_ins : τ = insert x s_lo := by
        ext z
        constructor
        · intro hz
          by_cases hzlo : z ∈ s_lo
          · exact Finset.mem_insert_of_mem hzlo
          · have hzd : z ∈ τ \ s_lo := Finset.mem_sdiff.mpr ⟨hz, hzlo⟩
            rw [hx_eq] at hzd
            rw [Finset.mem_singleton.mp hzd]
            exact Finset.mem_insert_self x s_lo
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hzlo
          · exact (Finset.mem_sdiff.mp hx_mem).1
          · exact h_lo_τ hzlo
      rcases Finset.mem_insert.mp hx_uv with rfl | hxv
      · exact Or.inl hτ_ins
      · rw [Finset.mem_singleton.mp hxv] at hτ_ins
        exact Or.inr hτ_ins

  have hSubcaseM012 : ∀ fl₀ ∈ sliceFlagsFinset K, ∀ C : Finset (Finset (Fin K.n)),
      C ⊆ flagSet fl₀ → C.card = 3 →
      (fl₀.1 ∉ C ∨ fl₀.2.1 ∉ C ∨ fl₀.2.2.1 ∉ C) →
      ((sliceFlagsFinset K).filter (fun fl => C ⊆ flagSet fl)).card = 2 := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl₀ C hC_sub hC3 hMiss
    obtain ⟨hc0, hc1, hc2, hc3, h01, h12, h23, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl₀
    dsimp only at hc0 hc1 hc2 hc3 h01 h12 h23 hMiss
    have h3_map : σ₃ ∈ K.tets.map tetFinset := (Finset.mem_filter.mp hfl₀).2.2.2.2.2
    have h0_ne : σ₀.Nonempty := (Finset.mem_filter.mp hfl₀).2.1
    rcases hMiss with hNot0 | hNot1 | hNot2
    · have hC_sub' : C ⊆ {σ₁, σ₂, σ₃} := by
        intro s hs
        have hsF := hC_sub hs
        dsimp only [flagSet] at hsF
        rcases Finset.mem_insert.mp hsF with rfl | hsF'
        · exact absurd hs hNot0
        · exact hsF'
      have hC_eq : C = {σ₁, σ₂, σ₃} :=
        Finset.eq_of_subset_of_card_le hC_sub'
          (le_trans (Finset.card_insert_le _ _)
            (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp [hC3])))
      obtain ⟨u, v, _, hins_ne, hu_ne, hv_ne, _, hu_ss, hv_ss, hChar⟩ :=
        hBetweenTwo ∅ σ₁ (Finset.empty_subset _) (by simp [hc1])
      let fl_u := (insert u (∅ : Finset (Fin K.n)), σ₁, σ₂, σ₃)
      let fl_v := (insert v (∅ : Finset (Fin K.n)), σ₁, σ₂, σ₃)
      have hSetEq : (sliceFlagsFinset K).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e1 : σ₁ = τ₁ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₁ (hSub (by simp))).2.1 hc1
          have e2 : σ₂ = τ₂ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₂ (hSub (by simp))).2.2.1 hc2
          have e3 : σ₃ = τ₃ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₃ (hSub (by simp))).2.2.2 hc3
          have hcτ0 : τ₀.card = 1 := (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).1
          have hτ01 : τ₀ ⊂ σ₁ := e1 ▸ (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.2.2.1
          rcases hChar τ₀ (Finset.empty_subset _) hτ01.1 (by simp [hcτ0]) with rfl | rfl
          · left; simp [fl_u, e1, e2, e3]
          · right; simp [fl_v, e1, e2, e3]
        · rintro (h | h) <;> dsimp only [fl_u, fl_v] at h <;> cases h
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne, hu_ss, h12, h23, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, hv_ss, h12, h23, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
      have hfl_ne : fl_u ≠ fl_v := fun h => hins_ne (Prod.mk.inj h).1
      rw [hSetEq, Finset.card_pair hfl_ne]
    · have hC_sub' : C ⊆ {σ₀, σ₂, σ₃} := by
        intro s hs
        have hsF := hC_sub hs
        dsimp only [flagSet] at hsF
        rcases Finset.mem_insert.mp hsF with rfl | hsF'
        · simp
        · rcases Finset.mem_insert.mp hsF' with rfl | hsF''
          · exact absurd hs hNot1
          · exact Finset.mem_insert_of_mem hsF''
      have hC_eq : C = {σ₀, σ₂, σ₃} :=
        Finset.eq_of_subset_of_card_le hC_sub'
          (le_trans (Finset.card_insert_le _ _)
            (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp [hC3])))
      have h02 : σ₀ ⊂ σ₂ := h01.trans h12
      have hdiff2 : (σ₂ \ σ₀).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h02.1, hc2, hc0]
      obtain ⟨u, v, _, hins_ne, _, _, h_lo_ss, hu_ss, hv_ss, hChar⟩ :=
        hBetweenTwo σ₀ σ₂ h02.1 hdiff2
      obtain ⟨hu_lo, hv_lo⟩ := h_lo_ss h0_ne
      let fl_u := (σ₀, insert u σ₀, σ₂, σ₃)
      let fl_v := (σ₀, insert v σ₀, σ₂, σ₃)
      have hSetEq : (sliceFlagsFinset K).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e0 : σ₀ = τ₀ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₀ (hSub (by simp))).1 hc0
          have e2 : σ₂ = τ₂ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₂ (hSub (by simp))).2.2.1 hc2
          have e3 : σ₃ = τ₃ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₃ (hSub (by simp))).2.2.2 hc3
          have hcτ1 : τ₁.card = 2 := (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.1
          have hτ01 : σ₀ ⊂ τ₁ := e0.symm ▸ (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.2.2.1
          have hτ12 : τ₁ ⊂ σ₂ := e2 ▸ (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.2.2.2.1
          rcases hChar τ₁ hτ01.1 hτ12.1 (by omega) with rfl | rfl
          · left; simp [fl_u, e0, e2, e3]
          · right; simp [fl_v, e0, e2, e3]
        · rintro (h | h) <;> dsimp only [fl_u, fl_v] at h <;> cases h
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, hu_lo, hu_ss, h23, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, hv_lo, hv_ss, h23, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
      have hfl_ne : fl_u ≠ fl_v := fun h => hins_ne (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [hSetEq, Finset.card_pair hfl_ne]
    · have hC_sub' : C ⊆ {σ₀, σ₁, σ₃} := by
        intro s hs
        have hsF := hC_sub hs
        dsimp only [flagSet] at hsF
        rcases Finset.mem_insert.mp hsF with rfl | hsF'
        · simp
        · rcases Finset.mem_insert.mp hsF' with rfl | hsF''
          · simp
          · rcases Finset.mem_insert.mp hsF'' with rfl | hsF'''
            · exact absurd hs hNot2
            · simp [Finset.mem_singleton.mp hsF''']
      have hC_eq : C = {σ₀, σ₁, σ₃} :=
        Finset.eq_of_subset_of_card_le hC_sub'
          (le_trans (Finset.card_insert_le _ _)
            (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) (by simp [hC3])))
      have h13 : σ₁ ⊂ σ₃ := h12.trans h23
      have hdiff2 : (σ₃ \ σ₁).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h13.1, hc3, hc1]
      obtain ⟨u, v, _, hins_ne, _, _, h_lo_ss, hu_ss, hv_ss, hChar⟩ :=
        hBetweenTwo σ₁ σ₃ h13.1 hdiff2
      obtain ⟨hu_lo, hv_lo⟩ := h_lo_ss (Finset.card_pos.mp (show 0 < σ₁.card by omega))
      let fl_u := (σ₀, σ₁, insert u σ₁, σ₃)
      let fl_v := (σ₀, σ₁, insert v σ₁, σ₃)
      have hSetEq : (sliceFlagsFinset K).filter (fun fl => C ⊆ flagSet fl) = {fl_u, fl_v} := by
        ext ⟨τ₀, τ₁, τ₂, τ₃⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl, hSub⟩
          rw [hC_eq] at hSub
          have e0 : σ₀ = τ₀ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₀ (hSub (by simp))).1 hc0
          have e1 : σ₁ = τ₁ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₁ (hSub (by simp))).2.1 hc1
          have e3 : σ₃ = τ₃ :=
            (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₃ (hSub (by simp))).2.2.2 hc3
          have hcτ2 : τ₂.card = 3 := (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.1
          have hτ12 : σ₁ ⊂ τ₂ := e1.symm ▸ (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.2.2.2.1
          have hτ23 : τ₂ ⊂ σ₃ := e3 ▸ (hFlagProps (τ₀, τ₁, τ₂, τ₃) hfl).2.2.2.2.2.2.1
          rcases hChar τ₂ hτ12.1 hτ23.1 (by omega) with rfl | rfl
          · left; simp [fl_u, e0, e1, e3]
          · right; simp [fl_v, e0, e1, e3]
        · rintro (h | h) <;> dsimp only [fl_u, fl_v] at h <;> cases h
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, hu_lo, hu_ss, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, hv_lo, hv_ss, h3_map⟩, ?_⟩
            rw [hC_eq]; intro s hs
            simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl | rfl <;> simp
      have hfl_ne : fl_u ≠ fl_v := fun h => hins_ne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      rw [hSetEq, Finset.card_pair hfl_ne]

  have hCardExt4 : ∀ (σ₀ σ₁ σ₂ : Finset (Fin K.n)),
      σ₀.card = 1 → σ₁.card = 2 → σ₂.card = 3 → σ₀ ⊂ σ₁ → σ₁ ⊂ σ₂ →
      ((sliceFlagsFinset K).filter (fun fl => ({σ₀, σ₁, σ₂} : Finset _) ⊆ flagSet fl)).card =
        (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).length := by
    intro σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12
    let L_tets := (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).map tetFinset
    have hL_nodup : L_tets.Nodup :=
      hValid.2.1.sublist (List.filter_sublist.map tetFinset)
    have hL_card : L_tets.toFinset.card =
        (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).length := by
      rw [List.toFinset_card_of_nodup hL_nodup, List.length_map]
    have hSetEq : (sliceFlagsFinset K).filter (fun fl => ({σ₀, σ₁, σ₂} : Finset _) ⊆ flagSet fl) =
        L_tets.toFinset.image (fun τ₃ => (σ₀, σ₁, σ₂, τ₃)) := by
      ext ⟨τ₀, τ₁, τ₂, τ₃⟩
      simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨hfl, hSub⟩
        have e0 : σ₀ = τ₀ :=
          (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₀ (hSub (by simp))).1 hc0
        have e1 : σ₁ = τ₁ :=
          (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₁ (hSub (by simp))).2.1 hc1
        have e2 : σ₂ = τ₂ :=
          (hMatchRank (τ₀, τ₁, τ₂, τ₃) hfl σ₂ (hSub (by simp))).2.2.1 hc2
        rcases (Finset.mem_filter.mp hfl).2 with ⟨_, _, _, h23, h3_map⟩
        rcases List.mem_map.mp h3_map with ⟨t, ht, ht_eq⟩
        have hσ₂_t : σ₂ ⊆ tetFinset t := by
          rw [e2, ht_eq]; exact h23.1
        refine ⟨τ₃, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hσ₂_t⟩, ht_eq⟩, ?_⟩
        rw [e0, e1, e2]
      · rintro ⟨τ₃', hτ₃'_mem, hEq⟩
        cases hEq
        rcases List.mem_map.mp hτ₃'_mem with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hdec⟩
        have hσ₂_sub : σ₂ ⊆ tetFinset t := of_decide_eq_true hdec
        have hσ₂_ss : σ₂ ⊂ tetFinset t := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hσ₂_sub, fun hEq => ?_⟩
          have hc := congrArg Finset.card hEq
          rw [hc2, hTetCard4 t ht] at hc
          omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mp (show 0 < σ₀.card by omega),
          h01, h12, hσ₂_ss, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
        intro s hs
        simp only [flagSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl <;> simp
    have hInjImg : Function.Injective (fun τ₃ : Finset (Fin K.n) => (σ₀, σ₁, σ₂, τ₃)) :=
      fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
    rw [hSetEq, Finset.card_image_of_injective _ hInjImg, hL_card]

  have hCard3OfCards : ∀ (s₀ s₁ s₂ : Finset (Fin K.n)),
      s₀.card = 1 → s₁.card = 2 → s₂.card = 3 →
      ({s₀, s₁, s₂} : Finset _).card = 3 := by
    intro s₀ s₁ s₂ c0 c1 c2
    have h01_ne : s₀ ≠ s₁ := fun h => by rw [h] at c0; omega
    have h02_ne : s₀ ≠ s₂ := fun h => by rw [h] at c0; omega
    have h12_ne : s₁ ≠ s₂ := fun h => by rw [h] at c1; omega
    rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne]),
        Finset.card_insert_of_notMem (by simp [h12_ne]),
        Finset.card_singleton]

  have hSub3NotAll4 : ∀ fl₀ ∈ sliceFlagsFinset K, ∀ C : Finset (Finset (Fin K.n)),
      C ⊆ flagSet fl₀ → C.card = 3 →
      (fl₀.1 ∉ C ∨ fl₀.2.1 ∉ C ∨ fl₀.2.2.1 ∉ C) ∨ C = {fl₀.1, fl₀.2.1, fl₀.2.2.1} := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl₀ C hC_sub hC3
    by_cases h0C : σ₀ ∈ C
    · by_cases h1C : σ₁ ∈ C
      · by_cases h2C : σ₂ ∈ C
        · right
          have hSub : ({σ₀, σ₁, σ₂} : Finset _) ⊆ C := by
            intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact h0C
            · rcases Finset.mem_insert.mp hs' with rfl | hs''
              · exact h1C
              · rw [Finset.mem_singleton.mp hs'']; exact h2C
          obtain ⟨hc0, hc1, hc2, _, _, _, _, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl₀
          dsimp only at hc0 hc1 hc2
          have h3card := hCard3OfCards σ₀ σ₁ σ₂ hc0 hc1 hc2
          exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
        · exact Or.inl (Or.inr (Or.inr h2C))
      · exact Or.inl (Or.inr (Or.inl h1C))
    · exact Or.inl (Or.inl h0C)

  have hEdgeDeg : ∀ e ∈ surf2Edges N_S tris_S,
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris_S.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he_edge
    rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
    obtain ⟨j₁, j₂, hj12, he_eq⟩ := Finset.card_eq_two.mp he2
    rcases hCompCard2 e he2 j₁ j₂ hj12 he_eq with ⟨_, _, hce4⟩ | ⟨_, hce3⟩
    · exact Or.inr (hDiagDeg2 e he_edge hce4)
    · obtain ⟨fl₀, hfl₀, hT₀_em⟩ := (hMemTrisIff T₀).mp hT₀_mem
      have hC_sub : comp e ⊆ flagSet fl₀ :=
        ((hEmitProps fl₀ hfl₀).2.1 T₀ hT₀_em).2 ▸ hCompMono he_sub_T₀
      rw [hCount3 e he2 hce3]
      rcases hSub3NotAll4 fl₀ hfl₀ (comp e) hC_sub hce3 with hM012 | hM3
      · exact Or.inr (hSubcaseM012 fl₀ hfl₀ (comp e) hC_sub hce3 hM012)
      · rcases fl₀ with ⟨σ₀, σ₁, σ₂, σ₃⟩
        obtain ⟨hc0, hc1, hc2, _, h01, h12, h23, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl₀
        dsimp only at hc0 hc1 hc2 h01 h12 h23
        rw [hM3, hCardExt4 σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12]
        rcases List.mem_map.mp (Finset.mem_filter.mp hfl₀).2.2.2.2.2 with ⟨t, ht, ht_eq⟩
        dsimp only at ht_eq
        have hSimp : K.isSimplexOf σ₂ :=
          ⟨Finset.card_pos.mp (show 0 < σ₂.card by omega), t, ht, ht_eq.symm ▸ h23.1⟩
        exact hValid.2.2.2.2.2.1 σ₂ hc2 hSimp

  
  have hBdryEdges : ∀ e_S : Finset (Fin N_S),
      e_S ∈ surf2BdryEdges N_S tris_S ↔
        ∃ (σ₀ σ₁ f : Finset (Fin K.n)),
          f ∈ tris_D ∧
          σ₀ ∈ sdBdryVerts K.n tris_D ∧
          σ₀.card = 1 ∧ σ₁.card = 2 ∧
          σ₀ ⊂ σ₁ ∧ σ₁ ⊂ f ∧
          ((∃ (h₁ : (f, σ₀) ∈ sdMidpointFinset K tris_D)
              (h₂ : (f, σ₁) ∈ sdMidpointFinset K tris_D),
              σ₁ ∈ sdBdryVerts K.n tris_D ∧
              e_S = {sliceEquiv K tris_D ⟨(f, σ₀), h₁⟩,
                     sliceEquiv K tris_D ⟨(f, σ₁), h₂⟩}) ∨
           (∃ (h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K tris_D)
              (h₂ : (f, σ₀) ∈ sdMidpointFinset K tris_D),
              σ₁ ∈ sdIntVerts K.n tris_D ∧
              e_S = {sliceEquiv K tris_D ⟨(σ₁, σ₀), h₁⟩,
                     sliceEquiv K tris_D ⟨(f, σ₀), h₂⟩})) := by
    intro e_S
    constructor
    · 
      intro he_bdry
      rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
      rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, T₀, hT₀_mem, he_sub_T₀⟩
      obtain ⟨j₁, j₂, hj12, he_eq⟩ := Finset.card_eq_two.mp he2
      have hce3 : (comp e_S).card = 3 := by
        rcases hCompCard2 e_S he2 j₁ j₂ hj12 he_eq with ⟨_, _, hce4⟩ | ⟨_, h3⟩
        · have hd2 := hDiagDeg2 e_S he_edge hce4
          omega
        · exact h3
      obtain ⟨fl₀, hfl₀, hT₀_em⟩ := (hMemTrisIff T₀).mp hT₀_mem
      have hC_sub : comp e_S ⊆ flagSet fl₀ :=
        ((hEmitProps fl₀ hfl₀).2.1 T₀ hT₀_em).2 ▸ hCompMono he_sub_T₀
      have hCardF1 : ((sliceFlagsFinset K).filter (fun fl => comp e_S ⊆ flagSet fl)).card = 1 := by
        rw [← hCount3 e_S he2 hce3]
        exact hlen1
      have hM3 : comp e_S = {fl₀.1, fl₀.2.1, fl₀.2.2.1} := by
        rcases hSub3NotAll4 fl₀ hfl₀ (comp e_S) hC_sub hce3 with hM012 | hM3
        · have hc2 := hSubcaseM012 fl₀ hfl₀ (comp e_S) hC_sub hce3 hM012
          omega
        · exact hM3
      rcases fl₀ with ⟨σ₀, σ₁, σ₂, σ₃⟩
      dsimp only at hM3
      obtain ⟨hc0, hc1, hc2, _, h01, h12, _, _, _⟩ := hFlagProps (σ₀, σ₁, σ₂, σ₃) hfl₀
      dsimp only at hc0 hc1 hc2 h01 h12
      have hTetLen1 : (K.tets.filter (fun t => decide (σ₂ ⊆ tetFinset t))).length = 1 := by
        rw [← hCardExt4 σ₀ σ₁ σ₂ hc0 hc1 hc2 h01 h12, ← hM3]
        exact hCardF1
      have hBdry_σ₂ : K.isBdryFace σ₂ := ⟨hc2, hTetLen1⟩
      have ha₁_mem : (pairOf j₁).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
        rw [← hM3, he_eq, hCompPair]; simp
      have hb₁_mem : (pairOf j₁).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
        rw [← hM3, he_eq, hCompPair]; simp
      have ha₁_sub : (pairOf j₁).1 ⊆ σ₂ := by
        rcases Finset.mem_insert.mp ha₁_mem with h | h'
        · rw [h]; exact h01.1.trans h12.1
        · rcases Finset.mem_insert.mp h' with h | h''
          · rw [h]; exact h12.1
          · rw [Finset.mem_singleton.mp h'']
      have hf_D : σ₂ ∈ tris_D :=
        hIso σ₂ hBdry_σ₂ ⟨(pairOf j₁).1, (hPairMem j₁).1, ha₁_sub⟩
      have hσ₂_I0 : σ₂ ∈ I₀ := hFaceInI0 σ₂ hf_D
      have hσ₀_ne : σ₀.Nonempty := Finset.card_pos.mp (by omega)
      have hσ₁_ne : σ₁.Nonempty := Finset.card_pos.mp (by omega)
      have hσ₀_disk : σ₀ ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_ne, σ₂, hf_D, h01.1.trans h12.1⟩
      have hσ₁_disk : σ₁ ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁_ne, σ₂, hf_D, h12.1⟩
      have hb₁_01 : (pairOf j₁).2 = σ₀ ∨ (pairOf j₁).2 = σ₁ := by
        rcases Finset.mem_insert.mp hb₁_mem with h | h'
        · exact Or.inl h
        · rcases Finset.mem_insert.mp h' with h | h''
          · exact Or.inr h
          · exfalso
            exact (hPairMem j₁).2.2.1 ((Finset.mem_singleton.mp h'') ▸ hσ₂_I0)
      have hσ₀_bdry : σ₀ ∈ sdBdryVerts K.n tris_D := by
        rcases hb₁_01 with hb0 | hb1
        · by_contra hnot
          exact (hPairMem j₁).2.2.1 (hb0 ▸ Finset.mem_sdiff.mpr ⟨hσ₀_disk, hnot⟩)
        · have hb1_bdry : σ₁ ∈ sdBdryVerts K.n tris_D := by
            by_contra hnot
            exact (hPairMem j₁).2.2.1 (hb1 ▸ Finset.mem_sdiff.mpr ⟨hσ₁_disk, hnot⟩)
          exact hBdryDown hσ₀_ne h01.1 hb1_bdry
      obtain ⟨hσ₀_comb, hσ₀_notI⟩ := hBdryInCombOutI0 σ₀ hσ₀_bdry
      refine ⟨σ₀, σ₁, σ₂, hf_D, hσ₀_bdry, hc0, hc1, h01, h12, ?_⟩
      by_cases hσ₁_bdry : σ₁ ∈ sdBdryVerts K.n tris_D
      · 
        obtain ⟨hσ₁_comb, hσ₁_notI⟩ := hBdryInCombOutI0 σ₁ hσ₁_bdry
        have h₁ : (σ₂, σ₀) ∈ sdMidpointFinset K tris_D :=
          (hMidMemIff σ₂ σ₀).mpr ⟨hσ₂_I0, hσ₀_comb, hσ₀_notI, Or.inr (h01.trans h12)⟩
        have h₂ : (σ₂, σ₁) ∈ sdMidpointFinset K tris_D :=
          (hMidMemIff σ₂ σ₁).mpr ⟨hσ₂_I0, hσ₁_comb, hσ₁_notI, Or.inr h12⟩
        left
        refine ⟨h₁, h₂, hσ₁_bdry, ?_⟩
        have he_sub : e_S ⊆ {mkMid σ₂ σ₀ h₁, mkMid σ₂ σ₁ h₂} := by
          intro j hj
          have hj1_mem : (pairOf j).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
            rw [← hM3]; exact Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hj2_mem : (pairOf j).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
            rw [← hM3]; exact Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hj1_eq : (pairOf j).1 = σ₂ := by
            rcases Finset.mem_insert.mp hj1_mem with h | h'
            · exact absurd (h ▸ (hPairMem j).1) hσ₀_notI
            · rcases Finset.mem_insert.mp h' with h | h''
              · exact absurd (h ▸ (hPairMem j).1) hσ₁_notI
              · exact Finset.mem_singleton.mp h''
          rcases Finset.mem_insert.mp hj2_mem with h2 | h2'
          · rw [← hMkPair j hj1_eq h2 h₁]; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h2' with h2 | h2''
            · rw [← hMkPair j hj1_eq h2 h₂]; simp
            · exact absurd ((Finset.mem_singleton.mp h2'') ▸ hσ₂_I0) (hPairMem j).2.2.1
        exact Finset.eq_of_subset_of_card_le he_sub
          (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
      · 
        have hσ₁_I0 : σ₁ ∈ I₀ := Finset.mem_sdiff.mpr ⟨hσ₁_disk, hσ₁_bdry⟩
        have h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K tris_D :=
          (hMidMemIff σ₁ σ₀).mpr ⟨hσ₁_I0, hσ₀_comb, hσ₀_notI, Or.inr h01⟩
        have h₂ : (σ₂, σ₀) ∈ sdMidpointFinset K tris_D :=
          (hMidMemIff σ₂ σ₀).mpr ⟨hσ₂_I0, hσ₀_comb, hσ₀_notI, Or.inr (h01.trans h12)⟩
        right
        refine ⟨h₁, h₂, hσ₁_I0, ?_⟩
        have he_sub : e_S ⊆ {mkMid σ₁ σ₀ h₁, mkMid σ₂ σ₀ h₂} := by
          intro j hj
          have hj1_mem : (pairOf j).1 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
            rw [← hM3]; exact Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hj2_mem : (pairOf j).2 ∈ ({σ₀, σ₁, σ₂} : Finset _) := by
            rw [← hM3]; exact Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
          have hj2_eq : (pairOf j).2 = σ₀ := by
            rcases Finset.mem_insert.mp hj2_mem with h | h'
            · exact h
            · rcases Finset.mem_insert.mp h' with h | h''
              · exact absurd (h ▸ hσ₁_I0) (hPairMem j).2.2.1
              · exact absurd ((Finset.mem_singleton.mp h'') ▸ hσ₂_I0) (hPairMem j).2.2.1
          rcases Finset.mem_insert.mp hj1_mem with h1 | h1'
          · exact absurd (h1 ▸ (hPairMem j).1) hσ₀_notI
          · rcases Finset.mem_insert.mp h1' with h1 | h1''
            · rw [← hMkPair j h1 hj2_eq h₁]; exact Finset.mem_insert_self _ _
            · rw [← hMkPair j (Finset.mem_singleton.mp h1'') hj2_eq h₂]; simp
        exact Finset.eq_of_subset_of_card_le he_sub
          (le_trans (Finset.card_insert_le _ _) (by simp [he2]))
    · 
      rintro ⟨σ₀, σ₁, f, hf_D, _, hc0, hc1, h01, h1f, hType⟩
      obtain ⟨hf3, hTetLen1⟩ := hFaces f hf_D
      have h3card : ({σ₀, σ₁, f} : Finset _).card = 3 := hCard3OfCards σ₀ σ₁ f hc0 hc1 hf3
      have heProps : e_S.card = 2 ∧ comp e_S = {σ₀, σ₁, f} := by
        rcases hType with ⟨h₁, h₂, _, rfl⟩ | ⟨h₁, h₂, _, rfl⟩
        · change ({mkMid f σ₀ h₁, mkMid f σ₁ h₂} : Finset (Fin N_S)).card = 2 ∧
            comp {mkMid f σ₀ h₁, mkMid f σ₁ h₂} = {σ₀, σ₁, f}
          have hm_ne : mkMid f σ₀ h₁ ≠ mkMid f σ₁ h₂ := fun h => by
            have hp := congrArg pairOf h
            rw [hPairMk, hPairMk] at hp
            have h01_eq : σ₀ = σ₁ := (Prod.mk.inj hp).2
            rw [h01_eq] at hc0; omega
          refine ⟨Finset.card_pair hm_ne, ?_⟩
          rw [hCompPair, hPairMk, hPairMk]
          ext s
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        · change ({mkMid σ₁ σ₀ h₁, mkMid f σ₀ h₂} : Finset (Fin N_S)).card = 2 ∧
            comp {mkMid σ₁ σ₀ h₁, mkMid f σ₀ h₂} = {σ₀, σ₁, f}
          have hm_ne : mkMid σ₁ σ₀ h₁ ≠ mkMid f σ₀ h₂ := fun h => by
            have hp := congrArg pairOf h
            rw [hPairMk, hPairMk] at hp
            have h1f_eq : σ₁ = f := (Prod.mk.inj hp).1
            rw [h1f_eq] at hc1; omega
          refine ⟨Finset.card_pair hm_ne, ?_⟩
          rw [hCompPair, hPairMk, hPairMk]
          ext s
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
      rcases heProps with ⟨he2, hCompEq⟩
      have hce3 : (comp e_S).card = 3 := hCompEq ▸ h3card
      have hLen1 : (tris_S.filter (fun T => decide (e_S ⊆ T))).length = 1 := by
        rw [hCount3 e_S he2 hce3, hCompEq,
            hCardExt4 σ₀ σ₁ f hc0 hc1 hf3 h01 h1f, hTetLen1]
      have hHasTri : ∃ T₀ ∈ tris_S, e_S ⊆ T₀ := by
        cases hL : tris_S.filter (fun T => decide (e_S ⊆ T)) with
        | nil => rw [hL] at hLen1; simp at hLen1
        | cons T₀ rest =>
          have hT₀ : T₀ ∈ tris_S.filter (fun T => decide (e_S ⊆ T)) := by
            rw [hL]; exact List.mem_cons_self
          rcases List.mem_filter.mp hT₀ with ⟨hT₀_mem, hdec⟩
          exact ⟨T₀, hT₀_mem, of_decide_eq_true hdec⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, hHasTri⟩, hLen1⟩

  
  exact ⟨hBdryEdges, hNe, hNodup, hCard3, hEdgeDeg⟩


theorem slice_vertex_links_disk_props : ∀ (M : Set R3) (K : CombMan3) (tris_D : List (Finset (Fin K.n))),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      SliceBdryEdgesSpec K tris_D →
      (∀ f ∈ sliceTris K tris_D, f.card = 3) →
      (∀ e ∈ surf2Edges (sliceN K tris_D) (sliceTris K tris_D),
        ((sliceTris K tris_D).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((sliceTris K tris_D).filter (fun f => decide (e ⊆ f))).length = 2) →
      ∀ v ∈ surf2Verts (sliceN K tris_D) (sliceTris K tris_D),
        let N_S := sliceN K tris_D
        let tris_S := sliceTris K tris_D
        let lkEdges := (tris_S.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro M K tris_D hValid hFaces hDisk hSpec hCard3 hEdgeDeg
  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (K.pos t.2.1 - K.pos t.1)
        (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) :=
      hValid.2.2.2.1 t ht
    have h0_apply : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
    have hne01 : t.1 ≠ t.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]; simp only [det3Vec, h0_apply]; ring
      linarith
    have hne02 : t.1 ≠ t.2.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]; simp only [det3Vec, h0_apply]; ring
      linarith
    have hne03 : t.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]; simp only [det3Vec, h0_apply]; ring
      linarith
    have hne12 : t.2.1 ≠ t.2.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    have hne13 : t.2.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    have hne23 : t.2.2.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]),
        Finset.card_singleton]
  have hSsubOfCard : ∀ {α : Type} {s t : Finset α}, s ⊆ t → s.card < t.card → s ⊂ t := by
    intro α s t hsub hlt
    rw [Finset.ssubset_def]
    exact ⟨hsub, fun hts => Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Finset.card_le_card hts))⟩
  have hMem3_0 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ : α),
      x₀ ∈ ({x₀, x₁, x₂} : Finset α) := fun _ _ _ => Finset.mem_insert_self _ _
  have hMem3_1 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ : α),
      x₁ ∈ ({x₀, x₁, x₂} : Finset α) :=
    fun _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMem3_2 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ : α),
      x₂ ∈ ({x₀, x₁, x₂} : Finset α) :=
    fun _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hMem4_0 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      x₀ ∈ ({x₀, x₁, x₂, x₃} : Finset α) := fun _ _ _ _ => Finset.mem_insert_self _ _
  have hMem4_1 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      x₁ ∈ ({x₀, x₁, x₂, x₃} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMem4_2 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      x₂ ∈ ({x₀, x₁, x₂, x₃} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hMem4_3 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      x₃ ∈ ({x₀, x₁, x₂, x₃} : Finset α) :=
    fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hMem3Cases : ∀ {α : Type} [DecidableEq α] {u x₀ x₁ x₂ : α},
      u ∈ ({x₀, x₁, x₂} : Finset α) → u = x₀ ∨ u = x₁ ∨ u = x₂ := by
    intro α _ u x₀ x₁ x₂ h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))
  have hMem4Cases : ∀ {α : Type} [DecidableEq α] {u x₀ x₁ x₂ x₃ : α},
      u ∈ ({x₀, x₁, x₂, x₃} : Finset α) → u = x₀ ∨ u = x₁ ∨ u = x₂ ∨ u = x₃ := by
    intro α _ u x₀ x₁ x₂ x₃ h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (hMem3Cases h)
  have hNotMem2 : ∀ {α : Type} [DecidableEq α] {x a b : α},
      x ≠ a → x ≠ b → x ∉ ({a, b} : Finset α) := by
    intro α _ x a b hxa hxb hm
    rcases Finset.mem_insert.mp hm with rfl | hb
    · exact hxa rfl
    · exact hxb (Finset.mem_singleton.mp hb)
  have hSub2OfMem : ∀ {α : Type} [DecidableEq α] {a b : α} {S : Finset α},
      a ∈ S → b ∈ S → ({a, b} : Finset α) ⊆ S :=
    fun ha hb => Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hPerm_2013 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₂, x₀, x₁, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hPerm_1023 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₁, x₀, x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hPerm_1203 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₁, x₂, x₀, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hPerm_0213 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α) = {x₀, x₂, x₁, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let I₀ : Finset (Finset (Fin K.n)) := sdIntVerts K.n tris_D
  have hDiskTriProps : ∀ f ∈ tris_D,
      f.card = 3 ∧ f ∈ I₀ ∧ (∃ t ∈ K.tets, f ⊆ tetFinset t) := by
    intro f hf
    have hc3 : f.card = 3 := hDisk.2.2.1 f hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    have hHasTet : ∃ t ∈ K.tets, f ⊆ tetFinset t := by
      have hlen := (hFaces f hf).2
      cases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
      | nil => rw [hL] at hlen; simp at hlen
      | cons t rest =>
        have ht : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht
        exact ⟨t, ht.1, of_decide_eq_true ht.2⟩
    have hf_disk : f ∈ sdDiskVerts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne, f, hf, Finset.Subset.refl f⟩
    have hf_not_bdry : f ∉ sdBdryVerts K.n tris_D := by
      intro hbd
      rcases (Finset.mem_filter.mp hbd).2 with ⟨_, e, he_bd, hf_sub_e⟩
      have he_ed : e ∈ surf2Edges K.n tris_D := (Finset.mem_filter.mp he_bd).1
      have he2 : e.card = 2 := (Finset.mem_filter.mp he_ed).2.1
      have hle : f.card ≤ e.card := Finset.card_le_card hf_sub_e
      omega
    exact ⟨hc3, Finset.mem_sdiff.mpr ⟨hf_disk, hf_not_bdry⟩, hHasTet⟩
  let flagSet : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
      Finset (Finset (Fin K.n)) :=
    fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
  have hFlagCards : ∀ fl ∈ sliceFlagsFinset K,
      fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 := by
    rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨h0_ne, h01, h12, h23, h3_mem⟩
    dsimp only at h0_ne h01 h12 h23 h3_mem
    rcases List.mem_map.mp h3_mem with ⟨t, ht, ht_eq⟩
    have hc3 : σ₃.card = 4 := ht_eq ▸ hTetCard4 t ht
    have hc0_ge : 1 ≤ σ₀.card := Finset.one_le_card.mpr h0_ne
    have hlt01 : σ₀.card < σ₁.card := Finset.card_lt_card h01
    have hlt12 : σ₁.card < σ₂.card := Finset.card_lt_card h12
    have hlt23 : σ₂.card < σ₃.card := Finset.card_lt_card h23
    dsimp only
    omega
  have hSlotEq : ∀ fl ∈ sliceFlagsFinset K, ∀ s ∈ flagSet fl,
      (s.card = 1 → s = fl.1) ∧
      (s.card = 2 → s = fl.2.1) ∧
      (s.card = 3 → s = fl.2.2.1) ∧
      (s.card = 4 → s = fl.2.2.2) := by
    intro fl hfl s hs
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hFlagCards fl hfl
    have hmem : s = fl.1 ∨ s = fl.2.1 ∨ s = fl.2.2.1 ∨ s = fl.2.2.2 := by
      simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hs
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;>
      rcases hmem with h | h | h | h <;> rw [h] at hc ⊢ <;> first | rfl | omega
  have hMkFlag : ∀ (s₀ s₁ s₂ s₃ : Finset (Fin K.n)),
      s₀.card = 1 → s₀ ⊂ s₁ → s₁ ⊂ s₂ → s₂ ⊂ s₃ → s₃ ∈ K.tets.map tetFinset →
      (s₀, s₁, s₂, s₃) ∈ sliceFlagsFinset K := by
    intro s₀ s₁ s₂ s₃ hc0 h01 h12 h23 h3
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mp (show 0 < s₀.card by omega), h01, h12, h23, h3⟩
  
  have hFlagPairConn : ∀ (τ₀ τ₁ : Finset (Fin K.n)), τ₀ ⊂ τ₁ →
      ∀ fl₁ ∈ sliceFlagsFinset K, ∀ fl₂ ∈ sliceFlagsFinset K,
      {τ₀, τ₁} ⊆ flagSet fl₁ →
      {τ₀, τ₁} ⊆ flagSet fl₂ →
      ∀ z₁ ∈ flagSet fl₁ \ {τ₀, τ₁}, ∀ z₂ ∈ flagSet fl₂ \ {τ₀, τ₁},
      Relation.ReflTransGen
        (fun x y => ∃ fl ∈ sliceFlagsFinset K,
          {τ₀, τ₁} ⊆ flagSet fl ∧ x ∈ flagSet fl \ {τ₀, τ₁} ∧ y ∈ flagSet fl \ {τ₀, τ₁})
        z₁ z₂ := by
    intro τ₀ τ₁ hτ01 fl₁ hfl₁ fl₂ hfl₂ hsub₁ hsub₂ z₁ hz₁ z₂ hz₂
    let R_flag : Finset (Fin K.n) → Finset (Fin K.n) → Prop :=
      fun x y => ∃ fl ∈ sliceFlagsFinset K,
        {τ₀, τ₁} ⊆ flagSet fl ∧ x ∈ flagSet fl \ {τ₀, τ₁} ∧ y ∈ flagSet fl \ {τ₀, τ₁}
    change Relation.ReflTransGen R_flag z₁ z₂
    have hSymm : ∀ {x y}, Relation.ReflTransGen R_flag x y → Relation.ReflTransGen R_flag y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨fl, hfl, hs, h1, h2⟩
        exact Relation.ReflTransGen.head ⟨fl, hfl, hs, h2, h1⟩ ih
    have hStepCard : ∀ fl ∈ sliceFlagsFinset K,
        τ₀ ∈ flagSet fl → τ₁ ∈ flagSet fl →
        ∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl,
        x.card ≠ τ₀.card → x.card ≠ τ₁.card →
        y.card ≠ τ₀.card → y.card ≠ τ₁.card →
        Relation.ReflTransGen R_flag x y := by
      intro fl hfl h0 h1 x hx y hy hx0 hx1 hy0 hy1
      have hsub : {τ₀, τ₁} ⊆ flagSet fl :=
        Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
      have hx_not : x ∉ ({τ₀, τ₁} : Finset (Finset (Fin K.n))) := by
        intro h; rcases Finset.mem_insert.mp h with h' | h'
        · rw [h'] at hx0; exact hx0 rfl
        · rw [Finset.mem_singleton.mp h'] at hx1; exact hx1 rfl
      have hy_not : y ∉ ({τ₀, τ₁} : Finset (Finset (Fin K.n))) := by
        intro h; rcases Finset.mem_insert.mp h with h' | h'
        · rw [h'] at hy0; exact hy0 rfl
        · rw [Finset.mem_singleton.mp h'] at hy1; exact hy1 rfl
      exact Relation.ReflTransGen.single ⟨fl, hfl, hsub,
        Finset.mem_sdiff.mpr ⟨hx, hx_not⟩, Finset.mem_sdiff.mpr ⟨hy, hy_not⟩⟩
    rcases fl₁ with ⟨a₀, a₁, a₂, a₃⟩
    rcases fl₂ with ⟨b₀, b₁, b₂, b₃⟩
    have hτ₀_1 : τ₀ ∈ flagSet (a₀, a₁, a₂, a₃) := hsub₁ (Finset.mem_insert_self _ _)
    have hτ₁_1 : τ₁ ∈ flagSet (a₀, a₁, a₂, a₃) :=
      hsub₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hτ₀_2 : τ₀ ∈ flagSet (b₀, b₁, b₂, b₃) := hsub₂ (Finset.mem_insert_self _ _)
    have hτ₁_2 : τ₁ ∈ flagSet (b₀, b₁, b₂, b₃) :=
      hsub₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨hca0, hca1, hca2, hca3⟩ := hFlagCards (a₀, a₁, a₂, a₃) hfl₁
    obtain ⟨hcb0, hcb1, hcb2, hcb3⟩ := hFlagCards (b₀, b₁, b₂, b₃) hfl₂
    dsimp only at hca0 hca1 hca2 hca3 hcb0 hcb1 hcb2 hcb3
    have hτ_lt : τ₀.card < τ₁.card := Finset.card_lt_card hτ01
    have hτ₀_bds : 1 ≤ τ₀.card ∧ τ₀.card ≤ 4 := by
      have hm : τ₀ = a₀ ∨ τ₀ = a₁ ∨ τ₀ = a₂ ∨ τ₀ = a₃ := by
        simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hτ₀_1
      rcases hm with h | h | h | h <;> (rw [h]; omega)
    have hτ₁_bds : 1 ≤ τ₁.card ∧ τ₁.card ≤ 4 := by
      have hm : τ₁ = a₀ ∨ τ₁ = a₁ ∨ τ₁ = a₂ ∨ τ₁ = a₃ := by
        simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hτ₁_1
      rcases hm with h | h | h | h <;> (rw [h]; omega)
    have h6Cases :
        (τ₀.card = 2 ∧ τ₁.card = 4) ∨
        (τ₀.card = 1 ∧ τ₁.card = 3) ∨
        (τ₀.card = 2 ∧ τ₁.card = 3) ∨
        (τ₀.card = 1 ∧ τ₁.card = 4) ∨
        (τ₀.card = 3 ∧ τ₁.card = 4) ∨
        (τ₀.card = 1 ∧ τ₁.card = 2) := by omega
    rcases (Finset.mem_filter.mp hfl₁).2 with ⟨_, ha01, ha12, ha23, ha3_mem⟩
    rcases (Finset.mem_filter.mp hfl₂).2 with ⟨_, hb01, hb12, hb23, hb3_mem⟩
    dsimp only at ha01 ha12 ha23 ha3_mem hb01 hb12 hb23 hb3_mem
    have hz₁_mem : (z₁ = a₀ ∨ z₁ = a₁ ∨ z₁ = a₂ ∨ z₁ = a₃) ∧ z₁ ≠ τ₀ ∧ z₁ ≠ τ₁ := by
      rcases Finset.mem_sdiff.mp hz₁ with ⟨hm, hn⟩
      exact ⟨by simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hm,
        fun h => hn (h ▸ Finset.mem_insert_self _ _),
        fun h => hn (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hz₂_mem : (z₂ = b₀ ∨ z₂ = b₁ ∨ z₂ = b₂ ∨ z₂ = b₃) ∧ z₂ ≠ τ₀ ∧ z₂ ≠ τ₁ := by
      rcases Finset.mem_sdiff.mp hz₂ with ⟨hm, hn⟩
      exact ⟨by simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hm,
        fun h => hn (h ▸ Finset.mem_insert_self _ _),
        fun h => hn (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rcases h6Cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · 
      have ha1_eq : a₁ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).2.1 hc0).symm
      have ha3_eq : a₃ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.2.2 hc1).symm
      have hb1_eq : b₁ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).2.1 hc0).symm
      have hb3_eq : b₃ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.2.2 hc1).symm
      simp only [ha1_eq, ha3_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb1_eq, hb3_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      have hBase : Relation.ReflTransGen R_flag a₀ a₂ :=
        hStepCard (a₀, τ₀, a₂, τ₁) hfl₁ (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)
          a₀ (hMem4_0 _ _ _ _) a₂ (hMem4_2 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
      have hZ1 : Relation.ReflTransGen R_flag z₁ a₂ := by
        rcases hz₁_mem.1 with h | h | h | h
        · rw [h]; exact hBase
        · exact absurd h hz₁_mem.2.1
        · rw [h]
        · exact absurd h hz₁_mem.2.2
      have hZ2 : Relation.ReflTransGen R_flag z₂ a₂ := by
        rcases hz₂_mem.1 with h | h | h | h
        · rw [h]
          have hfl' := hMkFlag b₀ τ₀ a₂ τ₁ hcb0 hb01 ha12 ha23 ha3_mem
          exact hStepCard _ hfl' (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)
            b₀ (hMem4_0 _ _ _ _) a₂ (hMem4_2 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₂_mem.2.1
        · rw [h]
          have hfl' := hMkFlag a₀ τ₀ b₂ τ₁ hca0 ha01 hb12 hb23 ha3_mem
          have hStep := hStepCard _ hfl' (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)
            b₂ (hMem4_2 _ _ _ _) a₀ (hMem4_0 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
          exact Relation.ReflTransGen.trans hStep hBase
        · exact absurd h hz₂_mem.2.2
      exact Relation.ReflTransGen.trans hZ1 (hSymm hZ2)
    · 
      have ha0_eq : a₀ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).1 hc0).symm
      have ha2_eq : a₂ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.2.1 hc1).symm
      have hb0_eq : b₀ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).1 hc0).symm
      have hb2_eq : b₂ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.2.1 hc1).symm
      simp only [ha0_eq, ha2_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb0_eq, hb2_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      have hBase : Relation.ReflTransGen R_flag a₁ a₃ :=
        hStepCard (τ₀, a₁, τ₁, a₃) hfl₁ (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _)
          a₁ (hMem4_1 _ _ _ _) a₃ (hMem4_3 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
      have hZ1 : Relation.ReflTransGen R_flag z₁ a₃ := by
        rcases hz₁_mem.1 with h | h | h | h
        · exact absurd h hz₁_mem.2.1
        · rw [h]; exact hBase
        · exact absurd h hz₁_mem.2.2
        · rw [h]
      have hZ2 : Relation.ReflTransGen R_flag z₂ a₃ := by
        rcases hz₂_mem.1 with h | h | h | h
        · exact absurd h hz₂_mem.2.1
        · rw [h]
          have hfl' := hMkFlag τ₀ b₁ τ₁ a₃ hc0 hb01 hb12 ha23 ha3_mem
          exact hStepCard _ hfl' (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _)
            b₁ (hMem4_1 _ _ _ _) a₃ (hMem4_3 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₂_mem.2.2
        · rw [h]
          have hfl' := hMkFlag τ₀ a₁ τ₁ b₃ hc0 ha01 ha12 hb23 hb3_mem
          have hStep := hStepCard _ hfl' (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _)
            b₃ (hMem4_3 _ _ _ _) a₁ (hMem4_1 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
          exact Relation.ReflTransGen.trans hStep hBase
      exact Relation.ReflTransGen.trans hZ1 (hSymm hZ2)
    · 
      have ha1_eq : a₁ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).2.1 hc0).symm
      have ha2_eq : a₂ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.2.1 hc1).symm
      have hb1_eq : b₁ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).2.1 hc0).symm
      have hb2_eq : b₂ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.2.1 hc1).symm
      simp only [ha1_eq, ha2_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb1_eq, hb2_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      have hBase : Relation.ReflTransGen R_flag a₀ a₃ :=
        hStepCard (a₀, τ₀, τ₁, a₃) hfl₁ (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)
          a₀ (hMem4_0 _ _ _ _) a₃ (hMem4_3 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
      have hZ1 : Relation.ReflTransGen R_flag z₁ a₃ := by
        rcases hz₁_mem.1 with h | h | h | h
        · rw [h]; exact hBase
        · exact absurd h hz₁_mem.2.1
        · exact absurd h hz₁_mem.2.2
        · rw [h]
      have hZ2 : Relation.ReflTransGen R_flag z₂ a₃ := by
        rcases hz₂_mem.1 with h | h | h | h
        · rw [h]
          have hfl' := hMkFlag b₀ τ₀ τ₁ a₃ hcb0 hb01 ha12 ha23 ha3_mem
          exact hStepCard _ hfl' (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)
            b₀ (hMem4_0 _ _ _ _) a₃ (hMem4_3 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₂_mem.2.1
        · exact absurd h hz₂_mem.2.2
        · rw [h]
          have hfl' := hMkFlag a₀ τ₀ τ₁ b₃ hca0 ha01 hb12 hb23 hb3_mem
          have hStep := hStepCard _ hfl' (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)
            b₃ (hMem4_3 _ _ _ _) a₀ (hMem4_0 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
          exact Relation.ReflTransGen.trans hStep hBase
      exact Relation.ReflTransGen.trans hZ1 (hSymm hZ2)
    · 
      have ha0_eq : a₀ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).1 hc0).symm
      have ha3_eq : a₃ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.2.2 hc1).symm
      have hb0_eq : b₀ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).1 hc0).symm
      have hb3_eq : b₃ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.2.2 hc1).symm
      simp only [ha0_eq, ha3_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb0_eq, hb3_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      have hZ1 : Relation.ReflTransGen R_flag z₁ a₁ := by
        rcases hz₁_mem.1 with h | h | h | h
        · exact absurd h hz₁_mem.2.1
        · rw [h]
        · rw [h]
          exact hStepCard (τ₀, a₁, a₂, τ₁) hfl₁ (hMem4_0 _ _ _ _) (hMem4_3 _ _ _ _)
            a₂ (hMem4_2 _ _ _ _) a₁ (hMem4_1 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₁_mem.2.2
      have hZ2 : Relation.ReflTransGen R_flag z₂ b₁ := by
        rcases hz₂_mem.1 with h | h | h | h
        · exact absurd h hz₂_mem.2.1
        · rw [h]
        · rw [h]
          exact hStepCard (τ₀, b₁, b₂, τ₁) hfl₂ (hMem4_0 _ _ _ _) (hMem4_3 _ _ _ _)
            b₂ (hMem4_2 _ _ _ _) b₁ (hMem4_1 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₂_mem.2.2
      have hMid : Relation.ReflTransGen R_flag a₁ b₁ := by
        by_cases hEq : a₁ = b₁
        · rw [hEq]
        · let g := a₁ ∪ b₁
          have hIntGe1 : 1 ≤ (a₁ ∩ b₁).card :=
            hc0 ▸ Finset.card_le_card (Finset.subset_inter ha01.1 hb01.1)
          have hIntLt2 : (a₁ ∩ b₁).card < 2 := by
            by_contra hge
            have h1 : a₁ ∩ b₁ = a₁ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2 : a₁ ∩ b₁ = b₁ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hEq (h1.symm.trans h2)
          have hg3 : g.card = 3 := by
            have hcu := Finset.card_union_add_card_inter a₁ b₁
            dsimp only [g]
            omega
          have ha1_sub_τ1 : a₁ ⊆ τ₁ := (ssubset_trans ha12 ha23).1
          have hb1_sub_τ1 : b₁ ⊆ τ₁ := (ssubset_trans hb12 hb23).1
          have hg_ssub : g ⊂ τ₁ :=
            hSsubOfCard (Finset.union_subset ha1_sub_τ1 hb1_sub_τ1 : g ⊆ τ₁) (by omega)
          have hfl_a := hMkFlag τ₀ a₁ g τ₁ hc0 ha01
            (hSsubOfCard (Finset.subset_union_left : a₁ ⊆ g) (by omega)) hg_ssub ha3_mem
          have hfl_b := hMkFlag τ₀ b₁ g τ₁ hc0 hb01
            (hSsubOfCard (Finset.subset_union_right : b₁ ⊆ g) (by omega)) hg_ssub ha3_mem
          exact Relation.ReflTransGen.trans
            (hStepCard _ hfl_a (hMem4_0 _ _ _ _) (hMem4_3 _ _ _ _)
              a₁ (hMem4_1 _ _ _ _) g (hMem4_2 _ _ _ _) (by omega) (by omega) (by omega) (by omega))
            (hStepCard _ hfl_b (hMem4_0 _ _ _ _) (hMem4_3 _ _ _ _)
              g (hMem4_2 _ _ _ _) b₁ (hMem4_1 _ _ _ _) (by omega) (by omega) (by omega) (by omega))
      exact Relation.ReflTransGen.trans hZ1 (Relation.ReflTransGen.trans hMid (hSymm hZ2))
    · 
      have ha2_eq : a₂ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).2.2.1 hc0).symm
      have ha3_eq : a₃ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.2.2 hc1).symm
      have hb2_eq : b₂ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).2.2.1 hc0).symm
      have hb3_eq : b₃ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.2.2 hc1).symm
      simp only [ha2_eq, ha3_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb2_eq, hb3_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      have hZ1 : Relation.ReflTransGen R_flag z₁ a₀ := by
        rcases hz₁_mem.1 with h | h | h | h
        · rw [h]
        · rw [h]
          exact hStepCard (a₀, a₁, τ₀, τ₁) hfl₁ (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)
            a₁ (hMem4_1 _ _ _ _) a₀ (hMem4_0 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₁_mem.2.1
        · exact absurd h hz₁_mem.2.2
      have hZ2 : Relation.ReflTransGen R_flag z₂ b₀ := by
        rcases hz₂_mem.1 with h | h | h | h
        · rw [h]
        · rw [h]
          exact hStepCard (b₀, b₁, τ₀, τ₁) hfl₂ (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)
            b₁ (hMem4_1 _ _ _ _) b₀ (hMem4_0 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
        · exact absurd h hz₂_mem.2.1
        · exact absurd h hz₂_mem.2.2
      have hMid : Relation.ReflTransGen R_flag a₀ b₀ := by
        by_cases hEq : a₀ = b₀
        · rw [hEq]
        · let e := a₀ ∪ b₀
          have hIntEq0 : (a₀ ∩ b₀).card = 0 := by
            have hle1 : (a₀ ∩ b₀).card ≤ 1 := hca0 ▸ Finset.card_le_card Finset.inter_subset_left
            by_contra hne0
            have h1 : a₀ ∩ b₀ = a₀ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2 : a₀ ∩ b₀ = b₀ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hEq (h1.symm.trans h2)
          have he2 : e.card = 2 := by
            have hcu := Finset.card_union_add_card_inter a₀ b₀
            dsimp only [e]
            omega
          have ha0_sub_τ0 : a₀ ⊆ τ₀ := (ssubset_trans ha01 ha12).1
          have hb0_sub_τ0 : b₀ ⊆ τ₀ := (ssubset_trans hb01 hb12).1
          have he_ssub : e ⊂ τ₀ :=
            hSsubOfCard (Finset.union_subset ha0_sub_τ0 hb0_sub_τ0 : e ⊆ τ₀) (by omega)
          have hfl_a := hMkFlag a₀ e τ₀ τ₁ hca0
            (hSsubOfCard (Finset.subset_union_left : a₀ ⊆ e) (by omega)) he_ssub ha23 ha3_mem
          have hfl_b := hMkFlag b₀ e τ₀ τ₁ hcb0
            (hSsubOfCard (Finset.subset_union_right : b₀ ⊆ e) (by omega)) he_ssub ha23 ha3_mem
          exact Relation.ReflTransGen.trans
            (hStepCard _ hfl_a (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)
              a₀ (hMem4_0 _ _ _ _) e (hMem4_1 _ _ _ _) (by omega) (by omega) (by omega) (by omega))
            (hStepCard _ hfl_b (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)
              e (hMem4_1 _ _ _ _) b₀ (hMem4_0 _ _ _ _) (by omega) (by omega) (by omega) (by omega))
      exact Relation.ReflTransGen.trans hZ1 (Relation.ReflTransGen.trans hMid (hSymm hZ2))
    · 
      have ha0_eq : a₀ = τ₀ := ((hSlotEq _ hfl₁ τ₀ hτ₀_1).1 hc0).symm
      have ha1_eq : a₁ = τ₁ := ((hSlotEq _ hfl₁ τ₁ hτ₁_1).2.1 hc1).symm
      have hb0_eq : b₀ = τ₀ := ((hSlotEq _ hfl₂ τ₀ hτ₀_2).1 hc0).symm
      have hb1_eq : b₁ = τ₁ := ((hSlotEq _ hfl₂ τ₁ hτ₁_2).2.1 hc1).symm
      simp only [ha0_eq, ha1_eq] at hfl₁ ha01 ha12 ha23 ha3_mem hz₁_mem
      simp only [hb0_eq, hb1_eq] at hfl₂ hb01 hb12 hb23 hb3_mem hz₂_mem
      rcases List.mem_map.mp ha3_mem with ⟨t_a, ht_a, ht_a_eq⟩
      have hτ₁_simp : K.isSimplexOf τ₁ :=
        ⟨Finset.card_pos.mp (show 0 < τ₁.card by omega), t_a, ht_a,
          by rw [ht_a_eq]; exact (ssubset_trans ha12 ha23).1⟩
      let lkEdges_e := (K.tets.filter (fun t => decide (τ₁ ⊆ tetFinset t))).map
        (fun t => tetFinset t \ τ₁)
      let lkVerts_e := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_e, u ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e :=
        (hValid.2.2.2.2.2.2.1 τ₁ hc1 hτ₁_simp).1
      have hEdgeStep : ∀ {w₁ w₂ : Fin K.n},
          (∃ s ∈ lkEdges_e, w₁ ∈ s ∧ w₂ ∈ s) →
          Relation.ReflTransGen R_flag (insert w₁ τ₁) (insert w₂ τ₁) := by
        rintro w₁ w₂ ⟨s, hs_mem, hw₁, hw₂⟩
        rcases List.mem_map.mp hs_mem with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hτ₁_t_b⟩
        have hτ₁_t : τ₁ ⊆ tetFinset t := of_decide_eq_true hτ₁_t_b
        have ht4 : (tetFinset t).card = 4 := hTetCard4 t ht
        have ht_map : tetFinset t ∈ K.tets.map tetFinset := List.mem_map.mpr ⟨t, ht, rfl⟩
        rcases Finset.mem_sdiff.mp hw₁ with ⟨hw₁_t, hw₁_ne⟩
        rcases Finset.mem_sdiff.mp hw₂ with ⟨hw₂_t, hw₂_ne⟩
        have hc_ins1 : (insert w₁ τ₁).card = 3 := by
          rw [Finset.card_insert_of_notMem hw₁_ne, hc1]
        have hc_ins2 : (insert w₂ τ₁).card = 3 := by
          rw [Finset.card_insert_of_notMem hw₂_ne, hc1]
        have hfl_w1 := hMkFlag τ₀ τ₁ (insert w₁ τ₁) (tetFinset t) hc0 ha01
          (hSsubOfCard (Finset.subset_insert w₁ τ₁) (by omega))
          (hSsubOfCard (Finset.insert_subset_iff.mpr ⟨hw₁_t, hτ₁_t⟩) (by omega)) ht_map
        have hfl_w2 := hMkFlag τ₀ τ₁ (insert w₂ τ₁) (tetFinset t) hc0 ha01
          (hSsubOfCard (Finset.subset_insert w₂ τ₁) (by omega))
          (hSsubOfCard (Finset.insert_subset_iff.mpr ⟨hw₂_t, hτ₁_t⟩) (by omega)) ht_map
        exact Relation.ReflTransGen.trans
          (hStepCard _ hfl_w1 (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _)
            (insert w₁ τ₁) (hMem4_2 _ _ _ _) (tetFinset t) (hMem4_3 _ _ _ _)
            (by omega) (by omega) (by omega) (by omega))
          (hStepCard _ hfl_w2 (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _)
            (tetFinset t) (hMem4_3 _ _ _ _) (insert w₂ τ₁) (hMem4_2 _ _ _ _)
            (by omega) (by omega) (by omega) (by omega))
      have hWalkLift : ∀ {w₁ w₂ : Fin K.n},
          Relation.ReflTransGen (fun u v => ∃ s ∈ lkEdges_e, u ∈ s ∧ v ∈ s) w₁ w₂ →
          Relation.ReflTransGen R_flag (insert w₁ τ₁) (insert w₂ τ₁) := by
        intro w₁ w₂ hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact Relation.ReflTransGen.trans ih (hEdgeStep hbc)
      have hExtract : ∀ (s₂ s₃ : Finset (Fin K.n))
          (hfl : (τ₀, τ₁, s₂, s₃) ∈ sliceFlagsFinset K) (z : Finset (Fin K.n)),
          (z = s₂ ∨ z = s₃) →
          ∃ w ∈ lkVerts_e, Relation.ReflTransGen R_flag z (insert w τ₁) := by
        intro s₂ s₃ hfl z hz_or
        obtain ⟨_, _, hs2_c3, hs3_c4⟩ := hFlagCards (τ₀, τ₁, s₂, s₃) hfl
        rcases (Finset.mem_filter.mp hfl).2 with ⟨_, _, h12_s, h23_s, hs3_mem⟩
        dsimp only at hs2_c3 hs3_c4 h12_s h23_s hs3_mem
        rcases List.mem_map.mp hs3_mem with ⟨t, ht, ht_eq⟩
        have hsdiff1 : (s₂ \ τ₁).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h12_s.1, hs2_c3, hc1]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hw_mem : w ∈ s₂ \ τ₁ := by rw [hw_eq]; exact Finset.mem_singleton_self w
        rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_s2, hw_not_τ1⟩
        have hins_eq : insert w τ₁ = s₂ :=
          Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hw_s2, h12_s.1⟩)
            (by rw [Finset.card_insert_of_notMem hw_not_τ1, hc1, hs2_c3])
        have hw_lk : w ∈ lkVerts_e := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ τ₁, ?_,
            Finset.mem_sdiff.mpr ⟨by rw [ht_eq]; exact h23_s.1 hw_s2, hw_not_τ1⟩⟩
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,
            decide_eq_true (by rw [ht_eq]; exact (ssubset_trans h12_s h23_s).1)⟩, rfl⟩
        refine ⟨w, hw_lk, ?_⟩
        rw [hins_eq]
        rcases hz_or with hz | hz
        · rw [hz]
        · rw [hz]
          exact hStepCard (τ₀, τ₁, s₂, s₃) hfl (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _)
            s₃ (hMem4_3 _ _ _ _) s₂ (hMem4_2 _ _ _ _) (by omega) (by omega) (by omega) (by omega)
      have hz1_or : z₁ = a₂ ∨ z₁ = a₃ := by
        rcases hz₁_mem.1 with h | h | h | h
        · exact absurd h hz₁_mem.2.1
        · exact absurd h hz₁_mem.2.2
        · exact Or.inl h
        · exact Or.inr h
      have hz2_or : z₂ = b₂ ∨ z₂ = b₃ := by
        rcases hz₂_mem.1 with h | h | h | h
        · exact absurd h hz₂_mem.2.1
        · exact absurd h hz₂_mem.2.2
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨w₁, hw₁, h1w⟩ := hExtract a₂ a₃ hfl₁ z₁ hz1_or
      obtain ⟨w₂, hw₂, h2w⟩ := hExtract b₂ b₃ hfl₂ z₂ hz2_or
      exact Relation.ReflTransGen.trans h1w
        (Relation.ReflTransGen.trans (hWalkLift (hConn_e.2 w₁ hw₁ w₂ hw₂)) (hSymm h2w))
  
  intro v hv
  let N_S := sliceN K tris_D
  let tris_S := sliceTris K tris_D
  let lkEdges := (tris_S.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
  change IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
  let sub_v := (sliceEquiv K tris_D).symm v
  obtain ⟨a, ha_def⟩ : ∃ a : Finset (Fin K.n), a = sub_v.1.1 := ⟨sub_v.1.1, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : Finset (Fin K.n), b = sub_v.1.2 := ⟨sub_v.1.2, rfl⟩
  have hab : (a, b) ∈ sdMidpointFinset K tris_D := by
    rw [ha_def, hb_def]; exact sub_v.2
  have hab_prod : a ∈ I₀ ∧ b ∈ combSimplices K \ I₀ :=
    Finset.mem_product.mp (Finset.mem_filter.mp hab).1
  have ha_I₀ : a ∈ I₀ := hab_prod.1
  have hb_comp : b ∈ combSimplices K := (Finset.mem_sdiff.mp hab_prod.2).1
  have hb_not_I₀ : b ∉ I₀ := (Finset.mem_sdiff.mp hab_prod.2).2
  have hab_cmp : a ⊂ b ∨ b ⊂ a := (Finset.mem_filter.mp hab).2
  obtain ⟨mkM, hMkM_def⟩ : ∃ mkM : Finset (Fin K.n) → Finset (Fin K.n) → Fin N_S,
      ∀ x y, mkM x y = if h : (x, y) ∈ sdMidpointFinset K tris_D then
        sliceEquiv K tris_D ⟨(x, y), h⟩ else v :=
    ⟨fun x y => if h : (x, y) ∈ sdMidpointFinset K tris_D then
      sliceEquiv K tris_D ⟨(x, y), h⟩ else v, fun _ _ => rfl⟩
  have hMkM_eq : ∀ {x y : Finset (Fin K.n)} (h : (x, y) ∈ sdMidpointFinset K tris_D),
      sliceEquiv K tris_D ⟨(x, y), h⟩ = mkM x y := by
    intro x y h; rw [hMkM_def, dif_pos h]
  have hMkM_ab : mkM a b = v := by
    rw [← hMkM_eq hab]
    have hsub_eq : (⟨(a, b), hab⟩ : ↥(sdMidpointFinset K tris_D)) = sub_v :=
      Subtype.ext (Prod.ext ha_def hb_def)
    rw [hsub_eq]
    exact Equiv.apply_symm_apply (sliceEquiv K tris_D) v
  have hMkM_inj : ∀ {x₁ y₁ x₂ y₂ : Finset (Fin K.n)},
      (x₁, y₁) ∈ sdMidpointFinset K tris_D →
      (x₂, y₂) ∈ sdMidpointFinset K tris_D →
      (mkM x₁ y₁ = mkM x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂
    rw [← hMkM_eq h₁, ← hMkM_eq h₂, (sliceEquiv K tris_D).injective.eq_iff,
        Subtype.mk.injEq, Prod.mk.injEq]
  have hMkM_eq_v : ∀ {x y : Finset (Fin K.n)},
      (x, y) ∈ sdMidpointFinset K tris_D → (mkM x y = v ↔ x = a ∧ y = b) := by
    intro x y hxy
    rw [← hMkM_ab]
    exact hMkM_inj hxy hab
  
  have hConnLk : IsSimpleGraphConn lkVerts lkEdges := by
    rcases (Finset.mem_filter.mp hv).2 with ⟨T₀, hT₀_mem, hv_T₀⟩
    have hT₀_sdiff_pos : 0 < (T₀ \ {v}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_T₀),
          hCard3 T₀ hT₀_mem, Finset.card_singleton]
      omega
    obtain ⟨u_init, hu_init⟩ := Finset.card_pos.mp hT₀_sdiff_pos
    have hLkNe : lkVerts.Nonempty := ⟨u_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      T₀ \ {v}, List.mem_map.mpr ⟨T₀, List.mem_filter.mpr ⟨hT₀_mem, decide_eq_true hv_T₀⟩, rfl⟩,
      hu_init⟩⟩
    let R_lk : Fin N_S → Fin N_S → Prop := fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
    have hLkSymm : ∀ {x y : Fin N_S},
        Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨s, hs, h1, h2⟩
        exact Relation.ReflTransGen.head ⟨s, hs, h2, h1⟩ ih
    have hLStep : ∀ {T : Finset (Fin N_S)} {x y : Fin N_S},
        T ∈ tris_S → v ∈ T → x ∈ T → y ∈ T → x ≠ v → y ≠ v →
        Relation.ReflTransGen R_lk x y := by
      intro T x y hT hvT hxT hyT hxv hyv
      refine Relation.ReflTransGen.single ⟨T \ {v},
        List.mem_map.mpr ⟨T, List.mem_filter.mpr ⟨hT, decide_eq_true hvT⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hxT, Finset.notMem_singleton.mpr hxv⟩,
        Finset.mem_sdiff.mpr ⟨hyT, Finset.notMem_singleton.mpr hyv⟩⟩
    have hTriOpt : ∀ {x₁ y₁ x₂ y₂ x₃ y₃ : Finset (Fin K.n)},
        (x₁, y₁) ∈ sdMidpointFinset K tris_D →
        (x₂, y₂) ∈ sdMidpointFinset K tris_D →
        (x₃, y₃) ∈ sdMidpointFinset K tris_D →
        sliceTriOpt K tris_D (x₁, y₁) (x₂, y₂) (x₃, y₃) =
          [{mkM x₁ y₁, mkM x₂ y₂, mkM x₃ y₃}] := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ h₁ h₂ h₃
      unfold sliceTriOpt slicePairOpt
      rw [dif_pos h₁, dif_pos h₂, dif_pos h₃, hMkM_eq h₁, hMkM_eq h₂, hMkM_eq h₃]
    have hFlagMid : ∀ fl ∈ sliceFlagsFinset K,
        ∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl,
        x ∈ I₀ → y ∉ I₀ → (x, y) ∈ sdMidpointFinset K tris_D := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl x hx y hy hx_in hy_out
      rcases (Finset.mem_filter.mp hfl).2 with ⟨h0_ne, h01, h12, h23, h3_mem⟩
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hFlagCards (σ₀, σ₁, σ₂, σ₃) hfl
      dsimp only at h0_ne h01 h12 h23 h3_mem hc0 hc1 hc2 hc3
      rcases List.mem_map.mp h3_mem with ⟨t, ht, ht_eq⟩
      have h02 := ssubset_trans h01 h12
      have h03 := ssubset_trans h02 h23
      have h13 := ssubset_trans h12 h23
      have hy_mem : y = σ₀ ∨ y = σ₁ ∨ y = σ₂ ∨ y = σ₃ := by
        simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hy
      have hx_mem : x = σ₀ ∨ x = σ₁ ∨ x = σ₂ ∨ x = σ₃ := by
        simpa only [flagSet, Finset.mem_insert, Finset.mem_singleton] using hx
      have hy_comp : y ∈ combSimplices K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, t, ht, ?_⟩
        · rcases hy_mem with rfl | rfl | rfl | rfl <;> exact Finset.card_pos.mp (by omega)
        · rw [ht_eq]
          rcases hy_mem with rfl | rfl | rfl | rfl
          · exact h03.1
          · exact h13.1
          · exact h23.1
          · exact Finset.Subset.refl _
      have hne_xy : x ≠ y := fun h => hy_out (h ▸ hx_in)
      have hcmp : x ⊂ y ∨ y ⊂ x := by
        rcases hx_mem with rfl | rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl | rfl
        · exact absurd rfl hne_xy
        · exact Or.inl h01
        · exact Or.inl h02
        · exact Or.inl h03
        · exact Or.inr h01
        · exact absurd rfl hne_xy
        · exact Or.inl h12
        · exact Or.inl h13
        · exact Or.inr h02
        · exact Or.inr h12
        · exact absurd rfl hne_xy
        · exact Or.inl h23
        · exact Or.inr h03
        · exact Or.inr h13
        · exact Or.inr h23
        · exact absurd rfl hne_xy
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hx_in, Finset.mem_sdiff.mpr ⟨hy_comp, hy_out⟩⟩, hcmp⟩
    let emit : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
        List (Finset (Fin N_S)) :=
      fun fl =>
        let I₀ := sdIntVerts K.n tris_D
        let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
        let A := L.filter (fun s => decide (s ∈ I₀))
        let B := L.filter (fun s => decide (s ∉ I₀))
        match A, B with
        | [a₀], [b₀, b₁, b₂] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => []
    have hTrisEq : tris_S = ((sliceFlagsFinset K).toList).flatMap emit := rfl
    have hMemEmit : ∀ {fl} {T : Finset (Fin N_S)},
        fl ∈ sliceFlagsFinset K → T ∈ emit fl → T ∈ tris_S := by
      intro fl T hfl hT
      rw [hTrisEq]
      exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hT⟩
    have hEvalFilter4 : ∀ {α : Type} (p : α → Bool) (x₀ x₁ x₂ x₃ : α),
        List.filter p [x₀, x₁, x₂, x₃] =
          cond (p x₀) [x₀] [] ++
          cond (p x₁) [x₁] [] ++
          cond (p x₂) [x₂] [] ++
          cond (p x₃) [x₃] [] := by
      intro α p x₀ x₁ x₂ x₃
      dsimp only [List.filter]
      cases p x₀ <;> cases p x₁ <;> cases p x₂ <;> cases p x₃ <;> rfl
    have hFlagAB : ∀ fl ∈ sliceFlagsFinset K,
        (emit fl = [] ∧ ∀ s ∈ flagSet fl, s ∉ I₀) ∨
        (∃ a₀ b₀ b₁ b₂ : Finset (Fin K.n),
          flagSet fl = {a₀, b₀, b₁, b₂} ∧
          a₀ ∈ I₀ ∧ b₀ ∉ I₀ ∧ b₁ ∉ I₀ ∧ b₂ ∉ I₀ ∧
          emit fl = [{mkM a₀ b₀, mkM a₀ b₁, mkM a₀ b₂}]) ∨
        (∃ a₀ a₁ b₀ b₁ : Finset (Fin K.n),
          flagSet fl = {a₀, a₁, b₀, b₁} ∧
          a₀ ≠ a₁ ∧ b₀ ≠ b₁ ∧
          a₀ ∈ I₀ ∧ a₁ ∈ I₀ ∧ b₀ ∉ I₀ ∧ b₁ ∉ I₀ ∧
          emit fl = [{mkM a₀ b₀, mkM a₀ b₁, mkM a₁ b₁},
                     {mkM a₀ b₀, mkM a₁ b₀, mkM a₁ b₁}]) ∨
        (∃ a₀ a₁ a₂ b₀ : Finset (Fin K.n),
          flagSet fl = {a₀, a₁, a₂, b₀} ∧
          a₀ ∈ I₀ ∧ a₁ ∈ I₀ ∧ a₂ ∈ I₀ ∧ b₀ ∉ I₀ ∧
          emit fl = [{mkM a₀ b₀, mkM a₁ b₀, mkM a₂ b₀}]) := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hFlagCards (σ₀, σ₁, σ₂, σ₃) hfl
      dsimp only at hc0 hc1 hc2 hc3
      have h3_out : σ₃ ∉ I₀ := by
        intro h3_in
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3_in).1).2 with ⟨_, f, hf, hsub⟩
        have hf3 : f.card = 3 := hDisk.2.2.1 f hf
        have hle := Finset.card_le_card hsub
        omega
      have hb3 : decide (σ₃ ∈ I₀) = false := decide_eq_false h3_out
      have hNotPred : (fun s : Finset (Fin K.n) => decide (s ∉ sdIntVerts K.n tris_D)) =
          (fun s => !decide (s ∈ sdIntVerts K.n tris_D)) := by
        funext s; exact decide_not
      have hEmitEval : emit (σ₀, σ₁, σ₂, σ₃) =
          match
            cond (decide (σ₀ ∈ I₀)) [σ₀] [] ++
            cond (decide (σ₁ ∈ I₀)) [σ₁] [] ++
            cond (decide (σ₂ ∈ I₀)) [σ₂] [] ++
            cond (decide (σ₃ ∈ I₀)) [σ₃] [],
            cond (!decide (σ₀ ∈ I₀)) [σ₀] [] ++
            cond (!decide (σ₁ ∈ I₀)) [σ₁] [] ++
            cond (!decide (σ₂ ∈ I₀)) [σ₂] [] ++
            cond (!decide (σ₃ ∈ I₀)) [σ₃] []
          with
          | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
          | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
          | [a₀, a₁], [b₀, b₁] =>
              sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
              sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
          | _, _ => [] := by
        dsimp only [emit, I₀]
        rw [hNotPred,
            hEvalFilter4 (fun s : Finset (Fin K.n) => decide (s ∈ sdIntVerts K.n tris_D)),
            hEvalFilter4 (fun s : Finset (Fin K.n) => !decide (s ∈ sdIntVerts K.n tris_D))]
      have hne01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
      have hne02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
      have hne03 : σ₀ ≠ σ₃ := fun h => by rw [h] at hc0; omega
      have hne12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
      have hne13 : σ₁ ≠ σ₃ := fun h => by rw [h] at hc1; omega
      have hne23 : σ₂ ≠ σ₃ := fun h => by rw [h] at hc2; omega
      have hs0 : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hMem4_0 _ _ _ _
      have hs1 : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hMem4_1 _ _ _ _
      have hs2 : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hMem4_2 _ _ _ _
      have hs3 : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hMem4_3 _ _ _ _
      cases hb0 : decide (σ₀ ∈ I₀) <;> cases hb1 : decide (σ₁ ∈ I₀) <;> cases hb2 : decide (σ₂ ∈ I₀)
      · 
        left
        refine ⟨?_, ?_⟩
        · rw [hEmitEval, hb0, hb1, hb2, hb3]; rfl
        · intro s hs
          rcases hMem4Cases hs with rfl | rfl | rfl | rfl
          · exact of_decide_eq_false hb0
          · exact of_decide_eq_false hb1
          · exact of_decide_eq_false hb2
          · exact h3_out
      · 
        right; left
        have h0 := of_decide_eq_false hb0
        have h1 := of_decide_eq_false hb1
        have h2 := of_decide_eq_true hb2
        refine ⟨σ₂, σ₀, σ₁, σ₃, hPerm_2013 σ₀ σ₁ σ₂ σ₃, h2, h0, h1, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        exact hTriOpt
          (hFlagMid _ hfl _ hs2 _ hs0 h2 h0)
          (hFlagMid _ hfl _ hs2 _ hs1 h2 h1)
          (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out)
      · 
        right; left
        have h0 := of_decide_eq_false hb0
        have h1 := of_decide_eq_true hb1
        have h2 := of_decide_eq_false hb2
        refine ⟨σ₁, σ₀, σ₂, σ₃, hPerm_1023 σ₀ σ₁ σ₂ σ₃, h1, h0, h2, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        exact hTriOpt
          (hFlagMid _ hfl _ hs1 _ hs0 h1 h0)
          (hFlagMid _ hfl _ hs1 _ hs2 h1 h2)
          (hFlagMid _ hfl _ hs1 _ hs3 h1 h3_out)
      · 
        right; right; left
        have h0 := of_decide_eq_false hb0
        have h1 := of_decide_eq_true hb1
        have h2 := of_decide_eq_true hb2
        refine ⟨σ₁, σ₂, σ₀, σ₃, hPerm_1203 σ₀ σ₁ σ₂ σ₃, hne12, hne03, h1, h2, h0, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        change sliceTriOpt K tris_D (σ₁, σ₀) (σ₁, σ₃) (σ₂, σ₃) ++
            sliceTriOpt K tris_D (σ₁, σ₀) (σ₂, σ₀) (σ₂, σ₃) = _
        rw [hTriOpt
              (hFlagMid _ hfl _ hs1 _ hs0 h1 h0)
              (hFlagMid _ hfl _ hs1 _ hs3 h1 h3_out)
              (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out),
            hTriOpt
              (hFlagMid _ hfl _ hs1 _ hs0 h1 h0)
              (hFlagMid _ hfl _ hs2 _ hs0 h2 h0)
              (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out)]
        rfl
      · 
        right; left
        have h0 := of_decide_eq_true hb0
        have h1 := of_decide_eq_false hb1
        have h2 := of_decide_eq_false hb2
        refine ⟨σ₀, σ₁, σ₂, σ₃, rfl, h0, h1, h2, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        exact hTriOpt
          (hFlagMid _ hfl _ hs0 _ hs1 h0 h1)
          (hFlagMid _ hfl _ hs0 _ hs2 h0 h2)
          (hFlagMid _ hfl _ hs0 _ hs3 h0 h3_out)
      · 
        right; right; left
        have h0 := of_decide_eq_true hb0
        have h1 := of_decide_eq_false hb1
        have h2 := of_decide_eq_true hb2
        refine ⟨σ₀, σ₂, σ₁, σ₃, hPerm_0213 σ₀ σ₁ σ₂ σ₃, hne02, hne13, h0, h2, h1, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        change sliceTriOpt K tris_D (σ₀, σ₁) (σ₀, σ₃) (σ₂, σ₃) ++
            sliceTriOpt K tris_D (σ₀, σ₁) (σ₂, σ₁) (σ₂, σ₃) = _
        rw [hTriOpt
              (hFlagMid _ hfl _ hs0 _ hs1 h0 h1)
              (hFlagMid _ hfl _ hs0 _ hs3 h0 h3_out)
              (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out),
            hTriOpt
              (hFlagMid _ hfl _ hs0 _ hs1 h0 h1)
              (hFlagMid _ hfl _ hs2 _ hs1 h2 h1)
              (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out)]
        rfl
      · 
        right; right; left
        have h0 := of_decide_eq_true hb0
        have h1 := of_decide_eq_true hb1
        have h2 := of_decide_eq_false hb2
        refine ⟨σ₀, σ₁, σ₂, σ₃, rfl, hne01, hne23, h0, h1, h2, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        change sliceTriOpt K tris_D (σ₀, σ₂) (σ₀, σ₃) (σ₁, σ₃) ++
            sliceTriOpt K tris_D (σ₀, σ₂) (σ₁, σ₂) (σ₁, σ₃) = _
        rw [hTriOpt
              (hFlagMid _ hfl _ hs0 _ hs2 h0 h2)
              (hFlagMid _ hfl _ hs0 _ hs3 h0 h3_out)
              (hFlagMid _ hfl _ hs1 _ hs3 h1 h3_out),
            hTriOpt
              (hFlagMid _ hfl _ hs0 _ hs2 h0 h2)
              (hFlagMid _ hfl _ hs1 _ hs2 h1 h2)
              (hFlagMid _ hfl _ hs1 _ hs3 h1 h3_out)]
        rfl
      · 
        right; right; right
        have h0 := of_decide_eq_true hb0
        have h1 := of_decide_eq_true hb1
        have h2 := of_decide_eq_true hb2
        refine ⟨σ₀, σ₁, σ₂, σ₃, rfl, h0, h1, h2, h3_out, ?_⟩
        rw [hEmitEval, hb0, hb1, hb2, hb3]
        exact hTriOpt
          (hFlagMid _ hfl _ hs0 _ hs3 h0 h3_out)
          (hFlagMid _ hfl _ hs1 _ hs3 h1 h3_out)
          (hFlagMid _ hfl _ hs2 _ hs3 h2 h3_out)
    obtain ⟨q, hq_def⟩ : ∃ q : Finset (Fin K.n) → Fin N_S,
        ∀ z, q z = if z ∈ I₀ then mkM z b else mkM a z :=
      ⟨fun z => if z ∈ I₀ then mkM z b else mkM a z, fun _ => rfl⟩
    have hq_in : ∀ {z : Finset (Fin K.n)}, z ∈ I₀ → q z = mkM z b := by
      intro z hz; rw [hq_def, if_pos hz]
    have hq_out : ∀ {z : Finset (Fin K.n)}, z ∉ I₀ → q z = mkM a z := by
      intro z hz; rw [hq_def, if_neg hz]
    
    have hClaim4A : ∀ u ∈ lkVerts,
        ∃ fl ∈ sliceFlagsFinset K, ∃ z ∈ flagSet fl \ {a, b},
          {a, b} ⊆ flagSet fl ∧ Relation.ReflTransGen R_lk u (q z) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs_lk, hus⟩
      rcases List.mem_map.mp hs_lk with ⟨T, hT_filt, rfl⟩
      rcases List.mem_filter.mp hT_filt with ⟨hT_mem, hvT_b⟩
      have hvT : v ∈ T := of_decide_eq_true hvT_b
      rcases Finset.mem_sdiff.mp hus with ⟨huT, huv_s⟩
      have huv : u ≠ v := Finset.notMem_singleton.mp huv_s
      have hT_flat : T ∈ ((sliceFlagsFinset K).toList).flatMap emit := hTrisEq ▸ hT_mem
      rcases List.mem_flatMap.mp hT_flat with ⟨fl, hfl_list, hT_emit⟩
      have hfl : fl ∈ sliceFlagsFinset K := Finset.mem_toList.mp hfl_list
      rcases hFlagAB fl hfl with ⟨hEmp, _⟩ |
        ⟨a₀, b₀, b₁, b₂, hFS, ha₀, hb₀, hb₁, hb₂, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, hFS, hneA, hneB, ha₀, ha₁, hb₀, hb₁, hEm⟩ |
        ⟨a₀, a₁, a₂, b₀, hFS, ha₀, ha₁, ha₂, hb₀, hEm⟩
      · rw [hEmp] at hT_emit; cases hT_emit
      · 
        rw [hEm, List.mem_singleton] at hT_emit
        have hm0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₀ (hFS ▸ hMem4_1 _ _ _ _) ha₀ hb₀
        have hm1 : (a₀, b₁) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₁ (hFS ▸ hMem4_2 _ _ _ _) ha₀ hb₁
        have hm2 : (a₀, b₂) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₂ (hFS ▸ hMem4_3 _ _ _ _) ha₀ hb₂
        rw [hT_emit] at hvT huT
        have hab_in : a₀ = a ∧ (b = b₀ ∨ b = b₁ ∨ b = b₂) := by
          rcases hMem3Cases hvT with hv0 | hv1 | hv2
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm0).mp hv0.symm; exact ⟨h1, Or.inl h2.symm⟩
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm1).mp hv1.symm; exact ⟨h1, Or.inr (Or.inl h2.symm)⟩
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm2).mp hv2.symm; exact ⟨h1, Or.inr (Or.inr h2.symm)⟩
        rcases hab_in with ⟨ha_eq, hb_or⟩
        have hsub_ab : {a, b} ⊆ flagSet fl := by
          refine hSub2OfMem (ha_eq ▸ hFS ▸ hMem4_0 _ _ _ _) ?_
          rcases hb_or with hb_eq | hb_eq | hb_eq
          · exact hb_eq ▸ hFS ▸ hMem4_1 _ _ _ _
          · exact hb_eq ▸ hFS ▸ hMem4_2 _ _ _ _
          · exact hb_eq ▸ hFS ▸ hMem4_3 _ _ _ _
        rcases hMem3Cases huT with hu_eq | hu_eq | hu_eq
        · have hne_b : b₀ ≠ b := fun h => huv (by rw [hu_eq, ha_eq, h, hMkM_ab])
          have hne_a : b₀ ≠ a := fun h => hb₀ (h ▸ ha_I₀)
          refine ⟨fl, hfl, b₀,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_1 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_out hb₀, hu_eq, ha_eq]
        · have hne_b : b₁ ≠ b := fun h => huv (by rw [hu_eq, ha_eq, h, hMkM_ab])
          have hne_a : b₁ ≠ a := fun h => hb₁ (h ▸ ha_I₀)
          refine ⟨fl, hfl, b₁,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_2 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_out hb₁, hu_eq, ha_eq]
        · have hne_b : b₂ ≠ b := fun h => huv (by rw [hu_eq, ha_eq, h, hMkM_ab])
          have hne_a : b₂ ≠ a := fun h => hb₂ (h ▸ ha_I₀)
          refine ⟨fl, hfl, b₂,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_3 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_out hb₂, hu_eq, ha_eq]
      · 
        have hm00 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₀ (hFS ▸ hMem4_2 _ _ _ _) ha₀ hb₀
        have hm01 : (a₀, b₁) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₁ (hFS ▸ hMem4_3 _ _ _ _) ha₀ hb₁
        have hm10 : (a₁, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₁ (hFS ▸ hMem4_1 _ _ _ _) b₀ (hFS ▸ hMem4_2 _ _ _ _) ha₁ hb₀
        have hm11 : (a₁, b₁) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₁ (hFS ▸ hMem4_1 _ _ _ _) b₁ (hFS ▸ hMem4_3 _ _ _ _) ha₁ hb₁
        let T₁ : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₀ b₁, mkM a₁ b₁}
        let T₂ : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₁ b₀, mkM a₁ b₁}
        have hT₁_S : T₁ ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_self)
        have hT₂_S : T₂ ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hT_12 : T = T₁ ∨ T = T₂ := by
          rw [hEm] at hT_emit
          rcases List.mem_cons.mp hT_emit with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_singleton.mp h2)
        have hv_4 : v = mkM a₀ b₀ ∨ v = mkM a₀ b₁ ∨ v = mkM a₁ b₀ ∨ v = mkM a₁ b₁ := by
          rcases hT_12 with hT1 | hT2
          · rcases hMem3Cases (hT1 ▸ hvT) with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · rcases hMem3Cases (hT2 ▸ hvT) with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        have hu_4 : u = mkM a₀ b₀ ∨ u = mkM a₀ b₁ ∨ u = mkM a₁ b₀ ∨ u = mkM a₁ b₁ := by
          rcases hT_12 with hT1 | hT2
          · rcases hMem3Cases (hT1 ▸ huT) with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · rcases hMem3Cases (hT2 ▸ huT) with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rcases hv_4 with hv00 | hv01 | hv10 | hv11
        · obtain ⟨ha_eq, hb_eq⟩ := (hMkM_eq_v hm00).mp hv00.symm
          have hsub_ab : {a, b} ⊆ flagSet fl :=
            hSub2OfMem (ha_eq ▸ hFS ▸ hMem4_0 _ _ _ _) (hb_eq ▸ hFS ▸ hMem4_2 _ _ _ _)
          have hb₁_mem : b₁ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_3 _ _ _ _,
              hNotMem2 (fun h => hb₁ (h ▸ ha_I₀)) (hb_eq ▸ hneB.symm)⟩
          have ha₁_mem : a₁ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_1 _ _ _ _,
              hNotMem2 (ha_eq ▸ hneA.symm) (fun h => hb_not_I₀ (h ▸ ha₁))⟩
          rcases hu_4 with hu_eq | hu_eq | hu_eq | hu_eq
          · exact absurd (hu_eq.trans hv00.symm) huv
          · exact ⟨fl, hfl, b₁, hb₁_mem, hsub_ab, by rw [hq_out hb₁, hu_eq, ha_eq]⟩
          · exact ⟨fl, hfl, a₁, ha₁_mem, hsub_ab, by rw [hq_in ha₁, hu_eq, hb_eq]⟩
          · refine ⟨fl, hfl, b₁, hb₁_mem, hsub_ab, ?_⟩
            rw [hq_out hb₁, ← ha_eq, hu_eq]
            exact hLStep hT₁_S (hv00.symm ▸ hMem3_0 _ _ _) (hMem3_2 _ _ _) (hMem3_1 _ _ _)
              (hu_eq ▸ huv) (fun h => hneB (hb_eq.trans ((hMkM_eq_v hm01).mp h).2.symm))
        · obtain ⟨ha_eq, hb_eq⟩ := (hMkM_eq_v hm01).mp hv01.symm
          have hsub_ab : {a, b} ⊆ flagSet fl :=
            hSub2OfMem (ha_eq ▸ hFS ▸ hMem4_0 _ _ _ _) (hb_eq ▸ hFS ▸ hMem4_3 _ _ _ _)
          have hb₀_mem : b₀ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_2 _ _ _ _,
              hNotMem2 (fun h => hb₀ (h ▸ ha_I₀)) (hb_eq ▸ hneB)⟩
          have ha₁_mem : a₁ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_1 _ _ _ _,
              hNotMem2 (ha_eq ▸ hneA.symm) (fun h => hb_not_I₀ (h ▸ ha₁))⟩
          have hT_eq : T = T₁ := by
            rcases hT_12 with h1 | h2
            · exact h1
            · exfalso
              rcases hMem3Cases (h2 ▸ hvT) with h | h | h
              · exact hneB (((hMkM_eq_v hm00).mp h.symm).2.trans hb_eq.symm)
              · exact hneA (ha_eq.trans ((hMkM_eq_v hm10).mp h.symm).1.symm)
              · exact hneA (ha_eq.trans ((hMkM_eq_v hm11).mp h.symm).1.symm)
          rcases hMem3Cases (hT_eq ▸ huT) with hu_eq | hu_eq | hu_eq
          · exact ⟨fl, hfl, b₀, hb₀_mem, hsub_ab, by rw [hq_out hb₀, hu_eq, ha_eq]⟩
          · exact absurd (hu_eq.trans hv01.symm) huv
          · exact ⟨fl, hfl, a₁, ha₁_mem, hsub_ab, by rw [hq_in ha₁, hu_eq, hb_eq]⟩
        · obtain ⟨ha_eq, hb_eq⟩ := (hMkM_eq_v hm10).mp hv10.symm
          have hsub_ab : {a, b} ⊆ flagSet fl :=
            hSub2OfMem (ha_eq ▸ hFS ▸ hMem4_1 _ _ _ _) (hb_eq ▸ hFS ▸ hMem4_2 _ _ _ _)
          have ha₀_mem : a₀ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_0 _ _ _ _,
              hNotMem2 (ha_eq ▸ hneA) (fun h => hb_not_I₀ (h ▸ ha₀))⟩
          have hb₁_mem : b₁ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_3 _ _ _ _,
              hNotMem2 (fun h => hb₁ (h ▸ ha_I₀)) (hb_eq ▸ hneB.symm)⟩
          have hT_eq : T = T₂ := by
            rcases hT_12 with h1 | h2
            · exfalso
              rcases hMem3Cases (h1 ▸ hvT) with h | h | h
              · exact hneA (((hMkM_eq_v hm00).mp h.symm).1.trans ha_eq.symm)
              · exact hneA (((hMkM_eq_v hm01).mp h.symm).1.trans ha_eq.symm)
              · exact hneB (hb_eq.trans ((hMkM_eq_v hm11).mp h.symm).2.symm)
            · exact h2
          rcases hMem3Cases (hT_eq ▸ huT) with hu_eq | hu_eq | hu_eq
          · exact ⟨fl, hfl, a₀, ha₀_mem, hsub_ab, by rw [hq_in ha₀, hu_eq, hb_eq]⟩
          · exact absurd (hu_eq.trans hv10.symm) huv
          · exact ⟨fl, hfl, b₁, hb₁_mem, hsub_ab, by rw [hq_out hb₁, hu_eq, ha_eq]⟩
        · obtain ⟨ha_eq, hb_eq⟩ := (hMkM_eq_v hm11).mp hv11.symm
          have hsub_ab : {a, b} ⊆ flagSet fl :=
            hSub2OfMem (ha_eq ▸ hFS ▸ hMem4_1 _ _ _ _) (hb_eq ▸ hFS ▸ hMem4_3 _ _ _ _)
          have ha₀_mem : a₀ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_0 _ _ _ _,
              hNotMem2 (ha_eq ▸ hneA) (fun h => hb_not_I₀ (h ▸ ha₀))⟩
          have hb₀_mem : b₀ ∈ flagSet fl \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_2 _ _ _ _,
              hNotMem2 (fun h => hb₀ (h ▸ ha_I₀)) (hb_eq ▸ hneB)⟩
          rcases hu_4 with hu_eq | hu_eq | hu_eq | hu_eq
          · refine ⟨fl, hfl, a₀, ha₀_mem, hsub_ab, ?_⟩
            rw [hq_in ha₀, ← hb_eq, hu_eq]
            exact hLStep hT₁_S (hv11.symm ▸ hMem3_2 _ _ _) (hMem3_0 _ _ _) (hMem3_1 _ _ _)
              (hu_eq ▸ huv) (fun h => hneA (((hMkM_eq_v hm01).mp h).1.trans ha_eq.symm))
          · exact ⟨fl, hfl, a₀, ha₀_mem, hsub_ab, by rw [hq_in ha₀, hu_eq, hb_eq]⟩
          · exact ⟨fl, hfl, b₀, hb₀_mem, hsub_ab, by rw [hq_out hb₀, hu_eq, ha_eq]⟩
          · exact absurd (hu_eq.trans hv11.symm) huv
      · 
        rw [hEm, List.mem_singleton] at hT_emit
        have hm0 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₀ (hFS ▸ hMem4_3 _ _ _ _) ha₀ hb₀
        have hm1 : (a₁, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₁ (hFS ▸ hMem4_1 _ _ _ _) b₀ (hFS ▸ hMem4_3 _ _ _ _) ha₁ hb₀
        have hm2 : (a₂, b₀) ∈ sdMidpointFinset K tris_D :=
          hFlagMid fl hfl a₂ (hFS ▸ hMem4_2 _ _ _ _) b₀ (hFS ▸ hMem4_3 _ _ _ _) ha₂ hb₀
        rw [hT_emit] at hvT huT
        have hab_in : b₀ = b ∧ (a = a₀ ∨ a = a₁ ∨ a = a₂) := by
          rcases hMem3Cases hvT with hv0 | hv1 | hv2
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm0).mp hv0.symm; exact ⟨h2, Or.inl h1.symm⟩
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm1).mp hv1.symm; exact ⟨h2, Or.inr (Or.inl h1.symm)⟩
          · obtain ⟨h1, h2⟩ := (hMkM_eq_v hm2).mp hv2.symm; exact ⟨h2, Or.inr (Or.inr h1.symm)⟩
        rcases hab_in with ⟨hb_eq, ha_or⟩
        have hsub_ab : {a, b} ⊆ flagSet fl := by
          refine hSub2OfMem ?_ (hb_eq ▸ hFS ▸ hMem4_3 _ _ _ _)
          rcases ha_or with ha_eq | ha_eq | ha_eq
          · exact ha_eq.symm ▸ hFS ▸ hMem4_0 _ _ _ _
          · exact ha_eq.symm ▸ hFS ▸ hMem4_1 _ _ _ _
          · exact ha_eq.symm ▸ hFS ▸ hMem4_2 _ _ _ _
        rcases hMem3Cases huT with hu_eq | hu_eq | hu_eq
        · have hne_a : a₀ ≠ a := fun h => huv (by rw [hu_eq, hb_eq, h, hMkM_ab])
          have hne_b : a₀ ≠ b := fun h => hb_not_I₀ (h ▸ ha₀)
          refine ⟨fl, hfl, a₀,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_0 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_in ha₀, hu_eq, hb_eq]
        · have hne_a : a₁ ≠ a := fun h => huv (by rw [hu_eq, hb_eq, h, hMkM_ab])
          have hne_b : a₁ ≠ b := fun h => hb_not_I₀ (h ▸ ha₁)
          refine ⟨fl, hfl, a₁,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_1 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_in ha₁, hu_eq, hb_eq]
        · have hne_a : a₂ ≠ a := fun h => huv (by rw [hu_eq, hb_eq, h, hMkM_ab])
          have hne_b : a₂ ≠ b := fun h => hb_not_I₀ (h ▸ ha₂)
          refine ⟨fl, hfl, a₂,
            Finset.mem_sdiff.mpr ⟨hFS ▸ hMem4_2 _ _ _ _, hNotMem2 hne_a hne_b⟩, hsub_ab, ?_⟩
          rw [hq_in ha₂, hu_eq, hb_eq]
    
    have hClaim4B : ∀ fl ∈ sliceFlagsFinset K, {a, b} ⊆ flagSet fl →
        ∀ x ∈ flagSet fl \ {a, b}, ∀ y ∈ flagSet fl \ {a, b},
        Relation.ReflTransGen R_lk (q x) (q y) := by
      intro fl hfl hsub_ab x hx y hy
      by_cases hxy : x = y
      · rw [hxy]
      · have ha_fl : a ∈ flagSet fl := hsub_ab (Finset.mem_insert_self _ _)
        have hb_fl : b ∈ flagSet fl :=
          hsub_ab (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_sdiff.mp hx with ⟨hx_fl, hx_not⟩
        rcases Finset.mem_sdiff.mp hy with ⟨hy_fl, hy_not⟩
        have hx_nea : x ≠ a := fun h => hx_not (h ▸ Finset.mem_insert_self _ _)
        have hx_neb : x ≠ b :=
          fun h => hx_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hy_nea : y ≠ a := fun h => hy_not (h ▸ Finset.mem_insert_self _ _)
        have hy_neb : y ≠ b :=
          fun h => hy_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases hFlagAB fl hfl with ⟨_, hAllOut⟩ |
          ⟨a₀, b₀, b₁, b₂, hFS, ha₀, hb₀, hb₁, hb₂, hEm⟩ |
          ⟨a₀, a₁, b₀, b₁, hFS, hneA, hneB, ha₀, ha₁, hb₀, hb₁, hEm⟩ |
          ⟨a₀, a₁, a₂, b₀, hFS, ha₀, ha₁, ha₂, hb₀, hEm⟩
        · exact absurd ha_I₀ (hAllOut a ha_fl)
        · 
          let T : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₀ b₁, mkM a₀ b₂}
          have hT_S : T ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_self)
          have ha_eq : a = a₀ := by
            rcases hMem4Cases (hFS ▸ ha_fl) with h | h | h | h
            · exact h
            · exact absurd (h ▸ ha_I₀) hb₀
            · exact absurd (h ▸ ha_I₀) hb₁
            · exact absurd (h ▸ ha_I₀) hb₂
          have hb_3 : b = b₀ ∨ b = b₁ ∨ b = b₂ := by
            rcases hMem4Cases (hFS ▸ hb_fl) with h | h | h | h
            · exact absurd (h.symm ▸ ha₀) hb_not_I₀
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hx_3 : x = b₀ ∨ x = b₁ ∨ x = b₂ := by
            rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
            · exact absurd (h.trans ha_eq.symm) hx_nea
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hy_3 : y = b₀ ∨ y = b₁ ∨ y = b₂ := by
            rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
            · exact absurd (h.trans ha_eq.symm) hy_nea
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hx_out : x ∉ I₀ := by rcases hx_3 with h | h | h <;> (rw [h]; assumption)
          have hy_out : y ∉ I₀ := by rcases hy_3 with h | h | h <;> (rw [h]; assumption)
          have hvT : v ∈ T := by
            rw [← hMkM_ab, ha_eq]
            rcases hb_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqxT : q x ∈ T := by
            rw [hq_out hx_out, ha_eq]
            rcases hx_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqyT : q y ∈ T := by
            rw [hq_out hy_out, ha_eq]
            rcases hy_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqx_ne : q x ≠ v := by
            rw [hq_out hx_out]
            intro h
            exact hx_neb ((hMkM_eq_v (hFlagMid fl hfl a ha_fl x hx_fl ha_I₀ hx_out)).mp h).2
          have hqy_ne : q y ≠ v := by
            rw [hq_out hy_out]
            intro h
            exact hy_neb ((hMkM_eq_v (hFlagMid fl hfl a ha_fl y hy_fl ha_I₀ hy_out)).mp h).2
          exact hLStep hT_S hvT hqxT hqyT hqx_ne hqy_ne
        · 
          have hm00 : (a₀, b₀) ∈ sdMidpointFinset K tris_D :=
            hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₀ (hFS ▸ hMem4_2 _ _ _ _) ha₀ hb₀
          have hm01 : (a₀, b₁) ∈ sdMidpointFinset K tris_D :=
            hFlagMid fl hfl a₀ (hFS ▸ hMem4_0 _ _ _ _) b₁ (hFS ▸ hMem4_3 _ _ _ _) ha₀ hb₁
          have hm10 : (a₁, b₀) ∈ sdMidpointFinset K tris_D :=
            hFlagMid fl hfl a₁ (hFS ▸ hMem4_1 _ _ _ _) b₀ (hFS ▸ hMem4_2 _ _ _ _) ha₁ hb₀
          have hm11 : (a₁, b₁) ∈ sdMidpointFinset K tris_D :=
            hFlagMid fl hfl a₁ (hFS ▸ hMem4_1 _ _ _ _) b₁ (hFS ▸ hMem4_3 _ _ _ _) ha₁ hb₁
          let T₁ : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₀ b₁, mkM a₁ b₁}
          let T₂ : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₁ b₀, mkM a₁ b₁}
          have hT₁_S : T₁ ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_self)
          have hT₂_S : T₂ ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have ha_2 : a = a₀ ∨ a = a₁ := by
            rcases hMem4Cases (hFS ▸ ha_fl) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ ha_I₀) hb₀
            · exact absurd (h ▸ ha_I₀) hb₁
          have hb_2 : b = b₀ ∨ b = b₁ := by
            rcases hMem4Cases (hFS ▸ hb_fl) with h | h | h | h
            · exact absurd (h.symm ▸ ha₀) hb_not_I₀
            · exact absurd (h.symm ▸ ha₁) hb_not_I₀
            · exact Or.inl h
            · exact Or.inr h
          rcases ha_2 with ha_eq | ha_eq <;> rcases hb_2 with hb_eq | hb_eq
          · 
            have hv_eq : v = mkM a₀ b₀ := by rw [← hMkM_ab, ha_eq, hb_eq]
            have hConnAB : Relation.ReflTransGen R_lk (q a₁) (q b₁) := by
              rw [hq_in ha₁, hq_out hb₁, ha_eq, hb_eq]
              exact Relation.ReflTransGen.trans
                (hLStep hT₂_S (hv_eq.symm ▸ hMem3_0 _ _ _) (hMem3_1 _ _ _) (hMem3_2 _ _ _)
                  (fun h => hneA (ha_eq.symm.trans ((hMkM_eq_v hm10).mp h).1.symm))
                  (fun h => hneA (ha_eq.symm.trans ((hMkM_eq_v hm11).mp h).1.symm)))
                (hLStep hT₁_S (hv_eq.symm ▸ hMem3_0 _ _ _) (hMem3_2 _ _ _) (hMem3_1 _ _ _)
                  (fun h => hneA (ha_eq.symm.trans ((hMkM_eq_v hm11).mp h).1.symm))
                  (fun h => hneB (hb_eq.symm.trans ((hMkM_eq_v hm01).mp h).2.symm)))
            have hx_2 : x = a₁ ∨ x = b₁ := by
              rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
              · exact absurd (h.trans ha_eq.symm) hx_nea
              · exact Or.inl h
              · exact absurd (h.trans hb_eq.symm) hx_neb
              · exact Or.inr h
            have hy_2 : y = a₁ ∨ y = b₁ := by
              rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
              · exact absurd (h.trans ha_eq.symm) hy_nea
              · exact Or.inl h
              · exact absurd (h.trans hb_eq.symm) hy_neb
              · exact Or.inr h
            rcases hx_2 with hx_e | hx_e <;> rcases hy_2 with hy_e | hy_e <;> rw [hx_e, hy_e]
            · exact hConnAB
            · exact hLkSymm hConnAB
          · 
            have hv_eq : v = mkM a₀ b₁ := by rw [← hMkM_ab, ha_eq, hb_eq]
            have hConnAB : Relation.ReflTransGen R_lk (q a₁) (q b₀) := by
              rw [hq_in ha₁, hq_out hb₀, ha_eq, hb_eq]
              exact hLStep hT₁_S (hv_eq.symm ▸ hMem3_1 _ _ _) (hMem3_2 _ _ _) (hMem3_0 _ _ _)
                (fun h => hneA (ha_eq.symm.trans ((hMkM_eq_v hm11).mp h).1.symm))
                (fun h => hneB (((hMkM_eq_v hm00).mp h).2.trans hb_eq))
            have hx_2 : x = a₁ ∨ x = b₀ := by
              rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
              · exact absurd (h.trans ha_eq.symm) hx_nea
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (h.trans hb_eq.symm) hx_neb
            have hy_2 : y = a₁ ∨ y = b₀ := by
              rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
              · exact absurd (h.trans ha_eq.symm) hy_nea
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (h.trans hb_eq.symm) hy_neb
            rcases hx_2 with hx_e | hx_e <;> rcases hy_2 with hy_e | hy_e <;> rw [hx_e, hy_e]
            · exact hConnAB
            · exact hLkSymm hConnAB
          · 
            have hv_eq : v = mkM a₁ b₀ := by rw [← hMkM_ab, ha_eq, hb_eq]
            have hConnAB : Relation.ReflTransGen R_lk (q a₀) (q b₁) := by
              rw [hq_in ha₀, hq_out hb₁, ha_eq, hb_eq]
              exact hLStep hT₂_S (hv_eq.symm ▸ hMem3_1 _ _ _) (hMem3_0 _ _ _) (hMem3_2 _ _ _)
                (fun h => hneA (((hMkM_eq_v hm00).mp h).1.trans ha_eq))
                (fun h => hneB (hb_eq.symm.trans ((hMkM_eq_v hm11).mp h).2.symm))
            have hx_2 : x = a₀ ∨ x = b₁ := by
              rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
              · exact Or.inl h
              · exact absurd (h.trans ha_eq.symm) hx_nea
              · exact absurd (h.trans hb_eq.symm) hx_neb
              · exact Or.inr h
            have hy_2 : y = a₀ ∨ y = b₁ := by
              rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
              · exact Or.inl h
              · exact absurd (h.trans ha_eq.symm) hy_nea
              · exact absurd (h.trans hb_eq.symm) hy_neb
              · exact Or.inr h
            rcases hx_2 with hx_e | hx_e <;> rcases hy_2 with hy_e | hy_e <;> rw [hx_e, hy_e]
            · exact hConnAB
            · exact hLkSymm hConnAB
          · 
            have hv_eq : v = mkM a₁ b₁ := by rw [← hMkM_ab, ha_eq, hb_eq]
            have hConnAB : Relation.ReflTransGen R_lk (q a₀) (q b₀) := by
              rw [hq_in ha₀, hq_out hb₀, ha_eq, hb_eq]
              exact Relation.ReflTransGen.trans
                (hLStep hT₁_S (hv_eq.symm ▸ hMem3_2 _ _ _) (hMem3_1 _ _ _) (hMem3_0 _ _ _)
                  (fun h => hneA (((hMkM_eq_v hm01).mp h).1.trans ha_eq))
                  (fun h => hneA (((hMkM_eq_v hm00).mp h).1.trans ha_eq)))
                (hLStep hT₂_S (hv_eq.symm ▸ hMem3_2 _ _ _) (hMem3_0 _ _ _) (hMem3_1 _ _ _)
                  (fun h => hneA (((hMkM_eq_v hm00).mp h).1.trans ha_eq))
                  (fun h => hneB (((hMkM_eq_v hm10).mp h).2.trans hb_eq)))
            have hx_2 : x = a₀ ∨ x = b₀ := by
              rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
              · exact Or.inl h
              · exact absurd (h.trans ha_eq.symm) hx_nea
              · exact Or.inr h
              · exact absurd (h.trans hb_eq.symm) hx_neb
            have hy_2 : y = a₀ ∨ y = b₀ := by
              rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
              · exact Or.inl h
              · exact absurd (h.trans ha_eq.symm) hy_nea
              · exact Or.inr h
              · exact absurd (h.trans hb_eq.symm) hy_neb
            rcases hx_2 with hx_e | hx_e <;> rcases hy_2 with hy_e | hy_e <;> rw [hx_e, hy_e]
            · exact hConnAB
            · exact hLkSymm hConnAB
        · 
          let T : Finset (Fin N_S) := {mkM a₀ b₀, mkM a₁ b₀, mkM a₂ b₀}
          have hT_S : T ∈ tris_S := hMemEmit hfl (by rw [hEm]; exact List.mem_cons_self)
          have hb_eq : b = b₀ := by
            rcases hMem4Cases (hFS ▸ hb_fl) with h | h | h | h
            · exact absurd (h.symm ▸ ha₀) hb_not_I₀
            · exact absurd (h.symm ▸ ha₁) hb_not_I₀
            · exact absurd (h.symm ▸ ha₂) hb_not_I₀
            · exact h
          have ha_3 : a = a₀ ∨ a = a₁ ∨ a = a₂ := by
            rcases hMem4Cases (hFS ▸ ha_fl) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact absurd (h ▸ ha_I₀) hb₀
          have hx_3 : x = a₀ ∨ x = a₁ ∨ x = a₂ := by
            rcases hMem4Cases (hFS ▸ hx_fl) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact absurd (h.trans hb_eq.symm) hx_neb
          have hy_3 : y = a₀ ∨ y = a₁ ∨ y = a₂ := by
            rcases hMem4Cases (hFS ▸ hy_fl) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact absurd (h.trans hb_eq.symm) hy_neb
          have hx_in : x ∈ I₀ := by rcases hx_3 with h | h | h <;> (rw [h]; assumption)
          have hy_in : y ∈ I₀ := by rcases hy_3 with h | h | h <;> (rw [h]; assumption)
          have hvT : v ∈ T := by
            rw [← hMkM_ab, hb_eq]
            rcases ha_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqxT : q x ∈ T := by
            rw [hq_in hx_in, hb_eq]
            rcases hx_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqyT : q y ∈ T := by
            rw [hq_in hy_in, hb_eq]
            rcases hy_3 with h | h | h
            · rw [h]; exact hMem3_0 _ _ _
            · rw [h]; exact hMem3_1 _ _ _
            · rw [h]; exact hMem3_2 _ _ _
          have hqx_ne : q x ≠ v := by
            rw [hq_in hx_in]
            intro h
            exact hx_nea ((hMkM_eq_v (hFlagMid fl hfl x hx_fl b hb_fl hx_in hb_not_I₀)).mp h).1
          have hqy_ne : q y ≠ v := by
            rw [hq_in hy_in]
            intro h
            exact hy_nea ((hMkM_eq_v (hFlagMid fl hfl y hy_fl b hb_fl hy_in hb_not_I₀)).mp h).1
          exact hLStep hT_S hvT hqxT hqyT hqx_ne hqy_ne
    
    have hLiftRFlag : ∀ {z₁ z₂ : Finset (Fin K.n)},
        Relation.ReflTransGen
          (fun x y => ∃ fl ∈ sliceFlagsFinset K,
            {a, b} ⊆ flagSet fl ∧ x ∈ flagSet fl \ {a, b} ∧ y ∈ flagSet fl \ {a, b}) z₁ z₂ →
        Relation.ReflTransGen R_lk (q z₁) (q z₂) := by
      intro z₁ z₂ hw
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨fl, hfl, hsub, h1, h2⟩
        exact Relation.ReflTransGen.trans ih (hClaim4B fl hfl hsub _ h1 _ h2)
    have hFlagConnAB : ∀ fl₁ ∈ sliceFlagsFinset K, ∀ fl₂ ∈ sliceFlagsFinset K,
        {a, b} ⊆ flagSet fl₁ → {a, b} ⊆ flagSet fl₂ →
        ∀ z₁ ∈ flagSet fl₁ \ {a, b}, ∀ z₂ ∈ flagSet fl₂ \ {a, b},
        Relation.ReflTransGen
          (fun x y => ∃ fl ∈ sliceFlagsFinset K,
            {a, b} ⊆ flagSet fl ∧ x ∈ flagSet fl \ {a, b} ∧ y ∈ flagSet fl \ {a, b}) z₁ z₂ := by
      intro fl₁ hfl₁ fl₂ hfl₂ hs₁ hs₂ z₁ hz₁ z₂ hz₂
      rcases hab_cmp with hab_lt | hba_lt
      · exact hFlagPairConn a b hab_lt fl₁ hfl₁ fl₂ hfl₂ hs₁ hs₂ z₁ hz₁ z₂ hz₂
      · have hp : ({a, b} : Finset (Finset (Fin K.n))) = {b, a} := Finset.pair_comm a b
        simpa only [hp] using hFlagPairConn b a hba_lt fl₁ hfl₁ fl₂ hfl₂
          (hp ▸ hs₁) (hp ▸ hs₂) z₁ (hp ▸ hz₁) z₂ (hp ▸ hz₂)
    refine ⟨hLkNe, ?_⟩
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨fl₁, hfl₁, z₁, hz₁, hs₁, hw₁⟩ := hClaim4A u₁ hu₁
    obtain ⟨fl₂, hfl₂, z₂, hz₂, hs₂, hw₂⟩ := hClaim4A u₂ hu₂
    exact Relation.ReflTransGen.trans hw₁
      (Relation.ReflTransGen.trans (hLiftRFlag (hFlagConnAB fl₁ hfl₁ fl₂ hfl₂ hs₁ hs₂ z₁ hz₁ z₂ hz₂))
        (hLkSymm hw₂))
  
  have hDegId : ∀ u : Fin N_S, u ≠ v →
      (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (tris_S.filter (fun f => decide ({v, u} ⊆ f))).length := by
    intro u huv
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    have hpred : (fun f : Finset (Fin N_S) =>
        (decide (u ∈ f \ {v}) && decide (v ∈ f))) =
        (fun f => decide ({v, u} ⊆ f)) := by
      funext f
      by_cases hsub : ({v, u} : Finset (Fin N_S)) ⊆ f
      · rcases Finset.insert_subset_iff.mp hsub with ⟨hvf, huf_s⟩
        have huf : u ∈ f := Finset.singleton_subset_iff.mp huf_s
        have hus : u ∈ f \ {v} := Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr huv⟩
        rw [decide_eq_true hus, decide_eq_true hvf, decide_eq_true hsub]; rfl
      · have hnot : ¬ (u ∈ f \ {v} ∧ v ∈ f) := by
          rintro ⟨hus, hvf⟩
          exact hsub (Finset.insert_subset_iff.mpr
            ⟨hvf, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hus).1⟩)
        by_cases hus : u ∈ f \ {v}
        · by_cases hvf : v ∈ f
          · exact absurd ⟨hus, hvf⟩ hnot
          · rw [decide_eq_false hvf, decide_eq_false hsub, Bool.and_false]
        · rw [decide_eq_false hus, decide_eq_false hsub, Bool.false_and]
    simp only [Function.comp_def]
    rw [hpred]
  have hLkEdgeMem : ∀ u ∈ lkVerts, u ≠ v ∧ ({v, u} : Finset (Fin N_S)) ∈ surf2Edges N_S tris_S := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs_lk, hus⟩
    rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_filt, rfl⟩
    rcases List.mem_filter.mp hf₀_filt with ⟨hf₀, hvf₀_b⟩
    have hvf₀ : v ∈ f₀ := of_decide_eq_true hvf₀_b
    rcases Finset.mem_sdiff.mp hus with ⟨huf₀, huv_s⟩
    have huv : u ≠ v := Finset.notMem_singleton.mp huv_s
    refine ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm,
      f₀, hf₀, Finset.insert_subset_iff.mpr ⟨hvf₀, Finset.singleton_subset_iff.mpr huf₀⟩⟩⟩
  have hAllDeg12 : ∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    obtain ⟨huv, he_mem⟩ := hLkEdgeMem u hu
    rw [hDegId u huv]
    exact hEdgeDeg {v, u} he_mem
  have hIntDeg2 : (¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro hNoBdry u hu
    rcases hAllDeg12 u hu with h1 | h2
    · exfalso
      obtain ⟨huv, he_mem⟩ := hLkEdgeMem u hu
      rw [hDegId u huv] at h1
      exact hNoBdry ⟨{v, u}, Finset.mem_filter.mpr ⟨he_mem, h1⟩, Finset.mem_insert_self v {u}⟩
    · exact h2
  have hBdryDegs : (∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    rintro ⟨e₀, he₀, hv_e₀⟩
    refine ⟨?_, hAllDeg12⟩
    let L₁ := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    let E_bdry := (surf2BdryEdges N_S tris_S).filter (fun e => v ∈ e)
    have hCardL1Eq : L₁.card = E_bdry.card := by
      refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_lk, hlen1⟩
        obtain ⟨huv, he_mem⟩ := hLkEdgeMem u hu_lk
        rw [hDegId u huv] at hlen1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_mem, hlen1⟩,
          Finset.mem_insert_self v {u}⟩
      · intro u₁ hu₁ u₂ _ hEq
        have huv₁ : u₁ ≠ v := (hLkEdgeMem u₁ (Finset.mem_filter.mp hu₁).1).1
        have hm : u₁ ∈ ({v, u₂} : Finset (Fin N_S)) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hm with rfl | h12
        · exact absurd rfl huv₁
        · exact Finset.mem_singleton.mp h12
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he_bdry, hve⟩
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
        rcases (Finset.mem_filter.mp he_edge).2 with ⟨he2, f, hf, hef⟩
        have hsdiff1 : (e \ {v}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hve),
              he2, Finset.card_singleton]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hu_mem : u ∈ e \ {v} := by rw [hu_eq]; exact Finset.mem_singleton_self u
        rcases Finset.mem_sdiff.mp hu_mem with ⟨hue, huv_s⟩
        have huv : u ≠ v := Finset.notMem_singleton.mp huv_s
        have hpair_eq : ({v, u} : Finset (Fin N_S)) = e :=
          Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hue⟩)
            (by rw [Finset.card_pair huv.symm, he2])
        have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hef hve)⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hef hue, huv_s⟩⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨hu_lk, ?_⟩, hpair_eq⟩
        rw [hDegId u huv, hpair_eq]
        exact hlen1
    rw [hCardL1Eq]
    
    have hShape3 :
        (a ∈ tris_D ∧ b ∈ sdBdryVerts K.n tris_D ∧ b.card = 1 ∧ b ⊂ a) ∨
        (a ∈ tris_D ∧ b ∈ sdBdryVerts K.n tris_D ∧ b.card = 2 ∧ b ⊂ a) ∨
        (a.card = 2 ∧ b ∈ sdBdryVerts K.n tris_D ∧ b.card = 1 ∧ b ⊂ a) := by
      obtain ⟨σ₀, σ₁, f, hf_D, hσ₀_bd, hσ₀_1, hσ₁_2, h01, h1f, hType⟩ := (hSpec.2 e₀).mp he₀
      rcases hType with ⟨h₁, h₂, hσ₁_bd, rfl⟩ | ⟨h₁, h₂, hσ₁_int, rfl⟩
      · rw [hMkM_eq h₁, hMkM_eq h₂] at hv_e₀
        rcases Finset.mem_insert.mp hv_e₀ with hv1 | hv2
        · obtain ⟨hf_eq, h0_eq⟩ := (hMkM_eq_v h₁).mp hv1.symm
          rw [← hf_eq, ← h0_eq]
          exact Or.inl ⟨hf_D, hσ₀_bd, hσ₀_1, ssubset_trans h01 h1f⟩
        · obtain ⟨hf_eq, h1_eq⟩ := (hMkM_eq_v h₂).mp (Finset.mem_singleton.mp hv2).symm
          rw [← hf_eq, ← h1_eq]
          exact Or.inr (Or.inl ⟨hf_D, hσ₁_bd, hσ₁_2, h1f⟩)
      · rw [hMkM_eq h₁, hMkM_eq h₂] at hv_e₀
        rcases Finset.mem_insert.mp hv_e₀ with hv1 | hv2
        · obtain ⟨h1_eq, h0_eq⟩ := (hMkM_eq_v h₁).mp hv1.symm
          rw [← h1_eq, ← h0_eq]
          exact Or.inr (Or.inr ⟨hσ₁_2, hσ₀_bd, hσ₀_1, h01⟩)
        · obtain ⟨hf_eq, h0_eq⟩ := (hMkM_eq_v h₂).mp (Finset.mem_singleton.mp hv2).symm
          rw [← hf_eq, ← h0_eq]
          exact Or.inl ⟨hf_D, hσ₀_bd, hσ₀_1, ssubset_trans h01 h1f⟩
    rcases hShape3 with ⟨ha_D, hb_bdry, hb1, hba⟩ | ⟨ha_D, hb_bdry, hb2, hba⟩ |
        ⟨ha2, hb_bdry, hb1, hba⟩
    · 
      obtain ⟨ha3, _, ⟨t_a, ht_a, ha_sub_t⟩⟩ := hDiskTriProps a ha_D
      let S₁ := a \ b
      have hS₁_card : S₁.card = 2 := by
        dsimp only [S₁]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hba.1, ha3, hb1]
      have hMidB1 : ∀ y ∈ S₁,
          let σ₁ := insert y b
          σ₁.card = 2 ∧ b ⊂ σ₁ ∧ σ₁ ⊂ a ∧
          (σ₁ ∈ sdBdryVerts K.n tris_D → (a, σ₁) ∈ sdMidpointFinset K tris_D) ∧
          (σ₁ ∉ sdBdryVerts K.n tris_D →
            σ₁ ∈ I₀ ∧ (σ₁, b) ∈ sdMidpointFinset K tris_D) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hya, hynotb⟩
        let σ₁ := insert y b
        have hc2 : σ₁.card = 2 := by dsimp only [σ₁]; rw [Finset.card_insert_of_notMem hynotb, hb1]
        have hb_s1 : b ⊂ σ₁ := hSsubOfCard (Finset.subset_insert y b : b ⊆ σ₁) (by omega)
        have hs1_a : σ₁ ⊂ a :=
          hSsubOfCard (Finset.insert_subset_iff.mpr ⟨hya, hba.1⟩ : σ₁ ⊆ a) (by omega)
        have hs1_ne : σ₁.Nonempty := Finset.insert_nonempty y b
        have hs1_comp : σ₁ ∈ combSimplices K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_ne, t_a, ht_a,
            Finset.Subset.trans hs1_a.1 ha_sub_t⟩
        have hs1_disk : σ₁ ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_ne, a, ha_D, hs1_a.1⟩
        refine ⟨hc2, hb_s1, hs1_a, ?_, ?_⟩
        · intro hbd
          have hnot_int : σ₁ ∉ I₀ := fun hi => (Finset.mem_sdiff.mp hi).2 hbd
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨ha_I₀, Finset.mem_sdiff.mpr ⟨hs1_comp, hnot_int⟩⟩, Or.inr hs1_a⟩
        · intro hnbd
          have hint : σ₁ ∈ I₀ := Finset.mem_sdiff.mpr ⟨hs1_disk, hnbd⟩
          exact ⟨hint, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hint, hab_prod.2⟩, Or.inr hb_s1⟩⟩
      let wB1 : Fin K.n → Fin N_S := fun y =>
        if insert y b ∈ sdBdryVerts K.n tris_D then mkM a (insert y b) else mkM (insert y b) b
      have hwB1_ne_v : ∀ y ∈ S₁, wB1 y ≠ v := by
        intro y hy heq
        obtain ⟨hc2, _, _, hmI, hmII⟩ := hMidB1 y hy
        dsimp only [wB1] at heq
        split_ifs at heq with hbd
        · have hb_eq := ((hMkM_eq_v (hmI hbd)).mp heq).2
          rw [← hb_eq] at hb1; omega
        · have ha_eq := ((hMkM_eq_v (hmII hbd).2).mp heq).1
          rw [← ha_eq] at ha3; omega
      rw [← hS₁_card]
      symm
      refine Finset.card_bij (fun y _ => ({v, wB1 y} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hc2, hb_s1, hs1_a, hmI, hmII⟩ := hMidB1 y hy
        refine Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨b, insert y b, a, ha_D, hb_bdry, hb1,
          hc2, hb_s1, hs1_a, ?_⟩, Finset.mem_insert_self _ _⟩
        dsimp only [wB1]
        by_cases hbd : insert y b ∈ sdBdryVerts K.n tris_D
        · rw [if_pos hbd]
          exact Or.inl ⟨hab, hmI hbd, hbd, by rw [hMkM_eq hab, hMkM_eq (hmI hbd), hMkM_ab]⟩
        · rw [if_neg hbd]
          exact Or.inr ⟨(hmII hbd).2, hab, (hmII hbd).1, by
            rw [hMkM_eq (hmII hbd).2, hMkM_eq hab, hMkM_ab, Finset.pair_comm]⟩
      · intro y₁ hy₁ y₂ hy₂ hEq
        have hw1_mem : wB1 y₁ ∈ ({v, wB1 y₂} : Finset (Fin N_S)) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hw_eq : wB1 y₁ = wB1 y₂ := by
          rcases Finset.mem_insert.mp hw1_mem with h | h
          · exact absurd h (hwB1_ne_v y₁ hy₁)
          · exact Finset.mem_singleton.mp h
        obtain ⟨hc2_1, _, _, hmI_1, hmII_1⟩ := hMidB1 y₁ hy₁
        obtain ⟨hc2_2, _, _, hmI_2, hmII_2⟩ := hMidB1 y₂ hy₂
        have hins_eq : insert y₁ b = insert y₂ b := by
          dsimp only [wB1] at hw_eq
          by_cases hbd1 : insert y₁ b ∈ sdBdryVerts K.n tris_D <;>
            by_cases hbd2 : insert y₂ b ∈ sdBdryVerts K.n tris_D
          · rw [if_pos hbd1, if_pos hbd2] at hw_eq
            exact ((hMkM_inj (hmI_1 hbd1) (hmI_2 hbd2)).mp hw_eq).2
          · rw [if_pos hbd1, if_neg hbd2] at hw_eq
            exfalso
            have ha_eq := ((hMkM_inj (hmI_1 hbd1) (hmII_2 hbd2).2).mp hw_eq).1
            rw [ha_eq] at ha3; omega
          · rw [if_neg hbd1, if_pos hbd2] at hw_eq
            exfalso
            have ha_eq := ((hMkM_inj (hmII_1 hbd1).2 (hmI_2 hbd2)).mp hw_eq).1
            rw [← ha_eq] at ha3; omega
          · rw [if_neg hbd1, if_neg hbd2] at hw_eq
            exact ((hMkM_inj (hmII_1 hbd1).2 (hmII_2 hbd2).2).mp hw_eq).1
        have hy₁_not_b : y₁ ∉ b := (Finset.mem_sdiff.mp hy₁).2
        have hm : y₁ ∈ insert y₂ b := by rw [← hins_eq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · exact absurd h hy₁_not_b
      · intro e_S he_S
        rcases Finset.mem_filter.mp he_S with ⟨he_bd, hve⟩
        obtain ⟨σ₀', σ₁', f', hf'_D, _, hσ₀'_1, hσ₁'_2, h01', h1f', hType⟩ :=
          (hSpec.2 e_S).mp he_bd
        have hf'3 : f'.card = 3 := hDisk.2.2.1 f' hf'_D
        rcases hType with ⟨h₁', h₂', hσ₁'_bd, rfl⟩ | ⟨h₁', h₂', hσ₁'_int, rfl⟩
        · rw [hMkM_eq h₁', hMkM_eq h₂'] at hve ⊢
          have hv_eq : f' = a ∧ σ₀' = b := by
            rcases Finset.mem_insert.mp hve with hv1 | hv2
            · exact (hMkM_eq_v h₁').mp hv1.symm
            · exfalso
              have hb_eq := ((hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm).2
              rw [hb_eq] at hσ₁'_2; omega
          rcases hv_eq with ⟨hf'_eq, h0_eq⟩
          rw [hf'_eq] at h1f' ⊢
          rw [h0_eq] at h01' ⊢
          have hsdiff1 : (σ₁' \ b).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h01'.1, hσ₁'_2, hb1]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff1
          have hy_mem : y ∈ σ₁' \ b := by rw [hy_eq]; exact Finset.mem_singleton_self y
          rcases Finset.mem_sdiff.mp hy_mem with ⟨hy_s1, hy_not_b⟩
          have hins_eq : insert y b = σ₁' :=
            Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hy_s1, h01'.1⟩)
              (by rw [Finset.card_insert_of_notMem hy_not_b, hb1, hσ₁'_2])
          refine ⟨y, Finset.mem_sdiff.mpr ⟨h1f'.1 hy_s1, hy_not_b⟩, ?_⟩
          dsimp only [wB1]
          rw [hins_eq, if_pos hσ₁'_bd, hMkM_ab]
        · rw [hMkM_eq h₁', hMkM_eq h₂'] at hve ⊢
          have hv_eq : f' = a ∧ σ₀' = b := by
            rcases Finset.mem_insert.mp hve with hv1 | hv2
            · exfalso
              have ha_eq := ((hMkM_eq_v h₁').mp hv1.symm).1
              rw [ha_eq] at hσ₁'_2; omega
            · exact (hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm
          rcases hv_eq with ⟨hf'_eq, h0_eq⟩
          rw [hf'_eq] at h1f' ⊢
          rw [h0_eq] at h01' ⊢
          have hsdiff1 : (σ₁' \ b).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h01'.1, hσ₁'_2, hb1]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff1
          have hy_mem : y ∈ σ₁' \ b := by rw [hy_eq]; exact Finset.mem_singleton_self y
          rcases Finset.mem_sdiff.mp hy_mem with ⟨hy_s1, hy_not_b⟩
          have hins_eq : insert y b = σ₁' :=
            Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hy_s1, h01'.1⟩)
              (by rw [Finset.card_insert_of_notMem hy_not_b, hb1, hσ₁'_2])
          have hσ₁'_nbd : σ₁' ∉ sdBdryVerts K.n tris_D := (Finset.mem_sdiff.mp hσ₁'_int).2
          refine ⟨y, Finset.mem_sdiff.mpr ⟨h1f'.1 hy_s1, hy_not_b⟩, ?_⟩
          dsimp only [wB1]
          rw [hins_eq, if_neg hσ₁'_nbd, hMkM_ab, Finset.pair_comm]
    · 
      obtain ⟨ha3, _, ⟨t_a, ht_a, ha_sub_t⟩⟩ := hDiskTriProps a ha_D
      rcases (Finset.mem_filter.mp hb_bdry).2 with ⟨_, e_D, he_D, hb_sub_eD⟩
      have hMidB2 : ∀ x ∈ b,
          ({x} : Finset (Fin K.n)) ∈ sdBdryVerts K.n tris_D ∧
          ({x} : Finset (Fin K.n)) ⊂ b ∧
          (a, ({x} : Finset (Fin K.n))) ∈ sdMidpointFinset K tris_D := by
        intro x hxb
        have hx_bd : ({x} : Finset (Fin K.n)) ∈ sdBdryVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty x, e_D, he_D,
            Finset.Subset.trans (Finset.singleton_subset_iff.mpr hxb) hb_sub_eD⟩
        have hx_ssub_b : ({x} : Finset (Fin K.n)) ⊂ b :=
          hSsubOfCard (Finset.singleton_subset_iff.mpr hxb)
            (by rw [Finset.card_singleton]; omega)
        have hx_comp : ({x} : Finset (Fin K.n)) ∈ combSimplices K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty x, t_a, ht_a,
            Finset.Subset.trans (Finset.singleton_subset_iff.mpr (hba.1 hxb)) ha_sub_t⟩
        have hx_not_int : ({x} : Finset (Fin K.n)) ∉ I₀ :=
          fun hi => (Finset.mem_sdiff.mp hi).2 hx_bd
        exact ⟨hx_bd, hx_ssub_b, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha_I₀, Finset.mem_sdiff.mpr ⟨hx_comp, hx_not_int⟩⟩,
          Or.inr (ssubset_trans hx_ssub_b hba)⟩⟩
      rw [← hb2]
      symm
      refine Finset.card_bij (fun x _ => ({mkM a {x}, v} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx_bd, hx_ssub, hm1⟩ := hMidB2 x hx
        refine Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨{x}, b, a, ha_D, hx_bd,
          Finset.card_singleton x, hb2, hx_ssub, hba,
          Or.inl ⟨hm1, hab, hb_bdry, by rw [hMkM_eq hm1, hMkM_eq hab, hMkM_ab]⟩⟩,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        obtain ⟨_, _, hm1_1⟩ := hMidB2 x₁ hx₁
        obtain ⟨_, _, hm1_2⟩ := hMidB2 x₂ hx₂
        have hne_v : mkM a {x₁} ≠ v := by
          intro h
          have hb_eq := ((hMkM_eq_v hm1_1).mp h).2
          have hc : ({x₁} : Finset (Fin K.n)).card = 1 := Finset.card_singleton x₁
          rw [hb_eq] at hc; omega
        have hm : mkM a {x₁} ∈ ({mkM a {x₂}, v} : Finset (Fin N_S)) := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        have hmk_eq : mkM a {x₁} = mkM a {x₂} := by
          rcases Finset.mem_insert.mp hm with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.mp h) hne_v
        have hsing_eq : ({x₁} : Finset (Fin K.n)) = {x₂} :=
          ((hMkM_inj hm1_1 hm1_2).mp hmk_eq).2
        exact Finset.singleton_injective hsing_eq
      · intro e_S he_S
        rcases Finset.mem_filter.mp he_S with ⟨he_bd, hve⟩
        obtain ⟨σ₀', σ₁', f', hf'_D, _, hσ₀'_1, hσ₁'_2, h01', _, hType⟩ :=
          (hSpec.2 e_S).mp he_bd
        rcases hType with ⟨h₁', h₂', _, rfl⟩ | ⟨h₁', h₂', _, rfl⟩
        · rw [hMkM_eq h₁', hMkM_eq h₂'] at hve ⊢
          have hv_eq : f' = a ∧ σ₁' = b := by
            rcases Finset.mem_insert.mp hve with hv1 | hv2
            · exfalso
              have hb_eq := ((hMkM_eq_v h₁').mp hv1.symm).2
              rw [hb_eq] at hσ₀'_1; omega
            · exact (hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm
          rcases hv_eq with ⟨hf'_eq, h1_eq⟩
          rw [hf'_eq, h1_eq, hMkM_ab]
          rw [h1_eq] at h01'
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hσ₀'_1
          rw [hx_eq] at h01' ⊢
          exact ⟨x, Finset.singleton_subset_iff.mp h01'.1, rfl⟩
        · exfalso
          rw [hMkM_eq h₁', hMkM_eq h₂'] at hve
          rcases Finset.mem_insert.mp hve with hv1 | hv2
          · have hb_eq := ((hMkM_eq_v h₁').mp hv1.symm).2
            rw [hb_eq] at hσ₀'_1; omega
          · have hb_eq := ((hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm).2
            rw [hb_eq] at hσ₀'_1; omega
    · 
      rcases Finset.mem_sdiff.mp ha_I₀ with ⟨ha_disk, ha_not_bd⟩
      rcases (Finset.mem_filter.mp ha_disk).2 with ⟨ha_ne, f_wit, hf_wit, ha_sub_fwit⟩
      have ha_edge : a ∈ surf2Edges K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, f_wit, hf_wit, ha_sub_fwit⟩
      have ha_not_bdE : a ∉ surf2BdryEdges K.n tris_D := fun hbe =>
        ha_not_bd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, a, hbe, Finset.Subset.refl a⟩)
      have hlen_Da : (tris_D.filter (fun f => decide (a ⊆ f))).length = 2 := by
        rcases hDisk.2.2.2.1 a ha_edge with h1 | h2
        · exact absurd (Finset.mem_filter.mpr ⟨ha_edge, h1⟩) ha_not_bdE
        · exact h2
      let L_a := tris_D.filter (fun f => decide (a ⊆ f))
      let D_a : Finset (Finset (Fin K.n)) := L_a.toFinset
      have hDa_card : D_a.card = 2 := by
        dsimp only [D_a, L_a]
        rw [List.toFinset_card_of_nodup (hDisk.2.1.filter _), hlen_Da]
      have hMidB3 : ∀ f ∈ D_a,
          f ∈ tris_D ∧ f.card = 3 ∧ a ⊂ f ∧ (f, b) ∈ sdMidpointFinset K tris_D := by
        intro f hf
        have hfm : f ∈ L_a := List.mem_toFinset.mp hf
        rcases List.mem_filter.mp hfm with ⟨hf_D, ha_sub_f_b⟩
        have ha_sub_f : a ⊆ f := of_decide_eq_true ha_sub_f_b
        obtain ⟨hf3, hf_I₀, _⟩ := hDiskTriProps f hf_D
        have ha_ssub_f : a ⊂ f := hSsubOfCard ha_sub_f (by omega)
        exact ⟨hf_D, hf3, ha_ssub_f, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hf_I₀, hab_prod.2⟩, Or.inr (ssubset_trans hba ha_ssub_f)⟩⟩
      rw [← hDa_card]
      symm
      refine Finset.card_bij (fun f _ => ({v, mkM f b} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hf_D, _, ha_ssub_f, hm2⟩ := hMidB3 f hf
        exact Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨b, a, f, hf_D, hb_bdry, hb1, ha2,
          hba, ha_ssub_f, Or.inr ⟨hab, hm2, ha_I₀, by rw [hMkM_eq hab, hMkM_eq hm2, hMkM_ab]⟩⟩,
          Finset.mem_insert_self _ _⟩
      · intro f₁ hf₁ f₂ hf₂ hEq
        obtain ⟨_, hf₁_3, _, hm2_1⟩ := hMidB3 f₁ hf₁
        obtain ⟨_, _, _, hm2_2⟩ := hMidB3 f₂ hf₂
        have hne_v : mkM f₁ b ≠ v := by
          intro h
          have ha_eq := ((hMkM_eq_v hm2_1).mp h).1
          rw [ha_eq] at hf₁_3; omega
        have hm : mkM f₁ b ∈ ({v, mkM f₂ b} : Finset (Fin N_S)) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmk_eq : mkM f₁ b = mkM f₂ b := by
          rcases Finset.mem_insert.mp hm with h | h
          · exact absurd h hne_v
          · exact Finset.mem_singleton.mp h
        exact ((hMkM_inj hm2_1 hm2_2).mp hmk_eq).1
      · intro e_S he_S
        rcases Finset.mem_filter.mp he_S with ⟨he_bd, hve⟩
        obtain ⟨σ₀', σ₁', f', hf'_D, _, hσ₀'_1, hσ₁'_2, _, h1f', hType⟩ :=
          (hSpec.2 e_S).mp he_bd
        have hf'3 : f'.card = 3 := hDisk.2.2.1 f' hf'_D
        rcases hType with ⟨h₁', h₂', _, rfl⟩ | ⟨h₁', h₂', _, rfl⟩
        · exfalso
          rw [hMkM_eq h₁', hMkM_eq h₂'] at hve
          rcases Finset.mem_insert.mp hve with hv1 | hv2
          · have ha_eq := ((hMkM_eq_v h₁').mp hv1.symm).1
            rw [ha_eq] at hf'3; omega
          · have ha_eq := ((hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm).1
            rw [ha_eq] at hf'3; omega
        · rw [hMkM_eq h₁', hMkM_eq h₂'] at hve ⊢
          have hv_eq : σ₁' = a ∧ σ₀' = b := by
            rcases Finset.mem_insert.mp hve with hv1 | hv2
            · exact (hMkM_eq_v h₁').mp hv1.symm
            · exfalso
              have ha_eq := ((hMkM_eq_v h₂').mp (Finset.mem_singleton.mp hv2).symm).1
              rw [ha_eq] at hf'3; omega
          rcases hv_eq with ⟨h1_eq, h0_eq⟩
          rw [h1_eq] at h1f' ⊢
          rw [h0_eq, hMkM_ab]
          exact ⟨f', List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf'_D, decide_eq_true h1f'.1⟩), rfl⟩
  exact ⟨hConnLk, hBdryDegs, hIntDeg2⟩


theorem slice_one_skeleton_connected : ∀ (M : Set R3) (K : CombMan3) (tris_D : List (Finset (Fin K.n))),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsSimpleGraphConn (surf2Verts (sliceN K tris_D) (sliceTris K tris_D)) (sliceTris K tris_D) :=
by
  intro M K tris_D hValid hFaces hDisk
  let N_S : ℕ := sliceN K tris_D
  let tris_S : List (Finset (Fin N_S)) := sliceTris K tris_D
  let I₀ : Finset (Finset (Fin K.n)) := sdIntVerts K.n tris_D
  let R_S : Fin N_S → Fin N_S → Prop := fun a b => ∃ c ∈ tris_S, a ∈ c ∧ b ∈ c

  
  have hSymm_RS : ∀ {x y : Fin N_S},
      Relation.ReflTransGen R_S x y → Relation.ReflTransGen R_S y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨T, hT, h1, h2⟩
      exact Relation.ReflTransGen.head ⟨T, hT, h2, h1⟩ ih

  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (K.pos t.2.1 - K.pos t.1)
        (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) :=
      hValid.2.2.2.1 t ht
    have h0_apply : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
    have hne01 : t.1 ≠ t.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]
        simp only [det3Vec, h0_apply]; ring
      linarith
    have hne02 : t.1 ≠ t.2.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]
        simp only [det3Vec, h0_apply]; ring
      linarith
    have hne03 : t.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [← heq, sub_self]
        simp only [det3Vec, h0_apply]; ring
      linarith
    have hne12 : t.2.1 ≠ t.2.2.1 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    have hne13 : t.2.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    have hne23 : t.2.2.1 ≠ t.2.2.2 := by
      intro heq
      have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [heq]; unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]),
        Finset.card_singleton]

  have hTetsNodup : K.tets.Nodup := List.Nodup.of_map tetFinset hValid.2.1

  have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g →
      ∃ t ∈ K.tets, g ⊆ tetFinset t := by
    intro g hg
    cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
    | nil =>
      have hlen := hg.2
      rw [hL] at hlen
      simp at hlen
    | cons t rest =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩

  have hI0Props : ∀ a ∈ I₀, a.Nonempty ∧ a.card ≤ 3 ∧ ∃ f ∈ tris_D, a ⊆ f := by
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨ha_disk, _⟩
    rcases (Finset.mem_filter.mp ha_disk).2 with ⟨ha_ne, f, hf_D, ha_sub⟩
    have hf3 : f.card = 3 := hDisk.2.2.1 f hf_D
    exact ⟨ha_ne, hf3 ▸ Finset.card_le_card ha_sub, f, hf_D, ha_sub⟩

  have hTetNotI0 : ∀ t ∈ K.tets, tetFinset t ∉ I₀ := by
    intro t ht hmem
    have hle3 : (tetFinset t).card ≤ 3 := (hI0Props _ hmem).2.1
    have hc4 : (tetFinset t).card = 4 := hTetCard4 t ht
    omega

  have hDiskTriInI0 : ∀ f ∈ tris_D, f ∈ I₀ := by
    intro f hf
    have hf3 : f.card = 3 := hDisk.2.2.1 f hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    have hf_disk : f ∈ sdDiskVerts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne, f, hf, Finset.Subset.refl f⟩
    have hf_not_bdry : f ∉ sdBdryVerts K.n tris_D := by
      intro hfb
      rcases (Finset.mem_filter.mp hfb).2 with ⟨_, e, he_bdry, hf_sub_e⟩
      have he_edge : e ∈ surf2Edges K.n tris_D := (Finset.mem_filter.mp he_bdry).1
      have he2 : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
      have hle : f.card ≤ e.card := Finset.card_le_card hf_sub_e
      omega
    exact Finset.mem_sdiff.mpr ⟨hf_disk, hf_not_bdry⟩

  let mkMid : ∀ (a b : Finset (Fin K.n)),
      (a, b) ∈ sdMidpointFinset K tris_D → Fin N_S :=
    fun a b h => sliceEquiv K tris_D ⟨(a, b), h⟩

  have hMkMidCongr : ∀ {a₁ a₂ b₁ b₂ : Finset (Fin K.n)}
      {h₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D}
      {h₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D},
      a₁ = a₂ → b₁ = b₂ → mkMid a₁ b₁ h₁ = mkMid a₂ b₂ h₂ := by
    rintro a₁ _ b₁ _ _ _ rfl rfl
    rfl

  have hAnchorMem : ∀ (a : Finset (Fin K.n)), a ∈ I₀ →
      ∀ t ∈ K.tets, a ⊆ tetFinset t →
      (a, tetFinset t) ∈ sdMidpointFinset K tris_D := by
    intro a ha t ht hat
    have ht_c4 : (tetFinset t).card = 4 := hTetCard4 t ht
    have ht_ne : (tetFinset t).Nonempty := Finset.card_pos.mp (by omega)
    have ht_simp : tetFinset t ∈ combSimplices K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ne, t, ht, Finset.Subset.refl _⟩
    have ht_not : tetFinset t ∉ I₀ := hTetNotI0 t ht
    have hne : a ≠ tetFinset t := fun hEq => ht_not (hEq ▸ ha)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨ht_simp, ht_not⟩⟩,
       Or.inl (ssubset_of_subset_of_ne hat hne)⟩

  
  have hSsubOfLt : ∀ {X Y : Finset (Fin K.n)}, X ⊆ Y → X.card < Y.card → X ⊂ Y := by
    intro X Y hXY hlt
    exact ssubset_of_subset_of_ne hXY (fun hEq => Nat.ne_of_lt hlt (congrArg Finset.card hEq))

  have hStepUp : ∀ (A B : Finset (Fin K.n)), A ⊆ B → A.card < B.card →
      ∃ A' : Finset (Fin K.n), A ⊂ A' ∧ A' ⊆ B ∧ A'.card = A.card + 1 := by
    intro A B hAB hlt
    have hpos : 0 < (B \ A).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxA⟩
    exact ⟨insert x A, Finset.ssubset_insert hxA,
      Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩, Finset.card_insert_of_notMem hxA⟩

  have hStepDown : ∀ (B : Finset (Fin K.n)), 1 < B.card →
      ∃ A' : Finset (Fin K.n), A'.Nonempty ∧ A' ⊂ B ∧ A'.card = B.card - 1 := by
    intro B hB
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hcard : (B.erase x).card = B.card - 1 := Finset.card_erase_of_mem hx
    exact ⟨B.erase x, Finset.card_pos.mp (by omega), Finset.erase_ssubset hx, hcard⟩

  have hChainToFlag : ∀ t ∈ K.tets, ∀ (s₁ s₂ : Finset (Fin K.n)),
      s₁.Nonempty → s₁ ⊆ s₂ → s₂ ⊆ tetFinset t →
      ∃ σ₀ σ₁ σ₂ : Finset (Fin K.n),
        (σ₀, σ₁, σ₂, tetFinset t) ∈ sliceFlagsFinset K ∧
        s₁ ∈ ([σ₀, σ₁, σ₂, tetFinset t] : List (Finset (Fin K.n))) ∧
        s₂ ∈ ([σ₀, σ₁, σ₂, tetFinset t] : List (Finset (Fin K.n))) := by
    intro t ht s₁ s₂ hs₁_ne hs₁₂ hs₂S
    let S := tetFinset t
    have hS4 : S.card = 4 := hTetCard4 t ht
    have hS_map : S ∈ K.tets.map tetFinset := List.mem_map.mpr ⟨t, ht, rfl⟩
    have hs₁_ge1 : 1 ≤ s₁.card := Finset.one_le_card.mpr hs₁_ne
    have hs₁_le_s₂ : s₁.card ≤ s₂.card := Finset.card_le_card hs₁₂
    have hs₂_le4 : s₂.card ≤ 4 := hS4 ▸ Finset.card_le_card hs₂S
    have hs₁S : s₁ ⊆ S := hs₁₂.trans hs₂S
    have hCases1 : s₁.card = 4 ∨ s₁.card = 3 ∨ s₁.card = 2 ∨ s₁.card = 1 := by omega
    rcases hCases1 with hc1_4 | hc1_3 | hc1_2 | hc1_1
    · have hs₁_eq : s₁ = S := Finset.eq_of_subset_of_card_le hs₁S (by omega)
      have hs₂_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs₂S (by omega)
      obtain ⟨σ₂, _, h2S, hc2⟩ := hStepDown S (by omega)
      obtain ⟨σ₁, _, h12, hc1⟩ := hStepDown σ₂ (by omega)
      obtain ⟨σ₀, h0_ne, h01, _⟩ := hStepDown σ₁ (by omega)
      refine ⟨σ₀, σ₁, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, h2S, hS_map⟩,
        ?_, ?_⟩
      · simp [hs₁_eq, S]
      · simp [hs₂_eq, S]
    · obtain ⟨σ₁, _, h12, hc1⟩ := hStepDown s₁ (by omega)
      obtain ⟨σ₀, h0_ne, h01, _⟩ := hStepDown σ₁ (by omega)
      have hs₁_lt_S : s₁ ⊂ S := hSsubOfLt hs₁S (by omega)
      refine ⟨σ₀, σ₁, s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, hs₁_lt_S, hS_map⟩,
        by simp, ?_⟩
      have hCases2 : s₂.card = 3 ∨ s₂.card = 4 := by omega
      rcases hCases2 with hc2_3 | hc2_4
      · have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs₁₂ (by omega)
        simp [← hs_eq]
      · have hs₂_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs₂S (by omega)
        simp [hs₂_eq, S]
    · obtain ⟨σ₀, h0_ne, h01, _⟩ := hStepDown s₁ (by omega)
      have hCases2 : s₂.card = 2 ∨ s₂.card = 3 ∨ s₂.card = 4 := by omega
      rcases hCases2 with hc2_2 | hc2_3 | hc2_4
      · have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs₁₂ (by omega)
        obtain ⟨σ₂, h12, h2_sub, hc2⟩ := hStepUp s₁ S hs₁S (by omega)
        have h2S : σ₂ ⊂ S := hSsubOfLt h2_sub (by omega)
        exact ⟨σ₀, s₁, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp [← hs_eq]⟩
      · have h12 : s₁ ⊂ s₂ := hSsubOfLt hs₁₂ (by omega)
        have h2S : s₂ ⊂ S := hSsubOfLt hs₂S (by omega)
        exact ⟨σ₀, s₁, s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp⟩
      · have hs₂_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs₂S (by omega)
        obtain ⟨σ₂, h12, h2_sub, hc2⟩ := hStepUp s₁ S hs₁S (by omega)
        have h2S : σ₂ ⊂ S := hSsubOfLt h2_sub (by omega)
        exact ⟨σ₀, s₁, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp [hs₂_eq, S]⟩
    · have hCases2 : s₂.card = 1 ∨ s₂.card = 2 ∨ s₂.card = 3 ∨ s₂.card = 4 := by omega
      rcases hCases2 with hc2_1 | hc2_2 | hc2_3 | hc2_4
      · have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs₁₂ (by omega)
        obtain ⟨σ₁, h01, h1_sub, hc1⟩ := hStepUp s₁ S hs₁S (by omega)
        obtain ⟨σ₂, h12, h2_sub, hc2⟩ := hStepUp σ₁ S h1_sub (by omega)
        have h2S : σ₂ ⊂ S := hSsubOfLt h2_sub (by omega)
        exact ⟨s₁, σ₁, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp [← hs_eq]⟩
      · have h01 : s₁ ⊂ s₂ := hSsubOfLt hs₁₂ (by omega)
        obtain ⟨σ₂, h12, h2_sub, hc2⟩ := hStepUp s₂ S hs₂S (by omega)
        have h2S : σ₂ ⊂ S := hSsubOfLt h2_sub (by omega)
        exact ⟨s₁, s₂, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp⟩
      · obtain ⟨σ₁, h01, h1_sub, hc1⟩ := hStepUp s₁ s₂ hs₁₂ (by omega)
        have h12 : σ₁ ⊂ s₂ := hSsubOfLt h1_sub (by omega)
        have h2S : s₂ ⊂ S := hSsubOfLt hs₂S (by omega)
        exact ⟨s₁, σ₁, s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp⟩
      · have hs₂_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs₂S (by omega)
        obtain ⟨σ₁, h01, h1_sub, hc1⟩ := hStepUp s₁ S hs₁S (by omega)
        obtain ⟨σ₂, h12, h2_sub, hc2⟩ := hStepUp σ₁ S h1_sub (by omega)
        have h2S : σ₂ ⊂ S := hSsubOfLt h2_sub (by omega)
        exact ⟨s₁, σ₁, σ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, h01, h12, h2S, hS_map⟩,
          by simp, by simp [hs₂_eq, S]⟩

  
  have hFlagPairMem : ∀ {σ₀ σ₁ σ₂ σ₃ a b : Finset (Fin K.n)},
      (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K →
      a ∈ ([σ₀, σ₁, σ₂, σ₃] : List (Finset (Fin K.n))) →
      b ∈ ([σ₀, σ₁, σ₂, σ₃] : List (Finset (Fin K.n))) →
      a ∈ I₀ → b ∉ I₀ →
      (a, b) ∈ sdMidpointFinset K tris_D := by
    intro σ₀ σ₁ σ₂ σ₃ a b hfl ha_L hb_L ha_I hb_nI
    rcases (Finset.mem_filter.mp hfl).2 with ⟨h0_ne, h01, h12, h23, h3_map⟩
    rcases List.mem_map.mp h3_map with ⟨t, ht, ht_eq⟩
    have h02 : σ₀ ⊂ σ₂ := h01.trans h12
    have h03 : σ₀ ⊂ σ₃ := h02.trans h23
    have h13 : σ₁ ⊂ σ₃ := h12.trans h23
    have hb_bounds : σ₀ ⊆ b ∧ b ⊆ σ₃ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_L
      rcases hb_L with rfl | rfl | rfl | rfl
      · exact ⟨Finset.Subset.refl _, le_of_lt h03⟩
      · exact ⟨le_of_lt h01, le_of_lt h13⟩
      · exact ⟨le_of_lt h02, le_of_lt h23⟩
      · exact ⟨le_of_lt h03, Finset.Subset.refl _⟩
    have hb_simp : b ∈ combSimplices K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono hb_bounds.1,
        t, ht, ht_eq ▸ hb_bounds.2⟩
    have hab_ne : a ≠ b := fun hEq => hb_nI (hEq ▸ ha_I)
    have hcmp : a ⊂ b ∨ b ⊂ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_L hb_L
      rcases ha_L with rfl | rfl | rfl | rfl <;> rcases hb_L with rfl | rfl | rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl h01
      · exact Or.inl h02
      · exact Or.inl h03
      · exact Or.inr h01
      · exact absurd rfl hab_ne
      · exact Or.inl h12
      · exact Or.inl h13
      · exact Or.inr h02
      · exact Or.inr h12
      · exact absurd rfl hab_ne
      · exact Or.inl h23
      · exact Or.inr h03
      · exact Or.inr h13
      · exact Or.inr h23
      · exact absurd rfl hab_ne
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha_I, Finset.mem_sdiff.mpr ⟨hb_simp, hb_nI⟩⟩, hcmp⟩

  have hPairOptEval : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K tris_D),
      slicePairOpt K tris_D a b = some (mkMid a b h) := by
    intro a b h
    simp only [slicePairOpt, h, ↓reduceDIte]
    rfl

  have hTriOptEval : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
      (h₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
      (h₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D)
      (h₃ : (a₃, b₃) ∈ sdMidpointFinset K tris_D),
      sliceTriOpt K tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
        [{mkMid a₁ b₁ h₁, mkMid a₂ b₂ h₂, mkMid a₃ b₃ h₃}] := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
    dsimp only [sliceTriOpt]
    rw [hPairOptEval a₁ b₁ h₁, hPairOptEval a₂ b₂ h₂, hPairOptEval a₃ b₃ h₃]

  let flagTris :
      (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
      List (Finset (Fin N_S)) := fun fl =>
    let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
    let A := L.filter (fun s => decide (s ∈ I₀))
    let B := L.filter (fun s => decide (s ∉ I₀))
    match A, B with
    | [a₀], [b₀, b₁, b₂] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
    | [a₀, a₁, a₂], [b₀] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
    | [a₀, a₁], [b₀, b₁] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
        sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
    | _, _ => []

  have hTrisS_eq : tris_S = ((sliceFlagsFinset K).toList).flatMap flagTris := rfl

  have hFlagTriMem : ∀ {fl} {T : Finset (Fin N_S)},
      fl ∈ sliceFlagsFinset K → T ∈ flagTris fl → T ∈ tris_S := by
    intro fl T hfl hT
    rw [hTrisS_eq]
    exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hT⟩

  have hArm13 : ∀ {σ₀ σ₁ σ₂ σ₃ x₀ y₀ y₁ y₂ a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K)
      (_hA : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∈ I₀)) = [x₀])
      (_hB : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∉ I₀)) = [y₀, y₁, y₂])
      (_ha₁L : a₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₁L : b₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₂L : a₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₂L : b₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₁ : a₁ ∈ I₀) (_hb₁ : b₁ ∉ I₀) (_ha₂ : a₂ ∈ I₀) (_hb₂ : b₂ ∉ I₀)
      (hm₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
      (hm₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
      mkMid a₁ b₁ hm₁ ∈ surf2Verts N_S tris_S ∧
      Relation.ReflTransGen R_S (mkMid a₁ b₁ hm₁) (mkMid a₂ b₂ hm₂) := by
    intro σ₀ σ₁ σ₂ σ₃ x₀ y₀ y₁ y₂ a₁ b₁ a₂ b₂ hfl hA hB
      ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    let L := ([σ₀, σ₁, σ₂, σ₃] : List (Finset (Fin K.n)))
    have hx₀_f : x₀ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hy₀_f : y₀ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hy₁_f : y₁ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hy₂_f : y₂ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hx₀ : x₀ ∈ L ∧ x₀ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₀_f).1, of_decide_eq_true (List.mem_filter.mp hx₀_f).2⟩
    have hy₀ : y₀ ∈ L ∧ y₀ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₀_f).1, of_decide_eq_true (List.mem_filter.mp hy₀_f).2⟩
    have hy₁ : y₁ ∈ L ∧ y₁ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₁_f).1, of_decide_eq_true (List.mem_filter.mp hy₁_f).2⟩
    have hy₂ : y₂ ∈ L ∧ y₂ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₂_f).1, of_decide_eq_true (List.mem_filter.mp hy₂_f).2⟩
    have hp₀ := hFlagPairMem hfl hx₀.1 hy₀.1 hx₀.2 hy₀.2
    have hp₁ := hFlagPairMem hfl hx₀.1 hy₁.1 hx₀.2 hy₁.2
    have hp₂ := hFlagPairMem hfl hx₀.1 hy₂.1 hx₀.2 hy₂.2
    let T : Finset (Fin N_S) := {mkMid x₀ y₀ hp₀, mkMid x₀ y₁ hp₁, mkMid x₀ y₂ hp₂}
    have hT_mem : T ∈ tris_S := by
      refine hFlagTriMem hfl ?_
      dsimp only [flagTris]
      change T ∈ (match L.filter (fun s => decide (s ∈ I₀)),
                        L.filter (fun s => decide (s ∉ I₀)) with
        | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => [])
      rw [hA, hB]
      dsimp only
      rw [hTriOptEval x₀ y₀ x₀ y₁ x₀ y₂ hp₀ hp₁ hp₂]
      exact List.mem_singleton_self T
    have hInT : ∀ {a b : Finset (Fin K.n)} (haL : a ∈ L) (hbL : b ∈ L)
        (haI : a ∈ I₀) (hbnI : b ∉ I₀) (hm : (a, b) ∈ sdMidpointFinset K tris_D),
        mkMid a b hm ∈ T := by
      intro a b haL hbL haI hbnI hm
      have ha_mem : a ∈ [x₀] := hA ▸ List.mem_filter.mpr ⟨haL, decide_eq_true haI⟩
      have hb_mem : b ∈ [y₀, y₁, y₂] := hB ▸ List.mem_filter.mpr ⟨hbL, decide_eq_true hbnI⟩
      have ha_eq : a = x₀ := by simpa using ha_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with hb_eq | hb_eq | hb_eq
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₀)]; simp [T]
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₁)]; simp [T]
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₂)]; simp [T]
    have hin₁ := hInT ha₁L hb₁L ha₁ hb₁ hm₁
    have hin₂ := hInT ha₂L hb₂L ha₂ hb₂ hm₂
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT_mem, hin₁⟩,
      Relation.ReflTransGen.single ⟨T, hT_mem, hin₁, hin₂⟩⟩

  have hArm31 : ∀ {σ₀ σ₁ σ₂ σ₃ x₀ x₁ x₂ y₀ a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K)
      (_hA : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∈ I₀)) = [x₀, x₁, x₂])
      (_hB : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∉ I₀)) = [y₀])
      (_ha₁L : a₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₁L : b₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₂L : a₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₂L : b₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₁ : a₁ ∈ I₀) (_hb₁ : b₁ ∉ I₀) (_ha₂ : a₂ ∈ I₀) (_hb₂ : b₂ ∉ I₀)
      (hm₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
      (hm₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
      mkMid a₁ b₁ hm₁ ∈ surf2Verts N_S tris_S ∧
      Relation.ReflTransGen R_S (mkMid a₁ b₁ hm₁) (mkMid a₂ b₂ hm₂) := by
    intro σ₀ σ₁ σ₂ σ₃ x₀ x₁ x₂ y₀ a₁ b₁ a₂ b₂ hfl hA hB
      ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    let L := ([σ₀, σ₁, σ₂, σ₃] : List (Finset (Fin K.n)))
    have hx₀_f : x₀ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hx₁_f : x₁ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hx₂_f : x₂ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hy₀_f : y₀ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hx₀ : x₀ ∈ L ∧ x₀ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₀_f).1, of_decide_eq_true (List.mem_filter.mp hx₀_f).2⟩
    have hx₁ : x₁ ∈ L ∧ x₁ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₁_f).1, of_decide_eq_true (List.mem_filter.mp hx₁_f).2⟩
    have hx₂ : x₂ ∈ L ∧ x₂ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₂_f).1, of_decide_eq_true (List.mem_filter.mp hx₂_f).2⟩
    have hy₀ : y₀ ∈ L ∧ y₀ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₀_f).1, of_decide_eq_true (List.mem_filter.mp hy₀_f).2⟩
    have hp₀ := hFlagPairMem hfl hx₀.1 hy₀.1 hx₀.2 hy₀.2
    have hp₁ := hFlagPairMem hfl hx₁.1 hy₀.1 hx₁.2 hy₀.2
    have hp₂ := hFlagPairMem hfl hx₂.1 hy₀.1 hx₂.2 hy₀.2
    let T : Finset (Fin N_S) := {mkMid x₀ y₀ hp₀, mkMid x₁ y₀ hp₁, mkMid x₂ y₀ hp₂}
    have hT_mem : T ∈ tris_S := by
      refine hFlagTriMem hfl ?_
      dsimp only [flagTris]
      change T ∈ (match L.filter (fun s => decide (s ∈ I₀)),
                        L.filter (fun s => decide (s ∉ I₀)) with
        | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => [])
      rw [hA, hB]
      dsimp only
      rw [hTriOptEval x₀ y₀ x₁ y₀ x₂ y₀ hp₀ hp₁ hp₂]
      exact List.mem_singleton_self T
    have hInT : ∀ {a b : Finset (Fin K.n)} (haL : a ∈ L) (hbL : b ∈ L)
        (haI : a ∈ I₀) (hbnI : b ∉ I₀) (hm : (a, b) ∈ sdMidpointFinset K tris_D),
        mkMid a b hm ∈ T := by
      intro a b haL hbL haI hbnI hm
      have ha_mem : a ∈ [x₀, x₁, x₂] := hA ▸ List.mem_filter.mpr ⟨haL, decide_eq_true haI⟩
      have hb_mem : b ∈ [y₀] := hB ▸ List.mem_filter.mpr ⟨hbL, decide_eq_true hbnI⟩
      have hb_eq : b = y₀ := by simpa using hb_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
      rcases ha_mem with ha_eq | ha_eq | ha_eq
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₀)]; simp [T]
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₁)]; simp [T]
      · rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₂)]; simp [T]
    have hin₁ := hInT ha₁L hb₁L ha₁ hb₁ hm₁
    have hin₂ := hInT ha₂L hb₂L ha₂ hb₂ hm₂
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT_mem, hin₁⟩,
      Relation.ReflTransGen.single ⟨T, hT_mem, hin₁, hin₂⟩⟩

  have hArm22 : ∀ {σ₀ σ₁ σ₂ σ₃ x₀ x₁ y₀ y₁ a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K)
      (_hA : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∈ I₀)) = [x₀, x₁])
      (_hB : ([σ₀, σ₁, σ₂, σ₃] : List _).filter (fun s => decide (s ∉ I₀)) = [y₀, y₁])
      (_ha₁L : a₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₁L : b₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₂L : a₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₂L : b₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₁ : a₁ ∈ I₀) (_hb₁ : b₁ ∉ I₀) (_ha₂ : a₂ ∈ I₀) (_hb₂ : b₂ ∉ I₀)
      (hm₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
      (hm₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
      mkMid a₁ b₁ hm₁ ∈ surf2Verts N_S tris_S ∧
      Relation.ReflTransGen R_S (mkMid a₁ b₁ hm₁) (mkMid a₂ b₂ hm₂) := by
    intro σ₀ σ₁ σ₂ σ₃ x₀ x₁ y₀ y₁ a₁ b₁ a₂ b₂ hfl hA hB
      ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    let L := ([σ₀, σ₁, σ₂, σ₃] : List (Finset (Fin K.n)))
    have hx₀_f : x₀ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hx₁_f : x₁ ∈ L.filter (fun s => decide (s ∈ I₀)) := by rw [hA]; simp
    have hy₀_f : y₀ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hy₁_f : y₁ ∈ L.filter (fun s => decide (s ∉ I₀)) := by rw [hB]; simp
    have hx₀ : x₀ ∈ L ∧ x₀ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₀_f).1, of_decide_eq_true (List.mem_filter.mp hx₀_f).2⟩
    have hx₁ : x₁ ∈ L ∧ x₁ ∈ I₀ :=
      ⟨(List.mem_filter.mp hx₁_f).1, of_decide_eq_true (List.mem_filter.mp hx₁_f).2⟩
    have hy₀ : y₀ ∈ L ∧ y₀ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₀_f).1, of_decide_eq_true (List.mem_filter.mp hy₀_f).2⟩
    have hy₁ : y₁ ∈ L ∧ y₁ ∉ I₀ :=
      ⟨(List.mem_filter.mp hy₁_f).1, of_decide_eq_true (List.mem_filter.mp hy₁_f).2⟩
    have hp₀₀ := hFlagPairMem hfl hx₀.1 hy₀.1 hx₀.2 hy₀.2
    have hp₀₁ := hFlagPairMem hfl hx₀.1 hy₁.1 hx₀.2 hy₁.2
    have hp₁₀ := hFlagPairMem hfl hx₁.1 hy₀.1 hx₁.2 hy₀.2
    have hp₁₁ := hFlagPairMem hfl hx₁.1 hy₁.1 hx₁.2 hy₁.2
    let T₁ : Finset (Fin N_S) := {mkMid x₀ y₀ hp₀₀, mkMid x₀ y₁ hp₀₁, mkMid x₁ y₁ hp₁₁}
    let T₂ : Finset (Fin N_S) := {mkMid x₀ y₀ hp₀₀, mkMid x₁ y₀ hp₁₀, mkMid x₁ y₁ hp₁₁}
    have hFlagEval : flagTris (σ₀, σ₁, σ₂, σ₃) = [T₁, T₂] := by
      dsimp only [flagTris]
      change (match L.filter (fun s => decide (s ∈ I₀)),
                    L.filter (fun s => decide (s ∉ I₀)) with
        | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => []) = [T₁, T₂]
      rw [hA, hB]
      dsimp only
      rw [hTriOptEval x₀ y₀ x₀ y₁ x₁ y₁ hp₀₀ hp₀₁ hp₁₁,
          hTriOptEval x₀ y₀ x₁ y₀ x₁ y₁ hp₀₀ hp₁₀ hp₁₁]
      rfl
    have hT₁_mem : T₁ ∈ tris_S := hFlagTriMem hfl (by rw [hFlagEval]; simp)
    have hT₂_mem : T₂ ∈ tris_S := hFlagTriMem hfl (by rw [hFlagEval]; simp)
    let z : Fin N_S := mkMid x₀ y₀ hp₀₀
    have hz₁ : z ∈ T₁ := by simp [T₁, z]
    have hz₂ : z ∈ T₂ := by simp [T₂, z]
    have hLinkZ : ∀ {a b : Finset (Fin K.n)} (haL : a ∈ L) (hbL : b ∈ L)
        (haI : a ∈ I₀) (hbnI : b ∉ I₀) (hm : (a, b) ∈ sdMidpointFinset K tris_D),
        ∃ T ∈ tris_S, mkMid a b hm ∈ T ∧ z ∈ T := by
      intro a b haL hbL haI hbnI hm
      have ha_mem : a ∈ [x₀, x₁] := hA ▸ List.mem_filter.mpr ⟨haL, decide_eq_true haI⟩
      have hb_mem : b ∈ [y₀, y₁] := hB ▸ List.mem_filter.mpr ⟨hbL, decide_eq_true hbnI⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
      rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
      · refine ⟨T₁, hT₁_mem, ?_, hz₁⟩
        rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₀₀)]; simp [T₁]
      · refine ⟨T₁, hT₁_mem, ?_, hz₁⟩
        rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₀₁)]; simp [T₁]
      · refine ⟨T₂, hT₂_mem, ?_, hz₂⟩
        rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₁₀)]; simp [T₂]
      · refine ⟨T₁, hT₁_mem, ?_, hz₁⟩
        rw [hMkMidCongr ha_eq hb_eq (h₂ := hp₁₁)]; simp [T₁]
    obtain ⟨Ta, hTa, hm₁_Ta, hz_Ta⟩ := hLinkZ ha₁L hb₁L ha₁ hb₁ hm₁
    obtain ⟨Tb, hTb, hm₂_Tb, hz_Tb⟩ := hLinkZ ha₂L hb₂L ha₂ hb₂ hm₂
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ta, hTa, hm₁_Ta⟩,
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨Ta, hTa, hm₁_Ta, hz_Ta⟩)
        (Relation.ReflTransGen.single ⟨Tb, hTb, hz_Tb, hm₂_Tb⟩)⟩

  have hFA_pos : ∀ {x : Finset (Fin K.n)} {xs : List (Finset (Fin K.n))},
      x ∈ I₀ → (x :: xs).filter (fun s => decide (s ∈ I₀)) =
        x :: xs.filter (fun s => decide (s ∈ I₀)) := by
    intro x xs hx; simp [hx]
  have hFA_neg : ∀ {x : Finset (Fin K.n)} {xs : List (Finset (Fin K.n))},
      x ∉ I₀ → (x :: xs).filter (fun s => decide (s ∈ I₀)) =
        xs.filter (fun s => decide (s ∈ I₀)) := by
    intro x xs hx; simp [hx]
  have hFB_pos : ∀ {x : Finset (Fin K.n)} {xs : List (Finset (Fin K.n))},
      x ∉ I₀ → (x :: xs).filter (fun s => decide (s ∉ I₀)) =
        x :: xs.filter (fun s => decide (s ∉ I₀)) := by
    intro x xs hx; simp [hx]
  have hFB_neg : ∀ {x : Finset (Fin K.n)} {xs : List (Finset (Fin K.n))},
      x ∈ I₀ → (x :: xs).filter (fun s => decide (s ∉ I₀)) =
        xs.filter (fun s => decide (s ∉ I₀)) := by
    intro x xs hx; simp [hx]

  have hFlagConn : ∀ {σ₀ σ₁ σ₂ σ₃ a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (_hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K)
      (_ha₁L : a₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₁L : b₁ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₂L : a₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_hb₂L : b₂ ∈ ([σ₀, σ₁, σ₂, σ₃] : List _))
      (_ha₁ : a₁ ∈ I₀) (_hb₁ : b₁ ∉ I₀) (_ha₂ : a₂ ∈ I₀) (_hb₂ : b₂ ∉ I₀)
      (hm₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
      (hm₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
      mkMid a₁ b₁ hm₁ ∈ surf2Verts N_S tris_S ∧
      Relation.ReflTransGen R_S (mkMid a₁ b₁ hm₁) (mkMid a₂ b₂ hm₂) := by
    intro σ₀ σ₁ σ₂ σ₃ a₁ b₁ a₂ b₂ hfl ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, _, _, _, h3_map⟩
    rcases List.mem_map.mp h3_map with ⟨t, ht, ht_eq⟩
    dsimp only at ht_eq
    have h3 : σ₃ ∉ I₀ := ht_eq ▸ hTetNotI0 t ht
    by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
    · exact hArm31 hfl
        (by rw [hFA_pos h0, hFA_pos h1, hFA_pos h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_neg h0, hFB_neg h1, hFB_neg h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm22 hfl
        (by rw [hFA_pos h0, hFA_pos h1, hFA_neg h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_neg h0, hFB_neg h1, hFB_pos h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm22 hfl
        (by rw [hFA_pos h0, hFA_neg h1, hFA_pos h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_neg h0, hFB_pos h1, hFB_neg h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm13 hfl
        (by rw [hFA_pos h0, hFA_neg h1, hFA_neg h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_neg h0, hFB_pos h1, hFB_pos h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm22 hfl
        (by rw [hFA_neg h0, hFA_pos h1, hFA_pos h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_pos h0, hFB_neg h1, hFB_neg h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm13 hfl
        (by rw [hFA_neg h0, hFA_pos h1, hFA_neg h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_pos h0, hFB_neg h1, hFB_pos h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exact hArm13 hfl
        (by rw [hFA_neg h0, hFA_neg h1, hFA_pos h2, hFA_neg h3, List.filter_nil])
        (by rw [hFB_pos h0, hFB_pos h1, hFB_neg h2, hFB_pos h3, List.filter_nil])
        ha₁L hb₁L ha₂L hb₂L ha₁ hb₁ ha₂ hb₂ hm₁ hm₂
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁L
      rcases ha₁L with rfl | rfl | rfl | rfl
      · exact h0 ha₁
      · exact h1 ha₁
      · exact h2 ha₁
      · exact h3 ha₁

  have hNonempty : (surf2Verts N_S tris_S).Nonempty := by
    cases hD : tris_D with
    | nil => exact absurd hD hDisk.1
    | cons f₀ rest =>
      have hf₀_D : f₀ ∈ tris_D := hD ▸ List.mem_cons_self
      have hf₀_I : f₀ ∈ I₀ := hDiskTriInI0 f₀ hf₀_D
      obtain ⟨t₀, ht₀, hf₀_t₀⟩ := hBdryHasTet f₀ (hFaces f₀ hf₀_D)
      obtain ⟨σ₀, σ₁, σ₂, hfl, hf₀_L, _⟩ :=
        hChainToFlag t₀ ht₀ f₀ f₀ (hI0Props f₀ hf₀_I).1 (Finset.Subset.refl f₀) hf₀_t₀
      have hm := hAnchorMem f₀ hf₀_I t₀ ht₀ hf₀_t₀
      exact ⟨mkMid f₀ (tetFinset t₀) hm,
        (hFlagConn hfl hf₀_L (by simp) hf₀_L (by simp)
          hf₀_I (hTetNotI0 t₀ ht₀) hf₀_I (hTetNotI0 t₀ ht₀) hm hm).1⟩

  have hC1 : ∀ (j : Fin N_S),
      let p := ((sliceEquiv K tris_D).symm j).val
      ∃ (ha : p.1 ∈ I₀) (t : _) (ht : t ∈ K.tets) (hat : p.1 ⊆ tetFinset t),
        Relation.ReflTransGen R_S j (mkMid p.1 (tetFinset t) (hAnchorMem p.1 ha t ht hat)) := by
    intro j
    let sub := (sliceEquiv K tris_D).symm j
    let a := sub.val.1
    let b := sub.val.2
    have hmem : (a, b) ∈ sdMidpointFinset K tris_D := sub.2
    have hj_eq : j = mkMid a b hmem := by
      dsimp only [mkMid, a, b]
      exact (Equiv.apply_symm_apply (sliceEquiv K tris_D) j).symm
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hcmp⟩
    rcases Finset.mem_product.mp hprod with ⟨ha_I, hb_sdiff⟩
    rcases Finset.mem_sdiff.mp hb_sdiff with ⟨hb_simp, hb_nI⟩
    rcases (Finset.mem_filter.mp hb_simp).2 with ⟨hb_ne, t_b, ht_b, hb_tb⟩
    rcases hcmp with hab | hba
    · have hat : a ⊆ tetFinset t_b := (le_of_lt hab).trans hb_tb
      obtain ⟨σ₀, σ₁, σ₂, hfl, ha_L, hb_L⟩ :=
        hChainToFlag t_b ht_b a b (hI0Props a ha_I).1 (le_of_lt hab) hb_tb
      refine ⟨ha_I, t_b, ht_b, hat, ?_⟩
      have hconn := (hFlagConn hfl ha_L hb_L ha_L (by simp)
        ha_I hb_nI ha_I (hTetNotI0 t_b ht_b) hmem (hAnchorMem a ha_I t_b ht_b hat)).2
      rwa [← hj_eq] at hconn
    · obtain ⟨_, _, f, hf_D, ha_f⟩ := hI0Props a ha_I
      obtain ⟨t_f, ht_f, hf_tf⟩ := hBdryHasTet f (hFaces f hf_D)
      have hat : a ⊆ tetFinset t_f := ha_f.trans hf_tf
      obtain ⟨σ₀, σ₁, σ₂, hfl, hb_L, ha_L⟩ :=
        hChainToFlag t_f ht_f b a hb_ne (le_of_lt hba) hat
      refine ⟨ha_I, t_f, ht_f, hat, ?_⟩
      have hconn := (hFlagConn hfl ha_L hb_L ha_L (by simp)
        ha_I hb_nI ha_I (hTetNotI0 t_f ht_f) hmem (hAnchorMem a ha_I t_f ht_f hat)).2
      rwa [← hj_eq] at hconn

  have hC2 : ∀ (a₁ a₂ : Finset (Fin K.n)) (ha₁ : a₁ ∈ I₀) (ha₂ : a₂ ∈ I₀)
      (_ha₁₂ : a₁ ⊆ a₂) (t : _) (ht : t ∈ K.tets) (ha₂t : a₂ ⊆ tetFinset t),
      Relation.ReflTransGen R_S
        (mkMid a₁ (tetFinset t) (hAnchorMem a₁ ha₁ t ht (_ha₁₂.trans ha₂t)))
        (mkMid a₂ (tetFinset t) (hAnchorMem a₂ ha₂ t ht ha₂t)) := by
    intro a₁ a₂ ha₁ ha₂ ha₁₂ t ht ha₂t
    obtain ⟨σ₀, σ₁, σ₂, hfl, ha₁_L, ha₂_L⟩ :=
      hChainToFlag t ht a₁ a₂ (hI0Props a₁ ha₁).1 ha₁₂ ha₂t
    exact (hFlagConn hfl ha₁_L (by simp) ha₂_L (by simp)
      ha₁ (hTetNotI0 t ht) ha₂ (hTetNotI0 t ht)
      (hAnchorMem a₁ ha₁ t ht (ha₁₂.trans ha₂t))
      (hAnchorMem a₂ ha₂ t ht ha₂t)).2

  have hC3 : ∀ (a g : Finset (Fin K.n)) (ha : a ∈ I₀) (_hg : g ∉ I₀)
      (_hag : a ⊆ g) (t : _) (ht : t ∈ K.tets) (_hgt : g ⊆ tetFinset t)
      (hg_mid : (a, g) ∈ sdMidpointFinset K tris_D),
      Relation.ReflTransGen R_S
        (mkMid a (tetFinset t) (hAnchorMem a ha t ht (_hag.trans _hgt)))
        (mkMid a g hg_mid) := by
    intro a g ha hg hag t ht hgt hg_mid
    obtain ⟨σ₀, σ₁, σ₂, hfl, ha_L, hg_L⟩ :=
      hChainToFlag t ht a g (hI0Props a ha).1 hag hgt
    exact (hFlagConn hfl ha_L (by simp) ha_L hg_L
      ha (hTetNotI0 t ht) ha hg
      (hAnchorMem a ha t ht (hag.trans hgt)) hg_mid).2

  
  have hSharedFaceBridge : ∀ (a : Finset (Fin K.n)) (ha : a ∈ I₀)
      (t t' : _) (ht : t ∈ K.tets) (ht' : t' ∈ K.tets)
      (hat : a ⊆ tetFinset t) (hat' : a ⊆ tetFinset t'),
      (tetFinset t ∩ tetFinset t').card = 3 →
      Relation.ReflTransGen R_S
        (mkMid a (tetFinset t) (hAnchorMem a ha t ht hat))
        (mkMid a (tetFinset t') (hAnchorMem a ha t' ht' hat')) := by
    intro a ha t t' ht ht' hat hat' hInt3
    let g := tetFinset t ∩ tetFinset t'
    have ht_ne : t ≠ t' := by
      intro hEq
      subst hEq
      have hc4 : (tetFinset t).card = 4 := hTetCard4 t ht
      rw [Finset.inter_self] at hInt3
      omega
    let F_g := K.tets.filter (fun s => decide (g ⊆ tetFinset s))
    have hFg_nodup : F_g.Nodup := hTetsNodup.filter _
    have ht_Fg : t ∈ F_g :=
      List.mem_filter.mpr ⟨ht, decide_eq_true Finset.inter_subset_left⟩
    have ht'_Fg : t' ∈ F_g :=
      List.mem_filter.mpr ⟨ht', decide_eq_true Finset.inter_subset_right⟩
    have hpair_sub : ({t, t'} : Finset _) ⊆ F_g.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_toFinset.mpr ht_Fg
      · rw [Finset.mem_singleton.mp hx']
        exact List.mem_toFinset.mpr ht'_Fg
    have hFg_ge2 : 2 ≤ F_g.length := by
      have hc2 : ({t, t'} : Finset _).card = 2 := Finset.card_pair ht_ne
      have hle : ({t, t'} : Finset _).card ≤ F_g.toFinset.card := Finset.card_le_card hpair_sub
      rw [List.toFinset_card_of_nodup hFg_nodup] at hle
      omega
    have hg_not_bdry : ¬ K.isBdryFace g := by
      intro hbdry
      have hlen1 : F_g.length = 1 := hbdry.2
      omega
    have hg_not_I0 : g ∉ I₀ := by
      intro hg_I
      obtain ⟨_, _, f, hf_D, hgf⟩ := hI0Props g hg_I
      have hf3 : f.card = 3 := hDisk.2.2.1 f hf_D
      have hg3 : g.card = 3 := hInt3
      have hgf_eq : g = f := Finset.eq_of_subset_of_card_le hgf (by omega)
      exact hg_not_bdry (hgf_eq ▸ hFaces f hf_D)
    have hag : a ⊆ g := Finset.subset_inter hat hat'
    have hg_simp : g ∈ combSimplices K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI0Props a ha).1.mono hag,
        t, ht, Finset.inter_subset_left⟩
    have hag_ne : a ≠ g := fun hEq => hg_not_I0 (hEq ▸ ha)
    have hg_mid : (a, g) ∈ sdMidpointFinset K tris_D :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hg_simp, hg_not_I0⟩⟩,
         Or.inl (ssubset_of_subset_of_ne hag hag_ne)⟩
    exact Relation.ReflTransGen.trans
      (hC3 a g ha hg_not_I0 hag t ht Finset.inter_subset_left hg_mid)
      (hSymm_RS (hC3 a g ha hg_not_I0 hag t' ht' Finset.inter_subset_right hg_mid))

  have hEdgeStarConn : ∀ (a : Finset (Fin K.n)) (ha : a ∈ I₀)
      (e : Finset (Fin K.n)), e.card = 2 →
      ∀ (hae : a ⊆ e) (ta : _) (hta : ta ∈ K.tets) (heta : e ⊆ tetFinset ta)
        (tb : _) (htb : tb ∈ K.tets) (hetb : e ⊆ tetFinset tb),
        Relation.ReflTransGen R_S
          (mkMid a (tetFinset ta) (hAnchorMem a ha ta hta (hae.trans heta)))
          (mkMid a (tetFinset tb) (hAnchorMem a ha tb htb (hae.trans hetb))) := by
    intro a ha e he2 hae ta hta heta tb htb hetb
    have hShareW : ∀ (t₁ : _) (ht₁ : t₁ ∈ K.tets) (het₁ : e ⊆ tetFinset t₁)
        (t₂ : _) (ht₂ : t₂ ∈ K.tets) (het₂ : e ⊆ tetFinset t₂) (w : Fin K.n),
        w ∈ tetFinset t₁ \ e → w ∈ tetFinset t₂ \ e →
        Relation.ReflTransGen R_S
          (mkMid a (tetFinset t₁) (hAnchorMem a ha t₁ ht₁ (hae.trans het₁)))
          (mkMid a (tetFinset t₂) (hAnchorMem a ha t₂ ht₂ (hae.trans het₂))) := by
      intro t₁ ht₁ het₁ t₂ ht₂ het₂ w hw₁ hw₂
      by_cases hEq : tetFinset t₁ = tetFinset t₂
      · rw [hMkMidCongr rfl hEq (h₂ := hAnchorMem a ha t₂ ht₂ (hae.trans het₂))]
      · rcases Finset.mem_sdiff.mp hw₁ with ⟨hw_t₁, hw_not_e⟩
        have hw_t₂ : w ∈ tetFinset t₂ := (Finset.mem_sdiff.mp hw₂).1
        have hins_sub : insert w e ⊆ tetFinset t₁ ∩ tetFinset t₂ :=
          Finset.subset_inter
            (Finset.insert_subset_iff.mpr ⟨hw_t₁, het₁⟩)
            (Finset.insert_subset_iff.mpr ⟨hw_t₂, het₂⟩)
        have hins_c3 : (insert w e).card = 3 := by
          rw [Finset.card_insert_of_notMem hw_not_e, he2]
        have hge3 : 3 ≤ (tetFinset t₁ ∩ tetFinset t₂).card :=
          hins_c3 ▸ Finset.card_le_card hins_sub
        have hle4 : (tetFinset t₁ ∩ tetFinset t₂).card ≤ 4 :=
          (hTetCard4 t₁ ht₁) ▸ Finset.card_le_card Finset.inter_subset_left
        have hne4 : (tetFinset t₁ ∩ tetFinset t₂).card ≠ 4 := by
          intro hc4
          have h1 : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hTetCard4 t₁ ht₁, hc4])
          have h2 : tetFinset t₁ ∩ tetFinset t₂ = tetFinset t₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hTetCard4 t₂ ht₂, hc4])
          exact hEq (h1.symm.trans h2)
        exact hSharedFaceBridge a ha t₁ t₂ ht₁ ht₂
          (hae.trans het₁) (hae.trans het₂) (by omega)
    have he_simp : K.isSimplexOf e := ⟨Finset.card_pos.mp (by omega), ta, hta, heta⟩
    let lkEdges_e := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
      (fun t => tetFinset t \ e)
    let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
    have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e :=
      (hValid.2.2.2.2.2.2.1 e he2 he_simp).1
    have hWalk_e : ∀ {wa wb : Fin K.n},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_e, x ∈ s ∧ y ∈ s) wa wb →
        ∀ (t₁ : _) (ht₁ : t₁ ∈ K.tets) (het₁ : e ⊆ tetFinset t₁), wa ∈ tetFinset t₁ \ e →
        ∀ (t₂ : _) (ht₂ : t₂ ∈ K.tets) (het₂ : e ⊆ tetFinset t₂), wb ∈ tetFinset t₂ \ e →
        Relation.ReflTransGen R_S
          (mkMid a (tetFinset t₁) (hAnchorMem a ha t₁ ht₁ (hae.trans het₁)))
          (mkMid a (tetFinset t₂) (hAnchorMem a ha t₂ ht₂ (hae.trans het₂))) := by
      intro wa wb hwalk
      induction hwalk with
      | refl =>
        intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwa₂
        exact hShareW t₁ ht₁ het₁ t₂ ht₂ het₂ wa hwa₁ hwa₂
      | tail _ hbc ih =>
        intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwc₂
        rcases hbc with ⟨s, hs_mem, hwb_s, hwc_s⟩
        rcases List.mem_map.mp hs_mem with ⟨tc, htc_f, rfl⟩
        rcases List.mem_filter.mp htc_f with ⟨htc, hetc_b⟩
        have hetc : e ⊆ tetFinset tc := of_decide_eq_true hetc_b
        exact Relation.ReflTransGen.trans
          (ih t₁ ht₁ het₁ hwa₁ tc htc hetc hwb_s)
          (hShareW tc htc hetc t₂ ht₂ het₂ _ hwc_s hwc₂)
    have hpos_a : 0 < (tetFinset ta \ e).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr heta, hTetCard4 ta hta, he2]; omega
    have hpos_b : 0 < (tetFinset tb \ e).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hetb, hTetCard4 tb htb, he2]; omega
    obtain ⟨wa, hwa⟩ := Finset.card_pos.mp hpos_a
    obtain ⟨wb, hwb⟩ := Finset.card_pos.mp hpos_b
    have hwa_lk : wa ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      tetFinset ta \ e,
      List.mem_map.mpr ⟨ta, List.mem_filter.mpr ⟨hta, decide_eq_true heta⟩, rfl⟩, hwa⟩
    have hwb_lk : wb ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      tetFinset tb \ e,
      List.mem_map.mpr ⟨tb, List.mem_filter.mpr ⟨htb, decide_eq_true hetb⟩, rfl⟩, hwb⟩
    exact hWalk_e (hConn_e.2 wa hwa_lk wb hwb_lk) ta hta heta hwa tb htb hetb hwb

  have hStarConn : ∀ (a : Finset (Fin K.n)) (ha : a ∈ I₀)
      (t₁ : _) (ht₁ : t₁ ∈ K.tets) (ha₁ : a ⊆ tetFinset t₁)
      (t₂ : _) (ht₂ : t₂ ∈ K.tets) (ha₂ : a ⊆ tetFinset t₂),
      Relation.ReflTransGen R_S
        (mkMid a (tetFinset t₁) (hAnchorMem a ha t₁ ht₁ ha₁))
        (mkMid a (tetFinset t₂) (hAnchorMem a ha t₂ ht₂ ha₂)) := by
    intro a ha t₁ ht₁ ha₁ t₂ ht₂ ha₂
    obtain ⟨ha_ne, ha_le3, f_a, hf_a, ha_fa⟩ := hI0Props a ha
    have ha_ge1 : 1 ≤ a.card := Finset.one_le_card.mpr ha_ne
    have hCases : a.card = 3 ∨ a.card = 2 ∨ a.card = 1 := by omega
    rcases hCases with hc3 | hc2 | hc1
    · have hfa3 : f_a.card = 3 := hDisk.2.2.1 f_a hf_a
      have ha_eq_f : a = f_a := Finset.eq_of_subset_of_card_le ha_fa (by omega)
      have hbdry : K.isBdryFace a := ha_eq_f ▸ hFaces f_a hf_a
      have hlen1 := hbdry.2
      have hm1 : t₁ ∈ K.tets.filter (fun t => decide (a ⊆ tetFinset t)) :=
        List.mem_filter.mpr ⟨ht₁, decide_eq_true ha₁⟩
      have hm2 : t₂ ∈ K.tets.filter (fun t => decide (a ⊆ tetFinset t)) :=
        List.mem_filter.mpr ⟨ht₂, decide_eq_true ha₂⟩
      cases hL : K.tets.filter (fun t => decide (a ⊆ tetFinset t)) with
      | nil => rw [hL] at hlen1; simp at hlen1
      | cons t₀ rest =>
        cases rest with
        | nil =>
          rw [hL] at hm1 hm2
          have heq1 : t₁ = t₀ := by simpa using hm1
          have heq2 : t₂ = t₀ := by simpa using hm2
          have ht12 : t₁ = t₂ := heq1.trans heq2.symm
          subst ht12
          exact Relation.ReflTransGen.refl
        | cons _ _ =>
          rw [hL] at hlen1
          simp at hlen1
    · exact hEdgeStarConn a ha a hc2 (Finset.Subset.refl a) t₁ ht₁ ha₁ t₂ ht₂ ha₂
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      let lkTris_v := (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v})
      let lkVerts_v := Finset.univ.filter (fun u => ∃ c ∈ lkTris_v, u ∈ c)
      have hLkConn_v : IsSimpleGraphConn lkVerts_v lkTris_v := (hValid.2.2.2.2.2.2.2.1 v).1
      have hShareU_v : ∀ (ta : _) (hta : ta ∈ K.tets) (hva : ({v} : Finset (Fin K.n)) ⊆ tetFinset ta)
          (tb : _) (htb : tb ∈ K.tets) (hvb : ({v} : Finset (Fin K.n)) ⊆ tetFinset tb) (u : Fin K.n),
          u ∈ tetFinset ta \ {v} → u ∈ tetFinset tb \ {v} →
          Relation.ReflTransGen R_S
            (mkMid {v} (tetFinset ta) (hAnchorMem {v} ha ta hta hva))
            (mkMid {v} (tetFinset tb) (hAnchorMem {v} ha tb htb hvb)) := by
        intro ta hta hva tb htb hvb u hua hub
        rcases Finset.mem_sdiff.mp hua with ⟨hu_ta, hu_nv⟩
        have hu_tb : u ∈ tetFinset tb := (Finset.mem_sdiff.mp hub).1
        have huv_ne : v ≠ u := fun hEq => hu_nv (Finset.mem_singleton.mpr hEq.symm)
        let e : Finset (Fin K.n) := {v, u}
        have he2 : e.card = 2 := Finset.card_pair huv_ne
        have hve : ({v} : Finset (Fin K.n)) ⊆ e :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u})
        have heta : e ⊆ tetFinset ta := Finset.insert_subset_iff.mpr
          ⟨Finset.singleton_subset_iff.mp hva, Finset.singleton_subset_iff.mpr hu_ta⟩
        have hetb : e ⊆ tetFinset tb := Finset.insert_subset_iff.mpr
          ⟨Finset.singleton_subset_iff.mp hvb, Finset.singleton_subset_iff.mpr hu_tb⟩
        exact hEdgeStarConn {v} ha e he2 hve ta hta heta tb htb hetb
      have hWalk_v : ∀ {ua ub : Fin K.n},
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris_v, x ∈ c ∧ y ∈ c) ua ub →
          ∀ (ta : _) (hta : ta ∈ K.tets) (hva : ({v} : Finset (Fin K.n)) ⊆ tetFinset ta),
            ua ∈ tetFinset ta \ {v} →
          ∀ (tb : _) (htb : tb ∈ K.tets) (hvb : ({v} : Finset (Fin K.n)) ⊆ tetFinset tb),
            ub ∈ tetFinset tb \ {v} →
          Relation.ReflTransGen R_S
            (mkMid {v} (tetFinset ta) (hAnchorMem {v} ha ta hta hva))
            (mkMid {v} (tetFinset tb) (hAnchorMem {v} ha tb htb hvb)) := by
        intro ua ub hwalk
        induction hwalk with
        | refl =>
          intro ta hta hva hua₁ tb htb hvb hua₂
          exact hShareU_v ta hta hva tb htb hvb ua hua₁ hua₂
        | tail _ hbc ih =>
          intro ta hta hva hua₁ tb htb hvb huc₂
          rcases hbc with ⟨c, hc_mem, hub_c, huc_c⟩
          rcases List.mem_map.mp hc_mem with ⟨tc, htc_f, rfl⟩
          rcases List.mem_filter.mp htc_f with ⟨htc, hvtc_b⟩
          have hvtc : ({v} : Finset (Fin K.n)) ⊆ tetFinset tc :=
            Finset.singleton_subset_iff.mpr (of_decide_eq_true hvtc_b)
          exact Relation.ReflTransGen.trans
            (ih ta hta hva hua₁ tc htc hvtc hub_c)
            (hShareU_v tc htc hvtc tb htb hvb _ huc_c huc₂)
      have hv_t₁ : v ∈ tetFinset t₁ := Finset.singleton_subset_iff.mp ha₁
      have hv_t₂ : v ∈ tetFinset t₂ := Finset.singleton_subset_iff.mp ha₂
      have hpos1 : 0 < (tetFinset t₁ \ {v}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ha₁,
            hTetCard4 t₁ ht₁, Finset.card_singleton]; omega
      have hpos2 : 0 < (tetFinset t₂ \ {v}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ha₂,
            hTetCard4 t₂ ht₂, Finset.card_singleton]; omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos1
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos2
      have hu₁_lk : u₁ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        tetFinset t₁ \ {v},
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv_t₁⟩, rfl⟩, hu₁⟩
      have hu₂_lk : u₂ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        tetFinset t₂ \ {v},
        List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv_t₂⟩, rfl⟩, hu₂⟩
      exact hWalk_v (hLkConn_v.2 u₁ hu₁_lk u₂ hu₂_lk) t₁ ht₁ ha₁ hu₁ t₂ ht₂ ha₂ hu₂

  
  let DiskBridge : ∀ (f₁ f₂ : Finset (Fin K.n)), f₁ ∈ tris_D → f₂ ∈ tris_D → Prop :=
    fun f₁ f₂ hf₁_D hf₂_D =>
      ∀ (t₁ : _) (ht₁ : t₁ ∈ K.tets) (hf₁ : f₁ ⊆ tetFinset t₁)
        (t₂ : _) (ht₂ : t₂ ∈ K.tets) (hf₂ : f₂ ⊆ tetFinset t₂),
        Relation.ReflTransGen R_S
          (mkMid f₁ (tetFinset t₁) (hAnchorMem f₁ (hDiskTriInI0 f₁ hf₁_D) t₁ ht₁ hf₁))
          (mkMid f₂ (tetFinset t₂) (hAnchorMem f₂ (hDiskTriInI0 f₂ hf₂_D) t₂ ht₂ hf₂))

  have hDiskBridgeRefl : ∀ (f : Finset (Fin K.n)) (hf_D : f ∈ tris_D),
      DiskBridge f f hf_D hf_D :=
    fun f hf_D t₁ ht₁ hf₁ t₂ ht₂ hf₂ =>
      hStarConn f (hDiskTriInI0 f hf_D) t₁ ht₁ hf₁ t₂ ht₂ hf₂

  have hDiskBridgeTrans : ∀ {fa fc fb : Finset (Fin K.n)}
      (hfa : fa ∈ tris_D) (hfc : fc ∈ tris_D) (hfb : fb ∈ tris_D),
      DiskBridge fa fc hfa hfc →
      DiskBridge fc fb hfc hfb →
      DiskBridge fa fb hfa hfb := by
    intro fa fc fb hfa hfc hfb h1 h2 t₁ ht₁ hf₁ t₂ ht₂ hf₂
    obtain ⟨tc, htc, hfc_tc⟩ := hBdryHasTet fc (hFaces fc hfc)
    exact Relation.ReflTransGen.trans
      (h1 t₁ ht₁ hf₁ tc htc hfc_tc)
      (h2 tc htc hfc_tc t₂ ht₂ hf₂)

  have hDiskShareEdge : ∀ (f₁ f₂ : Finset (Fin K.n))
      (hf₁_D : f₁ ∈ tris_D) (hf₂_D : f₂ ∈ tris_D)
      (e : Finset (Fin K.n)), e.card = 2 → e ⊆ f₁ → e ⊆ f₂ →
      DiskBridge f₁ f₂ hf₁_D hf₂_D := by
    intro f₁ f₂ hf₁_D hf₂_D e he2 hef₁ hef₂
    by_cases hEq : f₁ = f₂
    · subst hEq
      exact hDiskBridgeRefl f₁ hf₁_D
    · have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      have he_disk : e ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ne, f₁, hf₁_D, hef₁⟩
      have he_not_bdry : e ∉ sdBdryVerts K.n tris_D := by
        intro hbdry
        rcases (Finset.mem_filter.mp hbdry).2 with ⟨_, e', he'_bdry, he_sub_e'⟩
        rcases Finset.mem_filter.mp he'_bdry with ⟨he'_edge, hlen1⟩
        have he'2 : e'.card = 2 := (Finset.mem_filter.mp he'_edge).2.1
        have hee' : e = e' := Finset.eq_of_subset_of_card_le he_sub_e' (by omega)
        rw [← hee'] at hlen1
        let L_e := tris_D.filter (fun f => decide (e ⊆ f))
        have hLe_nodup : L_e.Nodup := hDisk.2.1.filter _
        have hf₁_Le : f₁ ∈ L_e := List.mem_filter.mpr ⟨hf₁_D, decide_eq_true hef₁⟩
        have hf₂_Le : f₂ ∈ L_e := List.mem_filter.mpr ⟨hf₂_D, decide_eq_true hef₂⟩
        have hpair_sub : ({f₁, f₂} : Finset _) ⊆ L_e.toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact List.mem_toFinset.mpr hf₁_Le
          · rw [Finset.mem_singleton.mp hx']
            exact List.mem_toFinset.mpr hf₂_Le
        have hc2 : ({f₁, f₂} : Finset _).card = 2 := Finset.card_pair hEq
        have hle : ({f₁, f₂} : Finset _).card ≤ L_e.toFinset.card :=
          Finset.card_le_card hpair_sub
        rw [List.toFinset_card_of_nodup hLe_nodup] at hle
        change L_e.length = 1 at hlen1
        omega
      have he_I0 : e ∈ I₀ := Finset.mem_sdiff.mpr ⟨he_disk, he_not_bdry⟩
      intro t₁ ht₁ hf₁ t₂ ht₂ hf₂
      exact Relation.ReflTransGen.trans
        (hSymm_RS (hC2 e f₁ he_I0 (hDiskTriInI0 f₁ hf₁_D) hef₁ t₁ ht₁ hf₁))
        (Relation.ReflTransGen.trans
          (hStarConn e he_I0 t₁ ht₁ (hef₁.trans hf₁) t₂ ht₂ (hef₂.trans hf₂))
          (hC2 e f₂ he_I0 (hDiskTriInI0 f₂ hf₂_D) hef₂ t₂ ht₂ hf₂))

  have hDiskShareVert : ∀ (v : Fin K.n) (f₁ f₂ : Finset (Fin K.n))
      (hf₁_D : f₁ ∈ tris_D) (hf₂_D : f₂ ∈ tris_D),
      v ∈ f₁ → v ∈ f₂ → DiskBridge f₁ f₂ hf₁_D hf₂_D := by
    intro v f₁ f₂ hf₁_D hf₂_D hv₁ hv₂
    have hv_D : v ∈ surf2Verts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁_D, hv₁⟩
    let lkEdges_D := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts_D := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_D, u ∈ s)
    have hLkConn_D : IsSimpleGraphConn lkVerts_D lkEdges_D := (hDisk.2.2.2.2.1 v hv_D).1
    have hShareU_D : ∀ (fa fb : Finset (Fin K.n)) (hfa : fa ∈ tris_D) (hfb : fb ∈ tris_D),
        v ∈ fa → v ∈ fb → ∀ u : Fin K.n, u ∈ fa \ {v} → u ∈ fb \ {v} →
        DiskBridge fa fb hfa hfb := by
      intro fa fb hfa hfb hva hvb u hua hub
      rcases Finset.mem_sdiff.mp hua with ⟨hu_fa, hu_nv⟩
      have hu_fb : u ∈ fb := (Finset.mem_sdiff.mp hub).1
      have huv_ne : v ≠ u := fun hEq => hu_nv (Finset.mem_singleton.mpr hEq.symm)
      exact hDiskShareEdge fa fb hfa hfb {v, u} (Finset.card_pair huv_ne)
        (Finset.insert_subset_iff.mpr ⟨hva, Finset.singleton_subset_iff.mpr hu_fa⟩)
        (Finset.insert_subset_iff.mpr ⟨hvb, Finset.singleton_subset_iff.mpr hu_fb⟩)
    have hWalk_D : ∀ {ua ub : Fin K.n},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_D, x ∈ s ∧ y ∈ s) ua ub →
        ∀ (fa : Finset (Fin K.n)) (hfa : fa ∈ tris_D), v ∈ fa → ua ∈ fa \ {v} →
        ∀ (fb : Finset (Fin K.n)) (hfb : fb ∈ tris_D), v ∈ fb → ub ∈ fb \ {v} →
        DiskBridge fa fb hfa hfb := by
      intro ua ub hwalk
      induction hwalk with
      | refl =>
        intro fa hfa hva hua₁ fb hfb hvb hua₂
        exact hShareU_D fa fb hfa hfb hva hvb ua hua₁ hua₂
      | tail _ hbc ih =>
        intro fa hfa hva hua₁ fb hfb hvb huc₂
        rcases hbc with ⟨s, hs_mem, hub_s, huc_s⟩
        rcases List.mem_map.mp hs_mem with ⟨fc, hfc_f, rfl⟩
        rcases List.mem_filter.mp hfc_f with ⟨hfc, hvfc_b⟩
        have hvfc : v ∈ fc := of_decide_eq_true hvfc_b
        exact hDiskBridgeTrans hfa hfc hfb
          (ih fa hfa hva hua₁ fc hfc hvfc hub_s)
          (hShareU_D fc fb hfc hfb hvfc hvb _ huc_s huc₂)
    have hpos1 : 0 < (f₁ \ {v}).card := by
      rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv₁),
          hDisk.2.2.1 f₁ hf₁_D, Finset.card_singleton]; omega
    have hpos2 : 0 < (f₂ \ {v}).card := by
      rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv₂),
          hDisk.2.2.1 f₂ hf₂_D, Finset.card_singleton]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos1
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos2
    have hu₁_lk : u₁ ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      f₁ \ {v},
      List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_D, decide_eq_true hv₁⟩, rfl⟩, hu₁⟩
    have hu₂_lk : u₂ ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      f₂ \ {v},
      List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂_D, decide_eq_true hv₂⟩, rfl⟩, hu₂⟩
    exact hWalk_D (hLkConn_D.2 u₁ hu₁_lk u₂ hu₂_lk) f₁ hf₁_D hv₁ hu₁ f₂ hf₂_D hv₂ hu₂

  have hDiskAll : ∀ (f₁ f₂ : Finset (Fin K.n))
      (hf₁_D : f₁ ∈ tris_D) (hf₂_D : f₂ ∈ tris_D),
      DiskBridge f₁ f₂ hf₁_D hf₂_D := by
    intro f₁ f₂ hf₁_D hf₂_D
    have hWalkSurf : ∀ {va vb : Fin K.n},
        Relation.ReflTransGen (fun x y => ∃ c ∈ tris_D, x ∈ c ∧ y ∈ c) va vb →
        ∀ (fa : Finset (Fin K.n)) (hfa : fa ∈ tris_D), va ∈ fa →
        ∀ (fb : Finset (Fin K.n)) (hfb : fb ∈ tris_D), vb ∈ fb →
        DiskBridge fa fb hfa hfb := by
      intro va vb hwalk
      induction hwalk with
      | refl =>
        intro fa hfa hva fb hfb hvb
        exact hDiskShareVert va fa fb hfa hfb hva hvb
      | tail _ hbc ih =>
        intro fa hfa hva fb hfb hvc₂
        rcases hbc with ⟨fc, hfc, hvb_c, hvc_c⟩
        exact hDiskBridgeTrans hfa hfc hfb
          (ih fa hfa hva fc hfc hvb_c)
          (hDiskShareVert _ fc fb hfc hfb hvc_c hvc₂)
    have hf₁_c3 : f₁.card = 3 := hDisk.2.2.1 f₁ hf₁_D
    have hf₂_c3 : f₂.card = 3 := hDisk.2.2.1 f₂ hf₂_D
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < f₁.card)
    obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < f₂.card)
    have hv₁_D : v₁ ∈ surf2Verts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁_D, hv₁⟩
    have hv₂_D : v₂ ∈ surf2Verts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂_D, hv₂⟩
    exact hWalkSurf (hDisk.2.2.2.2.2.1.2 v₁ hv₁_D v₂ hv₂_D) f₁ hf₁_D hv₁ f₂ hf₂_D hv₂

  
  have hToDiskAnchor : ∀ (j : Fin N_S),
      ∃ (f : Finset (Fin K.n)) (hf_D : f ∈ tris_D)
        (t : _) (ht : t ∈ K.tets) (hft : f ⊆ tetFinset t),
        Relation.ReflTransGen R_S j
          (mkMid f (tetFinset t) (hAnchorMem f (hDiskTriInI0 f hf_D) t ht hft)) := by
    intro j
    obtain ⟨ha, t₁, ht₁, ha_t₁, hj₁⟩ := hC1 j
    obtain ⟨_, _, f, hf_D, ha_f⟩ := hI0Props _ ha
    obtain ⟨t_f, ht_f, hf_tf⟩ := hBdryHasTet f (hFaces f hf_D)
    have hj₂ := hStarConn _ ha t₁ ht₁ ha_t₁ t_f ht_f (ha_f.trans hf_tf)
    have hj₃ := hC2 _ f ha (hDiskTriInI0 f hf_D) ha_f t_f ht_f hf_tf
    exact ⟨f, hf_D, t_f, ht_f, hf_tf,
      Relation.ReflTransGen.trans hj₁ (Relation.ReflTransGen.trans hj₂ hj₃)⟩

  refine ⟨hNonempty, ?_⟩
  intro j₁ _ j₂ _
  obtain ⟨f₁, hf₁_D, t₁, ht₁, hf₁_t₁, hp₁⟩ := hToDiskAnchor j₁
  obtain ⟨f₂, hf₂_D, t₂, ht₂, hf₂_t₂, hp₂⟩ := hToDiskAnchor j₂
  exact Relation.ReflTransGen.trans hp₁
    (Relation.ReflTransGen.trans
      (hDiskAll f₁ f₂ hf₁_D hf₂_D t₁ ht₁ hf₁_t₁ t₂ ht₂ hf₂_t₂)
      (hSymm_RS hp₂))

