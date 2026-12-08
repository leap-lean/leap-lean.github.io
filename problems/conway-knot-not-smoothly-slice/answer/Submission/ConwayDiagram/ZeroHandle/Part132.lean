import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part131

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epzb_global_face_mult_orient_and_bdry_iff : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBEmitAndTetSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBLocalFaceFilterSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
         (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
         (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
       (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
         ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) ∧
       IsCut2EPZBBdryFaceIffSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 C_ann tris_ann cyc_m cyc_p
    z_m z_p m_sph S_sph ι_sph N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hEmit hLoc
  have hFC1 : IsFC1CombMan3 K₁ := hPrep.1.2.2.2.2.2.1
  have hOriAnn₁ : IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p := hPrep.2.2.2.2.1
  have hNotBdry_ann : ∀ σ ∈ tris_ann,
      ¬ K₁.isBdryFace {(C_ann.equivFin.symm σ.1).1,
        (C_ann.equivFin.symm σ.2.1).1, (C_ann.equivFin.symm σ.2.2).1} := by
    intro σ hσ
    have hF_ann : ({(C_ann.equivFin.symm σ.1).1,
        (C_ann.equivFin.symm σ.2.1).1, (C_ann.equivFin.symm σ.2.2).1} : Finset (Fin K₁.n)) ∈
        (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      (hPrep.2.2.2.2.2.1 _).mpr ⟨σ, hσ, rfl⟩
    exact (hPrep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_of_mem_filter hF_ann)).1
  have hOriAnn₂ : IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p := hRef.1
  have hCornerUniq : ∀ v : Fin C_ann.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 :=
    hRef.2.2.2.1
  dsimp only [IsCut2EPZBEmitAndTetSpec, IsCut2EPZBLocalFaceFilterSpec,
    IsCut2EPZBBdryFaceIffSpec, cut2epzMan] at hEmit hLoc ⊢
  set vMap := fc1tpzVMap C_ann N₂
  set emb_out := fc1tpzEmbOut C_ann N₂
  set emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  set vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let F₂_std := tris₂.map dTriFinset
  let C'₂ : Finset (Fin (fc1tpzNOut C_ann + N₂)) := Finset.univ.image vMap
  
  have hNodupMapInj : ∀ {α β : Type} [DecidableEq α] (L : List α) (f : α → β),
      (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    intro α β _ L f hnd x hx y hy hfeq
    induction L with
    | nil => cases hx
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx_tl <;>
        rcases List.mem_cons.mp hy with rfl | hy_tl
      · rfl
      · exfalso; exact hnd.1 (hfeq ▸ List.mem_map_of_mem hy_tl)
      · exfalso; exact hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hx_tl)
      · exact ih hnd.2 hx_tl hy_tl
  have hTetMapNodup₁ : (K₁.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hTetNodup₁ : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hTetMapNodup₁
  have hCard4₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  have hMult₁ := hFC1.2.2.2.2.1
  have hOri₁ := hFC1.2.2.2.2.2.1
  have hTriMapNodup₁ : (tris_ann.map dTriFinset).Nodup := hOriAnn₁.2.2.1
  have hTriNodup₁ : tris_ann.Nodup := List.Nodup.of_map dTriFinset hTriMapNodup₁
  have hTriDist₁ : ∀ σ ∈ tris_ann, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 := hOriAnn₁.2.2.2.1
  have hTriMapNodup₂ : (tris₂.map dTriFinset).Nodup := hOriAnn₂.2.2.1
  have hTriNodup₂ : tris₂.Nodup := List.Nodup.of_map dTriFinset hTriMapNodup₂
  have hTriDist₂ : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := hOriAnn₂.2.2.2.1
  have hDirNodup₂ : (combDirEdges tris₂).Nodup := hOriAnn₂.2.2.2.2.2.2.2.2.2.2.2.1
  have hCard4' : ∀ t' ∈ K₁.tets.flatMap emit, (zhTetFinset t').card = 4 := hEmit.2.2.1
  have hEdgeDir₁ := hEmit.2.2.2.2.2.1
  have hChSpec := hEmit.2.2.2.2.2.2.1
  have hEmitCases := hEmit.2.2.2.2.2.2.2
  have hStokes := @hLoc.1
  have hLocB0 := hLoc.2.1
  have hLocB1 := hLoc.2.2.1
  have hLocB2 := hLoc.2.2.2
  have hEmbLt : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, (emb_out x).val < fc1tpzNOut C_ann := by
    intro x
    exact ((fc1tpzOutFinset C_ann).equivFin
      ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩).isLt
  have hVMapGe : ∀ u : Fin N₂, fc1tpzNOut C_ann ≤ (vMap u).val := by
    intro u
    change fc1tpzNOut C_ann ≤ fc1tpzNOut C_ann + u.val
    omega
  have hEmbNeVMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u h
    have h1 := hEmbLt x
    have h2 := hVMapGe u
    rw [h] at h1
    omega
  have hEmbInj : Function.Injective emb_out := by
    intro x y h
    have h1 := Fin.castAdd_injective _ _ h
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)
  have hVMapInj : Function.Injective vMap := by
    intro u₁ u₂ h
    exact Fin.natAdd_injective _ _ h
  have hVAnnMem : ∀ a : Fin C_ann.card, vAnn a ∈ C_ann := by
    intro a; exact (C_ann.equivFin.symm a).2
  have hVAnnInj : Function.Injective vAnn := by
    intro a b h; exact C_ann.equivFin.symm.injective (Subtype.ext h)
  have hVAnnEquiv : ∀ (v : Fin K₁.n) (hv : v ∈ C_ann), vAnn (C_ann.equivFin ⟨v, hv⟩) = v := by
    intro v hv; dsimp [vAnn]; simp
  have hMemC2_iff : ∀ q : Fin (fc1tpzNOut C_ann + N₂), q ∈ C'₂ ↔ ∃ u : Fin N₂, q = vMap u := by
    intro q
    simp only [C'₂, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  have hNotMemC2_iff : ∀ q : Fin (fc1tpzNOut C_ann + N₂),
      q ∉ C'₂ ↔ ∃ x : {w : Fin K₁.n // w ∉ C_ann}, q = emb_out x := by
    intro q
    constructor
    · intro hq
      have hlt : q.val < fc1tpzNOut C_ann := by
        by_contra hge
        have hge' : fc1tpzNOut C_ann ≤ q.val := Nat.le_of_not_lt hge
        have hq_lt : q.val < fc1tpzNOut C_ann + N₂ := q.isLt
        let u : Fin N₂ := ⟨q.val - fc1tpzNOut C_ann, by omega⟩
        have hqu : q = vMap u := by
          ext; change q.val = fc1tpzNOut C_ann + (q.val - fc1tpzNOut C_ann); omega
        exact hq ((hMemC2_iff q).mpr ⟨u, hqu⟩)
      let y := (fc1tpzOutFinset C_ann).equivFin.symm ⟨q.val, hlt⟩
      have hy_not : y.1 ∉ C_ann := (Finset.mem_sdiff.mp y.2).2
      refine ⟨⟨y.1, hy_not⟩, ?_⟩
      ext
      have heq_sub : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩ :
          {v : Fin K₁.n // v ∈ fc1tpzOutFinset C_ann}) = y := Subtype.ext rfl
      change q.val = ((fc1tpzOutFinset C_ann).equivFin
        ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩).val
      rw [heq_sub, Equiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩ hmem
      obtain ⟨u, hu⟩ := (hMemC2_iff (emb_out x)).mp hmem
      exact hEmbNeVMap x u hu
  have hPiEq : ∀ u : Fin N₂,
      @Pi.single (Fin N₂) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u 1 =
      Pi.single u 1 := by
    intro u; ext j; unfold Pi.single Function.update; split_ifs <;> rfl
  have hMemPatch : ∀ (σ : CombTri C_ann.card) (τ : CombTri N₂),
      τ ∈ cut2epPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ,
          ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ τ
    simp only [cut2epPatchTris, List.mem_filter, decide_eq_true_eq, hPiEq]
  
  have hCard2_iff : ∀ {α : Type} [DecidableEq α] (x y : α),
      ({x, y} : Finset α).card = 2 ↔ x ≠ y := by
    intro α _ x y
    constructor
    · intro hc heq; subst heq; simp at hc
    · intro hne; simp [hne]
  have hCard3_iff : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, y, z} : Finset α).card = 3 ↔ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    intro α _ x y z
    constructor
    · intro hc
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have hsub : ({x, x, z} : Finset α) ⊆ {x, z} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl <;> simp
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_le_two (a := x) (b := z); omega
      · have hsub : ({x, y, y} : Finset α) ⊆ {x, y} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl <;> simp
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_le_two (a := x) (b := y); omega
      · have hsub : ({x, y, x} : Finset α) ⊆ {x, y} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl <;> simp
        have hle := Finset.card_le_card hsub
        have hle2 := Finset.card_le_two (a := x) (b := y); omega
    · rintro ⟨hxy, hyz, hxz⟩
      have hx : x ∉ ({y, z} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxy, hxz⟩
      have hy : y ∉ ({z} : Finset α) := by simp [hyz]
      simp [hx, hy]
  have hPerm3 : ∀ {α : Type} [DecidableEq α] (a b c x y z : α),
      ({a, b, c} : Finset α) = {x, y, z} →
      ({a, b, c} : Finset α).card = 3 →
      ((a = x ∧ b = y ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y)) ∨
      ((a = x ∧ b = z ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) ∨ (a = y ∧ b = x ∧ c = z)) := by
    intro α _ a b c x y z heq hc
    obtain ⟨hab, hbc, hac⟩ := (hCard3_iff a b c).mp hc
    have ha : a ∈ ({x, y, z} : Finset α) := heq ▸ by simp
    have hb : b ∈ ({x, y, z} : Finset α) := heq ▸ by simp
    have hc' : c ∈ ({x, y, z} : Finset α) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hac
      | exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hOriRed : ∀ {m : ℕ} (t₁ t₂ : Fin m × Fin m × Fin m × Fin m) (a b c x y z : Fin m),
      (zhTetFinset t₁).card = 4 →
      (zhTetFinset t₂).card = 4 →
      ({a, b, c} : Finset (Fin m)) = {x, y, z} →
      zhTetHasOrientedFace t₁ a b c = true →
      zhTetHasOrientedFace t₂ a b c = true →
      (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true) ∨
      (zhTetHasOrientedFace t₁ x z y = true ∧ zhTetHasOrientedFace t₂ x z y = true) := by
    intro m t₁ t₂ a b c x y z hc₁ hc₂ heq ho₁ ho₂
    have hs₁ := hStokes t₁ hc₁
    have hs₂ := hStokes t₂ hc₂
    have hcard3 : ({a, b, c} : Finset (Fin m)).card = 3 := (hs₁.2.1 a b c ho₁).1
    rcases hPerm3 a b c x y z heq hcard3 with
      (⟨ha, hb, hc_eq⟩ | ⟨ha, hb, hc_eq⟩ | ⟨ha, hb, hc_eq⟩) |
      (⟨ha, hb, hc_eq⟩ | ⟨ha, hb, hc_eq⟩ | ⟨ha, hb, hc_eq⟩)
    · rw [ha, hb, hc_eq] at ho₁ ho₂; exact Or.inl ⟨ho₁, ho₂⟩
    · rw [ha, hb, hc_eq] at ho₁ ho₂; left; rw [hs₁.1 x y z, hs₂.1 x y z]; exact ⟨ho₁, ho₂⟩
    · rw [ha, hb, hc_eq] at ho₁ ho₂; left; rw [hs₁.1 x y z, hs₁.1 y z x, hs₂.1 x y z, hs₂.1 y z x]; exact ⟨ho₁, ho₂⟩
    · rw [ha, hb, hc_eq] at ho₁ ho₂; exact Or.inr ⟨ho₁, ho₂⟩
    · rw [ha, hb, hc_eq] at ho₁ ho₂; right; rw [hs₁.1 x z y, hs₂.1 x z y]; exact ⟨ho₁, ho₂⟩
    · rw [ha, hb, hc_eq] at ho₁ ho₂; right; rw [hs₁.1 x z y, hs₁.1 z y x, hs₂.1 x z y, hs₂.1 z y x]; exact ⟨ho₁, ho₂⟩
  have hCycleDichotomy : ∀ {m : ℕ} (p q r x y z : Fin m),
      ({x, y, z} : Finset (Fin m)) = {p, q, r} →
      ({x, y, z} : Finset (Fin m)).card = 3 →
      zhEvenCycle3 p q r x y z = true ∨ zhEvenCycle3 p q r x z y = true := by
    intro m p q r x y z heq hc3
    rcases hPerm3 x y z p q r heq hc3 with hpos | hneg
    · left; unfold zhEvenCycle3; exact decide_eq_true hpos
    · right; unfold zhEvenCycle3
      refine decide_eq_true ?_
      rcases hneg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h3, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  have hOriComplete4 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (x y z : Fin m),
      (zhTetFinset t).card = 4 →
      ({x, y, z} : Finset (Fin m)).card = 3 →
      ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset t →
      zhTetHasOrientedFace t x y z = true ∨ zhTetHasOrientedFace t x z y = true := by
    intro m t x y z hcard4 hcard3 hsub
    have hsdiff : (zhTetFinset t \ {x, y, z}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard4, hcard3]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hd_mem : d ∈ zhTetFinset t \ {x, y, z} := hd_eq ▸ Finset.mem_singleton_self d
    obtain ⟨hd_in, hd_not⟩ := Finset.mem_sdiff.mp hd_mem
    have hsub_compl : ∀ (p q r : Fin m),
        zhTetFinset t ⊆ {d, p, q, r} → ({x, y, z} : Finset (Fin m)) = {p, q, r} := by
      intro p q r h4
      have hsub3 : ({x, y, z} : Finset (Fin m)) ⊆ {p, q, r} := by
        intro v hv
        have hv4 := h4 (hsub hv)
        have hvd : v ≠ d := fun h => hd_not (h ▸ hv)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
        rcases hv4 with rfl | hp | hq | hr
        · exact absurd rfl hvd
        · exact Or.inl hp
        · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr hr)
      refine Finset.eq_of_subset_of_card_le hsub3 ?_
      calc ({p, q, r} : Finset (Fin m)).card
        _ ≤ ({q, r} : Finset (Fin m)).card + 1 := Finset.card_insert_le p {q, r}
        _ ≤ ({r} : Finset (Fin m)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le q {r}) 1
        _ = 3 := by simp
        _ = ({x, y, z} : Finset (Fin m)).card := hcard3.symm
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with rfl | rfl | rfl | rfl
    · have heq := hsub_compl t.2.1 t.2.2.1 t.2.2.2 (by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        exact hv)
      rcases hCycleDichotomy t.2.1 t.2.2.1 t.2.2.2 x y z heq hcard3 with h | h
      · left; unfold zhTetHasOrientedFace; rw [h]; simp
      · right; unfold zhTetHasOrientedFace; rw [h]; simp
    · have heq := hsub_compl t.1 t.2.2.2 t.2.2.1 (by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp)
      rcases hCycleDichotomy t.1 t.2.2.2 t.2.2.1 x y z heq hcard3 with h | h
      · left; unfold zhTetHasOrientedFace; rw [h]; simp
      · right; unfold zhTetHasOrientedFace; rw [h]; simp
    · have heq := hsub_compl t.1 t.2.1 t.2.2.2 (by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp)
      rcases hCycleDichotomy t.1 t.2.1 t.2.2.2 x y z heq hcard3 with h | h
      · left; unfold zhTetHasOrientedFace; rw [h]; simp
      · right; unfold zhTetHasOrientedFace; rw [h]; simp
    · have heq := hsub_compl t.1 t.2.2.1 t.2.1 (by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp)
      rcases hCycleDichotomy t.1 t.2.2.1 t.2.1 x y z heq hcard3 with h | h
      · left; unfold zhTetHasOrientedFace; rw [h]; simp
      · right; unfold zhTetHasOrientedFace; rw [h]; simp
  have hOriFlip4 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (x y z : Fin m),
      (zhTetFinset t).card = 4 →
      ({x, y, z} : Finset (Fin m)).card = 3 →
      ({x, y, z} : Finset (Fin m)) ⊆ zhTetFinset t →
      zhTetHasOrientedFace t x z y = !zhTetHasOrientedFace t x y z := by
    intro m t x y z hc4 hc3 hsub
    cases hxy : zhTetHasOrientedFace t x y z
    · rcases hOriComplete4 t x y z hc4 hc3 hsub with h1 | h2
      · rw [hxy] at h1; cases h1
      · rw [h2]; rfl
    · rw [((hStokes t hc4).2.1 x y z hxy).2.2]; rfl
  have hCarrierSingleton : ∀ (x : Fin C_ann.card → ℝ) (a : Fin C_ann.card),
      x ∈ zhSimplexCarrier C_ann.card {a} → x = Pi.single a 1 := by
    rintro x a ⟨_, hsum, hzero⟩
    have hxa : x a = 1 := by
      rw [← hsum]
      exact (Finset.sum_eq_single a (fun j _ hja => hzero j (by simp [hja]))
        (fun ha => absurd (Finset.mem_univ a) ha)).symm
    ext j
    by_cases hja : j = a
    · subst hja; simp [hxa]
    · simp [Pi.single_eq_of_ne hja, hzero j (by simp [hja])]
  have hNoTwoVMapLe1 :
      ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (q : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
             Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂))
        (u₀ u₁ : Fin N₂),
        t₁ ∈ K₁.tets →
        (zhTetFinset t₁ ∩ C_ann).card ≤ 1 →
        q ∈ emit t₁ →
        u₀ ≠ u₁ →
        ({vMap u₀, vMap u₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆ zhTetFinset q →
        False := by
    intro t₁ q u₀ u₁ ht₁ hle1 hq hu_ne hsub
    obtain ⟨g, _, hg_out, _, hEmit1⟩ := (hEmitCases t₁ ht₁).2.1 hle1
    rw [hEmit1, List.mem_singleton] at hq
    subst hq
    have hv_mem : ∀ u : Fin N₂,
        vMap u ∈ zhTetFinset (g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2) →
        ∃ v ∈ zhTetFinset t₁ ∩ C_ann, g v = vMap u := by
      intro u hu
      have hex : ∃ v ∈ zhTetFinset t₁, g v = vMap u := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h
        · exact ⟨t₁.1, by simp [zhTetFinset], h.symm⟩
        · exact ⟨t₁.2.1, by simp [zhTetFinset], h.symm⟩
        · exact ⟨t₁.2.2.1, by simp [zhTetFinset], h.symm⟩
        · exact ⟨t₁.2.2.2, by simp [zhTetFinset], h.symm⟩
      obtain ⟨v, hv_tet, hgv⟩ := hex
      by_cases hvC : v ∈ C_ann
      · exact ⟨v, Finset.mem_inter.mpr ⟨hv_tet, hvC⟩, hgv⟩
      · exfalso
        rw [hg_out v hvC] at hgv
        exact hEmbNeVMap ⟨v, hvC⟩ u hgv
    obtain ⟨v₀, hv₀, hgv₀⟩ := hv_mem u₀ (hsub (by simp))
    obtain ⟨v₁, hv₁, hgv₁⟩ := hv_mem u₁ (hsub (by simp))
    have hv_ne : v₀ ≠ v₁ := by
      intro heq; subst heq; rw [hgv₀] at hgv₁; exact hu_ne (hVMapInj hgv₁)
    have hpair_sub : ({v₀, v₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card hpair_sub
    rw [(hCard2_iff v₀ v₁).mpr hv_ne] at hcard_le
    omega
  have hTransfer1to1 :
      ∀ (f₁ : Finset (Fin K₁.n)) (f' : Finset (Fin (fc1tpzNOut C_ann + N₂)))
        (x₁ y₁ z₁ : Fin K₁.n) (x' y' z' : Fin (fc1tpzNOut C_ann + N₂)),
        f₁ = {x₁, y₁, z₁} →
        f' = {x', y', z'} →
        f₁.card = 3 →
        f'.card = 3 →
        (∀ t₁ ∈ K₁.tets,
          (¬ (f₁ ⊆ zhTetFinset t₁) →
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
          (f₁ ⊆ zhTetFinset t₁ →
            ∃ t',
              (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
              zhTetHasOrientedFace t' x' y' z' = zhTetHasOrientedFace t₁ x₁ y₁ z₁ ∧
              zhTetHasOrientedFace t' x' z' y' = zhTetHasOrientedFace t₁ x₁ z₁ y₁)) →
        ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length =
          (K₁.tets.filter (fun t₁ => decide (f₁ ⊆ zhTetFinset t₁))).length ∧
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' ↔
          K₁.isBdryFace f₁) ∧
        ((∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ a b c : Fin (fc1tpzNOut C_ann + N₂),
          ({a, b, c} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) := by
    intro f₁ f' x₁ y₁ z₁ x' y' z' hf₁_eq hf'_eq hf₁_card hf'_card hPair
    have hLenEq : ∀ (L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        (∀ t₁ ∈ L, t₁ ∈ K₁.tets) →
        ((L.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length =
          (L.filter (fun t₁ => decide (f₁ ⊆ zhTetFinset t₁))).length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t₁ tl ih =>
        have ht₁ : t₁ ∈ K₁.tets := hL t₁ List.mem_cons_self
        have htl : ∀ s ∈ tl, s ∈ K₁.tets := fun s hs => hL s (List.mem_cons_of_mem _ hs)
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih htl, List.filter_cons]
        split_ifs with hd
        · have hsub : f₁ ⊆ zhTetFinset t₁ := of_decide_eq_true hd
          obtain ⟨t', ht'_eq, _, _⟩ := (hPair t₁ ht₁).2 hsub
          rw [ht'_eq]
          simp [Nat.add_comm]
        · have hsub : ¬ (f₁ ⊆ zhTetFinset t₁) := fun h => hd (decide_eq_true h)
          rw [(hPair t₁ ht₁).1 hsub]
          simp
    have hLenGlobal :
        ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length =
        (K₁.tets.filter (fun t₁ => decide (f₁ ⊆ zhTetFinset t₁))).length :=
      hLenEq K₁.tets (fun t ht => ht)
    refine ⟨hLenGlobal, ?_, ?_, ?_⟩
    · simp only [ZHCombMan3.isBdryFace, hLenGlobal, hf₁_card, hf'_card, true_and]
    · rintro ⟨t', ht', hsub'⟩
      rw [hLenGlobal]
      obtain ⟨t₁, ht₁, ht'_emit⟩ := List.mem_flatMap.mp ht'
      have hsub₁ : f₁ ⊆ zhTetFinset t₁ := by
        by_contra hnot
        have hmem_f : t' ∈ (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'_emit, decide_eq_true hsub'⟩
        rw [(hPair t₁ ht₁).1 hnot] at hmem_f
        cases hmem_f
      exact hMult₁ f₁ hf₁_card ⟨t₁, ht₁, hsub₁⟩
    · intro t'₁ ht'₁ t'₂ ht'₂ hne' a b c habc_eq ⟨ho₁, ho₂⟩
      have hsub'₁ : f' ⊆ zhTetFinset t'₁ := habc_eq ▸ (hStokes t'₁ (hCard4' t'₁ ht'₁)).2.1 a b c ho₁ |>.2.1
      have hsub'₂ : f' ⊆ zhTetFinset t'₂ := habc_eq ▸ (hStokes t'₂ (hCard4' t'₂ ht'₂)).2.1 a b c ho₂ |>.2.1
      obtain ⟨t₁, ht₁, ht'₁_emit⟩ := List.mem_flatMap.mp ht'₁
      obtain ⟨t₂, ht₂, ht'₂_emit⟩ := List.mem_flatMap.mp ht'₂
      have hsub₁ : f₁ ⊆ zhTetFinset t₁ := by
        by_contra hnot
        have hm : t'₁ ∈ (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₁_emit, decide_eq_true hsub'₁⟩
        rw [(hPair t₁ ht₁).1 hnot] at hm; cases hm
      have hsub₂ : f₁ ⊆ zhTetFinset t₂ := by
        by_contra hnot
        have hm : t'₂ ∈ (emit t₂).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₂_emit, decide_eq_true hsub'₂⟩
        rw [(hPair t₂ ht₂).1 hnot] at hm; cases hm
      obtain ⟨q₁, hq₁_eq, hq₁_pos, hq₁_neg⟩ := (hPair t₁ ht₁).2 hsub₁
      obtain ⟨q₂, hq₂_eq, hq₂_pos, hq₂_neg⟩ := (hPair t₂ ht₂).2 hsub₂
      have ht'₁_q₁ : t'₁ = q₁ := by
        have hm : t'₁ ∈ (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₁_emit, decide_eq_true hsub'₁⟩
        rw [hq₁_eq, List.mem_singleton] at hm; exact hm
      have ht'₂_q₂ : t'₂ = q₂ := by
        have hm : t'₂ ∈ (emit t₂).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₂_emit, decide_eq_true hsub'₂⟩
        rw [hq₂_eq, List.mem_singleton] at hm; exact hm
      subst ht'₁_q₁; subst ht'₂_q₂
      have ht₁₂ : t₁ ≠ t₂ := by
        intro heq; subst heq
        rw [hq₁_eq] at hq₂_eq
        exact hne' (List.singleton_injective hq₂_eq)
      rcases hOriRed t'₁ t'₂ a b c x' y' z'
          (hCard4' t'₁ ht'₁) (hCard4' t'₂ ht'₂) (habc_eq.trans hf'_eq) ho₁ ho₂ with
        ⟨hp₁, hp₂⟩ | ⟨hn₁, hn₂⟩
      · rw [hq₁_pos] at hp₁; rw [hq₂_pos] at hp₂
        exact hOri₁ t₁ ht₁ t₂ ht₂ ht₁₂ x₁ y₁ z₁ ⟨hp₁, hp₂⟩
      · rw [hq₁_neg] at hn₁; rw [hq₂_neg] at hn₂
        exact hOri₁ t₁ ht₁ t₂ ht₂ ht₁₂ x₁ z₁ y₁ ⟨hn₁, hn₂⟩
  have hSingleParentFilter :
      ∀ (P' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) → Bool)
        (t₁_star : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t₁_star ∈ K₁.tets →
        (∀ t₁ ∈ K₁.tets, t₁ ≠ t₁_star → (emit t₁).filter P' = []) →
        (K₁.tets.flatMap emit).filter P' = (emit t₁_star).filter P' := by
    intro P' t₁_star hstar hEmpty
    have hAllEmpty : ∀ (L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        (∀ t₁ ∈ L, (emit t₁).filter P' = []) → (L.flatMap emit).filter P' = [] := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t₁ tl ih =>
        rw [List.flatMap_cons, List.filter_append, hL t₁ List.mem_cons_self,
          ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)), List.nil_append]
    have hInd : ∀ (L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        L.Nodup → t₁_star ∈ L →
        (∀ t₁ ∈ L, t₁ ≠ t₁_star → (emit t₁).filter P' = []) →
        (L.flatMap emit).filter P' = (emit t₁_star).filter P' := by
      intro L hnd hm hE
      induction L with
      | nil => cases hm
      | cons t₁ tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.filter_append]
        rcases List.mem_cons.mp hm with rfl | hm_tl
        · have htl_empty : (tl.flatMap emit).filter P' = [] :=
            hAllEmpty tl (fun s hs => hE s (List.mem_cons_of_mem _ hs)
              (fun heq => hnd.1 (heq ▸ hs)))
          rw [htl_empty, List.append_nil]
        · have hne : t₁ ≠ t₁_star := fun heq => hnd.1 (heq ▸ hm_tl)
          rw [hE t₁ List.mem_cons_self hne, List.nil_append]
          exact ih hnd.2 hm_tl (fun s hs => hE s (List.mem_cons_of_mem _ hs))
    exact hInd K₁.tets hTetNodup₁ hstar hEmpty
  
  have hStratumB0 :
      ∀ (w₀ w₁ w₂ : {w : Fin K₁.n // w ∉ C_ann}),
        w₀ ≠ w₁ → w₁ ≠ w₂ → w₀ ≠ w₂ →
        let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, w₂.1}
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w₀, emb_out w₁, emb_out w₂}
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' ↔
          K₁.isBdryFace f₁) ∧
        ((∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ a b c : Fin (fc1tpzNOut C_ann + N₂),
          ({a, b, c} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) := by
    intro w₀ w₁ w₂ h01 h12 h02 f₁ f'
    have hf₁_card : f₁.card = 3 := (hCard3_iff w₀.1 w₁.1 w₂.1).mpr
      ⟨fun h => h01 (Subtype.ext h), fun h => h12 (Subtype.ext h), fun h => h02 (Subtype.ext h)⟩
    have hf'_card : f'.card = 3 := (hCard3_iff (emb_out w₀) (emb_out w₁) (emb_out w₂)).mpr
      ⟨fun h => h01 (hEmbInj h), fun h => h12 (hEmbInj h), fun h => h02 (hEmbInj h)⟩
    exact (hTransfer1to1 f₁ f' w₀.1 w₁.1 w₂.1 (emb_out w₀) (emb_out w₁) (emb_out w₂)
      rfl rfl hf₁_card hf'_card (hLocB0 w₀ w₁ w₂ h01 h12 h02)).2
  have hStratumB1 :
      ∀ (w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann}) (a : Fin C_ann.card) (u : Fin N₂),
        w₀ ≠ w₁ →
        ι_surf (Pi.single u 1) = Pi.single a 1 →
        let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, vAnn a}
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w₀, emb_out w₁, vMap u}
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' ↔
          K₁.isBdryFace f₁) ∧
        ((∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
          ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
          ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro w₀ w₁ a u h01 hu_corner f₁ f'
    have hf₁_card : f₁.card = 3 := (hCard3_iff w₀.1 w₁.1 (vAnn a)).mpr
      ⟨fun h => h01 (Subtype.ext h),
       fun h => by apply w₁.2; rw [h]; exact hVAnnMem a,
       fun h => by apply w₀.2; rw [h]; exact hVAnnMem a⟩
    have hf'_card : f'.card = 3 := (hCard3_iff (emb_out w₀) (emb_out w₁) (vMap u)).mpr
      ⟨fun h => h01 (hEmbInj h), hEmbNeVMap w₁ u, hEmbNeVMap w₀ u⟩
    refine (hTransfer1to1 f₁ f' w₀.1 w₁.1 (vAnn a) (emb_out w₀) (emb_out w₁) (vMap u)
      rfl rfl hf₁_card hf'_card ?_).2
    intro t₁ ht₁
    have hB1 := hLocB1 w₀ w₁ a u h01 hu_corner t₁ ht₁
    refine ⟨hB1.1, fun hsub₁ => ?_⟩
    obtain ⟨t', ht'_eq, hpos, hneg_swap⟩ := hB1.2 hsub₁
    have ht'_in : t' ∈ K₁.tets.flatMap emit := by
      have hm : t' ∈ emit t₁ := (List.mem_filter.mp (ht'_eq ▸ List.mem_singleton_self t')).1
      exact List.mem_flatMap.mpr ⟨t₁, ht₁, hm⟩
    have hs' := (hStokes t' (hCard4' t' ht'_in)).1
    have hs₁ := (hStokes t₁ (hCard4₁ t₁ ht₁)).1
    refine ⟨t', ht'_eq, hpos, ?_⟩
    rw [hs' (emb_out w₀) (vMap u) (emb_out w₁), hs' (vMap u) (emb_out w₁) (emb_out w₀),
        hs₁ w₀.1 (vAnn a) w₁.1, hs₁ (vAnn a) w₁.1 w₀.1]
    exact hneg_swap
  have hStratumB2 :
      ∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (a b : Fin C_ann.card),
        a < b →
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        ∀ (k : ℕ) (hk : k + 1 < ch.length),
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          let f₁ : Finset (Fin K₁.n) := {w.1, vAnn a, vAnn b}
          let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w, vMap u₀, vMap u₁}
          (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' ↔
            K₁.isBdryFace f₁) ∧
          ((∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
            ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
            ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
          (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
            ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
            ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
            ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro w a b hab hDir ch k hk u₀ u₁ f₁ f'
    have hch_nd : ch.Nodup := (hChSpec a b hDir).2.1
    have hu_ne : u₀ ≠ u₁ := by
      intro heq
      have hk_eq := (hch_nd.getElem_inj_iff (i := k) (j := k + 1)
        (hi := Nat.lt_of_succ_lt hk) (hj := hk)).mp heq
      omega
    have hf₁_card : f₁.card = 3 := (hCard3_iff w.1 (vAnn a) (vAnn b)).mpr
      ⟨fun h => by apply w.2; rw [h]; exact hVAnnMem a,
       fun h => (ne_of_lt hab) (hVAnnInj h),
       fun h => by apply w.2; rw [h]; exact hVAnnMem b⟩
    have hf'_card : f'.card = 3 := (hCard3_iff (emb_out w) (vMap u₀) (vMap u₁)).mpr
      ⟨hEmbNeVMap w u₀, fun h => hu_ne (hVMapInj h), hEmbNeVMap w u₁⟩
    exact (hTransfer1to1 f₁ f' w.1 (vAnn a) (vAnn b) (emb_out w) (vMap u₀) (vMap u₁)
      rfl rfl hf₁_card hf'_card (hLocB2 w a b hab hDir k hk)).2
  
  have hStratum1b :
      ∀ (w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
        w₀ ≠ w₁ →
        (∀ a : Fin C_ann.card, ι_surf (Pi.single u 1) ≠ Pi.single a 1) →
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w₀, emb_out w₁, vMap u}
        (∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
        ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2 ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
          ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro w₀ w₁ u hw_ne hu_noncorner f' ⟨t'₀, ht'₀_in, hf'_sub₀⟩
    let p_u : Fin C_ann.card → ℝ := ι_surf (Pi.single u 1)
    let S_u : Finset (Fin C_ann.card) := Finset.univ.filter (fun i => 0 < p_u i)
    have hParent1b : ∀ t₁ ∈ K₁.tets, ∀ q ∈ emit t₁, f' ⊆ zhTetFinset q →
        (zhTetFinset t₁ ∩ C_ann).card = 2 ∧
        zhTetFinset t₁ = ({w₀.1, w₁.1} : Finset (Fin K₁.n)) ∪ S_u.image vAnn := by
      intro t₁ ht₁ q hq_emit hq_sub
      have hc_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := (hEmitCases t₁ ht₁).1
      have hc_not_le1 : ¬ ((zhTetFinset t₁ ∩ C_ann).card ≤ 1) := by
        intro hle1
        obtain ⟨g, _, hg_out, hg_in, hEmit1⟩ := (hEmitCases t₁ ht₁).2.1 hle1
        rw [hEmit1, List.mem_singleton] at hq_emit
        subst hq_emit
        have hu_mem : vMap u ∈ zhTetFinset (g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2) :=
          hq_sub (by simp [f'])
        have hex : ∃ v ∈ zhTetFinset t₁, g v = vMap u := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact ⟨t₁.1, by simp [zhTetFinset], h.symm⟩
          · exact ⟨t₁.2.1, by simp [zhTetFinset], h.symm⟩
          · exact ⟨t₁.2.2.1, by simp [zhTetFinset], h.symm⟩
          · exact ⟨t₁.2.2.2, by simp [zhTetFinset], h.symm⟩
        obtain ⟨v, _, hgv⟩ := hex
        by_cases hvC : v ∈ C_ann
        · let a := C_ann.equivFin ⟨v, hvC⟩
          obtain ⟨u', hu'_eq, hgu'⟩ := hg_in a
          have hva : (C_ann.equivFin.symm a).1 = v := by simp [a]
          rw [hva, hgv] at hgu'
          have hu'u : u' = u := hVMapInj hgu'.symm
          exact hu_noncorner a (hu'u ▸ hu'_eq)
        · rw [hg_out v hvC] at hgv
          exact hEmbNeVMap ⟨v, hvC⟩ u hgv
      have hc_not_3 : (zhTetFinset t₁ ∩ C_ann).card ≠ 3 := by
        intro hc3
        obtain ⟨σ, w, _, _, hEmit3⟩ := (hEmitCases t₁ ht₁).2.2.2 hc3
        rw [hEmit3, List.mem_map] at hq_emit
        obtain ⟨τ, _, hq_eq⟩ := hq_emit
        have hw_mem : ∀ x : {v : Fin K₁.n // v ∉ C_ann},
            emb_out x ∈ zhTetFinset q → x = w := by
          intro x hx
          rw [← hq_eq] at hx
          split_ifs at hx <;>
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx <;>
            (rcases hx with h | h | h | h;
             · exact hEmbInj h
             · exact absurd h (hEmbNeVMap x _)
             · exact absurd h (hEmbNeVMap x _)
             · exact absurd h (hEmbNeVMap x _))
        have hw₀ := hw_mem w₀ (hq_sub (by simp [f']))
        have hw₁ := hw_mem w₁ (hq_sub (by simp [f']))
        exact hw_ne (hw₀.trans hw₁.symm)
      have hc2 : (zhTetFinset t₁ ∩ C_ann).card = 2 := by omega
      refine ⟨hc2, ?_⟩
      obtain ⟨a, b, x_a, x_b, hab, _, htet₁_eq, hEmit2⟩ := (hEmitCases t₁ ht₁).2.2.1 hc2
      let y₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_a else x_b
      let y₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_b else x_a
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      change emit t₁ = (List.finRange (ch.length - 1)).map (fun k =>
        (emb_out y₀, emb_out y₁,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) at hEmit2
      rw [hEmit2, List.mem_map] at hq_emit
      obtain ⟨k, _, hq_eq⟩ := hq_emit
      have hw_sub : ({w₀.1, w₁.1} : Finset (Fin K₁.n)) ⊆ {x_a.1, x_b.1} := by
        intro v hv
        have hy_pair : ({y₀.1, y₁.1} : Finset (Fin K₁.n)) = {x_a.1, x_b.1} := by
          dsimp [y₀, y₁]; split_ifs <;> ext z <;> simp [or_comm]
        rw [← hy_pair]
        have hx_in : ∀ x : {z : Fin K₁.n // z ∉ C_ann},
            emb_out x ∈ zhTetFinset q → x.1 ∈ ({y₀.1, y₁.1} : Finset (Fin K₁.n)) := by
          intro x hx
          rw [← hq_eq] at hx
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h
          · rw [congrArg Subtype.val (hEmbInj h)]; simp
          · rw [congrArg Subtype.val (hEmbInj h)]; simp
          · exact absurd h (hEmbNeVMap x _)
          · exact absurd h (hEmbNeVMap x _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx_in w₀ (hq_sub (by simp [f']))
        · exact hx_in w₁ (hq_sub (by simp [f']))
      have hw_eq : ({x_a.1, x_b.1} : Finset (Fin K₁.n)) = {w₀.1, w₁.1} := by
        refine (Finset.eq_of_subset_of_card_le hw_sub ?_).symm
        rw [(hCard2_iff w₀.1 w₁.1).mpr (fun h => hw_ne (Subtype.ext h))]
        exact Finset.card_le_two
      have hu_ch : u ∈ ch := by
        have hu_mem := hq_sub (by simp [f'] : vMap u ∈ f')
        rw [← hq_eq] at hu_mem
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with h | h | h | h
        · exact absurd h.symm (hEmbNeVMap _ u)
        · exact absurd h.symm (hEmbNeVMap _ u)
        · rw [hVMapInj h]; exact List.getElem_mem _
        · rw [hVMapInj h]; exact List.getElem_mem _
      have hDir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
        refine hEdgeDir₁ a b (ne_of_lt hab) ⟨t₁, ht₁, ?_⟩
        rw [htet₁_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl <;> simp
      have hp_car : p_u ∈ zhSimplexCarrier C_ann.card {a, b} :=
        ((hChSpec a b hDir).2.2.2.2.2.1 u).mpr hu_ch
      have hSu_eq : S_u = {a, b} := by
        ext i
        simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hpos
          by_contra hnot
          have hz := hp_car.2.2 i (by simp [Finset.mem_insert, Finset.mem_singleton, hnot])
          linarith
        · rintro (rfl | rfl)
          · by_contra hle
            have hzero_a : p_u i = 0 := le_antisymm (not_lt.mp hle) (hp_car.1 i)
            have hcar_b : p_u ∈ zhSimplexCarrier C_ann.card {b} := by
              refine ⟨hp_car.1, hp_car.2.1, fun j hj => ?_⟩
              simp only [Finset.mem_singleton] at hj
              by_cases hji : j = i
              · subst hji; exact hzero_a
              · exact hp_car.2.2 j (by simp [hji, hj])
            exact hu_noncorner b (hCarrierSingleton p_u b hcar_b)
          · by_contra hle
            have hzero_b : p_u i = 0 := le_antisymm (not_lt.mp hle) (hp_car.1 i)
            have hcar_a : p_u ∈ zhSimplexCarrier C_ann.card {a} := by
              refine ⟨hp_car.1, hp_car.2.1, fun j hj => ?_⟩
              simp only [Finset.mem_singleton] at hj
              by_cases hji : j = i
              · subst hji; exact hzero_b
              · exact hp_car.2.2 j (by simp [hj, hji])
            exact hu_noncorner a (hCarrierSingleton p_u a hcar_a)
      rw [htet₁_eq, hSu_eq]
      ext v
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      have hmem_w : v = x_a.1 ∨ v = x_b.1 ↔ v = w₀.1 ∨ v = w₁.1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          Finset.ext_iff.mp hw_eq v
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl (hmem_w.mp (Or.inl rfl))
        · exact Or.inl (hmem_w.mp (Or.inr rfl))
        · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨b, Or.inr rfl, rfl⟩
      · rintro ((rfl | rfl) | ⟨c, rfl | rfl, rfl⟩)
        · rcases hmem_w.mpr (Or.inl rfl) with h | h <;> simp [h]
        · rcases hmem_w.mpr (Or.inr rfl) with h | h <;> simp [h]
        · simp [vAnn]
        · simp [vAnn]
    obtain ⟨t₁_star, hstar_in, ht'₀_emit⟩ := List.mem_flatMap.mp ht'₀_in
    obtain ⟨hc2_star, htet_star_eq⟩ := hParent1b t₁_star hstar_in t'₀ ht'₀_emit hf'_sub₀
    have hFilterStar :
        (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) =
        (emit t₁_star).filter (fun q => decide (f' ⊆ zhTetFinset q)) := by
      refine hSingleParentFilter _ t₁_star hstar_in ?_
      intro t₁ ht₁ hne
      rw [List.filter_eq_nil_iff]
      intro q hq_in
      simp only [decide_eq_true_eq]
      intro hq_sub
      have ⟨_, htet₁_eq⟩ := hParent1b t₁ ht₁ q hq_in hq_sub
      exact hne (hNodupMapInj K₁.tets zhTetFinset hTetMapNodup₁ t₁ ht₁ t₁_star hstar_in
        (htet₁_eq.trans htet_star_eq.symm))
    obtain ⟨a, b, x_a, x_b, hab, hx_lt, htet_ab, hEmit2⟩ := (hEmitCases t₁_star hstar_in).2.2.1 hc2_star
    let y₀ := if zhTetHasOrientedFace t₁_star x_b.1 (vAnn a) (vAnn b) then x_a else x_b
    let y₁ := if zhTetHasOrientedFace t₁_star x_b.1 (vAnn a) (vAnn b) then x_b else x_a
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    let fn : Fin (ch.length - 1) → _ := fun k =>
      (emb_out y₀, emb_out y₁,
       vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
       vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
    change emit t₁_star = (List.finRange (ch.length - 1)).map fn at hEmit2
    have hDir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
      refine hEdgeDir₁ a b (ne_of_lt hab) ⟨t₁_star, hstar_in, ?_⟩
      rw [htet_ab]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl <;> simp
    have hch := hChSpec a b hDir
    have hch_len2 : 2 ≤ ch.length := hch.1
    have hch_nd : ch.Nodup := hch.2.1
    have hw_y_eq : ({emb_out w₀, emb_out w₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) =
        {emb_out y₀, emb_out y₁} := by
      rw [hEmit2, List.mem_map] at ht'₀_emit
      obtain ⟨k₀_w, _, ht'₀_eq⟩ := ht'₀_emit
      have hsub_wy : ({emb_out w₀, emb_out w₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆
          {emb_out y₀, emb_out y₁} := by
        intro q hq
        have hq_tet : q ∈ zhTetFinset t'₀ := hf'_sub₀ (by
          simp only [f', Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl <;> simp)
        rw [← ht'₀_eq] at hq_tet
        simp only [fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢ hq_tet
        rcases hq with rfl | rfl <;>
          (rcases hq_tet with h | h | h | h;
           · exact Or.inl h
           · exact Or.inr h
           · exact absurd h (hEmbNeVMap _ _)
           · exact absurd h (hEmbNeVMap _ _))
      refine Finset.eq_of_subset_of_card_le hsub_wy ?_
      rw [(hCard2_iff (emb_out w₀) (emb_out w₁)).mpr (fun h => hw_ne (hEmbInj h))]
      exact Finset.card_le_two
    have hf'_eq_y : f' = {emb_out y₀, emb_out y₁, vMap u} := by
      ext q
      have hmem_wy := Finset.ext_iff.mp hw_y_eq q
      simp only [f', Finset.mem_insert, Finset.mem_singleton] at hmem_wy ⊢
      rcases hmem_wy with ⟨h1, h2⟩
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases h1 (Or.inl rfl) with h | h <;> simp [h]
        · rcases h1 (Or.inr rfl) with h | h <;> simp [h]
        · simp
      · rintro (rfl | rfl | rfl)
        · rcases h2 (Or.inl rfl) with h | h <;> simp [h]
        · rcases h2 (Or.inr rfl) with h | h <;> simp [h]
        · simp
    have hu_ch : u ∈ ch := by
      have hu_tet : vMap u ∈ zhTetFinset t'₀ := hf'_sub₀ (by simp [f'])
      rw [hEmit2, List.mem_map] at ht'₀_emit
      obtain ⟨k, _, ht'₀_eq⟩ := ht'₀_emit
      rw [← ht'₀_eq] at hu_tet
      simp only [fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_tet
      rcases hu_tet with h | h | h | h
      · exact absurd h.symm (hEmbNeVMap y₀ u)
      · exact absurd h.symm (hEmbNeVMap y₁ u)
      · rw [hVMapInj h]; exact List.getElem_mem _
      · rw [hVMapInj h]; exact List.getElem_mem _
    obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_ch
    have hk₀_ne0 : k₀ ≠ 0 := by
      intro h0; subst h0
      have hc0 := hch.2.2.1 hk₀_lt
      rw [hk₀_eq] at hc0
      exact hu_noncorner a hc0
    have hk₀_ne_last : k₀ ≠ ch.length - 1 := by
      intro hlast; subst hlast
      have hcL := hch.2.2.2.1 hk₀_lt
      rw [hk₀_eq] at hcL
      exact hu_noncorner b hcL
    have hk₀_pos : 0 < k₀ := by omega
    have hk₀_lt_sub1 : k₀ < ch.length - 1 := by omega
    let i₁ : Fin (ch.length - 1) := ⟨k₀ - 1, by omega⟩
    let i₂ : Fin (ch.length - 1) := ⟨k₀, hk₀_lt_sub1⟩
    have hi12_ne : i₁ ≠ i₂ := by
      intro heq
      have hv : i₁.val = i₂.val := congrArg Fin.val heq
      dsimp [i₁, i₂] at hv
      omega
    have hSubFn_iff : ∀ k : Fin (ch.length - 1),
        f' ⊆ zhTetFinset (fn k) ↔ k = i₁ ∨ k = i₂ := by
      intro k
      rw [hf'_eq_y]
      constructor
      · intro hsub
        have hu_in : vMap u ∈ zhTetFinset (fn k) := hsub (by simp)
        simp only [fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h | h | h | h
        · exact absurd h.symm (hEmbNeVMap y₀ u)
        · exact absurd h.symm (hEmbNeVMap y₁ u)
        · have hueq : ch[k₀]'hk₀_lt = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) :=
            hk₀_eq.trans (hVMapInj h)
          have hkeq := (hch_nd.getElem_inj_iff).mp hueq
          right; ext; dsimp [i₂]; omega
        · have hueq : ch[k₀]'hk₀_lt = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) :=
            hk₀_eq.trans (hVMapInj h)
          have hkeq := (hch_nd.getElem_inj_iff).mp hueq
          left; ext; dsimp [i₁]; omega
      · intro hki q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        simp only [fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hq with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hki with rfl | rfl
          · right; right; right
            apply congrArg vMap
            rw [← hk₀_eq]
            congr 1
            dsimp [i₁]; omega
          · right; right; left
            apply congrArg vMap
            rw [← hk₀_eq]
    let LF := (List.finRange (ch.length - 1)).filter (fun k => decide (f' ⊆ zhTetFinset (fn k)))
    have hEmitFilter :
        (emit t₁_star).filter (fun q => decide (f' ⊆ zhTetFinset q)) = LF.map fn := by
      rw [hEmit2, List.filter_map]
      rfl
    have hLF_nd : LF.Nodup := (List.nodup_finRange _).filter _
    have hLF_finset : LF.toFinset = {i₁, i₂} := by
      ext k
      simp only [LF, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, hSubFn_iff, Finset.mem_insert, Finset.mem_singleton]
    have hLF_len : LF.length = 2 := by
      rw [← List.toFinset_card_of_nodup hLF_nd, hLF_finset]
      exact (hCard2_iff i₁ i₂).mpr hi12_ne
    refine ⟨?_, ?_⟩
    · rw [hFilterStar, hEmitFilter, List.length_map, hLF_len]
    · intro t'₁ ht'₁ t'₂ ht'₂ hne' p q r hpqr_eq ⟨ho₁, ho₂⟩
      have hsub'₁ : f' ⊆ zhTetFinset t'₁ :=
        hpqr_eq ▸ (hStokes t'₁ (hCard4' t'₁ ht'₁)).2.1 p q r ho₁ |>.2.1
      have hsub'₂ : f' ⊆ zhTetFinset t'₂ :=
        hpqr_eq ▸ (hStokes t'₂ (hCard4' t'₂ ht'₂)).2.1 p q r ho₂ |>.2.1
      have hm₁ : t'₁ ∈ LF.map fn := by
        have hm : t'₁ ∈ (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₁, decide_eq_true hsub'₁⟩
        rwa [hFilterStar, hEmitFilter] at hm
      have hm₂ : t'₂ ∈ LF.map fn := by
        have hm : t'₂ ∈ (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht'₂, decide_eq_true hsub'₂⟩
        rwa [hFilterStar, hEmitFilter] at hm
      have hpair_mem : ∀ s ∈ LF.map fn, s = fn i₁ ∨ s = fn i₂ := by
        intro s hs
        obtain ⟨k, hk_LF, rfl⟩ := List.mem_map.mp hs
        have hk_fin : k ∈ ({i₁, i₂} : Finset _) := hLF_finset ▸ List.mem_toFinset.mpr hk_LF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_fin
        rcases hk_fin with rfl | rfl <;> simp
      have hi₁_in : fn i₁ ∈ K₁.tets.flatMap emit := by
        refine List.mem_flatMap.mpr ⟨t₁_star, hstar_in, ?_⟩
        rw [hEmit2]; exact List.mem_map_of_mem (List.mem_finRange i₁)
      have hi₂_in : fn i₂ ∈ K₁.tets.flatMap emit := by
        refine List.mem_flatMap.mpr ⟨t₁_star, hstar_in, ?_⟩
        rw [hEmit2]; exact List.mem_map_of_mem (List.mem_finRange i₂)
      let x' := emb_out y₀
      let y' := emb_out y₁
      let z' := vMap u
      have hi₁_pos : zhTetHasOrientedFace (fn i₁) x' y' z' = true := by
        have hz_eq : vMap (ch[i₁.val + 1]'(Nat.add_lt_of_lt_sub i₁.isLt)) = z' := by
          dsimp [z']; apply congrArg vMap; rw [← hk₀_eq]; congr 1; dsimp [i₁]; omega
        unfold zhTetHasOrientedFace
        have hev : zhEvenCycle3 (fn i₁).1 (fn i₁).2.1 (fn i₁).2.2.2 x' y' z' = true := by
          dsimp [fn, x', y']; rw [hz_eq]; unfold zhEvenCycle3; simp
        rw [hev]; simp
      have hi₁_neg : zhTetHasOrientedFace (fn i₁) x' z' y' = false :=
        ((hStokes (fn i₁) (hCard4' (fn i₁) hi₁_in)).2.1 x' y' z' hi₁_pos).2.2
      have hi₂_neg : zhTetHasOrientedFace (fn i₂) x' z' y' = true := by
        have hz_eq : vMap (ch[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt (Nat.sub_le _ _))) = z' := by
          dsimp [z', i₂]; apply congrArg vMap; exact hk₀_eq
        unfold zhTetHasOrientedFace
        have hev : zhEvenCycle3 (fn i₂).1 (fn i₂).2.2.1 (fn i₂).2.1 x' z' y' = true := by
          dsimp [fn, x', y']; rw [hz_eq]; unfold zhEvenCycle3; simp
        rw [hev]; simp
      have hi₂_pos : zhTetHasOrientedFace (fn i₂) x' y' z' = false :=
        ((hStokes (fn i₂) (hCard4' (fn i₂) hi₂_in)).2.1 x' z' y' hi₂_neg).2.2
      rcases hOriRed t'₁ t'₂ p q r x' y' z'
          (hCard4' t'₁ ht'₁) (hCard4' t'₂ ht'₂) (hpqr_eq.trans hf'_eq_y) ho₁ ho₂ with
        ⟨hp₁, hp₂⟩ | ⟨hn₁, hn₂⟩
      · rcases hpair_mem t'₁ hm₁ with rfl | rfl <;> rcases hpair_mem t'₂ hm₂ with rfl | rfl
        · exact hne' rfl
        · rw [hi₂_pos] at hp₂; cases hp₂
        · rw [hi₂_pos] at hp₁; cases hp₁
        · exact hne' rfl
      · rcases hpair_mem t'₁ hm₁ with rfl | rfl <;> rcases hpair_mem t'₂ hm₂ with rfl | rfl
        · exact hne' rfl
        · rw [hi₁_neg] at hn₁; cases hn₁
        · rw [hi₁_neg] at hn₂; cases hn₂
        · exact hne' rfl
  
  have hFilterUnique : ∀ {α : Type} (L : List α) (p : α → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, p x = true ↔ x = x₀) → L.filter p = [x₀] := by
    intro α L p x₀ hnd hx₀ hp
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hx₀_tl
      · rw [(hp x₀ List.mem_cons_self).mpr rfl]; simp only [↓reduceIte, List.cons.injEq, true_and]
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        exact hnd.1 (((hp y (List.mem_cons_of_mem _ hy)).mp hpy) ▸ hy)
      · have hne : hd ≠ x₀ := fun heq => hnd.1 (heq ▸ hx₀_tl)
        have hphd : ¬ (p hd = true) := fun h => hne ((hp hd List.mem_cons_self).mp h)
        simp only [hphd]
        exact ih hnd.2 hx₀_tl (fun y hy => hp y (List.mem_cons_of_mem _ hy))
  have hNoSharedDirEdge : ∀ {nV : ℕ} (L : List (CombTri nV)),
      L.Nodup → (combDirEdges L).Nodup →
      ∀ τ₁ ∈ L, ∀ τ₂ ∈ L, τ₁ ≠ τ₂ → ∀ e : Fin nV × Fin nV,
      e ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
      e ∉ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
    intro nV L hnd hdir
    induction L with
    | nil => intro τ₁ hτ₁; cases hτ₁
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [combDirEdges, List.flatMap_cons, List.nodup_append] at hdir
      intro τ₁ hτ₁ τ₂ hτ₂ hne e he₁ he₂
      rcases List.mem_cons.mp hτ₁ with rfl | hτ₁_tl <;>
        rcases List.mem_cons.mp hτ₂ with rfl | hτ₂_tl
      · exact hne rfl
      · exact hdir.2.2 e he₁ e (List.mem_flatMap.mpr ⟨τ₂, hτ₂_tl, he₂⟩) rfl
      · exact hdir.2.2 e he₂ e (List.mem_flatMap.mpr ⟨τ₁, hτ₁_tl, he₁⟩) rfl
      · exact ih hnd.2 hdir.2.1 τ₁ hτ₁_tl τ₂ hτ₂_tl hne e he₁ he₂
  have hTriEdgeDir : ∀ (τ : CombTri N₂) (u₀ u₁ : Fin N₂),
      u₀ ≠ u₁ → ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ →
      (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∨
      (u₁, u₀) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
    intro τ u₀ u₁ hne hsub
    have hu₀ : u₀ ∈ dTriFinset τ := hsub (by simp)
    have hu₁ : u₁ ∈ dTriFinset τ := hsub (by simp)
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀ hu₁
    rcases hu₀ with rfl | rfl | rfl <;> rcases hu₁ with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | simp
  have hFnTauBase :
      ∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (posOri : Bool) (τ : CombTri N₂),
        let q := if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        zhTetFinset q = {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} ∧
        ((zhTetFinset q).card = 4 →
          zhTetHasOrientedFace q (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) = posOri) := by
    intro w posOri τ q
    refine ⟨?_, ?_⟩
    · dsimp [q]
      split_ifs
      · rfl
      · ext x
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    · intro hc4
      cases posOri
      · have ho_rev : zhTetHasOrientedFace q (vMap τ.1) (vMap τ.2.2) (vMap τ.2.1) = true := by
          dsimp [q]; unfold zhTetHasOrientedFace
          have hev : zhEvenCycle3 (vMap τ.1) (vMap τ.2.2) (vMap τ.2.1)
              (vMap τ.1) (vMap τ.2.2) (vMap τ.2.1) = true := by
            unfold zhEvenCycle3; simp
          rw [hev]; simp
        exact ((hStokes q hc4).2.1 (vMap τ.1) (vMap τ.2.2) (vMap τ.2.1) ho_rev).2.2
      · dsimp [q]; unfold zhTetHasOrientedFace
        have hev : zhEvenCycle3 (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
            (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) = true := by
          unfold zhEvenCycle3; simp
        rw [hev]; simp
  have hFnTauSide :
      ∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (posOri : Bool) (τ : CombTri N₂) (u₀ u₁ : Fin N₂),
        let q := if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        (zhTetFinset q).card = 4 →
        u₀ ≠ u₁ →
        (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
        zhTetHasOrientedFace q (emb_out w) (vMap u₁) (vMap u₀) = posOri ∧
        zhTetHasOrientedFace q (emb_out w) (vMap u₀) (vMap u₁) = !posOri := by
    intro w posOri τ u₀ u₁ q hc4 hu_ne he_dir
    obtain ⟨htet_q, hbase_q⟩ := hFnTauBase w posOri τ
    change zhTetFinset q = _ at htet_q
    change (zhTetFinset q).card = 4 → _ at hbase_q
    have hs := hStokes q hc4
    have h1 : zhTetHasOrientedFace q (emb_out w) (vMap u₁) (vMap u₀) = posOri := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_dir
      rcases he_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hs.2.2 (emb_out w) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) htet_q]
        exact hbase_q hc4
      · have htet_q2 : zhTetFinset q = {emb_out w, vMap τ.2.1, vMap τ.2.2, vMap τ.1} := by
          rw [htet_q]; ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        rw [← hs.2.2 (emb_out w) (vMap τ.2.1) (vMap τ.2.2) (vMap τ.1) htet_q2,
            ← hs.1 (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)]
        exact hbase_q hc4
      · have htet_q3 : zhTetFinset q = {emb_out w, vMap τ.2.2, vMap τ.1, vMap τ.2.1} := by
          rw [htet_q]; ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
        rw [← hs.2.2 (emb_out w) (vMap τ.2.2) (vMap τ.1) (vMap τ.2.1) htet_q3,
            ← hs.1 (vMap τ.2.1) (vMap τ.2.2) (vMap τ.1),
            ← hs.1 (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)]
        exact hbase_q hc4
    refine ⟨h1, ?_⟩
    have hc3_side : ({emb_out w, vMap u₁, vMap u₀} : Finset (Fin (fc1tpzNOut C_ann + N₂))).card = 3 :=
      (hCard3_iff (emb_out w) (vMap u₁) (vMap u₀)).mpr
        ⟨hEmbNeVMap w u₁, fun h => hu_ne.symm (hVMapInj h), hEmbNeVMap w u₀⟩
    have hsub_side : ({emb_out w, vMap u₁, vMap u₀} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆
        zhTetFinset q := by
      rw [htet_q]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_dir
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases he_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rcases hx with rfl | rfl | rfl <;> simp)
    rw [hOriFlip4 q (emb_out w) (vMap u₁) (vMap u₀) hc4 hc3_side hsub_side, h1]
  
  have hStratum21 :
      ∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (u₀ u₁ : Fin N₂),
        u₀ ≠ u₁ →
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w, vMap u₀, vMap u₁}
        (∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
        (((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
         ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
          ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) ∧
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' →
          ∃ (w_b : Fin K₁.n) (hw_b : w_b ∉ C_ann) (a b : Fin C_ann.card)
            (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
            a < b ∧
            K₁.isBdryFace {w_b, vAnn a, vAnn b} ∧
            let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            f' = {emb_out ⟨w_b, hw_b⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}) := by
    intro w u₀ u₁ hu_ne f' hex
    obtain ⟨t'₀, ht'₀_in, hf'_sub₀⟩ := hex
    obtain ⟨t₁_0, ht₁_0, ht'₀_emit⟩ := List.mem_flatMap.mp ht'₀_in
    have hReduceB2 :
        (∃ (a b : Fin C_ann.card), a < b ∧
          ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
          let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
          ∃ (k : ℕ) (hk : k + 1 < ch.length),
            ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) →
        (((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
         ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
          ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) ∧
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' →
          ∃ (w_b : Fin K₁.n) (hw_b : w_b ∉ C_ann) (a b : Fin C_ann.card)
            (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
            a < b ∧
            K₁.isBdryFace {w_b, vAnn a, vAnn b} ∧
            let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            f' = {emb_out ⟨w_b, hw_b⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}) := by
      rintro ⟨a, b, hab, hDir, k, hk, hueq⟩
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      let c₀ := ch[k]'(Nat.lt_of_succ_lt hk)
      let c₁ := ch[k + 1]'hk
      have hf'_eq_ch : f' = {emb_out w, vMap c₀, vMap c₁} := by
        ext q
        have hmem_u := Finset.ext_iff.mp hueq
        simp only [f', Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · have h := (hmem_u u₀).mp (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> simp [c₀, c₁, ch]
          · have h := (hmem_u u₁).mp (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> simp [c₀, c₁, ch]
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · have h := (hmem_u c₀).mpr (by simp [c₀, ch])
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> simp
          · have h := (hmem_u c₁).mpr (by simp [c₁, ch])
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl <;> simp
      have hB2 := hStratumB2 w a b hab hDir k hk
      dsimp only at hB2
      rw [← hf'_eq_ch] at hB2
      refine ⟨hB2.2.1 ⟨t'₀, ht'₀_in, hf'_sub₀⟩, hB2.2.2, ?_⟩
      intro hbdry'
      refine ⟨w.1, w.2, a, b, k, hk, hab, hB2.1.mp hbdry', ?_⟩
      have hw_eta : (⟨w.1, w.2⟩ : {v : Fin K₁.n // v ∉ C_ann}) = w := Subtype.ext rfl
      rw [hw_eta]
      exact hf'_eq_ch
    have hc₀_le3 : (zhTetFinset t₁_0 ∩ C_ann).card ≤ 3 := (hEmitCases t₁_0 ht₁_0).1
    have hc₀_not_le1 : ¬ ((zhTetFinset t₁_0 ∩ C_ann).card ≤ 1) := by
      intro hle1
      exact hNoTwoVMapLe1 t₁_0 t'₀ u₀ u₁ ht₁_0 hle1 ht'₀_emit hu_ne (by
        intro q hq; apply hf'_sub₀
        simp only [f', Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl <;> simp)
    by_cases hc₀_2 : (zhTetFinset t₁_0 ∩ C_ann).card = 2
    · obtain ⟨a, b, x_a, x_b, hab, _, htet₀_eq, hEmit2⟩ := (hEmitCases t₁_0 ht₁_0).2.2.1 hc₀_2
      have hDir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
        refine hEdgeDir₁ a b (ne_of_lt hab) ⟨t₁_0, ht₁_0, ?_⟩
        rw [htet₀_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl <;> simp
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      have hch_len2 : 2 ≤ ch.length := (hChSpec a b hDir).1
      rw [hEmit2, List.mem_map] at ht'₀_emit
      obtain ⟨k, _, ht'₀_eq⟩ := ht'₀_emit
      have hk_lt : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
      have hu_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆
          {ch[k.val]'(Nat.lt_of_succ_lt hk_lt), ch[k.val + 1]'hk_lt} := by
        intro u hu
        have hv_in : vMap u ∈ zhTetFinset t'₀ := hf'_sub₀ (by
          simp only [f', Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl <;> simp)
        rw [← ht'₀_eq] at hv_in
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in ⊢
        rcases hv_in with h | h | h | h
        · exact absurd h.symm (hEmbNeVMap _ u)
        · exact absurd h.symm (hEmbNeVMap _ u)
        · exact Or.inl (hVMapInj h)
        · exact Or.inr (hVMapInj h)
      have hu_eq : ({u₀, u₁} : Finset (Fin N₂)) =
          {ch[k.val]'(Nat.lt_of_succ_lt hk_lt), ch[k.val + 1]'hk_lt} := by
        refine Finset.eq_of_subset_of_card_le hu_sub ?_
        rw [(hCard2_iff u₀ u₁).mpr hu_ne]
        exact Finset.card_le_two
      exact hReduceB2 ⟨a, b, hab, hDir, k.val, hk_lt, hu_eq⟩
    · have hc₀_3 : (zhTetFinset t₁_0 ∩ C_ann).card = 3 := by omega
      obtain ⟨σ₀, w', hσ₀_in, htet₀_eq, hEmit3⟩ := (hEmitCases t₁_0 ht₁_0).2.2.2 hc₀_3
      rw [hEmit3, List.mem_map] at ht'₀_emit
      obtain ⟨τ₀, hτ₀_patch, ht'₀_eq⟩ := ht'₀_emit
      have hτ₀_tris₂ : τ₀ ∈ tris₂ := ((hMemPatch σ₀ τ₀).mp hτ₀_patch).1
      have hτ₀_car : ∀ u ∈ dTriFinset τ₀,
          ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) :=
        ((hMemPatch σ₀ τ₀).mp hτ₀_patch).2
      have htet'_τ₀ := (hFnTauBase w'
        (zhTetHasOrientedFace t₁_0 (vAnn σ₀.1) (vAnn σ₀.2.1) (vAnn σ₀.2.2)) τ₀).1
      have htet_t'₀ : zhTetFinset t'₀ = {emb_out w', vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2} := by
        rw [← ht'₀_eq]; exact htet'_τ₀
      have hw_eq : w = w' := by
        have hw_in : emb_out w ∈ zhTetFinset t'₀ := hf'_sub₀ (by simp [f'])
        rw [htet_t'₀] at hw_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with h | h | h | h
        · exact hEmbInj h
        · exact absurd h (hEmbNeVMap w _)
        · exact absurd h (hEmbNeVMap w _)
        · exact absurd h (hEmbNeVMap w _)
      subst hw_eq
      let e₂ : Finset (Fin N₂) := {u₀, u₁}
      have he₂_card : e₂.card = 2 := (hCard2_iff u₀ u₁).mpr hu_ne
      have he₂_sub_τ₀ : e₂ ⊆ dTriFinset τ₀ := by
        intro u hu
        have hv_in : vMap u ∈ zhTetFinset t'₀ := hf'_sub₀ (by
          simp only [e₂, f', Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl <;> simp)
        rw [htet_t'₀] at hv_in
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in ⊢
        rcases hv_in with h | h | h | h
        · exact absurd h.symm (hEmbNeVMap w u)
        · exact Or.inl (hVMapInj h)
        · exact Or.inr (Or.inl (hVMapInj h))
        · exact Or.inr (Or.inr (hVMapInj h))
      have he₂_surf2 : e₂ ∈ surf2Edges N₂ F₂_std := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he₂_card, dTriFinset τ₀, List.mem_map_of_mem hτ₀_tris₂, he₂_sub_τ₀⟩
      let p₀ : Fin C_ann.card → ℝ := ι_surf (Pi.single u₀ 1)
      let p₁ : Fin C_ann.card → ℝ := ι_surf (Pi.single u₁ 1)
      have hp₀_σ₀ : p₀ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) :=
        hτ₀_car u₀ (he₂_sub_τ₀ (by simp [e₂]))
      have hp₁_σ₀ : p₁ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ₀) :=
        hτ₀_car u₁ (he₂_sub_τ₀ (by simp [e₂]))
      let S : Finset (Fin C_ann.card) := Finset.univ.filter (fun i => 0 < p₀ i + p₁ i)
      have hSuppIff : ∀ A : Finset (Fin C_ann.card),
          S ⊆ A ↔ p₀ ∈ zhSimplexCarrier C_ann.card A ∧ p₁ ∈ zhSimplexCarrier C_ann.card A := by
        intro A
        constructor
        · intro hSA
          refine ⟨⟨hp₀_σ₀.1, hp₀_σ₀.2.1, fun i hi => ?_⟩,
                  ⟨hp₁_σ₀.1, hp₁_σ₀.2.1, fun i hi => ?_⟩⟩
          · have hnotS : i ∉ S := fun hs => hi (hSA hs)
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
            have h0 := hp₀_σ₀.1 i; have h1 := hp₁_σ₀.1 i; linarith
          · have hnotS : i ∉ S := fun hs => hi (hSA hs)
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
            have h0 := hp₀_σ₀.1 i; have h1 := hp₁_σ₀.1 i; linarith
        · rintro ⟨hp₀A, hp₁A⟩ i hiS
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          by_contra hiA
          have hz₀ := hp₀A.2.2 i hiA
          have hz₁ := hp₁A.2.2 i hiA
          linarith
      have hS_sub_σ₀ : S ⊆ dTriFinset σ₀ := (hSuppIff (dTriFinset σ₀)).mpr ⟨hp₀_σ₀, hp₁_σ₀⟩
      have hσ₀_card3 : (dTriFinset σ₀).card = 3 := by
        obtain ⟨d12, d23, d31⟩ := hTriDist₁ σ₀ hσ₀_in
        exact (hCard3_iff σ₀.1 σ₀.2.1 σ₀.2.2).mpr ⟨d12, d23, d31.symm⟩
      have hS_le3 : S.card ≤ 3 := hσ₀_card3 ▸ Finset.card_le_card hS_sub_σ₀
      have hS_ne0 : S.card ≠ 0 := by
        intro hc0
        have hS_emp : S = ∅ := Finset.card_eq_zero.mp hc0
        have hp₀_emp : p₀ ∈ zhSimplexCarrier C_ann.card ∅ :=
          ((hSuppIff ∅).mp (hS_emp ▸ Finset.Subset.refl _)).1
        have hsum0 : ∑ i : Fin C_ann.card, p₀ i = 0 :=
          Finset.sum_eq_zero (fun i _ => hp₀_emp.2.2 i (Finset.notMem_empty i))
        linarith [hp₀_emp.2.1]
      have hS_ne1 : S.card ≠ 1 := by
        intro hc1
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
        have ⟨hp₀_a, hp₁_a⟩ := (hSuppIff {a}).mp (ha_eq ▸ Finset.Subset.refl _)
        have h0_eq : p₀ = Pi.single a 1 := hCarrierSingleton p₀ a hp₀_a
        have h1_eq : p₁ = Pi.single a 1 := hCarrierSingleton p₁ a hp₁_a
        exact hu_ne ((hCornerUniq a).unique h0_eq h1_eq)
      by_cases hS_card2 : S.card = 2
      · obtain ⟨x, y, hxy, hS_xy⟩ := Finset.card_eq_two.mp hS_card2
        have hOrder : ∃ a b : Fin C_ann.card, a < b ∧ S = {a, b} := by
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · exact ⟨x, y, hlt, hS_xy⟩
          · exact absurd rfl hxy
          · exact ⟨y, x, hgt, hS_xy.trans (Finset.pair_comm x y)⟩
        obtain ⟨a, b, hab, hS_ab⟩ := hOrder
        have hab_sub_σ₀ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ₀ := hS_ab ▸ hS_sub_σ₀
        have hDir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
          refine hEdgeDir₁ a b (ne_of_lt hab) ⟨t₁_0, ht₁_0, ?_⟩
          rw [htet₀_eq]
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          have ha_in : a ∈ dTriFinset σ₀ := hab_sub_σ₀ (by simp)
          have hb_in : b ∈ dTriFinset σ₀ := hab_sub_σ₀ (by simp)
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          rcases hv with rfl | rfl
          · rcases ha_in with rfl | rfl | rfl <;> simp
          · rcases hb_in with rfl | rfl | rfl <;> simp
        have ⟨hp₀_ab, hp₁_ab⟩ := (hSuppIff {a, b}).mp (hS_ab ▸ Finset.Subset.refl _)
        have he₂_car_ab : ∀ u ∈ e₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} := by
          intro u hu
          simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hp₀_ab
          · exact hp₁_ab
        obtain ⟨k, hk, he₂_ch⟩ := (hChSpec a b hDir).2.2.2.2.2.2 e₂ he₂_surf2 he₂_car_ab
        exact hReduceB2 ⟨a, b, hab, hDir, k, hk, he₂_ch⟩
      · have hS_card3 : S.card = 3 := by omega
        have hσ₀_eq_S : dTriFinset σ₀ = S :=
          (Finset.eq_of_subset_of_card_le hS_sub_σ₀ (by omega)).symm
        have hParent2b : ∀ t₁ ∈ K₁.tets, ∀ q ∈ emit t₁, f' ⊆ zhTetFinset q → t₁ = t₁_0 := by
          intro t₁ ht₁ q hq_emit hq_sub
          have hc_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := (hEmitCases t₁ ht₁).1
          have hc_not_le1 : ¬ ((zhTetFinset t₁ ∩ C_ann).card ≤ 1) := by
            intro hle1
            exact hNoTwoVMapLe1 t₁ q u₀ u₁ ht₁ hle1 hq_emit hu_ne (by
              intro x hx; apply hq_sub
              simp only [f', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl <;> simp)
          have hc_not_2 : (zhTetFinset t₁ ∩ C_ann).card ≠ 2 := by
            intro hc2
            obtain ⟨a', b', x_a, x_b, hab', _, htet₁_eq, hEmit2'⟩ :=
              (hEmitCases t₁ ht₁).2.2.1 hc2
            have hDir' : (a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann := by
              refine hEdgeDir₁ a' b' (ne_of_lt hab') ⟨t₁, ht₁, ?_⟩
              rw [htet₁_eq]; intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with rfl | rfl <;> simp
            let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
            rw [hEmit2', List.mem_map] at hq_emit
            obtain ⟨k, _, hq_eq⟩ := hq_emit
            have hu_in_ch : ∀ u : Fin N₂, vMap u ∈ f' → u ∈ ch' := by
              intro u hu
              have hv := hq_sub hu
              rw [← hq_eq] at hv
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with h | h | h | h
              · exact absurd h.symm (hEmbNeVMap _ u)
              · exact absurd h.symm (hEmbNeVMap _ u)
              · rw [hVMapInj h]; exact List.getElem_mem _
              · rw [hVMapInj h]; exact List.getElem_mem _
            have hp₀_ab' : p₀ ∈ zhSimplexCarrier C_ann.card {a', b'} :=
              ((hChSpec a' b' hDir').2.2.2.2.2.1 u₀).mpr (hu_in_ch u₀ (by simp [f']))
            have hp₁_ab' : p₁ ∈ zhSimplexCarrier C_ann.card {a', b'} :=
              ((hChSpec a' b' hDir').2.2.2.2.2.1 u₁).mpr (hu_in_ch u₁ (by simp [f']))
            have hS_sub_ab' : S ⊆ {a', b'} := (hSuppIff {a', b'}).mpr ⟨hp₀_ab', hp₁_ab'⟩
            have hle := Finset.card_le_card hS_sub_ab'
            have hle2 := Finset.card_le_two (a := a') (b := b')
            omega
          have hc3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
          obtain ⟨σ, w₁, hσ_in, htet₁_eq, hEmit3'⟩ := (hEmitCases t₁ ht₁).2.2.2 hc3
          rw [hEmit3', List.mem_map] at hq_emit
          obtain ⟨τ, hτ_patch, hq_eq⟩ := hq_emit
          have htet_q : zhTetFinset q = {emb_out w₁, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
            rw [← hq_eq]
            exact (hFnTauBase w₁
              (zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)) τ).1
          have hw₁_eq : w = w₁ := by
            have hw_in := hq_sub (by simp [f'] : emb_out w ∈ f')
            rw [htet_q] at hw_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with h | h | h | h
            · exact hEmbInj h
            · exact absurd h (hEmbNeVMap w _)
            · exact absurd h (hEmbNeVMap w _)
            · exact absurd h (hEmbNeVMap w _)
          have he₂_sub_τ : e₂ ⊆ dTriFinset τ := by
            intro u hu
            have hv : vMap u ∈ zhTetFinset q := hq_sub (by
              simp only [e₂, f', Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hu with rfl | rfl <;> simp)
            rw [htet_q] at hv
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with h | h | h | h
            · exact absurd h.symm (hEmbNeVMap w₁ u)
            · exact Or.inl (hVMapInj h)
            · exact Or.inr (Or.inl (hVMapInj h))
            · exact Or.inr (Or.inr (hVMapInj h))
          have hτ_car := ((hMemPatch σ τ).mp hτ_patch).2
          have hp₀_σ : p₀ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) :=
            hτ_car u₀ (he₂_sub_τ (by simp [e₂]))
          have hp₁_σ : p₁ ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) :=
            hτ_car u₁ (he₂_sub_τ (by simp [e₂]))
          have hS_sub_σ : S ⊆ dTriFinset σ := (hSuppIff (dTriFinset σ)).mpr ⟨hp₀_σ, hp₁_σ⟩
          have hσ_card_le3 : (dTriFinset σ).card ≤ 3 := by
            dsimp [dTriFinset]
            calc ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)).card
              _ ≤ ({σ.2.1, σ.2.2} : Finset (Fin C_ann.card)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({σ.2.2} : Finset (Fin C_ann.card)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          have hσ_eq_S : dTriFinset σ = S :=
            (Finset.eq_of_subset_of_card_le hS_sub_σ (by omega)).symm
          have hσ_eq_σ₀ : σ = σ₀ :=
            hNodupMapInj tris_ann dTriFinset hTriMapNodup₁ σ hσ_in σ₀ hσ₀_in
              (hσ_eq_S.trans hσ₀_eq_S.symm)
          subst hσ_eq_σ₀
          subst hw₁_eq
          exact hNodupMapInj K₁.tets zhTetFinset hTetMapNodup₁ t₁ ht₁ t₁_0 ht₁_0
            (htet₁_eq.trans htet₀_eq.symm)
        have hFilter0 :
            (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) =
            (emit t₁_0).filter (fun q => decide (f' ⊆ zhTetFinset q)) := by
          refine hSingleParentFilter _ t₁_0 ht₁_0 ?_
          intro t₁ ht₁ hne
          rw [List.filter_eq_nil_iff]
          intro q hq_in hq_dec
          exact hne (hParent2b t₁ ht₁ q hq_in (of_decide_eq_true hq_dec))
        let P_σ₀ := cut2epPatchTris σ₀ tris₂ ι_surf
        let P_std := P_σ₀.map dTriFinset
        let posOri := zhTetHasOrientedFace t₁_0 (vAnn σ₀.1) (vAnn σ₀.2.1) (vAnn σ₀.2.2)
        let fn_τ : CombTri N₂ → _ := fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        change emit t₁_0 = P_σ₀.map fn_τ at hEmit3
        have hSubFnTau : ∀ τ : CombTri N₂, f' ⊆ zhTetFinset (fn_τ τ) ↔ e₂ ⊆ dTriFinset τ := by
          intro τ
          have htet_fn := (hFnTauBase w posOri τ).1
          change zhTetFinset (fn_τ τ) = _ at htet_fn
          rw [htet_fn]
          constructor
          · intro hsub u hu
            have hv : vMap u ∈ ({emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset _) :=
              hsub (by
                simp only [e₂, f', Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl <;> simp)
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with h | h | h | h
            · exact absurd h.symm (hEmbNeVMap w u)
            · exact Or.inl (hVMapInj h)
            · exact Or.inr (Or.inl (hVMapInj h))
            · exact Or.inr (Or.inr (hVMapInj h))
          · intro hsub q hq
            simp only [f', Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with rfl | rfl | rfl
            · exact Or.inl rfl
            · have hu₀ := hsub (by simp [e₂] : u₀ ∈ e₂)
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀
              rcases hu₀ with rfl | rfl | rfl <;> simp
            · have hu₁ := hsub (by simp [e₂] : u₁ ∈ e₂)
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁
              rcases hu₁ with rfl | rfl | rfl <;> simp
        have hLenEqPatch :
            ((emit t₁_0).filter (fun q => decide (f' ⊆ zhTetFinset q))).length =
            (P_std.filter (fun s => decide (e₂ ⊆ s))).length := by
          rw [hEmit3, List.filter_map, List.length_map]
          dsimp only [P_std]
          rw [List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr ?_
          intro τ _
          simp only [Function.comp_apply, decide_eq_decide]
          exact hSubFnTau τ
        have hPatchSpec₀ := hPatch.2.1 σ₀ hσ₀_in
        have hDisk : IsCombDisk2 N₂ P_std := hPatchSpec₀.2.1
        have hBdryP := hPatchSpec₀.2.2.2
        have he₂_P : e₂ ∈ surf2Edges N₂ P_std := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he₂_card, dTriFinset τ₀, List.mem_map_of_mem hτ₀_patch, he₂_sub_τ₀⟩
        have hMultP : (P_std.filter (fun s => decide (e₂ ⊆ s))).length = 1 ∨
            (P_std.filter (fun s => decide (e₂ ⊆ s))).length = 2 :=
          hDisk.2.2.2.1 e₂ he₂_P
        have hNotLen1P : (P_std.filter (fun s => decide (e₂ ⊆ s))).length ≠ 1 := by
          intro hlen1
          have he₂_bdry : e₂ ∈ surf2BdryEdges N₂ P_std :=
            Finset.mem_filter.mpr ⟨he₂_P, hlen1⟩
          obtain ⟨_, a, _, b, _, _, hue₂⟩ := (hBdryP e₂).mp he₂_bdry
          have hp₀_ab : p₀ ∈ zhSimplexCarrier C_ann.card {a, b} := hue₂ u₀ (by simp [e₂])
          have hp₁_ab : p₁ ∈ zhSimplexCarrier C_ann.card {a, b} := hue₂ u₁ (by simp [e₂])
          have hS_sub_ab : S ⊆ {a, b} := (hSuppIff {a, b}).mpr ⟨hp₀_ab, hp₁_ab⟩
          have hle := Finset.card_le_card hS_sub_ab
          have hle2 := Finset.card_le_two (a := a) (b := b)
          omega
        have hLen2 : ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2 := by
          rw [hFilter0, hLenEqPatch]
          rcases hMultP with h1 | h2
          · exact absurd h1 hNotLen1P
          · exact h2
        refine ⟨Or.inr hLen2, ?_, ?_⟩
        · intro t'₁ ht'₁ t'₂ ht'₂ hne' p q r hpqr_eq ⟨ho₁, ho₂⟩
          have hsub'₁ : f' ⊆ zhTetFinset t'₁ :=
            hpqr_eq ▸ (hStokes t'₁ (hCard4' t'₁ ht'₁)).2.1 p q r ho₁ |>.2.1
          have hsub'₂ : f' ⊆ zhTetFinset t'₂ :=
            hpqr_eq ▸ (hStokes t'₂ (hCard4' t'₂ ht'₂)).2.1 p q r ho₂ |>.2.1
          have hm₁ : t'₁ ∈ (emit t₁_0).filter (fun s => decide (f' ⊆ zhTetFinset s)) := by
            have hm : t'₁ ∈ (K₁.tets.flatMap emit).filter (fun s => decide (f' ⊆ zhTetFinset s)) :=
              List.mem_filter.mpr ⟨ht'₁, decide_eq_true hsub'₁⟩
            rwa [hFilter0] at hm
          have hm₂ : t'₂ ∈ (emit t₁_0).filter (fun s => decide (f' ⊆ zhTetFinset s)) := by
            have hm : t'₂ ∈ (K₁.tets.flatMap emit).filter (fun s => decide (f' ⊆ zhTetFinset s)) :=
              List.mem_filter.mpr ⟨ht'₂, decide_eq_true hsub'₂⟩
            rwa [hFilter0] at hm
          have h_tau_of : ∀ s ∈ (emit t₁_0).filter (fun s => decide (f' ⊆ zhTetFinset s)),
              ∃ τ ∈ tris₂, s = fn_τ τ ∧ e₂ ⊆ dTriFinset τ := by
            intro s hs
            obtain ⟨hs_emit, hs_dec⟩ := List.mem_filter.mp hs
            rw [hEmit3, List.mem_map] at hs_emit
            obtain ⟨τ, hτ_P, rfl⟩ := hs_emit
            exact ⟨τ, ((hMemPatch σ₀ τ).mp hτ_P).1, rfl,
              (hSubFnTau τ).mp (of_decide_eq_true hs_dec)⟩
          obtain ⟨τ₁, hτ₁_in, rfl, he₂_τ₁⟩ := h_tau_of t'₁ hm₁
          obtain ⟨τ₂, hτ₂_in, rfl, he₂_τ₂⟩ := h_tau_of t'₂ hm₂
          have hτ₁₂_ne : τ₁ ≠ τ₂ := fun heq => hne' (congrArg fn_τ heq)
          have hc4_₁ : (zhTetFinset (fn_τ τ₁)).card = 4 := hCard4' (fn_τ τ₁) ht'₁
          have hc4_₂ : (zhTetFinset (fn_τ τ₂)).card = 4 := hCard4' (fn_τ τ₂) ht'₂
          rcases hTriEdgeDir τ₁ u₀ u₁ hu_ne he₂_τ₁ with hd₁ | hd₁ <;>
            rcases hTriEdgeDir τ₂ u₀ u₁ hu_ne he₂_τ₂ with hd₂ | hd₂
          · exact hNoSharedDirEdge tris₂ hTriNodup₂ hDirNodup₂ τ₁ hτ₁_in τ₂ hτ₂_in hτ₁₂_ne
              (u₀, u₁) hd₁ hd₂
          · obtain ⟨hs₁_neg, hs₁_pos⟩ := hFnTauSide w posOri τ₁ u₀ u₁ hc4_₁ hu_ne hd₁
            obtain ⟨hs₂_pos, hs₂_neg⟩ := hFnTauSide w posOri τ₂ u₁ u₀ hc4_₂ hu_ne.symm hd₂
            change zhTetHasOrientedFace (fn_τ τ₁) _ _ _ = _ at hs₁_neg hs₁_pos
            change zhTetHasOrientedFace (fn_τ τ₂) _ _ _ = _ at hs₂_pos hs₂_neg
            rcases hOriRed (fn_τ τ₁) (fn_τ τ₂) p q r (emb_out w) (vMap u₀) (vMap u₁)
                hc4_₁ hc4_₂ hpqr_eq ho₁ ho₂ with ⟨hp_a, hp_b⟩ | ⟨hn_a, hn_b⟩
            · rw [hs₁_pos] at hp_a; rw [hs₂_pos] at hp_b
              rw [hp_b] at hp_a; cases hp_a
            · rw [hs₁_neg] at hn_a; rw [hs₂_neg] at hn_b
              rw [hn_a] at hn_b; cases hn_b
          · obtain ⟨hs₁_pos, hs₁_neg⟩ := hFnTauSide w posOri τ₁ u₁ u₀ hc4_₁ hu_ne.symm hd₁
            obtain ⟨hs₂_neg, hs₂_pos⟩ := hFnTauSide w posOri τ₂ u₀ u₁ hc4_₂ hu_ne hd₂
            change zhTetHasOrientedFace (fn_τ τ₁) _ _ _ = _ at hs₁_pos hs₁_neg
            change zhTetHasOrientedFace (fn_τ τ₂) _ _ _ = _ at hs₂_neg hs₂_pos
            rcases hOriRed (fn_τ τ₁) (fn_τ τ₂) p q r (emb_out w) (vMap u₀) (vMap u₁)
                hc4_₁ hc4_₂ hpqr_eq ho₁ ho₂ with ⟨hp_a, hp_b⟩ | ⟨hn_a, hn_b⟩
            · rw [hs₁_pos] at hp_a; rw [hs₂_pos] at hp_b
              rw [hp_a] at hp_b; cases hp_b
            · rw [hs₁_neg] at hn_a; rw [hs₂_neg] at hn_b
              rw [hn_b] at hn_a; cases hn_a
          · exact hNoSharedDirEdge tris₂ hTriNodup₂ hDirNodup₂ τ₁ hτ₁_in τ₂ hτ₂_in hτ₁₂_ne
              (u₁, u₀) hd₁ hd₂
        · intro hbdry'
          have hlen1 : ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 :=
            hbdry'.2
          omega
  
  have hStratum30 :
      ∀ (f' : Finset (Fin (fc1tpzNOut C_ann + N₂))),
        f'.card = 3 →
        f' ⊆ C'₂ →
        (∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
        ¬ ({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' ∧
        (((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
         ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ p q r : Fin (fc1tpzNOut C_ann + N₂),
          ({p, q, r} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true)) := by
    intro f' hf'_card hf'_C2 hex
    obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hf'_q⟩ := Finset.card_eq_three.mp hf'_card
    obtain ⟨u₀, rfl⟩ := (hMemC2_iff q₀).mp (hf'_C2 (hf'_q ▸ by simp))
    obtain ⟨u₁, rfl⟩ := (hMemC2_iff q₁).mp (hf'_C2 (hf'_q ▸ by simp))
    obtain ⟨u₂, rfl⟩ := (hMemC2_iff q₂).mp (hf'_C2 (hf'_q ▸ by simp))
    have hu01 : u₀ ≠ u₁ := fun h => hq01 (congrArg vMap h)
    have hu02 : u₀ ≠ u₂ := fun h => hq02 (congrArg vMap h)
    have hu12 : u₁ ≠ u₂ := fun h => hq12 (congrArg vMap h)
    have hu_card3 : ({u₀, u₁, u₂} : Finset (Fin N₂)).card = 3 :=
      (hCard3_iff u₀ u₁ u₂).mpr ⟨hu01, hu12, hu02⟩
    have hParent30 : ∀ t₁ ∈ K₁.tets, ∀ q ∈ emit t₁, f' ⊆ zhTetFinset q →
        ∃ (σ : CombTri C_ann.card) (w : {w : Fin K₁.n // w ∉ C_ann}) (τ : CombTri N₂),
          σ ∈ tris_ann ∧
          zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} ∧
          τ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
          dTriFinset τ = {u₀, u₁, u₂} := by
      intro t₁ ht₁ q hq_emit hq_sub
      have hc_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := (hEmitCases t₁ ht₁).1
      have hc_not_le1 : ¬ ((zhTetFinset t₁ ∩ C_ann).card ≤ 1) := by
        intro hle1
        exact hNoTwoVMapLe1 t₁ q u₀ u₁ ht₁ hle1 hq_emit hu01 (by
          intro x hx; apply hq_sub; rw [hf'_q]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
      have hc_not_2 : (zhTetFinset t₁ ∩ C_ann).card ≠ 2 := by
        intro hc2
        obtain ⟨a, b, x_a, x_b, _, _, _, hEmit2⟩ := (hEmitCases t₁ ht₁).2.2.1 hc2
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        rw [hEmit2, List.mem_map] at hq_emit
        obtain ⟨k, _, hq_eq⟩ := hq_emit
        have hu_sub2 : ({u₀, u₁, u₂} : Finset (Fin N₂)) ⊆
            {ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
             ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)} := by
          intro u hu
          have hv : vMap u ∈ zhTetFinset q := hq_sub (by
            rw [hf'_q]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl | rfl <;> simp)
          rw [← hq_eq] at hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with h | h | h | h
          · exact absurd h.symm (hEmbNeVMap _ u)
          · exact absurd h.symm (hEmbNeVMap _ u)
          · exact Or.inl (hVMapInj h)
          · exact Or.inr (hVMapInj h)
        have hle := Finset.card_le_card hu_sub2
        have hle2 := Finset.card_le_two
          (a := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))
          (b := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))
        omega
      have hc3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
      obtain ⟨σ, w, hσ_in, htet₁_eq, hEmit3⟩ := (hEmitCases t₁ ht₁).2.2.2 hc3
      rw [hEmit3, List.mem_map] at hq_emit
      obtain ⟨τ, hτ_patch, hq_eq⟩ := hq_emit
      have htet_q : zhTetFinset q = {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        rw [← hq_eq]
        exact (hFnTauBase w
          (zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)) τ).1
      have hu_sub_τ : ({u₀, u₁, u₂} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        intro u hu
        have hv : vMap u ∈ zhTetFinset q := hq_sub (by
          rw [hf'_q]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl <;> simp)
        rw [htet_q] at hv
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with h | h | h | h
        · exact absurd h.symm (hEmbNeVMap w u)
        · exact Or.inl (hVMapInj h)
        · exact Or.inr (Or.inl (hVMapInj h))
        · exact Or.inr (Or.inr (hVMapInj h))
      have hτ_le3 : (dTriFinset τ).card ≤ 3 := by
        dsimp [dTriFinset]
        calc ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)).card
          _ ≤ ({τ.2.1, τ.2.2} : Finset (Fin N₂)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({τ.2.2} : Finset (Fin N₂)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have hτ_eq : dTriFinset τ = {u₀, u₁, u₂} :=
        (Finset.eq_of_subset_of_card_le hu_sub_τ (by omega)).symm
      exact ⟨σ, w, τ, hσ_in, htet₁_eq, hτ_patch, hτ_eq⟩
    obtain ⟨t'₀, ht'₀_in, hf'_sub₀⟩ := hex
    obtain ⟨t₁_0, ht₁_0, ht'₀_emit⟩ := List.mem_flatMap.mp ht'₀_in
    obtain ⟨σ₀, _, τ₀, hσ₀_in, _, hτ₀_patch, hτ₀_eq⟩ := hParent30 t₁_0 ht₁_0 t'₀ ht'₀_emit hf'_sub₀
    have hτ₀_tris₂ : τ₀ ∈ tris₂ := ((hMemPatch σ₀ τ₀).mp hτ₀_patch).1
    have hf'_eq_τ₀ : f' = {vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2} := by
      ext q
      have hmem_τ := Finset.ext_iff.mp hτ₀_eq
      rw [hf'_q]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · have h := (hmem_τ u₀).mpr (by simp)
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
        · have h := (hmem_τ u₁).mpr (by simp)
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
        · have h := (hmem_τ u₂).mpr (by simp)
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · have h := (hmem_τ τ₀.1).mp (by simp [dTriFinset])
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
        · have h := (hmem_τ τ₀.2.1).mp (by simp [dTriFinset])
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
        · have h := (hmem_τ τ₀.2.2).mp (by simp [dTriFinset])
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> simp
    let f₁ : Finset (Fin K₁.n) := {vAnn σ₀.1, vAnn σ₀.2.1, vAnn σ₀.2.2}
    have hf₁_card : f₁.card = 3 := by
      obtain ⟨d12, d23, d31⟩ := hTriDist₁ σ₀ hσ₀_in
      exact (hCard3_iff (vAnn σ₀.1) (vAnn σ₀.2.1) (vAnn σ₀.2.2)).mpr
        ⟨fun h => d12 (hVAnnInj h), fun h => d23 (hVAnnInj h), fun h => d31.symm (hVAnnInj h)⟩
    have hTrans30 := hTransfer1to1 f₁ f'
      (vAnn σ₀.1) (vAnn σ₀.2.1) (vAnn σ₀.2.2)
      (vMap τ₀.1) (vMap τ₀.2.1) (vMap τ₀.2.2)
      rfl hf'_eq_τ₀ hf₁_card hf'_card ?_
    · refine ⟨?_, hTrans30.2.2.1 ⟨t'₀, ht'₀_in, hf'_sub₀⟩, hTrans30.2.2.2⟩
      intro hbdry'
      exact hNotBdry_ann σ₀ hσ₀_in (hTrans30.2.1.mp hbdry')
    · intro t₁ ht₁
      refine ⟨?_, ?_⟩
      · intro hnot_sub₁
        rw [List.filter_eq_nil_iff]
        intro q hq_in hq_dec
        obtain ⟨σ, w, τ, hσ_in, htet₁_eq, hτ_patch, hτ_eq⟩ :=
          hParent30 t₁ ht₁ q hq_in (of_decide_eq_true hq_dec)
        have hτ_tris₂ : τ ∈ tris₂ := ((hMemPatch σ τ).mp hτ_patch).1
        have hτ_eq_τ₀ : τ = τ₀ :=
          hNodupMapInj tris₂ dTriFinset hTriMapNodup₂ τ hτ_tris₂ τ₀ hτ₀_tris₂
            (hτ_eq.trans hτ₀_eq.symm)
        subst hτ_eq_τ₀
        have hσ_eq_σ₀ : σ = σ₀ :=
          (hPatch.1 τ hτ_tris₂).unique ⟨hσ_in, hτ_patch⟩ ⟨hσ₀_in, hτ₀_patch⟩
        subst hσ_eq_σ₀
        apply hnot_sub₁
        rw [htet₁_eq]
        intro v hv
        simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl <;> simp
      · intro hsub₁
        have hf₁_sub_inter : f₁ ⊆ zhTetFinset t₁ ∩ C_ann :=
          Finset.subset_inter hsub₁ (by
            intro v hv
            simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> exact hVAnnMem _)
        have hc_ge3 : 3 ≤ (zhTetFinset t₁ ∩ C_ann).card :=
          hf₁_card ▸ Finset.card_le_card hf₁_sub_inter
        have hc_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := (hEmitCases t₁ ht₁).1
        have hc3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
        obtain ⟨σ, w, hσ_in, htet₁_eq, hEmit3⟩ := (hEmitCases t₁ ht₁).2.2.2 hc3
        have hσ₀_sub_σ : dTriFinset σ₀ ⊆ dTriFinset σ := by
          intro i hi
          have hv : vAnn i ∈ zhTetFinset t₁ := hsub₁ (by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [f₁, Finset.mem_insert, Finset.mem_singleton]
            rcases hi with rfl | rfl | rfl <;> simp)
          rw [htet₁_eq] at hv
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with h | h | h | h
          · exfalso; apply w.2; rw [← h]; exact hVAnnMem i
          · exact Or.inl (hVAnnInj h)
          · exact Or.inr (Or.inl (hVAnnInj h))
          · exact Or.inr (Or.inr (hVAnnInj h))
        have hσ₀_card3 : (dTriFinset σ₀).card = 3 := by
          obtain ⟨d12, d23, d31⟩ := hTriDist₁ σ₀ hσ₀_in
          exact (hCard3_iff σ₀.1 σ₀.2.1 σ₀.2.2).mpr ⟨d12, d23, d31.symm⟩
        have hσ_le3 : (dTriFinset σ).card ≤ 3 := by
          dsimp [dTriFinset]
          calc ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C_ann.card)).card
            _ ≤ ({σ.2.1, σ.2.2} : Finset (Fin C_ann.card)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({σ.2.2} : Finset (Fin C_ann.card)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
        have hσ_eq_σ₀ : σ = σ₀ :=
          hNodupMapInj tris_ann dTriFinset hTriMapNodup₁ σ hσ_in σ₀ hσ₀_in
            ((Finset.eq_of_subset_of_card_le hσ₀_sub_σ (by omega)).symm)
        subst hσ_eq_σ₀
        let P_σ₀ := cut2epPatchTris σ tris₂ ι_surf
        let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
        let fn_τ : CombTri N₂ → _ := fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        change emit t₁ = P_σ₀.map fn_τ at hEmit3
        have hP_nd : P_σ₀.Nodup := hTriNodup₂.filter _
        have hSubIffEq : ∀ τ ∈ P_σ₀, decide (f' ⊆ zhTetFinset (fn_τ τ)) = true ↔ τ = τ₀ := by
          intro τ hτ_P
          have htet_fn := (hFnTauBase w posOri τ).1
          change zhTetFinset (fn_τ τ) = _ at htet_fn
          rw [decide_eq_true_eq, htet_fn, hf'_eq_τ₀]
          constructor
          · intro hsub_v
            have hτ₀_sub_τ : dTriFinset τ₀ ⊆ dTriFinset τ := by
              intro u hu
              have hv : vMap u ∈ ({emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset _) :=
                hsub_v (by
                  simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                  rcases hu with rfl | rfl | rfl <;> simp)
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with h | h | h | h
              · exact absurd h.symm (hEmbNeVMap w u)
              · exact Or.inl (hVMapInj h)
              · exact Or.inr (Or.inl (hVMapInj h))
              · exact Or.inr (Or.inr (hVMapInj h))
            have hτ₀_c3 : (dTriFinset τ₀).card = 3 := by rw [hτ₀_eq]; exact hu_card3
            have hτ_le3 : (dTriFinset τ).card ≤ 3 := by
              dsimp [dTriFinset]
              calc ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)).card
                _ ≤ ({τ.2.1, τ.2.2} : Finset (Fin N₂)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({τ.2.2} : Finset (Fin N₂)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
            exact hNodupMapInj tris₂ dTriFinset hTriMapNodup₂ τ (((hMemPatch σ τ).mp hτ_P).1)
              τ₀ hτ₀_tris₂ ((Finset.eq_of_subset_of_card_le hτ₀_sub_τ (by omega)).symm)
          · rintro rfl q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq with rfl | rfl | rfl <;> simp
        have hFilterSingleton :
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [fn_τ τ₀] := by
          rw [hEmit3, List.filter_map]
          have hfu := hFilterUnique P_σ₀ (fun τ => decide (f' ⊆ zhTetFinset (fn_τ τ)))
            τ₀ hP_nd hτ₀_patch hSubIffEq
          change (P_σ₀.filter (fun τ => decide (f' ⊆ zhTetFinset (fn_τ τ)))).map fn_τ = [fn_τ τ₀]
          rw [hfu]; rfl
        have ht'_in : fn_τ τ₀ ∈ K₁.tets.flatMap emit := by
          refine List.mem_flatMap.mpr ⟨t₁, ht₁, ?_⟩
          rw [hEmit3]; exact List.mem_map_of_mem hτ₀_patch
        have hc4' : (zhTetFinset (fn_τ τ₀)).card = 4 := hCard4' (fn_τ τ₀) ht'_in
        have hc4₁ : (zhTetFinset t₁).card = 4 := hCard4₁ t₁ ht₁
        have hpos_eq :
            zhTetHasOrientedFace (fn_τ τ₀) (vMap τ₀.1) (vMap τ₀.2.1) (vMap τ₀.2.2) = posOri :=
          (hFnTauBase w posOri τ₀).2 hc4'
        have hsub_t' : f' ⊆ zhTetFinset (fn_τ τ₀) := by
          rw [(hFnTauBase w posOri τ₀).1, hf'_eq_τ₀]
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> simp
        refine ⟨fn_τ τ₀, hFilterSingleton, hpos_eq, ?_⟩
        rw [hOriFlip4 (fn_τ τ₀) (vMap τ₀.1) (vMap τ₀.2.1) (vMap τ₀.2.2)
              hc4' (hf'_eq_τ₀ ▸ hf'_card) (hf'_eq_τ₀ ▸ hsub_t'),
            hOriFlip4 t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2) hc4₁ hf₁_card hsub₁,
            hpos_eq]
  
  have hMaster :
      ∀ (f' : Finset (Fin (fc1tpzNOut C_ann + N₂))),
        f'.card = 3 →
        (∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t') →
        (((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 ∨
         ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 2) ∧
        (∀ t'₁ ∈ K₁.tets.flatMap emit, ∀ t'₂ ∈ K₁.tets.flatMap emit, t'₁ ≠ t'₂ →
          ∀ a b c : Fin (fc1tpzNOut C_ann + N₂),
          ({a, b, c} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' →
          ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) ∧
        (({ n := fc1tpzNOut C_ann + N₂, tets := K₁.tets.flatMap emit } : ZHCombMan3).isBdryFace f' →
          (∃ (f₁ : Finset (Fin K₁.n)) (hf_disj : ∀ v ∈ f₁, v ∉ C_ann),
            K₁.isBdryFace f₁ ∧
            f' = f₁.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)) ∨
          (∃ (w₀ w₁ : Fin K₁.n) (hw₀ : w₀ ∉ C_ann) (hw₁ : w₁ ∉ C_ann)
             (a : Fin C_ann.card) (u : Fin N₂),
            w₀ ≠ w₁ ∧
            K₁.isBdryFace {w₀, w₁, vAnn a} ∧
            ι_surf (Pi.single u 1) = Pi.single a 1 ∧
            f' = {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u}) ∨
          (∃ (w : Fin K₁.n) (hw : w ∉ C_ann) (a b : Fin C_ann.card)
             (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
            a < b ∧
            K₁.isBdryFace {w, vAnn a, vAnn b} ∧
            let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            f' = {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)})) := by
    intro f' hf'_card hex
    have hpart_sum : (f' \ C'₂).card + (f' ∩ C'₂).card = 3 :=
      (Finset.card_sdiff_add_card_inter f' C'₂).trans hf'_card
    have hm_le3 : (f' ∩ C'₂).card ≤ 3 := by omega
    rcases (by omega : (f' ∩ C'₂).card = 0 ∨ (f' ∩ C'₂).card = 1 ∨
        (f' ∩ C'₂).card = 2 ∨ (f' ∩ C'₂).card = 3) with hm0 | hm1 | hm2 | hm3
    · have hsd_card : (f' \ C'₂).card = 3 := by omega
      obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hsd_eq⟩ := Finset.card_eq_three.mp hsd_card
      have hinter_emp : f' ∩ C'₂ = ∅ := Finset.card_eq_zero.mp hm0
      have hf'_eq_sd : f' = {q₀, q₁, q₂} := by
        rw [← Finset.sdiff_union_inter f' C'₂, hsd_eq, hinter_emp, Finset.union_empty]
      have hq₀_not : q₀ ∉ C'₂ := (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      have hq₁_not : q₁ ∉ C'₂ := (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      have hq₂_not : q₂ ∉ C'₂ := (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      obtain ⟨w₀, rfl⟩ := (hNotMemC2_iff q₀).mp hq₀_not
      obtain ⟨w₁, rfl⟩ := (hNotMemC2_iff q₁).mp hq₁_not
      obtain ⟨w₂, rfl⟩ := (hNotMemC2_iff q₂).mp hq₂_not
      have hw01 : w₀ ≠ w₁ := fun h => hq01 (congrArg emb_out h)
      have hw12 : w₁ ≠ w₂ := fun h => hq12 (congrArg emb_out h)
      have hw02 : w₀ ≠ w₂ := fun h => hq02 (congrArg emb_out h)
      have hB0 := hStratumB0 w₀ w₁ w₂ hw01 hw12 hw02
      dsimp only at hB0
      rw [← hf'_eq_sd] at hB0
      refine ⟨hB0.2.1 hex, hB0.2.2, fun hbdry' => Or.inl ?_⟩
      let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, w₂.1}
      have hf_disj : ∀ v ∈ f₁, v ∉ C_ann := by
        intro v hv
        simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact w₀.2
        · exact w₁.2
        · exact w₂.2
      refine ⟨f₁, hf_disj, hB0.1.mp hbdry', ?_⟩
      rw [hf'_eq_sd]
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (rfl | rfl | rfl)
        · refine ⟨w₀.1, by simp [f₁], ?_⟩; congr 1
        · refine ⟨w₁.1, by simp [f₁], ?_⟩; congr 1
        · refine ⟨w₂.1, by simp [f₁], ?_⟩; congr 1
      · rintro ⟨v, hv, rfl⟩
        simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · left; congr 1
        · right; left; congr 1
        · right; right; congr 1
    · have hsd_card : (f' \ C'₂).card = 2 := by omega
      obtain ⟨q₀, q₁, hq01, hsd_eq⟩ := Finset.card_eq_two.mp hsd_card
      obtain ⟨q₂, hinter_eq⟩ := Finset.card_eq_one.mp hm1
      have hf'_eq : f' = {q₀, q₁, q₂} := by
        rw [← Finset.sdiff_union_inter f' C'₂, hsd_eq, hinter_eq]
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      obtain ⟨w₀, rfl⟩ := (hNotMemC2_iff q₀).mp (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      obtain ⟨w₁, rfl⟩ := (hNotMemC2_iff q₁).mp (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      obtain ⟨u, rfl⟩ := (hMemC2_iff q₂).mp (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
      have hw01 : w₀ ≠ w₁ := fun h => hq01 (congrArg emb_out h)
      by_cases hcorner : ∃ a : Fin C_ann.card, ι_surf (Pi.single u 1) = Pi.single a 1
      · obtain ⟨a, ha⟩ := hcorner
        have hB1 := hStratumB1 w₀ w₁ a u hw01 ha
        dsimp only at hB1
        rw [← hf'_eq] at hB1
        refine ⟨hB1.2.1 hex, hB1.2.2, fun hbdry' => Or.inr (Or.inl ?_)⟩
        refine ⟨w₀.1, w₁.1, w₀.2, w₁.2, a, u, fun h => hw01 (Subtype.ext h),
          hB1.1.mp hbdry', ha, ?_⟩
        exact hf'_eq
      · have hcorner' : ∀ a : Fin C_ann.card, ι_surf (Pi.single u 1) ≠ Pi.single a 1 :=
          fun a ha => hcorner ⟨a, ha⟩
        have h1b := hStratum1b w₀ w₁ u hw01 hcorner' (hf'_eq ▸ hex)
        rw [← hf'_eq] at h1b
        refine ⟨Or.inr h1b.1, h1b.2, fun hbdry' => ?_⟩
        have hlen1 : ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 :=
          hbdry'.2
        rw [h1b.1] at hlen1
        cases hlen1
    · have hsd_card : (f' \ C'₂).card = 1 := by omega
      obtain ⟨q₀, hsd_eq⟩ := Finset.card_eq_one.mp hsd_card
      obtain ⟨q₁, q₂, hq12, hinter_eq⟩ := Finset.card_eq_two.mp hm2
      have hf'_eq : f' = {q₀, q₁, q₂} := by
        rw [← Finset.sdiff_union_inter f' C'₂, hsd_eq, hinter_eq]
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨w, rfl⟩ := (hNotMemC2_iff q₀).mp (Finset.mem_sdiff.mp (by rw [hsd_eq]; simp)).2
      obtain ⟨u₀, rfl⟩ := (hMemC2_iff q₁).mp (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
      obtain ⟨u₁, rfl⟩ := (hMemC2_iff q₂).mp (Finset.mem_inter.mp (by rw [hinter_eq]; simp)).2
      have hu01 : u₀ ≠ u₁ := fun h => hq12 (congrArg vMap h)
      have h21 := hStratum21 w u₀ u₁ hu01 (hf'_eq ▸ hex)
      dsimp only at h21
      rw [← hf'_eq] at h21
      exact ⟨h21.1, h21.2.1, fun hbdry' => Or.inr (Or.inr (h21.2.2 hbdry'))⟩
    · have hsd_zero : (f' \ C'₂).card = 0 := by omega
      have hf'_C2 : f' ⊆ C'₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsd_zero)
      obtain ⟨hnot_bdry, hmult30, hori30⟩ := hStratum30 f' hf'_card hf'_C2 hex
      exact ⟨hmult30, hori30, fun hbdry' => absurd hbdry' hnot_bdry⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f' hf'_card hex
    exact (hMaster f' hf'_card hex).1
  · intro t'₁ ht'₁ t'₂ ht'₂ hne' a b c ⟨ho₁, ho₂⟩
    obtain ⟨hcard3, hsub₁, _⟩ := (hStokes t'₁ (hCard4' t'₁ ht'₁)).2.1 a b c ho₁
    exact (hMaster {a, b, c} hcard3 ⟨t'₁, ht'₁, hsub₁⟩).2.1
      t'₁ ht'₁ t'₂ ht'₂ hne' a b c rfl ⟨ho₁, ho₂⟩
  · intro f'
    constructor
    · intro hbdry'
      have hf'_card : f'.card = 3 := hbdry'.1
      have hlen1 : ((K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q))).length = 1 :=
        hbdry'.2
      have hex : ∃ t' ∈ K₁.tets.flatMap emit, f' ⊆ zhTetFinset t' := by
        cases hL : (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) with
        | nil => rw [hL] at hlen1; cases hlen1
        | cons t' _ =>
          have hm : t' ∈ (K₁.tets.flatMap emit).filter (fun q => decide (f' ⊆ zhTetFinset q)) :=
            hL ▸ List.mem_cons_self
          obtain ⟨ht', hdec⟩ := List.mem_filter.mp hm
          exact ⟨t', ht', of_decide_eq_true hdec⟩
      exact (hMaster f' hf'_card hex).2.2 hbdry'
    · rintro (⟨f₁, hf_disj, hbdry₁, rfl⟩ |
              ⟨w₀, w₁, hw₀, hw₁, a, u, hw_ne, hbdry₁, hu_corner, rfl⟩ |
              ⟨w, hw, a, b, k, hk, hab, hbdry₁, rfl⟩)
      · obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hf₁_eq⟩ := Finset.card_eq_three.mp hbdry₁.1
        let w₀ : {v : Fin K₁.n // v ∉ C_ann} := ⟨v₀, hf_disj v₀ (hf₁_eq ▸ by simp)⟩
        let w₁ : {v : Fin K₁.n // v ∉ C_ann} := ⟨v₁, hf_disj v₁ (hf₁_eq ▸ by simp)⟩
        let w₂ : {v : Fin K₁.n // v ∉ C_ann} := ⟨v₂, hf_disj v₂ (hf₁_eq ▸ by simp)⟩
        have hw01 : w₀ ≠ w₁ := fun h => hv01 (congrArg Subtype.val h)
        have hw12 : w₁ ≠ w₂ := fun h => hv12 (congrArg Subtype.val h)
        have hw02 : w₀ ≠ w₂ := fun h => hv02 (congrArg Subtype.val h)
        have himg_eq :
            f₁.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩) =
            {emb_out w₀, emb_out w₁, emb_out w₂} := by
          ext q
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨v, hv, rfl⟩
            have hv' : v ∈ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := hf₁_eq ▸ hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl | rfl
            · left; congr 1
            · right; left; congr 1
            · right; right; congr 1
          · rintro (rfl | rfl | rfl)
            · exact ⟨v₀, hf₁_eq ▸ by simp, rfl⟩
            · exact ⟨v₁, hf₁_eq ▸ by simp, rfl⟩
            · exact ⟨v₂, hf₁_eq ▸ by simp, rfl⟩
        rw [himg_eq]
        exact (hStratumB0 w₀ w₁ w₂ hw01 hw12 hw02).1.mpr (hf₁_eq ▸ hbdry₁)
      · exact (hStratumB1 ⟨w₀, hw₀⟩ ⟨w₁, hw₁⟩ a u
          (fun h => hw_ne (congrArg Subtype.val h)) hu_corner).1.mpr hbdry₁
      · have hlen1 := hbdry₁.2
        have hex₁ : ∃ t₁ ∈ K₁.tets, ({w, vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          cases hL : K₁.tets.filter (fun t₁ => decide (({w, vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)) with
          | nil => rw [hL] at hlen1; cases hlen1
          | cons t₁ _ =>
            have hm : t₁ ∈ K₁.tets.filter (fun t₁ => decide (({w, vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)) :=
              hL ▸ List.mem_cons_self
            obtain ⟨ht₁, hdec⟩ := List.mem_filter.mp hm
            exact ⟨t₁, ht₁, of_decide_eq_true hdec⟩
        obtain ⟨t₁, ht₁, hsub₁⟩ := hex₁
        have hDir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
          refine hEdgeDir₁ a b (ne_of_lt hab) ⟨t₁, ht₁, ?_⟩
          intro v hv; apply hsub₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl <;> simp [vAnn]
        exact (hStratumB2 ⟨w, hw⟩ a b hab hDir k hk).1.mpr hbdry₁


theorem cut2epzb_bdry_carrier_image_and_bdry_verts_iff : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBEmitAndTetSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBBdryFaceIffSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let π := fc1tpzPi C_ann N₂ ι_surf
       let vMap := fc1tpzVMap C_ann N₂
       let emb_out := fc1tpzEmbOut C_ann N₂
       π '' K'.bdryCarrier = K₁.bdryCarrier ∧
       (∀ x : {w : Fin K₁.n // w ∉ C_ann},
         (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ emb_out x ∈ f') ↔
           (∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ x.1 ∈ f₁)) ∧
       (∀ u : Fin N₂,
         (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ vMap u ∈ f') ↔
           (u ∈ cyc₂_m ∨ u ∈ cyc₂_p))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hEmit hBdryIff
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let F_ann : List (Finset (Fin K₁.n)) :=
    (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  let F₁_std : List (Finset (Fin C_ann.card)) := tris_ann.map dTriFinset
  let F₂_std : List (Finset (Fin N₂)) := tris₂.map dTriFinset

  
  rcases hPrep with ⟨hSlice, _, _, hC_sub_X₀, hOriAnn₁, hF_ann_iff, _, _,
    hIntAnnNotBdry, _, _, _, _, _, _, hSurfTrisProps, _, hStarDisj, _, _, _⟩
  have hSurfNotBdry : ∀ f ∈ fc1SurfTris K₁ X₀_1, ¬ K₁.isBdryFace f :=
    fun f hf => (hSurfTrisProps f hf).1
  have hEdgeBdryX₀ : ∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀_1 →
      ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e ⊆ f_b) ↔
        e ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀_1)) := by
    rcases hSlice with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h36, _, _, _⟩
    exact h36
  have hOriAnn₂ : IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p := hRef.1
  have hCornerUnique : ∀ v : Fin C_ann.card, ∃! u : Fin N₂,
      ι_surf (Pi.single u 1) = Pi.single v 1 := hRef.2.2.2.1
  have hEdgeToDir : ∀ a b : Fin C_ann.card, a ≠ b →
      (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) :=
    hEmit.2.2.2.2.2.1
  have hChSpec := hEmit.2.2.2.2.2.2.1
  have hPatchPart := hPatch.1
  have hPatchChain := hPatch.2.2.1
  have hPatchCycM := hPatch.2.2.2.1
  have hPatchCycP := hPatch.2.2.2.2

  
  have hGetElemEq : ∀ {α : Type} (L : List α) (i j : ℕ)
      (hi : i < L.length) (hj : j < L.length), i = j → L[i]'hi = L[j]'hj := by
    intro α L i j hi hj hij
    subst hij
    rfl
  have hGetElemOfListEq : ∀ {α : Type} {L₁ L₂ : List α} (h : L₁ = L₂) (i : ℕ)
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    intro α L₁ L₂ h i h₁ h₂
    subst h
    rfl
  have hLenOneMem : ∀ {α : Type} {L : List α},
      L.length = 1 → ∃ x₀ ∈ L, ∀ x ∈ L, x = x₀ := by
    intro α L hlen
    match L with
    | [] => cases hlen
    | [x₀] => exact ⟨x₀, List.mem_singleton_self x₀, fun x hx => List.mem_singleton.mp hx⟩
    | _ :: _ :: _ =>
      simp only [List.length_cons] at hlen
      omega
  have hLenOneOfNodup : ∀ {α : Type} {L : List α} {x₀ : α},
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x = x₀) → L.length = 1 := by
    intro α L x₀ hnd hx₀ hall
    match L with
    | [] => cases hx₀
    | [_] => rfl
    | y₁ :: y₂ :: ys =>
      have hy₁ : y₁ = x₀ := hall y₁ List.mem_cons_self
      have hy₂ : y₂ = x₀ := hall y₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.nodup_cons] at hnd
      exact absurd (hy₁.trans hy₂.symm ▸ List.mem_cons_self) hnd.1
  have hInjOnOfNodupMap : ∀ {α β : Type} {L : List α} {g : α → β},
      (L.map g).Nodup → ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y := by
    intro α β L g
    induction L with
    | nil =>
      intro _ x hx
      cases hx
    | cons a as ih =>
      intro hnd x hx y hy hgy
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exfalso; exact hnd.1 (hgy ▸ List.mem_map_of_mem hy')
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exfalso; exact hnd.1 (hgy.symm ▸ List.mem_map_of_mem hx')
        · exact ih hnd.2 x hx' y hy' hgy
  have hFilterSubsetEq : ∀ {α : Type} (L : List α) (p q : α → Bool),
      (∀ x ∈ L, p x = true → q x = true) → L.filter p = (L.filter q).filter p := by
    intro α L p q
    induction L with
    | nil =>
      intro _
      rfl
    | cons a as ih =>
      intro h
      have ih' := ih (fun x hx hp => h x (List.mem_cons_of_mem a hx) hp)
      by_cases hp : p a = true
      · have hq : q a = true := h a List.mem_cons_self hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, ih']
      · by_cases hq : q a = true <;>
          simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, ih']
  have hSumTriple : ∀ {α M : Type} [DecidableEq α] [AddCommMonoid M] {x₀ x₁ x₂ : α} (g : α → M),
      x₀ ≠ x₁ → x₁ ≠ x₂ → x₀ ≠ x₂ →
      (∑ v ∈ ({x₀, x₁, x₂} : Finset α), g v) = g x₀ + g x₁ + g x₂ := by
    intro α M _ _ x₀ x₁ x₂ g h01 h12 h02
    have hx₀_not : x₀ ∉ ({x₁, x₂} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02⟩
    rw [Finset.sum_insert hx₀_not, Finset.sum_pair h12, add_assoc]
  have hBdryFaceTet : ∀ {f₁ : Finset (Fin K₁.n)}, K₁.isBdryFace f₁ →
      ∃ t₁ ∈ K₁.tets, f₁ ⊆ zhTetFinset t₁ := by
    intro f₁ hf₁
    have hlen : (K₁.tets.filter (fun t => decide (f₁ ⊆ zhTetFinset t))).length = 1 := hf₁.2
    obtain ⟨t₁, ht₁, _⟩ := hLenOneMem hlen
    rw [List.mem_filter, decide_eq_true_eq] at ht₁
    exact ⟨t₁, ht₁.1, ht₁.2⟩
  have hNotBdrySubCann : ∀ {f₁ : Finset (Fin K₁.n)}, K₁.isBdryFace f₁ → ¬ (f₁ ⊆ C_ann) := by
    intro f₁ hf₁ hsub
    obtain ⟨t₁, ht₁, hft₁⟩ := hBdryFaceTet hf₁
    have hf_in_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 := by
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
      exact ⟨⟨Set.Subset.trans hsub hC_sub_X₀, hf₁.1⟩, t₁, ht₁, hft₁⟩
    exact hSurfNotBdry f₁ hf_in_surf hf₁

  
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_inj : Function.Injective vAnn :=
    fun _ _ hij => C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      emb_out x ≠ vMap u := by
    intro x u heq
    have hlt : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have hge : fc1tpzNOut C_ann ≤ (vMap u).val := by
      dsimp only [vMap, fc1tpzVMap]
      rw [Fin.val_natAdd]
      omega
    rw [heq] at hlt
    omega
  have hSumPiSingle : ∀ {m : ℕ} (q : Fin m),
      (∑ i : Fin m, (Pi.single q (1 : ℝ) : Fin m → ℝ) i) = 1 := by
    intro m q
    rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same]
    · intro i _ hne
      rw [Pi.single_eq_of_ne hne]
    · intro h_abs
      exact absurd (Finset.mem_univ q) h_abs
  have hSingleInSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {q : Fin m},
      q ∈ s → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s q hq
    refine ⟨fun i => ?_, hSumPiSingle q, fun i hi => ?_⟩
    · by_cases h : i = q
      · subst h; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne h]
    · have hne : i ≠ q := fun h => hi (h ▸ hq)
      exact Pi.single_eq_of_ne hne _
  have hConv3InSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {q₀ q₁ q₂ : Fin m} {a₀ a₁ a₂ : ℝ},
      q₀ ∈ s → q₁ ∈ s → q₂ ∈ s →
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • Pi.single q₀ (1 : ℝ) + a₁ • Pi.single q₁ (1 : ℝ) + a₂ • Pi.single q₂ (1 : ℝ) ∈
        zhSimplexCarrier m s := by
    intro m s q₀ q₁ q₂ a₀ a₁ a₂ hq₀ hq₁ hq₂ ha₀ ha₁ ha₂ hsum
    have hs₀ := hSingleInSimp hq₀
    have hs₁ := hSingleInSimp hq₁
    have hs₂ := hSingleInSimp hq₂
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg ha₀ (hs₀.1 i)) (mul_nonneg ha₁ (hs₁.1 i)))
        (mul_nonneg ha₂ (hs₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hSumPiSingle q₀, hSumPiSingle q₁, hSumPiSingle q₂]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs₀.2.2 i hi, hs₁.2.2 i hi, hs₂.2.2 i hi]
      ring
  have hSimpExpand : ∀ {m : ℕ} {s : Finset (Fin m)} {z : Fin m → ℝ},
      z ∈ zhSimplexCarrier m s → z = ∑ q ∈ s, z q • Pi.single q (1 : ℝ) := by
    intro m s z hz
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_one]
      · intro q _ hqi
        rw [Pi.single_eq_of_ne (Ne.symm hqi), mul_zero]
      · intro h_abs
        exact absurd hi h_abs
    · rw [hz.2.2 i hi, Finset.sum_eq_zero]
      intro q hq
      have hne : i ≠ q := fun h => hi (h ▸ hq)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hSimpSumSub : ∀ {m : ℕ} {s : Finset (Fin m)} {z : Fin m → ℝ},
      z ∈ zhSimplexCarrier m s → (∑ q ∈ s, z q) = 1 := by
    intro m s z hz
    rw [Finset.sum_subset (Finset.subset_univ s) (fun q _ hq => hz.2.2 q hq)]
    exact hz.2.1
  have hSimpFwdFace : ∀ {m₁ m₂ : ℕ} (L : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ))
      (s₁ : Finset (Fin m₁)) (s₂ : Finset (Fin m₂)),
      (∀ q ∈ s₁, L (Pi.single q (1 : ℝ)) ∈ zhSimplexCarrier m₂ s₂) →
      ∀ z ∈ zhSimplexCarrier m₁ s₁, L z ∈ zhSimplexCarrier m₂ s₂ := by
    intro m₁ m₂ L s₁ s₂ hVerts z hz
    have hLz : L z = ∑ q ∈ s₁, z q • L (Pi.single q (1 : ℝ)) := by
      conv_lhs => rw [hSimpExpand hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul]
    rw [hLz]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun q hq => mul_nonneg (hz.1 q) ((hVerts q hq).1 i)
    · have h1 : (∑ i : Fin m₂, (∑ q ∈ s₁, z q • L (Pi.single q (1 : ℝ))) i) =
          ∑ i : Fin m₂, ∑ q ∈ s₁, z q * L (Pi.single q (1 : ℝ)) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ q ∈ s₁,
          (∑ i : Fin m₂, z q * L (Pi.single q (1 : ℝ)) i) = z q := by
        intro q hq
        rw [← Finset.mul_sum, (hVerts q hq).2.1, mul_one]
      rw [Finset.sum_congr rfl h2]
      exact hSimpSumSub hz
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [(hVerts q hq).2.2 i hi, mul_zero]

  have hPi_emb : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      π (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ) := by
    intro x
    dsimp only [π, fc1tpzPi, emb_out, fc1tpzEmbOut]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
  have hPi_vMap : ∀ u : Fin N₂,
      π (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u (1 : ℝ))) := by
    intro u
    dsimp only [π, fc1tpzPi, vMap, fc1tpzVMap]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_right]
  have hEmbedSub_single : ∀ i : Fin C_ann.card,
      fc1tEmbedSub C_ann (Pi.single i (1 : ℝ)) = Pi.single (vAnn i) (1 : ℝ) := by
    intro i
    change (∑ j : Fin C_ann.card, (Pi.single i (1 : ℝ) : Fin C_ann.card → ℝ) j •
      Pi.single (vAnn j) (1 : ℝ)) = Pi.single (vAnn i) (1 : ℝ)
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_smul]
    · intro h_abs
      exact absurd (Finset.mem_univ i) h_abs
  have hEmbedSub_out : ∀ (p : Fin C_ann.card → ℝ) (w : Fin K₁.n),
      w ∉ C_ann → fc1tEmbedSub C_ann p w = 0 := by
    intro p w hw
    change (∑ j : Fin C_ann.card, p j • Pi.single (vAnn j) (1 : ℝ)) w = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : w ≠ vAnn j := fun h => hw (h ▸ hvAnn_mem j)
    rw [Pi.single_eq_of_ne hne, mul_zero]
  have hPi_coord_out : ∀ (z : Fin (fc1tpzNOut C_ann + N₂) → ℝ) (x : {w : Fin K₁.n // w ∉ C_ann}),
      (π z) x.1 = z (emb_out x) := by
    intro z x
    dsimp only [π, fc1tpzPi]
    rw [Fintype.linearCombination_apply]
    simp only [Finset.sum_apply]
    rw [Fin.sum_univ_add]
    have hRight : (∑ u : Fin N₂, (z (Fin.natAdd (fc1tpzNOut C_ann) u) •
        fc1tpzVertVec C_ann N₂ ι_surf (Fin.natAdd (fc1tpzNOut C_ann) u)) x.1) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      dsimp only [fc1tpzVertVec, Pi.smul_apply, smul_eq_mul]
      rw [Fin.addCases_right, hEmbedSub_out _ x.1 x.2, mul_zero]
    rw [hRight, add_zero]
    dsimp only [fc1tpzVertVec, fc1tpzNOut, Pi.smul_apply, smul_eq_mul]
    let j₀ : Fin (fc1tpzOutFinset C_ann).card :=
      (fc1tpzOutFinset C_ann).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
    rw [Finset.sum_eq_single j₀]
    · dsimp only [j₀]
      rw [Fin.addCases_left, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one]
      rfl
    · intro j _ hjj₀
      have hne : x.1 ≠ ((fc1tpzOutFinset C_ann).equivFin.symm j).1 := by
        intro heq
        apply hjj₀
        have hsub : ((fc1tpzOutFinset C_ann).equivFin.symm j) =
            ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ :=
          Subtype.ext heq.symm
        dsimp only [j₀]
        rw [← hsub, Equiv.apply_symm_apply]
      rw [Fin.addCases_left, Pi.single_eq_of_ne hne, mul_zero]
    · intro h_abs
      exact absurd (Finset.mem_univ j₀) h_abs

  
  have hBdryCarr : π '' K'.bdryCarrier = K₁.bdryCarrier := by
    apply Set.Subset.antisymm
    · 
      rintro _ ⟨z, ⟨f', hf', hz⟩, rfl⟩
      rcases (hBdryIff f').mp hf' with hB0 | hB1 | hB2
      · rcases hB0 with ⟨f₁, hf_disj, hf₁, rfl⟩
        refine ⟨f₁, hf₁, hSimpFwdFace π _ f₁ ?_ z hz⟩
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
        change π (Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ)) ∈ zhSimplexCarrier K₁.n f₁
        rw [hPi_emb]
        exact hSingleInSimp v.2
      · rcases hB1 with ⟨w₀, w₁, hw₀, hw₁, a, u, _, hf₁, hu_a, rfl⟩
        let f₁ : Finset (Fin K₁.n) := {w₀, w₁, vAnn a}
        refine ⟨f₁, hf₁, hSimpFwdFace π _ f₁ ?_ z hz⟩
        intro q hq
        change q ∈ ({emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u} :
          Finset (Fin (fc1tpzNOut C_ann + N₂))) at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hPi_emb]
          exact hSingleInSimp (by simp [f₁])
        · rw [hPi_emb]
          exact hSingleInSimp (by simp [f₁])
        · rw [hPi_vMap, hu_a, hEmbedSub_single]
          exact hSingleInSimp (by simp [f₁])
      · rcases hB2 with ⟨w, hw, a, b, k, hk, hab, hf₁, rfl⟩
        let f₁ : Finset (Fin K₁.n) := {w, vAnn a, vAnn b}
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        obtain ⟨t₁, ht₁, hft₁⟩ := hBdryFaceTet hf₁
        have hab_sub_t₁ : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          intro v hv
          apply hft₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have h_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
          hEdgeToDir a b (ne_of_lt hab) ⟨t₁, ht₁, hab_sub_t₁⟩
        have hch_mem := (hChSpec a b h_dir).2.2.2.2.2.1
        have hEmbed_ab : ∀ q ∈ ({a, b} : Finset (Fin C_ann.card)),
            fc1tEmbedSub C_ann (Pi.single q (1 : ℝ)) ∈ zhSimplexCarrier K₁.n f₁ := by
          intro q hq
          rw [hEmbedSub_single]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hSingleInSimp (by simp [f₁])
          · exact hSingleInSimp (by simp [f₁])
        refine ⟨f₁, hf₁, hSimpFwdFace π _ f₁ ?_ z hz⟩
        intro q hq
        change q ∈ ({emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)} :
          Finset (Fin (fc1tpzNOut C_ann + N₂))) at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hPi_emb]
          exact hSingleInSimp (by simp [f₁])
        · rw [hPi_vMap]
          exact hSimpFwdFace (fc1tEmbedSub C_ann) {a, b} f₁ hEmbed_ab _
            ((hch_mem _).mpr (List.getElem_mem _))
        · rw [hPi_vMap]
          exact hSimpFwdFace (fc1tEmbedSub C_ann) {a, b} f₁ hEmbed_ab _
            ((hch_mem _).mpr (List.getElem_mem _))
    · 
      rintro y ⟨f₁, hf₁, hy⟩
      have hcard_f₁ : f₁.card = 3 := hf₁.1
      have hcard_split : (f₁ \ C_ann).card + (f₁ ∩ C_ann).card = 3 := by
        rw [Finset.card_sdiff_add_card_inter, hcard_f₁]
      have h_union : (f₁ \ C_ann) ∪ (f₁ ∩ C_ann) = f₁ := by
        ext x
        by_cases hx : x ∈ C_ann <;> simp [hx]
      have hc_le : (f₁ ∩ C_ann).card ≤ 3 := by omega
      have hc_cases : (f₁ ∩ C_ann).card = 0 ∨ (f₁ ∩ C_ann).card = 1 ∨
          (f₁ ∩ C_ann).card = 2 ∨ (f₁ ∩ C_ann).card = 3 := by omega
      rcases hc_cases with hc0 | hc1 | hc2 | hc3
      · 
        have hf_inter_empty : f₁ ∩ C_ann = ∅ := Finset.card_eq_zero.mp hc0
        have hf_disj : ∀ v ∈ f₁, v ∉ C_ann := by
          intro v hv hvC
          have hmem : v ∈ f₁ ∩ C_ann := Finset.mem_inter.mpr ⟨hv, hvC⟩
          rw [hf_inter_empty] at hmem
          exact Finset.notMem_empty v hmem
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
          f₁.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)
        have hf'_bdry : K'.isBdryFace f' :=
          (hBdryIff f').mpr (Or.inl ⟨f₁, hf_disj, hf₁, rfl⟩)
        let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
          ∑ v ∈ f₁.attach, y v.1 • Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ)
        have hz_simp : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) f' := by
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · dsimp only [z]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_nonneg fun v _ => mul_nonneg (hy.1 v.1) ?_
            by_cases h : i = emb_out ⟨v.1, hf_disj v.1 v.2⟩
            · rw [h, Pi.single_eq_same]; norm_num
            · rw [Pi.single_eq_of_ne h]
          · have h1 : (∑ i : Fin (fc1tpzNOut C_ann + N₂), z i) =
                ∑ i : Fin (fc1tpzNOut C_ann + N₂), ∑ v ∈ f₁.attach,
                  y v.1 * (Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ) :
                    Fin (fc1tpzNOut C_ann + N₂) → ℝ) i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [h1, Finset.sum_comm]
            have h2 : ∀ v ∈ f₁.attach,
                (∑ i : Fin (fc1tpzNOut C_ann + N₂),
                  y v.1 * (Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ) :
                    Fin (fc1tpzNOut C_ann + N₂) → ℝ) i) =
                y v.1 := by
              intro v _
              rw [← Finset.mul_sum, hSumPiSingle, mul_one]
            rw [Finset.sum_congr rfl h2, Finset.sum_attach f₁ y]
            exact hSimpSumSub hy
          · dsimp only [z]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : i ≠ emb_out ⟨v.1, hf_disj v.1 v.2⟩ :=
              fun heq => hi (heq ▸ Finset.mem_image_of_mem _ hv)
            rw [Pi.single_eq_of_ne hne, mul_zero]
        have hπz : π z = y := by
          dsimp only [z]
          rw [map_sum]
          have h1 : (∑ v ∈ f₁.attach,
              π (y v.1 • Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ))) =
              ∑ v ∈ f₁.attach, y v.1 • Pi.single v.1 (1 : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_smul, hPi_emb]
          rw [h1, Finset.sum_attach f₁ (fun v => y v • Pi.single v (1 : ℝ))]
          exact (hSimpExpand hy).symm
        exact ⟨z, ⟨f', hf'_bdry, hz_simp⟩, hπz⟩
      · 
        have hsdiff2 : (f₁ \ C_ann).card = 2 := by omega
        obtain ⟨v_in, hv_in_eq⟩ := Finset.card_eq_one.mp hc1
        have hv_in_mem : v_in ∈ f₁ ∩ C_ann := hv_in_eq ▸ Finset.mem_singleton_self v_in
        have hv_in_C : v_in ∈ C_ann := (Finset.mem_inter.mp hv_in_mem).2
        let a : Fin C_ann.card := C_ann.equivFin ⟨v_in, hv_in_C⟩
        have hvAnn_a : vAnn a = v_in := by
          dsimp only [vAnn, a]
          rw [Equiv.symm_apply_apply]
        obtain ⟨w₀, w₁, hw01_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff2
        have hw₀_mem : w₀ ∈ f₁ \ C_ann := hsdiff_eq ▸ Finset.mem_insert_self w₀ {w₁}
        have hw₁_mem : w₁ ∈ f₁ \ C_ann :=
          hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
        have hw₀ : w₀ ∉ C_ann := (Finset.mem_sdiff.mp hw₀_mem).2
        have hw₁ : w₁ ∉ C_ann := (Finset.mem_sdiff.mp hw₁_mem).2
        have hf₁_eq : f₁ = {w₀, w₁, vAnn a} := by
          rw [← h_union, hsdiff_eq, hv_in_eq, ← hvAnn_a]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hw0a_ne : w₀ ≠ vAnn a := fun h => hw₀ (h ▸ hvAnn_mem a)
        have hw1a_ne : w₁ ≠ vAnn a := fun h => hw₁ (h ▸ hvAnn_mem a)
        obtain ⟨u, hu_a, _⟩ := hCornerUnique a
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u}
        have hf'_bdry : K'.isBdryFace f' :=
          (hBdryIff f').mpr (Or.inr (Or.inl ⟨w₀, w₁, hw₀, hw₁, a, u,
            hw01_ne, hf₁_eq ▸ hf₁, hu_a, rfl⟩))
        have hy_sum : y w₀ + y w₁ + y (vAnn a) = 1 := by
          have h1 := hSimpSumSub hy
          rw [hf₁_eq, hSumTriple y hw01_ne hw1a_ne hw0a_ne] at h1
          exact h1
        let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
          y w₀ • Pi.single (emb_out ⟨w₀, hw₀⟩) (1 : ℝ) +
          y w₁ • Pi.single (emb_out ⟨w₁, hw₁⟩) (1 : ℝ) +
          y (vAnn a) • Pi.single (vMap u) (1 : ℝ)
        have hz_simp : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) f' :=
          hConv3InSimp
            (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            (hy.1 w₀) (hy.1 w₁) (hy.1 (vAnn a)) hy_sum
        have hπz : π z = y := by
          dsimp only [z]
          simp only [map_add, map_smul]
          rw [hPi_emb, hPi_emb, hPi_vMap, hu_a, hEmbedSub_single]
          have hy_exp := hSimpExpand hy
          rw [hf₁_eq, hSumTriple (fun v => y v • Pi.single v (1 : ℝ)) hw01_ne hw1a_ne hw0a_ne] at hy_exp
          exact hy_exp.symm
        exact ⟨z, ⟨f', hf'_bdry, hz_simp⟩, hπz⟩
      · 
        have hsdiff1 : (f₁ \ C_ann).card = 1 := by omega
        obtain ⟨w, hsdiff_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hw_mem : w ∈ f₁ \ C_ann := hsdiff_eq ▸ Finset.mem_singleton_self w
        have hw : w ∉ C_ann := (Finset.mem_sdiff.mp hw_mem).2
        obtain ⟨v₁, v₂, hv12_ne, hinter_eq⟩ := Finset.card_eq_two.mp hc2
        have hv₁_C : v₁ ∈ C_ann :=
          (Finset.mem_inter.mp (hinter_eq ▸ Finset.mem_insert_self v₁ {v₂})).2
        have hv₂_C : v₂ ∈ C_ann :=
          (Finset.mem_inter.mp
            (hinter_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))).2
        let i₁ : Fin C_ann.card := C_ann.equivFin ⟨v₁, hv₁_C⟩
        let i₂ : Fin C_ann.card := C_ann.equivFin ⟨v₂, hv₂_C⟩
        have hvi₁ : vAnn i₁ = v₁ := by dsimp only [vAnn, i₁]; rw [Equiv.symm_apply_apply]
        have hvi₂ : vAnn i₂ = v₂ := by dsimp only [vAnn, i₂]; rw [Equiv.symm_apply_apply]
        have hi12_ne : i₁ ≠ i₂ := fun h => hv12_ne (by rw [← hvi₁, ← hvi₂, h])
        let a : Fin C_ann.card := min i₁ i₂
        let b : Fin C_ann.card := max i₁ i₂
        have hab : a < b := by
          rcases lt_or_gt_of_ne hi12_ne with hlt | hgt
          · dsimp only [a, b]
            rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
            exact hlt
          · dsimp only [a, b]
            rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
            exact hgt
        have hinter_ab : f₁ ∩ C_ann = {vAnn a, vAnn b} := by
          rw [hinter_eq]
          rcases lt_or_gt_of_ne hi12_ne with hlt | hgt
          · dsimp only [a, b]
            rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hvi₁, hvi₂]
          · dsimp only [a, b]
            rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hvi₂, hvi₁,
              Finset.pair_comm]
        have hf₁_eq : f₁ = {w, vAnn a, vAnn b} := by
          rw [← h_union, hsdiff_eq, hinter_ab]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        have hab_ne : a ≠ b := ne_of_lt hab
        have hvab_ne : vAnn a ≠ vAnn b := fun h => hab_ne (hvAnn_inj h)
        have hwa_ne : w ≠ vAnn a := fun h => hw (h ▸ hvAnn_mem a)
        have hwb_ne : w ≠ vAnn b := fun h => hw (h ▸ hvAnn_mem b)
        have hy_sum : y w + y (vAnn a) + y (vAnn b) = 1 := by
          have h1 := hSimpSumSub hy
          rw [hf₁_eq, hSumTriple y hwa_ne hvab_ne hwb_ne] at h1
          exact h1
        have hy_exp : y =
            y w • Pi.single w (1 : ℝ) +
            y (vAnn a) • Pi.single (vAnn a) (1 : ℝ) +
            y (vAnn b) • Pi.single (vAnn b) (1 : ℝ) := by
          have h1 := hSimpExpand hy
          rw [hf₁_eq, hSumTriple (fun v => y v • Pi.single v (1 : ℝ)) hwa_ne hvab_ne hwb_ne] at h1
          exact h1
        obtain ⟨t₁, ht₁, hft₁⟩ := hBdryFaceTet hf₁
        have hab_sub_t₁ : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          intro v hv
          apply hft₁
          rw [hf₁_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          exact Or.inr hv
        have h_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
          hEdgeToDir a b hab_ne ⟨t₁, ht₁, hab_sub_t₁⟩
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        obtain ⟨hch2, _, hch0, hchL, hch_step, hch_mem, _⟩ := hChSpec a b h_dir
        have hch2' : 2 ≤ ch.length := hch2
        have hPi_ch : ∀ (r : ℕ) (hr : r < ch.length),
            let t_r := ι_surf (Pi.single (ch[r]'hr) 1) b
            π (Pi.single (vMap (ch[r]'hr)) (1 : ℝ)) =
              (1 - t_r) • Pi.single (vAnn a) (1 : ℝ) + t_r • Pi.single (vAnn b) (1 : ℝ) := by
          intro r hr
          let p_r := ι_surf (Pi.single (ch[r]'hr) 1)
          have hp_r : p_r ∈ zhSimplexCarrier C_ann.card {a, b} :=
            (hch_mem (ch[r]'hr)).mpr (List.getElem_mem hr)
          have hp_sum : p_r a + p_r b = 1 := by
            have h1 := hSimpSumSub hp_r
            rw [Finset.sum_pair hab_ne] at h1
            exact h1
          have hp_exp : p_r = p_r a • Pi.single a (1 : ℝ) + p_r b • Pi.single b (1 : ℝ) := by
            have h1 := hSimpExpand hp_r
            rw [Finset.sum_pair hab_ne] at h1
            exact h1
          have hpa : p_r a = 1 - p_r b := by linarith
          rw [hPi_vMap]
          change fc1tEmbedSub C_ann p_r =
            (1 - p_r b) • Pi.single (vAnn a) (1 : ℝ) + p_r b • Pi.single (vAnn b) (1 : ℝ)
          conv_lhs =>
            rw [hp_exp, map_add, map_smul, map_smul, hEmbedSub_single, hEmbedSub_single, hpa]
        let S : ℝ := y (vAnn a) + y (vAnn b)
        have hya_nn : 0 ≤ y (vAnn a) := hy.1 (vAnn a)
        have hyb_nn : 0 ≤ y (vAnn b) := hy.1 (vAnn b)
        have hS_nn : 0 ≤ S := add_nonneg hya_nn hyb_nn
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · 
          have hya0 : y (vAnn a) = 0 := by dsimp only [S] at hS0; linarith
          have hyb0 : y (vAnn b) = 0 := by dsimp only [S] at hS0; linarith
          have hyw1 : y w = 1 := by linarith
          have hk0 : 0 + 1 < ch.length := by omega
          let f'_0 : Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
            {emb_out ⟨w, hw⟩, vMap (ch[0]'(Nat.lt_of_succ_lt hk0)), vMap (ch[0 + 1]'hk0)}
          have hf'_0_bdry : K'.isBdryFace f'_0 :=
            (hBdryIff f'_0).mpr (Or.inr (Or.inr ⟨w, hw, a, b, 0, hk0, hab, hf₁_eq ▸ hf₁, rfl⟩))
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ := Pi.single (emb_out ⟨w, hw⟩) (1 : ℝ)
          have hz_simp : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) f'_0 :=
            hSingleInSimp (Finset.mem_insert_self _ _)
          have hπz : π z = y := by
            dsimp only [z]
            rw [hPi_emb, hy_exp, hyw1, hya0, hyb0, one_smul, zero_smul, zero_smul,
              add_zero, add_zero]
          exact ⟨z, ⟨f'_0, hf'_0_bdry, hz_simp⟩, hπz⟩
        · 
          let θ : ℝ := y (vAnn b) / S
          have hθ0 : 0 ≤ θ := div_nonneg hyb_nn (le_of_lt hS_pos)
          have hθ1 : θ ≤ 1 :=
            (div_le_one hS_pos).mpr (by dsimp only [S]; linarith)
          have ht0_eq : ∀ h0 : 0 < ch.length,
              ι_surf (Pi.single (ch[0]'h0) 1) b = 0 := by
            intro h0
            rw [hch0 h0, Pi.single_eq_of_ne hab_ne.symm]
          have htL_eq : ∀ hL : ch.length - 1 < ch.length,
              ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) b = 1 := by
            intro hL
            rw [hchL hL, Pi.single_eq_same]
          have hFindSeg : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m < ch.length),
              θ ≤ ι_surf (Pi.single (ch[m]'hmL) 1) b →
              ∃ (k : ℕ) (hk : k + 1 < ch.length),
                ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b ≤ θ ∧
                θ ≤ ι_surf (Pi.single (ch[k + 1]'hk) 1) b := by
            intro m
            induction m with
            | zero =>
              intro hm1
              omega
            | succ m' ih =>
              intro _ hmL hθ_le
              rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
              · refine ⟨0, hmL, ?_, hθ_le⟩
                rw [ht0_eq (Nat.lt_of_succ_lt hmL)]
                exact hθ0
              · have hm'L : m' < ch.length := Nat.lt_of_succ_lt hmL
                by_cases h_mid : θ ≤ ι_surf (Pi.single (ch[m']'hm'L) 1) b
                · exact ih hm'_pos hm'L h_mid
                · exact ⟨m', hmL, le_of_lt (lt_of_not_ge h_mid), hθ_le⟩
          have hmL_top : ch.length - 1 < ch.length := by omega
          obtain ⟨k, hk, htk_le, hθ_le_tk1⟩ :=
            hFindSeg (ch.length - 1) (by omega) hmL_top (by rw [htL_eq hmL_top]; exact hθ1)
          let tk := ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b
          let tk1 := ι_surf (Pi.single (ch[k + 1]'hk) 1) b
          have htk_lt : tk < tk1 := (hch_step k hk).1
          have hdiff_pos : 0 < tk1 - tk := sub_pos.mpr htk_lt
          let α : ℝ := (θ - tk) / (tk1 - tk)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htk_le) (le_of_lt hdiff_pos)
          have hα1 : α ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
          have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
          let f'_k : Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
            {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}
          have hf'_k_bdry : K'.isBdryFace f'_k :=
            (hBdryIff f'_k).mpr (Or.inr (Or.inr ⟨w, hw, a, b, k, hk, hab, hf₁_eq ▸ hf₁, rfl⟩))
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
            y w • Pi.single (emb_out ⟨w, hw⟩) (1 : ℝ) +
            (S * (1 - α)) • Pi.single (vMap (ch[k]'(Nat.lt_of_succ_lt hk))) (1 : ℝ) +
            (S * α) • Pi.single (vMap (ch[k + 1]'hk)) (1 : ℝ)
          have hz_sum : y w + S * (1 - α) + S * α = 1 := by
            have hS_def : S = y (vAnn a) + y (vAnn b) := rfl
            linarith
          have hz_simp : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) f'_k :=
            hConv3InSimp
              (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              (hy.1 w) (mul_nonneg hS_nn h1α0) (mul_nonneg hS_nn hα0) hz_sum
          have hα_interp : (1 - α) * tk + α * tk1 = θ := by
            have hne : tk1 - tk ≠ 0 := ne_of_gt hdiff_pos
            dsimp only [α]
            field_simp [hne]
            ring
          have hSθ : S * θ = y (vAnn b) := by
            have hSno : S ≠ 0 := ne_of_gt hS_pos
            dsimp only [θ]
            exact mul_div_cancel₀ (y (vAnn b)) hSno
          have hS1θ : S * (1 - θ) = y (vAnn a) := by
            have hS_def : S = y (vAnn a) + y (vAnn b) := rfl
            linarith
          have hπz : π z = y := by
            dsimp only [z]
            simp only [map_add, map_smul]
            rw [hPi_emb, hPi_ch k (Nat.lt_of_succ_lt hk), hPi_ch (k + 1) hk]
            change y w • Pi.single w (1 : ℝ) +
              (S * (1 - α)) • ((1 - tk) • Pi.single (vAnn a) (1 : ℝ) +
                tk • Pi.single (vAnn b) (1 : ℝ)) +
              (S * α) • ((1 - tk1) • Pi.single (vAnn a) (1 : ℝ) +
                tk1 • Pi.single (vAnn b) (1 : ℝ)) = y
            conv_rhs => rw [hy_exp]
            ext m
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_coeff_b : S * (1 - α) * tk + S * α * tk1 = y (vAnn b) := by
              calc S * (1 - α) * tk + S * α * tk1
                  = S * ((1 - α) * tk + α * tk1) := by ring
                _ = S * θ := by rw [hα_interp]
                _ = y (vAnn b) := hSθ
            have h_coeff_a : S * (1 - α) * (1 - tk) + S * α * (1 - tk1) = y (vAnn a) := by
              calc S * (1 - α) * (1 - tk) + S * α * (1 - tk1)
                  = S * (1 - ((1 - α) * tk + α * tk1)) := by ring
                _ = S * (1 - θ) := by rw [hα_interp]
                _ = y (vAnn a) := hS1θ
            conv_rhs => rw [← h_coeff_a, ← h_coeff_b]
            ring
          exact ⟨z, ⟨f'_k, hf'_k_bdry, hz_simp⟩, hπz⟩
      · 
        exfalso
        have hf_eq_inter : f₁ ∩ C_ann = f₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc3, hcard_f₁])
        have hf_sub_C : f₁ ⊆ C_ann := by
          rw [← hf_eq_inter]
          exact Finset.inter_subset_right
        exact hNotBdrySubCann hf₁ hf_sub_C

  
  have hEmbBdry : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ emb_out x ∈ f') ↔
        (∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ x.1 ∈ f₁) := by
    intro x
    constructor
    · rintro ⟨f', hf', hx_f'⟩
      have h_mem_img : π (Pi.single (emb_out x) (1 : ℝ)) ∈ π '' K'.bdryCarrier :=
        ⟨Pi.single (emb_out x) (1 : ℝ), ⟨f', hf', hSingleInSimp hx_f'⟩, rfl⟩
      rw [hBdryCarr, hPi_emb x] at h_mem_img
      rcases h_mem_img with ⟨f₁, hf₁, hsingle_f₁⟩
      refine ⟨f₁, hf₁, ?_⟩
      by_contra hx_not
      have h0 := hsingle_f₁.2.2 x.1 hx_not
      rw [Pi.single_eq_same] at h0
      norm_num at h0
    · rintro ⟨f₁, hf₁, hx_f₁⟩
      have h_mem : (Pi.single x.1 (1 : ℝ) : Fin K₁.n → ℝ) ∈ K₁.bdryCarrier :=
        ⟨f₁, hf₁, hSingleInSimp hx_f₁⟩
      rw [← hBdryCarr] at h_mem
      rcases h_mem with ⟨z, ⟨f', hf', hz_f'⟩, hπz⟩
      refine ⟨f', hf', ?_⟩
      by_contra hx_not
      have hz0 : z (emb_out x) = 0 := hz_f'.2.2 (emb_out x) hx_not
      have hcoord : (π z) x.1 = z (emb_out x) := hPi_coord_out z x
      rw [hπz, Pi.single_eq_same, hz0] at hcoord
      norm_num at hcoord

  
  have hBdryEdgeLenOne : ∀ {m : ℕ} {L : List (Finset (Fin m))} {e : Finset (Fin m)},
      e.card = 2 →
      (e ∈ surf2BdryEdges m L ↔ (L.filter (fun f => decide (e ⊆ f))).length = 1) := by
    intro m L e hcard
    unfold surf2BdryEdges surf2Edges
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hlen
      refine ⟨⟨hcard, ?_⟩, hlen⟩
      obtain ⟨f, hf, _⟩ := hLenOneMem hlen
      rw [List.mem_filter, decide_eq_true_eq] at hf
      exact ⟨f, hf.1, hf.2⟩
  have hK1EdgeIff : ∀ a b : Fin C_ann.card, a ≠ b →
      ((∃ w : Fin K₁.n, w ∉ C_ann ∧ K₁.isBdryFace {w, vAnn a, vAnn b}) ↔
        ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std) := by
    intro a b hab
    let e₀ : Finset (Fin C_ann.card) := {a, b}
    let e₁ : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have hvab : vAnn a ≠ vAnn b := fun h => hab (hvAnn_inj h)
    have he₀_card : e₀.card = 2 := Finset.card_pair hab
    have he₁_card : e₁.card = 2 := Finset.card_pair hvab
    have he₁_img : e₁ = e₀.image vAnn := by
      dsimp only [e₀, e₁]
      rw [Finset.image_insert, Finset.image_singleton]
    have he₁_sub_C : e₁ ⊆ C_ann := by
      intro x hx
      simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hvAnn_mem _
    have he₁_sub_X₀ : e₁ ⊆ X₀_1 := Set.Subset.trans he₁_sub_C hC_sub_X₀
    let trisX := fc1SurfTris K₁ X₀_1
    
    have hFilter_trisX_Fann :
        trisX.filter (fun f => decide (e₁ ⊆ f)) = F_ann.filter (fun f => decide (e₁ ⊆ f)) := by
      dsimp only [F_ann, trisX]
      refine hFilterSubsetEq (fc1SurfTris K₁ X₀_1)
        (fun f => decide (e₁ ⊆ f)) (fun f => decide (f ⊆ C_ann)) ?_
      intro f hf he₁_f
      rw [decide_eq_true_eq] at he₁_f ⊢
      unfold fc1SurfTris at hf
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hf
      rcases hf with ⟨⟨hf_X₀, _⟩, t_f, ht_f, hf_tf⟩
      have hva_in : vAnn a ∈ zhTetFinset t_f ∩ C_ann :=
        Finset.mem_inter.mpr ⟨hf_tf (he₁_f (Finset.mem_insert_self _ _)), hvAnn_mem a⟩
      have hIso := hStarDisj t_f ht_f ⟨vAnn a, hva_in⟩
      intro x hx
      have hx_inter : x ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_tf hx, hf_X₀ hx⟩
      rw [hIso] at hx_inter
      exact (Finset.mem_inter.mp hx_inter).2
    
    let F₁_img : List (Finset (Fin K₁.n)) := F₁_std.map (fun s => s.image vAnn)
    have hF_ann_nodup : F_ann.Nodup :=
      ((X₀_1.powersetCard 3).nodup_toList.filter _).filter _
    have hF₁_std_nodup : F₁_std.Nodup := hOriAnn₁.2.2.1
    have hF₁_img_nodup : F₁_img.Nodup :=
      hF₁_std_nodup.map (Finset.image_injective hvAnn_inj)
    have hPerm_Fann : F_ann.Perm F₁_img := by
      rw [List.perm_ext_iff_of_nodup hF_ann_nodup hF₁_img_nodup]
      intro f
      rw [hF_ann_iff f]
      dsimp only [F₁_img, F₁_std]
      rw [List.mem_map]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨dTriFinset τ, List.mem_map_of_mem hτ, ?_⟩
        dsimp only [dTriFinset]
        rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      · rintro ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨τ, hτ, rfl⟩
        refine ⟨τ, hτ, ?_⟩
        dsimp only [dTriFinset]
        rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hSubImgIff : ∀ s : Finset (Fin C_ann.card),
        decide (e₁ ⊆ s.image vAnn) = decide (e₀ ⊆ s) := by
      intro s
      rw [he₁_img]
      congr 1
      exact propext (Finset.image_subset_image_iff hvAnn_inj)
    have hLenEq : (trisX.filter (fun f => decide (e₁ ⊆ f))).length =
        (F₁_std.filter (fun s => decide (e₀ ⊆ s))).length := by
      rw [hFilter_trisX_Fann, (hPerm_Fann.filter (fun f => decide (e₁ ⊆ f))).length_eq]
      dsimp only [F₁_img]
      rw [List.filter_map, List.length_map]
      have hfn : ((fun f : Finset (Fin K₁.n) => decide (e₁ ⊆ f)) ∘ fun s => s.image vAnn) =
          (fun s : Finset (Fin C_ann.card) => decide (e₀ ⊆ s)) := by
        funext s
        exact hSubImgIff s
      rw [hfn]
    have hMidIff : (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e₁ ⊆ f_b) ↔
        e₀ ∈ surf2BdryEdges C_ann.card F₁_std := by
      rw [hEdgeBdryX₀ e₁ he₁_card he₁_sub_X₀,
        hBdryEdgeLenOne he₁_card, hBdryEdgeLenOne he₀_card, hLenEq]
    rw [← hMidIff]
    constructor
    · rintro ⟨w, _, hfb⟩
      refine ⟨{w, vAnn a, vAnn b}, hfb, ?_⟩
      intro x hx
      exact Finset.mem_insert_of_mem hx
    · rintro ⟨f_b, hfb, he₁_fb⟩
      have hcard_sdiff : (f_b \ e₁).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card he₁_fb
        rw [he₁_card, hfb.1] at h
        omega
      obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hfb_eq : f_b = {w, vAnn a, vAnn b} := by
        have hun : (f_b \ e₁) ∪ e₁ = f_b := Finset.sdiff_union_of_subset he₁_fb
        rw [hw_sdiff] at hun
        rw [← hun]
        ext x
        simp only [e₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      have hw_not_C : w ∉ C_ann := by
        intro hwC
        apply hNotBdrySubCann hfb
        rw [hfb_eq]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hwC
        · exact hvAnn_mem a
        · exact hvAnn_mem b
      exact ⟨w, hw_not_C, hfb_eq ▸ hfb⟩

  
  have hCycDirProps : ∀ {nV : ℕ} {cyc : List (Fin nV)},
      3 ≤ cyc.length → cyc.Nodup →
      (∀ d ∈ cut2eCycleDirEdges cyc, d.1 ∈ cyc ∧ d.2 ∈ cyc ∧ d.1 ≠ d.2) ∧
      (∀ v ∈ cyc, ∃ v' : Fin nV, (v, v') ∈ cut2eCycleDirEdges cyc) := by
    intro nV cyc hlen3 hnd
    constructor
    · intro d hd
      unfold cut2eCycleDirEdges at hd
      rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
      refine ⟨List.getElem_mem i.isLt, List.getElem_mem _, ?_⟩
      intro heq
      have hinj := (hnd.getElem_inj_iff).mp heq
      by_cases hlt : i.val + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hlt] at hinj
        omega
      · have hi_eq : i.val + 1 = cyc.length := by have := i.isLt; omega
        rw [hi_eq, Nat.mod_self] at hinj
        omega
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      let idx : Fin cyc.length := ⟨i, hi⟩
      exact ⟨cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)),
        List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩

  have hOriAnnProps : ∀ {nV : ℕ} {tris : List (CombTri nV)} {c_m c_p : List (Fin nV)},
      IsCut2EOriAnnulus2 nV tris c_m c_p →
      let F_std := tris.map dTriFinset
      F_std.Nodup ∧
      (∀ e ∈ surf2BdryEdges nV F_std, ∀ v ∈ e, v ∈ c_m ∨ v ∈ c_p) ∧
      (∀ d ∈ cut2eCycleDirEdges c_m,
        d.1 ≠ d.2 ∧ ({d.1, d.2} : Finset (Fin nV)) ∈ surf2BdryEdges nV F_std) ∧
      (∀ d ∈ cut2eCycleDirEdges c_p,
        d.1 ≠ d.2 ∧ ({d.1, d.2} : Finset (Fin nV)) ∈ surf2BdryEdges nV F_std) ∧
      (∀ v ∈ c_m, ∃ v' : Fin nV, (v, v') ∈ cut2eCycleDirEdges c_m) ∧
      (∀ v ∈ c_p, ∃ v' : Fin nV, (v, v') ∈ cut2eCycleDirEdges c_p) := by
    intro nV tris c_m c_p hOri
    rcases hOri with ⟨_, _, hFnd, _, _, _, hlen_m, hlen_p, hnd_m, hnd_p, _, _, _, _,
      hBdryIff_surf, _, _⟩
    obtain ⟨hDir_m, hOut_m⟩ := hCycDirProps hlen_m hnd_m
    obtain ⟨hDir_p, hOut_p⟩ := hCycDirProps hlen_p hnd_p
    refine ⟨hFnd, ?_, ?_, ?_, hOut_m, hOut_p⟩
    · intro e he v hv
      obtain ⟨d, hd, rfl⟩ := (hBdryIff_surf e).mp he
      rw [List.mem_append] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hd with hd_p | hd_m
      · have hp := hDir_p d hd_p
        rcases hv with rfl | rfl
        · exact Or.inr hp.1
        · exact Or.inr hp.2.1
      · rcases List.mem_map.mp hd_m with ⟨d₀, hd₀, rfl⟩
        have hm := hDir_m d₀ hd₀
        rcases hv with rfl | rfl
        · exact Or.inl hm.2.1
        · exact Or.inl hm.1
    · intro d hd
      refine ⟨(hDir_m d hd).2.2, (hBdryIff_surf {d.1, d.2}).mpr ?_⟩
      refine ⟨d.swap, List.mem_append_right _ (List.mem_map_of_mem hd), ?_⟩
      exact Finset.pair_comm d.1 d.2
    · intro d hd
      exact ⟨(hDir_p d hd).2.2,
        (hBdryIff_surf {d.1, d.2}).mpr ⟨d, List.mem_append_left _ hd, rfl⟩⟩

  obtain ⟨hF₁_nd, hBdry1_mem, hCyc1_m, hCyc1_p, hOut1_m, hOut1_p⟩ := hOriAnnProps hOriAnn₁
  obtain ⟨hF₂_nd, hBdry2_mem, hCyc2_m, hCyc2_p, hOut2_m, hOut2_p⟩ := hOriAnnProps hOriAnn₂

  have hPiSingle_propDec : ∀ u : Fin N₂,
      @Pi.single (Fin N₂) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u (1 : ℝ) =
        Pi.single u (1 : ℝ) := by
    intro u
    ext i
    by_cases h : i = u <;> simp only [Pi.single_apply, h, ↓reduceIte]
  have hMemPatchTris : ∀ {σ : CombTri C_ann.card} {τ : CombTri N₂},
      τ ∈ cut2epPatchTris σ tris₂ ι_surf →
      τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ,
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ τ hτ
    unfold cut2epPatchTris at hτ
    rw [List.mem_filter] at hτ
    have h_all := @of_decide_eq_true _ (Classical.propDecidable _) hτ.2
    refine ⟨hτ.1, fun u hu => ?_⟩
    have h1 := h_all u hu
    rwa [hPiSingle_propDec u] at h1
  have hTriSubDirEdge : ∀ {σ : CombTri C_ann.card} {a b : Fin C_ann.card},
      a ≠ b → ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ →
      ((a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
       (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)]) := by
    intro σ a b hab hsub
    have ha : a ∈ dTriFinset σ := hsub (Finset.mem_insert_self a {b})
    have hb : b ∈ dTriFinset σ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · left; simp
    · right; simp
    · right; simp
    · exact absurd rfl hab
    · left; simp
    · left; simp
    · right; simp
    · exact absurd rfl hab

  
  have hPatchEdgeUnique : ∀ (a' b' : Fin C_ann.card) (σ₀ : CombTri C_ann.card),
      σ₀ ∈ tris_ann →
      (a', b') ∈ [(σ₀.1, σ₀.2.1), (σ₀.2.1, σ₀.2.2), (σ₀.2.2, σ₀.1)] →
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      ∀ (r : ℕ) (hr : r + 1 < ch'.length),
        let v₀ := ch'[r]'(Nat.lt_of_succ_lt hr)
        let v₁ := ch'[r + 1]'hr
        ∃ τ₀ ∈ cut2epPatchTris σ₀ tris₂ ι_surf,
          ({v₀, v₁} : Finset (Fin N₂)) ⊆ dTriFinset τ₀ ∧
          ∀ τ' ∈ cut2epPatchTris σ₀ tris₂ ι_surf,
            ({v₀, v₁} : Finset (Fin N₂)) ⊆ dTriFinset τ' → τ' = τ₀ := by
    intro a' b' σ₀ hσ₀ h_dir
    dsimp only
    intro r hr
    have h_ab'_dir : (a', b') ∈ combDirEdges tris_ann :=
      List.mem_flatMap.mpr ⟨σ₀, hσ₀, h_dir⟩
    let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
    obtain ⟨h2, hnd, _, _, hStep, hMem, _⟩ := hChSpec a' b' (Or.inl h_ab'_dir)
    obtain ⟨hExUniq, hUpgrade⟩ :=
      (hPatchChain a' b' (Or.inl h_ab'_dir) ch' h2 hnd hStep hMem).2 h_ab'_dir σ₀ hσ₀ h_dir
    let v₀ := ch'[r]'(Nat.lt_of_succ_lt hr)
    let v₁ := ch'[r + 1]'hr
    obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_sub, _⟩, hτ₀_uniq⟩ := hExUniq r hr
    refine ⟨τ₀, hτ₀_mem, hτ₀_sub, ?_⟩
    intro τ' hτ'_mem hτ'_sub
    have hv₀_in : v₀ ∈ dTriFinset τ' := hτ'_sub (Finset.mem_insert_self v₀ {v₁})
    have hv₁_in : v₁ ∈ dTriFinset τ' :=
      hτ'_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
    have hv01_ne : v₀ ≠ v₁ := by
      intro heq
      have hidx := (hnd.getElem_inj_iff).mp heq
      omega
    have hp₀ : ι_surf (Pi.single v₀ 1) ∈ zhSimplexCarrier C_ann.card {a', b'} :=
      (hMem v₀).mpr (List.getElem_mem _)
    have hp₁ : ι_surf (Pi.single v₁ 1) ∈ zhSimplexCarrier C_ann.card {a', b'} :=
      (hMem v₁).mpr (List.getElem_mem _)
    obtain ⟨k', hk', hPairEq, hDir_k'⟩ :=
      hUpgrade τ' hτ'_mem v₀ hv₀_in v₁ hv₁_in hv01_ne hp₀ hp₁
    have hk'_eq : k' = r := by
      have hv₀_mem_pair : v₀ ∈ ({ch'[k']'(Nat.lt_of_succ_lt hk'), ch'[k' + 1]'hk'} : Finset (Fin N₂)) :=
        hPairEq ▸ Finset.mem_insert_self v₀ {v₁}
      have hv₁_mem_pair : v₁ ∈ ({ch'[k']'(Nat.lt_of_succ_lt hk'), ch'[k' + 1]'hk'} : Finset (Fin N₂)) :=
        hPairEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_mem_pair hv₁_mem_pair
      rcases hv₀_mem_pair with h00 | h01
      · exact ((hnd.getElem_inj_iff).mp h00).symm
      · have hr1 := (hnd.getElem_inj_iff).mp h01
        rcases hv₁_mem_pair with h10 | h11
        · have hr2 := (hnd.getElem_inj_iff).mp h10
          omega
        · have hr2 := (hnd.getElem_inj_iff).mp h11
          omega
    subst hk'_eq
    exact hτ₀_uniq τ' ⟨hτ'_mem, hτ'_sub, hDir_k'⟩

  
  have hChToCyc2 : ∀ (a b : Fin C_ann.card), a < b →
      ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      ∀ (k : ℕ) (hk : k + 1 < ch.length),
        ∀ u ∈ ({ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} : Finset (Fin N₂)),
          u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
    intro a b hab hab_bdry
    dsimp only
    intro k hk u hu_seg
    have hab_ne : a ≠ b := ne_of_lt hab
    have hlen1 : (F₁_std.filter (fun s => decide (({a, b} : Finset (Fin C_ann.card)) ⊆ s))).length = 1 :=
      (hBdryEdgeLenOne (Finset.card_pair hab_ne)).mp hab_bdry
    obtain ⟨s₀, hs₀_mem, hs₀_uniq⟩ := hLenOneMem hlen1
    rw [List.mem_filter, decide_eq_true_eq] at hs₀_mem
    rcases List.mem_map.mp hs₀_mem.1 with ⟨σ₀, hσ₀_mem, rfl⟩
    have hσ₀_sub : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ₀ := hs₀_mem.2
    have hσ₀_uniq : ∀ σ ∈ tris_ann,
        ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ → σ = σ₀ := by
      intro σ hσ hsub
      have h_in_filt : dTriFinset σ ∈
          F₁_std.filter (fun s => decide (({a, b} : Finset (Fin C_ann.card)) ⊆ s)) :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem hσ, decide_eq_true hsub⟩
      have hdf_eq : dTriFinset σ = dTriFinset σ₀ := hs₀_uniq _ h_in_filt
      exact hInjOnOfNodupMap hF₁_nd σ hσ σ₀ hσ₀_mem hdf_eq
    have h_tri_dir := hTriSubDirEdge hab_ne hσ₀_sub
    have h_ab_or_ba : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
      rcases h_tri_dir with h_ab | h_ba
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, h_ab⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, h_ba⟩)
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    have hk' : k + 1 < ch.length := hk
    obtain ⟨hch2, hch_nd, _, _, hch_step, hch_mem, _⟩ := hChSpec a b h_ab_or_ba
    let u₀ := ch[k]'(Nat.lt_of_succ_lt hk')
    let u₁ := ch[k + 1]'hk'
    let e₂ : Finset (Fin N₂) := {u₀, u₁}
    have hu01_ne : u₀ ≠ u₁ := by
      intro heq
      have hidx := (hch_nd.getElem_inj_iff).mp heq
      omega
    have he₂_card : e₂.card = 2 := Finset.card_pair hu01_ne
    
    have hUniqueInPatch : ∃ τ₀ ∈ cut2epPatchTris σ₀ tris₂ ι_surf,
        e₂ ⊆ dTriFinset τ₀ ∧
        ∀ τ' ∈ cut2epPatchTris σ₀ tris₂ ι_surf, e₂ ⊆ dTriFinset τ' → τ' = τ₀ := by
      rcases h_tri_dir with h_ab_tri | h_ba_tri
      · exact hPatchEdgeUnique a b σ₀ hσ₀_mem h_ab_tri k hk'
      · 
        have h_ba_dir : (b, a) ∈ combDirEdges tris_ann :=
          List.mem_flatMap.mpr ⟨σ₀, hσ₀_mem, h_ba_tri⟩
        let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b a
        obtain ⟨hrev2, hrev_nd, _, _, hrev_step, hrev_mem, _⟩ := hChSpec b a (Or.inl h_ba_dir)
        have h_rev_eq : ch_rev = ch.reverse :=
          (hPatchChain a b h_ab_or_ba ch hch2 hch_nd hch_step hch_mem).1
            ch_rev hrev2 hrev_nd (fun m hm => (hrev_step m hm).1) hrev_mem
        have hrev_len : ch_rev.length = ch.length := by
          rw [h_rev_eq, List.length_reverse]
        let r : ℕ := ch.length - 2 - k
        have hr : r + 1 < ch_rev.length := by omega
        have h_r0 : ch_rev[r]'(Nat.lt_of_succ_lt hr) = u₁ := by
          have hr_rev : r < ch.reverse.length := by rw [List.length_reverse]; omega
          have h1 : ch_rev[r]'(Nat.lt_of_succ_lt hr) = ch.reverse[r]'hr_rev :=
            hGetElemOfListEq h_rev_eq r _ hr_rev
          rw [h1, List.getElem_reverse hr_rev]
          exact hGetElemEq ch (ch.length - 1 - r) (k + 1) _ hk' (by omega)
        have h_r1 : ch_rev[r + 1]'hr = u₀ := by
          have hr1_rev : r + 1 < ch.reverse.length := by rw [List.length_reverse]; omega
          have h1 : ch_rev[r + 1]'hr = ch.reverse[r + 1]'hr1_rev :=
            hGetElemOfListEq h_rev_eq (r + 1) _ hr1_rev
          rw [h1, List.getElem_reverse hr1_rev]
          exact hGetElemEq ch (ch.length - 1 - (r + 1)) k _ (Nat.lt_of_succ_lt hk') (by omega)
        have h_pair_rev : ({ch_rev[r]'(Nat.lt_of_succ_lt hr), ch_rev[r + 1]'hr} : Finset (Fin N₂)) = e₂ := by
          rw [h_r0, h_r1]
          exact Finset.pair_comm u₁ u₀
        obtain ⟨τ₀, hτ₀_mem, hτ₀_sub, hτ₀_uniq⟩ :=
          hPatchEdgeUnique b a σ₀ hσ₀_mem h_ba_tri r hr
        rw [h_pair_rev] at hτ₀_sub
        refine ⟨τ₀, hτ₀_mem, hτ₀_sub, fun τ' hτ'_mem hτ'_sub => ?_⟩
        apply hτ₀_uniq τ' hτ'_mem
        rwa [h_pair_rev]
    obtain ⟨τ₀, hτ₀_patch, hτ₀_sub, hτ₀_uniq⟩ := hUniqueInPatch
    
    have hp₀_ab : ι_surf (Pi.single u₀ 1) ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hch_mem u₀).mpr (List.getElem_mem _)
    have hp₁_ab : ι_surf (Pi.single u₁ 1) ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hch_mem u₁).mpr (List.getElem_mem _)
    have hp₀_sum : ι_surf (Pi.single u₀ 1) a + ι_surf (Pi.single u₀ 1) b = 1 := by
      have h1 := hSimpSumSub hp₀_ab
      rw [Finset.sum_pair hab_ne] at h1
      exact h1
    have hp₁_sum : ι_surf (Pi.single u₁ 1) a + ι_surf (Pi.single u₁ 1) b = 1 := by
      have h1 := hSimpSumSub hp₁_ab
      rw [Finset.sum_pair hab_ne] at h1
      exact h1
    have hp_step_b : ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b := (hch_step k hk').1
    have hp₁b_pos : 0 < ι_surf (Pi.single u₁ 1) b :=
      lt_of_le_of_lt (hp₀_ab.1 b) hp_step_b
    have hp₁b_le1 : ι_surf (Pi.single u₁ 1) b ≤ 1 := by
      have h1 := hp₁_ab.1 a
      linarith
    have hp₀a_pos : 0 < ι_surf (Pi.single u₀ 1) a := by linarith
    have hGlobalUniq : ∀ τ ∈ tris₂, e₂ ⊆ dTriFinset τ → τ = τ₀ := by
      intro τ hτ he₂_τ
      obtain ⟨σ, ⟨hσ_mem, hτ_patch_σ⟩, _⟩ := hPatchPart τ hτ
      have hτ_supp := (hMemPatchTris hτ_patch_σ).2
      have hu₀_τ : u₀ ∈ dTriFinset τ := he₂_τ (Finset.mem_insert_self u₀ {u₁})
      have hu₁_τ : u₁ ∈ dTriFinset τ :=
        he₂_τ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
      have ha_in_σ : a ∈ dTriFinset σ := by
        by_contra hna
        have h0 := (hτ_supp u₀ hu₀_τ).2.2 a hna
        linarith
      have hb_in_σ : b ∈ dTriFinset σ := by
        by_contra hnb
        have h0 := (hτ_supp u₁ hu₁_τ).2.2 b hnb
        linarith
      have hab_sub_σ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha_in_σ
        · exact hb_in_σ
      have hσ_eq : σ = σ₀ := hσ₀_uniq σ hσ_mem hab_sub_σ
      subst hσ_eq
      exact hτ₀_uniq τ hτ_patch_σ he₂_τ
    have hτ₀_mem_tris₂ : τ₀ ∈ tris₂ := (hMemPatchTris hτ₀_patch).1
    have he₂_bdry : e₂ ∈ surf2BdryEdges N₂ F₂_std := by
      rw [hBdryEdgeLenOne he₂_card]
      refine hLenOneOfNodup (hF₂_nd.filter _)
        (List.mem_filter.mpr ⟨List.mem_map_of_mem hτ₀_mem_tris₂, decide_eq_true hτ₀_sub⟩) ?_
      intro f hf
      rw [List.mem_filter, decide_eq_true_eq] at hf
      rcases List.mem_map.mp hf.1 with ⟨τ, hτ, rfl⟩
      rw [hGlobalUniq τ hτ hf.2]
    exact hBdry2_mem e₂ he₂_bdry u hu_seg

  
  have hCornerToCyc2 : ∀ (a : Fin C_ann.card) (u : Fin N₂),
      (a ∈ cyc_m ∨ a ∈ cyc_p) → ι_surf (Pi.single u 1) = Pi.single a 1 →
      u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
    intro a u ha_cyc hu_a
    have hExNeighbor : ∃ a' : Fin C_ann.card,
        a ≠ a' ∧ ({a, a'} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std := by
      rcases ha_cyc with ham | hap
      · obtain ⟨a', hd⟩ := hOut1_m a ham
        exact ⟨a', (hCyc1_m (a, a') hd).1, (hCyc1_m (a, a') hd).2⟩
      · obtain ⟨a', hd⟩ := hOut1_p a hap
        exact ⟨a', (hCyc1_p (a, a') hd).1, (hCyc1_p (a, a') hd).2⟩
    obtain ⟨a', haa'_ne, haa'_bdry⟩ := hExNeighbor
    let a₀ : Fin C_ann.card := min a a'
    let b₀ : Fin C_ann.card := max a a'
    have hab₀ : a₀ < b₀ := by
      rcases lt_or_gt_of_ne haa'_ne with hlt | hgt
      · dsimp only [a₀, b₀]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact hlt
      · dsimp only [a₀, b₀]
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        exact hgt
    have hab₀_pair : ({a₀, b₀} : Finset (Fin C_ann.card)) = {a, a'} := by
      rcases lt_or_gt_of_ne haa'_ne with hlt | hgt
      · dsimp only [a₀, b₀]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · dsimp only [a₀, b₀]
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), Finset.pair_comm]
    have hab₀_bdry : ({a₀, b₀} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std :=
      hab₀_pair ▸ haa'_bdry
    have hab₀_dir : (a₀, b₀) ∈ combDirEdges tris_ann ∨ (b₀, a₀) ∈ combDirEdges tris_ann := by
      have hlen1 := (hBdryEdgeLenOne (Finset.card_pair (ne_of_lt hab₀))).mp hab₀_bdry
      obtain ⟨s₀, hs₀, _⟩ := hLenOneMem hlen1
      rw [List.mem_filter, decide_eq_true_eq] at hs₀
      rcases List.mem_map.mp hs₀.1 with ⟨σ₀, hσ₀, rfl⟩
      rcases hTriSubDirEdge (ne_of_lt hab₀) hs₀.2 with h1 | h2
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀, h1⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀, h2⟩)
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a₀ b₀
    obtain ⟨hch2, _, hch0, hchL, _, _, _⟩ := hChSpec a₀ b₀ hab₀_dir
    have hch2' : 2 ≤ ch.length := hch2
    rcases lt_or_gt_of_ne haa'_ne with hlt | hgt
    · have ha_eq : a = a₀ := by
        dsimp only [a₀]
        exact (min_eq_left (le_of_lt hlt)).symm
      have hk0 : 0 + 1 < ch.length := by omega
      have hch0_a : ι_surf (Pi.single (ch[0]'(Nat.lt_of_succ_lt hk0)) 1) = Pi.single a 1 := by
        rw [hch0 (Nat.lt_of_succ_lt hk0), ha_eq]
      obtain ⟨_, _, huniq⟩ := hCornerUnique a
      have hu_eq : u = ch[0]'(Nat.lt_of_succ_lt hk0) :=
        (huniq u hu_a).trans (huniq _ hch0_a).symm
      rw [hu_eq]
      exact hChToCyc2 a₀ b₀ hab₀ hab₀_bdry 0 hk0 _ (Finset.mem_insert_self _ _)
    · have ha_eq : a = b₀ := by
        dsimp only [b₀]
        exact (max_eq_left (le_of_lt hgt)).symm
      let k : ℕ := ch.length - 2
      have hk : k + 1 < ch.length := by omega
      have hL : ch.length - 1 < ch.length := by omega
      have hidx_eq : ch[k + 1]'hk = ch[ch.length - 1]'hL :=
        hGetElemEq ch (k + 1) (ch.length - 1) hk hL (by omega)
      have hchL_a : ι_surf (Pi.single (ch[k + 1]'hk) 1) = Pi.single a 1 := by
        rw [hidx_eq, hchL hL, ha_eq]
      obtain ⟨_, _, huniq⟩ := hCornerUnique a
      have hu_eq : u = ch[k + 1]'hk :=
        (huniq u hu_a).trans (huniq _ hchL_a).symm
      rw [hu_eq]
      exact hChToCyc2 a₀ b₀ hab₀ hab₀_bdry k hk _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

  
  have hCyc2ToCh : ∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      ∃ (a b : Fin C_ann.card) (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
        a < b ∧
        ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std ∧
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        u ∈ ({ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} : Finset (Fin N₂)) := by
    intro u hu_cyc
    have hExCoarseEdge : ∃ (u' : Fin N₂) (e₁ : Fin C_ann.card × Fin C_ann.card),
        u ≠ u' ∧
        ({u, u'} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ F₂_std ∧
        e₁.1 ≠ e₁.2 ∧
        ({e₁.1, e₁.2} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std ∧
        ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {e₁.1, e₁.2} ∧
        ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {e₁.1, e₁.2} := by
      rcases hu_cyc with hum | hup
      · obtain ⟨u', hd₂⟩ := hOut2_m u hum
        obtain ⟨e_m, he_m, hpu, hpu'⟩ := hPatchCycM (u, u') hd₂
        exact ⟨u', e_m, (hCyc2_m (u, u') hd₂).1, (hCyc2_m (u, u') hd₂).2,
          (hCyc1_m e_m he_m).1, (hCyc1_m e_m he_m).2, hpu, hpu'⟩
      · obtain ⟨u', hd₂⟩ := hOut2_p u hup
        obtain ⟨e_p, he_p, hpu, hpu'⟩ := hPatchCycP (u, u') hd₂
        exact ⟨u', e_p, (hCyc2_p (u, u') hd₂).1, (hCyc2_p (u, u') hd₂).2,
          (hCyc1_p e_p he_p).1, (hCyc1_p e_p he_p).2, hpu, hpu'⟩
    obtain ⟨u', e₁, _, huu'_bdry, he₁_ne, he₁_bdry, hpu, hpu'⟩ := hExCoarseEdge
    let a : Fin C_ann.card := min e₁.1 e₁.2
    let b : Fin C_ann.card := max e₁.1 e₁.2
    have hab : a < b := by
      rcases lt_or_gt_of_ne he₁_ne with hlt | hgt
      · dsimp only [a, b]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact hlt
      · dsimp only [a, b]
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        exact hgt
    have hab_pair : ({a, b} : Finset (Fin C_ann.card)) = {e₁.1, e₁.2} := by
      rcases lt_or_gt_of_ne he₁_ne with hlt | hgt
      · dsimp only [a, b]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · dsimp only [a, b]
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), Finset.pair_comm]
    have hab_bdry : ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std :=
      hab_pair ▸ he₁_bdry
    have hab_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann := by
      have hlen1 := (hBdryEdgeLenOne (Finset.card_pair (ne_of_lt hab))).mp hab_bdry
      obtain ⟨s₀, hs₀, _⟩ := hLenOneMem hlen1
      rw [List.mem_filter, decide_eq_true_eq] at hs₀
      rcases List.mem_map.mp hs₀.1 with ⟨σ₀, hσ₀, rfl⟩
      rcases hTriSubDirEdge (ne_of_lt hab) hs₀.2 with h1 | h2
      · exact Or.inl (List.mem_flatMap.mpr ⟨σ₀, hσ₀, h1⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨σ₀, hσ₀, h2⟩)
    have huu'_edge : ({u, u'} : Finset (Fin N₂)) ∈ surf2Edges N₂ F₂_std :=
      (Finset.mem_filter.mp huu'_bdry).1
    have hEdgeOnChain := (hChSpec a b hab_dir).2.2.2.2.2.2
    obtain ⟨k, hk, heq_seg⟩ := hEdgeOnChain {u, u'} huu'_edge (by
      intro q hq
      rw [hab_pair]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hpu
      · exact hpu')
    refine ⟨a, b, k, hk, hab, hab_bdry, ?_⟩
    dsimp only
    rw [← heq_seg]
    exact Finset.mem_insert_self u {u'}

  
  have hvMapBdry : ∀ u : Fin N₂,
      (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ vMap u ∈ f') ↔
        (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) := by
    intro u
    constructor
    · rintro ⟨f', hf', hu_f'⟩
      rcases (hBdryIff f').mp hf' with hB0 | hB1 | hB2
      · rcases hB0 with ⟨f₁, hf_disj, _, rfl⟩
        rcases Finset.mem_image.mp hu_f' with ⟨v, _, hv_eq⟩
        exact absurd hv_eq (hemb_ne_vMap ⟨v.1, hf_disj v.1 v.2⟩ u)
      · rcases hB1 with ⟨w₀, w₁, hw₀, hw₁, a, u', _, hf₁, hu'_a, rfl⟩
        change vMap u ∈ ({emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u'} :
          Finset (Fin (fc1tpzNOut C_ann + N₂))) at hu_f'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f'
        rcases hu_f' with h0 | h1 | huu'
        · exact absurd h0.symm (hemb_ne_vMap ⟨w₀, hw₀⟩ u)
        · exact absurd h1.symm (hemb_ne_vMap ⟨w₁, hw₁⟩ u)
        · have hu_eq : u = u' := hvMap_inj huu'
          subst hu_eq
          have ha_cyc : a ∈ cyc_m ∨ a ∈ cyc_p := by
            by_contra hnot
            rw [not_or] at hnot
            exact hIntAnnNotBdry a hnot.1 hnot.2 {w₀, w₁, vAnn a} hf₁
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact hCornerToCyc2 a u ha_cyc hu'_a
      · rcases hB2 with ⟨w, hw, a, b, k, hk, hab, hf₁, rfl⟩
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        change vMap u ∈ ({emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)} :
          Finset (Fin (fc1tpzNOut C_ann + N₂))) at hu_f'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f'
        rcases hu_f' with h0 | hk0 | hk1
        · exact absurd h0.symm (hemb_ne_vMap ⟨w, hw⟩ u)
        · have hu_eq : u = ch[k]'(Nat.lt_of_succ_lt hk) := hvMap_inj hk0
          have hab_bdry : ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std :=
            (hK1EdgeIff a b (ne_of_lt hab)).mp ⟨w, hw, hf₁⟩
          rw [hu_eq]
          exact hChToCyc2 a b hab hab_bdry k hk _ (Finset.mem_insert_self _ _)
        · have hu_eq : u = ch[k + 1]'hk := hvMap_inj hk1
          have hab_bdry : ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std :=
            (hK1EdgeIff a b (ne_of_lt hab)).mp ⟨w, hw, hf₁⟩
          rw [hu_eq]
          exact hChToCyc2 a b hab hab_bdry k hk _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro hu_cyc
      obtain ⟨a, b, k, hk, hab, hab_bdry, hu_seg⟩ := hCyc2ToCh u hu_cyc
      obtain ⟨w, hw, hf₁⟩ := (hK1EdgeIff a b (ne_of_lt hab)).mpr hab_bdry
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      let f' : Finset (Fin K'.n) :=
        {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryIff f').mpr (Or.inr (Or.inr ⟨w, hw, a, b, k, hk, hab, hf₁, rfl⟩))
      refine ⟨f', hf'_bdry, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_seg
      rcases hu_seg with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

  exact ⟨hBdryCarr, hEmbBdry, hvMapBdry⟩


theorem cut2epz_tet_nodup_oriented_faces_and_bdry_iff : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch
  have hEmit :=
    cut2epzb_emit_branches_tet_nodup_and_verts W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch
  have hLoc :=
    cut2epzb_local_tet_orient_and_face_filters W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hEmit
  obtain ⟨hMult, hOri, hBdryIff⟩ :=
    cut2epzb_global_face_mult_orient_and_bdry_iff W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hEmit hLoc
  obtain ⟨hBdryCarr, hEmbBdry, hvMapBdry⟩ :=
    cut2epzb_bdry_carrier_image_and_bdry_verts_iff W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hEmit hBdryIff
  exact ⟨hEmit.1, hEmit.2.1, hEmit.2.2.1, hEmit.2.2.2.1,
    hMult, hOri, hBdryIff, hBdryCarr, hEmbBdry, hvMapBdry⟩


theorem cut2epzl_bdry_closed_star_fullness : (∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) →
    ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ v : Fin K'.n,
         (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v ∈ f') →
         K'.closedStar v ∩ K'.bdryCarrier =
           {w' : Fin K'.n → ℝ | ∃ f' : Finset (Fin K'.n),
             K'.isBdryFace f' ∧ v ∈ f' ∧ w' ∈ zhSimplexCarrier K'.n f'}) :=
by
  intro hFull W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hCarr hBase
  dsimp only
  rcases hPrep with ⟨hSlice, _, _, hC_sub_X0, _, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, hSurfBdrySpec, _, hCompIso, _⟩
  rcases hSlice with ⟨_, _, _, _, _, hFC1_K₁,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hEdgeFull, _⟩
  have hFull_K₁ := hFull K₁ hFC1_K₁
  have hCard4_K₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K₁.2.2.1
  have hSurfNoBdry : ∀ f ∈ fc1SurfTris K₁ X₀_1, ¬ K₁.isBdryFace f :=
    fun f hf => (hSurfBdrySpec f hf).1
  rcases hRef with ⟨hOriAnn2, _, _, hCornerUniq, hTriDet, hChainEx, _⟩
  have hSurfVerts2 : surf2Verts N₂ (tris₂.map dTriFinset) = Finset.univ :=
    hOriAnn2.2.2.2.2.1
  rcases hCarr with ⟨_, _, _, hEmitSpec⟩
  rcases hBase with ⟨_, _, hCard4_K', _, _, _, hBdryFace_iff, hPi_bdry, _⟩
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vec := fc1tpzVertVec C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hvAnn_inj : Function.Injective vAnn := by
    intro i j h
    exact C_ann.equivFin.symm.injective (Subtype.ext h)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvMap_inj : Function.Injective vMap := by
    intro u₁ u₂ h
    have hval := congrArg Fin.val h
    simp only [vMap, fc1tpzVMap, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ h
    have heq_fin := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ h
    have heq := (fc1tpzOutFinset C_ann).equivFin.injective heq_fin
    exact Subtype.ext (Subtype.mk.inj heq)
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      emb_out x ≠ vMap u := by
    intro x u h
    have hval := congrArg Fin.val h
    have h1 : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have h2 : (vMap u).val = fc1tpzNOut C_ann + u.val := Fin.val_natAdd (fc1tpzNOut C_ann) u
    omega
  have hVertCases : ∀ q : Fin K'.n,
      (∃ x : {w : Fin K₁.n // w ∉ C_ann}, q = emb_out x) ∨ (∃ u : Fin N₂, q = vMap u) := by
    refine @Fin.addCases (fc1tpzNOut C_ann) N₂
      (fun q : Fin K'.n =>
        (∃ x : {w : Fin K₁.n // w ∉ C_ann}, q = emb_out x) ∨ (∃ u : Fin N₂, q = vMap u)) ?_ ?_
    · intro j
      let y := (fc1tpzOutFinset C_ann).equivFin.symm j
      let x : {w : Fin K₁.n // w ∉ C_ann} := ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩
      left
      refine ⟨x, ?_⟩
      dsimp only [emb_out, fc1tpzEmbOut, x]
      congr 1
      have hy_eq : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, (Finset.mem_sdiff.mp y.2).2⟩⟩ :
          ↥(fc1tpzOutFinset C_ann)) = y := Subtype.ext rfl
      rw [hy_eq]
      exact ((fc1tpzOutFinset C_ann).equivFin.apply_symm_apply j).symm
    · intro u
      exact Or.inr ⟨u, rfl⟩
  have hSingle_mem : ∀ {m : ℕ} (S : Finset (Fin m)) (q : Fin m),
      q ∈ S → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m S := by
    intro m S q hq
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = q <;> simp [Pi.single, h]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq
        exact Pi.single_eq_of_ne hiq 1
      · intro hq_not
        exact absurd (Finset.mem_univ q) hq_not
    · intro i hi_not
      have hiq : i ≠ q := fun h => hi_not (h ▸ hq)
      exact Pi.single_eq_of_ne hiq 1
  have hSurfUnit : ∀ u : Fin N₂,
      (∀ i : Fin C_ann.card, 0 ≤ ι_surf (Pi.single u 1) i) ∧
      ∑ i : Fin C_ann.card, ι_surf (Pi.single u 1) i = 1 := by
    intro u
    have hu_mem : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
      rw [hSurfVerts2]; exact Finset.mem_univ u
    rcases Finset.mem_filter.mp hu_mem with ⟨_, f, hf_mem, hu_f⟩
    rcases List.mem_map.mp hf_mem with ⟨τ, hτ_mem, rfl⟩
    obtain ⟨σ, _, hu_σ, _⟩ := hTriDet τ hτ_mem
    have h_carr := hu_σ u hu_f
    exact ⟨h_carr.1, h_carr.2.1⟩
  have hvec_out : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, vec (emb_out x) = Pi.single x.1 (1 : ℝ) := by
    intro x
    dsimp only [vec, fc1tpzVertVec, emb_out, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.addCases_left]
    rw [(fc1tpzOutFinset C_ann).equivFin.symm_apply_apply]
  have hvec_in_vAnn : ∀ (u : Fin N₂) (a : Fin C_ann.card),
      vec (vMap u) (vAnn a) = ι_surf (Pi.single u 1) a := by
    intro u a
    have hv_eq : vec (vMap u) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
      dsimp only [vec, fc1tpzVertVec, vMap, fc1tpzVMap]
      exact Fin.addCases_right u
    rw [hv_eq]
    dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_apply, Finset.sum_eq_single a]
    · simp [Pi.smul_apply, vAnn]
    · intro b _ hba
      have hne : vAnn a ≠ vAnn b := fun h => hba (hvAnn_inj h.symm)
      simp [Pi.smul_apply, vAnn, Pi.single_eq_of_ne hne]
    · intro ha_not
      exact absurd (Finset.mem_univ a) ha_not
  have hvec_nonneg : ∀ (q : Fin K'.n) (i : Fin K₁.n), 0 ≤ vec q i := by
    intro q i
    rcases hVertCases q with ⟨x, rfl⟩ | ⟨u, rfl⟩
    · rw [hvec_out x]
      by_cases h : i = x.1 <;> simp [Pi.single, h]
    · have hv_eq : vec (vMap u) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
        dsimp only [vec, fc1tpzVertVec, vMap, fc1tpzVMap]
        exact Fin.addCases_right u
      rw [hv_eq]
      dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg ((hSurfUnit u).1 a) ?_
      by_cases h : i = (C_ann.equivFin.symm a).1 <;> simp [Pi.single, h]
  have hPi_single : ∀ q : Fin K'.n, π (Pi.single q (1 : ℝ)) = vec q := by
    intro q
    dsimp only [K', cut2epzMan] at q
    dsimp only [π, fc1tpzPi, vec]
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hPi_apply : ∀ (w' : Fin K'.n → ℝ) (i : Fin K₁.n),
      π w' i = ∑ q : Fin K'.n, w' q * vec q i := by
    intro w' i
    dsimp only [K', cut2epzMan] at w' ⊢
    dsimp only [π, fc1tpzPi, vec]
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
  have hAnnDirEdge : ∀ t ∈ K₁.tets, ∀ x y : Fin C_ann.card,
      x ≠ y → vAnn x ∈ zhTetFinset t → vAnn y ∈ zhTetFinset t →
      ((x, y) ∈ combDirEdges tris_ann ∨ (y, x) ∈ combDirEdges tris_ann) := by
    intro t ht x y hxy hx_t hy_t
    have hvxy : vAnn x ≠ vAnn y := fun h => hxy (hvAnn_inj h)
    let e_xy : Finset (Fin K₁.n) := {vAnn x, vAnn y}
    have he_card : e_xy.card = 2 := Finset.card_pair hvxy
    have he_sub_C : e_xy ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvAnn_mem x
      · rw [Finset.mem_singleton.mp hz']; exact hvAnn_mem y
    have he_sub_X0 : e_xy ⊆ X₀_1 := Finset.Subset.trans he_sub_C hC_sub_X0
    have he_sub_t : e_xy ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_t
      · rw [Finset.mem_singleton.mp hz']; exact hy_t
    have he_surf : e_xy ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeFull e_xy he_card he_sub_X0 ⟨t, ht, he_sub_t⟩
    rcases Finset.mem_filter.mp he_surf with ⟨_, _, f_s, hf_s, he_sub_fs⟩
    rcases List.mem_filter.mp hf_s with ⟨hf_s_pow, hf_s_ex_b⟩
    have hf_s_sub_X0 : f_s ⊆ X₀_1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_s_pow)).1
    obtain ⟨t_s, ht_s, hf_s_sub_ts⟩ := of_decide_eq_true hf_s_ex_b
    have hvx_fs : vAnn x ∈ f_s := he_sub_fs (Finset.mem_insert_self _ _)
    have hvy_fs : vAnn y ∈ f_s :=
      he_sub_fs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hts_inter_ne : (zhTetFinset t_s ∩ C_ann).Nonempty :=
      ⟨vAnn x, Finset.mem_inter.mpr ⟨hf_s_sub_ts hvx_fs, hvAnn_mem x⟩⟩
    have hIso_ts := hCompIso t_s ht_s hts_inter_ne
    have hf_s_sub_C : f_s ⊆ C_ann := by
      intro z hz
      have hz_inter : z ∈ zhTetFinset t_s ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_s_sub_ts hz, hf_s_sub_X0 hz⟩
      rw [hIso_ts] at hz_inter
      exact (Finset.mem_inter.mp hz_inter).2
    have hf_s_ann : f_s ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf_s, decide_eq_true hf_s_sub_C⟩
    obtain ⟨σ, hσ_mem, hf_s_eq⟩ := (hF_ann_iff f_s).mp hf_s_ann
    have hx_in : vAnn x ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_s_eq ▸ hvx_fs
    have hy_in : vAnn y ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_s_eq ▸ hvy_fs
    have hx_cases : x = σ.1 ∨ x = σ.2.1 ∨ x = σ.2.2 := by
      rcases Finset.mem_insert.mp hx_in with h1 | h2
      · exact Or.inl (hvAnn_inj h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact Or.inr (Or.inl (hvAnn_inj h3))
        · exact Or.inr (Or.inr (hvAnn_inj (Finset.mem_singleton.mp h4)))
    have hy_cases : y = σ.1 ∨ y = σ.2.1 ∨ y = σ.2.2 := by
      rcases Finset.mem_insert.mp hy_in with h1 | h2
      · exact Or.inl (hvAnn_inj h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact Or.inr (Or.inl (hvAnn_inj h3))
        · exact Or.inr (Or.inr (hvAnn_inj (Finset.mem_singleton.mp h4)))
    rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hxy
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hxy
  have hChainConsec : ∀ t₁ ∈ K₁.tets,
      ∀ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
      (zhTetFinset t').card = 4 →
      zhTetFinset t' \ C'₂ =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) →
      ∀ a b : Fin C_ann.card, a < b →
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
        ∀ U_Q : Finset (Fin N₂),
          (∀ u ∈ U_Q, vMap u ∈ zhTetFinset t') →
          (∀ u ∈ U_Q, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
          ∃ (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
            let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            U_Q ⊆ {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
    intro t₁ ht₁ t' ht'_emit hCard4_t' hOff a b hab_lt hab_dir U_Q hUQ_tet hUQ_seg
    have hPiSingle_propDec : ∀ {m : ℕ} (u : Fin m) (r : ℝ),
        @Pi.single (Fin m) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) u r =
          Pi.single u r := by
      intro m u r; ext j; by_cases h : j = u <;> simp [Pi.single, h]
    have hPair_propDec : ∀ {m : ℕ} (x y : Fin m),
        @Insert.insert (Fin m) (Finset (Fin m))
          (@Finset.instInsert (Fin m) (fun p q => Classical.propDecidable (p = q))) x {y} =
          {x, y} := by
      intro m x y; ext z; simp [Finset.mem_insert]
    have hPairSum : ∀ (x y : Fin C_ann.card), x ≠ y →
        ∀ p ∈ zhSimplexCarrier C_ann.card {x, y}, p x + p y = 1 := by
      intro x y hxy p hp
      have hsub : ∑ j ∈ ({x, y} : Finset (Fin C_ann.card)), p j = ∑ j : Fin C_ann.card, p j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp.2.2 j hj)
      rw [Finset.sum_pair hxy, hp.2.1] at hsub
      exact hsub
    have hChCanSpec : ∀ (x y : Fin C_ann.card),
        ((x, y) ∈ combDirEdges tris_ann ∨ (y, x) ∈ combDirEdges tris_ann) →
        let ch := cut2epzChCan tris_ann tris₂ ι_surf x y
        2 ≤ ch.length ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) y <
            ι_surf (Pi.single (ch[k + 1]'hk) 1) y) ∧
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
      intro x y hxy_dir
      let P_prop : List (Fin N₂) → Prop :=
        letI := Classical.propDecidable
        let F₂_std := tris₂.map dTriFinset
        fun ch =>
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single x 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single y 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
            ((x, y) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y} ↔ u ∈ ch) ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})
      let P_std : List (Fin N₂) → Prop := fun ch =>
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single x 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single y 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
          ((x, y) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {x, y}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})
      have hP_iff : ∀ ch : List (Fin N₂), P_prop ch ↔ P_std ch := by
        intro ch
        dsimp only [P_prop, P_std]
        simp only [hPiSingle_propDec, hPair_propDec]
      obtain ⟨ch₀, hch₀⟩ := hChainEx x y hxy_dir
      have hex_prop : ∃ ch : List (Fin N₂), P_prop ch := ⟨ch₀, (hP_iff ch₀).mpr hch₀⟩
      have hDef : cut2epzChCan tris_ann tris₂ ι_surf x y = Classical.choose hex_prop := by
        simp only [cut2epzChCan, P_prop, hex_prop, ↓reduceDIte]
      have hSpec : P_std (cut2epzChCan tris_ann tris₂ ι_surf x y) := by
        rw [hDef]
        exact (hP_iff _).mp (Classical.choose_spec hex_prop)
      exact ⟨hSpec.1, fun k hk => (hSpec.2.2.2.2.1 k hk).1, hSpec.2.2.2.2.2.1, hSpec.2.2.2.2.2.2⟩
    obtain ⟨hch_len, _, hch_mem, hch_edge⟩ := hChCanSpec a b hab_dir
    set ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    by_cases hcard0 : U_Q.card = 0
    · rw [Finset.card_eq_zero.mp hcard0]
      exact ⟨0, by omega, Finset.empty_subset _⟩
    · by_cases hcard1 : U_Q.card = 1
      · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hu₀_mem : u₀ ∈ U_Q := hu₀_eq ▸ Finset.mem_singleton_self u₀
        have hu₀_ch : u₀ ∈ ch := (hch_mem u₀).mp (hUQ_seg u₀ hu₀_mem)
        obtain ⟨idx, hidx, hget_idx⟩ := List.mem_iff_getElem.mp hu₀_ch
        let k := min idx (ch.length - 2)
        have hk : k + 1 < ch.length := by dsimp only [k]; omega
        refine ⟨k, hk, ?_⟩
        rw [hu₀_eq, Finset.singleton_subset_iff]
        by_cases hle : idx ≤ ch.length - 2
        · have hk_eq : idx = k := (Nat.min_eq_left hle).symm
          apply Finset.mem_insert.mpr
          left
          simp only [← hget_idx, hk_eq]
        · have hk_eq : k = ch.length - 2 := Nat.min_eq_right (by omega)
          have hidx_eq : idx = k + 1 := by omega
          apply Finset.mem_insert.mpr
          right
          simp only [Finset.mem_singleton, ← hget_idx, hidx_eq]
      · have hcard_ge2 : 2 ≤ U_Q.card := by omega
        have hUQ_img_sub : U_Q.image vMap ⊆ zhTetFinset t' ∩ C'₂ := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
          exact Finset.mem_inter.mpr ⟨hUQ_tet u hu, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩
        have hInter_t'_ge2 : 2 ≤ (zhTetFinset t' ∩ C'₂).card := by
          calc 2 ≤ U_Q.card := hcard_ge2
            _ = (U_Q.image vMap).card := (Finset.card_image_of_injective U_Q hvMap_inj).symm
            _ ≤ (zhTetFinset t' ∩ C'₂).card := Finset.card_le_card hUQ_img_sub
        have hOff_inj : Function.Injective
            (fun x : ↥(zhTetFinset t₁ \ C_ann) => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
          intro x₁ x₂ h
          exact Subtype.ext (Subtype.mk.inj (hemb_inj h))
        have hSdiff_eq : (zhTetFinset t' \ C'₂).card = (zhTetFinset t₁ \ C_ann).card := by
          rw [hOff, Finset.card_image_of_injective _ hOff_inj, Finset.card_attach]
        have hSum_t' := Finset.card_sdiff_add_card_inter (zhTetFinset t') C'₂
        have hSum_t₁ := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
        have hCard4_t1 := hCard4_K₁ t₁ ht₁
        have hInter_t1_ge2 : 2 ≤ (zhTetFinset t₁ ∩ C_ann).card := by omega
        let inC : List (Fin C_ann.card) :=
          letI := Classical.propDecidable
          (List.finRange C_ann.card).filter (fun i =>
            decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
        let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
          letI := Classical.propDecidable
          (List.finRange K₁.n).filterMap (fun w =>
            if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
        have hinC_len : 2 ≤ inC.length := by
          let φ : ↥(zhTetFinset t₁ ∩ C_ann) → Fin C_ann.card :=
            fun z => C_ann.equivFin ⟨z.1, (Finset.mem_inter.mp z.2).2⟩
          have hφ_inj : Function.Injective φ := by
            intro z₁ z₂ h
            exact Subtype.ext (Subtype.mk.inj (C_ann.equivFin.injective h))
          have hφ_sub : (zhTetFinset t₁ ∩ C_ann).attach.image φ ⊆ inC.toFinset := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨z, _, rfl⟩
            rw [List.mem_toFinset]
            dsimp only [inC, φ]
            refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
            rw [C_ann.equivFin.symm_apply_apply]
            exact @decide_eq_true _ (Classical.propDecidable _) (Finset.mem_inter.mp z.2).1
          calc 2 ≤ (zhTetFinset t₁ ∩ C_ann).card := hInter_t1_ge2
            _ = (zhTetFinset t₁ ∩ C_ann).attach.card := Finset.card_attach.symm
            _ = ((zhTetFinset t₁ ∩ C_ann).attach.image φ).card :=
                (Finset.card_image_of_injective _ hφ_inj).symm
            _ ≤ inC.toFinset.card := Finset.card_le_card hφ_sub
            _ ≤ inC.length := List.toFinset_card_le inC
        have hinC_pw : inC.Pairwise (· < ·) :=
          (List.pairwise_lt_finRange C_ann.card).filter _
        unfold cut2epzEmitTet at ht'_emit
        dsimp only at ht'_emit
        rw [show (letI := Classical.propDecidable
            (List.finRange C_ann.card).filter (fun i =>
              decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC from rfl,
          show (letI := Classical.propDecidable
            (List.finRange K₁.n).filterMap (fun w =>
              if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) = outC
            from rfl] at ht'_emit
        rcases h_inC : inC with _ | ⟨a', _ | ⟨b', _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
        · rw [h_inC] at hinC_len; simp at hinC_len
        · rw [h_inC] at hinC_len; simp at hinC_len
        · rcases h_outC : outC with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, tl_out⟩⟩⟩
          · rw [h_inC, h_outC] at ht'_emit; simp at ht'_emit
          · rw [h_inC, h_outC] at ht'_emit; simp at ht'_emit
          · rw [h_inC, h_outC] at ht'_emit
            dsimp only at ht'_emit
            have ha'_mem : a' ∈ inC := by rw [h_inC]; simp
            have hb'_mem : b' ∈ inC := by rw [h_inC]; simp
            have hva'_t1 : vAnn a' ∈ zhTetFinset t₁ :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha'_mem).2
            have hvb'_t1 : vAnn b' ∈ zhTetFinset t₁ :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb'_mem).2
            rw [h_inC] at hinC_pw
            have ha'b'_lt : a' < b' := (List.pairwise_cons.mp hinC_pw).1 b' (by simp)
            have ha'b'_dir : (a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann :=
              hAnnDirEdge t₁ ht₁ a' b' (ne_of_lt ha'b'_lt) hva'_t1 hvb'_t1
            obtain ⟨hch'_len, hch'_step, hch'_mem, _⟩ := hChCanSpec a' b' ha'b'_dir
            let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
            rcases List.mem_map.mp ht'_emit with ⟨r, _, ht'_eq⟩
            have hr1 : r.val + 1 < ch'.length := Nat.add_lt_of_lt_sub r.isLt
            have hr0 : r.val < ch'.length := Nat.lt_of_succ_lt hr1
            let u₀ := ch'[r.val]'hr0
            let u₁ := ch'[r.val + 1]'hr1
            have hUQ_sub_pair : U_Q ⊆ {u₀, u₁} := by
              intro u hu
              have hv_in : vMap u ∈ zhTetFinset t' := hUQ_tet u hu
              rw [← ht'_eq] at hv_in
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with h1 | h2 | h3 | h4
              · exact absurd h1.symm (hemb_ne_vMap _ u)
              · exact absurd h2.symm (hemb_ne_vMap _ u)
              · exact Finset.mem_insert.mpr (Or.inl (hvMap_inj h3))
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hvMap_inj h4)))
            have hpair_le2 : ({u₀, u₁} : Finset (Fin N₂)).card ≤ 2 := Finset.card_le_two
            have hUQ_eq_pair : U_Q = {u₀, u₁} :=
              Finset.eq_of_subset_of_card_le hUQ_sub_pair (by omega)
            have hu₀_UQ : u₀ ∈ U_Q := hUQ_eq_pair ▸ Finset.mem_insert_self u₀ {u₁}
            have hu₁_UQ : u₁ ∈ U_Q :=
              hUQ_eq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
            let p₀ := ι_surf (Pi.single u₀ 1)
            let p₁ := ι_surf (Pi.single u₁ 1)
            have hp₀_a'b' : p₀ ∈ zhSimplexCarrier C_ann.card {a', b'} :=
              (hch'_mem u₀).mpr (List.getElem_mem hr0)
            have hp₁_a'b' : p₁ ∈ zhSimplexCarrier C_ann.card {a', b'} :=
              (hch'_mem u₁).mpr (List.getElem_mem hr1)
            have hp₀_ab : p₀ ∈ zhSimplexCarrier C_ann.card {a, b} := hUQ_seg u₀ hu₀_UQ
            have hp₁_ab : p₁ ∈ zhSimplexCarrier C_ann.card {a, b} := hUQ_seg u₁ hu₁_UQ
            have hstep_b' : p₀ b' < p₁ b' := hch'_step r.val hr1
            have hp₁_b'_pos : 0 < p₁ b' := lt_of_le_of_lt (hp₀_a'b'.1 b') hstep_b'
            have hb'_in_ab : b' ∈ ({a, b} : Finset (Fin C_ann.card)) := by
              by_contra hnb'
              linarith [hp₁_ab.2.2 b' hnb']
            have hsum₀ : p₀ a' + p₀ b' = 1 := hPairSum a' b' (ne_of_lt ha'b'_lt) p₀ hp₀_a'b'
            have hsum₁ : p₁ a' + p₁ b' = 1 := hPairSum a' b' (ne_of_lt ha'b'_lt) p₁ hp₁_a'b'
            have hp₀_a'_pos : 0 < p₀ a' := by linarith [hp₁_a'b'.1 a']
            have ha'_in_ab : a' ∈ ({a, b} : Finset (Fin C_ann.card)) := by
              by_contra hna'
              linarith [hp₀_ab.2.2 a' hna']
            have ha'_cases : a' = a ∨ a' = b := by
              rcases Finset.mem_insert.mp ha'_in_ab with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Finset.mem_singleton.mp h2)
            have hb'_cases : b' = a ∨ b' = b := by
              rcases Finset.mem_insert.mp hb'_in_ab with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Finset.mem_singleton.mp h2)
            have hab_eq : a' = a ∧ b' = b := by
              rcases ha'_cases with rfl | rfl <;> rcases hb'_cases with rfl | rfl
              · exfalso; exact lt_irrefl _ ha'b'_lt
              · exact ⟨rfl, rfl⟩
              · exfalso; exact lt_asymm hab_lt ha'b'_lt
              · exfalso; exact lt_irrefl _ ha'b'_lt
            rcases hab_eq with ⟨rfl, rfl⟩
            exact ⟨r.val, hr1, hUQ_sub_pair⟩
          · rw [h_inC, h_outC] at ht'_emit; simp at ht'_emit
        · rcases h_outC : outC with _ | ⟨w, _ | ⟨w₂, tl_out⟩⟩
          · rw [h_inC, h_outC] at ht'_emit; simp at ht'_emit
          · rw [h_inC, h_outC] at ht'_emit
            dsimp only at ht'_emit
            cases hfind : tris_ann.find? (fun σ =>
              @decide (dTriFinset σ =
                @Insert.insert (Fin C_ann.card) (Finset (Fin C_ann.card))
                  (@Finset.instInsert (Fin C_ann.card)
                    (fun p q => Classical.propDecidable (p = q))) a'
                  (@Insert.insert (Fin C_ann.card) (Finset (Fin C_ann.card))
                    (@Finset.instInsert (Fin C_ann.card)
                      (fun p q => Classical.propDecidable (p = q))) b' {i₂}))
                (Classical.propDecidable _)) with
            | none =>
                rw [hfind] at ht'_emit; simp at ht'_emit
            | some σ =>
                rw [hfind] at ht'_emit
                dsimp only at ht'_emit
                rcases List.mem_map.mp ht'_emit with ⟨τ, hτ_patch, ht'_eq⟩
                have hτ_tris₂ : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
                have hUQ_sub_τ : U_Q ⊆ dTriFinset τ := by
                  intro u hu
                  have hv_in : vMap u ∈ zhTetFinset t' := hUQ_tet u hu
                  rw [← ht'_eq] at hv_in
                  by_cases hpos : zhTetHasOrientedFace t₁
                      (C_ann.equivFin.symm σ.1).1 (C_ann.equivFin.symm σ.2.1).1
                      (C_ann.equivFin.symm σ.2.2).1 = true
                  · simp only [hpos, ↓reduceIte, zhTetFinset, Finset.mem_insert,
                      Finset.mem_singleton] at hv_in
                    rcases hv_in with h1 | h2 | h3 | h4
                    · exact absurd h1.symm (hemb_ne_vMap w u)
                    · simp [dTriFinset, hvMap_inj h2]
                    · simp [dTriFinset, hvMap_inj h3]
                    · simp [dTriFinset, hvMap_inj h4]
                  · simp only [hpos, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
                      Finset.mem_insert, Finset.mem_singleton] at hv_in
                    rcases hv_in with h1 | h2 | h3 | h4
                    · exact absurd h1.symm (hemb_ne_vMap w u)
                    · simp [dTriFinset, hvMap_inj h2]
                    · simp [dTriFinset, hvMap_inj h3]
                    · simp [dTriFinset, hvMap_inj h4]
                have hτ_card_le3 : (dTriFinset τ).card ≤ 3 := Finset.card_le_three
                have hUQ_le3 : U_Q.card ≤ 3 :=
                  le_trans (Finset.card_le_card hUQ_sub_τ) hτ_card_le3
                have hUQ_ne3 : U_Q.card ≠ 3 := by
                  intro hcard3
                  have hτ_eq : dTriFinset τ = U_Q :=
                    (Finset.eq_of_subset_of_card_le hUQ_sub_τ (by omega)).symm
                  have hτ1 : τ.1 ∈ U_Q := hτ_eq ▸ (by simp [dTriFinset])
                  have hτ2 : τ.2.1 ∈ U_Q := hτ_eq ▸ (by simp [dTriFinset])
                  have hτ3 : τ.2.2 ∈ U_Q := hτ_eq ▸ (by simp [dTriFinset])
                  let p₀ := ι_surf (Pi.single τ.1 1)
                  let p₁ := ι_surf (Pi.single τ.2.1 1)
                  let p₂ := ι_surf (Pi.single τ.2.2 1)
                  have hp₀ : p₀ ∈ zhSimplexCarrier C_ann.card {a, b} := hUQ_seg τ.1 hτ1
                  have hp₁ : p₁ ∈ zhSimplexCarrier C_ann.card {a, b} := hUQ_seg τ.2.1 hτ2
                  have hp₂ : p₂ ∈ zhSimplexCarrier C_ann.card {a, b} := hUQ_seg τ.2.2 hτ3
                  let c_slope : Fin C_ann.card → ℝ :=
                    fun j => if j = b then 1 else if j = a then -1 else 0
                  have hSlope : ∀ (p q : Fin C_ann.card → ℝ),
                      p ∈ zhSimplexCarrier C_ann.card {a, b} →
                      q ∈ zhSimplexCarrier C_ann.card {a, b} →
                      ∀ j : Fin C_ann.card, p j - q j = c_slope j * (p b - q b) := by
                    intro p q hp hq j
                    by_cases hjb : j = b
                    · rw [hjb]; simp only [c_slope, ↓reduceIte]; ring
                    · by_cases hja : j = a
                      · rw [hja]
                        have hab_ne : a ≠ b := ne_of_lt hab_lt
                        simp only [c_slope, hab_ne, ↓reduceIte]
                        have hsp := hPairSum a b hab_ne p hp
                        have hsq := hPairSum a b hab_ne q hq
                        linarith
                      · simp only [c_slope, hjb, hja, ↓reduceIte]
                        have hj_not : j ∉ ({a, b} : Finset (Fin C_ann.card)) := by
                          simp [hja, hjb]
                        rw [hp.2.2 j hj_not, hq.2.2 j hj_not]
                        ring
                  obtain ⟨σ', _, _, hdet_pos⟩ := hTriDet τ hτ_tris₂
                  dsimp only at hdet_pos
                  have hs11 := hSlope p₁ p₀ hp₁ hp₀ σ'.2.1
                  have hs12 := hSlope p₁ p₀ hp₁ hp₀ σ'.2.2
                  have hs21 := hSlope p₂ p₀ hp₂ hp₀ σ'.2.1
                  have hs22 := hSlope p₂ p₀ hp₂ hp₀ σ'.2.2
                  have hdet_zero : det2D (p₁ σ'.2.1 - p₀ σ'.2.1, p₁ σ'.2.2 - p₀ σ'.2.2)
                      (p₂ σ'.2.1 - p₀ σ'.2.1, p₂ σ'.2.2 - p₀ σ'.2.2) = 0 := by
                    dsimp only [det2D]
                    rw [hs11, hs12, hs21, hs22]
                    ring
                  linarith
                have hUQ_card2 : U_Q.card = 2 := by omega
                have hUQ_edge : U_Q ∈ surf2Edges N₂ (tris₂.map dTriFinset) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ U_Q, hUQ_card2,
                    dTriFinset τ, List.mem_map_of_mem hτ_tris₂, hUQ_sub_τ⟩
                obtain ⟨k, hk, hUQ_eq_seg⟩ := hch_edge U_Q hUQ_edge hUQ_seg
                exact ⟨k, hk, le_of_eq hUQ_eq_seg⟩
          · rw [h_inC, h_outC] at ht'_emit; simp at ht'_emit
        · rw [h_inC] at ht'_emit; simp at ht'_emit
  intro v hv_bdry
  ext w'
  constructor
  · rintro ⟨⟨t', ht', hv_t', hw'_t'⟩, hw'_bdry⟩
    obtain ⟨t₁, ht₁, ht'_emit, _, hOff, hπ_tet⟩ := hEmitSpec t' ht'
    have hvec_v_tet : vec v ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
      rw [← hPi_single v]
      exact hπ_tet ⟨Pi.single v 1, hSingle_mem (zhTetFinset t') v hv_t', rfl⟩
    let y := π w'
    have hy_tet : y ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      hπ_tet ⟨w', hw'_t', rfl⟩
    obtain ⟨f'₀, hf'₀_bdry, hv_f'₀⟩ := hv_bdry
    have hv_bdry_carr : Pi.single v (1 : ℝ) ∈ K'.bdryCarrier :=
      ⟨f'₀, hf'₀_bdry, hSingle_mem f'₀ v hv_f'₀⟩
    have hvec_v_bdry : vec v ∈ K₁.bdryCarrier := by
      rw [← hPi_bdry, ← hPi_single v]
      exact ⟨Pi.single v 1, hv_bdry_carr, rfl⟩
    have hy_bdry : y ∈ K₁.bdryCarrier := by
      dsimp only [y]
      rw [← hPi_bdry]
      exact ⟨w', hw'_bdry, rfl⟩
    obtain ⟨f_v, hf_v, hvec_fv⟩ := hvec_v_bdry
    obtain ⟨f_y, hf_y, hy_fy⟩ := hy_bdry
    let s₁ : Finset (Fin K₁.n) :=
      @Finset.filter _ (fun i : Fin K₁.n => 0 < vec v i ∨ 0 < y i)
        (Classical.decPred _) Finset.univ
    have hs₁_sub : s₁ ⊆ zhTetFinset t₁ := by
      intro i hi
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi with ⟨_, hpos⟩
      by_contra hi_not
      rcases hpos with hv_pos | hy_pos
      · linarith [hvec_v_tet.2.2 i hi_not]
      · linarith [hy_tet.2.2 i hi_not]
    have hs₁_ne : s₁.Nonempty := by
      have hsum_ne : ∑ i : Fin K₁.n, vec v i ≠ 0 := by rw [hvec_v_tet.2.1]; norm_num
      obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hi₀_pos : 0 < vec v i₀ := lt_of_le_of_ne (hvec_v_tet.1 i₀) (Ne.symm hi₀_ne)
      exact ⟨i₀, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ i₀, Or.inl hi₀_pos⟩⟩
    have hs₁_bdry : ∀ i ∈ s₁, ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ i ∈ f := by
      intro i hi
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi with ⟨_, hpos⟩
      rcases hpos with hv_pos | hy_pos
      · refine ⟨f_v, hf_v, ?_⟩
        by_contra hi_not
        linarith [hvec_fv.2.2 i hi_not]
      · refine ⟨f_y, hf_y, ?_⟩
        by_contra hi_not
        linarith [hy_fy.2.2 i hi_not]
    obtain ⟨_, f₁, hf₁_bdry, hs₁_sub_f₁⟩ := hFull_K₁ t₁ ht₁ s₁ hs₁_sub hs₁_ne hs₁_bdry
    have hf₁_lt3 : (f₁ ∩ C_ann).card < 3 := by
      have hle3 : (f₁ ∩ C_ann).card ≤ 3 :=
        hf₁_bdry.1 ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hge3
      have heq3 : (f₁ ∩ C_ann).card = 3 := by omega
      have hEq : f₁ ∩ C_ann = f₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hf₁_bdry.1]; omega)
      have hf₁_sub_C : f₁ ⊆ C_ann := hEq ▸ Finset.inter_subset_right
      have hf₁_sub_X0 : f₁ ⊆ X₀_1 := Finset.Subset.trans hf₁_sub_C hC_sub_X0
      have hlen_pos : 0 < (K₁.tets.filter (fun t => decide (f₁ ⊆ zhTetFinset t))).length := by
        rw [hf₁_bdry.2]; omega
      obtain ⟨t_f, htf_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      rcases List.mem_filter.mp htf_filt with ⟨ht_f, hf₁_sub_tf_b⟩
      have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 :=
        List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf₁_sub_X0, hf₁_bdry.1⟩),
           decide_eq_true ⟨t_f, ht_f, of_decide_eq_true hf₁_sub_tf_b⟩⟩
      exact hSurfNoBdry f₁ hf₁_surf hf₁_bdry
    have hCoord_f₁ : ∀ (q : Fin K'.n) (i : Fin K₁.n),
        (q = v ∨ 0 < w' q) → 0 < vec q i → i ∈ f₁ := by
      intro q i hq hvec_pos
      apply hs₁_sub_f₁
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, ?_⟩
      rcases hq with rfl | hw'_pos
      · exact Or.inl hvec_pos
      · right
        dsimp only [y]
        rw [hPi_apply]
        have hterm_pos : 0 < w' q * vec q i := mul_pos hw'_pos hvec_pos
        have hterm_le : w' q * vec q i ≤ ∑ z : Fin K'.n, w' z * vec z i :=
          Finset.single_le_sum (fun z _ => mul_nonneg (hw'_t'.1 z) (hvec_nonneg z i))
            (Finset.mem_univ q)
        linarith
    have hOut_f₁ : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
        (emb_out x = v ∨ 0 < w' (emb_out x)) → x.1 ∈ f₁ := by
      intro x hx_Q
      refine hCoord_f₁ (emb_out x) x.1 hx_Q ?_
      rw [hvec_out x]
      simp
    have hIn_f₁ : ∀ u : Fin N₂,
        (vMap u = v ∨ 0 < w' (vMap u)) →
        ∀ a : Fin C_ann.card, 0 < ι_surf (Pi.single u 1) a → vAnn a ∈ f₁ := by
      intro u hu_Q a ha_pos
      refine hCoord_f₁ (vMap u) (vAnn a) hu_Q ?_
      rw [hvec_in_vAnn u a]
      exact ha_pos
    suffices hExFace : ∃ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ∧ ∀ q : Fin K'.n, (q = v ∨ 0 < w' q) → q ∈ f' by
      obtain ⟨f', hf'_bdry, hQ_sub⟩ := hExFace
      refine ⟨f', hf'_bdry, hQ_sub v (Or.inl rfl), hw'_t'.1, hw'_t'.2.1, ?_⟩
      intro q hq_not
      have hnot_pos : ¬ (0 < w' q) := fun hpos => hq_not (hQ_sub q (Or.inr hpos))
      linarith [hw'_t'.1 q]
    have hSum_f₁ := Finset.card_sdiff_add_card_inter f₁ C_ann
    have hf₁_card3 := hf₁_bdry.1
    have hc_cases : (f₁ ∩ C_ann).card = 0 ∨ (f₁ ∩ C_ann).card = 1 ∨ (f₁ ∩ C_ann).card = 2 := by
      omega
    rcases hc_cases with hc0 | hc1 | hc2
    · have hf_disj : ∀ z ∈ f₁, z ∉ C_ann := by
        intro z hz hzC
        have hmem : z ∈ f₁ ∩ C_ann := Finset.mem_inter.mpr ⟨hz, hzC⟩
        rw [Finset.card_eq_zero.mp hc0] at hmem
        exact Finset.notMem_empty z hmem
      let f' : Finset (Fin K'.n) := f₁.attach.image (fun z => emb_out ⟨z.1, hf_disj z.1 z.2⟩)
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryFace_iff f').mpr (Or.inl ⟨f₁, hf_disj, hf₁_bdry, rfl⟩)
      refine ⟨f', hf'_bdry, ?_⟩
      intro q hq
      rcases hVertCases q with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · have hx_f₁ : x.1 ∈ f₁ := hOut_f₁ x hq
        have hx_sub : (⟨x.1, hf_disj x.1 hx_f₁⟩ : {w : Fin K₁.n // w ∉ C_ann}) = x :=
          Subtype.ext rfl
        rw [← hx_sub]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach f₁ ⟨x.1, hx_f₁⟩)
      · exfalso
        have hsum_ne : ∑ a : Fin C_ann.card, ι_surf (Pi.single u 1) a ≠ 0 := by
          rw [(hSurfUnit u).2]; norm_num
        obtain ⟨a₀, _, ha₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have ha₀_pos : 0 < ι_surf (Pi.single u 1) a₀ :=
          lt_of_le_of_ne ((hSurfUnit u).1 a₀) (Ne.symm ha₀_ne)
        exact hf_disj (vAnn a₀) (hIn_f₁ u hq a₀ ha₀_pos) (hvAnn_mem a₀)
    · have hsdiff_card2 : (f₁ \ C_ann).card = 2 := by omega
      obtain ⟨w₀, w₁, hw01, h_sdiff⟩ := Finset.card_eq_two.mp hsdiff_card2
      have hw₀_sd : w₀ ∈ f₁ \ C_ann := h_sdiff ▸ Finset.mem_insert_self w₀ {w₁}
      have hw₁_sd : w₁ ∈ f₁ \ C_ann :=
        h_sdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
      have hw₀ : w₀ ∉ C_ann := (Finset.mem_sdiff.mp hw₀_sd).2
      have hw₁ : w₁ ∉ C_ann := (Finset.mem_sdiff.mp hw₁_sd).2
      obtain ⟨c₀, h_inter⟩ := Finset.card_eq_one.mp hc1
      have hc₀_in : c₀ ∈ f₁ ∩ C_ann := h_inter ▸ Finset.mem_singleton_self c₀
      have hc₀_C : c₀ ∈ C_ann := (Finset.mem_inter.mp hc₀_in).2
      let a : Fin C_ann.card := C_ann.equivFin ⟨c₀, hc₀_C⟩
      have hvAnn_a : vAnn a = c₀ := by
        dsimp only [vAnn, a]
        rw [C_ann.equivFin.symm_apply_apply]
      have hf₁_eq : f₁ = {w₀, w₁, vAnn a} := by
        rw [← Finset.sdiff_union_inter f₁ C_ann, h_sdiff, h_inter, ← hvAnn_a]
        ext z
        simp [Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨u_a, hu_a, hu_a_uniq⟩ := hCornerUniq a
      let f' : Finset (Fin K'.n) := {emb_out ⟨w₀, hw₀⟩, emb_out ⟨w₁, hw₁⟩, vMap u_a}
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryFace_iff f').mpr
          (Or.inr (Or.inl ⟨w₀, w₁, hw₀, hw₁, a, u_a, hw01, hf₁_eq ▸ hf₁_bdry, hu_a, rfl⟩))
      refine ⟨f', hf'_bdry, ?_⟩
      intro q hq
      rcases hVertCases q with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · have hx_in : x.1 ∈ ({w₀, w₁, vAnn a} : Finset (Fin K₁.n)) := hf₁_eq ▸ hOut_f₁ x hq
        rcases Finset.mem_insert.mp hx_in with h1 | h2
        · have hx_eq : x = ⟨w₀, hw₀⟩ := Subtype.ext h1
          rw [hx_eq]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · have hx_eq : x = ⟨w₁, hw₁⟩ := Subtype.ext h3
            rw [hx_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exfalso
            exact x.2 (Finset.mem_singleton.mp h4 ▸ hvAnn_mem a)
      · have hzero_off : ∀ b : Fin C_ann.card, b ≠ a → ι_surf (Pi.single u 1) b = 0 := by
          intro b hba
          by_contra hne0
          have hpos : 0 < ι_surf (Pi.single u 1) b :=
            lt_of_le_of_ne ((hSurfUnit u).1 b) (Ne.symm hne0)
          have hvb_in : vAnn b ∈ ({w₀, w₁, vAnn a} : Finset (Fin K₁.n)) :=
            hf₁_eq ▸ hIn_f₁ u hq b hpos
          rcases Finset.mem_insert.mp hvb_in with h1 | h2
          · exact hw₀ (h1 ▸ hvAnn_mem b)
          · rcases Finset.mem_insert.mp h2 with h3 | h4
            · exact hw₁ (h3 ▸ hvAnn_mem b)
            · exact hba (hvAnn_inj (Finset.mem_singleton.mp h4))
        have hu_eq_single : ι_surf (Pi.single u 1) = Pi.single a 1 := by
          have hsum1 := (hSurfUnit u).2
          rw [Finset.sum_eq_single a (fun b _ hba => hzero_off b hba)
            (fun ha_not => absurd (Finset.mem_univ a) ha_not)] at hsum1
          ext b
          by_cases hba : b = a
          · subst hba; simp [hsum1]
          · rw [hzero_off b hba, Pi.single_eq_of_ne hba]
        have hu_eq_ua : u = u_a := hu_a_uniq u hu_eq_single
        rw [hu_eq_ua]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have hsdiff_card1 : (f₁ \ C_ann).card = 1 := by omega
      obtain ⟨w₀, h_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card1
      have hw₀_sd : w₀ ∈ f₁ \ C_ann := h_sdiff ▸ Finset.mem_singleton_self w₀
      have hw₀ : w₀ ∉ C_ann := (Finset.mem_sdiff.mp hw₀_sd).2
      obtain ⟨c₁_v, c₂_v, hc12, h_inter⟩ := Finset.card_eq_two.mp hc2
      have hc₁_in : c₁_v ∈ f₁ ∩ C_ann := h_inter ▸ Finset.mem_insert_self c₁_v {c₂_v}
      have hc₂_in : c₂_v ∈ f₁ ∩ C_ann :=
        h_inter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂_v)
      have hc₁_C : c₁_v ∈ C_ann := (Finset.mem_inter.mp hc₁_in).2
      have hc₂_C : c₂_v ∈ C_ann := (Finset.mem_inter.mp hc₂_in).2
      let i₁ : Fin C_ann.card := C_ann.equivFin ⟨c₁_v, hc₁_C⟩
      let i₂ : Fin C_ann.card := C_ann.equivFin ⟨c₂_v, hc₂_C⟩
      have hvAnn_i1 : vAnn i₁ = c₁_v := by
        dsimp only [vAnn, i₁]; rw [C_ann.equivFin.symm_apply_apply]
      have hvAnn_i2 : vAnn i₂ = c₂_v := by
        dsimp only [vAnn, i₂]; rw [C_ann.equivFin.symm_apply_apply]
      have hi12_ne : i₁ ≠ i₂ := fun h => hc12 (by rw [← hvAnn_i1, ← hvAnn_i2, h])
      let a : Fin C_ann.card := min i₁ i₂
      let b : Fin C_ann.card := max i₁ i₂
      have hab_lt : a < b := by
        dsimp only [a, b]
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · rwa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · exact absurd heq hi12_ne
        · rwa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      have hpair_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) = {c₁_v, c₂_v} := by
        dsimp only [a, b]
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hvAnn_i1, hvAnn_i2]
        · exact absurd heq hi12_ne
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hvAnn_i2, hvAnn_i1,
            Finset.pair_comm]
      have hf₁_eq : f₁ = {w₀, vAnn a, vAnn b} := by
        rw [← Finset.sdiff_union_inter f₁ C_ann, h_sdiff, h_inter, ← hpair_ab]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hlen_pos : 0 < (K₁.tets.filter (fun t => decide (f₁ ⊆ zhTetFinset t))).length := by
        rw [hf₁_bdry.2]; omega
      obtain ⟨t₁_b, htb_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      rcases List.mem_filter.mp htb_filt with ⟨ht₁_b, hf₁_sub_tb_b⟩
      have hf₁_sub_tb : f₁ ⊆ zhTetFinset t₁_b := of_decide_eq_true hf₁_sub_tb_b
      have hva_tb : vAnn a ∈ zhTetFinset t₁_b :=
        hf₁_sub_tb (hf₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hvb_tb : vAnn b ∈ zhTetFinset t₁_b :=
        hf₁_sub_tb (hf₁_eq ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hab_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
        hAnnDirEdge t₁_b ht₁_b a b (ne_of_lt hab_lt) hva_tb hvb_tb
      let U_Q : Finset (Fin N₂) :=
        @Finset.filter _ (fun u : Fin N₂ => vMap u = v ∨ 0 < w' (vMap u))
          (Classical.decPred _) Finset.univ
      have hUQ_tet : ∀ u ∈ U_Q, vMap u ∈ zhTetFinset t' := by
        intro u hu
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu with ⟨_, hq⟩
        rcases hq with h_eq | h_pos
        · exact h_eq ▸ hv_t'
        · by_contra hnot
          linarith [hw'_t'.2.2 (vMap u) hnot]
      have hUQ_seg : ∀ u ∈ U_Q, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} := by
        intro u hu
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu with ⟨_, hq⟩
        refine ⟨(hSurfUnit u).1, (hSurfUnit u).2, ?_⟩
        intro c hc_not
        by_contra hne0
        have hpos : 0 < ι_surf (Pi.single u 1) c :=
          lt_of_le_of_ne ((hSurfUnit u).1 c) (Ne.symm hne0)
        have hvc_in : vAnn c ∈ ({w₀, vAnn a, vAnn b} : Finset (Fin K₁.n)) :=
          hf₁_eq ▸ hIn_f₁ u hq c hpos
        rcases Finset.mem_insert.mp hvc_in with h1 | h2
        · exact hw₀ (h1 ▸ hvAnn_mem c)
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · exact hc_not (Finset.mem_insert.mpr (Or.inl (hvAnn_inj h3)))
          · exact hc_not (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (hvAnn_inj (Finset.mem_singleton.mp h4)))))
      obtain ⟨k, hk, hUQ_sub⟩ := hChainConsec t₁ ht₁ t' ht'_emit (hCard4_K' t' ht')
        hOff a b hab_lt hab_dir U_Q hUQ_tet hUQ_seg
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      let f' : Finset (Fin K'.n) :=
        {emb_out ⟨w₀, hw₀⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryFace_iff f').mpr
          (Or.inr (Or.inr ⟨w₀, hw₀, a, b, k, hk, hab_lt, hf₁_eq ▸ hf₁_bdry, rfl⟩))
      refine ⟨f', hf'_bdry, ?_⟩
      intro q hq
      rcases hVertCases q with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · have hx_in : x.1 ∈ ({w₀, vAnn a, vAnn b} : Finset (Fin K₁.n)) := hf₁_eq ▸ hOut_f₁ x hq
        rcases Finset.mem_insert.mp hx_in with h1 | h2
        · have hx_eq : x = ⟨w₀, hw₀⟩ := Subtype.ext h1
          rw [hx_eq]; exact Finset.mem_insert_self _ _
        · exfalso
          rcases Finset.mem_insert.mp h2 with h3 | h4
          · exact x.2 (h3 ▸ hvAnn_mem a)
          · exact x.2 (Finset.mem_singleton.mp h4 ▸ hvAnn_mem b)
      · have hu_UQ : u ∈ U_Q :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, hq⟩
        have hu_pair := hUQ_sub hu_UQ
        rcases Finset.mem_insert.mp hu_pair with rfl | h2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rintro ⟨f', hf'_bdry, hv_f', hw'_f'⟩
    refine ⟨?_, ⟨f', hf'_bdry, hw'_f'⟩⟩
    have hlen_pos : 0 < (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
      rw [hf'_bdry.2]; omega
    obtain ⟨t', ht'_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht'_filt with ⟨ht', hf'_sub_b⟩
    have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_b
    refine ⟨t', ht', hf'_sub hv_f', hw'_f'.1, hw'_f'.2.1, ?_⟩
    intro q hq_not
    exact hw'_f'.2.2 q (fun hq_f' => hq_not (hf'_sub hq_f'))


theorem cut2epzle_outside_edge_link_conn : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4) →
      (∀ w₁ w₂ : Fin K₁.n, w₁ ≠ w₂ →
        (∃ t₁ ∈ K₁.tets, ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
        let lkE₁ := (K₁.tets.filter (fun t₁ =>
          decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
          (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
        let lkV₁ := Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
        IsSimpleGraphConn lkV₁ lkE₁) →
      (∀ t₁ ∈ K₁.tets, ∀ a b : Fin C_ann.card, a ≠ b →
        ({(C_ann.equivFin.symm a).1, (C_ann.equivFin.symm b).1} : Finset (Fin K₁.n)) ⊆
          zhTetFinset t₁ →
        (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
         t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
         ∀ y : {w : Fin K₁.n // w ∉ C_ann},
           fc1tpzEmbOut C_ann N₂ y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁) →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ x₁ x₂ : {w : Fin K₁.n // w ∉ C_ann},
         x₁ ≠ x₂ →
         let v₁ : Fin K'.n := fc1tpzEmbOut C_ann N₂ x₁
         let v₂ : Fin K'.n := fc1tpzEmbOut C_ann N₂ x₂
         (∃ t' ∈ K'.tets, ({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
         (let lkEdges := (K'.tets.filter (fun t' =>
            decide (({v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v₁, v₂})
          let lkVerts := Finset.univ.filter (fun q : Fin K'.n => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges)) :=
by
  intro K₁ C_ann tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hCard4 hEdgeK₁ hCoarseEdge hRef hParentOut
  dsimp only
  intro x₁ x₂ hx_ne hEx
  let N' : ℕ := fc1tpzNOut C_ann + N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin N' := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let w₁ : Fin K₁.n := x₁.1
  let w₂ : Fin K₁.n := x₂.1
  let v₁₀ : Fin N' := emb_out x₁
  let v₂₀ : Fin N' := emb_out x₂
  let tets' : List (Fin N' × Fin N' × Fin N' × Fin N') :=
    K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)
  let lkEdges₀ : List (Finset (Fin N')) :=
    (tets'.filter (fun t' => decide (({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {v₁₀, v₂₀})
  let lkVerts₀ : Finset (Fin N') :=
    Finset.univ.filter (fun q : Fin N' => ∃ s ∈ lkEdges₀, q ∈ s)
  have hEx₀ : ∃ t' ∈ tets', ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := hEx
  have hParentOut₀ : ∀ t' ∈ tets', ∃ t₁ ∈ K₁.tets,
      t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
      ∀ y : {w : Fin K₁.n // w ∉ C_ann}, emb_out y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁ :=
    hParentOut

  have hInstFin : ∀ m : ℕ,
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hDitePos : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hP : P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = t hP := by
    intro _ _ inst hP t e
    cases inst with
    | isFalse hn => exact absurd hP hn
    | isTrue _ => rfl
  have hDiteNeg : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hnP : ¬ P)
      (t : P → α) (e : ¬ P → α), @dite α P inst t e = e hnP := by
    intro _ _ inst hnP t e
    cases inst with
    | isFalse _ => rfl
    | isTrue h => exact absurd h hnP
  have hItePos : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hP : P)
      (a b : α), @ite α P inst a b = a := by
    intro _ _ inst hP a b
    cases inst with
    | isFalse hn => exact absurd hP hn
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Sort _} {P : Prop} {inst : Decidable P} (hnP : ¬ P)
      (a b : α), @ite α P inst a b = b := by
    intro _ _ inst hnP a b
    cases inst with
    | isFalse _ => rfl
    | isTrue h => exact absurd h hnP
  have hDecTrue : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true :=
    fun {_ inst} hP => @decide_eq_true _ inst hP
  have hOfDecTrue : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true → P :=
    fun {_ inst} h => @of_decide_eq_true _ inst h
  have hTet4Union : ∀ (p₀ p₁ p₂ p₃ : Fin N'),
      zhTetFinset (p₀, p₁, p₂, p₃) = ({p₀, p₁} : Finset (Fin N')) ∪ {p₂, p₃} := by
    intro p₀ p₁ p₂ p₃
    ext z
    simp only [zhTetFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

  
  have hw_ne : w₁ ≠ w₂ := fun h => hx_ne (Subtype.ext h)
  have hInj_emb : Function.Injective emb_out := by
    intro y₁ y₂ h
    let s₁ : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁.1, y₁.2⟩⟩
    let s₂ : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂.1, y₂.2⟩⟩
    have hv0 := congrArg Fin.val h
    have hv : ((fc1tpzOutFinset C_ann).equivFin s₁).val =
        ((fc1tpzOutFinset C_ann).equivFin s₂).val := hv0
    have hs : s₁ = s₂ := (fc1tpzOutFinset C_ann).equivFin.injective (Fin.ext hv)
    have hy_val := congrArg Subtype.val hs
    exact Subtype.ext hy_val
  have hInj_vMap : Function.Injective vMap := by
    intro u₁ u₂ h
    have hv : fc1tpzNOut C_ann + u₁.val = fc1tpzNOut C_ann + u₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hInj_vAnn : Function.Injective vAnn :=
    fun _ _ h => C_ann.equivFin.symm.injective (Subtype.ext h)
  have hNe_emb_vMap : ∀ (y : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂), emb_out y ≠ vMap u := by
    intro y u h
    let s : ↥(fc1tpzOutFinset C_ann) :=
      ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
    have hlt : (emb_out y).val < fc1tpzNOut C_ann := ((fc1tpzOutFinset C_ann).equivFin s).isLt
    have hge : (vMap u).val = fc1tpzNOut C_ann + u.val := rfl
    have heq : (emb_out y).val = (vMap u).val := congrArg Fin.val h
    omega

  have hCornerEx : ∀ i : Fin C_ann.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single i 1 :=
    hRef.2.2.2.1
  let cornerOf : Fin C_ann.card → Fin N₂ := fun i => Classical.choose (hCornerEx i)
  have hCorner_spec : ∀ i : Fin C_ann.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => (Classical.choose_spec (hCornerEx i)).1
  have hCorner_uniq : ∀ (i : Fin C_ann.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (Classical.choose_spec (hCornerEx i)).2 u hu
  have hInj_corner : Function.Injective cornerOf := by
    intro i j h
    by_contra hij
    have hEq : (Pi.single i (1 : ℝ) : Fin C_ann.card → ℝ) = Pi.single j 1 := by
      rw [← hCorner_spec i, ← hCorner_spec j, h]
    have hEval := congrFun hEq i
    simp only [Pi.single_apply, hij, ↓reduceIte] at hEval
    norm_num at hEval

  let mapV : Fin K₁.n → Fin N' := fun z =>
    if hz : z ∈ C_ann then vMap (cornerOf (C_ann.equivFin ⟨z, hz⟩))
    else emb_out ⟨z, hz⟩
  have hMapV_out : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, mapV y.1 = emb_out y := by
    intro y
    dsimp only [mapV]
    rw [hDiteNeg y.2]
  have hMapV_vAnn : ∀ i : Fin C_ann.card, mapV (vAnn i) = vMap (cornerOf i) := by
    intro i
    have hv : vAnn i ∈ C_ann := (C_ann.equivFin.symm i).2
    dsimp only [mapV]
    rw [hDitePos hv]
    have hSub : (⟨vAnn i, hv⟩ : ↥C_ann) = C_ann.equivFin.symm i := Subtype.ext rfl
    rw [hSub, C_ann.equivFin.apply_symm_apply]
  have hInj_mapV : Function.Injective mapV := by
    intro z₁ z₂ h
    dsimp only [mapV] at h
    by_cases hz₁ : z₁ ∈ C_ann <;> by_cases hz₂ : z₂ ∈ C_ann
    · rw [hDitePos hz₁, hDitePos hz₂] at h
      exact Subtype.ext_iff.mp (C_ann.equivFin.injective (hInj_corner (hInj_vMap h)))
    · rw [hDitePos hz₁, hDiteNeg hz₂] at h
      exact False.elim (hNe_emb_vMap ⟨z₂, hz₂⟩ _ h.symm)
    · rw [hDiteNeg hz₁, hDitePos hz₂] at h
      exact False.elim (hNe_emb_vMap ⟨z₁, hz₁⟩ _ h)
    · rw [hDiteNeg hz₁, hDiteNeg hz₂] at h
      exact Subtype.ext_iff.mp (hInj_emb h)
  have hMapVOpt_eq : ∀ z : Fin K₁.n, fc1tpzMapVOpt C_ann N₂ ι_surf z = some (mapV z) := by
    intro z
    by_cases hz : z ∈ C_ann
    · dsimp only [fc1tpzMapVOpt, mapV]
      rw [hDitePos hz, hDitePos hz, hInstFin N₂, hInstFin C_ann.card]
      set i := C_ann.equivFin ⟨z, hz⟩
      cases hfind : (List.finRange N₂).find? (fun u =>
          @decide (ι_surf (Pi.single u 1) = Pi.single i 1) (Classical.propDecidable _)) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind (cornerOf i) (List.mem_finRange (cornerOf i))
        exact hnone (hDecTrue (hCorner_spec i))
      | some u' =>
        have hsome := List.find?_some hfind
        have hu' : ι_surf (Pi.single u' 1) = Pi.single i 1 := hOfDecTrue hsome
        have heq : u' = cornerOf i := hCorner_uniq i u' hu'
        simp [heq, vMap]
    · dsimp only [fc1tpzMapVOpt, mapV]
      rw [hDiteNeg hz, hDiteNeg hz]

  have hBothOut : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin N' × Fin N' × Fin N' × Fin N'},
      (∀ y : {w : Fin K₁.n // w ∉ C_ann}, emb_out y ∈ zhTetFinset t' → y.1 ∈ zhTetFinset t₁) →
      ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' →
      ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
    intro t₁ t' hout hv12 z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hout x₁ (hv12 (Finset.mem_insert_self _ _))
    · rw [Finset.mem_singleton.mp hz']
      exact hout x₂ (hv12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

  obtain ⟨t'₀, ht'₀, hv12_₀⟩ := hEx₀
  obtain ⟨t₁₀, ht₁₀, _, hout₀⟩ := hParentOut₀ t'₀ ht'₀
  have hw12_₀ : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁₀ := hBothOut hout₀ hv12_₀
  let lkE₁ : List (Finset (Fin K₁.n)) :=
    (K₁.tets.filter (fun t₁ =>
      decide (({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).map
      (fun t₁ => zhTetFinset t₁ \ {w₁, w₂})
  let lkV₁ : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkE₁, z ∈ s)
  have hConn₁ : IsSimpleGraphConn lkV₁ lkE₁ :=
    hEdgeK₁ w₁ w₂ hw_ne ⟨t₁₀, ht₁₀, hw12_₀⟩

  
  let R' : Fin N' → Fin N' → Prop := fun a b => ∃ s ∈ lkEdges₀, a ∈ s ∧ b ∈ s
  have hSymmR' : ∀ {p q : Fin N'},
      Relation.ReflTransGen R' p q → Relation.ReflTransGen R' q p := by
    intro p q hpq
    refine @Relation.ReflTransGen.head_induction_on _ R' q
      (fun x _ => Relation.ReflTransGen R' q x) p hpq Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    rcases hac with ⟨s, hs, ha, hc⟩
    exact Relation.ReflTransGen.tail ih ⟨s, hs, hc, ha⟩

  let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) :=
    fun t₁ => (List.finRange C_ann.card).filter (fun i => decide (vAnn i ∈ zhTetFinset t₁))
  let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List {w : Fin K₁.n // w ∉ C_ann} :=
    fun t₁ => (List.finRange K₁.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
  have hInCEq : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) =
        inC_of t₁ := by
    intro t₁
    dsimp only [inC_of, vAnn]
    congr 1
    funext i
    exact congrArg (@decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁)) (Subsingleton.elim _ _)
  have hOutCEq : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (List.finRange K₁.n).filterMap (fun w =>
        @dite (Option {w : Fin K₁.n // w ∉ C_ann}) (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann)
          (Classical.propDecidable _) (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
        outC_of t₁ := by
    intro t₁
    dsimp only [outC_of]
    congr 1
    funext w
    exact congrArg
      (fun inst => @dite (Option {w : Fin K₁.n // w ∉ C_ann}) (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann)
        inst (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
      (Subsingleton.elim _ _)
  have hOutMem : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (y : {w : Fin K₁.n // w ∉ C_ann}), y ∈ outC_of t₁ ↔ y.1 ∈ zhTetFinset t₁ := by
    intro t₁ y
    simp only [outC_of, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw_eq⟩
      by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
      · rw [hDitePos hw] at hw_eq
        have hy : (⟨w, hw.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = y := Option.some.inj hw_eq
        exact hy ▸ hw.1
      · rw [hDiteNeg hw] at hw_eq
        cases hw_eq
    · intro hy_t
      refine ⟨y.1, ?_⟩
      rw [hDitePos ⟨hy_t, y.2⟩]

  have hLocalTet : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t₁ ∈ K₁.tets →
      ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      let s_K := zhTetFinset t₁ \ {w₁, w₂}
      (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K,
        mapV y₁ ∈ lkVerts₀ ∧ Relation.ReflTransGen R' (mapV y₁) (mapV y₂)) ∧
      (∀ t'' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
        ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'' →
        ∀ q ∈ zhTetFinset t'' \ {v₁₀, v₂₀},
          ∃ y ∈ s_K, Relation.ReflTransGen R' q (mapV y)) := by
    intro t₁ ht₁ hw12
    dsimp only
    let s_K : Finset (Fin K₁.n) := zhTetFinset t₁ \ {w₁, w₂}
    have hFinishDirect :
        cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
          [(mapV t₁.1, mapV t₁.2.1, mapV t₁.2.2.1, mapV t₁.2.2.2)] →
        (∀ y₁ ∈ s_K, ∀ y₂ ∈ s_K,
          mapV y₁ ∈ lkVerts₀ ∧ Relation.ReflTransGen R' (mapV y₁) (mapV y₂)) ∧
        (∀ t'' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
          ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'' →
          ∀ q ∈ zhTetFinset t'' \ {v₁₀, v₂₀},
            ∃ y ∈ s_K, Relation.ReflTransGen R' q (mapV y)) := by
      intro hEmitEq
      let t' : Fin N' × Fin N' × Fin N' × Fin N' :=
        (mapV t₁.1, mapV t₁.2.1, mapV t₁.2.2.1, mapV t₁.2.2.2)
      have ht'_finset : zhTetFinset t' = (zhTetFinset t₁).image mapV := by
        simp [t', zhTetFinset, Finset.image_insert, Finset.image_singleton]
      have hw12_img : ({w₁, w₂} : Finset (Fin K₁.n)).image mapV = {v₁₀, v₂₀} := by
        rw [Finset.image_insert, Finset.image_singleton, hMapV_out x₁, hMapV_out x₂]
      have hv12_sub' : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := by
        rw [← hw12_img, ht'_finset]
        exact Finset.image_subset_image hw12
      have ht'_sdiff : zhTetFinset t' \ {v₁₀, v₂₀} = s_K.image mapV := by
        rw [ht'_finset, ← hw12_img, ← Finset.image_sdiff _ _ hInj_mapV]
      have ht'_tets : t' ∈ tets' :=
        List.mem_flatMap.mpr ⟨t₁, ht₁, by rw [hEmitEq]; exact List.mem_singleton_self _⟩
      have hs_mem_lk : s_K.image mapV ∈ lkEdges₀ :=
        List.mem_map.mpr
          ⟨t', List.mem_filter.mpr ⟨ht'_tets, decide_eq_true hv12_sub'⟩, ht'_sdiff⟩
      constructor
      · intro y₁ hy₁ y₂ hy₂
        refine ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, s_K.image mapV, hs_mem_lk, Finset.mem_image_of_mem mapV hy₁⟩,
          Relation.ReflTransGen.single
            ⟨s_K.image mapV, hs_mem_lk,
              Finset.mem_image_of_mem mapV hy₁, Finset.mem_image_of_mem mapV hy₂⟩⟩
      · intro t'' ht'' _ q hq
        rw [hEmitEq] at ht''
        rcases List.mem_singleton.mp ht'' with rfl
        rw [ht'_sdiff] at hq
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        exact ⟨y, hy, Relation.ReflTransGen.refl⟩

    let inC := inC_of t₁
    let outC := outC_of t₁
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_pw : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C_ann.card).filter _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t₁ := by
      intro i
      simp [inC, inC_of, List.mem_finRange]
    have hinC_set : (inC.map vAnn).toFinset = zhTetFinset t₁ ∩ C_ann := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, hinC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi_t, rfl⟩
        exact ⟨hi_t, (C_ann.equivFin.symm i).2⟩
      · rintro ⟨hz_t, hz_C⟩
        refine ⟨C_ann.equivFin ⟨z, hz_C⟩, ?_, ?_⟩
        · dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]; exact hz_t
        · dsimp only [vAnn]; rw [C_ann.equivFin.symm_apply_apply]
    have hinC_len : inC.length = (zhTetFinset t₁ ∩ C_ann).card := by
      have h1 : (inC.map vAnn).Nodup := hinC_nodup.map hInj_vAnn
      have h2 : (inC.map vAnn).toFinset.card = (inC.map vAnn).length :=
        List.toFinset_card_of_nodup h1
      rw [hinC_set, List.length_map] at h2
      exact h2.symm

    have houtC_nodup : outC.Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
      intro a a' b hb hb'
      rw [Option.mem_def] at hb hb'
      by_cases ha : a ∈ zhTetFinset t₁ ∧ a ∉ C_ann
      · rw [hDitePos ha] at hb
        have hba : (⟨a, ha.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = b := Option.some.inj hb
        by_cases ha' : a' ∈ zhTetFinset t₁ ∧ a' ∉ C_ann
        · rw [hDitePos ha'] at hb'
          have hba' : (⟨a', ha'.2⟩ : {w : Fin K₁.n // w ∉ C_ann}) = b := Option.some.inj hb'
          exact congrArg Subtype.val (hba.trans hba'.symm)
        · rw [hDiteNeg ha'] at hb'; cases hb'
      · rw [hDiteNeg ha] at hb; cases hb
    have houtC_set : (outC.map Subtype.val).toFinset = zhTetFinset t₁ \ C_ann := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨y, hy_out, rfl⟩
        exact ⟨(hOutMem t₁ y).mp hy_out, y.2⟩
      · rintro ⟨hz_t, hz_not⟩
        exact ⟨⟨z, hz_not⟩, (hOutMem t₁ ⟨z, hz_not⟩).mpr hz_t, rfl⟩
    have houtC_len : outC.length = (zhTetFinset t₁ \ C_ann).card := by
      have h1 : (outC.map Subtype.val).Nodup := houtC_nodup.map Subtype.val_injective
      have h2 : (outC.map Subtype.val).toFinset.card = (outC.map Subtype.val).length :=
        List.toFinset_card_of_nodup h1
      rw [houtC_set, List.length_map] at h2
      exact h2.symm
    have hlen_sum : inC.length + outC.length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, hCard4 t₁ ht₁]
    have hw12_sdiff : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ \ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_sdiff.mpr ⟨hw12 (Finset.mem_insert_self _ _), x₁.2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_sdiff.mpr
          ⟨hw12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), x₂.2⟩
    have hout_ge2 : 2 ≤ outC.length := by
      rw [houtC_len, ← Finset.card_pair hw_ne]
      exact Finset.card_le_card hw12_sdiff
    have hin_le2 : inC.length ≤ 2 := by omega

    rcases hin_eq : inC with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · 
      have hout4 : outC.length = 4 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_nil, zero_add] at hlen_sum
        exact hlen_sum
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, ys⟩⟩⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout4; omega
      · apply hFinishDirect
        dsimp only [cut2epzEmitTet]
        rw [hInCEq t₁, hOutCEq t₁]
        have hin_eq' : inC_of t₁ = [] := hin_eq
        have hout_eq' : outC_of t₁ = [y₀, y₁, y₂, y₃] := hout_eq
        rw [hin_eq', hout_eq']
        dsimp only
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq]
      · simp only [hout_eq, List.length_cons] at hout4; omega
    · 
      have hout3 : outC.length = 3 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_cons, List.length_nil] at hlen_sum
        omega
      rcases hout_eq : outC with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, ys⟩⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout3; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout3; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout3; omega
      · apply hFinishDirect
        dsimp only [cut2epzEmitTet]
        rw [hInCEq t₁, hOutCEq t₁]
        have hin_eq' : inC_of t₁ = [a] := hin_eq
        have hout_eq' : outC_of t₁ = [y₀, y₁, y₂] := hout_eq
        rw [hin_eq', hout_eq']
        dsimp only
        rw [hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq, hMapVOpt_eq]
      · simp only [hout_eq, List.length_cons] at hout3; omega
    · 
      have hout2 : outC.length = 2 := by
        rw [hin_eq] at hlen_sum
        simp only [List.length_cons, List.length_nil] at hlen_sum
        omega
      rcases hout_eq : outC with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, ys⟩⟩⟩
      · simp only [hout_eq, List.length_nil] at hout2; omega
      · simp only [hout_eq, List.length_cons, List.length_nil] at hout2; omega
      · have hab : a < b := by
          rw [hin_eq] at hinC_pw
          exact (List.pairwise_cons.mp hinC_pw).1 b (List.mem_singleton_self b)
        have hab_ne : a ≠ b := ne_of_lt hab
        have hvab_ne : vAnn a ≠ vAnn b := fun h => hab_ne (hInj_vAnn h)
        have hva_t : vAnn a ∈ zhTetFinset t₁ :=
          (hinC_mem a).mp (by rw [hin_eq]; simp)
        have hvb_t : vAnn b ∈ zhTetFinset t₁ :=
          (hinC_mem b).mp (by rw [hin_eq]; simp)
        have hvab_sub : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hva_t
          · rw [Finset.mem_singleton.mp hz']; exact hvb_t
        have hDisj_w_v : Disjoint ({w₁, w₂} : Finset (Fin K₁.n)) {vAnn a, vAnn b} := by
          rw [Finset.disjoint_left]
          intro z hzw hzv
          have hz_not : z ∉ C_ann := by
            rcases Finset.mem_insert.mp hzw with rfl | hz'
            · exact x₁.2
            · rw [Finset.mem_singleton.mp hz']; exact x₂.2
          have hz_in : z ∈ C_ann := by
            rcases Finset.mem_insert.mp hzv with rfl | hz'
            · exact (C_ann.equivFin.symm a).2
            · rw [Finset.mem_singleton.mp hz']; exact (C_ann.equivFin.symm b).2
          exact hz_not hz_in
        have hSub_union : ({w₁, w₂} ∪ {vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ :=
          Finset.union_subset hw12 hvab_sub
        have hCard_union : ({w₁, w₂} ∪ {vAnn a, vAnn b} : Finset (Fin K₁.n)).card = 4 := by
          rw [Finset.card_union_of_disjoint hDisj_w_v, Finset.card_pair hw_ne,
            Finset.card_pair hvab_ne]
        have ht_eq_union : zhTetFinset t₁ = {w₁, w₂} ∪ {vAnn a, vAnn b} :=
          (Finset.eq_of_subset_of_card_le hSub_union
            (by rw [hCard_union, hCard4 t₁ ht₁])).symm
        have hsK_eq : s_K = {vAnn a, vAnn b} := by
          dsimp only [s_K]
          rw [ht_eq_union]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzw | hzv, hnw⟩
            · exact False.elim (hnw hzw)
            · exact hzv
          · intro hzv
            exact ⟨Or.inr hzv, fun hzw => Finset.disjoint_left.mp hDisj_w_v hzw hzv⟩

        have hxab_ne : x_a ≠ x_b := by
          rw [hout_eq] at houtC_nodup
          exact fun h => (List.nodup_cons.mp houtC_nodup).1 (List.mem_singleton.mpr h)
        have hx1_mem : x₁ ∈ ([x_a, x_b] : List {w : Fin K₁.n // w ∉ C_ann}) := by
          rw [← hout_eq]
          exact (hOutMem t₁ x₁).mpr (hw12 (Finset.mem_insert_self _ _))
        have hx2_mem : x₂ ∈ ([x_a, x_b] : List {w : Fin K₁.n // w ∉ C_ann}) := by
          rw [← hout_eq]
          exact (hOutMem t₁ x₂).mpr
            (hw12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hSub_x : ({x₁, x₂} : Finset {w : Fin K₁.n // w ∉ C_ann}) ⊆ {x_a, x_b} := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · simp only [List.mem_cons] at hx1_mem
            rcases hx1_mem with rfl | rfl | hnil
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · cases hnil
          · rw [Finset.mem_singleton.mp hy']
            simp only [List.mem_cons] at hx2_mem
            rcases hx2_mem with rfl | rfl | hnil
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · cases hnil
        have hSet_x : ({x_a, x_b} : Finset {w : Fin K₁.n // w ∉ C_ann}) = {x₁, x₂} :=
          (Finset.eq_of_subset_of_card_le hSub_x
            (by rw [Finset.card_pair hxab_ne, Finset.card_pair hx_ne])).symm
        have hEmb_xab : ({emb_out x_a, emb_out x_b} : Finset (Fin N')) = {v₁₀, v₂₀} := by
          have hImg := congrArg (Finset.image emb_out) hSet_x
          simpa only [Finset.image_insert, Finset.image_singleton] using hImg

        let b_ori : Bool := zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b)
        let w₀ : {w : Fin K₁.n // w ∉ C_ann} :=
          @ite _ (b_ori = true) (Classical.propDecidable _) x_a x_b
        let w₁' : {w : Fin K₁.n // w ∉ C_ann} :=
          @ite _ (b_ori = true) (Classical.propDecidable _) x_b x_a
        have hw01_pair : ({emb_out w₀, emb_out w₁'} : Finset (Fin N')) = {v₁₀, v₂₀} := by
          dsimp only [w₀, w₁']
          by_cases hb_ori : b_ori = true
          · rw [hItePos hb_ori, hItePos hb_ori]
            exact hEmb_xab
          · rw [hIteNeg hb_ori, hIteNeg hb_ori, Finset.pair_comm]
            exact hEmb_xab

        set ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        have hEmit2 : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (List.finRange (ch.length - 1)).map (fun k =>
              let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              (emb_out w₀, emb_out w₁', vMap u₀, vMap u₁)) := by
          dsimp only [cut2epzEmitTet]
          rw [hInCEq t₁, hOutCEq t₁]
          have hin_eq' : inC_of t₁ = [a, b] := hin_eq
          have hout_eq' : outC_of t₁ = [x_a, x_b] := hout_eq
          rw [hin_eq', hout_eq']

        have hab_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
          hCoarseEdge t₁ ht₁ a b hab_ne hvab_sub
        have hChEx := hRef.2.2.2.2.2.1 a b hab_dir
        have hChEx_cl :
            letI := Classical.propDecidable
            let F₂_std := tris₂.map dTriFinset
            ∃ ch' : List (Fin N₂),
              2 ≤ ch'.length ∧
              ch'.Nodup ∧
              (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a 1) ∧
              (∀ hL : ch'.length - 1 < ch'.length,
                ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single b 1) ∧
              (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
                let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
                let u₁ := ch'[k + 1]'hk
                ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
                ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
              (∀ u : Fin N₂,
                ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch') ∧
              (∀ e ∈ surf2Edges N₂ F₂_std,
                (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
                ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
                  e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk}) := by
          dsimp only
          rw [hInstFin N₂, hInstFin C_ann.card]
          exact hChEx
        have hCh_eq : ch = Classical.choose hChEx_cl := by
          dsimp only [ch, cut2epzChCan]
          rw [hDitePos hChEx_cl]
        have hCh_spec := Classical.choose_spec hChEx_cl
        dsimp only at hCh_spec
        rw [← hCh_eq, hInstFin N₂, hInstFin C_ann.card] at hCh_spec
        have hChLen : 2 ≤ ch.length := hCh_spec.1
        have hCh0_eq : ch[0]'(by omega) = cornerOf a :=
          hCorner_uniq a _ (hCh_spec.2.2.1 (by omega))
        have hChLast_eq : ch[ch.length - 1]'(by omega) = cornerOf b :=
          hCorner_uniq b _ (hCh_spec.2.2.2.1 (by omega))
        have hvCh0 : vMap (ch[0]'(by omega)) = mapV (vAnn a) := by
          rw [hCh0_eq, hMapV_vAnn a]
        have hvChLast : vMap (ch[ch.length - 1]'(by omega)) = mapV (vAnn b) := by
          rw [hChLast_eq, hMapV_vAnn b]

        have hChEdge : ∀ (k : ℕ) (hk : k + 1 < ch.length),
            ({vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)} : Finset (Fin N')) ∈
              lkEdges₀ := by
          intro k hk
          let kf : Fin (ch.length - 1) := ⟨k, by omega⟩
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          let t'_k : Fin N' × Fin N' × Fin N' × Fin N' :=
            (emb_out w₀, emb_out w₁', vMap u₀, vMap u₁)
          have ht'_em : t'_k ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ := by
            rw [hEmit2]
            exact List.mem_map.mpr ⟨kf, List.mem_finRange kf, rfl⟩
          have ht'_tets : t'_k ∈ tets' := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_em⟩
          have ht'_set : zhTetFinset t'_k = {v₁₀, v₂₀} ∪ {vMap u₀, vMap u₁} := by
            rw [hTet4Union, hw01_pair]
          have hv12_k : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t'_k := by
            rw [ht'_set]
            exact Finset.subset_union_left
          have ht'_sdiff : zhTetFinset t'_k \ {v₁₀, v₂₀} = {vMap u₀, vMap u₁} := by
            rw [ht'_set]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hz12 | hzu, hn12⟩
              · exact False.elim (hn12 hz12)
              · exact hzu
            · intro hzu
              refine ⟨Or.inr hzu, ?_⟩
              rcases hzu with rfl | rfl <;> rintro (h | h)
              · exact hNe_emb_vMap x₁ u₀ h.symm
              · exact hNe_emb_vMap x₂ u₀ h.symm
              · exact hNe_emb_vMap x₁ u₁ h.symm
              · exact hNe_emb_vMap x₂ u₁ h.symm
          exact List.mem_map.mpr
            ⟨t'_k, List.mem_filter.mpr ⟨ht'_tets, decide_eq_true hv12_k⟩, ht'_sdiff⟩

        have hChVert : ∀ (m : ℕ) (hm : m < ch.length), vMap (ch[m]'hm) ∈ lkVerts₀ := by
          intro m hm
          by_cases hm0 : m = 0
          · subst hm0
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, _, hChEdge 0 (by omega), Finset.mem_insert_self _ _⟩
          · have hm_pred : (m - 1) + 1 < ch.length := by omega
            have he := hChEdge (m - 1) hm_pred
            have hidx : ch[(m - 1) + 1]'hm_pred = ch[m]'hm := by congr 1; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, ?_⟩
            rw [hidx]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

        have hChWalk : ∀ (m : ℕ) (hm : m < ch.length),
            Relation.ReflTransGen R' (vMap (ch[0]'(by omega))) (vMap (ch[m]'hm)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro hm
            have hm' : m < ch.length := Nat.lt_of_succ_lt hm
            exact Relation.ReflTransGen.tail (ih hm')
              ⟨{vMap (ch[m]'hm'), vMap (ch[m + 1]'hm)}, hChEdge m hm,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

        have hWalk_ab : Relation.ReflTransGen R' (mapV (vAnn a)) (mapV (vAnn b)) := by
          have hw := hChWalk (ch.length - 1) (by omega)
          rwa [hvCh0, hvChLast] at hw
        have hVert_a : mapV (vAnn a) ∈ lkVerts₀ := by
          rw [← hvCh0]
          exact hChVert 0 (by omega)
        have hVert_b : mapV (vAnn b) ∈ lkVerts₀ := by
          rw [← hvChLast]
          exact hChVert (ch.length - 1) (by omega)

        constructor
        · intro y₁ hy₁ y₂ hy₂
          change y₁ ∈ s_K at hy₁
          change y₂ ∈ s_K at hy₂
          rw [hsK_eq] at hy₁ hy₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
          rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
          · exact ⟨hVert_a, Relation.ReflTransGen.refl⟩
          · exact ⟨hVert_a, hWalk_ab⟩
          · exact ⟨hVert_b, hSymmR' hWalk_ab⟩
          · exact ⟨hVert_b, Relation.ReflTransGen.refl⟩
        · intro t'' ht'' _ q hq
          rw [hEmit2] at ht''
          rcases List.mem_map.mp ht'' with ⟨kf, _, rfl⟩
          have hk0 : kf.val < ch.length := Nat.lt_of_lt_of_le kf.isLt (Nat.sub_le _ _)
          have hk1 : kf.val + 1 < ch.length := Nat.add_lt_of_lt_sub kf.isLt
          have hq_mem : q = vMap (ch[kf.val]'hk0) ∨ q = vMap (ch[kf.val + 1]'hk1) := by
            rw [hTet4Union, hw01_pair] at hq
            obtain ⟨hq_un, hq_not⟩ := Finset.mem_sdiff.mp hq
            rcases Finset.mem_union.mp hq_un with h12 | hu
            · exact False.elim (hq_not h12)
            · simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
          have hva_sK : vAnn a ∈ s_K := by
            rw [hsK_eq]
            exact Finset.mem_insert_self _ _
          rcases hq_mem with rfl | rfl
          · refine ⟨vAnn a, hva_sK, ?_⟩
            rw [← hvCh0]
            exact hSymmR' (hChWalk kf.val hk0)
          · refine ⟨vAnn a, hva_sK, ?_⟩
            rw [← hvCh0]
            exact hSymmR' (hChWalk (kf.val + 1) hk1)
      · simp only [hout_eq, List.length_cons] at hout2; omega
    · rw [hin_eq] at hin_le2
      simp only [List.length_cons] at hin_le2
      omega

  
  let R₁ : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ s ∈ lkE₁, a ∈ s ∧ b ∈ s
  have hStepLift : ∀ {a b : Fin K₁.n}, R₁ a b → Relation.ReflTransGen R' (mapV a) (mapV b) := by
    rintro a b ⟨s_K, hs_K, ha, hb⟩
    rcases List.mem_map.mp hs_K with ⟨t₁, ht₁_flt, rfl⟩
    obtain ⟨ht₁, hw12_dec⟩ := List.mem_filter.mp ht₁_flt
    have hw12 : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := of_decide_eq_true hw12_dec
    exact ((hLocalTet t₁ ht₁ hw12).1 a ha b hb).2
  have hPushWalk : ∀ {z₁ z₂ : Fin K₁.n},
      Relation.ReflTransGen R₁ z₁ z₂ → Relation.ReflTransGen R' (mapV z₁) (mapV z₂) := by
    intro z₁ z₂ hwalk
    refine @Relation.ReflTransGen.head_induction_on _ R₁ z₂
      (fun x _ => Relation.ReflTransGen R' (mapV x) (mapV z₂)) z₁ hwalk
      Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    exact (hStepLift hac).trans ih

  have hVertsNe : lkVerts₀.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hConn₁.1
    obtain ⟨s₀, hs₀, hz₀_s⟩ := (Finset.mem_filter.mp hz₀).2
    rcases List.mem_map.mp hs₀ with ⟨t₁₀', ht₁₀'_flt, rfl⟩
    obtain ⟨ht₁₀', hw12_dec⟩ := List.mem_filter.mp ht₁₀'_flt
    have hw12_0 : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁₀' :=
      of_decide_eq_true hw12_dec
    exact ⟨mapV z₀, ((hLocalTet t₁₀' ht₁₀' hw12_0).1 z₀ hz₀_s z₀ hz₀_s).1⟩

  have hAnchor : ∀ q ∈ lkVerts₀,
      ∃ y ∈ lkV₁, Relation.ReflTransGen R' q (mapV y) := by
    intro q hq
    obtain ⟨s', hs', hq_s'⟩ := (Finset.mem_filter.mp hq).2
    rcases List.mem_map.mp hs' with ⟨t', ht'_flt, rfl⟩
    obtain ⟨ht'_tets, hv12_dec⟩ := List.mem_filter.mp ht'_flt
    have hv12 : ({v₁₀, v₂₀} : Finset (Fin N')) ⊆ zhTetFinset t' := of_decide_eq_true hv12_dec
    obtain ⟨t₁, ht₁, ht'_em, hout⟩ := hParentOut₀ t' ht'_tets
    have hw12 : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := hBothOut hout hv12
    obtain ⟨y, hy_sK, hwalk_qy⟩ := (hLocalTet t₁ ht₁ hw12).2 t' ht'_em hv12 q hq_s'
    have hsK_mem : zhTetFinset t₁ \ {w₁, w₂} ∈ lkE₁ :=
      List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hw12⟩, rfl⟩
    have hy_V₁ : y ∈ lkV₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, zhTetFinset t₁ \ {w₁, w₂}, hsK_mem, hy_sK⟩
    exact ⟨y, hy_V₁, hwalk_qy⟩

  have hGoal₀ : IsSimpleGraphConn lkVerts₀ lkEdges₀ := by
    refine ⟨hVertsNe, ?_⟩
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨y₁, hy₁, hwalk₁⟩ := hAnchor q₁ hq₁
    obtain ⟨y₂, hy₂, hwalk₂⟩ := hAnchor q₂ hq₂
    have hmid : Relation.ReflTransGen R' (mapV y₁) (mapV y₂) :=
      hPushWalk (hConn₁.2 y₁ hy₁ y₂ hy₂)
    exact hwalk₁.trans (hmid.trans (hSymmR' hwalk₂))

  exact hGoal₀

