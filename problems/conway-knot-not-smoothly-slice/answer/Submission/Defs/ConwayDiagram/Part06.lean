import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

noncomputable def c2aIotaRef (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    (Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) where
  toFun z := ∑ v : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
    z v • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


open Classical in
noncomputable def c2aMapOldVert (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) (v : Fin K₁.n) :
    Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
  if hv : v ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 then
    c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ v hv
  else
    have hmem : Pi.single v (1 : ℝ) ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ :=
      List.mem_append_left _
        (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩)
    c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ (Pi.single v (1 : ℝ)))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Pi.single v (1 : ℝ), hmem, rfl⟩))


open Classical in
noncomputable def c2aOrientInStd {N : ℕ}
    (p₀ p₁ p₂ p₃ : R3) (q : Fin N × Fin N × Fin N × Fin N) :
    Fin N × Fin N × Fin N × Fin N :=
  if 0 < det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) then q else (q.1, q.2.2.1, q.2.1, q.2.2.2)


open Classical in
noncomputable def c2aEmbFreeTet (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
    (ht : t ∈ K₁.tets) (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = [])
    (u : Fin (zhRefTetComb M_grid ℒ t).n) :
    Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
  let w := zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u)
  have hw : w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
    simp only [h0]
    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))


open Classical in
noncomputable def c2aEmitTet (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets) :
    List (Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
          Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
          Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
          Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ)) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  match hS : c2aSSlots K₁ v_r2_1 v_r3_1 t with
  | [] =>
      (zhRefTetComb M_grid ℒ t).tets.map
        (zhRefMapTet4 (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS))
  | [r₀] =>
      have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
      (c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t).attach.toList.map (fun ⟨fl, hfl⟩ =>
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        let w₂ := zhStdTetEmbed K₁.n t u₂
        have hw_mem : ∀ w ∈ [w₀, w₁, w₂], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        let v₂ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₂)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₂, hw_mem w₂ (by simp), rfl⟩))
        c2aOrientInStd (c2aStdCorner r₀) u₀ u₁ u₂ (b₀, v₀, v₁, v₂))
  | [r₀, r₁] =>
      have hr₀ : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁ : c2aTetSlot t r₁ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀
      let b₁ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁
      (c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).attach.toList.map (fun ⟨fl, hfl⟩ =>
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        have hw_mem : ∀ w ∈ [w₀, w₁], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        c2aOrientInStd (c2aStdCorner r₀) (c2aStdCorner r₁) u₀ u₁ (b₀, b₁, v₀, v₁))
  | _ =>
      [zhRefMapTet4 (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ) t]


noncomputable def c2aBuildCombMan (K₁ : ZHCombMan3) (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : ZHCombMan3 where
  n := c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ
  tets := K₁.tets.attach.flatMap (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht)


open Classical in
def C2ALocalArrGlueSpec {N_W : ℕ} (K₁ : ZHCombMan3)
    (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) : Prop :=
  0 < δ_mesh ∧
  1 ≤ M_grid ∧
  6 * c2aLipConst ι_K₁ < δ_mesh * (M_grid : ℝ) ∧
  (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 →
    HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid)) ∧
  (∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
    arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
              (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
    arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u))
              (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u'))) ∧
  (∀ t ∈ K₁.tets, ∀ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
    (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ↔
      arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3) ∧
    (∀ r : Fin 4,
      c2aStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r = 0 ↔
        ∀ x ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ, c2aStdBary x r = 0)) ∧
  (∀ t_A ∈ K₁.tets, ∀ τ_A ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_A) 2,
   ∀ t_B ∈ K₁.tets, ∀ τ_B ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_B) 2,
    arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A ∈ stdTetSet3 →
    arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B ∈ stdTetSet3 →
    let w_A := zhStdTetEmbed K₁.n t_A (arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A)
    let w_B := zhStdTetEmbed K₁.n t_B (arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B)
    zhRefGlobSign ℒ w_A = zhRefGlobSign ℒ w_B → w_A = w_B) ∧
  (∀ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
    ∀ hω : zhRefGlobSign ℒ w ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ,
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
        (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w) hω) = w) ∧
  (∀ v : Fin K₁.n,
    c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      (Pi.single (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ v) 1) = Pi.single v 1) ∧
  Function.Injective (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
     (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = []),
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    ch_t.Nonempty ∧
    (∀ τ ∈ ch_t,
      τ ∈ arrRealizable planes_t 2 ∧
      arrRank planes_t τ = 3 ∧
      arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
      arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
    (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 ∧
    Function.Injective (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0)) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ : Fin 4),
    c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀] →
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let F₂ := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0}
    (c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty ∧
    (⋃ τ₂ ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t, arrClosedFace planes_t 2 τ₂) = F₂ ∧
    (∀ τ₂ ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
      ∀ s : Fin 4, s ≠ r₀ → 0 < c2aStdBary (arrBary planes_t 2 τ₂) s) ∧
    (∀ fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2.1
      let u₂ := arrBary planes_t 2 fl.2.2
      u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
      det3Vec (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) (u₂ - c2aStdCorner r₀) ≠ 0)) ∧
  (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ r₁ : Fin 4),
    c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀, r₁] →
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let E₁ := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0 ∧ c2aStdBary u r₁ = 0}
    (c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty ∧
    (⋃ τ₁ ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t, arrClosedFace planes_t 2 τ₁) = E₁ ∧
    (∀ τ₁ ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
      ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < c2aStdBary (arrBary planes_t 2 τ₁) s) ∧
    (∀ fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2
      u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
      det3Vec (c2aStdCorner r₁ - c2aStdCorner r₀)
              (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) ≠ 0)) ∧
  (∀ t ∈ K₁.tets,
   ∀ τ_a ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
   ∀ τ_b ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
    arrSignLe τ_a τ_b →
    arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b ∈ stdTetSet3 →
    let w_a := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_a)
    let w_b := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b)
    dist w_a w_b < δ_mesh ∧ dist (ι_K₁ w_a) (ι_K₁ w_b) < δ_mesh)

noncomputable def fc1spgpEmbedCS (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun z := Fin.snoc z 0
  map_add' x y := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Pi.add_apply, Fin.snoc_last]
    · simp [Pi.add_apply, Fin.snoc_castSucc]
  map_smul' r x := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Pi.smul_apply, Fin.snoc_last]
    · simp [Pi.smul_apply, Fin.snoc_castSucc]


noncomputable def fc1spgpProjCS (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w i := w (Fin.castSucc i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def FC1SPGPCastSuccSurfLaw (n : ℕ) : Prop :=
  (∀ z : Fin n → ℝ, fc1spgpProjCS n (fc1spgpEmbedCS n z) = z) ∧
  (∀ v : Fin n, fc1spgpEmbedCS n (Pi.single v 1) = Pi.single (Fin.castSucc v) 1) ∧
  (∀ s : Finset (Fin n),
    fc1spgpEmbedCS n '' zhSimplexCarrier n s =
      zhSimplexCarrier (n + 1) (s.image Fin.castSucc) ∧
    ∀ w ∈ zhSimplexCarrier (n + 1) (s.image Fin.castSucc),
      fc1spgpEmbedCS n (fc1spgpProjCS n w) = w) ∧
  (∀ (tris : List (Finset (Fin n))) (tris' : List (Finset (Fin (n + 1)))),
    List.Perm tris' (tris.map (fun f => f.image Fin.castSucc)) →
    surf2Verts (n + 1) tris' = (surf2Verts n tris).image Fin.castSucc ∧
    surf2Edges (n + 1) tris' = (surf2Edges n tris).image (fun e => e.image Fin.castSucc) ∧
    surf2Carrier (n + 1) tris' = fc1spgpEmbedCS n '' surf2Carrier n tris ∧
    (∀ w ∈ surf2Carrier (n + 1) tris', fc1spgpEmbedCS n (fc1spgpProjCS n w) = w) ∧
    (IsClosedCombSurf2 n tris → IsClosedCombSurf2 (n + 1) tris') ∧
    (IsFC1SContractiblePatch n tris → IsFC1SContractiblePatch (n + 1) tris'))


def FC1SPGPPadAnchor (K : ZHCombMan3) (X₀' : Finset (Fin K.n))
    (σ_side' : Fin K.n → ℤ) (a₀ b₀ u_neg : Fin K.n) : Prop :=
  a₀ ≠ b₀ ∧
  a₀ ∈ X₀' ∧
  b₀ ∈ X₀' ∧
  u_neg ∉ X₀' ∧
  σ_side' u_neg = -1 ∧
  ∃ t_base ∈ K.tets, ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t_base


open Classical in
def FC1SPGPRefSubdivPart (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (X₀_ref C_star_ref : Finset (Fin K'.n)) : Prop :=
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  Set.InjOn ι_ref K'.carrier ∧
  ι_ref '' K'.carrier = K₁.carrier ∧
  C_star_ref ∈ fc1SurfComps K' X₀_ref ∧
  IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
  surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
  (∀ v_old ∈ X₀₁, ∃! v_new ∈ X₀_ref, ι_ref (Pi.single v_new 1) = Pi.single v_old 1) ∧
  (∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
    let E_sub := (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
      (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
    let V_sub := X₀_ref.filter
      (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
    E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1) ∧
  (∀ f_old ∈ fc1SurfTris K₁ X₀₁,
    let tris_f := (fc1SurfTris K' X₀_ref).filter
      (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
    IsFC1SContractiblePatch K'.n tris_f ∧
    surf2Verts K'.n tris_f = X₀_ref.filter
      (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) ∧
    surf2Edges K'.n tris_f = (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
      (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)) ∧
  (∀ f' ∈ fc1SurfTris K' X₀_ref,
    ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old) ∧
  (∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref),
    (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∨
    ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∧
      ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)) ∧
  (∀ v' ∈ X₀_ref,
    (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
    (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
      ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)) ∧
  ι_ref '' surf2Carrier K'.n
      ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))) =
    surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))


open Classical in
def FC1SPGPAnchoredPatchPart (K' : ZHCombMan3)
    (X₀' X₀_ref C_star_ref : Finset (Fin K'.n))
    (a₀ b₀ : Fin K'.n) : Prop :=
  (∀ C_r ∈ fc1SurfComps K' X₀_ref, C_r ≠ C_star_ref →
    C_r ∈ fc1SurfComps K' X₀' ∧
    List.Perm
      ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)))
      ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r)))) ∧
  ∃ (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n)))
    (R_neg R_pos I₁ I₂ : Finset (Finset (Fin K'.n)))
    (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ)),
    (∃ f_post ∈ tris_D_neg,
      a₀ ∈ f_post ∧ b₀ ∈ f_post ∧
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_post).Nonempty →
        Disjoint (zhTetFinset t')
          (X₀_ref ∪ surf2Verts K'.n tris_rem ∪ surf2Verts K'.n tris_D_pos)) ∧
    (∃ f_pre ∈ tris_A_left,
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_pre).Nonempty →
        Disjoint (zhTetFinset t')
          (X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K'.n tris_rem ∪
            surf2Verts K'.n tris_A_right) ∧
        (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v ∉ f_b)) ∧
    (let postComps := (fc1SurfComps K' X₀').filter
      (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
     let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
     let tris_post := (fc1SurfTris K' X₀').filter
      (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
     tris_rem ≠ [] ∧
     IsFC1SContractiblePatch K'.n tris_D_neg ∧
     IsFC1SContractiblePatch K'.n tris_D_pos ∧
     IsFC1SContractiblePatch K'.n tris_A_left ∧
     IsFC1SContractiblePatch K'.n tris_A_right ∧
     List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
     List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
     Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) ∧
     R_neg.Nonempty ∧ R_pos.Nonempty ∧ Disjoint R_neg R_pos ∧
     (Finset.biUnion R_neg id).card = R_neg.card ∧
     (Finset.biUnion R_pos id).card = R_pos.card ∧
     Disjoint (Finset.biUnion R_neg id) (Finset.biUnion R_pos id) ∧
     surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_A_left ++ tris_A_right) =
       Finset.biUnion (R_neg ∪ R_pos) id ∧
     surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) =
       Finset.biUnion (R_neg ∪ R_pos) id ∧
     surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_A_left ++ tris_A_right) =
       R_neg ∪ R_pos ∧
     surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_D_neg ++ tris_D_pos) =
       R_neg ∪ R_pos ∧
     (∀ e ∈ R_neg, e ∈ surf2Edges K'.n tris_D_neg) ∧
     (∀ e ∈ R_pos, e ∈ surf2Edges K'.n tris_D_pos) ∧
     I₁.Nonempty ∧ I₂.Nonempty ∧ Disjoint I₁ I₂ ∧
     Disjoint (Finset.biUnion I₁ id) (Finset.biUnion I₂ id) ∧
     (Finset.biUnion I₁ id).card = I₁.card + 1 ∧
     (Finset.biUnion I₂ id).card = I₂.card + 1 ∧
     surf2Verts K'.n tris_A_left ∩ surf2Verts K'.n tris_A_right =
       Finset.biUnion (I₁ ∪ I₂) id ∧
     surf2Edges K'.n tris_A_left ∩ surf2Edges K'.n tris_A_right = I₁ ∪ I₂ ∧
     Disjoint tris_A_left.toFinset tris_A_right.toFinset ∧
     ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧ γ_neg 0 = γ_neg 1 ∧
     Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
       (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
     ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_neg ∧
     ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧ γ_pos 0 = γ_pos 1 ∧
     Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
       (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
     ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_pos ∧
     (∃ p_neg ∈ surf2Carrier K'.n tris_D_neg \ surf2Carrier K'.n tris_rem,
       ∃ r_neg : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
         ContinuousOn r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg}) ∧
         Set.MapsTo r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg})
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
         (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg, r_neg w = w)) ∧
     (∃ p_pos ∈ surf2Carrier K'.n tris_D_pos \ surf2Carrier K'.n tris_rem,
       ∃ r_pos : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
         ContinuousOn r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos}) ∧
         Set.MapsTo r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos})
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
         (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos, r_pos w = w)))

def sqTubeDom (c : ℝ) (p : ℝ × ℝ) (r : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r}


def sqTubeShellDom (c : ℝ) (p : ℝ × ℝ) (r₁ r₂ : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c ∧ r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
    max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂}


def IsSquareTubeAnnulus (h_tilde h_tilde_inv : R3 → R3)
    (c₁ c_in c_mid : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ) (K : List AnnTri3) : Prop :=
  K ≠ [] ∧
  IsOrientedTriSurf2 K ∧
  IsPreconnected (annSurfCarrier K) ∧
  annNegTwoChi K = 0 ∧
  annSurfCarrier K ⊆
    h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r} ∧
  (∀ z ∈ annSurfCarrier K,
    |h_tilde_inv z 0| < c_mid ∨
      (c_in ≤ |h_tilde_inv z 0| ∧
        max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) = r₀)) ∧
  {z : R3 | z ∈ annSurfCarrier K ∧ c_in ≤ |h_tilde_inv z 0|} =
    h_tilde '' {x : R3 | c_in ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
  annBdryCarrier K =
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}


noncomputable def neckCenter (Rm : ℝ) (side : Fin 4) (s : ℝ) : ℝ × ℝ :=
  match side.val with
  | 0 => (Rm, s)
  | 1 => (s, Rm)
  | 2 => (-Rm, s)
  | _ => (s, -Rm)

def cut2eCycleDirEdges {nV : ℕ} (cyc : List (Fin nV)) : List (Fin nV × Fin nV) :=
  (List.finRange cyc.length).map fun i =>
    (cyc[i.val]'i.isLt,
     cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def IsCut2EOriAnnulus2 (nV : ℕ) (tris : List (CombTri nV))
    (cyc_m cyc_p : List (Fin nV)) : Prop :=
  let F_std := tris.map dTriFinset
  let bdryDir := cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap
  0 < nV ∧
  tris ≠ [] ∧
  F_std.Nodup ∧
  (∀ τ ∈ tris, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
  surf2Verts nV F_std = Finset.univ ∧
  IsSimpleGraphConn Finset.univ F_std ∧
  3 ≤ cyc_m.length ∧
  3 ≤ cyc_p.length ∧
  cyc_m.Nodup ∧
  cyc_p.Nodup ∧
  (∀ u ∈ cyc_m, u ∉ cyc_p) ∧
  (combDirEdges tris).Nodup ∧
  (∀ e ∈ bdryDir, e ∈ combDirEdges tris ∧ (e.2, e.1) ∉ combDirEdges tris) ∧
  (∀ e ∈ combDirEdges tris, (e.2, e.1) ∈ combDirEdges tris ↔ e ∉ bdryDir) ∧
  (∀ e : Finset (Fin nV),
    e ∈ surf2BdryEdges nV F_std ↔ ∃ d ∈ bdryDir, e = {d.1, d.2}) ∧
  (∀ v : Fin nV,
    let lkEdges := (F_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((v ∈ cyc_m ∨ v ∈ cyc_p) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((v ∉ cyc_m ∧ v ∉ cyc_p) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  (nV : ℤ) - ((surf2Edges nV F_std).card : ℤ) + (tris.length : ℤ) = 0


def IsCut2EPreparedTerminalState
    (W₁₁ M₁_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ : ℝ)
    (K₁ : ZHCombMan3)
    (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
    (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
    (X₀_1 : Finset (Fin K₁.n))
    (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
    (h_1 : Fin K₁.n → ℝ)
    (s₂ : ℝ)
    (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card))
    (cyc_m cyc_p : List (Fin C_ann.card))
    (z_m : Fin (cyc_m.length + 1) → ℝ)
    (z_p : Fin (cyc_p.length + 1) → ℝ)
    (m_sph : ℕ)
    (S_sph : Fin m_sph → PBTCCombSurf2)
    (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n) : Prop :=
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let F_ann := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 ∧
  (s₂ = 1 ∨ s₂ = -1) ∧
  C_ann ∈ fc1SurfComps K₁ X₀_1 ∧
  C_ann ⊆ X₀_1 ∧
  IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p ∧
  (∀ f : Finset (Fin K₁.n),
    f ∈ F_ann ↔ ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2}) ∧
  (∀ u ∈ cyc_m, Pi.single (vAnn u) (1 : ℝ) ∈ T_K1_m) ∧
  (∀ u ∈ cyc_p, Pi.single (vAnn u) (1 : ℝ) ∈ T_K1_p) ∧
  (∀ u : Fin C_ann.card, u ∉ cyc_m → u ∉ cyc_p →
    ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn u ∉ f_b) ∧
  z_m (Fin.last cyc_m.length) = z_m 0 + 1 ∧
  z_p (Fin.last cyc_p.length) = z_p 0 + 1 ∧
  (∀ i : Fin cyc_m.length,
    z_m i.castSucc < z_m i.succ ∧
    z_m i.succ - z_m i.castSucc < 1 / 8 ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let w := (1 - α) • Pi.single (vAnn (cyc_m[i.val]'i.isLt)) (1 : ℝ) +
               α • Pi.single (vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ)
      w ∈ T_K1_m ∧ y₂_1 w = QuotientAddGroup.mk (s₂ * ((1 - α) * z_m i.castSucc + α * z_m i.succ))) ∧
  (∀ i : Fin cyc_p.length,
    z_p i.castSucc < z_p i.succ ∧
    z_p i.succ - z_p i.castSucc < 1 / 8 ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let w := (1 - α) • Pi.single (vAnn (cyc_p[i.val]'i.isLt)) (1 : ℝ) +
               α • Pi.single (vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ)
      w ∈ T_K1_p ∧ y₂_1 w = QuotientAddGroup.mk (s₂ * ((1 - α) * z_p i.castSucc + α * z_p i.succ))) ∧
  (∀ v ∈ X₀_1, h_1 v = c₁) ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
    (∀ v ∈ zhTetFinset t, |h_1 v - c₁| < 1 / 8 ∧ (h_1 v = c₁ ↔ v ∈ X₀_1)) ∧
    (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      ψ_1 w = QuotientAddGroup.mk (∑ i : Fin K₁.n, w i * h_1 i)) ∧
    ((∀ v ∈ zhTetFinset t \ X₀_1, h_1 v < c₁) ∨
     (∀ v ∈ zhTetFinset t \ X₀_1, c₁ < h_1 v))) ∧
  (∀ f ∈ fc1SurfTris K₁ X₀_1,
    ¬ K₁.isBdryFace f ∧
    (∃ t_neg ∈ K₁.tets, f ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f, h_1 v < c₁) ∧
    (∃ t_pos ∈ K₁.tets, f ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_1 v)) ∧
  (∃ (N₀ : ℕ) (K₀ : ZHCombMan3) (V_fix : Finset (Fin K₀.n))
      (τ_of : Fin K₁.n → Finset (Fin K₀.n)) (X₀_0 : Finset (Fin K₀.n)),
    K₀.n = N₀ ∧ IsFC1CombMan3 K₀ ∧
    Function.Injective τ_of ∧
    (∀ v : Fin K₁.n, (τ_of v).Nonempty ∧ (v ∈ X₀_1 ↔ τ_of v ⊆ X₀_0)) ∧
    (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K₀.tets, ∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) ∧
    (∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of v ∩ X₀_0).Nonempty) →
      ∃ t₀_k ∈ K₀.tets, zhTetFinset t₀_k ∩ V_fix = ∅ ∧
        ∃ p₀ p₁ p₂ p₃ : Fin K₀.n,
          [p₀, p₁, p₂, p₃].Nodup ∧
          ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k ∧
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
    (∀ t₀_k ∈ K₀.tets, (zhTetFinset t₀_k ∩ X₀_0).Nonempty →
      zhTetFinset t₀_k ∩ V_fix = ∅ ∧
      ∀ p₀ p₁ p₂ p₃ : Fin K₀.n,
        [p₀, p₁, p₂, p₃].Nodup →
        ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k →
        ∃ t ∈ K₁.tets,
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
    (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ↔
      (f_b.card = 3 ∧ (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
       ∃ g_b : Finset (Fin K₀.n), K₀.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b)) ∧
    (∀ s ⊆ X₀_0, s.Nonempty → s.card ≤ 3 →
      (∃ t₀_k ∈ K₀.tets, s ⊆ zhTetFinset t₀_k) →
      (s.card = 2 → s ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_0)) ∧
      (s.card = 3 → s ∈ fc1SurfTris K₀ X₀_0))) ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t ∩ C_ann).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C_ann) ∧
  (∀ j : Fin m_sph,
    IsPBTCComb2Sphere (S_sph j) ∧
    Function.Injective (ι_sph j) ∧
    Finset.univ.image (ι_sph j) ∈ (fc1SurfComps K₁ X₀_1).erase C_ann ∧
    (∀ t ∈ K₁.tets, (zhTetFinset t ∩ Finset.univ.image (ι_sph j)).Nonempty →
      zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ Finset.univ.image (ι_sph j)) ∧
    (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → ι_sph j i ∉ f_b) ∧
    pbtcPushLinear (ι_sph j) '' (S_sph j).carrier =
      surf2Carrier K₁.n ((fc1SurfTris K₁ X₀_1).filter
        (fun f => decide (f ⊆ Finset.univ.image (ι_sph j))))) ∧
  (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
    Disjoint (Finset.univ.image (ι_sph j₁)) (Finset.univ.image (ι_sph j₂)) ∧
    ∀ t ∈ K₁.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph j₁)).Nonempty ∧
                      (zhTetFinset t ∩ Finset.univ.image (ι_sph j₂)).Nonempty)) ∧
  X₀_1 = C_ann ∪ Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph j))


noncomputable def cut2eAddZ1 (p : ℝ × ℝ) (k : ℤ) : ℝ × ℝ :=
  (p.1, p.2 + (k : ℝ))


noncomputable def cut2eLiftTri2D {N₂ : ℕ} (pFund : Fin N₂ → ℝ × ℝ)
    (sh₁ sh₂ : CombTri N₂ → ℤ) (τ : CombTri N₂) (k : ℤ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (cut2eAddZ1 (pFund τ.1) k,
   cut2eAddZ1 (pFund τ.2.1) (sh₁ τ + k),
   cut2eAddZ1 (pFund τ.2.2) (sh₂ τ + k))


def IsCut2EPeriodicStripGeom {N₂ : ℕ} (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ) : Prop :=
  IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p ∧
  Function.Injective pFund ∧
  (∀ u : Fin N₂,
    -(1 / 8 : ℝ) ≤ (pFund u).1 ∧ (pFund u).1 ≤ 1 / 8 ∧
    -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2) ∧
  (∀ u : Fin N₂, (pFund u).1 = -(1 / 8 : ℝ) ↔ u ∈ cyc₂_m) ∧
  (∀ u : Fin N₂, (pFund u).1 = (1 / 8 : ℝ) ↔ u ∈ cyc₂_p) ∧
  (∀ τ ∈ tris₂,
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    |(T.2.1 - T.1).1| < 1 / 8 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.1).1| < 1 / 8 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.2.1).1| < 1 / 8 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
    let T₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁
    let T₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂
    ((τ₁, k₁) ≠ (τ₂, k₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  (∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
    ∃ τ ∈ tris₂, ∃ k : ℤ, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k))


def IsCut2EAnnulusRefinement {N₁ : ℕ} (tris_ann : List (CombTri N₁))
    (cyc_m cyc_p : List (Fin N₁))
    (z_m : Fin (cyc_m.length + 1) → ℝ)
    (z_p : Fin (cyc_p.length + 1) → ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
    (pFund : Fin N₂ → ℝ × ℝ) : Prop :=
  let F₁_std := tris_ann.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p ∧
  Set.InjOn ι_surf (surf2Carrier N₂ F₂_std) ∧
  ι_surf '' (surf2Carrier N₂ F₂_std) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1) ∧
  (∀ τ ∈ tris₂, ∃ σ ∈ tris_ann,
    (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
    let p0 := ι_surf (Pi.single τ.1 1)
    let p1 := ι_surf (Pi.single τ.2.1 1)
    let p2 := ι_surf (Pi.single τ.2.2 1)
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) ∧
  (∀ a b : Fin N₁, ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
    ∃ ch : List (Fin N₂),
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) ∧
  (∀ u ∈ cyc₂_m, ∃ (i : Fin cyc_m.length) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 ∧
    ι_surf (Pi.single u 1) =
      (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
      α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
    (QuotientAddGroup.mk ((pFund u).2) : AddCircle (1 : ℝ)) =
      QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ)) ∧
  (∀ u ∈ cyc₂_p, ∃ (i : Fin cyc_p.length) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 ∧
    ι_surf (Pi.single u 1) =
      (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
      α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
    (QuotientAddGroup.mk ((pFund u).2) : AddCircle (1 : ℝ)) =
      QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ))


def cut2eWeightedCollarSet {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin K'.n)) : Set (Fin n_amb → ℝ) :=
  {z : Fin n_amb → ℝ | ∃ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty ∧
    ∃ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
      |(∑ i : Fin K'.n, w i * h' i) - c₁| ≤ δ ∧ ι_K' w = z}


noncomputable def cut2eWeightedLidSet {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin K'.n)) (posSide : Bool) :
    Set (Fin n_amb → ℝ) :=
  let target : ℝ := if posSide then c₁ + δ else c₁ - δ
  {z : Fin n_amb → ℝ | ∃ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty ∧
    ∃ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
      (∑ i : Fin K'.n, w i * h' i) = target ∧ ι_K' w = z}


def IsCut2ETwoSidedAnnulusExcision
    (W₁₁ M₁_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (vMap : Fin N₂ → Fin K'.n)
    (M₂_ext : ZHCombMan3)
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
    (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ)) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let N_col := cut2eWeightedCollarSet K' ι_K' h' c₁ δ C'₂
  let A_lo := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false
  let A_hi := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true
  3 / 8 < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 / 2 ∧ 3 / 8 < c₁ ∧ c₁ < 7 / 16 ∧
  0 < δ ∧ δ < 1 / 32 ∧ (s₂ = 1 ∨ s₂ = -1) ∧
  IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ ∧
  IsFC1CombMan3 K' ∧
  IsPreconnected K'.carrier ∧
  Set.InjOn ι_K' K'.carrier ∧
  ι_K' '' K'.carrier = ι₁_ext '' M₁_ext.carrier ∧
  IsClosed T_K'_m ∧ IsClosed T_K'_p ∧ Disjoint T_K'_m T_K'_p ∧
  T_K'_m ⊆ K'.bdryCarrier ∧ T_K'_p ⊆ K'.bdryCarrier ∧
  (∃ S_mid_K' : Set (Fin K'.n → ℝ),
    IsClosed S_mid_K' ∧
    Disjoint T_K'_m S_mid_K' ∧ Disjoint T_K'_p S_mid_K' ∧
    K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' ∧
    (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      Disjoint (zhSimplexCarrier K'.n (zhTetFinset t)) S_mid_K')) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      zhSimplexCarrier K'.n f_neg ⊆ T_K'_m ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_m ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      zhSimplexCarrier K'.n f_neg ⊆ T_K'_p ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_p ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
  ι_K' '' T_K'_m = ι₁_ext '' T'_minus ∧
  ι_K' '' T_K'_p = ι₁_ext '' T'_plus ∧
  ContinuousOn ψ' K'.carrier ∧
  ContinuousOn y₂' K'.carrier ∧
  (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → y₂' w = (φ₁ w₁).2.2) ∧
  (∃ G' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ),
    ContinuousOn G' (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) ∧
    (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → G' (0, w) = (φ₁ w₁).2.1) ∧
    (∀ w ∈ K'.carrier, G' (1, w) = ψ' w)) ∧
  (∀ w ∈ T_K'_m, (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
  (∀ w ∈ T_K'_p, (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
  (∀ t ∈ K'.tets,
    ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
      (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
      (∀ u ∈ stdTetSet3,
        ψ' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
        y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (m_t u))) ∧
  Function.Injective vMap ∧
  (∀ u : Fin N₂,
    (u ∈ cyc₂_m ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m) ∧
    (u ∈ cyc₂_p ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p) ∧
    (u ∉ cyc₂_m → u ∉ cyc₂_p → ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
    ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2))) ∧
  (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
    (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ →
    (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ τ ∈ tris₂,
    let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
    (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ b ∈ zhTetFinset t_neg \ f, h' b < c₁) ∧
    (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ b ∈ zhTetFinset t_pos \ f, c₁ < h' b)) ∧
  (∀ u ∈ C'₂, h' u = c₁) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
    (∀ v ∈ zhTetFinset t, |h' v - c₁| < 1 / 8 ∧ (h' v = c₁ ↔ v ∈ C'₂)) ∧
    (∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧
    (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
      ψ' w = QuotientAddGroup.mk (∑ i : Fin K'.n, w i * h' i)) ∧
    ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨
     (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) ∧
    (∀ b ∈ zhTetFinset t \ C'₂, (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ b ∈ f_b) →
      ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧
        ((f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_m} ∨
         (f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_p}) ∧
        (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b)) ∧
  (∀ u : Fin N₂, ∀ (k : ℤ) (τ : CombTri N₂), τ ∈ tris₂ → u ∈ dTriFinset τ →
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    ∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t → ∀ b ∈ zhTetFinset t \ C'₂,
      ∀ (_ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
        (∀ q ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t q) = QuotientAddGroup.mk (m_t q)) →
        ∀ q_u ∈ stdTetSet3, ∀ q_b ∈ stdTetSet3,
          zhStdTetEmbed K'.n t q_u = Pi.single (vMap u) 1 →
          zhStdTetEmbed K'.n t q_b = Pi.single b 1 →
          (δ / |h' b - c₁|) * |m_t q_b - m_t q_u| <
            (1 / 16) * det2D (T.2.1 - T.1) (T.2.2 - T.1) /
              (1 + |(T.2.1 - T.1).1| + |(T.2.1 - T.1).2| + |(T.2.2 - T.1).1| + |(T.2.2 - T.1).2|)) ∧
  IsFC1CombMan3 M₂_ext ∧
  Set.InjOn ι₂_ext M₂_ext.carrier ∧
  Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
  Disjoint N_col (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
  Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) ∧
  (ι₂_ext '' M₂_ext.carrier) ⊆ (ι₁_ext '' M₁_ext.carrier) ∧
  N_col ⊆ (ι₁_ext '' M₁_ext.carrier) ∧
  (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂_ext.carrier) ∪ N_col ∧
  IsClosed T_mer ∧
  IsClosed S_mid₂ ∧
  Disjoint T_mer S_mid₂ ∧
  M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ ∧
  wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ ∧
  ι₂_ext '' T_mer =
    A_lo ∪ A_hi ∪
    (ι_K' '' {w ∈ T_K'_m ∪ T_K'_p | ψ' w ∉ QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ)}) ∧
  (ι₂_ext '' M₂_ext.carrier) ∩ N_col = A_lo ∪ A_hi ∧
  X₁ ∩ (ι₂_ext '' M₂_ext.carrier) =
    ι_K' '' {w ∈ T_K'_m ∪ T_K'_p | ψ' w ∉ QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ)} ∧
  N_col ∩ (ι_K' '' T_K'_m) =
    ι_K' '' {w ∈ T_K'_m | ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)} ∧
  N_col ∩ (ι_K' '' T_K'_p) =
    ι_K' '' {w ∈ T_K'_p | ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ)} ∧
  ContinuousOn ψ_ext M₂_ext.carrier ∧
  (∃ G_ext : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ),
    ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) ∧
    (∀ w ∈ M₂_ext.carrier, ∀ w₁ ∈ M₁_ext.carrier,
      ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁ w₁).2.1) ∧
    (∀ w ∈ M₂_ext.carrier, G_ext (1, w) = ψ_ext w)) ∧
  (∀ w ∈ S_mid₂, ψ_ext w = 0)

def Cut2SHTwoBdryCompSpec (N : ℕ)
    (C' : Finset (Fin N))
    (oriC' : List (Fin N × Fin N × Fin N))
    (cyc_m cyc_p : List (Fin N)) : Prop :=
  let trisC' := oriC'.map pbtcTriFinset
  let E_m := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_m.toFinset)
  let E_p := (surf2BdryEdges N trisC').filter (fun e => e ⊆ cyc_p.toFinset)
  oriC' ≠ [] ∧
  trisC'.Nodup ∧
  (∀ τ ∈ oriC', (pbtcTriFinset τ).card = 3 ∧ pbtcTriFinset τ ⊆ C') ∧
  surf2Verts N trisC' = C' ∧
  IsSimpleGraphConn C' trisC' ∧
  3 ≤ cyc_m.length ∧ cyc_m.Nodup ∧
  3 ≤ cyc_p.length ∧ cyc_p.Nodup ∧
  Disjoint cyc_m.toFinset cyc_p.toFinset ∧
  cyc_m.toFinset ⊆ C' ∧
  cyc_p.toFinset ⊆ C' ∧
  surf2BdryEdges N trisC' = E_m ∪ E_p ∧
  (∀ v : Fin N, v ∈ cyc_m ↔ ∃ e ∈ E_m, v ∈ e) ∧
  (∀ v : Fin N, v ∈ cyc_p ↔ ∃ e ∈ E_p, v ∈ e) ∧
  (∀ k : Fin cyc_m.length,
    ({cyc_m[k.val]'k.isLt,
      cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin N)) ∈ E_m) ∧
  (∀ k : Fin cyc_p.length,
    ({cyc_p[k.val]'k.isLt,
      cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin N)) ∈ E_p) ∧
  E_m.card = cyc_m.length ∧
  E_p.card = cyc_p.length ∧
  (∀ e ∈ surf2Edges N trisC',
    (trisC'.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (trisC'.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ τ₁ ∈ oriC', ∀ τ₂ ∈ oriC', τ₁ ≠ τ₂ → ∀ a b : Fin N,
    ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) ∧
  (∀ e ∈ surf2Edges N trisC', e ∉ surf2BdryEdges N trisC' →
    ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriC', pbtcTriHasDirEdge τ a b = true) ∧
  ((∀ k : Fin cyc_m.length,
      ∃ τ ∈ oriC', pbtcTriHasDirEdge τ (cyc_m[k.val]'k.isLt)
        (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
   (∀ k : Fin cyc_m.length,
      ∃ τ ∈ oriC', pbtcTriHasDirEdge τ
        (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        (cyc_m[k.val]'k.isLt) = true)) ∧
  ((∀ k : Fin cyc_p.length,
      ∃ τ ∈ oriC', pbtcTriHasDirEdge τ (cyc_p[k.val]'k.isLt)
        (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
   (∀ k : Fin cyc_p.length,
      ∃ τ ∈ oriC', pbtcTriHasDirEdge τ
        (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        (cyc_p[k.val]'k.isLt) = true)) ∧
  (∀ v ∈ C',
    let lkEdges := (trisC'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges)

noncomputable def rot90Once (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (-x 2) (x 1)


noncomputable def rot90XY (k : ℕ) (x : R3) : R3 :=
  Nat.iterate rot90Once (k % 4) x


def rot2DOnce (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1)


def rot2DXY (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Nat.iterate rot2DOnce (k % 4) p


noncomputable def sScalePos (L δ u : ℝ) : ℝ :=
  min (L * u) L + 8 * δ * max 0 (u - 1)


noncomputable def sScaleInvPos (L δ v : ℝ) : ℝ :=
  min (v / L) 1 + max 0 (v - L) / (8 * δ)


noncomputable def sScaleCoord (L δ t : ℝ) : ℝ :=
  sScalePos L δ (max 0 t) - sScalePos L δ (max 0 (-t))


noncomputable def sScaleCoordInv (L δ y : ℝ) : ℝ :=
  sScaleInvPos L δ (max 0 y) - sScaleInvPos L δ (max 0 (-y))


noncomputable def lHexRadFwd (u₁ : ℝ) : ℝ :=
  min 0 (u₁ + 1) + min 4 (max 0 (2 * (u₁ + 1))) + max 0 (u₁ - 1)


noncomputable def lHexRadInv (R : ℝ) : ℝ :=
  min (-1) (R - 1) + min 2 (max 0 (R / 2)) + max 0 (R - 4)


noncomputable def lHexPsiFwd (G s : ℝ) : ℝ :=
  min 0 (-(1 / 4 : ℝ) * (s - 1)) + max 0 (max (1 - s) (G - 7 * s))


noncomputable def lHexPsiInv (G ψ : ℝ) : ℝ :=
  max (1 - 4 * ψ) (max (1 - ψ) ((G - ψ) / 7))


noncomputable def lHexFwd2D (Rm u₁ u₂ : ℝ) : ℝ × ℝ :=
  let R := lHexRadFwd u₁
  let G := R + 15 / 8
  (Rm - 15 / 8 + lHexPsiFwd G (max 0 u₂),
   Rm - 15 / 8 + lHexPsiFwd G (max 0 (-u₂)))


noncomputable def lHexInv2D (Rm x₁ x₂ : ℝ) : ℝ × ℝ :=
  let X₁ := x₁ - Rm
  let X₂ := x₂ - Rm
  let R := max X₁ X₂
  let G := R + 15 / 8
  (lHexRadInv R,
   max 0 (lHexPsiInv G (X₁ + 15 / 8)) - max 0 (lHexPsiInv G (X₂ + 15 / 8)))


def shellCollarTwoDom (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ + δ_x ∧
    Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 8 ∧
    (c₁ - δ_x ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 8 ∨
      Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|))}


def shellCollarDom (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | x ∈ oneHandleShellDom c₁ Rm (Rm + 4) ∧
    (c₁ - δ_x ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 8 ∨
      Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|))}


def shellCollarInnerDom (c₁ δ_x Rm : ℝ) : Set R3 :=
  {x : R3 | x ∈ oneHandleShellDom c₁ Rm (Rm + 4) ∧
    (c₁ - δ_x / 2 ≤ |x 0| ∨ max (|x 1|) (|x 2|) ≤ Rm + 1 / 16 ∨
      Rm + 4 - 1 / 16 ≤ max (|x 1|) (|x 2|))}


def eastMeridSlabDom (c₁ Rm cj w : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 ∧ |x 2 - cj| ≤ w}


def IsShellCollarAndClampedPA (η : ℝ) (h_tilde h_tilde_inv : R3 → R3) (m : ℕ)
    (B_m B_m1 : Set R3) (α_m α_m1 : R3 → R3)
    (cells_Wm : List PolyCell3) (β_sh β_sh_inv : R3 → R3) (Pi_m : R3 → ℝ × ℝ) : Prop :=
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let Rm : ℝ := (4 * m : ℝ)
  let W_m : Set R3 := B_m1 \ (interior B_m ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let C_in : Set R3 := shellCollarInnerDom c₁ δ_x Rm
  IsCompact W_m ∧
  IsPolyCellPartition W_m cells_Wm ∧
  interior W_m = interior B_m1 \ B_m ∧
  W_m \ interior W_m =
    α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm} ∪
    α_m1 '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4} ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ Rm ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4} ∧
  IsPLHomeoOn C_two (β_sh '' C_two) β_sh β_sh_inv ∧
  IsPLHomeoOn C_sh (β_sh '' C_sh) β_sh β_sh_inv ∧
  W_m ∩ (β_sh '' C_two) = β_sh '' C_sh ∧
  β_sh '' C_sh ⊆ W_m ∧
  (∀ x ∈ C_two, c₁ - δ_x ≤ |x 0| → β_sh x = h_tilde x) ∧
  (∀ x ∈ C_two, |x 0| ≤ c₁ - δ_x → max (|x 1|) (|x 2|) ≤ Rm + 1 / 8 → β_sh x = α_m x) ∧
  (∀ x ∈ C_two, |x 0| ≤ c₁ - δ_x → Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|) → β_sh x = α_m1 x) ∧
  (∀ x ∈ C_sh, |x 0| = c₁ → β_sh x = h_tilde x) ∧
  (∀ x ∈ C_sh, max (|x 1|) (|x 2|) = Rm → β_sh x = α_m x) ∧
  (∀ x ∈ C_sh, max (|x 1|) (|x 2|) = Rm + 4 → β_sh x = α_m1 x) ∧
  (∀ x ∈ C_sh, β_sh x ∈ W_m \ interior W_m ↔
    |x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4) ∧
  IsGlobalPA (fun z => (Pi_m z).1) ∧
  IsGlobalPA (fun z => (Pi_m z).2) ∧
  (∀ x ∈ C_in, Pi_m (β_sh x) = (x 1, x 2)) ∧
  (∀ z ∈ W_m, |(Pi_m z).1 - h_tilde_inv z 1| ≤ 1 / 4 ∧ |(Pi_m z).2 - h_tilde_inv z 2| ≤ 1 / 4)


def IsEastMeridionalWideSlab (η : ℝ) (h_tilde : R3 → R3) (m : ℕ)
    (W_m : Set R3) (α_m α_m1 : R3 → R3) (cj : ℝ) (G_wide : R3 → R3) : Prop :=
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let Rm : ℝ := (4 * m : ℝ)
  let S_wide : Set R3 := eastMeridSlabDom c₁ Rm cj (5 / 32)
  IsPiecewiseAffineMapOn S_wide G_wide ∧
  Set.InjOn G_wide S_wide ∧
  G_wide '' S_wide ⊆ W_m ∧
  G_wide '' S_wide ⊆ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
    Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8} ∧
  (∀ x ∈ S_wide, |x 0| = c₁ → G_wide x = h_tilde x) ∧
  (∀ x ∈ S_wide, x 1 = Rm → G_wide x = α_m x) ∧
  (∀ x ∈ S_wide, x 1 = Rm + 4 → G_wide x = α_m1 x) ∧
  (∀ x ∈ S_wide, G_wide x ∈ W_m \ interior W_m ↔
    |x 0| = c₁ ∨ x 1 = Rm ∨ x 1 = Rm + 4)

def egbOther3 (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | _ => (0, 1, 2)


def egbRidgePairs (i : Fin 4) : List (Fin 4 × Fin 4) :=
  let o := egbOther3 i
  [(o.1, o.2.1), (o.1, o.2.2), (o.2.1, o.2.2)]


noncomputable def egbOrientPos {n : ℕ} (P : Fin n → R3) (a b c d : Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if 0 < det3Vec (P b - P a) (P c - P a) (P d - P a) then
    (a, b, c, d)
  else
    (a, b, d, c)


noncomputable def egbBotTet {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (i : Fin 4) :
    Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) :=
  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  let o := egbOther3 i
  egbOrientPos pos_G (omfgCentVert N_out i)
    (omfgVr3Vert N_out o.1) (omfgVr3Vert N_out o.2.1) (omfgVr3Vert N_out o.2.2)


noncomputable def egbTopTets {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out)) (i : Fin 4) :
    List (Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12)) :=
  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  (topTris i).map (fun τ =>
    egbOrientPos pos_G (omfgCentVert N_out i)
      (Fin.castAdd 12 τ.1) (Fin.castAdd 12 τ.2.1) (Fin.castAdd 12 τ.2.2))


noncomputable def egbLatPairTets {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)) (i lo hi : Fin 4) :
    List (Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12)) :=
  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  let ch := ridgeChain lo hi
  if hch : 2 ≤ ch.length then
    ((List.finRange (ch.length - 1)).map (fun s =>
      egbOrientPos pos_G (omfgCentVert N_out i) (omfgVr3Vert N_out lo)
        (Fin.castAdd 12 (ch[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _))))
        (Fin.castAdd 12 (ch[s.val + 1]'(Nat.add_lt_of_lt_sub s.isLt))))) ++
    [egbOrientPos pos_G (omfgCentVert N_out i) (omfgVr3Vert N_out lo)
      (Fin.castAdd 12 (ch[ch.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hch)
        Nat.zero_lt_one)))
      (omfgVr3Vert N_out hi)]
  else
    []


noncomputable def egbFrustTets {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
    (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)) (i : Fin 4) :
    List (Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12)) :=
  [egbBotTet r₂ r₃ r_mid pos_V i] ++
  egbTopTets r₂ r₃ r_mid pos_V topTris i ++
  (egbRidgePairs i).flatMap (fun p => egbLatPairTets r₂ r₃ r_mid pos_V ridgeChain i p.1 p.2)


noncomputable def egbFrustAllTets {N_out : ℕ} (r₂ r₃ r_mid : ℝ) (pos_V : Fin N_out → R3)
    (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
    (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)) :
    List (Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12)) :=
  (List.finRange 4).flatMap (egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain)


def egbShell12Tets (N_out : ℕ) :
    List (Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12) × Fin (N_out + 12)) :=
  wtShell12Pattern.map (omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out))

def Cut2ADCFPosetAndSeamSpec (W₁₁ : ZHCombMan3)
    (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_box₁ : R3 → (Fin K₁.n → ℝ))
    (cells_E₁ : List PolyCell3)
    (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (δ_surg : ℝ)
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref := fc1SurfTris K' X₀_ref
  let tris' := fc1SurfTris K' X₀'
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀')) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ tris_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ tris' ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) ∧
  (∀ e' ∈ surf2Edges K'.n tris',
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_neg ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_pos) ∧
  (∀ f' ∈ tris_ref,
    ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ q 0 ≤ 0} ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| ≤ 3 / 4 ∧ 0 ≤ q 0}) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty →
    ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg ∧
      dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_surg) ∧
  (∀ t' ∈ K'.tets,
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
      (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
    (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
    ∃ H ∈ cells_E₁,
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
      ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
       (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∧
  (∀ t' ∈ K'.tets,
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ E_box₁ '' closedCube3 (15 / 16) ∧
      ∃ H ∈ cells_E₁,
        let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
        (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          B_H (ι_ref z) ∈ polyCellSet H ∩ closedCube3 (15 / 16) ∧
          E_box₁ (B_H (ι_ref z)) = ι_ref z) ∧
        (((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            3 / 4 ≤ max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|)) ∧
          ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
           (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∨
    (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
      K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) ∧
      ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16) →
        ∃ s' ⊆ zhTetFinset t', z ∈ zhSimplexCarrier K'.n s' ∧
          ∃ H ∈ cells_E₁,
            let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
            ∀ w ∈ zhSimplexCarrier K'.n s',
              B_H (ι_ref w) ∈ polyCellSet H ∧
              cubeNorm3 (B_H (ι_ref w)) = 15 / 16 ∧
              E_box₁ (B_H (ι_ref w)) = ι_ref w)) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (s' ⊆ X₀_ref → ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
    (s' ⊆ X₀' →
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all \ A_open ∨
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∨
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos)) ∧
  (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
    (∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
      (ι_ref z ∈ S_all → s' ⊆ X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ S_all) ∧
      (ι_ref z ∈ D_neg →
        s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_neg ∧
        ∃ H ∈ cells_E₁, ∀ w ∈ zhSimplexCarrier K'.n s',
          cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) ∈ polyCellSet H ∧
          E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)) = ι_ref w) ∧
      (ι_ref z ∈ D_pos →
        s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_pos ∧
        ∃ H ∈ cells_E₁, ∀ w ∈ zhSimplexCarrier K'.n s',
          cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) ∈ polyCellSet H ∧
          E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)) = ι_ref w))) ∧
  (∀ t' ∈ K'.tets, ∀ f' ⊆ zhTetFinset t', f'.card = 3 →
    (ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) →
    ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
      (∀ v ∈ zhTetFinset t', 0 < z v) →
      ∀ q_z ∈ openCube3 (15 / 16), E_box₁ q_z = ι_ref z →
        max (|q_z 0|) (|q_z 1|) < 3 / 4 →
        ((|q_z 2| < 3 / 4 →
          ∀ v' ∈ zhTetFinset t' \ f',
            ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
              max (|q 0|) (|q 1|) < 3 / 4 ∧ |q 2| < 3 / 4) ∧
         (3 / 4 < |q_z 2| →
          ∀ v' ∈ zhTetFinset t' \ f',
            ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
              max (|q 0|) (|q 1|) < 3 / 4 ∧ 3 / 4 < |q 2|)))

open Classical in
noncomputable def cut2shWeightedBaryMap (M : ZHCombMan3) (X_opp : Finset (Fin M.n))
    (ε_col : ℝ) : (Fin (fc1cSdCard M) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) where
  toFun w := ∑ j : Fin (fc1cSdCard M),
    w j • cut2shWeightedBary M.n X_opp ε_col ((fc1cSdEquiv M).symm j).1
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def Cut2SHPerimArcSpec (N : ℕ) (cyc : List (Fin N))
    (Φ : ℝ × ℝ → (Fin N → ℝ)) (k_start n : ℕ) (b_fwd : Bool)
    (w_arc : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn w_arc (Set.Icc (0 : ℝ) 1) ∧
  Set.InjOn w_arc (Set.Icc (0 : ℝ) 1) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1,
    w_arc s ∈ closedSquare2 1 ∧ max (|(w_arc s).1|) (|(w_arc s).2|) = 1) ∧
  (∀ (hcyc_pos : 0 < cyc.length), ∀ s ∈ Set.Icc (0 : ℝ) 1,
    Φ (w_arc s) =
      fc1cInterpChain
        (List.ofFn (fun r : Fin (n + 1) =>
          (Pi.single
            (cyc[(if b_fwd then k_start + r.val else k_start + (n - r.val)) % cyc.length]'
              (Nat.mod_lt _ hcyc_pos))
            (1 : ℝ) : Fin N → ℝ)))
        s) ∧
  (∃ pts : List ℝ,
    2 ≤ pts.length ∧
    (∀ h0 : 0 < pts.length, pts[0]'h0 = 0) ∧
    (∀ hL : pts.length - 1 < pts.length, pts[pts.length - 1]'hL = 1) ∧
    (∀ (j : ℕ) (hj : j + 1 < pts.length), pts[j]'(Nat.lt_of_succ_lt hj) < pts[j + 1]'hj) ∧
    (∀ (j : ℕ) (hj : j + 1 < pts.length),
      ∃ A_j B_j : ℝ × ℝ,
        ∀ s ∈ Set.Icc (pts[j]'(Nat.lt_of_succ_lt hj)) (pts[j + 1]'hj),
          w_arc s = A_j + s • B_j))


open Classical in
noncomputable def cut2shSectorPrismEval {n : ℕ} (X_opp : Finset (Fin n)) (ε_col : ℝ)
    (u u₁ u₂ : Fin n) (rh : List (Finset (Fin n)))
    (Ψ_lid : ℝ × ℝ → (Fin n → ℝ)) (w_arc : ℝ → ℝ × ℝ) (x : R3) : Fin n → ℝ :=
  let α₁ := x 0
  let α₂ := x 1
  let τ := x 2
  let e_u : Fin n → ℝ := Pi.single u 1
  let b_e := simpBarycenter n {u, u₁}
  let b_f := simpBarycenter n {u, u₁, u₂}
  let b_last := cut2shWeightedBary n X_opp ε_col (rh.getLastD {u, u₁, u₂})
  let rimBarys := rh.map (cut2shWeightedBary n X_opp ε_col)
  if τ ≤ α₂ then
    (1 - α₁ - α₂) • e_u + α₁ • b_e + (α₂ - τ) • b_f + τ • b_last
  else if τ ≤ α₁ + α₂ then
    (1 - α₁ - α₂) • e_u + (α₁ + α₂ - τ) • b_e + τ • fc1cInterpChain rimBarys (α₂ / τ)
  else
    let g := α₁ + α₂
    let w : ℝ × ℝ := if g ≤ 0 then (0, 0) else g • w_arc (α₂ / g)
    (1 - τ) • e_u + τ • Ψ_lid ((1 / τ) • w)


open Classical in
noncomputable def cut2shBuildCupMap (K_sd : ZHCombMan3) (X₀_sd : Finset (Fin K_sd.n))
    (_σ_sd : Fin K_sd.n → ℤ) (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
    (C_sd : Finset (Fin K_sd.n)) (ε_star : ℤ) (ε_col : ℝ)
    (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
      Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
    (Ψ_lid_of : Fin (K_sd.n + X₀_sd.card) → ℝ × ℝ → (Fin (K_sd.n + X₀_sd.card) → ℝ))
    (w_arc_of : Fin (K_sd.n + X₀_sd.card) → Fin (K_sd.n + X₀_sd.card) →
      Fin (K_sd.n + X₀_sd.card) → ℝ → ℝ × ℝ)
    (p : (Fin (K_sd.n + X₀_sd.card) → ℝ) × ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ :=
  let M_n := K_sd.n + X₀_sd.card
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let X_opp := X₀_sd.image emb_opp
  let C_opp := C_sd.image emb_opp
  let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
    (fun f => f.image emb_opp)
  let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
  let z_top := p.1
  let τ := p.2
  if h : ∃ σ : Fin M_n × Fin M_n × Fin M_n,
      σ.1 ∈ V_act ∧ σ.2.1 ≠ σ.1 ∧ σ.2.2 ≠ σ.1 ∧ σ.2.1 ≠ σ.2.2 ∧
      ({σ.1, σ.2.1, σ.2.2} : Finset (Fin M_n)) ∈ tris_C_opp ∧
      z_top ∈ simplexCarrier M_n {σ.1, σ.2.1, σ.2.2} ∧
      z_top σ.2.2 ≤ z_top σ.2.1 ∧ z_top σ.2.1 ≤ z_top σ.1 then
    let σ := Classical.choose h
    let u := σ.1
    let u₁ := σ.2.1
    let u₂ := σ.2.2
    let x : R3 := BraidClosure.mkR3 (2 * (z_top u₁ - z_top u₂)) (3 * z_top u₂) τ
    cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
      (Ψ_lid_of u) (w_arc_of u u₁ u₂) x
  else
    z_top

noncomputable def mheCapSeamPlanes (σ : ℝ) : List (R3 × ℝ) :=
  [(BraidClosure.mkR3 1 0 0, 0),
   (BraidClosure.mkR3 0 1 0, 0),
   (BraidClosure.mkR3 1 (-1) 0, 0),
   (BraidClosure.mkR3 1 1 0, 0),
   (BraidClosure.mkR3 1 0 (2 * σ), 2),
   (BraidClosure.mkR3 1 0 (-2 * σ), -2),
   (BraidClosure.mkR3 0 1 (2 * σ), 2),
   (BraidClosure.mkR3 0 1 (-2 * σ), -2)]

def mfgTriFinset {n : ℕ} (τ : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {τ.1, τ.2.1, τ.2.2}


def mfgOther3 (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | _ => (0, 1, 2)


def mfgRidgePairs (i : Fin 4) : List (Fin 4 × Fin 4) :=
  let o := mfgOther3 i
  [(o.1, o.2.1), (o.1, o.2.2), (o.2.1, o.2.2)]


def mfgMinOther (lo hi : Fin 4) : Fin 4 :=
  if lo ≠ 0 ∧ hi ≠ 0 then 0 else if lo ≠ 1 ∧ hi ≠ 1 then 1 else 2


def mfgMaxOther (lo hi : Fin 4) : Fin 4 :=
  if lo ≠ 3 ∧ hi ≠ 3 then 3 else if lo ≠ 2 ∧ hi ≠ 2 then 2 else 1


def mfgCompRidge (i m : Fin 4) : Fin 4 × Fin 4 :=
  (mfgMinOther i m, mfgMaxOther i m)


def mfgCentVert (N_keep : ℕ) (i : Fin 4) : Fin (N_keep + 12) :=
  Fin.natAdd N_keep ⟨i.val, by omega⟩


def mfgVr3Vert (N_keep : ℕ) (j : Fin 4) : Fin (N_keep + 12) :=
  Fin.natAdd N_keep ⟨4 + j.val, by omega⟩


def mfgVr2Vert (N_keep : ℕ) (j : Fin 4) : Fin (N_keep + 12) :=
  Fin.natAdd N_keep ⟨8 + j.val, by omega⟩


noncomputable def mfgFrustCent (r'_3 r_mid : ℝ) (i : Fin 4) : R3 :=
  let o := mfgOther3 i
  (1 / 6 : ℝ) • (wtHomTetVert r'_3 o.1 + wtHomTetVert r'_3 o.2.1 + wtHomTetVert r'_3 o.2.2 +
                 wtHomTetVert r_mid o.1 + wtHomTetVert r_mid o.2.1 + wtHomTetVert r_mid o.2.2)


noncomputable def mfgNewPos (r₂ r'_3 r_mid : ℝ) (k : Fin 12) : R3 :=
  if h4 : k.val < 4 then
    mfgFrustCent r'_3 r_mid ⟨k.val, h4⟩
  else if h8 : k.val < 8 then
    wtHomTetVert r'_3 ⟨k.val - 4, by omega⟩
  else
    wtHomTetVert r₂ ⟨k.val - 8, by omega⟩


noncomputable def mfgPosGraft (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ} (pos_V : Fin N_keep → R3) :
    Fin (N_keep + 12) → R3 :=
  Fin.addCases pos_V (mfgNewPos r₂ r'_3 r_mid)


def mfgDedupByFinset {α β : Type} [DecidableEq β] (f : α → β) : List α → List α
  | [] => []
  | x :: xs =>
      let rest := mfgDedupByFinset f xs
      if f x ∈ rest.map f then rest else x :: rest


noncomputable def mfgRidgeChain (r_mid : ℝ) {N_keep : ℕ}
    (V_mid : Finset (Fin N_keep)) (pos_V : Fin N_keep → R3) (lo hi : Fin 4) :
    List (Fin N_keep) :=
  let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
  let raw := (List.finRange N_keep).filter (fun u =>
    @decide (u ∈ V_mid ∧ pos_V u ∈ E_seg) (Classical.propDecidable _))
  raw.mergeSort (fun u v =>
    @decide (mheTetFaceCoord hi (pos_V u) ≤ mheTetFaceCoord hi (pos_V v))
      (Classical.propDecidable _))


noncomputable def mfgOrientPos {n : ℕ} (P : Fin n → R3) (a b c d : Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if @decide (0 < det3Vec (P b - P a) (P c - P a) (P d - P a)) (Classical.propDecidable _) then
    (a, b, c, d)
  else
    (a, b, d, c)


noncomputable def mfgBotTet (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ}
    (pos_V : Fin N_keep → R3) (i : Fin 4) :
    Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) :=
  let o := mfgOther3 i
  mfgOrientPos (mfgPosGraft r₂ r'_3 r_mid pos_V) (mfgCentVert N_keep i)
    (mfgVr3Vert N_keep o.1) (mfgVr3Vert N_keep o.2.1) (mfgVr3Vert N_keep o.2.2)


noncomputable def mfgTopTets (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ}
    (pos_V : Fin N_keep → R3)
    (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep)) (i : Fin 4) :
    List (Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)) :=
  (trisD i).map (fun τ =>
    mfgOrientPos (mfgPosGraft r₂ r'_3 r_mid pos_V) (mfgCentVert N_keep i)
      (Fin.castAdd 12 τ.1) (Fin.castAdd 12 τ.2.1) (Fin.castAdd 12 τ.2.2))


noncomputable def mfgLatPairTets (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ}
    (pos_V : Fin N_keep → R3) (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep))
    (i lo hi : Fin 4) :
    List (Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)) :=
  let ch := ridgeCh lo hi
  if h2 : 2 ≤ ch.length then
    let P := mfgPosGraft r₂ r'_3 r_mid pos_V
    let segs := (List.finRange (ch.length - 1)).map (fun (s : Fin (ch.length - 1)) =>
      have hs0 : s.val < ch.length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
      have hs1 : s.val + 1 < ch.length := Nat.add_lt_of_lt_sub s.isLt
      mfgOrientPos P (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
        (Fin.castAdd 12 (ch[s.val]'hs0)) (Fin.castAdd 12 (ch[s.val + 1]'hs1)))
    let cap := mfgOrientPos P (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
      (Fin.castAdd 12 (ch[ch.length - 1]'(by omega))) (mfgVr3Vert N_keep hi)
    segs ++ [cap]
  else []


noncomputable def mfgFrustTets (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ}
    (pos_V : Fin N_keep → R3)
    (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
    (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)) (i : Fin 4) :
    List (Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)) :=
  [mfgBotTet r₂ r'_3 r_mid pos_V i] ++
  mfgTopTets r₂ r'_3 r_mid pos_V trisD i ++
  (mfgRidgePairs i).flatMap (fun p => mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i p.1 p.2)


noncomputable def mfgFrustAllTets (r₂ r'_3 r_mid : ℝ) {N_keep : ℕ}
    (pos_V : Fin N_keep → R3)
    (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
    (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)) :
    List (Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)) :=
  (List.finRange 4).flatMap (mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh)


def mfgShellPatTet {n : ℕ} (v_r2 v_r3' : Fin 4 → Fin n)
    (pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) :
    Fin n × Fin n × Fin n × Fin n :=
  let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3' pat.1
  let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3' pat.2.1
  let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3' pat.2.2.1
  let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3' pat.2.2.2.1
  (u0, u1, u2, u3)


def mfgShell12Tets (N_keep : ℕ) :
    List (Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)) :=
  wtShell12Pattern.map (mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep))


def IsMFGSeamSpec (r_mid : ℝ) (N_keep : ℕ)
    (V_mid : Finset (Fin N_keep))
    (pos_V : Fin N_keep → R3)
    (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
    (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)) : Prop :=
  Set.InjOn pos_V (V_mid : Set (Fin N_keep)) ∧
  Set.InjOn (Fintype.linearCombination ℝ pos_V)
    {w : Fin N_keep → ℝ | ∃ i : Fin 4, ∃ τ ∈ trisD i, w ∈ zhSimplexCarrier N_keep (mfgTriFinset τ)} ∧
  (∀ i : Fin 4,
    ((trisD i).map mfgTriFinset).Nodup ∧
    (∀ τ ∈ trisD i,
      (mfgTriFinset τ).card = 3 ∧
      mfgTriFinset τ ⊆ V_mid ∧
      ∀ u ∈ mfgTriFinset τ,
        pos_V u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i (pos_V u) = (1 - r_mid) / 4) ∧
    (⋃ τ ∈ trisD i, (Fintype.linearCombination ℝ pos_V) '' zhSimplexCarrier N_keep (mfgTriFinset τ)) =
      {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}) ∧
  (∀ lo hi : Fin 4, lo < hi →
    let ch := ridgeCh lo hi
    2 ≤ ch.length ∧
    ch.Nodup ∧
    (∀ u : Fin N_keep, u ∈ ch ↔
      u ∈ V_mid ∧ pos_V u ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)) ∧
    (∀ h0 : 0 < ch.length, pos_V (ch[0]'h0) = wtHomTetVert r_mid lo) ∧
    (∀ hm : ch.length - 1 < ch.length, pos_V (ch[ch.length - 1]'hm) = wtHomTetVert r_mid hi) ∧
    (∀ (s : ℕ) (hs : s + 1 < ch.length),
      mheTetFaceCoord hi (pos_V (ch[s]'(Nat.lt_of_succ_lt hs))) <
        mheTetFaceCoord hi (pos_V (ch[s + 1]'hs)) ∧
      ∀ i : Fin 4, lo ≠ i → hi ≠ i →
        ∃ τ ∈ trisD i,
          ({ch[s]'(Nat.lt_of_succ_lt hs), ch[s + 1]'hs} : Finset (Fin N_keep)) ⊆ mfgTriFinset τ))

def isStradTri (c : ℝ) (t : R3 × R3 × R3) : Prop :=
  (∃ u ∈ surfTriVertList t, u 2 < c) ∧ (∃ w ∈ surfTriVertList t, c < w 2)


noncomputable def stradTris (K : List (R3 × R3 × R3)) (c : ℝ) : List (R3 × R3 × R3) :=
  K.filter (fun t => @decide (isStradTri c t) (Classical.propDecidable _))


def revKeepHead {α : Type} (L : List α) : List α :=
  match L with
  | [] => []
  | x :: xs => x :: xs.reverse


noncomputable def shoelace2D (P : List (ℝ × ℝ)) : ℝ :=
  ((List.finRange P.length).map (fun i =>
    let next := (i.val + 1) % P.length
    have hn : next < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    det2D (P[i.val]'i.isLt) (P[next]'hn))).sum

noncomputable def cspe_shoelace (Q : List (ℝ × ℝ)) : ℝ :=
  ((List.finRange Q.length).map (fun i =>
    det2D (Q[i.val]'i.isLt)
      (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).sum


def cspe_IsBoundedEar (Q : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (i : Fin Q.length) : Prop :=
  let n := Q.length
  let hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let a := Q[(i.val + n - 1) % n]'(Nat.mod_lt _ hn)
  let b := Q[i.val]'i.isLt
  let c := Q[(i.val + 1) % n]'(Nat.mod_lt _ hn)
  IsStrictEmptyEarSq4 Q i ∧ triHull2D (a, b, c) ⊆ D


def cspe_HasTwoBoundedEars (Q : List (ℝ × ℝ)) (D : Set (ℝ × ℝ)) : Prop :=
  ∃ i₁ i₂ : Fin Q.length,
    i₁.val ≠ i₂.val ∧
    (i₁.val + 1) % Q.length ≠ i₂.val ∧
    (i₂.val + 1) % Q.length ≠ i₁.val ∧
    cspe_IsBoundedEar Q D i₁ ∧
    cspe_IsBoundedEar Q D i₂


def cspe_embNat (w_val r : ℕ) : ℕ :=
  if r < w_val then r else r + 1


def cspe_embFin {m' m : ℕ} (hm' : m' + 1 = m) (w : Fin m) (r : Fin m') : Fin m :=
  ⟨cspe_embNat w.val r.val, by
    have hr := r.isLt
    have hw := w.isLt
    dsimp [cspe_embNat]
    split_ifs <;> omega⟩


def cspe_projFin {m' m : ℕ} (hm' : m' + 1 = m) (w i : Fin m) (hne : i ≠ w) : Fin m' :=
  ⟨if i.val < w.val then i.val else i.val - 1, by
    have hi := i.isLt
    have hw := w.isLt
    have hne_val : i.val ≠ w.val := fun h => hne (Fin.ext h)
    split_ifs <;> omega⟩


def cspe_mapTri {a b : ℕ} (f : Fin a → Fin b) (t : Fin a × Fin a × Fin a) :
    Fin b × Fin b × Fin b :=
  (f t.1, f t.2.1, f t.2.2)


def cspe_stepEarIdx {m' m : ℕ} (hm' : m' + 1 = m) (w : Fin m)
    (ear_idx' : List (Fin m' × Fin m' × Fin m')) :
    List (Fin m × Fin m × Fin m) :=
  let hm_pos : 0 < m := Nat.zero_lt_of_lt w.isLt
  let w_prev : Fin m := ⟨(w.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  let w_next : Fin m := ⟨(w.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  (w_prev, w, w_next) :: ear_idx'.map (cspe_mapTri (cspe_embFin hm' w))


def cspe_stepRk {m' m : ℕ} (hm' : m' + 1 = m) (w : Fin m)
    (rk' : Fin m' → ℕ) (i : Fin m) : ℕ :=
  if h : i = w then m - 1 else rk' (cspe_projFin hm' w i h)


def cspe_CombEarShelling (m : ℕ)
    (ear_idx : List (Fin m × Fin m × Fin m))
    (rk : Fin m → ℕ) : Prop :=
  ear_idx.length + 2 = m ∧
  (∀ h0 : 0 < m, rk ⟨0, h0⟩ = 0) ∧
  Set.BijOn (fun i : Fin m => rk i) {i : Fin m | 0 < i.val} (Set.Icc 1 (m - 1)) ∧
  (∀ i : Fin m, 0 < i.val →
    ∃ fan : List (Fin m),
      2 ≤ fan.length ∧
      fan.Nodup ∧
      (∀ u ∈ fan, u ≠ i) ∧
      fan[0]? = some ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∧
      fan[fan.length - 1]? = some ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∧
      (∀ t ∈ ear_idx, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ↔
        ∃ r : ℕ, ∃ hr : r + 1 < fan.length,
          let u := fan[r]'(Nat.lt_of_succ_lt hr)
          let v := fan[r + 1]'hr
          t = (i, u, v) ∨ t = (u, v, i) ∨ t = (v, i, u)) ∧
      (∃ a b : ℕ, a ≤ b ∧ b < fan.length ∧
        ∀ r : Fin fan.length, rk (fan[r.val]'r.isLt) < rk i ↔ a ≤ r.val ∧ r.val ≤ b)) ∧
  (∀ k : Fin m,
    let kn : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    ∃ t ∈ ear_idx,
      (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) ∧
      (kn = t.1 ∨ kn = t.2.1 ∨ kn = t.2.2)) ∧
  (∀ u v : Fin m,
    u ≠ v →
    (∃! t : Fin m × Fin m × Fin m,
      t ∈ ear_idx ∧
      (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)) →
    v.val = (u.val + 1) % m ∨ u.val = (v.val + 1) % m)

noncomputable def cut2eaSeamLine (zm0 zp0_sh x₀ : ℝ) : ℝ :=
  4 * (1 / 8 - x₀) * zm0 + 4 * (x₀ + 1 / 8) * zp0_sh


def cut2eaFundSet (zm0 zp0_sh : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    -(1 / 8 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 8 ∧
    cut2eaSeamLine zm0 zp0_sh p.1 ≤ p.2 ∧ p.2 ≤ cut2eaSeamLine zm0 zp0_sh p.1 + 1}


def cut2eaHalfFundSet (zm0 zp0_sh : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    -(1 / 8 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 8 ∧
    cut2eaSeamLine zm0 zp0_sh p.1 < p.2 ∧ p.2 ≤ cut2eaSeamLine zm0 zp0_sh p.1 + 1}


noncomputable def cut2eaParaPoly (M L_m L_p : ℕ)
    (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ) : List (ℝ × ℝ) :=
  (List.range M).map (fun r : ℕ =>
    let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
    (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀)) ++
  (List.finRange L_p).map (fun j : Fin L_p =>
    ((1 / 8 : ℝ), zp_sh j.castSucc)) ++
  (List.range M).map (fun r : ℕ =>
    let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
    (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1)) ++
  (List.finRange L_m).map (fun s : Fin L_m =>
    (-(1 / 8 : ℝ), z_m_sd ⟨L_m - s.val, by omega⟩))


noncomputable def cut2eaSubdivPolyOnce (Q : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (List.finRange Q.length).flatMap (fun i : Fin Q.length =>
    let q0 := Q[i.val]'i.isLt
    let q1 := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    [q0, (1 / 2 : ℝ) • (q0 + q1)])


noncomputable def cut2eaMidSubdivOnce
    (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  pTris.flatMap (fun T =>
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
    [(T.1, m01, m20), (m01, T.2.1, m12), (m20, m12, T.2.2), (m12, m20, m01)])


def cut2eaSouthBdrySet (N_D : ℕ) (cyc_D : List (Fin N_D)) (M : ℕ) : Set (Fin N_D → ℝ) :=
  {z : Fin N_D → ℝ |
    ∃ (r : ℕ) (h0 : r < cyc_D.length) (h1 : r + 1 < cyc_D.length) (α : ℝ),
      r < M ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
      z = (1 - α) • Pi.single (cyc_D[r]'h0) (1 : ℝ) +
          α • Pi.single (cyc_D[r + 1]'h1) (1 : ℝ)}


def IsCut2EASeamPreparedAnnulus {N₁ : ℕ}
    (tris_ann : List (CombTri N₁))
    (cyc_m cyc_p : List (Fin N₁))
    (z_m : Fin (cyc_m.length + 1) → ℝ)
    (z_p : Fin (cyc_p.length + 1) → ℝ)
    (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd : List (Fin N_sd))
    (z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ)
    (z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ)
    (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
    (γ_seam : List (Fin N_sd)) : Prop :=
  let F₁_std := tris_ann.map dTriFinset
  let F_sd := tris_sd.map dTriFinset
  IsCut2EOriAnnulus2 N_sd tris_sd cyc_m_sd cyc_p_sd ∧
  Set.InjOn ι_sd (surf2Carrier N_sd F_sd) ∧
  ι_sd '' (surf2Carrier N_sd F_sd) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃ u : Fin N_sd, ι_sd (Pi.single u (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
  (∀ t ∈ tris_sd, ∃ σ ∈ tris_ann,
    (∀ u ∈ dTriFinset t, ι_sd (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
    let p0 := ι_sd (Pi.single t.1 (1 : ℝ))
    let p1 := ι_sd (Pi.single t.2.1 (1 : ℝ))
    let p2 := ι_sd (Pi.single t.2.2 (1 : ℝ))
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) ∧
  z_m_sd (Fin.last cyc_m_sd.length) = z_m_sd 0 + 1 ∧
  z_p_sd (Fin.last cyc_p_sd.length) = z_p_sd 0 + 1 ∧
  (∀ s : Fin cyc_m_sd.length, z_m_sd s.castSucc < z_m_sd s.succ) ∧
  (∀ j : Fin cyc_p_sd.length, z_p_sd j.castSucc < z_p_sd j.succ) ∧
  (∀ s : Fin cyc_m_sd.length, ∃ (i : Fin cyc_m.length) (α₀ α₁ : ℝ),
    0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      let α := (1 - β) * α₀ + β * α₁
      ι_sd ((1 - β) • Pi.single (cyc_m_sd[s.val]'s.isLt) (1 : ℝ) +
            β • Pi.single (cyc_m_sd[(s.val + 1) % cyc_m_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))) (1 : ℝ)) =
        (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk ((1 - β) * z_m_sd s.castSucc + β * z_m_sd s.succ) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ)) ∧
  (∀ j : Fin cyc_p_sd.length, ∃ (i : Fin cyc_p.length) (α₀ α₁ : ℝ),
    0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      let α := (1 - β) * α₀ + β * α₁
      ι_sd ((1 - β) • Pi.single (cyc_p_sd[j.val]'j.isLt) (1 : ℝ) +
            β • Pi.single (cyc_p_sd[(j.val + 1) % cyc_p_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) (1 : ℝ)) =
        (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ)) ∧
  5 ≤ γ_seam.length ∧
  γ_seam.Nodup ∧
  (∀ h0g : 0 < γ_seam.length, ∀ h0m : 0 < cyc_m_sd.length,
    γ_seam[0]'h0g = cyc_m_sd[0]'h0m) ∧
  (∀ hLg : γ_seam.length - 1 < γ_seam.length, ∀ h0p : 0 < cyc_p_sd.length,
    γ_seam[γ_seam.length - 1]'hLg = cyc_p_sd[0]'h0p) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < γ_seam.length,
    (0 < r → γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_m_sd ∧
             γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_p_sd) ∧
    (γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr) ∈ combDirEdges tris_sd ∧
    (γ_seam[r + 1]'hr, γ_seam[r]'(Nat.lt_of_succ_lt hr)) ∈ combDirEdges tris_sd) ∧
  (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ cyc_m_sd ∧ z ∉ cyc_p_sd ∧ z ∉ γ_seam) ∧
  (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
    (x ∈ cyc_m_sd ∨ x ∈ cyc_p_sd ∨ x ∈ γ_seam) →
    (y ∈ cyc_m_sd ∨ y ∈ cyc_p_sd ∨ y ∈ γ_seam) →
    (∃ d ∈ cut2eCycleDirEdges cyc_m_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
    (∃ d ∈ cut2eCycleDirEdges cyc_p_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
    (∃ (r : ℕ) (hr : r + 1 < γ_seam.length),
      ({x, y} : Finset (Fin N_sd)) = {γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr}))


def IsCut2EAPeriodicCombDisk {N₁ : ℕ}
    (tris_ann : List (CombTri N₁))
    (cyc_m cyc_p : List (Fin N₁))
    (z_m : Fin (cyc_m.length + 1) → ℝ)
    (z_p : Fin (cyc_p.length + 1) → ℝ)
    (M L_m L_p : ℕ)
    (z_m_sd : Fin (L_m + 1) → ℝ)
    (z_p_sd : Fin (L_p + 1) → ℝ)
    (N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
    (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) : Prop :=
  let F₁_std := tris_ann.map dTriFinset
  4 ≤ M ∧ 3 ≤ L_m ∧ 3 ≤ L_p ∧
  cyc_D.length = 2 * M + L_p + L_m ∧
  IsCombDisk2 N_D tris_D ∧
  IsBdryCycleWalk2 N_D tris_D cyc_D ∧
  π_gl '' (surf2Carrier N_D tris_D) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃ w : Fin N_D, w ∈ surf2Verts N_D tris_D ∧
    π_gl (Pi.single w (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
  (∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
    ∃ σ ∈ tris_ann, ∀ w ∈ f, π_gl (Pi.single w (1 : ℝ)) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
  Set.InjOn π_gl (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M) ∧
  (∀ r : ℕ, r < M →
    ∀ (hs0 : r < cyc_D.length) (hs1 : r + 1 < cyc_D.length)
      (hn0 : 2 * M + L_p - r < cyc_D.length)
      (hn1 : 2 * M + L_p - r - 1 < cyc_D.length) (α : ℝ),
      π_gl ((1 - α) • Pi.single (cyc_D[r]'hs0) (1 : ℝ) +
            α • Pi.single (cyc_D[r + 1]'hs1) (1 : ℝ)) =
        π_gl ((1 - α) • Pi.single (cyc_D[2 * M + L_p - r]'hn0) (1 : ℝ) +
              α • Pi.single (cyc_D[2 * M + L_p - r - 1]'hn1) (1 : ℝ))) ∧
  (∀ j : Fin L_p,
    ∀ (hj0 : M + j.val < cyc_D.length) (hj1 : M + j.val + 1 < cyc_D.length),
    ∃ (i : Fin cyc_p.length) (α₀ α₁ : ℝ),
      0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        let α := (1 - β) * α₀ + β * α₁
        π_gl ((1 - β) • Pi.single (cyc_D[M + j.val]'hj0) (1 : ℝ) +
              β • Pi.single (cyc_D[M + j.val + 1]'hj1) (1 : ℝ)) =
          (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
          α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
        (QuotientAddGroup.mk ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ)) ∧
  (∀ s : Fin L_m,
    let m_top := 2 * M + L_p + (L_m - 1 - s.val)
    let m_bot := (2 * M + L_p + (L_m - s.val)) % cyc_D.length
    ∀ (ht : m_top < cyc_D.length) (hb : m_bot < cyc_D.length),
    ∃ (i : Fin cyc_m.length) (α₀ α₁ : ℝ),
      0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        let α := (1 - β) * α₀ + β * α₁
        π_gl ((1 - β) • (Pi.single (cyc_D[m_bot]'hb) 1 : Fin N_D → ℝ) +
              β • (Pi.single (cyc_D[m_top]'ht) 1 : Fin N_D → ℝ)) =
          (1 - α) • (Pi.single (cyc_m[i.val]'i.isLt) 1 : Fin N₁ → ℝ) +
          α • (Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 1 : Fin N₁ → ℝ) ∧
        (QuotientAddGroup.mk ((1 - β) * z_m_sd s.castSucc + β * z_m_sd s.succ) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ))


def IsCut2EAParaPeriodicMesh {N₁ : ℕ}
    (tris_ann : List (CombTri N₁))
    (cyc_m cyc_p : List (Fin N₁))
    (z_m : Fin (cyc_m.length + 1) → ℝ)
    (z_p : Fin (cyc_p.length + 1) → ℝ)
    (M L_m L_p : ℕ)
    (z_m_sd : Fin (L_m + 1) → ℝ)
    (zp_sh : Fin (L_p + 1) → ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) : Prop :=
  let F₁_std := tris_ann.map dTriFinset
  let Q0 := cut2eaParaPoly M L_m L_p z_m_sd zp_sh
  let Q8 := cut2eaSubdivPolyOnce (cut2eaSubdivPolyOnce (cut2eaSubdivPolyOnce Q0))
  let S_fund := cut2eaFundSet (z_m_sd 0) (zp_sh 0)
  let S_half := cut2eaHalfFundSet (z_m_sd 0) (zp_sh 0)
  4 ≤ M ∧ 3 ≤ L_m ∧ 3 ≤ L_p ∧
  z_m_sd (Fin.last L_m) = z_m_sd 0 + 1 ∧
  zp_sh (Fin.last L_p) = zp_sh 0 + 1 ∧
  (∀ s : Fin L_m, z_m_sd s.castSucc < z_m_sd s.succ) ∧
  (∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ) ∧
  |zp_sh 0 - z_m_sd 0| ≤ 1 / 2 ∧
  mTris ≠ [] ∧
  (∀ T ∈ mTris,
    T.1 ∈ S_fund ∧ T.2.1 ∈ S_fund ∧ T.2.2 ∈ S_fund ∧
    |(T.2.1 - T.1).1| ≤ 1 / 32 ∧ |(T.2.1 - T.1).2| ≤ 3 / 16 ∧
    |(T.2.2 - T.1).1| ≤ 1 / 32 ∧ |(T.2.2 - T.1).2| ≤ 3 / 16 ∧
    |(T.2.2 - T.2.1).1| ≤ 1 / 32 ∧ |(T.2.2 - T.2.1).2| ≤ 3 / 16 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ r s : Fin mTris.length, r ≠ s →
    tri2Verts (mTris[r.val]'r.isLt) ≠ tri2Verts (mTris[s.val]'s.isLt) ∧
    Disjoint (interior (triHull2D (mTris[r.val]'r.isLt)))
             (interior (triHull2D (mTris[s.val]'s.isLt)))) ∧
  (∀ T₁ ∈ mTris, ∀ T₂ ∈ mTris,
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  S_fund = {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} ∧
  (∀ e ∈ polyDirEdges Q8,
    ∃ T ∈ mTris, e.1 ∈ tri2Verts T ∧ e.2 ∈ tri2Verts T) ∧
  (∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (triDirEdges mTris).Perm (polyDirEdges Q8 ++ intEdges ++ intEdges.map Prod.swap)) ∧
  ContinuousOn Ψ S_fund ∧
  Ψ '' S_fund = surf2Carrier N₁ F₁_std ∧
  Set.InjOn Ψ S_half ∧
  (∀ x₀ ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
    Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) =
      Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1)) ∧
  (∀ v : Fin N₁, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, q ∈ S_half ∧ Ψ q = Pi.single v (1 : ℝ)) ∧
  (∀ T ∈ mTris,
    (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
    (∃ σ ∈ tris_ann,
      (∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := Ψ T.1
      let p1 := Ψ T.2.1
      let p2 := Ψ T.2.2
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2))) ∧
  (∀ y ∈ Set.Icc (z_m_sd 0) (z_m_sd 0 + 1),
    ∃ (i : Fin cyc_m.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      Ψ (-(1 / 8 : ℝ), y) =
        (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ)) ∧
  (∀ y ∈ Set.Icc (zp_sh 0) (zp_sh 0 + 1),
    ∃ (i : Fin cyc_p.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 ∧
      Ψ ((1 / 8 : ℝ), y) =
        (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
        α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
      (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ))

def IsMHERefinedOuterLoopData (W₁₁ M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
    (r_mid δ_mesh : ℝ)
    (cells_E' : List PolyCell3)
    (K₀ : ZHLoopMan3 M₂_ext.n) : Prop :=
  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  ZHRawStarRefinementSpec M₂_ext M₂_ext.carrier δ_mesh K₀ ∧
  (∀ q ∈ K₀.tets,
    ∃ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
      (y₀ y₁ y₂ y₃ : R3),
      t_M ∈ M₂_ext.tets ∧
      K₀.baseVert q.1 = zhStdTetEmbed M₂_ext.n t_M y₀ ∧
      K₀.baseVert q.2.1 = zhStdTetEmbed M₂_ext.n t_M y₁ ∧
      K₀.baseVert q.2.2.1 = zhStdTetEmbed M₂_ext.n t_M y₂ ∧
      K₀.baseVert q.2.2.2 = zhStdTetEmbed M₂_ext.n t_M y₃ ∧
      y₀ ∈ stdTetSet3 ∧ y₁ ∈ stdTetSet3 ∧ y₂ ∈ stdTetSet3 ∧ y₃ ∈ stdTetSet3 ∧
      (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 ∧
      0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀)) ∧
  (∀ q ∈ K₀.tets, ∀ m : Fin 4,
    let v_m := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] m
    (∀ u ∈ tetFinset q, (ι₂_ext (K₀.baseVert u)) v_m ≤ (1 - r_mid) / 4) ∨
    (∀ u ∈ tetFinset q, (1 - r_mid) / 4 ≤ (ι₂_ext (K₀.baseVert u)) v_m)) ∧
  (∀ q ∈ K₀.tets,
    let b_q := K₀.baseMap (simpBarycenter K₀.n (tetFinset q))
    (b_q ∈ O_band3 →
      K₀.baseMap '' simplexCarrier K₀.n (tetFinset q) ⊆
        E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}) ∧
    (b_q ∉ O_band3 →
      K₀.baseMap '' simplexCarrier K₀.n (tetFinset q) ⊆ M₂_ext.carrier \ O_band3)) ∧
  (∀ q ∈ K₀.tets,
    ((K₀.baseMap '' simplexCarrier K₀.n (tetFinset q)) ∩
      (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8})).Nonempty →
    ∃ (H : PolyCell3) (p : Fin 4 → R3),
      H ∈ cells_E' ∧
      (∀ k : Fin 4, p k ∈ polyCellSet H) ∧
      det3Vec (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 ∧
      K₀.baseVert q.1 = E_Δ (p 0) ∧
      K₀.baseVert q.2.1 = E_Δ (p 1) ∧
      K₀.baseVert q.2.2.1 = E_Δ (p 2) ∧
      K₀.baseVert q.2.2.2 = E_Δ (p 3) ∧
      (∀ c₀ c₁ c₂ c₃ : ℝ,
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        K₀.baseMap (c₀ • Pi.single q.1 1 + c₁ • Pi.single q.2.1 1 +
          c₂ • Pi.single q.2.2.1 1 + c₃ • Pi.single q.2.2.2 1) =
          E_Δ (c₀ • p 0 + c₁ • p 1 + c₂ • p 2 + c₃ • p 3)))

noncomputable def cut2epPatchTris {N₁ : ℕ} (σ : CombTri N₁) {N₂ : ℕ}
    (tris₂ : List (CombTri N₂)) (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) :
    List (CombTri N₂) :=
  letI := Classical.propDecidable
  tris₂.filter (fun τ =>
    decide (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ)))


def IsCut2EPAnnulusPatchSpec {N₁ : ℕ} (tris_ann : List (CombTri N₁))
    (cyc_m cyc_p : List (Fin N₁))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) : Prop :=
  (∀ τ ∈ tris₂, ∃! σ ∈ tris_ann, τ ∈ cut2epPatchTris σ tris₂ ι_surf) ∧
  (∀ σ ∈ tris_ann,
    let P_σ := cut2epPatchTris σ tris₂ ι_surf
    let P_std := P_σ.map dTriFinset
    P_σ ≠ [] ∧
    IsCombDisk2 N₂ P_std ∧
    ι_surf '' (surf2Carrier N₂ P_std) = zhSimplexCarrier N₁ (dTriFinset σ) ∧
    (∀ e : Finset (Fin N₂),
      e ∈ surf2BdryEdges N₂ P_std ↔
        (e ∈ surf2Edges N₂ P_std ∧
         ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
           ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}))) ∧
  (∀ a b : Fin N₁, ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
    ∀ ch : List (Fin N₂),
      2 ≤ ch.length →
      ch.Nodup →
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) →
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) →
      (∀ ch_rev : List (Fin N₂),
        2 ≤ ch_rev.length →
        ch_rev.Nodup →
        (∀ k : ℕ, ∀ hk : k + 1 < ch_rev.length,
          ι_surf (Pi.single (ch_rev[k]'(Nat.lt_of_succ_lt hk)) 1) a <
            ι_surf (Pi.single (ch_rev[k + 1]'hk) 1) a) →
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {b, a} ↔ u ∈ ch_rev) →
        ch_rev = ch.reverse) ∧
      ((a, b) ∈ combDirEdges tris_ann →
        ∀ σ ∈ tris_ann,
          (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ∃! τ : CombTri N₂, τ ∈ cut2epPatchTris σ tris₂ ι_surf ∧
              ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
              (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
          (∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
            ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
              ι_surf (Pi.single u₀ 1) ∈ zhSimplexCarrier N₁ {a, b} →
              ι_surf (Pi.single u₁ 1) ∈ zhSimplexCarrier N₁ {a, b} →
              ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
                (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈
                  [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]))) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
    ∃ e_m ∈ cut2eCycleDirEdges cyc_m,
      ι_surf (Pi.single d.1 1) ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2} ∧
      ι_surf (Pi.single d.2 1) ∈ zhSimplexCarrier N₁ {e_m.1, e_m.2}) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
    ∃ e_p ∈ cut2eCycleDirEdges cyc_p,
      ι_surf (Pi.single d.1 1) ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2} ∧
      ι_surf (Pi.single d.2 1) ∈ zhSimplexCarrier N₁ {e_p.1, e_p.2})


def IsCut2EPPushforwardState
    (W₁₁ M₁_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (m_sph : ℕ) (S_sph : Fin m_sph → PBTCCombSurf2)
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (vMap : Fin N₂ → Fin K'.n)
    (v_r2' v_r3' : Fin 4 → Fin K'.n)
    (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n) : Prop :=
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let V_sph_all : Finset (Fin K'.n) :=
    Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
  3 / 8 < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 / 2 ∧ 3 / 8 < c₁ ∧ c₁ < 7 / 16 ∧
  0 < δ ∧ δ < 1 / 32 ∧ (s₂ = 1 ∨ s₂ = -1) ∧
  Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
  IsFC1CombMan3 K' ∧
  IsPreconnected K'.carrier ∧
  Set.InjOn ι_K' K'.carrier ∧
  ι_K' '' K'.carrier = ι₁_ext '' M₁_ext.carrier ∧
  IsClosed T_K'_m ∧ IsClosed T_K'_p ∧ IsClosed S_mid_K' ∧
  Disjoint T_K'_m T_K'_p ∧ Disjoint T_K'_m S_mid_K' ∧ Disjoint T_K'_p S_mid_K' ∧
  K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' ∧
  wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2' v_r3' ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
    Disjoint (zhSimplexCarrier K'.n (zhTetFinset t)) S_mid_K' ∧
    (∀ i : Fin 4, v_r2' i ∉ zhTetFinset t ∧ v_r3' i ∉ zhTetFinset t)) ∧
  (∀ w ∈ K'.bdryCarrier, w ∈ T_K'_m ∨ w ∈ T_K'_p ∨ w ∈ S_mid_K') ∧
  (∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b →
    zhSimplexCarrier K'.n f_b ⊆ T_K'_m ∨
    zhSimplexCarrier K'.n f_b ⊆ T_K'_p ∨
    zhSimplexCarrier K'.n f_b ⊆ S_mid_K') ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_m,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      zhSimplexCarrier K'.n f_neg ⊆ T_K'_m ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_m ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
  (∀ d ∈ cut2eCycleDirEdges cyc₂_p,
    ∃ f_neg f_pos : Finset (Fin K'.n),
      K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
      zhSimplexCarrier K'.n f_neg ⊆ T_K'_p ∧ zhSimplexCarrier K'.n f_pos ⊆ T_K'_p ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_neg ∧
      ({vMap d.1, vMap d.2} : Finset (Fin K'.n)) ⊆ f_pos ∧
      (∀ b ∈ f_neg \ C'₂, h' b < c₁) ∧ (∀ b ∈ f_pos \ C'₂, c₁ < h' b)) ∧
  ι_K' '' T_K'_m = ι₁_ext '' T'_minus ∧
  ι_K' '' T_K'_p = ι₁_ext '' T'_plus ∧
  ContinuousOn ψ' K'.carrier ∧
  ContinuousOn y₂' K'.carrier ∧
  (∀ w ∈ S_mid_K', ψ' w = 0) ∧
  (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → y₂' w = (φ₁ w₁).2.2) ∧
  (∃ G' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ),
    ContinuousOn G' (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) ∧
    (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → G' (0, w) = (φ₁ w₁).2.1) ∧
    (∀ w ∈ K'.carrier, G' (1, w) = ψ' w)) ∧
  (∀ w ∈ T_K'_m, (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
  (∀ w ∈ T_K'_p, (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
  (∀ t ∈ K'.tets,
    ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
      (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
      (∀ u ∈ stdTetSet3,
        ψ' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
        y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (m_t u))) ∧
  Function.Injective vMap ∧
  (∀ u : Fin N₂,
    (u ∈ cyc₂_m ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m) ∧
    (u ∈ cyc₂_p ↔ Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p) ∧
    (u ∉ cyc₂_m → u ∉ cyc₂_p → ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → vMap u ∉ f_b) ∧
    ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      y₂' (Pi.single (vMap u) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * (pFund u).2))) ∧
  (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
    (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ →
    (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ τ ∈ tris₂,
    let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
    (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ b ∈ zhTetFinset t_neg \ f, h' b < c₁) ∧
    (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ b ∈ zhTetFinset t_pos \ f, c₁ < h' b)) ∧
  (∀ u ∈ C'₂, h' u = c₁) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
    Disjoint (zhTetFinset t) V_sph_all ∧
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
    (∀ v ∈ zhTetFinset t, |h' v - c₁| < 1 / 8 ∧ (h' v = c₁ ↔ v ∈ C'₂)) ∧
    (∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧
    (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
      ψ' w = QuotientAddGroup.mk (∑ i : Fin K'.n, w i * h' i)) ∧
    ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨
     (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) ∧
    (∃ b_int ∈ zhTetFinset t \ C'₂, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → b_int ∉ f_b) ∧
    (∀ b ∈ zhTetFinset t \ C'₂, (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ b ∈ f_b) →
      ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧
        ((f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_m} ∨
         (f_b : Set (Fin K'.n)) ⊆ {v : Fin K'.n | Pi.single v (1 : ℝ) ∈ T_K'_p}) ∧
        (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b)) ∧
  (∀ u : Fin N₂, ∀ (k : ℤ) (τ : CombTri N₂), τ ∈ tris₂ → u ∈ dTriFinset τ →
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    ∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t → ∀ b ∈ zhTetFinset t \ C'₂,
      ∀ (_ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
        (∀ q ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t q) = QuotientAddGroup.mk (m_t q)) →
        ∀ q_u ∈ stdTetSet3, ∀ q_b ∈ stdTetSet3,
          zhStdTetEmbed K'.n t q_u = Pi.single (vMap u) 1 →
          zhStdTetEmbed K'.n t q_b = Pi.single b 1 →
          (δ / |h' b - c₁|) * |m_t q_b - m_t q_u| <
            (1 / 16) * det2D (T.2.1 - T.1) (T.2.2 - T.1) /
              (1 + |(T.2.1 - T.1).1| + |(T.2.1 - T.1).2| + |(T.2.2 - T.1).1| + |(T.2.2 - T.1).2|)) ∧
  (∀ w ∈ K'.carrier,
    (∀ v ∈ C'₂ ∪ V_sph_all, w v = 0) →
    ∀ r ∈ Set.Icc (c₁ - δ) (c₁ + δ), ψ' w ≠ QuotientAddGroup.mk r) ∧
  (∀ w ∈ K'.carrier,
    ψ' w = QuotientAddGroup.mk c₁ ↔
      w ∈ surf2Carrier K'.n (tris₂.map (fun τ => {vMap τ.1, vMap τ.2.1, vMap τ.2.2})) ∨
      ∃ j : Fin m_sph, w ∈ pbtcPushLinear (ι_sph' j) '' (S_sph j).carrier) ∧
  (∀ j : Fin m_sph,
    let V_j := Finset.univ.image (ι_sph' j)
    IsPBTCComb2Sphere (S_sph j) ∧
    Function.Injective (ι_sph' j) ∧
    Disjoint V_j C'₂ ∧
    (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ι_sph' j i ∉ f_b) ∧
    (∀ v ∈ V_j, h' v = c₁) ∧
    (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ V_j)) ∧
    (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ V_j →
      (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
      ∃ f ∈ (S_sph j).tris, e ⊆ (pbtcTriFinset f).image (ι_sph' j)) ∧
    (∀ g : Finset (Fin K'.n), g.card = 3 → g ⊆ V_j →
      (∃ t ∈ K'.tets, g ⊆ zhTetFinset t) →
      ∃ f ∈ (S_sph j).tris, g = (pbtcTriFinset f).image (ι_sph' j)) ∧
    (∀ f ∈ (S_sph j).tris,
      let g := (pbtcTriFinset f).image (ι_sph' j)
      (∃ t_neg ∈ K'.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h' w < c₁) ∧
      (∃ t_pos ∈ K'.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h' w)) ∧
    (∀ t ∈ K'.tets, (zhTetFinset t ∩ V_j).Nonempty →
      Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
      (∀ w ∈ zhTetFinset t \ V_j, 3 * δ ≤ |h' w - c₁|) ∧
      ((∀ w ∈ zhTetFinset t \ V_j, h' w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_j, c₁ < h' w)) ∧
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
        ψ' z = QuotientAddGroup.mk (∑ k : Fin K'.n, z k * h' k)))) ∧
  (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
    Disjoint (Finset.univ.image (ι_sph' j₁)) (Finset.univ.image (ι_sph' j₂)) ∧
    ∀ t ∈ K'.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph' j₁)).Nonempty ∧
                      (zhTetFinset t ∩ Finset.univ.image (ι_sph' j₂)).Nonempty))


def IsCut2EPPostExcisionSpheres
    (W₁₁ M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (r₃ c₁ δ : ℝ)
    (h_ext : Fin M₂_ext.n → ℝ)
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
    (m_sph : ℕ)
    (S_sph : Fin m_sph → PBTCCombSurf2)
    (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n) : Prop :=
  (∀ j : Fin m_sph,
    let V_j := Finset.univ.image (ι_sph₂ j)
    IsPBTCComb2Sphere (S_sph j) ∧
    Function.Injective (ι_sph₂ j) ∧
    (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin M₂_ext.n), M₂_ext.isBdryFace f_b → ι_sph₂ j i ∉ f_b) ∧
    (∀ v ∈ V_j, h_ext v = c₁) ∧
    (∀ t ∈ M₂_ext.tets, ¬ (zhTetFinset t ⊆ V_j)) ∧
    (∀ e : Finset (Fin M₂_ext.n), e.card = 2 → e ⊆ V_j →
      (∃ t ∈ M₂_ext.tets, e ⊆ zhTetFinset t) →
      ∃ f ∈ (S_sph j).tris, e ⊆ (pbtcTriFinset f).image (ι_sph₂ j)) ∧
    (∀ g : Finset (Fin M₂_ext.n), g.card = 3 → g ⊆ V_j →
      (∃ t ∈ M₂_ext.tets, g ⊆ zhTetFinset t) →
      ∃ f ∈ (S_sph j).tris, g = (pbtcTriFinset f).image (ι_sph₂ j)) ∧
    (∀ f ∈ (S_sph j).tris,
      let g := (pbtcTriFinset f).image (ι_sph₂ j)
      (∃ t_neg ∈ M₂_ext.tets, g ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ g, h_ext w < c₁) ∧
      (∃ t_pos ∈ M₂_ext.tets, g ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ g, c₁ < h_ext w)) ∧
    (∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_j).Nonempty →
      Disjoint (ι₂_ext '' zhSimplexCarrier M₂_ext.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
      (∀ w ∈ zhTetFinset t \ V_j, 3 * δ ≤ |h_ext w - c₁|) ∧
      ((∀ w ∈ zhTetFinset t \ V_j, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_j, c₁ < h_ext w)) ∧
      (∀ z ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t),
        ψ_ext z = QuotientAddGroup.mk (∑ k : Fin M₂_ext.n, z k * h_ext k)))) ∧
  (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
    Disjoint (Finset.univ.image (ι_sph₂ j₁)) (Finset.univ.image (ι_sph₂ j₂)) ∧
    ∀ t ∈ M₂_ext.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph₂ j₁)).Nonempty ∧
                          (zhTetFinset t ∩ Finset.univ.image (ι_sph₂ j₂)).Nonempty)) ∧
  (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
    ∃ j : Fin m_sph, w ∈ pbtcPushLinear (ι_sph₂ j) '' (S_sph j).carrier)


def cut2epSdSimps (M : ZHCombMan3) : Finset (Finset (Fin M.n)) :=
  M.tets.toFinset.biUnion (fun t => (zhTetFinset t).powerset.erase ∅)


def cut2epSdCard (M : ZHCombMan3) : ℕ :=
  (cut2epSdSimps M).card


noncomputable def cut2epSdEquiv (M : ZHCombMan3) :
    ↥(cut2epSdSimps M) ≃ Fin (cut2epSdCard M) :=
  (cut2epSdSimps M).equivFin


noncomputable def cut2epSplitBaryPt (M : ZHCombMan3) (V_S s : Finset (Fin M.n)) :
    Fin M.n → ℝ :=
  if (s ∩ V_S).Nonempty ∧ (s \ V_S).Nonempty then
    (1 / 2 : ℝ) • simpBarycenter M.n (s ∩ V_S) + (1 / 2 : ℝ) • simpBarycenter M.n (s \ V_S)
  else
    simpBarycenter M.n s


noncomputable def cut2epSplitBaryIncl (M : ZHCombMan3) (V_S : Finset (Fin M.n)) :
    (Fin (cut2epSdCard M) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
  Fintype.linearCombination ℝ (fun j => cut2epSplitBaryPt M V_S ((cut2epSdEquiv M).symm j).1)


open Classical in
noncomputable def cut2epSphLidTris (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (posSide : Bool) :
    List (Finset (Fin (cut2epSdCard M))) :=
  let tets_ub := M.tets.filter (fun t =>
    decide (u_hat ∈ zhTetFinset t ∧
      (if posSide then ∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w
       else ∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁)))
  (tets_ub.flatMap (fun t =>
    ((List.finRange M.n).filter (fun w => decide (w ∈ zhTetFinset t \ V_S))).flatMap (fun w =>
      ((List.finRange M.n).filter (fun x => decide (x ∈ zhTetFinset t \ {u_hat, w}))).filterMap
        (fun x =>
          let s1 : Finset (Fin M.n) := {u_hat, w}
          let s2 : Finset (Fin M.n) := {u_hat, w, x}
          let s3 : Finset (Fin M.n) := zhTetFinset t
          if h1 : s1 ∈ cut2epSdSimps M then
            if h2 : s2 ∈ cut2epSdSimps M then
              if h3 : s3 ∈ cut2epSdSimps M then
                some {cut2epSdEquiv M ⟨s1, h1⟩, cut2epSdEquiv M ⟨s2, h2⟩, cut2epSdEquiv M ⟨s3, h3⟩}
              else none
            else none
          else none)))).dedup


def cut2epEdgeRimSimps {n : ℕ} (u_hat v_hat : Fin n)
    (tChain : List (Fin n × Fin n × Fin n × Fin n))
    (wChain : List (Fin n)) : List (Finset (Fin n)) :=
  match tChain, wChain with
  | [], _ => []
  | _, [] => []
  | t_first :: _, w_first :: _ =>
      let init : List (Finset (Fin n)) := [zhTetFinset t_first, {u_hat, v_hat, w_first}]
      let mid : List (Finset (Fin n)) :=
        (List.range (wChain.length - 1)).flatMap (fun k =>
          if hk : k + 1 < wChain.length ∧ k + 1 < tChain.length then
            [zhTetFinset (tChain[k + 1]'hk.2), {u_hat, v_hat, wChain[k + 1]'hk.1}]
          else [])
      let tail : List (Finset (Fin n)) :=
        if hL : 0 < tChain.length then [zhTetFinset (tChain[tChain.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one))]
        else []
      init ++ mid ++ tail


def IsCut2EPSphereEdgeLinkChain (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
    (u v : Fin S.n) (posSide : Bool)
    (tChain : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChain : List (Fin M.n)) : Prop :=
  let V_S := Finset.univ.image ι_S
  let u_hat := ι_S u
  let v_hat := ι_S v
  1 ≤ wChain.length ∧
  tChain.length = wChain.length + 1 ∧
  tChain.Nodup ∧
  wChain.Nodup ∧
  (∀ w ∈ wChain, w ∉ V_S) ∧
  (∀ t ∈ tChain, t ∈ M.tets ∧ ({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t ∧
    (if posSide then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
     else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁)) ∧
  (∀ t ∈ M.tets, ({u_hat, v_hat} : Finset (Fin M.n)) ⊆ zhTetFinset t →
    (if posSide then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
     else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) → t ∈ tChain) ∧
  (∀ h0 : 0 < wChain.length, ∀ ht0 : 0 < tChain.length,
    ∃ f_prev ∈ S.tris, pbtcTriHasDirEdge f_prev v u = true ∧
      zhTetFinset (tChain[0]'ht0) =
        (pbtcTriFinset f_prev).image ι_S ∪ {wChain[0]'h0}) ∧
  (∀ k : ℕ, ∀ hk : k + 1 < wChain.length, ∀ htk : k + 1 < tChain.length,
    zhTetFinset (tChain[k + 1]'htk) =
      {u_hat, v_hat, wChain[k]'(Nat.lt_of_succ_lt hk), wChain[k + 1]'hk}) ∧
  (∀ hL : 0 < wChain.length, ∀ htL : wChain.length < tChain.length,
    ∃ f_next ∈ S.tris, pbtcTriHasDirEdge f_next u v = true ∧
      zhTetFinset (tChain[wChain.length]'htL) =
        (pbtcTriFinset f_next).image ι_S ∪ {wChain[wChain.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)})


def IsCut2EPSphereLidSpec (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (S : PBTCCombSurf2) (ι_S : Fin S.n → Fin M.n)
    (usOf : Fin S.n → List (Fin S.n))
    (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
    (cycLidOf : Fin S.n → Bool → List (Fin (cut2epSdCard M))) : Prop :=
  let V_S := Finset.univ.image ι_S
  (∀ u v : Fin S.n, (∃ f ∈ S.tris, pbtcTriHasDirEdge f u v = true) → ∀ b : Bool,
    IsCut2EPSphereEdgeLinkChain M c₁ h_ext S ι_S u v b (tChainOf u v b) (wChainOf u v b) ∧
    tChainOf v u b = (tChainOf u v b).reverse ∧
    wChainOf v u b = (wChainOf u v b).reverse) ∧
  (∀ u : Fin S.n,
    let us := usOf u
    3 ≤ us.length ∧
    us.Nodup ∧
    u ∉ us ∧
    (∀ k : Fin us.length,
      let v₀ := us[k.val]'k.isLt
      let v₁ := us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      ∃! f : Fin S.n × Fin S.n × Fin S.n, f ∈ S.tris ∧ pbtcTriFinset f = {u, v₀, v₁} ∧
        pbtcTriHasDirEdge f u v₀ = true) ∧
    (∀ f ∈ S.tris, u ∈ pbtcTriFinset f →
      ∃ k : Fin us.length,
        pbtcTriFinset f = {u, us[k.val]'k.isLt,
          us[(k.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) ∧
  (∀ u : Fin S.n, ∀ b : Bool,
    let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
    let cyc := cycLidOf u b
    IsCombDisk2 (cut2epSdCard M) lidT ∧
    IsBdryCycleWalk2 (cut2epSdCard M) lidT cyc ∧
    (cyc.map (fun j => ((cut2epSdEquiv M).symm j).1)) =
      (List.finRange (usOf u).length).flatMap (fun i =>
        let v := (usOf u)[i.val]'i.isLt
        (cut2epEdgeRimSimps (ι_S u) (ι_S v) (tChainOf u v b) (wChainOf u v b)).dropLast) ∧
    Set.InjOn (cut2epSplitBaryIncl M V_S) (surf2Carrier (cut2epSdCard M) lidT) ∧
    cut2epSplitBaryIncl M V_S '' surf2Carrier (cut2epSdCard M) lidT =
      {z : Fin M.n → ℝ | ∃ t ∈ M.tets, ι_S u ∈ zhTetFinset t ∧
        (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
         else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
        z ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
        (∑ v ∈ V_S, z v) = 1 / 2 ∧
        ∀ v ∈ V_S, z v ≤ z (ι_S u)})

def annulusSq12 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ max (|p.1|) (|p.2|) ∧ max (|p.1|) (|p.2|) ≤ 2}


def stripBandBox3 (z_a z_b : ℝ) : Set R3 :=
  {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ z_a ≤ p 1 ∧ p 1 ≤ z_b ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}


noncomputable def filledPoly2D (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | x ∈ polyEdgeSet2D Q ∨ wRay Q x = 1}


def subdivTrapPoly (z_L z_R : ℝ) (u_desc v_asc : List ℝ) : List (ℝ × ℝ) :=
  (u_desc.map (fun θ => (z_L, θ))) ++ (v_asc.map (fun θ => (z_R, θ)))


def IsStrictlyDescList (L : List ℝ) : Prop :=
  2 ≤ L.length ∧
  ∀ i : ℕ, ∀ hi : i + 1 < L.length, L[i + 1]'hi < L[i]'(Nat.lt_of_succ_lt hi)


def IsStrictlyAscList (L : List ℝ) : Prop :=
  2 ≤ L.length ∧
  ∀ i : ℕ, ∀ hi : i + 1 < L.length, L[i]'(Nat.lt_of_succ_lt hi) < L[i + 1]'hi


def IsAffineOnListSegs (L : List ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ i : ℕ, ∀ hi : i + 1 < L.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    let a := L[i]'(Nat.lt_of_succ_lt hi)
    let b := L[i + 1]'hi
    γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b


def Omega2DChartSpec : Prop :=
  (∀ θ z : ℝ, ∀ k : ℤ, omega2D (θ + (k : ℝ), z) = omega2D (θ, z)) ∧
  (∀ θ z : ℝ, z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
    max (|(omega2D (θ, z)).1|) (|(omega2D (θ, z)).2|) = 3 / 2 + (8 / 3) * z ∧
    omega2D (θ, z) ∈ annulusSq12) ∧
  ContinuousOn omega2D {q : ℝ × ℝ | q.2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16)} ∧
  (∀ θ₁ z₁ θ₂ z₂ : ℝ,
    z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
    z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
    omega2D (θ₁, z₁) = omega2D (θ₂, z₂) →
    z₁ = z₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ)) ∧
  (∀ p ∈ annulusSq12, ∃ θ : ℝ, ∃ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
    omega2D (θ, z) = p) ∧
  IsAffineOnListSegs [5 / 8, 1 / 2, 1 / 4, 1 / 8] (fun θ => omega2D (θ, -(3 / 16))) ∧
  IsAffineOnListSegs [9 / 8, 1, 3 / 4, 5 / 8] (fun θ => omega2D (θ, -(3 / 16))) ∧
  IsAffineOnListSegs [1 / 8, 1 / 4, 1 / 2, 5 / 8] (fun θ => omega2D (θ, 3 / 16)) ∧
  IsAffineOnListSegs [5 / 8, 3 / 4, 1, 9 / 8] (fun θ => omega2D (θ, 3 / 16)) ∧
  ([5 / 8, 1 / 2, 1 / 4, 1 / 8].map (fun θ => omega2D (θ, -(3 / 16))) =
    [(-1, 0), (-1, 1), (1, 1), (1, 0)]) ∧
  ([9 / 8, 1, 3 / 4, 5 / 8].map (fun θ => omega2D (θ, -(3 / 16))) =
    [(1, 0), (1, -1), (-1, -1), (-1, 0)]) ∧
  ([1 / 8, 1 / 4, 1 / 2, 5 / 8].map (fun θ => omega2D (θ, 3 / 16)) =
    [(2, 0), (2, 2), (-2, 2), (-2, 0)]) ∧
  ([5 / 8, 3 / 4, 1, 9 / 8].map (fun θ => omega2D (θ, 3 / 16)) =
    [(-2, 0), (-2, -2), (2, -2), (2, 0)]) ∧
  ∃ Θ_cir : ℝ × ℝ → AddCircle (1 : ℝ),
    ContinuousOn Θ_cir annulusSq12 ∧
    (∀ θ : ℝ, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      Θ_cir (omega2D (θ, z)) = QuotientAddGroup.mk θ) ∧
    (∀ (z_a z_b : ℝ) (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (θ_lift : ℝ × ℝ → ℝ),
      -(3 / 16 : ℝ) ≤ z_a → z_a < z_b → z_b ≤ 3 / 16 →
      IsPiecewiseAffineMapOn (stripBandBox3 z_a z_b) (liftStrip2D Ψ_2D) →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc z_a z_b,
        Ψ_2D (θ, z) ∈ annulusSq12 ∧
        QuotientAddGroup.mk (θ_lift (θ, z)) = Θ_cir (Ψ_2D (θ, z))) →
      ContinuousOn θ_lift (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc z_a z_b) →
      let Φ_lift : ℝ × ℝ → ℝ × ℝ := fun q =>
        (θ_lift q, (3 / 8 : ℝ) * (max (|(Ψ_2D q).1|) (|(Ψ_2D q).2|) - 3 / 2))
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc z_a z_b,
        (Φ_lift (θ, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) ∧
        omega2D (Φ_lift (θ, z)) = Ψ_2D (θ, z)) ∧
      IsPiecewiseAffineMapOn (stripBandBox3 z_a z_b) (liftStrip2D Φ_lift))


def ValidTwoBridgePair (u_N u_S v_N v_S : List ℝ)
    (Q_N Q_S : List (ℝ × ℝ)) (γ_L γ_R : ℝ → ℝ × ℝ) : Prop :=
  IsStrictlyDescList u_N ∧
  IsStrictlyDescList u_S ∧
  IsStrictlyAscList v_N ∧
  IsStrictlyAscList v_S ∧
  (∀ θ : ℝ, γ_L (θ + 1) = γ_L θ ∧ γ_R (θ + 1) = γ_R θ) ∧
  IsAffineOnListSegs u_N γ_L ∧
  IsAffineOnListSegs u_S γ_L ∧
  IsAffineOnListSegs v_N γ_R ∧
  IsAffineOnListSegs v_S γ_R ∧
  Q_N = (u_N.map γ_L) ++ (v_N.map γ_R) ∧
  Q_S = (u_S.map γ_L) ++ (v_S.map γ_R) ∧
  IsSimplePoly2D Q_N ∧
  IsSimplePoly2D Q_S ∧
  (∃ y_N ∉ polyEdgeSet2D Q_N, wRay Q_N y_N = 1) ∧
  (∃ y_S ∉ polyEdgeSet2D Q_S, wRay Q_S y_S = 1) ∧
  ∀ (huN0 : 0 < u_N.length) (huNL : u_N.length - 1 < u_N.length)
    (huS0 : 0 < u_S.length) (huSL : u_S.length - 1 < u_S.length)
    (hvN0 : 0 < v_N.length) (hvNL : v_N.length - 1 < v_N.length)
    (hvS0 : 0 < v_S.length) (hvSL : v_S.length - 1 < v_S.length),
    let u_bot := u_N[u_N.length - 1]'huNL
    let u_top := u_N[0]'huN0
    let v_bot := v_N[0]'hvN0
    let v_top := v_N[v_N.length - 1]'hvNL
    let S_bot := segment ℝ (γ_L u_bot) (γ_R v_bot)
    let S_top := segment ℝ (γ_L u_top) (γ_R v_top)
    0 ≤ u_bot ∧ u_bot < 1 ∧
    u_S[u_S.length - 1]'huSL = u_top ∧
    u_S[0]'huS0 = u_bot + 1 ∧
    0 ≤ v_bot ∧ v_bot < 1 ∧
    v_S[0]'hvS0 = v_top ∧
    v_S[v_S.length - 1]'hvSL = v_bot + 1 ∧
    Disjoint S_bot S_top ∧
    Disjoint (openSegment ℝ (γ_L u_bot) (γ_R v_bot))
      (γ_L '' Set.univ ∪ γ_R '' Set.univ) ∧
    Disjoint (openSegment ℝ (γ_L u_top) (γ_R v_top))
      (γ_L '' Set.univ ∪ γ_R '' Set.univ) ∧
    filledPoly2D Q_N ∩ filledPoly2D Q_S ⊆ S_bot ∪ S_top

noncomputable def linePtZ (Q w₀ lo hi : R3) (z : ℝ) : R3 :=
  if @decide (w₀ = Q) (Classical.propDecidable _) then Q
  else ((hi 2 - z) / (hi 2 - lo 2)) • lo + ((z - lo 2) / (hi 2 - lo 2)) • hi

noncomputable def reflectStrip2D (φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let r := φ (-q.1, q.2)
  (-r.1, r.2)


noncomputable def compStrip2D (ψ φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ψ (φ q)


noncomputable def stripMeridianPt (φ : ℝ × ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  φ (0, -(3 / 16) + (3 / 8) * t)


noncomputable def segGridCrossings (a_star x₀ x₁ : ℝ) : ℕ :=
  (Int.floor (x₁ - a_star) - Int.floor (x₀ - a_star)).natAbs


noncomputable def traceGridCrossings (a_star : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ) : ℕ :=
  ((List.finRange (ts.length - 1)).map (fun i =>
    let t₀ := ts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
    let t₁ := ts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)
    segGridCrossings a_star (stripMeridianPt φ t₀).1 (stripMeridianPt φ t₁).1)).sum


def IsTransverseStripTrace (a_star : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ) : Prop :=
  a_star ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧
  2 ≤ ts.length ∧
  (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
  (∀ hL : ts.length - 1 < ts.length, ts[ts.length - 1]'hL = 1) ∧
  (∀ i : ℕ, ∀ hi : i + 1 < ts.length, ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) ∧
  (∀ i : ℕ, ∀ hi : i + 1 < ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    stripMeridianPt φ ((1 - α) * t₀ + α * t₁) =
      (1 - α) • stripMeridianPt φ t₀ + α • stripMeridianPt φ t₁) ∧
  (∀ t ∈ ts, ∀ k : ℤ, (stripMeridianPt φ t).1 ≠ (k : ℝ) + a_star)


noncomputable def capChainDomIn (c_star δ : ℝ) (A : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if h : 2 ≤ A.length then
    let A₀ := A[0]'(by omega)
    let A₁ := A[1]'(by omega)
    let AKm1 := A[A.length - 2]'(by omega)
    let AK := A[A.length - 1]'(by omega)
    let E_bot : ℝ × ℝ :=
      (c_star - 2 * δ, A₀.2 - 2 * δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
    let W_bot : ℝ × ℝ :=
      (c_star - δ, A₀.2 - δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
    let W_top : ℝ × ℝ :=
      (c_star - δ, AK.2 - δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
    let E_top : ℝ × ℝ :=
      (c_star - 2 * δ, AK.2 - 2 * δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
    [E_bot, W_bot] ++ (A.drop 1).dropLast ++ [W_top, E_top]
  else []


noncomputable def capChainTgtIn (c_star δ : ℝ) (A : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if h : 2 ≤ A.length then
    let K : ℕ := A.length - 1
    let A₀ := A[0]'(by omega)
    let A₁ := A[1]'(by omega)
    let AKm1 := A[A.length - 2]'(by omega)
    let AK := A[A.length - 1]'(by omega)
    let E_bot : ℝ × ℝ :=
      (c_star - 2 * δ, A₀.2 - 2 * δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
    let W_bot : ℝ × ℝ :=
      (c_star - δ, A₀.2 - δ * (A₁.2 - A₀.2) / (A₁.1 - c_star))
    let W_top : ℝ × ℝ :=
      (c_star - δ, AK.2 - δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
    let E_top : ℝ × ℝ :=
      (c_star - 2 * δ, AK.2 - 2 * δ * (AKm1.2 - AK.2) / (AKm1.1 - c_star))
    let L_pts : List (ℝ × ℝ) :=
      List.ofFn (fun j : Fin (K + 1) =>
        let β : ℝ := (j.val : ℝ) / (K : ℝ)
        ((1 - β) * W_bot.1 + β * W_top.1, (1 - β) * W_bot.2 + β * W_top.2))
    [E_bot] ++ L_pts ++ [E_top]
  else []


def IsValidRightCapPushInput (c_star δ : ℝ) (A : List (ℝ × ℝ)) : Prop :=
  0 < δ ∧ δ < 1 / 8 ∧
  3 ≤ A.length ∧
  (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
    (A[0]'h0).1 = c_star ∧ (A[A.length - 1]'hL).1 = c_star ∧
    -(3 / 16 : ℝ) < (A[0]'h0).2 ∧ (A[0]'h0).2 < (A[A.length - 1]'hL).2 ∧
    (A[A.length - 1]'hL).2 < 3 / 16) ∧
  (∀ j : ℕ, ∀ hj : j + 1 < A.length, 0 < j →
    let p := A[j]'(Nat.lt_of_succ_lt hj)
    c_star < p.1 ∧ p.1 < c_star + 1 - 3 * δ ∧ |p.2| < 3 / 16) ∧
  let P_dom := capChainDomIn c_star δ A
  IsSimplePoly2D P_dom ∧
  (∀ p ∈ P_dom, |p.2| < 3 / 16) ∧
  (∀ h0 : 0 < P_dom.length, ∀ h1 : 1 < P_dom.length,
    ∀ h2 : P_dom.length - 2 < P_dom.length, ∀ h3 : P_dom.length - 1 < P_dom.length,
    (P_dom[0]'h0).2 < (P_dom[P_dom.length - 1]'h3).2 ∧
    (P_dom[1]'h1).2 < (P_dom[P_dom.length - 2]'h2).2)

def evalCombTet {N : ℕ} (pos : Fin N → R3)
    (q : Fin N × Fin N × Fin N × Fin N) : Tet3 :=
  (pos q.1, pos q.2.1, pos q.2.2.1, pos q.2.2.2)


noncomputable def bicIdx {n : ℕ} (M_act : Finset (Fin n)) (i : Fin n) (ℓ : Fin 3) : Fin (3 * n) :=
  if i ∈ M_act then
    ⟨3 * i.val + ℓ.val, by omega⟩
  else
    ⟨3 * i.val + 1, by omega⟩


noncomputable def bicEval (c_min : ℝ) (V_2d : List (ℝ × ℝ))
    (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
    (δ : ℝ) (z_mid : Fin V_2d.length → ℝ) (v : Fin (3 * V_2d.length)) : R3 :=
  let i : Fin V_2d.length := ⟨v.val / 3, by omega⟩
  let r : ℕ := v.val % 3
  if i ∈ M_act then
    if r = 0 then liftPtAtZ c_min V_2d M_act slopes i (c_min - 2 * δ)
    else if r = 1 then liftPtAtZ c_min V_2d M_act slopes i (z_mid i)
    else liftPtAtZ c_min V_2d M_act slopes i (c_min + 2 * δ)
  else
    liftPtAtZ c_min V_2d M_act slopes i c_min


noncomputable def bicollarCombTets (V_2d : List (ℝ × ℝ))
    (M_act : Finset (Fin V_2d.length))
    (all_tris : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length)) :
    List (Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length) × Fin (3 * V_2d.length)) :=
  let n := V_2d.length
  all_tris.flatMap fun t =>
    let inT : Fin n → Bool := fun i => decide (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2)
    let act := (List.finRange n).filter (fun i => inT i && decide (i ∈ M_act))
    let pinch := (List.finRange n).filter (fun i => inT i && decide (i ∉ M_act))
    ([false, true] : List Bool).flatMap fun isHi =>
      let ℓ_lo : Fin 3 := if isHi then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let ℓ_hi : Fin 3 := if isHi then ⟨2, by decide⟩ else ⟨1, by decide⟩
      let d := fun i => bicIdx M_act i ℓ_lo
      let u := fun i => bicIdx M_act i ℓ_hi
      let P := fun p => bicIdx M_act p ⟨1, by decide⟩
      match act, pinch with
      | [i₀, i₁, i₂], [] =>
          let D₂ := det2D (V_2d[i₁.val]'i₁.isLt - V_2d[i₀.val]'i₀.isLt)
                          (V_2d[i₂.val]'i₂.isLt - V_2d[i₀.val]'i₀.isLt)
          let raw := [(d i₀, d i₁, d i₂, u i₂),
                      (d i₀, d i₁, u i₂, u i₁),
                      (d i₀, u i₁, u i₂, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀, i₁], [p₀] =>
          let D₂ := det2D (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₁.val]'i₁.isLt - V_2d[p₀.val]'p₀.isLt)
          let raw := [(P p₀, d i₀, d i₁, u i₁),
                      (P p₀, d i₀, u i₁, u i₀)]
          raw.map fun q =>
            if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)
      | [i₀], [p₀, p₁] =>
          let D₂ := det2D (V_2d[p₁.val]'p₁.isLt - V_2d[p₀.val]'p₀.isLt)
                          (V_2d[i₀.val]'i₀.isLt - V_2d[p₀.val]'p₀.isLt)
          let q := (P p₀, P p₁, d i₀, u i₀)
          [if @decide (0 < D₂) (Classical.propDecidable _) then q else (q.1, q.2.1, q.2.2.2, q.2.2.1)]
      | _, _ => []


noncomputable def prismHullAt (c_min : ℝ) (V_2d : List (ℝ × ℝ))
    (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
    (δ : ℝ) (s : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length) : Set R3 :=
  let L := liftPtAtZ c_min V_2d M_act slopes
  convexHull ℝ ({L s.1 (c_min - 2 * δ), L s.1 (c_min + 2 * δ),
                 L s.2.1 (c_min - 2 * δ), L s.2.1 (c_min + 2 * δ),
                 L s.2.2 (c_min - 2 * δ), L s.2.2 (c_min + 2 * δ)} : Set R3)

def cut2eabHasUndirEdge {V : ℕ} (S : List (CombTri V)) (a b : Fin V) : Prop :=
  (a, b) ∈ combDirEdges S ∨ (b, a) ∈ combDirEdges S


def cut2eabUndirEdgeList {V : ℕ} (S : List (CombTri V)) : List (Fin V × Fin V) :=
  ((combDirEdges S).map (fun e => fc1tpbMinMaxPair e.1 e.2)).dedup


def cut2eabSdNumVerts (V : ℕ) (S : List (CombTri V)) : ℕ :=
  V + (cut2eabUndirEdgeList S).length + S.length


def cut2eabOrigVert {V : ℕ} (S : List (CombTri V)) (v : Fin V) :
    Fin (cut2eabSdNumVerts V S) :=
  ⟨v.val, by unfold cut2eabSdNumVerts; omega⟩


def cut2eabEdgeVert {V : ℕ} (S : List (CombTri V)) (a b : Fin V) :
    Fin (cut2eabSdNumVerts V S) :=
  let E_L := cut2eabUndirEdgeList S
  let p := fc1tpbMinMaxPair a b
  let idx := E_L.idxOf p
  if h : idx < E_L.length then
    ⟨V + idx, by unfold cut2eabSdNumVerts; dsimp only [E_L] at h; omega⟩
  else
    cut2eabOrigVert S p.1


def cut2eabFaceVert {V : ℕ} (S : List (CombTri V)) (i : Fin S.length) :
    Fin (cut2eabSdNumVerts V S) :=
  ⟨V + (cut2eabUndirEdgeList S).length + i.val, by unfold cut2eabSdNumVerts; omega⟩


def cut2eabSdTris {V : ℕ} (S : List (CombTri V)) :
    List (CombTri (cut2eabSdNumVerts V S)) :=
  (List.finRange S.length).flatMap fun i =>
    let t := S[i.val]'i.isLt
    let va := cut2eabOrigVert S t.1
    let vb := cut2eabOrigVert S t.2.1
    let vc := cut2eabOrigVert S t.2.2
    let eab := cut2eabEdgeVert S t.1 t.2.1
    let ebc := cut2eabEdgeVert S t.2.1 t.2.2
    let eca := cut2eabEdgeVert S t.2.2 t.1
    let fi := cut2eabFaceVert S i
    [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
     (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)]


noncomputable def cut2eabSdVertBary {V : ℕ} (S : List (CombTri V))
    (u : Fin (cut2eabSdNumVerts V S)) : Fin V → ℝ :=
  let E_L := cut2eabUndirEdgeList S
  if h1 : u.val < V then
    (Pi.single ⟨u.val, h1⟩ (1 : ℝ) : Fin V → ℝ)
  else if h2 : u.val < V + E_L.length then
    let e : Fin V × Fin V := E_L[u.val - V]'(by omega)
    (1 / 2 : ℝ) • ((Pi.single e.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single e.2 (1 : ℝ) : Fin V → ℝ))
  else
    let t : CombTri V := S[u.val - V - E_L.length]'(by
      have hu := u.isLt; unfold cut2eabSdNumVerts at hu; dsimp only [E_L] at h2 ⊢; omega)
    (1 / 3 : ℝ) • ((Pi.single t.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single t.2.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single t.2.2 (1 : ℝ) : Fin V → ℝ))


noncomputable def cut2eabSdIota {V : ℕ} (S : List (CombTri V)) :
    (Fin (cut2eabSdNumVerts V S) → ℝ) →ₗ[ℝ] (Fin V → ℝ) where
  toFun w := ∑ u : Fin (cut2eabSdNumVerts V S), w u • cut2eabSdVertBary S u
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def cut2eabLiftCycle {V : ℕ} (S : List (CombTri V)) (C : List (Fin V)) :
    List (Fin (cut2eabSdNumVerts V S)) :=
  (List.finRange C.length).flatMap fun k =>
    let u := C[k.val]'k.isLt
    let w := C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    [cut2eabOrigVert S u, cut2eabEdgeVert S u w]


def cut2eabLiftPath {V : ℕ} (S : List (CombTri V)) (γ : List (Fin V)) :
    List (Fin (cut2eabSdNumVerts V S)) :=
  if h : γ = [] then []
  else
    ((List.finRange (γ.length - 1)).flatMap fun r =>
      let u := γ[r.val]'(by omega)
      let w := γ[r.val + 1]'(by omega)
      [cut2eabOrigVert S u, cut2eabEdgeVert S u w]) ++
    [cut2eabOrigVert S (γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) Nat.zero_lt_one))]


noncomputable def cut2eabSubdivZ {L M : ℕ} (z : Fin (L + 1) → ℝ) (q : Fin (M + 1)) : ℝ :=
  if h : q.val < 2 * L then
    let i : Fin L := ⟨q.val / 2, by omega⟩
    if q.val % 2 = 0 then z i.castSucc
    else (1 / 2 : ℝ) * (z i.castSucc + z i.succ)
  else
    z (Fin.last L)


noncomputable def cut2eabRotZ {L' M' : ℕ} (z : Fin (L' + 1) → ℝ) (r₀ : ℕ)
    (q : Fin (M' + 1)) : ℝ :=
  if h1 : r₀ + q.val < L' then
    z ⟨r₀ + q.val, by omega⟩
  else if h2 : r₀ + q.val - L' ≤ L' then
    z ⟨r₀ + q.val - L', by omega⟩ + 1
  else
    0


def Cut2EASdCombSpec (V : ℕ) (S : List (CombTri V)) (c_m c_p : List (Fin V)) : Prop :=
  let V' := cut2eabSdNumVerts V S
  let E_L := cut2eabUndirEdgeList S
  let S' := cut2eabSdTris S
  let F'_std := S'.map dTriFinset
  let c_m' := cut2eabLiftCycle S c_m
  let c_p' := cut2eabLiftCycle S c_p
  let bdryDir' := cut2eCycleDirEdges c_p' ++ (cut2eCycleDirEdges c_m').map Prod.swap
  0 < V' ∧
  S' ≠ [] ∧
  F'_std.Nodup ∧
  (∀ τ ∈ S', τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
  surf2Verts V' F'_std = Finset.univ ∧
  IsSimpleGraphConn Finset.univ F'_std ∧
  3 ≤ c_m'.length ∧
  3 ≤ c_p'.length ∧
  c_m'.Nodup ∧
  c_p'.Nodup ∧
  (∀ u ∈ c_m', u ∉ c_p') ∧
  (combDirEdges S').Nodup ∧
  (∀ e ∈ bdryDir', e ∈ combDirEdges S' ∧ (e.2, e.1) ∉ combDirEdges S') ∧
  (∀ e ∈ combDirEdges S', (e.2, e.1) ∈ combDirEdges S' ↔ e ∉ bdryDir') ∧
  (∀ e : Finset (Fin V'),
    e ∈ surf2BdryEdges V' F'_std ↔ ∃ d ∈ bdryDir', e = {d.1, d.2}) ∧
  ((V' : ℤ) - ((surf2Edges V' F'_std).card : ℤ) + (S'.length : ℤ) = 0) ∧
  (∀ a b : Fin V, cut2eabEdgeVert S a b = cut2eabEdgeVert S b a) ∧
  (∀ a b : Fin V, cut2eabHasUndirEdge S a b →
    V ≤ (cut2eabEdgeVert S a b).val ∧ (cut2eabEdgeVert S a b).val < V + E_L.length) ∧
  (∀ a₁ b₁ a₂ b₂ : Fin V, cut2eabHasUndirEdge S a₁ b₁ → cut2eabHasUndirEdge S a₂ b₂ →
    (cut2eabEdgeVert S a₁ b₁ = cut2eabEdgeVert S a₂ b₂ ↔
      ({a₁, b₁} : Finset (Fin V)) = {a₂, b₂})) ∧
  (∀ a b : Fin V, (a, b) ∈ combDirEdges S →
    (cut2eabOrigVert S a, cut2eabEdgeVert S a b) ∈ combDirEdges S' ∧
    (cut2eabEdgeVert S a b, cut2eabOrigVert S b) ∈ combDirEdges S') ∧
  (∀ τ ∈ S', ∃ i : Fin S.length, τ.2.2 = cut2eabFaceVert S i) ∧
  (∀ x y : Fin V', (x, y) ∈ combDirEdges S' →
    (∀ i : Fin S.length, x ≠ cut2eabFaceVert S i ∧ y ≠ cut2eabFaceVert S i) →
    ∃ a b : Fin V, cut2eabHasUndirEdge S a b ∧
      ({x, y} : Finset (Fin V')) = {cut2eabOrigVert S a, cut2eabEdgeVert S a b}) ∧
  (∀ C : List (Fin V),
    3 ≤ C.length → C.Nodup →
    (∀ k : Fin C.length,
      cut2eabHasUndirEdge S (C[k.val]'k.isLt)
        (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) →
    let C' := cut2eabLiftCycle S C
    C'.length = 2 * C.length ∧
    C'.Nodup ∧
    (∀ k : Fin C.length,
      ∀ h0 : 2 * k.val < C'.length, ∀ h1 : 2 * k.val + 1 < C'.length,
        C'[2 * k.val]'h0 = cut2eabOrigVert S (C[k.val]'k.isLt) ∧
        C'[2 * k.val + 1]'h1 =
          cut2eabEdgeVert S (C[k.val]'k.isLt)
            (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
    (∀ u : Fin V',
      u ∈ C' ↔
        (∃ v ∈ C, u = cut2eabOrigVert S v) ∨
        (∃ k : Fin C.length,
          u = cut2eabEdgeVert S (C[k.val]'k.isLt)
            (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))))


def Cut2EASdLinkSpec (V : ℕ) (S : List (CombTri V)) (c_m c_p : List (Fin V)) : Prop :=
  let V' := cut2eabSdNumVerts V S
  let F'_std := (cut2eabSdTris S).map dTriFinset
  let c_m' := cut2eabLiftCycle S c_m
  let c_p' := cut2eabLiftCycle S c_p
  ∀ v : Fin V',
    let lkEdges := (F'_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((v ∈ c_m' ∨ v ∈ c_p') →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((v ∉ c_m' ∧ v ∉ c_p') →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)


def Cut2EASdGeomAndZSpec (V : ℕ) (S : List (CombTri V)) : Prop :=
  let V' := cut2eabSdNumVerts V S
  let S' := cut2eabSdTris S
  let ι := cut2eabSdIota S
  Set.InjOn ι (surf2Carrier V' (S'.map dTriFinset)) ∧
  ι '' (surf2Carrier V' (S'.map dTriFinset)) = surf2Carrier V (S.map dTriFinset) ∧
  (∀ v : Fin V, ι (Pi.single (cut2eabOrigVert S v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
  (∀ τ ∈ S', ∃ σ ∈ S,
    (∀ u ∈ dTriFinset τ, ι (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier V (dTriFinset σ)) ∧
    let p0 := ι (Pi.single τ.1 (1 : ℝ))
    let p1 := ι (Pi.single τ.2.1 (1 : ℝ))
    let p2 := ι (Pi.single τ.2.2 (1 : ℝ))
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) ∧
  (∀ (C : List (Fin V)) (z : Fin (C.length + 1) → ℝ),
    0 < C.length →
    (∀ i : Fin C.length,
      cut2eabHasUndirEdge S (C[i.val]'i.isLt)
        (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
    z (Fin.last C.length) = z 0 + 1 →
    (∀ i : Fin C.length, z i.castSucc < z i.succ) →
    let C' := cut2eabLiftCycle S C
    let z' : Fin (C'.length + 1) → ℝ := cut2eabSubdivZ z
    z' (Fin.last C'.length) = z' 0 + 1 ∧
    (∀ s : Fin C'.length, z' s.castSucc < z' s.succ) ∧
    (∀ s : Fin C'.length, ∃ (i : Fin C.length) (α₀ α₁ : ℝ),
      0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        let α := (1 - β) * α₀ + β * α₁
        ι ((1 - β) • (Pi.single (C'[s.val]'s.isLt) (1 : ℝ) : Fin V' → ℝ) +
           β • (Pi.single (C'[(s.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))) (1 : ℝ) : Fin V' → ℝ)) =
          (1 - α) • (Pi.single (C[i.val]'i.isLt) (1 : ℝ) : Fin V → ℝ) +
          α • (Pi.single (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) : Fin V → ℝ) ∧
        (1 - β) * z' s.castSucc + β * z' s.succ = (1 - α) * z i.castSucc + α * z i.succ))

noncomputable def senc_sScale1D (L δ t : ℝ) : ℝ :=
  ((8 / 7 : ℝ) * (L - δ)) * t +
    (8 * δ - (8 / 7 : ℝ) * (L - δ)) * max 0 (t - 7 / 8) -
    (8 * δ - (8 / 7 : ℝ) * (L - δ)) * max 0 (-t - 7 / 8)


noncomputable def senc_sScale1DInv (L δ s : ℝ) : ℝ :=
  ((7 / 8 : ℝ) * (L - δ)⁻¹) * s +
    ((8 * δ)⁻¹ - (7 / 8 : ℝ) * (L - δ)⁻¹) * max 0 (s - (L - δ)) -
    ((8 * δ)⁻¹ - (7 / 8 : ℝ) * (L - δ)⁻¹) * max 0 (-s - (L - δ))


noncomputable def senc_phiScale (c₁ δ_x R_m : ℝ) (u : R3) : R3 :=
  BraidClosure.mkR3
    (senc_sScale1D c₁ δ_x (u 0))
    (senc_sScale1D R_m (1 / 8) (u 1))
    (senc_sScale1D R_m (1 / 8) (u 2))


noncomputable def senc_phiScaleInv (c₁ δ_x R_m : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3
    (senc_sScale1DInv c₁ δ_x (x 0))
    (senc_sScale1DInv R_m (1 / 8) (x 1))
    (senc_sScale1DInv R_m (1 / 8) (x 2))


def senc_lexLtR3 (x y : R3) : Prop :=
  x 0 < y 0 ∨ (x 0 = y 0 ∧ (x 1 < y 1 ∨ (x 1 = y 1 ∧ x 2 < y 2)))


def senc_triLexEdges (τ : R3 × R3 × R3) : List (R3 × R3) :=
  [(τ.1, τ.2.1), (τ.1, τ.2.2), (τ.2.1, τ.2.2)]


noncomputable def senc_rayHitZ2 (t : R3 × R3 × R3) (p₀ v : R3) : ZMod 2 :=
  if @decide (∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v ∈ surfTriHull t) (Classical.propDecidable _)
  then 1 else 0


def senc_isGenericRayDir (K : List (R3 × R3 × R3)) (p₀ v : R3) : Prop :=
  v ≠ 0 ∧
  (∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0) ∧
  (∀ t ∈ K, ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ surfTriEdges t)


noncomputable def senc_rayParity (K : List (R3 × R3 × R3)) (p₀ v : R3) : ZMod 2 :=
  (K.map (fun t => senc_rayHitZ2 t p₀ v)).sum


noncomputable def senc_baryGridPt (N : ℕ) (t : R3 × R3 × R3) (i j : ℕ) : R3 :=
  ((1 : ℝ) - ((i : ℝ) + (j : ℝ)) / (N : ℝ)) • t.1 +
    ((i : ℝ) / (N : ℝ)) • t.2.1 +
    ((j : ℝ) / (N : ℝ)) • t.2.2


noncomputable def senc_barySubdivTri (N : ℕ) (t : R3 × R3 × R3) : List (R3 × R3 × R3) :=
  (List.range N).flatMap (fun i =>
    (List.range (N - i)).flatMap (fun j =>
      let p00 := senc_baryGridPt N t i j
      let p10 := senc_baryGridPt N t (i + 1) j
      let p01 := senc_baryGridPt N t i (j + 1)
      let p11 := senc_baryGridPt N t (i + 1) (j + 1)
      if i + j + 2 ≤ N then
        [(p00, p10, p01), (p10, p01, p11)]
      else
        [(p00, p10, p01)]))


def senc_LocalRayParityToolkitProp : Prop :=
  (∀ (normals : List R3) (segs : List (R3 × R3)) (p₀ v₀ : R3) (r : ℝ),
    (∀ n ∈ normals, n ≠ 0) →
    (∀ s ∈ segs, p₀ ∉ segment ℝ s.1 s.2) →
    0 < r →
    ∃ v ∈ Metric.ball v₀ r,
      v ≠ 0 ∧
      (∀ n ∈ normals, inner ℝ n v ≠ 0) ∧
      (∀ s ∈ segs, ∀ μ : ℝ, p₀ + μ • v ∉ segment ℝ s.1 s.2)) ∧
  (∀ (t : R3 × R3 × R3), ¬ Collinear ℝ (surfTriVerts t) →
    (∀ (p₀ v₀ : R3),
      p₀ ∉ surfTriHull t →
      det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v₀ ≠ 0 →
      (∀ lam : ℝ, 0 < lam → p₀ + lam • v₀ ∉ surfTriEdges t) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p' ∈ Metric.ball p₀ δ, ∀ v' ∈ Metric.ball v₀ δ,
          p' ∉ surfTriHull t ∧
          det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v' ≠ 0 ∧
          (∀ lam : ℝ, 0 < lam → p' + lam • v' ∉ surfTriEdges t) ∧
          senc_rayHitZ2 t p' v' = senc_rayHitZ2 t p₀ v₀) ∧
    (∀ (v : R3) (s₀ : ℝ),
      det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0 →
      0 < s₀ →
      let z_star : R3 := (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)
      let q_minus : R3 := z_star - s₀ • v
      let q_plus : R3 := z_star + s₀ • v
      z_star ∈ surfTriOpen t ∧
      q_minus ∉ surfTriHull t ∧
      q_plus ∉ surfTriHull t ∧
      (∀ lam : ℝ, 0 < lam → q_minus + lam • v ∉ surfTriEdges t) ∧
      (∀ lam : ℝ, 0 < lam → q_plus + lam • v ∉ surfTriEdges t) ∧
      senc_rayHitZ2 t q_minus v = 1 ∧
      senc_rayHitZ2 t q_plus v = 0)) ∧
  (∀ (w₀ w₁ w₂ w₃ p₀ v : R3),
    let F₀ := (w₁, w₂, w₃)
    let F₁ := (w₀, w₂, w₃)
    let F₂ := (w₀, w₁, w₃)
    let F₃ := (w₀, w₁, w₂)
    p₀ ∉ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) →
    v ≠ 0 →
    (∀ F ∈ [F₀, F₁, F₂, F₃],
      ¬ Collinear ℝ (surfTriVerts F) → det3Vec (F.2.1 - F.1) (F.2.2 - F.1) v ≠ 0) →
    (∀ e ∈ [(w₀, w₁), (w₀, w₂), (w₀, w₃), (w₁, w₂), (w₁, w₃), (w₂, w₃)],
      ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ e.1 e.2) →
    senc_rayHitZ2 F₀ p₀ v + senc_rayHitZ2 F₁ p₀ v +
      senc_rayHitZ2 F₂ p₀ v + senc_rayHitZ2 F₃ p₀ v = 0) ∧
  (∀ (N : ℕ) (t : R3 × R3 × R3),
    1 ≤ N →
    ¬ Collinear ℝ (surfTriVerts t) →
    senc_lexLtR3 t.1 t.2.1 →
    senc_lexLtR3 t.2.1 t.2.2 →
    let subs := senc_barySubdivTri N t
    let D := max (‖t.2.1 - t.1‖) (max (‖t.2.2 - t.1‖) (‖t.2.2 - t.2.1‖))
    subs.Nodup ∧
    (∀ τ ∈ subs,
      senc_lexLtR3 τ.1 τ.2.1 ∧
      senc_lexLtR3 τ.2.1 τ.2.2 ∧
      ¬ Collinear ℝ (surfTriVerts τ) ∧
      surfTriHull τ ⊆ surfTriHull t ∧
      ∀ x ∈ surfTriHull τ, ∀ y ∈ surfTriHull τ, ‖x - y‖ ≤ D / (N : ℝ)) ∧
    (∀ (e₁ e₂ : R3), (∃ τ ∈ subs, (e₁, e₂) ∈ senc_triLexEdges τ) →
      ((∃ (a b : R3), (a, b) ∈ senc_triLexEdges t ∧
          ∃ k < N,
            e₁ = (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b ∧
            e₂ = (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • a +
              (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • b ∧
            (1 / 2 : ℝ) • (e₁ + e₂) ∈ openSegment ℝ a b) ∧
        ∃! τ : R3 × R3 × R3, τ ∈ subs ∧ (e₁, e₂) ∈ senc_triLexEdges τ) ∨
      ((1 / 2 : ℝ) • (e₁ + e₂) ∈ surfTriOpen t ∧
        ∀ τ ∈ subs, (e₁, e₂) ∈ senc_triLexEdges τ →
          ∃! τ' : R3 × R3 × R3, τ' ∈ subs ∧ τ' ≠ τ ∧ (e₁, e₂) ∈ senc_triLexEdges τ')) ∧
    (∀ (a b : R3), (a, b) ∈ senc_triLexEdges t →
      ∀ k < N,
        let e₁ := (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b
        let e₂ := (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • a +
          (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • b
        ∃! τ : R3 × R3 × R3, τ ∈ subs ∧ (e₁, e₂) ∈ senc_triLexEdges τ) ∧
    (∀ (p₀ v : R3),
      det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0 →
      (∀ τ ∈ subs, ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ surfTriEdges τ) →
      senc_rayParity subs p₀ v = senc_rayHitZ2 t p₀ v))

def cut2easLinkNext {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (v cur : Fin N_sd) : Fin N_sd :=
  match (combLinkArrows tris_sd v).find? (fun p => p.1 == cur) with
  | some p => p.2
  | none => cur


def cut2easLinkWalk {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (v : Fin N_sd) :
    ℕ → Fin N_sd → List (Fin N_sd)
  | 0, _ => []
  | m + 1, cur => cur :: cut2easLinkWalk tris_sd v m (cut2easLinkNext tris_sd v cur)


def cut2easBdryOrig {N_sd : ℕ} (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd))
    (m : Fin (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)) : Fin N_sd :=
  let M := γ_seam.length - 1
  let L_p := cyc_p_sd.length
  let L_m := cyc_m_sd.length
  if h0 : 0 < γ_seam.length then
    if hm0 : m.val ≤ M then
      γ_seam[m.val]'(by dsimp only [M] at hm0; omega)
    else if hm1 : m.val < M + L_p then
      cyc_p_sd[m.val - M]'(by dsimp only [M, L_p] at hm0 hm1; omega)
    else if hm2 : m.val ≤ 2 * M + L_p then
      γ_seam[2 * M + L_p - m.val]'(by dsimp only [M, L_p] at hm1 hm2 ⊢; omega)
    else
      cyc_m_sd[2 * M + L_p + L_m - m.val]'(by
        have hm := m.isLt; dsimp only [M, L_p, L_m] at hm2 ⊢; omega)
  else
    if hp : m.val < L_p then
      cyc_p_sd[m.val]'hp
    else
      cyc_m_sd[m.val - L_p]'(by have hm := m.isLt; dsimp only [L_p] at hp ⊢; omega)


def cut2easOrig {N_sd : ℕ} (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) :
    Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)) → Fin N_sd :=
  Fin.addCases id (cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam)


noncomputable def cut2easPushOrig {N_sd : ℕ} (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) :
    (Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)) → ℝ) →ₗ[ℝ]
      (Fin N_sd → ℝ) where
  toFun z := ∑ w : Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)),
    z w • Pi.single (cut2easOrig cyc_m_sd cyc_p_sd γ_seam w) (1 : ℝ)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def cut2easLiftCorner {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) (v x : Fin N_sd) :
    Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)) :=
  let M := γ_seam.length - 1
  let L_p := cyc_p_sd.length
  let L_m := cyc_m_sd.length
  let K := 2 * M + L_p + L_m
  if hLen : 5 ≤ γ_seam.length ∧ 3 ≤ L_m ∧ 3 ≤ L_p then
    if hv0 : v = γ_seam[0]'(by omega) then
      let us := cut2easLinkWalk tris_sd v ((combLinkArrows tris_sd v).length + 1)
        (cyc_m_sd[L_m - 1]'(by dsimp only [L_m] at hLen ⊢; omega))
      let i_seam := List.idxOf (γ_seam[1]'(by omega)) us
      let m : ℕ := if List.idxOf x us < i_seam then 2 * M + L_p else 0
      Fin.natAdd N_sd ⟨m, by dsimp only [m, K, M, L_p, L_m] at hLen ⊢; split_ifs <;> omega⟩
    else if hvM : v = γ_seam[M]'(by dsimp only [M]; omega) then
      let us := cut2easLinkWalk tris_sd v ((combLinkArrows tris_sd v).length + 1)
        (cyc_p_sd[1]'(by dsimp only [L_p] at hLen; omega))
      let i_seam := List.idxOf (γ_seam[M - 1]'(by dsimp only [M]; omega)) us
      let m : ℕ := if List.idxOf x us < i_seam then M else M + L_p
      Fin.natAdd N_sd ⟨m, by dsimp only [m, K, M, L_p, L_m] at hLen ⊢; split_ifs <;> omega⟩
    else if hvg : v ∈ γ_seam then
      let r := List.idxOf v γ_seam
      if hr : 0 < r ∧ r < M then
        let us := cut2easLinkWalk tris_sd v (combLinkArrows tris_sd v).length
          (γ_seam[r + 1]'(by dsimp only [M] at hr; omega))
        let i_prev := List.idxOf (γ_seam[r - 1]'(by dsimp only [M] at hr; omega)) us
        let m : ℕ := if List.idxOf x us < i_prev then r else 2 * M + L_p - r
        Fin.natAdd N_sd ⟨m, by dsimp only [m, K, M, L_p, L_m] at hLen hr ⊢; split_ifs <;> omega⟩
      else
        Fin.castAdd K v
    else if hvp : v ∈ cyc_p_sd then
      let j := List.idxOf v cyc_p_sd
      if hj : 0 < j ∧ j < L_p then
        Fin.natAdd N_sd ⟨M + j, by dsimp only [K, M, L_p, L_m] at hLen hj ⊢; omega⟩
      else
        Fin.castAdd K v
    else if hvm : v ∈ cyc_m_sd then
      let s := List.idxOf v cyc_m_sd
      if hs : 0 < s ∧ s < L_m then
        Fin.natAdd N_sd ⟨2 * M + L_p + (L_m - s), by dsimp only [K, M, L_p, L_m] at hLen hs ⊢; omega⟩
      else
        Fin.castAdd K v
    else
      Fin.castAdd K v
  else
    Fin.castAdd K v


def cut2easSlitTri {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd))
    (t : CombTri N_sd) :
    Finset (Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length))) :=
  {cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam t.1 t.2.1,
   cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam t.2.1 t.2.2,
   cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam t.2.2 t.1}


def cut2easTrisD {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) :
    List (Finset (Fin (N_sd + (2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length)))) :=
  tris_sd.map (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam)


def cut2easCycD (N_sd M L_p L_m : ℕ) : List (Fin (N_sd + (2 * M + L_p + L_m))) :=
  (List.finRange (2 * M + L_p + L_m)).map (Fin.natAdd N_sd)


def IsCut2EASCombSeamCut (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) : Prop :=
  IsCut2EOriAnnulus2 N_sd tris_sd cyc_m_sd cyc_p_sd ∧
  5 ≤ γ_seam.length ∧
  γ_seam.Nodup ∧
  (∀ h0g : 0 < γ_seam.length, ∀ h0m : 0 < cyc_m_sd.length,
    γ_seam[0]'h0g = cyc_m_sd[0]'h0m) ∧
  (∀ hLg : γ_seam.length - 1 < γ_seam.length, ∀ h0p : 0 < cyc_p_sd.length,
    γ_seam[γ_seam.length - 1]'hLg = cyc_p_sd[0]'h0p) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < γ_seam.length,
    (0 < r → γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_m_sd ∧
             γ_seam[r]'(Nat.lt_of_succ_lt hr) ∉ cyc_p_sd) ∧
    (γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr) ∈ combDirEdges tris_sd ∧
    (γ_seam[r + 1]'hr, γ_seam[r]'(Nat.lt_of_succ_lt hr)) ∈ combDirEdges tris_sd) ∧
  (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ cyc_m_sd ∧ z ∉ cyc_p_sd ∧ z ∉ γ_seam) ∧
  (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
    (x ∈ cyc_m_sd ∨ x ∈ cyc_p_sd ∨ x ∈ γ_seam) →
    (y ∈ cyc_m_sd ∨ y ∈ cyc_p_sd ∨ y ∈ γ_seam) →
    (∃ d ∈ cut2eCycleDirEdges cyc_m_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
    (∃ d ∈ cut2eCycleDirEdges cyc_p_sd, ({x, y} : Finset (Fin N_sd)) = {d.1, d.2}) ∨
    (∃ (r : ℕ) (hr : r + 1 < γ_seam.length),
      ({x, y} : Finset (Fin N_sd)) = {γ_seam[r]'(Nat.lt_of_succ_lt hr), γ_seam[r + 1]'hr}))


def IsCut2EASLinkAndSlotSpec {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) : Prop :=
  let M := γ_seam.length - 1
  let L_m := cyc_m_sd.length
  let L_p := cyc_p_sd.length
  let tris_D := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
  (∀ v x : Fin N_sd,
    cut2easOrig cyc_m_sd cyc_p_sd γ_seam
      (cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam v x) = v) ∧
  tris_D.Nodup ∧
  (∀ t ∈ tris_sd,
    (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).card = 3 ∧
    (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t).image
      (cut2easOrig cyc_m_sd cyc_p_sd γ_seam) = dTriFinset t) ∧
  (∀ x y u : Fin N_sd,
    (y, u) ∈ combLinkArrows tris_sd x → u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
    cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam x y =
      cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam x u) ∧
  (∀ u : Fin N_sd, u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
    ∃ us : List (Fin N_sd),
      us.Nodup ∧ u ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows tris_sd u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∧
  (∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p),
    let v₀ := γ_seam[0]'(by omega)
    let d := (combLinkArrows tris_sd v₀).length
    let us := cut2easLinkWalk tris_sd v₀ (d + 1) (cyc_m_sd[L_m - 1]'(by omega))
    let i_seam := List.idxOf (γ_seam[1]'(by omega)) us
    us.length = d + 1 ∧ us.Nodup ∧ v₀ ∉ us ∧
    2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
    (∀ h0 : 0 < us.length, us[0]'h0 = cyc_m_sd[L_m - 1]'(by omega)) ∧
    (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[1]'(by omega)) ∧
    (∀ hd : d < us.length, us[d]'hd = cyc_m_sd[1]'(by omega)) ∧
    (combLinkArrows tris_sd v₀).Perm ((List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by have := i.isLt; omega),
       us[i.val + 1]'(by have := i.isLt; omega))) ∧
    (∀ q : Fin us.length,
      (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = i_seam ∨ q.val = d))) ∧
  (∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p),
    let v_M := γ_seam[M]'(by omega)
    let d := (combLinkArrows tris_sd v_M).length
    let us := cut2easLinkWalk tris_sd v_M (d + 1) (cyc_p_sd[1]'(by omega))
    let i_seam := List.idxOf (γ_seam[M - 1]'(by omega)) us
    us.length = d + 1 ∧ us.Nodup ∧ v_M ∉ us ∧
    2 ≤ i_seam ∧ i_seam + 2 ≤ d ∧
    (∀ h0 : 0 < us.length, us[0]'h0 = cyc_p_sd[1]'(by omega)) ∧
    (∀ hs : i_seam < us.length, us[i_seam]'hs = γ_seam[M - 1]'(by omega)) ∧
    (∀ hd : d < us.length, us[d]'hd = cyc_p_sd[L_p - 1]'(by omega)) ∧
    (combLinkArrows tris_sd v_M).Perm ((List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by have := i.isLt; omega),
       us[i.val + 1]'(by have := i.isLt; omega))) ∧
    (∀ q : Fin us.length,
      (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = i_seam ∨ q.val = d))) ∧
  (∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
     (r : ℕ) (hr : r < M), 0 < r →
    let v := γ_seam[r]'(by omega)
    let d := (combLinkArrows tris_sd v).length
    let us := cut2easLinkWalk tris_sd v d (γ_seam[r + 1]'(by omega))
    let i_prev := List.idxOf (γ_seam[r - 1]'(by omega)) us
    us.length = d ∧ us.Nodup ∧ v ∉ us ∧
    2 ≤ i_prev ∧ i_prev + 2 ≤ d ∧
    (∀ h0 : 0 < us.length, us[0]'h0 = γ_seam[r + 1]'(by omega)) ∧
    (∀ hp : i_prev < us.length, us[i_prev]'hp = γ_seam[r - 1]'(by omega)) ∧
    (combLinkArrows tris_sd v).Perm ((List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
    (∀ q : Fin us.length,
      (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = i_prev))) ∧
  (∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
     (j : ℕ) (hj : j < L_p), 0 < j →
    let v := cyc_p_sd[j]'hj
    let d := (combLinkArrows tris_sd v).length
    let us := cut2easLinkWalk tris_sd v (d + 1)
      (cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega)))
    us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 2 ≤ d ∧
    (∀ h0 : 0 < us.length,
      us[0]'h0 = cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega))) ∧
    (∀ hd : d < us.length,
      us[d]'hd = cyc_p_sd[(j + L_p - 1) % L_p]'(Nat.mod_lt _ (by omega))) ∧
    (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by have := i.isLt; omega),
       us[i.val + 1]'(by have := i.isLt; omega))) ∧
    (∀ q : Fin us.length,
      (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = d))) ∧
  (∀ (hG : 5 ≤ γ_seam.length) (hM : 3 ≤ L_m) (hP : 3 ≤ L_p)
     (s : ℕ) (hs : s < L_m), 0 < s →
    let v := cyc_m_sd[s]'hs
    let d := (combLinkArrows tris_sd v).length
    let us := cut2easLinkWalk tris_sd v (d + 1)
      (cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (by omega)))
    us.length = d + 1 ∧ us.Nodup ∧ v ∉ us ∧ 2 ≤ d ∧
    (∀ h0 : 0 < us.length,
      us[0]'h0 = cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ (by omega))) ∧
    (∀ hd : d < us.length,
      us[d]'hd = cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (by omega))) ∧
    (combLinkArrows tris_sd v).Perm ((List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by have := i.isLt; omega),
       us[i.val + 1]'(by have := i.isLt; omega))) ∧
    (∀ q : Fin us.length,
      (us[q.val]'q.isLt ∈ cyc_m_sd ∨ us[q.val]'q.isLt ∈ cyc_p_sd ∨ us[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = d)))


def IsCut2EASSlitLinkDecomp {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)) : Prop :=
  let K := 2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length
  let N_D := N_sd + K
  let tris_D := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
  (∀ w : Fin N_D,
    w ∈ surf2Verts N_D tris_D ↔
      (∃ u : Fin N_sd, u ∉ cyc_m_sd ∧ u ∉ cyc_p_sd ∧ u ∉ γ_seam ∧ w = Fin.castAdd K u) ∨
      (∃ m : Fin K, w = Fin.natAdd N_sd m)) ∧
  (∀ u : Fin N_sd, u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
    let w := Fin.castAdd K u
    let lkEdges := (tris_D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    ∃ U : List (Fin N_D),
      3 ≤ U.length ∧ U.Nodup ∧
      lkEdges.Perm ((List.finRange U.length).map (fun r =>
        ({U[r.val]'r.isLt,
          U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
            Finset (Fin N_D))))) ∧
  (∀ m : Fin K,
    let b := Fin.natAdd N_sd m
    let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
    ∃ W : List (Fin N_D),
      3 ≤ W.length ∧ W.Nodup ∧
      (∀ h0 : 0 < W.length,
        W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
      (∀ hL : W.length - 1 < W.length,
        W[W.length - 1]'hL =
          Fin.natAdd N_sd ⟨(m.val + K - 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
      (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
        (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
      lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
        ({W[s.val]'(by have := s.isLt; omega),
          W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))))

def IsCollarSquareTubeSurf (h_tilde h_tilde_inv : R3 → R3)
    (c₁ c_in : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ) (K : List AnnTri3) : Prop :=
  K ≠ [] ∧
  IsOrientedTriSurf2 K ∧
  IsPreconnected (annSurfCarrier K) ∧
  annSurfCarrier K ⊆
    h_tilde '' {x : R3 | |x 0| ≤ c₁ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r} ∧
  annBdryCarrier K =
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
  ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col ≤ (c₁ - c_in) / 7 ∧
    {z : R3 | z ∈ annSurfCarrier K ∧ c_in - δ_col ≤ |h_tilde_inv z 0|} =
      h_tilde '' {x : R3 | c_in - δ_col ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}

noncomputable def cut2sbVecLoop {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pts : List E) (t : ℝ) : E :=
  if h : pts.length = 0 then 0
  else
    let M : ℕ := pts.length
    let s : ℝ := (M : ℝ) * (t - (Int.floor t : ℝ))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hk : k < M :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one)
    have hk1 : (k + 1) % M < M := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    (1 - α) • (pts[k]'hk) + α • (pts[(k + 1) % M]'hk1)


noncomputable def cut2sbInterpChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pts : List E) (u : ℝ) : E :=
  if h : pts.length ≤ 1 then pts.headD 0
  else
    let n : ℕ := pts.length - 1
    let s : ℝ := max 0 (min (n : ℝ) ((n : ℝ) * u))
    let k : ℕ := min (n - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hn_pos : 0 < n := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
    have hk_n : k < n :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn_pos Nat.zero_lt_one)
    have hk : k < pts.length := Nat.lt_of_lt_of_le hk_n (Nat.sub_le _ _)
    have hk1 : k + 1 < pts.length := Nat.add_lt_of_lt_sub hk_n
    (1 - α) • (pts[k]'hk) + α • (pts[k + 1]'hk1)


def cut2sbSqBdrySet : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | max (|y.1|) (|y.2|) = 1}


noncomputable def cut2sbSqBdryMap {E : Type*} (f : ℝ → E) (y : ℝ × ℝ) : E :=
  f ((sqPerimCoord y.1 y.2).2 / 8)


noncomputable def cut2sbSqRadCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v₀ : E) (f : ℝ → E) (y : ℝ × ℝ) : E :=
  let r : ℝ := max (|y.1|) (|y.2|)
  if r = 0 then v₀
  else (1 - r) • v₀ + r • cut2sbSqBdryMap f (r⁻¹ • y)


noncomputable def cut2sbAlexSqCone (g_bdry : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let r : ℝ := max (|y.1|) (|y.2|)
  if r = 0 then (0, 0)
  else r • g_bdry (r⁻¹ • y)


def cut2sbDualStar (S : PBTCCombSurf2) (u : Fin S.n) : Set (Fin S.n → ℝ) :=
  {q : Fin S.n → ℝ | q ∈ S.carrier ∧ ∀ v : Fin S.n, q v ≤ q u}


def cut2sbDualBdry (S : PBTCCombSurf2) (u : Fin S.n) : Set (Fin S.n → ℝ) :=
  {q : Fin S.n → ℝ | q ∈ cut2sbDualStar S u ∧ ∃ v : Fin S.n, v ≠ u ∧ q v = q u}


noncomputable def cut2sbDualRho (S : PBTCCombSurf2) (u : Fin S.n) (q : Fin S.n → ℝ) : ℝ :=
  if hne : ((Finset.univ : Finset (Fin S.n)).erase u).Nonempty then
    1 - q u + ((Finset.univ : Finset (Fin S.n)).erase u).sup' hne (fun v => q v)
  else 0


noncomputable def cut2sbDualPerimPts (S : PBTCCombSurf2) (u : Fin S.n)
    (us : List (Fin S.n)) : List (Fin S.n → ℝ) :=
  (List.finRange us.length).flatMap (fun k =>
    let d := us.length
    let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := us[k.val]'k.isLt
    [simpBarycenter S.n {u, v_prev, v_cur}, simpBarycenter S.n {u, v_cur}])


noncomputable def cut2sbDualPerimLoop (S : PBTCCombSurf2) (u : Fin S.n)
    (us : List (Fin S.n)) (t : ℝ) : Fin S.n → ℝ :=
  cut2sbVecLoop (cut2sbDualPerimPts S u us) t


noncomputable def cut2sbDualSqMap (S : PBTCCombSurf2) (u : Fin S.n)
    (us : List (Fin S.n)) (y : ℝ × ℝ) : Fin S.n → ℝ :=
  cut2sbSqRadCone (Pi.single u (1 : ℝ)) (cut2sbDualPerimLoop S u us) y


noncomputable def cut2sbEvalWallHalf (M : ZHCombMan3) (V_S : Finset (Fin M.n))
    (u_hat v_hat y_hat : Fin M.n) (rimHalf : List (Finset (Fin M.n)))
    (σ s : ℝ) : Fin M.n → ℝ :=
  let b_e := simpBarycenter M.n {u_hat, v_hat}
  let b_f := simpBarycenter M.n {u_hat, v_hat, y_hat}
  let rimVecs := rimHalf.map (cut2epSplitBaryPt M V_S)
  let p_last := rimVecs.getLastD b_f
  letI := Classical.propDecidable
  if max σ s ≤ 0 then b_e
  else if σ ≤ s then
    (1 - s) • b_e + s • cut2sbInterpChain rimVecs (σ / s)
  else
    (1 - σ) • b_e + (σ - s) • b_f + s • p_last


noncomputable def cut2sbEvalWall (S : PBTCCombSurf2) (M : ZHCombMan3)
    (ι_S : Fin S.n → Fin M.n)
    (usOf : Fin S.n → List (Fin S.n))
    (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n))
    (u : Fin S.n) (b : Bool) (q : Fin S.n → ℝ) (s : ℝ) : Fin M.n → ℝ :=
  letI := Classical.propDecidable
  let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
  let us := usOf u
  let d := us.length
  match (List.finRange d).find? (fun k => decide (q (us[k.val]'k.isLt) = q u)) with
  | none => pbtcPushLinear ι_S q
  | some k =>
      let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := us[k.val]'k.isLt
      let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
      let m_k := (wChainOf u v_cur b).length
      if q v_prev ≥ q v_next then
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
          ((rim.take (m_k + 1)).reverse) (3 * q v_prev) s
      else
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next)
          (rim.drop m_k) (3 * q v_next) s


def cut2sbLocalLidSet (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (b : Bool) : Set (Fin M.n → ℝ) :=
  {z : Fin M.n → ℝ | ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
    (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
     else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
    z ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
    (∑ v ∈ V_S, z v) = 1 / 2 ∧
    ∀ v ∈ V_S, z v ≤ z u_hat}


def cut2sbLocalHalfCupSet (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (V_S : Finset (Fin M.n)) (u_hat : Fin M.n) (b : Bool) : Set (Fin M.n → ℝ) :=
  {z : Fin M.n → ℝ | ∃ t ∈ M.tets, u_hat ∈ zhTetFinset t ∧
    (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
     else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
    z ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
    1 / 2 ≤ (∑ v ∈ V_S, z v) ∧
    ∀ v ∈ V_S, z v ≤ z u_hat}


noncomputable def cut2sbCupGamma {n : ℕ} (V_S : Finset (Fin n)) (u_hat : Fin n)
    (z : Fin n → ℝ) : ℝ :=
  if hne : (V_S.erase u_hat).Nonempty then
    1 - z u_hat + (V_S.erase u_hat).sup' hne (fun v => z v)
  else 0


noncomputable def cut2sbWeight {n : ℕ} (c₁ δ : ℝ) (h_ext : Fin n → ℝ)
    (V_S : Finset (Fin n)) (i : Fin n) : ℝ :=
  letI := Classical.propDecidable
  if i ∈ V_S then 1 else max 1 (|h_ext i - c₁| / δ - 1)


noncomputable def cut2sbThetaMu {n : ℕ} (c₁ δ : ℝ) (h_ext : Fin n → ℝ)
    (V_S : Finset (Fin n)) (z : Fin n → ℝ) : Fin n → ℝ :=
  let denom : ℝ := ∑ k : Fin n, cut2sbWeight c₁ δ h_ext V_S k * z k
  fun i => (cut2sbWeight c₁ δ h_ext V_S i * z i) / denom


noncomputable def cut2sbThetaMuInv {n : ℕ} (c₁ δ : ℝ) (h_ext : Fin n → ℝ)
    (V_S : Finset (Fin n)) (zt : Fin n → ℝ) : Fin n → ℝ :=
  let denom : ℝ := ∑ k : Fin n, (cut2sbWeight c₁ δ h_ext V_S k)⁻¹ * zt k
  fun i => ((cut2sbWeight c₁ δ h_ext V_S i)⁻¹ * zt i) / denom


def IsCut2SBDualStarSpec (S : PBTCCombSurf2) (usOf : Fin S.n → List (Fin S.n)) : Prop :=
  (S.carrier = ⋃ u : Fin S.n, cut2sbDualStar S u) ∧
  ∀ u : Fin S.n,
    IsCompact (cut2sbDualStar S u) ∧
    Continuous (cut2sbDualRho S u) ∧
    (∀ q ∈ cut2sbDualStar S u,
      cut2sbDualRho S u q ∈ Set.Icc (0 : ℝ) 1 ∧
      (cut2sbDualRho S u q = 0 ↔ q = Pi.single u 1) ∧
      (cut2sbDualRho S u q = 1 ↔ q ∈ cut2sbDualBdry S u)) ∧
    (∀ q ∈ cut2sbDualStar S u, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      cut2sbDualRho S u q ≤ r →
      Pi.single u (1 : ℝ) + r⁻¹ • (q - Pi.single u (1 : ℝ)) ∈ cut2sbDualStar S u ∧
      cut2sbDualRho S u (Pi.single u (1 : ℝ) + r⁻¹ • (q - Pi.single u (1 : ℝ))) =
        r⁻¹ * cut2sbDualRho S u q) ∧
    ContinuousOn (cut2sbDualSqMap S u (usOf u)) (closedSquare2 1) ∧
    Set.BijOn (cut2sbDualSqMap S u (usOf u)) (closedSquare2 1) (cut2sbDualStar S u) ∧
    Set.BijOn (cut2sbDualSqMap S u (usOf u)) cut2sbSqBdrySet (cut2sbDualBdry S u) ∧
    (∀ t : ℝ,
      cut2sbDualSqMap S u (usOf u) (sqPerimParam 1 (8 * t)) =
        cut2sbDualPerimLoop S u (usOf u) t) ∧
    (∀ y ∈ closedSquare2 1,
      cut2sbDualRho S u (cut2sbDualSqMap S u (usOf u) y) = max (|y.1|) (|y.2|))


def IsCut2SBWallSpec (S : PBTCCombSurf2) (M : ZHCombMan3) (c₁ : ℝ)
    (h_ext : Fin M.n → ℝ) (ι_S : Fin S.n → Fin M.n)
    (usOf : Fin S.n → List (Fin S.n))
    (tChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChainOf : Fin S.n → Fin S.n → Bool → List (Fin M.n)) : Prop :=
  let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
  (∀ u : Fin S.n, ∀ b : Bool,
    let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
    ContinuousOn
      (fun p : (Fin S.n → ℝ) × ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b p.1 p.2)
      (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ q ∈ cut2sbDualBdry S u,
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q 0 = pbtcPushLinear ι_S q) ∧
    (∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let w := cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s
      w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b ∧
      (∑ v ∈ V_S, w v) = 1 - s / 2 ∧
      cut2sbCupGamma V_S (ι_S u) w = 1 ∧
      (∀ u' : Fin S.n, w (ι_S u') = w (ι_S u) → q ∈ cut2sbDualStar S u')) ∧
    Set.BijOn
      (fun p : (Fin S.n → ℝ) × ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b p.1 p.2)
      (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1)
      {w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) w = 1} ∧
    Set.BijOn
      (fun q : Fin S.n → ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q 1)
      (cut2sbDualBdry S u)
      (cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT) ∧
    (cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT =
      {p ∈ cut2sbLocalLidSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) p = 1})) ∧
  (∀ u₁ u₂ : Fin S.n, u₁ ≠ u₂ → ∀ b : Bool,
    ∀ q ∈ cut2sbDualStar S u₁ ∩ cut2sbDualStar S u₂, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u₁ b q s =
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u₂ b q s)

noncomputable def cut2eqWrapZ (y : ℝ) : ℤ :=
  -Int.floor (1 / 2 - y)


noncomputable def cut2eqWrapStrip (p : ℝ × ℝ) : (ℝ × ℝ) × ℤ :=
  ((p.1, p.2 - (cut2eqWrapZ p.2 : ℝ)), cut2eqWrapZ p.2)


noncomputable def cut2eqLiftHalf (zm0 zp0_sh : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  cut2eAddZ1 q (Int.floor (cut2eaSeamLine zm0 zp0_sh q.1 - q.2) + 1)


noncomputable def cut2eqShiftTri (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (k : ℤ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (cut2eAddZ1 T.1 k, cut2eAddZ1 T.2.1 k, cut2eAddZ1 T.2.2 k)


open Classical in
noncomputable def cut2eqFundVerts
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Finset (ℝ × ℝ) :=
  (mTris.flatMap (fun T =>
    [(cut2eqWrapStrip T.1).1, (cut2eqWrapStrip T.2.1).1, (cut2eqWrapStrip T.2.2).1])).toFinset


noncomputable def cut2eqNumVerts
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  (cut2eqFundVerts mTris).card


noncomputable def cut2eqPFund
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (u : Fin (cut2eqNumVerts mTris)) : ℝ × ℝ :=
  ((cut2eqFundVerts mTris).equivFin.symm u).1


open Classical in
noncomputable def cut2eqVertOpt
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (p : ℝ × ℝ) :
    Option (Fin (cut2eqNumVerts mTris)) :=
  let q := (cut2eqWrapStrip p).1
  if h : q ∈ cut2eqFundVerts mTris then
    some ((cut2eqFundVerts mTris).equivFin ⟨q, h⟩)
  else
    none


noncomputable def cut2eqCyc2m {L_m : ℕ}
    (z_m_sd : Fin (L_m + 1) → ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List (Fin (cut2eqNumVerts mTris)) :=
  ((List.finRange L_m).flatMap (fun s : Fin L_m =>
    (List.finRange 8).map (fun r : Fin 8 =>
      (-(1 / 8 : ℝ),
       (1 - (r.val : ℝ) / 8) * z_m_sd s.castSucc +
         ((r.val : ℝ) / 8) * z_m_sd s.succ)))).filterMap
    (cut2eqVertOpt mTris)


noncomputable def cut2eqCyc2p {L_p : ℕ}
    (zp_sh : Fin (L_p + 1) → ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List (Fin (cut2eqNumVerts mTris)) :=
  ((List.finRange L_p).flatMap (fun j : Fin L_p =>
    (List.finRange 8).map (fun r : Fin 8 =>
      ((1 / 8 : ℝ),
       (1 - (r.val : ℝ) / 8) * zp_sh j.castSucc +
         ((r.val : ℝ) / 8) * zp_sh j.succ)))).filterMap
    (cut2eqVertOpt mTris)


open Classical in
noncomputable def cut2eqTriOfMem
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) :
    CombTri (cut2eqNumVerts mTris) :=
  let eV := (cut2eqFundVerts mTris).equivFin
  (eV ⟨(cut2eqWrapStrip T.1).1,
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩,
   eV ⟨(cut2eqWrapStrip T.2.1).1,
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩,
   eV ⟨(cut2eqWrapStrip T.2.2).1,
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)⟩)


noncomputable def cut2eqTris2
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List (CombTri (cut2eqNumVerts mTris)) :=
  mTris.attach.map (fun ⟨T, hT⟩ => cut2eqTriOfMem mTris T hT)


noncomputable def cut2eqSh1
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (τ : CombTri (cut2eqNumVerts mTris)) : ℤ :=
  match mTris.attach.find? (fun x => decide (cut2eqTriOfMem mTris x.1 x.2 = τ)) with
  | some ⟨T, _⟩ => (cut2eqWrapStrip T.2.1).2 - (cut2eqWrapStrip T.1).2
  | none => 0


noncomputable def cut2eqSh2
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (τ : CombTri (cut2eqNumVerts mTris)) : ℤ :=
  match mTris.attach.find? (fun x => decide (cut2eqTriOfMem mTris x.1 x.2 = τ)) with
  | some ⟨T, _⟩ => (cut2eqWrapStrip T.2.2).2 - (cut2eqWrapStrip T.1).2
  | none => 0


noncomputable def cut2eqIotaSurf {N₁ : ℕ}
    (zm0 zp0_sh : ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) :
    (Fin (cut2eqNumVerts mTris) → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) where
  toFun w := ∑ u : Fin (cut2eqNumVerts mTris),
    w u • Ψ (cut2eqLiftHalf zm0 zp0_sh (cut2eqPFund mTris u))
  map_add' w₁ w₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def IsCut2EQLiftedStripBase {N₁ : ℕ}
    (zm0 zp0_sh : ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) : Prop :=
  let N₂ := cut2eqNumVerts mTris
  let tris₂ := cut2eqTris2 mTris
  let pFund := cut2eqPFund mTris
  let sh₁ := cut2eqSh1 mTris
  let sh₂ := cut2eqSh2 mTris
  let S_fund := cut2eaFundSet zm0 zp0_sh
  let S_half := cut2eaHalfFundSet zm0 zp0_sh
  (∀ p : ℝ × ℝ,
    -(1 / 2 : ℝ) < (cut2eqWrapStrip p).1.2 ∧
    (cut2eqWrapStrip p).1.2 ≤ 1 / 2 ∧
    cut2eAddZ1 (cut2eqWrapStrip p).1 (cut2eqWrapStrip p).2 = p ∧
    cut2eqLiftHalf zm0 zp0_sh (cut2eqWrapStrip p).1 = cut2eqLiftHalf zm0 zp0_sh p ∧
    (∀ m : ℤ, (cut2eqWrapStrip (cut2eAddZ1 p m)).1 = (cut2eqWrapStrip p).1)) ∧
  (∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
    cut2eqLiftHalf zm0 zp0_sh q ∈ S_half) ∧
  (∀ p ∈ S_half, cut2eqLiftHalf zm0 zp0_sh p = p) ∧
  (∀ p ∈ S_fund, Ψ (cut2eqLiftHalf zm0 zp0_sh p) = Ψ p) ∧
  0 < N₂ ∧
  tris₂ ≠ [] ∧
  (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
  (tris₂.map dTriFinset).Nodup ∧
  Function.Injective pFund ∧
  (∀ u : Fin N₂,
    -(1 / 8 : ℝ) ≤ (pFund u).1 ∧ (pFund u).1 ≤ 1 / 8 ∧
    -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2) ∧
  (∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ,
    cut2eAddZ1 (pFund u₁) m₁ = cut2eAddZ1 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂) ∧
  (∀ u : Fin N₂, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, (cut2eqWrapStrip q).1 = pFund u) ∧
  (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
    let τ := cut2eqTriOfMem mTris T hT
    pFund τ.1 = (cut2eqWrapStrip T.1).1 ∧
    pFund τ.2.1 = (cut2eqWrapStrip T.2.1).1 ∧
    pFund τ.2.2 = (cut2eqWrapStrip T.2.2).1) ∧
  (∀ r s : Fin mTris.length,
    cut2eqTriOfMem mTris (mTris[r.val]'r.isLt) (List.getElem_mem r.isLt) =
      cut2eqTriOfMem mTris (mTris[s.val]'s.isLt) (List.getElem_mem s.isLt) → r = s) ∧
  (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) (k : ℤ),
    let τ := cut2eqTriOfMem mTris T hT
    let m₀ := (cut2eqWrapStrip T.1).2
    cut2eLiftTri2D pFund sh₁ sh₂ τ k = cut2eqShiftTri T (k - m₀)) ∧
  (∀ τ ∈ tris₂,
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    |(T.2.1 - T.1).1| < 1 / 8 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.1).1| < 1 / 8 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.2.1).1| < 1 / 8 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ q : ℝ × ℝ, -(1 / 8 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 8 →
    ∃ τ ∈ tris₂, ∃ k : ℤ, q ∈ triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ k))


def IsCut2EQQ8BdryAndPeriodicSpec {L_m L_p : ℕ}
    (z_m_sd : Fin (L_m + 1) → ℝ)
    (zp_sh : Fin (L_p + 1) → ℝ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let N₂ := cut2eqNumVerts mTris
  let tris₂ := cut2eqTris2 mTris
  let pFund := cut2eqPFund mTris
  let sh₁ := cut2eqSh1 mTris
  let sh₂ := cut2eqSh2 mTris
  let cyc₂_m := cut2eqCyc2m z_m_sd mTris
  let cyc₂_p := cut2eqCyc2p zp_sh mTris
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  3 ≤ cyc₂_m.length ∧
  3 ≤ cyc₂_p.length ∧
  cyc₂_m.Nodup ∧
  cyc₂_p.Nodup ∧
  (∀ u ∈ cyc₂_m, u ∉ cyc₂_p) ∧
  (∀ u ∈ cyc₂_m, ∃ (s : Fin L_m) (r : Fin 8),
    let y := (1 - (r.val : ℝ) / 8) * z_m_sd s.castSucc + ((r.val : ℝ) / 8) * z_m_sd s.succ
    pFund u = (cut2eqWrapStrip (-(1 / 8 : ℝ), y)).1) ∧
  (∀ u ∈ cyc₂_p, ∃ (j : Fin L_p) (r : Fin 8),
    let y := (1 - (r.val : ℝ) / 8) * zp_sh j.castSucc + ((r.val : ℝ) / 8) * zp_sh j.succ
    pFund u = (cut2eqWrapStrip ((1 / 8 : ℝ), y)).1) ∧
  (∀ u : Fin N₂, (pFund u).1 = -(1 / 8 : ℝ) ↔ u ∈ cyc₂_m) ∧
  (∀ u : Fin N₂, (pFund u).1 = (1 / 8 : ℝ) ↔ u ∈ cyc₂_p) ∧
  (∃ H : List (Fin N₂ × Fin N₂),
    (combDirEdges tris₂).Perm (bdryDir ++ H ++ H.map Prod.swap)) ∧
  (∀ τ₁ ∈ tris₂, ∀ k₁ : ℤ, ∀ τ₂ ∈ tris₂, ∀ k₂ : ℤ,
    let T₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁
    let T₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂
    ((τ₁, k₁) ≠ (τ₂, k₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂))

noncomputable def cut2epzChCan {N₁ N₂ : ℕ} (tris_ann : List (CombTri N₁))
    (tris₂ : List (CombTri N₂)) (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
    (a b : Fin N₁) : List (Fin N₂) :=
  letI := Classical.propDecidable
  let F₂_std := tris₂.map dTriFinset
  if h : ∃ ch : List (Fin N₂),
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})
  then Classical.choose h
  else []


noncomputable def cut2epzEmitTet {n : ℕ} (C_ann : Finset (Fin n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
    (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)) :=
  letI := Classical.propDecidable
  let inC : List (Fin C_ann.card) :=
    (List.finRange C_ann.card).filter (fun i =>
      decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC : List {w : Fin n // w ∉ C_ann} :=
    (List.finRange n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
  match inC, outC with
  | [], [_, _, _, _] =>
      match fc1tpzMapVOpt C_ann N₂ ι_surf t.1, fc1tpzMapVOpt C_ann N₂ ι_surf t.2.1,
            fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.2 with
      | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
      | _, _, _, _ => []
  | [_], [_, _, _] =>
      match fc1tpzMapVOpt C_ann N₂ ι_surf t.1, fc1tpzMapVOpt C_ann N₂ ι_surf t.2.1,
            fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.2 with
      | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
      | _, _, _, _ => []
  | [a, b], [x_a, x_b] =>
      let va := (C_ann.equivFin.symm a).1
      let vb := (C_ann.equivFin.symm b).1
      let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
      let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      (List.finRange (ch.length - 1)).map (fun k =>
        let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
        let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
        (fc1tpzEmbOut C_ann N₂ w₀, fc1tpzEmbOut C_ann N₂ w₁,
         fc1tpzVMap C_ann N₂ u₀, fc1tpzVMap C_ann N₂ u₁))
  | [i₀, i₁, i₂], [w] =>
      match tris_ann.find? (fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) with
      | some σ =>
          let v₀ := (C_ann.equivFin.symm σ.1).1
          let v₁ := (C_ann.equivFin.symm σ.2.1).1
          let v₂ := (C_ann.equivFin.symm σ.2.2).1
          let posOri := zhTetHasOrientedFace t v₀ v₁ v₂
          (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
            if posOri then
              (fc1tpzEmbOut C_ann N₂ w, fc1tpzVMap C_ann N₂ τ.1,
               fc1tpzVMap C_ann N₂ τ.2.1, fc1tpzVMap C_ann N₂ τ.2.2)
            else
              (fc1tpzEmbOut C_ann N₂ w, fc1tpzVMap C_ann N₂ τ.1,
               fc1tpzVMap C_ann N₂ τ.2.2, fc1tpzVMap C_ann N₂ τ.2.1))
      | none => []
  | _, _ => []


noncomputable def cut2epzMan (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : ZHCombMan3 where
  n := fc1tpzNOut C_ann + N₂
  tets := K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)


noncomputable def cut2epzH {n : ℕ} (C_ann : Finset (Fin n)) (h_1 : Fin n → ℝ)
    (c₁ : ℝ) (N₂ : ℕ) : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
  Fin.addCases
    (fun j => h_1 ((fc1tpzOutFinset C_ann).equivFin.symm j).1)
    (fun _ => c₁)


def IsCut2EPZCarrierSpec (K₁ : ZHCombMan3) (X₀_1 C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : Prop :=
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let F_ann := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  let F'₂ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  Set.InjOn π K'.carrier ∧
  π '' K'.carrier = K₁.carrier ∧
  π '' (surf2Carrier K'.n F'₂) = surf2Carrier K₁.n F_ann ∧
  (∀ t' ∈ K'.tets, ∃ t₁ ∈ K₁.tets,
    t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ ∧
    ((zhTetFinset t' ∩ C'₂).Nonempty ↔ (zhTetFinset t₁ ∩ C_ann).Nonempty) ∧
    zhTetFinset t' \ C'₂ =
      (zhTetFinset t₁ \ C_ann).attach.image
        (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
    π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁))


def IsCut2EPZBaseComplexSpec (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
    (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)) : Prop :=
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  K'.tets ≠ [] ∧
  (K'.tets.map zhTetFinset).Nodup ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
  (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t') ∧
  (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
    (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
    (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
  (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
    ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) ∧
  (∀ f' : Finset (Fin K'.n),
    K'.isBdryFace f' ↔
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
        f' = {emb_out ⟨w, hw⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)})) ∧
  π '' K'.bdryCarrier = K₁.bdryCarrier ∧
  (∀ x : {w : Fin K₁.n // w ∉ C_ann},
    (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ emb_out x ∈ f') ↔
      (∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ x.1 ∈ f₁)) ∧
  (∀ u : Fin N₂,
    (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ vMap u ∈ f') ↔
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p))

noncomputable def annSqFlarePos (M Mp u : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) * u) (min (2 * u) (u + Mp - M))


noncomputable def annSqFlareCoord (M Mp t : ℝ) : ℝ :=
  annSqFlarePos M Mp (max 0 t) - annSqFlarePos M Mp (max 0 (-t))


noncomputable def annSqTubeProj (p : ℝ × ℝ) (r₀ : ℝ) (x : R3) : R3 :=
  let M := max (|x 1 - p.1|) (|x 2 - p.2|)
  BraidClosure.mkR3 (x 0)
    (p.1 + annSqFlareCoord M r₀ (x 1 - p.1))
    (p.2 + annSqFlareCoord M r₀ (x 2 - p.2))


noncomputable def annShellPt (p : ℝ × ℝ) (r₀ : ℝ) (u : R3) (t : ℝ) : R3 :=
  BraidClosure.mkR3 (u 0)
    (p.1 + annSqFlareCoord r₀ (r₀ + t) (u 1 - p.1))
    (p.2 + annSqFlareCoord r₀ (r₀ + t) (u 2 - p.2))


def sqTubeHalfShellDom (c : ℝ) (p : ℝ × ℝ) (r₀ ε σ : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c ∧
    0 ≤ σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) ∧
    σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) ≤ ε}

open Classical in
noncomputable def cut2epmBdryVerts (K' : ZHCombMan3) : Finset (Fin K'.n) :=
  Finset.univ.filter (fun v => ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f)


open Classical in
noncomputable def cut2epmBdryCrossEdges (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    List (Fin K'.n × Fin K'.n) :=
  ((List.finRange K'.n).filter (fun b =>
    decide (b ∉ C'₂ ∧ b ∈ cut2epmBdryVerts K'))).flatMap (fun b =>
      ((List.finRange K'.n).filter (fun u =>
        decide (u ∈ C'₂ ∧ ∃ t ∈ K'.tets, u ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun u => (u, b)))


open Classical in
noncomputable def cut2epmIntCrossEdges (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    List (Fin K'.n × Fin K'.n) :=
  ((List.finRange K'.n).filter (fun b =>
    decide (b ∉ C'₂ ∧ b ∉ cut2epmBdryVerts K'))).flatMap (fun b =>
      ((List.finRange K'.n).filter (fun u =>
        decide (u ∈ C'₂ ∧ ∃ t ∈ K'.tets, u ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun u => (u, b)))


noncomputable def cut2epmCrossEdges (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    List (Fin K'.n × Fin K'.n) :=
  cut2epmBdryCrossEdges K' C'₂ ++ cut2epmIntCrossEdges K' C'₂


noncomputable def cut2epmCrossFn (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Fin (cut2epmCrossEdges K' C'₂).length → Fin K'.n × Fin K'.n :=
  fun j => (cut2epmCrossEdges K' C'₂)[j.val]'j.isLt


noncomputable def cut2epmLamFn (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) :
    Fin (cut2epmCrossEdges K' C'₂).length → ℝ :=
  fun j => δ / |h' (cut2epmCrossFn K' C'₂ j).2 - c₁|


noncomputable abbrev cut2epmBisMan (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) : ZHCombMan3 :=
  fc1tIterMan K' (cut2epmCrossEdges K' C'₂).length (cut2epmCrossFn K' C'₂)


noncomputable def cut2epmPiTot (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) :
    (Fin (cut2epmBisMan K' C'₂).n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) where
  toFun w i :=
    w (fc1tCast0 i) +
    ∑ j : Fin (cut2epmCrossEdges K' C'₂).length,
      w (fc1tMidVert K'.n j) *
        (if i = (cut2epmCrossFn K' C'₂ j).1 then 1 - cut2epmLamFn K' C'₂ h' c₁ δ j
         else if i = (cut2epmCrossFn K' C'₂ j).2 then cut2epmLamFn K' C'₂ h' c₁ δ j
         else 0)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]


noncomputable def cut2epmC2Bis (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Finset (Fin (cut2epmBisMan K' C'₂).n) :=
  C'₂.image fc1tCast0


noncomputable def cut2epmVOff (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Finset (Fin (cut2epmBisMan K' C'₂).n) :=
  (Finset.univ \ C'₂).image fc1tCast0


noncomputable def cut2epmVLid (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Finset (Fin (cut2epmBisMan K' C'₂).n) :=
  fc1tSliceVerts K'.n (cut2epmCrossEdges K' C'₂).length


open Classical in
noncomputable def cut2epmExtTetsRaw (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    List (Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n ×
          Fin (cut2epmBisMan K' C'₂).n × Fin (cut2epmBisMan K' C'₂).n) :=
  (cut2epmBisMan K' C'₂).tets.filter (fun τ =>
    decide (Disjoint (zhTetFinset τ) (cut2epmC2Bis K' C'₂)))


open Classical in
noncomputable def cut2epmExtVerts (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Finset (Fin (cut2epmBisMan K' C'₂).n) :=
  Finset.univ.filter (fun q => ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ)


abbrev Cut2epmExtSub (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) : Type :=
  {q : Fin (cut2epmBisMan K' C'₂).n // ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ}


noncomputable def cut2epmRExt (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    Cut2epmExtSub K' C'₂ ≃ Fin (cut2epmExtVerts K' C'₂).card :=
  (Equiv.subtypeEquivRight (fun q => by
    simp only [cut2epmExtVerts, Finset.mem_filter, Finset.mem_univ, true_and])).trans
    (cut2epmExtVerts K' C'₂).equivFin


noncomputable def cut2epmCutMan3 (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) : ZHCombMan3 where
  n := (cut2epmExtVerts K' C'₂).card
  tets :=
    let r := cut2epmRExt K' C'₂
    (cut2epmExtTetsRaw K' C'₂).attach.map fun ⟨τ, hτ⟩ =>
      (r ⟨τ.1, τ, hτ, by simp [zhTetFinset]⟩,
       r ⟨τ.2.1, τ, hτ, by simp [zhTetFinset]⟩,
       r ⟨τ.2.2.1, τ, hτ, by simp [zhTetFinset]⟩,
       r ⟨τ.2.2.2, τ, hτ, by simp [zhTetFinset]⟩)


open Classical in
noncomputable def cut2epmEmbedM (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) :
    (Fin (cut2epmCutMan3 K' C'₂).n → ℝ) →ₗ[ℝ] (Fin (cut2epmBisMan K' C'₂).n → ℝ) where
  toFun w q :=
    if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
      w (cut2epmRExt K' C'₂ ⟨q, h⟩)
    else 0
  map_add' x y := by
    ext q
    change (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
        (x + y) (cut2epmRExt K' C'₂ ⟨q, h⟩) else 0) =
      (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
        x (cut2epmRExt K' C'₂ ⟨q, h⟩) else 0) +
      (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
        y (cut2epmRExt K' C'₂ ⟨q, h⟩) else 0)
    split_ifs with h
    · rfl
    · simp
  map_smul' c x := by
    ext q
    change (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
        (c • x) (cut2epmRExt K' C'₂ ⟨q, h⟩) else 0) =
      c * (if h : ∃ τ ∈ cut2epmExtTetsRaw K' C'₂, q ∈ zhTetFinset τ then
        x (cut2epmRExt K' C'₂ ⟨q, h⟩) else 0)
    split_ifs with h
    · rfl
    · simp


noncomputable def cut2epmIotaK2' (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) :
    (Fin (cut2epmCutMan3 K' C'₂).n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) :=
  (cut2epmPiTot K' C'₂ h' c₁ δ).comp (cut2epmEmbedM K' C'₂)


noncomputable def cut2epmIota2Ext {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) :
    (Fin (cut2epmCutMan3 K' C'₂).n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ) :=
  ι_K'.comp (cut2epmIotaK2' K' C'₂ h' c₁ δ)


noncomputable def cut2epmHExt (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) : Fin (cut2epmCutMan3 K' C'₂).n → ℝ :=
  fun j => ∑ i : Fin K'.n, cut2epmIotaK2' K' C'₂ h' c₁ δ (Pi.single j 1) i * h' i


noncomputable def cut2epmPsiExt (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) (ψ' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ)) :
    (Fin (cut2epmCutMan3 K' C'₂).n → ℝ) → AddCircle (1 : ℝ) :=
  fun w => ψ' (cut2epmIotaK2' K' C'₂ h' c₁ δ w)


def cut2epmSMid2 (M₂ : ZHCombMan3) (v_r2₂ : Fin 4 → Fin M₂.n) : Set (Fin M₂.n → ℝ) :=
  ⋃ i : Fin 4, zhSimplexCarrier M₂.n ((Finset.univ.erase i).image v_r2₂)


def cut2epmTMer (M₂ : ZHCombMan3) (S_mid₂ : Set (Fin M₂.n → ℝ)) : Set (Fin M₂.n → ℝ) :=
  {w : Fin M₂.n → ℝ | ∃ F : Finset (Fin M₂.n),
    M₂.isBdryFace F ∧ ¬ (zhSimplexCarrier M₂.n F ⊆ S_mid₂) ∧ w ∈ zhSimplexCarrier M₂.n F}


def cut2epmTetLinkOri {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (m : Fin n) :
    Fin n × Fin n × Fin n :=
  if m = t.1 then (t.2.1, t.2.2.1, t.2.2.2)
  else if m = t.2.1 then (t.1, t.2.2.2, t.2.2.1)
  else if m = t.2.2.1 then (t.1, t.2.1, t.2.2.2)
  else (t.1, t.2.2.1, t.2.1)


def IsCut2EPMSurf2OpenOrientPatch (N : ℕ) (ori : List (Fin N × Fin N × Fin N)) : Prop :=
  let T := ori.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
  T ≠ [] ∧
  T.Nodup ∧
  (∀ f ∈ T, f.card = 3) ∧
  (∀ q₁ ∈ ori, ∀ q₂ ∈ ori, q₁ ≠ q₂ →
    ∀ u v : Fin N, ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)) ∧
  (∀ e ∈ surf2Edges N T,
    (T.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (T.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ surf2Verts N T,
    let lkEdges := (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges N T, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges N T, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  IsSimpleGraphConn (surf2Verts N T) T ∧
  (surf2BdryEdges N T).Nonempty


def IsCut2EPMBisectSpec (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n))
    (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) : Prop :=
  let m_len := (cut2epmCrossEdges K' C'₂).length
  let e_fn := cut2epmCrossFn K' C'₂
  let K_bis := cut2epmBisMan K' C'₂
  let π_tot := cut2epmPiTot K' C'₂ h' c₁ δ
  let C'₂_bis := cut2epmC2Bis K' C'₂
  let V_off := cut2epmVOff K' C'₂
  let V_lid := cut2epmVLid K' C'₂
  let T_ext_raw := cut2epmExtTetsRaw K' C'₂
  let subTets := fun t => fc1tIterTets m_len [t] e_fn
  IsFC1CombMan3 K_bis ∧
  (∃ σ_tot : (Fin K'.n → ℝ) → (Fin K_bis.n → ℝ),
    Continuous σ_tot ∧
    Set.MapsTo π_tot K_bis.carrier K'.carrier ∧
    Set.MapsTo σ_tot K'.carrier K_bis.carrier ∧
    (∀ w ∈ K_bis.carrier, σ_tot (π_tot w) = w) ∧
    (∀ z : Fin K'.n → ℝ, π_tot (σ_tot z) = z)) ∧
  (∀ w ∈ K_bis.carrier, π_tot w ∈ K'.bdryCarrier ↔ w ∈ K_bis.bdryCarrier) ∧
  K_bis.tets = K'.tets.flatMap subTets ∧
  (∀ t ∈ K'.tets,
    (⋃ τ ∈ (subTets t).toFinset, π_tot '' zhSimplexCarrier K_bis.n (zhTetFinset τ)) =
      zhSimplexCarrier K'.n (zhTetFinset t)) ∧
  (∀ t ∈ K'.tets, Disjoint (zhTetFinset t) C'₂ →
    subTets t = [fc1iMapTet4 fc1tCast0 t]) ∧
  Disjoint C'₂_bis V_off ∧ Disjoint C'₂_bis V_lid ∧ Disjoint V_off V_lid ∧
  C'₂_bis ∪ V_off ∪ V_lid = Finset.univ ∧
  cut2epmExtVerts K' C'₂ = V_off ∪ V_lid ∧
  (∀ τ ∈ K_bis.tets, ¬ ((zhTetFinset τ ∩ C'₂_bis).Nonempty ∧ (zhTetFinset τ ∩ V_off).Nonempty)) ∧
  (∀ τ ∈ K_bis.tets,
    (∃ b ∈ cut2epmBdryVerts K' \ C'₂, fc1tCast0 b ∈ zhTetFinset τ) →
    Disjoint (zhTetFinset τ) C'₂_bis ∧
    ∀ j : Fin m_len, fc1tMidVert K'.n j ∈ zhTetFinset τ →
      (e_fn j).2 ∈ cut2epmBdryVerts K' \ C'₂) ∧
  (∀ j : Fin m_len,
    let u := (e_fn j).1
    let b := (e_fn j).2
    let mv := fc1tMidVert K'.n j
    u ∈ C'₂ ∧ b ∉ C'₂ ∧
    (∑ i : Fin K'.n, π_tot (Pi.single mv 1) i * h' i) =
      (if c₁ < h' b then c₁ + δ else c₁ - δ) ∧
    ((∃ F, K_bis.isBdryFace F ∧ mv ∈ F) ↔ b ∈ cut2epmBdryVerts K') ∧
    (let lkCol := (K_bis.tets.filter (fun τ =>
        decide (mv ∈ zhTetFinset τ ∧ (zhTetFinset τ ∩ C'₂_bis).Nonempty))).map
          (fun τ => zhTetFinset τ \ {mv})
     let lkExt := (T_ext_raw.filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {mv})
     lkCol ≠ [] ∧ lkExt ≠ [] ∧
     IsSimpleGraphConn (surf2Verts K_bis.n lkCol) lkCol ∧
     IsSimpleGraphConn (surf2Verts K_bis.n lkExt) lkExt)) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
    (∀ τ ∈ subTets t, Disjoint (zhTetFinset τ) C'₂_bis →
      ∃ b_int ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K',
        fc1tCast0 b_int ∈ zhTetFinset τ) ∧
    (∀ τ ∈ subTets t, (zhTetFinset τ ∩ V_lid).Nonempty →
      ∃ F_lid : Finset (Fin K_bis.n),
        F_lid.card = 3 ∧ F_lid ⊆ V_lid ∧ zhTetFinset τ ∩ V_lid ⊆ F_lid ∧
        (K_bis.tets.filter (fun σ =>
          decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
        (T_ext_raw.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length = 1) ∧
    (∀ τ ∈ subTets t, ∀ w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ),
      ((zhTetFinset τ ∩ C'₂_bis).Nonempty →
        |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| ≤ δ ∧
        (|(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| = δ ↔
          w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ ∩ V_lid))) ∧
      (Disjoint (zhTetFinset τ) C'₂_bis →
        δ ≤ |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| ∧
        (|(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| = δ ↔
          w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ ∩ V_lid))))) ∧
  (∀ F_lid : Finset (Fin K_bis.n), F_lid.card = 3 → F_lid ⊆ V_lid →
    (∃ τ ∈ K_bis.tets, F_lid ⊆ zhTetFinset τ) →
    ¬ K_bis.isBdryFace F_lid ∧
    (K_bis.tets.filter (fun σ =>
      decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
    (T_ext_raw.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length = 1)

def mfsFrustSector (r'_3 r_mid : ℝ) (i : Fin 4) : Set R3 :=
  {u : R3 | (1 - r_mid) / 4 ≤ mheTetFaceCoord i u ∧
    mheTetFaceCoord i u ≤ (1 - r'_3) / 4 ∧
    ∀ m : Fin 4, mheTetFaceCoord i u ≤ mheTetFaceCoord m u}


noncomputable def mfsGaugeFunc (r'_3 r_mid : ℝ) (i : Fin 4) (α : Fin 5) (u : R3) : ℝ :=
  let li := mheTetFaceCoord i u
  let lic := (2 - r'_3 - r_mid) / 8
  let o := mfgOther3 i
  if α = 0 then 8 * (li - lic) / (r_mid - r'_3)
  else if α = 1 then 8 * (lic - li) / (r_mid - r'_3)
  else if α = 2 then 1 - 6 * (mheTetFaceCoord o.1 u - li) / (r'_3 + r_mid)
  else if α = 3 then 1 - 6 * (mheTetFaceCoord o.2.1 u - li) / (r'_3 + r_mid)
  else 1 - 6 * (mheTetFaceCoord o.2.2 u - li) / (r'_3 + r_mid)


noncomputable def mfsSectorGauge (r'_3 r_mid : ℝ) (i : Fin 4) (u : R3) : ℝ :=
  max (max (mfsGaugeFunc r'_3 r_mid i 0 u) (mfsGaugeFunc r'_3 r_mid i 1 u))
    (max (mfsGaugeFunc r'_3 r_mid i 2 u)
      (max (mfsGaugeFunc r'_3 r_mid i 3 u) (mfsGaugeFunc r'_3 r_mid i 4 u)))


def mfsBotFinset (N_keep : ℕ) (i : Fin 4) : Finset (Fin (N_keep + 12)) :=
  let o := mfgOther3 i
  {mfgVr3Vert N_keep o.1, mfgVr3Vert N_keep o.2.1, mfgVr3Vert N_keep o.2.2}


def mfsTopFinset {N_keep : ℕ} (τ : Fin N_keep × Fin N_keep × Fin N_keep) :
    Finset (Fin (N_keep + 12)) :=
  {Fin.castAdd 12 τ.1, Fin.castAdd 12 τ.2.1, Fin.castAdd 12 τ.2.2}


def mfsLatPairFinsets (N_keep : ℕ)
    (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)) (lo hi : Fin 4) :
    List (Finset (Fin (N_keep + 12))) :=
  let ch := ridgeCh lo hi
  if h2 : 2 ≤ ch.length then
    let segs := (List.finRange (ch.length - 1)).map (fun (s : Fin (ch.length - 1)) =>
      have hs0 : s.val < ch.length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
      have hs1 : s.val + 1 < ch.length := Nat.add_lt_of_lt_sub s.isLt
      ({mfgVr3Vert N_keep lo,
        Fin.castAdd 12 (ch[s.val]'hs0),
        Fin.castAdd 12 (ch[s.val + 1]'hs1)} : Finset (Fin (N_keep + 12))))
    let cap : Finset (Fin (N_keep + 12)) :=
      {mfgVr3Vert N_keep lo,
       Fin.castAdd 12 (ch[ch.length - 1]'(by omega)),
       mfgVr3Vert N_keep hi}
    segs ++ [cap]
  else []


def mfsSectorBdryFinsets (N_keep : ℕ)
    (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
    (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)) (i : Fin 4) :
    List (Finset (Fin (N_keep + 12))) :=
  [mfsBotFinset N_keep i] ++
  (trisD i).map mfsTopFinset ++
  (mfgRidgePairs i).flatMap (fun p => mfsLatPairFinsets N_keep ridgeCh p.1 p.2)


def mfsTrapSet (r'_3 r_mid : ℝ) (lo hi : Fin 4) : Set R3 :=
  let i₁ := mfgMinOther lo hi
  let i₂ := mfgMaxOther lo hi
  {q : R3 | mheTetFaceCoord i₂ q = mheTetFaceCoord i₁ q ∧
    (1 - r_mid) / 4 ≤ mheTetFaceCoord i₁ q ∧
    mheTetFaceCoord i₁ q ≤ (1 - r'_3) / 4 ∧
    mheTetFaceCoord i₁ q ≤ mheTetFaceCoord lo q ∧
    mheTetFaceCoord i₁ q ≤ mheTetFaceCoord hi q}


noncomputable def mfsTrapX (r_mid : ℝ) (lo hi : Fin 4) (q : R3) : ℝ :=
  mheTetFaceCoord (mfgMinOther lo hi) q - (1 - r_mid) / 4


noncomputable def mfsTrapY (lo hi : Fin 4) (q : R3) : ℝ :=
  mheTetFaceCoord hi q - mheTetFaceCoord (mfgMinOther lo hi) q

noncomputable def cut2sbwDualHalfSeg (S : PBTCCombSurf2) (u v y : Fin S.n) : Set (Fin S.n → ℝ) :=
  segment ℝ (simpBarycenter S.n {u, v}) (simpBarycenter S.n {u, v, y})


def Cut2SBWInterpAndRimListSpec : Prop :=
  (∀ (N_dim n : ℕ) (pts : List (Fin N_dim → ℝ)),
    1 ≤ n →
    ∀ hn : pts.length = n + 1,
      cut2sbInterpChain pts 0 = pts[0]'(by omega) ∧
      cut2sbInterpChain pts 1 = pts[n]'(by omega) ∧
      (∀ (j : Fin n) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        cut2sbInterpChain pts (((j.val : ℝ) + β) / (n : ℝ)) =
          (1 - β) • (pts[j.val]'(by have := j.isLt; omega)) +
            β • (pts[j.val + 1]'(by have := j.isLt; omega))) ∧
      Continuous (cut2sbInterpChain pts) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖cut2sbInterpChain pts u‖ ≤ C) ∧
      cut2sbInterpChain pts '' Set.Icc (0 : ℝ) 1 =
        ⋃ j : Fin n,
          segment ℝ (pts[j.val]'(by have := j.isLt; omega))
                    (pts[j.val + 1]'(by have := j.isLt; omega))) ∧
  (∀ {n : ℕ} (u_hat v_hat : Fin n)
     (tChain : List (Fin n × Fin n × Fin n × Fin n))
     (wChain : List (Fin n))
     (hw1 : 1 ≤ wChain.length)
     (htLen : tChain.length = wChain.length + 1),
    let m := wChain.length
    let rim := cut2epEdgeRimSimps u_hat v_hat tChain wChain
    (∃ hLen : rim.length = 2 * m + 1,
      (∀ a : ℕ, ∀ ha : a ≤ m,
        rim[2 * a]'(by dsimp only [m] at ha hLen; omega) =
          zhTetFinset (tChain[a]'(by dsimp only [m] at ha; omega))) ∧
      (∀ a : ℕ, ∀ ha : a < m,
        rim[2 * a + 1]'(by dsimp only [m] at ha hLen; omega) =
          ({u_hat, v_hat, wChain[a]'ha} : Finset (Fin n)))) ∧
    cut2epEdgeRimSimps v_hat u_hat tChain.reverse wChain.reverse = rim.reverse ∧
    cut2epEdgeRimSimps u_hat v_hat tChain.reverse wChain.reverse = rim.reverse ∧
    (rim.reverse.take (m + 1)).reverse = rim.drop m ∧
    rim.reverse.drop m = (rim.take (m + 1)).reverse) ∧
  (∀ {α : Type} [DecidableEq α] (d : ℕ) (Ls : Fin d → List α),
    1 ≤ d →
    (∀ k : Fin d, 2 ≤ (Ls k).length) →
    (∀ (k : Fin d) (hkL : 0 < (Ls k).length)
       (hk1 : 0 < (Ls ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩).length),
      (Ls k)[(Ls k).length - 1]'(Nat.sub_lt hkL Nat.zero_lt_one) =
        (Ls ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)[0]'hk1) →
    let C := (List.finRange d).flatMap (fun k => (Ls k).dropLast)
    ∀ s : Finset α,
      (∃ r : Fin C.length,
        s = ({C[r.val]'r.isLt,
              C[(r.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Finset α)) ↔
      (∃ (k : Fin d) (j : ℕ) (hj : j + 1 < (Ls k).length),
        s = ({(Ls k)[j]'(Nat.lt_of_succ_lt hj), (Ls k)[j + 1]'hj} : Finset α)))


def Cut2SBWHalfChainHyp (M : ZHCombMan3) (c₁ : ℝ) (h_ext : Fin M.n → ℝ)
    (V_S : Finset (Fin M.n)) (u_hat v_hat y_prev y_next : Fin M.n) (b : Bool)
    (tChain : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (wChain : List (Fin M.n)) : Prop :=
  u_hat ∈ V_S ∧ v_hat ∈ V_S ∧ y_prev ∈ V_S ∧ y_next ∈ V_S ∧
  u_hat ≠ v_hat ∧ u_hat ≠ y_prev ∧ u_hat ≠ y_next ∧
  v_hat ≠ y_prev ∧ v_hat ≠ y_next ∧ y_prev ≠ y_next ∧
  1 ≤ wChain.length ∧
  tChain.length = wChain.length + 1 ∧
  wChain.Nodup ∧
  (∀ w ∈ wChain, w ∉ V_S) ∧
  (∀ t ∈ tChain, t ∈ M.tets ∧
    (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
     else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁)) ∧
  (∀ h0 : 0 < wChain.length, ∀ ht0 : 0 < tChain.length,
    zhTetFinset (tChain[0]'ht0) = {u_hat, v_hat, y_prev, wChain[0]'h0}) ∧
  (∀ a : ℕ, ∀ ha : a + 1 < wChain.length, ∀ hta : a + 1 < tChain.length,
    zhTetFinset (tChain[a + 1]'hta) =
      {u_hat, v_hat, wChain[a]'(Nat.lt_of_succ_lt ha), wChain[a + 1]'ha}) ∧
  (∀ hL : 0 < wChain.length, ∀ htL : wChain.length < tChain.length,
    zhTetFinset (tChain[wChain.length]'htL) =
      {u_hat, v_hat, y_next, wChain[wChain.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)})

