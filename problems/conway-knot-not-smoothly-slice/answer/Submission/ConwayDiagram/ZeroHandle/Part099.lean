import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part094
import Submission.ConwayDiagram.ZeroHandle.Part098

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1t_periodic_dual_cup_slab_charts : CombDisk2SquareParamProp →
    ∀ (n_amb : ℕ) (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n)
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ),
      let X₁ := fc1tDualBicollarSet K' ι_K' vMap
      let T_minus_img := fc1tDualLidSet K' ι_K' σ'_side vMap false
      let T_plus_img := fc1tDualLidSet K' ι_K' σ'_side vMap true
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ →
      ∃ (g₁_slab : (Fin n_amb → ℝ) → Torus3)
        (g₁_slab_inv : Torus3 → (Fin n_amb → ℝ)),
        ContinuousOn g₁_slab X₁ ∧
        ContinuousOn g₁_slab_inv P₁ ∧
        Set.MapsTo g₁_slab X₁ P₁ ∧
        Set.MapsTo g₁_slab_inv P₁ X₁ ∧
        (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) ∧
        (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) ∧
        g₁_slab '' T_minus_img =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} ∧
        g₁_slab '' T_plus_img =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} ∧
        IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) ∧
        IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) :=
by
  classical
  intro hDiskParam n_amb K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
    X₁ T_minus_img T_plus_img P₁ B_slab_neg B_slab_pos hTwoSided hPerGeom

  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hR3_eta : ∀ x : R3, fc1cMkSlabPt (x 0) (x 1, x 2) = x := by
    intro x; ext i; fin_cases i <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hAddZ2_zero : ∀ p : ℝ × ℝ, fc1tAddZ2 p (0, 0) = p := by
    intro p; ext <;> simp [fc1tAddZ2]
  have hAddZ2_add : ∀ (p : ℝ × ℝ) (m₁ m₂ : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p m₁) m₂ = fc1tAddZ2 p (m₁.1 + m₂.1, m₁.2 + m₂.2) := by
    intro p m₁ m₂; ext <;> simp [fc1tAddZ2] <;> ring
  have hAddZ2_sub_cancel : ∀ (p : ℝ × ℝ) (m : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p m) (-m.1, -m.2) = p := by
    intro p m; rw [hAddZ2_add]; simp [hAddZ2_zero]
  have hAddZ2_neg_cancel : ∀ (p : ℝ × ℝ) (m : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p (-m.1, -m.2)) m = p := by
    intro p m; rw [hAddZ2_add]; simp [hAddZ2_zero]

  
  have hOriSurf : IsClosedOriSurf2 N₂ tris₂ := hPerGeom.1
  have hNodupTris : (tris₂.map dTriFinset).Nodup := hPerGeom.2.1
  obtain ⟨usOf, shOf, hStarSys⟩ :=
    fc1c_periodic_dual_star_fans_and_gauge tris₂ pFund sh₁ sh₂ hPerGeom
  have hLiftInj := hStarSys.1
  have hFanProps := hStarSys.2.1
  have hStarCoverAll := hStarSys.2.2.1
  have hStarCoverBox := hStarSys.2.2.2.1
  have hStarInter := hStarSys.2.2.2.2
  let QOf : Fin N₂ → List (ℝ × ℝ) := fun u =>
    List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
  let DOf : Fin N₂ → Set (ℝ × ℝ) := fun u => fc1cDualStarSet (pFund u) (QOf u)

  obtain ⟨hFlagUniq, hEdgeChains, hLidDisks⟩ :=
    fc1c_link_chains_and_lid_comb_disk K' ι_K' σ'_side N₂ tris₂ vMap
      hTwoSided hOriSurf hNodupTris

  have hTriEq : ∀ {α β γ : Type} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ},
      (a₁, b₁, c₁) = (a₂, b₂, c₂) → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    rintro _ _ _ _ _ _ _ _ _ h
    exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩

  have hMemUsDirEdge : ∀ (u v : Fin N₂), v ∈ usOf u → (u, v) ∈ combDirEdges tris₂ := by
    intro u v hv
    obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp hv
    have hQlen : (QOf u).length = (usOf u).length := (hFanProps u).2.2.2.1
    have hnext : (idx + 1) % (usOf u).length < (QOf u).length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) hQlen.symm
    obtain ⟨_, _, _, τ, hτ, _, hcyc, _⟩ :=
      (hFanProps u).2.2.2.2.2.1 ⟨idx, hidx⟩ (Nat.lt_of_lt_of_eq hidx hQlen.symm) hnext
    unfold combDirEdges
    rw [List.mem_flatMap]
    refine ⟨τ, hτ, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc ⊢
    rcases hcyc with h1 | h2 | h3
    · obtain ⟨hu, hv', _⟩ := hTriEq h1
      exact Or.inl (Prod.ext hu (hv_eq.symm.trans hv'))
    · obtain ⟨hu, hv', _⟩ := hTriEq h2
      exact Or.inr (Or.inl (Prod.ext hu (hv_eq.symm.trans hv')))
    · obtain ⟨hu, hv', _⟩ := hTriEq h3
      exact Or.inr (Or.inr (Prod.ext hu (hv_eq.symm.trans hv')))

  let tChainOf : Fin N₂ → Fin N₂ → Bool →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    fun u v b =>
      if h : (u, v) ∈ combDirEdges tris₂ then
        Classical.choose ((hEdgeChains u v h b).1)
      else []
  let wChainOf : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n) :=
    fun u v b =>
      if h : (u, v) ∈ combDirEdges tris₂ then
        Classical.choose (Classical.choose_spec ((hEdgeChains u v h b).1))
      else []
  have hChainSpec : ∀ (u v : Fin N₂), (u, v) ∈ combDirEdges tris₂ → ∀ b : Bool,
      IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf u v b) (wChainOf u v b) := by
    intro u v h b
    simp only [tChainOf, wChainOf, h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec ((hEdgeChains u v h b).1))

  have hChainRev : ∀ (u v : Fin N₂), (u, v) ∈ combDirEdges tris₂ → ∀ b : Bool,
      tChainOf v u b = (tChainOf u v b).reverse ∧
      wChainOf v u b = (wChainOf u v b).reverse := by
    intro u v huv b
    have hvu : (v, u) ∈ combDirEdges tris₂ := hOriSurf.2.2.2.2.2.1 (u, v) huv
    have hrev := (hEdgeChains u v huv b).2.2 _ _ (hChainSpec u v huv b)
    exact (hEdgeChains v u hvu b).2.1 _ _ _ _ (hChainSpec v u hvu b) hrev

  have hCupAll :=
    fc1c_star_coned_lid_and_wall_cup_bijection hDiskParam K' ι_K' σ'_side N₂ tris₂ vMap
      pFund sh₁ sh₂ usOf shOf tChainOf wChainOf hTwoSided hPerGeom hStarSys hFlagUniq
      (fun u b =>
        ⟨fun v hv => hChainSpec u v (hMemUsDirEdge u v hv) b,
         hLidDisks u b (usOf u) (hFanProps u).1 (hFanProps u).2.1 (hFanProps u).2.2.1
           (hFanProps u).2.2.2.2.1 (fun v => tChainOf u v b) (fun v => wChainOf u v b)
           (fun v hv => hChainSpec u v (hMemUsDirEdge u v hv) b)⟩)
  let Ψ_cup : Fin N₂ → Bool → R3 → (Fin K'.n → ℝ) :=
    fun u b => Classical.choose (hCupAll u b)
  let cupTets : Fin N₂ → Bool → List Tet3 :=
    fun u b => Classical.choose (Classical.choose_spec (hCupAll u b))
  have hCup : ∀ (u : Fin N₂) (b : Bool),
      IsFC1CCupWitness K' σ'_side N₂ tris₂ vMap pFund (usOf u) (QOf u)
        (fun v => tChainOf u v b) (fun v => wChainOf u v b) u b (Ψ_cup u b) (cupTets u b) :=
    fun u b => Classical.choose_spec (Classical.choose_spec (hCupAll u b))

  
  have hAltFlatGet : ∀ {α : Type} (L : List (α × α)),
      ((L.flatMap (fun p => [p.1, p.2])).length = 2 * L.length) ∧
      (∀ r : ℕ, ∀ hr : r < L.length,
        ∀ h0 : 2 * r < (L.flatMap (fun p => [p.1, p.2])).length,
        ∀ h1 : 2 * r + 1 < (L.flatMap (fun p => [p.1, p.2])).length,
          (L.flatMap (fun p => [p.1, p.2]))[2 * r]'h0 = (L[r]'hr).1 ∧
          (L.flatMap (fun p => [p.1, p.2]))[2 * r + 1]'h1 = (L[r]'hr).2) := by
    intro α L
    induction L with
    | nil => exact ⟨by simp, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | cons hd tl ih =>
      obtain ⟨hlen, hget⟩ := ih
      refine ⟨by simp [List.flatMap_cons, hlen]; omega, fun r hr h0 h1 => ?_⟩
      cases r with
      | zero => simp [List.flatMap_cons]
      | succ r' =>
        have hr' : r' < tl.length := Nat.lt_of_succ_lt_succ hr
        have hpair := hget r' hr' (by omega) (by omega)
        have heq0 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 2]'(by
            simpa [Nat.mul_add] using h0) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r']'(by omega) := rfl
        have heq1 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[(2 * r' + 1) + 2]'(by
            have : (2 * r' + 1) + 2 = 2 * (r' + 1) + 1 := by omega
            simpa [this] using h1) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 1]'(by omega) := rfl
        exact ⟨by have hidx : 2 * (r' + 1) = 2 * r' + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq0.trans hpair.1,
               by have hidx : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq1.trans hpair.2⟩

  have hRimSimpsRev : ∀ (v_u v_v : Fin K'.n)
      (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChain : List (Fin K'.n)),
      wChain.length + 1 = tChain.length →
      (fc1cEdgeRimSimps v_u v_v tChain wChain).length = 2 * wChain.length + 1 ∧
      fc1cEdgeRimSimps v_v v_u tChain.reverse wChain.reverse =
        (fc1cEdgeRimSimps v_u v_v tChain wChain).reverse := by
    have haux : ∀ (u₀ v₀ : Fin K'.n)
        (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n)),
        wC.length + 1 = tC.length →
        let R := fc1cEdgeRimSimps u₀ v₀ tC wC
        R.length = 2 * wC.length + 1 ∧
        (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
          R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
        (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
          R[2 * r + 1]'h2r1 = ({u₀, v₀, wC[r]'hr} : Finset (Fin K'.n))) := by
      intro u₀ v₀ tC wC htw
      let pairs : List (Finset (Fin K'.n) × Finset (Fin K'.n)) :=
        (List.finRange wC.length).map (fun r =>
          (zhTetFinset (tC.getD r.val (u₀, u₀, u₀, u₀)),
           ({u₀, v₀, wC[r.val]'r.isLt} : Finset (Fin K'.n))))
      have hpairs_len : pairs.length = wC.length := by simp [pairs]
      have hflat_eq :
          (List.finRange wC.length).flatMap (fun r =>
            let t_r := tC.getD r.val (u₀, u₀, u₀, u₀)
            [zhTetFinset t_r, ({u₀, v₀, wC[r.val]'r.isLt} : Finset (Fin K'.n))]) =
          pairs.flatMap (fun p => [p.1, p.2]) := by
        simp [pairs, List.flatMap_map]
      have hlast : tC.getLast? = some (tC[wC.length]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      obtain ⟨hflen, hfget⟩ := hAltFlatGet pairs
      have hR_eq : fc1cEdgeRimSimps u₀ v₀ tC wC =
          pairs.flatMap (fun p => [p.1, p.2]) ++ [zhTetFinset (tC[wC.length]'(by omega))] := by
        unfold fc1cEdgeRimSimps
        rw [hflat_eq, hlast]
      refine ⟨?_, ?_, ?_⟩
      · rw [hR_eq, List.length_append, hflen, hpairs_len]; simp
      · intro r hr h2r
        simp only [hR_eq]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : r < wC.length + 1)) with hlt | rfl
        · rw [List.getElem_append_left (by omega)]
          rw [(hfget r (by omega) (by omega) (by omega)).1]
          have hp_eq : pairs[r]'(by omega) =
              (zhTetFinset (tC.getD r (u₀, u₀, u₀, u₀)),
               ({u₀, v₀, wC[r]'hlt} : Finset (Fin K'.n))) := by
            simp [pairs]
          rw [hp_eq]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        · rw [List.getElem_append_right (by omega)]
          simp [hflen, hpairs_len]
      · intro r hr h2r1
        simp only [hR_eq]
        rw [List.getElem_append_left (by omega)]
        rw [(hfget r (by omega) (by omega) (by omega)).2]
        simp [pairs]
    intro v_u v_v tChain wChain hlen
    have h1 := haux v_u v_v tChain wChain hlen
    have hlen_rev : wChain.reverse.length + 1 = tChain.reverse.length := by simp [hlen]
    have h2 := haux v_v v_u tChain.reverse wChain.reverse hlen_rev
    refine ⟨h1.1, List.ext_getElem (by simp [h1.1, h2.1]) (fun k hk1 hk2 => ?_)⟩
    rw [List.getElem_reverse]
    have hm_eq : wChain.reverse.length = wChain.length := List.length_reverse
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · have hr_t : r < tChain.reverse.length := by simp [← hlen]; omega
      rw [h2.2.1 r hr_t hk1]
      have hidx : (fc1cEdgeRimSimps v_u v_v tChain wChain).length - 1 - 2 * r =
          2 * (wChain.length - r) := by omega
      simp only [hidx]
      rw [h1.2.1 (wChain.length - r) (by omega) (by omega), List.getElem_reverse]
      congr 2; omega
    · have hr_w : r < wChain.reverse.length := by omega
      rw [h2.2.2 r hr_w hk1]
      have hidx : (fc1cEdgeRimSimps v_u v_v tChain wChain).length - 1 - (2 * r + 1) =
          2 * (wChain.length - 1 - r) + 1 := by omega
      simp only [hidx]
      rw [h1.2.2 (wChain.length - 1 - r) (by omega) (by omega), List.getElem_reverse]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

  
  have hUniqueTriOfDirEdge : ∀ (τ₁ τ₂ : CombTri N₂) (a c : Fin N₂),
      τ₁ ∈ tris₂ → τ₂ ∈ tris₂ →
      (a, c) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
      (a, c) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
      τ₁ = τ₂ := by
    have hgen : ∀ (L : List (CombTri N₂)) (τ₁ τ₂ : CombTri N₂) (a c : Fin N₂),
        (combDirEdges L).Nodup →
        τ₁ ∈ L → τ₂ ∈ L →
        (a, c) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        (a, c) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
        τ₁ = τ₂ := by
      intro L
      induction L with
      | nil => intro _ _ _ _ _ h1; cases h1
      | cons hd tl ih =>
        intro τ₁ τ₂ a c hnd h1 h2 he1 he2
        simp only [combDirEdges, List.flatMap_cons] at hnd
        have hdisj := (List.nodup_append.mp hnd).2.2
        have hnd_tl := (List.nodup_append.mp hnd).2.1
        rcases List.mem_cons.mp h1 with rfl | h1_tl
        · rcases List.mem_cons.mp h2 with rfl | h2_tl
          · rfl
          · exfalso
            exact hdisj (a, c) he1 (a, c) (List.mem_flatMap.mpr ⟨τ₂, h2_tl, he2⟩) rfl
        · rcases List.mem_cons.mp h2 with rfl | h2_tl
          · exfalso
            exact hdisj (a, c) he2 (a, c) (List.mem_flatMap.mpr ⟨τ₁, h1_tl, he1⟩) rfl
          · exact ih τ₁ τ₂ a c hnd_tl h1_tl h2_tl he1 he2
    intro τ₁ τ₂ a c h1 h2 he1 he2
    exact hgen tris₂ τ₁ τ₂ a c hOriSurf.2.2.2.2.1 h1 h2 he1 he2

  have hLiftTriMatch : ∀ (τ : CombTri N₂) (m : ℤ × ℤ) (a b c : Fin N₂)
      (pa pb pc : ℝ × ℝ) (ma mb mc : ℤ × ℤ),
      a ≠ b → b ≠ c → c ≠ a →
      pa = fc1tAddZ2 (pFund a) ma →
      pb = fc1tAddZ2 (pFund b) mb →
      pc = fc1tAddZ2 (pFund c) mc →
      (a, b, c) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) = {pa, pb, pc} →
      ((a = τ.1 ∧ b = τ.2.1 ∧ c = τ.2.2 ∧
          pa = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).1 ∧
          pb = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.1 ∧
          pc = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.2) ∨
       (a = τ.2.1 ∧ b = τ.2.2 ∧ c = τ.1 ∧
          pa = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.1 ∧
          pb = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.2 ∧
          pc = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).1) ∨
       (a = τ.2.2 ∧ b = τ.1 ∧ c = τ.2.1 ∧
          pa = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.2 ∧
          pb = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).1 ∧
          pc = (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.1)) := by
    intro τ m a b c pa pb pc ma mb mc hab hbc hca hpa hpb hpc hcyc hverts
    let T := fc1tLiftTri2D pFund sh₁ sh₂ τ m
    have hT1_mem : T.1 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inl rfl
    have hT2_mem : T.2.1 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inr (Or.inl rfl)
    have hT3_mem : T.2.2 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inr (Or.inr rfl)
    have hpin : ∀ (x : Fin N₂) (mx : ℤ × ℤ) (pt : ℝ × ℝ),
        pt = fc1tAddZ2 (pFund x) mx →
        pt ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) →
        (x = a → pt = pa) ∧ (x = b → pt = pb) ∧ (x = c → pt = pc) := by
      intro x mx pt hpt hmem
      refine ⟨fun hxa => ?_, fun hxb => ?_, fun hxc => ?_⟩
      · rcases hmem with rfl | rfl | rfl
        · rfl
        · exfalso; exact hab (hxa.symm.trans (hLiftInj x b mx mb (hpt.symm.trans hpb)).1)
        · exfalso; exact hca.symm (hxa.symm.trans (hLiftInj x c mx mc (hpt.symm.trans hpc)).1)
      · rcases hmem with rfl | rfl | rfl
        · exfalso; exact hab ((hLiftInj x a mx ma (hpt.symm.trans hpa)).1.symm.trans hxb)
        · rfl
        · exfalso; exact hbc (hxb.symm.trans (hLiftInj x c mx mc (hpt.symm.trans hpc)).1)
      · rcases hmem with rfl | rfl | rfl
        · exfalso; exact hca (hxc.symm.trans (hLiftInj x a mx ma (hpt.symm.trans hpa)).1)
        · exfalso; exact hbc ((hLiftInj x b mx mb (hpt.symm.trans hpb)).1.symm.trans hxc)
        · rfl
    have hp1 := hpin τ.1 m T.1 rfl hT1_mem
    have hp2 := hpin τ.2.1 ((sh₁ τ).1 + m.1, (sh₁ τ).2 + m.2) T.2.1 rfl hT2_mem
    have hp3 := hpin τ.2.2 ((sh₂ τ).1 + m.1, (sh₂ τ).2 + m.2) T.2.2 rfl hT3_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
    rcases hcyc with h1 | h2 | h3
    · obtain ⟨ha, hb, hc⟩ := hTriEq h1
      exact Or.inl ⟨ha, hb, hc, (hp1.1 ha.symm).symm, (hp2.2.1 hb.symm).symm, (hp3.2.2 hc.symm).symm⟩
    · obtain ⟨ha, hb, hc⟩ := hTriEq h2
      exact Or.inr (Or.inl ⟨ha, hb, hc, (hp2.1 ha.symm).symm, (hp3.2.1 hb.symm).symm, (hp1.2.2 hc.symm).symm⟩)
    · obtain ⟨ha, hb, hc⟩ := hTriEq h3
      exact Or.inr (Or.inr ⟨ha, hb, hc, (hp3.1 ha.symm).symm, (hp1.2.1 hb.symm).symm, (hp2.2.2 hc.symm).symm⟩)

  have hNextCornerShift : ∀ (u₁ u₂ : Fin N₂) (i : Fin (usOf u₁).length) (j : Fin (usOf u₂).length),
      (usOf u₁)[i.val]'i.isLt = u₂ →
      (usOf u₂)[j.val]'j.isLt = u₁ →
      shOf u₂ j = (-(shOf u₁ i).1, -(shOf u₁ i).2) →
      let next₁ := (i.val + 1) % (usOf u₁).length
      let prev₂ := (j.val + (usOf u₂).length - 1) % (usOf u₂).length
      have hn₁ : next₁ < (usOf u₁).length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hp₂ : prev₂ < (usOf u₂).length := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
      have hQ₁ : next₁ < (QOf u₁).length := Nat.lt_of_lt_of_eq hn₁ (hFanProps u₁).2.2.2.1.symm
      have hQ₂ : prev₂ < (QOf u₂).length := Nat.lt_of_lt_of_eq hp₂ (hFanProps u₂).2.2.2.1.symm
      (usOf u₁)[next₁]'hn₁ = (usOf u₂)[prev₂]'hp₂ ∧
      (QOf u₂)[prev₂]'hQ₂ =
        fc1tAddZ2 ((QOf u₁)[next₁]'hQ₁) (-(shOf u₁ i).1, -(shOf u₁ i).2) := by
    intro u₁ u₂ i j hi_eq hj_eq hsh_inv next₁ prev₂ hn₁ hp₂ hQ₁ hQ₂
    have hk₁ : 3 ≤ (usOf u₁).length := (hFanProps u₁).1
    have hk₂ : 3 ≤ (usOf u₂).length := (hFanProps u₂).1
    have hnd₁ : (usOf u₁).Nodup := (hFanProps u₁).2.1
    have hnd₂ : (usOf u₂).Nodup := (hFanProps u₂).2.1
    have hnot₁ : u₁ ∉ usOf u₁ := (hFanProps u₁).2.2.1
    have hnot₂ : u₂ ∉ usOf u₂ := (hFanProps u₂).2.2.1
    have hQlen₁ : (QOf u₁).length = (usOf u₁).length := (hFanProps u₁).2.2.2.1
    have hQlen₂ : (QOf u₂).length = (usOf u₂).length := (hFanProps u₂).2.2.2.1
    have hprev_succ : (prev₂ + 1) % (usOf u₂).length = j.val := by
      dsimp [prev₂]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : j.val + (usOf u₂).length - 1 + 1 = j.val + (usOf u₂).length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    obtain ⟨_, _, _, τ₁, hτ₁, m₁, hcyc₁, hverts₁⟩ :=
      (hFanProps u₁).2.2.2.2.2.1 i (Nat.lt_of_lt_of_eq i.isLt hQlen₁.symm) hQ₁
    obtain ⟨_, _, _, τ₂, hτ₂, m₂, hcyc₂, hverts₂⟩ :=
      (hFanProps u₂).2.2.2.2.2.1 ⟨prev₂, hp₂⟩ hQ₂
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) hQlen₂.symm)
    let y₁ := (usOf u₁)[next₁]'hn₁
    let y₂ := (usOf u₂)[prev₂]'hp₂
    have hu2_prev_succ : (usOf u₂)[(prev₂ + 1) % (usOf u₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) = u₁ := by
      simpa [hprev_succ] using hj_eq
    have hcyc₁' : (u₁, u₂, y₁) ∈ [(τ₁.1, τ₁.2.1, τ₁.2.2), (τ₁.2.1, τ₁.2.2, τ₁.1), (τ₁.2.2, τ₁.1, τ₁.2.1)] := by
      rw [← hi_eq]; exact hcyc₁
    have hcyc₂' : (u₂, y₂, u₁) ∈ [(τ₂.1, τ₂.2.1, τ₂.2.2), (τ₂.2.1, τ₂.2.2, τ₂.1), (τ₂.2.2, τ₂.1, τ₂.2.1)] := by
      rw [← hu2_prev_succ]; exact hcyc₂
    have hedge₁ : (u₁, u₂) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₁' ⊢
      rcases hcyc₁' with h | h | h
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inl rfl
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inr (Or.inl rfl)
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inr (Or.inr rfl)
    have hedge₂ : (u₁, u₂) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₂' ⊢
      rcases hcyc₂' with h | h | h
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inr (Or.inr rfl)
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inl rfl
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inr (Or.inl rfl)
    have hτ_eq : τ₁ = τ₂ := hUniqueTriOfDirEdge τ₁ τ₂ u₁ u₂ hτ₁ hτ₂ hedge₁ hedge₂
    subst hτ_eq
    have hτ_dist := hOriSurf.2.2.2.1 τ₁ hτ₁
    have hy_eq : y₁ = y₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₁' hcyc₂'
      rcases hcyc₁' with h1 | h1 | h1 <;> rcases hcyc₂' with h2 | h2 | h2
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.2.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.1
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.1
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.1.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.2
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.1.symm
    have hNotEqMem : ∀ {α : Type} {a b : α} {L : List α}, a ∉ L → b ∈ L → a ≠ b :=
      fun hna hb h => hna (h ▸ hb)
    have hu1_ne_u2 : u₁ ≠ u₂ := hNotEqMem hnot₁ (hi_eq ▸ List.getElem_mem _)
    have hu1_ne_y1 : u₁ ≠ y₁ := hNotEqMem hnot₁ (List.getElem_mem _)
    have hu2_ne_y1 : u₂ ≠ y₁ := by
      intro h
      have hidx_eq : i.val = next₁ :=
        (List.Nodup.getElem_inj_iff hnd₁).mp (hi_eq.trans h)
      dsimp [next₁] at hidx_eq
      by_cases hlast : i.val + 1 = (usOf u₁).length
      · rw [hlast, Nat.mod_self] at hidx_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
    have hB1_eq : (QOf u₁)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen₁.symm) =
        fc1tAddZ2 (pFund u₂) (shOf u₁ i) := by
      simp [QOf, hi_eq]
    have hC1_eq : (QOf u₁)[next₁]'hQ₁ = fc1tAddZ2 (pFund y₁) (shOf u₁ ⟨next₁, hn₁⟩) := by
      simp [QOf, y₁]
    have hB2_eq : (QOf u₂)[prev₂]'hQ₂ = fc1tAddZ2 (pFund y₁) (shOf u₂ ⟨prev₂, hp₂⟩) := by
      simp [QOf, ← hy_eq, y₂]
    have hC2_eq : (QOf u₂)[(prev₂ + 1) % (usOf u₂).length]'
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) hQlen₂.symm) =
        fc1tAddZ2 (pFund u₁) (-(shOf u₁ i).1, -(shOf u₁ i).2) := by
      have hget : (QOf u₂)[(prev₂ + 1) % (usOf u₂).length]'
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) hQlen₂.symm) =
          (QOf u₂)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen₂.symm) := by
        congr 1
      rw [hget]
      simp [QOf, hj_eq, hsh_inv]
    have hm1 := hLiftTriMatch τ₁ m₁ u₁ u₂ y₁
      (pFund u₁) ((QOf u₁)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen₁.symm)) ((QOf u₁)[next₁]'hQ₁)
      (0, 0) (shOf u₁ i) (shOf u₁ ⟨next₁, hn₁⟩)
      hu1_ne_u2 hu2_ne_y1 hu1_ne_y1.symm (hAddZ2_zero _).symm hB1_eq hC1_eq hcyc₁' hverts₁
    have hm2 := hLiftTriMatch τ₁ m₂ u₂ y₁ u₁
      (pFund u₂) ((QOf u₂)[prev₂]'hQ₂)
      ((QOf u₂)[(prev₂ + 1) % (usOf u₂).length]'
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) hQlen₂.symm))
      (0, 0) (shOf u₂ ⟨prev₂, hp₂⟩) (-(shOf u₁ i).1, -(shOf u₁ i).2)
      hu2_ne_y1 hu1_ne_y1.symm hu1_ne_u2 (hAddZ2_zero _).symm hB2_eq hC2_eq
      (hy_eq ▸ hcyc₂') hverts₂
    have hShiftRel : ∀ (τ : CombTri N₂) (μ₁ μ₂ δ : ℤ × ℤ),
        μ₂ = (μ₁.1 + δ.1, μ₁.2 + δ.2) →
        let T₁ := fc1tLiftTri2D pFund sh₁ sh₂ τ μ₁
        let T₂ := fc1tLiftTri2D pFund sh₁ sh₂ τ μ₂
        T₂.1 = fc1tAddZ2 T₁.1 δ ∧ T₂.2.1 = fc1tAddZ2 T₁.2.1 δ ∧ T₂.2.2 = fc1tAddZ2 T₁.2.2 δ := by
      rintro τ μ₁ μ₂ δ rfl
      refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp [fc1tLiftTri2D]; ext <;> simp [fc1tAddZ2] <;> ring)
    refine ⟨hy_eq, ?_⟩
    rcases hm1 with ⟨_, hu2, _, _, hpB1, hpC1⟩ | ⟨_, hu2, _, _, hpB1, hpC1⟩ |
        ⟨_, hu2, _, _, hpB1, hpC1⟩
    · rcases hm2 with ⟨hbad, _⟩ | ⟨_, _, _, hpA2, hpB2, _⟩ | ⟨hbad, _⟩
      · exact absurd (hbad.symm.trans hu2) hτ_dist.1
      · have hμ : m₂ = (m₁.1 - (shOf u₁ i).1, m₁.2 - (shOf u₁ i).2) := by
          have heq1 : fc1tAddZ2 (pFund τ₁.2.1) ((sh₁ τ₁).1 + m₁.1, (sh₁ τ₁).2 + m₁.2) =
              fc1tAddZ2 (pFund τ₁.2.1) (shOf u₁ i) :=
            hpB1.symm.trans (by rw [hB1_eq, hu2])
          have heq2 : fc1tAddZ2 (pFund τ₁.2.1) ((sh₁ τ₁).1 + m₂.1, (sh₁ τ₁).2 + m₂.2) =
              fc1tAddZ2 (pFund τ₁.2.1) (0, 0) :=
            hpA2.symm.trans (by rw [hu2, hAddZ2_zero])
          have hz1 := (hLiftInj _ _ _ _ heq1).2
          have hz2 := (hLiftInj _ _ _ _ heq2).2
          ext <;> [have := congrArg Prod.fst hz1; have := congrArg Prod.snd hz1] <;>
            [have := congrArg Prod.fst hz2; have := congrArg Prod.snd hz2] <;> omega
        rw [hpB2, hpC1]
        exact (hShiftRel τ₁ m₁ m₂ (-(shOf u₁ i).1, -(shOf u₁ i).2) hμ).2.2
      · exact absurd (hu2.symm.trans hbad) hτ_dist.2.1
    · rcases hm2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, _, hpA2, hpB2, _⟩
      · exact absurd (hu2.symm.trans hbad) hτ_dist.2.2
      · exact absurd (hbad.symm.trans hu2) hτ_dist.2.1
      · have hμ : m₂ = (m₁.1 - (shOf u₁ i).1, m₁.2 - (shOf u₁ i).2) := by
          have heq1 : fc1tAddZ2 (pFund τ₁.2.2) ((sh₂ τ₁).1 + m₁.1, (sh₂ τ₁).2 + m₁.2) =
              fc1tAddZ2 (pFund τ₁.2.2) (shOf u₁ i) :=
            hpB1.symm.trans (by rw [hB1_eq, hu2])
          have heq2 : fc1tAddZ2 (pFund τ₁.2.2) ((sh₂ τ₁).1 + m₂.1, (sh₂ τ₁).2 + m₂.2) =
              fc1tAddZ2 (pFund τ₁.2.2) (0, 0) :=
            hpA2.symm.trans (by rw [hu2, hAddZ2_zero])
          have hz1 := (hLiftInj _ _ _ _ heq1).2
          have hz2 := (hLiftInj _ _ _ _ heq2).2
          ext <;> [have := congrArg Prod.fst hz1; have := congrArg Prod.snd hz1] <;>
            [have := congrArg Prod.fst hz2; have := congrArg Prod.snd hz2] <;> omega
        rw [hpB2, hpC1]
        exact (hShiftRel τ₁ m₁ m₂ (-(shOf u₁ i).1, -(shOf u₁ i).2) hμ).1
    · rcases hm2 with ⟨_, _, _, hpA2, hpB2, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · have hμ : m₂ = (m₁.1 - (shOf u₁ i).1, m₁.2 - (shOf u₁ i).2) := by
          have heq1 : fc1tAddZ2 (pFund τ₁.1) m₁ =
              fc1tAddZ2 (pFund τ₁.1) (shOf u₁ i) :=
            hpB1.symm.trans (by rw [hB1_eq, hu2])
          have heq2 : fc1tAddZ2 (pFund τ₁.1) m₂ =
              fc1tAddZ2 (pFund τ₁.1) (0, 0) :=
            hpA2.symm.trans (by rw [hu2, hAddZ2_zero])
          have hz1 := (hLiftInj _ _ _ _ heq1).2
          have hz2 := (hLiftInj _ _ _ _ heq2).2
          ext <;> [have := congrArg Prod.fst hz1; have := congrArg Prod.snd hz1] <;>
            [have := congrArg Prod.fst hz2; have := congrArg Prod.snd hz2] <;> omega
        rw [hpB2, hpC1]
        exact (hShiftRel τ₁ m₁ m₂ (-(shOf u₁ i).1, -(shOf u₁ i).2) hμ).2.1
      · exact absurd (hu2.symm.trans hbad) hτ_dist.1
      · exact absurd (hbad.symm.trans hu2) hτ_dist.2.2

  
  have hWallArcSubStar : ∀ (u : Fin N₂) (i : Fin (QOf u).length),
      fc1cDualWallArc (pFund u) (QOf u) i ⊆ DOf u := by
    intro u i q hq
    have hk : 3 ≤ (QOf u).length := by rw [(hFanProps u).2.2.2.1]; exact (hFanProps u).1
    let prev := (i.val + (QOf u).length - 1) % (QOf u).length
    have hprev_lt : prev < (QOf u).length := Nat.mod_lt _ (by omega)
    have hprev_succ : (prev + 1) % (QOf u).length = i.val := by
      dsimp [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : i.val + (QOf u).length - 1 + 1 = i.val + (QOf u).length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rcases hq with hsegR | hsegL
    · let S_R := (pFund u,
        (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • ((QOf u)[prev]'hprev_lt) +
          (1 / 3 : ℝ) • ((QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))),
        (1 / 2 : ℝ) • pFund u +
          (1 / 2 : ℝ) • ((QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))))
      have hSR_mem : S_R ∈ fc1cDualSectors (pFund u) (QOf u) := by
        unfold fc1cDualSectors
        rw [List.mem_flatMap]
        exact ⟨⟨prev, hprev_lt⟩, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      have hB_eq : (QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega)) =
          (QOf u)[i.val]'i.isLt := by congr 1
      have hq_in : q ∈ triHull2D S_R := by
        have hsub : segment ℝ S_R.2.1 S_R.2.2 ⊆ triHull2D S_R :=
          (convex_convexHull ℝ ({S_R.1, S_R.2.1, S_R.2.2} : Set (ℝ × ℝ))).segment_subset
            (subset_convexHull ℝ ({S_R.1, S_R.2.1, S_R.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inl rfl)))
            (subset_convexHull ℝ ({S_R.1, S_R.2.1, S_R.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inr rfl)))
        apply hsub
        simpa [S_R, hB_eq] using hsegR
      exact Set.mem_biUnion hSR_mem hq_in
    · let S_L := (pFund u,
        (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • ((QOf u)[i.val]'i.isLt),
        (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • ((QOf u)[i.val]'i.isLt) +
          (1 / 3 : ℝ) • ((QOf u)[(i.val + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))))
      have hSL_mem : S_L ∈ fc1cDualSectors (pFund u) (QOf u) := by
        unfold fc1cDualSectors
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange _, List.mem_cons_self⟩
      have hq_in : q ∈ triHull2D S_L :=
        (convex_convexHull ℝ ({S_L.1, S_L.2.1, S_L.2.2} : Set (ℝ × ℝ))).segment_subset
          (subset_convexHull ℝ ({S_L.1, S_L.2.1, S_L.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inl rfl)))
          (subset_convexHull ℝ ({S_L.1, S_L.2.1, S_L.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inr rfl))) hsegL
      exact Set.mem_biUnion hSL_mem hq_in

  
  have hWallShiftCompat : ∀ (u₁ : Fin N₂) (i : Fin (usOf u₁).length) (b : Bool)
      (τ_ht : ℝ), τ_ht ∈ Set.Icc (0 : ℝ) 1 →
      ∀ q₀ ∈ fc1cDualWallArc (pFund u₁) (QOf u₁)
          ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hFanProps u₁).2.2.2.1.symm⟩,
        let u₂ := (usOf u₁)[i.val]'i.isLt
        let δ := shOf u₁ i
        let q'₀ := fc1tAddZ2 q₀ (-δ.1, -δ.2)
        q'₀ ∈ DOf u₂ ∧
        Ψ_cup u₁ b (fc1cMkSlabPt τ_ht q₀) = Ψ_cup u₂ b (fc1cMkSlabPt τ_ht q'₀) := by
    intro u₁ i b τ_ht hτ q₀ hq₀ u₂ δ q'₀
    obtain ⟨j, hj_eq, hsh_j⟩ := (hFanProps u₁).2.2.2.2.2.2.1 i
    have hj_eq' : (usOf u₂)[j.val]'j.isLt = u₁ := hj_eq
    have hsh_j' : shOf u₂ j = (-δ.1, -δ.2) := hsh_j
    have hsh_i : shOf u₁ i = (-(shOf u₂ j).1, -(shOf u₂ j).2) := by
      rw [hsh_j']; ext <;> simp [δ]
    have hQlen₁ : (QOf u₁).length = (usOf u₁).length := (hFanProps u₁).2.2.2.1
    have hQlen₂ : (QOf u₂).length = (usOf u₂).length := (hFanProps u₂).2.2.2.1
    obtain ⟨hyL_eq, hC1_shift⟩ := hNextCornerShift u₁ u₂ i j rfl hj_eq hsh_j
    obtain ⟨hyR_eq, hC2_shift⟩ := hNextCornerShift u₂ u₁ j i hj_eq rfl hsh_i
    let prev₁ := (i.val + (usOf u₁).length - 1) % (usOf u₁).length
    let next₁ := (i.val + 1) % (usOf u₁).length
    let prev₂ := (j.val + (usOf u₂).length - 1) % (usOf u₂).length
    let next₂ := (j.val + 1) % (usOf u₂).length
    have hA1_shift : (QOf u₂)[next₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hQlen₂.symm) =
        fc1tAddZ2 ((QOf u₁)[prev₁]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen₁.symm)) (-δ.1, -δ.2) := by
      have htmp : (QOf u₁)[prev₁]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen₁.symm) =
          fc1tAddZ2 ((QOf u₂)[next₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hQlen₂.symm)) δ := by
        have hc2 := hC2_shift
        rw [← hsh_i] at hc2
        exact hc2
      rw [htmp, hAddZ2_sub_cancel]
    have hB1_val : (QOf u₁)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen₁.symm) = fc1tAddZ2 (pFund u₂) δ := by
      simp [QOf, u₂, δ]
    have hB2_val : (QOf u₂)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen₂.symm) = fc1tAddZ2 (pFund u₁) (-δ.1, -δ.2) := by
      simp [QOf, hj_eq', hsh_j']
    let A₁ := (QOf u₁)[prev₁]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen₁.symm)
    let B₁ := (QOf u₁)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen₁.symm)
    let C₁ := (QOf u₁)[next₁]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen₁.symm)
    let A₂ := (QOf u₂)[prev₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hQlen₂.symm)
    let B₂ := (QOf u₂)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQlen₂.symm)
    let C₂ := (QOf u₂)[next₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hQlen₂.symm)
    let cR₁ := (1 / 3 : ℝ) • pFund u₁ + (1 / 3 : ℝ) • A₁ + (1 / 3 : ℝ) • B₁
    let mB₁ := (1 / 2 : ℝ) • pFund u₁ + (1 / 2 : ℝ) • B₁
    let cL₁ := (1 / 3 : ℝ) • pFund u₁ + (1 / 3 : ℝ) • B₁ + (1 / 3 : ℝ) • C₁
    let cR₂ := (1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • A₂ + (1 / 3 : ℝ) • B₂
    let mB₂ := (1 / 2 : ℝ) • pFund u₂ + (1 / 2 : ℝ) • B₂
    let cL₂ := (1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • B₂ + (1 / 3 : ℝ) • C₂
    have hmB_shift : fc1tAddZ2 mB₁ (-δ.1, -δ.2) = mB₂ := by
      dsimp only [mB₁, mB₂, B₁, B₂]
      rw [hB1_val, hB2_val]
      ext <;> simp [fc1tAddZ2] <;> ring
    have hcL_shift : fc1tAddZ2 cL₁ (-δ.1, -δ.2) = cR₂ := by
      have hA2_eq : A₂ = fc1tAddZ2 C₁ (-δ.1, -δ.2) := hC1_shift
      dsimp only [cL₁, cR₂]
      rw [hA2_eq]
      dsimp only [B₁, B₂]
      rw [hB1_val, hB2_val]
      ext <;> simp [fc1tAddZ2] <;> ring
    have hcR_shift : fc1tAddZ2 cR₁ (-δ.1, -δ.2) = cL₂ := by
      have hC2_eq : C₂ = fc1tAddZ2 A₁ (-δ.1, -δ.2) := hA1_shift
      dsimp only [cR₁, cL₂]
      rw [hC2_eq]
      dsimp only [B₁, B₂]
      rw [hB1_val, hB2_val]
      ext <;> simp [fc1tAddZ2] <;> ring
    have hLerp_shift : ∀ (P Q : ℝ × ℝ) (s : ℝ),
        fc1tAddZ2 ((1 - s) • P + s • Q) (-δ.1, -δ.2) =
          (1 - s) • fc1tAddZ2 P (-δ.1, -δ.2) + s • fc1tAddZ2 Q (-δ.1, -δ.2) := by
      intro P Q s; ext <;> simp [fc1tAddZ2] <;> ring

    
    have huv_dir : (u₁, u₂) ∈ combDirEdges tris₂ :=
      hMemUsDirEdge u₁ u₂ (List.getElem_mem _)
    obtain ⟨htRev, hwRev⟩ := hChainRev u₁ u₂ huv_dir b
    have htw_len : (wChainOf u₁ u₂ b).length + 1 = (tChainOf u₁ u₂ b).length :=
      (hChainSpec u₁ u₂ huv_dir b).2.2.1
    obtain ⟨hRimLen, hRimRevEq⟩ := hRimSimpsRev (vMap u₁) (vMap u₂)
      (tChainOf u₁ u₂ b) (wChainOf u₁ u₂ b) htw_len
    let fullRim₁ := fc1cEdgeRimSimps (vMap u₁) (vMap u₂) (tChainOf u₁ u₂ b) (wChainOf u₁ u₂ b)
    let fullRim₂ := fc1cEdgeRimSimps (vMap u₂) (vMap u₁) (tChainOf u₂ u₁ b) (wChainOf u₂ u₁ b)
    have hFullRev : fullRim₂ = fullRim₁.reverse := by
      dsimp [fullRim₁, fullRim₂]; rw [htRev, hwRev]; exact hRimRevEq
    let m_cnt := (wChainOf u₁ u₂ b).length
    have hm_cnt₂ : (wChainOf u₂ u₁ b).length = m_cnt := by
      rw [hwRev, List.length_reverse]
    have hRimR₂_eq_L₁ : (fullRim₂.take ((wChainOf u₂ u₁ b).length + 1)).reverse =
        fullRim₁.drop m_cnt := by
      rw [hm_cnt₂, hFullRev, List.take_reverse, List.reverse_reverse, hRimLen]
      congr 1; omega
    have hRimL₂_eq_R₁ : fullRim₂.drop (wChainOf u₂ u₁ b).length =
        (fullRim₁.take (m_cnt + 1)).reverse := by
      rw [hm_cnt₂, hFullRev, List.drop_reverse, hRimLen]
      congr 2; omega

    have hWall1 := (hCup u₁ b).2.2.2.2.2.2.2.2.2.1 i hQlen₁ τ_ht hτ
    have hWall2 := (hCup u₂ b).2.2.2.2.2.2.2.2.2.1 j hQlen₂ τ_ht hτ
    have he_pair : ({vMap u₁, vMap u₂} : Finset (Fin K'.n)) = {vMap u₂, vMap u₁} :=
      Finset.pair_comm _ _
    have hf_RL : ({vMap u₁, vMap u₂,
        vMap ((usOf u₁)[prev₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} : Finset (Fin K'.n)) =
        {vMap u₂, vMap u₁,
          vMap ((usOf u₂)[next₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} := by
      have hy : (usOf u₁)[prev₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          (usOf u₂)[next₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := hyR_eq.symm
      rw [hy]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hf_LR : ({vMap u₁, vMap u₂,
        vMap ((usOf u₁)[next₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} : Finset (Fin K'.n)) =
        {vMap u₂, vMap u₁,
          vMap ((usOf u₂)[prev₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} := by
      have hy : (usOf u₁)[next₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          (usOf u₂)[prev₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := hyL_eq
      rw [hy]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

    have hq₀' : q₀ ∈ segment ℝ cR₁ mB₁ ∪ segment ℝ mB₁ cL₁ := by
      have hp_eq : (i.val + (QOf u₁).length - 1) % (QOf u₁).length = prev₁ := by
        simp [prev₁, hQlen₁]
      have hn_eq : (i.val + 1) % (QOf u₁).length = next₁ := by
        simp [next₁, hQlen₁]
      unfold fc1cDualWallArc at hq₀
      simpa [cR₁, mB₁, cL₁, A₁, B₁, C₁, hp_eq, hn_eq] using hq₀

    rcases hq₀' with hsegR | hsegL
    · rw [segment_symm] at hsegR
      rw [segment_eq_image] at hsegR
      rcases hsegR with ⟨s, hs, rfl⟩
      have hq'_eq : q'₀ = (1 - s) • mB₂ + s • cL₂ := by
        dsimp [q'₀]; rw [hLerp_shift, hmB_shift, hcR_shift]
      have hq'_arc : q'₀ ∈ fc1cDualWallArc (pFund u₂) (QOf u₂)
          ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hQlen₂.symm⟩ := by
        right
        have hn2 : (j.val + 1) % (QOf u₂).length = next₂ := by simp [next₂, hQlen₂]
        change q'₀ ∈ segment ℝ mB₂
          ((1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • B₂ +
            (1 / 3 : ℝ) • ((QOf u₂)[(j.val + 1) % (QOf u₂).length]'(Nat.mod_lt _ (by rw [hQlen₂]; exact Nat.zero_lt_of_lt j.isLt))))
        have hC2_idx : (QOf u₂)[(j.val + 1) % (QOf u₂).length]'(Nat.mod_lt _ (by rw [hQlen₂]; exact Nat.zero_lt_of_lt j.isLt)) = C₂ := by
          congr 1
        rw [hC2_idx, hq'_eq, segment_eq_image]
        exact ⟨s, hs, rfl⟩
      refine ⟨hWallArcSubStar u₂ _ hq'_arc, ?_⟩
      rw [hq'_eq, (hWall1 s hs).1]
      have h2 := (hWall2 s hs).2
      have h2' : Ψ_cup u₂ b (fc1cMkSlabPt τ_ht ((1 - s) • mB₂ + s • cL₂)) =
          fc1cEvalWallHalf {vMap u₂, vMap u₁}
            {vMap u₂, vMap u₁, vMap ((usOf u₂)[next₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))}
            (fullRim₂.drop (wChainOf u₂ u₁ b).length) τ_ht s := by
        simpa [mB₂, cL₂, B₂, C₂, hj_eq', fullRim₂, next₂] using h2
      rw [h2', ← he_pair, ← hf_RL, hRimL₂_eq_R₁]
    · rw [segment_eq_image] at hsegL
      rcases hsegL with ⟨s, hs, rfl⟩
      have hq'_eq : q'₀ = (1 - s) • mB₂ + s • cR₂ := by
        dsimp [q'₀]; rw [hLerp_shift, hmB_shift, hcL_shift]
      have hq'_arc : q'₀ ∈ fc1cDualWallArc (pFund u₂) (QOf u₂)
          ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hQlen₂.symm⟩ := by
        left
        have hp2 : (j.val + (QOf u₂).length - 1) % (QOf u₂).length = prev₂ := by simp [prev₂, hQlen₂]
        have hA2_idx : (QOf u₂)[(j.val + (QOf u₂).length - 1) % (QOf u₂).length]'(Nat.mod_lt _ (by rw [hQlen₂]; exact Nat.zero_lt_of_lt j.isLt)) = A₂ := by
          congr 1
        change q'₀ ∈ segment ℝ
          ((1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • ((QOf u₂)[(j.val + (QOf u₂).length - 1) % (QOf u₂).length]'(Nat.mod_lt _ (by rw [hQlen₂]; exact Nat.zero_lt_of_lt j.isLt))) + (1 / 3 : ℝ) • B₂)
          mB₂
        rw [hA2_idx, segment_symm, hq'_eq, segment_eq_image]
        exact ⟨s, hs, rfl⟩
      refine ⟨hWallArcSubStar u₂ _ hq'_arc, ?_⟩
      rw [hq'_eq, (hWall1 s hs).2]
      have h2 := (hWall2 s hs).1
      have h2' : Ψ_cup u₂ b (fc1cMkSlabPt τ_ht ((1 - s) • mB₂ + s • cR₂)) =
          fc1cEvalWallHalf {vMap u₂, vMap u₁}
            {vMap u₂, vMap u₁, vMap ((usOf u₂)[prev₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))}
            ((fullRim₂.take ((wChainOf u₂ u₁ b).length + 1)).reverse) τ_ht s := by
        simpa [mB₂, cR₂, A₂, B₂, hj_eq', fullRim₂, prev₂] using h2
      rw [h2', ← he_pair, ← hf_LR, hRimR₂_eq_L₁]

  
  have hPairCompat : ∀ (b : Bool) (u₁ u₂ : Fin N₂) (m₁ m₂ : ℤ × ℤ)
      (τ_ht : ℝ), τ_ht ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (q : ℝ × ℝ),
        fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ DOf u₁ →
        fc1tAddZ2 q (-m₂.1, -m₂.2) ∈ DOf u₂ →
        Ψ_cup u₁ b (fc1cMkSlabPt τ_ht (fc1tAddZ2 q (-m₁.1, -m₁.2))) =
          Ψ_cup u₂ b (fc1cMkSlabPt τ_ht (fc1tAddZ2 q (-m₂.1, -m₂.2))) := by
    intro b u₁ u₂ m₁ m₂ τ_ht hτ q hq₁ hq₂
    by_cases heq : (u₁, m₁) = (u₂, m₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl
    · obtain ⟨i, hi_u2, hm2_eq, hq1_arc⟩ := (hStarInter u₁ u₂ m₁ m₂ heq).2 q hq₁ hq₂
      have hq1_arc' : fc1tAddZ2 q (-m₁.1, -m₁.2) ∈
          fc1cDualWallArc (pFund u₁) (QOf u₁)
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hFanProps u₁).2.2.2.1.symm⟩ := hq1_arc
      have hsh := (hWallShiftCompat u₁ i b τ_ht hτ _ hq1_arc').2
      subst hi_u2
      have hq2_eq : fc1tAddZ2 (fc1tAddZ2 q (-m₁.1, -m₁.2)) (-(shOf u₁ i).1, -(shOf u₁ i).2) =
          fc1tAddZ2 q (-m₂.1, -m₂.2) := by
        rw [hm2_eq, hAddZ2_add]
        ext <;> simp [fc1tAddZ2] <;> ring
      rwa [hq2_eq] at hsh

  let Ψ_per : Bool → R3 → (Fin K'.n → ℝ) := fun b u_std =>
    let q : ℝ × ℝ := (u_std 1, u_std 2)
    let u := Classical.choose (hStarCoverAll q)
    let m := Classical.choose (Classical.choose_spec (hStarCoverAll q))
    Ψ_cup u b (fc1cMkSlabPt (u_std 0) (fc1tAddZ2 q (-m.1, -m.2)))

  have hΨ_per_eq : ∀ (b : Bool) (u_std : R3) (u : Fin N₂) (m : ℤ × ℤ),
      u_std 0 ∈ Set.Icc (0 : ℝ) 1 →
      fc1tAddZ2 (u_std 1, u_std 2) (-m.1, -m.2) ∈ DOf u →
      Ψ_per b u_std =
        Ψ_cup u b (fc1cMkSlabPt (u_std 0) (fc1tAddZ2 (u_std 1, u_std 2) (-m.1, -m.2))) := by
    intro b u_std u m ht hq
    let q : ℝ × ℝ := (u_std 1, u_std 2)
    let u₀ := Classical.choose (hStarCoverAll q)
    let m₀ := Classical.choose (Classical.choose_spec (hStarCoverAll q))
    have hq₀ : fc1tAddZ2 q (-m₀.1, -m₀.2) ∈ DOf u₀ :=
      Classical.choose_spec (Classical.choose_spec (hStarCoverAll q))
    exact hPairCompat b u₀ u m₀ m (u_std 0) ht q hq₀ hq

  have hΨ_per_periodic : ∀ (b : Bool) (u_std : R3) (k₁ k₂ : ℤ),
      u_std 0 ∈ Set.Icc (0 : ℝ) 1 →
      Ψ_per b (BraidClosure.mkR3 (u_std 0) (u_std 1 + (k₁ : ℝ)) (u_std 2 + (k₂ : ℝ))) =
        Ψ_per b u_std := by
    intro b u_std k₁ k₂ ht
    let q : ℝ × ℝ := (u_std 1, u_std 2)
    obtain ⟨u, m, hq⟩ := hStarCoverAll q
    have h1 : Ψ_per b u_std = Ψ_cup u b (fc1cMkSlabPt (u_std 0) (fc1tAddZ2 q (-m.1, -m.2))) :=
      hΨ_per_eq b u_std u m ht hq
    let u' : R3 := BraidClosure.mkR3 (u_std 0) (u_std 1 + (k₁ : ℝ)) (u_std 2 + (k₂ : ℝ))
    have hu'0 : u' 0 = u_std 0 := hMkR3_0 _ _ _
    have hu'12 : (u' 1, u' 2) = fc1tAddZ2 q (k₁, k₂) := by
      ext <;> simp [u', q, fc1tAddZ2, hMkR3_1, hMkR3_2]
    let m' : ℤ × ℤ := (m.1 + k₁, m.2 + k₂)
    have hq' : fc1tAddZ2 (u' 1, u' 2) (-m'.1, -m'.2) = fc1tAddZ2 q (-m.1, -m.2) := by
      rw [hu'12, hAddZ2_add]; ext <;> simp [fc1tAddZ2, m']
    have h2 : Ψ_per b u' =
        Ψ_cup u b (fc1cMkSlabPt (u' 0) (fc1tAddZ2 (u' 1, u' 2) (-m'.1, -m'.2))) :=
      hΨ_per_eq b u' u m' (hu'0 ▸ ht) (hq' ▸ hq)
    rw [h2, hu'0, hq', h1]

  
  have hStarBaryDecomp : ∀ (u : Fin N₂) (q : ℝ × ℝ), q ∈ DOf u →
      ∃ (i : Fin (usOf u).length) (α₀ α₁ α₂ : ℝ),
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        q = α₀ • pFund u +
            α₁ • ((QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hFanProps u).2.2.2.1.symm)) +
            α₂ • ((QOf u)[(i.val + 1) % (usOf u).length]'
              (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hFanProps u).2.2.2.1.symm)) := by
    intro u q hq
    have hQlen : (QOf u).length = (usOf u).length := (hFanProps u).2.2.2.1
    obtain ⟨S, hS_mem, hq_hull⟩ := Set.mem_iUnion₂.mp hq
    unfold fc1cDualSectors at hS_mem
    rw [List.mem_flatMap] at hS_mem
    obtain ⟨iQ, _, hS_cases⟩ := hS_mem
    let i : Fin (usOf u).length := ⟨iQ.val, Nat.lt_of_lt_of_eq iQ.isLt hQlen⟩
    let B := (QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQlen.symm)
    let C := (QOf u)[(i.val + 1) % (usOf u).length]'
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQlen.symm)
    have hiQ_B : (QOf u)[iQ.val]'iQ.isLt = B := rfl
    have hiQ_C : (QOf u)[(iQ.val + 1) % (QOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = C := by
      congr 1; simp [i, hQlen]
    have hTriHullConv : ∀ (P₀ P₁ P₂ : ℝ × ℝ),
        triHull2D (P₀, P₁, P₂) ⊆
          {p : ℝ × ℝ | ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧
            μ₀ + μ₁ + μ₂ = 1 ∧ p = μ₀ • P₀ + μ₁ • P₁ + μ₂ • P₂} := by
      intro P₀ P₁ P₂
      refine convexHull_min ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro p₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          p₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ w₁ w₂ hw₁ hw₂ hw
        refine ⟨w₁ * a₀ + w₂ * b₀, w₁ * a₁ + w₂ * b₁, w₁ * a₂ + w₂ * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_cases
    rcases hS_cases with rfl | rfl
    · obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hq_eq⟩ := hTriHullConv _ _ _ hq_hull
      rw [hiQ_B, hiQ_C] at hq_eq
      refine ⟨i, μ₀ + (1 / 2) * μ₁ + (1 / 3) * μ₂,
        (1 / 2) * μ₁ + (1 / 3) * μ₂, (1 / 3) * μ₂,
        by linarith, by linarith, by linarith, by linarith, ?_⟩
      rw [hq_eq]; ext <;> simp <;> ring
    · obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hq_eq⟩ := hTriHullConv _ _ _ hq_hull
      rw [hiQ_B, hiQ_C] at hq_eq
      refine ⟨i, μ₀ + (1 / 3) * μ₁ + (1 / 2) * μ₂,
        (1 / 3) * μ₁, (1 / 3) * μ₁ + (1 / 2) * μ₂,
        by linarith, by linarith, by linarith, by linarith, ?_⟩
      rw [hq_eq]; ext <;> simp <;> ring

  have hΨ_per_core_agree : ∀ q : ℝ × ℝ,
      Ψ_per false (fc1cMkSlabPt 0 q) = Ψ_per true (fc1cMkSlabPt 0 q) := by
    intro q
    dsimp [Ψ_per]
    let u := Classical.choose (hStarCoverAll (fc1cMkSlabPt 0 q 1, fc1cMkSlabPt 0 q 2))
    let m := Classical.choose (Classical.choose_spec (hStarCoverAll (fc1cMkSlabPt 0 q 1, fc1cMkSlabPt 0 q 2)))
    have hq_mem : fc1tAddZ2 (fc1cMkSlabPt 0 q 1, fc1cMkSlabPt 0 q 2) (-m.1, -m.2) ∈ DOf u :=
      Classical.choose_spec (Classical.choose_spec (hStarCoverAll (fc1cMkSlabPt 0 q 1, fc1cMkSlabPt 0 q 2)))
    have h0 : fc1cMkSlabPt 0 q 0 = 0 := hMkR3_0 0 q.1 q.2
    rw [h0]
    obtain ⟨i, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hq_bary⟩ := hStarBaryDecomp u _ hq_mem
    have hCoreF := (hCup u false).2.2.2.2.2.2.2.2.1 i
      (Nat.lt_of_lt_of_eq i.isLt (hFanProps u).2.2.2.1.symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hFanProps u).2.2.2.1.symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (hq_bary ▸ hq_mem)
    have hCoreT := (hCup u true).2.2.2.2.2.2.2.2.1 i
      (Nat.lt_of_lt_of_eq i.isLt (hFanProps u).2.2.2.1.symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hFanProps u).2.2.2.1.symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (hq_bary ▸ hq_mem)
    rw [hq_bary, hCoreF, hCoreT]

  
  let F_std : Bool → R3 → (Fin n_amb → ℝ) := fun b u_std => ι_K' (Ψ_per b u_std)
  let vShift : ℤ × ℤ → R3 := fun m => BraidClosure.mkR3 0 (m.1 : ℝ) (m.2 : ℝ)
  let shiftTet : ℤ × ℤ → Tet3 → Tet3 := fun m T =>
    (T.1 + vShift m, T.2.1 + vShift m, T.2.2.1 + vShift m, T.2.2.2 + vShift m)

  have hShiftTetProps : ∀ (m : ℤ × ℤ) (T : Tet3),
      tetDet (shiftTet m T) = tetDet T ∧
      polyCellSet (tetCell (shiftTet m T)) = (fun x => x - vShift m) ⁻¹' polyCellSet (tetCell T) ∧
      interior (polyCellSet (tetCell (shiftTet m T))) =
        (fun x => x - vShift m) ⁻¹' interior (polyCellSet (tetCell T)) := by
    intro m T
    let T' := shiftTet m T
    have h1 : T'.2.1 - T'.1 = T.2.1 - T.1 := add_sub_add_right_eq_sub _ _ _
    have h2 : T'.2.2.1 - T'.1 = T.2.2.1 - T.1 := add_sub_add_right_eq_sub _ _ _
    have h3 : T'.2.2.2 - T'.1 = T.2.2.2 - T.1 := add_sub_add_right_eq_sub _ _ _
    have hdet : tetDet T' = tetDet T := by simp only [tetDet, h1, h2, h3]
    have hn1 : tetNormal1 T' = tetNormal1 T := by simp only [tetNormal1, h2, h3]
    have hn2 : tetNormal2 T' = tetNormal2 T := by simp only [tetNormal2, h3, h1]
    have hn3 : tetNormal3 T' = tetNormal3 T := by simp only [tetNormal3, h1, h2]
    have hn0 : tetNormal0 T' = tetNormal0 T := by simp only [tetNormal0, hn1, hn2, hn3]
    have hset : polyCellSet (tetCell T') = (fun x => x - vShift m) ⁻¹' polyCellSet (tetCell T) := by
      ext x
      simp only [polyCellSet, tetCell, hn1, hn2, hn3, hn0, hdet, Set.mem_ofPred_eq,
        Set.mem_preimage, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        inner_sub_right]
      have ht1 : T'.1 = T.1 + vShift m := rfl
      simp only [ht1, inner_add_right]
      constructor <;> rintro ⟨a, b, c, d⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hdet, hset, ?_⟩
    rw [hset]
    exact ((Homeomorph.subRight (vShift m)).preimage_interior (polyCellSet (tetCell T))).symm

  let grid9 : List (ℤ × ℤ) :=
    [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
  have hGrid9_nodup : grid9.Nodup := by decide
  have hGrid9_mem : ∀ mx ∈ ([(-1 : ℤ), 0, 1] : List ℤ), ∀ my ∈ ([(-1 : ℤ), 0, 1] : List ℤ),
      (mx, my) ∈ grid9 := by decide

  let allStarKeys : List (Fin N₂ × (ℤ × ℤ)) :=
    (List.finRange N₂).flatMap (fun u => grid9.map (fun m => (u, m)))
  have hKeys_nodup : allStarKeys.Nodup := by
    have hgen : ∀ L : List (Fin N₂), L.Nodup →
        (L.flatMap (fun u => grid9.map (fun m => (u, m)))).Nodup := by
      intro L hnd
      induction L with
      | nil => simp
      | cons u tl ih =>
        obtain ⟨hu_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hGrid9_nodup.map (fun m₁ m₂ h => (Prod.mk.inj h).2), ih htl_nd, ?_⟩
        rintro p hp₁ _ hp₂ rfl
        obtain ⟨m₁, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨u₂, hu₂, hp₂'⟩ := List.mem_flatMap.mp hp₂
        obtain ⟨m₂, _, heq⟩ := List.mem_map.mp hp₂'
        exact hu_not ((Prod.mk.inj heq).1 ▸ hu₂)
    exact hgen (List.finRange N₂) (List.nodup_finRange N₂)

  let tets_std : Bool → List Tet3 := fun b =>
    allStarKeys.flatMap (fun um => (cupTets um.1 b).map (shiftTet um.2))

  have hFlatDisjNat : ∀ {α : Type} (items : List α), items.Nodup →
      ∀ (f : α → List Tet3),
        (∀ a ∈ items, ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < (f a).length) (hr₂ : r₂ < (f a).length),
          r₁ ≠ r₂ →
          Disjoint (interior (polyCellSet (tetCell ((f a)[r₁]'hr₁))))
                   (interior (polyCellSet (tetCell ((f a)[r₂]'hr₂))))) →
        (∀ a₁ ∈ items, ∀ a₂ ∈ items, a₁ ≠ a₂ →
          ∀ T₁ ∈ f a₁, ∀ T₂ ∈ f a₂,
            Disjoint (interior (polyCellSet (tetCell T₁)))
                     (interior (polyCellSet (tetCell T₂)))) →
        ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < (items.flatMap f).length)
          (hk₂ : k₂ < (items.flatMap f).length), k₁ ≠ k₂ →
          Disjoint (interior (polyCellSet (tetCell ((items.flatMap f)[k₁]'hk₁))))
                   (interior (polyCellSet (tetCell ((items.flatMap f)[k₂]'hk₂)))) := by
    intro α items hnd f hW hA
    induction items with
    | nil => intro k₁ _ hk₁; exact absurd hk₁ (Nat.not_lt_zero _)
    | cons a rest ih =>
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      intro k₁ k₂ hk₁ hk₂ hk_ne
      simp only [List.flatMap_cons] at hk₁ hk₂ ⊢
      by_cases h1 : k₁ < (f a).length
      · by_cases h2 : k₂ < (f a).length
        · rw [List.getElem_append_left h1, List.getElem_append_left h2]
          exact hW a List.mem_cons_self k₁ k₂ h1 h2 hk_ne
        · rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h2)]
          have hm1 : (f a)[k₁]'h1 ∈ f a := List.getElem_mem _
          have hm2 : (rest.flatMap f)[k₂ - (f a).length]'(by
              simp only [List.length_append] at hk₂; omega) ∈ rest.flatMap f :=
            List.getElem_mem _
          obtain ⟨a₂, ha₂, hT₂⟩ := List.mem_flatMap.mp hm2
          exact hA a List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂)
            (fun hEq => ha_not (hEq ▸ ha₂)) _ hm1 _ hT₂
      · by_cases h2 : k₂ < (f a).length
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_append_left h2]
          have hm2 : (f a)[k₂]'h2 ∈ f a := List.getElem_mem _
          have hm1 : (rest.flatMap f)[k₁ - (f a).length]'(by
              simp only [List.length_append] at hk₁; omega) ∈ rest.flatMap f :=
            List.getElem_mem _
          obtain ⟨a₁, ha₁, hT₁⟩ := List.mem_flatMap.mp hm1
          exact hA a₁ (List.mem_cons_of_mem _ ha₁) a List.mem_cons_self
            (fun hEq => ha_not (hEq ▸ ha₁)) _ hT₁ _ hm2
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1),
              List.getElem_append_right (Nat.le_of_not_lt h2)]
          exact ih hrest_nd
            (fun b' hb' => hW b' (List.mem_cons_of_mem _ hb'))
            (fun b₁ hb₁ b₂ hb₂ => hA b₁ (List.mem_cons_of_mem _ hb₁) b₂ (List.mem_cons_of_mem _ hb₂))
            (k₁ - (f a).length) (k₂ - (f a).length)
            (by simp only [List.length_append] at hk₁; omega)
            (by simp only [List.length_append] at hk₂; omega)
            (by omega)

  have hProjIntStar : ∀ (u : Fin N₂) (b : Bool) (m : ℤ × ℤ) (T₀ : Tet3) (x : R3),
      T₀ ∈ cupTets u b →
      x ∈ interior (polyCellSet (tetCell (shiftTet m T₀))) →
      (x 1, x 2) ∈ interior ((fun q => fc1tAddZ2 q m) '' DOf u) := by
    intro u b m T₀ x hT₀ hx_int
    rw [(hShiftTetProps m T₀).2.2, Set.mem_preimage] at hx_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε / 2, by linarith, ?_⟩
    intro q' hq'
    rw [Metric.mem_ball, Prod.dist_eq] at hq'
    have hq1 : |q'.1 - x 1| < ε / 2 := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hq'
    have hq2 : |q'.2 - x 2| < ε / 2 := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hq'
    let z : R3 := BraidClosure.mkR3 (x 0) q'.1 q'.2
    have hzx_norm : ‖(z - vShift m) - (x - vShift m)‖ < ε := by
      have hsub : (z - vShift m) - (x - vShift m) = z - x := by abel
      rw [hsub]
      have hsq : ‖z - x‖ ^ 2 = ∑ i : Fin 3, ‖(z - x).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (z - x)
      rw [Fin.sum_univ_three] at hsq
      have hc0 : ‖(z - x).ofLp 0‖ ^ 2 = 0 := by
        have : (z - x) 0 = 0 := by simp [z, PiLp.sub_apply, hMkR3_0]
        change |(z - x) 0| ^ 2 = 0; rw [this]; norm_num
      have hc1 : ‖(z - x).ofLp 1‖ ^ 2 = |q'.1 - x 1| ^ 2 := by
        have : (z - x) 1 = q'.1 - x 1 := by simp [z, PiLp.sub_apply, hMkR3_1]
        change |(z - x) 1| ^ 2 = _; rw [this]
      have hc2 : ‖(z - x).ofLp 2‖ ^ 2 = |q'.2 - x 2| ^ 2 := by
        have : (z - x) 2 = q'.2 - x 2 := by simp [z, PiLp.sub_apply, hMkR3_2]
        change |(z - x) 2| ^ 2 = _; rw [this]
      rw [hc0, hc1, hc2] at hsq
      have hnn1 : 0 ≤ |q'.1 - x 1| := abs_nonneg _
      have hnn2 : 0 ≤ |q'.2 - x 2| := abs_nonneg _
      have hnn_norm : 0 ≤ ‖z - x‖ := norm_nonneg _
      nlinarith
    have hz_in_T₀ : z - vShift m ∈ polyCellSet (tetCell T₀) :=
      hball (by rwa [Metric.mem_ball, dist_eq_norm])
    have hz_in_cyl : z - vShift m ∈
        {y : R3 | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (y 1, y 2) ∈ DOf u} := by
      rw [(hCup u b).2.2.1]
      exact ⟨T₀, hT₀, hz_in_T₀⟩
    have hz_yz : ((z - vShift m) 1, (z - vShift m) 2) = fc1tAddZ2 q' (-m.1, -m.2) := by
      ext <;> simp [z, vShift, fc1tAddZ2, PiLp.sub_apply, hMkR3_1, hMkR3_2] <;> ring
    refine ⟨fc1tAddZ2 q' (-m.1, -m.2), hz_yz ▸ hz_in_cyl.2, hAddZ2_neg_cancel q' m⟩

  have hTetsStdProps : ∀ b : Bool,
      ContinuousOn (F_std b) fc1cBStd ∧
      (∀ T ∈ tets_std b, 0 < tetDet T) ∧
      (∀ i j : Fin (tets_std b).length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell ((tets_std b)[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell ((tets_std b)[j.val]'j.isLt))))) ∧
      (∀ u_std ∈ fc1cBStd, ∃ T ∈ tets_std b, u_std ∈ polyCellSet (tetCell T)) ∧
      (∀ T ∈ tets_std b, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn (F_std b) A (fc1cBStd ∩ polyCellSet (tetCell T))) := by
    intro b
    have hDet : ∀ T ∈ tets_std b, 0 < tetDet T := by
      intro T hT
      obtain ⟨um, _, hTm⟩ := List.mem_flatMap.mp hT
      obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hTm
      rw [(hShiftTetProps um.2 T₀).1]
      exact (hCup um.1 b).1 T₀ hT₀
    have hDisj : ∀ i j : Fin (tets_std b).length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell ((tets_std b)[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell ((tets_std b)[j.val]'j.isLt)))) := by
      intro i j hij
      refine hFlatDisjNat allStarKeys hKeys_nodup
        (fun um => (cupTets um.1 b).map (shiftTet um.2)) ?_ ?_
        i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
      · intro um _ r₁ r₂ hr₁ hr₂ hr_ne
        simp only [List.length_map] at hr₁ hr₂
        simp only [List.getElem_map]
        rw [(hShiftTetProps um.2 _).2.2, (hShiftTetProps um.2 _).2.2]
        exact ((hCup um.1 b).2.1 ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (fun h => hr_ne (congrArg Fin.val h))).preimage _
      · intro um₁ _ um₂ _ hum_ne T₁ hT₁ T₂ hT₂
        obtain ⟨T₁₀, hT₁₀, rfl⟩ := List.mem_map.mp hT₁
        obtain ⟨T₂₀, hT₂₀, rfl⟩ := List.mem_map.mp hT₂
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hp₁ := hProjIntStar um₁.1 b um₁.2 T₁₀ x hT₁₀ hx₁
        have hp₂ := hProjIntStar um₂.1 b um₂.2 T₂₀ x hT₂₀ hx₂
        exact Set.disjoint_left.mp (hStarInter um₁.1 um₂.1 um₁.2 um₂.2 hum_ne).1 hp₁ hp₂
    have hCover : ∀ u_std ∈ fc1cBStd, ∃ T ∈ tets_std b, u_std ∈ polyCellSet (tetCell T) := by
      intro u_std hu
      have hu0 : u_std 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have h := hu 0; simpa [hMkR3_0] using h
      have hu1 : |u_std 1| ≤ 1 / 2 := by
        have h := hu 1; simp only [hMkR3_1] at h; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hu2 : |u_std 2| ≤ 1 / 2 := by
        have h := hu 2; simp only [hMkR3_2] at h; exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨u, mx, hmx, my, hmy, hq_in⟩ := hStarCoverBox (u_std 1, u_std 2) hu1 hu2
      have hsub_cyl : u_std - vShift (mx, my) ∈
          {y : R3 | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (y 1, y 2) ∈ DOf u} := by
        refine ⟨?_, ?_⟩
        · have : (u_std - vShift (mx, my)) 0 = u_std 0 := by
            simp [vShift, PiLp.sub_apply, hMkR3_0]
          rwa [this]
        · have : ((u_std - vShift (mx, my)) 1, (u_std - vShift (mx, my)) 2) =
              fc1tAddZ2 (u_std 1, u_std 2) (-mx, -my) := by
            ext <;> simp [vShift, fc1tAddZ2, PiLp.sub_apply, hMkR3_1, hMkR3_2] <;> ring
          rwa [this]
      rw [(hCup u b).2.2.1] at hsub_cyl
      obtain ⟨T₀, hT₀, hx_T₀⟩ := hsub_cyl
      refine ⟨shiftTet (mx, my) T₀, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨(u, (mx, my)),
          List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
            List.mem_map.mpr ⟨(mx, my), hGrid9_mem mx hmx my hmy, rfl⟩⟩,
          List.mem_map.mpr ⟨T₀, hT₀, rfl⟩⟩
      · rw [(hShiftTetProps (mx, my) T₀).2.1]
        exact hx_T₀
    have hAff : ∀ T ∈ tets_std b, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn (F_std b) A (fc1cBStd ∩ polyCellSet (tetCell T)) := by
      intro T hT
      obtain ⟨um, _, hTm⟩ := List.mem_flatMap.mp hT
      obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hTm
      obtain ⟨A₀, hA₀⟩ := (hCup um.1 b).2.2.2.2.2.1 T₀ hT₀
      let shiftSubAff : R3 →ᵃ[ℝ] R3 := {
        toFun := fun x => x - vShift um.2
        linear := LinearMap.id
        map_vadd' := fun p v => by dsimp; abel }
      refine ⟨ι_K'.toAffineMap.comp (A₀.comp shiftSubAff), ?_⟩
      intro u_std ⟨hu_std, hu_cell⟩
      rw [(hShiftTetProps um.2 T₀).2.1, Set.mem_preimage] at hu_cell
      have hu0 : u_std 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have h := hu_std 0; simpa [hMkR3_0] using h
      have hsub_cyl : u_std - vShift um.2 ∈
          {y : R3 | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (y 1, y 2) ∈ DOf um.1} := by
        rw [(hCup um.1 b).2.2.1]
        exact ⟨T₀, hT₀, hu_cell⟩
      have hyz : fc1tAddZ2 (u_std 1, u_std 2) (-um.2.1, -um.2.2) =
          ((u_std - vShift um.2) 1, (u_std - vShift um.2) 2) := by
        ext <;> simp [vShift, fc1tAddZ2, PiLp.sub_apply, hMkR3_1, hMkR3_2] <;> ring
      have hq_in : fc1tAddZ2 (u_std 1, u_std 2) (-um.2.1, -um.2.2) ∈ DOf um.1 := by
        rw [hyz]; exact hsub_cyl.2
      have hpt_eq : fc1cMkSlabPt (u_std 0) (fc1tAddZ2 (u_std 1, u_std 2) (-um.2.1, -um.2.2)) =
          u_std - vShift um.2 := by
        rw [hyz]
        have h0_eq : u_std 0 = (u_std - vShift um.2) 0 := by
          simp [vShift, PiLp.sub_apply, hMkR3_0]
        rw [h0_eq, hR3_eta]
      dsimp [F_std]
      rw [hΨ_per_eq b u_std um.1 um.2 hu0 hq_in, hpt_eq, hA₀ hu_cell]
      rfl
    have hClosedBox : ∀ a₀ b₀ : R3, IsClosed (closedBox3 a₀ b₀) := by
      intro a₀ b₀
      have hEq : closedBox3 a₀ b₀ = ⋂ i : Fin 3, {x : R3 | a₀ i ≤ x i ∧ x i ≤ b₀ i} := by
        ext x; simp [closedBox3]
      rw [hEq]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const)
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hClosedPiece : ∀ T : Tet3, IsClosed (fc1cBStd ∩ polyCellSet (tetCell T)) :=
      fun T => (hClosedBox _ _).inter (hClosedCell _)
    have hContUnion : ∀ L : List Tet3,
        (∀ T ∈ L, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
          Set.EqOn (F_std b) A (fc1cBStd ∩ polyCellSet (tetCell T))) →
        IsClosed {x : R3 | ∃ T ∈ L, x ∈ fc1cBStd ∩ polyCellSet (tetCell T)} ∧
        ContinuousOn (F_std b) {x : R3 | ∃ T ∈ L, x ∈ fc1cBStd ∩ polyCellSet (tetCell T)} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hempty : {x : R3 | ∃ T ∈ ([] : List Tet3), x ∈ fc1cBStd ∩ polyCellSet (tetCell T)} = ∅ := by
          ext x; simp
        rw [hempty]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons T rest ih =>
        intro hL
        obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun T' hT' => hL T' (List.mem_cons_of_mem _ hT'))
        obtain ⟨A, hA⟩ := hL T List.mem_cons_self
        have hUnionEq :
            {x : R3 | ∃ T' ∈ T :: rest, x ∈ fc1cBStd ∩ polyCellSet (tetCell T')} =
            (fc1cBStd ∩ polyCellSet (tetCell T)) ∪
              {x : R3 | ∃ T' ∈ rest, x ∈ fc1cBStd ∩ polyCellSet (tetCell T')} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hUnionEq]
        have hCont_head : ContinuousOn (F_std b) (fc1cBStd ∩ polyCellSet (tetCell T)) :=
          A.continuous_of_finiteDimensional.continuousOn.congr (fun x hx => hA hx)
        exact ⟨(hClosedPiece T).union hCl_rest,
          ContinuousOn.union_of_isClosed hCont_head hCont_rest (hClosedPiece T) hCl_rest⟩
    have hBStd_eq_union :
        fc1cBStd = {x : R3 | ∃ T ∈ tets_std b, x ∈ fc1cBStd ∩ polyCellSet (tetCell T)} := by
      ext x
      constructor
      · intro hx
        obtain ⟨T, hT, hxT⟩ := hCover x hx
        exact ⟨T, hT, hx, hxT⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    have hCont : ContinuousOn (F_std b) fc1cBStd := by
      rw [hBStd_eq_union]
      exact (hContUnion (tets_std b) hAff).2
    exact ⟨hCont, hDet, hDisj, hCover, hAff⟩

  obtain ⟨hPA_neg₀, hPA_pos₀⟩ :=
    fc1c_box_clipped_pa_chart_of_periodic_cones (F_std false) (F_std true)
      (tets_std false) (tets_std true)
      (hTetsStdProps false).1 (hTetsStdProps false).2.1 (hTetsStdProps false).2.2.1
      (hTetsStdProps false).2.2.2.1 (hTetsStdProps false).2.2.2.2
      (hTetsStdProps true).1 (hTetsStdProps true).2.1 (hTetsStdProps true).2.2.1
      (hTetsStdProps true).2.2.2.1 (hTetsStdProps true).2.2.2.2

  
  let S_slab : Set R3 := {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
  have hS_slab_eq : S_slab = B_slab_neg ∪ B_slab_pos := by
    ext x
    constructor
    · rintro ⟨hcube, hx0_abs⟩
      rcases abs_le.mp (hcube 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hcube 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hcube 2) with ⟨h2a, h2b⟩
      rcases le_abs.mp hx0_abs with hpos | hneg
      · right
        intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      · left
        intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
    · intro hx
      rcases hx with hneg | hpos
      · have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
        simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
        refine ⟨fun i => ?_, le_trans (by linarith) (neg_le_abs (x 0))⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
        simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
        refine ⟨fun i => ?_, le_trans h0.1 (le_abs_self (x 0))⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hAffNeg_maps : ∀ x ∈ B_slab_neg, fc1cAffNeg x ∈ fc1cBStd := by
    intro x hx i
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
    fin_cases i <;> simp [fc1cAffNeg, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
  have hAffPos_maps : ∀ x ∈ B_slab_pos, fc1cAffPos x ∈ fc1cBStd := by
    intro x hx i
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
    fin_cases i <;> simp [fc1cAffPos, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith

  let G_tilde : R3 → (Fin n_amb → ℝ) := fun x =>
    if x 0 ≤ 0 then F_std false (fc1cAffNeg x) else F_std true (fc1cAffPos x)

  have hGtilde_neg : ∀ x ∈ B_slab_neg, G_tilde x = F_std false (fc1cAffNeg x) := by
    intro x hx
    have h0 := hx 0; simp only [hMkR3_0] at h0
    have hle : x 0 ≤ 0 := by linarith
    simp [G_tilde, hle]
  have hGtilde_pos : ∀ x ∈ B_slab_pos, G_tilde x = F_std true (fc1cAffPos x) := by
    intro x hx
    have h0 := hx 0; simp only [hMkR3_0] at h0
    have hgt : ¬ (x 0 ≤ 0) := by linarith
    simp [G_tilde, hgt]

  have hClosed_Bneg : IsClosed B_slab_neg := by
    have hEq : B_slab_neg = ⋂ i : Fin 3,
        {x : R3 | (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2)) i ≤ x i ∧
          x i ≤ (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2)) i} := by
      ext x; simp [B_slab_neg, closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hClosed_Bpos : IsClosed B_slab_pos := by
    have hEq : B_slab_pos = ⋂ i : Fin 3,
        {x : R3 | (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2)) i ≤ x i ∧
          x i ≤ (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)) i} := by
      ext x; simp [B_slab_pos, closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)

  have hCompact_CubeHalf : IsCompact (closedCube3 (1 / 2)) := by
    have hCl : IsClosed (closedCube3 (1 / 2)) := by
      have hEq : closedCube3 (1 / 2) = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1 / 2} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 1) hCl ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 / 4 := by
      have := hx 0; have := abs_nonneg (x 0); change |x 0| ^ 2 ≤ 1 / 4; nlinarith
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 / 4 := by
      have := hx 1; have := abs_nonneg (x 1); change |x 1| ^ 2 ≤ 1 / 4; nlinarith
    have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 / 4 := by
      have := hx 2; have := abs_nonneg (x 2); change |x 2| ^ 2 ≤ 1 / 4; nlinarith
    have hnn := norm_nonneg x
    nlinarith

  have hCompact_S : IsCompact S_slab := by
    rw [hS_slab_eq]
    refine IsCompact.of_isClosed_subset hCompact_CubeHalf (hClosed_Bneg.union hClosed_Bpos) ?_
    intro x hx
    rw [← hS_slab_eq] at hx
    exact hx.1

  have hCont_Gtilde : ContinuousOn G_tilde S_slab := by
    rw [hS_slab_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Bneg hClosed_Bpos
    · exact hPA_neg₀.1.congr (fun x hx => hGtilde_neg x hx)
    · exact hPA_pos₀.1.congr (fun x hx => hGtilde_pos x hx)

  have hAddCircleDiff : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
        ∃ k : ℤ, a - b = (k : ℝ) := by
    intro a b
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp [eq_comm]

  have hGtilde_fiber_const : ∀ x ∈ S_slab, ∀ y ∈ S_slab,
      torus3Proj x = torus3Proj y → G_tilde x = G_tilde y := by
    intro x hx y hy hproj
    rcases Prod.mk.inj hproj with ⟨hp0, hp12⟩
    rcases Prod.mk.inj hp12 with ⟨hp1, hp2⟩
    obtain ⟨k₀, hk₀⟩ := (hAddCircleDiff (x 0) (y 0)).mp hp0
    obtain ⟨k₁, hk₁⟩ := (hAddCircleDiff (x 1) (y 1)).mp hp1
    obtain ⟨k₂, hk₂⟩ := (hAddCircleDiff (x 2) (y 2)).mp hp2
    rcases abs_le.mp (hx.1 0) with ⟨hx0a, hx0b⟩
    rcases abs_le.mp (hy.1 0) with ⟨hy0a, hy0b⟩
    have hx1_eq : x 1 = y 1 + (k₁ : ℝ) := by linarith
    have hx2_eq : x 2 = y 2 + (k₂ : ℝ) := by linarith
    have hk₀_cases : k₀ = -1 ∨ k₀ = 0 ∨ k₀ = 1 := by
      have hlo : (-2 : ℝ) < (k₀ : ℝ) := by linarith
      have hhi : (k₀ : ℝ) < (2 : ℝ) := by linarith
      have hzlo : (-2 : ℤ) < k₀ := by exact_mod_cast hlo
      have hzhi : k₀ < (2 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hS_slab_eq] at hx hy
    rcases hk₀_cases with rfl | rfl | rfl
    · have hx0_val : x 0 = -(1 / 2 : ℝ) := by push_cast at hk₀; linarith
      have hy0_val : y 0 = (1 / 2 : ℝ) := by push_cast at hk₀; linarith
      have hx_neg : x ∈ B_slab_neg := by
        rcases hx with h | h
        · exact h
        · exfalso; have := (h 0).1; simp only [hMkR3_0] at this; linarith
      have hy_pos : y ∈ B_slab_pos := by
        rcases hy with h | h
        · exfalso; have := (h 0).2; simp only [hMkR3_0] at this; linarith
        · exact h
      rw [hGtilde_neg x hx_neg, hGtilde_pos y hy_pos]
      dsimp [F_std]
      congr 1
      have haff_x : fc1cAffNeg x = BraidClosure.mkR3 0 (y 1 + (k₁ : ℝ)) (y 2 + (k₂ : ℝ)) := by
        ext i; fin_cases i <;> simp [fc1cAffNeg, hx0_val, hx1_eq, hx2_eq, BraidClosure.mkR3]; ring
      have haff_y : fc1cAffPos y = fc1cMkSlabPt 0 (y 1, y 2) := by
        ext i; fin_cases i <;> simp [fc1cAffPos, fc1cMkSlabPt, hy0_val, BraidClosure.mkR3]; ring
      rw [haff_x, haff_y]
      have hper := hΨ_per_periodic false (fc1cMkSlabPt 0 (y 1, y 2)) k₁ k₂
        (by simp [fc1cMkSlabPt, hMkR3_0])
      simp only [fc1cMkSlabPt, hMkR3_0, hMkR3_1, hMkR3_2] at hper
      rw [hper]
      exact hΨ_per_core_agree (y 1, y 2)
    · have hx0_eq : x 0 = y 0 := by push_cast at hk₀; linarith
      rcases hx with hx_neg | hx_pos
      · have hy_neg : y ∈ B_slab_neg := by
          rcases hy with h | h
          · exact h
          · exfalso
            have hxa := (hx_neg 0).2; have hya := (h 0).1
            simp only [hMkR3_0] at hxa hya; linarith
        rw [hGtilde_neg x hx_neg, hGtilde_neg y hy_neg]
        dsimp [F_std]; congr 1
        have haff_x : fc1cAffNeg x =
            BraidClosure.mkR3 ((fc1cAffNeg y) 0) ((fc1cAffNeg y) 1 + (k₁ : ℝ))
              ((fc1cAffNeg y) 2 + (k₂ : ℝ)) := by
          ext i; fin_cases i <;> simp [fc1cAffNeg, hx0_eq, hx1_eq, hx2_eq, BraidClosure.mkR3]
        rw [haff_x]
        have hy_t : (fc1cAffNeg y) 0 ∈ Set.Icc (0 : ℝ) 1 := by
          have := hAffNeg_maps y hy_neg 0; simpa [hMkR3_0] using this
        exact hΨ_per_periodic false (fc1cAffNeg y) k₁ k₂ hy_t
      · have hy_pos : y ∈ B_slab_pos := by
          rcases hy with h | h
          · exfalso
            have hxa := (hx_pos 0).1; have hya := (h 0).2
            simp only [hMkR3_0] at hxa hya; linarith
          · exact h
        rw [hGtilde_pos x hx_pos, hGtilde_pos y hy_pos]
        dsimp [F_std]; congr 1
        have haff_x : fc1cAffPos x =
            BraidClosure.mkR3 ((fc1cAffPos y) 0) ((fc1cAffPos y) 1 + (k₁ : ℝ))
              ((fc1cAffPos y) 2 + (k₂ : ℝ)) := by
          ext i; fin_cases i <;> simp [fc1cAffPos, hx0_eq, hx1_eq, hx2_eq, BraidClosure.mkR3]
        rw [haff_x]
        have hy_t : (fc1cAffPos y) 0 ∈ Set.Icc (0 : ℝ) 1 := by
          have := hAffPos_maps y hy_pos 0; simpa [hMkR3_0] using this
        exact hΨ_per_periodic true (fc1cAffPos y) k₁ k₂ hy_t
    · have hx0_val : x 0 = (1 / 2 : ℝ) := by push_cast at hk₀; linarith
      have hy0_val : y 0 = -(1 / 2 : ℝ) := by push_cast at hk₀; linarith
      have hx_pos : x ∈ B_slab_pos := by
        rcases hx with h | h
        · exfalso; have := (h 0).2; simp only [hMkR3_0] at this; linarith
        · exact h
      have hy_neg : y ∈ B_slab_neg := by
        rcases hy with h | h
        · exact h
        · exfalso; have := (h 0).1; simp only [hMkR3_0] at this; linarith
      rw [hGtilde_pos x hx_pos, hGtilde_neg y hy_neg]
      dsimp [F_std]; congr 1
      have haff_x : fc1cAffPos x = BraidClosure.mkR3 0 (y 1 + (k₁ : ℝ)) (y 2 + (k₂ : ℝ)) := by
        ext i; fin_cases i <;> simp [fc1cAffPos, hx0_val, hx1_eq, hx2_eq, BraidClosure.mkR3]; ring
      have haff_y : fc1cAffNeg y = fc1cMkSlabPt 0 (y 1, y 2) := by
        ext i; fin_cases i <;> simp [fc1cAffNeg, fc1cMkSlabPt, hy0_val, BraidClosure.mkR3]; ring
      rw [haff_x, haff_y]
      have hper := hΨ_per_periodic true (fc1cMkSlabPt 0 (y 1, y 2)) k₁ k₂
        (by simp [fc1cMkSlabPt, hMkR3_0])
      simp only [fc1cMkSlabPt, hMkR3_0, hMkR3_1, hMkR3_2] at hper
      rw [hper]
      exact (hΨ_per_core_agree (y 1, y 2)).symm

  let g₁_slab_inv : Torus3 → (Fin n_amb → ℝ) := fun q =>
    if hq : q ∈ P₁ then G_tilde (Classical.choose hq) else 0

  have hg1_inv_proj : ∀ x ∈ S_slab, g₁_slab_inv (torus3Proj x) = G_tilde x := by
    intro x hx
    have hq : torus3Proj x ∈ P₁ := ⟨x, hx, rfl⟩
    simp only [g₁_slab_inv, hq, ↓reduceDIte]
    obtain ⟨hx_ch, hproj_ch⟩ := Classical.choose_spec hq
    exact hGtilde_fiber_const _ hx_ch x hx hproj_ch

  have hPA_congr : ∀ {D : Set R3} {φ ψ : R3 → (Fin n_amb → ℝ)},
      IsZHChartPAOn D φ → Set.EqOn ψ φ D → IsZHChartPAOn D ψ := by
    rintro D φ ψ ⟨hCont_φ, cells, hPart, hAff_φ⟩ hEq
    refine ⟨hCont_φ.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff_φ H hH
    have hSub : polyCellSet H ⊆ D := by
      intro x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩
    exact ⟨A, (hEq.mono hSub).trans hA⟩

  have hPA_slab_neg : IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) := by
    refine hPA_congr hPA_neg₀ (fun x hx => ?_)
    have hxS : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inl hx
    change g₁_slab_inv (torus3Proj x) = F_std false (fc1cAffNeg x)
    rw [hg1_inv_proj x hxS, hGtilde_neg x hx]

  have hPA_slab_pos : IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) := by
    refine hPA_congr hPA_pos₀ (fun x hx => ?_)
    have hxS : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inr hx
    change g₁_slab_inv (torus3Proj x) = F_std true (fc1cAffPos x)
    rw [hg1_inv_proj x hxS, hGtilde_pos x hx]

  have hCont_proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk (continuous_quot_mk.comp (hCont_coord 2)))

  have hCont_g1inv : ContinuousOn g₁_slab_inv P₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace ↥S_slab := isCompact_iff_compactSpace.mp hCompact_S
    let π_sub : ↥S_slab → ↥P₁ := fun x => ⟨torus3Proj x.1, ⟨x.1, x.2, rfl⟩⟩
    have hCont_πsub : Continuous π_sub :=
      (hCont_proj.comp continuous_subtype_val).subtype_mk _
    have hSurj_πsub : Function.Surjective π_sub := by
      rintro ⟨q, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hCont_Gsub : Continuous (S_slab.domRestrict G_tilde) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_Gtilde
    have hComp_eq : (P₁.domRestrict g₁_slab_inv) ∘ π_sub = S_slab.domRestrict G_tilde := by
      funext ⟨x, hx⟩
      exact hg1_inv_proj x hx
    rw [continuous_iff_isClosed]
    intro C hC
    have hPre_eq : (P₁.domRestrict g₁_slab_inv) ⁻¹' C =
        π_sub '' ((S_slab.domRestrict G_tilde) ⁻¹' C) := by
      rw [← hComp_eq, Set.preimage_comp]
      exact (Set.image_preimage_eq _ hSurj_πsub).symm
    rw [hPre_eq]
    exact ((hC.preimage hCont_Gsub).isCompact.image hCont_πsub).isClosed

  
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  have hX1_decomp : X₁ = ⋃ (b : Bool), ⋃ (u : Fin N₂),
      ι_K' '' fc1cLocalHalfCupSet K' σ'_side vMap u b := by
    ext w
    simp only [X₁, fc1tDualBicollarSet, fc1cLocalHalfCupSet, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_image]
    constructor
    · rintro ⟨u, s₁, s₂, t, ht, hs1, hs2, hs3, z, hz_conv, rfl⟩
      have hu_in_t : vMap u ∈ zhTetFinset t :=
        hs3.1 (hs2.1 (hs1.1 (Finset.mem_singleton_self _)))
      have hu_in_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      have hne_inter : (zhTetFinset t ∩ C'₁).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨hu_in_t, hu_in_C⟩⟩
      have hnot_sub : ¬ (zhTetFinset t ⊆ C'₁) := hTwoSided.2.2.2.1 t ht
      obtain ⟨w₀, hw₀_t, hw₀_notC⟩ := Finset.not_subset.mp hnot_sub
      have hw₀_sgn := hTwoSided.2.2.2.2.2.2.2.2.2.1 t ht hne_inter w₀ hw₀_t hw₀_notC
      have hno_mix := hTwoSided.2.2.2.2.2.2.2.2.2.2 t ht hne_inter
      rcases hw₀_sgn with hneg | hpos
      · refine ⟨false, u, z, ⟨s₁, s₂, t, ht, ?_, hs1, hs2, hs3, hz_conv⟩, rfl⟩
        intro w' hw'
        obtain ⟨hw'_t, hw'_notC⟩ := Finset.mem_sdiff.mp hw'
        rcases hTwoSided.2.2.2.2.2.2.2.2.2.1 t ht hne_inter w' hw'_t hw'_notC with h1 | h1
        · exact h1
        · exfalso; exact hno_mix ⟨⟨w₀, hw₀_t, hneg⟩, ⟨w', hw'_t, h1⟩⟩
      · refine ⟨true, u, z, ⟨s₁, s₂, t, ht, ?_, hs1, hs2, hs3, hz_conv⟩, rfl⟩
        intro w' hw'
        obtain ⟨hw'_t, hw'_notC⟩ := Finset.mem_sdiff.mp hw'
        rcases hTwoSided.2.2.2.2.2.2.2.2.2.1 t ht hne_inter w' hw'_t hw'_notC with h1 | h1
        · exfalso; exact hno_mix ⟨⟨w', hw'_t, h1⟩, ⟨w₀, hw₀_t, hpos⟩⟩
        · exact h1
    · rintro ⟨b, u, z, ⟨s₁, s₂, t, ht, _, hs1, hs2, hs3, hz_conv⟩, rfl⟩
      exact ⟨u, s₁, s₂, t, ht, hs1, hs2, hs3, z, hz_conv, rfl⟩

  have hCupSubCarrier : ∀ (u : Fin N₂) (b : Bool),
      fc1cLocalHalfCupSet K' σ'_side vMap u b ⊆ K'.carrier := by
    intro u b z ⟨s₁, s₂, t, ht, _, hs1, hs2, hs3, hz_conv⟩
    refine ⟨t, ht, ?_⟩
    have hSimpConv : Convex ℝ (zhSimplexCarrier K'.n (zhTetFinset t)) := by
      intro x hx y hy a c ha hc hac
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · intro i hi
        simp [hx.2.2 i hi, hy.2.2 i hi]
    have hBaryIn : ∀ s : Finset (Fin K'.n), s.Nonempty → s ⊆ zhTetFinset t →
        simpBarycenter K'.n s ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
      intro s hs_ne hs_sub
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · unfold simpBarycenter
        split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
        · exact le_rfl
      · unfold simpBarycenter
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hcard_pos)]
      · unfold simpBarycenter
        have hi_not_s : i ∉ s := fun his => hi (hs_sub his)
        simp [hi_not_s]
    have hs0_ne : ({vMap u} : Finset (Fin K'.n)).Nonempty := Finset.singleton_nonempty _
    have hs1_ne : s₁.Nonempty := hs0_ne.mono hs1.1
    have hs2_ne : s₂.Nonempty := hs1_ne.mono hs2.1
    have hs3_ne : (zhTetFinset t).Nonempty := hs2_ne.mono hs3.1
    exact convexHull_min (by
      rintro y (rfl | rfl | rfl | rfl)
      · exact hBaryIn _ hs0_ne (hs1.1.trans (hs2.1.trans hs3.1))
      · exact hBaryIn _ hs1_ne (hs2.1.trans hs3.1)
      · exact hBaryIn _ hs2_ne hs3.1
      · exact hBaryIn _ hs3_ne Finset.Subset.rfl) hSimpConv hz_conv

  have hLid_decomp : ∀ b : Bool,
      fc1tDualLidSet K' ι_K' σ'_side vMap b =
        ⋃ u : Fin N₂, ι_K' '' fc1cLocalLidSet K' σ'_side vMap u b := by
    intro b; ext w
    simp only [fc1tDualLidSet, fc1cLocalLidSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨u, v_w, s₂, t, ht, hw_sgn, hs2, hs3, z, hz_conv, rfl⟩
      exact ⟨u, z, ⟨v_w, s₂, t, ht, hw_sgn, hs2, hs3, hz_conv⟩, rfl⟩
    · rintro ⟨u, z, ⟨v_w, s₂, t, ht, hw_sgn, hs2, hs3, hz_conv⟩, rfl⟩
      exact ⟨u, v_w, s₂, t, ht, hw_sgn, hs2, hs3, z, hz_conv, rfl⟩

  have hLid_sub_X1 : ∀ b : Bool, fc1tDualLidSet K' ι_K' σ'_side vMap b ⊆ X₁ := by
    rintro b _ ⟨u, w, s₂, t, ht, hw_sgn, hs2, hs3, z, hz_conv, rfl⟩
    have hu_sgn : σ'_side (vMap u) = 0 :=
      (hTwoSided.2.2.2.2.2.2.2.2.1 (vMap u)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hu_ne_w : vMap u ≠ w := by
      intro heq; rw [heq, hw_sgn] at hu_sgn; cases b <;> simp at hu_sgn
    have hs1 : ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w} := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by intro y hy; simp [Finset.mem_singleton.mp hy], fun hEq => ?_⟩
      have hw_mem : w ∈ ({vMap u} : Finset (Fin K'.n)) := by rw [hEq]; simp
      exact hu_ne_w (Finset.mem_singleton.mp hw_mem).symm
    refine ⟨u, {vMap u, w}, s₂, t, ht, hs1, hs2, hs3, z, ?_, rfl⟩
    exact convexHull_mono (by intro y hy; exact Or.inr hy) hz_conv

  have hΨ_per_mem_cup : ∀ (b : Bool) (u_std : R3),
      u_std 0 ∈ Set.Icc (0 : ℝ) 1 →
      ∃ u : Fin N₂, Ψ_per b u_std ∈ fc1cLocalHalfCupSet K' σ'_side vMap u b := by
    intro b u_std ht
    obtain ⟨u, m, hq⟩ := hStarCoverAll (u_std 1, u_std 2)
    refine ⟨u, ?_⟩
    rw [hΨ_per_eq b u_std u m ht hq, ← (hCup u b).2.2.2.2.2.2.1]
    exact ⟨fc1cMkSlabPt (u_std 0) (fc1tAddZ2 (u_std 1, u_std 2) (-m.1, -m.2)),
      ⟨by simpa [fc1cMkSlabPt, hMkR3_0] using ht,
       by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2] using hq⟩, rfl⟩

  have hMaps_g1inv : Set.MapsTo g₁_slab_inv P₁ X₁ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hg1_inv_proj x hx, hX1_decomp]
    have hx' : x ∈ B_slab_neg ∪ B_slab_pos := hS_slab_eq ▸ hx
    rcases hx' with hx_neg | hx_pos
    · rw [hGtilde_neg x hx_neg]
      have ht : (fc1cAffNeg x) 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have := hAffNeg_maps x hx_neg 0; simpa [hMkR3_0] using this
      obtain ⟨u, hu_mem⟩ := hΨ_per_mem_cup false (fc1cAffNeg x) ht
      exact Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion.mpr ⟨u, _, hu_mem, rfl⟩⟩
    · rw [hGtilde_pos x hx_pos]
      have ht : (fc1cAffPos x) 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have := hAffPos_maps x hx_pos 0; simpa [hMkR3_0] using this
      obtain ⟨u, hu_mem⟩ := hΨ_per_mem_cup true (fc1cAffPos x) ht
      exact Set.mem_iUnion.mpr ⟨true, Set.mem_iUnion.mpr ⟨u, _, hu_mem, rfl⟩⟩

  have hSurj_g1inv : ∀ w ∈ X₁, ∃ q ∈ P₁, g₁_slab_inv q = w := by
    intro w hw
    rw [hX1_decomp] at hw
    obtain ⟨b, hu_un⟩ := Set.mem_iUnion.mp hw
    obtain ⟨u, z, hz_cup, rfl⟩ := Set.mem_iUnion.mp hu_un
    rw [← (hCup u b).2.2.2.2.2.2.1] at hz_cup
    obtain ⟨y₀, ⟨hy0_t, hy0_q⟩, rfl⟩ := hz_cup
    let k₁ : ℤ := Int.floor (y₀ 1 + 1 / 2)
    let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
    let q : ℝ × ℝ := (y₀ 1 - (k₁ : ℝ), y₀ 2 - (k₂ : ℝ))
    have hq1_abs : |q.1| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by dsimp [q, k₁]; linarith [Int.floor_le (y₀ 1 + 1 / 2)],
             by dsimp [q, k₁]; linarith [Int.lt_floor_add_one (y₀ 1 + 1 / 2)]⟩
    have hq2_abs : |q.2| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by dsimp [q, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
             by dsimp [q, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
    have hq_shift : fc1tAddZ2 q (k₁, k₂) = (y₀ 1, y₀ 2) := by
      ext <;> simp [q, fc1tAddZ2]
    let u_std : R3 := fc1cMkSlabPt (y₀ 0) q
    have hΨ_ustd : Ψ_per b u_std = Ψ_cup u b y₀ := by
      have hu_t : u_std 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa [u_std, fc1cMkSlabPt, hMkR3_0] using hy0_t
      have hu_yz : (u_std 1, u_std 2) = q := by ext <;> simp [u_std, fc1cMkSlabPt, hMkR3_1, hMkR3_2]
      have hq_mem : fc1tAddZ2 (u_std 1, u_std 2) (-(-k₁), -(-k₂)) ∈ DOf u := by
        simpa [hu_yz, hq_shift] using hy0_q
      rw [hΨ_per_eq b u_std u (-k₁, -k₂) hu_t hq_mem]
      have h0 : u_std 0 = y₀ 0 := hMkR3_0 (y₀ 0) q.1 q.2
      have h12 : fc1tAddZ2 (u_std 1, u_std 2) (-(-k₁), -(-k₂)) = (y₀ 1, y₀ 2) := by
        simpa [hu_yz] using hq_shift
      rw [h0, h12, hR3_eta]
    cases b
    · let x : R3 := BraidClosure.mkR3 (-1 / 2 + (3 / 8) * y₀ 0) q.1 q.2
      have hx_neg : x ∈ B_slab_neg := by
        rcases hy0_t with ⟨ht0, ht1⟩
        rcases abs_le.mp hq1_abs with ⟨hq1a, hq1b⟩
        rcases abs_le.mp hq2_abs with ⟨hq2a, hq2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inl hx_neg
      have haff_x : fc1cAffNeg x = u_std := by
        ext i; fin_cases i <;> simp [x, u_std, fc1cAffNeg, fc1cMkSlabPt, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, ⟨x, hx_S, rfl⟩, ?_⟩
      rw [hg1_inv_proj x hx_S, hGtilde_neg x hx_neg, haff_x]
      dsimp [F_std]; rw [hΨ_ustd]
    · let x : R3 := BraidClosure.mkR3 (1 / 2 - (3 / 8) * y₀ 0) q.1 q.2
      have hx_pos : x ∈ B_slab_pos := by
        rcases hy0_t with ⟨ht0, ht1⟩
        rcases abs_le.mp hq1_abs with ⟨hq1a, hq1b⟩
        rcases abs_le.mp hq2_abs with ⟨hq2a, hq2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inr hx_pos
      have haff_x : fc1cAffPos x = u_std := by
        ext i; fin_cases i <;> simp [x, u_std, fc1cAffPos, fc1cMkSlabPt, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, ⟨x, hx_S, rfl⟩, ?_⟩
      rw [hg1_inv_proj x hx_S, hGtilde_pos x hx_pos, haff_x]
      dsimp [F_std]; rw [hΨ_ustd]

  
  let S_minus : Set Torus3 := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)}
  let S_plus : Set Torus3 := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)}
  have hSminus_sub_P1 : S_minus ⊆ P₁ := by
    rintro _ ⟨x, ⟨hc, hx0⟩, rfl⟩
    exact ⟨x, ⟨hc, by rw [hx0]; norm_num⟩, rfl⟩
  have hSplus_sub_P1 : S_plus ⊆ P₁ := by
    rintro _ ⟨x, ⟨hc, hx0⟩, rfl⟩
    exact ⟨x, ⟨hc, by rw [hx0]; norm_num⟩, rfl⟩

  have hImg_g1inv_minus : g₁_slab_inv '' S_minus = T_minus_img := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, ⟨hc, hx0⟩, rfl⟩, rfl⟩
      have hx_neg : x ∈ B_slab_neg := by
        rcases abs_le.mp (hc 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        intro i; fin_cases i <;> simp [hx0, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inl hx_neg
      rw [hg1_inv_proj x hx_S, hGtilde_neg x hx_neg]
      have haff_x : fc1cAffNeg x = fc1cMkSlabPt 1 (x 1, x 2) := by
        ext i; fin_cases i <;> simp [fc1cAffNeg, fc1cMkSlabPt, hx0, BraidClosure.mkR3]; ring
      rw [haff_x]
      obtain ⟨u, m, hq⟩ := hStarCoverAll (x 1, x 2)
      have hΨ_lid : Ψ_per false (fc1cMkSlabPt 1 (x 1, x 2)) ∈
          fc1cLocalLidSet K' σ'_side vMap u false := by
        have ht : (fc1cMkSlabPt 1 (x 1, x 2)) 0 ∈ Set.Icc (0 : ℝ) 1 := by
          simp [fc1cMkSlabPt, hMkR3_0]
        have hyz : ((fc1cMkSlabPt 1 (x 1, x 2)) 1, (fc1cMkSlabPt 1 (x 1, x 2)) 2) = (x 1, x 2) := by
          ext <;> simp [fc1cMkSlabPt, hMkR3_1, hMkR3_2]
        rw [hΨ_per_eq false _ u m ht (hyz ▸ hq), ← (hCup u false).2.2.2.2.2.2.2.1]
        exact ⟨fc1cMkSlabPt 1 (fc1tAddZ2 (x 1, x 2) (-m.1, -m.2)),
          ⟨by simp [fc1cMkSlabPt, hMkR3_0],
           by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2, hyz] using hq⟩,
          by simp [fc1cMkSlabPt, hMkR3_0, hMkR3_1, hMkR3_2]⟩
      change F_std false (fc1cMkSlabPt 1 (x 1, x 2)) ∈ fc1tDualLidSet K' ι_K' σ'_side vMap false
      rw [hLid_decomp false]
      exact Set.mem_iUnion.mpr ⟨u, _, hΨ_lid, rfl⟩
    · intro hw
      change w ∈ fc1tDualLidSet K' ι_K' σ'_side vMap false at hw
      rw [hLid_decomp false] at hw
      obtain ⟨u, z, hz_lid, rfl⟩ := Set.mem_iUnion.mp hw
      rw [← (hCup u false).2.2.2.2.2.2.2.1] at hz_lid
      obtain ⟨y₀, ⟨hy0_1, hy0_q⟩, rfl⟩ := hz_lid
      let k₁ : ℤ := Int.floor (y₀ 1 + 1 / 2)
      let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
      let q : ℝ × ℝ := (y₀ 1 - (k₁ : ℝ), y₀ 2 - (k₂ : ℝ))
      have hq1_abs : |q.1| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [q, k₁]; linarith [Int.floor_le (y₀ 1 + 1 / 2)],
         by dsimp [q, k₁]; linarith [Int.lt_floor_add_one (y₀ 1 + 1 / 2)]⟩
      have hq2_abs : |q.2| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [q, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
         by dsimp [q, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
      let x : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) q.1 q.2
      have hx_Sminus : torus3Proj x ∈ S_minus := by
        refine ⟨x, ⟨fun i => ?_, hMkR3_0 _ _ _⟩, rfl⟩
        fin_cases i
        · simp [x, hMkR3_0]; norm_num
        · simpa [x, hMkR3_1] using hq1_abs
        · simpa [x, hMkR3_2] using hq2_abs
      have hx_neg : x ∈ B_slab_neg := by
        rcases abs_le.mp hq1_abs with ⟨hq1a, hq1b⟩
        rcases abs_le.mp hq2_abs with ⟨hq2a, hq2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inl hx_neg
      refine ⟨torus3Proj x, hx_Sminus, ?_⟩
      rw [hg1_inv_proj x hx_S, hGtilde_neg x hx_neg]
      have haff_x : fc1cAffNeg x = fc1cMkSlabPt 1 q := by
        ext i; fin_cases i <;> simp [x, fc1cAffNeg, fc1cMkSlabPt, BraidClosure.mkR3]; ring
      rw [haff_x]; dsimp [F_std]; congr 1
      have hq_shift : fc1tAddZ2 q (k₁, k₂) = (y₀ 1, y₀ 2) := by ext <;> simp [q, fc1tAddZ2]
      have ht : (fc1cMkSlabPt 1 q) 0 ∈ Set.Icc (0 : ℝ) 1 := by simp [fc1cMkSlabPt, hMkR3_0]
      have hyz : ((fc1cMkSlabPt 1 q) 1, (fc1cMkSlabPt 1 q) 2) = q := by
        ext <;> simp [fc1cMkSlabPt, hMkR3_1, hMkR3_2]
      rw [hΨ_per_eq false (fc1cMkSlabPt 1 q) u (-k₁, -k₂) ht (by simpa [hyz, hq_shift] using hy0_q)]
      have h0 : (fc1cMkSlabPt 1 q) 0 = y₀ 0 := by rw [hy0_1]; exact hMkR3_0 1 q.1 q.2
      have h12 : fc1tAddZ2 ((fc1cMkSlabPt 1 q) 1, (fc1cMkSlabPt 1 q) 2) (-(-k₁), -(-k₂)) =
          (y₀ 1, y₀ 2) := by simpa [hyz] using hq_shift
      rw [h0, h12, hR3_eta]

  have hImg_g1inv_plus : g₁_slab_inv '' S_plus = T_plus_img := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, ⟨hc, hx0⟩, rfl⟩, rfl⟩
      have hx_pos : x ∈ B_slab_pos := by
        rcases abs_le.mp (hc 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        intro i; fin_cases i
        · simp [hx0, hMkR3_0]; norm_num
        · simp [hMkR3_1]; exact ⟨by linarith, by linarith⟩
        · simp [hMkR3_2]; exact ⟨by linarith, by linarith⟩
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inr hx_pos
      rw [hg1_inv_proj x hx_S, hGtilde_pos x hx_pos]
      have haff_x : fc1cAffPos x = fc1cMkSlabPt 1 (x 1, x 2) := by
        ext i; fin_cases i <;> simp [fc1cAffPos, fc1cMkSlabPt, hx0, BraidClosure.mkR3]; ring
      rw [haff_x]
      obtain ⟨u, m, hq⟩ := hStarCoverAll (x 1, x 2)
      have hΨ_lid : Ψ_per true (fc1cMkSlabPt 1 (x 1, x 2)) ∈
          fc1cLocalLidSet K' σ'_side vMap u true := by
        have ht : (fc1cMkSlabPt 1 (x 1, x 2)) 0 ∈ Set.Icc (0 : ℝ) 1 := by
          simp [fc1cMkSlabPt, hMkR3_0]
        have hyz : ((fc1cMkSlabPt 1 (x 1, x 2)) 1, (fc1cMkSlabPt 1 (x 1, x 2)) 2) = (x 1, x 2) := by
          ext <;> simp [fc1cMkSlabPt, hMkR3_1, hMkR3_2]
        rw [hΨ_per_eq true _ u m ht (hyz ▸ hq), ← (hCup u true).2.2.2.2.2.2.2.1]
        exact ⟨fc1cMkSlabPt 1 (fc1tAddZ2 (x 1, x 2) (-m.1, -m.2)),
          ⟨by simp [fc1cMkSlabPt, hMkR3_0],
           by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2, hyz] using hq⟩,
          by simp [fc1cMkSlabPt, hMkR3_0, hMkR3_1, hMkR3_2]⟩
      change F_std true (fc1cMkSlabPt 1 (x 1, x 2)) ∈ fc1tDualLidSet K' ι_K' σ'_side vMap true
      rw [hLid_decomp true]
      exact Set.mem_iUnion.mpr ⟨u, _, hΨ_lid, rfl⟩
    · intro hw
      change w ∈ fc1tDualLidSet K' ι_K' σ'_side vMap true at hw
      rw [hLid_decomp true] at hw
      obtain ⟨u, z, hz_lid, rfl⟩ := Set.mem_iUnion.mp hw
      rw [← (hCup u true).2.2.2.2.2.2.2.1] at hz_lid
      obtain ⟨y₀, ⟨hy0_1, hy0_q⟩, rfl⟩ := hz_lid
      let k₁ : ℤ := Int.floor (y₀ 1 + 1 / 2)
      let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
      let q : ℝ × ℝ := (y₀ 1 - (k₁ : ℝ), y₀ 2 - (k₂ : ℝ))
      have hq1_abs : |q.1| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [q, k₁]; linarith [Int.floor_le (y₀ 1 + 1 / 2)],
         by dsimp [q, k₁]; linarith [Int.lt_floor_add_one (y₀ 1 + 1 / 2)]⟩
      have hq2_abs : |q.2| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [q, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
         by dsimp [q, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
      let x : R3 := BraidClosure.mkR3 (1 / 8 : ℝ) q.1 q.2
      have hx_Splus : torus3Proj x ∈ S_plus := by
        refine ⟨x, ⟨fun i => ?_, hMkR3_0 _ _ _⟩, rfl⟩
        fin_cases i
        · simp [x, hMkR3_0]; norm_num
        · simpa [x, hMkR3_1] using hq1_abs
        · simpa [x, hMkR3_2] using hq2_abs
      have hx_pos : x ∈ B_slab_pos := by
        rcases abs_le.mp hq1_abs with ⟨hq1a, hq1b⟩
        rcases abs_le.mp hq2_abs with ⟨hq2a, hq2b⟩
        intro i; fin_cases i
        · simp [x, hMkR3_0]; norm_num
        · simp [x, hMkR3_1]; exact ⟨by linarith, by linarith⟩
        · simp [x, hMkR3_2]; exact ⟨by linarith, by linarith⟩
      have hx_S : x ∈ S_slab := by rw [hS_slab_eq]; exact Or.inr hx_pos
      refine ⟨torus3Proj x, hx_Splus, ?_⟩
      rw [hg1_inv_proj x hx_S, hGtilde_pos x hx_pos]
      have haff_x : fc1cAffPos x = fc1cMkSlabPt 1 q := by
        ext i; fin_cases i <;> simp [x, fc1cAffPos, fc1cMkSlabPt, BraidClosure.mkR3]; ring
      rw [haff_x]; dsimp [F_std]; congr 1
      have hq_shift : fc1tAddZ2 q (k₁, k₂) = (y₀ 1, y₀ 2) := by ext <;> simp [q, fc1tAddZ2]
      have ht : (fc1cMkSlabPt 1 q) 0 ∈ Set.Icc (0 : ℝ) 1 := by simp [fc1cMkSlabPt, hMkR3_0]
      have hyz : ((fc1cMkSlabPt 1 q) 1, (fc1cMkSlabPt 1 q) 2) = q := by
        ext <;> simp [fc1cMkSlabPt, hMkR3_1, hMkR3_2]
      rw [hΨ_per_eq true (fc1cMkSlabPt 1 q) u (-k₁, -k₂) ht (by simpa [hyz, hq_shift] using hy0_q)]
      have h0 : (fc1cMkSlabPt 1 q) 0 = y₀ 0 := by rw [hy0_1]; exact hMkR3_0 1 q.1 q.2
      have h12 : fc1tAddZ2 ((fc1cMkSlabPt 1 q) 1, (fc1cMkSlabPt 1 q) 2) (-(-k₁), -(-k₂)) =
          (y₀ 1, y₀ 2) := by simpa [hyz] using hq_shift
      rw [h0, h12, hR3_eta]

  
  have hTriVertsSmall : ∀ (τ : CombTri N₂), τ ∈ tris₂ → ∀ (m : ℤ × ℤ)
      (p : ℝ × ℝ), p ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) →
      ∀ (q : ℝ × ℝ), q ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) →
        |(p - q).1| < 1 / 3 ∧ |(p - q).2| < 1 / 3 := by
    intro τ hτ m p hp q hq
    obtain ⟨h12_1, h12_2, h13_1, h13_2, h23_1, h23_2, _⟩ := hPerGeom.2.2.2.2.1 τ hτ
    let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    let T := fc1tLiftTri2D pFund sh₁ sh₂ τ m
    have hd12 : T.2.1 - T.1 = T₀.2.1 - T₀.1 := by
      ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
    have hd13 : T.2.2 - T.1 = T₀.2.2 - T₀.1 := by
      ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
    have hd23 : T.2.2 - T.2.1 = T₀.2.2 - T₀.2.1 := by
      ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · simp
    · have hneg : T.1 - T.2.1 = -(T₀.2.1 - T₀.1) := by rw [← hd12]; abel
      rw [hneg]; simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]; exact ⟨h12_1, h12_2⟩
    · have hneg : T.1 - T.2.2 = -(T₀.2.2 - T₀.1) := by rw [← hd13]; abel
      rw [hneg]; simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]; exact ⟨h13_1, h13_2⟩
    · rw [hd12]; exact ⟨h12_1, h12_2⟩
    · simp
    · have hneg : T.2.1 - T.2.2 = -(T₀.2.2 - T₀.2.1) := by rw [← hd23]; abel
      rw [hneg]; simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]; exact ⟨h23_1, h23_2⟩
    · rw [hd13]; exact ⟨h13_1, h13_2⟩
    · rw [hd23]; exact ⟨h23_1, h23_2⟩
    · simp

  have hRelShiftUniq : ∀ (a b : Fin N₂) (da db ea eb : ℤ × ℤ),
      |(fc1tAddZ2 (pFund b) db - fc1tAddZ2 (pFund a) da).1| < 1 / 3 →
      |(fc1tAddZ2 (pFund b) db - fc1tAddZ2 (pFund a) da).2| < 1 / 3 →
      |(fc1tAddZ2 (pFund b) eb - fc1tAddZ2 (pFund a) ea).1| < 1 / 3 →
      |(fc1tAddZ2 (pFund b) eb - fc1tAddZ2 (pFund a) ea).2| < 1 / 3 →
      db.1 - da.1 = eb.1 - ea.1 ∧ db.2 - da.2 = eb.2 - ea.2 := by
    intro a b da db ea eb h1 h2 h3 h4
    have heq1 : (((db.1 - da.1) - (eb.1 - ea.1) : ℤ) : ℝ) =
        (fc1tAddZ2 (pFund b) db - fc1tAddZ2 (pFund a) da).1 -
        (fc1tAddZ2 (pFund b) eb - fc1tAddZ2 (pFund a) ea).1 := by
      push_cast; simp [fc1tAddZ2]; ring
    have heq2 : (((db.2 - da.2) - (eb.2 - ea.2) : ℤ) : ℝ) =
        (fc1tAddZ2 (pFund b) db - fc1tAddZ2 (pFund a) da).2 -
        (fc1tAddZ2 (pFund b) eb - fc1tAddZ2 (pFund a) ea).2 := by
      push_cast; simp [fc1tAddZ2]; ring
    rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
    rcases abs_lt.mp h3 with ⟨h3a, h3b⟩
    rcases abs_lt.mp h4 with ⟨h4a, h4b⟩
    have hlo1 : (-1 : ℝ) < (((db.1 - da.1) - (eb.1 - ea.1) : ℤ) : ℝ) := by linarith
    have hhi1 : (((db.1 - da.1) - (eb.1 - ea.1) : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hlo2 : (-1 : ℝ) < (((db.2 - da.2) - (eb.2 - ea.2) : ℤ) : ℝ) := by linarith
    have hhi2 : (((db.2 - da.2) - (eb.2 - ea.2) : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hzlo1 : (-1 : ℤ) < (db.1 - da.1) - (eb.1 - ea.1) := by exact_mod_cast hlo1
    have hzhi1 : (db.1 - da.1) - (eb.1 - ea.1) < (1 : ℤ) := by exact_mod_cast hhi1
    have hzlo2 : (-1 : ℤ) < (db.2 - da.2) - (eb.2 - ea.2) := by exact_mod_cast hlo2
    have hzhi2 : (db.2 - da.2) - (eb.2 - ea.2) < (1 : ℤ) := by exact_mod_cast hhi2
    exact ⟨by omega, by omega⟩

  have hCoreDiffZ2 : ∀ (u₁ u₂ : Fin N₂) (q'₁ q'₂ : ℝ × ℝ) (b₁ b₂ : Bool),
      q'₁ ∈ DOf u₁ → q'₂ ∈ DOf u₂ →
      Ψ_cup u₁ b₁ (fc1cMkSlabPt 0 q'₁) = Ψ_cup u₂ b₂ (fc1cMkSlabPt 0 q'₂) →
      ∃ Δ : ℤ × ℤ, q'₁ = fc1tAddZ2 q'₂ Δ := by
    intro u₁ u₂ q'₁ q'₂ b₁ b₂ hq₁ hq₂ hEq
    have hQlen₁ : (QOf u₁).length = (usOf u₁).length := (hFanProps u₁).2.2.2.1
    have hQlen₂ : (QOf u₂).length = (usOf u₂).length := (hFanProps u₂).2.2.2.1
    obtain ⟨i₁, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hq₁_eq⟩ := hStarBaryDecomp u₁ q'₁ hq₁
    obtain ⟨i₂, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, hq₂_eq⟩ := hStarBaryDecomp u₂ q'₂ hq₂
    have hCore₁ := (hCup u₁ b₁).2.2.2.2.2.2.2.2.1 i₁
      (Nat.lt_of_lt_of_eq i₁.isLt hQlen₁.symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hQlen₁.symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (hq₁_eq ▸ hq₁)
    have hCore₂ := (hCup u₂ b₂).2.2.2.2.2.2.2.2.1 i₂
      (Nat.lt_of_lt_of_eq i₂.isLt hQlen₂.symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hQlen₂.symm)
      β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ_sum (hq₂_eq ▸ hq₂)
    rw [← hq₁_eq] at hCore₁
    rw [← hq₂_eq] at hCore₂
    have hVecEq :
        α₀ • simpBarycenter K'.n {vMap u₁} +
        α₁ • simpBarycenter K'.n {vMap ((usOf u₁)[i₁.val]'i₁.isLt)} +
        α₂ • simpBarycenter K'.n
          {vMap ((usOf u₁)[(i₁.val + 1) % (usOf u₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)))} =
        β₀ • simpBarycenter K'.n {vMap u₂} +
        β₁ • simpBarycenter K'.n {vMap ((usOf u₂)[i₂.val]'i₂.isLt)} +
        β₂ • simpBarycenter K'.n
          {vMap ((usOf u₂)[(i₂.val + 1) % (usOf u₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)))} :=
      hCore₁.symm.trans (hEq.trans hCore₂)
    let next₁ : Fin (usOf u₁).length := ⟨(i₁.val + 1) % (usOf u₁).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)⟩
    let next₂ : Fin (usOf u₂).length := ⟨(i₂.val + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)⟩
    let a₁ : Fin 3 → Fin N₂ := ![u₁, (usOf u₁)[i₁.val]'i₁.isLt, (usOf u₁)[next₁.val]'next₁.isLt]
    let a₂ : Fin 3 → Fin N₂ := ![u₂, (usOf u₂)[i₂.val]'i₂.isLt, (usOf u₂)[next₂.val]'next₂.isLt]
    let d₁ : Fin 3 → ℤ × ℤ := ![(0, 0), shOf u₁ i₁, shOf u₁ next₁]
    let d₂ : Fin 3 → ℤ × ℤ := ![(0, 0), shOf u₂ i₂, shOf u₂ next₂]
    let w₁ : Fin 3 → ℝ := ![α₀, α₁, α₂]
    let w₂ : Fin 3 → ℝ := ![β₀, β₁, β₂]
    let V₁ : Fin 3 → ℝ × ℝ := fun r => fc1tAddZ2 (pFund (a₁ r)) (d₁ r)
    let V₂ : Fin 3 → ℝ × ℝ := fun s => fc1tAddZ2 (pFund (a₂ s)) (d₂ s)
    have hInj_a : ∀ (u : Fin N₂) (idx : Fin (usOf u).length),
        Function.Injective (![u, (usOf u)[idx.val]'idx.isLt,
          (usOf u)[(idx.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))] : Fin 3 → Fin N₂) := by
      intro u idx r s hrs
      have hk := (hFanProps u).1
      have hnd := (hFanProps u).2.1
      have hnot := (hFanProps u).2.2.1
      have hne_adj : idx.val ≠ (idx.val + 1) % (usOf u).length := by
        by_cases hl : idx.val + 1 = (usOf u).length
        · rw [hl, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hNotEqMem : ∀ {α : Type} {a b : α} {L : List α}, a ∉ L → b ∈ L → a ≠ b :=
        fun hna hb h => hna (h ▸ hb)
      fin_cases r <;> fin_cases s
      · rfl
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs.symm
      · rfl
      · exfalso; dsimp at hrs; exact hne_adj ((List.Nodup.getElem_inj_iff hnd).mp hrs)
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs.symm
      · exfalso; dsimp at hrs; exact hne_adj ((List.Nodup.getElem_inj_iff hnd).mp hrs.symm)
      · rfl
    have hInj_a1 : Function.Injective a₁ := hInj_a u₁ i₁
    have hInj_a2 : Function.Injective a₂ := hInj_a u₂ i₂
    have hSmall₁ : ∀ r s : Fin 3, |(V₁ r - V₁ s).1| < 1 / 3 ∧ |(V₁ r - V₁ s).2| < 1 / 3 := by
      obtain ⟨_, _, _, τ₁, hτ₁, μ₁, _, hverts₁⟩ :=
        (hFanProps u₁).2.2.2.2.2.1 i₁
          (Nat.lt_of_lt_of_eq i₁.isLt hQlen₁.symm)
          (Nat.lt_of_lt_of_eq next₁.isLt hQlen₁.symm)
      have hV1_in : ∀ r : Fin 3, V₁ r ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ₁ μ₁) := by
        intro r; rw [hverts₁]
        fin_cases r
        · left; exact hAddZ2_zero _
        · right; left; simp [V₁, a₁, d₁]
        · right; right; simp [V₁, a₁, d₁, next₁]
      exact fun r s => hTriVertsSmall τ₁ hτ₁ μ₁ (V₁ r) (hV1_in r) (V₁ s) (hV1_in s)
    have hSmall₂ : ∀ r s : Fin 3, |(V₂ r - V₂ s).1| < 1 / 3 ∧ |(V₂ r - V₂ s).2| < 1 / 3 := by
      obtain ⟨_, _, _, τ₂, hτ₂, μ₂, _, hverts₂⟩ :=
        (hFanProps u₂).2.2.2.2.2.1 i₂
          (Nat.lt_of_lt_of_eq i₂.isLt hQlen₂.symm)
          (Nat.lt_of_lt_of_eq next₂.isLt hQlen₂.symm)
      have hV2_in : ∀ r : Fin 3, V₂ r ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ₂ μ₂) := by
        intro r; rw [hverts₂]
        fin_cases r
        · left; exact hAddZ2_zero _
        · right; left; simp [V₂, a₂, d₂]
        · right; right; simp [V₂, a₂, d₂, next₂]
      exact fun r s => hTriVertsSmall τ₂ hτ₂ μ₂ (V₂ r) (hV2_in r) (V₂ s) (hV2_in s)
    have hEvalAt : ∀ u : Fin N₂,
        (∑ r : Fin 3, if u = a₁ r then w₁ r else 0) =
        (∑ s : Fin 3, if u = a₂ s then w₂ s else 0) := by
      intro u
      have hTermEq : ∀ (x : Fin N₂) (c : ℝ),
          (c • simpBarycenter K'.n {vMap x}) (vMap u) = if u = x then c else 0 := by
        intro x c
        unfold simpBarycenter
        by_cases hux : u = x
        · subst hux; simp
        · have hvne : vMap u ≠ vMap x := fun h => hux (hTwoSided.2.2.1 h)
          simp [hux, hvne]
      have hval := congrFun hVecEq (vMap u)
      simp only [Pi.add_apply] at hval
      rw [hTermEq, hTermEq, hTermEq, hTermEq, hTermEq, hTermEq] at hval
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [a₁, a₂, w₁, w₂, next₁, next₂]
      exact hval
    have hw1_nn : ∀ r : Fin 3, 0 ≤ w₁ r := by intro r; fin_cases r <;> assumption
    have hw2_nn : ∀ s : Fin 3, 0 ≤ w₂ s := by intro s; fin_cases s <;> assumption
    have hw1_pos_ex : ∃ r₀ : Fin 3, 0 < w₁ r₀ := by
      by_contra! hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      dsimp [w₁] at h0 h1 h2
      linarith
    obtain ⟨r₀, hr₀_pos⟩ := hw1_pos_ex
    have hLhs_at : ∀ r : Fin 3,
        (∑ r' : Fin 3, if a₁ r = a₁ r' then w₁ r' else 0) = w₁ r := by
      intro r
      simp only [hInj_a1.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hRhs_at : ∀ s : Fin 3,
        (∑ s' : Fin 3, if a₂ s = a₂ s' then w₂ s' else 0) = w₂ s := by
      intro s
      simp only [hInj_a2.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hr₀_sum_pos : 0 < ∑ s : Fin 3, if a₁ r₀ = a₂ s then w₂ s else 0 := by
      rw [← hEvalAt (a₁ r₀), hLhs_at r₀]
      exact hr₀_pos
    have hs₀_ex : ∃ s₀ : Fin 3, a₁ r₀ = a₂ s₀ := by
      by_contra! hno
      simp only [hno, ↓reduceIte, Finset.sum_const_zero] at hr₀_sum_pos
      linarith
    obtain ⟨s₀, hs₀_eq⟩ := hs₀_ex
    let Δ : ℤ × ℤ := ((d₁ r₀).1 - (d₂ s₀).1, (d₁ r₀).2 - (d₂ s₀).2)
    have hTermMatch : ∀ r : Fin 3,
        w₁ r • V₁ r = ∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • fc1tAddZ2 (V₂ s) Δ := by
      intro r
      by_cases hmatch : ∃ s₁ : Fin 3, a₁ r = a₂ s₁
      · obtain ⟨s₁, hs₁⟩ := hmatch
        have hw_eq : w₁ r = w₂ s₁ := by
          have he := hEvalAt (a₁ r)
          rw [hLhs_at r, hs₁, hRhs_at s₁] at he
          exact he
        have hrhs_collapse :
            (∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • fc1tAddZ2 (V₂ s) Δ) =
            w₂ s₁ • fc1tAddZ2 (V₂ s₁) Δ := by
          have hiff : ∀ s : Fin 3, (a₁ r = a₂ s) ↔ (s₁ = s) := by
            intro s; rw [hs₁]; exact hInj_a2.eq_iff
          simp only [hiff]
          rw [Fin.sum_univ_three]
          fin_cases s₁ <;> simp
        rw [hrhs_collapse, hw_eq]
        congr 1
        have hsm1 := hSmall₁ r r₀
        have hsm2 := hSmall₂ s₁ s₀
        dsimp [V₁, V₂] at hsm1 hsm2 ⊢
        rw [hs₀_eq, hs₁] at hsm1
        rw [hs₁]
        obtain ⟨hd1, hd2⟩ := hRelShiftUniq (a₂ s₀) (a₂ s₁) (d₁ r₀) (d₁ r) (d₂ s₀) (d₂ s₁)
          hsm1.1 hsm1.2 hsm2.1 hsm2.2
        rw [hAddZ2_add]
        congr 1
        dsimp [Δ]; ext <;> omega
      · simp only [not_exists] at hmatch
        have hw_zero : w₁ r = 0 := by
          have he := hEvalAt (a₁ r)
          rw [hLhs_at r] at he
          simp only [hmatch, ↓reduceIte, Finset.sum_const_zero] at he
          exact he
        simp only [hw_zero, zero_smul, hmatch, ↓reduceIte, Finset.sum_const_zero]
    have hWeightSwap : ∀ s : Fin 3,
        (∑ r : Fin 3, if a₁ r = a₂ s then w₂ s else 0) = w₂ s := by
      intro s
      by_cases hmatch : ∃ r₁ : Fin 3, a₁ r₁ = a₂ s
      · obtain ⟨r₁, hr₁⟩ := hmatch
        have hiff : ∀ r : Fin 3, (a₁ r = a₂ s) ↔ (r = r₁) := by
          intro r; rw [← hr₁]; exact hInj_a1.eq_iff
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [not_exists] at hmatch
        have hw2_zero : w₂ s = 0 := by
          have he := (hEvalAt (a₂ s)).symm
          rw [hRhs_at s] at he
          have hsymm : ∀ r : Fin 3, a₂ s ≠ a₁ r := fun r h => hmatch r h.symm
          simp only [hsymm, ↓reduceIte, Finset.sum_const_zero] at he
          exact he
        simp only [hmatch, ↓reduceIte, Finset.sum_const_zero, hw2_zero]
    refine ⟨Δ, ?_⟩
    have hq₁_sum : q'₁ = ∑ r : Fin 3, w₁ r • V₁ r := by
      rw [hq₁_eq, Fin.sum_univ_three]
      have hV0 : V₁ 0 = pFund u₁ := hAddZ2_zero _
      have hV1 : V₁ 1 = (QOf u₁)[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hQlen₁.symm) := by
        simp [V₁, a₁, d₁, QOf]
      have hV2 : V₁ 2 = (QOf u₁)[(i₁.val + 1) % (usOf u₁).length]'
          (Nat.lt_of_lt_of_eq next₁.isLt hQlen₁.symm) := by
        simp [V₁, a₁, d₁, next₁, QOf]
      rw [hV0, hV1, hV2]
      simp [w₁, add_assoc]
    have hq₂_sum : q'₂ = ∑ s : Fin 3, w₂ s • V₂ s := by
      rw [hq₂_eq, Fin.sum_univ_three]
      have hV0 : V₂ 0 = pFund u₂ := hAddZ2_zero _
      have hV1 : V₂ 1 = (QOf u₂)[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hQlen₂.symm) := by
        simp [V₂, a₂, d₂, QOf]
      have hV2 : V₂ 2 = (QOf u₂)[(i₂.val + 1) % (usOf u₂).length]'
          (Nat.lt_of_lt_of_eq next₂.isLt hQlen₂.symm) := by
        simp [V₂, a₂, d₂, next₂, QOf]
      rw [hV0, hV1, hV2]
      simp [w₂, add_assoc]
    have hSumShift :
        (∑ s : Fin 3, w₂ s • fc1tAddZ2 (V₂ s) Δ) = fc1tAddZ2 (∑ s : Fin 3, w₂ s • V₂ s) Δ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [w₂]
      ext
      · simp only [fc1tAddZ2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc β₀ * ((V₂ 0).1 + ↑Δ.1) + β₁ * ((V₂ 1).1 + ↑Δ.1) + β₂ * ((V₂ 2).1 + ↑Δ.1)
            = β₀ * (V₂ 0).1 + β₁ * (V₂ 1).1 + β₂ * (V₂ 2).1 + (β₀ + β₁ + β₂) * ↑Δ.1 := by ring
          _ = β₀ * (V₂ 0).1 + β₁ * (V₂ 1).1 + β₂ * (V₂ 2).1 + ↑Δ.1 := by rw [hβ_sum]; ring
      · simp only [fc1tAddZ2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc β₀ * ((V₂ 0).2 + ↑Δ.2) + β₁ * ((V₂ 1).2 + ↑Δ.2) + β₂ * ((V₂ 2).2 + ↑Δ.2)
            = β₀ * (V₂ 0).2 + β₁ * (V₂ 1).2 + β₂ * (V₂ 2).2 + (β₀ + β₁ + β₂) * ↑Δ.2 := by ring
          _ = β₀ * (V₂ 0).2 + β₁ * (V₂ 1).2 + β₂ * (V₂ 2).2 + ↑Δ.2 := by rw [hβ_sum]; ring
    calc q'₁ = ∑ r : Fin 3, w₁ r • V₁ r := hq₁_sum
      _ = ∑ r : Fin 3, ∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • fc1tAddZ2 (V₂ s) Δ := by
            refine Finset.sum_congr rfl (fun r _ => hTermMatch r)
      _ = ∑ s : Fin 3, ∑ r : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • fc1tAddZ2 (V₂ s) Δ :=
            Finset.sum_comm
      _ = ∑ s : Fin 3, (∑ r : Fin 3, if a₁ r = a₂ s then w₂ s else 0) • fc1tAddZ2 (V₂ s) Δ := by
            refine Finset.sum_congr rfl (fun s _ => (Finset.sum_smul).symm)
      _ = ∑ s : Fin 3, w₂ s • fc1tAddZ2 (V₂ s) Δ := by
            refine Finset.sum_congr rfl (fun s _ => by rw [hWeightSwap s])
      _ = fc1tAddZ2 q'₂ Δ := by rw [hSumShift, hq₂_sum]

  have hInj_g1inv : Set.InjOn g₁_slab_inv P₁ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEqG
    rw [hg1_inv_proj x₁ hx₁, hg1_inv_proj x₂ hx₂] at hEqG
    have hDecompPt : ∀ x ∈ S_slab,
        ∃ (b : Bool) (y : R3),
          y ∈ fc1cBStd ∧
          G_tilde x = ι_K' (Ψ_per b y) ∧
          (y 1, y 2) = (x 1, x 2) ∧
          (if b then x ∈ B_slab_pos ∧ y 0 = (4 - 8 * x 0) / 3
           else x ∈ B_slab_neg ∧ y 0 = (4 + 8 * x 0) / 3) := by
      intro x hx
      rw [hS_slab_eq] at hx
      rcases hx with hx_neg | hx_pos
      · refine ⟨false, fc1cAffNeg x, hAffNeg_maps x hx_neg, hGtilde_neg x hx_neg, ?_, ?_⟩
        · ext <;> simp [fc1cAffNeg, hMkR3_1, hMkR3_2]
        · exact ⟨hx_neg, by simp [fc1cAffNeg, hMkR3_0]⟩
      · refine ⟨true, fc1cAffPos x, hAffPos_maps x hx_pos, hGtilde_pos x hx_pos, ?_, ?_⟩
        · ext <;> simp [fc1cAffPos, hMkR3_1, hMkR3_2]
        · exact ⟨hx_pos, by simp [fc1cAffPos, hMkR3_0]⟩
    obtain ⟨b₁, y₁, hy₁_std, hGx₁, hy₁_yz, hy₁_rel⟩ := hDecompPt x₁ hx₁
    obtain ⟨b₂, y₂, hy₂_std, hGx₂, hy₂_yz, hy₂_rel⟩ := hDecompPt x₂ hx₂
    rw [hGx₁, hGx₂] at hEqG
    have hy₁_t : y₁ 0 ∈ Set.Icc (0 : ℝ) 1 := by have := hy₁_std 0; simpa [hMkR3_0] using this
    have hy₂_t : y₂ 0 ∈ Set.Icc (0 : ℝ) 1 := by have := hy₂_std 0; simpa [hMkR3_0] using this
    have hz₁_carr : Ψ_per b₁ y₁ ∈ K'.carrier := by
      obtain ⟨u, hu⟩ := hΨ_per_mem_cup b₁ y₁ hy₁_t
      exact hCupSubCarrier u b₁ hu
    have hz₂_carr : Ψ_per b₂ y₂ ∈ K'.carrier := by
      obtain ⟨u, hu⟩ := hΨ_per_mem_cup b₂ y₂ hy₂_t
      exact hCupSubCarrier u b₂ hu
    have hz_eq : Ψ_per b₁ y₁ = Ψ_per b₂ y₂ := hTwoSided.2.1 hz₁_carr hz₂_carr hEqG
    obtain ⟨u₁, m₁, hq'₁⟩ := hStarCoverAll (y₁ 1, y₁ 2)
    obtain ⟨u₂, m₂, hq'₂⟩ := hStarCoverAll (y₂ 1, y₂ 2)
    let q'₁ := fc1tAddZ2 (y₁ 1, y₁ 2) (-m₁.1, -m₁.2)
    let q'₂ := fc1tAddZ2 (y₂ 1, y₂ 2) (-m₂.1, -m₂.2)
    have hCupEq : Ψ_cup u₁ b₁ (fc1cMkSlabPt (y₁ 0) q'₁) =
        Ψ_cup u₂ b₂ (fc1cMkSlabPt (y₂ 0) q'₂) := by
      rw [← hΨ_per_eq b₁ y₁ u₁ m₁ hy₁_t hq'₁, ← hΨ_per_eq b₂ y₂ u₂ m₂ hy₂_t hq'₂]
      exact hz_eq
    have hCyl₁ : fc1cMkSlabPt (y₁ 0) q'₁ ∈
        {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ DOf u₁} :=
      ⟨by simpa [fc1cMkSlabPt, hMkR3_0] using hy₁_t,
       by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2] using hq'₁⟩
    have hCyl₂ : fc1cMkSlabPt (y₂ 0) q'₂ ∈
        {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ DOf u₂} :=
      ⟨by simpa [fc1cMkSlabPt, hMkR3_0] using hy₂_t,
       by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2] using hq'₂⟩
    have hInv₁ := (hCup u₁ b₁).2.2.2.2.2.2.2.2.2.2 _ hCyl₁
    have hInv₂ := (hCup u₂ b₂).2.2.2.2.2.2.2.2.2.2 _ hCyl₂

    rcases eq_or_lt_of_le hy₁_t.1 with hy₁_zero | hy₁_pos
    · 
      have hy₁_0 : y₁ 0 = 0 := hy₁_zero.symm
      have hOutZero : ∀ w : Fin K'.n, w ∉ C'₁ →
          Ψ_cup u₂ b₂ (fc1cMkSlabPt (y₂ 0) q'₂) w = 0 := by
        rw [← hCupEq]
        exact hInv₁.2.1.mp (by simp [fc1cMkSlabPt, hMkR3_0, hy₁_0])
      have hy₂_0 : y₂ 0 = 0 := by
        have h := hInv₂.2.1.mpr hOutZero
        simpa [fc1cMkSlabPt, hMkR3_0] using h
      have hx₁_half : x₁ 0 = -(1 / 2 : ℝ) ∨ x₁ 0 = (1 / 2 : ℝ) := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₁_rel
        · left; linarith [hy₁_rel.2]
        · right; linarith [hy₁_rel.2]
      have hx₂_half : x₂ 0 = -(1 / 2 : ℝ) ∨ x₂ 0 = (1 / 2 : ℝ) := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₂_rel
        · left; linarith [hy₂_rel.2]
        · right; linarith [hy₂_rel.2]
      have hProj0 : (QuotientAddGroup.mk (x₁ 0) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (x₂ 0) := by
        rw [hAddCircleDiff]
        rcases hx₁_half with h1 | h1 <;> rcases hx₂_half with h2 | h2 <;> rw [h1, h2]
        · exact ⟨0, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      rw [hy₁_0, hy₂_0] at hCupEq
      obtain ⟨Δ, hq'_diff⟩ := hCoreDiffZ2 u₁ u₂ q'₁ q'₂ b₁ b₂ hq'₁ hq'₂ hCupEq
      have hyz_diff : (x₁ 1, x₁ 2) =
          fc1tAddZ2 (x₂ 1, x₂ 2) (Δ.1 + m₁.1 - m₂.1, Δ.2 + m₁.2 - m₂.2) := by
        rw [← hy₁_yz, ← hy₂_yz]
        have h1 : (y₁ 1, y₁ 2) = fc1tAddZ2 q'₁ m₁ := (hAddZ2_neg_cancel _ _).symm
        rw [h1, hq'_diff]
        dsimp [q'₂]
        rw [hAddZ2_add, hAddZ2_add]
        congr 1; ext <;> omega
      have hProj1 : (QuotientAddGroup.mk (x₁ 1) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (x₂ 1) := by
        rw [hAddCircleDiff]
        exact ⟨Δ.1 + m₁.1 - m₂.1, by have := congrArg Prod.fst hyz_diff; simp [fc1tAddZ2] at this; push_cast; linarith⟩
      have hProj2 : (QuotientAddGroup.mk (x₁ 2) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (x₂ 2) := by
        rw [hAddCircleDiff]
        exact ⟨Δ.2 + m₁.2 - m₂.2, by have := congrArg Prod.snd hyz_diff; simp [fc1tAddZ2] at this; push_cast; linarith⟩
      unfold torus3Proj
      rw [hProj0, hProj1, hProj2]
    · 
      have hPos₁ : 0 < (fc1cMkSlabPt (y₁ 0) q'₁) 0 := by simpa [fc1cMkSlabPt, hMkR3_0] using hy₁_pos
      obtain ⟨⟨w₀, hw₀_notC, hw₀_pos⟩, hw₀_sgn₁⟩ := hInv₁.2.2.1 hPos₁
      have hSgn₁ : σ'_side w₀ = (if b₁ then 1 else -1) := hw₀_sgn₁ w₀ hw₀_notC hw₀_pos
      have hy₂_pos : 0 < y₂ 0 := by
        rcases eq_or_lt_of_le hy₂_t.1 with hy₂_zero | hpos
        · exfalso
          have h0 : Ψ_cup u₂ b₂ (fc1cMkSlabPt (y₂ 0) q'₂) w₀ = 0 :=
            hInv₂.2.1.mp (by simp [fc1cMkSlabPt, hMkR3_0, hy₂_zero.symm]) w₀ hw₀_notC
          rw [← hCupEq] at h0
          linarith
        · exact hpos
      have hPos₂ : 0 < (fc1cMkSlabPt (y₂ 0) q'₂) 0 := by simpa [fc1cMkSlabPt, hMkR3_0] using hy₂_pos
      have hw₀_pos₂ : 0 < Ψ_cup u₂ b₂ (fc1cMkSlabPt (y₂ 0) q'₂) w₀ := hCupEq ▸ hw₀_pos
      have hSgn₂ : σ'_side w₀ = (if b₂ then 1 else -1) :=
        (hInv₂.2.2.1 hPos₂).2 w₀ hw₀_notC hw₀_pos₂
      have hb_eq : b₁ = b₂ := by
        have h := hSgn₁.symm.trans hSgn₂
        cases b₁ <;> cases b₂ <;> simp at h ⊢
      subst hb_eq
      have hz_tie : Ψ_cup u₁ b₁ (fc1cMkSlabPt (y₁ 0) q'₁) (vMap u₂) =
          Ψ_cup u₁ b₁ (fc1cMkSlabPt (y₁ 0) q'₁) (vMap u₁) := by
        apply le_antisymm
        · exact hInv₁.1 (vMap u₂)
        · rw [hCupEq]; exact hInv₂.1 (vMap u₁)
      have hSameT_and_Z2 : y₁ 0 = y₂ 0 ∧ ∃ k : ℤ × ℤ, (y₁ 1, y₁ 2) = fc1tAddZ2 (y₂ 1, y₂ 2) k := by
        by_cases hu_eq : u₂ = u₁
        · subst hu_eq
          have hinj := (hCup u₂ b₁).2.2.2.2.1 hCyl₁ hCyl₂ hCupEq
          have ht_eq : y₁ 0 = y₂ 0 := by
            have := congrArg (fun p : R3 => p 0) hinj
            simpa [fc1cMkSlabPt, hMkR3_0] using this
          have hq_eq : q'₁ = q'₂ := by
            ext
            · have := congrArg (fun p : R3 => p 1) hinj
              simpa [fc1cMkSlabPt, hMkR3_1] using this
            · have := congrArg (fun p : R3 => p 2) hinj
              simpa [fc1cMkSlabPt, hMkR3_2] using this
          refine ⟨ht_eq, ⟨(m₁.1 - m₂.1, m₁.2 - m₂.2), ?_⟩⟩
          have h1 : (y₁ 1, y₁ 2) = fc1tAddZ2 q'₁ m₁ := (hAddZ2_neg_cancel _ _).symm
          rw [h1, hq_eq]
          dsimp [q'₂]; rw [hAddZ2_add]; congr 1; ext <;> omega
        · obtain ⟨i, hi_u2, hq'₁_arc⟩ :=
            hInv₁.2.2.2 u₂ hu_eq hz_tie (hFanProps u₁).2.2.2.1
          have hq'₁_arc' : q'₁ ∈
              fc1cDualWallArc (pFund u₁) (QOf u₁)
                ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hFanProps u₁).2.2.2.1.symm⟩ := by
            simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2] using hq'₁_arc
          obtain ⟨hq''_in, hCupShift⟩ := hWallShiftCompat u₁ i b₁ (y₁ 0) hy₁_t q'₁ hq'₁_arc'
          subst hi_u2
          let q''₁ := fc1tAddZ2 q'₁ (-(shOf u₁ i).1, -(shOf u₁ i).2)
          have hCyl₁' : fc1cMkSlabPt (y₁ 0) q''₁ ∈
              {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ DOf ((usOf u₁)[i.val]'i.isLt)} :=
            ⟨by simpa [fc1cMkSlabPt, hMkR3_0] using hy₁_t,
             by simpa [fc1cMkSlabPt, hMkR3_1, hMkR3_2] using hq''_in⟩
          have hinj := (hCup ((usOf u₁)[i.val]'i.isLt) b₁).2.2.2.2.1 hCyl₁' hCyl₂
            (hCupShift.symm.trans hCupEq)
          have ht_eq : y₁ 0 = y₂ 0 := by
            have := congrArg (fun p : R3 => p 0) hinj
            simpa [fc1cMkSlabPt, hMkR3_0] using this
          have hq_eq : q''₁ = q'₂ := by
            ext
            · have := congrArg (fun p : R3 => p 1) hinj
              simpa [fc1cMkSlabPt, hMkR3_1] using this
            · have := congrArg (fun p : R3 => p 2) hinj
              simpa [fc1cMkSlabPt, hMkR3_2] using this
          refine ⟨ht_eq, ⟨(m₁.1 + (shOf u₁ i).1 - m₂.1, m₁.2 + (shOf u₁ i).2 - m₂.2), ?_⟩⟩
          have h1 : (y₁ 1, y₁ 2) = fc1tAddZ2 q'₁ m₁ := (hAddZ2_neg_cancel _ _).symm
          have h2 : q'₁ = fc1tAddZ2 q''₁ (shOf u₁ i) := by
            dsimp [q''₁]; rw [hAddZ2_neg_cancel]
          rw [h1, h2, hq_eq]
          dsimp [q'₂]; rw [hAddZ2_add, hAddZ2_add]; congr 1; ext <;> omega
      obtain ⟨ht_eq, ⟨k, hyz_k⟩⟩ := hSameT_and_Z2
      have hx0_eq : x₁ 0 = x₂ 0 := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₁_rel hy₂_rel <;>
          linarith [hy₁_rel.2, hy₂_rel.2]
      rw [hy₁_yz, hy₂_yz] at hyz_k
      have hProj1 : (QuotientAddGroup.mk (x₁ 1) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (x₂ 1) := by
        rw [hAddCircleDiff]
        exact ⟨k.1, by have := congrArg Prod.fst hyz_k; simp [fc1tAddZ2] at this; linarith⟩
      have hProj2 : (QuotientAddGroup.mk (x₁ 2) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (x₂ 2) := by
        rw [hAddCircleDiff]
        exact ⟨k.2, by have := congrArg Prod.snd hyz_k; simp [fc1tAddZ2] at this; linarith⟩
      unfold torus3Proj
      rw [hx0_eq, hProj1, hProj2]

  
  have hCompact_P1 : IsCompact P₁ := hCompact_S.image hCont_proj
  have : CompactSpace ↥P₁ := isCompact_iff_compactSpace.mp hCompact_P1
  let e_slab : ↥P₁ ≃ ↥X₁ :=
    Equiv.ofBijective
      (fun q => ⟨g₁_slab_inv q.1, hMaps_g1inv q.2⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInj_g1inv q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨w, hw⟩ =>
         let ⟨q, hq, hqw⟩ := hSurj_g1inv w hw
         ⟨⟨q, hq⟩, Subtype.ext hqw⟩⟩
  have hCont_eslab : Continuous ⇑e_slab := by
    have hDom : Continuous (P₁.domRestrict g₁_slab_inv) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_g1inv
    exact hDom.subtype_mk _
  let h_slab : ↥P₁ ≃ₜ ↥X₁ := hCont_eslab.homeoOfEquivCompactToT2
  let g₁_slab : (Fin n_amb → ℝ) → Torus3 := fun w =>
    if hw : w ∈ X₁ then (h_slab.symm ⟨w, hw⟩).1 else 0

  have hg1_left : ∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w := by
    intro w hw
    simp only [g₁_slab, hw, ↓reduceDIte]
    exact congrArg Subtype.val (h_slab.apply_symm_apply ⟨w, hw⟩)
  have hg1_right : ∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q := by
    intro q hq
    have hw : g₁_slab_inv q ∈ X₁ := hMaps_g1inv hq
    simp only [g₁_slab, hw, ↓reduceDIte]
    exact congrArg Subtype.val (h_slab.symm_apply_apply ⟨q, hq⟩)
  have hMaps_g1 : Set.MapsTo g₁_slab X₁ P₁ := by
    intro w hw
    simp only [g₁_slab, hw, ↓reduceDIte]
    exact (h_slab.symm ⟨w, hw⟩).2
  have hCont_g1 : ContinuousOn g₁_slab X₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : X₁.domRestrict g₁_slab = fun w : ↥X₁ => (h_slab.symm w).1 := by
      funext ⟨w, hw⟩
      change (if hw' : w ∈ X₁ then (h_slab.symm ⟨w, hw'⟩).1 else 0) = (h_slab.symm ⟨w, hw⟩).1
      simp only [hw, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp h_slab.continuous_symm

  have hImg_Tm : g₁_slab '' T_minus_img = S_minus := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hImg_g1inv_minus] at hw
      rcases hw with ⟨q₀, hq₀, rfl⟩
      rw [hg1_right q₀ (hSminus_sub_P1 hq₀)]
      exact hq₀
    · intro hq
      refine ⟨g₁_slab_inv q, ?_, hg1_right q (hSminus_sub_P1 hq)⟩
      rw [← hImg_g1inv_minus]
      exact ⟨q, hq, rfl⟩

  have hImg_Tp : g₁_slab '' T_plus_img = S_plus := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hImg_g1inv_plus] at hw
      rcases hw with ⟨q₀, hq₀, rfl⟩
      rw [hg1_right q₀ (hSplus_sub_P1 hq₀)]
      exact hq₀
    · intro hq
      refine ⟨g₁_slab_inv q, ?_, hg1_right q (hSplus_sub_P1 hq)⟩
      rw [← hImg_g1inv_plus]
      exact ⟨q, hq, rfl⟩

  exact ⟨g₁_slab, g₁_slab_inv, hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv,
    hg1_left, hg1_right, hImg_Tm, hImg_Tp, hPA_slab_neg, hPA_slab_pos⟩


theorem fc1_terminal_torus_cut_and_slab_charts : CombDisk2SquareParamProp →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        ¬ HasFC1CompressibleComp W₁₁ K ι_K X₀ →
        ∃ (M₁ : ZHCombMan3)
          (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (X₁ : Set (Fin W₁₁.n → ℝ))
          (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
          (f_minus₁ : Finset (Fin M₁.n))
          (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
          (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ)),
          let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
          let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
            (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
          let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
            (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
          IsFC1CombMan3 M₁ ∧
          IsPreconnected M₁.carrier ∧
          Set.InjOn ι₁ M₁.carrier ∧
          IsCompact X₁ ∧
          Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
          Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
          X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier ∧
          IsClosed T_minus ∧
          IsClosed T_plus ∧
          IsClosed B_in₁ ∧
          Disjoint T_minus T_plus ∧
          Disjoint T_minus B_in₁ ∧
          Disjoint T_plus B_in₁ ∧
          M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ ∧
          ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
          M₁.isBdryFace f_minus₁ ∧
          zhSimplexCarrier M₁.n f_minus₁ ⊆ B_in₁ ∧
          ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
            zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
              {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
          (∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
            ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
              A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
              ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
          X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) ∧
          ContinuousOn g₁_slab X₁ ∧
          ContinuousOn g₁_slab_inv P₁ ∧
          Set.MapsTo g₁_slab X₁ P₁ ∧
          Set.MapsTo g₁_slab_inv P₁ X₁ ∧
          (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) ∧
          (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) ∧
          g₁_slab '' (ι₁ '' T_minus) =
            torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} ∧
          g₁_slab '' (ι₁ '' T_plus) =
            torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} ∧
          IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) ∧
          IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) ∧
          (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
            ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
            γ 0 = γ 1 →
            Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X₁ →
            IsZHNullhomotopicLoopIn W₁₁.carrier γ →
            IsZHNullhomotopicLoopIn X₁ γ) :=
by
  intro hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
    hMan_W11 hBdry_W11 hPre_W11 ht0
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    K ι_K f_minus_K X₀ σ_side W_loop hState hIncomp
  obtain ⟨C₁, tris_ori, hSel⟩ :=
    fc1t_select_odd_crossing_torus_comp hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      K ι_K f_minus_K X₀ σ_side W_loop hState hIncomp
  have hOri : IsClosedOriSurf2 C₁.card tris_ori := hSel.2.2.2.2.2.1
  have hNodup : (tris_ori.map dTriFinset).Nodup := hSel.2.2.2.2.2.2.1
  have hChi :
      (C₁.card : ℤ) - ((combUndirEdges C₁.card tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 :=
    hSel.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N₂, tris₂, ι_surf, pFund, sh₁, sh₂, hRef, hPerGeom⟩ :=
    fc1t_torus_periodic_square_triangulation hDiskParam C₁.card tris_ori hOri hNodup hChi
  obtain ⟨K', ι_K', σ'_side, vMap, M₁, ι₁, T_minus, T_plus, B_in₁, f_minus₁,
      hTwoSided, hFC1_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_M1,
      hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
      hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
      hTm_eq, hTp_eq, hX1_incomp⟩ :=
    fc1t_pushforward_and_local_sd_rel_cut W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf
      hMan_W11 hBdry_W11 hPre_W11 ht0 hState hSel hRef
  obtain ⟨g₁_slab, g₁_slab_inv,
      hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv, hLeft_g1, hRight_g1,
      hImg_Tm_lid, hImg_Tp_lid, hPA_slab_neg, hPA_slab_pos⟩ :=
    fc1t_periodic_dual_cup_slab_charts hDiskParam W₁₁.n K' ι_K' σ'_side
      N₂ tris₂ vMap pFund sh₁ sh₂ hTwoSided hPerGeom
  have hImg_Tm :
      g₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
    rw [hTm_eq]
    exact hImg_Tm_lid
  have hImg_Tp :
      g₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} := by
    rw [hTp_eq]
    exact hImg_Tp_lid
  exact ⟨M₁, ι₁, fc1tDualBicollarSet K' ι_K' vMap,
    T_minus, T_plus, B_in₁, f_minus₁, g₁_slab, g₁_slab_inv,
    hFC1_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_M1,
    hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
    hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
    hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv, hLeft_g1, hRight_g1,
    hImg_Tm, hImg_Tp, hPA_slab_neg, hPA_slab_pos, hX1_incomp⟩


theorem fc1s_torus_slab_bridge : ∀ (W₁₁ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let ψ₀ : ℝ × wtTorus2 → Torus3 := fun uq => Φ₁₁ (g₁_slab_inv (fc1sSlabBeta uq))
      IsPreconnected M₁.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
      X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier →
      B_in₁ ⊆ M₁.carrier →
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      ContinuousOn g₁_slab X₁ →
      ContinuousOn g₁_slab_inv P₁ →
      Set.MapsTo g₁_slab X₁ P₁ →
      Set.MapsTo g₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) →
      (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) →
      g₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X₁ →
        IsZHNullhomotopicLoopIn W₁₁.carrier γ →
        IsZHNullhomotopicLoopIn X₁ γ) →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      X₁ ⊆ W₁₁.carrier ∧
      ι₁ '' M₁.carrier ⊆ W₁₁.carrier ∧
      (∃ β_inv : Torus3 → ℝ × wtTorus2,
        ContinuousOn β_inv P₁ ∧
        Set.MapsTo fc1sSlabBeta fc1sSlabDom P₁ ∧
        Set.MapsTo β_inv P₁ fc1sSlabDom ∧
        (∀ uq ∈ fc1sSlabDom, β_inv (fc1sSlabBeta uq) = uq) ∧
        (∀ p ∈ P₁, fc1sSlabBeta (β_inv p) = p) ∧
        fc1sSlabBeta '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_plus) ∧
        fc1sSlabBeta '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_minus)) ∧
      ContinuousOn ψ₀ fc1sSlabDom ∧
      Set.InjOn ψ₀ fc1sSlabDom ∧
      IsOpen (ψ₀ '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) ∧
      IsPreconnected ((Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) ∧
      (∀ w ∈ M₁.carrier, Φ₁₁ (ι₁ w) ∉ ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)) ∧
      (∀ β : ℝ → ℝ × wtTorus2,
        ContinuousOn β (Set.Icc (0 : ℝ) 1) →
        β 0 = β 1 →
        Set.MapsTo β (Set.Icc (0 : ℝ) 1) fc1sSlabDom →
        IsZHNullhomotopicLoopIn Set.univ (ψ₀ ∘ β) →
        IsZHNullhomotopicLoopIn fc1sSlabDom β) :=
by
  classical
  intro W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ g₁_slab g₁_slab_inv Φ₁₁ Φ₁₁_inv P₁ ψ₀
    hPre_M1 _hComp_X1 hDisj_X1 hUnion_M1 hBin1_sub hImg_Bin1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_Tm hImg_Tp hX1_incomp
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11

  
  let A_M : Set (Fin W₁₁.n → ℝ) := ι₁ '' M₁.carrier
  let A_tet : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)
  have hX1_sub : X₁ ⊆ W₁₁.carrier := by
    intro w hw
    rw [← hUnion_M1]
    exact Or.inl (Or.inl hw)
  have hAM_sub : A_M ⊆ W₁₁.carrier := by
    intro w hw
    rw [← hUnion_M1]
    exact Or.inl (Or.inr hw)
  have hAtet_sub : A_tet ⊆ W₁₁.carrier := by
    intro w hw
    rw [← hUnion_M1]
    exact Or.inr hw
  have hTm_inter : ι₁ '' T_minus ⊆ X₁ ∩ A_M := by
    dsimp [A_M]
    rw [hInter_X1M1]
    exact Set.image_mono Set.subset_union_left
  have hTp_inter : ι₁ '' T_plus ⊆ X₁ ∩ A_M := by
    dsimp [A_M]
    rw [hInter_X1M1]
    exact Set.image_mono Set.subset_union_right
  have hTm_X1 : ι₁ '' T_minus ⊆ X₁ := fun _ hw => (hTm_inter hw).1
  have hTm_AM : ι₁ '' T_minus ⊆ A_M := fun _ hw => (hTm_inter hw).2
  have hTp_X1 : ι₁ '' T_plus ⊆ X₁ := fun _ hw => (hTp_inter hw).1
  have hTp_AM : ι₁ '' T_plus ⊆ A_M := fun _ hw => (hTp_inter hw).2

  
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hq1_eq_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 :=
    fun k => (hq1_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
  have hq1_one : q1 (1 : ℝ) = 0 := by
    simpa using hq1_int 1
  have hq1_sub_one : ∀ a : ℝ, q1 (a - 1) = q1 a := by
    intro a
    change QuotientAddGroup.mk (a - 1) = q1 a
    rw [QuotientAddGroup.mk_sub]
    change q1 a - q1 1 = q1 a
    rw [hq1_one, sub_zero]
  have hq1_add_one : ∀ a : ℝ, q1 (a + 1) = q1 a := by
    intro a
    change QuotientAddGroup.mk (a + 1) = q1 a
    rw [QuotientAddGroup.mk_add]
    change q1 a + q1 1 = q1 a
    rw [hq1_one, add_zero]
  have hq1_rep : ∀ a : AddCircle (1 : ℝ), ∃ x : ℝ, |x| ≤ 1 / 2 ∧ q1 x = a := by
    intro a
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
    let k : ℤ := Int.floor (r + 1 / 2)
    refine ⟨r - (k : ℝ), ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
      have hk_gt : r + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change QuotientAddGroup.mk (r - (k : ℝ)) = (QuotientAddGroup.mk r : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_sub]
      change q1 r - q1 (k : ℝ) = q1 r
      rw [hq1_int k, sub_zero]
  have hmk_cube : ∀ x₀ x₁ x₂ : ℝ,
      |x₀| ≤ 1 / 2 → |x₁| ≤ 1 / 2 → |x₂| ≤ 1 / 2 →
      BraidClosure.mkR3 x₀ x₁ x₂ ∈ closedCube3 (1 / 2) := by
    intro x₀ x₁ x₂ h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMaps_β : Set.MapsTo fc1sSlabBeta fc1sSlabDom P₁ := by
    rintro ⟨u₀, q₁, q₂⟩ ⟨⟨hu_lo, hu_hi⟩, _⟩
    obtain ⟨x₁, hx₁_abs, hx₁_q⟩ := hq1_rep q₁
    obtain ⟨x₂, hx₂_abs, hx₂_q⟩ := hq1_rep q₂
    by_cases hu : u₀ ≤ 1 / 2
    · refine ⟨BraidClosure.mkR3 u₀ x₁ x₂, ⟨?_, ?_⟩, ?_⟩
      · exact hmk_cube u₀ x₁ x₂ (abs_le.mpr ⟨by linarith, hu⟩) hx₁_abs hx₂_abs
      · change 1 / 8 ≤ |u₀|
        exact le_trans hu_lo (le_abs_self u₀)
      · change (q1 u₀, q1 x₁, q1 x₂) = (q1 u₀, q₁, q₂)
        rw [hx₁_q, hx₂_q]
    · have hu_gt : 1 / 2 < u₀ := not_le.mp hu
      refine ⟨BraidClosure.mkR3 (u₀ - 1) x₁ x₂, ⟨?_, ?_⟩, ?_⟩
      · exact hmk_cube (u₀ - 1) x₁ x₂ (abs_le.mpr ⟨by linarith, by linarith⟩) hx₁_abs hx₂_abs
      · change 1 / 8 ≤ |u₀ - 1|
        exact le_trans (by linarith) (neg_le_abs (u₀ - 1))
      · change (q1 (u₀ - 1), q1 x₁, q1 x₂) = (q1 u₀, q₁, q₂)
        rw [hq1_sub_one u₀, hx₁_q, hx₂_q]

  have hSurj_β : ∀ p ∈ P₁, ∃ uq ∈ fc1sSlabDom, fc1sSlabBeta uq = p := by
    rintro _ ⟨x, ⟨hx_cube, hx0_ge⟩, rfl⟩
    rcases abs_le.mp (hx_cube 0) with ⟨hx0_lo, hx0_hi⟩
    by_cases h0 : 0 ≤ x 0
    · have hx0_ge' : 1 / 8 ≤ x 0 := by rwa [abs_of_nonneg h0] at hx0_ge
      refine ⟨(x 0, (q1 (x 1), q1 (x 2))), ⟨⟨hx0_ge', by linarith⟩, Set.mem_univ _⟩, rfl⟩
    · have hx0_lt : x 0 < 0 := not_le.mp h0
      have hx0_le' : 1 / 8 ≤ -(x 0) := by rwa [abs_of_neg hx0_lt] at hx0_ge
      refine ⟨(x 0 + 1, (q1 (x 1), q1 (x 2))), ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩, ?_⟩
      change (q1 (x 0 + 1), q1 (x 1), q1 (x 2)) = (q1 (x 0), q1 (x 1), q1 (x 2))
      rw [hq1_add_one (x 0)]

  have hInj_β : Set.InjOn fc1sSlabBeta fc1sSlabDom := by
    rintro ⟨u₁, qa⟩ ⟨⟨hu₁_lo, hu₁_hi⟩, _⟩ ⟨u₂, qb⟩ ⟨⟨hu₂_lo, hu₂_hi⟩, _⟩ hEq
    rcases Prod.mk.inj hEq with ⟨hqu, hq_rest⟩
    have hSub0 : q1 (u₁ - u₂) = 0 := by
      change QuotientAddGroup.mk (u₁ - u₂) = (0 : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hqu
    obtain ⟨k, hk⟩ := (hq1_eq_zero_iff (u₁ - u₂)).mp hSub0
    have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith
    have hk_zlo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
    have hk_zhi : k < (1 : ℤ) := by exact_mod_cast hk_hi
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    exact Prod.ext (by linarith) hq_rest

  have hBeta_18 : fc1sSlabBeta '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_plus) := by
    rw [hImg_Tp]
    ext p
    constructor
    · rintro ⟨⟨u₀, q₁, q₂⟩, ⟨hu₀, _⟩, rfl⟩
      have hu₀_eq : u₀ = 1 / 8 := Set.mem_singleton_iff.mp hu₀
      subst hu₀_eq
      obtain ⟨x₁, hx₁_abs, hx₁_q⟩ := hq1_rep q₁
      obtain ⟨x₂, hx₂_abs, hx₂_q⟩ := hq1_rep q₂
      refine ⟨BraidClosure.mkR3 (1 / 8) x₁ x₂, ⟨?_, rfl⟩, ?_⟩
      · exact hmk_cube (1 / 8) x₁ x₂ (by norm_num) hx₁_abs hx₂_abs
      · change (q1 (1 / 8), q1 x₁, q1 x₂) = (q1 (1 / 8), q₁, q₂)
        rw [hx₁_q, hx₂_q]
    · rintro ⟨x, ⟨_, hx0⟩, rfl⟩
      refine ⟨((1 / 8 : ℝ), (q1 (x 1), q1 (x 2))), ⟨Set.mem_singleton _, Set.mem_univ _⟩, ?_⟩
      change (q1 (1 / 8), q1 (x 1), q1 (x 2)) = (q1 (x 0), q1 (x 1), q1 (x 2))
      rw [hx0]

  have hBeta_78 : fc1sSlabBeta '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_minus) := by
    have hq1_78 : q1 (7 / 8 : ℝ) = q1 (-(1 / 8 : ℝ)) := by
      have hnum : (7 / 8 : ℝ) = -(1 / 8 : ℝ) + 1 := by norm_num
      rw [hnum, hq1_add_one]
    rw [hImg_Tm]
    ext p
    constructor
    · rintro ⟨⟨u₀, q₁, q₂⟩, ⟨hu₀, _⟩, rfl⟩
      have hu₀_eq : u₀ = 7 / 8 := Set.mem_singleton_iff.mp hu₀
      subst hu₀_eq
      obtain ⟨x₁, hx₁_abs, hx₁_q⟩ := hq1_rep q₁
      obtain ⟨x₂, hx₂_abs, hx₂_q⟩ := hq1_rep q₂
      refine ⟨BraidClosure.mkR3 (-(1 / 8)) x₁ x₂, ⟨?_, rfl⟩, ?_⟩
      · exact hmk_cube (-(1 / 8)) x₁ x₂ (by norm_num) hx₁_abs hx₂_abs
      · change (q1 (-(1 / 8)), q1 x₁, q1 x₂) = (q1 (7 / 8), q₁, q₂)
        rw [hq1_78, hx₁_q, hx₂_q]
    · rintro ⟨x, ⟨_, hx0⟩, rfl⟩
      refine ⟨((7 / 8 : ℝ), (q1 (x 1), q1 (x 2))), ⟨Set.mem_singleton _, Set.mem_univ _⟩, ?_⟩
      change (q1 (7 / 8), q1 (x 1), q1 (x 2)) = (q1 (x 0), q1 (x 1), q1 (x 2))
      rw [hx0, hq1_78]

  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hComp_dom : IsCompact fc1sSlabDom := isCompact_Icc.prod isCompact_univ
  haveI : CompactSpace ↥fc1sSlabDom := isCompact_iff_compactSpace.mp hComp_dom
  have hCont_β : Continuous fc1sSlabBeta :=
    (continuous_quot_mk.comp continuous_fst).prodMk continuous_snd
  let e_beta : ↥fc1sSlabDom ≃ ↥P₁ :=
    Equiv.ofBijective
      (fun uq => ⟨fc1sSlabBeta uq.1, hMaps_β uq.2⟩)
      ⟨fun uq₁ uq₂ h => Subtype.ext (hInj_β uq₁.2 uq₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨p, hp⟩ => by
         obtain ⟨uq, huq, hEq⟩ := hSurj_β p hp
         exact ⟨⟨uq, huq⟩, Subtype.ext hEq⟩⟩
  have hCont_ebeta : Continuous ⇑e_beta :=
    (hCont_β.comp continuous_subtype_val).subtype_mk _
  have hCont_ebeta_symm : Continuous ⇑e_beta.symm :=
    hCont_ebeta.continuous_symm_of_equiv_compact_to_t2
  let β_inv : Torus3 → ℝ × wtTorus2 := fun p =>
    if hp : p ∈ P₁ then (e_beta.symm ⟨p, hp⟩).1 else (0, 0)
  have hCont_βinv : ContinuousOn β_inv P₁ := by
    rw [continuousOn_iff_continuous_restrict]
    have hEqR : P₁.domRestrict β_inv = fun p : ↥P₁ => (e_beta.symm p).1 := by
      funext ⟨p, hp⟩
      change (if hp' : p ∈ P₁ then (e_beta.symm ⟨p, hp'⟩).1 else (0, 0)) = (e_beta.symm ⟨p, hp⟩).1
      exact dif_pos hp
    rw [hEqR]
    exact continuous_subtype_val.comp hCont_ebeta_symm
  have hMaps_βinv : Set.MapsTo β_inv P₁ fc1sSlabDom := by
    intro p hp
    dsimp [β_inv]
    rw [dif_pos hp]
    exact (e_beta.symm ⟨p, hp⟩).2
  have hLeft_β : ∀ uq ∈ fc1sSlabDom, β_inv (fc1sSlabBeta uq) = uq := by
    intro uq huq
    have hp : fc1sSlabBeta uq ∈ P₁ := hMaps_β huq
    dsimp [β_inv]
    rw [dif_pos hp]
    exact congrArg Subtype.val (e_beta.symm_apply_apply ⟨uq, huq⟩)
  have hRight_β : ∀ p ∈ P₁, fc1sSlabBeta (β_inv p) = p := by
    intro p hp
    dsimp [β_inv]
    rw [dif_pos hp]
    exact Subtype.ext_iff.mp (e_beta.apply_symm_apply ⟨p, hp⟩)

  
  let φ_slab : ℝ × wtTorus2 → (Fin W₁₁.n → ℝ) := fun uq => g₁_slab_inv (fc1sSlabBeta uq)
  have hMaps_φ : Set.MapsTo φ_slab fc1sSlabDom X₁ := hMaps_g1inv.comp hMaps_β
  have hCont_φ : ContinuousOn φ_slab fc1sSlabDom :=
    hCont_g1inv.comp hCont_β.continuousOn hMaps_β
  have hCont_ψ0 : ContinuousOn ψ₀ fc1sSlabDom :=
    hCont_Φ11.comp hCont_φ (fun _ huq => hX1_sub (hMaps_φ huq))
  have hInj_φ : Set.InjOn φ_slab fc1sSlabDom := by
    intro uq₁ huq₁ uq₂ huq₂ hEq
    have hBetaEq : fc1sSlabBeta uq₁ = fc1sSlabBeta uq₂ := by
      calc fc1sSlabBeta uq₁ = g₁_slab (φ_slab uq₁) := (hRight_g1 _ (hMaps_β huq₁)).symm
        _ = g₁_slab (φ_slab uq₂) := by rw [hEq]
        _ = fc1sSlabBeta uq₂ := hRight_g1 _ (hMaps_β huq₂)
    exact hInj_β huq₁ huq₂ hBetaEq
  have hInj_ψ0 : Set.InjOn ψ₀ fc1sSlabDom := by
    intro uq₁ huq₁ uq₂ huq₂ hEq
    have hφEq : φ_slab uq₁ = φ_slab uq₂ := by
      calc φ_slab uq₁ = Φ₁₁_inv (ψ₀ uq₁) := (hLeft_Φ11 _ (hX1_sub (hMaps_φ huq₁))).symm
        _ = Φ₁₁_inv (ψ₀ uq₂) := by rw [hEq]
        _ = φ_slab uq₂ := hLeft_Φ11 _ (hX1_sub (hMaps_φ huq₂))
    exact hInj_φ huq₁ huq₂ hφEq
  have hImg_φ_dom : φ_slab '' fc1sSlabDom = X₁ := by
    ext w
    constructor
    · rintro ⟨uq, huq, rfl⟩
      exact hMaps_φ huq
    · intro hw
      refine ⟨β_inv (g₁_slab w), hMaps_βinv (hMaps_g1 hw), ?_⟩
      dsimp [φ_slab]
      rw [hRight_β _ (hMaps_g1 hw), hLeft_g1 w hw]
  have hImg_φ_18 : φ_slab '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = ι₁ '' T_plus := by
    change (g₁_slab_inv ∘ fc1sSlabBeta) '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = ι₁ '' T_plus
    rw [Set.image_comp, hBeta_18]
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hLeft_g1 z (hTp_X1 hz)]
    · intro hw
      exact ⟨g₁_slab w, Set.mem_image_of_mem _ hw, hLeft_g1 w (hTp_X1 hw)⟩
  have hImg_φ_78 : φ_slab '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = ι₁ '' T_minus := by
    change (g₁_slab_inv ∘ fc1sSlabBeta) '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = ι₁ '' T_minus
    rw [Set.image_comp, hBeta_78]
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hLeft_g1 z (hTm_X1 hz)]
    · intro hw
      exact ⟨g₁_slab w, Set.mem_image_of_mem _ hw, hLeft_g1 w (hTm_X1 hw)⟩

  
  have hHomSub : wtClosedHomTet (1 / 4) ⊆ wtClosedHomTet (3 / 8) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
    let v' : R3 := (1 / 3 : ℝ) • wtBary3 + (2 / 3 : ℝ) • v
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    refine ⟨v', ?_, ?_⟩
    · simp only [stdTetSet3, Set.mem_setOf_eq, v', PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hb0, hb1, hb2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · dsimp [v']
      calc (1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v
          = ((1 - 3 / 8 : ℝ) + (3 / 8 : ℝ) * (1 / 3 : ℝ)) • wtBary3 +
              ((3 / 8 : ℝ) * (2 / 3 : ℝ)) • v := by norm_num
        _ = (1 - 3 / 8 : ℝ) • wtBary3 +
              (3 / 8 : ℝ) • ((1 / 3 : ℝ) • wtBary3 + (2 / 3 : ℝ) • v) := by
            rw [add_smul, mul_smul, mul_smul, smul_add, add_assoc]
  have hDisj_X1_tet : Disjoint X₁ A_tet :=
    hDisj_X1.mono_right (Set.image_mono hHomSub)

  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          ((⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
            {w : Fin n → ℝ | ∑ i : Fin n, w i = 1}) ∩
          (⋂ i : Fin n, if i ∈ s then Set.univ else {w : Fin n → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun i => ?_⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun i hi => ?_⟩⟩
        · by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, h3 i hi]
        · have h3i := h3 i
          simp only [hi, ↓reduceIte, Set.mem_setOf_eq] at h3i
          exact h3i
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simp [hi, isClosed_eq (continuous_apply i) continuous_const]
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))) hCl ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hComp_list : ∀ L : List (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n),
      IsCompact {w : Fin M₁.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M₁.n (zhTetFinset t)} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {w : Fin M₁.n → ℝ | ∃ t ∈ ([] : List _),
          w ∈ zhSimplexCarrier M₁.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hSplit : {w : Fin M₁.n → ℝ | ∃ t' ∈ t :: ts,
          w ∈ zhSimplexCarrier M₁.n (zhTetFinset t')} =
          zhSimplexCarrier M₁.n (zhTetFinset t) ∪
            {w : Fin M₁.n → ℝ | ∃ t' ∈ ts, w ∈ zhSimplexCarrier M₁.n (zhTetFinset t')} := by
        ext w; simp [or_and_right, exists_or]
      rw [hSplit]
      exact (hComp_simp M₁.n (zhTetFinset t)).union ih
  have hCont_ι1 : Continuous ι₁ := LinearMap.continuous_of_finiteDimensional ι₁
  have hComp_AM : IsCompact A_M := (hComp_list M₁.tets).image hCont_ι1

  have hCoord3 : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosed_stdTet : IsClosed stdTetSet3 := by
    have hEq : stdTetSet3 =
        {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
          ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
      ext u
      simp [stdTetSet3, and_assoc]
    rw [hEq]
    exact (isClosed_le continuous_const (hCoord3 0)).inter
      ((isClosed_le continuous_const (hCoord3 1)).inter
        ((isClosed_le continuous_const (hCoord3 2)).inter
          (isClosed_le (((hCoord3 0).add (hCoord3 1)).add (hCoord3 2)) continuous_const)))
  have hComp_stdTet : IsCompact stdTetSet3 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_stdTet ?_
    intro u ⟨hu0, hu1, hu2, husum⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs0 : (u 0) ^ 2 ≤ 1 := by nlinarith
    have hs1 : (u 1) ^ 2 ≤ 1 := by nlinarith
    have hs2 : (u 2) ^ 2 ≤ 1 := by nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  let hom14 : R3 → R3 := fun v => (1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v
  have hCont_hom14 : Continuous hom14 :=
    continuous_const.add ((continuous_const : Continuous (fun _ : R3 => (1 / 4 : ℝ))).smul continuous_id)
  have hHom14_eq : wtClosedHomTet (1 / 4) = hom14 '' stdTetSet3 := by
    ext u
    simp only [wtClosedHomTet, hom14, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have hCont_tetEmbed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    change Continuous (fun u : R3 =>
      (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
      u 0 • Pi.single t₀.2.1 (1 : ℝ) +
      u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
      u 2 • Pi.single t₀.2.2.2 (1 : ℝ))
    exact ((((((continuous_const.sub (hCoord3 0)).sub (hCoord3 1)).sub (hCoord3 2)).smul
      continuous_const).add ((hCoord3 0).smul continuous_const)).add
      ((hCoord3 1).smul continuous_const)).add ((hCoord3 2).smul continuous_const)
  have hComp_Atet : IsCompact A_tet := by
    dsimp [A_tet]
    rw [hHom14_eq]
    exact (hComp_stdTet.image hCont_hom14).image hCont_tetEmbed

  let K_comp : Set (Fin W₁₁.n → ℝ) := A_M ∪ A_tet
  have hK_sub : K_comp ⊆ W₁₁.carrier := Set.union_subset hAM_sub hAtet_sub
  have hComp_K : IsCompact K_comp := hComp_AM.union hComp_Atet

  let U_int : Set (ℝ × wtTorus2) := Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ
  have hUint_sub_dom : U_int ⊆ fc1sSlabDom :=
    fun _ ⟨⟨h1, h2⟩, hq⟩ => ⟨⟨le_of_lt h1, le_of_lt h2⟩, hq⟩
  have hUint_X1 : φ_slab '' U_int = X₁ \ A_M := by
    ext w
    constructor
    · rintro ⟨⟨u₀, q⟩, huq, rfl⟩
      have huq_dom : (u₀, q) ∈ fc1sSlabDom := hUint_sub_dom huq
      refine ⟨hMaps_φ huq_dom, ?_⟩
      intro hw_AM
      have hw_inter : φ_slab (u₀, q) ∈ X₁ ∩ A_M := ⟨hMaps_φ huq_dom, hw_AM⟩
      dsimp [A_M] at hw_inter
      rw [hInter_X1M1, Set.image_union] at hw_inter
      rcases hw_inter with hw_m | hw_p
      · rw [← hImg_φ_78] at hw_m
        rcases hw_m with ⟨⟨u', q'⟩, ⟨hu', _⟩, hEq⟩
        have hu'_eq : u' = 7 / 8 := Set.mem_singleton_iff.mp hu'
        subst hu'_eq
        have h78_dom : ((7 / 8 : ℝ), q') ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
        have hPairEq := hInj_φ h78_dom huq_dom hEq
        have : (7 / 8 : ℝ) = u₀ := (Prod.mk.inj hPairEq).1
        linarith [huq.1.2]
      · rw [← hImg_φ_18] at hw_p
        rcases hw_p with ⟨⟨u', q'⟩, ⟨hu', _⟩, hEq⟩
        have hu'_eq : u' = 1 / 8 := Set.mem_singleton_iff.mp hu'
        subst hu'_eq
        have h18_dom : ((1 / 8 : ℝ), q') ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
        have hPairEq := hInj_φ h18_dom huq_dom hEq
        have : (1 / 8 : ℝ) = u₀ := (Prod.mk.inj hPairEq).1
        linarith [huq.1.1]
    · rintro ⟨hw_X1, hw_not_AM⟩
      rw [← hImg_φ_dom] at hw_X1
      rcases hw_X1 with ⟨⟨u₀, q⟩, ⟨⟨hu_lo, hu_hi⟩, _⟩, rfl⟩
      have hu_ne_18 : u₀ ≠ 1 / 8 := by
        intro hEq
        subst hEq
        apply hw_not_AM
        apply hTp_AM
        rw [← hImg_φ_18]
        exact ⟨((1 / 8 : ℝ), q), ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
      have hu_ne_78 : u₀ ≠ 7 / 8 := by
        intro hEq
        subst hEq
        apply hw_not_AM
        apply hTm_AM
        rw [← hImg_φ_78]
        exact ⟨((7 / 8 : ℝ), q), ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
      exact ⟨(u₀, q), ⟨⟨lt_of_le_of_ne hu_lo (Ne.symm hu_ne_18),
        lt_of_le_of_ne hu_hi hu_ne_78⟩, Set.mem_univ _⟩, rfl⟩

  have hX1_diff_eq : X₁ \ A_M = W₁₁.carrier \ K_comp := by
    ext w
    constructor
    · rintro ⟨hw_X1, hw_not_AM⟩
      refine ⟨hX1_sub hw_X1, ?_⟩
      rintro (hM | hT)
      · exact hw_not_AM hM
      · exact Set.disjoint_left.mp hDisj_X1_tet hw_X1 hT
    · rintro ⟨hw_W, hw_not_K⟩
      rw [← hUnion_M1] at hw_W
      rcases hw_W with (hX | hM) | hT
      · exact ⟨hX, fun hM => hw_not_K (Or.inl hM)⟩
      · exact False.elim (hw_not_K (Or.inl hM))
      · exact False.elim (hw_not_K (Or.inr hT))

  have hOpen_ψ0 : IsOpen (ψ₀ '' U_int) := by
    have hEqCompl : ψ₀ '' U_int = (Φ₁₁ '' K_comp)ᶜ := by
      have hCompImg : ψ₀ '' U_int = Φ₁₁ '' (W₁₁.carrier \ K_comp) := by
        change (Φ₁₁ ∘ φ_slab) '' U_int = Φ₁₁ '' (W₁₁.carrier \ K_comp)
        rw [Set.image_comp, hUint_X1, hX1_diff_eq]
      rw [hCompImg]
      ext p
      constructor
      · rintro ⟨w, ⟨hw_W, hw_not_K⟩, rfl⟩ ⟨k, hk_K, hEqΦ⟩
        have hwk : k = w := by
          calc k = Φ₁₁_inv (Φ₁₁ k) := (hLeft_Φ11 k (hK_sub hk_K)).symm
            _ = Φ₁₁_inv (Φ₁₁ w) := by rw [hEqΦ]
            _ = w := hLeft_Φ11 w hw_W
        exact hw_not_K (hwk ▸ hk_K)
      · intro hp_not
        refine ⟨Φ₁₁_inv p, ⟨hMaps_Φ11inv (Set.mem_univ p), ?_⟩, hRight_Φ11 p⟩
        intro hInK
        exact hp_not ⟨Φ₁₁_inv p, hInK, hRight_Φ11 p⟩
    rw [hEqCompl]
    exact (hComp_K.image_of_continuousOn (hCont_Φ11.mono hK_sub)).isClosed.isOpen_compl

  
  let S_core : Set (Fin W₁₁.n → ℝ) := φ_slab '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)
  have hHalf_sub : ({(1 / 2 : ℝ)} ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    have hu_eq : u = 1 / 2 := Set.mem_singleton_iff.mp hu
    subst hu_eq
    exact ⟨⟨by norm_num, by norm_num⟩, hq⟩
  have hScore_X1 : S_core ⊆ X₁ := by
    rintro _ ⟨uq, huq, rfl⟩
    exact hMaps_φ (hHalf_sub huq)

  have hDisj_AM_core : ∀ y ∈ A_M, y ∉ S_core := by
    rintro y hy_AM ⟨⟨u₀, q⟩, ⟨hu₀, _⟩, hEq⟩
    have hu₀_eq : u₀ = 1 / 2 := Set.mem_singleton_iff.mp hu₀
    subst hu₀_eq
    have h12_dom : ((1 / 2 : ℝ), q) ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
    have hy_inter : φ_slab ((1 / 2 : ℝ), q) ∈ X₁ ∩ A_M := ⟨hMaps_φ h12_dom, hEq ▸ hy_AM⟩
    dsimp [A_M] at hy_inter
    rw [hInter_X1M1, Set.image_union] at hy_inter
    rcases hy_inter with hy_m | hy_p
    · rw [← hImg_φ_78] at hy_m
      rcases hy_m with ⟨⟨u', q'⟩, ⟨hu', _⟩, hEq'⟩
      have hu'_eq : u' = 7 / 8 := Set.mem_singleton_iff.mp hu'
      subst hu'_eq
      have h78_dom : ((7 / 8 : ℝ), q') ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
      have hPairEq := hInj_φ h78_dom h12_dom hEq'
      have : (7 / 8 : ℝ) = 1 / 2 := (Prod.mk.inj hPairEq).1
      norm_num at this
    · rw [← hImg_φ_18] at hy_p
      rcases hy_p with ⟨⟨u', q'⟩, ⟨hu', _⟩, hEq'⟩
      have hu'_eq : u' = 1 / 8 := Set.mem_singleton_iff.mp hu'
      subst hu'_eq
      have h18_dom : ((1 / 8 : ℝ), q') ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
      have hPairEq := hInj_φ h18_dom h12_dom hEq'
      have : (1 / 8 : ℝ) = 1 / 2 := (Prod.mk.inj hPairEq).1
      norm_num at this

  have hCore_avoid : ∀ w ∈ M₁.carrier, Φ₁₁ (ι₁ w) ∉ ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ) := by
    rintro w hw ⟨uq, huq, hEqΦ⟩
    have hw_W : ι₁ w ∈ W₁₁.carrier := hAM_sub ⟨w, hw, rfl⟩
    have hz_W : φ_slab uq ∈ W₁₁.carrier := hX1_sub (hMaps_φ (hHalf_sub huq))
    have hz_eq : φ_slab uq = ι₁ w := by
      calc φ_slab uq = Φ₁₁_inv (ψ₀ uq) := (hLeft_Φ11 _ hz_W).symm
        _ = Φ₁₁_inv (Φ₁₁ (ι₁ w)) := by rw [hEqΦ]
        _ = ι₁ w := hLeft_Φ11 _ hw_W
    exact hDisj_AM_core (ι₁ w) ⟨w, hw, rfl⟩ ⟨uq, huq, hz_eq⟩

  let C_plus : Set (Fin W₁₁.n → ℝ) := φ_slab '' (Set.Ico (1 / 8 : ℝ) (1 / 2) ×ˢ Set.univ)
  let C_minus : Set (Fin W₁₁.n → ℝ) := φ_slab '' (Set.Ioc (1 / 2 : ℝ) (7 / 8) ×ˢ Set.univ)
  have hIco_sub : (Set.Ico (1 / 8 : ℝ) (1 / 2) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
    fun _ ⟨⟨h1, h2⟩, hq⟩ => ⟨⟨h1, by linarith⟩, hq⟩
  have hIoc_sub : (Set.Ioc (1 / 2 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
    fun _ ⟨⟨h1, h2⟩, hq⟩ => ⟨⟨by linarith, h2⟩, hq⟩

  have hDecomp_W : W₁₁.carrier \ S_core = ((A_M ∪ A_tet) ∪ C_plus) ∪ C_minus := by
    ext w
    constructor
    · rintro ⟨hw_W, hw_not_core⟩
      rw [← hUnion_M1] at hw_W
      rcases hw_W with (hX | hM) | hT
      · rw [← hImg_φ_dom] at hX
        rcases hX with ⟨⟨u₀, q⟩, ⟨⟨hu_lo, hu_hi⟩, _⟩, rfl⟩
        have hu_ne : u₀ ≠ 1 / 2 := fun hEq =>
          hw_not_core ⟨(u₀, q), ⟨hEq, Set.mem_univ _⟩, rfl⟩
        rcases lt_or_gt_of_ne hu_ne with hlt | hgt
        · exact Or.inl (Or.inr ⟨(u₀, q), ⟨⟨hu_lo, hlt⟩, Set.mem_univ _⟩, rfl⟩)
        · exact Or.inr ⟨(u₀, q), ⟨⟨hgt, hu_hi⟩, Set.mem_univ _⟩, rfl⟩
      · exact Or.inl (Or.inl (Or.inl hM))
      · exact Or.inl (Or.inl (Or.inr hT))
    · rintro (((hM | hT) | hCp) | hCm)
      · exact ⟨hAM_sub hM, hDisj_AM_core w hM⟩
      · exact ⟨hAtet_sub hT, fun hSc => Set.disjoint_left.mp hDisj_X1_tet (hScore_X1 hSc) hT⟩
      · rcases hCp with ⟨⟨u₀, q⟩, huq, rfl⟩
        refine ⟨hX1_sub (hMaps_φ (hIco_sub huq)), ?_⟩
        rintro ⟨⟨u', q'⟩, hu', hEq⟩
        have hPairEq := hInj_φ (hHalf_sub hu') (hIco_sub huq) hEq
        have hu'_eq : u' = 1 / 2 := Set.mem_singleton_iff.mp hu'.1
        have : u' = u₀ := (Prod.mk.inj hPairEq).1
        linarith [huq.1.2]
      · rcases hCm with ⟨⟨u₀, q⟩, huq, rfl⟩
        refine ⟨hX1_sub (hMaps_φ (hIoc_sub huq)), ?_⟩
        rintro ⟨⟨u', q'⟩, hu', hEq⟩
        have hPairEq := hInj_φ (hHalf_sub hu') (hIoc_sub huq) hEq
        have hu'_eq : u' = 1 / 2 := Set.mem_singleton_iff.mp hu'.1
        have : u' = u₀ := (Prod.mk.inj hPairEq).1
        linarith [huq.1.1]

  have hPre_AM : IsPreconnected A_M := hPre_M1.image ι₁ hCont_ι1.continuousOn
  have hConv_stdTet : Convex ℝ stdTetSet3 := by
    intro u ⟨hu0, hu1, hu2, husum⟩ v ⟨hv0, hv1, hv2, hvsum⟩ a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0),
            add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hv1),
            add_nonneg (mul_nonneg ha hu2) (mul_nonneg hb hv2), ?_⟩
    calc (a * u 0 + b * v 0) + (a * u 1 + b * v 1) + (a * u 2 + b * v 2)
        = a * (u 0 + u 1 + u 2) + b * (v 0 + v 1 + v 2) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left husum ha)
            (mul_le_mul_of_nonneg_left hvsum hb)
      _ = 1 := by linarith
  have hPre_Atet : IsPreconnected A_tet := by
    dsimp [A_tet]
    rw [hHom14_eq]
    exact (hConv_stdTet.isPreconnected.image hom14 hCont_hom14.continuousOn).image
      (zhStdTetEmbed W₁₁.n t₀) hCont_tetEmbed.continuousOn
  have hPre_Cp : IsPreconnected C_plus :=
    (isPreconnected_Ico.prod isPreconnected_univ).image φ_slab (hCont_φ.mono hIco_sub)
  have hPre_Cm : IsPreconnected C_minus :=
    (isPreconnected_Ioc.prod isPreconnected_univ).image φ_slab (hCont_φ.mono hIoc_sub)

  let u_anc : R3 := (1 - 1 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • (0 : R3)
  have h0_stdTet : (0 : R3) ∈ stdTetSet3 := by
    simp [stdTetSet3]
  have hu_anc_cl : u_anc ∈ wtClosedHomTet (1 / 4) := ⟨0, h0_stdTet, rfl⟩
  have hu_anc_bdry : u_anc ∈ wtBdryHomTet (1 / 4) := by
    refine ⟨hu_anc_cl, ?_⟩
    rintro ⟨v, ⟨hv0, _, _, _⟩, hEq⟩
    have h0_eq : (1 - 1 / 4 : ℝ) * wtBary3 0 + (1 / 4 : ℝ) * 0 =
        (1 - 1 / 4 : ℝ) * wtBary3 0 + (1 / 4 : ℝ) * v 0 :=
      congrArg (fun x : R3 => x 0) hEq
    linarith
  let z₀ : Fin W₁₁.n → ℝ := zhStdTetEmbed W₁₁.n t₀ u_anc
  have hz₀_tet : z₀ ∈ A_tet := ⟨u_anc, hu_anc_cl, rfl⟩
  have hz₀_AM : z₀ ∈ A_M := by
    have hz₀_bdry : z₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
      ⟨u_anc, hu_anc_bdry, rfl⟩
    rw [← hImg_Bin1] at hz₀_bdry
    exact Set.image_mono hBin1_sub hz₀_bdry
  have hPre_AM_tet : IsPreconnected (A_M ∪ A_tet) :=
    hPre_AM.union z₀ hz₀_AM hz₀_tet hPre_Atet

  let w_plus : Fin W₁₁.n → ℝ := φ_slab ((1 / 8 : ℝ), 0)
  have hw_plus_Cp : w_plus ∈ C_plus :=
    ⟨((1 / 8 : ℝ), 0), ⟨⟨le_rfl, by norm_num⟩, Set.mem_univ _⟩, rfl⟩
  have hw_plus_AM : w_plus ∈ A_M := by
    apply hTp_AM
    rw [← hImg_φ_18]
    exact ⟨((1 / 8 : ℝ), 0), ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
  have hPre_3 : IsPreconnected ((A_M ∪ A_tet) ∪ C_plus) :=
    hPre_AM_tet.union w_plus (Or.inl hw_plus_AM) hw_plus_Cp hPre_Cp

  let w_minus : Fin W₁₁.n → ℝ := φ_slab ((7 / 8 : ℝ), 0)
  have hw_minus_Cm : w_minus ∈ C_minus :=
    ⟨((7 / 8 : ℝ), 0), ⟨⟨by norm_num, le_rfl⟩, Set.mem_univ _⟩, rfl⟩
  have hw_minus_AM : w_minus ∈ A_M := by
    apply hTm_AM
    rw [← hImg_φ_78]
    exact ⟨((7 / 8 : ℝ), 0), ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
  have hPre_W_compl : IsPreconnected (W₁₁.carrier \ S_core) := by
    rw [hDecomp_W]
    exact hPre_3.union w_minus (Or.inl (Or.inl hw_minus_AM)) hw_minus_Cm hPre_Cm

  have hPre_Torus_compl :
      IsPreconnected ((Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
    have hImgCompl :
        (Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)) =
          Φ₁₁ '' (W₁₁.carrier \ S_core) := by
      ext p
      constructor
      · intro ⟨_, hp_not⟩
        refine ⟨Φ₁₁_inv p, ⟨hMaps_Φ11inv (Set.mem_univ p), ?_⟩, hRight_Φ11 p⟩
        rintro ⟨uq, huq, hEq⟩
        apply hp_not
        refine ⟨uq, huq, ?_⟩
        change Φ₁₁ (φ_slab uq) = p
        rw [hEq, hRight_Φ11 p]
      · rintro ⟨w, ⟨hw_W, hw_not_core⟩, rfl⟩
        refine ⟨Set.mem_univ _, ?_⟩
        rintro ⟨uq, huq, hEq⟩
        apply hw_not_core
        refine ⟨uq, huq, ?_⟩
        have hz_W : φ_slab uq ∈ W₁₁.carrier := hX1_sub (hMaps_φ (hHalf_sub huq))
        calc φ_slab uq = Φ₁₁_inv (ψ₀ uq) := (hLeft_Φ11 _ hz_W).symm
          _ = Φ₁₁_inv (Φ₁₁ w) := by rw [hEq]
          _ = w := hLeft_Φ11 w hw_W
    rw [hImgCompl]
    exact hPre_W_compl.image Φ₁₁ (hCont_Φ11.mono Set.diff_subset)

  
  refine ⟨hX1_sub, hAM_sub,
    ⟨β_inv, hCont_βinv, hMaps_β, hMaps_βinv, hLeft_β, hRight_β, hBeta_18, hBeta_78⟩,
    hCont_ψ0, hInj_ψ0, hOpen_ψ0, hPre_Torus_compl, hCore_avoid, ?_⟩
  intro β hCont_β_l hLoop_β hMaps_β_l hNull_T
  obtain ⟨H_T, p₀, _, hCont_HT, _, hPer_HT, hEnds_HT⟩ := hNull_T
  let I₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let I₂ : Set (ℝ × ℝ) := I₁ ×ˢ I₁
  let γ_X : ℝ → (Fin W₁₁.n → ℝ) := fun t => φ_slab (β t)
  have hCont_γX : ContinuousOn γ_X I₁ := hCont_φ.comp hCont_β_l hMaps_β_l
  have hLoop_γX : γ_X 0 = γ_X 1 := congrArg φ_slab hLoop_β
  have hMaps_γX : Set.MapsTo γ_X I₁ X₁ := hMaps_φ.comp hMaps_β_l
  have hNull_W : IsZHNullhomotopicLoopIn W₁₁.carrier γ_X := by
    refine ⟨fun st => Φ₁₁_inv (H_T st), Φ₁₁_inv p₀,
      hMaps_Φ11inv (Set.mem_univ p₀),
      hCont_Φ11inv.comp_continuousOn hCont_HT,
      fun _ _ _ _ => hMaps_Φ11inv (Set.mem_univ _),
      fun s hs => congrArg Φ₁₁_inv (hPer_HT s hs), ?_⟩
    intro t ht
    obtain ⟨h0, h1⟩ := hEnds_HT t ht
    refine ⟨?_, congrArg Φ₁₁_inv h1⟩
    change Φ₁₁_inv (H_T (0, t)) = γ_X t
    rw [h0]
    exact hLeft_Φ11 (γ_X t) (hX1_sub (hMaps_γX ht))
  obtain ⟨H_X, w₀, hw₀_X1, hCont_HX, hMem_HX, hPer_HX, hEnds_HX⟩ :=
    hX1_incomp γ_X hCont_γX hLoop_γX hMaps_γX hNull_W
  have hMaps_HX : Set.MapsTo H_X I₂ X₁ := fun st hst => hMem_HX st.1 hst.1 st.2 hst.2
  refine ⟨fun st => β_inv (g₁_slab (H_X st)), β_inv (g₁_slab w₀),
    hMaps_βinv (hMaps_g1 hw₀_X1),
    hCont_βinv.comp (hCont_g1.comp hCont_HX hMaps_HX) (hMaps_g1.comp hMaps_HX),
    fun s hs t ht => hMaps_βinv (hMaps_g1 (hMem_HX s hs t ht)),
    fun s hs => congrArg (fun w => β_inv (g₁_slab w)) (hPer_HX s hs), ?_⟩
  intro t ht
  obtain ⟨h0, h1⟩ := hEnds_HX t ht
  refine ⟨?_, congrArg (fun w => β_inv (g₁_slab w)) h1⟩
  change β_inv (g₁_slab (H_X (0, t))) = β t
  rw [h0]
  dsimp [γ_X, φ_slab]
  rw [hRight_g1 _ (hMaps_β (hMaps_β_l ht)), hLeft_β (β t) (hMaps_β_l ht)]


theorem fc1s_slab_period_lattice_and_sl3z_reduction : ∀ (ψ₀ : ℝ × wtTorus2 → Torus3),
      ContinuousOn ψ₀ fc1sSlabDom →
      (∀ β : ℝ → ℝ × wtTorus2,
        ContinuousOn β (Set.Icc (0 : ℝ) 1) →
        β 0 = β 1 →
        Set.MapsTo β (Set.Icc (0 : ℝ) 1) fc1sSlabDom →
        IsZHNullhomotopicLoopIn Set.univ (ψ₀ ∘ β) →
        IsZHNullhomotopicLoopIn fc1sSlabDom β) →
      (∀ A : Matrix (Fin 3) (Fin 3) ℤ, A.det = 1 →
        Continuous (fc1sTorusEndo A) ∧
        Continuous (fc1sTorusEndo A.adjugate) ∧
        (∀ p : Torus3, fc1sTorusEndo A.adjugate (fc1sTorusEndo A p) = p) ∧
        (∀ q : Torus3, fc1sTorusEndo A (fc1sTorusEndo A.adjugate q) = q) ∧
        fc1sTorusEndo A 0 = 0) ∧
      ∃ (v₁ v₂ : Fin 3 → ℤ) (P₀ : Matrix (Fin 3) (Fin 3) ℤ) (d₁ g₃ : ℕ) (w₀ : ℤ),
        P₀.det = 1 ∧
        0 < d₁ ∧
        0 < g₃ ∧
        P₀.mulVec v₁ = ![0, (d₁ : ℤ), 0] ∧
        P₀.mulVec v₂ = ![0, w₀, (g₃ : ℤ)] ∧
        (∀ (A : Matrix (Fin 3) (Fin 3) ℤ) (d g : ℕ),
          0 < d →
          0 < g →
          (A.mulVec v₁) 0 = 0 →
          (d : ℤ) ∣ (A.mulVec v₁) 1 →
          (g : ℤ) ∣ (A.mulVec v₁) 2 →
          (A.mulVec v₂) 0 = 0 →
          (d : ℤ) ∣ (A.mulVec v₂) 1 →
          (g : ℤ) ∣ (A.mulVec v₂) 2 →
          ∃ ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2,
            ContinuousOn ψ_hat fc1sSlabDom ∧
            ∀ uq ∈ fc1sSlabDom, fc1sCovProj d g (ψ_hat uq) = fc1sTorusEndo A (ψ₀ uq)) :=
by
  classical
  intro ψ₀ hCont_ψ0 hPi1_ψ0
  have hFact1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc1 : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hq1_int : ∀ k : ℤ, (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro k
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  have hq1_zero_iff : ∀ r : ℝ,
      (QuotientAddGroup.mk r : AddCircle (1 : ℝ)) = 0 → ∃ k : ℤ, r = (k : ℝ) := by
    intro r hr
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hr
    exact ⟨k, by simpa using hk.symm⟩
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMkR3 : ∀ {α : Type} [TopologicalSpace α] (a b c : α → ℝ),
      Continuous a → Continuous b → Continuous c →
      Continuous (fun x => BraidClosure.mkR3 (a x) (b x) (c x)) := by
    intro α _ a b c ha hb hc
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [ha, hb, hc]
  have hContTorus3Proj : Continuous torus3Proj :=
    (hc1.continuous.comp (hContCoord 0)).prodMk
      ((hc1.continuous.comp (hContCoord 1)).prodMk (hc1.continuous.comp (hContCoord 2)))

  
  let rowEndo (r0 r1 r2 : ℤ) (p : Torus3) : AddCircle (1 : ℝ) :=
    r0 • p.1 + r1 • p.2.1 + r2 • p.2.2
  have hContEndo : ∀ M : Matrix (Fin 3) (Fin 3) ℤ, Continuous (fc1sTorusEndo M) := by
    intro M
    have hRow : ∀ r0 r1 r2 : ℤ, Continuous (rowEndo r0 r1 r2) := fun r0 r1 r2 =>
      (((continuous_zsmul r0).comp continuous_fst).add
        ((continuous_zsmul r1).comp (continuous_fst.comp continuous_snd))).add
        ((continuous_zsmul r2).comp (continuous_snd.comp continuous_snd))
    exact (hRow (M 0 0) (M 0 1) (M 0 2)).prodMk
      ((hRow (M 1 0) (M 1 1) (M 1 2)).prodMk (hRow (M 2 0) (M 2 1) (M 2 2)))
  have hRowComp : ∀ (b0 b1 b2 : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Torus3),
      rowEndo b0 b1 b2 (fc1sTorusEndo A p) =
        rowEndo (b0 * A 0 0 + b1 * A 1 0 + b2 * A 2 0)
                (b0 * A 0 1 + b1 * A 1 1 + b2 * A 2 1)
                (b0 * A 0 2 + b1 * A 1 2 + b2 * A 2 2) p := by
    intro b0 b1 b2 A p
    dsimp only [rowEndo, fc1sTorusEndo]
    simp only [smul_add, add_smul, mul_smul]
    abel
  have hEndoComp : ∀ (B A : Matrix (Fin 3) (Fin 3) ℤ) (p : Torus3),
      fc1sTorusEndo B (fc1sTorusEndo A p) = fc1sTorusEndo (B * A) p := by
    intro B A p
    have h0 := hRowComp (B 0 0) (B 0 1) (B 0 2) A p
    have h1 := hRowComp (B 1 0) (B 1 1) (B 1 2) A p
    have h2 := hRowComp (B 2 0) (B 2 1) (B 2 2) A p
    dsimp only [rowEndo] at h0 h1 h2
    ext <;> simp only [fc1sTorusEndo, Matrix.mul_apply, Fin.sum_univ_three]
    · exact h0
    · exact h1
    · exact h2
  have hEndoOne : ∀ p : Torus3, fc1sTorusEndo 1 p = p := by
    rintro ⟨p0, p1, p2⟩
    simp [fc1sTorusEndo]
  have hEndoAlg : ∀ A : Matrix (Fin 3) (Fin 3) ℤ, A.det = 1 →
      Continuous (fc1sTorusEndo A) ∧
      Continuous (fc1sTorusEndo A.adjugate) ∧
      (∀ p : Torus3, fc1sTorusEndo A.adjugate (fc1sTorusEndo A p) = p) ∧
      (∀ q : Torus3, fc1sTorusEndo A (fc1sTorusEndo A.adjugate q) = q) ∧
      fc1sTorusEndo A 0 = 0 := by
    intro A hDet
    refine ⟨hContEndo A, hContEndo A.adjugate, ?_, ?_, ?_⟩
    · intro p
      rw [hEndoComp, Matrix.adjugate_mul, hDet, one_smul, hEndoOne]
    · intro q
      rw [hEndoComp, Matrix.mul_adjugate, hDet, one_smul, hEndoOne]
    · change (A 0 0 • (0 : AddCircle (1 : ℝ)) + A 0 1 • 0 + A 0 2 • 0,
              A 1 0 • (0 : AddCircle (1 : ℝ)) + A 1 1 • 0 + A 1 2 • 0,
              A 2 0 • (0 : AddCircle (1 : ℝ)) + A 2 1 • 0 + A 2 2 • 0) = (0, 0, 0)
      simp

  
  let clampSlab : ℝ → ℝ := fun u => max (1 / 8) (min (7 / 8) u)
  have hCont_clamp : Continuous clampSlab :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClamp_mem : ∀ u : ℝ, clampSlab u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := fun u =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hClamp_id : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), clampSlab u = u := by
    intro u hu
    dsimp only [clampSlab]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let g_clamp : ℝ × ℝ × ℝ → ℝ × wtTorus2 :=
    fun x => (clampSlab x.1, (QuotientAddGroup.mk x.2.1, QuotientAddGroup.mk x.2.2))
  have hCont_gclamp : Continuous g_clamp :=
    (hCont_clamp.comp continuous_fst).prodMk
      ((hc1.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (hc1.continuous.comp (continuous_snd.comp continuous_snd)))
  let ψ_ext : ℝ × ℝ × ℝ → Torus3 := ψ₀ ∘ g_clamp
  have hCont_ψext : Continuous ψ_ext :=
    hCont_ψ0.comp_continuous hCont_gclamp (fun x => ⟨hClamp_mem x.1, Set.mem_univ _⟩)

  let x_base : ℝ × ℝ × ℝ := (1 / 2, (0, 0))
  have hLiftCircle : ∀ φ : ℝ × ℝ × ℝ → AddCircle (1 : ℝ), Continuous φ →
      ∃ f : ℝ × ℝ × ℝ → ℝ, Continuous f ∧
        ∀ x : ℝ × ℝ × ℝ, (QuotientAddGroup.mk (f x) : AddCircle (1 : ℝ)) = φ x := by
    intro φ hCont_φ
    obtain ⟨c0, hc0⟩ := QuotientAddGroup.mk_surjective (φ x_base)
    let H_lin : ↥unitInterval × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
      fun tx => ((1 - (tx.1 : ℝ)) * (1 / 2) + (tx.1 : ℝ) * tx.2.1,
                 ((tx.1 : ℝ) * tx.2.2.1, (tx.1 : ℝ) * tx.2.2.2))
    have hCont_t : Continuous (fun tx : ↥unitInterval × (ℝ × ℝ × ℝ) => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hCont_Hlin : Continuous H_lin :=
      (((continuous_const.sub hCont_t).mul continuous_const).add
        (hCont_t.mul (continuous_fst.comp continuous_snd))).prodMk
        ((hCont_t.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (hCont_t.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    let H_φ : C(↥unitInterval × (ℝ × ℝ × ℝ), AddCircle (1 : ℝ)) :=
      ⟨φ ∘ H_lin, hCont_φ.comp hCont_Hlin⟩
    let f_init : C(ℝ × ℝ × ℝ, ℝ) := ContinuousMap.const _ c0
    have hH0 : ∀ x : ℝ × ℝ × ℝ,
        H_φ (0, x) = (QuotientAddGroup.mk (f_init x) : AddCircle (1 : ℝ)) := by
      intro x
      change φ (H_lin (0, x)) = QuotientAddGroup.mk c0
      have h0x : H_lin (0, x) = x_base := by
        dsimp only [H_lin, x_base]
        ext <;> simp
      rw [h0x, hc0]
    let H_lift := hc1.liftHomotopy H_φ f_init hH0
    refine ⟨fun x => H_lift (1, x),
      H_lift.continuous.comp (continuous_const.prodMk continuous_id), fun x => ?_⟩
    have hl := congr_fun (hc1.liftHomotopy_lifts H_φ f_init hH0) (1, x)
    change (QuotientAddGroup.mk (H_lift (1, x)) : AddCircle (1 : ℝ)) = φ (H_lin (1, x)) at hl
    have h1x : H_lin (1, x) = x := by
      rcases x with ⟨u, y, z⟩
      dsimp only [H_lin]
      ext <;> simp
    rwa [h1x] at hl

  obtain ⟨f₀, hCont_f0, hf0_proj⟩ := hLiftCircle (fun x => (ψ_ext x).1)
    (continuous_fst.comp hCont_ψext)
  obtain ⟨f₁, hCont_f1, hf1_proj⟩ := hLiftCircle (fun x => (ψ_ext x).2.1)
    ((continuous_fst.comp continuous_snd).comp hCont_ψext)
  obtain ⟨f₂, hCont_f2, hf2_proj⟩ := hLiftCircle (fun x => (ψ_ext x).2.2)
    ((continuous_snd.comp continuous_snd).comp hCont_ψext)
  let F_til : ℝ × ℝ × ℝ → R3 := fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)
  have hCont_F : Continuous F_til := hContMkR3 f₀ f₁ f₂ hCont_f0 hCont_f1 hCont_f2
  have hF_coord : ∀ x : ℝ × ℝ × ℝ,
      F_til x 0 = f₀ x ∧ F_til x 1 = f₁ x ∧ F_til x 2 = f₂ x := by
    intro x
    simp [F_til, BraidClosure.mkR3]
  have hProj_ext : ∀ x : ℝ × ℝ × ℝ, torus3Proj (F_til x) = ψ_ext x := by
    intro x
    obtain ⟨hc0, hc1', hc2⟩ := hF_coord x
    dsimp only [torus3Proj]
    rw [hc0, hc1', hc2, hf0_proj x, hf1_proj x, hf2_proj x]
  have hProj_F : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ (y z : ℝ),
      torus3Proj (F_til (u, y, z)) = ψ₀ (u, (QuotientAddGroup.mk y, QuotientAddGroup.mk z)) := by
    intro u hu y z
    rw [hProj_ext (u, y, z)]
    dsimp only [ψ_ext, Function.comp, g_clamp]
    rw [hClamp_id u hu]

  have hq1_add_one : ∀ r : ℝ,
      (QuotientAddGroup.mk (r + 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk r := by
    intro r
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero]
  have hExtractShift : ∀ (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      Continuous S →
      (∀ x : ℝ × ℝ × ℝ, ψ_ext (S x) = ψ_ext x) →
      ∀ i : Fin 3, ∃ k : ℤ, ∀ x : ℝ × ℝ × ℝ, F_til (S x) i = F_til x i + (k : ℝ) := by
    intro S hCont_S hInv_S i
    let δ : ℝ × ℝ × ℝ → ℝ := fun x => F_til (S x) i - F_til x i
    have hCont_δ : Continuous δ :=
      ((hContCoord i).comp (hCont_F.comp hCont_S)).sub ((hContCoord i).comp hCont_F)
    have hq1_δ : ∀ x : ℝ × ℝ × ℝ, (QuotientAddGroup.mk (δ x) : AddCircle (1 : ℝ)) = 0 := by
      intro x
      have hEqProj : torus3Proj (F_til (S x)) = torus3Proj (F_til x) := by
        rw [hProj_ext (S x), hInv_S x, hProj_ext x]
      have hEqCoord : (QuotientAddGroup.mk (F_til (S x) i) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (F_til x i) := by
        dsimp only [torus3Proj] at hEqProj
        fin_cases i
        · exact congr_arg Prod.fst hEqProj
        · exact congr_arg (Prod.fst ∘ Prod.snd) hEqProj
        · exact congr_arg (Prod.snd ∘ Prod.snd) hEqProj
      dsimp only [δ]
      rw [QuotientAddGroup.mk_sub, hEqCoord, sub_self]
    obtain ⟨k, hk⟩ := hq1_zero_iff (δ x_base) (hq1_δ x_base)
    have hConst : δ = fun _ => (k : ℝ) := by
      refine hc1.eq_of_comp_eq hCont_δ continuous_const ?_ x_base hk
      funext x
      change (QuotientAddGroup.mk (δ x) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (k : ℝ)
      rw [hq1_δ x, hq1_int k]
    refine ⟨k, fun x => ?_⟩
    have hx := congr_fun hConst x
    dsimp only [δ] at hx
    linarith

  let S₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, (x.2.1 + 1, x.2.2))
  let S₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, (x.2.1, x.2.2 + 1))
  have hCont_S1 : Continuous S₁ :=
    continuous_fst.prodMk
      (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
  have hCont_S2 : Continuous S₂ :=
    continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (((continuous_snd.comp continuous_snd).add continuous_const)))
  have hInv_S1 : ∀ x : ℝ × ℝ × ℝ, ψ_ext (S₁ x) = ψ_ext x := by
    intro x
    dsimp only [ψ_ext, Function.comp, g_clamp, S₁]
    rw [hq1_add_one]
  have hInv_S2 : ∀ x : ℝ × ℝ × ℝ, ψ_ext (S₂ x) = ψ_ext x := by
    intro x
    dsimp only [ψ_ext, Function.comp, g_clamp, S₂]
    rw [hq1_add_one]

  obtain ⟨k₁₀, hk₁₀⟩ := hExtractShift S₁ hCont_S1 hInv_S1 0
  obtain ⟨k₁₁, hk₁₁⟩ := hExtractShift S₁ hCont_S1 hInv_S1 1
  obtain ⟨k₁₂, hk₁₂⟩ := hExtractShift S₁ hCont_S1 hInv_S1 2
  obtain ⟨k₂₀, hk₂₀⟩ := hExtractShift S₂ hCont_S2 hInv_S2 0
  obtain ⟨k₂₁, hk₂₁⟩ := hExtractShift S₂ hCont_S2 hInv_S2 1
  obtain ⟨k₂₂, hk₂₂⟩ := hExtractShift S₂ hCont_S2 hInv_S2 2
  let v₁ : Fin 3 → ℤ := ![k₁₀, k₁₁, k₁₂]
  let v₂ : Fin 3 → ℤ := ![k₂₀, k₂₁, k₂₂]
  have hv₁_step : ∀ (u y z : ℝ) (i : Fin 3),
      F_til (u, y + 1, z) i = F_til (u, y, z) i + (v₁ i : ℝ) := by
    intro u y z i
    fin_cases i
    · simpa [v₁, S₁] using hk₁₀ (u, y, z)
    · simpa [v₁, S₁] using hk₁₁ (u, y, z)
    · simpa [v₁, S₁] using hk₁₂ (u, y, z)
  have hv₂_step : ∀ (u y z : ℝ) (i : Fin 3),
      F_til (u, y, z + 1) i = F_til (u, y, z) i + (v₂ i : ℝ) := by
    intro u y z i
    fin_cases i
    · simpa [v₂, S₂] using hk₂₀ (u, y, z)
    · simpa [v₂, S₂] using hk₂₁ (u, y, z)
    · simpa [v₂, S₂] using hk₂₂ (u, y, z)
  have hIntShift : ∀ (φ : ℝ → ℝ) (c : ℝ),
      (∀ r : ℝ, φ (r + 1) = φ r + c) →
      ∀ (m : ℤ) (r : ℝ), φ (r + (m : ℝ)) = φ r + (m : ℝ) * c := by
    intro φ c hstep m
    refine Int.induction_on m ?_ ?_ ?_
    · intro r; simp
    · intro n ih r
      have hcast : r + (((n : ℤ) + 1 : ℤ) : ℝ) = (r + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [hcast, hstep (r + ((n : ℤ) : ℝ)), ih r]
      push_cast
      ring
    · intro n ih r
      have h1 := hstep (r + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      have h2 := ih r
      push_cast at h2
      have hcast : (r + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = r + -(n : ℝ) := by push_cast; ring
      rw [hcast, h2] at h1
      push_cast at h1 ⊢
      linarith
  have hPer_F : ∀ (u y z : ℝ) (m₁ m₂ : ℤ) (i : Fin 3),
      F_til (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) i =
        F_til (u, y, z) i + (m₁ : ℝ) * (v₁ i : ℝ) + (m₂ : ℝ) * (v₂ i : ℝ) := by
    intro u y z m₁ m₂ i
    have h1 := hIntShift (fun r => F_til (u, r, z + (m₂ : ℝ)) i) (v₁ i : ℝ)
      (fun r => hv₁_step u r (z + (m₂ : ℝ)) i) m₁ y
    have h2 := hIntShift (fun r => F_til (u, y, r) i) (v₂ i : ℝ)
      (fun r => hv₂_step u y r i) m₂ z
    dsimp only at h1 h2
    linarith

  
  have hWindingZero : ∀ (k : ℤ) (H_c : ℝ × ℝ → AddCircle (1 : ℝ)) (q_star : AddCircle (1 : ℝ)),
      ContinuousOn H_c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H_c (s, 0) = H_c (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H_c (0, t) = QuotientAddGroup.mk ((k : ℝ) * t)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H_c (1, t) = q_star) →
      k = 0 := by
    intro k H_c q_star hCont_Hc hPer_Hc h0_Hc h1_Hc
    let H_u : C(↥unitInterval × ↥unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun st => H_c (st.1.1, st.2.1),
       hCont_Hc.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
         (fun st => ⟨st.1.2, st.2.2⟩)⟩
    let f_init : C(↥unitInterval, ℝ) :=
      ⟨fun t => (k : ℝ) * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
    have hH0 : ∀ t : ↥unitInterval,
        H_u (0, t) = (QuotientAddGroup.mk (f_init t) : AddCircle (1 : ℝ)) :=
      fun t => h0_Hc t.1 t.2
    let H_til := hc1.liftHomotopy H_u f_init hH0
    have hLifts : ∀ st : ↥unitInterval × ↥unitInterval,
        (QuotientAddGroup.mk (H_til st) : AddCircle (1 : ℝ)) = H_u st :=
      fun st => congr_fun (hc1.liftHomotopy_lifts H_u f_init hH0) st
    let Δ : ↥unitInterval → ℝ := fun s => H_til (s, 1) - H_til (s, 0)
    have hCont_Δ : Continuous Δ :=
      (H_til.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (H_til.continuous.comp (continuous_id.prodMk continuous_const))
    have hΔ0 : Δ 0 = (k : ℝ) := by
      dsimp only [Δ]
      rw [hc1.liftHomotopy_zero H_u f_init hH0 1, hc1.liftHomotopy_zero H_u f_init hH0 0]
      change (k : ℝ) * 1 - (k : ℝ) * 0 = (k : ℝ)
      ring
    have hΔ_const : Δ = fun _ => (k : ℝ) := by
      refine hc1.eq_of_comp_eq hCont_Δ continuous_const ?_ 0 hΔ0
      funext s
      change (QuotientAddGroup.mk (H_til (s, 1) - H_til (s, 0)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (k : ℝ)
      rw [QuotientAddGroup.mk_sub, hLifts (s, 1), hLifts (s, 0), hq1_int k]
      change H_c (s.1, 1) - H_c (s.1, 0) = 0
      rw [hPer_Hc s.1 s.2, sub_self]
    have hΔ1_eq_k : Δ 1 = (k : ℝ) := congr_fun hΔ_const 1
    let γ₁ : ↥unitInterval → ℝ := fun t => H_til (1, t)
    have hCont_γ1 : Continuous γ₁ :=
      H_til.continuous.comp (continuous_const.prodMk continuous_id)
    have hγ1_const : γ₁ = fun _ => H_til (1, 0) := by
      refine hc1.eq_of_comp_eq hCont_γ1 continuous_const ?_ 0 rfl
      funext t
      change (QuotientAddGroup.mk (H_til (1, t)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (H_til (1, 0))
      rw [hLifts (1, t), hLifts (1, 0)]
      change H_c (1, t.1) = H_c (1, 0)
      rw [h1_Hc t.1 t.2, h1_Hc 0 unitInterval.zero_mem]
    have hΔ1_eq_0 : Δ 1 = 0 := by
      dsimp only [Δ]
      have h11 : H_til (1, 1) = H_til (1, 0) := congr_fun hγ1_const 1
      linarith
    have hk_real : (k : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp hk_real

  have hIndep : ∀ a b : ℤ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hF_ab : F_til (1 / 2, (a : ℝ), (b : ℝ)) = F_til (1 / 2, 0, 0) := by
      ext i
      have hi : a * v₁ i + b * v₂ i = 0 := by
        have h := congr_fun hab i
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
      have hi_R : (a : ℝ) * (v₁ i : ℝ) + (b : ℝ) * (v₂ i : ℝ) = 0 := by exact_mod_cast hi
      have hp := hPer_F (1 / 2) 0 0 a b i
      rw [zero_add, zero_add] at hp
      linarith
    let β : ℝ → ℝ × wtTorus2 :=
      fun t => (1 / 2, (QuotientAddGroup.mk ((a : ℝ) * t), QuotientAddGroup.mk ((b : ℝ) * t)))
    have hCont_β : Continuous β :=
      continuous_const.prodMk
        ((hc1.continuous.comp (continuous_const.mul continuous_id)).prodMk
          (hc1.continuous.comp (continuous_const.mul continuous_id)))
    have hLoop_β : β 0 = β 1 := by
      dsimp only [β]
      rw [mul_zero, mul_zero, mul_one, mul_one, QuotientAddGroup.mk_zero, hq1_int a, hq1_int b]
    have hHalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := ⟨by norm_num, by norm_num⟩
    have hMaps_β : Set.MapsTo β (Set.Icc (0 : ℝ) 1) fc1sSlabDom :=
      fun _ _ => ⟨hHalf_mem, Set.mem_univ _⟩
    let H_T : ℝ × ℝ → Torus3 := fun st =>
      torus3Proj ((1 - st.1) • F_til (1 / 2, (a : ℝ) * st.2, (b : ℝ) * st.2) +
                  st.1 • F_til (1 / 2, 0, 0))
    have hCont_HT : Continuous H_T := by
      have hArg : Continuous (fun st : ℝ × ℝ =>
          ((1 / 2 : ℝ), ((a : ℝ) * st.2, (b : ℝ) * st.2))) :=
        continuous_const.prodMk
          ((continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_snd))
      exact hContTorus3Proj.comp
        (((continuous_const.sub continuous_fst).smul (hCont_F.comp hArg)).add
          (continuous_fst.smul continuous_const))
    have hNull_T : IsZHNullhomotopicLoopIn Set.univ (ψ₀ ∘ β) := by
      refine ⟨H_T, torus3Proj (F_til (1 / 2, 0, 0)), Set.mem_univ _,
        hCont_HT.continuousOn, fun _ _ _ _ => Set.mem_univ _, ?_, ?_⟩
      · intro s _
        dsimp only [H_T]
        rw [mul_zero, mul_zero, mul_one, mul_one, hF_ab]
      · intro t _
        constructor
        · dsimp only [H_T, Function.comp, β]
          rw [sub_zero, one_smul, zero_smul, add_zero, hProj_F (1 / 2) hHalf_mem]
        · dsimp only [H_T]
          rw [sub_self, zero_smul, one_smul, zero_add]
    obtain ⟨H_B, uq₀, _, hCont_HB, _, hPer_HB, hEnds_HB⟩ :=
      hPi1_ψ0 β hCont_β.continuousOn hLoop_β hMaps_β hNull_T
    have ha0 : a = 0 := by
      refine hWindingZero a (fun st => (H_B st).2.1) uq₀.2.1
        ((continuous_fst.comp continuous_snd).comp_continuousOn hCont_HB)
        (fun s hs => congr_arg (Prod.fst ∘ Prod.snd) (hPer_HB s hs))
        (fun t ht => congr_arg (Prod.fst ∘ Prod.snd) (hEnds_HB t ht).1)
        (fun t ht => congr_arg (Prod.fst ∘ Prod.snd) (hEnds_HB t ht).2)
    have hb0 : b = 0 := by
      refine hWindingZero b (fun st => (H_B st).2.2) uq₀.2.2
        ((continuous_snd.comp continuous_snd).comp_continuousOn hCont_HB)
        (fun s hs => congr_arg (Prod.snd ∘ Prod.snd) (hPer_HB s hs))
        (fun t ht => congr_arg (Prod.snd ∘ Prod.snd) (hEnds_HB t ht).1)
        (fun t ht => congr_arg (Prod.snd ∘ Prod.snd) (hEnds_HB t ht).2)
    exact ⟨ha0, hb0⟩

  
  have hBezout2 : ∀ (x y : ℤ), 0 < x.gcd y →
      let g := x.gcd y
      x.gcdA y * x + x.gcdB y * y = (g : ℤ) ∧
      -(y / (g : ℤ)) * x + (x / (g : ℤ)) * y = 0 ∧
      x.gcdA y * (x / (g : ℤ)) - x.gcdB y * (-(y / (g : ℤ))) = 1 := by
    intro x y hg
    dsimp only
    let g := x.gcd y
    let x' := x / (g : ℤ)
    let y' := y / (g : ℤ)
    have hx_div : x' * (g : ℤ) = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
    have hy_div : y' * (g : ℤ) = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
    have hab : (g : ℤ) = x * x.gcdA y + y * x.gcdB y := Int.gcd_eq_gcd_ab x y
    refine ⟨by linarith [hab], ?_, ?_⟩
    · calc -y' * x + x' * y
          = -y' * (x' * (g : ℤ)) + x' * (y' * (g : ℤ)) := by
              congr 1
              · rw [hx_div]
              · rw [hy_div]
        _ = 0 := by ring
    · have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
      have hmul : (x.gcdA y * x' - x.gcdB y * (-y')) * (g : ℤ) = 1 * (g : ℤ) := by
        calc (x.gcdA y * x' - x.gcdB y * (-y')) * (g : ℤ)
            = (x' * (g : ℤ)) * x.gcdA y + (y' * (g : ℤ)) * x.gcdB y := by ring
          _ = x * x.gcdA y + y * x.gcdB y := by rw [hx_div, hy_div]
          _ = 1 * (g : ℤ) := by linarith [hab]
      exact mul_right_cancel₀ hg_ne hmul

  have hUnimodCancel : ∀ (M : Matrix (Fin 3) (Fin 3) ℤ), M.det = 1 →
      ∀ z : Fin 3 → ℤ, M.mulVec z = 0 → z = 0 := by
    intro M hdet z hz
    calc z = (1 : Matrix (Fin 3) (Fin 3) ℤ).mulVec z := (Matrix.one_mulVec z).symm
      _ = (M.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)).mulVec z := by rw [hdet, one_smul]
      _ = (M.adjugate * M).mulVec z := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec z) := (Matrix.mulVec_mulVec z M.adjugate M).symm
      _ = M.adjugate.mulVec 0 := by rw [hz]
      _ = 0 := Matrix.mulVec_zero M.adjugate

  let a₀ := v₁ 0
  let b₀ := v₁ 1
  let g₁ := a₀.gcd b₀
  let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    if g₁ = 0 then 1
    else !![a₀.gcdA b₀, a₀.gcdB b₀, 0;
            -(b₀ / (g₁ : ℤ)), a₀ / (g₁ : ℤ), 0;
            0, 0, 1]
  have hU₁ : U₁.det = 1 ∧ (U₁.mulVec v₁) 1 = 0 := by
    by_cases hg₁ : g₁ = 0
    · have hb₀ : b₀ = 0 := (Int.gcd_eq_zero_iff.mp hg₁).2
      simp only [U₁, hg₁, ↓reduceIte, Matrix.det_one, Matrix.one_mulVec]
      exact ⟨trivial, hb₀⟩
    · have hg₁_pos : 0 < g₁ := Nat.pos_of_ne_zero hg₁
      obtain ⟨_, hAnn₁, hDet₁⟩ := hBezout2 a₀ b₀ hg₁_pos
      simp only [U₁, hg₁, ↓reduceIte]
      constructor
      · rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        linarith [hDet₁]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        change -(b₀ / (g₁ : ℤ)) * a₀ + (a₀ / (g₁ : ℤ)) * b₀ + 0 * v₁ 2 = 0
        linarith [hAnn₁]

  let u_vec := U₁.mulVec v₁
  let d₁ := (u_vec 0).gcd (u_vec 2)
  have hd₁_pos : 0 < d₁ := by
    by_contra hd₁_le
    have hd₁_zero : d₁ = 0 := Nat.eq_zero_of_not_pos hd₁_le
    obtain ⟨hu0, hu2⟩ := Int.gcd_eq_zero_iff.mp hd₁_zero
    have hu_eq : u_vec = 0 := by
      ext i
      fin_cases i
      · exact hu0
      · exact hU₁.2
      · exact hu2
    have hv₁_zero : v₁ = 0 := hUnimodCancel U₁ hU₁.1 v₁ hu_eq
    have hcomb : (1 : ℤ) • v₁ + (0 : ℤ) • v₂ = 0 := by simp [hv₁_zero]
    have h10 : (1 : ℤ) = 0 := (hIndep 1 0 hcomb).1
    omega

  obtain ⟨hBez₂, hAnn₂, hDet₂⟩ := hBezout2 (u_vec 0) (u_vec 2) hd₁_pos
  let U₂ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(u_vec 0).gcdA (u_vec 2), 0, (u_vec 0).gcdB (u_vec 2);
       0, 1, 0;
       -(u_vec 2 / (d₁ : ℤ)), 0, u_vec 0 / (d₁ : ℤ)]
  have hDet_U2 : U₂.det = 1 := by
    dsimp only [U₂]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linarith [hDet₂]
  let M₁₂ : Matrix (Fin 3) (Fin 3) ℤ := U₂ * U₁
  have hDet_M12 : M₁₂.det = 1 := by
    dsimp only [M₁₂]
    rw [Matrix.det_mul, hDet_U2, hU₁.1, mul_one]
  have hM12_v1 : M₁₂.mulVec v₁ = ![(d₁ : ℤ), 0, 0] := by
    change (U₂ * U₁).mulVec v₁ = ![(d₁ : ℤ), 0, 0]
    rw [← Matrix.mulVec_mulVec]
    change U₂.mulVec u_vec = ![(d₁ : ℤ), 0, 0]
    ext i
    fin_cases i <;> simp [U₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · exact hBez₂
    · exact hU₁.2
    · linarith [hAnn₂]

  let w := M₁₂.mulVec v₂
  let w₀ := w 0
  let w₁ := w 1
  let w₂ := w 2
  let g₃ := w₁.gcd w₂
  have hg₃_pos : 0 < g₃ := by
    by_contra hg₃_le
    have hg₃_zero : g₃ = 0 := Nat.eq_zero_of_not_pos hg₃_le
    obtain ⟨hw1, hw2⟩ := Int.gcd_eq_zero_iff.mp hg₃_zero
    let z : Fin 3 → ℤ := (-w₀) • v₁ + (d₁ : ℤ) • v₂
    have hMz : M₁₂.mulVec z = 0 := by
      dsimp only [z]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hM12_v1]
      change (-w₀) • ![(d₁ : ℤ), 0, 0] + (d₁ : ℤ) • w = 0
      ext i
      fin_cases i
      · change (-w₀) * (d₁ : ℤ) + (d₁ : ℤ) * w₀ = 0; ring
      · change (-w₀) * 0 + (d₁ : ℤ) * w₁ = 0; rw [hw1]; ring
      · change (-w₀) * 0 + (d₁ : ℤ) * w₂ = 0; rw [hw2]; ring
    have hz_zero : z = 0 := hUnimodCancel M₁₂ hDet_M12 z hMz
    have hd₁_int_zero : (d₁ : ℤ) = 0 := (hIndep (-w₀) (d₁ : ℤ) hz_zero).2
    omega

  obtain ⟨hBez₃, hAnn₃, hDet₃⟩ := hBezout2 w₁ w₂ hg₃_pos
  let U₃ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0;
       0, w₁.gcdA w₂, w₁.gcdB w₂;
       0, -(w₂ / (g₃ : ℤ)), w₁ / (g₃ : ℤ)]
  have hDet_U3 : U₃.det = 1 := by
    dsimp only [U₃]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    linarith [hDet₃]
  let P_cyc : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(0 : ℤ), 0, 1;
       1, 0, 0;
       0, 1, 0]
  have hDet_Pcyc : P_cyc.det = 1 := by
    simp [P_cyc, Matrix.det_fin_three]
  let P₀ : Matrix (Fin 3) (Fin 3) ℤ := P_cyc * U₃ * M₁₂
  have hDet_P0 : P₀.det = 1 := by
    dsimp only [P₀]
    rw [Matrix.det_mul, Matrix.det_mul, hDet_Pcyc, hDet_U3, hDet_M12, mul_one, mul_one]
  have hP0_v1 : P₀.mulVec v₁ = ![0, (d₁ : ℤ), 0] := by
    dsimp only [P₀]
    rw [← Matrix.mulVec_mulVec, hM12_v1, ← Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;>
      simp [P_cyc, U₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP0_v2 : P₀.mulVec v₂ = ![0, w₀, (g₃ : ℤ)] := by
    dsimp only [P₀]
    rw [← Matrix.mulVec_mulVec]
    change (P_cyc * U₃).mulVec w = ![0, w₀, (g₃ : ℤ)]
    rw [← Matrix.mulVec_mulVec]
    have hU3_w : U₃.mulVec w = ![w₀, (g₃ : ℤ), 0] := by
      ext i
      fin_cases i <;> simp [U₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · rfl
      · exact hBez₃
      · rw [← neg_mul]; exact hAnn₃
    rw [hU3_w]
    ext i
    fin_cases i <;>
      simp [P_cyc, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

  
  refine ⟨hEndoAlg, v₁, v₂, P₀, d₁, g₃, w₀, hDet_P0, hd₁_pos, hg₃_pos, hP0_v1, hP0_v2, ?_⟩
  intro A d g hd hg hv1_0 hv1_1 hv1_2 hv2_0 hv2_1 hv2_2
  obtain ⟨k₁, hk₁⟩ := hv1_1
  obtain ⟨l₁, hl₁⟩ := hv1_2
  obtain ⟨k₂, hk₂⟩ := hv2_1
  obtain ⟨l₂, hl₂⟩ := hv2_2
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)

  have hRealEndo_coord : ∀ x : R3,
      fc1sRealEndo A x 0 = (A 0 0 : ℝ) * x 0 + (A 0 1 : ℝ) * x 1 + (A 0 2 : ℝ) * x 2 ∧
      fc1sRealEndo A x 1 = (A 1 0 : ℝ) * x 0 + (A 1 1 : ℝ) * x 1 + (A 1 2 : ℝ) * x 2 ∧
      fc1sRealEndo A x 2 = (A 2 0 : ℝ) * x 0 + (A 2 1 : ℝ) * x 1 + (A 2 2 : ℝ) * x 2 := by
    intro x
    simp [fc1sRealEndo, BraidClosure.mkR3]

  let AF : ℝ × ℝ × ℝ → R3 := fun x => fc1sRealEndo A (F_til x)
  have hCont_AF : Continuous AF := by
    have hRowR : ∀ i : Fin 3, Continuous (fun x : ℝ × ℝ × ℝ =>
        (A i 0 : ℝ) * F_til x 0 + (A i 1 : ℝ) * F_til x 1 + (A i 2 : ℝ) * F_til x 2) :=
      fun i =>
        (((continuous_const.mul ((hContCoord 0).comp hCont_F)).add
          (continuous_const.mul ((hContCoord 1).comp hCont_F))).add
          (continuous_const.mul ((hContCoord 2).comp hCont_F)))
    exact hContMkR3 _ _ _ (hRowR 0) (hRowR 1) (hRowR 2)

  let G : ℝ × ℝ × ℝ → ℝ × wtTorus2 := fun x => fc1sCovLift d g (AF x)
  have hCont_G : Continuous G :=
    ((hContCoord 0).comp hCont_AF).prodMk
      ((hc1.continuous.comp (((hContCoord 1).comp hCont_AF).div_const (d : ℝ))).prodMk
        (hc1.continuous.comp (((hContCoord 2).comp hCont_AF).div_const (g : ℝ))))

  have hAF_per : ∀ (u y z : ℝ) (m₁ m₂ : ℤ) (i : Fin 3),
      AF (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) i =
        AF (u, y, z) i + (m₁ : ℝ) * ((A.mulVec v₁) i : ℝ) + (m₂ : ℝ) * ((A.mulVec v₂) i : ℝ) := by
    intro u y z m₁ m₂ i
    have hp0 := hPer_F u y z m₁ m₂ 0
    have hp1 := hPer_F u y z m₁ m₂ 1
    have hp2 := hPer_F u y z m₁ m₂ 2
    obtain ⟨hAF0', hAF1', hAF2'⟩ := hRealEndo_coord (F_til (u, y + (m₁ : ℝ), z + (m₂ : ℝ)))
    obtain ⟨hAF0, hAF1, hAF2⟩ := hRealEndo_coord (F_til (u, y, z))
    fin_cases i
    · change fc1sRealEndo A (F_til (u, y + (m₁ : ℝ), z + (m₂ : ℝ))) 0 =
        fc1sRealEndo A (F_til (u, y, z)) 0 +
          (m₁ : ℝ) * ((A.mulVec v₁) 0 : ℝ) + (m₂ : ℝ) * ((A.mulVec v₂) 0 : ℝ)
      rw [hAF0', hAF0, hp0, hp1, hp2]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
      ring
    · change fc1sRealEndo A (F_til (u, y + (m₁ : ℝ), z + (m₂ : ℝ))) 1 =
        fc1sRealEndo A (F_til (u, y, z)) 1 +
          (m₁ : ℝ) * ((A.mulVec v₁) 1 : ℝ) + (m₂ : ℝ) * ((A.mulVec v₂) 1 : ℝ)
      rw [hAF1', hAF1, hp0, hp1, hp2]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
      ring
    · change fc1sRealEndo A (F_til (u, y + (m₁ : ℝ), z + (m₂ : ℝ))) 2 =
        fc1sRealEndo A (F_til (u, y, z)) 2 +
          (m₁ : ℝ) * ((A.mulVec v₁) 2 : ℝ) + (m₂ : ℝ) * ((A.mulVec v₂) 2 : ℝ)
      rw [hAF2', hAF2, hp0, hp1, hp2]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
      ring

  have hG_per : ∀ (u y z : ℝ) (m₁ m₂ : ℤ),
      G (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) = G (u, y, z) := by
    intro u y z m₁ m₂
    have h0 := hAF_per u y z m₁ m₂ 0
    have h1 := hAF_per u y z m₁ m₂ 1
    have h2 := hAF_per u y z m₁ m₂ 2
    rw [hv1_0, hv2_0, Int.cast_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
    rw [hk₁, hk₂] at h1
    rw [hl₁, hl₂] at h2
    have h1_div : AF (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) 1 / (d : ℝ) =
        AF (u, y, z) 1 / (d : ℝ) + ((m₁ * k₁ + m₂ * k₂ : ℤ) : ℝ) := by
      rw [h1]
      push_cast
      field_simp [hd_ne]
      ring
    have h2_div : AF (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) 2 / (g : ℝ) =
        AF (u, y, z) 2 / (g : ℝ) + ((m₁ * l₁ + m₂ * l₂ : ℤ) : ℝ) := by
      rw [h2]
      push_cast
      field_simp [hg_ne]
      ring
    dsimp only [G, fc1sCovLift]
    ext
    · exact h0
    · change (QuotientAddGroup.mk (AF (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) 1 / (d : ℝ)) :
          AddCircle (1 : ℝ)) = QuotientAddGroup.mk (AF (u, y, z) 1 / (d : ℝ))
      rw [h1_div, QuotientAddGroup.mk_add, hq1_int (m₁ * k₁ + m₂ * k₂), add_zero]
    · change (QuotientAddGroup.mk (AF (u, y + (m₁ : ℝ), z + (m₂ : ℝ)) 2 / (g : ℝ)) :
          AddCircle (1 : ℝ)) = QuotientAddGroup.mk (AF (u, y, z) 2 / (g : ℝ))
      rw [h2_div, QuotientAddGroup.mk_add, hq1_int (m₁ * l₁ + m₂ * l₂), add_zero]

  let s_R : AddCircle (1 : ℝ) → ℝ := fun q => Classical.choose (QuotientAddGroup.mk_surjective q)
  have hs_R : ∀ q : AddCircle (1 : ℝ),
      (QuotientAddGroup.mk (s_R q) : AddCircle (1 : ℝ)) = q :=
    fun q => Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2 := fun uq => G (uq.1, (s_R uq.2.1, s_R uq.2.2))
  let π_all : ℝ × ℝ × ℝ → ℝ × wtTorus2 :=
    Prod.map id (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk)
  have hπ_open : IsOpenMap π_all :=
    IsOpenMap.id.prodMap (hc1.isOpenMap.prodMap hc1.isOpenMap)
  have hπ_surj : Function.Surjective π_all := by
    rintro ⟨u, q₁, q₂⟩
    exact ⟨(u, (s_R q₁, s_R q₂)), by simp [π_all, hs_R q₁, hs_R q₂]⟩
  have hπ_comp : ∀ x : ℝ × ℝ × ℝ, ψ_hat (π_all x) = G x := by
    rintro ⟨u, y, z⟩
    have hy0 : (QuotientAddGroup.mk (s_R (QuotientAddGroup.mk y) - y) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hs_R (QuotientAddGroup.mk y), sub_self]
    have hz0 : (QuotientAddGroup.mk (s_R (QuotientAddGroup.mk z) - z) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hs_R (QuotientAddGroup.mk z), sub_self]
    obtain ⟨m₁, hm₁⟩ := hq1_zero_iff _ hy0
    obtain ⟨m₂, hm₂⟩ := hq1_zero_iff _ hz0
    have hy_eq : s_R (QuotientAddGroup.mk y) = y + (m₁ : ℝ) := by linarith
    have hz_eq : s_R (QuotientAddGroup.mk z) = z + (m₂ : ℝ) := by linarith
    change G (u, (s_R (QuotientAddGroup.mk y), s_R (QuotientAddGroup.mk z))) = G (u, (y, z))
    rw [hy_eq, hz_eq]
    exact hG_per u y z m₁ m₂

  have hCont_ψhat : Continuous ψ_hat := by
    rw [continuous_def]
    intro W hW
    have hPreEq : π_all ⁻¹' (ψ_hat ⁻¹' W) = G ⁻¹' W := by
      ext x
      simp only [Set.mem_preimage, hπ_comp x]
    have hImgEq : ψ_hat ⁻¹' W = π_all '' (G ⁻¹' W) := by
      rw [← hPreEq, Set.image_preimage_eq _ hπ_surj]
    rw [hImgEq]
    exact hπ_open (G ⁻¹' W) (hW.preimage hCont_G)

  have hCovRightInv : ∀ y : R3, fc1sCovProj d g (fc1sCovLift d g y) = torus3Proj y := by
    intro y
    dsimp only [fc1sCovProj, fc1sCovLift, torus3Proj]
    have h1 : d • (QuotientAddGroup.mk (y 1 / (d : ℝ)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (y 1) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hd_ne]
    have h2 : g • (QuotientAddGroup.mk (y 2 / (g : ℝ)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (y 2) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hg_ne]
    rw [h1, h2]

  have hRealEndoProj : ∀ y : R3, torus3Proj (fc1sRealEndo A y) = fc1sTorusEndo A (torus3Proj y) := by
    intro y
    obtain ⟨hc0, hc1', hc2⟩ := hRealEndo_coord y
    have hRowProj : ∀ a0 a1 a2 : ℤ,
        (QuotientAddGroup.mk ((a0 : ℝ) * y 0 + (a1 : ℝ) * y 1 + (a2 : ℝ) * y 2) :
          AddCircle (1 : ℝ)) =
          a0 • QuotientAddGroup.mk (y 0) + a1 • QuotientAddGroup.mk (y 1) +
            a2 • QuotientAddGroup.mk (y 2) := by
      intro a0 a1 a2
      simp only [← zsmul_eq_mul, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]
    dsimp only [torus3Proj, fc1sTorusEndo]
    rw [hc0, hc1', hc2, hRowProj, hRowProj, hRowProj]

  refine ⟨ψ_hat, hCont_ψhat.continuousOn, ?_⟩
  rintro ⟨u, q₁, q₂⟩ ⟨hu, _⟩
  change fc1sCovProj d g (fc1sCovLift d g (fc1sRealEndo A (F_til (u, (s_R q₁, s_R q₂))))) =
    fc1sTorusEndo A (ψ₀ (u, (q₁, q₂)))
  rw [hCovRightInv, hRealEndoProj, hProj_F u hu (s_R q₁) (s_R q₂), hs_R q₁, hs_R q₂]


theorem fc1s_covering_separation_and_fund_domain : ∀ (d g : ℕ) (ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2),
      0 < d →
      0 < g →
      ContinuousOn ψ_hat fc1sSlabDom →
      Set.InjOn (fc1sCovProj d g ∘ ψ_hat) fc1sSlabDom →
      IsOpen ((fc1sCovProj d g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) →
      IsPreconnected ((Set.univ : Set Torus3) \
        ((fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) →
      (d = 1 ∧ g = 1) ∧
      ∃ s_Ω₀ : Torus3 → ℝ × wtTorus2,
        let S_core_T := (fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)
        ContinuousOn s_Ω₀ ((Set.univ : Set Torus3) \ S_core_T) ∧
        (∀ p ∈ (Set.univ : Set Torus3) \ S_core_T,
          (QuotientAddGroup.mk (s_Ω₀ p).1, (s_Ω₀ p).2) = p) :=
by
  classical
  intro d g ψ_hat hd hg hCont hInj hOpen hPre
  have _hFact1 : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hOpen_q1 : IsOpenMap q1 := hc1.isOpenMap
  have hSurj_q1 : Function.Surjective q1 := QuotientAddGroup.mk_surjective
  have hq1_zero : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    have h := AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := a)
    simpa [q1, zsmul_eq_mul, mul_one] using h
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k => (hq1_zero (k : ℝ)).mpr ⟨k, rfl⟩
  have hq1_add : ∀ a b : ℝ, q1 (a + b) = q1 a + q1 b := fun a b => QuotientAddGroup.mk_add _ a b
  have hq1_sub : ∀ a b : ℝ, q1 (a - b) = q1 a - q1 b := fun a b => QuotientAddGroup.mk_sub _ a b
  have hq1_0 : q1 0 = 0 := by simpa using hq1_int 0
  have hq1_nsmul : ∀ (n : ℕ) (a : ℝ), n • q1 a = q1 ((n : ℝ) * a) := by
    intro n a
    change n • (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((n : ℝ) * a)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

  have hd_r_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hg_r_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hd_z_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  have hg_z_pos : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg

  
  
  
  have hCont_proj : Continuous (fc1sCovProj d g) := by
    refine (hCont_q1.comp continuous_fst).prodMk ?_
    exact ((continuous_nsmul d).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_nsmul g).comp (continuous_snd.comp continuous_snd))

  have hOpen_proj : IsOpenMap (fc1sCovProj d g) := by
    let π₃ : ℝ × ℝ × ℝ → Torus3 := Prod.map q1 (Prod.map q1 q1)
    let ℓ : ℝ × ℝ × ℝ → ℝ × wtTorus2 :=
      fun x => (x.1, (q1 (x.2.1 / (d : ℝ)), q1 (x.2.2 / (g : ℝ))))
    have hOpen_π₃ : IsOpenMap π₃ := hOpen_q1.prodMap (hOpen_q1.prodMap hOpen_q1)
    have hCont_ℓ : Continuous ℓ :=
      continuous_fst.prodMk
        (((hCont_q1.comp ((continuous_fst.comp continuous_snd).div_const (d : ℝ)))).prodMk
         ((hCont_q1.comp ((continuous_snd.comp continuous_snd).div_const (g : ℝ)))))
    have hSurj_ℓ : Function.Surjective ℓ := by
      rintro ⟨r, a₁, a₂⟩
      obtain ⟨y₁, rfl⟩ := hSurj_q1 a₁
      obtain ⟨y₂, rfl⟩ := hSurj_q1 a₂
      refine ⟨(r, (d : ℝ) * y₁, (g : ℝ) * y₂), ?_⟩
      dsimp [ℓ]
      rw [mul_div_cancel_left₀ y₁ hd_r_ne, mul_div_cancel_left₀ y₂ hg_r_ne]
    have hComp_ℓ : fc1sCovProj d g ∘ ℓ = π₃ := by
      funext ⟨x₀, x₁, x₂⟩
      dsimp [fc1sCovProj, ℓ, π₃, Prod.map]
      change (q1 x₀, d • q1 (x₁ / (d : ℝ)), g • q1 (x₂ / (g : ℝ))) = (q1 x₀, q1 x₁, q1 x₂)
      rw [hq1_nsmul, hq1_nsmul, mul_div_cancel₀ x₁ hd_r_ne, mul_div_cancel₀ x₂ hg_r_ne]
    intro U hU
    rw [← Set.image_preimage_eq U hSurj_ℓ, ← Set.image_comp, hComp_ℓ]
    exact hOpen_π₃ _ (hU.preimage hCont_ℓ)

  let act : (ℤ × ℤ × ℤ) → (ℝ × wtTorus2) → (ℝ × wtTorus2) :=
    fun v rq =>
      (rq.1 + (v.1 : ℝ),
       (rq.2.1 + q1 ((v.2.1 : ℝ) / (d : ℝ)),
        rq.2.2 + q1 ((v.2.2 : ℝ) / (g : ℝ))))
  let isTriv : (ℤ × ℤ × ℤ) → Prop :=
    fun v => v.1 = 0 ∧ (d : ℤ) ∣ v.2.1 ∧ (g : ℤ) ∣ v.2.2

  have hAct_zero : ∀ x : ℝ × wtTorus2, act 0 x = x := by
    rintro ⟨r, a₁, a₂⟩
    dsimp [act]
    change (r + ((0 : ℤ) : ℝ), (a₁ + q1 (((0 : ℤ) : ℝ) / (d : ℝ)), a₂ + q1 (((0 : ℤ) : ℝ) / (g : ℝ)))) =
      (r, (a₁, a₂))
    simp [hq1_0]

  have hAct_add : ∀ (u v : ℤ × ℤ × ℤ) (x : ℝ × wtTorus2),
      act (u + v) x = act u (act v x) := by
    rintro ⟨u₀, u₁, u₂⟩ ⟨v₀, v₁, v₂⟩ ⟨r, a₁, a₂⟩
    dsimp [act]
    have h0 : r + ((u₀ + v₀ : ℤ) : ℝ) = r + (v₀ : ℝ) + (u₀ : ℝ) := by push_cast; ring
    have h1 : ((u₁ + v₁ : ℤ) : ℝ) / (d : ℝ) = (v₁ : ℝ) / (d : ℝ) + (u₁ : ℝ) / (d : ℝ) := by
      push_cast; ring
    have h2 : ((u₂ + v₂ : ℤ) : ℝ) / (g : ℝ) = (v₂ : ℝ) / (g : ℝ) + (u₂ : ℝ) / (g : ℝ) := by
      push_cast; ring
    change (r + ((u₀ + v₀ : ℤ) : ℝ),
            (a₁ + q1 (((u₁ + v₁ : ℤ) : ℝ) / (d : ℝ)),
             a₂ + q1 (((u₂ + v₂ : ℤ) : ℝ) / (g : ℝ)))) = _
    rw [h0, h1, h2, hq1_add, hq1_add, add_assoc, add_assoc, add_assoc]

  have hCont_act : ∀ v : ℤ × ℤ × ℤ, Continuous (act v) := by
    intro v
    refine (continuous_fst.add continuous_const).prodMk ?_
    exact (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
           ((continuous_snd.comp continuous_snd).add continuous_const))

  let e_act : (ℤ × ℤ × ℤ) → ((ℝ × wtTorus2) ≃ₜ (ℝ × wtTorus2)) := fun v =>
    { toFun := act v
      invFun := act (-v)
      left_inv := fun x => by rw [← hAct_add, neg_add_cancel, hAct_zero]
      right_inv := fun x => by rw [← hAct_add, add_neg_cancel, hAct_zero]
      continuous_toFun := hCont_act v
      continuous_invFun := hCont_act (-v) }

  have hOpen_act : ∀ (v : ℤ × ℤ × ℤ) {S : Set (ℝ × wtTorus2)}, IsOpen S → IsOpen (act v '' S) :=
    fun v _ hS => (e_act v).isOpenMap _ hS

  have hAct_iter : ∀ (v : ℤ × ℤ × ℤ) (n : ℕ) (x : ℝ × wtTorus2),
      (act v)^[n] x = act ((n : ℤ) • v) x := by
    intro v n
    induction n with
    | zero =>
      intro x
      simp [hAct_zero]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, ← hAct_add]
      have hsmul : v + (n : ℤ) • v = ((n + 1 : ℕ) : ℤ) • v := by
        push_cast
        rw [add_smul, one_smul, add_comm]
      rw [hsmul]

  have hProj_act : ∀ (v : ℤ × ℤ × ℤ) (x : ℝ × wtTorus2),
      fc1sCovProj d g (act v x) = fc1sCovProj d g x := by
    rintro ⟨v₀, v₁, v₂⟩ ⟨r, a₁, a₂⟩
    dsimp [fc1sCovProj, act]
    change (q1 (r + (v₀ : ℝ)),
            d • (a₁ + q1 ((v₁ : ℝ) / (d : ℝ))),
            g • (a₂ + q1 ((v₂ : ℝ) / (g : ℝ)))) = (q1 r, d • a₁, g • a₂)
    rw [hq1_add, hq1_int v₀, add_zero,
        nsmul_add, hq1_nsmul, mul_div_cancel₀ _ hd_r_ne, hq1_int v₁, add_zero,
        nsmul_add, hq1_nsmul, mul_div_cancel₀ _ hg_r_ne, hq1_int v₂, add_zero]

  have hAct_fix_iff : ∀ (v : ℤ × ℤ × ℤ) (x : ℝ × wtTorus2),
      act v x = x ↔ isTriv v := by
    rintro ⟨v₀, v₁, v₂⟩ ⟨r, a₁, a₂⟩
    dsimp [act, isTriv]
    constructor
    · intro hEq
      rcases Prod.mk.inj hEq with ⟨h0, h12⟩
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      have hv0_r : (v₀ : ℝ) = 0 := by linarith
      have hv0 : v₀ = 0 := Int.cast_eq_zero.mp hv0_r
      have hq1_v1 : q1 ((v₁ : ℝ) / (d : ℝ)) = 0 := by
        have h' := congrArg (-a₁ + ·) h1; simpa using h'
      have hq1_v2 : q1 ((v₂ : ℝ) / (g : ℝ)) = 0 := by
        have h' := congrArg (-a₂ + ·) h2; simpa using h'
      obtain ⟨k₁, hk₁⟩ := (hq1_zero _).mp hq1_v1
      obtain ⟨k₂, hk₂⟩ := (hq1_zero _).mp hq1_v2
      have hdvd1 : (d : ℤ) ∣ v₁ := by
        refine ⟨k₁, ?_⟩
        have hr : (v₁ : ℝ) = ((d : ℤ) * k₁ : ℤ) := by
          push_cast
          calc (v₁ : ℝ) = ((v₁ : ℝ) / (d : ℝ)) * (d : ℝ) := (div_mul_cancel₀ _ hd_r_ne).symm
            _ = (k₁ : ℝ) * (d : ℝ) := by rw [← hk₁]
            _ = (d : ℝ) * (k₁ : ℝ) := mul_comm _ _
        exact_mod_cast hr
      have hdvd2 : (g : ℤ) ∣ v₂ := by
        refine ⟨k₂, ?_⟩
        have hr : (v₂ : ℝ) = ((g : ℤ) * k₂ : ℤ) := by
          push_cast
          calc (v₂ : ℝ) = ((v₂ : ℝ) / (g : ℝ)) * (g : ℝ) := (div_mul_cancel₀ _ hg_r_ne).symm
            _ = (k₂ : ℝ) * (g : ℝ) := by rw [← hk₂]
            _ = (g : ℝ) * (k₂ : ℝ) := mul_comm _ _
        exact_mod_cast hr
      exact ⟨hv0, hdvd1, hdvd2⟩
    · rintro ⟨rfl, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩⟩
      have h1 : (((d : ℤ) * k₁ : ℤ) : ℝ) / (d : ℝ) = (k₁ : ℝ) := by
        push_cast; exact mul_div_cancel_left₀ (k₁ : ℝ) hd_r_ne
      have h2 : (((g : ℤ) * k₂ : ℤ) : ℝ) / (g : ℝ) = (k₂ : ℝ) := by
        push_cast; exact mul_div_cancel_left₀ (k₂ : ℝ) hg_r_ne
      ext
      · simp
      · dsimp; rw [h1, hq1_int k₁, add_zero]
      · dsimp; rw [h2, hq1_int k₂, add_zero]

  have hCov_fiber : ∀ x y : ℝ × wtTorus2,
      fc1sCovProj d g x = fc1sCovProj d g y →
      ∃ v : ℤ × ℤ × ℤ,
        0 ≤ v.2.1 ∧ v.2.1 < (d : ℤ) ∧
        0 ≤ v.2.2 ∧ v.2.2 < (g : ℤ) ∧
        x = act v y := by
    rintro ⟨rx, ax₁, ax₂⟩ ⟨ry, ay₁, ay₂⟩ hEq
    dsimp [fc1sCovProj] at hEq
    rcases Prod.mk.inj hEq with ⟨h0, h12⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    have h0_sub : q1 (rx - ry) = 0 := by
      rw [hq1_sub, sub_eq_zero]; exact h0
    obtain ⟨m, hm⟩ := (hq1_zero _).mp h0_sub
    obtain ⟨ux₁, rfl⟩ := hSurj_q1 ax₁
    obtain ⟨uy₁, rfl⟩ := hSurj_q1 ay₁
    obtain ⟨ux₂, rfl⟩ := hSurj_q1 ax₂
    obtain ⟨uy₂, rfl⟩ := hSurj_q1 ay₂
    have h1_sub : q1 ((d : ℝ) * (ux₁ - uy₁)) = 0 := by
      have h1' : q1 ((d : ℝ) * ux₁) = q1 ((d : ℝ) * uy₁) := by
        simpa only [hq1_nsmul] using h1
      rw [show (d : ℝ) * (ux₁ - uy₁) = (d : ℝ) * ux₁ - (d : ℝ) * uy₁ by ring,
          hq1_sub, sub_eq_zero]
      exact h1'
    have h2_sub : q1 ((g : ℝ) * (ux₂ - uy₂)) = 0 := by
      have h2' : q1 ((g : ℝ) * ux₂) = q1 ((g : ℝ) * uy₂) := by
        simpa only [hq1_nsmul] using h2
      rw [show (g : ℝ) * (ux₂ - uy₂) = (g : ℝ) * ux₂ - (g : ℝ) * uy₂ by ring,
          hq1_sub, sub_eq_zero]
      exact h2'
    obtain ⟨k₁, hk₁⟩ := (hq1_zero _).mp h1_sub
    obtain ⟨k₂, hk₂⟩ := (hq1_zero _).mp h2_sub
    let r₁ : ℤ := k₁ % (d : ℤ)
    let q₁_z : ℤ := k₁ / (d : ℤ)
    let r₂ : ℤ := k₂ % (g : ℤ)
    let q₂_z : ℤ := k₂ / (g : ℤ)
    have hr₁_nn : 0 ≤ r₁ := Int.emod_nonneg k₁ (ne_of_gt hd_z_pos)
    have hr₁_lt : r₁ < (d : ℤ) := Int.emod_lt_of_pos k₁ hd_z_pos
    have hr₂_nn : 0 ≤ r₂ := Int.emod_nonneg k₂ (ne_of_gt hg_z_pos)
    have hr₂_lt : r₂ < (g : ℤ) := Int.emod_lt_of_pos k₂ hg_z_pos
    have hk₁_decomp : r₁ + (d : ℤ) * q₁_z = k₁ := Int.emod_add_mul_ediv k₁ (d : ℤ)
    have hk₂_decomp : r₂ + (g : ℤ) * q₂_z = k₂ := Int.emod_add_mul_ediv k₂ (g : ℤ)
    refine ⟨(m, r₁, r₂), hr₁_nn, hr₁_lt, hr₂_nn, hr₂_lt, ?_⟩
    dsimp [act]
    have hux₁ : ux₁ = uy₁ + (r₁ : ℝ) / (d : ℝ) + (q₁_z : ℝ) := by
      have hk₁_r : (r₁ : ℝ) + (d : ℝ) * (q₁_z : ℝ) = (k₁ : ℝ) := by exact_mod_cast hk₁_decomp
      have hmul : (d : ℝ) * (ux₁ - uy₁) = (r₁ : ℝ) + (d : ℝ) * (q₁_z : ℝ) := hk₁.symm.trans hk₁_r.symm
      have hdiv : ux₁ - uy₁ = ((r₁ : ℝ) + (d : ℝ) * (q₁_z : ℝ)) / (d : ℝ) := by
        rw [← hmul, mul_div_cancel_left₀ _ hd_r_ne]
      have hdiv2 : ((r₁ : ℝ) + (d : ℝ) * (q₁_z : ℝ)) / (d : ℝ) = (r₁ : ℝ) / (d : ℝ) + (q₁_z : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hd_r_ne]
      linarith
    have hux₂ : ux₂ = uy₂ + (r₂ : ℝ) / (g : ℝ) + (q₂_z : ℝ) := by
      have hk₂_r : (r₂ : ℝ) + (g : ℝ) * (q₂_z : ℝ) = (k₂ : ℝ) := by exact_mod_cast hk₂_decomp
      have hmul : (g : ℝ) * (ux₂ - uy₂) = (r₂ : ℝ) + (g : ℝ) * (q₂_z : ℝ) := hk₂.symm.trans hk₂_r.symm
      have hdiv : ux₂ - uy₂ = ((r₂ : ℝ) + (g : ℝ) * (q₂_z : ℝ)) / (g : ℝ) := by
        rw [← hmul, mul_div_cancel_left₀ _ hg_r_ne]
      have hdiv2 : ((r₂ : ℝ) + (g : ℝ) * (q₂_z : ℝ)) / (g : ℝ) = (r₂ : ℝ) / (g : ℝ) + (q₂_z : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hg_r_ne]
      linarith
    ext
    · dsimp; linarith
    · dsimp; rw [hux₁, hq1_add, hq1_add, hq1_int q₁_z, add_zero]
    · dsimp; rw [hux₂, hq1_add, hq1_add, hq1_int q₂_z, add_zero]

  have hGamma_nonTriv : ∀ v : ℤ × ℤ × ℤ,
      0 ≤ v.2.1 → v.2.1 < (d : ℤ) → 0 ≤ v.2.2 → v.2.2 < (g : ℤ) → v ≠ 0 → ¬ isTriv v := by
    rintro ⟨v₀, v₁, v₂⟩ hv1_nn hv1_lt hv2_nn hv2_lt hv_ne ⟨hv0, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    dsimp at hv1_nn hv1_lt hv2_nn hv2_lt hv0 hk₁ hk₂
    have hv1_0 : v₁ = 0 := by
      rcases lt_trichotomy k₁ 0 with hkneg | rfl | hkpos
      · exfalso; nlinarith
      · linarith
      · exfalso; nlinarith
    have hv2_0 : v₂ = 0 := by
      rcases lt_trichotomy k₂ 0 with hkneg | rfl | hkpos
      · exfalso; nlinarith
      · linarith
      · exfalso; nlinarith
    exact hv_ne (by subst hv0 hv1_0 hv2_0; rfl)

  let K_hat₀ : Set (ℝ × wtTorus2) := ψ_hat '' fc1sSlabDom
  let U₁ : Set (ℝ × wtTorus2) := ψ_hat '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)
  let S_hat₀ : Set (ℝ × wtTorus2) := ψ_hat '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)

  have hIoo_sub : (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    exact ⟨⟨le_of_lt hu.1, le_of_lt hu.2⟩, hq⟩
  have hHalf_sub : ({(1 / 2 : ℝ)} ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    dsimp at hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨⟨by norm_num, by norm_num⟩, hq⟩

  have hComp_dom : IsCompact fc1sSlabDom := isCompact_Icc.prod isCompact_univ
  have hComp_K : IsCompact K_hat₀ := hComp_dom.image_of_continuousOn hCont
  have hClosed_K : IsClosed K_hat₀ := hComp_K.isClosed

  have hInj_ψ : Set.InjOn ψ_hat fc1sSlabDom := by
    intro u₁ hu₁ u₂ hu₂ hEq
    exact hInj hu₁ hu₂ (congrArg (fc1sCovProj d g) hEq)

  have _hCompSpace_dom : CompactSpace ↥fc1sSlabDom := isCompact_iff_compactSpace.mp hComp_dom
  let e_slab : ↥fc1sSlabDom ≃ ↥K_hat₀ :=
    Equiv.ofBijective
      (fun u => ⟨ψ_hat u.1, ⟨u.1, u.2, rfl⟩⟩)
      ⟨fun u₁ u₂ h => Subtype.ext (hInj_ψ u₁.2 u₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, u, hu, hux⟩ => ⟨⟨u, hu⟩, Subtype.ext hux⟩⟩
  have hCont_eslab : Continuous ⇑e_slab :=
    (hCont.comp_continuous continuous_subtype_val (fun u => u.2)).subtype_mk _
  have hCont_eslab_symm : Continuous ⇑e_slab.symm :=
    hCont_eslab.continuous_symm_of_equiv_compact_to_t2
  let φ_hat : ℝ × wtTorus2 → ℝ × wtTorus2 := fun x =>
    if hx : x ∈ K_hat₀ then (e_slab.symm ⟨x, hx⟩).1 else (1 / 2, 0)
  have hCont_φ : ContinuousOn φ_hat K_hat₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K_hat₀.domRestrict φ_hat = fun x : ↥K_hat₀ => (e_slab.symm x).1 := by
      funext ⟨x, hx⟩
      change (if hx' : x ∈ K_hat₀ then (e_slab.symm ⟨x, hx'⟩).1 else (1 / 2, 0)) =
        (e_slab.symm ⟨x, hx⟩).1
      simp only [hx, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eslab_symm
  have hφ_mem : ∀ x ∈ K_hat₀, φ_hat x ∈ fc1sSlabDom := by
    intro x hx; dsimp [φ_hat]; simp only [hx, ↓reduceDIte]; exact (e_slab.symm ⟨x, hx⟩).2
  have hφ_right : ∀ x ∈ K_hat₀, ψ_hat (φ_hat x) = x := by
    intro x hx; dsimp [φ_hat]; simp only [hx, ↓reduceDIte]
    exact Subtype.ext_iff.mp (e_slab.apply_symm_apply ⟨x, hx⟩)
  have hφ_left : ∀ uq ∈ fc1sSlabDom, φ_hat (ψ_hat uq) = uq := by
    intro uq huq
    have hx : ψ_hat uq ∈ K_hat₀ := ⟨uq, huq, rfl⟩
    dsimp [φ_hat]; simp only [hx, ↓reduceDIte]
    exact congrArg Subtype.val (e_slab.symm_apply_apply ⟨uq, huq⟩)

  have hDisj_K : ∀ v : ℤ × ℤ × ℤ, ¬ isTriv v → Disjoint K_hat₀ (act v '' K_hat₀) := by
    intro v hv
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hEq⟩
    have hProjEq : (fc1sCovProj d g ∘ ψ_hat) u₂ = (fc1sCovProj d g ∘ ψ_hat) u₁ := by
      change fc1sCovProj d g (ψ_hat u₂) = fc1sCovProj d g (ψ_hat u₁)
      rw [← hEq, hProj_act]
    have hu_eq : u₂ = u₁ := hInj hu₂ hu₁ hProjEq
    rw [hu_eq] at hEq
    exact hv ((hAct_fix_iff v (ψ_hat u₁)).mp hEq)

  have hDisj_S : ∀ v : ℤ × ℤ × ℤ, ¬ isTriv v → Disjoint S_hat₀ (act v '' S_hat₀) := by
    intro v hv
    exact (hDisj_K v hv).mono (Set.image_mono hHalf_sub)
      (Set.image_mono (Set.image_mono hHalf_sub))

  have huq_base_dom : ((1 / 2 : ℝ), (0 : wtTorus2)) ∈ fc1sSlabDom :=
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hNe_K : K_hat₀.Nonempty := ⟨ψ_hat (1 / 2, 0), ⟨(1 / 2, 0), huq_base_dom, rfl⟩⟩
  obtain ⟨x_max, _, hx_max⟩ :=
    hComp_K.exists_isMaxOn hNe_K (continuous_fst.abs.continuousOn)
  have hx_max' : ∀ x ∈ K_hat₀, |x.1| ≤ |x_max.1| := isMaxOn_iff.mp hx_max
  let R : ℝ := |x_max.1| + 1
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg x_max.1]
  have hBound_K : ∀ x ∈ K_hat₀, |x.1| < R := by
    intro x hx; dsimp [R]; linarith [hx_max' x hx]

  have hOpen_U₁ : IsOpen U₁ := by
    let M : ℤ := Int.ceil (2 * R) + 1
    let F_near : Finset (ℤ × ℤ × ℤ) :=
      (Finset.Icc (-M) M ×ˢ (Finset.Ico (0 : ℤ) (d : ℤ) ×ˢ Finset.Ico (0 : ℤ) (g : ℤ))).erase 0
    let C_near : Set (ℝ × wtTorus2) := ⋃ v ∈ F_near, act v '' K_hat₀
    have hClosed_Cnear : IsClosed C_near :=
      isClosed_biUnion_finset fun v _ => (hComp_K.image (hCont_act v)).isClosed
    have hDisj_KC : Disjoint K_hat₀ C_near := by
      rw [Set.disjoint_left]
      intro x hxK hxC
      rcases Set.mem_iUnion₂.mp hxC with ⟨v, hvF, hxv⟩
      have hv_ne : v ≠ 0 := (Finset.mem_erase.mp hvF).1
      have hv_mem := (Finset.mem_erase.mp hvF).2
      rcases Finset.mem_product.mp hv_mem with ⟨_, hv2⟩
      rcases Finset.mem_product.mp hv2 with ⟨hv21, hv22⟩
      rcases Finset.mem_Ico.mp hv21 with ⟨h21a, h21b⟩
      rcases Finset.mem_Ico.mp hv22 with ⟨h22a, h22b⟩
      have hnt : ¬ isTriv v := hGamma_nonTriv v h21a h21b h22a h22b hv_ne
      exact Set.disjoint_left.mp (hDisj_K v hnt) hxK hxv
    let V_open : Set Torus3 := (fc1sCovProj d g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)
    have hU₁_eq : U₁ = ((fc1sCovProj d g ⁻¹' V_open) ∩ {x : ℝ × wtTorus2 | |x.1| < R}) \ C_near := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hxK : ψ_hat u ∈ K_hat₀ := ⟨u, hIoo_sub hu, rfl⟩
        refine ⟨⟨⟨u, hu, rfl⟩, hBound_K _ hxK⟩, ?_⟩
        exact Set.disjoint_left.mp hDisj_KC hxK
      · rintro ⟨⟨⟨u, hu, hProj_eq⟩, hx_lt⟩, hx_notC⟩
        have huK : ψ_hat u ∈ K_hat₀ := ⟨u, hIoo_sub hu, rfl⟩
        have hu_lt : |(ψ_hat u).1| < R := hBound_K _ huK
        obtain ⟨v, hv1_nn, hv1_lt, hv2_nn, hv2_lt, hx_act⟩ := hCov_fiber x (ψ_hat u) hProj_eq.symm
        by_cases hv0 : v = 0
        · rw [hv0, hAct_zero] at hx_act
          exact ⟨u, hu, hx_act.symm⟩
        · exfalso
          have hv0_abs : |(v.1 : ℝ)| < 2 * R := by
            have hv0_eq : (v.1 : ℝ) = x.1 - (ψ_hat u).1 := by
              have h1 := congrArg Prod.fst hx_act
              dsimp [act] at h1
              linarith
            change |x.1| < R at hx_lt
            rw [hv0_eq]
            linarith [abs_sub (x.1) ((ψ_hat u).1), hx_lt, hu_lt]
          have h2R_le_M : 2 * R < (M : ℝ) := by
            dsimp [M]; push_cast; linarith [Int.le_ceil (2 * R)]
          have hv1_r_lo : -(M : ℝ) < (v.1 : ℝ) := by linarith [(abs_lt.mp hv0_abs).1]
          have hv1_r_hi : (v.1 : ℝ) < (M : ℝ) := by linarith [(abs_lt.mp hv0_abs).2]
          have hv1_lo : -M ≤ v.1 := by
            have hlt : (-M : ℤ) < v.1 := by exact_mod_cast hv1_r_lo
            omega
          have hv1_hi : v.1 ≤ M := by
            have hlt : v.1 < M := by exact_mod_cast hv1_r_hi
            omega
          have hvF : v ∈ F_near :=
            Finset.mem_erase.mpr ⟨hv0, Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨hv1_lo, hv1_hi⟩,
               Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hv1_nn, hv1_lt⟩,
                                       Finset.mem_Ico.mpr ⟨hv2_nn, hv2_lt⟩⟩⟩⟩
          exact hx_notC (Set.mem_iUnion₂.mpr ⟨v, hvF, hx_act ▸ ⟨ψ_hat u, huK, rfl⟩⟩)
    rw [hU₁_eq]
    exact ((hOpen.preimage hCont_proj).inter
      (isOpen_lt continuous_fst.abs continuous_const)).sdiff hClosed_Cnear

  
  
  
  let θ : ℝ × wtTorus2 → AddCircle (1 : ℝ) := fun x =>
    if x ∈ K_hat₀ then q1 ((4 / 3 : ℝ) * ((φ_hat x).1 - 1 / 8)) else 0

  have hCover_KU : K_hat₀ ∪ U₁ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hxU : x ∈ U₁
    · exact Or.inl (Set.image_mono hIoo_sub hxU)
    · exact Or.inr hxU

  have hθ_on_Uc : ∀ x ∈ U₁ᶜ, θ x = 0 := by
    intro x hxUc
    dsimp [θ]
    by_cases hxK : x ∈ K_hat₀
    · simp only [hxK, ↓reduceIte]
      have huq_mem : φ_hat x ∈ fc1sSlabDom := hφ_mem x hxK
      have huq_psi : ψ_hat (φ_hat x) = x := hφ_right x hxK
      rcases huq_mem.1 with ⟨hlo, hhi⟩
      rcases lt_or_eq_of_le hlo with hlt_lo | heq_lo
      · rcases lt_or_eq_of_le hhi with hlt_hi | heq_hi
        · exfalso
          exact hxUc ⟨φ_hat x, ⟨⟨hlt_lo, hlt_hi⟩, trivial⟩, huq_psi⟩
        · rw [heq_hi]
          rw [show (4 / 3 : ℝ) * (7 / 8 - 1 / 8) = ((1 : ℤ) : ℝ) by norm_num]
          exact hq1_int 1
      · rw [← heq_lo]
        rw [show (4 / 3 : ℝ) * (1 / 8 - 1 / 8) = 0 by norm_num]
        exact hq1_0
    · simp only [hxK, ↓reduceIte]

  have hCont_θ : Continuous θ := by
    rw [← continuousOn_univ, ← hCover_KU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_K (isClosed_compl_iff.mpr hOpen_U₁)
    · have hCont_θK : ContinuousOn (fun x => q1 ((4 / 3 : ℝ) * ((φ_hat x).1 - 1 / 8))) K_hat₀ :=
        hCont_q1.comp_continuousOn
          (continuousOn_const.mul ((continuous_fst.comp_continuousOn hCont_φ).sub continuousOn_const))
      exact hCont_θK.congr (fun x hx => by dsimp [θ]; simp only [hx, ↓reduceIte])
    · exact continuousOn_const.congr (fun x hx => hθ_on_Uc x hx)

  let H_ret : C(↑unitInterval × (ℝ × wtTorus2), AddCircle (1 : ℝ)) :=
    { toFun := fun tx => θ ((1 - (tx.1 : ℝ)) * (-R) + (tx.1 : ℝ) * tx.2.1, tx.2.2)
      continuous_toFun := by
        have ht : Continuous (fun tx : ↑unitInterval × (ℝ × wtTorus2) => (tx.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx1 : Continuous (fun tx : ↑unitInterval × (ℝ × wtTorus2) => tx.2.1) :=
          continuous_fst.comp continuous_snd
        have hx2 : Continuous (fun tx : ↑unitInterval × (ℝ × wtTorus2) => tx.2.2) :=
          continuous_snd.comp continuous_snd
        exact hCont_θ.comp
          ((((continuous_const.sub ht).mul continuous_const).add (ht.mul hx1)).prodMk hx2) }

  let f_zero : C(ℝ × wtTorus2, ℝ) := ContinuousMap.const _ 0
  have hH0 : ∀ x : ℝ × wtTorus2, H_ret (0, x) = q1 (f_zero x) := by
    intro x
    change θ ((1 - ((0 : unitInterval) : ℝ)) * (-R) + ((0 : unitInterval) : ℝ) * x.1, x.2) = q1 0
    have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0_coe, hq1_0]
    rw [show (1 - (0 : ℝ)) * (-R) + 0 * x.1 = -R by ring]
    have hnotK : (-R, x.2) ∉ K_hat₀ := by
      intro hmem
      have hb := hBound_K (-R, x.2) hmem
      dsimp at hb
      rw [abs_neg, abs_of_pos hR] at hb
      linarith
    dsimp [θ]; simp only [hnotK, ↓reduceIte]

  let H_lift := hc1.liftHomotopy H_ret f_zero hH0
  let θ_til : ℝ × wtTorus2 → ℝ := fun x => H_lift (1, x)
  have hCont_θtil : Continuous θ_til :=
    H_lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hθtil_lifts : ∀ x : ℝ × wtTorus2, q1 (θ_til x) = θ x := by
    intro x
    have hl := congr_fun (hc1.liftHomotopy_lifts H_ret f_zero hH0) (1, x)
    change q1 (θ_til x) = θ ((1 - ((1 : unitInterval) : ℝ)) * (-R) + ((1 : unitInterval) : ℝ) * x.1, x.2) at hl
    have h1_coe : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1_coe] at hl
    simpa [show (1 - (1 : ℝ)) * (-R) + 1 * x.1 = x.1 by ring] using hl

  have hθ_base : q1 (θ_til (ψ_hat (1 / 2, 0)) - 1 / 2) = 0 := by
    rw [hq1_sub, hθtil_lifts]
    have hxK : ψ_hat (1 / 2, 0) ∈ K_hat₀ := ⟨(1 / 2, 0), huq_base_dom, rfl⟩
    dsimp [θ]
    simp only [hxK, ↓reduceIte]
    rw [hφ_left (1 / 2, 0) huq_base_dom]
    dsimp
    rw [show (4 / 3 : ℝ) * (1 / 2 - 1 / 8) = 1 / 2 by norm_num, sub_self]
  obtain ⟨m₀, hm₀⟩ := (hq1_zero _).mp hθ_base
  have hm₀_eq : θ_til (ψ_hat (1 / 2, 0)) = (m₀ : ℝ) + 1 / 2 := by linarith

  have hPre_dom : IsPreconnected fc1sSlabDom :=
    (convex_Icc (1 / 8 : ℝ) (7 / 8)).isPreconnected.prod isPreconnected_univ
  have hθtil_formula : ∀ uq ∈ fc1sSlabDom,
      θ_til (ψ_hat uq) = (m₀ : ℝ) + (4 / 3 : ℝ) * (uq.1 - 1 / 8) := by
    let g_diff : ℝ × wtTorus2 → ℝ :=
      fun uq => θ_til (ψ_hat uq) - ((m₀ : ℝ) + (4 / 3 : ℝ) * (uq.1 - 1 / 8))
    have hCont_gd : ContinuousOn g_diff fc1sSlabDom :=
      (hCont_θtil.comp_continuousOn hCont).sub
        (continuousOn_const.add (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const)))
    have hgd_q1 : ∀ uq ∈ fc1sSlabDom, q1 (g_diff uq) = 0 := by
      intro uq huq
      dsimp [g_diff]
      rw [hq1_sub, hθtil_lifts, hq1_add, hq1_int m₀, zero_add]
      have hxK : ψ_hat uq ∈ K_hat₀ := ⟨uq, huq, rfl⟩
      dsimp [θ]
      simp only [hxK, ↓reduceIte]
      rw [hφ_left uq huq, sub_self]
    intro uq huq
    have hEq_base : g_diff uq = g_diff (1 / 2, 0) :=
      hc1.constOn_of_comp hPre_dom hCont_gd
        (fun a ha a' ha' => by rw [hgd_q1 a ha, hgd_q1 a' ha']) huq huq_base_dom
    dsimp [g_diff] at hEq_base
    rw [hm₀_eq] at hEq_base
    linarith

  let α₀ : ℝ := (m₀ : ℝ) + 1 / 2
  let W_minus : Set (ℝ × wtTorus2) := {x | θ_til x < α₀}
  let W_plus : Set (ℝ × wtTorus2) := {x | α₀ < θ_til x}

  have hS_level : S_hat₀ = {x : ℝ × wtTorus2 | θ_til x = α₀} := by
    ext x
    constructor
    · rintro ⟨⟨u, q⟩, ⟨hu, _⟩, rfl⟩
      have hu_eq : u = 1 / 2 := Set.mem_singleton_iff.mp hu
      subst hu_eq
      change θ_til (ψ_hat (1 / 2, q)) = (m₀ : ℝ) + 1 / 2
      rw [hθtil_formula (1 / 2, q) ⟨⟨by norm_num, by norm_num⟩, trivial⟩]
      ring
    · intro hx_eq
      change θ_til x = (m₀ : ℝ) + 1 / 2 at hx_eq
      by_cases hxU : x ∈ U₁
      · rcases hxU with ⟨⟨u, q⟩, ⟨hu, _⟩, rfl⟩
        have hform := hθtil_formula (u, q) ⟨⟨le_of_lt hu.1, le_of_lt hu.2⟩, trivial⟩
        dsimp at hform
        have hu_half : u = 1 / 2 := by linarith
        subst hu_half
        exact ⟨(1 / 2, q), ⟨rfl, trivial⟩, rfl⟩
      · exfalso
        have hq0 : q1 α₀ = 0 := by
          dsimp [α₀]
          rw [← hx_eq, hθtil_lifts x, hθ_on_Uc x hxU]
        obtain ⟨k, hk⟩ := (hq1_zero α₀).mp hq0
        have h2k : ((2 * k : ℤ) : ℝ) = ((2 * m₀ + 1 : ℤ) : ℝ) := by
          dsimp [α₀] at hk
          push_cast
          linarith
        have h2k_int : 2 * k = 2 * m₀ + 1 := Int.cast_inj.mp h2k
        omega

  have hClosed_S : IsClosed S_hat₀ := by
    rw [hS_level]
    exact isClosed_eq hCont_θtil continuous_const
  have hNe_S : S_hat₀.Nonempty := ⟨ψ_hat (1 / 2, 0), ⟨(1 / 2, 0), ⟨rfl, trivial⟩, rfl⟩⟩
  have hPre_S : IsPreconnected S_hat₀ :=
    (isPreconnected_singleton.prod isPreconnected_univ).image ψ_hat (hCont.mono hHalf_sub)
  have hOpen_Wm : IsOpen W_minus := isOpen_lt hCont_θtil continuous_const
  have hOpen_Wp : IsOpen W_plus := isOpen_lt continuous_const hCont_θtil
  have hNe_Wm : W_minus.Nonempty := by
    refine ⟨ψ_hat (1 / 4, 0), ?_⟩
    show θ_til (ψ_hat (1 / 4, 0)) < (m₀ : ℝ) + 1 / 2
    rw [hθtil_formula (1 / 4, 0) ⟨⟨by norm_num, by norm_num⟩, trivial⟩]
    linarith
  have hNe_Wp : W_plus.Nonempty := by
    refine ⟨ψ_hat (3 / 4, 0), ?_⟩
    show (m₀ : ℝ) + 1 / 2 < θ_til (ψ_hat (3 / 4, 0))
    rw [hθtil_formula (3 / 4, 0) ⟨⟨by norm_num, by norm_num⟩, trivial⟩]
    linarith
  have hDisj_WmWp : Disjoint W_minus W_plus := by
    rw [Set.disjoint_left]
    intro x hxm hxp
    change θ_til x < α₀ at hxm
    change α₀ < θ_til x at hxp
    linarith
  have hDisj_WmS : Disjoint W_minus S_hat₀ := by
    rw [hS_level, Set.disjoint_left]
    intro x hxm hxs
    change θ_til x < α₀ at hxm
    change θ_til x = α₀ at hxs
    linarith
  have hDisj_WpS : Disjoint W_plus S_hat₀ := by
    rw [hS_level, Set.disjoint_left]
    intro x hxp hxs
    change α₀ < θ_til x at hxp
    change θ_til x = α₀ at hxs
    linarith
  have hUnion_WMS : W_minus ∪ W_plus ∪ S_hat₀ = Set.univ := by
    rw [hS_level]
    ext x
    simp only [W_minus, W_plus, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (θ_til x) α₀ with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)

  let hPreSplit : ∀ {S A B : Set (ℝ × wtTorus2)},
      IsPreconnected S → IsOpen A → IsOpen B → Disjoint A B → S ⊆ A ∪ B →
      S ⊆ A ∨ S ⊆ B := by
    intro S A B hPS hOA hOB hDAB hSub
    by_cases hSA : (S ∩ A).Nonempty
    · exact Or.inl (hPS.subset_left_of_subset_union hOA hOB hDAB hSub hSA)
    · refine Or.inr (fun x hx => ?_)
      rcases hSub hx with hxA | hxB
      · exact absurd ⟨x, hx, hxA⟩ hSA
      · exact hxB

  let E_minus : Set (ℝ × wtTorus2) := {x | x.1 ≤ -R}
  let E_plus : Set (ℝ × wtTorus2) := {x | R ≤ x.1}
  have hPre_Em : IsPreconnected E_minus := by
    have hEq : E_minus = Set.Iic (-R) ×ˢ (Set.univ : Set wtTorus2) := by
      ext ⟨r, q⟩; simp [E_minus]
    rw [hEq]
    exact (convex_Iic (-R)).isPreconnected.prod isPreconnected_univ
  have hPre_Ep : IsPreconnected E_plus := by
    have hEq : E_plus = Set.Ici R ×ˢ (Set.univ : Set wtTorus2) := by
      ext ⟨r, q⟩; simp [E_plus]
    rw [hEq]
    exact (convex_Ici R).isPreconnected.prod isPreconnected_univ

  have hEm_sub_W : E_minus ⊆ W_minus ∪ W_plus := by
    intro x hx
    have hx_notS : x ∉ S_hat₀ := by
      intro hxS
      have hb := hBound_K x (Set.image_mono hHalf_sub hxS)
      change x.1 ≤ -R at hx
      linarith [(abs_lt.mp hb).1]
    have hx_all : x ∈ W_minus ∪ W_plus ∪ S_hat₀ := by rw [hUnion_WMS]; trivial
    rcases hx_all with hW | hS
    · exact hW
    · exact absurd hS hx_notS

  have hEp_sub_W : E_plus ⊆ W_minus ∪ W_plus := by
    intro x hx
    have hx_notS : x ∉ S_hat₀ := by
      intro hxS
      have hb := hBound_K x (Set.image_mono hHalf_sub hxS)
      change R ≤ x.1 at hx
      linarith [(abs_lt.mp hb).2]
    have hx_all : x ∈ W_minus ∪ W_plus ∪ S_hat₀ := by rw [hUnion_WMS]; trivial
    rcases hx_all with hW | hS
    · exact hW
    · exact absurd hS hx_notS

  have hEm_cases : E_minus ⊆ W_minus ∨ E_minus ⊆ W_plus :=
    hPreSplit hPre_Em hOpen_Wm hOpen_Wp hDisj_WmWp hEm_sub_W
  have hEp_cases : E_plus ⊆ W_minus ∨ E_plus ⊆ W_plus :=
    hPreSplit hPre_Ep hOpen_Wm hOpen_Wp hDisj_WmWp hEp_sub_W

  
  
  
  have hClopenInter : ∀ {A B S_A S_B : Set (ℝ × wtTorus2)},
      IsOpen A → IsOpen B →
      closure A ⊆ A ∪ S_A → closure B ⊆ B ∪ S_B →
      Disjoint A S_B → Disjoint S_A B → Disjoint S_A S_B →
      A ∩ B = ∅ ∨ A ∩ B = Set.univ := by
    intro A B S_A S_B hOA hOB hClA hClB hDAB hDBA hDSS
    have hClSub : closure (A ∩ B) ⊆ A ∩ B := by
      intro x hx
      have hxAB := closure_inter_subset_inter_closure A B hx
      rcases hClA hxAB.1 with hxA | hxSA
      · rcases hClB hxAB.2 with hxB | hxSB
        · exact ⟨hxA, hxB⟩
        · exact absurd hxSB (Set.disjoint_left.mp hDAB hxA)
      · rcases hClB hxAB.2 with hxB | hxSB
        · exact absurd hxB (Set.disjoint_left.mp hDBA hxSA)
        · exact absurd hxSB (Set.disjoint_left.mp hDSS hxSA)
    have hClopen : IsClopen (A ∩ B) := ⟨isClosed_of_closure_subset hClSub, hOA.inter hOB⟩
    exact isClopen_iff.mp hClopen

  let IsSep : Set (ℝ × wtTorus2) → Set (ℝ × wtTorus2) → Prop :=
    fun A B =>
      IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ Disjoint A S_hat₀ ∧ Disjoint B S_hat₀ ∧
      A ∪ B ∪ S_hat₀ = Set.univ

  have hSep_WmWp : IsSep W_minus W_plus :=
    ⟨hOpen_Wm, hOpen_Wp, hNe_Wm, hNe_Wp, hDisj_WmWp, hDisj_WmS, hDisj_WpS, hUnion_WMS⟩
  have hSep_symm : ∀ {A B}, IsSep A B → IsSep B A := by
    rintro A B ⟨hOA, hOB, hNeA, hNeB, hDAB, hDAS, hDBS, hU⟩
    exact ⟨hOB, hOA, hNeB, hNeA, hDAB.symm, hDBS, hDAS, by rw [Set.union_comm B A]; exact hU⟩

  have hSep_compl : ∀ {A B}, IsSep A B → A ∪ S_hat₀ = Bᶜ := by
    rintro A B ⟨_, _, _, _, hDAB, _, hDBS, hU⟩
    ext x
    constructor
    · rintro (hxA | hxS) hxB
      · exact Set.disjoint_left.mp hDAB hxA hxB
      · exact Set.disjoint_left.mp hDBS hxB hxS
    · intro hxB
      have hall : x ∈ A ∪ B ∪ S_hat₀ := by rw [hU]; trivial
      rcases hall with (hxA | hxB') | hxS
      · exact Or.inl hxA
      · exact absurd hxB' hxB
      · exact Or.inr hxS

  have hSep_clA : ∀ {A B}, IsSep A B → closure A ⊆ A ∪ S_hat₀ := by
    intro A B hS
    refine closure_minimal Set.subset_union_left ?_
    rw [hSep_compl hS]
    exact isClosed_compl_iff.mpr hS.2.1

  have hSep_cl_act : ∀ {A B} (v : ℤ × ℤ × ℤ), IsSep A B →
      closure (act v '' A) ⊆ (act v '' A) ∪ (act v '' S_hat₀) := by
    intro A B v hS
    change closure (⇑(e_act v) '' A) ⊆ ⇑(e_act v) '' A ∪ ⇑(e_act v) '' S_hat₀
    rw [← (e_act v).image_closure A, ← Set.image_union]
    exact Set.image_mono (hSep_clA hS)

  have hShiftDichot : ∀ {A B} (v : ℤ × ℤ × ℤ), IsSep A B → ¬ isTriv v →
      (act v '' S_hat₀ ⊆ A ∨ act v '' S_hat₀ ⊆ B) ∧
      (S_hat₀ ⊆ act v '' A ∨ S_hat₀ ⊆ act v '' B) := by
    intro A B v hS hv
    have hDS := hDisj_S v hv
    have hSub1 : act v '' S_hat₀ ⊆ A ∪ B := by
      intro x hx
      have hx_notS : x ∉ S_hat₀ := fun hxS => Set.disjoint_left.mp hDS hxS hx
      have hall : x ∈ A ∪ B ∪ S_hat₀ := by rw [hS.2.2.2.2.2.2.2]; trivial
      rcases hall with hAB | hS0
      · exact hAB
      · exact absurd hS0 hx_notS
    have hSub2 : S_hat₀ ⊆ (act v '' A) ∪ (act v '' B) := by
      intro x hxS
      have hall : act (-v) x ∈ A ∪ B ∪ S_hat₀ := by rw [hS.2.2.2.2.2.2.2]; trivial
      have hx_eq : act v (act (-v) x) = x := (e_act v).right_inv x
      rcases hall with (hxA | hxB) | hxS'
      · exact Or.inl ⟨act (-v) x, hxA, hx_eq⟩
      · exact Or.inr ⟨act (-v) x, hxB, hx_eq⟩
      · exfalso
        exact Set.disjoint_left.mp hDS hxS ⟨act (-v) x, hxS', hx_eq⟩
    have hPre_vS : IsPreconnected (act v '' S_hat₀) :=
      hPre_S.image (act v) (hCont_act v).continuousOn
    have hOvA : IsOpen (act v '' A) := (e_act v).isOpenMap A hS.1
    have hOvB : IsOpen (act v '' B) := (e_act v).isOpenMap B hS.2.1
    have hDvAB : Disjoint (act v '' A) (act v '' B) :=
      Set.disjoint_image_of_injective (e_act v).injective hS.2.2.2.2.1
    exact ⟨hPreSplit hPre_vS hS.1 hS.2.1 hS.2.2.2.2.1 hSub1,
           hPreSplit hPre_S hOvA hOvB hDvAB hSub2⟩

  have hTriv_neg : ∀ v : ℤ × ℤ × ℤ, isTriv (-v) ↔ isTriv v := by
    rintro ⟨v₀, v₁, v₂⟩
    dsimp [isTriv]
    rw [neg_eq_zero, dvd_neg, dvd_neg]

  have hRefuteSameSide : ∀ {B_in U_out : Set (ℝ × wtTorus2)},
      IsSep B_in U_out → E_minus ⊆ U_out → E_plus ⊆ U_out → False := by
    intro B_in U_out hSB hEmU hEpU
    have hSB_rev : IsSep U_out B_in := hSep_symm hSB
    let A₁ : Set (ℝ × wtTorus2) := B_in ∪ S_hat₀
    have hA₁_compl : A₁ = U_outᶜ := hSep_compl hSB
    have hClosed_A₁ : IsClosed A₁ := by
      rw [hA₁_compl]; exact isClosed_compl_iff.mpr hSB.2.1
    have hA₁_sub_Icc : A₁ ⊆ Set.Icc (-R) R ×ˢ (Set.univ : Set wtTorus2) := by
      intro x hx
      have hx_notU : x ∉ U_out := by rwa [hA₁_compl] at hx
      have hlo : -R < x.1 := by
        by_contra hle; exact hx_notU (hEmU (not_lt.mp hle))
      have hhi : x.1 < R := by
        by_contra hge; exact hx_notU (hEpU (not_lt.mp hge))
      exact ⟨⟨le_of_lt hlo, le_of_lt hhi⟩, trivial⟩
    have hComp_A₁ : IsCompact A₁ :=
      (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hClosed_A₁ hA₁_sub_Icc
    have hBound_A₁ : ∀ x ∈ A₁, |x.1| ≤ R := by
      intro x hx
      rcases (hA₁_sub_Icc hx).1 with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨hlo, hhi⟩

    have hNoAbsorb : ∀ v : ℤ × ℤ × ℤ, ¬ isTriv v →
        ¬ (act v '' S_hat₀ ⊆ B_in ∧ S_hat₀ ⊆ act v '' U_out) := by
      rintro v hv ⟨h1, h2⟩
      have hDisj1 : Disjoint U_out (act v '' S_hat₀) :=
        hSB_rev.2.2.2.2.1.mono_right h1
      have hDisj2 : Disjoint S_hat₀ (act v '' B_in) :=
        (Set.disjoint_image_of_injective (e_act v).injective hSB_rev.2.2.2.2.1).mono_left h2
      have hClop := hClopenInter hSB.2.1 (hOpen_act v hSB.1)
        (hSep_clA hSB_rev) (hSep_cl_act v hSB) hDisj1 hDisj2 (hDisj_S v hv)
      obtain ⟨b₀, hb₀⟩ := hSB.2.2.1
      have hInterEmpty : U_out ∩ (act v '' B_in) = ∅ := by
        rcases hClop with hem | huniv
        · exact hem
        · exfalso
          have hb_mem : b₀ ∈ U_out ∩ (act v '' B_in) := by rw [huniv]; trivial
          exact Set.disjoint_left.mp hSB.2.2.2.2.1 hb₀ hb_mem.1
      have hvB_sub : act v '' B_in ⊆ B_in := by
        intro z hz
        have hall : z ∈ B_in ∪ U_out ∪ S_hat₀ := by rw [hSB.2.2.2.2.2.2.2]; trivial
        rcases hall with (hzB | hzU) | hzS
        · exact hzB
        · exfalso
          have hz_in : z ∈ U_out ∩ (act v '' B_in) := ⟨hzU, hz⟩
          rw [hInterEmpty] at hz_in
          exact hz_in
        · exfalso
          exact Set.disjoint_left.mp hDisj2 hzS hz
      have hvA₁_sub : act v '' A₁ ⊆ B_in := by
        rintro z ⟨y, hyB | hyS, rfl⟩
        · exact hvB_sub ⟨y, hyB, rfl⟩
        · exact h1 ⟨y, hyS, rfl⟩
      by_cases hv1 : v.1 = 0
      · let N : ℕ := d * g
        have hN_pos : 0 < N := Nat.mul_pos hd hg
        have hIterSub : ∀ m : ℕ, (act v)^[m + 1] '' A₁ ⊆ B_in := by
          intro m
          induction m with
          | zero => simpa using hvA₁_sub
          | succ m ih =>
            intro z hz
            rw [Function.iterate_succ', Set.image_comp] at hz
            exact hvA₁_sub (Set.image_mono (ih.trans Set.subset_union_left) hz)
        have hTrivN : isTriv ((N : ℤ) • v) := by
          refine ⟨?_, ?_, ?_⟩
          · change (N : ℤ) * v.1 = 0; rw [hv1, mul_zero]
          · change (d : ℤ) ∣ ((d * g : ℕ) : ℤ) * v.2.1
            refine ⟨(g : ℤ) * v.2.1, ?_⟩; push_cast; ring
          · change (g : ℤ) ∣ ((d * g : ℕ) : ℤ) * v.2.2
            refine ⟨(d : ℤ) * v.2.2, ?_⟩; push_cast; ring
        obtain ⟨s₀, hs₀⟩ := hNe_S
        have hs₀_fix : (act v)^[N] s₀ = s₀ := by
          rw [hAct_iter, (hAct_fix_iff _ s₀).mpr hTrivN]
        have hs₀_in_B : s₀ ∈ B_in := by
          have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
          rw [← hs₀_fix, ← hN_eq]
          exact hIterSub (N - 1) ⟨s₀, Or.inr hs₀, rfl⟩
        exact Set.disjoint_left.mp hSB.2.2.2.2.2.1 hs₀_in_B hs₀
      · have hIterB : ∀ k : ℕ, (act v)^[k] b₀ ∈ B_in := by
          intro k
          induction k with
          | zero => exact hb₀
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact hvB_sub ⟨(act v)^[k] b₀, ih, rfl⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (|b₀.1| + R + 1)
        have hk_bound : |((act v)^[k] b₀).1| ≤ R :=
          hBound_A₁ _ (Or.inl (hIterB k))
        have hk_coord : ((act v)^[k] b₀).1 = b₀.1 + (k : ℝ) * (v.1 : ℝ) := by
          rw [hAct_iter]
          change b₀.1 + (((k : ℤ) * v.1 : ℤ) : ℝ) = b₀.1 + (k : ℝ) * (v.1 : ℝ)
          push_cast; rfl
        rw [hk_coord] at hk_bound
        have hv1_ge1 : (1 : ℝ) ≤ |(v.1 : ℝ)| := by
          have hz : (1 : ℤ) ≤ |v.1| := Int.one_le_abs hv1
          exact_mod_cast hz
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmul_ge : (k : ℝ) ≤ |(k : ℝ) * (v.1 : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hk_nn]
          nlinarith
        have htri : |(k : ℝ) * (v.1 : ℝ)| ≤ |b₀.1 + (k : ℝ) * (v.1 : ℝ)| + |b₀.1| := by
          calc |(k : ℝ) * (v.1 : ℝ)|
              = |(b₀.1 + (k : ℝ) * (v.1 : ℝ)) - b₀.1| := by ring_nf
            _ ≤ |b₀.1 + (k : ℝ) * (v.1 : ℝ)| + |b₀.1| := abs_sub _ _
        linarith

    have hDisj_A₁ : ∀ v : ℤ × ℤ × ℤ, ¬ isTriv v → Disjoint A₁ (act v '' A₁) := by
      intro v hv
      obtain ⟨hD1, hD2⟩ := hShiftDichot v hSB hv
      rcases hD1 with hvS_B | hvS_U
      · rcases hD2 with hS_vB | hS_vU
        · exfalso
          have hDisj1 : Disjoint U_out (act v '' S_hat₀) := hSB_rev.2.2.2.2.1.mono_right hvS_B
          have hDisj2 : Disjoint S_hat₀ (act v '' U_out) :=
            (Set.disjoint_image_of_injective (e_act v).injective hSB.2.2.2.2.1).mono_left hS_vB
          have hClop := hClopenInter hSB.2.1 (hOpen_act v hSB.2.1)
            (hSep_clA hSB_rev) (hSep_cl_act v hSB_rev) hDisj1 hDisj2 (hDisj_S v hv)
          rcases hClop with hem | huniv
          · let r_star : ℝ := max R (R + (v.1 : ℝ)) + 1
            let x_star : ℝ × wtTorus2 := (r_star, 0)
            have hx_Ep : x_star ∈ E_plus := by
              change R ≤ r_star
              dsimp [r_star]; linarith [le_max_left R (R + (v.1 : ℝ))]
            have hy_Ep : act (-v) x_star ∈ E_plus := by
              change R ≤ r_star + ((-v.1 : ℤ) : ℝ)
              dsimp [r_star]; push_cast; linarith [le_max_right R (R + (v.1 : ℝ))]
            have hx_mem : x_star ∈ U_out ∩ (act v '' U_out) :=
              ⟨hEpU hx_Ep, ⟨act (-v) x_star, hEpU hy_Ep, (e_act v).right_inv x_star⟩⟩
            rw [hem] at hx_mem
            exact hx_mem
          · obtain ⟨b₀, hb₀⟩ := hSB.2.2.1
            have hb_mem : b₀ ∈ U_out ∩ (act v '' U_out) := by rw [huniv]; trivial
            exact Set.disjoint_left.mp hSB.2.2.2.2.1 hb₀ hb_mem.1
        · exfalso
          exact hNoAbsorb v hv ⟨hvS_B, hS_vU⟩
      · rcases hD2 with hS_vB | hS_vU
        · exfalso
          have hnv : ¬ isTriv (-v) := fun ht => hv ((hTriv_neg v).mp ht)
          have h1' : act (-v) '' S_hat₀ ⊆ B_in := by
            rintro _ ⟨s, hs, rfl⟩
            rcases hS_vB hs with ⟨b, hb, hbs⟩
            have hb_eq : act (-v) s = b := by
              rw [← hbs]; exact (e_act v).left_inv b
            rwa [hb_eq]
          have h2' : S_hat₀ ⊆ act (-v) '' U_out := by
            intro s hs
            exact ⟨act v s, hvS_U ⟨s, hs, rfl⟩, (e_act v).left_inv s⟩
          exact hNoAbsorb (-v) hnv ⟨h1', h2'⟩
        · have hDisj1 : Disjoint B_in (act v '' S_hat₀) := hSB.2.2.2.2.1.mono_right hvS_U
          have hDisj2 : Disjoint S_hat₀ (act v '' B_in) :=
            (Set.disjoint_image_of_injective (e_act v).injective hSB_rev.2.2.2.2.1).mono_left hS_vU
          have hClop := hClopenInter hSB.1 (hOpen_act v hSB.1)
            (hSep_clA hSB) (hSep_cl_act v hSB) hDisj1 hDisj2 (hDisj_S v hv)
          obtain ⟨u₀, hu₀⟩ := hSB.2.2.2.1
          have hBB_empty : B_in ∩ (act v '' B_in) = ∅ := by
            rcases hClop with hem | huniv
            · exact hem
            · exfalso
              have hu_mem : u₀ ∈ B_in ∩ (act v '' B_in) := by rw [huniv]; trivial
              exact Set.disjoint_left.mp hSB.2.2.2.2.1 hu_mem.1 hu₀
          rw [Set.disjoint_left]
          rintro z (hzB | hzS) ⟨y, hyB | hyS, rfl⟩
          · have hz_in : act v y ∈ B_in ∩ (act v '' B_in) := ⟨hzB, ⟨y, hyB, rfl⟩⟩
            rw [hBB_empty] at hz_in; exact hz_in
          · exact Set.disjoint_left.mp hDisj1 hzB ⟨y, hyS, rfl⟩
          · exact Set.disjoint_left.mp hDisj2 hzS ⟨y, hyB, rfl⟩
          · exact Set.disjoint_left.mp (hDisj_S v hv) hzS ⟨y, hyS, rfl⟩

    let S_core_T : Set Torus3 := fc1sCovProj d g '' S_hat₀
    let T_compl : Set Torus3 := (Set.univ : Set Torus3) \ S_core_T
    have hPre_Tcompl : IsPreconnected T_compl := by
      have hEq : (fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ) = S_core_T :=
        Set.image_comp (fc1sCovProj d g) ψ_hat _
      simpa only [T_compl, hEq] using hPre
    let O₁ : Set Torus3 := fc1sCovProj d g '' B_in
    let O₂ : Set Torus3 := (fc1sCovProj d g '' A₁)ᶜ
    have hOpen_O₁ : IsOpen O₁ := hOpen_proj B_in hSB.1
    have hOpen_O₂ : IsOpen O₂ := isOpen_compl_iff.mpr (hComp_A₁.image hCont_proj).isClosed
    have hDisj_O : Disjoint O₁ O₂ := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      exact hp2 (Set.image_mono Set.subset_union_left hp1)
    have hCover_O : T_compl ⊆ O₁ ∪ O₂ := by
      intro p hp
      by_cases hpA : p ∈ fc1sCovProj d g '' A₁
      · rcases hpA with ⟨z, hzB | hzS, rfl⟩
        · exact Or.inl ⟨z, hzB, rfl⟩
        · exact absurd ⟨z, hzS, rfl⟩ hp.2
      · exact Or.inr hpA
    have hNe_TO₁ : (T_compl ∩ O₁).Nonempty := by
      obtain ⟨b₀, hb₀⟩ := hSB.2.2.1
      refine ⟨fc1sCovProj d g b₀, ⟨trivial, ?_⟩, ⟨b₀, hb₀, rfl⟩⟩
      rintro ⟨s₀, hs₀, hEqP⟩
      obtain ⟨v, _, _, _, _, hb_act⟩ := hCov_fiber b₀ s₀ hEqP.symm
      by_cases hv : isTriv v
      · rw [(hAct_fix_iff v s₀).mpr hv] at hb_act
        exact Set.disjoint_left.mp hSB.2.2.2.2.2.1 hb₀ (hb_act ▸ hs₀)
      · exact Set.disjoint_left.mp (hDisj_A₁ v hv) (Or.inl hb₀)
          (hb_act ▸ ⟨s₀, Or.inr hs₀, rfl⟩)
    have hNe_TO₂ : (T_compl ∩ O₂).Nonempty := by
      have hO₂_sub : O₂ ⊆ T_compl := by
        intro p hp
        refine ⟨trivial, fun hpS => hp (Set.image_mono Set.subset_union_right hpS)⟩
      by_cases hO₂ : O₂.Nonempty
      · rcases hO₂ with ⟨p, hp⟩
        exact ⟨p, hO₂_sub hp, hp⟩
      · exfalso
        rw [Set.not_nonempty_iff_eq_empty] at hO₂
        have hSurj_A₁ : ∀ p : Torus3, p ∈ fc1sCovProj d g '' A₁ := by
          intro p
          by_contra hnp
          have hp_in : p ∈ O₂ := hnp
          rw [hO₂] at hp_in
          exact hp_in
        let Γ_star : Set (ℤ × ℤ × ℤ) :=
          {v | 0 ≤ v.2.1 ∧ v.2.1 < (d : ℤ) ∧ 0 ≤ v.2.2 ∧ v.2.2 < (g : ℤ) ∧ v ≠ 0}
        let A₂ : Set (ℝ × wtTorus2) := ⋃ v ∈ Γ_star, act v '' A₁
        have hDisj_A₁A₂ : Disjoint A₁ A₂ := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases Set.mem_iUnion₂.mp hx2 with ⟨v, ⟨h1a, h1b, h2a, h2b, hvne⟩, hxv⟩
          exact Set.disjoint_left.mp (hDisj_A₁ v (hGamma_nonTriv v h1a h1b h2a h2b hvne)) hx1 hxv
        have hUnion_A₁A₂ : A₁ ∪ A₂ = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          rcases hSurj_A₁ (fc1sCovProj d g x) with ⟨z, hz, hEqP⟩
          obtain ⟨v, h1a, h1b, h2a, h2b, hx_act⟩ := hCov_fiber x z hEqP.symm
          by_cases hv0 : v = 0
          · rw [hv0, hAct_zero] at hx_act
            exact Or.inl (hx_act ▸ hz)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v, ⟨h1a, h1b, h2a, h2b, hv0⟩, hx_act ▸ ⟨z, hz, rfl⟩⟩)
        have hOpen_A₂c : IsOpen A₂ᶜ := by
          rw [isOpen_iff_forall_mem_open]
          intro x hx_notA₂
          let M_x : ℤ := Int.ceil (|x.1| + R) + 1
          let F_x : Finset (ℤ × ℤ × ℤ) :=
            (Finset.Icc (-M_x) M_x ×ˢ (Finset.Ico (0 : ℤ) (d : ℤ) ×ˢ Finset.Ico (0 : ℤ) (g : ℤ))).erase 0
          let C_x : Set (ℝ × wtTorus2) := ⋃ v ∈ F_x, act v '' A₁
          have hClosed_Cx : IsClosed C_x :=
            isClosed_biUnion_finset fun v _ => (hComp_A₁.image (hCont_act v)).isClosed
          have hCx_sub_A₂ : C_x ⊆ A₂ := by
            intro y hy
            rcases Set.mem_iUnion₂.mp hy with ⟨v, hvF, hyv⟩
            have hv_ne := (Finset.mem_erase.mp hvF).1
            rcases Finset.mem_product.mp (Finset.mem_erase.mp hvF).2 with ⟨_, hv2⟩
            rcases Finset.mem_product.mp hv2 with ⟨hv21, hv22⟩
            exact Set.mem_iUnion₂.mpr ⟨v,
              ⟨(Finset.mem_Ico.mp hv21).1, (Finset.mem_Ico.mp hv21).2,
               (Finset.mem_Ico.mp hv22).1, (Finset.mem_Ico.mp hv22).2, hv_ne⟩, hyv⟩
          let W_x : Set (ℝ × wtTorus2) := {y | |y.1 - x.1| < 1} \ C_x
          refine ⟨W_x, ?_, ?_, ?_⟩
          · intro y ⟨hy_ball, hy_notCx⟩ hyA₂
            rcases Set.mem_iUnion₂.mp hyA₂ with ⟨v, ⟨h1a, h1b, h2a, h2b, hv_ne⟩, z, hzA₁, rfl⟩
            change |z.1 + (v.1 : ℝ) - x.1| < 1 at hy_ball
            have hz_le : |z.1| ≤ R := hBound_A₁ z hzA₁
            have hv1_abs : |(v.1 : ℝ)| < 1 + |x.1| + R := by
              have hEq : (v.1 : ℝ) = (z.1 + (v.1 : ℝ) - x.1) + x.1 - z.1 := by ring
              rw [hEq]
              have ht1 : |(z.1 + (v.1 : ℝ) - x.1) + x.1 - z.1| ≤
                  |(z.1 + (v.1 : ℝ) - x.1) + x.1| + |z.1| := abs_sub _ _
              have ht2 : |(z.1 + (v.1 : ℝ) - x.1) + x.1| ≤
                  |z.1 + (v.1 : ℝ) - x.1| + |x.1| := abs_add_le _ _
              linarith
            have hMx_gt : 1 + |x.1| + R ≤ (M_x : ℝ) := by
              dsimp [M_x]; push_cast; linarith [Int.le_ceil (|x.1| + R)]
            have hv1_lo : -M_x ≤ v.1 := by
              have hlt : (-M_x : ℤ) < v.1 := by
                exact_mod_cast (show -(M_x : ℝ) < (v.1 : ℝ) by linarith [(abs_lt.mp hv1_abs).1])
              omega
            have hv1_hi : v.1 ≤ M_x := by
              have hlt : v.1 < M_x := by
                exact_mod_cast (show (v.1 : ℝ) < (M_x : ℝ) by linarith [(abs_lt.mp hv1_abs).2])
              omega
            have hvF : v ∈ F_x :=
              Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hv1_lo, hv1_hi⟩,
                 Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1a, h1b⟩,
                                         Finset.mem_Ico.mpr ⟨h2a, h2b⟩⟩⟩⟩
            exact hy_notCx (Set.mem_iUnion₂.mpr ⟨v, hvF, z, hzA₁, rfl⟩)
          · exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).sdiff
              hClosed_Cx
          · refine ⟨?_, fun hxC => hx_notA₂ (hCx_sub_A₂ hxC)⟩
            show |x.1 - x.1| < 1
            simp
        have hA₁_eq_A₂c : A₁ = A₂ᶜ := by
          ext x
          constructor
          · intro hx1 hx2
            exact Set.disjoint_left.mp hDisj_A₁A₂ hx1 hx2
          · intro hx2
            have hall : x ∈ A₁ ∪ A₂ := by rw [hUnion_A₁A₂]; trivial
            rcases hall with h1 | h2
            · exact h1
            · exact absurd h2 hx2
        have hClopen_A₁ : IsClopen A₁ := ⟨hClosed_A₁, hA₁_eq_A₂c ▸ hOpen_A₂c⟩
        obtain ⟨s₀, hs₀⟩ := hNe_S
        rcases isClopen_iff.mp hClopen_A₁ with hem | huniv
        · have hs_in : s₀ ∈ A₁ := Or.inr hs₀
          rw [hem] at hs_in
          exact hs_in
        · have hv_mem : ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ Γ_star :=
            ⟨le_rfl, hd_z_pos, le_rfl, hg_z_pos, by decide⟩
          have hact_in_A₂ : act (1, 0, 0) s₀ ∈ A₂ :=
            Set.mem_iUnion₂.mpr ⟨(1, 0, 0), hv_mem, s₀, Or.inr hs₀, rfl⟩
          have hact_in_A₁ : act (1, 0, 0) s₀ ∈ A₁ := by rw [huniv]; trivial
          exact Set.disjoint_left.mp hDisj_A₁A₂ hact_in_A₁ hact_in_A₂
    have hSub_O₁ : T_compl ⊆ O₁ :=
      hPre_Tcompl.subset_left_of_subset_union hOpen_O₁ hOpen_O₂ hDisj_O hCover_O hNe_TO₁
    rcases hNe_TO₂ with ⟨p₂, hp₂T, hp₂O₂⟩
    exact Set.disjoint_left.mp hDisj_O (hSub_O₁ hp₂T) hp₂O₂

  have hExists_CU : ∃ C_minus U_plus : Set (ℝ × wtTorus2),
      IsSep C_minus U_plus ∧ E_minus ⊆ C_minus ∧ E_plus ⊆ U_plus := by
    rcases hEm_cases with hEm_m | hEm_p
    · rcases hEp_cases with hEp_m | hEp_p
      · exact absurd hEp_m (fun h => hRefuteSameSide (hSep_symm hSep_WmWp) hEm_m h)
      · exact ⟨W_minus, W_plus, hSep_WmWp, hEm_m, hEp_p⟩
    · rcases hEp_cases with hEp_m | hEp_p
      · exact ⟨W_plus, W_minus, hSep_symm hSep_WmWp, hEm_p, hEp_m⟩
      · exact absurd hEp_p (fun h => hRefuteSameSide hSep_WmWp hEm_p h)

  obtain ⟨C_minus, U_plus, hSep_CU, hEm_C, hEp_U⟩ := hExists_CU
  have hSep_UC : IsSep U_plus C_minus := hSep_symm hSep_CU
  have hR0_U : ((R : ℝ), (0 : wtTorus2)) ∈ U_plus := hEp_U (show R ≤ R from le_rfl)
  have hmR0_C : ((-R : ℝ), (0 : wtTorus2)) ∈ C_minus := hEm_C (show -R ≤ -R from le_rfl)

  have hRefuteTorsion : ∀ (v : ℤ × ℤ × ℤ) (N : ℕ),
      0 < N → v.1 = 0 → ¬ isTriv v → isTriv ((N : ℤ) • v) → False := by
    intro v N hN_pos hv1 hnv hTrivN
    have hTorsAbsorb : ∀ w : ℤ × ℤ × ℤ,
        ¬ isTriv w → isTriv ((N : ℤ) • w) →
        ¬ (act w '' S_hat₀ ⊆ C_minus ∧ S_hat₀ ⊆ act w '' U_plus) := by
      rintro w hnw hTrivNw ⟨hw1, hw2⟩
      have hDisj1 : Disjoint U_plus (act w '' S_hat₀) :=
        hSep_UC.2.2.2.2.1.mono_right hw1
      have hDisj2 : Disjoint S_hat₀ (act w '' C_minus) :=
        (Set.disjoint_image_of_injective (e_act w).injective hSep_UC.2.2.2.2.1).mono_left hw2
      have hClop := hClopenInter hSep_CU.2.1 (hOpen_act w hSep_CU.1)
        (hSep_clA hSep_UC) (hSep_cl_act w hSep_CU) hDisj1 hDisj2 (hDisj_S w hnw)
      have hInterEmpty : U_plus ∩ (act w '' C_minus) = ∅ := by
        rcases hClop with hem | huniv
        · exact hem
        · exfalso
          have hmR_mem : ((-R : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (act w '' C_minus) := by
            rw [huniv]; trivial
          exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hmR0_C hmR_mem.1
      have hUS_sub_wU : U_plus ∪ S_hat₀ ⊆ act w '' U_plus := by
        rintro x (hxU | hxS)
        · have hall : act (-w) x ∈ C_minus ∪ U_plus ∪ S_hat₀ := by
            rw [hSep_CU.2.2.2.2.2.2.2]; trivial
          have hx_eq : act w (act (-w) x) = x := (e_act w).right_inv x
          rcases hall with (hxC' | hxU') | hxS'
          · exfalso
            have hx_in : x ∈ U_plus ∩ (act w '' C_minus) := ⟨hxU, ⟨act (-w) x, hxC', hx_eq⟩⟩
            rw [hInterEmpty] at hx_in; exact hx_in
          · exact ⟨act (-w) x, hxU', hx_eq⟩
          · exfalso
            exact Set.disjoint_left.mp hDisj1 hxU ⟨act (-w) x, hxS', hx_eq⟩
        · exact hw2 hxS
      have hmw_sub : act (-w) '' (U_plus ∪ S_hat₀) ⊆ U_plus := by
        rintro _ ⟨x, hxUS, rfl⟩
        rcases hUS_sub_wU hxUS with ⟨y, hyU, hyx⟩
        have hy_eq : act (-w) x = y := by rw [← hyx]; exact (e_act w).left_inv y
        rwa [hy_eq]
      have hIter_mw : ∀ m : ℕ, (act (-w))^[m + 1] '' (U_plus ∪ S_hat₀) ⊆ U_plus := by
        intro m
        induction m with
        | zero => simpa using hmw_sub
        | succ m ih =>
          intro z hz
          rw [Function.iterate_succ', Set.image_comp] at hz
          exact hmw_sub (Set.image_mono (ih.trans Set.subset_union_left) hz)
      have hTriv_mw : isTriv ((N : ℤ) • (-w)) := by
        rw [smul_neg]
        exact (hTriv_neg ((N : ℤ) • w)).mpr hTrivNw
      obtain ⟨s₀, hs₀⟩ := hNe_S
      have hs₀_fix : (act (-w))^[N] s₀ = s₀ := by
        rw [hAct_iter, (hAct_fix_iff _ s₀).mpr hTriv_mw]
      have hs₀_in_U : s₀ ∈ U_plus := by
        have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
        rw [← hs₀_fix, ← hN_eq]
        exact hIter_mw (N - 1) ⟨s₀, Or.inr hs₀, rfl⟩
      exact Set.disjoint_left.mp hSep_CU.2.2.2.2.2.2.1 hs₀_in_U hs₀

    have hR0_vU : ((R : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (act v '' U_plus) := by
      refine ⟨hR0_U, ⟨act (-v) (R, 0), ?_, (e_act v).right_inv (R, 0)⟩⟩
      apply hEp_U
      change R ≤ R + ((-v.1 : ℤ) : ℝ)
      rw [hv1]; simp
    have hmR0_vC : ((-R : ℝ), (0 : wtTorus2)) ∈ C_minus ∩ (act v '' C_minus) := by
      refine ⟨hmR0_C, ⟨act (-v) (-R, 0), ?_, (e_act v).right_inv (-R, 0)⟩⟩
      apply hEm_C
      change -R + ((-v.1 : ℤ) : ℝ) ≤ -R
      rw [hv1]; simp

    obtain ⟨hD1, hD2⟩ := hShiftDichot v hSep_CU hnv
    rcases hD1 with hvS_C | hvS_U
    · rcases hD2 with hS_vC | hS_vU
      · have hDisj1 : Disjoint U_plus (act v '' S_hat₀) := hSep_UC.2.2.2.2.1.mono_right hvS_C
        have hDisj2 : Disjoint S_hat₀ (act v '' U_plus) :=
          (Set.disjoint_image_of_injective (e_act v).injective hSep_CU.2.2.2.2.1).mono_left hS_vC
        have hClop := hClopenInter hSep_CU.2.1 (hOpen_act v hSep_CU.2.1)
          (hSep_clA hSep_UC) (hSep_cl_act v hSep_UC) hDisj1 hDisj2 (hDisj_S v hnv)
        rcases hClop with hem | huniv
        · rw [hem] at hR0_vU; exact hR0_vU
        · have hmR_in : ((-R : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (act v '' U_plus) := by
            rw [huniv]; trivial
          exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hmR0_C hmR_in.1
      · exact hTorsAbsorb v hnv hTrivN ⟨hvS_C, hS_vU⟩
    · rcases hD2 with hS_vC | hS_vU
      · have hnmv : ¬ isTriv (-v) := fun ht => hnv ((hTriv_neg v).mp ht)
        have hTriv_nmv : isTriv ((N : ℤ) • (-v)) := by
          rw [smul_neg]; exact (hTriv_neg ((N : ℤ) • v)).mpr hTrivN
        have h1' : act (-v) '' S_hat₀ ⊆ C_minus := by
          rintro _ ⟨s, hs, rfl⟩
          rcases hS_vC hs with ⟨c, hc, hcs⟩
          have hc_eq : act (-v) s = c := by rw [← hcs]; exact (e_act v).left_inv c
          rwa [hc_eq]
        have h2' : S_hat₀ ⊆ act (-v) '' U_plus := by
          intro s hs
          exact ⟨act v s, hvS_U ⟨s, hs, rfl⟩, (e_act v).left_inv s⟩
        exact hTorsAbsorb (-v) hnmv hTriv_nmv ⟨h1', h2'⟩
      · have hDisj1 : Disjoint C_minus (act v '' S_hat₀) := hSep_CU.2.2.2.2.1.mono_right hvS_U
        have hDisj2 : Disjoint S_hat₀ (act v '' C_minus) :=
          (Set.disjoint_image_of_injective (e_act v).injective hSep_UC.2.2.2.2.1).mono_left hS_vU
        have hClop := hClopenInter hSep_CU.1 (hOpen_act v hSep_CU.1)
          (hSep_clA hSep_CU) (hSep_cl_act v hSep_CU) hDisj1 hDisj2 (hDisj_S v hnv)
        rcases hClop with hem | huniv
        · rw [hem] at hmR0_vC; exact hmR0_vC
        · have hR_in : ((R : ℝ), (0 : wtTorus2)) ∈ C_minus ∩ (act v '' C_minus) := by
            rw [huniv]; trivial
          exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hR_in.1 hR0_U

  have hd1 : d = 1 := by
    by_contra hd_ne1
    have hd_gt1 : 1 < (d : ℤ) := by omega
    have hnv : ¬ isTriv (0, 1, 0) := by
      rintro ⟨_, hdvd, _⟩
      have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
      omega
    have hTriv_d : isTriv ((d : ℤ) • ((0 : ℤ), (1 : ℤ), (0 : ℤ))) :=
      ⟨by simp, ⟨1, by change (d : ℤ) * 1 = (d : ℤ) * 1; rfl⟩, ⟨0, by simp⟩⟩
    exact hRefuteTorsion (0, 1, 0) d hd rfl hnv hTriv_d

  have hg1 : g = 1 := by
    by_contra hg_ne1
    have hg_gt1 : 1 < (g : ℤ) := by omega
    have hnv : ¬ isTriv (0, 0, 1) := by
      rintro ⟨_, _, hdvd⟩
      have hle : (g : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
      omega
    have hTriv_g : isTriv ((g : ℤ) • ((0 : ℤ), (0 : ℤ), (1 : ℤ))) :=
      ⟨by simp, ⟨0, by simp⟩, ⟨1, by change (g : ℤ) * 1 = (g : ℤ) * 1; rfl⟩⟩
    exact hRefuteTorsion (0, 0, 1) g hg rfl hnv hTriv_g

  
  
  
  let σ : ℤ → (ℝ × wtTorus2) → (ℝ × wtTorus2) := fun k => act (k, 0, 0)
  have hσ_apply : ∀ (k : ℤ) (x : ℝ × wtTorus2), σ k x = (x.1 + (k : ℝ), x.2) := by
    rintro k ⟨r, a₁, a₂⟩
    dsimp [σ, act]
    change (r + (k : ℝ), (a₁ + q1 (((0 : ℤ) : ℝ) / (d : ℝ)), a₂ + q1 (((0 : ℤ) : ℝ) / (g : ℝ)))) =
      (r + (k : ℝ), (a₁, a₂))
    simp [hq1_0]
  have hσ_add : ∀ (k m : ℤ) (x : ℝ × wtTorus2), σ (k + m) x = σ k (σ m x) := by
    intro k m x
    have hpair : ((k + m : ℤ), (0 : ℤ), (0 : ℤ)) = (k, 0, 0) + (m, 0, 0) := by ext <;> simp
    dsimp [σ]
    rw [hpair, hAct_add]
  have hσ_zero : ∀ x : ℝ × wtTorus2, σ 0 x = x := hAct_zero
  have hσ_left_inv : ∀ (k : ℤ) (x : ℝ × wtTorus2), σ (-k) (σ k x) = x := by
    intro k x; rw [← hσ_add, neg_add_cancel, hσ_zero]
  have hσ_right_inv : ∀ (k : ℤ) (x : ℝ × wtTorus2), σ k (σ (-k) x) = x := by
    intro k x; rw [← hσ_add, add_neg_cancel, hσ_zero]
  have hσ_mem_iff : ∀ (k : ℤ) (A : Set (ℝ × wtTorus2)) (x : ℝ × wtTorus2),
      x ∈ σ k '' A ↔ σ (-k) x ∈ A := by
    intro k A x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hσ_left_inv]
    · intro hx
      exact ⟨σ (-k) x, hx, hσ_right_inv k x⟩

  have hProj_11 : ∀ x : ℝ × wtTorus2, fc1sCovProj d g x = (q1 x.1, x.2) := by
    rintro ⟨r, a₁, a₂⟩
    dsimp [fc1sCovProj]
    rw [hd1, hg1, one_smul, one_smul]

  have hFiber_σ : ∀ x y : ℝ × wtTorus2,
      fc1sCovProj d g x = fc1sCovProj d g y → ∃ k : ℤ, x = σ k y := by
    intro x y hEqP
    obtain ⟨⟨v₀, v₁, v₂⟩, h1a, h1b, h2a, h2b, hx_act⟩ := hCov_fiber x y hEqP
    have hv1 : v₁ = 0 := by dsimp at h1a h1b; rw [hd1] at h1b; omega
    have hv2 : v₂ = 0 := by dsimp at h2a h2b; rw [hg1] at h2b; omega
    subst hv1 hv2
    exact ⟨v₀, hx_act⟩

  have hnt_1 : ¬ isTriv (1, 0, 0) := by
    rintro ⟨h10, _, _⟩; norm_num at h10
  have hOpen_σ1 : ∀ {S : Set (ℝ × wtTorus2)}, IsOpen S → IsOpen (σ 1 '' S) :=
    fun hS => hOpen_act (1, 0, 0) hS
  have hSep_cl_σ1 : ∀ {A B}, IsSep A B → closure (σ 1 '' A) ⊆ (σ 1 '' A) ∪ (σ 1 '' S_hat₀) :=
    fun hS => hSep_cl_act (1, 0, 0) hS
  have hDisj_S_σ1 : Disjoint S_hat₀ (σ 1 '' S_hat₀) := hDisj_S (1, 0, 0) hnt_1

  have hσ1_dichot : σ 1 '' S_hat₀ ⊆ U_plus ∧ S_hat₀ ⊆ σ 1 '' C_minus := by
    obtain ⟨hD1, hD2⟩ := hShiftDichot (1, 0, 0) hSep_CU hnt_1
    rcases hD1 with h1C | h1U
    · rcases hD2 with hSC | hSU
      · exfalso
        have hDisj1 : Disjoint U_plus (σ 1 '' S_hat₀) := hSep_UC.2.2.2.2.1.mono_right h1C
        have hDisj2 : Disjoint S_hat₀ (σ 1 '' U_plus) :=
          (Set.disjoint_image_of_injective (e_act (1, 0, 0)).injective hSep_CU.2.2.2.2.1).mono_left hSC
        have hClop := hClopenInter hSep_CU.2.1 (hOpen_σ1 hSep_CU.2.1)
          (hSep_clA hSep_UC) (hSep_cl_σ1 hSep_UC) hDisj1 hDisj2 hDisj_S_σ1
        rcases hClop with hem | huniv
        · have hx_mem : ((R + 1 : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (σ 1 '' U_plus) := by
            refine ⟨hEp_U (show R ≤ R + 1 by linarith), ⟨(R, 0), hR0_U, ?_⟩⟩
            rw [hσ_apply]; simp
          rw [hem] at hx_mem; exact hx_mem
        · have hmR_mem : ((-R : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (σ 1 '' U_plus) := by
            rw [huniv]; trivial
          exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hmR0_C hmR_mem.1
      · exfalso
        have hDisj1 : Disjoint U_plus (σ 1 '' S_hat₀) := hSep_UC.2.2.2.2.1.mono_right h1C
        have hDisj2 : Disjoint S_hat₀ (σ 1 '' C_minus) :=
          (Set.disjoint_image_of_injective (e_act (1, 0, 0)).injective hSep_UC.2.2.2.2.1).mono_left hSU
        have hClop := hClopenInter hSep_CU.2.1 (hOpen_σ1 hSep_CU.1)
          (hSep_clA hSep_UC) (hSep_cl_σ1 hSep_CU) hDisj1 hDisj2 hDisj_S_σ1
        have hInterEmpty : U_plus ∩ (σ 1 '' C_minus) = ∅ := by
          rcases hClop with hem | huniv
          · exact hem
          · exfalso
            have hmR_mem : ((-R : ℝ), (0 : wtTorus2)) ∈ U_plus ∩ (σ 1 '' C_minus) := by
              rw [huniv]; trivial
            exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hmR0_C hmR_mem.1
        have hStepDown : ∀ x ∈ U_plus, σ (-1) x ∈ U_plus := by
          intro x hxU
          have hall : σ (-1) x ∈ C_minus ∪ U_plus ∪ S_hat₀ := by
            rw [hSep_CU.2.2.2.2.2.2.2]; trivial
          rcases hall with (hxC' | hxU') | hxS'
          · exfalso
            have hx_in : x ∈ U_plus ∩ (σ 1 '' C_minus) :=
              ⟨hxU, ⟨σ (-1) x, hxC', hσ_right_inv 1 x⟩⟩
            rw [hInterEmpty] at hx_in; exact hx_in
          · exact hxU'
          · exfalso
            exact Set.disjoint_left.mp hDisj1 hxU ⟨σ (-1) x, hxS', hσ_right_inv 1 x⟩
        have hIterDown : ∀ n : ℕ, ((R - (n : ℝ)), (0 : wtTorus2)) ∈ U_plus := by
          intro n
          induction n with
          | zero => simpa using hR0_U
          | succ n ih =>
            have hstep := hStepDown (R - (n : ℝ), 0) ih
            rw [hσ_apply] at hstep
            have hEq_n : R - (n : ℝ) + ((-1 : ℤ) : ℝ) = R - ((n + 1 : ℕ) : ℝ) := by
              push_cast; ring
            dsimp at hstep
            rwa [hEq_n] at hstep
        obtain ⟨n, hn⟩ := exists_nat_gt (2 * R)
        have hn_U : ((R - (n : ℝ)), (0 : wtTorus2)) ∈ U_plus := hIterDown n
        have hn_C : ((R - (n : ℝ)), (0 : wtTorus2)) ∈ C_minus :=
          hEm_C (show R - (n : ℝ) ≤ -R by linarith)
        exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hn_C hn_U
    · rcases hD2 with hSC | hSU
      · exact ⟨h1U, hSC⟩
      · exfalso
        have hDisj1 : Disjoint C_minus (σ 1 '' S_hat₀) := hSep_CU.2.2.2.2.1.mono_right h1U
        have hDisj2 : Disjoint S_hat₀ (σ 1 '' C_minus) :=
          (Set.disjoint_image_of_injective (e_act (1, 0, 0)).injective hSep_UC.2.2.2.2.1).mono_left hSU
        have hClop := hClopenInter hSep_CU.1 (hOpen_σ1 hSep_CU.1)
          (hSep_clA hSep_CU) (hSep_cl_σ1 hSep_CU) hDisj1 hDisj2 hDisj_S_σ1
        rcases hClop with hem | huniv
        · have hx_mem : ((-R : ℝ), (0 : wtTorus2)) ∈ C_minus ∩ (σ 1 '' C_minus) := by
            refine ⟨hmR0_C, ⟨(-R - 1, 0), hEm_C (show -R - 1 ≤ -R by linarith), ?_⟩⟩
            rw [hσ_apply]; simp
          rw [hem] at hx_mem; exact hx_mem
        · have hR_mem : ((R : ℝ), (0 : wtTorus2)) ∈ C_minus ∩ (σ 1 '' C_minus) := by
            rw [huniv]; trivial
          exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hR_mem.1 hR0_U

  have hStep1_US : σ 1 '' (U_plus ∪ S_hat₀) ⊆ U_plus := by
    have hDisj1 : Disjoint C_minus (σ 1 '' S_hat₀) := hSep_CU.2.2.2.2.1.mono_right hσ1_dichot.1
    have hDisj2 : Disjoint S_hat₀ (σ 1 '' U_plus) :=
      (Set.disjoint_image_of_injective (e_act (1, 0, 0)).injective hSep_CU.2.2.2.2.1).mono_left hσ1_dichot.2
    have hClop := hClopenInter hSep_CU.1 (hOpen_σ1 hSep_CU.2.1)
      (hSep_clA hSep_CU) (hSep_cl_σ1 hSep_UC) hDisj1 hDisj2 hDisj_S_σ1
    have hCU_empty : C_minus ∩ (σ 1 '' U_plus) = ∅ := by
      rcases hClop with hem | huniv
      · exact hem
      · exfalso
        have hR_mem : ((R : ℝ), (0 : wtTorus2)) ∈ C_minus ∩ (σ 1 '' U_plus) := by
          rw [huniv]; trivial
        exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hR_mem.1 hR0_U
    rintro z ⟨y, hyU | hyS, rfl⟩
    · have hall : σ 1 y ∈ C_minus ∪ U_plus ∪ S_hat₀ := by
        rw [hSep_CU.2.2.2.2.2.2.2]; trivial
      rcases hall with (hzC | hzU) | hzS
      · exfalso
        have hz_in : σ 1 y ∈ C_minus ∩ (σ 1 '' U_plus) := ⟨hzC, ⟨y, hyU, rfl⟩⟩
        rw [hCU_empty] at hz_in; exact hz_in
      · exact hzU
      · exfalso
        exact Set.disjoint_left.mp hDisj2 hzS ⟨y, hyU, rfl⟩
    · exact hσ1_dichot.1 ⟨y, hyS, rfl⟩

  have hShiftStep : ∀ m : ℤ, σ (m + 1) '' (U_plus ∪ S_hat₀) ⊆ σ m '' U_plus := by
    rintro m _ ⟨y, hyUS, rfl⟩
    rw [hσ_add m 1 y]
    exact ⟨σ 1 y, hStep1_US ⟨y, hyUS, rfl⟩, rfl⟩

  have hMono_nat : ∀ (n : ℕ) (m : ℤ),
      σ (m + (n : ℤ)) '' (U_plus ∪ S_hat₀) ⊆ σ m '' (U_plus ∪ S_hat₀) := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      have hEq : m + ((n + 1 : ℕ) : ℤ) = (m + (n : ℤ)) + 1 := by push_cast; ring
      rw [hEq]
      exact ((hShiftStep (m + (n : ℤ))).trans (Set.image_mono Set.subset_union_left)).trans (ih m)

  have hMono_le_US : ∀ {m k : ℤ}, m ≤ k →
      σ k '' (U_plus ∪ S_hat₀) ⊆ σ m '' (U_plus ∪ S_hat₀) := by
    intro m k hle
    have hk_eq : k = m + ((k - m).toNat : ℤ) := by omega
    rw [hk_eq]
    exact hMono_nat (k - m).toNat m

  have hMono_lt : ∀ {m k : ℤ}, m < k →
      σ k '' (U_plus ∪ S_hat₀) ⊆ σ m '' U_plus := by
    intro m k hlt
    have hle : m + 1 ≤ k := by omega
    exact (hMono_le_US hle).trans (hShiftStep m)

  let Ω₀ : Set (ℝ × wtTorus2) := U_plus ∩ (σ 1 '' C_minus)
  have hOpen_Ω₀ : IsOpen Ω₀ :=
    hSep_CU.2.1.inter ((e_act (1, 0, 0)).isOpenMap C_minus hSep_CU.1)

  have hCm_compl : C_minus = (U_plus ∪ S_hat₀)ᶜ := by
    rw [hSep_compl hSep_UC, compl_compl]

  have hΩ₀_iff : ∀ y : ℝ × wtTorus2,
      y ∈ Ω₀ ↔ y ∈ U_plus ∧ y ∉ σ 1 '' (U_plus ∪ S_hat₀) := by
    intro y
    dsimp [Ω₀]
    rw [Set.mem_inter_iff, hσ_mem_iff 1 C_minus y, hσ_mem_iff 1 (U_plus ∪ S_hat₀) y,
        hCm_compl, Set.mem_compl_iff]

  have hσ_Ω₀_iff : ∀ (k : ℤ) (x : ℝ × wtTorus2),
      x ∈ σ k '' Ω₀ ↔ x ∈ σ k '' U_plus ∧ x ∉ σ (k + 1) '' (U_plus ∪ S_hat₀) := by
    intro k x
    rw [hσ_mem_iff k Ω₀ x, hΩ₀_iff (σ (-k) x), hσ_mem_iff k U_plus x,
        hσ_mem_iff (k + 1) (U_plus ∪ S_hat₀) x]
    have hEq : σ (-(k + 1)) x = σ (-1) (σ (-k) x) := by
      rw [← hσ_add]; congr 1; omega
    rw [hEq, ← hσ_mem_iff 1 (U_plus ∪ S_hat₀) (σ (-k) x)]

  let S_core_T : Set Torus3 := (fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)
  have hScore_eq : S_core_T = fc1sCovProj d g '' S_hat₀ :=
    Set.image_comp (fc1sCovProj d g) ψ_hat _
  let V_c : Set Torus3 := (Set.univ : Set Torus3) \ S_core_T

  have hMaps_Ω₀ : ∀ y ∈ Ω₀, fc1sCovProj d g y ∈ V_c := by
    intro y hy
    refine ⟨trivial, ?_⟩
    rw [hScore_eq]
    rintro ⟨s, hs, hEqP⟩
    obtain ⟨k, hy_eq⟩ := hFiber_σ y s hEqP.symm
    obtain ⟨hyU, hyNot1⟩ := (hΩ₀_iff y).mp hy
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hy_kU : y ∈ σ k '' U_plus := by
        apply hMono_lt hk_neg
        exact ⟨y, Or.inl hyU, hσ_zero y⟩
      rw [hy_eq, hσ_mem_iff, hσ_left_inv] at hy_kU
      exact Set.disjoint_left.mp hSep_CU.2.2.2.2.2.2.1 hy_kU hs
    · rw [hσ_zero] at hy_eq
      exact Set.disjoint_left.mp hSep_CU.2.2.2.2.2.2.1 hyU (hy_eq ▸ hs)
    · have h1le : (1 : ℤ) ≤ k := by omega
      apply hyNot1
      apply hMono_le_US h1le
      exact hy_eq ▸ ⟨s, Or.inr hs, rfl⟩

  have hInj_Ω₀ : Set.InjOn (fc1sCovProj d g) Ω₀ := by
    intro x hx y hy hEqP
    obtain ⟨k, hx_eq⟩ := hFiber_σ x y hEqP
    have hx_kΩ : x ∈ σ k '' Ω₀ := hx_eq ▸ ⟨y, hy, rfl⟩
    obtain ⟨hxU0, hxNot1⟩ := (hΩ₀_iff x).mp hx
    obtain ⟨hxUk, hxNotk1⟩ := (hσ_Ω₀_iff k x).mp hx_kΩ
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · exfalso
      have hle : k + 1 ≤ 0 := by omega
      apply hxNotk1
      apply hMono_le_US hle
      exact ⟨x, Or.inl hxU0, hσ_zero x⟩
    · rw [hσ_zero] at hx_eq; exact hx_eq
    · exfalso
      have h1le : (1 : ℤ) ≤ k := by omega
      apply hxNot1
      apply hMono_le_US h1le
      exact Set.image_mono Set.subset_union_left hxUk

  have hSurj_Ω₀ : ∀ p ∈ V_c, ∃ y ∈ Ω₀, fc1sCovProj d g y = p := by
    intro p hp
    obtain ⟨r, hr⟩ := hSurj_q1 p.1
    let x : ℝ × wtTorus2 := (r, p.2)
    have hx_proj : fc1sCovProj d g x = p := by
      rw [hProj_11 x]; dsimp [x]; rw [hr]
    have hx_notS : ∀ k : ℤ, x ∉ σ k '' S_hat₀ := by
      rintro k ⟨s, hs, hxs⟩
      apply hp.2
      rw [hScore_eq, ← hx_proj, ← hxs]
      exact ⟨s, hs, (hProj_act (k, 0, 0) s).symm⟩
    let k_lo : ℤ := Int.floor (r - R) - 1
    let k_hi : ℤ := Int.ceil (r + R) + 1
    have hx_klo : x ∈ σ k_lo '' U_plus := by
      rw [hσ_mem_iff]
      apply hEp_U
      change R ≤ (σ (-k_lo) x).1
      rw [hσ_apply]
      dsimp [x, k_lo]
      push_cast
      linarith [Int.floor_le (r - R)]
    have hx_le_khi : ∀ k : ℤ, x ∈ σ k '' U_plus → k ≤ k_hi := by
      intro k hxk
      by_contra hgt
      have hgt' : k_hi < k := not_le.mp hgt
      rw [hσ_mem_iff] at hxk
      have hxk_C : σ (-k) x ∈ C_minus := by
        apply hEm_C
        change (σ (-k) x).1 ≤ -R
        rw [hσ_apply]
        dsimp [x, k_hi] at hgt' ⊢
        have hkr : (Int.ceil (r + R) : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hgt'
        push_cast
        linarith [Int.le_ceil (r + R)]
      exact Set.disjoint_left.mp hSep_CU.2.2.2.2.1 hxk_C hxk
    have hk_lo_hi : k_lo ≤ k_hi := hx_le_khi k_lo hx_klo
    let F_x : Finset ℤ := (Finset.Icc k_lo k_hi).filter (fun k => x ∈ σ k '' U_plus)
    have hFx_ne : F_x.Nonempty :=
      ⟨k_lo, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk_lo_hi⟩, hx_klo⟩⟩
    let k_star : ℤ := F_x.max' hFx_ne
    have hk_star_mem : k_star ∈ F_x := Finset.max'_mem F_x hFx_ne
    have hk_star_lo : k_lo ≤ k_star := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_star_mem).1).1
    have hx_kstar_U : x ∈ σ k_star '' U_plus := (Finset.mem_filter.mp hk_star_mem).2
    have hx_not_next : x ∉ σ (k_star + 1) '' (U_plus ∪ S_hat₀) := by
      rintro ⟨z, hzU | hzS, hzx⟩
      · have hx_next_U : x ∈ σ (k_star + 1) '' U_plus := ⟨z, hzU, hzx⟩
        have hle_hi : k_star + 1 ≤ k_hi := hx_le_khi (k_star + 1) hx_next_U
        have hmem_F : k_star + 1 ∈ F_x :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle_hi⟩, hx_next_U⟩
        have hle_max : k_star + 1 ≤ k_star := Finset.le_max' F_x (k_star + 1) hmem_F
        omega
      · exact hx_notS (k_star + 1) ⟨z, hzS, hzx⟩
    have hx_kstar_Ω : x ∈ σ k_star '' Ω₀ :=
      (hσ_Ω₀_iff k_star x).mpr ⟨hx_kstar_U, hx_not_next⟩
    refine ⟨σ (-k_star) x, (hσ_mem_iff k_star Ω₀ x).mp hx_kstar_Ω, ?_⟩
    rw [hProj_act (-k_star, 0, 0) x, hx_proj]

  let e_Ω₀ : ↥Ω₀ ≃ ↥V_c :=
    Equiv.ofBijective
      (fun y => ⟨fc1sCovProj d g y.1, hMaps_Ω₀ y.1 y.2⟩)
      ⟨fun y₁ y₂ h => Subtype.ext (hInj_Ω₀ y₁.2 y₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨p, hp⟩ =>
         let ⟨y, hy, hyp⟩ := hSurj_Ω₀ p hp
         ⟨⟨y, hy⟩, Subtype.ext hyp⟩⟩

  have hCont_eΩ_symm : Continuous ⇑e_Ω₀.symm := by
    rw [continuous_def]
    intro W hW
    have hOpen_valW : IsOpen ((Subtype.val : ↥Ω₀ → ℝ × wtTorus2) '' W) :=
      hOpen_Ω₀.isOpenMap_subtype_val W hW
    let O : Set Torus3 := fc1sCovProj d g '' ((Subtype.val : ↥Ω₀ → ℝ × wtTorus2) '' W)
    have hOpen_O : IsOpen O := hOpen_proj _ hOpen_valW
    have hPreEq : e_Ω₀.symm ⁻¹' W = (Subtype.val : ↥V_c → Torus3) ⁻¹' O := by
      ext p
      constructor
      · intro hpW
        show p.1 ∈ O
        have hApp : (e_Ω₀ (e_Ω₀.symm p)).1 = p.1 :=
          congrArg Subtype.val (e_Ω₀.apply_symm_apply p)
        rw [← hApp]
        exact ⟨(e_Ω₀.symm p).1, ⟨e_Ω₀.symm p, hpW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hwW, rfl⟩, hProj_w⟩
        show e_Ω₀.symm p ∈ W
        have hew : e_Ω₀ w = p := Subtype.ext hProj_w
        rw [← hew, e_Ω₀.symm_apply_apply]
        exact hwW
    rw [hPreEq]
    exact hOpen_O.preimage continuous_subtype_val

  let s_Ω₀ : Torus3 → ℝ × wtTorus2 := fun p =>
    if hp : p ∈ V_c then (e_Ω₀.symm ⟨p, hp⟩).1 else (0, 0)
  have hCont_sΩ : ContinuousOn s_Ω₀ V_c := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : V_c.domRestrict s_Ω₀ = fun p : ↥V_c => (e_Ω₀.symm p).1 := by
      funext ⟨p, hp⟩
      change (if hp' : p ∈ V_c then (e_Ω₀.symm ⟨p, hp'⟩).1 else (0, 0)) = (e_Ω₀.symm ⟨p, hp⟩).1
      simp only [hp, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eΩ_symm

  refine ⟨⟨hd1, hg1⟩, s_Ω₀, hCont_sΩ, ?_⟩
  intro p hp
  have hs_proj : fc1sCovProj d g (s_Ω₀ p) = p := by
    have hpV : p ∈ V_c := hp
    dsimp [s_Ω₀]; simp only [hpV, ↓reduceDIte]
    exact Subtype.ext_iff.mp (e_Ω₀.apply_symm_apply ⟨p, hpV⟩)
  rw [← hProj_11 (s_Ω₀ p)]
  exact hs_proj

