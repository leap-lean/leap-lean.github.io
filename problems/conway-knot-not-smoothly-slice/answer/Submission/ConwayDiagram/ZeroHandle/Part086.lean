import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part085

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpd_chain_rev_and_bdry_cycle : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      (∀ τ ∈ tris₂, ∃! σ : CombTri N₁, σ ∈ tris_ori ∧ τ ∈ fc1tpPatchTris σ tris₂ ι_surf) →
      (∀ σ ∈ tris_ori, ∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
        let p0 := ι_surf (Pi.single τ.1 1)
        let p1 := ι_surf (Pi.single τ.2.1 1)
        let p2 := ι_surf (Pi.single τ.2.2 1)
        0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                  (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) →
      (∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
        ∀ ch : List (Fin N₂),
          2 ≤ ch.length →
          ch.Nodup →
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
              ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
            (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂) →
          (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch) →
          (∀ ch_rev : List (Fin N₂),
            2 ≤ ch_rev.length →
            ch_rev.Nodup →
            (∀ k : ℕ, ∀ hk : k + 1 < ch_rev.length,
              ι_surf (Pi.single (ch_rev[k]'(Nat.lt_of_succ_lt hk)) 1) a <
                ι_surf (Pi.single (ch_rev[k + 1]'hk) 1) a) →
            (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {b, a} ↔ u ∈ ch_rev) →
            ch_rev = ch.reverse) ∧
          (∀ σ ∈ tris_ori,
            (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
            (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
              let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
              let u₁ := ch[k + 1]'hk
              ∃! τ : CombTri N₂, τ ∈ fc1tpPatchTris σ tris₂ ι_surf ∧
                ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
                (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
            (∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
              ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
                ι_surf (Pi.single u₀ 1) ∈ simplexCarrier N₁ {a, b} →
                ι_surf (Pi.single u₁ 1) ∈ simplexCarrier N₁ {a, b} →
                ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                  ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
                  (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈
                    [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]))) ∧
      (∀ σ ∈ tris_ori,
        let P_σ := fc1tpPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        (∀ e ∈ surf2Edges N₂ P_std,
          (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (P_std.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ e : Finset (Fin N₂),
          e ∈ surf2BdryEdges N₂ P_std ↔
            (e ∈ surf2Edges N₂ P_std ∧
             ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
               ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b})) ∧
        ∃ cyc : List (Fin N₂),
          IsBdryCycleWalk2 N₂ P_std cyc ∧
          (∀ e : Finset (Fin N₂),
            e ∈ surf2BdryEdges N₂ P_std ↔
              ∃ k : Fin cyc.length,
                e = {cyc[k.val]'k.isLt,
                     cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
          (∀ k : Fin cyc.length,
            ∃ τ ∈ P_σ,
              (cyc[k.val]'k.isLt,
               cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
                [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
          (∃ u0 ∈ cyc, ι_surf (Pi.single u0 1) = Pi.single σ.1 1) ∧
          (∃ u1 ∈ cyc, ι_surf (Pi.single u1 1) = Pi.single σ.2.1 1) ∧
          (∀ v ∈ surf2Verts N₂ P_std,
            v ∈ cyc ↔ ∃ x ∈ dTriFinset σ, ι_surf (Pi.single v 1) x = 0)) :=
by
  intro N₁ tris_ori N₂ tris₂ ι_surf hOri₁ hNodup₁ hRef hUniq hDet
  let p : Fin N₂ → (Fin N₁ → ℝ) := fun u => ι_surf (Pi.single u 1)
  let triDir : ∀ {n : ℕ}, CombTri n → List (Fin n × Fin n) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  let D_tri : CombTri N₁ → (Fin N₁ → ℝ) → (Fin N₁ → ℝ) → (Fin N₁ → ℝ) → ℝ :=
    fun s q0 q1 q2 =>
      det2D (q1 s.2.1 - q0 s.2.1, q1 s.2.2 - q0 s.2.2)
            (q2 s.2.1 - q0 s.2.1, q2 s.2.2 - q0 s.2.2)

  have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro α L i _ hi _ rfl
    rfl

  have hMemPatch : ∀ (σ : CombTri N₁) (τ : CombTri N₂),
      τ ∈ fc1tpPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ, p u ∈ simplexCarrier N₁ (dTriFinset σ) := by
    intro σ τ
    unfold fc1tpPatchTris
    simp only [List.mem_filter, decide_eq_true_eq]
    dsimp only [p]
    congr!

  have hSubPatch : ∀ σ : CombTri N₁, (fc1tpPatchTris σ tris₂ ι_surf).Sublist tris₂ := by
    intro σ
    unfold fc1tpPatchTris
    exact List.filter_sublist

  have hSubEdges : ∀ σ : CombTri N₁,
      surf2Edges N₂ ((fc1tpPatchTris σ tris₂ ι_surf).map dTriFinset) ⊆
        surf2Edges N₂ (tris₂.map dTriFinset) := by
    intro σ e he
    rcases Finset.mem_filter.mp he with ⟨_, hcard, f, hf, he_sub⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, hcard, f, ((hSubPatch σ).map dTriFinset).subset hf, he_sub⟩

  have hSum2 : ∀ {a b : Fin N₁}, a ≠ b → ∀ {w : Fin N₁ → ℝ},
      w ∈ simplexCarrier N₁ {a, b} → w a + w b = 1 := by
    intro a b hab w hw
    have hsub : ∑ i ∈ ({a, b} : Finset (Fin N₁)), w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hpair : ∑ i ∈ ({a, b} : Finset (Fin N₁)), w i = w a + w b :=
      Finset.sum_pair hab
    linarith [hw.2.1, hsub, hpair]

  have hSum3 : ∀ {s : CombTri N₁},
      (s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ s.1) →
      ∀ {w : Fin N₁ → ℝ}, w ∈ simplexCarrier N₁ (dTriFinset s) →
        w s.1 + w s.2.1 + w s.2.2 = 1 := by
    intro s ⟨h12, h23, h31⟩ w hw
    have hsub : ∑ i ∈ dTriFinset s, w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hnot1 : s.1 ∉ ({s.2.1, s.2.2} : Finset (Fin N₁)) := by
      simp [h12, h31.symm]
    have hins : ∑ i ∈ dTriFinset s, w i = w s.1 + (w s.2.1 + w s.2.2) := by
      dsimp only [dTriFinset]
      rw [Finset.sum_insert hnot1, Finset.sum_pair h23]
    linarith [hw.2.1, hsub, hins]

  have hCornerInj : ∀ (x : Fin N₁) (u v : Fin N₂),
      p u = Pi.single x 1 → p v = Pi.single x 1 → u = v := by
    intro x u v hu hv
    obtain ⟨w, _, hw_uniq⟩ := hRef.2.2.2.2.1 x
    exact (hw_uniq u hu).trans (hw_uniq v hv).symm

  
  have hStepPW : ∀ (f : Fin N₂ → ℝ) (L : List (Fin N₂)),
      (∀ k : ℕ, ∀ hk : k + 1 < L.length, f (L[k]'(Nat.lt_of_succ_lt hk)) < f (L[k + 1]'hk)) →
      List.Pairwise (fun u v => f u < f v) L := by
    intro f L hStep
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
      · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt) (hStep j hj)
      · exact hStep i hj

  have hStrictChainEq : ∀ (f : Fin N₂ → ℝ) (L₁ L₂ : List (Fin N₂)),
      L₁.Nodup → L₂.Nodup →
      List.Pairwise (fun u v => f u < f v) L₁ →
      List.Pairwise (fun u v => f u < f v) L₂ →
      (∀ u : Fin N₂, u ∈ L₁ ↔ u ∈ L₂) →
      L₁ = L₂ := by
    intro f L₁ L₂ hN1 hN2 hPW1 hPW2 hMem
    have hPerm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hN1 hN2).mpr hMem
    exact hPerm.eq_of_pairwise
      (fun x y _ _ hxy hyx => absurd hxy (not_lt_of_gt hyx)) hPW1 hPW2

  
  have hDirUniq : ∀ {nV : ℕ} {tris : List (CombTri nV)},
      IsClosedOriSurf2 nV tris →
      ∀ {t₁ t₂ : CombTri nV} {e : Fin nV × Fin nV},
        t₁ ∈ tris → t₂ ∈ tris → e ∈ triDir t₁ → e ∈ triDir t₂ → t₁ = t₂ := by
    intro nV tris hOri t₁ t₂ e ht₁ ht₂ he₁ he₂
    have hPW := (List.nodup_flatMap.mp hOri.2.2.2.2.1).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((List.pairwise_iff_getElem.mp hPW i j hi hj hij) he₁ he₂)
    · rfl
    · exact False.elim ((List.pairwise_iff_getElem.mp hPW j i hj hi hji) he₂ he₁)

  have hTriDirProps : ∀ {nV : ℕ} {t : CombTri nV},
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (∀ {x y : Fin nV}, (x, y) ∈ triDir t →
        x ∈ dTriFinset t ∧ y ∈ dTriFinset t ∧ x ≠ y ∧
        ({x, y} : Finset (Fin nV)) ⊆ dTriFinset t ∧ (y, x) ∉ triDir t) ∧
      (∀ {x y : Fin nV}, x ∈ dTriFinset t → y ∈ dTriFinset t → x ≠ y →
        (x, y) ∈ triDir t ∨ (y, x) ∈ triDir t) := by
    rintro nV ⟨t0, t1, t2⟩ ⟨h12, h23, h31⟩
    dsimp only at h12 h23 h31
    constructor
    · intro x y hxy
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hxy ⊢
      rcases hxy with hxy | hxy | hxy
      · injection hxy with hx hy; subst hx; subst hy
        refine ⟨by simp [dTriFinset], by simp [dTriFinset], h12, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [dTriFinset]
        · rintro (h | h | h) <;> injection h with h1 h2
          · exact h12 h1.symm
          · exact h31 h2.symm
          · exact h23 h1
      · injection hxy with hx hy; subst hx; subst hy
        refine ⟨by simp [dTriFinset], by simp [dTriFinset], h23, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [dTriFinset]
        · rintro (h | h | h) <;> injection h with h1 h2
          · exact h31 h1
          · exact h23 h1.symm
          · exact h12 h2.symm
      · injection hxy with hx hy; subst hx; subst hy
        refine ⟨by simp [dTriFinset], by simp [dTriFinset], h31, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [dTriFinset]
        · rintro (h | h | h) <;> injection h with h1 h2
          · exact h23 h2.symm
          · exact h12 h1
          · exact h31 h1.symm
    · intro x y hx hy hne
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · left; simp [triDir]
      · right; simp [triDir]
      · right; simp [triDir]
      · exact False.elim (hne rfl)
      · left; simp [triDir]
      · left; simp [triDir]
      · right; simp [triDir]
      · exact False.elim (hne rfl)

  have hDetCycQ : ∀ (s : CombTri N₁) (q0 q1 q2 : Fin N₁ → ℝ),
      D_tri s q0 q1 q2 = D_tri s q1 q2 q0 := by
    intro s q0 q1 q2
    dsimp only [D_tri, det2D]
    ring

  have hDetCycS : ∀ {s : CombTri N₁},
      (s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ s.1) →
      ∀ {q0 q1 q2 : Fin N₁ → ℝ},
        q0 ∈ simplexCarrier N₁ (dTriFinset s) →
        q1 ∈ simplexCarrier N₁ (dTriFinset s) →
        q2 ∈ simplexCarrier N₁ (dTriFinset s) →
        D_tri s q0 q1 q2 = D_tri (s.2.1, s.2.2, s.1) q0 q1 q2 := by
    intro s hs q0 q1 q2 hq0 hq1 hq2
    have hs0 := hSum3 hs hq0
    have hs1 := hSum3 hs hq1
    have hs2 := hSum3 hs hq2
    have hd1 : q1 s.1 - q0 s.1 = -(q1 s.2.1 - q0 s.2.1) - (q1 s.2.2 - q0 s.2.2) := by linarith
    have hd2 : q2 s.1 - q0 s.1 = -(q2 s.2.1 - q0 s.2.1) - (q2 s.2.2 - q0 s.2.2) := by linarith
    dsimp only [D_tri, det2D]
    rw [hd1, hd2]
    ring

  have hSlopeContra : ∀ {s : CombTri N₁}
      (hs : s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ s.1)
      {x y : Fin N₁} (hxy : (x, y) ∈ triDir s)
      {τ : CombTri N₂} {u₀ u₁ : Fin N₂} (hu_dir : (u₀, u₁) ∈ triDir τ)
      (hτ_carr : ∀ u ∈ dTriFinset τ, p u ∈ simplexCarrier N₁ (dTriFinset s))
      (hu₀_xy : p u₀ ∈ simplexCarrier N₁ {x, y})
      (hu₁_xy : p u₁ ∈ simplexCarrier N₁ {x, y})
      (hPos : 0 < D_tri s (p τ.1) (p τ.2.1) (p τ.2.2)),
      ¬ (p u₁ y < p u₀ y) := by
    intro s hs x y hxy τ u₀ u₁ hu_dir hτ_carr hu₀_xy hu₁_xy hPos hlt
    have hExU2 : ∃ u₂ : Fin N₂,
        u₀ ∈ dTriFinset τ ∧ u₁ ∈ dTriFinset τ ∧ u₂ ∈ dTriFinset τ ∧
        D_tri s (p τ.1) (p τ.2.1) (p τ.2.2) = D_tri s (p u₀) (p u₁) (p u₂) := by
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hu_dir
      rcases hu_dir with h | h | h <;> injection h with hx hy <;> subst hx <;> subst hy
      · exact ⟨τ.2.2, by simp [dTriFinset], by simp [dTriFinset], by simp [dTriFinset], rfl⟩
      · exact ⟨τ.1, by simp [dTriFinset], by simp [dTriFinset], by simp [dTriFinset],
          hDetCycQ s _ _ _⟩
      · exact ⟨τ.2.1, by simp [dTriFinset], by simp [dTriFinset], by simp [dTriFinset],
          (hDetCycQ s _ _ _).trans (hDetCycQ s _ _ _)⟩
    obtain ⟨u₂, hu₀_τ, hu₁_τ, hu₂_τ, hEqQ⟩ := hExU2
    have hq0 : p u₀ ∈ simplexCarrier N₁ (dTriFinset s) := hτ_carr u₀ hu₀_τ
    have hq1 : p u₁ ∈ simplexCarrier N₁ (dTriFinset s) := hτ_carr u₁ hu₁_τ
    have hq2 : p u₂ ∈ simplexCarrier N₁ (dTriFinset s) := hτ_carr u₂ hu₂_τ
    have hExZ : ∃ z : Fin N₁,
        z ∉ ({x, y} : Finset (Fin N₁)) ∧
        D_tri s (p u₀) (p u₁) (p u₂) = D_tri (x, y, z) (p u₀) (p u₁) (p u₂) := by
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with h | h | h <;> injection h with hx hy <;> subst hx <;> subst hy
      · exact ⟨s.2.2, by simp [hs.2.2, hs.2.1.symm], rfl⟩
      · exact ⟨s.1, by simp [hs.1, hs.2.2.symm], hDetCycS hs hq0 hq1 hq2⟩
      · have hdEq : dTriFinset (s.2.1, s.2.2, s.1) = dTriFinset s := by
          ext i; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        have h1 := hDetCycS hs hq0 hq1 hq2
        have h2 := hDetCycS ⟨hs.2.1, hs.2.2, hs.1⟩ (hdEq ▸ hq0) (hdEq ▸ hq1) (hdEq ▸ hq2)
        exact ⟨s.2.1, by simp [hs.2.1, hs.1.symm], h1.trans h2⟩
    obtain ⟨z, hz_not, hEqZ⟩ := hExZ
    have hz0 : p u₀ z = 0 := hu₀_xy.2.2 z hz_not
    have hz1 : p u₁ z = 0 := hu₁_xy.2.2 z hz_not
    have hp2z : 0 ≤ p u₂ z := hq2.1 z
    have hVal : D_tri (x, y, z) (p u₀) (p u₁) (p u₂) = (p u₁ y - p u₀ y) * p u₂ z := by
      dsimp only [D_tri, det2D]
      rw [hz0, hz1]
      ring
    have hNonpos : (p u₁ y - p u₀ y) * p u₂ z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hp2z
    linarith [hPos, hEqQ, hEqZ, hVal, hNonpos]

  have hChainInc : ∀ {σ : CombTri N₁} (hσ : σ ∈ tris_ori) {a b : Fin N₁}
      (hab_σ : (a, b) ∈ triDir σ) (ch : List (Fin N₂))
      (hStep : ∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        p (ch[k]'(Nat.lt_of_succ_lt hk)) b < p (ch[k + 1]'hk) b ∧
        (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)
      (hMem : ∀ u : Fin N₂, p u ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch)
      (hEdges : ∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
        (∀ u ∈ e, p u ∈ simplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}),
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ∃! τ : CombTri N₂, τ ∈ fc1tpPatchTris σ tris₂ ι_surf ∧
          ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
          (u₀, u₁) ∈ triDir τ) ∧
      (∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
        ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
          p u₀ ∈ simplexCarrier N₁ {a, b} →
          p u₁ ∈ simplexCarrier N₁ {a, b} →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
            (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ triDir τ) := by
    intro σ hσ a b hab_σ ch hStep hMem hEdges
    have hσ_dist := hOri₁.2.2.2.1 σ hσ
    have hab : a ≠ b := ((hTriDirProps hσ_dist).1 hab_σ).2.2.1
    constructor
    · intro k hk
      let u₀ : Fin N₂ := ch[k]'(Nat.lt_of_succ_lt hk)
      let u₁ : Fin N₂ := ch[k + 1]'hk
      obtain ⟨h_lt_b, h_dir2⟩ := hStep k hk
      obtain ⟨τ₀, hτ₀_mem, hτ₀_dir⟩ := List.mem_flatMap.mp h_dir2
      have hτ₀_dist := hRef.1.2.2.2.1 τ₀ hτ₀_mem
      have hτ₀_props := (hTriDirProps hτ₀_dist).1 hτ₀_dir
      have hu₀_τ : u₀ ∈ dTriFinset τ₀ := hτ₀_props.1
      have hu₁_τ : u₁ ∈ dTriFinset τ₀ := hτ₀_props.2.1
      have hu_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ₀ := hτ₀_props.2.2.2.1
      have hu₀_ab : p u₀ ∈ simplexCarrier N₁ {a, b} := (hMem u₀).mpr (List.getElem_mem _)
      have hu₁_ab : p u₁ ∈ simplexCarrier N₁ {a, b} := (hMem u₁).mpr (List.getElem_mem _)
      have hs_u₀ := hSum2 hab hu₀_ab
      have hs_u₁ := hSum2 hab hu₁_ab
      have hp_u₁_b : 0 < p u₁ b := lt_of_le_of_lt (hu₀_ab.1 b) h_lt_b
      have hp_u₀_a : 0 < p u₀ a := by
        have h1 : 0 ≤ p u₁ a := hu₁_ab.1 a
        linarith
      obtain ⟨σ', ⟨hσ'_mem, hτ₀_patch'⟩, _⟩ := hUniq τ₀ hτ₀_mem
      have hτ₀_carr' := ((hMemPatch σ' τ₀).mp hτ₀_patch').2
      have ha_σ' : a ∈ dTriFinset σ' := by
        by_contra hna
        have hz := (hτ₀_carr' u₀ hu₀_τ).2.2 a hna
        linarith
      have hb_σ' : b ∈ dTriFinset σ' := by
        by_contra hnb
        have hz := (hτ₀_carr' u₁ hu₁_τ).2.2 b hnb
        linarith
      have hσ'_dist := hOri₁.2.2.2.1 σ' hσ'_mem
      have hτ₀_patch : τ₀ ∈ fc1tpPatchTris σ tris₂ ι_surf := by
        rcases (hTriDirProps hσ'_dist).2 ha_σ' hb_σ' hab with hab_σ' | hba_σ'
        · have hEqσ : σ' = σ := hDirUniq hOri₁ hσ'_mem hσ hab_σ' hab_σ
          exact hEqσ ▸ hτ₀_patch'
        · exfalso
          have hpair_ba : ({b, a} : Finset (Fin N₁)) = {a, b} := Finset.pair_comm b a
          have hu₀_ba : p u₀ ∈ simplexCarrier N₁ {b, a} := hpair_ba ▸ hu₀_ab
          have hu₁_ba : p u₁ ∈ simplexCarrier N₁ {b, a} := hpair_ba ▸ hu₁_ab
          have hDet' : 0 < D_tri σ' (p τ₀.1) (p τ₀.2.1) (p τ₀.2.2) :=
            hDet σ' hσ'_mem τ₀ hτ₀_patch'
          have h_lt_a : p u₁ a < p u₀ a := by linarith
          exact hSlopeContra hσ'_dist hba_σ' hτ₀_dir hτ₀_carr' hu₀_ba hu₁_ba hDet' h_lt_a
      refine ⟨τ₀, ⟨hτ₀_patch, hu_sub, hτ₀_dir⟩, ?_⟩
      rintro τ' ⟨hτ'_patch, _, hτ'_dir⟩
      exact hDirUniq hRef.1 ((hMemPatch σ τ').mp hτ'_patch).1 hτ₀_mem hτ'_dir hτ₀_dir
    · intro τ hτ_patch u₀ hu₀_τ u₁ hu₁_τ hu01 hu₀_ab hu₁_ab
      have hτ_mem : τ ∈ tris₂ := ((hMemPatch σ τ).mp hτ_patch).1
      have hτ_carr := ((hMemPatch σ τ).mp hτ_patch).2
      have he_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have he_edge : ({u₀, u₁} : Finset (Fin N₂)) ∈ surf2Edges N₂ (tris₂.map dTriFinset) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu01,
          dTriFinset τ, List.mem_map_of_mem hτ_mem, he_sub⟩
      have he_carr : ∀ u ∈ ({u₀, u₁} : Finset (Fin N₂)), p u ∈ simplexCarrier N₁ {a, b} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      obtain ⟨k, hk, he_eq⟩ := hEdges _ he_edge he_carr
      let v₀ : Fin N₂ := ch[k]'(Nat.lt_of_succ_lt hk)
      let v₁ : Fin N₂ := ch[k + 1]'hk
      have hv_sub : ({v₀, v₁} : Finset (Fin N₂)) ⊆ dTriFinset τ := he_eq ▸ he_sub
      have hv₀_τ : v₀ ∈ dTriFinset τ := hv_sub (Finset.mem_insert_self _ _)
      have hv₁_τ : v₁ ∈ dTriFinset τ :=
        hv_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hv_lt_b : p v₀ b < p v₁ b := (hStep k hk).1
      have hv01 : v₀ ≠ v₁ := fun h => absurd (h ▸ hv_lt_b) (lt_irrefl _)
      have hτ_dist := hRef.1.2.2.2.1 τ hτ_mem
      rcases (hTriDirProps hτ_dist).2 hv₀_τ hv₁_τ hv01 with hv_dir | hv_rev
      · exact ⟨k, hk, he_eq, hv_dir⟩
      · exfalso
        have hv₀_ab : p v₀ ∈ simplexCarrier N₁ {a, b} := (hMem v₀).mpr (List.getElem_mem _)
        have hv₁_ab : p v₁ ∈ simplexCarrier N₁ {a, b} := (hMem v₁).mpr (List.getElem_mem _)
        have hDet_τ : 0 < D_tri σ (p τ.1) (p τ.2.1) (p τ.2.2) := hDet σ hσ τ hτ_patch
        exact hSlopeContra hσ_dist hab_σ hv_rev hτ_carr hv₁_ab hv₀_ab hDet_τ hv_lt_b

  constructor
  
  · intro a b hab_dir ch hch_len hch_nodup hch_step hch_mem
    have hab : a ≠ b := by
      obtain ⟨σ₀, hσ₀_mem, hab_σ₀⟩ := List.mem_flatMap.mp hab_dir
      exact ((hTriDirProps (hOri₁.2.2.2.1 σ₀ hσ₀_mem)).1 hab_σ₀).2.2.1
    obtain ⟨ch₀, _, hch₀_nodup, _, _, hch₀_step, hch₀_mem, hch₀_edges⟩ :=
      hRef.2.2.2.2.2.2 a b hab_dir
    have hPW_ch : List.Pairwise (fun u v => p u b < p v b) ch :=
      hStepPW (fun u => p u b) ch (fun k hk => (hch_step k hk).1)
    have hPW_ch₀ : List.Pairwise (fun u v => p u b < p v b) ch₀ :=
      hStepPW (fun u => p u b) ch₀ (fun k hk => (hch₀_step k hk).1)
    have hEq_ch : ch = ch₀ :=
      hStrictChainEq (fun u => p u b) ch ch₀ hch_nodup hch₀_nodup hPW_ch hPW_ch₀
        (fun u => (hch_mem u).symm.trans (hch₀_mem u))
    constructor
    · intro ch_rev _ hrev_nodup hrev_step hrev_mem
      have hpair_ba : ({b, a} : Finset (Fin N₁)) = {a, b} := Finset.pair_comm b a
      have hPW_rev : List.Pairwise (fun u v => p u a < p v a) ch_rev :=
        hStepPW (fun u => p u a) ch_rev hrev_step
      have hPW_ch_rev : List.Pairwise (fun u v => p u a < p v a) ch.reverse := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [List.length_reverse] at hi hj
        have hi' : ch.length - 1 - i < ch.length := by omega
        have hj' : ch.length - 1 - j < ch.length := by omega
        have hji' : ch.length - 1 - j < ch.length - 1 - i := by omega
        have hgi : ch.reverse[i]'(by rw [List.length_reverse]; exact hi) = ch[ch.length - 1 - i]'hi' :=
          List.getElem_reverse _
        have hgj : ch.reverse[j]'(by rw [List.length_reverse]; exact hj) = ch[ch.length - 1 - j]'hj' :=
          List.getElem_reverse _
        rw [hgi, hgj]
        have hlt_b : p (ch[ch.length - 1 - j]'hj') b < p (ch[ch.length - 1 - i]'hi') b :=
          (List.pairwise_iff_getElem.mp hPW_ch) _ _ hj' hi' hji'
        have hs_i := hSum2 hab ((hch_mem _).mpr (List.getElem_mem hi'))
        have hs_j := hSum2 hab ((hch_mem _).mpr (List.getElem_mem hj'))
        linarith
      exact hStrictChainEq (fun u => p u a) ch_rev ch.reverse
        hrev_nodup (List.nodup_reverse.mpr hch_nodup) hPW_rev hPW_ch_rev
        (fun u => by
          rw [← hrev_mem u, hpair_ba, hch_mem u, List.mem_reverse])
    · intro σ hσ hab_σ
      subst hEq_ch
      exact hChainInc hσ hab_σ ch hch_step hch_mem hch₀_edges

  
  · intro σ hσ
    let P_σ : List (CombTri N₂) := fc1tpPatchTris σ tris₂ ι_surf
    let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
    have hσ_dist := hOri₁.2.2.2.1 σ hσ
    obtain ⟨hs01, hs12, hs20⟩ := hOri₁.2.2.2.1 σ hσ
    have hNodup_tris₂ : tris₂.Nodup := List.Nodup.of_map dTriFinset hRef.2.1
    have hNodup_Pσ : P_σ.Nodup := (hSubPatch σ).nodup hNodup_tris₂

    have hFiltLen : ∀ e : Finset (Fin N₂),
        (P_std.filter (fun f => decide (e ⊆ f))).length =
          (P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))).length := by
      intro e
      dsimp only [P_std]
      rw [List.filter_map, List.length_map]
      rfl

    
    have hEdgeMult : ∀ e ∈ surf2Edges N₂ P_std,
        (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (P_std.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hFiltLen e]
      let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
      change L_e.length = 1 ∨ L_e.length = 2
      have hNodup_Le : L_e.Nodup := hNodup_Pσ.filter _
      rcases Finset.mem_filter.mp he with ⟨_, hcard2, f, hf, he_sub_f⟩
      rcases List.mem_map.mp hf with ⟨τ₀, hτ₀_P, rfl⟩
      have hτ₀_Le : τ₀ ∈ L_e := List.mem_filter.mpr ⟨hτ₀_P, decide_eq_true he_sub_f⟩
      have hPos_Le : 1 ≤ L_e.length := List.length_pos_of_mem hτ₀_Le
      obtain ⟨u₀, u₁, hu01, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hτ₀_mem : τ₀ ∈ tris₂ := (hSubPatch σ).subset hτ₀_P
      have hτ₀_dist := hRef.1.2.2.2.1 τ₀ hτ₀_mem
      have hu₀_τ₀ : u₀ ∈ dTriFinset τ₀ := he_sub_f (Finset.mem_insert_self _ _)
      have hu₁_τ₀ : u₁ ∈ dTriFinset τ₀ :=
        he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hBothDir : (u₀, u₁) ∈ combDirEdges tris₂ ∧ (u₁, u₀) ∈ combDirEdges tris₂ := by
        rcases (hTriDirProps hτ₀_dist).2 hu₀_τ₀ hu₁_τ₀ hu01 with hdir | hrev
        · have h1 : (u₀, u₁) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, hdir⟩
          exact ⟨h1, hRef.1.2.2.2.2.2.1 (u₀, u₁) h1⟩
        · have h2 : (u₁, u₀) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, hrev⟩
          exact ⟨hRef.1.2.2.2.2.2.1 (u₁, u₀) h2, h2⟩
      obtain ⟨τ_pos, hτ_pos_mem, hτ_pos_dir⟩ := List.mem_flatMap.mp hBothDir.1
      obtain ⟨τ_neg, hτ_neg_mem, hτ_neg_dir⟩ := List.mem_flatMap.mp hBothDir.2
      have hSubPair : L_e.toFinset ⊆ ({τ_pos, τ_neg} : Finset (CombTri N₂)) := by
        intro τ hτ_fin
        have hτ_Le : τ ∈ L_e := List.mem_toFinset.mp hτ_fin
        have hτ_P : τ ∈ P_σ := (List.mem_filter.mp hτ_Le).1
        have hτ_sub : ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ :=
          of_decide_eq_true (List.mem_filter.mp hτ_Le).2
        have hτ_mem : τ ∈ tris₂ := (hSubPatch σ).subset hτ_P
        have hτ_dist := hRef.1.2.2.2.1 τ hτ_mem
        rcases (hTriDirProps hτ_dist).2
            (hτ_sub (Finset.mem_insert_self _ _))
            (hτ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hu01
          with hd | hr
        · have hEq := hDirUniq hRef.1 hτ_mem hτ_pos_mem hd hτ_pos_dir
          simp [hEq]
        · have hEq := hDirUniq hRef.1 hτ_mem hτ_neg_mem hr hτ_neg_dir
          simp [hEq]
      have hLe2 : L_e.length ≤ 2 := by
        calc L_e.length
            = L_e.toFinset.card := (List.toFinset_card_of_nodup hNodup_Le).symm
          _ ≤ ({τ_pos, τ_neg} : Finset (CombTri N₂)).card := Finset.card_le_card hSubPair
          _ ≤ 1 + 1 := by
              exact le_trans (Finset.card_insert_le _ _) (by simp)
          _ = 2 := rfl
      omega

    
    have hBdryChar : ∀ e : Finset (Fin N₂),
        e ∈ surf2BdryEdges N₂ P_std ↔
          (e ∈ surf2Edges N₂ P_std ∧
           ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
             ∀ u ∈ e, p u ∈ simplexCarrier N₁ {a, b}) := by
      intro e
      constructor
      · intro he_bdry
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hLen1⟩
        refine ⟨he_edge, ?_⟩
        rw [hFiltLen e] at hLen1
        let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
        change L_e.length = 1 at hLen1
        have hNodup_Le : L_e.Nodup := hNodup_Pσ.filter _
        rcases Finset.mem_filter.mp he_edge with ⟨_, hcard2, f, hf, he_sub_f⟩
        rcases List.mem_map.mp hf with ⟨τ₀, hτ₀_P, rfl⟩
        obtain ⟨u₀, u₁, hu01, rfl⟩ := Finset.card_eq_two.mp hcard2
        have hτ₀_mem : τ₀ ∈ tris₂ := (hSubPatch σ).subset hτ₀_P
        have hτ₀_carr := ((hMemPatch σ τ₀).mp hτ₀_P).2
        have hu₀_τ₀ : u₀ ∈ dTriFinset τ₀ := he_sub_f (Finset.mem_insert_self _ _)
        have hu₁_τ₀ : u₁ ∈ dTriFinset τ₀ :=
          he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hu₀_σ : p u₀ ∈ simplexCarrier N₁ (dTriFinset σ) := hτ₀_carr u₀ hu₀_τ₀
        have hu₁_σ : p u₁ ∈ simplexCarrier N₁ (dTriFinset σ) := hτ₀_carr u₁ hu₁_τ₀
        by_contra hNoSide
        have hPosSum : ∀ x ∈ dTriFinset σ, 0 < p u₀ x + p u₁ x := by
          intro x hx
          by_contra hle
          have h0a : 0 ≤ p u₀ x := hu₀_σ.1 x
          have h0b : 0 ≤ p u₁ x := hu₁_σ.1 x
          have hz0 : p u₀ x = 0 := by linarith
          have hz1 : p u₁ x = 0 := by linarith
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · refine hNoSide ⟨σ.2.1, by simp [dTriFinset], σ.2.2, by simp [dTriFinset], hs12, ?_⟩
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · refine ⟨hu₀_σ.1, hu₀_σ.2.1, fun i hi => ?_⟩
              by_cases hi1 : i = σ.1
              · subst hi1; exact hz0
              · exact hu₀_σ.2.2 i (by simp [dTriFinset, hi1, hi])
            · refine ⟨hu₁_σ.1, hu₁_σ.2.1, fun i hi => ?_⟩
              by_cases hi1 : i = σ.1
              · subst hi1; exact hz1
              · exact hu₁_σ.2.2 i (by simp [dTriFinset, hi1, hi])
          · refine hNoSide ⟨σ.2.2, by simp [dTriFinset], σ.1, by simp [dTriFinset], hs20, ?_⟩
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · refine ⟨hu₀_σ.1, hu₀_σ.2.1, fun i hi => ?_⟩
              by_cases hi2 : i = σ.2.1
              · subst hi2; exact hz0
              · exact hu₀_σ.2.2 i (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  simp [dTriFinset, hi2, hi.1, hi.2])
            · refine ⟨hu₁_σ.1, hu₁_σ.2.1, fun i hi => ?_⟩
              by_cases hi2 : i = σ.2.1
              · subst hi2; exact hz1
              · exact hu₁_σ.2.2 i (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  simp [dTriFinset, hi2, hi.1, hi.2])
          · refine hNoSide ⟨σ.1, by simp [dTriFinset], σ.2.1, by simp [dTriFinset], hs01, ?_⟩
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · refine ⟨hu₀_σ.1, hu₀_σ.2.1, fun i hi => ?_⟩
              by_cases hi3 : i = σ.2.2
              · subst hi3; exact hz0
              · exact hu₀_σ.2.2 i (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  simp [dTriFinset, hi3, hi.1, hi.2])
            · refine ⟨hu₁_σ.1, hu₁_σ.2.1, fun i hi => ?_⟩
              by_cases hi3 : i = σ.2.2
              · subst hi3; exact hz1
              · exact hu₁_σ.2.2 i (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                  simp [dTriFinset, hi3, hi.1, hi.2])
        have hτ₀_dist := hRef.1.2.2.2.1 τ₀ hτ₀_mem
        have hBothDir : (u₀, u₁) ∈ combDirEdges tris₂ ∧ (u₁, u₀) ∈ combDirEdges tris₂ := by
          rcases (hTriDirProps hτ₀_dist).2 hu₀_τ₀ hu₁_τ₀ hu01 with hdir | hrev
          · have h1 : (u₀, u₁) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, hdir⟩
            exact ⟨h1, hRef.1.2.2.2.2.2.1 (u₀, u₁) h1⟩
          · have h2 : (u₁, u₀) ∈ combDirEdges tris₂ := List.mem_flatMap.mpr ⟨τ₀, hτ₀_mem, hrev⟩
            exact ⟨hRef.1.2.2.2.2.2.1 (u₁, u₀) h2, h2⟩
        obtain ⟨τ_pos, hτ_pos_mem, hτ_pos_dir⟩ := List.mem_flatMap.mp hBothDir.1
        obtain ⟨τ_neg, hτ_neg_mem, hτ_neg_dir⟩ := List.mem_flatMap.mp hBothDir.2
        have hτ_pos_dist := hRef.1.2.2.2.1 τ_pos hτ_pos_mem
        have hτ_neg_dist := hRef.1.2.2.2.1 τ_neg hτ_neg_mem
        have hPosNeNeg : τ_pos ≠ τ_neg := by
          intro hEq
          rw [← hEq] at hτ_neg_dir
          exact ((hTriDirProps hτ_pos_dist).1 hτ_pos_dir).2.2.2.2 hτ_neg_dir
        have hInLe : ∀ τ ∈ tris₂, ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ → τ ∈ L_e := by
          intro τ hτ_m hτ_sub
          obtain ⟨σ', ⟨hσ'_m, hτ_p'⟩, _⟩ := hUniq τ hτ_m
          have hτ_c' := ((hMemPatch σ' τ).mp hτ_p').2
          have hu₀_σ' := hτ_c' u₀ (hτ_sub (Finset.mem_insert_self _ _))
          have hu₁_σ' := hτ_c' u₁ (hτ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hSub_σσ' : dTriFinset σ ⊆ dTriFinset σ' := by
            intro x hx
            by_contra hnx
            have hz0 := hu₀_σ'.2.2 x hnx
            have hz1 := hu₁_σ'.2.2 x hnx
            linarith [hPosSum x hx]
          have hσ'_dist := hOri₁.2.2.2.1 σ' hσ'_m
          have hCard_σ : (dTriFinset σ).card = 3 :=
            Finset.card_eq_three.mpr ⟨σ.1, σ.2.1, σ.2.2, hs01, hs20.symm, hs12, rfl⟩
          have hCard_σ' : (dTriFinset σ').card = 3 :=
            Finset.card_eq_three.mpr
              ⟨σ'.1, σ'.2.1, σ'.2.2, hσ'_dist.1, hσ'_dist.2.2.symm, hσ'_dist.2.1, rfl⟩
          have hEqFin : dTriFinset σ = dTriFinset σ' :=
            Finset.eq_of_subset_of_card_le hSub_σσ' (by omega)
          have hInj := (List.nodup_map_iff_inj_on hOri₁.2.2.1).mp hNodup₁
          have hEq_σ : σ = σ' := hInj σ hσ σ' hσ'_m hEqFin
          have hτ_P : τ ∈ P_σ := by dsimp only [P_σ]; rwa [hEq_σ]
          exact List.mem_filter.mpr ⟨hτ_P, decide_eq_true hτ_sub⟩
        have hPosIn : τ_pos ∈ L_e :=
          hInLe τ_pos hτ_pos_mem (((hTriDirProps hτ_pos_dist).1 hτ_pos_dir).2.2.2.1)
        have hNegIn : τ_neg ∈ L_e := by
          have hsub' : ({u₁, u₀} : Finset (Fin N₂)) ⊆ dTriFinset τ_neg :=
            ((hTriDirProps hτ_neg_dist).1 hτ_neg_dir).2.2.2.1
          rw [Finset.pair_comm u₁ u₀] at hsub'
          exact hInLe τ_neg hτ_neg_mem hsub'
        have hPairSub : ({τ_pos, τ_neg} : Finset (CombTri N₂)) ⊆ L_e.toFinset := by
          intro τ hτ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
          rcases hτ with rfl | rfl
          · exact List.mem_toFinset.mpr hPosIn
          · exact List.mem_toFinset.mpr hNegIn
        have hGe2 : 2 ≤ L_e.length := by
          calc 2 = ({τ_pos, τ_neg} : Finset (CombTri N₂)).card :=
                (Finset.card_pair hPosNeNeg).symm
            _ ≤ L_e.toFinset.card := Finset.card_le_card hPairSub
            _ = L_e.length := List.toFinset_card_of_nodup hNodup_Le
        omega
      · rintro ⟨he_edge, a, ha, b, hb, hab, he_carr⟩
        refine Finset.mem_filter.mpr ⟨he_edge, ?_⟩
        rw [hFiltLen e]
        let L_e := P_σ.filter (fun τ => decide (e ⊆ dTriFinset τ))
        have hNodup_Le : L_e.Nodup := hNodup_Pσ.filter _
        have hDirChoice : ∃ a' b' : Fin N₁,
            (a', b') ∈ triDir σ ∧
            (∀ u ∈ e, p u ∈ simplexCarrier N₁ {a', b'}) := by
          rcases (hTriDirProps hσ_dist).2 ha hb hab with hab_dir | hba_dir
          · exact ⟨a, b, hab_dir, he_carr⟩
          · refine ⟨b, a, hba_dir, ?_⟩
            rw [Finset.pair_comm b a]
            exact he_carr
        obtain ⟨a', b', hab'_σ, he_carr'⟩ := hDirChoice
        have hab'_dir : (a', b') ∈ combDirEdges tris_ori :=
          List.mem_flatMap.mpr ⟨σ, hσ, hab'_σ⟩
        obtain ⟨ch₀, _, _, _, _, hch₀_step, hch₀_mem, hch₀_edges⟩ :=
          hRef.2.2.2.2.2.2 a' b' hab'_dir
        obtain ⟨hInc_fwd, hInc_conv⟩ :=
          hChainInc hσ hab'_σ ch₀ hch₀_step hch₀_mem hch₀_edges
        obtain ⟨k, hk, he_eq⟩ := hch₀_edges e (hSubEdges σ he_edge) he_carr'
        let v₀ : Fin N₂ := ch₀[k]'(Nat.lt_of_succ_lt hk)
        let v₁ : Fin N₂ := ch₀[k + 1]'hk
        have hv_lt : p v₀ b' < p v₁ b' := (hch₀_step k hk).1
        have hv01 : v₀ ≠ v₁ := fun h => absurd (h ▸ hv_lt) (lt_irrefl _)
        obtain ⟨τ_pos, ⟨hτ_pos_P, hv_sub_pos, hτ_pos_dir⟩, _⟩ := hInc_fwd k hk
        have hPosIn : τ_pos ∈ L_e :=
          List.mem_filter.mpr ⟨hτ_pos_P, decide_eq_true (he_eq ▸ hv_sub_pos)⟩
        have hAllEq : ∀ τ ∈ L_e, τ = τ_pos := by
          intro τ hτ_Le
          have hτ_P : τ ∈ P_σ := (List.mem_filter.mp hτ_Le).1
          have hτ_sub : ({v₀, v₁} : Finset (Fin N₂)) ⊆ dTriFinset τ :=
            he_eq ▸ of_decide_eq_true (List.mem_filter.mp hτ_Le).2
          have hv₀_τ : v₀ ∈ dTriFinset τ := hτ_sub (Finset.mem_insert_self _ _)
          have hv₁_τ : v₁ ∈ dTriFinset τ :=
            hτ_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hv₀_ab' : p v₀ ∈ simplexCarrier N₁ {a', b'} :=
            (hch₀_mem v₀).mpr (List.getElem_mem _)
          have hv₁_ab' : p v₁ ∈ simplexCarrier N₁ {a', b'} :=
            (hch₀_mem v₁).mpr (List.getElem_mem _)
          obtain ⟨k', hk', hPairEq, hDir'⟩ :=
            hInc_conv τ hτ_P v₀ hv₀_τ v₁ hv₁_τ hv01 hv₀_ab' hv₁_ab'
          let w₀ : Fin N₂ := ch₀[k']'(Nat.lt_of_succ_lt hk')
          let w₁ : Fin N₂ := ch₀[k' + 1]'hk'
          have hw_lt : p w₀ b' < p w₁ b' := (hch₀_step k' hk').1
          have hw₀_in : w₀ ∈ ({v₀, v₁} : Finset (Fin N₂)) := by
            rw [hPairEq]; exact Finset.mem_insert_self _ _
          have hw₁_in : w₁ ∈ ({v₀, v₁} : Finset (Fin N₂)) := by
            rw [hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_in hw₁_in
          have hwEq : (w₀, w₁) = (v₀, v₁) := by
            rcases hw₀_in with hw0 | hw0 <;> rcases hw₁_in with hw1 | hw1
            · exfalso; rw [hw0, hw1] at hw_lt; exact lt_irrefl _ hw_lt
            · exact Prod.ext hw0 hw1
            · exfalso; rw [hw0, hw1] at hw_lt; exact absurd hw_lt (not_lt_of_gt hv_lt)
            · exfalso; rw [hw0, hw1] at hw_lt; exact lt_irrefl _ hw_lt
          rw [hwEq] at hDir'
          exact hDirUniq hRef.1 ((hSubPatch σ).subset hτ_P)
            ((hSubPatch σ).subset hτ_pos_P) hDir' hτ_pos_dir
        have hFinEq : L_e.toFinset = ({τ_pos} : Finset (CombTri N₂)) := by
          ext τ
          simp only [List.mem_toFinset, Finset.mem_singleton]
          exact ⟨hAllEq τ, fun h => h ▸ hPosIn⟩
        calc L_e.length
            = L_e.toFinset.card := (List.toFinset_card_of_nodup hNodup_Le).symm
          _ = ({τ_pos} : Finset (CombTri N₂)).card := by rw [hFinEq]
          _ = 1 := Finset.card_singleton τ_pos

    
    refine ⟨hEdgeMult, hBdryChar, ?_⟩
    let s₀ : Fin N₁ := σ.1
    let s₁ : Fin N₁ := σ.2.1
    let s₂ : Fin N₁ := σ.2.2
    have hDir01 : (s₀, s₁) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₀, s₁]⟩
    have hDir12 : (s₁, s₂) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₁, s₂]⟩
    have hDir20 : (s₂, s₀) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨σ, hσ, by simp [s₂, s₀]⟩
    obtain ⟨ch₀₁, hLen01, hNod01, hFirst01, hLast01, hStep01, hMem01, hEdges01⟩ :=
      hRef.2.2.2.2.2.2 s₀ s₁ hDir01
    obtain ⟨ch₁₂, hLen12, hNod12, hFirst12, hLast12, hStep12, hMem12, hEdges12⟩ :=
      hRef.2.2.2.2.2.2 s₁ s₂ hDir12
    obtain ⟨ch₂₀, hLen20, hNod20, hFirst20, hLast20, hStep20, hMem20, hEdges20⟩ :=
      hRef.2.2.2.2.2.2 s₂ s₀ hDir20

    have hHalfOpen : ∀ {a b : Fin N₁} (hab : a ≠ b) (ch : List (Fin N₂))
        (hLen : 2 ≤ ch.length) (hNod : ch.Nodup)
        (hLast : ∀ hL : ch.length - 1 < ch.length, p (ch[ch.length - 1]'hL) = Pi.single b 1)
        (hMem : ∀ u : Fin N₂, p u ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch),
        ∀ u : Fin N₂, u ∈ ch.dropLast ↔ p u ∈ simplexCarrier N₁ {a, b} ∧ 0 < p u a := by
      intro a b hab ch hLen hNod hLast hMem u
      have hne : ch ≠ [] := by intro h; simp [h] at hLen
      have hL : ch.length - 1 < ch.length := by omega
      have hSplit : ch.dropLast ++ [ch[ch.length - 1]'hL] = ch := by
        rw [← List.getLast_eq_getElem hne]
        exact List.dropLast_append_getLast hne
      have hNod' : (ch.dropLast ++ [ch[ch.length - 1]'hL]).Nodup := by rwa [hSplit]
      have hNotIn : ch[ch.length - 1]'hL ∉ ch.dropLast := by
        intro hm
        exact (List.nodup_append.mp hNod').2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl
      have hDropIff : u ∈ ch.dropLast ↔ u ∈ ch ∧ u ≠ ch[ch.length - 1]'hL := by
        constructor
        · intro hu
          refine ⟨?_, fun hEq => hNotIn (hEq ▸ hu)⟩
          rw [← hSplit]
          exact List.mem_append_left _ hu
        · rintro ⟨hu, hne_u⟩
          rw [← hSplit] at hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact h1
          · exact False.elim (hne_u (List.mem_singleton.mp h2))
      have hEndZero : ∀ v ∈ ch, v = ch[ch.length - 1]'hL ↔ p v a = 0 := by
        intro v hv
        constructor
        · rintro rfl
          rw [hLast hL]
          exact Pi.single_eq_of_ne hab 1
        · intro hva
          have hw : p v ∈ simplexCarrier N₁ {a, b} := (hMem v).mpr hv
          have hs := hSum2 hab hw
          have hvb : p v b = 1 := by linarith
          have hpv : p v = Pi.single b 1 := by
            ext i
            by_cases hib : i = b
            · subst hib; simp [hvb]
            · rw [Pi.single_eq_of_ne hib]
              by_cases hia : i = a
              · subst hia; exact hva
              · exact hw.2.2 i (by simp [hia, hib])
          exact hCornerInj b v (ch[ch.length - 1]'hL) hpv (hLast hL)
      rw [hDropIff]
      constructor
      · rintro ⟨hu, hne_u⟩
        have hw : p u ∈ simplexCarrier N₁ {a, b} := (hMem u).mpr hu
        have hnz : p u a ≠ 0 := fun hz => hne_u ((hEndZero u hu).mpr hz)
        exact ⟨hw, lt_of_le_of_ne (hw.1 a) hnz.symm⟩
      · rintro ⟨hw, hpos⟩
        have hu : u ∈ ch := (hMem u).mp hw
        exact ⟨hu, fun hEq => absurd ((hEndZero u hu).mp hEq) (ne_of_gt hpos)⟩

    let A : List (Fin N₂) := ch₀₁.dropLast
    let B : List (Fin N₂) := ch₁₂.dropLast
    let C : List (Fin N₂) := ch₂₀.dropLast
    let cyc : List (Fin N₂) := (A ++ B) ++ C
    have hm₀ : A.length = ch₀₁.length - 1 := List.length_dropLast
    have hm₁ : B.length = ch₁₂.length - 1 := List.length_dropLast
    have hm₂ : C.length = ch₂₀.length - 1 := List.length_dropLast
    have hLen_cyc : cyc.length = (A.length + B.length) + C.length := by
      dsimp only [cyc]
      rw [List.length_append, List.length_append]
    have hLen3_cyc : 3 ≤ cyc.length := by omega

    have hMemA : ∀ u : Fin N₂, u ∈ A ↔ p u ∈ simplexCarrier N₁ {s₀, s₁} ∧ 0 < p u s₀ :=
      hHalfOpen hs01 ch₀₁ hLen01 hNod01 hLast01 hMem01
    have hMemB : ∀ u : Fin N₂, u ∈ B ↔ p u ∈ simplexCarrier N₁ {s₁, s₂} ∧ 0 < p u s₁ :=
      hHalfOpen hs12 ch₁₂ hLen12 hNod12 hLast12 hMem12
    have hMemC : ∀ u : Fin N₂, u ∈ C ↔ p u ∈ simplexCarrier N₁ {s₂, s₀} ∧ 0 < p u s₂ :=
      hHalfOpen hs20 ch₂₀ hLen20 hNod20 hLast20 hMem20

    have hCoordA : ∀ u ∈ A, 0 < p u s₀ ∧ p u s₂ = 0 := by
      intro u hu
      obtain ⟨hw, hpos⟩ := (hMemA u).mp hu
      exact ⟨hpos, hw.2.2 s₂ (by dsimp [s₀, s₁, s₂]; simp [hs20, hs12.symm])⟩
    have hCoordB : ∀ u ∈ B, 0 < p u s₁ ∧ p u s₀ = 0 := by
      intro u hu
      obtain ⟨hw, hpos⟩ := (hMemB u).mp hu
      exact ⟨hpos, hw.2.2 s₀ (by dsimp [s₀, s₁, s₂]; simp [hs01, hs20.symm])⟩
    have hCoordC : ∀ u ∈ C, 0 < p u s₂ ∧ p u s₁ = 0 := by
      intro u hu
      obtain ⟨hw, hpos⟩ := (hMemC u).mp hu
      exact ⟨hpos, hw.2.2 s₁ (by dsimp [s₀, s₁, s₂]; simp [hs12, hs01.symm])⟩

    have hNod_A : A.Nodup := ch₀₁.dropLast_sublist.nodup hNod01
    have hNod_B : B.Nodup := ch₁₂.dropLast_sublist.nodup hNod12
    have hNod_C : C.Nodup := ch₂₀.dropLast_sublist.nodup hNod20
    have hNod_AB : (A ++ B).Nodup :=
      hNod_A.append hNod_B (fun u huA huB => by
        linarith [(hCoordA u huA).1, (hCoordB u huB).2])
    have hNod_cyc : cyc.Nodup :=
      hNod_AB.append hNod_C (fun u huAB huC => by
        rcases List.mem_append.mp huAB with huA | huB
        · linarith [(hCoordA u huA).2, (hCoordC u huC).1]
        · linarith [(hCoordB u huB).1, (hCoordC u huC).2])

    have hJunc01_12 : ch₀₁[ch₀₁.length - 1]'(by omega) = ch₁₂[0]'(by omega) :=
      hCornerInj s₁ _ _ (hLast01 (by omega)) (hFirst12 (by omega))
    have hJunc12_20 : ch₁₂[ch₁₂.length - 1]'(by omega) = ch₂₀[0]'(by omega) :=
      hCornerInj s₂ _ _ (hLast12 (by omega)) (hFirst20 (by omega))
    have hJunc20_01 : ch₂₀[ch₂₀.length - 1]'(by omega) = ch₀₁[0]'(by omega) :=
      hCornerInj s₀ _ _ (hLast20 (by omega)) (hFirst01 (by omega))

    have hCycA : ∀ j : ℕ, ∀ hj : j < A.length,
        cyc[j]'(by omega) = ch₀₁[j]'(by omega) := by
      intro j hj
      have h1 : j < (A ++ B).length := by rw [List.length_append]; omega
      dsimp only [cyc]
      rw [List.getElem_append_left h1, List.getElem_append_left hj]
      exact List.getElem_dropLast hj

    have hCycB : ∀ j : ℕ, ∀ hj : j < B.length,
        cyc[A.length + j]'(by omega) = ch₁₂[j]'(by omega) := by
      intro j hj
      have h1 : A.length + j < (A ++ B).length := by rw [List.length_append]; omega
      have h2 : A.length ≤ A.length + j := Nat.le_add_right _ _
      dsimp only [cyc]
      rw [List.getElem_append_left h1, List.getElem_append_right h2]
      have hIdx : A.length + j - A.length = j := Nat.add_sub_cancel_left _ _
      exact (hGetEq B _ hj hIdx).trans (List.getElem_dropLast hj)

    have hCycC : ∀ j : ℕ, ∀ hj : j < C.length,
        cyc[(A.length + B.length) + j]'(by omega) = ch₂₀[j]'(by omega) := by
      intro j hj
      have h1 : (A ++ B).length ≤ (A.length + B.length) + j := by
        rw [List.length_append]; exact Nat.le_add_right _ _
      dsimp only [cyc]
      rw [List.getElem_append_right h1]
      have hIdx : (A.length + B.length) + j - (A ++ B).length = j := by
        rw [List.length_append]; exact Nat.add_sub_cancel_left _ _
      exact (hGetEq C _ hj hIdx).trans (List.getElem_dropLast hj)

    have hStepA : ∀ j : ℕ, ∀ hj : j + 1 < ch₀₁.length,
        let k : Fin cyc.length := ⟨j, by omega⟩
        (cyc[k.val]'k.isLt,
         cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
        (ch₀₁[j]'(Nat.lt_of_succ_lt hj), ch₀₁[j + 1]'hj) := by
      intro j hj
      dsimp only
      have hjA : j < A.length := by omega
      have hMod : (j + 1) % cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      refine Prod.ext (hCycA j hjA) ((hGetEq cyc _ (by omega) hMod).trans ?_)
      rcases Nat.lt_or_eq_of_le (show j + 1 ≤ A.length by omega) with hlt | heq
      · exact hCycA (j + 1) hlt
      · have hIdxB : j + 1 = A.length + 0 := by omega
        refine (hGetEq cyc _ (by omega) hIdxB).trans ?_
        rw [hCycB 0 (by omega), ← hJunc01_12]
        exact hGetEq ch₀₁ _ hj (by omega)

    have hStepB : ∀ j : ℕ, ∀ hj : j + 1 < ch₁₂.length,
        let k : Fin cyc.length := ⟨A.length + j, by omega⟩
        (cyc[k.val]'k.isLt,
         cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
        (ch₁₂[j]'(Nat.lt_of_succ_lt hj), ch₁₂[j + 1]'hj) := by
      intro j hj
      dsimp only
      have hjB : j < B.length := by omega
      have hMod : (A.length + j + 1) % cyc.length = A.length + (j + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine Prod.ext (hCycB j hjB) ((hGetEq cyc _ (by omega) hMod).trans ?_)
      rcases Nat.lt_or_eq_of_le (show j + 1 ≤ B.length by omega) with hlt | heq
      · exact hCycB (j + 1) hlt
      · have hIdxC : A.length + (j + 1) = (A.length + B.length) + 0 := by omega
        refine (hGetEq cyc _ (by omega) hIdxC).trans ?_
        rw [hCycC 0 (by omega), ← hJunc12_20]
        exact hGetEq ch₁₂ _ hj (by omega)

    have hStepC : ∀ j : ℕ, ∀ hj : j + 1 < ch₂₀.length,
        let k : Fin cyc.length := ⟨(A.length + B.length) + j, by omega⟩
        (cyc[k.val]'k.isLt,
         cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
        (ch₂₀[j]'(Nat.lt_of_succ_lt hj), ch₂₀[j + 1]'hj) := by
      intro j hj
      dsimp only
      have hjC : j < C.length := by omega
      refine Prod.ext (hCycC j hjC) ?_
      rcases Nat.lt_or_eq_of_le (show j + 1 ≤ C.length by omega) with hlt | heq
      · have hMod : ((A.length + B.length) + j + 1) % cyc.length =
            (A.length + B.length) + (j + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact (hGetEq cyc _ (by omega) hMod).trans (hCycC (j + 1) hlt)
      · have hMod : ((A.length + B.length) + j + 1) % cyc.length = 0 := by
          have hEqM : (A.length + B.length) + j + 1 = cyc.length := by omega
          rw [hEqM, Nat.mod_self]
        refine (hGetEq cyc _ (by omega) hMod).trans ?_
        rw [hCycA 0 (by omega), ← hJunc20_01]
        exact hGetEq ch₂₀ _ hj (by omega)

    have hStepFwd : ∀ k : Fin cyc.length,
        (∃ j : ℕ, ∃ hj : j + 1 < ch₀₁.length,
          (cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          (ch₀₁[j]'(Nat.lt_of_succ_lt hj), ch₀₁[j + 1]'hj)) ∨
        (∃ j : ℕ, ∃ hj : j + 1 < ch₁₂.length,
          (cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          (ch₁₂[j]'(Nat.lt_of_succ_lt hj), ch₁₂[j + 1]'hj)) ∨
        (∃ j : ℕ, ∃ hj : j + 1 < ch₂₀.length,
          (cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          (ch₂₀[j]'(Nat.lt_of_succ_lt hj), ch₂₀[j + 1]'hj)) := by
      intro k
      by_cases hk1 : k.val < A.length
      · left
        exact ⟨k.val, by omega, hStepA k.val (by omega)⟩
      · by_cases hk2 : k.val < A.length + B.length
        · right; left
          let j := k.val - A.length
          have hkEq : k = ⟨A.length + j, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
          rw [hkEq]
          exact ⟨j, by omega, hStepB j (by omega)⟩
        · right; right
          let j := k.val - (A.length + B.length)
          have hkEq : k = ⟨(A.length + B.length) + j, by have := k.isLt; omega⟩ :=
            Fin.ext (by dsimp only [j]; omega)
          rw [hkEq]
          exact ⟨j, by have := k.isLt; omega, hStepC j (by have := k.isLt; omega)⟩

    have hInc01 := (hChainInc hσ (by simp [triDir, s₀, s₁]) ch₀₁ hStep01 hMem01 hEdges01).1
    have hInc12 := (hChainInc hσ (by simp [triDir, s₁, s₂]) ch₁₂ hStep12 hMem12 hEdges12).1
    have hInc20 := (hChainInc hσ (by simp [triDir, s₂, s₀]) ch₂₀ hStep20 hMem20 hEdges20).1

    have hCycPosTri : ∀ k : Fin cyc.length,
        ∃ τ ∈ P_σ,
          (cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
            [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
      intro k
      rcases hStepFwd k with ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩
      · obtain ⟨τ, ⟨hτ_P, _, hτ_dir⟩, _⟩ := hInc01 j hj
        exact ⟨τ, hτ_P, hEq ▸ hτ_dir⟩
      · obtain ⟨τ, ⟨hτ_P, _, hτ_dir⟩, _⟩ := hInc12 j hj
        exact ⟨τ, hτ_P, hEq ▸ hτ_dir⟩
      · obtain ⟨τ, ⟨hτ_P, _, hτ_dir⟩, _⟩ := hInc20 j hj
        exact ⟨τ, hτ_P, hEq ▸ hτ_dir⟩

    have hBdryEnum : ∀ e : Finset (Fin N₂),
        e ∈ surf2BdryEdges N₂ P_std ↔
          ∃ k : Fin cyc.length,
            e = {cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} := by
      intro e
      constructor
      · intro he_bdry
        obtain ⟨he_edge, a, ha, b, hb, hab, he_carr⟩ := (hBdryChar e).mp he_bdry
        have he_amb : e ∈ surf2Edges N₂ (tris₂.map dTriFinset) := hSubEdges σ he_edge
        have hSide3 :
            ({a, b} : Finset (Fin N₁)) = {s₀, s₁} ∨
            ({a, b} : Finset (Fin N₁)) = {s₁, s₂} ∨
            ({a, b} : Finset (Fin N₁)) = {s₂, s₀} := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact False.elim (hab rfl)
          · left; rfl
          · right; right; exact Finset.pair_comm s₀ s₂
          · left; exact Finset.pair_comm s₁ s₀
          · exact False.elim (hab rfl)
          · right; left; rfl
          · right; right; rfl
          · right; left; exact Finset.pair_comm s₂ s₁
          · exact False.elim (hab rfl)
        rcases hSide3 with h01 | h12 | h20
        · rw [h01] at he_carr
          obtain ⟨j, hj, rfl⟩ := hEdges01 e he_amb he_carr
          obtain ⟨h1, h2⟩ := Prod.mk.inj (hStepA j hj)
          exact ⟨⟨j, by omega⟩, by rw [← h1, ← h2]⟩
        · rw [h12] at he_carr
          obtain ⟨j, hj, rfl⟩ := hEdges12 e he_amb he_carr
          obtain ⟨h1, h2⟩ := Prod.mk.inj (hStepB j hj)
          exact ⟨⟨A.length + j, by omega⟩, by rw [← h1, ← h2]⟩
        · rw [h20] at he_carr
          obtain ⟨j, hj, rfl⟩ := hEdges20 e he_amb he_carr
          obtain ⟨h1, h2⟩ := Prod.mk.inj (hStepC j hj)
          exact ⟨⟨(A.length + B.length) + j, by omega⟩, by rw [← h1, ← h2]⟩
      · rintro ⟨k, rfl⟩
        rcases hStepFwd k with ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩ | ⟨j, hj, hEq⟩
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          rw [h1, h2]
          obtain ⟨τ, ⟨hτ_P, hsub, _⟩, _⟩ := hInc01 j hj
          have hlt := (hStep01 j hj).1
          have hne : ch₀₁[j]'(Nat.lt_of_succ_lt hj) ≠ ch₀₁[j + 1]'hj :=
            fun h => absurd (h ▸ hlt) (lt_irrefl _)
          have he_edge :
              ({ch₀₁[j]'(Nat.lt_of_succ_lt hj), ch₀₁[j + 1]'hj} : Finset (Fin N₂)) ∈
                surf2Edges N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
              dTriFinset τ, List.mem_map_of_mem hτ_P, hsub⟩
          refine (hBdryChar _).mpr ⟨he_edge, s₀, by simp [dTriFinset, s₀],
            s₁, by simp [dTriFinset, s₁], hs01, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact (hMem01 _).mpr (List.getElem_mem _)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          rw [h1, h2]
          obtain ⟨τ, ⟨hτ_P, hsub, _⟩, _⟩ := hInc12 j hj
          have hlt := (hStep12 j hj).1
          have hne : ch₁₂[j]'(Nat.lt_of_succ_lt hj) ≠ ch₁₂[j + 1]'hj :=
            fun h => absurd (h ▸ hlt) (lt_irrefl _)
          have he_edge :
              ({ch₁₂[j]'(Nat.lt_of_succ_lt hj), ch₁₂[j + 1]'hj} : Finset (Fin N₂)) ∈
                surf2Edges N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
              dTriFinset τ, List.mem_map_of_mem hτ_P, hsub⟩
          refine (hBdryChar _).mpr ⟨he_edge, s₁, by simp [dTriFinset, s₁],
            s₂, by simp [dTriFinset, s₂], hs12, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact (hMem12 _).mpr (List.getElem_mem _)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          rw [h1, h2]
          obtain ⟨τ, ⟨hτ_P, hsub, _⟩, _⟩ := hInc20 j hj
          have hlt := (hStep20 j hj).1
          have hne : ch₂₀[j]'(Nat.lt_of_succ_lt hj) ≠ ch₂₀[j + 1]'hj :=
            fun h => absurd (h ▸ hlt) (lt_irrefl _)
          have he_edge :
              ({ch₂₀[j]'(Nat.lt_of_succ_lt hj), ch₂₀[j + 1]'hj} : Finset (Fin N₂)) ∈
                surf2Edges N₂ P_std :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
              dTriFinset τ, List.mem_map_of_mem hτ_P, hsub⟩
          refine (hBdryChar _).mpr ⟨he_edge, s₂, by simp [dTriFinset, s₂],
            s₀, by simp [dTriFinset, s₀], hs20, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact (hMem20 _).mpr (List.getElem_mem _)

    have hWalk : IsBdryCycleWalk2 N₂ P_std cyc := by
      refine ⟨hLen3_cyc, hNod_cyc, ?_, fun k => (hBdryEnum _).mpr ⟨k, rfl⟩⟩
      intro v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        let k : Fin cyc.length := ⟨i, hi⟩
        exact ⟨_, (hBdryEnum _).mpr ⟨k, rfl⟩, Finset.mem_insert_self _ _⟩
      · rintro ⟨e, he, hv_e⟩
        obtain ⟨k, rfl⟩ := (hBdryEnum e).mp he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_e
        rcases hv_e with rfl | rfl <;> exact List.getElem_mem _

    have hCorner0 : ∃ u0 ∈ cyc, p u0 = Pi.single σ.1 1 := by
      refine ⟨cyc[0]'(by omega), List.getElem_mem _, ?_⟩
      rw [hCycA 0 (by omega)]
      exact hFirst01 (by omega)

    have hCorner1 : ∃ u1 ∈ cyc, p u1 = Pi.single σ.2.1 1 := by
      refine ⟨cyc[A.length + 0]'(by omega), List.getElem_mem _, ?_⟩
      rw [hCycB 0 (by omega)]
      exact hFirst12 (by omega)

    have hVertIff : ∀ v ∈ surf2Verts N₂ P_std,
        v ∈ cyc ↔ ∃ x ∈ dTriFinset σ, p v x = 0 := by
      intro v hv
      constructor
      · intro hv_cyc
        dsimp only [cyc] at hv_cyc
        rcases List.mem_append.mp hv_cyc with hvAB | hvC
        · rcases List.mem_append.mp hvAB with hvA | hvB
          · exact ⟨s₂, by simp [dTriFinset, s₂], (hCoordA v hvA).2⟩
          · exact ⟨s₀, by simp [dTriFinset, s₀], (hCoordB v hvB).2⟩
        · exact ⟨s₁, by simp [dTriFinset, s₁], (hCoordC v hvC).2⟩
      · rintro ⟨x, hx, hpx⟩
        rcases Finset.mem_filter.mp hv with ⟨_, f, hf, hv_f⟩
        rcases List.mem_map.mp hf with ⟨τ, hτ_P, rfl⟩
        have hw : p v ∈ simplexCarrier N₁ (dTriFinset σ) :=
          ((hMemPatch σ τ).mp hτ_P).2 v hv_f
        have hsum := hSum3 hσ_dist hw
        have h0 : 0 ≤ p v s₀ := hw.1 s₀
        have h1 : 0 ≤ p v s₁ := hw.1 s₁
        have h2 : 0 ≤ p v s₂ := hw.1 s₂
        have hIn01 : p v s₂ = 0 → p v ∈ simplexCarrier N₁ {s₀, s₁} := by
          intro hz2
          refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
          by_cases hi2 : i = s₂
          · subst hi2; exact hz2
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hw.2.2 i (by simp [dTriFinset, s₀, s₁, s₂, hi.1, hi.2, hi2])
        have hIn12 : p v s₀ = 0 → p v ∈ simplexCarrier N₁ {s₁, s₂} := by
          intro hz0
          refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
          by_cases hi0 : i = s₀
          · subst hi0; exact hz0
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hw.2.2 i (by simp [dTriFinset, s₀, s₁, s₂, hi0, hi.1, hi.2])
        have hIn20 : p v s₁ = 0 → p v ∈ simplexCarrier N₁ {s₂, s₀} := by
          intro hz1
          refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
          by_cases hi1 : i = s₁
          · subst hi1; exact hz1
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hw.2.2 i (by simp [dTriFinset, s₀, s₁, s₂, hi.2, hi1, hi.1])
        dsimp only [cyc]
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · 
          rcases lt_or_eq_of_le h1 with hpos1 | hz1
          · exact List.mem_append_left _
              (List.mem_append_right _ ((hMemB v).mpr ⟨hIn12 hpx, hpos1⟩))
          · have hpos2 : 0 < p v s₂ := by dsimp [s₀, s₁, s₂] at *; linarith
            exact List.mem_append_right _ ((hMemC v).mpr ⟨hIn20 hz1.symm, hpos2⟩)
        · 
          rcases lt_or_eq_of_le h2 with hpos2 | hz2
          · exact List.mem_append_right _ ((hMemC v).mpr ⟨hIn20 hpx, hpos2⟩)
          · have hpos0 : 0 < p v s₀ := by dsimp [s₀, s₁, s₂] at *; linarith
            exact List.mem_append_left _
              (List.mem_append_left _ ((hMemA v).mpr ⟨hIn01 hz2.symm, hpos0⟩))
        · 
          rcases lt_or_eq_of_le h0 with hpos0 | hz0
          · exact List.mem_append_left _
              (List.mem_append_left _ ((hMemA v).mpr ⟨hIn01 hpx, hpos0⟩))
          · have hpos1 : 0 < p v s₁ := by dsimp [s₀, s₁, s₂] at *; linarith
            exact List.mem_append_left _
              (List.mem_append_right _ ((hMemB v).mpr ⟨hIn12 hz0.symm, hpos1⟩))

    exact ⟨cyc, hWalk, hBdryEnum, hCycPosTri, hCorner0, hCorner1, hVertIff⟩


theorem fc1tpd_patch_vertex_links : ∀ (N₂ : ℕ) (tris₂ P_σ : List (CombTri N₂)) (cyc : List (Fin N₂)),
      let P_std := P_σ.map dTriFinset
      IsClosedOriSurf2 N₂ tris₂ →
      (tris₂.map dTriFinset).Nodup →
      P_σ.Sublist tris₂ →
      (∀ e ∈ surf2Edges N₂ P_std,
        (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (P_std.filter (fun f => decide (e ⊆ f))).length = 2) →
      IsBdryCycleWalk2 N₂ P_std cyc →
      (∀ e : Finset (Fin N₂),
        e ∈ surf2BdryEdges N₂ P_std ↔
          ∃ k : Fin cyc.length,
            e = {cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) →
      (∀ v ∈ surf2Verts N₂ P_std, v ∉ cyc → ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ) →
      (∀ k : Fin cyc.length,
        ∃ τ ∈ P_σ,
          (cyc[k.val]'k.isLt,
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
            [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) →
      ∀ v ∈ surf2Verts N₂ P_std,
        let lkEdges := (P_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro N₂ tris₂ P_σ cyc P_std hOri₂ _hNodup₂ hSub hEdgeMult hCycWalk hBdryEnum hIntFull hCycDir v hv
    lkEdges lkVerts
  
  have hGetEq : ∀ (xs : List (Fin N₂)) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length),
      i = j → xs[i]'hi = xs[j]'hj := by
    intro xs i j hi hj hij
    subst hij
    rfl
  have hSuccMod : ∀ {L a : ℕ}, 3 ≤ L → a < L →
      (a + 1) % L = if a + 1 = L then 0 else a + 1 := by
    intro L a _ ha
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hPredMod : ∀ {L a : ℕ}, 3 ≤ L → a < L →
      (a + L - 1) % L = if a = 0 then L - 1 else a - 1 := by
    intro L a _ ha
    split_ifs with h
    · subst h
      simp only [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show a + L - 1 = (a - 1) + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hPredSucc : ∀ {L a : ℕ}, 3 ≤ L → a < L → ((a + L - 1) % L + 1) % L = a := by
    intro L a hL3 ha
    have hp : (a + L - 1) % L < L := Nat.mod_lt _ (by omega)
    have h1 := hPredMod hL3 ha
    rw [hSuccMod hL3 hp, h1]
    split_ifs at * <;> omega
  have hSuccEqIff : ∀ {L a b : ℕ}, 3 ≤ L → a < L → b < L →
      ((b + 1) % L = a ↔ b = (a + L - 1) % L) := by
    intro L a b hL3 ha hb
    rw [hSuccMod hL3 hb, hPredMod hL3 ha]
    split_ifs <;> omega
  have hPredNe : ∀ {L a : ℕ}, 3 ≤ L → a < L → (a + L - 1) % L ≠ a := by
    intro L a hL3 ha
    rw [hPredMod hL3 ha]
    split_ifs <;> omega
  have hSuccNe : ∀ {L a : ℕ}, 3 ≤ L → a < L → (a + 1) % L ≠ a := by
    intro L a hL3 ha
    rw [hSuccMod hL3 ha]
    split_ifs <;> omega
  have hPredNeSucc : ∀ {L a : ℕ}, 3 ≤ L → a < L → (a + L - 1) % L ≠ (a + 1) % L := by
    intro L a hL3 ha
    rw [hPredMod hL3 ha, hSuccMod hL3 ha]
    split_ifs <;> omega
  have hAddModLt : ∀ {L a r : ℕ}, a < L → r < L →
      (a + r) % L = if a + r < L then a + r else a + r - L := by
    intro L a r ha hr
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hsplit : a + r = (a + r - L) + L := by omega
      calc (a + r) % L = ((a + r - L) + L) % L := congrArg (· % L) hsplit
        _ = (a + r - L) % L := Nat.add_mod_right _ _
        _ = a + r - L := Nat.mod_eq_of_lt (by omega)
  have hDiffMod : ∀ {L a b : ℕ}, a < L → b < L →
      (b + L - a) % L = if a ≤ b then b - a else b + L - a := by
    intro L a b ha hb
    split_ifs with h
    · have hsplit : b + L - a = (b - a) + L := by omega
      calc (b + L - a) % L = ((b - a) + L) % L := congrArg (· % L) hsplit
        _ = (b - a) % L := Nat.add_mod_right _ _
        _ = b - a := Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  
  have hDegV : (lkEdges.filter (fun s => decide (v ∈ s))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
    simp
  have hDegEq : ∀ u : Fin N₂, u ≠ v →
      (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (P_std.filter (fun f => decide (({v, u} : Finset (Fin N₂)) ⊆ f))).length := by
    intro u huv
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    refine List.filter_congr ?_
    intro f _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, huv⟩, h.1⟩⟩
  have hLkVertEdge : ∀ u ∈ lkVerts,
      u ≠ v ∧ ({v, u} : Finset (Fin N₂)) ∈ surf2Edges N₂ P_std := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    have hf_mem : f ∈ P_std := (List.mem_filter.mp hf_filt).1
    have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
    have huv : u ≠ v := by
      intro hEq
      subst hEq
      exact (Finset.mem_sdiff.mp hus).2 (Finset.mem_singleton_self _)
    have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
    refine ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_mem, ?_⟩⟩
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hvf, huf⟩
  have hDeg12 : ∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    obtain ⟨huv, hedge⟩ := hLkVertEdge u hu
    rw [hDegEq u huv]
    exact hEdgeMult _ hedge
  have hBdryToLk : ∀ u : Fin N₂, u ≠ v →
      ({v, u} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std →
      u ∈ lkVerts ∧ (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
    intro u huv hbe
    have he_edges : ({v, u} : Finset (Fin N₂)) ∈ surf2Edges N₂ P_std :=
      (Finset.mem_filter.mp hbe).1
    have hlen1 : (P_std.filter (fun f => decide (({v, u} : Finset (Fin N₂)) ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp hbe).2
    rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f, hf_mem, hsub⟩
    have hvf : v ∈ f := hsub (Finset.mem_insert_self v {u})
    have huf : u ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have hu_lk : u ∈ lkVerts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvf⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr huv⟩
    exact ⟨hu_lk, (hDegEq u huv).trans hlen1⟩
  have hDeg1ToBdry : ∀ u : Fin N₂,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 →
      u ≠ v ∧ ({v, u} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
    intro u h1
    have huv : u ≠ v := by
      intro hEq
      subst hEq
      omega
    cases hlist : lkEdges.filter (fun s => decide (u ∈ s)) with
    | nil =>
      rw [hlist] at h1
      contradiction
    | cons s tl =>
      have hs_filt : s ∈ lkEdges.filter (fun s => decide (u ∈ s)) := by
        rw [hlist]
        exact List.mem_cons_self
      have hs_mem : s ∈ lkEdges := (List.mem_filter.mp hs_filt).1
      have hus : u ∈ s := of_decide_eq_true (List.mem_filter.mp hs_filt).2
      have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_mem, hus⟩
      have hedge : ({v, u} : Finset (Fin N₂)) ∈ surf2Edges N₂ P_std := (hLkVertEdge u hu_lk).2
      have hlen1 : (P_std.filter (fun f => decide (({v, u} : Finset (Fin N₂)) ⊆ f))).length = 1 :=
        (hDegEq u huv).symm.trans h1
      exact ⟨huv, Finset.mem_filter.mpr ⟨hedge, hlen1⟩⟩
  have hIntDeg2 : (¬ ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro hNoBdry u hu
    rcases hDeg12 u hu with h1 | h2
    · exfalso
      have hbe := (hDeg1ToBdry u h1).2
      exact hNoBdry ⟨{v, u}, hbe, Finset.mem_insert_self v {u}⟩
    · exact h2
  have hBdrySpec : (∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∃ m : Fin cyc.length,
        cyc[m.val]'m.isLt = v ∧
        let u_prev := cyc[(m.val + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
        let u_next := cyc[(m.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
        u_prev ≠ u_next ∧
        u_prev ∈ lkVerts ∧
        u_next ∈ lkVerts ∧
        (∀ u : Fin N₂, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔ (u = u_prev ∨ u = u_next)) := by
    intro hBdry
    have hM3 : 3 ≤ cyc.length := hCycWalk.1
    have hCycNodup : cyc.Nodup := hCycWalk.2.1
    have hM_pos : 0 < cyc.length := by omega
    have hv_cyc : v ∈ cyc := (hCycWalk.2.2.1 v).mpr hBdry
    obtain ⟨m_val, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hv_cyc
    let m : Fin cyc.length := ⟨m_val, hm_lt⟩
    let ip_val : ℕ := (m.val + cyc.length - 1) % cyc.length
    have hip_lt : ip_val < cyc.length := Nat.mod_lt _ hM_pos
    let i_prev : Fin cyc.length := ⟨ip_val, hip_lt⟩
    let in_val : ℕ := (m.val + 1) % cyc.length
    have hin_lt : in_val < cyc.length := Nat.mod_lt _ hM_pos
    let u_prev : Fin N₂ := cyc[ip_val]'hip_lt
    let u_next : Fin N₂ := cyc[in_val]'hin_lt
    have hip_ne_m : ip_val ≠ m.val := hPredNe hM3 m.isLt
    have hin_ne_m : in_val ≠ m.val := hSuccNe hM3 m.isLt
    have hip_ne_in : ip_val ≠ in_val := hPredNeSucc hM3 m.isLt
    have hup_ne_v : u_prev ≠ v := by
      rw [← hm_eq]
      intro hEq
      exact hip_ne_m ((hCycNodup.getElem_inj_iff).mp hEq)
    have hun_ne_v : u_next ≠ v := by
      rw [← hm_eq]
      intro hEq
      exact hin_ne_m ((hCycNodup.getElem_inj_iff).mp hEq)
    have hup_ne_un : u_prev ≠ u_next := by
      intro hEq
      exact hip_ne_in ((hCycNodup.getElem_inj_iff).mp hEq)
    have hbe_prev : ({v, u_prev} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
      have hstep := hCycWalk.2.2.2 i_prev
      have hidx : (i_prev.val + 1) % cyc.length = m.val := hPredSucc hM3 m.isLt
      have h2 : cyc[(i_prev.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)) = v := by
        exact (hGetEq cyc _ m.isLt hidx).trans hm_eq
      rw [h2, Finset.pair_comm] at hstep
      exact hstep
    have hbe_next : ({v, u_next} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
      have hstep := hCycWalk.2.2.2 m
      have hm_eq' : cyc[m.val]'m.isLt = v := hm_eq
      rw [hm_eq'] at hstep
      exact hstep
    obtain ⟨hup_lk, hup_deg1⟩ := hBdryToLk u_prev hup_ne_v hbe_prev
    obtain ⟨hun_lk, hun_deg1⟩ := hBdryToLk u_next hun_ne_v hbe_next
    have hDeg1Iff : ∀ u : Fin N₂,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔ (u = u_prev ∨ u = u_next) := by
      intro u
      constructor
      · intro h1
        obtain ⟨huv, hbe⟩ := hDeg1ToBdry u h1
        obtain ⟨k, hk_eq⟩ := (hBdryEnum {v, u}).mp hbe
        have hv_mem : v ∈ ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N₂)) := by
          rw [← hk_eq]
          exact Finset.mem_insert_self v {u}
        have hu_mem : u ∈ ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N₂)) := by
          rw [← hk_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        rcases Finset.mem_insert.mp hv_mem with hvk | hvk1
        · have hk_m' : k.val = m.val :=
            (hCycNodup.getElem_inj_iff).mp (hvk.symm.trans hm_eq.symm)
          rcases Finset.mem_insert.mp hu_mem with huk | huk1
          · exfalso
            exact huv (huk.trans hvk.symm)
          · right
            have hidx_kn : (k.val + 1) % cyc.length = in_val := by
              dsimp only [in_val]
              rw [hk_m']
            have h1eq : cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = u_next :=
              hGetEq cyc _ hin_lt hidx_kn
            exact (Finset.mem_singleton.mp huk1).trans h1eq
        · have hv_k1 : v = cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) :=
            Finset.mem_singleton.mp hvk1
          have hm_k1 : (k.val + 1) % cyc.length = m.val :=
            (hCycNodup.getElem_inj_iff).mp (hv_k1.symm.trans hm_eq.symm)
          have hk_ip : k.val = ip_val := (hSuccEqIff hM3 m.isLt k.isLt).mp hm_k1
          rcases Finset.mem_insert.mp hu_mem with huk | huk1
          · left
            exact huk.trans (hGetEq cyc k.isLt hip_lt hk_ip)
          · exfalso
            exact huv ((Finset.mem_singleton.mp huk1).trans hv_k1.symm)
      · rintro (rfl | rfl)
        · exact hup_deg1
        · exact hun_deg1
    have hFiltEq : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
        ({u_prev, u_next} : Finset (Fin N₂)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hDeg1Iff]
      exact ⟨fun h => h.2, fun h => by
        rcases h with rfl | rfl
        · exact ⟨hup_lk, Or.inl rfl⟩
        · exact ⟨hun_lk, Or.inr rfl⟩⟩
    refine ⟨?_, m, hm_eq, hup_ne_un, hup_lk, hun_lk, hDeg1Iff⟩
    rw [hFiltEq]
    exact Finset.card_pair hup_ne_un
  
  let A : List (Fin N₂ × Fin N₂) := combLinkArrows P_σ v
  have hLkListGen : ∀ L : List (CombTri N₂),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (((L.map dTriFinset).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) =
        (combLinkArrows L v).map (fun p => ({p.1, p.2} : Finset (Fin N₂))) := by
    intro L
    induction L with
    | nil =>
      intro _
      rfl
    | cons t ts ih =>
      intro hDist
      obtain ⟨h12, h23, h31⟩ := hDist t List.mem_cons_self
      have ihts := ih (fun t' ht' => hDist t' (List.mem_cons_of_mem _ ht'))
      by_cases hv1 : v = t.1
      · have hmem : decide (v ∈ dTriFinset t) = true := by
          simp [dTriFinset, hv1]
        rw [List.map_cons, List.filter_cons_of_pos (p := fun f => decide (v ∈ f)) hmem, List.map_cons]
        have hrhs : combLinkArrows (t :: ts) v = (t.2.1, t.2.2) :: combLinkArrows ts v := by
          unfold combLinkArrows
          rw [List.filterMap_cons, ite_eq_left hv1]
        rw [hrhs, List.map_cons, ihts]
        congr 1
        ext x
        simp only [dTriFinset, hv1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1 | hx2 | hx3, hne⟩
          · exact False.elim (hne hx1)
          · exact Or.inl hx2
          · exact Or.inr hx3
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), h31⟩
      · by_cases hv2 : v = t.2.1
        · have hmem : decide (v ∈ dTriFinset t) = true := by
            simp [dTriFinset, hv2]
          rw [List.map_cons, List.filter_cons_of_pos (p := fun f => decide (v ∈ f)) hmem, List.map_cons]
          have hrhs : combLinkArrows (t :: ts) v = (t.2.2, t.1) :: combLinkArrows ts v := by
            unfold combLinkArrows
            rw [List.filterMap_cons, ite_eq_right hv1, ite_eq_left hv2]
          rw [hrhs, List.map_cons, ihts]
          congr 1
          ext x
          simp only [dTriFinset, hv2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx1 | hx2 | hx3, hne⟩
            · exact Or.inr hx1
            · exact False.elim (hne hx2)
            · exact Or.inl hx3
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
            · exact ⟨Or.inl rfl, h12⟩
        · by_cases hv3 : v = t.2.2
          · have hmem : decide (v ∈ dTriFinset t) = true := by
              simp [dTriFinset, hv3]
            rw [List.map_cons, List.filter_cons_of_pos (p := fun f => decide (v ∈ f)) hmem, List.map_cons]
            have hrhs : combLinkArrows (t :: ts) v = (t.1, t.2.1) :: combLinkArrows ts v := by
              unfold combLinkArrows
              rw [List.filterMap_cons, ite_eq_right hv1, ite_eq_right hv2, ite_eq_left hv3]
            rw [hrhs, List.map_cons, ihts]
            congr 1
            ext x
            simp only [dTriFinset, hv3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx1 | hx2 | hx3, hne⟩
              · exact Or.inl hx1
              · exact Or.inr hx2
              · exact False.elim (hne hx3)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h31.symm⟩
              · exact ⟨Or.inr (Or.inl rfl), h23⟩
          · have hmem : ¬ (decide (v ∈ dTriFinset t) = true) := by
              simp [dTriFinset, hv1, hv2, hv3]
            rw [List.map_cons, List.filter_cons_of_neg (p := fun f => decide (v ∈ f)) hmem]
            have hrhs : combLinkArrows (t :: ts) v = combLinkArrows ts v := by
              unfold combLinkArrows
              rw [List.filterMap_cons, ite_eq_right hv1, ite_eq_right hv2, ite_eq_right hv3]
            rw [hrhs]
            exact ihts
  have hLkEq : lkEdges = A.map (fun p => ({p.1, p.2} : Finset (Fin N₂))) :=
    hLkListGen P_σ (fun t ht => hOri₂.2.2.2.1 t (hSub.subset ht))
  have hSubArrows : A.Sublist (combLinkArrows tris₂ v) :=
    hSub.filterMap _
  have hDirArrow : ∀ u : Fin N₂,
      (∃ τ ∈ P_σ, (v, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) →
      ∃ w : Fin N₂, (u, w) ∈ A := by
    rintro u ⟨τ, hτ, hmem⟩
    obtain ⟨h12, h23, h31⟩ := hOri₂.2.2.2.1 τ (hSub.subset hτ)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hv1, hu2⟩ | ⟨hv2, hu3⟩ | ⟨hv3, hu1⟩
    · refine ⟨τ.2.2, List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩⟩
      simp [hv1, hu2]
    · refine ⟨τ.1, List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩⟩
      simp [hv2, hu3, h12.symm]
    · refine ⟨τ.2.1, List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩⟩
      simp [hv3, hu1, h31, h23.symm]
  have hFullArrows : (∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ) →
      ∀ p ∈ combLinkArrows tris₂ v, p ∈ A := by
    intro hFull p hp
    obtain ⟨τ, hτ, hopt⟩ := List.mem_filterMap.mp hp
    have hv_τ : v ∈ dTriFinset τ := by
      by_contra hnot
      have hn1 : v ≠ τ.1 := fun h => hnot (by simp [dTriFinset, h])
      have hn2 : v ≠ τ.2.1 := fun h => hnot (by simp [dTriFinset, h])
      have hn3 : v ≠ τ.2.2 := fun h => hnot (by simp [dTriFinset, h])
      simp [hn1, hn2, hn3] at hopt
    exact List.mem_filterMap.mpr ⟨τ, hFull τ hτ hv_τ, hopt⟩
  
  obtain ⟨us, hus_nodup, _hv_notin, hd3, hPerm⟩ := hOri₂.2.2.2.2.2.2.1 v
  let d : ℕ := us.length
  have hd_pos : 0 < d := by omega
  let arrowAt : Fin d → Fin N₂ × Fin N₂ := fun i =>
    (us[i.val]'i.isLt, us[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos))
  let cycArrows : List (Fin N₂ × Fin N₂) := (List.finRange d).map arrowAt
  have hArrowInj : Function.Injective arrowAt := by
    intro i j hij
    have hfst : us[i.val]'i.isLt = us[j.val]'j.isLt := congrArg Prod.fst hij
    exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hfst)
  have hCycArrows_nodup : cycArrows.Nodup :=
    (List.nodup_finRange d).map hArrowInj
  have hA_nodup : A.Nodup :=
    hSubArrows.nodup (hPerm.nodup_iff.mpr hCycArrows_nodup)
  have hA_sub : ∀ p ∈ A, p ∈ cycArrows :=
    fun p hp => hPerm.mem_iff.mp (hSubArrows.subset hp)
  let inA : Fin d → Prop := fun i => arrowAt i ∈ A
  let R_lk : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c
  have hRT_symm : ∀ {x y : Fin N₂},
      Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨c, hc, hb, hc'⟩
      exact Relation.ReflTransGen.head ⟨c, hc, hc', hb⟩ ih
  have hStepArrow : ∀ i : Fin d, inA i →
      R_lk (us[i.val]'i.isLt) (us[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos)) := by
    intro i hi
    refine ⟨{(arrowAt i).1, (arrowAt i).2}, ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    rw [hLkEq]
    exact List.mem_map_of_mem hi
  have hConn : IsSimpleGraphConn lkVerts lkEdges := by
    by_cases hBdry : ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e
    · 
      obtain ⟨_, m, hm_eq, hup_ne_un, hup_lk, _, hDeg1Iff⟩ := hBdrySpec hBdry
      let u_prev : Fin N₂ :=
        cyc[(m.val + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      let u_next : Fin N₂ :=
        cyc[(m.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
      change u_prev ≠ u_next at hup_ne_un
      change u_prev ∈ lkVerts at hup_lk
      change ∀ u : Fin N₂,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔ (u = u_prev ∨ u = u_next) at hDeg1Iff
      obtain ⟨τ_m, hτ_m, hdir_m⟩ := hCycDir m
      have hm_eq' : cyc[m.val]'m.isLt = v := hm_eq
      rw [hm_eq'] at hdir_m
      obtain ⟨w_next, hw_next⟩ := hDirArrow u_next ⟨τ_m, hτ_m, hdir_m⟩
      
      let prevIdx : Fin d → Fin d := fun k => ⟨(k.val + d - 1) % d, Nat.mod_lt _ hd_pos⟩
      let nextIdx : Fin d → Fin d := fun k => ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
      have hNextEqPrevIff : ∀ i k : Fin d, nextIdx i = k ↔ i = prevIdx k := by
        intro i k
        simp only [nextIdx, prevIdx, Fin.ext_iff]
        exact hSuccEqIff hd3 k.isLt i.isLt
      have hPrevSuccIdx : ∀ k : Fin d, nextIdx (prevIdx k) = k :=
        fun k => (hNextEqPrevIff (prevIdx k) k).mpr rfl
      have hPrevNeIdx : ∀ k : Fin d, prevIdx k ≠ k := by
        intro k hk
        exact hPredNe hd3 k.isLt (congrArg Fin.val hk)
      
      have hParity : ∀ k : Fin d,
          (lkEdges.filter (fun s => decide (us[k.val]'k.isLt ∈ s))).length = 1 ↔
            ¬ (inA (prevIdx k) ↔ inA k) := by
        intro k
        let u_k : Fin N₂ := us[k.val]'k.isLt
        let L_k := A.filter (fun p => decide (u_k ∈ ({p.1, p.2} : Finset (Fin N₂))))
        have hLenEq : (lkEdges.filter (fun s => decide (u_k ∈ s))).length = L_k.toFinset.card := by
          rw [hLkEq, List.filter_map, List.length_map]
          exact (List.toFinset_card_of_nodup (hA_nodup.filter _)).symm
        have hMemToFinset : ∀ p : Fin N₂ × Fin N₂,
            p ∈ L_k.toFinset ↔
              (p = arrowAt k ∧ inA k) ∨ (p = arrowAt (prevIdx k) ∧ inA (prevIdx k)) := by
          intro p
          simp only [L_k, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hpA, h1 | h2⟩
            · obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hA_sub p hpA)
              have hik : k = i := Fin.ext ((hus_nodup.getElem_inj_iff).mp h1)
              subst hik
              exact Or.inl ⟨rfl, hpA⟩
            · obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hA_sub p hpA)
              have hni : nextIdx i = k :=
                Fin.ext ((hus_nodup.getElem_inj_iff).mp h2).symm
              have hip : i = prevIdx k := (hNextEqPrevIff i k).mp hni
              subst hip
              exact Or.inr ⟨rfl, hpA⟩
          · rintro (⟨rfl, hk⟩ | ⟨rfl, hkp⟩)
            · exact ⟨hk, Or.inl rfl⟩
            · refine ⟨hkp, Or.inr ?_⟩
              exact (hGetEq us _ _ (congrArg Fin.val (hPrevSuccIdx k))).symm
        have hArrNe : arrowAt k ≠ arrowAt (prevIdx k) :=
          fun h => hPrevNeIdx k (hArrowInj h).symm
        rw [hLenEq]
        by_cases hk : inA k <;> by_cases hkp : inA (prevIdx k)
        · have hSet : L_k.toFinset = {arrowAt k, arrowAt (prevIdx k)} := by
            ext p
            simp [hMemToFinset, hk, hkp]
          rw [hSet, Finset.card_pair hArrNe]
          simp [hk, hkp]
        · have hSet : L_k.toFinset = {arrowAt k} := by
            ext p
            simp [hMemToFinset, hk, hkp]
          rw [hSet, Finset.card_singleton]
          simp [hk, hkp]
        · have hSet : L_k.toFinset = {arrowAt (prevIdx k)} := by
            ext p
            simp [hMemToFinset, hk, hkp]
          rw [hSet, Finset.card_singleton]
          simp [hk, hkp]
        · have hSet : L_k.toFinset = ∅ := by
            ext p
            simp [hMemToFinset, hk, hkp]
          rw [hSet, Finset.card_empty]
          simp [hk, hkp]
      
      obtain ⟨k_next, _, hk_next_arr⟩ := List.mem_map.mp (hA_sub (u_next, w_next) hw_next)
      have hin_knext : inA k_next := by
        change arrowAt k_next ∈ A
        rw [hk_next_arr]
        exact hw_next
      have hus_knext : us[k_next.val]'k_next.isLt = u_next :=
        congrArg Prod.fst hk_next_arr
      have hex_kprev : ∃ k_prev : Fin d, us[k_prev.val]'k_prev.isLt = u_prev := by
        rcases (Finset.mem_filter.mp hup_lk).2 with ⟨s, hs, hus_s⟩
        rw [hLkEq] at hs
        rcases List.mem_map.mp hs with ⟨p, hpA, rfl⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hA_sub p hpA)
        rcases Finset.mem_insert.mp hus_s with h1 | h2
        · exact ⟨i, h1.symm⟩
        · exact ⟨nextIdx i, (Finset.mem_singleton.mp h2).symm⟩
      obtain ⟨k_prev, hus_kprev⟩ := hex_kprev
      have hk_ne : k_prev ≠ k_next := by
        intro hEq
        apply hup_ne_un
        rw [← hus_kprev, ← hus_knext, hEq]
      
      let idx : ℕ → Fin d := fun r => ⟨(k_next.val + r) % d, Nat.mod_lt _ hd_pos⟩
      let L_arc : ℕ := (k_prev.val + d - k_next.val) % d
      have hL_lt : L_arc < d := Nat.mod_lt _ hd_pos
      have hIdx0 : idx 0 = k_next :=
        Fin.ext (by simp [idx, Nat.mod_eq_of_lt k_next.isLt])
      have hIdxL : idx L_arc = k_prev := by
        apply Fin.ext
        have hLArcEq : L_arc =
            if k_next.val ≤ k_prev.val then k_prev.val - k_next.val
            else k_prev.val + d - k_next.val :=
          hDiffMod k_next.isLt k_prev.isLt
        dsimp only [idx]
        rw [hAddModLt k_next.isLt hL_lt, hLArcEq]
        split_ifs <;> omega
      have hL_pos : 1 ≤ L_arc := by
        by_contra h0
        have hLz : L_arc = 0 := by omega
        apply hk_ne
        rw [← hIdxL, hLz, hIdx0]
      have hIdxInj : ∀ {r₁ r₂ : ℕ}, r₁ < d → r₂ < d → idx r₁ = idx r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ hEq
        have hVal : (k_next.val + r₁) % d = (k_next.val + r₂) % d := congrArg Fin.val hEq
        rw [hAddModLt k_next.isLt hr₁, hAddModLt k_next.isLt hr₂] at hVal
        split_ifs at hVal <;> omega
      have hIdxSurj : ∀ i : Fin d, ∃ r < d, idx r = i := by
        intro i
        let r := (i.val + d - k_next.val) % d
        have hr_lt : r < d := Nat.mod_lt _ hd_pos
        have hrEq : r =
            if k_next.val ≤ i.val then i.val - k_next.val
            else i.val + d - k_next.val :=
          hDiffMod k_next.isLt i.isLt
        refine ⟨r, hr_lt, Fin.ext ?_⟩
        dsimp only [idx]
        rw [hAddModLt k_next.isLt hr_lt, hrEq]
        split_ifs <;> omega
      have hNextIdx : ∀ r : ℕ, nextIdx (idx r) = idx (r + 1) := by
        intro r
        apply Fin.ext
        dsimp only [nextIdx, idx]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hPrevIdx : ∀ r : ℕ, prevIdx (idx (r + 1)) = idx r :=
        fun r => ((hNextEqPrevIff (idx r) (idx (r + 1))).mp (hNextIdx r)).symm
      have hTrans : ∀ r : ℕ, r + 1 < d →
          (¬ (inA (idx r) ↔ inA (idx (r + 1))) ↔ r + 1 = L_arc) := by
        intro r hr1
        rw [← hPrevIdx r, ← hParity (idx (r + 1)), hDeg1Iff]
        rw [← hus_kprev, ← hus_knext, ← hIdxL, ← hIdx0]
        constructor
        · rintro (h1 | h2)
          · have hIdxEq : idx (r + 1) = idx L_arc :=
              Fin.ext ((hus_nodup.getElem_inj_iff).mp h1)
            exact hIdxInj hr1 hL_lt hIdxEq
          · exfalso
            have hIdxEq : idx (r + 1) = idx 0 :=
              Fin.ext ((hus_nodup.getElem_inj_iff).mp h2)
            have h0eq : r + 1 = 0 := hIdxInj hr1 hd_pos hIdxEq
            omega
        · intro hrEq
          left
          exact hGetEq us _ _ (congrArg (fun x => (idx x).val) hrEq)
      have hInArc : ∀ r : ℕ, r < L_arc → inA (idx r) := by
        intro r
        induction r with
        | zero =>
          intro _
          rw [hIdx0]
          exact hin_knext
        | succ r ih =>
          intro hr1
          have hr : r < L_arc := Nat.lt_of_succ_lt hr1
          have hin_r : inA (idx r) := ih hr
          have hr1_d : r + 1 < d := Nat.lt_trans hr1 hL_lt
          have hne_L : r + 1 ≠ L_arc := by omega
          have hnot_flip : ¬ ¬ (inA (idx r) ↔ inA (idx (r + 1))) :=
            fun hfl => hne_L ((hTrans r hr1_d).mp hfl)
          by_cases hin_r1 : inA (idx (r + 1))
          · exact hin_r1
          · exfalso
            exact hnot_flip (fun hiff => hin_r1 (hiff.mp hin_r))
      have hNotAtL : ¬ inA (idx L_arc) := by
        intro hin_L
        have hprev_in : inA (idx (L_arc - 1)) := hInArc (L_arc - 1) (by omega)
        have heq_L : (L_arc - 1) + 1 = L_arc := by omega
        have hflip : ¬ (inA (idx (L_arc - 1)) ↔ inA (idx ((L_arc - 1) + 1))) :=
          (hTrans (L_arc - 1) (by omega)).mpr heq_L
        rw [heq_L] at hflip
        exact hflip ⟨fun _ => hin_L, fun _ => hprev_in⟩
      have hOutArc : ∀ t : ℕ, L_arc + t < d → ¬ inA (idx (L_arc + t)) := by
        intro t
        induction t with
        | zero =>
          intro _
          simpa only [Nat.add_zero] using hNotAtL
        | succ t ih =>
          intro ht1
          have ht : L_arc + t < d := by omega
          have hnot_t : ¬ inA (idx (L_arc + t)) := ih ht
          have hstep_d : (L_arc + t) + 1 < d := by omega
          have hne_L : (L_arc + t) + 1 ≠ L_arc := by omega
          have hnot_flip : ¬ ¬ (inA (idx (L_arc + t)) ↔ inA (idx ((L_arc + t) + 1))) :=
            fun hfl => hne_L ((hTrans (L_arc + t) hstep_d).mp hfl)
          intro hin_t1
          have hin_t1' : inA (idx ((L_arc + t) + 1)) := by
            simpa only [Nat.add_assoc] using hin_t1
          exact hnot_flip (fun hiff => hnot_t (hiff.mpr hin_t1'))
      have hArcIff : ∀ r : ℕ, r < d → (inA (idx r) ↔ r < L_arc) := by
        intro r hr
        constructor
        · intro hin
          by_contra hge
          have hEq : r = L_arc + (r - L_arc) := by omega
          have hnot : ¬ inA (idx (L_arc + (r - L_arc))) := hOutArc (r - L_arc) (by omega)
          rw [← hEq] at hnot
          exact hnot hin
        · exact hInArc r
      have hReachArc : ∀ s : ℕ, s ≤ L_arc →
          Relation.ReflTransGen R_lk
            (us[(idx 0).val]'(idx 0).isLt) (us[(idx s).val]'(idx s).isLt) := by
        intro s
        induction s with
        | zero =>
          intro _
          exact Relation.ReflTransGen.refl
        | succ s ih =>
          intro hs1
          have hs : s < L_arc := Nat.lt_of_succ_le hs1
          have hstep_raw := hStepArrow (idx s) (hInArc s hs)
          have hEqVal : ((idx s).val + 1) % d = (idx (s + 1)).val :=
            congrArg Fin.val (hNextIdx s)
          have hEqVert : us[((idx s).val + 1) % d]'(Nat.mod_lt _ hd_pos) =
              us[(idx (s + 1)).val]'(idx (s + 1)).isLt :=
            hGetEq us _ _ hEqVal
          rw [hEqVert] at hstep_raw
          exact Relation.ReflTransGen.tail (ih (Nat.le_of_lt hs)) hstep_raw
      have hMemArcVert : ∀ u ∈ lkVerts, ∃ s ≤ L_arc, u = us[(idx s).val]'(idx s).isLt := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨c, hc, huc⟩
        rw [hLkEq] at hc
        rcases List.mem_map.mp hc with ⟨p, hpA, rfl⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hA_sub p hpA)
        obtain ⟨r, hr_d, rfl⟩ := hIdxSurj i
        have hr_L : r < L_arc := (hArcIff r hr_d).mp hpA
        rcases Finset.mem_insert.mp huc with h1 | h2
        · exact ⟨r, Nat.le_of_lt hr_L, h1⟩
        · refine ⟨r + 1, hr_L, (Finset.mem_singleton.mp h2).trans ?_⟩
          exact hGetEq us _ _ (congrArg Fin.val (hNextIdx r))
      refine ⟨⟨u_prev, hup_lk⟩, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨s₁, hs₁, rfl⟩ := hMemArcVert u₁ hu₁
      obtain ⟨s₂, hs₂, rfl⟩ := hMemArcVert u₂ hu₂
      exact Relation.ReflTransGen.trans (hRT_symm (hReachArc s₁ hs₁)) (hReachArc s₂ hs₂)
    · 
      have hv_ncyc : v ∉ cyc := fun hvc => hBdry ((hCycWalk.2.2.1 v).mp hvc)
      have hInAll : ∀ i : Fin d, inA i := by
        intro i
        have hmem_cyc : arrowAt i ∈ cycArrows :=
          List.mem_map_of_mem (List.mem_finRange i)
        have hmem_tris : arrowAt i ∈ combLinkArrows tris₂ v :=
          hPerm.mem_iff.mpr hmem_cyc
        exact hFullArrows (hIntFull v hv hv_ncyc) (arrowAt i) hmem_tris
      have hu0_lk : us[0]'hd_pos ∈ lkVerts := by
        let i0 : Fin d := ⟨0, hd_pos⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, {(arrowAt i0).1, (arrowAt i0).2}, ?_,
          Finset.mem_insert_self _ _⟩
        rw [hLkEq]
        exact List.mem_map_of_mem (hInAll i0)
      have hReachFull : ∀ r : ℕ, ∀ hr : r < d,
          Relation.ReflTransGen R_lk (us[0]'hd_pos) (us[r]'hr) := by
        intro r
        induction r with
        | zero =>
          intro _
          exact Relation.ReflTransGen.refl
        | succ r ih =>
          intro hr1
          have hr : r < d := Nat.lt_of_succ_lt hr1
          have hstep_raw := hStepArrow ⟨r, hr⟩ (hInAll ⟨r, hr⟩)
          have hEqVert : us[(r + 1) % d]'(Nat.mod_lt _ hd_pos) = us[r + 1]'hr1 :=
            hGetEq us _ _ (Nat.mod_eq_of_lt hr1)
          rw [hEqVert] at hstep_raw
          exact Relation.ReflTransGen.tail (ih hr) hstep_raw
      have hMemFullVert : ∀ u ∈ lkVerts, ∃ k : Fin d, u = us[k.val]'k.isLt := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨c, hc, huc⟩
        rw [hLkEq] at hc
        rcases List.mem_map.mp hc with ⟨p, hpA, rfl⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hA_sub p hpA)
        rcases Finset.mem_insert.mp huc with h1 | h2
        · exact ⟨i, h1⟩
        · exact ⟨⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩, Finset.mem_singleton.mp h2⟩
      refine ⟨⟨us[0]'hd_pos, hu0_lk⟩, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨k₁, rfl⟩ := hMemFullVert u₁ hu₁
      obtain ⟨k₂, rfl⟩ := hMemFullVert u₂ hu₂
      exact Relation.ReflTransGen.trans
        (hRT_symm (hReachFull k₁.val k₁.isLt))
        (hReachFull k₂.val k₂.isLt)
  exact ⟨hConn, fun hBdry => ⟨(hBdrySpec hBdry).1, hDeg12⟩, hIntDeg2⟩


theorem fc1tpd_planar_patch_euler_one : ∀ (N : ℕ) (P : List (CombTri N)) (cyc : List (Fin N))
      (Φ : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      let P_std := P.map dTriFinset
      P_std.Nodup →
      (∀ τ ∈ P, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (∀ e ∈ surf2Edges N P_std,
        (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (P_std.filter (fun f => decide (e ⊆ f))).length = 2) →
      IsBdryCycleWalk2 N P_std cyc →
      (∀ e : Finset (Fin N),
        e ∈ surf2BdryEdges N P_std ↔
          ∃ k : Fin cyc.length,
            e = {cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) →
      Set.InjOn Φ (surf2Carrier N P_std) →
      Φ '' (surf2Carrier N P_std) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} →
      (∀ τ ∈ P,
        0 < det2D (Φ (Pi.single τ.2.1 1) - Φ (Pi.single τ.1 1))
                  (Φ (Pi.single τ.2.2 1) - Φ (Pi.single τ.1 1))) →
      (∃ u0 ∈ cyc, Φ (Pi.single u0 1) = (0, 0)) →
      (∃ u1 ∈ cyc, Φ (Pi.single u1 1) = (1, 0)) →
      (∀ v ∈ surf2Verts N P_std,
        let p := Φ (Pi.single v 1)
        v ∈ cyc ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1)) →
      ((surf2Verts N P_std).card : ℤ) - ((surf2Edges N P_std).card : ℤ) + (P_std.length : ℤ) = 1 :=
by
  intro N P cyc Φ P_std hNodup hDist hEdgeMult hCycWalk hBdryEnum hInj hImg hDet hu0_ex hu1_ex hCycIff
  rcases hCycWalk with ⟨hM3, hCycNodup, hCycVert, _hCycStep⟩
  let V : Finset (Fin N) := surf2Verts N P_std
  let E : Finset (Finset (Fin N)) := surf2Edges N P_std
  let E_b : Finset (Finset (Fin N)) := surf2BdryEdges N P_std
  let C : Finset (Fin N) := cyc.toFinset

  
  
  
  have hC_sub : C ⊆ V := by
    intro v hv
    have hv_cyc : v ∈ cyc := List.mem_toFinset.mp hv
    obtain ⟨e, he_b, hve⟩ := (hCycVert v).mp hv_cyc
    have he_E : e ∈ E := (Finset.mem_filter.mp he_b).1
    obtain ⟨_, _, f, hf, hef⟩ := Finset.mem_filter.mp he_E
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hef hve⟩

  have hC_card : C.card = cyc.length := List.toFinset_card_of_nodup hCycNodup

  have hEb_card : E_b.card = cyc.length := by
    let eOf : Fin cyc.length → Finset (Fin N) := fun k =>
      {cyc[k.val]'k.isLt,
       cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}
    have hInj_eOf : Function.Injective eOf := by
      intro i j hij
      have hi_in : cyc[i.val]'i.isLt ∈ eOf j := by
        rw [← hij]
        exact Finset.mem_insert_self _ _
      simp only [eOf, Finset.mem_insert, Finset.mem_singleton] at hi_in
      rcases hi_in with h_eq0 | h_eq1
      · exact Fin.ext ((hCycNodup.getElem_inj_iff).mp h_eq0)
      · exfalso
        have hij1 : i.val = (j.val + 1) % cyc.length := (hCycNodup.getElem_inj_iff).mp h_eq1
        have hi1_in : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ eOf j := by
          rw [← hij]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [eOf, Finset.mem_insert, Finset.mem_singleton] at hi1_in
        rcases hi1_in with h_eq2 | h_eq3
        · have hji1 : (i.val + 1) % cyc.length = j.val := (hCycNodup.getElem_inj_iff).mp h_eq2
          have hi_lt : i.val < cyc.length := i.isLt
          have hj_lt : j.val < cyc.length := j.isLt
          by_cases hj_wrap : j.val + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hj_wrap] at hij1
            by_cases hi_wrap : i.val + 1 < cyc.length
            · rw [Nat.mod_eq_of_lt hi_wrap] at hji1; omega
            · have hi_end : i.val + 1 = cyc.length := by omega
              rw [hi_end, Nat.mod_self] at hji1; omega
          · have hj_end : j.val + 1 = cyc.length := by omega
            rw [hj_end, Nat.mod_self] at hij1
            have hi_wrap : i.val + 1 < cyc.length := by omega
            rw [Nat.mod_eq_of_lt hi_wrap] at hji1; omega
        · have hii1 : (i.val + 1) % cyc.length = (j.val + 1) % cyc.length :=
            (hCycNodup.getElem_inj_iff).mp h_eq3
          have h_self : (i.val + 1) % cyc.length = i.val := hii1.trans hij1.symm
          have hi_lt : i.val < cyc.length := i.isLt
          by_cases hi_wrap : i.val + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hi_wrap] at h_self; omega
          · have hi_end : i.val + 1 = cyc.length := by omega
            rw [hi_end, Nat.mod_self] at h_self; omega
    have hEb_eq : E_b = Finset.univ.image eOf := by
      ext e
      simp only [E_b, Finset.mem_image, Finset.mem_univ, true_and]
      rw [hBdryEnum e]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    rw [hEb_eq, Finset.card_image_of_injective _ hInj_eOf, Finset.card_univ, Fintype.card_fin]

  have hDouble : 3 * P_std.length + cyc.length = 2 * E.card := by
    have hf_card3 : ∀ f ∈ P_std, f.card = 3 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      obtain ⟨h12, h23, h31⟩ := hDist τ hτ
      exact Finset.card_eq_three.mpr ⟨τ.1, τ.2.1, τ.2.2, h12, h31.symm, h23, rfl⟩
    let F : Finset (Finset (Fin N)) := P_std.toFinset
    have hF_card : F.card = P_std.length := List.toFinset_card_of_nodup hNodup
    let S : ℕ := ∑ f ∈ F, ∑ e ∈ E, if e ⊆ f then 1 else 0
    have hS_lhs : S = 3 * P_std.length := by
      have h_each : ∀ f ∈ F, (∑ e ∈ E, if e ⊆ f then 1 else 0) = 3 := by
        intro f hf
        have hf_mem : f ∈ P_std := List.mem_toFinset.mp hf
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        have h_filt : E.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hc2, _⟩, hsub⟩ => ⟨hsub, hc2⟩,
                 fun ⟨hsub, hc2⟩ => ⟨⟨hc2, f, hf_mem, hsub⟩, hsub⟩⟩
        rw [h_filt, Finset.card_powersetCard, hf_card3 f hf_mem]
        rfl
      calc S = ∑ f ∈ F, 3 := Finset.sum_congr rfl h_each
        _ = F.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * P_std.length := by rw [hF_card, Nat.mul_comm]
    have hS_swap : S = ∑ e ∈ E, ∑ f ∈ F, if e ⊆ f then 1 else 0 := Finset.sum_comm
    have h_mult_eq : ∀ e ∈ E,
        (∑ f ∈ F, if e ⊆ f then 1 else 0) + (if e ∈ E_b then 1 else 0) = 2 := by
      intro e he
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      have h_filt_eq : (P_std.filter (fun f => decide (e ⊆ f))).toFinset =
          F.filter (fun f => e ⊆ f) := by
        ext f
        simp [F]
      have h_nodup_f : (P_std.filter (fun f => decide (e ⊆ f))).Nodup := hNodup.filter _
      have h_card_len : (F.filter (fun f => e ⊆ f)).card =
          (P_std.filter (fun f => decide (e ⊆ f))).length := by
        rw [← h_filt_eq, List.toFinset_card_of_nodup h_nodup_f]
      rw [h_card_len]
      have h_eb_iff : e ∈ E_b ↔ (P_std.filter (fun f => decide (e ⊆ f))).length = 1 := by
        have he' : e ∈ surf2Edges N P_std := he
        simp [E_b, surf2BdryEdges, he']
      rcases hEdgeMult e he with h1 | h2
      · have heb : e ∈ E_b := h_eb_iff.mpr h1
        simp [heb, h1]
      · have hneb : e ∉ E_b := fun h => by rw [h_eb_iff] at h; omega
        simp [hneb, h2]
    have h_sum2 : (∑ e ∈ E, ((∑ f ∈ F, if e ⊆ f then 1 else 0) + (if e ∈ E_b then 1 else 0))) =
        2 * E.card := by
      calc (∑ e ∈ E, ((∑ f ∈ F, if e ⊆ f then 1 else 0) + (if e ∈ E_b then 1 else 0)))
          = ∑ _e ∈ E, 2 := Finset.sum_congr rfl h_mult_eq
        _ = E.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * E.card := Nat.mul_comm _ _
    rw [Finset.sum_add_distrib, ← hS_swap, hS_lhs] at h_sum2
    have h_eb_sum : (∑ e ∈ E, if e ∈ E_b then 1 else 0) = cyc.length := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      have h_sub : E_b ⊆ E := Finset.filter_subset _ _
      have h_feq : E.filter (fun e => e ∈ E_b) = E_b := by
        ext e
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => h_sub h
      rw [h_feq, hEb_card]
    omega

  
  
  
  let q : Fin N → ℝ × ℝ := fun u => Φ (Pi.single u 1)
  let Δ_std : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

  have hSingleSum : ∀ a : Fin N, (∑ i : Fin N, (Pi.single a (1 : ℝ) : Fin N → ℝ) i) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_apply, hba]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))

  have hSingleNonneg : ∀ a i : Fin N, (0 : ℝ) ≤ (Pi.single a (1 : ℝ) : Fin N → ℝ) i := by
    intro a i
    by_cases h : i = a <;> simp [Pi.single_apply, h]

  have hVertInCarr : ∀ u ∈ V, (Pi.single u (1 : ℝ) : Fin N → ℝ) ∈ surf2Carrier N P_std := by
    intro u hu
    obtain ⟨_, f, hf, huf⟩ := Finset.mem_filter.mp hu
    refine ⟨f, hf, hSingleNonneg u, hSingleSum u, fun i hi => ?_⟩
    have hne : i ≠ u := fun h => hi (h ▸ huf)
    simp [Pi.single_apply, hne]

  have hq_in_std : ∀ u ∈ V, q u ∈ Δ_std := by
    intro u hu
    change Φ (Pi.single u 1) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    rw [← hImg]
    exact Set.mem_image_of_mem Φ (hVertInCarr u hu)

  have hInj_q : Set.InjOn q ↑V := by
    intro u hu v hv hquv
    have hsingle_eq : (Pi.single u (1 : ℝ) : Fin N → ℝ) = Pi.single v (1 : ℝ) :=
      hInj (hVertInCarr u hu) (hVertInCarr v hv) hquv
    have h_ev : (Pi.single u (1 : ℝ) : Fin N → ℝ) u = (Pi.single v (1 : ℝ) : Fin N → ℝ) u :=
      congrFun hsingle_eq u
    by_contra hne
    simp [Pi.single_apply, hne] at h_ev

  have hAlpha : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (q u).1 + α * (q u).2 ≠ (q v).1 + α * (q v).2 := by
    classical
    let S_bad : Finset ℝ := (V ×ˢ V).image (fun uv =>
      -((q uv.2).1 - (q uv.1).1) / ((q uv.2).2 - (q uv.1).2))
    have hInf : (Set.Ioo (0 : ℝ) 1 \ (S_bad : Set ℝ)).Infinite :=
      (Set.Ioo_infinite zero_lt_one).sdiff S_bad.finite_toSet
    obtain ⟨α, ⟨hα0, hα1⟩, hα_not_bad⟩ := hInf.nonempty
    refine ⟨α, hα0, hα1, fun u hu v hv huv h_eq => ?_⟩
    have hq_ne : q u ≠ q v := fun h => huv (hInj_q hu hv h)
    by_cases hy : (q u).2 = (q v).2
    · have hx : (q u).1 = (q v).1 := by rw [hy] at h_eq; linarith
      exact hq_ne (Prod.ext hx hy)
    · have hdy : (q v).2 - (q u).2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have hα_eq : α = -((q v).1 - (q u).1) / ((q v).2 - (q u).2) := by
        rw [eq_div_iff hdy]
        linarith
      apply hα_not_bad
      change α ∈ S_bad
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, hα_eq.symm⟩

  obtain ⟨α, hα0, hα1, hα_sep⟩ := hAlpha
  let ℓ : ℝ × ℝ → ℝ := fun p => p.1 + α * p.2
  let rayPt : Fin N → ℝ → ℝ → ℝ × ℝ := fun u s e => ((q u).1 + s * α * e, (q u).2 - s * e)

  
  
  
  obtain ⟨u0, hu0_cyc, hu0_q_raw⟩ := hu0_ex
  obtain ⟨u1, hu1_cyc, hu1_q_raw⟩ := hu1_ex
  have hu0_q : q u0 = (0, 0) := hu0_q_raw
  have hu1_q : q u1 = (1, 0) := hu1_q_raw
  have hu0_C : u0 ∈ C := List.mem_toFinset.mpr hu0_cyc
  have hu1_C : u1 ∈ C := List.mem_toFinset.mpr hu1_cyc
  have hu0_V : u0 ∈ V := hC_sub hu0_C
  have hu1_V : u1 ∈ V := hC_sub hu1_C
  have hu01_ne : u0 ≠ u1 := by
    intro h_eq
    have hq01 : q u0 = q u1 := congrArg q h_eq
    rw [hu0_q, hu1_q] at hq01
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst hq01
    norm_num at h01

  have hEta : ∃ η : Fin N → ℝ, (∀ u : Fin N, 0 < η u) ∧
      ∀ (u : Fin N), u ∈ V → ∀ (e : ℝ), 0 < e → e ≤ η u →
        (u ∉ C → rayPt u 1 e ∈ Δ_std ∧ rayPt u (-1) e ∈ Δ_std) ∧
        ((u = u0 ∨ u = u1) → rayPt u 1 e ∉ Δ_std ∧ rayPt u (-1) e ∉ Δ_std) ∧
        (u ∈ C → u ≠ u0 → u ≠ u1 →
          (rayPt u 1 e ∈ Δ_std ∧ rayPt u (-1) e ∉ Δ_std) ∨
          (rayPt u 1 e ∉ Δ_std ∧ rayPt u (-1) e ∈ Δ_std)) := by
    let posHalf : ℝ → ℝ := fun r => @ite ℝ (0 < r) (Classical.propDecidable _) (r / 2) 1
    have hposHalf_pos : ∀ r : ℝ, 0 < posHalf r := by
      intro r; dsimp [posHalf]; split_ifs with hr <;> linarith
    have hposHalf_le : ∀ r : ℝ, 0 < r → posHalf r = r / 2 := by
      intro r hr; dsimp [posHalf]; rw [if_pos hr]
    let η : Fin N → ℝ := fun u =>
      min (posHalf (q u).1) (min (posHalf (q u).2) (posHalf (1 - (q u).1 - (q u).2)))
    refine ⟨η, fun u => lt_min (hposHalf_pos _) (lt_min (hposHalf_pos _) (hposHalf_pos _)), ?_⟩
    intro u hu e he0 he_eta
    obtain ⟨hx0, hy0, hxy1⟩ := hq_in_std u hu
    have he_m1 : e ≤ posHalf (q u).1 := le_trans he_eta (min_le_left _ _)
    have he_m2 : e ≤ posHalf (q u).2 := le_trans he_eta (le_trans (min_le_right _ _) (min_le_left _ _))
    have he_m3 : e ≤ posHalf (1 - (q u).1 - (q u).2) :=
      le_trans he_eta (le_trans (min_le_right _ _) (min_le_right _ _))
    have hC_iff_bdry : u ∈ C ↔ ((q u).1 = 0 ∨ (q u).2 = 0 ∨ (q u).1 + (q u).2 = 1) := by
      simpa only [C, List.mem_toFinset] using hCycIff u hu
    refine ⟨?_, ?_, ?_⟩
    · intro hu_not_C
      have h_not_b := mt hC_iff_bdry.mpr hu_not_C
      push_neg at h_not_b
      obtain ⟨hx_ne, hy_ne, hxy_ne⟩ := h_not_b
      have hx_pos : 0 < (q u).1 := lt_of_le_of_ne hx0 hx_ne.symm
      have hy_pos : 0 < (q u).2 := lt_of_le_of_ne hy0 hy_ne.symm
      have hxy_pos : 0 < 1 - (q u).1 - (q u).2 := by
        have : (q u).1 + (q u).2 < 1 := lt_of_le_of_ne hxy1 hxy_ne
        linarith
      rw [hposHalf_le _ hx_pos] at he_m1
      rw [hposHalf_le _ hy_pos] at he_m2
      rw [hposHalf_le _ hxy_pos] at he_m3
      exact ⟨⟨by dsimp [rayPt]; nlinarith, by dsimp [rayPt]; linarith, by dsimp [rayPt]; nlinarith⟩,
             ⟨by dsimp [rayPt]; nlinarith, by dsimp [rayPt]; linarith, by dsimp [rayPt]; nlinarith⟩⟩
    · rintro (rfl | rfl)
      · constructor
        · intro hmem; have h2 := hmem.2.1; dsimp [rayPt] at h2; rw [hu0_q] at h2; dsimp at h2; linarith
        · intro hmem; have h1 := hmem.1; dsimp [rayPt] at h1; rw [hu0_q] at h1; dsimp at h1; nlinarith
      · constructor
        · intro hmem; have h2 := hmem.2.1; dsimp [rayPt] at h2; rw [hu1_q] at h2; dsimp at h2; linarith
        · intro hmem; have h3 := hmem.2.2; dsimp [rayPt] at h3; rw [hu1_q] at h3; dsimp at h3; nlinarith
    · intro hu_C hu_ne0 hu_ne1
      have hqu_ne0 : q u ≠ (0, 0) := fun h => hu_ne0 (hInj_q hu hu0_V (h.trans hu0_q.symm))
      have hqu_ne1 : q u ≠ (1, 0) := fun h => hu_ne1 (hInj_q hu hu1_V (h.trans hu1_q.symm))
      have h_bdry := hC_iff_bdry.mp hu_C
      by_cases hy_zero : (q u).2 = 0
      · right
        have hx_ne0 : (q u).1 ≠ 0 := fun hx => hqu_ne0 (Prod.ext hx hy_zero)
        have hx_ne1 : (q u).1 ≠ 1 := fun hx => hqu_ne1 (Prod.ext hx hy_zero)
        have hx_pos : 0 < (q u).1 := lt_of_le_of_ne hx0 hx_ne0.symm
        have h1x_pos : 0 < 1 - (q u).1 - (q u).2 := by
          have : (q u).1 < 1 := lt_of_le_of_ne (by linarith) hx_ne1
          linarith
        rw [hposHalf_le _ hx_pos] at he_m1
        rw [hposHalf_le _ h1x_pos] at he_m3
        refine ⟨fun hmem => ?_, ⟨by dsimp [rayPt]; nlinarith, by dsimp [rayPt]; linarith, by dsimp [rayPt]; nlinarith⟩⟩
        have h2 := hmem.2.1; dsimp [rayPt] at h2; linarith
      · left
        have hy_pos : 0 < (q u).2 := lt_of_le_of_ne hy0 (Ne.symm hy_zero)
        rw [hposHalf_le _ hy_pos] at he_m2
        refine ⟨⟨by dsimp [rayPt]; nlinarith, by dsimp [rayPt]; linarith, by dsimp [rayPt]; nlinarith⟩, fun hmem => ?_⟩
        rcases h_bdry with hx_zero | hy_z | hxy_one
        · have h1 := hmem.1; dsimp [rayPt] at h1; nlinarith
        · exact hy_zero hy_z
        · have h3 := hmem.2.2; dsimp [rayPt] at h3; nlinarith

  obtain ⟨η, hη_pos, hη_spec⟩ := hEta

  
  
  
  let D : CombTri N → ℝ := fun σ => det2D (q σ.2.1 - q σ.1) (q σ.2.2 - q σ.1)
  let lam1 : CombTri N → ℝ × ℝ → ℝ := fun σ p => det2D (p - q σ.1) (q σ.2.2 - q σ.1) / D σ
  let lam2 : CombTri N → ℝ × ℝ → ℝ := fun σ p => det2D (q σ.2.1 - q σ.1) (p - q σ.1) / D σ
  let lam0 : CombTri N → ℝ × ℝ → ℝ := fun σ p => 1 - lam1 σ p - lam2 σ p
  let baryVec : CombTri N → ℝ → ℝ → ℝ → (Fin N → ℝ) := fun σ c0 c1 c2 =>
    c0 • Pi.single σ.1 (1 : ℝ) + c1 • Pi.single σ.2.1 (1 : ℝ) + c2 • Pi.single σ.2.2 (1 : ℝ)

  have hBaryEval : ∀ (σ : CombTri N),
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) →
      ∀ c0 c1 c2 : ℝ,
        baryVec σ c0 c1 c2 σ.1 = c0 ∧
        baryVec σ c0 c1 c2 σ.2.1 = c1 ∧
        baryVec σ c0 c1 c2 σ.2.2 = c2 ∧
        Φ (baryVec σ c0 c1 c2) = c0 • q σ.1 + c1 • q σ.2.1 + c2 • q σ.2.2 := by
    intro σ ⟨h12, h23, h31⟩ c0 c1 c2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [baryVec, Pi.single_apply, h12, h31.symm]
    · simp [baryVec, Pi.single_apply, h12.symm, h23]
    · simp [baryVec, Pi.single_apply, h31, h23.symm]
    · dsimp [baryVec, q]
      rw [map_add, map_add, map_smul, map_smul, map_smul]

  have hBaryMem : ∀ (σ : CombTri N) (c0 c1 c2 : ℝ),
      0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → c0 + c1 + c2 = 1 →
      baryVec σ c0 c1 c2 ∈ simplexCarrier N (dTriFinset σ) := by
    intro σ c0 c1 c2 hc0 hc1 hc2 hsum
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · dsimp [baryVec]
      exact add_nonneg
        (add_nonneg (mul_nonneg hc0 (hSingleNonneg σ.1 i)) (mul_nonneg hc1 (hSingleNonneg σ.2.1 i)))
        (mul_nonneg hc2 (hSingleNonneg σ.2.2 i))
    · dsimp [baryVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum, mul_one]
      exact hsum
    · have hn1 : i ≠ σ.1 := fun h => hi (by simp [dTriFinset, h])
      have hn2 : i ≠ σ.2.1 := fun h => hi (by simp [dTriFinset, h])
      have hn3 : i ≠ σ.2.2 := fun h => hi (by simp [dTriFinset, h])
      simp [baryVec, Pi.single_apply, hn1, hn2, hn3]

  have hCramer : ∀ (σ : CombTri N),
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) →
      0 < D σ →
      ∀ p : ℝ × ℝ,
        (lam0 σ p • q σ.1 + lam1 σ p • q σ.2.1 + lam2 σ p • q σ.2.2 = p) ∧
        (p ∈ Φ '' simplexCarrier N (dTriFinset σ) ↔
          0 ≤ lam0 σ p ∧ 0 ≤ lam1 σ p ∧ 0 ≤ lam2 σ p) := by
    intro σ hσ_dist hD p
    obtain ⟨h12, h23, h31⟩ := id hσ_dist
    have hD_ne : D σ ≠ 0 := ne_of_gt hD
    have h_rec : lam0 σ p • q σ.1 + lam1 σ p • q σ.2.1 + lam2 σ p • q σ.2.2 = p := by
      ext <;>
      (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
         lam0, lam1, lam2];
       field_simp [hD_ne];
       dsimp [D, det2D];
       ring)
    refine ⟨h_rec, ⟨?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      have hw_sum : w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
        have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin N, w i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        have hn1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N)) := by simp [h12, h31.symm]
        have hins : ∑ i ∈ dTriFinset σ, w i = w σ.1 + (w σ.2.1 + w σ.2.2) := by
          dsimp [dTriFinset]
          rw [Finset.sum_insert hn1, Finset.sum_pair h23]
        linarith [hw.2.1, hsub, hins]
      have hw_eq : w = baryVec σ (w σ.1) (w σ.2.1) (w σ.2.2) := by
        ext i
        by_cases hi1 : i = σ.1
        · subst hi1; exact ((hBaryEval σ hσ_dist _ _ _).1).symm
        · by_cases hi2 : i = σ.2.1
          · subst hi2; exact ((hBaryEval σ hσ_dist _ _ _).2.1).symm
          · by_cases hi3 : i = σ.2.2
            · subst hi3; exact ((hBaryEval σ hσ_dist _ _ _).2.2.1).symm
            · have hnot : i ∉ dTriFinset σ := by simp [dTriFinset, hi1, hi2, hi3]
              rw [hw.2.2 i hnot]
              simp [baryVec, Pi.single_apply, hi1, hi2, hi3]
      have hΦw : Φ w = w σ.1 • q σ.1 + w σ.2.1 • q σ.2.1 + w σ.2.2 • q σ.2.2 := by
        conv_lhs => rw [hw_eq]
        exact (hBaryEval σ hσ_dist _ _ _).2.2.2
      have hp1 : (Φ w).1 = w σ.1 * (q σ.1).1 + w σ.2.1 * (q σ.2.1).1 + w σ.2.2 * (q σ.2.2).1 := by
        simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hΦw
      have hp2 : (Φ w).2 = w σ.1 * (q σ.1).2 + w σ.2.1 * (q σ.2.1).2 + w σ.2.2 * (q σ.2.2).2 := by
        simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hΦw
      have h_c1 : lam1 σ (Φ w) = w σ.2.1 := by
        dsimp [lam1]
        rw [div_eq_iff hD_ne]
        dsimp [D, det2D]
        rw [hp1, hp2, show w σ.1 = 1 - w σ.2.1 - w σ.2.2 by linarith]
        ring
      have h_c2 : lam2 σ (Φ w) = w σ.2.2 := by
        dsimp [lam2]
        rw [div_eq_iff hD_ne]
        dsimp [D, det2D]
        rw [hp1, hp2, show w σ.1 = 1 - w σ.2.1 - w σ.2.2 by linarith]
        ring
      have h_c0 : lam0 σ (Φ w) = w σ.1 := by
        dsimp [lam0]; rw [h_c1, h_c2]; linarith
      rw [h_c0, h_c1, h_c2]
      exact ⟨hw.1 σ.1, hw.1 σ.2.1, hw.1 σ.2.2⟩
    · rintro ⟨hl0, hl1, hl2⟩
      refine ⟨baryVec σ (lam0 σ p) (lam1 σ p) (lam2 σ p),
        hBaryMem σ _ _ _ hl0 hl1 hl2 (by dsimp [lam0]; ring), ?_⟩
      rw [(hBaryEval σ hσ_dist _ _ _).2.2.2, h_rec]

  have hStrictUniq : ∀ (σ : CombTri N) (p : ℝ × ℝ),
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) →
      0 < D σ →
      dTriFinset σ ∈ P_std →
      0 < lam0 σ p → 0 < lam1 σ p → 0 < lam2 σ p →
      ∀ τ' ∈ P, p ∈ Φ '' simplexCarrier N (dTriFinset τ') →
        dTriFinset σ = dTriFinset τ' := by
    intro σ p hσ_dist hD hf_mem hl0 hl1 hl2 τ' hτ' hp_in'
    let w := baryVec σ (lam0 σ p) (lam1 σ p) (lam2 σ p)
    have hw_simp : w ∈ simplexCarrier N (dTriFinset σ) :=
      hBaryMem σ _ _ _ (le_of_lt hl0) (le_of_lt hl1) (le_of_lt hl2) (by dsimp [lam0]; ring)
    have hw_Φ : Φ w = p := by
      rw [(hBaryEval σ hσ_dist _ _ _).2.2.2, (hCramer σ hσ_dist hD p).1]
    rcases hp_in' with ⟨w', hw'_simp, hw'_Φ⟩
    have hw_carr : w ∈ surf2Carrier N P_std := ⟨dTriFinset σ, hf_mem, hw_simp⟩
    have hw'_carr : w' ∈ surf2Carrier N P_std :=
      ⟨dTriFinset τ', List.mem_map_of_mem hτ', hw'_simp⟩
    have hww' : w = w' := hInj hw_carr hw'_carr (hw_Φ.trans hw'_Φ.symm)
    obtain ⟨hw1, hw2, hw3, _⟩ := hBaryEval σ hσ_dist (lam0 σ p) (lam1 σ p) (lam2 σ p)
    have hsub : dTriFinset σ ⊆ dTriFinset τ' := by
      intro x hx
      by_contra hx_not
      have hw'x : w' x = 0 := hw'_simp.2.2 x hx_not
      rw [← hww'] at hw'x
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
    have hc_σ : (dTriFinset σ).card = 3 :=
      Finset.card_eq_three.mpr ⟨σ.1, σ.2.1, σ.2.2, hσ_dist.1, hσ_dist.2.2.symm, hσ_dist.2.1, rfl⟩
    obtain ⟨ht12, ht23, ht31⟩ := hDist τ' hτ'
    have hc_τ' : (dTriFinset τ').card = 3 :=
      Finset.card_eq_three.mpr ⟨τ'.1, τ'.2.1, τ'.2.2, ht12, ht31.symm, ht23, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

  let cycShift : CombTri N → Fin N → CombTri N := fun τ u =>
    if u = τ.1 then τ
    else if u = τ.2.1 then (τ.2.1, τ.2.2, τ.1)
    else (τ.2.2, τ.1, τ.2.1)

  have hCycShiftProps : ∀ τ ∈ P, ∀ u ∈ dTriFinset τ,
      let σ := cycShift τ u
      σ.1 = u ∧
      dTriFinset σ = dTriFinset τ ∧
      (σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1) ∧
      D σ = D τ := by
    intro τ hτ u hu
    obtain ⟨h12, h23, h31⟩ := hDist τ hτ
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · dsimp [cycShift]
      rw [if_pos rfl]
      exact ⟨rfl, rfl, ⟨h12, h23, h31⟩, rfl⟩
    · have h_br : cycShift τ τ.2.1 = (τ.2.1, τ.2.2, τ.1) := by
        dsimp [cycShift]; rw [if_neg h12.symm, if_pos rfl]
      rw [h_br]
      refine ⟨rfl, ?_, ⟨h23, h31, h12⟩, ?_⟩
      · ext x; simp [dTriFinset]; tauto
      · dsimp [D, det2D]; ring
    · have h_br : cycShift τ τ.2.2 = (τ.2.2, τ.1, τ.2.1) := by
        dsimp [cycShift]; rw [if_neg h31, if_neg h23.symm]
      rw [h_br]
      refine ⟨rfl, ?_, ⟨h31, h12, h23⟩, ?_⟩
      · ext x; simp [dTriFinset]; tauto
      · dsimp [D, det2D]; ring

  let isPosMid : CombTri N → Fin N → Prop := fun τ u =>
    u ∈ dTriFinset τ ∧ ℓ (q (cycShift τ u).2.1) < ℓ (q u) ∧ ℓ (q u) < ℓ (q (cycShift τ u).2.2)
  let isNegMid : CombTri N → Fin N → Prop := fun τ u =>
    u ∈ dTriFinset τ ∧ ℓ (q (cycShift τ u).2.2) < ℓ (q u) ∧ ℓ (q u) < ℓ (q (cycShift τ u).2.1)

  have hDelta : ∃ δ : Fin N → ℝ, (∀ u : Fin N, 0 < δ u) ∧
      ∀ u ∈ V, ∀ e : ℝ, 0 < e → e ≤ δ u →
        (∀ τ ∈ P, u ∉ dTriFinset τ →
          rayPt u 1 e ∉ Φ '' simplexCarrier N (dTriFinset τ) ∧
          rayPt u (-1) e ∉ Φ '' simplexCarrier N (dTriFinset τ)) ∧
        (∀ τ ∈ P,
          (rayPt u 1 e ∈ Φ '' simplexCarrier N (dTriFinset τ) ↔ isPosMid τ u) ∧
          (isPosMid τ u →
            0 < lam0 (cycShift τ u) (rayPt u 1 e) ∧
            0 < lam1 (cycShift τ u) (rayPt u 1 e) ∧
            0 < lam2 (cycShift τ u) (rayPt u 1 e))) ∧
        (∀ τ ∈ P,
          (rayPt u (-1) e ∈ Φ '' simplexCarrier N (dTriFinset τ) ↔ isNegMid τ u) ∧
          (isNegMid τ u →
            0 < lam0 (cycShift τ u) (rayPt u (-1) e) ∧
            0 < lam1 (cycShift τ u) (rayPt u (-1) e) ∧
            0 < lam2 (cycShift τ u) (rayPt u (-1) e))) := by
    let negMargin : ℝ → ℝ → ℝ := fun lam μ =>
      @ite ℝ (lam < 0) (Classical.propDecidable _) ((-lam) / (2 * (|μ| + 1))) 1
    have hNegMargin_pos : ∀ lam μ : ℝ, 0 < negMargin lam μ := by
      intro lam μ
      dsimp [negMargin]
      split_ifs with hlt
      · exact div_pos (neg_pos.mpr hlt) (by linarith [abs_nonneg μ])
      · exact zero_lt_one
    have hNegMargin_keep : ∀ lam μ s e : ℝ,
        lam < 0 → (s = 1 ∨ s = -1) → 0 < e → e ≤ negMargin lam μ →
        lam + s * e * μ < 0 := by
      intro lam μ s e hlt hs he0 he_le
      dsimp [negMargin] at he_le
      rw [if_pos hlt] at he_le
      have hB_pos : 0 < 2 * (|μ| + 1) := by linarith [abs_nonneg μ]
      have h_mul : e * (2 * (|μ| + 1)) ≤ -lam := (le_div_iff₀ hB_pos).mp he_le
      have he_abs : 0 ≤ e * |μ| := mul_nonneg (le_of_lt he0) (abs_nonneg μ)
      have hs_le : s * e * μ ≤ e * |μ| := by
        rcases hs with rfl | rfl
        · simpa [one_mul] using mul_le_mul_of_nonneg_left (le_abs_self μ) (le_of_lt he0)
        · have : e * (-μ) ≤ e * |μ| := mul_le_mul_of_nonneg_left (neg_le_abs μ) (le_of_lt he0)
          linarith
      linarith
    let stepBound : CombTri N → Fin N → ℝ := fun τ u =>
      if u ∈ dTriFinset τ then
        let σ := cycShift τ u
        @ite ℝ (0 < D τ) (Classical.propDecidable _)
          (D τ / (2 * (|ℓ (q σ.2.2) - ℓ (q σ.2.1)| + 1))) 1
      else
        let μ1 := det2D (α, -1) (q τ.2.2 - q τ.1) / D τ
        let μ2 := det2D (q τ.2.1 - q τ.1) (α, -1) / D τ
        let μ0 := -μ1 - μ2
        min (negMargin (lam0 τ (q u)) μ0)
          (min (negMargin (lam1 τ (q u)) μ1) (negMargin (lam2 τ (q u)) μ2))
    have hStepBound_pos : ∀ τ u, 0 < stepBound τ u := by
      intro τ u
      dsimp [stepBound]
      split_ifs with hu_in hD_pos
      · exact div_pos hD_pos (by linarith [abs_nonneg (ℓ (q (cycShift τ u).2.2) - ℓ (q (cycShift τ u).2.1))])
      · exact zero_lt_one
      · exact lt_min (hNegMargin_pos _ _) (lt_min (hNegMargin_pos _ _) (hNegMargin_pos _ _))
    let δ : Fin N → ℝ := fun u => P.foldr (fun τ acc => min (stepBound τ u) acc) 1
    have hFold_pos : ∀ (u : Fin N) (L : List (CombTri N)),
        0 < L.foldr (fun τ acc => min (stepBound τ u) acc) 1 := by
      intro u L
      induction L with
      | nil => exact zero_lt_one
      | cons τ rest ih => exact lt_min (hStepBound_pos τ u) ih
    have hδ_pos : ∀ u : Fin N, 0 < δ u := fun u => hFold_pos u P
    have hFold_le : ∀ (u : Fin N) (L : List (CombTri N)), ∀ τ ∈ L,
        L.foldr (fun τ acc => min (stepBound τ u) acc) 1 ≤ stepBound τ u := by
      intro u L
      induction L with
      | nil => intro τ hτ; cases hτ
      | cons τ₀ rest ih =>
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hrest
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih τ hrest)
    have hδ_le : ∀ (u : Fin N), ∀ τ ∈ P, δ u ≤ stepBound τ u := fun u => hFold_le u P
    refine ⟨δ, hδ_pos, ?_⟩
    intro u hu e he0 he_δ
    have hNonInc : ∀ τ ∈ P, u ∉ dTriFinset τ → ∀ s : ℝ, (s = 1 ∨ s = -1) →
        rayPt u s e ∉ Φ '' simplexCarrier N (dTriFinset τ) := by
      intro τ hτ hu_not s hs
      have hD_pos : 0 < D τ := hDet τ hτ
      have hD_ne : D τ ≠ 0 := ne_of_gt hD_pos
      have hqu_not : q u ∉ Φ '' simplexCarrier N (dTriFinset τ) := by
        rintro ⟨w', hw'_simp, hw'_eq⟩
        have hw'_carr : w' ∈ surf2Carrier N P_std :=
          ⟨dTriFinset τ, List.mem_map_of_mem hτ, hw'_simp⟩
        have h_eq_w : Pi.single u (1 : ℝ) = w' :=
          hInj (hVertInCarr u hu) hw'_carr hw'_eq.symm
        have h_ev : (Pi.single u (1 : ℝ) : Fin N → ℝ) u = w' u := congrFun h_eq_w u
        rw [hw'_simp.2.2 u hu_not] at h_ev
        simp at h_ev
      have h_not_all_nn : ¬ (0 ≤ lam0 τ (q u) ∧ 0 ≤ lam1 τ (q u) ∧ 0 ≤ lam2 τ (q u)) :=
        mt (hCramer τ (hDist τ hτ) hD_pos (q u)).2.mpr hqu_not
      let μ1 := det2D (α, -1) (q τ.2.2 - q τ.1) / D τ
      let μ2 := det2D (q τ.2.1 - q τ.1) (α, -1) / D τ
      let μ0 := -μ1 - μ2
      have he_sb : e ≤ min (negMargin (lam0 τ (q u)) μ0)
          (min (negMargin (lam1 τ (q u)) μ1) (negMargin (lam2 τ (q u)) μ2)) := by
        have h1 := le_trans he_δ (hδ_le u τ hτ)
        dsimp [stepBound] at h1
        rw [if_neg hu_not] at h1
        exact h1
      have hl1_lin : lam1 τ (rayPt u s e) = lam1 τ (q u) + s * e * μ1 := by
        dsimp [lam1, rayPt, μ1, det2D]; field_simp [hD_ne]; ring
      have hl2_lin : lam2 τ (rayPt u s e) = lam2 τ (q u) + s * e * μ2 := by
        dsimp [lam2, rayPt, μ2, det2D]; field_simp [hD_ne]; ring
      have hl0_lin : lam0 τ (rayPt u s e) = lam0 τ (q u) + s * e * μ0 := by
        dsimp [lam0, μ0]; rw [hl1_lin, hl2_lin]; ring
      intro hmem_ray
      obtain ⟨hr0, hr1, hr2⟩ := (hCramer τ (hDist τ hτ) hD_pos (rayPt u s e)).2.mp hmem_ray
      by_cases hc0 : lam0 τ (q u) < 0
      · have hneg := hNegMargin_keep _ μ0 s e hc0 hs he0 (le_trans he_sb (min_le_left _ _))
        linarith
      · by_cases hc1 : lam1 τ (q u) < 0
        · have hneg := hNegMargin_keep _ μ1 s e hc1 hs he0
            (le_trans he_sb (le_trans (min_le_right _ _) (min_le_left _ _)))
          linarith
        · have hc2 : lam2 τ (q u) < 0 := by
            by_contra hc2_nn
            exact h_not_all_nn ⟨by linarith, by linarith, by linarith⟩
          have hneg := hNegMargin_keep _ μ2 s e hc2 hs he0
            (le_trans he_sb (le_trans (min_le_right _ _) (min_le_right _ _)))
          linarith
    have hIncCommon : ∀ τ ∈ P, u ∈ dTriFinset τ → ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let σ := cycShift τ u
        0 < lam0 σ (rayPt u s e) ∧
        lam1 σ (rayPt u s e) = s * e * (ℓ (q σ.2.2) - ℓ (q u)) / D τ ∧
        lam2 σ (rayPt u s e) = s * e * (ℓ (q u) - ℓ (q σ.2.1)) / D τ := by
      intro τ hτ hu_in s hs
      obtain ⟨hσ1, hσ_set, hσ_dist, hD_eq⟩ := hCycShiftProps τ hτ u hu_in
      let σ := cycShift τ u
      have hD_pos : 0 < D τ := hDet τ hτ
      have hD_ne : D τ ≠ 0 := ne_of_gt hD_pos
      have hl1 : lam1 σ (rayPt u s e) = s * e * (ℓ (q σ.2.2) - ℓ (q u)) / D τ := by
        dsimp [lam1]; rw [hD_eq, hσ1]; dsimp [rayPt, ℓ, det2D]; ring
      have hl2 : lam2 σ (rayPt u s e) = s * e * (ℓ (q u) - ℓ (q σ.2.1)) / D τ := by
        dsimp [lam2]; rw [hD_eq, hσ1]; dsimp [rayPt, ℓ, det2D]; ring
      have hl0_eq : lam0 σ (rayPt u s e) =
          (D τ - s * e * (ℓ (q σ.2.2) - ℓ (q σ.2.1))) / D τ := by
        dsimp [lam0]; rw [hl1, hl2]; field_simp [hD_ne]; ring
      have he_sb : e ≤ D τ / (2 * (|ℓ (q σ.2.2) - ℓ (q σ.2.1)| + 1)) := by
        have h1 := le_trans he_δ (hδ_le u τ hτ)
        dsimp [stepBound] at h1
        rw [if_pos hu_in, if_pos hD_pos] at h1
        exact h1
      let Δℓ := ℓ (q σ.2.2) - ℓ (q σ.2.1)
      have hB_pos : 0 < 2 * (|Δℓ| + 1) := by linarith [abs_nonneg Δℓ]
      have h_mul : e * (2 * (|Δℓ| + 1)) ≤ D τ := (le_div_iff₀ hB_pos).mp he_sb
      have h_mul_exp : e * (2 * (|Δℓ| + 1)) = 2 * (e * |Δℓ|) + 2 * e := by ring
      have he_abs : 0 ≤ e * |Δℓ| := mul_nonneg (le_of_lt he0) (abs_nonneg Δℓ)
      have hs_le : s * e * Δℓ ≤ e * |Δℓ| := by
        rcases hs with rfl | rfl
        · have : e * Δℓ ≤ e * |Δℓ| := mul_le_mul_of_nonneg_left (le_abs_self Δℓ) (le_of_lt he0)
          linarith
        · have : e * (-Δℓ) ≤ e * |Δℓ| := mul_le_mul_of_nonneg_left (neg_le_abs Δℓ) (le_of_lt he0)
          linarith
      have h_num_pos : 0 < D τ - s * e * Δℓ := by linarith
      exact ⟨hl0_eq ▸ div_pos h_num_pos hD_pos, hl1, hl2⟩
    refine ⟨fun τ hτ hu_not => ⟨hNonInc τ hτ hu_not 1 (Or.inl rfl),
                                hNonInc τ hτ hu_not (-1) (Or.inr rfl)⟩, ?_, ?_⟩
    · intro τ hτ
      by_cases hu_in : u ∈ dTriFinset τ
      · obtain ⟨hσ1, hσ_set, hσ_dist, hD_eq⟩ := hCycShiftProps τ hτ u hu_in
        let σ := cycShift τ u
        have hD_pos : 0 < D τ := hDet τ hτ
        have hDσ_pos : 0 < D σ := hD_eq.symm ▸ hD_pos
        obtain ⟨hl0_pos, hl1_eq, hl2_eq⟩ := hIncCommon τ hτ hu_in 1 (Or.inl rfl)
        have hσ21_V : σ.2.1 ∈ V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dTriFinset τ, List.mem_map_of_mem hτ, ?_⟩
          rw [← hσ_set]; simp [σ, dTriFinset]
        have hσ22_V : σ.2.2 ∈ V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dTriFinset τ, List.mem_map_of_mem hτ, ?_⟩
          rw [← hσ_set]; simp [σ, dTriFinset]
        have hℓ_ne1 : ℓ (q u) ≠ ℓ (q σ.2.1) := hα_sep u hu σ.2.1 hσ21_V (hσ1 ▸ hσ_dist.1)
        have hℓ_ne2 : ℓ (q u) ≠ ℓ (q σ.2.2) := hα_sep u hu σ.2.2 hσ22_V (hσ1 ▸ hσ_dist.2.2.symm)
        have h_pos_imp : isPosMid τ u →
            0 < lam0 σ (rayPt u 1 e) ∧ 0 < lam1 σ (rayPt u 1 e) ∧ 0 < lam2 σ (rayPt u 1 e) := by
          rintro ⟨_, hlt1, hlt2⟩
          refine ⟨hl0_pos, ?_, ?_⟩
          · rw [hl1_eq]; exact div_pos (by nlinarith) hD_pos
          · rw [hl2_eq]; exact div_pos (by nlinarith) hD_pos
        refine ⟨⟨?_, ?_⟩, h_pos_imp⟩
        · intro hmem
          rw [← hσ_set, (hCramer σ hσ_dist hDσ_pos _).2] at hmem
          obtain ⟨_, hl1_nn, hl2_nn⟩ := hmem
          have hm1 : 0 ≤ (1 * e * (ℓ (q σ.2.2) - ℓ (q u)) / D τ) * D τ :=
            mul_nonneg (hl1_eq ▸ hl1_nn) (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hm1
          have hm2 : 0 ≤ (1 * e * (ℓ (q u) - ℓ (q σ.2.1)) / D τ) * D τ :=
            mul_nonneg (hl2_eq ▸ hl2_nn) (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hm2
          have hle2 : ℓ (q u) ≤ ℓ (q σ.2.2) := by nlinarith
          have hle1 : ℓ (q σ.2.1) ≤ ℓ (q u) := by nlinarith
          exact ⟨hu_in, lt_of_le_of_ne hle1 hℓ_ne1.symm, lt_of_le_of_ne hle2 hℓ_ne2⟩
        · intro hmid
          obtain ⟨hl0, hl1, hl2⟩ := h_pos_imp hmid
          rw [← hσ_set, (hCramer σ hσ_dist hDσ_pos _).2]
          exact ⟨le_of_lt hl0, le_of_lt hl1, le_of_lt hl2⟩
      · refine ⟨⟨fun hmem => False.elim (hNonInc τ hτ hu_in 1 (Or.inl rfl) hmem),
                  fun hmid => False.elim (hu_in hmid.1)⟩,
                fun hmid => False.elim (hu_in hmid.1)⟩
    · intro τ hτ
      by_cases hu_in : u ∈ dTriFinset τ
      · obtain ⟨hσ1, hσ_set, hσ_dist, hD_eq⟩ := hCycShiftProps τ hτ u hu_in
        let σ := cycShift τ u
        have hD_pos : 0 < D τ := hDet τ hτ
        have hDσ_pos : 0 < D σ := hD_eq.symm ▸ hD_pos
        obtain ⟨hl0_pos, hl1_eq, hl2_eq⟩ := hIncCommon τ hτ hu_in (-1) (Or.inr rfl)
        have hσ21_V : σ.2.1 ∈ V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dTriFinset τ, List.mem_map_of_mem hτ, ?_⟩
          rw [← hσ_set]; simp [σ, dTriFinset]
        have hσ22_V : σ.2.2 ∈ V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dTriFinset τ, List.mem_map_of_mem hτ, ?_⟩
          rw [← hσ_set]; simp [σ, dTriFinset]
        have hℓ_ne1 : ℓ (q u) ≠ ℓ (q σ.2.1) := hα_sep u hu σ.2.1 hσ21_V (hσ1 ▸ hσ_dist.1)
        have hℓ_ne2 : ℓ (q u) ≠ ℓ (q σ.2.2) := hα_sep u hu σ.2.2 hσ22_V (hσ1 ▸ hσ_dist.2.2.symm)
        have h_neg_imp : isNegMid τ u →
            0 < lam0 σ (rayPt u (-1) e) ∧ 0 < lam1 σ (rayPt u (-1) e) ∧ 0 < lam2 σ (rayPt u (-1) e) := by
          rintro ⟨_, hlt1, hlt2⟩
          refine ⟨hl0_pos, ?_, ?_⟩
          · rw [hl1_eq]; exact div_pos (by nlinarith) hD_pos
          · rw [hl2_eq]; exact div_pos (by nlinarith) hD_pos
        refine ⟨⟨?_, ?_⟩, h_neg_imp⟩
        · intro hmem
          rw [← hσ_set, (hCramer σ hσ_dist hDσ_pos _).2] at hmem
          obtain ⟨_, hl1_nn, hl2_nn⟩ := hmem
          have hm1 : 0 ≤ ((-1) * e * (ℓ (q σ.2.2) - ℓ (q u)) / D τ) * D τ :=
            mul_nonneg (hl1_eq ▸ hl1_nn) (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hm1
          have hm2 : 0 ≤ ((-1) * e * (ℓ (q u) - ℓ (q σ.2.1)) / D τ) * D τ :=
            mul_nonneg (hl2_eq ▸ hl2_nn) (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hm2
          have hle2 : ℓ (q σ.2.2) ≤ ℓ (q u) := by nlinarith
          have hle1 : ℓ (q u) ≤ ℓ (q σ.2.1) := by nlinarith
          exact ⟨hu_in, lt_of_le_of_ne hle2 hℓ_ne2.symm, lt_of_le_of_ne hle1 hℓ_ne1⟩
        · intro hmid
          obtain ⟨hl0, hl1, hl2⟩ := h_neg_imp hmid
          rw [← hσ_set, (hCramer σ hσ_dist hDσ_pos _).2]
          exact ⟨le_of_lt hl0, le_of_lt hl1, le_of_lt hl2⟩
      · refine ⟨⟨fun hmem => False.elim (hNonInc τ hτ hu_in (-1) (Or.inr rfl) hmem),
                  fun hmid => False.elim (hu_in hmid.1)⟩,
                fun hmid => False.elim (hu_in hmid.1)⟩

  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hDelta

  
  
  
  let ε : Fin N → ℝ := fun u => min (δ u) (η u)
  have hε_pos : ∀ u : Fin N, 0 < ε u := fun u => lt_min (hδ_pos u) (hη_pos u)
  have hε_δ : ∀ u : Fin N, ε u ≤ δ u := fun u => min_le_left _ _
  have hε_η : ∀ u : Fin N, ε u ≤ η u := fun u => min_le_right _ _

  have hP_nodup : P.Nodup := List.Nodup.of_map dTriFinset hNodup
  let T : Finset (CombTri N) := P.toFinset
  have hT_card : T.card = P_std.length := by
    rw [List.toFinset_card_of_nodup hP_nodup]
    exact (List.length_map _).symm

  have hCarrUnion : ∀ p : ℝ × ℝ, p ∈ Δ_std ↔ ∃ τ ∈ P, p ∈ Φ '' simplexCarrier N (dTriFinset τ) := by
    intro p
    dsimp only [Δ_std]
    rw [← hImg]
    constructor
    · rintro ⟨w, ⟨f, hf, hw⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      exact ⟨τ, hτ, w, hw, rfl⟩
    · rintro ⟨τ, hτ, w, hw, rfl⟩
      exact ⟨w, ⟨dTriFinset τ, List.mem_map_of_mem hτ, hw⟩, rfl⟩

  let mPos : Fin N → ℕ := fun u =>
    @ite ℕ (rayPt u 1 (ε u) ∈ Δ_std) (Classical.propDecidable _) 1 0
  let mNeg : Fin N → ℕ := fun u =>
    @ite ℕ (rayPt u (-1) (ε u) ∈ Δ_std) (Classical.propDecidable _) 1 0
  let m : Fin N → ℕ := fun u => mPos u + mNeg u

  have hmPos_eq : ∀ u ∈ V,
      mPos u = ∑ τ ∈ T, @ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0 := by
    intro u hu
    obtain ⟨_, hPos_iff, _⟩ := hδ_spec u hu (ε u) (hε_pos u) (hε_δ u)
    dsimp [mPos]
    split_ifs with h_in
    · obtain ⟨τ₀, hτ₀, hmem₀⟩ := (hCarrUnion _).mp h_in
      have hmid₀ : isPosMid τ₀ u := (hPos_iff τ₀ hτ₀).1.mp hmem₀
      obtain ⟨hl0, hl1, hl2⟩ := (hPos_iff τ₀ hτ₀).2 hmid₀
      obtain ⟨_, hσ_set, hσ_dist, hD_eq⟩ := hCycShiftProps τ₀ hτ₀ u hmid₀.1
      have hDσ_pos : 0 < D (cycShift τ₀ u) := hD_eq.symm ▸ hDet τ₀ hτ₀
      have hf₀_mem : dTriFinset (cycShift τ₀ u) ∈ P_std :=
        hσ_set.symm ▸ List.mem_map_of_mem hτ₀
      symm
      rw [Finset.sum_eq_single τ₀]
      · rw [if_pos hmid₀]
      · intro τ' hτ'_T hne
        have hτ' : τ' ∈ P := List.mem_toFinset.mp hτ'_T
        refine if_neg (fun hmid' => hne ?_)
        have hmem' : rayPt u 1 (ε u) ∈ Φ '' simplexCarrier N (dTriFinset τ') :=
          (hPos_iff τ' hτ').1.mpr hmid'
        have hset_eq : dTriFinset τ₀ = dTriFinset τ' := by
          rw [← hσ_set]
          exact hStrictUniq (cycShift τ₀ u) _ hσ_dist hDσ_pos hf₀_mem hl0 hl1 hl2 τ' hτ' hmem'
        exact (List.inj_on_of_nodup_map hNodup hτ₀ hτ' hset_eq).symm
      · intro h_abs
        exact False.elim (h_abs (List.mem_toFinset.mpr hτ₀))
    · symm
      refine Finset.sum_eq_zero (fun τ hτ_T => if_neg (fun hmid => h_in ?_))
      have hτ : τ ∈ P := List.mem_toFinset.mp hτ_T
      exact (hCarrUnion _).mpr ⟨τ, hτ, (hPos_iff τ hτ).1.mpr hmid⟩

  have hmNeg_eq : ∀ u ∈ V,
      mNeg u = ∑ τ ∈ T, @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0 := by
    intro u hu
    obtain ⟨_, _, hNeg_iff⟩ := hδ_spec u hu (ε u) (hε_pos u) (hε_δ u)
    dsimp [mNeg]
    split_ifs with h_in
    · obtain ⟨τ₀, hτ₀, hmem₀⟩ := (hCarrUnion _).mp h_in
      have hmid₀ : isNegMid τ₀ u := (hNeg_iff τ₀ hτ₀).1.mp hmem₀
      obtain ⟨hl0, hl1, hl2⟩ := (hNeg_iff τ₀ hτ₀).2 hmid₀
      obtain ⟨_, hσ_set, hσ_dist, hD_eq⟩ := hCycShiftProps τ₀ hτ₀ u hmid₀.1
      have hDσ_pos : 0 < D (cycShift τ₀ u) := hD_eq.symm ▸ hDet τ₀ hτ₀
      have hf₀_mem : dTriFinset (cycShift τ₀ u) ∈ P_std :=
        hσ_set.symm ▸ List.mem_map_of_mem hτ₀
      symm
      rw [Finset.sum_eq_single τ₀]
      · rw [if_pos hmid₀]
      · intro τ' hτ'_T hne
        have hτ' : τ' ∈ P := List.mem_toFinset.mp hτ'_T
        refine if_neg (fun hmid' => hne ?_)
        have hmem' : rayPt u (-1) (ε u) ∈ Φ '' simplexCarrier N (dTriFinset τ') :=
          (hNeg_iff τ' hτ').1.mpr hmid'
        have hset_eq : dTriFinset τ₀ = dTriFinset τ' := by
          rw [← hσ_set]
          exact hStrictUniq (cycShift τ₀ u) _ hσ_dist hDσ_pos hf₀_mem hl0 hl1 hl2 τ' hτ' hmem'
        exact (List.inj_on_of_nodup_map hNodup hτ₀ hτ' hset_eq).symm
      · intro h_abs
        exact False.elim (h_abs (List.mem_toFinset.mpr hτ₀))
    · symm
      refine Finset.sum_eq_zero (fun τ hτ_T => if_neg (fun hmid => h_in ?_))
      have hτ : τ ∈ P := List.mem_toFinset.mp hτ_T
      exact (hCarrUnion _).mpr ⟨τ, hτ, (hNeg_iff τ hτ).1.mpr hmid⟩

  have hSum_m_eq_F : (∑ u ∈ V, m u) = P_std.length := by
    have h_sum_step : (∑ u ∈ V, m u) =
        ∑ τ ∈ T, ∑ u ∈ V,
          (@ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0 +
           @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0) := by
      calc (∑ u ∈ V, m u)
          = ∑ u ∈ V, ((∑ τ ∈ T, @ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0) +
                      (∑ τ ∈ T, @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0)) := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              dsimp [m]
              rw [hmPos_eq u hu, hmNeg_eq u hu]
        _ = ∑ u ∈ V, ∑ τ ∈ T,
              (@ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0 +
               @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0) := by
              refine Finset.sum_congr rfl (fun u _ => (Finset.sum_add_distrib).symm)
        _ = _ := Finset.sum_comm
    rw [h_sum_step]
    have h_tri_one : ∀ τ ∈ T,
        (∑ u ∈ V, (@ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0 +
                   @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0)) = 1 := by
      rintro ⟨a, b, c⟩ hτ_T
      have hτ : (a, b, c) ∈ P := List.mem_toFinset.mp hτ_T
      obtain ⟨hab, hbc, hca⟩ := hDist (a, b, c) hτ
      have hf_in : ({a, b, c} : Finset (Fin N)) ∈ P_std := List.mem_map_of_mem hτ
      have h_abc_sub : ({a, b, c} : Finset (Fin N)) ⊆ V := by
        intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, {a, b, c}, hf_in, hu⟩
      let g : Fin N → ℕ := fun u =>
        @ite ℕ (isPosMid (a, b, c) u) (Classical.propDecidable _) 1 0 +
        @ite ℕ (isNegMid (a, b, c) u) (Classical.propDecidable _) 1 0
      have h_red : ∑ u ∈ V, g u = ∑ u ∈ ({a, b, c} : Finset (Fin N)), g u := by
        symm
        refine Finset.sum_subset h_abc_sub (fun u _ hu_not => ?_)
        dsimp [g]
        rw [if_neg (fun hp => hu_not hp.1), if_neg (fun hn => hu_not hn.1)]
        rfl
      rw [h_red]
      have ha_not : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hca.symm]
      rw [Finset.sum_insert ha_not, Finset.sum_pair hbc]
      have ha_in : a ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      have hb_in : b ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      have hc_in : c ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      have hcs_a : cycShift (a, b, c) a = (a, b, c) := by simp [cycShift]
      have hcs_b : cycShift (a, b, c) b = (b, c, a) := by simp [cycShift, hab.symm]
      have hcs_c : cycShift (a, b, c) c = (c, a, b) := by simp [cycShift, hca, hbc.symm]
      let x := ℓ (q a)
      let y := ℓ (q b)
      let z := ℓ (q c)
      have ha_V : a ∈ V := h_abc_sub (by simp)
      have hb_V : b ∈ V := h_abc_sub (by simp)
      have hc_V : c ∈ V := h_abc_sub (by simp)
      have hxy : x ≠ y := hα_sep a ha_V b hb_V hab
      have hyz : y ≠ z := hα_sep b hb_V c hc_V hbc
      have hzx : z ≠ x := hα_sep c hc_V a ha_V hca
      have hip_a : isPosMid (a, b, c) a ↔ (y < x ∧ x < z) := by
        simp [isPosMid, ha_in, hcs_a, x, y, z]
      have hin_a : isNegMid (a, b, c) a ↔ (z < x ∧ x < y) := by
        simp [isNegMid, ha_in, hcs_a, x, y, z]
      have hip_b : isPosMid (a, b, c) b ↔ (z < y ∧ y < x) := by
        simp [isPosMid, hb_in, hcs_b, x, y, z]
      have hin_b : isNegMid (a, b, c) b ↔ x < y ∧ y < z := by
        simp [isNegMid, hb_in, hcs_b, x, y, z]
      have hip_c : isPosMid (a, b, c) c ↔ (x < z ∧ z < y) := by
        simp [isPosMid, hc_in, hcs_c, x, y, z]
      have hin_c : isNegMid (a, b, c) c ↔ (y < z ∧ z < x) := by
        simp [isNegMid, hc_in, hcs_c, x, y, z]
      dsimp only [g]
      simp only [hip_a, hin_a, hip_b, hin_b, hip_c, hin_c]
      rcases lt_or_gt_of_ne hxy with h_xy | h_yx <;>
      rcases lt_or_gt_of_ne hyz with h_yz | h_zy <;>
      rcases lt_or_gt_of_ne hzx with h_zx | h_xz
      · exfalso; linarith
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_pos ⟨h_xy, h_yz⟩,
            if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; rfl
      · rw [if_neg (by intro h; linarith), if_pos ⟨h_zx, h_xy⟩,
            if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; rfl
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_pos ⟨h_xz, h_zy⟩, if_neg (by intro h; linarith)]; rfl
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_pos ⟨h_yz, h_zx⟩]; rfl
      · rw [if_pos ⟨h_yx, h_xz⟩, if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; rfl
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_pos ⟨h_zy, h_yx⟩, if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; rfl
      · exfalso; linarith
    calc (∑ τ ∈ T, ∑ u ∈ V,
            (@ite ℕ (isPosMid τ u) (Classical.propDecidable _) 1 0 +
             @ite ℕ (isNegMid τ u) (Classical.propDecidable _) 1 0))
        = ∑ _τ ∈ T, 1 := Finset.sum_congr rfl h_tri_one
      _ = T.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = P_std.length := hT_card

  have hSum_m_eval : (∑ u ∈ V, m u) = 2 * (V \ C).card + (C \ {u0, u1}).card := by
    have hV_split : (V \ C) ∪ C = V := Finset.sdiff_union_of_subset hC_sub
    have h01_sub : ({u0, u1} : Finset (Fin N)) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu0_C
      · exact hu1_C
    have hC_split : (C \ {u0, u1}) ∪ {u0, u1} = C := Finset.sdiff_union_of_subset h01_sub
    have hm_int : ∀ u ∈ V \ C, m u = 2 := by
      intro u hu_diff
      obtain ⟨hu_V, hu_not_C⟩ := Finset.mem_sdiff.mp hu_diff
      obtain ⟨hp1, hp2⟩ := (hη_spec u hu_V (ε u) (hε_pos u) (hε_η u)).1 hu_not_C
      dsimp [m, mPos, mNeg]
      rw [if_pos hp1, if_pos hp2]
    have hm_01 : ∀ u ∈ ({u0, u1} : Finset (Fin N)), m u = 0 := by
      intro u hu_pair
      have hu_C : u ∈ C := h01_sub hu_pair
      have hu_V : u ∈ V := hC_sub hu_C
      have hu_or : u = u0 ∨ u = u1 := by simpa using hu_pair
      obtain ⟨hn1, hn2⟩ := (hη_spec u hu_V (ε u) (hε_pos u) (hε_η u)).2.1 hu_or
      dsimp [m, mPos, mNeg]
      rw [if_neg hn1, if_neg hn2]
    have hm_rem : ∀ u ∈ C \ {u0, u1}, m u = 1 := by
      intro u hu_rem
      obtain ⟨hu_C, hu_not_pair⟩ := Finset.mem_sdiff.mp hu_rem
      have hu_V : u ∈ V := hC_sub hu_C
      have hu_ne0 : u ≠ u0 := fun h => hu_not_pair (by simp [h])
      have hu_ne1 : u ≠ u1 := fun h => hu_not_pair (by simp [h])
      have h_one := (hη_spec u hu_V (ε u) (hε_pos u) (hε_η u)).2.2 hu_C hu_ne0 hu_ne1
      dsimp [m, mPos, mNeg]
      rcases h_one with ⟨hp1, hn2⟩ | ⟨hn1, hp2⟩
      · rw [if_pos hp1, if_neg hn2]
      · rw [if_neg hn1, if_pos hp2]
    calc (∑ u ∈ V, m u)
        = ∑ u ∈ (V \ C) ∪ C, m u := by rw [hV_split]
      _ = (∑ u ∈ V \ C, m u) + (∑ u ∈ C, m u) := Finset.sum_union Finset.sdiff_disjoint
      _ = (∑ _u ∈ V \ C, 2) + (∑ u ∈ (C \ {u0, u1}) ∪ {u0, u1}, m u) := by
          rw [Finset.sum_congr rfl hm_int, hC_split]
      _ = 2 * (V \ C).card + ((∑ u ∈ C \ {u0, u1}, m u) + (∑ u ∈ {u0, u1}, m u)) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Finset.sum_union Finset.sdiff_disjoint]
      _ = 2 * (V \ C).card + ((∑ _u ∈ C \ {u0, u1}, 1) + (∑ _u ∈ {u0, u1}, 0)) := by
          rw [Finset.sum_congr rfl hm_rem, Finset.sum_congr rfl hm_01]
      _ = 2 * (V \ C).card + (C \ {u0, u1}).card := by simp

  have hV_card_eq : (V \ C).card + cyc.length = V.card := by
    rw [← hC_card]
    exact Finset.card_sdiff_add_card_eq_card hC_sub

  have hC_card_eq : (C \ {u0, u1}).card + 2 = cyc.length := by
    have h01_sub : ({u0, u1} : Finset (Fin N)) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu0_C
      · exact hu1_C
    have hpair_card : ({u0, u1} : Finset (Fin N)).card = 2 := Finset.card_pair hu01_ne
    calc (C \ {u0, u1}).card + 2
        = (C \ {u0, u1}).card + ({u0, u1} : Finset (Fin N)).card := by rw [hpair_card]
      _ = C.card := Finset.card_sdiff_add_card_eq_card h01_sub
      _ = cyc.length := hC_card

  have hF_rel : P_std.length = 2 * (V \ C).card + (C \ {u0, u1}).card :=
    hSum_m_eq_F.symm.trans hSum_m_eval

  change (V.card : ℤ) - (E.card : ℤ) + (P_std.length : ℤ) = 1
  omega


theorem fc1tp_surf_refinement_patch_disk_and_bdry : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf :=
by
  intro N₁ tris_ori N₂ tris₂ ι_surf hOri₁ hNodup₁ hRef
  obtain ⟨hUniq, hS1⟩ :=
    fc1tpd_patch_partition_and_carrier N₁ tris_ori N₂ tris₂ ι_surf hOri₁ hNodup₁ hRef
  obtain ⟨hConj3, hS2⟩ :=
    fc1tpd_chain_rev_and_bdry_cycle N₁ tris_ori N₂ tris₂ ι_surf hOri₁ hNodup₁ hRef
      hUniq (fun σ hσ τ hτ => (hS1 σ hσ).2.2.2.2.2 τ hτ)
  refine ⟨hUniq, ?_, hConj3⟩
  intro σ hσ
  let P_σ : List (CombTri N₂) := fc1tpPatchTris σ tris₂ ι_surf
  let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
  obtain ⟨hP_ne, hCarr, hConn1, hVerts, hIntFull, hDet⟩ := hS1 σ hσ
  obtain ⟨hEdgeMult, hBdryChar, cyc, hCycWalk, hBdryEnum, hCycDir,
    ⟨u0, hu0_cyc, hu0_eval⟩, ⟨u1, hu1_cyc, hu1_eval⟩, hCycVertIff⟩ := hS2 σ hσ
  refine ⟨hP_ne, ?_, hCarr, hBdryChar⟩
  have hSub : P_σ.Sublist tris₂ := by
    dsimp only [P_σ, fc1tpPatchTris]
    exact List.filter_sublist
  have hPstd_ne : P_std ≠ [] := by
    intro h_nil
    exact hP_ne (List.map_eq_nil_iff.mp h_nil)
  have hPstd_nodup : P_std.Nodup :=
    (hSub.map dTriFinset).nodup hRef.2.1
  have hCard3 : ∀ f ∈ P_std, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ_P, rfl⟩
    obtain ⟨h12, h23, h31⟩ := hRef.1.2.2.2.1 τ (hSub.subset hτ_P)
    exact Finset.card_eq_three.mpr ⟨τ.1, τ.2.1, τ.2.2, h12, h31.symm, h23, rfl⟩
  have hIntFull_cyc :
      ∀ v ∈ surf2Verts N₂ P_std, v ∉ cyc → ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ := by
    intro v hv hv_ncyc τ hτ hv_τ
    refine hIntFull v hv (fun x hx => ?_) τ hτ hv_τ
    have hw_mem : ι_surf (Pi.single v 1) ∈ simplexCarrier N₁ (dTriFinset σ) :=
      (hVerts v).mp hv
    have h_nonneg : 0 ≤ ι_surf (Pi.single v 1) x := hw_mem.1 x
    have h_ne : ι_surf (Pi.single v 1) x ≠ 0 := by
      intro h_zero
      exact hv_ncyc ((hCycVertIff v hv).mpr ⟨x, hx, h_zero⟩)
    exact lt_of_le_of_ne h_nonneg h_ne.symm
  have hLinks :=
    fc1tpd_patch_vertex_links N₂ tris₂ P_σ cyc hRef.1 hRef.2.1 hSub
      hEdgeMult hCycWalk hBdryEnum hIntFull_cyc hCycDir
  have hCycLen3 : 3 ≤ cyc.length := hCycWalk.1
  have hCycPos : 0 < cyc.length := by omega
  have hBdryNe : (surf2BdryEdges N₂ P_std).Nonempty :=
    ⟨_, hCycWalk.2.2.2 ⟨0, hCycPos⟩⟩
  have hBdryConn : ∀ u : Fin N₂, (∃ e ∈ surf2BdryEdges N₂ P_std, u ∈ e) →
      ∀ v : Fin N₂, (∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
        Relation.ReflTransGen
          (fun a b => ∃ e ∈ surf2BdryEdges N₂ P_std, a ∈ e ∧ b ∈ e) u v := by
    let Rb : Fin N₂ → Fin N₂ → Prop :=
      fun a b => ∃ e ∈ surf2BdryEdges N₂ P_std, a ∈ e ∧ b ∈ e
    have hRb_symm : ∀ {a b : Fin N₂}, Rb a b → Rb b a := by
      rintro a b ⟨e, he, ha, hb⟩
      exact ⟨e, he, hb, ha⟩
    have hReach0 : ∀ r : ℕ, ∀ hr : r < cyc.length,
        Relation.ReflTransGen Rb (cyc[0]'hCycPos) (cyc[r]'hr) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr1
        have hr : r < cyc.length := Nat.lt_of_succ_lt hr1
        have hmod : (r + 1) % cyc.length = r + 1 := Nat.mod_eq_of_lt hr1
        have he_mem :
            ({cyc[r]'hr,
              cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos)} : Finset (Fin N₂)) ∈
              surf2BdryEdges N₂ P_std :=
          hCycWalk.2.2.2 ⟨r, hr⟩
        have hStep : Rb (cyc[r]'hr) (cyc[r + 1]'hr1) := by
          refine ⟨{cyc[r]'hr, cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos)},
            he_mem, Finset.mem_insert_self _ _, ?_⟩
          have hEqIdx : cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) = cyc[r + 1]'hr1 := by
            simp only [hmod]
          rw [← hEqIdx]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Relation.ReflTransGen.tail (ih hr) hStep
    have hRT_symm : ∀ {x y : Fin N₂},
        Relation.ReflTransGen Rb x y → Relation.ReflTransGen Rb y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hRb_symm hbc) ih
    intro u hu v hv
    have hu_cyc : u ∈ cyc := (hCycWalk.2.2.1 u).mpr hu
    have hv_cyc : v ∈ cyc := (hCycWalk.2.2.1 v).mpr hv
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu_cyc
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv_cyc
    have h0u := hReach0 iu hiu
    have h0v := hReach0 iv hiv
    have hu0 := hRT_symm h0u
    exact Relation.ReflTransGen.trans hu0 h0v
  obtain ⟨hσ12, hσ23, hσ31⟩ := hOri₁.2.2.2.1 σ hσ
  have hSum_σ : ∀ w : Fin N₁ → ℝ, w ∈ simplexCarrier N₁ (dTriFinset σ) →
      w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
    intro w hw
    have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hpair : (∑ i ∈ ({σ.2.1, σ.2.2} : Finset (Fin N₁)), w i) = w σ.2.1 + w σ.2.2 :=
      Finset.sum_pair hσ23
    have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by
      simp [hσ12, hσ31.symm]
    have hins : (∑ i ∈ dTriFinset σ, w i) = w σ.1 + (w σ.2.1 + w σ.2.2) := by
      dsimp only [dTriFinset]
      rw [Finset.sum_insert hnot1, hpair]
    linarith [hw.2.1, hsub, hins]
  let Q_σ : (Fin N₁ → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w => (w σ.2.1, w σ.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ_σ : (Fin N₂ → ℝ) →ₗ[ℝ] (ℝ × ℝ) := Q_σ.comp ι_surf
  have hInj_Q : Set.InjOn Q_σ (simplexCarrier N₁ (dTriFinset σ)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h21 : w₁ σ.2.1 = w₂ σ.2.1 := congrArg Prod.fst hEq
    have h22 : w₁ σ.2.2 = w₂ σ.2.2 := congrArg Prod.snd hEq
    have hs1 := hSum_σ w₁ hw₁
    have hs2 := hSum_σ w₂ hw₂
    have h11 : w₁ σ.1 = w₂ σ.1 := by linarith
    ext i
    by_cases hi1 : i = σ.1
    · subst hi1; exact h11
    · by_cases hi2 : i = σ.2.1
      · subst hi2; exact h21
      · by_cases hi3 : i = σ.2.2
        · subst hi3; exact h22
        · have hnot : i ∉ dTriFinset σ := by
            simp [dTriFinset, hi1, hi2, hi3]
          rw [hw₁.2.2 i hnot, hw₂.2.2 i hnot]
  have hSub_carr : surf2Carrier N₂ P_std ⊆ surf2Carrier N₂ (tris₂.map dTriFinset) := by
    rintro z ⟨f, hf, hz⟩
    exact ⟨f, (hSub.map dTriFinset).subset hf, hz⟩
  have hInj_ι : Set.InjOn ι_surf (surf2Carrier N₂ P_std) :=
    hRef.2.2.1.mono hSub_carr
  have hMaps_ι : Set.MapsTo ι_surf (surf2Carrier N₂ P_std) (simplexCarrier N₁ (dTriFinset σ)) := by
    intro z hz
    rw [← hCarr]
    exact Set.mem_image_of_mem ι_surf hz
  have hInj_Φ : Set.InjOn Φ_σ (surf2Carrier N₂ P_std) :=
    hInj_Q.comp hInj_ι hMaps_ι
  let e_N1 : Fin N₁ → (Fin N₁ → ℝ) := fun j => Pi.single j (1 : ℝ)
  have hSingleSum : ∀ a : Fin N₁, (∑ i : Fin N₁, e_N1 a i) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [e_N1]
    · intro b _ hba; simp [e_N1, hba]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))
  have hImg_Q : Q_σ '' (simplexCarrier N₁ (dTriFinset σ)) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨w, hw, hEq⟩
      have hx : w σ.2.1 = x := congrArg Prod.fst hEq
      have hy : w σ.2.2 = y := congrArg Prod.snd hEq
      have hs := hSum_σ w hw
      have h0 : 0 ≤ w σ.1 := hw.1 σ.1
      have h1 : 0 ≤ w σ.2.1 := hw.1 σ.2.1
      have h2 : 0 ≤ w σ.2.2 := hw.1 σ.2.2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx, hy, hxy⟩
      let w : Fin N₁ → ℝ :=
        (1 - x - y) • e_N1 σ.1 +
        x • e_N1 σ.2.1 +
        y • e_N1 σ.2.2
      refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : ∀ a : Fin N₁, 0 ≤ e_N1 a i := by
          intro a
          dsimp only [e_N1]
          by_cases hia : i = a <;> simp [hia]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by linarith) (hp σ.1)) (mul_nonneg hx (hp σ.2.1)))
          (mul_nonneg hy (hp σ.2.2))
      · dsimp only [w]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum, mul_one]
        ring
      · intro i hi
        have hn1 : i ≠ σ.1 := fun h => hi (by simp [dTriFinset, h])
        have hn2 : i ≠ σ.2.1 := fun h => hi (by simp [dTriFinset, h])
        have hn3 : i ≠ σ.2.2 := fun h => hi (by simp [dTriFinset, h])
        dsimp only [w, e_N1]
        simp [hn1, hn2, hn3]
      · change (w σ.2.1, w σ.2.2) = (x, y)
        dsimp only [w, e_N1]
        ext
        · simp [hσ12.symm, hσ23]
        · simp [hσ31, hσ23.symm]
  have hImg_Φ : Φ_σ '' (surf2Carrier N₂ P_std) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    change (Q_σ ∘ ι_surf) '' (surf2Carrier N₂ P_std) = _
    rw [Set.image_comp, hCarr, hImg_Q]
  have hTriDist : ∀ τ ∈ P_σ, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    fun τ hτ => hRef.1.2.2.2.1 τ (hSub.subset hτ)
  have hDet_Φ : ∀ τ ∈ P_σ,
      0 < det2D (Φ_σ (Pi.single τ.2.1 1) - Φ_σ (Pi.single τ.1 1))
                (Φ_σ (Pi.single τ.2.2 1) - Φ_σ (Pi.single τ.1 1)) :=
    fun τ hτ => hDet τ hτ
  have hu0_Φ : ∃ u0 ∈ cyc, Φ_σ (Pi.single u0 1) = (0, 0) := by
    refine ⟨u0, hu0_cyc, ?_⟩
    change Q_σ (ι_surf (Pi.single u0 1)) = (0, 0)
    rw [hu0_eval]
    change (e_N1 σ.1 σ.2.1, e_N1 σ.1 σ.2.2) = (0, 0)
    dsimp only [e_N1]
    ext
    · simp [hσ12.symm]
    · simp [hσ31]
  have hu1_Φ : ∃ u1 ∈ cyc, Φ_σ (Pi.single u1 1) = (1, 0) := by
    refine ⟨u1, hu1_cyc, ?_⟩
    change Q_σ (ι_surf (Pi.single u1 1)) = (1, 0)
    rw [hu1_eval]
    change (e_N1 σ.2.1 σ.2.1, e_N1 σ.2.1 σ.2.2) = (1, 0)
    dsimp only [e_N1]
    ext
    · simp
    · simp [hσ23.symm]
  have hCyc_Φ : ∀ v ∈ surf2Verts N₂ P_std,
      let p := Φ_σ (Pi.single v 1)
      v ∈ cyc ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1) := by
    intro v hv
    have hw_mem : ι_surf (Pi.single v 1) ∈ simplexCarrier N₁ (dTriFinset σ) :=
      (hVerts v).mp hv
    have hsum := hSum_σ (ι_surf (Pi.single v 1)) hw_mem
    rw [hCycVertIff v hv]
    change (∃ x ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin N₁)), ι_surf (Pi.single v 1) x = 0) ↔
      (ι_surf (Pi.single v 1) σ.2.1 = 0 ∨
       ι_surf (Pi.single v 1) σ.2.2 = 0 ∨
       ι_surf (Pi.single v 1) σ.2.1 + ι_surf (Pi.single v 1) σ.2.2 = 1)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h1 | h2 | h3)
      · right; right; linarith
      · left; exact h2
      · right; left; exact h3
    · rintro (h2 | h3 | h23)
      · right; left; exact h2
      · right; right; exact h3
      · left; linarith
  have hEuler :
      ((surf2Verts N₂ P_std).card : ℤ) - ((surf2Edges N₂ P_std).card : ℤ) +
        (P_std.length : ℤ) = 1 :=
    fc1tpd_planar_patch_euler_one N₂ P_σ cyc Φ_σ
      hPstd_nodup hTriDist hEdgeMult hCycWalk hBdryEnum hInj_Φ hImg_Φ hDet_Φ hu0_Φ hu1_Φ hCyc_Φ
  exact ⟨hPstd_ne, hPstd_nodup, hCard3, hEdgeMult, hLinks, hConn1, hBdryNe, hBdryConn, hEuler⟩


theorem fc1tpz_carrier_inj_and_surf_image : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  obtain ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNotSubX0, _⟩ := id hState
  have hCard4 : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hCombK.2.2.1
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, _, hF1_iff, _, _, _, hFullE1, hFullF1, _, _⟩ := id hSel
  obtain ⟨hOri2, _hNodup2, hInjSurf, hImgSurf, hCorner, hTriIn, hChainEx⟩ := id hRef
  let N_out := fc1tpzNOut C₁
  let emb_out := fc1tpzEmbOut C₁ N₂
  let vMap := fc1tpzVMap C₁ N₂
  let π := fc1tpzPi C₁ N₂ ι_surf
  let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let C'₁ : Finset (Fin (N_out + N₂)) := Finset.univ.image vMap
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin (N_out + N₂))))
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let wOut : Fin N_out → {w : Fin K.n // w ∈ fc1tpzOutFinset C₁} :=
    (fc1tpzOutFinset C₁).equivFin.symm

  have hvOf_inj : Function.Injective vOf :=
    fun i₁ i₂ h => C₁.equivFin.symm.injective (Subtype.ext h)
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hvOf_equiv : ∀ (v : Fin K.n) (hv : v ∈ C₁), vOf (C₁.equivFin ⟨v, hv⟩) = v := by
    intro v hv
    dsimp [vOf]
    simp
  have hwOut_inj : Function.Injective (fun j : Fin N_out => (wOut j).1) :=
    fun j₁ j₂ h => (fc1tpzOutFinset C₁).equivFin.symm.injective (Subtype.ext h)
  have hwOut_notC1 : ∀ j : Fin N_out, (wOut j).1 ∉ C₁ :=
    fun j => (Finset.mem_sdiff.mp (wOut j).2).2
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hvMap_mem_C'1 : ∀ u : Fin N₂, vMap u ∈ C'₁ :=
    fun u => Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hCast_not_C'1 : ∀ j : Fin N_out, Fin.castAdd N₂ j ∉ C'₁ := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, _, hEq⟩
    have h1 : (Fin.castAdd N₂ j).val < N_out := Fin.castAdd_lt N₂ j
    have h2 : (vMap u).val = N_out + u.val := Fin.val_natAdd N_out u
    have h3 : (vMap u).val = (Fin.castAdd N₂ j).val := congrArg Fin.val hEq
    omega
  have hEmbOut_not_C'1 : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ :=
    fun x => hCast_not_C'1 _
  have hEmbOut_ne_vMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂), emb_out x ≠ vMap u :=
    fun x u hEq => hEmbOut_not_C'1 x (hEq ▸ hvMap_mem_C'1 u)

  have hPiSingle_propDec : ∀ {m : ℕ} (u : Fin m),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u 1 =
        Pi.single u 1 := by
    intro m u
    ext j
    by_cases h : j = u <;> simp [h]

  have hPair_propDec : ∀ {m : ℕ} (x y : Fin m),
      (letI := Classical.propDecidable; ({x, y} : Finset (Fin m))) = {x, y} := by
    intro m x y
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]

  have hSingleNonneg : ∀ {m : ℕ} (q' q : Fin m),
      (0 : ℝ) ≤ (Pi.single q' (1 : ℝ) : Fin m → ℝ) q := by
    intro m q' q
    by_cases h : q = q' <;> simp [h]

  
  have hEmbed_out : ∀ (p : Fin C₁.card → ℝ) (w : Fin K.n), w ∉ C₁ → fc1tEmbedSub C₁ p w = 0 := by
    intro p w hw
    change (∑ i : Fin C₁.card, p i • (Pi.single (vOf i) (1 : ℝ) : Fin K.n → ℝ)) w = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : w ≠ vOf i := fun h => hw (h ▸ hvOf_mem i)
    simp [hne]
  have hEmbed_in : ∀ (p : Fin C₁.card → ℝ) (i : Fin C₁.card), fc1tEmbedSub C₁ p (vOf i) = p i := by
    intro p i
    change (∑ i' : Fin C₁.card, p i' • (Pi.single (vOf i') (1 : ℝ) : Fin K.n → ℝ)) (vOf i) = p i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have hne : vOf i ≠ vOf i' := fun h => hi' (hvOf_inj h).symm
      simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hEmbed_single : ∀ i : Fin C₁.card,
      fc1tEmbedSub C₁ (Pi.single i 1) = Pi.single (vOf i) 1 := by
    intro i
    change (∑ i' : Fin C₁.card,
      ((Pi.single i (1 : ℝ) : Fin C₁.card → ℝ) i') •
        (Pi.single (vOf i') (1 : ℝ) : Fin K.n → ℝ)) = Pi.single (vOf i) 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi']
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))

  have hPi_cast : ∀ j : Fin N_out,
      π (Pi.single (Fin.castAdd N₂ j) 1) = Pi.single (wOut j).1 1 := by
    intro j
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf))
      (Pi.single (Fin.castAdd N₂ j) 1) = Pi.single (wOut j).1 1
    rw [Fintype.linearCombination_apply_single, one_smul]
    exact Fin.addCases_left j
  have hPi_embOut : ∀ x : {w : Fin K.n // w ∉ C₁},
      π (Pi.single (emb_out x) 1) = Pi.single x.1 1 := by
    intro x
    let j : Fin N_out :=
      (fc1tpzOutFinset C₁).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
    have h1 : emb_out x = Fin.castAdd N₂ j := rfl
    have h2 : (wOut j).1 = x.1 := by
      dsimp [wOut, j]
      simp
    rw [h1, hPi_cast j, h2]
  have hPi_vMap : ∀ u : Fin N₂,
      π (Pi.single (vMap u) 1) = fc1tEmbedSub C₁ (ι_surf (Pi.single u 1)) := by
    intro u
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf))
      (Pi.single (Fin.natAdd N_out u) 1) = fc1tEmbedSub C₁ (ι_surf (Pi.single u 1))
    rw [Fintype.linearCombination_apply_single, one_smul]
    exact Fin.addCases_right u

  have hVecExpand : ∀ {m : ℕ} (f : Fin m → ℝ),
      f = ∑ q : Fin m, f q • Pi.single q (1 : ℝ) := by
    intro m f
    ext q'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single q']
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))

  have hPi_decomp : ∀ z : Fin (N_out + N₂) → ℝ,
      π z = (∑ j : Fin N_out, z (Fin.castAdd N₂ j) • Pi.single (wOut j).1 (1 : ℝ)) +
            fc1tEmbedSub C₁ (ι_surf (fun u => z (vMap u))) := by
    intro z
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf)) z = _
    rw [Fintype.linearCombination_apply, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp [fc1tpzVertVec, wOut]
      rw [Fin.addCases_left]
    · have hz_in : (fun u : Fin N₂ => z (vMap u)) =
          ∑ u : Fin N₂, z (vMap u) • Pi.single u (1 : ℝ) := hVecExpand _
      conv_rhs => rw [hz_in, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [map_smul, map_smul]
      dsimp [fc1tpzVertVec, vMap, fc1tpzVMap, N_out]
      rw [Fin.addCases_right]

  have hPi_eval_out : ∀ (z : Fin (N_out + N₂) → ℝ) (j : Fin N_out),
      (π z) (wOut j).1 = z (Fin.castAdd N₂ j) := by
    intro z j
    rw [hPi_decomp z, Pi.add_apply, hEmbed_out _ _ (hwOut_notC1 j), add_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : (wOut j).1 ≠ (wOut j').1 := fun h => hj' (hwOut_inj h).symm
      simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))

  have hPi_eval_in : ∀ (z : Fin (N_out + N₂) → ℝ) (i : Fin C₁.card),
      (π z) (vOf i) = ι_surf (fun u => z (vMap u)) i := by
    intro z i
    rw [hPi_decomp z, Pi.add_apply, hEmbed_in]
    suffices h0 : (∑ j : Fin N_out, z (Fin.castAdd N₂ j) • Pi.single (wOut j).1 (1 : ℝ)) (vOf i) = 0 by
      rw [h0, zero_add]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : vOf i ≠ (wOut j).1 := fun h => hwOut_notC1 j (h ▸ hvOf_mem i)
    simp [hne]

  
  have hPushSimp : ∀ {a b : ℕ} (g : Fin a → Fin b) (hg : Function.Injective g)
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (_hL : ∀ u : Fin a, L (Pi.single u 1) = Pi.single (g u) 1)
      (s : Finset (Fin a)),
      L '' simplexCarrier a s = simplexCarrier b (s.image g) := by
    intro a b g hg L hL s
    have hL_app : ∀ (ξ : Fin a → ℝ) (q : Fin b),
        L ξ q = ∑ u : Fin a, ξ u * (Pi.single (g u) (1 : ℝ) : Fin b → ℝ) q := by
      intro ξ q
      conv_lhs => rw [hVecExpand ξ, map_sum]
      simp only [map_smul, hL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hSub : L '' simplexCarrier a s ⊆ simplexCarrier b (s.image g) := by
      rintro _ ⟨ξ, ⟨hnn, hsum, hsupp⟩, rfl⟩
      refine ⟨fun q => ?_, ?_, fun q hq => ?_⟩
      · rw [hL_app]
        exact Finset.sum_nonneg (fun u _ => mul_nonneg (hnn u) (hSingleNonneg (g u) q))
      · simp_rw [hL_app]
        rw [Finset.sum_comm]
        have h1 : ∀ u : Fin a,
            (∑ q : Fin b, ξ u * (Pi.single (g u) (1 : ℝ) : Fin b → ℝ) q) = ξ u := by
          intro u
          rw [← Finset.mul_sum, Finset.sum_eq_single (g u)]
          · simp
          · intro q _ hq; simp [hq]
          · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
        simp_rw [h1]
        exact hsum
      · rw [hL_app]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases hu : u ∈ s
        · have hne : q ≠ g u := fun h => hq (h ▸ Finset.mem_image_of_mem g hu)
          simp [hne]
        · rw [hsupp u hu, zero_mul]
    refine Set.Subset.antisymm hSub ?_
    intro w ⟨hwnn, hwsum, hwsupp⟩
    let ξ : Fin a → ℝ := fun u => w (g u)
    have hξ_supp : ∀ u : Fin a, u ∉ s → ξ u = 0 := by
      intro u hu
      apply hwsupp (g u)
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u', hu', hEq⟩
      exact hu (hg hEq ▸ hu')
    have hξ_mem : ξ ∈ simplexCarrier a s := by
      refine ⟨fun u => hwnn (g u), ?_, hξ_supp⟩
      have hs1 : (∑ u : Fin a, ξ u) = ∑ u ∈ s, w (g u) :=
        (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hξ_supp u hu)).symm
      have hs2 : (∑ u ∈ s, w (g u)) = ∑ q ∈ s.image g, w q :=
        (Finset.sum_image (fun x _ y _ h => hg h)).symm
      have hs3 : (∑ q ∈ s.image g, w q) = ∑ q : Fin b, w q :=
        Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hwsupp q hq)
      exact hs1.trans (hs2.trans (hs3.trans hwsum))
    refine ⟨ξ, hξ_mem, ?_⟩
    have hLξ_mem : L ξ ∈ simplexCarrier b (s.image g) := hSub ⟨ξ, hξ_mem, rfl⟩
    ext q
    by_cases hq : q ∈ s.image g
    · rcases Finset.mem_image.mp hq with ⟨u₀, _, rfl⟩
      rw [hL_app, Finset.sum_eq_single u₀]
      · simp [ξ]
      · intro u _ hu
        have hne : g u₀ ≠ g u := fun h => hu (hg h).symm
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · rw [hLξ_mem.2.2 q hq, hwsupp q hq]

  let L_vMap : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin (N_out + N₂) → ℝ) :=
    { toFun := fun ξ => ∑ u : Fin N₂, ξ u • Pi.single (vMap u) (1 : ℝ)
      map_add' := fun ξ₁ ξ₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hLvMap_single : ∀ u : Fin N₂, L_vMap (Pi.single u 1) = Pi.single (vMap u) 1 := by
    intro u
    change (∑ u' : Fin N₂,
      ((Pi.single u (1 : ℝ) : Fin N₂ → ℝ) u') •
        (Pi.single (vMap u') (1 : ℝ) : Fin (N_out + N₂) → ℝ)) = Pi.single (vMap u) 1
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'; simp [hu']
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hPi_LvMap : ∀ ξ : Fin N₂ → ℝ, π (L_vMap ξ) = fc1tEmbedSub C₁ (ι_surf ξ) := by
    intro ξ
    change π (∑ u : Fin N₂, ξ u • Pi.single (vMap u) (1 : ℝ)) = _
    rw [map_sum]
    conv_rhs => rw [hVecExpand ξ, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_smul, hPi_vMap, map_smul, map_smul]

  let F₁_std := tris_ori.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  have hLvMap_surf : L_vMap '' surf2Carrier N₂ F₂_std = surf2Carrier (N_out + N₂) F'₁ := by
    ext z
    constructor
    · rintro ⟨ξ, ⟨f, hf, hξ⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      have h_im : L_vMap ξ ∈ simplexCarrier (N_out + N₂) ((dTriFinset τ).image vMap) := by
        rw [← hPushSimp vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)]
        exact ⟨ξ, hξ, rfl⟩
      refine ⟨{vMap τ.1, vMap τ.2.1, vMap τ.2.2}, List.mem_map_of_mem hτ, ?_⟩
      simpa [dTriFinset] using h_im
    · rintro ⟨f', hf', hz⟩
      rcases List.mem_map.mp hf' with ⟨τ, hτ, rfl⟩
      have hz' : z ∈ simplexCarrier (N_out + N₂) ((dTriFinset τ).image vMap) := by
        simpa [dTriFinset] using hz
      rw [← hPushSimp vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)] at hz'
      rcases hz' with ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, ⟨dTriFinset τ, List.mem_map_of_mem hτ, hξ⟩, rfl⟩

  have hEmbed_surf : (fc1tEmbedSub C₁) '' surf2Carrier C₁.card F₁_std = surf2Carrier K.n F₁ := by
    ext w
    constructor
    · rintro ⟨p, ⟨f_s, hf_s, hp⟩, rfl⟩
      rcases List.mem_map.mp hf_s with ⟨σ, hσ, rfl⟩
      have h_im : fc1tEmbedSub C₁ p ∈ simplexCarrier K.n ((dTriFinset σ).image vOf) := by
        rw [← hPushSimp vOf hvOf_inj (fc1tEmbedSub C₁) hEmbed_single (dTriFinset σ)]
        exact ⟨p, hp, rfl⟩
      refine ⟨{vOf σ.1, vOf σ.2.1, vOf σ.2.2}, (hF1_iff _).mpr ⟨σ, hσ, rfl⟩, ?_⟩
      simpa [dTriFinset] using h_im
    · rintro ⟨f, hf, hw⟩
      obtain ⟨σ, hσ, rfl⟩ := (hF1_iff f).mp hf
      have hw' : w ∈ simplexCarrier K.n ((dTriFinset σ).image vOf) := by
        simpa [dTriFinset] using hw
      rw [← hPushSimp vOf hvOf_inj (fc1tEmbedSub C₁) hEmbed_single (dTriFinset σ)] at hw'
      rcases hw' with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨dTriFinset σ, List.mem_map_of_mem hσ, hp⟩, rfl⟩

  have hImgSurfPi : π '' surf2Carrier (N_out + N₂) F'₁ = surf2Carrier K.n F₁ := by
    rw [← hLvMap_surf, ← Set.image_comp]
    have hcomp : (π ∘ L_vMap) = (fc1tEmbedSub C₁ ∘ ι_surf) := funext hPi_LvMap
    rw [hcomp, Set.image_comp, hImgSurf, hEmbed_surf]

  
  have hSingleInSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {q : Fin m},
      q ∈ s → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s q hq
    refine ⟨fun i => by by_cases h : i = q <;> simp [h], ?_, fun i hi => ?_⟩
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [hb]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · have hne : i ≠ q := fun h => hi (h ▸ hq)
      simp [hne]

  have hSumSingle : ∀ {m : ℕ} (q : Fin m), (∑ i : Fin m, Pi.single q (1 : ℝ) i) = 1 := by
    intro m q
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [hb]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))

  have hEmbedInTet : ∀ {s_sub : Finset (Fin C₁.card)} {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
      (p : Fin C₁.card → ℝ),
      p ∈ simplexCarrier C₁.card s_sub →
      (∀ i ∈ s_sub, vOf i ∈ zhTetFinset t) →
      fc1tEmbedSub C₁ p ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
    intro s_sub t p ⟨hp_nn, hp_sum, hp_supp⟩ hs_in
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · change 0 ≤ (∑ i : Fin C₁.card, p i • Pi.single (vOf i) (1 : ℝ)) v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg (fun i _ => mul_nonneg (hp_nn i) ?_)
      by_cases h : v = vOf i <;> simp [h]
    · change (∑ v : Fin K.n, (∑ i : Fin C₁.card, p i • Pi.single (vOf i) (1 : ℝ)) v) = 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hSumSingle, mul_one]
      exact hp_sum
    · change (∑ i : Fin C₁.card, p i • Pi.single (vOf i) (1 : ℝ)) v = 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hi : i ∈ s_sub
      · have hne : v ≠ vOf i := fun h => hv (h ▸ hs_in i hi)
        simp [hne]
      · rw [hp_supp i hi, zero_mul]

  have hPiSimpSub : ∀ (t' : Fin (N_out + N₂) × Fin (N_out + N₂) ×
        Fin (N_out + N₂) × Fin (N_out + N₂))
      (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      (∀ q ∈ zhTetFinset t', π (Pi.single q 1) ∈ zhSimplexCarrier K.n (zhTetFinset t)) →
      π '' zhSimplexCarrier (N_out + N₂) (zhTetFinset t') ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := by
    rintro t' t hVerts _ ⟨z, ⟨hz_nn, hz_sum, hz_supp⟩, rfl⟩
    have hz_eq : π z = ∑ q ∈ zhTetFinset t', z q • π (Pi.single q 1) := by
      conv_lhs => rw [hVecExpand z, map_sum]
      simp only [map_smul]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => by
        rw [hz_supp q hq, zero_smul])).symm
    have hz_sum' : ∑ q ∈ zhTetFinset t', z q = 1 := by
      rw [← hz_sum]
      exact Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz_supp q hq)
    rw [hz_eq]
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun q hq => mul_nonneg (hz_nn q) ((hVerts q hq).1 v))
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ q ∈ zhTetFinset t',
          (∑ v : Fin K.n, z q * π (Pi.single q 1) v) = z q := by
        intro q hq
        rw [← Finset.mul_sum, (hVerts q hq).2.1, mul_one]
      rw [Finset.sum_congr rfl h1, hz_sum']
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero (fun q hq => by rw [(hVerts q hq).2.2 v hv, mul_zero])

  have hCard4Decomp : ∀ {s : Finset (Fin K.n)} {v₀ v₁ v₂ v₃ : Fin K.n} {y : Fin K.n → ℝ},
      s.card = 4 → s = {v₀, v₁, v₂, v₃} → y ∈ zhSimplexCarrier K.n s →
      y v₀ + y v₁ + y v₂ + y v₃ = 1 ∧
      y = y v₀ • Pi.single v₀ 1 + y v₁ • Pi.single v₁ 1 +
          y v₂ • Pi.single v₂ 1 + y v₃ • Pi.single v₃ 1 := by
    intro s v₀ v₁ v₂ v₃ y hcard hs_eq ⟨_, hy_sum, hy_supp⟩
    have hc23 : ({v₂, v₃} : Finset (Fin K.n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le v₂ {v₃}) (by simp)
    have hc123 : ({v₁, v₂, v₃} : Finset (Fin K.n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le v₁ {v₂, v₃}) (by omega)
    have hv0_not : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin K.n)) := by
      intro hm
      have heq : insert v₀ ({v₁, v₂, v₃} : Finset (Fin K.n)) = {v₁, v₂, v₃} :=
        Finset.insert_eq_of_mem hm
      have hc0 : (insert v₀ ({v₁, v₂, v₃} : Finset (Fin K.n))).card ≤ 3 := by
        rw [heq]; exact hc123
      have : s.card ≤ 3 := by rw [hs_eq]; exact hc0
      omega
    have hv1_not : v₁ ∉ ({v₂, v₃} : Finset (Fin K.n)) := by
      intro hm
      have heq : insert v₁ ({v₂, v₃} : Finset (Fin K.n)) = {v₂, v₃} :=
        Finset.insert_eq_of_mem hm
      have hc0 : (insert v₀ ({v₁, v₂, v₃} : Finset (Fin K.n))).card ≤ 3 := by
        rw [heq]
        exact le_trans (Finset.card_insert_le v₀ {v₂, v₃}) (by omega)
      have : s.card ≤ 3 := by rw [hs_eq]; exact hc0
      omega
    have hv2_not : v₂ ∉ ({v₃} : Finset (Fin K.n)) := by
      intro hm
      have heq : insert v₂ ({v₃} : Finset (Fin K.n)) = {v₃} := Finset.insert_eq_of_mem hm
      have hc1 : ({v₁, v₂, v₃} : Finset (Fin K.n)).card ≤ 2 := by
        rw [heq]
        exact le_trans (Finset.card_insert_le v₁ {v₃}) (by simp)
      have hc0 : s.card ≤ 3 := by
        rw [hs_eq]
        exact le_trans (Finset.card_insert_le v₀ {v₁, v₂, v₃}) (by omega)
      omega
    have hsum_s : ∑ v ∈ s, y v = 1 := by
      rw [← hy_sum]
      exact Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hy_supp v hv)
    have hsum4 : y v₀ + y v₁ + y v₂ + y v₃ = 1 := by
      rw [hs_eq, Finset.sum_insert hv0_not, Finset.sum_insert hv1_not,
          Finset.sum_insert hv2_not, Finset.sum_singleton] at hsum_s
      linarith
    refine ⟨hsum4, ?_⟩
    have h01 : v₀ ≠ v₁ := fun h => hv0_not (by simp [h])
    have h02 : v₀ ≠ v₂ := fun h => hv0_not (by simp [h])
    have h03 : v₀ ≠ v₃ := fun h => hv0_not (by simp [h])
    have h12 : v₁ ≠ v₂ := fun h => hv1_not (by simp [h])
    have h13 : v₁ ≠ v₃ := fun h => hv1_not (by simp [h])
    have h23 : v₂ ≠ v₃ := fun h => hv2_not (by simp [h])
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hv0 : v = v₀
    · subst hv0; simp [h01, h02, h03]
    · by_cases hv1 : v = v₁
      · subst hv1; simp [h01.symm, h12, h13]
      · by_cases hv2 : v = v₂
        · subst hv2; simp [h02.symm, h12.symm, h23]
        · by_cases hv3 : v = v₃
          · subst hv3; simp [h03.symm, h13.symm, h23.symm]
          · have hnot : v ∉ s := by rw [hs_eq]; simp [hv0, hv1, hv2, hv3]
            rw [hy_supp v hnot]
            simp [hv0, hv1, hv2, hv3]

  have hVertInTri2 : ∀ u : Fin N₂, ∃ τ ∈ tris₂, u ∈ dTriFinset τ := by
    intro u
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hOri2.2.2.2.2.2.2.1 u
    have hlen_pos : 0 < (combLinkArrows tris₂ u).length := by
      rw [hPerm.length_eq, List.length_map, List.length_finRange]
      omega
    obtain ⟨p, hp⟩ :=
      List.exists_mem_of_ne_nil (combLinkArrows tris₂ u) (List.ne_nil_of_length_pos hlen_pos)
    rcases List.mem_filterMap.mp hp with ⟨τ, hτ, hopt⟩
    refine ⟨τ, hτ, ?_⟩
    by_cases h1 : u = τ.1
    · simp [dTriFinset, h1]
    · by_cases h2 : u = τ.2.1
      · simp [dTriFinset, h2]
      · by_cases h3 : u = τ.2.2
        · simp [dTriFinset, h3]
        · simp [h1, h2, h3] at hopt

  have hMapVOpt : ∀ v : Fin K.n, ∃ q : Fin (N_out + N₂),
      fc1tpzMapVOpt C₁ N₂ ι_surf v = some q ∧
      π (Pi.single q 1) = Pi.single v 1 ∧
      (v ∉ C₁ → q ∉ C'₁) ∧
      (v ∈ C₁ → ∃ u : Fin N₂, q = vMap u) := by
    intro v
    by_cases hv : v ∈ C₁
    · let a : Fin C₁.card := C₁.equivFin ⟨v, hv⟩
      obtain ⟨u₀, hu₀_eq, _⟩ := hCorner a
      let pred : Fin N₂ → Bool :=
        letI := Classical.propDecidable
        fun u => decide (ι_surf (Pi.single u 1) = Pi.single a 1)
      have hpred_iff : ∀ u : Fin N₂, pred u = true ↔ ι_surf (Pi.single u 1) = Pi.single a 1 := by
        intro u
        dsimp only [pred]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _),
            hPiSingle_propDec u, hPiSingle_propDec a]
      have hfind_ne : (List.finRange N₂).find? pred ≠ none := by
        intro hnone
        exact List.find?_eq_none.mp hnone u₀ (List.mem_finRange u₀) ((hpred_iff u₀).mpr hu₀_eq)
      cases hfind : (List.finRange N₂).find? pred with
      | none => exact False.elim (hfind_ne hfind)
      | some u_v =>
        have hu_eq : ι_surf (Pi.single u_v 1) = Pi.single a 1 :=
          (hpred_iff u_v).mp (List.find?_some hfind)
        refine ⟨vMap u_v, ?_, ?_, fun hnot => False.elim (hnot hv), fun _ => ⟨u_v, rfl⟩⟩
        · unfold fc1tpzMapVOpt
          rw [dif_pos hv]
          change ((List.finRange N₂).find? pred).map (fc1tpzVMap C₁ N₂) = some (vMap u_v)
          rw [hfind]
          rfl
        · rw [hPi_vMap, hu_eq, hEmbed_single, hvOf_equiv v hv]
    · refine ⟨emb_out ⟨v, hv⟩, ?_, hPi_embOut ⟨v, hv⟩,
          fun _ => hEmbOut_not_C'1 ⟨v, hv⟩, fun hmem => False.elim (hv hmem)⟩
      unfold fc1tpzMapVOpt
      rw [dif_neg hv]

  have hEdgeOri : ∀ t ∈ K.tets, ∀ a b : Fin C₁.card, a ≠ b →
      vOf a ∈ zhTetFinset t → vOf b ∈ zhTetFinset t → (a, b) ∈ combDirEdges tris_ori := by
    intro t ht a b hab_ne ha_t hb_t
    have hva_ne : vOf a ≠ vOf b := fun h => hab_ne (hvOf_inj h)
    let e : Finset (Fin K.n) := {vOf a, vOf b}
    have he_card : e.card = 2 := Finset.card_pair hva_ne
    have he_subC1 : e ⊆ C₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hvOf_mem a
      · rw [Finset.mem_singleton.mp hx']; exact hvOf_mem b
    have he_sub_t : e ⊆ zhTetFinset t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_t
      · rw [Finset.mem_singleton.mp hx']; exact hb_t
    have he_surf : e ∈ surf2Edges K.n F₁ := hFullE1 e he_card he_subC1 ⟨t, ht, he_sub_t⟩
    rcases (Finset.mem_filter.mp he_surf).2.2 with ⟨f, hf_F1, he_sub_f⟩
    obtain ⟨σ, hσ, rfl⟩ := (hF1_iff f).mp hf_F1
    have ha_f : vOf a ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (by simp [e])
    have hb_f : vOf b ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) :=
      he_sub_f (by simp [e])
    have ha_σ : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_f
      rcases ha_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    have hb_σ : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_f
      rcases hb_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    have hDirSymm := hOri1.2.2.2.2.2.1
    rcases ha_σ with rfl | rfl | rfl <;> rcases hb_σ with rfl | rfl | rfl
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · exact hDirSymm (σ.2.2, σ.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact hDirSymm (σ.1, σ.2.1) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · exact hDirSymm (σ.2.1, σ.2.2) (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact False.elim (hab_ne rfl)

  have hFaceOri : ∀ t ∈ K.tets, ∀ i₀ i₁ i₂ : Fin C₁.card,
      i₀ < i₁ → i₁ < i₂ →
      vOf i₀ ∈ zhTetFinset t → vOf i₁ ∈ zhTetFinset t → vOf i₂ ∈ zhTetFinset t →
      ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t ht i₀ i₁ i₂ h01 h12 h0_t h1_t h2_t
    have h01_ne : vOf i₀ ≠ vOf i₁ := fun h => (ne_of_lt h01) (hvOf_inj h)
    have h12_ne : vOf i₁ ≠ vOf i₂ := fun h => (ne_of_lt h12) (hvOf_inj h)
    have h02_ne : vOf i₀ ≠ vOf i₂ := fun h => (ne_of_lt (lt_trans h01 h12)) (hvOf_inj h)
    let f : Finset (Fin K.n) := {vOf i₀, vOf i₁, vOf i₂}
    have hf_card : f.card = 3 := by
      dsimp [f]
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne]),
          Finset.card_pair h12_ne]
    have hf_subC1 : f ⊆ C₁ := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hvOf_mem _
    have hf_sub_t : f ⊆ zhTetFinset t := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    obtain ⟨σ, hσ, hf_eq⟩ := (hF1_iff f).mp (hFullF1 f hf_card hf_subC1 ⟨t, ht, hf_sub_t⟩)
    refine ⟨σ, hσ, ?_⟩
    ext j
    constructor
    · intro hj
      have hvj : vOf j ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        rcases hj with rfl | rfl | rfl <;> simp
      rw [← hf_eq] at hvj
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hvj ⊢
      rcases hvj with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    · intro hj
      have hvj : vOf j ∈ f := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        dsimp [f]
        rcases hj with rfl | rfl | rfl <;> simp
      rw [hf_eq] at hvj
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hvj ⊢
      rcases hvj with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))

  
  have hPerTet : ∀ t ∈ K.tets,
      (∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
        ((zhTetFinset t' ∩ C'₁).Nonempty ↔ (zhTetFinset t ∩ C₁).Nonempty) ∧
        π '' zhSimplexCarrier (N_out + N₂) (zhTetFinset t') ⊆
          zhSimplexCarrier K.n (zhTetFinset t) ∧
        (∃ τ ∈ tris₂, ∀ u : Fin N₂, vMap u ∈ zhTetFinset t' → u ∈ dTriFinset τ)) ∧
      (∀ y ∈ zhSimplexCarrier K.n (zhTetFinset t),
        ∃ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
          ∃ z ∈ zhSimplexCarrier (N_out + N₂) (zhTetFinset t'), π z = y) := by
    intro t ht
    have ht_card4 : (zhTetFinset t).card = 4 := hCard4 t ht
    have ht_notSubC1 : ¬ (zhTetFinset t ⊆ C₁) :=
      fun hsub => hNotSubX0 t ht (hsub.trans hC1_sub_X0)
    let inPred : Fin C₁.card → Bool := fun i =>
      @decide (vOf i ∈ zhTetFinset t) (Classical.propDecidable _)
    let outFn : Fin K.n → Option {w : Fin K.n // w ∉ C₁} := fun w =>
      @dite _ (w ∈ zhTetFinset t ∧ w ∉ C₁) (Classical.propDecidable _)
        (fun hw => some ⟨w, hw.2⟩) (fun _ => none)
    let inC : List (Fin C₁.card) := (List.finRange C₁.card).filter inPred
    let outC : List {w : Fin K.n // w ∉ C₁} := (List.finRange K.n).filterMap outFn

    have hinC_eq : (List.finRange C₁.card).filter
        (fun i => @decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t) (Classical.propDecidable _)) =
        inC := rfl
    have houtC_eq : (List.finRange K.n).filterMap (fun w =>
        @dite _ (w ∈ zhTetFinset t ∧ w ∉ C₁) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
        outC := rfl

    have hinC_mem : ∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t := by
      intro i
      simp only [inC, List.mem_filter, List.mem_finRange, true_and, inPred]
      exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
             @decide_eq_true _ (Classical.propDecidable _)⟩
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C₁.card).filter inPred
    have hinC_lt : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C₁.card).filter inPred
    have hinC_img : inC.toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hvOf_mem i⟩
      · rintro ⟨hvt, hvC⟩
        refine ⟨C₁.equivFin ⟨v, hvC⟩, ?_, hvOf_equiv v hvC⟩
        rw [hvOf_equiv v hvC]
        exact hvt
    have hinC_len : inC.length = (zhTetFinset t ∩ C₁).card := by
      rw [← List.toFinset_card_of_nodup hinC_nodup,
          ← Finset.card_image_of_injective _ hvOf_inj, hinC_img]

    have houtC_mem : ∀ x : {w : Fin K.n // w ∉ C₁}, x ∈ outC ↔ x.1 ∈ zhTetFinset t := by
      intro x
      simp only [outC, List.mem_filterMap, List.mem_finRange, true_and, outFn]
      constructor
      · rintro ⟨w, hopt⟩
        split_ifs at hopt with hw
        have hx : w = x.1 := congrArg Subtype.val (Option.some.inj hopt)
        exact hx ▸ hw.1
      · intro hxt
        have hx_cond : x.1 ∈ zhTetFinset t ∧ x.1 ∉ C₁ := ⟨hxt, x.2⟩
        refine ⟨x.1, ?_⟩
        rw [dif_pos hx_cond]
    have houtC_nodup : outC.Nodup := by
      refine (List.nodup_finRange K.n).filterMap ?_
      intro w₁ w₂ x h₁ h₂
      dsimp [outFn] at h₁ h₂
      split_ifs at h₁ with hw₁
      · split_ifs at h₂ with hw₂
        · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
          exact (congrArg Subtype.val h₁).trans (congrArg Subtype.val h₂).symm
        · simp at h₂
      · simp at h₁
    have houtC_img : outC.toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hxt, rfl⟩
        exact ⟨hxt, x.2⟩
      · rintro ⟨hvt, hvnot⟩
        exact ⟨⟨v, hvnot⟩, hvt, rfl⟩
    have houtC_len : outC.length = (zhTetFinset t \ C₁).card := by
      rw [← List.toFinset_card_of_nodup houtC_nodup,
          ← Finset.card_image_of_injective _ Subtype.val_injective, houtC_img]

    have hLenSum : inC.length + outC.length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, ht_card4]
    have hinC_ne4 : inC.length ≠ 4 := by
      intro h4
      have hout0 : (zhTetFinset t \ C₁).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hout0
      exact ht_notSubC1 hout0

    
    obtain ⟨q₀, hq₀_opt, hq₀_pi, hq₀_out, _⟩ := hMapVOpt t.1
    obtain ⟨q₁, hq₁_opt, hq₁_pi, hq₁_out, _⟩ := hMapVOpt t.2.1
    obtain ⟨q₂, hq₂_opt, hq₂_pi, hq₂_out, _⟩ := hMapVOpt t.2.2.1
    obtain ⟨q₃, hq₃_opt, hq₃_pi, hq₃_out, _⟩ := hMapVOpt t.2.2.2
    have hSimpleSub : π '' zhSimplexCarrier (N_out + N₂) (zhTetFinset (q₀, q₁, q₂, q₃)) ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := by
      refine hPiSimpSub (q₀, q₁, q₂, q₃) t (fun q hq => ?_)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hq₀_pi]; exact hSingleInSimp (by simp [zhTetFinset])
      · rw [hq₁_pi]; exact hSingleInSimp (by simp [zhTetFinset])
      · rw [hq₂_pi]; exact hSingleInSimp (by simp [zhTetFinset])
      · rw [hq₃_pi]; exact hSingleInSimp (by simp [zhTetFinset])
    have hSimpleSurj : ∀ y ∈ zhSimplexCarrier K.n (zhTetFinset t),
        ∃ z ∈ zhSimplexCarrier (N_out + N₂) (zhTetFinset (q₀, q₁, q₂, q₃)), π z = y := by
      intro y hy
      obtain ⟨hy_sum4, hy_eq4⟩ := hCard4Decomp ht_card4 rfl hy
      let z : Fin (N_out + N₂) → ℝ :=
        y t.1 • Pi.single q₀ 1 + y t.2.1 • Pi.single q₁ 1 +
        y t.2.2.1 • Pi.single q₂ 1 + y t.2.2.2 • Pi.single q₃ 1
      refine ⟨z, ⟨fun q => ?_, ?_, fun q hq => ?_⟩, ?_⟩
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (hy.1 t.1) (hSingleNonneg q₀ q))
              (mul_nonneg (hy.1 t.2.1) (hSingleNonneg q₁ q)))
            (mul_nonneg (hy.1 t.2.2.1) (hSingleNonneg q₂ q)))
          (mul_nonneg (hy.1 t.2.2.2) (hSingleNonneg q₃ q))
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, mul_one]
        exact hy_sum4
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rcases hq with ⟨hne0, hne1, hne2, hne3⟩
        simp [z, hne0, hne1, hne2, hne3]
      · simp only [z, map_add, map_smul, hq₀_pi, hq₁_pi, hq₂_pi, hq₃_pi]
        exact hy_eq4.symm

    rcases hin : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
    · 
      rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
        try (have hlen := hLenSum; rw [hin, hout] at hlen;
             simp only [List.length_cons, List.length_nil] at hlen; omega)
      have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [(q₀, q₁, q₂, q₃)] := by
        unfold fc1tpzEmitTet
        dsimp only
        rw [hinC_eq, houtC_eq, hin, hout]
        dsimp only
        rw [hq₀_opt, hq₁_opt, hq₂_opt, hq₃_opt]
      have hDisjC1 : ∀ v ∈ zhTetFinset t, v ∉ C₁ := by
        intro v hvt hvC
        have hi : C₁.equivFin ⟨v, hvC⟩ ∈ inC := by
          rw [hinC_mem, hvOf_equiv v hvC]; exact hvt
        rw [hin] at hi
        exact List.not_mem_nil hi
      have hNotHitC1 : ¬ (zhTetFinset t ∩ C₁).Nonempty := by
        rintro ⟨v, hv⟩
        rw [Finset.mem_inter] at hv
        exact hDisjC1 v hv.1 hv.2
      have hNotHitC'1 : ¬ (zhTetFinset (q₀, q₁, q₂, q₃) ∩ C'₁).Nonempty := by
        rintro ⟨q, hq⟩
        rw [Finset.mem_inter] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq.1 with rfl | rfl | rfl | rfl
        · exact hq₀_out (hDisjC1 t.1 (by simp [zhTetFinset])) hq.2
        · exact hq₁_out (hDisjC1 t.2.1 (by simp [zhTetFinset])) hq.2
        · exact hq₂_out (hDisjC1 t.2.2.1 (by simp [zhTetFinset])) hq.2
        · exact hq₃_out (hDisjC1 t.2.2.2 (by simp [zhTetFinset])) hq.2
      rw [hEmit]
      refine ⟨fun t' ht' => ?_, fun y hy => ?_⟩
      · rw [List.mem_singleton.mp ht']
        refine ⟨⟨fun h => False.elim (hNotHitC'1 h), fun h => False.elim (hNotHitC1 h)⟩,
          hSimpleSub, tris₂.head hOri2.2.1, List.head_mem hOri2.2.1, fun u hu => ?_⟩
        exact False.elim (hNotHitC'1 ⟨vMap u, Finset.mem_inter.mpr ⟨hu, hvMap_mem_C'1 u⟩⟩)
      · obtain ⟨z, hz, hpi⟩ := hSimpleSurj y hy
        exact ⟨(q₀, q₁, q₂, q₃), List.mem_singleton_self _, z, hz, hpi⟩

    · 
      rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;>
        try (have hlen := hLenSum; rw [hin, hout] at hlen;
             simp only [List.length_cons, List.length_nil] at hlen; omega)
      have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [(q₀, q₁, q₂, q₃)] := by
        unfold fc1tpzEmitTet
        dsimp only
        rw [hinC_eq, houtC_eq, hin, hout]
        dsimp only
        rw [hq₀_opt, hq₁_opt, hq₂_opt, hq₃_opt]
      have hvi₀_t : vOf i₀ ∈ zhTetFinset t := (hinC_mem i₀).mp (by rw [hin]; simp)
      have hOnly_i₀ : ∀ v ∈ zhTetFinset t, v ∈ C₁ → v = vOf i₀ := by
        intro v hvt hvC
        have hmem : C₁.equivFin ⟨v, hvC⟩ ∈ inC := by
          rw [hinC_mem, hvOf_equiv v hvC]; exact hvt
        rw [hin, List.mem_singleton] at hmem
        calc v = vOf (C₁.equivFin ⟨v, hvC⟩) := (hvOf_equiv v hvC).symm
          _ = vOf i₀ := congrArg vOf hmem
      obtain ⟨q_a, hqa_opt, _, _, hqa_in⟩ := hMapVOpt (vOf i₀)
      obtain ⟨u_a, rfl⟩ := hqa_in (hvOf_mem i₀)
      obtain ⟨τ_a, hτ_a, hu_a_mem⟩ := hVertInTri2 u_a
      have hva_in_t' : vMap u_a ∈ zhTetFinset (q₀, q₁, q₂, q₃) := by
        have hmem4 : vOf i₀ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K.n)) := hvi₀_t
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4
        rcases hmem4 with h | h | h | h
        · have heq : q₀ = vMap u_a := Option.some.inj (hq₀_opt.symm.trans (h ▸ hqa_opt))
          simp [zhTetFinset, heq]
        · have heq : q₁ = vMap u_a := Option.some.inj (hq₁_opt.symm.trans (h ▸ hqa_opt))
          simp [zhTetFinset, heq]
        · have heq : q₂ = vMap u_a := Option.some.inj (hq₂_opt.symm.trans (h ▸ hqa_opt))
          simp [zhTetFinset, heq]
        · have heq : q₃ = vMap u_a := Option.some.inj (hq₃_opt.symm.trans (h ▸ hqa_opt))
          simp [zhTetFinset, heq]
      have hOnly_ua : ∀ u : Fin N₂, vMap u ∈ zhTetFinset (q₀, q₁, q₂, q₃) → u = u_a := by
        intro u hu
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h
        · by_cases hc : t.1 ∈ C₁
          · have ht1 : t.1 = vOf i₀ := hOnly_i₀ t.1 (by simp [zhTetFinset]) hc
            have heq : vMap u = vMap u_a :=
              h.trans (Option.some.inj (hq₀_opt.symm.trans (ht1 ▸ hqa_opt)))
            exact hvMap_inj heq
          · exact False.elim (hq₀_out hc (h ▸ hvMap_mem_C'1 u))
        · by_cases hc : t.2.1 ∈ C₁
          · have ht2 : t.2.1 = vOf i₀ := hOnly_i₀ t.2.1 (by simp [zhTetFinset]) hc
            have heq : vMap u = vMap u_a :=
              h.trans (Option.some.inj (hq₁_opt.symm.trans (ht2 ▸ hqa_opt)))
            exact hvMap_inj heq
          · exact False.elim (hq₁_out hc (h ▸ hvMap_mem_C'1 u))
        · by_cases hc : t.2.2.1 ∈ C₁
          · have ht3 : t.2.2.1 = vOf i₀ := hOnly_i₀ t.2.2.1 (by simp [zhTetFinset]) hc
            have heq : vMap u = vMap u_a :=
              h.trans (Option.some.inj (hq₂_opt.symm.trans (ht3 ▸ hqa_opt)))
            exact hvMap_inj heq
          · exact False.elim (hq₂_out hc (h ▸ hvMap_mem_C'1 u))
        · by_cases hc : t.2.2.2 ∈ C₁
          · have ht4 : t.2.2.2 = vOf i₀ := hOnly_i₀ t.2.2.2 (by simp [zhTetFinset]) hc
            have heq : vMap u = vMap u_a :=
              h.trans (Option.some.inj (hq₃_opt.symm.trans (ht4 ▸ hqa_opt)))
            exact hvMap_inj heq
          · exact False.elim (hq₃_out hc (h ▸ hvMap_mem_C'1 u))
      rw [hEmit]
      refine ⟨fun t' ht' => ?_, fun y hy => ?_⟩
      · rw [List.mem_singleton.mp ht']
        refine ⟨⟨fun _ => ⟨vOf i₀, Finset.mem_inter.mpr ⟨hvi₀_t, hvOf_mem i₀⟩⟩,
          fun _ => ⟨vMap u_a, Finset.mem_inter.mpr ⟨hva_in_t', hvMap_mem_C'1 u_a⟩⟩⟩,
          hSimpleSub, τ_a, hτ_a, fun u hu => ?_⟩
        rw [hOnly_ua u hu]
        exact hu_a_mem
      · obtain ⟨z, hz, hpi⟩ := hSimpleSurj y hy
        exact ⟨(q₀, q₁, q₂, q₃), List.mem_singleton_self _, z, hz, hpi⟩

    · 
      rcases hout : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        try (have hlen := hLenSum; rw [hin, hout] at hlen;
             simp only [List.length_cons, List.length_nil] at hlen; omega)
      have hab_lt : i₀ < i₁ := by
        rw [hin] at hinC_lt
        exact (List.pairwise_cons.mp hinC_lt).1 i₁ (by simp)
      have hab_ne : i₀ ≠ i₁ := ne_of_lt hab_lt
      let va := vOf i₀
      let vb := vOf i₁
      have hva_t : va ∈ zhTetFinset t := (hinC_mem i₀).mp (by rw [hin]; simp)
      have hvb_t : vb ∈ zhTetFinset t := (hinC_mem i₁).mp (by rw [hin]; simp)
      have hx_a_t : x_a.1 ∈ zhTetFinset t := (houtC_mem x_a).mp (by rw [hout]; simp)
      have hx_b_t : x_b.1 ∈ zhTetFinset t := (houtC_mem x_b).mp (by rw [hout]; simp)
      let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
      let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
      let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
      have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
          (List.finRange (ch.length - 1)).map (fun k =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) := by
        unfold fc1tpzEmitTet
        dsimp only
        rw [hinC_eq, houtC_eq, hin, hout]
        dsimp only
        congr 1
        funext k
        dsimp only [emb_out, vMap, ch, w₀, w₁, va, vb, vOf]
        by_cases hori :
            zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 = true
        · rw [@if_pos _ (Classical.propDecidable _) hori,
              @if_pos _ (Classical.propDecidable _) hori,
              if_pos hori, if_pos hori]
        · rw [@if_neg _ (Classical.propDecidable _) hori,
              @if_neg _ (Classical.propDecidable _) hori,
              if_neg hori, if_neg hori]
      have ht_eq4 : zhTetFinset t = {w₀.1, w₁.1, va, vb} := by
        have hw_pair : ({w₀.1, w₁.1} : Finset (Fin K.n)) = {x_a.1, x_b.1} := by
          dsimp [w₀, w₁]
          split_ifs
          · rfl
          · exact Finset.pair_comm x_b.1 x_a.1
        ext v
        constructor
        · intro hvt
          by_cases hvC : v ∈ C₁
          · have hm : C₁.equivFin ⟨v, hvC⟩ ∈ inC := by
              rw [hinC_mem, hvOf_equiv v hvC]; exact hvt
            rw [hin] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h
            · have hv_eq : v = va := by
                calc v = vOf (C₁.equivFin ⟨v, hvC⟩) := (hvOf_equiv v hvC).symm
                  _ = va := congrArg vOf h
              simp [hv_eq]
            · have hv_eq : v = vb := by
                calc v = vOf (C₁.equivFin ⟨v, hvC⟩) := (hvOf_equiv v hvC).symm
                  _ = vb := congrArg vOf h
              simp [hv_eq]
          · have hm : ⟨v, hvC⟩ ∈ outC := (houtC_mem ⟨v, hvC⟩).mpr hvt
            rw [hout] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            have hv_pair : v ∈ ({w₀.1, w₁.1} : Finset (Fin K.n)) := by
              rw [hw_pair]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hm with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (congrArg Subtype.val h)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_pair ⊢
            rcases hv_pair with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        · intro hv
          have hw0_t : w₀.1 ∈ zhTetFinset t := by dsimp [w₀]; split_ifs <;> assumption
          have hw1_t : w₁.1 ∈ zhTetFinset t := by dsimp [w₁]; split_ifs <;> assumption
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hab_dir : (i₀, i₁) ∈ combDirEdges tris_ori :=
        hEdgeOri t ht i₀ i₁ hab_ne hva_t hvb_t
      obtain ⟨c_ex, hc_len, hc_nodup, hc_0, hc_L, hc_step, hc_mem, hc_edge⟩ :=
        hChainEx i₀ i₁ hab_dir
      have hex_propDec : (letI := Classical.propDecidable
          ∃ ch : List (Fin N₂),
            2 ≤ ch.length ∧
            ch.Nodup ∧
            (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1) ∧
            (∀ hL : ch.length - 1 < ch.length,
              ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1) ∧
            (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
              let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
              let u₁ := ch[k + 1]'hk
              ι_surf (Pi.single u₀ 1) i₁ < ι_surf (Pi.single u₁ 1) i₁ ∧
              (u₀, u₁) ∈ combDirEdges tris₂) ∧
            (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {i₀, i₁} ↔ u ∈ ch) ∧
            (∀ e ∈ surf2Edges N₂ F₂_std,
              (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {i₀, i₁}) →
              ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) := by
        refine ⟨c_ex, hc_len, hc_nodup, fun h0 => ?_, fun hL => ?_, fun k hk => ?_,
          fun u => ?_, fun e he hue => ?_⟩
        · rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_0 h0
        · rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_L hL
        · dsimp only; rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_step k hk
        · rw [hPiSingle_propDec, hPair_propDec]; exact hc_mem u
        · obtain ⟨k, hk, he_eq⟩ := hc_edge e he (fun u hu => by
            have h := hue u hu
            rwa [hPiSingle_propDec, hPair_propDec] at h)
          refine ⟨k, hk, ?_⟩
          rw [hPair_propDec]
          exact he_eq
      have hch_def : ch = Classical.choose hex_propDec := by
        dsimp only [ch, fc1tpzChCan]
        exact dif_pos hex_propDec
      obtain ⟨hch_len, _hch_nodup, hch_0_raw, hch_L_raw, hch_step_raw, hch_mem_raw, _⟩ :=
        hch_def ▸ Classical.choose_spec hex_propDec
      have hch_0 : ∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1 := by
        intro h0; have h := hch_0_raw h0; rwa [hPiSingle_propDec, hPiSingle_propDec] at h
      have hch_L : ∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1 := by
        intro hL; have h := hch_L_raw hL; rwa [hPiSingle_propDec, hPiSingle_propDec] at h
      have hch_step : ∀ (k : ℕ) (hk : k + 1 < ch.length),
          ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) i₁ <
            ι_surf (Pi.single (ch[k + 1]'hk) 1) i₁ ∧
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂ := by
        intro k hk
        have h := hch_step_raw k hk
        dsimp only at h
        rwa [hPiSingle_propDec, hPiSingle_propDec] at h
      have hch_mem : ∀ u : Fin N₂,
          ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {i₀, i₁} ↔ u ∈ ch := by
        intro u; have h := hch_mem_raw u; rwa [hPiSingle_propDec, hPair_propDec] at h
      let t_fn : (r : ℕ) → r < ch.length → ℝ :=
        fun r hr => ι_surf (Pi.single (ch[r]'hr) 1) i₁
      have hch_pi : ∀ (r : ℕ) (hr : r < ch.length),
          π (Pi.single (vMap (ch[r]'hr)) 1) =
            (1 - t_fn r hr) • Pi.single va 1 + (t_fn r hr) • Pi.single vb 1 := by
        intro r hr
        have hp_mem : ι_surf (Pi.single (ch[r]'hr) 1) ∈ simplexCarrier C₁.card {i₀, i₁} :=
          (hch_mem (ch[r]'hr)).mpr (List.getElem_mem hr)
        rcases hp_mem with ⟨_, hp_sum, hp_supp⟩
        have hp_pair : ι_surf (Pi.single (ch[r]'hr) 1) i₀ + t_fn r hr = 1 := by
          have hs : ∑ j : Fin C₁.card, ι_surf (Pi.single (ch[r]'hr) 1) j =
              ι_surf (Pi.single (ch[r]'hr) 1) i₀ + ι_surf (Pi.single (ch[r]'hr) 1) i₁ := by
            rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin C₁.card)))
                (fun j _ hj => hp_supp j hj),
                Finset.sum_pair hab_ne]
          dsimp [t_fn]
          linarith
        have hp_eq : ι_surf (Pi.single (ch[r]'hr) 1) =
            (1 - t_fn r hr) • Pi.single i₀ 1 + (t_fn r hr) • Pi.single i₁ 1 := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hj0 : j = i₀
          · subst hj0; simp [hab_ne]; linarith
          · by_cases hj1 : j = i₁
            · subst hj1; simp [hab_ne.symm]; rfl
            · have hnot : j ∉ ({i₀, i₁} : Finset (Fin C₁.card)) := by simp [hj0, hj1]
              rw [hp_supp j hnot]
              simp [hj0, hj1]
        rw [hPi_vMap, hp_eq, map_add, map_smul, map_smul, hEmbed_single, hEmbed_single]
      rw [hEmit]
      refine ⟨fun t' ht' => ?_, fun y hy => ?_⟩
      · rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
        have hk : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        have hk0 : k.val < ch.length := Nat.lt_of_succ_lt hk
        let u₀ := ch[k.val]'hk0
        let u₁ := ch[k.val + 1]'hk
        have hdir2 : (u₀, u₁) ∈ combDirEdges tris₂ := (hch_step k.val hk).2
        rcases List.mem_flatMap.mp hdir2 with ⟨τ, hτ, hτ_edge⟩
        have hu0_τ : u₀ ∈ dTriFinset τ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_edge
          rcases hτ_edge with h | h | h <;> simp [dTriFinset, (Prod.mk.inj h).1]
        have hu1_τ : u₁ ∈ dTriFinset τ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_edge
          rcases hτ_edge with h | h | h <;> simp [dTriFinset, (Prod.mk.inj h).2]
        have hw0_t : w₀.1 ∈ zhTetFinset t := by rw [ht_eq4]; simp
        have hw1_t : w₁.1 ∈ zhTetFinset t := by rw [ht_eq4]; simp
        refine ⟨⟨fun _ => ⟨va, Finset.mem_inter.mpr ⟨hva_t, hvOf_mem i₀⟩⟩,
          fun _ => ⟨vMap u₀, Finset.mem_inter.mpr
            ⟨by simp [zhTetFinset, u₀], hvMap_mem_C'1 u₀⟩⟩⟩,
          hPiSimpSub _ t (fun q hq => ?_), τ, hτ, fun u hu => ?_⟩
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hPi_embOut]; exact hSingleInSimp hw0_t
          · rw [hPi_embOut]; exact hSingleInSimp hw1_t
          · rw [hPi_vMap]
            refine hEmbedInTet _ ((hch_mem u₀).mpr (List.getElem_mem hk0)) (fun j hj => ?_)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> [exact hva_t; exact hvb_t]
          · rw [hPi_vMap]
            refine hEmbedInTet _ ((hch_mem u₁).mpr (List.getElem_mem hk)) (fun j hj => ?_)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> [exact hva_t; exact hvb_t]
        · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h | h
          · exact False.elim (hEmbOut_ne_vMap w₀ u h.symm)
          · exact False.elim (hEmbOut_ne_vMap w₁ u h.symm)
          · rw [hvMap_inj h]; exact hu0_τ
          · rw [hvMap_inj h]; exact hu1_τ
      · 
        obtain ⟨hy_sum4, hy_eq4⟩ := hCard4Decomp ht_card4 ht_eq4 hy
        let S : ℝ := y va + y vb
        have hS_nn : 0 ≤ S := add_nonneg (hy.1 va) (hy.1 vb)
        have ht_fn_0 : ∀ h0 : 0 < ch.length, t_fn 0 h0 = 0 := by
          intro h0
          dsimp [t_fn]
          rw [hch_0 h0]
          simp [hab_ne.symm]
        have ht_fn_L : ∀ hL : ch.length - 1 < ch.length, t_fn (ch.length - 1) hL = 1 := by
          intro hL
          dsimp [t_fn]
          rw [hch_L hL]
          simp
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · have hy_va : y va = 0 := by linarith [hy.1 va, hy.1 vb]
          have hy_vb : y vb = 0 := by linarith [hy.1 va, hy.1 vb]
          let k0 : Fin (ch.length - 1) := ⟨0, by omega⟩
          let u₀ := ch[0]'(Nat.lt_of_lt_of_le k0.isLt (Nat.sub_le _ _))
          let u₁ := ch[1]'(Nat.add_lt_of_lt_sub k0.isLt)
          let t'₀ := (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
          let z : Fin (N_out + N₂) → ℝ :=
            y w₀.1 • Pi.single (emb_out w₀) 1 + y w₁.1 • Pi.single (emb_out w₁) 1
          refine ⟨t'₀, List.mem_map.mpr ⟨k0, List.mem_finRange k0, rfl⟩, z,
            ⟨fun q => ?_, ?_, fun q hq => ?_⟩, ?_⟩
          · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg
              (mul_nonneg (hy.1 w₀.1) (hSingleNonneg _ q))
              (mul_nonneg (hy.1 w₁.1) (hSingleNonneg _ q))
          · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSumSingle, mul_one]
            linarith
          · simp only [t'₀, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            simp [z, hq.1, hq.2.1]
          · simp only [z, map_add, map_smul, hPi_embOut]
            conv_rhs => rw [hy_eq4]
            rw [hy_va, hy_vb]
            simp
        · let θ : ℝ := y vb / S
          have hθ_nn : 0 ≤ θ := div_nonneg (hy.1 vb) (le_of_lt hS_pos)
          have hθ_le1 : θ ≤ 1 := (div_le_one hS_pos).mpr (by dsimp [S]; linarith [hy.1 va])
          have hS_ne : S ≠ 0 := ne_of_gt hS_pos
          have hSθ : S * θ = y vb := mul_div_cancel₀ (y vb) hS_ne
          have hS1θ : S * (1 - θ) = y va := by dsimp [S] at hSθ ⊢; linarith
          have h_loc : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m < ch.length),
              θ ≤ t_fn m hmL →
              ∃ (k : ℕ) (hk : k + 1 < ch.length),
                t_fn k (Nat.lt_of_succ_lt hk) ≤ θ ∧ θ ≤ t_fn (k + 1) hk := by
            intro m
            induction m with
            | zero => intro hm1; omega
            | succ m' ih =>
              intro _ hmL hθ_le
              by_cases hm'0 : m' = 0
              · subst hm'0
                refine ⟨0, hmL, ?_, hθ_le⟩
                rw [ht_fn_0 (Nat.lt_of_succ_lt hmL)]
                exact hθ_nn
              · by_cases h_prev : θ ≤ t_fn m' (Nat.lt_of_succ_lt hmL)
                · exact ih (by omega) (Nat.lt_of_succ_lt hmL) h_prev
                · exact ⟨m', hmL, le_of_not_ge h_prev, hθ_le⟩
          obtain ⟨k, hk, ht_lo, ht_hi⟩ :=
            h_loc (ch.length - 1) (by omega) (by omega)
              (by rw [ht_fn_L (by omega)]; exact hθ_le1)
          have hk0 : k < ch.length := Nat.lt_of_succ_lt hk
          set tk := t_fn k hk0
          set tk1 := t_fn (k + 1) hk
          have htk_lt : tk < tk1 := (hch_step k hk).1
          have hdiff_pos : 0 < tk1 - tk := by linarith
          have hdiff_ne : tk1 - tk ≠ 0 := ne_of_gt hdiff_pos
          let α : ℝ := (θ - tk) / (tk1 - tk)
          have hα_nn : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdiff_pos)
          have hα_le1 : α ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
          have h1α_nn : 0 ≤ 1 - α := by linarith
          have hcomb_b : (1 - α) * tk + α * tk1 = θ := by
            dsimp [α]; field_simp [hdiff_ne]; ring
          have hcomb_a : (1 - α) * (1 - tk) + α * (1 - tk1) = 1 - θ := by
            linarith [hcomb_b]
          let k_fin : Fin (ch.length - 1) := ⟨k, Nat.lt_sub_of_add_lt hk⟩
          let u₀ := ch[k_fin.val]'(Nat.lt_of_lt_of_le k_fin.isLt (Nat.sub_le _ _))
          let u₁ := ch[k_fin.val + 1]'(Nat.add_lt_of_lt_sub k_fin.isLt)
          let t'_k := (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
          let z : Fin (N_out + N₂) → ℝ :=
            y w₀.1 • Pi.single (emb_out w₀) 1 +
            y w₁.1 • Pi.single (emb_out w₁) 1 +
            (S * (1 - α)) • Pi.single (vMap u₀) 1 +
            (S * α) • Pi.single (vMap u₁) 1
          refine ⟨t'_k, List.mem_map.mpr ⟨k_fin, List.mem_finRange k_fin, rfl⟩, z,
            ⟨fun q => ?_, ?_, fun q hq => ?_⟩, ?_⟩
          · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg
              (add_nonneg
                (add_nonneg (mul_nonneg (hy.1 w₀.1) (hSingleNonneg _ q))
                  (mul_nonneg (hy.1 w₁.1) (hSingleNonneg _ q)))
                (mul_nonneg (mul_nonneg hS_nn h1α_nn) (hSingleNonneg _ q)))
              (mul_nonneg (mul_nonneg hS_nn hα_nn) (hSingleNonneg _ q))
          · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSumSingle, mul_one]
            dsimp [S]
            linarith
          · simp only [t'_k, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            rcases hq with ⟨hne0, hne1, hne2, hne3⟩
            simp [z, hne0, hne1, hne2, hne3]
          · have hu0_pi : π (Pi.single (vMap u₀) 1) =
                (1 - tk) • Pi.single va 1 + tk • Pi.single vb 1 := hch_pi k hk0
            have hu1_pi : π (Pi.single (vMap u₁) 1) =
                (1 - tk1) • Pi.single va 1 + tk1 • Pi.single vb 1 := hch_pi (k + 1) hk
            simp only [z, map_add, map_smul, hPi_embOut, hu0_pi, hu1_pi]
            conv_rhs => rw [hy_eq4]
            ext v
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h_ca : S * (1 - α) * (1 - tk) + S * α * (1 - tk1) = y va := by
              calc S * (1 - α) * (1 - tk) + S * α * (1 - tk1)
                  = S * ((1 - α) * (1 - tk) + α * (1 - tk1)) := by ring
                _ = S * (1 - θ) := by rw [hcomb_a]
                _ = y va := hS1θ
            have h_cb : S * (1 - α) * tk + S * α * tk1 = y vb := by
              calc S * (1 - α) * tk + S * α * tk1
                  = S * ((1 - α) * tk + α * tk1) := by ring
                _ = S * θ := by rw [hcomb_b]
                _ = y vb := hSθ
            linarith [congrArg (· * (Pi.single va (1 : ℝ) : Fin K.n → ℝ) v) h_ca,
                      congrArg (· * (Pi.single vb (1 : ℝ) : Fin K.n → ℝ) v) h_cb]

    · 
      rcases hout : outC with _ | ⟨w, _ | _⟩ <;>
        try (have hlen := hLenSum; rw [hin, hout] at hlen;
             simp only [List.length_cons, List.length_nil] at hlen; omega)
      have h01 : i₀ < i₁ := by
        rw [hin] at hinC_lt
        exact (List.pairwise_cons.mp hinC_lt).1 i₁ (by simp)
      have h12 : i₁ < i₂ := by
        rw [hin] at hinC_lt
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hinC_lt).2).1 i₂ (by simp)
      have hi0_t : vOf i₀ ∈ zhTetFinset t := (hinC_mem i₀).mp (by rw [hin]; simp)
      have hi1_t : vOf i₁ ∈ zhTetFinset t := (hinC_mem i₁).mp (by rw [hin]; simp)
      have hi2_t : vOf i₂ ∈ zhTetFinset t := (hinC_mem i₂).mp (by rw [hin]; simp)
      have hw_t : w.1 ∈ zhTetFinset t := (houtC_mem w).mp (by rw [hout]; simp)
      obtain ⟨σ₀, hσ₀_mem, hσ₀_fin⟩ := hFaceOri t ht i₀ i₁ i₂ h01 h12 hi0_t hi1_t hi2_t
      let pred_σ : CombTri C₁.card → Bool :=
        letI := Classical.propDecidable
        fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
      have hset_eq : (letI := Classical.propDecidable; ({i₀, i₁, i₂} : Finset (Fin C₁.card))) =
          ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_singleton]
      have hpred_σ_iff : ∀ σ : CombTri C₁.card,
          pred_σ σ = true ↔ dTriFinset σ = {i₀, i₁, i₂} := by
        intro σ
        dsimp only [pred_σ]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _), hset_eq]
      have hfind_ne : tris_ori.find? pred_σ ≠ none := by
        intro hnone
        exact List.find?_eq_none.mp hnone σ₀ hσ₀_mem ((hpred_σ_iff σ₀).mpr hσ₀_fin)
      cases hfind_σ : tris_ori.find? pred_σ with
      | none => exact False.elim (hfind_ne hfind_σ)
      | some σ =>
        have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some hfind_σ
        have hσ_fin : dTriFinset σ = {i₀, i₁, i₂} :=
          (hpred_σ_iff σ).mp (List.find?_some hfind_σ)
        let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
        let P_σ := fc1tpPatchTris σ tris₂ ι_surf
        let mkT : CombTri N₂ →
            Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) × Fin (N_out + N₂) :=
          fun τ =>
            if posOri then (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        have hfind_eq : tris_ori.find? (letI := Classical.propDecidable
            fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) =
            tris_ori.find? pred_σ := rfl
        have hEmit : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = P_σ.map mkT := by
          unfold fc1tpzEmitTet
          dsimp only
          rw [hinC_eq, houtC_eq, hin, hout]
          dsimp only
          rw [hfind_eq, hfind_σ]
          dsimp only
          congr 1
          funext τ
          dsimp only [mkT, posOri, emb_out, vMap, vOf]
          by_cases hori :
              zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
                (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1 = true
          · rw [@if_pos _ (Classical.propDecidable _) hori, if_pos hori]
          · rw [@if_neg _ (Classical.propDecidable _) hori, if_neg hori]
        have hmkT_fin : ∀ τ : CombTri N₂,
            zhTetFinset (mkT τ) = {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
          intro τ
          dsimp [mkT, zhTetFinset]
          split_ifs
          · rfl
          · ext q; simp [or_comm]
        have hσ_in_t : ∀ j ∈ dTriFinset σ, vOf j ∈ zhTetFinset t := by
          intro j hj
          rw [hσ_fin] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> assumption
        have ht_eq4 : zhTetFinset t = {w.1, vOf σ.1, vOf σ.2.1, vOf σ.2.2} := by
          ext v
          constructor
          · intro hvt
            by_cases hvC : v ∈ C₁
            · have hm : C₁.equivFin ⟨v, hvC⟩ ∈ inC := by
                rw [hinC_mem, hvOf_equiv v hvC]; exact hvt
              rw [hin] at hm
              have hm_fin : C₁.equivFin ⟨v, hvC⟩ ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
                simpa using hm
              rw [← hσ_fin] at hm_fin
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hm_fin ⊢
              rcases hm_fin with h | h | h
              · right; left; exact (hvOf_equiv v hvC).symm.trans (congrArg vOf h)
              · right; right; left; exact (hvOf_equiv v hvC).symm.trans (congrArg vOf h)
              · right; right; right; exact (hvOf_equiv v hvC).symm.trans (congrArg vOf h)
            · have hm : ⟨v, hvC⟩ ∈ outC := (houtC_mem ⟨v, hvC⟩).mpr hvt
              rw [hout, List.mem_singleton] at hm
              exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hm))
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact hw_t
            · exact hσ_in_t σ.1 (by simp [dTriFinset])
            · exact hσ_in_t σ.2.1 (by simp [dTriFinset])
            · exact hσ_in_t σ.2.2 (by simp [dTriFinset])
        rw [hEmit]
        refine ⟨fun t' ht' => ?_, fun y hy => ?_⟩
        · rcases List.mem_map.mp ht' with ⟨τ, hτ_P, rfl⟩
          have hτ_mem2 : τ ∈ tris₂ := (List.mem_filter.mp hτ_P).1
          have hτ_raw :=
            @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hτ_P).2
          have hτ_in_σ : ∀ u ∈ dTriFinset τ,
              ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
            intro u hu
            have h := hτ_raw u hu
            rwa [hPiSingle_propDec u] at h
          refine ⟨⟨fun _ => ⟨vOf i₀, Finset.mem_inter.mpr ⟨hi0_t, hvOf_mem i₀⟩⟩,
            fun _ => ⟨vMap τ.1, Finset.mem_inter.mpr
              ⟨by rw [hmkT_fin]; simp, hvMap_mem_C'1 τ.1⟩⟩⟩,
            hPiSimpSub (mkT τ) t (fun q hq => ?_), τ, hτ_mem2, fun u hu => ?_⟩
          · rw [hmkT_fin] at hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · rw [hPi_embOut]; exact hSingleInSimp hw_t
            · rw [hPi_vMap]; exact hEmbedInTet _ (hτ_in_σ τ.1 (by simp [dTriFinset])) hσ_in_t
            · rw [hPi_vMap]; exact hEmbedInTet _ (hτ_in_σ τ.2.1 (by simp [dTriFinset])) hσ_in_t
            · rw [hPi_vMap]; exact hEmbedInTet _ (hτ_in_σ τ.2.2 (by simp [dTriFinset])) hσ_in_t
          · rw [hmkT_fin] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h | h | h
            · exact False.elim (hEmbOut_ne_vMap w u h.symm)
            · rw [hvMap_inj h]; simp [dTriFinset]
            · rw [hvMap_inj h]; simp [dTriFinset]
            · rw [hvMap_inj h]; simp [dTriFinset]
        · 
          obtain ⟨hy_sum4, hy_eq4⟩ := hCard4Decomp ht_card4 ht_eq4 hy
          obtain ⟨hP_ne, _, hP_img, _⟩ := hPatch.2.1 σ hσ_mem
          let S : ℝ := y (vOf σ.1) + y (vOf σ.2.1) + y (vOf σ.2.2)
          have hS_nn : 0 ≤ S :=
            add_nonneg (add_nonneg (hy.1 (vOf σ.1)) (hy.1 (vOf σ.2.1))) (hy.1 (vOf σ.2.2))
          rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
          · have hy0 : y (vOf σ.1) = 0 := by
              linarith [hy.1 (vOf σ.1), hy.1 (vOf σ.2.1), hy.1 (vOf σ.2.2)]
            have hy1 : y (vOf σ.2.1) = 0 := by
              linarith [hy.1 (vOf σ.1), hy.1 (vOf σ.2.1), hy.1 (vOf σ.2.2)]
            have hy2 : y (vOf σ.2.2) = 0 := by
              linarith [hy.1 (vOf σ.1), hy.1 (vOf σ.2.1), hy.1 (vOf σ.2.2)]
            have hyw : y w.1 = 1 := by linarith
            let τ₀ := P_σ.head hP_ne
            have hτ₀_mem : τ₀ ∈ P_σ := List.head_mem hP_ne
            refine ⟨mkT τ₀, List.mem_map_of_mem hτ₀_mem, Pi.single (emb_out w) 1,
              hSingleInSimp (by rw [hmkT_fin]; simp), ?_⟩
            rw [hPi_embOut]
            conv_rhs => rw [hy_eq4]
            rw [hyw, hy0, hy1, hy2]
            simp
          · have hS_ne : S ≠ 0 := ne_of_gt hS_pos
            let q_pt : Fin C₁.card → ℝ :=
              (y (vOf σ.1) / S) • Pi.single σ.1 1 +
              (y (vOf σ.2.1) / S) • Pi.single σ.2.1 1 +
              (y (vOf σ.2.2) / S) • Pi.single σ.2.2 1
            have hq_mem : q_pt ∈ simplexCarrier C₁.card (dTriFinset σ) := by
              refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
              · simp only [q_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                exact add_nonneg
                  (add_nonneg
                    (mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos)) (hSingleNonneg _ j))
                    (mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos)) (hSingleNonneg _ j)))
                  (mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos)) (hSingleNonneg _ j))
              · simp only [q_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one]
                dsimp [S]
                rw [← add_div, ← add_div]
                exact div_self hS_ne
              · simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                rcases hj with ⟨hne0, hne1, hne2⟩
                simp [q_pt, hne0, hne1, hne2]
            rw [← hP_img] at hq_mem
            rcases hq_mem with ⟨ξ, ⟨f_τ, hf_τ, hξ_simp⟩, hξ_eq⟩
            rcases List.mem_map.mp hf_τ with ⟨τ, hτ_P, rfl⟩
            have hLv_mem : L_vMap ξ ∈ simplexCarrier (N_out + N₂) ((dTriFinset τ).image vMap) := by
              rw [← hPushSimp vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)]
              exact ⟨ξ, hξ_simp, rfl⟩
            let z : Fin (N_out + N₂) → ℝ := y w.1 • Pi.single (emb_out w) 1 + S • L_vMap ξ
            refine ⟨mkT τ, List.mem_map_of_mem hτ_P, z, ⟨fun q => ?_, ?_, fun q hq => ?_⟩, ?_⟩
            · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact add_nonneg (mul_nonneg (hy.1 w.1) (hSingleNonneg _ q))
                (mul_nonneg (le_of_lt hS_pos) (hLv_mem.1 q))
            · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hSumSingle, hLv_mem.2.1, mul_one]
              dsimp [S]
              linarith
            · rw [hmkT_fin] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              have hq_not_im : q ∉ (dTriFinset τ).image vMap := by
                simp [dTriFinset, hq.2.1, hq.2.2.1, hq.2.2.2]
              simp [z, hq.1, hLv_mem.2.2 q hq_not_im]
            · simp only [z, map_add, map_smul, hPi_embOut, hPi_LvMap, hξ_eq]
              simp only [q_pt, map_add, map_smul, hEmbed_single, smul_add, smul_smul,
                mul_div_cancel₀ _ hS_ne]
              conv_rhs => rw [hy_eq4]
              abel

    · 
      rw [hin] at hLenSum hinC_ne4
      simp only [List.length_cons] at hLenSum hinC_ne4
      omega

  
  have hSumConservation : ∀ (ξ : Fin N₂ → ℝ) (τ : CombTri N₂),
      τ ∈ tris₂ →
      (∀ u : Fin N₂, ξ u ≠ 0 → u ∈ dTriFinset τ) →
      (∑ i : Fin C₁.card, ι_surf ξ i) = ∑ u : Fin N₂, ξ u := by
    intro ξ τ hτ hsupp
    obtain ⟨σ, _, hτ_in_σ, _⟩ := hTriIn τ hτ
    conv_lhs => rw [hVecExpand ξ, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.mul_sum]
    by_cases hu0 : ξ u = 0
    · rw [hu0, zero_mul]
    · rw [(hτ_in_σ u (hsupp u hu0)).2.1, mul_one]

  refine ⟨?_, ?_, hImgSurfPi, ?_⟩
  · 
    rintro z₁ ⟨t'₁, ht'₁, hz₁⟩ z₂ ⟨t'₂, ht'₂, hz₂⟩ hEq
    rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_emit⟩
    rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_emit⟩
    obtain ⟨_, _, τ₁, hτ₁, hSupp₁_tet⟩ := (hPerTet t₁ ht₁).1 t'₁ ht'₁_emit
    obtain ⟨_, _, τ₂, hτ₂, hSupp₂_tet⟩ := (hPerTet t₂ ht₂).1 t'₂ ht'₂_emit
    let z₁_in : Fin N₂ → ℝ := fun u => z₁ (vMap u)
    let z₂_in : Fin N₂ → ℝ := fun u => z₂ (vMap u)
    have hSupp₁ : ∀ u : Fin N₂, z₁_in u ≠ 0 → u ∈ dTriFinset τ₁ :=
      fun u hne => hSupp₁_tet u (by by_contra hnot; exact hne (hz₁.2.2 (vMap u) hnot))
    have hSupp₂ : ∀ u : Fin N₂, z₂_in u ≠ 0 → u ∈ dTriFinset τ₂ :=
      fun u hne => hSupp₂_tet u (by by_contra hnot; exact hne (hz₂.2.2 (vMap u) hnot))
    have hOutEq : ∀ j : Fin N_out, z₁ (Fin.castAdd N₂ j) = z₂ (Fin.castAdd N₂ j) := by
      intro j
      rw [← hPi_eval_out z₁ j, hEq, hPi_eval_out z₂ j]
    have hIotaEq : ι_surf z₁_in = ι_surf z₂_in := by
      ext i
      rw [← hPi_eval_in z₁ i, hEq, hPi_eval_in z₂ i]
    let S₁ : ℝ := ∑ u : Fin N₂, z₁_in u
    let S₂ : ℝ := ∑ u : Fin N₂, z₂_in u
    have hS12 : S₁ = S₂ := by
      dsimp [S₁, S₂]
      rw [← hSumConservation z₁_in τ₁ hτ₁ hSupp₁, hIotaEq,
          hSumConservation z₂_in τ₂ hτ₂ hSupp₂]
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg (fun u _ => hz₁.1 (vMap u))
    have hInEq : z₁_in = z₂_in := by
      rcases eq_or_lt_of_le hS₁_nn with hS0 | hS_pos
      · have hz1_0 : ∀ u ∈ Finset.univ, z₁_in u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hz₁.1 (vMap u))).mp hS0.symm
        have hz2_0 : ∀ u ∈ Finset.univ, z₂_in u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hz₂.1 (vMap u))).mp
            (hS12.symm.trans hS0.symm)
        ext u
        rw [hz1_0 u (Finset.mem_univ u), hz2_0 u (Finset.mem_univ u)]
      · have hS_ne : S₁ ≠ 0 := ne_of_gt hS_pos
        have hξ1_mem : S₁⁻¹ • z₁_in ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨dTriFinset τ₁, List.mem_map_of_mem hτ₁,
            fun u => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hz₁.1 (vMap u)), ?_,
            fun u hu => ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hS_ne
          · have h0 : z₁_in u = 0 := by by_contra hne; exact hu (hSupp₁ u hne)
            simp [h0]
        have hξ2_mem : S₁⁻¹ • z₂_in ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨dTriFinset τ₂, List.mem_map_of_mem hτ₂,
            fun u => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hz₂.1 (vMap u)), ?_,
            fun u hu => ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            change S₁⁻¹ * S₂ = 1
            rw [← hS12]
            exact inv_mul_cancel₀ hS_ne
          · have h0 : z₂_in u = 0 := by by_contra hne; exact hu (hSupp₂ u hne)
            simp [h0]
        have hξ_eq : S₁⁻¹ • z₁_in = S₁⁻¹ • z₂_in := by
          refine hInjSurf hξ1_mem hξ2_mem ?_
          rw [map_smul, map_smul, hIotaEq]
        calc z₁_in = S₁ • (S₁⁻¹ • z₁_in) := (smul_inv_smul₀ hS_ne z₁_in).symm
          _ = S₁ • (S₁⁻¹ • z₂_in) := by rw [hξ_eq]
          _ = z₂_in := smul_inv_smul₀ hS_ne z₂_in
    funext q
    refine Fin.addCases ?_ ?_ q
    · exact hOutEq
    · intro u; exact congrFun hInEq u

  · 
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨t', ht', hz⟩, rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_emit⟩
      exact ⟨t, ht, (hPerTet t ht).1 t' ht'_emit |>.2.1 ⟨z, hz, rfl⟩⟩
    · rintro y ⟨t, ht, hy⟩
      obtain ⟨t', ht'_emit, z, hz, hpi⟩ := (hPerTet t ht).2 y hy
      exact ⟨z, ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_emit⟩, hz⟩, hpi⟩

  · 
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_emit⟩
    obtain ⟨hHitIff, hSub, _⟩ := (hPerTet t ht).1 t' ht'_emit
    exact ⟨t, ht, ht'_emit, hHitIff, hSub⟩


theorem fc1tpzb_tets_nodup_card_and_cover : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       K'.tets ≠ [] ∧
       (K'.tets.map zhTetFinset).Nodup ∧
       (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
       (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t')) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  let N_out : ℕ := fc1tpzNOut C₁
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin (N_out + N₂) := fc1tpzEmbOut C₁ N₂
  let vMap : Fin N₂ → Fin (N_out + N₂) := fc1tpzVMap C₁ N₂
  let C'₁ : Finset (Fin (N_out + N₂)) := Finset.univ.image vMap
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let emitTet := fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf

  
  have hVOfInj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hVOfMem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hVOfEquiv : ∀ (v : Fin K.n) (hv : v ∈ C₁), vOf (C₁.equivFin ⟨v, hv⟩) = v := by
    intro v hv
    dsimp only [vOf]
    rw [Equiv.symm_apply_apply]
  have hEmbInj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective N_out N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have h3 : x₁.1 = x₂.1 := congrArg (fun z : ↥(fc1tpzOutFinset C₁) => z.1) h2
    exact Subtype.ext h3
  have hVMapInj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ N_out
  have hEmbNeVMap : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u hEq
    have hlt : (emb_out x).val < N_out := Fin.castAdd_lt N₂ _
    have hge : N_out ≤ (vMap u).val := by
      dsimp only [vMap, fc1tpzVMap, N_out]
      rw [Fin.val_natAdd]
      omega
    have hval : (emb_out x).val = (vMap u).val := congrArg Fin.val hEq
    omega
  have hEmbNotInC' : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, hu_eq⟩
    exact hEmbNeVMap x u hu_eq.symm
  have hVMapInC' : ∀ u : Fin N₂, vMap u ∈ C'₁ :=
    fun u => Finset.mem_image_of_mem vMap (Finset.mem_univ u)

  have hInC_spec : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (p : Fin C₁.card → Bool),
      (∀ i : Fin C₁.card, p i = true ↔ vOf i ∈ zhTetFinset t) →
      let inC := (List.finRange C₁.card).filter p
      inC.Nodup ∧
      List.Pairwise (· < ·) inC ∧
      (∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t) ∧
      inC.length = (zhTetFinset t ∩ C₁).card := by
    intro t p hp
    dsimp only
    set inC := (List.finRange C₁.card).filter p
    have hNodup : inC.Nodup := (List.nodup_finRange C₁.card).filter p
    have hPair : List.Pairwise (· < ·) inC := (List.pairwise_lt_finRange C₁.card).filter p
    have hMem : ∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t := by
      intro i
      rw [List.mem_filter, hp]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange i, h⟩⟩
    have hImg : inC.toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hVOfMem i⟩
      · rintro ⟨hwt, hwc⟩
        exact ⟨C₁.equivFin ⟨w, hwc⟩, by rwa [hVOfEquiv w hwc], hVOfEquiv w hwc⟩
    have hLen : inC.length = (zhTetFinset t ∩ C₁).card := by
      rw [← hImg, Finset.card_image_of_injective _ hVOfInj, List.toFinset_card_of_nodup hNodup]
    exact ⟨hNodup, hPair, hMem, hLen⟩

  have hOutC_spec : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (g : Fin K.n → Option {w : Fin K.n // w ∉ C₁}),
      (∀ (w : Fin K.n) (x : {w : Fin K.n // w ∉ C₁}),
        g w = some x ↔ (w ∈ zhTetFinset t ∧ x.1 = w)) →
      let outC := (List.finRange K.n).filterMap g
      outC.Nodup ∧
      (∀ x : {w : Fin K.n // w ∉ C₁}, x ∈ outC ↔ x.1 ∈ zhTetFinset t) ∧
      outC.length = (zhTetFinset t \ C₁).card := by
    intro t g hg
    dsimp only
    set outC := (List.finRange K.n).filterMap g
    have hNodup : outC.Nodup := by
      refine (List.nodup_finRange K.n).filterMap ?_
      intro w₁ w₂ x h₁ h₂
      rw [Option.mem_def, hg] at h₁ h₂
      exact h₁.2.symm.trans h₂.2
    have hMem : ∀ x : {w : Fin K.n // w ∉ C₁}, x ∈ outC ↔ x.1 ∈ zhTetFinset t := by
      intro x
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw⟩
        obtain ⟨hwt, hxw⟩ := (hg w x).mp hw
        rwa [hxw]
      · intro hxt
        exact ⟨x.1, List.mem_finRange x.1, (hg x.1 x).mpr ⟨hxt, rfl⟩⟩
    have hImg : outC.toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hMem, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hxt, rfl⟩
        exact ⟨hxt, x.2⟩
      · rintro ⟨hwt, hw_not⟩
        exact ⟨⟨w, hw_not⟩, hwt, rfl⟩
    have hLen : outC.length = (zhTetFinset t \ C₁).card := by
      rw [← hImg, Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hNodup]
    exact ⟨hNodup, hMem, hLen⟩

  let p_in (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : Fin C₁.card → Bool :=
    letI := Classical.propDecidable
    fun i => decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t)
  let g_out (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) :
      Fin K.n → Option {w : Fin K.n // w ∉ C₁} :=
    letI := Classical.propDecidable
    fun w => if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none

  have hInC_exact : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      let inC := (List.finRange C₁.card).filter (p_in t)
      inC.Nodup ∧
      List.Pairwise (· < ·) inC ∧
      (∀ i : Fin C₁.card, i ∈ inC ↔ vOf i ∈ zhTetFinset t) ∧
      inC.length = (zhTetFinset t ∩ C₁).card := by
    intro t
    refine hInC_spec t (p_in t) (fun i => ?_)
    dsimp only [p_in, vOf]
    simp only [decide_eq_true_eq]

  have hOutC_exact : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      let outC := (List.finRange K.n).filterMap (g_out t)
      outC.Nodup ∧
      (∀ x : {w : Fin K.n // w ∉ C₁}, x ∈ outC ↔ x.1 ∈ zhTetFinset t) ∧
      outC.length = (zhTetFinset t \ C₁).card := by
    intro t
    refine hOutC_spec t (g_out t) (fun w x => ?_)
    dsimp only [g_out]
    by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
    · rw [dif_pos hw]
      exact ⟨fun h => by injection h with hx; exact ⟨hw.1, (congrArg Subtype.val hx).symm⟩,
             fun ⟨_, hxw⟩ => congrArg some (Subtype.ext hxw.symm)⟩
    · rw [dif_neg hw]
      constructor
      · intro h
        nomatch h
      · rintro ⟨hwt, hxw⟩
        exact False.elim (hw ⟨hwt, hxw ▸ x.2⟩)

  
  obtain ⟨hFC1_K, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, _, _, _, _, _, _, _, _⟩ := hState
  obtain ⟨hKTetsNe, hKTetsMapNodup, hKTetCard4, hKVertCover, _⟩ := hFC1_K
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, hTpos_raw, _, _,
    hFullE, hFullF, _, _⟩ := hSel
  obtain ⟨hOri2, hNodup2, _, _, hCorner, _, hRefCh⟩ := hRef
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))

  have hNotSubC1 : ∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ C₁) :=
    fun t ht hSub => hNoSubX0 t ht (hSub.trans hC1_sub_X0)

  have hCt_le3 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht
    have hle4 : (zhTetFinset t ∩ C₁).card ≤ 4 :=
      (hKTetCard4 t ht) ▸ Finset.card_le_card Finset.inter_subset_left
    by_contra hgt
    have heq4 : (zhTetFinset t ∩ C₁).card = 4 := by omega
    have hEqSet : zhTetFinset t ∩ C₁ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hKTetCard4 t ht, heq4])
    exact hNotSubC1 t ht (Finset.inter_eq_left.mp hEqSet)

  have hEdgeOri : ∀ t ∈ K.tets, ∀ a b : Fin C₁.card,
      a < b → vOf a ∈ zhTetFinset t → vOf b ∈ zhTetFinset t →
      (a, b) ∈ combDirEdges tris_ori := by
    intro t ht a b hab ha hb
    have hab_ne : a ≠ b := ne_of_lt hab
    have hv_ne : vOf a ≠ vOf b := hVOfInj.ne hab_ne
    let e : Finset (Fin K.n) := {vOf a, vOf b}
    have he_card : e.card = 2 := Finset.card_pair hv_ne
    have he_subC1 : e ⊆ C₁ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hVOfMem a
      · rw [Finset.mem_singleton.mp hw']; exact hVOfMem b
    have he_subT : e ⊆ zhTetFinset t := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ha
      · rw [Finset.mem_singleton.mp hw']; exact hb
    have he_edges : e ∈ surf2Edges K.n F₁ := hFullE e he_card he_subC1 ⟨t, ht, he_subT⟩
    rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f, hf_F1, he_sub_f⟩
    rcases (hF1_iff f).mp hf_F1 with ⟨σ, hσ_mem, hf_eq⟩
    have ha_in : a ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
      have hva : vOf a ∈ f := he_sub_f (by simp [e])
      rw [hf_eq] at hva
      simp only [Finset.mem_insert, Finset.mem_singleton] at hva ⊢
      rcases hva with h | h | h
      · exact Or.inl (hVOfInj h)
      · exact Or.inr (Or.inl (hVOfInj h))
      · exact Or.inr (Or.inr (hVOfInj h))
    have hb_in : b ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
      have hvb : vOf b ∈ f := he_sub_f (by simp [e])
      rw [hf_eq] at hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvb ⊢
      rcases hvb with h | h | h
      · exact Or.inl (hVOfInj h)
      · exact Or.inr (Or.inl (hVOfInj h))
      · exact Or.inr (Or.inr (hVOfInj h))
    have hSymm : ∀ p ∈ combDirEdges tris_ori, (p.2, p.1) ∈ combDirEdges tris_ori :=
      hOri1.2.2.2.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
    rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact hSymm (σ.2.2, σ.1) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact hSymm (σ.1, σ.2.1) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact False.elim (hab_ne rfl)
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
    · exact hSymm (σ.2.1, σ.2.2) (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact False.elim (hab_ne rfl)

  have hFaceOri : ∀ t ∈ K.tets, ∀ i₀ i₁ i₂ : Fin C₁.card,
      i₀ < i₁ → i₁ < i₂ →
      vOf i₀ ∈ zhTetFinset t → vOf i₁ ∈ zhTetFinset t → vOf i₂ ∈ zhTetFinset t →
      ∃ σ ∈ tris_ori, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t ht i₀ i₁ i₂ h01 h12 hi0 hi1 hi2
    let s₀ : Finset (Fin C₁.card) := {i₀, i₁, i₂}
    have hs₀_card : s₀.card = 3 := by
      have h0_not : i₀ ∉ ({i₁, i₂} : Finset (Fin C₁.card)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair (ne_of_lt h12)]
    let f : Finset (Fin K.n) := s₀.image vOf
    have hf_card : f.card = 3 := by
      rw [Finset.card_image_of_injective _ hVOfInj, hs₀_card]
    have hf_subC1 : f ⊆ C₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact hVOfMem i
    have hf_subT : f ⊆ zhTetFinset t := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi_s, rfl⟩
      simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hi_s
      rcases hi_s with rfl | rfl | rfl
      · exact hi0
      · exact hi1
      · exact hi2
    have hf_F1 : f ∈ F₁ := hFullF f hf_card hf_subC1 ⟨t, ht, hf_subT⟩
    rcases (hF1_iff f).mp hf_F1 with ⟨σ, hσ_mem, hf_eq⟩
    have hf_eq' : s₀.image vOf = (dTriFinset σ).image vOf := by
      change f = (dTriFinset σ).image vOf
      rw [hf_eq]
      simp [dTriFinset, vOf]
    exact ⟨σ, hσ_mem, (Finset.image_injective hVOfInj hf_eq').symm⟩

  
  let cornerOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hCorner i).exists
  have hCornerEq : ∀ i : Fin C₁.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => Classical.choose_spec (hCorner i).exists
  have hCornerUniq : ∀ (i : Fin C₁.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (hCorner i).unique hu (hCornerEq i)
  have hCornerInj : Function.Injective cornerOf := by
    intro i₁ i₂ hEq
    by_contra hne
    have hFunEq : (Pi.single i₁ (1 : ℝ) : Fin C₁.card → ℝ) = Pi.single i₂ 1 := by
      rw [← hCornerEq i₁, hEq, hCornerEq i₂]
    have hVal := congrFun hFunEq i₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hVal
    exact one_ne_zero hVal

  let mapV : Fin K.n → Fin (N_out + N₂) := fun v =>
    if hv : v ∈ C₁ then vMap (cornerOf (C₁.equivFin ⟨v, hv⟩)) else emb_out ⟨v, hv⟩
  have hMapV_out : ∀ x : {w : Fin K.n // w ∉ C₁}, mapV x.1 = emb_out x :=
    fun x => dif_neg x.2
  have hMapV_in : ∀ v : Fin K.n, mapV v ∈ C'₁ ↔ v ∈ C₁ := by
    intro v
    by_cases hv : v ∈ C₁
    · simp only [mapV, dif_pos hv, hv, iff_true]
      exact hVMapInC' _
    · simp only [mapV, dif_neg hv, hv, iff_false]
      exact hEmbNotInC' ⟨v, hv⟩
  have hMapV_inj : Function.Injective mapV := by
    intro v₁ v₂ hEq
    have hiff : v₁ ∈ C₁ ↔ v₂ ∈ C₁ := by
      rw [← hMapV_in v₁, hEq, hMapV_in v₂]
    by_cases hv₁ : v₁ ∈ C₁
    · have hv₂ : v₂ ∈ C₁ := hiff.mp hv₁
      simp only [mapV, dif_pos hv₁, dif_pos hv₂] at hEq
      have h1 := hCornerInj (hVMapInj hEq)
      exact congrArg Subtype.val (C₁.equivFin.injective h1)
    · have hv₂ : v₂ ∉ C₁ := fun h => hv₁ (hiff.mpr h)
      simp only [mapV, dif_neg hv₁, dif_neg hv₂] at hEq
      exact congrArg Subtype.val (hEmbInj hEq)
  have hInstFin : ∀ (m : ℕ),
      (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _

  have hItePos : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : P) (x y : α),
      @ite α P inst x y = x := by
    intro α P inst h x y
    cases inst with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hIteNeg : ∀ {α : Type} {P : Prop} {inst : Decidable P} (h : ¬ P) (x y : α),
      @ite α P inst x y = y := by
    intro α P inst h x y
    cases inst with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)

  have hMapVOpt : ∀ v : Fin K.n, fc1tpzMapVOpt C₁ N₂ ι_surf v = some (mapV v) := by
    intro v
    unfold fc1tpzMapVOpt
    by_cases hv : v ∈ C₁
    · rw [dif_pos hv]
      dsimp only [mapV]
      rw [dif_pos hv]
      let i := C₁.equivFin ⟨v, hv⟩
      generalize h_find : List.find? _ (List.finRange N₂) = opt_u
      cases opt_u with
      | none =>
          have hnone := List.find?_eq_none.mp h_find (cornerOf i) (List.mem_finRange _)
          simp only [decide_eq_true_eq] at hnone
          rw [hInstFin N₂, hInstFin C₁.card] at hnone
          exact False.elim (hnone (hCornerEq i))
      | some u' =>
          have h_some := List.find?_some h_find
          simp only [decide_eq_true_eq] at h_some
          rw [hInstFin N₂, hInstFin C₁.card] at h_some
          exact congrArg (fun u => some (vMap u)) (hCornerUniq i u' h_some)
    · rw [dif_neg hv]
      dsimp only [mapV]
      rw [dif_neg hv]

  have hArm01 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 1 →
      emitTet t = [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] ∧
      ∀ t' ∈ emitTet t,
        zhTetFinset t' = (zhTetFinset t).image mapV ∧
        (zhTetFinset t').card = 4 ∧
        (zhTetFinset t' ∩ C'₁).card = (zhTetFinset t ∩ C₁).card ∧
        (∀ x : {w : Fin K.n // w ∉ C₁}, x.1 ∈ zhTetFinset t ↔ emb_out x ∈ zhTetFinset t') := by
    intro t ht hct
    have hEqEmit : emitTet t = [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)] := by
      dsimp only [emitTet]
      unfold fc1tpzEmitTet
      dsimp only
      generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC
      generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC
      obtain ⟨_, _, _, hInLen⟩ := hInC_exact t
      obtain ⟨_, _, hOutLen⟩ := hOutC_exact t
      rw [h_in] at hInLen
      rw [h_out] at hOutLen
      have hSum4 : inC.length + outC.length = 4 := by
        rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
      have hInLe1 : inC.length ≤ 1 := by omega
      rcases (by omega : inC.length = 0 ∨ inC.length = 1) with h0 | h1
      · have hOut4 : outC.length = 4 := by omega
        rcases inC with _ | ⟨_, _⟩
        · rcases outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩
          any_goals simp at hOut4
          dsimp only
          rw [hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2]
        · simp at h0
      · have hOut3 : outC.length = 3 := by omega
        rcases inC with _ | ⟨a, _ | _⟩
        any_goals simp at h1
        rcases outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
        any_goals simp at hOut3
        dsimp only
        rw [hMapVOpt t.1, hMapVOpt t.2.1, hMapVOpt t.2.2.1, hMapVOpt t.2.2.2]
    refine ⟨hEqEmit, ?_⟩
    intro t' ht'
    rw [hEqEmit, List.mem_singleton] at ht'
    subst ht'
    have hSetEq : zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) =
        (zhTetFinset t).image mapV := by
      ext z
      simp [zhTetFinset]
    have hInterEq : ((zhTetFinset t).image mapV) ∩ C'₁ = (zhTetFinset t ∩ C₁).image mapV := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hvt, rfl⟩, hvc'⟩
        exact ⟨v, ⟨hvt, (hMapV_in v).mp hvc'⟩, rfl⟩
      · rintro ⟨v, ⟨hvt, hvc⟩, rfl⟩
        exact ⟨⟨v, hvt, rfl⟩, (hMapV_in v).mpr hvc⟩
    refine ⟨hSetEq, ?_, ?_, ?_⟩
    · rw [hSetEq, Finset.card_image_of_injective _ hMapV_inj, hKTetCard4 t ht]
    · rw [hSetEq, hInterEq, Finset.card_image_of_injective _ hMapV_inj]
    · intro x
      rw [hSetEq, ← hMapV_out x]
      exact ⟨Finset.mem_image_of_mem mapV, fun hx => by
        rcases Finset.mem_image.mp hx with ⟨v, hvt, hv_eq⟩
        rwa [← hMapV_inj hv_eq]⟩

  
  have hArm2 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card = 2 →
      emitTet t ≠ [] ∧
      ((emitTet t).map zhTetFinset).Nodup ∧
      (∀ t' ∈ emitTet t,
        (zhTetFinset t').card = 4 ∧
        (zhTetFinset t' ∩ C'₁).card = 2 ∧
        (∀ x : {w : Fin K.n // w ∉ C₁}, x.1 ∈ zhTetFinset t ↔ emb_out x ∈ zhTetFinset t') ∧
        (∀ i : Fin C₁.card,
          vOf i ∈ zhTetFinset t ↔
            ∃ u : Fin N₂, vMap u ∈ zhTetFinset t' ∧ 0 < ι_surf (Pi.single u 1) i)) := by
    intro t ht hct
    dsimp only [emitTet]
    unfold fc1tpzEmitTet
    dsimp only
    generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC
    generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC
    obtain ⟨_, hInPair, hInMem, hInLen⟩ := hInC_exact t
    obtain ⟨hOutNodup, hOutMem, hOutLen⟩ := hOutC_exact t
    rw [h_in] at hInPair hInMem hInLen
    rw [h_out] at hOutNodup hOutMem hOutLen
    have hSum4 : inC.length + outC.length = 4 := by
      rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
    have hIn2 : inC.length = 2 := hInLen.trans hct
    have hOut2 : outC.length = 2 := by omega
    rcases inC with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    any_goals simp at hIn2
    rcases outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
    any_goals simp at hOut2
    dsimp only
    have hab : a < b := (List.pairwise_cons.mp hInPair).1 b (by simp)
    have hab_ne : a ≠ b := ne_of_lt hab
    have hxa_ne : x_a ≠ x_b := by
      have h := (List.nodup_cons.mp hOutNodup).1
      simpa using h
    have hva_t : vOf a ∈ zhTetFinset t := (hInMem a).mp (by simp)
    have hvb_t : vOf b ∈ zhTetFinset t := (hInMem b).mp (by simp)
    have hab_dir : (a, b) ∈ combDirEdges tris_ori := hEdgeOri t ht a b hab hva_t hvb_t
    let w₀ :=
      letI := Classical.propDecidable
      if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
    let w₁ :=
      letI := Classical.propDecidable
      if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
    have hw_ne : w₀ ≠ w₁ := by
      dsimp only [w₀, w₁]
      by_cases h_ori : zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) = true
      · rw [hItePos h_ori, hItePos h_ori]
        exact hxa_ne
      · rw [hIteNeg h_ori, hIteNeg h_ori]
        exact hxa_ne.symm
    have hw_iff : ∀ x : {w : Fin K.n // w ∉ C₁}, (x = w₀ ∨ x = w₁) ↔ (x = x_a ∨ x = x_b) := by
      intro x
      dsimp only [w₀, w₁]
      by_cases h_ori : zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) = true
      · rw [hItePos h_ori, hItePos h_ori]
      · rw [hIteNeg h_ori, hIteNeg h_ori]
        exact or_comm
    let ch := fc1tpzChCan tris₂ ι_surf a b
    have hChSpec : 2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
          (u₀, u₁) ∈ combDirEdges tris₂) ∧
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
      have hex_cl : (letI := Classical.propDecidable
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
              (u₀, u₁) ∈ combDirEdges tris₂) ∧
            (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} ↔ u ∈ ch) ∧
            (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
              (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b}) →
              ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
                e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})) := by
        dsimp only
        rw [hInstFin N₂, hInstFin C₁.card]
        exact hRefCh a b hab_dir
      have hEqCh : ch = Classical.choose hex_cl := by
        dsimp only [ch]
        unfold fc1tpzChCan
        exact dif_pos hex_cl
      have hSpec := Classical.choose_spec hex_cl
      dsimp only at hSpec
      rw [← hEqCh] at hSpec
      rwa [hInstFin N₂, hInstFin C₁.card] at hSpec
    obtain ⟨hChLen, hChNodup, _, _, hChMono, hChMem, _⟩ := hChSpec
    let emit_k : Fin (ch.length - 1) → _ := fun k =>
      let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
      let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
      (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
    change (List.finRange (ch.length - 1)).map emit_k ≠ [] ∧
      (((List.finRange (ch.length - 1)).map emit_k).map zhTetFinset).Nodup ∧ _
    have hPerK : ∀ k : Fin (ch.length - 1),
        let hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
        let hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        let u₀ := ch[k.val]'hk0
        let u₁ := ch[k.val + 1]'hk1
        zhTetFinset (emit_k k) ∩ C'₁ = {vMap u₀, vMap u₁} ∧
        (zhTetFinset (emit_k k)).card = 4 ∧
        (zhTetFinset (emit_k k) ∩ C'₁).card = 2 := by
      intro k
      dsimp only
      set hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      set hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
      set u₀ := ch[k.val]'hk0
      set u₁ := ch[k.val + 1]'hk1
      have hu_ne : u₀ ≠ u₁ := by
        intro hEq
        have hIdx : k.val = k.val + 1 := (hChNodup.getElem_inj_iff).mp hEq
        omega
      have hv_ne : vMap u₀ ≠ vMap u₁ := hVMapInj.ne hu_ne
      have hw_emb_ne : emb_out w₀ ≠ emb_out w₁ := hEmbInj.ne hw_ne
      have hInter : zhTetFinset (emit_k k) ∩ C'₁ = {vMap u₀, vMap u₁} := by
        ext z
        simp only [emit_k, zhTetFinset, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hzC'⟩
          · exact False.elim (hEmbNotInC' w₀ hzC')
          · exact False.elim (hEmbNotInC' w₁ hzC')
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVMapInC' u₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hVMapInC' u₁⟩
      have hNot0 : emb_out w₀ ∉ ({emb_out w₁, vMap u₀, vMap u₁} : Finset (Fin (N_out + N₂))) := by
        simp [hw_emb_ne, hEmbNeVMap]
      have hNot1 : emb_out w₁ ∉ ({vMap u₀, vMap u₁} : Finset (Fin (N_out + N₂))) := by
        simp [hEmbNeVMap]
      have hCard4 : (zhTetFinset (emit_k k)).card = 4 := by
        change ({emb_out w₀, emb_out w₁, vMap u₀, vMap u₁} : Finset _).card = 4
        rw [Finset.card_insert_of_notMem hNot0, Finset.card_insert_of_notMem hNot1,
          Finset.card_pair hv_ne]
      exact ⟨hInter, hCard4, by rw [hInter, Finset.card_pair hv_ne]⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hNil
      have hPos : 0 < ch.length - 1 := by omega
      have hMem0 : (⟨0, hPos⟩ : Fin (ch.length - 1)) ∈ List.finRange (ch.length - 1) :=
        List.mem_finRange _
      have hMemMap := List.mem_map_of_mem (f := emit_k) hMem0
      rw [hNil] at hMemMap
      nomatch hMemMap
    · rw [List.map_map]
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro k₁ _ k₂ _ hEqSet
      change zhTetFinset (emit_k k₁) = zhTetFinset (emit_k k₂) at hEqSet
      have hI1 := (hPerK k₁).1
      have hI2 := (hPerK k₂).1
      have hImgEq :
          ({ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)),
            ch[k₁.val + 1]'(Nat.add_lt_of_lt_sub k₁.isLt)} : Finset (Fin N₂)).image vMap =
          ({ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)),
            ch[k₂.val + 1]'(Nat.add_lt_of_lt_sub k₂.isLt)} : Finset (Fin N₂)).image vMap := by
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [← hI1, ← hI2, hEqSet]
      have hPairEq := Finset.image_injective hVMapInj hImgEq
      set hk1_0 : k₁.val < ch.length := Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)
      set hk1_1 : k₁.val + 1 < ch.length := Nat.add_lt_of_lt_sub k₁.isLt
      set hk2_0 : k₂.val < ch.length := Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)
      set hk2_1 : k₂.val + 1 < ch.length := Nat.add_lt_of_lt_sub k₂.isLt
      have hMem1 : ch[k₁.val]'hk1_0 ∈ ({ch[k₂.val]'hk2_0, ch[k₂.val + 1]'hk2_1} : Finset _) := by
        rw [← hPairEq]; simp
      have hMem2 : ch[k₂.val]'hk2_0 ∈ ({ch[k₁.val]'hk1_0, ch[k₁.val + 1]'hk1_1} : Finset _) := by
        rw [hPairEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem1 hMem2
      rcases hMem1 with h10 | h11
      · exact Fin.ext ((hChNodup.getElem_inj_iff).mp h10)
      · rcases hMem2 with h20 | h21
        · exact Fin.ext ((hChNodup.getElem_inj_iff).mp h20.symm)
        · have hm1 := (hChMono k₁.val hk1_1).1
          have hm2 := (hChMono k₂.val hk2_1).1
          rw [h11, ← h21] at hm1
          linarith
    · intro t' ht'
      change t' ∈ (List.finRange (ch.length - 1)).map emit_k at ht'
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      obtain ⟨_, hCard4, hCard2⟩ := hPerK k
      set hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      set hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
      set u₀ := ch[k.val]'hk0
      set u₁ := ch[k.val + 1]'hk1
      refine ⟨hCard4, hCard2, ?_, ?_⟩
      · intro x
        have hx_t : x.1 ∈ zhTetFinset t ↔ (x = x_a ∨ x = x_b) := by
          rw [← hOutMem x]
          simp
        rw [hx_t, ← hw_iff x]
        simp only [emit_k, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hEmbInj.eq_iff]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hEmbNeVMap x u₀ h)
          · exact False.elim (hEmbNeVMap x u₁ h)
      · intro i
        have hi_t : vOf i ∈ zhTetFinset t ↔ (i = a ∨ i = b) := by
          rw [← hInMem i]
          simp
        rw [hi_t]
        have hu₀_mem : u₀ ∈ ch := List.getElem_mem hk0
        have hu₁_mem : u₁ ∈ ch := List.getElem_mem hk1
        obtain ⟨hp₀_nn, hp₀_sum, hp₀_supp⟩ := (hChMem u₀).mpr hu₀_mem
        obtain ⟨hp₁_nn, hp₁_sum, hp₁_supp⟩ := (hChMem u₁).mpr hu₁_mem
        set p₀ := ι_surf (Pi.single u₀ 1)
        set p₁ := ι_surf (Pi.single u₁ 1)
        have hp₀_ab : p₀ a + p₀ b = 1 := by
          rw [← Finset.sum_pair hab_ne,
            Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp₀_supp j hj), hp₀_sum]
        have hp₁_ab : p₁ a + p₁ b = 1 := by
          rw [← Finset.sum_pair hab_ne,
            Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp₁_supp j hj), hp₁_sum]
        have hLtB : p₀ b < p₁ b := (hChMono k.val hk1).1
        have hvMap_mem : ∀ u : Fin N₂, vMap u ∈ zhTetFinset (emit_k k) ↔ (u = u₀ ∨ u = u₁) := by
          intro u
          simp only [emit_k, zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
            hVMapInj.eq_iff]
          constructor
          · rintro (h | h | h | h)
            · exact False.elim (hEmbNeVMap w₀ u h.symm)
            · exact False.elim (hEmbNeVMap w₁ u h.symm)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        constructor
        · rintro (hia | hib)
          · refine ⟨u₀, (hvMap_mem u₀).mpr (Or.inl rfl), ?_⟩
            rw [hia]
            change 0 < p₀ a
            have h1a : 0 ≤ p₁ a := hp₁_nn a
            linarith
          · refine ⟨u₁, (hvMap_mem u₁).mpr (Or.inr rfl), ?_⟩
            rw [hib]
            change 0 < p₁ b
            have h0b : 0 ≤ p₀ b := hp₀_nn b
            linarith
        · rintro ⟨u, hu_tet, hu_pos⟩
          rcases (hvMap_mem u).mp hu_tet with rfl | rfl
          · by_contra h_not
            have h_not_mem : i ∉ ({a, b} : Finset (Fin C₁.card)) := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using h_not
            have hz := hp₀_supp i h_not_mem
            linarith
          · by_contra h_not
            have h_not_mem : i ∉ ({a, b} : Finset (Fin C₁.card)) := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using h_not
            have hz := hp₁_supp i h_not_mem
            linarith

  
  have hArm3_full : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card = 3 →
      emitTet t ≠ [] ∧
      ((emitTet t).map zhTetFinset).Nodup ∧
      (∀ t' ∈ emitTet t,
        (zhTetFinset t').card = 4 ∧
        (zhTetFinset t' ∩ C'₁).card = 3 ∧
        (∀ x : {w : Fin K.n // w ∉ C₁}, x.1 ∈ zhTetFinset t ↔ emb_out x ∈ zhTetFinset t') ∧
        (∃ σ ∈ tris_ori, ∃ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
          (∀ i : Fin C₁.card, vOf i ∈ zhTetFinset t ↔ i ∈ dTriFinset σ) ∧
          zhTetFinset t' ∩ C'₁ = (dTriFinset τ).image vMap)) ∧
      (∀ σ ∈ tris_ori,
        (∀ i : Fin C₁.card, vOf i ∈ zhTetFinset t ↔ i ∈ dTriFinset σ) →
        ∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
          ∃ t' ∈ emitTet t, (dTriFinset τ).image vMap ⊆ zhTetFinset t') := by
    intro t ht hct
    dsimp only [emitTet]
    unfold fc1tpzEmitTet
    dsimp only
    generalize h_in : (List.finRange C₁.card).filter (p_in t) = inC
    generalize h_out : (List.finRange K.n).filterMap (g_out t) = outC
    obtain ⟨_, hInPair, hInMem, hInLen⟩ := hInC_exact t
    obtain ⟨_, hOutMem, hOutLen⟩ := hOutC_exact t
    rw [h_in] at hInPair hInMem hInLen
    rw [h_out] at hOutMem hOutLen
    have hSum4 : inC.length + outC.length = 4 := by
      rw [hInLen, hOutLen, Finset.card_inter_add_card_sdiff, hKTetCard4 t ht]
    have hIn3 : inC.length = 3 := hInLen.trans hct
    have hOut1 : outC.length = 1 := by omega
    rcases inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
    any_goals simp at hIn3
    rcases outC with _ | ⟨w, _ | _⟩
    any_goals simp at hOut1
    dsimp only
    have h01 : i₀ < i₁ := (List.pairwise_cons.mp hInPair).1 i₁ (by simp)
    have h12 : i₁ < i₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hInPair).2).1 i₂ (by simp)
    obtain ⟨σ₀, hσ₀_mem, hσ₀_set⟩ := hFaceOri t ht i₀ i₁ i₂ h01 h12
      ((hInMem i₀).mp (by simp)) ((hInMem i₁).mp (by simp)) ((hInMem i₂).mp (by simp))
    generalize h_find : List.find? _ tris_ori = opt_σ
    cases opt_σ with
    | none =>
        have hnone := List.find?_eq_none.mp h_find σ₀ hσ₀_mem
        simp only [decide_eq_true_eq] at hnone
        rw [hInstFin C₁.card] at hnone
        exact False.elim (hnone hσ₀_set)
    | some σ =>
        dsimp only
        have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some h_find
        have h_some := List.find?_some h_find
        have hσ_set : dTriFinset σ = {i₀, i₁, i₂} := by
          simp only [decide_eq_true_eq] at h_some
          rwa [hInstFin C₁.card] at h_some
        let P_σ := fc1tpPatchTris σ tris₂ ι_surf
        let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
        let f_emit : CombTri N₂ → _ := fun τ =>
          letI := Classical.propDecidable
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        change P_σ.map f_emit ≠ [] ∧ ((P_σ.map f_emit).map zhTetFinset).Nodup ∧ _
        have hSubP : List.Sublist P_σ tris₂ := by
          dsimp only [P_σ]
          unfold fc1tpPatchTris
          exact List.filter_sublist
        have hSetFEmit : ∀ τ : CombTri N₂,
            zhTetFinset (f_emit τ) = insert (emb_out w) ((dTriFinset τ).image vMap) := by
          intro τ
          dsimp only [f_emit]
          by_cases h_pos : posOri = true
          · rw [hItePos h_pos]
            ext z; simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton]
          · rw [hIteNeg h_pos]
            ext z; simp only [zhTetFinset, dTriFinset, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton]; tauto
        have hInterIns : ∀ s : Finset (Fin N₂),
            (insert (emb_out w) (s.image vMap)) ∩ C'₁ = s.image vMap := by
          intro s
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨rfl | ⟨u, hu, rfl⟩, hzC'⟩
            · exact False.elim (hEmbNotInC' w hzC')
            · exact ⟨u, hu, rfl⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨Or.inr ⟨u, hu, rfl⟩, hVMapInC' u⟩
        have hInIff : ∀ i : Fin C₁.card, vOf i ∈ zhTetFinset t ↔ i ∈ dTriFinset σ := by
          intro i
          rw [← hInMem i, hσ_set]
          simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hPne : P_σ ≠ [] := (hPatch.2.1 σ hσ_mem).1
          obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil _ hPne
          intro hNil
          have hm := List.mem_map_of_mem (f := f_emit) hτ₀
          rw [hNil] at hm
          nomatch hm
        · have hPNodup : (P_σ.map dTriFinset).Nodup := (hSubP.map dTriFinset).nodup hNodup2
          have hMapEq : (P_σ.map f_emit).map zhTetFinset =
              (P_σ.map dTriFinset).map (fun s => insert (emb_out w) (s.image vMap)) := by
            rw [List.map_map, List.map_map]
            exact List.map_congr_left (fun τ _ => hSetFEmit τ)
          rw [hMapEq]
          refine List.Nodup.map (fun s₁ s₂ hEq => ?_) hPNodup
          have hImgEq : s₁.image vMap = s₂.image vMap := by
            rw [← hInterIns s₁, ← hInterIns s₂, hEq]
          exact Finset.image_injective hVMapInj hImgEq
        · intro t' ht'
          rcases List.mem_map.mp ht' with ⟨τ, hτ_P, rfl⟩
          have hτ_mem : τ ∈ tris₂ := hSubP.subset hτ_P
          obtain ⟨h12_τ, h23_τ, h31_τ⟩ := hOri2.2.2.2.1 τ hτ_mem
          have hCardτ : (dTriFinset τ).card = 3 := by
            dsimp only [dTriFinset]
            have hNot1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin N₂)) := by
              simp [h12_τ, h31_τ.symm]
            rw [Finset.card_insert_of_notMem hNot1, Finset.card_pair h23_τ]
          have hNotW : emb_out w ∉ (dTriFinset τ).image vMap := by
            intro hIn
            exact hEmbNotInC' w (Finset.image_subset_iff.mpr (fun u _ => hVMapInC' u) hIn)
          refine ⟨?_, ?_, ?_, ⟨σ, hσ_mem, τ, hτ_P, hInIff, ?_⟩⟩
          · rw [hSetFEmit τ, Finset.card_insert_of_notMem hNotW,
              Finset.card_image_of_injective _ hVMapInj, hCardτ]
          · rw [hSetFEmit τ, hInterIns, Finset.card_image_of_injective _ hVMapInj, hCardτ]
          · intro x
            have hx_t : x.1 ∈ zhTetFinset t ↔ x = w := by
              rw [← hOutMem x]; simp
            rw [hx_t, hSetFEmit τ]
            simp only [Finset.mem_insert, Finset.mem_image, hEmbInj.eq_iff]
            exact ⟨fun h => Or.inl h, fun h => by
              rcases h with hEq | ⟨u, _, hu_eq⟩
              · exact hEq
              · exact False.elim (hEmbNeVMap x u hu_eq.symm)⟩
          · rw [hSetFEmit τ, hInterIns]
        · intro σ' hσ'_mem hInIff' τ hτ_P'
          have hTriEq : dTriFinset σ' = dTriFinset σ := by
            ext i
            rw [← hInIff' i, hInIff i]
          have hσ'_eq : σ' = σ :=
            (List.nodup_map_iff_inj_on hOri1.2.2.1).mp hNodup1 σ' hσ'_mem σ hσ_mem hTriEq
          subst hσ'_eq
          exact ⟨f_emit τ, List.mem_map_of_mem hτ_P',
            (hSetFEmit τ).symm ▸ Finset.subset_insert _ _⟩

  have hVMapCover : ∀ u : Fin N₂, ∃ t ∈ K.tets, ∃ t' ∈ emitTet t, vMap u ∈ zhTetFinset t' := by
    intro u
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hOri2.2.2.2.2.2.2.1 u
    have hArrowsLen : 3 ≤ (combLinkArrows tris₂ u).length := by
      rw [hPerm.length_eq, List.length_map, List.length_finRange]
      exact hus_len
    have hArrowsNe : combLinkArrows tris₂ u ≠ [] := by
      intro hNil
      rw [hNil] at hArrowsLen
      simp at hArrowsLen
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hArrowsNe
    rcases List.mem_filterMap.mp hp with ⟨τ, hτ_mem, hτ_eq⟩
    have hu_in_τ : u ∈ dTriFinset τ := by
      dsimp only [dTriFinset]
      by_cases h1 : u = τ.1
      · simp [h1]
      · by_cases h2 : u = τ.2.1
        · simp [h2]
        · by_cases h3 : u = τ.2.2
          · simp [h3]
          · simp [h1, h2, h3] at hτ_eq
    obtain ⟨σ, ⟨hσ_mem, hτ_P⟩, _⟩ := hPatch.1 τ hτ_mem
    obtain ⟨t_pos, ht_pos, hSubF, _, _⟩ := hTpos_raw σ hσ_mem
    have hCardσ : (dTriFinset σ).card = 3 := by
      obtain ⟨h12_σ, h23_σ, h31_σ⟩ := hOri1.2.2.2.1 σ hσ_mem
      dsimp only [dTriFinset]
      have hNot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin C₁.card)) := by
        simp [h12_σ, h31_σ.symm]
      rw [Finset.card_insert_of_notMem hNot1, Finset.card_pair h23_σ]
    have hImgSub : (dTriFinset σ).image vOf ⊆ zhTetFinset t_pos ∩ C₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
      refine Finset.mem_inter.mpr ⟨hSubF ?_, hVOfMem i⟩
      dsimp only [dTriFinset] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hCardGe3 : 3 ≤ (zhTetFinset t_pos ∩ C₁).card := by
      calc 3 = ((dTriFinset σ).image vOf).card := by
            rw [Finset.card_image_of_injective _ hVOfInj, hCardσ]
        _ ≤ (zhTetFinset t_pos ∩ C₁).card := Finset.card_le_card hImgSub
    have hCardLe3 : (zhTetFinset t_pos ∩ C₁).card ≤ 3 := hCt_le3 t_pos ht_pos
    have hCt3_pos : (zhTetFinset t_pos ∩ C₁).card = 3 := by omega
    have hImgEq : (dTriFinset σ).image vOf = zhTetFinset t_pos ∩ C₁ :=
      Finset.eq_of_subset_of_card_le hImgSub
        (by rw [hCt3_pos, Finset.card_image_of_injective _ hVOfInj, hCardσ])
    have hInIff_pos : ∀ i : Fin C₁.card, vOf i ∈ zhTetFinset t_pos ↔ i ∈ dTriFinset σ := by
      intro i
      constructor
      · intro hvi
        have hMemImg : vOf i ∈ (dTriFinset σ).image vOf :=
          hImgEq.symm ▸ Finset.mem_inter.mpr ⟨hvi, hVOfMem i⟩
        rcases Finset.mem_image.mp hMemImg with ⟨j, hj, hj_eq⟩
        rwa [← hVOfInj hj_eq]
      · intro hi
        exact (Finset.mem_inter.mp (hImgEq ▸ Finset.mem_image_of_mem vOf hi)).1
    obtain ⟨t', ht', hSubτ⟩ := (hArm3_full t_pos ht_pos hCt3_pos).2.2.2 σ hσ_mem hInIff_pos τ hτ_P
    exact ⟨t_pos, ht_pos, t', ht', hSubτ (Finset.mem_image_of_mem vMap hu_in_τ)⟩

  
  have hUniform : ∀ t ∈ K.tets,
      emitTet t ≠ [] ∧
      ((emitTet t).map zhTetFinset).Nodup ∧
      ∀ t' ∈ emitTet t,
        (zhTetFinset t').card = 4 ∧
        (zhTetFinset t' ∩ C'₁).card = (zhTetFinset t ∩ C₁).card ∧
        (∀ x : {w : Fin K.n // w ∉ C₁}, x.1 ∈ zhTetFinset t ↔ emb_out x ∈ zhTetFinset t') := by
    intro t ht
    have hle3 := hCt_le3 t ht
    rcases (by omega : (zhTetFinset t ∩ C₁).card ≤ 1 ∨
        (zhTetFinset t ∩ C₁).card = 2 ∨ (zhTetFinset t ∩ C₁).card = 3) with h01 | h2 | h3
    · obtain ⟨hEq, hProps⟩ := hArm01 t ht h01
      refine ⟨by rw [hEq]; simp, by rw [hEq]; exact List.nodup_singleton _, ?_⟩
      intro t' ht'
      obtain ⟨_, hc4, hc_int, hout⟩ := hProps t' ht'
      exact ⟨hc4, hc_int, hout⟩
    · obtain ⟨hne, hnd, hProps⟩ := hArm2 t ht h2
      refine ⟨hne, hnd, fun t' ht' => ?_⟩
      obtain ⟨hc4, hc2, hout, _⟩ := hProps t' ht'
      exact ⟨hc4, hc2.trans h2.symm, hout⟩
    · obtain ⟨hne, hnd, hProps, _⟩ := hArm3_full t ht h3
      refine ⟨hne, hnd, fun t' ht' => ?_⟩
      obtain ⟨hc4, hc3, hout, _⟩ := hProps t' ht'
      exact ⟨hc4, hc3.trans h3.symm, hout⟩

  change K'.tets ≠ [] ∧
    (K'.tets.map zhTetFinset).Nodup ∧
    (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
    (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t')
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    obtain ⟨t_init, ht_init⟩ := List.exists_mem_of_ne_nil _ hKTetsNe
    obtain ⟨t'_init, ht'_init⟩ := List.exists_mem_of_ne_nil _ (hUniform t_init ht_init).1
    intro hNil
    have hMem : t'_init ∈ K'.tets := List.mem_flatMap.mpr ⟨t_init, ht_init, ht'_init⟩
    rw [hNil] at hMem
    nomatch hMem
  · 
    change ((K.tets.flatMap emitTet).map zhTetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t ht => (hUniform t ht).2.1, ?_⟩
    have hKTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hKTetsMapNodup
    have hKTetsInj := (List.nodup_map_iff_inj_on hKTetsNodup).mp hKTetsMapNodup
    refine hKTetsNodup.imp_of_mem ?_
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Function.onFun, List.disjoint_left]
    intro S hS₁ hS₂
    rcases List.mem_map.mp hS₁ with ⟨t'₁, ht'₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t'₂, ht'₂, hSetEq⟩
    have hCard1 := ((hUniform t₁ ht₁).2.2 t'₁ ht'₁).2.1
    have hCard2 := ((hUniform t₂ ht₂).2.2 t'₂ ht'₂).2.1
    have hCtEq : (zhTetFinset t₁ ∩ C₁).card = (zhTetFinset t₂ ∩ C₁).card := by
      rw [← hCard1, ← hCard2, hSetEq]
    have hParentEq : zhTetFinset t₁ = zhTetFinset t₂ := by
      have hle3 := hCt_le3 t₁ ht₁
      rcases (by omega : (zhTetFinset t₁ ∩ C₁).card ≤ 1 ∨
          (zhTetFinset t₁ ∩ C₁).card = 2 ∨ (zhTetFinset t₁ ∩ C₁).card = 3) with h01 | h2 | h3
      · have h01' : (zhTetFinset t₂ ∩ C₁).card ≤ 1 := hCtEq ▸ h01
        have hImg1 := ((hArm01 t₁ ht₁ h01).2 t'₁ ht'₁).1
        have hImg2 := ((hArm01 t₂ ht₂ h01').2 t'₂ ht'₂).1
        exact Finset.image_injective hMapV_inj (hImg1.symm.trans (hSetEq.symm.trans hImg2))
      · have h2' : (zhTetFinset t₂ ∩ C₁).card = 2 := hCtEq.symm.trans h2
        obtain ⟨_, _, hOut1, hIn1⟩ := (hArm2 t₁ ht₁ h2).2.2 t'₁ ht'₁
        obtain ⟨_, _, hOut2, hIn2⟩ := (hArm2 t₂ ht₂ h2').2.2 t'₂ ht'₂
        ext v
        by_cases hv : v ∈ C₁
        · let i := C₁.equivFin ⟨v, hv⟩
          have hvi : vOf i = v := hVOfEquiv v hv
          rw [← hvi, hIn1 i, hIn2 i, hSetEq]
        · let x : {w : Fin K.n // w ∉ C₁} := ⟨v, hv⟩
          change x.1 ∈ zhTetFinset t₁ ↔ x.1 ∈ zhTetFinset t₂
          rw [hOut1 x, hOut2 x, hSetEq]
      · have h3' : (zhTetFinset t₂ ∩ C₁).card = 3 := hCtEq.symm.trans h3
        obtain ⟨_, _, hOut1, ⟨σ₁, hσ₁_mem, τ₁, hτ₁_P, hIn1, hInt1⟩⟩ :=
          (hArm3_full t₁ ht₁ h3).2.2.1 t'₁ ht'₁
        obtain ⟨_, _, hOut2, ⟨σ₂, hσ₂_mem, τ₂, hτ₂_P, hIn2, hInt2⟩⟩ :=
          (hArm3_full t₂ ht₂ h3').2.2.1 t'₂ ht'₂
        have hImgτ : (dTriFinset τ₁).image vMap = (dTriFinset τ₂).image vMap := by
          rw [← hInt1, ← hInt2, hSetEq]
        have hSetτ : dTriFinset τ₁ = dTriFinset τ₂ := Finset.image_injective hVMapInj hImgτ
        have hτ₁_mem : τ₁ ∈ tris₂ := by
          unfold fc1tpPatchTris at hτ₁_P
          exact List.filter_sublist.subset hτ₁_P
        have hτ₂_mem : τ₂ ∈ tris₂ := by
          unfold fc1tpPatchTris at hτ₂_P
          exact List.filter_sublist.subset hτ₂_P
        have hτ_eq : τ₁ = τ₂ :=
          (List.nodup_map_iff_inj_on hOri2.2.2.1).mp hNodup2 τ₁ hτ₁_mem τ₂ hτ₂_mem hSetτ
        subst hτ_eq
        have hσ_eq : σ₁ = σ₂ :=
          (hPatch.1 τ₁ hτ₁_mem).unique ⟨hσ₁_mem, hτ₁_P⟩ ⟨hσ₂_mem, hτ₂_P⟩
        subst hσ_eq
        ext v
        by_cases hv : v ∈ C₁
        · let i := C₁.equivFin ⟨v, hv⟩
          have hvi : vOf i = v := hVOfEquiv v hv
          rw [← hvi, hIn1 i, hIn2 i]
        · let x : {w : Fin K.n // w ∉ C₁} := ⟨v, hv⟩
          change x.1 ∈ zhTetFinset t₁ ↔ x.1 ∈ zhTetFinset t₂
          rw [hOut1 x, hOut2 x, hSetEq]
    exact hne (hKTetsInj t₁ ht₁ t₂ ht₂ hParentEq)
  · 
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_emit⟩
    exact ((hUniform t ht).2.2 t' ht'_emit).1
  · 
    change ∀ v : Fin (N_out + N₂), ∃ t' ∈ K'.tets, v ∈ zhTetFinset t'
    refine Fin.addCases ?_ ?_
    · intro j
      let w_sub := (fc1tpzOutFinset C₁).equivFin.symm j
      let x : {w : Fin K.n // w ∉ C₁} := ⟨w_sub.1, (Finset.mem_sdiff.mp w_sub.2).2⟩
      have hEmbEq : emb_out x = Fin.castAdd N₂ j := by
        dsimp only [emb_out, fc1tpzEmbOut, x]
        congr 1
        have hSubEq : (⟨w_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w_sub.1,
            (Finset.mem_sdiff.mp w_sub.2).2⟩⟩ : ↥(fc1tpzOutFinset C₁)) = w_sub :=
          Subtype.ext rfl
        rw [hSubEq]
        exact (fc1tpzOutFinset C₁).equivFin.apply_symm_apply j
      obtain ⟨t, ht, hx_t⟩ := hKVertCover x.1
      obtain ⟨t', ht'_emit⟩ := List.exists_mem_of_ne_nil _ (hUniform t ht).1
      have hIn_t' : emb_out x ∈ zhTetFinset t' :=
        (((hUniform t ht).2.2 t' ht'_emit).2.2 x).mp hx_t
      rw [hEmbEq] at hIn_t'
      exact ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_emit⟩, hIn_t'⟩
    · intro u
      obtain ⟨t, ht, t', ht'_emit, hu_in⟩ := hVMapCover u
      exact ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'_emit⟩, hu_in⟩

