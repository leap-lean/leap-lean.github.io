import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part22
import Submission.ConwayDiagram.TorusShell.Part24
import Submission.ConwayDiagram.TorusShell.Part25
import Submission.ConwayDiagram.TorusShell.Part26

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_sls_stratified_euler_identity : ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (ℓ_C_of ℓ_A_of ℓ_B_of :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
      (trisOf :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      (let S := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
       csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
         K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf →
       csus_sls_IsPreSurf S →
       annNegTwoChi S = annNegTwoChi K) :=
by
  intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf
    hσ_ori hsgn hBase
  dsimp only
  intro hSys hPre
  rcases hBase with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNodup_K1, hDet_K1, hInj_K1, hImg_K1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hChi_Base⟩
  classical
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
  let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  have hImg_W : K₁.geomMap '' K₁.carrier = W_core := hImg_K1
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let S := starTets.flatMap trisOf
  let V : Finset R3 := (annSurfVerts S).toFinset
  let D : Finset (R3 × R3) := (annDirEdges S).toFinset
  let B : Finset (R3 × R3) := (annBdryEdges S).toFinset
  let E_undir : Finset (Finset R3) := D.image (fun e => ({e.1, e.2} : Finset R3))
  let T_fin : Finset AnnTri3 := S.toFinset
  let edgeMid : Finset R3 → R3 := fun s => (1 / 2 : ℝ) • ∑ x ∈ s, x
  let suppSimp : R3 → Finset (Fin K₁.n) :=
    fun y => Finset.univ.filter (fun u => 0 < csus_baryCoords K₀ y u)
  let mixSimps : ℕ → Finset (Finset (Fin K₁.n)) := fun d =>
    Finset.univ.filter (fun σ =>
      σ.card = d ∧ K₁.isSimplexOf σ ∧ (σ ∩ V_S₁).Nonempty ∧ (σ ∩ L_sgn).Nonempty)
  let Mix₁ := mixSimps 2
  let Mix₂ := mixSimps 3
  let Mix₃ := mixSimps 4
  let Mix := Mix₁ ∪ Mix₂ ∪ Mix₃
  let stratumChi : Finset (Fin K₁.n) → ℤ := fun σ =>
    ((V.filter (fun v => suppSimp v = σ)).card : ℤ) -
    ((E_undir.filter (fun s => suppSimp (edgeMid s) = σ)).card : ℤ) +
    ((T_fin.filter (fun τ => suppSimp τ.1 = σ)).card : ℤ)

  have hSurfVerts_nodup : ∀ L : List AnnTri3, (annSurfVerts L).Nodup := by
    intro L
    unfold annSurfVerts
    letI : DecidableEq R3 := Classical.decEq R3
    exact List.nodup_dedup _

  have hMemSurfVerts : ∀ (v : R3) (L : List AnnTri3),
      v ∈ annSurfVerts L ↔ ∃ τ ∈ L, v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
    intro v L
    unfold annSurfVerts
    letI : DecidableEq R3 := Classical.decEq R3
    rw [List.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨τ, hτ, hv⟩
      exact ⟨τ, hτ, by simpa using hv⟩
    · rintro ⟨τ, hτ, hv⟩
      exact ⟨τ, hτ, by simpa using hv⟩

  
  have hDir_ne : ∀ e ∈ annDirEdges S, e.1 ≠ e.2 := by
    intro e he
    simp only [annDirEdges, List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    have hncol := hPre.2.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · intro hEq
      dsimp only at hEq
      apply hncol
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq, true_or, or_self]
        exact ⟨fun h => h.elim Or.inl id, Or.inr⟩
      rw [hSet]
      exact collinear_pair ℝ t.2.1 t.2.2
    · intro hEq
      dsimp only at hEq
      apply hncol
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq, or_self]
      rw [hSet]
      exact collinear_pair ℝ t.1 t.2.2
    · intro hEq
      dsimp only at hEq
      apply hncol
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq]
        exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr Or.inl),
          fun h => h.elim Or.inl (Or.inr ∘ Or.inl)⟩
      rw [hSet]
      exact collinear_pair ℝ t.1 t.2.1

  have hEuler_S : annNegTwoChi S =
      (-2 : ℤ) * ((V.card : ℤ) - (E_undir.card : ℤ) + (T_fin.card : ℤ)) := by
    have hV_nodup : (annSurfVerts S).Nodup := hSurfVerts_nodup S
    have hV_card : V.card = (annSurfVerts S).length :=
      List.toFinset_card_of_nodup hV_nodup
    have hT_card : T_fin.card = S.length :=
      List.toFinset_card_of_nodup hPre.1
    have hD_len : (annDirEdges S).length = 3 * S.length := by
      have haux : ∀ L : List AnnTri3, (annDirEdges L).length = 3 * L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons t ts ih =>
            simp only [annDirEdges, List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil] at ih ⊢
            omega
      exact haux S
    have hD_card : D.card = 3 * S.length :=
      (List.toFinset_card_of_nodup hPre.2.1).trans hD_len
    have hB_nodup : (annBdryEdges S).Nodup :=
      hPre.2.1.filter _
    have hB_card : B.card = (annBdryEdges S).length :=
      List.toFinset_card_of_nodup hB_nodup
    have hMem_B : ∀ e : R3 × R3, e ∈ B ↔ e ∈ D ∧ (e.2, e.1) ∉ D := by
      intro e
      simp only [B, D, annBdryEdges, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    let U : Finset (R3 × R3) := D ∪ B.image Prod.swap
    have hDisj_DB : Disjoint D (B.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro x hxD hxBs
      rcases Finset.mem_image.mp hxBs with ⟨e, heB, rfl⟩
      exact ((hMem_B e).mp heB).2 hxD
    have hU_card1 : U.card = D.card + B.card := by
      rw [Finset.card_union_of_disjoint hDisj_DB,
        Finset.card_image_of_injective B Prod.swap_injective]
    have hMem_U : ∀ x : R3 × R3, x ∈ U ↔ x ∈ D ∨ (x.2, x.1) ∈ D := by
      intro x
      simp only [U, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hx | ⟨e, heB, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ((hMem_B e).mp heB).1
      · intro hx
        by_cases hxD : x ∈ D
        · exact Or.inl hxD
        · rcases hx with hx' | hx_sw
          · exact absurd hx' hxD
          · exact Or.inr ⟨(x.2, x.1), (hMem_B (x.2, x.1)).mpr ⟨hx_sw, hxD⟩, rfl⟩
    let fib : Finset R3 → Finset (R3 × R3) :=
      fun s => U.filter (fun x => ({x.1, x.2} : Finset R3) = s)
    have hU_eq : U = E_undir.biUnion fib := by
      ext x
      simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
      constructor
      · intro hxU
        refine ⟨{x.1, x.2}, ?_, hxU, rfl⟩
        rcases (hMem_U x).mp hxU with hxD | hx_sw
        · exact Finset.mem_image.mpr ⟨x, hxD, rfl⟩
        · rw [Finset.pair_comm]
          exact Finset.mem_image.mpr ⟨(x.2, x.1), hx_sw, rfl⟩
      · rintro ⟨_, _, hxU, _⟩
        exact hxU
    have hFib_disj : (E_undir : Set (Finset R3)).PairwiseDisjoint fib := by
      intro s₁ _ s₂ _ hne
      change Disjoint (fib s₁) (fib s₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hFib_card : ∀ s ∈ E_undir, (fib s).card = 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨e, heD, rfl⟩
      have he_ne : e.1 ≠ e.2 := hDir_ne e (List.mem_toFinset.mp heD)
      have hPair_ne : e ≠ (e.2, e.1) := fun hEq => he_ne (congrArg Prod.fst hEq)
      have hFib_eq : fib {e.1, e.2} = {e, (e.2, e.1)} := by
        ext x
        simp only [fib, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxU, hx_pair⟩
          have hx_ne : x.1 ≠ x.2 := by
            rcases (hMem_U x).mp hxU with hxD | hx_sw
            · exact hDir_ne x (List.mem_toFinset.mp hxD)
            · exact Ne.symm (hDir_ne (x.2, x.1) (List.mem_toFinset.mp hx_sw))
          have hx1 : x.1 ∈ ({e.1, e.2} : Finset R3) := by rw [← hx_pair]; simp
          have hx2 : x.2 ∈ ({e.1, e.2} : Finset R3) := by rw [← hx_pair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hx_ne
          · left; exact Prod.ext h1 h2
          · right; exact Prod.ext h1 h2
          · exact absurd (h1.trans h2.symm) hx_ne
        · rintro (hxe | hxe)
          · rw [hxe]; exact ⟨(hMem_U e).mpr (Or.inl heD), rfl⟩
          · rw [hxe]; exact ⟨(hMem_U (e.2, e.1)).mpr (Or.inr heD), Finset.pair_comm e.2 e.1⟩
      rw [hFib_eq]
      exact Finset.card_pair hPair_ne
    have hU_card2 : U.card = 2 * E_undir.card := by
      rw [hU_eq, Finset.card_biUnion hFib_disj, Finset.sum_congr rfl hFib_card,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hDouble : 3 * S.length + (annBdryEdges S).length = 2 * E_undir.card := by
      omega
    unfold annNegTwoChi
    omega

  
  have hAff0 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x : R3), ℓ x = ℓ.linear x + ℓ 0 := by
    intro ℓ x
    simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd 0 x

  have hAffCombo2 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (p q : R3) (a b : ℝ), a + b = 1 →
      ℓ (a • p + b • q) = a * ℓ p + b * ℓ q := by
    intro ℓ p q a b hab
    rw [hAff0 ℓ (a • p + b • q), hAff0 ℓ p, hAff0 ℓ q, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    linear_combination -(ℓ 0) * hab

  have hAffSum : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) {ι : Type} (σ : Finset ι) (w : ι → ℝ) (p : ι → R3),
      ∑ i ∈ σ, w i = 1 → ℓ (∑ i ∈ σ, w i • p i) = ∑ i ∈ σ, w i * ℓ (p i) := by
    intro ℓ ι σ w p hw
    rw [hAff0 ℓ, map_sum]
    have h1 : ∑ i ∈ σ, ℓ.linear (w i • p i) = ∑ i ∈ σ, w i * ℓ.linear (p i) :=
      Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    have h2 : ∑ i ∈ σ, w i * ℓ (p i) = ∑ i ∈ σ, (w i * ℓ.linear (p i) + w i * ℓ 0) :=
      Finset.sum_congr rfl (fun i _ => by rw [hAff0 ℓ (p i), mul_add])
    rw [h1, h2, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

  have hDisj_VL : Disjoint V_S₁ L_sgn := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    simp only [V_S₁, csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and] at hu0
    simp only [L_sgn, csus_blockVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
    exact hu1.2.2.1 hu0

  have hBaryEq : ∀ {w : Fin K₁.n → ℝ} {y : R3},
      w ∈ K₁.carrier → K₁.geomMap w = y → csus_baryCoords K₀ y = w := by
    intro w y hw hy
    have hex : ∃ w' ∈ K₁.carrier, K₁.geomMap w' = y := ⟨w, hw, hy⟩
    have hdef : csus_baryCoords K₀ y = Classical.choose hex := by
      unfold csus_baryCoords
      exact dif_pos hex
    rw [hdef]
    obtain ⟨hw', hy'⟩ := Classical.choose_spec hex
    exact hInj_K1 hw' hw (hy'.trans hy.symm)

  have hBaryMem : ∀ {y : R3}, y ∈ W_core →
      csus_baryCoords K₀ y ∈ K₁.carrier ∧ K₁.geomMap (csus_baryCoords K₀ y) = y := by
    intro y hy
    rw [← hImg_W] at hy
    rcases hy with ⟨w, hw, rfl⟩
    rw [hBaryEq hw rfl]
    exact ⟨hw, rfl⟩

  have hGeomCombo2 : ∀ (a b : ℝ) (w₁ w₂ : Fin K₁.n → ℝ),
      K₁.geomMap (a • w₁ + b • w₂) = a • K₁.geomMap w₁ + b • K₁.geomMap w₂ := by
    intro a b w₁ w₂
    simp only [CombMan3.geomMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]

  have hTetCard4 : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets → (tetFinset t₁).card = 4 := by
    intro t₁ ht₁
    have hdet := hDet_K1 t₁ ht₁
    have h12 : t₁.1 ≠ t₁.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h13 : t₁.1 ≠ t₁.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h14 : t₁.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h23 : t₁.2.1 ≠ t₁.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h24 : t₁.2.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    have h34 : t₁.2.2.1 ≠ t₁.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; linarith
    unfold tetFinset
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have hTetInj : ∀ {t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets → t₂ ∈ K₁.tets → tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ hEq => List.inj_on_of_nodup_map hNodup_K1 ht₁ ht₂ hEq

  have hStarSubK1 : ∀ {t₁}, t₁ ∈ starTets → t₁ ∈ K₁.tets := by
    intro t₁ ht₁
    exact (List.mem_filter.mp ht₁).1

  have hMemStar : ∀ {t₁}, t₁ ∈ starTets ↔
      t₁ ∈ K₁.tets ∧ (tetFinset t₁ ∩ V_S₁).Nonempty ∧ (tetFinset t₁ ∩ L_sgn).Nonempty := by
    intro t₁
    simp only [starTets, csus_sls_starTets, List.mem_filter, decide_eq_true_eq,
      Finset.Nonempty, Finset.mem_inter]
    rfl

  have hSuppNonempty : ∀ {y : R3}, y ∈ W_core → (suppSimp y).Nonempty := by
    intro y hy
    obtain ⟨⟨_, _, hw⟩, _⟩ := hBaryMem hy
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hzero : ∀ i : Fin K₁.n, csus_baryCoords K₀ y i = 0 := by
      intro i
      have hni : i ∉ suppSimp y := by rw [hEmp]; exact Finset.notMem_empty i
      have hnlt : ¬ (0 < csus_baryCoords K₀ y i) := by
        simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hni
      exact le_antisymm (not_lt.mp hnlt) (hw.1 i)
    have hsum := hw.2.1
    simp only [hzero, Finset.sum_const_zero] at hsum
    norm_num at hsum

  have hHullSimp : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets → ∀ {σ : Finset (Fin K₁.n)}, σ.Nonempty → σ ⊆ tetFinset t₁ →
      ∀ y : R3, y ∈ convexHull ℝ ((σ.image K₁.pos) : Set R3) ↔
        (y ∈ W_core ∧ suppSimp y ⊆ σ) := by
    intro t₁ ht₁ σ hσ_ne hσ_sub y
    constructor
    · intro hy_hull
      let X_σ : Set R3 := K₁.geomMap '' simplexCarrier K₁.n σ
      have hConv_X : Convex ℝ X_σ := by
        rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
        refine ⟨a • w₁ + b • w₂, ⟨?_, ?_, ?_⟩, hGeomCombo2 a b w₁ w₂⟩
        · intro i; exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hw₁.2.1, hw₂.2.1, mul_one, mul_one, hab]
        · intro i hi; simp [hw₁.2.2 i hi, hw₂.2.2 i hi]
      have hSub_X : ((σ.image K₁.pos) : Set R3) ⊆ X_σ := by
        intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨u, hu, rfl⟩
        let δ_u : Fin K₁.n → ℝ := fun i => if i = u then 1 else 0
        refine ⟨δ_u, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i; dsimp [δ_u]; split_ifs <;> norm_num
        · simp [δ_u]
        · intro i hi; dsimp [δ_u]; rw [if_neg (fun h : i = u => hi (h ▸ hu))]
        · simp [CombMan3.geomMap, δ_u]
      have hy_X : y ∈ X_σ := convexHull_min hSub_X hConv_X hy_hull
      rcases hy_X with ⟨w, hw_σ, rfl⟩
      have hw_tet : w ∈ simplexCarrier K₁.n (tetFinset t₁) :=
        ⟨hw_σ.1, hw_σ.2.1, fun i hi => hw_σ.2.2 i (fun h => hi (hσ_sub h))⟩
      have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw_tet⟩
      have hy_core : K₁.geomMap w ∈ W_core := by
        rw [← hImg_W]; exact ⟨w, hw_car, rfl⟩
      refine ⟨hy_core, ?_⟩
      intro u hu
      have hbw : csus_baryCoords K₀ (K₁.geomMap w) = w := hBaryEq hw_car rfl
      have hpos : 0 < w u := by
        have hm : 0 < csus_baryCoords K₀ (K₁.geomMap w) u :=
          (Finset.mem_filter.mp hu).2
        rwa [hbw] at hm
      by_contra hnu
      linarith [hw_σ.2.2 u hnu]
    · rintro ⟨hy_core, hsub⟩
      obtain ⟨⟨t', _, hw_car⟩, hy_eq⟩ := hBaryMem hy_core
      let w := csus_baryCoords K₀ y
      have hw_zero : ∀ i : Fin K₁.n, i ∉ σ → w i = 0 := by
        intro i hi
        have hni : i ∉ suppSimp y := fun hm => hi (hsub hm)
        have hnlt : ¬ (0 < w i) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hni
        exact le_antisymm (not_lt.mp hnlt) (hw_car.1 i)
      have hw_sum : ∑ i ∈ σ, w i = 1 := by
        calc ∑ i ∈ σ, w i = ∑ i : Fin K₁.n, w i :=
              Finset.sum_subset (Finset.subset_univ σ) (fun i _ hi => hw_zero i hi)
          _ = 1 := hw_car.2.1
      have hy_sum : y = ∑ i ∈ σ, w i • K₁.pos i := by
        rw [← hy_eq]
        unfold CombMan3.geomMap
        exact (Finset.sum_subset (Finset.subset_univ σ)
          (fun i _ hi => by change w i • K₁.pos i = 0; rw [hw_zero i hi, zero_smul])).symm
      rw [hy_sum]
      exact (convex_convexHull ℝ ((σ.image K₁.pos) : Set R3)).sum_mem
        (fun i _ => hw_car.1 i) hw_sum
        (fun i hi => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem K₁.pos hi)))

  have hMemDelta : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets →
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ y : R3, y ∈ polyCellSet (tetCell T) ↔ (y ∈ W_core ∧ suppSimp y ⊆ tetFinset t₁) := by
    intro t₁ ht₁ T y
    have hEqSet : (((tetFinset t₁).image K₁.pos) : Set R3) = {T.1, T.2.1, T.2.2.1, T.2.2.2} := by
      ext z
      simp [tetFinset, T]
    rw [(hSys.1 t₁ ht₁).1, ← hEqSet]
    exact hHullSimp ht₁ ⟨t₁.1, by simp [tetFinset]⟩ Finset.Subset.rfl y

  have hMemIntDelta : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets →
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔ suppSimp y = tetFinset t₁ := by
    intro t₁ ht₁ T y
    rw [(hSys.1 t₁ ht₁).2.2.1]
    constructor
    · rintro ⟨w, ⟨hw_tet, hw_pos⟩, rfl⟩
      have hw_car : w ∈ K₁.carrier := ⟨t₁, ht₁, hw_tet⟩
      have hbw : csus_baryCoords K₀ ((sdCombMan K₀).geomMap w) = w := hBaryEq hw_car rfl
      ext u
      simp only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and, hbw]
      exact ⟨fun h => by by_contra hnu; linarith [hw_tet.2.2 u hnu], fun h => hw_pos u h⟩
    · intro hEq
      have hy_core : y ∈ W_core := by
        by_contra hnc
        have hex : ¬ ∃ w ∈ K₁.carrier, K₁.geomMap w = y := by
          intro ⟨w, hw, hyw⟩
          apply hnc
          rw [← hImg_W]
          exact ⟨w, hw, hyw⟩
        have hzero : csus_baryCoords K₀ y = 0 := by
          unfold csus_baryCoords
          exact dif_neg hex
        have hmem : t₁.1 ∈ suppSimp y := by rw [hEq]; simp [tetFinset]
        have hpos : 0 < csus_baryCoords K₀ y t₁.1 := (Finset.mem_filter.mp hmem).2
        rw [hzero] at hpos
        norm_num at hpos
      obtain ⟨⟨_, _, hw_car⟩, hy_eq⟩ := hBaryMem hy_core
      refine ⟨csus_baryCoords K₀ y, ⟨⟨hw_car.1, hw_car.2.1, ?_⟩, ?_⟩, hy_eq⟩
      · intro u hu
        have hnu : u ∉ suppSimp y := by rwa [hEq]
        have hnlt : ¬ (0 < csus_baryCoords K₀ y u) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnu
        exact le_antisymm (not_lt.mp hnlt) (hw_car.1 u)
      · intro u hu
        have hmu : u ∈ suppSimp y := by rwa [hEq]
        exact (Finset.mem_filter.mp hmu).2

  have hBaryCombo2 : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets →
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ {x z : R3}, x ∈ polyCellSet (tetCell T) → z ∈ polyCellSet (tetCell T) →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      csus_baryCoords K₀ (a • x + b • z) =
        a • csus_baryCoords K₀ x + b • csus_baryCoords K₀ z := by
    intro t₁ ht₁ T x z hx hz a b ha hb hab
    rw [(hSys.1 t₁ ht₁).2.1] at hx hz
    rcases hx with ⟨wx, hwx, rfl⟩
    rcases hz with ⟨wz, hwz, rfl⟩
    have hwx_car : wx ∈ K₁.carrier := ⟨t₁, ht₁, hwx⟩
    have hwz_car : wz ∈ K₁.carrier := ⟨t₁, ht₁, hwz⟩
    rw [hBaryEq hwx_car rfl, hBaryEq hwz_car rfl]
    have hw_comb : a • wx + b • wz ∈ K₁.carrier := by
      refine ⟨t₁, ht₁, ?_, ?_, ?_⟩
      · intro i; exact add_nonneg (mul_nonneg ha (hwx.1 i)) (mul_nonneg hb (hwz.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hwx.2.1, hwz.2.1, mul_one, mul_one, hab]
      · intro i hi; simp [hwx.2.2 i hi, hwz.2.2 i hi]
    exact hBaryEq hw_comb (hGeomCombo2 a b wx wz)

  have hSuppCombo2 : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets →
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      ∀ {x z : R3}, x ∈ polyCellSet (tetCell T) → z ∈ polyCellSet (tetCell T) →
      ∀ {a b : ℝ}, 0 < a → 0 < b → a + b = 1 →
      suppSimp (a • x + b • z) = suppSimp x ∪ suppSimp z := by
    intro t₁ ht₁ T x z hx hz a b ha hb hab
    have hbx := (hBaryMem ((hMemDelta ht₁ x).mp hx).1).1
    have hbz := (hBaryMem ((hMemDelta ht₁ z).mp hz).1).1
    rcases hbx with ⟨_, _, hwx⟩
    rcases hbz with ⟨_, _, hwz⟩
    have hcomb := hBaryCombo2 ht₁ hx hz (le_of_lt ha) (le_of_lt hb) hab
    ext u
    simp only [suppSimp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      hcomb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hwx0 := hwx.1 u
    have hwz0 := hwz.1 u
    constructor
    · intro hpos
      by_contra hc
      push_neg at hc
      nlinarith
    · rintro (hx_pos | hz_pos) <;> nlinarith

  
  have hSegRoot : ∀ (P Q : R3) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ),
      ℓ_C P = -(1 / 2 : ℝ) →
      ℓ_C Q = (1 / 2 : ℝ) →
      ℓ_B P < 0 →
      3 / 10 ≤ ℓ_A Q - ℓ_A P →
      3 / 10 ≤ ℓ_B Q - ℓ_B P →
      let t_star := min (max (-ℓ_A P / (ℓ_A Q - ℓ_A P)) (-ℓ_B P / (ℓ_B Q - ℓ_B P))) (1 / 2)
      0 < t_star ∧ t_star ≤ 1 / 2 ∧
      ∀ t : ℝ,
        (let y := (1 - t) • P + t • Q
         max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0) ↔ t = t_star := by
    intro P Q ℓ_C ℓ_A ℓ_B hCP hCQ hBP hdA hdB t_star
    let dA := ℓ_A Q - ℓ_A P
    let dB := ℓ_B Q - ℓ_B P
    have hdA_pos : 0 < dA := by dsimp [dA]; linarith
    have hdB_pos : 0 < dB := by dsimp [dB]; linarith
    have hdA_ne : dA ≠ 0 := ne_of_gt hdA_pos
    have hdB_ne : dB ≠ 0 := ne_of_gt hdB_pos
    have hrB_pos : 0 < -ℓ_B P / dB := div_pos (neg_pos.mpr hBP) hdB_pos
    have ht_pos : 0 < t_star :=
      lt_min (lt_of_lt_of_le hrB_pos (le_max_right _ _)) (by norm_num)
    have ht_le : t_star ≤ 1 / 2 := min_le_right _ _
    have hEval : ∀ t : ℝ,
        let y := (1 - t) • P + t • Q
        ℓ_C y = t - 1 / 2 ∧ ℓ_A y = ℓ_A P + t * dA ∧ ℓ_B y = ℓ_B P + t * dB := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · rw [hAffCombo2 ℓ_C P Q (1 - t) t (by ring), hCP, hCQ]; ring
      · rw [hAffCombo2 ℓ_A P Q (1 - t) t (by ring)]; dsimp [dA]; ring
      · rw [hAffCombo2 ℓ_B P Q (1 - t) t (by ring)]; dsimp [dB]; ring
    have hAtStar : max (min (ℓ_A ((1 - t_star) • P + t_star • Q))
        (ℓ_B ((1 - t_star) • P + t_star • Q)))
        (ℓ_C ((1 - t_star) • P + t_star • Q)) = 0 := by
      obtain ⟨heC, heA, heB⟩ := hEval t_star
      rw [heC, heA, heB]
      let mAB := max (-ℓ_A P / dA) (-ℓ_B P / dB)
      change max (min (ℓ_A P + min mAB (1 / 2) * dA) (ℓ_B P + min mAB (1 / 2) * dB))
        (min mAB (1 / 2) - 1 / 2) = 0
      rcases le_or_gt mAB (1 / 2) with hm_le | hm_gt
      · rw [min_eq_left hm_le]
        have hA_ge : 0 ≤ ℓ_A P + mAB * dA := by
          have h1 : -ℓ_A P / dA ≤ mAB := le_max_left _ _
          have h2 : (-ℓ_A P / dA) * dA ≤ mAB * dA := mul_le_mul_of_nonneg_right h1 (le_of_lt hdA_pos)
          rw [div_mul_cancel₀ _ hdA_ne] at h2
          linarith
        have hB_ge : 0 ≤ ℓ_B P + mAB * dB := by
          have h1 : -ℓ_B P / dB ≤ mAB := le_max_right _ _
          have h2 : (-ℓ_B P / dB) * dB ≤ mAB * dB := mul_le_mul_of_nonneg_right h1 (le_of_lt hdB_pos)
          rw [div_mul_cancel₀ _ hdB_ne] at h2
          linarith
        have hMin0 : min (ℓ_A P + mAB * dA) (ℓ_B P + mAB * dB) = 0 := by
          rcases max_choice (-ℓ_A P / dA) (-ℓ_B P / dB) with hmA | hmB
          · have hA0 : ℓ_A P + mAB * dA = 0 := by
              dsimp only [mAB]; rw [hmA, div_mul_cancel₀ _ hdA_ne]; ring
            rw [hA0, min_eq_left hB_ge]
          · have hB0 : ℓ_B P + mAB * dB = 0 := by
              dsimp only [mAB]; rw [hmB, div_mul_cancel₀ _ hdB_ne]; ring
            rw [hB0, min_eq_right hA_ge]
        rw [hMin0, max_eq_left (by linarith)]
      · rw [min_eq_right (le_of_lt hm_gt)]
        have hMin_le : min (ℓ_A P + (1 / 2 : ℝ) * dA) (ℓ_B P + (1 / 2 : ℝ) * dB) ≤ 0 := by
          rcases max_choice (-ℓ_A P / dA) (-ℓ_B P / dB) with hmA | hmB
          · dsimp only [mAB] at hm_gt
            rw [hmA] at hm_gt
            have h2 : (1 / 2 : ℝ) * dA < (-ℓ_A P / dA) * dA := mul_lt_mul_of_pos_right hm_gt hdA_pos
            rw [div_mul_cancel₀ _ hdA_ne] at h2
            exact le_trans (min_le_left _ _) (by linarith)
          · dsimp only [mAB] at hm_gt
            rw [hmB] at hm_gt
            have h2 : (1 / 2 : ℝ) * dB < (-ℓ_B P / dB) * dB := mul_lt_mul_of_pos_right hm_gt hdB_pos
            rw [div_mul_cancel₀ _ hdB_ne] at h2
            exact le_trans (min_le_right _ _) (by linarith)
        rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, max_eq_right hMin_le]
    have hStrictMono : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ →
        max (min (ℓ_A ((1 - t₁) • P + t₁ • Q)) (ℓ_B ((1 - t₁) • P + t₁ • Q)))
          (ℓ_C ((1 - t₁) • P + t₁ • Q)) <
        max (min (ℓ_A ((1 - t₂) • P + t₂ • Q)) (ℓ_B ((1 - t₂) • P + t₂ • Q)))
          (ℓ_C ((1 - t₂) • P + t₂ • Q)) := by
      intro t₁ t₂ hlt
      obtain ⟨hC1, hA1, hB1⟩ := hEval t₁
      obtain ⟨hC2, hA2, hB2⟩ := hEval t₂
      rw [hC1, hA1, hB1, hC2, hA2, hB2]
      have hltC : t₁ - 1 / 2 < t₂ - 1 / 2 := by linarith
      have hltA : ℓ_A P + t₁ * dA < ℓ_A P + t₂ * dA := by nlinarith
      have hltB : ℓ_B P + t₁ * dB < ℓ_B P + t₂ * dB := by nlinarith
      have hltMin : min (ℓ_A P + t₁ * dA) (ℓ_B P + t₁ * dB) <
          min (ℓ_A P + t₂ * dA) (ℓ_B P + t₂ * dB) :=
        lt_min (lt_of_le_of_lt (min_le_left _ _) hltA) (lt_of_le_of_lt (min_le_right _ _) hltB)
      exact max_lt (lt_of_lt_of_le hltMin (le_max_left _ _))
        (lt_of_lt_of_le hltC (le_max_right _ _))
    refine ⟨ht_pos, ht_le, fun t => ⟨fun h0 => ?_, fun hEq => hEq ▸ hAtStar⟩⟩
    rcases lt_trichotomy t t_star with hlt | hEq | hgt
    · exfalso; have := hStrictMono hlt; linarith
    · exact hEq
    · exfalso; have := hStrictMono hgt; linarith

  
  have hSys_det : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      0 < tetDet (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2) :=
    fun {t} ht => (hSys.2.1 t ht).1

  have hDecV0 : ∀ (u : Fin (sdCombMan K₀).n),
      @decide (u ∈ csus_VS1 K₀ V_S₀) (Classical.propDecidable _) = decide (u ∈ V_S₁) :=
    fun u => congrArg (@decide (u ∈ V_S₁)) (Subsingleton.elim _ _)

  have hSys_inL : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ j : Fin 4,
        decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] j ∈ V_S₁) = false →
        ![t.1, t.2.1, t.2.2.1, t.2.2.2] j ∈ L_sgn := by
    intro t ht j hj
    exact (hSys.2.1 t ht).2.2.2.1 j ((hDecV0 _).trans hj)

  have hSys_LC : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ i : Fin 4,
        ℓ_C_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] i)) =
          if decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] i ∈ V_S₁) then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
    intro t ht i
    have h := (hSys.2.1 t ht).2.2.2.2.1 i
    have hIff : ((fun k => @decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] k ∈ csus_VS1 K₀ V_S₀)
        (Classical.propDecidable _)) i = true) ↔
        decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] i ∈ V_S₁) = true := by
      dsimp only; rw [hDecV0]
    have hIte : ∀ {p q : Prop} {dp : Decidable p} {dq : Decidable q}, (p ↔ q) →
        (@ite ℝ p dp (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) = (@ite ℝ q dq (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) := by
      intro p q dp dq hpq
      cases dp with
      | isFalse hp =>
        cases dq with
        | isFalse _ => rfl
        | isTrue hq => exact absurd (hpq.mpr hq) hp
      | isTrue hp =>
        cases dq with
        | isFalse hq => exact absurd (hpq.mp hp) hq
        | isTrue _ => rfl
    fin_cases i <;> exact h.trans (hIte hIff)

  have hSys_LB : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ i : Fin 4,
        decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] i ∈ V_S₁) = true →
        ℓ_B_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] i)) < 0 := by
    intro t ht i hi
    have h := (hSys.2.1 t ht).2.2.2.2.2.1 i ((hDecV0 _).trans hi)
    fin_cases i <;> exact h

  have hSys_slopes : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ i j : Fin 4,
        decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] i ∈ V_S₁) = true →
        decide (![t.1, t.2.1, t.2.2.1, t.2.2.2] j ∈ V_S₁) = false →
        3 / 10 ≤ ℓ_C_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] j)) -
                 ℓ_C_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] i)) ∧
        3 / 10 ≤ ℓ_A_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] j)) -
                 ℓ_A_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] i)) ∧
        3 / 10 ≤ ℓ_B_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] j)) -
                 ℓ_B_of t (K₁.pos (![t.1, t.2.1, t.2.2.1, t.2.2.2] i)) := by
    intro t ht i j hi hj
    have h := (hSys.2.1 t ht).2.2.2.2.2.2.1 i j ((hDecV0 _).trans hi) ((hDecV0 _).trans hj)
    fin_cases i <;> fin_cases j <;> exact h

  have hSys_psi : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ y ∈ polyCellSet (tetCell (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2)),
        (max (min (ℓ_A_of t y) (ℓ_B_of t y)) (ℓ_C_of t y) = 0 ↔ Ψ_K y = 1 / 2) ∧
        (Ψ_K y < 1 → Ψ_K y = max (min (ℓ_A_of t y) (ℓ_B_of t y)) (ℓ_C_of t y) + 1 / 2) :=
    fun {t} ht => (hSys.2.1 t ht).2.2.2.2.2.2.2.2.1

  have hSys_nodup : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      (trisOf t).Nodup :=
    fun {t} ht => (hSys.2.1 t ht).2.2.2.2.2.2.2.2.2.2.1

  have hSys_conf : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      ∀ τ₁ ∈ trisOf t, ∀ τ₂ ∈ trisOf t,
        annTriSet τ₁ ∩ annTriSet τ₂ =
          convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) :=
    fun {t} ht => (hSys.2.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1

  have hSys_carr : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      annSurfCarrier (trisOf t) =
        {y : R3 | y ∈ polyCellSet (tetCell (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2)) ∧
          max (min (ℓ_A_of t y) (ℓ_B_of t y)) (ℓ_C_of t y) = 0} :=
    fun {t} ht => (hSys.2.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  have hSys_T7 : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      let T : Tet3 := (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2)
      let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let idx : Fin 4 → Fin K₁.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      let inV0 : Fin 4 → Bool := fun i => decide (idx i ∈ V_S₁)
      let Δ_T := polyCellSet (tetCell T)
      let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
      let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
      let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
        ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
      ∀ τ ∈ trisOf t,
        τ.1 ∈ interior Δ_T ∧ τ.2.1 ∈ Δ_T ∧ τ.2.2 ∈ Δ_T ∧
        (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
          segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
        0 < (sgn * σ_ori) * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1) := by
    intro t ht T vtx idx inV0 Δ_T V0_fin V1_fin ξ_T τ hτ
    have hraw := (hSys.2.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
    refine ⟨hraw.1, hraw.2.1, hraw.2.2.1, hraw.2.2.2.1, ?_⟩
    have hgoal := hraw.2.2.2.2
    have hXi : ∀ (s0 s1 : Finset (Fin 4)),
        (∀ i, i ∈ s0 ↔ inV0 i = true) →
        (∀ j, j ∈ s1 ↔ inV0 j = false) →
        ((s1.card : ℝ)⁻¹ • ∑ j ∈ s1, vtx j) - ((s0.card : ℝ)⁻¹ • ∑ i ∈ s0, vtx i) = ξ_T := by
      intro s0 s1 hs0 hs1
      have eq0 : s0 = V0_fin := by
        ext i; simp only [V0_fin, Finset.mem_filter, Finset.mem_univ, true_and, hs0]
      have eq1 : s1 = V1_fin := by
        ext j; simp only [V1_fin, Finset.mem_filter, Finset.mem_univ, true_and, hs1]
      dsimp only [ξ_T]; rw [eq0, eq1]
    rw [hXi _ _
      (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, inV0, idx]; rw [hDecV0])
      (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, inV0, idx]; rw [hDecV0])] at hgoal
    exact hgoal

  have hSys_T9 : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}, t ∈ starTets →
      let T : Tet3 := (K₁.pos t.1, K₁.pos t.2.1, K₁.pos t.2.2.1, K₁.pos t.2.2.2)
      let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
      let idx : Fin 4 → Fin K₁.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      let inV0 : Fin 4 → Bool := fun i => decide (idx i ∈ V_S₁)
      ∀ e : R3 × R3, e ∈ annBdryEdges (trisOf t) ↔
        ∃ m : Fin 4,
          (∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
          (∃ j ∈ Finset.univ.erase m, inV0 j = false) ∧
          (let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
           let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
           let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
           let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
             ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
           e.1 ≠ e.2 ∧
           segment ℝ e.1 e.2 ⊆ F_m ∧
           (sgn * σ_ori) * det3Vec (vtx m - e.1) ξ_Fm (e.2 - e.1) < 0 ∧
           csus_sls_IsFaceSliceSeg F_m (ℓ_C_of t) (ℓ_A_of t) (ℓ_B_of t) (segment ℝ e.1 e.2)) := by
    intro t ht T vtx idx inV0 e
    rw [(hSys.2.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e]
    refine exists_congr fun m => ?_
    let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
    let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
    let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
    let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
      ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
    have hMemEr : ∀ {d : DecidableEq (Fin 4)} {k : Fin 4},
        k ∈ @Finset.erase (Fin 4) d Finset.univ m ↔ k ≠ m :=
      fun {d} {k} => by simp only [@Finset.mem_erase _ d, Finset.mem_univ, and_true]
    have hFm : ∀ (im : Finset R3),
        (∀ x, x ∈ im ↔ ∃ k : Fin 4, k ≠ m ∧ vtx k = x) →
        convexHull ℝ (im : Set R3) = F_m := by
      intro im him
      have heq : im = (Finset.univ.erase m).image vtx := by
        ext x; simp only [him, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      dsimp only [F_m]; rw [heq]
    have hXi : ∀ (s0 s1 : Finset (Fin 4)),
        (∀ i, i ∈ s0 ↔ i ≠ m ∧ inV0 i = true) →
        (∀ j, j ∈ s1 ↔ j ≠ m ∧ inV0 j = false) →
        ((s1.card : ℝ)⁻¹ • ∑ j ∈ s1, vtx j) - ((s0.card : ℝ)⁻¹ • ∑ i ∈ s0, vtx i) = ξ_Fm := by
      intro s0 s1 hs0 hs1
      have eq0 : s0 = V0_m := by
        ext i; simp only [V0_m, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hs0]
      have eq1 : s1 = V1_m := by
        ext j; simp only [V1_m, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hs1]
      dsimp only [ξ_Fm]; rw [eq0, eq1]
    constructor
    · rintro ⟨⟨i, hi_er, hi0⟩, ⟨j, hj_er, hj0⟩, hne, hseg, hdet, hslice⟩
      rw [hFm _ (fun x => by simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]; rfl)] at hseg hslice
      rw [hXi _ _
        (fun k => by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, inV0, idx]; rw [hDecV0])
        (fun k => by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, inV0, idx]; rw [hDecV0])] at hdet
      exact ⟨⟨i, hMemEr.mpr (hMemEr.mp hi_er), (hDecV0 _).symm.trans hi0⟩,
        ⟨j, hMemEr.mpr (hMemEr.mp hj_er), (hDecV0 _).symm.trans hj0⟩,
        hne, hseg, hdet, hslice⟩
    · rintro ⟨⟨i, hi_er, hi0⟩, ⟨j, hj_er, hj0⟩, hne, hseg, hdet, hslice⟩
      refine ⟨⟨i, hMemEr.mpr (hMemEr.mp hi_er), (hDecV0 _).trans hi0⟩,
        ⟨j, hMemEr.mpr (hMemEr.mp hj_er), (hDecV0 _).trans hj0⟩,
        hne, ?_, ?_, ?_⟩
      · rw [hFm _ (fun x => by simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]; rfl)]
        exact hseg
      · rw [hXi _ _
          (fun k => by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, inV0, idx]; rw [hDecV0])
          (fun k => by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, inV0, idx]; rw [hDecV0])]
        exact hdet
      · rw [hFm _ (fun x => by simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]; rfl)]
        exact hslice

  
  have hCarrierMix : ∀ {y : R3}, y ∈ annSurfCarrier S → suppSimp y ∈ Mix := by
    intro y hy
    rcases hy with ⟨τ, hτ_S, hy_τ⟩
    rcases List.mem_flatMap.mp hτ_S with ⟨t₁, ht₁_star, hτ_t1⟩
    have ht₁_K1 : t₁ ∈ K₁.tets := hStarSubK1 ht₁_star
    let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
    let inV0 : Fin 4 → Bool := fun i => decide (idx i ∈ V_S₁)
    have hMem_carr : y ∈ annSurfCarrier (trisOf t₁) := ⟨τ, hτ_t1, hy_τ⟩
    rw [hSys_carr ht₁_star] at hMem_carr
    rcases hMem_carr with ⟨hy_Δ, hLmax0⟩
    obtain ⟨hy_core, hσ_sub⟩ := (hMemDelta ht₁_K1 y).mp hy_Δ
    let σ := suppSimp y
    have hσ_ne : σ.Nonempty := hSuppNonempty hy_core
    obtain ⟨⟨_, _, hw_car⟩, hy_eq⟩ := hBaryMem hy_core
    let w := csus_baryCoords K₀ y
    have hw_zero : ∀ u : Fin K₁.n, u ∉ σ → w u = 0 := by
      intro u hu
      have hnlt : ¬ (0 < w u) := by
        simpa only [σ, suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hu
      exact le_antisymm (not_lt.mp hnlt) (hw_car.1 u)
    have hw_sum : ∑ u ∈ σ, w u = 1 := by
      calc ∑ u ∈ σ, w u = ∑ u : Fin K₁.n, w u :=
            Finset.sum_subset (Finset.subset_univ σ) (fun u _ hu => hw_zero u hu)
        _ = 1 := hw_car.2.1
    have hy_sum : y = ∑ u ∈ σ, w u • K₁.pos u := by
      rw [← hy_eq]
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ σ)
        (fun u _ hu => by change w u • K₁.pos u = 0; rw [hw_zero u hu, zero_smul])).symm
    have hIdxOf : ∀ u ∈ σ, ∃ i : Fin 4, idx i = u := by
      intro u hu
      have hu_tet := hσ_sub hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_tet
      rcases hu_tet with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hInter_VS1 : (σ ∩ V_S₁).Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hC_half : ∀ u ∈ σ, ℓ_C_of t₁ (K₁.pos u) = (1 / 2 : ℝ) := by
        intro u hu
        obtain ⟨i, rfl⟩ := hIdxOf u hu
        have hnu : idx i ∉ V_S₁ := fun hm =>
          Finset.notMem_empty (idx i) (hEmp ▸ Finset.mem_inter.mpr ⟨hu, hm⟩)
        have hin0 : inV0 i = false := decide_eq_false hnu
        have hCi := hSys_LC ht₁_star i
        change ℓ_C_of t₁ (K₁.pos (idx i)) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at hCi
        rw [hin0] at hCi
        simpa using hCi
      have hCy : ℓ_C_of t₁ y = 1 / 2 := by
        rw [hy_sum, hAffSum (ℓ_C_of t₁) σ w K₁.pos hw_sum]
        calc ∑ u ∈ σ, w u * ℓ_C_of t₁ (K₁.pos u)
            = ∑ u ∈ σ, w u * (1 / 2 : ℝ) :=
              Finset.sum_congr rfl (fun u hu => by rw [hC_half u hu])
          _ = (∑ u ∈ σ, w u) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = 1 / 2 := by rw [hw_sum, one_mul]
      have hge : ℓ_C_of t₁ y ≤ max (min (ℓ_A_of t₁ y) (ℓ_B_of t₁ y)) (ℓ_C_of t₁ y) :=
        le_max_right _ _
      linarith
    have hInter_Lsgn : (σ ∩ L_sgn).Nonempty := by
      have hnSub : ¬ (σ ⊆ V_S₁) := by
        intro hSub
        have hC_neg : ∀ u ∈ σ, ℓ_C_of t₁ (K₁.pos u) < 0 := by
          intro u hu
          obtain ⟨i, rfl⟩ := hIdxOf u hu
          have hin0 : inV0 i = true := decide_eq_true (hSub hu)
          have hCi := hSys_LC ht₁_star i
          change ℓ_C_of t₁ (K₁.pos (idx i)) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at hCi
          rw [hin0] at hCi
          simp only [↓reduceIte] at hCi
          linarith
        have hB_neg : ∀ u ∈ σ, ℓ_B_of t₁ (K₁.pos u) < 0 := by
          intro u hu
          obtain ⟨i, rfl⟩ := hIdxOf u hu
          have hin0 : inV0 i = true := decide_eq_true (hSub hu)
          exact hSys_LB ht₁_star i hin0
        have hCy_neg : ℓ_C_of t₁ y < 0 := by
          rw [hy_sum, hAffSum (ℓ_C_of t₁) σ w K₁.pos hw_sum]
          exact Finset.sum_neg (fun u hu => mul_neg_of_pos_of_neg
            ((Finset.mem_filter.mp hu).2) (hC_neg u hu)) hσ_ne
        have hBy_neg : ℓ_B_of t₁ y < 0 := by
          rw [hy_sum, hAffSum (ℓ_B_of t₁) σ w K₁.pos hw_sum]
          exact Finset.sum_neg (fun u hu => mul_neg_of_pos_of_neg
            ((Finset.mem_filter.mp hu).2) (hB_neg u hu)) hσ_ne
        have hL_neg : max (min (ℓ_A_of t₁ y) (ℓ_B_of t₁ y)) (ℓ_C_of t₁ y) < 0 :=
          max_lt (lt_of_le_of_lt (min_le_right _ _) hBy_neg) hCy_neg
        linarith
      obtain ⟨u, hu_σ, hnu_VS1⟩ := Finset.not_subset.mp hnSub
      obtain ⟨j, rfl⟩ := hIdxOf u hu_σ
      have hin0 : inV0 j = false := decide_eq_false hnu_VS1
      have hu_L : idx j ∈ L_sgn := hSys_inL ht₁_star j hin0
      exact ⟨idx j, Finset.mem_inter.mpr ⟨hu_σ, hu_L⟩⟩
    obtain ⟨u₀, hu₀⟩ := hInter_VS1
    obtain ⟨u₁, hu₁⟩ := hInter_Lsgn
    have hu01_ne : u₀ ≠ u₁ := fun hEq =>
      Finset.disjoint_left.mp hDisj_VL (Finset.mem_inter.mp hu₀).2
        (hEq ▸ (Finset.mem_inter.mp hu₁).2)
    have h2_le : 2 ≤ σ.card := by
      calc 2 = ({u₀, u₁} : Finset (Fin K₁.n)).card := (Finset.card_pair hu01_ne).symm
        _ ≤ σ.card := Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_inter.mp hu₀).1
            · exact (Finset.mem_inter.mp hu₁).1)
    have h_le4 : σ.card ≤ 4 :=
      (Finset.card_le_card hσ_sub).trans (le_of_eq (hTetCard4 ht₁_K1))
    have hIsSimp : K₁.isSimplexOf σ := ⟨hσ_ne, t₁, ht₁_K1, hσ_sub⟩
    have hCards : σ.card = 2 ∨ σ.card = 3 ∨ σ.card = 4 := by omega
    simp only [Mix, Mix₁, Mix₂, Mix₃, mixSimps, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases hCards with h2 | h3 | h4
    · exact Or.inl (Or.inl ⟨h2, hIsSimp, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩)
    · exact Or.inl (Or.inr ⟨h3, hIsSimp, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩)
    · exact Or.inr ⟨h4, hIsSimp, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩

  have hVertMemTri : ∀ {v : R3} {L : List AnnTri3}, v ∈ annSurfVerts L →
      ∃ τ ∈ L, v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) :=
    fun {v} {L} hv => (hMemSurfVerts v L).mp hv

  have hTriMemVerts : ∀ {τ : AnnTri3} {L : List AnnTri3}, τ ∈ L →
      τ.1 ∈ annSurfVerts L ∧ τ.2.1 ∈ annSurfVerts L ∧ τ.2.2 ∈ annSurfVerts L := by
    intro τ L hτ
    exact ⟨(hMemSurfVerts τ.1 L).mpr ⟨τ, hτ, by simp⟩,
           (hMemSurfVerts τ.2.1 L).mpr ⟨τ, hτ, by simp⟩,
           (hMemSurfVerts τ.2.2 L).mpr ⟨τ, hτ, by simp⟩⟩

  have hV_Mix : ∀ v ∈ V, suppSimp v ∈ Mix := by
    intro v hv
    obtain ⟨τ, hτ, hv_τ⟩ := hVertMemTri (List.mem_toFinset.mp hv)
    exact hCarrierMix ⟨τ, hτ, subset_convexHull ℝ _ hv_τ⟩

  have hEdgeMidPair : ∀ {a b : R3}, a ≠ b →
      edgeMid ({a, b} : Finset R3) = (1 / 2 : ℝ) • (a + b) := by
    intro a b hne
    dsimp only [edgeMid]
    rw [Finset.sum_pair hne]

  have hDirEdgeTri : ∀ {e : R3 × R3} {L : List AnnTri3}, e ∈ annDirEdges L →
      ∃ τ ∈ L, (e = (τ.1, τ.2.1) ∨ e = (τ.2.1, τ.2.2) ∨ e = (τ.2.2, τ.1)) ∧
        e.1 ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∧ e.2 ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
    intro e L he
    simp only [annDirEdges, List.mem_flatMap] at he
    rcases he with ⟨τ, hτ, he_τ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_τ
    refine ⟨τ, hτ, he_τ, ?_⟩
    rcases he_τ with rfl | rfl | rfl <;> simp

  have hE_Mix : ∀ s ∈ E_undir, suppSimp (edgeMid s) ∈ Mix := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, heD, rfl⟩
    have he_dir := List.mem_toFinset.mp heD
    have he_ne := hDir_ne e he_dir
    obtain ⟨τ, hτ_S, _, he1, he2⟩ := hDirEdgeTri he_dir
    rw [hEdgeMidPair he_ne]
    have hmid_mem : (1 / 2 : ℝ) • (e.1 + e.2) ∈ annTriSet τ := by
      rw [show (1 / 2 : ℝ) • (e.1 + e.2) = (1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2 by
        rw [smul_add]]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ he1) (subset_convexHull ℝ _ he2)
        (by norm_num) (by norm_num) (by norm_num)
    exact hCarrierMix ⟨τ, hτ_S, hmid_mem⟩

  have hT_Mix : ∀ τ ∈ T_fin, suppSimp τ.1 ∈ Mix := by
    intro τ hτ
    exact hCarrierMix ⟨τ, List.mem_toFinset.mp hτ, subset_convexHull ℝ _ (by simp)⟩

  
  have hMix1 : ∀ e ∈ Mix₁,
      (E_undir.filter (fun s => suppSimp (edgeMid s) = e)) = ∅ ∧ stratumChi e = 1 := by
    intro e he
    have he_filt : e.card = 2 ∧ K₁.isSimplexOf e ∧ (e ∩ V_S₁).Nonempty ∧ (e ∩ L_sgn).Nonempty := by
      simpa only [Mix₁, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and] using he
    rcases he_filt with ⟨he_card, ⟨_, t₁, ht₁_K1, he_sub⟩, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
    obtain ⟨hu₀_e, hu₀_V⟩ := Finset.mem_inter.mp hu₀
    obtain ⟨hu₁_e, hu₁_L⟩ := Finset.mem_inter.mp hu₁
    have hu01_ne : u₀ ≠ u₁ := fun hEq =>
      Finset.disjoint_left.mp hDisj_VL hu₀_V (hEq ▸ hu₁_L)
    have he_eq : e = {u₀, u₁} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [he_card, Finset.card_pair hu01_ne]
    have ht₁_star : t₁ ∈ starTets :=
      hMemStar.mpr ⟨ht₁_K1, ⟨u₀, Finset.mem_inter.mpr ⟨he_sub hu₀_e, hu₀_V⟩⟩,
        ⟨u₁, Finset.mem_inter.mpr ⟨he_sub hu₁_e, hu₁_L⟩⟩⟩
    let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let idx₁ : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
    let inV0₁ : Fin 4 → Bool := fun i => decide (idx₁ i ∈ V_S₁)
    have hi0_ex : ∃ i₀ : Fin 4, idx₁ i₀ = u₀ := by
      have h := he_sub hu₀_e
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hi1_ex : ∃ i₁ : Fin 4, idx₁ i₁ = u₁ := by
      have h := he_sub hu₁_e
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨i₀, hi₀⟩ := hi0_ex
    obtain ⟨i₁, hi₁⟩ := hi1_ex
    have hin0_i0 : inV0₁ i₀ = true := decide_eq_true (hi₀ ▸ hu₀_V)
    have hin0_i1 : inV0₁ i₁ = false := decide_eq_false (fun h =>
      Finset.disjoint_left.mp hDisj_VL (hi₁ ▸ h) hu₁_L)
    let p₀ := K₁.pos u₀
    let p₁ := K₁.pos u₁
    have hCp0 : ℓ_C_of t₁ p₀ = -(1 / 2 : ℝ) := by
      have h := hSys_LC ht₁_star i₀
      change ℓ_C_of t₁ (K₁.pos (idx₁ i₀)) = if inV0₁ i₀ then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at h
      rw [hi₀, hin0_i0] at h
      simpa using h
    have hCp1 : ℓ_C_of t₁ p₁ = (1 / 2 : ℝ) := by
      have h := hSys_LC ht₁_star i₁
      change ℓ_C_of t₁ (K₁.pos (idx₁ i₁)) = if inV0₁ i₁ then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at h
      rw [hi₁, hin0_i1] at h
      simpa using h
    have hBp0 : ℓ_B_of t₁ p₀ < 0 := by
      have h := hSys_LB ht₁_star i₀ hin0_i0
      change ℓ_B_of t₁ (K₁.pos (idx₁ i₀)) < 0 at h
      rwa [hi₀] at h
    have hSlopes := hSys_slopes ht₁_star i₀ i₁ hin0_i0 hin0_i1
    change 3 / 10 ≤ ℓ_C_of t₁ (K₁.pos (idx₁ i₁)) - ℓ_C_of t₁ (K₁.pos (idx₁ i₀)) ∧
           3 / 10 ≤ ℓ_A_of t₁ (K₁.pos (idx₁ i₁)) - ℓ_A_of t₁ (K₁.pos (idx₁ i₀)) ∧
           3 / 10 ≤ ℓ_B_of t₁ (K₁.pos (idx₁ i₁)) - ℓ_B_of t₁ (K₁.pos (idx₁ i₀)) at hSlopes
    rw [hi₀, hi₁] at hSlopes
    let t_star := min (max (-ℓ_A_of t₁ p₀ / (ℓ_A_of t₁ p₁ - ℓ_A_of t₁ p₀))
      (-ℓ_B_of t₁ p₀ / (ℓ_B_of t₁ p₁ - ℓ_B_of t₁ p₀))) (1 / 2)
    obtain ⟨ht_pos, ht_le, ht_iff⟩ :=
      hSegRoot p₀ p₁ (ℓ_C_of t₁) (ℓ_A_of t₁) (ℓ_B_of t₁) hCp0 hCp1 hBp0 hSlopes.2.1 hSlopes.2.2
    let z_e : R3 := (1 - t_star) • p₀ + t_star • p₁
    have hp0_Δ : p₀ ∈ polyCellSet (tetCell T₁) := by
      rw [(hSys.1 t₁ ht₁_K1).1]
      exact subset_convexHull ℝ _ (by
        have := he_sub hu₀_e
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;>
          (dsimp only [p₀, K₁]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
    have hp1_Δ : p₁ ∈ polyCellSet (tetCell T₁) := by
      rw [(hSys.1 t₁ ht₁_K1).1]
      exact subset_convexHull ℝ _ (by
        have := he_sub hu₁_e
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;>
          (dsimp only [p₁, K₁]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
    have hp0_supp : suppSimp p₀ = {u₀} := by
      let δ₀ : Fin K₁.n → ℝ := fun k => if k = u₀ then 1 else 0
      have hδ_car : δ₀ ∈ K₁.carrier := ⟨t₁, ht₁_K1,
        fun k => by dsimp [δ₀]; split_ifs <;> norm_num,
        by simp [δ₀],
        fun k hk => by dsimp [δ₀]; rw [if_neg (fun h : k = u₀ => hk (h ▸ he_sub hu₀_e))]⟩
      have hδ_eq : K₁.geomMap δ₀ = p₀ := by simp [CombMan3.geomMap, δ₀, p₀]
      have hbw := hBaryEq hδ_car hδ_eq
      ext k
      simp only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and, hbw, δ₀,
        Finset.mem_singleton]
      split_ifs with hk
      · simp [hk]
      · simp [hk]
    have hp1_supp : suppSimp p₁ = {u₁} := by
      let δ₁ : Fin K₁.n → ℝ := fun k => if k = u₁ then 1 else 0
      have hδ_car : δ₁ ∈ K₁.carrier := ⟨t₁, ht₁_K1,
        fun k => by dsimp [δ₁]; split_ifs <;> norm_num,
        by simp [δ₁],
        fun k hk => by dsimp [δ₁]; rw [if_neg (fun h : k = u₁ => hk (h ▸ he_sub hu₁_e))]⟩
      have hδ_eq : K₁.geomMap δ₁ = p₁ := by simp [CombMan3.geomMap, δ₁, p₁]
      have hbw := hBaryEq hδ_car hδ_eq
      ext k
      simp only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and, hbw, δ₁,
        Finset.mem_singleton]
      split_ifs with hk
      · simp [hk]
      · simp [hk]
    have hze_supp : suppSimp z_e = e := by
      have h1t_pos : 0 < 1 - t_star := by linarith
      rw [hSuppCombo2 ht₁_K1 hp0_Δ hp1_Δ h1t_pos ht_pos (by ring), hp0_supp, hp1_supp, he_eq]
      ext k; simp
    have hze_Δ : z_e ∈ polyCellSet (tetCell T₁) := by
      rw [hMemDelta ht₁_K1]
      exact ⟨((hMemDelta ht₁_K1 z_e).mp
        (by rw [(hSys.1 t₁ ht₁_K1).1] at hp0_Δ hp1_Δ ⊢
            exact convex_convexHull ℝ _ hp0_Δ hp1_Δ (by linarith) (le_of_lt ht_pos) (by ring))).1,
        hze_supp ▸ he_sub⟩
    have hze_L0 : max (min (ℓ_A_of t₁ z_e) (ℓ_B_of t₁ z_e)) (ℓ_C_of t₁ z_e) = 0 :=
      (ht_iff t_star).mpr rfl
    have hUniqOnEdge : ∀ y : R3, y ∈ W_core → suppSimp y ⊆ e → Ψ_K y = 1 / 2 → y = z_e := by
      intro y hy_core hy_sub hΨ_half
      have hy_hull : y ∈ convexHull ℝ ((e.image K₁.pos) : Set R3) :=
        (hHullSimp ht₁_K1 ⟨u₀, hu₀_e⟩ he_sub y).mpr ⟨hy_core, hy_sub⟩
      have hImgPair : ((e.image K₁.pos) : Set R3) = {p₀, p₁} := by
        rw [he_eq]
        ext z; simp [p₀, p₁]
      rw [hImgPair, convexHull_pair, segment_eq_image] at hy_hull
      rcases hy_hull with ⟨θ, _, rfl⟩
      have hy_Δ : (1 - θ) • p₀ + θ • p₁ ∈ polyCellSet (tetCell T₁) :=
        (hMemDelta ht₁_K1 _).mpr ⟨hy_core, hy_sub.trans he_sub⟩
      have hL0 : max (min (ℓ_A_of t₁ ((1 - θ) • p₀ + θ • p₁))
          (ℓ_B_of t₁ ((1 - θ) • p₀ + θ • p₁)))
          (ℓ_C_of t₁ ((1 - θ) • p₀ + θ • p₁)) = 0 :=
        ((hSys_psi ht₁_star _ hy_Δ).1).mpr hΨ_half
      have hθ_eq : θ = t_star := (ht_iff θ).mp hL0
      rw [hθ_eq]
    have hVertPsi : ∀ v ∈ V, v ∈ W_core ∧ Ψ_K v = 1 / 2 := by
      intro v hv
      obtain ⟨τ, hτ_S, hv_τ⟩ := hVertMemTri (List.mem_toFinset.mp hv)
      rcases List.mem_flatMap.mp hτ_S with ⟨t', ht'_star, hτ_t'⟩
      have hv_carr : v ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hv_τ⟩
      rw [hSys_carr ht'_star] at hv_carr
      exact ⟨((hMemDelta (hStarSubK1 ht'_star) v).mp hv_carr.1).1,
        ((hSys_psi ht'_star v hv_carr.1).1).mp hv_carr.2⟩
    have hze_V : z_e ∈ V := by
      have hze_carr : z_e ∈ annSurfCarrier (trisOf t₁) := by
        rw [hSys_carr ht₁_star]
        exact ⟨hze_Δ, hze_L0⟩
      rcases hze_carr with ⟨τ, hτ_t1, hze_τ⟩
      have hτ_S : τ ∈ S := List.mem_flatMap.mpr ⟨t₁, ht₁_star, hτ_t1⟩
      have hze_nint : z_e ∉ interior (polyCellSet (tetCell T₁)) := by
        rw [hMemIntDelta ht₁_K1]
        intro hEq
        have hc1 := he_card
        rw [← hze_supp, hEq, hTetCard4 ht₁_K1] at hc1
        omega
      have hT7 := hSys_T7 ht₁_star τ hτ_t1
      have hze_bdry : z_e ∈ annTriSet τ ∩
          (polyCellSet (tetCell T₁) \ interior (polyCellSet (tetCell T₁))) :=
        ⟨hze_τ, hze_Δ, hze_nint⟩
      rw [hT7.2.2.2.1] at hze_bdry
      have hze_seg : z_e ∈ segment ℝ τ.2.1 τ.2.2 := hze_bdry.1
      rw [segment_eq_image] at hze_seg
      rcases hze_seg with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
      have hverts_S := hTriMemVerts hτ_S
      rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
        rw [← hs_eq]
        exact List.mem_toFinset.mpr hverts_S.2.1
      · rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
        · simp only [sub_self, zero_smul, one_smul, zero_add] at hs_eq
          rw [← hs_eq]
          exact List.mem_toFinset.mpr hverts_S.2.2
        · exfalso
          have h1s_pos : 0 < 1 - s := by linarith
          have hUnion : suppSimp τ.2.1 ∪ suppSimp τ.2.2 = e := by
            rw [← hze_supp, ← hs_eq, hSuppCombo2 ht₁_K1 hT7.2.1 hT7.2.2.1 h1s_pos hs0_pos (by ring)]
          have hv1_V : τ.2.1 ∈ V := List.mem_toFinset.mpr hverts_S.2.1
          have hv2_V : τ.2.2 ∈ V := List.mem_toFinset.mpr hverts_S.2.2
          have hv1_eq : τ.2.1 = z_e :=
            hUniqOnEdge τ.2.1 (hVertPsi τ.2.1 hv1_V).1
              (Finset.subset_union_left.trans (le_of_eq hUnion)) (hVertPsi τ.2.1 hv1_V).2
          have hv2_eq : τ.2.2 = z_e :=
            hUniqOnEdge τ.2.2 (hVertPsi τ.2.2 hv2_V).1
              (Finset.subset_union_right.trans (le_of_eq hUnion)) (hVertPsi τ.2.2 hv2_V).2
          have hne_21_22 : τ.2.1 ≠ τ.2.2 :=
            hDir_ne (τ.2.1, τ.2.2) (by
              simp only [annDirEdges, List.mem_flatMap]
              exact ⟨τ, hτ_S, by simp⟩)
          exact hne_21_22 (hv1_eq.trans hv2_eq.symm)
    have hVe_eq : V.filter (fun v => suppSimp v = e) = {z_e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv_V, hv_supp⟩
        exact hUniqOnEdge v (hVertPsi v hv_V).1 (le_of_eq hv_supp) (hVertPsi v hv_V).2
      · rintro rfl
        exact ⟨hze_V, hze_supp⟩
    have hEe_eq : E_undir.filter (fun s => suppSimp (edgeMid s) = e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hs_E, hs_supp⟩ := Finset.mem_filter.mp hs
      rcases Finset.mem_image.mp hs_E with ⟨d, hdD, rfl⟩
      have hd_dir := List.mem_toFinset.mp hdD
      have hd_ne := hDir_ne d hd_dir
      obtain ⟨τ, hτ_S, _, hd1_τ, hd2_τ⟩ := hDirEdgeTri hd_dir
      rcases List.mem_flatMap.mp hτ_S with ⟨t', ht'_star, hτ_t'⟩
      have ht'_K1 := hStarSubK1 ht'_star
      have hd1_V : d.1 ∈ V :=
        List.mem_toFinset.mpr ((hMemSurfVerts d.1 S).mpr ⟨τ, hτ_S, hd1_τ⟩)
      have hd2_V : d.2 ∈ V :=
        List.mem_toFinset.mpr ((hMemSurfVerts d.2 S).mpr ⟨τ, hτ_S, hd2_τ⟩)
      have hd1_Δ : d.1 ∈ polyCellSet (tetCell (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)) := by
        have hcarr : d.1 ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hd1_τ⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.1
      have hd2_Δ : d.2 ∈ polyCellSet (tetCell (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)) := by
        have hcarr : d.2 ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hd2_τ⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.1
      rw [hEdgeMidPair hd_ne, show (1 / 2 : ℝ) • (d.1 + d.2) = (1 / 2 : ℝ) • d.1 + (1 / 2 : ℝ) • d.2 by
        rw [smul_add]] at hs_supp
      have hUnion : suppSimp d.1 ∪ suppSimp d.2 = e := by
        rw [← hs_supp]
        exact (hSuppCombo2 ht'_K1 hd1_Δ hd2_Δ (by norm_num) (by norm_num) (by norm_num)).symm
      have hd1_eq : d.1 = z_e :=
        hUniqOnEdge d.1 (hVertPsi d.1 hd1_V).1
          (Finset.subset_union_left.trans (le_of_eq hUnion)) (hVertPsi d.1 hd1_V).2
      have hd2_eq : d.2 = z_e :=
        hUniqOnEdge d.2 (hVertPsi d.2 hd2_V).1
          (Finset.subset_union_right.trans (le_of_eq hUnion)) (hVertPsi d.2 hd2_V).2
      exact hd_ne (hd1_eq.trans hd2_eq.symm)
    have hTe_eq : T_fin.filter (fun τ => suppSimp τ.1 = e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨hτ_T, hτ_supp⟩ := Finset.mem_filter.mp hτ
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hτ_T) with ⟨t', ht'_star, hτ_t'⟩
      have hτ_int := hSys_T7 ht'_star τ hτ_t'
      have hsupp4 := (hMemIntDelta (hStarSubK1 ht'_star) τ.1).mp hτ_int.1
      have hc1 := he_card
      rw [← hτ_supp, hsupp4, hTetCard4 (hStarSubK1 ht'_star)] at hc1
      omega
    refine ⟨hEe_eq, ?_⟩
    dsimp only [stratumChi]
    rw [hVe_eq, hEe_eq, hTe_eq, Finset.card_singleton, Finset.card_empty]
    norm_num

  
  have hK1_nodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodup_K1
  have hStar_nodup : starTets.Nodup := hK1_nodup.filter _

  have hMix3_card : Mix₃.card = starTets.length := by
    rw [← List.toFinset_card_of_nodup hStar_nodup]
    refine (Finset.card_bij (fun t₁ _ => tetFinset t₁) ?_ ?_ ?_).symm
    · intro t₁ ht₁
      have ht₁_star := List.mem_toFinset.mp ht₁
      obtain ⟨ht₁_K1, ht₁_mix⟩ := hMemStar.mp ht₁_star
      simp only [Mix₃, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hTetCard4 ht₁_K1, ⟨⟨t₁.1, by simp [tetFinset]⟩, t₁, ht₁_K1, Finset.Subset.rfl⟩,
        ht₁_mix.1, ht₁_mix.2⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      exact hTetInj (hStarSubK1 (List.mem_toFinset.mp ht₁))
        (hStarSubK1 (List.mem_toFinset.mp ht₂)) hEq
    · intro σ hσ
      have hσ_f : σ.card = 4 ∧ K₁.isSimplexOf σ ∧ (σ ∩ V_S₁).Nonempty ∧ (σ ∩ L_sgn).Nonempty := by
        simpa only [Mix₃, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
      rcases hσ_f with ⟨hσ4, ⟨_, t₁, ht₁_K1, hσ_sub⟩, hV_ne, hL_ne⟩
      have hEq : σ = tetFinset t₁ :=
        Finset.eq_of_subset_of_card_le hσ_sub (by rw [hTetCard4 ht₁_K1, hσ4])
      have ht₁_star : t₁ ∈ starTets :=
        hMemStar.mpr ⟨ht₁_K1, hEq ▸ hV_ne, hEq ▸ hL_ne⟩
      exact ⟨t₁, List.mem_toFinset.mpr ht₁_star, hEq.symm⟩

  have hMix3_chi : ∀ σ ∈ Mix₃, stratumChi σ = 1 := by
    intro σ hσ
    have hσ_f : σ.card = 4 ∧ K₁.isSimplexOf σ ∧ (σ ∩ V_S₁).Nonempty ∧ (σ ∩ L_sgn).Nonempty := by
      simpa only [Mix₃, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
    rcases hσ_f with ⟨hσ4, ⟨_, t₁, ht₁_K1, hσ_sub⟩, hV_ne, hL_ne⟩
    have hEq_σ : σ = tetFinset t₁ :=
      Finset.eq_of_subset_of_card_le hσ_sub (by rw [hTetCard4 ht₁_K1, hσ4])
    subst hEq_σ
    have ht₁_star : t₁ ∈ starTets :=
      hMemStar.mpr ⟨ht₁_K1, hV_ne, hL_ne⟩
    let T₁ : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
    let Δ₁ := polyCellSet (tetCell T₁)
    have hIntUniq : ∀ {y : R3} {t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
        y ∈ interior Δ₁ → t₂ ∈ starTets →
        y ∈ polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)) →
        t₂ = t₁ := by
      intro y t₂ hy_int ht₂_star hy_Δ2
      have hsupp1 := (hMemIntDelta ht₁_K1 y).mp hy_int
      have hsub2 := ((hMemDelta (hStarSubK1 ht₂_star) y).mp hy_Δ2).2
      rw [hsupp1] at hsub2
      have hEqTet : tetFinset t₁ = tetFinset t₂ :=
        Finset.eq_of_subset_of_card_le hsub2
          (by rw [hTetCard4 (hStarSubK1 ht₂_star), hTetCard4 ht₁_K1])
      exact (hTetInj ht₁_K1 (hStarSubK1 ht₂_star) hEqTet).symm
    let V_int := (annSurfVerts (trisOf t₁)).filter (fun v =>
      @decide (v ∈ interior Δ₁) (Classical.propDecidable _))
    let E_int := ((annDirEdges (trisOf t₁)).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
      (fun s => @decide (∃ e ∈ annDirEdges (trisOf t₁), s = {e.1, e.2} ∧
        (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ₁) (Classical.propDecidable _))
    have hT10 : (V_int.length : ℤ) - (E_int.card : ℤ) + ((trisOf t₁).length : ℤ) = 1 := by
      have hraw := (hSys.2.1 t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      dsimp only at hraw
      have hE_card : ∀ (s_raw : Finset (Finset R3)),
          (∀ s, s ∈ s_raw ↔
            (∃ e ∈ annDirEdges (trisOf t₁), ∀ x, x ∈ s ↔ x = e.1 ∨ x = e.2) ∧
            (∃ e ∈ annDirEdges (trisOf t₁), (∀ x, x ∈ s ↔ x = e.1 ∨ x = e.2) ∧
              (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ₁)) →
          s_raw.card = E_int.card := by
        intro s_raw hs_raw
        congr 1
        ext s
        rw [hs_raw]
        simp only [E_int, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨e, he, hs_e⟩, e', he', hs_e', hmid⟩
          refine ⟨⟨e, he, ?_⟩, e', he', ?_, hmid⟩
          · ext x; simp only [hs_e, Finset.mem_insert, Finset.mem_singleton]
          · ext x; simp only [hs_e', Finset.mem_insert, Finset.mem_singleton]
        · rintro ⟨⟨e, he, rfl⟩, e', he', hs_e', hmid⟩
          refine ⟨⟨e, he, fun x => by simp only [Finset.mem_insert, Finset.mem_singleton]⟩,
            e', he', fun x => ?_, hmid⟩
          simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hs_e' x
      rw [hE_card _ (fun s => by
        simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨e, he, hs_e⟩, e', he', hs_e', hmid⟩
          refine ⟨⟨e, he, fun x => ?_⟩, e', he', fun x => ?_, hmid⟩
          · simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hs_e.symm x
          · simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hs_e' x
        · rintro ⟨⟨e, he, hs_e⟩, e', he', hs_e', hmid⟩
          refine ⟨⟨e, he, ?_⟩, e', he', ?_, hmid⟩
          · ext x; simp only [hs_e, Finset.mem_insert, Finset.mem_singleton]
          · ext x; simp only [hs_e', Finset.mem_insert, Finset.mem_singleton])] at hraw
      exact hraw
    have hV_int_nodup : V_int.Nodup := (hSurfVerts_nodup (trisOf t₁)).filter _
    have hV_eq : V.filter (fun v => suppSimp v = tetFinset t₁) = V_int.toFinset := by
      ext v
      simp only [V, V_int, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, ← hMemIntDelta ht₁_K1 v]
      constructor
      · rintro ⟨hv_S, hv_int⟩
        obtain ⟨τ, hτ_S, hv_τ⟩ := hVertMemTri hv_S
        rcases List.mem_flatMap.mp hτ_S with ⟨t₂, ht₂_star, hτ_t2⟩
        have hv_carr : v ∈ annSurfCarrier (trisOf t₂) := ⟨τ, hτ_t2, subset_convexHull ℝ _ hv_τ⟩
        rw [hSys_carr ht₂_star] at hv_carr
        have ht2_eq := hIntUniq hv_int ht₂_star hv_carr.1
        subst ht2_eq
        have hverts := hTriMemVerts hτ_t2
        refine ⟨?_, hv_int⟩
        rcases hv_τ with rfl | rfl | rfl
        · exact hverts.1
        · exact hverts.2.1
        · exact hverts.2.2
      · rintro ⟨hv_t1, hv_int⟩
        obtain ⟨τ, hτ_t1, hv_τ⟩ := hVertMemTri hv_t1
        have hτ_S : τ ∈ S := List.mem_flatMap.mpr ⟨t₁, ht₁_star, hτ_t1⟩
        have hverts := hTriMemVerts hτ_S
        refine ⟨?_, hv_int⟩
        rcases hv_τ with rfl | rfl | rfl
        · exact hverts.1
        · exact hverts.2.1
        · exact hverts.2.2
    have hE_eq : E_undir.filter (fun s => suppSimp (edgeMid s) = tetFinset t₁) = E_int := by
      ext s
      simp only [E_undir, D, E_int, Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
        decide_eq_true_eq, ← hMemIntDelta ht₁_K1 (edgeMid s)]
      constructor
      · rintro ⟨⟨e, he_S, rfl⟩, hmid_int⟩
        have he_ne := hDir_ne e he_S
        rw [hEdgeMidPair he_ne] at hmid_int
        obtain ⟨τ, hτ_S, he_cases, he1_τ, he2_τ⟩ := hDirEdgeTri he_S
        rcases List.mem_flatMap.mp hτ_S with ⟨t₂, ht₂_star, hτ_t2⟩
        have he1_Δ : e.1 ∈ polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)) := by
          have hcarr : e.1 ∈ annSurfCarrier (trisOf t₂) := ⟨τ, hτ_t2, subset_convexHull ℝ _ he1_τ⟩
          rw [hSys_carr ht₂_star] at hcarr
          exact hcarr.1
        have he2_Δ : e.2 ∈ polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)) := by
          have hcarr : e.2 ∈ annSurfCarrier (trisOf t₂) := ⟨τ, hτ_t2, subset_convexHull ℝ _ he2_τ⟩
          rw [hSys_carr ht₂_star] at hcarr
          exact hcarr.1
        have hmid_Δ2 : (1 / 2 : ℝ) • (e.1 + e.2) ∈
            polyCellSet (tetCell (K₁.pos t₂.1, K₁.pos t₂.2.1, K₁.pos t₂.2.2.1, K₁.pos t₂.2.2.2)) := by
          rw [(hSys.1 t₂ (hStarSubK1 ht₂_star)).1] at he1_Δ he2_Δ ⊢
          rw [smul_add]
          exact convex_convexHull ℝ _ he1_Δ he2_Δ (by norm_num) (by norm_num) (by norm_num)
        have ht2_eq := hIntUniq hmid_int ht₂_star hmid_Δ2
        subst ht2_eq
        have he_t1 : e ∈ annDirEdges (trisOf t₂) := by
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ, hτ_t2, by rcases he_cases with rfl | rfl | rfl <;> simp⟩
        exact ⟨⟨e, he_t1, rfl⟩, ⟨e, he_t1, rfl, hmid_int⟩⟩
      · rintro ⟨_, ⟨e, he_t1, rfl, hmid_int⟩⟩
        have he_S : e ∈ annDirEdges S := by
          obtain ⟨τ, hτ_t1, he_cases, _, _⟩ := hDirEdgeTri he_t1
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ, List.mem_flatMap.mpr ⟨t₁, ht₁_star, hτ_t1⟩,
            by rcases he_cases with rfl | rfl | rfl <;> simp⟩
        rw [hEdgeMidPair (hDir_ne e he_S)]
        exact ⟨⟨e, he_S, rfl⟩, hmid_int⟩
    have hT_eq : T_fin.filter (fun τ => suppSimp τ.1 = tetFinset t₁) = (trisOf t₁).toFinset := by
      ext τ
      simp only [T_fin, Finset.mem_filter, List.mem_toFinset, ← hMemIntDelta ht₁_K1 τ.1]
      constructor
      · rintro ⟨hτ_S, hτ_int⟩
        rcases List.mem_flatMap.mp hτ_S with ⟨t₂, ht₂_star, hτ_t2⟩
        have hτ_int2 := hSys_T7 ht₂_star τ hτ_t2
        have ht2_eq := hIntUniq hτ_int ht₂_star (interior_subset hτ_int2.1)
        rwa [← ht2_eq]
      · intro hτ_t1
        exact ⟨List.mem_flatMap.mpr ⟨t₁, ht₁_star, hτ_t1⟩,
          (hSys_T7 ht₁_star τ hτ_t1).1⟩
    have hV_c : (V.filter (fun v => suppSimp v = tetFinset t₁)).card = V_int.length := by
      rw [hV_eq, List.toFinset_card_of_nodup hV_int_nodup]
    have hE_c : (E_undir.filter (fun s => suppSimp (edgeMid s) = tetFinset t₁)).card = E_int.card := by
      rw [hE_eq]
    have hT_c : (T_fin.filter (fun τ => suppSimp τ.1 = tetFinset t₁)).card = (trisOf t₁).length := by
      rw [hT_eq, List.toFinset_card_of_nodup (hSys_nodup ht₁_star)]
    dsimp only [stratumChi]
    rw [hV_c, hE_c, hT_c]
    exact hT10

  
  have hBaryCombo3 : ∀ {t' : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t' ∈ K₁.tets →
      let T' : Tet3 := (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)
      ∀ {x y z : R3}, x ∈ polyCellSet (tetCell T') → y ∈ polyCellSet (tetCell T') →
      z ∈ polyCellSet (tetCell T') →
      ∀ {a b g : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ g → a + b + g = 1 →
      csus_baryCoords K₀ (a • x + b • y + g • z) =
        a • csus_baryCoords K₀ x + b • csus_baryCoords K₀ y + g • csus_baryCoords K₀ z := by
    intro t' ht' T' x y z hx hy hz a b g ha hb hg habg
    rw [(hSys.1 t' ht').2.1] at hx hy hz
    rcases hx with ⟨wx, hwx, rfl⟩
    rcases hy with ⟨wy, hwy, rfl⟩
    rcases hz with ⟨wz, hwz, rfl⟩
    have hwx_c : wx ∈ K₁.carrier := ⟨t', ht', hwx⟩
    have hwy_c : wy ∈ K₁.carrier := ⟨t', ht', hwy⟩
    have hwz_c : wz ∈ K₁.carrier := ⟨t', ht', hwz⟩
    rw [hBaryEq hwx_c rfl, hBaryEq hwy_c rfl, hBaryEq hwz_c rfl]
    have hw_comb : a • wx + b • wy + g • wz ∈ K₁.carrier := by
      refine ⟨t', ht', ?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (add_nonneg (mul_nonneg ha (hwx.1 i)) (mul_nonneg hb (hwy.1 i)))
          (mul_nonneg hg (hwz.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hwx.2.1, hwy.2.1, hwz.2.1, mul_one, mul_one, mul_one, habg]
      · intro i hi; simp [hwx.2.2 i hi, hwy.2.2 i hi, hwz.2.2 i hi]
    have hGeom3 : K₁.geomMap (a • wx + b • wy + g • wz) =
        a • K₁.geomMap wx + b • K₁.geomMap wy + g • K₁.geomMap wz := by
      calc K₁.geomMap ((a • wx + b • wy) + g • wz)
          = (1 : ℝ) • K₁.geomMap (a • wx + b • wy) + g • K₁.geomMap wz := by
              simpa [one_smul] using hGeomCombo2 1 g (a • wx + b • wy) wz
        _ = a • K₁.geomMap wx + b • K₁.geomMap wy + g • K₁.geomMap wz := by
              rw [one_smul, hGeomCombo2 a b wx wy]
    exact hBaryEq hw_comb hGeom3

  have hDetPlane : ∀ (em e2 e3 : R3) (a2 a3 b2 b3 c2 c3 : ℝ),
      det3Vec (em - (c2 • e2 + c3 • e3)) (a2 • e2 + a3 • e3) (b2 • e2 + b3 • e3) =
        (a2 * b3 - a3 * b2) * det3Vec em e2 e3 := by
    intro em e2 e3 a2 a3 b2 b3 c2 c3
    unfold det3Vec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hTargetSgnNe : sgn * σ_ori ≠ 0 := by
    rcases hsgn with rfl | rfl <;> rcases hσ_ori with rfl | rfl <;> norm_num

  have hMix2_chi : ∀ f ∈ Mix₂, stratumChi f = -1 := by
    intro f hf
    have hf_filt : f.card = 3 ∧ K₁.isSimplexOf f ∧ (f ∩ V_S₁).Nonempty ∧ (f ∩ L_sgn).Nonempty := by
      simpa only [Mix₂, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    rcases hf_filt with ⟨hf_card, ⟨hf_ne, t₀, ht₀_K1, hf_sub_t0⟩, hf_VS1, hf_Lsgn⟩
    have ht₀_star : t₀ ∈ starTets := by
      obtain ⟨u₀, hu₀⟩ := hf_VS1
      obtain ⟨u₁, hu₁⟩ := hf_Lsgn
      exact hMemStar.mpr ⟨ht₀_K1,
        ⟨u₀, Finset.mem_inter.mpr ⟨hf_sub_t0 (Finset.mem_inter.mp hu₀).1, (Finset.mem_inter.mp hu₀).2⟩⟩,
        ⟨u₁, Finset.mem_inter.mpr ⟨hf_sub_t0 (Finset.mem_inter.mp hu₁).1, (Finset.mem_inter.mp hu₁).2⟩⟩⟩
    let Δ_f : Set R3 := convexHull ℝ ((f.image K₁.pos) : Set R3)
    have hMemDf : ∀ y : R3, y ∈ Δ_f ↔ (y ∈ W_core ∧ suppSimp y ⊆ f) :=
      hHullSimp ht₀_K1 hf_ne hf_sub_t0
    have hTf_eq : T_fin.filter (fun τ => suppSimp τ.1 = f) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨hτ_T, hτ_supp⟩ := Finset.mem_filter.mp hτ
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hτ_T) with ⟨t', ht'_star, hτ_t'⟩
      have hτ_int := hSys_T7 ht'_star τ hτ_t'
      have hsupp4 := (hMemIntDelta (hStarSubK1 ht'_star) τ.1).mp hτ_int.1
      have hc := hf_card
      rw [← hτ_supp, hsupp4, hTetCard4 (hStarSubK1 ht'_star)] at hc
      omega

    
    have hFaceData : ∀ {t' : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
        t' ∈ starTets → f ⊆ tetFinset t' →
        let T' : Tet3 := (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)
        let idx' : Fin 4 → Fin K₁.n := ![t'.1, t'.2.1, t'.2.2.1, t'.2.2.2]
        let vtx' : Fin 4 → R3 := ![T'.1, T'.2.1, T'.2.2.1, T'.2.2.2]
        let inV0' : Fin 4 → Bool := fun i => decide (idx' i ∈ V_S₁)
        ∃ m' : Fin 4,
          idx' m' ∉ f ∧
          (Finset.univ.erase m').image idx' = f ∧
          convexHull ℝ ((Finset.univ.erase m').image vtx' : Set R3) = Δ_f ∧
          (∃ i ∈ Finset.univ.erase m', inV0' i = true) ∧
          (∃ j ∈ Finset.univ.erase m', inV0' j = false) ∧
          (∀ m₁ : Fin 4,
            (∃ y : R3, suppSimp y = f ∧
              y ∈ convexHull ℝ ((Finset.univ.erase m₁).image vtx' : Set R3)) → m₁ = m') ∧
          (let V0_m := (Finset.univ.erase m').filter (fun i => inV0' i = true)
           let V1_m := (Finset.univ.erase m').filter (fun j => inV0' j = false)
           let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx' j) -
             ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx' i)
           (∀ x y : R3, ∀ s : ℝ, y - x = s • ξ_Fm →
             max (min (ℓ_A_of t' x) (ℓ_B_of t' x)) (ℓ_C_of t' x) = 0 →
             max (min (ℓ_A_of t' y) (ℓ_B_of t' y)) (ℓ_C_of t' y) = 0 → s = 0) ∧
           ξ_Fm ≠ 0 ∧
           ∃ (p₁ e₂ e₃ e_m : R3),
             e_m = vtx' m' - p₁ ∧
             det3Vec e_m e₂ e₃ ≠ 0 ∧
             (∃ α₂₂ α₂₃ : ℝ, ξ_Fm = α₂₂ • e₂ + α₂₃ • e₃) ∧
             (∀ z ∈ polyCellSet (tetCell T'),
               ∃ β₂ β₃ : ℝ,
                 z - p₁ = β₂ • e₂ + β₃ • e₃ + (csus_baryCoords K₀ z (idx' m')) • e_m)) := by
      intro t' ht'_star hf_t' T' idx' vtx' inV0'
      have ht'_K1 := hStarSubK1 ht'_star
      have hVtx' : ∀ i : Fin 4, vtx' i = K₁.pos (idx' i) := by
        intro i; fin_cases i <;> rfl
      have hUnivImg : (Finset.univ : Finset (Fin 4)).image idx' = tetFinset t' := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and,
          tetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [idx']
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hIdxInj : Function.Injective idx' := by
        have hdet := hDet_K1 t' ht'_K1
        have h12 : t'.1 ≠ t'.2.1 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
        have h13 : t'.1 ≠ t'.2.2.1 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
        have h14 : t'.1 ≠ t'.2.2.2 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
        have h23 : t'.2.1 ≠ t'.2.2.1 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
        have h24 : t'.2.1 ≠ t'.2.2.2 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
        have h34 : t'.2.2.1 ≠ t'.2.2.2 := fun h => by rw [h] at hdet; unfold det3Vec at hdet; linarith
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [idx'] at hij ⊢ <;>
          first
          | exact absurd hij h12 | exact absurd hij.symm h12
          | exact absurd hij h13 | exact absurd hij.symm h13
          | exact absurd hij h14 | exact absurd hij.symm h14
          | exact absurd hij h23 | exact absurd hij.symm h23
          | exact absurd hij h24 | exact absurd hij.symm h24
          | exact absurd hij h34 | exact absurd hij.symm h34
      let i1_of : Fin 4 → Fin 4 := fun m => match m with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0
      let i2_of : Fin 4 → Fin 4 := fun m => match m with | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1
      let i3_of : Fin 4 → Fin 4 := fun m => match m with | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 2
      have hFin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ m : Fin 4, P m := by
        intro P h0 h1 h2 h3 m; fin_cases m; exact h0; exact h1; exact h2; exact h3
      have hDetBasis_gen : ∀ m : Fin 4,
          det3Vec (vtx' m - vtx' (i1_of m))
            (vtx' (i2_of m) - vtx' (i1_of m))
            (vtx' (i3_of m) - vtx' (i1_of m)) ≠ 0 := by
        intro m
        have hv0 : vtx' 0 = T'.1 := rfl
        have hv1 : vtx' 1 = T'.2.1 := rfl
        have hv2 : vtx' 2 = T'.2.2.1 := rfl
        have hv3 : vtx' 3 = T'.2.2.2 := rfl
        have hdet_pos : 0 < tetDet T' := hSys_det ht'_star
        have hEqDet :
            det3Vec (vtx' m - vtx' (i1_of m)) (vtx' (i2_of m) - vtx' (i1_of m))
              (vtx' (i3_of m) - vtx' (i1_of m)) = -tetDet T' ∨
            det3Vec (vtx' m - vtx' (i1_of m)) (vtx' (i2_of m) - vtx' (i1_of m))
              (vtx' (i3_of m) - vtx' (i1_of m)) = tetDet T' := by
          refine hFin4 (fun m =>
            det3Vec (vtx' m - vtx' (i1_of m)) (vtx' (i2_of m) - vtx' (i1_of m))
              (vtx' (i3_of m) - vtx' (i1_of m)) = -tetDet T' ∨
            det3Vec (vtx' m - vtx' (i1_of m)) (vtx' (i2_of m) - vtx' (i1_of m))
              (vtx' (i3_of m) - vtx' (i1_of m)) = tetDet T') ?_ ?_ ?_ ?_ m
          · left; dsimp only [i1_of, i2_of, i3_of]; rw [hv0, hv1, hv2, hv3]
            unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
          · right; dsimp only [i1_of, i2_of, i3_of]; rw [hv0, hv1, hv2, hv3]; rfl
          · left; dsimp only [i1_of, i2_of, i3_of]; rw [hv0, hv1, hv2, hv3]
            unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
          · right; dsimp only [i1_of, i2_of, i3_of]; rw [hv0, hv1, hv2, hv3]
            unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
        rcases hEqDet with hEq | hEq <;> linarith
      have hDecomp_gen : ∀ (m : Fin 4), ∀ z ∈ polyCellSet (tetCell T'),
          ∃ β₂ β₃ : ℝ,
            z - vtx' (i1_of m) =
              β₂ • (vtx' (i2_of m) - vtx' (i1_of m)) +
              β₃ • (vtx' (i3_of m) - vtx' (i1_of m)) +
              (csus_baryCoords K₀ z (idx' m)) • (vtx' m - vtx' (i1_of m)) := by
        intro m z hz
        obtain ⟨hz_core, hz_sub⟩ := (hMemDelta ht'_K1 z).mp hz
        obtain ⟨⟨_, _, hw_car⟩, hz_eq⟩ := hBaryMem hz_core
        let w := csus_baryCoords K₀ z
        have hw_zero : ∀ u : Fin K₁.n, u ∉ tetFinset t' → w u = 0 := by
          intro u hu
          have hnu : u ∉ suppSimp z := fun hm => hu (hz_sub hm)
          have hnlt : ¬ (0 < w u) := by
            simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnu
          exact le_antisymm (not_lt.mp hnlt) (hw_car.1 u)
        have hw_sum4 : ∑ i : Fin 4, w (idx' i) = 1 := by
          calc ∑ i : Fin 4, w (idx' i)
              = ∑ u ∈ (Finset.univ : Finset (Fin 4)).image idx', w u :=
                (Finset.sum_image (fun a _ b _ hab => hIdxInj hab)).symm
            _ = ∑ u ∈ tetFinset t', w u := by rw [hUnivImg]
            _ = ∑ u : Fin K₁.n, w u :=
                Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw_zero u hu)
            _ = 1 := hw_car.2.1
        have hz_sum4 : z = ∑ i : Fin 4, w (idx' i) • vtx' i := by
          calc z = K₁.geomMap w := hz_eq.symm
            _ = ∑ u ∈ tetFinset t', w u • K₁.pos u := by
                unfold CombMan3.geomMap
                exact (Finset.sum_subset (Finset.subset_univ _)
                  (fun u _ hu => by change w u • K₁.pos u = 0; rw [hw_zero u hu, zero_smul])).symm
            _ = ∑ u ∈ (Finset.univ : Finset (Fin 4)).image idx', w u • K₁.pos u := by
                rw [hUnivImg]
            _ = ∑ i : Fin 4, w (idx' i) • K₁.pos (idx' i) :=
                Finset.sum_image (fun a _ b _ hab => hIdxInj hab)
            _ = ∑ i : Fin 4, w (idx' i) • vtx' i :=
                Finset.sum_congr rfl (fun i _ => by rw [hVtx' i])
        rw [Fin.sum_univ_four] at hw_sum4 hz_sum4
        have hw0_eq : w (idx' 0) = 1 - w (idx' 1) - w (idx' 2) - w (idx' 3) := by linarith
        have hw1_eq : w (idx' 1) = 1 - w (idx' 0) - w (idx' 2) - w (idx' 3) := by linarith
        refine ⟨w (idx' (i2_of m)), w (idx' (i3_of m)), ?_⟩
        refine hFin4 (fun m => z - vtx' (i1_of m) =
          w (idx' (i2_of m)) • (vtx' (i2_of m) - vtx' (i1_of m)) +
          w (idx' (i3_of m)) • (vtx' (i3_of m) - vtx' (i1_of m)) +
          w (idx' m) • (vtx' m - vtx' (i1_of m))) ?_ ?_ ?_ ?_ m
        · dsimp only [i1_of, i2_of, i3_of]; rw [hz_sum4, hw1_eq]; module
        · dsimp only [i1_of, i2_of, i3_of]; rw [hz_sum4, hw0_eq]; module
        · dsimp only [i1_of, i2_of, i3_of]; rw [hz_sum4, hw0_eq]; module
        · dsimp only [i1_of, i2_of, i3_of]; rw [hz_sum4, hw0_eq]; module
      have hnSub : ¬ (tetFinset t' ⊆ f) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        rw [hTetCard4 ht'_K1, hf_card] at hle
        omega
      obtain ⟨u_m, hum_tet, hum_nf⟩ := Finset.not_subset.mp hnSub
      rw [← hUnivImg] at hum_tet
      rcases Finset.mem_image.mp hum_tet with ⟨m', _, rfl⟩
      have hf_sub_erase : f ⊆ (Finset.univ.erase m').image idx' := by
        intro u hu
        have hu_tet := hf_t' hu
        rw [← hUnivImg] at hu_tet
        rcases Finset.mem_image.mp hu_tet with ⟨i, _, rfl⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩, rfl⟩
        intro hEq
        exact hum_nf (hEq ▸ hu)
      have hEraseCard : (Finset.univ.erase m').card = 3 := by
        fin_cases m' <;> decide
      have hEraseImg : (Finset.univ.erase m').image idx' = f := by
        refine (Finset.eq_of_subset_of_card_le hf_sub_erase ?_).symm
        calc ((Finset.univ.erase m').image idx').card
            ≤ (Finset.univ.erase m').card := Finset.card_image_le
          _ = 3 := hEraseCard
          _ = f.card := hf_card.symm
      have hVtxImgEq : ∀ m₁ : Fin 4,
          (Finset.univ.erase m₁).image vtx' =
            (((Finset.univ.erase m₁).image idx').image K₁.pos) := by
        intro m₁
        ext x
        simp only [Finset.mem_image, hVtx']
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨idx' i, ⟨i, hi, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      have hFm_eq : convexHull ℝ ((Finset.univ.erase m').image vtx' : Set R3) = Δ_f := by
        rw [hVtxImgEq m', hEraseImg]
      obtain ⟨u_v, huv⟩ := hf_VS1
      obtain ⟨u_v_f, huv_V⟩ := Finset.mem_inter.mp huv
      rw [← hEraseImg] at u_v_f
      rcases Finset.mem_image.mp u_v_f with ⟨i_v, hiv_er, rfl⟩
      have hin0_iv : inV0' i_v = true := decide_eq_true huv_V
      obtain ⟨u_l, hul⟩ := hf_Lsgn
      obtain ⟨u_l_f, hul_L⟩ := Finset.mem_inter.mp hul
      rw [← hEraseImg] at u_l_f
      rcases Finset.mem_image.mp u_l_f with ⟨j_l, hjl_er, rfl⟩
      have hin0_jl : inV0' j_l = false := decide_eq_false (fun h =>
        Finset.disjoint_left.mp hDisj_VL h hul_L)
      have hUniq_m : ∀ m₁ : Fin 4,
          (∃ y : R3, suppSimp y = f ∧
            y ∈ convexHull ℝ ((Finset.univ.erase m₁).image vtx' : Set R3)) → m₁ = m' := by
        intro m₁ ⟨y, hy_supp, hy_hull⟩
        rw [hVtxImgEq m₁] at hy_hull
        let σ₁ := (Finset.univ.erase m₁).image idx'
        have hσ₁_ne : σ₁.Nonempty := by
          have hc : 0 < (Finset.univ.erase m₁).card := by fin_cases m₁ <;> decide
          exact (Finset.card_pos.mp hc).image idx'
        have hσ₁_sub : σ₁ ⊆ tetFinset t' := by
          rw [← hUnivImg]
          exact Finset.image_subset_image (Finset.erase_subset _ _)
        have hsub1 := ((hHullSimp ht'_K1 hσ₁_ne hσ₁_sub y).mp hy_hull).2
        rw [hy_supp] at hsub1
        by_contra hne
        have hm1_in_f : idx' m₁ ∈ f := by
          rw [← hEraseImg]
          exact Finset.mem_image_of_mem idx' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
        have hm1_in_σ₁ := hsub1 hm1_in_f
        rcases Finset.mem_image.mp hm1_in_σ₁ with ⟨k, hk_er, hk_eq⟩
        exact (Finset.mem_erase.mp hk_er).1 (hIdxInj hk_eq)
      let V0_m := (Finset.univ.erase m').filter (fun i => inV0' i = true)
      let V1_m := (Finset.univ.erase m').filter (fun j => inV0' j = false)
      have hV0_ne : V0_m.Nonempty := ⟨i_v, Finset.mem_filter.mpr ⟨hiv_er, hin0_iv⟩⟩
      have hV1_ne : V1_m.Nonempty := ⟨j_l, Finset.mem_filter.mpr ⟨hjl_er, hin0_jl⟩⟩
      have hV0_pos : (0 : ℝ) < (V0_m.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV0_ne)
      have hV1_pos : (0 : ℝ) < (V1_m.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV1_ne)
      let q₀ : R3 := (V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx' i
      let q₁ : R3 := (V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx' j
      let ξ_Fm : R3 := q₁ - q₀
      have hSumInv : ∀ (A : Finset (Fin 4)), A.Nonempty →
          ∑ _i ∈ A, (A.card : ℝ)⁻¹ = 1 := by
        intro A hAne
        have hc_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hAne).ne'
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_ne]
      have hq0_Df : q₀ ∈ Δ_f := by
        rw [← hFm_eq]
        change (V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx' i ∈ _
        rw [Finset.smul_sum]
        exact (convex_convexHull ℝ _).sum_mem
          (fun _ _ => inv_nonneg.mpr (le_of_lt hV0_pos))
          (hSumInv V0_m hV0_ne)
          (fun i hi => subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem vtx' (Finset.mem_filter.mp hi).1)))
      have hq1_Df : q₁ ∈ Δ_f := by
        rw [← hFm_eq]
        change (V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx' j ∈ _
        rw [Finset.smul_sum]
        exact (convex_convexHull ℝ _).sum_mem
          (fun _ _ => inv_nonneg.mpr (le_of_lt hV1_pos))
          (hSumInv V1_m hV1_ne)
          (fun j hj => subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem vtx' (Finset.mem_filter.mp hj).1)))
      have hDiffGe : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ),
          (∀ i j : Fin 4, inV0' i = true → inV0' j = false → 3 / 10 ≤ ℓ (vtx' j) - ℓ (vtx' i)) →
          3 / 10 ≤ ℓ.linear ξ_Fm := by
        intro ℓ hge
        have hlin : ℓ.linear ξ_Fm = ℓ q₁ - ℓ q₀ := by
          calc ℓ.linear ξ_Fm = ℓ.linear (q₁ - q₀) := rfl
            _ = ℓ.linear q₁ - ℓ.linear q₀ := map_sub ℓ.linear q₁ q₀
            _ = (ℓ.linear q₁ + ℓ 0) - (ℓ.linear q₀ + ℓ 0) := by ring
            _ = ℓ q₁ - ℓ q₀ := by rw [← hAff0 ℓ q₁, ← hAff0 ℓ q₀]
        have hq1_val : ℓ q₁ = ∑ j ∈ V1_m, (V1_m.card : ℝ)⁻¹ * ℓ (vtx' j) := by
          dsimp only [q₁]
          rw [Finset.smul_sum]
          exact hAffSum ℓ V1_m (fun _ => (V1_m.card : ℝ)⁻¹) vtx' (hSumInv V1_m hV1_ne)
        have hq0_val : ℓ q₀ = ∑ i ∈ V0_m, (V0_m.card : ℝ)⁻¹ * ℓ (vtx' i) := by
          dsimp only [q₀]
          rw [Finset.smul_sum]
          exact hAffSum ℓ V0_m (fun _ => (V0_m.card : ℝ)⁻¹) vtx' (hSumInv V0_m hV0_ne)
        have hStep1 : ∀ i ∈ V0_m, ℓ (vtx' i) + 3 / 10 ≤ ℓ q₁ := by
          intro i hi
          have hi0 := (Finset.mem_filter.mp hi).2
          rw [hq1_val]
          calc ℓ (vtx' i) + 3 / 10
              = (∑ _j ∈ V1_m, (V1_m.card : ℝ)⁻¹) * (ℓ (vtx' i) + 3 / 10) := by
                  rw [hSumInv V1_m hV1_ne, one_mul]
            _ = ∑ _j ∈ V1_m, (V1_m.card : ℝ)⁻¹ * (ℓ (vtx' i) + 3 / 10) :=
                  Finset.sum_mul _ _ _
            _ ≤ ∑ j ∈ V1_m, (V1_m.card : ℝ)⁻¹ * ℓ (vtx' j) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj1 := (Finset.mem_filter.mp hj).2
                  exact mul_le_mul_of_nonneg_left (by linarith [hge i j hi0 hj1])
                    (inv_nonneg.mpr (le_of_lt hV1_pos))
        have hStep2 : ℓ q₀ + 3 / 10 ≤ ℓ q₁ := by
          rw [hq0_val]
          calc (∑ i ∈ V0_m, (V0_m.card : ℝ)⁻¹ * ℓ (vtx' i)) + 3 / 10
              = ∑ i ∈ V0_m, (V0_m.card : ℝ)⁻¹ * ℓ (vtx' i) +
                  (∑ _i ∈ V0_m, (V0_m.card : ℝ)⁻¹) * (3 / 10 : ℝ) := by
                  rw [hSumInv V0_m hV0_ne, one_mul]
            _ = ∑ i ∈ V0_m, (V0_m.card : ℝ)⁻¹ * (ℓ (vtx' i) + 3 / 10) := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl (fun _ _ => by ring)
            _ ≤ ∑ _i ∈ V0_m, (V0_m.card : ℝ)⁻¹ * ℓ q₁ := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  exact mul_le_mul_of_nonneg_left (hStep1 i hi)
                    (inv_nonneg.mpr (le_of_lt hV0_pos))
            _ = (∑ _i ∈ V0_m, (V0_m.card : ℝ)⁻¹) * ℓ q₁ := (Finset.sum_mul _ _ _).symm
            _ = ℓ q₁ := by rw [hSumInv V0_m hV0_ne, one_mul]
        linarith
      have hdC := hDiffGe (ℓ_C_of t') (fun i j hi hj => by
        rw [hVtx' i, hVtx' j]; exact (hSys_slopes ht'_star i j hi hj).1)
      have hdA := hDiffGe (ℓ_A_of t') (fun i j hi hj => by
        rw [hVtx' i, hVtx' j]; exact (hSys_slopes ht'_star i j hi hj).2.1)
      have hdB := hDiffGe (ℓ_B_of t') (fun i j hi hj => by
        rw [hVtx' i, hVtx' j]; exact (hSys_slopes ht'_star i j hi hj).2.2)
      have hShiftStrict : ∀ {x y : R3} {s : ℝ}, 0 < s → y - x = s • ξ_Fm →
          max (min (ℓ_A_of t' x) (ℓ_B_of t' x)) (ℓ_C_of t' x) <
            max (min (ℓ_A_of t' y) (ℓ_B_of t' y)) (ℓ_C_of t' y) := by
        intro x y s hs hdiff
        have hy_eq : y = x + s • ξ_Fm := by
          calc y = x + (y - x) := by abel
            _ = x + s • ξ_Fm := by rw [hdiff]
        have hLinStep : ∀ ℓ : R3 →ᵃ[ℝ] ℝ, ℓ y = ℓ x + s * ℓ.linear ξ_Fm := by
          intro ℓ
          rw [hy_eq, hAff0 ℓ (x + s • ξ_Fm), hAff0 ℓ x, map_add, map_smul, smul_eq_mul]
          ring
        rw [hLinStep (ℓ_A_of t'), hLinStep (ℓ_B_of t'), hLinStep (ℓ_C_of t')]
        have hltA : ℓ_A_of t' x < ℓ_A_of t' x + s * (ℓ_A_of t').linear ξ_Fm := by nlinarith
        have hltB : ℓ_B_of t' x < ℓ_B_of t' x + s * (ℓ_B_of t').linear ξ_Fm := by nlinarith
        have hltC : ℓ_C_of t' x < ℓ_C_of t' x + s * (ℓ_C_of t').linear ξ_Fm := by nlinarith
        have hltMin : min (ℓ_A_of t' x) (ℓ_B_of t' x) <
            min (ℓ_A_of t' x + s * (ℓ_A_of t').linear ξ_Fm)
                (ℓ_B_of t' x + s * (ℓ_B_of t').linear ξ_Fm) :=
          lt_min (lt_of_le_of_lt (min_le_left _ _) hltA) (lt_of_le_of_lt (min_le_right _ _) hltB)
        exact max_lt (lt_of_lt_of_le hltMin (le_max_left _ _))
          (lt_of_lt_of_le hltC (le_max_right _ _))
      have hSlopeZero : ∀ x y : R3, ∀ s : ℝ, y - x = s • ξ_Fm →
          max (min (ℓ_A_of t' x) (ℓ_B_of t' x)) (ℓ_C_of t' x) = 0 →
          max (min (ℓ_A_of t' y) (ℓ_B_of t' y)) (ℓ_C_of t' y) = 0 → s = 0 := by
        intro x y s hdiff hx0 hy0
        rcases lt_trichotomy s 0 with hneg | rfl | hpos
        · exfalso
          have hxy : x - y = (-s) • ξ_Fm := by
            calc x - y = -(y - x) := by abel
              _ = -(s • ξ_Fm) := by rw [hdiff]
              _ = (-s) • ξ_Fm := (neg_smul s ξ_Fm).symm
          have := hShiftStrict (neg_pos.mpr hneg) hxy
          linarith
        · rfl
        · exfalso
          have := hShiftStrict hpos hdiff
          linarith
      have hXiNe : ξ_Fm ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hdC
        linarith
      let p₁ : R3 := vtx' (i1_of m')
      let e₂ : R3 := vtx' (i2_of m') - p₁
      let e₃ : R3 := vtx' (i3_of m') - p₁
      let e_m : R3 := vtx' m' - p₁
      have hDetBasis : det3Vec e_m e₂ e₃ ≠ 0 := hDetBasis_gen m'
      have hDecomp : ∀ z ∈ polyCellSet (tetCell T'),
          ∃ β₂ β₃ : ℝ,
            z - p₁ = β₂ • e₂ + β₃ • e₃ + (csus_baryCoords K₀ z (idx' m')) • e_m :=
        hDecomp_gen m'
      have hDf_in_Δ : ∀ z ∈ Δ_f, z ∈ polyCellSet (tetCell T') ∧ csus_baryCoords K₀ z (idx' m') = 0 := by
        intro z hz
        obtain ⟨hz_core, hz_sub⟩ := (hMemDf z).mp hz
        have hz_Δ : z ∈ polyCellSet (tetCell T') :=
          (hMemDelta ht'_K1 z).mpr ⟨hz_core, hz_sub.trans hf_t'⟩
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem hz_core
        have hnm : idx' m' ∉ suppSimp z := fun hm => hum_nf (hz_sub hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ z (idx' m')) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact ⟨hz_Δ, le_antisymm (not_lt.mp hnlt) (hw_c.1 _)⟩
      obtain ⟨hq0_Δ, hq0_wm⟩ := hDf_in_Δ q₀ hq0_Df
      obtain ⟨hq1_Δ, hq1_wm⟩ := hDf_in_Δ q₁ hq1_Df
      obtain ⟨b₀₂, b₀₃, hq0_dec⟩ := hDecomp q₀ hq0_Δ
      obtain ⟨b₁₂, b₁₃, hq1_dec⟩ := hDecomp q₁ hq1_Δ
      rw [hq0_wm, zero_smul, add_zero] at hq0_dec
      rw [hq1_wm, zero_smul, add_zero] at hq1_dec
      have hXiDecomp : ∃ α₂₂ α₂₃ : ℝ, ξ_Fm = α₂₂ • e₂ + α₂₃ • e₃ := by
        refine ⟨b₁₂ - b₀₂, b₁₃ - b₀₃, ?_⟩
        calc ξ_Fm = (q₁ - p₁) - (q₀ - p₁) := by dsimp [ξ_Fm]; abel
          _ = (b₁₂ • e₂ + b₁₃ • e₃) - (b₀₂ • e₂ + b₀₃ • e₃) := by rw [hq1_dec, hq0_dec]
          _ = (b₁₂ - b₀₂) • e₂ + (b₁₃ - b₀₃) • e₃ := by module
      exact ⟨m', hum_nf, hEraseImg, hFm_eq, ⟨i_v, hiv_er, hin0_iv⟩, ⟨j_l, hjl_er, hin0_jl⟩,
        hUniq_m, hSlopeZero, hXiNe, ⟨p₁, e₂, e₃, e_m, rfl, hDetBasis, hXiDecomp, hDecomp⟩⟩

    
    have hNoRevOnFace : ∀ {t' : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
        t' ∈ starTets → f ⊆ tetFinset t' →
        ∀ {a b : R3}, (a, b) ∈ annDirEdges (trisOf t') → a ∈ Δ_f → b ∈ Δ_f →
        (a, b) ∈ annBdryEdges (trisOf t') := by
      intro t' ht'_star hf_t' a b hab_dir ha_Df hb_Df
      have ht'_K1 := hStarSubK1 ht'_star
      let T' : Tet3 := (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)
      let idx' : Fin 4 → Fin K₁.n := ![t'.1, t'.2.1, t'.2.2.1, t'.2.2.2]
      simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]
      refine ⟨hab_dir, ?_⟩
      intro hba_dir
      have ha_nint : a ∉ interior (polyCellSet (tetCell T')) := by
        rw [hMemIntDelta ht'_K1]
        intro hEq
        have hsub := ((hMemDf a).mp ha_Df).2
        rw [hEq] at hsub
        have hle := Finset.card_le_card hsub
        rw [hTetCard4 ht'_K1, hf_card] at hle
        omega
      have hb_nint : b ∉ interior (polyCellSet (tetCell T')) := by
        rw [hMemIntDelta ht'_K1]
        intro hEq
        have hsub := ((hMemDf b).mp hb_Df).2
        rw [hEq] at hsub
        have hle := Finset.card_le_card hsub
        rw [hTetCard4 ht'_K1, hf_card] at hle
        omega
      obtain ⟨τ₁, hτ₁_t', he1_cases, _, _⟩ := hDirEdgeTri hab_dir
      obtain ⟨τ₂, hτ₂_t', he2_cases, _, _⟩ := hDirEdgeTri hba_dir
      have hT7_1 := hSys_T7 ht'_star τ₁ hτ₁_t'
      have hT7_2 := hSys_T7 ht'_star τ₂ hτ₂_t'
      have hτ₁_eq : τ₁ = (τ₁.1, a, b) := by
        rcases he1_cases with hEq | hEq | hEq
        · injection hEq with h1 _; exact absurd (h1 ▸ hT7_1.1) ha_nint
        · injection hEq with h1 h2; exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
        · injection hEq with _ h2; exact absurd (h2 ▸ hT7_1.1) hb_nint
      have hτ₂_eq : τ₂ = (τ₂.1, b, a) := by
        rcases he2_cases with hEq | hEq | hEq
        · injection hEq with h1 _; exact absurd (h1 ▸ hT7_2.1) hb_nint
        · injection hEq with h1 h2; exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
        · injection hEq with _ h2; exact absurd (h2 ▸ hT7_2.1) ha_nint
      let c₁ := τ₁.1
      let c₂ := τ₂.1
      have hab_ne : a ≠ b :=
        hDir_ne (a, b) (by
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ₁, List.mem_flatMap.mpr ⟨t', ht'_star, hτ₁_t'⟩, by rw [hτ₁_eq]; simp⟩)
      have hc12_ne : c₁ ≠ c₂ := by
        intro hc_eq
        dsimp only [c₁, c₂] at hc_eq
        have hd1 := hT7_1.2.2.2.2
        have hd2 := hT7_2.2.2.2.2
        rw [hτ₁_eq] at hd1
        rw [hτ₂_eq] at hd2
        dsimp only at hd1 hd2
        rw [← hc_eq] at hd2
        have hanti : ∀ (u xi v : R3), det3Vec v xi u = -det3Vec u xi v := by
          intro u xi v; unfold det3Vec; ring
        rw [hanti (a - τ₁.1) _ (b - τ₁.1)] at hd2
        linarith
      obtain ⟨m', hum_nf, _, _, _, _, _, hSlopeZero, hXiNe,
          ⟨p₁, e₂, e₃, e_m, _, _, ⟨α₂₂, α₂₃, hXiEq⟩, hDecomp⟩⟩ :=
        hFaceData ht'_star hf_t'
      have ha_Δ : a ∈ polyCellSet (tetCell T') :=
        (hMemDelta ht'_K1 a).mpr ⟨((hMemDf a).mp ha_Df).1, ((hMemDf a).mp ha_Df).2.trans hf_t'⟩
      have hb_Δ : b ∈ polyCellSet (tetCell T') :=
        (hMemDelta ht'_K1 b).mpr ⟨((hMemDf b).mp hb_Df).1, ((hMemDf b).mp hb_Df).2.trans hf_t'⟩
      have hc1_Δ : c₁ ∈ polyCellSet (tetCell T') := interior_subset hT7_1.1
      have hc2_Δ : c₂ ∈ polyCellSet (tetCell T') := interior_subset hT7_2.1
      have hwa_m : csus_baryCoords K₀ a (idx' m') = 0 := by
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem ((hMemDf a).mp ha_Df).1
        have hnm : idx' m' ∉ suppSimp a := fun hm => hum_nf (((hMemDf a).mp ha_Df).2 hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ a (idx' m')) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
      have hwb_m : csus_baryCoords K₀ b (idx' m') = 0 := by
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem ((hMemDf b).mp hb_Df).1
        have hnm : idx' m' ∉ suppSimp b := fun hm => hum_nf (((hMemDf b).mp hb_Df).2 hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ b (idx' m')) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
      let μ₁ := csus_baryCoords K₀ c₁ (idx' m')
      let μ₂ := csus_baryCoords K₀ c₂ (idx' m')
      have hμ₁_pos : 0 < μ₁ := by
        have hm : idx' m' ∈ suppSimp c₁ := by
          rw [(hMemIntDelta ht'_K1 c₁).mp hT7_1.1]
          fin_cases m' <;> simp [idx', tetFinset]
        exact (Finset.mem_filter.mp hm).2
      have hμ₂_pos : 0 < μ₂ := by
        have hm : idx' m' ∈ suppSimp c₂ := by
          rw [(hMemIntDelta ht'_K1 c₂).mp hT7_2.1]
          fin_cases m' <;> simp [idx', tetFinset]
        exact (Finset.mem_filter.mp hm).2
      obtain ⟨a₂, a₃, ha_dec⟩ := hDecomp a ha_Δ
      obtain ⟨b₂, b₃, hb_dec⟩ := hDecomp b hb_Δ
      obtain ⟨c₁₂, c₁₃, hc1_dec⟩ := hDecomp c₁ hc1_Δ
      obtain ⟨c₂₂, c₂₃, hc2_dec⟩ := hDecomp c₂ hc2_Δ
      rw [hwa_m, zero_smul, add_zero] at ha_dec
      rw [hwb_m, zero_smul, add_zero] at hb_dec
      let α₁₂ := b₂ - a₂
      let α₁₃ := b₃ - a₃
      have hba_dec : b - a = α₁₂ • e₂ + α₁₃ • e₃ := by
        calc b - a = (b - p₁) - (a - p₁) := by abel
          _ = (b₂ • e₂ + b₃ • e₃) - (a₂ • e₂ + a₃ • e₃) := by rw [hb_dec, ha_dec]
          _ = α₁₂ • e₂ + α₁₃ • e₃ := by dsimp [α₁₂, α₁₃]; module
      let M : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      let v₀ : R3 := μ₂ • (c₁ - M) - μ₁ • (c₂ - M)
      let γ₂ : ℝ := μ₂ * (c₁₂ - (a₂ + b₂) / 2) - μ₁ * (c₂₂ - (a₂ + b₂) / 2)
      let γ₃ : ℝ := μ₂ * (c₁₃ - (a₃ + b₃) / 2) - μ₁ * (c₂₃ - (a₃ + b₃) / 2)
      have hv0_dec : v₀ = γ₂ • e₂ + γ₃ • e₃ := by
        have hM_dec : M - p₁ = ((a₂ + b₂) / 2) • e₂ + ((a₃ + b₃) / 2) • e₃ := by
          calc M - p₁ = (1 / 2 : ℝ) • (a - p₁) + (1 / 2 : ℝ) • (b - p₁) := by dsimp [M]; module
            _ = (1 / 2 : ℝ) • (a₂ • e₂ + a₃ • e₃) + (1 / 2 : ℝ) • (b₂ • e₂ + b₃ • e₃) := by
                  rw [ha_dec, hb_dec]
            _ = ((a₂ + b₂) / 2) • e₂ + ((a₃ + b₃) / 2) • e₃ := by module
        calc v₀ = μ₂ • ((c₁ - p₁) - (M - p₁)) - μ₁ • ((c₂ - p₁) - (M - p₁)) := by
              dsimp [v₀]; module
          _ = μ₂ • ((c₁₂ • e₂ + c₁₃ • e₃ + μ₁ • e_m) -
                (((a₂ + b₂) / 2) • e₂ + ((a₃ + b₃) / 2) • e₃)) -
              μ₁ • ((c₂₂ • e₂ + c₂₃ • e₃ + μ₂ • e_m) -
                (((a₂ + b₂) / 2) • e₂ + ((a₃ + b₃) / 2) • e₃)) := by
              rw [hc1_dec, hc2_dec, hM_dec]
          _ = γ₂ • e₂ + γ₃ • e₃ := by dsimp [γ₂, γ₃]; module
      have ha_L0 : max (min (ℓ_A_of t' a) (ℓ_B_of t' a)) (ℓ_C_of t' a) = 0 := by
        have hcarr : a ∈ annSurfCarrier (trisOf t') :=
          ⟨τ₁, hτ₁_t', by rw [hτ₁_eq]; exact subset_convexHull ℝ _ (by simp)⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.2
      have hb_L0 : max (min (ℓ_A_of t' b) (ℓ_B_of t' b)) (ℓ_C_of t' b) = 0 := by
        have hcarr : b ∈ annSurfCarrier (trisOf t') :=
          ⟨τ₁, hτ₁_t', by rw [hτ₁_eq]; exact subset_convexHull ℝ _ (by simp)⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.2
      let Δ₂ := α₁₂ * α₂₃ - α₁₃ * α₂₂
      have hΔ₂_ne : Δ₂ ≠ 0 := by
        intro hΔ0
        have hα2_pos : 0 < α₂₂ ^ 2 + α₂₃ ^ 2 := by
          by_contra hle
          have h0_22 : α₂₂ = 0 := by nlinarith
          have h0_23 : α₂₃ = 0 := by nlinarith
          apply hXiNe
          rw [hXiEq, h0_22, h0_23, zero_smul, zero_smul, zero_add]
        let κ := (α₁₂ * α₂₂ + α₁₃ * α₂₃) / (α₂₂ ^ 2 + α₂₃ ^ 2)
        have hc_2 : α₁₂ = κ * α₂₂ := by
          dsimp only [κ]
          rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hα2_pos)]
          dsimp only [Δ₂] at hΔ0
          linear_combination α₂₃ * hΔ0
        have hc_3 : α₁₃ = κ * α₂₃ := by
          dsimp only [κ]
          rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hα2_pos)]
          dsimp only [Δ₂] at hΔ0
          linear_combination -α₂₂ * hΔ0
        have hba_xi : b - a = κ • (α₂₂ • e₂ + α₂₃ • e₃) := by
          rw [hba_dec, hc_2, hc_3]; module
        rw [← hXiEq] at hba_xi
        have hκ0 : κ = 0 := hSlopeZero a b κ hba_xi ha_L0 hb_L0
        rw [hκ0, zero_smul] at hba_xi
        exact hab_ne (sub_eq_zero.mp hba_xi).symm
      let β₀ := (γ₂ * α₂₃ - γ₃ * α₂₂) / Δ₂
      let s₀ := (α₁₂ * γ₃ - α₁₃ * γ₂) / Δ₂
      have hv0_cramer : v₀ = β₀ • (b - a) + s₀ • (α₂₂ • e₂ + α₂₃ • e₃) := by
        have h2 : γ₂ = β₀ * α₁₂ + s₀ * α₂₂ := by
          dsimp only [β₀, s₀]; field_simp [hΔ₂_ne]; dsimp only [Δ₂]; ring
        have h3 : γ₃ = β₀ * α₁₃ + s₀ * α₂₃ := by
          dsimp only [β₀, s₀]; field_simp [hΔ₂_ne]; dsimp only [Δ₂]; ring
        rw [hv0_dec, hba_dec, h2, h3]
        module
      let D_den : ℝ := 1 + μ₁ + μ₂ + |β₀|
      have hD_pos : 0 < D_den := by dsimp [D_den]; linarith [abs_nonneg β₀]
      let δ : ℝ := (1 / 8 : ℝ) / D_den
      have hδ_pos : 0 < δ := div_pos (by norm_num) hD_pos
      have hδ_mul : δ * D_den = 1 / 8 := div_mul_cancel₀ _ (ne_of_gt hD_pos)
      have hδ_μ₁ : δ * μ₁ ≤ 1 / 8 := by
        calc δ * μ₁ ≤ δ * D_den := mul_le_mul_of_nonneg_left
              (by dsimp [D_den]; linarith [abs_nonneg β₀]) (le_of_lt hδ_pos)
          _ = 1 / 8 := hδ_mul
      have hδ_μ₂ : δ * μ₂ ≤ 1 / 8 := by
        calc δ * μ₂ ≤ δ * D_den := mul_le_mul_of_nonneg_left
              (by dsimp [D_den]; linarith [abs_nonneg β₀]) (le_of_lt hδ_pos)
          _ = 1 / 8 := hδ_mul
      have hδ_β : δ * |β₀| ≤ 1 / 8 := by
        calc δ * |β₀| ≤ δ * D_den := mul_le_mul_of_nonneg_left
              (by dsimp [D_den]; linarith) (le_of_lt hδ_pos)
          _ = 1 / 8 := hδ_mul
      have hβ_bounds : -(1 / 8 : ℝ) ≤ δ * β₀ ∧ δ * β₀ ≤ 1 / 8 := by
        have h1 : |δ * β₀| ≤ 1 / 8 := by rwa [abs_mul, abs_of_pos hδ_pos]
        exact abs_le.mp h1
      let w1a : ℝ := 1 / 2 - δ * μ₂ / 2 + δ * β₀
      let w1b : ℝ := 1 / 2 - δ * μ₂ / 2 - δ * β₀
      let w1c : ℝ := δ * μ₂
      let w2a : ℝ := 1 / 2 - δ * μ₁ / 2
      let w2c : ℝ := δ * μ₁
      let p₁_pt : R3 := w1a • a + w1b • b + w1c • c₁
      let p₂_pt : R3 := w2a • a + w2a • b + w2c • c₂
      have hw1_nonneg : 0 ≤ w1a ∧ 0 ≤ w1b ∧ 0 < w1c ∧ w1a + w1b + w1c = 1 :=
        ⟨by dsimp [w1a]; linarith [hβ_bounds.1],
         by dsimp [w1b]; linarith [hβ_bounds.2],
         mul_pos hδ_pos hμ₂_pos,
         by dsimp [w1a, w1b, w1c]; ring⟩
      have hw2_nonneg : 0 ≤ w2a ∧ 0 < w2c ∧ w2a + w2a + w2c = 1 :=
        ⟨by dsimp [w2a]; linarith,
         mul_pos hδ_pos hμ₁_pos,
         by dsimp [w2a, w2c]; ring⟩
      have hp1_τ₁ : p₁_pt ∈ annTriSet τ₁ := by
        have h1mw : 0 < 1 - w1c := by linarith [hw1_nonneg.2.2.2, hw1_nonneg.1, hw1_nonneg.2.1]
        let q_ab : R3 := (w1a / (1 - w1c)) • a + (w1b / (1 - w1c)) • b
        have hq_mem : q_ab ∈ annTriSet τ₁ := by
          rw [hτ₁_eq, annTriSet]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (div_nonneg hw1_nonneg.1 (le_of_lt h1mw))
            (div_nonneg hw1_nonneg.2.1 (le_of_lt h1mw))
            (by field_simp [ne_of_gt h1mw]; linarith [hw1_nonneg.2.2.2])
        have hp1_eq : p₁_pt = (1 - w1c) • q_ab + w1c • c₁ := by
          dsimp [p₁_pt, q_ab]
          have hne := ne_of_gt h1mw
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
        rw [hp1_eq]
        exact convex_convexHull ℝ _ hq_mem
          (subset_convexHull ℝ _ (by simp [c₁]))
          (le_of_lt h1mw) (le_of_lt hw1_nonneg.2.2.1) (by ring)
      have hp2_τ₂ : p₂_pt ∈ annTriSet τ₂ := by
        have h1mw : 0 < 1 - w2c := by linarith [hw2_nonneg.2.2, hw2_nonneg.1]
        have hM_mem : M ∈ annTriSet τ₂ := by
          rw [hτ₂_eq, annTriSet]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (by norm_num) (by norm_num) (by norm_num)
        have hp2_eq : p₂_pt = (1 - w2c) • M + w2c • c₂ := by
          dsimp [p₂_pt, M, w2a, w2c]; module
        rw [hp2_eq]
        exact convex_convexHull ℝ _ hM_mem
          (subset_convexHull ℝ _ (by simp [c₂]))
          (le_of_lt h1mw) (le_of_lt hw2_nonneg.2.1) (by ring)
      have hp1_L0 : max (min (ℓ_A_of t' p₁_pt) (ℓ_B_of t' p₁_pt)) (ℓ_C_of t' p₁_pt) = 0 := by
        have hcarr : p₁_pt ∈ annSurfCarrier (trisOf t') := ⟨τ₁, hτ₁_t', hp1_τ₁⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.2
      have hp2_L0 : max (min (ℓ_A_of t' p₂_pt) (ℓ_B_of t' p₂_pt)) (ℓ_C_of t' p₂_pt) = 0 := by
        have hcarr : p₂_pt ∈ annSurfCarrier (trisOf t') := ⟨τ₂, hτ₂_t', hp2_τ₂⟩
        rw [hSys_carr ht'_star] at hcarr
        exact hcarr.2
      have hp_diff : p₁_pt - p₂_pt = (δ * s₀) • (α₂₂ • e₂ + α₂₃ • e₃) := by
        calc p₁_pt - p₂_pt
            = δ • (v₀ - β₀ • (b - a)) := by
                dsimp [p₁_pt, p₂_pt, w1a, w1b, w1c, w2a, w2c, v₀, M]; module
          _ = δ • (s₀ • (α₂₂ • e₂ + α₂₃ • e₃)) := by
                rw [hv0_cramer]; congr 1; abel
          _ = (δ * s₀) • (α₂₂ • e₂ + α₂₃ • e₃) := by rw [smul_smul]
      rw [← hXiEq] at hp_diff
      have hδs0 : δ * s₀ = 0 := hSlopeZero p₂_pt p₁_pt (δ * s₀) hp_diff hp2_L0 hp1_L0
      rw [hδs0, zero_smul] at hp_diff
      have hp_eq : p₁_pt = p₂_pt := sub_eq_zero.mp hp_diff
      have hp1_inter : p₁_pt ∈ annTriSet τ₁ ∩ annTriSet τ₂ := ⟨hp1_τ₁, hp_eq ▸ hp2_τ₂⟩
      rw [hSys_conf ht'_star τ₁ hτ₁_t' τ₂ hτ₂_t'] at hp1_inter
      have hSubVerts : (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) ⊆ {a, b} := by
        intro x hx
        rw [hτ₁_eq, hτ₂_eq] at hx
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx.1 with h1 | h1 | h1
        · rcases hx.2 with h2 | h2 | h2
          · exact absurd (h1.symm.trans h2) hc12_ne
          · exact Or.inr h2
          · exact Or.inl h2
        · exact Or.inl h1
        · exact Or.inr h1
      have hp1_ab : p₁_pt ∈ convexHull ℝ ({a, b} : Set R3) :=
        convexHull_mono hSubVerts hp1_inter
      have hp1_Df : p₁_pt ∈ Δ_f :=
        convexHull_min (by
          intro x hx
          rcases hx with rfl | rfl
          · exact ha_Df
          · exact hb_Df) (convex_convexHull ℝ _) hp1_ab
      have hwp1_m_zero : csus_baryCoords K₀ p₁_pt (idx' m') = 0 := by
        obtain ⟨hp1_c, hp1_sub⟩ := (hMemDf p₁_pt).mp hp1_Df
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem hp1_c
        have hnm : idx' m' ∉ suppSimp p₁_pt := fun hm => hum_nf (hp1_sub hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ p₁_pt (idx' m')) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
      have hwp1_m_pos : 0 < csus_baryCoords K₀ p₁_pt (idx' m') := by
        have h3 := hBaryCombo3 ht'_K1 ha_Δ hb_Δ hc1_Δ
          hw1_nonneg.1 hw1_nonneg.2.1 (le_of_lt hw1_nonneg.2.2.1) hw1_nonneg.2.2.2
        have hval := congrFun h3 (idx' m')
        dsimp only [p₁_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
        rw [hval, hwa_m, hwb_m]
        have : w1c * μ₁ > 0 := mul_pos hw1_nonneg.2.2.1 hμ₁_pos
        linarith
      linarith

    
    let B_f0 : Finset (R3 × R3) :=
      ((annBdryEdges (trisOf t₀)).toFinset).filter (fun e => segment ℝ e.1 e.2 ⊆ Δ_f)
    have hEf_card : (E_undir.filter (fun s => suppSimp (edgeMid s) = f)).card = B_f0.card := by
      refine (Finset.card_bij (fun e _ => ({e.1, e.2} : Finset R3)) ?_ ?_ ?_).symm
      · intro e he
        obtain ⟨he_bdry, he_seg⟩ := Finset.mem_filter.mp he
        have he_dir0 : e ∈ annDirEdges (trisOf t₀) :=
          (List.mem_filter.mp (List.mem_toFinset.mp he_bdry)).1
        have he_dirS : e ∈ annDirEdges S := by
          obtain ⟨τ, hτ_0, he_c, _, _⟩ := hDirEdgeTri he_dir0
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ, List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτ_0⟩,
            by rcases he_c with rfl | rfl | rfl <;> simp⟩
        have he_ne := hDir_ne e he_dirS
        have hs_E : ({e.1, e.2} : Finset R3) ∈ E_undir :=
          Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he_dirS, rfl⟩
        have hs_Mix := hE_Mix _ hs_E
        have hmid_Df : edgeMid {e.1, e.2} ∈ Δ_f := by
          rw [hEdgeMidPair he_ne]
          apply he_seg
          rw [segment_eq_image]
          exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [smul_add]; norm_num⟩
        have hsub_f := ((hMemDf _).mp hmid_Df).2
        have hle3 : (suppSimp (edgeMid {e.1, e.2})).card ≤ 3 :=
          (Finset.card_le_card hsub_f).trans (le_of_eq hf_card)
        simp only [Mix, Finset.mem_union] at hs_Mix
        rcases hs_Mix with (hs1 | hs2) | hs3
        · exfalso
          have hEmp := (hMix1 _ hs1).1
          have hmem : ({e.1, e.2} : Finset R3) ∈
              E_undir.filter (fun s => suppSimp (edgeMid s) = suppSimp (edgeMid {e.1, e.2})) :=
            Finset.mem_filter.mpr ⟨hs_E, rfl⟩
          rw [hEmp] at hmem
          exact Finset.notMem_empty _ hmem
        · have hc3 : (suppSimp (edgeMid {e.1, e.2})).card = 3 :=
            ((Finset.mem_filter.mp hs2).2).1
          exact Finset.mem_filter.mpr ⟨hs_E,
            Finset.eq_of_subset_of_card_le hsub_f (by rw [hc3, hf_card])⟩
        · exfalso
          have hc4 : (suppSimp (edgeMid {e.1, e.2})).card = 4 :=
            ((Finset.mem_filter.mp hs3).2).1
          omega
      · intro e₁ he₁ e₂ he₂ hPairEq
        have he1_bdry := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
        have he2_bdry := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
        have he1_dir : e₁ ∈ annDirEdges (trisOf t₀) := (List.mem_filter.mp he1_bdry).1
        have he1_nrev : (e₁.2, e₁.1) ∉ annDirEdges (trisOf t₀) :=
          (by simpa only [annBdryEdges, List.mem_filter, decide_eq_true_eq] using he1_bdry : _ ∧ _).2
        have he2_dir : e₂ ∈ annDirEdges (trisOf t₀) := (List.mem_filter.mp he2_bdry).1
        have he2_ne : e₂.1 ≠ e₂.2 := by
          obtain ⟨τ, hτ_0, he_c, _, _⟩ := hDirEdgeTri he2_dir
          exact hDir_ne e₂ (by
            simp only [annDirEdges, List.mem_flatMap]
            exact ⟨τ, List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτ_0⟩,
              by rcases he_c with rfl | rfl | rfl <;> simp⟩)
        have hx1 : e₂.1 ∈ ({e₁.1, e₁.2} : Finset R3) := by rw [hPairEq]; simp
        have hx2 : e₂.2 ∈ ({e₁.1, e₁.2} : Finset R3) := by rw [hPairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
        · exact absurd (h1.trans h2.symm) he2_ne
        · exact (Prod.ext h1 h2).symm
        · exfalso
          have hrev : e₂ = (e₁.2, e₁.1) := Prod.ext h1 h2
          exact he1_nrev (hrev ▸ he2_dir)
        · exact absurd (h1.trans h2.symm) he2_ne
      · intro s hs
        obtain ⟨hs_E, hs_supp⟩ := Finset.mem_filter.mp hs
        rcases Finset.mem_image.mp hs_E with ⟨e', he'D, rfl⟩
        have he'_dirS := List.mem_toFinset.mp he'D
        have he'_ne := hDir_ne e' he'_dirS
        obtain ⟨τ', hτ'_S, he'_cases, he'1_τ, he'2_τ⟩ := hDirEdgeTri he'_dirS
        rcases List.mem_flatMap.mp hτ'_S with ⟨t', ht'_star, hτ'_t'⟩
        have ht'_K1 := hStarSubK1 ht'_star
        have he'_dir_t' : e' ∈ annDirEdges (trisOf t') := by
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ', hτ'_t', by rcases he'_cases with rfl | rfl | rfl <;> simp⟩
        have he'1_carr : e'.1 ∈ annSurfCarrier (trisOf t') :=
          ⟨τ', hτ'_t', subset_convexHull ℝ _ he'1_τ⟩
        have he'2_carr : e'.2 ∈ annSurfCarrier (trisOf t') :=
          ⟨τ', hτ'_t', subset_convexHull ℝ _ he'2_τ⟩
        rw [hSys_carr ht'_star] at he'1_carr he'2_carr
        have hmid_eq := hEdgeMidPair he'_ne
        rw [hmid_eq, smul_add] at hs_supp
        have hmid_Δ' : (1 / 2 : ℝ) • e'.1 + (1 / 2 : ℝ) • e'.2 ∈
            polyCellSet (tetCell (K₁.pos t'.1, K₁.pos t'.2.1, K₁.pos t'.2.2.1, K₁.pos t'.2.2.2)) := by
          rw [(hSys.1 t' ht'_K1).1]
          have h1 := he'1_carr.1; rw [(hSys.1 t' ht'_K1).1] at h1
          have h2 := he'2_carr.1; rw [(hSys.1 t' ht'_K1).1] at h2
          exact convex_convexHull ℝ _ h1 h2 (by norm_num) (by norm_num) (by norm_num)
        have hf_t' : f ⊆ tetFinset t' := by
          rw [← hs_supp]
          exact ((hMemDelta ht'_K1 _).mp hmid_Δ').2
        have hUnion : suppSimp e'.1 ∪ suppSimp e'.2 = f := by
          rw [← hs_supp]
          exact (hSuppCombo2 ht'_K1 he'1_carr.1 he'2_carr.1 (by norm_num) (by norm_num) (by norm_num)).symm
        have he'1_Df : e'.1 ∈ Δ_f :=
          (hMemDf e'.1).mpr ⟨((hMemDelta ht'_K1 e'.1).mp he'1_carr.1).1,
            Finset.subset_union_left.trans (le_of_eq hUnion)⟩
        have he'2_Df : e'.2 ∈ Δ_f :=
          (hMemDf e'.2).mpr ⟨((hMemDelta ht'_K1 e'.2).mp he'2_carr.1).1,
            Finset.subset_union_right.trans (le_of_eq hUnion)⟩
        have he'_bdry_t' : e' ∈ annBdryEdges (trisOf t') :=
          hNoRevOnFace ht'_star hf_t' he'_dir_t' he'1_Df he'2_Df
        obtain ⟨m', _, _, hFm'_eq, _, _, hUniq_m', _, _, _⟩ := hFaceData ht'_star hf_t'
        have hT9_t' := (hSys_T9 ht'_star e').mp he'_bdry_t'
        rcases hT9_t' with ⟨m₁, _, _, _, hseg_Fm1, _, hSeg_t'⟩
        have hm1_eq : m₁ = m' := by
          refine hUniq_m' m₁ ⟨(1 / 2 : ℝ) • e'.1 + (1 / 2 : ℝ) • e'.2, hs_supp, ?_⟩
          apply hseg_Fm1
          rw [segment_eq_image]
          exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
        subst hm1_eq
        rw [hFm'_eq] at hSeg_t'
        have hSeg_t0 : csus_sls_IsFaceSliceSeg Δ_f (ℓ_C_of t₀) (ℓ_A_of t₀) (ℓ_B_of t₀)
            (segment ℝ e'.1 e'.2) := by
          have hSS2 := hSys.2.2.1 t' ht'_star t₀ ht₀_star f hf_card hf_t' hf_sub_t0 (segment ℝ e'.1 e'.2)
          have hEqDf : ∀ (im : Finset R3), (∀ x, x ∈ im ↔ ∃ u ∈ f, K₁.pos u = x) →
              convexHull ℝ (im : Set R3) = Δ_f := by
            intro im him
            have heq : im = f.image K₁.pos := by ext x; simp only [him, Finset.mem_image]
            dsimp only [Δ_f]; rw [heq]
          rw [hEqDf _ (fun x => by simp only [Finset.mem_image]; rfl)] at hSS2
          exact hSS2.mp hSeg_t'
        let T₀ : Tet3 := (K₁.pos t₀.1, K₁.pos t₀.2.1, K₁.pos t₀.2.2.1, K₁.pos t₀.2.2.2)
        let idx₀ : Fin 4 → Fin K₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
        let vtx₀ : Fin 4 → R3 := ![T₀.1, T₀.2.1, T₀.2.2.1, T₀.2.2.2]
        let inV0₀ : Fin 4 → Bool := fun i => decide (idx₀ i ∈ V_S₁)
        obtain ⟨m₀, hum0_nf, _, hFm0_eq, hex_i0, hex_j0, _, hSlopeZero0, hXiNe0,
            ⟨p₁₀, e₂₀, e₃₀, em₀, hem0_eq, hDetBasis0, ⟨α₂₂₀, α₂₃₀, hXiEq0⟩, hDecomp0⟩⟩ :=
          hFaceData ht₀_star hf_sub_t0
        let V0_0 := (Finset.univ.erase m₀).filter (fun i => inV0₀ i = true)
        let V1_0 := (Finset.univ.erase m₀).filter (fun j => inV0₀ j = false)
        let ξ_Fm0 : R3 := ((V1_0.card : ℝ)⁻¹ • ∑ j ∈ V1_0, vtx₀ j) -
          ((V0_0.card : ℝ)⁻¹ • ∑ i ∈ V0_0, vtx₀ i)
        have hXiEq0' : ξ_Fm0 = α₂₂₀ • e₂₀ + α₂₃₀ • e₃₀ := hXiEq0
        have hXiNe0' : ξ_Fm0 ≠ 0 := hXiNe0
        have hSlopeZero0' : ∀ x y : R3, ∀ s : ℝ, y - x = s • ξ_Fm0 →
            max (min (ℓ_A_of t₀ x) (ℓ_B_of t₀ x)) (ℓ_C_of t₀ x) = 0 →
            max (min (ℓ_A_of t₀ y) (ℓ_B_of t₀ y)) (ℓ_C_of t₀ y) = 0 → s = 0 := hSlopeZero0
        have he'1_Δ0 : e'.1 ∈ polyCellSet (tetCell T₀) :=
          (hMemDelta ht₀_K1 e'.1).mpr ⟨((hMemDf e'.1).mp he'1_Df).1,
            ((hMemDf e'.1).mp he'1_Df).2.trans hf_sub_t0⟩
        have he'2_Δ0 : e'.2 ∈ polyCellSet (tetCell T₀) :=
          (hMemDelta ht₀_K1 e'.2).mpr ⟨((hMemDf e'.2).mp he'2_Df).1,
            ((hMemDf e'.2).mp he'2_Df).2.trans hf_sub_t0⟩
        have he'1_L0 : max (min (ℓ_A_of t₀ e'.1) (ℓ_B_of t₀ e'.1)) (ℓ_C_of t₀ e'.1) = 0 := by
          have hPsi1 : Ψ_K e'.1 = 1 / 2 :=
            ((hSys_psi ht'_star e'.1 he'1_carr.1).1).mp he'1_carr.2
          exact ((hSys_psi ht₀_star e'.1 he'1_Δ0).1).mpr hPsi1
        have he'2_L0 : max (min (ℓ_A_of t₀ e'.2) (ℓ_B_of t₀ e'.2)) (ℓ_C_of t₀ e'.2) = 0 := by
          have hPsi2 : Ψ_K e'.2 = 1 / 2 :=
            ((hSys_psi ht'_star e'.2 he'2_carr.1).1).mp he'2_carr.2
          exact ((hSys_psi ht₀_star e'.2 he'2_Δ0).1).mpr hPsi2
        have hw1_m0 : csus_baryCoords K₀ e'.1 (idx₀ m₀) = 0 := by
          obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem ((hMemDf e'.1).mp he'1_Df).1
          have hnm : idx₀ m₀ ∉ suppSimp e'.1 := fun hm => hum0_nf (((hMemDf e'.1).mp he'1_Df).2 hm)
          have hnlt : ¬ (0 < csus_baryCoords K₀ e'.1 (idx₀ m₀)) := by
            simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
          exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
        have hw2_m0 : csus_baryCoords K₀ e'.2 (idx₀ m₀) = 0 := by
          obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem ((hMemDf e'.2).mp he'2_Df).1
          have hnm : idx₀ m₀ ∉ suppSimp e'.2 := fun hm => hum0_nf (((hMemDf e'.2).mp he'2_Df).2 hm)
          have hnlt : ¬ (0 < csus_baryCoords K₀ e'.2 (idx₀ m₀)) := by
            simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
          exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
        obtain ⟨q₁₂, q₁₃, he'1_dec⟩ := hDecomp0 e'.1 he'1_Δ0
        obtain ⟨q₂₂, q₂₃, he'2_dec⟩ := hDecomp0 e'.2 he'2_Δ0
        rw [hw1_m0, zero_smul, add_zero] at he'1_dec
        rw [hw2_m0, zero_smul, add_zero] at he'2_dec
        have hDet_ne : det3Vec (vtx₀ m₀ - e'.1) ξ_Fm0 (e'.2 - e'.1) ≠ 0 := by
          have hv1 : vtx₀ m₀ - e'.1 = em₀ - (q₁₂ • e₂₀ + q₁₃ • e₃₀) := by
            rw [hem0_eq, ← he'1_dec]; abel
          have hv2 : e'.2 - e'.1 = (q₂₂ - q₁₂) • e₂₀ + (q₂₃ - q₁₃) • e₃₀ := by
            calc e'.2 - e'.1 = (e'.2 - p₁₀) - (e'.1 - p₁₀) := by abel
              _ = (q₂₂ • e₂₀ + q₂₃ • e₃₀) - (q₁₂ • e₂₀ + q₁₃ • e₃₀) := by rw [he'2_dec, he'1_dec]
              _ = (q₂₂ - q₁₂) • e₂₀ + (q₂₃ - q₁₃) • e₃₀ := by module
          rw [hv1, hXiEq0', hv2, hDetPlane]
          refine mul_ne_zero ?_ hDetBasis0
          intro h0
          have hα_pos : 0 < α₂₂₀ ^ 2 + α₂₃₀ ^ 2 := by
            by_contra hle
            have h0_22 : α₂₂₀ = 0 := by nlinarith
            have h0_23 : α₂₃₀ = 0 := by nlinarith
            apply hXiNe0'
            rw [hXiEq0', h0_22, h0_23, zero_smul, zero_smul, zero_add]
          let κ := ((q₂₂ - q₁₂) * α₂₂₀ + (q₂₃ - q₁₃) * α₂₃₀) / (α₂₂₀ ^ 2 + α₂₃₀ ^ 2)
          have hc2 : q₂₂ - q₁₂ = κ * α₂₂₀ := by
            dsimp only [κ]
            rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hα_pos)]
            linear_combination -α₂₃₀ * h0
          have hc3 : q₂₃ - q₁₃ = κ * α₂₃₀ := by
            dsimp only [κ]
            rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hα_pos)]
            linear_combination α₂₂₀ * h0
          have he_xi : e'.2 - e'.1 = κ • ξ_Fm0 := by
            rw [hv2, hXiEq0', hc2, hc3]; module
          have hκ0 := hSlopeZero0' e'.1 e'.2 κ he_xi he'1_L0 he'2_L0
          rw [hκ0, zero_smul] at he_xi
          exact he'_ne (sub_eq_zero.mp he_xi).symm
        let D_pos := (sgn * σ_ori) * det3Vec (vtx₀ m₀ - e'.1) ξ_Fm0 (e'.2 - e'.1)
        let D_neg := (sgn * σ_ori) * det3Vec (vtx₀ m₀ - e'.2) ξ_Fm0 (e'.1 - e'.2)
        have hD_ne : D_pos ≠ 0 := mul_ne_zero hTargetSgnNe hDet_ne
        have hD_anti : D_neg = -D_pos := by
          dsimp only [D_pos, D_neg]
          unfold det3Vec
          simp only [PiLp.sub_apply]
          ring
        have hseg_Df : segment ℝ e'.1 e'.2 ⊆ Δ_f :=
          (convex_convexHull ℝ _).segment_subset he'1_Df he'2_Df
        rcases lt_or_gt_of_ne hD_ne with hlt | hgt
        · have he'_in0 : e' ∈ annBdryEdges (trisOf t₀) := by
            rw [hSys_T9 ht₀_star e']
            refine ⟨m₀, hex_i0, hex_j0, he'_ne, ?_, hlt, ?_⟩
            · rwa [hFm0_eq]
            · rwa [hFm0_eq]
          exact ⟨e', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he'_in0, hseg_Df⟩, rfl⟩
        · have hlt_neg : D_neg < 0 := by linarith
          have hseg_rev : segment ℝ e'.2 e'.1 = segment ℝ e'.1 e'.2 := segment_symm ℝ e'.2 e'.1
          have he'_rev_in0 : (e'.2, e'.1) ∈ annBdryEdges (trisOf t₀) := by
            rw [hSys_T9 ht₀_star (e'.2, e'.1)]
            refine ⟨m₀, hex_i0, hex_j0, he'_ne.symm, ?_, hlt_neg, ?_⟩
            · rw [hFm0_eq, hseg_rev]; exact hseg_Df
            · rw [hFm0_eq, hseg_rev]; exact hSeg_t0
          exact ⟨(e'.2, e'.1), Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr he'_rev_in0, hseg_rev ▸ hseg_Df⟩, Finset.pair_comm e'.2 e'.1⟩

    
    let T₀ : Tet3 := (K₁.pos t₀.1, K₁.pos t₀.2.1, K₁.pos t₀.2.2.1, K₁.pos t₀.2.2.2)
    let Δ₀ := polyCellSet (tetCell T₀)
    let S_f : Set R3 := {y : R3 | y ∈ Δ_f ∧
      max (min (ℓ_A_of t₀ y) (ℓ_B_of t₀ y)) (ℓ_C_of t₀ y) = 0}
    let idx₀ : Fin 4 → Fin K₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
    let vtx₀ : Fin 4 → R3 := ![T₀.1, T₀.2.1, T₀.2.2.1, T₀.2.2.2]
    let inV0₀ : Fin 4 → Bool := fun i => decide (idx₀ i ∈ V_S₁)
    have hVtx0 : ∀ i : Fin 4, vtx₀ i = K₁.pos (idx₀ i) := by
      intro i; fin_cases i <;> rfl
    have hIdxOf0 : ∀ u ∈ f, ∃ i : Fin 4, idx₀ i = u := by
      intro u hu
      have h := hf_sub_t0 hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    let A₀ := f ∩ V_S₁
    let A₁ := f \ V_S₁
    have hA1_eq : A₁ = f ∩ L_sgn := by
      ext u
      simp only [A₁, Finset.mem_sdiff, Finset.mem_inter]
      refine ⟨fun ⟨huf, hnu⟩ => ⟨huf, ?_⟩,
        fun ⟨huf, huL⟩ => ⟨huf, fun huV => Finset.disjoint_left.mp hDisj_VL huV huL⟩⟩
      obtain ⟨j, rfl⟩ := hIdxOf0 u huf
      exact hSys_inL ht₀_star j (decide_eq_false hnu)
    have hA_card_sum : A₀.card + A₁.card = 3 := by
      have hu : A₀ ∪ A₁ = f := by
        ext x
        simp only [A₀, A₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ V_S₁ <;>
          simp only [hx, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or]
      have hd : Disjoint A₀ A₁ :=
        Finset.disjoint_left.mpr fun _ hx0 hx1 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx0).2
      rw [← Finset.card_union_of_disjoint hd, hu, hf_card]
    have hA0_pos : 1 ≤ A₀.card := Finset.card_pos.mpr hf_VS1
    have hA1_pos : 1 ≤ A₁.card := by rw [hA1_eq]; exact Finset.card_pos.mpr hf_Lsgn
    have hParamExists : ∃ (γ : ℝ → R3) (N_fn D_fn : R3 → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Δ₀, ∀ z ∈ Δ₀, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          N_fn (a • x + b • z) = a * N_fn x + b * N_fn z ∧
          D_fn (a • x + b • z) = a * D_fn x + b * D_fn z) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          γ u ∈ S_f ∧ 0 < D_fn (γ u) ∧ N_fn (γ u) / D_fn (γ u) = u ∧
          (suppSimp (γ u) = f ↔ 0 < u ∧ u < 1)) ∧
        (∀ y ∈ S_f,
          0 < D_fn y ∧ N_fn y / D_fn y ∈ Set.Icc (0 : ℝ) 1 ∧ γ (N_fn y / D_fn y) = y) := by
      have hVertProps0 : ∀ u ∈ A₀,
          ℓ_C_of t₀ (K₁.pos u) = -(1 / 2 : ℝ) ∧ ℓ_B_of t₀ (K₁.pos u) < 0 := by
        intro u hu
        obtain ⟨huf, huV⟩ := Finset.mem_inter.mp hu
        obtain ⟨i, rfl⟩ := hIdxOf0 u huf
        have hin : inV0₀ i = true := decide_eq_true huV
        have hC := hSys_LC ht₀_star i
        change ℓ_C_of t₀ (K₁.pos (idx₀ i)) = if inV0₀ i then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at hC
        rw [hin] at hC
        exact ⟨by simpa using hC, hSys_LB ht₀_star i hin⟩
      have hVertProps1' : ∀ v ∈ A₁, ℓ_C_of t₀ (K₁.pos v) = (1 / 2 : ℝ) ∧
          ∀ u ∈ A₀, 3 / 10 ≤ ℓ_A_of t₀ (K₁.pos v) - ℓ_A_of t₀ (K₁.pos u) ∧
                    3 / 10 ≤ ℓ_B_of t₀ (K₁.pos v) - ℓ_B_of t₀ (K₁.pos u) := by
        intro v hv
        obtain ⟨hvf, hnv⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨j, rfl⟩ := hIdxOf0 v hvf
        have hin_j : inV0₀ j = false := decide_eq_false hnv
        have hCj := hSys_LC ht₀_star j
        change ℓ_C_of t₀ (K₁.pos (idx₀ j)) = if inV0₀ j then -(1 / 2 : ℝ) else (1 / 2 : ℝ) at hCj
        rw [hin_j] at hCj
        refine ⟨by simpa using hCj, fun u hu => ?_⟩
        obtain ⟨huf, huV⟩ := Finset.mem_inter.mp hu
        obtain ⟨i, rfl⟩ := hIdxOf0 u huf
        have hin_i : inV0₀ i = true := decide_eq_true huV
        have hsl := hSys_slopes ht₀_star i j hin_i hin_j
        exact ⟨hsl.2.1, hsl.2.2⟩
      have hContGamma : ∀ (P₀ P₁ Q₀ Q₁ : R3),
          (∀ u ∈ Set.Icc (0 : ℝ) 1,
            let pu := (1 - u) • P₀ + u • P₁
            let qu := (1 - u) • Q₀ + u • Q₁
            3 / 10 ≤ ℓ_A_of t₀ qu - ℓ_A_of t₀ pu ∧
            3 / 10 ≤ ℓ_B_of t₀ qu - ℓ_B_of t₀ pu) →
          ContinuousOn (fun u : ℝ =>
            let pu := (1 - u) • P₀ + u • P₁
            let qu := (1 - u) • Q₀ + u • Q₁
            let ts := min (max (-ℓ_A_of t₀ pu / (ℓ_A_of t₀ qu - ℓ_A_of t₀ pu))
                               (-ℓ_B_of t₀ pu / (ℓ_B_of t₀ qu - ℓ_B_of t₀ pu))) (1 / 2)
            (1 - ts) • pu + ts • qu) (Set.Icc (0 : ℝ) 1) := by
        intro P₀ P₁ Q₀ Q₁ hSl
        let p_fn : ℝ → R3 := fun u => (1 - u) • P₀ + u • P₁
        let q_fn : ℝ → R3 := fun u => (1 - u) • Q₀ + u • Q₁
        have hp_cont : Continuous p_fn :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hq_cont : Continuous q_fn :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hAffLinCont : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (X₀ X₁ : R3),
            Continuous (fun u : ℝ => ℓ ((1 - u) • X₀ + u • X₁)) := by
          intro ℓ X₀ X₁
          have hEq : (fun u : ℝ => ℓ ((1 - u) • X₀ + u • X₁)) =
              (fun u : ℝ => (1 - u) * ℓ X₀ + u * ℓ X₁) := by
            funext u
            exact hAffCombo2 ℓ X₀ X₁ (1 - u) u (by ring)
          rw [hEq]
          exact ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        have hAp : Continuous (fun u => ℓ_A_of t₀ (p_fn u)) := hAffLinCont (ℓ_A_of t₀) P₀ P₁
        have hAq : Continuous (fun u => ℓ_A_of t₀ (q_fn u)) := hAffLinCont (ℓ_A_of t₀) Q₀ Q₁
        have hBp : Continuous (fun u => ℓ_B_of t₀ (p_fn u)) := hAffLinCont (ℓ_B_of t₀) P₀ P₁
        have hBq : Continuous (fun u => ℓ_B_of t₀ (q_fn u)) := hAffLinCont (ℓ_B_of t₀) Q₀ Q₁
        have hMaxOn : ∀ {g₁ g₂ : ℝ → ℝ},
            ContinuousOn g₁ (Set.Icc (0 : ℝ) 1) →
            ContinuousOn g₂ (Set.Icc (0 : ℝ) 1) →
            ContinuousOn (fun u => max (g₁ u) (g₂ u)) (Set.Icc (0 : ℝ) 1) := by
          intro g₁ g₂ hg₁ hg₂
          have hEq : (fun u => max (g₁ u) (g₂ u)) =
              (fun u => (g₁ u + g₂ u + ‖g₁ u - g₂ u‖) / 2) := by
            funext u
            rw [Real.norm_eq_abs]
            rcases le_total (g₁ u) (g₂ u) with h | h
            · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
            · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
          rw [hEq]
          exact ((hg₁.add hg₂).add (hg₁.sub hg₂).norm).div_const 2
        have hMinOn : ∀ {g₁ g₂ : ℝ → ℝ},
            ContinuousOn g₁ (Set.Icc (0 : ℝ) 1) →
            ContinuousOn g₂ (Set.Icc (0 : ℝ) 1) →
            ContinuousOn (fun u => min (g₁ u) (g₂ u)) (Set.Icc (0 : ℝ) 1) := by
          intro g₁ g₂ hg₁ hg₂
          have hEq : (fun u => min (g₁ u) (g₂ u)) =
              (fun u => (g₁ u + g₂ u - ‖g₁ u - g₂ u‖) / 2) := by
            funext u
            rw [Real.norm_eq_abs]
            rcases le_total (g₁ u) (g₂ u) with h | h
            · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
            · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
          rw [hEq]
          exact ((hg₁.add hg₂).sub (hg₁.sub hg₂).norm).div_const 2
        have hts_cont : ContinuousOn (fun u : ℝ =>
            min (max (-ℓ_A_of t₀ (p_fn u) / (ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u)))
                     (-ℓ_B_of t₀ (p_fn u) / (ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u)))) (1 / 2))
            (Set.Icc (0 : ℝ) 1) := by
          have hdA_c : ContinuousOn (fun u => -ℓ_A_of t₀ (p_fn u) / (ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u)))
              (Set.Icc (0 : ℝ) 1) :=
            hAp.neg.continuousOn.div (hAq.sub hAp).continuousOn
              (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num) (hSl u hu).1))
          have hdB_c : ContinuousOn (fun u => -ℓ_B_of t₀ (p_fn u) / (ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u)))
              (Set.Icc (0 : ℝ) 1) :=
            hBp.neg.continuousOn.div (hBq.sub hBp).continuousOn
              (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num) (hSl u hu).2))
          exact hMinOn (hMaxOn hdA_c hdB_c) continuousOn_const
        exact ((continuousOn_const.sub hts_cont).smul hp_cont.continuousOn).add
          (hts_cont.smul hq_cont.continuousOn)
      have hCardCases : (A₀.card = 1 ∧ A₁.card = 2) ∨ (A₀.card = 2 ∧ A₁.card = 1) := by omega
      rcases hCardCases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · 
        obtain ⟨u₀, hu0_eq⟩ := Finset.card_eq_one.mp hc0
        obtain ⟨v₁, v₂, hv12_ne, hv12_eq⟩ := Finset.card_eq_two.mp hc1
        have hf_eq3 : f = {u₀, v₁, v₂} := by
          have hu : f = A₀ ∪ A₁ := by
            ext x
            simp only [A₀, A₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases hx : x ∈ V_S₁ <;>
              simp only [hx, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or]
          rw [hu, hu0_eq, hv12_eq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        have hu0_A0 : u₀ ∈ A₀ := by rw [hu0_eq]; simp
        have hv1_A1 : v₁ ∈ A₁ := by rw [hv12_eq]; simp
        have hv2_A1 : v₂ ∈ A₁ := by rw [hv12_eq]; simp
        have hu0_v1 : u₀ ≠ v₁ := fun h =>
          (Finset.mem_sdiff.mp hv1_A1).2 (h ▸ (Finset.mem_inter.mp hu0_A0).2)
        have hu0_v2 : u₀ ≠ v₂ := fun h =>
          (Finset.mem_sdiff.mp hv2_A1).2 (h ▸ (Finset.mem_inter.mp hu0_A0).2)
        let P₀ := K₁.pos u₀
        let Q₀ := K₁.pos v₁
        let Q₁ := K₁.pos v₂
        let p_fn : ℝ → R3 := fun u => (1 - u) • P₀ + u • P₀
        let q_fn : ℝ → R3 := fun u => (1 - u) • Q₀ + u • Q₁
        let ts_fn : ℝ → ℝ := fun u =>
          min (max (-ℓ_A_of t₀ (p_fn u) / (ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u)))
                   (-ℓ_B_of t₀ (p_fn u) / (ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u)))) (1 / 2)
        let γ : ℝ → R3 := fun u => (1 - ts_fn u) • p_fn u + (ts_fn u) • q_fn u
        let N_fn : R3 → ℝ := fun y => csus_baryCoords K₀ y v₂
        let D_fn : R3 → ℝ := fun y => csus_baryCoords K₀ y v₁ + csus_baryCoords K₀ y v₂
        have hp_simp : ∀ u : ℝ, p_fn u = P₀ := fun u => by dsimp [p_fn]; module
        have hBranchU : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ℓ_C_of t₀ (p_fn u) = -(1 / 2 : ℝ) ∧
            ℓ_C_of t₀ (q_fn u) = (1 / 2 : ℝ) ∧
            ℓ_B_of t₀ (p_fn u) < 0 ∧
            3 / 10 ≤ ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u) ∧
            3 / 10 ≤ ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u) := by
          intro u ⟨hu0, hu1⟩
          obtain ⟨hCP, hBP⟩ := hVertProps0 u₀ hu0_A0
          obtain ⟨hCQ0, hsl0⟩ := hVertProps1' v₁ hv1_A1
          obtain ⟨hCQ1, hsl1⟩ := hVertProps1' v₂ hv2_A1
          obtain ⟨hdA0, hdB0⟩ := hsl0 u₀ hu0_A0
          obtain ⟨hdA1, hdB1⟩ := hsl1 u₀ hu0_A0
          rw [hp_simp u]
          refine ⟨hCP, ?_, hBP, ?_, ?_⟩
          · rw [hAffCombo2 (ℓ_C_of t₀) Q₀ Q₁ (1 - u) u (by ring), hCQ0, hCQ1]; ring
          · rw [hAffCombo2 (ℓ_A_of t₀) Q₀ Q₁ (1 - u) u (by ring)]; nlinarith
          · rw [hAffCombo2 (ℓ_B_of t₀) Q₀ Q₁ (1 - u) u (by ring)]; nlinarith
        have hThreeCoords : ∀ (u t : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
            let y := (1 - t) • P₀ + t • q_fn u
            y ∈ Δ_f ∧
            csus_baryCoords K₀ y = (fun k =>
              if k = u₀ then 1 - t
              else if k = v₁ then t * (1 - u)
              else if k = v₂ then t * u
              else 0) := by
          intro u t ⟨hu0, hu1⟩ ⟨ht0, ht1⟩ y
          let w_ut : Fin K₁.n → ℝ := fun k =>
            if k = u₀ then 1 - t
            else if k = v₁ then t * (1 - u)
            else if k = v₂ then t * u
            else 0
          have hw_car : w_ut ∈ K₁.carrier := by
            refine ⟨t₀, ht₀_K1, ?_, ?_, ?_⟩
            · intro k
              dsimp [w_ut]
              split_ifs <;> nlinarith
            · have hsub3 : ({u₀, v₁, v₂} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub3 (fun k _ hk => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                dsimp [w_ut]; rw [if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2])]
              rw [Finset.sum_insert (by simp [hu0_v1, hu0_v2]),
                  Finset.sum_pair hv12_ne]
              dsimp [w_ut]
              rw [if_pos rfl, if_neg hu0_v1.symm, if_pos rfl, if_neg hu0_v2.symm, if_neg hv12_ne.symm, if_pos rfl]
              ring
            · intro k hk
              have hnf : k ∉ f := fun h => hk (hf_sub_t0 h)
              rw [hf_eq3] at hnf
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnf
              dsimp [w_ut]
              rw [if_neg hnf.1, if_neg hnf.2.1, if_neg hnf.2.2]
          have hw_geom : K₁.geomMap w_ut = y := by
            unfold CombMan3.geomMap
            have hsub3 : ({u₀, v₁, v₂} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub3 (fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              dsimp [w_ut]; rw [if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2, zero_smul])]
            rw [Finset.sum_insert (by simp [hu0_v1, hu0_v2]),
                Finset.sum_pair hv12_ne]
            dsimp [w_ut, y, q_fn, P₀, Q₀, Q₁]
            rw [if_pos rfl, if_neg hu0_v1.symm, if_pos rfl, if_neg hu0_v2.symm, if_neg hv12_ne.symm, if_pos rfl]
            module
          have hbw := hBaryEq hw_car hw_geom
          refine ⟨?_, hbw⟩
          rw [hMemDf]
          refine ⟨by rw [← hImg_W]; exact ⟨w_ut, hw_car, hw_geom⟩, ?_⟩
          intro k hk
          have hpos : 0 < w_ut k := by
            have hm := (Finset.mem_filter.mp hk).2
            rwa [hbw] at hm
          rw [hf_eq3]
          by_contra hnk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnk
          dsimp [w_ut] at hpos
          rw [if_neg hnk.1, if_neg hnk.2.1, if_neg hnk.2.2] at hpos
          linarith
        refine ⟨γ, N_fn, D_fn, hContGamma P₀ P₀ Q₀ Q₁ (fun u hu => ⟨(hBranchU u hu).2.2.2.1, (hBranchU u hu).2.2.2.2⟩),
          ?_, ?_, ?_⟩
        · intro x hx z hz a b ha hb hab
          have hbc := hBaryCombo2 ht₀_K1 hx hz ha hb hab
          dsimp only [N_fn, D_fn]
          rw [hbc]
          constructor
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · intro u hu
          obtain ⟨hCP, hCQ, hBP, hdA, hdB⟩ := hBranchU u hu
          obtain ⟨ht_pos, ht_le, ht_iff⟩ :=
            hSegRoot (p_fn u) (q_fn u) (ℓ_C_of t₀) (ℓ_A_of t₀) (ℓ_B_of t₀) hCP hCQ hBP hdA hdB
          have ht_Icc : ts_fn u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_pos, by linarith⟩
          have hγ_eq : γ u = (1 - ts_fn u) • P₀ + (ts_fn u) • q_fn u := by
            dsimp [γ]; rw [hp_simp u]
          obtain ⟨hγ_Df, hbw⟩ := hThreeCoords u (ts_fn u) hu ht_Icc
          rw [← hγ_eq] at hγ_Df hbw
          have hL0 : max (min (ℓ_A_of t₀ (γ u)) (ℓ_B_of t₀ (γ u))) (ℓ_C_of t₀ (γ u)) = 0 :=
            (ht_iff (ts_fn u)).mpr rfl
          have hD_eq : D_fn (γ u) = ts_fn u := by
            dsimp only [D_fn]
            rw [hbw]
            dsimp only
            rw [if_neg hu0_v1.symm, if_pos rfl, if_neg hu0_v2.symm, if_neg hv12_ne.symm, if_pos rfl]
            ring
          have hN_eq : N_fn (γ u) = ts_fn u * u := by
            dsimp only [N_fn]
            rw [hbw]
            dsimp only
            rw [if_neg hu0_v2.symm, if_neg hv12_ne.symm, if_pos rfl]
          refine ⟨⟨hγ_Df, hL0⟩, hD_eq ▸ ht_pos, ?_, ?_⟩
          · rw [hN_eq, hD_eq, mul_div_cancel_left₀ u (ne_of_gt ht_pos)]
          · have h1t_pos : 0 < 1 - ts_fn u := by linarith
            rw [hf_eq3]
            constructor
            · intro hEq
              have hv1_in : v₁ ∈ suppSimp (γ u) := by rw [hEq]; simp
              have hv2_in : v₂ ∈ suppSimp (γ u) := by rw [hEq]; simp
              have hp1 : 0 < csus_baryCoords K₀ (γ u) v₁ := (Finset.mem_filter.mp hv1_in).2
              have hp2 : 0 < csus_baryCoords K₀ (γ u) v₂ := (Finset.mem_filter.mp hv2_in).2
              rw [hbw] at hp1 hp2
              dsimp only at hp1 hp2
              rw [if_neg hu0_v1.symm, if_pos rfl] at hp1
              rw [if_neg hu0_v2.symm, if_neg hv12_ne.symm, if_pos rfl] at hp2
              exact ⟨by nlinarith, by nlinarith⟩
            · rintro ⟨hu_pos, hu_lt1⟩
              ext k
              simp only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and, hbw,
                Finset.mem_insert, Finset.mem_singleton]
              by_cases hk0 : k = u₀
              · subst hk0; simp [h1t_pos]
              · by_cases hk1 : k = v₁
                · subst hk1
                  simp only [hk0, ↓reduceIte, true_or, or_true, iff_true]
                  exact mul_pos ht_pos (by linarith)
                · by_cases hk2 : k = v₂
                  · subst hk2
                    simp only [hk0, hk1, ↓reduceIte, or_true, iff_true]
                    exact mul_pos ht_pos hu_pos
                  · simp [hk0, hk1, hk2]
        · intro y ⟨hy_Df, hy_L0⟩
          obtain ⟨hy_core, hy_sub⟩ := (hMemDf y).mp hy_Df
          have hy_Δ0 : y ∈ Δ₀ := (hMemDelta ht₀_K1 y).mpr ⟨hy_core, hy_sub.trans hf_sub_t0⟩
          have hy_carr0 : y ∈ annSurfCarrier (trisOf t₀) := by
            rw [hSys_carr ht₀_star]
            exact ⟨hy_Δ0, hy_L0⟩
          rcases hy_carr0 with ⟨τ_y, hτy_0, hy_τy⟩
          have hy_Mix := hCarrierMix ⟨τ_y, List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτy_0⟩, hy_τy⟩
          have hy_Lsgn : (suppSimp y ∩ L_sgn).Nonempty := by
            simp only [Mix, Mix₁, Mix₂, Mix₃, mixSimps, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and] at hy_Mix
            rcases hy_Mix with (h1 | h2) | h3
            · exact h1.2.2.2
            · exact h2.2.2.2
            · exact h3.2.2.2
          obtain ⟨⟨_, _, hw_c⟩, hy_geom⟩ := hBaryMem hy_core
          let w := csus_baryCoords K₀ y
          have hDy_pos : 0 < D_fn y := by
            obtain ⟨z_l, hzl⟩ := hy_Lsgn
            obtain ⟨hzl_supp, hzl_L⟩ := Finset.mem_inter.mp hzl
            have hzl_A1 : z_l ∈ A₁ := by
              rw [hA1_eq]; exact Finset.mem_inter.mpr ⟨hy_sub hzl_supp, hzl_L⟩
            rw [hv12_eq] at hzl_A1
            have hw_pos : 0 < w z_l := (Finset.mem_filter.mp hzl_supp).2
            dsimp [D_fn, w] at hw_pos ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzl_A1
            rcases hzl_A1 with rfl | rfl
            · linarith [hw_c.1 v₂]
            · linarith [hw_c.1 v₁]
          let u_y := N_fn y / D_fn y
          have huy_Icc : u_y ∈ Set.Icc (0 : ℝ) 1 := by
            dsimp [u_y, N_fn, D_fn]
            exact ⟨div_nonneg (hw_c.1 v₂) (le_of_lt hDy_pos),
              (div_le_one hDy_pos).mpr (by linarith [hw_c.1 v₁])⟩
          have hw_zero : ∀ k : Fin K₁.n, k ∉ f → w k = 0 := by
            intro k hk
            have hnk : k ∉ suppSimp y := fun hm => hk (hy_sub hm)
            have hnlt : ¬ (0 < w k) := by
              simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnk
            exact le_antisymm (not_lt.mp hnlt) (hw_c.1 k)
          have hw_sum3 : w u₀ + w v₁ + w v₂ = 1 := by
            have hs : ∑ k ∈ f, w k = 1 := by
              calc ∑ k ∈ f, w k = ∑ k : Fin K₁.n, w k :=
                    Finset.sum_subset (Finset.subset_univ f) (fun k _ hk => hw_zero k hk)
                _ = 1 := hw_c.2.1
            rw [hf_eq3, Finset.sum_insert (by simp [hu0_v1, hu0_v2]), Finset.sum_pair hv12_ne] at hs
            linarith
          have hy_sum3 : y = w u₀ • P₀ + w v₁ • Q₀ + w v₂ • Q₁ := by
            have hs : y = ∑ k ∈ f, w k • K₁.pos k := by
              rw [← hy_geom]
              unfold CombMan3.geomMap
              exact (Finset.sum_subset (Finset.subset_univ f)
                (fun k _ hk => by change w k • K₁.pos k = 0; rw [hw_zero k hk, zero_smul])).symm
            rw [hs, hf_eq3, Finset.sum_insert (by simp [hu0_v1, hu0_v2]), Finset.sum_pair hv12_ne]
            dsimp [P₀, Q₀, Q₁]; abel
          let t_y := D_fn y
          have hy_ray : y = (1 - t_y) • p_fn u_y + t_y • q_fn u_y := by
            rw [hp_simp u_y, hy_sum3]
            have h1t : 1 - t_y = w u₀ := by dsimp [t_y, D_fn, w]; linarith
            have htv2 : t_y * u_y = w v₂ := by
              dsimp [t_y, u_y, N_fn, w]
              exact mul_div_cancel₀ _ (ne_of_gt hDy_pos)
            have htv1 : t_y * (1 - u_y) = w v₁ := by
              have : t_y = w v₁ + w v₂ := rfl
              linarith
            dsimp [q_fn]
            rw [h1t, smul_add, smul_smul, smul_smul, htv1, htv2]
            abel
          obtain ⟨hCP, hCQ, hBP, hdA, hdB⟩ := hBranchU u_y huy_Icc
          obtain ⟨_, _, ht_iff⟩ :=
            hSegRoot (p_fn u_y) (q_fn u_y) (ℓ_C_of t₀) (ℓ_A_of t₀) (ℓ_B_of t₀) hCP hCQ hBP hdA hdB
          have hty_eq : t_y = ts_fn u_y := (ht_iff t_y).mp (hy_ray ▸ hy_L0)
          refine ⟨hDy_pos, huy_Icc, ?_⟩
          dsimp [γ]
          rw [← hty_eq, ← hy_ray]
      · 
        obtain ⟨u₁, u₂, hu12_ne, hu12_eq⟩ := Finset.card_eq_two.mp hc0
        obtain ⟨v₀, hv0_eq⟩ := Finset.card_eq_one.mp hc1
        have hf_eq3 : f = {u₁, u₂, v₀} := by
          have hu : f = A₀ ∪ A₁ := by
            ext x
            simp only [A₀, A₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases hx : x ∈ V_S₁ <;>
              simp only [hx, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or]
          rw [hu, hu12_eq, hv0_eq]
          ext x; simp
        have hu1_A0 : u₁ ∈ A₀ := by rw [hu12_eq]; simp
        have hu2_A0 : u₂ ∈ A₀ := by rw [hu12_eq]; simp
        have hv0_A1 : v₀ ∈ A₁ := by rw [hv0_eq]; simp
        have hu1_v0 : u₁ ≠ v₀ := fun h =>
          (Finset.mem_sdiff.mp hv0_A1).2 (h ▸ (Finset.mem_inter.mp hu1_A0).2)
        have hu2_v0 : u₂ ≠ v₀ := fun h =>
          (Finset.mem_sdiff.mp hv0_A1).2 (h ▸ (Finset.mem_inter.mp hu2_A0).2)
        let P₀ := K₁.pos u₁
        let P₁ := K₁.pos u₂
        let Q₀ := K₁.pos v₀
        let p_fn : ℝ → R3 := fun u => (1 - u) • P₀ + u • P₁
        let q_fn : ℝ → R3 := fun u => (1 - u) • Q₀ + u • Q₀
        let ts_fn : ℝ → ℝ := fun u =>
          min (max (-ℓ_A_of t₀ (p_fn u) / (ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u)))
                   (-ℓ_B_of t₀ (p_fn u) / (ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u)))) (1 / 2)
        let γ : ℝ → R3 := fun u => (1 - ts_fn u) • p_fn u + (ts_fn u) • q_fn u
        let N_fn : R3 → ℝ := fun y => csus_baryCoords K₀ y u₂
        let D_fn : R3 → ℝ := fun y => csus_baryCoords K₀ y u₁ + csus_baryCoords K₀ y u₂
        have hq_simp : ∀ u : ℝ, q_fn u = Q₀ := fun u => by dsimp [q_fn]; module
        have hBranchU : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ℓ_C_of t₀ (p_fn u) = -(1 / 2 : ℝ) ∧
            ℓ_C_of t₀ (q_fn u) = (1 / 2 : ℝ) ∧
            ℓ_B_of t₀ (p_fn u) < 0 ∧
            3 / 10 ≤ ℓ_A_of t₀ (q_fn u) - ℓ_A_of t₀ (p_fn u) ∧
            3 / 10 ≤ ℓ_B_of t₀ (q_fn u) - ℓ_B_of t₀ (p_fn u) := by
          intro u ⟨hu0, hu1⟩
          obtain ⟨hCP0, hBP0⟩ := hVertProps0 u₁ hu1_A0
          obtain ⟨hCP1, hBP1⟩ := hVertProps0 u₂ hu2_A0
          obtain ⟨hCQ, hsl⟩ := hVertProps1' v₀ hv0_A1
          obtain ⟨hdA0, hdB0⟩ := hsl u₁ hu1_A0
          obtain ⟨hdA1, hdB1⟩ := hsl u₂ hu2_A0
          rw [hq_simp u]
          refine ⟨?_, hCQ, ?_, ?_, ?_⟩
          · rw [hAffCombo2 (ℓ_C_of t₀) P₀ P₁ (1 - u) u (by ring), hCP0, hCP1]; ring
          · rw [hAffCombo2 (ℓ_B_of t₀) P₀ P₁ (1 - u) u (by ring)]
            rcases eq_or_lt_of_le hu0 with rfl | hu_pos
            · linarith
            · nlinarith
          · rw [hAffCombo2 (ℓ_A_of t₀) P₀ P₁ (1 - u) u (by ring)]; nlinarith
          · rw [hAffCombo2 (ℓ_B_of t₀) P₀ P₁ (1 - u) u (by ring)]; nlinarith
        have hThreeCoords : ∀ (u t : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
            let y := (1 - t) • p_fn u + t • Q₀
            y ∈ Δ_f ∧
            csus_baryCoords K₀ y = (fun k =>
              if k = u₁ then (1 - t) * (1 - u)
              else if k = u₂ then (1 - t) * u
              else if k = v₀ then t
              else 0) := by
          intro u t ⟨hu0, hu1⟩ ⟨ht0, ht1⟩ y
          let w_ut : Fin K₁.n → ℝ := fun k =>
            if k = u₁ then (1 - t) * (1 - u)
            else if k = u₂ then (1 - t) * u
            else if k = v₀ then t
            else 0
          have hw_car : w_ut ∈ K₁.carrier := by
            refine ⟨t₀, ht₀_K1, ?_, ?_, ?_⟩
            · intro k
              dsimp [w_ut]
              split_ifs <;> nlinarith
            · have hsub3 : ({u₁, u₂, v₀} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub3 (fun k _ hk => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                dsimp [w_ut]; rw [if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2])]
              rw [Finset.sum_insert (by simp [hu12_ne, hu1_v0]),
                  Finset.sum_pair hu2_v0]
              dsimp [w_ut]
              rw [if_pos rfl, if_neg hu12_ne.symm, if_pos rfl, if_neg hu1_v0.symm, if_neg hu2_v0.symm, if_pos rfl]
              ring
            · intro k hk
              have hnf : k ∉ f := fun h => hk (hf_sub_t0 h)
              rw [hf_eq3] at hnf
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnf
              dsimp [w_ut]
              rw [if_neg hnf.1, if_neg hnf.2.1, if_neg hnf.2.2]
          have hw_geom : K₁.geomMap w_ut = y := by
            unfold CombMan3.geomMap
            have hsub3 : ({u₁, u₂, v₀} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub3 (fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              dsimp [w_ut]; rw [if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2, zero_smul])]
            rw [Finset.sum_insert (by simp [hu12_ne, hu1_v0]),
                Finset.sum_pair hu2_v0]
            dsimp [w_ut, y, p_fn, P₀, P₁, Q₀]
            rw [if_pos rfl, if_neg hu12_ne.symm, if_pos rfl, if_neg hu1_v0.symm, if_neg hu2_v0.symm, if_pos rfl]
            module
          have hbw := hBaryEq hw_car hw_geom
          refine ⟨?_, hbw⟩
          rw [hMemDf]
          refine ⟨by rw [← hImg_W]; exact ⟨w_ut, hw_car, hw_geom⟩, ?_⟩
          intro k hk
          have hpos : 0 < w_ut k := by
            have hm := (Finset.mem_filter.mp hk).2
            rwa [hbw] at hm
          rw [hf_eq3]
          by_contra hnk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnk
          dsimp [w_ut] at hpos
          rw [if_neg hnk.1, if_neg hnk.2.1, if_neg hnk.2.2] at hpos
          linarith
        refine ⟨γ, N_fn, D_fn, hContGamma P₀ P₁ Q₀ Q₀ (fun u hu => ⟨(hBranchU u hu).2.2.2.1, (hBranchU u hu).2.2.2.2⟩),
          ?_, ?_, ?_⟩
        · intro x hx z hz a b ha hb hab
          have hbc := hBaryCombo2 ht₀_K1 hx hz ha hb hab
          dsimp only [N_fn, D_fn]
          rw [hbc]
          constructor
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · intro u hu
          obtain ⟨hCP, hCQ, hBP, hdA, hdB⟩ := hBranchU u hu
          obtain ⟨ht_pos, ht_le, ht_iff⟩ :=
            hSegRoot (p_fn u) (q_fn u) (ℓ_C_of t₀) (ℓ_A_of t₀) (ℓ_B_of t₀) hCP hCQ hBP hdA hdB
          have ht_Icc : ts_fn u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_pos, by linarith⟩
          have h1t_pos : 0 < 1 - ts_fn u := by linarith
          have hγ_eq : γ u = (1 - ts_fn u) • p_fn u + (ts_fn u) • Q₀ := by
            dsimp [γ]; rw [hq_simp u]
          obtain ⟨hγ_Df, hbw⟩ := hThreeCoords u (ts_fn u) hu ht_Icc
          rw [← hγ_eq] at hγ_Df hbw
          have hL0 : max (min (ℓ_A_of t₀ (γ u)) (ℓ_B_of t₀ (γ u))) (ℓ_C_of t₀ (γ u)) = 0 :=
            (ht_iff (ts_fn u)).mpr rfl
          have hD_eq : D_fn (γ u) = 1 - ts_fn u := by
            dsimp only [D_fn]
            rw [hbw]
            dsimp only
            rw [if_pos rfl, if_neg hu12_ne.symm, if_pos rfl]
            ring
          have hN_eq : N_fn (γ u) = (1 - ts_fn u) * u := by
            dsimp only [N_fn]
            rw [hbw]
            dsimp only
            rw [if_neg hu12_ne.symm, if_pos rfl]
          refine ⟨⟨hγ_Df, hL0⟩, hD_eq ▸ h1t_pos, ?_, ?_⟩
          · rw [hN_eq, hD_eq, mul_div_cancel_left₀ u (ne_of_gt h1t_pos)]
          · rw [hf_eq3]
            constructor
            · intro hEq
              have hu1_in : u₁ ∈ suppSimp (γ u) := by rw [hEq]; simp
              have hu2_in : u₂ ∈ suppSimp (γ u) := by rw [hEq]; simp
              have hp1 : 0 < csus_baryCoords K₀ (γ u) u₁ := (Finset.mem_filter.mp hu1_in).2
              have hp2 : 0 < csus_baryCoords K₀ (γ u) u₂ := (Finset.mem_filter.mp hu2_in).2
              rw [hbw] at hp1 hp2
              dsimp only at hp1 hp2
              rw [if_pos rfl] at hp1
              rw [if_neg hu12_ne.symm, if_pos rfl] at hp2
              exact ⟨by nlinarith, by nlinarith⟩
            · rintro ⟨hu_pos, hu_lt1⟩
              ext k
              simp only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and, hbw,
                Finset.mem_insert, Finset.mem_singleton]
              by_cases hk1 : k = u₁
              · subst hk1
                simp only [↓reduceIte, true_or, iff_true]
                exact mul_pos h1t_pos (by linarith)
              · by_cases hk2 : k = u₂
                · subst hk2
                  simp only [hk1, ↓reduceIte, true_or, or_true, iff_true]
                  exact mul_pos h1t_pos hu_pos
                · by_cases hk0 : k = v₀
                  · subst hk0
                    simp only [hk1, hk2, ↓reduceIte, or_true, iff_true]
                    exact ht_pos
                  · simp [hk1, hk2, hk0]
        · intro y ⟨hy_Df, hy_L0⟩
          obtain ⟨hy_core, hy_sub⟩ := (hMemDf y).mp hy_Df
          have hy_Δ0 : y ∈ Δ₀ := (hMemDelta ht₀_K1 y).mpr ⟨hy_core, hy_sub.trans hf_sub_t0⟩
          have hy_carr0 : y ∈ annSurfCarrier (trisOf t₀) := by
            rw [hSys_carr ht₀_star]
            exact ⟨hy_Δ0, hy_L0⟩
          rcases hy_carr0 with ⟨τ_y, hτy_0, hy_τy⟩
          have hy_Mix := hCarrierMix ⟨τ_y, List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτy_0⟩, hy_τy⟩
          have hy_VS1 : (suppSimp y ∩ V_S₁).Nonempty := by
            simp only [Mix, Mix₁, Mix₂, Mix₃, mixSimps, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and] at hy_Mix
            rcases hy_Mix with (h1 | h2) | h3
            · exact h1.2.2.1
            · exact h2.2.2.1
            · exact h3.2.2.1
          obtain ⟨⟨_, _, hw_c⟩, hy_geom⟩ := hBaryMem hy_core
          let w := csus_baryCoords K₀ y
          have hDy_pos : 0 < D_fn y := by
            obtain ⟨z_v, hzv⟩ := hy_VS1
            obtain ⟨hzv_supp, hzv_V⟩ := Finset.mem_inter.mp hzv
            have hzv_A0 : z_v ∈ A₀ := Finset.mem_inter.mpr ⟨hy_sub hzv_supp, hzv_V⟩
            rw [hu12_eq] at hzv_A0
            have hw_pos : 0 < w z_v := (Finset.mem_filter.mp hzv_supp).2
            dsimp [D_fn, w] at hw_pos ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzv_A0
            rcases hzv_A0 with rfl | rfl
            · linarith [hw_c.1 u₂]
            · linarith [hw_c.1 u₁]
          let u_y := N_fn y / D_fn y
          have huy_Icc : u_y ∈ Set.Icc (0 : ℝ) 1 := by
            dsimp [u_y, N_fn, D_fn]
            exact ⟨div_nonneg (hw_c.1 u₂) (le_of_lt hDy_pos),
              (div_le_one hDy_pos).mpr (by linarith [hw_c.1 u₁])⟩
          have hw_zero : ∀ k : Fin K₁.n, k ∉ f → w k = 0 := by
            intro k hk
            have hnk : k ∉ suppSimp y := fun hm => hk (hy_sub hm)
            have hnlt : ¬ (0 < w k) := by
              simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnk
            exact le_antisymm (not_lt.mp hnlt) (hw_c.1 k)
          have hw_sum3 : w u₁ + w u₂ + w v₀ = 1 := by
            have hs : ∑ k ∈ f, w k = 1 := by
              calc ∑ k ∈ f, w k = ∑ k : Fin K₁.n, w k :=
                    Finset.sum_subset (Finset.subset_univ f) (fun k _ hk => hw_zero k hk)
                _ = 1 := hw_c.2.1
            rw [hf_eq3, Finset.sum_insert (by simp [hu12_ne, hu1_v0]), Finset.sum_pair hu2_v0] at hs
            linarith
          have hy_sum3 : y = w u₁ • P₀ + w u₂ • P₁ + w v₀ • Q₀ := by
            have hs : y = ∑ k ∈ f, w k • K₁.pos k := by
              rw [← hy_geom]
              unfold CombMan3.geomMap
              exact (Finset.sum_subset (Finset.subset_univ f)
                (fun k _ hk => by change w k • K₁.pos k = 0; rw [hw_zero k hk, zero_smul])).symm
            rw [hs, hf_eq3, Finset.sum_insert (by simp [hu12_ne, hu1_v0]), Finset.sum_pair hu2_v0]
            dsimp [P₀, P₁, Q₀]; abel
          let t_y := w v₀
          have h1ty : 1 - t_y = D_fn y := by dsimp [t_y, D_fn, w]; linarith
          have hy_ray : y = (1 - t_y) • p_fn u_y + t_y • q_fn u_y := by
            rw [hq_simp u_y, hy_sum3, h1ty]
            have hdu2 : D_fn y * u_y = w u₂ := by
              dsimp [u_y, N_fn, w]
              exact mul_div_cancel₀ _ (ne_of_gt hDy_pos)
            have hdu1 : D_fn y * (1 - u_y) = w u₁ := by
              have : D_fn y = w u₁ + w u₂ := rfl
              linarith
            dsimp [p_fn]
            rw [smul_add, smul_smul, smul_smul, hdu1, hdu2]
          obtain ⟨hCP, hCQ, hBP, hdA, hdB⟩ := hBranchU u_y huy_Icc
          obtain ⟨_, _, ht_iff⟩ :=
            hSegRoot (p_fn u_y) (q_fn u_y) (ℓ_C_of t₀) (ℓ_A_of t₀) (ℓ_B_of t₀) hCP hCQ hBP hdA hdB
          have hty_eq : t_y = ts_fn u_y := (ht_iff t_y).mp (hy_ray ▸ hy_L0)
          refine ⟨hDy_pos, huy_Icc, ?_⟩
          dsimp [γ]
          rw [← hty_eq, ← hy_ray]

    obtain ⟨γ, N_fn, D_fn, hCont_γ, hND_lin, hγ_fwd, hγ_inv⟩ := hParamExists
    let U_inv : R3 → ℝ := fun y => N_fn y / D_fn y

    
    obtain ⟨m₀, hum0_nf, _, _, _, _, _, _, _, _⟩ := hFaceData ht₀_star hf_sub_t0
    let C_f : Set R3 := ⋃ e ∈ B_f0, segment ℝ e.1 e.2
    have hCf_sub_Sf : C_f ⊆ S_f := by
      intro y hy
      simp only [C_f, Set.mem_iUnion] at hy
      rcases hy with ⟨e, he_Bf, hy_seg⟩
      obtain ⟨he_bdry, he_Df⟩ := Finset.mem_filter.mp he_Bf
      have he_dir0 : e ∈ annDirEdges (trisOf t₀) :=
        (List.mem_filter.mp (List.mem_toFinset.mp he_bdry)).1
      obtain ⟨τ, hτ_0, _, he1_τ, he2_τ⟩ := hDirEdgeTri he_dir0
      have hy_τ : y ∈ annTriSet τ :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ he1_τ) (subset_convexHull ℝ _ he2_τ) hy_seg
      have hy_carr : y ∈ annSurfCarrier (trisOf t₀) := ⟨τ, hτ_0, hy_τ⟩
      rw [hSys_carr ht₀_star] at hy_carr
      exact ⟨he_Df hy_seg, hy_carr.2⟩

    have hClosed_Cf : IsClosed C_f := by
      refine B_f0.finite_toSet.isClosed_biUnion fun e _ => ?_
      rw [segment_eq_image]
      exact (isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).isClosed

    have hSf_eq_Cf : S_f = C_f := by
      refine Set.Subset.antisymm ?_ hCf_sub_Sf
      intro y₀ hy₀
      obtain ⟨_, hu₀_Icc, hγ_u0⟩ := hγ_inv y₀ hy₀
      let u₀ := U_inv y₀
      have hγ_u0' : γ u₀ = y₀ := hγ_u0
      rw [← hγ_u0']
      rw [← hClosed_Cf.closure_eq, mem_closure_iff]
      intro O hOpen_O hγ0_O
      obtain ⟨ε, hε_pos, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_O (γ u₀) hγ0_O
      obtain ⟨δ, hδ_pos, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp hCont_γ u₀ hu₀_Icc ε hε_pos
      let d := min (1 / 2 : ℝ) (δ / 2)
      have hd_pos : 0 < d := lt_min (by norm_num) (by linarith)
      have hd_le_half : d ≤ 1 / 2 := min_le_left _ _
      have hd_le_δ : d ≤ δ / 2 := min_le_right _ _
      let u_lo : ℝ := if u₀ ≤ 1 / 2 then u₀ + d / 3 else u₀ - d / 2
      let u_hi : ℝ := if u₀ ≤ 1 / 2 then u₀ + d / 2 else u₀ - d / 3
      have hSubIoo : 0 < u_lo ∧ u_lo < u_hi ∧ u_hi < 1 ∧
          ∀ u ∈ Set.Icc u_lo u_hi, dist u u₀ < δ := by
        by_cases hu_le : u₀ ≤ 1 / 2
        · simp only [u_lo, u_hi, hu_le, ↓reduceIte]
          refine ⟨by linarith [hu₀_Icc.1], by linarith, by linarith, fun u ⟨h1, h2⟩ => ?_⟩
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith
        · simp only [u_lo, u_hi, hu_le, ↓reduceIte]
          refine ⟨by linarith, by linarith, by linarith [hu₀_Icc.2], fun u ⟨h1, h2⟩ => ?_⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith
      let L₀ := trisOf t₀
      let M_pts := L₀.length + 1
      let u_pt : Fin M_pts → ℝ := fun k =>
        u_lo + ((k.val + 1 : ℝ) / (M_pts + 1 : ℝ)) * (u_hi - u_lo)
      have hu_pt_in : ∀ k : Fin M_pts,
          u_pt k ∈ Set.Ioo (0 : ℝ) 1 ∧ γ (u_pt k) ∈ O ∧ γ (u_pt k) ∈ S_f := by
        intro k
        have hk_lt : (k.val + 1 : ℝ) < (M_pts + 1 : ℝ) := by
          exact_mod_cast Nat.add_lt_add_right k.isLt 1
        have hM_pos : (0 : ℝ) < (M_pts + 1 : ℝ) := by positivity
        have hfrac_pos : 0 < (k.val + 1 : ℝ) / (M_pts + 1 : ℝ) := div_pos (by positivity) hM_pos
        have hfrac_lt1 : (k.val + 1 : ℝ) / (M_pts + 1 : ℝ) < 1 := (div_lt_one hM_pos).mpr hk_lt
        have hlo_lt : u_lo < u_pt k := by
          dsimp [u_pt]; nlinarith [hSubIoo.2.1]
        have hlt_hi : u_pt k < u_hi := by
          dsimp [u_pt]; nlinarith [hSubIoo.2.1]
        have hIoo : u_pt k ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_trans hSubIoo.1 hlo_lt, lt_trans hlt_hi hSubIoo.2.2.1⟩
        have hIcc : u_pt k ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hIoo.1, le_of_lt hIoo.2⟩
        have hdist : dist (u_pt k) u₀ < δ :=
          hSubIoo.2.2.2 (u_pt k) ⟨le_of_lt hlo_lt, le_of_lt hlt_hi⟩
        exact ⟨hIoo, hBall_O (hCont_δ (u_pt k) hIcc hdist), (hγ_fwd (u_pt k) hIcc).1⟩
      have hTriIdx : ∀ k : Fin M_pts, ∃ j : Fin L₀.length, γ (u_pt k) ∈ annTriSet (L₀[j.val]'j.isLt) := by
        intro k
        obtain ⟨hDf_k, hL0_k⟩ := (hu_pt_in k).2.2
        have hΔ0_k : γ (u_pt k) ∈ Δ₀ :=
          (hMemDelta ht₀_K1 _).mpr ⟨((hMemDf _).mp hDf_k).1, ((hMemDf _).mp hDf_k).2.trans hf_sub_t0⟩
        have hcarr_k : γ (u_pt k) ∈ annSurfCarrier L₀ := by
          rw [hSys_carr ht₀_star]
          exact ⟨hΔ0_k, hL0_k⟩
        rcases hcarr_k with ⟨τ, hτ_L0, hmem_τ⟩
        obtain ⟨i_idx, hi_lt, hget_eq⟩ := List.mem_iff_getElem.mp hτ_L0
        exact ⟨⟨i_idx, hi_lt⟩, hget_eq.symm ▸ hmem_τ⟩
      let j_of : Fin M_pts → Fin L₀.length := fun k => Classical.choose (hTriIdx k)
      have hj_spec : ∀ k : Fin M_pts, γ (u_pt k) ∈ annTriSet (L₀[(j_of k).val]'(j_of k).isLt) :=
        fun k => Classical.choose_spec (hTriIdx k)
      have hCardLt : Fintype.card (Fin L₀.length) < Fintype.card (Fin M_pts) := by
        simp [M_pts]
      obtain ⟨k₁, k₂, hk12_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt j_of hCardLt
      let j₀ := j_of k₁
      let τ : AnnTri3 := L₀[j₀.val]'j₀.isLt
      have hτ_L0 : τ ∈ trisOf t₀ := List.getElem_mem _
      have hy1_τ : γ (u_pt k₁) ∈ annTriSet τ := hj_spec k₁
      have hy2_τ : γ (u_pt k₂) ∈ annTriSet τ := by
        have hEqTri : L₀[(j_of k₁).val]'(j_of k₁).isLt = L₀[(j_of k₂).val]'(j_of k₂).isLt :=
          congrArg (fun j : Fin L₀.length => L₀[j.val]'j.isLt) hj_eq
        dsimp only [τ, j₀]; rw [hEqTri]; exact hj_spec k₂
      have hu_ne : u_pt k₁ ≠ u_pt k₂ := by
        intro hEq
        dsimp [u_pt] at hEq
        have hsub_ne : u_hi - u_lo ≠ 0 := ne_of_gt (sub_pos.mpr hSubIoo.2.1)
        have hM_ne : (M_pts + 1 : ℝ) ≠ 0 := by positivity
        have hdiv_eq : ((k₁.val + 1 : ℝ) / (M_pts + 1 : ℝ)) =
            ((k₂.val + 1 : ℝ) / (M_pts + 1 : ℝ)) :=
          mul_right_cancel₀ hsub_ne (by linarith)
        have hval_eq : (k₁.val + 1 : ℝ) = (k₂.val + 1 : ℝ) := by
          field_simp [hM_ne] at hdiv_eq; linarith
        have hk_val : k₁.val = k₂.val := by exact_mod_cast (by linarith : (k₁.val : ℝ) = k₂.val)
        exact hk12_ne (Fin.ext hk_val)
      have hγ_ne : γ (u_pt k₁) ≠ γ (u_pt k₂) := by
        intro hEq
        have h1 := (hγ_fwd (u_pt k₁) ⟨le_of_lt (hu_pt_in k₁).1.1, le_of_lt (hu_pt_in k₁).1.2⟩).2.2.1
        have h2 := (hγ_fwd (u_pt k₂) ⟨le_of_lt (hu_pt_in k₂).1.1, le_of_lt (hu_pt_in k₂).1.2⟩).2.2.1
        rw [hEq] at h1
        exact hu_ne (h1.symm.trans h2)
      have hT7_0 := hSys_T7 ht₀_star τ hτ_L0
      have hOnSeg : ∀ k : Fin M_pts, γ (u_pt k) ∈ annTriSet τ →
          γ (u_pt k) ∈ segment ℝ τ.2.1 τ.2.2 := by
        intro k hk_τ
        have hk_Icc : u_pt k ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (hu_pt_in k).1.1, le_of_lt (hu_pt_in k).1.2⟩
        have hk_supp : suppSimp (γ (u_pt k)) = f :=
          ((hγ_fwd (u_pt k) hk_Icc).2.2.2).mpr (hu_pt_in k).1
        have hk_nint : γ (u_pt k) ∉ interior Δ₀ := by
          rw [hMemIntDelta ht₀_K1]
          intro hEq
          have hc := hf_card
          rw [← hk_supp, hEq, hTetCard4 ht₀_K1] at hc
          omega
        have hk_Δ0 : γ (u_pt k) ∈ Δ₀ :=
          (hMemDelta ht₀_K1 _).mpr
            ⟨((hMemDf _).mp (hu_pt_in k).2.2.1).1, hk_supp ▸ hf_sub_t0⟩
        have hbdry : γ (u_pt k) ∈ annTriSet τ ∩ (Δ₀ \ interior Δ₀) := ⟨hk_τ, hk_Δ0, hk_nint⟩
        rw [hT7_0.2.2.2.1] at hbdry
        exact hbdry.1
      have hseg1 := hOnSeg k₁ hy1_τ
      have hseg2 := hOnSeg k₂ hy2_τ
      rw [segment_eq_image] at hseg1 hseg2
      rcases hseg1 with ⟨s₁, ⟨hs1_0, hs1_1⟩, hs1_eq⟩
      rcases hseg2 with ⟨s₂, ⟨hs2_0, hs2_1⟩, hs2_eq⟩
      dsimp only at hs1_eq hs2_eq
      have hs12_ne : s₁ ≠ s₂ := fun hEq => hγ_ne (hs1_eq.symm.trans (hEq ▸ hs2_eq))
      have hw_zero_at : ∀ y ∈ Δ_f, csus_baryCoords K₀ y (idx₀ m₀) = 0 := by
        intro y hy
        obtain ⟨hy_c, hy_s⟩ := (hMemDf y).mp hy
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem hy_c
        have hnm : idx₀ m₀ ∉ suppSimp y := fun hm => hum0_nf (hy_s hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ y (idx₀ m₀)) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
      have hw_21_nonneg : 0 ≤ csus_baryCoords K₀ τ.2.1 (idx₀ m₀) :=
        (let ⟨⟨_, _, hwc⟩, _⟩ := hBaryMem ((hMemDelta ht₀_K1 τ.2.1).mp hT7_0.2.1).1; hwc.1 _)
      have hw_22_nonneg : 0 ≤ csus_baryCoords K₀ τ.2.2 (idx₀ m₀) :=
        (let ⟨⟨_, _, hwc⟩, _⟩ := hBaryMem ((hMemDelta ht₀_K1 τ.2.2).mp hT7_0.2.2.1).1; hwc.1 _)
      have hlin1 : (1 - s₁) * csus_baryCoords K₀ τ.2.1 (idx₀ m₀) +
          s₁ * csus_baryCoords K₀ τ.2.2 (idx₀ m₀) = 0 := by
        have hbc := congrFun (hBaryCombo2 ht₀_K1 hT7_0.2.1 hT7_0.2.2.1
          (a := 1 - s₁) (b := s₁) (by linarith) hs1_0 (by ring)) (idx₀ m₀)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbc
        rw [← hbc, hs1_eq]
        exact hw_zero_at _ (hu_pt_in k₁).2.2.1
      have hlin2 : (1 - s₂) * csus_baryCoords K₀ τ.2.1 (idx₀ m₀) +
          s₂ * csus_baryCoords K₀ τ.2.2 (idx₀ m₀) = 0 := by
        have hbc := congrFun (hBaryCombo2 ht₀_K1 hT7_0.2.1 hT7_0.2.2.1
          (a := 1 - s₂) (b := s₂) (by linarith) hs2_0 (by ring)) (idx₀ m₀)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbc
        rw [← hbc, hs2_eq]
        exact hw_zero_at _ (hu_pt_in k₂).2.2.1
      have hw_both_zero : csus_baryCoords K₀ τ.2.1 (idx₀ m₀) = 0 ∧
          csus_baryCoords K₀ τ.2.2 (idx₀ m₀) = 0 := by
        rcases lt_or_gt_of_ne hs12_ne with hlt | hgt
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      have hSubf_of_wm0 : ∀ z ∈ Δ₀, csus_baryCoords K₀ z (idx₀ m₀) = 0 → z ∈ Δ_f := by
        intro z hz_Δ0 hwm0
        obtain ⟨hz_c, hz_sub⟩ := (hMemDelta ht₀_K1 z).mp hz_Δ0
        refine (hMemDf z).mpr ⟨hz_c, fun u hu => ?_⟩
        have hu_tet := hz_sub hu
        obtain ⟨m_chk, hm_nf, hErImg, _, _, _, hUniq0, _, _, _⟩ := hFaceData ht₀_star hf_sub_t0
        have hm_eq : m₀ = m_chk := by
          by_contra hne
          have hin : idx₀ m₀ ∈ f := by
            rw [← hErImg]
            exact Finset.mem_image_of_mem idx₀ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₀⟩)
          exact hum0_nf hin
        rw [← hErImg, ← hm_eq]
        have hpos : 0 < csus_baryCoords K₀ z u := (Finset.mem_filter.mp hu).2
        have hu_ne_m0 : u ≠ idx₀ m₀ := fun hEq => by rw [hEq, hwm0] at hpos; linarith
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_tet
        have hi_ex : ∃ i : Fin 4, idx₀ i = u := by
          rcases hu_tet with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨i, rfl⟩ := hi_ex
        exact Finset.mem_image.mpr ⟨i,
          Finset.mem_erase.mpr ⟨fun h => hu_ne_m0 (h ▸ rfl), Finset.mem_univ i⟩, rfl⟩
      have h21_Df : τ.2.1 ∈ Δ_f := hSubf_of_wm0 τ.2.1 hT7_0.2.1 hw_both_zero.1
      have h22_Df : τ.2.2 ∈ Δ_f := hSubf_of_wm0 τ.2.2 hT7_0.2.2.1 hw_both_zero.2
      have hdir_21_22 : (τ.2.1, τ.2.2) ∈ annDirEdges (trisOf t₀) := by
        simp only [annDirEdges, List.mem_flatMap]
        exact ⟨τ, hτ_L0, by simp⟩
      have hbdry_21_22 : (τ.2.1, τ.2.2) ∈ annBdryEdges (trisOf t₀) :=
        hNoRevOnFace ht₀_star hf_sub_t0 hdir_21_22 h21_Df h22_Df
      have hseg_sub_Df : segment ℝ τ.2.1 τ.2.2 ⊆ Δ_f :=
        (convex_convexHull ℝ _).segment_subset h21_Df h22_Df
      have he_in_Bf0 : (τ.2.1, τ.2.2) ∈ B_f0 :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbdry_21_22, hseg_sub_Df⟩
      refine ⟨γ (u_pt k₁), (hu_pt_in k₁).2.1, ?_⟩
      simp only [C_f, Set.mem_iUnion]
      exact ⟨(τ.2.1, τ.2.2), he_in_Bf0, by rw [segment_eq_image]; exact ⟨s₁, ⟨hs1_0, hs1_1⟩, hs1_eq⟩⟩

    
    have hFracSeg : ∀ {p q : R3}, p ∈ Δ₀ → q ∈ Δ₀ → segment ℝ p q ⊆ S_f →
        U_inv p < U_inv q →
        U_inv '' segment ℝ p q = Set.Icc (U_inv p) (U_inv q) ∧
        U_inv '' openSegment ℝ p q = Set.Ioo (U_inv p) (U_inv q) := by
      intro p q hp_Δ hq_Δ hseg_Sf hupq
      have hp_Sf : p ∈ S_f := hseg_Sf (left_mem_segment ℝ p q)
      have hq_Sf : q ∈ S_f := hseg_Sf (right_mem_segment ℝ p q)
      have hDp : 0 < D_fn p := (hγ_inv p hp_Sf).1
      have hDq : 0 < D_fn q := (hγ_inv q hq_Sf).1
      let up := U_inv p
      let uq := U_inv q
      have hCross : 0 < N_fn q * D_fn p - N_fn p * D_fn q := by
        have hdiff : 0 < N_fn q / D_fn q - N_fn p / D_fn p := sub_pos.mpr hupq
        rw [div_sub_div _ _ (ne_of_gt hDq) (ne_of_gt hDp)] at hdiff
        have hden : 0 < D_fn q * D_fn p := mul_pos hDq hDp
        have hpos := (div_pos_iff_of_pos_right hden).mp hdiff
        linarith
      have hStepVal : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
          let z := a • p + b • q
          0 < D_fn z ∧
          U_inv z - up = b * (N_fn q * D_fn p - N_fn p * D_fn q) / (D_fn z * D_fn p) ∧
          uq - U_inv z = a * (N_fn q * D_fn p - N_fn p * D_fn q) / (D_fn q * D_fn z) := by
        intro a b ha hb hab z
        obtain ⟨hNz, hDz⟩ := hND_lin p hp_Δ q hq_Δ a b ha hb hab
        have hDz_pos : 0 < D_fn z := by
          rw [hDz]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 : 0 < a * D_fn p := mul_pos ha_pos hDp
            have h2 : 0 ≤ b * D_fn q := mul_nonneg hb (le_of_lt hDq)
            linarith
        refine ⟨hDz_pos, ?_, ?_⟩
        · dsimp only [U_inv, up]
          rw [hNz]
          have h1 : a = 1 - b := by linarith
          have hDz' : D_fn z = (1 - b) * D_fn p + b * D_fn q := by rw [hDz, h1]
          field_simp [ne_of_gt hDz_pos, ne_of_gt hDp]
          rw [hDz', h1]; ring
        · dsimp only [U_inv, uq]
          rw [hNz]
          have h2 : b = 1 - a := by linarith
          have hDz' : D_fn z = a * D_fn p + (1 - a) * D_fn q := by rw [hDz, h2]
          field_simp [ne_of_gt hDz_pos, ne_of_gt hDq]
          rw [hDz', h2]; ring
      have hInvAt : ∀ u ∈ Set.Icc up uq,
          let den := (u - up) * D_fn p + (uq - u) * D_fn q
          let s := (u - up) * D_fn p / den
          0 < den ∧
          (u ∈ Set.Ioo up uq → 0 < s ∧ s < 1) ∧
          0 ≤ s ∧ s ≤ 1 ∧
          U_inv ((1 - s) • p + s • q) = u := by
        intro u ⟨hlo, hhi⟩ den s
        have hden_pos : 0 < den := by
          dsimp only [den]
          rcases eq_or_lt_of_le hlo with rfl | hlo_pos
          · have h1 : 0 < (uq - up) * D_fn q := mul_pos (sub_pos.mpr hupq) hDq
            linarith
          · have h1 : 0 < (u - up) * D_fn p := mul_pos (sub_pos.mpr hlo_pos) hDp
            have h2 : 0 ≤ (uq - u) * D_fn q := mul_nonneg (by linarith) (le_of_lt hDq)
            linarith
        have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (by linarith) (le_of_lt hDp)) (le_of_lt hden_pos)
        have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by
          dsimp [den]
          have : 0 ≤ (uq - u) * D_fn q := mul_nonneg (by linarith) (le_of_lt hDq)
          linarith)
        have hs_Ioo : u ∈ Set.Ioo up uq → 0 < s ∧ s < 1 := by
          rintro ⟨hlo', hhi'⟩
          refine ⟨div_pos (mul_pos (by linarith) hDp) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
          dsimp [den]
          have : 0 < (uq - u) * D_fn q := mul_pos (by linarith) hDq
          linarith
        obtain ⟨hNz, hDz⟩ := hND_lin p hp_Δ q hq_Δ (1 - s) s (by linarith) hs0 (by ring)
        refine ⟨hden_pos, hs_Ioo, hs0, hs1, ?_⟩
        dsimp only [U_inv]
        rw [hNz, hDz]
        have hNp : N_fn p = up * D_fn p := by
          dsimp [up, U_inv]; exact (div_mul_cancel₀ _ (ne_of_gt hDp)).symm
        have hNq : N_fn q = uq * D_fn q := by
          dsimp [uq, U_inv]; exact (div_mul_cancel₀ _ (ne_of_gt hDq)).symm
        rw [hNp, hNq]
        have h1ms : 1 - s = (uq - u) * D_fn q / den := by
          dsimp only [s]
          rw [one_sub_div (ne_of_gt hden_pos)]
          congr 1
          dsimp only [den]
          ring
        rw [h1ms]
        dsimp only [s]
        have hden_ne := ne_of_gt hden_pos
        have hnum_den : ((uq - u) * D_fn q / den * D_fn p + (u - up) * D_fn p / den * D_fn q) =
            (D_fn p * D_fn q * (uq - up)) / den := by
          field_simp [hden_ne]; ring
        have htop_den : ((uq - u) * D_fn q / den * (up * D_fn p) + (u - up) * D_fn p / den * (uq * D_fn q)) =
            u * ((D_fn p * D_fn q * (uq - up)) / den) := by
          field_simp [hden_ne]; ring
        have hfac_ne : (D_fn p * D_fn q * (uq - up)) / den ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hDp) (ne_of_gt hDq))
            (ne_of_gt (sub_pos.mpr hupq))) hden_ne
        rw [htop_den, hnum_den, mul_div_cancel_right₀ u hfac_ne]
      refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨z, hz_seg, rfl⟩
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        obtain ⟨hDz_pos, hd1, hd2⟩ := hStepVal (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
        have hge : 0 ≤ U_inv ((1 - s) • p + s • q) - up := by
          rw [hd1]
          exact div_nonneg (mul_nonneg hs0 (le_of_lt hCross)) (le_of_lt (mul_pos hDz_pos hDp))
        have hle : 0 ≤ uq - U_inv ((1 - s) • p + s • q) := by
          rw [hd2]
          exact div_nonneg (mul_nonneg (by linarith) (le_of_lt hCross)) (le_of_lt (mul_pos hDq hDz_pos))
        exact ⟨by linarith, by linarith⟩
      · intro u hu
        obtain ⟨_, _, hs0, hs1, hEq⟩ := hInvAt u hu
        refine ⟨_, ?_, hEq⟩
        rw [segment_eq_image]
        exact ⟨_, ⟨hs0, hs1⟩, rfl⟩
      · rintro _ ⟨z, hz_oseg, rfl⟩
        rw [openSegment_eq_image] at hz_oseg
        rcases hz_oseg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        obtain ⟨hDz_pos, hd1, hd2⟩ := hStepVal (a := 1 - s) (b := s) (by linarith) (le_of_lt hs0) (by ring)
        have hgt : 0 < U_inv ((1 - s) • p + s • q) - up := by
          rw [hd1]
          exact div_pos (mul_pos hs0 hCross) (mul_pos hDz_pos hDp)
        have hlt : 0 < uq - U_inv ((1 - s) • p + s • q) := by
          rw [hd2]
          exact div_pos (mul_pos (by linarith) hCross) (mul_pos hDq hDz_pos)
        exact ⟨by linarith, by linarith⟩
      · intro u hu
        obtain ⟨_, hs_Ioo, _, _, hEq⟩ := hInvAt u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
        obtain ⟨hs0_pos, hs1_lt⟩ := hs_Ioo hu
        refine ⟨(1 - _) • p + _ • q, ?_, hEq⟩
        rw [openSegment_eq_image]
        exact ⟨_, ⟨hs0_pos, hs1_lt⟩, rfl⟩

    let a_of : R3 × R3 → ℝ := fun e => min (U_inv e.1) (U_inv e.2)
    let b_of : R3 × R3 → ℝ := fun e => max (U_inv e.1) (U_inv e.2)
    have hEdgeIntProps : ∀ e ∈ B_f0,
        e.1 ≠ e.2 ∧
        e.1 ∈ S_f ∧ e.2 ∈ S_f ∧
        0 ≤ a_of e ∧ a_of e < b_of e ∧ b_of e ≤ 1 ∧
        U_inv '' segment ℝ e.1 e.2 = Set.Icc (a_of e) (b_of e) ∧
        U_inv '' openSegment ℝ e.1 e.2 = Set.Ioo (a_of e) (b_of e) := by
      intro e he
      have he_seg_Sf : segment ℝ e.1 e.2 ⊆ S_f := fun y hy =>
        hCf_sub_Sf (by simp only [C_f, Set.mem_iUnion]; exact ⟨e, he, hy⟩)
      have he1_Sf : e.1 ∈ S_f := he_seg_Sf (left_mem_segment ℝ e.1 e.2)
      have he2_Sf : e.2 ∈ S_f := he_seg_Sf (right_mem_segment ℝ e.1 e.2)
      obtain ⟨_, hu1_Icc, hγ1⟩ := hγ_inv e.1 he1_Sf
      obtain ⟨_, hu2_Icc, hγ2⟩ := hγ_inv e.2 he2_Sf
      have he_dir0 : e ∈ annDirEdges (trisOf t₀) :=
        (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1
      have he_ne : e.1 ≠ e.2 := by
        obtain ⟨τ, hτ_0, he_c, _, _⟩ := hDirEdgeTri he_dir0
        exact hDir_ne e (by
          simp only [annDirEdges, List.mem_flatMap]
          exact ⟨τ, List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτ_0⟩,
            by rcases he_c with rfl | rfl | rfl <;> simp⟩)
      have hu_ne : U_inv e.1 ≠ U_inv e.2 := fun hEq =>
        he_ne (hγ1.symm.trans ((congrArg γ hEq).trans hγ2))
      have he1_Δ0 : e.1 ∈ Δ₀ :=
        (hMemDelta ht₀_K1 e.1).mpr ⟨((hMemDf e.1).mp he1_Sf.1).1,
          ((hMemDf e.1).mp he1_Sf.1).2.trans hf_sub_t0⟩
      have he2_Δ0 : e.2 ∈ Δ₀ :=
        (hMemDelta ht₀_K1 e.2).mpr ⟨((hMemDf e.2).mp he2_Sf.1).1,
          ((hMemDf e.2).mp he2_Sf.1).2.trans hf_sub_t0⟩
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · obtain ⟨hIcc, hIoo⟩ := hFracSeg he1_Δ0 he2_Δ0 he_seg_Sf hlt
        dsimp only [a_of, b_of]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact ⟨he_ne, he1_Sf, he2_Sf, hu1_Icc.1, hlt, hu2_Icc.2, hIcc, hIoo⟩
      · have hseg_symm : segment ℝ e.2 e.1 ⊆ S_f := (segment_symm ℝ e.1 e.2) ▸ he_seg_Sf
        obtain ⟨hIcc, hIoo⟩ := hFracSeg he2_Δ0 he1_Δ0 hseg_symm hgt
        rw [segment_symm ℝ e.2 e.1] at hIcc
        rw [openSegment_symm ℝ e.2 e.1] at hIoo
        dsimp only [a_of, b_of]
        rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        exact ⟨he_ne, he1_Sf, he2_Sf, hu2_Icc.1, hgt, hu1_Icc.2, hIcc, hIoo⟩

    
    have hDisjOpen : ∀ e₁ ∈ B_f0, ∀ e₂ ∈ B_f0, e₁ ≠ e₂ →
        Disjoint (Set.Ioo (a_of e₁) (b_of e₁)) (Set.Ioo (a_of e₂) (b_of e₂)) := by
      intro e₁ he₁ e₂ he₂ he12_ne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨he1_ne, _, _, _, _, _, _, hIoo1⟩ := hEdgeIntProps e₁ he₁
      obtain ⟨he2_ne, _, _, _, _, _, _, hIoo2⟩ := hEdgeIntProps e₂ he₂
      rw [← hIoo1] at hu₁
      rw [← hIoo2] at hu₂
      rcases hu₁ with ⟨y₁, hy1_oseg, hy1_u⟩
      rcases hu₂ with ⟨y₂, hy2_oseg, hy2_u⟩
      have hy1_Sf : y₁ ∈ S_f :=
        hCf_sub_Sf (by
          simp only [C_f, Set.mem_iUnion]
          exact ⟨e₁, he₁, openSegment_subset_segment ℝ e₁.1 e₁.2 hy1_oseg⟩)
      have hy2_Sf : y₂ ∈ S_f :=
        hCf_sub_Sf (by
          simp only [C_f, Set.mem_iUnion]
          exact ⟨e₂, he₂, openSegment_subset_segment ℝ e₂.1 e₂.2 hy2_oseg⟩)
      have hy_eq : y₁ = y₂ :=
        (hγ_inv y₁ hy1_Sf).2.2.symm.trans ((congrArg γ (hy1_u.trans hy2_u.symm)).trans (hγ_inv y₂ hy2_Sf).2.2)
      subst hy_eq
      have he1_bdry := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
      have he2_bdry := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
      have he1_dir0 : e₁ ∈ annDirEdges (trisOf t₀) := (List.mem_filter.mp he1_bdry).1
      have he2_dir0 : e₂ ∈ annDirEdges (trisOf t₀) := (List.mem_filter.mp he2_bdry).1
      obtain ⟨τ₁, hτ₁_0, he1_c, _, _⟩ := hDirEdgeTri he1_dir0
      obtain ⟨τ₂, hτ₂_0, he2_c, _, _⟩ := hDirEdgeTri he2_dir0
      have hT7_1 := hSys_T7 ht₀_star τ₁ hτ₁_0
      have hT7_2 := hSys_T7 ht₀_star τ₂ hτ₂_0
      have hnint_Df : ∀ x ∈ Δ_f, x ∉ interior Δ₀ := by
        intro x hx
        rw [hMemIntDelta ht₀_K1]
        intro hEq
        have hsub := ((hMemDf x).mp hx).2
        rw [hEq] at hsub
        have hle := Finset.card_le_card hsub
        rw [hTetCard4 ht₀_K1, hf_card] at hle
        omega
      have hτ₁_eq : τ₁ = (τ₁.1, e₁.1, e₁.2) := by
        rcases he1_c with hEq | hEq | hEq
        · have h1 : e₁.1 = τ₁.1 := congrArg Prod.fst hEq
          exact absurd (h1 ▸ hT7_1.1) (hnint_Df e₁.1 ((Finset.mem_filter.mp he₁).2 (left_mem_segment ℝ _ _)))
        · exact Prod.ext rfl hEq.symm
        · have h2 : e₁.2 = τ₁.1 := congrArg Prod.snd hEq
          exact absurd (h2 ▸ hT7_1.1) (hnint_Df e₁.2 ((Finset.mem_filter.mp he₁).2 (right_mem_segment ℝ _ _)))
      have hτ₂_eq : τ₂ = (τ₂.1, e₂.1, e₂.2) := by
        rcases he2_c with hEq | hEq | hEq
        · have h1 : e₂.1 = τ₂.1 := congrArg Prod.fst hEq
          exact absurd (h1 ▸ hT7_2.1) (hnint_Df e₂.1 ((Finset.mem_filter.mp he₂).2 (left_mem_segment ℝ _ _)))
        · exact Prod.ext rfl hEq.symm
        · have h2 : e₂.2 = τ₂.1 := congrArg Prod.snd hEq
          exact absurd (h2 ▸ hT7_2.1) (hnint_Df e₂.2 ((Finset.mem_filter.mp he₂).2 (right_mem_segment ℝ _ _)))
      have hPairNe : ({e₁.1, e₁.2} : Set R3) ≠ {e₂.1, e₂.2} := by
        intro hSetEq
        have hx1 : e₂.1 ∈ ({e₁.1, e₁.2} : Set R3) := by rw [hSetEq]; simp
        have hx2 : e₂.2 ∈ ({e₁.1, e₁.2} : Set R3) := by rw [hSetEq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
        rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
        · exact he2_ne (h1.trans h2.symm)
        · exact he12_ne (Prod.ext h1 h2).symm
        · have hrev : e₂ = (e₁.2, e₁.1) := Prod.ext h1 h2
          have hnrev : (e₁.2, e₁.1) ∉ annDirEdges (trisOf t₀) :=
            (by simpa only [annBdryEdges, List.mem_filter, decide_eq_true_eq] using he1_bdry : _ ∧ _).2
          exact hnrev (hrev ▸ he2_dir0)
        · exact he2_ne (h1.trans h2.symm)
      have hy1_inter : y₁ ∈ annTriSet τ₁ ∩ annTriSet τ₂ := by
        refine ⟨?_, ?_⟩
        · rw [hτ₁_eq, annTriSet]
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (openSegment_subset_segment ℝ _ _ hy1_oseg)
        · rw [hτ₂_eq, annTriSet]
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (openSegment_subset_segment ℝ _ _ hy2_oseg)
      rw [hSys_conf ht₀_star τ₁ hτ₁_0 τ₂ hτ₂_0] at hy1_inter
      let I_set : Set R3 := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}
      have hNotBoth : ¬ (e₁.1 ∈ I_set ∧ e₁.2 ∈ I_set) := by
        rintro ⟨hm1, hm2⟩
        have hm1' := hm1.2; rw [hτ₂_eq] at hm1'
        have hm2' := hm2.2; rw [hτ₂_eq] at hm2'
        have hne1_c2 : e₁.1 ≠ τ₂.1 := fun hEq =>
          hnint_Df e₁.1 ((Finset.mem_filter.mp he₁).2 (left_mem_segment ℝ _ _)) (hEq ▸ hT7_2.1)
        have hne2_c2 : e₁.2 ≠ τ₂.1 := fun hEq =>
          hnint_Df e₁.2 ((Finset.mem_filter.mp he₁).2 (right_mem_segment ℝ _ _)) (hEq ▸ hT7_2.1)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1' hm2'
        have h1_in : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) :=
          hm1'.resolve_left hne1_c2
        have h2_in : e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) :=
          hm2'.resolve_left hne2_c2
        apply hPairNe
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_in h2_in ⊢
        rcases h1_in with h1 | h1 <;> rcases h2_in with h2 | h2
        · exact absurd (h1.trans h2.symm) he1_ne
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm
        · exact absurd (h1.trans h2.symm) he1_ne
      let q_pt : R3 := if e₁.1 ∈ I_set then e₁.1 else e₁.2
      have hI_sub : I_set ⊆ ({τ₁.1, q_pt} : Set R3) := by
        intro z hz
        have hz1 := hz.1; rw [hτ₁_eq] at hz1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · right; dsimp [q_pt]; rw [if_pos hz]
        · right; dsimp [q_pt]
          by_cases h1 : e₁.1 ∈ I_set
          · exact absurd ⟨h1, hz⟩ hNotBoth
          · rw [if_neg h1]
      have hy1_seg_cq : y₁ ∈ segment ℝ τ₁.1 q_pt := by
        rw [← convexHull_pair]
        exact convexHull_mono hI_sub hy1_inter
      rw [segment_eq_image] at hy1_seg_cq
      rcases hy1_seg_cq with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      dsimp only at hθ_eq
      have hq_Df : q_pt ∈ Δ_f := by
        dsimp [q_pt]; split_ifs
        · exact (Finset.mem_filter.mp he₁).2 (left_mem_segment ℝ _ _)
        · exact (Finset.mem_filter.mp he₁).2 (right_mem_segment ℝ _ _)
      have hq_Δ0 : q_pt ∈ Δ₀ :=
        (hMemDelta ht₀_K1 q_pt).mpr ⟨((hMemDf q_pt).mp hq_Df).1,
          ((hMemDf q_pt).mp hq_Df).2.trans hf_sub_t0⟩
      have hw_zero_Df : ∀ x ∈ Δ_f, csus_baryCoords K₀ x (idx₀ m₀) = 0 := by
        intro x hx
        obtain ⟨hx_c, hx_s⟩ := (hMemDf x).mp hx
        obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem hx_c
        have hnm : idx₀ m₀ ∉ suppSimp x := fun hm => hum0_nf (hx_s hm)
        have hnlt : ¬ (0 < csus_baryCoords K₀ x (idx₀ m₀)) := by
          simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
        exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
      have hw_c1_pos : 0 < csus_baryCoords K₀ τ₁.1 (idx₀ m₀) := by
        have hm : idx₀ m₀ ∈ suppSimp τ₁.1 := by
          rw [(hMemIntDelta ht₀_K1 τ₁.1).mp hT7_1.1]
          fin_cases m₀ <;> simp [idx₀, tetFinset]
        exact (Finset.mem_filter.mp hm).2
      have hbc := congrFun (hBaryCombo2 ht₀_K1 (interior_subset hT7_1.1) hq_Δ0
        (a := 1 - θ) (b := θ) (by linarith) hθ0 (by ring)) (idx₀ m₀)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbc
      rw [hθ_eq, hw_zero_Df y₁ hy1_Sf.1, hw_zero_Df q_pt hq_Df] at hbc
      have hθ_one : θ = 1 := by nlinarith
      subst hθ_one
      simp only [sub_self, zero_smul, one_smul, zero_add] at hθ_eq
      have hu_in_Ioo : U_inv y₁ ∈ Set.Ioo (a_of e₁) (b_of e₁) := by
        rw [← hIoo1]
        exact ⟨y₁, hy1_oseg, rfl⟩
      rw [← hθ_eq] at hu_in_Ioo
      dsimp [q_pt] at hu_in_Ioo
      split_ifs at hu_in_Ioo
      · rcases le_total (U_inv e₁.1) (U_inv e₁.2) with hle | hle
        · have hm := min_eq_left hle
          dsimp [a_of] at hu_in_Ioo
          linarith [hu_in_Ioo.1]
        · have hmx := max_eq_left hle
          dsimp [b_of] at hu_in_Ioo
          linarith [hu_in_Ioo.2]
      · rcases le_total (U_inv e₁.1) (U_inv e₁.2) with hle | hle
        · have hmx := max_eq_right hle
          dsimp [b_of] at hu_in_Ioo
          linarith [hu_in_Ioo.2]
        · have hm := min_eq_right hle
          dsimp [a_of] at hu_in_Ioo
          linarith [hu_in_Ioo.1]

    
    let W_int : Finset ℝ :=
      ((B_f0.image a_of) ∪ (B_f0.image b_of)).filter (fun u => 0 < u ∧ u < 1)
    have hVf_card : (V.filter (fun v => suppSimp v = f)).card = W_int.card := by
      refine Finset.card_bij (fun v _ => U_inv v) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hv_V, hv_supp⟩ := Finset.mem_filter.mp hv
        obtain ⟨τ, hτ_S, hv_τ⟩ := hVertMemTri (List.mem_toFinset.mp hv_V)
        rcases List.mem_flatMap.mp hτ_S with ⟨t', ht'_star, hτ_t'⟩
        have ht'_K1 := hStarSubK1 ht'_star
        have hT7' := hSys_T7 ht'_star τ hτ_t'
        have hv_ne_c : v ≠ τ.1 := by
          intro hEq
          have hs4 := (hMemIntDelta ht'_K1 τ.1).mp hT7'.1
          have hc := hf_card
          rw [← hv_supp, hEq, hs4, hTetCard4 ht'_K1] at hc
          omega
        have hv_21_22 : v = τ.2.1 ∨ v = τ.2.2 := by
          rcases hv_τ with rfl | h2 | h3
          · exact absurd rfl hv_ne_c
          · exact Or.inl h2
          · exact Or.inr h3
        have hv_carr' : v ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hv_τ⟩
        rw [hSys_carr ht'_star] at hv_carr'
        have hv_Psi : Ψ_K v = 1 / 2 :=
          ((hSys_psi ht'_star v hv_carr'.1).1).mp hv_carr'.2
        have hv_core : v ∈ W_core := ((hMemDelta ht'_K1 v).mp hv_carr'.1).1
        have hv_Df : v ∈ Δ_f := (hMemDf v).mpr ⟨hv_core, le_of_eq hv_supp⟩
        have hv_Δ0 : v ∈ Δ₀ := (hMemDelta ht₀_K1 v).mpr ⟨hv_core, hv_supp ▸ hf_sub_t0⟩
        have hv_L0 : max (min (ℓ_A_of t₀ v) (ℓ_B_of t₀ v)) (ℓ_C_of t₀ v) = 0 :=
          ((hSys_psi ht₀_star v hv_Δ0).1).mpr hv_Psi
        have hv_Sf : v ∈ S_f := ⟨hv_Df, hv_L0⟩
        obtain ⟨_, huv_Icc, hγ_uv⟩ := hγ_inv v hv_Sf
        have huv_Ioo : 0 < U_inv v ∧ U_inv v < 1 :=
          ((hγ_fwd (U_inv v) huv_Icc).2.2.2).mp (hγ_uv.symm ▸ hv_supp)
        have hv_Cf : v ∈ C_f := hSf_eq_Cf ▸ hv_Sf
        simp only [C_f, Set.mem_iUnion] at hv_Cf
        rcases hv_Cf with ⟨e, he_Bf, hv_seg⟩
        have he_dir0 : e ∈ annDirEdges (trisOf t₀) :=
          (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp he_Bf).1)).1
        obtain ⟨τ₀, hτ₀_0, he_c0, _, _⟩ := hDirEdgeTri he_dir0
        have hT7_0 := hSys_T7 ht₀_star τ₀ hτ₀_0
        have hnint_Df : ∀ x ∈ Δ_f, x ∉ interior Δ₀ := by
          intro x hx
          rw [hMemIntDelta ht₀_K1]
          intro hEq
          have hsub := ((hMemDf x).mp hx).2
          rw [hEq] at hsub
          have hle := Finset.card_le_card hsub
          rw [hTetCard4 ht₀_K1, hf_card] at hle
          omega
        have hτ₀_eq : τ₀ = (τ₀.1, e.1, e.2) := by
          rcases he_c0 with hEq | hEq | hEq
          · have h1 : e.1 = τ₀.1 := congrArg Prod.fst hEq
            exact absurd (h1 ▸ hT7_0.1) (hnint_Df e.1 ((Finset.mem_filter.mp he_Bf).2 (left_mem_segment ℝ _ _)))
          · exact Prod.ext rfl hEq.symm
          · have h2 : e.2 = τ₀.1 := congrArg Prod.snd hEq
            exact absurd (h2 ▸ hT7_0.1) (hnint_Df e.2 ((Finset.mem_filter.mp he_Bf).2 (right_mem_segment ℝ _ _)))
        have hτ₀_S : τ₀ ∈ S := List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτ₀_0⟩
        have hv_inter : v ∈ annTriSet τ ∩ annTriSet τ₀ := by
          refine ⟨subset_convexHull ℝ _ hv_τ, ?_⟩
          rw [hτ₀_eq, annTriSet]
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hv_seg
        rw [hPre.2.2.2 τ hτ_S τ₀ hτ₀_S] at hv_inter
        let I_v : Set R3 := ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {τ₀.1, τ₀.2.1, τ₀.2.2}
        have he_ne := (hEdgeIntProps e he_Bf).1
        have hv_in_pair : v = e.1 ∨ v = e.2 := by
          by_cases hBoth : e.1 ∈ I_v ∧ e.2 ∈ I_v
          · have h1_τ := hBoth.1.1
            have h2_τ := hBoth.2.1
            have hne1_c : e.1 ≠ τ.1 := by
              intro hEq
              have hs4 := (hMemIntDelta ht'_K1 τ.1).mp hT7'.1
              have hsub := ((hMemDf e.1).mp ((Finset.mem_filter.mp he_Bf).2 (left_mem_segment ℝ _ _))).2
              rw [hEq, hs4] at hsub
              have hle := Finset.card_le_card hsub
              rw [hTetCard4 ht'_K1, hf_card] at hle
              omega
            have hne2_c : e.2 ≠ τ.1 := by
              intro hEq
              have hs4 := (hMemIntDelta ht'_K1 τ.1).mp hT7'.1
              have hsub := ((hMemDf e.2).mp ((Finset.mem_filter.mp he_Bf).2 (right_mem_segment ℝ _ _))).2
              rw [hEq, hs4] at hsub
              have hle := Finset.card_le_card hsub
              rw [hTetCard4 ht'_K1, hf_card] at hle
              omega
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_τ h2_τ
            have h1_2 : e.1 = τ.2.1 ∨ e.1 = τ.2.2 := h1_τ.resolve_left hne1_c
            have h2_2 : e.2 = τ.2.1 ∨ e.2 = τ.2.2 := h2_τ.resolve_left hne2_c
            rcases h1_2 with h1 | h1 <;> rcases h2_2 with h2 | h2
            · exact absurd (h1.trans h2.symm) he_ne
            · rcases hv_21_22 with rfl | rfl
              · exact Or.inl h1.symm
              · exact Or.inr h2.symm
            · rcases hv_21_22 with rfl | rfl
              · exact Or.inr h2.symm
              · exact Or.inl h1.symm
            · exact absurd (h1.trans h2.symm) he_ne
          · let q_v : R3 := if e.1 ∈ I_v then e.1 else e.2
            have hIv_sub : I_v ⊆ ({τ₀.1, q_v} : Set R3) := by
              intro z hz
              have hz2 := hz.2; rw [hτ₀_eq] at hz2
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2 ⊢
              rcases hz2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · right; dsimp [q_v]; rw [if_pos hz]
              · right; dsimp [q_v]
                by_cases h1 : e.1 ∈ I_v
                · exact absurd ⟨h1, hz⟩ hBoth
                · rw [if_neg h1]
            have hv_seg_cq : v ∈ segment ℝ τ₀.1 q_v := by
              rw [← convexHull_pair]
              exact convexHull_mono hIv_sub hv_inter
            rw [segment_eq_image] at hv_seg_cq
            rcases hv_seg_cq with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
            dsimp only at hθ_eq
            have hqv_Df : q_v ∈ Δ_f := by
              dsimp [q_v]; split_ifs
              · exact (Finset.mem_filter.mp he_Bf).2 (left_mem_segment ℝ _ _)
              · exact (Finset.mem_filter.mp he_Bf).2 (right_mem_segment ℝ _ _)
            have hqv_Δ0 : q_v ∈ Δ₀ :=
              (hMemDelta ht₀_K1 q_v).mpr ⟨((hMemDf q_v).mp hqv_Df).1,
                ((hMemDf q_v).mp hqv_Df).2.trans hf_sub_t0⟩
            have hw_zero_Df : ∀ x ∈ Δ_f, csus_baryCoords K₀ x (idx₀ m₀) = 0 := by
              intro x hx
              obtain ⟨hx_c, hx_s⟩ := (hMemDf x).mp hx
              obtain ⟨⟨_, _, hw_c⟩, _⟩ := hBaryMem hx_c
              have hnm : idx₀ m₀ ∉ suppSimp x := fun hm => hum0_nf (hx_s hm)
              have hnlt : ¬ (0 < csus_baryCoords K₀ x (idx₀ m₀)) := by
                simpa only [suppSimp, Finset.mem_filter, Finset.mem_univ, true_and] using hnm
              exact le_antisymm (not_lt.mp hnlt) (hw_c.1 _)
            have hw_c0_pos : 0 < csus_baryCoords K₀ τ₀.1 (idx₀ m₀) := by
              have hm : idx₀ m₀ ∈ suppSimp τ₀.1 := by
                rw [(hMemIntDelta ht₀_K1 τ₀.1).mp hT7_0.1]
                fin_cases m₀ <;> simp [idx₀, tetFinset]
              exact (Finset.mem_filter.mp hm).2
            have hbc := congrFun (hBaryCombo2 ht₀_K1 (interior_subset hT7_0.1) hqv_Δ0
              (a := 1 - θ) (b := θ) (by linarith) hθ0 (by ring)) (idx₀ m₀)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbc
            rw [hθ_eq, hw_zero_Df v hv_Df, hw_zero_Df q_v hqv_Df] at hbc
            have hθ_one : θ = 1 := by nlinarith
            subst hθ_one
            simp only [sub_self, zero_smul, one_smul, zero_add] at hθ_eq
            rw [← hθ_eq]
            dsimp [q_v]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
        have huv_mem_ab : U_inv v ∈ B_f0.image a_of ∪ B_f0.image b_of := by
          simp only [Finset.mem_union, Finset.mem_image]
          rcases hv_in_pair with rfl | rfl
          · rcases le_total (U_inv e.1) (U_inv e.2) with hle | hle
            · exact Or.inl ⟨e, he_Bf, min_eq_left hle⟩
            · exact Or.inr ⟨e, he_Bf, max_eq_left hle⟩
          · rcases le_total (U_inv e.1) (U_inv e.2) with hle | hle
            · exact Or.inr ⟨e, he_Bf, max_eq_right hle⟩
            · exact Or.inl ⟨e, he_Bf, min_eq_right hle⟩
        exact Finset.mem_filter.mpr ⟨huv_mem_ab, huv_Ioo⟩
      · intro v₁ hv₁ v₂ hv₂ hUeq
        have h1_Sf : v₁ ∈ S_f := by
          obtain ⟨hv1_V, hv1_supp⟩ := Finset.mem_filter.mp hv₁
          obtain ⟨τ, hτ_S, hv_τ⟩ := hVertMemTri (List.mem_toFinset.mp hv1_V)
          rcases List.mem_flatMap.mp hτ_S with ⟨t', ht'_star, hτ_t'⟩
          have hcarr : v₁ ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hv_τ⟩
          rw [hSys_carr ht'_star] at hcarr
          have hv_core := ((hMemDelta (hStarSubK1 ht'_star) v₁).mp hcarr.1).1
          have hv_Δ0 : v₁ ∈ Δ₀ := (hMemDelta ht₀_K1 v₁).mpr ⟨hv_core, hv1_supp ▸ hf_sub_t0⟩
          exact ⟨(hMemDf v₁).mpr ⟨hv_core, le_of_eq hv1_supp⟩,
            ((hSys_psi ht₀_star v₁ hv_Δ0).1).mpr
              (((hSys_psi ht'_star v₁ hcarr.1).1).mp hcarr.2)⟩
        have h2_Sf : v₂ ∈ S_f := by
          obtain ⟨hv2_V, hv2_supp⟩ := Finset.mem_filter.mp hv₂
          obtain ⟨τ, hτ_S, hv_τ⟩ := hVertMemTri (List.mem_toFinset.mp hv2_V)
          rcases List.mem_flatMap.mp hτ_S with ⟨t', ht'_star, hτ_t'⟩
          have hcarr : v₂ ∈ annSurfCarrier (trisOf t') := ⟨τ, hτ_t', subset_convexHull ℝ _ hv_τ⟩
          rw [hSys_carr ht'_star] at hcarr
          have hv_core := ((hMemDelta (hStarSubK1 ht'_star) v₂).mp hcarr.1).1
          have hv_Δ0 : v₂ ∈ Δ₀ := (hMemDelta ht₀_K1 v₂).mpr ⟨hv_core, hv2_supp ▸ hf_sub_t0⟩
          exact ⟨(hMemDf v₂).mpr ⟨hv_core, le_of_eq hv2_supp⟩,
            ((hSys_psi ht₀_star v₂ hv_Δ0).1).mpr
              (((hSys_psi ht'_star v₂ hcarr.1).1).mp hcarr.2)⟩
        exact (hγ_inv v₁ h1_Sf).2.2.symm.trans ((congrArg γ hUeq).trans (hγ_inv v₂ h2_Sf).2.2)
      · intro u hu
        obtain ⟨hu_ab, hu_Ioo⟩ := Finset.mem_filter.mp hu
        have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu_Ioo.1, le_of_lt hu_Ioo.2⟩
        have hγu_supp : suppSimp (γ u) = f := ((hγ_fwd u hu_Icc).2.2.2).mpr hu_Ioo
        have hU_γu : U_inv (γ u) = u := (hγ_fwd u hu_Icc).2.2.1
        have hEndV : ∀ e ∈ B_f0, e.1 ∈ V ∧ e.2 ∈ V := by
          intro e he
          have he_dir0 : e ∈ annDirEdges (trisOf t₀) :=
            (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1
          obtain ⟨τ, hτ_0, _, he1_τ, he2_τ⟩ := hDirEdgeTri he_dir0
          have hτ_S : τ ∈ S := List.mem_flatMap.mpr ⟨t₀, ht₀_star, hτ_0⟩
          have hv_S := hTriMemVerts hτ_S
          refine ⟨List.mem_toFinset.mpr ?_, List.mem_toFinset.mpr ?_⟩
          · rcases he1_τ with h1 | h1 | h1
            · rw [h1]; exact hv_S.1
            · rw [h1]; exact hv_S.2.1
            · rw [h1]; exact hv_S.2.2
          · rcases he2_τ with h2 | h2 | h2
            · rw [h2]; exact hv_S.1
            · rw [h2]; exact hv_S.2.1
            · rw [h2]; exact hv_S.2.2
        have hγu_V : γ u ∈ V := by
          simp only [Finset.mem_union, Finset.mem_image] at hu_ab
          rcases hu_ab with ⟨e, he, ha_eq⟩ | ⟨e, he, hb_eq⟩
          · obtain ⟨_, he1_Sf, he2_Sf, _, _, _, _, _⟩ := hEdgeIntProps e he
            dsimp [a_of] at ha_eq
            rcases min_choice (U_inv e.1) (U_inv e.2) with hm | hm
            · have : γ u = e.1 := by rw [← ha_eq, hm]; exact (hγ_inv e.1 he1_Sf).2.2
              rw [this]; exact (hEndV e he).1
            · have : γ u = e.2 := by rw [← ha_eq, hm]; exact (hγ_inv e.2 he2_Sf).2.2
              rw [this]; exact (hEndV e he).2
          · obtain ⟨_, he1_Sf, he2_Sf, _, _, _, _, _⟩ := hEdgeIntProps e he
            dsimp [b_of] at hb_eq
            rcases max_choice (U_inv e.1) (U_inv e.2) with hm | hm
            · have : γ u = e.1 := by rw [← hb_eq, hm]; exact (hγ_inv e.1 he1_Sf).2.2
              rw [this]; exact (hEndV e he).1
            · have : γ u = e.2 := by rw [← hb_eq, hm]; exact (hγ_inv e.2 he2_Sf).2.2
              rw [this]; exact (hEndV e he).2
        exact ⟨γ u, Finset.mem_filter.mpr ⟨hγu_V, hγu_supp⟩, hU_γu⟩

    
    have hCoverIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ e ∈ B_f0, u ∈ Set.Icc (a_of e) (b_of e) := by
      intro u hu
      have hγ_Cf : γ u ∈ C_f := hSf_eq_Cf ▸ (hγ_fwd u hu).1
      simp only [C_f, Set.mem_iUnion] at hγ_Cf
      rcases hγ_Cf with ⟨e, he, hseg⟩
      refine ⟨e, he, ?_⟩
      rw [← (hEdgeIntProps e he).2.2.2.2.2.2.1, ← (hγ_fwd u hu).2.2.1]
      exact ⟨γ u, hseg, rfl⟩

    have hb_inj : ∀ e₁ ∈ B_f0, ∀ e₂ ∈ B_f0, b_of e₁ = b_of e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hb_eq
      by_contra hne
      have ha1 := (hEdgeIntProps e₁ he₁).2.2.2.2.1
      have ha2 := (hEdgeIntProps e₂ he₂).2.2.2.2.1
      rw [hb_eq] at ha1
      let m_mid := (max (a_of e₁) (a_of e₂) + b_of e₂) / 2
      have hm1 : m_mid ∈ Set.Ioo (a_of e₁) (b_of e₁) := by
        rw [hb_eq]
        exact ⟨by dsimp [m_mid]; linarith [le_max_left (a_of e₁) (a_of e₂)],
               by dsimp [m_mid]; linarith [max_lt ha1 ha2]⟩
      have hm2 : m_mid ∈ Set.Ioo (a_of e₂) (b_of e₂) :=
        ⟨by dsimp [m_mid]; linarith [le_max_right (a_of e₁) (a_of e₂)],
         by dsimp [m_mid]; linarith [max_lt ha1 ha2]⟩
      exact Set.disjoint_left.mp (hDisjOpen e₁ he₁ e₂ he₂ hne) hm1 hm2

    obtain ⟨e_top, he_top_Bf, h1_in_top⟩ := hCoverIcc 1 ⟨by norm_num, le_rfl⟩
    have hb_top : b_of e_top = 1 :=
      le_antisymm (hEdgeIntProps e_top he_top_Bf).2.2.2.2.2.1 h1_in_top.2

    have hWint_eq : (B_f0.erase e_top).card = W_int.card := by
      refine Finset.card_bij (fun e _ => b_of e) ?_ ?_ ?_
      · intro e he
        obtain ⟨he_ne_top, he_Bf⟩ := Finset.mem_erase.mp he
        obtain ⟨_, _, _, ha0, hab, hb1, _, _⟩ := hEdgeIntProps e he_Bf
        have hb_lt1 : b_of e < 1 :=
          lt_of_le_of_ne hb1 (fun hEq => he_ne_top (hb_inj e he_Bf e_top he_top_Bf (hEq.trans hb_top.symm)))
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem b_of he_Bf)),
           ⟨lt_of_le_of_lt ha0 hab, hb_lt1⟩⟩
      · intro e₁ he₁ e₂ he₂ hEq
        exact hb_inj e₁ (Finset.mem_erase.mp he₁).2 e₂ (Finset.mem_erase.mp he₂).2 hEq
      · intro u hu
        obtain ⟨hu_ab, ⟨hu_pos, hu_lt1⟩⟩ := Finset.mem_filter.mp hu
        by_cases hu_in_b : u ∈ B_f0.image b_of
        · rcases Finset.mem_image.mp hu_in_b with ⟨e, he_Bf, rfl⟩
          have he_ne : e ≠ e_top := fun hEq => by subst hEq; linarith [hb_top]
          exact ⟨e, Finset.mem_erase.mpr ⟨he_ne, he_Bf⟩, rfl⟩
        · exfalso
          have hu_in_a : u ∈ B_f0.image a_of := by
            rcases Finset.mem_union.mp hu_ab with ha | hb
            · exact ha
            · exact absurd hb hu_in_b
          rcases Finset.mem_image.mp hu_in_a with ⟨e₀, he₀_Bf, ha0_eq⟩
          have hSplitK : ∀ k ∈ B_f0, b_of k < u ∨ u ≤ a_of k := by
            intro k hk
            by_contra hnot
            push_neg at hnot
            obtain ⟨hu_le_bk, hak_lt⟩ := hnot
            have hu_ne_bk : u ≠ b_of k := fun hEq =>
              hu_in_b (hEq ▸ Finset.mem_image_of_mem b_of hk)
            have hu_lt_bk : u < b_of k := lt_of_le_of_ne hu_le_bk hu_ne_bk
            have hu_lt_be0 : u < b_of e₀ := by
              rw [← ha0_eq]; exact (hEdgeIntProps e₀ he₀_Bf).2.2.2.2.1
            have hk_ne_e0 : k ≠ e₀ := fun hEq => by
              rw [hEq, ha0_eq] at hak_lt; linarith
            let z_ov := (u + min (b_of e₀) (b_of k)) / 2
            have hz_e0 : z_ov ∈ Set.Ioo (a_of e₀) (b_of e₀) :=
              ⟨by rw [ha0_eq]; dsimp [z_ov]; linarith [lt_min hu_lt_be0 hu_lt_bk],
               by dsimp [z_ov]; linarith [min_le_left (b_of e₀) (b_of k), lt_min hu_lt_be0 hu_lt_bk]⟩
            have hz_k : z_ov ∈ Set.Ioo (a_of k) (b_of k) :=
              ⟨by dsimp [z_ov]; linarith [lt_min hu_lt_be0 hu_lt_bk],
               by dsimp [z_ov]; linarith [min_le_right (b_of e₀) (b_of k), lt_min hu_lt_be0 hu_lt_bk]⟩
            exact Set.disjoint_left.mp (hDisjOpen e₀ he₀_Bf k hk hk_ne_e0.symm) hz_e0 hz_k
          let L_low := (B_f0.image b_of).filter (fun y => y < u)
          let m_lo : ℝ := if hL : L_low.Nonempty then L_low.max' hL else 0
          have hm_bounds : 0 ≤ m_lo ∧ m_lo < u := by
            dsimp [m_lo]
            split_ifs with hL
            · have hm_mem : L_low.max' hL ∈ L_low := Finset.max'_mem L_low hL
              obtain ⟨hm_img, hm_lt_u⟩ := Finset.mem_filter.mp hm_mem
              rcases Finset.mem_image.mp hm_img with ⟨k, hk, hbk_eq⟩
              have hbk_pos : 0 < b_of k :=
                lt_of_le_of_lt (hEdgeIntProps k hk).2.2.2.1 (hEdgeIntProps k hk).2.2.2.2.1
              exact ⟨le_of_lt (hbk_eq ▸ hbk_pos), hm_lt_u⟩
            · exact ⟨le_rfl, hu_pos⟩
          let z_gap := (m_lo + u) / 2
          have hz_Icc : z_gap ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by dsimp [z_gap]; linarith [hm_bounds.1],
             by dsimp [z_gap]; linarith [hm_bounds.2]⟩
          obtain ⟨k_hit, hk_hit, hz_in_k⟩ := hCoverIcc z_gap hz_Icc
          rcases hSplitK k_hit hk_hit with hbk_lt_u | hu_le_ak
          · have hbk_in_L : b_of k_hit ∈ L_low :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b_of hk_hit, hbk_lt_u⟩
            have hL_ne : L_low.Nonempty := ⟨b_of k_hit, hbk_in_L⟩
            have hbk_le_m : b_of k_hit ≤ m_lo := by
              dsimp [m_lo]; rw [dif_pos hL_ne]; exact Finset.le_max' L_low _ hbk_in_L
            have : m_lo < z_gap := by dsimp [z_gap]; linarith [hm_bounds.2]
            linarith [hz_in_k.2]
          · have : z_gap < u := by dsimp [z_gap]; linarith [hm_bounds.2]
            linarith [hz_in_k.1]

    have hBf0_card : W_int.card + 1 = B_f0.card := by
      rw [← hWint_eq, Finset.card_erase_add_one he_top_Bf]
    dsimp only [stratumChi]
    rw [hVf_card, hEf_card, ← hBf0_card, hTf_eq, Finset.card_empty]
    push_cast
    ring

  
  have hDisj12 : Disjoint Mix₁ Mix₂ := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hc1 : σ.card = 2 := ((Finset.mem_filter.mp h1).2).1
    have hc2 : σ.card = 3 := ((Finset.mem_filter.mp h2).2).1
    omega

  have hDisj12_3 : Disjoint (Mix₁ ∪ Mix₂) Mix₃ := by
    rw [Finset.disjoint_left]
    intro σ h12 h3
    have hc3 : σ.card = 4 := ((Finset.mem_filter.mp h3).2).1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hc1 : σ.card = 2 := ((Finset.mem_filter.mp h1).2).1; omega
    · have hc2 : σ.card = 3 := ((Finset.mem_filter.mp h2).2).1; omega

  have hPartCard : ∀ {α : Type} [DecidableEq α] (X : Finset α) (g : α → Finset (Fin K₁.n)),
      (∀ x ∈ X, g x ∈ Mix) →
      X.card = ∑ σ ∈ Mix, (X.filter (fun x => g x = σ)).card := by
    intro α _ X g hg
    have hEq : X = Mix.biUnion (fun σ => X.filter (fun x => g x = σ)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨g x, hg x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hDisj : (Mix : Set (Finset (Fin K₁.n))).PairwiseDisjoint
        (fun σ => X.filter (fun x => g x = σ)) := by
      intro σ₁ _ σ₂ _ hne
      change Disjoint (X.filter (fun x => g x = σ₁)) (X.filter (fun x => g x = σ₂))
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    conv_lhs => rw [hEq]
    exact Finset.card_biUnion hDisj

  have hSumStrata : ((V.card : ℤ) - (E_undir.card : ℤ) + (T_fin.card : ℤ)) =
      ∑ σ ∈ Mix, stratumChi σ := by
    rw [hPartCard V suppSimp hV_Mix,
        hPartCard E_undir (fun s => suppSimp (edgeMid s)) hE_Mix,
        hPartCard T_fin (fun τ => suppSimp τ.1) hT_Mix]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

  have hMixSumEval : ∑ σ ∈ Mix, stratumChi σ =
      (Mix₁.card : ℤ) - (Mix₂.card : ℤ) + (starTets.length : ℤ) := by
    dsimp only [Mix]
    rw [Finset.sum_union hDisj12_3, Finset.sum_union hDisj12,
        Finset.sum_congr rfl (fun e he => (hMix1 e he).2),
        Finset.sum_congr rfl hMix2_chi,
        Finset.sum_congr rfl hMix3_chi]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, hMix3_card]
    ring

  have hBaseAtSgn := hChi_Base sgn hsgn
  dsimp only at hBaseAtSgn
  rw [hEuler_S, hSumStrata, hMixSumEval]
  refine Eq.trans ?_ hBaseAtSgn
  have hEq3 : ∀ (a b c : ℕ), Mix₁.card = a → Mix₂.card = b → starTets.length = c →
      (-2 : ℤ) * ((Mix₁.card : ℤ) - (Mix₂.card : ℤ) + (starTets.length : ℤ)) =
      (-2 : ℤ) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) := by
    rintro _ _ _ rfl rfl rfl; rfl
  refine hEq3 _ _ _ (congrArg Finset.card ?_) (congrArg Finset.card ?_) (congrArg List.length ?_)
  · ext e
    simp only [Mix₁, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty, Finset.mem_inter]
    rfl
  · ext f
    simp only [Mix₂, mixSimps, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.Nonempty, Finset.mem_inter]
    rfl
  · rfl


theorem csus_signed_level_sheet_assembly_and_spec : (∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ),
      0 < tetDet T →
      (target_sgn = 1 ∨ target_sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
       (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) →
       (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
         3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
         3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
         3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) →
       (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
       ∃ tris_T : List AnnTri3,
         let Δ_T := polyCellSet (tetCell T)
         let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
         let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
         let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
         let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
           ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
         tris_T ≠ [] ∧
         tris_T.Nodup ∧
         (annDirEdges tris_T).Nodup ∧
         (∀ τ ∈ tris_T, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
         (∀ τ₁ ∈ tris_T, ∀ τ₂ ∈ tris_T,
           annTriSet τ₁ ∩ annTriSet τ₂ =
             convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
         annSurfCarrier tris_T = {y : R3 | y ∈ Δ_T ∧ L_max y = 0} ∧
         (∀ τ ∈ tris_T,
           τ.1 ∈ interior Δ_T ∧ τ.2.1 ∈ Δ_T ∧ τ.2.2 ∈ Δ_T ∧
           (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
             segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
           0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1)) ∧
         (∀ v ∈ annSurfVerts tris_T, v ∉ interior Δ_T →
           (∃ i j : Fin 4, inV0 i = true ∧ inV0 j = false ∧
             v ∈ openSegment ℝ (vtx i) (vtx j) ∧ L_max v = 0) ∨
           (∃ m : Fin 4,
             let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
             v ∈ F_m ∧
             (∀ i : Fin 4, i ≠ m → ∀ j : Fin 4, j ≠ m → i ≠ j → v ∉ segment ℝ (vtx i) (vtx j)) ∧
             L_max v = 0)) ∧
         (∀ e : R3 × R3, e ∈ annBdryEdges tris_T ↔
           ∃ m : Fin 4,
             (∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
             (∃ j ∈ Finset.univ.erase m, inV0 j = false) ∧
             (let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
              let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
              let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
              let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
                ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
              e.1 ≠ e.2 ∧
              segment ℝ e.1 e.2 ⊆ F_m ∧
              target_sgn * det3Vec (vtx m - e.1) ξ_Fm (e.2 - e.1) < 0 ∧
              ((segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
               ((∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
                segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
               ((∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
                segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})))) ∧
         (letI := Classical.decEq R3
          let V_int := (annSurfVerts tris_T).filter (fun v =>
            @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
          let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
            (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
              (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
          (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1))) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
       interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
       (∀ y ∈ W_core, Ψ_K y = 1 / 2 → y ∈ M_K \ interior M_K) →
       ∃ S : List AnnTri3,
         csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
           cells_βin cells_βout K K₀ V_S₀ sideOfSimp S) :=
by
  intro hTetSlice V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
    hσ_ori hsgn hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hc_Ioo
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend
  dsimp only
  intro hInt_Wcore hSheet_bdry
  have hFrame : ∀ c' : ℝ, c' ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r_lo r_hi : ℝ, 1 / 4 ≤ r_lo → r_lo ≤ r_hi → r_hi ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r_lo r_hi ∧ 0 ≤ u 0 ∧ u 1 = c'} = planarFrame c' r_lo r_hi ∧
        ∀ u ∈ planarFrame c' r_lo r_hi, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c'} = planarFrameBdry c' r) := by
    intro c' hc'
    have hc'_abs : |c'| < 1 / 64 := abs_lt.mpr ⟨hc'.1, hc'.2⟩
    have hShellToFrame : ∀ u : R3, plTorusDist u ≤ 1 / 2 → 0 ≤ u 0 → u 1 = c' →
        plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u hd hu0 hu1
      have hd' : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1 / 2 := hd
      have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd'
      have h2 : (3 / 2 : ℝ) ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
      have hu1_abs : |u 1| < 1 / 64 := by rw [hu1]; exact hc'_abs
      rcases max_choice (|u 0|) (|u 1|) with hmax | hmax
      · unfold plTorusDist
        rw [hmax, abs_of_nonneg hu0]
      · exfalso
        linarith
    have hFrameToShell : ∀ u : R3, max (|u 0 - 2|) (|u 2|) ≤ 1 / 2 → u 1 = c' →
        0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u hf hu1
      have h1 : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hf
      have hu0_ge : (3 / 2 : ℝ) ≤ u 0 := by linarith [(abs_le.mp h1).1]
      have hu0 : 0 ≤ u 0 := by linarith
      have hu1_abs : |u 1| < 1 / 64 := by rw [hu1]; exact hc'_abs
      have hu0_abs : |u 0| = u 0 := abs_of_nonneg hu0
      have hmax : max (|u 0|) (|u 1|) = u 0 := by
        rw [hu0_abs]
        exact max_eq_left (by linarith)
      refine ⟨hu0, ?_⟩
      unfold plTorusDist
      rw [hmax]
    refine ⟨?_, ?_⟩
    · intro r_lo r_hi _hr_lo _hr_lohi hr_hi
      refine ⟨?_, ?_⟩
      · refine Set.Subset.antisymm ?_ ?_
        · rintro u ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
          have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
            hShellToFrame u (le_trans hu_hi hr_hi) hu0 hu1
          rw [hd] at hu_lo hu_hi
          exact ⟨hu_lo, hu_hi, hu1⟩
        · rintro u ⟨hf_lo, hf_hi, hu1⟩
          obtain ⟨hu0, hd⟩ := hFrameToShell u (le_trans hf_hi hr_hi) hu1
          refine ⟨⟨?_, ?_⟩, hu0, hu1⟩
          · rw [hd]; exact hf_lo
          · rw [hd]; exact hf_hi
      · intro u hu
        exact (hFrameToShell u (le_trans hu.2.1 hr_hi) hu.2.2).2
    · intro r _hr_lo hr_hi
      refine Set.Subset.antisymm ?_ ?_
      · rintro u ⟨hu_eq, hu0, hu1⟩
        have hu_dist : plTorusDist u = r := hu_eq
        have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
          hShellToFrame u (by linarith) hu0 hu1
        exact ⟨hd.symm.trans hu_dist, hu1⟩
      · rintro u ⟨hf_eq, hu1⟩
        obtain ⟨hu0, hd⟩ := hFrameToShell u (by linarith) hu1
        exact ⟨hd.trans hf_eq, hu0, hu1⟩
  obtain ⟨ℓ_C_of, ℓ_A_of, ℓ_B_of, trisOf, hSys⟩ :=
    csus_sls_star_tet_branches_and_carrier hTetSlice
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      hσ_ori hsgn hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend hInt_Wcore hSheet_bdry
  let S : List AnnTri3 := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
  obtain ⟨hPre, hL4, hL5, hL9⟩ :=
    csus_sls_face_deg_conforming_and_bdry hFrame
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      ℓ_C_of ℓ_A_of ℓ_B_of trisOf
      hσ_ori hsgn hMaps_βout hMaps_βin hMaps_Φcol hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend hInt_Wcore hSys
  have hFans : ∀ v ∈ annSurfVerts S, IsValidVertexFan (annLinkArrows S v) v :=
    csus_sls_ray_sector_vertex_fans hFrame
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      ℓ_C_of ℓ_A_of ℓ_B_of trisOf
      hσ_ori hsgn hOri_βout.1 hMaps_βout hOri_βin.1 hMaps_βin hMaps_Φcol
      hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend hInt_Wcore hSys hPre
  have hL6 : annNegTwoChi S = annNegTwoChi K :=
    csus_sls_stratified_euler_identity
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp
      ℓ_C_of ℓ_A_of ℓ_B_of trisOf
      hσ_ori hsgn hBase hSys hPre
  have hL1 : IsOrientedTriSurf2 S :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2, hFans⟩
  obtain ⟨_, _, _, hL2, hL3, hL7, hL8⟩ := hSys
  exact ⟨S, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩


theorem csus_level_sheets_slit_manifold_and_open_windows : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    csus_CubeConeChartProp →
    ∀ (V_out O_in N_in O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3),
      IsCompact V_out →
      IsOpen O_in →
      O_in ⊆ V_out →
      IsOpen O_sub →
      O_sub ⊆ N_in →
      N_in ⊆ O_in →
      interior (V_out \ O_sub) = O_in \ N_in →
      annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in →
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      ∃ (O_Bp O_Bm : Set R3) (S_pos S_neg : List AnnTri3),
        let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
        let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
        let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
        let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
        IsPLManifoldWithBdry3 M_K ∧
        IsOpen O_Bp ∧
        IsOpen O_Bm ∧
        O_Bp ∩ (M_K \ interior M_K) =
          {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2 ∧
            r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} ∧
        O_Bm ∩ (M_K \ interior M_K) =
          {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2) ∧
            r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} ∧
        csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ 1
          cells_βin cells_βout K K₀ V_S₀ sideOfSimp S_pos ∧
        csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ (-1)
          cells_βin cells_βout K K₀ V_S₀ sideOfSimp S_neg :=
by
  intro hPAOpen hTK _hCone
    V_out O_in N_in O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
    hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin
    hInt_W hSub_mid hσ_ori
    hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hc_Ioo
    hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend

  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}

  obtain ⟨hInt_Wcore, hSheet_bdry, ⟨O_Bp, O_Bm, hOpen_Bp, hOpen_Bm, hWin_Bp, hWin_Bm⟩,
      hChart_int⟩ :=
    csus_interior_windows_and_graphical_shear_chart
      hPAOpen V_out O_in N_in O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin
      hInt_W hSub_mid
      hOri_βout.1 hMaps_βout hOri_βin.1 hMaps_βin hPA_Φcol.1 hMaps_Φcol
      hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend

  obtain ⟨_, _, hη₀_pos, hη₀_le, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hCol_id, _, _⟩ := id hBase

  obtain ⟨_, _, _, _, _, _, _, _, hCol_slit, _⟩ := id hBlend

  have hPA_βin : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (5 / 16)) β_in := by
    rcases hOri_βin with ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  have hPA_βout : IsPiecewiseAffineMapOn (plTorusShell (7 / 16) (1 / 2)) β_out := by
    rcases hOri_βout with ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hComp_cube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hComp_shell : ∀ r_lo r_hi : ℝ, 0 ≤ r_hi → IsCompact (plTorusShell r_lo r_hi) := by
    intro r_lo r_hi hr_hi
    have hClosed : IsClosed (plTorusShell r_lo r_hi) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    refine IsCompact.of_isClosed_subset (hComp_cube (2 + r_hi)) hClosed ?_
    intro x hx i
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r_hi := hx.2
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r_hi := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r_hi := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r_hi := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |x 0| ≤ 2 + r_hi; exact le_trans (le_max_left _ _) hm
    · change |x 1| ≤ 2 + r_hi; exact le_trans (le_max_right _ _) hm
    · change |x 2| ≤ 2 + r_hi; linarith

  have h0_int_cube1 : (0 : R3) ∈ interior (closedCube3 1) := by
    have hOpen1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
        ext x
        simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hSub1 : openCube3 1 ⊆ interior (closedCube3 1) :=
      interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpen1
    apply hSub1
    intro i
    simp

  have hAbsDiff : ∀ a b : ℝ, |(|a| - |b|)| ≤ |a - b| := by
    intro a b
    cases' abs_cases a with ha ha <;>
      cases' abs_cases b with hb hb <;>
      cases' abs_cases (a - b) with hab hab <;>
      cases' abs_cases (|a| - |b|) with hd hd <;>
      linarith

  have hMaxDiff : ∀ a₁ a₂ b₁ b₂ E : ℝ,
      |a₁ - b₁| ≤ E → |a₂ - b₂| ≤ E → |max a₁ a₂ - max b₁ b₂| ≤ E := by
    intro a₁ a₂ b₁ b₂ E h1 h2
    rw [abs_le] at h1 h2 ⊢
    cases' le_total a₁ a₂ with ha ha <;>
      cases' le_total b₁ b₂ with hb hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;>
      constructor <;>
      linarith

  have hLip_dist : ∀ u v : R3, |plTorusDist v - plTorusDist u| ≤ ‖v - u‖ := by
    intro u v
    have hc : ∀ i : Fin 3, |v i - u i| ≤ ‖v - u‖ := by
      intro i
      have hi : |(v - u) i| ≤ ‖v - u‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v - u) i
      simpa only [PiLp.sub_apply] using hi
    have h0 : |(|v 0| - |u 0|)| ≤ ‖v - u‖ := le_trans (hAbsDiff (v 0) (u 0)) (hc 0)
    have h1 : |(|v 1| - |u 1|)| ≤ ‖v - u‖ := le_trans (hAbsDiff (v 1) (u 1)) (hc 1)
    have h2 : |(|v 2| - |u 2|)| ≤ ‖v - u‖ := le_trans (hAbsDiff (v 2) (u 2)) (hc 2)
    have hm : |max (|v 0|) (|v 1|) - max (|u 0|) (|u 1|)| ≤ ‖v - u‖ :=
      hMaxDiff _ _ _ _ _ h0 h1
    have hm2 : |(|max (|v 0|) (|v 1|) - 2| - |max (|u 0|) (|u 1|) - 2|)| ≤ ‖v - u‖ := by
      calc |(|max (|v 0|) (|v 1|) - 2| - |max (|u 0|) (|u 1|) - 2|)|
          ≤ |(max (|v 0|) (|v 1|) - 2) - (max (|u 0|) (|u 1|) - 2)| := hAbsDiff _ _
        _ = |max (|v 0|) (|v 1|) - max (|u 0|) (|u 1|)| := by ring_nf
        _ ≤ ‖v - u‖ := hm
    exact hMaxDiff _ _ _ _ _ hm2 h2

  have hr₁_lt_r₂ : r₁ < r₂ := by linarith

  have hMan_MK : IsPLManifoldWithBdry3 M_K := by
    intro y₀ hy₀
    have hy₀_core : y₀ ∈ W_core := hy₀.1.1
    have hy₀_psi : 1 / 2 ≤ Ψ_K y₀ := hy₀.1.2
    have hr₁_le : r₁ ≤ plTorusDist (Φ_col y₀) := hy₀_core.2.1
    have hr₂_le : plTorusDist (Φ_col y₀) ≤ r₂ := hy₀_core.2.2
    rcases lt_or_eq_of_le hr₁_le with hr₁_lt | hr₁_eq
    · rcases lt_or_eq_of_le hr₂_le with hr₂_lt | hr₂_eq
      · exact hChart_int y₀ hy₀ hr₁_lt hr₂_lt
      · 
        let u_star : R3 := Φ_col y₀
        have hu_dist : plTorusDist u_star = r₂ := hr₂_eq
        let r_c : ℝ := csus_rC r₂' δ_col
        let r_d : ℝ := csus_rD r₂' δ_col
        have hr_c_gt : 7 / 16 < r_c := by
          dsimp only [r_c, csus_rC]
          linarith
        have hr_c_lt_d : r_c < r_d := by
          dsimp only [r_c, r_d, csus_rC, csus_rD]
          linarith
        have hr_d_lt_r₂ : r_d < r₂ := by
          dsimp only [r_d, csus_rD]
          linarith
        have hr₂_Ioo : r₂ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        have hy₀_βout : β_out u_star = y₀ :=
          (hCol_id y₀ hy₀_core).2 (by rw [hu_dist]; linarith)
        have hu_slit : u_star 0 ≤ 0 ∨ η₀ ≤ |u_star 1 - c| :=
          ((hCol_slit y₀ hy₀_core (Or.inr (by rw [hu_dist]; linarith))).1).mp hy₀_psi
        let ε_rad : ℝ := (1 / 2 : ℝ) * min (r₂ - max r_d r₁) (1 / 2 - r₂)
        have hmax_lt_r₂ : max r_d r₁ < r₂ := max_lt hr_d_lt_r₂ hr₁_lt_r₂
        have hε_pos : 0 < ε_rad := by
          dsimp only [ε_rad]
          have hmin : 0 < min (r₂ - max r_d r₁) (1 / 2 - r₂) :=
            lt_min (by linarith) (by linarith)
          linarith
        obtain ⟨φ_mod, hPA_mod, hInj_mod, h0_mod, hBall_mod, hHalf_mod⟩ :=
          csus_model_torus_slit_bdry_cube_chart
            hTK r₂ c η₀ ε_rad false u_star
            hr₂_Ioo hc_Ioo hη₀_pos hη₀_le hε_pos hu_dist hu_slit
        have hBounds_mod : ∀ x ∈ closedCube3 1,
            max r_d r₁ < plTorusDist (φ_mod x) ∧ plTorusDist (φ_mod x) < 1 / 2 := by
          intro x hx
          have hdiff : |plTorusDist (φ_mod x) - r₂| < ε_rad := by
            rw [← hu_dist]
            exact lt_of_le_of_lt (hLip_dist u_star (φ_mod x)) (hBall_mod x hx)
          have hlo : ε_rad ≤ (1 / 2 : ℝ) * (r₂ - max r_d r₁) := by
            dsimp only [ε_rad]
            linarith [min_le_left (r₂ - max r_d r₁) (1 / 2 - r₂)]
          have hhi : ε_rad ≤ (1 / 2 : ℝ) * (1 / 2 - r₂) := by
            dsimp only [ε_rad]
            linarith [min_le_right (r₂ - max r_d r₁) (1 / 2 - r₂)]
          rcases abs_lt.mp hdiff with ⟨hd1, hd2⟩
          exact ⟨by linarith, by linarith⟩
        have hMaps_mod : Set.MapsTo φ_mod (closedCube3 1) (plTorusShell (7 / 16) (1 / 2)) := by
          intro x hx
          obtain ⟨hlo, hhi⟩ := hBounds_mod x hx
          have hrd_le : r_d ≤ max r_d r₁ := le_max_left _ _
          exact ⟨by linarith, le_of_lt hhi⟩
        let φ : R3 → R3 := fun x => β_out (φ_mod x)
        let U : Set R3 := φ '' closedCube3 1
        have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
          hPAOpen.2.1 (closedCube3 1) (plTorusShell (7 / 16) (1 / 2)) φ_mod β_out
            (hComp_cube 1) (hComp_shell (7 / 16) (1 / 2) (by norm_num))
            hMaps_mod hPA_mod hPA_βout
        have hInj_φ : Set.InjOn φ (closedCube3 1) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          exact hInj_mod hx₁ hx₂ (hInj_βout (hMaps_mod hx₁) (hMaps_mod hx₂) hEq)
        obtain ⟨hOpen_int_φ, φ_inv, hPLHomeo⟩ :=
          hPAOpen.1 (closedCube3 1) φ (hComp_cube 1) hPA_φ hInj_φ
        have hy₀_intU : y₀ ∈ interior U := by
          have hSubU : φ '' interior (closedCube3 1) ⊆ interior U :=
            interior_maximal (Set.image_mono interior_subset) hOpen_int_φ
          apply hSubU
          refine ⟨0, h0_int_cube1, ?_⟩
          dsimp only [φ]
          rw [h0_mod, hy₀_βout]
        refine ⟨U, φ, φ_inv, hy₀_intU, hPLHomeo, ?_⟩
        ext y
        constructor
        · rintro ⟨⟨x, hx_cube, rfl⟩, hy_MK⟩
          have hu_sh : φ_mod x ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_mod hx_cube
          have hΦ_eq : Φ_col (φ x) = φ_mod x := hInv_βout (φ_mod x) hu_sh
          have hr_le : plTorusDist (φ_mod x) ≤ r₂ := by
            rw [← hΦ_eq]
            exact hy_MK.1.2.2
          have hrd_lt : r_d < plTorusDist (φ_mod x) :=
            lt_of_le_of_lt (le_max_left r_d r₁) (hBounds_mod x hx_cube).1
          have hslit_x : (φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c| := by
            have h := ((hCol_slit (φ x) hy_MK.1
              (Or.inr (by rw [hΦ_eq]; exact le_of_lt hrd_lt))).1).mp hy_MK.2
            rwa [hΦ_eq] at h
          have hx_lhs : x ∈ {z : R3 | z ∈ closedCube3 1 ∧
              (if false then r₂ ≤ plTorusDist (φ_mod z) else plTorusDist (φ_mod z) ≤ r₂) ∧
              ((φ_mod z) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod z) 1 - c|)} :=
            ⟨hx_cube, hr_le, hslit_x⟩
          rw [hHalf_mod] at hx_lhs
          exact ⟨x, hx_lhs, rfl⟩
        · rintro ⟨x, hx_rhs, rfl⟩
          refine ⟨⟨x, hx_rhs.1, rfl⟩, ?_⟩
          have hx_lhs : x ∈ {z : R3 | z ∈ closedCube3 1 ∧
              (if false then r₂ ≤ plTorusDist (φ_mod z) else plTorusDist (φ_mod z) ≤ r₂) ∧
              ((φ_mod z) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod z) 1 - c|)} := by
            rwa [hHalf_mod]
          rcases hx_lhs with ⟨hx_cube, hr_le, hslit_x⟩
          have hu_sh : φ_mod x ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_mod hx_cube
          have hΦ_eq : Φ_col (φ x) = φ_mod x := hInv_βout (φ_mod x) hu_sh
          have hr₁_lt_x : r₁ < plTorusDist (φ_mod x) :=
            lt_of_le_of_lt (le_max_right r_d r₁) (hBounds_mod x hx_cube).1
          have hrd_lt_x : r_d < plTorusDist (φ_mod x) :=
            lt_of_le_of_lt (le_max_left r_d r₁) (hBounds_mod x hx_cube).1
          have hφ_core : φ x ∈ W_core := by
            refine ⟨hMaps_βout hu_sh, ?_, ?_⟩
            · rw [hΦ_eq]; exact le_of_lt hr₁_lt_x
            · rw [hΦ_eq]; exact hr_le
          have hφ_psi : 1 / 2 ≤ Ψ_K (φ x) := by
            refine ((hCol_slit (φ x) hφ_core
              (Or.inr (by rw [hΦ_eq]; exact le_of_lt hrd_lt_x))).1).mpr ?_
            rwa [hΦ_eq]
          exact ⟨hφ_core, hφ_psi⟩
    · 
      let u_star : R3 := Φ_col y₀
      have hu_dist : plTorusDist u_star = r₁ := hr₁_eq.symm
      let r_a : ℝ := csus_rA r₁' δ_col
      let r_b : ℝ := csus_rB r₁' δ_col
      have hr₁_lt_a : r₁ < r_a := by
        dsimp only [r_a, csus_rA]
        linarith
      have hr_a_lt_b : r_a < r_b := by
        dsimp only [r_a, r_b, csus_rA, csus_rB]
        linarith
      have hr_b_lt : r_b < 5 / 16 := by
        dsimp only [r_b, csus_rB]
        linarith
      have hr₁_Ioo : r₁ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hy₀_βin : β_in u_star = y₀ :=
        (hCol_id y₀ hy₀_core).1 (by rw [hu_dist]; linarith)
      have hu_slit : u_star 0 ≤ 0 ∨ η₀ ≤ |u_star 1 - c| :=
        ((hCol_slit y₀ hy₀_core (Or.inl (by rw [hu_dist]; linarith))).1).mp hy₀_psi
      let ε_rad : ℝ := (1 / 2 : ℝ) * min (r₁ - 1 / 4) (min r_a r₂ - r₁)
      have hr₁_lt_min : r₁ < min r_a r₂ := lt_min hr₁_lt_a hr₁_lt_r₂
      have hε_pos : 0 < ε_rad := by
        dsimp only [ε_rad]
        have hmin : 0 < min (r₁ - 1 / 4) (min r_a r₂ - r₁) :=
          lt_min (by linarith) (by linarith)
        linarith
      obtain ⟨φ_mod, hPA_mod, hInj_mod, h0_mod, hBall_mod, hHalf_mod⟩ :=
        csus_model_torus_slit_bdry_cube_chart
          hTK r₁ c η₀ ε_rad true u_star
          hr₁_Ioo hc_Ioo hη₀_pos hη₀_le hε_pos hu_dist hu_slit
      have hBounds_mod : ∀ x ∈ closedCube3 1,
          1 / 4 < plTorusDist (φ_mod x) ∧ plTorusDist (φ_mod x) < min r_a r₂ := by
        intro x hx
        have hdiff : |plTorusDist (φ_mod x) - r₁| < ε_rad := by
          rw [← hu_dist]
          exact lt_of_le_of_lt (hLip_dist u_star (φ_mod x)) (hBall_mod x hx)
        have hlo : ε_rad ≤ (1 / 2 : ℝ) * (r₁ - 1 / 4) := by
          dsimp only [ε_rad]
          linarith [min_le_left (r₁ - 1 / 4) (min r_a r₂ - r₁)]
        have hhi : ε_rad ≤ (1 / 2 : ℝ) * (min r_a r₂ - r₁) := by
          dsimp only [ε_rad]
          linarith [min_le_right (r₁ - 1 / 4) (min r_a r₂ - r₁)]
        rcases abs_lt.mp hdiff with ⟨hd1, hd2⟩
        exact ⟨by linarith, by linarith⟩
      have hMaps_mod : Set.MapsTo φ_mod (closedCube3 1) (plTorusShell (1 / 4) (5 / 16)) := by
        intro x hx
        obtain ⟨hlo, hhi⟩ := hBounds_mod x hx
        have hmin_le : min r_a r₂ ≤ r_a := min_le_left _ _
        exact ⟨le_of_lt hlo, by linarith⟩
      let φ : R3 → R3 := fun x => β_in (φ_mod x)
      let U : Set R3 := φ '' closedCube3 1
      have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
        hPAOpen.2.1 (closedCube3 1) (plTorusShell (1 / 4) (5 / 16)) φ_mod β_in
          (hComp_cube 1) (hComp_shell (1 / 4) (5 / 16) (by norm_num))
          hMaps_mod hPA_mod hPA_βin
      have hInj_φ : Set.InjOn φ (closedCube3 1) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        exact hInj_mod hx₁ hx₂ (hInj_βin (hMaps_mod hx₁) (hMaps_mod hx₂) hEq)
      obtain ⟨hOpen_int_φ, φ_inv, hPLHomeo⟩ :=
        hPAOpen.1 (closedCube3 1) φ (hComp_cube 1) hPA_φ hInj_φ
      have hy₀_intU : y₀ ∈ interior U := by
        have hSubU : φ '' interior (closedCube3 1) ⊆ interior U :=
          interior_maximal (Set.image_mono interior_subset) hOpen_int_φ
        apply hSubU
        refine ⟨0, h0_int_cube1, ?_⟩
        dsimp only [φ]
        rw [h0_mod, hy₀_βin]
      refine ⟨U, φ, φ_inv, hy₀_intU, hPLHomeo, ?_⟩
      ext y
      constructor
      · rintro ⟨⟨x, hx_cube, rfl⟩, hy_MK⟩
        have hv_sh : φ_mod x ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_mod hx_cube
        have hΦ_eq : Φ_col (φ x) = φ_mod x := hInv_βin (φ_mod x) hv_sh
        have hr_ge : r₁ ≤ plTorusDist (φ_mod x) := by
          rw [← hΦ_eq]
          exact hy_MK.1.2.1
        have hra_gt : plTorusDist (φ_mod x) < r_a :=
          lt_of_lt_of_le (hBounds_mod x hx_cube).2 (min_le_left r_a r₂)
        have hslit_x : (φ_mod x) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod x) 1 - c| := by
          have h := ((hCol_slit (φ x) hy_MK.1
            (Or.inl (by rw [hΦ_eq]; exact le_of_lt hra_gt))).1).mp hy_MK.2
          rwa [hΦ_eq] at h
        have hx_lhs : x ∈ {z : R3 | z ∈ closedCube3 1 ∧
            (if true then r₁ ≤ plTorusDist (φ_mod z) else plTorusDist (φ_mod z) ≤ r₁) ∧
            ((φ_mod z) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod z) 1 - c|)} :=
          ⟨hx_cube, hr_ge, hslit_x⟩
        rw [hHalf_mod] at hx_lhs
        exact ⟨x, hx_lhs, rfl⟩
      · rintro ⟨x, hx_rhs, rfl⟩
        refine ⟨⟨x, hx_rhs.1, rfl⟩, ?_⟩
        have hx_lhs : x ∈ {z : R3 | z ∈ closedCube3 1 ∧
            (if true then r₁ ≤ plTorusDist (φ_mod z) else plTorusDist (φ_mod z) ≤ r₁) ∧
            ((φ_mod z) 0 ≤ 0 ∨ η₀ ≤ |(φ_mod z) 1 - c|)} := by
          rwa [hHalf_mod]
        rcases hx_lhs with ⟨hx_cube, hr_ge, hslit_x⟩
        have hv_sh : φ_mod x ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_mod hx_cube
        have hΦ_eq : Φ_col (φ x) = φ_mod x := hInv_βin (φ_mod x) hv_sh
        have hr₂_gt_x : plTorusDist (φ_mod x) < r₂ :=
          lt_of_lt_of_le (hBounds_mod x hx_cube).2 (min_le_right r_a r₂)
        have hra_gt_x : plTorusDist (φ_mod x) < r_a :=
          lt_of_lt_of_le (hBounds_mod x hx_cube).2 (min_le_left r_a r₂)
        have hφ_core : φ x ∈ W_core := by
          refine ⟨hMaps_βin hv_sh, ?_, ?_⟩
          · rw [hΦ_eq]; exact hr_ge
          · rw [hΦ_eq]; exact le_of_lt hr₂_gt_x
        have hφ_psi : 1 / 2 ≤ Ψ_K (φ x) := by
          refine ((hCol_slit (φ x) hφ_core
            (Or.inl (by rw [hΦ_eq]; exact le_of_lt hra_gt_x))).1).mpr ?_
          rwa [hΦ_eq]
        exact ⟨hφ_core, hφ_psi⟩

  obtain ⟨S_pos, hSpec_pos⟩ :=
    csus_signed_level_sheet_assembly_and_spec
      csus_single_tet_three_branch_slice_and_euler
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ 1 cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      hσ_ori (Or.inl rfl)
      hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend hInt_Wcore hSheet_bdry

  obtain ⟨S_neg, hSpec_neg⟩ :=
    csus_signed_level_sheet_assembly_and_spec
      csus_single_tet_three_branch_slice_and_euler
      V_out O_sub σ_ori β_out β_in Φ_col
      c δ_col r₁ r₁' r₂' r₂ R_box η₀ (-1) cells_βin cells_βout
      K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      hσ_ori (Or.inr rfl)
      hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin hc_Ioo
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend hInt_Wcore hSheet_bdry

  exact ⟨O_Bp, O_Bm, S_pos, S_neg,
    hMan_MK, hOpen_Bp, hOpen_Bm, hWin_Bp, hWin_Bm, hSpec_pos, hSpec_neg⟩


theorem csus_sd1_bary_homeo_and_join_rays : ∀ (W_core F_core : Set R3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ) (Φ_col : R3 → R3)
      (c r₁' r₂' δ_col η₀ sgn : ℝ),
      IsCompact W_core →
      F_core ⊆ W_core →
      (sgn = 1 ∨ sgn = -1) →
      K₀.tets ≠ [] →
      (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) →
      (let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
       let π₀ := csus_pi0Fn K₀ V_S₀
       Set.InjOn K₁.geomMap K₁.carrier →
       K₁.geomMap '' K₁.carrier = W_core →
       (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) →
       (∀ s ∈ sdVertFinset K₀, (s ∩ V_S₀).Nonempty → ¬ (s ⊆ V_S₀) →
         (sideOfSimp s = 1 ∨ sideOfSimp s = -1)) →
       (∀ s₁ ∈ sdVertFinset K₀, ∀ s₂ ∈ sdVertFinset K₀,
         s₁ ⊆ s₂ → (s₁ ∩ V_S₀).Nonempty → ¬ (s₁ ⊆ V_S₀) → sideOfSimp s₁ = sideOfSimp s₂) →
       (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
         ∀ sgn' : ℝ, (sgn' = 1 ∨ sgn' = -1) →
           ∃! t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
             t₀ ∈ K₀.tets ∧ f ⊆ tetFinset t₀ ∧ sideOfSimp (tetFinset t₀) = sgn') →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ).Nonempty) →
       (∀ y ∈ W_core, csus_f2 K₀ V_S₀ y ≤ Ψ_K y) →
       (IsCompact K₁.carrier ∧
        ContinuousOn (csus_baryCoords K₀) W_core ∧
        (∀ y ∈ W_core, csus_baryCoords K₀ y ∈ K₁.carrier ∧
          K₁.geomMap (csus_baryCoords K₀ y) = y) ∧
        (∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w)) ∧
       (∀ w : Fin K₁.n → ℝ, w ∈ K₁.carrier ↔
         (∀ u : Fin K₁.n, 0 ≤ w u) ∧
         (∑ u : Fin K₁.n, w u = 1) ∧
         (∀ u₁ u₂ : Fin K₁.n, 0 < w u₁ → 0 < w u₂ →
           sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
             sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁)) ∧
       ((∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
          1 ≤ σ.card ∧ σ.card ≤ 3 ∧ IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ)) ∧
        (∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
          csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
            csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁) ∧
        (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → σ.card = 3 →
          ∀ q₁ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ,
          ∀ q₂ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q₁ = q₂)) ∧
       (∀ (p q : R3) (σ : Finset (Fin K₀.n)) (t : ℝ),
         p ∈ F_core →
         σ ∈ sdVertFinset K₀ →
         σ ⊆ V_S₀ →
         (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
         q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
         t ∈ Set.Ioo (0 : ℝ) 1 →
         let z := (1 - t) • p + t • q
         z ∈ W_core ∧
         csus_baryCoords K₀ z = (1 - t) • csus_baryCoords K₀ p + t • csus_baryCoords K₀ q ∧
         csus_f2 K₀ V_S₀ z = t ∧
         π₀ z = p ∧
         Φ_bic z = sgn * Ψ_K z ∧
         0 < sgn * Φ_bic z ∧
         ∃ t₁ ∈ K₁.tets,
           csus_baryCoords K₀ p ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
           csus_baryCoords K₀ q ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
           csus_baryCoords K₀ z ∈ simplexCarrier K₁.n (tetFinset t₁)) ∧
       (∀ z ∈ W_core,
         let t := csus_f2 K₀ V_S₀ z
         t ∈ Set.Ioo (0 : ℝ) 1 →
         0 < sgn * Φ_bic z →
         let p := π₀ z
         let q := p + t⁻¹ • (z - p)
         p ∈ F_core ∧
         z = (1 - t) • p + t • q ∧
         ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
           (∃ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
           (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
           q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ)) :=
by
  intro W_core F_core K₀ V_S₀ sideOfSimp Φ_col c r₁' r₂' δ_col η₀ sgn
    _hComp_Wcore hF_sub hsgn _hK0_ne hK0_det
  dsimp only
  intro hK1_inj hK1_img hK1_full hSide_pm hSide_mono hTri_uniq hBlock_ne hf2_le_psi
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ := csus_pi0Fn K₀ V_S₀

  
  have hMem_VS1 : ∀ u : Fin K₁.n, u ∈ V_S₁ ↔ sdSimplexDef K₀ u ⊆ V_S₀ := by
    intro u
    change u ∈ csus_VS1 K₀ V_S₀ ↔ _
    unfold csus_VS1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

  have hMem_blockVerts : ∀ (σ : Finset (Fin K₀.n)) (u : Fin K₁.n),
      u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ ↔
        σ ⊆ sdSimplexDef K₀ u ∧
        (sdSimplexDef K₀ u ∩ V_S₀).Nonempty ∧
        ¬ (sdSimplexDef K₀ u ⊆ V_S₀) ∧
        sideOfSimp (sdSimplexDef K₀ u) = sgn := by
    intro σ u
    unfold csus_blockVerts
    rw [@Finset.mem_filter _ _ (fun a => Classical.propDecidable _) Finset.univ u]
    simp only [Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]

  have hSd_mem : ∀ u : Fin K₁.n, sdSimplexDef K₀ u ∈ sdVertFinset K₀ :=
    fun u => ((sdVertEquiv K₀).symm u).2

  have hSd_inj : Function.Injective (sdSimplexDef K₀) :=
    fun _ _ h => (sdVertEquiv K₀).symm.injective (Subtype.ext h)

  have hMk_def : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t₀ →
      sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ s) = s := by
    intro t₀ ht₀ s hs_ne hs_sub
    have hs : s ∈ sdVertFinset K₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t₀, ht₀, hs_sub⟩
    unfold sdMkInTet sdSimplexDef
    simp only [hs, ↓reduceDIte, Equiv.symm_apply_apply]

  have hTetCard_le4 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), (tetFinset t).card ≤ 4 := by
    intro m t
    unfold tetFinset
    calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card
        ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({t.2.2.1, t.2.2.2} : Finset (Fin m)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ((({t.2.2.2} : Finset (Fin m)).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp

  have hGeom_lin : ∀ (a b : ℝ) (w₁ w₂ : Fin K₁.n → ℝ),
      K₁.geomMap (a • w₁ + b • w₂) = a • K₁.geomMap w₁ + b • K₁.geomMap w₂ := by
    intro a b w₁ w₂
    unfold CombMan3.geomMap
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum]

  have hEx_pos_of_sum_one : ∀ (w : Fin K₁.n → ℝ),
      (∀ u, 0 ≤ w u) → (∑ u, w u = 1) → ∃ u, 0 < w u := by
    intro w hw_nn hw_sum
    by_contra hall
    have hzero : ∑ u : Fin K₁.n, w u = 0 :=
      Finset.sum_eq_zero (fun u _ =>
        le_antisymm (not_lt.mp fun hpos => hall ⟨u, hpos⟩) (hw_nn u))
    linarith

  have hBic_witness : ∀ (y : R3),
      (∃ u : Fin K₁.n, u ∉ V_S₁ ∧ 0 < csus_baryCoords K₀ y u) →
      ∃ u_ch : Fin K₁.n, u_ch ∉ V_S₁ ∧ 0 < csus_baryCoords K₀ y u_ch ∧
        Φ_bic y = sideOfSimp (sdSimplexDef K₀ u_ch) * Ψ_K y := by
    rintro y ⟨u₀, hu₀_not, hu₀_pos⟩
    dsimp only [Φ_bic, Ψ_K, csus_bicFn]
    split_ifs with h
    · obtain ⟨h_mem, h_pos⟩ := Classical.choose_spec h
      rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))] at h_mem
      exact ⟨Classical.choose h, h_mem.2, h_pos, rfl⟩
    · exfalso
      apply h
      refine ⟨u₀, ?_, hu₀_pos⟩
      rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))]
      exact ⟨Finset.mem_univ u₀, hu₀_not⟩

  have hsgn_sq : sgn * sgn = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num

  
  have hCont_geom : Continuous K₁.geomMap :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)

  have hComp_sc : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    let Box : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hSub : simplexCarrier K₁.n s ⊆ Box := by
      intro w hw i _
      exact ⟨hw.1 i,
        hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    have hEq : simplexCarrier K₁.n s =
        ((⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | (0 : ℝ) ≤ w i}) ∩
          {w : Fin K₁.n → ℝ | (∑ i : Fin K₁.n, w i) = 1}) ∩
        (⋂ i : Fin K₁.n, ⋂ (_ : i ∉ s), {w : Fin K₁.n → ℝ | w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    have hClosed : IsClosed (simplexCarrier K₁.n s) := by
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    exact IsCompact.of_isClosed_subset hComp_box hClosed hSub

  have hComp_list : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsCompact {w : Fin K₁.n → ℝ | ∃ t ∈ L, w ∈ simplexCarrier K₁.n (tetFinset t)} := by
    intro L
    induction L with
    | nil =>
        have hEq : {w : Fin K₁.n → ℝ | ∃ t ∈ ([] : List _),
            w ∈ simplexCarrier K₁.n (tetFinset t)} = ∅ := by
          ext w; simp
        rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
        have hEq : {w : Fin K₁.n → ℝ | ∃ t' ∈ t :: ts,
            w ∈ simplexCarrier K₁.n (tetFinset t')} =
            simplexCarrier K₁.n (tetFinset t) ∪
              {w : Fin K₁.n → ℝ | ∃ t' ∈ ts, w ∈ simplexCarrier K₁.n (tetFinset t')} := by
          ext w
          simp only [List.mem_cons, exists_eq_or_imp, Set.mem_ofPred_eq, Set.mem_union]
        rw [hEq]
        exact (hComp_sc (tetFinset t)).union ih

  have hComp_K1 : IsCompact K₁.carrier := hComp_list K₁.tets

  have hBary_right : ∀ y ∈ W_core,
      csus_baryCoords K₀ y ∈ K₁.carrier ∧ K₁.geomMap (csus_baryCoords K₀ y) = y := by
    intro y hy
    have hex : ∃ w ∈ K₁.carrier, K₁.geomMap w = y := by
      rw [← hK1_img] at hy
      exact hy
    dsimp only [csus_baryCoords]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd hex h

  have hBary_left : ∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w := by
    intro w hw
    have hy : K₁.geomMap w ∈ W_core := by
      rw [← hK1_img]
      exact ⟨w, hw, rfl⟩
    obtain ⟨hw', heq⟩ := hBary_right (K₁.geomMap w) hy
    exact hK1_inj hw' hw heq

  have hCont_bary : ContinuousOn (csus_baryCoords K₀) W_core := by
    let e : ↥K₁.carrier ≃ ↥W_core := {
      toFun := fun w => ⟨K₁.geomMap w.1, by rw [← hK1_img]; exact ⟨w.1, w.2, rfl⟩⟩
      invFun := fun y => ⟨csus_baryCoords K₀ y.1, (hBary_right y.1 y.2).1⟩
      left_inv := fun w => Subtype.ext (hBary_left w.1 w.2)
      right_inv := fun y => Subtype.ext (hBary_right y.1 y.2).2
    }
    have : CompactSpace ↥K₁.carrier := isCompact_iff_compactSpace.mp hComp_K1
    have hCont_e : Continuous e := (hCont_geom.comp continuous_subtype_val).subtype_mk _
    have hCont_symm : Continuous e.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hCont_symm)

  have hJ1 : IsCompact K₁.carrier ∧
      ContinuousOn (csus_baryCoords K₀) W_core ∧
      (∀ y ∈ W_core, csus_baryCoords K₀ y ∈ K₁.carrier ∧
        K₁.geomMap (csus_baryCoords K₀ y) = y) ∧
      (∀ w ∈ K₁.carrier, csus_baryCoords K₀ (K₁.geomMap w) = w) :=
    ⟨hComp_K1, hCont_bary, hBary_right, hBary_left⟩

  
  have hOd_finset : ∀ {m : ℕ} (u₀ u₁ u₂ u₃ : Fin m),
      tetFinset (u₀, u₁, u₃, u₂) = ({u₀, u₁, u₂, u₃} : Finset (Fin m)) := by
    intro m u₀ u₁ u₂ u₃
    ext u
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hSubEmit : ∀ (mk : Finset (Fin K₀.n) → Fin (sdVertCard K₀)) (a b c d : Fin K₀.n)
      (t₁ : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
        Fin (sdVertCard K₀) × Fin (sdVertCard K₀)),
      let ev := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃})
      let od := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})
      t₁ ∈ [ev a b c d, ev a c d b, ev a d b c,
             ev b a d c, ev b c a d, ev b d c a,
             ev c a b d, ev c b d a, ev c d a b,
             ev d a c b, ev d b a c, ev d c b a,
             od a b d c, od a d c b, od a c b d,
             od b a c d, od b d a c, od b c d a,
             od c a d b, od c d b a, od c b a d,
             od d a b c, od d c a b, od d b c a] →
      ∃ x₀ x₁ x₂ x₃ : Fin K₀.n,
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ {a, b, c, d} ∧
        tetFinset t₁ = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} := by
    intro mk a b c d t₁ ev od ht₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁
    rcases ht₁ with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, b, c, d, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨a, c, d, b, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨a, d, b, c, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨b, a, d, c, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨b, c, a, d, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨b, d, c, a, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨c, a, b, d, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨c, b, d, a, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨c, d, a, b, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨d, a, c, b, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨d, b, a, c, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨d, c, b, a, by intro z hz; simp at hz ⊢; tauto, rfl⟩
    · exact ⟨a, b, d, c, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨a, d, c, b, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨a, c, b, d, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨b, a, c, d, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨b, d, a, c, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨b, c, d, a, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨c, a, d, b, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨c, d, b, a, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨c, b, a, d, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨d, a, b, c, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨d, c, a, b, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩
    · exact ⟨d, b, c, a, by intro z hz; simp at hz ⊢; tauto, hOd_finset _ _ _ _⟩

  have hMemEmit : ∀ (mk : Finset (Fin K₀.n) → Fin (sdVertCard K₀))
      (a b c d x₀ x₁ x₂ x₃ : Fin K₀.n),
      (x₀ = a ∨ x₀ = b ∨ x₀ = c ∨ x₀ = d) →
      (x₁ = a ∨ x₁ = b ∨ x₁ = c ∨ x₁ = d) →
      (x₂ = a ∨ x₂ = b ∨ x₂ = c ∨ x₂ = d) →
      (x₃ = a ∨ x₃ = b ∨ x₃ = c ∨ x₃ = d) →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      let ev := fun y₀ y₁ y₂ y₃ => (mk {y₀}, mk {y₀, y₁}, mk {y₀, y₁, y₂}, mk {y₀, y₁, y₂, y₃})
      let od := fun y₀ y₁ y₂ y₃ => (mk {y₀}, mk {y₀, y₁}, mk {y₀, y₁, y₂, y₃}, mk {y₀, y₁, y₂})
      ∃ t₁ ∈ [ev a b c d, ev a c d b, ev a d b c,
              ev b a d c, ev b c a d, ev b d c a,
              ev c a b d, ev c b d a, ev c d a b,
              ev d a c b, ev d b a c, ev d c b a,
              od a b d c, od a d c b, od a c b d,
              od b a c d, od b d a c, od b c d a,
              od c a d b, od c d b a, od c b a d,
              od d a b c, od d c a b, od d b c a],
        tetFinset t₁ = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} := by
    intro mk a b c d x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ h01 h02 h03 h12 h13 h23 ev od
    rcases hx₀ with rfl | rfl | rfl | rfl <;>
      rcases hx₁ with rfl | rfl | rfl | rfl <;>
      try { exact absurd rfl h01 } <;>
      rcases hx₂ with rfl | rfl | rfl | rfl <;>
      try { exact absurd rfl h02 } <;>
      try { exact absurd rfl h12 } <;>
      rcases hx₃ with rfl | rfl | rfl | rfl <;>
      try { exact absurd rfl h03 } <;>
      try { exact absurd rfl h13 } <;>
      try { exact absurd rfl h23 }
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨od x₀ x₁ x₂ x₃, by simp, hOd_finset _ _ _ _⟩
    · exact ⟨ev x₀ x₁ x₂ x₃, by simp, rfl⟩

  have hJ2 : ∀ w : Fin K₁.n → ℝ, w ∈ K₁.carrier ↔
      (∀ u : Fin K₁.n, 0 ≤ w u) ∧
      (∑ u : Fin K₁.n, w u = 1) ∧
      (∀ u₁ u₂ : Fin K₁.n, 0 < w u₁ → 0 < w u₂ →
        sdSimplexDef K₀ u₁ ⊆ sdSimplexDef K₀ u₂ ∨
          sdSimplexDef K₀ u₂ ⊆ sdSimplexDef K₀ u₁) := by
    intro w
    constructor
    · rintro ⟨t₁, ht₁, hw_nn, hw_sum, hw_zero⟩
      refine ⟨hw_nn, hw_sum, fun u₁ u₂ hu₁_pos hu₂_pos => ?_⟩
      have hu₁_in : u₁ ∈ tetFinset t₁ := by
        by_contra hn
        exact ne_of_gt hu₁_pos (hw_zero u₁ hn)
      have hu₂_in : u₂ ∈ tetFinset t₁ := by
        by_contra hn
        exact ne_of_gt hu₂_pos (hw_zero u₂ hn)
      let t₁' : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
          Fin (sdVertCard K₀) × Fin (sdVertCard K₀) := t₁
      have ht₁' : t₁' ∈ sdTets K₀ := ht₁
      unfold sdTets at ht₁'
      rw [List.mem_flatMap] at ht₁'
      rcases ht₁' with ⟨⟨t₀, ht₀⟩, _, ht₁_emit⟩
      obtain ⟨x₀, x₁, x₂, x₃, hx_sub, htet_eq⟩ :=
        hSubEmit (sdMkInTet K₀ t₀ ht₀) t₀.1 t₀.2.1 t₀.2.2.1 t₀.2.2.2 t₁' ht₁_emit
      have hsub_t0 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := hx_sub
      have hs0 : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ {x₀}) = {x₀} :=
        hMk_def t₀ ht₀ {x₀} (Finset.singleton_nonempty x₀)
          (Finset.Subset.trans (by intro z hz; simp at hz ⊢; tauto) hsub_t0)
      have hs1 : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ {x₀, x₁}) = {x₀, x₁} :=
        hMk_def t₀ ht₀ {x₀, x₁} ⟨x₀, by simp⟩
          (Finset.Subset.trans (by intro z hz; simp at hz ⊢; tauto) hsub_t0)
      have hs2 : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂}) = {x₀, x₁, x₂} :=
        hMk_def t₀ ht₀ {x₀, x₁, x₂} ⟨x₀, by simp⟩
          (Finset.Subset.trans (by intro z hz; simp at hz ⊢; tauto) hsub_t0)
      have hs3 : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}) = {x₀, x₁, x₂, x₃} :=
        hMk_def t₀ ht₀ {x₀, x₁, x₂, x₃} ⟨x₀, by simp⟩ hsub_t0
      let u₁' : Fin (sdVertCard K₀) := u₁
      let u₂' : Fin (sdVertCard K₀) := u₂
      have hu₁_in' : u₁' ∈ tetFinset t₁' := hu₁_in
      have hu₂_in' : u₂' ∈ tetFinset t₁' := hu₂_in
      change sdSimplexDef K₀ u₁' ⊆ sdSimplexDef K₀ u₂' ∨
        sdSimplexDef K₀ u₂' ⊆ sdSimplexDef K₀ u₁'
      clear hu₁_pos hu₂_pos hu₁_in hu₂_in
      rw [htet_eq] at hu₁_in' hu₂_in'
      generalize sdMkInTet K₀ t₀ ht₀ {x₀} = v₀ at hs0 hu₁_in' hu₂_in'
      generalize sdMkInTet K₀ t₀ ht₀ {x₀, x₁} = v₁ at hs1 hu₁_in' hu₂_in'
      generalize sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂} = v₂ at hs2 hu₁_in' hu₂_in'
      generalize sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃} = v₃ at hs3 hu₁_in' hu₂_in'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in' hu₂_in'
      rcases hu₁_in' with rfl | rfl | rfl | rfl <;>
        rcases hu₂_in' with rfl | rfl | rfl | rfl
      · left; exact Finset.Subset.refl _
      · left; rw [hs0, hs1]; intro z hz; simp at hz ⊢; tauto
      · left; rw [hs0, hs2]; intro z hz; simp at hz ⊢; tauto
      · left; rw [hs0, hs3]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs0, hs1]; intro z hz; simp at hz ⊢; tauto
      · left; exact Finset.Subset.refl _
      · left; rw [hs1, hs2]; intro z hz; simp at hz ⊢; tauto
      · left; rw [hs1, hs3]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs0, hs2]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs1, hs2]; intro z hz; simp at hz ⊢; tauto
      · left; exact Finset.Subset.refl _
      · left; rw [hs2, hs3]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs0, hs3]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs1, hs3]; intro z hz; simp at hz ⊢; tauto
      · right; rw [hs2, hs3]; intro z hz; simp at hz ⊢; tauto
      · left; exact Finset.Subset.refl _
    · rintro ⟨hw_nn, hw_sum, hChain⟩
      let S : Finset (Fin (sdVertCard K₀)) :=
        @Finset.filter _ (fun u : Fin (sdVertCard K₀) => 0 < w u) (Classical.decPred _) Finset.univ
      obtain ⟨u_pos, hu_pos⟩ := hEx_pos_of_sum_one w hw_nn hw_sum
      have hS_ne : S.Nonempty :=
        ⟨u_pos, @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u_pos |>.mpr
          ⟨Finset.mem_univ _, hu_pos⟩⟩
      obtain ⟨u_max, hu_max_S, hu_max_le⟩ :=
        Finset.exists_max_image S (fun u => (sdSimplexDef K₀ u).card) hS_ne
      have hu_max_pos : 0 < w u_max :=
        (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u_max |>.mp hu_max_S).2
      let s_max := sdSimplexDef K₀ u_max
      have hSub_smax : ∀ u ∈ S, sdSimplexDef K₀ u ⊆ s_max := by
        intro u hu
        have hu_w : 0 < w u :=
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u |>.mp hu).2
        rcases hChain u u_max hu_w hu_max_pos with hsub | hsup
        · exact hsub
        · exact (Finset.eq_of_subset_of_card_le hsup (hu_max_le u hu) ▸ Finset.Subset.refl _)
      have hsmax_mem : s_max ∈ sdVertFinset K₀ := hSd_mem u_max
      rcases (Finset.mem_filter.mp hsmax_mem).2 with ⟨_, t₀, ht₀, hsmax_t0⟩
      let a := t₀.1; let b := t₀.2.1; let c := t₀.2.2.1; let d := t₀.2.2.2
      let T₄ : Finset (Fin K₀.n) := tetFinset t₀
      have hdet : 0 < det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) :=
        hK0_det t₀ ht₀
      have hab : a ≠ b := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h, sub_self]; unfold det3Vec; simp
        linarith
      have hac : a ≠ c := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h, sub_self]; unfold det3Vec; simp
        linarith
      have had : a ≠ d := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h, sub_self]; unfold det3Vec; simp
        linarith
      have hbc : b ≠ c := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h]; unfold det3Vec; ring
        linarith
      have hbd : b ≠ d := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h]; unfold det3Vec; ring
        linarith
      have hcd : c ≠ d := by
        intro h
        have h0 : det3Vec (K₀.pos b - K₀.pos a) (K₀.pos c - K₀.pos a) (K₀.pos d - K₀.pos a) = 0 := by
          rw [h]; unfold det3Vec; ring
        linarith
      have hT4_card : T₄.card = 4 := by
        change ({a, b, c, d} : Finset (Fin K₀.n)).card = 4
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]),
            Finset.card_insert_of_notMem (by simp [hcd]),
            Finset.card_singleton]
      let ℱ : Finset (Finset (Fin K₀.n)) := S.image (sdSimplexDef K₀)
      have hℱ_props : ∀ A ∈ ℱ, 1 ≤ A.card ∧ A ⊆ T₄ := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨u, huS, rfl⟩
        have hne : (sdSimplexDef K₀ u).Nonempty := (Finset.mem_filter.mp (hSd_mem u)).2.1
        exact ⟨Finset.one_le_card.mpr hne, Finset.Subset.trans (hSub_smax u huS) hsmax_t0⟩
      have hℱ_chain : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, A₁ ⊆ A₂ ∨ A₂ ⊆ A₁ := by
        intro A₁ hA₁ A₂ hA₂
        rcases Finset.mem_image.mp hA₁ with ⟨u₁, hu₁S, rfl⟩
        rcases Finset.mem_image.mp hA₂ with ⟨u₂, hu₂S, rfl⟩
        exact hChain u₁ u₂
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u₁ |>.mp hu₁S).2
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u₂ |>.mp hu₂S).2
      have hPeel : ∀ (k : ℕ) (T : Finset (Fin K₀.n)),
          T.card = k + 1 →
          (∀ A ∈ ℱ, A.card ≤ k + 1 → A ⊆ T) →
          ∃ x ∈ T, (T.erase x).card = k ∧ (∀ A ∈ ℱ, A.card ≤ k → A ⊆ T.erase x) := by
        intro k T hT_card hT_bound
        let ℱ_k := ℱ.filter (fun A => A.card ≤ k)
        by_cases hFk : ℱ_k.Nonempty
        · obtain ⟨M_k, hMk_in, hMk_max⟩ := Finset.exists_max_image ℱ_k Finset.card hFk
          obtain ⟨hMk_ℱ, hMk_le⟩ := Finset.mem_filter.mp hMk_in
          have hMk_sub_T : M_k ⊆ T := hT_bound M_k hMk_ℱ (Nat.le_succ_of_le hMk_le)
          have hDiff_ne : (T \ M_k).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            have hle := Finset.card_le_card hempty
            omega
          obtain ⟨x, hx_diff⟩ := hDiff_ne
          obtain ⟨hx_T, hx_not_Mk⟩ := Finset.mem_sdiff.mp hx_diff
          refine ⟨x, hx_T, by rw [Finset.card_erase_of_mem hx_T, hT_card]; rfl, ?_⟩
          intro A hA_ℱ hA_le
          have hA_Fk : A ∈ ℱ_k := Finset.mem_filter.mpr ⟨hA_ℱ, hA_le⟩
          have hA_sub_Mk : A ⊆ M_k := by
            rcases hℱ_chain A hA_ℱ M_k hMk_ℱ with hsub | hsup
            · exact hsub
            · rw [Finset.eq_of_subset_of_card_le hsup (hMk_max A hA_Fk)]
          intro y hyA
          have hyM : y ∈ M_k := hA_sub_Mk hyA
          exact Finset.mem_erase.mpr ⟨fun hyx => hx_not_Mk (hyx ▸ hyM), hMk_sub_T hyM⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hFk
          have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hx_T⟩ := hT_ne
          refine ⟨x, hx_T, by rw [Finset.card_erase_of_mem hx_T, hT_card]; rfl, ?_⟩
          intro A hA_ℱ hA_le
          have hA_Fk : A ∈ ℱ_k := Finset.mem_filter.mpr ⟨hA_ℱ, hA_le⟩
          rw [hFk] at hA_Fk
          exact absurd hA_Fk (Finset.notMem_empty A)
      obtain ⟨x₃, hx₃_T4, hT3_card0, hT3_bound0⟩ :=
        hPeel 3 T₄ hT4_card (fun A hA _ => (hℱ_props A hA).2)
      let T₃ := T₄.erase x₃
      have hT3_card : T₃.card = 3 := hT3_card0
      have hT3_bound : ∀ A ∈ ℱ, A.card ≤ 3 → A ⊆ T₃ := hT3_bound0
      obtain ⟨x₂, hx₂_T3, hT2_card0, hT2_bound0⟩ := hPeel 2 T₃ hT3_card hT3_bound
      let T₂ := T₃.erase x₂
      have hT2_card : T₂.card = 2 := hT2_card0
      have hT2_bound : ∀ A ∈ ℱ, A.card ≤ 2 → A ⊆ T₂ := hT2_bound0
      obtain ⟨x₁, hx₁_T2, hT1_card0, hT1_bound0⟩ := hPeel 1 T₂ hT2_card hT2_bound
      let T₁ := T₂.erase x₁
      have hT1_card : T₁.card = 1 := hT1_card0
      have hT1_bound : ∀ A ∈ ℱ, A.card ≤ 1 → A ⊆ T₁ := hT1_bound0
      obtain ⟨x₀, hT1_eq⟩ := Finset.card_eq_one.mp hT1_card
      have hx₀_T1 : x₀ ∈ T₁ := by rw [hT1_eq]; exact Finset.mem_singleton_self x₀
      have hx₀_T2 : x₀ ∈ T₂ := Finset.erase_subset x₁ T₂ hx₀_T1
      have hx₀_T3 : x₀ ∈ T₃ := Finset.erase_subset x₂ T₃ hx₀_T2
      have hx₀_T4 : x₀ ∈ T₄ := Finset.erase_subset x₃ T₄ hx₀_T3
      have hx₁_T3 : x₁ ∈ T₃ := Finset.erase_subset x₂ T₃ hx₁_T2
      have hx₁_T4 : x₁ ∈ T₄ := Finset.erase_subset x₃ T₄ hx₁_T3
      have hx₂_T4 : x₂ ∈ T₄ := Finset.erase_subset x₃ T₄ hx₂_T3
      have h01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₀_T1).1
      have h02 : x₀ ≠ x₂ := (Finset.mem_erase.mp hx₀_T2).1
      have h03 : x₀ ≠ x₃ := (Finset.mem_erase.mp hx₀_T3).1
      have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₁_T2).1
      have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₁_T3).1
      have h23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₂_T3).1
      have hT2_eq : T₂ = {x₀, x₁} := by
        calc T₂ = insert x₁ T₁ := (Finset.insert_erase hx₁_T2).symm
          _ = {x₁, x₀} := by rw [hT1_eq]
          _ = {x₀, x₁} := Finset.pair_comm x₁ x₀
      have hT3_eq : T₃ = {x₀, x₁, x₂} := by
        calc T₃ = insert x₂ T₂ := (Finset.insert_erase hx₂_T3).symm
          _ = insert x₂ {x₀, x₁} := by rw [hT2_eq]
          _ = {x₀, x₁, x₂} := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have hT4_eq : T₄ = {x₀, x₁, x₂, x₃} := by
        calc T₄ = insert x₃ T₃ := (Finset.insert_erase hx₃_T4).symm
          _ = insert x₃ {x₀, x₁, x₂} := by rw [hT3_eq]
          _ = {x₀, x₁, x₂, x₃} := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      have hIn4 : ∀ z ∈ T₄, z = a ∨ z = b ∨ z = c ∨ z = d := by
        intro z hz
        simpa only [T₄, tetFinset, Finset.mem_insert, Finset.mem_singleton] using hz
      obtain ⟨t₁, ht₁_emit, htet₁_eq⟩ :=
        hMemEmit (sdMkInTet K₀ t₀ ht₀) a b c d x₀ x₁ x₂ x₃
          (hIn4 x₀ hx₀_T4) (hIn4 x₁ hx₁_T4) (hIn4 x₂ hx₂_T4) (hIn4 x₃ hx₃_T4)
          h01 h02 h03 h12 h13 h23
      have ht₁_mem : t₁ ∈ K₁.tets := by
        change t₁ ∈ sdTets K₀
        unfold sdTets
        rw [List.mem_flatMap]
        exact ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ht₁_emit⟩
      refine ⟨t₁, ht₁_mem, hw_nn, hw_sum, fun u hu_not => ?_⟩
      by_contra hwu_ne
      have hu_pos' : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hwu_ne)
      let u' : Fin (sdVertCard K₀) := u
      have hu_S : u' ∈ S :=
        @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u' |>.mpr
          ⟨Finset.mem_univ u', hu_pos'⟩
      let A := sdSimplexDef K₀ u'
      have hA_ℱ : A ∈ ℱ := Finset.mem_image_of_mem _ hu_S
      obtain ⟨hA_ge1, hA_sub4⟩ := hℱ_props A hA_ℱ
      have hA_le4 : A.card ≤ 4 := hT4_card ▸ Finset.card_le_card hA_sub4
      have hu_in : u' ∈ tetFinset t₁ := by
        rw [htet₁_eq, ← hT1_eq, ← hT2_eq, ← hT3_eq, ← hT4_eq]
        have hcase : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
        rcases hcase with hc1 | hc2 | hc3 | hc4
        · have hA_eq : A = T₁ :=
            Finset.eq_of_subset_of_card_le (hT1_bound A hA_ℱ (le_of_eq hc1)) (by omega)
          have hmk : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ T₁) = T₁ :=
            hMk_def t₀ ht₀ T₁ ⟨x₀, hx₀_T1⟩
              (Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
          have hu_eq : u' = sdMkInTet K₀ t₀ ht₀ T₁ := hSd_inj (hA_eq.trans hmk.symm)
          rw [hu_eq]; simp
        · have hA_eq : A = T₂ :=
            Finset.eq_of_subset_of_card_le (hT2_bound A hA_ℱ (le_of_eq hc2)) (by omega)
          have hmk : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ T₂) = T₂ :=
            hMk_def t₀ ht₀ T₂ ⟨x₀, hx₀_T2⟩
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          have hu_eq : u' = sdMkInTet K₀ t₀ ht₀ T₂ := hSd_inj (hA_eq.trans hmk.symm)
          rw [hu_eq]; simp
        · have hA_eq : A = T₃ :=
            Finset.eq_of_subset_of_card_le (hT3_bound A hA_ℱ (le_of_eq hc3)) (by omega)
          have hmk : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ T₃) = T₃ :=
            hMk_def t₀ ht₀ T₃ ⟨x₀, hx₀_T3⟩ (Finset.erase_subset _ _)
          have hu_eq : u' = sdMkInTet K₀ t₀ ht₀ T₃ := hSd_inj (hA_eq.trans hmk.symm)
          rw [hu_eq]; simp
        · have hA_eq : A = T₄ :=
            Finset.eq_of_subset_of_card_le hA_sub4 (by omega)
          have hmk : sdSimplexDef K₀ (sdMkInTet K₀ t₀ ht₀ T₄) = T₄ :=
            hMk_def t₀ ht₀ T₄ ⟨x₀, hx₀_T4⟩ (Finset.Subset.refl _)
          have hu_eq : u' = sdMkInTet K₀ t₀ ht₀ T₄ := hSd_inj (hA_eq.trans hmk.symm)
          rw [hu_eq]; simp
      exact hu_not hu_in

  
  have hJ3 : (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
        1 ≤ σ.card ∧ σ.card ≤ 3 ∧ IsCompact (csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ)) ∧
      (∀ σ₁ σ₂ : Finset (Fin K₀.n), σ₁ ⊆ σ₂ →
        csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₂ ⊆
          csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ₁) ∧
      (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → σ.card = 3 →
        ∀ q₁ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ,
        ∀ q₂ ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q₁ = q₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ hσ_sub
      have hσ_ne : σ.Nonempty := (Finset.mem_filter.mp hσ).2.1
      have h1 : 1 ≤ σ.card := Finset.one_le_card.mpr hσ_ne
      obtain ⟨q₀, w₀, hw₀_carr, hw₀_supp, _⟩ := hBlock_ne σ hσ hσ_sub
      obtain ⟨hw₀_nn, hw₀_sum, _⟩ := (hJ2 w₀).mp hw₀_carr
      obtain ⟨u₀, hu₀_pos⟩ := hEx_pos_of_sum_one w₀ hw₀_nn hw₀_sum
      obtain ⟨hσ_u0, _, hnot_sub_u0, _⟩ := (hMem_blockVerts σ u₀).mp (hw₀_supp u₀ hu₀_pos)
      have hne_u0 : σ ≠ sdSimplexDef K₀ u₀ := fun heq => hnot_sub_u0 (heq ▸ hσ_sub)
      have hssub : σ ⊂ sdSimplexDef K₀ u₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hσ_u0, hne_u0⟩
      have hlt_card : σ.card < (sdSimplexDef K₀ u₀).card := Finset.card_lt_card hssub
      rcases (Finset.mem_filter.mp (hSd_mem u₀)).2.2 with ⟨t, _, hu0_t⟩
      have hle4 : (sdSimplexDef K₀ u₀).card ≤ 4 :=
        le_trans (Finset.card_le_card hu0_t) (hTetCard_le4 t)
      have h3 : σ.card ≤ 3 := by omega
      let B_verts := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
      have hEq_blk : csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ =
          K₁.geomMap '' (K₁.carrier ∩
            ⋂ u : Fin K₁.n, ⋂ (_ : u ∉ B_verts), {w : Fin K₁.n → ℝ | w u = 0}) := by
        ext y
        simp only [csus_blockCarrier, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff,
          Set.mem_iInter]
        constructor
        · rintro ⟨w, hw_carr, hw_supp, rfl⟩
          have hw_nn : ∀ u, 0 ≤ w u := ((hJ2 w).mp hw_carr).1
          refine ⟨w, ⟨hw_carr, fun u hu_not => ?_⟩, rfl⟩
          by_contra hne
          exact hu_not (hw_supp u (lt_of_le_of_ne (hw_nn u) (Ne.symm hne)))
        · rintro ⟨w, ⟨hw_carr, hw_zero⟩, rfl⟩
          refine ⟨w, hw_carr, fun u hu_pos => ?_, rfl⟩
          by_contra hu_not
          exact ne_of_gt hu_pos (hw_zero u hu_not)
      rw [hEq_blk]
      have hClosed_z : IsClosed
          (⋂ u : Fin K₁.n, ⋂ (_ : u ∉ B_verts), {w : Fin K₁.n → ℝ | w u = 0}) :=
        isClosed_iInter fun u => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply u) continuous_const
      exact ⟨h1, h3, (hComp_K1.inter_right hClosed_z).image hCont_geom⟩
    · intro σ₁ σ₂ h12 y hy
      rcases hy with ⟨w, hw_carr, hw_supp, rfl⟩
      refine ⟨w, hw_carr, fun u hu_pos => ?_, rfl⟩
      obtain ⟨h2, hne, hn, hs⟩ := (hMem_blockVerts σ₂ u).mp (hw_supp u hu_pos)
      exact (hMem_blockVerts σ₁ u).mpr ⟨Finset.Subset.trans h12 h2, hne, hn, hs⟩
    · intro σ hσ hσ_sub hcard3 q₁ hq₁ q₂ hq₂
      have hSimp : K₀.isSimplexOf σ := (Finset.mem_filter.mp hσ).2
      obtain ⟨t₀, ⟨ht₀_in, hσ_t0, hside_t0⟩, ht₀_uniq⟩ :=
        hTri_uniq σ hcard3 hSimp hσ_sub sgn hsgn
      have hs0 : tetFinset t₀ ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSimp.1.mono hσ_t0, t₀, ht₀_in,
          Finset.Subset.refl _⟩
      let u₀ : Fin K₁.n := sdVertEquiv K₀ ⟨tetFinset t₀, hs0⟩
      have hu₀_def : sdSimplexDef K₀ u₀ = tetFinset t₀ := by
        unfold sdSimplexDef u₀
        rw [Equiv.symm_apply_apply]
      have hVert_eq : ∀ u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ, u = u₀ := by
        intro u hu
        obtain ⟨hσ_u, _, hnot_u, hside_u⟩ := (hMem_blockVerts σ u).mp hu
        have hssub : σ ⊂ sdSimplexDef K₀ u :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hσ_u, fun heq => hnot_u (heq ▸ hσ_sub)⟩
        have hgt3 : 3 < (sdSimplexDef K₀ u).card := hcard3 ▸ Finset.card_lt_card hssub
        rcases (Finset.mem_filter.mp (hSd_mem u)).2.2 with ⟨t, ht_in, hu_t⟩
        have hle4 := hTetCard_le4 t
        have heq_t : sdSimplexDef K₀ u = tetFinset t :=
          Finset.eq_of_subset_of_card_le hu_t (by omega)
        have ht_eq_t0 : t = t₀ :=
          ht₀_uniq t ⟨ht_in, heq_t ▸ hσ_u, heq_t ▸ hside_u⟩
        exact hSd_inj (heq_t.trans (ht_eq_t0 ▸ hu₀_def.symm))
      have hPt_eq : ∀ q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ, q = K₁.pos u₀ := by
        rintro q ⟨w, hw_carr, hw_supp, rfl⟩
        obtain ⟨hw_nn, hw_sum, _⟩ := (hJ2 w).mp hw_carr
        have hw_other : ∀ u : Fin K₁.n, u ≠ u₀ → w u = 0 := by
          intro u hne
          by_contra hnz
          exact hne (hVert_eq u (hw_supp u (lt_of_le_of_ne (hw_nn u) (Ne.symm hnz))))
        have hw_u0 : w u₀ = 1 := by
          have hsum1 : ∑ u : Fin K₁.n, w u = w u₀ :=
            Finset.sum_eq_single u₀ (fun u _ hne => hw_other u hne)
              (fun h => absurd (Finset.mem_univ u₀) h)
          linarith
        unfold CombMan3.geomMap
        rw [Finset.sum_eq_single u₀ (fun u _ hne => by rw [hw_other u hne, zero_smul])
              (fun h => absurd (Finset.mem_univ u₀) h),
            hw_u0, one_smul]
      exact (hPt_eq q₁ hq₁).trans (hPt_eq q₂ hq₂).symm

  
  have hJ4 : ∀ (p q : R3) (σ : Finset (Fin K₀.n)) (t : ℝ),
      p ∈ F_core →
      σ ∈ sdVertFinset K₀ →
      σ ⊆ V_S₀ →
      (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) →
      q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ →
      t ∈ Set.Ioo (0 : ℝ) 1 →
      let z := (1 - t) • p + t • q
      z ∈ W_core ∧
      csus_baryCoords K₀ z = (1 - t) • csus_baryCoords K₀ p + t • csus_baryCoords K₀ q ∧
      csus_f2 K₀ V_S₀ z = t ∧
      π₀ z = p ∧
      Φ_bic z = sgn * Ψ_K z ∧
      0 < sgn * Φ_bic z ∧
      ∃ t₁ ∈ K₁.tets,
        csus_baryCoords K₀ p ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        csus_baryCoords K₀ q ∈ simplexCarrier K₁.n (tetFinset t₁) ∧
        csus_baryCoords K₀ z ∈ simplexCarrier K₁.n (tetFinset t₁) := by
    intro p q σ t hp_F hσ hσ_sub hp_supp hq_blk ht
    dsimp only
    let z := (1 - t) • p + t • q
    obtain ⟨ht0, ht1⟩ := ht
    have h1t_pos : 0 < 1 - t := by linarith
    have hp_W : p ∈ W_core := hF_sub hp_F
    let w_p := csus_baryCoords K₀ p
    let w_q := csus_baryCoords K₀ q
    obtain ⟨hwp_carr, hwp_geom⟩ := hBary_right p hp_W
    obtain ⟨hwp_nn, hwp_sum, hwp_chain⟩ := (hJ2 w_p).mp hwp_carr
    have hwp_VS1 : ∀ u : Fin K₁.n, 0 < w_p u → u ∈ V_S₁ :=
      (hK1_full w_p hwp_carr).mp (hwp_geom.symm ▸ hp_F)
    have hwp_zero_out : ∀ u : Fin K₁.n, u ∉ V_S₁ → w_p u = 0 := by
      intro u hu_not
      by_contra hnz
      exact hu_not (hwp_VS1 u (lt_of_le_of_ne (hwp_nn u) (Ne.symm hnz)))
    rcases hq_blk with ⟨wq_raw, hwq_raw_carr, hwq_raw_supp, hwq_raw_geom⟩
    have hwq_eq_raw : w_q = wq_raw := by
      dsimp only [w_q]
      rw [← hwq_raw_geom]
      exact hBary_left wq_raw hwq_raw_carr
    have hwq_carr : w_q ∈ K₁.carrier := hwq_eq_raw ▸ hwq_raw_carr
    have hwq_geom : K₁.geomMap w_q = q := hwq_eq_raw ▸ hwq_raw_geom
    have hwq_supp : ∀ u : Fin K₁.n, 0 < w_q u → u ∈ csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ :=
      hwq_eq_raw ▸ hwq_raw_supp
    obtain ⟨hwq_nn, hwq_sum, hwq_chain⟩ := (hJ2 w_q).mp hwq_carr
    have hwq_not_VS1 : ∀ u : Fin K₁.n, 0 < w_q u → u ∉ V_S₁ := by
      intro u hu_pos hu_in
      have hblk := (hMem_blockVerts σ u).mp (hwq_supp u hu_pos)
      exact hblk.2.2.1 ((hMem_VS1 u).mp hu_in)
    have hwq_zero_in : ∀ u : Fin K₁.n, u ∈ V_S₁ → w_q u = 0 := by
      intro u hu_in
      by_contra hnz
      exact hwq_not_VS1 u (lt_of_le_of_ne (hwq_nn u) (Ne.symm hnz)) hu_in
    let w_z : Fin K₁.n → ℝ := (1 - t) • w_p + t • w_q
    have hwz_nn : ∀ u : Fin K₁.n, 0 ≤ w_z u := by
      intro u
      dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (le_of_lt h1t_pos) (hwp_nn u))
        (mul_nonneg (le_of_lt ht0) (hwq_nn u))
    have hwz_sum : ∑ u : Fin K₁.n, w_z u = 1 := by
      dsimp only [w_z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hwp_sum, hwq_sum]
      ring
    have hwz_pos_or : ∀ u : Fin K₁.n, 0 < w_z u → 0 < w_p u ∨ 0 < w_q u := by
      intro u hu_pos
      dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu_pos
      by_contra hnor
      have h1 : w_p u = 0 := le_antisymm (not_lt.mp fun h => hnor (Or.inl h)) (hwp_nn u)
      have h2 : w_q u = 0 := le_antisymm (not_lt.mp fun h => hnor (Or.inr h)) (hwq_nn u)
      rw [h1, h2] at hu_pos
      linarith
    have hwz_carr : w_z ∈ K₁.carrier := by
      refine (hJ2 w_z).mpr ⟨hwz_nn, hwz_sum, fun u₁ u₂ hu₁ hu₂ => ?_⟩
      rcases hwz_pos_or u₁ hu₁ with hp1 | hq1 <;> rcases hwz_pos_or u₂ hu₂ with hp2 | hq2
      · exact hwp_chain u₁ u₂ hp1 hp2
      · left
        exact Finset.Subset.trans (hp_supp u₁ hp1)
          ((hMem_blockVerts σ u₂).mp (hwq_supp u₂ hq2)).1
      · right
        exact Finset.Subset.trans (hp_supp u₂ hp2)
          ((hMem_blockVerts σ u₁).mp (hwq_supp u₁ hq1)).1
      · exact hwq_chain u₁ u₂ hq1 hq2
    rcases hwz_carr with ⟨t₁, ht₁, _, _, hwz_t1_zero⟩
    have hwp_t1 : w_p ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨hwp_nn, hwp_sum, fun u hu_not => ?_⟩
      have hz0 : (1 - t) * w_p u + t * w_q u = 0 := hwz_t1_zero u hu_not
      have hnn1 : 0 ≤ (1 - t) * w_p u := mul_nonneg (le_of_lt h1t_pos) (hwp_nn u)
      have hnn2 : 0 ≤ t * w_q u := mul_nonneg (le_of_lt ht0) (hwq_nn u)
      have hmul0 : (1 - t) * w_p u = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt h1t_pos)
    have hwq_t1 : w_q ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨hwq_nn, hwq_sum, fun u hu_not => ?_⟩
      have hz0 : (1 - t) * w_p u + t * w_q u = 0 := hwz_t1_zero u hu_not
      have hnn1 : 0 ≤ (1 - t) * w_p u := mul_nonneg (le_of_lt h1t_pos) (hwp_nn u)
      have hnn2 : 0 ≤ t * w_q u := mul_nonneg (le_of_lt ht0) (hwq_nn u)
      have hmul0 : t * w_q u = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt ht0)
    have hwz_t1 : w_z ∈ simplexCarrier K₁.n (tetFinset t₁) := ⟨hwz_nn, hwz_sum, hwz_t1_zero⟩
    have hwz_geom : K₁.geomMap w_z = z := by
      dsimp only [w_z, z]
      rw [hGeom_lin, hwp_geom, hwq_geom]
    have hz_W : z ∈ W_core := by
      rw [← hK1_img]
      exact ⟨w_z, ⟨t₁, ht₁, hwz_t1⟩, hwz_geom⟩
    have hbary_z : csus_baryCoords K₀ z = w_z := by
      rw [← hwz_geom]
      exact hBary_left w_z ⟨t₁, ht₁, hwz_t1⟩
    have hf2_z : csus_f2 K₀ V_S₀ z = t := by
      unfold csus_f2
      rw [hbary_z]
      have hsum_congr :
          ∑ u ∈ Finset.univ \ V_S₁, w_z u =
          ∑ u ∈ Finset.univ \ V_S₁, t * w_q u := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [Finset.mem_sdiff] at hu
        dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hwp_zero_out u hu.2, mul_zero, zero_add]
      have hsum_wq :
          ∑ u ∈ Finset.univ \ V_S₁, w_q u =
          ∑ u : Fin K₁.n, w_q u := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
        rw [Finset.mem_sdiff] at hu_not
        have hu_in : u ∈ V_S₁ := by tauto
        exact hwq_zero_in u hu_in
      change ∑ u ∈ Finset.univ \ V_S₁, w_z u = t
      rw [hsum_congr, ← Finset.mul_sum, hsum_wq, hwq_sum, mul_one]
    have hpi0_z : π₀ z = p := by
      change csus_pi0Fn K₀ V_S₀ z = p
      unfold csus_pi0Fn
      rw [hbary_z, hf2_z]
      have hfn_eq : (fun u : Fin (sdCombMan K₀).n =>
          if u ∈ V_S₁ then w_z u / (1 - t) else 0) = w_p := by
        ext u
        by_cases hu : u ∈ V_S₁
        · simp only [hu, ↓reduceIte]
          dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hwq_zero_in u hu, mul_zero, add_zero, mul_div_cancel_left₀ _ (ne_of_gt h1t_pos)]
        · simp only [hu, ↓reduceIte]
          exact (hwp_zero_out u hu).symm
      change K₁.geomMap _ = p
      rw [hfn_eq, hwp_geom]
    obtain ⟨u_q0, hu_q0_pos⟩ := hEx_pos_of_sum_one w_q hwq_nn hwq_sum
    have hu_q0_not : u_q0 ∉ V_S₁ := hwq_not_VS1 u_q0 hu_q0_pos
    have hu_q0_zpos : 0 < csus_baryCoords K₀ z u_q0 := by
      rw [hbary_z]
      dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (1 - t) * w_p u_q0 := mul_nonneg (le_of_lt h1t_pos) (hwp_nn u_q0)
      have h2 : 0 < t * w_q u_q0 := mul_pos ht0 hu_q0_pos
      linarith
    obtain ⟨u_ch, hu_ch_not, hu_ch_pos, hbic_eq⟩ :=
      hBic_witness z ⟨u_q0, hu_q0_not, hu_q0_zpos⟩
    have hu_ch_wq_pos : 0 < w_q u_ch := by
      rw [hbary_z] at hu_ch_pos
      dsimp only [w_z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu_ch_pos
      rw [hwp_zero_out u_ch hu_ch_not, mul_zero, zero_add] at hu_ch_pos
      exact pos_of_mul_pos_right hu_ch_pos (le_of_lt ht0)
    have hside_ch : sideOfSimp (sdSimplexDef K₀ u_ch) = sgn :=
      ((hMem_blockVerts σ u_ch).mp (hwq_supp u_ch hu_ch_wq_pos)).2.2.2
    have hbic_z : Φ_bic z = sgn * Ψ_K z := by rw [hbic_eq, hside_ch]
    have hsgn_bic : 0 < sgn * Φ_bic z := by
      rw [hbic_z, ← mul_assoc, hsgn_sq, one_mul]
      exact lt_of_lt_of_le (hf2_z ▸ ht0) (hf2_le_psi z hz_W)
    exact ⟨hz_W, hbary_z, hf2_z, hpi0_z, hbic_z, hsgn_bic,
      t₁, ht₁, hwp_t1, hwq_t1, hbary_z.symm ▸ hwz_t1⟩

  
  have hJ5 : ∀ z ∈ W_core,
      let t := csus_f2 K₀ V_S₀ z
      t ∈ Set.Ioo (0 : ℝ) 1 →
      0 < sgn * Φ_bic z →
      let p := π₀ z
      let q := p + t⁻¹ • (z - p)
      p ∈ F_core ∧
      z = (1 - t) • p + t • q ∧
      ∃ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ ∧
        (∃ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u ∧ sdSimplexDef K₀ u = σ) ∧
        (∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ) ∧
        q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ := by
    intro z hz_W
    dsimp only
    intro ht hsgn_bic
    let t := csus_f2 K₀ V_S₀ z
    let p := π₀ z
    let q := p + t⁻¹ • (z - p)
    obtain ⟨ht0, ht1⟩ := ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_pos : 0 < 1 - t := by linarith
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
    have hz_eq_pq : z = (1 - t) • p + t • q := by
      dsimp only [q]
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht_ne, one_smul, ← add_assoc, ← add_smul]
      simp [sub_add_cancel]
    let w : Fin K₁.n → ℝ := csus_baryCoords K₀ z
    have hw_carr : w ∈ K₁.carrier := (hBary_right z hz_W).1
    have hw_geom : K₁.geomMap w = z := (hBary_right z hz_W).2
    obtain ⟨hw_nn, hw_sum, hw_chain⟩ := (hJ2 w).mp hw_carr
    rcases hw_carr with ⟨t₁, ht₁, _, _, hw_t1_zero0⟩
    have hw_t1_zero : ∀ u ∉ tetFinset t₁, w u = 0 := hw_t1_zero0
    have hsum_split :
        (∑ u ∈ Finset.univ \ V_S₁, w u) +
        (∑ u ∈ V_S₁, w u) = ∑ u : Fin K₁.n, w u :=
      Finset.sum_sdiff (Finset.subset_univ V_S₁)
    have hsum_out : ∑ u ∈ Finset.univ \ V_S₁, w u = t := rfl
    have hsum_in : ∑ u ∈ V_S₁, w u = 1 - t := by linarith
    let w_p : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w u / (1 - t) else 0
    let w_q : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w u / t
    have hwp_nn : ∀ u : Fin K₁.n, 0 ≤ w_p u := by
      intro u
      dsimp only [w_p]
      split_ifs
      · exact div_nonneg (hw_nn u) (le_of_lt h1t_pos)
      · exact le_rfl
    have hwp_sum : ∑ u : Fin K₁.n, w_p u = 1 := by
      classical
      change (∑ u ∈ Finset.univ, if u ∈ V_S₁ then w u / (1 - t) else 0) = 1
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hsum_in, div_self h1t_ne]
    have hwp_t1 : w_p ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨hwp_nn, hwp_sum, fun u hu_not => ?_⟩
      dsimp only [w_p]
      split_ifs
      · rw [hw_t1_zero u hu_not, zero_div]
      · rfl
    have hwp_carr : w_p ∈ K₁.carrier := ⟨t₁, ht₁, hwp_t1⟩
    have hwq_nn : ∀ u : Fin K₁.n, 0 ≤ w_q u := by
      intro u
      dsimp only [w_q]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hw_nn u) (le_of_lt ht0)
    have hwq_sum : ∑ u : Fin K₁.n, w_q u = 1 := by
      classical
      have hite_eq : (∑ u ∈ Finset.univ, if u ∈ V_S₁ then (0 : ℝ) else w u / t) =
          ∑ u ∈ Finset.univ, if u ∈ Finset.univ \ V_S₁ then w u / t else 0 := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : u ∈ V_S₁ <;> simp [hu]
      change (∑ u ∈ Finset.univ, if u ∈ V_S₁ then (0 : ℝ) else w u / t) = 1
      rw [hite_eq, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hsum_out,
        div_self ht_ne]
    have hwq_t1 : w_q ∈ simplexCarrier K₁.n (tetFinset t₁) := by
      refine ⟨hwq_nn, hwq_sum, fun u hu_not => ?_⟩
      dsimp only [w_q]
      split_ifs
      · rfl
      · rw [hw_t1_zero u hu_not, zero_div]
    have hwq_carr : w_q ∈ K₁.carrier := ⟨t₁, ht₁, hwq_t1⟩
    have hp_geom : K₁.geomMap w_p = p := rfl
    have hwp_supp_VS1 : ∀ u : Fin K₁.n, 0 < w_p u → u ∈ V_S₁ := by
      intro u hu_pos
      dsimp only [w_p] at hu_pos
      split_ifs at hu_pos with hu
      · exact hu
      · exact absurd hu_pos (lt_irrefl 0)
    have hp_F : p ∈ F_core := by
      rw [← hp_geom]
      exact (hK1_full w_p hwp_carr).mpr hwp_supp_VS1
    have hbary_p : csus_baryCoords K₀ p = w_p := by
      rw [← hp_geom]
      exact hBary_left w_p hwp_carr
    have hw_comb : w = (1 - t) • w_p + t • w_q := by
      ext u
      dsimp only [w_p, w_q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hu
      · rw [mul_zero, add_zero, mul_div_cancel₀ _ h1t_ne]
      · rw [mul_zero, zero_add, mul_div_cancel₀ _ ht_ne]
    have hz_comb : z = (1 - t) • p + t • K₁.geomMap w_q := by
      rw [← hw_geom, hw_comb, hGeom_lin, hp_geom]
    have hq_geom : q = K₁.geomMap w_q := by
      have hdiff : z - p = t • (K₁.geomMap w_q - p) := by
        calc z - p = ((1 - t) • p + t • K₁.geomMap w_q) - p := by rw [← hz_comb]
          _ = t • (K₁.geomMap w_q - p) := by module
      dsimp only [q]
      rw [hdiff, smul_smul, inv_mul_cancel₀ ht_ne, one_smul, add_sub_cancel]
    let S_p : Finset (Fin K₁.n) :=
      @Finset.filter _ (fun u : Fin K₁.n => 0 < w_p u) (Classical.decPred _) Finset.univ
    obtain ⟨u_p0, hu_p0_pos⟩ := hEx_pos_of_sum_one w_p hwp_nn hwp_sum
    have hSp_ne : S_p.Nonempty :=
      ⟨u_p0, @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u_p0 |>.mpr
        ⟨Finset.mem_univ _, hu_p0_pos⟩⟩
    obtain ⟨u_max, hu_max_Sp, hu_max_le⟩ :=
      Finset.exists_max_image S_p (fun u => (sdSimplexDef K₀ u).card) hSp_ne
    have hu_max_wp : 0 < w_p u_max :=
      (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u_max |>.mp hu_max_Sp).2
    have hu_max_VS1 : u_max ∈ V_S₁ := hwp_supp_VS1 u_max hu_max_wp
    have hu_max_w : 0 < w u_max := by
      dsimp only [w_p] at hu_max_wp
      simp only [hu_max_VS1, ↓reduceIte] at hu_max_wp
      exact (div_pos_iff_of_pos_right h1t_pos).mp hu_max_wp
    let σ := sdSimplexDef K₀ u_max
    have hσ_mem : σ ∈ sdVertFinset K₀ := hSd_mem u_max
    have hσ_ne : σ.Nonempty := (Finset.mem_filter.mp hσ_mem).2.1
    have hσ_sub : σ ⊆ V_S₀ := (hMem_VS1 u_max).mp hu_max_VS1
    obtain ⟨_, _, hwp_chain⟩ := (hJ2 w_p).mp hwp_carr
    have hp_dom : ∀ u : Fin K₁.n, 0 < csus_baryCoords K₀ p u → sdSimplexDef K₀ u ⊆ σ := by
      intro u hu_pos
      rw [hbary_p] at hu_pos
      have hu_Sp : u ∈ S_p :=
        @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u |>.mpr
          ⟨Finset.mem_univ u, hu_pos⟩
      rcases hwp_chain u u_max hu_pos hu_max_wp with hsub | hsup
      · exact hsub
      · exact (Finset.eq_of_subset_of_card_le hsup (hu_max_le u hu_Sp) ▸ Finset.Subset.refl _)
    have hv_out_props : ∀ v : Fin K₁.n, v ∉ V_S₁ → 0 < w v →
        σ ⊆ sdSimplexDef K₀ v ∧
        (sdSimplexDef K₀ v ∩ V_S₀).Nonempty ∧
        ¬ (sdSimplexDef K₀ v ⊆ V_S₀) := by
      intro v hv_not hv_pos
      have hv_not_sub : ¬ (sdSimplexDef K₀ v ⊆ V_S₀) :=
        fun hsub => hv_not ((hMem_VS1 v).mpr hsub)
      have hσ_v : σ ⊆ sdSimplexDef K₀ v := by
        rcases hw_chain u_max v hu_max_w hv_pos with hsub | hsup
        · exact hsub
        · exact absurd (Finset.Subset.trans hsup hσ_sub) hv_not_sub
      obtain ⟨x₀, hx₀_σ⟩ := hσ_ne
      exact ⟨hσ_v, ⟨x₀, Finset.mem_inter.mpr ⟨hσ_v hx₀_σ, hσ_sub hx₀_σ⟩⟩, hv_not_sub⟩
    obtain ⟨v₀, hv₀_wq⟩ := hEx_pos_of_sum_one w_q hwq_nn hwq_sum
    have hv₀_not : v₀ ∉ V_S₁ := by
      intro hv₀_in
      dsimp only [w_q] at hv₀_wq
      simp only [hv₀_in, ↓reduceIte] at hv₀_wq
      exact lt_irrefl 0 hv₀_wq
    have hv₀_w : 0 < w v₀ := by
      dsimp only [w_q] at hv₀_wq
      simp only [hv₀_not, ↓reduceIte] at hv₀_wq
      exact (div_pos_iff_of_pos_right ht0).mp hv₀_wq
    obtain ⟨u_ch, hu_ch_not, hu_ch_w, hbic_eq⟩ := hBic_witness z ⟨v₀, hv₀_not, hv₀_w⟩
    obtain ⟨_, hu_ch_inter, hu_ch_nsub⟩ := hv_out_props u_ch hu_ch_not hu_ch_w
    have hside_ch_pm : sideOfSimp (sdSimplexDef K₀ u_ch) = 1 ∨
        sideOfSimp (sdSimplexDef K₀ u_ch) = -1 :=
      hSide_pm (sdSimplexDef K₀ u_ch) (hSd_mem u_ch) hu_ch_inter hu_ch_nsub
    have hpsi_pos : 0 < Ψ_K z := lt_of_lt_of_le ht0 (hf2_le_psi z hz_W)
    have hside_ch : sideOfSimp (sdSimplexDef K₀ u_ch) = sgn := by
      rw [hbic_eq] at hsgn_bic
      rcases hsgn with rfl | rfl <;> rcases hside_ch_pm with h1 | h2
      · exact h1
      · rw [h2] at hsgn_bic; linarith
      · rw [h1] at hsgn_bic; linarith
      · exact h2
    have hq_blk : q ∈ csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ := by
      refine ⟨w_q, hwq_carr, fun v hv_wq => ?_, hq_geom.symm⟩
      have hv_not : v ∉ V_S₁ := by
        intro hv_in
        dsimp only [w_q] at hv_wq
        simp only [hv_in, ↓reduceIte] at hv_wq
        exact lt_irrefl 0 hv_wq
      have hv_w : 0 < w v := by
        dsimp only [w_q] at hv_wq
        simp only [hv_not, ↓reduceIte] at hv_wq
        exact (div_pos_iff_of_pos_right ht0).mp hv_wq
      obtain ⟨hσ_v, hv_inter, hv_nsub⟩ := hv_out_props v hv_not hv_w
      have hside_v : sideOfSimp (sdSimplexDef K₀ v) = sgn := by
        rcases hw_chain v u_ch hv_w hu_ch_w with hsub | hsup
        · rw [hSide_mono (sdSimplexDef K₀ v) (hSd_mem v) (sdSimplexDef K₀ u_ch) (hSd_mem u_ch)
            hsub hv_inter hv_nsub, hside_ch]
        · rw [← hSide_mono (sdSimplexDef K₀ u_ch) (hSd_mem u_ch) (sdSimplexDef K₀ v) (hSd_mem v)
            hsup hu_ch_inter hu_ch_nsub, hside_ch]
      exact (hMem_blockVerts σ v).mpr ⟨hσ_v, hv_inter, hv_nsub, hside_v⟩
    exact ⟨hp_F, hz_eq_pq, σ, hσ_mem, hσ_sub,
      ⟨u_max, hbary_p.symm ▸ hu_max_wp, rfl⟩, hp_dom, hq_blk⟩

  exact ⟨hJ1, hJ2, hJ3, hJ4, hJ5⟩

