import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part42
import Submission.ConwayDiagram.SharedPL.Part45

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slice_bary_embedding_and_properness : ∀ (M O_B : Set R3) (K : CombMan3)
      (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
        f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
      SliceBdryEdgesSpec K tris_D →
      Set.MapsTo (sliceIota K tris_D)
        (surf2Carrier (sliceN K tris_D) (sliceTris K tris_D)) K.carrier ∧
      Set.InjOn (sliceIota K tris_D)
        (surf2Carrier (sliceN K tris_D) (sliceTris K tris_D)) ∧
      (∀ f_S ∈ sliceTris K tris_D, ∃ t_K ∈ K.tets,
        (sliceIota K tris_D) '' (simplexCarrier (sliceN K tris_D) f_S) ⊆
          simplexCarrier K.n (tetFinset t_K)) ∧
      (∀ w ∈ surf2Carrier (sliceN K tris_D) (sliceTris K tris_D),
        (sliceIota K tris_D) w ∈ K.bdryCarrier ↔
          w ∈ surf2BdryCarrier (sliceN K tris_D) (sliceTris K tris_D)) ∧
      (∀ w ∈ surf2BdryCarrier (sliceN K tris_D) (sliceTris K tris_D),
        (sliceIota K tris_D) w ∉ K.newBdryCarrier ∧
          K.geomMap ((sliceIota K tris_D) w) ∈ O_B) :=
by
  intro M O_B K tris_D cyc_D _hValid hFaces _hDisk hWalk hRim hSpec
  let N_S : ℕ := sliceN K tris_D
  let tris_S : List (Finset (Fin N_S)) := sliceTris K tris_D
  let I₀ : Finset (Finset (Fin K.n)) := sdIntVerts K.n tris_D
  let pairOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
    fun j => ((sliceEquiv K tris_D).symm j).val

  
  have hPairInj : Function.Injective pairOf := by
    intro j₁ j₂ hEq
    exact (sliceEquiv K tris_D).symm.injective (Subtype.ext hEq)
  have hPairMem : ∀ j : Fin N_S, pairOf j ∈ sdMidpointFinset K tris_D :=
    fun j => ((sliceEquiv K tris_D).symm j).2
  have hPairOfMk : ∀ (p : Finset (Fin K.n) × Finset (Fin K.n))
      (hp : p ∈ sdMidpointFinset K tris_D),
      pairOf (sliceEquiv K tris_D ⟨p, hp⟩) = p := by
    intro p hp
    dsimp only [pairOf]
    rw [Equiv.symm_apply_apply]
  have hMkPairOf : ∀ (j : Fin N_S) (hp : pairOf j ∈ sdMidpointFinset K tris_D),
      sliceEquiv K tris_D ⟨pairOf j, hp⟩ = j := by
    intro j hp
    have hsub : (⟨pairOf j, hp⟩ : ↥(sdMidpointFinset K tris_D)) = (sliceEquiv K tris_D).symm j :=
      Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  have hPairProps : ∀ j : Fin N_S,
      (pairOf j).1 ∈ I₀ ∧
      (pairOf j).1.Nonempty ∧
      (pairOf j).1 ∉ sdBdryVerts K.n tris_D ∧
      (pairOf j).2 ∈ combSimplices K ∧
      (pairOf j).2.Nonempty ∧
      (pairOf j).2 ∉ I₀ ∧
      ((pairOf j).1 ⊂ (pairOf j).2 ∨ (pairOf j).2 ⊂ (pairOf j).1) := by
    intro j
    have hm := hPairMem j
    simp only [sdMidpointFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hm
    rcases hm with ⟨⟨h1_I0, h2_comb, h2_not_I0⟩, hcmp⟩
    have h1_sdiff := Finset.mem_sdiff.mp h1_I0
    have h1_ne : (pairOf j).1.Nonempty := (Finset.mem_filter.mp h1_sdiff.1).2.1
    have h2_ne : (pairOf j).2.Nonempty := (Finset.mem_filter.mp h2_comb).2.1
    exact ⟨h1_I0, h1_ne, h1_sdiff.2, h2_comb, h2_ne, h2_not_I0, hcmp⟩

  have hBaryNonneg : ∀ (s : Finset (Fin K.n)) (i : Fin K.n),
      0 ≤ simpBarycenter K.n s i := by
    intro s i
    unfold simpBarycenter
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hBaryPos : ∀ {s : Finset (Fin K.n)} {i : Fin K.n},
      i ∈ s → 0 < simpBarycenter K.n s i := by
    intro s i hi
    unfold simpBarycenter
    simp only [hi, ↓reduceIte]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩))
  have hBarySum : ∀ {s : Finset (Fin K.n)},
      s.Nonempty → ∑ i : Fin K.n, simpBarycenter K.n s i = 1 := by
    intro s hs
    unfold simpBarycenter
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
    exact mul_one_div_cancel hne

  have hVertBaryApply : ∀ (j : Fin N_S) (i : Fin K.n),
      sliceVertBary K tris_D j i =
        (1 / 2 : ℝ) * (simpBarycenter K.n (pairOf j).1 i + simpBarycenter K.n (pairOf j).2 i) := by
    intro j i
    rfl
  have hVertBaryNonneg : ∀ (j : Fin N_S) (i : Fin K.n),
      0 ≤ sliceVertBary K tris_D j i := by
    intro j i
    rw [hVertBaryApply]
    linarith [hBaryNonneg (pairOf j).1 i, hBaryNonneg (pairOf j).2 i]
  have hVertBaryPos : ∀ (j : Fin N_S) (i : Fin K.n),
      (i ∈ (pairOf j).1 ∨ i ∈ (pairOf j).2) → 0 < sliceVertBary K tris_D j i := by
    intro j i hmem
    rw [hVertBaryApply]
    rcases hmem with h1 | h2
    · linarith [hBaryPos h1, hBaryNonneg (pairOf j).2 i]
    · linarith [hBaryNonneg (pairOf j).1 i, hBaryPos h2]
  have hVertBarySum : ∀ j : Fin N_S, ∑ i : Fin K.n, sliceVertBary K tris_D j i = 1 := by
    intro j
    simp only [hVertBaryApply, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hBarySum (hPairProps j).2.1, hBarySum (hPairProps j).2.2.2.2.1]
    norm_num
  have hVertBaryZeroOut : ∀ {j : Fin N_S} {S : Finset (Fin K.n)} {i : Fin K.n},
      (pairOf j).1 ⊆ S → (pairOf j).2 ⊆ S → i ∉ S → sliceVertBary K tris_D j i = 0 := by
    intro j S i h1 h2 hiS
    rw [hVertBaryApply]
    have hi1 : i ∉ (pairOf j).1 := fun h => hiS (h1 h)
    have hi2 : i ∉ (pairOf j).2 := fun h => hiS (h2 h)
    simp [simpBarycenter, hi1, hi2]

  have hIotaApply : ∀ (w : Fin N_S → ℝ) (i : Fin K.n),
      (sliceIota K tris_D w) i = ∑ j : Fin N_S, w j * sliceVertBary K tris_D j i := by
    intro w i
    simp only [sliceIota, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  have hIotaCarrierMem : ∀ {A : Finset (Fin N_S)} {S : Finset (Fin K.n)} {w : Fin N_S → ℝ},
      (∀ j ∈ A, (pairOf j).1 ⊆ S ∧ (pairOf j).2 ⊆ S) →
      w ∈ simplexCarrier N_S A →
      sliceIota K tris_D w ∈ simplexCarrier K.n S := by
    intro A S w hSub hw
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hIotaApply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) (hVertBaryNonneg j i)
    · simp only [hIotaApply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hVertBarySum, mul_one]
      exact hw.2.1
    · intro i hiS
      rw [hIotaApply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ A
      · rw [hVertBaryZeroOut (hSub j hj).1 (hSub j hj).2 hiS, mul_zero]
      · rw [hw.2.2 j hj, zero_mul]
  have hExistsPosWeight : ∀ {w : Fin N_S → ℝ},
      (∀ j : Fin N_S, 0 ≤ w j) → (∑ j : Fin N_S, w j = 1) → ∃ j : Fin N_S, 0 < w j := by
    intro w hw0 hsum
    by_contra! hle
    have hz : ∀ j : Fin N_S, w j = 0 := fun j => le_antisymm (hle j) (hw0 j)
    simp [hz] at hsum

  
  have hFlagProps : ∀ fl ∈ sliceFlagsFinset K,
      fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 ∧
      (∃ t_K ∈ K.tets, tetFinset t_K = fl.2.2.2) ∧
      (∀ s ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n))), s ⊆ fl.2.2.2) ∧
      (∀ x ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n))),
       ∀ y ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n))),
         x ⊆ y ∨ y ⊆ x) := by
    intro fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨hne0, h01, h12, h23, htet_mem⟩
    obtain ⟨t_K, ht_K, ht_eq⟩ := List.mem_map.mp htet_mem
    have hc0 : 1 ≤ fl.1.card := Finset.card_pos.mpr hne0
    have hc01 : fl.1.card < fl.2.1.card := Finset.card_lt_card h01
    have hc12 : fl.2.1.card < fl.2.2.1.card := Finset.card_lt_card h12
    have hc23 : fl.2.2.1.card < fl.2.2.2.card := Finset.card_lt_card h23
    have hc3_le : fl.2.2.2.card ≤ 4 := by
      rw [← ht_eq]
      dsimp only [tetFinset]
      have h_a := Finset.card_insert_le t_K.1 {t_K.2.1, t_K.2.2.1, t_K.2.2.2}
      have h_b := Finset.card_insert_le t_K.2.1 {t_K.2.2.1, t_K.2.2.2}
      have h_c := Finset.card_insert_le t_K.2.2.1 {t_K.2.2.2}
      have h_d : ({t_K.2.2.2} : Finset (Fin K.n)).card = 1 := Finset.card_singleton _
      omega
    have h02 : fl.1 ⊂ fl.2.2.1 := ssubset_trans h01 h12
    have h03 : fl.1 ⊂ fl.2.2.2 := ssubset_trans h02 h23
    have h13 : fl.2.1 ⊂ fl.2.2.2 := ssubset_trans h12 h23
    refine ⟨by omega, by omega, by omega, by omega, ⟨t_K, ht_K, ht_eq⟩, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact h03.1
      · exact h13.1
      · exact h23.1
      · exact Finset.Subset.rfl
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h01.1
      · exact Or.inl h02.1
      · exact Or.inl h03.1
      · exact Or.inr h01.1
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h12.1
      · exact Or.inl h13.1
      · exact Or.inr h02.1
      · exact Or.inr h12.1
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl h23.1
      · exact Or.inr h03.1
      · exact Or.inr h13.1
      · exact Or.inr h23.1
      · exact Or.inl Finset.Subset.rfl

  have hPairOptSome : ∀ {a b : Finset (Fin K.n)} {j : Fin N_S},
      slicePairOpt K tris_D a b = some j → pairOf j = (a, b) := by
    intro a b j hOpt
    unfold slicePairOpt at hOpt
    split_ifs at hOpt with h
    injection hOpt with hj
    subst hj
    exact hPairOfMk (a, b) h

  have hTriOptChain : ∀ {L : List (Finset (Fin K.n))}
      {p₁ p₂ p₃ : Finset (Fin K.n) × Finset (Fin K.n)}
      {f_S : Finset (Fin N_S)},
      f_S ∈ sliceTriOpt K tris_D p₁ p₂ p₃ →
      p₁.1 ∈ L → p₁.2 ∈ L → p₂.1 ∈ L → p₂.2 ∈ L → p₃.1 ∈ L → p₃.2 ∈ L →
      (p₁.1 ⊆ p₂.1 ∧ p₁.2 ⊆ p₂.2) →
      (p₂.1 ⊆ p₃.1 ∧ p₂.2 ⊆ p₃.2) →
      (∀ j ∈ f_S, (pairOf j).1 ∈ L ∧ (pairOf j).2 ∈ L) ∧
      (∀ j₁ ∈ f_S, ∀ j₂ ∈ f_S,
        ((pairOf j₁).1 ⊆ (pairOf j₂).1 ∧ (pairOf j₁).2 ⊆ (pairOf j₂).2) ∨
        ((pairOf j₂).1 ⊆ (pairOf j₁).1 ∧ (pairOf j₂).2 ⊆ (pairOf j₁).2)) := by
    intro L p₁ p₂ p₃ f_S hf_opt h1a h1b h2a h2b h3a h3b hle12 hle23
    unfold sliceTriOpt at hf_opt
    cases ho1 : slicePairOpt K tris_D p₁.1 p₁.2 <;>
      cases ho2 : slicePairOpt K tris_D p₂.1 p₂.2 <;>
      cases ho3 : slicePairOpt K tris_D p₃.1 p₃.2 <;>
      simp only [ho1, ho2, ho3, List.not_mem_nil] at hf_opt
    rename_i j₁ j₂ j₃
    rw [List.mem_singleton] at hf_opt
    subst hf_opt
    have hp1 : pairOf j₁ = p₁ := hPairOptSome ho1
    have hp2 : pairOf j₂ = p₂ := hPairOptSome ho2
    have hp3 : pairOf j₃ = p₃ := hPairOptSome ho3
    have hle13 : p₁.1 ⊆ p₃.1 ∧ p₁.2 ⊆ p₃.2 := ⟨hle12.1.trans hle23.1, hle12.2.trans hle23.2⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rw [hp1]; exact ⟨h1a, h1b⟩
      · rw [hp2]; exact ⟨h2a, h2b⟩
      · rw [hp3]; exact ⟨h3a, h3b⟩
    · intro ja hja jb hjb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hja hjb
      rcases hja with rfl | rfl | rfl <;> rcases hjb with rfl | rfl | rfl
      · rw [hp1]; exact Or.inl ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      · rw [hp1, hp2]; exact Or.inl hle12
      · rw [hp1, hp3]; exact Or.inl hle13
      · rw [hp2, hp1]; exact Or.inr hle12
      · rw [hp2]; exact Or.inl ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      · rw [hp2, hp3]; exact Or.inl hle23
      · rw [hp3, hp1]; exact Or.inr hle13
      · rw [hp3, hp2]; exact Or.inr hle23
      · rw [hp3]; exact Or.inl ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

  have hSliceTriData : ∀ f_S ∈ tris_S,
      ∃ fl ∈ sliceFlagsFinset K,
        (∀ j ∈ f_S,
          (pairOf j).1 ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n))) ∧
          (pairOf j).2 ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n)))) ∧
        (∀ j₁ ∈ f_S, ∀ j₂ ∈ f_S,
          ((pairOf j₁).1 ⊆ (pairOf j₂).1 ∧ (pairOf j₁).2 ⊆ (pairOf j₂).2) ∨
          ((pairOf j₂).1 ⊆ (pairOf j₁).1 ∧ (pairOf j₂).2 ⊆ (pairOf j₁).2)) := by
    intro f_S hf_S
    obtain ⟨fl, hfl_list, hf_fl⟩ := List.mem_flatMap.mp hf_S
    have hfl : fl ∈ sliceFlagsFinset K := Finset.mem_toList.mp hfl_list
    refine ⟨fl, hfl, ?_⟩
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, h01, h12, h23, _⟩
    have h02 : fl.1 ⊂ fl.2.2.1 := ssubset_trans h01 h12
    have h03 : fl.1 ⊂ fl.2.2.2 := ssubset_trans h02 h23
    have h13 : fl.2.1 ⊂ fl.2.2.2 := ssubset_trans h12 h23
    let L : List (Finset (Fin K.n)) := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
    have hL_pw : List.Pairwise (· ⊂ ·) L := by
      simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, fun _ h => False.elim h⟩
    dsimp only at hf_fl
    generalize hA_eq :
      [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∈ sdIntVerts K.n tris_D)) = A at hf_fl
    generalize hB_eq :
      [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∉ sdIntVerts K.n tris_D)) = B at hf_fl
    have hA_pw : List.Pairwise (· ⊂ ·) A := hA_eq ▸ hL_pw.filter _
    have hB_pw : List.Pairwise (· ⊂ ·) B := hB_eq ▸ hL_pw.filter _
    have hA_mem : ∀ s ∈ A, s ∈ L := fun s hs => List.mem_of_mem_filter (hA_eq ▸ hs)
    have hB_mem : ∀ s ∈ B, s ∈ L := fun s hs => List.mem_of_mem_filter (hB_eq ▸ hs)
    rcases A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, A_tl⟩⟩⟩⟩ <;>
      rcases B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, B_tl⟩⟩⟩⟩ <;>
      dsimp only at hf_fl <;>
      try cases hf_fl
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hB_pw
      exact hTriOptChain hf_fl
        (hA_mem a₀ (by simp)) (hB_mem b₀ (by simp))
        (hA_mem a₀ (by simp)) (hB_mem b₁ (by simp))
        (hA_mem a₀ (by simp)) (hB_mem b₂ (by simp))
        ⟨Finset.Subset.rfl, hB_pw.1.1.1⟩ ⟨Finset.Subset.rfl, hB_pw.2.1.1⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hA_pw hB_pw
      rcases List.mem_append.mp hf_fl with hf1 | hf2
      · exact hTriOptChain hf1
          (hA_mem a₀ (by simp)) (hB_mem b₀ (by simp))
          (hA_mem a₀ (by simp)) (hB_mem b₁ (by simp))
          (hA_mem a₁ (by simp)) (hB_mem b₁ (by simp))
          ⟨Finset.Subset.rfl, hB_pw.1.1⟩ ⟨hA_pw.1.1, Finset.Subset.rfl⟩
      · exact hTriOptChain hf2
          (hA_mem a₀ (by simp)) (hB_mem b₀ (by simp))
          (hA_mem a₁ (by simp)) (hB_mem b₀ (by simp))
          (hA_mem a₁ (by simp)) (hB_mem b₁ (by simp))
          ⟨hA_pw.1.1, Finset.Subset.rfl⟩ ⟨Finset.Subset.rfl, hB_pw.1.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hA_pw
      exact hTriOptChain hf_fl
        (hA_mem a₀ (by simp)) (hB_mem b₀ (by simp))
        (hA_mem a₁ (by simp)) (hB_mem b₀ (by simp))
        (hA_mem a₂ (by simp)) (hB_mem b₀ (by simp))
        ⟨hA_pw.1.1.1, Finset.Subset.rfl⟩ ⟨hA_pw.2.1.1, Finset.Subset.rfl⟩

  have hSimp : ∀ f_S ∈ tris_S, ∃ t_K ∈ K.tets,
      (sliceIota K tris_D) '' (simplexCarrier N_S f_S) ⊆
        simplexCarrier K.n (tetFinset t_K) := by
    intro f_S hf_S
    obtain ⟨fl, hfl, hMemL, _⟩ := hSliceTriData f_S hf_S
    obtain ⟨_, _, _, _, ⟨t_K, ht_K, ht_eq⟩, hSub3, _⟩ := hFlagProps fl hfl
    refine ⟨t_K, ht_K, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    rw [ht_eq]
    refine hIotaCarrierMem (fun j hj => ?_) hw
    exact ⟨hSub3 _ (hMemL j hj).1, hSub3 _ (hMemL j hj).2⟩

  have hMaps : Set.MapsTo (sliceIota K tris_D) (surf2Carrier N_S tris_S) K.carrier := by
    rintro w ⟨f_S, hf_S, hw_f⟩
    obtain ⟨t_K, ht_K, hSub⟩ := hSimp f_S hf_S
    exact ⟨t_K, ht_K, hSub (Set.mem_image_of_mem _ hw_f)⟩

  
  let Φ_sd : (Fin N_S → ℝ) → Finset (Fin K.n) → ℝ := fun w σ =>
    (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = σ), w j) +
    (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = σ), w j)

  have hIotaEqPhi : ∀ (w : Fin N_S → ℝ) (i : Fin K.n),
      (sliceIota K tris_D w) i =
        ∑ σ : Finset (Fin K.n), Φ_sd w σ * simpBarycenter K.n σ i := by
    intro w i
    rw [hIotaApply]
    have hSplit : ∀ j : Fin N_S,
        w j * sliceVertBary K tris_D j i =
          w j * ((1 / 2 : ℝ) * simpBarycenter K.n (pairOf j).1 i) +
          w j * ((1 / 2 : ℝ) * simpBarycenter K.n (pairOf j).2 i) := by
      intro j
      rw [hVertBaryApply]
      ring
    simp only [hSplit, Finset.sum_add_distrib]
    rw [← Finset.sum_fiberwise Finset.univ (fun j : Fin N_S => (pairOf j).1),
        ← Finset.sum_fiberwise Finset.univ (fun j : Fin N_S => (pairOf j).2)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hF1 : (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = σ),
          w j * ((1 / 2 : ℝ) * simpBarycenter K.n (pairOf j).1 i)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = σ), w j) *
          ((1 / 2 : ℝ) * simpBarycenter K.n σ i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    have hF2 : (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = σ),
          w j * ((1 / 2 : ℝ) * simpBarycenter K.n (pairOf j).2 i)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = σ), w j) *
          ((1 / 2 : ℝ) * simpBarycenter K.n σ i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hF1, hF2]
    dsimp only [Φ_sd]
    ring

  have hPhiInI0 : ∀ (w : Fin N_S → ℝ) {a : Finset (Fin K.n)}, a ∈ I₀ →
      ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = a), w j = 2 * Φ_sd w a := by
    intro w a ha
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = a), w j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exfalso
      exact (hPairProps j).2.2.2.2.2.1 ((Finset.mem_filter.mp hj).2 ▸ ha)
    dsimp only [Φ_sd]
    rw [hz]
    ring

  have hPhiOutI0 : ∀ (w : Fin N_S → ℝ) {b : Finset (Fin K.n)}, b ∉ I₀ →
      ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = b), w j = 2 * Φ_sd w b := by
    intro w b hb
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = b), w j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exfalso
      exact hb ((Finset.mem_filter.mp hj).2 ▸ (hPairProps j).1)
    dsimp only [Φ_sd]
    rw [hz]
    ring

  have hPhiProps : ∀ {f_S : Finset (Fin N_S)} {w : Fin N_S → ℝ},
      f_S ∈ tris_S → w ∈ simplexCarrier N_S f_S →
      (∀ σ : Finset (Fin K.n), 0 ≤ Φ_sd w σ) ∧
      Φ_sd w ∅ = 0 ∧
      (∀ s t : Finset (Fin K.n), 0 < Φ_sd w s → 0 < Φ_sd w t → s ⊆ t ∨ t ⊆ s) := by
    intro f_S w hf_S hw
    obtain ⟨fl, hfl, hMemL, _⟩ := hSliceTriData f_S hf_S
    have hCmpL := (hFlagProps fl hfl).2.2.2.2.2.2
    have hNonneg : ∀ σ : Finset (Fin K.n), 0 ≤ Φ_sd w σ := by
      intro σ
      dsimp only [Φ_sd]
      have h1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = σ), w j :=
        Finset.sum_nonneg fun j _ => hw.1 j
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = σ), w j :=
        Finset.sum_nonneg fun j _ => hw.1 j
      linarith
    have hPosWitness : ∀ {σ : Finset (Fin K.n)}, 0 < Φ_sd w σ →
        σ.Nonempty ∧ σ ∈ ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2] : List (Finset (Fin K.n))) := by
      intro σ hpos
      have hex : ∃ j : Fin N_S, 0 < w j ∧ ((pairOf j).1 = σ ∨ (pairOf j).2 = σ) := by
        by_contra! hle
        have hz1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = σ), w j = 0 := by
          refine Finset.sum_eq_zero fun j hj => le_antisymm ?_ (hw.1 j)
          by_contra hgt
          exact (hle j (not_le.mp hgt)).1 (Finset.mem_filter.mp hj).2
        have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = σ), w j = 0 := by
          refine Finset.sum_eq_zero fun j hj => le_antisymm ?_ (hw.1 j)
          by_contra hgt
          exact (hle j (not_le.mp hgt)).2 (Finset.mem_filter.mp hj).2
        dsimp only [Φ_sd] at hpos
        rw [hz1, hz2] at hpos
        linarith
      obtain ⟨j, hwj_pos, hEq⟩ := hex
      have hj_f : j ∈ f_S := by
        by_contra hj_not
        have hwj0 := hw.2.2 j hj_not
        linarith
      rcases hEq with rfl | rfl
      · exact ⟨(hPairProps j).2.1, (hMemL j hj_f).1⟩
      · exact ⟨(hPairProps j).2.2.2.2.1, (hMemL j hj_f).2⟩
    refine ⟨hNonneg, ?_, ?_⟩
    · refine le_antisymm ?_ (hNonneg ∅)
      by_contra hlt
      obtain ⟨hne, _⟩ := hPosWitness (not_le.mp hlt)
      exact Finset.not_nonempty_empty hne
    · intro s t hs ht
      exact hCmpL s (hPosWitness hs).2 t (hPosWitness ht).2

  
  have hInj : Set.InjOn (sliceIota K tris_D) (surf2Carrier N_S tris_S) := by
    have hChainContra : ∀ (lam₁ lam₂ : Finset (Fin K.n) → ℝ) (s_star : Finset (Fin K.n)),
        (∀ s, 0 ≤ lam₁ s) →
        (∀ s, 0 ≤ lam₂ s) →
        lam₁ ∅ = 0 →
        (∀ s t, 0 < lam₁ s → 0 < lam₁ t → s ⊆ t ∨ t ⊆ s) →
        (∀ s t, 0 < lam₂ s → 0 < lam₂ t → s ⊆ t ∨ t ⊆ s) →
        (∀ i : Fin K.n,
          ∑ s : Finset (Fin K.n), lam₁ s * simpBarycenter K.n s i =
          ∑ s : Finset (Fin K.n), lam₂ s * simpBarycenter K.n s i) →
        lam₂ s_star < lam₁ s_star →
        (∀ t : Finset (Fin K.n), s_star.card < t.card → lam₁ t = lam₂ t) →
        False := by
      intro lam₁ lam₂ s_star h0_1 h0_2 hemp_1 hCh_1 hCh_2 hSumEq hlt_star hMaxCard
      have hpos_star : 0 < lam₁ s_star := lt_of_le_of_lt (h0_2 s_star) hlt_star
      have hne_star : s_star.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        linarith
      let k : ℕ := s_star.card
      let S_le : Finset (Finset (Fin K.n)) := Finset.univ.filter (fun s => s.card ≤ k)
      let S_gt : Finset (Finset (Fin K.n)) := Finset.univ.filter (fun s => ¬ (s.card ≤ k))
      have hEqLe : ∀ i : Fin K.n,
          ∑ s ∈ S_le, lam₁ s * simpBarycenter K.n s i =
          ∑ s ∈ S_le, lam₂ s * simpBarycenter K.n s i := by
        intro i
        have hsp1 := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Finset (Fin K.n))) (fun s => s.card ≤ k)
          (fun s => lam₁ s * simpBarycenter K.n s i)
        have hsp2 := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Finset (Fin K.n))) (fun s => s.card ≤ k)
          (fun s => lam₂ s * simpBarycenter K.n s i)
        have hgt_eq : ∑ s ∈ S_gt, lam₁ s * simpBarycenter K.n s i =
            ∑ s ∈ S_gt, lam₂ s * simpBarycenter K.n s i := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hgt : k < t.card := not_le.mp (Finset.mem_filter.mp ht).2
          rw [hMaxCard t hgt]
        dsimp only [S_le, S_gt]
        linarith [hSumEq i]
      have hSub1 : ∀ s ∈ S_le, 0 < lam₁ s → s ⊆ s_star := by
        intro s hs hpos_s
        rcases hCh_1 s s_star hpos_s hpos_star with hsub | hsup
        · exact hsub
        · have heq := Finset.eq_of_subset_of_card_le hsup (Finset.mem_filter.mp hs).2
          rw [heq]
      have hZeroOut : ∀ v : Fin K.n, v ∉ s_star →
          ∑ s ∈ S_le, lam₂ s * simpBarycenter K.n s v = 0 := by
        intro v hv
        rw [← hEqLe v]
        refine Finset.sum_eq_zero fun s hs => ?_
        rcases lt_or_eq_of_le (h0_1 s) with hpos_s | hz_s
        · have hv_not : v ∉ s := fun hvs => hv (hSub1 s hs hpos_s hvs)
          simp [simpBarycenter, hv_not]
        · rw [← hz_s, zero_mul]
      have hSub2 : ∀ t ∈ S_le, 0 < lam₂ t → t ⊆ s_star := by
        intro t ht hpos_t
        by_contra hnsub
        obtain ⟨v, hvt, hv_not⟩ := Finset.not_subset.mp hnsub
        have hterm_pos : 0 < lam₂ t * simpBarycenter K.n t v :=
          mul_pos hpos_t (hBaryPos hvt)
        have hle_sum : lam₂ t * simpBarycenter K.n t v ≤
            ∑ s ∈ S_le, lam₂ s * simpBarycenter K.n s v :=
          Finset.single_le_sum (fun s _ => mul_nonneg (h0_2 s) (hBaryNonneg s v)) ht
        rw [hZeroOut v hv_not] at hle_sum
        linarith
      let U₂ : Finset (Finset (Fin K.n)) :=
        @Finset.filter _ (fun t => t ⊂ s_star ∧ 0 < lam₂ t) (Classical.decPred _) S_le
      have hIsolate : ∃ v₂ ∈ s_star,
          ∀ t ∈ S_le, t ≠ s_star → lam₂ t * simpBarycenter K.n t v₂ = 0 := by
        by_cases hU₂ : U₂.Nonempty
        · obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := Finset.exists_max_image U₂ Finset.card hU₂
          rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₂_mem with ⟨_, hu₂_ssub, hu₂_pos⟩
          obtain ⟨v₂, hv₂_in, hv₂_not⟩ := Finset.exists_of_ssubset hu₂_ssub
          refine ⟨v₂, hv₂_in, ?_⟩
          intro t ht hne_t
          rcases lt_or_eq_of_le (h0_2 t) with hpos_t | hz_t
          · have ht_ssub : t ⊂ s_star := ssubset_of_subset_of_ne (hSub2 t ht hpos_t) hne_t
            have ht_U₂ : t ∈ U₂ :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨ht, ht_ssub, hpos_t⟩
            have ht_card : t.card ≤ u₂.card := hu₂_max t ht_U₂
            have ht_sub_u₂ : t ⊆ u₂ := by
              rcases hCh_2 t u₂ hpos_t hu₂_pos with hsub | hsup
              · exact hsub
              · rw [Finset.eq_of_subset_of_card_le hsup ht_card]
            have hv₂_not_t : v₂ ∉ t := fun hv => hv₂_not (ht_sub_u₂ hv)
            simp [simpBarycenter, hv₂_not_t]
          · rw [← hz_t, zero_mul]
        · obtain ⟨v₂, hv₂_in⟩ := hne_star
          refine ⟨v₂, hv₂_in, ?_⟩
          intro t ht hne_t
          rcases lt_or_eq_of_le (h0_2 t) with hpos_t | hz_t
          · exfalso
            have ht_ssub : t ⊂ s_star := ssubset_of_subset_of_ne (hSub2 t ht hpos_t) hne_t
            exact hU₂ ⟨t, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨ht, ht_ssub, hpos_t⟩⟩
          · rw [← hz_t, zero_mul]
      obtain ⟨v₂, hv₂_in, hVanish⟩ := hIsolate
      have hs_star_mem : s_star ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hRhs : ∑ t ∈ S_le, lam₂ t * simpBarycenter K.n t v₂ =
          lam₂ s_star * simpBarycenter K.n s_star v₂ := by
        rw [← Finset.add_sum_erase S_le _ hs_star_mem]
        have herase : ∑ t ∈ S_le.erase s_star, lam₂ t * simpBarycenter K.n t v₂ = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rcases Finset.mem_erase.mp ht with ⟨hne_t, ht_in⟩
          exact hVanish t ht_in hne_t
        rw [herase, add_zero]
      have hLhs : lam₁ s_star * simpBarycenter K.n s_star v₂ ≤
          ∑ s ∈ S_le, lam₁ s * simpBarycenter K.n s v₂ :=
        Finset.single_le_sum (fun s _ => mul_nonneg (h0_1 s) (hBaryNonneg s v₂)) hs_star_mem
      have hMulLe : lam₁ s_star * simpBarycenter K.n s_star v₂ ≤
          lam₂ s_star * simpBarycenter K.n s_star v₂ := by
        linarith [hEqLe v₂]
      have hLe : lam₁ s_star ≤ lam₂ s_star :=
        le_of_mul_le_mul_right hMulLe (hBaryPos hv₂_in)
      linarith

    rintro w₁ ⟨f₁, hf₁, hw₁⟩ w₂ ⟨f₂, hf₂, hw₂⟩ hIotaEq
    obtain ⟨hPhi0_1, hPhiEmp_1, hPhiCh_1⟩ := hPhiProps hf₁ hw₁
    obtain ⟨hPhi0_2, hPhiEmp_2, hPhiCh_2⟩ := hPhiProps hf₂ hw₂
    have hPhiSumEq : ∀ i : Fin K.n,
        ∑ s : Finset (Fin K.n), Φ_sd w₁ s * simpBarycenter K.n s i =
        ∑ s : Finset (Fin K.n), Φ_sd w₂ s * simpBarycenter K.n s i := by
      intro i
      rw [← hIotaEqPhi w₁ i, ← hIotaEqPhi w₂ i, hIotaEq]
    have hPhiEq : Φ_sd w₁ = Φ_sd w₂ := by
      by_contra hne
      let D_s : Finset (Finset (Fin K.n)) :=
        @Finset.filter _ (fun s : Finset (Fin K.n) => Φ_sd w₁ s ≠ Φ_sd w₂ s)
          (Classical.decPred _) Finset.univ
      have hDs_ne : D_s.Nonempty := by
        obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
        exact ⟨s, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hs⟩⟩
      obtain ⟨s_star, hs_mem, hs_max⟩ :=
        Finset.exists_max_image D_s Finset.card hDs_ne
      have hs_ne : Φ_sd w₁ s_star ≠ Φ_sd w₂ s_star :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs_mem).2
      have hGtEq : ∀ t : Finset (Fin K.n), s_star.card < t.card → Φ_sd w₁ t = Φ_sd w₂ t := by
        intro t ht
        by_contra hne_t
        have hle := hs_max t ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hne_t⟩)
        omega
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · exact hChainContra (Φ_sd w₂) (Φ_sd w₁) s_star
          hPhi0_2 hPhi0_1 hPhiEmp_2 hPhiCh_2 hPhiCh_1
          (fun i => (hPhiSumEq i).symm) hlt (fun t ht => (hGtEq t ht).symm)
      · exact hChainContra (Φ_sd w₁) (Φ_sd w₂) s_star
          hPhi0_1 hPhi0_2 hPhiEmp_1 hPhiCh_1 hPhiCh_2
          hPhiSumEq hgt hGtEq

    by_contra hw_ne
    let D_j : Finset (Fin N_S) :=
      @Finset.filter _ (fun j : Fin N_S => w₁ j ≠ w₂ j) (Classical.decPred _) Finset.univ
    have hDj_ne : D_j.Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
      exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j_star, hj_mem, hj_min⟩ :=
      Finset.exists_min_image D_j (fun j => (pairOf j).1.card + (pairOf j).2.card) hDj_ne
    have hj_ne : w₁ j_star ≠ w₂ j_star :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj_mem).2
    have hMinCard : ∀ j : Fin N_S, w₁ j ≠ w₂ j →
        (pairOf j_star).1.card + (pairOf j_star).2.card ≤
          (pairOf j).1.card + (pairOf j).2.card :=
      fun j hj => hj_min j ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hj⟩)

    have hProdContra : ∀ (u₁ u₂ : Fin N_S → ℝ) (f_u₂ : Finset (Fin N_S)),
        f_u₂ ∈ tris_S →
        u₂ ∈ simplexCarrier N_S f_u₂ →
        (∀ j : Fin N_S, 0 ≤ u₁ j) →
        Φ_sd u₁ = Φ_sd u₂ →
        (∀ j : Fin N_S, u₁ j ≠ u₂ j →
          (pairOf j_star).1.card + (pairOf j_star).2.card ≤
            (pairOf j).1.card + (pairOf j).2.card) →
        u₂ j_star < u₁ j_star →
        False := by
      intro u₁ u₂ f_u₂ hf_u₂ hu₂ hu₁_0 hPhi_u hMin_u hlt_u
      obtain ⟨_, _, hCh_u₂⟩ := hPhiProps hf_u₂ hu₂
      obtain ⟨_, _, _, hProdCh_u₂⟩ := hSliceTriData f_u₂ hf_u₂
      let a_star : Finset (Fin K.n) := (pairOf j_star).1
      let b_star : Finset (Fin K.n) := (pairOf j_star).2
      have ha_star_I0 : a_star ∈ I₀ := (hPairProps j_star).1
      have hb_star_notI0 : b_star ∉ I₀ := (hPairProps j_star).2.2.2.2.2.1
      have hu₁_pos : 0 < u₁ j_star := lt_of_le_of_lt (hu₂.1 j_star) hlt_u
      let R_a : Finset (Fin N_S) := Finset.univ.filter (fun j => (pairOf j).1 = a_star)
      let C_b : Finset (Fin N_S) := Finset.univ.filter (fun j => (pairOf j).2 = b_star)
      have hj_in_R : j_star ∈ R_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hj_in_C : j_star ∈ C_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hRowSum : ∑ j ∈ R_a, u₁ j = ∑ j ∈ R_a, u₂ j := by
        dsimp only [R_a]
        rw [hPhiInI0 u₁ ha_star_I0, hPhiInI0 u₂ ha_star_I0, hPhi_u]
      have hColSum : ∑ j ∈ C_b, u₁ j = ∑ j ∈ C_b, u₂ j := by
        dsimp only [C_b]
        rw [hPhiOutI0 u₁ hb_star_notI0, hPhiOutI0 u₂ hb_star_notI0, hPhi_u]
      have hPhi_a_pos : 0 < Φ_sd u₂ a_star := by
        have hle : u₁ j_star ≤ ∑ j ∈ R_a, u₁ j :=
          Finset.single_le_sum (fun j _ => hu₁_0 j) hj_in_R
        have hsum_eq : ∑ j ∈ R_a, u₁ j = 2 * Φ_sd u₂ a_star := by
          rw [hRowSum]; exact hPhiInI0 u₂ ha_star_I0
        linarith
      have hPhi_b_pos : 0 < Φ_sd u₂ b_star := by
        have hle : u₁ j_star ≤ ∑ j ∈ C_b, u₁ j :=
          Finset.single_le_sum (fun j _ => hu₁_0 j) hj_in_C
        have hsum_eq : ∑ j ∈ C_b, u₁ j = 2 * Φ_sd u₂ b_star := by
          rw [hColSum]; exact hPhiOutI0 u₂ hb_star_notI0
        linarith
      have hex_j₁ : ∃ j₁ ∈ R_a.erase j_star, u₁ j₁ < u₂ j₁ := by
        by_contra! hle
        have hsum_le : ∑ j ∈ R_a.erase j_star, u₂ j ≤ ∑ j ∈ R_a.erase j_star, u₁ j :=
          Finset.sum_le_sum hle
        have h1 := Finset.add_sum_erase R_a u₁ hj_in_R
        have h2 := Finset.add_sum_erase R_a u₂ hj_in_R
        linarith
      obtain ⟨j₁, hj₁_er, hj₁_lt⟩ := hex_j₁
      rcases Finset.mem_erase.mp hj₁_er with ⟨hj₁_ne, hj₁_R⟩
      have hj₁_fst : (pairOf j₁).1 = a_star := (Finset.mem_filter.mp hj₁_R).2
      let b₁ : Finset (Fin K.n) := (pairOf j₁).2
      have hb₁_ne : b₁ ≠ b_star := by
        intro hEq
        exact hj₁_ne (hPairInj (Prod.ext hj₁_fst hEq))
      have hb₁_card : b_star.card ≤ b₁.card := by
        have hmin := hMin_u j₁ (ne_of_lt hj₁_lt)
        change a_star.card + b_star.card ≤ (pairOf j₁).1.card + b₁.card at hmin
        rw [hj₁_fst] at hmin
        omega
      have hu₂_j₁_pos : 0 < u₂ j₁ := lt_of_le_of_lt (hu₁_0 j₁) hj₁_lt
      have hj₁_in_f : j₁ ∈ f_u₂ := by
        by_contra hnot
        have hz := hu₂.2.2 j₁ hnot
        linarith
      have hPhi_b₁_pos : 0 < Φ_sd u₂ b₁ := by
        dsimp only [Φ_sd]
        have h1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).1 = b₁), u₂ j :=
          Finset.sum_nonneg fun j _ => hu₂.1 j
        have h2 : u₂ j₁ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N_S => (pairOf j).2 = b₁), u₂ j :=
          Finset.single_le_sum (fun j _ => hu₂.1 j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        linarith
      have hb₁_nsub : ¬ (b₁ ⊆ b_star) := by
        intro hsub
        exact hb₁_ne (Finset.eq_of_subset_of_card_le hsub hb₁_card)

      have hex_j₂ : ∃ j₂ ∈ C_b.erase j_star, u₁ j₂ < u₂ j₂ := by
        by_contra! hle
        have hsum_le : ∑ j ∈ C_b.erase j_star, u₂ j ≤ ∑ j ∈ C_b.erase j_star, u₁ j :=
          Finset.sum_le_sum hle
        have h1 := Finset.add_sum_erase C_b u₁ hj_in_C
        have h2 := Finset.add_sum_erase C_b u₂ hj_in_C
        linarith
      obtain ⟨j₂, hj₂_er, hj₂_lt⟩ := hex_j₂
      rcases Finset.mem_erase.mp hj₂_er with ⟨hj₂_ne, hj₂_C⟩
      have hj₂_snd : (pairOf j₂).2 = b_star := (Finset.mem_filter.mp hj₂_C).2
      let a₂ : Finset (Fin K.n) := (pairOf j₂).1
      have ha₂_ne : a₂ ≠ a_star := by
        intro hEq
        exact hj₂_ne (hPairInj (Prod.ext hEq hj₂_snd))
      have ha₂_card : a_star.card ≤ a₂.card := by
        have hmin := hMin_u j₂ (ne_of_lt hj₂_lt)
        change a_star.card + b_star.card ≤ a₂.card + (pairOf j₂).2.card at hmin
        rw [hj₂_snd] at hmin
        omega
      have hu₂_j₂_pos : 0 < u₂ j₂ := lt_of_le_of_lt (hu₁_0 j₂) hj₂_lt
      have hj₂_in_f : j₂ ∈ f_u₂ := by
        by_contra hnot
        have hz := hu₂.2.2 j₂ hnot
        linarith
      have ha₂_nsub : ¬ (a₂ ⊆ a_star) := by
        intro hsub
        exact ha₂_ne (Finset.eq_of_subset_of_card_le hsub ha₂_card)

      rcases hProdCh_u₂ j₁ hj₁_in_f j₂ hj₂_in_f with ⟨_, hsub_b⟩ | ⟨hsub_a, _⟩
      · exact hb₁_nsub (hj₂_snd ▸ hsub_b)
      · exact ha₂_nsub (hj₁_fst ▸ hsub_a)

    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact False.elim (hProdContra w₂ w₁ f₁ hf₁ hw₁ hw₂.1 hPhiEq.symm
        (fun j hj => hMinCard j hj.symm) hlt)
    · exact False.elim (hProdContra w₁ w₂ f₂ hf₂ hw₂ hw₁.1 hPhiEq hMinCard hgt)

  
  have hBdryFwd : ∀ w ∈ surf2Carrier N_S tris_S,
      sliceIota K tris_D w ∈ K.bdryCarrier → w ∈ surf2BdryCarrier N_S tris_S := by
    rintro w ⟨f_S, hf_S, hw_f⟩ ⟨f_b, hf_b_bdry, hw_fb⟩
    obtain ⟨fl, hfl, hMemL, _⟩ := hSliceTriData f_S hf_S
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _⟩ := hFlagProps fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, h01, h12, h23, _⟩
    have hfb_card : f_b.card = 3 := hf_b_bdry.1
    have hPosSub : ∀ j : Fin N_S, 0 < w j →
        j ∈ f_S ∧ (pairOf j).1 ⊆ f_b ∧ (pairOf j).2 ⊆ f_b := by
      intro j hwj
      have hj_f : j ∈ f_S := by
        by_contra hnot
        have hz := hw_f.2.2 j hnot
        linarith
      have hSubPair : ∀ v : Fin K.n, (v ∈ (pairOf j).1 ∨ v ∈ (pairOf j).2) → v ∈ f_b := by
        intro v hv
        have hpos_v : 0 < w j * sliceVertBary K tris_D j v :=
          mul_pos hwj (hVertBaryPos j v hv)
        have hle_v : w j * sliceVertBary K tris_D j v ≤ (sliceIota K tris_D w) v := by
          rw [hIotaApply]
          exact Finset.single_le_sum
            (fun j' _ => mul_nonneg (hw_f.1 j') (hVertBaryNonneg j' v))
            (Finset.mem_univ j)
        by_contra hv_not
        have hz := hw_fb.2.2 v hv_not
        linarith
      exact ⟨hj_f, fun v hv => hSubPair v (Or.inl hv), fun v hv => hSubPair v (Or.inr hv)⟩

    obtain ⟨j₀, hw_j₀⟩ := hExistsPosWeight hw_f.1 hw_f.2.1
    obtain ⟨hj₀_f, hj₀_sub1, hj₀_sub2⟩ := hPosSub j₀ hw_j₀
    have hfb_in_D : f_b ∈ tris_D :=
      hSpec.1 f_b hf_b_bdry ⟨(pairOf j₀).1, (hPairProps j₀).1, hj₀_sub1⟩
    have hfb_in_I0 : f_b ∈ I₀ := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f_b, hfb_in_D, Finset.Subset.rfl⟩
        exact Finset.card_pos.mp (by omega)
      · intro hbdry
        obtain ⟨_, e, he_bdry, hsub_e⟩ := (Finset.mem_filter.mp hbdry).2
        have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
        have hle := Finset.card_le_card hsub_e
        omega

    have hPosShape : ∀ j : Fin N_S, 0 < w j →
        (pairOf j).2 ∈ sdBdryVerts K.n tris_D ∧
        (pairOf j).2 ⊂ (pairOf j).1 ∧
        ((pairOf j).2 = fl.1 ∨ (pairOf j).2 = fl.2.1) ∧
        ((pairOf j).1 = fl.2.1 ∨ (pairOf j).1 = fl.2.2.1) := by
      intro j hwj
      obtain ⟨hj_f, hj_sub1, hj_sub2⟩ := hPosSub j hwj
      obtain ⟨ha_I0, ha_ne, ha_not_bdry, _, hb_ne, hb_not_I0, hcmp⟩ := hPairProps j
      have hb_disk : (pairOf j).2 ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, f_b, hfb_in_D, hj_sub2⟩
      have hb_bdry : (pairOf j).2 ∈ sdBdryVerts K.n tris_D := by
        by_contra hb_not_bdry
        exact hb_not_I0 (Finset.mem_sdiff.mpr ⟨hb_disk, hb_not_bdry⟩)
      have hb_ssub_a : (pairOf j).2 ⊂ (pairOf j).1 := by
        rcases hcmp with hab | hba
        · exfalso
          obtain ⟨_, e, he_bdry, hsub_e⟩ := (Finset.mem_filter.mp hb_bdry).2
          exact ha_not_bdry (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ha_ne, e, he_bdry, hab.1.trans hsub_e⟩)
        · exact hba
      have hcard_b_ge : 1 ≤ (pairOf j).2.card := Finset.card_pos.mpr hb_ne
      have hcard_lt : (pairOf j).2.card < (pairOf j).1.card := Finset.card_lt_card hb_ssub_a
      have hcard_a_le : (pairOf j).1.card ≤ 3 :=
        hfb_card ▸ Finset.card_le_card hj_sub1
      obtain ⟨hMem1, hMem2⟩ := hMemL j hj_f
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem1 hMem2
      have hb_cases : (pairOf j).2 = fl.1 ∨ (pairOf j).2 = fl.2.1 := by
        rcases hMem2 with hEq | hEq | hEq | hEq
        · exact Or.inl hEq
        · exact Or.inr hEq
        · exfalso; rw [hEq] at hcard_lt; omega
        · exfalso; rw [hEq] at hcard_lt; omega
      have ha_cases : (pairOf j).1 = fl.2.1 ∨ (pairOf j).1 = fl.2.2.1 := by
        rcases hMem1 with hEq | hEq | hEq | hEq
        · exfalso; rw [hEq] at hcard_lt; omega
        · exact Or.inl hEq
        · exact Or.inr hEq
        · exfalso; rw [hEq] at hcard_a_le; omega
      exact ⟨hb_bdry, hb_ssub_a, hb_cases, ha_cases⟩

    have hFinishEdge : ∀ e_S : Finset (Fin N_S),
        e_S ∈ surf2BdryEdges N_S tris_S →
        (∀ j : Fin N_S, 0 < w j → j ∈ e_S) →
        w ∈ surf2BdryCarrier N_S tris_S := by
      intro e_S he_S hAll
      refine ⟨e_S, he_S, hw_f.1, hw_f.2.1, ?_⟩
      intro j hj_not
      refine le_antisymm ?_ (hw_f.1 j)
      by_contra hlt
      exact hj_not (hAll j (not_le.mp hlt))

    by_cases hσ₁_bdry : fl.2.1 ∈ sdBdryVerts K.n tris_D
    · 
      have hFstEq : ∀ j : Fin N_S, 0 < w j → (pairOf j).1 = fl.2.2.1 := by
        intro j hwj
        rcases (hPosShape j hwj).2.2.2 with hEq1 | hEq2
        · exfalso
          exact (hPairProps j).2.2.1 (hEq1 ▸ hσ₁_bdry)
        · exact hEq2
      have hσ₂_eq_fb : fl.2.2.1 = f_b := by
        have hsub : fl.2.2.1 ⊆ f_b := hFstEq j₀ hw_j₀ ▸ hj₀_sub1
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hσ₂_I0 : fl.2.2.1 ∈ I₀ := hσ₂_eq_fb ▸ hfb_in_I0
      obtain ⟨_, _, _, _, ⟨t_K, ht_K, ht_eq⟩, hSub3, _⟩ := hFlagProps fl hfl
      have hσ₀_bdry : fl.1 ∈ sdBdryVerts K.n tris_D := by
        obtain ⟨_, e, he_bdry, hsub_e⟩ := (Finset.mem_filter.mp hσ₁_bdry).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), e, he_bdry, h01.1.trans hsub_e⟩
      have hσ₀_comb : fl.1 ∈ combSimplices K :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t_K, ht_K,
            ht_eq ▸ hSub3 fl.1 (by simp)⟩
      have hσ₁_comb : fl.2.1 ∈ combSimplices K :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t_K, ht_K,
            ht_eq ▸ hSub3 fl.2.1 (by simp)⟩
      have hσ₀_not_I0 : fl.1 ∉ I₀ := fun h => (Finset.mem_sdiff.mp h).2 hσ₀_bdry
      have hσ₁_not_I0 : fl.2.1 ∉ I₀ := fun h => (Finset.mem_sdiff.mp h).2 hσ₁_bdry
      have hm1 : (fl.2.2.1, fl.1) ∈ sdMidpointFinset K tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hσ₂_I0, Finset.mem_sdiff.mpr ⟨hσ₀_comb, hσ₀_not_I0⟩⟩,
          Or.inr (ssubset_trans h01 h12)⟩
      have hm2 : (fl.2.2.1, fl.2.1) ∈ sdMidpointFinset K tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hσ₂_I0, Finset.mem_sdiff.mpr ⟨hσ₁_comb, hσ₁_not_I0⟩⟩,
          Or.inr h12⟩
      let e_S : Finset (Fin N_S) :=
        {sliceEquiv K tris_D ⟨(fl.2.2.1, fl.1), hm1⟩,
         sliceEquiv K tris_D ⟨(fl.2.2.1, fl.2.1), hm2⟩}
      have he_S : e_S ∈ surf2BdryEdges N_S tris_S :=
        (hSpec.2 e_S).mpr ⟨fl.1, fl.2.1, fl.2.2.1, hσ₂_eq_fb ▸ hfb_in_D,
          hσ₀_bdry, hc0, hc1, h01, h12, Or.inl ⟨hm1, hm2, hσ₁_bdry, rfl⟩⟩
      refine hFinishEdge e_S he_S fun j hwj => ?_
      have hfst := hFstEq j hwj
      rcases (hPosShape j hwj).2.2.1 with hsnd0 | hsnd1
      · have hp : pairOf j = (fl.2.2.1, fl.1) := Prod.ext hfst hsnd0
        have hj_eq : j = sliceEquiv K tris_D ⟨(fl.2.2.1, fl.1), hm1⟩ := by
          rw [← hMkPairOf j (hPairMem j)]; congr 1; exact Subtype.ext hp
        simp [e_S, hj_eq]
      · have hp : pairOf j = (fl.2.2.1, fl.2.1) := Prod.ext hfst hsnd1
        have hj_eq : j = sliceEquiv K tris_D ⟨(fl.2.2.1, fl.2.1), hm2⟩ := by
          rw [← hMkPairOf j (hPairMem j)]; congr 1; exact Subtype.ext hp
        simp [e_S, hj_eq]
    · 
      have hSndEq : ∀ j : Fin N_S, 0 < w j → (pairOf j).2 = fl.1 := by
        intro j hwj
        obtain ⟨hb_bdry, _, hb_cases, _⟩ := hPosShape j hwj
        rcases hb_cases with hEq0 | hEq1
        · exact hEq0
        · exfalso; exact hσ₁_bdry (hEq1 ▸ hb_bdry)
      have hσ₀_eq_j0 : (pairOf j₀).2 = fl.1 := hSndEq j₀ hw_j₀
      have hσ₀_bdry : fl.1 ∈ sdBdryVerts K.n tris_D :=
        hσ₀_eq_j0 ▸ (hPosShape j₀ hw_j₀).1
      have hσ₀_comb : fl.1 ∈ combSimplices K :=
        hσ₀_eq_j0 ▸ (hPairProps j₀).2.2.2.1
      have hσ₀_not_I0 : fl.1 ∉ I₀ :=
        hσ₀_eq_j0 ▸ (hPairProps j₀).2.2.2.2.2.1
      have hσ₀_ssub_fb : fl.1 ⊂ f_b := by
        rw [← hσ₀_eq_j0]
        exact ssubset_of_ssubset_of_subset (hPosShape j₀ hw_j₀).2.1 hj₀_sub1
      have hm2 : (f_b, fl.1) ∈ sdMidpointFinset K tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hfb_in_I0, Finset.mem_sdiff.mpr ⟨hσ₀_comb, hσ₀_not_I0⟩⟩,
          Or.inr hσ₀_ssub_fb⟩
      by_cases hσ₂_eq : fl.2.2.1 = f_b
      · have hσ₁_ssub_fb : fl.2.1 ⊂ f_b := hσ₂_eq ▸ h12
        have hσ₁_disk : fl.2.1 ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), f_b, hfb_in_D, hσ₁_ssub_fb.1⟩
        have hσ₁_I0 : fl.2.1 ∈ I₀ := Finset.mem_sdiff.mpr ⟨hσ₁_disk, hσ₁_bdry⟩
        have hm1 : (fl.2.1, fl.1) ∈ sdMidpointFinset K tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hσ₁_I0, Finset.mem_sdiff.mpr ⟨hσ₀_comb, hσ₀_not_I0⟩⟩,
            Or.inr h01⟩
        let e_S : Finset (Fin N_S) :=
          {sliceEquiv K tris_D ⟨(fl.2.1, fl.1), hm1⟩,
           sliceEquiv K tris_D ⟨(f_b, fl.1), hm2⟩}
        have he_S : e_S ∈ surf2BdryEdges N_S tris_S :=
          (hSpec.2 e_S).mpr ⟨fl.1, fl.2.1, f_b, hfb_in_D,
            hσ₀_bdry, hc0, hc1, h01, hσ₁_ssub_fb, Or.inr ⟨hm1, hm2, hσ₁_I0, rfl⟩⟩
        refine hFinishEdge e_S he_S fun j hwj => ?_
        have hsnd := hSndEq j hwj
        rcases (hPosShape j hwj).2.2.2 with hfst1 | hfst2
        · have hp : pairOf j = (fl.2.1, fl.1) := Prod.ext hfst1 hsnd
          have hj_eq : j = sliceEquiv K tris_D ⟨(fl.2.1, fl.1), hm1⟩ := by
            rw [← hMkPairOf j (hPairMem j)]; congr 1; exact Subtype.ext hp
          simp [e_S, hj_eq]
        · have hp : pairOf j = (f_b, fl.1) := Prod.ext (hfst2.trans hσ₂_eq) hsnd
          have hj_eq : j = sliceEquiv K tris_D ⟨(f_b, fl.1), hm2⟩ := by
            rw [← hMkPairOf j (hPairMem j)]; congr 1; exact Subtype.ext hp
          simp [e_S, hj_eq]
      · have hFstEq1 : ∀ j : Fin N_S, 0 < w j → (pairOf j).1 = fl.2.1 := by
          intro j hwj
          rcases (hPosShape j hwj).2.2.2 with hfst1 | hfst2
          · exact hfst1
          · exfalso
            have hsub : fl.2.2.1 ⊆ f_b := hfst2 ▸ (hPosSub j hwj).2.1
            exact hσ₂_eq (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hσ₁_eq_j0 : (pairOf j₀).1 = fl.2.1 := hFstEq1 j₀ hw_j₀
        have hσ₁_I0 : fl.2.1 ∈ I₀ := hσ₁_eq_j0 ▸ (hPairProps j₀).1
        have hσ₁_sub_fb : fl.2.1 ⊆ f_b := hσ₁_eq_j0 ▸ hj₀_sub1
        have hσ₁_ne_fb : fl.2.1 ≠ f_b := by
          intro hEq
          rw [hEq] at hc1
          omega
        have hσ₁_ssub_fb : fl.2.1 ⊂ f_b := ssubset_of_subset_of_ne hσ₁_sub_fb hσ₁_ne_fb
        have hm1 : (fl.2.1, fl.1) ∈ sdMidpointFinset K tris_D := by
          have hp0 : pairOf j₀ = (fl.2.1, fl.1) := Prod.ext hσ₁_eq_j0 hσ₀_eq_j0
          exact hp0 ▸ hPairMem j₀
        let e_S : Finset (Fin N_S) :=
          {sliceEquiv K tris_D ⟨(fl.2.1, fl.1), hm1⟩,
           sliceEquiv K tris_D ⟨(f_b, fl.1), hm2⟩}
        have he_S : e_S ∈ surf2BdryEdges N_S tris_S :=
          (hSpec.2 e_S).mpr ⟨fl.1, fl.2.1, f_b, hfb_in_D,
            hσ₀_bdry, hc0, hc1, h01, hσ₁_ssub_fb, Or.inr ⟨hm1, hm2, hσ₁_I0, rfl⟩⟩
        refine hFinishEdge e_S he_S fun j hwj => ?_
        have hp : pairOf j = (fl.2.1, fl.1) := Prod.ext (hFstEq1 j hwj) (hSndEq j hwj)
        have hj_eq : j = sliceEquiv K tris_D ⟨(fl.2.1, fl.1), hm1⟩ := by
          rw [← hMkPairOf j (hPairMem j)]; congr 1; exact Subtype.ext hp
        simp [e_S, hj_eq]

  
  have hBdryRevAndRim : ∀ w ∈ surf2BdryCarrier N_S tris_S,
      sliceIota K tris_D w ∈ K.bdryCarrier ∧
      (sliceIota K tris_D w ∉ K.newBdryCarrier ∧
        K.geomMap (sliceIota K tris_D w) ∈ O_B) := by
    rintro w ⟨e_S, he_S, hw_e⟩
    obtain ⟨σ₀, σ₁, f, hf_D, hσ₀_bdry, hσ₀_card, _, h01, h1f, hCases⟩ :=
      (hSpec.2 e_S).mp he_S
    have hf_bdry : K.isBdryFace f := hFaces f hf_D
    obtain ⟨v₀, hσ₀_eq⟩ := Finset.card_eq_one.mp hσ₀_card
    obtain ⟨_, e_D, he_D, hsub_eD⟩ := (Finset.mem_filter.mp hσ₀_bdry).2
    have hv₀_σ₀ : v₀ ∈ σ₀ := by simp [hσ₀_eq]
    have hv₀_eD : v₀ ∈ e_D := hsub_eD hv₀_σ₀
    have hv₀_cyc : v₀ ∈ cyc_D := (hWalk.2.2.1 v₀).mpr ⟨e_D, he_D, hv₀_eD⟩
    have hv₀_σ₁ : v₀ ∈ σ₁ := h01.1 hv₀_σ₀
    have hv₀_f : v₀ ∈ f := h1f.1 hv₀_σ₁
    have h0f : σ₀ ⊆ f := (ssubset_trans h01 h1f).1
    have hEdgeVerts : ∀ j ∈ e_S,
        (pairOf j).1 ⊆ f ∧ (pairOf j).2 ⊆ f ∧ v₀ ∈ (pairOf j).1 := by
      intro j hj
      rcases hCases with ⟨hm1, hm2, _, rfl⟩ | ⟨hm1, hm2, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · rw [hPairOfMk (f, σ₀) hm1]
          exact ⟨Finset.Subset.rfl, h0f, hv₀_f⟩
        · rw [hPairOfMk (f, σ₁) hm2]
          exact ⟨Finset.Subset.rfl, h1f.1, hv₀_f⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · rw [hPairOfMk (σ₁, σ₀) hm1]
          exact ⟨h1f.1, h0f, hv₀_σ₁⟩
        · rw [hPairOfMk (f, σ₀) hm2]
          exact ⟨Finset.Subset.rfl, h0f, hv₀_f⟩
    have hIota_f : sliceIota K tris_D w ∈ simplexCarrier K.n f :=
      hIotaCarrierMem (fun j hj => ⟨(hEdgeVerts j hj).1, (hEdgeVerts j hj).2.1⟩) hw_e
    have hInBdry : sliceIota K tris_D w ∈ K.bdryCarrier := ⟨f, hf_bdry, hIota_f⟩
    have hInOB : K.geomMap (sliceIota K tris_D w) ∈ O_B :=
      (hRim f hf_bdry ⟨v₀, hv₀_cyc, hv₀_f⟩).2 (Set.mem_image_of_mem _ hIota_f)
    obtain ⟨j_star, hw_j_star⟩ := hExistsPosWeight hw_e.1 hw_e.2.1
    have hj_star_e : j_star ∈ e_S := by
      by_contra hnot
      have hz := hw_e.2.2 j_star hnot
      linarith
    have hv₀_pos : 0 < (sliceIota K tris_D w) v₀ := by
      have hterm_pos : 0 < w j_star * sliceVertBary K tris_D j_star v₀ :=
        mul_pos hw_j_star (hVertBaryPos j_star v₀ (Or.inl (hEdgeVerts j_star hj_star_e).2.2))
      have hle : w j_star * sliceVertBary K tris_D j_star v₀ ≤ (sliceIota K tris_D w) v₀ := by
        rw [hIotaApply]
        exact Finset.single_le_sum
          (fun j _ => mul_nonneg (hw_e.1 j) (hVertBaryNonneg j v₀))
          (Finset.mem_univ j_star)
      linarith
    have hNotNew : sliceIota K tris_D w ∉ K.newBdryCarrier := by
      rintro ⟨f_b, hf_b_bdry, hf_b_not_old, hw_fb⟩
      have hv₀_fb : v₀ ∈ f_b := by
        by_contra hnot
        have hz := hw_fb.2.2 v₀ hnot
        linarith
      exact hf_b_not_old (hRim f_b hf_b_bdry ⟨v₀, hv₀_cyc, hv₀_fb⟩).1
    exact ⟨hInBdry, hNotNew, hInOB⟩

  
  exact ⟨hMaps, hInj, hSimp,
    fun w hw => ⟨hBdryFwd w hw, fun hB => (hBdryRevAndRim w hB).1⟩,
    fun w hw => (hBdryRevAndRim w hw).2⟩


theorem slice_collar_cycle_and_essentiality : ∀ (M O_B : Set R3) (K : CombMan3)
      (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
        f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
        (fun t => K.geomMap (polyCycleLoop cyc_D t)) →
      SliceBdryEdgesSpec K tris_D →
      ∃ cyc_S : List (Fin (sliceN K tris_D)),
        IsBdryCycleWalk2 (sliceN K tris_D) (sliceTris K tris_D) cyc_S ∧
        ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
          (fun t => K.geomMap (sliceIota K tris_D (polyCycleLoop cyc_S t))) :=
by
  let IsDiskBdryFanFamily_loc :
      (N : ℕ) → List (Finset (Fin N)) → (cyc_D : List (Fin N)) →
        (Fin cyc_D.length → List (Fin N)) → Prop :=
    fun N tris_D cyc_D U =>
      let M_D : ℕ := cyc_D.length
      (∀ e : Finset (Fin N),
        e ∈ surf2BdryEdges N tris_D ↔
          ∃ k : Fin M_D,
            e = {cyc_D[k.val]'k.isLt,
                 cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
      (∀ k₁ k₂ : Fin M_D,
        ({cyc_D[k₁.val]'k₁.isLt,
          cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} : Finset (Fin N)) =
        {cyc_D[k₂.val]'k₂.isLt,
          cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} →
        k₁ = k₂) ∧
      ∀ k : Fin M_D,
        let v_k : Fin N := cyc_D[k.val]'k.isLt
        let v_prev : Fin N :=
          cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_next : Fin N :=
          cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        2 ≤ (U k).length ∧
        (U k).Nodup ∧
        v_k ∉ U k ∧
        (∀ h0 : 0 < (U k).length, (U k)[0]'h0 = v_prev) ∧
        (∀ (i_last : ℕ) (h_last : i_last + 1 = (U k).length),
          (U k)[i_last]'(by omega) = v_next) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < (U k).length),
          ({v_k, (U k)[i]'(Nat.lt_of_succ_lt hi1), (U k)[i + 1]'hi1} : Finset (Fin N)) ∈ tris_D) ∧
        (∀ f ∈ tris_D, v_k ∈ f →
          ∃ (i : ℕ) (hi1 : i + 1 < (U k).length),
            f = {v_k, (U k)[i]'(Nat.lt_of_succ_lt hi1), (U k)[i + 1]'hi1}) ∧
        (∀ (j : ℕ) (hj : j < (U k).length), 0 < j → j + 1 < (U k).length →
          ({v_k, (U k)[j]'hj} : Finset (Fin N)) ∈ sdIntVerts N tris_D) ∧
        (∀ σ₁ ∈ sdIntVerts N tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
          ∃ (j : ℕ) (hj : j < (U k).length),
            0 < j ∧ j + 1 < (U k).length ∧ σ₁ = {v_k, (U k)[j]'hj}) ∧
        (∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin N)) ⊆ f →
          ∀ (i_last : ℕ) (h_last : i_last + 2 = (U k).length),
            f = {v_k, (U k)[i_last]'(by omega), (U k)[i_last + 1]'(by omega)})

  let IsCollarStepTable_loc :
      (n : ℕ) → List (Finset (Fin n)) → List (Fin n) →
        (N_S : ℕ) → List (Fin N_S) → ((Fin N_S → ℝ) →ₗ[ℝ] (Fin n → ℝ)) → (ℕ → ℕ) → Prop :=
    fun n tris_D cyc_D N_S cyc_S ι_S τ =>
      τ 0 = 0 ∧
      τ cyc_S.length = cyc_D.length ∧
      ∀ (r : ℕ) (hr : r < cyc_S.length),
        ∃ hk : τ r < cyc_D.length,
          let k : ℕ := τ r
          let r1 : ℕ := (r + 1) % cyc_S.length
          let hr1 : r1 < cyc_S.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
          ∃ f_star ∈ tris_D,
            cyc_D[k]'hk ∈ f_star ∧
            ι_S (simpBarycenter N_S {cyc_S[r]'hr}) ∈ simplexCarrier n f_star ∧
            ι_S (simpBarycenter N_S {cyc_S[r1]'hr1}) ∈ simplexCarrier n f_star ∧
            (τ (r + 1) = k ∨
              (τ (r + 1) = k + 1 ∧
                cyc_D[(k + 1) % cyc_D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∈ f_star))

  have hPillar1 :
      ∀ (N : ℕ) (tris_D : List (Finset (Fin N))) (cyc_D : List (Fin N)),
        IsCombDisk2 N tris_D →
        IsBdryCycleWalk2 N tris_D cyc_D →
        ∃ U : Fin cyc_D.length → List (Fin N),
          IsDiskBdryFanFamily_loc N tris_D cyc_D U := by
    intro N tris_D cyc_D hDisk hWalk
    let M_D : ℕ := cyc_D.length
    have hM3 : 3 ≤ M_D := hWalk.1
    have hM_pos : 0 < M_D := by omega
    have hNodup_cyc : cyc_D.Nodup := hWalk.2.1
    have hMem_cyc : ∀ v : Fin N, v ∈ cyc_D ↔ ∃ e ∈ surf2BdryEdges N tris_D, v ∈ e := hWalk.2.2.1
    have hEdge_cyc : ∀ k : Fin M_D,
        ({cyc_D[k.val]'k.isLt,
          cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ surf2BdryEdges N tris_D := hWalk.2.2.2
    have hTrisNodup : tris_D.Nodup := hDisk.2.1
    have hTrisCard : ∀ f ∈ tris_D, f.card = 3 := hDisk.2.2.1
    have hVertexLink := hDisk.2.2.2.2.1
    have hModSuccInj : ∀ {a b : ℕ}, a < M_D → b < M_D → (a + 1) % M_D = (b + 1) % M_D → a = b := by
      intro a b ha hb hEq
      by_cases ha1 : a + 1 < M_D
      · rw [Nat.mod_eq_of_lt ha1] at hEq
        by_cases hb1 : b + 1 < M_D
        · rw [Nat.mod_eq_of_lt hb1] at hEq; omega
        · have hb_eq : b + 1 = M_D := by omega
          rw [hb_eq, Nat.mod_self] at hEq; omega
      · have ha_eq : a + 1 = M_D := by omega
        rw [ha_eq, Nat.mod_self] at hEq
        by_cases hb1 : b + 1 < M_D
        · rw [Nat.mod_eq_of_lt hb1] at hEq; omega
        · omega
    have hNoTwoCycle : ∀ {a b : ℕ}, a < M_D → b < M_D →
        a = (b + 1) % M_D → b = (a + 1) % M_D → False := by
      intro a b ha hb hab hba
      by_cases hb1 : b + 1 < M_D
      · rw [Nat.mod_eq_of_lt hb1] at hab
        by_cases ha1 : a + 1 < M_D
        · rw [Nat.mod_eq_of_lt ha1] at hba; omega
        · have ha_eq : a + 1 = M_D := by omega
          rw [ha_eq, Nat.mod_self] at hba; omega
      · have hb_eq : b + 1 = M_D := by omega
        rw [hb_eq, Nat.mod_self] at hab
        have ha1 : a + 1 < M_D := by omega
        rw [Nat.mod_eq_of_lt ha1] at hba; omega
    have hPrevSucc : ∀ k : ℕ, k < M_D → ((k + M_D - 1) % M_D + 1) % M_D = k := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (0 + M_D - 1) % M_D = M_D - 1 := by
          simp only [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show M_D - 1 + 1 = M_D from by omega, Nat.mod_self]
      · have h1 : k + M_D - 1 = (k - 1) + M_D := by omega
        have h2 : (k - 1) % M_D = k - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.add_mod_right, h2, show k - 1 + 1 = k from by omega, Nat.mod_eq_of_lt hk]
    have hEdgeInj : ∀ k₁ k₂ : Fin M_D,
        ({cyc_D[k₁.val]'k₁.isLt,
          cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} : Finset (Fin N)) =
        {cyc_D[k₂.val]'k₂.isLt,
          cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} →
        k₁ = k₂ := by
      intro k₁ k₂ hEq
      have hm1 : cyc_D[k₁.val]'k₁.isLt ∈
          ({cyc_D[k₂.val]'k₂.isLt,
            cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} : Finset (Fin N)) := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      have hm2 : cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) ∈
          ({cyc_D[k₂.val]'k₂.isLt,
            cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} : Finset (Fin N)) := by
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12
      · exact Fin.ext ((hNodup_cyc.getElem_inj_iff).mp h11)
      · rcases hm2 with h21 | h22
        · exfalso
          exact hNoTwoCycle k₁.isLt k₂.isLt
            ((hNodup_cyc.getElem_inj_iff).mp h12) ((hNodup_cyc.getElem_inj_iff).mp h21).symm
        · exact Fin.ext (hModSuccInj k₁.isLt k₂.isLt ((hNodup_cyc.getElem_inj_iff).mp h22))
    have hPerK : ∀ k : Fin M_D,
        let v_k : Fin N := cyc_D[k.val]'k.isLt
        let v_prev : Fin N := cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_next : Fin N := cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (∀ u : Fin N, u ≠ v_k →
          ({v_k, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D →
            u = v_prev ∨ u = v_next) ∧
        ∃ U_k : List (Fin N),
          2 ≤ U_k.length ∧
          U_k.Nodup ∧
          v_k ∉ U_k ∧
          (∀ h0 : 0 < U_k.length, U_k[0]'h0 = v_prev) ∧
          (∀ (i_last : ℕ) (h_last : i_last + 1 = U_k.length),
            U_k[i_last]'(by omega) = v_next) ∧
          (∀ (i : ℕ) (hi1 : i + 1 < U_k.length),
            ({v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} : Finset (Fin N)) ∈ tris_D) ∧
          (∀ f ∈ tris_D, v_k ∈ f →
            ∃ (i : ℕ) (hi1 : i + 1 < U_k.length),
              f = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1}) ∧
          (∀ (j : ℕ) (hj : j < U_k.length), 0 < j → j + 1 < U_k.length →
            ({v_k, U_k[j]'hj} : Finset (Fin N)) ∈ sdIntVerts N tris_D) ∧
          (∀ σ₁ ∈ sdIntVerts N tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
            ∃ (j : ℕ) (hj : j < U_k.length),
              0 < j ∧ j + 1 < U_k.length ∧ σ₁ = {v_k, U_k[j]'hj}) ∧
          (∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin N)) ⊆ f →
            ∀ (i_last : ℕ) (h_last : i_last + 2 = U_k.length),
              f = {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)}) := by
      intro k
      let v_k : Fin N := cyc_D[k.val]'k.isLt
      let kp_idx : ℕ := (k.val + M_D - 1) % M_D
      have hkp_lt : kp_idx < M_D := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      let kn_idx : ℕ := (k.val + 1) % M_D
      have hkn_lt : kn_idx < M_D := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      let v_prev : Fin N := cyc_D[kp_idx]'hkp_lt
      let v_next : Fin N := cyc_D[kn_idx]'hkn_lt
      have hkp_succ : (kp_idx + 1) % M_D = k.val := hPrevSucc k.val k.isLt
      have hEdge_next : ({v_k, v_next} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D := hEdge_cyc k
      have hEdge_prev : ({v_k, v_prev} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D := by
        have h0 := hEdge_cyc ⟨kp_idx, hkp_lt⟩
        dsimp only at h0
        have hEqVert : cyc_D[(kp_idx + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkp_lt)) = v_k := by
          simp only [hkp_succ, v_k]
        rw [hEqVert, Finset.pair_comm] at h0
        exact h0
      have hkp_ne_k : kp_idx ≠ k.val := by
        intro hEq
        have h1 : (kp_idx + 1) % M_D = (k.val + 1) % M_D := by rw [hEq]
        rw [hkp_succ] at h1
        by_cases hk1 : k.val + 1 < M_D
        · rw [Nat.mod_eq_of_lt hk1] at h1; omega
        · have hk_eq : k.val + 1 = M_D := by omega
          rw [hk_eq, Nat.mod_self] at h1; omega
      have hkn_ne_k : kn_idx ≠ k.val := by
        intro hEq
        dsimp only [kn_idx] at hEq
        by_cases hk1 : k.val + 1 < M_D
        · rw [Nat.mod_eq_of_lt hk1] at hEq; omega
        · have hk_eq : k.val + 1 = M_D := by omega
          rw [hk_eq, Nat.mod_self] at hEq; omega
      have hkp_ne_kn : kp_idx ≠ kn_idx := by
        intro hEq
        have h1 : (kp_idx + 1) % M_D = (kn_idx + 1) % M_D := by rw [hEq]
        rw [hkp_succ] at h1
        exact hNoTwoCycle k.isLt hkn_lt h1 rfl
      have hv_prev_ne_vk : v_prev ≠ v_k := fun h => hkp_ne_k ((hNodup_cyc.getElem_inj_iff).mp h)
      have hv_next_ne_vk : v_next ≠ v_k := fun h => hkn_ne_k ((hNodup_cyc.getElem_inj_iff).mp h)
      have hv_prev_ne_next : v_prev ≠ v_next := fun h => hkp_ne_kn ((hNodup_cyc.getElem_inj_iff).mp h)
      have hvk_surf : v_k ∈ surf2Verts N tris_D := by
        have he_mem : ({v_k, v_next} : Finset (Fin N)) ∈ surf2Edges N tris_D :=
          (Finset.mem_filter.mp hEdge_next).1
        rcases (Finset.mem_filter.mp he_mem).2.2 with ⟨f, hf, hef⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hef (Finset.mem_insert_self _ _)⟩
      let lkEdges : List (Finset (Fin N)) :=
        (tris_D.filter (fun f => decide (v_k ∈ f))).map (fun f => f \ {v_k})
      let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hLkProps := hVertexLink v_k hvk_surf
      dsimp only at hLkProps
      have hBdryEx : ∃ e ∈ surf2BdryEdges N tris_D, v_k ∈ e :=
        ⟨{v_k, v_next}, hEdge_next, Finset.mem_insert_self _ _⟩
      have hLkConn : IsSimpleGraphConn lkVerts lkEdges := hLkProps.1
      have hD1Card :
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
        (hLkProps.2.1 hBdryEx).1
      have hLkDeg12 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
        (hLkProps.2.1 hBdryEx).2
      have hLkEdgeInfo : ∀ s ∈ lkEdges,
          s.card = 2 ∧ v_k ∉ s ∧ insert v_k s ∈ tris_D := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hvk_f⟩
        have hvk_in : v_k ∈ f := of_decide_eq_true hvk_f
        rw [Finset.sdiff_singleton_eq_erase]
        refine ⟨?_, Finset.notMem_erase v_k f, ?_⟩
        · rw [Finset.card_erase_of_mem hvk_in, hTrisCard f hf_mem]
        · rw [Finset.insert_erase hvk_in]; exact hf_mem
      have hLkNodup : lkEdges.Nodup := by
        refine (hTrisNodup.filter _).map_on ?_
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv1 : v_k ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hv2 : v_k ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        calc f₁ = insert v_k (f₁.erase v_k) := (Finset.insert_erase hv1).symm
          _ = insert v_k (f₂.erase v_k) := by rw [hEq]
          _ = f₂ := Finset.insert_erase hv2
      have hDegEq : ∀ u : Fin N, u ≠ v_k →
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris_D.filter (fun f => decide (({v_k, u} : Finset (Fin N)) ⊆ f))).length := by
        intro u hu_ne
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr ?_
        intro f _
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hu_sdiff, hvk_f⟩
          have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_sdiff).1
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact hvk_f
          · rw [Finset.mem_singleton.mp hxu]; exact hu_f
        · intro hSub
          refine ⟨Finset.mem_sdiff.mpr ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            Finset.notMem_singleton.mpr hu_ne⟩, hSub (Finset.mem_insert_self _ _)⟩
      let D1 : Finset (Fin N) :=
        lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hMemD1_of_bdry : ∀ u : Fin N, u ≠ v_k →
          ({v_k, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D → u ∈ D1 := by
        intro u hu_ne hBdry
        rcases Finset.mem_filter.mp hBdry with ⟨he_edges, hLen1⟩
        rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f, hf_mem, hef⟩
        have hvk_f : v_k ∈ f := hef (Finset.mem_insert_self _ _)
        have hu_f : u ∈ f := hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs_lk : f \ {v_k} ∈ lkEdges :=
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvk_f⟩, rfl⟩
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v_k}, hs_lk,
            Finset.mem_sdiff.mpr ⟨hu_f, Finset.notMem_singleton.mpr hu_ne⟩⟩
        exact Finset.mem_filter.mpr ⟨hu_lk, by rw [hDegEq u hu_ne]; exact hLen1⟩
      have hD1_eq : D1 = {v_prev, v_next} := by
        have hSub : ({v_prev, v_next} : Finset (Fin N)) ⊆ D1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxn
          · exact hMemD1_of_bdry v_prev hv_prev_ne_vk hEdge_prev
          · rw [Finset.mem_singleton.mp hxn]
            exact hMemD1_of_bdry v_next hv_next_ne_vk hEdge_next
        have hCard2 : ({v_prev, v_next} : Finset (Fin N)).card = 2 :=
          Finset.card_pair hv_prev_ne_next
        exact (Finset.eq_of_subset_of_card_le hSub (by rw [hD1Card, hCard2])).symm
      have hOnlyTwo : ∀ u : Fin N, u ≠ v_k →
          ({v_k, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D → u = v_prev ∨ u = v_next := by
        intro u hu_ne hBdry
        have hu_D1 : u ∈ D1 := hMemD1_of_bdry u hu_ne hBdry
        rw [hD1_eq] at hu_D1
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hu_D1
      refine ⟨hOnlyTwo, ?_⟩
      have hv_prev_lk : v_prev ∈ lkVerts :=
        (Finset.mem_filter.mp (hMemD1_of_bdry v_prev hv_prev_ne_vk hEdge_prev)).1
      have hv_next_lk : v_next ∈ lkVerts :=
        (Finset.mem_filter.mp (hMemD1_of_bdry v_next hv_next_ne_vk hEdge_next)).1
      let R_E : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
      have hRT_pn : Relation.ReflTransGen R_E v_prev v_next :=
        hLkConn.2 v_prev hv_prev_lk v_next hv_next_lk
      have hSimpleWalk : ∀ {b : Fin N}, Relation.ReflTransGen R_E v_prev b →
          b ∈ lkVerts →
          ∃ W : List (Fin N),
            0 < W.length ∧
            (∀ h0 : 0 < W.length, W[0]'h0 = v_prev) ∧
            (∀ (i_last : ℕ) (h_last : i_last + 1 = W.length), W[i_last]'(by omega) = b) ∧
            W.Nodup ∧
            (∀ x ∈ W, x ∈ lkVerts) ∧
            (∀ (i : ℕ) (hi1 : i + 1 < W.length),
              ({W[i]'(Nat.lt_of_succ_lt hi1), W[i + 1]'hi1} : Finset (Fin N)) ∈ lkEdges) := by
        intro b hRT
        induction hRT with
        | refl =>
          intro hb_lk
          refine ⟨[v_prev], by simp, fun _ => rfl, ?_, List.nodup_singleton _, ?_, ?_⟩
          · intro i_last h_last
            have hi0 : i_last = 0 := by simp at h_last; omega
            subst hi0; rfl
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hb_lk
          · intro i hi1; simp at hi1
        | @tail b c _ hbc ih =>
          intro hc_lk
          rcases hbc with ⟨s_bc, hs_bc, hb_s, hc_s⟩
          have hb_lk : b ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_bc, hs_bc, hb_s⟩
          obtain ⟨W, hW_pos, hW_0, hW_last, hW_nodup, hW_sub, hW_edges⟩ := ih hb_lk
          by_cases hc_mem : c ∈ W
          · let j : ℕ := W.idxOf c
            have hj_lt : j < W.length := List.idxOf_lt_length_of_mem hc_mem
            have hWj : W[j]'hj_lt = c := List.getElem_idxOf hj_lt
            let W' : List (Fin N) := W.take (j + 1)
            have hW'_len : W'.length = j + 1 := List.length_take_of_le (by omega)
            refine ⟨W', by omega, ?_, ?_, hW_nodup.sublist (List.take_sublist _ _), ?_, ?_⟩
            · intro h0
              rw [List.getElem_take]
              exact hW_0 hW_pos
            · intro i_last h_last
              have hi_eq : i_last = j := by omega
              subst hi_eq
              rw [List.getElem_take]
              exact hWj
            · intro x hx
              exact hW_sub x (List.mem_of_mem_take hx)
            · intro i hi1
              rw [List.getElem_take, List.getElem_take]
              exact hW_edges i (by omega)
          · have hb_in_W : b ∈ W := by
              have hb_eq : W[W.length - 1]'(by omega) = b := hW_last (W.length - 1) (by omega)
              rw [← hb_eq]
              exact List.getElem_mem _
            have hbc_ne : b ≠ c := fun hEq => hc_mem (hEq ▸ hb_in_W)
            have hs_eq : ({b, c} : Finset (Fin N)) = s_bc := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxc
                · exact hb_s
                · rw [Finset.mem_singleton.mp hxc]; exact hc_s
              · rw [(hLkEdgeInfo s_bc hs_bc).1, Finset.card_pair hbc_ne]
            have hpair_lk : ({b, c} : Finset (Fin N)) ∈ lkEdges := hs_eq ▸ hs_bc
            let W' : List (Fin N) := W ++ [c]
            have hW'_len : W'.length = W.length + 1 := by simp [W']
            refine ⟨W', by omega, ?_, ?_, ?_, ?_, ?_⟩
            · intro h0
              dsimp only [W']
              rw [List.getElem_append_left hW_pos]
              exact hW_0 hW_pos
            · intro i_last h_last
              have hi_eq : i_last = W.length := by omega
              subst hi_eq
              dsimp only [W']
              rw [List.getElem_append_right le_rfl]
              simp
            · dsimp only [W']
              rw [List.nodup_append]
              refine ⟨hW_nodup, List.nodup_singleton c, ?_⟩
              intro x hx y hy hxy
              rw [List.mem_singleton.mp hy] at hxy
              exact hc_mem (hxy ▸ hx)
            · intro x hx
              rcases List.mem_append.mp hx with hxW | hxc
              · exact hW_sub x hxW
              · rw [List.mem_singleton.mp hxc]; exact hc_lk
            · intro i hi1
              by_cases hi_old : i + 1 < W.length
              · dsimp only [W']
                rw [List.getElem_append_left (Nat.lt_of_succ_lt hi_old),
                    List.getElem_append_left hi_old]
                exact hW_edges i hi_old
              · have hi_eq : i + 1 = W.length := by omega
                dsimp only [W']
                rw [List.getElem_append_left (by omega : i < W.length),
                    List.getElem_append_right (by omega : W.length ≤ i + 1)]
                have hWi : W[i]'(by omega) = b := hW_last i hi_eq
                have h_idx0 : i + 1 - W.length = 0 := by omega
                simp only [hWi, h_idx0, List.getElem_cons_zero]
                exact hpair_lk
      obtain ⟨U_k, hU_pos, hU_0, hU_last, hU_nodup, hU_sub, hU_edges⟩ :=
        hSimpleWalk hRT_pn hv_next_lk
      have hU_len2 : 2 ≤ U_k.length := by
        by_contra hlt2
        have hlen1 : U_k.length = 1 := by omega
        have h0 : U_k[0]'hU_pos = v_prev := hU_0 hU_pos
        have h1 : U_k[0]'hU_pos = v_next := hU_last 0 (by omega)
        exact hv_prev_ne_next (h0.symm.trans h1)
      have hvk_not_U : v_k ∉ U_k := by
        intro hvk_mem
        have hvk_lk : v_k ∈ lkVerts := hU_sub v_k hvk_mem
        rcases (Finset.mem_filter.mp hvk_lk).2 with ⟨s, hs_lk, hvk_s⟩
        exact (hLkEdgeInfo s hs_lk).2.1 hvk_s
      have hIncEdges : ∀ x ∈ U_k, ∀ s ∈ lkEdges, x ∈ s →
          ∃ (r : ℕ) (hr1 : r + 1 < U_k.length),
            s = {U_k[r]'(Nat.lt_of_succ_lt hr1), U_k[r + 1]'hr1} := by
        intro x hx s hs_lk hx_s
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        let x := U_k[i]'hi
        have hx_lk : x ∈ lkVerts := hU_sub x (List.getElem_mem hi)
        let L_x : Finset (Finset (Fin N)) :=
          (lkEdges.filter (fun s' => decide (x ∈ s'))).toFinset
        have hLx_card : L_x.card = (lkEdges.filter (fun s' => decide (x ∈ s'))).length :=
          List.toFinset_card_of_nodup (hLkNodup.filter _)
        have hs_Lx : s ∈ L_x :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs_lk, decide_eq_true hx_s⟩)
        by_cases hi0 : i = 0
        · subst hi0
          have hx_eq : U_k[0]'hi = v_prev := hU_0 hi
          have hx_D1 : U_k[0]'hi ∈ D1 := by
            rw [hx_eq, hD1_eq]; exact Finset.mem_insert_self _ _
          have hCard1 : L_x.card = 1 := by
            rw [hLx_card]; exact (Finset.mem_filter.mp hx_D1).2
          let s₀ : Finset (Fin N) := {U_k[0]'hi, U_k[1]'(by omega)}
          have hs₀_Lx : s₀ ∈ L_x :=
            List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨hU_edges 0 (by omega), decide_eq_true (Finset.mem_insert_self _ _)⟩)
          have hSub : ({s₀} : Finset (Finset (Fin N))) ⊆ L_x :=
            Finset.singleton_subset_iff.mpr hs₀_Lx
          have hEqSet : ({s₀} : Finset (Finset (Fin N))) = L_x :=
            Finset.eq_of_subset_of_card_le hSub (by rw [hCard1, Finset.card_singleton])
          rw [← hEqSet] at hs_Lx
          exact ⟨0, by omega, Finset.mem_singleton.mp hs_Lx⟩
        · by_cases hi_end : i + 1 = U_k.length
          · have hx_eq : U_k[i]'hi = v_next := hU_last i hi_end
            have hx_D1 : U_k[i]'hi ∈ D1 := by
              rw [hx_eq, hD1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hCard1 : L_x.card = 1 := by
              rw [hLx_card]; exact (Finset.mem_filter.mp hx_D1).2
            have hi_pred : (i - 1) + 1 < U_k.length := by omega
            have h_idx_eq : i - 1 + 1 = i := by omega
            let s₁ : Finset (Fin N) :=
              {U_k[i - 1]'(Nat.lt_of_succ_lt hi_pred), U_k[i - 1 + 1]'hi_pred}
            have hs₁_Lx : s₁ ∈ L_x := by
              refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hU_edges (i - 1) hi_pred, ?_⟩)
              rw [decide_eq_true_eq]
              dsimp only [x, s₁]
              have hEqElem : U_k[i - 1 + 1]'hi_pred = U_k[i]'hi := by simp only [h_idx_eq]
              rw [← hEqElem]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hSub : ({s₁} : Finset (Finset (Fin N))) ⊆ L_x :=
              Finset.singleton_subset_iff.mpr hs₁_Lx
            have hEqSet : ({s₁} : Finset (Finset (Fin N))) = L_x :=
              Finset.eq_of_subset_of_card_le hSub (by rw [hCard1, Finset.card_singleton])
            rw [← hEqSet] at hs_Lx
            exact ⟨i - 1, hi_pred, Finset.mem_singleton.mp hs_Lx⟩
          · have hi_lt1 : i + 1 < U_k.length := by omega
            have hi_pred : (i - 1) + 1 < U_k.length := by omega
            have h_idx_eq : i - 1 + 1 = i := by omega
            have hCardLe2 : L_x.card ≤ 2 := by
              rw [hLx_card]
              rcases hLkDeg12 x hx_lk with h1 | h2 <;> omega
            let s₁ : Finset (Fin N) :=
              {U_k[i - 1]'(Nat.lt_of_succ_lt hi_pred), U_k[i - 1 + 1]'hi_pred}
            let s₂ : Finset (Fin N) := {U_k[i]'hi, U_k[i + 1]'hi_lt1}
            have hs₁_Lx : s₁ ∈ L_x := by
              refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hU_edges (i - 1) hi_pred, ?_⟩)
              rw [decide_eq_true_eq]
              dsimp only [x, s₁]
              have hEqElem : U_k[i - 1 + 1]'hi_pred = U_k[i]'hi := by simp only [h_idx_eq]
              rw [← hEqElem]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hs₂_Lx : s₂ ∈ L_x :=
              List.mem_toFinset.mpr (List.mem_filter.mpr
                ⟨hU_edges i hi_lt1, decide_eq_true (Finset.mem_insert_self _ _)⟩)
            have hs_ne : s₁ ≠ s₂ := by
              intro hEqS
              have hm_prev : U_k[i - 1]'(Nat.lt_of_succ_lt hi_pred) ∈ s₂ := by
                rw [← hEqS]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.mp hm_prev with hEq1 | hEq2
              · have := (hU_nodup.getElem_inj_iff).mp hEq1; omega
              · have := (hU_nodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hEq2); omega
            have hSub : ({s₁, s₂} : Finset (Finset (Fin N))) ⊆ L_x := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy2
              · exact hs₁_Lx
              · rw [Finset.mem_singleton.mp hy2]; exact hs₂_Lx
            have hEqSet : ({s₁, s₂} : Finset (Finset (Fin N))) = L_x :=
              Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hs_ne]; exact hCardLe2)
            rw [← hEqSet] at hs_Lx
            rcases Finset.mem_insert.mp hs_Lx with rfl | hs2
            · exact ⟨i - 1, hi_pred, rfl⟩
            · exact ⟨i, hi_lt1, Finset.mem_singleton.mp hs2⟩
      have hExhaustRT : ∀ {u : Fin N}, Relation.ReflTransGen R_E v_prev u → u ∈ U_k := by
        intro u hRT_pu
        have hv_prev_U : v_prev ∈ U_k := by
          rw [← hU_0 hU_pos]; exact List.getElem_mem hU_pos
        induction hRT_pu with
        | refl => exact hv_prev_U
        | @tail a b _ hab ih =>
          rcases hab with ⟨s, hs_lk, ha_s, hb_s⟩
          obtain ⟨r, hr1, rfl⟩ := hIncEdges a ih s hs_lk ha_s
          rcases Finset.mem_insert.mp hb_s with rfl | hb_r1
          · exact List.getElem_mem (Nat.lt_of_succ_lt hr1)
          · rw [Finset.mem_singleton.mp hb_r1]; exact List.getElem_mem hr1
      have hExhaustVerts : ∀ u ∈ lkVerts, u ∈ U_k :=
        fun u hu_lk => hExhaustRT (hLkConn.2 v_prev hv_prev_lk u hu_lk)
      have hTrisFwd : ∀ (i : ℕ) (hi1 : i + 1 < U_k.length),
          ({v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} : Finset (Fin N)) ∈ tris_D := by
        intro i hi1
        exact (hLkEdgeInfo _ (hU_edges i hi1)).2.2
      have hTrisBwd : ∀ f ∈ tris_D, v_k ∈ f →
          ∃ (i : ℕ) (hi1 : i + 1 < U_k.length),
            f = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} := by
        intro f hf_mem hvk_f
        have hs_lk : f \ {v_k} ∈ lkEdges :=
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvk_f⟩, rfl⟩
        have hs_card : (f \ {v_k}).card = 2 := (hLkEdgeInfo _ hs_lk).1
        obtain ⟨x, hx_s⟩ := Finset.card_pos.mp (by omega : 0 < (f \ {v_k}).card)
        have hx_lk : x ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v_k}, hs_lk, hx_s⟩
        obtain ⟨i, hi1, hs_eq⟩ := hIncEdges x (hExhaustVerts x hx_lk) (f \ {v_k}) hs_lk hx_s
        refine ⟨i, hi1, ?_⟩
        calc f = insert v_k (f.erase v_k) := (Finset.insert_erase hvk_f).symm
          _ = insert v_k (f \ {v_k}) := by rw [Finset.sdiff_singleton_eq_erase]
          _ = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} := by rw [hs_eq]
      have hIntFwd : ∀ (j : ℕ) (hj : j < U_k.length), 0 < j → j + 1 < U_k.length →
          ({v_k, U_k[j]'hj} : Finset (Fin N)) ∈ sdIntVerts N tris_D := by
        intro j hj hj_pos hj1
        let η : Finset (Fin N) := {v_k, U_k[j]'hj}
        have hvk_ne_uj : v_k ≠ U_k[j]'hj := fun hEq =>
          hvk_not_U (hEq ▸ List.getElem_mem hj)
        have hη_card : η.card = 2 := Finset.card_pair hvk_ne_uj
        have hη_disk : η ∈ sdDiskVerts N tris_D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_k, Finset.mem_insert_self _ _⟩,
            {v_k, U_k[j]'(Nat.lt_of_succ_lt hj1), U_k[j + 1]'hj1}, hTrisFwd j hj1, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyj
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hyj]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hη_not_bdry : η ∉ sdBdryVerts N tris_D := by
          intro hBdry
          rcases (Finset.mem_filter.mp hBdry).2.2 with ⟨e, he_bdry, hη_sub⟩
          have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
          have hη_eq : η = e := Finset.eq_of_subset_of_card_le hη_sub (by rw [he_card, hη_card])
          have hη_bdry : ({v_k, U_k[j]'hj} : Finset (Fin N)) ∈ surf2BdryEdges N tris_D := by
            dsimp only [η] at hη_eq
            rwa [hη_eq]
          rcases hOnlyTwo (U_k[j]'hj) hvk_ne_uj.symm hη_bdry with hEqPrev | hEqNext
          · rw [← hU_0 hU_pos] at hEqPrev
            have := (hU_nodup.getElem_inj_iff).mp hEqPrev; omega
          · rw [← hU_last (U_k.length - 1) (by omega)] at hEqNext
            have := (hU_nodup.getElem_inj_iff).mp hEqNext; omega
        exact Finset.mem_sdiff.mpr ⟨hη_disk, hη_not_bdry⟩
      have hIntBwd : ∀ σ₁ ∈ sdIntVerts N tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
          ∃ (j : ℕ) (hj : j < U_k.length),
            0 < j ∧ j + 1 < U_k.length ∧ σ₁ = {v_k, U_k[j]'hj} := by
        intro σ₁ hσ₁_int hσ₁_card hvk_σ₁
        rcases Finset.mem_sdiff.mp hσ₁_int with ⟨hσ₁_disk, hσ₁_not_bdry⟩
        rcases (Finset.mem_filter.mp hσ₁_disk).2.2 with ⟨f, hf_mem, hσ₁_sub⟩
        have hEraseCard : (σ₁.erase v_k).card = 1 := by
          rw [Finset.card_erase_of_mem hvk_σ₁, hσ₁_card]
        rcases Finset.card_eq_one.mp hEraseCard with ⟨u, hu_erase⟩
        have hu_mem_erase : u ∈ σ₁.erase v_k := by
          rw [hu_erase]; exact Finset.mem_singleton_self u
        have hu_ne_vk : u ≠ v_k := (Finset.mem_erase.mp hu_mem_erase).1
        have hσ₁_eq : σ₁ = {v_k, u} := by
          calc σ₁ = insert v_k (σ₁.erase v_k) := (Finset.insert_erase hvk_σ₁).symm
            _ = {v_k, u} := by rw [hu_erase]
        have hu_f : u ∈ f := hσ₁_sub (Finset.mem_erase.mp hu_mem_erase).2
        have hvk_f : v_k ∈ f := hσ₁_sub hvk_σ₁
        have hs_lk : f \ {v_k} ∈ lkEdges :=
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hvk_f⟩, rfl⟩
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v_k}, hs_lk,
            Finset.mem_sdiff.mpr ⟨hu_f, Finset.notMem_singleton.mpr hu_ne_vk⟩⟩
        rcases List.mem_iff_getElem.mp (hExhaustVerts u hu_lk) with ⟨j, hj, rfl⟩
        have hj_ne0 : j ≠ 0 := by
          intro hj0
          subst hj0
          apply hσ₁_not_bdry
          rw [hσ₁_eq, hU_0 hj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨v_k, Finset.mem_insert_self _ _⟩, {v_k, v_prev}, hEdge_prev, Finset.Subset.refl _⟩
        have hj_ne_last : j + 1 ≠ U_k.length := by
          intro hj_end
          apply hσ₁_not_bdry
          rw [hσ₁_eq, hU_last j hj_end]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨v_k, Finset.mem_insert_self _ _⟩, {v_k, v_next}, hEdge_next, Finset.Subset.refl _⟩
        exact ⟨j, hj, by omega, by omega, hσ₁_eq⟩
      have hUniqLast : ∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin N)) ⊆ f →
          ∀ (i_last : ℕ) (h_last : i_last + 2 = U_k.length),
            f = {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)} := by
        intro f hf_mem hef i_last h_last
        let f_k : Finset (Fin N) := {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)}
        have hfk_mem : f_k ∈ tris_D := hTrisFwd i_last (by omega)
        have hLastEq : U_k[i_last + 1]'(by omega) = v_next := hU_last (i_last + 1) h_last
        have he_sub_fk : ({v_k, v_next} : Finset (Fin N)) ⊆ f_k := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxn
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hxn, ← hLastEq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hLen1 : (tris_D.filter (fun g => decide (({v_k, v_next} : Finset (Fin N)) ⊆ g))).length = 1 :=
          (Finset.mem_filter.mp hEdge_next).2
        have hf_in_filt : f ∈ tris_D.filter (fun g => decide (({v_k, v_next} : Finset (Fin N)) ⊆ g)) :=
          List.mem_filter.mpr ⟨hf_mem, decide_eq_true hef⟩
        have hfk_in_filt : f_k ∈ tris_D.filter (fun g => decide (({v_k, v_next} : Finset (Fin N)) ⊆ g)) :=
          List.mem_filter.mpr ⟨hfk_mem, decide_eq_true he_sub_fk⟩
        rcases hL : tris_D.filter (fun g => decide (({v_k, v_next} : Finset (Fin N)) ⊆ g)) with _ | ⟨g₀, _ | ⟨g₁, tl⟩⟩
        · simp [hL] at hLen1
        · rw [hL] at hf_in_filt hfk_in_filt
          have hf_g : f = g₀ := List.mem_singleton.mp hf_in_filt
          have hfk_g : f_k = g₀ := List.mem_singleton.mp hfk_in_filt
          exact hf_g.trans hfk_g.symm
        · simp [hL] at hLen1
      exact ⟨U_k, hU_len2, hU_nodup, hvk_not_U, hU_0, hU_last,
        hTrisFwd, hTrisBwd, hIntFwd, hIntBwd, hUniqLast⟩
    let U : Fin M_D → List (Fin N) := fun k => Classical.choose (hPerK k).2
    refine ⟨U, ?_, hEdgeInj, ?_⟩
    · intro e
      constructor
      · intro he_bdry
        have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
        rcases Finset.card_eq_two.mp he_card with ⟨a, b, hab_ne, rfl⟩
        have ha_cyc : a ∈ cyc_D :=
          (hMem_cyc a).mpr ⟨{a, b}, he_bdry, Finset.mem_insert_self _ _⟩
        rcases List.mem_iff_getElem.mp ha_cyc with ⟨k_idx, hk_lt, rfl⟩
        let k : Fin M_D := ⟨k_idx, hk_lt⟩
        rcases (hPerK k).1 b hab_ne.symm he_bdry with hb_prev | hb_next
        · let kp : Fin M_D := ⟨(k.val + M_D - 1) % M_D, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          refine ⟨kp, ?_⟩
          rw [hb_prev]
          have hEqVert : cyc_D[(kp.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kp.isLt)) =
              cyc_D[k.val]'k.isLt := by
            simp only [kp, hPrevSucc k.val k.isLt]
          rw [hEqVert, Finset.pair_comm]
        · exact ⟨k, by rw [hb_next]⟩
      · rintro ⟨k, rfl⟩
        exact hEdge_cyc k
    · intro k
      exact Classical.choose_spec (hPerK k).2

  have hPillar2 :
      ∀ (K : CombMan3) (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n))
        (U : Fin cyc_D.length → List (Fin K.n)),
        (∀ f ∈ tris_D, K.isBdryFace f) →
        IsCombDisk2 K.n tris_D →
        IsBdryCycleWalk2 K.n tris_D cyc_D →
        SliceBdryEdgesSpec K tris_D →
        IsDiskBdryFanFamily_loc K.n tris_D cyc_D U →
        ∃ (cyc_S : List (Fin (sliceN K tris_D))) (τ : ℕ → ℕ),
          IsBdryCycleWalk2 (sliceN K tris_D) (sliceTris K tris_D) cyc_S ∧
          IsCollarStepTable_loc K.n tris_D cyc_D (sliceN K tris_D) cyc_S (sliceIota K tris_D) τ := by
    intro K tris_D cyc_D U hFaces hDisk hWalk hSpec hFan
    let N_S : ℕ := sliceN K tris_D
    let M_D : ℕ := cyc_D.length
    have hM3 : 3 ≤ M_D := hWalk.1
    have hM_pos : 0 < M_D := by omega
    have hNodup_cyc : cyc_D.Nodup := hWalk.2.1
    have hMem_cyc : ∀ v : Fin K.n, v ∈ cyc_D ↔ ∃ e ∈ surf2BdryEdges K.n tris_D, v ∈ e := hWalk.2.2.1
    have hEdge_cyc := hWalk.2.2.2
    have hTrisCard : ∀ f ∈ tris_D, f.card = 3 := hDisk.2.2.1
    have hEdgeBij := hFan.1
    have hEdgeInj := hFan.2.1
    have hFanK := hFan.2.2

    have hBaryMem : ∀ {s f : Finset (Fin K.n)}, s.Nonempty → s ⊆ f →
        simpBarycenter K.n s ∈ simplexCarrier K.n f := by
      intro s f hs_ne hsf
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [simpBarycenter]
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte]
          exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · simp only [hi, ↓reduceIte, le_rfl]
      · dsimp only [simpBarycenter]
        have hSumFilter : (∑ i : Fin K.n, if i ∈ s then (1 : ℝ) / (s.card : ℝ) else 0) =
            ∑ _i ∈ s, (1 : ℝ) / (s.card : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp
        rw [hSumFilter, Finset.sum_const, nsmul_eq_mul]
        have hCardPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
        exact mul_one_div_cancel (ne_of_gt hCardPos)
      · intro i hi_not_f
        dsimp only [simpBarycenter]
        have hi_not_s : i ∉ s := fun his => hi_not_f (hsf his)
        simp only [hi_not_s, ↓reduceIte]

    have hMidCarrier : ∀ {f : Finset (Fin K.n)} {x y : Fin K.n → ℝ},
        x ∈ simplexCarrier K.n f → y ∈ simplexCarrier K.n f →
        (1 / 2 : ℝ) • (x + y) ∈ simplexCarrier K.n f := by
      intro f x y hx hy
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        linarith [hx.1 i, hy.1 i]
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          hx.2.1, hy.2.1]
        ring
      · intro i hi
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
        ring

    have hIotaVert : ∀ j : Fin N_S,
        sliceIota K tris_D (simpBarycenter N_S {j}) = sliceVertBary K tris_D j := by
      intro j
      change (∑ i : Fin N_S, (simpBarycenter N_S {j} i) • sliceVertBary K tris_D i) =
        sliceVertBary K tris_D j
      have hSimp : ∀ i : Fin N_S,
          (simpBarycenter N_S {j} i) • sliceVertBary K tris_D i =
          if i = j then sliceVertBary K tris_D i else 0 := by
        intro i
        dsimp only [simpBarycenter]
        by_cases hij : i = j
        · subst hij
          simp
        · have hnot : i ∉ ({j} : Finset (Fin N_S)) := Finset.notMem_singleton.mpr hij
          simp [hnot, hij]
      simp_rw [hSimp]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

    have hMkVertCarrier : ∀ {a b f_star : Finset (Fin K.n)}
        (h : (a, b) ∈ sdMidpointFinset K tris_D),
        a.Nonempty → b.Nonempty → a ⊆ f_star → b ⊆ f_star →
        sliceIota K tris_D (simpBarycenter N_S {sliceEquiv K tris_D ⟨(a, b), h⟩}) ∈
          simplexCarrier K.n f_star := by
      intro a b f_star h ha_ne hb_ne ha_sub hb_sub
      rw [hIotaVert]
      dsimp only [sliceVertBary]
      rw [Equiv.symm_apply_apply]
      exact hMidCarrier (hBaryMem ha_ne ha_sub) (hBaryMem hb_ne hb_sub)

    have hTriInt : ∀ f ∈ tris_D, f ∈ sdIntVerts K.n tris_D := by
      intro f hf
      have hCard3 : f.card = 3 := hTrisCard f hf
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      have hf_disk : f ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne, f, hf, Finset.Subset.refl _⟩
      have hf_not_bdry : f ∉ sdBdryVerts K.n tris_D := by
        intro hBdry
        rcases (Finset.mem_filter.mp hBdry).2.2 with ⟨e, he_bdry, hfe⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
        have hle : f.card ≤ e.card := Finset.card_le_card hfe
        omega
      exact Finset.mem_sdiff.mpr ⟨hf_disk, hf_not_bdry⟩

    have hBdryOut : ∀ b ∈ sdBdryVerts K.n tris_D,
        b ∈ combSimplices K \ sdIntVerts K.n tris_D := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb_ne, e, he_bdry, hbe⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f, hf, hef⟩
      have hLen1 : (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 :=
        (hFaces f hf).2
      have hTetEx : ∃ t ∈ K.tets, f ⊆ tetFinset t := by
        rcases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with _ | ⟨t₀, tl⟩
        · simp [hL] at hLen1
        · have ht₀ : t₀ ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
            rw [hL]; exact List.mem_cons_self
          rcases List.mem_filter.mp ht₀ with ⟨ht_mem, hSub⟩
          exact ⟨t₀, ht_mem, of_decide_eq_true hSub⟩
      rcases hTetEx with ⟨t₀, ht₀, hft⟩
      have hb_simp : b ∈ combSimplices K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t₀, ht₀, hbe.trans (hef.trans hft)⟩
      have hb_not_int : b ∉ sdIntVerts K.n tris_D := fun hint => (Finset.mem_sdiff.mp hint).2 hb
      exact Finset.mem_sdiff.mpr ⟨hb_simp, hb_not_int⟩

    have hPairMid : ∀ {a b : Finset (Fin K.n)},
        a ∈ sdIntVerts K.n tris_D →
        b ∈ sdBdryVerts K.n tris_D →
        b ⊆ a → b.card < a.card →
        (a, b) ∈ sdMidpointFinset K tris_D := by
      intro a b ha hb hba hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hBdryOut b hb⟩, Or.inr ?_⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hba, fun hEq => by dsimp only at hEq; rw [hEq] at hlt; omega⟩

    let cycEdge (k : Fin M_D) : Finset (Fin K.n) :=
      {cyc_D[k.val]'k.isLt,
       cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}

    have hSingBdry : ∀ k : Fin M_D, ({cyc_D[k.val]'k.isLt} : Finset (Fin K.n)) ∈ sdBdryVerts K.n tris_D := by
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _,
        cycEdge k, hEdge_cyc k, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩

    have hCycEdgeBdry : ∀ k : Fin M_D, cycEdge k ∈ sdBdryVerts K.n tris_D := by
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, Finset.mem_insert_self _ _⟩,
        cycEdge k, hEdge_cyc k, Finset.Subset.refl _⟩

    have hCycEdgeCard : ∀ k : Fin M_D, (cycEdge k).card = 2 := by
      intro k
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hEdge_cyc k)).1).2.1

    have hFlatLenGe : ∀ {α β : Type} (c : ℕ) (L : List α) (G : α → List β),
        (∀ x ∈ L, c ≤ (G x).length) → c * L.length ≤ (L.flatMap G).length := by
      intro α β c L G hG
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 : c ≤ (G hd).length := hG hd List.mem_cons_self
        have h2 : c * tl.length ≤ (tl.flatMap G).length :=
          ih (fun x hx => hG x (List.mem_cons_of_mem hd hx))
        calc c * (tl.length + 1) = c * tl.length + c := by ring
          _ ≤ (tl.flatMap G).length + (G hd).length := Nat.add_le_add h2 h1
          _ = (G hd).length + (tl.flatMap G).length := Nat.add_comm _ _

    have hFlatPos : ∀ {α β : Type} (L : List α) (G : α → List β),
        (∀ x ∈ L, 0 < (G x).length) → 0 < L.length → 0 < (L.flatMap G).length := by
      intro α β L G hG hL
      have h1 := hFlatLenGe 1 L G (fun x hx => hG x hx)
      omega

    have hFlatHead : ∀ {α β : Type} (L : List α) (G : α → List β)
        (hG : ∀ x ∈ L, 0 < (G x).length) (hL : 0 < L.length),
        (L.flatMap G)[0]'(hFlatPos L G hG hL) =
          (G (L[0]'hL))[0]'(hG (L[0]'hL) (List.getElem_mem hL)) := by
      intro α β L G hG hL
      cases L with
      | nil => simp at hL
      | cons hd tl =>
        simp only [List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (hG hd List.mem_cons_self)]

    have hFlatLast : ∀ {α β : Type} (L : List α) (G : α → List β)
        (hG : ∀ x ∈ L, 0 < (G x).length) (hL : 0 < L.length),
        let tot := (L.flatMap G).length
        have hTot : 0 < tot := hFlatPos L G hG hL
        let lastX := L[L.length - 1]'(by omega)
        have hLastG : 0 < (G lastX).length := hG lastX (List.getElem_mem (by omega))
        (L.flatMap G)[tot - 1]'(by omega) = (G lastX)[(G lastX).length - 1]'(by omega) := by
      intro α β L G hG
      induction L with
      | nil => intro hL; simp at hL
      | cons hd tl ih =>
        intro hL
        cases tl with
        | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
            Nat.sub_self, List.getElem_cons_zero]
        | cons hd2 tl2 =>
          let tl' := hd2 :: tl2
          have htl_pos : 0 < tl'.length := by simp [tl']
          have hG_tl : ∀ x ∈ tl', 0 < (G x).length := fun x hx => hG x (List.mem_cons_of_mem hd hx)
          have hB_pos : 0 < (tl'.flatMap G).length := hFlatPos tl' G hG_tl htl_pos
          have ih_res := ih hG_tl htl_pos
          dsimp only at ih_res ⊢
          change ((G hd) ++ (tl'.flatMap G))[((G hd) ++ (tl'.flatMap G)).length - 1]'(by
              rw [List.length_append]; omega) =
            (G ((hd :: tl')[(hd :: tl').length - 1]'(by simp [tl'])))[(G ((hd :: tl')[(hd :: tl').length - 1]'(by simp [tl']))).length - 1]'(by
              have := hG _ (List.getElem_mem (by simp [tl'] : (hd :: tl').length - 1 < (hd :: tl').length)); omega)
          have hIdxGe : (G hd).length ≤ ((G hd) ++ (tl'.flatMap G)).length - 1 := by
            rw [List.length_append]; omega
          rw [List.getElem_append_right hIdxGe]
          have hSubEq : ((G hd) ++ (tl'.flatMap G)).length - 1 - (G hd).length =
              (tl'.flatMap G).length - 1 := by
            rw [List.length_append]; omega
          have hLastElemEq : (hd :: tl')[(hd :: tl').length - 1]'(by simp [tl']) =
              tl'[tl'.length - 1]'(by omega) := by
            simp [tl']
          have hGetEq : (tl'.flatMap G)[((G hd) ++ (tl'.flatMap G)).length - 1 - (G hd).length]'(by
              rw [hSubEq]; omega) =
              (tl'.flatMap G)[(tl'.flatMap G).length - 1]'(by omega) := by
            simp only [hSubEq]
          rw [hGetEq, ih_res]
          simp only [hLastElemEq]
          rfl

    have hFlatAdj : ∀ {α β : Type} (L : List α) (G : α → List β)
        (hG : ∀ x ∈ L, 0 < (G x).length)
        (r : ℕ) (hr1 : r + 1 < (L.flatMap G).length),
        (∃ (q : ℕ) (hq : q < L.length) (l : ℕ) (hl1 : l + 1 < (G (L[q]'hq)).length),
          (L.flatMap G)[r]'(Nat.lt_of_succ_lt hr1) = (G (L[q]'hq))[l]'(Nat.lt_of_succ_lt hl1) ∧
          (L.flatMap G)[r + 1]'hr1 = (G (L[q]'hq))[l + 1]'hl1) ∨
        (∃ (q : ℕ) (hq1 : q + 1 < L.length),
          let a := L[q]'(Nat.lt_of_succ_lt hq1)
          let b := L[q + 1]'hq1
          have ha : 0 < (G a).length := hG a (List.getElem_mem _)
          have hb : 0 < (G b).length := hG b (List.getElem_mem _)
          (L.flatMap G)[r]'(Nat.lt_of_succ_lt hr1) = (G a)[(G a).length - 1]'(by omega) ∧
          (L.flatMap G)[r + 1]'hr1 = (G b)[0]'hb) := by
      intro α β L G hG
      induction L with
      | nil =>
        intro r hr1; simp at hr1
      | cons hd tl ih =>
        intro r hr1
        simp only [List.flatMap_cons] at hr1 ⊢
        have hG_hd : 0 < (G hd).length := hG hd List.mem_cons_self
        have hG_tl : ∀ x ∈ tl, 0 < (G x).length := fun x hx => hG x (List.mem_cons_of_mem hd hx)
        by_cases hr_in_hd : r + 1 < (G hd).length
        · left
          refine ⟨0, Nat.zero_lt_succ _, r, hr_in_hd, ?_, ?_⟩
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hr_in_hd)]; rfl
          · rw [List.getElem_append_left hr_in_hd]; rfl
        · by_cases hr_seam : r + 1 = (G hd).length
          · right
            have hB_pos : 0 < (tl.flatMap G).length := by
              rw [List.length_append] at hr1; omega
            have htl_pos : 0 < tl.length := by
              cases tl with
              | nil => simp at hB_pos
              | cons _ _ => exact Nat.zero_lt_succ _
            refine ⟨0, Nat.succ_lt_succ htl_pos, ?_, ?_⟩
            · rw [List.getElem_append_left (by omega : r < (G hd).length)]
              have hr_eq : r = (G hd).length - 1 := by omega
              simp only [List.getElem_cons_zero, hr_eq]
            · rw [List.getElem_append_right (by omega : (G hd).length ≤ r + 1)]
              have hSub0 : r + 1 - (G hd).length = 0 := by omega
              have hGet0 : (tl.flatMap G)[r + 1 - (G hd).length]'(by rw [hSub0]; exact hB_pos) =
                  (tl.flatMap G)[0]'hB_pos := by simp only [hSub0]
              rw [hGet0, hFlatHead tl G hG_tl htl_pos]
              rfl
          · have hr_ge : (G hd).length ≤ r := by omega
            have hr'_lt : (r - (G hd).length) + 1 < (tl.flatMap G).length := by
              rw [List.length_append] at hr1; omega
            have hSubSucc : r + 1 - (G hd).length = (r - (G hd).length) + 1 := by omega
            rcases ih hG_tl (r - (G hd).length) hr'_lt with
              ⟨q, hq, l, hl1, hEq1, hEq2⟩ | ⟨q, hq1, hEq1, hEq2⟩
            · left
              refine ⟨q + 1, Nat.succ_lt_succ hq, l, hl1, ?_, ?_⟩
              · rw [List.getElem_append_right hr_ge]
                exact hEq1
              · rw [List.getElem_append_right (by omega : (G hd).length ≤ r + 1)]
                have hGetS : (tl.flatMap G)[r + 1 - (G hd).length]'(by rw [hSubSucc]; exact hr'_lt) =
                    (tl.flatMap G)[(r - (G hd).length) + 1]'hr'_lt := by simp only [hSubSucc]
                rw [hGetS]
                exact hEq2
            · right
              refine ⟨q + 1, Nat.succ_lt_succ hq1, ?_, ?_⟩
              · rw [List.getElem_append_right hr_ge]
                exact hEq1
              · rw [List.getElem_append_right (by omega : (G hd).length ≤ r + 1)]
                have hGetS : (tl.flatMap G)[r + 1 - (G hd).length]'(by rw [hSubSucc]; exact hr'_lt) =
                    (tl.flatMap G)[(r - (G hd).length) + 1]'hr'_lt := by simp only [hSubSucc]
                rw [hGetS]
                exact hEq2

    have hFinRangeGet : ∀ (m q : ℕ) (hq : q < (List.finRange m).length),
        (List.finRange m)[q]'hq = ⟨q, by simpa only [List.length_finRange] using hq⟩ := by
      intro m q hq
      apply Fin.ext
      simp

    let d (k : Fin M_D) : ℕ := (U k).length - 1
    have hd_pos : ∀ k : Fin M_D, 0 < d k := by
      intro k
      have h2 := (hFanK k).1
      dsimp only [d]; omega

    let fanTri (k : Fin M_D) (i : Fin (d k)) : Finset (Fin K.n) :=
      let hi1 : i.val + 1 < (U k).length := by have := i.isLt; dsimp only [d] at this; omega
      {cyc_D[k.val]'k.isLt, (U k)[i.val]'(Nat.lt_of_succ_lt hi1), (U k)[i.val + 1]'hi1}

    have hFanTriMem : ∀ (k : Fin M_D) (i : Fin (d k)), fanTri k i ∈ tris_D := by
      intro k i
      exact (hFanK k).2.2.2.2.2.1 i.val (by have := i.isLt; dsimp only [d] at this; omega)

    let fanChord (k : Fin M_D) (j : ℕ) (hj : j < (U k).length) : Finset (Fin K.n) :=
      {cyc_D[k.val]'k.isLt, (U k)[j]'hj}

    have hSlot0Mid : ∀ (k : Fin M_D) (i : Fin (d k)),
        (fanTri k i, {cyc_D[k.val]'k.isLt}) ∈ sdMidpointFinset K tris_D := by
      intro k i
      refine hPairMid (hTriInt _ (hFanTriMem k i)) (hSingBdry k) ?_ ?_
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · rw [Finset.card_singleton, hTrisCard _ (hFanTriMem k i)]; omega

    have hSlot1IntMid : ∀ (k : Fin M_D) (i : Fin (d k)) (hInt : i.val + 1 < d k),
        let hj : i.val + 1 < (U k).length := by dsimp only [d] at hInt; omega
        (fanChord k (i.val + 1) hj, {cyc_D[k.val]'k.isLt}) ∈ sdMidpointFinset K tris_D := by
      intro k i hInt
      have hj2 : (i.val + 1) + 1 < (U k).length := by dsimp only [d] at hInt; omega
      have hj : i.val + 1 < (U k).length := Nat.lt_of_succ_lt hj2
      have hChordInt : fanChord k (i.val + 1) hj ∈ sdIntVerts K.n tris_D :=
        (hFanK k).2.2.2.2.2.2.2.1 (i.val + 1) hj (Nat.zero_lt_succ _) hj2
      have hNe : cyc_D[k.val]'k.isLt ≠ (U k)[i.val + 1]'hj := fun hEq =>
        (hFanK k).2.2.1 (hEq ▸ List.getElem_mem hj)
      refine hPairMid hChordInt (hSingBdry k) ?_ ?_
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · rw [Finset.card_singleton, Finset.card_pair hNe]; omega

    have hFanTriLastSub : ∀ (k : Fin M_D) (i : Fin (d k)), ¬ (i.val + 1 < d k) →
        cycEdge k ⊆ fanTri k i := by
      intro k i hNotInt
      have hLastEq : (i.val + 1) + 1 = (U k).length := by
        have hi := i.isLt; dsimp only [d] at hi hNotInt; omega
      have hEndVert : (U k)[i.val + 1]'(by omega) =
          cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) :=
        (hFanK k).2.2.2.2.1 (i.val + 1) hLastEq
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxn
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hxn, ← hEndVert]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

    have hSlot1EndMid : ∀ (k : Fin M_D) (i : Fin (d k)) (hNotInt : ¬ (i.val + 1 < d k)),
        (fanTri k i, cycEdge k) ∈ sdMidpointFinset K tris_D := by
      intro k i hNotInt
      refine hPairMid (hTriInt _ (hFanTriMem k i)) (hCycEdgeBdry k)
        (hFanTriLastSub k i hNotInt) ?_
      rw [hCycEdgeCard k, hTrisCard _ (hFanTriMem k i)]; omega

    let vSlot0 (k : Fin M_D) (i : Fin (d k)) : Fin N_S :=
      sliceEquiv K tris_D ⟨(fanTri k i, {cyc_D[k.val]'k.isLt}), hSlot0Mid k i⟩

    let vSlot1 (k : Fin M_D) (i : Fin (d k)) : Fin N_S :=
      if hInt : i.val + 1 < d k then
        sliceEquiv K tris_D ⟨(fanChord k (i.val + 1) (by dsimp only [d] at hInt; omega),
          {cyc_D[k.val]'k.isLt}), hSlot1IntMid k i hInt⟩
      else
        sliceEquiv K tris_D ⟨(fanTri k i, cycEdge k), hSlot1EndMid k i hInt⟩

    let pair2 (k : Fin M_D) (i : Fin (d k)) : List (Fin N_S × ℕ) :=
      [(vSlot0 k i, k.val), (vSlot1 k i, k.val)]

    let B_tagged (k : Fin M_D) : List (Fin N_S × ℕ) :=
      (List.finRange (d k)).flatMap (pair2 k)

    let items : List (Fin N_S × ℕ) :=
      (List.finRange M_D).flatMap B_tagged

    let cyc_S : List (Fin N_S) := items.map Prod.fst
    let τ : ℕ → ℕ := fun r => if hr : r < items.length then (items[r]'hr).2 else M_D

    have hPairPos : ∀ (k : Fin M_D) (i : Fin (d k)), 0 < (pair2 k i).length := fun _ _ => by simp [pair2]
    have hB_len_ge2 : ∀ k : Fin M_D, 2 ≤ (B_tagged k).length := by
      intro k
      have h1 := hFlatLenGe 2 (List.finRange (d k)) (pair2 k) (fun _ _ => by simp [pair2])
      rw [List.length_finRange] at h1
      have hd1 := hd_pos k
      dsimp only [B_tagged]; omega
    have hB_pos : ∀ k : Fin M_D, 0 < (B_tagged k).length := fun k => by have := hB_len_ge2 k; omega
    have hItems_len_ge6 : 6 ≤ items.length := by
      have h1 := hFlatLenGe 2 (List.finRange M_D) B_tagged (fun k _ => hB_len_ge2 k)
      rw [List.length_finRange] at h1
      dsimp only [items]; omega
    have hCycS_len : cyc_S.length = items.length := List.length_map _
    have hCycS_len3 : 3 ≤ cyc_S.length := by omega
    have hItems_pos : 0 < items.length := by omega

    have hB_head : ∀ k : Fin M_D,
        (B_tagged k)[0]'(hB_pos k) = (vSlot0 k ⟨0, hd_pos k⟩, k.val) := by
      intro k
      have hFR_pos : 0 < (List.finRange (d k)).length := by rw [List.length_finRange]; exact hd_pos k
      have h0 := hFlatHead (List.finRange (d k)) (pair2 k) (fun i _ => hPairPos k i) hFR_pos
      dsimp only [B_tagged]
      rw [h0]
      have hIdx : (List.finRange (d k))[0]'hFR_pos = ⟨0, hd_pos k⟩ := hFinRangeGet (d k) 0 hFR_pos
      simp only [hIdx, pair2, List.getElem_cons_zero]

    have hB_last : ∀ k : Fin M_D,
        (B_tagged k)[(B_tagged k).length - 1]'(by have := hB_pos k; omega) =
          (vSlot1 k ⟨d k - 1, by have := hd_pos k; omega⟩, k.val) := by
      intro k
      have hFR_pos : 0 < (List.finRange (d k)).length := by rw [List.length_finRange]; exact hd_pos k
      have hL := hFlatLast (List.finRange (d k)) (pair2 k) (fun i _ => hPairPos k i) hFR_pos
      dsimp only [B_tagged] at hL ⊢
      rw [hL]
      have hIdx : (List.finRange (d k))[(List.finRange (d k)).length - 1]'(by omega) =
          ⟨d k - 1, by have := hd_pos k; omega⟩ := by
        rw [hFinRangeGet]
        simp only [List.length_finRange]
      simp only [hIdx, pair2, List.length_cons]
      rfl

    have hTau0 : τ 0 = 0 := by
      dsimp only [τ]
      rw [dif_pos hItems_pos]
      have hFR_pos : 0 < (List.finRange M_D).length := by rw [List.length_finRange]; exact hM_pos
      have h0 := hFlatHead (List.finRange M_D) B_tagged (fun k _ => hB_pos k) hFR_pos
      dsimp only [items]
      rw [h0]
      have hIdx : (List.finRange M_D)[0]'hFR_pos = ⟨0, hM_pos⟩ := hFinRangeGet M_D 0 hFR_pos
      simp only [hIdx]
      rw [hB_head ⟨0, hM_pos⟩]

    have hTauEnd : τ cyc_S.length = M_D := by
      dsimp only [τ]
      rw [hCycS_len, dif_neg (Nat.lt_irrefl _)]

    have hPairOf : ∀ (k : Fin M_D) (i : Fin (d k)),
        ((sliceEquiv K tris_D).symm (vSlot0 k i)).val.1.card = 3 ∧
        ((sliceEquiv K tris_D).symm (vSlot0 k i)).val.2.card = 1 := by
      intro k i
      dsimp only [vSlot0]
      rw [Equiv.symm_apply_apply]
      exact ⟨hTrisCard _ (hFanTriMem k i), Finset.card_singleton _⟩

    have hCardSlot1 : ∀ (k : Fin M_D) (i : Fin (d k)),
        (((sliceEquiv K tris_D).symm (vSlot1 k i)).val.1.card = 2 ∧
         ((sliceEquiv K tris_D).symm (vSlot1 k i)).val.2.card = 1) ∨
        (((sliceEquiv K tris_D).symm (vSlot1 k i)).val.1.card = 3 ∧
         ((sliceEquiv K tris_D).symm (vSlot1 k i)).val.2.card = 2) := by
      intro k i
      dsimp only [vSlot1]
      split_ifs with hInt
      · left
        rw [Equiv.symm_apply_apply]
        have hj : i.val + 1 < (U k).length := by dsimp only [d] at hInt; omega
        have hNe : cyc_D[k.val]'k.isLt ≠ (U k)[i.val + 1]'hj := fun hEq =>
          (hFanK k).2.2.1 (hEq ▸ List.getElem_mem hj)
        exact ⟨Finset.card_pair hNe, Finset.card_singleton _⟩
      · right
        rw [Equiv.symm_apply_apply]
        exact ⟨hTrisCard _ (hFanTriMem k i), hCycEdgeCard k⟩

    have hSlot0_ne_Slot1 : ∀ (k₁ k₂ : Fin M_D) (i₁ : Fin (d k₁)) (i₂ : Fin (d k₂)),
        vSlot0 k₁ i₁ ≠ vSlot1 k₂ i₂ := by
      intro k₁ k₂ i₁ i₂ hEq
      have hSymm : (sliceEquiv K tris_D).symm (vSlot0 k₁ i₁) =
          (sliceEquiv K tris_D).symm (vSlot1 k₂ i₂) := congrArg _ hEq
      have h0 := hPairOf k₁ i₁
      rcases hCardSlot1 k₂ i₂ with h1 | h2 <;> rw [hSymm] at h0 <;> omega

    have hSlot0_inj : ∀ (k₁ k₂ : Fin M_D) (i₁ : Fin (d k₁)) (i₂ : Fin (d k₂)),
        vSlot0 k₁ i₁ = vSlot0 k₂ i₂ →
        (@Sigma.mk (Fin M_D) (fun k => Fin (d k)) k₁ i₁ =
         @Sigma.mk (Fin M_D) (fun k => Fin (d k)) k₂ i₂) := by
      intro k₁ k₂ i₁ i₂ hEq
      have hVal : ((sliceEquiv K tris_D).symm (vSlot0 k₁ i₁)).val =
          ((sliceEquiv K tris_D).symm (vSlot0 k₂ i₂)).val :=
        congrArg Subtype.val (congrArg (sliceEquiv K tris_D).symm hEq)
      dsimp only [vSlot0] at hVal
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hVal
      have hbEq : ({cyc_D[k₁.val]'k₁.isLt} : Finset (Fin K.n)) = {cyc_D[k₂.val]'k₂.isLt} :=
        congrArg Prod.snd hVal
      have hvEq : cyc_D[k₁.val]'k₁.isLt = cyc_D[k₂.val]'k₂.isLt :=
        Finset.singleton_injective hbEq
      have hkEq : k₁ = k₂ := Fin.ext ((hNodup_cyc.getElem_inj_iff).mp hvEq)
      subst hkEq
      have haEq : fanTri k₁ i₁ = fanTri k₁ i₂ := congrArg Prod.fst hVal
      have hvk_not_U : cyc_D[k₁.val]'k₁.isLt ∉ U k₁ := (hFanK k₁).2.2.1
      have hErase : ∀ i : Fin (d k₁),
          (fanTri k₁ i).erase (cyc_D[k₁.val]'k₁.isLt) =
            {(U k₁)[i.val]'(by have := i.isLt; dsimp only [d] at this; omega),
             (U k₁)[i.val + 1]'(by have := i.isLt; dsimp only [d] at this; omega)} := by
        intro i
        dsimp only [fanTri]
        refine Finset.erase_insert ?_
        intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hvk_not_U (h1 ▸ List.getElem_mem _)
        · exact hvk_not_U ((Finset.mem_singleton.mp h2) ▸ List.getElem_mem _)
      have hPairEq :
          ({(U k₁)[i₁.val]'(by have := i₁.isLt; dsimp only [d] at this; omega),
            (U k₁)[i₁.val + 1]'(by have := i₁.isLt; dsimp only [d] at this; omega)} : Finset (Fin K.n)) =
          {(U k₁)[i₂.val]'(by have := i₂.isLt; dsimp only [d] at this; omega),
           (U k₁)[i₂.val + 1]'(by have := i₂.isLt; dsimp only [d] at this; omega)} := by
        rw [← hErase i₁, ← hErase i₂, haEq]
      have hUnodup : (U k₁).Nodup := (hFanK k₁).2.1
      have hm1 : (U k₁)[i₁.val]'(by have := i₁.isLt; dsimp only [d] at this; omega) ∈
          ({(U k₁)[i₂.val]'(by have := i₂.isLt; dsimp only [d] at this; omega),
            (U k₁)[i₂.val + 1]'(by have := i₂.isLt; dsimp only [d] at this; omega)} : Finset (Fin K.n)) := by
        rw [← hPairEq]; exact Finset.mem_insert_self _ _
      have hm2 : (U k₁)[i₁.val + 1]'(by have := i₁.isLt; dsimp only [d] at this; omega) ∈
          ({(U k₁)[i₂.val]'(by have := i₂.isLt; dsimp only [d] at this; omega),
            (U k₁)[i₂.val + 1]'(by have := i₂.isLt; dsimp only [d] at this; omega)} : Finset (Fin K.n)) := by
        rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, hUnodup.getElem_inj_iff] at hm1 hm2
      have hi_val : i₁.val = i₂.val := by omega
      have hi_eq : i₁ = i₂ := Fin.ext hi_val
      subst hi_eq
      rfl

    have hSlot1_inj : ∀ (k₁ k₂ : Fin M_D) (i₁ : Fin (d k₁)) (i₂ : Fin (d k₂)),
        vSlot1 k₁ i₁ = vSlot1 k₂ i₂ →
        (@Sigma.mk (Fin M_D) (fun k => Fin (d k)) k₁ i₁ =
         @Sigma.mk (Fin M_D) (fun k => Fin (d k)) k₂ i₂) := by
      intro k₁ k₂ i₁ i₂ hEq
      have hVal : ((sliceEquiv K tris_D).symm (vSlot1 k₁ i₁)).val =
          ((sliceEquiv K tris_D).symm (vSlot1 k₂ i₂)).val :=
        congrArg Subtype.val (congrArg (sliceEquiv K tris_D).symm hEq)
      dsimp only [vSlot1] at hVal
      split_ifs at hVal with hInt₁ hInt₂ hInt₂
      · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hVal
        have hbEq : ({cyc_D[k₁.val]'k₁.isLt} : Finset (Fin K.n)) = {cyc_D[k₂.val]'k₂.isLt} :=
          congrArg Prod.snd hVal
        have hkEq : k₁ = k₂ :=
          Fin.ext ((hNodup_cyc.getElem_inj_iff).mp (Finset.singleton_injective hbEq))
        subst hkEq
        have haEq := congrArg Prod.fst hVal
        dsimp only [fanChord] at haEq
        have hvk_not_U : cyc_D[k₁.val]'k₁.isLt ∉ U k₁ := (hFanK k₁).2.2.1
        have hErase1 : ({cyc_D[k₁.val]'k₁.isLt,
            (U k₁)[i₁.val + 1]'(by dsimp only [d] at hInt₁; omega)} : Finset (Fin K.n)).erase
              (cyc_D[k₁.val]'k₁.isLt) =
            {(U k₁)[i₁.val + 1]'(by dsimp only [d] at hInt₁; omega)} :=
          Finset.erase_insert (fun hm => hvk_not_U ((Finset.mem_singleton.mp hm) ▸ List.getElem_mem _))
        have hErase2 : ({cyc_D[k₁.val]'k₁.isLt,
            (U k₁)[i₂.val + 1]'(by dsimp only [d] at hInt₂; omega)} : Finset (Fin K.n)).erase
              (cyc_D[k₁.val]'k₁.isLt) =
            {(U k₁)[i₂.val + 1]'(by dsimp only [d] at hInt₂; omega)} :=
          Finset.erase_insert (fun hm => hvk_not_U ((Finset.mem_singleton.mp hm) ▸ List.getElem_mem _))
        have hSingEq : ({(U k₁)[i₁.val + 1]'(by dsimp only [d] at hInt₁; omega)} : Finset (Fin K.n)) =
            {(U k₁)[i₂.val + 1]'(by dsimp only [d] at hInt₂; omega)} := by
          rw [← hErase1, ← hErase2, haEq]
        have hUnodup : (U k₁).Nodup := (hFanK k₁).2.1
        have hIdxEq := (hUnodup.getElem_inj_iff).mp (Finset.singleton_injective hSingEq)
        have hi_eq : i₁ = i₂ := Fin.ext (by omega)
        subst hi_eq
        rfl
      · exfalso
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hVal
        have hbCard : ({cyc_D[k₁.val]'k₁.isLt} : Finset (Fin K.n)).card = (cycEdge k₂).card :=
          congrArg Finset.card (congrArg Prod.snd hVal)
        rw [Finset.card_singleton, hCycEdgeCard k₂] at hbCard
        omega
      · exfalso
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hVal
        have hbCard : (cycEdge k₁).card = ({cyc_D[k₂.val]'k₂.isLt} : Finset (Fin K.n)).card :=
          congrArg Finset.card (congrArg Prod.snd hVal)
        rw [hCycEdgeCard k₁, Finset.card_singleton] at hbCard
        omega
      · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hVal
        have hkEq : k₁ = k₂ := hEdgeInj k₁ k₂ (congrArg Prod.snd hVal)
        subst hkEq
        have hi_eq : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
        subst hi_eq
        rfl

    have hCycS_nodup : cyc_S.Nodup := by
      let pairVerts (k : Fin M_D) (i : Fin (d k)) : List (Fin N_S) := [vSlot0 k i, vSlot1 k i]
      let B_verts (k : Fin M_D) : List (Fin N_S) := (List.finRange (d k)).flatMap (pairVerts k)
      have hEqCyc : cyc_S = (List.finRange M_D).flatMap B_verts := by
        dsimp only [cyc_S, items, B_tagged, B_verts, pair2, pairVerts]
        rw [List.map_flatMap]
        congr 1; funext k
        rw [List.map_flatMap]
        rfl
      have hMemB : ∀ (k : Fin M_D) (x : Fin N_S), x ∈ B_verts k ↔
          ∃ i : Fin (d k), x = vSlot0 k i ∨ x = vSlot1 k i := by
        intro k x
        dsimp only [B_verts, pairVerts]
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨i, _, hx⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          exact ⟨i, hx⟩
        · rintro ⟨i, hx⟩
          exact ⟨i, List.mem_finRange i, by simpa using hx⟩
      rw [hEqCyc, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        dsimp only [B_verts]
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i _
          dsimp only [pairVerts]
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
            not_false_eq_true, and_true]
          exact hSlot0_ne_Slot1 k k i i
        · refine (List.nodup_finRange (d k)).imp ?_
          intro i₁ i₂ hne x hx₁ hx₂
          simp only [pairVerts, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with hEq | hEq
          · exact hne (eq_of_heq (Sigma.mk.inj (hSlot0_inj k k i₁ i₂ hEq)).2)
          · exact hSlot0_ne_Slot1 k k i₁ i₂ hEq
          · exact hSlot0_ne_Slot1 k k i₂ i₁ hEq.symm
          · exact hne (eq_of_heq (Sigma.mk.inj (hSlot1_inj k k i₁ i₂ hEq)).2)
      · refine (List.nodup_finRange M_D).imp ?_
        intro k₁ k₂ hne x hx₁ hx₂
        rcases (hMemB k₁ x).mp hx₁ with ⟨i₁, rfl | rfl⟩ <;>
        rcases (hMemB k₂ _).mp hx₂ with ⟨i₂, hEq | hEq⟩
        · exact hne (Sigma.mk.inj (hSlot0_inj k₁ k₂ i₁ i₂ hEq)).1
        · exact hSlot0_ne_Slot1 k₁ k₂ i₁ i₂ hEq
        · exact hSlot0_ne_Slot1 k₂ k₁ i₂ i₁ hEq.symm
        · exact hne (Sigma.mk.inj (hSlot1_inj k₁ k₂ i₁ i₂ hEq)).1

    have hSuccPrev : ∀ k : Fin M_D,
        (((k.val + 1) % M_D + M_D - 1) % M_D) = k.val := by
      intro k
      by_cases hk1 : k.val + 1 < M_D
      · rw [Nat.mod_eq_of_lt hk1]
        have h1 : k.val + 1 + M_D - 1 = k.val + M_D := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have hk_eq : k.val + 1 = M_D := by omega
        rw [hk_eq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega

    have hSeamTri : ∀ (k k' : Fin M_D), k'.val = (k.val + 1) % M_D →
        fanTri k' ⟨0, hd_pos k'⟩ = fanTri k ⟨d k - 1, by have := hd_pos k; omega⟩ := by
      intro k k' hk'
      have hU0_eq : (U k')[0]'(by have := (hFanK k').1; omega) = cyc_D[k.val]'k.isLt := by
        rw [(hFanK k').2.2.2.1 (by have := (hFanK k').1; omega)]
        have hIdx : (k'.val + cyc_D.length - 1) % cyc_D.length = k.val := by
          change (k'.val + M_D - 1) % M_D = k.val
          rw [hk']; exact hSuccPrev k
        simp_rw [hIdx]
      have hEdgeSub : cycEdge k ⊆ fanTri k' ⟨0, hd_pos k'⟩ := by
        intro x hx
        dsimp only [fanTri]
        rcases Finset.mem_insert.mp hx with rfl | hxn
        · rw [← hU0_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.mp hxn]
          have hVert : cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              cyc_D[k'.val]'k'.isLt := by simp only [← hk']
          rw [hVert]
          exact Finset.mem_insert_self _ _
      have hLast2 : (d k - 1) + 2 = (U k).length := by
        have := (hFanK k).1; dsimp only [d]; omega
      exact (hFanK k).2.2.2.2.2.2.2.2.2 (fanTri k' ⟨0, hd_pos k'⟩)
        (hFanTriMem k' ⟨0, hd_pos k'⟩) hEdgeSub (d k - 1) hLast2

    have hStepAll : ∀ (r : ℕ) (hr : r < cyc_S.length),
        let r1 : ℕ := (r + 1) % cyc_S.length
        have hr1 : r1 < cyc_S.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
        ({cyc_S[r]'hr, cyc_S[r1]'hr1} : Finset (Fin N_S)) ∈
          surf2BdryEdges N_S (sliceTris K tris_D) ∧
        ∃ hk : τ r < M_D,
          let k : ℕ := τ r
          ∃ f_star ∈ tris_D,
            cyc_D[k]'hk ∈ f_star ∧
            sliceIota K tris_D (simpBarycenter N_S {cyc_S[r]'hr}) ∈ simplexCarrier K.n f_star ∧
            sliceIota K tris_D (simpBarycenter N_S {cyc_S[r1]'hr1}) ∈ simplexCarrier K.n f_star ∧
            (τ (r + 1) = k ∨
              (τ (r + 1) = k + 1 ∧
                cyc_D[(k + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∈ f_star)) := by
      intro r hr
      have hr_items : r < items.length := by rwa [← hCycS_len]
      by_cases hr1_lt : r + 1 < items.length
      · have hr1_mod : (r + 1) % cyc_S.length = r + 1 := by
          rw [hCycS_len]; exact Nat.mod_eq_of_lt hr1_lt
        have hCycR : cyc_S[r]'hr = (items[r]'hr_items).1 := List.getElem_map _
        have hCycR1 : cyc_S[(r + 1) % cyc_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
            (items[r + 1]'hr1_lt).1 := by
          simp_rw [hr1_mod]
          exact List.getElem_map _
        have hTauR : τ r = (items[r]'hr_items).2 := dif_pos hr_items
        have hTauR1 : τ (r + 1) = (items[r + 1]'hr1_lt).2 := dif_pos hr1_lt
        rcases hFlatAdj (List.finRange M_D) B_tagged (fun k _ => hB_pos k) r hr1_lt with
          ⟨q, hq, l, hl1, hItemR, hItemR1⟩ | ⟨q, hq1, hItemR, hItemR1⟩
        · let k : Fin M_D := ⟨q, by simpa only [List.length_finRange] using hq⟩
          have hFRq : (List.finRange M_D)[q]'hq = k := hFinRangeGet M_D q hq
          have hl1' : l + 1 < (B_tagged k).length := by simpa only [hFRq] using hl1
          have hItemR' : items[r]'hr_items = (B_tagged k)[l]'(Nat.lt_of_succ_lt hl1') := by
            dsimp only [items]; rw [hItemR]; simp only [hFRq]
          have hItemR1' : items[r + 1]'hr1_lt = (B_tagged k)[l + 1]'hl1' := by
            dsimp only [items]; rw [hItemR1]; simp only [hFRq]
          rcases hFlatAdj (List.finRange (d k)) (pair2 k) (fun i _ => hPairPos k i) l hl1' with
            ⟨p, hp, m, hm1, hBR, hBR1⟩ | ⟨p, hp1, hBR, hBR1⟩
          · let i : Fin (d k) := ⟨p, by simpa only [List.length_finRange] using hp⟩
            have hFRp : (List.finRange (d k))[p]'hp = i := hFinRangeGet (d k) p hp
            have hm0 : m = 0 := by
              have hLen2 : (pair2 k ((List.finRange (d k))[p]'hp)).length = 2 := rfl
              omega
            subst hm0
            have hValR : items[r]'hr_items = (vSlot0 k i, k.val) := by
              rw [hItemR']; dsimp only [B_tagged]; rw [hBR]; simp only [hFRp, pair2, List.getElem_cons_zero]
            have hValR1 : items[r + 1]'hr1_lt = (vSlot1 k i, k.val) := by
              rw [hItemR1']; dsimp only [B_tagged]; rw [hBR1]
              simp only [hFRp, pair2, List.getElem_cons_succ, List.getElem_cons_zero]
            have htr : τ r = k.val := by rw [hTauR, hValR]
            have htr1 : τ (r + 1) = k.val := by rw [hTauR1, hValR1]
            let v_k : Fin K.n := cyc_D[k.val]'k.isLt
            let f_star : Finset (Fin K.n) := fanTri k i
            have hf_mem : f_star ∈ tris_D := hFanTriMem k i
            have hvk_f : v_k ∈ f_star := Finset.mem_insert_self _ _
            by_cases hInt : i.val + 1 < d k
            · have hv1_eq : vSlot1 k i = sliceEquiv K tris_D
                  ⟨(fanChord k (i.val + 1) (by dsimp only [d] at hInt; omega), {v_k}),
                    hSlot1IntMid k i hInt⟩ := dif_pos hInt
              let hj : i.val + 1 < (U k).length := by dsimp only [d] at hInt; omega
              let σ₁ : Finset (Fin K.n) := fanChord k (i.val + 1) hj
              have hNe : v_k ≠ (U k)[i.val + 1]'hj := by
                intro hEq
                dsimp only [v_k] at hEq
                exact (hFanK k).2.2.1 (hEq ▸ List.getElem_mem hj)
              have hσ₁_card : σ₁.card = 2 := Finset.card_pair hNe
              have hσ₁_int : σ₁ ∈ sdIntVerts K.n tris_D :=
                (hFanK k).2.2.2.2.2.2.2.1 (i.val + 1) hj (Nat.zero_lt_succ _)
                  (by dsimp only [d] at hInt; omega)
              have hσ₁_sub : σ₁ ⊆ f_star := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxu
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hxu]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              refine ⟨?_, ?_⟩
              · rw [hCycR, hCycR1, hValR, hValR1, hv1_eq, hSpec.2]
                refine ⟨{v_k}, σ₁, f_star, hf_mem, hSingBdry k, Finset.card_singleton _, hσ₁_card,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                      fun hE => by have := congrArg Finset.card hE; rw [Finset.card_singleton, hσ₁_card] at this; omega⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨hσ₁_sub, fun hE => by have := congrArg Finset.card hE; rw [hσ₁_card, hTrisCard _ hf_mem] at this; omega⟩,
                  Or.inr ⟨hSlot1IntMid k i hInt, hSlot0Mid k i, hσ₁_int, Finset.pair_comm _ _⟩⟩
              · refine ⟨by rw [htr]; exact k.isLt, f_star, hf_mem, ?_, ?_, ?_, Or.inl (by rw [htr, htr1])⟩
                · simp only [htr]; exact hvk_f
                · rw [hCycR, hValR]
                  exact hMkVertCarrier (hSlot0Mid k i) ⟨v_k, hvk_f⟩ (Finset.singleton_nonempty _)
                    (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hvk_f)
                · rw [hCycR1, hValR1, hv1_eq]
                  exact hMkVertCarrier (hSlot1IntMid k i hInt)
                    ⟨v_k, Finset.mem_insert_self _ _⟩ (Finset.singleton_nonempty _)
                    hσ₁_sub (Finset.singleton_subset_iff.mpr hvk_f)
            · have hv1_eq : vSlot1 k i = sliceEquiv K tris_D
                  ⟨(f_star, cycEdge k), hSlot1EndMid k i hInt⟩ := dif_neg hInt
              have hEdgeSub : cycEdge k ⊆ f_star := hFanTriLastSub k i hInt
              refine ⟨?_, ?_⟩
              · rw [hCycR, hCycR1, hValR, hValR1, hv1_eq, hSpec.2]
                refine ⟨{v_k}, cycEdge k, f_star, hf_mem, hSingBdry k, Finset.card_singleton _,
                  hCycEdgeCard k,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                      fun hE => by have := congrArg Finset.card hE; rw [Finset.card_singleton, hCycEdgeCard k] at this; omega⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨hEdgeSub, fun hE => by have := congrArg Finset.card hE; rw [hCycEdgeCard k, hTrisCard _ hf_mem] at this; omega⟩,
                  Or.inl ⟨hSlot0Mid k i, hSlot1EndMid k i hInt, hCycEdgeBdry k, rfl⟩⟩
              · refine ⟨by rw [htr]; exact k.isLt, f_star, hf_mem, ?_, ?_, ?_, Or.inl (by rw [htr, htr1])⟩
                · simp only [htr]; exact hvk_f
                · rw [hCycR, hValR]
                  exact hMkVertCarrier (hSlot0Mid k i) ⟨v_k, hvk_f⟩ (Finset.singleton_nonempty _)
                    (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hvk_f)
                · rw [hCycR1, hValR1, hv1_eq]
                  exact hMkVertCarrier (hSlot1EndMid k i hInt) ⟨v_k, hvk_f⟩
                    ⟨v_k, Finset.mem_insert_self _ _⟩ (Finset.Subset.refl _) hEdgeSub
          · have hp1_dk : p + 1 < d k := by simpa only [List.length_finRange] using hp1
            let i : Fin (d k) := ⟨p, Nat.lt_of_succ_lt hp1_dk⟩
            let i1 : Fin (d k) := ⟨p + 1, hp1_dk⟩
            have hFRp : (List.finRange (d k))[p]'(Nat.lt_of_succ_lt hp1) = i :=
              hFinRangeGet (d k) p (Nat.lt_of_succ_lt hp1)
            have hFRp1 : (List.finRange (d k))[p + 1]'hp1 = i1 := hFinRangeGet (d k) (p + 1) hp1
            have hValR : items[r]'hr_items = (vSlot1 k i, k.val) := by
              rw [hItemR']; dsimp only [B_tagged]; rw [hBR]
              simp only [hFRp, pair2, List.length_cons]
              rfl
            have hValR1 : items[r + 1]'hr1_lt = (vSlot0 k i1, k.val) := by
              rw [hItemR1']; dsimp only [B_tagged]; rw [hBR1]
              simp only [hFRp1, pair2, List.getElem_cons_zero]
            have htr : τ r = k.val := by rw [hTauR, hValR]
            have htr1 : τ (r + 1) = k.val := by rw [hTauR1, hValR1]
            have hInt : i.val + 1 < d k := hp1_dk
            have hv1_eq : vSlot1 k i = sliceEquiv K tris_D
                ⟨(fanChord k (i.val + 1) (by dsimp only [d] at hInt; omega),
                  {cyc_D[k.val]'k.isLt}), hSlot1IntMid k i hInt⟩ := dif_pos hInt
            let v_k : Fin K.n := cyc_D[k.val]'k.isLt
            let hj : i.val + 1 < (U k).length := by dsimp only [d] at hInt; omega
            let σ₁ : Finset (Fin K.n) := fanChord k (i.val + 1) hj
            let f_star : Finset (Fin K.n) := fanTri k i1
            have hf_mem : f_star ∈ tris_D := hFanTriMem k i1
            have hvk_f : v_k ∈ f_star := Finset.mem_insert_self _ _
            have hNe : v_k ≠ (U k)[i.val + 1]'hj := by
              intro hEq
              dsimp only [v_k] at hEq
              exact (hFanK k).2.2.1 (hEq ▸ List.getElem_mem hj)
            have hσ₁_card : σ₁.card = 2 := Finset.card_pair hNe
            have hσ₁_int : σ₁ ∈ sdIntVerts K.n tris_D :=
              (hFanK k).2.2.2.2.2.2.2.1 (i.val + 1) hj (Nat.zero_lt_succ _)
                (by dsimp only [d] at hInt; omega)
            have hσ₁_sub : σ₁ ⊆ f_star := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxu
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hxu]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            refine ⟨?_, ?_⟩
            · rw [hCycR, hCycR1, hValR, hValR1, hv1_eq, hSpec.2]
              refine ⟨{v_k}, σ₁, f_star, hf_mem, hSingBdry k, Finset.card_singleton _, hσ₁_card,
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                    fun hE => by have := congrArg Finset.card hE; rw [Finset.card_singleton, hσ₁_card] at this; omega⟩,
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨hσ₁_sub, fun hE => by have := congrArg Finset.card hE; rw [hσ₁_card, hTrisCard _ hf_mem] at this; omega⟩,
                Or.inr ⟨hSlot1IntMid k i hInt, hSlot0Mid k i1, hσ₁_int, rfl⟩⟩
            · refine ⟨by rw [htr]; exact k.isLt, f_star, hf_mem, ?_, ?_, ?_, Or.inl (by rw [htr, htr1])⟩
              · simp only [htr]; exact hvk_f
              · rw [hCycR, hValR, hv1_eq]
                exact hMkVertCarrier (hSlot1IntMid k i hInt)
                  ⟨v_k, Finset.mem_insert_self _ _⟩ (Finset.singleton_nonempty _)
                  hσ₁_sub (Finset.singleton_subset_iff.mpr hvk_f)
              · rw [hCycR1, hValR1]
                exact hMkVertCarrier (hSlot0Mid k i1) ⟨v_k, hvk_f⟩ (Finset.singleton_nonempty _)
                  (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hvk_f)
        · have hq1_M : q + 1 < M_D := by simpa only [List.length_finRange] using hq1
          let k : Fin M_D := ⟨q, Nat.lt_of_succ_lt hq1_M⟩
          let k1 : Fin M_D := ⟨q + 1, hq1_M⟩
          have hFRq : (List.finRange M_D)[q]'(Nat.lt_of_succ_lt hq1) = k :=
            hFinRangeGet M_D q (Nat.lt_of_succ_lt hq1)
          have hFRq1 : (List.finRange M_D)[q + 1]'hq1 = k1 := hFinRangeGet M_D (q + 1) hq1
          let i_end : Fin (d k) := ⟨d k - 1, by have := hd_pos k; omega⟩
          have hNotInt : ¬ (i_end.val + 1 < d k) := by dsimp only [i_end]; omega
          have hValR : items[r]'hr_items = (vSlot1 k i_end, k.val) := by
            dsimp only [items]; rw [hItemR]; simp only [hFRq]; exact hB_last k
          have hValR1 : items[r + 1]'hr1_lt = (vSlot0 k1 ⟨0, hd_pos k1⟩, k1.val) := by
            dsimp only [items]; rw [hItemR1]; simp only [hFRq1]; exact hB_head k1
          have htr : τ r = q := by rw [hTauR, hValR]
          have htr1 : τ (r + 1) = q + 1 := by rw [hTauR1, hValR1]
          have hk1_mod : k1.val = (k.val + 1) % M_D := (Nat.mod_eq_of_lt hq1_M).symm
          have hTriEq : fanTri k1 ⟨0, hd_pos k1⟩ = fanTri k i_end := hSeamTri k k1 hk1_mod
          let f_star : Finset (Fin K.n) := fanTri k i_end
          have hf_mem : f_star ∈ tris_D := hFanTriMem k i_end
          have hv1_eq : vSlot1 k i_end =
              sliceEquiv K tris_D ⟨(f_star, cycEdge k), hSlot1EndMid k i_end hNotInt⟩ :=
            dif_neg hNotInt
          have hMidNext : (f_star, {cyc_D[k1.val]'k1.isLt}) ∈ sdMidpointFinset K tris_D := by
            dsimp only [f_star]; rw [← hTriEq]; exact hSlot0Mid k1 ⟨0, hd_pos k1⟩
          have hv0_next_eq : vSlot0 k1 ⟨0, hd_pos k1⟩ =
              sliceEquiv K tris_D ⟨(f_star, {cyc_D[k1.val]'k1.isLt}), hMidNext⟩ := by
            dsimp only [vSlot0]
            exact congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hTriEq rfl))
          have hEdgeSub : cycEdge k ⊆ f_star := hFanTriLastSub k i_end hNotInt
          have hvk1_in_edge : cyc_D[k1.val]'k1.isLt ∈ cycEdge k := by
            dsimp only [cycEdge]
            have hV : cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                cyc_D[k1.val]'k1.isLt := by simp only [← hk1_mod]
            rw [hV]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          refine ⟨?_, ?_⟩
          · rw [hCycR, hCycR1, hValR, hValR1, hv1_eq, hv0_next_eq, hSpec.2]
            refine ⟨{cyc_D[k1.val]'k1.isLt}, cycEdge k, f_star, hf_mem, hSingBdry k1,
              Finset.card_singleton _, hCycEdgeCard k,
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr hvk1_in_edge,
                  fun hE => by have := congrArg Finset.card hE; rw [Finset.card_singleton, hCycEdgeCard k] at this; omega⟩,
              Finset.ssubset_iff_subset_ne.mpr
                ⟨hEdgeSub, fun hE => by have := congrArg Finset.card hE; rw [hCycEdgeCard k, hTrisCard _ hf_mem] at this; omega⟩,
              Or.inl ⟨hMidNext, hSlot1EndMid k i_end hNotInt, hCycEdgeBdry k, Finset.pair_comm _ _⟩⟩
          · refine ⟨by rw [htr]; exact k.isLt, f_star, hf_mem, ?_, ?_, ?_, Or.inr ⟨by rw [htr, htr1], ?_⟩⟩
            · simp only [htr]; exact hEdgeSub (Finset.mem_insert_self _ _)
            · rw [hCycR, hValR, hv1_eq]
              exact hMkVertCarrier (hSlot1EndMid k i_end hNotInt)
                ⟨_, hEdgeSub (Finset.mem_insert_self _ _)⟩ ⟨_, Finset.mem_insert_self _ _⟩
                (Finset.Subset.refl _) hEdgeSub
            · rw [hCycR1, hValR1, hv0_next_eq]
              exact hMkVertCarrier hMidNext
                ⟨_, hEdgeSub (Finset.mem_insert_self _ _)⟩ (Finset.singleton_nonempty _)
                (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr (hEdgeSub hvk1_in_edge))
            · simp only [htr]
              exact hEdgeSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hr_eq : r = items.length - 1 := by omega
        have hr1_eq_len : r + 1 = cyc_S.length := by omega
        have hr1_mod : (r + 1) % cyc_S.length = 0 := by rw [hr1_eq_len, Nat.mod_self]
        let k_last : Fin M_D := ⟨M_D - 1, by omega⟩
        let k0 : Fin M_D := ⟨0, hM_pos⟩
        let i_end : Fin (d k_last) := ⟨d k_last - 1, by have := hd_pos k_last; omega⟩
        have hNotInt : ¬ (i_end.val + 1 < d k_last) := by dsimp only [i_end]; omega
        have hFR_pos : 0 < (List.finRange M_D).length := by rw [List.length_finRange]; exact hM_pos
        have hValR : items[r]'hr_items = (vSlot1 k_last i_end, k_last.val) := by
          have hL := hFlatLast (List.finRange M_D) B_tagged (fun k _ => hB_pos k) hFR_pos
          dsimp only at hL
          have hGetEq : items[r]'hr_items =
              ((List.finRange M_D).flatMap B_tagged)[((List.finRange M_D).flatMap B_tagged).length - 1]'(by
                change items.length - 1 < items.length; omega) := by
            dsimp only [items]
            simp_rw [hr_eq]
            rfl
          rw [hGetEq, hL]
          have hIdx : (List.finRange M_D)[(List.finRange M_D).length - 1]'(by omega) = k_last := by
            rw [hFinRangeGet]; simp only [List.length_finRange, k_last]
          simp only [hIdx]
          exact hB_last k_last
        have hVal0 : items[0]'hItems_pos = (vSlot0 k0 ⟨0, hd_pos k0⟩, 0) := by
          have h0 := hFlatHead (List.finRange M_D) B_tagged (fun k _ => hB_pos k) hFR_pos
          dsimp only [items]
          rw [h0]
          have hIdx : (List.finRange M_D)[0]'hFR_pos = k0 := hFinRangeGet M_D 0 hFR_pos
          simp only [hIdx]
          exact hB_head k0
        have hCycR : cyc_S[r]'hr = (items[r]'hr_items).1 := List.getElem_map _
        have hCycR1 : cyc_S[(r + 1) % cyc_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
            (items[0]'hItems_pos).1 := by
          simp_rw [hr1_mod]
          exact List.getElem_map _
        have htr : τ r = M_D - 1 := by dsimp only [τ]; rw [dif_pos hr_items, hValR]
        have htr1 : τ (r + 1) = M_D := by rw [hr1_eq_len, hTauEnd]
        have hk0_mod : k0.val = (k_last.val + 1) % M_D := by
          dsimp only [k0, k_last]
          rw [show M_D - 1 + 1 = M_D from by omega, Nat.mod_self]
        have hTriEq : fanTri k0 ⟨0, hd_pos k0⟩ = fanTri k_last i_end := hSeamTri k_last k0 hk0_mod
        let f_star : Finset (Fin K.n) := fanTri k_last i_end
        have hf_mem : f_star ∈ tris_D := hFanTriMem k_last i_end
        have hv1_eq : vSlot1 k_last i_end =
            sliceEquiv K tris_D ⟨(f_star, cycEdge k_last), hSlot1EndMid k_last i_end hNotInt⟩ :=
          dif_neg hNotInt
        have hMid0 : (f_star, {cyc_D[k0.val]'k0.isLt}) ∈ sdMidpointFinset K tris_D := by
          dsimp only [f_star]; rw [← hTriEq]; exact hSlot0Mid k0 ⟨0, hd_pos k0⟩
        have hv0_eq : vSlot0 k0 ⟨0, hd_pos k0⟩ =
            sliceEquiv K tris_D ⟨(f_star, {cyc_D[k0.val]'k0.isLt}), hMid0⟩ := by
          dsimp only [vSlot0]
          exact congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hTriEq rfl))
        have hEdgeSub : cycEdge k_last ⊆ f_star := hFanTriLastSub k_last i_end hNotInt
        have hvk0_in_edge : cyc_D[k0.val]'k0.isLt ∈ cycEdge k_last := by
          dsimp only [cycEdge]
          have hV : cyc_D[(k_last.val + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_last.isLt)) =
              cyc_D[k0.val]'k0.isLt := by simp only [← hk0_mod]
          rw [hV]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        refine ⟨?_, ?_⟩
        · rw [hCycR, hCycR1, hValR, hVal0, hv1_eq, hv0_eq, hSpec.2]
          refine ⟨{cyc_D[k0.val]'k0.isLt}, cycEdge k_last, f_star, hf_mem, hSingBdry k0,
            Finset.card_singleton _, hCycEdgeCard k_last,
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr hvk0_in_edge,
                fun hE => by have := congrArg Finset.card hE; rw [Finset.card_singleton, hCycEdgeCard k_last] at this; omega⟩,
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hEdgeSub, fun hE => by have := congrArg Finset.card hE; rw [hCycEdgeCard k_last, hTrisCard _ hf_mem] at this; omega⟩,
            Or.inl ⟨hMid0, hSlot1EndMid k_last i_end hNotInt, hCycEdgeBdry k_last, Finset.pair_comm _ _⟩⟩
        · refine ⟨by rw [htr]; omega, f_star, hf_mem, ?_, ?_, ?_, Or.inr ⟨by omega, ?_⟩⟩
          · simp only [htr]; exact hEdgeSub (Finset.mem_insert_self _ _)
          · rw [hCycR, hValR, hv1_eq]
            exact hMkVertCarrier (hSlot1EndMid k_last i_end hNotInt)
              ⟨_, hEdgeSub (Finset.mem_insert_self _ _)⟩ ⟨_, Finset.mem_insert_self _ _⟩
              (Finset.Subset.refl _) hEdgeSub
          · rw [hCycR1, hVal0, hv0_eq]
            exact hMkVertCarrier hMid0
              ⟨_, hEdgeSub (Finset.mem_insert_self _ _)⟩ (Finset.singleton_nonempty _)
              (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr (hEdgeSub hvk0_in_edge))
          · simp only [htr]
            exact hEdgeSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

    have hSlot0_in_cycS : ∀ (k : Fin M_D) (i : Fin (d k)), vSlot0 k i ∈ cyc_S := by
      intro k i
      refine List.mem_map.mpr ⟨(vSlot0 k i, k.val), ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩⟩

    have hSlot1_in_cycS : ∀ (k : Fin M_D) (i : Fin (d k)), vSlot1 k i ∈ cyc_S := by
      intro k i
      refine List.mem_map.mpr ⟨(vSlot1 k i, k.val), ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

    have hVertExhaust : ∀ v : Fin N_S,
        v ∈ cyc_S ↔ ∃ e_S ∈ surf2BdryEdges N_S (sliceTris K tris_D), v ∈ e_S := by
      intro v
      constructor
      · intro hv
        rcases List.mem_iff_getElem.mp hv with ⟨r, hr, rfl⟩
        exact ⟨_, (hStepAll r hr).1, Finset.mem_insert_self _ _⟩
      · rintro ⟨e_S, he_S, hv_e⟩
        rcases (hSpec.2 e_S).mp he_S with
          ⟨σ₀, σ₁, f, hf_mem, hσ₀_bdry, hσ₀_card, hσ₁_card, hσ₀_ssub, hσ₁_ssub, hType⟩
        rcases Finset.card_eq_one.mp hσ₀_card with ⟨u₀, rfl⟩
        rcases (Finset.mem_filter.mp hσ₀_bdry).2.2 with ⟨e₀, he₀_bdry, hu₀_sub⟩
        have hu₀_cyc : u₀ ∈ cyc_D :=
          (hMem_cyc u₀).mpr ⟨e₀, he₀_bdry, hu₀_sub (Finset.mem_singleton_self _)⟩
        rcases List.mem_iff_getElem.mp hu₀_cyc with ⟨k_idx, hk_lt, rfl⟩
        let k : Fin M_D := ⟨k_idx, hk_lt⟩
        have hvk_σ₁ : cyc_D[k.val]'k.isLt ∈ σ₁ :=
          hσ₀_ssub.1 (Finset.mem_singleton_self _)
        have hvk_f : cyc_D[k.val]'k.isLt ∈ f := hσ₁_ssub.1 hvk_σ₁
        rcases hType with ⟨h₁, h₂, hσ₁_bdry, rfl⟩ | ⟨h₁, h₂, hσ₁_int, rfl⟩
        · rcases Finset.mem_insert.mp hv_e with rfl | hv2
          · obtain ⟨i_idx, hi1, hf_eq⟩ := (hFanK k).2.2.2.2.2.2.1 f hf_mem hvk_f
            let i : Fin (d k) := ⟨i_idx, by dsimp only [d]; omega⟩
            have hEqV : sliceEquiv K tris_D ⟨(f, {cyc_D[k.val]'k.isLt}), h₁⟩ = vSlot0 k i :=
              congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hf_eq rfl))
            rw [hEqV]
            exact hSlot0_in_cycS k i
          · rw [Finset.mem_singleton.mp hv2]
            rcases (Finset.mem_filter.mp hσ₁_bdry).2.2 with ⟨e₁, he₁_bdry, hσ₁_sub_e⟩
            have he₁_card : e₁.card = 2 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp he₁_bdry).1).2.1
            have hσ₁_eq_e₁ : σ₁ = e₁ :=
              Finset.eq_of_subset_of_card_le hσ₁_sub_e (by rw [he₁_card, hσ₁_card])
            have hσ₁_in_bdry : σ₁ ∈ surf2BdryEdges K.n tris_D := hσ₁_eq_e₁ ▸ he₁_bdry
            rcases (hEdgeBij σ₁).mp hσ₁_in_bdry with ⟨q, hσ₁_eq_cq⟩
            let i_end : Fin (d q) := ⟨d q - 1, by have := hd_pos q; omega⟩
            have hNotInt : ¬ (i_end.val + 1 < d q) := by dsimp only [i_end]; omega
            have hLast2 : (d q - 1) + 2 = (U q).length := by
              have := (hFanK q).1; dsimp only [d]; omega
            have hf_eq : f = fanTri q i_end :=
              (hFanK q).2.2.2.2.2.2.2.2.2 f hf_mem (hσ₁_eq_cq ▸ hσ₁_ssub.1) (d q - 1) hLast2
            have hv1_eq : vSlot1 q i_end =
                sliceEquiv K tris_D ⟨(fanTri q i_end, cycEdge q), hSlot1EndMid q i_end hNotInt⟩ :=
              dif_neg hNotInt
            have hEqV : sliceEquiv K tris_D ⟨(f, σ₁), h₂⟩ = vSlot1 q i_end := by
              rw [hv1_eq]
              exact congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hf_eq hσ₁_eq_cq))
            rw [hEqV]
            exact hSlot1_in_cycS q i_end
        · rcases Finset.mem_insert.mp hv_e with rfl | hv2
          · obtain ⟨j, hj, hj_pos, hj1, hσ₁_eq⟩ :=
              (hFanK k).2.2.2.2.2.2.2.2.1 σ₁ hσ₁_int hσ₁_card hvk_σ₁
            let i : Fin (d k) := ⟨j - 1, by dsimp only [d]; omega⟩
            have hInt : i.val + 1 < d k := by dsimp only [i, d]; omega
            have hv1_eq : vSlot1 k i = sliceEquiv K tris_D
                ⟨(fanChord k (i.val + 1) (by dsimp only [d] at hInt; omega),
                  {cyc_D[k.val]'k.isLt}), hSlot1IntMid k i hInt⟩ := dif_pos hInt
            have hChordEq : σ₁ = fanChord k (i.val + 1) (by dsimp only [d] at hInt; omega) := by
              rw [hσ₁_eq]
              dsimp only [fanChord, i]
              have hIdx : j - 1 + 1 = j := by omega
              simp only [hIdx]
            have hEqV : sliceEquiv K tris_D ⟨(σ₁, {cyc_D[k.val]'k.isLt}), h₁⟩ = vSlot1 k i := by
              rw [hv1_eq]
              exact congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hChordEq rfl))
            rw [hEqV]
            exact hSlot1_in_cycS k i
          · rw [Finset.mem_singleton.mp hv2]
            obtain ⟨i_idx, hi1, hf_eq⟩ := (hFanK k).2.2.2.2.2.2.1 f hf_mem hvk_f
            let i : Fin (d k) := ⟨i_idx, by dsimp only [d]; omega⟩
            have hEqV : sliceEquiv K tris_D ⟨(f, {cyc_D[k.val]'k.isLt}), h₂⟩ = vSlot0 k i :=
              congrArg (sliceEquiv K tris_D) (Subtype.ext (Prod.ext hf_eq rfl))
            rw [hEqV]
            exact hSlot0_in_cycS k i

    refine ⟨cyc_S, τ, ⟨hCycS_len3, hCycS_nodup, hVertExhaust, fun r => (hStepAll r.val r.isLt).1⟩,
      ⟨hTau0, hTauEnd, fun r hr => (hStepAll r hr).2⟩⟩

  have hPillar3 :
      ∀ (M O_B : Set R3) (K : CombMan3) (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n))
        (N_S : ℕ) (cyc_S : List (Fin N_S))
        (ι_S : (Fin N_S → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) (τ : ℕ → ℕ),
        IsValidCombMan3 M K →
        (∀ f ∈ tris_D, K.isBdryFace f) →
        IsBdryCycleWalk2 K.n tris_D cyc_D →
        3 ≤ cyc_S.length →
        (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
          f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
        ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
          (fun t => K.geomMap (polyCycleLoop cyc_D t)) →
        IsCollarStepTable_loc K.n tris_D cyc_D N_S cyc_S ι_S τ →
        ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
          (fun t => K.geomMap (ι_S (polyCycleLoop cyc_S t))) := by
    intro M O_B K tris_D cyc_D N_S cyc_S ι_S τ hValid hFaces hWalk_D hLenS3 hRim hEss hTable
    let Y : Set R3 := O_B ∩ (M \ interior M)
    let M_D : ℕ := cyc_D.length
    let L_S : ℕ := cyc_S.length
    have hM3 : 3 ≤ M_D := hWalk_D.1
    have hMD_pos : 0 < M_D := by omega
    have hMD_rpos : (0 : ℝ) < (M_D : ℝ) := Nat.cast_pos.mpr hMD_pos
    have hMD_rne : (M_D : ℝ) ≠ 0 := ne_of_gt hMD_rpos
    have hLS_pos : 0 < L_S := by omega
    have hLS_rpos : (0 : ℝ) < (L_S : ℝ) := Nat.cast_pos.mpr hLS_pos
    have hLS_rne : (L_S : ℝ) ≠ 0 := ne_of_gt hLS_rpos

    have hConvCarrier : ∀ {f : Finset (Fin K.n)} {x y : Fin K.n → ℝ} {α : ℝ},
        0 ≤ α → α ≤ 1 →
        x ∈ simplexCarrier K.n f → y ∈ simplexCarrier K.n f →
        (1 - α) • x + α • y ∈ simplexCarrier K.n f := by
      intro f x y α hα0 hα1 hx hy
      have h1α : 0 ≤ 1 - α := by linarith
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg h1α (hx.1 i)) (mul_nonneg hα0 (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1]
        ring
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
        ring

    have hSingCarrier : ∀ {v : Fin K.n} {f : Finset (Fin K.n)},
        v ∈ f → simpBarycenter K.n {v} ∈ simplexCarrier K.n f := by
      intro v f hvf
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [simpBarycenter]
        by_cases hi : i ∈ ({v} : Finset (Fin K.n))
        · simp [hi]
        · simp [hi]
      · dsimp only [simpBarycenter]
        have hEq : ∀ i : Fin K.n,
            (if i ∈ ({v} : Finset (Fin K.n)) then (1 : ℝ) / (({v} : Finset (Fin K.n)).card : ℝ) else 0) =
            if i = v then (1 : ℝ) else 0 := by
          intro i
          by_cases hiv : i = v
          · subst hiv; simp
          · simp [hiv]
        simp_rw [hEq]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ v)]
      · intro i hi_not_f
        dsimp only [simpBarycenter]
        have hiv : i ∉ ({v} : Finset (Fin K.n)) :=
          Finset.notMem_singleton.mpr (fun hEq => hi_not_f (hEq ▸ hvf))
        simp only [hiv, ↓reduceIte]

    have hGeomInY : ∀ {f : Finset (Fin K.n)} {w : Fin K.n → ℝ},
        f ∈ tris_D → (∃ v ∈ cyc_D, v ∈ f) → w ∈ simplexCarrier K.n f →
        K.geomMap w ∈ Y := by
      intro f w hf_tris hv_ex hw
      have hf_bdry : K.isBdryFace f := hFaces f hf_tris
      obtain ⟨hf_old, hf_OB⟩ := hRim f hf_bdry hv_ex
      have hf_Mbdry : K.geomMap '' (simplexCarrier K.n f) ⊆ M \ interior M :=
        (hValid.2.2.2.2.2.2.2.2.2.2 f hf_old).2
      exact ⟨hf_OB (Set.mem_image_of_mem _ hw), hf_Mbdry (Set.mem_image_of_mem _ hw)⟩

    have hGridCont : ∀ {E : Type} [TopologicalSpace E] (N_g : ℕ), 1 ≤ N_g →
        ∀ (g : ℝ → E),
          (∀ r < N_g, ContinuousOn g (Set.Icc ((r : ℝ) / (N_g : ℝ)) (((r + 1 : ℕ) : ℝ) / (N_g : ℝ)))) →
          ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      intro E _ N_g hNg1 g hPieces
      have hNg_ne : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNg_nonneg : (0 : ℝ) ≤ (N_g : ℝ) := Nat.cast_nonneg N_g
      have hPref : ∀ m ≤ N_g, ContinuousOn g (Set.Icc (0 : ℝ) ((m : ℝ) / (N_g : ℝ))) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [Nat.cast_zero, zero_div, Set.Icc_self]
          exact continuousOn_singleton g 0
        | succ m ih =>
          intro hm1
          have hUnion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (N_g : ℝ)) =
              Set.Icc (0 : ℝ) ((m : ℝ) / (N_g : ℝ)) ∪
                Set.Icc ((m : ℝ) / (N_g : ℝ)) (((m + 1 : ℕ) : ℝ) / (N_g : ℝ)) := by
            have hm_lo : (0 : ℝ) ≤ (m : ℝ) / (N_g : ℝ) :=
              div_nonneg (Nat.cast_nonneg m) hNg_nonneg
            have hm_hi : (m : ℝ) / (N_g : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N_g : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hNg_nonneg
            ext x
            simp only [Set.mem_Icc, Set.mem_union]
            constructor
            · rintro ⟨hx0, hx1⟩
              rcases le_total x ((m : ℝ) / (N_g : ℝ)) with hle | hge
              · exact Or.inl ⟨hx0, hle⟩
              · exact Or.inr ⟨hge, hx1⟩
            · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
              · exact ⟨hx0, le_trans hx1 hm_hi⟩
              · exact ⟨le_trans hm_lo hx0, hx1⟩
          rw [hUnion]
          exact (ih (Nat.le_of_succ_le hm1)).union_of_isClosed (hPieces m hm1)
            isClosed_Icc isClosed_Icc
      have hAll := hPref N_g le_rfl
      rwa [div_self hNg_ne] at hAll

    have hGridCover : ∀ (N_g : ℕ), 1 ≤ N_g → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ r < N_g, t ∈ Set.Icc ((r : ℝ) / (N_g : ℝ)) (((r + 1 : ℕ) : ℝ) / (N_g : ℝ)) := by
      intro N_g hNg1 t ht
      have hNg_ne : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPref : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) ((m : ℝ) / (N_g : ℝ)),
          ∃ r < m, x ∈ Set.Icc ((r : ℝ) / (N_g : ℝ)) (((r + 1 : ℕ) : ℝ) / (N_g : ℝ)) := by
        intro m
        induction m with
        | zero => intro h1; omega
        | succ m ih =>
          intro _ x hx
          by_cases hm0 : m = 0
          · subst hm0
            exact ⟨0, Nat.zero_lt_one, by simpa using hx⟩
          · rcases le_total x ((m : ℝ) / (N_g : ℝ)) with hle | hge
            · obtain ⟨r, hr_lt, hrx⟩ := ih (by omega) x ⟨hx.1, hle⟩
              exact ⟨r, Nat.lt_succ_of_lt hr_lt, hrx⟩
            · exact ⟨m, Nat.lt_succ_self m, ⟨hge, hx.2⟩⟩
      exact hPref N_g hNg1 t (by rwa [div_self hNg_ne])

    have hPoly01 : ∀ {N : ℕ} (cyc : List (Fin N)),
        polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
      intro N cyc
      dsimp only [polyCycleLoop]
      split_ifs with h0
      · rfl
      · have hFrac : (0 : ℝ) - (Int.floor (0 : ℝ) : ℝ) = (1 : ℝ) - (Int.floor (1 : ℝ) : ℝ) := by
          norm_num
        simp only [hFrac]

    have hPolySeg : ∀ {N : ℕ} (cyc : List (Fin N)) (h3 : 3 ≤ cyc.length)
        (r : ℕ) (hr : r < cyc.length)
        (t : ℝ), t ∈ Set.Icc ((r : ℝ) / (cyc.length : ℝ)) (((r + 1 : ℕ) : ℝ) / (cyc.length : ℝ)) →
        let M_c : ℕ := cyc.length
        let α : ℝ := (M_c : ℝ) * t - (r : ℝ)
        polyCycleLoop cyc t =
          (1 - α) • simpBarycenter N {cyc[r]'hr} +
            α • simpBarycenter N {cyc[(r + 1) % M_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))} := by
      intro N cyc h3 r hr t ht
      let M_c : ℕ := cyc.length
      have hMc_ne : M_c ≠ 0 := by omega
      have hMc_pos : (0 : ℝ) < (M_c : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMc_rne : (M_c : ℝ) ≠ 0 := ne_of_gt hMc_pos
      have hrt_lo : (r : ℝ) ≤ (M_c : ℝ) * t := by
        have h1 := (div_le_iff₀ hMc_pos).mp ht.1
        linarith
      have hrt_hi : (M_c : ℝ) * t ≤ ((r + 1 : ℕ) : ℝ) := by
        have h1 := (le_div_iff₀ hMc_pos).mp ht.2
        linarith
      have ht0 : 0 ≤ t :=
        le_trans (div_nonneg (Nat.cast_nonneg r) (le_of_lt hMc_pos)) ht.1
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have ht_lt1 : t < 1 := by
          have hle1 : ((r + 1 : ℕ) : ℝ) / (M_c : ℝ) ≤ 1 :=
            (div_le_one hMc_pos).mpr (by exact_mod_cast (by omega : r + 1 ≤ M_c))
          exact lt_of_lt_of_le hlt hle1
        have hFloorT : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
        have hrt_lt : (M_c : ℝ) * t < (r : ℝ) + 1 := by
          have h1 := (lt_div_iff₀ hMc_pos).mp hlt
          push_cast at h1
          linarith
        have hFloorS : Int.floor ((M_c : ℝ) * (t - (Int.floor t : ℝ))) = (r : ℤ) := by
          rw [hFloorT, Int.cast_zero, sub_zero, Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hrt_lo, by push_cast; exact hrt_lt⟩
        have hk_eq : min (M_c - 1) (Int.floor ((M_c : ℝ) * (t - (Int.floor t : ℝ)))).toNat = r := by
          rw [hFloorS, Int.toNat_natCast]
          exact Nat.min_eq_right (by omega)
        ext j
        dsimp only [polyCycleLoop, M_c]
        rw [dif_neg hMc_ne]
        have hs_eq : (cyc.length : ℝ) * (t - (Int.floor t : ℝ)) = (cyc.length : ℝ) * t := by
          rw [hFloorT, Int.cast_zero, sub_zero]
        dsimp only [M_c] at hk_eq
        simp_rw [hk_eq, hs_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one,
          mul_zero]
      · by_cases hr1 : r + 1 < M_c
        · let t₁ : ℝ := ((r + 1 : ℕ) : ℝ) / (M_c : ℝ)
          have ht_lt1 : t₁ < 1 := (div_lt_one hMc_pos).mpr (by exact_mod_cast hr1)
          have hFloorT : Int.floor t₁ = 0 := by
            rw [Int.floor_eq_iff]
            exact ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
          have hs_eq : (M_c : ℝ) * (t₁ - (Int.floor t₁ : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
            dsimp only [t₁]
            rw [hFloorT, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hMc_rne]
          have hFloorS : Int.floor ((M_c : ℝ) * (t₁ - (Int.floor t₁ : ℝ))) = ((r + 1 : ℕ) : ℤ) := by
            rw [hs_eq]
            exact_mod_cast Int.floor_intCast ((r + 1 : ℕ) : ℤ)
          have hk_eq : min (M_c - 1) (Int.floor ((M_c : ℝ) * (t₁ - (Int.floor t₁ : ℝ)))).toNat = r + 1 := by
            rw [hFloorS, Int.toNat_natCast]
            exact Nat.min_eq_right (by omega)
          have hα_eq : (M_c : ℝ) * t₁ - (r : ℝ) = 1 := by
            dsimp only [t₁]
            rw [mul_div_cancel₀ _ hMc_rne]
            push_cast; ring
          have hModEq : (r + 1) % M_c = r + 1 := Nat.mod_eq_of_lt hr1
          ext j
          change polyCycleLoop cyc t₁ j =
            (((1 - ((M_c : ℝ) * t₁ - (r : ℝ))) • simpBarycenter N {cyc[r]'hr} +
              ((M_c : ℝ) * t₁ - (r : ℝ)) • simpBarycenter N {cyc[(r + 1) % M_c]'(Nat.mod_lt _ (by omega))}) j)
          rw [hα_eq]
          dsimp only [polyCycleLoop]
          rw [dif_neg hMc_ne]
          dsimp only [M_c] at hk_eq hs_eq hModEq ⊢
          simp_rw [hk_eq, hs_eq, hModEq]
          simp only [sub_self, sub_zero, one_smul, zero_smul, zero_add,
            simpBarycenter, Finset.mem_singleton, Finset.card_singleton,
            Nat.cast_one, div_one, ite_self, add_zero]
        · have hr1_eq : r + 1 = M_c := by omega
          have ht1_eq : ((r + 1 : ℕ) : ℝ) / (M_c : ℝ) = 1 := by
            rw [hr1_eq, div_self hMc_rne]
          have hMod0 : (r + 1) % M_c = 0 := by rw [hr1_eq, Nat.mod_self]
          ext j
          rw [ht1_eq]
          have hα_eq : (M_c : ℝ) * (1 : ℝ) - (r : ℝ) = 1 := by
            have hCast : ((r + 1 : ℕ) : ℝ) = (M_c : ℝ) := by exact_mod_cast hr1_eq
            push_cast at hCast; linarith
          change polyCycleLoop cyc 1 j =
            (((1 - ((M_c : ℝ) * (1 : ℝ) - (r : ℝ))) • simpBarycenter N {cyc[r]'hr} +
              ((M_c : ℝ) * (1 : ℝ) - (r : ℝ)) • simpBarycenter N {cyc[(r + 1) % M_c]'(Nat.mod_lt _ (by omega))}) j)
          rw [hα_eq]
          dsimp only [polyCycleLoop]
          rw [dif_neg hMc_ne]
          have hs0 : (cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)) = 0 := by norm_num
          have hk0_eq : min (cyc.length - 1) (Int.floor ((cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)))).toNat = 0 := by
            rw [hs0]; simp
          dsimp only [M_c] at hMod0 ⊢
          simp_rw [hk0_eq, hs0, hMod0]
          simp only [Nat.cast_zero, sub_self, sub_zero, one_smul, zero_smul, zero_add,
            simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
            ite_self, add_zero]

    have hPolyCont : ∀ {N : ℕ} (cyc : List (Fin N)), 3 ≤ cyc.length →
        ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) := by
      intro N cyc h3
      refine hGridCont cyc.length (by omega) (polyCycleLoop cyc) ?_
      intro r hr
      let M_c : ℕ := cyc.length
      let seg : ℝ → (Fin N → ℝ) := fun t =>
        (1 - ((M_c : ℝ) * t - (r : ℝ))) • simpBarycenter N {cyc[r]'hr} +
          ((M_c : ℝ) * t - (r : ℝ)) •
            simpBarycenter N {cyc[(r + 1) % M_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))}
      have hContSeg : Continuous seg := by
        have hα_cont : Continuous (fun t : ℝ => (M_c : ℝ) * t - (r : ℝ)) :=
          (continuous_const.mul continuous_id).sub continuous_const
        exact ((continuous_const.sub hα_cont).smul continuous_const).add
          (hα_cont.smul continuous_const)
      exact hContSeg.continuousOn.congr (fun t ht => hPolySeg cyc h3 r hr t ht)

    let ψ : ℝ → ℝ := fun t =>
      if t ≤ 0 then 0
      else if 1 ≤ t then 1
      else
        let r : ℕ := (Int.floor ((L_S : ℝ) * t)).toNat
        let α : ℝ := (L_S : ℝ) * t - (r : ℝ)
        ((1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)) / (M_D : ℝ)

    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = 1 := by
      dsimp only [ψ]
      have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp [hnot]

    have hψ_seg : ∀ (r : ℕ), r < L_S →
        ∀ t ∈ Set.Icc ((r : ℝ) / (L_S : ℝ)) (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)),
          ψ t = (((1 - ((L_S : ℝ) * t - (r : ℝ))) * (τ r : ℝ) +
            ((L_S : ℝ) * t - (r : ℝ)) * (τ (r + 1) : ℝ)) / (M_D : ℝ)) := by
      intro r hr t ht
      have hrt_lo : (r : ℝ) ≤ (L_S : ℝ) * t := by
        have h1 := (div_le_iff₀ hLS_rpos).mp ht.1; linarith
      have ht0 : 0 ≤ t :=
        le_trans (div_nonneg (Nat.cast_nonneg r) (le_of_lt hLS_rpos)) ht.1
      have ht1 : t ≤ 1 := by
        have hle1 : ((r + 1 : ℕ) : ℝ) / (L_S : ℝ) ≤ 1 :=
          (div_le_one hLS_rpos).mpr (by exact_mod_cast (by omega : r + 1 ≤ L_S))
        exact le_trans ht.2 hle1
      by_cases ht_le0 : t ≤ 0
      · have ht_eq0 : t = 0 := le_antisymm ht_le0 ht0
        subst ht_eq0
        have hr0_cast : (r : ℝ) ≤ 0 := by simpa using hrt_lo
        have hr0 : r = 0 := by exact_mod_cast le_antisymm hr0_cast (Nat.cast_nonneg r)
        subst hr0
        rw [hψ0, hTable.1]
        norm_num
      · by_cases ht_ge1 : 1 ≤ t
        · have ht_eq1 : t = 1 := le_antisymm ht1 ht_ge1
          subst ht_eq1
          have hr1_ge : (L_S : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
            have h1 := (le_div_iff₀ hLS_rpos).mp ht.2; linarith
          have hr1_nat : L_S ≤ r + 1 := by exact_mod_cast hr1_ge
          have hr1_eq : r + 1 = L_S := by omega
          have hα1 : (L_S : ℝ) * (1 : ℝ) - (r : ℝ) = 1 := by
            have hCast : ((r + 1 : ℕ) : ℝ) = (L_S : ℝ) := by exact_mod_cast hr1_eq
            push_cast at hCast; linarith
          rw [hψ1, hα1, hr1_eq, hTable.2.1, sub_self, zero_mul, zero_add, one_mul, div_self hMD_rne]
        · dsimp only [ψ]
          rw [if_neg ht_le0, if_neg ht_ge1]
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · have hrt_lt : (L_S : ℝ) * t < (r : ℝ) + 1 := by
              have h1 := (lt_div_iff₀ hLS_rpos).mp hlt
              push_cast at h1; linarith
            have hFloor : Int.floor ((L_S : ℝ) * t) = (r : ℤ) := by
              rw [Int.floor_eq_iff]
              exact ⟨by exact_mod_cast hrt_lo, by push_cast; exact hrt_lt⟩
            simp only [hFloor, Int.toNat_natCast]
          · have hs_eq : (L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)) = ((r + 1 : ℕ) : ℝ) :=
              mul_div_cancel₀ _ hLS_rne
            have hFloor : (Int.floor (((r + 1 : ℕ) : ℝ))).toNat = r + 1 := by
              have hf : Int.floor (((r + 1 : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℤ) := by
                exact_mod_cast Int.floor_intCast ((r + 1 : ℕ) : ℤ)
              rw [hf, Int.toNat_natCast]
            change (((1 - ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)) -
                ((Int.floor ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)))).toNat : ℝ))) *
                (τ (Int.floor ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)))).toNat : ℝ) +
                ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)) -
                ((Int.floor ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)))).toNat : ℝ)) *
                (τ ((Int.floor ((L_S : ℝ) * (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)))).toNat + 1) : ℝ)) / (M_D : ℝ)) = _
            rw [hs_eq, hFloor]
            push_cast
            ring

    have hCont_ψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
      refine hGridCont L_S (by omega) ψ ?_
      intro r hr
      let seg_ψ : ℝ → ℝ := fun t =>
        (((1 - ((L_S : ℝ) * t - (r : ℝ))) * (τ r : ℝ) +
          ((L_S : ℝ) * t - (r : ℝ)) * (τ (r + 1) : ℝ)) / (M_D : ℝ))
      have hContSeg : Continuous seg_ψ := by
        have hα : Continuous (fun t : ℝ => (L_S : ℝ) * t - (r : ℝ)) :=
          (continuous_const.mul continuous_id).sub continuous_const
        exact (((continuous_const.sub hα).mul continuous_const).add
          (hα.mul continuous_const)).div_const _
      exact hContSeg.continuousOn.congr (fun t ht => hψ_seg r hr t ht)

    have hMaps_ψ : Set.MapsTo ψ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨r, hr, htr⟩ := hGridCover L_S (by omega) t ht
      rw [hψ_seg r hr t htr]
      obtain ⟨hk, _, _, _, _, _, hStepTau⟩ := hTable.2.2 r hr
      have hα0 : 0 ≤ (L_S : ℝ) * t - (r : ℝ) := by
        have h1 := (div_le_iff₀ hLS_rpos).mp htr.1; linarith
      have hα1 : (L_S : ℝ) * t - (r : ℝ) ≤ 1 := by
        have h1 := (le_div_iff₀ hLS_rpos).mp htr.2; push_cast at h1; linarith
      have hTau_hi1 : (τ r : ℝ) ≤ (M_D : ℝ) := by exact_mod_cast le_of_lt hk
      have hTau_hi2 : (τ (r + 1) : ℝ) ≤ (M_D : ℝ) := by
        rcases hStepTau with hEq | ⟨hEq1, _⟩
        · rw [hEq]; exact hTau_hi1
        · rw [hEq1]; exact_mod_cast (by omega : τ r + 1 ≤ M_D)
      have hTau_lo1 : (0 : ℝ) ≤ (τ r : ℝ) := Nat.cast_nonneg _
      have hTau_lo2 : (0 : ℝ) ≤ (τ (r + 1) : ℝ) := Nat.cast_nonneg _
      let α : ℝ := (L_S : ℝ) * t - (r : ℝ)
      have hNum0 : 0 ≤ (1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ) :=
        add_nonneg (mul_nonneg (by linarith) hTau_lo1) (mul_nonneg hα0 hTau_lo2)
      have hNum1 : (1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ) ≤ (M_D : ℝ) := by
        calc (1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)
            ≤ (1 - α) * (M_D : ℝ) + α * (M_D : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hTau_hi1 (by linarith))
                (mul_le_mul_of_nonneg_left hTau_hi2 hα0)
          _ = (M_D : ℝ) := by ring
      exact ⟨div_nonneg hNum0 (le_of_lt hMD_rpos), (div_le_one hMD_rpos).mpr hNum1⟩

    let L_K : (Fin K.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := K.geomMap
      map_add' := fun x y => by
        dsimp only [CombMan3.geomMap]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        dsimp only [CombMan3.geomMap]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    have hCont_LK : Continuous L_K := L_K.continuous_of_finiteDimensional
    have hCont_ι : Continuous ι_S := ι_S.continuous_of_finiteDimensional
    have hCont_loopD : ContinuousOn (polyCycleLoop cyc_D) (Set.Icc (0 : ℝ) 1) :=
      hPolyCont cyc_D hM3
    have hCont_loopS : ContinuousOn (polyCycleLoop cyc_S) (Set.Icc (0 : ℝ) 1) :=
      hPolyCont cyc_S hLenS3

    let W_col : ℝ × ℝ → (Fin K.n → ℝ) := fun p =>
      (1 - p.1) • ι_S (polyCycleLoop cyc_S p.2) + p.1 • polyCycleLoop cyc_D (ψ p.2)

    have hCont_Wcol : ContinuousOn W_col (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => ι_S (polyCycleLoop cyc_S p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hCont_ι.comp_continuousOn hCont_loopS).comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have h2 : ContinuousOn (fun p : ℝ × ℝ => polyCycleLoop cyc_D (ψ p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hCont_loopD.comp hCont_ψ hMaps_ψ).comp continuous_snd.continuousOn (fun _ hp => hp.2)
      exact (((continuous_const.sub continuous_fst).continuousOn).smul h1).add
        (continuous_fst.continuousOn.smul h2)

    have hWcol_01 : ∀ u : ℝ, W_col (u, 0) = W_col (u, 1) := by
      intro u
      dsimp only [W_col]
      rw [hPoly01 cyc_S, hψ0, hψ1, hPoly01 cyc_D]

    have hWcol_in_Y : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        K.geomMap (W_col (u, t)) ∈ Y := by
      intro u hu t ht
      obtain ⟨r, hr, htr⟩ := hGridCover L_S (by omega) t ht
      let α : ℝ := (L_S : ℝ) * t - (r : ℝ)
      have hα0 : 0 ≤ α := by have := (div_le_iff₀ hLS_rpos).mp htr.1; dsimp only [α]; linarith
      have hα1 : α ≤ 1 := by
        have h1 := (le_div_iff₀ hLS_rpos).mp htr.2; push_cast at h1; dsimp only [α]; linarith
      obtain ⟨hk, f_star, hf_mem, hvk_f, hIotaR, hIotaR1, hStepTau⟩ := hTable.2.2 r hr
      let k : ℕ := τ r
      have hS_seg : ι_S (polyCycleLoop cyc_S t) ∈ simplexCarrier K.n f_star := by
        rw [hPolySeg cyc_S hLenS3 r hr t htr, map_add, map_smul, map_smul]
        exact hConvCarrier hα0 hα1 hIotaR hIotaR1
      have hD_seg : polyCycleLoop cyc_D (ψ t) ∈ simplexCarrier K.n f_star := by
        rw [hψ_seg r hr t htr]
        rcases hStepTau with hTauEq | ⟨hTauSucc, hvk1_f⟩
        · have hValψ : (((1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)) / (M_D : ℝ)) =
              (k : ℝ) / (M_D : ℝ) := by
            rw [hTauEq]; dsimp only [k]; ring
          rw [hValψ]
          have hk_mem : (k : ℝ) / (M_D : ℝ) ∈
              Set.Icc ((k : ℝ) / (M_D : ℝ)) (((k + 1 : ℕ) : ℝ) / (M_D : ℝ)) :=
            ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hMD_rpos)⟩
          rw [hPolySeg cyc_D hM3 k hk ((k : ℝ) / (M_D : ℝ)) hk_mem]
          have hα_k0 : (cyc_D.length : ℝ) * ((k : ℝ) / (M_D : ℝ)) - (k : ℝ) = 0 := by
            dsimp only [M_D] at hMD_rne ⊢
            rw [mul_div_cancel₀ _ hMD_rne, sub_self]
          simp_rw [hα_k0]
          rw [sub_zero, one_smul, zero_smul, add_zero]
          exact hSingCarrier hvk_f
        · have hValψ : (((1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)) / (M_D : ℝ)) =
              ((k : ℝ) + α) / (M_D : ℝ) := by
            rw [hTauSucc]; dsimp only [k]; push_cast; ring
          rw [hValψ]
          have hk_mem : ((k : ℝ) + α) / (M_D : ℝ) ∈
              Set.Icc ((k : ℝ) / (M_D : ℝ)) (((k + 1 : ℕ) : ℝ) / (M_D : ℝ)) :=
            ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hMD_rpos),
             div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hMD_rpos)⟩
          rw [hPolySeg cyc_D hM3 k hk (((k : ℝ) + α) / (M_D : ℝ)) hk_mem]
          have hα_k : (cyc_D.length : ℝ) * (((k : ℝ) + α) / (M_D : ℝ)) - (k : ℝ) = α := by
            dsimp only [M_D] at hMD_rne ⊢
            rw [mul_div_cancel₀ _ hMD_rne]; ring
          simp_rw [hα_k]
          exact hConvCarrier hα0 hα1 (hSingCarrier hvk_f) (hSingCarrier hvk1_f)
      have hW_mem : W_col (u, t) ∈ simplexCarrier K.n f_star :=
        hConvCarrier hu.1 hu.2 hS_seg hD_seg
      exact hGeomInY hf_mem ⟨cyc_D[k]'hk, List.getElem_mem hk, hvk_f⟩ hW_mem

    have hLoopD_in_Y : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        K.geomMap (polyCycleLoop cyc_D z) ∈ Y := by
      intro z hz
      obtain ⟨q, hq, hzq⟩ := hGridCover M_D (by omega) z hz
      let α : ℝ := (M_D : ℝ) * z - (q : ℝ)
      have hα0 : 0 ≤ α := by have := (div_le_iff₀ hMD_rpos).mp hzq.1; dsimp only [α]; linarith
      have hα1 : α ≤ 1 := by
        have h1 := (le_div_iff₀ hMD_rpos).mp hzq.2; push_cast at h1; dsimp only [α]; linarith
      have he_bdry := hWalk_D.2.2.2 ⟨q, hq⟩
      dsimp only at he_bdry
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f_q, hfq_mem, he_sub⟩
      have hvq_f : cyc_D[q]'hq ∈ f_q := he_sub (Finset.mem_insert_self _ _)
      have hvq1_f : cyc_D[(q + 1) % M_D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) ∈ f_q :=
        he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hz_mem : polyCycleLoop cyc_D z ∈ simplexCarrier K.n f_q := by
        rw [hPolySeg cyc_D hM3 q hq z hzq]
        exact hConvCarrier hα0 hα1 (hSingCarrier hvq_f) (hSingCarrier hvq1_f)
      exact hGeomInY hfq_mem ⟨cyc_D[q]'hq, List.getElem_mem hq, hvq_f⟩ hz_mem

    rintro ⟨H_S, hCont_HS, hMaps_HS, hEnd_HS, hPer_HS⟩
    let γ_D : ℝ → R3 := fun t => L_K (polyCycleLoop cyc_D t)
    let H_tot : ℝ × ℝ → R3 := fun p =>
      if p.1 ≤ 1 / 4 then
        γ_D ((1 - 4 * p.1) * p.2 + 4 * p.1 * ψ p.2)
      else if p.1 ≤ 1 / 2 then
        L_K (W_col (2 - 4 * p.1, p.2))
      else if p.1 ≤ 3 / 4 then
        H_S (4 * p.1 - 2, p.2)
      else
        L_K (W_col (4 * p.1 - 3, 0))

    let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (0 : ℝ) 1
    let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let Q₃ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (0 : ℝ) 1
    let Q₄ : Set (ℝ × ℝ) := Set.Icc (3 / 4 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

    have hCont_γD : ContinuousOn γ_D (Set.Icc (0 : ℝ) 1) :=
      hCont_LK.comp_continuousOn hCont_loopD

    have hCont_Q1 : ContinuousOn H_tot Q₁ := by
      let φ₁ : ℝ × ℝ → ℝ := fun p => (1 - 4 * p.1) * p.2 + 4 * p.1 * ψ p.2
      have hCont_φ₁ : ContinuousOn φ₁ Q₁ := by
        have hc1 : ContinuousOn (fun p : ℝ × ℝ => (1 - 4 * p.1) * p.2) Q₁ :=
          ((continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_snd).continuousOn
        have hc2 : ContinuousOn (fun p : ℝ × ℝ => 4 * p.1) Q₁ :=
          (continuous_const.mul continuous_fst).continuousOn
        have hc3 : ContinuousOn (fun p : ℝ × ℝ => ψ p.2) Q₁ :=
          hCont_ψ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
        exact hc1.add (hc2.mul hc3)
      have hMaps_φ₁ : Set.MapsTo φ₁ Q₁ (Set.Icc (0 : ℝ) 1) := by
        rintro p ⟨⟨hs0, hs14⟩, ht⟩
        rcases hMaps_ψ ht with ⟨hψ_lo, hψ_hi⟩
        dsimp only [φ₁]
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      refine (hCont_γD.comp hCont_φ₁ hMaps_φ₁).congr ?_
      rintro p ⟨⟨_, hs14⟩, _⟩
      dsimp only [H_tot, Function.comp_apply, φ₁]
      rw [if_pos hs14]

    have hCont_Q2 : ContinuousOn H_tot Q₂ := by
      let sh₂ : ℝ × ℝ → ℝ × ℝ := fun p => (2 - 4 * p.1, p.2)
      have hCont_sh₂ : ContinuousOn sh₂ Q₂ :=
        ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd).continuousOn
      have hMaps_sh₂ : Set.MapsTo sh₂ Q₂ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro p ⟨⟨hs14, hs12⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      refine ((hCont_LK.comp_continuousOn hCont_Wcol).comp hCont_sh₂ hMaps_sh₂).congr ?_
      rintro p ⟨⟨hs14, hs12⟩, _⟩
      dsimp only [H_tot, Function.comp_apply, sh₂]
      by_cases hle : p.1 ≤ 1 / 4
      · have hp1 : p.1 = 1 / 4 := le_antisymm hle hs14
        rw [if_pos hle, hp1]
        have ha1 : (1 - 4 * (1 / 4 : ℝ)) * p.2 + 4 * (1 / 4 : ℝ) * ψ p.2 = ψ p.2 := by ring
        have ha2 : (2 : ℝ) - 4 * (1 / 4 : ℝ) = 1 := by ring
        rw [ha1, ha2]
        dsimp only [W_col, γ_D]
        rw [sub_self, zero_smul, zero_add, one_smul]
      · rw [if_neg hle, if_pos hs12]

    have hCont_Q3 : ContinuousOn H_tot Q₃ := by
      let sh₃ : ℝ × ℝ → ℝ × ℝ := fun p => (4 * p.1 - 2, p.2)
      have hCont_sh₃ : ContinuousOn sh₃ Q₃ :=
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd).continuousOn
      have hMaps_sh₃ : Set.MapsTo sh₃ Q₃ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro p ⟨⟨hs12, hs34⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      refine (hCont_HS.comp hCont_sh₃ hMaps_sh₃).congr ?_
      rintro p ⟨⟨hs12, hs34⟩, ht⟩
      dsimp only [H_tot, Function.comp_apply, sh₃]
      have hn14 : ¬ (p.1 ≤ 1 / 4) := by linarith
      rw [if_neg hn14]
      by_cases hle : p.1 ≤ 1 / 2
      · have hp1 : p.1 = 1 / 2 := le_antisymm hle hs12
        rw [if_pos hle, hp1]
        have ha1 : (2 : ℝ) - 4 * (1 / 2 : ℝ) = 0 := by ring
        have ha2 : 4 * (1 / 2 : ℝ) - 2 = 0 := by ring
        rw [ha1, ha2, (hEnd_HS p.2 ht).1]
        dsimp only [W_col, L_K]
        rw [sub_zero, one_smul, zero_smul, add_zero]
        rfl
      · rw [if_neg hle, if_pos hs34]

    have hCont_Q4 : ContinuousOn H_tot Q₄ := by
      let sh₄ : ℝ × ℝ → ℝ × ℝ := fun p => (4 * p.1 - 3, 0)
      have hCont_sh₄ : ContinuousOn sh₄ Q₄ :=
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_const).continuousOn
      have hMaps_sh₄ : Set.MapsTo sh₄ Q₄ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro p ⟨⟨hs34, hs1⟩, _⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
      refine ((hCont_LK.comp_continuousOn hCont_Wcol).comp hCont_sh₄ hMaps_sh₄).congr ?_
      rintro p ⟨⟨hs34, _⟩, ht⟩
      dsimp only [H_tot, Function.comp_apply, sh₄]
      have hn14 : ¬ (p.1 ≤ 1 / 4) := by linarith
      have hn12 : ¬ (p.1 ≤ 1 / 2) := by linarith
      rw [if_neg hn14, if_neg hn12]
      by_cases hle : p.1 ≤ 3 / 4
      · have hp1 : p.1 = 3 / 4 := le_antisymm hle hs34
        rw [if_pos hle, hp1]
        have ha1 : 4 * (3 / 4 : ℝ) - 2 = 1 := by ring
        have ha2 : 4 * (3 / 4 : ℝ) - 3 = 0 := by ring
        rw [ha1, ha2, (hEnd_HS p.2 ht).2]
        dsimp only [W_col, L_K]
        rw [sub_zero, one_smul, zero_smul, add_zero]
        rfl
      · rw [if_neg hle]

    have hCl : ∀ a b : ℝ, IsClosed (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun _ _ => isClosed_Icc.prod isClosed_Icc
    have hCont_12 : ContinuousOn H_tot (Q₁ ∪ Q₂) :=
      hCont_Q1.union_of_isClosed hCont_Q2 (hCl _ _) (hCl _ _)
    have hClosed_12 : IsClosed (Q₁ ∪ Q₂) := (hCl _ _).union (hCl _ _)
    have hCont_123 : ContinuousOn H_tot ((Q₁ ∪ Q₂) ∪ Q₃) :=
      hCont_12.union_of_isClosed hCont_Q3 hClosed_12 (hCl _ _)
    have hClosed_123 : IsClosed ((Q₁ ∪ Q₂) ∪ Q₃) := hClosed_12.union (hCl _ _)
    have hCont_1234 : ContinuousOn H_tot (((Q₁ ∪ Q₂) ∪ Q₃) ∪ Q₄) :=
      hCont_123.union_of_isClosed hCont_Q4 hClosed_123 (hCl _ _)

    have hSqEq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = (((Q₁ ∪ Q₂) ∪ Q₃) ∪ Q₄) := by
      ext p
      simp only [Q₁, Q₂, Q₃, Q₄, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        by_cases h1 : p.1 ≤ 1 / 4
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hs0, h1⟩, ht⟩))
        · by_cases h2 : p.1 ≤ 1 / 2
          · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith, h2⟩, ht⟩))
          · by_cases h3 : p.1 ≤ 3 / 4
            · exact Or.inl (Or.inr ⟨⟨by linarith, h3⟩, ht⟩)
            · exact Or.inr ⟨⟨by linarith, hs1⟩, ht⟩
      · rintro (((⟨h, ht⟩ | ⟨h, ht⟩) | ⟨h, ht⟩) | ⟨h, ht⟩) <;>
          exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ht⟩

    have hCont_tot : ContinuousOn H_tot (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hSqEq]; exact hCont_1234

    refine hEss ⟨H_tot, hCont_tot, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_tot]
      by_cases h1 : s ≤ 1 / 4
      · rw [if_pos h1]
        rcases hMaps_ψ ht with ⟨hψ_lo, hψ_hi⟩
        have hz_lo : 0 ≤ (1 - 4 * s) * t + 4 * s * ψ t :=
          add_nonneg (mul_nonneg (by linarith) ht.1) (mul_nonneg (by linarith [hs.1]) hψ_lo)
        have hz_hi : (1 - 4 * s) * t + 4 * s * ψ t ≤ 1 := by
          calc (1 - 4 * s) * t + 4 * s * ψ t
              ≤ (1 - 4 * s) * 1 + 4 * s * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left ht.2 (by linarith))
                  (mul_le_mul_of_nonneg_left hψ_hi (by linarith [hs.1]))
            _ = 1 := by ring
        exact hLoopD_in_Y ((1 - 4 * s) * t + 4 * s * ψ t) ⟨hz_lo, hz_hi⟩
      · rw [if_neg h1]
        by_cases h2 : s ≤ 1 / 2
        · rw [if_pos h2]
          exact hWcol_in_Y (2 - 4 * s) ⟨by linarith, by linarith⟩ t ht
        · rw [if_neg h2]
          by_cases h3 : s ≤ 3 / 4
          · rw [if_pos h3]
            exact hMaps_HS (4 * s - 2) ⟨by linarith, by linarith⟩ t ht
          · rw [if_neg h3]
            exact hWcol_in_Y (4 * s - 3) ⟨by linarith, by linarith [hs.2]⟩ 0 ⟨le_rfl, zero_le_one⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_tot, γ_D, L_K]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        have ha : (1 - 4 * (0 : ℝ)) * t + 4 * (0 : ℝ) * ψ t = t := by ring
        rw [ha]
        rfl
      · dsimp only [H_tot, L_K]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 4)),
            if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
            if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 3 / 4))]
        have ha : 4 * (1 : ℝ) - 3 = 1 := by ring
        rw [ha]
        dsimp only [W_col]
        rw [sub_self, zero_smul, zero_add, one_smul, hψ0]
        rfl
    · intro s hs
      dsimp only [H_tot]
      by_cases h1 : s ≤ 1 / 4
      · simp only [h1, ↓reduceIte]
        have ha0 : (1 - 4 * s) * (0 : ℝ) + 4 * s * ψ 0 = 0 := by rw [hψ0]; ring
        have ha1 : (1 - 4 * s) * (1 : ℝ) + 4 * s * ψ 1 = 1 := by rw [hψ1]; ring
        rw [ha0, ha1]
        dsimp only [γ_D]
        rw [hPoly01 cyc_D]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s ≤ 1 / 2
        · simp only [h2, ↓reduceIte, hWcol_01 (2 - 4 * s)]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s ≤ 3 / 4
          · simp only [h3, ↓reduceIte]
            exact hPer_HS (4 * s - 2) ⟨by linarith, by linarith⟩
          · simp only [h3, ↓reduceIte]

  intro M O_B K tris_D cyc_D hValid hFaces hDisk hWalk hRim hEss hSpec
  obtain ⟨U, hFan⟩ := hPillar1 K.n tris_D cyc_D hDisk hWalk
  obtain ⟨cyc_S, τ, hWalk_S, hTable⟩ :=
    hPillar2 K tris_D cyc_D U hFaces hDisk hWalk hSpec hFan
  have hEss_S :=
    hPillar3 M O_B K tris_D cyc_D (sliceN K tris_D) cyc_S
      (sliceIota K tris_D) τ hValid hFaces hWalk hWalk_S.1 hRim hEss hTable
  exact ⟨cyc_S, hWalk_S, hEss_S⟩


theorem boundary_disk_inward_slice_push : ∀ (M O_B : Set R3) (K : CombMan3)
      (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsOpen O_B →
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
        f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
        (fun t => K.geomMap (polyCycleLoop cyc_D t)) →
      ∃ (N_S : ℕ) (tris_S : List (Finset (Fin N_S))) (cyc_S : List (Fin N_S))
        (ι_S : (Fin N_S → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
        IsCombDisk2 N_S tris_S ∧
        IsBdryCycleWalk2 N_S tris_S cyc_S ∧
        Set.MapsTo ι_S (surf2Carrier N_S tris_S) K.carrier ∧
        Set.InjOn ι_S (surf2Carrier N_S tris_S) ∧
        (∀ f_S ∈ tris_S, ∃ t_K ∈ K.tets,
          ι_S '' (simplexCarrier N_S f_S) ⊆ simplexCarrier K.n (tetFinset t_K)) ∧
        (∀ w ∈ surf2Carrier N_S tris_S,
          ι_S w ∈ K.bdryCarrier ↔ w ∈ surf2BdryCarrier N_S tris_S) ∧
        (∀ w ∈ surf2BdryCarrier N_S tris_S,
          ι_S w ∉ K.newBdryCarrier ∧ K.geomMap (ι_S w) ∈ O_B) ∧
        ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
          (fun t => K.geomMap (ι_S (polyCycleLoop cyc_S t))) :=
by
  intro M O_B K tris_D cyc_D _hOpen hValid hFaces hDisk hWalk hRim hEss
  obtain ⟨hSpec, hLocal⟩ :=
    slice_bdry_isolation_and_local_links M K tris_D hValid hFaces hDisk
  have hEuler :=
    slice_join_euler_characteristic M K tris_D cyc_D hValid hFaces hDisk hWalk
  obtain ⟨hMaps, hInj, hSimp, hBdry, hRim_S⟩ :=
    slice_bary_embedding_and_properness M O_B K tris_D cyc_D
      hValid hFaces hDisk hWalk hRim hSpec
  obtain ⟨cyc_S, hWalk_S, hEss_S⟩ :=
    slice_collar_cycle_and_essentiality M O_B K tris_D cyc_D
      hValid hFaces hDisk hWalk hRim hEss hSpec
  let N_S : ℕ := sliceN K tris_D
  let tris_S : List (Finset (Fin N_S)) := sliceTris K tris_D
  have hLen3 : 3 ≤ cyc_S.length := hWalk_S.1
  have hPos : 0 < cyc_S.length := by omega
  have hBdryNe : (surf2BdryEdges N_S tris_S).Nonempty :=
    ⟨_, hWalk_S.2.2.2 ⟨0, hPos⟩⟩
  let R : Fin N_S → Fin N_S → Prop :=
    fun a b => ∃ e ∈ surf2BdryEdges N_S tris_S, a ∈ e ∧ b ∈ e
  have hRT_symm : ∀ {a b : Fin N_S},
      Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨e, he, h1, h2⟩
      exact Relation.ReflTransGen.head ⟨e, he, h2, h1⟩ ih
  have hPrefix : ∀ (k : ℕ) (hk : k < cyc_S.length),
      Relation.ReflTransGen R (cyc_S[0]'hPos) (cyc_S[k]'hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk1
      have hk : k < cyc_S.length := Nat.lt_of_succ_lt hk1
      have he_k := hWalk_S.2.2.2 ⟨k, hk⟩
      dsimp only at he_k
      have hmod : (k + 1) % cyc_S.length = k + 1 := Nat.mod_eq_of_lt hk1
      have hEqIdx :
          cyc_S[(k + 1) % cyc_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
          cyc_S[k + 1]'hk1 := by
        simp only [hmod]
      have hStep : R (cyc_S[k]'hk) (cyc_S[k + 1]'hk1) := by
        refine ⟨_, he_k, Finset.mem_insert_self _ _, ?_⟩
        rw [← hEqIdx]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact Relation.ReflTransGen.tail (ih hk) hStep
  have hMemIdx : ∀ (L : List (Fin N_S)) (x : Fin N_S), x ∈ L →
      ∃ (i : ℕ) (hi : i < L.length), L[i]'hi = x := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons hd tl ih =>
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih htl
        exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
  have hBdryConn : ∀ u : Fin N_S, (∃ e ∈ surf2BdryEdges N_S tris_S, u ∈ e) →
      ∀ v : Fin N_S, (∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      Relation.ReflTransGen R u v := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := hMemIdx cyc_S u ((hWalk_S.2.2.1 u).mpr hu)
    obtain ⟨j, hj, rfl⟩ := hMemIdx cyc_S v ((hWalk_S.2.2.1 v).mpr hv)
    exact Relation.ReflTransGen.trans (hRT_symm (hPrefix i hi)) (hPrefix j hj)
  rcases hLocal with ⟨h1, h2, h3, h4, h5, h6⟩
  have hDisk_S : IsCombDisk2 N_S tris_S :=
    ⟨h1, h2, h3, h4, h5, h6, hBdryNe, hBdryConn, hEuler⟩
  exact ⟨N_S, tris_S, cyc_S, sliceIota K tris_D,
    hDisk_S, hWalk_S, hMaps, hInj, hSimp, hBdry, hRim_S, hEss_S⟩


theorem f2_poincare_duality_and_top_tower_disk : ∀ (M O_B : Set R3) (m : ℕ) (V : CombMan3) (f_V : GridVert m → Fin V.n),
      IsOpen O_B →
      IsValidCombMan3 M V →
      IsValidGridDiskMap M O_B m V f_V →
      HasTrivialZMod2H1 V →
      ProperEmbeddedDisk M O_B V :=
by
  intro M O_B m V f_V hOpen hValid_V hDisk_V hTriv_V
  have hContGeom : ∀ K : CombMan3, Continuous K.geomMap := by
    intro K
    let L_K : (Fin K.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := K.geomMap
      map_add' := fun x y => by
        simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum]
    }
    exact L_K.continuous_of_finiteDimensional
  have hPush : ∀ (K₁ K₂ : CombMan3) (ι : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₂.n → ℝ)),
      IsSubmanifoldInclusion K₁ K₂ ι →
      ProperEmbeddedDisk M O_B K₁ →
      ProperEmbeddedDisk M O_B K₂ := by
    rintro K₁ K₂ ι ⟨hMaps_ι, hInj_ι, hGeom_ι, hSimp_ι, hBdry_back, hOld_fwd⟩
      ⟨tris, g, hTri, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩
    let g' : ℝ × ℝ → (Fin K₂.n → ℝ) := fun p => ι (g p)
    refine ⟨tris, g', hTri, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ι.continuous_of_finiteDimensional.comp_continuousOn hCont_g
    · intro p₁ hp₁ p₂ hp₂ heq
      exact hInj_g hp₁ hp₂ (hInj_ι (hMaps_g hp₁) (hMaps_g hp₂) heq)
    · intro p hp
      exact hMaps_ι (hMaps_g hp)
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨t₁, ht₁, hSub₁⟩⟩ := hAff_g T hT
      obtain ⟨t₂, ht₂, hSub₂⟩ := hSimp_ι t₁ ht₁
      refine ⟨⟨ι.toAffineMap.comp A_T, ?_⟩, ⟨t₂, ht₂, ?_⟩⟩
      · intro p hp
        change ι (g p) = ι (A_T p)
        rw [hEq_T hp]
      · rintro y ⟨p, hp, rfl⟩
        exact hSub₂ (Set.mem_image_of_mem _ (hSub₁ (Set.mem_image_of_mem _ hp)))
    · intro p hp
      constructor
      · intro hgp'
        exact (hProp_g p hp).mp (hBdry_back (g p) (hMaps_g hp) hgp')
      · intro hmax
        exact (hOld_fwd (g p) ((hProp_g p hp).mpr hmax) (hRim_g p hp hmax).1).1
    · intro p hp hmax
      have hgp_bdry : g p ∈ K₁.bdryCarrier := (hProp_g p hp).mpr hmax
      have hgp_rim := hRim_g p hp hmax
      refine ⟨(hOld_fwd (g p) hgp_bdry hgp_rim.1).2, ?_⟩
      change K₂.geomMap (ι (g p)) ∈ O_B
      rw [hGeom_ι (g p)]
      exact hgp_rim.2
    · have hLoopEq :
          (fun t => K₂.geomMap (g' (sqPerimParam 1 (8 * t)))) =
          (fun t => K₁.geomMap (g (sqPerimParam 1 (8 * t)))) := by
        funext t
        exact hGeom_ι (g (sqPerimParam 1 (8 * t)))
      rw [hLoopEq]
      exact hEss_g
  have hSurfBdrySub : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
    rintro N tris w ⟨e, he_bdry, hw_e⟩
    have he_edge : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, f, hf_mem, he_sub⟩ := (Finset.mem_filter.mp he_edge).2
    refine ⟨f, hf_mem, hw_e.1, hw_e.2.1, ?_⟩
    intro i hi_not_f
    exact hw_e.2.2 i (fun hi_e => hi_not_f (he_sub hi_e))
  have hBdryExist : ∃ f : Finset (Fin V.n), V.isBdryFace f := by
    have hm1 : 1 ≤ m := hDisk_V.1
    let u₀ : GridVert m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    obtain ⟨f_b, hf_old, _⟩ := hDisk_V.2.2.1 u₀ (Or.inl rfl)
    exact ⟨f_b, (hValid_V.2.2.2.2.2.2.2.2.2.2 f_b hf_old).1⟩
  obtain ⟨tris_bdry, hMem_bdry, hSurf_bdry, hTriv_bdry⟩ :=
    comb_man3_f2_lefschetz_bdry_h1_trivial M V hValid_V hTriv_V hBdryExist
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  obtain ⟨K, ι_K, tris_D, cyc_D, hValid_K, hInc_K, hFaces_D, hDisk_D, hWalk_D, hRim_D, hEss_D⟩ :=
    essential_bdry_cap_disk_extraction hDiskParam M O_B m V f_V tris_bdry
      hOpen hValid_V hDisk_V hMem_bdry hSurf_bdry hTriv_bdry
  obtain ⟨N_S, tris_S, cyc_S, ι_S, hDisk_S, hWalk_S, hMaps_S, hInj_S,
      hSimp_S, hBdry_S, hRim_S, hEss_S⟩ :=
    boundary_disk_inward_slice_push M O_B K tris_D cyc_D
      hOpen hValid_K hFaces_D hDisk_D hWalk_D hRim_D hEss_D
  obtain ⟨sqTris, Φ, θ, hSq, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hProp_Φ,
      hCont_θ, hθ0, hθ1, hMaps_θ, hEq_loop⟩ :=
    hDiskParam N_S tris_S cyc_S hDisk_S hWalk_S
  let M_cyc : ℕ := cyc_S.length
  have hM3 : 3 ≤ M_cyc := hWalk_S.1
  have hM_ne : M_cyc ≠ 0 := by omega
  have hM_pos : 0 < M_cyc := by omega
  have hMr_pos : (0 : ℝ) < (M_cyc : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMr_ne : (M_cyc : ℝ) ≠ 0 := ne_of_gt hMr_pos
  have hIdxCongr : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < M_cyc) (h₂ : k₂ < M_cyc),
      k₁ = k₂ → cyc_S[k₁]'h₁ = cyc_S[k₂]'h₂ := by
    rintro k₁ _ h₁ _ rfl
    rfl
  have hLoopUnfold : ∀ u : ℝ,
      let s : ℝ := (M_cyc : ℝ) * (u - (Int.floor u : ℝ))
      let k : ℕ := min (M_cyc - 1) (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      ∀ (hk0 : k < M_cyc) (hk1 : (k + 1) % M_cyc < M_cyc),
        polyCycleLoop cyc_S u = fun j : Fin N_S =>
          (if j = cyc_S[k]'hk0 then 1 - α else 0) +
          (if j = cyc_S[(k + 1) % M_cyc]'hk1 then α else 0) := by
    intro u s k α hk0 hk1
    simp only [polyCycleLoop, show cyc_S.length ≠ 0 from hM_ne, ↓reduceDIte]
    rfl
  have hLoop01 : polyCycleLoop cyc_S 0 = polyCycleLoop cyc_S 1 := by
    have hf0 : (0 : ℝ) - (Int.floor (0 : ℝ) : ℝ) = 0 := by norm_num
    have hf1 : (1 : ℝ) - (Int.floor (1 : ℝ) : ℝ) = 0 := by norm_num
    simp only [polyCycleLoop, show cyc_S.length ≠ 0 from hM_ne, ↓reduceDIte, hf0, hf1]
  have hLoopBdry : ∀ u : ℝ, polyCycleLoop cyc_S u ∈ surf2BdryCarrier N_S tris_S := by
    intro u
    let r : ℝ := u - (Int.floor u : ℝ)
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith [Int.floor_le u]
    have hr1 : r < 1 := by dsimp only [r]; linarith [Int.lt_floor_add_one u]
    let s : ℝ := (M_cyc : ℝ) * r
    have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hMr_pos) hr0
    have hsM : s < (M_cyc : ℝ) := by
      calc s = (M_cyc : ℝ) * r := rfl
        _ < (M_cyc : ℝ) * 1 := mul_lt_mul_of_pos_left hr1 hMr_pos
        _ = (M_cyc : ℝ) := mul_one _
    have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hflM : Int.floor s < (M_cyc : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hsM)
    have htoNat_lt : (Int.floor s).toNat < M_cyc := by omega
    let k : ℕ := min (M_cyc - 1) (Int.floor s).toNat
    have hk_eq : k = (Int.floor s).toNat := min_eq_right (by omega)
    have hk0 : k < M_cyc := by omega
    have hk1 : (k + 1) % M_cyc < M_cyc := Nat.mod_lt _ hM_pos
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by
      rw [hk_eq]
      exact_mod_cast Int.toNat_of_nonneg hfl0
    let α : ℝ := s - (k : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]; rw [hk_real]; linarith [Int.floor_le s]
    have hα1 : α < 1 := by
      dsimp only [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s]
    have h1α0 : 0 ≤ 1 - α := by linarith
    let v₀ : Fin N_S := cyc_S[k]'hk0
    let v₁ : Fin N_S := cyc_S[(k + 1) % M_cyc]'hk1
    have he_mem : ({v₀, v₁} : Finset (Fin N_S)) ∈ surf2BdryEdges N_S tris_S :=
      hWalk_S.2.2.2 ⟨k, hk0⟩
    have hEq := hLoopUnfold u hk0 hk1
    refine ⟨{v₀, v₁}, he_mem, ?_, ?_, ?_⟩
    · intro j
      rw [hEq]
      dsimp only
      refine add_nonneg ?_ ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · rw [hEq]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · intro j hj
      rw [hEq]
      change (if j = v₀ then 1 - α else 0) + (if j = v₁ then α else 0) = 0
      have hj0 : j ≠ v₀ := fun h => hj (by simp [h])
      have hj1 : j ≠ v₁ := fun h => hj (by simp [h])
      simp only [hj0, hj1, ↓reduceIte, add_zero]
  have hLoopCont : ContinuousOn (polyCycleLoop cyc_S) (Set.Icc (0 : ℝ) 1) := by
    let L_seg : ∀ r : ℕ, r < M_cyc → ℝ → (Fin N_S → ℝ) := fun r hr t j =>
      (if j = cyc_S[r]'hr then 1 - ((M_cyc : ℝ) * t - (r : ℝ)) else 0) +
      (if j = cyc_S[(r + 1) % M_cyc]'(Nat.mod_lt _ hM_pos) then (M_cyc : ℝ) * t - (r : ℝ) else 0)
    have hCont_seg : ∀ (r : ℕ) (hr : r < M_cyc), Continuous (L_seg r hr) := by
      intro r hr
      refine continuous_pi fun j => Continuous.add ?_ ?_
      · by_cases h0 : j = cyc_S[r]'hr
        · simp only [h0, ↓reduceIte]
          exact continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)
        · simp only [h0, ↓reduceIte]
          exact continuous_const
      · by_cases h1 : j = cyc_S[(r + 1) % M_cyc]'(Nat.mod_lt _ hM_pos)
        · simp only [h1, ↓reduceIte]
          exact (continuous_const.mul continuous_id).sub continuous_const
        · simp only [h1, ↓reduceIte]
          exact continuous_const
    have hEq_seg : ∀ (r : ℕ) (hr : r < M_cyc),
        Set.EqOn (polyCycleLoop cyc_S) (L_seg r hr)
          (Set.Icc ((r : ℝ) / (M_cyc : ℝ)) (((r + 1 : ℕ) : ℝ) / (M_cyc : ℝ))) := by
      intro r hr t ht
      rcases ht with ⟨ht_lo, ht_hi⟩
      have hMt_lo : (r : ℝ) ≤ (M_cyc : ℝ) * t := by
        linarith [(div_le_iff₀ hMr_pos).mp ht_lo]
      have hMt_hi : (M_cyc : ℝ) * t ≤ ((r + 1 : ℕ) : ℝ) := by
        linarith [(le_div_iff₀ hMr_pos).mp ht_hi]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hr1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      have hr1_le_M : ((r + 1 : ℕ) : ℝ) ≤ (M_cyc : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
      have ht0 : 0 ≤ t := le_trans (div_nonneg hr0 (le_of_lt hMr_pos)) ht_lo
      let s_t : ℝ := (M_cyc : ℝ) * (t - (Int.floor t : ℝ))
      let k_t : ℕ := min (M_cyc - 1) (Int.floor s_t).toNat
      have hk_t0 : k_t < M_cyc := by omega
      have hk_t1 : (k_t + 1) % M_cyc < M_cyc := Nat.mod_lt _ hM_pos
      have hUnf : ∀ j : Fin N_S, polyCycleLoop cyc_S t j =
          (if j = cyc_S[k_t]'hk_t0 then 1 - (s_t - (k_t : ℝ)) else 0) +
          (if j = cyc_S[(k_t + 1) % M_cyc]'hk_t1 then s_t - (k_t : ℝ) else 0) :=
        fun j => congrFun (hLoopUnfold t hk_t0 hk_t1) j
      rcases lt_or_eq_of_le hMt_hi with hMt_lt | hMt_eq
      · have ht_lt1 : t < 1 := by
          have hMt_ltM : (M_cyc : ℝ) * t < (M_cyc : ℝ) * 1 := by linarith
          exact lt_of_mul_lt_mul_left hMt_ltM (le_of_lt hMr_pos)
        have hfl_t : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
        have hs_eq : s_t = (M_cyc : ℝ) * t := by
          dsimp only [s_t]; rw [hfl_t]; ring
        have hfl_s : Int.floor s_t = (r : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]
          refine ⟨by exact_mod_cast hMt_lo, ?_⟩
          have hlt' : (M_cyc : ℝ) * t < (r : ℝ) + 1 := by linarith
          exact_mod_cast hlt'
        have hk_eq : k_t = r := by
          dsimp only [k_t]; rw [hfl_s, Int.toNat_natCast]; omega
        have hv0 : cyc_S[k_t]'hk_t0 = cyc_S[r]'hr := hIdxCongr k_t r hk_t0 hr hk_eq
        have hv1 : cyc_S[(k_t + 1) % M_cyc]'hk_t1 =
            cyc_S[(r + 1) % M_cyc]'(Nat.mod_lt _ hM_pos) :=
          hIdxCongr _ _ hk_t1 _ (by rw [hk_eq])
        funext j
        rw [hUnf j]
        dsimp only [L_seg]
        rw [hv0, hv1, hs_eq, hk_eq]
      · by_cases hr_succ : r + 1 < M_cyc
        · have ht_lt1 : t < 1 := by
            have hMt_ltM : (M_cyc : ℝ) * t < (M_cyc : ℝ) * 1 := by
              have : ((r + 1 : ℕ) : ℝ) < (M_cyc : ℝ) := by exact_mod_cast hr_succ
              linarith
            exact lt_of_mul_lt_mul_left hMt_ltM (le_of_lt hMr_pos)
          have hfl_t : Int.floor t = 0 := by
            rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
          have hs_eq : s_t = ((r + 1 : ℕ) : ℝ) := by
            dsimp only [s_t]; rw [hfl_t]; simp [hMt_eq]
          have hfl_s : Int.floor s_t = ((r + 1 : ℕ) : ℤ) := by
            rw [hs_eq]; exact_mod_cast Int.floor_natCast (r + 1)
          have hk_eq : k_t = r + 1 := by
            dsimp only [k_t]; rw [hfl_s, Int.toNat_natCast]; omega
          have hmod_eq : (r + 1) % M_cyc = r + 1 := Nat.mod_eq_of_lt hr_succ
          have hv0 : cyc_S[k_t]'hk_t0 = cyc_S[(r + 1) % M_cyc]'(Nat.mod_lt _ hM_pos) :=
            hIdxCongr _ _ hk_t0 _ (hk_eq.trans hmod_eq.symm)
          have hα_zero : s_t - (k_t : ℝ) = 0 := by
            rw [hs_eq, hk_eq]; ring
          have hα_one : (M_cyc : ℝ) * t - (r : ℝ) = 1 := by linarith
          funext j
          rw [hUnf j]
          dsimp only [L_seg]
          rw [hα_zero, hα_one, hv0]
          simp only [sub_zero, sub_self, ite_self, add_zero, zero_add]
        · have hr_eq_M : r + 1 = M_cyc := by omega
          have hMt_eqM : (M_cyc : ℝ) * t = (M_cyc : ℝ) * 1 := by
            have : ((r + 1 : ℕ) : ℝ) = (M_cyc : ℝ) := by exact_mod_cast hr_eq_M
            linarith
          have ht_eq1 : t = 1 := mul_left_cancel₀ hMr_ne hMt_eqM
          have hs_eq : s_t = 0 := by
            dsimp only [s_t]; rw [ht_eq1]; norm_num
          have hk_eq : k_t = 0 := by
            dsimp only [k_t]; rw [hs_eq, Int.floor_zero, Int.toNat_zero, Nat.min_zero]
          have hmod0 : (r + 1) % M_cyc = 0 := by rw [hr_eq_M, Nat.mod_self]
          have hv0 : cyc_S[k_t]'hk_t0 = cyc_S[(r + 1) % M_cyc]'(Nat.mod_lt _ hM_pos) :=
            hIdxCongr _ _ hk_t0 _ (hk_eq.trans hmod0.symm)
          have hα_zero : s_t - (k_t : ℝ) = 0 := by
            rw [hs_eq, hk_eq]; norm_num
          have hα_one : (M_cyc : ℝ) * t - (r : ℝ) = 1 := by linarith
          funext j
          rw [hUnf j]
          dsimp only [L_seg]
          rw [hα_zero, hα_one, hv0]
          simp only [sub_zero, sub_self, ite_self, add_zero, zero_add]
    have hPrefix : ∀ n : ℕ, n ≤ M_cyc →
        ContinuousOn (polyCycleLoop cyc_S) (Set.Icc (0 : ℝ) ((n : ℝ) / (M_cyc : ℝ))) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Nat.cast_zero, zero_div, Set.Icc_self]
        exact continuousOn_singleton _ _
      | succ n ih =>
        intro hn1
        have hn : n < M_cyc := Nat.lt_of_succ_le hn1
        have hIccUnion : Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) / (M_cyc : ℝ)) =
            Set.Icc (0 : ℝ) ((n : ℝ) / (M_cyc : ℝ)) ∪
            Set.Icc ((n : ℝ) / (M_cyc : ℝ)) (((n + 1 : ℕ) : ℝ) / (M_cyc : ℝ)) := by
          ext x
          simp only [Set.mem_Icc, Set.mem_union]
          have h0n : (0 : ℝ) ≤ (n : ℝ) / (M_cyc : ℝ) :=
            div_nonneg (Nat.cast_nonneg n) (le_of_lt hMr_pos)
          have hnn1 : (n : ℝ) / (M_cyc : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (M_cyc : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hMr_pos)
            exact_mod_cast (Nat.le_succ n)
          constructor
          · rintro ⟨hx0, hx1⟩
            rcases le_total x ((n : ℝ) / (M_cyc : ℝ)) with hle | hge
            · exact Or.inl ⟨hx0, hle⟩
            · exact Or.inr ⟨hge, hx1⟩
          · rintro (⟨hx0, hle⟩ | ⟨hge, hx1⟩)
            · exact ⟨hx0, le_trans hle hnn1⟩
            · exact ⟨le_trans h0n hge, hx1⟩
        rw [hIccUnion]
        exact (ih (Nat.le_of_lt hn)).union_of_isClosed
          ((hCont_seg n hn).continuousOn.congr (hEq_seg n hn))
          isClosed_Icc isClosed_Icc
    have hFull := hPrefix M_cyc le_rfl
    rwa [div_self hMr_ne] at hFull
  let g_K : ℝ × ℝ → (Fin K.n → ℝ) := fun p => ι_S (Φ p)
  have hPhi_mem : ∀ p ∈ closedSquare2 1, Φ p ∈ surf2Carrier N_S tris_S := by
    intro p hp
    rw [← hImg_Φ]
    exact Set.mem_image_of_mem Φ hp
  have hDiskEmb_K : ProperEmbeddedDisk M O_B K := by
    refine ⟨sqTris, g_K, hSq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ι_S.continuous_of_finiteDimensional.comp_continuousOn hCont_Φ
    · intro p₁ hp₁ p₂ hp₂ heq
      exact hInj_Φ hp₁ hp₂ (hInj_S (hPhi_mem p₁ hp₁) (hPhi_mem p₂ hp₂) heq)
    · intro p hp
      exact hMaps_S (hPhi_mem p hp)
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨f_S, hf_S, hSub_f⟩⟩ := hAff_Φ T hT
      obtain ⟨t_K, ht_K, hSub_t⟩ := hSimp_S f_S hf_S
      refine ⟨⟨ι_S.toAffineMap.comp A_T, ?_⟩, ⟨t_K, ht_K, ?_⟩⟩
      · intro p hp
        change ι_S (Φ p) = ι_S (A_T p)
        rw [hEq_T hp]
      · rintro y ⟨p, hp, rfl⟩
        exact hSub_t (Set.mem_image_of_mem _ (hSub_f (Set.mem_image_of_mem _ hp)))
    · intro p hp
      exact (hBdry_S (Φ p) (hPhi_mem p hp)).trans (hProp_Φ p hp)
    · intro p hp hmax
      exact hRim_S (Φ p) ((hProp_Φ p hp).mpr hmax)
    · rintro ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
      let γ₁ : ℝ → R3 := fun t => K.geomMap (ι_S (polyCycleLoop cyc_S t))
      let H_tot : ℝ × ℝ → R3 := fun p =>
        if p.1 ≤ 1 / 2 then γ₁ ((1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2)
        else H (2 * p.1 - 1, p.2)
      let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hSquareUnion : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = Q₁ ∪ Q₂ := by
        ext p
        simp only [Q₁, Q₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total p.1 (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hle⟩, ht⟩ | ⟨⟨hge, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      have hCont_γ₁ : ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) :=
        ((hContGeom K).comp ι_S.continuous_of_finiteDimensional).comp_continuousOn hLoopCont
      let φ_reparam : ℝ × ℝ → ℝ := fun p => (1 - 2 * p.1) * p.2 + 2 * p.1 * θ p.2
      have hCont_φ : ContinuousOn φ_reparam Q₁ := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 - 2 * p.1) * p.2) Q₁ :=
          ((continuous_const.sub (continuous_const.mul continuous_fst)).mul
            continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × ℝ => 2 * p.1) Q₁ :=
          (continuous_const.mul continuous_fst).continuousOn
        have h3 : ContinuousOn (fun p : ℝ × ℝ => θ p.2) Q₁ :=
          hCont_θ.comp continuous_snd.continuousOn (fun p hp => hp.2)
        exact h1.add (h2.mul h3)
      have hMaps_φ : Set.MapsTo φ_reparam Q₁ (Set.Icc (0 : ℝ) 1) := by
        intro p hp
        rcases hp with ⟨⟨hs0, hs12⟩, ⟨ht0, ht1⟩⟩
        rcases hMaps_θ p.2 ⟨ht0, ht1⟩ with ⟨hθ_lo, hθ_hi⟩
        dsimp only [φ_reparam]
        refine ⟨by nlinarith, by nlinarith⟩
      have hCont_Q₁ : ContinuousOn H_tot Q₁ := by
        refine (hCont_γ₁.comp hCont_φ hMaps_φ).congr ?_
        intro p hp
        dsimp only [H_tot, Function.comp_apply, φ_reparam]
        simp only [hp.1.2, ↓reduceIte]
      have hCont_Q₂ : ContinuousOn H_tot Q₂ := by
        let sh : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1 - 1, p.2)
        have hCont_sh : ContinuousOn sh Q₂ :=
          (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
            continuous_snd).continuousOn
        have hMaps_sh : Set.MapsTo sh Q₂ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          intro p hp
          rcases hp with ⟨⟨hs12, hs1⟩, ht⟩
          exact ⟨⟨by linarith, by linarith⟩, ht⟩
        refine (hCont_H.comp hCont_sh hMaps_sh).congr ?_
        intro p hp
        rcases hp with ⟨⟨hs12, hs1⟩, ht⟩
        dsimp only [H_tot, Function.comp_apply, sh]
        by_cases hle : p.1 ≤ 1 / 2
        · have hp1 : p.1 = 1 / 2 := le_antisymm hle hs12
          simp only [hle, ↓reduceIte]
          rw [hp1]
          have harg1 : (1 - 2 * (1 / 2 : ℝ)) * p.2 + 2 * (1 / 2 : ℝ) * θ p.2 = θ p.2 := by ring
          have harg2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by ring
          rw [harg1, harg2, (hEnd_H p.2 ht).1]
          dsimp only [γ₁, g_K]
          rw [hEq_loop p.2 ht]
        · simp only [hle, ↓reduceIte]
      have hCont_tot : ContinuousOn H_tot (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [hSquareUnion]
        exact hCont_Q₁.union_of_isClosed hCont_Q₂
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      refine hEss_S ⟨H_tot, hCont_tot, ?_, ?_, ?_⟩
      · intro s hs t ht
        dsimp only [H_tot]
        by_cases hle : s ≤ 1 / 2
        · simp only [hle, ↓reduceIte, γ₁]
          let w := polyCycleLoop cyc_S ((1 - 2 * s) * t + 2 * s * θ t)
          have hw_bdry : w ∈ surf2BdryCarrier N_S tris_S := hLoopBdry _
          have hw_car : w ∈ surf2Carrier N_S tris_S := hSurfBdrySub N_S tris_S hw_bdry
          have hι_bdry : ι_S w ∈ K.bdryCarrier := (hBdry_S w hw_car).mpr hw_bdry
          have hι_rim := hRim_S w hw_bdry
          obtain ⟨f_b, hf_bdry, hw_fb⟩ := hι_bdry
          have hf_old : f_b ∈ K.oldBdry := by
            by_contra hf_not_old
            exact hι_rim.1 ⟨f_b, hf_bdry, hf_not_old, hw_fb⟩
          exact ⟨hι_rim.2,
            (hValid_K.2.2.2.2.2.2.2.2.2.2 f_b hf_old).2 (Set.mem_image_of_mem _ hw_fb)⟩
        · simp only [hle, ↓reduceIte]
          exact hMaps_H (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
      · intro t ht
        refine ⟨?_, ?_⟩
        · have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
          dsimp only [H_tot]
          simp only [hle0, ↓reduceIte]
          have harg : (1 - 2 * (0 : ℝ)) * t + 2 * (0 : ℝ) * θ t = t := by ring
          rw [harg]
        · have hnle1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          dsimp only [H_tot]
          simp only [hnle1, ↓reduceIte]
          have harg : 2 * (1 : ℝ) - 1 = 1 := by ring
          rw [harg, (hEnd_H t ht).2]
          dsimp only [g_K, γ₁]
          rw [hEq_loop 0 ⟨le_rfl, zero_le_one⟩, hθ0]
      · intro s hs
        dsimp only [H_tot]
        by_cases hle : s ≤ 1 / 2
        · simp only [hle, ↓reduceIte]
          have harg0 : (1 - 2 * s) * (0 : ℝ) + 2 * s * θ 0 = 0 := by rw [hθ0]; ring
          have harg1 : (1 - 2 * s) * (1 : ℝ) + 2 * s * θ 1 = 1 := by rw [hθ1]; ring
          rw [harg0, harg1]
          dsimp only [γ₁]
          rw [hLoop01]
        · simp only [hle, ↓reduceIte]
          exact hPer_H (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  exact hPush K V ι_K hInc_K hDiskEmb_K


theorem zmod2_bary_cover_fibers_and_bdry : ∀ (M : Set R3) (V V_tilde : CombMan3)
      (p_cov : Fin V_tilde.n → Fin V.n) (τ_cov : Fin V_tilde.n → Fin V_tilde.n),
      IsValidCombMan3 M V →
      IsValidCombMan3 M V_tilde →
      IsZMod2DoubleCover V V_tilde p_cov τ_cov →
      Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier ∧
      Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier ∧
      (∀ z : Fin V_tilde.n → ℝ,
        pushBary τ_cov (pushBary τ_cov z) = z ∧
        pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z ∧
        V.geomMap (pushBary p_cov z) = V_tilde.geomMap z) ∧
      (∀ z ∈ V_tilde.carrier, pushBary τ_cov z ≠ z) ∧
      (∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁)) ∧
      (∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier)) ∧
      (∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V)) :=
by
  intro M V V_tilde p_cov τ_cov hValid_V hValid_til hCov

  have hPushTauApply : ∀ (z : Fin V_tilde.n → ℝ) (j : Fin V_tilde.n),
      pushBary τ_cov z j = z (τ_cov j) := by
    intro z j
    have hFilter : Finset.univ.filter (fun i : Fin V_tilde.n => τ_cov i = j) = {τ_cov j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        rw [← h, (hCov.1 i).1]
      · intro h
        rw [h, (hCov.1 j).1]
    change ∑ i ∈ Finset.univ.filter (fun i => τ_cov i = j), z i = z (τ_cov j)
    rw [hFilter, Finset.sum_singleton]

  have hPushComp : ∀ {n₁ n₂ n₃ : ℕ} (ψ : Fin n₁ → Fin n₂) (φ : Fin n₂ → Fin n₃)
      (z : Fin n₁ → ℝ),
      pushBary φ (pushBary ψ z) = pushBary (fun i => φ (ψ i)) z := by
    intro n₁ n₂ n₃ ψ φ z
    funext k
    let S := Finset.univ.filter (fun i : Fin n₁ => φ (ψ i) = k)
    let T := Finset.univ.filter (fun j : Fin n₂ => φ j = k)
    change ∑ j ∈ T, ∑ i ∈ Finset.univ.filter (fun i => ψ i = j), z i = ∑ i ∈ S, z i
    have hCongr : ∑ j ∈ T, ∑ i ∈ Finset.univ.filter (fun i => ψ i = j), z i =
        ∑ j ∈ T, ∑ i ∈ S.filter (fun i => ψ i = j), z i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_eq : φ j = k := (Finset.mem_filter.mp hj).2
      have hSet : Finset.univ.filter (fun i : Fin n₁ => ψ i = j) =
          S.filter (fun i : Fin n₁ => ψ i = j) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h, hj_eq], h⟩, fun h => h.2⟩
      rw [hSet]
    rw [hCongr]
    have hMaps : ∀ i ∈ S, ψ i ∈ T := by
      intro i hi
      dsimp only [S, T] at hi ⊢
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    exact Finset.sum_fiberwise_of_maps_to hMaps z

  have hC3 : ∀ z : Fin V_tilde.n → ℝ,
      pushBary τ_cov (pushBary τ_cov z) = z ∧
      pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z ∧
      V.geomMap (pushBary p_cov z) = V_tilde.geomMap z := by
    intro z
    refine ⟨?_, ?_, ?_⟩
    · funext j
      rw [hPushTauApply, hPushTauApply, (hCov.1 j).1]
    · rw [hPushComp]
      have hpt : (fun i : Fin V_tilde.n => p_cov (τ_cov i)) = p_cov := by
        funext i
        exact (hCov.1 i).2.2
      rw [hpt]
    · change ∑ u : Fin V.n, (∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), z i) • V.pos u =
        ∑ i : Fin V_tilde.n, (z i) • V_tilde.pos i
      have hStep : ∑ u : Fin V.n, (∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), z i) • V.pos u =
          ∑ u : Fin V.n, ∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), (z i) • V_tilde.pos i := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpi : p_cov i = u := (Finset.mem_filter.mp hi).2
        rw [← hpi, ← hCov.2.2.1 i]
      rw [hStep]
      exact Finset.sum_fiberwise Finset.univ p_cov (fun i => (z i) • V_tilde.pos i)

  have hSimpIff : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ simplexCarrier n s ↔
        (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧ (∀ i : Fin n, 0 < w i → i ∈ s) := by
    intro n s w
    constructor
    · rintro ⟨hw0, hw1, hws⟩
      refine ⟨hw0, hw1, fun i hi => ?_⟩
      by_contra hnot
      have hz := hws i hnot
      linarith
    · rintro ⟨hw0, hw1, hsupp⟩
      refine ⟨hw0, hw1, fun i hnot => ?_⟩
      have hle : w i ≤ 0 := not_lt.mp (fun hpos => hnot (hsupp i hpos))
      exact le_antisymm hle (hw0 i)

  have hExistsPos : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ simplexCarrier n s → ∃ i ∈ s, 0 < w i := by
    intro n s w hw
    have hw' := hSimpIff.mp hw
    by_contra hno
    have hall0 : ∀ i : Fin n, w i = 0 := by
      intro i
      have hnotpos : ¬ (0 < w i) := fun hpos => hno ⟨i, hw'.2.2 i hpos, hpos⟩
      exact le_antisymm (not_lt.mp hnotpos) (hw'.1 i)
    have hsum0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
    linarith [hw'.2.1]

  have hPosPushIff : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) {z : Fin n₁ → ℝ},
      (∀ i : Fin n₁, 0 ≤ z i) →
      ∀ j : Fin n₂, 0 < pushBary φ z j ↔ ∃ i : Fin n₁, φ i = j ∧ 0 < z i := by
    intro n₁ n₂ φ z hz0 j
    constructor
    · intro hj
      by_contra hno
      have hall0 : ∀ i ∈ Finset.univ.filter (fun i : Fin n₁ => φ i = j), z i = 0 := by
        intro i hi
        have hφi : φ i = j := (Finset.mem_filter.mp hi).2
        have hnotpos : ¬ (0 < z i) := fun hpos => hno ⟨i, hφi, hpos⟩
        exact le_antisymm (not_lt.mp hnotpos) (hz0 i)
      have hsum0 : pushBary φ z j = 0 := Finset.sum_eq_zero hall0
      linarith
    · rintro ⟨i, hφi, hpos⟩
      have hmem : i ∈ Finset.univ.filter (fun k : Fin n₁ => φ k = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hφi⟩
      have hle : z i ≤ pushBary φ z j :=
        Finset.single_le_sum (fun k _ => hz0 k) hmem
      exact lt_of_lt_of_le hpos hle

  have hPushSimp : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) {s : Finset (Fin n₁)} {z : Fin n₁ → ℝ},
      z ∈ simplexCarrier n₁ s → pushBary φ z ∈ simplexCarrier n₂ (s.image φ) := by
    intro n₁ n₂ φ s z hz
    have hz' := hSimpIff.mp hz
    rw [hSimpIff]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact Finset.sum_nonneg (fun i _ => hz'.1 i)
    · calc ∑ j : Fin n₂, pushBary φ z j
          = ∑ j : Fin n₂, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), z i := rfl
        _ = ∑ i : Fin n₁, z i := Finset.sum_fiberwise Finset.univ φ z
        _ = 1 := hz'.2.1
    · intro j hj
      obtain ⟨i, hφi, hzi⟩ := (hPosPushIff φ hz'.1 j).mp hj
      exact hφi ▸ Finset.mem_image_of_mem φ (hz'.2.2 i hzi)

  have hC7 : ∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
      (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
        simplexCarrier V.n (tetFinset t_V) := by
    intro t_til ht_til
    obtain ⟨t_V, ht_V, ht_eq⟩ := List.mem_map.mp (hCov.2.2.2.1 t_til ht_til).1
    refine ⟨t_V, ht_V, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [ht_eq]
    exact hPushSimp p_cov hz

  have hC1 : Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier := by
    rintro z ⟨t_til, ht_til, hz⟩
    obtain ⟨t_V, ht_V, hSub⟩ := hC7 t_til ht_til
    exact ⟨t_V, ht_V, hSub (Set.mem_image_of_mem _ hz)⟩

  have hC2 : Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier := by
    rintro z ⟨t_til, ht_til, hz⟩
    obtain ⟨t_τ, ht_τ, ht_eq⟩ := List.mem_map.mp (hCov.2.2.2.1 t_til ht_til).2
    refine ⟨t_τ, ht_τ, ?_⟩
    rw [ht_eq]
    exact hPushSimp τ_cov hz

  let starVerts : Fin V_tilde.n → Set (Fin V_tilde.n) :=
    fun w₀ => {w | ∃ t ∈ V_tilde.tets, w₀ ∈ tetFinset t ∧ w ∈ tetFinset t}
  let deltaVec : ∀ {n : ℕ}, Fin n → Fin n → ℝ :=
    fun w i => if i = w then 1 else 0

  have hDeltaSimp : ∀ {n : ℕ} {s : Finset (Fin n)} (w : Fin n),
      w ∈ s → deltaVec w ∈ simplexCarrier n s := by
    intro n s w hw
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [deltaVec]
      split_ifs <;> norm_num
    · dsimp only [deltaVec]
      exact Fintype.sum_ite_eq' w (fun _ => (1 : ℝ))
    · intro i hi_not
      have hi_ne : i ≠ w := fun h => hi_not (h ▸ hw)
      simp only [deltaVec, hi_ne, ↓reduceIte]

  have hPushDelta : ∀ w : Fin V_tilde.n, pushBary p_cov (deltaVec w) = deltaVec (p_cov w) := by
    intro w
    funext u
    change ∑ i ∈ Finset.univ.filter (fun i => p_cov i = u), (if i = w then (1 : ℝ) else 0) =
      if u = p_cov w then 1 else 0
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

  have hStarInj : ∀ w₀ : Fin V_tilde.n, Set.InjOn p_cov (starVerts w₀) := by
    rintro w₀ w₁ ⟨t₁, ht₁, hw₀₁, hw₁⟩ w₂ ⟨t₂, ht₂, hw₀₂, hw₂⟩ hp
    have hd₁ : deltaVec w₁ ∈ V_tilde.closedStar w₀ := ⟨t₁, ht₁, hw₀₁, hDeltaSimp w₁ hw₁⟩
    have hd₂ : deltaVec w₂ ∈ V_tilde.closedStar w₀ := ⟨t₂, ht₂, hw₀₂, hDeltaSimp w₂ hw₂⟩
    have hPushEq : pushBary p_cov (deltaVec w₁) = pushBary p_cov (deltaVec w₂) := by
      rw [hPushDelta, hPushDelta, hp]
    have hdEq : deltaVec w₁ = deltaVec w₂ := (hCov.2.2.2.2.2.1 w₀).injOn hd₁ hd₂ hPushEq
    have hEval : deltaVec w₁ w₁ = deltaVec w₂ w₁ := congrFun hdEq w₁
    dsimp only [deltaVec] at hEval
    simp only [↓reduceIte] at hEval
    by_contra hne
    simp only [hne, ↓reduceIte] at hEval
    norm_num at hEval

  have hC4 : ∀ z ∈ V_tilde.carrier, pushBary τ_cov z ≠ z := by
    rintro z ⟨t, ht, hz⟩ hEq
    obtain ⟨w₁, hw₁_mem, hw₁_pos⟩ := hExistsPos hz
    have hτ_not : τ_cov w₁ ∉ tetFinset t := by
      intro hτ_mem
      have hs₁ : w₁ ∈ starVerts w₁ := ⟨t, ht, hw₁_mem, hw₁_mem⟩
      have hs₂ : τ_cov w₁ ∈ starVerts w₁ := ⟨t, ht, hw₁_mem, hτ_mem⟩
      have heq_w : τ_cov w₁ = w₁ := hStarInj w₁ hs₂ hs₁ (hCov.1 w₁).2.2
      exact (hCov.1 w₁).2.1 heq_w
    have hz_τ : z (τ_cov w₁) = 0 := hz.2.2 (τ_cov w₁) hτ_not
    have hEval : pushBary τ_cov z w₁ = z w₁ := congrFun hEq w₁
    rw [hPushTauApply, hz_τ] at hEval
    linarith

  have hC5 : ∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
      pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁) := by
    rintro z₁ ⟨t₁, ht₁, hz₁⟩ z₂ ⟨t₂, ht₂, hz₂⟩
    constructor
    · intro hEq
      obtain ⟨w₁, hw₁_t₁, hw₁_pos⟩ := hExistsPos hz₁
      have hp_pos₁ : 0 < pushBary p_cov z₁ (p_cov w₁) :=
        (hPosPushIff p_cov hz₁.1 (p_cov w₁)).mpr ⟨w₁, rfl, hw₁_pos⟩
      have hp_pos₂ : 0 < pushBary p_cov z₂ (p_cov w₁) := hEq ▸ hp_pos₁
      obtain ⟨w₂, hp₁₂, hw₂_pos⟩ := (hPosPushIff p_cov hz₂.1 (p_cov w₁)).mp hp_pos₂
      have hw₂_t₂ : w₂ ∈ tetFinset t₂ := (hSimpIff.mp hz₂).2.2 w₂ hw₂_pos
      obtain ⟨w, _, hw_fiber⟩ := hCov.2.1 (p_cov w₁)
      have hw₁_or : w₁ = w ∨ w₁ = τ_cov w := (hw_fiber w₁).mp rfl
      have hw₂_or : w₂ = w ∨ w₂ = τ_cov w := (hw_fiber w₂).mp hp₁₂
      have hw₂_cases : w₂ = w₁ ∨ w₂ = τ_cov w₁ := by
        rcases hw₁_or with hw₁_eq | hw₁_eq <;> rcases hw₂_or with hw₂_eq | hw₂_eq
        · exact Or.inl (hw₂_eq.trans hw₁_eq.symm)
        · exact Or.inr (hw₂_eq.trans (congrArg τ_cov hw₁_eq.symm))
        · refine Or.inr ?_
          rw [hw₁_eq, (hCov.1 w).1, hw₂_eq]
        · exact Or.inl (hw₂_eq.trans hw₁_eq.symm)
      rcases hw₂_cases with hw₂_eq | hw₂_eq
      · rw [hw₂_eq] at hw₂_t₂
        have hs₁ : z₁ ∈ V_tilde.closedStar w₁ := ⟨t₁, ht₁, hw₁_t₁, hz₁⟩
        have hs₂ : z₂ ∈ V_tilde.closedStar w₁ := ⟨t₂, ht₂, hw₂_t₂, hz₂⟩
        exact Or.inl ((hCov.2.2.2.2.2.1 w₁).injOn hs₁ hs₂ hEq)
      · rw [hw₂_eq] at hw₂_t₂
        obtain ⟨t_τ, ht_τ, ht_τ_eq⟩ := List.mem_map.mp (hCov.2.2.2.1 t₁ ht₁).2
        have hw₁_τ : τ_cov w₁ ∈ tetFinset t_τ := by
          rw [ht_τ_eq]
          exact Finset.mem_image_of_mem τ_cov hw₁_t₁
        have hz₁_τ : pushBary τ_cov z₁ ∈ simplexCarrier V_tilde.n (tetFinset t_τ) := by
          rw [ht_τ_eq]
          exact hPushSimp τ_cov hz₁
        have hs₁_τ : pushBary τ_cov z₁ ∈ V_tilde.closedStar (τ_cov w₁) :=
          ⟨t_τ, ht_τ, hw₁_τ, hz₁_τ⟩
        have hs₂ : z₂ ∈ V_tilde.closedStar (τ_cov w₁) := ⟨t₂, ht₂, hw₂_t₂, hz₂⟩
        have hEq' : pushBary p_cov z₂ = pushBary p_cov (pushBary τ_cov z₁) :=
          hEq.symm.trans ((hC3 z₁).2.1).symm
        exact Or.inr ((hCov.2.2.2.2.2.1 (τ_cov w₁)).injOn hs₂ hs₁_τ hEq')
    · rintro (rfl | rfl)
      · rfl
      · exact ((hC3 z₁).2.1).symm

  have hTetCard : ∀ {K : CombMan3}, IsValidCombMan3 M K →
      ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
    intro K hValid t ht
    have hdet : 0 < det3Vec (K.pos t.2.1 - K.pos t.1)
        (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) :=
      hValid.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h
      have h0 : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have hTetInj : ∀ {K : CombMan3}, IsValidCombMan3 M K →
      ∀ {t₁ t₂}, t₁ ∈ K.tets → t₂ ∈ K.tets → tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
    have hAux : ∀ {n : ℕ} (L : List (Fin n × Fin n × Fin n × Fin n)),
        (L.map tetFinset).Nodup → ∀ {t₁ t₂}, t₁ ∈ L → t₂ ∈ L →
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
      intro n L
      induction L with
      | nil =>
        intro _ _ _ ht₁
        cases ht₁
      | cons a as ih =>
        intro hnd t₁ t₂ ht₁ ht₂ heq
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · rfl
        · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem ht₂'))
        · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem ht₁'))
        · exact ih hnd.2 ht₁' ht₂' heq
    intro K hValid t₁ t₂ ht₁ ht₂ heq
    exact hAux K.tets hValid.2.1 ht₁ ht₂ heq

  have hNodupFilterLen1 : ∀ {K : CombMan3}, IsValidCombMan3 M K →
      ∀ (f : Finset (Fin K.n)),
        (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ↔
          ∃ t₀ ∈ K.tets, f ⊆ tetFinset t₀ ∧ ∀ t ∈ K.tets, f ⊆ tetFinset t → t = t₀ := by
    intro K hValid f
    let L := K.tets.filter (fun t => decide (f ⊆ tetFinset t))
    have hNd : L.Nodup := (hValid.2.1.of_map tetFinset).filter _
    change L.length = 1 ↔ ∃ t₀ ∈ K.tets, f ⊆ tetFinset t₀ ∧ ∀ t ∈ K.tets, f ⊆ tetFinset t → t = t₀
    constructor
    · intro hlen
      cases hL : L with
      | nil =>
        rw [hL] at hlen
        simp at hlen
      | cons t₀ rest =>
        cases rest with
        | nil =>
          have ht₀_L : t₀ ∈ L := by rw [hL]; exact List.mem_singleton_self t₀
          rcases List.mem_filter.mp ht₀_L with ⟨ht₀, hf₀⟩
          refine ⟨t₀, ht₀, of_decide_eq_true hf₀, fun t ht hf => ?_⟩
          have ht_L : t ∈ L := List.mem_filter.mpr ⟨ht, decide_eq_true hf⟩
          rw [hL] at ht_L
          exact List.mem_singleton.mp ht_L
        | cons t₁ rest' =>
          rw [hL] at hlen
          simp at hlen
    · rintro ⟨t₀, ht₀, hf₀, hUniq⟩
      have ht₀_L : t₀ ∈ L := List.mem_filter.mpr ⟨ht₀, decide_eq_true hf₀⟩
      cases hL : L with
      | nil =>
        rw [hL] at ht₀_L
        cases ht₀_L
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          exfalso
          rw [hL, List.nodup_cons] at hNd
          have ha_L : a ∈ L := by rw [hL]; exact List.mem_cons_self
          have hb_L : b ∈ L := by rw [hL]; exact List.mem_cons_of_mem a List.mem_cons_self
          rcases List.mem_filter.mp ha_L with ⟨ha_t, ha_f⟩
          rcases List.mem_filter.mp hb_L with ⟨hb_t, hb_f⟩
          have ha_eq : a = t₀ := hUniq a ha_t (of_decide_eq_true ha_f)
          have hb_eq : b = t₀ := hUniq b hb_t (of_decide_eq_true hb_f)
          exact hNd.1 (ha_eq.trans hb_eq.symm ▸ List.mem_cons_self)

  have hLiftStarTet : ∀ (w₀ : Fin V_tilde.n) (t_V : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t_V ∈ V.tets → p_cov w₀ ∈ tetFinset t_V →
      ∃ t_til ∈ V_tilde.tets,
        w₀ ∈ tetFinset t_til ∧ (tetFinset t_til).image p_cov = tetFinset t_V := by
    intro w₀ t_V ht_V hpw₀
    let b_V : Fin V.n → ℝ := fun u => if u ∈ tetFinset t_V then (1 / 4 : ℝ) else 0
    have hb_simp : b_V ∈ simplexCarrier V.n (tetFinset t_V) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u
        dsimp only [b_V]
        split_ifs <;> norm_num
      · dsimp only [b_V]
        rw [Fintype.sum_ite_mem (tetFinset t_V) (fun _ => (1 / 4 : ℝ)),
            Finset.sum_const, hTetCard hValid_V t_V ht_V, nsmul_eq_mul]
        norm_num
      · intro u hu_not
        simp only [b_V, hu_not, ↓reduceIte]
    have hb_star : b_V ∈ V.closedStar (p_cov w₀) := ⟨t_V, ht_V, hpw₀, hb_simp⟩
    obtain ⟨z_b, ⟨t_til, ht_til, hw₀_mem, hz_b⟩, hz_eq⟩ := (hCov.2.2.2.2.2.1 w₀).surjOn hb_star
    have hb_img : b_V ∈ simplexCarrier V.n ((tetFinset t_til).image p_cov) := by
      rw [← hz_eq]
      exact hPushSimp p_cov hz_b
    have hSub : tetFinset t_V ⊆ (tetFinset t_til).image p_cov := by
      intro u hu
      by_contra hu_not
      have h0 : b_V u = 0 := hb_img.2.2 u hu_not
      simp only [b_V, hu, ↓reduceIte] at h0
      norm_num at h0
    have hCardLe : ((tetFinset t_til).image p_cov).card ≤ (tetFinset t_V).card := by
      calc ((tetFinset t_til).image p_cov).card
          ≤ (tetFinset t_til).card := Finset.card_image_le
        _ = 4 := hTetCard hValid_til t_til ht_til
        _ = (tetFinset t_V).card := (hTetCard hValid_V t_V ht_V).symm
    have hEqSet : tetFinset t_V = (tetFinset t_til).image p_cov :=
      Finset.eq_of_subset_of_card_le hSub hCardLe
    exact ⟨t_til, ht_til, hw₀_mem, hEqSet.symm⟩

  have hBdryFaceIff : ∀ (w₀ : Fin V_tilde.n) (f_til : Finset (Fin V_tilde.n)),
      w₀ ∈ f_til → (f_til : Set (Fin V_tilde.n)) ⊆ starVerts w₀ →
      (V_tilde.isBdryFace f_til ↔ V.isBdryFace (f_til.image p_cov)) := by
    intro w₀ f_til hw₀_f hf_star
    let f_V := f_til.image p_cov
    have hCardEq : f_V.card = f_til.card :=
      Finset.card_image_of_injOn ((hStarInj w₀).mono hf_star)
    have hBwdContain : ∀ t_V ∈ V.tets, f_V ⊆ tetFinset t_V →
        ∃ t_til ∈ V_tilde.tets,
          w₀ ∈ tetFinset t_til ∧
          (tetFinset t_til).image p_cov = tetFinset t_V ∧
          f_til ⊆ tetFinset t_til := by
      intro t_V ht_V hf_V_sub
      have hpw₀ : p_cov w₀ ∈ tetFinset t_V :=
        hf_V_sub (Finset.mem_image_of_mem p_cov hw₀_f)
      obtain ⟨t_til, ht_til, hw₀_t, ht_img⟩ := hLiftStarTet w₀ t_V ht_V hpw₀
      refine ⟨t_til, ht_til, hw₀_t, ht_img, ?_⟩
      intro w hw
      have hp_mem : p_cov w ∈ (tetFinset t_til).image p_cov := by
        rw [ht_img]
        exact hf_V_sub (Finset.mem_image_of_mem p_cov hw)
      obtain ⟨w', hw'_t, hpw'⟩ := Finset.mem_image.mp hp_mem
      have hw_star : w ∈ starVerts w₀ := hf_star hw
      have hw'_star : w' ∈ starVerts w₀ := ⟨t_til, ht_til, hw₀_t, hw'_t⟩
      have hww' : w' = w := hStarInj w₀ hw'_star hw_star hpw'
      exact hww' ▸ hw'_t
    dsimp only [CombMan3.isBdryFace]
    rw [hNodupFilterLen1 hValid_til f_til, hNodupFilterLen1 hValid_V f_V, hCardEq]
    constructor
    · rintro ⟨hcard, t_til₀, ht_til₀, hf_til₀, hUniq_til⟩
      obtain ⟨t_V₀, ht_V₀, ht_V₀_eq⟩ := List.mem_map.mp (hCov.2.2.2.1 t_til₀ ht_til₀).1
      have hf_V₀ : f_V ⊆ tetFinset t_V₀ := by
        rw [ht_V₀_eq]
        exact Finset.image_subset_image hf_til₀
      refine ⟨hcard, t_V₀, ht_V₀, hf_V₀, fun t_V ht_V hf_V_sub => ?_⟩
      obtain ⟨t_til, ht_til, _, ht_img, hf_til_sub⟩ := hBwdContain t_V ht_V hf_V_sub
      have ht_eq : t_til = t_til₀ := hUniq_til t_til ht_til hf_til_sub
      apply hTetInj hValid_V ht_V ht_V₀
      rw [← ht_img, ht_eq, ht_V₀_eq]
    · rintro ⟨hcard, t_V₀, ht_V₀, hf_V₀, hUniq_V⟩
      obtain ⟨t_til₀, ht_til₀, hw₀_t₀, ht_img₀, hf_til₀⟩ := hBwdContain t_V₀ ht_V₀ hf_V₀
      refine ⟨hcard, t_til₀, ht_til₀, hf_til₀, fun t_til ht_til hf_til_sub => ?_⟩
      have hw₀_t : w₀ ∈ tetFinset t_til := hf_til_sub hw₀_f
      obtain ⟨t_V, ht_V, ht_V_eq⟩ := List.mem_map.mp (hCov.2.2.2.1 t_til ht_til).1
      have hf_V_sub : f_V ⊆ tetFinset t_V := by
        rw [ht_V_eq]
        exact Finset.image_subset_image hf_til_sub
      have htV_eq : t_V = t_V₀ := hUniq_V t_V ht_V hf_V_sub
      have hImgEq : (tetFinset t_til).image p_cov = (tetFinset t_til₀).image p_cov := by
        rw [← ht_V_eq, htV_eq, ht_img₀]
      have hFinEq : tetFinset t_til = tetFinset t_til₀ := by
        apply Finset.Subset.antisymm
        · intro w hw
          obtain ⟨w', hw', hpw'⟩ := Finset.mem_image.mp (hImgEq ▸ Finset.mem_image_of_mem p_cov hw)
          have hww' : w' = w :=
            hStarInj w₀ ⟨t_til₀, ht_til₀, hw₀_t₀, hw'⟩ ⟨t_til, ht_til, hw₀_t, hw⟩ hpw'
          exact hww' ▸ hw'
        · intro w hw
          obtain ⟨w', hw', hpw'⟩ :=
            Finset.mem_image.mp (hImgEq.symm ▸ Finset.mem_image_of_mem p_cov hw)
          have hww' : w' = w :=
            hStarInj w₀ ⟨t_til, ht_til, hw₀_t, hw'⟩ ⟨t_til₀, ht_til₀, hw₀_t₀, hw⟩ hpw'
          exact hww' ▸ hw'
      exact hTetInj hValid_til ht_til ht_til₀ hFinEq

  have hC6 : ∀ z ∈ V_tilde.carrier,
      (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
      (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier) := by
    rintro z ⟨t₀, ht₀, hz⟩
    obtain ⟨w₀, hw₀_t₀, hw₀_pos⟩ := hExistsPos hz
    have hz_supp : ∀ w : Fin V_tilde.n, 0 < z w → w ∈ starVerts w₀ :=
      fun w hw => ⟨t₀, ht₀, hw₀_t₀, (hSimpIff.mp hz).2.2 w hw⟩
    have hFacePush : ∀ f_til : Finset (Fin V_tilde.n),
        V_tilde.isBdryFace f_til → z ∈ simplexCarrier V_tilde.n f_til →
        V.isBdryFace (f_til.image p_cov) ∧
          pushBary p_cov z ∈ simplexCarrier V.n (f_til.image p_cov) := by
      intro f_til hBdry hz_f
      have hw₀_f : w₀ ∈ f_til := (hSimpIff.mp hz_f).2.2 w₀ hw₀_pos
      obtain ⟨t_til₁, ht_til₁, hf_sub, _⟩ := (hNodupFilterLen1 hValid_til f_til).mp hBdry.2
      have hf_star : (f_til : Set (Fin V_tilde.n)) ⊆ starVerts w₀ :=
        fun w hw => ⟨t_til₁, ht_til₁, hf_sub hw₀_f, hf_sub hw⟩
      exact ⟨(hBdryFaceIff w₀ f_til hw₀_f hf_star).mp hBdry, hPushSimp p_cov hz_f⟩
    have hFaceLift : ∀ f_V : Finset (Fin V.n),
        V.isBdryFace f_V → pushBary p_cov z ∈ simplexCarrier V.n f_V →
        ∃ f_til : Finset (Fin V_tilde.n),
          f_til.image p_cov = f_V ∧
          V_tilde.isBdryFace f_til ∧
          z ∈ simplexCarrier V_tilde.n f_til := by
      intro f_V hBdry_V hpz_f
      have hpz_supp := (hSimpIff.mp hpz_f).2.2
      have hpw₀_pos : 0 < pushBary p_cov z (p_cov w₀) :=
        (hPosPushIff p_cov hz.1 (p_cov w₀)).mpr ⟨w₀, rfl, hw₀_pos⟩
      have hpw₀_fV : p_cov w₀ ∈ f_V := hpz_supp (p_cov w₀) hpw₀_pos
      obtain ⟨t_V₀, ht_V₀, hf_V_sub, _⟩ := (hNodupFilterLen1 hValid_V f_V).mp hBdry_V.2
      obtain ⟨t_til₀, ht_til₀, hw₀_t_til₀, ht_til₀_img⟩ :=
        hLiftStarTet w₀ t_V₀ ht_V₀ (hf_V_sub hpw₀_fV)
      let f_til : Finset (Fin V_tilde.n) :=
        (tetFinset t_til₀).filter (fun w => p_cov w ∈ f_V)
      have hw₀_ftil : w₀ ∈ f_til := Finset.mem_filter.mpr ⟨hw₀_t_til₀, hpw₀_fV⟩
      have hftil_star : (f_til : Set (Fin V_tilde.n)) ⊆ starVerts w₀ :=
        fun w hw => ⟨t_til₀, ht_til₀, hw₀_t_til₀, (Finset.mem_filter.mp hw).1⟩
      have hftil_img : f_til.image p_cov = f_V := by
        apply Finset.Subset.antisymm
        · intro u hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          exact (Finset.mem_filter.mp hw).2
        · intro u hu
          have hu_img : u ∈ (tetFinset t_til₀).image p_cov := by
            rw [ht_til₀_img]
            exact hf_V_sub hu
          obtain ⟨w, hw_t, rfl⟩ := Finset.mem_image.mp hu_img
          exact Finset.mem_image_of_mem p_cov (Finset.mem_filter.mpr ⟨hw_t, hu⟩)
      have hBdry_til : V_tilde.isBdryFace f_til :=
        (hBdryFaceIff w₀ f_til hw₀_ftil hftil_star).mpr (hftil_img.symm ▸ hBdry_V)
      have hz_ftil : z ∈ simplexCarrier V_tilde.n f_til := by
        rw [hSimpIff]
        refine ⟨hz.1, hz.2.1, fun w hw_pos => ?_⟩
        have hpw_pos : 0 < pushBary p_cov z (p_cov w) :=
          (hPosPushIff p_cov hz.1 (p_cov w)).mpr ⟨w, rfl, hw_pos⟩
        have hpw_img : p_cov w ∈ f_til.image p_cov := by
          rw [hftil_img]
          exact hpz_supp (p_cov w) hpw_pos
        obtain ⟨w', hw'_ftil, hpw'⟩ := Finset.mem_image.mp hpw_img
        have hww' : w' = w := hStarInj w₀ (hftil_star hw'_ftil) (hz_supp w hw_pos) hpw'
        exact hww' ▸ hw'_ftil
      exact ⟨f_til, hftil_img, hBdry_til, hz_ftil⟩
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨f_V, hBdry_V, hpz_f⟩
        obtain ⟨f_til, _, hBdry_til, hz_ftil⟩ := hFaceLift f_V hBdry_V hpz_f
        exact ⟨f_til, hBdry_til, hz_ftil⟩
      · rintro ⟨f_til, hBdry_til, hz_ftil⟩
        obtain ⟨hBdry_V, hpz_f⟩ := hFacePush f_til hBdry_til hz_ftil
        exact ⟨f_til.image p_cov, hBdry_V, hpz_f⟩
    · constructor
      · rintro ⟨f_V, hBdry_V, hNotOld_V, hpz_f⟩
        obtain ⟨f_til, hftil_img, hBdry_til, hz_ftil⟩ := hFaceLift f_V hBdry_V hpz_f
        have hNotOld_til : f_til ∉ V_tilde.oldBdry := by
          intro hOld_til
          exact hNotOld_V (hftil_img ▸ ((hCov.2.2.2.2.2.2 f_til).mp hOld_til).2)
        exact ⟨f_til, hBdry_til, hNotOld_til, hz_ftil⟩
      · rintro ⟨f_til, hBdry_til, hNotOld_til, hz_ftil⟩
        obtain ⟨hBdry_V, hpz_f⟩ := hFacePush f_til hBdry_til hz_ftil
        have hNotOld_V : f_til.image p_cov ∉ V.oldBdry := by
          intro hOld_V
          exact hNotOld_til ((hCov.2.2.2.2.2.2 f_til).mpr ⟨hBdry_til, hOld_V⟩)
        exact ⟨f_til.image p_cov, hBdry_V, hNotOld_V, hpz_f⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩


theorem polyhedral_deck_pieces_and_sep : ∀ (M : Set R3) (V_tilde : CombMan3) (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
      (cells_til : List PolyCell3) (B_til : R3 → (Fin V_tilde.n → ℝ)),
      IsValidCombMan3 M V_tilde →
      Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier →
      (∀ z : Fin V_tilde.n → ℝ,
        pushBary τ_cov (pushBary τ_cov z) = z ∧
        V_tilde.geomMap (pushBary τ_cov z) = V_tilde.geomMap z) →
      (∀ z ∈ V_tilde.carrier, pushBary τ_cov z ≠ z) →
      (∀ z ∈ V_tilde.carrier,
        pushBary τ_cov z ∈ V_tilde.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) →
      ContinuousOn B_til (closedCube3 1) →
      Set.InjOn B_til (closedCube3 1) →
      Set.MapsTo B_til (closedCube3 1) V_tilde.carrier →
      IsPolyCellPartition (closedCube3 1) cells_til →
      (∀ H ∈ cells_til,
        (∃ A : R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ), Set.EqOn B_til A (polyCellSet H)) ∧
        (∃ t ∈ V_tilde.tets, B_til '' (polyCellSet H) ⊆ simplexCarrier V_tilde.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, B_til x ∈ V_tilde.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      ∃ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
        (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
        0 < d₀ ∧ d₀ < 1 / 2 ∧
        IsCompact D_til ∧
        D_til ⊆ closedCube3 1 ∧
        D_til = {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} ∧
        (∀ P ∈ deckPieces,
          polyCellSet P.1 ⊆ closedCube3 1 ∧
          Function.Bijective P.2 ∧
          Set.EqOn Θ P.2 (polyCellSet P.1)) ∧
        ContinuousOn Θ D_til ∧
        Set.MapsTo Θ D_til D_til ∧
        (∀ x ∈ D_til, Θ (Θ x) = x ∧ ∃ i : Fin 3, d₀ ≤ |Θ x i - x i|) ∧
        (∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1) ∧
        (∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1) ∧
        (∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x)) :=
by
  classical
  intro M V_tilde τ_cov cells_til B_til
    hValid _hMaps_τ hτ_id_geom hFixFree hτ_bdry
    _hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B

  
  let D_til : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1}
  let Θ : R3 → R3 := fun x =>
    if h : ∃ y ∈ closedCube3 1, B_til y = pushBary τ_cov (B_til x) then
      Classical.choose h
    else x
  have hSub_D : D_til ⊆ closedCube3 1 := fun _ hx => hx.1
  have hMem_D : ∀ x ∈ closedCube3 1,
      x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1 :=
    fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hΘ_spec : ∀ x ∈ D_til,
      Θ x ∈ closedCube3 1 ∧ B_til (Θ x) = pushBary τ_cov (B_til x) := by
    intro x hx
    rcases hx.2 with ⟨y, hy, hy_eq⟩
    have hex : ∃ y ∈ closedCube3 1, B_til y = pushBary τ_cov (B_til x) := ⟨y, hy, hy_eq⟩
    have hΘ_eq : Θ x = Classical.choose hex := by
      simp only [Θ, hex, ↓reduceDIte]
    rw [hΘ_eq]
    exact Classical.choose_spec hex
  have hEq_Θ : ∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x) :=
    fun x hx => (hΘ_spec x hx).2
  have hUniq_Θ : ∀ x ∈ closedCube3 1, ∀ y ∈ closedCube3 1,
      B_til y = pushBary τ_cov (B_til x) → x ∈ D_til ∧ Θ x = y := by
    intro x hx y hy hy_eq
    have hxD : x ∈ D_til := ⟨hx, ⟨y, hy, hy_eq⟩⟩
    obtain ⟨hΘ_cube, hΘ_val⟩ := hΘ_spec x hxD
    exact ⟨hxD, hInj_B hΘ_cube hy (hΘ_val.trans hy_eq.symm)⟩
  have hInv_Θ_full : ∀ x ∈ D_til, Θ x ∈ D_til ∧ Θ (Θ x) = x := by
    intro x hx
    have hΘ_cube : Θ x ∈ closedCube3 1 := (hΘ_spec x hx).1
    have hx_eq : B_til x = pushBary τ_cov (B_til (Θ x)) := by
      rw [hEq_Θ x hx, (hτ_id_geom (B_til x)).1]
    exact hUniq_Θ (Θ x) hΘ_cube x hx.1 hx_eq
  have hMaps_Θ : Set.MapsTo Θ D_til D_til := fun x hx => (hInv_Θ_full x hx).1
  have hInv_Θ : ∀ x ∈ D_til, Θ (Θ x) = x := fun x hx => (hInv_Θ_full x hx).2
  have hFixFree_Θ : ∀ x ∈ D_til, Θ x ≠ x := by
    intro x hx hEq
    have h1 : B_til (Θ x) = pushBary τ_cov (B_til x) := hEq_Θ x hx
    rw [hEq] at h1
    exact hFixFree (B_til x) (hMaps_B hx.1) h1.symm
  have hLat_Θ : ∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    have hΘ_cube : Θ x ∈ closedCube3 1 := (hΘ_spec x hx).1
    have hz_carr : B_til x ∈ V_tilde.carrier := hMaps_B hx.1
    rw [← hProp_B (Θ x) hΘ_cube, hEq_Θ x hx, hτ_bdry (B_til x) hz_carr, hProp_B x hx.1]

  
  have hAffInvGen : ∀ (S : Set R3) (G : R3 →ᵃ[ℝ] R3),
      (interior S).Nonempty → Set.InjOn G S →
      ∃ G_inv : R3 →ᵃ[ℝ] R3, (∀ x : R3, G_inv (G x) = x) ∧ (∀ y : R3, G (G_inv y) = y) := by
    intro S G hIntNe hInjG
    obtain ⟨x₀, hx₀_int⟩ := hIntNe
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hBallS : Metric.ball x₀ ε ⊆ S := Set.Subset.trans hBall interior_subset
    have hx₀_S : x₀ ∈ S := hBallS (Metric.mem_ball_self hε)
    have hInjLin : Function.Injective G.linear := by
      intro u w hLinEq
      let v : R3 := u - w
      have hv0 : G.linear v = 0 := by
        dsimp only [v]
        rw [map_sub, hLinEq, sub_self]
      by_cases hv : v = 0
      · exact sub_eq_zero.mp hv
      · exfalso
        have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        let x₁ : R3 := t • v + x₀
        have hx₁_ball : x₁ ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          dsimp only [x₁]
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hcalc : t * ‖v‖ = ε / 2 := by
            dsimp only [t]
            have hne : ‖v‖ ≠ 0 := ne_of_gt hnorm_pos
            calc (ε / (2 * ‖v‖)) * ‖v‖
                = (ε * ‖v‖) / (2 * ‖v‖) := div_mul_eq_mul_div ε (2 * ‖v‖) ‖v‖
              _ = ε / 2 := mul_div_mul_right ε 2 hne
          linarith
        have hGx₁ : G x₁ = G x₀ := by
          have hvadd : x₁ = (t • v) +ᵥ x₀ := rfl
          rw [hvadd, G.map_vadd x₀ (t • v), LinearMap.map_smul, hv0, smul_zero, zero_vadd]
        have hx₁_eq : x₁ = x₀ := hInjG (hBallS hx₁_ball) hx₀_S hGx₁
        have htv0 : t • v = 0 := by
          have h1 : t • v + x₀ = 0 + x₀ := by
            simpa only [x₁, zero_add] using hx₁_eq
          exact add_right_cancel h1
        exact smul_ne_zero (ne_of_gt ht_pos) hv htv0
    have hSurjLin : Function.Surjective G.linear :=
      LinearMap.injective_iff_surjective.mp hInjLin
    let E : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofBijective G.linear ⟨hInjLin, hSurjLin⟩
    have hG_exp : ∀ x : R3, G x = E x + G 0 := by
      intro x
      have h0 : G x = G.linear x + G 0 := by
        have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
        conv_lhs => rw [hx]
        simpa only [vadd_eq_add] using G.map_vadd 0 x
      exact h0
    let G_inv : R3 →ᵃ[ℝ] R3 := {
      toFun := fun y => E.symm (y - G 0)
      linear := E.symm.toLinearMap
      map_vadd' := fun p v => by
        change E.symm ((v + p) - G 0) = E.symm v + E.symm (p - G 0)
        rw [add_sub_assoc, map_add]
    }
    refine ⟨G_inv, ?_, ?_⟩
    · intro x
      change E.symm (G x - G 0) = x
      rw [hG_exp x, add_sub_cancel_right, E.symm_apply_apply]
    · intro y
      rw [hG_exp (G_inv y)]
      change E (E.symm (y - G 0)) + G 0 = y
      rw [E.apply_symm_apply, sub_add_cancel]

  have hPolyAppend : ∀ (A B : PolyCell3) (x : R3),
      x ∈ polyCellSet (A ++ B) ↔ x ∈ polyCellSet A ∧ x ∈ polyCellSet B := by
    intro A B x
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨hA, hB⟩ p hp => hp.elim (hA p) (hB p)⟩

  have hPullCellGen : ∀ (n : ℕ) (H₁ H₂ : PolyCell3) (M_aff : R3 →ᵃ[ℝ] R3)
      (F₁ F₂ : R3 →ᵃ[ℝ] (Fin n → ℝ)),
      ∃ K : PolyCell3, ∀ x : R3,
        x ∈ polyCellSet K ↔ (x ∈ polyCellSet H₁ ∧ M_aff x ∈ polyCellSet H₂ ∧ F₁ x = F₂ x) := by
    intro n H₁ H₂ M_aff F₁ F₂
    have hM_exp : ∀ x : R3, M_aff x = M_aff.linear x + M_aff 0 := by
      intro x
      have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
      conv_lhs => rw [hx]
      simpa only [vadd_eq_add] using M_aff.map_vadd 0 x
    have hF₁_exp : ∀ x : R3, F₁ x = F₁.linear x + F₁ 0 := by
      intro x
      have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
      conv_lhs => rw [hx]
      simpa only [vadd_eq_add] using F₁.map_vadd 0 x
    have hF₂_exp : ∀ x : R3, F₂ x = F₂.linear x + F₂ 0 := by
      intro x
      have hx : x = x +ᵥ (0 : R3) := (add_zero x).symm
      conv_lhs => rw [hx]
      simpa only [vadd_eq_add] using F₂.map_vadd 0 x
    let H₂_pull : PolyCell3 :=
      H₂.map (fun p => (LinearMap.adjoint M_aff.linear p.1, p.2 - inner ℝ p.1 (M_aff 0)))
    have hH₂_iff : ∀ x : R3, x ∈ polyCellSet H₂_pull ↔ M_aff x ∈ polyCellSet H₂ := by
      intro x
      simp only [polyCellSet, H₂_pull, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · intro h p hp
        have h1 := h (LinearMap.adjoint M_aff.linear p.1, p.2 - inner ℝ p.1 (M_aff 0)) ⟨p, hp, rfl⟩
        dsimp only at h1
        rw [LinearMap.adjoint_inner_left M_aff.linear x p.1] at h1
        have h2 : inner ℝ p.1 (M_aff x) = inner ℝ p.1 (M_aff.linear x) + inner ℝ p.1 (M_aff 0) := by
          rw [hM_exp x, inner_add_right]
        linarith
      · rintro h _ ⟨p, hp, rfl⟩
        dsimp only
        have h1 := h p hp
        rw [LinearMap.adjoint_inner_left M_aff.linear x p.1]
        have h2 : inner ℝ p.1 (M_aff x) = inner ℝ p.1 (M_aff.linear x) + inner ℝ p.1 (M_aff 0) := by
          rw [hM_exp x, inner_add_right]
        linarith
    let nVec : Fin n → R3 := fun j =>
      (InnerProductSpace.toDual ℝ R3).symm
        (((LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp (F₁.linear - F₂.linear)).toContinuousLinearMap)
    let bVal : Fin n → ℝ := fun j => F₂ 0 j - F₁ 0 j
    have hnVec_inner : ∀ (j : Fin n) (x : R3),
        inner ℝ (nVec j) x = F₁.linear x j - F₂.linear x j := by
      intro j x
      dsimp only [nVec]
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    let eqCell : PolyCell3 :=
      (List.finRange n).flatMap (fun j => [(nVec j, bVal j), (-nVec j, -bVal j)])
    have hEq_iff : ∀ x : R3, x ∈ polyCellSet eqCell ↔ F₁ x = F₂ x := by
      intro x
      simp only [polyCellSet, eqCell, Set.mem_ofPred_eq, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        ext j
        have hle1 : inner ℝ (nVec j) x ≤ bVal j := h (nVec j, bVal j) ⟨j, Or.inl rfl⟩
        have hle2 : inner ℝ (-nVec j) x ≤ -bVal j := h (-nVec j, -bVal j) ⟨j, Or.inr rfl⟩
        rw [inner_neg_left] at hle2
        rw [hnVec_inner j x] at hle1 hle2
        have hF1j : F₁ x j = F₁.linear x j + F₁ 0 j := by rw [hF₁_exp x]; rfl
        have hF2j : F₂ x j = F₂.linear x j + F₂ 0 j := by rw [hF₂_exp x]; rfl
        dsimp only [bVal] at hle1 hle2
        linarith
      · rintro hEq p ⟨j, rfl | rfl⟩
        · dsimp only [bVal]
          rw [hnVec_inner j x]
          have hj : F₁ x j = F₂ x j := congrFun hEq j
          have hF1j : F₁ x j = F₁.linear x j + F₁ 0 j := by rw [hF₁_exp x]; rfl
          have hF2j : F₂ x j = F₂.linear x j + F₂ 0 j := by rw [hF₂_exp x]; rfl
          linarith
        · dsimp only [bVal]
          rw [inner_neg_left, hnVec_inner j x]
          have hj : F₁ x j = F₂ x j := congrFun hEq j
          have hF1j : F₁ x j = F₁.linear x j + F₁ 0 j := by rw [hF₁_exp x]; rfl
          have hF2j : F₂ x j = F₂.linear x j + F₂ 0 j := by rw [hF₂_exp x]; rfl
          linarith
    refine ⟨H₁ ++ H₂_pull ++ eqCell, ?_⟩
    intro x
    rw [hPolyAppend, hPolyAppend, hH₂_iff, hEq_iff, and_assoc]

  
  let L_geom : (Fin V_tilde.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V_tilde.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  let L_τ : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin V_tilde.n → ℝ) := {
    toFun := pushBary τ_cov
    map_add' := fun x y => by
      ext j
      simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext j
      simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
  }
  have hCellSub : ∀ H ∈ cells_til, polyCellSet H ⊆ closedCube3 1 := by
    intro H hH x hx
    rw [hPart_B.2.2]
    exact ⟨H, hH, hx⟩
  let A_of : {H // H ∈ cells_til} → R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ) :=
    fun u => Classical.choose (hAff_B u.1 u.2).1
  have hEq_A : ∀ u : {H // H ∈ cells_til}, Set.EqOn B_til (A_of u) (polyCellSet u.1) :=
    fun u => Classical.choose_spec (hAff_B u.1 u.2).1
  let G_of : {H // H ∈ cells_til} → R3 →ᵃ[ℝ] R3 :=
    fun u => L_geom.toAffineMap.comp (A_of u)
  have hG_inj : ∀ u : {H // H ∈ cells_til}, Set.InjOn (G_of u) (polyCellSet u.1) := by
    intro u x₁ hx₁ x₂ hx₂ hEqG
    obtain ⟨t_u, ht_u, hImg_u⟩ := (hAff_B u.1 u.2).2
    have hStar : ∀ x ∈ polyCellSet u.1, B_til x ∈ V_tilde.closedStar t_u.1 := by
      intro x hx
      refine ⟨t_u, ht_u, by simp [tetFinset], hImg_u (Set.mem_image_of_mem _ hx)⟩
    have hGeomEq : V_tilde.geomMap (B_til x₁) = V_tilde.geomMap (B_til x₂) := by
      have h1 : G_of u x₁ = V_tilde.geomMap (B_til x₁) := by
        change V_tilde.geomMap (A_of u x₁) = V_tilde.geomMap (B_til x₁)
        rw [← hEq_A u hx₁]
      have h2 : G_of u x₂ = V_tilde.geomMap (B_til x₂) := by
        change V_tilde.geomMap (A_of u x₂) = V_tilde.geomMap (B_til x₂)
        rw [← hEq_A u hx₂]
      rw [← h1, hEqG, h2]
    have hBeq : B_til x₁ = B_til x₂ :=
      hValid.2.2.2.2.1 t_u.1 (hStar x₁ hx₁) (hStar x₂ hx₂) hGeomEq
    exact hInj_B (hCellSub u.1 u.2 hx₁) (hCellSub u.1 u.2 hx₂) hBeq
  have hG_inv_ex : ∀ u : {H // H ∈ cells_til},
      ∃ G_inv : R3 →ᵃ[ℝ] R3,
        (∀ x : R3, G_inv (G_of u x) = x) ∧ (∀ y : R3, G_of u (G_inv y) = y) :=
    fun u => hAffInvGen (polyCellSet u.1) (G_of u) (hPart_B.1 u.1 u.2) (hG_inj u)
  let G_inv_of : {H // H ∈ cells_til} → R3 →ᵃ[ℝ] R3 :=
    fun u => Classical.choose (hG_inv_ex u)
  have hG_inv_left : ∀ (u : {H // H ∈ cells_til}) (x : R3), G_inv_of u (G_of u x) = x :=
    fun u => (Classical.choose_spec (hG_inv_ex u)).1
  have hG_inv_right : ∀ (u : {H // H ∈ cells_til}) (y : R3), G_of u (G_inv_of u y) = y :=
    fun u => (Classical.choose_spec (hG_inv_ex u)).2

  let M_pair : {H // H ∈ cells_til} → {H // H ∈ cells_til} → R3 →ᵃ[ℝ] R3 :=
    fun u₁ u₂ => (G_inv_of u₂).comp (G_of u₁)
  have hBij_M : ∀ u₁ u₂ : {H // H ∈ cells_til}, Function.Bijective (M_pair u₁ u₂) := by
    intro u₁ u₂
    let N_pair : R3 →ᵃ[ℝ] R3 := (G_inv_of u₁).comp (G_of u₂)
    have hL : Function.LeftInverse N_pair (M_pair u₁ u₂) := by
      intro x
      change G_inv_of u₁ (G_of u₂ (G_inv_of u₂ (G_of u₁ x))) = x
      rw [hG_inv_right u₂, hG_inv_left u₁]
    have hR : Function.RightInverse N_pair (M_pair u₁ u₂) := by
      intro y
      change G_inv_of u₂ (G_of u₁ (G_inv_of u₁ (G_of u₂ y))) = y
      rw [hG_inv_right u₁, hG_inv_left u₂]
    exact ⟨hL.injective, hR.surjective⟩

  have hK_ex : ∀ u₁ u₂ : {H // H ∈ cells_til},
      ∃ K : PolyCell3, ∀ x : R3,
        x ∈ polyCellSet K ↔
          (x ∈ polyCellSet u₁.1 ∧ M_pair u₁ u₂ x ∈ polyCellSet u₂.1 ∧
           (A_of u₂).comp (M_pair u₁ u₂) x = (L_τ.toAffineMap.comp (A_of u₁)) x) :=
    fun u₁ u₂ => hPullCellGen V_tilde.n u₁.1 u₂.1 (M_pair u₁ u₂)
      ((A_of u₂).comp (M_pair u₁ u₂)) (L_τ.toAffineMap.comp (A_of u₁))
  let K_pair : {H // H ∈ cells_til} → {H // H ∈ cells_til} → PolyCell3 :=
    fun u₁ u₂ => Classical.choose (hK_ex u₁ u₂)
  have hK_spec : ∀ (u₁ u₂ : {H // H ∈ cells_til}) (x : R3),
      x ∈ polyCellSet (K_pair u₁ u₂) ↔
        (x ∈ polyCellSet u₁.1 ∧ M_pair u₁ u₂ x ∈ polyCellSet u₂.1 ∧
         A_of u₂ (M_pair u₁ u₂ x) = pushBary τ_cov (A_of u₁ x)) :=
    fun u₁ u₂ x => Classical.choose_spec (hK_ex u₁ u₂) x

  let deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)) :=
    cells_til.attach.flatMap (fun u₁ =>
      cells_til.attach.map (fun u₂ => (K_pair u₁ u₂, M_pair u₁ u₂)))

  have hPiecePt : ∀ (u₁ u₂ : {H // H ∈ cells_til}) (x : R3),
      x ∈ polyCellSet (K_pair u₁ u₂) → x ∈ D_til ∧ Θ x = M_pair u₁ u₂ x := by
    intro u₁ u₂ x hxK
    obtain ⟨hx₁, hx₂, hAeq⟩ := (hK_spec u₁ u₂ x).mp hxK
    have hx_cube : x ∈ closedCube3 1 := hCellSub u₁.1 u₁.2 hx₁
    have hy_cube : M_pair u₁ u₂ x ∈ closedCube3 1 := hCellSub u₂.1 u₂.2 hx₂
    have hBeq : B_til (M_pair u₁ u₂ x) = pushBary τ_cov (B_til x) := by
      rw [hEq_A u₂ hx₂, hEq_A u₁ hx₁]
      exact hAeq
    exact hUniq_Θ x hx_cube (M_pair u₁ u₂ x) hy_cube hBeq

  have hDeckPieces : ∀ P ∈ deckPieces,
      polyCellSet P.1 ⊆ closedCube3 1 ∧
      Function.Bijective P.2 ∧
      Set.EqOn Θ P.2 (polyCellSet P.1) := by
    intro P hP
    rcases List.mem_flatMap.mp hP with ⟨u₁, _, hP₂⟩
    rcases List.mem_map.mp hP₂ with ⟨u₂, _, rfl⟩
    refine ⟨?_, hBij_M u₁ u₂, ?_⟩
    · intro x hxK
      exact hCellSub u₁.1 u₁.2 ((hK_spec u₁ u₂ x).mp hxK).1
    · intro x hxK
      exact (hPiecePt u₁ u₂ x hxK).2

  have hDeckEq : D_til = {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxD
      have hx_cube : x ∈ closedCube3 1 := hSub_D hxD
      have hΘ_cube : Θ x ∈ closedCube3 1 := hSub_D (hMaps_Θ hxD)
      have hx_part : x ∈ {z : R3 | ∃ H ∈ cells_til, z ∈ polyCellSet H} := by
        rwa [← hPart_B.2.2]
      have hΘ_part : Θ x ∈ {z : R3 | ∃ H ∈ cells_til, z ∈ polyCellSet H} := by
        rwa [← hPart_B.2.2]
      rcases hx_part with ⟨H₁, hH₁, hx₁⟩
      rcases hΘ_part with ⟨H₂, hH₂, hΘ₂⟩
      let u₁ : {H // H ∈ cells_til} := ⟨H₁, hH₁⟩
      let u₂ : {H // H ∈ cells_til} := ⟨H₂, hH₂⟩
      have hG_eq : G_of u₂ (Θ x) = G_of u₁ x := by
        change V_tilde.geomMap (A_of u₂ (Θ x)) = V_tilde.geomMap (A_of u₁ x)
        rw [← hEq_A u₂ hΘ₂, ← hEq_A u₁ hx₁, hEq_Θ x hxD, (hτ_id_geom (B_til x)).2]
      have hΘ_eq_M : Θ x = M_pair u₁ u₂ x := by
        calc Θ x = G_inv_of u₂ (G_of u₂ (Θ x)) := (hG_inv_left u₂ (Θ x)).symm
          _ = G_inv_of u₂ (G_of u₁ x) := by rw [hG_eq]
          _ = M_pair u₁ u₂ x := rfl
      have hxK : x ∈ polyCellSet (K_pair u₁ u₂) := by
        rw [hK_spec u₁ u₂ x]
        refine ⟨hx₁, ?_, ?_⟩
        · rwa [← hΘ_eq_M]
        · rw [← hΘ_eq_M, ← hEq_A u₂ hΘ₂, ← hEq_A u₁ hx₁, hEq_Θ x hxD]
      refine ⟨(K_pair u₁ u₂, M_pair u₁ u₂), ?_, hxK⟩
      exact List.mem_flatMap.mpr ⟨u₁, List.mem_attach _ u₁,
        List.mem_map.mpr ⟨u₂, List.mem_attach _ u₂, rfl⟩⟩
    · rintro ⟨P, hP, hxP⟩
      rcases List.mem_flatMap.mp hP with ⟨u₁, _, hP₂⟩
      rcases List.mem_map.mp hP₂ with ⟨u₂, _, rfl⟩
      exact (hPiecePt u₁ u₂ x hxP).1

  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hUniv : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hUniv]
      exact isClosed_univ
    | cons p hs ih =>
      have hCons : polyCellSet (p :: hs) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet hs := by
        ext x
        simp [polyCellSet]
      rw [hCons]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionClosedCont : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)),
      (∀ P ∈ L, Set.EqOn Θ P.2 (polyCellSet P.1)) →
      IsClosed {x : R3 | ∃ P ∈ L, x ∈ polyCellSet P.1} ∧
      ContinuousOn Θ {x : R3 | ∃ P ∈ L, x ∈ polyCellSet P.1} := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmp : {x : R3 | ∃ P ∈ ([] : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))), x ∈ polyCellSet P.1} = ∅ := by
        ext x
        simp
      rw [hEmp]
      exact ⟨isClosed_empty, continuousOn_empty Θ⟩
    | cons P rest ih =>
      intro hEqL
      have hSetEq : {x : R3 | ∃ Q ∈ P :: rest, x ∈ polyCellSet Q.1} =
          polyCellSet P.1 ∪ {x : R3 | ∃ Q ∈ rest, x ∈ polyCellSet Q.1} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons]
        constructor
        · rintro ⟨Q, rfl | hQ, hxQ⟩
          · exact Or.inl hxQ
          · exact Or.inr ⟨Q, hQ, hxQ⟩
        · rintro (hxP | ⟨Q, hQ, hxQ⟩)
          · exact ⟨P, Or.inl rfl, hxP⟩
          · exact ⟨Q, Or.inr hQ, hxQ⟩
      rw [hSetEq]
      obtain ⟨hClRest, hContRest⟩ :=
        ih (fun Q hQ => hEqL Q (List.mem_cons_of_mem P hQ))
      have hClP : IsClosed (polyCellSet P.1) := hClosedCell P.1
      have hContP : ContinuousOn Θ (polyCellSet P.1) :=
        P.2.continuous_of_finiteDimensional.continuousOn.congr (hEqL P List.mem_cons_self)
      exact ⟨hClP.union hClRest, hContP.union_of_isClosed hContRest hClP hClRest⟩

  have hClosedContD : IsClosed D_til ∧ ContinuousOn Θ D_til := by
    rw [hDeckEq]
    exact hUnionClosedCont deckPieces (fun P hP => (hDeckPieces P hP).2.2)
  have hClosed_D : IsClosed D_til := hClosedContD.1
  have hCont_Θ : ContinuousOn Θ D_til := hClosedContD.2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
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
  have hComp_D : IsCompact D_til :=
    IsCompact.of_isClosed_subset hCompCube1 hClosed_D hSub_D

  let sep : R3 → ℝ := fun x =>
    max (max (|Θ x 0 - x 0|) (|Θ x 1 - x 1|)) (|Θ x 2 - x 2|)
  have hCont_normInf : Continuous (fun v : R3 => max (max (|v 0|) (|v 1|)) (|v 2|)) :=
    (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
  have hCont_sep : ContinuousOn sep D_til := by
    have hEqSep : sep = (fun v : R3 => max (max (|v 0|) (|v 1|)) (|v 2|)) ∘ (fun x : R3 => Θ x - x) := rfl
    rw [hEqSep]
    exact hCont_normInf.comp_continuousOn (hCont_Θ.sub continuousOn_id)
  have hPos_sep : ∀ x ∈ D_til, 0 < sep x := by
    intro x hx
    have hnonneg : 0 ≤ sep x :=
      le_trans (abs_nonneg _) (le_max_right _ _)
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      have h01 : max (|Θ x 0 - x 0|) (|Θ x 1 - x 1|) ≤ 0 := by
        linarith [le_max_left (max (|Θ x 0 - x 0|) (|Θ x 1 - x 1|)) (|Θ x 2 - x 2|)]
      have h0 : |Θ x 0 - x 0| ≤ 0 := le_trans (le_max_left _ _) h01
      have h1 : |Θ x 1 - x 1| ≤ 0 := le_trans (le_max_right _ _) h01
      have h2 : |Θ x 2 - x 2| ≤ 0 := by
        linarith [le_max_right (max (|Θ x 0 - x 0|) (|Θ x 1 - x 1|)) (|Θ x 2 - x 2|)]
      have heq0 : Θ x 0 = x 0 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      have heq1 : Θ x 1 = x 1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
      have heq2 : Θ x 2 = x 2 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))
      have hΘx : Θ x = x := by
        ext i
        fin_cases i
        · exact heq0
        · exact heq1
        · exact heq2
      exact hFixFree_Θ x hx hΘx

  have hExists_d0 : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 / 2 ∧
      ∀ x ∈ D_til, ∃ i : Fin 3, d₀ ≤ |Θ x i - x i| := by
    by_cases hNe : D_til.Nonempty
    · obtain ⟨x_min, hx_min, hMin⟩ := hComp_D.exists_isMinOn hNe hCont_sep
      have hMin' : ∀ x ∈ D_til, sep x_min ≤ sep x := isMinOn_iff.mp hMin
      have hm_pos : 0 < sep x_min := hPos_sep x_min hx_min
      let d₀ : ℝ := min (1 / 4) (sep x_min / 2)
      have hd₀_pos : 0 < d₀ := lt_min (by norm_num) (by linarith)
      have hd₀_lt : d₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨d₀, hd₀_pos, hd₀_lt, ?_⟩
      intro x hx
      have hle_sep : d₀ ≤ sep x :=
        le_trans (min_le_right _ _) (le_trans (by linarith) (hMin' x hx))
      rcases le_max_iff.mp hle_sep with h01 | h2
      · rcases le_max_iff.mp h01 with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
      intro x hx
      exfalso
      exact hNe ⟨x, hx⟩

  obtain ⟨d₀, hd₀_pos, hd₀_lt, hSep_d₀⟩ := hExists_d0
  exact ⟨d₀, D_til, Θ, deckPieces,
    hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq, hDeckPieces,
    hCont_Θ, hMaps_Θ,
    fun x hx => ⟨hInv_Θ x hx, hSep_d₀ x hx⟩,
    hLat_Θ, hMem_D, hEq_Θ⟩


theorem bicollar_clopen_star_local_surj : ∀ (hPAOpen : PAOpenAndSubPartitionProp) (M : Set R3) (V_tilde : CombMan3)
      (cells_til : List PolyCell3) (B_til : R3 → (Fin V_tilde.n → ℝ)),
      IsValidCombMan3 M V_tilde →
      (∀ (S : Finset (Fin V_tilde.n)), S.Nonempty →
        ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
          S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ →
          Relation.ReflTransGen
            (fun t_a t_b => t_a ∈ V_tilde.tets ∧ t_b ∈ V_tilde.tets ∧
              S ⊆ tetFinset t_a ∧ S ⊆ tetFinset t_b ∧
              (tetFinset t_a ∩ tetFinset t_b).card = 3)
            t₁ t₂) →
      ContinuousOn B_til (closedCube3 1) →
      Set.InjOn B_til (closedCube3 1) →
      Set.MapsTo B_til (closedCube3 1) V_tilde.carrier →
      IsPolyCellPartition (closedCube3 1) cells_til →
      (∀ H ∈ cells_til,
        (∃ A : R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ), Set.EqOn B_til A (polyCellSet H)) ∧
        (∃ t ∈ V_tilde.tets, B_til '' (polyCellSet H) ⊆ simplexCarrier V_tilde.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, B_til x ∈ V_tilde.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      ∀ y₁ ∈ closedCube3 1, |y₁ 2| < 1 → ∀ r : ℝ, 0 < r →
        ∃ η : ℝ, 0 < η ∧ ∀ w ∈ V_tilde.carrier,
          (∀ v : Fin V_tilde.n, |w v - B_til y₁ v| < η) →
          ∃ x ∈ closedCube3 1, B_til x = w ∧ ‖x - y₁‖ < r :=
by
  intro hPAOpen M V_tilde cells_til B_til
    hValid_til hConn hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B
    y₁ hy₁ hy₁_z r hr

  let z₁ : Fin V_tilde.n → ℝ := B_til y₁
  have hz₁_carr : z₁ ∈ V_tilde.carrier := hMaps_B hy₁
  obtain ⟨_, _, hz₁_simp⟩ := hz₁_carr
  have hz₁_nonneg : ∀ v : Fin V_tilde.n, 0 ≤ z₁ v := hz₁_simp.1
  have hz₁_sum : ∑ v : Fin V_tilde.n, z₁ v = 1 := hz₁_simp.2.1
  let S₁ : Finset (Fin V_tilde.n) :=
    @Finset.filter (Fin V_tilde.n) (fun v => 0 < z₁ v) (Classical.decPred _) Finset.univ
  have hmem_S₁ : ∀ v : Fin V_tilde.n, v ∈ S₁ ↔ 0 < z₁ v := by
    intro v
    simp [S₁]
  have hS₁_ne : S₁.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hall0 : ∀ v : Fin V_tilde.n, z₁ v = 0 := by
      intro v
      have hv_not : v ∉ S₁ := by simp [hEmpty]
      have hv_le : ¬ (0 < z₁ v) := (hmem_S₁ v).not.mp hv_not
      linarith [hz₁_nonneg v]
    have hsum0 : ∑ v : Fin V_tilde.n, z₁ v = 0 :=
      Finset.sum_eq_zero (fun v _ => hall0 v)
    linarith
  have ⟨v₀, hv₀_S₁⟩ := hS₁_ne
  let μ₁ : ℝ := S₁.inf' hS₁_ne (fun v => z₁ v)
  have hμ₁_pos : 0 < μ₁ :=
    (Finset.lt_inf'_iff hS₁_ne).mpr (fun v hv => (hmem_S₁ v).mp hv)
  have hSupp_of_close : ∀ {w : Fin V_tilde.n → ℝ} {s : Finset (Fin V_tilde.n)},
      w ∈ simplexCarrier V_tilde.n s →
      (∀ v : Fin V_tilde.n, |w v - z₁ v| < μ₁ / 2) →
      S₁ ⊆ s := by
    intro w s hw_s hw_cl v hv
    have hμ_le : μ₁ ≤ z₁ v := Finset.inf'_le (fun u => z₁ u) hv
    have hcl_v := (abs_lt.mp (hw_cl v)).1
    have hw_pos : 0 < w v := by linarith
    by_contra hv_not_s
    have hw0 : w v = 0 := hw_s.2.2 v hv_not_s
    linarith
  have hStar_of_close : ∀ {w : Fin V_tilde.n → ℝ},
      w ∈ V_tilde.carrier →
      (∀ v : Fin V_tilde.n, |w v - z₁ v| < μ₁ / 2) →
      w ∈ V_tilde.closedStar v₀ := by
    rintro w ⟨t, ht, hw_t⟩ hw_cl
    exact ⟨t, ht, hSupp_of_close hw_t hw_cl hv₀_S₁, hw_t⟩
  have hz₁_in_simp : ∀ {s : Finset (Fin V_tilde.n)},
      S₁ ⊆ s → z₁ ∈ simplexCarrier V_tilde.n s := by
    intro s hs
    refine ⟨hz₁_nonneg, hz₁_sum, ?_⟩
    intro i hi_not_s
    have hi_not_S₁ : i ∉ S₁ := fun hi => hi_not_s (hs hi)
    have hnot_pos : ¬ (0 < z₁ i) := (hmem_S₁ i).not.mp hi_not_S₁
    linarith [hz₁_nonneg i]

  obtain ⟨r_c, hr_c_pos, hr_c_spec⟩ :=
    Metric.continuousOn_iff.mp hCont_B y₁ hy₁ (μ₁ / 2) (by linarith)
  have hB_close_of_rc : ∀ x ∈ closedCube3 1, ‖x - y₁‖ < r_c →
      ∀ v : Fin V_tilde.n, |B_til x v - z₁ v| < μ₁ / 2 := by
    intro x hx hdist v
    have h1 : ‖B_til x - z₁‖ < μ₁ / 2 := by
      simpa only [dist_eq_norm] using hr_c_spec x hx (by rwa [dist_eq_norm])
    have h2 : |B_til x v - z₁ v| ≤ ‖B_til x - z₁‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (B_til x - z₁) v
    exact lt_of_le_of_lt h2 h1
  have hB_star_of_rc : ∀ x ∈ closedCube3 1, ‖x - y₁‖ < r_c →
      B_til x ∈ V_tilde.closedStar v₀ := by
    intro x hx hdist
    exact hStar_of_close (hMaps_B hx) (hB_close_of_rc x hx hdist)
  let r_bound : ℝ := min r r_c
  have hr_bound_pos : 0 < r_bound := lt_min hr hr_c_pos
  have hr_bound_le_r : r_bound ≤ r := min_le_left r r_c
  have hr_bound_le_rc : r_bound ≤ r_c := min_le_right r r_c

  let L_geom : (Fin V_tilde.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V_tilde.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_geom : Continuous V_tilde.geomMap := L_geom.continuous_of_finiteDimensional
  let g : R3 → R3 := fun x => V_tilde.geomMap (B_til x)
  have hPA_g : IsPiecewiseAffineMapOn (closedCube3 1) g := by
    refine ⟨hCont_geom.comp_continuousOn hCont_B, cells_til, hPart_B, ?_⟩
    intro H hH
    obtain ⟨⟨A_H, hEq_H⟩, _⟩ := hAff_B H hH
    refine ⟨L_geom.toAffineMap.comp A_H, ?_⟩
    intro x hx
    change V_tilde.geomMap (B_til x) = V_tilde.geomMap (A_H x)
    rw [hEq_H hx]
  have hInj_star : Set.InjOn V_tilde.geomMap (V_tilde.closedStar v₀) :=
    hValid_til.2.2.2.2.1 v₀

  let r₁ : ℝ := min (r_bound / 4) ((1 - |y₁ 2|) / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
  have hr₁_le_rb : r₁ ≤ r_bound / 4 := min_le_left _ _
  have hr₁_le_z : r₁ ≤ (1 - |y₁ 2|) / 2 := min_le_right _ _
  have hy₁_z_lo : -1 < y₁ 2 - r₁ := by linarith [neg_le_abs (y₁ 2)]
  have hy₁_z_hi : y₁ 2 + r₁ < 1 := by linarith [le_abs_self (y₁ 2)]

  let a : R3 := BraidClosure.mkR3
    (max (-1) (y₁ 0 - r₁)) (max (-1) (y₁ 1 - r₁)) (max (-1) (y₁ 2 - r₁))
  let b : R3 := BraidClosure.mkR3
    (min 1 (y₁ 0 + r₁)) (min 1 (y₁ 1 + r₁)) (min 1 (y₁ 2 + r₁))
  have ha_eq : ∀ i : Fin 3, a i = max (-1) (y₁ i - r₁) := by
    intro i
    fin_cases i <;> simp [a, BraidClosure.mkR3]
  have hb_eq : ∀ i : Fin 3, b i = min 1 (y₁ i + r₁) := by
    intro i
    fin_cases i <;> simp [b, BraidClosure.mkR3]
  have ha_lt_b : ∀ i : Fin 3, a i < b i := by
    intro i
    obtain ⟨hylo, hyhi⟩ := abs_le.mp (hy₁ i)
    rw [ha_eq i, hb_eq i, lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ha_le_y₁ : ∀ i : Fin 3, a i ≤ y₁ i := by
    intro i
    rw [ha_eq i]
    exact max_le (abs_le.mp (hy₁ i)).1 (by linarith)
  have hy₁_le_b : ∀ i : Fin 3, y₁ i ≤ b i := by
    intro i
    rw [hb_eq i]
    exact le_min (abs_le.mp (hy₁ i)).2 (by linarith)
  have ha2_eq : a 2 = y₁ 2 - r₁ := by
    rw [ha_eq 2]
    exact max_eq_right (le_of_lt hy₁_z_lo)
  have hb2_eq : b 2 = y₁ 2 + r₁ := by
    rw [hb_eq 2]
    exact min_eq_right (le_of_lt hy₁_z_hi)

  let K_loc : Set R3 := polyCellSet (boxPolyCell a b)
  have hKloc_iff : ∀ x : R3, x ∈ K_loc ↔ ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i := by
    intro x
    simp only [K_loc, polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3,
      Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, RCLike.inner_apply, conj_trivial]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 ≤ b 0; exact ⟨by linarith, by linarith⟩
      · change a 1 ≤ x 1 ∧ x 1 ≤ b 1; exact ⟨by linarith, by linarith⟩
      · change a 2 ≤ x 2 ∧ x 2 ≤ b 2; exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hy₁_Kloc : y₁ ∈ K_loc := (hKloc_iff y₁).mpr (fun i => ⟨ha_le_y₁ i, hy₁_le_b i⟩)
  have hKloc_sub : K_loc ⊆ closedCube3 1 := by
    intro x hx i
    obtain ⟨hxa, hxb⟩ := (hKloc_iff x).mp hx i
    have ha_ge : -1 ≤ a i := by rw [ha_eq i]; exact le_max_left _ _
    have hb_le : b i ≤ 1 := by rw [hb_eq i]; exact min_le_left _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hKloc_coord_dist : ∀ x ∈ K_loc, ∀ i : Fin 3, |x i - y₁ i| ≤ r₁ := by
    intro x hx i
    obtain ⟨hxa, hxb⟩ := (hKloc_iff x).mp hx i
    have ha_ge : y₁ i - r₁ ≤ a i := by rw [ha_eq i]; exact le_max_right _ _
    have hb_le : b i ≤ y₁ i + r₁ := by rw [hb_eq i]; exact min_le_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hKloc_norm_lt : ∀ x ∈ K_loc, ‖x - y₁‖ < r_bound := by
    intro x hx
    have hsq : ∀ i : Fin 3, |x i - y₁ i| ^ 2 ≤ r₁ ^ 2 := by
      intro i
      have hi := hKloc_coord_dist x hx i
      nlinarith [abs_nonneg (x i - y₁ i)]
    have hnorm_sq : ‖x - y₁‖ ^ 2 = ∑ i : Fin 3, ‖(x - y₁).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - y₁)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(x - y₁).ofLp 0‖ ^ 2 = |x 0 - y₁ 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(x - y₁).ofLp 1‖ ^ 2 = |x 1 - y₁ 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(x - y₁).ofLp 2‖ ^ 2 = |x 2 - y₁ 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hle_2r₁ : ‖x - y₁‖ ≤ 2 * r₁ := by nlinarith [norm_nonneg (x - y₁)]
    linarith
  have hInj_Kloc : Set.InjOn g K_loc := by
    intro x₁ hx₁ x₂ hx₂ hgeq
    have hB₁_star : B_til x₁ ∈ V_tilde.closedStar v₀ :=
      hB_star_of_rc x₁ (hKloc_sub hx₁) (lt_of_lt_of_le (hKloc_norm_lt x₁ hx₁) hr_bound_le_rc)
    have hB₂_star : B_til x₂ ∈ V_tilde.closedStar v₀ :=
      hB_star_of_rc x₂ (hKloc_sub hx₂) (lt_of_lt_of_le (hKloc_norm_lt x₂ hx₂) hr_bound_le_rc)
    exact hInj_B (hKloc_sub hx₁) (hKloc_sub hx₂) (hInj_star hB₁_star hB₂_star hgeq)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpen_box : IsOpen (openBox3 a b) := by
    have hEq : openBox3 a b = ⋂ i : Fin 3, {x : R3 | a i < x i ∧ x i < b i} := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hOpenBox_sub_int : openBox3 a b ⊆ interior K_loc := by
    refine interior_maximal ?_ hOpen_box
    intro x hx
    exact (hKloc_iff x).mpr (fun i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩)
  let m_box : R3 := (1 / 2 : ℝ) • (a + b)
  have hm_open : m_box ∈ openBox3 a b := by
    intro i
    have hmi : m_box i = (1 / 2 : ℝ) * (a i + b i) := by simp [m_box]; ring
    have hab := ha_lt_b i
    exact ⟨by linarith, by linarith⟩
  have hPart_Kloc : IsPolyCellPartition K_loc [boxPolyCell a b] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH]
      exact ⟨m_box, hOpenBox_sub_int hm_open⟩
    · intro i j hij
      exfalso
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [K_loc]

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      nlinarith [hx i, abs_nonneg (x i)]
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
  have hClosed_Kloc : IsClosed K_loc := by
    have hEq : K_loc = ⋂ i : Fin 3, {x : R3 | a i ≤ x i ∧ x i ≤ b i} := by
      ext x
      rw [hKloc_iff x]
      simp
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hComp_Kloc : IsCompact K_loc :=
    IsCompact.of_isClosed_subset hCompCube1 hClosed_Kloc hKloc_sub

  have hPA_Kloc : IsPiecewiseAffineMapOn K_loc g :=
    hPAOpen.2.2.1 (closedCube3 1) K_loc [boxPolyCell a b] g hPA_g hKloc_sub hPart_Kloc
  let U_int : Set R3 := g '' interior K_loc
  let K_img : Set R3 := g '' K_loc
  have hOpen_U : IsOpen U_int :=
    (hPAOpen.1 K_loc g hComp_Kloc hPA_Kloc hInj_Kloc).1
  have hU_sub_K : U_int ⊆ K_img := Set.image_mono interior_subset
  have hClosed_Kimg : IsClosed K_img :=
    (hComp_Kloc.image_of_continuousOn hPA_Kloc.1).isClosed

  let R_rim : Set R3 :=
    K_loc ∩ (({x : R3 | |x 0 - y₁ 0| = r₁} ∪ {x : R3 | |x 1 - y₁ 1| = r₁}) ∪
      {x : R3 | |x 2 - y₁ 2| = r₁})
  have hClosed_Rrim : IsClosed R_rim :=
    hClosed_Kloc.inter
      (((isClosed_eq ((hCont_coord 0).sub continuous_const).abs continuous_const).union
        (isClosed_eq ((hCont_coord 1).sub continuous_const).abs continuous_const)).union
        (isClosed_eq ((hCont_coord 2).sub continuous_const).abs continuous_const))
  have hComp_Rrim : IsCompact R_rim :=
    IsCompact.of_isClosed_subset hComp_Kloc hClosed_Rrim Set.inter_subset_left
  let x_top : R3 := BraidClosure.mkR3 (y₁ 0) (y₁ 1) (y₁ 2 + r₁)
  have hx_top_Kloc : x_top ∈ K_loc := by
    rw [hKloc_iff]
    intro i
    fin_cases i
    · change a 0 ≤ x_top 0 ∧ x_top 0 ≤ b 0
      simp only [x_top, BraidClosure.mkR3, Fin.isValue, Fin.val_zero, ↓reduceIte]
      exact ⟨ha_le_y₁ 0, hy₁_le_b 0⟩
    · change a 1 ≤ x_top 1 ∧ x_top 1 ≤ b 1
      simp only [x_top, BraidClosure.mkR3, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
      exact ⟨ha_le_y₁ 1, hy₁_le_b 1⟩
    · change a 2 ≤ x_top 2 ∧ x_top 2 ≤ b 2
      simp only [x_top, BraidClosure.mkR3, Fin.isValue, Fin.val_two,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [ha2_eq, hb2_eq]
      exact ⟨by linarith, le_rfl⟩
  have hx_top_rim : x_top ∈ R_rim := by
    refine ⟨hx_top_Kloc, Or.inr ?_⟩
    change |x_top 2 - y₁ 2| = r₁
    have h2 : x_top 2 = y₁ 2 + r₁ := by
      simp [x_top, BraidClosure.mkR3]
    rw [h2, show y₁ 2 + r₁ - y₁ 2 = r₁ by ring, abs_of_pos hr₁_pos]
  have hCont_rim_dist : ContinuousOn (fun x : R3 => ‖g x - g y₁‖) R_rim :=
    continuous_norm.comp_continuousOn
      ((hPA_Kloc.1.mono Set.inter_subset_left).sub continuousOn_const)
  obtain ⟨x_min, hx_min_rim, hMin_rim⟩ :=
    hComp_Rrim.exists_isMinOn ⟨x_top, hx_top_rim⟩ hCont_rim_dist
  have hMin_rim' : ∀ x ∈ R_rim, ‖g x_min - g y₁‖ ≤ ‖g x - g y₁‖ :=
    isMinOn_iff.mp hMin_rim
  let ρ₀ : ℝ := ‖g x_min - g y₁‖
  have hxmin_ne_y₁ : x_min ≠ y₁ := by
    intro hEq
    rcases hx_min_rim.2 with (h0 | h1) | h2
    · change |x_min 0 - y₁ 0| = r₁ at h0
      rw [hEq, sub_self, abs_zero] at h0; linarith
    · change |x_min 1 - y₁ 1| = r₁ at h1
      rw [hEq, sub_self, abs_zero] at h1; linarith
    · change |x_min 2 - y₁ 2| = r₁ at h2
      rw [hEq, sub_self, abs_zero] at h2; linarith
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp only [ρ₀]
    rw [← dist_eq_norm]
    exact dist_pos.mpr (fun hEq => hxmin_ne_y₁ (hInj_Kloc hx_min_rim.1 hy₁_Kloc hEq))

  have hBoxInt : ∀ x ∈ K_loc, g x ∈ Metric.ball (g y₁) ρ₀ →
      max (|x 0|) (|x 1|) ≠ 1 → g x ∈ U_int := by
    intro x hx hball hmax_ne
    have hgx_lt : ‖g x - g y₁‖ < ρ₀ := by simpa only [Metric.mem_ball, dist_eq_norm] using hball
    have hx_not_rim : x ∉ R_rim := fun hrim => not_le_of_gt hgx_lt (hMin_rim' x hrim)
    have hcoord_lt_r₁ : ∀ i : Fin 3, |x i - y₁ i| < r₁ := by
      intro i
      refine lt_of_le_of_ne (hKloc_coord_dist x hx i) ?_
      intro heq
      apply hx_not_rim
      refine ⟨hx, ?_⟩
      fin_cases i
      · exact Or.inl (Or.inl heq)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr heq
    have hx_cube : x ∈ closedCube3 1 := hKloc_sub hx
    have hmax_lt1 : max (|x 0|) (|x 1|) < 1 :=
      lt_of_le_of_ne (max_le (hx_cube 0) (hx_cube 1)) hmax_ne
    have hx_abs_lt1 : ∀ i : Fin 3, |x i| < 1 := by
      intro i
      fin_cases i
      · change |x 0| < 1; exact lt_of_le_of_lt (le_max_left _ _) hmax_lt1
      · change |x 1| < 1; exact lt_of_le_of_lt (le_max_right _ _) hmax_lt1
      · change |x 2| < 1
        obtain ⟨hx2a, hx2b⟩ := (hKloc_iff x).mp hx 2
        rw [ha2_eq] at hx2a
        rw [hb2_eq] at hx2b
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx_open : x ∈ openBox3 a b := by
      intro i
      obtain ⟨h1, h2⟩ := abs_lt.mp (hx_abs_lt1 i)
      obtain ⟨h3, h4⟩ := abs_lt.mp (hcoord_lt_r₁ i)
      rw [ha_eq i, hb_eq i]
      exact ⟨max_lt h1 (by linarith), lt_min h2 (by linarith)⟩
    exact Set.mem_image_of_mem g (hOpenBox_sub_int hx_open)

  obtain ⟨δ_g, hδ_g_pos, hδ_g_spec⟩ :=
    Metric.continuousOn_iff.mp hPA_Kloc.1 y₁ hy₁_Kloc ρ₀ hρ₀_pos
  let D_my : ℝ := ‖m_box - y₁‖
  have hD_my_pos : 0 < 2 * (D_my + 1) := by linarith [norm_nonneg (m_box - y₁)]
  let lam₀ : ℝ := min (1 / 2) (δ_g / (2 * (D_my + 1)))
  have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (div_pos hδ_g_pos hD_my_pos)
  have hlam₀_le1 : lam₀ ≤ 1 / 2 := min_le_left _ _
  have hlam₀_le2 : lam₀ ≤ δ_g / (2 * (D_my + 1)) := min_le_right _ _
  let x₀ : R3 := (1 - lam₀) • y₁ + lam₀ • m_box
  have hx₀_open : x₀ ∈ openBox3 a b := by
    intro i
    have hx₀_i : x₀ i = (1 - lam₀) * y₁ i + lam₀ * m_box i := by simp [x₀]
    obtain ⟨hma, hmb⟩ := hm_open i
    have hya := ha_le_y₁ i
    have hyb := hy₁_le_b i
    rw [hx₀_i]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx₀_int : x₀ ∈ interior K_loc := hOpenBox_sub_int hx₀_open
  have hx₀_Kloc : x₀ ∈ K_loc := interior_subset hx₀_int
  have hgx₀_U : g x₀ ∈ U_int := Set.mem_image_of_mem g hx₀_int
  have hgx₀_ball : g x₀ ∈ Metric.ball (g y₁) ρ₀ := by
    refine hδ_g_spec x₀ hx₀_Kloc ?_
    rw [dist_eq_norm]
    have hsub : x₀ - y₁ = lam₀ • (m_box - y₁) := by
      dsimp only [x₀]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam₀_pos]
    have hmul : lam₀ * (2 * (D_my + 1)) ≤ δ_g := (le_div_iff₀ hD_my_pos).mp hlam₀_le2
    have hD_nn : 0 ≤ D_my := norm_nonneg (m_box - y₁)
    change lam₀ * D_my < δ_g
    nlinarith

  have hTetCard : ∀ t ∈ V_tilde.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
        (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
        (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) :=
      hValid_til.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have hCompSimp : ∀ s : Finset (Fin V_tilde.n), IsCompact (simplexCarrier V_tilde.n s) := by
    intro s
    have hClosed : IsClosed (simplexCarrier V_tilde.n s) := by
      have hEq : simplexCarrier V_tilde.n s =
          (⋂ i : Fin V_tilde.n, {w : Fin V_tilde.n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin V_tilde.n → ℝ | (∑ i : Fin V_tilde.n, w i) = 1} ∩
           (⋂ i : Fin V_tilde.n, ⋂ (_ : i ∉ s), {w : Fin V_tilde.n → ℝ | w i = 0})) := by
        ext w
        simp [simplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin V_tilde.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin V_tilde.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hComp_bdry : IsCompact V_tilde.bdryCarrier := by
    have hEq : V_tilde.bdryCarrier =
        ⋃ f ∈ {f : Finset (Fin V_tilde.n) | V_tilde.isBdryFace f}, simplexCarrier V_tilde.n f := by
      ext w; simp [CombMan3.bdryCarrier]
    rw [hEq]
    exact (Set.toFinite {f : Finset (Fin V_tilde.n) | V_tilde.isBdryFace f}).isCompact_biUnion
      (fun f _ => hCompSimp f)

  have hComp_star : IsCompact (V_tilde.closedStar v₀) := by
    have hEq : V_tilde.closedStar v₀ =
        ⋃ t ∈ {t : Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n |
          t ∈ V_tilde.tets ∧ v₀ ∈ tetFinset t},
          simplexCarrier V_tilde.n (tetFinset t) := by
      ext w; simp [CombMan3.closedStar, and_assoc]
    rw [hEq]
    exact (Set.toFinite _).isCompact_biUnion (fun t _ => hCompSimp (tetFinset t))

  let B_bdry : Set R3 := V_tilde.geomMap '' (V_tilde.bdryCarrier ∩ V_tilde.closedStar v₀)
  have hClosed_Bbdry : IsClosed B_bdry :=
    ((hComp_bdry.inter_right hComp_star.isClosed).image hCont_geom).isClosed

  let W_open : Set R3 := Metric.ball (g y₁) ρ₀ \ B_bdry
  have hW_sub_union : W_open ⊆ U_int ∪ K_imgᶜ := by
    intro p ⟨hp_ball, hp_not_bdry⟩
    by_cases hpK : p ∈ K_img
    · left
      rcases hpK with ⟨x, hx_Kloc, rfl⟩
      refine hBoxInt x hx_Kloc hp_ball ?_
      intro hmax
      have hx_cube : x ∈ closedCube3 1 := hKloc_sub hx_Kloc
      have hBx_bdry : B_til x ∈ V_tilde.bdryCarrier := (hProp_B x hx_cube).mpr hmax
      have hBx_star : B_til x ∈ V_tilde.closedStar v₀ :=
        hB_star_of_rc x hx_cube (lt_of_lt_of_le (hKloc_norm_lt x hx_Kloc) hr_bound_le_rc)
      exact hp_not_bdry ⟨B_til x, ⟨hBx_bdry, hBx_star⟩, rfl⟩
    · exact Or.inr hpK
  have hDisj_UKc : Disjoint U_int K_imgᶜ := by
    rw [Set.disjoint_left]
    intro p hpU hpKc
    exact hpKc (hU_sub_K hpU)
  have hClopenProp : ∀ {Z : Set R3},
      IsPreconnected Z → Z ⊆ W_open → (Z ∩ U_int).Nonempty → Z ⊆ U_int := by
    intro Z hPre hSub hNe
    exact hPre.subset_left_of_subset_union hOpen_U hClosed_Kimg.isOpen_compl hDisj_UKc
      (Set.Subset.trans hSub hW_sub_union) hNe

  let relintBary : Finset (Fin V_tilde.n) → Set (Fin V_tilde.n → ℝ) :=
    fun s => {z : Fin V_tilde.n → ℝ | z ∈ simplexCarrier V_tilde.n s ∧ ∀ u ∈ s, 0 < z u}
  let relintGeom : Finset (Fin V_tilde.n) → Set R3 :=
    fun s => V_tilde.geomMap '' relintBary s
  let b_s : Finset (Fin V_tilde.n) → (Fin V_tilde.n → ℝ) :=
    fun s i => if i ∈ s then (1 / (s.card : ℝ)) else 0

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin V_tilde.n)},
      s₁ ⊆ s₂ → simplexCarrier V_tilde.n s₁ ⊆ simplexCarrier V_tilde.n s₂ := by
    intro s₁ s₂ hsub z hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun hi₁ => hi (hsub hi₁))⟩

  have hbs_relint : ∀ {s : Finset (Fin V_tilde.n)}, s.Nonempty → b_s s ∈ relintBary s := by
    intro s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [b_s]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · exact le_rfl
    · dsimp only [b_s]
      have hfilt : Finset.univ.filter (fun i : Fin V_tilde.n => i ∈ s) = s := by
        ext i; simp
      rw [← Finset.sum_filter (p := fun i : Fin V_tilde.n => i ∈ s)
            (f := fun _ => 1 / (s.card : ℝ)),
          hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
    · intro i hi
      simp [b_s, hi]
    · intro u hu
      simp only [b_s, hu, ↓reduceIte]
      exact one_div_pos.mpr hcard_pos

  have hConv_carrier_relint : ∀ {s : Finset (Fin V_tilde.n)} {z z' : Fin V_tilde.n → ℝ}
      {α β : ℝ},
      z ∈ simplexCarrier V_tilde.n s → z' ∈ relintBary s →
      0 ≤ α → 0 < β → α + β = 1 →
      α • z + β • z' ∈ relintBary s := by
    intro s z z' α β hz hz' hα hβ hαβ
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hα (hz.1 i)) (mul_nonneg (le_of_lt hβ) (hz'.1.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz.2.1, hz'.1.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz.2.2 i hi, hz'.1.2.2 i hi,
        mul_zero, add_zero]
    · intro u hu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ α * z u := mul_nonneg hα (hz.1 u)
      have h2 : 0 < β * z' u := mul_pos hβ (hz'.2 u hu)
      linarith

  have hConv_relintGeom : ∀ s : Finset (Fin V_tilde.n), Convex ℝ (relintGeom s) := by
    intro s
    have hConv_bary : Convex ℝ (relintBary s) := by
      intro x hx y hy α β hα hβ hαβ
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have hα1 : α = 1 := by linarith
        subst hα1
        simpa using hx
      · exact hConv_carrier_relint hx.1 hy hα hβ_pos hαβ
    exact hConv_bary.linear_image L_geom

  have hPerturbInBall : ∀ {s : Finset (Fin V_tilde.n)} {z : Fin V_tilde.n → ℝ} {r_b : ℝ},
      s.Nonempty → z ∈ simplexCarrier V_tilde.n s → 0 < r_b →
      ∃ z_p ∈ relintBary s, ‖V_tilde.geomMap z_p - V_tilde.geomMap z‖ < r_b := by
    intro s z r_b hs hz hr_b
    let D : ℝ := ‖V_tilde.geomMap (b_s s) - V_tilde.geomMap z‖
    have hD_pos : 0 < 2 * (D + 1) := by
      linarith [norm_nonneg (V_tilde.geomMap (b_s s) - V_tilde.geomMap z)]
    let lam : ℝ := min (1 / 2) (r_b / (2 * (D + 1)))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr_b hD_pos)
    have hlam_le1 : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le2 : lam ≤ r_b / (2 * (D + 1)) := min_le_right _ _
    let z_p : Fin V_tilde.n → ℝ := (1 - lam) • z + lam • b_s s
    have hzp_rel : z_p ∈ relintBary s :=
      hConv_carrier_relint hz (hbs_relint hs) (by linarith) hlam_pos (by ring)
    have hdiff : V_tilde.geomMap z_p - V_tilde.geomMap z =
        lam • (V_tilde.geomMap (b_s s) - V_tilde.geomMap z) := by
      change L_geom z_p - L_geom z = lam • (L_geom (b_s s) - L_geom z)
      rw [← map_sub, ← map_sub, ← map_smul]
      congr 1
      dsimp only [z_p]
      rw [sub_smul, one_smul, smul_sub]
      abel
    refine ⟨z_p, hzp_rel, ?_⟩
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    have hmul : lam * (2 * (D + 1)) ≤ r_b := (le_div_iff₀ hD_pos).mp hlam_le2
    have hD_nn : 0 ≤ D := norm_nonneg _
    change lam * D < r_b
    nlinarith

  have hDisj_tet : ∀ {t}, t ∈ V_tilde.tets → v₀ ∈ tetFinset t →
      Disjoint (relintGeom (tetFinset t)) B_bdry := by
    intro t ht hv₀_t
    rw [Set.disjoint_left]
    rintro p ⟨z, hz_rel, rfl⟩ ⟨z', ⟨hz'_bdry, hz'_star⟩, hEq⟩
    have hz_star : z ∈ V_tilde.closedStar v₀ := ⟨t, ht, hv₀_t, hz_rel.1⟩
    have hzz' : z = z' := hInj_star hz_star hz'_star hEq.symm
    subst hzz'
    rcases hz'_bdry with ⟨f, hf_bdry, hz_f⟩
    have hsub : tetFinset t ⊆ f := by
      intro u hu
      have hpos : 0 < z u := hz_rel.2 u hu
      by_contra hu_not_f
      have h0 : z u = 0 := hz_f.2.2 u hu_not_f
      linarith
    have hcard_le : (tetFinset t).card ≤ f.card := Finset.card_le_card hsub
    rw [hTetCard t ht, hf_bdry.1] at hcard_le
    omega

  have hDisj_face3 : ∀ {t₁ t₂}, t₁ ∈ V_tilde.tets → t₂ ∈ V_tilde.tets →
      v₀ ∈ tetFinset t₁ ∩ tetFinset t₂ →
      (tetFinset t₁ ∩ tetFinset t₂).card = 3 →
      Disjoint (relintGeom (tetFinset t₁ ∩ tetFinset t₂)) B_bdry := by
    intro t₁ t₂ ht₁ ht₂ hv₀_f hf3
    let f := tetFinset t₁ ∩ tetFinset t₂
    have ht_ne : t₁ ≠ t₂ := by
      intro hEq
      subst hEq
      have h4 : (tetFinset t₁ ∩ tetFinset t₁).card = 4 := by
        rw [Finset.inter_self, hTetCard t₁ ht₁]
      omega
    have hnot_bdry : ¬ V_tilde.isBdryFace f := by
      rintro ⟨_, hlen1⟩
      obtain ⟨a_tet, hL_eq⟩ := List.length_eq_one_iff.mp hlen1
      have ht₁_mem : t₁ ∈ V_tilde.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
        List.mem_filter.mpr ⟨ht₁, decide_eq_true Finset.inter_subset_left⟩
      have ht₂_mem : t₂ ∈ V_tilde.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
        List.mem_filter.mpr ⟨ht₂, decide_eq_true Finset.inter_subset_right⟩
      rw [hL_eq, List.mem_singleton] at ht₁_mem ht₂_mem
      exact ht_ne (ht₁_mem.trans ht₂_mem.symm)
    rw [Set.disjoint_left]
    rintro p ⟨z, hz_rel, rfl⟩ ⟨z', ⟨hz'_bdry, hz'_star⟩, hEq⟩
    have hz_star : z ∈ V_tilde.closedStar v₀ :=
      ⟨t₁, ht₁, (Finset.mem_inter.mp hv₀_f).1,
       hSimp_mono Finset.inter_subset_left hz_rel.1⟩
    have hzz' : z = z' := hInj_star hz_star hz'_star hEq.symm
    subst hzz'
    rcases hz'_bdry with ⟨f', hf'_bdry, hz_f'⟩
    have hsub : f ⊆ f' := by
      intro u hu
      have hpos : 0 < z u := hz_rel.2 u hu
      by_contra hu_not_f'
      have h0 : z u = 0 := hz_f'.2.2 u hu_not_f'
      linarith
    have hff' : f = f' :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hf'_bdry.1]; dsimp only [f]; rw [hf3])
    exact hnot_bdry (hff' ▸ hf'_bdry)

  let Ω : (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) → Set R3 :=
    fun t => relintGeom (tetFinset t) ∩ Metric.ball (g y₁) ρ₀
  have hΩ_props : ∀ {t}, t ∈ V_tilde.tets → S₁ ⊆ tetFinset t →
      IsPreconnected (Ω t) ∧ Ω t ⊆ W_open ∧ (Ω t).Nonempty := by
    intro t ht hS₁_t
    have hv₀_t : v₀ ∈ tetFinset t := hS₁_t hv₀_S₁
    have hPre : IsPreconnected (Ω t) :=
      ((hConv_relintGeom (tetFinset t)).inter (convex_ball (g y₁) ρ₀)).isPreconnected
    have hDisj := hDisj_tet ht hv₀_t
    have hSub : Ω t ⊆ W_open := by
      intro q ⟨hq_rel, hq_ball⟩
      exact ⟨hq_ball, Set.disjoint_left.mp hDisj hq_rel⟩
    obtain ⟨z_t, hzt_rel, hzt_dist⟩ :=
      hPerturbInBall ⟨v₀, hv₀_t⟩ (hz₁_in_simp hS₁_t) hρ₀_pos
    have hzt_ball : V_tilde.geomMap z_t ∈ Metric.ball (g y₁) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hzt_dist
    exact ⟨hPre, hSub, ⟨V_tilde.geomMap z_t, ⟨z_t, hzt_rel, rfl⟩, hzt_ball⟩⟩

  have hx₀_cube : x₀ ∈ closedCube3 1 := hKloc_sub hx₀_Kloc
  obtain ⟨t₀, ht₀, hBx₀_simp⟩ := hMaps_B hx₀_cube
  have hS₁_t₀ : S₁ ⊆ tetFinset t₀ :=
    hSupp_of_close hBx₀_simp
      (hB_close_of_rc x₀ hx₀_cube (lt_of_lt_of_le (hKloc_norm_lt x₀ hx₀_Kloc) hr_bound_le_rc))
  have hΩ_t₀ : Ω t₀ ⊆ U_int := by
    obtain ⟨hPre₀, hSub₀, _⟩ := hΩ_props ht₀ hS₁_t₀
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ :=
      Metric.isOpen_iff.mp (hOpen_U.inter Metric.isOpen_ball) (g x₀) ⟨hgx₀_U, hgx₀_ball⟩
    obtain ⟨z_seed, hz_seed_rel, hz_seed_dist⟩ :=
      hPerturbInBall ⟨v₀, hS₁_t₀ hv₀_S₁⟩ hBx₀_simp hr_u_pos
    have hseed_in : V_tilde.geomMap z_seed ∈ U_int ∩ Metric.ball (g y₁) ρ₀ := by
      apply hr_u_sub
      rw [Metric.mem_ball, dist_eq_norm]
      exact hz_seed_dist
    exact hClopenProp hPre₀ hSub₀
      ⟨V_tilde.geomMap z_seed, ⟨⟨z_seed, hz_seed_rel, rfl⟩, hseed_in.2⟩, hseed_in.1⟩

  have hSegInW : ∀ {t_s} {f : Finset (Fin V_tilde.n)} {z_s z_f : Fin V_tilde.n → ℝ},
      t_s ∈ V_tilde.tets → S₁ ⊆ tetFinset t_s → f ⊆ tetFinset t_s →
      z_s ∈ relintBary (tetFinset t_s) →
      V_tilde.geomMap z_s ∈ Metric.ball (g y₁) ρ₀ →
      z_f ∈ relintBary f →
      V_tilde.geomMap z_f ∈ W_open →
      segment ℝ (V_tilde.geomMap z_s) (V_tilde.geomMap z_f) ⊆ W_open := by
    intro t_s f z_s z_f ht_s hS₁_ts hf_sub hzs_rel hws_ball hzf_rel hpf_W q hq_seg
    rcases hq_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hq_ball : α • V_tilde.geomMap z_s + β • V_tilde.geomMap z_f ∈ Metric.ball (g y₁) ρ₀ :=
      convex_ball (g y₁) ρ₀ hws_ball hpf_W.1 hα hβ hαβ
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1
      simpa using hpf_W
    · have hcomb_rel : β • z_f + α • z_s ∈ relintBary (tetFinset t_s) :=
        hConv_carrier_relint (hSimp_mono hf_sub hzf_rel.1) hzs_rel hβ hα_pos (by linarith)
      have hgeom_eq : V_tilde.geomMap (β • z_f + α • z_s) =
          α • V_tilde.geomMap z_s + β • V_tilde.geomMap z_f := by
        change L_geom (β • z_f + α • z_s) = α • L_geom z_s + β • L_geom z_f
        rw [map_add, map_smul, map_smul, add_comm]
      have hq_Ω : α • V_tilde.geomMap z_s + β • V_tilde.geomMap z_f ∈ Ω t_s :=
        ⟨⟨β • z_f + α • z_s, hcomb_rel, hgeom_eq⟩, hq_ball⟩
      exact (hΩ_props ht_s hS₁_ts).2.1 hq_Ω

  have hΩ_step : ∀ {t_a t_b},
      (t_a ∈ V_tilde.tets ∧ t_b ∈ V_tilde.tets ∧
        S₁ ⊆ tetFinset t_a ∧ S₁ ⊆ tetFinset t_b ∧
        (tetFinset t_a ∩ tetFinset t_b).card = 3) →
      Ω t_a ⊆ U_int → Ω t_b ⊆ U_int := by
    rintro t_a t_b ⟨ht_a, ht_b, hS₁_a, hS₁_b, hf3⟩ hΩa
    let f := tetFinset t_a ∩ tetFinset t_b
    have hS₁_f : S₁ ⊆ f := Finset.subset_inter hS₁_a hS₁_b
    have hv₀_f : v₀ ∈ f := hS₁_f hv₀_S₁
    obtain ⟨z_f, hzf_rel, hzf_dist⟩ :=
      hPerturbInBall ⟨v₀, hv₀_f⟩ (hz₁_in_simp hS₁_f) hρ₀_pos
    let p_f : R3 := V_tilde.geomMap z_f
    have hpf_ball : p_f ∈ Metric.ball (g y₁) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hzf_dist
    have hpf_W : p_f ∈ W_open :=
      ⟨hpf_ball, Set.disjoint_left.mp (hDisj_face3 ht_a ht_b hv₀_f hf3) ⟨z_f, hzf_rel, rfl⟩⟩
    obtain ⟨_, _, ⟨_, ⟨z_a, hza_rel, rfl⟩, hwa_ball⟩⟩ := hΩ_props ht_a hS₁_a
    obtain ⟨hPre_b, hSub_b, ⟨_, ⟨z_b, hzb_rel, rfl⟩, hwb_ball⟩⟩ := hΩ_props ht_b hS₁_b
    let w_a : R3 := V_tilde.geomMap z_a
    let w_b : R3 := V_tilde.geomMap z_b
    have hwa_U : w_a ∈ U_int := hΩa ⟨⟨z_a, hza_rel, rfl⟩, hwa_ball⟩
    have hSeg_a_W : segment ℝ w_a p_f ⊆ W_open :=
      hSegInW ht_a hS₁_a Finset.inter_subset_left hza_rel hwa_ball hzf_rel hpf_W
    have hSeg_a_U : segment ℝ w_a p_f ⊆ U_int :=
      hClopenProp (convex_segment w_a p_f).isPreconnected hSeg_a_W
        ⟨w_a, left_mem_segment ℝ w_a p_f, hwa_U⟩
    have hpf_U : p_f ∈ U_int := hSeg_a_U (right_mem_segment ℝ w_a p_f)
    have hSeg_b_W : segment ℝ w_b p_f ⊆ W_open :=
      hSegInW ht_b hS₁_b Finset.inter_subset_right hzb_rel hwb_ball hzf_rel hpf_W
    have hSeg_b_U : segment ℝ w_b p_f ⊆ U_int :=
      hClopenProp (convex_segment w_b p_f).isPreconnected hSeg_b_W
        ⟨p_f, right_mem_segment ℝ w_b p_f, hpf_U⟩
    have hwb_U : w_b ∈ U_int := hSeg_b_U (left_mem_segment ℝ w_b p_f)
    exact hClopenProp hPre_b hSub_b ⟨w_b, ⟨⟨z_b, hzb_rel, rfl⟩, hwb_ball⟩, hwb_U⟩

  have hΩ_walk : ∀ {t},
      Relation.ReflTransGen
        (fun t_a t_b => t_a ∈ V_tilde.tets ∧ t_b ∈ V_tilde.tets ∧
          S₁ ⊆ tetFinset t_a ∧ S₁ ⊆ tetFinset t_b ∧
          (tetFinset t_a ∩ tetFinset t_b).card = 3)
        t₀ t →
      Ω t ⊆ U_int := by
    intro t hWalk
    induction hWalk with
    | refl => exact hΩ_t₀
    | tail _ hStep ih => exact hΩ_step hStep ih

  have hCov : ∀ t ∈ V_tilde.tets, S₁ ⊆ tetFinset t →
      ∀ z ∈ simplexCarrier V_tilde.n (tetFinset t),
        V_tilde.geomMap z ∈ Metric.ball (g y₁) ρ₀ →
        V_tilde.geomMap z ∈ K_img := by
    intro t ht hS₁_t z hz_simp hz_ball
    have hΩ_t : Ω t ⊆ U_int :=
      hΩ_walk (hConn S₁ hS₁_ne t₀ ht₀ t ht hS₁_t₀ hS₁_t)
    rw [← hClosed_Kimg.closure_eq, mem_closure_iff]
    intro O hO hp_O
    obtain ⟨δ_O, hδ_O_pos, hδ_O_sub⟩ := Metric.isOpen_iff.mp hO (V_tilde.geomMap z) hp_O
    have hp_dist : ‖V_tilde.geomMap z - g y₁‖ < ρ₀ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz_ball
    let r_p : ℝ := min δ_O (ρ₀ - ‖V_tilde.geomMap z - g y₁‖)
    have hr_p_pos : 0 < r_p := lt_min hδ_O_pos (by linarith)
    obtain ⟨z_p, hzp_rel, hzp_dist⟩ :=
      hPerturbInBall ⟨v₀, hS₁_t hv₀_S₁⟩ hz_simp hr_p_pos
    have hzp_O : V_tilde.geomMap z_p ∈ O := by
      apply hδ_O_sub
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hzp_dist (min_le_left _ _)
    have hzp_ball : V_tilde.geomMap z_p ∈ Metric.ball (g y₁) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖V_tilde.geomMap z_p - g y₁‖ ≤
          ‖V_tilde.geomMap z_p - V_tilde.geomMap z‖ + ‖V_tilde.geomMap z - g y₁‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (V_tilde.geomMap z_p - V_tilde.geomMap z) (V_tilde.geomMap z - g y₁)
      have hlt2 : ‖V_tilde.geomMap z_p - V_tilde.geomMap z‖ < ρ₀ - ‖V_tilde.geomMap z - g y₁‖ :=
        lt_of_lt_of_le hzp_dist (min_le_right _ _)
      linarith
    exact ⟨V_tilde.geomMap z_p, hzp_O, hU_sub_K (hΩ_t ⟨⟨z_p, hzp_rel, rfl⟩, hzp_ball⟩)⟩

  let L_pos : ℝ := (∑ v : Fin V_tilde.n, ‖V_tilde.pos v‖) + 1
  have hSum_pos_nn : 0 ≤ ∑ v : Fin V_tilde.n, ‖V_tilde.pos v‖ :=
    Finset.sum_nonneg (fun v _ => norm_nonneg _)
  have hLpos_pos : 0 < L_pos := by dsimp only [L_pos]; linarith
  let η : ℝ := min (μ₁ / 2) (ρ₀ / L_pos)
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hρ₀_pos hLpos_pos)
  refine ⟨η, hη_pos, ?_⟩
  intro w hw_carr hw_η
  obtain ⟨t_w, ht_w, hw_simp⟩ := hw_carr
  have hw_μ : ∀ v : Fin V_tilde.n, |w v - z₁ v| < μ₁ / 2 :=
    fun v => lt_of_lt_of_le (hw_η v) (min_le_left _ _)
  have hS₁_tw : S₁ ⊆ tetFinset t_w := hSupp_of_close hw_simp hw_μ
  have hw_star : w ∈ V_tilde.closedStar v₀ := ⟨t_w, ht_w, hS₁_tw hv₀_S₁, hw_simp⟩
  have hw_ball : V_tilde.geomMap w ∈ Metric.ball (g y₁) ρ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_sum : V_tilde.geomMap w - g y₁ =
        ∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.pos v := by
      dsimp only [g, CombMan3.geomMap]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [sub_smul]
    rw [hdiff_sum]
    have hle1 : ‖∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.pos v‖ ≤
        ∑ v : Fin V_tilde.n, |w v - z₁ v| * ‖V_tilde.pos v‖ := by
      calc ‖∑ v : Fin V_tilde.n, (w v - z₁ v) • V_tilde.pos v‖
          ≤ ∑ v : Fin V_tilde.n, ‖(w v - z₁ v) • V_tilde.pos v‖ :=
            norm_sum_le Finset.univ _
        _ = ∑ v : Fin V_tilde.n, |w v - z₁ v| * ‖V_tilde.pos v‖ := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
    have hle2 : ∑ v : Fin V_tilde.n, |w v - z₁ v| * ‖V_tilde.pos v‖ ≤
        η * (∑ v : Fin V_tilde.n, ‖V_tilde.pos v‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_right (le_of_lt (hw_η v)) (norm_nonneg _))
    have hη_le : η ≤ ρ₀ / L_pos := min_le_right _ _
    have hmul_le : η * L_pos ≤ ρ₀ := (le_div_iff₀ hLpos_pos).mp hη_le
    dsimp only [L_pos] at hmul_le
    nlinarith
  obtain ⟨x, hx_Kloc, hgx_eq⟩ := hCov t_w ht_w hS₁_tw w hw_simp hw_ball
  have hx_cube : x ∈ closedCube3 1 := hKloc_sub hx_Kloc
  have hx_lt_rb : ‖x - y₁‖ < r_bound := hKloc_norm_lt x hx_Kloc
  have hBx_star : B_til x ∈ V_tilde.closedStar v₀ :=
    hB_star_of_rc x hx_cube (lt_of_lt_of_le hx_lt_rb hr_bound_le_rc)
  have hBx_eq_w : B_til x = w := hInj_star hBx_star hw_star hgx_eq
  exact ⟨x, hx_cube, hBx_eq_w, lt_of_lt_of_le hx_lt_rb hr_bound_le_r⟩


theorem zmod2_cover_bary_and_bicollar_openness : ∀ (M : Set R3) (V V_tilde : CombMan3)
      (p_cov : Fin V_tilde.n → Fin V.n) (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
      (cells_til : List PolyCell3) (B_til : R3 → (Fin V_tilde.n → ℝ)),
      IsValidCombMan3 M V →
      IsValidCombMan3 M V_tilde →
      IsZMod2DoubleCover V V_tilde p_cov τ_cov →
      ContinuousOn B_til (closedCube3 1) →
      Set.InjOn B_til (closedCube3 1) →
      Set.MapsTo B_til (closedCube3 1) V_tilde.carrier →
      IsPolyCellPartition (closedCube3 1) cells_til →
      (∀ H ∈ cells_til,
        (∃ A : R3 →ᵃ[ℝ] (Fin V_tilde.n → ℝ), Set.EqOn B_til A (polyCellSet H)) ∧
        (∃ t ∈ V_tilde.tets, B_til '' (polyCellSet H) ⊆ simplexCarrier V_tilde.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, B_til x ∈ V_tilde.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      Set.MapsTo (pushBary p_cov) V_tilde.carrier V.carrier ∧
      Set.MapsTo (pushBary τ_cov) V_tilde.carrier V_tilde.carrier ∧
      (∀ z : Fin V_tilde.n → ℝ,
        pushBary τ_cov (pushBary τ_cov z) = z ∧
        pushBary p_cov (pushBary τ_cov z) = pushBary p_cov z ∧
        V.geomMap (pushBary p_cov z) = V_tilde.geomMap z) ∧
      (∀ z₁ ∈ V_tilde.carrier, ∀ z₂ ∈ V_tilde.carrier,
        pushBary p_cov z₁ = pushBary p_cov z₂ ↔ (z₁ = z₂ ∨ z₂ = pushBary τ_cov z₁)) ∧
      (∀ z ∈ V_tilde.carrier,
        (pushBary p_cov z ∈ V.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier) ∧
        (pushBary p_cov z ∈ V.newBdryCarrier ↔ z ∈ V_tilde.newBdryCarrier)) ∧
      (∀ t_til ∈ V_tilde.tets, ∃ t_V ∈ V.tets,
        (pushBary p_cov) '' (simplexCarrier V_tilde.n (tetFinset t_til)) ⊆
          simplexCarrier V.n (tetFinset t_V)) ∧
      ∃ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
        (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
        IsValidDeckInvolutionData d₀ D_til Θ deckPieces ∧
        (∀ x ∈ closedCube3 1, x ∈ D_til ↔ pushBary τ_cov (B_til x) ∈ B_til '' closedCube3 1) ∧
        (∀ x ∈ D_til, B_til (Θ x) = pushBary τ_cov (B_til x)) :=
by
  intro M V V_tilde p_cov τ_cov cells_til B_til
    hValid_V hValid_til hCov hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B

  
  obtain ⟨hMaps_p, hMaps_τ, hBaryId, hFixFree, hFiber2, hBdryRefl, hSimp_p⟩ :=
    zmod2_bary_cover_fibers_and_bdry M V V_tilde p_cov τ_cov hValid_V hValid_til hCov

  have hτ_id_geom : ∀ z : Fin V_tilde.n → ℝ,
      pushBary τ_cov (pushBary τ_cov z) = z ∧
      V_tilde.geomMap (pushBary τ_cov z) = V_tilde.geomMap z := by
    intro z
    refine ⟨(hBaryId z).1, ?_⟩
    calc V_tilde.geomMap (pushBary τ_cov z)
        = V.geomMap (pushBary p_cov (pushBary τ_cov z)) := ((hBaryId (pushBary τ_cov z)).2.2).symm
      _ = V.geomMap (pushBary p_cov z) := by rw [(hBaryId z).2.1]
      _ = V_tilde.geomMap z := (hBaryId z).2.2

  have hτ_bdry : ∀ z ∈ V_tilde.carrier,
      pushBary τ_cov z ∈ V_tilde.bdryCarrier ↔ z ∈ V_tilde.bdryCarrier := by
    intro z hz
    rw [← (hBdryRefl (pushBary τ_cov z) (hMaps_τ hz)).1, (hBaryId z).2.1, (hBdryRefl z hz).1]

  
  obtain ⟨d₀, D_til, Θ, deckPieces,
      hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq, hDeckPieces,
      hCont_Θ, hMaps_Θ, hInvSep_Θ, hLat_Θ, hMem_D, hEq_Θ⟩ :=
    polyhedral_deck_pieces_and_sep M V_tilde τ_cov cells_til B_til
      hValid_til hMaps_τ hτ_id_geom hFixFree hτ_bdry
      hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B

  
  let AdjIn : Finset (Fin V_tilde.n) →
      (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) →
      (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n) → Prop :=
    fun S t_a t_b => t_a ∈ V_tilde.tets ∧ t_b ∈ V_tilde.tets ∧
      S ⊆ tetFinset t_a ∧ S ⊆ tetFinset t_b ∧
      (tetFinset t_a ∩ tetFinset t_b).card = 3

  have hAdjMono : ∀ {S' S : Finset (Fin V_tilde.n)} {t₁ t₂},
      S' ⊆ S → Relation.ReflTransGen (AdjIn S) t₁ t₂ →
      Relation.ReflTransGen (AdjIn S') t₁ t₂ := by
    intro S' S t₁ t₂ hSub hRT
    exact @Relation.ReflTransGen.mono _ (AdjIn S) (AdjIn S')
      (fun a b ⟨ha, hb, hSa, hSb, hc⟩ =>
        ⟨ha, hb, Finset.Subset.trans hSub hSa, Finset.Subset.trans hSub hSb, hc⟩)
      t₁ t₂ hRT

  have hTetInj : ∀ {t₁ t₂}, t₁ ∈ V_tilde.tets → t₂ ∈ V_tilde.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
    have hAux : ∀ (L : List (Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n × Fin V_tilde.n)),
        (L.map tetFinset).Nodup → ∀ {t₁ t₂}, t₁ ∈ L → t₂ ∈ L →
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
      intro L
      induction L with
      | nil =>
        intro _ _ _ ht₁
        cases ht₁
      | cons a as ih =>
        intro hnd t₁ t₂ ht₁ ht₂ heq
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · rfl
        · exfalso
          exact hnd.1 (heq ▸ List.mem_map_of_mem ht₂')
        · exfalso
          exact hnd.1 (heq.symm ▸ List.mem_map_of_mem ht₁')
        · exact ih hnd.2 ht₁' ht₂' heq
    intro t₁ t₂ ht₁ ht₂ heq
    exact hAux V_tilde.tets hValid_til.2.1 ht₁ ht₂ heq

  have hTetCard : ∀ t ∈ V_tilde.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet : 0 < det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
        (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
        (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) :=
      hValid_til.2.2.2.1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h
      have h0 : det3Vec (V_tilde.pos t.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.1 - V_tilde.pos t.1)
          (V_tilde.pos t.2.2.2 - V_tilde.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]

  have hSdiffNe : ∀ {t} {A : Finset (Fin V_tilde.n)},
      t ∈ V_tilde.tets → A.card < 4 → (tetFinset t \ A).Nonempty := by
    intro t A ht hlt
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have hle : (tetFinset t).card ≤ A.card := Finset.card_le_card hne
    rw [hTetCard t ht] at hle
    omega

  have hConn4 : ∀ (S : Finset (Fin V_tilde.n)), S.card = 4 →
      ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ →
        Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
    intro S hS4 t₁ ht₁ t₂ ht₂ hS₁ hS₂
    have hEq1 : S = tetFinset t₁ :=
      Finset.eq_of_subset_of_card_le hS₁ (by rw [hTetCard t₁ ht₁, hS4])
    have hEq2 : S = tetFinset t₂ :=
      Finset.eq_of_subset_of_card_le hS₂ (by rw [hTetCard t₂ ht₂, hS4])
    have ht_eq : t₁ = t₂ := hTetInj ht₁ ht₂ (hEq1.symm.trans hEq2)
    subst ht_eq
    exact Relation.ReflTransGen.refl

  have hConn3 : ∀ (f : Finset (Fin V_tilde.n)), f.card = 3 →
      ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        f ⊆ tetFinset t₁ → f ⊆ tetFinset t₂ →
        Relation.ReflTransGen (AdjIn f) t₁ t₂ := by
    intro f hf3 t₁ ht₁ t₂ ht₂ hf₁ hf₂
    by_cases hEq : t₁ = t₂
    · subst hEq
      exact Relation.ReflTransGen.refl
    · have hSetNe : tetFinset t₁ ≠ tetFinset t₂ := fun h => hEq (hTetInj ht₁ ht₂ h)
      let I := tetFinset t₁ ∩ tetFinset t₂
      have hfI : f ⊆ I := Finset.subset_inter hf₁ hf₂
      have h3le : 3 ≤ I.card := hf3 ▸ Finset.card_le_card hfI
      have hle4 : I.card ≤ 4 :=
        hTetCard t₁ ht₁ ▸ Finset.card_le_card Finset.inter_subset_left
      have hne4 : I.card ≠ 4 := by
        intro h4
        have hI1 : I = tetFinset t₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hTetCard t₁ ht₁, h4])
        have hI2 : I = tetFinset t₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hTetCard t₂ ht₂, h4])
        exact hSetNe (hI1.symm.trans hI2)
      have hI3 : I.card = 3 := by omega
      exact Relation.ReflTransGen.single ⟨ht₁, ht₂, hf₁, hf₂, hI3⟩

  have hConn2 : ∀ (e : Finset (Fin V_tilde.n)), e.card = 2 →
      ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        e ⊆ tetFinset t₁ → e ⊆ tetFinset t₂ →
        Relation.ReflTransGen (AdjIn e) t₁ t₂ := by
    intro e he2 t₁ ht₁ t₂ ht₂ he₁ he₂
    have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
    have he_simp : V_tilde.isSimplexOf e := ⟨he_ne, t₁, ht₁, he₁⟩
    let lkEdges := (V_tilde.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
      (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges :=
      (hValid_til.2.2.2.2.2.2.1 e he2 he_simp).1
    obtain ⟨u₁, hu₁⟩ := hSdiffNe ht₁ (show e.card < 4 by omega)
    obtain ⟨u₂, hu₂⟩ := hSdiffNe ht₂ (show e.card < 4 by omega)
    have hu₁_lk : u₁ ∈ lkVerts := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, tetFinset t₁ \ e,
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true he₁⟩, rfl⟩, hu₁⟩
    have hu₂_lk : u₂ ∈ lkVerts := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, tetFinset t₂ \ e,
        List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true he₂⟩, rfl⟩, hu₂⟩
    have hWalk := hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk
    refine @Relation.ReflTransGen.head_induction_on _
      (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₂
      (fun a _ => ∀ t_cur ∈ V_tilde.tets, e ⊆ tetFinset t_cur →
        a ∈ tetFinset t_cur \ e → Relation.ReflTransGen (AdjIn e) t_cur t₂)
      u₁ hWalk ?_ ?_ t₁ ht₁ he₁ hu₁
    · intro t_cur ht_cur he_cur hu₂_cur
      let f := insert u₂ e
      have hu₂_not : u₂ ∉ e := (Finset.mem_sdiff.mp hu₂).2
      have hf3 : f.card = 3 := by
        dsimp only [f]
        rw [Finset.card_insert_of_notMem hu₂_not, he2]
      have hf_cur : f ⊆ tetFinset t_cur :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₂_cur).1, he_cur⟩
      have hf₂ : f ⊆ tetFinset t₂ :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₂).1, he₂⟩
      exact hAdjMono (Finset.subset_insert u₂ e)
        (hConn3 f hf3 t_cur ht_cur t₂ ht₂ hf_cur hf₂)
    · intro a c hStep _ ih t_cur ht_cur he_cur ha_cur
      rcases hStep with ⟨s, hs_lk, ha_s, hc_s⟩
      rcases List.mem_map.mp hs_lk with ⟨t_mid, ht_mid_f, rfl⟩
      rcases List.mem_filter.mp ht_mid_f with ⟨ht_mid, he_mid_dec⟩
      have he_mid : e ⊆ tetFinset t_mid := of_decide_eq_true he_mid_dec
      let f := insert a e
      have ha_not : a ∉ e := (Finset.mem_sdiff.mp ha_cur).2
      have hf3 : f.card = 3 := by
        dsimp only [f]
        rw [Finset.card_insert_of_notMem ha_not, he2]
      have hf_cur : f ⊆ tetFinset t_cur :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_cur).1, he_cur⟩
      have hf_mid : f ⊆ tetFinset t_mid :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_s).1, he_mid⟩
      have h1 : Relation.ReflTransGen (AdjIn e) t_cur t_mid :=
        hAdjMono (Finset.subset_insert a e)
          (hConn3 f hf3 t_cur ht_cur t_mid ht_mid hf_cur hf_mid)
      exact h1.trans (ih t_mid ht_mid he_mid hc_s)

  have hConn1 : ∀ (v₀ : Fin V_tilde.n),
      ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t₁ →
        ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t₂ →
        Relation.ReflTransGen (AdjIn {v₀}) t₁ t₂ := by
    intro v₀ t₁ ht₁ t₂ ht₂ hv₁ hv₂
    have hv₁_mem : v₀ ∈ tetFinset t₁ := Finset.singleton_subset_iff.mp hv₁
    have hv₂_mem : v₀ ∈ tetFinset t₂ := Finset.singleton_subset_iff.mp hv₂
    let lkTris := (V_tilde.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
      (fun t => tetFinset t \ {v₀})
    let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
    have hLkConn : IsSimpleGraphConn lkVerts lkTris :=
      (hValid_til.2.2.2.2.2.2.2.1 v₀).1
    obtain ⟨u₁, hu₁⟩ := hSdiffNe ht₁ (show ({v₀} : Finset (Fin V_tilde.n)).card < 4 by simp)
    obtain ⟨u₂, hu₂⟩ := hSdiffNe ht₂ (show ({v₀} : Finset (Fin V_tilde.n)).card < 4 by simp)
    have hu₁_lk : u₁ ∈ lkVerts := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, tetFinset t₁ \ {v₀},
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₁_mem⟩, rfl⟩, hu₁⟩
    have hu₂_lk : u₂ ∈ lkVerts := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, tetFinset t₂ \ {v₀},
        List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₂_mem⟩, rfl⟩, hu₂⟩
    have hWalk := hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk
    refine @Relation.ReflTransGen.head_induction_on _
      (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) u₂
      (fun a _ => ∀ t_cur ∈ V_tilde.tets, ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t_cur →
        a ∈ tetFinset t_cur \ {v₀} → Relation.ReflTransGen (AdjIn {v₀}) t_cur t₂)
      u₁ hWalk ?_ ?_ t₁ ht₁ hv₁ hu₁
    · intro t_cur ht_cur hv_cur hu₂_cur
      let e : Finset (Fin V_tilde.n) := insert u₂ {v₀}
      have hu₂_not : u₂ ∉ ({v₀} : Finset (Fin V_tilde.n)) := (Finset.mem_sdiff.mp hu₂).2
      have he2 : e.card = 2 := by
        dsimp only [e]
        rw [Finset.card_insert_of_notMem hu₂_not, Finset.card_singleton]
      have he_cur : e ⊆ tetFinset t_cur :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₂_cur).1, hv_cur⟩
      have he₂ : e ⊆ tetFinset t₂ :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hu₂).1, hv₂⟩
      exact hAdjMono (Finset.subset_insert u₂ {v₀})
        (hConn2 e he2 t_cur ht_cur t₂ ht₂ he_cur he₂)
    · intro a c hStep _ ih t_cur ht_cur hv_cur ha_cur
      rcases hStep with ⟨f, hf_lk, ha_f, hc_f⟩
      rcases List.mem_map.mp hf_lk with ⟨t_mid, ht_mid_f, rfl⟩
      rcases List.mem_filter.mp ht_mid_f with ⟨ht_mid, hv_mid_dec⟩
      have hv_mid : ({v₀} : Finset (Fin V_tilde.n)) ⊆ tetFinset t_mid :=
        Finset.singleton_subset_iff.mpr (of_decide_eq_true hv_mid_dec)
      let e : Finset (Fin V_tilde.n) := insert a {v₀}
      have ha_not : a ∉ ({v₀} : Finset (Fin V_tilde.n)) := (Finset.mem_sdiff.mp ha_cur).2
      have he2 : e.card = 2 := by
        dsimp only [e]
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_singleton]
      have he_cur : e ⊆ tetFinset t_cur :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_cur).1, hv_cur⟩
      have he_mid : e ⊆ tetFinset t_mid :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_f).1, hv_mid⟩
      have h1 : Relation.ReflTransGen (AdjIn {v₀}) t_cur t_mid :=
        hAdjMono (Finset.subset_insert a {v₀})
          (hConn2 e he2 t_cur ht_cur t_mid ht_mid he_cur he_mid)
      exact h1.trans (ih t_mid ht_mid hv_mid hc_f)

  have hConn : ∀ (S : Finset (Fin V_tilde.n)), S.Nonempty →
      ∀ t₁ ∈ V_tilde.tets, ∀ t₂ ∈ V_tilde.tets,
        S ⊆ tetFinset t₁ → S ⊆ tetFinset t₂ →
        Relation.ReflTransGen (AdjIn S) t₁ t₂ := by
    intro S hS_ne t₁ ht₁ t₂ ht₂ hS₁ hS₂
    have hge1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    have hle4 : S.card ≤ 4 := hTetCard t₁ ht₁ ▸ Finset.card_le_card hS₁
    by_cases hc1 : S.card = 1
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hc1
      exact hConn1 v₀ t₁ ht₁ t₂ ht₂ hS₁ hS₂
    · by_cases hc2 : S.card = 2
      · exact hConn2 S hc2 t₁ ht₁ t₂ ht₂ hS₁ hS₂
      · by_cases hc3 : S.card = 3
        · exact hConn3 S hc3 t₁ ht₁ t₂ ht₂ hS₁ hS₂
        · have hc4 : S.card = 4 := by omega
          exact hConn4 S hc4 t₁ ht₁ t₂ ht₂ hS₁ hS₂

  
  have hLocSurj :=
    bicollar_clopen_star_local_surj pa_open_image_and_sub_partition
      M V_tilde cells_til B_til hValid_til hConn
      hCont_B hInj_B hMaps_B hPart_B hAff_B hProp_B

  let L_τ : (Fin V_tilde.n → ℝ) →ₗ[ℝ] (Fin V_tilde.n → ℝ) := {
    toFun := pushBary τ_cov
    map_add' := fun x y => by
      ext j
      simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext j
      simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
  }
  have hCont_f : ContinuousOn (fun y' : R3 => pushBary τ_cov (B_til y')) (closedCube3 1) :=
    L_τ.continuous_of_finiteDimensional.comp_continuousOn hCont_B

  have hClause8 : ∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 → ∀ r : ℝ, 0 < r →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ closedCube3 1,
        ‖y' - Θ y₁‖ < δ → y' ∈ D_til ∧ ‖Θ y' - y₁‖ < r := by
    intro y₁ hy₁ hy₁_z _ r hr
    have hy₁_cube : y₁ ∈ closedCube3 1 := hSub_D hy₁
    have hΘy₁_D : Θ y₁ ∈ D_til := hMaps_Θ hy₁
    have hΘy₁_cube : Θ y₁ ∈ closedCube3 1 := hSub_D hΘy₁_D
    obtain ⟨η, hη_pos, hSurj_η⟩ := hLocSurj y₁ hy₁_cube hy₁_z r hr
    obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
      Metric.continuousOn_iff.mp hCont_f (Θ y₁) hΘy₁_cube η hη_pos
    have hf_Θy₁ : pushBary τ_cov (B_til (Θ y₁)) = B_til y₁ := by
      rw [hEq_Θ y₁ hy₁, (hBaryId (B_til y₁)).1]
    refine ⟨δ, hδ_pos, ?_⟩
    intro y' hy'_cube hy'_dist
    have hf_dist : ‖pushBary τ_cov (B_til y') - B_til y₁‖ < η := by
      have hraw := hδ_spec y' hy'_cube (by rwa [dist_eq_norm])
      rwa [hf_Θy₁, dist_eq_norm] at hraw
    have hCoord : ∀ v : Fin V_tilde.n, |pushBary τ_cov (B_til y') v - B_til y₁ v| < η := by
      intro v
      have hle : ‖(pushBary τ_cov (B_til y') - B_til y₁) v‖ ≤
          ‖pushBary τ_cov (B_til y') - B_til y₁‖ :=
        norm_le_pi_norm (pushBary τ_cov (B_til y') - B_til y₁) v
      rw [Pi.sub_apply, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hf_dist
    have hw_mem : pushBary τ_cov (B_til y') ∈ V_tilde.carrier :=
      hMaps_τ (hMaps_B hy'_cube)
    obtain ⟨x, hx_cube, hx_eq, hx_dist⟩ :=
      hSurj_η (pushBary τ_cov (B_til y')) hw_mem hCoord
    have hy'_D : y' ∈ D_til :=
      (hMem_D y' hy'_cube).mpr ⟨x, hx_cube, hx_eq⟩
    have hΘy'_cube : Θ y' ∈ closedCube3 1 := hSub_D (hMaps_Θ hy'_D)
    have hΘy'_eq_x : Θ y' = x :=
      hInj_B hΘy'_cube hx_cube ((hEq_Θ y' hy'_D).trans hx_eq.symm)
    rw [hΘy'_eq_x]
    exact ⟨hy'_D, hx_dist⟩

  exact ⟨hMaps_p, hMaps_τ, hBaryId, hFiber2, hBdryRefl, hSimp_p,
    d₀, D_til, Θ, deckPieces,
    ⟨hd₀_pos, hd₀_lt, hComp_D, hSub_D, hDeckEq, hDeckPieces,
      hCont_Θ, hMaps_Θ, hInvSep_Θ, hLat_Θ, hClause8⟩,
    hMem_D, hEq_Θ⟩

