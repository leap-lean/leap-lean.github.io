import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pl_link_cyclic_subdiv_and_ear_moves : PLLinkMoveToolkit :=
by
  
  
  
  have hGetElem_eq_getD : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 :=
    fun P k hk => (List.getD_eq_getElem P 0 hk).symm

  let edgeSeg : List R3 → ℕ → Set R3 :=
    fun P k => segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0)

  let edgeUnion : List R3 → Set R3 :=
    fun P => ⋃ i : Fin P.length, edgeSeg P i.val

  let segSimple : List R3 → Prop :=
    fun V =>
      3 ≤ V.length ∧
      (∀ k < V.length, V.getD k 0 ≠ V.getD ((k + 1) % V.length) 0) ∧
      (∀ k < V.length,
        edgeSeg V k ∩ edgeSeg V ((k + 1) % V.length) ⊆ {V.getD ((k + 1) % V.length) 0}) ∧
      (∀ k₁ < V.length, ∀ k₂ < V.length,
        k₁ ≠ k₂ → (k₁ + 1) % V.length ≠ k₂ → (k₂ + 1) % V.length ≠ k₁ →
        Disjoint (edgeSeg V k₁) (edgeSeg V k₂))

  have hGetD_append_left : ∀ (X Y : List R3) (k : ℕ),
      k < X.length → (X ++ Y).getD k 0 = X.getD k 0 := by
    intro X Y k hk
    have hkXY : k < (X ++ Y).length := by simp only [List.length_append]; omega
    rw [List.getD_eq_getElem (X ++ Y) 0 hkXY, List.getD_eq_getElem X 0 hk,
      List.getElem_append_left hk]

  have hGetD_append_right : ∀ (X Y : List R3) (k : ℕ),
      X.length ≤ k → k < X.length + Y.length →
      (X ++ Y).getD k 0 = Y.getD (k - X.length) 0 := by
    intro X Y k hle hk
    have hkXY : k < (X ++ Y).length := by simp only [List.length_append]; omega
    have hkY : k - X.length < Y.length := by omega
    rw [List.getD_eq_getElem (X ++ Y) 0 hkXY, List.getD_eq_getElem Y 0 hkY,
      List.getElem_append_right hle]

  have plCurve_edge_eval : ∀ (V : List R3) (k : Fin V.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k.val : ℝ) + α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    have hn_pos_nat : 0 < V.length := Nat.zero_lt_of_lt k.isLt
    have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn_pos_nat
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hk_le : (k.val : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have ht_mem : ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    refine ⟨ht_mem, ?_⟩
    have hdiv_mem : ((k.val : ℝ) + α) / (V.length : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ht_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr ht_mem.2⟩
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr hdiv_mem
    have hfl_α : Int.floor α = 0 := Int.floor_eq_zero_iff.mpr hα
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte, hGetElem_eq_getD]
    have hs_eq : ((k.val : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ) = (k.val : ℝ) + α := by
      rw [hfl_div]; ring
    have hk_toNat : (Int.floor (((k.val : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ))).toNat = k.val := by
      rw [hs_eq, Int.floor_natCast_add, hfl_α, add_zero, Int.toNat_natCast]
    rw [hk_toNat, hs_eq, Nat.mod_eq_of_lt k.isLt]
    have hsub : (k.val : ℝ) + α - (k.val : ℝ) = α := by ring
    rw [hsub]

  have ico_nat_decomp : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
      ∃ (k : Fin n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ s = (k.val : ℝ) + α := by
    intro n _ s hs
    have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hfl_lt : Int.floor s < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs.2)
    let kv : ℕ := (Int.floor s).toNat
    have hkv_z : (kv : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
    have hkv_lt : kv < n := by omega
    have hkv_r : (kv : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hkv_z
    refine ⟨⟨kv, hkv_lt⟩, s - (kv : ℝ), ⟨?_, ?_⟩, by ring⟩
    · have := Int.floor_le s; linarith
    · have := Int.lt_floor_add_one s; linarith

  have ico_nat_unique : ∀ {n : ℕ} (k₁ k₂ : Fin n) {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁.val : ℝ) + α₁ = (k₂.val : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro n k₁ k₂ α₁ α₂ hα₁ hα₂ heq
    have hfl := congrArg Int.floor heq
    rw [Int.floor_natCast_add, Int.floor_natCast_add,
      Int.floor_eq_zero_iff.mpr hα₁, Int.floor_eq_zero_iff.mpr hα₂,
      add_zero, add_zero] at hfl
    have hk_eq : k₁.val = k₂.val := Int.ofNat.inj hfl
    exact ⟨Fin.ext hk_eq, by rw [hk_eq] at heq; linarith⟩

  let edgeParam : ∀ (n : ℕ), Fin n → ℝ → ℝ :=
    fun n k α => if α < 1 then (k.val : ℝ) + α else (((k.val + 1) % n : ℕ) : ℝ)

  have edgeParam_spec : ∀ (V : List R3) (k : Fin V.length) {α : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 →
      edgeParam V.length k α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V (edgeParam V.length k α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    dsimp only [edgeParam]
    split_ifs with hlt
    · exact plCurve_edge_eval V k α ⟨hα.1, hlt⟩
    · have hα1 : α = 1 := by linarith [hα.2]
      subst hα1
      let k' : Fin V.length := ⟨(k.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
      obtain ⟨hmem, hev⟩ := plCurve_edge_eval V k' 0 h0
      dsimp only [k'] at hmem hev
      rw [add_zero] at hmem hev
      refine ⟨hmem, ?_⟩
      rw [hev]; simp

  have hImgEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = edgeUnion V := by
    intro V h3
    ext x
    simp only [plPolyImage, edgeUnion, edgeSeg, Set.mem_image, Set.mem_iUnion, segment_eq_image ℝ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, α, hα, rfl⟩ := ico_nat_decomp (by omega) s hs
      exact ⟨k, α, ⟨hα.1, hα.2.le⟩, (plCurve_edge_eval V k α hα).2.symm⟩
    · rintro ⟨k, α, hα, rfl⟩
      obtain ⟨hmem, hev⟩ := edgeParam_spec V k hα
      exact ⟨edgeParam V.length k α, hmem, hev⟩

  have mod_succ_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 1) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : i.val + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self]; omega

  have mod_add_two_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 2) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt2 : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2]; omega
    · by_cases hlt1 : i.val + 1 < n
      · have heq : i.val + 2 = n := by omega
        rw [heq, Nat.mod_self]; omega
      · have heq1 : i.val + 1 = n := by have := i.isLt; omega
        have heq2 : i.val + 2 = 1 + n := by omega
        rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

  have hMod_succ_inj : ∀ {n x y : ℕ}, x < n → y < n →
      (x + 1) % n = (y + 1) % n → x = y := by
    intro n x y hx hy heq
    by_cases hx1 : x + 1 < n <;> by_cases hy1 : y + 1 < n
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at heq; omega
    · have hyn : y + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hx1, hyn, Nat.mod_self] at heq; omega
    · have hxn : x + 1 = n := by omega
      rw [hxn, Nat.mod_self, Nat.mod_eq_of_lt hy1] at heq; omega
    · omega

  have simple_seg_eq_cases : ∀ {V : List R3}, IsSimplePoly V →
      ∀ (i j : Fin V.length) {α β : ℝ},
        α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
          (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 →
        (i = j ∧ α = β) ∨
        ((i.val + 1) % V.length = j.val ∧ α = 1 ∧ β = 0) ∨
        (i.val = (j.val + 1) % V.length ∧ α = 0 ∧ β = 1) := by
    intro V hSimp i j α β hα hβ heq
    obtain ⟨hmem_i, hev_i⟩ := edgeParam_spec V i hα
    obtain ⟨hmem_j, hev_j⟩ := edgeParam_spec V j hβ
    have hp_eq : edgeParam V.length i α = edgeParam V.length j β :=
      hSimp.2 _ hmem_i _ hmem_j (by rw [hev_i, hev_j, heq])
    dsimp only [edgeParam] at hp_eq
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    by_cases hα_lt : α < 1 <;> by_cases hβ_lt : β < 1
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      exact Or.inl (ico_nat_unique i j ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hp_eq)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hβ1 : β = 1 := by linarith [hβ.2]
      let j' : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      have hp_eq' : (i.val : ℝ) + α = (j'.val : ℝ) + 0 := by dsimp only [j']; linarith
      obtain ⟨hij', hα0⟩ := ico_nat_unique i j' ⟨hα.1, hα_lt⟩ h0 hp_eq'
      exact Or.inr (Or.inr ⟨congrArg Fin.val hij', hα0, hβ1⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hα1 : α = 1 := by linarith [hα.2]
      let i' : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hp_eq' : (i'.val : ℝ) + 0 = (j.val : ℝ) + β := by dsimp only [i']; linarith
      obtain ⟨hi'j, hβ0⟩ := ico_nat_unique i' j h0 ⟨hβ.1, hβ_lt⟩ hp_eq'
      exact Or.inr (Or.inl ⟨congrArg Fin.val hi'j, hα1, hβ0.symm⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hα1 : α = 1 := by linarith [hα.2]
      have hβ1 : β = 1 := by linarith [hβ.2]
      have hmod : (i.val + 1) % V.length = (j.val + 1) % V.length := by exact_mod_cast hp_eq
      exact Or.inl ⟨Fin.ext (hMod_succ_inj i.isLt j.isLt hmod), hα1.trans hβ1.symm⟩

  have hSimpIff : ∀ V : List R3, IsSimplePoly V ↔ segSimple V := by
    intro V
    constructor
    · intro hSimp
      refine ⟨hSimp.1, ?_, ?_, ?_⟩
      · intro k hk heq
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hpt : (1 - (0 : ℝ)) • V.getD k 0 + (0 : ℝ) • V.getD ((k + 1) % V.length) 0 =
            (1 - (1 / 2 : ℝ)) • V.getD k 0 + (1 / 2 : ℝ) • V.getD ((k + 1) % V.length) 0 := by
          rw [← heq]; simp only [sub_smul, one_smul]; abel
        rcases simple_seg_eq_cases hSimp ⟨k, hk⟩ ⟨k, hk⟩ h0 hhalf hpt with
          ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> linarith
      · intro k hk x ⟨hx1, hx2⟩
        let i : Fin V.length := ⟨k, hk⟩
        let j : Fin V.length := ⟨(k + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩
        dsimp only [edgeSeg] at hx1 hx2
        rw [segment_eq_image ℝ] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        rcases simple_seg_eq_cases hSimp i j hα hβ heq.symm with
          ⟨hij, _⟩ | ⟨_, hα1, _⟩ | ⟨hji, _, _⟩
        · exfalso
          exact mod_succ_ne_self hSimp.1 i (congrArg Fin.val hij).symm
        · subst hα1; simp
        · exfalso
          have hj_succ : (j.val + 1) % V.length = (k + 2) % V.length := Nat.mod_add_mod _ _ _
          dsimp only [i] at hji
          rw [hj_succ] at hji
          exact mod_add_two_ne_self hSimp.1 i hji.symm
      · intro k₁ hk₁ k₂ hk₂ h12 h1s h2s
        rw [Set.disjoint_left]
        intro x hx1 hx2
        dsimp only [edgeSeg] at hx1 hx2
        rw [segment_eq_image ℝ] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        rcases simple_seg_eq_cases hSimp ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hα hβ heq.symm with
          ⟨heq_ij, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
        · exact h12 (congrArg Fin.val heq_ij)
        · exact h1s h1
        · exact h2s h2.symm
    · rintro ⟨h3, hNe, hAdj, hNonAdj⟩
      refine ⟨h3, ?_⟩
      intro s hs t ht hp
      obtain ⟨i, α, hα, rfl⟩ := ico_nat_decomp (by omega) s hs
      obtain ⟨j, β, hβ, rfl⟩ := ico_nat_decomp (by omega) t ht
      rw [(plCurve_edge_eval V i α hα).2, (plCurve_edge_eval V j β hβ).2] at hp
      by_cases hij : i = j
      · subst hij
        set u := V.getD i.val 0
        set v := V.getD ((i.val + 1) % V.length) 0
        have hv_sub_u : v - u ≠ 0 := sub_ne_zero.mpr (hNe i.val i.isLt).symm
        have hsmul : (α - β) • (v - u) = 0 := by
          calc (α - β) • (v - u)
              = ((1 - α) • u + α • v) - ((1 - β) • u + β • v) := by
                  simp only [sub_smul, smul_sub, one_smul]; abel
            _ = 0 := sub_eq_zero.mpr hp
        rcases smul_eq_zero.mp hsmul with hαβ | hvu
        · rw [sub_eq_zero.mp hαβ]
        · exact False.elim (hv_sub_u hvu)
      · by_cases hij1 : (i.val + 1) % V.length = j.val
        · exfalso
          have hx_i : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
              edgeSeg V i.val := by
            dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
            exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
          have hx_j : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
              edgeSeg V ((i.val + 1) % V.length) := by
            rw [hp, hij1]; dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
            exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
          have hx_eq : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
              V.getD ((i.val + 1) % V.length) 0 :=
            hAdj i.val i.isLt ⟨hx_i, hx_j⟩
          set u := V.getD i.val 0
          set v := V.getD ((i.val + 1) % V.length) 0
          have hsmul : (1 - α) • (u - v) = 0 := by
            calc (1 - α) • (u - v)
                = ((1 - α) • u + α • v) - v := by
                    simp only [sub_smul, smul_sub, one_smul]; abel
              _ = 0 := sub_eq_zero.mpr hx_eq
          rcases smul_eq_zero.mp hsmul with h1α | huv0
          · linarith [hα.2]
          · exact hNe i.val i.isLt (sub_eq_zero.mp huv0)
        · by_cases hji1 : (j.val + 1) % V.length = i.val
          · exfalso
            have hx_j : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 ∈
                edgeSeg V j.val := by
              dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
              exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
            have hx_i : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 ∈
                edgeSeg V ((j.val + 1) % V.length) := by
              rw [← hp, hji1]; dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
              exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
            have hx_eq : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 =
                V.getD ((j.val + 1) % V.length) 0 :=
              hAdj j.val j.isLt ⟨hx_j, hx_i⟩
            set u := V.getD j.val 0
            set v := V.getD ((j.val + 1) % V.length) 0
            have hsmul : (1 - β) • (u - v) = 0 := by
              calc (1 - β) • (u - v)
                  = ((1 - β) • u + β • v) - v := by
                      simp only [sub_smul, smul_sub, one_smul]; abel
                _ = 0 := sub_eq_zero.mpr hx_eq
            rcases smul_eq_zero.mp hsmul with h1β | huv0
            · linarith [hβ.2]
            · exact hNe j.val j.isLt (sub_eq_zero.mp huv0)
          · exfalso
            have hx_i : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
                edgeSeg V i.val := by
              dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
              exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
            have hx_j : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
                edgeSeg V j.val := by
              rw [hp]; dsimp only [edgeSeg]; rw [segment_eq_image ℝ]
              exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
            exact Set.disjoint_left.mp
              (hNonAdj i.val i.isLt j.val j.isLt
                (fun h => hij (Fin.ext h)) hij1 hji1)
              hx_i hx_j

  
  
  
  let rotIdx : List R3 → List R3 → ℕ → ℕ :=
    fun X Y k => (k + Y.length) % (X.length + Y.length)

  have hRot_lt : ∀ (X Y : List R3) (k : ℕ),
      0 < X.length + Y.length → rotIdx X Y k < Y.length + X.length := by
    intro X Y k hpos
    dsimp only [rotIdx]
    have hlt := Nat.mod_lt (k + Y.length) hpos
    omega

  have hGetD_rot : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length →
      (Y ++ X).getD (rotIdx X Y k) 0 = (X ++ Y).getD k 0 := by
    intro X Y k hk
    by_cases hkX : k < X.length
    · have hrot : rotIdx X Y k = k + Y.length := by
        dsimp only [rotIdx]; exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, hGetD_append_left X Y k hkX,
        hGetD_append_right Y X (k + Y.length) (by omega) (by omega)]
      have hsub : k + Y.length - Y.length = k := by omega
      rw [hsub]
    · have hrot : rotIdx X Y k = k - X.length := by
        dsimp only [rotIdx]
        have heq : k + Y.length = (k - X.length) + (X.length + Y.length) := by omega
        rw [heq, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, hGetD_append_right X Y k (by omega) hk,
        hGetD_append_left Y X (k - X.length) (by omega)]

  have hRot_succ : ∀ (X Y : List R3) (k : ℕ),
      (rotIdx X Y k + 1) % (Y.length + X.length) =
        rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
    intro X Y k
    dsimp only [rotIdx]
    have hcomm : Y.length + X.length = X.length + Y.length := Nat.add_comm _ _
    rw [hcomm, Nat.mod_add_mod, Nat.mod_add_mod]
    have hadd : k + Y.length + 1 = k + 1 + Y.length := by omega
    rw [hadd]

  have hEdgeSeg_rot : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length →
      edgeSeg (Y ++ X) (rotIdx X Y k) = edgeSeg (X ++ Y) k := by
    intro X Y k hk
    have hpos : 0 < X.length + Y.length := by omega
    have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length := Nat.mod_lt _ hpos
    dsimp only [edgeSeg]
    simp only [List.length_append]
    rw [hRot_succ X Y k, hGetD_rot X Y k hk, hGetD_rot X Y _ hk_succ]

  have hRot_inv : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length → rotIdx Y X (rotIdx X Y k) = k := by
    intro X Y k hk
    dsimp only [rotIdx]
    have hcomm : Y.length + X.length = X.length + Y.length := Nat.add_comm _ _
    rw [hcomm, Nat.mod_add_mod]
    have heq : k + Y.length + X.length = k + (X.length + Y.length) := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hk

  have hEdgeUnion_append_sub : ∀ (X Y : List R3),
      edgeUnion (X ++ Y) ⊆ edgeUnion (Y ++ X) := by
    intro X Y
    dsimp only [edgeUnion]
    refine Set.iUnion_subset (fun i => ?_)
    have hi : i.val < X.length + Y.length := by simpa [List.length_append] using i.isLt
    have hpos : 0 < X.length + Y.length := by omega
    have hj_lt : rotIdx X Y i.val < (Y ++ X).length := by
      simpa [List.length_append] using hRot_lt X Y i.val hpos
    rw [← hEdgeSeg_rot X Y i.val hi]
    exact Set.subset_iUnion (fun j : Fin (Y ++ X).length => edgeSeg (Y ++ X) j.val)
      ⟨rotIdx X Y i.val, hj_lt⟩

  have hPolyImage_append_comm : ∀ (X Y : List R3),
      3 ≤ (X ++ Y).length → plPolyImage (X ++ Y) = plPolyImage (Y ++ X) := by
    intro X Y h3
    have h3' : 3 ≤ (Y ++ X).length := by simp only [List.length_append] at h3 ⊢; omega
    rw [hImgEq (X ++ Y) h3, hImgEq (Y ++ X) h3']
    exact Set.Subset.antisymm (hEdgeUnion_append_sub X Y) (hEdgeUnion_append_sub Y X)

  have hSimp_append_comm : ∀ (X Y : List R3),
      IsSimplePoly (X ++ Y) → IsSimplePoly (Y ++ X) := by
    intro X Y hSimp
    rw [hSimpIff] at hSimp ⊢
    rcases hSimp with ⟨h3, hNe, hAdj, hDisj⟩
    have hlen_eq : (Y ++ X).length = X.length + Y.length := by
      simp only [List.length_append]; omega
    have hlen_XY : (X ++ Y).length = X.length + Y.length := List.length_append
    have hpos : 0 < Y.length + X.length := by simp only [List.length_append] at h3; omega
    refine ⟨by simp only [List.length_append] at h3 ⊢; omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hlen_eq] at hi ⊢
      let k := rotIdx Y X i
      have hk : k < X.length + Y.length := hRot_lt Y X i hpos
      have hik : rotIdx X Y k = i := hRot_inv Y X i (by omega)
      have hsucc : (i + 1) % (X.length + Y.length) =
          rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
        have h := hRot_succ X Y k
        have hc : Y.length + X.length = X.length + Y.length := by omega
        rwa [hc, hik] at h
      have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length :=
        Nat.mod_lt _ (by omega)
      rw [← hik, hGetD_rot X Y k hk, hik, hsucc, hGetD_rot X Y _ hk_succ]
      simpa [hlen_XY] using hNe k (by omega)
    · intro i hi
      let k := rotIdx Y X i
      have hk : k < X.length + Y.length := hRot_lt Y X i hpos
      have hik : rotIdx X Y k = i := hRot_inv Y X i (by simpa [List.length_append] using hi)
      have hsucc : (i + 1) % (Y ++ X).length =
          rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
        simpa [List.length_append, hik] using hRot_succ X Y k
      have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length :=
        Nat.mod_lt _ (by omega)
      rw [← hik, hEdgeSeg_rot X Y k hk, hik, hsucc,
        hEdgeSeg_rot X Y _ hk_succ, hGetD_rot X Y _ hk_succ]
      simpa [hlen_XY] using hAdj k (by omega)
    · intro i₁ hi₁ i₂ hi₂ h12 h1s h2s
      let k₁ := rotIdx Y X i₁
      let k₂ := rotIdx Y X i₂
      have hk₁ : k₁ < X.length + Y.length := hRot_lt Y X i₁ hpos
      have hk₂ : k₂ < X.length + Y.length := hRot_lt Y X i₂ hpos
      have hik₁ : rotIdx X Y k₁ = i₁ := hRot_inv Y X i₁ (by simpa [List.length_append] using hi₁)
      have hik₂ : rotIdx X Y k₂ = i₂ := hRot_inv Y X i₂ (by simpa [List.length_append] using hi₂)
      have hk12 : k₁ ≠ k₂ := fun heq => h12 (by rw [← hik₁, ← hik₂, heq])
      have hk1s : (k₁ + 1) % (X ++ Y).length ≠ k₂ := by
        intro heq; apply h1s
        have hs := hRot_succ X Y k₁
        simp only [List.length_append] at heq ⊢
        rw [hik₁] at hs; rw [hs, heq, hik₂]
      have hk2s : (k₂ + 1) % (X ++ Y).length ≠ k₁ := by
        intro heq; apply h2s
        have hs := hRot_succ X Y k₂
        simp only [List.length_append] at heq ⊢
        rw [hik₂] at hs; rw [hs, heq, hik₁]
      rw [← hik₁, ← hik₂, hEdgeSeg_rot X Y k₁ hk₁, hEdgeSeg_rot X Y k₂ hk₂]
      exact hDisj k₁ (by simpa [hlen_XY] using hk₁) k₂ (by simpa [hlen_XY] using hk₂)
        hk12 hk1s hk2s

  have hEmb_set_append_comm : ∀ (polys : List (List R3)) (idx : ℕ) (X Y : List R3),
      idx < polys.length →
      IsEmbeddedPolygonalLink (polys.set idx (X ++ Y)) →
      IsEmbeddedPolygonalLink (polys.set idx (Y ++ X)) := by
    intro polys idx X Y hidx hEmbXY
    rcases hEmbXY with ⟨h1, hAllSimp, hPairDisj⟩
    have hidx_XY : idx < (polys.set idx (X ++ Y)).length := by simpa using hidx
    have hSimp_XY : IsSimplePoly (X ++ Y) := by
      have hmem : (polys.set idx (X ++ Y))[idx]'hidx_XY ∈ polys.set idx (X ++ Y) :=
        List.getElem_mem hidx_XY
      rw [List.getElem_set_self hidx_XY] at hmem
      exact hAllSimp (X ++ Y) hmem
    have hImg_comm : plPolyImage (Y ++ X) = plPolyImage (X ++ Y) :=
      (hPolyImage_append_comm X Y hSimp_XY.1).symm
    refine ⟨by simpa using h1, ?_, ?_⟩
    · intro Q hQ
      rw [List.mem_iff_getElem] at hQ
      rcases hQ with ⟨k, hk, rfl⟩
      by_cases hk_idx : k = idx
      · subst hk_idx
        rw [List.getElem_set_self hk]
        exact hSimp_append_comm X Y hSimp_XY
      · have hk_xy : k < (polys.set idx (X ++ Y)).length := by simpa using hk
        rw [List.getElem_set_of_ne (Ne.symm hk_idx) (Y ++ X) hk]
        have hmem : (polys.set idx (X ++ Y))[k]'hk_xy ∈ polys.set idx (X ++ Y) :=
          List.getElem_mem hk_xy
        rw [List.getElem_set_of_ne (Ne.symm hk_idx) (X ++ Y) hk_xy] at hmem
        exact hAllSimp _ hmem
    · intro i j hij
      have hi_xy : i.val < (polys.set idx (X ++ Y)).length := by simpa using i.isLt
      have hj_xy : j.val < (polys.set idx (X ++ Y)).length := by simpa using j.isLt
      have hij_xy : (⟨i.val, hi_xy⟩ : Fin (polys.set idx (X ++ Y)).length) ≠ ⟨j.val, hj_xy⟩ :=
        fun h => hij (Fin.ext (congrArg (fun x => x.val) h))
      have hD := hPairDisj ⟨i.val, hi_xy⟩ ⟨j.val, hj_xy⟩ hij_xy
      have hEqIdx : ∀ (r : ℕ) (hr1 : r < (polys.set idx (Y ++ X)).length)
          (hr2 : r < (polys.set idx (X ++ Y)).length),
          plPolyImage ((polys.set idx (Y ++ X))[r]'hr1) =
            plPolyImage ((polys.set idx (X ++ Y))[r]'hr2) := by
        intro r hr1 hr2
        by_cases hr_idx : r = idx
        · subst hr_idx
          rw [List.getElem_set_self hr1, List.getElem_set_self hr2, hImg_comm]
        · rw [List.getElem_set_of_ne (Ne.symm hr_idx) (Y ++ X) hr1,
            List.getElem_set_of_ne (Ne.symm hr_idx) (X ++ Y) hr2]
      rw [hEqIdx i.val i.isLt hi_xy, hEqIdx j.val j.isLt hj_xy]
      exact hD

  have hSetSelf_eq : ∀ (polys : List (List R3)) (idx : ℕ) (hidx : idx < polys.length) (P : List R3),
      polys[idx]'hidx = P → polys.set idx P = polys := by
    intro polys idx hidx P hP
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    by_cases hk : k = idx
    · subst hk; rw [List.getElem_set_self hk₁, hP]
    · exact List.getElem_set_of_ne (Ne.symm hk) P hk₁

  
  
  
  have elem_len : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → A.length = B.length := by
    intro A B h
    rcases h with ⟨_, _, hlen, _⟩
    exact hlen

  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  have iso_trans : ∀ {A B C : List (List R3)},
      PLLinkIsotopic A B → PLLinkIsotopic B C → PLLinkIsotopic A C :=
    fun hAB hBC => Relation.ReflTransGen.trans hAB hBC

  have iso_len : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → A.length = B.length := by
    intro A B h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (elem_len hbc)

  have iso_emb : ∀ {A B : List (List R3)},
      IsEmbeddedPolygonalLink A → PLLinkIsotopic A B → IsEmbeddedPolygonalLink B := by
    intro A B hEmbA hIso
    cases hIso with
    | refl => exact hEmbA
    | tail _ hbc => exact hbc.2.1

  have cyclic_append_comm : ∀ (X Y : List R3),
      Relation.ReflTransGen CyclicShiftStep (X ++ Y) (Y ++ X) := by
    intro X
    induction X with
    | nil =>
        intro Y
        simp only [List.nil_append, List.append_nil]
        exact Relation.ReflTransGen.refl
    | cons v xs ih =>
        intro Y
        have h1 : CyclicShiftStep ((v :: xs) ++ Y) (xs ++ (Y ++ [v])) :=
          ⟨v, xs ++ Y, List.cons_append, (List.append_assoc xs Y [v]).symm⟩
        have h2 : Relation.ReflTransGen CyclicShiftStep (xs ++ (Y ++ [v])) (Y ++ (v :: xs)) := by
          have h := ih (Y ++ [v])
          rwa [List.append_assoc Y [v] xs, List.singleton_append] at h
        exact Relation.ReflTransGen.head h1 h2

  
  
  
  have comp_shift_step : ∀ (polys : List (List R3)) (idx : ℕ) (hidx : idx < polys.length)
      (Q : List R3),
      IsEmbeddedPolygonalLink polys →
      CyclicShiftStep (polys[idx]'hidx) Q →
      IsEmbeddedPolygonalLink (polys.set idx Q) ∧
        ElementaryLinkStep polys (polys.set idx Q) := by
    intro polys idx hidx Q hEmb hStep
    rcases hStep with ⟨v, vs, hP, rfl⟩
    have hSet0 : polys.set idx ([v] ++ vs) = polys :=
      hSetSelf_eq polys idx hidx ([v] ++ vs) (by simpa using hP)
    have hEmb' : IsEmbeddedPolygonalLink (polys.set idx (vs ++ [v])) := by
      apply hEmb_set_append_comm polys idx [v] vs hidx
      rwa [hSet0]
    refine ⟨hEmb', hEmb, hEmb', List.length_set.symm, ⟨idx, hidx⟩, ?_, ?_⟩
    · intro j hj
      have hj_ne : j.val ≠ idx := fun h => hj (Fin.ext h)
      exact (List.getElem_set_of_ne (Ne.symm hj_ne) (vs ++ [v]) _).symm
    · exact Or.inl ⟨v, vs, hP, List.getElem_set_self _⟩

  have comp_cyclic_iso : ∀ {P Q : List R3},
      Relation.ReflTransGen CyclicShiftStep P Q →
      ∀ (polys : List (List R3)) (idx : ℕ) (hidx : idx < polys.length),
        IsEmbeddedPolygonalLink polys →
        polys[idx]'hidx = P →
        IsEmbeddedPolygonalLink (polys.set idx Q) ∧
          PLLinkIsotopic polys (polys.set idx Q) := by
    intro P Q hRot
    induction hRot with
    | refl =>
        intro polys idx hidx hEmb hP
        rw [hSetSelf_eq polys idx hidx P hP]
        exact ⟨hEmb, Relation.ReflTransGen.refl⟩
    | @tail R S _ hRS ih =>
        intro polys idx hidx hEmb hP
        obtain ⟨hEmbR, hIsoR⟩ := ih polys idx hidx hEmb hP
        let polysR := polys.set idx R
        have hidxR : idx < polysR.length := by simpa [polysR] using hidx
        have hPR : polysR[idx]'hidxR = R := List.getElem_set_self hidxR
        rw [← hPR] at hRS
        obtain ⟨hEmbS, hStepRS⟩ := comp_shift_step polysR idx hidxR S hEmbR hRS
        dsimp only [polysR] at hEmbS hStepRS
        rw [List.set_set] at hEmbS hStepRS
        exact ⟨hEmbS, Relation.ReflTransGen.tail hIsoR hStepRS⟩

  have hConj6 : ∀ (A B : List (List R3)),
      IsEmbeddedPolygonalLink A →
      B.length = A.length →
      (∀ i : Fin A.length, ∀ hiB : i.val < B.length,
        Relation.ReflTransGen CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'hiB)) →
      IsEmbeddedPolygonalLink B ∧ PLLinkIsotopic A B := by
    intro A B hEmbA hlen hRot
    let H : ℕ → List (List R3) :=
      Nat.rec A (fun r Hr => Hr.set r (B.getD r []))
    have hH_len : ∀ r : ℕ, (H r).length = A.length := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => change ((H r).set r (B.getD r [])).length = A.length; rw [List.length_set, ih]
    have hH_get : ∀ (r k : ℕ) (hkA : k < A.length) (hkH : k < (H r).length),
        (H r)[k]'hkH = if k < r then B.getD k [] else A[k]'hkA := by
      intro r
      induction r with
      | zero =>
          intro k hkA hkH
          rw [if_neg (Nat.not_lt_zero k)]
          rfl
      | succ r ih =>
          intro k hkA hkH
          change ((H r).set r (B.getD r []))[k]'hkH = _
          have hkHr : k < (H r).length := by rwa [hH_len r]
          by_cases hkr : k = r
          · subst hkr
            rw [List.getElem_set_self hkH, if_pos (Nat.lt_succ_self k)]
          · rw [List.getElem_set_of_ne (Ne.symm hkr) _ hkH, ih k hkA hkHr]
            by_cases hlt : k < r
            · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
            · have hnlt : ¬ (k < r + 1) := by omega
              rw [if_neg hlt, if_neg hnlt]
    have hH_sweep : ∀ r ≤ A.length,
        IsEmbeddedPolygonalLink (H r) ∧ PLLinkIsotopic A (H r) := by
      intro r
      induction r with
      | zero =>
          intro _
          exact ⟨hEmbA, Relation.ReflTransGen.refl⟩
      | succ r ih =>
          intro hr1
          have hrA : r < A.length := by omega
          have hrB : r < B.length := by omega
          obtain ⟨hEmb_r, hIso_r⟩ := ih (by omega)
          have hrH : r < (H r).length := by rwa [hH_len r]
          have hHr_eq : (H r)[r]'hrH = A[r]'hrA := by
            rw [hH_get r r hrA hrH, if_neg (lt_irrefl r)]
          have hB_getD : B.getD r [] = B[r]'hrB := List.getD_eq_getElem B [] hrB
          have hRot_r : Relation.ReflTransGen CyclicShiftStep (A[r]'hrA) (B.getD r []) := by
            rw [hB_getD]; exact hRot ⟨r, hrA⟩ hrB
          obtain ⟨hEmb_next, hIso_step⟩ := comp_cyclic_iso hRot_r (H r) r hrH hEmb_r hHr_eq
          exact ⟨hEmb_next, Relation.ReflTransGen.trans hIso_r hIso_step⟩
    have hH_end : H A.length = B := by
      apply List.ext_getElem (by rw [hH_len A.length, hlen])
      intro k hkH hkB
      have hkA : k < A.length := hlen ▸ hkB
      rw [hH_get A.length k hkA hkH, if_pos hkA, List.getD_eq_getElem B [] hkB]
    obtain ⟨hEmb_end, hIso_end⟩ := hH_sweep A.length le_rfl
    rw [hH_end] at hEmb_end hIso_end
    exact ⟨hEmb_end, hIso_end⟩

  
  
  
  have hTailInsertSimple : ∀ (M : List R3) (A B C : R3),
      1 ≤ M.length →
      segSimple (M ++ [A, C]) →
      A ≠ B →
      B ≠ C →
      segment ℝ A B ∩ segment ℝ B C ⊆ {B} →
      (∀ r < M.length + 2, r ≠ M.length →
        edgeSeg (M ++ [A, C]) r ∩ segment ℝ A B ⊆ {A}) →
      (∀ r < M.length + 2, r ≠ M.length →
        edgeSeg (M ++ [A, C]) r ∩ segment ℝ B C ⊆ {C}) →
      segSimple (M ++ [A, B, C]) := by
    intro M A B C hM hSeg₁ hAB_ne hBC_ne hInter_AB_BC hOld_AB hOld_BC
    let m := M.length
    let Q₁ := M ++ [A, C]
    let Q₂ := M ++ [A, B, C]
    have hQ₁_len : Q₁.length = m + 2 := by
      simp only [Q₁, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₂_len : Q₂.length = m + 3 := by
      simp only [Q₂, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₁_reassoc : Q₁ = (M ++ [A]) ++ [C] := by
      dsimp only [Q₁]; rw [List.append_assoc]; rfl
    have hQ₂_reassoc : Q₂ = (M ++ [A]) ++ [B, C] := by
      dsimp only [Q₂]; rw [List.append_assoc]; rfl
    have getD_Q₂_eq_Q₁ : ∀ k ≤ m, Q₂.getD k 0 = Q₁.getD k 0 := by
      intro k hk
      have hkMA : k < (M ++ [A]).length := by simp [m]; omega
      rw [hQ₁_reassoc, hQ₂_reassoc,
        hGetD_append_left (M ++ [A]) [C] k hkMA,
        hGetD_append_left (M ++ [A]) [B, C] k hkMA]
    have hQ₁_m : Q₁.getD m 0 = A := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] m le_rfl (by simp [m])]
      simp [m]
    have hQ₁_m1 : Q₁.getD (m + 1) 0 = C := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hQ₂_m : Q₂.getD m 0 = A := (getD_Q₂_eq_Q₁ m le_rfl).trans hQ₁_m
    have hQ₂_m1 : Q₂.getD (m + 1) 0 = B := by
      dsimp only [Q₂]
      rw [hGetD_append_right M [A, B, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hQ₂_m2 : Q₂.getD (m + 2) 0 = C := by
      dsimp only [Q₂]
      rw [hGetD_append_right M [A, B, C] (m + 2) (by omega) (by simp [m])]
      have hs : m + 2 - M.length = 2 := by dsimp [m]; omega
      rw [hs]; rfl
    have hEdge₁_m : edgeSeg Q₁ m = segment ℝ A C := by
      dsimp only [edgeSeg]
      rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m, hQ₁_m1]
    have hEdge₁_m1 : edgeSeg Q₁ (m + 1) = segment ℝ C (Q₁.getD 0 0) := by
      dsimp only [edgeSeg]
      have hm : (m + 1 + 1) % Q₁.length = 0 := by
        rw [hQ₁_len]
        have hs : m + 1 + 1 = m + 2 := by omega
        rw [hs, Nat.mod_self]
      rw [hm, hQ₁_m1]
    have hEdge₂_lt : ∀ k < m, edgeSeg Q₂ k = edgeSeg Q₁ k := by
      intro k hk
      dsimp only [edgeSeg]
      rw [hQ₂_len, hQ₁_len,
        Nat.mod_eq_of_lt (by omega : k + 1 < m + 3),
        Nat.mod_eq_of_lt (by omega : k + 1 < m + 2),
        getD_Q₂_eq_Q₁ k (by omega), getD_Q₂_eq_Q₁ (k + 1) (by omega)]
    have hEdge₂_m : edgeSeg Q₂ m = segment ℝ A B := by
      dsimp only [edgeSeg]
      rw [hQ₂_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hQ₂_m, hQ₂_m1]
    have hEdge₂_m1 : edgeSeg Q₂ (m + 1) = segment ℝ B C := by
      dsimp only [edgeSeg]
      rw [hQ₂_len, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hQ₂_m1, hQ₂_m2]
    have hEdge₂_m2 : edgeSeg Q₂ (m + 2) = edgeSeg Q₁ (m + 1) := by
      dsimp only [edgeSeg]
      have hm : (m + 2 + 1) % Q₂.length = 0 := by
        rw [hQ₂_len]
        have hs : m + 2 + 1 = m + 3 := by omega
        rw [hs, Nat.mod_self]
      rw [hm, hQ₂_m2, getD_Q₂_eq_Q₁ 0 (by omega), ← hEdge₁_m1]
    rcases hSeg₁ with ⟨_, hNe₁, hAdj₁, hDisj₁⟩
    have hAC_ne : A ≠ C := by
      have h := hNe₁ m (by rw [hQ₁_len]; omega)
      rwa [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m, hQ₁_m1] at h
    let φ : ℕ → ℕ := fun k => if k < m then k else m + 1
    have hφ_lt : ∀ k, (k < m ∨ k = m + 2) → φ k < m + 2 := by
      intro k hk; dsimp only [φ]; split_ifs <;> omega
    have hφ_ne_m : ∀ k, (k < m ∨ k = m + 2) → φ k ≠ m := by
      intro k hk; dsimp only [φ]; split_ifs <;> omega
    have hφ_edge : ∀ k, (k < m ∨ k = m + 2) → edgeSeg Q₂ k = edgeSeg Q₁ (φ k) := by
      intro k hk
      rcases hk with hlt | rfl
      · dsimp only [φ]; rw [if_pos hlt]; exact hEdge₂_lt k hlt
      · dsimp only [φ]; rw [if_neg (by omega)]; exact hEdge₂_m2
    have old_not_adj : ∀ a b, a < m + 3 → b < m + 3 →
        (a < m ∨ a = m + 2) → (b < m ∨ b = m + 2) →
        (a + 1) % (m + 3) ≠ b →
        (φ a + 1) % (m + 2) ≠ φ b := by
      intro a b _ _ ha hb hnab
      rcases ha with ha_lt | rfl
      · by_cases ha_m1 : a < m - 1
        · have hφa : φ a = a := if_pos ha_lt
          rw [hφa, Nat.mod_eq_of_lt (by omega : a + 1 < m + 2)]
          rw [Nat.mod_eq_of_lt (by omega : a + 1 < m + 3)] at hnab
          dsimp only [φ]; split_ifs <;> omega
        · have ha_eq : a = m - 1 := by omega
          subst ha_eq
          have hφa : φ (m - 1) = m - 1 := if_pos ha_lt
          have hsub1 : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hφa, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 2)]
          exact (hφ_ne_m b hb).symm
      · have hφa : φ (m + 2) = m + 1 := if_neg (by omega)
        have h1 : m + 1 + 1 = m + 2 := by omega
        have h2 : m + 2 + 1 = m + 3 := by omega
        rw [hφa, h1, Nat.mod_self]
        rw [h2, Nat.mod_self] at hnab
        dsimp only [φ]; split_ifs <;> omega
    have disj_old_AB : ∀ k, (k < m - 1 ∨ k = m + 2) → Disjoint (edgeSeg Q₂ k) (segment ℝ A B) := by
      intro k hk
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hhk : k < m ∨ k = m + 2 := by omega
      rw [hφ_edge k hhk] at hx1
      have hxA : x = A := hOld_AB (φ k) (hφ_lt k hhk) (hφ_ne_m k hhk) ⟨hx1, hx2⟩
      rw [hxA] at hx1
      have hA_m : A ∈ edgeSeg Q₁ m := by rw [hEdge₁_m]; exact left_mem_segment ℝ A C
      rcases hk with hlt | rfl
      · have hφk : φ k = k := if_pos (by omega)
        rw [hφk] at hx1
        have hd := hDisj₁ k (by rw [hQ₁_len]; omega) m (by rw [hQ₁_len]; omega)
          (by omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]; omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
        exact Set.disjoint_left.mp hd hx1 hA_m
      · have hφk : φ (m + 2) = m + 1 := if_neg (by omega)
        rw [hφk] at hx1
        have hadj := hAdj₁ m (by rw [hQ₁_len]; omega)
        rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m1] at hadj
        exact hAC_ne (hadj ⟨hA_m, hx1⟩)
    have disj_old_BC : ∀ k < m, Disjoint (edgeSeg Q₂ k) (segment ℝ B C) := by
      intro k hk
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [hEdge₂_lt k hk] at hx1
      have hxC : x = C := hOld_BC k (by omega) (by omega) ⟨hx1, hx2⟩
      rw [hxC] at hx1
      have hC_m : C ∈ edgeSeg Q₁ m := by rw [hEdge₁_m]; exact right_mem_segment ℝ A C
      by_cases hlt : k < m - 1
      · have hd := hDisj₁ k (by rw [hQ₁_len]; omega) m (by rw [hQ₁_len]; omega)
          (by omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]; omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
        exact Set.disjoint_left.mp hd hx1 hC_m
      · have hk_eq : k = m - 1 := by omega
        subst hk_eq
        have hadj := hAdj₁ (m - 1) (by rw [hQ₁_len]; omega)
        have hs : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
        rw [hQ₁_len, hs, Nat.mod_eq_of_lt (by omega : m < m + 2), hQ₁_m] at hadj
        exact hAC_ne (hadj ⟨hx1, hC_m⟩).symm
    refine ⟨by rw [hQ₂_len]; omega, ?_, ?_, ?_⟩
    · intro k hk
      rw [hQ₂_len] at hk ⊢
      by_cases hlt : k < m
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m + 3),
          getD_Q₂_eq_Q₁ k (by omega), getD_Q₂_eq_Q₁ (k + 1) (by omega)]
        have hne := hNe₁ k (by rw [hQ₁_len]; omega)
        rwa [hQ₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)] at hne
      · by_cases hm_eq : k = m
        · subst hm_eq
          rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hQ₂_m, hQ₂_m1]
          exact hAB_ne
        · by_cases hm1_eq : k = m + 1
          · subst hm1_eq
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hQ₂_m1, hQ₂_m2]
            exact hBC_ne
          · have hm2_eq : k = m + 2 := by omega
            subst hm2_eq
            have hmod : (m + 2 + 1) % (m + 3) = 0 := by
              have hs : m + 2 + 1 = m + 3 := by omega
              rw [hs, Nat.mod_self]
            change Q₂.getD (m + 2) 0 ≠ Q₂.getD ((m + 2 + 1) % (m + 3)) 0
            rw [hmod, hQ₂_m2, getD_Q₂_eq_Q₁ 0 (by omega), ← hQ₁_m1]
            have hne := hNe₁ (m + 1) (by rw [hQ₁_len]; omega)
            have hm1 : (m + 1 + 1) % Q₁.length = 0 := by
              rw [hQ₁_len]
              have hs : m + 1 + 1 = m + 2 := by omega
              rw [hs, Nat.mod_self]
            rwa [hm1] at hne
    · intro k hk
      rw [hQ₂_len] at hk ⊢
      by_cases hlt : k < m - 1
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m + 3),
          hEdge₂_lt k (by omega), hEdge₂_lt (k + 1) (by omega),
          getD_Q₂_eq_Q₁ (k + 1) (by omega)]
        have hadj := hAdj₁ k (by rw [hQ₁_len]; omega)
        rwa [hQ₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)] at hadj
      · by_cases hm_sub : k = m - 1
        · subst hm_sub
          have hs : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hs, Nat.mod_eq_of_lt (by omega : m < m + 3),
            hEdge₂_lt (m - 1) (by dsimp [m] at hM ⊢; omega), hEdge₂_m, hQ₂_m]
          exact hOld_AB (m - 1) (by dsimp [m] at hM ⊢; omega) (by dsimp [m] at hM ⊢; omega)
        · by_cases hm_eq : k = m
          · subst hm_eq
            rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hEdge₂_m, hEdge₂_m1, hQ₂_m1]
            exact hInter_AB_BC
          · by_cases hm1_eq : k = m + 1
            · subst hm1_eq
              rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hEdge₂_m1, hEdge₂_m2, hQ₂_m2]
              intro x ⟨hx1, hx2⟩
              exact hOld_BC (m + 1) (by omega) (by omega) ⟨hx2, hx1⟩
            · have hm2_eq : k = m + 2 := by omega
              subst hm2_eq
              have hmod : (m + 2 + 1) % (m + 3) = 0 := by
                have hs : m + 2 + 1 = m + 3 := by omega
                rw [hs, Nat.mod_self]
              rw [hmod, hEdge₂_m2, hEdge₂_lt 0 (by dsimp [m]; omega), getD_Q₂_eq_Q₁ 0 (by omega)]
              have hadj := hAdj₁ (m + 1) (by rw [hQ₁_len]; omega)
              have hm1 : (m + 1 + 1) % Q₁.length = 0 := by
                rw [hQ₁_len]
                have hs : m + 1 + 1 = m + 2 := by omega
                rw [hs, Nat.mod_self]
              rwa [hm1] at hadj
    · intro ku hku kv hkv hne hnuv hnvu
      rw [hQ₂_len] at hku hkv hnuv hnvu
      have hu_cases : (ku < m ∨ ku = m + 2) ∨ ku = m ∨ ku = m + 1 := by omega
      have hv_cases : (kv < m ∨ kv = m + 2) ∨ kv = m ∨ kv = m + 1 := by omega
      rcases hu_cases with hu_old | rfl | rfl <;> rcases hv_cases with hv_old | rfl | rfl
      · rw [hφ_edge ku hu_old, hφ_edge kv hv_old]
        refine hDisj₁ (φ ku) (by rw [hQ₁_len]; exact hφ_lt ku hu_old)
          (φ kv) (by rw [hQ₁_len]; exact hφ_lt kv hv_old) ?_ ?_ ?_
        · dsimp only [φ]
          rcases hu_old with h1 | rfl <;> rcases hv_old with h2 | rfl <;> split_ifs <;> omega
        · rw [hQ₁_len]; exact old_not_adj ku kv hku hkv hu_old hv_old hnuv
        · rw [hQ₁_len]; exact old_not_adj kv ku hkv hku hv_old hu_old hnvu
      · rw [hEdge₂_m]
        have hku_not_m1 : ku ≠ m - 1 := by
          intro heq; subst heq
          have hs : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hs, Nat.mod_eq_of_lt (by omega)] at hnuv
          exact hnuv rfl
        exact disj_old_AB ku (by omega)
      · rw [hEdge₂_m1]
        have hku_lt_m : ku < m := by
          rcases hu_old with hlt | rfl
          · exact hlt
          · exfalso
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3)] at hnvu
            omega
        exact disj_old_BC ku hku_lt_m
      · rw [hEdge₂_m]
        have hkv_not_m1 : kv ≠ m - 1 := by
          intro heq; subst heq
          have hs : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hs, Nat.mod_eq_of_lt (by omega)] at hnvu
          exact hnvu rfl
        exact (disj_old_AB kv (by omega)).symm
      · exact False.elim (hne rfl)
      · exfalso
        rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)] at hnuv
        exact hnuv rfl
      · rw [hEdge₂_m1]
        have hkv_lt_m : kv < m := by
          rcases hv_old with hlt | rfl
          · exact hlt
          · exfalso
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3)] at hnuv
            omega
        exact (disj_old_BC kv hkv_lt_m).symm
      · exfalso
        rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)] at hnvu
        exact hnvu rfl
      · exact False.elim (hne rfl)

  have hTailSub_edgeUnion : ∀ (M : List R3) (A B C : R3),
      1 ≤ M.length →
      edgeUnion (M ++ [A, B, C]) ⊆
        edgeUnion (M ++ [A, C]) ∪ (segment ℝ A B ∪ segment ℝ B C) := by
    intro M A B C hM
    let m := M.length
    let Q₁ := M ++ [A, C]
    let Q₂ := M ++ [A, B, C]
    have hQ₁_len : Q₁.length = m + 2 := by
      simp only [Q₁, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₂_len : Q₂.length = m + 3 := by
      simp only [Q₂, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₁_reassoc : Q₁ = (M ++ [A]) ++ [C] := by dsimp only [Q₁]; rw [List.append_assoc]; rfl
    have hQ₂_reassoc : Q₂ = (M ++ [A]) ++ [B, C] := by dsimp only [Q₂]; rw [List.append_assoc]; rfl
    have getD_Q₂_eq_Q₁ : ∀ k ≤ m, Q₂.getD k 0 = Q₁.getD k 0 := by
      intro k hk
      have hkMA : k < (M ++ [A]).length := by simp [m]; omega
      rw [hQ₁_reassoc, hQ₂_reassoc,
        hGetD_append_left (M ++ [A]) [C] k hkMA,
        hGetD_append_left (M ++ [A]) [B, C] k hkMA]
    have hQ₁_m1 : Q₁.getD (m + 1) 0 = C := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hQ₂_m : Q₂.getD m 0 = A := by
      rw [getD_Q₂_eq_Q₁ m le_rfl]
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] m le_rfl (by simp [m])]
      simp [m]
    have hQ₂_m1 : Q₂.getD (m + 1) 0 = B := by
      dsimp only [Q₂]
      rw [hGetD_append_right M [A, B, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hQ₂_m2 : Q₂.getD (m + 2) 0 = C := by
      dsimp only [Q₂]
      rw [hGetD_append_right M [A, B, C] (m + 2) (by omega) (by simp [m])]
      have hs : m + 2 - M.length = 2 := by dsimp [m]; omega
      rw [hs]; rfl
    dsimp only [edgeUnion]
    refine Set.iUnion_subset (fun ⟨ku, hku⟩ => ?_)
    dsimp only
    rw [hQ₂_len] at hku
    by_cases hlt : ku < m
    · have heq : edgeSeg Q₂ ku = edgeSeg Q₁ ku := by
        dsimp only [edgeSeg]
        rw [hQ₂_len, hQ₁_len, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 3),
          Nat.mod_eq_of_lt (by omega : ku + 1 < m + 2),
          getD_Q₂_eq_Q₁ ku (by omega), getD_Q₂_eq_Q₁ (ku + 1) (by omega)]
      rw [heq]
      exact fun x hx => Or.inl (Set.mem_iUnion.mpr ⟨⟨ku, by rw [hQ₁_len]; omega⟩, hx⟩)
    · by_cases hm_eq : ku = m
      · subst hm_eq
        have heq : edgeSeg Q₂ m = segment ℝ A B := by
          dsimp only [edgeSeg]
          rw [hQ₂_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hQ₂_m, hQ₂_m1]
        rw [heq]; exact fun x hx => Or.inr (Or.inl hx)
      · by_cases hm1_eq : ku = m + 1
        · subst hm1_eq
          have heq : edgeSeg Q₂ (m + 1) = segment ℝ B C := by
            dsimp only [edgeSeg]
            rw [hQ₂_len, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hQ₂_m1, hQ₂_m2]
          rw [heq]; exact fun x hx => Or.inr (Or.inr hx)
        · have hm2_eq : ku = m + 2 := by omega
          subst hm2_eq
          have heq : edgeSeg Q₂ (m + 2) = edgeSeg Q₁ (m + 1) := by
            dsimp only [edgeSeg]
            have hm2 : (m + 2 + 1) % Q₂.length = 0 := by
              rw [hQ₂_len]
              have hs : m + 2 + 1 = m + 3 := by omega
              rw [hs, Nat.mod_self]
            have hm1 : (m + 1 + 1) % Q₁.length = 0 := by
              rw [hQ₁_len]
              have hs : m + 1 + 1 = m + 2 := by omega
              rw [hs, Nat.mod_self]
            rw [hm2, hm1, hQ₂_m2, hQ₁_m1, getD_Q₂_eq_Q₁ 0 (by omega)]
          rw [heq]
          exact fun x hx => Or.inl (Set.mem_iUnion.mpr ⟨⟨m + 1, by rw [hQ₁_len]; omega⟩, hx⟩)

  have hEmb_replace_comp : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (Q₁ Q₂ : List R3) (S : Set R3),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = Q₁ →
      IsSimplePoly Q₂ →
      plPolyImage Q₂ ⊆ plPolyImage Q₁ ∪ S →
      (∀ j : Fin polys.length, j ≠ i → Disjoint (plPolyImage (polys[j.val]'j.isLt)) S) →
      IsEmbeddedPolygonalLink (polys.set i.val Q₂) := by
    intro polys i Q₁ Q₂ S hEmb hPi hSimp₂ hSub₂ hDisjS
    have hDisj_Q₂ : ∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage Q₂) (plPolyImage (polys[j.val]'j.isLt)) := by
      intro j hj
      have hd1 : Disjoint (plPolyImage Q₁) (plPolyImage (polys[j.val]'j.isLt)) := by
        have h := hEmb.2.2 i j hj.symm
        rwa [hPi] at h
      have hd2 : Disjoint S (plPolyImage (polys[j.val]'j.isLt)) := (hDisjS j hj).symm
      exact Disjoint.mono_left hSub₂ (Disjoint.union_left hd1 hd2)
    refine ⟨by rw [List.length_set]; exact hEmb.1, ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨c, hc, rfl⟩
      have hc_len : c < polys.length := by rwa [List.length_set] at hc
      by_cases hci : c = i.val
      · subst hci; rw [List.getElem_set_self hc]; exact hSimp₂
      · rw [List.getElem_set_of_ne (Ne.symm hci) Q₂ hc]
        exact hEmb.2.1 _ (List.getElem_mem hc_len)
    · rintro ⟨av, hav⟩ ⟨bv, hbv⟩ hab
      dsimp only
      have ha_lt : av < polys.length := by simpa [List.length_set] using hav
      have hb_lt : bv < polys.length := by simpa [List.length_set] using hbv
      let a' : Fin polys.length := ⟨av, ha_lt⟩
      let b' : Fin polys.length := ⟨bv, hb_lt⟩
      have hab' : a' ≠ b' :=
        fun h => hab (Fin.ext (congrArg (fun z : Fin polys.length => z.val) h))
      by_cases hai : av = i.val <;> by_cases hbi : bv = i.val
      · exact False.elim (hab (Fin.ext (hai.trans hbi.symm)))
      · subst hai
        rw [List.getElem_set_self hav, List.getElem_set_of_ne (Ne.symm hbi) Q₂ hbv]
        exact hDisj_Q₂ b' (fun h => hbi (congrArg (fun z : Fin polys.length => z.val) h))
      · subst hbi
        rw [List.getElem_set_of_ne (Ne.symm hai) Q₂ hav, List.getElem_set_self hbv]
        exact (hDisj_Q₂ a' (fun h => hai (congrArg (fun z : Fin polys.length => z.val) h))).symm
      · rw [List.getElem_set_of_ne (Ne.symm hai) Q₂ hav,
          List.getElem_set_of_ne (Ne.symm hbi) Q₂ hbv]
        exact hEmb.2.2 a' b' hab'

  
  
  
  have hConj7 : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ L₂ : List R3) (A C : R3) (α : ℝ),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ →
      α ∈ Set.Ioo (0 : ℝ) 1 →
      let B := (1 - α) • A + α • C
      IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) ∧
        PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) := by
    intro polys i L₁ L₂ A C α hEmb hPi hα B
    let P₁ := L₁ ++ [A, C] ++ L₂
    let P₂ := L₁ ++ [A, B, C] ++ L₂
    let M := L₂ ++ L₁
    let m := M.length
    let Q₁ := M ++ [A, C]
    let Q₂ := M ++ [A, B, C]
    have hP₁_mem : P₁ ∈ polys := by dsimp only [P₁]; rw [← hPi]; exact List.getElem_mem i.isLt
    have hSimp_P₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ hP₁_mem
    have h3_P₁ : 3 ≤ P₁.length := hSimp_P₁.1
    have hM : 1 ≤ m := by
      simp only [P₁, List.length_append, List.length_cons, List.length_nil] at h3_P₁
      simp only [m, M, List.length_append]; omega
    have hEmb_rot : IsEmbeddedPolygonalLink (polys.set i.val Q₁) := by
      have h1 : IsEmbeddedPolygonalLink (polys.set i.val ((L₁ ++ [A, C]) ++ L₂)) := by
        change IsEmbeddedPolygonalLink (polys.set i.val P₁)
        rwa [hSetSelf_eq polys i.val i.isLt P₁ hPi]
      have h2 := hEmb_set_append_comm polys i.val (L₁ ++ [A, C]) L₂ i.isLt h1
      have hassoc : L₂ ++ (L₁ ++ [A, C]) = Q₁ := (List.append_assoc L₂ L₁ [A, C]).symm
      rwa [hassoc] at h2
    have hSimp_Q₁ : IsSimplePoly Q₁ := by
      have hi_rot : i.val < (polys.set i.val Q₁).length := by simpa using i.isLt
      have hmem : (polys.set i.val Q₁)[i.val]'hi_rot ∈ polys.set i.val Q₁ := List.getElem_mem hi_rot
      rw [List.getElem_set_self hi_rot] at hmem
      exact hEmb_rot.2.1 Q₁ hmem
    have hSeg₁ : segSimple Q₁ := (hSimpIff Q₁).mp hSimp_Q₁
    have hQ₁_len : Q₁.length = m + 2 := by
      simp only [Q₁, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₁_m : Q₁.getD m 0 = A := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] m le_rfl (by simp [m])]; simp [m]
    have hQ₁_m1 : Q₁.getD (m + 1) 0 = C := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hEdge₁_m : edgeSeg Q₁ m = segment ℝ A C := by
      dsimp only [edgeSeg]
      rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m, hQ₁_m1]
    have hAC_ne : A ≠ C := by
      have h := hSeg₁.2.1 m (by rw [hQ₁_len]; omega)
      rwa [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m, hQ₁_m1] at h
    have hCA_ne : C - A ≠ 0 := sub_ne_zero.mpr hAC_ne.symm
    have hB_mem : B ∈ segment ℝ A C := by
      rw [segment_eq_image ℝ]
      exact ⟨α, ⟨hα.1.le, hα.2.le⟩, rfl⟩
    have hHull_eq : convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_segment A C)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hxA | hxB | hxC
        · rw [hxA]; exact left_mem_segment ℝ A C
        · rw [hxB]; exact hB_mem
        · rw [hxC]; exact right_mem_segment ℝ A C
      · exact segment_subset_convexHull (by simp) (by simp)
    have hAB_sub : segment ℝ A B ⊆ segment ℝ A C := by
      rw [← hHull_eq]; exact segment_subset_convexHull (by simp) (by simp)
    have hBC_sub : segment ℝ B C ⊆ segment ℝ A C := by
      rw [← hHull_eq]; exact segment_subset_convexHull (by simp) (by simp)
    have hBA_eq : B - A = α • (C - A) := by
      dsimp only [B]; simp only [sub_smul, smul_sub, one_smul]; abel
    have hCB_eq : C - B = (1 - α) • (C - A) := by
      dsimp only [B]; simp only [sub_smul, smul_sub, one_smul]; abel
    have hAB_ne : A ≠ B := by
      intro heq
      have h0 : B - A = 0 := sub_eq_zero.mpr heq.symm
      rw [hBA_eq] at h0
      rcases smul_eq_zero.mp h0 with hα0 | hca0
      · linarith [hα.1]
      · exact hCA_ne hca0
    have hBC_ne : B ≠ C := by
      intro heq
      have h0 : C - B = 0 := sub_eq_zero.mpr heq.symm
      rw [hCB_eq] at h0
      rcases smul_eq_zero.mp h0 with h1α | hca0
      · linarith [hα.2]
      · exact hCA_ne hca0
    have hInter_AB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro x ⟨hxAB, hxBC⟩
      rw [segment_eq_image ℝ] at hxAB hxBC
      rcases hxAB with ⟨s, hs, rfl⟩
      rcases hxBC with ⟨t, ht, heq⟩
      have hdiff : ((s * α) - ((1 - t) * α + t)) • (C - A) = 0 := by
        calc ((s * α) - ((1 - t) * α + t)) • (C - A)
            = ((1 - s) • A + s • B) - ((1 - t) • B + t • C) := by
                dsimp only [B]
                simp only [sub_smul, add_smul, smul_add, smul_sub, mul_smul, one_smul]
                abel
          _ = 0 := sub_eq_zero.mpr heq.symm
      have hsc : s * α - ((1 - t) * α + t) = 0 :=
        (smul_eq_zero.mp hdiff).resolve_right hCA_ne
      have ht0 : t = 0 := by nlinarith [hs.1, hs.2, ht.1, ht.2, hα.1, hα.2]
      rw [← heq, ht0]; simp
    have hC_not_AB : C ∉ segment ℝ A B := by
      rw [segment_eq_image ℝ]
      rintro ⟨s, hs, heq⟩
      have hdiff : (1 - s * α) • (C - A) = 0 := by
        calc (1 - s * α) • (C - A)
            = C - ((1 - s) • A + s • B) := by
                dsimp only [B]
                simp only [sub_smul, smul_add, smul_sub, mul_smul, one_smul]
                abel
          _ = 0 := sub_eq_zero.mpr heq.symm
      have hsc : 1 - s * α = 0 := (smul_eq_zero.mp hdiff).resolve_right hCA_ne
      nlinarith [hs.1, hs.2, hα.1, hα.2]
    have hA_not_BC : A ∉ segment ℝ B C := by
      rw [segment_eq_image ℝ]
      rintro ⟨t, ht, heq⟩
      have hdiff : ((1 - t) * α + t) • (C - A) = 0 := by
        calc ((1 - t) * α + t) • (C - A)
            = ((1 - t) • B + t • C) - A := by
                dsimp only [B]
                simp only [sub_smul, add_smul, smul_add, smul_sub, mul_smul, one_smul]
                abel
          _ = 0 := sub_eq_zero.mpr heq
      have hsc : (1 - t) * α + t = 0 := (smul_eq_zero.mp hdiff).resolve_right hCA_ne
      nlinarith [ht.1, ht.2, hα.1, hα.2]
    have hOld_AB : ∀ r < m + 2, r ≠ m → edgeSeg Q₁ r ∩ segment ℝ A B ⊆ {A} := by
      intro r hr hrm x ⟨hxr, hxAB⟩
      have hxm : x ∈ edgeSeg Q₁ m := by rw [hEdge₁_m]; exact hAB_sub hxAB
      by_cases hlt : r < m - 1
      · exfalso
        have hd := hSeg₁.2.2.2 r (by rw [hQ₁_len]; exact hr) m (by rw [hQ₁_len]; omega)
          hrm
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : r + 1 < m + 2)]; omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
        exact Set.disjoint_left.mp hd hxr hxm
      · by_cases heq1 : r = m - 1
        · subst heq1
          have hadj := hSeg₁.2.2.1 (m - 1) (by rw [hQ₁_len]; omega)
          have hs : m - 1 + 1 = m := by omega
          rw [hQ₁_len, hs, Nat.mod_eq_of_lt (by omega : m < m + 2), hQ₁_m] at hadj
          exact hadj ⟨hxr, hxm⟩
        · exfalso
          have hr_m1 : r = m + 1 := by omega
          subst hr_m1
          have hadj := hSeg₁.2.2.1 m (by rw [hQ₁_len]; omega)
          rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m1] at hadj
          have hxC : x = C := hadj ⟨hxm, hxr⟩
          exact hC_not_AB (hxC ▸ hxAB)
    have hOld_BC : ∀ r < m + 2, r ≠ m → edgeSeg Q₁ r ∩ segment ℝ B C ⊆ {C} := by
      intro r hr hrm x ⟨hxr, hxBC⟩
      have hxm : x ∈ edgeSeg Q₁ m := by rw [hEdge₁_m]; exact hBC_sub hxBC
      by_cases hlt : r < m - 1
      · exfalso
        have hd := hSeg₁.2.2.2 r (by rw [hQ₁_len]; exact hr) m (by rw [hQ₁_len]; omega)
          hrm
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : r + 1 < m + 2)]; omega)
          (by rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]; omega)
        exact Set.disjoint_left.mp hd hxr hxm
      · by_cases heq1 : r = m - 1
        · exfalso
          subst heq1
          have hadj := hSeg₁.2.2.1 (m - 1) (by rw [hQ₁_len]; omega)
          have hs : m - 1 + 1 = m := by omega
          rw [hQ₁_len, hs, Nat.mod_eq_of_lt (by omega : m < m + 2), hQ₁_m] at hadj
          have hxA : x = A := hadj ⟨hxr, hxm⟩
          exact hA_not_BC (hxA ▸ hxBC)
        · have hr_m1 : r = m + 1 := by omega
          subst hr_m1
          have hadj := hSeg₁.2.2.1 m (by rw [hQ₁_len]; omega)
          rw [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m1] at hadj
          exact hadj ⟨hxm, hxr⟩
    have hSimp_Q₂ : IsSimplePoly Q₂ :=
      (hSimpIff Q₂).mpr (hTailInsertSimple M A B C hM hSeg₁ hAB_ne hBC_ne hInter_AB_BC hOld_AB hOld_BC)
    have hSub_Q₂ : plPolyImage Q₂ ⊆ plPolyImage Q₁ ∪ (∅ : Set R3) := by
      rw [Set.union_empty, hImgEq Q₂ hSimp_Q₂.1, hImgEq Q₁ hSimp_Q₁.1]
      refine Set.Subset.trans (hTailSub_edgeUnion M A B C hM) ?_
      refine Set.union_subset Set.Subset.rfl ?_
      have hm_sub : segment ℝ A C ⊆ edgeUnion Q₁ := by
        rw [← hEdge₁_m]
        exact Set.subset_iUnion (fun j : Fin Q₁.length => edgeSeg Q₁ j.val)
          ⟨m, by rw [hQ₁_len]; omega⟩
      exact Set.union_subset (hAB_sub.trans hm_sub) (hBC_sub.trans hm_sub)
    let polys_rot := polys.set i.val Q₁
    let i_rot : Fin polys_rot.length := ⟨i.val, by simpa [polys_rot] using i.isLt⟩
    have hEmb_Q₂_rot : IsEmbeddedPolygonalLink (polys_rot.set i.val Q₂) :=
      hEmb_replace_comp polys_rot i_rot Q₁ Q₂ ∅ hEmb_rot
        (List.getElem_set_self _) hSimp_Q₂ hSub_Q₂ (fun _ _ => Set.disjoint_empty _)
    have hEmb₂ : IsEmbeddedPolygonalLink (polys.set i.val P₂) := by
      have hset : polys_rot.set i.val Q₂ = polys.set i.val (L₂ ++ (L₁ ++ [A, B, C])) := by
        dsimp only [polys_rot, Q₂]
        rw [List.set_set, List.append_assoc L₂ L₁ [A, B, C]]
      rw [hset] at hEmb_Q₂_rot
      exact hEmb_set_append_comm polys i.val L₂ (L₁ ++ [A, B, C]) i.isLt hEmb_Q₂_rot
    have hAC_in_P₁ : segment ℝ A C ⊆ plPolyImage P₁ := by
      have hP₁_len : P₁.length = L₁.length + 2 + L₂.length := by
        simp only [P₁, List.length_append, List.length_cons, List.length_nil]
      have hP₁_A : P₁.getD L₁.length 0 = A := by
        dsimp only [P₁]
        rw [hGetD_append_left (L₁ ++ [A, C]) L₂ L₁.length (by simp),
          hGetD_append_right L₁ [A, C] L₁.length le_rfl (by simp)]
        simp
      have hP₁_C : P₁.getD (L₁.length + 1) 0 = C := by
        dsimp only [P₁]
        rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (L₁.length + 1) (by simp),
          hGetD_append_right L₁ [A, C] (L₁.length + 1) (by omega) (by simp)]
        have hs : L₁.length + 1 - L₁.length = 1 := by omega
        rw [hs]; rfl
      have hEd : edgeSeg P₁ L₁.length = segment ℝ A C := by
        dsimp only [edgeSeg]
        rw [Nat.mod_eq_of_lt (by omega : L₁.length + 1 < P₁.length), hP₁_A, hP₁_C]
      rw [hImgEq P₁ h3_P₁, ← hEd]
      exact Set.subset_iUnion (fun j : Fin P₁.length => edgeSeg P₁ j.val)
        ⟨L₁.length, by omega⟩
    have hStep : ElementaryLinkStep polys (polys.set i.val P₂) := by
      refine ⟨hEmb, hEmb₂, List.length_set.symm, i, ?_, ?_⟩
      · intro j hj
        have hj_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        exact (List.getElem_set_of_ne (Ne.symm hj_ne) P₂ _).symm
      · right; right; left
        refine ⟨L₁, A, B, C, L₂, hPi, List.getElem_set_self _, ?_, ?_⟩
        · rw [hPi, hHull_eq]
          exact Set.inter_eq_right.mpr hAC_in_P₁
        · intro j hj
          rw [hHull_eq]
          have hd := hEmb.2.2 j i hj
          rw [hPi] at hd
          exact Disjoint.mono_right hAC_in_P₁ hd
    exact ⟨hEmb₂, Relation.ReflTransGen.single hStep⟩

  have hConj8 : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ L₂ : List R3) (A B C N : R3),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ →
      inner ℝ N (C - A) = 0 →
      inner ℝ N (B - A) ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) ∧
        PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) := by
    intro polys i L₁ L₂ A B C N hEmb hPi hNCA hNBA hClr_self hClr_other
    let P₁ := L₁ ++ [A, C] ++ L₂
    let P₂ := L₁ ++ [A, B, C] ++ L₂
    let M := L₂ ++ L₁
    let m := M.length
    let Q₁ := M ++ [A, C]
    let Q₂ := M ++ [A, B, C]
    have hP₁_mem : P₁ ∈ polys := by dsimp only [P₁]; rw [← hPi]; exact List.getElem_mem i.isLt
    have hSimp_P₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ hP₁_mem
    have h3_P₁ : 3 ≤ P₁.length := hSimp_P₁.1
    have hM : 1 ≤ m := by
      simp only [P₁, List.length_append, List.length_cons, List.length_nil] at h3_P₁
      simp only [m, M, List.length_append]; omega
    have hEmb_rot : IsEmbeddedPolygonalLink (polys.set i.val Q₁) := by
      have h1 : IsEmbeddedPolygonalLink (polys.set i.val ((L₁ ++ [A, C]) ++ L₂)) := by
        change IsEmbeddedPolygonalLink (polys.set i.val P₁)
        rwa [hSetSelf_eq polys i.val i.isLt P₁ hPi]
      have h2 := hEmb_set_append_comm polys i.val (L₁ ++ [A, C]) L₂ i.isLt h1
      have hassoc : L₂ ++ (L₁ ++ [A, C]) = Q₁ := (List.append_assoc L₂ L₁ [A, C]).symm
      rwa [hassoc] at h2
    have hSimp_Q₁ : IsSimplePoly Q₁ := by
      have hi_rot : i.val < (polys.set i.val Q₁).length := by simpa using i.isLt
      have hmem : (polys.set i.val Q₁)[i.val]'hi_rot ∈ polys.set i.val Q₁ := List.getElem_mem hi_rot
      rw [List.getElem_set_self hi_rot] at hmem
      exact hEmb_rot.2.1 Q₁ hmem
    have hSeg₁ : segSimple Q₁ := (hSimpIff Q₁).mp hSimp_Q₁
    have hQ₁_len : Q₁.length = m + 2 := by
      simp only [Q₁, m, List.length_append, List.length_cons, List.length_nil]
    have hQ₁_m : Q₁.getD m 0 = A := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] m le_rfl (by simp [m])]; simp [m]
    have hQ₁_m1 : Q₁.getD (m + 1) 0 = C := by
      dsimp only [Q₁]
      rw [hGetD_append_right M [A, C] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - M.length = 1 := by dsimp [m]; omega
      rw [hs]; rfl
    have hAC_ne : A ≠ C := by
      have h := hSeg₁.2.1 m (by rw [hQ₁_len]; omega)
      rwa [hQ₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hQ₁_m, hQ₁_m1] at h
    have hCA_ne : C - A ≠ 0 := sub_ne_zero.mpr hAC_ne.symm
    have hAB_ne : A ≠ B := by
      intro heq; subst heq; simp at hNBA
    have hBC_ne : B ≠ C := by
      intro heq; subst heq; exact hNBA hNCA
    have inter_AC_AB : segment ℝ A C ∩ segment ℝ A B ⊆ {A} := by
      rintro x ⟨hxAC, hxAB⟩
      rw [segment_eq_image ℝ] at hxAC hxAB
      rcases hxAC with ⟨s, _, rfl⟩
      rcases hxAB with ⟨t, _, heq⟩
      dsimp only at heq ⊢
      have hsub : s • (C - A) = t • (B - A) := by
        calc s • (C - A)
            = ((1 - s) • A + s • C) - A := by simp only [sub_smul, smul_sub, one_smul]; abel
          _ = ((1 - t) • A + t • B) - A := by rw [← heq]
          _ = t • (B - A) := by simp only [sub_smul, smul_sub, one_smul]; abel
      have hin := congrArg (inner ℝ N) hsub
      rw [real_inner_smul_right, real_inner_smul_right, hNCA, mul_zero] at hin
      have ht0 : t = 0 := (mul_eq_zero.mp hin.symm).resolve_right hNBA
      rw [← heq, ht0]; simp
    have inter_AC_BC : segment ℝ A C ∩ segment ℝ B C ⊆ {C} := by
      rintro x ⟨hxAC, hxBC⟩
      rw [segment_eq_image ℝ] at hxAC hxBC
      rcases hxAC with ⟨s, _, rfl⟩
      rcases hxBC with ⟨t, _, heq⟩
      dsimp only at heq ⊢
      have hsub : (s - t) • (C - A) = (1 - t) • (B - A) := by
        calc (s - t) • (C - A)
            = ((1 - s) • A + s • C) - ((1 - t) • A + t • C) := by
                simp only [sub_smul, smul_sub, one_smul]; abel
          _ = ((1 - t) • B + t • C) - ((1 - t) • A + t • C) := by rw [← heq]
          _ = (1 - t) • (B - A) := by simp only [smul_sub]; abel
      have hin := congrArg (inner ℝ N) hsub
      rw [real_inner_smul_right, real_inner_smul_right, hNCA, mul_zero] at hin
      have h1t : 1 - t = 0 := (mul_eq_zero.mp hin.symm).resolve_right hNBA
      have ht1 : t = 1 := by linarith
      rw [← heq, ht1]; simp
    have hInter_AB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro x ⟨hxAB, hxBC⟩
      rw [segment_eq_image ℝ] at hxAB hxBC
      rcases hxAB with ⟨s, _, rfl⟩
      rcases hxBC with ⟨t, _, heq⟩
      dsimp only at heq ⊢
      have hsub : (s - (1 - t)) • (B - A) = t • (C - A) := by
        calc (s - (1 - t)) • (B - A)
            = ((1 - s) • A + s • B) - ((1 - t) • B + t • A) := by
                simp only [sub_smul, smul_sub, one_smul]; abel
          _ = ((1 - t) • B + t • C) - ((1 - t) • B + t • A) := by rw [← heq]
          _ = t • (C - A) := by simp only [smul_sub]; abel
      have hin := congrArg (inner ℝ N) hsub
      rw [real_inner_smul_right, real_inner_smul_right, hNCA, mul_zero] at hin
      have hst : s - (1 - t) = 0 := (mul_eq_zero.mp hin).resolve_right hNBA
      rw [hst, zero_smul] at hsub
      have ht0 : t = 0 := (smul_eq_zero.mp hsub.symm).resolve_right hCA_ne
      rw [← heq, ht0]; simp
    have hImg_rot : plPolyImage Q₁ = plPolyImage P₁ := by
      have hassoc : Q₁ = L₂ ++ (L₁ ++ [A, C]) := List.append_assoc L₂ L₁ [A, C]
      rw [hassoc]
      exact (hPolyImage_append_comm (L₁ ++ [A, C]) L₂ h3_P₁).symm
    have hClr_Q₁ : plPolyImage Q₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImg_rot]; dsimp only [P₁]; rw [← hPi]; exact hClr_self
    have hAB_hull : segment ℝ A B ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hBC_hull : segment ℝ B C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hEdge_in_Q₁ : ∀ r < m + 2, edgeSeg Q₁ r ⊆ plPolyImage Q₁ := by
      intro r hr
      rw [hImgEq Q₁ hSimp_Q₁.1]
      exact Set.subset_iUnion (fun j : Fin Q₁.length => edgeSeg Q₁ j.val)
        ⟨r, by rw [hQ₁_len]; exact hr⟩
    have hOld_AB : ∀ r < m + 2, r ≠ m → edgeSeg Q₁ r ∩ segment ℝ A B ⊆ {A} := by
      intro r hr _ x ⟨hxr, hxAB⟩
      have hxAC : x ∈ segment ℝ A C := by
        rw [← hClr_Q₁]; exact ⟨hEdge_in_Q₁ r hr hxr, hAB_hull hxAB⟩
      exact inter_AC_AB ⟨hxAC, hxAB⟩
    have hOld_BC : ∀ r < m + 2, r ≠ m → edgeSeg Q₁ r ∩ segment ℝ B C ⊆ {C} := by
      intro r hr _ x ⟨hxr, hxBC⟩
      have hxAC : x ∈ segment ℝ A C := by
        rw [← hClr_Q₁]; exact ⟨hEdge_in_Q₁ r hr hxr, hBC_hull hxBC⟩
      exact inter_AC_BC ⟨hxAC, hxBC⟩
    have hSimp_Q₂ : IsSimplePoly Q₂ :=
      (hSimpIff Q₂).mpr (hTailInsertSimple M A B C hM hSeg₁ hAB_ne hBC_ne hInter_AB_BC hOld_AB hOld_BC)
    have hSub_Q₂ : plPolyImage Q₂ ⊆ plPolyImage Q₁ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      rw [hImgEq Q₂ hSimp_Q₂.1, hImgEq Q₁ hSimp_Q₁.1]
      exact Set.Subset.trans (hTailSub_edgeUnion M A B C hM)
        (Set.union_subset_union_right _ (Set.union_subset hAB_hull hBC_hull))
    let polys_rot := polys.set i.val Q₁
    let i_rot : Fin polys_rot.length := ⟨i.val, by simpa [polys_rot] using i.isLt⟩
    have hOther_rot : ∀ j : Fin polys_rot.length, j ≠ i_rot →
        Disjoint (plPolyImage (polys_rot[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3)) := by
      intro j hj
      have hj_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have hj_p : j.val < polys.length := by simpa [polys_rot] using j.isLt
      rw [List.getElem_set_of_ne (Ne.symm hj_ne) Q₁ j.isLt]
      exact hClr_other ⟨j.val, hj_p⟩ (fun h => hj_ne (congrArg Fin.val h))
    have hEmb_Q₂_rot : IsEmbeddedPolygonalLink (polys_rot.set i.val Q₂) :=
      hEmb_replace_comp polys_rot i_rot Q₁ Q₂ (convexHull ℝ ({A, B, C} : Set R3))
        hEmb_rot (List.getElem_set_self _) hSimp_Q₂ hSub_Q₂ hOther_rot
    have hEmb₂ : IsEmbeddedPolygonalLink (polys.set i.val P₂) := by
      have hset : polys_rot.set i.val Q₂ = polys.set i.val (L₂ ++ (L₁ ++ [A, B, C])) := by
        dsimp only [polys_rot, Q₂]
        rw [List.set_set, List.append_assoc L₂ L₁ [A, B, C]]
      rw [hset] at hEmb_Q₂_rot
      exact hEmb_set_append_comm polys i.val L₂ (L₁ ++ [A, B, C]) i.isLt hEmb_Q₂_rot
    have hStep : ElementaryLinkStep polys (polys.set i.val P₂) := by
      refine ⟨hEmb, hEmb₂, List.length_set.symm, i, ?_, ?_⟩
      · intro j hj
        have hj_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        exact (List.getElem_set_of_ne (Ne.symm hj_ne) P₂ _).symm
      · right; right; left
        exact ⟨L₁, A, B, C, L₂, hPi, List.getElem_set_self _, hClr_self, hClr_other⟩
    exact ⟨hEmb₂, Relation.ReflTransGen.single hStep⟩

  
  
  
  have hConj9 : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ L₂ : List R3) (A B C : R3),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = L₁ ++ [A, B, C] ++ L₂ →
      1 ≤ L₁.length + L₂.length →
      A ≠ C →
      (∀ idx : Fin (polys[i.val]'i.isLt).length,
        idx.val ≠ L₁.length → idx.val ≠ L₁.length + 1 →
        let P := polys[i.val]'i.isLt
        let U := P[idx.val]'idx.isLt
        let W := P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        if idx.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if idx.val = L₁.length + 2 then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, C] ++ L₂)) ∧
        PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, C] ++ L₂)) := by
    intro polys i L₁ L₂ A B C hEmb hPi hLen hAC hEdges hOther
    let a := L₁.length
    let b := L₂.length
    let P₁ := L₁ ++ [A, C] ++ L₂
    let P₂ := L₁ ++ [A, B, C] ++ L₂
    have hn₁ : P₁.length = a + 2 + b := by
      simp only [P₁, a, b, List.length_append, List.length_cons, List.length_nil]
    have hn₂ : P₂.length = a + 3 + b := by
      simp only [P₂, a, b, List.length_append, List.length_cons, List.length_nil]
    have h3_P₁ : 3 ≤ P₁.length := by omega
    have hP₂_mem : P₂ ∈ polys := by dsimp only [P₂]; rw [← hPi]; exact List.getElem_mem i.isLt
    have hSimp_P₂ : IsSimplePoly P₂ := hEmb.2.1 P₂ hP₂_mem
    rcases (hSimpIff P₂).mp hSimp_P₂ with ⟨_, hNe₂, hAdj₂, hDisj₂⟩

    let liftIdx : ℕ → ℕ := fun idx => if idx ≤ a then idx else idx + 1
    have hLift_strict : ∀ {x y : ℕ}, x < y → liftIdx x < liftIdx y := by
      intro x y hxy; dsimp only [liftIdx]; split_ifs <;> omega
    have hLift_inj : ∀ {x y : ℕ}, liftIdx x = liftIdx y ↔ x = y := by
      intro x y
      constructor
      · intro heq
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hLift_strict hlt))
        · rfl
        · exact absurd heq (ne_of_gt (hLift_strict hgt))
      · intro h; rw [h]
    have hLift_lt : ∀ {idx : ℕ}, idx < P₁.length → liftIdx idx < P₂.length := by
      intro idx hidx; dsimp only [liftIdx]; split_ifs <;> omega
    have hLift_ne_ear : ∀ {r : ℕ}, r ≠ a → liftIdx r ≠ a ∧ liftIdx r ≠ a + 1 := by
      intro r hr; dsimp only [liftIdx]; split_ifs <;> omega

    have hGetD_lift : ∀ idx < P₁.length, P₁.getD idx 0 = P₂.getD (liftIdx idx) 0 := by
      intro idx hidx
      by_cases hlt : idx < a
      · have hl : liftIdx idx = idx := if_pos (le_of_lt hlt)
        rw [hl]; dsimp only [P₁, P₂]
        rw [hGetD_append_left (L₁ ++ [A, C]) L₂ idx (by simp; omega),
          hGetD_append_left L₁ [A, C] idx hlt,
          hGetD_append_left (L₁ ++ [A, B, C]) L₂ idx (by simp; omega),
          hGetD_append_left L₁ [A, B, C] idx hlt]
      · by_cases heq_a : idx = a
        · subst heq_a
          rw [show liftIdx a = a from if_pos le_rfl]
          dsimp only [P₁, P₂]
          rw [hGetD_append_left (L₁ ++ [A, C]) L₂ a (by simp [a]),
            hGetD_append_right L₁ [A, C] a le_rfl (by simp [a]),
            hGetD_append_left (L₁ ++ [A, B, C]) L₂ a (by simp [a]),
            hGetD_append_right L₁ [A, B, C] a le_rfl (by simp [a])]
          simp [a]
        · by_cases heq_a1 : idx = a + 1
          · subst heq_a1
            rw [show liftIdx (a + 1) = a + 2 from if_neg (by omega)]
            dsimp only [P₁, P₂]
            rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (a + 1) (by simp [a]),
              hGetD_append_right L₁ [A, C] (a + 1) (by omega) (by simp [a]),
              hGetD_append_left (L₁ ++ [A, B, C]) L₂ (a + 2) (by simp [a]),
              hGetD_append_right L₁ [A, B, C] (a + 2) (by omega) (by simp [a])]
            have hs1 : a + 1 - L₁.length = 1 := by omega
            have hs2 : a + 2 - L₁.length = 2 := by omega
            rw [hs1, hs2]; rfl
          · rw [show liftIdx idx = idx + 1 from if_neg (by omega)]
            dsimp only [P₁, P₂]
            rw [hGetD_append_right (L₁ ++ [A, C]) L₂ idx (by simp; omega)
                (by simp [a, b] at hn₁ ⊢; omega),
              hGetD_append_right (L₁ ++ [A, B, C]) L₂ (idx + 1) (by simp; omega)
                (by simp [a, b] at hn₁ ⊢; omega)]
            have hsub : idx - (L₁ ++ [A, C]).length = idx + 1 - (L₁ ++ [A, B, C]).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega
            rw [hsub]

    have hP₁_A : P₁.getD a 0 = A := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ a (by simp [a]),
        hGetD_append_right L₁ [A, C] a le_rfl (by simp [a])]
      simp [a]
    have hP₁_C : P₁.getD (a + 1) 0 = C := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (a + 1) (by simp [a]),
        hGetD_append_right L₁ [A, C] (a + 1) (by omega) (by simp [a])]
      have hs : a + 1 - L₁.length = 1 := by omega
      rw [hs]; rfl
    have hEdge_P₁_a : edgeSeg P₁ a = segment ℝ A C := by
      dsimp only [edgeSeg]
      rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length), hP₁_A, hP₁_C]
    have hAC_hull : segment ℝ A C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)

    have hLift_mod_succ : ∀ r < P₁.length, r ≠ a →
        (liftIdx r + 1) % P₂.length = liftIdx ((r + 1) % P₁.length) := by
      intro r hr hr_ne
      by_cases hr_lt : r < a
      · rw [show liftIdx r = r from if_pos (le_of_lt hr_lt),
          Nat.mod_eq_of_lt (by omega : r + 1 < P₁.length),
          show liftIdx (r + 1) = r + 1 from if_pos (by omega),
          Nat.mod_eq_of_lt (by omega)]
      · rw [show liftIdx r = r + 1 from if_neg (by omega)]
        by_cases hr_end : r + 1 < P₁.length
        · rw [Nat.mod_eq_of_lt hr_end,
            show liftIdx (r + 1) = r + 2 from if_neg (by omega),
            Nat.mod_eq_of_lt (by omega)]
        · have hr_eq : r + 1 = P₁.length := by omega
          have hr2_eq : P₁.length + 1 = P₂.length := by omega
          rw [hr_eq, Nat.mod_self, show liftIdx 0 = 0 from if_pos (Nat.zero_le a),
            hr2_eq, Nat.mod_self]

    have hEdgeSeg_lift : ∀ r < P₁.length, r ≠ a →
        edgeSeg P₁ r = edgeSeg P₂ (liftIdx r) := by
      intro r hr hr_ne
      have hr_succ : (r + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
      dsimp only [edgeSeg]
      rw [hGetD_lift r hr, hGetD_lift _ hr_succ, ← hLift_mod_succ r hr hr_ne]

    let r_prev := (a + P₁.length - 1) % P₁.length
    let k_prev := (a + P₂.length - 1) % P₂.length
    have hr_prev_props :
        r_prev < P₁.length ∧ r_prev ≠ a ∧ liftIdx r_prev = k_prev ∧
        (r_prev + 1) % P₁.length = a ∧ k_prev ≠ a + 2 := by
      dsimp only [r_prev, k_prev, liftIdx]
      by_cases ha0 : a = 0
      · have hm1 : (a + P₁.length - 1) % P₁.length = P₁.length - 1 := by
          rw [ha0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (a + P₂.length - 1) % P₂.length = P₂.length - 1 := by
          rw [ha0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [if_neg (by omega)]; omega
        · have hs : P₁.length - 1 + 1 = P₁.length := by omega
          rw [hs, Nat.mod_self]; omega
      · have hm1 : (a + P₁.length - 1) % P₁.length = a - 1 := by
          have heq : a + P₁.length - 1 = (a - 1) + P₁.length := by omega
          rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (a + P₂.length - 1) % P₂.length = a - 1 := by
          have heq : a + P₂.length - 1 = (a - 1) + P₂.length := by omega
          rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]
        refine ⟨by omega, by omega, if_pos (by omega), ?_, by omega⟩
        have hs : a - 1 + 1 = a := by omega
        rw [hs]; exact Nat.mod_eq_of_lt (by omega)
    rcases hr_prev_props with ⟨hr_prev_lt, hr_prev_ne, hLift_r_prev, hr_prev_succ, hk_prev_ne_a2⟩

    have hEdges_P₂ : ∀ k < P₂.length, k ≠ a → k ≠ a + 1 →
        if k = k_prev then
          edgeSeg P₂ k ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k = a + 2 then
          edgeSeg P₂ k ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (edgeSeg P₂ k) (convexHull ℝ ({A, B, C} : Set R3)) := by
      intro k hk hka hka1
      have hki : k < (polys[i.val]'i.isLt).length := by rw [hPi]; exact hk
      have hE := hEdges ⟨k, hki⟩ hka hka1
      dsimp only at hE
      have hSegEq : segment ℝ ((polys[i.val]'i.isLt)[k]'hki)
          ((polys[i.val]'i.isLt)[(k + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hki))) =
          edgeSeg P₂ k := by
        rw [hGetElem_eq_getD (polys[i.val]'i.isLt) k hki,
          hGetElem_eq_getD (polys[i.val]'i.isLt) _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hki)), hPi]
      have hLenEq : (polys[i.val]'i.isLt).length = P₂.length := by rw [hPi]
      rw [hSegEq] at hE
      simp only [hLenEq, a, k_prev] at hE ⊢
      exact hE

    have hClr_P₁ : plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImgEq P₁ h3_P₁]
      dsimp only [edgeUnion]
      apply Set.Subset.antisymm
      · rintro x ⟨hx₁, hx₂⟩
        rw [Set.mem_iUnion] at hx₁
        rcases hx₁ with ⟨idx, hxi⟩
        by_cases hia : idx.val = a
        · rwa [hia, hEdge_P₁_a] at hxi
        · obtain ⟨hne1, hne2⟩ := hLift_ne_ear hia
          have hE := hEdges_P₂ (liftIdx idx.val) (hLift_lt idx.isLt) hne1 hne2
          rw [hEdgeSeg_lift idx.val idx.isLt hia] at hxi
          split_ifs at hE
          · rw [hE ⟨hxi, hx₂⟩]; exact left_mem_segment ℝ A C
          · rw [hE ⟨hxi, hx₂⟩]; exact right_mem_segment ℝ A C
          · exact False.elim (Set.disjoint_left.mp hE hxi hx₂)
      · intro x hx
        refine ⟨Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, ?_⟩, hAC_hull hx⟩
        rwa [hEdge_P₁_a]

    have hDisj_ear_other : ∀ r < P₁.length, r ≠ a → r ≠ a + 1 → r ≠ r_prev →
        Disjoint (edgeSeg P₁ a) (edgeSeg P₁ r) := by
      intro r hr hra hra1 hrr
      obtain ⟨hne1, hne2⟩ := hLift_ne_ear hra
      have hE := hEdges_P₂ (liftIdx r) (hLift_lt hr) hne1 hne2
      have hne_prev : liftIdx r ≠ k_prev := by
        rw [← hLift_r_prev]; exact fun h => hrr (hLift_inj.mp h)
      have hLift_a1 : liftIdx (a + 1) = a + 2 := if_neg (by omega)
      have hne_a2 : liftIdx r ≠ a + 2 := by
        rw [← hLift_a1]; exact fun h => hra1 (hLift_inj.mp h)
      rw [if_neg hne_prev, if_neg hne_a2] at hE
      rw [hEdge_P₁_a, hEdgeSeg_lift r hr hra]
      exact (hE.mono_right hAC_hull).symm

    have hSeg₁ : segSimple P₁ := by
      refine ⟨h3_P₁, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hka : k = a
        · subst hka
          rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length), hP₁_A, hP₁_C]
          exact hAC
        · have hk_succ : (k + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
          rw [hGetD_lift k hk, hGetD_lift _ hk_succ, ← hLift_mod_succ k hk hka]
          exact hNe₂ (liftIdx k) (hLift_lt hk)
      · intro k hk
        by_cases hk_prev : k = r_prev
        · subst hk_prev
          rw [hr_prev_succ, hP₁_A, hEdgeSeg_lift r_prev hr_prev_lt hr_prev_ne,
            hLift_r_prev, hEdge_P₁_a]
          obtain ⟨hne1, hne2⟩ := hLift_ne_ear hr_prev_ne
          rw [hLift_r_prev] at hne1 hne2
          have hE := hEdges_P₂ k_prev (by rw [← hLift_r_prev]; exact hLift_lt hr_prev_lt) hne1 hne2
          rw [if_pos rfl] at hE
          exact fun x ⟨hx₁, hx₂⟩ => hE ⟨hx₁, hAC_hull hx₂⟩
        · by_cases hka : k = a
          · subst hka
            rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length), hP₁_C, hEdge_P₁_a,
              hEdgeSeg_lift (a + 1) (by omega) (by omega),
              show liftIdx (a + 1) = a + 2 from if_neg (by omega)]
            have hE := hEdges_P₂ (a + 2) (by omega) (by omega) (by omega)
            rw [if_neg (Ne.symm hk_prev_ne_a2), if_pos rfl] at hE
            exact fun x ⟨hx₁, hx₂⟩ => hE ⟨hx₂, hAC_hull hx₁⟩
          · have hk_succ_lt : (k + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
            have hk_succ_ne : (k + 1) % P₁.length ≠ a := by
              intro heq
              rw [← hr_prev_succ] at heq
              exact hk_prev (hMod_succ_inj hk hr_prev_lt heq)
            rw [hEdgeSeg_lift k hk hka, hEdgeSeg_lift _ hk_succ_lt hk_succ_ne,
              hGetD_lift _ hk_succ_lt, ← hLift_mod_succ k hk hka]
            exact hAdj₂ (liftIdx k) (hLift_lt hk)
      · intro k₁ hk₁ k₂ hk₂ h12 h1s h2s
        by_cases hk₁_a : k₁ = a
        · subst hk₁_a
          rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length)] at h1s
          have hk₂_prev : k₂ ≠ r_prev := fun heq => h2s (heq ▸ hr_prev_succ)
          exact hDisj_ear_other k₂ hk₂ (Ne.symm h12) (Ne.symm h1s) hk₂_prev
        · by_cases hk₂_a : k₂ = a
          · subst hk₂_a
            rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length)] at h2s
            have hk₁_prev : k₁ ≠ r_prev := fun heq => h1s (heq ▸ hr_prev_succ)
            exact (hDisj_ear_other k₁ hk₁ hk₁_a (Ne.symm h2s) hk₁_prev).symm
          · rw [hEdgeSeg_lift k₁ hk₁ hk₁_a, hEdgeSeg_lift k₂ hk₂ hk₂_a]
            refine hDisj₂ (liftIdx k₁) (hLift_lt hk₁) (liftIdx k₂) (hLift_lt hk₂)
              (fun h => h12 (hLift_inj.mp h)) ?_ ?_
            · rw [hLift_mod_succ k₁ hk₁ hk₁_a]
              exact fun h => h1s (hLift_inj.mp h)
            · rw [hLift_mod_succ k₂ hk₂ hk₂_a]
              exact fun h => h2s (hLift_inj.mp h)

    have hSimp_P₁ : IsSimplePoly P₁ := (hSimpIff P₁).mpr hSeg₁
    have hSub_P₁ : plPolyImage P₁ ⊆ plPolyImage P₂ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      rw [hImgEq P₁ h3_P₁, hImgEq P₂ hSimp_P₂.1]
      dsimp only [edgeUnion]
      refine Set.iUnion_subset (fun idx => ?_)
      by_cases hia : idx.val = a
      · rw [hia, hEdge_P₁_a]
        exact fun x hx => Or.inr (hAC_hull hx)
      · rw [hEdgeSeg_lift idx.val idx.isLt hia]
        exact fun x hx => Or.inl (Set.mem_iUnion.mpr ⟨⟨liftIdx idx.val, hLift_lt idx.isLt⟩, hx⟩)

    have hEmb₁ : IsEmbeddedPolygonalLink (polys.set i.val P₁) :=
      hEmb_replace_comp polys i P₂ P₁ (convexHull ℝ ({A, B, C} : Set R3))
        hEmb hPi hSimp_P₁ hSub_P₁ hOther

    have hStep : ElementaryLinkStep polys (polys.set i.val P₁) := by
      refine ⟨hEmb, hEmb₁, List.length_set.symm, i, ?_, ?_⟩
      · intro j hj
        have hj_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        exact (List.getElem_set_of_ne (Ne.symm hj_ne) P₁ _).symm
      · right; right; right
        refine ⟨L₁, A, B, C, L₂, List.getElem_set_self _, hPi, ?_, ?_⟩
        · rw [List.getElem_set_self _]; exact hClr_P₁
        · intro j hj
          have hj_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
          have hj_p : j.val < polys.length := by simpa using j.isLt
          rw [List.getElem_set_of_ne (Ne.symm hj_ne) P₁ j.isLt]
          exact hOther ⟨j.val, hj_p⟩ (fun h => hj_ne (congrArg Fin.val h))

    exact ⟨hEmb₁, Relation.ReflTransGen.single hStep⟩

  exact ⟨@iso_symm, @iso_trans, @iso_len, @iso_emb,
    cyclic_append_comm, hConj6, hConj7, hConj8, hConj9⟩


theorem star_collar_two_scale_radii (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (hk : k = 2 ∨ k = 3)
    (bdyEdges : Fin (2 * k) → ℕ × ℕ)
    (nextIn : Equiv.Perm (Fin k))
    (extChains : Fin k → List (ℕ × ℕ))
    (bgCycles : List (List (ℕ × ℕ)))
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hNonStarAvoid : ∀ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] →
      ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        (plEvalTri X T w).2 = (X v₀).2 →
        projXY (plEvalTri X T w).1 ≠ projXY (X v₀).1)
    (hExtChains : ∀ j : Fin k,
      2 ≤ (extChains j).length ∧
      (extChains j).getD 0 (0, 0) = bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
      (extChains j).getD ((extChains j).length - 1) (0, 0) =
        bdyEdges ⟨2 * (nextIn j).val, by omega⟩ ∧
      (∀ idx : ℕ, idx < (extChains j).length →
        let e := (extChains j).getD idx (0, 0)
        (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2) ∧
      (∀ idx : ℕ, idx + 1 < (extChains j).length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2]))
    (hBgCycles : ∀ cyc ∈ bgCycles,
      3 ≤ cyc.length ∧
      (∀ e ∈ cyc, (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2) ∧
      (∀ idx : ℕ, idx < cyc.length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) :
    ∃ (r_ext ρ_out ρ_in : ℝ),
      let tStar := (X v₀).2
      let VStar := (X v₀).1
      let pStar := projXY VStar
      let r_mid := ρ_out * r_ext
      let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - ρ_out) • VStar + ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - ρ_in) • VStar + ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - ρ_in / 2) • VStar + (ρ_in / 2) • (X u).1
      0 < r_ext ∧
      0 < ρ_out ∧ ρ_out < 1 / 8 ∧
      0 < ρ_in ∧ ρ_in < ρ_out / 4 ∧
      (∀ s : Fin (2 * k),
        4 * r_ext ≤ polarRadius (projXY (Q_star s) - pStar) ∧
        4 * r_mid ≤ polarRadius (projXY (W_pt s) - pStar) ∧
        polarRadius (projXY (W_pt s) - pStar) ≤ r_ext ∧
        dist (projXY (Z_pt s)) pStar ≤ (3 / 4) * r_mid) ∧
      (∀ u ∈ hexPolarLink R v₀, dist (projXY (S_pt u)) pStar ≤ (3 / 4) * r_mid) ∧
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (extChains j).length →
        ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar ((extChains j).getD idx (0, 0))))
                        (projXY (plLevelPt X tStar ((extChains j).getD (idx + 1) (0, 0)))),
          4 * r_ext ≤ polarRadius (x - pStar)) ∧
      (∀ cyc ∈ bgCycles, ∀ idx < cyc.length,
        ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar (cyc.getD idx (0, 0))))
                        (projXY (plLevelPt X tStar (cyc.getD ((idx + 1) % cyc.length) (0, 0)))),
          4 * r_ext ≤ polarRadius (x - pStar)) :=
by
  let _ := hk
  let _ := hTriNd
  let tStar : ℝ := (X v₀).2
  let VStar : R3 := (X v₀).1
  let pStar : ℝ × ℝ := projXY VStar
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X tStar (bdyEdges s)

  have projXY_add : ∀ P Q : R3, projXY (P + Q) = projXY P + projXY Q := by
    intro P Q
    apply Prod.ext <;> simp [projXY]

  have projXY_smul : ∀ (c : ℝ) (P : R3), projXY (c • P) = c • projXY P := by
    intro c P
    apply Prod.ext <;> simp [projXY]

  have projXY_interp_sub : ∀ (ρ : ℝ) (P : R3),
      projXY ((1 - ρ) • VStar + ρ • P) - pStar = ρ • (projXY P - pStar) := by
    intro ρ P
    dsimp only [pStar]
    rw [projXY_add, projXY_smul, projXY_smul]
    apply Prod.ext <;> simp <;> ring

  have polarRadius_pos_of_ne_zero : ∀ z : ℝ × ℝ, z ≠ 0 → 0 < polarRadius z := by
    intro z hz
    unfold polarRadius
    apply Real.sqrt_pos.mpr
    by_contra hle
    have h1 : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
    have h2 : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
    have hz1 : z.1 = 0 := by nlinarith
    have hz2 : z.2 = 0 := by nlinarith
    exact hz (Prod.ext hz1 hz2)

  have polarRadius_smul_of_nonneg : ∀ (ρ : ℝ) (z : ℝ × ℝ),
      0 ≤ ρ → polarRadius (ρ • z) = ρ * polarRadius z := by
    intro ρ z hρ
    unfold polarRadius
    have hsq : (ρ • z).1 ^ 2 + (ρ • z).2 ^ 2 = ρ ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]

  have dist_interp_eq : ∀ (ρ : ℝ) (P : R3),
      0 ≤ ρ → dist (projXY ((1 - ρ) • VStar + ρ • P)) pStar = ρ * dist (projXY P) pStar := by
    intro ρ P hρ
    rw [dist_eq_norm, projXY_interp_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, ← dist_eq_norm]

  have exists_segMin : ∀ a b : ℝ × ℝ,
      ∃ d : ℝ, ((∀ x ∈ segment ℝ a b, x ≠ pStar) → 0 < d) ∧
        (∀ x ∈ segment ℝ a b, d ≤ polarRadius (x - pStar)) := by
    intro a b
    let g : ℝ → ℝ := fun θ => polarRadius (((1 - θ) • a + θ • b) - pStar)
    have hg_cont : Continuous g := by
      dsimp only [g, polarRadius]
      apply Real.continuous_sqrt.comp
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      continuity
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
    rw [isMinOn_iff] at hθ₀_min
    refine ⟨g θ₀, ?_, ?_⟩
    · intro havoid
      have hx₀_mem : (1 - θ₀) • a + θ₀ • b ∈ segment ℝ a b := by
        rw [segment_eq_image]
        exact ⟨θ₀, hθ₀_mem, rfl⟩
      have hne : ((1 - θ₀) • a + θ₀ • b) - pStar ≠ 0 :=
        sub_ne_zero.mpr (havoid _ hx₀_mem)
      exact polarRadius_pos_of_ne_zero _ hne
    · intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨θ, hθ, rfl⟩
      exact hθ₀_min θ hθ

  let segMin : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => Classical.choose (exists_segMin a b)
  have segMin_spec : ∀ a b : ℝ × ℝ,
      ((∀ x ∈ segment ℝ a b, x ≠ pStar) → 0 < segMin a b) ∧
      (∀ x ∈ segment ℝ a b, segMin a b ≤ polarRadius (x - pStar)) :=
    fun a b => Classical.choose_spec (exists_segMin a b)

  let cornerWeight : (ℕ × ℕ × ℕ) → ℕ → ℝ × ℝ × ℝ := fun T u =>
    if u = T.1 then (1, 0, 0)
    else if u = T.2.1 then (0, 1, 0)
    else (0, 0, 1)

  have cornerWeight_spec : ∀ (T : ℕ × ℕ × ℕ) (u : ℕ),
      u ∈ [T.1, T.2.1, T.2.2] →
      IsBarycentric3 (cornerWeight T u) ∧ plEvalTri X T (cornerWeight T u) = X u := by
    intro T u hu
    dsimp only [cornerWeight]
    split_ifs with h1 h2
    · refine ⟨by unfold IsBarycentric3; norm_num, ?_⟩
      simp [plEvalTri, h1]
    · refine ⟨by unfold IsBarycentric3; norm_num, ?_⟩
      simp [plEvalTri, h2]
    · have h3 : u = T.2.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact False.elim (h1 rfl)
        · exact False.elim (h2 rfl)
        · rfl
      refine ⟨by unfold IsBarycentric3; norm_num, ?_⟩
      simp [plEvalTri, h3]

  have bary_comb : ∀ (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
      IsBarycentric3 w₁ → IsBarycentric3 w₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      IsBarycentric3 (a • w₁ + b • w₂) := by
    intro w₁ w₂ a b hw₁ hw₂ ha hb hab
    rcases hw₁ with ⟨h11, h12, h13, h1s⟩
    rcases hw₂ with ⟨h21, h22, h23, h2s⟩
    unfold IsBarycentric3
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    nlinarith

  have plEvalTri_comb : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (a b : ℝ),
      plEvalTri X T (a • w₁ + b • w₂) = a • plEvalTri X T w₁ + b • plEvalTri X T w₂ := by
    intro T w₁ w₂ a b
    unfold plEvalTri
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_smul, smul_add, mul_smul]
    abel

  have edge_level_lift : ∀ (T : ℕ × ℕ × ℕ) (e : ℕ × ℕ),
      e.1 ∈ [T.1, T.2.1, T.2.2] → e.2 ∈ [T.1, T.2.1, T.2.2] →
      tStar < (X e.1).2 → (X e.2).2 < tStar →
      ∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧
        (plEvalTri X T w).1 = plLevelPt X tStar e ∧
        (plEvalTri X T w).2 = tStar := by
    intro T e he1 he2 hhi hlo
    obtain ⟨hw1, heval1⟩ := cornerWeight_spec T e.1 he1
    obtain ⟨hw2, heval2⟩ := cornerWeight_spec T e.2 he2
    let α : ℝ := (tStar - (X e.2).2) / ((X e.1).2 - (X e.2).2)
    have hden_pos : 0 < (X e.1).2 - (X e.2).2 := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    refine ⟨α • cornerWeight T e.1 + (1 - α) • cornerWeight T e.2,
      bary_comb _ _ α (1 - α) hw1 hw2 hα0 (by linarith) (by ring), ?_, ?_⟩
    · rw [plEvalTri_comb, heval1, heval2]
      rfl
    · rw [plEvalTri_comb, heval1, heval2]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp only [α]
      have hmul : (tStar - (X e.2).2) / ((X e.1).2 - (X e.2).2) * ((X e.1).2 - (X e.2).2) =
          tStar - (X e.2).2 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
      linarith

  have nonstar_segment_avoids_pStar : ∀ (T : ℕ × ℕ × ℕ),
      T ∈ hexPolarTriangles R → v₀ ∉ [T.1, T.2.1, T.2.2] →
      ∀ e₁ e₂ : ℕ × ℕ,
        e₁.1 ∈ [T.1, T.2.1, T.2.2] → e₁.2 ∈ [T.1, T.2.1, T.2.2] →
        e₂.1 ∈ [T.1, T.2.1, T.2.2] → e₂.2 ∈ [T.1, T.2.1, T.2.2] →
        tStar < (X e₁.1).2 → (X e₁.2).2 < tStar →
        tStar < (X e₂.1).2 → (X e₂.2).2 < tStar →
        ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar e₁)) (projXY (plLevelPt X tStar e₂)),
          x ≠ pStar := by
    intro T hT hv₀ e₁ e₂ he₁1 he₁2 he₂1 he₂2 hhi1 hlo1 hhi2 hlo2 x hx
    obtain ⟨w₁, hw₁, hw₁_fst, hw₁_snd⟩ := edge_level_lift T e₁ he₁1 he₁2 hhi1 hlo1
    obtain ⟨w₂, hw₂, hw₂_fst, hw₂_snd⟩ := edge_level_lift T e₂ he₂1 he₂2 hhi2 hlo2
    rw [segment_eq_image] at hx
    rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    let w : ℝ × ℝ × ℝ := (1 - θ) • w₁ + θ • w₂
    have hw_bary : IsBarycentric3 w :=
      bary_comb w₁ w₂ (1 - θ) θ hw₁ hw₂ (by linarith) hθ0 (by ring)
    have hw_snd : (plEvalTri X T w).2 = (X v₀).2 := by
      dsimp only [w]
      rw [plEvalTri_comb]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hw₁_snd, hw₂_snd]
      dsimp only [tStar]
      ring
    have hw_xy : projXY (plEvalTri X T w).1 =
        (1 - θ) • projXY (plLevelPt X tStar e₁) + θ • projXY (plLevelPt X tStar e₂) := by
      dsimp only [w]
      rw [plEvalTri_comb]
      simp only [Prod.fst_add, Prod.smul_fst, hw₁_fst, hw₂_fst, projXY_add, projXY_smul]
    have hav := hNonStarAvoid T hT hv₀ w hw_bary hw_snd
    rwa [hw_xy] at hav

  have foldr_min_one : ∀ L : List ℝ,
      (∀ y ∈ L, 0 < y) → 0 < L.foldr min 1 ∧ ∀ y ∈ L, L.foldr min 1 ≤ y := by
    intro L
    induction L with
    | nil =>
        intro _
        exact ⟨zero_lt_one, fun _ hy => False.elim (List.not_mem_nil hy)⟩
    | cons hd tl ih =>
        intro hpos
        have hhd : 0 < hd := hpos hd (by simp)
        obtain ⟨htl_pos, htl_le⟩ := ih (fun y hy => hpos y (by simp [hy]))
        simp only [List.foldr_cons]
        refine ⟨lt_min hhd htl_pos, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (htl_le y hmem)

  have foldr_max_one : ∀ L : List ℝ,
      1 ≤ L.foldr max 1 ∧ ∀ y ∈ L, y ≤ L.foldr max 1 := by
    intro L
    induction L with
    | nil =>
        exact ⟨le_rfl, fun _ hy => False.elim (List.not_mem_nil hy)⟩
    | cons hd tl ih =>
        simp only [List.foldr_cons]
        refine ⟨le_trans ih.1 (le_max_right _ _), ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih.2 y hmem) (le_max_right _ _)

  let lvlXY : ℕ × ℕ → ℝ × ℝ := fun e => projXY (plLevelPt X tStar e)
  let pairMin : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun p => segMin (lvlXY p.1) (lvlXY p.2)
  let extPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (List.finRange k).flatMap (fun j =>
      (List.range ((extChains j).length - 1)).map (fun idx =>
        ((extChains j).getD idx (0, 0), (extChains j).getD (idx + 1) (0, 0)))) ++
    bgCycles.flatMap (fun cyc =>
      (List.range cyc.length).map (fun idx =>
        (cyc.getD idx (0, 0), cyc.getD ((idx + 1) % cyc.length) (0, 0))))

  have hExtPairsPos : ∀ p ∈ extPairs, 0 < pairMin p := by
    intro p hp
    simp only [extPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, _, idx, hidx_sub, rfl⟩ | ⟨cyc, hcyc, idx, hidx, rfl⟩
    · have hidx1 : idx + 1 < (extChains j).length := by omega
      have hidx0 : idx < (extChains j).length := by omega
      have hj := hExtChains j
      obtain ⟨hhi1, hlo1⟩ := hj.2.2.2.1 idx hidx0
      obtain ⟨hhi2, hlo2⟩ := hj.2.2.2.1 (idx + 1) hidx1
      obtain ⟨T, hT, hv₀T, he11, he12, he21, he22⟩ := hj.2.2.2.2 idx hidx1
      exact (segMin_spec _ _).1
        (nonstar_segment_avoids_pStar T hT hv₀T _ _ he11 he12 he21 he22 hhi1 hlo1 hhi2 hlo2)
    · have hc := hBgCycles cyc hcyc
      have hlen3 : 3 ≤ cyc.length := hc.1
      have hidx' : (idx + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
      have hmem1 : cyc.getD idx (0, 0) ∈ cyc := by
        rw [List.getD_eq_getElem cyc (0, 0) hidx]
        exact List.getElem_mem hidx
      have hmem2 : cyc.getD ((idx + 1) % cyc.length) (0, 0) ∈ cyc := by
        rw [List.getD_eq_getElem cyc (0, 0) hidx']
        exact List.getElem_mem hidx'
      obtain ⟨hhi1, hlo1⟩ := hc.2.1 _ hmem1
      obtain ⟨hhi2, hlo2⟩ := hc.2.1 _ hmem2
      obtain ⟨T, hT, hv₀T, he11, he12, he21, he22⟩ := hc.2.2 idx hidx
      exact (segMin_spec _ _).1
        (nonstar_segment_avoids_pStar T hT hv₀T _ _ he11 he12 he21 he22 hhi1 hlo1 hhi2 hlo2)

  have hd_min_spec := foldr_min_one (extPairs.map pairMin) (by
    intro y hy
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    exact hExtPairsPos p hp)
  let d_min : ℝ := (extPairs.map pairMin).foldr min 1
  have hd_min_pos : 0 < d_min := hd_min_spec.1
  let r_ext : ℝ := d_min / 4
  have hr_ext_pos : 0 < r_ext := by dsimp only [r_ext]; linarith

  have hScaleExt : ∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (extChains j).length →
      ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar ((extChains j).getD idx (0, 0))))
                      (projXY (plLevelPt X tStar ((extChains j).getD (idx + 1) (0, 0)))),
        4 * r_ext ≤ polarRadius (x - pStar) := by
    intro j idx hidx1 x hx
    let p := ((extChains j).getD idx (0, 0), (extChains j).getD (idx + 1) (0, 0))
    have hp_mem : p ∈ extPairs := by
      simp only [extPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl ⟨j, List.mem_finRange j, idx, by omega, rfl⟩
    have h1 : d_min ≤ pairMin p := hd_min_spec.2 (pairMin p) (List.mem_map_of_mem hp_mem)
    have h2 : pairMin p ≤ polarRadius (x - pStar) := (segMin_spec _ _).2 x hx
    dsimp only [r_ext]
    linarith

  have hScaleBg : ∀ cyc ∈ bgCycles, ∀ idx < cyc.length,
      ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar (cyc.getD idx (0, 0))))
                      (projXY (plLevelPt X tStar (cyc.getD ((idx + 1) % cyc.length) (0, 0)))),
        4 * r_ext ≤ polarRadius (x - pStar) := by
    intro cyc hcyc idx hidx x hx
    let p := (cyc.getD idx (0, 0), cyc.getD ((idx + 1) % cyc.length) (0, 0))
    have hp_mem : p ∈ extPairs := by
      simp only [extPairs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨cyc, hcyc, idx, hidx, rfl⟩
    have h1 : d_min ≤ pairMin p := hd_min_spec.2 (pairMin p) (List.mem_map_of_mem hp_mem)
    have h2 : pairMin p ≤ polarRadius (x - pStar) := (segMin_spec _ _).2 x hx
    dsimp only [r_ext]
    linarith

  have hScaleQ : ∀ s : Fin (2 * k), 4 * r_ext ≤ polarRadius (projXY (Q_star s) - pStar) := by
    intro s
    rcases Nat.mod_two_eq_zero_or_one s.val with hmod | hmod
    · let m : Fin k := ⟨s.val / 2, by omega⟩
      let j : Fin k := nextIn.symm m
      have hnj : nextIn j = m := nextIn.apply_symm_apply m
      have hs_eq : (⟨2 * (nextIn j).val, by omega⟩ : Fin (2 * k)) = s := by
        apply Fin.ext
        have hm_val : (nextIn j).val = s.val / 2 := congrArg Fin.val hnj
        dsimp only
        omega
      have hj := hExtChains j
      have hlen2 : 2 ≤ (extChains j).length := hj.1
      let idx : ℕ := (extChains j).length - 2
      have hidx1 : idx + 1 < (extChains j).length := by omega
      have hidx_eq : idx + 1 = (extChains j).length - 1 := by omega
      have hbdy : (extChains j).getD (idx + 1) (0, 0) = bdyEdges s := by
        rw [hidx_eq, hj.2.2.1, hs_eq]
      have hQ_eq : Q_star s = plLevelPt X tStar ((extChains j).getD (idx + 1) (0, 0)) := by
        dsimp only [Q_star]
        rw [hbdy]
      rw [hQ_eq]
      exact hScaleExt j idx hidx1 _ (right_mem_segment ℝ _ _)
    · let j : Fin k := ⟨s.val / 2, by omega⟩
      have hs_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = s := by
        apply Fin.ext
        dsimp only [j]
        omega
      have hj := hExtChains j
      have hlen2 : 2 ≤ (extChains j).length := hj.1
      have h01 : 0 + 1 < (extChains j).length := by omega
      have hbdy : (extChains j).getD 0 (0, 0) = bdyEdges s := by
        rw [hj.2.1, hs_eq]
      have hQ_eq : Q_star s = plLevelPt X tStar ((extChains j).getD 0 (0, 0)) := by
        dsimp only [Q_star]
        rw [hbdy]
      rw [hQ_eq]
      exact hScaleExt j 0 h01 _ (left_mem_segment ℝ _ _)

  let qRadii : List ℝ := (List.finRange (2 * k)).map (fun s => polarRadius (projXY (Q_star s) - pStar))
  have hM_Q_spec := foldr_max_one qRadii
  let M_Q : ℝ := qRadii.foldr max 1
  have hM_Q_pos : 0 < M_Q := lt_of_lt_of_le zero_lt_one hM_Q_spec.1

  let ρ_out : ℝ := min (1 / 16) (r_ext / M_Q)
  have hρ_out_pos : 0 < ρ_out := lt_min (by norm_num) (div_pos hr_ext_pos hM_Q_pos)
  have hρ_out_lt : ρ_out < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_out_le_div : ρ_out ≤ r_ext / M_Q := min_le_right _ _

  let r_mid : ℝ := ρ_out * r_ext
  have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos

  let starPts : List R3 :=
    (List.finRange (2 * k)).map Q_star ++ (hexPolarLink R v₀).map (fun u => (X u).1)
  let starDists : List ℝ := starPts.map (fun P => dist (projXY P) pStar)
  have hM_star_spec := foldr_max_one starDists
  let M_star : ℝ := starDists.foldr max 1
  have hM_star_pos : 0 < M_star := lt_of_lt_of_le zero_lt_one hM_star_spec.1

  let ρ_in : ℝ := min (ρ_out / 8) (((3 / 4) * r_mid) / M_star)
  have hρ_in_pos : 0 < ρ_in :=
    lt_min (by linarith) (div_pos (by linarith) hM_star_pos)
  have hρ_in_lt : ρ_in < ρ_out / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_in_le_div : ρ_in ≤ ((3 / 4) * r_mid) / M_star := min_le_right _ _

  let W_pt : Fin (2 * k) → R3 := fun s => (1 - ρ_out) • VStar + ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - ρ_in) • VStar + ρ_in • Q_star s

  refine ⟨r_ext, ρ_out, ρ_in, ?_⟩
  dsimp only
  refine ⟨hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt, ?_, ?_, hScaleExt, hScaleBg⟩
  · intro s
    have hQ_le_M : polarRadius (projXY (Q_star s) - pStar) ≤ M_Q :=
      hM_Q_spec.2 _ (List.mem_map_of_mem (List.mem_finRange s))
    have hQ_nonneg : 0 ≤ polarRadius (projXY (Q_star s) - pStar) := Real.sqrt_nonneg _
    have hW_rad : polarRadius (projXY (W_pt s) - pStar) =
        ρ_out * polarRadius (projXY (Q_star s) - pStar) := by
      dsimp only [W_pt]
      rw [projXY_interp_sub, polarRadius_smul_of_nonneg ρ_out _ (le_of_lt hρ_out_pos)]
    have hW_lo : 4 * r_mid ≤ polarRadius (projXY (W_pt s) - pStar) := by
      rw [hW_rad]
      have hmul := mul_le_mul_of_nonneg_left (hScaleQ s) (le_of_lt hρ_out_pos)
      dsimp only [r_mid]
      linarith
    have hW_hi : polarRadius (projXY (W_pt s) - pStar) ≤ r_ext := by
      rw [hW_rad]
      calc ρ_out * polarRadius (projXY (Q_star s) - pStar)
          ≤ (r_ext / M_Q) * M_Q :=
            mul_le_mul hρ_out_le_div hQ_le_M hQ_nonneg (le_of_lt (div_pos hr_ext_pos hM_Q_pos))
        _ = r_ext := div_mul_cancel₀ r_ext (ne_of_gt hM_Q_pos)
    have hQ_mem_star : Q_star s ∈ starPts :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange s))
    have hQ_dist_le : dist (projXY (Q_star s)) pStar ≤ M_star :=
      hM_star_spec.2 _ (List.mem_map_of_mem hQ_mem_star)
    have hZ_hi : dist (projXY (Z_pt s)) pStar ≤ (3 / 4) * r_mid := by
      dsimp only [Z_pt]
      rw [dist_interp_eq ρ_in (Q_star s) (le_of_lt hρ_in_pos)]
      calc ρ_in * dist (projXY (Q_star s)) pStar
          ≤ (((3 / 4) * r_mid) / M_star) * M_star :=
            mul_le_mul hρ_in_le_div hQ_dist_le dist_nonneg
              (le_of_lt (div_pos (by linarith) hM_star_pos))
        _ = (3 / 4) * r_mid := div_mul_cancel₀ _ (ne_of_gt hM_star_pos)
    exact ⟨hScaleQ s, hW_lo, hW_hi, hZ_hi⟩
  · intro u hu
    have hu_mem_star : (X u).1 ∈ starPts :=
      List.mem_append_right _ (List.mem_map_of_mem hu)
    have hu_dist_le : dist (projXY (X u).1) pStar ≤ M_star :=
      hM_star_spec.2 _ (List.mem_map_of_mem hu_mem_star)
    rw [dist_interp_eq (ρ_in / 2) (X u).1 (by linarith)]
    have hhalf_le : ρ_in / 2 ≤ ((3 / 4) * r_mid) / M_star := by linarith
    calc (ρ_in / 2) * dist (projXY (X u).1) pStar
        ≤ (((3 / 4) * r_mid) / M_star) * M_star :=
          mul_le_mul hhalf_le hu_dist_le dist_nonneg
            (le_of_lt (div_pos (by linarith) hM_star_pos))
      _ = (3 / 4) * r_mid := div_mul_cancel₀ _ (ne_of_gt hM_star_pos)


theorem collar_frame_edge_assembly_embedded (k : ℕ) (hk_pos : 0 < k)
    (nextIn : Equiv.Perm (Fin k))
    (inOf : Fin k → Fin k)
    (Q_star W_pt Z_pt : Fin (2 * k) → R3)
    (extPts : Fin k → List R3)
    (chFn : Fin k → List R3)
    (bgBase : List (List R3))
    (orbs : List (List (Fin k)))
    (hImgEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V)
    (hSimpleIff : ∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V)
    (hInBij : Function.Bijective inOf)
    (hOrbs :
      let j0 : Fin k := ⟨0, hk_pos⟩
      ∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = nextIn (L.getD idx j0))
    (hPart : ∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt)
    (hExtEndpoints : ∀ j : Fin k,
      2 ≤ (extPts j).length ∧
      (extPts j).getD 0 0 = Q_star ⟨2 * j.val + 1, by omega⟩ ∧
      (extPts j).getD ((extPts j).length - 1) 0 = Q_star ⟨2 * (nextIn j).val, by omega⟩)
    (hChLen : ∀ j : Fin k, 1 ≤ (chFn j).length)
    (hBgLen : ∀ P ∈ bgBase, 3 ≤ P.length)
    (hExtSimple : ∀ j : Fin k,
      (∀ d : ℕ, d + 1 < (extPts j).length →
        (extPts j).getD d 0 ≠ (extPts j).getD (d + 1) 0) ∧
      (∀ d : ℕ, d + 2 < (extPts j).length →
        segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0) ∩
          segment ℝ ((extPts j).getD (d + 1) 0) ((extPts j).getD (d + 2) 0) ⊆
          {(extPts j).getD (d + 1) 0}) ∧
      (∀ d₁ d₂ : ℕ, d₁ + 1 < d₂ → d₂ + 1 < (extPts j).length →
        Disjoint
          (segment ℝ ((extPts j).getD d₁ 0) ((extPts j).getD (d₁ + 1) 0))
          (segment ℝ ((extPts j).getD d₂ 0) ((extPts j).getD (d₂ + 1) 0))))
    (hExtPairDisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ∀ d₁ d₂ : ℕ, d₁ + 1 < (extPts j₁).length → d₂ + 1 < (extPts j₂).length →
        Disjoint
          (segment ℝ ((extPts j₁).getD d₁ 0) ((extPts j₁).getD (d₁ + 1) 0))
          (segment ℝ ((extPts j₂).getD d₂ 0) ((extPts j₂).getD (d₂ + 1) 0)))
    (hBgSimple :
      (∀ b < bgBase.length, SegmentSimple (bgBase.getD b [])) ∧
      (∀ b₁ < bgBase.length, ∀ b₂ < bgBase.length, b₁ ≠ b₂ →
        ∀ d₁ < (bgBase.getD b₁ []).length, ∀ d₂ < (bgBase.getD b₂ []).length,
          let P₁ := bgBase.getD b₁ []
          let P₂ := bgBase.getD b₂ []
          Disjoint
            (segment ℝ (P₁.getD d₁ 0) (P₁.getD ((d₁ + 1) % P₁.length) 0))
            (segment ℝ (P₂.getD d₂ 0) (P₂.getD ((d₂ + 1) % P₂.length) 0))) ∧
      (∀ j : Fin k, ∀ d₁ : ℕ, d₁ + 1 < (extPts j).length →
        ∀ b < bgBase.length, ∀ d₂ < (bgBase.getD b []).length,
          let P := bgBase.getD b []
          Disjoint
            (segment ℝ ((extPts j).getD d₁ 0) ((extPts j).getD (d₁ + 1) 0))
            (segment ℝ (P.getD d₂ 0) (P.getD ((d₂ + 1) % P.length) 0))))
    (hExtVsLegs :
      (∀ j : Fin k, ∀ d : ℕ, d + 1 < (extPts j).length → ∀ s : Fin (2 * k),
        let segE := segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0)
        Disjoint segE (segment ℝ (Z_pt s) (W_pt s)) ∧
        (if d = 0 ∧ s.val = 2 * j.val + 1 then
          segE ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {Q_star s}
         else if d + 2 = (extPts j).length ∧ s.val = 2 * (nextIn j).val then
          segE ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {Q_star s}
         else
          Disjoint segE (segment ℝ (W_pt s) (Q_star s)))) ∧
      (∀ b < bgBase.length, ∀ d < (bgBase.getD b []).length, ∀ s : Fin (2 * k),
        let P := bgBase.getD b []
        let segB := segment ℝ (P.getD d 0) (P.getD ((d + 1) % P.length) 0)
        Disjoint segB (segment ℝ (Z_pt s) (W_pt s)) ∧
        Disjoint segB (segment ℝ (W_pt s) (Q_star s))))
    (hExtVsChords :
      let chordChain := fun j' : Fin k =>
        [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]
      (∀ j j' : Fin k, ∀ d a : ℕ,
        d + 1 < (extPts j).length → a + 1 < (chordChain j').length →
        Disjoint
          (segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0))
          (segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0))) ∧
      (∀ b < bgBase.length, ∀ d < (bgBase.getD b []).length,
        ∀ j' : Fin k, ∀ a : ℕ, a + 1 < (chordChain j').length →
          let P := bgBase.getD b []
          Disjoint
            (segment ℝ (P.getD d 0) (P.getD ((d + 1) % P.length) 0))
            (segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0))))
    (hStarSimple :
      let chordChain := fun j' : Fin k =>
        [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]
      (∀ s : Fin (2 * k),
        Z_pt s ≠ W_pt s ∧ W_pt s ≠ Q_star s ∧
        segment ℝ (Z_pt s) (W_pt s) ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {W_pt s}) ∧
      (∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
        Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (Z_pt s₂) (W_pt s₂)) ∧
        Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (W_pt s₂) (Q_star s₂)) ∧
        Disjoint (segment ℝ (W_pt s₁) (Q_star s₁)) (segment ℝ (W_pt s₂) (Q_star s₂))) ∧
      (∀ s : Fin (2 * k), ∀ j' : Fin k, ∀ a : ℕ, a + 1 < (chordChain j').length →
        let segC := segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0)
        Disjoint (segment ℝ (W_pt s) (Q_star s)) segC ∧
        (if a = 0 ∧ s.val = 2 * (inOf j').val then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else if a = (chFn j').length ∧ s.val = 2 * j'.val + 1 then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else
          Disjoint (segment ℝ (Z_pt s) (W_pt s)) segC)) ∧
      (∀ j' : Fin k,
        (∀ a : ℕ, a + 1 < (chordChain j').length →
          (chordChain j').getD a 0 ≠ (chordChain j').getD (a + 1) 0) ∧
        (∀ a : ℕ, a + 2 < (chordChain j').length →
          segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0) ∩
            segment ℝ ((chordChain j').getD (a + 1) 0) ((chordChain j').getD (a + 2) 0) ⊆
            {(chordChain j').getD (a + 1) 0}) ∧
        (∀ a₁ a₂ : ℕ, a₁ + 1 < a₂ → a₂ + 1 < (chordChain j').length →
          Disjoint
            (segment ℝ ((chordChain j').getD a₁ 0) ((chordChain j').getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j').getD a₂ 0) ((chordChain j').getD (a₂ + 1) 0)))) ∧
      (∀ j'₁ j'₂ : Fin k, j'₁ ≠ j'₂ →
        ∀ a₁ a₂ : ℕ, a₁ + 1 < (chordChain j'₁).length → a₂ + 1 < (chordChain j'₂).length →
          Disjoint
            (segment ℝ ((chordChain j'₁).getD a₁ 0) ((chordChain j'₁).getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j'₂).getD a₂ 0) ((chordChain j'₂).getD (a₂ + 1) 0)))) :
    let j0 : Fin k := ⟨0, hk_pos⟩
    let uncurlStrand := fun j : Fin k =>
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
      extPts j ++
      [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand chFn bgBase orbs) :=
by
  intro j0 uncurlStrand
  have _ := hInBij
  let chordChain : Fin k → List R3 := fun j' =>
    [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]

  
  have getElem_eq_getD : ∀ {α : Type} (L : List α) (d : α) (m : ℕ) (hm : m < L.length),
      L[m]'hm = L.getD m d :=
    fun L d m hm => (List.getD_eq_getElem L d hm).symm

  have getD_append_left : ∀ {α : Type} (A B : List α) (d : α) (m : ℕ),
      m < A.length → (A ++ B).getD m d = A.getD m d := by
    intro α A B d m hm
    have hm' : m < (A ++ B).length := by simp; omega
    rw [List.getD_eq_getElem _ d hm', List.getD_eq_getElem A d hm, List.getElem_append_left hm]

  have getD_append_add : ∀ {α : Type} (A B : List α) (d : α) (m : ℕ),
      m < B.length → (A ++ B).getD (A.length + m) d = B.getD m d := by
    intro α A B d m hm
    have hm' : A.length + m < (A ++ B).length := by simp; omega
    rw [List.getD_eq_getElem _ d hm', List.getD_eq_getElem B d hm,
      List.getElem_append_right (Nat.le_add_right A.length m)]
    simp

  have mod_succ_inj : ∀ {r a b : ℕ}, 1 ≤ r → a < r → b < r →
      (a + 1) % r = (b + 1) % r → a = b := by
    intro r a b _ ha hb hmod
    by_cases ha1 : a + 1 < r <;> by_cases hb1 : b + 1 < r
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod
      omega
    · have hbr : b + 1 = r := by omega
      rw [Nat.mod_eq_of_lt ha1, hbr, Nat.mod_self] at hmod
      omega
    · have har : a + 1 = r := by omega
      rw [har, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod
      omega
    · omega

  
  let prefList : (ℕ → List R3) → ℕ → List R3 := fun B m => (List.range m).flatMap B
  let off : (ℕ → List R3) → ℕ → ℕ := fun B m => (prefList B m).length
  let nextIdx : (ℕ → List R3) → ℕ → ℕ → ℕ → ℕ := fun B r idx loc =>
    if loc + 1 < (B idx).length then idx else (idx + 1) % r
  let nextLoc : (ℕ → List R3) → ℕ → ℕ → ℕ := fun B idx loc =>
    if loc + 1 < (B idx).length then loc + 1 else 0

  have prefList_succ : ∀ (B : ℕ → List R3) (m : ℕ),
      prefList B (m + 1) = prefList B m ++ B m := by
    intro B m
    simp [prefList, List.range_succ]

  have off_zero : ∀ (B : ℕ → List R3), off B 0 = 0 := fun _ => rfl

  have off_succ : ∀ (B : ℕ → List R3) (m : ℕ),
      off B (m + 1) = off B m + (B m).length := by
    intro B m
    dsimp only [off]
    rw [prefList_succ, List.length_append]

  have off_mono : ∀ (B : ℕ → List R3) {a b : ℕ}, a ≤ b → off B a ≤ off B b := by
    intro B a b hab
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact le_rfl
    | succ b ih =>
        by_cases hab' : a ≤ b
        · have h1 := ih hab'
          rw [off_succ]
          omega
        · have heq : a = b + 1 := by omega
          subst heq
          exact le_rfl

  have flatMap_getD_at : ∀ (B : ℕ → List R3) (m idx loc : ℕ),
      idx < m → loc < (B idx).length →
      off B idx + loc < off B m ∧
        (prefList B m).getD (off B idx + loc) 0 = (B idx).getD loc 0 := by
    intro B m
    induction m with
    | zero =>
        intro idx _ hidx _
        omega
    | succ m ih =>
        intro idx loc hidx hloc
        by_cases hlt : idx < m
        · obtain ⟨h1, h2⟩ := ih idx loc hlt hloc
          refine ⟨by rw [off_succ]; omega, ?_⟩
          rw [prefList_succ, getD_append_left (prefList B m) (B m) 0 (off B idx + loc) h1, h2]
        · have heq : idx = m := by omega
          rw [heq] at hloc ⊢
          refine ⟨by rw [off_succ]; omega, ?_⟩
          rw [prefList_succ]
          exact getD_append_add (prefList B m) (B m) 0 loc hloc

  have flatMap_index_unique : ∀ (B : ℕ → List R3) {idx₁ loc₁ idx₂ loc₂ : ℕ},
      loc₁ < (B idx₁).length → loc₂ < (B idx₂).length →
      off B idx₁ + loc₁ = off B idx₂ + loc₂ →
      idx₁ = idx₂ ∧ loc₁ = loc₂ := by
    intro B idx₁ loc₁ idx₂ loc₂ hloc₁ hloc₂ heq
    by_cases hlt1 : idx₁ < idx₂
    · have hle := off_mono B (Nat.succ_le_of_lt hlt1)
      rw [off_succ] at hle
      omega
    · by_cases hlt2 : idx₂ < idx₁
      · have hle := off_mono B (Nat.succ_le_of_lt hlt2)
        rw [off_succ] at hle
        omega
      · have hidx : idx₁ = idx₂ := by omega
        subst hidx
        exact ⟨rfl, by omega⟩

  have flatMap_index_decomp : ∀ (B : ℕ → List R3) (m p : ℕ),
      p < off B m → ∃ idx < m, ∃ loc < (B idx).length, p = off B idx + loc := by
    intro B m
    induction m with
    | zero =>
        intro p hp
        rw [off_zero] at hp
        omega
    | succ m ih =>
        intro p hp
        rw [off_succ] at hp
        by_cases hp' : p < off B m
        · obtain ⟨idx, hidx, loc, hloc, rfl⟩ := ih p hp'
          exact ⟨idx, by omega, loc, hloc, rfl⟩
        · exact ⟨m, by omega, p - off B m, by omega, by omega⟩

  have flatMap_succ_mod : ∀ (B : ℕ → List R3) (r : ℕ),
      1 ≤ r → (∀ idx < r, 1 ≤ (B idx).length) →
      ∀ idx < r, ∀ loc < (B idx).length,
        nextIdx B r idx loc < r ∧
        nextLoc B idx loc < (B (nextIdx B r idx loc)).length ∧
        (off B idx + loc + 1) % off B r = off B (nextIdx B r idx loc) + nextLoc B idx loc := by
    intro B r hr hBpos idx hidx loc hloc
    dsimp only [nextIdx, nextLoc]
    split_ifs with hlt
    · refine ⟨hidx, hlt, ?_⟩
      have hle : off B (idx + 1) ≤ off B r := off_mono B (by omega)
      rw [off_succ] at hle
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod_lt : (idx + 1) % r < r := Nat.mod_lt _ (by omega)
      have hpos_next : 1 ≤ (B ((idx + 1) % r)).length := hBpos _ hmod_lt
      refine ⟨hmod_lt, by omega, ?_⟩
      have hsum : off B idx + loc + 1 = off B (idx + 1) := by
        rw [off_succ]
        omega
      rw [hsum]
      by_cases hidx1 : idx + 1 < r
      · have hle : off B (idx + 2) ≤ off B r := off_mono B (by omega)
        rw [off_succ] at hle
        have hpos1 : 1 ≤ (B (idx + 1)).length := hBpos (idx + 1) hidx1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx1]
        omega
      · have heq : idx + 1 = r := by omega
        rw [heq, Nat.mod_self, Nat.mod_self, off_zero]

  have flatMap_adj_iff : ∀ (B : ℕ → List R3) (r : ℕ),
      1 ≤ r → (∀ idx < r, 1 ≤ (B idx).length) →
      ∀ idx₁ < r, ∀ loc₁ < (B idx₁).length,
      ∀ idx₂ < r, ∀ loc₂ < (B idx₂).length,
        ((off B idx₁ + loc₁ + 1) % off B r = off B idx₂ + loc₂ ↔
          idx₂ = nextIdx B r idx₁ loc₁ ∧ loc₂ = nextLoc B idx₁ loc₁) := by
    intro B r hr hBpos idx₁ hidx₁ loc₁ hloc₁ idx₂ _ loc₂ hloc₂
    obtain ⟨_, hnl_lt, hmod_eq⟩ := flatMap_succ_mod B r hr hBpos idx₁ hidx₁ loc₁ hloc₁
    rw [hmod_eq]
    constructor
    · intro heq
      obtain ⟨h1, h2⟩ := flatMap_index_unique B hnl_lt hloc₂ heq
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      rfl

  
  have hOrbs_pos : 1 ≤ orbs.length := by
    obtain ⟨c0, _, _⟩ := hPart j0
    have := c0.isLt
    omega

  have slot_unique : ∀ (c₁ c₂ : Fin orbs.length) (idx₁ idx₂ : ℕ),
      idx₁ < (orbs[c₁.val]'c₁.isLt).length →
      idx₂ < (orbs[c₂.val]'c₂.isLt).length →
      (orbs[c₁.val]'c₁.isLt).getD idx₁ j0 = (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 →
      c₁ = c₂ ∧ idx₁ = idx₂ := by
    intro c₁ c₂ idx₁ idx₂ h1 h2 heq
    set j := (orbs[c₁.val]'c₁.isLt).getD idx₁ j0
    have hj1_eq : (orbs[c₁.val]'c₁.isLt)[idx₁]'h1 = j :=
      (List.getD_eq_getElem _ j0 h1).symm
    have hj2_eq : (orbs[c₂.val]'c₂.isLt)[idx₂]'h2 = j := by
      rw [← List.getD_eq_getElem _ j0 h2]
      exact heq.symm
    have hmem1 : j ∈ orbs[c₁.val]'c₁.isLt := hj1_eq ▸ List.getElem_mem h1
    have hmem2 : j ∈ orbs[c₂.val]'c₂.isLt := hj2_eq ▸ List.getElem_mem h2
    obtain ⟨_, _, hc_uniq⟩ := hPart j
    have hc_eq : c₁ = c₂ := (hc_uniq c₁ hmem1).trans (hc_uniq c₂ hmem2).symm
    subst hc_eq
    have hNd : (orbs[c₁.val]'c₁.isLt).Nodup :=
      (hOrbs _ (List.getElem_mem c₁.isLt)).2.1
    exact ⟨rfl, (hNd.getElem_inj_iff).mp (hj1_eq.trans hj2_eq.symm)⟩

  have next_slot_unique : ∀ (c₁ c₂ : Fin orbs.length) (idx₁ idx₂ : ℕ),
      idx₁ < (orbs[c₁.val]'c₁.isLt).length →
      idx₂ < (orbs[c₂.val]'c₂.isLt).length →
      (orbs[c₁.val]'c₁.isLt).getD ((idx₁ + 1) % (orbs[c₁.val]'c₁.isLt).length) j0 =
        (orbs[c₂.val]'c₂.isLt).getD ((idx₂ + 1) % (orbs[c₂.val]'c₂.isLt).length) j0 →
      c₁ = c₂ ∧ idx₁ = idx₂ := by
    intro c₁ c₂ idx₁ idx₂ h1 h2 heq
    have hr₁ : 1 ≤ (orbs[c₁.val]'c₁.isLt).length :=
      (hOrbs _ (List.getElem_mem c₁.isLt)).1
    have hr₂ : 1 ≤ (orbs[c₂.val]'c₂.isLt).length :=
      (hOrbs _ (List.getElem_mem c₂.isLt)).1
    obtain ⟨hc_eq, hmod_eq⟩ := slot_unique c₁ c₂
      ((idx₁ + 1) % (orbs[c₁.val]'c₁.isLt).length)
      ((idx₂ + 1) % (orbs[c₂.val]'c₂.isLt).length)
      (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega))
      heq
    subst hc_eq
    exact ⟨rfl, mod_succ_inj hr₁ h1 h2 hmod_eq⟩

  
  let Tag : Type := Fin (2 * k) ⊕ Fin (2 * k) ⊕ (Fin k × ℕ) ⊕ (Fin k × ℕ)
  let tInner : Fin (2 * k) → Tag := fun s => Sum.inl s
  let tOuter : Fin (2 * k) → Tag := fun s => Sum.inr (Sum.inl s)
  let tExt : Fin k → ℕ → Tag := fun j d => Sum.inr (Sum.inr (Sum.inl (j, d)))
  let tChord : Fin k → ℕ → Tag := fun j' a => Sum.inr (Sum.inr (Sum.inr (j', a)))

  let ValidTag : Tag → Prop := fun t =>
    match t with
    | Sum.inl _ => True
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr (Sum.inl (j, d))) => d + 1 < (extPts j).length
    | Sum.inr (Sum.inr (Sum.inr (j', a))) => a + 1 < (chordChain j').length

  let tagSeg : Tag → Set R3 := fun t =>
    match t with
    | Sum.inl s => segment ℝ (Z_pt s) (W_pt s)
    | Sum.inr (Sum.inl s) => segment ℝ (W_pt s) (Q_star s)
    | Sum.inr (Sum.inr (Sum.inl (j, d))) =>
        segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0)
    | Sum.inr (Sum.inr (Sum.inr (j', a))) =>
        segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0)

  let TagStep : Tag → Tag → R3 → Prop := fun t₁ t₂ v =>
    match t₁, t₂ with
    | Sum.inl s₁, Sum.inr (Sum.inl s₂) =>
        s₁ = s₂ ∧ s₁.val % 2 = 1 ∧ v = W_pt s₁
    | Sum.inr (Sum.inl s), Sum.inr (Sum.inr (Sum.inl (j, d))) =>
        d = 0 ∧ s.val = 2 * j.val + 1 ∧ v = Q_star s
    | Sum.inr (Sum.inr (Sum.inl (j₁, d₁))), Sum.inr (Sum.inr (Sum.inl (j₂, d₂))) =>
        j₁ = j₂ ∧ d₂ = d₁ + 1 ∧ d₁ + 2 < (extPts j₁).length ∧ v = (extPts j₁).getD (d₁ + 1) 0
    | Sum.inr (Sum.inr (Sum.inl (j, d))), Sum.inr (Sum.inl s) =>
        d + 2 = (extPts j).length ∧ s.val = 2 * (nextIn j).val ∧ v = Q_star s
    | Sum.inr (Sum.inl s₁), Sum.inl s₂ =>
        s₁ = s₂ ∧ s₁.val % 2 = 0 ∧ v = W_pt s₁
    | Sum.inl s, Sum.inr (Sum.inr (Sum.inr (j', a))) =>
        a = 0 ∧ s.val = 2 * (inOf j').val ∧ v = Z_pt s
    | Sum.inr (Sum.inr (Sum.inr (j'₁, a₁))), Sum.inr (Sum.inr (Sum.inr (j'₂, a₂))) =>
        j'₁ = j'₂ ∧ a₂ = a₁ + 1 ∧ a₁ + 2 < (chordChain j'₁).length ∧
          v = (chordChain j'₁).getD (a₁ + 1) 0
    | Sum.inr (Sum.inr (Sum.inr (j', a))), Sum.inl s =>
        a = (chFn j').length ∧ s.val = 2 * j'.val + 1 ∧ v = Z_pt s
    | _, _ => False

  let TagAdj : Tag → Tag → Prop := fun t₁ t₂ => ∃ v : R3, TagStep t₁ t₂ v

  have tag_step_inter : ∀ {t₁ t₂ : Tag} {v : R3},
      ValidTag t₁ → ValidTag t₂ → TagStep t₁ t₂ v → tagSeg t₁ ∩ tagSeg t₂ ⊆ {v} := by
    intro t₁ t₂ v hv₁ hv₂ hStep
    rcases t₁ with s₁ | s₁ | ⟨j₁, d₁⟩ | ⟨j'₁, a₁⟩ <;>
      rcases t₂ with s₂ | s₂ | ⟨j₂, d₂⟩ | ⟨j'₂, a₂⟩ <;>
      try exact False.elim hStep
    · rcases hStep with ⟨rfl, _, rfl⟩
      exact (hStarSimple.1 s₁).2.2
    · rcases hStep with ⟨rfl, hs, rfl⟩
      have h := (hStarSimple.2.2.1 s₁ j'₂ 0 hv₂).2
      dsimp only at h
      rw [if_pos ⟨rfl, hs⟩] at h
      exact h
    · rcases hStep with ⟨rfl, _, rfl⟩
      dsimp only [tagSeg]
      rw [Set.inter_comm]
      exact (hStarSimple.1 s₁).2.2
    · rcases hStep with ⟨rfl, hs, rfl⟩
      dsimp only [tagSeg]
      rw [Set.inter_comm]
      have h := (hExtVsLegs.1 j₂ 0 hv₂ s₁).2
      rw [if_pos ⟨rfl, hs⟩] at h
      exact h
    · rcases hStep with ⟨hd, hs, rfl⟩
      have h := (hExtVsLegs.1 j₁ d₁ hv₁ s₂).2
      have hnot1 : ¬ (d₁ = 0 ∧ s₂.val = 2 * j₁.val + 1) := by omega
      rw [if_neg hnot1, if_pos ⟨hd, hs⟩] at h
      exact h
    · rcases hStep with ⟨rfl, rfl, hd2, rfl⟩
      exact (hExtSimple j₁).2.1 d₁ hd2
    · rcases hStep with ⟨ha, hs, rfl⟩
      dsimp only [tagSeg]
      rw [Set.inter_comm]
      have h := (hStarSimple.2.2.1 s₂ j'₁ a₁ hv₁).2
      dsimp only at h
      have hnot1 : ¬ (a₁ = 0 ∧ s₂.val = 2 * (inOf j'₁).val) := by omega
      rw [if_neg hnot1, if_pos ⟨ha, hs⟩] at h
      exact h
    · rcases hStep with ⟨rfl, rfl, ha2, rfl⟩
      exact (hStarSimple.2.2.2.1 j'₁).2.1 a₁ ha2

  have disj_inner_outer : ∀ (s₁ s₂ : Fin (2 * k)),
      ¬ TagAdj (tInner s₁) (tOuter s₂) →
      ¬ TagAdj (tOuter s₂) (tInner s₁) →
      Disjoint (tagSeg (tInner s₁)) (tagSeg (tOuter s₂)) := by
    intro s₁ s₂ h12 h21
    have hne : s₁ ≠ s₂ := by
      rintro rfl
      by_cases hodd : s₁.val % 2 = 1
      · exact h12 ⟨W_pt s₁, rfl, hodd, rfl⟩
      · have heven : s₁.val % 2 = 0 := by omega
        exact h21 ⟨W_pt s₁, rfl, heven, rfl⟩
    exact (hStarSimple.2.1 s₁ s₂ hne).2.1

  have disj_outer_ext : ∀ (s : Fin (2 * k)) (j : Fin k) (d : ℕ),
      d + 1 < (extPts j).length →
      ¬ TagAdj (tOuter s) (tExt j d) →
      ¬ TagAdj (tExt j d) (tOuter s) →
      Disjoint (tagSeg (tOuter s)) (tagSeg (tExt j d)) := by
    intro s j d hd h12 h21
    have h := (hExtVsLegs.1 j d hd s).2
    have hn1 : ¬ (d = 0 ∧ s.val = 2 * j.val + 1) :=
      fun ⟨h0, hs⟩ => h12 ⟨Q_star s, h0, hs, rfl⟩
    have hn2 : ¬ (d + 2 = (extPts j).length ∧ s.val = 2 * (nextIn j).val) :=
      fun ⟨hd2, hs⟩ => h21 ⟨Q_star s, hd2, hs, rfl⟩
    rw [if_neg hn1, if_neg hn2] at h
    exact h.symm

  have disj_inner_chord : ∀ (s : Fin (2 * k)) (j' : Fin k) (a : ℕ),
      a + 1 < (chordChain j').length →
      ¬ TagAdj (tInner s) (tChord j' a) →
      ¬ TagAdj (tChord j' a) (tInner s) →
      Disjoint (tagSeg (tInner s)) (tagSeg (tChord j' a)) := by
    intro s j' a ha h12 h21
    have h := (hStarSimple.2.2.1 s j' a ha).2
    dsimp only at h
    have hn1 : ¬ (a = 0 ∧ s.val = 2 * (inOf j').val) :=
      fun ⟨ha0, hs⟩ => h12 ⟨Z_pt s, ha0, hs, rfl⟩
    have hn2 : ¬ (a = (chFn j').length ∧ s.val = 2 * j'.val + 1) :=
      fun ⟨ham, hs⟩ => h21 ⟨Z_pt s, ham, hs, rfl⟩
    rw [if_neg hn1, if_neg hn2] at h
    exact h

  have tag_disjoint : ∀ {t₁ t₂ : Tag},
      ValidTag t₁ → ValidTag t₂ → t₁ ≠ t₂ →
      ¬ TagAdj t₁ t₂ → ¬ TagAdj t₂ t₁ →
      Disjoint (tagSeg t₁) (tagSeg t₂) := by
    intro t₁ t₂ hv₁ hv₂ hne h12 h21
    rcases t₁ with s₁ | s₁ | ⟨j₁, d₁⟩ | ⟨j'₁, a₁⟩ <;>
      rcases t₂ with s₂ | s₂ | ⟨j₂, d₂⟩ | ⟨j'₂, a₂⟩
    · have hs : s₁ ≠ s₂ := fun h => hne (congrArg Sum.inl h)
      exact (hStarSimple.2.1 s₁ s₂ hs).1
    · exact disj_inner_outer s₁ s₂ h12 h21
    · exact ((hExtVsLegs.1 j₂ d₂ hv₂ s₁).1).symm
    · exact disj_inner_chord s₁ j'₂ a₂ hv₂ h12 h21
    · exact (disj_inner_outer s₂ s₁ h21 h12).symm
    · have hs : s₁ ≠ s₂ := fun h => hne (by simp [h])
      exact (hStarSimple.2.1 s₁ s₂ hs).2.2
    · exact disj_outer_ext s₁ j₂ d₂ hv₂ h12 h21
    · exact (hStarSimple.2.2.1 s₁ j'₂ a₂ hv₂).1
    · exact (hExtVsLegs.1 j₁ d₁ hv₁ s₂).1
    · exact (disj_outer_ext s₂ j₁ d₁ hv₁ h21 h12).symm
    · by_cases hj : j₁ = j₂
      · subst hj
        have hd_ne : d₁ ≠ d₂ := fun h => hne (by simp [h])
        have hd_succ1 : d₂ ≠ d₁ + 1 := by
          intro h
          subst h
          exact h12 ⟨(extPts j₁).getD (d₁ + 1) 0, rfl, rfl, hv₂, rfl⟩
        have hd_succ2 : d₁ ≠ d₂ + 1 := by
          intro h
          subst h
          exact h21 ⟨(extPts j₁).getD (d₂ + 1) 0, rfl, rfl, hv₁, rfl⟩
        by_cases hlt : d₁ < d₂
        · exact (hExtSimple j₁).2.2 d₁ d₂ (by omega) hv₂
        · exact ((hExtSimple j₁).2.2 d₂ d₁ (by omega) hv₁).symm
      · exact hExtPairDisj j₁ j₂ hj d₁ d₂ hv₁ hv₂
    · exact hExtVsChords.1 j₁ j'₂ d₁ a₂ hv₁ hv₂
    · exact (disj_inner_chord s₂ j'₁ a₁ hv₁ h21 h12).symm
    · exact ((hStarSimple.2.2.1 s₂ j'₁ a₁ hv₁).1).symm
    · exact (hExtVsChords.1 j₂ j'₁ d₂ a₁ hv₂ hv₁).symm
    · by_cases hj' : j'₁ = j'₂
      · subst hj'
        have ha_ne : a₁ ≠ a₂ := fun h => hne (by simp [h])
        have ha_succ1 : a₂ ≠ a₁ + 1 := by
          intro h
          subst h
          exact h12 ⟨(chordChain j'₁).getD (a₁ + 1) 0, rfl, rfl, hv₂, rfl⟩
        have ha_succ2 : a₁ ≠ a₂ + 1 := by
          intro h
          subst h
          exact h21 ⟨(chordChain j'₁).getD (a₂ + 1) 0, rfl, rfl, hv₁, rfl⟩
        by_cases hlt : a₁ < a₂
        · exact (hStarSimple.2.2.2.1 j'₁).2.2 a₁ a₂ (by omega) hv₂
        · exact ((hStarSimple.2.2.2.1 j'₁).2.2 a₂ a₁ (by omega) hv₁).symm
      · exact hStarSimple.2.2.2.2 j'₁ j'₂ hj' a₁ a₂ hv₁ hv₂

  have bg_vs_tag_disjoint : ∀ (b : ℕ), b < bgBase.length →
      ∀ (d : ℕ), d < (bgBase.getD b []).length →
      ∀ {t : Tag}, ValidTag t →
      let P := bgBase.getD b []
      Disjoint (segment ℝ (P.getD d 0) (P.getD ((d + 1) % P.length) 0)) (tagSeg t) := by
    intro b hb d hd t hvt
    rcases t with s | s | ⟨j, d₁⟩ | ⟨j', a⟩
    · exact (hExtVsLegs.2 b hb d hd s).1
    · exact (hExtVsLegs.2 b hb d hd s).2
    · exact (hBgSimple.2.2 j d₁ hvt b hb d hd).symm
    · exact hExtVsChords.2 b hb d hd j' a hvt

  
  have uncurl_len : ∀ j : Fin k, (uncurlStrand j).length = (extPts j).length + 4 := by
    intro j
    simp only [uncurlStrand, List.length_append, List.length_cons, List.length_nil]
    omega

  have uncurl_get_0 : ∀ j : Fin k,
      (uncurlStrand j).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    let A₁ : List R3 := [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩]
    let A₃ : List R3 := [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    change ((A₁ ++ extPts j) ++ A₃).getD 0 0 = _
    have h1 : 0 < (A₁ ++ extPts j).length := by simp [A₁]
    have h2 : 0 < A₁.length := by simp [A₁]
    rw [getD_append_left (A₁ ++ extPts j) A₃ 0 0 h1, getD_append_left A₁ (extPts j) 0 0 h2]
    rfl

  have uncurl_get_1 : ∀ j : Fin k,
      (uncurlStrand j).getD 1 0 = W_pt ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    let A₁ : List R3 := [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩]
    let A₃ : List R3 := [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    change ((A₁ ++ extPts j) ++ A₃).getD 1 0 = _
    have h1 : 1 < (A₁ ++ extPts j).length := by simp [A₁]
    have h2 : 1 < A₁.length := by simp [A₁]
    rw [getD_append_left (A₁ ++ extPts j) A₃ 0 1 h1, getD_append_left A₁ (extPts j) 0 1 h2]
    rfl

  have uncurl_get_ext : ∀ (j : Fin k) (d : ℕ), d < (extPts j).length →
      (uncurlStrand j).getD (2 + d) 0 = (extPts j).getD d 0 := by
    intro j d hd
    let A₁ : List R3 := [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩]
    let A₃ : List R3 := [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    change ((A₁ ++ extPts j) ++ A₃).getD (2 + d) 0 = _
    have h1 : 2 + d < (A₁ ++ extPts j).length := by simp [A₁]; omega
    rw [getD_append_left (A₁ ++ extPts j) A₃ 0 (2 + d) h1]
    exact getD_append_add A₁ (extPts j) 0 d hd

  have uncurl_get_Le2 : ∀ j : Fin k,
      (uncurlStrand j).getD ((extPts j).length + 2) 0 =
        W_pt ⟨2 * (nextIn j).val, by omega⟩ := by
    intro j
    let pre : List R3 :=
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++ extPts j
    let suf : List R3 :=
      [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    have hlen : pre.length = (extPts j).length + 2 := by
      simp only [pre, List.length_append, List.length_cons, List.length_nil]
      omega
    change (pre ++ suf).getD ((extPts j).length + 2) 0 = _
    have hidx : (extPts j).length + 2 = pre.length + 0 := by omega
    have hsuf : 0 < suf.length := by simp [suf]
    rw [hidx, getD_append_add pre suf 0 0 hsuf]
    rfl

  have uncurl_get_Le3 : ∀ j : Fin k,
      (uncurlStrand j).getD ((extPts j).length + 3) 0 =
        Z_pt ⟨2 * (nextIn j).val, by omega⟩ := by
    intro j
    let pre : List R3 :=
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++ extPts j
    let suf : List R3 :=
      [W_pt ⟨2 * (nextIn j).val, by omega⟩, Z_pt ⟨2 * (nextIn j).val, by omega⟩]
    have hlen : pre.length = (extPts j).length + 2 := by
      simp only [pre, List.length_append, List.length_cons, List.length_nil]
      omega
    change (pre ++ suf).getD ((extPts j).length + 3) 0 = _
    have hidx : (extPts j).length + 3 = pre.length + 1 := by omega
    have hsuf : 1 < suf.length := by simp [suf]
    rw [hidx, getD_append_add pre suf 0 1 hsuf]
    rfl

  have chordChain_len : ∀ j' : Fin k, (chordChain j').length = (chFn j').length + 2 := by
    intro j'
    simp only [chordChain, List.length_append, List.length_cons, List.length_nil]
    omega

  have chordChain_get_0 : ∀ j' : Fin k,
      (chordChain j').getD 0 0 = Z_pt ⟨2 * (inOf j').val, by omega⟩ := by
    intro j'
    let C₁ : List R3 := [Z_pt ⟨2 * (inOf j').val, by omega⟩]
    let C₃ : List R3 := [Z_pt ⟨2 * j'.val + 1, by omega⟩]
    change ((C₁ ++ chFn j') ++ C₃).getD 0 0 = _
    have h1 : 0 < (C₁ ++ chFn j').length := by simp [C₁]
    have h2 : 0 < C₁.length := by simp [C₁]
    rw [getD_append_left (C₁ ++ chFn j') C₃ 0 0 h1, getD_append_left C₁ (chFn j') 0 0 h2]
    rfl

  have chordChain_get_mid : ∀ (j' : Fin k) (b : ℕ), b < (chFn j').length →
      (chordChain j').getD (b + 1) 0 = (chFn j').getD b 0 := by
    intro j' b hb
    let C₁ : List R3 := [Z_pt ⟨2 * (inOf j').val, by omega⟩]
    let C₃ : List R3 := [Z_pt ⟨2 * j'.val + 1, by omega⟩]
    change ((C₁ ++ chFn j') ++ C₃).getD (b + 1) 0 = _
    have h1 : b + 1 < (C₁ ++ chFn j').length := by simp [C₁]; omega
    rw [getD_append_left (C₁ ++ chFn j') C₃ 0 (b + 1) h1]
    have h2 : b + 1 = C₁.length + b := by simp [C₁]; omega
    rw [h2]
    exact getD_append_add C₁ (chFn j') 0 b hb

  have chordChain_get_last : ∀ j' : Fin k,
      (chordChain j').getD ((chFn j').length + 1) 0 = Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
    intro j'
    let pre : List R3 := [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j'
    let suf : List R3 := [Z_pt ⟨2 * j'.val + 1, by omega⟩]
    have hlen : pre.length = (chFn j').length + 1 := by
      simp only [pre, List.length_append, List.length_cons, List.length_nil]
      omega
    change (pre ++ suf).getD ((chFn j').length + 1) 0 = _
    have hidx : (chFn j').length + 1 = pre.length + 0 := by omega
    have hsuf : 0 < suf.length := by simp [suf]
    rw [hidx, getD_append_add pre suf 0 0 hsuf]
    rfl

  let B : Fin orbs.length → ℕ → List R3 := fun c idx =>
    let L := orbs[c.val]'c.isLt
    uncurlStrand (L.getD idx j0) ++ chFn (L.getD ((idx + 1) % L.length) j0)

  have B_len : ∀ (c : Fin orbs.length) (idx : ℕ),
      (B c idx).length =
        (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 4 +
        (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).length := by
    intro c idx
    dsimp only [B]
    rw [List.length_append, uncurl_len]

  have B_len_ge7 : ∀ (c : Fin orbs.length) (idx : ℕ), 7 ≤ (B c idx).length := by
    intro c idx
    have h1 := (hExtEndpoints ((orbs[c.val]'c.isLt).getD idx j0)).1
    have h2 := hChLen ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)
    have hlen := B_len c idx
    omega

  have B_get_uncurl : ∀ (c : Fin orbs.length) (idx m : ℕ),
      m < (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 4 →
      (B c idx).getD m 0 = (uncurlStrand ((orbs[c.val]'c.isLt).getD idx j0)).getD m 0 := by
    intro c idx m hm
    dsimp only [B]
    have hm' : m < (uncurlStrand ((orbs[c.val]'c.isLt).getD idx j0)).length := by
      rw [uncurl_len]; exact hm
    exact getD_append_left _ _ 0 m hm'

  have B_get_ch : ∀ (c : Fin orbs.length) (idx b : ℕ),
      b < (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).length →
      (B c idx).getD ((extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 4 + b) 0 =
        (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).getD b 0 := by
    intro c idx b hb
    dsimp only [B]
    rw [← uncurl_len ((orbs[c.val]'c.isLt).getD idx j0)]
    exact getD_append_add
      (uncurlStrand ((orbs[c.val]'c.isLt).getD idx j0))
      (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0))
      0 b hb

  let slotTag : Fin orbs.length → ℕ → ℕ → Tag := fun c idx loc =>
    let L := orbs[c.val]'c.isLt
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % L.length) j0
    let Le := (extPts j).length
    if loc = 0 then tInner ⟨2 * j.val + 1, by omega⟩
    else if loc = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
    else if loc ≤ Le then tExt j (loc - 2)
    else if loc = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
    else if loc = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
    else tChord j' (loc - (Le + 3))

  have slot_props : ∀ (c : Fin orbs.length) (idx loc : ℕ),
      idx < (orbs[c.val]'c.isLt).length →
      loc < (B c idx).length →
      ValidTag (slotTag c idx loc) ∧
      (B c idx).getD loc 0 ≠
        (B c (nextIdx (B c) (orbs[c.val]'c.isLt).length idx loc)).getD
          (nextLoc (B c) idx loc) 0 ∧
      segment ℝ ((B c idx).getD loc 0)
        ((B c (nextIdx (B c) (orbs[c.val]'c.isLt).length idx loc)).getD
          (nextLoc (B c) idx loc) 0) = tagSeg (slotTag c idx loc) ∧
      TagStep (slotTag c idx loc)
        (slotTag c (nextIdx (B c) (orbs[c.val]'c.isLt).length idx loc)
          (nextLoc (B c) idx loc))
        ((B c (nextIdx (B c) (orbs[c.val]'c.isLt).length idx loc)).getD
          (nextLoc (B c) idx loc) 0) := by
    intro c idx loc hidx hloc
    let L := orbs[c.val]'c.isLt
    let r := L.length
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % r) j0
    let Le := (extPts j).length
    let mc := (chFn j').length
    have hr_eq : r = (orbs[c.val]'c.isLt).length := rfl
    have hLe_eq : Le = (extPts j).length := rfl
    have hLe_raw : Le = (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length := rfl
    have hmc_eq : mc = (chFn j').length := rfl
    have hmc_raw : mc = (chFn ((orbs[c.val]'c.isLt).getD
      ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).length := rfl
    have slotTag_eq : ∀ m : ℕ, slotTag c idx m =
        if m = 0 then tInner ⟨2 * j.val + 1, by omega⟩
        else if m = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
        else if m ≤ Le then tExt j (m - 2)
        else if m = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
        else if m = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
        else tChord j' (m - (Le + 3)) := fun _ => rfl
    have nextIdx_eq : ∀ m : ℕ, nextIdx (B c) r idx m =
        if m + 1 < (B c idx).length then idx else (idx + 1) % r := fun _ => rfl
    have nextLoc_eq : ∀ m : ℕ, nextLoc (B c) idx m =
        if m + 1 < (B c idx).length then m + 1 else 0 := fun _ => rfl
    have hOrb := hOrbs L (List.getElem_mem c.isLt)
    have hr : 1 ≤ r := hOrb.1
    have hTrans : inOf j' = nextIn j := hOrb.2.2 idx hidx
    have hExtE := hExtEndpoints j
    have hLe2 : 2 ≤ Le := hExtE.1
    have hmc1 : 1 ≤ mc := hChLen j'
    have hB_eq : (B c idx).length = Le + 4 + mc := B_len c idx
    have hloc_bound : loc < Le + 4 + mc := by omega
    change ValidTag (slotTag c idx loc) ∧
      (B c idx).getD loc 0 ≠ (B c (nextIdx (B c) r idx loc)).getD (nextLoc (B c) idx loc) 0 ∧
      segment ℝ ((B c idx).getD loc 0)
        ((B c (nextIdx (B c) r idx loc)).getD (nextLoc (B c) idx loc) 0) =
        tagSeg (slotTag c idx loc) ∧
      TagStep (slotTag c idx loc)
        (slotTag c (nextIdx (B c) r idx loc) (nextLoc (B c) idx loc))
        ((B c (nextIdx (B c) r idx loc)).getD (nextLoc (B c) idx loc) 0)
    by_cases h0 : loc = 0
    · rw [h0]
      have hnI : nextIdx (B c) r idx 0 = idx := by rw [nextIdx_eq, if_pos (by omega)]
      have hnL : nextLoc (B c) idx 0 = 1 := by rw [nextLoc_eq, if_pos (by omega)]
      have ht1 : slotTag c idx 0 = tInner ⟨2 * j.val + 1, by omega⟩ := by
        rw [slotTag_eq, if_pos rfl]
      have ht2 : slotTag c idx 1 = tOuter ⟨2 * j.val + 1, by omega⟩ := by
        rw [slotTag_eq, if_neg (by omega), if_pos rfl]
      have hu : (B c idx).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ := by
        rw [B_get_uncurl c idx 0 (by omega)]
        exact uncurl_get_0 j
      have hw : (B c idx).getD 1 0 = W_pt ⟨2 * j.val + 1, by omega⟩ := by
        rw [B_get_uncurl c idx 1 (by omega)]
        exact uncurl_get_1 j
      rw [hnI, hnL, ht1, ht2, hu, hw]
      exact ⟨trivial, (hStarSimple.1 _).1, rfl, rfl, by dsimp only; omega, rfl⟩
    · by_cases h1 : loc = 1
      · rw [h1]
        have hnI : nextIdx (B c) r idx 1 = idx := by rw [nextIdx_eq, if_pos (by omega)]
        have hnL : nextLoc (B c) idx 1 = 2 := by rw [nextLoc_eq, if_pos (by omega)]
        have ht1 : slotTag c idx 1 = tOuter ⟨2 * j.val + 1, by omega⟩ := by
          rw [slotTag_eq, if_neg (by omega), if_pos rfl]
        have ht2 : slotTag c idx 2 = tExt j 0 := by
          rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_pos hLe2]
        have hu : (B c idx).getD 1 0 = W_pt ⟨2 * j.val + 1, by omega⟩ := by
          rw [B_get_uncurl c idx 1 (by omega)]
          exact uncurl_get_1 j
        have hw0 : (B c idx).getD 2 0 = (extPts j).getD 0 0 := by
          rw [B_get_uncurl c idx 2 (by omega)]
          exact uncurl_get_ext j 0 (by omega)
        have hw : (B c idx).getD 2 0 = Q_star ⟨2 * j.val + 1, by omega⟩ :=
          hw0.trans hExtE.2.1
        rw [hnI, hnL, ht1, ht2, hu, hw]
        exact ⟨trivial, (hStarSimple.1 _).2.1, rfl, rfl, rfl, rfl⟩
      · by_cases hLe : loc ≤ Le
        · let d := loc - 2
          have hd_def : d = loc - 2 := rfl
          have hd_eq : loc = 2 + d := by omega
          have hd1_lt : d + 1 < (extPts j).length := by omega
          have hnI : nextIdx (B c) r idx loc = idx := by rw [nextIdx_eq, if_pos (by omega)]
          have hnL : nextLoc (B c) idx loc = loc + 1 := by rw [nextLoc_eq, if_pos (by omega)]
          have ht1 : slotTag c idx loc = tExt j d := by
            rw [slotTag_eq, if_neg h0, if_neg h1, if_pos hLe]
          have hu : (B c idx).getD loc 0 = (extPts j).getD d 0 := by
            rw [B_get_uncurl c idx loc (by omega), hd_eq]
            exact uncurl_get_ext j d (by omega)
          have hw : (B c idx).getD (loc + 1) 0 = (extPts j).getD (d + 1) 0 := by
            rw [B_get_uncurl c idx (loc + 1) (by omega)]
            have hloc1 : loc + 1 = 2 + (d + 1) := by omega
            rw [hloc1]
            exact uncurl_get_ext j (d + 1) hd1_lt
          rw [hnI, hnL, ht1, hu, hw]
          refine ⟨hd1_lt, (hExtSimple j).1 d hd1_lt, rfl, ?_⟩
          by_cases hltLe : loc < Le
          · have ht2 : slotTag c idx (loc + 1) = tExt j (d + 1) := by
              rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              congr 1; omega
            rw [ht2]
            exact ⟨rfl, rfl, by omega, rfl⟩
          · have ht2 : slotTag c idx (loc + 1) = tOuter ⟨2 * (nextIn j).val, by omega⟩ := by
              rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos (by omega)]
            rw [ht2]
            refine ⟨by omega, rfl, ?_⟩
            have hd1_last : d + 1 = (extPts j).length - 1 := by omega
            rw [hd1_last]
            exact hExtE.2.2
        · by_cases hLe1 : loc = Le + 1
          · have hnI : nextIdx (B c) r idx loc = idx := by rw [nextIdx_eq, if_pos (by omega)]
            have hnL : nextLoc (B c) idx loc = Le + 2 := by
              rw [nextLoc_eq, if_pos (by omega)]; omega
            have ht1 : slotTag c idx loc = tOuter ⟨2 * (nextIn j).val, by omega⟩ := by
              rw [slotTag_eq, if_neg h0, if_neg h1, if_neg hLe, if_pos hLe1]
            have ht2 : slotTag c idx (Le + 2) = tInner ⟨2 * (nextIn j).val, by omega⟩ := by
              rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos rfl]
            have hu : (B c idx).getD loc 0 = Q_star ⟨2 * (nextIn j).val, by omega⟩ := by
              rw [hLe1, B_get_uncurl c idx (Le + 1) (by omega)]
              have hidx_ext : Le + 1 = 2 + (Le - 1) := by omega
              rw [hidx_ext, uncurl_get_ext j (Le - 1) (by omega)]
              exact hExtE.2.2
            have hw : (B c idx).getD (Le + 2) 0 = W_pt ⟨2 * (nextIn j).val, by omega⟩ := by
              rw [B_get_uncurl c idx (Le + 2) (by omega)]
              exact uncurl_get_Le2 j
            rw [hnI, hnL, ht1, ht2, hu, hw]
            exact ⟨trivial, ((hStarSimple.1 _).2.1).symm, segment_symm ℝ _ _,
              rfl, by dsimp only; omega, rfl⟩
          · by_cases hLe2_eq : loc = Le + 2
            · have hnI : nextIdx (B c) r idx loc = idx := by rw [nextIdx_eq, if_pos (by omega)]
              have hnL : nextLoc (B c) idx loc = Le + 3 := by
                rw [nextLoc_eq, if_pos (by omega)]; omega
              have ht1 : slotTag c idx loc = tInner ⟨2 * (nextIn j).val, by omega⟩ := by
                rw [slotTag_eq, if_neg h0, if_neg h1, if_neg hLe, if_neg hLe1, if_pos hLe2_eq]
              have ht2 : slotTag c idx (Le + 3) = tChord j' 0 := by
                rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega)]
                congr 1; omega
              have hu : (B c idx).getD loc 0 = W_pt ⟨2 * (nextIn j).val, by omega⟩ := by
                rw [hLe2_eq, B_get_uncurl c idx (Le + 2) (by omega)]
                exact uncurl_get_Le2 j
              have hw : (B c idx).getD (Le + 3) 0 = Z_pt ⟨2 * (nextIn j).val, by omega⟩ := by
                rw [B_get_uncurl c idx (Le + 3) (by omega)]
                exact uncurl_get_Le3 j
              rw [hnI, hnL, ht1, ht2, hu, hw]
              refine ⟨trivial, ((hStarSimple.1 _).1).symm, segment_symm ℝ _ _,
                rfl, ?_, rfl⟩
              dsimp only
              rw [hTrans]
            · 
              have hge : Le + 3 ≤ loc := by omega
              let a := loc - (Le + 3)
              have ha_def : a = loc - (Le + 3) := rfl
              have ha_le : a ≤ mc := by omega
              have ha1_lt : a + 1 < (chordChain j').length := by
                rw [chordChain_len]; omega
              have ht1 : slotTag c idx loc = tChord j' a := by
                rw [slotTag_eq, if_neg h0, if_neg h1, if_neg hLe, if_neg hLe1, if_neg hLe2_eq]
              have hu : (B c idx).getD loc 0 = (chordChain j').getD a 0 := by
                by_cases ha0 : a = 0
                · have hloc_eq : loc = Le + 3 := by omega
                  rw [hloc_eq, ha0, B_get_uncurl c idx (Le + 3) (by omega),
                    uncurl_get_Le3 j, chordChain_get_0 j']
                  exact congrArg Z_pt (Fin.ext (by dsimp only; rw [hTrans]))
                · have ha_sub : a - 1 < mc := by omega
                  have hloc_eq : loc = Le + 4 + (a - 1) := by omega
                  have hmid : (chordChain j').getD a 0 = (chFn j').getD (a - 1) 0 := by
                    have ha_eq : a = (a - 1) + 1 := by omega
                    rw [ha_eq]
                    exact chordChain_get_mid j' (a - 1) ha_sub
                  rw [hloc_eq, B_get_ch c idx (a - 1) ha_sub, hmid]
              by_cases ha_lt : a < mc
              · have hnI : nextIdx (B c) r idx loc = idx := by rw [nextIdx_eq, if_pos (by omega)]
                have hnL : nextLoc (B c) idx loc = Le + 4 + a := by
                  rw [nextLoc_eq, if_pos (by omega)]; omega
                have ht2 : slotTag c idx (Le + 4 + a) = tChord j' (a + 1) := by
                  rw [slotTag_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_neg (by omega)]
                  congr 1; omega
                have hw : (B c idx).getD (Le + 4 + a) 0 = (chordChain j').getD (a + 1) 0 := by
                  rw [B_get_ch c idx a ha_lt, chordChain_get_mid j' a ha_lt]
                rw [hnI, hnL, ht1, ht2, hu, hw]
                exact ⟨ha1_lt, (hStarSimple.2.2.2.1 j').1 a ha1_lt, rfl,
                  rfl, rfl, by rw [chordChain_len]; omega, rfl⟩
              · have ha_eq_mc : a = mc := by omega
                have hnI : nextIdx (B c) r idx loc = (idx + 1) % r := by
                  rw [nextIdx_eq, if_neg (by omega)]
                have hnL : nextLoc (B c) idx loc = 0 := by
                  rw [nextLoc_eq, if_neg (by omega)]
                have ht2 : slotTag c ((idx + 1) % r) 0 = tInner ⟨2 * j'.val + 1, by omega⟩ := by
                  dsimp only [slotTag]
                  exact if_pos rfl
                have hw_raw : (B c ((idx + 1) % r)).getD 0 0 =
                    Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
                  have h0_lt : 0 < (extPts ((orbs[c.val]'c.isLt).getD
                      ((idx + 1) % r) j0)).length + 4 := by omega
                  rw [B_get_uncurl c ((idx + 1) % r) 0 h0_lt]
                  exact uncurl_get_0 j'
                have hw_ch : (chordChain j').getD (a + 1) 0 =
                    Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
                  rw [ha_eq_mc]
                  exact chordChain_get_last j'
                rw [hnI, hnL, ht1, ht2, hu, hw_raw]
                refine ⟨ha1_lt, ?_, ?_, ha_eq_mc, rfl, rfl⟩
                · rw [← hw_ch]
                  exact (hStarSimple.2.2.2.1 j').1 a ha1_lt
                · dsimp only [tagSeg, tChord]
                  rw [hw_ch]

  
  have inv_tInner : ∀ (c : Fin orbs.length) (idx loc : ℕ) (s : Fin (2 * k)),
      slotTag c idx loc = tInner s →
      (loc = 0 ∧ s.val = 2 * ((orbs[c.val]'c.isLt).getD idx j0).val + 1) ∨
      (loc = (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 2 ∧
        s.val = 2 * (nextIn ((orbs[c.val]'c.isLt).getD idx j0)).val) := by
    intro c idx loc s h
    let L := orbs[c.val]'c.isLt
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % L.length) j0
    let Le := (extPts j).length
    have h_eq : slotTag c idx loc =
        if loc = 0 then tInner ⟨2 * j.val + 1, by omega⟩
        else if loc = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
        else if loc ≤ Le then tExt j (loc - 2)
        else if loc = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
        else if loc = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
        else tChord j' (loc - (Le + 3)) := rfl
    rw [h_eq] at h
    by_cases h0 : loc = 0
    · rw [if_pos h0] at h
      dsimp only [tInner] at h
      injection h with hs
      exact Or.inl ⟨h0, by rw [← hs]⟩
    · rw [if_neg h0] at h
      by_cases h1 : loc = 1
      · rw [if_pos h1] at h; dsimp only [tInner, tOuter] at h; nomatch h
      · rw [if_neg h1] at h
        by_cases hLe : loc ≤ Le
        · rw [if_pos hLe] at h; dsimp only [tInner, tExt] at h; nomatch h
        · rw [if_neg hLe] at h
          by_cases hLe1 : loc = Le + 1
          · rw [if_pos hLe1] at h; dsimp only [tInner, tOuter] at h; nomatch h
          · rw [if_neg hLe1] at h
            by_cases hLe2 : loc = Le + 2
            · rw [if_pos hLe2] at h
              dsimp only [tInner] at h
              injection h with hs
              exact Or.inr ⟨hLe2, by rw [← hs]⟩
            · rw [if_neg hLe2] at h; dsimp only [tInner, tChord] at h; nomatch h

  have inv_tOuter : ∀ (c : Fin orbs.length) (idx loc : ℕ) (s : Fin (2 * k)),
      slotTag c idx loc = tOuter s →
      (loc = 1 ∧ s.val = 2 * ((orbs[c.val]'c.isLt).getD idx j0).val + 1) ∨
      (loc = (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 1 ∧
        s.val = 2 * (nextIn ((orbs[c.val]'c.isLt).getD idx j0)).val) := by
    intro c idx loc s h
    let L := orbs[c.val]'c.isLt
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % L.length) j0
    let Le := (extPts j).length
    have h_eq : slotTag c idx loc =
        if loc = 0 then tInner ⟨2 * j.val + 1, by omega⟩
        else if loc = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
        else if loc ≤ Le then tExt j (loc - 2)
        else if loc = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
        else if loc = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
        else tChord j' (loc - (Le + 3)) := rfl
    rw [h_eq] at h
    by_cases h0 : loc = 0
    · rw [if_pos h0] at h; dsimp only [tInner, tOuter] at h; nomatch h
    · rw [if_neg h0] at h
      by_cases h1 : loc = 1
      · rw [if_pos h1] at h
        dsimp only [tOuter] at h
        injection h with h'; injection h' with hs
        exact Or.inl ⟨h1, by rw [← hs]⟩
      · rw [if_neg h1] at h
        by_cases hLe : loc ≤ Le
        · rw [if_pos hLe] at h; dsimp only [tExt, tOuter] at h; nomatch h
        · rw [if_neg hLe] at h
          by_cases hLe1 : loc = Le + 1
          · rw [if_pos hLe1] at h
            dsimp only [tOuter] at h
            injection h with h'; injection h' with hs
            exact Or.inr ⟨hLe1, by rw [← hs]⟩
          · rw [if_neg hLe1] at h
            by_cases hLe2 : loc = Le + 2
            · rw [if_pos hLe2] at h; dsimp only [tInner, tOuter] at h; nomatch h
            · rw [if_neg hLe2] at h; dsimp only [tChord, tOuter] at h; nomatch h

  have inv_tExt : ∀ (c : Fin orbs.length) (idx loc : ℕ) (j₀ : Fin k) (d₀ : ℕ),
      slotTag c idx loc = tExt j₀ d₀ →
      (orbs[c.val]'c.isLt).getD idx j0 = j₀ ∧
      2 ≤ loc ∧
      loc ≤ (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length ∧
      d₀ = loc - 2 := by
    intro c idx loc j₀ d₀ h
    let L := orbs[c.val]'c.isLt
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % L.length) j0
    let Le := (extPts j).length
    have h_eq : slotTag c idx loc =
        if loc = 0 then tInner ⟨2 * j.val + 1, by omega⟩
        else if loc = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
        else if loc ≤ Le then tExt j (loc - 2)
        else if loc = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
        else if loc = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
        else tChord j' (loc - (Le + 3)) := rfl
    rw [h_eq] at h
    by_cases h0 : loc = 0
    · rw [if_pos h0] at h; dsimp only [tInner, tExt] at h; nomatch h
    · rw [if_neg h0] at h
      by_cases h1 : loc = 1
      · rw [if_pos h1] at h; dsimp only [tOuter, tExt] at h; nomatch h
      · rw [if_neg h1] at h
        by_cases hLe : loc ≤ Le
        · rw [if_pos hLe] at h
          dsimp only [tExt] at h
          injection h with h1'; injection h1' with h2'; injection h2' with hp
          rcases Prod.mk.inj hp with ⟨hj, hd⟩
          exact ⟨hj, by omega, hLe, hd.symm⟩
        · rw [if_neg hLe] at h
          by_cases hLe1 : loc = Le + 1
          · rw [if_pos hLe1] at h; dsimp only [tOuter, tExt] at h; nomatch h
          · rw [if_neg hLe1] at h
            by_cases hLe2 : loc = Le + 2
            · rw [if_pos hLe2] at h; dsimp only [tInner, tExt] at h; nomatch h
            · rw [if_neg hLe2] at h; dsimp only [tChord, tExt] at h; nomatch h

  have inv_tChord : ∀ (c : Fin orbs.length) (idx loc : ℕ) (j'₀ : Fin k) (a₀ : ℕ),
      slotTag c idx loc = tChord j'₀ a₀ →
      (orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0 = j'₀ ∧
      (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 3 ≤ loc ∧
      a₀ = loc - ((extPts ((orbs[c.val]'c.isLt).getD idx j0)).length + 3) := by
    intro c idx loc j'₀ a₀ h
    let L := orbs[c.val]'c.isLt
    let j := L.getD idx j0
    let j' := L.getD ((idx + 1) % L.length) j0
    let Le := (extPts j).length
    have hLe_def : Le = (extPts ((orbs[c.val]'c.isLt).getD idx j0)).length := rfl
    have h_eq : slotTag c idx loc =
        if loc = 0 then tInner ⟨2 * j.val + 1, by omega⟩
        else if loc = 1 then tOuter ⟨2 * j.val + 1, by omega⟩
        else if loc ≤ Le then tExt j (loc - 2)
        else if loc = Le + 1 then tOuter ⟨2 * (nextIn j).val, by omega⟩
        else if loc = Le + 2 then tInner ⟨2 * (nextIn j).val, by omega⟩
        else tChord j' (loc - (Le + 3)) := rfl
    rw [h_eq] at h
    by_cases h0 : loc = 0
    · rw [if_pos h0] at h; dsimp only [tInner, tChord] at h; nomatch h
    · rw [if_neg h0] at h
      by_cases h1 : loc = 1
      · rw [if_pos h1] at h; dsimp only [tOuter, tChord] at h; nomatch h
      · rw [if_neg h1] at h
        by_cases hLe : loc ≤ Le
        · rw [if_pos hLe] at h; dsimp only [tExt, tChord] at h; nomatch h
        · rw [if_neg hLe] at h
          by_cases hLe1 : loc = Le + 1
          · rw [if_pos hLe1] at h; dsimp only [tOuter, tChord] at h; nomatch h
          · rw [if_neg hLe1] at h
            by_cases hLe2 : loc = Le + 2
            · rw [if_pos hLe2] at h; dsimp only [tInner, tChord] at h; nomatch h
            · rw [if_neg hLe2] at h
              dsimp only [tChord] at h
              injection h with h1'; injection h1' with h2'; injection h2' with hp
              rcases Prod.mk.inj hp with ⟨hj', ha⟩
              exact ⟨hj', by omega, ha.symm⟩

  have slot_tag_inj : ∀ (c₁ c₂ : Fin orbs.length) (idx₁ loc₁ idx₂ loc₂ : ℕ),
      idx₁ < (orbs[c₁.val]'c₁.isLt).length →
      idx₂ < (orbs[c₂.val]'c₂.isLt).length →
      slotTag c₁ idx₁ loc₁ = slotTag c₂ idx₂ loc₂ →
      c₁ = c₂ ∧ idx₁ = idx₂ ∧ loc₁ = loc₂ := by
    intro c₁ c₂ idx₁ loc₁ idx₂ loc₂ hidx₁ hidx₂ heq
    set t := slotTag c₁ idx₁ loc₁ with ht_def
    have ht₂ : slotTag c₂ idx₂ loc₂ = t := heq.symm
    rcases t with s | s | ⟨j₀, d₀⟩ | ⟨j'₀, a₀⟩
    · obtain ⟨hl₁, hs₁⟩ | ⟨hl₁, hs₁⟩ := inv_tInner c₁ idx₁ loc₁ s ht_def.symm <;>
        obtain ⟨hl₂, hs₂⟩ | ⟨hl₂, hs₂⟩ := inv_tInner c₂ idx₂ loc₂ s ht₂
      · have hj : (orbs[c₁.val]'c₁.isLt).getD idx₁ j0 =
            (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 := Fin.ext (by omega)
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ hj
        exact ⟨hc, hi, by omega⟩
      · omega
      · omega
      · have hnext : nextIn ((orbs[c₁.val]'c₁.isLt).getD idx₁ j0) =
            nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) := Fin.ext (by omega)
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (nextIn.injective hnext)
        subst hc; subst hi
        exact ⟨rfl, rfl, by omega⟩
    · obtain ⟨hl₁, hs₁⟩ | ⟨hl₁, hs₁⟩ := inv_tOuter c₁ idx₁ loc₁ s ht_def.symm <;>
        obtain ⟨hl₂, hs₂⟩ | ⟨hl₂, hs₂⟩ := inv_tOuter c₂ idx₂ loc₂ s ht₂
      · have hj : (orbs[c₁.val]'c₁.isLt).getD idx₁ j0 =
            (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 := Fin.ext (by omega)
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ hj
        exact ⟨hc, hi, by omega⟩
      · omega
      · omega
      · have hnext : nextIn ((orbs[c₁.val]'c₁.isLt).getD idx₁ j0) =
            nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) := Fin.ext (by omega)
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (nextIn.injective hnext)
        subst hc; subst hi
        exact ⟨rfl, rfl, by omega⟩
    · obtain ⟨hj₁, hge₁, _, hd₁⟩ := inv_tExt c₁ idx₁ loc₁ j₀ d₀ ht_def.symm
      obtain ⟨hj₂, hge₂, _, hd₂⟩ := inv_tExt c₂ idx₂ loc₂ j₀ d₀ ht₂
      obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj₁.trans hj₂.symm)
      exact ⟨hc, hi, by omega⟩
    · obtain ⟨hj'₁, hge₁, ha₁⟩ := inv_tChord c₁ idx₁ loc₁ j'₀ a₀ ht_def.symm
      obtain ⟨hj'₂, hge₂, ha₂⟩ := inv_tChord c₂ idx₂ loc₂ j'₀ a₀ ht₂
      obtain ⟨hc, hi⟩ := next_slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj'₁.trans hj'₂.symm)
      subst hc; subst hi
      exact ⟨rfl, rfl, by omega⟩

  have slot_step_reflect : ∀ (c₁ c₂ : Fin orbs.length) (idx₁ loc₁ idx₂ loc₂ : ℕ),
      idx₁ < (orbs[c₁.val]'c₁.isLt).length →
      loc₁ < (B c₁ idx₁).length →
      idx₂ < (orbs[c₂.val]'c₂.isLt).length →
      loc₂ < (B c₂ idx₂).length →
      TagAdj (slotTag c₁ idx₁ loc₁) (slotTag c₂ idx₂ loc₂) →
      c₁ = c₂ ∧
      idx₂ = nextIdx (B c₁) (orbs[c₁.val]'c₁.isLt).length idx₁ loc₁ ∧
      loc₂ = nextLoc (B c₁) idx₁ loc₁ := by
    intro c₁ c₂ idx₁ loc₁ idx₂ loc₂ hidx₁ hloc₁ hidx₂ hloc₂ ⟨v, hStep⟩
    set t₁ := slotTag c₁ idx₁ loc₁ with ht₁_def
    set t₂ := slotTag c₂ idx₂ loc₂ with ht₂_def
    have hB₁ := B_len c₁ idx₁
    have hB₂ := B_len c₂ idx₂
    have hge7₁ := B_len_ge7 c₁ idx₁
    rcases t₁ with s₁ | s₁ | ⟨j_t₁, d₁⟩ | ⟨j'_t₁, a₁⟩ <;>
      rcases t₂ with s₂ | s₂ | ⟨j_t₂, d₂⟩ | ⟨j'_t₂, a₂⟩ <;>
      try exact False.elim hStep
    · 
      rcases hStep with ⟨rfl, hodd, _⟩
      obtain ⟨hl₁, hs₁⟩ | ⟨_, hs₁⟩ := inv_tInner c₁ idx₁ loc₁ s₁ ht₁_def.symm
      · obtain ⟨hl₂, hs₂⟩ | ⟨_, hs₂⟩ := inv_tOuter c₂ idx₂ loc₂ s₁ ht₂_def.symm
        · have hj : (orbs[c₁.val]'c₁.isLt).getD idx₁ j0 =
              (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 := Fin.ext (by omega)
          obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ hj
          subst hc; subst hi; subst hl₁; subst hl₂
          exact ⟨rfl, by dsimp only [nextIdx]; rw [if_pos (by omega)],
            by dsimp only [nextLoc]; rw [if_pos (by omega)]⟩
        · omega
      · omega
    · 
      rcases hStep with ⟨rfl, hs, _⟩
      obtain ⟨_, hs₁⟩ | ⟨hl₁, hs₁⟩ := inv_tInner c₁ idx₁ loc₁ s₁ ht₁_def.symm
      · omega
      · obtain ⟨hj'₂, hge₂, ha₂⟩ := inv_tChord c₂ idx₂ loc₂ j'_t₂ 0 ht₂_def.symm
        have hloc₂_eq : loc₂ = (extPts ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0)).length + 3 := by
          omega
        have hTrans₂ := (hOrbs _ (List.getElem_mem c₂.isLt)).2.2 idx₂ hidx₂
        have hnext_eq : nextIn ((orbs[c₁.val]'c₁.isLt).getD idx₁ j0) =
            nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) := by
          apply Fin.ext
          have hin : inOf j'_t₂ = nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) := by
            rw [← hj'₂]; exact hTrans₂
          have hval : (inOf j'_t₂).val = (nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0)).val :=
            congrArg Fin.val hin
          omega
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (nextIn.injective hnext_eq)
        subst hc; subst hi
        have hch_pos := hChLen ((orbs[c₁.val]'c₁.isLt).getD
          ((idx₁ + 1) % (orbs[c₁.val]'c₁.isLt).length) j0)
        have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
        exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩
    · 
      rcases hStep with ⟨rfl, heven, _⟩
      obtain ⟨_, hs₁⟩ | ⟨hl₁, hs₁⟩ := inv_tOuter c₁ idx₁ loc₁ s₁ ht₁_def.symm
      · omega
      · obtain ⟨_, hs₂⟩ | ⟨hl₂, hs₂⟩ := inv_tInner c₂ idx₂ loc₂ s₁ ht₂_def.symm
        · omega
        · have hnext : nextIn ((orbs[c₁.val]'c₁.isLt).getD idx₁ j0) =
              nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) := Fin.ext (by omega)
          obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (nextIn.injective hnext)
          subst hc; subst hi
          have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
          exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩
    · 
      rcases hStep with ⟨rfl, hs, _⟩
      obtain ⟨hl₁, hs₁⟩ | ⟨_, hs₁⟩ := inv_tOuter c₁ idx₁ loc₁ s₁ ht₁_def.symm
      · obtain ⟨hj₂, hge₂, hle₂, hd₂⟩ := inv_tExt c₂ idx₂ loc₂ j_t₂ 0 ht₂_def.symm
        have hj₁ : (orbs[c₁.val]'c₁.isLt).getD idx₁ j0 = j_t₂ := Fin.ext (by omega)
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj₁.trans hj₂.symm)
        subst hc; subst hi
        have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
        exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩
      · omega
    · 
      rcases hStep with ⟨hd_end, hs, _⟩
      obtain ⟨hj₁, hge₁, hle₁, hd₁⟩ := inv_tExt c₁ idx₁ loc₁ j_t₁ d₁ ht₁_def.symm
      obtain ⟨_, hs₂⟩ | ⟨hl₂, hs₂⟩ := inv_tOuter c₂ idx₂ loc₂ s₂ ht₂_def.symm
      · omega
      · have hnext : nextIn ((orbs[c₂.val]'c₂.isLt).getD idx₂ j0) = nextIn j_t₁ :=
          Fin.ext (by omega)
        have hj₂ : (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 = j_t₁ := nextIn.injective hnext
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj₁.trans hj₂.symm)
        subst hc; subst hi
        subst hj₁
        have hloc₁_eq : loc₁ = (extPts ((orbs[c₁.val]'c₁.isLt).getD idx₁ j0)).length := by omega
        have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
        exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩
    · 
      rcases hStep with ⟨rfl, rfl, hd2_lt, _⟩
      obtain ⟨hj₁, hge₁, hle₁, hd₁⟩ := inv_tExt c₁ idx₁ loc₁ j_t₁ d₁ ht₁_def.symm
      obtain ⟨hj₂, hge₂, hle₂, hd₂⟩ := inv_tExt c₂ idx₂ loc₂ j_t₁ (d₁ + 1) ht₂_def.symm
      obtain ⟨hc, hi⟩ := slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj₁.trans hj₂.symm)
      subst hc; subst hi; subst hj₁
      have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
      exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩
    · 
      rcases hStep with ⟨ha_end, hs, _⟩
      obtain ⟨hj'₁, hge₁, ha₁⟩ := inv_tChord c₁ idx₁ loc₁ j'_t₁ a₁ ht₁_def.symm
      obtain ⟨hl₂, hs₂⟩ | ⟨_, hs₂⟩ := inv_tInner c₂ idx₂ loc₂ s₂ ht₂_def.symm
      · have hj₂ : (orbs[c₂.val]'c₂.isLt).getD idx₂ j0 = j'_t₁ := Fin.ext (by omega)
        have hr₁ : 1 ≤ (orbs[c₁.val]'c₁.isLt).length :=
          (hOrbs _ (List.getElem_mem c₁.isLt)).1
        obtain ⟨hc, hi⟩ := slot_unique c₁ c₂
          ((idx₁ + 1) % (orbs[c₁.val]'c₁.isLt).length) idx₂
          (Nat.mod_lt _ (by omega)) hidx₂ (hj'₁.trans hj₂.symm)
        subst hc
        have hloc₁_end : ¬ (loc₁ + 1 < (B c₁ idx₁).length) := by
          rw [← hj'₁] at ha_end
          omega
        exact ⟨rfl, by dsimp only [nextIdx]; rw [if_neg hloc₁_end]; exact hi.symm,
          by dsimp only [nextLoc]; rw [if_neg hloc₁_end]; exact hl₂⟩
      · omega
    · 
      rcases hStep with ⟨rfl, rfl, ha2_lt, _⟩
      obtain ⟨hj'₁, hge₁, ha₁⟩ := inv_tChord c₁ idx₁ loc₁ j'_t₁ a₁ ht₁_def.symm
      obtain ⟨hj'₂, hge₂, ha₂⟩ := inv_tChord c₂ idx₂ loc₂ j'_t₁ (a₁ + 1) ht₂_def.symm
      obtain ⟨hc, hi⟩ := next_slot_unique c₁ c₂ idx₁ idx₂ hidx₁ hidx₂ (hj'₁.trans hj'₂.symm)
      subst hc; subst hi
      rw [chordChain_len, ← hj'₁] at ha2_lt
      have hlt_len : loc₁ + 1 < (B c₁ idx₁).length := by omega
      exact ⟨rfl, (if_pos hlt_len).symm, by dsimp only [nextLoc]; rw [if_pos hlt_len]; omega⟩

  
  have orbit_len_ge7 : ∀ c : Fin orbs.length,
      7 ≤ (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).length := by
    intro c
    let r := (orbs[c.val]'c.isLt).length
    have hr : 1 ≤ r := (hOrbs _ (List.getElem_mem c.isLt)).1
    change 7 ≤ off (B c) r
    have hle := off_mono (B c) hr
    rw [off_succ, off_zero] at hle
    have h7 := B_len_ge7 c 0
    omega

  have orbit_edge_eq : ∀ (c : Fin orbs.length) (p : ℕ),
      p < (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).length →
      ∃ idx < (orbs[c.val]'c.isLt).length, ∃ loc < (B c idx).length,
        p = off (B c) idx + loc ∧
        ValidTag (slotTag c idx loc) ∧
        (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).getD p 0 ≠
          (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).getD
            ((p + 1) % (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).length) 0 ∧
        segment ℝ ((assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).getD p 0)
          ((assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).getD
            ((p + 1) % (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).length) 0) =
          tagSeg (slotTag c idx loc) ∧
        TagStep (slotTag c idx loc)
          (slotTag c (nextIdx (B c) (orbs[c.val]'c.isLt).length idx loc)
                     (nextLoc (B c) idx loc))
          ((assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).getD
            ((p + 1) % (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)).length) 0) := by
    intro c p hp
    let L := orbs[c.val]'c.isLt
    let r := L.length
    have hr : 1 ≤ r := (hOrbs L (List.getElem_mem c.isLt)).1
    have hBpos : ∀ idx < r, 1 ≤ (B c idx).length :=
      fun idx _ => Nat.le_trans (by decide) (B_len_ge7 c idx)
    change p < off (B c) r at hp
    obtain ⟨idx, hidx, loc, hloc, hp_eq⟩ := flatMap_index_decomp (B c) r p hp
    obtain ⟨hnI_lt, hnL_lt, hsucc_eq⟩ := flatMap_succ_mod (B c) r hr hBpos idx hidx loc hloc
    have hget1 := (flatMap_getD_at (B c) r idx loc hidx hloc).2
    have hget2 := (flatMap_getD_at (B c) r (nextIdx (B c) r idx loc)
      (nextLoc (B c) idx loc) hnI_lt hnL_lt).2
    obtain ⟨hvt, hne, hseg, hstep⟩ := slot_props c idx loc hidx hloc
    refine ⟨idx, hidx, loc, hloc, hp_eq, hvt, ?_, ?_, ?_⟩
    · change (prefList (B c) r).getD p 0 ≠ (prefList (B c) r).getD ((p + 1) % off (B c) r) 0
      rw [hp_eq, hsucc_eq, hget1, hget2]
      exact hne
    · change segment ℝ ((prefList (B c) r).getD p 0)
        ((prefList (B c) r).getD ((p + 1) % off (B c) r) 0) = _
      rw [hp_eq, hsucc_eq, hget1, hget2]
      exact hseg
    · change TagStep _ _ ((prefList (B c) r).getD ((p + 1) % off (B c) r) 0)
      rw [hp_eq, hsucc_eq, hget2]
      exact hstep

  have orbit_seg_simple : ∀ c : Fin orbs.length,
      SegmentSimple (assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)) := by
    intro c
    set P := assembleCollarOrbit j0 uncurlStrand chFn (orbs[c.val]'c.isLt)
    have hN7 : 7 ≤ P.length := orbit_len_ge7 c
    set r := (orbs[c.val]'c.isLt).length
    have hr : 1 ≤ r := (hOrbs _ (List.getElem_mem c.isLt)).1
    have hBpos : ∀ idx < r, 1 ≤ (B c idx).length :=
      fun idx _ => Nat.le_trans (by decide) (B_len_ge7 c idx)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      rw [getElem_eq_getD P 0 i.val i.isLt,
        getElem_eq_getD P 0 ((i.val + 1) % P.length) _]
      obtain ⟨_, _, _, _, _, _, hne, _, _⟩ := orbit_edge_eq c i.val i.isLt
      exact hne
    · intro i
      rw [getElem_eq_getD P 0 i.val i.isLt,
        getElem_eq_getD P 0 ((i.val + 1) % P.length) _,
        getElem_eq_getD P 0 ((i.val + 2) % P.length) _]
      have hmod2 : ((i.val + 1) % P.length + 1) % P.length = (i.val + 2) % P.length :=
        Nat.mod_add_mod (i.val + 1) P.length 1
      rw [← hmod2]
      obtain ⟨idx₁, hidx₁, loc₁, hloc₁, hp₁_eq, hvt₁, _, hseg₁, hstep₁⟩ :=
        orbit_edge_eq c i.val i.isLt
      obtain ⟨hnI_lt, hnL_lt, hsucc_eq⟩ := flatMap_succ_mod (B c) r hr hBpos idx₁ hidx₁ loc₁ hloc₁
      have hp₂_lt : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      obtain ⟨idx₂, hidx₂, loc₂, hloc₂, hp₂_eq, hvt₂, _, hseg₂, _⟩ :=
        orbit_edge_eq c ((i.val + 1) % P.length) hp₂_lt
      have hp₂_alt : (i.val + 1) % P.length =
          off (B c) (nextIdx (B c) r idx₁ loc₁) + nextLoc (B c) idx₁ loc₁ := by
        change (i.val + 1) % off (B c) r = _
        rw [hp₁_eq]
        exact hsucc_eq
      obtain ⟨hidx_eq, hloc_eq⟩ := flatMap_index_unique (B c) hloc₂ hnL_lt
        (hp₂_eq.symm.trans hp₂_alt)
      subst hidx_eq; subst hloc_eq
      rw [hseg₁, hseg₂]
      exact tag_step_inter hvt₁ hvt₂ hstep₁
    · intro i₁ i₂ hne hna₁ hna₂
      rw [getElem_eq_getD P 0 i₁.val i₁.isLt,
        getElem_eq_getD P 0 ((i₁.val + 1) % P.length) _,
        getElem_eq_getD P 0 i₂.val i₂.isLt,
        getElem_eq_getD P 0 ((i₂.val + 1) % P.length) _]
      obtain ⟨idx₁, hidx₁, loc₁, hloc₁, hp₁_eq, hvt₁, _, hseg₁, _⟩ :=
        orbit_edge_eq c i₁.val i₁.isLt
      obtain ⟨idx₂, hidx₂, loc₂, hloc₂, hp₂_eq, hvt₂, _, hseg₂, _⟩ :=
        orbit_edge_eq c i₂.val i₂.isLt
      rw [hseg₁, hseg₂]
      apply tag_disjoint hvt₁ hvt₂
      · intro hteq
        obtain ⟨_, hi_eq, hl_eq⟩ := slot_tag_inj c c idx₁ loc₁ idx₂ loc₂ hidx₁ hidx₂ hteq
        subst hi_eq; subst hl_eq
        exact hne (hp₁_eq.trans hp₂_eq.symm)
      · intro hadj
        obtain ⟨_, hi_eq, hl_eq⟩ :=
          slot_step_reflect c c idx₁ loc₁ idx₂ loc₂ hidx₁ hloc₁ hidx₂ hloc₂ hadj
        have hmod : (i₁.val + 1) % P.length = i₂.val := by
          change (i₁.val + 1) % off (B c) r = i₂.val
          rw [hp₁_eq, hp₂_eq]
          exact (flatMap_adj_iff (B c) r hr hBpos idx₁ hidx₁ loc₁ hloc₁ idx₂ hidx₂ loc₂ hloc₂).mpr
            ⟨hi_eq, hl_eq⟩
        exact hna₁ hmod
      · intro hadj
        obtain ⟨_, hi_eq, hl_eq⟩ :=
          slot_step_reflect c c idx₂ loc₂ idx₁ loc₁ hidx₂ hloc₂ hidx₁ hloc₁ hadj
        have hmod : (i₂.val + 1) % P.length = i₁.val := by
          change (i₂.val + 1) % off (B c) r = i₁.val
          rw [hp₂_eq, hp₁_eq]
          exact (flatMap_adj_iff (B c) r hr hBpos idx₂ hidx₂ loc₂ hloc₂ idx₁ hidx₁ loc₁ hloc₁).mpr
            ⟨hi_eq, hl_eq⟩
        exact hna₂ hmod

  
  let polys := assembleCollarFrame j0 uncurlStrand chFn bgBase orbs
  have hPolys_len : polys.length = orbs.length + bgBase.length := by
    simp [polys, assembleCollarFrame]

  have polys_getD_orb : ∀ (n : ℕ) (hn : n < orbs.length),
      polys.getD n [] = assembleCollarOrbit j0 uncurlStrand chFn (orbs[n]'hn) := by
    intro n hn
    let orbPolys := orbs.map (assembleCollarOrbit j0 uncurlStrand chFn)
    have hn_map : n < orbPolys.length := by simp [orbPolys, hn]
    change (orbPolys ++ bgBase).getD n [] = _
    rw [getD_append_left orbPolys bgBase [] n hn_map,
      List.getD_eq_getElem orbPolys [] hn_map]
    simp [orbPolys]

  have polys_getD_bg : ∀ (b : ℕ), b < bgBase.length →
      polys.getD (orbs.length + b) [] = bgBase.getD b [] := by
    intro b hb
    let orbPolys := orbs.map (assembleCollarOrbit j0 uncurlStrand chFn)
    have hlen_map : orbs.length = orbPolys.length := by simp [orbPolys]
    change (orbPolys ++ bgBase).getD (orbs.length + b) [] = _
    rw [hlen_map]
    exact getD_append_add orbPolys bgBase [] b hb

  have hComp_len_ge3 : ∀ P ∈ polys, 3 ≤ P.length := by
    intro P hP
    dsimp only [polys, assembleCollarFrame] at hP
    rw [List.mem_append] at hP
    rcases hP with hOrbMem | hBgMem
    · rw [List.mem_map] at hOrbMem
      rcases hOrbMem with ⟨L, hL, rfl⟩
      rw [List.mem_iff_getElem] at hL
      rcases hL with ⟨c, hc, rfl⟩
      exact Nat.le_trans (by decide) (orbit_len_ge7 ⟨c, hc⟩)
    · exact hBgLen P hBgMem

  refine ⟨by rw [hPolys_len]; omega, ?_, ?_⟩
  · intro P hP
    rw [hSimpleIff]
    dsimp only [polys, assembleCollarFrame] at hP
    rw [List.mem_append] at hP
    rcases hP with hOrbMem | hBgMem
    · rw [List.mem_map] at hOrbMem
      rcases hOrbMem with ⟨L, hL, rfl⟩
      rw [List.mem_iff_getElem] at hL
      rcases hL with ⟨c, hc, rfl⟩
      exact orbit_seg_simple ⟨c, hc⟩
    · rw [List.mem_iff_getElem] at hBgMem
      rcases hBgMem with ⟨b, hb, rfl⟩
      rw [getElem_eq_getD bgBase [] b hb]
      exact hBgSimple.1 b hb
  · rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hp_ne
    have hn_ne : n₁ ≠ n₂ := fun h => hp_ne (Fin.ext h)
    have hlen₁ : 3 ≤ (polys[n₁]'hn₁).length :=
      hComp_len_ge3 _ (List.getElem_mem hn₁)
    have hlen₂ : 3 ≤ (polys[n₂]'hn₂).length :=
      hComp_len_ge3 _ (List.getElem_mem hn₂)
    dsimp only
    rw [hImgEq _ hlen₁, hImgEq _ hlen₂]
    rw [getElem_eq_getD polys [] n₁ hn₁, getElem_eq_getD polys [] n₂ hn₂]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [plEdgeUnion] at hx₁ hx₂
    rw [Set.mem_iUnion] at hx₁ hx₂
    rcases hx₁ with ⟨⟨m₁, hm₁⟩, he₁⟩
    rcases hx₂ with ⟨⟨m₂, hm₂⟩, he₂⟩
    dsimp only at he₁ he₂
    rw [getElem_eq_getD (polys.getD n₁ []) 0 m₁ hm₁,
      getElem_eq_getD (polys.getD n₁ []) 0 ((m₁ + 1) % (polys.getD n₁ []).length) _] at he₁
    rw [getElem_eq_getD (polys.getD n₂ []) 0 m₂ hm₂,
      getElem_eq_getD (polys.getD n₂ []) 0 ((m₂ + 1) % (polys.getD n₂ []).length) _] at he₂
    have hn₁_bound : n₁ < orbs.length + bgBase.length := hPolys_len ▸ hn₁
    have hn₂_bound : n₂ < orbs.length + bgBase.length := hPolys_len ▸ hn₂
    by_cases hp₁ : n₁ < orbs.length <;> by_cases hp₂ : n₂ < orbs.length
    · 
      rw [polys_getD_orb n₁ hp₁] at hm₁ he₁
      rw [polys_getD_orb n₂ hp₂] at hm₂ he₂
      let c₁ : Fin orbs.length := ⟨n₁, hp₁⟩
      let c₂ : Fin orbs.length := ⟨n₂, hp₂⟩
      have hc_ne : c₁ ≠ c₂ := fun h => hn_ne (congrArg Fin.val h)
      obtain ⟨idx₁, hidx₁, loc₁, hloc₁, _, hvt₁, _, hseg₁, _⟩ :=
        orbit_edge_eq c₁ m₁ hm₁
      obtain ⟨idx₂, hidx₂, loc₂, hloc₂, _, hvt₂, _, hseg₂, _⟩ :=
        orbit_edge_eq c₂ m₂ hm₂
      rw [hseg₁] at he₁
      rw [hseg₂] at he₂
      have hDisj : Disjoint (tagSeg (slotTag c₁ idx₁ loc₁)) (tagSeg (slotTag c₂ idx₂ loc₂)) := by
        apply tag_disjoint hvt₁ hvt₂
        · intro hteq
          exact hc_ne (slot_tag_inj c₁ c₂ idx₁ loc₁ idx₂ loc₂ hidx₁ hidx₂ hteq).1
        · intro hadj
          exact hc_ne (slot_step_reflect c₁ c₂ idx₁ loc₁ idx₂ loc₂ hidx₁ hloc₁ hidx₂ hloc₂ hadj).1
        · intro hadj
          exact hc_ne.symm
            (slot_step_reflect c₂ c₁ idx₂ loc₂ idx₁ loc₁ hidx₂ hloc₂ hidx₁ hloc₁ hadj).1
      exact Set.disjoint_left.mp hDisj he₁ he₂
    · 
      let b₂ : ℕ := n₂ - orbs.length
      have hn₂_eq : n₂ = orbs.length + b₂ := by omega
      have hb₂ : b₂ < bgBase.length := by omega
      rw [polys_getD_orb n₁ hp₁] at hm₁ he₁
      rw [hn₂_eq, polys_getD_bg b₂ hb₂] at hm₂ he₂
      let c₁ : Fin orbs.length := ⟨n₁, hp₁⟩
      obtain ⟨idx₁, hidx₁, loc₁, hloc₁, _, hvt₁, _, hseg₁, _⟩ :=
        orbit_edge_eq c₁ m₁ hm₁
      rw [hseg₁] at he₁
      exact Set.disjoint_left.mp (bg_vs_tag_disjoint b₂ hb₂ m₂ hm₂ hvt₁).symm he₁ he₂
    · 
      let b₁ : ℕ := n₁ - orbs.length
      have hn₁_eq : n₁ = orbs.length + b₁ := by omega
      have hb₁ : b₁ < bgBase.length := by omega
      rw [hn₁_eq, polys_getD_bg b₁ hb₁] at hm₁ he₁
      rw [polys_getD_orb n₂ hp₂] at hm₂ he₂
      let c₂ : Fin orbs.length := ⟨n₂, hp₂⟩
      obtain ⟨idx₂, hidx₂, loc₂, hloc₂, _, hvt₂, _, hseg₂, _⟩ :=
        orbit_edge_eq c₂ m₂ hm₂
      rw [hseg₂] at he₂
      exact Set.disjoint_left.mp (bg_vs_tag_disjoint b₁ hb₁ m₁ hm₁ hvt₂) he₁ he₂
    · 
      let b₁ : ℕ := n₁ - orbs.length
      let b₂ : ℕ := n₂ - orbs.length
      have hn₁_eq : n₁ = orbs.length + b₁ := by omega
      have hn₂_eq : n₂ = orbs.length + b₂ := by omega
      have hb₁ : b₁ < bgBase.length := by omega
      have hb₂ : b₂ < bgBase.length := by omega
      have hb_ne : b₁ ≠ b₂ := by omega
      rw [hn₁_eq, polys_getD_bg b₁ hb₁] at hm₁ he₁
      rw [hn₂_eq, polys_getD_bg b₂ hb₂] at hm₂ he₂
      exact Set.disjoint_left.mp (hBgSimple.2.1 b₁ hb₁ b₂ hb₂ hb_ne m₁ hm₁ m₂ hm₂) he₁ he₂


theorem exterior_and_outer_leg_4d_barycentric_sep (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ) (hk_pos : 0 < k)
    (ρ_out ρ_in : ℝ)
    (bdyEdges : Fin (2 * k) → ℕ × ℕ)
    (nextIn : Equiv.Perm (Fin k))
    (extChains : Fin k → List (ℕ × ℕ))
    (bgCycles : List (List (ℕ × ℕ)))
    (hρ : 0 < ρ_out ∧ ρ_out < 1 / 8 ∧ 0 < ρ_in ∧ ρ_in < ρ_out / 4)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hBdyInj : Function.Injective bdyEdges)
    (hBdyProps : ∀ s : Fin (2 * k),
      (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
      (X v₀).2 < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < (X v₀).2)
    (hBdyStar : ∀ s : Fin (2 * k),
      ∃ T ∈ hexPolarTriangles R,
        v₀ ∈ [T.1, T.2.1, T.2.2] ∧
        (bdyEdges s).1 ∈ [T.1, T.2.1, T.2.2] ∧
        (bdyEdges s).2 ∈ [T.1, T.2.1, T.2.2])
    (hExtProps : ∀ j : Fin k,
      2 ≤ (extChains j).length ∧
      (extChains j).getD 0 (0, 0) = bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
      (extChains j).getD ((extChains j).length - 1) (0, 0) =
        bdyEdges ⟨2 * (nextIn j).val, by omega⟩ ∧
      (∀ idx : ℕ, idx < (extChains j).length →
        let e := (extChains j).getD idx (0, 0)
        v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 ∧
        (0 < idx → idx + 1 < (extChains j).length → ∀ s : Fin (2 * k), e ≠ bdyEdges s)) ∧
      (∀ idx : ℕ, idx + 1 < (extChains j).length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2]))
    (hBgProps : ∀ cyc ∈ bgCycles,
      3 ≤ cyc.length ∧ cyc.Nodup ∧
      (∀ e ∈ cyc, v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 ∧
        ∀ s : Fin (2 * k), e ≠ bdyEdges s) ∧
      (∀ idx : ℕ, idx < cyc.length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2]))
    (hExtInj : ∀ j₁ j₂ : Fin k, ∀ idx₁ < (extChains j₁).length, ∀ idx₂ < (extChains j₂).length,
      (extChains j₁).getD idx₁ (0, 0) = (extChains j₂).getD idx₂ (0, 0) →
      j₁ = j₂ ∧ idx₁ = idx₂)
    (hExtBgDisj : ∀ j : Fin k, ∀ e ∈ extChains j, ∀ cyc ∈ bgCycles, e ∉ cyc)
    (hBgPairDisj : ∀ c₁ < bgCycles.length, ∀ c₂ < bgCycles.length, c₁ ≠ c₂ →
      List.Disjoint (bgCycles.getD c₁ []) (bgCycles.getD c₂ [])) :
    let tStar := (X v₀).2
    let VStar := (X v₀).1
    let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (bdyEdges s)
    let W_pt := fun s : Fin (2 * k) => (1 - ρ_out) • VStar + ρ_out • Q_star s
    let Z_pt := fun s : Fin (2 * k) => (1 - ρ_in) • VStar + ρ_in • Q_star s
    let extPts := fun j : Fin k => (extChains j).map (plLevelPt X tStar)
    let bgBase := bgCycles.map (fun cyc => cyc.map (plLevelPt X tStar))
    (∀ j : Fin k,
      (∀ d : ℕ, d + 1 < (extPts j).length →
        (extPts j).getD d 0 ≠ (extPts j).getD (d + 1) 0) ∧
      (∀ d : ℕ, d + 2 < (extPts j).length →
        segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0) ∩
          segment ℝ ((extPts j).getD (d + 1) 0) ((extPts j).getD (d + 2) 0) ⊆
          {(extPts j).getD (d + 1) 0}) ∧
      (∀ d₁ d₂ : ℕ, d₁ + 1 < d₂ → d₂ + 1 < (extPts j).length →
        Disjoint
          (segment ℝ ((extPts j).getD d₁ 0) ((extPts j).getD (d₁ + 1) 0))
          (segment ℝ ((extPts j).getD d₂ 0) ((extPts j).getD (d₂ + 1) 0)))) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ∀ d₁ d₂ : ℕ, d₁ + 1 < (extPts j₁).length → d₂ + 1 < (extPts j₂).length →
        Disjoint
          (segment ℝ ((extPts j₁).getD d₁ 0) ((extPts j₁).getD (d₁ + 1) 0))
          (segment ℝ ((extPts j₂).getD d₂ 0) ((extPts j₂).getD (d₂ + 1) 0))) ∧
    ((∀ b < bgBase.length, SegmentSimple (bgBase.getD b [])) ∧
     (∀ b₁ < bgBase.length, ∀ b₂ < bgBase.length, b₁ ≠ b₂ →
       ∀ d₁ < (bgBase.getD b₁ []).length, ∀ d₂ < (bgBase.getD b₂ []).length,
         let P₁ := bgBase.getD b₁ []
         let P₂ := bgBase.getD b₂ []
         Disjoint
           (segment ℝ (P₁.getD d₁ 0) (P₁.getD ((d₁ + 1) % P₁.length) 0))
           (segment ℝ (P₂.getD d₂ 0) (P₂.getD ((d₂ + 1) % P₂.length) 0))) ∧
     (∀ j : Fin k, ∀ d₁ : ℕ, d₁ + 1 < (extPts j).length →
       ∀ b < bgBase.length, ∀ d₂ < (bgBase.getD b []).length,
         let P := bgBase.getD b []
         Disjoint
           (segment ℝ ((extPts j).getD d₁ 0) ((extPts j).getD (d₁ + 1) 0))
           (segment ℝ (P.getD d₂ 0) (P.getD ((d₂ + 1) % P.length) 0)))) ∧
    ((∀ j : Fin k, ∀ d : ℕ, d + 1 < (extPts j).length → ∀ s : Fin (2 * k),
       let segE := segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0)
       Disjoint segE (segment ℝ (Z_pt s) (W_pt s)) ∧
       (if d = 0 ∧ s.val = 2 * j.val + 1 then
         segE ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {Q_star s}
        else if d + 2 = (extPts j).length ∧ s.val = 2 * (nextIn j).val then
         segE ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {Q_star s}
        else
         Disjoint segE (segment ℝ (W_pt s) (Q_star s)))) ∧
     (∀ b < bgBase.length, ∀ d < (bgBase.getD b []).length, ∀ s : Fin (2 * k),
       let P := bgBase.getD b []
       let segB := segment ℝ (P.getD d 0) (P.getD ((d + 1) % P.length) 0)
       Disjoint segB (segment ℝ (Z_pt s) (W_pt s)) ∧
       Disjoint segB (segment ℝ (W_pt s) (Q_star s)))) :=
by
  have _ := hk_pos
  intro tStar VStar Q_star W_pt Z_pt extPts bgBase

  
  let deltaV : ℕ → ℕ → ℝ := fun v u => if u = v then 1 else 0
  let eCorner : (ℕ × ℕ × ℕ) → ℕ → ℝ × ℝ × ℝ :=
    fun T v => (if v = T.1 then 1 else 0, if v = T.2.1 then 1 else 0, if v = T.2.2 then 1 else 0)
  let baryComb2 : ℝ → (ℝ × ℝ × ℝ) → ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) :=
    fun c₁ w₁ c₂ w₂ =>
      (c₁ * w₁.1 + c₂ * w₂.1, c₁ * w₁.2.1 + c₂ * w₂.2.1, c₁ * w₁.2.2 + c₂ * w₂.2.2)

  have hCornerProps : ∀ T ∈ hexPolarTriangles R, ∀ v ∈ [T.1, T.2.1, T.2.2],
      IsBarycentric3 (eCorner T v) ∧
      plEvalTri X T (eCorner T v) = X v ∧
      ∀ u : ℕ, plTriWeight T (eCorner T v) u = deltaV v u := by
    intro T hT v hv
    have hnd := hTriNd T hT
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨h12, h13⟩, h23, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp [IsBarycentric3, eCorner, h12, h13]
      · simp [plEvalTri, eCorner, h12, h13]
      · intro u; simp [plTriWeight, eCorner, deltaV, h12, h13]
    · have h21 : T.2.1 ≠ T.1 := Ne.symm h12
      refine ⟨?_, ?_, ?_⟩
      · simp [IsBarycentric3, eCorner, h21, h23]
      · simp [plEvalTri, eCorner, h21, h23]
      · intro u; simp [plTriWeight, eCorner, deltaV, h21, h23]
    · have h31 : T.2.2 ≠ T.1 := Ne.symm h13
      have h32 : T.2.2 ≠ T.2.1 := Ne.symm h23
      refine ⟨?_, ?_, ?_⟩
      · simp [IsBarycentric3, eCorner, h31, h32]
      · simp [plEvalTri, eCorner, h31, h32]
      · intro u; simp [plTriWeight, eCorner, deltaV, h31, h32]

  have hBaryComb2 : ∀ (T : ℕ × ℕ × ℕ) (w₁ w₂ : ℝ × ℝ × ℝ) (c₁ c₂ : ℝ),
      IsBarycentric3 w₁ → IsBarycentric3 w₂ →
      0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 →
      IsBarycentric3 (baryComb2 c₁ w₁ c₂ w₂) ∧
      plEvalTri X T (baryComb2 c₁ w₁ c₂ w₂) = c₁ • plEvalTri X T w₁ + c₂ • plEvalTri X T w₂ ∧
      ∀ u : ℕ, plTriWeight T (baryComb2 c₁ w₁ c₂ w₂) u =
        c₁ * plTriWeight T w₁ u + c₂ * plTriWeight T w₂ u := by
    intro T w₁ w₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hsum
    rcases hw₁ with ⟨hw₁1, hw₁2, hw₁3, hw₁s⟩
    rcases hw₂ with ⟨hw₂1, hw₂2, hw₂3, hw₂s⟩
    refine ⟨⟨add_nonneg (mul_nonneg hc₁ hw₁1) (mul_nonneg hc₂ hw₂1),
             add_nonneg (mul_nonneg hc₁ hw₁2) (mul_nonneg hc₂ hw₂2),
             add_nonneg (mul_nonneg hc₁ hw₁3) (mul_nonneg hc₂ hw₂3), ?_⟩, ?_, ?_⟩
    · dsimp only [baryComb2]
      linear_combination c₁ * hw₁s + c₂ * hw₂s + hsum
    · dsimp only [plEvalTri, baryComb2]
      simp only [add_smul, mul_smul, smul_add]
      abel
    · intro u
      dsimp only [plTriWeight, baryComb2]
      split_ifs <;> ring

  
  let IsActEdge : ℕ × ℕ → Prop := fun e => tStar < (X e.1).2 ∧ (X e.2).2 < tStar
  let edgeAlpha : ℕ × ℕ → ℝ := fun e => (tStar - (X e.2).2) / ((X e.1).2 - (X e.2).2)
  let edgeWt : (ℕ × ℕ) → ℕ → ℝ :=
    fun e u => edgeAlpha e * deltaV e.1 u + (1 - edgeAlpha e) * deltaV e.2 u
  let ActPair : (ℕ → ℝ) → (ℕ × ℕ) → Prop :=
    fun W d => 0 < W d.1 ∧ 0 < W d.2 ∧ tStar < (X d.1).2 ∧ (X d.2).2 < tStar

  have hDeltaNonneg : ∀ v u : ℕ, 0 ≤ deltaV v u := by
    intro v u; dsimp only [deltaV]; split_ifs <;> norm_num

  have hEdgeAlphaBounds : ∀ e : ℕ × ℕ, IsActEdge e →
      0 < edgeAlpha e ∧ edgeAlpha e < 1 ∧ 0 < 1 - edgeAlpha e := by
    intro e ⟨h1, h2⟩
    have hnum : 0 < tStar - (X e.2).2 := by linarith
    have hden : 0 < (X e.1).2 - (X e.2).2 := by linarith
    have hpos : 0 < edgeAlpha e := div_pos hnum hden
    have hlt1 : edgeAlpha e < 1 := (div_lt_one hden).mpr (by linarith)
    exact ⟨hpos, hlt1, by linarith⟩

  have hEdgeLift : ∀ T ∈ hexPolarTriangles R, ∀ e : ℕ × ℕ, IsActEdge e →
      e.1 ∈ [T.1, T.2.1, T.2.2] → e.2 ∈ [T.1, T.2.1, T.2.2] →
      ∃ w : ℝ × ℝ × ℝ,
        IsBarycentric3 w ∧
        plEvalTri X T w = (plLevelPt X tStar e, tStar) ∧
        ∀ u : ℕ, plTriWeight T w u = edgeWt e u := by
    intro T hT e he he1 he2
    obtain ⟨hα0, _, hα1⟩ := hEdgeAlphaBounds e he
    obtain ⟨hb1, hev1, hwt1⟩ := hCornerProps T hT e.1 he1
    obtain ⟨hb2, hev2, hwt2⟩ := hCornerProps T hT e.2 he2
    obtain ⟨hb, hev, hwt⟩ := hBaryComb2 T (eCorner T e.1) (eCorner T e.2)
      (edgeAlpha e) (1 - edgeAlpha e) hb1 hb2 hα0.le hα1.le (by ring)
    refine ⟨baryComb2 (edgeAlpha e) (eCorner T e.1) (1 - edgeAlpha e) (eCorner T e.2),
      hb, ?_, ?_⟩
    · rw [hev, hev1, hev2]
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hden : (X e.1).2 - (X e.2).2 ≠ 0 := by linarith [he.1, he.2]
        have hmul : edgeAlpha e * ((X e.1).2 - (X e.2).2) = tStar - (X e.2).2 :=
          div_mul_cancel₀ _ hden
        linarith
    · intro u
      rw [hwt u, hwt1 u, hwt2 u]

  have hEdgeWtNonneg : ∀ e : ℕ × ℕ, IsActEdge e → ∀ u : ℕ, 0 ≤ edgeWt e u := by
    intro e he u
    obtain ⟨hα0, _, hα1⟩ := hEdgeAlphaBounds e he
    exact add_nonneg (mul_nonneg hα0.le (hDeltaNonneg e.1 u))
      (mul_nonneg hα1.le (hDeltaNonneg e.2 u))

  have hEdgeWtZero : ∀ (e : ℕ × ℕ) (u : ℕ), u ≠ e.1 → u ≠ e.2 → edgeWt e u = 0 := by
    intro e u hu1 hu2
    simp [edgeWt, deltaV, hu1, hu2]

  have hEdgeWtPosIff : ∀ e : ℕ × ℕ, IsActEdge e → ∀ u : ℕ,
      0 < edgeWt e u ↔ (u = e.1 ∨ u = e.2) := by
    intro e he u
    obtain ⟨hα0, _, hα1⟩ := hEdgeAlphaBounds e he
    constructor
    · intro hpos
      by_contra hnot
      rw [not_or] at hnot
      rw [hEdgeWtZero e u hnot.1 hnot.2] at hpos
      exact lt_irrefl 0 hpos
    · rintro (rfl | rfl)
      · have h1 : deltaV e.1 e.1 = 1 := by simp [deltaV]
        have h2 : 0 ≤ (1 - edgeAlpha e) * deltaV e.2 e.1 :=
          mul_nonneg hα1.le (hDeltaNonneg e.2 e.1)
        dsimp only [edgeWt]
        rw [h1]
        linarith
      · have h1 : 0 ≤ edgeAlpha e * deltaV e.1 e.2 :=
          mul_nonneg hα0.le (hDeltaNonneg e.1 e.2)
        have h2 : deltaV e.2 e.2 = 1 := by simp [deltaV]
        dsimp only [edgeWt]
        rw [h2]
        linarith

  have hEdgeActPair : ∀ e : ℕ × ℕ, IsActEdge e → ∀ d : ℕ × ℕ,
      ActPair (edgeWt e) d ↔ d = e := by
    intro e he d
    constructor
    · rintro ⟨hw1, hw2, hd1, hd2⟩
      have hu1 := (hEdgeWtPosIff e he d.1).mp hw1
      have hu2 := (hEdgeWtPosIff e he d.2).mp hw2
      have hfst : d.1 = e.1 := by
        rcases hu1 with h | h
        · exact h
        · exfalso; rw [h] at hd1; linarith [he.2]
      have hsnd : d.2 = e.2 := by
        rcases hu2 with h | h
        · exfalso; rw [h] at hd2; linarith [he.1]
        · exact h
      exact Prod.ext hfst hsnd
    · rintro rfl
      exact ⟨(hEdgeWtPosIff d he d.1).mpr (Or.inl rfl),
             (hEdgeWtPosIff d he d.2).mpr (Or.inr rfl), he.1, he.2⟩

  
  let ValidExtPair : (ℕ × ℕ) → (ℕ × ℕ) → Prop :=
    fun e₁ e₂ =>
      IsActEdge e₁ ∧ IsActEdge e₂ ∧
      ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
        e₁.1 ∈ [T.1, T.2.1, T.2.2] ∧ e₁.2 ∈ [T.1, T.2.1, T.2.2] ∧
        e₂.1 ∈ [T.1, T.2.1, T.2.2] ∧ e₂.2 ∈ [T.1, T.2.1, T.2.2]

  have hExtPigeonhole : ∀ e₁ e₂ : ℕ × ℕ, ValidExtPair e₁ e₂ →
      e₁.1 = e₂.1 ∨ e₁.2 = e₂.2 := by
    rintro e₁ e₂ ⟨he₁, he₂, T, _, _, h11, h12, h21, h22⟩
    have hne11_12 : e₁.1 ≠ e₁.2 := fun h => by
      have hc := congrArg (fun u => (X u).2) h; linarith [he₁.1, he₁.2]
    have hne11_22 : e₁.1 ≠ e₂.2 := fun h => by
      have hc := congrArg (fun u => (X u).2) h; linarith [he₁.1, he₂.2]
    have hne21_12 : e₂.1 ≠ e₁.2 := fun h => by
      have hc := congrArg (fun u => (X u).2) h; linarith [he₂.1, he₁.2]
    have hne21_22 : e₂.1 ≠ e₂.2 := fun h => by
      have hc := congrArg (fun u => (X u).2) h; linarith [he₂.1, he₂.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h11 h12 h21 h22
    rcases h11 with h11 | h11 | h11 <;>
    rcases h12 with h12 | h12 | h12 <;>
    rcases h21 with h21 | h21 | h21 <;>
    rcases h22 with h22 | h22 | h22 <;> omega

  have hNonStarSegLift : ∀ (e₁ e₂ : ℕ × ℕ), ValidExtPair e₁ e₂ →
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∃ (T : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ),
        T ∈ hexPolarTriangles R ∧
        IsBarycentric3 w ∧
        plEvalTri X T w = ((1 - β) • plLevelPt X tStar e₁ + β • plLevelPt X tStar e₂, tStar) ∧
        (∀ u : ℕ, plTriWeight T w u = (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) ∧
        (1 - β) * edgeWt e₁ v₀ + β * edgeWt e₂ v₀ = 0 ∧
        (∀ d : ℕ × ℕ, ActPair (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) d →
          d = e₁ ∨ d = e₂) ∧
        (β ≠ 1 → ActPair (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) e₁) ∧
        (β = 1 → ActPair (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) e₂ ∧
          ∀ d : ℕ × ℕ, ActPair (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) d → d = e₂) := by
    intro e₁ e₂ hvp β hβ
    have hpig := hExtPigeonhole e₁ e₂ hvp
    rcases hvp with ⟨he₁, he₂, T, hT, hv₀_not, h11, h12, h21, h22⟩
    obtain ⟨w₁, hbw₁, hevw₁, hwtw₁⟩ := hEdgeLift T hT e₁ he₁ h11 h12
    obtain ⟨w₂, hbw₂, hevw₂, hwtw₂⟩ := hEdgeLift T hT e₂ he₂ h21 h22
    have hβ0 : 0 ≤ β := hβ.1
    have hβ1 : 0 ≤ 1 - β := by linarith [hβ.2]
    obtain ⟨hbw, hevw, hwtw⟩ := hBaryComb2 T w₁ w₂ (1 - β) β hbw₁ hbw₂ hβ1 hβ0 (by ring)
    refine ⟨T, baryComb2 (1 - β) w₁ β w₂, hT, hbw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hevw, hevw₁, hevw₂]
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    · intro u
      rw [hwtw u, hwtw₁ u, hwtw₂ u]
    · have hv11 : v₀ ≠ e₁.1 := fun h => hv₀_not (h ▸ h11)
      have hv12 : v₀ ≠ e₁.2 := fun h => hv₀_not (h ▸ h12)
      have hv21 : v₀ ≠ e₂.1 := fun h => hv₀_not (h ▸ h21)
      have hv22 : v₀ ≠ e₂.2 := fun h => hv₀_not (h ▸ h22)
      simp [hEdgeWtZero e₁ v₀ hv11 hv12, hEdgeWtZero e₂ v₀ hv21 hv22]
    · intro d ⟨hdw1, hdw2, hd1, hd2⟩
      have hSupp : ∀ u : ℕ, 0 < (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u →
          u = e₁.1 ∨ u = e₁.2 ∨ u = e₂.1 ∨ u = e₂.2 := by
        intro u hpos
        by_contra hnot
        simp only [not_or] at hnot
        rcases hnot with ⟨hu11, hu12, hu21, hu22⟩
        rw [hEdgeWtZero e₁ u hu11 hu12, hEdgeWtZero e₂ u hu21 hu22] at hpos
        norm_num at hpos
      have hd1_cand : d.1 = e₁.1 ∨ d.1 = e₂.1 := by
        rcases hSupp d.1 hdw1 with h | h | h | h
        · exact Or.inl h
        · exfalso; rw [h] at hd1; linarith [he₁.2]
        · exact Or.inr h
        · exfalso; rw [h] at hd1; linarith [he₂.2]
      have hd2_cand : d.2 = e₁.2 ∨ d.2 = e₂.2 := by
        rcases hSupp d.2 hdw2 with h | h | h | h
        · exfalso; rw [h] at hd2; linarith [he₁.1]
        · exact Or.inl h
        · exfalso; rw [h] at hd2; linarith [he₂.1]
        · exact Or.inr h
      rcases hpig with heq1 | heq2
      · have hfst : d.1 = e₁.1 := by
          rcases hd1_cand with h | h
          · exact h
          · exact h.trans heq1.symm
        rcases hd2_cand with h2 | h2
        · exact Or.inl (Prod.ext hfst h2)
        · exact Or.inr (Prod.ext (hfst.trans heq1) h2)
      · have hsnd : d.2 = e₁.2 := by
          rcases hd2_cand with h | h
          · exact h
          · exact h.trans heq2.symm
        rcases hd1_cand with h1 | h1
        · exact Or.inl (Prod.ext h1 hsnd)
        · exact Or.inr (Prod.ext h1 (hsnd.trans heq2))
    · intro hβ_ne1
      have h1_pos : 0 < 1 - β := by
        have hlt : β < 1 := lt_of_le_of_ne hβ.2 hβ_ne1
        linarith
      have hp1 : 0 < edgeWt e₁ e₁.1 := (hEdgeWtPosIff e₁ he₁ e₁.1).mpr (Or.inl rfl)
      have hp2 : 0 < edgeWt e₁ e₁.2 := (hEdgeWtPosIff e₁ he₁ e₁.2).mpr (Or.inr rfl)
      have hn1 : 0 ≤ β * edgeWt e₂ e₁.1 := mul_nonneg hβ0 (hEdgeWtNonneg e₂ he₂ e₁.1)
      have hn2 : 0 ≤ β * edgeWt e₂ e₁.2 := mul_nonneg hβ0 (hEdgeWtNonneg e₂ he₂ e₁.2)
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos h1_pos hp1) hn1,
             add_pos_of_pos_of_nonneg (mul_pos h1_pos hp2) hn2, he₁.1, he₁.2⟩
    · rintro rfl
      have hWeq : (fun u => (1 - (1 : ℝ)) * edgeWt e₁ u + (1 : ℝ) * edgeWt e₂ u) = edgeWt e₂ := by
        funext u; ring
      rw [hWeq]
      exact ⟨(hEdgeActPair e₂ he₂ e₂).mpr rfl, fun d hd => (hEdgeActPair e₂ he₂ d).mp hd⟩

  have hExtEdgeNe : ∀ e₁ e₂ : ℕ × ℕ, ValidExtPair e₁ e₂ → e₁ ≠ e₂ →
      plLevelPt X tStar e₁ ≠ plLevelPt X tStar e₂ := by
    intro e₁ e₂ hvp hne heq
    obtain ⟨T₀, w₀, hT₀, hbw₀, hevw₀, hwtw₀, _, _, hact₀, _⟩ :=
      hNonStarSegLift e₁ e₂ hvp 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨T₁, w₁, hT₁, hbw₁, hevw₁, hwtw₁, _, _, _, hact₁⟩ :=
      hNonStarSegLift e₁ e₂ hvp 1 ⟨zero_le_one, le_rfl⟩
    have hev_eq : plEvalTri X T₀ w₀ = plEvalTri X T₁ w₁ := by
      rw [hevw₀, hevw₁]
      simp [heq]
    have hwt_eq : (fun u => (1 - (0 : ℝ)) * edgeWt e₁ u + (0 : ℝ) * edgeWt e₂ u) =
        (fun u => (1 - (1 : ℝ)) * edgeWt e₁ u + (1 : ℝ) * edgeWt e₂ u) := by
      funext u
      rw [← hwtw₀ u, ← hwtw₁ u]
      exact hInj4 T₀ hT₀ w₀ hbw₀ T₁ hT₁ w₁ hbw₁ hev_eq u
    have ha : ActPair (fun u => (1 - (1 : ℝ)) * edgeWt e₁ u + (1 : ℝ) * edgeWt e₂ u) e₁ := by
      rw [← hwt_eq]
      exact hact₀ zero_ne_one
    exact hne ((hact₁ rfl).2 e₁ ha)

  have hExtSegAdj : ∀ e₁ e₂ e₃ : ℕ × ℕ,
      ValidExtPair e₁ e₂ → ValidExtPair e₂ e₃ →
      e₁ ≠ e₂ → e₁ ≠ e₃ →
      segment ℝ (plLevelPt X tStar e₁) (plLevelPt X tStar e₂) ∩
        segment ℝ (plLevelPt X tStar e₂) (plLevelPt X tStar e₃) ⊆
        {plLevelPt X tStar e₂} := by
    intro e₁ e₂ e₃ hvp₁ hvp₂ hne12 hne13 p ⟨hp₁, hp₂⟩
    rw [segment_eq_image] at hp₁ hp₂
    rcases hp₁ with ⟨β₁, hβ₁, rfl⟩
    rcases hp₂ with ⟨β₂, hβ₂, hp_eq⟩
    dsimp only at hp_eq ⊢
    obtain ⟨T₁, w₁, hT₁, hbw₁, hevw₁, hwtw₁, _, _, hact₁_ne1, _⟩ :=
      hNonStarSegLift e₁ e₂ hvp₁ β₁ hβ₁
    obtain ⟨T₂, w₂, hT₂, hbw₂, hevw₂, hwtw₂, _, hinc₂, _, _⟩ :=
      hNonStarSegLift e₂ e₃ hvp₂ β₂ hβ₂
    have hev_eq : plEvalTri X T₁ w₁ = plEvalTri X T₂ w₂ := by
      rw [hevw₁, hevw₂, ← hp_eq]
    have hW_eq : (fun u => (1 - β₁) * edgeWt e₁ u + β₁ * edgeWt e₂ u) =
        (fun u => (1 - β₂) * edgeWt e₂ u + β₂ * edgeWt e₃ u) := by
      funext u
      rw [← hwtw₁ u, ← hwtw₂ u]
      exact hInj4 T₁ hT₁ w₁ hbw₁ T₂ hT₂ w₂ hbw₂ hev_eq u
    have hβ₁_eq1 : β₁ = 1 := by
      by_contra hne1
      have ha : ActPair (fun u => (1 - β₂) * edgeWt e₂ u + β₂ * edgeWt e₃ u) e₁ := by
        rw [← hW_eq]
        exact hact₁_ne1 hne1
      rcases hinc₂ e₁ ha with h | h
      · exact hne12 h
      · exact hne13 h
    subst hβ₁_eq1
    simp

  have hExtSegDisj : ∀ e₁ e₂ e₃ e₄ : ℕ × ℕ,
      ValidExtPair e₁ e₂ → ValidExtPair e₃ e₄ →
      e₁ ≠ e₃ → e₁ ≠ e₄ → e₂ ≠ e₃ → e₂ ≠ e₄ →
      Disjoint
        (segment ℝ (plLevelPt X tStar e₁) (plLevelPt X tStar e₂))
        (segment ℝ (plLevelPt X tStar e₃) (plLevelPt X tStar e₄)) := by
    intro e₁ e₂ e₃ e₄ hvp₁ hvp₂ h13 h14 h23 h24
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rw [segment_eq_image] at hp₁ hp₂
    rcases hp₁ with ⟨β₁, hβ₁, rfl⟩
    rcases hp₂ with ⟨β₂, hβ₂, hp_eq⟩
    dsimp only at hp_eq
    obtain ⟨T₁, w₁, hT₁, hbw₁, hevw₁, hwtw₁, _, _, hact₁_ne1, hact₁_eq1⟩ :=
      hNonStarSegLift e₁ e₂ hvp₁ β₁ hβ₁
    obtain ⟨T₂, w₂, hT₂, hbw₂, hevw₂, hwtw₂, _, hinc₂, _, _⟩ :=
      hNonStarSegLift e₃ e₄ hvp₂ β₂ hβ₂
    have hev_eq : plEvalTri X T₁ w₁ = plEvalTri X T₂ w₂ := by
      rw [hevw₁, hevw₂, ← hp_eq]
    have hW_eq : (fun u => (1 - β₁) * edgeWt e₁ u + β₁ * edgeWt e₂ u) =
        (fun u => (1 - β₂) * edgeWt e₃ u + β₂ * edgeWt e₄ u) := by
      funext u
      rw [← hwtw₁ u, ← hwtw₂ u]
      exact hInj4 T₁ hT₁ w₁ hbw₁ T₂ hT₂ w₂ hbw₂ hev_eq u
    by_cases hβ₁_1 : β₁ = 1
    · have ha : ActPair (fun u => (1 - β₂) * edgeWt e₃ u + β₂ * edgeWt e₄ u) e₂ := by
        rw [← hW_eq]
        exact (hact₁_eq1 hβ₁_1).1
      rcases hinc₂ e₂ ha with h | h
      · exact h23 h
      · exact h24 h
    · have ha : ActPair (fun u => (1 - β₂) * edgeWt e₃ u + β₂ * edgeWt e₄ u) e₁ := by
        rw [← hW_eq]
        exact hact₁_ne1 hβ₁_1
      rcases hinc₂ e₁ ha with h | h
      · exact h13 h
      · exact h14 h

  
  have hCollarRay4DLift : ∀ (s : Fin (2 * k)) (μ : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (T_s : ℕ × ℕ × ℕ) (w_s : ℝ × ℝ × ℝ),
        T_s ∈ hexPolarTriangles R ∧
        IsBarycentric3 w_s ∧
        plEvalTri X T_s w_s = ((1 - μ) • VStar + μ • Q_star s, tStar) ∧
        plTriWeight T_s w_s v₀ = 1 - μ ∧
        ∀ u : ℕ, plTriWeight T_s w_s u = (1 - μ) * deltaV v₀ u + μ * edgeWt (bdyEdges s) u := by
    intro s μ hμ
    obtain ⟨T_s, hTs, hv₀_mem, he1_mem, he2_mem⟩ := hBdyStar s
    obtain ⟨hb_ne1, hb_ne2, hb_hi, hb_lo⟩ := hBdyProps s
    have he_act : IsActEdge (bdyEdges s) := ⟨hb_hi, hb_lo⟩
    obtain ⟨hbw_v, hev_v, hwt_v⟩ := hCornerProps T_s hTs v₀ hv₀_mem
    obtain ⟨w_e, hbw_e, hev_e, hwt_e⟩ := hEdgeLift T_s hTs (bdyEdges s) he_act he1_mem he2_mem
    have hμ0 : 0 ≤ μ := hμ.1
    have hμ1 : 0 ≤ 1 - μ := by linarith [hμ.2]
    obtain ⟨hbw, hev, hwt⟩ := hBaryComb2 T_s (eCorner T_s v₀) w_e (1 - μ) μ
      hbw_v hbw_e hμ1 hμ0 (by ring)
    have hwt_all : ∀ u : ℕ, plTriWeight T_s (baryComb2 (1 - μ) (eCorner T_s v₀) μ w_e) u =
        (1 - μ) * deltaV v₀ u + μ * edgeWt (bdyEdges s) u := by
      intro u
      rw [hwt u, hwt_v u, hwt_e u]
    refine ⟨T_s, baryComb2 (1 - μ) (eCorner T_s v₀) μ w_e, hTs, hbw, ?_, ?_, hwt_all⟩
    · rw [hev, hev_v, hev_e]
      apply Prod.ext
      · rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        change (1 - μ) * tStar + μ * tStar = tStar
        ring
    · rw [hwt_all v₀]
      have hd0 : deltaV v₀ v₀ = 1 := by simp [deltaV]
      have he0 : edgeWt (bdyEdges s) v₀ = 0 :=
        hEdgeWtZero (bdyEdges s) v₀ (Ne.symm hb_ne1) (Ne.symm hb_ne2)
      rw [hd0, he0]
      ring

  have hExtPairVsLegs : ∀ (e₁ e₂ : ℕ × ℕ), ValidExtPair e₁ e₂ → ∀ s : Fin (2 * k),
      let seg := segment ℝ (plLevelPt X tStar e₁) (plLevelPt X tStar e₂)
      Disjoint seg (segment ℝ (Z_pt s) (W_pt s)) ∧
      seg ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {Q_star s} ∧
      (e₁ ≠ bdyEdges s → e₂ ≠ bdyEdges s →
        Disjoint seg (segment ℝ (W_pt s) (Q_star s))) := by
    intro e₁ e₂ hvp s
    rcases hρ with ⟨hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt⟩
    have hOuterCommon : ∀ p : R3,
        p ∈ segment ℝ (plLevelPt X tStar e₁) (plLevelPt X tStar e₂) →
        p ∈ segment ℝ (W_pt s) (Q_star s) →
        p = Q_star s ∧ (bdyEdges s = e₁ ∨ bdyEdges s = e₂) := by
      intro p hp₁ hp₂
      rw [segment_eq_image] at hp₁ hp₂
      rcases hp₁ with ⟨β, hβ, rfl⟩
      rcases hp₂ with ⟨τ, hτ, hp_eq⟩
      dsimp only at hp_eq ⊢
      let μ : ℝ := (1 - τ) * ρ_out + τ
      have h1mμ : 1 - μ = (1 - τ) * (1 - ρ_out) := by dsimp [μ]; ring
      have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
          nlinarith [hτ.1]
        · have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
          nlinarith
      have hp_ray : (1 - τ) • W_pt s + τ • Q_star s = (1 - μ) • VStar + μ • Q_star s := by
        dsimp only [W_pt]
        have hc2 : (1 - τ) * ρ_out + τ = μ := rfl
        calc (1 - τ) • ((1 - ρ_out) • VStar + ρ_out • Q_star s) + τ • Q_star s
            = ((1 - τ) * (1 - ρ_out)) • VStar + ((1 - τ) * ρ_out + τ) • Q_star s := by
                simp only [smul_add, add_smul, mul_smul]; abel
          _ = (1 - μ) • VStar + μ • Q_star s := by
                rw [← h1mμ, hc2]
      obtain ⟨T₁, w₁, hT₁, hbw₁, hevw₁, hwtw₁, hw₁_v₀, hinc₁, _, _⟩ :=
        hNonStarSegLift e₁ e₂ hvp β hβ
      obtain ⟨T_s, w_s, hTs, hbw_s, hev_s, hws_v₀, hws_all⟩ :=
        hCollarRay4DLift s μ hμ_mem
      have hev_eq : plEvalTri X T₁ w₁ = plEvalTri X T_s w_s := by
        rw [hevw₁, hev_s, ← hp_ray, hp_eq]
      have hv₀_eq : (0 : ℝ) = 1 - μ := by
        rw [← hw₁_v₀, ← hwtw₁ v₀, ← hws_v₀]
        exact hInj4 T₁ hT₁ w₁ hbw₁ T_s hTs w_s hbw_s hev_eq v₀
      have hτ_eq1 : τ = 1 := by nlinarith [hv₀_eq, h1mμ]
      have hμ_eq1 : μ = 1 := by linarith [hv₀_eq]
      have hp_q : (1 - β) • plLevelPt X tStar e₁ + β • plLevelPt X tStar e₂ = Q_star s := by
        rw [← hp_eq, hτ_eq1]
        simp
      have hW_eq : (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) = edgeWt (bdyEdges s) := by
        funext u
        rw [← hwtw₁ u, hInj4 T₁ hT₁ w₁ hbw₁ T_s hTs w_s hbw_s hev_eq u, hws_all u, hμ_eq1]
        ring
      have he_act : IsActEdge (bdyEdges s) := ⟨(hBdyProps s).2.2.1, (hBdyProps s).2.2.2⟩
      have ha : ActPair (fun u => (1 - β) * edgeWt e₁ u + β * edgeWt e₂ u) (bdyEdges s) := by
        rw [hW_eq]
        exact (hEdgeActPair (bdyEdges s) he_act (bdyEdges s)).mpr rfl
      exact ⟨hp_q, hinc₁ (bdyEdges s) ha⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [segment_eq_image] at hp₁ hp₂
      rcases hp₁ with ⟨β, hβ, rfl⟩
      rcases hp₂ with ⟨τ, hτ, hp_eq⟩
      dsimp only at hp_eq
      let μ : ℝ := (1 - τ) * ρ_in + τ * ρ_out
      have hμ_lt1 : μ < 1 := by
        have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
        have hle : μ ≤ (1 - τ) * ρ_out + τ * ρ_out := by dsimp [μ]; nlinarith [hτ.1]
        linarith
      have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, hμ_lt1.le⟩
        have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
        dsimp [μ]; nlinarith [hτ.1]
      have hp_ray : (1 - τ) • Z_pt s + τ • W_pt s = (1 - μ) • VStar + μ • Q_star s := by
        dsimp only [Z_pt, W_pt]
        have hc1 : (1 - τ) * (1 - ρ_in) + τ * (1 - ρ_out) = 1 - μ := by dsimp [μ]; ring
        have hc2 : (1 - τ) * ρ_in + τ * ρ_out = μ := rfl
        calc (1 - τ) • ((1 - ρ_in) • VStar + ρ_in • Q_star s) +
              τ • ((1 - ρ_out) • VStar + ρ_out • Q_star s)
            = ((1 - τ) * (1 - ρ_in) + τ * (1 - ρ_out)) • VStar +
              ((1 - τ) * ρ_in + τ * ρ_out) • Q_star s := by
                simp only [smul_add, add_smul, mul_smul]; abel
          _ = (1 - μ) • VStar + μ • Q_star s := by
                rw [hc1, hc2]
      obtain ⟨T₁, w₁, hT₁, hbw₁, hevw₁, hwtw₁, hw₁_v₀, _, _, _⟩ :=
        hNonStarSegLift e₁ e₂ hvp β hβ
      obtain ⟨T_s, w_s, hTs, hbw_s, hev_s, hws_v₀, _⟩ :=
        hCollarRay4DLift s μ hμ_mem
      have hev_eq : plEvalTri X T₁ w₁ = plEvalTri X T_s w_s := by
        rw [hevw₁, hev_s, ← hp_ray, hp_eq]
      have hv₀_eq : (0 : ℝ) = 1 - μ := by
        rw [← hw₁_v₀, ← hwtw₁ v₀, ← hws_v₀]
        exact hInj4 T₁ hT₁ w₁ hbw₁ T_s hTs w_s hbw_s hev_eq v₀
      linarith
    · intro p ⟨hp₁, hp₂⟩
      exact Set.mem_singleton_iff.mpr (hOuterCommon p hp₁ hp₂).1
    · intro hne₁ hne₂
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rcases (hOuterCommon p hp₁ hp₂).2 with h | h
      · exact hne₁ h.symm
      · exact hne₂ h.symm

  
  have hExtLen : ∀ j : Fin k, (extPts j).length = (extChains j).length :=
    fun j => List.length_map _

  have hExtGet : ∀ (j : Fin k) (d : ℕ), d < (extChains j).length →
      (extPts j).getD d 0 = plLevelPt X tStar ((extChains j).getD d (0, 0)) := by
    intro j d hd
    have hd' : d < (extPts j).length := by rwa [hExtLen j]
    rw [List.getD_eq_getElem _ 0 hd', List.getD_eq_getElem _ (0, 0) hd]
    simp [extPts]

  have hExtValidAt : ∀ (j : Fin k) (d : ℕ), d + 1 < (extChains j).length →
      ValidExtPair ((extChains j).getD d (0, 0)) ((extChains j).getD (d + 1) (0, 0)) := by
    intro j d hd
    have hp_d := (hExtProps j).2.2.2.1 d (by omega)
    have hp_d1 := (hExtProps j).2.2.2.1 (d + 1) hd
    exact ⟨⟨hp_d.2.1, hp_d.2.2.1⟩, ⟨hp_d1.2.1, hp_d1.2.2.1⟩, (hExtProps j).2.2.2.2 d hd⟩

  have hExtMemAt : ∀ (j : Fin k) (d : ℕ), d < (extChains j).length →
      (extChains j).getD d (0, 0) ∈ extChains j := by
    intro j d hd
    rw [List.getD_eq_getElem _ (0, 0) hd]
    exact List.getElem_mem hd

  have mod_lt2 : ∀ m n : ℕ, 0 < m → n < 2 * m →
      n % m = if n < m then n else n - m := by
    intro m n _ hn2
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hge : m ≤ n := by omega
      have hsub : n - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]

  have hBgLenEq : bgBase.length = bgCycles.length := List.length_map _

  have hBgCycGet : ∀ (b : ℕ) (hb : b < bgCycles.length),
      bgBase.getD b [] = (bgCycles[b]'hb).map (plLevelPt X tStar) := by
    intro b hb
    have hb' : b < bgBase.length := by rwa [hBgLenEq]
    rw [List.getD_eq_getElem _ [] hb']
    simp [bgBase]

  have hBgEdgeMem : ∀ (cyc : List (ℕ × ℕ)) (idx : ℕ), idx < cyc.length →
      cyc.getD idx (0, 0) ∈ cyc := by
    intro cyc idx hidx
    rw [List.getD_eq_getElem _ (0, 0) hidx]
    exact List.getElem_mem hidx

  have hBgValidAt : ∀ cyc ∈ bgCycles, ∀ idx < cyc.length,
      ValidExtPair (cyc.getD idx (0, 0)) (cyc.getD ((idx + 1) % cyc.length) (0, 0)) := by
    intro cyc hcyc idx hidx
    obtain ⟨hlen3, _, he_props, htri⟩ := hBgProps cyc hcyc
    have hidx' : (idx + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    have hp1 := he_props _ (hBgEdgeMem cyc idx hidx)
    have hp2 := he_props _ (hBgEdgeMem cyc _ hidx')
    exact ⟨⟨hp1.2.1, hp1.2.2.1⟩, ⟨hp2.2.1, hp2.2.2.1⟩, htri idx hidx⟩

  have hBgIdxInj : ∀ cyc ∈ bgCycles, ∀ i₁ < cyc.length, ∀ i₂ < cyc.length,
      cyc.getD i₁ (0, 0) = cyc.getD i₂ (0, 0) → i₁ = i₂ := by
    intro cyc hcyc i₁ hi₁ i₂ hi₂ heq
    have hnd := (hBgProps cyc hcyc).2.1
    rw [List.getD_eq_getElem _ (0, 0) hi₁, List.getD_eq_getElem _ (0, 0) hi₂] at heq
    exact (hnd.getElem_inj_iff).mp heq

  
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩

  
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      rw [hExtLen j] at hd
      rw [hExtGet j d (by omega), hExtGet j (d + 1) hd]
      refine hExtEdgeNe _ _ (hExtValidAt j d hd) ?_
      intro heq
      have h := (hExtInj j j d (by omega) (d + 1) hd heq).2
      omega
    · intro d hd
      rw [hExtLen j] at hd
      rw [hExtGet j d (by omega), hExtGet j (d + 1) (by omega), hExtGet j (d + 2) hd]
      refine hExtSegAdj _ _ _ (hExtValidAt j d (by omega)) (hExtValidAt j (d + 1) hd) ?_ ?_
      · intro heq; have := (hExtInj j j d (by omega) (d + 1) (by omega) heq).2; omega
      · intro heq; have := (hExtInj j j d (by omega) (d + 2) hd heq).2; omega
    · intro d₁ d₂ hd12 hd2
      rw [hExtLen j] at hd2
      rw [hExtGet j d₁ (by omega), hExtGet j (d₁ + 1) (by omega),
          hExtGet j d₂ (by omega), hExtGet j (d₂ + 1) hd2]
      refine hExtSegDisj _ _ _ _ (hExtValidAt j d₁ (by omega)) (hExtValidAt j d₂ hd2)
        ?_ ?_ ?_ ?_
      · intro heq; have := (hExtInj j j d₁ (by omega) d₂ (by omega) heq).2; omega
      · intro heq; have := (hExtInj j j d₁ (by omega) (d₂ + 1) hd2 heq).2; omega
      · intro heq; have := (hExtInj j j (d₁ + 1) (by omega) d₂ (by omega) heq).2; omega
      · intro heq; have := (hExtInj j j (d₁ + 1) (by omega) (d₂ + 1) hd2 heq).2; omega

  
  · intro j₁ j₂ hj d₁ d₂ hd₁ hd₂
    rw [hExtLen j₁] at hd₁
    rw [hExtLen j₂] at hd₂
    rw [hExtGet j₁ d₁ (by omega), hExtGet j₁ (d₁ + 1) hd₁,
        hExtGet j₂ d₂ (by omega), hExtGet j₂ (d₂ + 1) hd₂]
    refine hExtSegDisj _ _ _ _ (hExtValidAt j₁ d₁ hd₁) (hExtValidAt j₂ d₂ hd₂)
      ?_ ?_ ?_ ?_
    · intro heq; exact hj (hExtInj j₁ j₂ d₁ (by omega) d₂ (by omega) heq).1
    · intro heq; exact hj (hExtInj j₁ j₂ d₁ (by omega) (d₂ + 1) hd₂ heq).1
    · intro heq; exact hj (hExtInj j₁ j₂ (d₁ + 1) hd₁ d₂ (by omega) heq).1
    · intro heq; exact hj (hExtInj j₁ j₂ (d₁ + 1) hd₁ (d₂ + 1) hd₂ heq).1

  
  · intro b hb
    have hb_c : b < bgCycles.length := by rwa [hBgLenEq] at hb
    set cyc := bgCycles[b]'hb_c
    have hcyc_mem : cyc ∈ bgCycles := List.getElem_mem hb_c
    obtain ⟨hm3, _, _, _⟩ := hBgProps cyc hcyc_mem
    rw [hBgCycGet b hb_c]
    set P := cyc.map (plLevelPt X tStar)
    have hPlen : P.length = cyc.length := List.length_map _
    have hPget : ∀ (idx : ℕ) (hP : idx < P.length),
        P[idx]'hP = plLevelPt X tStar (cyc.getD idx (0, 0)) := by
      intro idx hP
      have hc : idx < cyc.length := by rwa [← hPlen]
      rw [List.getD_eq_getElem _ (0, 0) hc]
      simp [P]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi_c : i.val < cyc.length := by omega
      have hi1_lt : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [hPget i.val i.isLt, hPget _ hi1_lt]
      simp only [hPlen]
      refine hExtEdgeNe _ _ (hBgValidAt cyc hcyc_mem i.val hi_c) ?_
      intro heq
      have hidx_eq := hBgIdxInj cyc hcyc_mem i.val hi_c ((i.val + 1) % cyc.length)
        (Nat.mod_lt _ (by omega)) heq
      rw [mod_lt2 cyc.length (i.val + 1) (by omega) (by omega)] at hidx_eq
      split_ifs at hidx_eq <;> omega
    · intro i
      have hi_c : i.val < cyc.length := by omega
      have hi1_P : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      have hi2_P : (i.val + 2) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [hPget i.val i.isLt, hPget _ hi1_P, hPget _ hi2_P]
      simp only [hPlen]
      set m := cyc.length
      have hi1_c : (i.val + 1) % m < m := Nat.mod_lt _ (by omega)
      have hi2_c : (i.val + 2) % m < m := Nat.mod_lt _ (by omega)
      have hsucc_eq : ((i.val + 1) % m + 1) % m = (i.val + 2) % m := by
        rw [mod_lt2 m ((i.val + 1) % m + 1) (by omega) (by omega),
            mod_lt2 m (i.val + 1) (by omega) (by omega),
            mod_lt2 m (i.val + 2) (by omega) (by omega)]
        split_ifs <;> omega
      have hvp2 : ValidExtPair (cyc.getD ((i.val + 1) % m) (0, 0))
          (cyc.getD ((i.val + 2) % m) (0, 0)) := by
        rw [← hsucc_eq]
        exact hBgValidAt cyc hcyc_mem ((i.val + 1) % m) hi1_c
      refine hExtSegAdj _ _ _ (hBgValidAt cyc hcyc_mem i.val hi_c) hvp2 ?_ ?_
      · intro heq
        have hidx := hBgIdxInj cyc hcyc_mem i.val hi_c _ hi1_c heq
        rw [mod_lt2 m (i.val + 1) (by omega) (by omega)] at hidx
        split_ifs at hidx <;> omega
      · intro heq
        have hidx := hBgIdxInj cyc hcyc_mem i.val hi_c _ hi2_c heq
        rw [mod_lt2 m (i.val + 2) (by omega) (by omega)] at hidx
        split_ifs at hidx <;> omega
    · intro i j hij hij1 hji1
      have hi_c : i.val < cyc.length := by omega
      have hj_c : j.val < cyc.length := by omega
      have hi1_P : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      have hj1_P : (j.val + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [hPget i.val i.isLt, hPget _ hi1_P, hPget j.val j.isLt, hPget _ hj1_P]
      simp only [hPlen] at hij1 hji1 ⊢
      set m := cyc.length
      have hi1_c : (i.val + 1) % m < m := Nat.mod_lt _ (by omega)
      have hj1_c : (j.val + 1) % m < m := Nat.mod_lt _ (by omega)
      refine hExtSegDisj _ _ _ _
        (hBgValidAt cyc hcyc_mem i.val hi_c) (hBgValidAt cyc hcyc_mem j.val hj_c)
        ?_ ?_ ?_ ?_
      · intro heq; exact hij (hBgIdxInj cyc hcyc_mem i.val hi_c j.val hj_c heq)
      · intro heq; exact hji1 (hBgIdxInj cyc hcyc_mem i.val hi_c _ hj1_c heq).symm
      · intro heq; exact hij1 (hBgIdxInj cyc hcyc_mem _ hi1_c j.val hj_c heq)
      · intro heq
        have hidx := hBgIdxInj cyc hcyc_mem _ hi1_c _ hj1_c heq
        rw [mod_lt2 m (i.val + 1) (by omega) (by omega),
            mod_lt2 m (j.val + 1) (by omega) (by omega)] at hidx
        split_ifs at hidx <;> omega

  
  · intro b₁ hb₁ b₂ hb₂ hb12 d₁ hd₁ d₂ hd₂
    have hb₁_c : b₁ < bgCycles.length := by rwa [hBgLenEq] at hb₁
    have hb₂_c : b₂ < bgCycles.length := by rwa [hBgLenEq] at hb₂
    dsimp only
    rw [hBgCycGet b₁ hb₁_c] at hd₁ ⊢
    rw [hBgCycGet b₂ hb₂_c] at hd₂ ⊢
    simp only [List.length_map] at hd₁ hd₂ ⊢
    set cyc₁ := bgCycles[b₁]'hb₁_c
    set cyc₂ := bgCycles[b₂]'hb₂_c
    have hc₁_mem : cyc₁ ∈ bgCycles := List.getElem_mem hb₁_c
    have hc₂_mem : cyc₂ ∈ bgCycles := List.getElem_mem hb₂_c
    have hdisj_cyc : List.Disjoint cyc₁ cyc₂ := by
      have h := hBgPairDisj b₁ hb₁_c b₂ hb₂_c hb12
      rwa [List.getD_eq_getElem _ [] hb₁_c, List.getD_eq_getElem _ [] hb₂_c] at h
    have hGet₁ : ∀ m < cyc₁.length,
        (cyc₁.map (plLevelPt X tStar)).getD m 0 = plLevelPt X tStar (cyc₁.getD m (0, 0)) := by
      intro m hm
      have hm' : m < (cyc₁.map (plLevelPt X tStar)).length := by simpa using hm
      rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp
    have hGet₂ : ∀ m < cyc₂.length,
        (cyc₂.map (plLevelPt X tStar)).getD m 0 = plLevelPt X tStar (cyc₂.getD m (0, 0)) := by
      intro m hm
      have hm' : m < (cyc₂.map (plLevelPt X tStar)).length := by simpa using hm
      rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp
    have hd₁' : (d₁ + 1) % cyc₁.length < cyc₁.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hd₁)
    have hd₂' : (d₂ + 1) % cyc₂.length < cyc₂.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hd₂)
    rw [hGet₁ d₁ hd₁, hGet₁ _ hd₁', hGet₂ d₂ hd₂, hGet₂ _ hd₂']
    have hm11 := hBgEdgeMem cyc₁ d₁ hd₁
    have hm12 := hBgEdgeMem cyc₁ _ hd₁'
    have hm21 := hBgEdgeMem cyc₂ d₂ hd₂
    have hm22 := hBgEdgeMem cyc₂ _ hd₂'
    exact hExtSegDisj _ _ _ _
      (hBgValidAt cyc₁ hc₁_mem d₁ hd₁) (hBgValidAt cyc₂ hc₂_mem d₂ hd₂)
      (fun h => hdisj_cyc hm11 (h ▸ hm21))
      (fun h => hdisj_cyc hm11 (h ▸ hm22))
      (fun h => hdisj_cyc hm12 (h ▸ hm21))
      (fun h => hdisj_cyc hm12 (h ▸ hm22))

  
  · intro j d₁ hd₁ b hb d₂ hd₂
    rw [hExtLen j] at hd₁
    have hb_c : b < bgCycles.length := by rwa [hBgLenEq] at hb
    dsimp only
    rw [hBgCycGet b hb_c] at hd₂ ⊢
    rw [List.length_map] at hd₂ ⊢
    set cyc := bgCycles[b]'hb_c
    have hcyc_mem : cyc ∈ bgCycles := List.getElem_mem hb_c
    have hGetB : ∀ m < cyc.length,
        (cyc.map (plLevelPt X tStar)).getD m 0 = plLevelPt X tStar (cyc.getD m (0, 0)) := by
      intro m hm
      have hm' : m < (cyc.map (plLevelPt X tStar)).length := by simpa using hm
      rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp
    have hd₂' : (d₂ + 1) % cyc.length < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hd₂)
    rw [hExtGet j d₁ (by omega), hExtGet j (d₁ + 1) hd₁, hGetB d₂ hd₂, hGetB _ hd₂']
    have he1 := hExtMemAt j d₁ (by omega)
    have he2 := hExtMemAt j (d₁ + 1) hd₁
    have hc1 := hBgEdgeMem cyc d₂ hd₂
    have hc2 := hBgEdgeMem cyc _ hd₂'
    exact hExtSegDisj _ _ _ _
      (hExtValidAt j d₁ hd₁) (hBgValidAt cyc hcyc_mem d₂ hd₂)
      (fun h => hExtBgDisj j _ he1 cyc hcyc_mem (h ▸ hc1))
      (fun h => hExtBgDisj j _ he1 cyc hcyc_mem (h ▸ hc2))
      (fun h => hExtBgDisj j _ he2 cyc hcyc_mem (h ▸ hc1))
      (fun h => hExtBgDisj j _ he2 cyc hcyc_mem (h ▸ hc2))

  
  · intro j d hd s
    have hd_c : d + 1 < (extChains j).length := by rwa [← hExtLen j]
    obtain ⟨hInDisj, hOutSub, hOutDisj⟩ :=
      hExtPairVsLegs _ _ (hExtValidAt j d hd_c) s
    dsimp only
    rw [hExtGet j d (by omega), hExtGet j (d + 1) hd_c]
    refine ⟨hInDisj, ?_⟩
    split_ifs with hc₁ hc₂
    · exact hOutSub
    · exact hOutSub
    · apply hOutDisj
      · by_cases hd0 : d = 0
        · intro heq
          subst hd0
          rw [(hExtProps j).2.1] at heq
          have hfin := hBdyInj heq
          have hsval : 2 * j.val + 1 = s.val := congrArg Fin.val hfin
          exact hc₁ ⟨rfl, hsval.symm⟩
        · exact ((hExtProps j).2.2.2.1 d (by omega)).2.2.2 (by omega) hd_c s
      · by_cases hdL : d + 2 = (extChains j).length
        · intro heq
          have hd1_eq : d + 1 = (extChains j).length - 1 := by omega
          rw [hd1_eq, (hExtProps j).2.2.1] at heq
          have hfin := hBdyInj heq
          have hsval : 2 * (nextIn j).val = s.val := congrArg Fin.val hfin
          exact hc₂ ⟨by rw [hExtLen j]; exact hdL, hsval.symm⟩
        · exact ((hExtProps j).2.2.2.1 (d + 1) hd_c).2.2.2 (by omega) (by omega) s

  
  · intro b hb d hd s
    have hb_c : b < bgCycles.length := by rwa [hBgLenEq] at hb
    dsimp only
    rw [hBgCycGet b hb_c] at hd ⊢
    rw [List.length_map] at hd ⊢
    set cyc := bgCycles[b]'hb_c
    have hcyc_mem : cyc ∈ bgCycles := List.getElem_mem hb_c
    have hGetB : ∀ m < cyc.length,
        (cyc.map (plLevelPt X tStar)).getD m 0 = plLevelPt X tStar (cyc.getD m (0, 0)) := by
      intro m hm
      have hm' : m < (cyc.map (plLevelPt X tStar)).length := by simpa using hm
      rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp
    have hd' : (d + 1) % cyc.length < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hd)
    rw [hGetB d hd, hGetB _ hd']
    obtain ⟨hInDisj, _, hOutDisj⟩ := hExtPairVsLegs _ _ (hBgValidAt cyc hcyc_mem d hd) s
    have hne1 := ((hBgProps cyc hcyc_mem).2.2.1 _ (hBgEdgeMem cyc d hd)).2.2.2 s
    have hne2 := ((hBgProps cyc hcyc_mem).2.2.1 _ (hBgEdgeMem cyc _ hd')).2.2.2 s
    exact ⟨hInDisj, hOutDisj hne1 hne2⟩


theorem star_collar_legs_and_three_wirings_sep (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (hk : k = 2 ∨ k = 3)
    (ρ_out ρ_in : ℝ)
    (bdyEdges : Fin (2 * k) → ℕ × ℕ)
    (lowRuns highRuns : Fin k → List ℕ)
    (hρ : 0 < ρ_out ∧ ρ_out < 1 / 8 ∧ 0 < ρ_in ∧ ρ_in < ρ_out / 4)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hStarFlatXY : ∀ t₁ ∈ hexPolarTriangles R, v₀ ∈ [t₁.1, t₁.2.1, t₁.2.2] →
      ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v₀ ∈ [t₂.1, t₂.2.1, t₂.2.2] →
      ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hBdyInj : Function.Injective bdyEdges)
    (hBdyProps : ∀ s : Fin (2 * k),
      (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
      (X v₀).2 < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < (X v₀).2)
    (hRunProps : ∀ j : Fin k,
      1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
      (k = 3 → (lowRuns j).length = 1 ∧ (highRuns j).length = 1) ∧
      (∀ u ∈ lowRuns j, u ≠ v₀ ∧ (X u).2 < (X v₀).2) ∧
      (∀ w ∈ highRuns j, w ≠ v₀ ∧ (X v₀).2 < (X w).2))
    (hRunDisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      List.Disjoint (lowRuns j₁) (lowRuns j₂) ∧ List.Disjoint (highRuns j₁) (highRuns j₂))
    (hRunStar :
      let hk_pos := Nat.pos_of_ne_zero (by cases hk <;> omega)
      ∀ j : Fin k,
        let eIn := bdyEdges ⟨2 * j.val, by omega⟩
        let eOut := bdyEdges ⟨2 * j.val + 1, by omega⟩
        let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        let eInNext := bdyEdges ⟨2 * jNext.val, by omega⟩
        (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
        (lowRuns j).getD 0 0 = eIn.2 ∧
        (lowRuns j).getD ((lowRuns j).length - 1) 0 = eOut.2 ∧
        (highRuns j).getD 0 0 = eOut.1 ∧
        (highRuns j).getD ((highRuns j).length - 1) 0 = eInNext.1 ∧
        triMemStar R v₀ eIn.1 ((lowRuns j).getD 0 0) ∧
        triMemStar R v₀ ((lowRuns j).getD ((lowRuns j).length - 1) 0) eOut.1 ∧
        triMemStar R v₀ ((highRuns j).getD ((highRuns j).length - 1) 0) eInNext.2 ∧
        (∀ r : ℕ, r + 1 < (lowRuns j).length →
          triMemStar R v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0)) ∧
        (∀ r : ℕ, r + 1 < (highRuns j).length →
          triMemStar R v₀ ((highRuns j).getD r 0) ((highRuns j).getD (r + 1) 0))) :
    let hk_pos := Nat.pos_of_ne_zero (by cases hk <;> omega)
    let j0 : Fin k := ⟨0, hk_pos⟩
    let tStar := (X v₀).2
    let VStar := (X v₀).1
    let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (bdyEdges s)
    let W_pt := fun s : Fin (2 * k) => (1 - ρ_out) • VStar + ρ_out • Q_star s
    let Z_pt := fun s : Fin (2 * k) => (1 - ρ_in) • VStar + ρ_in • Q_star s
    let S_pt := fun u : ℕ => (1 - ρ_in / 2) • VStar + (ρ_in / 2) • (X u).1
    ∀ (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      ((∀ j : Fin k, inOf j = j ∧ chFn j = (lowRuns j).map S_pt) ∨
       (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j = ((highRuns j).reverse).map S_pt) ∨
       (k = 3 ∧
         inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = j0 ∧
         chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
         inOf j0 = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j0 = ((highRuns j0).reverse).map S_pt ∧
         inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
      let chordChain := fun j' : Fin k =>
        [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]
      (∀ s : Fin (2 * k),
        Z_pt s ≠ W_pt s ∧ W_pt s ≠ Q_star s ∧
        segment ℝ (Z_pt s) (W_pt s) ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {W_pt s}) ∧
      (∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
        Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (Z_pt s₂) (W_pt s₂)) ∧
        Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (W_pt s₂) (Q_star s₂)) ∧
        Disjoint (segment ℝ (W_pt s₁) (Q_star s₁)) (segment ℝ (W_pt s₂) (Q_star s₂))) ∧
      (∀ s : Fin (2 * k), ∀ j' : Fin k, ∀ a : ℕ, a + 1 < (chordChain j').length →
        let segC := segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0)
        Disjoint (segment ℝ (W_pt s) (Q_star s)) segC ∧
        (if a = 0 ∧ s.val = 2 * (inOf j').val then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else if a = (chFn j').length ∧ s.val = 2 * j'.val + 1 then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else
          Disjoint (segment ℝ (Z_pt s) (W_pt s)) segC)) ∧
      (∀ j' : Fin k,
        (∀ a : ℕ, a + 1 < (chordChain j').length →
          (chordChain j').getD a 0 ≠ (chordChain j').getD (a + 1) 0) ∧
        (∀ a : ℕ, a + 2 < (chordChain j').length →
          segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0) ∩
            segment ℝ ((chordChain j').getD (a + 1) 0) ((chordChain j').getD (a + 2) 0) ⊆
            {(chordChain j').getD (a + 1) 0}) ∧
        (∀ a₁ a₂ : ℕ, a₁ + 1 < a₂ → a₂ + 1 < (chordChain j').length →
          Disjoint
            (segment ℝ ((chordChain j').getD a₁ 0) ((chordChain j').getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j').getD a₂ 0) ((chordChain j').getD (a₂ + 1) 0)))) ∧
      (∀ j'₁ j'₂ : Fin k, j'₁ ≠ j'₂ →
        ∀ a₁ a₂ : ℕ, a₁ + 1 < (chordChain j'₁).length → a₂ + 1 < (chordChain j'₂).length →
          Disjoint
            (segment ℝ ((chordChain j'₁).getD a₁ 0) ((chordChain j'₁).getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j'₂).getD a₂ 0) ((chordChain j'₂).getD (a₂ + 1) 0))) :=
by
  intro hk_pos j0 tStar VStar Q_star W_pt Z_pt S_pt
  rcases hρ with ⟨hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt⟩
  have hρ_in_lt_out : ρ_in < ρ_out := by linarith
  have hρ_out_lt1 : ρ_out < 1 := by linarith
  have hρ_in_lt1 : ρ_in < 1 := by linarith

  
  let delta : ℕ → ℕ → ℝ := fun v u => if u = v then 1 else 0
  let InStarTri : ℕ → ℕ → Prop := fun a b =>
    ∃ T ∈ hexPolarTriangles R,
      v₀ ∈ [T.1, T.2.1, T.2.2] ∧ a ∈ [T.1, T.2.1, T.2.2] ∧ b ∈ [T.1, T.2.1, T.2.2]
  let HasStarWt : R3 → (ℕ → ℝ) → Prop := fun p W =>
    ∃ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] ∧
      ∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧
        (plEvalTri X T w).1 = p ∧
        ∀ u : ℕ, plTriWeight T w u = W u

  have hWt3_0 : ∀ {a b : ℕ} (c₀ c_a c_b : ℝ), a ≠ v₀ → b ≠ v₀ →
      c₀ * delta v₀ v₀ + c_a * delta a v₀ + c_b * delta b v₀ = c₀ := by
    intro a b c₀ c_a c_b ha hb
    simp [delta, Ne.symm ha, Ne.symm hb]

  have hWt3_1 : ∀ {a b : ℕ} (c₀ c_a c_b : ℝ), a ≠ v₀ → a ≠ b →
      c₀ * delta v₀ a + c_a * delta a a + c_b * delta b a = c_a := by
    intro a b c₀ c_a c_b ha hab
    simp [delta, ha, hab]

  have hWt3_2 : ∀ {a b : ℕ} (c₀ c_a c_b : ℝ), b ≠ v₀ → b ≠ a →
      c₀ * delta v₀ b + c_a * delta a b + c_b * delta b b = c_b := by
    intro a b c₀ c_a c_b hb hba
    simp [delta, hb, hba]

  have hWt3_out : ∀ {a b u : ℕ} (c₀ c_a c_b : ℝ), u ≠ v₀ → u ≠ a → u ≠ b →
      c₀ * delta v₀ u + c_a * delta a u + c_b * delta b u = 0 := by
    intro a b u c₀ c_a c_b hu0 hua hub
    simp [delta, hu0, hua, hub]

  have hInStarSymm : ∀ {a b : ℕ}, InStarTri a b → InStarTri b a := by
    rintro a b ⟨T, hT, hv, ha, hb⟩
    exact ⟨T, hT, hv, hb, ha⟩

  have hTriMemToStar : ∀ {a b : ℕ}, triMemStar R v₀ a b → InStarTri a b := by
    intro a b h
    rcases h with h1 | h2 | h3
    · exact ⟨(v₀, a, b), h1, by simp, by simp, by simp⟩
    · exact ⟨(a, b, v₀), h2, by simp, by simp, by simp⟩
    · exact ⟨(b, v₀, a), h3, by simp, by simp, by simp⟩

  have hStarWtEq : ∀ {p₁ p₂ : R3} {W₁ W₂ : ℕ → ℝ},
      HasStarWt p₁ W₁ → HasStarWt p₂ W₂ → p₁ = p₂ → ∀ u : ℕ, W₁ u = W₂ u := by
    rintro p₁ p₂ W₁ W₂ ⟨T₁, hT₁, hv₁, w₁, hb₁, hp₁, hW₁⟩ ⟨T₂, hT₂, hv₂, w₂, hb₂, hp₂, hW₂⟩ hp u
    have hxy : projXY (plEvalTri X T₁ w₁).1 = projXY (plEvalTri X T₂ w₂).1 := by
      rw [hp₁, hp₂, hp]
    rw [← hW₁ u, ← hW₂ u]
    exact hStarFlatXY T₁ hT₁ hv₁ w₁ hb₁ T₂ hT₂ hv₂ w₂ hb₂ hxy u

  have hTri3Wt : ∀ (a b : ℕ) (c₀ c_a c_b : ℝ),
      InStarTri a b → 0 ≤ c₀ → 0 ≤ c_a → 0 ≤ c_b → c₀ + c_a + c_b = 1 →
      HasStarWt (c₀ • VStar + c_a • (X a).1 + c_b • (X b).1)
        (fun u => c₀ * delta v₀ u + c_a * delta a u + c_b * delta b u) := by
    intro a b c₀ c_a c_b ⟨T, hT, hv, ha, hb⟩ hc₀ hca hcb hsum
    have hnd := hTriNd T hT
    have hne12 : T.1 ≠ T.2.1 := fun h => by rw [h] at hnd; simp at hnd
    have hne13 : T.1 ≠ T.2.2 := fun h => by rw [h] at hnd; simp at hnd
    have hne23 : T.2.1 ≠ T.2.2 := fun h => by rw [h] at hnd; simp at hnd
    let eC : ℕ → ℝ × ℝ × ℝ := fun x =>
      (if x = T.1 then 1 else 0, if x = T.2.1 then 1 else 0, if x = T.2.2 then 1 else 0)
    have heC_nn : ∀ x : ℕ, 0 ≤ (eC x).1 ∧ 0 ≤ (eC x).2.1 ∧ 0 ≤ (eC x).2.2 := by
      intro x; dsimp [eC]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
    have heC : ∀ x ∈ [T.1, T.2.1, T.2.2],
        (eC x).1 + (eC x).2.1 + (eC x).2.2 = 1 ∧
        (eC x).1 • (X T.1).1 + (eC x).2.1 • (X T.2.1).1 + (eC x).2.2 • (X T.2.2).1 = (X x).1 ∧
        ∀ u : ℕ, plTriWeight T (eC x) u = delta x u := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨by simp [eC, hne12, hne13], by simp [eC, hne12, hne13], ?_⟩
        intro u; simp [eC, plTriWeight, delta, hne12, hne13]
      · refine ⟨by simp [eC, Ne.symm hne12, hne23], by simp [eC, Ne.symm hne12, hne23], ?_⟩
        intro u; simp [eC, plTriWeight, delta, Ne.symm hne12, hne23]
      · refine ⟨by simp [eC, Ne.symm hne13, Ne.symm hne23],
          by simp [eC, Ne.symm hne13, Ne.symm hne23], ?_⟩
        intro u; simp [eC, plTriWeight, delta, Ne.symm hne13, Ne.symm hne23]
    obtain ⟨h0_1, h0_2, h0_3⟩ := heC_nn v₀
    obtain ⟨ha_1, ha_2, ha_3⟩ := heC_nn a
    obtain ⟨hb_1, hb_2, hb_3⟩ := heC_nn b
    obtain ⟨h0_s, h0_ev, h0_wt⟩ := heC v₀ hv
    obtain ⟨ha_s, ha_ev, ha_wt⟩ := heC a ha
    obtain ⟨hb_s, hb_ev, hb_wt⟩ := heC b hb
    let w : ℝ × ℝ × ℝ :=
      (c₀ * (eC v₀).1 + c_a * (eC a).1 + c_b * (eC b).1,
       c₀ * (eC v₀).2.1 + c_a * (eC a).2.1 + c_b * (eC b).2.1,
       c₀ * (eC v₀).2.2 + c_a * (eC a).2.2 + c_b * (eC b).2.2)
    refine ⟨T, hT, hv, w, ⟨by positivity, by positivity, by positivity, ?_⟩, ?_, ?_⟩
    · dsimp [w]; linear_combination c₀ * h0_s + c_a * ha_s + c_b * hb_s + hsum
    · have hpl : (plEvalTri X T w).1 =
          w.1 • (X T.1).1 + w.2.1 • (X T.2.1).1 + w.2.2 • (X T.2.2).1 := rfl
      dsimp only [VStar]
      rw [hpl, ← h0_ev, ← ha_ev, ← hb_ev]
      dsimp [w]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro u
      dsimp only
      rw [← h0_wt u, ← ha_wt u, ← hb_wt u]
      dsimp [w, plTriWeight]
      split_ifs <;> ring

  have hSegTri3Wt : ∀ (a b : ℕ) (P Q : R3) (p₀ p_a p_b q₀ q_a q_b τ : ℝ),
      InStarTri a b →
      0 ≤ p₀ → 0 ≤ p_a → 0 ≤ p_b → p₀ + p_a + p_b = 1 →
      P = p₀ • VStar + p_a • (X a).1 + p_b • (X b).1 →
      0 ≤ q₀ → 0 ≤ q_a → 0 ≤ q_b → q₀ + q_a + q_b = 1 →
      Q = q₀ • VStar + q_a • (X a).1 + q_b • (X b).1 →
      τ ∈ Set.Icc (0 : ℝ) 1 →
      HasStarWt ((1 - τ) • P + τ • Q)
        (fun u => ((1 - τ) * p₀ + τ * q₀) * delta v₀ u +
                  ((1 - τ) * p_a + τ * q_a) * delta a u +
                  ((1 - τ) * p_b + τ * q_b) * delta b u) := by
    intro a b P Q p₀ p_a p_b q₀ q_a q_b τ hTri hp₀ hpa hpb hps hP hq₀ hqa hqb hqs hQ ⟨hτ0, hτ1⟩
    have h1τ : 0 ≤ 1 - τ := by linarith
    have heq : (1 - τ) • P + τ • Q =
        ((1 - τ) * p₀ + τ * q₀) • VStar +
        ((1 - τ) * p_a + τ * q_a) • (X a).1 +
        ((1 - τ) * p_b + τ * q_b) • (X b).1 := by
      rw [hP, hQ]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact hTri3Wt a b _ _ _ hTri (by positivity) (by positivity) (by positivity)
      (by linear_combination (1 - τ) * hps + τ * hqs)

  have hZ_decomp : ∀ (s : Fin (2 * k)) (u₁ u₂ : ℕ) (c₁ c₂ : ℝ),
      Q_star s = c₁ • (X u₁).1 + c₂ • (X u₂).1 →
      Z_pt s = (1 - ρ_in) • VStar + (ρ_in * c₁) • (X u₁).1 + (ρ_in * c₂) • (X u₂).1 := by
    intro s u₁ u₂ c₁ c₂ hQ
    dsimp only [Z_pt]
    rw [hQ]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hS_right : ∀ u₁ u₂ : ℕ,
      S_pt u₂ = (1 - ρ_in / 2) • VStar + (0 : ℝ) • (X u₁).1 + (ρ_in / 2) • (X u₂).1 := by
    intro u₁ u₂; simp [S_pt]

  have hS_left : ∀ u₁ u₂ : ℕ,
      S_pt u₁ = (1 - ρ_in / 2) • VStar + (ρ_in / 2) • (X u₁).1 + (0 : ℝ) • (X u₂).1 := by
    intro u₁ u₂; simp [S_pt]

  have hV_decomp : ∀ u₁ u₂ : ℕ,
      VStar = (1 : ℝ) • VStar + (0 : ℝ) • (X u₁).1 + (0 : ℝ) • (X u₂).1 := by
    intro u₁ u₂; simp

  have hPosBlend : ∀ (τ a b : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 → 0 < a → 0 < b →
      0 < (1 - τ) * a + τ * b := by
    intro τ a b ⟨hτ0, hτ1⟩ ha hb
    by_cases h : τ ≤ 1 / 2
    · nlinarith
    · nlinarith

  
  have hBdyStar : ∀ s : Fin (2 * k), InStarTri (bdyEdges s).1 (bdyEdges s).2 := by
    intro s
    let j : Fin k := ⟨s.val / 2, by omega⟩
    rcases hRunStar j with ⟨_, _, hL0, hLL, _, _, hTriIn, hTriOut, _, _, _⟩
    by_cases hpar : s.val % 2 = 0
    · have hs : s = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hs]; rw [hL0] at hTriIn
      exact hTriMemToStar hTriIn
    · have hs : s = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hs]; rw [hLL] at hTriOut
      exact hInStarSymm (hTriMemToStar hTriOut)

  let edgeAlpha : ℕ × ℕ → ℝ := fun e => (tStar - (X e.2).2) / ((X e.1).2 - (X e.2).2)

  have hAlpha01 : ∀ s : Fin (2 * k),
      0 < edgeAlpha (bdyEdges s) ∧ edgeAlpha (bdyEdges s) < 1 := by
    intro s
    obtain ⟨_, _, h1, h2⟩ := hBdyProps s
    dsimp only [edgeAlpha, tStar]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

  let rayPt : Fin (2 * k) → ℝ → R3 := fun s μ => (1 - μ) • VStar + μ • Q_star s
  let rayWt : Fin (2 * k) → ℝ → ℕ → ℝ := fun s μ u =>
    (1 - μ) * delta v₀ u +
    (μ * edgeAlpha (bdyEdges s)) * delta (bdyEdges s).1 u +
    (μ * (1 - edgeAlpha (bdyEdges s))) * delta (bdyEdges s).2 u

  have hRayWt : ∀ (s : Fin (2 * k)) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      HasStarWt (rayPt s μ) (rayWt s μ) := by
    intro s μ hμ0 hμ1
    obtain ⟨hα0, hα1⟩ := hAlpha01 s
    have h1μ : 0 ≤ 1 - μ := by linarith
    have h1α : 0 ≤ 1 - edgeAlpha (bdyEdges s) := by linarith
    have heq : rayPt s μ =
        (1 - μ) • VStar +
        (μ * edgeAlpha (bdyEdges s)) • (X (bdyEdges s).1).1 +
        (μ * (1 - edgeAlpha (bdyEdges s))) • (X (bdyEdges s).2).1 := by
      dsimp only [rayPt, Q_star, plLevelPt, edgeAlpha]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact hTri3Wt _ _ _ _ _ (hBdyStar s) h1μ (by positivity) (by positivity) (by ring)

  have hRaySeg : ∀ (s : Fin (2 * k)) (μ₁ μ₂ τ : ℝ),
      (1 - τ) • rayPt s μ₁ + τ • rayPt s μ₂ = rayPt s ((1 - τ) * μ₁ + τ * μ₂) := by
    intro s μ₁ μ₂ τ
    dsimp only [rayPt]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hQ_ray : ∀ s : Fin (2 * k), Q_star s = rayPt s 1 := by
    intro s; simp [rayPt]

  have hRayWt_v0 : ∀ (s : Fin (2 * k)) (μ : ℝ), rayWt s μ v₀ = 1 - μ := by
    intro s μ
    obtain ⟨hne1, hne2, _, _⟩ := hBdyProps s
    exact hWt3_0 _ _ _ hne1 hne2

  have hRayInj : ∀ (s₁ s₂ : Fin (2 * k)) (μ₁ μ₂ : ℝ),
      0 < μ₁ → μ₁ ≤ 1 → 0 < μ₂ → μ₂ ≤ 1 →
      rayPt s₁ μ₁ = rayPt s₂ μ₂ → s₁ = s₂ ∧ μ₁ = μ₂ := by
    intro s₁ s₂ μ₁ μ₂ hμ₁0 hμ₁1 hμ₂0 hμ₂1 heq
    have hW := hStarWtEq (hRayWt s₁ μ₁ hμ₁0.le hμ₁1) (hRayWt s₂ μ₂ hμ₂0.le hμ₂1) heq
    have hμ_eq : μ₁ = μ₂ := by
      have hv := hW v₀
      rw [hRayWt_v0, hRayWt_v0] at hv
      linarith
    obtain ⟨he1_v0, he2_v0, he1_hi, he2_lo⟩ := hBdyProps s₁
    obtain ⟨_, _, hf1_hi, hf2_lo⟩ := hBdyProps s₂
    obtain ⟨hα₁0, hα₁1⟩ := hAlpha01 s₁
    have he12_ne : (bdyEdges s₁).1 ≠ (bdyEdges s₁).2 := by
      intro h; rw [h] at he1_hi; linarith
    have h_fst : (bdyEdges s₁).1 = (bdyEdges s₂).1 := by
      have hw1 := hW (bdyEdges s₁).1
      have hpos : 0 < rayWt s₁ μ₁ (bdyEdges s₁).1 := by
        dsimp only [rayWt]; rw [hWt3_1 _ _ _ he1_v0 he12_ne]; positivity
      rw [hw1] at hpos
      by_cases h : (bdyEdges s₁).1 = (bdyEdges s₂).1
      · exact h
      · by_cases h' : (bdyEdges s₁).1 = (bdyEdges s₂).2
        · exfalso; rw [h'] at he1_hi; linarith
        · exfalso; dsimp only [rayWt] at hpos; rw [hWt3_out _ _ _ he1_v0 h h'] at hpos; linarith
    have h_snd : (bdyEdges s₁).2 = (bdyEdges s₂).2 := by
      have hw2 := hW (bdyEdges s₁).2
      have hpos : 0 < rayWt s₁ μ₁ (bdyEdges s₁).2 := by
        dsimp only [rayWt]; rw [hWt3_2 _ _ _ he2_v0 (Ne.symm he12_ne)]; exact mul_pos hμ₁0 (by linarith)
      rw [hw2] at hpos
      by_cases h : (bdyEdges s₁).2 = (bdyEdges s₂).2
      · exact h
      · by_cases h' : (bdyEdges s₁).2 = (bdyEdges s₂).1
        · exfalso; rw [h'] at he2_lo; linarith
        · exfalso; dsimp only [rayWt] at hpos; rw [hWt3_out _ _ _ he2_v0 h' h] at hpos; linarith
    exact ⟨hBdyInj (Prod.ext h_fst h_snd), hμ_eq⟩

  have hConj1 : ∀ s : Fin (2 * k),
      Z_pt s ≠ W_pt s ∧ W_pt s ≠ Q_star s ∧
      segment ℝ (Z_pt s) (W_pt s) ∩ segment ℝ (W_pt s) (Q_star s) ⊆ {W_pt s} := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := (hRayInj s s ρ_in ρ_out hρ_in_pos hρ_in_lt1.le hρ_out_pos hρ_out_lt1.le h).2
      linarith
    · intro h
      rw [hQ_ray s] at h
      have := (hRayInj s s ρ_out 1 hρ_out_pos hρ_out_lt1.le zero_lt_one le_rfl h).2
      linarith
    · intro p ⟨hp1, hp2⟩
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨τ₁, ⟨hτ₁0, hτ₁1⟩, hp1⟩
      rcases hp2 with ⟨τ₂, ⟨hτ₂0, hτ₂1⟩, hp2⟩
      dsimp only at hp1 hp2
      have hr1 : (1 - τ₁) • Z_pt s + τ₁ • W_pt s = rayPt s ((1 - τ₁) * ρ_in + τ₁ * ρ_out) :=
        hRaySeg s ρ_in ρ_out τ₁
      have hr2 : (1 - τ₂) • W_pt s + τ₂ • Q_star s = rayPt s ((1 - τ₂) * ρ_out + τ₂ * 1) := by
        rw [hQ_ray s]; exact hRaySeg s ρ_out 1 τ₂
      have hμ_eq : (1 - τ₁) * ρ_in + τ₁ * ρ_out = (1 - τ₂) * ρ_out + τ₂ * 1 := by
        apply (hRayInj s s _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) _).2
        rw [← hr1, ← hr2, hp1, hp2]
      have hτ₁_eq : τ₁ = 1 := by nlinarith
      rw [Set.mem_singleton_iff, ← hp1, hτ₁_eq]
      simp

  have hSegInRay : ∀ (s : Fin (2 * k)) (p : R3),
      (p ∈ segment ℝ (Z_pt s) (W_pt s) ∨ p ∈ segment ℝ (W_pt s) (Q_star s)) →
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ p = rayPt s μ := by
    intro s p hp
    rcases hp with hp | hp
    · rw [segment_eq_image] at hp
      rcases hp with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      exact ⟨(1 - τ) * ρ_in + τ * ρ_out, by nlinarith, by nlinarith, hRaySeg s ρ_in ρ_out τ⟩
    · rw [segment_eq_image] at hp
      rcases hp with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      refine ⟨(1 - τ) * ρ_out + τ * 1, by nlinarith, by nlinarith, ?_⟩
      rw [hQ_ray s]; exact hRaySeg s ρ_out 1 τ

  have hConj2 : ∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
      Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (Z_pt s₂) (W_pt s₂)) ∧
      Disjoint (segment ℝ (Z_pt s₁) (W_pt s₁)) (segment ℝ (W_pt s₂) (Q_star s₂)) ∧
      Disjoint (segment ℝ (W_pt s₁) (Q_star s₁)) (segment ℝ (W_pt s₂) (Q_star s₂)) := by
    intro s₁ s₂ hne
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · intro p hp1 hp2
      obtain ⟨μ₁, h10, h11, he1⟩ := hSegInRay s₁ p (Or.inl hp1)
      obtain ⟨μ₂, h20, h21, he2⟩ := hSegInRay s₂ p (Or.inl hp2)
      exact hne (hRayInj s₁ s₂ μ₁ μ₂ h10 h11 h20 h21 (he1.symm.trans he2)).1
    · intro p hp1 hp2
      obtain ⟨μ₁, h10, h11, he1⟩ := hSegInRay s₁ p (Or.inl hp1)
      obtain ⟨μ₂, h20, h21, he2⟩ := hSegInRay s₂ p (Or.inr hp2)
      exact hne (hRayInj s₁ s₂ μ₁ μ₂ h10 h11 h20 h21 (he1.symm.trans he2)).1
    · intro p hp1 hp2
      obtain ⟨μ₁, h10, h11, he1⟩ := hSegInRay s₁ p (Or.inr hp1)
      obtain ⟨μ₂, h20, h21, he2⟩ := hSegInRay s₂ p (Or.inr hp2)
      exact hne (hRayInj s₁ s₂ μ₁ μ₂ h10 h11 h20 h21 (he1.symm.trans he2)).1

  have hLegBridge : ∀ (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      let chordChain := fun j' : Fin k =>
        [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]
      (∀ (j' : Fin k) (a : ℕ), a + 1 < (chordChain j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • (chordChain j').getD a 0 + τ • (chordChain j').getD (a + 1) 0) W ∧
            1 - ρ_in ≤ W v₀ ∧
            (W v₀ = 1 - ρ_in → (a = 0 ∧ τ = 0) ∨ (a = (chFn j').length ∧ τ = 1))) →
      ∀ s : Fin (2 * k), ∀ j' : Fin k, ∀ a : ℕ, a + 1 < (chordChain j').length →
        let segC := segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0)
        Disjoint (segment ℝ (W_pt s) (Q_star s)) segC ∧
        (if a = 0 ∧ s.val = 2 * (inOf j').val then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else if a = (chFn j').length ∧ s.val = 2 * j'.val + 1 then
          segment ℝ (Z_pt s) (W_pt s) ∩ segC ⊆ {Z_pt s}
         else
          Disjoint (segment ℝ (Z_pt s) (W_pt s)) segC) := by
    intro chFn inOf chordChain hThresh s j' a ha segC
    have hChain0 : (chordChain j').getD 0 0 = Z_pt ⟨2 * (inOf j').val, by omega⟩ := rfl
    have hChainEnd : (chordChain j').getD ((chFn j').length + 1) 0 =
        Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
      dsimp only [chordChain]
      change ((chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).getD (chFn j').length 0) = _
      have hlt : (chFn j').length < (chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).length := by
        simp
      rw [List.getD_eq_getElem _ 0 hlt, List.getElem_append_right (le_refl _)]
      simp
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro p hpOut hpC
      dsimp only [segC] at hpC
      rw [segment_eq_image] at hpOut hpC
      rcases hpOut with ⟨τ₁, ⟨hτ₁0, hτ₁1⟩, hpOut⟩
      rcases hpC with ⟨τ₂, hτ₂, hpC⟩
      dsimp only at hpOut hpC
      set μ := (1 - τ₁) * ρ_out + τ₁ * 1
      have hμ_ray : rayPt s μ = p := by
        rw [← hpOut, hQ_ray s]; exact (hRaySeg s ρ_out 1 τ₁).symm
      obtain ⟨W, hW_st, hW_ge, _⟩ := hThresh j' a ha τ₂ hτ₂
      have hv := hStarWtEq (hRayWt s μ (by nlinarith) (by nlinarith)) hW_st (hμ_ray.trans hpC.symm) v₀
      rw [hRayWt_v0] at hv
      nlinarith
    · have hInnerMeet : ∀ p ∈ segment ℝ (Z_pt s) (W_pt s), p ∈ segC →
          p = Z_pt s ∧
          ((a = 0 ∧ s.val = 2 * (inOf j').val) ∨
           (a = (chFn j').length ∧ s.val = 2 * j'.val + 1)) := by
        intro p hpIn hpC
        dsimp only [segC] at hpC
        rw [segment_eq_image] at hpIn hpC
        rcases hpIn with ⟨τ₁, ⟨hτ₁0, hτ₁1⟩, hpIn⟩
        rcases hpC with ⟨τ₂, hτ₂, hpC⟩
        dsimp only at hpIn hpC
        set μ := (1 - τ₁) * ρ_in + τ₁ * ρ_out
        have hμ_ray : rayPt s μ = p := by
          rw [← hpIn]; exact (hRaySeg s ρ_in ρ_out τ₁).symm
        obtain ⟨W, hW_st, hW_ge, hW_eq⟩ := hThresh j' a ha τ₂ hτ₂
        have hv := hStarWtEq (hRayWt s μ (by nlinarith) (by nlinarith)) hW_st (hμ_ray.trans hpC.symm) v₀
        rw [hRayWt_v0] at hv
        have hτ₁_zero : τ₁ = 0 := by nlinarith
        have hp_Z : p = Z_pt s := by rw [← hpIn, hτ₁_zero]; simp
        have hWv0 : W v₀ = 1 - ρ_in := by nlinarith
        refine ⟨hp_Z, ?_⟩
        rcases hW_eq hWv0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          have hZeq : Z_pt s = Z_pt ⟨2 * (inOf j').val, by omega⟩ := by
            rw [← hp_Z, ← hpC, hChain0]; simp
          have hs_eq := (hRayInj s ⟨2 * (inOf j').val, by omega⟩ ρ_in ρ_in
            hρ_in_pos hρ_in_lt1.le hρ_in_pos hρ_in_lt1.le hZeq).1
          exact ⟨rfl, congrArg Fin.val hs_eq⟩
        · right
          have hZeq : Z_pt s = Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
            rw [← hp_Z, ← hpC, hChainEnd]; simp
          have hs_eq := (hRayInj s ⟨2 * j'.val + 1, by omega⟩ ρ_in ρ_in
            hρ_in_pos hρ_in_lt1.le hρ_in_pos hρ_in_lt1.le hZeq).1
          exact ⟨rfl, congrArg Fin.val hs_eq⟩
      split_ifs with h1 h2
      · intro p ⟨hp1, hp2⟩; exact Set.mem_singleton_iff.mpr (hInnerMeet p hp1 hp2).1
      · intro p ⟨hp1, hp2⟩; exact Set.mem_singleton_iff.mpr (hInnerMeet p hp1 hp2).1
      · rw [Set.disjoint_left]; intro p hp1 hp2
        exact (hInnerMeet p hp1 hp2).2.elim h1 h2

  
  have hOneSided : ∀ (runs : Fin k → List ℕ) (inOf : Fin k → Fin k),
      (∀ j : Fin k,
        1 ≤ (runs j).length ∧ (runs j).Nodup ∧
        (∀ u ∈ runs j, u ≠ v₀) ∧
        (∀ r : ℕ, r + 1 < (runs j).length →
          InStarTri ((runs j).getD r 0) ((runs j).getD (r + 1) 0))) →
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs j₁) (runs j₂)) →
      (∀ j : Fin k,
        let sIn : Fin (2 * k) := ⟨2 * (inOf j).val, by omega⟩
        let sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
        let u0 := (runs j).getD 0 0
        let uLast := (runs j).getD ((runs j).length - 1) 0
        ∃ (vIn vOut : ℕ) (γIn γOut : ℝ),
          vIn ≠ v₀ ∧ vOut ≠ v₀ ∧
          0 < γIn ∧ γIn < 1 ∧ 0 < γOut ∧ γOut < 1 ∧
          InStarTri vIn u0 ∧ Q_star sIn = γIn • (X vIn).1 + (1 - γIn) • (X u0).1 ∧
          InStarTri uLast vOut ∧ Q_star sOut = γOut • (X vOut).1 + (1 - γOut) • (X uLast).1 ∧
          (∀ j'' : Fin k, vIn ∉ runs j'' ∧ vOut ∉ runs j'') ∧
          ((runs j).length = 1 → vIn ≠ vOut)) →
      let chFn := fun j : Fin k => (runs j).map S_pt
      let chordChain := fun j' : Fin k =>
        [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]
      (∀ (j' : Fin k) (a : ℕ), a + 1 < (chordChain j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • (chordChain j').getD a 0 + τ • (chordChain j').getD (a + 1) 0) W ∧
            1 - ρ_in ≤ W v₀ ∧
            (W v₀ = 1 - ρ_in → (a = 0 ∧ τ = 0) ∨ (a = (chFn j').length ∧ τ = 1))) ∧
      (∀ j' : Fin k,
        (∀ a : ℕ, a + 1 < (chordChain j').length →
          (chordChain j').getD a 0 ≠ (chordChain j').getD (a + 1) 0) ∧
        (∀ a : ℕ, a + 2 < (chordChain j').length →
          segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0) ∩
            segment ℝ ((chordChain j').getD (a + 1) 0) ((chordChain j').getD (a + 2) 0) ⊆
            {(chordChain j').getD (a + 1) 0}) ∧
        (∀ a₁ a₂ : ℕ, a₁ + 1 < a₂ → a₂ + 1 < (chordChain j').length →
          Disjoint
            (segment ℝ ((chordChain j').getD a₁ 0) ((chordChain j').getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j').getD a₂ 0) ((chordChain j').getD (a₂ + 1) 0)))) ∧
      (∀ j'₁ j'₂ : Fin k, j'₁ ≠ j'₂ →
        ∀ a₁ a₂ : ℕ, a₁ + 1 < (chordChain j'₁).length → a₂ + 1 < (chordChain j'₂).length →
          Disjoint
            (segment ℝ ((chordChain j'₁).getD a₁ 0) ((chordChain j'₁).getD (a₁ + 1) 0))
            (segment ℝ ((chordChain j'₂).getD a₂ 0) ((chordChain j'₂).getD (a₂ + 1) 0))) := by
    intro runs inOf hRProps hRDisj hREnds chFn chordChain
    let vIn : Fin k → ℕ := fun j => (hREnds j).choose
    let vOut : Fin k → ℕ := fun j => (hREnds j).choose_spec.choose
    let γIn : Fin k → ℝ := fun j => (hREnds j).choose_spec.choose_spec.choose
    let γOut : Fin k → ℝ := fun j => (hREnds j).choose_spec.choose_spec.choose_spec.choose
    have hEndSpec : ∀ j : Fin k,
        let sIn : Fin (2 * k) := ⟨2 * (inOf j).val, by omega⟩
        let sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
        let u0 := (runs j).getD 0 0
        let uLast := (runs j).getD ((runs j).length - 1) 0
        vIn j ≠ v₀ ∧ vOut j ≠ v₀ ∧
        0 < γIn j ∧ γIn j < 1 ∧ 0 < γOut j ∧ γOut j < 1 ∧
        InStarTri (vIn j) u0 ∧ Q_star sIn = γIn j • (X (vIn j)).1 + (1 - γIn j) • (X u0).1 ∧
        InStarTri uLast (vOut j) ∧ Q_star sOut = γOut j • (X (vOut j)).1 + (1 - γOut j) • (X uLast).1 ∧
        (∀ j'' : Fin k, vIn j ∉ runs j'' ∧ vOut j ∉ runs j'') ∧
        ((runs j).length = 1 → vIn j ≠ vOut j) :=
      fun j => (hREnds j).choose_spec.choose_spec.choose_spec.choose_spec

    have hChLen : ∀ j' : Fin k, (chFn j').length = (runs j').length := fun j' => by simp [chFn]
    have hChainLen : ∀ j' : Fin k, (chordChain j').length = (runs j').length + 2 := by
      intro j'; simp [chordChain, chFn]
    have hChain0 : ∀ j' : Fin k,
        (chordChain j').getD 0 0 = Z_pt ⟨2 * (inOf j').val, by omega⟩ := fun _ => rfl
    have hChainMid : ∀ (j' : Fin k) (r : ℕ), r < (runs j').length →
        (chordChain j').getD (r + 1) 0 = S_pt ((runs j').getD r 0) := by
      intro j' r hr
      dsimp only [chordChain]
      change ((chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).getD r 0) = _
      have hlt1 : r < (chFn j').length := by simpa [chFn] using hr
      have hlt2 : r < (chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).length := by
        simp [chFn]; omega
      rw [List.getD_eq_getElem _ 0 hlt2, List.getElem_append_left hlt1,
        List.getD_eq_getElem _ 0 hr]
      simp [chFn]
    have hChainEnd : ∀ j' : Fin k,
        (chordChain j').getD ((runs j').length + 1) 0 = Z_pt ⟨2 * j'.val + 1, by omega⟩ := by
      intro j'
      dsimp only [chordChain]
      change ((chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).getD (runs j').length 0) = _
      have hlt : (runs j').length < (chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]).length := by
        simp [chFn]
      rw [List.getD_eq_getElem _ 0 hlt,
        List.getElem_append_right (by simp [chFn] : (chFn j').length ≤ (runs j').length)]
      simp [chFn]
    have hRunMem : ∀ (j' : Fin k) (r : ℕ), r < (runs j').length →
        (runs j').getD r 0 ∈ runs j' := by
      intro j' r hr
      rw [List.getD_eq_getElem _ 0 hr]; exact List.getElem_mem hr
    have hRunInj : ∀ (j' : Fin k) (r₁ r₂ : ℕ),
        r₁ < (runs j').length → r₂ < (runs j').length →
        (runs j').getD r₁ 0 = (runs j').getD r₂ 0 → r₁ = r₂ := by
      intro j' r₁ r₂ hr₁ hr₂ heq
      rw [List.getD_eq_getElem _ 0 hr₁, List.getD_eq_getElem _ 0 hr₂] at heq
      exact ((hRProps j').2.1).getElem_inj_iff.mp heq

    let segWt : Fin k → ℕ → ℝ → ℕ → ℝ := fun j' a τ u =>
      if a = 0 then
        ((1 - τ) * (1 - ρ_in) + τ * (1 - ρ_in / 2)) * delta v₀ u +
        ((1 - τ) * (ρ_in * γIn j') + τ * 0) * delta (vIn j') u +
        ((1 - τ) * (ρ_in * (1 - γIn j')) + τ * (ρ_in / 2)) * delta ((runs j').getD 0 0) u
      else if a = (runs j').length then
        ((1 - τ) * (1 - ρ_in / 2) + τ * (1 - ρ_in)) * delta v₀ u +
        ((1 - τ) * (ρ_in / 2) + τ * (ρ_in * (1 - γOut j'))) *
          delta ((runs j').getD ((runs j').length - 1) 0) u +
        ((1 - τ) * 0 + τ * (ρ_in * γOut j')) * delta (vOut j') u
      else
        ((1 - τ) * (1 - ρ_in / 2) + τ * (1 - ρ_in / 2)) * delta v₀ u +
        ((1 - τ) * (ρ_in / 2) + τ * 0) * delta ((runs j').getD (a - 1) 0) u +
        ((1 - τ) * 0 + τ * (ρ_in / 2)) * delta ((runs j').getD a 0) u

    have hSegWt_0 : ∀ (j' : Fin k) (τ : ℝ) (u : ℕ),
        segWt j' 0 τ u =
          ((1 - τ) * (1 - ρ_in) + τ * (1 - ρ_in / 2)) * delta v₀ u +
          ((1 - τ) * (ρ_in * γIn j') + τ * 0) * delta (vIn j') u +
          ((1 - τ) * (ρ_in * (1 - γIn j')) + τ * (ρ_in / 2)) * delta ((runs j').getD 0 0) u := by
      intro j' τ u; simp only [segWt, ↓reduceIte]

    have hSegWt_m : ∀ (j' : Fin k) (τ : ℝ) (u : ℕ),
        segWt j' (runs j').length τ u =
          ((1 - τ) * (1 - ρ_in / 2) + τ * (1 - ρ_in)) * delta v₀ u +
          ((1 - τ) * (ρ_in / 2) + τ * (ρ_in * (1 - γOut j'))) *
            delta ((runs j').getD ((runs j').length - 1) 0) u +
          ((1 - τ) * 0 + τ * (ρ_in * γOut j')) * delta (vOut j') u := by
      intro j' τ u
      have hm_ne : (runs j').length ≠ 0 := by have := (hRProps j').1; omega
      simp only [segWt, hm_ne, ↓reduceIte]

    have hSegWt_mid : ∀ (j' : Fin k) (a : ℕ) (τ : ℝ) (u : ℕ),
        a ≠ 0 → a ≠ (runs j').length →
        segWt j' a τ u =
          ((1 - τ) * (1 - ρ_in / 2) + τ * (1 - ρ_in / 2)) * delta v₀ u +
          ((1 - τ) * (ρ_in / 2) + τ * 0) * delta ((runs j').getD (a - 1) 0) u +
          ((1 - τ) * 0 + τ * (ρ_in / 2)) * delta ((runs j').getD a 0) u := by
      intro j' a τ u ha0 ham
      simp only [segWt, ha0, ham, ↓reduceIte]

    have hSegHasWt : ∀ (j' : Fin k) (a : ℕ), a ≤ (runs j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasStarWt ((1 - τ) • (chordChain j').getD a 0 + τ • (chordChain j').getD (a + 1) 0)
            (segWt j' a τ) := by
      intro j' a ha τ hτ
      have hm1 : 1 ≤ (runs j').length := (hRProps j').1
      obtain ⟨_, _, hγI0, hγI1, hγO0, hγO1, hTriI, hQI, hTriO, hQO, _, _⟩ := hEndSpec j'
      dsimp only [segWt]
      split_ifs with ha0 ham
      · subst ha0
        rw [hChain0 j', hChainMid j' 0 (by omega)]
        exact hSegTri3Wt _ _ _ _ _ _ _ _ _ _ τ hTriI
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp _ _ _ _ _ hQI)
          (by linarith) le_rfl (by positivity) (by ring)
          (hS_right _ _) hτ
      · subst ham
        have hpred : (runs j').length - 1 + 1 = (runs j').length := by omega
        rw [← hpred, hChainMid j' ((runs j').length - 1) (by omega), hpred, hChainEnd j']
        have hQO' : Q_star ⟨2 * j'.val + 1, by omega⟩ =
            (1 - γOut j') • (X ((runs j').getD ((runs j').length - 1) 0)).1 +
            γOut j' • (X (vOut j')).1 := by
          rw [hQO, add_comm]
        exact hSegTri3Wt _ _ _ _ _ _ _ _ _ _ τ hTriO
          (by linarith) (by positivity) le_rfl (by ring)
          (hS_left _ _)
          (by linarith) (mul_nonneg hρ_in_pos.le (by linarith)) (by positivity) (by ring)
          (hZ_decomp _ _ _ _ _ hQO') hτ
      · have hpred : a - 1 + 1 = a := by omega
        have hlt : a - 1 + 1 < (runs j').length := by omega
        have hTri_mid := (hRProps j').2.2.2 (a - 1) hlt
        rw [hpred] at hTri_mid
        rw [← hpred, hChainMid j' (a - 1) (by omega), hpred, hChainMid j' a (by omega)]
        exact hSegTri3Wt _ _ _ _ _ _ _ _ _ _ τ hTri_mid
          (by linarith) (by positivity) le_rfl (by ring)
          (hS_left _ _)
          (by linarith) le_rfl (by positivity) (by ring)
          (hS_right _ _) hτ

    have hSegProps : ∀ (j' : Fin k) (a : ℕ), a ≤ (runs j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          1 - ρ_in ≤ segWt j' a τ v₀ ∧
          (segWt j' a τ v₀ = 1 - ρ_in ↔
            (a = 0 ∧ τ = 0) ∨ (a = (runs j').length ∧ τ = 1)) ∧
          (∃ u ∈ runs j', 0 < segWt j' a τ u) ∧
          (∀ u : ℕ, u ≠ v₀ → 0 < segWt j' a τ u →
            u ∈ runs j' ∨ u = vIn j' ∨ u = vOut j') := by
      intro j' a ha τ hτ
      rcases hτ with ⟨hτ0, hτ1⟩
      have hm1 : 1 ≤ (runs j').length := (hRProps j').1
      obtain ⟨hvI_v0, hvO_v0, hγI0, hγI1, hγO0, hγO1, _, _, _, _, hvNotRun, _⟩ := hEndSpec j'
      by_cases ha0 : a = 0
      · subst ha0
        set u0 := (runs j').getD 0 0
        have hu0_mem : u0 ∈ runs j' := hRunMem j' 0 (by omega)
        have hu0_v0 : u0 ≠ v₀ := (hRProps j').2.2.1 u0 hu0_mem
        have hvI_u0 : vIn j' ≠ u0 := fun h => (hvNotRun j').1 (h ▸ hu0_mem)
        have hv0_val : segWt j' 0 τ v₀ = 1 - ρ_in + τ * (ρ_in / 2) := by
          rw [hSegWt_0, hWt3_0 _ _ _ hvI_v0 hu0_v0]; ring
        refine ⟨by rw [hv0_val]; nlinarith, ?_, ?_, ?_⟩
        · rw [hv0_val]
          constructor
          · intro h; left; exact ⟨rfl, by nlinarith⟩
          · rintro (⟨_, rfl⟩ | ⟨h0m, _⟩)
            · ring
            · omega
        · refine ⟨u0, hu0_mem, ?_⟩
          rw [hSegWt_0, hWt3_2 _ _ _ hu0_v0 (Ne.symm hvI_u0)]
          exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (mul_pos hρ_in_pos (by linarith)) (by linarith)
        · intro u hu_v0 hpos
          by_cases hu1 : u = vIn j'
          · exact Or.inr (Or.inl hu1)
          · by_cases hu2 : u = u0
            · exact Or.inl (hu2 ▸ hu0_mem)
            · exfalso; rw [hSegWt_0, hWt3_out _ _ _ hu_v0 hu1 hu2] at hpos; linarith
      · by_cases ham : a = (runs j').length
        · subst ham
          set uL := (runs j').getD ((runs j').length - 1) 0
          have huL_mem : uL ∈ runs j' := hRunMem j' ((runs j').length - 1) (by omega)
          have huL_v0 : uL ≠ v₀ := (hRProps j').2.2.1 uL huL_mem
          have hvO_uL : vOut j' ≠ uL := fun h => (hvNotRun j').2 (h ▸ huL_mem)
          have hv0_val : segWt j' (runs j').length τ v₀ = 1 - ρ_in + (1 - τ) * (ρ_in / 2) := by
            rw [hSegWt_m, hWt3_0 _ _ _ huL_v0 hvO_v0]; ring
          refine ⟨by rw [hv0_val]; nlinarith, ?_, ?_, ?_⟩
          · rw [hv0_val]
            constructor
            · intro h; right; exact ⟨rfl, by nlinarith⟩
            · rintro (⟨h0m, _⟩ | ⟨_, rfl⟩)
              · exact False.elim (ha0 h0m)
              · ring
          · refine ⟨uL, huL_mem, ?_⟩
            rw [hSegWt_m, hWt3_1 _ _ _ huL_v0 (Ne.symm hvO_uL)]
            exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (by linarith) (mul_pos hρ_in_pos (by linarith))
          · intro u hu_v0 hpos
            by_cases hu1 : u = uL
            · exact Or.inl (hu1 ▸ huL_mem)
            · by_cases hu2 : u = vOut j'
              · exact Or.inr (Or.inr hu2)
              · exfalso; rw [hSegWt_m, hWt3_out _ _ _ hu_v0 hu1 hu2] at hpos; linarith
        · set uA := (runs j').getD (a - 1) 0
          set uB := (runs j').getD a 0
          have huA_mem : uA ∈ runs j' := hRunMem j' (a - 1) (by omega)
          have huB_mem : uB ∈ runs j' := hRunMem j' a (by omega)
          have huA_v0 : uA ≠ v₀ := (hRProps j').2.2.1 uA huA_mem
          have huB_v0 : uB ≠ v₀ := (hRProps j').2.2.1 uB huB_mem
          have huAB_ne : uA ≠ uB := fun h => by
            have := hRunInj j' (a - 1) a (by omega) (by omega) h
            omega
          have hv0_val : segWt j' a τ v₀ = 1 - ρ_in / 2 := by
            rw [hSegWt_mid j' a τ v₀ ha0 ham, hWt3_0 _ _ _ huA_v0 huB_v0]; ring
          refine ⟨by rw [hv0_val]; linarith, ?_, ?_, ?_⟩
          · rw [hv0_val]
            constructor
            · intro h; linarith
            · rintro (⟨h0, _⟩ | ⟨hm, _⟩)
              · exact False.elim (ha0 h0)
              · exact False.elim (ham hm)
          · by_cases hhalf : τ ≤ 1 / 2
            · refine ⟨uA, huA_mem, ?_⟩
              rw [hSegWt_mid j' a τ uA ha0 ham, hWt3_1 _ _ _ huA_v0 huAB_ne]
              nlinarith
            · refine ⟨uB, huB_mem, ?_⟩
              rw [hSegWt_mid j' a τ uB ha0 ham, hWt3_2 _ _ _ huB_v0 (Ne.symm huAB_ne)]
              nlinarith
          · intro u hu_v0 hpos
            by_cases hu1 : u = uA
            · exact Or.inl (hu1 ▸ huA_mem)
            · by_cases hu2 : u = uB
              · exact Or.inl (hu2 ▸ huB_mem)
              · exfalso; rw [hSegWt_mid j' a τ u ha0 ham, hWt3_out _ _ _ hu_v0 hu1 hu2] at hpos
                linarith

    have hPairPin : ∀ (j' : Fin k) (a₁ a₂ : ℕ) (τ₁ τ₂ : ℝ),
        a₁ < a₂ → a₂ ≤ (runs j').length →
        τ₁ ∈ Set.Icc (0 : ℝ) 1 → τ₂ ∈ Set.Icc (0 : ℝ) 1 →
        (1 - τ₁) • (chordChain j').getD a₁ 0 + τ₁ • (chordChain j').getD (a₁ + 1) 0 =
          (1 - τ₂) • (chordChain j').getD a₂ 0 + τ₂ • (chordChain j').getD (a₂ + 1) 0 →
        a₂ = a₁ + 1 ∧ τ₁ = 1 := by
      intro j' a₁ a₂ τ₁ τ₂ hlt ha₂ hτ₁ hτ₂ heq
      have ha₁ : a₁ ≤ (runs j').length := by omega
      have ha₂_ne0 : a₂ ≠ 0 := by omega
      have hW := hStarWtEq (hSegHasWt j' a₁ ha₁ τ₁ hτ₁) (hSegHasWt j' a₂ ha₂ τ₂ hτ₂) heq
      rcases hτ₁ with ⟨hτ₁0, hτ₁1⟩
      rcases hτ₂ with ⟨hτ₂0, hτ₂1⟩
      have hm1 : 1 ≤ (runs j').length := (hRProps j').1
      obtain ⟨hvI_v0, hvO_v0, hγI0, hγI1, hγO0, hγO1, _, _, _, _, hvNotRun, hm1_ne⟩ := hEndSpec j'
      by_cases ha₁0 : a₁ = 0
      · subst ha₁0
        set u0 := (runs j').getD 0 0
        have hu0_mem : u0 ∈ runs j' := hRunMem j' 0 (by omega)
        have hu0_v0 : u0 ≠ v₀ := (hRProps j').2.2.1 u0 hu0_mem
        have hvI_u0 : vIn j' ≠ u0 := fun h => (hvNotRun j').1 (h ▸ hu0_mem)
        by_cases ha₂m : a₂ = (runs j').length
        · subst ha₂m
          set uL := (runs j').getD ((runs j').length - 1) 0
          have huL_mem : uL ∈ runs j' := hRunMem j' ((runs j').length - 1) (by omega)
          have huL_v0 : uL ≠ v₀ := (hRProps j').2.2.1 uL huL_mem
          have hvO_uL : vOut j' ≠ uL := fun h => (hvNotRun j').2 (h ▸ huL_mem)
          by_cases hlen1 : (runs j').length = 1
          · have hvIO : vIn j' ≠ vOut j' := hm1_ne hlen1
            have hvI_uL : vIn j' ≠ uL := fun h => (hvNotRun j').1 (h ▸ huL_mem)
            have hwI := hW (vIn j')
            rw [hSegWt_0, hWt3_1 _ _ _ hvI_v0 hvI_u0,
                hSegWt_m, hWt3_out _ _ _ hvI_v0 hvI_uL hvIO] at hwI
            have hprod : 0 < ρ_in * γIn j' := mul_pos hρ_in_pos hγI0
            exact ⟨hlen1, by nlinarith⟩
          · exfalso
            have huL_u0 : uL ≠ u0 := fun h => by
              have := hRunInj j' ((runs j').length - 1) 0 (by omega) (by omega) h
              omega
            have hvI_uL : uL ≠ vIn j' := fun h => (hvNotRun j').1 (h ▸ huL_mem)
            have hwL := hW uL
            rw [hSegWt_0, hWt3_out _ _ _ huL_v0 hvI_uL huL_u0,
                hSegWt_m, hWt3_1 _ _ _ huL_v0 (Ne.symm hvO_uL)] at hwL
            have hR_pos := hPosBlend τ₂ (ρ_in / 2) (ρ_in * (1 - γOut j')) ⟨hτ₂0, hτ₂1⟩ (by linarith)
              (mul_pos hρ_in_pos (by linarith : 0 < 1 - γOut j'))
            linarith
        · set uA₂ := (runs j').getD (a₂ - 1) 0
          set uB₂ := (runs j').getD a₂ 0
          have huA₂_mem : uA₂ ∈ runs j' := hRunMem j' (a₂ - 1) (by omega)
          have huB₂_mem : uB₂ ∈ runs j' := hRunMem j' a₂ (by omega)
          have hvI_A₂ : vIn j' ≠ uA₂ := fun h => (hvNotRun j').1 (h ▸ huA₂_mem)
          have hvI_B₂ : vIn j' ≠ uB₂ := fun h => (hvNotRun j').1 (h ▸ huB₂_mem)
          have hwI := hW (vIn j')
          rw [hSegWt_0, hWt3_1 _ _ _ hvI_v0 hvI_u0,
              hSegWt_mid j' a₂ τ₂ _ ha₂_ne0 ha₂m, hWt3_out _ _ _ hvI_v0 hvI_A₂ hvI_B₂] at hwI
          have hprod : 0 < ρ_in * γIn j' := mul_pos hρ_in_pos hγI0
          have hτ₁_one : τ₁ = 1 := by nlinarith
          refine ⟨?_, hτ₁_one⟩
          by_contra ha₂_ne1
          have hu0_A₂ : u0 ≠ uA₂ := fun h => by
            have := hRunInj j' 0 (a₂ - 1) (by omega) (by omega) h
            omega
          have hu0_B₂ : u0 ≠ uB₂ := fun h => by
            have := hRunInj j' 0 a₂ (by omega) (by omega) h
            omega
          have hw0 := hW u0
          rw [hτ₁_one, hSegWt_0, hWt3_2 _ _ _ hu0_v0 (Ne.symm hvI_u0),
              hSegWt_mid j' a₂ τ₂ _ ha₂_ne0 ha₂m, hWt3_out _ _ _ hu0_v0 hu0_A₂ hu0_B₂] at hw0
          linarith
      · have ha₁m : a₁ ≠ (runs j').length := by omega
        set uA₁ := (runs j').getD (a₁ - 1) 0
        set uB₁ := (runs j').getD a₁ 0
        have huA₁_mem : uA₁ ∈ runs j' := hRunMem j' (a₁ - 1) (by omega)
        have huB₁_mem : uB₁ ∈ runs j' := hRunMem j' a₁ (by omega)
        have huA₁_v0 : uA₁ ≠ v₀ := (hRProps j').2.2.1 uA₁ huA₁_mem
        have huB₁_v0 : uB₁ ≠ v₀ := (hRProps j').2.2.1 uB₁ huB₁_mem
        have huAB₁_ne : uA₁ ≠ uB₁ := fun h => by
          have := hRunInj j' (a₁ - 1) a₁ (by omega) (by omega) h
          omega
        by_cases ha₂m : a₂ = (runs j').length
        · subst ha₂m
          set uL := (runs j').getD ((runs j').length - 1) 0
          have huL_mem : uL ∈ runs j' := hRunMem j' ((runs j').length - 1) (by omega)
          have huL_v0 : uL ≠ v₀ := (hRProps j').2.2.1 uL huL_mem
          have hvO_uL : vOut j' ≠ uL := fun h => (hvNotRun j').2 (h ▸ huL_mem)
          have hvO_A₁ : vOut j' ≠ uA₁ := fun h => (hvNotRun j').2 (h ▸ huA₁_mem)
          have hvO_B₁ : vOut j' ≠ uB₁ := fun h => (hvNotRun j').2 (h ▸ huB₁_mem)
          have hwO := hW (vOut j')
          rw [hSegWt_mid j' a₁ τ₁ _ ha₁0 ha₁m, hWt3_out _ _ _ hvO_v0 hvO_A₁ hvO_B₁,
              hSegWt_m, hWt3_2 _ _ _ hvO_v0 hvO_uL] at hwO
          have hprod : 0 < ρ_in * γOut j' := mul_pos hρ_in_pos hγO0
          have hτ₂_zero : τ₂ = 0 := by nlinarith
          have huA₁_L : uA₁ ≠ uL := fun h => by
            have := hRunInj j' (a₁ - 1) ((runs j').length - 1) (by omega) (by omega) h
            omega
          have hvO_A₁' : uA₁ ≠ vOut j' := Ne.symm hvO_A₁
          have hwA₁ := hW uA₁
          rw [hτ₂_zero, hSegWt_mid j' a₁ τ₁ _ ha₁0 ha₁m, hWt3_1 _ _ _ huA₁_v0 huAB₁_ne,
              hSegWt_m, hWt3_out _ _ _ huA₁_v0 huA₁_L hvO_A₁'] at hwA₁
          have hτ₁_one : τ₁ = 1 := by nlinarith
          refine ⟨?_, hτ₁_one⟩
          by_contra hm_ne
          have huL_B₁ : uL ≠ uB₁ := fun h => by
            have := hRunInj j' ((runs j').length - 1) a₁ (by omega) (by omega) h
            omega
          have hwL := hW uL
          rw [hτ₁_one, hτ₂_zero,
              hSegWt_mid j' a₁ 1 _ ha₁0 ha₁m, hWt3_out _ _ _ huL_v0 (Ne.symm huA₁_L) huL_B₁,
              hSegWt_m, hWt3_1 _ _ _ huL_v0 (Ne.symm hvO_uL)] at hwL
          linarith
        · set uA₂ := (runs j').getD (a₂ - 1) 0
          set uB₂ := (runs j').getD a₂ 0
          have huA₁_A₂ : uA₁ ≠ uA₂ := fun h => by
            have := hRunInj j' (a₁ - 1) (a₂ - 1) (by omega) (by omega) h
            omega
          have huA₁_B₂ : uA₁ ≠ uB₂ := fun h => by
            have := hRunInj j' (a₁ - 1) a₂ (by omega) (by omega) h
            omega
          have hwA₁ := hW uA₁
          rw [hSegWt_mid j' a₁ τ₁ _ ha₁0 ha₁m, hWt3_1 _ _ _ huA₁_v0 huAB₁_ne,
              hSegWt_mid j' a₂ τ₂ _ ha₂_ne0 ha₂m, hWt3_out _ _ _ huA₁_v0 huA₁_A₂ huA₁_B₂] at hwA₁
          have hτ₁_one : τ₁ = 1 := by nlinarith
          refine ⟨?_, hτ₁_one⟩
          by_contra ha₂_ne
          have huB₁_A₂ : uB₁ ≠ uA₂ := fun h => by
            have := hRunInj j' a₁ (a₂ - 1) (by omega) (by omega) h
            omega
          have huB₁_B₂ : uB₁ ≠ uB₂ := fun h => by
            have := hRunInj j' a₁ a₂ (by omega) (by omega) h
            omega
          have hwB₁ := hW uB₁
          rw [hτ₁_one,
              hSegWt_mid j' a₁ 1 _ ha₁0 ha₁m, hWt3_2 _ _ _ huB₁_v0 (Ne.symm huAB₁_ne),
              hSegWt_mid j' a₂ τ₂ _ ha₂_ne0 ha₂m, hWt3_out _ _ _ huB₁_v0 huB₁_A₂ huB₁_B₂] at hwB₁
          linarith

    refine ⟨?_, ?_, ?_⟩
    · intro j' a ha τ hτ
      have ha_le : a ≤ (runs j').length := by rw [hChainLen j'] at ha; omega
      obtain ⟨hge, heq_iff, _, _⟩ := hSegProps j' a ha_le τ hτ
      refine ⟨segWt j' a τ, hSegHasWt j' a ha_le τ hτ, hge, ?_⟩
      rw [hChLen j']
      exact heq_iff.mp
    · intro j'
      refine ⟨?_, ?_, ?_⟩
      · intro a ha heq_pt
        have ha_le : a ≤ (runs j').length := by rw [hChainLen j'] at ha; omega
        have h01 : ((1 - (0 : ℝ)) • (chordChain j').getD a 0 + (0 : ℝ) • (chordChain j').getD (a + 1) 0) =
            ((1 - (1 : ℝ)) • (chordChain j').getD a 0 + (1 : ℝ) • (chordChain j').getD (a + 1) 0) := by
          rw [heq_pt]; simp
        have hW01 := hStarWtEq
          (hSegHasWt j' a ha_le 0 ⟨le_rfl, zero_le_one⟩)
          (hSegHasWt j' a ha_le 1 ⟨zero_le_one, le_rfl⟩) h01
        by_cases ha0 : a = 0
        · subst ha0
          have hv0 := hW01 v₀
          have h0_eq : segWt j' 0 0 v₀ = 1 - ρ_in :=
            (hSegProps j' 0 ha_le 0 ⟨le_rfl, zero_le_one⟩).2.1.mpr (Or.inl ⟨rfl, rfl⟩)
          rw [h0_eq] at hv0
          rcases (hSegProps j' 0 ha_le 1 ⟨zero_le_one, le_rfl⟩).2.1.mp hv0.symm with ⟨_, h10⟩ | ⟨h0m, _⟩
          · norm_num at h10
          · have hm1 := (hRProps j').1; omega
        · by_cases ham : a = (runs j').length
          · subst ham
            have hv0 := hW01 v₀
            have h1_eq : segWt j' (runs j').length 1 v₀ = 1 - ρ_in :=
              (hSegProps j' _ ha_le 1 ⟨zero_le_one, le_rfl⟩).2.1.mpr (Or.inr ⟨rfl, rfl⟩)
            rw [h1_eq] at hv0
            rcases (hSegProps j' _ ha_le 0 ⟨le_rfl, zero_le_one⟩).2.1.mp hv0 with ⟨h0m, _⟩ | ⟨_, h01'⟩
            · exact ha0 h0m
            · norm_num at h01'
          · set uA := (runs j').getD (a - 1) 0
            set uB := (runs j').getD a 0
            have huA_v0 : uA ≠ v₀ := (hRProps j').2.2.1 uA (hRunMem j' (a - 1) (by omega))
            have huAB_ne : uA ≠ uB := fun h => by
              have := hRunInj j' (a - 1) a (by omega) (by omega) h; omega
            have hwA := hW01 uA
            rw [hSegWt_mid j' a 0 uA ha0 ham, hWt3_1 _ _ _ huA_v0 huAB_ne,
                hSegWt_mid j' a 1 uA ha0 ham, hWt3_1 _ _ _ huA_v0 huAB_ne] at hwA
            linarith
      · intro a ha p ⟨hp1, hp2⟩
        have ha1_le : a + 1 ≤ (runs j').length := by rw [hChainLen j'] at ha; omega
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨τ₁, hτ₁, hp1⟩
        rcases hp2 with ⟨τ₂, hτ₂, hp2⟩
        dsimp only at hp1 hp2
        have hτ₁_one := (hPairPin j' a (a + 1) τ₁ τ₂ (by omega) ha1_le hτ₁ hτ₂ (hp1.trans hp2.symm)).2
        rw [Set.mem_singleton_iff, ← hp1, hτ₁_one]
        simp
      · intro a₁ a₂ hgap ha₂
        have ha₂_le : a₂ ≤ (runs j').length := by rw [hChainLen j'] at ha₂; omega
        rw [Set.disjoint_left]
        intro p hp1 hp2
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨τ₁, hτ₁, hp1⟩
        rcases hp2 with ⟨τ₂, hτ₂, hp2⟩
        dsimp only at hp1 hp2
        have h_adj := (hPairPin j' a₁ a₂ τ₁ τ₂ (by omega) ha₂_le hτ₁ hτ₂ (hp1.trans hp2.symm)).1
        omega
    · intro j'₁ j'₂ hne a₁ a₂ ha₁ ha₂
      have ha₁_le : a₁ ≤ (runs j'₁).length := by rw [hChainLen j'₁] at ha₁; omega
      have ha₂_le : a₂ ≤ (runs j'₂).length := by rw [hChainLen j'₂] at ha₂; omega
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨τ₁, hτ₁, hp1⟩
      rcases hp2 with ⟨τ₂, hτ₂, hp2⟩
      dsimp only at hp1 hp2
      have hW := hStarWtEq (hSegHasWt j'₁ a₁ ha₁_le τ₁ hτ₁) (hSegHasWt j'₂ a₂ ha₂_le τ₂ hτ₂)
        (hp1.trans hp2.symm)
      obtain ⟨u_pos, hu_mem1, hu_pos1⟩ := (hSegProps j'₁ a₁ ha₁_le τ₁ hτ₁).2.2.1
      have hu_v0 : u_pos ≠ v₀ := (hRProps j'₁).2.2.1 u_pos hu_mem1
      have hu_pos2 : 0 < segWt j'₂ a₂ τ₂ u_pos := by linarith [hW u_pos]
      rcases (hSegProps j'₂ a₂ ha₂_le τ₂ hτ₂).2.2.2 u_pos hu_v0 hu_pos2 with
        hu_mem2 | rfl | rfl
      · exact (hRDisj j'₁ j'₂ hne) hu_mem1 hu_mem2
      · exact ((hEndSpec j'₂).2.2.2.2.2.2.2.2.2.2.1 j'₁).1 hu_mem1
      · exact ((hEndSpec j'₂).2.2.2.2.2.2.2.2.2.2.1 j'₁).2 hu_mem1

  
  intro chFn inOf hWiring chordChain
  refine ⟨hConj1, hConj2, ?_⟩
  rcases hWiring with hLow | hHigh | ⟨hk3, hIn1, hCh1, hIn0, hCh0, hIn2, hCh2⟩
  · 
    have hch_eq : chFn = fun j => (lowRuns j).map S_pt := funext fun j => (hLow j).2
    have hin_eq : ∀ j : Fin k, inOf j = j := fun j => (hLow j).1
    have hRProps_low : ∀ j : Fin k,
        1 ≤ (lowRuns j).length ∧ (lowRuns j).Nodup ∧
        (∀ u ∈ lowRuns j, u ≠ v₀) ∧
        (∀ r : ℕ, r + 1 < (lowRuns j).length →
          InStarTri ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0)) := by
      intro j
      exact ⟨(hRunProps j).1, (hRunStar j).1,
        fun u hu => ((hRunProps j).2.2.2.1 u hu).1,
        fun r hr => hTriMemToStar ((hRunStar j).2.2.2.2.2.2.2.2.2.1 r hr)⟩
    have hRDisj_low : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (lowRuns j₁) (lowRuns j₂) :=
      fun j₁ j₂ hne => (hRunDisj j₁ j₂ hne).1
    have hREnds_low : ∀ j : Fin k,
        let sIn : Fin (2 * k) := ⟨2 * (inOf j).val, by omega⟩
        let sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
        let u0 := (lowRuns j).getD 0 0
        let uLast := (lowRuns j).getD ((lowRuns j).length - 1) 0
        ∃ (vIn vOut : ℕ) (γIn γOut : ℝ),
          vIn ≠ v₀ ∧ vOut ≠ v₀ ∧
          0 < γIn ∧ γIn < 1 ∧ 0 < γOut ∧ γOut < 1 ∧
          InStarTri vIn u0 ∧ Q_star sIn = γIn • (X vIn).1 + (1 - γIn) • (X u0).1 ∧
          InStarTri uLast vOut ∧ Q_star sOut = γOut • (X vOut).1 + (1 - γOut) • (X uLast).1 ∧
          (∀ j'' : Fin k, vIn ∉ lowRuns j'' ∧ vOut ∉ lowRuns j'') ∧
          ((lowRuns j).length = 1 → vIn ≠ vOut) := by
      intro j sIn sOut u0 uLast
      have hsIn_eq : sIn = ⟨2 * j.val, by omega⟩ := Fin.ext (by simp [sIn, hin_eq j])
      rcases hRunStar j with ⟨_, _, hu0_eq, huL_eq, _, _, _, _, _, _, _⟩
      have hu0_sIn : u0 = (bdyEdges sIn).2 := by rw [hsIn_eq]; exact hu0_eq
      have huL_sOut : uLast = (bdyEdges sOut).2 := huL_eq
      obtain ⟨hαI0, hαI1⟩ := hAlpha01 sIn
      obtain ⟨hαO0, hαO1⟩ := hAlpha01 sOut
      refine ⟨(bdyEdges sIn).1, (bdyEdges sOut).1,
        edgeAlpha (bdyEdges sIn), edgeAlpha (bdyEdges sOut),
        (hBdyProps sIn).1, (hBdyProps sOut).1, hαI0, hαI1, hαO0, hαO1,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hu0_sIn]; exact hBdyStar sIn
      · rw [hu0_sIn]; rfl
      · rw [huL_sOut]; exact hInStarSymm (hBdyStar sOut)
      · rw [huL_sOut]; rfl
      · intro j''
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · linarith [((hRunProps j'').2.2.2.1 _ hm).2, (hBdyProps sIn).2.2.1]
        · linarith [((hRunProps j'').2.2.2.1 _ hm).2, (hBdyProps sOut).2.2.1]
      · intro hlen1 hv_eq
        have hsnd_eq : (bdyEdges sIn).2 = (bdyEdges sOut).2 := by
          rw [← hu0_sIn, ← huL_sOut]
          dsimp only [u0, uLast]
          rw [hlen1]
        have hs_eq : sIn = sOut := hBdyInj (Prod.ext hv_eq hsnd_eq)
        have hval := congrArg Fin.val hs_eq
        rw [hsIn_eq] at hval
        dsimp [sOut] at hval
        omega
    obtain ⟨hTh, hC4, hC5⟩ := hOneSided lowRuns inOf hRProps_low hRDisj_low hREnds_low
    dsimp only [chordChain]
    rw [hch_eq]
    exact ⟨hLegBridge _ inOf hTh, hC4, hC5⟩

  · 
    let hiRuns : Fin k → List ℕ := fun j => (highRuns j).reverse
    have hch_eq : chFn = fun j => (hiRuns j).map S_pt := funext fun j => (hHigh j).2
    have hin_eq : ∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ :=
      fun j => (hHigh j).1
    have hRevGet : ∀ (j : Fin k) (r : ℕ), r < (highRuns j).length →
        (hiRuns j).getD r 0 = (highRuns j).getD ((highRuns j).length - 1 - r) 0 := by
      intro j r hr
      have hr_rev : r < (hiRuns j).length := by simpa [hiRuns] using hr
      have hr_sub : (highRuns j).length - 1 - r < (highRuns j).length := by omega
      rw [List.getD_eq_getElem _ 0 hr_rev, List.getD_eq_getElem _ 0 hr_sub]
      exact List.getElem_reverse hr_rev
    have hRProps_hi : ∀ j : Fin k,
        1 ≤ (hiRuns j).length ∧ (hiRuns j).Nodup ∧
        (∀ w ∈ hiRuns j, w ≠ v₀) ∧
        (∀ r : ℕ, r + 1 < (hiRuns j).length →
          InStarTri ((hiRuns j).getD r 0) ((hiRuns j).getD (r + 1) 0)) := by
      intro j
      have hm1 : 1 ≤ (highRuns j).length := (hRunProps j).2.1
      refine ⟨by simpa [hiRuns] using hm1, List.nodup_reverse.mpr (hRunStar j).2.1,
        fun w hw => ((hRunProps j).2.2.2.2 w (List.mem_reverse.mp hw)).1, ?_⟩
      intro r hr
      have hr_raw : r + 1 < (highRuns j).length := by simpa [hiRuns] using hr
      rw [hRevGet j r (by omega), hRevGet j (r + 1) hr_raw]
      set r' := (highRuns j).length - 1 - (r + 1)
      have hsucc : (highRuns j).length - 1 - r = r' + 1 := by omega
      rw [hsucc]
      exact hInStarSymm (hTriMemToStar ((hRunStar j).2.2.2.2.2.2.2.2.2.2 r' (by omega)))
    have hRDisj_hi : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (hiRuns j₁) (hiRuns j₂) := by
      intro j₁ j₂ hne w hw1 hw2
      exact (hRunDisj j₁ j₂ hne).2 (List.mem_reverse.mp hw1) (List.mem_reverse.mp hw2)
    have hREnds_hi : ∀ j : Fin k,
        let sIn : Fin (2 * k) := ⟨2 * (inOf j).val, by omega⟩
        let sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
        let u0 := (hiRuns j).getD 0 0
        let uLast := (hiRuns j).getD ((hiRuns j).length - 1) 0
        ∃ (vIn vOut : ℕ) (γIn γOut : ℝ),
          vIn ≠ v₀ ∧ vOut ≠ v₀ ∧
          0 < γIn ∧ γIn < 1 ∧ 0 < γOut ∧ γOut < 1 ∧
          InStarTri vIn u0 ∧ Q_star sIn = γIn • (X vIn).1 + (1 - γIn) • (X u0).1 ∧
          InStarTri uLast vOut ∧ Q_star sOut = γOut • (X vOut).1 + (1 - γOut) • (X uLast).1 ∧
          (∀ j'' : Fin k, vIn ∉ hiRuns j'' ∧ vOut ∉ hiRuns j'') ∧
          ((hiRuns j).length = 1 → vIn ≠ vOut) := by
      intro j sIn sOut u0 uLast
      let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
      have hsIn_eq : sIn = ⟨2 * jNext.val, by omega⟩ := Fin.ext (by simp [sIn, jNext, hin_eq j])
      have hm1 : 1 ≤ (highRuns j).length := (hRunProps j).2.1
      rcases hRunStar j with ⟨_, _, _, _, hH0, hHL, _, _, _, _, _⟩
      have hu0_eq : u0 = (bdyEdges sIn).1 := by
        dsimp only [u0]
        rw [hRevGet j 0 (by omega), Nat.sub_zero, hsIn_eq]
        exact hHL
      have huL_eq : uLast = (bdyEdges sOut).1 := by
        dsimp only [uLast]
        have hlen_rev : (hiRuns j).length = (highRuns j).length := List.length_reverse
        rw [hlen_rev, hRevGet j ((highRuns j).length - 1) (by omega), Nat.sub_self]
        exact hH0
      obtain ⟨hαI0, hαI1⟩ := hAlpha01 sIn
      obtain ⟨hαO0, hαO1⟩ := hAlpha01 sOut
      refine ⟨(bdyEdges sIn).2, (bdyEdges sOut).2,
        1 - edgeAlpha (bdyEdges sIn), 1 - edgeAlpha (bdyEdges sOut),
        (hBdyProps sIn).2.1, (hBdyProps sOut).2.1,
        by linarith, by linarith, by linarith, by linarith,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hu0_eq]; exact hInStarSymm (hBdyStar sIn)
      · rw [hu0_eq, sub_sub_cancel]; exact add_comm _ _
      · rw [huL_eq]; exact hBdyStar sOut
      · rw [huL_eq, sub_sub_cancel]; exact add_comm _ _
      · intro j''
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · linarith [((hRunProps j'').2.2.2.2 _ (List.mem_reverse.mp hm)).2, (hBdyProps sIn).2.2.2]
        · linarith [((hRunProps j'').2.2.2.2 _ (List.mem_reverse.mp hm)).2, (hBdyProps sOut).2.2.2]
      · intro hlen1 hv_eq
        have hfst_eq : (bdyEdges sIn).1 = (bdyEdges sOut).1 := by
          rw [← hu0_eq, ← huL_eq]
          dsimp only [u0, uLast]
          rw [hlen1]
        have hs_eq : sIn = sOut := hBdyInj (Prod.ext hfst_eq hv_eq)
        have hval := congrArg Fin.val hs_eq
        dsimp [sIn, sOut] at hval
        omega
    obtain ⟨hTh, hC4, hC5⟩ := hOneSided hiRuns inOf hRProps_hi hRDisj_hi hREnds_hi
    dsimp only [chordChain]
    rw [hch_eq]
    exact ⟨hLegBridge _ inOf hTh, hC4, hC5⟩

  · 
    let j1 : Fin k := ⟨1 % k, Nat.mod_lt _ hk_pos⟩
    let j2 : Fin k := ⟨2 % k, Nat.mod_lt _ hk_pos⟩
    have hIn1' : inOf j1 = j0 := hIn1
    have hCh1' : chFn j1 = [VStar] := hCh1
    have hIn0' : inOf j0 = j1 := hIn0
    have hIn2' : inOf j2 = j2 := hIn2
    have hCh2' : chFn j2 = (lowRuns j2).map S_pt := hCh2
    have hj0_val : j0.val = 0 := rfl
    have hj1_val : j1.val = 1 := by simp [j1, hk3]
    have hj2_val : j2.val = 2 := by simp [j2, hk3]
    have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; omega
    have hj02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; omega
    have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; omega
    have hj_cases : ∀ j' : Fin k, j' = j0 ∨ j' = j1 ∨ j' = j2 := by
      intro j'
      have hj_lt : j'.val < 3 := by omega
      rcases (by omega : j'.val = 0 ∨ j'.val = 1 ∨ j'.val = 2) with h | h | h
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Or.inl (Fin.ext (by omega)))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))

    have hSingleList : ∀ L : List ℕ, L.length = 1 → L = [L.getD 0 0] := by
      intro L hL
      rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simp at hL
      · rfl
      · simp at hL

    set u0 := (lowRuns j0).getD 0 0
    set u1 := (lowRuns j1).getD 0 0
    set u2 := (lowRuns j2).getD 0 0
    set w0 := (highRuns j0).getD 0 0
    set w1 := (highRuns j1).getD 0 0
    set w2 := (highRuns j2).getD 0 0

    have hLowEq : ∀ j : Fin k, lowRuns j = [(lowRuns j).getD 0 0] :=
      fun j => hSingleList _ ((hRunProps j).2.2.1 hk3).1
    have hHighEq : ∀ j : Fin k, highRuns j = [(highRuns j).getD 0 0] :=
      fun j => hSingleList _ ((hRunProps j).2.2.1 hk3).2

    have hu0_mem : u0 ∈ lowRuns j0 := by rw [hLowEq j0]; simp [u0]
    have hu1_mem : u1 ∈ lowRuns j1 := by rw [hLowEq j1]; simp [u1]
    have hu2_mem : u2 ∈ lowRuns j2 := by rw [hLowEq j2]; simp [u2]
    have hw0_mem : w0 ∈ highRuns j0 := by rw [hHighEq j0]; simp [w0]
    have hw1_mem : w1 ∈ highRuns j1 := by rw [hHighEq j1]; simp [w1]
    have hw2_mem : w2 ∈ highRuns j2 := by rw [hHighEq j2]; simp [w2]

    obtain ⟨hu0_v0, hu0_lo⟩ := (hRunProps j0).2.2.2.1 u0 hu0_mem
    obtain ⟨hu1_v0, hu1_lo⟩ := (hRunProps j1).2.2.2.1 u1 hu1_mem
    obtain ⟨hu2_v0, hu2_lo⟩ := (hRunProps j2).2.2.2.1 u2 hu2_mem
    obtain ⟨hw0_v0, hw0_hi⟩ := (hRunProps j0).2.2.2.2 w0 hw0_mem
    obtain ⟨hw1_v0, hw1_hi⟩ := (hRunProps j1).2.2.2.2 w1 hw1_mem
    obtain ⟨hw2_v0, hw2_hi⟩ := (hRunProps j2).2.2.2.2 w2 hw2_mem

    have hu01 : u0 ≠ u1 := fun h => (hRunDisj j0 j1 hj01).1 hu0_mem (h ▸ hu1_mem)
    have hu02 : u0 ≠ u2 := fun h => (hRunDisj j0 j2 hj02).1 hu0_mem (h ▸ hu2_mem)
    have hu12 : u1 ≠ u2 := fun h => (hRunDisj j1 j2 hj12).1 hu1_mem (h ▸ hu2_mem)
    have hw01 : w0 ≠ w1 := fun h => (hRunDisj j0 j1 hj01).2 hw0_mem (h ▸ hw1_mem)
    have hw02 : w0 ≠ w2 := fun h => (hRunDisj j0 j2 hj02).2 hw0_mem (h ▸ hw2_mem)
    have hw12 : w1 ≠ w2 := fun h => (hRunDisj j1 j2 hj12).2 hw1_mem (h ▸ hw2_mem)
    have huw_ne : ∀ {u w : ℕ}, (X u).2 < tStar → tStar < (X w).2 → u ≠ w := by
      intro u w h1 h2 heq; rw [heq] at h1; linarith

    let s0 : Fin (2 * k) := ⟨0, by omega⟩
    let s1 : Fin (2 * k) := ⟨1, by omega⟩
    let s2 : Fin (2 * k) := ⟨2, by omega⟩
    let s3 : Fin (2 * k) := ⟨3, by omega⟩
    let s4 : Fin (2 * k) := ⟨4, by omega⟩
    let s5 : Fin (2 * k) := ⟨5, by omega⟩

    have hbdy012 :
        bdyEdges s0 = (w2, u0) ∧ bdyEdges s1 = (w0, u0) ∧ bdyEdges s2 = (w0, u1) ∧
        bdyEdges s3 = (w1, u1) ∧ bdyEdges s4 = (w1, u2) ∧ bdyEdges s5 = (w2, u2) := by
      rcases hRunStar j0 with ⟨_, _, hL0_0, hLL_0, hH0_0, hHL_0, _, _, _, _, _⟩
      rcases hRunStar j1 with ⟨_, _, hL0_1, hLL_1, hH0_1, hHL_1, _, _, _, _, _⟩
      rcases hRunStar j2 with ⟨_, _, hL0_2, hLL_2, hH0_2, hHL_2, _, _, _, _, _⟩
      rw [((hRunProps j0).2.2.1 hk3).1] at hLL_0
      rw [((hRunProps j0).2.2.1 hk3).2] at hHL_0
      rw [((hRunProps j1).2.2.1 hk3).1] at hLL_1
      rw [((hRunProps j1).2.2.1 hk3).2] at hHL_1
      rw [((hRunProps j2).2.2.1 hk3).1] at hLL_2
      rw [((hRunProps j2).2.2.1 hk3).2] at hHL_2
      have hs0 : (⟨2 * j0.val, by omega⟩ : Fin (2 * k)) = s0 := Fin.ext (by simp [s0, hj0_val])
      have hs1 : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * k)) = s1 := Fin.ext (by simp [s1, hj0_val])
      have hs2a : (⟨2 * (⟨(j0.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val, by omega⟩ : Fin (2 * k)) = s2 :=
        Fin.ext (by simp [s2, hj0_val, hk3])
      have hs2b : (⟨2 * j1.val, by omega⟩ : Fin (2 * k)) = s2 := Fin.ext (by simp [s2, hj1_val])
      have hs3 : (⟨2 * j1.val + 1, by omega⟩ : Fin (2 * k)) = s3 := Fin.ext (by simp [s3, hj1_val])
      have hs4a : (⟨2 * (⟨(j1.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val, by omega⟩ : Fin (2 * k)) = s4 :=
        Fin.ext (by simp [s4, hj1_val, hk3])
      have hs4b : (⟨2 * j2.val, by omega⟩ : Fin (2 * k)) = s4 := Fin.ext (by simp [s4, hj2_val])
      have hs5 : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) = s5 := Fin.ext (by simp [s5, hj2_val])
      have hs0a : (⟨2 * (⟨(j2.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val, by omega⟩ : Fin (2 * k)) = s0 :=
        Fin.ext (by simp [s0, hj2_val, hk3])
      rw [hs0] at hL0_0; rw [hs1] at hLL_0 hH0_0; rw [hs2a] at hHL_0
      rw [hs2b] at hL0_1; rw [hs3] at hLL_1 hH0_1; rw [hs4a] at hHL_1
      rw [hs4b] at hL0_2; rw [hs5] at hLL_2 hH0_2; rw [hs0a] at hHL_2
      exact ⟨Prod.ext hHL_2.symm hL0_0.symm, Prod.ext hH0_0.symm hLL_0.symm,
        Prod.ext hHL_0.symm hL0_1.symm, Prod.ext hH0_1.symm hLL_1.symm,
        Prod.ext hHL_1.symm hL0_2.symm, Prod.ext hH0_2.symm hLL_2.symm⟩
    rcases hbdy012 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩

    have hCh0_eq : chFn j0 = [S_pt w0] := by rw [hCh0, hHighEq j0]; rfl
    have hCh2_eq : chFn j2 = [S_pt u2] := by rw [hCh2', hLowEq j2]; rfl
    have hChLen1 : ∀ j' : Fin k, (chFn j').length = 1 := by
      intro j'
      rcases hj_cases j' with rfl | rfl | rfl
      · simp [hCh0_eq]
      · simp [hCh1']
      · simp [hCh2_eq]

    have hChain_j0 : chordChain j0 = [Z_pt s2, S_pt w0, Z_pt s1] := by
      have hi : (⟨2 * (inOf j0).val, by omega⟩ : Fin (2 * k)) = s2 :=
        Fin.ext (by dsimp [s2]; rw [hIn0', hj1_val])
      have ho : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * k)) = s1 :=
        Fin.ext (by dsimp [s1]; rw [hj0_val])
      simp [chordChain, hi, ho, hCh0_eq]
    have hChain_j1 : chordChain j1 = [Z_pt s0, VStar, Z_pt s3] := by
      have hi : (⟨2 * (inOf j1).val, by omega⟩ : Fin (2 * k)) = s0 :=
        Fin.ext (by dsimp [s0]; rw [hIn1', hj0_val])
      have ho : (⟨2 * j1.val + 1, by omega⟩ : Fin (2 * k)) = s3 :=
        Fin.ext (by dsimp [s3]; rw [hj1_val])
      simp [chordChain, hi, ho, hCh1']
    have hChain_j2 : chordChain j2 = [Z_pt s4, S_pt u2, Z_pt s5] := by
      have hi : (⟨2 * (inOf j2).val, by omega⟩ : Fin (2 * k)) = s4 :=
        Fin.ext (by dsimp [s4]; rw [hIn2', hj2_val])
      have ho : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) = s5 :=
        Fin.ext (by dsimp [s5]; rw [hj2_val])
      simp [chordChain, hi, ho, hCh2_eq]

    let VeeSpec : List R3 → Bool → Bool → Prop := fun C bw bu =>
      C.length = 3 ∧
      ∃ uPin : ℕ,
        (∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • C.getD 0 0 + τ • C.getD 1 0) W ∧
            1 - ρ_in ≤ W v₀ ∧ (W v₀ = 1 - ρ_in ↔ τ = 0) ∧
            (W uPin = 0 → τ = 1) ∧
            (if bw then 0 < W w0 else W w0 = 0) ∧
            (if bu then 0 < W u2 else W u2 = 0)) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • C.getD 1 0 + τ • C.getD 2 0) W ∧
            1 - ρ_in ≤ W v₀ ∧ (W v₀ = 1 - ρ_in ↔ τ = 1) ∧
            W uPin = 0 ∧
            (if bw then 0 < W w0 else W w0 = 0) ∧
            (if bu then 0 < W u2 else W u2 = 0))

    have hQ_edge : ∀ (s : Fin (2 * k)) (a b : ℕ), bdyEdges s = (a, b) →
        InStarTri a b ∧
        Q_star s = edgeAlpha (bdyEdges s) • (X a).1 + (1 - edgeAlpha (bdyEdges s)) • (X b).1 := by
      intro s a b hb
      have hT := hBdyStar s
      rw [hb] at hT
      have h1 : (bdyEdges s).1 = a := by rw [hb]
      have h2 : (bdyEdges s).2 = b := by rw [hb]
      have hQ : Q_star s =
          edgeAlpha (bdyEdges s) • (X (bdyEdges s).1).1 +
          (1 - edgeAlpha (bdyEdges s)) • (X (bdyEdges s).2).1 := rfl
      rw [hQ, h1, h2]
      exact ⟨hT, rfl⟩

    have hVee0 : VeeSpec (chordChain j0) true false := by
      rw [hChain_j0]
      refine ⟨rfl, u1, ?_, ?_⟩
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT2, hQ2⟩ := hQ_edge s2 w0 u1 hb2
        obtain ⟨hα2_0, hα2_1⟩ := hAlpha01 s2
        refine ⟨_, hSegTri3Wt w0 u1 _ _ _ _ _ _ _ _ τ hT2
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s2 w0 u1 _ _ hQ2)
          (by linarith) (by positivity) le_rfl (by ring) (hS_left w0 u1) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw0_v0 hu1_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw0_v0 hu1_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · intro h0
          rw [hWt3_2 _ _ _ hu1_v0 (huw_ne hu1_lo hw0_hi)] at h0
          have hpos : 0 < ρ_in * (1 - edgeAlpha (bdyEdges s2)) :=
            mul_pos hρ_in_pos (by linarith)
          nlinarith
        · rw [if_pos rfl, hWt3_1 _ _ _ hw0_v0 (Ne.symm (huw_ne hu1_lo hw0_hi))]
          exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (mul_pos hρ_in_pos hα2_0) (by linarith)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hu2_v0 (huw_ne hu2_lo hw0_hi) (Ne.symm hu12)
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT1, hQ1⟩ := hQ_edge s1 w0 u0 hb1
        obtain ⟨hα1_0, hα1_1⟩ := hAlpha01 s1
        refine ⟨_, hSegTri3Wt w0 u0 _ _ _ _ _ _ _ _ τ hT1
          (by linarith) (by positivity) le_rfl (by ring) (hS_left w0 u0)
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s1 w0 u0 _ _ hQ1) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw0_v0 hu0_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw0_v0 hu0_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · exact hWt3_out _ _ _ hu1_v0 (huw_ne hu1_lo hw0_hi) (Ne.symm hu01)
        · rw [if_pos rfl, hWt3_1 _ _ _ hw0_v0 (Ne.symm (huw_ne hu0_lo hw0_hi))]
          exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (by linarith) (mul_pos hρ_in_pos hα1_0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hu2_v0 (huw_ne hu2_lo hw0_hi) (Ne.symm hu02)

    have hVee1 : VeeSpec (chordChain j1) false false := by
      rw [hChain_j1]
      refine ⟨rfl, w2, ?_, ?_⟩
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT0, hQ0⟩ := hQ_edge s0 w2 u0 hb0
        obtain ⟨hα0_0, hα0_1⟩ := hAlpha01 s0
        refine ⟨_, hSegTri3Wt w2 u0 _ _ _ _ _ _ _ _ τ hT0
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s0 w2 u0 _ _ hQ0)
          zero_le_one le_rfl le_rfl (by ring) (hV_decomp w2 u0) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw2_v0 hu0_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw2_v0 hu0_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · intro h0
          rw [hWt3_1 _ _ _ hw2_v0 (Ne.symm (huw_ne hu0_lo hw2_hi))] at h0
          have hpos : 0 < ρ_in * edgeAlpha (bdyEdges s0) := mul_pos hρ_in_pos hα0_0
          nlinarith
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hw0_v0 hw02 (Ne.symm (huw_ne hu0_lo hw0_hi))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hu2_v0 (huw_ne hu2_lo hw2_hi) (Ne.symm hu02)
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT3, hQ3⟩ := hQ_edge s3 w1 u1 hb3
        obtain ⟨hα3_0, hα3_1⟩ := hAlpha01 s3
        refine ⟨_, hSegTri3Wt w1 u1 _ _ _ _ _ _ _ _ τ hT3
          zero_le_one le_rfl le_rfl (by ring) (hV_decomp w1 u1)
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s3 w1 u1 _ _ hQ3) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw1_v0 hu1_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw1_v0 hu1_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · exact hWt3_out _ _ _ hw2_v0 (Ne.symm hw12) (Ne.symm (huw_ne hu1_lo hw2_hi))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hw0_v0 hw01 (Ne.symm (huw_ne hu1_lo hw0_hi))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hu2_v0 (huw_ne hu2_lo hw1_hi) (Ne.symm hu12)

    have hVee2 : VeeSpec (chordChain j2) false true := by
      rw [hChain_j2]
      refine ⟨rfl, w1, ?_, ?_⟩
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT4, hQ4⟩ := hQ_edge s4 w1 u2 hb4
        obtain ⟨hα4_0, hα4_1⟩ := hAlpha01 s4
        refine ⟨_, hSegTri3Wt w1 u2 _ _ _ _ _ _ _ _ τ hT4
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s4 w1 u2 _ _ hQ4)
          (by linarith) le_rfl (by positivity) (by ring) (hS_right w1 u2) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw1_v0 hu2_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw1_v0 hu2_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · intro h0
          rw [hWt3_1 _ _ _ hw1_v0 (Ne.symm (huw_ne hu2_lo hw1_hi))] at h0
          have hpos : 0 < ρ_in * edgeAlpha (bdyEdges s4) := mul_pos hρ_in_pos hα4_0
          nlinarith
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hw0_v0 hw01 (Ne.symm (huw_ne hu2_lo hw0_hi))
        · rw [if_pos rfl, hWt3_2 _ _ _ hu2_v0 (huw_ne hu2_lo hw1_hi)]
          exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (mul_pos hρ_in_pos (by linarith)) (by linarith)
      · intro τ hτ
        rcases hτ with ⟨hτ0, hτ1⟩
        obtain ⟨hT5, hQ5⟩ := hQ_edge s5 w2 u2 hb5
        obtain ⟨hα5_0, hα5_1⟩ := hAlpha01 s5
        refine ⟨_, hSegTri3Wt w2 u2 _ _ _ _ _ _ _ _ τ hT5
          (by linarith) le_rfl (by positivity) (by ring) (hS_right w2 u2)
          (by linarith) (by positivity) (mul_nonneg hρ_in_pos.le (by linarith)) (by ring)
          (hZ_decomp s5 w2 u2 _ _ hQ5) ⟨hτ0, hτ1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWt3_0 _ _ _ hw2_v0 hu2_v0]; nlinarith
        · rw [hWt3_0 _ _ _ hw2_v0 hu2_v0]
          exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩
        · exact hWt3_out _ _ _ hw1_v0 hw12 (Ne.symm (huw_ne hu2_lo hw1_hi))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hWt3_out _ _ _ hw0_v0 hw02 (Ne.symm (huw_ne hu2_lo hw0_hi))
        · rw [if_pos rfl, hWt3_2 _ _ _ hu2_v0 (huw_ne hu2_lo hw2_hi)]
          exact hPosBlend τ _ _ ⟨hτ0, hτ1⟩ (by linarith) (mul_pos hρ_in_pos (by linarith))

    let sigW : Fin k → Bool := fun j' => decide (j'.val = 0)
    let sigU : Fin k → Bool := fun j' => decide (j'.val = 2)
    have hVeeOf : ∀ j' : Fin k, VeeSpec (chordChain j') (sigW j') (sigU j') := by
      intro j'
      rcases hj_cases j' with rfl | rfl | rfl
      · simpa [sigW, sigU, hj0_val] using hVee0
      · simpa [sigW, sigU, hj1_val] using hVee1
      · simpa [sigW, sigU, hj2_val] using hVee2

    have hVeeSeg : ∀ (j' : Fin k) (a : ℕ), a + 1 < (chordChain j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • (chordChain j').getD a 0 + τ • (chordChain j').getD (a + 1) 0) W ∧
            1 - ρ_in ≤ W v₀ ∧
            (W v₀ = 1 - ρ_in → (a = 0 ∧ τ = 0) ∨ (a = (chFn j').length ∧ τ = 1)) ∧
            (if sigW j' then 0 < W w0 else W w0 = 0) ∧
            (if sigU j' then 0 < W u2 else W u2 = 0) := by
      intro j' a ha τ hτ
      obtain ⟨hlen3, uPin, hS0, hS1⟩ := hVeeOf j'
      rw [hlen3] at ha
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · obtain ⟨W, hW, hge, heq0, _, hbw, hbu⟩ := hS0 τ hτ
        exact ⟨W, hW, hge, fun h => Or.inl ⟨rfl, heq0.mp h⟩, hbw, hbu⟩
      · obtain ⟨W, hW, hge, heq1, _, hbw, hbu⟩ := hS1 τ hτ
        rw [hChLen1 j']
        exact ⟨W, hW, hge, fun h => Or.inr ⟨rfl, heq1.mp h⟩, hbw, hbu⟩

    have hTh_mid : ∀ (j' : Fin k) (a : ℕ), a + 1 < (chordChain j').length →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∃ W : ℕ → ℝ,
            HasStarWt ((1 - τ) • (chordChain j').getD a 0 + τ • (chordChain j').getD (a + 1) 0) W ∧
            1 - ρ_in ≤ W v₀ ∧
            (W v₀ = 1 - ρ_in → (a = 0 ∧ τ = 0) ∨ (a = (chFn j').length ∧ τ = 1)) := by
      intro j' a ha τ hτ
      obtain ⟨W, hW, hge, himp, _, _⟩ := hVeeSeg j' a ha τ hτ
      exact ⟨W, hW, hge, himp⟩

    refine ⟨hLegBridge chFn inOf hTh_mid, ?_, ?_⟩
    · intro j'
      obtain ⟨hlen3, uPin, hS0, hS1⟩ := hVeeOf j'
      refine ⟨?_, ?_, ?_⟩
      · intro a ha heq_pt
        rw [hlen3] at ha
        have h01 : ((1 - (0 : ℝ)) • (chordChain j').getD a 0 + (0 : ℝ) • (chordChain j').getD (a + 1) 0) =
            ((1 - (1 : ℝ)) • (chordChain j').getD a 0 + (1 : ℝ) • (chordChain j').getD (a + 1) 0) := by
          rw [heq_pt]; simp
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
        · obtain ⟨W0, hW0, _, heq0, _, _, _⟩ := hS0 0 ⟨le_rfl, zero_le_one⟩
          obtain ⟨W1, hW1, _, heq1, _, _, _⟩ := hS0 1 ⟨zero_le_one, le_rfl⟩
          have hv := hStarWtEq hW0 hW1 h01 v₀
          have h10 : (1 : ℝ) = 0 := heq1.mp (hv.symm.trans (heq0.mpr rfl))
          norm_num at h10
        · obtain ⟨W0, hW0, _, heq0, _, _, _⟩ := hS1 0 ⟨le_rfl, zero_le_one⟩
          obtain ⟨W1, hW1, _, heq1, _, _, _⟩ := hS1 1 ⟨zero_le_one, le_rfl⟩
          have hv := hStarWtEq hW0 hW1 h01 v₀
          have h01' : (0 : ℝ) = 1 := heq0.mp (hv.trans (heq1.mpr rfl))
          norm_num at h01'
      · intro a ha p ⟨hp1, hp2⟩
        rw [hlen3] at ha
        have ha0 : a = 0 := by omega
        subst ha0
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨τ₁, hτ₁, hp1⟩
        rcases hp2 with ⟨τ₂, hτ₂, hp2⟩
        dsimp only at hp1 hp2
        obtain ⟨W0, hW0, _, _, hPin0, _, _⟩ := hS0 τ₁ hτ₁
        obtain ⟨W1, hW1, _, _, hPin1, _, _⟩ := hS1 τ₂ hτ₂
        have huP := hStarWtEq hW0 hW1 (hp1.trans hp2.symm) uPin
        have hτ₁_one : τ₁ = 1 := hPin0 (huP.trans hPin1)
        rw [Set.mem_singleton_iff, ← hp1, hτ₁_one]
        simp
      · intro a₁ a₂ hgap ha₂
        rw [hlen3] at ha₂
        omega
    · intro j'₁ j'₂ hne a₁ a₂ ha₁ ha₂
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [segment_eq_image] at hp1 hp2
      rcases hp1 with ⟨τ₁, hτ₁, hp1⟩
      rcases hp2 with ⟨τ₂, hτ₂, hp2⟩
      dsimp only at hp1 hp2
      obtain ⟨W₁, hW₁, _, _, hbw₁, hbu₁⟩ := hVeeSeg j'₁ a₁ ha₁ τ₁ hτ₁
      obtain ⟨W₂, hW₂, _, _, hbw₂, hbu₂⟩ := hVeeSeg j'₂ a₂ ha₂ τ₂ hτ₂
      have hW := hStarWtEq hW₁ hW₂ (hp1.trans hp2.symm)
      have hww := hW w0
      have huu := hW u2
      rcases hj_cases j'₁ with rfl | rfl | rfl <;> rcases hj_cases j'₂ with rfl | rfl | rfl
      · exact hne rfl
      · simp [sigW, hj0_val, hj1_val] at hbw₁ hbw₂; linarith
      · simp [sigW, hj0_val, hj2_val] at hbw₁ hbw₂; linarith
      · simp [sigW, hj0_val, hj1_val] at hbw₁ hbw₂; linarith
      · exact hne rfl
      · simp [sigU, hj1_val, hj2_val] at hbu₁ hbu₂; linarith
      · simp [sigW, hj0_val, hj2_val] at hbw₁ hbw₂; linarith
      · simp [sigU, hj1_val, hj2_val] at hbu₁ hbu₂; linarith
      · exact hne rfl

