import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_disk_seed_tets_and_edge_sector_coherence : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      (∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsZHDiskSeedTet K₁ DVerts τ b t₁) ∧
      (∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
        IsZHDiskSeedTet K₁ DVerts τ true t₁ ∨ IsZHDiskSeedTet K₁ DVerts τ false t₁) ∧
      (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ →
        ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ →
        ∀ b : Bool, ∀ t₁ t₂,
          IsZHDiskSeedTet K₁ DVerts τ₁ b t₁ →
          IsZHDiskSeedTet K₁ DVerts τ₂ b t₂ →
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t₁ t₂) ∧
      (∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        u ∈ tetFinset t → v ∈ tetFinset t →
        ∃ τ ∈ dTris, ∃ b : Bool, ∃ t_seed,
          ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ ∧
          IsZHDiskSeedTet K₁ DVerts τ b t_seed ∧
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t ∧
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts v) t_seed t) ∧
      (∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
        ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ b : Bool, ∃ t_seed,
          IsZHDiskSeedTet K₁ DVerts τ b t_seed ∧
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t) :=
by
  have zh_s4_oriented_face_det_and_flip :
      ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n),
        (tetFinset t).card = 4 →
        (∀ a b c : Fin n, zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a) ∧
        (∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t, ∀ c ∈ tetFinset t, ∀ w ∈ tetFinset t,
          a ≠ b → a ≠ c → a ≠ w → b ≠ c → b ≠ w → c ≠ w →
          (zhTetHasOrientedFace t a c b = true ∧ zhTetHasOrientedFace t a b c = false ∧
            ∀ P : Fin n → R3,
              det3Vec (P b - P a) (P c - P a) (P w - P a) =
                det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1)) ∨
          (zhTetHasOrientedFace t a c b = false ∧ zhTetHasOrientedFace t a b c = true ∧
            ∀ P : Fin n → R3,
              det3Vec (P b - P a) (P c - P a) (P w - P a) =
                - det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1))) ∧
        (∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ x ∈ tetFinset t, ∀ y ∈ tetFinset t,
          u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
          zhTetHasOrientedFace t u x v = zhTetHasOrientedFace t u v y) := by
    intro n t hCard
    have hCyc3 : ∀ x y z a b c : Fin n,
        zhEvenCycle3 x y z a b c = zhEvenCycle3 x y z b c a := by
      intro x y z a b c
      unfold zhEvenCycle3
      exact decide_eq_decide.mpr (by tauto)
    have hCycFace : ∀ a b c : Fin n,
        zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
      intro a b c
      unfold zhTetHasOrientedFace
      rw [hCyc3 t.2.1 t.2.2.1 t.2.2.2 a b c,
          hCyc3 t.1 t.2.2.2 t.2.2.1 a b c,
          hCyc3 t.1 t.2.1 t.2.2.2 a b c,
          hCyc3 t.1 t.2.2.1 t.2.1 a b c]
    have hNot0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hm
      have heq : tetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := Finset.insert_eq_of_mem hm
      have hc1 := Finset.card_insert_le t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin n))
      have hc2 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin n))
      have hc3 : ({t.2.2.2} : Finset (Fin n)).card = 1 := Finset.card_singleton _
      rw [heq] at hCard
      omega
    have hCard3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 3 := by
      have hc := Finset.card_insert_of_notMem hNot0
      change (tetFinset t).card = _ at hc
      omega
    have hNot1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hm
      have heq : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) = {t.2.2.1, t.2.2.2} :=
        Finset.insert_eq_of_mem hm
      have hc2 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin n))
      have hc3 : ({t.2.2.2} : Finset (Fin n)).card = 1 := Finset.card_singleton _
      rw [heq] at hCard3
      omega
    have hCard2 : ({t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 2 := by
      have hc := Finset.card_insert_of_notMem hNot1
      omega
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro heq
      rw [heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hCard2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNot0 hNot1
    rcases hNot0 with ⟨h01, h02, h03⟩
    rcases hNot1 with ⟨h12, h13⟩
    let vt : Fin 4 → Fin n := fun i =>
      match i.val with
      | 0 => t.1
      | 1 => t.2.1
      | 2 => t.2.2.1
      | _ => t.2.2.2
    have hvt_inj : ∀ p q : Fin 4, vt p = vt q ↔ p = q := by
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp [vt, h01, h02, h03, h12, h13, h23,
          Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    have hvt_mem : ∀ z ∈ tetFinset t, ∃ i : Fin 4, z = vt i := by
      intro z hz
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hEven4 : ∀ p q r i j k : Fin 4,
        zhEvenCycle3 (vt p) (vt q) (vt r) (vt i) (vt j) (vt k) = zhEvenCycle3 p q r i j k := by
      intro p q r i j k
      unfold zhEvenCycle3
      simp only [hvt_inj]
    let t4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
    have hFace4 : ∀ i j k : Fin 4,
        zhTetHasOrientedFace t (vt i) (vt j) (vt k) =
          zhTetHasOrientedFace t4 i j k := by
      intro i j k
      change (zhEvenCycle3 (vt 1) (vt 2) (vt 3) (vt i) (vt j) (vt k) ||
        zhEvenCycle3 (vt 0) (vt 3) (vt 2) (vt i) (vt j) (vt k) ||
        zhEvenCycle3 (vt 0) (vt 1) (vt 3) (vt i) (vt j) (vt k) ||
        zhEvenCycle3 (vt 0) (vt 2) (vt 1) (vt i) (vt j) (vt k)) = _
      rw [hEven4, hEven4, hEven4, hEven4]
      rfl
    let inv4 (i j k l : Fin 4) : ℕ :=
      (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if l < i then 1 else 0) +
      (if k < j then 1 else 0) + (if l < j then 1 else 0) + (if l < k then 1 else 0)
    let check4 (i j k l : Fin 4) : Bool :=
      (i == j) || (i == k) || (i == l) || (j == k) || (j == l) || (k == l) ||
      ((zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k ==
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j) &&
       (zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j ==
          zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j l) &&
       (zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j ==
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) j k i) &&
       (zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j ==
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i l j) &&
       zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) 0 2 1)
    have hCheckAll : ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        (List.finRange 4).all fun k => (List.finRange 4).all fun l => check4 i j k l) = true := by
      decide
    have hFin4Bool : ∀ i j k l : Fin 4,
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k =
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j ∧
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j =
          zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j l ∧
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j =
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) j k i ∧
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j =
          !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i l j ∧
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) 0 2 1 = true := by
      intro i j k l hij hik hil hjk hjl hkl
      have h1 := List.all_eq_true.mp hCheckAll i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
      have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
      have h4 := List.all_eq_true.mp h3 l (List.mem_finRange l)
      change check4 i j k l = true at h4
      dsimp only [check4] at h4
      rw [beq_eq_false_iff_ne.mpr hij, beq_eq_false_iff_ne.mpr hik,
          beq_eq_false_iff_ne.mpr hil, beq_eq_false_iff_ne.mpr hjk,
          beq_eq_false_iff_ne.mpr hjl, beq_eq_false_iff_ne.mpr hkl] at h4
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h4
      exact ⟨h4.1.1.1.1, h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2⟩
    let F3 (A B C D : R3) : ℝ := det3Vec (B - A) (C - A) (D - A)
    have hSw23 : ∀ A B C D : R3, F3 A B D C = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; ring
    have hSw12 : ∀ A B C D : R3, F3 A C B D = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; ring
    have hSw01 : ∀ A B C D : R3, F3 B A C D = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; ring
    have hSignDet : ∀ m : ℕ, ∀ i j k l : Fin 4,
        inv4 i j k l = m →
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ∀ Q : Fin 4 → R3,
          F3 (Q i) (Q j) (Q k) (Q l) =
            (if zhTetHasOrientedFace t4 i k j then (1 : ℝ) else -1) *
              F3 (Q 0) (Q 1) (Q 2) (Q 3) := by
      intro m
      refine @Nat.strongRecOn
        (fun m => ∀ i j k l : Fin 4, inv4 i j k l = m →
          i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ∀ Q : Fin 4 → R3,
            F3 (Q i) (Q j) (Q k) (Q l) =
              (if zhTetHasOrientedFace t4 i k j then (1 : ℝ) else -1) *
                F3 (Q 0) (Q 1) (Q 2) (Q 3))
        m (fun m ih i j k l hm hij hik hil hjk hjl hkl Q => ?_)
      obtain ⟨hpar_kj, _, hpar_ji, hpar_lk, htr⟩ := hFin4Bool i j k l hij hik hil hjk hjl hkl
      by_cases hji : j < i
      · have hlt : inv4 j i k l < inv4 i j k l := by
          have h0 : ¬ (i < j) := lt_asymm hji
          simp only [inv4, h0, hji, ↓reduceIte]; omega
        rw [hSw01 (Q j) (Q i) (Q k) (Q l),
            ih (inv4 j i k l) (hm ▸ hlt) j i k l rfl hij.symm hjk hjl hik hil hkl Q]
        change _ = (if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j then (1 : ℝ) else -1) * _
        rw [hpar_ji]
        cases zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) j k i <;> simp
      · by_cases hkj : k < j
        · have hlt : inv4 i k j l < inv4 i j k l := by
            have h0 : ¬ (j < k) := lt_asymm hkj
            simp only [inv4, h0, hkj, ↓reduceIte]; omega
          rw [hSw12 (Q i) (Q k) (Q j) (Q l),
              ih (inv4 i k j l) (hm ▸ hlt) i k j l rfl hik hij hil hjk.symm hkl hjl Q]
          have hpar_jk : zhTetHasOrientedFace t4 i k j = !zhTetHasOrientedFace t4 i j k := by
            dsimp [t4]; rw [hpar_kj, Bool.not_not]
          rw [hpar_jk]
          cases zhTetHasOrientedFace t4 i j k <;> simp
        · by_cases hlk : l < k
          · have hlt : inv4 i j l k < inv4 i j k l := by
              have h0 : ¬ (k < l) := lt_asymm hlk
              simp only [inv4, h0, hlk, ↓reduceIte]; omega
            rw [hSw23 (Q i) (Q j) (Q l) (Q k),
                ih (inv4 i j l k) (hm ▸ hlt) i j l k rfl hij hil hik hjl hjk hkl.symm Q]
            change _ = (if zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j then (1 : ℝ) else -1) * _
            rw [hpar_lk]
            cases zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i l j <;> simp
          · have hij_v : i.val < j.val := Nat.lt_of_le_of_ne (Fin.not_lt.mp hji) (Fin.val_ne_of_ne hij)
            have hjk_v : j.val < k.val := Nat.lt_of_le_of_ne (Fin.not_lt.mp hkj) (Fin.val_ne_of_ne hjk)
            have hkl_v : k.val < l.val := Nat.lt_of_le_of_ne (Fin.not_lt.mp hlk) (Fin.val_ne_of_ne hkl)
            have hl_lt := l.isLt
            have hi0 : i = 0 := Fin.ext (by omega)
            have hj1 : j = 1 := Fin.ext (by omega)
            have hk2 : k = 2 := Fin.ext (by omega)
            have hl3 : l = 3 := Fin.ext (by omega)
            subst hi0; subst hj1; subst hk2; subst hl3
            simp [t4, htr]
    refine ⟨hCycFace, ?_, ?_⟩
    · intro a ha b hb c hc w hw hab hac haw hbc hbw hcw
      obtain ⟨i, rfl⟩ := hvt_mem a ha
      obtain ⟨j, rfl⟩ := hvt_mem b hb
      obtain ⟨k, rfl⟩ := hvt_mem c hc
      obtain ⟨l, rfl⟩ := hvt_mem w hw
      have hij : i ≠ j := fun h => hab (congrArg vt h)
      have hik : i ≠ k := fun h => hac (congrArg vt h)
      have hil : i ≠ l := fun h => haw (congrArg vt h)
      have hjk : j ≠ k := fun h => hbc (congrArg vt h)
      have hjl : j ≠ l := fun h => hbw (congrArg vt h)
      have hkl : k ≠ l := fun h => hcw (congrArg vt h)
      rw [hFace4, hFace4]
      have hDich : zhTetHasOrientedFace t4 i j k = !zhTetHasOrientedFace t4 i k j :=
        (hFin4Bool i j k l hij hik hil hjk hjl hkl).1
      have hDet := fun P : Fin n → R3 =>
        hSignDet (inv4 i j k l) i j k l rfl hij hik hil hjk hjl hkl (fun r => P (vt r))
      cases hpar : zhTetHasOrientedFace t4 i k j with
      | true =>
        left
        refine ⟨rfl, by rw [hDich, hpar]; rfl, fun P => ?_⟩
        simpa [hpar, F3, vt] using hDet P
      | false =>
        right
        refine ⟨rfl, by rw [hDich, hpar]; rfl, fun P => ?_⟩
        simpa [hpar, F3, vt] using hDet P
    · intro u hu v hv x hx y hy huv hux huy hvx hvy hxy
      obtain ⟨i, rfl⟩ := hvt_mem u hu
      obtain ⟨j, rfl⟩ := hvt_mem v hv
      obtain ⟨k, rfl⟩ := hvt_mem x hx
      obtain ⟨l, rfl⟩ := hvt_mem y hy
      rw [hFace4, hFace4]
      exact (hFin4Bool i j k l
        (fun h => huv (congrArg vt h))
        (fun h => hux (congrArg vt h))
        (fun h => huy (congrArg vt h))
        (fun h => hvx (congrArg vt h))
        (fun h => hvy (congrArg vt h))
        (fun h => hxy (congrArg vt h))).2.1

  have zh_square_tri2_shared_edge_opposite_sides :
      ∀ (n : ℕ) (DVerts : Finset (Fin n)) (qPos : Fin n → ℝ × ℝ)
        (dTris : List (Fin n × Fin n × Fin n)),
        IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) →
        Set.InjOn qPos DVerts →
        (∀ u : Fin n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) →
        (∀ τ ∈ dTris,
          τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
          (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts) ∧
        (∀ τ ∈ dTris, ∀ a ∈ dTriFinset τ, ∀ b ∈ dTriFinset τ, ∀ c ∈ dTriFinset τ,
          a ≠ b → a ≠ c → b ≠ c →
          ((0 < det2D (qPos b - qPos a) (qPos c - qPos a) ↔
            ((a, b, c) = τ ∨ (a, b, c) = (τ.2.1, τ.2.2, τ.1) ∨ (a, b, c) = (τ.2.2, τ.1, τ.2.1))) ∧
           (det2D (qPos b - qPos a) (qPos c - qPos a) < 0 ↔
            ((a, b, c) = (τ.1, τ.2.2, τ.2.1) ∨ (a, b, c) = (τ.2.2, τ.2.1, τ.1) ∨
              (a, b, c) = (τ.2.1, τ.1, τ.2.2))))) ∧
        (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts, ∀ c₁ : Fin n, ∀ c₂ : Fin n,
          u ≠ v → c₁ ≠ c₂ →
          dTriFinset τ₁ = {u, v, c₁} →
          dTriFinset τ₂ = {u, v, c₂} →
          det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
            det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 ∧
          ¬ (segment ℝ (qPos u) (qPos v) ⊆
              {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) ∧
          (∀ τ₃ ∈ dTris, ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ₃ →
            dTriFinset τ₃ = dTriFinset τ₁ ∨ dTriFinset τ₃ = dTriFinset τ₂)) := by
    intro n DVerts qPos dTris hSq hInjQ hDVerts
    have hBasic : ∀ τ ∈ dTris,
        τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
        (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts := by
      intro τ hτ
      have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
        hSq.1 (qPos τ.1, qPos τ.2.1, qPos τ.2.2) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      have h12 : τ.1 ≠ τ.2.1 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have h13 : τ.1 ≠ τ.2.2 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have h23 : τ.2.1 ≠ τ.2.2 := fun h => by rw [h] at hdet; unfold det2D at hdet; linarith
      have hc3 : (dTriFinset τ).card = 3 := by
        unfold dTriFinset
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact ⟨h12, h13, h23, hc3, fun x hx => (hDVerts x).mpr ⟨τ, hτ, hx⟩⟩
    have hDetSign : ∀ τ ∈ dTris, ∀ a ∈ dTriFinset τ, ∀ b ∈ dTriFinset τ, ∀ c ∈ dTriFinset τ,
        a ≠ b → a ≠ c → b ≠ c →
        ((0 < det2D (qPos b - qPos a) (qPos c - qPos a) ↔
          ((a, b, c) = τ ∨ (a, b, c) = (τ.2.1, τ.2.2, τ.1) ∨ (a, b, c) = (τ.2.2, τ.1, τ.2.1))) ∧
         (det2D (qPos b - qPos a) (qPos c - qPos a) < 0 ↔
          ((a, b, c) = (τ.1, τ.2.2, τ.2.1) ∨ (a, b, c) = (τ.2.2, τ.2.1, τ.1) ∨
            (a, b, c) = (τ.2.1, τ.1, τ.2.2)))) := by
      intro τ hτ a ha b hb c hc hab hac hbc
      rcases τ with ⟨x, y, z⟩
      obtain ⟨hxy, hxz, hyz, _, _⟩ := hBasic (x, y, z) hτ
      have hdet : 0 < det2D (qPos y - qPos x) (qPos z - qPos x) :=
        hSq.1 (qPos x, qPos y, qPos z) (List.mem_map.mpr ⟨(x, y, z), hτ, rfl⟩)
      have hE2 : det2D (qPos z - qPos y) (qPos x - qPos y) = det2D (qPos y - qPos x) (qPos z - qPos x) := by
        unfold det2D; simp; ring
      have hE3 : det2D (qPos x - qPos z) (qPos y - qPos z) = det2D (qPos y - qPos x) (qPos z - qPos x) := by
        unfold det2D; simp; ring
      have hO1 : det2D (qPos z - qPos x) (qPos y - qPos x) = - det2D (qPos y - qPos x) (qPos z - qPos x) := by
        unfold det2D; simp; ring
      have hO2 : det2D (qPos y - qPos z) (qPos x - qPos z) = - det2D (qPos y - qPos x) (qPos z - qPos x) := by
        unfold det2D; simp; ring
      have hO3 : det2D (qPos x - qPos y) (qPos z - qPos y) = - det2D (qPos y - qPos x) (qPos z - qPos x) := by
        unfold det2D; simp; ring
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals first
        | contradiction
        | (simp only [Prod.mk.injEq, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz,
             and_self, and_false, false_and, or_false, or_true,
             iff_true, iff_false, not_lt]
           try rw [hE2]
           try rw [hE3]
           try rw [hO1]
           try rw [hO2]
           try rw [hO3]
           exact ⟨by linarith, by linarith⟩)
    have hDetNe : ∀ τ ∈ dTris, ∀ a ∈ dTriFinset τ, ∀ b ∈ dTriFinset τ, ∀ c ∈ dTriFinset τ,
        a ≠ b → a ≠ c → b ≠ c → det2D (qPos b - qPos a) (qPos c - qPos a) ≠ 0 := by
      intro τ hτ a ha b hb c hc hab hac hbc
      have hds := hDetSign τ hτ a ha b hb c hc hab hac hbc
      have h6 : ((a, b, c) = τ ∨ (a, b, c) = (τ.2.1, τ.2.2, τ.1) ∨ (a, b, c) = (τ.2.2, τ.1, τ.2.1)) ∨
          ((a, b, c) = (τ.1, τ.2.2, τ.2.1) ∨ (a, b, c) = (τ.2.2, τ.2.1, τ.1) ∨
            (a, b, c) = (τ.2.1, τ.1, τ.2.2)) := by
        rcases τ with ⟨x, y, z⟩
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | contradiction | simp
      rcases h6 with hev | hod
      · exact ne_of_gt (hds.1.mpr hev)
      · exact ne_of_lt (hds.2.mpr hod)
    have hConv3 : ∀ (A B C p : ℝ × ℝ) (α β γ : ℝ),
        0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • A + β • B + γ • C = p →
        p ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
      intro A B C p α β γ hα hβ hγ hsum hp
      rw [← hp]
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) := convex_convexHull ℝ _
      have hβγ : 0 < β + γ := by linarith
      have hne : β + γ ≠ 0 := ne_of_gt hβγ
      let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
      have hq : q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        hConv hB hC (div_nonneg (le_of_lt hβ) (le_of_lt hβγ))
          (div_nonneg (le_of_lt hγ) (le_of_lt hβγ)) (by field_simp [hne])
      have hcomb : α • A + (β + γ) • q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        hConv hA hq (le_of_lt hα) (le_of_lt hβγ) (by linarith)
      have hexp : α • A + (β + γ) • q = α • A + β • B + γ • C := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, add_assoc]
      rwa [hexp] at hcomb
    have hOppSign : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts,
        ∀ c₁ : Fin n, ∀ c₂ : Fin n,
        u ≠ v → c₁ ≠ c₂ →
        dTriFinset τ₁ = {u, v, c₁} →
        dTriFinset τ₂ = {u, v, c₂} →
        det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
          det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 := by
      intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hset1 hset2
      have hcard1 : ({u, v, c₁} : Finset (Fin n)).card = 3 := by
        rw [← hset1]; exact (hBasic τ₁ hτ₁).2.2.2.1
      have hcard2 : ({u, v, c₂} : Finset (Fin n)).card = 3 := by
        rw [← hset2]; exact (hBasic τ₂ hτ₂).2.2.2.1
      have hc1_uv : u ≠ c₁ ∧ v ≠ c₁ := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h
          have hle := Finset.card_insert_le u ({v} : Finset (Fin n))
          rw [Finset.card_singleton] at hle
          have heq : ({u, v, u} : Finset (Fin n)) = {u, v} := by ext x; simp; tauto
          rw [heq] at hcard1; omega
        · subst h
          have hle := Finset.card_insert_le u ({v} : Finset (Fin n))
          rw [Finset.card_singleton] at hle
          have heq : ({u, v, v} : Finset (Fin n)) = {u, v} := by simp
          rw [heq] at hcard1; omega
      have hc2_uv : u ≠ c₂ ∧ v ≠ c₂ := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h
          have hle := Finset.card_insert_le u ({v} : Finset (Fin n))
          rw [Finset.card_singleton] at hle
          have heq : ({u, v, u} : Finset (Fin n)) = {u, v} := by ext x; simp; tauto
          rw [heq] at hcard2; omega
        · subst h
          have hle := Finset.card_insert_le u ({v} : Finset (Fin n))
          rw [Finset.card_singleton] at hle
          have heq : ({u, v, v} : Finset (Fin n)) = {u, v} := by simp
          rw [heq] at hcard2; omega
      let D₁ : ℝ := det2D (qPos v - qPos u) (qPos c₁ - qPos u)
      let D₂ : ℝ := det2D (qPos v - qPos u) (qPos c₂ - qPos u)
      have hD1_ne : D₁ ≠ 0 :=
        hDetNe τ₁ hτ₁ u (by rw [hset1]; simp) v (by rw [hset1]; simp) c₁ (by rw [hset1]; simp)
          huv hc1_uv.1 hc1_uv.2
      have hD2_ne : D₂ ≠ 0 :=
        hDetNe τ₂ hτ₂ u (by rw [hset2]; simp) v (by rw [hset2]; simp) c₂ (by rw [hset2]; simp)
          huv hc2_uv.1 hc2_uv.2
      have hSubInt : ∀ (τ : Fin n × Fin n × Fin n) (c : Fin n),
          dTriFinset τ = {u, v, c} →
          let D := det2D (qPos v - qPos u) (qPos c - qPos u)
          D ≠ 0 →
          {p : ℝ × ℝ |
            0 < 1 - det2D (p - qPos u) (qPos c - qPos u) / D -
                  det2D (qPos v - qPos u) (p - qPos u) / D ∧
            0 < det2D (p - qPos u) (qPos c - qPos u) / D ∧
            0 < det2D (qPos v - qPos u) (p - qPos u) / D} ⊆
            interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) := by
        intro τ c hset D hD
        let β : ℝ × ℝ → ℝ := fun p => det2D (p - qPos u) (qPos c - qPos u) / D
        let γ : ℝ × ℝ → ℝ := fun p => det2D (qPos v - qPos u) (p - qPos u) / D
        let α : ℝ × ℝ → ℝ := fun p => 1 - β p - γ p
        have hContβ : Continuous β := by
          dsimp [β, det2D]
          fun_prop
        have hContγ : Continuous γ := by
          dsimp [γ, det2D]
          fun_prop
        have hContα : Continuous α := (continuous_const.sub hContβ).sub hContγ
        have hOpen : IsOpen {p : ℝ × ℝ | 0 < α p ∧ 0 < β p ∧ 0 < γ p} :=
          (isOpen_lt continuous_const hContα).inter
            ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
        have hVertSet : ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) =
            {qPos u, qPos v, qPos c} := by
          ext q
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have hmem_iff : ∀ z : Fin n, (z = τ.1 ∨ z = τ.2.1 ∨ z = τ.2.2) ↔ (z = u ∨ z = v ∨ z = c) := by
            intro z
            simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using
              Eq.to_iff (congrArg (fun s : Finset (Fin n) => z ∈ s) hset)
          constructor
          · rintro (rfl | rfl | rfl)
            · rcases (hmem_iff τ.1).mp (Or.inl rfl) with h | h | h <;> simp [h]
            · rcases (hmem_iff τ.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
            · rcases (hmem_iff τ.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
          · rintro (rfl | rfl | rfl)
            · rcases (hmem_iff u).mpr (Or.inl rfl) with h | h | h <;> simp [h]
            · rcases (hmem_iff v).mpr (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
            · rcases (hmem_iff c).mpr (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
        refine interior_maximal (fun p ⟨hα, hβ, hγ⟩ => ?_) hOpen
        unfold triHull2D
        rw [hVertSet]
        refine hConv3 (qPos u) (qPos v) (qPos c) p (α p) (β p) (γ p) hα hβ hγ (by dsimp [α]; ring) ?_
        ext
        · change α p * (qPos u).1 + β p * (qPos v).1 + γ p * (qPos c).1 = p.1
          apply mul_right_cancel₀ hD
          have hlin : (α p * (qPos u).1 + β p * (qPos v).1 + γ p * (qPos c).1) * D =
              D * (qPos u).1 + (β p * D) * ((qPos v).1 - (qPos u).1) +
                (γ p * D) * ((qPos c).1 - (qPos u).1) := by
            dsimp [α]; ring
          rw [hlin]
          dsimp [β, γ]
          rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
          dsimp [D, det2D]; ring
        · change α p * (qPos u).2 + β p * (qPos v).2 + γ p * (qPos c).2 = p.2
          apply mul_right_cancel₀ hD
          have hlin : (α p * (qPos u).2 + β p * (qPos v).2 + γ p * (qPos c).2) * D =
              D * (qPos u).2 + (β p * D) * ((qPos v).2 - (qPos u).2) +
                (γ p * D) * ((qPos c).2 - (qPos u).2) := by
            dsimp [α]; ring
          rw [hlin]
          dsimp [β, γ]
          rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
          dsimp [D, det2D]; ring
      by_contra hNotNeg
      have hGe0 : 0 ≤ D₁ * D₂ := not_lt.mp hNotNeg
      have hPosProd : 0 < D₁ * D₂ := lt_of_le_of_ne hGe0 (mul_ne_zero hD1_ne hD2_ne).symm
      let σ : ℝ := if 0 < D₁ then 1 else -1
      have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hσD1 : 0 < σ * D₁ := by
        dsimp [σ]
        split_ifs with hpos
        · linarith
        · have hlt : D₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD1_ne
          linarith
      have hσD2 : 0 < σ * D₂ := by
        dsimp [σ] at hσD1 ⊢
        split_ifs at hσD1 ⊢ with hpos
        · nlinarith
        · nlinarith
      let V : ℝ × ℝ := qPos v - qPos u
      have hq_ne : qPos u ≠ qPos v := fun heq => huv (hInjQ hu hv heq)
      have hV_sq : 0 < V.1 ^ 2 + V.2 ^ 2 := by
        by_contra hle
        have h0 : V.1 = 0 ∧ V.2 = 0 := ⟨by nlinarith [sq_nonneg V.1, sq_nonneg V.2],
          by nlinarith [sq_nonneg V.1, sq_nonneg V.2]⟩
        apply hq_ne
        ext
        · dsimp [V] at h0; linarith
        · dsimp [V] at h0; linarith
      let nL : ℝ × ℝ := (-V.2, V.1)
      let C₁ : ℝ × ℝ := qPos c₁ - qPos u
      let C₂ : ℝ × ℝ := qPos c₂ - qPos u
      let b₁ : ℝ := |σ * det2D nL C₁ / D₁|
      let b₂ : ℝ := |σ * det2D nL C₂ / D₂|
      let g₁ : ℝ := (V.1 ^ 2 + V.2 ^ 2) * (σ * D₁) / (D₁ ^ 2)
      let g₂ : ℝ := (V.1 ^ 2 + V.2 ^ 2) * (σ * D₂) / (D₂ ^ 2)
      have hg1_pos : 0 < g₁ := div_pos (mul_pos hV_sq hσD1) (sq_pos_of_ne_zero hD1_ne)
      have hg2_pos : 0 < g₂ := div_pos (mul_pos hV_sq hσD2) (sq_pos_of_ne_zero hD2_ne)
      have hb1_nn : 0 ≤ b₁ := abs_nonneg _
      have hb2_nn : 0 ≤ b₂ := abs_nonneg _
      let M : ℝ := 1 + b₁ + b₂ + g₁ + g₂
      have hM_pos : 0 < M := by dsimp [M]; linarith
      let δ : ℝ := 1 / (8 * M)
      have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
      let p_star : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v + (δ * σ) • nL
      have hb1_bd : |δ * (σ * det2D nL C₁ / D₁)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        change δ * b₁ ≤ 1 / 8
        have hle : b₁ ≤ M := by dsimp [M]; linarith
        calc (1 / (8 * M)) * b₁ ≤ (1 / (8 * M)) * M :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
          _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
      have hb2_bd : |δ * (σ * det2D nL C₂ / D₂)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        change δ * b₂ ≤ 1 / 8
        have hle : b₂ ≤ M := by dsimp [M]; linarith
        calc (1 / (8 * M)) * b₂ ≤ (1 / (8 * M)) * M :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
          _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
      have hg1_bd : δ * g₁ ≤ 1 / 8 := by
        have hle : g₁ ≤ M := by dsimp [M]; linarith
        calc (1 / (8 * M)) * g₁ ≤ (1 / (8 * M)) * M :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
          _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
      have hg2_bd : δ * g₂ ≤ 1 / 8 := by
        have hle : g₂ ≤ M := by dsimp [M]; linarith
        calc (1 / (8 * M)) * g₂ ≤ (1 / (8 * M)) * M :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
          _ = 1 / 8 := by field_simp [ne_of_gt hM_pos]
      have hBeta1 : det2D (p_star - qPos u) C₁ / D₁ = 1 / 2 + δ * (σ * det2D nL C₁ / D₁) := by
        have hnum : det2D (p_star - qPos u) C₁ = (1 / 2) * D₁ + δ * σ * det2D nL C₁ := by
          dsimp [p_star, D₁, V, nL, C₁, det2D]; ring
        rw [hnum]; field_simp [hD1_ne]
      have hBeta2 : det2D (p_star - qPos u) C₂ / D₂ = 1 / 2 + δ * (σ * det2D nL C₂ / D₂) := by
        have hnum : det2D (p_star - qPos u) C₂ = (1 / 2) * D₂ + δ * σ * det2D nL C₂ := by
          dsimp [p_star, D₂, V, nL, C₂, det2D]; ring
        rw [hnum]; field_simp [hD2_ne]
      have hGamma1 : det2D V (p_star - qPos u) / D₁ = δ * g₁ := by
        have hnum : det2D V (p_star - qPos u) = δ * σ * (V.1 ^ 2 + V.2 ^ 2) := by
          dsimp [p_star, V, nL, det2D]; ring
        rw [hnum]
        dsimp [g₁]
        field_simp [hD1_ne]
      have hGamma2 : det2D V (p_star - qPos u) / D₂ = δ * g₂ := by
        have hnum : det2D V (p_star - qPos u) = δ * σ * (V.1 ^ 2 + V.2 ^ 2) := by
          dsimp [p_star, V, nL, det2D]; ring
        rw [hnum]
        dsimp [g₂]
        field_simp [hD2_ne]
      have hp_int1 : p_star ∈ interior (triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2)) := by
        apply hSubInt τ₁ c₁ hset1 hD1_ne
        change 0 < 1 - det2D (p_star - qPos u) C₁ / D₁ - det2D V (p_star - qPos u) / D₁ ∧
          0 < det2D (p_star - qPos u) C₁ / D₁ ∧ 0 < det2D V (p_star - qPos u) / D₁
        rw [hBeta1, hGamma1]
        rcases abs_le.mp hb1_bd with ⟨hlo, hhi⟩
        have hpos_dg1 : 0 < δ * g₁ := mul_pos hδ_pos hg1_pos
        exact ⟨by linarith, by linarith, hpos_dg1⟩
      have hp_int2 : p_star ∈ interior (triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2)) := by
        apply hSubInt τ₂ c₂ hset2 hD2_ne
        change 0 < 1 - det2D (p_star - qPos u) C₂ / D₂ - det2D V (p_star - qPos u) / D₂ ∧
          0 < det2D (p_star - qPos u) C₂ / D₂ ∧ 0 < det2D V (p_star - qPos u) / D₂
        rw [hBeta2, hGamma2]
        rcases abs_le.mp hb2_bd with ⟨hlo, hhi⟩
        have hpos_dg2 : 0 < δ * g₂ := mul_pos hδ_pos hg2_pos
        exact ⟨by linarith, by linarith, hpos_dg2⟩
      obtain ⟨i₁, hi₁, hget1⟩ := List.mem_iff_getElem.mp hτ₁
      obtain ⟨i₂, hi₂, hget2⟩ := List.mem_iff_getElem.mp hτ₂
      have hτ_ne : τ₁ ≠ τ₂ := by
        intro heq
        have hset_eq : ({u, v, c₁} : Finset (Fin n)) = {u, v, c₂} := by
          rw [← hset1, ← hset2, heq]
        have hc1_in : c₁ ∈ ({u, v, c₂} : Finset (Fin n)) := by rw [← hset_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc1_in
        rcases hc1_in with rfl | rfl | rfl
        · exact hc1_uv.1 rfl
        · exact hc1_uv.2 rfl
        · exact hc12 rfl
      have hi_ne : i₁ ≠ i₂ := by
        intro h; subst h; exact hτ_ne (hget1.symm.trans hget2)
      let tris := dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))
      have hlen : tris.length = dTris.length := List.length_map _
      let idx₁ : Fin tris.length := ⟨i₁, hlen ▸ hi₁⟩
      let idx₂ : Fin tris.length := ⟨i₂, hlen ▸ hi₂⟩
      have hidx_ne : idx₁ ≠ idx₂ := fun h => hi_ne (congrArg Fin.val h)
      have hDisj := hSq.2.1 idx₁ idx₂ hidx_ne
      have hT1 : tris[idx₁] = (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) := by
        simp [tris, idx₁, hget1]
      have hT2 : tris[idx₂] = (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2) := by
        simp [tris, idx₂, hget2]
      rw [hT1, hT2] at hDisj
      exact Set.disjoint_left.mp hDisj hp_int1 hp_int2
    refine ⟨hBasic, hDetSign, ?_⟩
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hset1 hset2
    have hProd := hOppSign τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hset1 hset2
    have hInSq : ∀ w ∈ DVerts, qPos w ∈ closedSquare2 1 := by
      intro w hw
      obtain ⟨τ, hτ, hw_τ⟩ := (hDVerts w).mp hw
      let T := (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
      have hT : T ∈ dTris.map (fun s => (qPos s.1, qPos s.2.1, qPos s.2.2)) :=
        List.mem_map.mpr ⟨τ, hτ, rfl⟩
      have hw_hull : qPos w ∈ triHull2D T := by
        apply subset_convexHull ℝ
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hw_τ
        rcases hw_τ with rfl | rfl | rfl <;> simp [T]
      rw [hSq.2.2]
      exact ⟨T, hT, hw_hull⟩
    have hc1_D : c₁ ∈ DVerts := (hBasic τ₁ hτ₁).2.2.2.2 (by rw [hset1]; simp)
    have hc2_D : c₂ ∈ DVerts := (hBasic τ₂ hτ₂).2.2.2.2 (by rw [hset2]; simp)
    refine ⟨hProd, ?_, ?_⟩
    · intro hSegSub
      let pm : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      have hpm_seg : pm ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hpm_max : max (|pm.1|) (|pm.2|) = 1 := (hSegSub hpm_seg).2
      rcases abs_le.mp (hInSq u hu).1 with ⟨hu1_lo, hu1_hi⟩
      rcases abs_le.mp (hInSq u hu).2 with ⟨hu2_lo, hu2_hi⟩
      rcases abs_le.mp (hInSq v hv).1 with ⟨hv1_lo, hv1_hi⟩
      rcases abs_le.mp (hInSq v hv).2 with ⟨hv2_lo, hv2_hi⟩
      rcases abs_le.mp (hInSq c₁ hc1_D).1 with ⟨hc1_1_lo, hc1_1_hi⟩
      rcases abs_le.mp (hInSq c₁ hc1_D).2 with ⟨hc1_2_lo, hc1_2_hi⟩
      rcases abs_le.mp (hInSq c₂ hc2_D).1 with ⟨hc2_1_lo, hc2_1_hi⟩
      rcases abs_le.mp (hInSq c₂ hc2_D).2 with ⟨hc2_2_lo, hc2_2_hi⟩
      have hpm1 : pm.1 = ((qPos u).1 + (qPos v).1) / 2 := by dsimp [pm]; ring
      have hpm2 : pm.2 = ((qPos u).2 + (qPos v).2) / 2 := by dsimp [pm]; ring
      have hCases : |pm.1| = 1 ∨ |pm.2| = 1 := by
        rcases max_choice (|pm.1|) (|pm.2|) with h | h <;> rw [h] at hpm_max
        · exact Or.inl hpm_max
        · exact Or.inr hpm_max
      rcases hCases with habs1 | habs2
      · rw [hpm1] at habs1
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hpos1 | hneg1
        · have hu_eq : (qPos u).1 = 1 := by linarith
          have hv_eq : (qPos v).1 = 1 := by linarith
          have hFac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).2 - (qPos u).2) ^ 2 * ((1 - (qPos c₁).1) * (1 - (qPos c₂).1)) := by
            unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub, hu_eq, hv_eq]; ring
          have hGe : 0 ≤ det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by
            rw [hFac]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
        · have hu_eq : (qPos u).1 = -1 := by linarith
          have hv_eq : (qPos v).1 = -1 := by linarith
          have hFac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).2 - (qPos u).2) ^ 2 * (((qPos c₁).1 + 1) * ((qPos c₂).1 + 1)) := by
            unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub, hu_eq, hv_eq]; ring
          have hGe : 0 ≤ det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by
            rw [hFac]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
      · rw [hpm2] at habs2
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs2 with hpos2 | hneg2
        · have hu_eq : (qPos u).2 = 1 := by linarith
          have hv_eq : (qPos v).2 = 1 := by linarith
          have hFac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).1 - (qPos u).1) ^ 2 * ((1 - (qPos c₁).2) * (1 - (qPos c₂).2)) := by
            unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub, hu_eq, hv_eq]; ring
          have hGe : 0 ≤ det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by
            rw [hFac]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
        · have hu_eq : (qPos u).2 = -1 := by linarith
          have hv_eq : (qPos v).2 = -1 := by linarith
          have hFac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).1 - (qPos u).1) ^ 2 * (((qPos c₁).2 + 1) * ((qPos c₂).2 + 1)) := by
            unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub, hu_eq, hv_eq]; ring
          have hGe : 0 ≤ det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by
            rw [hFac]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
    · intro τ₃ hτ₃ hsub3
      have hc3_diff : (dTriFinset τ₃ \ {u, v}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub3
        rw [(hBasic τ₃ hτ₃).2.2.2.1, Finset.card_pair huv] at hadd
        omega
      obtain ⟨c₃, hc3_eq⟩ := Finset.card_eq_one.mp hc3_diff
      have hset3 : dTriFinset τ₃ = {u, v, c₃} := by
        have hu_un := Finset.sdiff_union_of_subset hsub3
        rw [hc3_eq] at hu_un
        rw [← hu_un]
        ext x; simp; tauto
      by_cases h31 : c₃ = c₁
      · left; rw [hset3, hset1, h31]
      · by_cases h32 : c₃ = c₂
        · right; rw [hset3, hset2, h32]
        · exfalso
          have hP13 := hOppSign τ₁ hτ₁ τ₃ hτ₃ u hu v hv c₁ c₃ huv (Ne.symm h31) hset1 hset3
          have hP23 := hOppSign τ₂ hτ₂ τ₃ hτ₃ u hu v hv c₂ c₃ huv (Ne.symm h32) hset2 hset3
          have hNegProd : (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u)) *
            (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) *
            (det2D (qPos v - qPos u) (qPos c₂ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hProd hP13) hP23
          have hSqId : (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u)) *
            (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) *
            (det2D (qPos v - qPos u) (qPos c₂ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) =
            (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) ^ 2 := by ring
          rw [hSqId] at hNegProd
          linarith [sq_nonneg (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
            det2D (qPos v - qPos u) (qPos c₂ - qPos u) *
            det2D (qPos v - qPos u) (qPos c₃ - qPos u))]

  have zh_two_regular_conn_graph_directed_arc :
      ∀ (n : ℕ) (verts : Finset (Fin n)) (edges : List (Finset (Fin n))),
        edges.Nodup →
        (∀ s ∈ edges, s.card = 2 ∧ s ⊆ verts) →
        IsSimpleGraphConn verts edges →
        (∀ z ∈ verts, (edges.filter (fun s => decide (z ∈ s))).length = 2) →
        ∀ c₁ ∈ verts, ∀ w₁ ∈ verts, ∀ c₂ ∈ verts,
          ({c₁, w₁} : Finset (Fin n)) ∈ edges → c₁ ≠ c₂ → w₁ ≠ c₂ →
          ∃ (m : ℕ) (arc : List (Fin n)) (hlen : arc.length = m + 3),
            arc.Nodup ∧
            arc[0]'(by omega) = c₁ ∧ arc[1]'(by omega) = w₁ ∧ arc[m + 2]'(by omega) = c₂ ∧
            (∀ (r : ℕ) (hr : r + 1 < arc.length),
              ({arc[r]'(by omega), arc[r + 1]'hr} : Finset (Fin n)) ∈ edges) := by
    intro n verts edges hNodup hCardSub hConn hDeg2 c₁ hc₁ w₁ _ c₂ hc₂ hEdge0 hc12 hw12
    have hPairNe : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) ∈ edges →
        x ≠ y ∧ x ∈ verts ∧ y ∈ verts := by
      intro x y he
      obtain ⟨hc, hsub⟩ := hCardSub _ he
      refine ⟨fun h => ?_, hsub (by simp), hsub (by simp)⟩
      subst h
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self x), Finset.card_singleton] at hc
      omega
    have hTwoInc : ∀ y ∈ verts, ∀ s₀ ∈ edges, y ∈ s₀ →
        ∃ s₁ ∈ edges, y ∈ s₁ ∧ s₁ ≠ s₀ ∧
          ∀ s ∈ edges, y ∈ s → s = s₀ ∨ s = s₁ := by
      intro y hy s₀ hs₀ hys₀
      let L := edges.filter (fun s => decide (y ∈ s))
      have hLen : L.length = 2 := hDeg2 y hy
      have hND : L.Nodup := hNodup.filter _
      obtain ⟨e₁, e₂, hEqL⟩ := List.length_eq_two.mp hLen
      rw [hEqL] at hND
      have he12 : e₁ ≠ e₂ := by
        intro h; subst h; simp at hND
      have hMemL : ∀ s, s ∈ L ↔ (s ∈ edges ∧ y ∈ s) := by
        intro s; simp [L]
      have hs0L : s₀ ∈ [e₁, e₂] := hEqL ▸ (hMemL s₀).mpr ⟨hs₀, hys₀⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0L
      rcases hs0L with rfl | rfl
      · have he2 : e₂ ∈ edges ∧ y ∈ e₂ := (hMemL e₂).mp (by rw [hEqL]; simp)
        refine ⟨e₂, he2.1, he2.2, he12.symm, fun s hs hys => ?_⟩
        have hsL : s ∈ [s₀, e₂] := hEqL ▸ (hMemL s).mpr ⟨hs, hys⟩
        simpa using hsL
      · have he1 : e₁ ∈ edges ∧ y ∈ e₁ := (hMemL e₁).mp (by rw [hEqL]; simp)
        refine ⟨e₁, he1.1, he1.2, he12, fun s hs hys => ?_⟩
        have hsL : s ∈ [e₁, s₀] := hEqL ▸ (hMemL s).mpr ⟨hs, hys⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsL
        exact hsL.symm
    have hOtherVert : ∀ s ∈ edges, ∀ y ∈ s, ∃ z : Fin n, z ≠ y ∧ s = {y, z} := by
      intro s hs y hys
      have hc2 : s.card = 2 := (hCardSub s hs).1
      have hsub : ({y} : Finset (Fin n)) ⊆ s := Finset.singleton_subset_iff.mpr hys
      have hc1 : (s \ {y}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub
        rw [hc2, Finset.card_singleton] at hadd
        omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
      have hzm : z ∈ s \ {y} := by rw [hz]; simp
      have hzy : z ≠ y := by simpa using (Finset.mem_sdiff.mp hzm).2
      have hun := Finset.sdiff_union_of_subset hsub
      rw [hz] at hun
      refine ⟨z, hzy, ?_⟩
      rw [← hun]
      ext u; simp; tauto
    have hNext : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) ∈ edges →
        ∃ z : Fin n, ({y, z} : Finset (Fin n)) ∈ edges ∧ z ≠ x ∧
          ∀ s ∈ edges, y ∈ s → s = {x, y} ∨ s = {y, z} := by
      intro x y hxy_e
      obtain ⟨_, _, hy⟩ := hPairNe x y hxy_e
      obtain ⟨s₁, hs₁, hys₁, hs₁_ne, hAll⟩ := hTwoInc y hy {x, y} hxy_e (by simp)
      obtain ⟨z, _, rfl⟩ := hOtherVert s₁ hs₁ y hys₁
      have hzx : z ≠ x := fun h => hs₁_ne (by subst h; ext u; simp; tauto)
      exact ⟨z, hs₁, hzx, hAll⟩
    classical
    let step : Fin n × Fin n → Fin n × Fin n := fun p =>
      if h : ({p.1, p.2} : Finset (Fin n)) ∈ edges then
        (p.2, Classical.choose (hNext p.1 p.2 h))
      else p
    let P : ℕ → Fin n × Fin n := fun k => (step^[k]) (c₁, w₁)
    have hP_succ : ∀ k : ℕ, P (k + 1) = step (P k) :=
      fun k => Function.iterate_succ_apply' step k (c₁, w₁)
    have hPEdge : ∀ k : ℕ, ({(P k).1, (P k).2} : Finset (Fin n)) ∈ edges := by
      intro k
      induction k with
      | zero => exact hEdge0
      | succ k ih =>
        rw [hP_succ k]
        simp only [step, ih, ↓reduceDIte]
        exact (Classical.choose_spec (hNext (P k).1 (P k).2 ih)).1
    let a : ℕ → Fin n := fun k => (P k).1
    have ha0 : a 0 = c₁ := rfl
    have ha_snd : ∀ k : ℕ, (P k).2 = a (k + 1) := by
      intro k
      change (P k).2 = (P (k + 1)).1
      rw [hP_succ k]
      simp only [step, hPEdge k, ↓reduceDIte]
    have ha1 : a 1 = w₁ := (ha_snd 0).symm
    have ha_edge : ∀ k : ℕ, ({a k, a (k + 1)} : Finset (Fin n)) ∈ edges := by
      intro k
      rw [← ha_snd k]
      exact hPEdge k
    have ha_ne_succ : ∀ k : ℕ, a k ≠ a (k + 1) := fun k => (hPairNe _ _ (ha_edge k)).1
    have ha_vert : ∀ k : ℕ, a k ∈ verts := fun k => (hPairNe _ _ (ha_edge k)).2.1
    have ha_choose : ∀ k : ℕ,
        Classical.choose (hNext (P k).1 (P k).2 (hPEdge k)) = a (k + 2) := by
      intro k
      rw [← ha_snd (k + 1)]
      have hs := hP_succ k
      simp only [step, hPEdge k, ↓reduceDIte] at hs
      exact (congrArg Prod.snd hs).symm
    have ha_no2 : ∀ k : ℕ, a (k + 2) ≠ a k := by
      intro k
      rw [← ha_choose k]
      exact (Classical.choose_spec (hNext (P k).1 (P k).2 (hPEdge k))).2.1
    have ha_inc : ∀ k : ℕ, ∀ s ∈ edges, a (k + 1) ∈ s →
        s = {a k, a (k + 1)} ∨ s = {a (k + 1), a (k + 2)} := by
      intro k s hs hmem
      have hspec := (Classical.choose_spec (hNext (P k).1 (P k).2 (hPEdge k))).2.2 s hs
        (by rwa [ha_snd k])
      rw [ha_choose k, ha_snd k] at hspec
      exact hspec
    have hPrevOrNext : ∀ k : ℕ, ∀ w : Fin n,
        ({w, a (k + 1)} : Finset (Fin n)) ∈ edges → w = a k ∨ w = a (k + 2) := by
      intro k w hwe
      have hw_ne : w ≠ a (k + 1) := (hPairNe w (a (k + 1)) hwe).1
      rcases ha_inc k {w, a (k + 1)} hwe (by simp) with h1 | h2
      · have hmem : w ∈ ({a k, a (k + 1)} : Finset (Fin n)) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | hEq
        · exact Or.inl rfl
        · exact False.elim (hw_ne hEq)
      · have hmem : w ∈ ({a (k + 1), a (k + 2)} : Finset (Fin n)) := by rw [← h2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hEq | rfl
        · exact False.elim (hw_ne hEq)
        · exact Or.inr rfl
    obtain ⟨r₁, r₂, hr_ne, hr_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (n + 1) => a r.val) (by simp)
    have hEx : ∃ L : ℕ, 0 < L ∧ ∃ i < L, a i = a L := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
      · exact ⟨r₂.val, Nat.zero_lt_of_lt hlt, r₁.val, hlt, hr_eq⟩
      · exact ⟨r₁.val, Nat.zero_lt_of_lt hgt, r₂.val, hgt, hr_eq.symm⟩
    let L : ℕ := Nat.find hEx
    have hSpecL : 0 < L ∧ ∃ i < L, a i = a L := Nat.find_spec hEx
    obtain ⟨hL_pos, i₀, hi₀_lt, hai₀⟩ := hSpecL
    have hNoRep : ∀ m < L, ∀ j < m, a j ≠ a m := by
      intro m hm j hj heq
      exact Nat.find_min hEx hm ⟨Nat.zero_lt_of_lt hj, j, hj, heq⟩
    have hInjL : ∀ j₁ < L, ∀ j₂ < L, j₁ ≠ j₂ → a j₁ ≠ a j₂ := by
      intro j₁ hj₁ j₂ hj₂ hj_ne
      rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
      · exact hNoRep j₂ hj₂ j₁ hlt
      · exact (hNoRep j₁ hj₁ j₂ hgt).symm
    have hL_ge3 : 3 ≤ L := by
      by_contra hlt3
      have hcases : L = 1 ∨ L = 2 := by omega
      rcases hcases with hL1 | hL2
      · have hi0 : i₀ = 0 := by omega
        rw [hi0, hL1] at hai₀
        exact ha_ne_succ 0 hai₀
      · have hic : i₀ = 0 ∨ i₀ = 1 := by omega
        rcases hic with hi0 | hi1
        · rw [hi0, hL2] at hai₀
          exact ha_no2 0 hai₀.symm
        · rw [hi1, hL2] at hai₀
          exact ha_ne_succ 1 hai₀
    have hi₀_zero : i₀ = 0 := by
      by_contra hi₀_nz
      let q : ℕ := i₀ - 1
      let p : ℕ := L - 1
      have hq_eq : q + 1 = i₀ := by omega
      have hp_eq : p + 1 = L := by omega
      have he_p : ({a p, a (q + 1)} : Finset (Fin n)) ∈ edges := by
        rw [hq_eq, hai₀, ← hp_eq]
        exact ha_edge p
      rcases hPrevOrNext q (a p) he_p with hpq | hpq2
      · exact hInjL p (by omega) q (by omega) (by omega) hpq
      · by_cases h1 : q + 2 = L
        · rw [h1, ← hp_eq] at hpq2
          exact ha_ne_succ p hpq2
        · by_cases h2 : q + 2 = p
          · have hL2 : L = i₀ + 2 := by omega
            rw [hL2] at hai₀
            exact ha_no2 i₀ hai₀.symm
          · exact hInjL p (by omega) (q + 2) (by omega) (by omega) hpq2
    have haL : a L = a 0 := by rw [← hai₀, hi₀_zero]
    let S_cyc : Finset (Fin n) := (Finset.range L).image a
    have hMemCyc : ∀ r < L, a r ∈ S_cyc :=
      fun r hr => Finset.mem_image_of_mem a (Finset.mem_range.mpr hr)
    have hStepCyc : ∀ u ∈ S_cyc, ∀ v : Fin n, (∃ s ∈ edges, u ∈ s ∧ v ∈ s) → v ∈ S_cyc := by
      rintro u hu v ⟨s, hs, hus, hvs⟩
      by_cases hvu : v = u
      · subst hvu; exact hu
      · have hs_pair : s = {v, u} := by
          have hsub : ({v, u} : Finset (Fin n)) ⊆ s := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [(hCardSub s hs).1, Finset.card_pair hvu])).symm
        obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.mp hu
        have hr : r < L := Finset.mem_range.mp hr_mem
        by_cases hr0 : r = 0
        · subst hr0
          let p : ℕ := L - 1
          have hp_eq : p + 1 = L := by omega
          have he_last : ({a p, a 0} : Finset (Fin n)) ∈ edges := by
            rw [← haL, ← hp_eq]; exact ha_edge p
          have he_first : ({a 0, a 1} : Finset (Fin n)) ∈ edges := ha_edge 0
          have he_diff : ({a p, a 0} : Finset (Fin n)) ≠ {a 0, a 1} := by
            intro heq
            have hp_in : a p ∈ ({a 0, a 1} : Finset (Fin n)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
            rcases hp_in with hp0 | hp1
            · exact hInjL p (by omega) 0 (by omega) (by omega) hp0
            · exact hInjL p (by omega) 1 (by omega) (by omega) hp1
          obtain ⟨s₁, _, _, hs₁_ne, hAll0⟩ := hTwoInc (a 0) (ha_vert 0) {a 0, a 1} he_first (by simp)
          have hs1_eq : ({a p, a 0} : Finset (Fin n)) = s₁ := by
            rcases hAll0 {a p, a 0} he_last (by simp) with hEq | hEq
            · exact False.elim (he_diff hEq)
            · exact hEq
          rcases hAll0 {v, a 0} (hs_pair ▸ hs) (by simp) with hEq | hEq
          · have hv_in : v ∈ ({a 0, a 1} : Finset (Fin n)) := by rw [← hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
            rcases hv_in with hv0 | rfl
            · exact False.elim (hvu hv0)
            · exact hMemCyc 1 (by omega)
          · rw [← hs1_eq] at hEq
            have hv_in : v ∈ ({a p, a 0} : Finset (Fin n)) := by rw [← hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
            rcases hv_in with rfl | hv0
            · exact hMemCyc p (by omega)
            · exact False.elim (hvu hv0)
        · let q : ℕ := r - 1
          have hq_eq : q + 1 = r := by omega
          have hve : ({v, a (q + 1)} : Finset (Fin n)) ∈ edges := by
            rw [hq_eq, ← hs_pair]; exact hs
          rcases hPrevOrNext q v hve with rfl | rfl
          · exact hMemCyc q (by omega)
          · by_cases hq2 : q + 2 < L
            · exact hMemCyc (q + 2) hq2
            · have hqL : q + 2 = L := by omega
              rw [hqL, haL]
              exact hMemCyc 0 hL_pos
    have hc₁_cyc : c₁ ∈ S_cyc := by rw [← ha0]; exact hMemCyc 0 hL_pos
    have hWalkCyc : ∀ x : Fin n,
        Relation.ReflTransGen (fun u v => ∃ s ∈ edges, u ∈ s ∧ v ∈ s) x c₂ →
        x ∈ S_cyc → c₂ ∈ S_cyc := by
      intro x hRel
      refine Relation.ReflTransGen.head_induction_on hRel ?_ ?_
      · exact id
      · intro u w huw _ ih hu_cyc
        exact ih (hStepCyc u hu_cyc w huw)
    have hc₂_cyc : c₂ ∈ S_cyc := hWalkCyc c₁ (hConn.2 c₁ hc₁ c₂ hc₂) hc₁_cyc
    obtain ⟨k, hk_mem, hak⟩ := Finset.mem_image.mp hc₂_cyc
    have hk_lt : k < L := Finset.mem_range.mp hk_mem
    have hk_ne0 : k ≠ 0 := fun h => hc12 (by rw [← ha0, ← h, hak])
    have hk_ne1 : k ≠ 1 := fun h => hw12 (by rw [← ha1, ← h, hak])
    have hk_ge2 : 2 ≤ k := by omega
    let m : ℕ := k - 2
    have hm_eq : m + 2 = k := by omega
    let arc : List (Fin n) := List.ofFn (fun j : Fin (m + 3) => a j.val)
    have hlen_arc : arc.length = m + 3 := List.length_ofFn
    refine ⟨m, arc, hlen_arc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro j₁ j₂ hEq
      by_contra hj_ne
      exact hInjL j₁.val (by omega) j₂.val (by omega) (Fin.val_ne_of_ne hj_ne) hEq
    · rw [List.getElem_ofFn]; exact ha0
    · rw [List.getElem_ofFn]; exact ha1
    · rw [List.getElem_ofFn]; dsimp; rw [hm_eq, hak]
    · intro r hr
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact ha_edge r

  have zh_full_disk_edge_and_link_seed_carrier_reach :
      ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
        (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (g : ℝ × ℝ → (Fin K.n → ℝ))
        (DVerts : Finset (Fin K₁.n))
        (qPos : Fin K₁.n → ℝ × ℝ)
        (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
        (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
        IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
        (∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
          u ∈ tetFinset t → v ∈ tetFinset t →
          ∃ τ ∈ dTris, ∃ t_seed ∈ K₁.tets,
            ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ ∧
            dTriFinset τ ⊆ tetFinset t_seed ∧
            Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t ∧
            Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts v) t_seed t) ∧
        (∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
          ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ t_seed ∈ K₁.tets,
            dTriFinset τ ⊆ tetFinset t_seed ∧
            Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t) := by
    intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
    obtain ⟨_, _, _, _, _, _, hNodupMap, hTetCard4, _, _, _, hEdgeLink, hSqTri, _,
      hDVertsIff, hDiskTris, _, hFull1D, hFull2D, _, _, _, _, hVertLink⟩ := hConf
    have hTetEq : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
        tetFinset t_a = tetFinset t_b → t_a = t_b :=
      fun t_a hta t_b htb heq => List.inj_on_of_nodup_map hNodupMap hta htb heq
    have hTriCard3 : ∀ τ ∈ dTris, (dTriFinset τ).card = 3 := by
      intro τ hτ
      have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
        hSqTri.1 (qPos τ.1, qPos τ.2.1, qPos τ.2.2) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      have h12 : τ.1 ≠ τ.2.1 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have h13 : τ.1 ≠ τ.2.2 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have h23 : τ.2.1 ≠ τ.2.2 := fun h => by rw [h] at hdet; unfold det2D at hdet; linarith
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    refine ⟨?_, ?_⟩
    · intro t ht u hu v hv huv hut hvt
      let e : Finset (Fin K₁.n) := {u, v}
      have he_card : e.card = 2 := Finset.card_pair huv
      have he_sub_t : e ⊆ tetFinset t := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t, ht, he_sub_t⟩
      obtain ⟨τ₀, hτ₀, he_sub_τ₀⟩ := hFull1D u hu v hv huv he_simp
      have hc0_card : (dTriFinset τ₀ \ e).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (show e ⊆ dTriFinset τ₀ from he_sub_τ₀)
        rw [hTriCard3 τ₀ hτ₀, he_card] at hadd
        omega
      obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hc0_card
      have hτ₀_ins : dTriFinset τ₀ = insert c₀ e := by
        have hun := Finset.sdiff_union_of_subset (show e ⊆ dTriFinset τ₀ from he_sub_τ₀)
        rw [hc₀_eq, Finset.singleton_union] at hun
        exact hun.symm
      obtain ⟨_, t₀, ht₀, hsub_t₀⟩ := (hDiskTris τ₀ hτ₀).1
      let lkEdges := (K₁.tets.filter (fun t' => decide (e ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ e)
      let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLink e he_card he_simp).1
      have hc₀_diff : c₀ ∈ tetFinset t₀ \ e := by
        have hc₀_in_τ : c₀ ∈ dTriFinset τ₀ \ e := by rw [hc₀_eq]; simp
        exact Finset.mem_sdiff.mpr ⟨hsub_t₀ (Finset.mem_sdiff.mp hc₀_in_τ).1,
          (Finset.mem_sdiff.mp hc₀_in_τ).2⟩
      have hc₀_lk : c₀ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t₀ \ e, List.mem_map.mpr ⟨t₀, ?_, rfl⟩, hc₀_diff⟩
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ht₀, he_sub_τ₀.trans hsub_t₀⟩
      have hs_end_ne : (tetFinset t \ e).Nonempty := by
        apply Finset.card_pos.mp
        have hadd := Finset.card_sdiff_add_card_eq_card he_sub_t
        rw [hTetCard4 t ht, he_card] at hadd
        omega
      obtain ⟨z_end, hz_end⟩ := hs_end_ne
      have hz_end_lk : z_end ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t \ e, List.mem_map.mpr ⟨t, ?_, rfl⟩, hz_end⟩
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ht, he_sub_t⟩
      have hWalk := hConn_e.2 c₀ hc₀_lk z_end hz_end_lk
      let P_sync (z : Fin K₁.n) : Prop :=
        ∀ t_cur ∈ K₁.tets, e ⊆ tetFinset t_cur → z ∈ tetFinset t_cur \ e →
          ∃ τ ∈ dTris, ∃ t_seed ∈ K₁.tets,
            e ⊆ dTriFinset τ ∧
            dTriFinset τ ⊆ tetFinset t_seed ∧
            Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t_cur ∧
            Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts v) t_seed t_cur
      have hInd : ∀ z : Fin K₁.n,
          Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) c₀ z →
          P_sync z := by
        intro z hRel
        induction hRel with
        | refl =>
          intro t_cur ht_cur he_cur hc₀_cur
          have hsub : dTriFinset τ₀ ⊆ tetFinset t_cur := by
            rw [hτ₀_ins]
            exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc₀_cur).1, he_cur⟩
          exact ⟨τ₀, hτ₀, t_cur, ht_cur, he_sub_τ₀, hsub, .refl, .refl⟩
        | @tail b c _ hbc ih =>
          rcases hbc with ⟨s, hs_mem, hb_s, hc_s⟩
          rcases List.mem_map.mp hs_mem with ⟨t_mid, ht_mid_filt, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at ht_mid_filt
          rcases ht_mid_filt with ⟨ht_mid, he_mid⟩
          intro t_cur ht_cur he_cur hc_cur
          have hc_not_e : c ∉ e := (Finset.mem_sdiff.mp hc_cur).2
          have hf_card : (insert c e).card = 3 := by
            rw [Finset.card_insert_of_notMem hc_not_e, he_card]
          have hf_sub_cur : insert c e ⊆ tetFinset t_cur :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_cur).1, he_cur⟩
          have hf_sub_mid : insert c e ⊆ tetFinset t_mid :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hc_s).1, he_mid⟩
          by_cases hcD : c ∈ DVerts
          · have hf_sub_D : insert c e ⊆ DVerts := by
              intro x hx
              simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hf_simp : K₁.isSimplexOf (insert c e) :=
              ⟨⟨c, by simp⟩, t_cur, ht_cur, hf_sub_cur⟩
            obtain ⟨τ_new, hτ_new, hτ_eq⟩ := hFull2D (insert c e) hf_card hf_sub_D hf_simp
            refine ⟨τ_new, hτ_new, t_cur, ht_cur, ?_, hτ_eq ▸ hf_sub_cur, .refl, .refl⟩
            rw [← hτ_eq]
            exact Finset.subset_insert c e
          · obtain ⟨τ_m, hτ_m, t_sm, ht_sm, he_τm, hsub_sm, hpu, hpv⟩ :=
              ih t_mid ht_mid he_mid hb_s
            have hf_inter : insert c e ⊆ tetFinset t_mid ∩ tetFinset t_cur :=
              Finset.subset_inter hf_sub_mid hf_sub_cur
            have hc_ge : 3 ≤ (tetFinset t_mid ∩ tetFinset t_cur).card := by
              rw [← hf_card]; exact Finset.card_le_card hf_inter
            have hc_le : (tetFinset t_mid ∩ tetFinset t_cur).card ≤ 4 := by
              rw [← hTetCard4 t_mid ht_mid]
              exact Finset.card_le_card Finset.inter_subset_left
            have hcases : (tetFinset t_mid ∩ tetFinset t_cur).card = 3 ∨
                (tetFinset t_mid ∩ tetFinset t_cur).card = 4 := by omega
            rcases hcases with hc3 | hc4
            · have hnotD : ¬ (tetFinset t_mid ∩ tetFinset t_cur ⊆ DVerts) :=
                fun hsub => hcD (hsub (hf_inter (by simp)))
              have hu_mid : u ∈ tetFinset t_mid := he_mid (by simp [e])
              have hv_mid : v ∈ tetFinset t_mid := he_mid (by simp [e])
              have hu_cur : u ∈ tetFinset t_cur := he_cur (by simp [e])
              have hv_cur : v ∈ tetFinset t_cur := he_cur (by simp [e])
              exact ⟨τ_m, hτ_m, t_sm, ht_sm, he_τm, hsub_sm,
                hpu.tail ⟨ht_mid, ht_cur, hu_mid, hu_cur, hc3, hnotD⟩,
                hpv.tail ⟨ht_mid, ht_cur, hv_mid, hv_cur, hc3, hnotD⟩⟩
            · have heq_m : tetFinset t_mid ∩ tetFinset t_cur = tetFinset t_mid :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                  (by rw [hTetCard4 t_mid ht_mid, hc4])
              have heq_c : tetFinset t_mid ∩ tetFinset t_cur = tetFinset t_cur :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                  (by rw [hTetCard4 t_cur ht_cur, hc4])
              have ht_eq : t_mid = t_cur :=
                hTetEq t_mid ht_mid t_cur ht_cur (heq_m.symm.trans heq_c)
              subst ht_eq
              exact ⟨τ_m, hτ_m, t_sm, ht_sm, he_τm, hsub_sm, hpu, hpv⟩
      exact hInd z_end hWalk t ht he_sub_t hz_end
    · intro u hu t ht hut
      let R_u (t_cur : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
        ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ t_seed ∈ K₁.tets,
          dTriFinset τ ⊆ tetFinset t_seed ∧
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t_cur
      have hStep3 : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
          u ∈ tetFinset t_a → u ∈ tetFinset t_b →
          3 ≤ (tetFinset t_a ∩ tetFinset t_b).card →
          R_u t_a → R_u t_b := by
        intro t_a hta t_b htb hua hub hc_ge ⟨τ_a, hτ_a, hu_τa, t_sa, ht_sa, hsub_sa, hpa⟩
        have hc_le : (tetFinset t_a ∩ tetFinset t_b).card ≤ 4 := by
          rw [← hTetCard4 t_a hta]
          exact Finset.card_le_card Finset.inter_subset_left
        have hcases : (tetFinset t_a ∩ tetFinset t_b).card = 3 ∨
            (tetFinset t_a ∩ tetFinset t_b).card = 4 := by omega
        rcases hcases with hc3 | hc4
        · by_cases hsubD : tetFinset t_a ∩ tetFinset t_b ⊆ DVerts
          · let f := tetFinset t_a ∩ tetFinset t_b
            have hu_f : u ∈ f := Finset.mem_inter.mpr ⟨hua, hub⟩
            have hf_simp : K₁.isSimplexOf f := ⟨⟨u, hu_f⟩, t_b, htb, Finset.inter_subset_right⟩
            obtain ⟨τ_new, hτ_new, hτ_eq⟩ := hFull2D f hc3 hsubD hf_simp
            exact ⟨τ_new, hτ_new, hτ_eq ▸ hu_f, t_b, htb,
              hτ_eq ▸ Finset.inter_subset_right, .refl⟩
          · exact ⟨τ_a, hτ_a, hu_τa, t_sa, ht_sa, hsub_sa,
              hpa.tail ⟨hta, htb, hua, hub, hc3, hsubD⟩⟩
        · have heq_a : tetFinset t_a ∩ tetFinset t_b = tetFinset t_a :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hTetCard4 t_a hta, hc4])
          have heq_b : tetFinset t_a ∩ tetFinset t_b = tetFinset t_b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hTetCard4 t_b htb, hc4])
          have ht_eq : t_a = t_b := hTetEq t_a hta t_b htb (heq_a.symm.trans heq_b)
          subst ht_eq
          exact ⟨τ_a, hτ_a, hu_τa, t_sa, ht_sa, hsub_sa, hpa⟩
      have hShareVert : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets, ∀ z : Fin K₁.n,
          u ∈ tetFinset t_a → u ∈ tetFinset t_b →
          z ∈ tetFinset t_a \ {u} → z ∈ tetFinset t_b \ {u} →
          R_u t_a → R_u t_b := by
        intro t_a hta t_b htb z hua hub hza hzb hRa
        have huz : u ≠ z := fun h => by subst h; simp at hza
        let e : Finset (Fin K₁.n) := {u, z}
        have he_card : e.card = 2 := Finset.card_pair huz
        have he_a : e ⊆ tetFinset t_a := by
          intro x hx
          simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hua
          · exact (Finset.mem_sdiff.mp hza).1
        have he_b : e ⊆ tetFinset t_b := by
          intro x hx
          simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hub
          · exact (Finset.mem_sdiff.mp hzb).1
        have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t_a, hta, he_a⟩
        let lkE := (K₁.tets.filter (fun t' => decide (e ⊆ tetFinset t'))).map
          (fun t' => tetFinset t' \ e)
        let lkV := Finset.univ.filter (fun w => ∃ s ∈ lkE, w ∈ s)
        have hConn_uz : IsSimpleGraphConn lkV lkE := (hEdgeLink e he_card he_simp).1
        have hsa_ne : (tetFinset t_a \ e).Nonempty := by
          apply Finset.card_pos.mp
          have hadd := Finset.card_sdiff_add_card_eq_card he_a
          rw [hTetCard4 t_a hta, he_card] at hadd; omega
        have hsb_ne : (tetFinset t_b \ e).Nonempty := by
          apply Finset.card_pos.mp
          have hadd := Finset.card_sdiff_add_card_eq_card he_b
          rw [hTetCard4 t_b htb, he_card] at hadd; omega
        obtain ⟨x_a, hxa⟩ := hsa_ne
        obtain ⟨x_b, hxb⟩ := hsb_ne
        have hxa_lk : x_a ∈ lkV := by
          simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨tetFinset t_a \ e, List.mem_map.mpr ⟨t_a, ?_, rfl⟩, hxa⟩
          simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hta, he_a⟩
        have hxb_lk : x_b ∈ lkV := by
          simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨tetFinset t_b \ e, List.mem_map.mpr ⟨t_b, ?_, rfl⟩, hxb⟩
          simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨htb, he_b⟩
        have hWalkE := hConn_uz.2 x_a hxa_lk x_b hxb_lk
        have hIndE : ∀ w : Fin K₁.n,
            Relation.ReflTransGen (fun p q => ∃ s ∈ lkE, p ∈ s ∧ q ∈ s) x_a w →
            ∀ t_cur ∈ K₁.tets, e ⊆ tetFinset t_cur → w ∈ tetFinset t_cur \ e → R_u t_cur := by
          intro w hRel
          induction hRel with
          | refl =>
            intro t_cur ht_cur he_cur hxa_cur
            have hf_card : (insert x_a e).card = 3 := by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxa).2, he_card]
            have hf_inter : insert x_a e ⊆ tetFinset t_a ∩ tetFinset t_cur :=
              Finset.subset_inter
                (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxa).1, he_a⟩)
                (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxa_cur).1, he_cur⟩)
            exact hStep3 t_a hta t_cur ht_cur hua (he_cur (by simp [e]))
              (hf_card ▸ Finset.card_le_card hf_inter) hRa
          | @tail p q _ hpq ih =>
            rcases hpq with ⟨s, hs_mem, hp_s, hq_s⟩
            rcases List.mem_map.mp hs_mem with ⟨t_mid, ht_mid_filt, rfl⟩
            simp only [List.mem_filter, decide_eq_true_eq] at ht_mid_filt
            rcases ht_mid_filt with ⟨ht_mid, he_mid⟩
            intro t_cur ht_cur he_cur hq_cur
            have hR_mid : R_u t_mid := ih t_mid ht_mid he_mid hp_s
            have hf_card : (insert q e).card = 3 := by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq_cur).2, he_card]
            have hf_inter : insert q e ⊆ tetFinset t_mid ∩ tetFinset t_cur :=
              Finset.subset_inter
                (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hq_s).1, he_mid⟩)
                (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hq_cur).1, he_cur⟩)
            exact hStep3 t_mid ht_mid t_cur ht_cur (he_mid (by simp [e])) (he_cur (by simp [e]))
              (hf_card ▸ Finset.card_le_card hf_inter) hR_mid
        exact hIndE x_b hWalkE t_b htb he_b hxb
      obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVertsIff u).mp hu
      obtain ⟨_, t₀, ht₀, hsub_t₀⟩ := (hDiskTris τ₀ hτ₀).1
      have hu_t₀ : u ∈ tetFinset t₀ := hsub_t₀ hu_τ₀
      have hR0 : R_u t₀ := ⟨τ₀, hτ₀, hu_τ₀, t₀, ht₀, hsub_t₀, .refl⟩
      let lkTris := (K₁.tets.filter (fun t' => decide (u ∈ tetFinset t'))).map
        (fun t' => tetFinset t' \ {u})
      let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
      have hConn_u : IsSimpleGraphConn lkVerts lkTris := (hVertLink u hu).1
      have hs0_ne : (tetFinset t₀ \ {u}).Nonempty := by
        apply Finset.card_pos.mp
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_t₀)
        rw [hTetCard4 t₀ ht₀, Finset.card_singleton] at hadd; omega
      have hst_ne : (tetFinset t \ {u}).Nonempty := by
        apply Finset.card_pos.mp
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hut)
        rw [hTetCard4 t ht, Finset.card_singleton] at hadd; omega
      obtain ⟨z₀, hz₀⟩ := hs0_ne
      obtain ⟨z_end, hz_end⟩ := hst_ne
      have hz₀_lk : z₀ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t₀ \ {u}, List.mem_map.mpr ⟨t₀, ?_, rfl⟩, hz₀⟩
        simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨ht₀, hu_t₀⟩
      have hz_end_lk : z_end ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t \ {u}, List.mem_map.mpr ⟨t, ?_, rfl⟩, hz_end⟩
        simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨ht, hut⟩
      have hWalkU := hConn_u.2 z₀ hz₀_lk z_end hz_end_lk
      have hIndU : ∀ z : Fin K₁.n,
          Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) z₀ z →
          ∀ t_cur ∈ K₁.tets, u ∈ tetFinset t_cur → z ∈ tetFinset t_cur \ {u} → R_u t_cur := by
        intro z hRel
        induction hRel with
        | refl =>
          intro t_cur ht_cur hu_cur hz₀_cur
          exact hShareVert t₀ ht₀ t_cur ht_cur z₀ hu_t₀ hu_cur hz₀ hz₀_cur hR0
        | @tail a b _ hab ih =>
          rcases hab with ⟨f, hf_mem, ha_f, hb_f⟩
          rcases List.mem_map.mp hf_mem with ⟨t_mid, ht_mid_filt, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at ht_mid_filt
          rcases ht_mid_filt with ⟨ht_mid, hu_mid⟩
          intro t_cur ht_cur hu_cur hb_cur
          have hR_mid : R_u t_mid := ih t_mid ht_mid hu_mid ha_f
          exact hShareVert t_mid ht_mid t_cur ht_cur b hu_mid hu_cur hb_f hb_cur hR_mid
      exact hIndU z_end hWalkU t ht hut hz_end

  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨hReachEdge, hReachVert⟩ :=
    zh_full_disk_edge_and_link_seed_carrier_reach N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨_, _, _, _, _, _, hNodupMap, hTetCard4, hFaceCancel, hStarDet,
    hFaceDeg, hEdgeLink, hSqTri, hInjQ, hDVertsIff, hDiskTris, _, _,
    hFull2D, hFull3D, _, hEdgeProp, _, _⟩ := hConf
  obtain ⟨hTriBasic, hTriDetSign, hShared2D⟩ :=
    zh_square_tri2_shared_edge_opposite_sides K₁.n DVerts qPos dTris hSqTri hInjQ hDVertsIff
  have hTetEq : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
      tetFinset t_a = tetFinset t_b → t_a = t_b :=
    fun t_a hta t_b htb heq => List.inj_on_of_nodup_map hNodupMap hta htb heq
  have hFourthVert : ∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
      ∃ w₀ : Fin K₁.n, tetFinset t₁ \ dTriFinset τ = {w₀} ∧
        w₀ ∈ tetFinset t₁ ∧ w₀ ∉ dTriFinset τ ∧ w₀ ∉ DVerts := by
    intro τ hτ t₁ ht₁ hSub
    have hc1 : (tetFinset t₁ \ dTriFinset τ).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hSub
      rw [hTetCard4 t₁ ht₁, (hTriBasic τ hτ).2.2.2.1] at hadd
      omega
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hw₀_sdiff : w₀ ∈ tetFinset t₁ \ dTriFinset τ := by rw [hw₀_eq]; simp
    obtain ⟨hw₀_t1, hw₀_not_τ⟩ := Finset.mem_sdiff.mp hw₀_sdiff
    have hw₀_notD : w₀ ∉ DVerts := by
      intro hwD
      apply hFull3D t₁ ht₁
      have hun := Finset.sdiff_union_of_subset hSub
      rw [hw₀_eq] at hun
      rw [← hun]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with rfl | hx_τ
      · exact hwD
      · exact (hTriBasic τ hτ).2.2.2.2 hx_τ
    exact ⟨w₀, hw₀_eq, hw₀_t1, hw₀_not_τ, hw₀_notD⟩
  have hSeedDichot : ∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
      IsZHDiskSeedTet K₁ DVerts τ true t₁ ∨ IsZHDiskSeedTet K₁ DVerts τ false t₁ := by
    intro τ hτ t₁ ht₁ hSub
    obtain ⟨w₀, hw₀_eq, hw₀_t1, hw₀_not_τ, hw₀_notD⟩ := hFourthVert τ hτ t₁ ht₁ hSub
    obtain ⟨h12, h13, h23, _, _⟩ := hTriBasic τ hτ
    have h1_t : τ.1 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h2_t : τ.2.1 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h3_t : τ.2.2 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h1w : τ.1 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    have h2w : τ.2.1 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    have h3w : τ.2.2 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    rcases (zh_s4_oriented_face_det_and_flip K₁.n t₁ (hTetCard4 t₁ ht₁)).2.1
        τ.1 h1_t τ.2.1 h2_t τ.2.2 h3_t w₀ hw₀_t1 h12 h13 h1w h23 h2w h3w with
      ⟨hf_tr, _, hdet_tr⟩ | ⟨_, hf_fl, hdet_fl⟩
    · left
      refine ⟨ht₁, hSub, fun w hw => ?_⟩
      have hw_eq : w = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hw)
      subst hw_eq
      refine ⟨hw₀_notD, by simp [hf_tr], fun v hv => ?_⟩
      simp only [↓reduceIte]
      rw [hdet_tr (K₁.starPos v)]
      exact (hStarDet v).1 t₁ ht₁ hv
    · right
      refine ⟨ht₁, hSub, fun w hw => ?_⟩
      have hw_eq : w = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hw)
      subst hw_eq
      refine ⟨hw₀_notD, by simp [hf_fl], fun v hv => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdet_fl (K₁.starPos v)]
      linarith [(hStarDet v).1 t₁ ht₁ hv]
  have hSeedFaceIff : ∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
      ∀ b : Bool, IsZHDiskSeedTet K₁ DVerts τ b t₁ ↔
        (if b then zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true
         else zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) := by
    intro τ hτ t₁ ht₁ hSub b
    obtain ⟨w₀, hw₀_eq, hw₀_t1, hw₀_not_τ, _⟩ := hFourthVert τ hτ t₁ ht₁ hSub
    obtain ⟨h12, h13, h23, _, _⟩ := hTriBasic τ hτ
    have h1_t : τ.1 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h2_t : τ.2.1 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h3_t : τ.2.2 ∈ tetFinset t₁ := hSub (by simp [dTriFinset])
    have h1w : τ.1 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    have h2w : τ.2.1 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    have h3w : τ.2.2 ≠ w₀ := fun h => hw₀_not_τ (by rw [← h]; simp [dTriFinset])
    have hNotBoth : ¬ (zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true ∧
        zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) := by
      rcases (zh_s4_oriented_face_det_and_flip K₁.n t₁ (hTetCard4 t₁ ht₁)).2.1
          τ.1 h1_t τ.2.1 h2_t τ.2.2 h3_t w₀ hw₀_t1 h12 h13 h1w h23 h2w h3w with
        ⟨_, hfl, _⟩ | ⟨htr, _, _⟩
      · rintro ⟨_, h2⟩; rw [hfl] at h2; exact Bool.noConfusion h2
      · rintro ⟨h1, _⟩; rw [htr] at h1; exact Bool.noConfusion h1
    have hw₀_mem : w₀ ∈ tetFinset t₁ \ dTriFinset τ := by rw [hw₀_eq]; simp
    constructor
    · intro hSeed
      exact (hSeed.2.2 w₀ hw₀_mem).2.1
    · intro hFace
      rcases hSeedDichot τ hτ t₁ ht₁ hSub with hTr | hFl
      · cases b with
        | true => exact hTr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hFace
          have h1 := (hTr.2.2 w₀ hw₀_mem).2.1
          simp only [↓reduceIte] at h1
          exact False.elim (hNotBoth ⟨h1, hFace⟩)
      · cases b with
        | true =>
          simp only [↓reduceIte] at hFace
          have h2 := (hFl.2.2 w₀ hw₀_mem).2.1
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          exact False.elim (hNotBoth ⟨hFace, h2⟩)
        | false => exact hFl
  have hUniqSeed : ∀ τ ∈ dTris, ∀ (b : Bool) (t_x t_y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsZHDiskSeedTet K₁ DVerts τ b t_x →
      IsZHDiskSeedTet K₁ DVerts τ b t_y →
      t_x = t_y := by
    intro τ hτ b t_x t_y hx hy
    by_contra hne
    have hfx := (hSeedFaceIff τ hτ t_x hx.1 hx.2.1 b).mp hx
    have hfy := (hSeedFaceIff τ hτ t_y hy.1 hy.2.1 b).mp hy
    cases b with
    | true =>
      simp only [↓reduceIte] at hfx hfy
      exact hFaceCancel t_x hx.1 t_y hy.1 hne τ.1 τ.2.2 τ.2.1 ⟨hfx, hfy⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfx hfy
      exact hFaceCancel t_x hx.1 t_y hy.1 hne τ.1 τ.2.1 τ.2.2 ⟨hfx, hfy⟩
  have hSeedExUniq : ∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsZHDiskSeedTet K₁ DVerts τ b t₁ := by
    intro τ hτ b
    obtain ⟨hSimp_τ, hNotBdry_τ, _⟩ := hDiskTris τ hτ
    have hCard_τ : (dTriFinset τ).card = 3 := (hTriBasic τ hτ).2.2.2.1
    let L_τ := K₁.tets.filter (fun t => decide (dTriFinset τ ⊆ tetFinset t))
    have hLen2 : L_τ.length = 2 := by
      rcases hFaceDeg (dTriFinset τ) hCard_τ hSimp_τ with h1 | h2
      · exfalso; exact hNotBdry_τ ⟨hCard_τ, h1⟩
      · exact h2
    have hND_tets : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodupMap
    have hND_L : L_τ.Nodup := hND_tets.filter _
    obtain ⟨t_A, t_B, hEqL⟩ := List.length_eq_two.mp hLen2
    rw [hEqL] at hND_L
    have hAB_ne : t_A ≠ t_B := by intro h; subst h; simp at hND_L
    have htA_filt : t_A ∈ L_τ := by rw [hEqL]; simp
    have htB_filt : t_B ∈ L_τ := by rw [hEqL]; simp
    simp only [L_τ, List.mem_filter, decide_eq_true_eq] at htA_filt htB_filt
    have hEx : ∃ t₁, IsZHDiskSeedTet K₁ DVerts τ b t₁ := by
      by_contra hNone
      have hNone' : ∀ t₁, ¬ IsZHDiskSeedTet K₁ DVerts τ b t₁ := fun t₁ ht₁ => hNone ⟨t₁, ht₁⟩
      have hA_opp : IsZHDiskSeedTet K₁ DVerts τ (!b) t_A := by
        rcases hSeedDichot τ hτ t_A htA_filt.1 htA_filt.2 with hT | hF
        · cases b
          · exact hT
          · exact False.elim (hNone' t_A hT)
        · cases b
          · exact False.elim (hNone' t_A hF)
          · exact hF
      have hB_opp : IsZHDiskSeedTet K₁ DVerts τ (!b) t_B := by
        rcases hSeedDichot τ hτ t_B htB_filt.1 htB_filt.2 with hT | hF
        · cases b
          · exact hT
          · exact False.elim (hNone' t_B hT)
        · cases b
          · exact False.elim (hNone' t_B hF)
          · exact hF
      exact hAB_ne (hUniqSeed τ hτ (!b) t_A t_B hA_opp hB_opp)
    obtain ⟨t₁, ht₁_s⟩ := hEx
    exact ⟨t₁, ht₁_s, fun t₂ ht₂_s => hUniqSeed τ hτ b t₂ t₁ ht₂_s ht₁_s⟩
  have hStepSymm : ∀ {u : Fin K₁.n}
      {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      ZHNonDiskDualStep K₁ DVerts u x y → ZHNonDiskDualStep K₁ DVerts u y x := by
    rintro u x y ⟨hx, hy, hux, huy, hcard, hnotD⟩
    refine ⟨hy, hx, huy, hux, ?_, ?_⟩
    · rwa [Finset.inter_comm]
    · rwa [Finset.inter_comm]
  have hPathSymm : ∀ {u : Fin K₁.n}
      {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) x y →
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) y x := by
    intro u x y hxy
    exact Relation.ReflTransGen.head_induction_on hxy .refl
      (fun hstep _ ih => ih.tail (hStepSymm hstep))
  have hCycShiftEq : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (tetFinset t).card = 4 →
      ∀ a b₀ c x y z : Fin K₁.n,
      ((a, b₀, c) = (x, y, z) ∨ (a, b₀, c) = (y, z, x) ∨ (a, b₀, c) = (z, x, y)) →
      zhTetHasOrientedFace t a b₀ c = zhTetHasOrientedFace t x y z ∧
      zhTetHasOrientedFace t a c b₀ = zhTetHasOrientedFace t x z y := by
    intro t hc4 a b₀ c x y z hcases
    have hCyc := (zh_s4_oriented_face_det_and_flip K₁.n t hc4).1
    rcases hcases with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
      rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
      rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
      exact ⟨(hCyc _ _ _).symm, hCyc _ _ _⟩
    · rcases Prod.mk.inj h3 with ⟨rfl, h3'⟩
      rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
      exact ⟨hCyc _ _ _, (hCyc _ _ _).symm⟩
  have hSpokeDir : ∀ τ_a ∈ dTris, ∀ τ_b ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts,
      ∀ c_a c_b : Fin K₁.n,
      u ≠ v → c_a ≠ c_b →
      dTriFinset τ_a = {u, v, c_a} →
      dTriFinset τ_b = {u, v, c_b} →
      0 < det2D (qPos v - qPos u) (qPos c_a - qPos u) →
      det2D (qPos v - qPos u) (qPos c_b - qPos u) < 0 →
      ∀ (b : Bool) (t_a t_b : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        IsZHDiskSeedTet K₁ DVerts τ_a b t_a →
        IsZHDiskSeedTet K₁ DVerts τ_b b t_b →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_a t_b := by
    intro τ_a hτ_a τ_b hτ_b u hu v hv c_a c_b huv hcab hset_a hset_b hDa hDb b t_a t_b hta htb
    let e : Finset (Fin K₁.n) := {u, v}
    have he_card : e.card = 2 := Finset.card_pair huv
    have he_sub_τa : e ⊆ dTriFinset τ_a := by
      rw [hset_a]; intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have he_sub_τb : e ⊆ dTriFinset τ_b := by
      rw [hset_b]; intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have he_sub_ta : e ⊆ tetFinset t_a := he_sub_τa.trans hta.2.1
    have he_sub_tb : e ⊆ tetFinset t_b := he_sub_τb.trans htb.2.1
    have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t_a, hta.1, he_sub_ta⟩
    obtain ⟨_, hNotSegBdry, hAtMost2⟩ :=
      hShared2D τ_a hτ_a τ_b hτ_b u hu v hv c_a c_b huv hcab hset_a hset_b
    have hNotBdryE : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f := by
      intro hBdry
      exact hNotSegBdry ((hEdgeProp u hu v hv huv ⟨τ_a, hτ_a, he_sub_τa⟩).mp hBdry)
    let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
      (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
    have hConnE : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLink e he_card he_simp).1
    have hDeg2E : ∀ z ∈ lkVerts, (lkEdges.filter (fun s => decide (z ∈ s))).length = 2 :=
      (hEdgeLink e he_card he_simp).2.2 hNotBdryE
    have hNodupE : lkEdges.Nodup := by
      refine List.Nodup.map_on ?_ ((List.Nodup.of_map tetFinset hNodupMap).filter _)
      intro x hx y hy hdiff
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      have hun_x := Finset.sdiff_union_of_subset hx.2
      have hun_y := Finset.sdiff_union_of_subset hy.2
      exact hTetEq x hx.1 y hy.1 (by rw [← hun_x, ← hun_y, hdiff])
    have hCardSubE : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at ht_filt
      refine ⟨?_, ?_⟩
      · have hadd := Finset.card_sdiff_add_card_eq_card ht_filt.2
        rw [hTetCard4 t ht_filt.1, he_card] at hadd
        omega
      · intro z hz
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨tetFinset t \ e, hs, hz⟩
    have hca_not_e : c_a ∉ e := by
      intro hm
      have hcard3 : ({u, v, c_a} : Finset (Fin K₁.n)).card = 3 :=
        hset_a ▸ (hTriBasic τ_a hτ_a).2.2.2.1
      have heq : ({u, v, c_a} : Finset (Fin K₁.n)) = e := by
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hm
        ext x; simp only [e, Finset.mem_insert, Finset.mem_singleton]; rcases hm with rfl | rfl <;> tauto
      rw [heq, he_card] at hcard3; omega
    have hcb_not_e : c_b ∉ e := by
      intro hm
      have hcard3 : ({u, v, c_b} : Finset (Fin K₁.n)).card = 3 :=
        hset_b ▸ (hTriBasic τ_b hτ_b).2.2.2.1
      have heq : ({u, v, c_b} : Finset (Fin K₁.n)) = e := by
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hm
        ext x; simp only [e, Finset.mem_insert, Finset.mem_singleton]; rcases hm with rfl | rfl <;> tauto
      rw [heq, he_card] at hcard3; omega
    obtain ⟨w₁, hw₁_eq, hw₁_ta, hw₁_not_τa, hw₁_notD⟩ :=
      hFourthVert τ_a hτ_a t_a hta.1 hta.2.1
    have hta_union : tetFinset t_a = {w₁} ∪ {u, v, c_a} := by
      have hun := Finset.sdiff_union_of_subset hta.2.1
      rw [hw₁_eq, hset_a] at hun
      exact hun.symm
    have hw₁_not_e : w₁ ∉ e := fun hm => hw₁_not_τa (he_sub_τa hm)
    have hta_sdiff_e : tetFinset t_a \ e = {c_a, w₁} := by
      ext x
      simp only [hta_union, e, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      simp only [e, Finset.mem_insert, Finset.mem_singleton, not_or] at hca_not_e hw₁_not_e
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inr rfl
        · exact False.elim (hne (Or.inl rfl))
        · exact False.elim (hne (Or.inr rfl))
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => by
            rcases h with h | h; exact hca_not_e.1 h; exact hca_not_e.2 h⟩
        · exact ⟨Or.inl rfl, fun h => by
            rcases h with h | h; exact hw₁_not_e.1 h; exact hw₁_not_e.2 h⟩
    have hEdge_caw1 : ({c_a, w₁} : Finset (Fin K₁.n)) ∈ lkEdges := by
      rw [← hta_sdiff_e]
      refine List.mem_map.mpr ⟨t_a, ?_, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hta.1, he_sub_ta⟩
    have hca_lk : c_a ∈ lkVerts := (hCardSubE _ hEdge_caw1).2 (by simp)
    have hw₁_lk : w₁ ∈ lkVerts := (hCardSubE _ hEdge_caw1).2 (by simp)
    have hcb_lk : c_b ∈ lkVerts := by
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨tetFinset t_b \ e, List.mem_map.mpr ⟨t_b, ?_, rfl⟩, ?_⟩
      · simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨htb.1, he_sub_tb⟩
      · exact Finset.mem_sdiff.mpr ⟨htb.2.1 (by rw [hset_b]; simp), hcb_not_e⟩
    have hcb_D : c_b ∈ DVerts := (hTriBasic τ_b hτ_b).2.2.2.2 (by rw [hset_b]; simp)
    have hw₁_cb : w₁ ≠ c_b := fun h => hw₁_notD (h ▸ hcb_D)
    obtain ⟨m, arc, hlen_arc, hnd_arc, harc0, harc1, harc_end, harc_edges⟩ :=
      zh_two_regular_conn_graph_directed_arc K₁.n lkVerts lkEdges hNodupE hCardSubE
        hConnE hDeg2E c_a hca_lk w₁ hw₁_lk c_b hcb_lk hEdge_caw1 hcab hw₁_cb
    classical
    have hExTet : ∀ (r : ℕ) (hr : r + 1 < arc.length),
        ∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧
          tetFinset t \ e = {arc[r]'(by omega), arc[r + 1]'hr} := by
      intro r hr
      rcases List.mem_map.mp (harc_edges r hr) with ⟨t, ht_filt, hdiff⟩
      simp only [List.mem_filter, decide_eq_true_eq] at ht_filt
      exact ⟨t, ht_filt.1, ht_filt.2, hdiff⟩
    let tetAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n := fun r =>
      if hr : r + 1 < arc.length then Classical.choose (hExTet r hr) else t_a
    have hTetAt_spec : ∀ (r : ℕ) (hr : r + 1 < arc.length),
        tetAt r ∈ K₁.tets ∧ e ⊆ tetFinset (tetAt r) ∧
        tetFinset (tetAt r) \ e = {arc[r]'(by omega), arc[r + 1]'hr} := by
      intro r hr
      simp only [tetAt, hr, ↓reduceDIte]
      exact Classical.choose_spec (hExTet r hr)
    have hTetAt_set : ∀ (r : ℕ) (hr : r + 1 < arc.length),
        tetFinset (tetAt r) = {arc[r]'(by omega), arc[r + 1]'hr} ∪ e := by
      intro r hr
      obtain ⟨_, he_r, hsdiff_r⟩ := hTetAt_spec r hr
      have hun := Finset.sdiff_union_of_subset he_r
      rw [hsdiff_r] at hun
      exact hun.symm
    have hTetAt0 : tetAt 0 = t_a := by
      have hr0 : 0 + 1 < arc.length := by omega
      apply hTetEq (tetAt 0) (hTetAt_spec 0 hr0).1 t_a hta.1
      rw [hTetAt_set 0 hr0, harc0, harc1, ← hta_sdiff_e, Finset.sdiff_union_of_subset he_sub_ta]
    have hArcNotE : ∀ (k : ℕ) (hk : k < arc.length), arc[k]'hk ∉ e := by
      intro k hk
      by_cases hk1 : k + 1 < arc.length
      · have hm_sd : arc[k]'hk ∈ tetFinset (tetAt k) \ e := by
          rw [(hTetAt_spec k hk1).2.2]; simp
        exact (Finset.mem_sdiff.mp hm_sd).2
      · have hk_pos : 0 < k := by omega
        let r := k - 1
        have hr1 : r + 1 < arc.length := by omega
        have hrk : r + 1 = k := by omega
        have hm_sd : arc[r + 1]'hr1 ∈ tetFinset (tetAt r) \ e := by
          rw [(hTetAt_spec r hr1).2.2]; simp
        have hnot := (Finset.mem_sdiff.mp hm_sd).2
        have hget_eq : arc[k]'hk = arc[r + 1]'hr1 := by congr 1; omega
        rwa [hget_eq]
    have hStepAdj : ∀ r : ℕ, r + 1 < m + 2 →
        tetAt r ≠ tetAt (r + 1) ∧
        ZHNonDiskDualStep K₁ DVerts u (tetAt r) (tetAt (r + 1)) := by
      intro r hr2
      have hr0 : r + 1 < arc.length := by omega
      have hr1 : (r + 1) + 1 < arc.length := by omega
      have hne_tet : tetAt r ≠ tetAt (r + 1) := by
        intro heq
        have hsd_eq : ({arc[r]'(by omega), arc[r + 1]'hr0} : Finset (Fin K₁.n)) =
            {arc[r + 1]'hr0, arc[r + 2]'hr1} := by
          rw [← (hTetAt_spec r hr0).2.2, ← (hTetAt_spec (r + 1) hr1).2.2, heq]
        have hmem : arc[r]'(by omega) ∈ ({arc[r + 1]'hr0, arc[r + 2]'hr1} : Finset (Fin K₁.n)) := by
          rw [← hsd_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have hij := (List.Nodup.getElem_inj_iff hnd_arc).mp h1; omega
        · have hij := (List.Nodup.getElem_inj_iff hnd_arc).mp h2; omega
      let z := arc[r + 1]'hr0
      have hz_not_e : z ∉ e := hArcNotE (r + 1) hr0
      have hz_notD : z ∉ DVerts := by
        intro hzD
        let s : Finset (Fin K₁.n) := insert z e
        have hs_card : s.card = 3 := by rw [Finset.card_insert_of_notMem hz_not_e, he_card]
        have hs_subD : s ⊆ DVerts := by
          intro x hx
          simp only [s, e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hs_sub_tr : s ⊆ tetFinset (tetAt r) := by
          rw [hTetAt_set r hr0]
          intro x hx
          simp only [s, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hxe
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hxe
        have hs_simp : K₁.isSimplexOf s := ⟨⟨z, by simp [s]⟩, tetAt r, (hTetAt_spec r hr0).1, hs_sub_tr⟩
        obtain ⟨τ₃, hτ₃, hs_eq⟩ := hFull2D s hs_card hs_subD hs_simp
        rcases hAtMost2 τ₃ hτ₃ (hs_eq ▸ Finset.subset_insert z e) with h3a | h3b
        · have hz_in : z ∈ ({u, v, c_a} : Finset (Fin K₁.n)) := by
            rw [← hset_a, ← h3a, ← hs_eq]; simp [s]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl | hz_ca
          · exact hz_not_e (by simp [e])
          · exact hz_not_e (by simp [e])
          · rw [← harc0] at hz_ca
            have hij := (List.Nodup.getElem_inj_iff hnd_arc).mp hz_ca; omega
        · have hz_in : z ∈ ({u, v, c_b} : Finset (Fin K₁.n)) := by
            rw [← hset_b, ← h3b, ← hs_eq]; simp [s]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl | hz_cb
          · exact hz_not_e (by simp [e])
          · exact hz_not_e (by simp [e])
          · rw [← harc_end] at hz_cb
            have hij := (List.Nodup.getElem_inj_iff hnd_arc).mp hz_cb; omega
      have hf_inter : insert z e ⊆ tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) := by
        apply Finset.subset_inter
        · rw [hTetAt_set r hr0]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hxe
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hxe
        · rw [hTetAt_set (r + 1) hr1]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
          rcases hx with rfl | hxe
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hxe
      have hf_card : (insert z e).card = 3 := by
        rw [Finset.card_insert_of_notMem hz_not_e, he_card]
      have hc_ge : 3 ≤ (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card :=
        hf_card ▸ Finset.card_le_card hf_inter
      have hc_le : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card ≤ 4 := by
        rw [← hTetCard4 (tetAt r) (hTetAt_spec r hr0).1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hc3 : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card = 3 := by
        rcases (by omega : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card = 3 ∨
            (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card = 4) with h3 | h4
        · exact h3
        · exfalso
          have heq_l : tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) = tetFinset (tetAt r) :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hTetCard4 (tetAt r) (hTetAt_spec r hr0).1, h4])
          have heq_r : tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) = tetFinset (tetAt (r + 1)) :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hTetCard4 (tetAt (r + 1)) (hTetAt_spec (r + 1) hr1).1, h4])
          exact hne_tet (hTetEq _ (hTetAt_spec r hr0).1 _ (hTetAt_spec (r + 1) hr1).1
            (heq_l.symm.trans heq_r))
      refine ⟨hne_tet, (hTetAt_spec r hr0).1, (hTetAt_spec (r + 1) hr1).1,
        (hTetAt_spec r hr0).2.1 (by simp [e]),
        (hTetAt_spec (r + 1) hr1).2.1 (by simp [e]), hc3,
        fun hsub => hz_notD (hsub (hf_inter (by simp)))⟩
    have hOrientInv : ∀ (r : ℕ) (hr : r < m + 2),
        let hr1 : r + 1 < arc.length := by omega
        if b then zhTetHasOrientedFace (tetAt r) u v (arc[r + 1]'hr1) = true
        else zhTetHasOrientedFace (tetAt r) u (arc[r + 1]'hr1) v = true := by
      intro r
      induction r with
      | zero =>
        intro _
        dsimp only
        rw [hTetAt0]
        have hu_τa : u ∈ dTriFinset τ_a := by rw [hset_a]; simp
        have hv_τa : v ∈ dTriFinset τ_a := by rw [hset_a]; simp
        have hca_τa : c_a ∈ dTriFinset τ_a := by rw [hset_a]; simp
        have huca : u ≠ c_a := fun h => hca_not_e (by rw [← h]; simp [e])
        have hvca : v ≠ c_a := fun h => hca_not_e (by rw [← h]; simp [e])
        have hEven_a := (hTriDetSign τ_a hτ_a u hu_τa v hv_τa c_a hca_τa huv huca hvca).1.mp hDa
        have hShift_a := hCycShiftEq t_a (hTetCard4 t_a hta.1) u v c_a τ_a.1 τ_a.2.1 τ_a.2.2 hEven_a
        have hFlip_ta := (zh_s4_oriented_face_det_and_flip K₁.n t_a (hTetCard4 t_a hta.1)).2.2
        have hFace_ta := (hSeedFaceIff τ_a hτ_a t_a hta.1 hta.2.1 b).mp hta
        have huw1 : u ≠ w₁ := fun h => hw₁_not_e (by rw [← h]; simp [e])
        have hvw1 : v ≠ w₁ := fun h => hw₁_not_e (by rw [← h]; simp [e])
        have hcaw1 : c_a ≠ w₁ := fun h => hw₁_not_τa (by rw [← h, hset_a]; simp)
        have h1_eq : arc[0 + 1]'(by omega) = w₁ := harc1
        rw [h1_eq]
        cases b with
        | true =>
          simp only [↓reduceIte] at hFace_ta ⊢
          rw [← hFlip_ta u (hta.2.1 hu_τa) v (hta.2.1 hv_τa) c_a (hta.2.1 hca_τa) w₁ hw₁_ta
            huv huca huw1 hvca hvw1 hcaw1, hShift_a.2]
          exact hFace_ta
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hFace_ta ⊢
          rw [hFlip_ta u (hta.2.1 hu_τa) v (hta.2.1 hv_τa) w₁ hw₁_ta c_a (hta.2.1 hca_τa)
            huv huw1 huca hvw1 hvca hcaw1.symm, hShift_a.1]
          exact hFace_ta
      | succ r ih =>
        intro hr_succ
        dsimp only
        have hr_lt : r < m + 2 := Nat.lt_of_succ_lt hr_succ
        have ih_r := ih hr_lt
        dsimp only at ih_r
        obtain ⟨hne_tet, hstep_r⟩ := hStepAdj r hr_succ
        have hr1_len : r + 1 < arc.length := by omega
        have hr2_len : r + 1 + 1 < arc.length := by omega
        let z₁ := arc[r + 1]'hr1_len
        let z₂ := arc[r + 1 + 1]'hr2_len
        have ht_next : tetAt (r + 1) ∈ K₁.tets := hstep_r.2.1
        have hc4_next : (tetFinset (tetAt (r + 1))).card = 4 := hTetCard4 _ ht_next
        obtain ⟨_, hDich_next, hFlip_next⟩ :=
          zh_s4_oriented_face_det_and_flip K₁.n (tetAt (r + 1)) hc4_next
        have hu_next : u ∈ tetFinset (tetAt (r + 1)) := (hTetAt_spec (r + 1) hr2_len).2.1 (by simp [e])
        have hv_next : v ∈ tetFinset (tetAt (r + 1)) := (hTetAt_spec (r + 1) hr2_len).2.1 (by simp [e])
        have hz1_next : z₁ ∈ tetFinset (tetAt (r + 1)) := by
          rw [hTetAt_set (r + 1) hr2_len]; simp [z₁]
        have hz2_next : z₂ ∈ tetFinset (tetAt (r + 1)) := by
          rw [hTetAt_set (r + 1) hr2_len]; simp [z₂]
        have hz1_not_e : z₁ ∉ e := hArcNotE (r + 1) hr1_len
        have hz2_not_e : z₂ ∉ e := hArcNotE (r + 1 + 1) hr2_len
        have huz1 : u ≠ z₁ := fun h => hz1_not_e (by rw [← h]; simp [e])
        have hvz1 : v ≠ z₁ := fun h => hz1_not_e (by rw [← h]; simp [e])
        have huz2 : u ≠ z₂ := fun h => hz2_not_e (by rw [← h]; simp [e])
        have hvz2 : v ≠ z₂ := fun h => hz2_not_e (by rw [← h]; simp [e])
        have hz12 : z₁ ≠ z₂ := fun h => by
          have hij := (List.Nodup.getElem_inj_iff hnd_arc).mp h; omega
        cases b with
        | true =>
          simp only [↓reduceIte] at ih_r ⊢
          have hNotNext : ¬ zhTetHasOrientedFace (tetAt (r + 1)) u v z₁ = true :=
            fun h2 => hFaceCancel (tetAt r) hstep_r.1 (tetAt (r + 1)) ht_next hne_tet u v z₁ ⟨ih_r, h2⟩
          have hRevNext : zhTetHasOrientedFace (tetAt (r + 1)) u z₁ v = true := by
            rcases hDich_next u hu_next v hv_next z₁ hz1_next z₂ hz2_next
                huv huz1 huz2 hvz1 hvz2 hz12 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
            · exact h1
            · exact False.elim (hNotNext h2)
          rw [← hFlip_next u hu_next v hv_next z₁ hz1_next z₂ hz2_next
            huv huz1 huz2 hvz1 hvz2 hz12]
          exact hRevNext
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ih_r ⊢
          have hNotNext : ¬ zhTetHasOrientedFace (tetAt (r + 1)) u z₁ v = true :=
            fun h2 => hFaceCancel (tetAt r) hstep_r.1 (tetAt (r + 1)) ht_next hne_tet u z₁ v ⟨ih_r, h2⟩
          have hRevNext : zhTetHasOrientedFace (tetAt (r + 1)) u v z₁ = true := by
            rcases hDich_next u hu_next v hv_next z₁ hz1_next z₂ hz2_next
                huv huz1 huz2 hvz1 hvz2 hz12 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
            · exact False.elim (hNotNext h1)
            · exact h2
          rw [hFlip_next u hu_next v hv_next z₂ hz2_next z₁ hz1_next
            huv huz2 huz1 hvz2 hvz1 hz12.symm]
          exact hRevNext
    have hEnd_lt : m + 1 < m + 2 := by omega
    have hEndFace := hOrientInv (m + 1) hEnd_lt
    dsimp only at hEndFace
    have hm2_eq : arc[m + 1 + 1]'(by omega) = c_b := harc_end
    rw [hm2_eq] at hEndFace
    have hm2_len : (m + 1) + 1 < arc.length := by omega
    have ht_last_mem : tetAt (m + 1) ∈ K₁.tets := (hTetAt_spec (m + 1) hm2_len).1
    have hsub_last_b : dTriFinset τ_b ⊆ tetFinset (tetAt (m + 1)) := by
      rw [hset_b, hTetAt_set (m + 1) hm2_len]
      have h_cb : arc[m + 1 + 1]'hm2_len = c_b := harc_end
      rw [h_cb]
      intro x hx
      simp only [e, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr rfl)
    have hu_τb : u ∈ dTriFinset τ_b := by rw [hset_b]; simp
    have hv_τb : v ∈ dTriFinset τ_b := by rw [hset_b]; simp
    have hcb_τb : c_b ∈ dTriFinset τ_b := by rw [hset_b]; simp
    have hucb : u ≠ c_b := fun h => hcb_not_e (by rw [← h]; simp [e])
    have hvcb : v ≠ c_b := fun h => hcb_not_e (by rw [← h]; simp [e])
    have hOdd_b := (hTriDetSign τ_b hτ_b u hu_τb v hv_τb c_b hcb_τb huv hucb hvcb).2.mp hDb
    have hShift_b := hCycShiftEq (tetAt (m + 1)) (hTetCard4 _ ht_last_mem)
      u v c_b τ_b.1 τ_b.2.2 τ_b.2.1 hOdd_b
    have hLastSeed : IsZHDiskSeedTet K₁ DVerts τ_b b (tetAt (m + 1)) := by
      apply (hSeedFaceIff τ_b hτ_b (tetAt (m + 1)) ht_last_mem hsub_last_b b).mpr
      cases b with
      | true =>
        simp only [↓reduceIte] at hEndFace ⊢
        rwa [← hShift_b.1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEndFace ⊢
        rwa [← hShift_b.2]
    have hTetAtLast : tetAt (m + 1) = t_b :=
      hUniqSeed τ_b hτ_b b (tetAt (m + 1)) t_b hLastSeed htb
    have hChain : ∀ k : ℕ, k ≤ m + 1 →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (tetAt 0) (tetAt k) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).tail (hStepAdj k (by omega)).2
    rw [← hTetAt0, ← hTetAtLast]
    exact hChain (m + 1) le_rfl
  refine ⟨hSeedExUniq, hSeedDichot, ?_, ?_, ?_⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv huv hsub1 hsub2 b t₁ t₂ ht₁ ht₂
    by_cases hEqSet : dTriFinset τ₁ = dTriFinset τ₂
    · have hdet2 : 0 < det2D (qPos τ₂.2.1 - qPos τ₂.1) (qPos τ₂.2.2 - qPos τ₂.1) :=
        hSqTri.1 (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2) (List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩)
      obtain ⟨h2_12, h2_13, h2_23, _, _⟩ := hTriBasic τ₂ hτ₂
      have ha1 : τ₂.1 ∈ dTriFinset τ₁ := by rw [hEqSet]; simp [dTriFinset]
      have hb1 : τ₂.2.1 ∈ dTriFinset τ₁ := by rw [hEqSet]; simp [dTriFinset]
      have hc1 : τ₂.2.2 ∈ dTriFinset τ₁ := by rw [hEqSet]; simp [dTriFinset]
      have hEven := (hTriDetSign τ₁ hτ₁ τ₂.1 ha1 τ₂.2.1 hb1 τ₂.2.2 hc1 h2_12 h2_13 h2_23).1.mp hdet2
      have hShift := hCycShiftEq t₂ (hTetCard4 t₂ ht₂.1)
        τ₂.1 τ₂.2.1 τ₂.2.2 τ₁.1 τ₁.2.1 τ₁.2.2 hEven
      have hsub_t2_1 : dTriFinset τ₁ ⊆ tetFinset t₂ := hEqSet ▸ ht₂.2.1
      have hFace2 := (hSeedFaceIff τ₂ hτ₂ t₂ ht₂.1 ht₂.2.1 b).mp ht₂
      have ht2_seed1 : IsZHDiskSeedTet K₁ DVerts τ₁ b t₂ := by
        apply (hSeedFaceIff τ₁ hτ₁ t₂ ht₂.1 hsub_t2_1 b).mpr
        cases b with
        | true => simp only [↓reduceIte] at hFace2 ⊢; rwa [← hShift.2]
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hFace2 ⊢; rwa [← hShift.1]
      rw [hUniqSeed τ₁ hτ₁ b t₁ t₂ ht₁ ht2_seed1]
    · have hc1_card : (dTriFinset τ₁ \ {u, v}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub1
        rw [(hTriBasic τ₁ hτ₁).2.2.2.1, Finset.card_pair huv] at hadd; omega
      have hc2_card : (dTriFinset τ₂ \ {u, v}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub2
        rw [(hTriBasic τ₂ hτ₂).2.2.2.1, Finset.card_pair huv] at hadd; omega
      obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hc1_card
      obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hc2_card
      have hset1 : dTriFinset τ₁ = {u, v, c₁} := by
        have hun := Finset.sdiff_union_of_subset hsub1
        rw [hc₁_eq] at hun; rw [← hun]; ext x; simp; tauto
      have hset2 : dTriFinset τ₂ = {u, v, c₂} := by
        have hun := Finset.sdiff_union_of_subset hsub2
        rw [hc₂_eq] at hun; rw [← hun]; ext x; simp; tauto
      have hc12 : c₁ ≠ c₂ := fun h => hEqSet (by rw [hset1, hset2, h])
      have hProd := (hShared2D τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12 hset1 hset2).1
      rcases lt_trichotomy (det2D (qPos v - qPos u) (qPos c₁ - qPos u)) 0 with hNeg1 | hZero1 | hPos1
      · have hPos2 : 0 < det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by nlinarith
        exact hPathSymm (hSpokeDir τ₂ hτ₂ τ₁ hτ₁ u hu v hv c₂ c₁ huv hc12.symm
          hset2 hset1 hPos2 hNeg1 b t₂ t₁ ht₂ ht₁)
      · rw [hZero1, zero_mul] at hProd; exact False.elim (lt_irrefl 0 hProd)
      · have hNeg2 : det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 := by nlinarith
        exact hSpokeDir τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc12
          hset1 hset2 hPos1 hNeg2 b t₁ t₂ ht₁ ht₂
  · intro t ht u hu v hv huv hut hvt
    obtain ⟨τ, hτ, t_seed, ht_seed, he_sub, hsub_seed, hpu, hpv⟩ :=
      hReachEdge t ht u hu v hv huv hut hvt
    rcases hSeedDichot τ hτ t_seed ht_seed hsub_seed with hT | hF
    · exact ⟨τ, hτ, true, t_seed, he_sub, hT, hpu, hpv⟩
    · exact ⟨τ, hτ, false, t_seed, he_sub, hF, hpu, hpv⟩
  · intro u hu t ht hut
    obtain ⟨τ, hτ, hu_τ, t_seed, ht_seed, hsub_seed, hpu⟩ :=
      hReachVert u hu t ht hut
    rcases hSeedDichot τ hτ t_seed ht_seed hsub_seed with hT | hF
    · exact ⟨τ, hτ, hu_τ, true, t_seed, hT, hpu⟩
    · exact ⟨τ, hτ, hu_τ, false, t_seed, hF, hpu⟩


theorem zh_tie_broken_seed_puncture_and_collar_3d : ∀ (ρ : ℝ) (V₀ V₁ V₂ : R3),
      0 < ρ →
      det3Vec V₀ V₁ V₂ ≠ 0 →
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        ρ < cubeNorm3 (α₀ • V₀ + α₁ • V₁ + α₂ • V₂)) →
      ∃ (q_c : R3) (i₀ : Fin 3) (σ₀ η : ℝ),
        (σ₀ = 1 ∨ σ₀ = -1) ∧
        q_c ∈ plCubeBdry ρ ∧
        q_c i₀ = σ₀ * ρ ∧
        0 < η ∧
        (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
        (∀ q ∈ cubeFacePatchOpen ρ i₀ σ₀ q_c η,
          ∃ μ₀ μ₁ μ₂ : ℝ, 1 / 4 < μ₀ ∧ 1 / 4 < μ₁ ∧ 1 / 4 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            cubeSphereProj ρ (μ₀ • V₀ + μ₁ • V₁ + μ₂ • V₂) = q) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
          cubeSphereProj ρ (α₀ • V₀ + α₁ • V₁ + α₂ • V₂) ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) :=
by
  intro ρ V₀ V₁ V₂ hρ hD_raw hNorm
  have hAdd_coord : ∀ (x y : R3) (k : Fin 3), (x + y) k = x k + y k := fun _ _ _ => rfl
  have hSub_coord : ∀ (x y : R3) (k : Fin 3), (x - y) k = x k - y k := fun _ _ _ => rfl
  have hSmul_coord : ∀ (c : ℝ) (x : R3) (k : Fin 3), (c • x) k = c * x k := fun _ _ _ => rfl
  have hExtR3 : ∀ {x y : R3}, (∀ k : Fin 3, x k = y k) → x = y := fun h => PiLp.ext h

  
  have hClosed_iff : ∀ (r : ℝ) (z : R3), z ∈ closedCube3 r ↔ cubeNorm3 z ≤ r := by
    intro r z
    change (∀ i : Fin 3, |z i| ≤ r) ↔ max (max (|z 0|) (|z 1|)) (|z 2|) ≤ r
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro hle i
      fin_cases i
      · exact le_trans (le_max_left (|z 0|) (|z 1|)) (le_trans (le_max_left _ (|z 2|)) hle)
      · exact le_trans (le_max_right (|z 0|) (|z 1|)) (le_trans (le_max_left _ (|z 2|)) hle)
      · exact le_trans (le_max_right (max (|z 0|) (|z 1|)) (|z 2|)) hle
  have hOpen_iff : ∀ (r : ℝ) (z : R3), z ∈ openCube3 r ↔ cubeNorm3 z < r := by
    intro r z
    change (∀ i : Fin 3, |z i| < r) ↔ max (max (|z 0|) (|z 1|)) (|z 2|) < r
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro hlt i
      fin_cases i
      · exact lt_of_le_of_lt (le_max_left (|z 0|) (|z 1|)) (lt_of_le_of_lt (le_max_left _ (|z 2|)) hlt)
      · exact lt_of_le_of_lt (le_max_right (|z 0|) (|z 1|)) (lt_of_le_of_lt (le_max_left _ (|z 2|)) hlt)
      · exact lt_of_le_of_lt (le_max_right (max (|z 0|) (|z 1|)) (|z 2|)) hlt
  have hBdry_iff : ∀ (r : ℝ) (z : R3), z ∈ plCubeBdry r ↔ cubeNorm3 z = r := by
    intro r z
    change (z ∈ closedCube3 r ∧ z ∉ openCube3 r) ↔ cubeNorm3 z = r
    rw [hClosed_iff, hOpen_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hCubeNorm_smul : ∀ (c : ℝ) (z : R3), 0 ≤ c → cubeNorm3 (c • z) = c * cubeNorm3 z := by
    intro c z hc
    dsimp only [cubeNorm3]
    simp only [hSmul_coord, abs_mul, abs_of_nonneg hc]
    rw [← mul_max_of_nonneg (|z 0|) (|z 1|) hc, ← mul_max_of_nonneg _ (|z 2|) hc]
  have hProj_bdry : ∀ (z : R3), 0 < cubeNorm3 z → cubeSphereProj ρ z ∈ plCubeBdry ρ := by
    intro z hz
    rw [hBdry_iff]
    dsimp only [cubeSphereProj]
    have hdiv_nonneg : 0 ≤ ρ / cubeNorm3 z := div_nonneg (le_of_lt hρ) (le_of_lt hz)
    rw [hCubeNorm_smul _ _ hdiv_nonneg, div_mul_cancel₀ ρ (ne_of_gt hz)]

  
  set D : ℝ := det3Vec V₀ V₁ V₂
  have hD : D ≠ 0 := hD_raw
  let L₀ : R3 → ℝ := fun x => det3Vec x V₁ V₂ / D
  let L₁ : R3 → ℝ := fun x => det3Vec V₀ x V₂ / D
  let L₂ : R3 → ℝ := fun x => det3Vec V₀ V₁ x / D
  have hCramer_poly : ∀ (x : R3) (k : Fin 3),
      det3Vec x V₁ V₂ * V₀ k + det3Vec V₀ x V₂ * V₁ k + det3Vec V₀ V₁ x * V₂ k = D * x k := by
    intro x k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      dsimp only [D, det3Vec] <;> ring
  have hCramer_rec : ∀ x : R3, L₀ x • V₀ + L₁ x • V₁ + L₂ x • V₂ = x := by
    intro x
    apply hExtR3
    intro k
    simp only [hAdd_coord, hSmul_coord]
    have hfrac : L₀ x * V₀ k + L₁ x * V₁ k + L₂ x * V₂ k =
        (det3Vec x V₁ V₂ * V₀ k + det3Vec V₀ x V₂ * V₁ k + det3Vec V₀ V₁ x * V₂ k) / D := by
      dsimp only [L₀, L₁, L₂]
      ring
    rw [hfrac, hCramer_poly x k, mul_div_cancel_left₀ (x k) hD]
  have hL0_comb : ∀ c₀ c₁ c₂ : ℝ, L₀ (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) = c₀ := by
    intro c₀ c₁ c₂
    have hdet : det3Vec (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) V₁ V₂ = c₀ * D := by
      dsimp only [D, det3Vec]
      simp only [hAdd_coord, hSmul_coord]
      ring
    dsimp only [L₀]
    rw [hdet, mul_div_cancel_right₀ c₀ hD]
  have hL1_comb : ∀ c₀ c₁ c₂ : ℝ, L₁ (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) = c₁ := by
    intro c₀ c₁ c₂
    have hdet : det3Vec V₀ (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) V₂ = c₁ * D := by
      dsimp only [D, det3Vec]
      simp only [hAdd_coord, hSmul_coord]
      ring
    dsimp only [L₁]
    rw [hdet, mul_div_cancel_right₀ c₁ hD]
  have hL2_comb : ∀ c₀ c₁ c₂ : ℝ, L₂ (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) = c₂ := by
    intro c₀ c₁ c₂
    have hdet : det3Vec V₀ V₁ (c₀ • V₀ + c₁ • V₁ + c₂ • V₂) = c₂ * D := by
      dsimp only [D, det3Vec]
      simp only [hAdd_coord, hSmul_coord]
      ring
    dsimp only [L₂]
    rw [hdet, mul_div_cancel_right₀ c₂ hD]
  have hL0_sub : ∀ x y : R3, L₀ x - L₀ y = L₀ (x - y) := by
    intro x y
    have hdet : det3Vec (x - y) V₁ V₂ = det3Vec x V₁ V₂ - det3Vec y V₁ V₂ := by
      dsimp only [det3Vec]; simp only [hSub_coord]; ring
    dsimp only [L₀]; rw [hdet]; ring
  have hL1_sub : ∀ x y : R3, L₁ x - L₁ y = L₁ (x - y) := by
    intro x y
    have hdet : det3Vec V₀ (x - y) V₂ = det3Vec V₀ x V₂ - det3Vec V₀ y V₂ := by
      dsimp only [det3Vec]; simp only [hSub_coord]; ring
    dsimp only [L₁]; rw [hdet]; ring
  have hL2_sub : ∀ x y : R3, L₂ x - L₂ y = L₂ (x - y) := by
    intro x y
    have hdet : det3Vec V₀ V₁ (x - y) = det3Vec V₀ V₁ x - det3Vec V₀ V₁ y := by
      dsimp only [det3Vec]; simp only [hSub_coord]; ring
    dsimp only [L₂]; rw [hdet]; ring
  have hL0_lin3 : ∀ (a₀ a₁ a₂ : ℝ) (x₀ x₁ x₂ : R3),
      L₀ (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) = a₀ * L₀ x₀ + a₁ * L₀ x₁ + a₂ * L₀ x₂ := by
    intro a₀ a₁ a₂ x₀ x₁ x₂
    have hdet : det3Vec (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) V₁ V₂ =
        a₀ * det3Vec x₀ V₁ V₂ + a₁ * det3Vec x₁ V₁ V₂ + a₂ * det3Vec x₂ V₁ V₂ := by
      dsimp only [det3Vec]; simp only [hAdd_coord, hSmul_coord]; ring
    dsimp only [L₀]; rw [hdet]; ring
  have hL1_lin3 : ∀ (a₀ a₁ a₂ : ℝ) (x₀ x₁ x₂ : R3),
      L₁ (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) = a₀ * L₁ x₀ + a₁ * L₁ x₁ + a₂ * L₁ x₂ := by
    intro a₀ a₁ a₂ x₀ x₁ x₂
    have hdet : det3Vec V₀ (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) V₂ =
        a₀ * det3Vec V₀ x₀ V₂ + a₁ * det3Vec V₀ x₁ V₂ + a₂ * det3Vec V₀ x₂ V₂ := by
      dsimp only [det3Vec]; simp only [hAdd_coord, hSmul_coord]; ring
    dsimp only [L₁]; rw [hdet]; ring
  have hL2_lin3 : ∀ (a₀ a₁ a₂ : ℝ) (x₀ x₁ x₂ : R3),
      L₂ (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) = a₀ * L₂ x₀ + a₁ * L₂ x₁ + a₂ * L₂ x₂ := by
    intro a₀ a₁ a₂ x₀ x₁ x₂
    have hdet : det3Vec V₀ V₁ (a₀ • x₀ + a₁ • x₁ + a₂ • x₂) =
        a₀ * det3Vec V₀ V₁ x₀ + a₁ * det3Vec V₀ V₁ x₁ + a₂ * det3Vec V₀ V₁ x₂ := by
      dsimp only [det3Vec]; simp only [hAdd_coord, hSmul_coord]; ring
    dsimp only [L₂]; rw [hdet]; ring

  
  let V_cen : R3 := (1 / 3 : ℝ) • V₀ + (1 / 3 : ℝ) • V₁ + (1 / 3 : ℝ) • V₂
  have hVcen_gt : ρ < cubeNorm3 V_cen :=
    hNorm (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let i₀ : Fin 3 :=
    if |V_cen 1| ≤ |V_cen 0| ∧ |V_cen 2| ≤ |V_cen 0| then 0
    else if |V_cen 2| ≤ |V_cen 1| then 1
    else 2
  have hi₀_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by
    dsimp only [i₀]
    split_ifs <;> simp
  have hVcen_dom : ∀ j : Fin 3, |V_cen j| ≤ |V_cen i₀| := by
    intro j
    dsimp only [i₀]
    split_ifs with h0 h1
    · fin_cases j
      · exact le_rfl
      · exact h0.1
      · exact h0.2
    · have h01 : |V_cen 0| < |V_cen 1| :=
        lt_of_not_ge (fun hle => h0 ⟨hle, le_trans h1 hle⟩)
      fin_cases j
      · exact le_of_lt h01
      · exact le_rfl
      · exact h1
    · have h12 : |V_cen 1| < |V_cen 2| := lt_of_not_ge h1
      have h02 : |V_cen 0| < |V_cen 2| :=
        lt_of_not_ge (fun hle => h0 ⟨le_trans (le_of_lt h12) hle, hle⟩)
      fin_cases j
      · exact le_of_lt h02
      · exact le_of_lt h12
      · exact le_rfl
  have hVcen_norm : |V_cen i₀| = cubeNorm3 V_cen := by
    apply le_antisymm
    · dsimp only [cubeNorm3]
      rcases hi₀_cases with hi | hi | hi <;> rw [hi]
      · exact le_trans (le_max_left (|V_cen 0|) (|V_cen 1|)) (le_max_left _ (|V_cen 2|))
      · exact le_trans (le_max_right (|V_cen 0|) (|V_cen 1|)) (le_max_left _ (|V_cen 2|))
      · exact le_max_right (max (|V_cen 0|) (|V_cen 1|)) (|V_cen 2|)
    · exact max_le (max_le (hVcen_dom 0) (hVcen_dom 1)) (hVcen_dom 2)
  have hVcen_i0_pos : 0 < |V_cen i₀| := by linarith [hρ, hVcen_gt, hVcen_norm]
  let σ₀ : ℝ := if 0 ≤ V_cen i₀ then 1 else -1
  have hσ₀_cases : σ₀ = 1 ∨ σ₀ = -1 := by
    dsimp only [σ₀]; split_ifs <;> simp
  have hσ₀_sq : σ₀ * σ₀ = 1 := by
    rcases hσ₀_cases with h | h <;> rw [h] <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by
    rcases hσ₀_cases with h | h <;> rw [h] <;> norm_num
  have hσ₀_mul : σ₀ * V_cen i₀ = |V_cen i₀| := by
    dsimp only [σ₀]
    split_ifs with hpos
    · rw [one_mul, abs_of_nonneg hpos]
    · rw [abs_of_neg (lt_of_not_ge hpos)]; ring

  
  let e_dir : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i₀ then σ₀ else 0)
  let β₀ : ℝ := L₀ e_dir
  let β₁ : ℝ := L₁ e_dir
  let β₂ : ℝ := L₂ e_dir
  have hβ_rec : β₀ • V₀ + β₁ • V₁ + β₂ • V₂ = e_dir := hCramer_rec e_dir
  let B_abs : ℝ := 1 + |β₀| + |β₁| + |β₂|
  have hB_pos : 0 < B_abs := by
    dsimp only [B_abs]
    linarith [abs_nonneg β₀, abs_nonneg β₁, abs_nonneg β₂]
  let t : ℝ := 1 / (48 * B_abs)
  have ht_pos : 0 < t := div_pos one_pos (by linarith)
  have htB : t * B_abs = 1 / 48 := by
    dsimp only [t]
    field_simp [ne_of_gt hB_pos]
  have htβ0_abs : |t * β₀| < 1 / 48 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have hlt : |β₀| < B_abs := by dsimp only [B_abs]; linarith [abs_nonneg β₁, abs_nonneg β₂]
    calc t * |β₀| < t * B_abs := mul_lt_mul_of_pos_left hlt ht_pos
      _ = 1 / 48 := htB
  have htβ1_abs : |t * β₁| < 1 / 48 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have hlt : |β₁| < B_abs := by dsimp only [B_abs]; linarith [abs_nonneg β₀, abs_nonneg β₂]
    calc t * |β₁| < t * B_abs := mul_lt_mul_of_pos_left hlt ht_pos
      _ = 1 / 48 := htB
  have htβ2_abs : |t * β₂| < 1 / 48 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have hlt : |β₂| < B_abs := by dsimp only [B_abs]; linarith [abs_nonneg β₀, abs_nonneg β₁]
    calc t * |β₂| < t * B_abs := mul_lt_mul_of_pos_left hlt ht_pos
      _ = 1 / 48 := htB
  have htβ_sum_abs : |t * (β₀ + β₁ + β₂)| < 1 / 48 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have htri : |β₀ + β₁ + β₂| ≤ |β₀| + |β₁| + |β₂| := abs_add_three β₀ β₁ β₂
    have hlt : |β₀ + β₁ + β₂| < B_abs := by dsimp only [B_abs]; linarith
    calc t * |β₀ + β₁ + β₂| < t * B_abs := mul_lt_mul_of_pos_left hlt ht_pos
      _ = 1 / 48 := htB
  let S : ℝ := 1 + t * (β₀ + β₁ + β₂)
  have hS_lo : 47 / 48 < S := by
    dsimp only [S]; linarith [(abs_lt.mp htβ_sum_abs).1]
  have hS_hi : S < 49 / 48 := by
    dsimp only [S]; linarith [(abs_lt.mp htβ_sum_abs).2]
  have hS_pos : 0 < S := by linarith
  let lam0 : ℝ := (1 / 3 + t * β₀) / S
  let lam1 : ℝ := (1 / 3 + t * β₁) / S
  let lam2 : ℝ := (1 / 3 + t * β₂) / S
  have hlam_sum : lam0 + lam1 + lam2 = 1 := by
    have hnum : (1 / 3 + t * β₀) + (1 / 3 + t * β₁) + (1 / 3 + t * β₂) = S := by
      dsimp only [S]; ring
    dsimp only [lam0, lam1, lam2]
    rw [← add_div, ← add_div, hnum, div_self (ne_of_gt hS_pos)]
  have hlam0_gt : 15 / 49 < lam0 := by
    dsimp only [lam0]
    rw [lt_div_iff₀ hS_pos]
    linarith [(abs_lt.mp htβ0_abs).1, hS_hi]
  have hlam1_gt : 15 / 49 < lam1 := by
    dsimp only [lam1]
    rw [lt_div_iff₀ hS_pos]
    linarith [(abs_lt.mp htβ1_abs).1, hS_hi]
  have hlam2_gt : 15 / 49 < lam2 := by
    dsimp only [lam2]
    rw [lt_div_iff₀ hS_pos]
    linarith [(abs_lt.mp htβ2_abs).1, hS_hi]
  let V_star : R3 := lam0 • V₀ + lam1 • V₁ + lam2 • V₂
  have hVstar_coord : ∀ k : Fin 3, V_star k = (V_cen k + t * e_dir k) / S := by
    intro k
    have hedir_k : β₀ * V₀ k + β₁ * V₁ k + β₂ * V₂ k = e_dir k := by
      have hk := congr_arg (fun x : R3 => x k) hβ_rec
      simpa only [hAdd_coord, hSmul_coord] using hk
    dsimp only [V_star, V_cen, lam0, lam1, lam2]
    simp only [hAdd_coord, hSmul_coord]
    calc ((1 / 3 + t * β₀) / S) * V₀ k + ((1 / 3 + t * β₁) / S) * V₁ k +
          ((1 / 3 + t * β₂) / S) * V₂ k
        = ((1 / 3 * V₀ k + 1 / 3 * V₁ k + 1 / 3 * V₂ k) +
            t * (β₀ * V₀ k + β₁ * V₁ k + β₂ * V₂ k)) / S := by ring
      _ = (1 / 3 * V₀ k + 1 / 3 * V₁ k + 1 / 3 * V₂ k + t * e_dir k) / S := by rw [hedir_k]
  have hσ_Vstar_i0 : σ₀ * V_star i₀ = (|V_cen i₀| + t) / S := by
    rw [hVstar_coord i₀]
    have he_i0 : e_dir i₀ = σ₀ := by
      dsimp only [e_dir]; simp
    rw [he_i0]
    calc σ₀ * ((V_cen i₀ + t * σ₀) / S)
        = (σ₀ * V_cen i₀ + t * (σ₀ * σ₀)) / S := by ring
      _ = (|V_cen i₀| + t) / S := by rw [hσ₀_mul, hσ₀_sq]; ring
  have hσ_Vstar_pos : 0 < σ₀ * V_star i₀ := by
    rw [hσ_Vstar_i0]
    exact div_pos (by linarith [hVcen_i0_pos, ht_pos]) hS_pos
  have hVstar_i0_abs : |V_star i₀| = (|V_cen i₀| + t) / S := by
    calc |V_star i₀| = 1 * |V_star i₀| := (one_mul _).symm
      _ = |σ₀| * |V_star i₀| := by rw [hσ₀_abs]
      _ = |σ₀ * V_star i₀| := (abs_mul σ₀ (V_star i₀)).symm
      _ = σ₀ * V_star i₀ := abs_of_pos hσ_Vstar_pos
      _ = (|V_cen i₀| + t) / S := hσ_Vstar_i0
  have hVstar_i0_pos : 0 < |V_star i₀| := by
    rw [hVstar_i0_abs]; exact div_pos (by linarith [hVcen_i0_pos, ht_pos]) hS_pos
  have hVstar_i0_eq : V_star i₀ = σ₀ * |V_star i₀| := by
    calc V_star i₀ = (σ₀ * σ₀) * V_star i₀ := by rw [hσ₀_sq, one_mul]
      _ = σ₀ * (σ₀ * V_star i₀) := by ring
      _ = σ₀ * |V_star i₀| := by rw [hσ_Vstar_i0, ← hVstar_i0_abs]
  have hVstar_off : ∀ j : Fin 3, j ≠ i₀ → |V_star j| < |V_star i₀| := by
    intro j hj
    rw [hVstar_coord j, hVstar_i0_abs]
    have he_j : e_dir j = 0 := by
      dsimp only [e_dir]; simp [hj]
    rw [he_j, mul_zero, add_zero, abs_div, abs_of_pos hS_pos]
    rw [div_lt_div_iff_of_pos_right hS_pos]
    linarith [hVcen_dom j, ht_pos]
  have hVstar_norm : cubeNorm3 V_star = |V_star i₀| := by
    have hdom : ∀ k : Fin 3, |V_star k| ≤ |V_star i₀| := by
      intro k
      by_cases hk : k = i₀
      · rw [hk]
      · exact le_of_lt (hVstar_off k hk)
    apply le_antisymm
    · exact max_le (max_le (hdom 0) (hdom 1)) (hdom 2)
    · dsimp only [cubeNorm3]
      rcases hi₀_cases with hi | hi | hi <;> rw [hi]
      · exact le_trans (le_max_left (|V_star 0|) (|V_star 1|)) (le_max_left _ (|V_star 2|))
      · exact le_trans (le_max_right (|V_star 0|) (|V_star 1|)) (le_max_left _ (|V_star 2|))
      · exact le_max_right (max (|V_star 0|) (|V_star 1|)) (|V_star 2|)
  have hVstar_norm_pos : 0 < cubeNorm3 V_star := by rwa [hVstar_norm]
  let c_star : ℝ := ρ / cubeNorm3 V_star
  have hc_star_pos : 0 < c_star := div_pos hρ hVstar_norm_pos
  let q_c : R3 := cubeSphereProj ρ V_star
  have hqc_eq : q_c = c_star • V_star := rfl
  have hqc_bdry : q_c ∈ plCubeBdry ρ := hProj_bdry V_star hVstar_norm_pos
  have hqc_i0 : q_c i₀ = σ₀ * ρ := by
    rw [hqc_eq, hSmul_coord, hVstar_i0_eq]
    dsimp only [c_star]
    rw [hVstar_norm]
    field_simp [ne_of_gt hVstar_i0_pos]
  have hqc_off : ∀ j : Fin 3, j ≠ i₀ → |q_c j| < ρ := by
    intro j hj
    rw [hqc_eq, hSmul_coord, abs_mul, abs_of_pos hc_star_pos]
    dsimp only [c_star]
    rw [hVstar_norm]
    calc (ρ / |V_star i₀|) * |V_star j|
        < (ρ / |V_star i₀|) * |V_star i₀| :=
          mul_lt_mul_of_pos_left (hVstar_off j hj) (div_pos hρ hVstar_i0_pos)
      _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hVstar_i0_pos)
  have hqc_comb : q_c = (c_star * lam0) • V₀ + (c_star * lam1) • V₁ + (c_star * lam2) • V₂ := by
    dsimp only [q_c, cubeSphereProj, c_star, V_star]
    rw [smul_add, smul_add, mul_smul, mul_smul, mul_smul]
  have hL0_qc : L₀ q_c = c_star * lam0 := by rw [hqc_comb, hL0_comb]
  have hL1_qc : L₁ q_c = c_star * lam1 := by rw [hqc_comb, hL1_comb]
  have hL2_qc : L₂ q_c = c_star * lam2 := by rw [hqc_comb, hL2_comb]
  have hL0_qc_gt : 20 / 68 * c_star < L₀ q_c := by
    rw [hL0_qc]; nlinarith [hc_star_pos, hlam0_gt]
  have hL1_qc_gt : 20 / 68 * c_star < L₁ q_c := by
    rw [hL1_qc]; nlinarith [hc_star_pos, hlam1_gt]
  have hL2_qc_gt : 20 / 68 * c_star < L₂ q_c := by
    rw [hL2_qc]; nlinarith [hc_star_pos, hlam2_gt]
  have hL_qc_sum : L₀ q_c + L₁ q_c + L₂ q_c = c_star := by
    rw [hL0_qc, hL1_qc, hL2_qc]
    calc c_star * lam0 + c_star * lam1 + c_star * lam2
        = c_star * (lam0 + lam1 + lam2) := by ring
      _ = c_star * 1 := by rw [hlam_sum]
      _ = c_star := mul_one c_star

  
  let δ_face : ℝ :=
    if i₀ = 0 then min (ρ - |q_c 1|) (ρ - |q_c 2|)
    else if i₀ = 1 then min (ρ - |q_c 0|) (ρ - |q_c 2|)
    else min (ρ - |q_c 0|) (ρ - |q_c 1|)
  have hδ_pos : 0 < δ_face := by
    dsimp only [δ_face]
    rcases hi₀_cases with hi | hi | hi <;> rw [hi]
    · simp only [↓reduceIte]
      exact lt_min (by linarith [hqc_off 1 (hi.symm ▸ by decide)])
                   (by linarith [hqc_off 2 (hi.symm ▸ by decide)])
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      exact lt_min (by linarith [hqc_off 0 (hi.symm ▸ by decide)])
                   (by linarith [hqc_off 2 (hi.symm ▸ by decide)])
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h20, h21, ↓reduceIte]
      exact lt_min (by linarith [hqc_off 0 (hi.symm ▸ by decide)])
                   (by linarith [hqc_off 1 (hi.symm ▸ by decide)])
  have hδ_le : ∀ j : Fin 3, j ≠ i₀ → δ_face ≤ ρ - |q_c j| := by
    intro j hj
    dsimp only [δ_face]
    rcases hi₀_cases with hi | hi | hi
    · rw [hi] at hj ⊢
      simp only [↓reduceIte]
      fin_cases j
      · exact absurd rfl hj
      · exact min_le_left _ _
      · exact min_le_right _ _
    · rw [hi] at hj ⊢
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      fin_cases j
      · exact min_le_left _ _
      · exact absurd rfl hj
      · exact min_le_right _ _
    · rw [hi] at hj ⊢
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h20, h21, ↓reduceIte]
      fin_cases j
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact absurd rfl hj

  let e₀ : R3 := WithLp.toLp 2 (fun k : Fin 3 => if k = 0 then 1 else 0)
  let e₁ : R3 := WithLp.toLp 2 (fun k : Fin 3 => if k = 1 then 1 else 0)
  let e₂ : R3 := WithLp.toLp 2 (fun k : Fin 3 => if k = 2 then 1 else 0)
  have hStd_decomp : ∀ z : R3, z = z 0 • e₀ + z 1 • e₁ + z 2 • e₂ := by
    intro z
    apply hExtR3
    intro k
    simp only [e₀, e₁, e₂, hAdd_coord, hSmul_coord]
    fin_cases k <;> simp
  let S_L0 : ℝ := |L₀ e₀| + |L₀ e₁| + |L₀ e₂|
  let S_L1 : ℝ := |L₁ e₀| + |L₁ e₁| + |L₁ e₂|
  let S_L2 : ℝ := |L₂ e₀| + |L₂ e₁| + |L₂ e₂|
  let M_L : ℝ := 1 + S_L0 + S_L1 + S_L2
  have hSL0_nonneg : 0 ≤ S_L0 := by
    dsimp only [S_L0]; linarith [abs_nonneg (L₀ e₀), abs_nonneg (L₀ e₁), abs_nonneg (L₀ e₂)]
  have hSL1_nonneg : 0 ≤ S_L1 := by
    dsimp only [S_L1]; linarith [abs_nonneg (L₁ e₀), abs_nonneg (L₁ e₁), abs_nonneg (L₁ e₂)]
  have hSL2_nonneg : 0 ≤ S_L2 := by
    dsimp only [S_L2]; linarith [abs_nonneg (L₂ e₀), abs_nonneg (L₂ e₁), abs_nonneg (L₂ e₂)]
  have hML_pos : 0 < M_L := by dsimp only [M_L]; linarith
  let η : ℝ := min (δ_face / 2) (c_star / (68 * M_L))
  have hη_pos : 0 < η :=
    lt_min (by linarith [hδ_pos]) (div_pos hc_star_pos (by linarith [hML_pos]))
  have hqc_eta : ∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ := by
    intro j hj
    have h1 : η ≤ δ_face / 2 := min_le_left _ _
    have h2 : δ_face ≤ ρ - |q_c j| := hδ_le j hj
    have h3 : 0 < δ_face := hδ_pos
    linarith
  have hη_ML : η * M_L ≤ c_star / 68 := by
    have hle : η ≤ c_star / (68 * M_L) := min_le_right _ _
    have hmul : η * (68 * M_L) ≤ c_star := (le_div_iff₀ (by linarith [hML_pos])).mp hle
    linarith
  have hPatch_L_diff : ∀ q ∈ cubeFacePatchOpen ρ i₀ σ₀ q_c η,
      |L₀ q - L₀ q_c| < c_star / 68 ∧
      |L₁ q - L₁ q_c| < c_star / 68 ∧
      |L₂ q - L₂ q_c| < c_star / 68 := by
    intro q hq
    rcases hq with ⟨_, hq_i0, hq_off⟩
    have hdiff_le : ∀ k : Fin 3, |(q - q_c) k| ≤ η := by
      intro k
      rw [hSub_coord]
      by_cases hk : k = i₀
      · rw [hk, hq_i0, hqc_i0, sub_self, abs_zero]
        exact le_of_lt hη_pos
      · exact le_of_lt (hq_off k hk)
    let d : R3 := q - q_c
    have hd_eq : d = d 0 • e₀ + d 1 • e₁ + d 2 • e₂ := hStd_decomp d
    have h0 : |L₀ q - L₀ q_c| < c_star / 68 := by
      rw [hL0_sub]
      change |L₀ d| < c_star / 68
      rw [hd_eq, hL0_lin3]
      calc |d 0 * L₀ e₀ + d 1 * L₀ e₁ + d 2 * L₀ e₂|
          ≤ |d 0 * L₀ e₀| + |d 1 * L₀ e₁| + |d 2 * L₀ e₂| := abs_add_three _ _ _
        _ = |d 0| * |L₀ e₀| + |d 1| * |L₀ e₁| + |d 2| * |L₀ e₂| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ η * |L₀ e₀| + η * |L₀ e₁| + η * |L₀ e₂| := by
            exact add_le_add
              (add_le_add (mul_le_mul_of_nonneg_right (hdiff_le 0) (abs_nonneg _))
                          (mul_le_mul_of_nonneg_right (hdiff_le 1) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right (hdiff_le 2) (abs_nonneg _))
        _ = η * S_L0 := by dsimp only [S_L0]; ring
        _ < η * M_L := by
            apply mul_lt_mul_of_pos_left _ hη_pos
            dsimp only [M_L]; linarith
        _ ≤ c_star / 68 := hη_ML
    have h1 : |L₁ q - L₁ q_c| < c_star / 68 := by
      rw [hL1_sub]
      change |L₁ d| < c_star / 68
      rw [hd_eq, hL1_lin3]
      calc |d 0 * L₁ e₀ + d 1 * L₁ e₁ + d 2 * L₁ e₂|
          ≤ |d 0 * L₁ e₀| + |d 1 * L₁ e₁| + |d 2 * L₁ e₂| := abs_add_three _ _ _
        _ = |d 0| * |L₁ e₀| + |d 1| * |L₁ e₁| + |d 2| * |L₁ e₂| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ η * |L₁ e₀| + η * |L₁ e₁| + η * |L₁ e₂| := by
            exact add_le_add
              (add_le_add (mul_le_mul_of_nonneg_right (hdiff_le 0) (abs_nonneg _))
                          (mul_le_mul_of_nonneg_right (hdiff_le 1) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right (hdiff_le 2) (abs_nonneg _))
        _ = η * S_L1 := by dsimp only [S_L1]; ring
        _ < η * M_L := by
            apply mul_lt_mul_of_pos_left _ hη_pos
            dsimp only [M_L]; linarith
        _ ≤ c_star / 68 := hη_ML
    have h2 : |L₂ q - L₂ q_c| < c_star / 68 := by
      rw [hL2_sub]
      change |L₂ d| < c_star / 68
      rw [hd_eq, hL2_lin3]
      calc |d 0 * L₂ e₀ + d 1 * L₂ e₁ + d 2 * L₂ e₂|
          ≤ |d 0 * L₂ e₀| + |d 1 * L₂ e₁| + |d 2 * L₂ e₂| := abs_add_three _ _ _
        _ = |d 0| * |L₂ e₀| + |d 1| * |L₂ e₁| + |d 2| * |L₂ e₂| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ η * |L₂ e₀| + η * |L₂ e₁| + η * |L₂ e₂| := by
            exact add_le_add
              (add_le_add (mul_le_mul_of_nonneg_right (hdiff_le 0) (abs_nonneg _))
                          (mul_le_mul_of_nonneg_right (hdiff_le 1) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_right (hdiff_le 2) (abs_nonneg _))
        _ = η * S_L2 := by dsimp only [S_L2]; ring
        _ < η * M_L := by
            apply mul_lt_mul_of_pos_left _ hη_pos
            dsimp only [M_L]; linarith
        _ ≤ c_star / 68 := hη_ML
    exact ⟨h0, h1, h2⟩

  
  have hPatchSurj : ∀ q ∈ cubeFacePatchOpen ρ i₀ σ₀ q_c η,
      ∃ μ₀ μ₁ μ₂ : ℝ, 1 / 4 < μ₀ ∧ 1 / 4 < μ₁ ∧ 1 / 4 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        cubeSphereProj ρ (μ₀ • V₀ + μ₁ • V₁ + μ₂ • V₂) = q := by
    intro q hq
    obtain ⟨hd0, hd1, hd2⟩ := hPatch_L_diff q hq
    have hLq0_lo : 19 / 68 * c_star < L₀ q := by linarith [(abs_lt.mp hd0).1, hL0_qc_gt]
    have hLq1_lo : 19 / 68 * c_star < L₁ q := by linarith [(abs_lt.mp hd1).1, hL1_qc_gt]
    have hLq2_lo : 19 / 68 * c_star < L₂ q := by linarith [(abs_lt.mp hd2).1, hL2_qc_gt]
    have hLq0_hi : L₀ q < L₀ q_c + c_star / 68 := by linarith [(abs_lt.mp hd0).2]
    have hLq1_hi : L₁ q < L₁ q_c + c_star / 68 := by linarith [(abs_lt.mp hd1).2]
    have hLq2_hi : L₂ q < L₂ q_c + c_star / 68 := by linarith [(abs_lt.mp hd2).2]
    let sum_q : ℝ := L₀ q + L₁ q + L₂ q
    have hsum_q_pos : 0 < sum_q := by dsimp only [sum_q]; linarith [hc_star_pos]
    have hsum_q_hi : sum_q < 71 / 68 * c_star := by
      dsimp only [sum_q]; linarith [hL_qc_sum]
    let μ₀ : ℝ := L₀ q / sum_q
    let μ₁ : ℝ := L₁ q / sum_q
    let μ₂ : ℝ := L₂ q / sum_q
    have hμ0_gt : 1 / 4 < μ₀ := by
      dsimp only [μ₀]; rw [lt_div_iff₀ hsum_q_pos]; linarith
    have hμ1_gt : 1 / 4 < μ₁ := by
      dsimp only [μ₁]; rw [lt_div_iff₀ hsum_q_pos]; linarith
    have hμ2_gt : 1 / 4 < μ₂ := by
      dsimp only [μ₂]; rw [lt_div_iff₀ hsum_q_pos]; linarith
    have hμ_sum : μ₀ + μ₁ + μ₂ = 1 := by
      dsimp only [μ₀, μ₁, μ₂]
      rw [← add_div, ← add_div]
      exact div_self (ne_of_gt hsum_q_pos)
    let v_μ : R3 := μ₀ • V₀ + μ₁ • V₁ + μ₂ • V₂
    have hsum_vμ : sum_q • v_μ = q := by
      dsimp only [v_μ, μ₀, μ₁, μ₂]
      rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
      rw [mul_div_cancel₀ _ (ne_of_gt hsum_q_pos),
          mul_div_cancel₀ _ (ne_of_gt hsum_q_pos),
          mul_div_cancel₀ _ (ne_of_gt hsum_q_pos)]
      exact hCramer_rec q
    have hvμ_gt : ρ < cubeNorm3 v_μ :=
      hNorm μ₀ μ₁ μ₂ (by linarith) (by linarith) (by linarith) hμ_sum
    have hvμ_pos : 0 < cubeNorm3 v_μ := lt_trans hρ hvμ_gt
    have hq_norm : cubeNorm3 q = ρ := (hBdry_iff ρ q).mp hq.1
    have hρ_eq : ρ = sum_q * cubeNorm3 v_μ := by
      calc ρ = cubeNorm3 q := hq_norm.symm
        _ = cubeNorm3 (sum_q • v_μ) := by rw [hsum_vμ]
        _ = sum_q * cubeNorm3 v_μ := hCubeNorm_smul sum_q v_μ (le_of_lt hsum_q_pos)
    have hproj_eq : cubeSphereProj ρ v_μ = q := by
      dsimp only [cubeSphereProj]
      have hdiv_eq : ρ / cubeNorm3 v_μ = sum_q := by
        rw [hρ_eq, mul_div_cancel_right₀ sum_q (ne_of_gt hvμ_pos)]
      rw [hdiv_eq, hsum_vμ]
    exact ⟨μ₀, μ₁, μ₂, hμ0_gt, hμ1_gt, hμ2_gt, hμ_sum, hproj_eq⟩

  have hCollarAvoid : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
      cubeSphereProj ρ (α₀ • V₀ + α₁ • V₁ + α₂ • V₂) ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η := by
    intro α₀ α₁ α₂ hα0 hα1 hα2 hα_sum hα_le hmem
    obtain ⟨μ₀, μ₁, μ₂, hμ0_gt, hμ1_gt, hμ2_gt, hμ_sum, hproj_μ⟩ :=
      hPatchSurj _ hmem
    let v_α : R3 := α₀ • V₀ + α₁ • V₁ + α₂ • V₂
    let v_μ : R3 := μ₀ • V₀ + μ₁ • V₁ + μ₂ • V₂
    have hvα_pos : 0 < cubeNorm3 v_α := lt_trans hρ (hNorm α₀ α₁ α₂ hα0 hα1 hα2 hα_sum)
    let c_α : ℝ := ρ / cubeNorm3 v_α
    let c_μ : ℝ := ρ / cubeNorm3 v_μ
    have hcα_pos : 0 < c_α := div_pos hρ hvα_pos
    have hEq_vec : (c_α * α₀) • V₀ + (c_α * α₁) • V₁ + (c_α * α₂) • V₂ =
        (c_μ * μ₀) • V₀ + (c_μ * μ₁) • V₁ + (c_μ * μ₂) • V₂ := by
      have hraw : c_α • v_α = c_μ • v_μ := hproj_μ.symm
      dsimp only [v_α, v_μ] at hraw
      simpa only [smul_add, mul_smul] using hraw
    have hc0 : c_α * α₀ = c_μ * μ₀ := by
      have h := congr_arg L₀ hEq_vec
      rwa [hL0_comb, hL0_comb] at h
    have hc1 : c_α * α₁ = c_μ * μ₁ := by
      have h := congr_arg L₁ hEq_vec
      rwa [hL1_comb, hL1_comb] at h
    have hc2 : c_α * α₂ = c_μ * μ₂ := by
      have h := congr_arg L₂ hEq_vec
      rwa [hL2_comb, hL2_comb] at h
    have hc_eq : c_α = c_μ := by
      calc c_α = c_α * 1 := (mul_one c_α).symm
        _ = c_α * (α₀ + α₁ + α₂) := by rw [hα_sum]
        _ = c_α * α₀ + c_α * α₁ + c_α * α₂ := by ring
        _ = c_μ * μ₀ + c_μ * μ₁ + c_μ * μ₂ := by rw [hc0, hc1, hc2]
        _ = c_μ * (μ₀ + μ₁ + μ₂) := by ring
        _ = c_μ * 1 := by rw [hμ_sum]
        _ = c_μ := mul_one c_μ
    rw [← hc_eq] at hc0 hc1 hc2
    have hα0_eq : α₀ = μ₀ := mul_left_cancel₀ (ne_of_gt hcα_pos) hc0
    have hα1_eq : α₁ = μ₁ := mul_left_cancel₀ (ne_of_gt hcα_pos) hc1
    have hα2_eq : α₂ = μ₂ := mul_left_cancel₀ (ne_of_gt hcα_pos) hc2
    rcases hα_le with hle | hle | hle <;> linarith

  exact ⟨q_c, i₀, σ₀, η, hσ₀_cases, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hPatchSurj, hCollarAvoid⟩


theorem zh_punctured_cube_loop_subdiv_and_wray_jump : WindingEngineSpec →
    PuncturedCubeChartSpec →
    ∀ (ρ : ℝ) (i₀ : Fin 3) (σ₀ : ℝ) (q_c : R3) (η : ℝ)
      (V_loop : List R3) (V_pos V_neg : R3) (hLen3 : 3 ≤ V_loop.length),
      let M := V_loop.length
      let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
      let segAt := fun k : Fin M =>
        segment ℝ (V_loop[k.val]'k.isLt)
          (V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      let loopSph := ⋃ k : Fin M, cubeSphereProj ρ '' segAt k
      let A₀ := V_loop[0]'(by omega)
      let B₀ := V_loop[1]'(by omega)
      0 < ρ → (σ₀ = 1 ∨ σ₀ = -1) → q_c ∈ plCubeBdry ρ → q_c i₀ = σ₀ * ρ → 0 < η →
      (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) →
      (∀ k : Fin M,
        V_loop[k.val]'k.isLt ≠
          V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) →
      (∀ k : Fin M, ∀ v ∈ segAt k, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom) →
      (∀ k : Fin M, Set.InjOn (cubeSphereProj ρ) (segAt k)) →
      (∀ k : Fin M,
        let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        (cubeSphereProj ρ '' segAt k) ∩ (cubeSphereProj ρ '' segAt kn) ⊆
          {cubeSphereProj ρ (V_loop[kn.val]'kn.isLt)}) →
      (∀ i j : Fin M, i.val ≠ j.val → (i.val + 1) % M ≠ j.val → (j.val + 1) % M ≠ i.val →
        Disjoint (cubeSphereProj ρ '' segAt i) (cubeSphereProj ρ '' segAt j)) →
      0 < det3Vec A₀ B₀ V_pos →
      det3Vec A₀ B₀ V_neg < 0 →
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
        (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∧
          cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∈ S_dom) ∧
        (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∧
          cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∈ S_dom)) →
      (∀ α₀ α₁ α₂ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
        cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∉ loopSph ∧
        cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∉ loopSph) →
      ∃ (Φ_chart : R3 → ℝ × ℝ) (Q : List (ℝ × ℝ)) (s_mid ε : ℝ),
        ContinuousOn Φ_chart S_dom ∧
        Set.InjOn Φ_chart S_dom ∧
        3 ≤ Q.length ∧
        IsSimplePoly2D Q ∧
        polyEdgeSet2D Q = Φ_chart '' loopSph ∧
        0 < s_mid ∧ s_mid < 1 ∧ 0 < ε ∧ ε ≤ 1 / 8 ∧
        let V_mid := (1 - s_mid) • A₀ + s_mid • B₀
        wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • V_pos))) -
          wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • V_neg))) = 1 :=
by
  classical
  intro hWind hChart ρ i₀ σ₀ q_c η V_loop V_pos V_neg hLen3
    M S_dom segAt loopSph A₀ B₀
    hρ hσ₀ hqc_bdry hqc_i0 hη hqc_eta hVLoopNe hSegSdom hSegInj hSegAdj hSegDisj
    hDetPos hDetNeg hWedgeSdom hWedgeNotLoop

  
  obtain ⟨piChart, piInv, conePlanes, hContChart, _, _, _, hLeftInv, _, hConeTri⟩ :=
    hChart ρ i₀ σ₀ q_c η hρ hσ₀ hqc_bdry hqc_i0 hη hqc_eta

  have hInjChart : Set.InjOn piChart S_dom := by
    intro q₁ hq₁ q₂ hq₂ hEq
    calc q₁ = piInv (piChart q₁) := (hLeftInv q₁ hq₁).symm
      _ = piInv (piChart q₂) := by rw [hEq]
      _ = q₂ := hLeftInv q₂ hq₂

  have hSegImgSub : ∀ k : Fin M, cubeSphereProj ρ '' segAt k ⊆ S_dom := by
    rintro k _ ⟨v, hv, rfl⟩
    exact (hSegSdom k v hv).2

  have hLoopSubSdom : loopSph ⊆ S_dom := by
    rintro _ ⟨_, ⟨k, rfl⟩, hq⟩
    exact hSegImgSub k hq

  let Ψ : R3 → ℝ × ℝ := fun v => piChart (cubeSphereProj ρ v)

  have hΨ_img : ∀ S : Set R3, Ψ '' S = piChart '' (cubeSphereProj ρ '' S) :=
    fun S => (Set.image_image piChart (cubeSphereProj ρ) S).symm

  have hInjΨ : ∀ k : Fin M, Set.InjOn Ψ (segAt k) := by
    intro k v₁ hv₁ v₂ hv₂ hEq
    have hProjEq : cubeSphereProj ρ v₁ = cubeSphereProj ρ v₂ :=
      hInjChart ((hSegSdom k v₁ hv₁).2) ((hSegSdom k v₂ hv₂).2) hEq
    exact hSegInj k hv₁ hv₂ hProjEq

  have hΨAdj : ∀ k : Fin M,
      let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      (Ψ '' segAt k) ∩ (Ψ '' segAt kn) ⊆ {Ψ (V_loop[kn.val]'kn.isLt)} := by
    intro k kn
    rw [hΨ_img, hΨ_img, ← hInjChart.image_inter (hSegImgSub k) (hSegImgSub kn)]
    rintro _ ⟨q, hq, rfl⟩
    have hq_eq : q = cubeSphereProj ρ (V_loop[kn.val]'kn.isLt) := hSegAdj k hq
    rw [hq_eq]
    exact rfl

  have hΨDisj : ∀ i j : Fin M, i.val ≠ j.val → (i.val + 1) % M ≠ j.val →
      (j.val + 1) % M ≠ i.val → Disjoint (Ψ '' segAt i) (Ψ '' segAt j) := by
    intro i j hij hi1 hj1
    rw [hΨ_img, hΨ_img]
    exact Disjoint.image (hSegDisj i j hij hi1 hj1) hInjChart (hSegImgSub i) (hSegImgSub j)

  
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b c x : E),
      x ∈ convexHull ℝ ({a, b, c} : Set E) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          x = α • a + β • b + γ • c := by
    intro E _ _ a b c x
    constructor
    · intro hx
      let S : Set E := {y | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        y = α • a + β • b + γ • c}
      have hSub : ({a, b, c} : Set E) ⊆ S := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro y₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          y₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        simp only [add_smul, smul_add, mul_smul]
        abel
      exact convexHull_min hSub hConvS hx
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have ha_in : a ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hb_in : b ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hc_in : c ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
      have hCH : Convex ℝ (convexHull ℝ ({a, b, c} : Set E)) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using ha_in
      · have hne : β + γ ≠ 0 := ne_of_gt hpos
        let q : E := (β / (β + γ)) • b + (γ / (β + γ)) • c
        have hq_in : q ∈ convexHull ℝ ({a, b, c} : Set E) :=
          hCH hb_in hc_in (div_nonneg hβ (le_of_lt hpos)) (div_nonneg hγ (le_of_lt hpos))
            (by field_simp [hne])
        have hcomb : α • a + (β + γ) • q ∈ convexHull ℝ ({a, b, c} : Set E) :=
          hCH ha_in hq_in hα (le_of_lt hpos) (by linarith)
        have hq_exp : α • a + (β + γ) • q = α • a + β • b + γ • c := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
            mul_div_cancel₀ _ hne, add_assoc]
        rwa [hq_exp] at hcomb

  let γ : R3 → R3 → ℝ → R3 := fun A B t => (1 - t) • A + t • B

  have hγ0 : ∀ A B : R3, γ A B 0 = A := fun A B => by simp [γ]
  have hγ1 : ∀ A B : R3, γ A B 1 = B := fun A B => by simp [γ]

  have hγ_comb : ∀ (A B : R3) (a b θ : ℝ),
      (1 - θ) • γ A B a + θ • γ A B b = γ A B ((1 - θ) * a + θ * b) := by
    intro A B a b θ
    ext j
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hInjγ : ∀ {A B : R3}, A ≠ B → Function.Injective (γ A B) := by
    intro A B hAB t₁ t₂ hEq
    by_contra hne
    apply hAB
    ext j
    have hj := congrArg (fun x : R3 => x j) hEq
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj
    have hmul : (t₁ - t₂) * (B j - A j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ht0 | hBA0
    · exact absurd (sub_eq_zero.mp ht0) hne
    · linarith

  have hSegIcc : ∀ (A B : R3) {a b : ℝ}, a ≤ b →
      segment ℝ (γ A B a) (γ A B b) = γ A B '' Set.Icc a b := by
    intro A B a b hab
    rw [segment_eq_image ℝ (γ A B a) (γ A B b)]
    ext x
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨(1 - θ) * a + θ * b, ⟨by nlinarith, by nlinarith⟩, (hγ_comb A B a b θ).symm⟩
    · rintro ⟨u, ⟨hua, hub⟩, rfl⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hu_eq : u = a := by linarith
        subst hu_eq
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · have hba_pos : 0 < b - a := sub_pos.mpr hlt
        have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
        let θ : ℝ := (u - a) / (b - a)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hba_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
        refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
        dsimp only
        rw [hγ_comb]
        congr 1
        dsimp [θ]
        field_simp [hba_ne]
        ring

  
  let planes0 : List (R3 × ℝ) := conePlanes.map (fun n => (n, (0 : ℝ)))
  let mkTs : R3 → R3 → List ℝ := fun A B => (cutParamFinset planes0 A B).sort (· ≤ ·)
  let tHi : List ℝ → ℕ → ℝ := fun ts m =>
    if hm : m + 1 < ts.length then ts[m + 1]'hm else 1

  have hEdgeProps : ∀ (A B : R3), A ≠ B →
      let ts := mkTs A B
      1 ≤ ts.length ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
      (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i]'hi < ts[j]'hj) ∧
      (∀ (m : ℕ) (hm : m < ts.length), 0 ≤ ts[m]'hm ∧ ts[m]'hm < tHi ts m ∧ tHi ts m ≤ 1) ∧
      segment ℝ A B =
        (⋃ m : Fin ts.length, segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val))) ∧
      (∀ m : Fin ts.length, γ A B (ts[m.val]'m.isLt) ≠ γ A B (tHi ts m.val)) ∧
      (∀ m : Fin ts.length, ∀ n ∈ conePlanes,
        (∀ v ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)), inner ℝ n v ≤ 0) ∨
        (∀ v ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)), 0 ≤ inner ℝ n v)) ∧
      (∀ m₁ m₂ : Fin ts.length, m₁.val + 1 = m₂.val →
        segment ℝ (γ A B (ts[m₁.val]'m₁.isLt)) (γ A B (tHi ts m₁.val)) ∩
          segment ℝ (γ A B (ts[m₂.val]'m₂.isLt)) (γ A B (tHi ts m₂.val)) ⊆
          {γ A B (ts[m₂.val]'m₂.isLt)}) ∧
      (∀ m₁ m₂ : Fin ts.length, m₁.val + 1 < m₂.val →
        Disjoint
          (segment ℝ (γ A B (ts[m₁.val]'m₁.isLt)) (γ A B (tHi ts m₁.val)))
          (segment ℝ (γ A B (ts[m₂.val]'m₂.isLt)) (γ A B (tHi ts m₂.val)))) ∧
      (∀ m : Fin ts.length,
        (A ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)) ↔ m.val = 0) ∧
        (B ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)) ↔
          m.val + 1 = ts.length)) := by
    intro A B hAB
    set S : Finset ℝ := cutParamFinset planes0 A B
    set ts : List ℝ := S.sort (· ≤ ·)
    have hMemS : ∀ t : ℝ, t ∈ ts ↔ t ∈ S := fun _ => Finset.mem_sort (· ≤ ·)
    have h0_in_S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have h0_in_ts : (0 : ℝ) ∈ ts := (hMemS 0).mpr h0_in_S
    have hLen1 : 1 ≤ ts.length := List.length_pos_of_mem h0_in_ts
    have hBoundsS : ∀ t ∈ S, 0 ≤ t ∧ t < 1 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht_rest
      · exact ⟨le_rfl, zero_lt_one⟩
      · rw [List.mem_toFinset, List.mem_map] at ht_rest
        rcases ht_rest with ⟨p, hp_filt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hp_filt
        rcases hp_filt.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos_num : 0 < p.2 - inner ℝ p.1 A := by linarith
          have hpos_den : 0 < inner ℝ p.1 B - inner ℝ p.1 A := by linarith
          exact ⟨le_of_lt (div_pos hpos_num hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
        · have hpos_num : 0 < inner ℝ p.1 A - p.2 := by linarith
          have hpos_den : 0 < inner ℝ p.1 A - inner ℝ p.1 B := by linarith
          have hrew : (p.2 - inner ℝ p.1 A) / (inner ℝ p.1 B - inner ℝ p.1 A) =
              (inner ℝ p.1 A - p.2) / (inner ℝ p.1 A - inner ℝ p.1 B) := by
            have h1' : p.2 - inner ℝ p.1 A = -(inner ℝ p.1 A - p.2) := by ring
            have h2' : inner ℝ p.1 B - inner ℝ p.1 A = -(inner ℝ p.1 A - inner ℝ p.1 B) := by ring
            rw [h1', h2', neg_div_neg_eq]
          rw [hrew]
          exact ⟨le_of_lt (div_pos hpos_num hpos_den),
            (div_lt_one hpos_den).mpr (by linarith)⟩
    have hBoundsTs : ∀ t ∈ ts, 0 ≤ t ∧ t < 1 :=
      fun t ht => hBoundsS t ((hMemS t).mp ht)
    have hPair : ts.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hNodup : ts.Nodup := S.sort_nodup (· ≤ ·)
    have hStrict : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
        i < j → ts[i]'hi < ts[j]'hj := by
      intro i j hi hj hij
      have hle : ts[i]'hi ≤ ts[j]'hj := List.pairwise_iff_getElem.mp hPair i j hi hj hij
      have hne : ts[i]'hi ≠ ts[j]'hj := by
        intro heq
        have hij_eq : i = j := (List.Nodup.getElem_inj_iff hNodup).mp heq
        omega
      exact lt_of_le_of_ne hle hne
    have hts0 : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0 := by
      intro h0
      obtain ⟨r, hr, htr⟩ := List.mem_iff_getElem.mp h0_in_ts
      by_cases hr0 : r = 0
      · subst hr0; exact htr
      · exfalso
        have hlt : ts[0]'h0 < ts[r]'hr := hStrict 0 r h0 hr (Nat.pos_of_ne_zero hr0)
        have hnonneg : (0 : ℝ) ≤ ts[0]'h0 := (hBoundsTs _ (List.getElem_mem h0)).1
        linarith
    have hSubBounds : ∀ (m : ℕ) (hm : m < ts.length),
        0 ≤ ts[m]'hm ∧ ts[m]'hm < tHi ts m ∧ tHi ts m ≤ 1 := by
      intro m hm
      have hb := hBoundsTs _ (List.getElem_mem hm)
      refine ⟨hb.1, ?_, ?_⟩
      · dsimp only [tHi]
        split_ifs with hm1
        · exact hStrict m (m + 1) hm hm1 (Nat.lt_succ_self m)
        · exact hb.2
      · dsimp only [tHi]
        split_ifs with hm1
        · exact le_of_lt (hBoundsTs _ (List.getElem_mem hm1)).2
        · exact le_rfl
    have hSubSegEq : ∀ m : Fin ts.length,
        segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)) =
          γ A B '' Set.Icc (ts[m.val]'m.isLt) (tHi ts m.val) := by
      intro m
      exact hSegIcc A B (le_of_lt (hSubBounds m.val m.isLt).2.1)
    have hFullSegEq : segment ℝ A B = γ A B '' Set.Icc (0 : ℝ) 1 := by
      simpa only [hγ0 A B, hγ1 A B] using hSegIcc A B (zero_le_one : (0 : ℝ) ≤ 1)
    have hCoverIcc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∃ m : Fin ts.length, u ∈ Set.Icc (ts[m.val]'m.isLt) (tHi ts m.val) := by
      intro u ⟨hu0, hu1⟩
      have hWalk : ∀ (d r : ℕ) (hr : r < ts.length),
          ts.length - 1 - r = d → ts[r]'hr ≤ u →
          ∃ m : Fin ts.length, u ∈ Set.Icc (ts[m.val]'m.isLt) (tHi ts m.val) := by
        intro d
        induction d with
        | zero =>
          intro r hr hd hle_u
          by_cases hr1 : r + 1 < ts.length
          · omega
          · refine ⟨⟨r, hr⟩, hle_u, ?_⟩
            simp only [tHi, hr1, ↓reduceDIte]
            exact hu1
        | succ d ih =>
          intro r hr hd hle_u
          by_cases hr1 : r + 1 < ts.length
          · rcases le_or_gt u (ts[r + 1]'hr1) with hu_hi | hu_gt
            · refine ⟨⟨r, hr⟩, hle_u, ?_⟩
              simp only [tHi, hr1, ↓reduceDIte]
              exact hu_hi
            · exact ih (r + 1) hr1 (by omega) (le_of_lt hu_gt)
          · refine ⟨⟨r, hr⟩, hle_u, ?_⟩
            simp only [tHi, hr1, ↓reduceDIte]
            exact hu1
      have h0 : 0 < ts.length := hLen1
      exact hWalk (ts.length - 1) 0 h0 (Nat.sub_zero _) (by rw [hts0 h0]; exact hu0)
    have hUnion : segment ℝ A B =
        (⋃ m : Fin ts.length, segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val))) := by
      ext v
      rw [hFullSegEq, Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨m, hm_u⟩ := hCoverIcc u hu
        refine ⟨m, ?_⟩
        rw [hSubSegEq m]
        exact Set.mem_image_of_mem _ hm_u
      · rintro ⟨m, hv⟩
        rw [hSubSegEq m] at hv
        rcases hv with ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩
        have hb := hSubBounds m.val m.isLt
        exact ⟨u, ⟨le_trans hb.1 hu_lo, le_trans hu_hi hb.2.2⟩, rfl⟩
    have hSubNe : ∀ m : Fin ts.length,
        γ A B (ts[m.val]'m.isLt) ≠ γ A B (tHi ts m.val) := by
      intro m hEq
      have ht_eq := hInjγ hAB hEq
      linarith [(hSubBounds m.val m.isLt).2.1]
    have hSubSign : ∀ m : Fin ts.length, ∀ n ∈ conePlanes,
        (∀ v ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)), inner ℝ n v ≤ 0) ∨
        (∀ v ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)), 0 ≤ inner ℝ n v) := by
      intro m n hn
      by_contra hNotOr
      push Not at hNotOr
      rcases hNotOr with ⟨⟨v₁, hv₁, hpos₁⟩, ⟨v₂, hv₂, hneg₂⟩⟩
      rw [hSubSegEq m] at hv₁ hv₂
      rcases hv₁ with ⟨u₁, ⟨hu₁_lo, hu₁_hi⟩, rfl⟩
      rcases hv₂ with ⟨u₂, ⟨hu₂_lo, hu₂_hi⟩, rfl⟩
      have hb := hSubBounds m.val m.isLt
      have hu₁_0 : 0 ≤ u₁ := le_trans hb.1 hu₁_lo
      have hu₁_1 : u₁ ≤ 1 := le_trans hu₁_hi hb.2.2
      have hu₂_0 : 0 ≤ u₂ := le_trans hb.1 hu₂_lo
      have hu₂_1 : u₂ ≤ 1 := le_trans hu₂_hi hb.2.2
      let lA : ℝ := inner ℝ n A
      let lB : ℝ := inner ℝ n B
      have hEval : ∀ u : ℝ, inner ℝ n (γ A B u) = (1 - u) * lA + u * lB := by
        intro u
        dsimp [γ, lA, lB]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      rw [hEval u₁] at hpos₁
      rw [hEval u₂] at hneg₂
      have hSplit : strictSplitsSeg (n, (0 : ℝ)) A B := by
        change (lA < 0 ∧ 0 < lB) ∨ (lB < 0 ∧ 0 < lA)
        rcases lt_trichotomy lA 0 with hlA_neg | hlA_zero | hlA_pos
        · left
          refine ⟨hlA_neg, ?_⟩
          by_contra hlB_le
          push Not at hlB_le
          nlinarith
        · rcases lt_trichotomy lB 0 with hlB_neg | hlB_zero | hlB_pos
          · exfalso; nlinarith
          · exfalso; nlinarith
          · exfalso; nlinarith
        · right
          refine ⟨?_, hlA_pos⟩
          by_contra hlB_ge
          push Not at hlB_ge
          nlinarith
      have hDenNe : lB - lA ≠ 0 := by
        rcases hSplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      let t_star : ℝ := ((0 : ℝ) - lA) / (lB - lA)
      have ht_star_S : t_star ∈ S := by
        apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨(n, (0 : ℝ)), ?_, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨n, hn, rfl⟩, hSplit⟩
      obtain ⟨r, hr, htr_eq⟩ := List.mem_iff_getElem.mp ((hMemS t_star).mpr ht_star_S)
      have hFact : ∀ u : ℝ, (1 - u) * lA + u * lB = (u - t_star) * (lB - lA) := by
        intro u
        dsimp [t_star]
        field_simp [hDenNe]
        ring
      rw [hFact u₁] at hpos₁
      rw [hFact u₂] at hneg₂
      by_cases hrm : r ≤ m.val
      · have ht_le_lo : t_star ≤ ts[m.val]'m.isLt := by
          rw [← htr_eq]
          rcases eq_or_lt_of_le hrm with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hStrict r m.val hr m.isLt hlt)
        have hd₁ : 0 ≤ u₁ - t_star := by linarith
        have hd₂ : 0 ≤ u₂ - t_star := by linarith
        rcases lt_or_gt_of_ne hDenNe with hlt | hgt <;> nlinarith
      · have hm1_le_r : m.val + 1 ≤ r := by omega
        have hm1_lt : m.val + 1 < ts.length := Nat.lt_of_le_of_lt hm1_le_r hr
        have hhi_eq : tHi ts m.val = ts[m.val + 1]'hm1_lt := by
          simp only [tHi, hm1_lt, ↓reduceDIte]
        have hhi_le_t : tHi ts m.val ≤ t_star := by
          rw [hhi_eq, ← htr_eq]
          rcases eq_or_lt_of_le hm1_le_r with heq | hlt
          · simp [heq]
          · exact le_of_lt (hStrict (m.val + 1) r hm1_lt hr hlt)
        have hd₁ : u₁ - t_star ≤ 0 := by linarith
        have hd₂ : u₂ - t_star ≤ 0 := by linarith
        rcases lt_or_gt_of_ne hDenNe with hlt | hgt <;> nlinarith
    have hSubAdj : ∀ m₁ m₂ : Fin ts.length, m₁.val + 1 = m₂.val →
        segment ℝ (γ A B (ts[m₁.val]'m₁.isLt)) (γ A B (tHi ts m₁.val)) ∩
          segment ℝ (γ A B (ts[m₂.val]'m₂.isLt)) (γ A B (tHi ts m₂.val)) ⊆
          {γ A B (ts[m₂.val]'m₂.isLt)} := by
      intro m₁ m₂ hm12
      rw [hSubSegEq m₁, hSubSegEq m₂, ← (hInjγ hAB).injOn.image_inter (Set.subset_univ _) (Set.subset_univ _)]
      rintro _ ⟨u, ⟨⟨_, hu_hi1⟩, ⟨hu_lo2, _⟩⟩, rfl⟩
      have hm1_lt : m₁.val + 1 < ts.length := by rw [hm12]; exact m₂.isLt
      have hhi_eq : tHi ts m₁.val = ts[m₂.val]'m₂.isLt := by
        simp only [tHi, hm1_lt, ↓reduceDIte]
        congr 1
      have hu_eq : u = ts[m₂.val]'m₂.isLt := by linarith
      rw [hu_eq]
      exact rfl
    have hSubDisj : ∀ m₁ m₂ : Fin ts.length, m₁.val + 1 < m₂.val →
        Disjoint
          (segment ℝ (γ A B (ts[m₁.val]'m₁.isLt)) (γ A B (tHi ts m₁.val)))
          (segment ℝ (γ A B (ts[m₂.val]'m₂.isLt)) (γ A B (tHi ts m₂.val))) := by
      intro m₁ m₂ hlt12
      rw [hSubSegEq m₁, hSubSegEq m₂]
      refine Set.disjoint_image_of_injective (hInjγ hAB) ?_
      rw [Set.disjoint_left]
      intro u ⟨_, hu_hi1⟩ ⟨hu_lo2, _⟩
      have hm1_lt : m₁.val + 1 < ts.length := Nat.lt_trans hlt12 m₂.isLt
      have hhi_eq : tHi ts m₁.val = ts[m₁.val + 1]'hm1_lt := by
        simp only [tHi, hm1_lt, ↓reduceDIte]
      have hstrict_gap : tHi ts m₁.val < ts[m₂.val]'m₂.isLt := by
        rw [hhi_eq]
        exact hStrict (m₁.val + 1) m₂.val hm1_lt m₂.isLt hlt12
      linarith
    have hSubEnd : ∀ m : Fin ts.length,
        (A ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)) ↔ m.val = 0) ∧
        (B ∈ segment ℝ (γ A B (ts[m.val]'m.isLt)) (γ A B (tHi ts m.val)) ↔
          m.val + 1 = ts.length) := by
      intro m
      rw [hSubSegEq m]
      have hb := hSubBounds m.val m.isLt
      constructor
      · constructor
        · rintro ⟨u, ⟨hu_lo, _⟩, huA⟩
          have hu0 : u = 0 := hInjγ hAB (huA.trans (hγ0 A B).symm)
          subst hu0
          by_contra hm0
          have hpos_m : 0 < ts[m.val]'m.isLt := by
            rw [← hts0 hLen1]
            exact hStrict 0 m.val hLen1 m.isLt (Nat.pos_of_ne_zero hm0)
          linarith
        · intro hm0
          refine ⟨0, ⟨?_, le_trans hb.1 (le_of_lt hb.2.1)⟩, hγ0 A B⟩
          have heq0 : ts[m.val]'m.isLt = 0 := by
            have h0 : 0 < ts.length := hLen1
            have : ts[m.val]'m.isLt = ts[0]'h0 := by congr 1
            rw [this, hts0 h0]
          linarith
      · constructor
        · rintro ⟨u, ⟨_, hu_hi⟩, huB⟩
          have hu1 : u = 1 := hInjγ hAB (huB.trans (hγ1 A B).symm)
          subst hu1
          by_contra hm_ne
          have hm1_lt : m.val + 1 < ts.length := by omega
          have hhi_lt1 : tHi ts m.val < 1 := by
            simp only [tHi, hm1_lt, ↓reduceDIte]
            exact (hBoundsTs _ (List.getElem_mem hm1_lt)).2
          linarith
        · intro hm_last
          have hm1_nlt : ¬ (m.val + 1 < ts.length) := by omega
          have hhi_eq1 : tHi ts m.val = 1 := by simp only [tHi, hm1_nlt, ↓reduceDIte]
          exact ⟨1, ⟨by linarith [hb.2.1], by linarith⟩, hγ1 A B⟩
    exact ⟨hLen1, hts0, hStrict, hSubBounds, hUnion, hSubNe, hSubSign, hSubAdj, hSubDisj, hSubEnd⟩

  
  let A_k : Fin M → R3 := fun k => V_loop[k.val]'k.isLt
  let B_k : Fin M → R3 := fun k =>
    V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
  let tsOf : Fin M → List ℝ := fun k => mkTs (A_k k) (B_k k)
  let P_lo : (k : Fin M) → Fin (tsOf k).length → R3 :=
    fun k m => γ (A_k k) (B_k k) ((tsOf k)[m.val]'m.isLt)
  let P_hi : (k : Fin M) → Fin (tsOf k).length → R3 :=
    fun k m => γ (A_k k) (B_k k) (tHi (tsOf k) m.val)
  let subSeg : (k : Fin M) → Fin (tsOf k).length → Set R3 :=
    fun k m => segment ℝ (P_lo k m) (P_hi k m)

  have hSubSegSub : ∀ (k : Fin M) (m : Fin (tsOf k).length), subSeg k m ⊆ segAt k := by
    intro k m v hv
    have hU := (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).2.2.2.2.1
    change v ∈ segment ℝ (A_k k) (B_k k)
    rw [hU]
    exact Set.mem_iUnion.mpr ⟨m, hv⟩

  have hSubSegPush : ∀ (k : Fin M) (m : Fin (tsOf k).length),
      Ψ '' subSeg k m = segment ℝ (Ψ (P_lo k m)) (Ψ (P_hi k m)) := by
    intro k m
    have hTriplePair : ∀ {E : Type} (x y : E), ({x, y, y} : Set E) = {x, y} := by
      intro E x y; ext z; simp
    have hHull3 : convexHull ℝ ({P_lo k m, P_hi k m, P_hi k m} : Set R3) = subSeg k m := by
      rw [hTriplePair, convexHull_pair]
    have hTri2 : triHull2D (Ψ (P_lo k m), Ψ (P_hi k m), Ψ (P_hi k m)) =
        segment ℝ (Ψ (P_lo k m)) (Ψ (P_hi k m)) := by
      dsimp only [triHull2D]
      rw [hTriplePair, convexHull_pair]
    have hH_sdom : ∀ v ∈ convexHull ℝ ({P_lo k m, P_hi k m, P_hi k m} : Set R3),
        0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom := by
      intro v hv
      rw [hHull3] at hv
      exact hSegSdom k v (hSubSegSub k m hv)
    have hH_sign : ∀ n ∈ conePlanes,
        (∀ v ∈ convexHull ℝ ({P_lo k m, P_hi k m, P_hi k m} : Set R3), inner ℝ n v ≤ 0) ∨
        (∀ v ∈ convexHull ℝ ({P_lo k m, P_hi k m, P_hi k m} : Set R3), 0 ≤ inner ℝ n v) := by
      intro n hn
      rw [hHull3]
      exact (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).2.2.2.2.2.2.1 m n hn
    have hImg := (hConeTri (P_lo k m) (P_hi k m) (P_hi k m) hH_sdom hH_sign).1
    rw [hHull3, hTri2, ← hΨ_img] at hImg
    exact hImg

  
  have hFlatMapIdx : ∀ {ι β : Type} (L : List ι) (f : ι → List β),
      let off : ℕ → ℕ := fun r => ((L.take r).map (fun x => (f x).length)).sum
      off 0 = 0 ∧
      off L.length = (L.flatMap f).length ∧
      (∀ (r : ℕ) (hr : r < L.length), off (r + 1) = off r + (f (L[r]'hr)).length) ∧
      ((∀ x ∈ L, 1 ≤ (f x).length) → ∀ r ≤ L.length, r ≤ off r) ∧
      (∀ (r : ℕ) (hr : r < L.length) (m : ℕ) (hm : m < (f (L[r]'hr)).length),
        ∃ hb : off r + m < (L.flatMap f).length,
          (L.flatMap f)[off r + m]'hb = (f (L[r]'hr))[m]'hm) ∧
      (∀ (i : ℕ) (hi : i < (L.flatMap f).length),
        ∃ (r : ℕ) (hr : r < L.length) (m : ℕ) (hm : m < (f (L[r]'hr)).length),
          i = off r + m) := by
    intro ι β L f
    induction L with
    | nil =>
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro r hr; exact False.elim (Nat.not_lt_zero r hr)
      · intro _ r hr; simp [Nat.le_zero.mp hr]
      · intro r hr; exact False.elim (Nat.not_lt_zero r hr)
      · intro i hi; simp at hi
    | cons a as ih =>
      rcases ih with ⟨ih0, ihLen, ihStep, ihGe, ihGet, ihDecomp⟩
      dsimp only at ih0 ihLen ihStep ihGe ihGet ihDecomp
      refine ⟨by simp, by simp [List.length_flatMap], ?_, ?_, ?_, ?_⟩
      · intro r hr
        cases r with
        | zero => simp
        | succ r' =>
          have hr' : r' < as.length := Nat.lt_of_succ_lt_succ hr
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [ihStep r' hr']
          omega
      · intro h1 r hr
        cases r with
        | zero => simp
        | succ r' =>
          have hr' : r' ≤ as.length := Nat.le_of_succ_le_succ hr
          have ha1 : 1 ≤ (f a).length := h1 a (by simp)
          have hrest : r' ≤ ((as.take r').map (fun x => (f x).length)).sum :=
            ihGe (fun x hx => h1 x (by simp [hx])) r' hr'
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
      · intro r hr m hm
        cases r with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add,
            List.getElem_cons_zero] at hm ⊢
          have hb : m < ((a :: as).flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append]
            omega
          refine ⟨hb, ?_⟩
          simp only [List.flatMap_cons]
          exact List.getElem_append_left hm
        | succ r' =>
          have hr' : r' < as.length := Nat.lt_of_succ_lt_succ hr
          simp only [List.getElem_cons_succ] at hm ⊢
          obtain ⟨hb', hEq'⟩ := ihGet r' hr' m hm
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          have hb : (f a).length + ((as.take r').map (fun x => (f x).length)).sum + m <
              ((a :: as).flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append]
            omega
          refine ⟨hb, ?_⟩
          simp only [List.flatMap_cons]
          have hge : (f a).length ≤
              (f a).length + ((as.take r').map (fun x => (f x).length)).sum + m := by omega
          rw [List.getElem_append_right hge]
          have hidx : (f a).length + ((as.take r').map (fun x => (f x).length)).sum + m -
              (f a).length = ((as.take r').map (fun x => (f x).length)).sum + m := by omega
          simpa only [hidx] using hEq'
      · intro i hi
        simp only [List.flatMap_cons, List.length_append] at hi
        by_cases hi_a : i < (f a).length
        · refine ⟨0, Nat.zero_lt_succ _, i, by simpa using hi_a, by simp⟩
        · have hi' : i - (f a).length < (as.flatMap f).length := by omega
          obtain ⟨r', hr', m, hm, hEq'⟩ := ihDecomp (i - (f a).length) hi'
          refine ⟨r' + 1, Nat.succ_lt_succ hr', m, by simpa using hm, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega

  let f_block : Fin M → List R3 := fun k => (tsOf k).map (fun t => γ (A_k k) (B_k k) t)
  let L_fin : List (Fin M) := List.finRange M
  let V_sub : List R3 := L_fin.flatMap f_block
  let Q : List (ℝ × ℝ) := V_sub.map Ψ
  let N : ℕ := V_sub.length
  let off : ℕ → ℕ := fun r => ((L_fin.take r).map (fun k => (f_block k).length)).sum

  have hQLenEq : Q.length = N := List.length_map _
  have hLfinLen : L_fin.length = M := List.length_finRange
  have hBlockLen : ∀ k : Fin M, (f_block k).length = (tsOf k).length :=
    fun k => List.length_map _
  have hBlockLen1 : ∀ k : Fin M, 1 ≤ (tsOf k).length :=
    fun k => (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).1

  have hGetIdx : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    intro α L i j _ _ h; subst h; rfl

  obtain ⟨hoff0_raw, hoffLen, hoffStep, hoffGe, hFlatGet, hFlatDecomp⟩ :=
    hFlatMapIdx L_fin f_block
  have hoff0 : off 0 = 0 := hoff0_raw

  have hLfinGet : ∀ (r : ℕ) (hr : r < L_fin.length),
      L_fin[r]'hr = ⟨r, hLfinLen ▸ hr⟩ := by
    intro r hr
    ext
    simp [L_fin, List.getElem_finRange]

  have hoffM : off M = N := by
    simpa only [hLfinLen] using hoffLen

  have hoffStepFin : ∀ k : Fin M, off (k.val + 1) = off k.val + (tsOf k).length := by
    intro k
    have hkL : k.val < L_fin.length := by rw [hLfinLen]; exact k.isLt
    have hst := hoffStep k.val hkL
    have hk_eq : L_fin[k.val]'hkL = k := by
      ext; simp [L_fin, List.getElem_finRange]
    rw [hk_eq, hBlockLen] at hst
    exact hst

  have hoffMono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ M → off r₁ ≤ off r₂ := by
    intro r₁ r₂ h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step b _ ih =>
      intro hb1
      have hb_lt : b < M := hb1
      have hprev := ih (Nat.le_of_lt hb_lt)
      have hst := hoffStepFin ⟨b, hb_lt⟩
      dsimp only at hst
      change off r₁ ≤ off (b + 1)
      omega

  have hN_ge_M : M ≤ N := by
    rw [← hoffM]
    have h1 : ∀ x ∈ L_fin, 1 ≤ (f_block x).length := by
      intro x _; rw [hBlockLen]; exact hBlockLen1 x
    exact hoffGe h1 M (le_of_eq hLfinLen.symm)

  have hQLen3 : 3 ≤ Q.length := by rw [hQLenEq]; omega

  have hCoordBound : ∀ (k : Fin M) (m : Fin (tsOf k).length), off k.val + m.val < N := by
    intro k m
    have h1 : off (k.val + 1) ≤ off M := hoffMono (Nat.succ_le_of_lt k.isLt) le_rfl
    have h2 := hoffStepFin k
    omega

  have hCoordQ : ∀ (k : Fin M) (m : Fin (tsOf k).length),
      Q[off k.val + m.val]'(by rw [hQLenEq]; exact hCoordBound k m) = Ψ (P_lo k m) := by
    intro k m
    have hkL : k.val < L_fin.length := by rw [hLfinLen]; exact k.isLt
    have hk_eq : L_fin[k.val]'hkL = k := by ext; simp [L_fin, List.getElem_finRange]
    have hm_f : m.val < (f_block (L_fin[k.val]'hkL)).length := by
      rw [hk_eq, hBlockLen]; exact m.isLt
    obtain ⟨hb, hget⟩ := hFlatGet k.val hkL m.val hm_f
    simp only [Q, List.getElem_map]
    rw [hget]
    have hDepGet : ∀ (x y : Fin M) (hxy : x = y) (mx : m.val < (f_block x).length)
        (my : m.val < (f_block y).length),
        (f_block x)[m.val]'mx = (f_block y)[m.val]'my := by
      intro x y hxy _ _; subst hxy; rfl
    rw [hDepGet (L_fin[k.val]'hkL) k hk_eq hm_f (by rw [hBlockLen]; exact m.isLt)]
    simp [f_block, P_lo]

  have hCoordUniq : ∀ (k₁ k₂ : Fin M) (m₁ : Fin (tsOf k₁).length) (m₂ : Fin (tsOf k₂).length),
      off k₁.val + m₁.val = off k₂.val + m₂.val → k₁ = k₂ := by
    intro k₁ k₂ m₁ m₂ hEq
    rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
    · exfalso
      have hle : off (k₁.val + 1) ≤ off k₂.val := hoffMono hlt (le_of_lt k₂.isLt)
      have hst := hoffStepFin k₁
      have hm1 := m₁.isLt
      omega
    · exact Fin.ext heq
    · exfalso
      have hle : off (k₂.val + 1) ≤ off k₁.val := hoffMono hgt (le_of_lt k₁.isLt)
      have hst := hoffStepFin k₂
      have hm2 := m₂.isLt
      omega

  have hCoordSurj : ∀ i : Fin N,
      ∃ (k : Fin M) (m : Fin (tsOf k).length), i.val = off k.val + m.val := by
    intro i
    obtain ⟨r, hr, m, hm, hi_eq⟩ := hFlatDecomp i.val i.isLt
    have hrM : r < M := by simpa [hLfinLen] using hr
    let k : Fin M := ⟨r, hrM⟩
    have hk_eq : L_fin[r]'hr = k := by ext; simp [L_fin, List.getElem_finRange, k]
    rw [hk_eq, hBlockLen] at hm
    exact ⟨k, ⟨m, hm⟩, hi_eq⟩

  
  have hSuccCoords : ∀ (k : Fin M) (m : Fin (tsOf k).length),
      (if hm : m.val + 1 < (tsOf k).length then
        (off k.val + m.val + 1) % N = off k.val + (m.val + 1) ∧
          P_hi k m = P_lo k ⟨m.val + 1, hm⟩
      else
        let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        (off k.val + m.val + 1) % N = off kn.val ∧
          P_hi k m = V_loop[kn.val]'kn.isLt ∧
          V_loop[kn.val]'kn.isLt = P_lo kn ⟨0, hBlockLen1 kn⟩) := by
    intro k m
    by_cases hm : m.val + 1 < (tsOf k).length
    · simp only [hm, ↓reduceDIte]
      have hltN : off k.val + m.val + 1 < N := by
        have h1 : off (k.val + 1) ≤ N := by
          rw [← hoffM]; exact hoffMono (Nat.succ_le_of_lt k.isLt) le_rfl
        have h2 := hoffStepFin k
        omega
      refine ⟨by rw [Nat.mod_eq_of_lt hltN]; omega, ?_⟩
      simp only [P_hi, P_lo, tHi, hm, ↓reduceDIte]
    · simp only [hm, ↓reduceDIte]
      let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have hm_end : m.val + 1 = (tsOf k).length := by have := m.isLt; omega
      have hsum_step : off k.val + m.val + 1 = off (k.val + 1) := by
        rw [hoffStepFin k]; omega
      have hmod_off : (off k.val + m.val + 1) % N = off kn.val := by
        rw [hsum_step]
        by_cases hk1 : k.val + 1 < M
        · have hkn_val : kn.val = k.val + 1 := Nat.mod_eq_of_lt hk1
          have hltN : off (k.val + 1) < N := by
            have h1 : off (k.val + 1 + 1) ≤ N := by
              rw [← hoffM]; exact hoffMono (Nat.succ_le_of_lt hk1) le_rfl
            have h2 := hoffStepFin ⟨k.val + 1, hk1⟩
            have h3 := hBlockLen1 ⟨k.val + 1, hk1⟩
            dsimp only at h2 h3
            omega
          rw [Nat.mod_eq_of_lt hltN, hkn_val]
        · have hk_end : k.val + 1 = M := by have := k.isLt; omega
          have hkn_val : kn.val = 0 := by simp [kn, hk_end]
          rw [hk_end, hoffM, Nat.mod_self, hkn_val, hoff0]
      have hPhi_B : P_hi k m = V_loop[kn.val]'kn.isLt := by
        simp only [P_hi, tHi, hm, ↓reduceDIte, hγ1]
        rfl
      have hPlo_kn0 : V_loop[kn.val]'kn.isLt = P_lo kn ⟨0, hBlockLen1 kn⟩ := by
        have hts0_kn := (hEdgeProps (A_k kn) (B_k kn) (hVLoopNe kn)).2.1 (hBlockLen1 kn)
        dsimp only [P_lo, tsOf]
        rw [hts0_kn, hγ0]
      exact ⟨hmod_off, hPhi_B, hPlo_kn0⟩

  have hSuccQ : ∀ (k : Fin M) (m : Fin (tsOf k).length),
      Q[(off k.val + m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) =
        Ψ (P_hi k m) := by
    intro k m
    have hsc := hSuccCoords k m
    by_cases hm : m.val + 1 < (tsOf k).length
    · simp only [hm, ↓reduceDIte] at hsc
      rcases hsc with ⟨hidx, hpt⟩
      have hidxQ : (off k.val + m.val + 1) % Q.length = off k.val + (m.val + 1) := by
        rwa [hQLenEq]
      have hget := hCoordQ k ⟨m.val + 1, hm⟩
      dsimp only at hget
      rw [hpt]
      exact (hGetIdx Q _ _ hidxQ).trans hget
    · simp only [hm, ↓reduceDIte] at hsc
      let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      rcases hsc with ⟨hidx, hpt1, hpt2⟩
      have hidxQ : (off k.val + m.val + 1) % Q.length = off kn.val + 0 := by
        rw [hQLenEq, hidx, add_zero]
      have hget := hCoordQ kn ⟨0, hBlockLen1 kn⟩
      dsimp only at hget
      rw [hpt1, hpt2]
      exact (hGetIdx Q _ _ hidxQ).trans hget

  have hQEdgeAt : ∀ (k : Fin M) (m : Fin (tsOf k).length),
      let idx := off k.val + m.val
      have hidx : idx < Q.length := by rw [hQLenEq]; exact hCoordBound k m
      segment ℝ (Q[idx]'hidx)
        (Q[(idx + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3))) =
        Ψ '' subSeg k m := by
    intro k m idx hidx
    rw [hCoordQ k m, hSuccQ k m, ← hSubSegPush k m]

  
  have hQEdges : polyEdgeSet2D Q = piChart '' loopSph := by
    have hLoopImg : piChart '' loopSph = ⋃ k : Fin M, Ψ '' segAt k := by
      dsimp only [loopSph]
      rw [Set.image_iUnion]
      congr 1
      ext k : 1
      exact (hΨ_img (segAt k)).symm
    rw [hLoopImg]
    ext y
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hy⟩
      obtain ⟨k, m, hi_eq⟩ := hCoordSurj ⟨i.val, hQLenEq ▸ i.isLt⟩
      dsimp only at hi_eq
      have hseg_eq : segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          Ψ '' subSeg k m := by
        have h1 : Q[i.val]'i.isLt =
            Q[off k.val + m.val]'(by rw [hQLenEq]; exact hCoordBound k m) :=
          hGetIdx Q _ _ hi_eq
        have h2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[(off k.val + m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
          hGetIdx Q _ _ (by rw [hi_eq])
        rw [h1, h2]
        exact hQEdgeAt k m
      rw [hseg_eq] at hy
      exact ⟨k, Set.image_mono (hSubSegSub k m) hy⟩
    · rintro ⟨k, hy⟩
      have hU := (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).2.2.2.2.1
      change y ∈ Ψ '' segment ℝ (A_k k) (B_k k) at hy
      rw [hU, Set.image_iUnion, Set.mem_iUnion] at hy
      rcases hy with ⟨m, hym⟩
      have hidx : off k.val + m.val < Q.length := by rw [hQLenEq]; exact hCoordBound k m
      refine ⟨⟨off k.val + m.val, hidx⟩, ?_⟩
      dsimp only
      rwa [hQEdgeAt k m]

  
  have hAdjBlockDisj : ∀ (k_i k_j : Fin M) (m_i : Fin (tsOf k_i).length)
      (m_j : Fin (tsOf k_j).length),
      (k_i.val + 1) % M = k_j.val →
      (off k_i.val + m_i.val + 1) % N ≠ off k_j.val + m_j.val →
      Disjoint (Ψ '' subSeg k_i m_i) (Ψ '' subSeg k_j m_j) := by
    intro k_i k_j m_i m_j hkn hne_succ
    rw [Set.disjoint_left]
    intro y hy_i hy_j
    let kn : Fin M := ⟨(k_i.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k_i.isLt)⟩
    have hkj_eq : k_j = kn := Fin.ext hkn.symm
    have hy_inter : y ∈ (Ψ '' segAt k_i) ∩ (Ψ '' segAt kn) :=
      ⟨Set.image_mono (hSubSegSub k_i m_i) hy_i,
       hkj_eq ▸ Set.image_mono (hSubSegSub k_j m_j) hy_j⟩
    have hy_vtx : y = Ψ (V_loop[kn.val]'kn.isLt) := hΨAdj k_i hy_inter
    rcases hy_i with ⟨x₁, hx₁_sub, hx₁_y⟩
    rcases hy_j with ⟨x₂, hx₂_sub, hx₂_y⟩
    have hx₁_B : x₁ = B_k k_i := by
      apply hInjΨ k_i (hSubSegSub k_i m_i hx₁_sub) (right_mem_segment ℝ _ _)
      exact hx₁_y.trans hy_vtx
    have hx₂_A : x₂ = A_k k_j := by
      apply hInjΨ k_j (hSubSegSub k_j m_j hx₂_sub) (left_mem_segment ℝ _ _)
      rw [hx₂_y, hy_vtx]
      exact congrArg (fun u : Fin M => Ψ (V_loop[u.val]'u.isLt)) hkj_eq.symm
    have hm_i_end : m_i.val + 1 = (tsOf k_i).length := by
      have hEnd := (hEdgeProps (A_k k_i) (B_k k_i) (hVLoopNe k_i)).2.2.2.2.2.2.2.2.2 m_i
      have hBin : B_k k_i ∈ subSeg k_i m_i := by rwa [← hx₁_B]
      dsimp only [subSeg, P_lo, P_hi, tsOf] at hBin
      exact hEnd.2.mp hBin
    have hm_j_zero : m_j.val = 0 := by
      have hEnd := (hEdgeProps (A_k k_j) (B_k k_j) (hVLoopNe k_j)).2.2.2.2.2.2.2.2.2 m_j
      have hAin : A_k k_j ∈ subSeg k_j m_j := by rwa [← hx₂_A]
      dsimp only [subSeg, P_lo, P_hi, tsOf] at hAin
      exact hEnd.1.mp hAin
    have hm_i_nlt : ¬ (m_i.val + 1 < (tsOf k_i).length) := by omega
    have hsc := hSuccCoords k_i m_i
    simp only [hm_i_nlt, ↓reduceDIte] at hsc
    have hsucc_eq : (off k_i.val + m_i.val + 1) % N = off k_j.val + m_j.val := by
      rw [hsc.1, hm_j_zero, add_zero, hkj_eq]
    exact hne_succ hsucc_eq

  
  have hSimpleQ : IsSimplePoly2D Q := by
    refine ⟨hQLen3, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, m, hi_eq⟩ := hCoordSurj ⟨i.val, hQLenEq ▸ i.isLt⟩
      dsimp only at hi_eq
      have h1 : Q[i.val]'i.isLt = Ψ (P_lo k m) :=
        (hGetIdx Q _ _ hi_eq).trans (hCoordQ k m)
      have h2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Ψ (P_hi k m) :=
        (hGetIdx Q _ _ (by rw [hi_eq])).trans (hSuccQ k m)
      rw [h1, h2]
      intro hEq
      have hPlo_in : P_lo k m ∈ segAt k := hSubSegSub k m (left_mem_segment ℝ _ _)
      have hPhi_in : P_hi k m ∈ segAt k := hSubSegSub k m (right_mem_segment ℝ _ _)
      have hP_eq := hInjΨ k hPlo_in hPhi_in hEq
      exact (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).2.2.2.2.2.1 m hP_eq
    · intro i
      obtain ⟨k, m, hi_eq⟩ := hCoordSurj ⟨i.val, hQLenEq ▸ i.isLt⟩
      dsimp only at hi_eq
      let i1_val : ℕ := (i.val + 1) % Q.length
      have hi1_lt : i1_val < Q.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hi2_mod : (i.val + 2) % Q.length = (i1_val + 1) % Q.length := by
        dsimp [i1_val]
        rw [Nat.mod_add_mod]
      have hSeg1 : segment ℝ (Q[i.val]'i.isLt) (Q[i1_val]'hi1_lt) = Ψ '' subSeg k m := by
        have h1 : Q[i.val]'i.isLt =
            Q[off k.val + m.val]'(by rw [hQLenEq]; exact hCoordBound k m) :=
          hGetIdx Q _ _ hi_eq
        have h2 : Q[i1_val]'hi1_lt =
            Q[(off k.val + m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
          hGetIdx Q _ _ (by dsimp [i1_val]; rw [hi_eq])
        rw [h1, h2]
        exact hQEdgeAt k m
      have hsc := hSuccCoords k m
      by_cases hm : m.val + 1 < (tsOf k).length
      · simp only [hm, ↓reduceDIte] at hsc
        let m' : Fin (tsOf k).length := ⟨m.val + 1, hm⟩
        have hi1_eq : i1_val = off k.val + m'.val := by
          dsimp [i1_val, m']
          rw [hi_eq, hQLenEq, hsc.1]
        have hSeg2 : segment ℝ (Q[i1_val]'hi1_lt)
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            Ψ '' subSeg k m' := by
          have h1 : Q[i1_val]'hi1_lt =
              Q[off k.val + m'.val]'(by rw [hQLenEq]; exact hCoordBound k m') :=
            hGetIdx Q _ _ hi1_eq
          have h2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[(off k.val + m'.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
            hGetIdx Q _ _ (by rw [hi2_mod, hi1_eq])
          rw [h1, h2]
          exact hQEdgeAt k m'
        have hQi1 : Q[i1_val]'hi1_lt = Ψ (P_lo k m') :=
          (hGetIdx Q _ _ hi1_eq).trans (hCoordQ k m')
        change segment ℝ (Q[i.val]'i.isLt) (Q[i1_val]'hi1_lt) ∩
          segment ℝ (Q[i1_val]'hi1_lt)
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          {Q[i1_val]'hi1_lt}
        rw [hSeg1, hSeg2, hQi1, ← (hInjΨ k).image_inter (hSubSegSub k m) (hSubSegSub k m')]
        rintro _ ⟨v, hv, rfl⟩
        have hv_eq : v = P_lo k m' :=
          (hEdgeProps (A_k k) (B_k k) (hVLoopNe k)).2.2.2.2.2.2.2.1 m m' rfl hv
        rw [hv_eq]
        exact rfl
      · simp only [hm, ↓reduceDIte] at hsc
        let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        let m0 : Fin (tsOf kn).length := ⟨0, hBlockLen1 kn⟩
        have hi1_eq : i1_val = off kn.val + m0.val := by
          dsimp [i1_val, m0, kn]
          rw [hi_eq, hQLenEq, hsc.1]
        have hSeg2 : segment ℝ (Q[i1_val]'hi1_lt)
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            Ψ '' subSeg kn m0 := by
          have h1 : Q[i1_val]'hi1_lt =
              Q[off kn.val + m0.val]'(by rw [hQLenEq]; exact hCoordBound kn m0) :=
            hGetIdx Q _ _ hi1_eq
          have h2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[(off kn.val + m0.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
            hGetIdx Q _ _ (by rw [hi2_mod, hi1_eq])
          rw [h1, h2]
          exact hQEdgeAt kn m0
        have hQi1 : Q[i1_val]'hi1_lt = Ψ (V_loop[kn.val]'kn.isLt) := by
          rw [(hGetIdx Q _ _ hi1_eq).trans (hCoordQ kn m0), ← hsc.2.2]
        change segment ℝ (Q[i.val]'i.isLt) (Q[i1_val]'hi1_lt) ∩
          segment ℝ (Q[i1_val]'hi1_lt)
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          {Q[i1_val]'hi1_lt}
        rw [hSeg1, hSeg2, hQi1]
        intro y hy
        exact hΨAdj k ⟨Set.image_mono (hSubSegSub k m) hy.1,
          Set.image_mono (hSubSegSub kn m0) hy.2⟩
    · intro i j hij hi1 hj1
      obtain ⟨k_i, m_i, hi_eq⟩ := hCoordSurj ⟨i.val, hQLenEq ▸ i.isLt⟩
      obtain ⟨k_j, m_j, hj_eq⟩ := hCoordSurj ⟨j.val, hQLenEq ▸ j.isLt⟩
      dsimp only at hi_eq hj_eq
      have hSeg_i : segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          Ψ '' subSeg k_i m_i := by
        have h1 : Q[i.val]'i.isLt =
            Q[off k_i.val + m_i.val]'(by rw [hQLenEq]; exact hCoordBound k_i m_i) :=
          hGetIdx Q _ _ hi_eq
        have h2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[(off k_i.val + m_i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
          hGetIdx Q _ _ (by rw [hi_eq])
        rw [h1, h2]
        exact hQEdgeAt k_i m_i
      have hSeg_j : segment ℝ (Q[j.val]'j.isLt)
          (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) =
          Ψ '' subSeg k_j m_j := by
        have h1 : Q[j.val]'j.isLt =
            Q[off k_j.val + m_j.val]'(by rw [hQLenEq]; exact hCoordBound k_j m_j) :=
          hGetIdx Q _ _ hj_eq
        have h2 : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            Q[(off k_j.val + m_j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) :=
          hGetIdx Q _ _ (by rw [hj_eq])
        rw [h1, h2]
        exact hQEdgeAt k_j m_j
      rw [hSeg_i, hSeg_j]
      by_cases hk_eq : k_i = k_j
      · subst hk_eq
        have hmi_ne : m_i.val ≠ m_j.val := by
          intro hmeq; apply hij; rw [hi_eq, hj_eq, hmeq]
        have hmi1_ne : m_i.val + 1 ≠ m_j.val := by
          intro hmeq
          have hm_lt : m_i.val + 1 < (tsOf k_i).length := by rw [hmeq]; exact m_j.isLt
          have hsc := hSuccCoords k_i m_i
          simp only [hm_lt, ↓reduceDIte] at hsc
          apply hi1
          rw [hi_eq, hj_eq, hQLenEq, hsc.1, hmeq]
        have hmj1_ne : m_j.val + 1 ≠ m_i.val := by
          intro hmeq
          have hm_lt : m_j.val + 1 < (tsOf k_i).length := by rw [hmeq]; exact m_i.isLt
          have hsc := hSuccCoords k_i m_j
          simp only [hm_lt, ↓reduceDIte] at hsc
          apply hj1
          rw [hj_eq, hi_eq, hQLenEq, hsc.1, hmeq]
        have hDisjSub : Disjoint (subSeg k_i m_i) (subSeg k_i m_j) := by
          rcases lt_or_gt_of_ne hmi_ne with hlt | hgt
          · have hlt2 : m_i.val + 1 < m_j.val := by omega
            exact (hEdgeProps (A_k k_i) (B_k k_i) (hVLoopNe k_i)).2.2.2.2.2.2.2.2.1 m_i m_j hlt2
          · have hgt2 : m_j.val + 1 < m_i.val := by omega
            exact ((hEdgeProps (A_k k_i) (B_k k_i) (hVLoopNe k_i)).2.2.2.2.2.2.2.2.1 m_j m_i hgt2).symm
        exact Disjoint.image hDisjSub (hInjΨ k_i) (hSubSegSub k_i m_i) (hSubSegSub k_i m_j)
      · by_cases hk_adj1 : (k_i.val + 1) % M = k_j.val
        · refine hAdjBlockDisj k_i k_j m_i m_j hk_adj1 ?_
          rwa [← hi_eq, ← hj_eq, ← hQLenEq]
        · by_cases hk_adj2 : (k_j.val + 1) % M = k_i.val
          · refine (hAdjBlockDisj k_j k_i m_j m_i hk_adj2 ?_).symm
            rwa [← hj_eq, ← hi_eq, ← hQLenEq]
          · have hk_val_ne : k_i.val ≠ k_j.val := fun h => hk_eq (Fin.ext h)
            exact (hΨDisj k_i k_j hk_val_ne hk_adj1 hk_adj2).mono
              (Set.image_mono (hSubSegSub k_i m_i)) (Set.image_mono (hSubSegSub k_j m_j))

  
  let k0 : Fin M := ⟨0, by omega⟩
  have hAk0 : A_k k0 = A₀ := rfl
  have hBk0 : B_k k0 = B₀ := by
    dsimp only [B_k, B₀, k0]
    have hmod01 : (0 + 1) % M = 1 := Nat.mod_eq_of_lt (by omega)
    exact hGetIdx V_loop _ _ hmod01

  let m0_0 : Fin (tsOf k0).length := ⟨0, hBlockLen1 k0⟩
  let t₁ : ℝ := tHi (tsOf k0) 0
  have ht0_eq0 : (tsOf k0)[0]'(hBlockLen1 k0) = 0 :=
    (hEdgeProps (A_k k0) (B_k k0) (hVLoopNe k0)).2.1 (hBlockLen1 k0)
  have ht1_bounds := (hEdgeProps (A_k k0) (B_k k0) (hVLoopNe k0)).2.2.2.1 0 (hBlockLen1 k0)
  have ht1_pos : 0 < t₁ := by dsimp [t₁]; linarith [ht0_eq0, ht1_bounds.2.1]
  have ht1_le1 : t₁ ≤ 1 := ht1_bounds.2.2

  let X₀ : R3 := A₀
  let X₁ : R3 := (1 - t₁) • A₀ + t₁ • B₀

  have hPlo0_eq : P_lo k0 m0_0 = X₀ := by
    dsimp [P_lo, m0_0, X₀]
    rw [ht0_eq0, hγ0, hAk0]

  have hPhi0_eq : P_hi k0 m0_0 = X₁ := by
    dsimp [P_hi, m0_0, X₁, t₁, γ]
    rw [hAk0, hBk0]

  have hQ0_eq : Q[0]'(by omega) = Ψ X₀ := by
    have h0idx : off k0.val + m0_0.val = 0 := by simp [k0, m0_0, hoff0]
    exact (hGetIdx Q _ _ h0idx.symm).trans ((hCoordQ k0 m0_0).trans (by rw [hPlo0_eq]))

  have hQ1_eq : Q[1]'(by omega) = Ψ X₁ := by
    have h1idx : (off k0.val + m0_0.val + 1) % Q.length = 1 := by
      have h01 : off k0.val + m0_0.val + 1 = 1 := by simp [k0, m0_0, hoff0]
      rw [h01]
      exact Nat.mod_eq_of_lt (by omega)
    exact (hGetIdx Q _ _ h1idx.symm).trans ((hSuccQ k0 m0_0).trans (by rw [hPhi0_eq]))

  let q₀ : ℝ × ℝ := Ψ X₀
  let q₁ : ℝ × ℝ := Ψ X₁

  have hBaseImg : Ψ '' segment ℝ X₀ X₁ = segment ℝ q₀ q₁ := by
    simpa only [subSeg, hPlo0_eq, hPhi0_eq, q₀, q₁] using hSubSegPush k0 m0_0

  have hBaseConeSign : ∀ n ∈ conePlanes,
      (∀ v ∈ segment ℝ X₀ X₁, inner ℝ n v ≤ 0) ∨
      (∀ v ∈ segment ℝ X₀ X₁, 0 ≤ inner ℝ n v) := by
    intro n hn
    have hs := (hEdgeProps (A_k k0) (B_k k0) (hVLoopNe k0)).2.2.2.2.2.2.1 m0_0 n hn
    change (∀ v ∈ segment ℝ (P_lo k0 m0_0) (P_hi k0 m0_0), inner ℝ n v ≤ 0) ∨
      (∀ v ∈ segment ℝ (P_lo k0 m0_0) (P_hi k0 m0_0), 0 ≤ inner ℝ n v) at hs
    simpa only [hPlo0_eq, hPhi0_eq] using hs

  let s_mid : ℝ := t₁ / 2
  have hs0 : 0 < s_mid := by dsimp [s_mid]; linarith
  have hs1 : s_mid < 1 := by dsimp [s_mid]; linarith
  let V_mid : R3 := (1 - s_mid) • A₀ + s_mid • B₀

  have hVmid_eq : V_mid = (1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • X₁ := by
    ext j
    simp only [V_mid, X₀, X₁, s_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  let stepEps : R3 → ℝ → ℝ := fun n acc =>
    if inner ℝ n V_mid = 0 then acc
    else min acc (|inner ℝ n V_mid| /
      (2 * (1 + |inner ℝ n (V_pos - V_mid)| + |inner ℝ n (V_neg - V_mid)|)))
  let ε : ℝ := conePlanes.foldr stepEps (1 / 8)

  have hFoldEps : ∀ L : List R3,
      0 < L.foldr stepEps (1 / 8) ∧
      L.foldr stepEps (1 / 8) ≤ 1 / 8 ∧
      ∀ n ∈ L, inner ℝ n V_mid ≠ 0 →
        L.foldr stepEps (1 / 8) ≤ |inner ℝ n V_mid| /
          (2 * (1 + |inner ℝ n (V_pos - V_mid)| + |inner ℝ n (V_neg - V_mid)|)) := by
    intro L
    induction L with
    | nil =>
      refine ⟨by norm_num, le_rfl, ?_⟩
      intro n hn; simp at hn
    | cons m ms ih =>
      rcases ih with ⟨ih_pos, ih_le, ih_mem⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.foldr_cons, stepEps]
        split_ifs with hz
        · exact ih_pos
        · refine lt_min ih_pos (div_pos (abs_pos.mpr hz) ?_)
          linarith [abs_nonneg (inner ℝ m (V_pos - V_mid)), abs_nonneg (inner ℝ m (V_neg - V_mid))]
      · simp only [List.foldr_cons, stepEps]
        split_ifs
        · exact ih_le
        · exact le_trans (min_le_left _ _) ih_le
      · intro n hn hnz
        simp only [List.foldr_cons, stepEps]
        rcases List.mem_cons.mp hn with rfl | htail
        · simp only [hnz, ↓reduceIte]
          exact min_le_right _ _
        · have hprev := ih_mem n htail hnz
          split_ifs
          · exact hprev
          · exact le_trans (min_le_left _ _) hprev

  obtain ⟨hε0, hε_le, hε_bound⟩ := hFoldEps conePlanes

  
  have hWedgeTri : ∀ (V_s : R3), (V_s = V_pos ∨ V_s = V_neg) →
      let V_e := (1 - ε) • V_mid + ε • V_s
      let H_s := convexHull ℝ ({X₀, X₁, V_e} : Set R3)
      let p_s := Ψ V_e
      (Ψ '' H_s = triHull2D (q₀, q₁, p_s)) ∧
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 < γ → α + β + γ = 1 →
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∈ S_dom ∧
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∉ loopSph) ∧
      (0 < det3Vec A₀ B₀ V_s → 0 < det2D (q₁ - q₀) (p_s - q₀)) ∧
      (det3Vec A₀ B₀ V_s < 0 → det2D (q₁ - q₀) (p_s - q₀) < 0) := by
    intro V_s hVs V_e H_s p_s
    have hBaryExpand : ∀ α β γ : ℝ,
        α • X₀ + β • X₁ + γ • V_e =
          (α + β * (1 - t₁) + γ * (1 - ε) * (1 - s_mid)) • A₀ +
          (β * t₁ + γ * (1 - ε) * s_mid) • B₀ +
          (γ * ε) • V_s := by
      intro α β γ
      ext j
      simp only [X₀, X₁, V_e, V_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hH_sdom : ∀ v ∈ H_s, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom := by
      intro v hv
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hConv3 X₀ X₁ V_e v).mp hv
      rw [hBaryExpand]
      let c₀ : ℝ := α + β * (1 - t₁) + γ * (1 - ε) * (1 - s_mid)
      let c₁ : ℝ := β * t₁ + γ * (1 - ε) * s_mid
      let c₂ : ℝ := γ * ε
      have hc₀ : 0 ≤ c₀ := by
        dsimp [c₀]
        have h1 : 0 ≤ β * (1 - t₁) := mul_nonneg hβ (by linarith)
        have h2 : 0 ≤ γ * (1 - ε) * (1 - s_mid) :=
          mul_nonneg (mul_nonneg hγ (by linarith)) (by linarith)
        linarith
      have hc₁ : 0 ≤ c₁ := by
        dsimp [c₁]
        have h1 : 0 ≤ β * t₁ := mul_nonneg hβ (le_of_lt ht1_pos)
        have h2 : 0 ≤ γ * (1 - ε) * s_mid :=
          mul_nonneg (mul_nonneg hγ (by linarith)) (le_of_lt hs0)
        linarith
      have hc₂ : 0 ≤ c₂ := mul_nonneg hγ (le_of_lt hε0)
      have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp [c₀, c₁, c₂]; nlinarith
      have hc₂_le : c₂ ≤ 1 / 4 := by dsimp [c₂]; nlinarith
      have hw := hWedgeSdom c₀ c₁ c₂ hc₀ hc₁ hc₂ hc_sum hc₂_le
      rcases hVs with rfl | rfl
      · exact hw.1
      · exact hw.2
    have hGammaPosAvoid : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 < γ → α + β + γ = 1 →
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∈ S_dom ∧
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∉ loopSph := by
      intro α β γ hα hβ hγ_pos hsum
      have hv_H : α • X₀ + β • X₁ + γ • V_e ∈ H_s :=
        (hConv3 X₀ X₁ V_e _).mpr ⟨α, β, γ, hα, hβ, le_of_lt hγ_pos, hsum, rfl⟩
      refine ⟨(hH_sdom _ hv_H).2, ?_⟩
      rw [hBaryExpand]
      let c₀ : ℝ := α + β * (1 - t₁) + γ * (1 - ε) * (1 - s_mid)
      let c₁ : ℝ := β * t₁ + γ * (1 - ε) * s_mid
      let c₂ : ℝ := γ * ε
      have hc₀_pos : 0 < c₀ := by
        dsimp [c₀]
        have h1 : 0 ≤ β * (1 - t₁) := mul_nonneg hβ (by linarith)
        have h2 : 0 < γ * (1 - ε) * (1 - s_mid) :=
          mul_pos (mul_pos hγ_pos (by linarith)) (by linarith)
        linarith
      have hc₁_pos : 0 < c₁ := by
        dsimp [c₁]
        have h1 : 0 ≤ β * t₁ := mul_nonneg hβ (le_of_lt ht1_pos)
        have h2 : 0 < γ * (1 - ε) * s_mid :=
          mul_pos (mul_pos hγ_pos (by linarith)) hs0
        linarith
      have hc₂_pos : 0 < c₂ := mul_pos hγ_pos hε0
      have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp [c₀, c₁, c₂]; nlinarith
      have hc₂_le : c₂ ≤ 1 / 4 := by dsimp [c₂]; nlinarith
      have hw := hWedgeNotLoop c₀ c₁ c₂ hc₀_pos hc₁_pos hc₂_pos hc_sum hc₂_le
      rcases hVs with rfl | rfl
      · exact hw.1
      · exact hw.2
    have hH_sign : ∀ n ∈ conePlanes,
        (∀ v ∈ H_s, inner ℝ n v ≤ 0) ∨ (∀ v ∈ H_s, 0 ≤ inner ℝ n v) := by
      intro n hn
      let l₀ : ℝ := inner ℝ n X₀
      let l₁ : ℝ := inner ℝ n X₁
      let l_m : ℝ := inner ℝ n V_mid
      let l_e : ℝ := inner ℝ n V_e
      have hlm_eq : l_m = (l₀ + l₁) / 2 := by
        dsimp [l_m, l₀, l₁]
        rw [hVmid_eq, inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hVe_shift : V_e = V_mid + ε • (V_s - V_mid) := by
        ext j
        simp only [V_e, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hle_eq : l_e = l_m + ε * inner ℝ n (V_s - V_mid) := by
        dsimp [l_e, l_m]
        rw [hVe_shift, inner_add_right, inner_smul_right]
      have hBaseEnds : (l₀ ≤ 0 ∧ l₁ ≤ 0) ∨ (0 ≤ l₀ ∧ 0 ≤ l₁) := by
        rcases hBaseConeSign n hn with hle | hge
        · exact Or.inl ⟨hle X₀ (left_mem_segment ℝ _ _), hle X₁ (right_mem_segment ℝ _ _)⟩
        · exact Or.inr ⟨hge X₀ (left_mem_segment ℝ _ _), hge X₁ (right_mem_segment ℝ _ _)⟩
      have hVertSigns : (l₀ ≤ 0 ∧ l₁ ≤ 0 ∧ l_e ≤ 0) ∨ (0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l_e) := by
        rcases lt_trichotomy l_m 0 with hlm_neg | hlm_zero | hlm_pos
        · left
          have hl01 : l₀ ≤ 0 ∧ l₁ ≤ 0 := by
            rcases hBaseEnds with h | h
            · exact h
            · exfalso; linarith
          have hlm_ne : l_m ≠ 0 := ne_of_lt hlm_neg
          have hbd := hε_bound n hn hlm_ne
          let K : ℝ := 1 + |inner ℝ n (V_pos - V_mid)| + |inner ℝ n (V_neg - V_mid)|
          have hK_pos : 0 < K := by
            dsimp [K]
            linarith [abs_nonneg (inner ℝ n (V_pos - V_mid)), abs_nonneg (inner ℝ n (V_neg - V_mid))]
          have hVs_le_K : |inner ℝ n (V_s - V_mid)| ≤ K := by
            dsimp [K]
            rcases hVs with hEq | hEq <;> rw [hEq] <;>
              linarith [abs_nonneg (inner ℝ n (V_pos - V_mid)), abs_nonneg (inner ℝ n (V_neg - V_mid))]
          have habs_prod : |ε * inner ℝ n (V_s - V_mid)| ≤ (-l_m) / 2 := by
            rw [abs_mul, abs_of_pos hε0]
            have h1 : ε * |inner ℝ n (V_s - V_mid)| ≤ ε * K :=
              mul_le_mul_of_nonneg_left hVs_le_K (le_of_lt hε0)
            have h2 : ε * K ≤ (|l_m| / (2 * K)) * K :=
              mul_le_mul_of_nonneg_right hbd (le_of_lt hK_pos)
            have h3 : (|l_m| / (2 * K)) * K = (-l_m) / 2 := by
              rw [abs_of_neg hlm_neg]
              field_simp [ne_of_gt hK_pos]
            linarith
          have hshift_hi : ε * inner ℝ n (V_s - V_mid) ≤ (-l_m) / 2 := (abs_le.mp habs_prod).2
          exact ⟨hl01.1, hl01.2, by linarith⟩
        · have hl0 : l₀ = 0 := by rcases hBaseEnds with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          have hl1 : l₁ = 0 := by rcases hBaseEnds with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          rcases le_total l_e 0 with hle0 | hge0
          · exact Or.inl ⟨le_of_eq hl0, le_of_eq hl1, hle0⟩
          · exact Or.inr ⟨le_of_eq hl0.symm, le_of_eq hl1.symm, hge0⟩
        · right
          have hl01 : 0 ≤ l₀ ∧ 0 ≤ l₁ := by
            rcases hBaseEnds with h | h
            · exfalso; linarith
            · exact h
          have hlm_ne : l_m ≠ 0 := ne_of_gt hlm_pos
          have hbd := hε_bound n hn hlm_ne
          let K : ℝ := 1 + |inner ℝ n (V_pos - V_mid)| + |inner ℝ n (V_neg - V_mid)|
          have hK_pos : 0 < K := by
            dsimp [K]
            linarith [abs_nonneg (inner ℝ n (V_pos - V_mid)), abs_nonneg (inner ℝ n (V_neg - V_mid))]
          have hVs_le_K : |inner ℝ n (V_s - V_mid)| ≤ K := by
            dsimp [K]
            rcases hVs with hEq | hEq <;> rw [hEq] <;>
              linarith [abs_nonneg (inner ℝ n (V_pos - V_mid)), abs_nonneg (inner ℝ n (V_neg - V_mid))]
          have habs_prod : |ε * inner ℝ n (V_s - V_mid)| ≤ l_m / 2 := by
            rw [abs_mul, abs_of_pos hε0]
            have h1 : ε * |inner ℝ n (V_s - V_mid)| ≤ ε * K :=
              mul_le_mul_of_nonneg_left hVs_le_K (le_of_lt hε0)
            have h2 : ε * K ≤ (|l_m| / (2 * K)) * K :=
              mul_le_mul_of_nonneg_right hbd (le_of_lt hK_pos)
            have h3 : (|l_m| / (2 * K)) * K = l_m / 2 := by
              rw [abs_of_pos hlm_pos]
              field_simp [ne_of_gt hK_pos]
            linarith
          have hshift_lo : -(l_m / 2) ≤ ε * inner ℝ n (V_s - V_mid) := (abs_le.mp habs_prod).1
          exact ⟨hl01.1, hl01.2, by linarith⟩
      rcases hVertSigns with ⟨h0, h1, he⟩ | ⟨h0, h1, he⟩
      · left
        intro v hv
        obtain ⟨α, β, γ, hα, hβ, hγ, _, rfl⟩ := (hConv3 X₀ X₁ V_e v).mp hv
        have hexp : inner ℝ n (α • X₀ + β • X₁ + γ • V_e) = α * l₀ + β * l₁ + γ * l_e := by
          dsimp [l₀, l₁, l_e]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        rw [hexp]
        nlinarith
      · right
        intro v hv
        obtain ⟨α, β, γ, hα, hβ, hγ, _, rfl⟩ := (hConv3 X₀ X₁ V_e v).mp hv
        have hexp : inner ℝ n (α • X₀ + β • X₁ + γ • V_e) = α * l₀ + β * l₁ + γ * l_e := by
          dsimp [l₀, l₁, l_e]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        rw [hexp]
        nlinarith
    have hDetScale : det3Vec X₀ X₁ V_e = t₁ * ε * det3Vec A₀ B₀ V_s := by
      dsimp [X₀, X₁, V_e, V_mid]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hCT := hConeTri X₀ X₁ V_e hH_sdom hH_sign
    refine ⟨?_, hGammaPosAvoid, ?_, ?_⟩
    · simpa only [← hΨ_img] using hCT.1
    · intro hPos
      apply hCT.2.2.1
      rw [hDetScale]
      exact mul_pos (mul_pos ht1_pos hε0) hPos
    · intro hNeg
      apply hCT.2.2.2
      rw [hDetScale]
      exact mul_neg_of_pos_of_neg (mul_pos ht1_pos hε0) hNeg

  let V_p : R3 := (1 - ε) • V_mid + ε • V_pos
  let V_m : R3 := (1 - ε) • V_mid + ε • V_neg
  let p_pos : ℝ × ℝ := Ψ V_p
  let p_neg : ℝ × ℝ := Ψ V_m

  obtain ⟨hHullPos, hAvoidPos, hDet2Pos_fn, _⟩ := hWedgeTri V_pos (Or.inl rfl)
  obtain ⟨hHullNeg, hAvoidNeg, _, hDet2Neg_fn⟩ := hWedgeTri V_neg (Or.inr rfl)
  have hDet2Pos : 0 < det2D (q₁ - q₀) (p_pos - q₀) := hDet2Pos_fn hDetPos
  have hDet2Neg : det2D (q₁ - q₀) (p_neg - q₀) < 0 := hDet2Neg_fn hDetNeg

  
  have hq01_ne : q₀ ≠ q₁ := by
    have hne0 := hSimpleQ.2.1 ⟨0, by omega⟩
    dsimp only at hne0
    have hmod1 : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hQ1' : Q[(0 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) = q₁ :=
      (hGetIdx Q _ _ hmod1).trans hQ1_eq
    rwa [hQ0_eq, hQ1'] at hne0

  let mid2 : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
  let n_L : ℝ × ℝ := (-(q₁.2 - q₀.2), q₁.1 - q₀.1)

  have hL2_pos : 0 < (q₁.1 - q₀.1) ^ 2 + (q₁.2 - q₀.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : q₁.1 - q₀.1 = 0 := by nlinarith [sq_nonneg (q₁.1 - q₀.1), sq_nonneg (q₁.2 - q₀.2)]
    have h2 : q₁.2 - q₀.2 = 0 := by nlinarith [sq_nonneg (q₁.1 - q₀.1), sq_nonneg (q₁.2 - q₀.2)]
    apply hq01_ne
    ext <;> linarith

  have hSideConst : ∀ (κ : ℝ) (V_e : R3),
      (κ = 1 ∨ κ = -1) →
      let p_s := Ψ V_e
      Ψ '' convexHull ℝ ({X₀, X₁, V_e} : Set R3) = triHull2D (q₀, q₁, p_s) →
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 < γ → α + β + γ = 1 →
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∈ S_dom ∧
        cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) ∉ loopSph) →
      0 < κ * det2D (q₁ - q₀) (p_s - q₀) →
      ∃ δ_s : ℝ, 0 < δ_s ∧ ∀ δ : ℝ, 0 < δ → δ < δ_s →
        wRay Q (mid2 + (κ * δ) • n_L) = wRay Q p_s := by
    intro κ V_e hκ p_s hImgTri hAvoidSide hκD
    let D : ℝ := det2D (q₁ - q₀) (p_s - q₀)
    have hD_ne : D ≠ 0 := by
      intro hD0
      change 0 < κ * D at hκD
      rw [hD0, mul_zero] at hκD
      exact lt_irrefl 0 hκD
    let c_e : ℝ := det2D (κ • n_L) (p_s - mid2) / D
    let c_w : ℝ := det2D (q₁ - q₀) (κ • n_L) / D
    have hce_D : c_e * D = det2D (κ • n_L) (p_s - mid2) := div_mul_cancel₀ _ hD_ne
    have hcw_D : c_w * D = det2D (q₁ - q₀) (κ • n_L) := div_mul_cancel₀ _ hD_ne
    have hcw_pos : 0 < c_w := by
      have hcw_eq : c_w = ((q₁.1 - q₀.1) ^ 2 + (q₁.2 - q₀.2) ^ 2) / (κ * D) := by
        have hκD_ne : κ * D ≠ 0 := ne_of_gt hκD
        apply mul_right_cancel₀ hκD_ne
        rw [div_mul_cancel₀ _ hκD_ne]
        have hmul : c_w * (κ * D) = κ * (c_w * D) := by ring
        rw [hmul, hcw_D]
        rcases hκ with rfl | rfl <;> (dsimp [n_L, det2D]; ring)
      rw [hcw_eq]
      exact div_pos hL2_pos hκD
    let K_c : ℝ := 1 + |c_w| + |c_e|
    have hKc_pos : 0 < K_c := by
      dsimp [K_c]; linarith [abs_nonneg c_w, abs_nonneg c_e]
    let δ_s : ℝ := 1 / (4 * K_c)
    refine ⟨δ_s, div_pos zero_lt_one (by linarith), ?_⟩
    intro δ hδ0 hδ_lt
    have hδ_prod : δ * K_c < 1 / 4 := by
      have h1 : δ * (4 * K_c) < 1 := (lt_div_iff₀ (by linarith)).mp hδ_lt
      linarith
    have hδ_cw : δ * |c_w| < 1 / 4 := by
      have : |c_w| ≤ K_c := by dsimp [K_c]; linarith [abs_nonneg c_e]
      nlinarith
    have hδ_ce : δ * |c_e| < 1 / 4 := by
      have : |c_e| ≤ K_c := by dsimp [K_c]; linarith [abs_nonneg c_w]
      nlinarith
    have hcw_hi : δ * c_w < 1 / 4 := by
      linarith [le_abs_self c_w, mul_le_mul_of_nonneg_left (le_abs_self c_w) (le_of_lt hδ0)]
    have hce_abs : -(1 / 4) < δ * c_e ∧ δ * c_e < 1 / 4 := by
      have habs : |δ * c_e| < 1 / 4 := by rwa [abs_mul, abs_of_pos hδ0]
      exact abs_lt.mp habs
    let α_δ : ℝ := (1 - δ * c_w) / 2 - δ * c_e
    let β_δ : ℝ := (1 - δ * c_w) / 2 + δ * c_e
    let γ_δ : ℝ := δ * c_w
    have hα_pos : 0 < α_δ := by dsimp [α_δ]; linarith [hce_abs.2]
    have hβ_pos : 0 < β_δ := by dsimp [β_δ]; linarith [hce_abs.1]
    have hγ_pos : 0 < γ_δ := mul_pos hδ0 hcw_pos
    have hsum_δ : α_δ + β_δ + γ_δ = 1 := by dsimp [α_δ, β_δ, γ_δ]; ring
    have hPtEq : mid2 + (κ * δ) • n_L = α_δ • q₀ + β_δ • q₁ + γ_δ • p_s := by
      ext
      · apply mul_right_cancel₀ hD_ne
        have hlin : (α_δ • q₀ + β_δ • q₁ + γ_δ • p_s).1 * D =
            ((q₀.1 + q₁.1) / 2) * D +
            (-(δ / 2) * q₀.1 - (δ / 2) * q₁.1 + δ * p_s.1) * (c_w * D) +
            (-δ * q₀.1 + δ * q₁.1) * (c_e * D) := by
          dsimp [α_δ, β_δ, γ_δ]; ring
        rw [hlin, hcw_D, hce_D]
        dsimp [mid2, n_L, D, det2D]
        ring
      · apply mul_right_cancel₀ hD_ne
        have hlin : (α_δ • q₀ + β_δ • q₁ + γ_δ • p_s).2 * D =
            ((q₀.2 + q₁.2) / 2) * D +
            (-(δ / 2) * q₀.2 - (δ / 2) * q₁.2 + δ * p_s.2) * (c_w * D) +
            (-δ * q₀.2 + δ * q₁.2) * (c_e * D) := by
          dsimp [α_δ, β_δ, γ_δ]; ring
        rw [hlin, hcw_D, hce_D]
        dsimp [mid2, n_L, D, det2D]
        ring
    let S_seg : Set (ℝ × ℝ) := segment ℝ (mid2 + (κ * δ) • n_L) p_s
    have hDisjSeg : Disjoint S_seg (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro z hz hz_edge
      dsimp only [S_seg] at hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
      let w₀ : ℝ := (1 - s) * α_δ
      let w₁ : ℝ := (1 - s) * β_δ
      let w₂ : ℝ := (1 - s) * γ_δ + s
      have hw₀ : 0 ≤ w₀ := mul_nonneg (by linarith) (le_of_lt hα_pos)
      have hw₁ : 0 ≤ w₁ := mul_nonneg (by linarith) (le_of_lt hβ_pos)
      have hw₂_pos : 0 < w₂ := by dsimp [w₂]; nlinarith
      have hw_sum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂]; nlinarith
      have hz_bary : (1 - s) • (mid2 + (κ * δ) • n_L) + s • p_s =
          w₀ • q₀ + w₁ • q₁ + w₂ • p_s := by
        rw [hPtEq]
        ext <;> simp [w₀, w₁, w₂] <;> ring
      have hz_in_tri : w₀ • q₀ + w₁ • q₁ + w₂ • p_s ∈ triHull2D (q₀, q₁, p_s) :=
        (hConv3 q₀ q₁ p_s _).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, le_of_lt hw₂_pos, hw_sum, rfl⟩
      have hz_det_ne : det2D (q₁ - q₀) ((w₀ • q₀ + w₁ • q₁ + w₂ • p_s) - q₀) ≠ 0 := by
        have hw₀_sub : w₀ = 1 - w₁ - w₂ := by linarith
        have hdet_w : det2D (q₁ - q₀) ((w₀ • q₀ + w₁ • q₁ + w₂ • p_s) - q₀) = w₂ * D := by
          rw [hw₀_sub]
          dsimp [D, det2D]
          ring
        rw [hdet_w]
        exact mul_ne_zero (ne_of_gt hw₂_pos) hD_ne
      have hz_not_base : w₀ • q₀ + w₁ • q₁ + w₂ • p_s ∉ segment ℝ q₀ q₁ := by
        intro hz_seg
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨θ, _, hθ_eq⟩
        apply hz_det_ne
        rw [← hθ_eq]
        simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [← hImgTri] at hz_in_tri
      rcases hz_in_tri with ⟨v, hv_H, hv_z⟩
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum_v, rfl⟩ := (hConv3 X₀ X₁ V_e v).mp hv_H
      have hγ_pos_v : 0 < γ := by
        rcases eq_or_lt_of_le hγ with hγ0 | hpos
        · exfalso
          subst hγ0
          have hv_seg : α • X₀ + β • X₁ + (0 : ℝ) • V_e ∈ segment ℝ X₀ X₁ := by
            rw [segment_eq_image]
            have hα_eq : α = 1 - β := by linarith
            exact ⟨β, ⟨hβ, by linarith⟩, by rw [hα_eq, zero_smul, add_zero]⟩
          exact hz_not_base (hv_z ▸ hBaseImg ▸ Set.mem_image_of_mem Ψ hv_seg)
        · exact hpos
      obtain ⟨hv_sdom, hv_not_loop⟩ := hAvoidSide α β γ hα hβ hγ_pos_v hsum_v
      dsimp only at hz_edge
      rw [hz_bary, hQEdges] at hz_edge
      rcases hz_edge with ⟨q_l, hq_loop, hq_eq⟩
      have hq_v_eq : q_l = cubeSphereProj ρ (α • X₀ + β • X₁ + γ • V_e) :=
        hInjChart (hLoopSubSdom hq_loop) hv_sdom (hq_eq.trans hv_z.symm)
      exact hv_not_loop (hq_v_eq ▸ hq_loop)
    exact hWind.2.2.1 Q hQLen3 S_seg (convex_segment _ _).isPreconnected hDisjSeg
      _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)

  obtain ⟨δ_pos, hδ_pos, hConstPos⟩ :=
    hSideConst 1 V_p (Or.inl rfl) hHullPos hAvoidPos (by linarith)
  obtain ⟨δ_neg, hδ_neg, hConstNeg⟩ :=
    hSideConst (-1) V_m (Or.inr rfl) hHullNeg hAvoidNeg (by linarith)

  obtain ⟨δ_wind, hδ_wind_pos, hWindJump⟩ := hWind.2.2.2.1 Q hSimpleQ ⟨0, by omega⟩
  let δ : ℝ := min δ_wind (min δ_pos δ_neg) / 2
  have hδ_gt0 : 0 < δ := by
    dsimp [δ]
    exact half_pos (lt_min hδ_wind_pos (lt_min hδ_pos hδ_neg))
  have hδ_lt_w : δ < δ_wind :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ_wind_pos (lt_min hδ_pos hδ_neg))) (min_le_left _ _)
  have hδ_lt_p : δ < δ_pos :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ_wind_pos (lt_min hδ_pos hδ_neg)))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_n : δ < δ_neg :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ_wind_pos (lt_min hδ_pos hδ_neg)))
      (le_trans (min_le_right _ _) (min_le_right _ _))

  have hEqPos : wRay Q p_pos = wRay Q (mid2 + δ • n_L) := by
    have hc := hConstPos δ hδ_gt0 hδ_lt_p
    simpa only [one_mul] using hc.symm

  have hEqNeg : wRay Q p_neg = wRay Q (mid2 - δ • n_L) := by
    have hc := hConstNeg δ hδ_gt0 hδ_lt_n
    have hneg_smul : ((-1 : ℝ) * δ) • n_L = -(δ • n_L) := by
      ext <;> simp
    rw [hneg_smul, ← sub_eq_add_neg] at hc
    exact hc.symm

  have hJump01 : wRay Q (mid2 + δ • n_L) - wRay Q (mid2 - δ • n_L) = 1 := by
    have hj := (hWindJump δ hδ_gt0 hδ_lt_w).2.2
    dsimp only at hj
    have hmod1 : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hQ1' : Q[(0 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hQLen3)) = q₁ :=
      (hGetIdx Q _ _ hmod1).trans hQ1_eq
    simpa only [hQ0_eq, hQ1'] using hj

  refine ⟨piChart, Q, s_mid, ε, hContChart, hInjChart, hQLen3, hSimpleQ, hQEdges,
    hs0, hs1, hε0, hε_le, ?_⟩
  change wRay Q p_pos - wRay Q p_neg = 1
  rw [hEqPos, hEqNeg]
  exact hJump01


theorem zh_vertex_link_radial_inj_and_loop : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (dStarVerts : Fin K₁.n → List (Fin K₁.n)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHValidDiskStarFans K₁ DVerts qPos dTris dStarVerts →
      ∀ u ∈ DVerts,
        ∃ (ρ : ℝ) (τ₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (L_loop : List (Fin K₁.n)),
          0 < ρ ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
              (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
          (∀ w ∈ zhvlp_linkCarrier K₁ u,
            ρ < cubeNorm3 (K₁.starGeom u w - K₁.starPos u u) ∧
            zhvlp_theta K₁ u ρ w ∈ plCubeBdry ρ) ∧
          ContinuousOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) ∧
          Set.InjOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) ∧
          3 ≤ L_loop.length ∧
          L_loop.Nodup ∧
          u ∉ L_loop ∧
          zhvlp_loopCarrier K₁.n L_loop ⊆ zhvlp_linkCarrier K₁ u ∧
          (∀ hLen : 3 ≤ L_loop.length,
            let z₀ := L_loop[0]'(by omega)
            let z₁ := L_loop[1]'(by omega)
            τ₀ ∈ dTris ∧
            dTriFinset τ₀ = {u, z₀, z₁} ∧
            z₀ ∈ DVerts ∧ z₁ ∈ DVerts ∧ z₀ ≠ z₁ ∧
            (∀ w : Fin K₁.n,
              det3Vec (K₁.starPos u z₀ - K₁.starPos u u)
                      (K₁.starPos u z₁ - K₁.starPos u u)
                      (K₁.starPos u w - K₁.starPos u u) =
                det3Vec (K₁.starPos u τ₀.2.1 - K₁.starPos u τ₀.1)
                        (K₁.starPos u τ₀.2.2 - K₁.starPos u τ₀.1)
                        (K₁.starPos u w - K₁.starPos u τ₀.1))) ∧
          (∀ k : Fin L_loop.length,
            ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧
              ({L_loop[k.val]'k.isLt,
                L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K₁.n)) ⊆ tetFinset t₁ \ {u}) ∧
          (∀ t₁ t₂, ZHNonDiskDualStep K₁ DVerts u t₁ t₂ → ∀ k : Fin L_loop.length,
            (tetFinset t₁ ∩ tetFinset t₂) \ {u} ≠
              ({L_loop[k.val]'k.isLt,
                L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K₁.n))) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) < 1 → ∀ v ∈ L_loop, v ∈ DVerts) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∃ (q_c : R3) (i₀ : Fin 3) (σ₀ η : ℝ),
              (σ₀ = 1 ∨ σ₀ = -1) ∧
              q_c ∈ plCubeBdry ρ ∧
              q_c i₀ = σ₀ * ρ ∧
              0 < η ∧
              (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
              ∀ w ∈ zhvlp_linkCarrier K₁ u,
                zhvlp_theta K₁ u ρ w ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) :=
by
  classical
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ dStarVerts hConf hFans u hu

  have hGetEq : ∀ (L : List (Fin K₁.n)) (i₁ i₂ : ℕ)
      (h₁ : i₁ < L.length) (h₂ : i₂ < L.length),
      i₁ = i₂ → L[i₁]'h₁ = L[i₂]'h₂ := by
    intro L i₁ i₂ h₁ h₂ h
    subst h
    rfl

  have hS1 : ∀ (ρ : ℝ),
      0 < ρ →
      Set.InjOn (K₁.starGeom u) (K₁.closedStar u) →
      (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
        Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
          (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) →
      (∀ w ∈ zhvlp_linkCarrier K₁ u,
        ρ < cubeNorm3 (K₁.starGeom u w - K₁.starPos u u) ∧
        zhvlp_theta K₁ u ρ w ∈ plCubeBdry ρ) ∧
      ContinuousOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) ∧
      Set.InjOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) ∧
      (∀ (q_out : R3) (i₀ : Fin 3),
        q_out - K₁.starPos u u ∈ plCubeBdry ρ →
        |q_out i₀ - K₁.starPos u u i₀| = ρ →
        (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.starPos u u j| < ρ) →
        q_out ∉ K₁.starGeom u '' (K₁.closedStar u) →
        ∃ (q_c : R3) (σ₀ η : ℝ),
          (σ₀ = 1 ∨ σ₀ = -1) ∧
          q_c ∈ plCubeBdry ρ ∧
          q_c i₀ = σ₀ * ρ ∧
          0 < η ∧
          (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
          ∀ w ∈ zhvlp_linkCarrier K₁ u,
            zhvlp_theta K₁ u ρ w ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) := by
    intro ρ hρ_pos hInjStar hCubeDisj
    set P_u : R3 := K₁.starPos u u
    have hCoordLeNorm : ∀ (z : R3) (i : Fin 3), |z i| ≤ cubeNorm3 z := by
      intro z i
      unfold cubeNorm3
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hNormNonneg : ∀ z : R3, 0 ≤ cubeNorm3 z :=
      fun z => le_trans (abs_nonneg (z 0)) (hCoordLeNorm z 0)
    have hClosedCubeIff : ∀ (r : ℝ) (z : R3), z ∈ closedCube3 r ↔ cubeNorm3 z ≤ r := by
      intro r z
      constructor
      · intro hz; exact max_le (max_le (hz 0) (hz 1)) (hz 2)
      · intro hle i; exact le_trans (hCoordLeNorm z i) hle
    have hOpenCubeIff : ∀ (r : ℝ) (z : R3), z ∈ openCube3 r ↔ cubeNorm3 z < r := by
      intro r z
      constructor
      · intro hz; exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
      · intro hlt i; exact lt_of_le_of_lt (hCoordLeNorm z i) hlt
    have hNormSmul : ∀ (c : ℝ) (z : R3), 0 ≤ c → cubeNorm3 (c • z) = c * cubeNorm3 z := by
      intro c z hc
      unfold cubeNorm3
      have hsm : ∀ i : Fin 3, |(c • z) i| = c * |z i| := fun i => by
        change |c * z i| = c * |z i|
        rw [abs_mul, abs_of_nonneg hc]
      rw [hsm 0, hsm 1, hsm 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

    have hLinkNormBdry : ∀ w ∈ zhvlp_linkCarrier K₁ u,
        ρ < cubeNorm3 (K₁.starGeom u w - P_u) ∧ zhvlp_theta K₁ u ρ w ∈ plCubeBdry ρ := by
      rintro w ⟨t₁, ht₁, hu_t₁, hw⟩
      have hgt : ρ < cubeNorm3 (K₁.starGeom u w - P_u) := by
        by_contra hle
        have hInCube : K₁.starGeom u w ∈ {y : R3 | y - P_u ∈ closedCube3 ρ} :=
          (hClosedCubeIff ρ _).mpr (not_lt.mp hle)
        exact Set.disjoint_left.mp (hCubeDisj t₁ ht₁ hu_t₁) hInCube ⟨w, hw, rfl⟩
      refine ⟨hgt, ?_⟩
      have hPos : 0 < cubeNorm3 (K₁.starGeom u w - P_u) := lt_trans hρ_pos hgt
      have hDivNonneg : 0 ≤ ρ / cubeNorm3 (K₁.starGeom u w - P_u) :=
        div_nonneg (le_of_lt hρ_pos) (le_of_lt hPos)
      have hThetaNorm : cubeNorm3 (zhvlp_theta K₁ u ρ w) = ρ := by
        unfold zhvlp_theta cubeSphereProj
        rw [hNormSmul _ _ hDivNonneg, div_mul_cancel₀ ρ (ne_of_gt hPos)]
      exact ⟨(hClosedCubeIff ρ _).mpr (le_of_eq hThetaNorm),
        fun ho => by
          have hlt := (hOpenCubeIff ρ _).mp ho
          linarith [hThetaNorm]⟩

    have hContStarGeom : Continuous (K₁.starGeom u) :=
      (zhcpsStarLin K₁ u).continuous_of_finiteDimensional
    have hContCoord3 : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hContCubeNorm : Continuous cubeNorm3 := by
      unfold cubeNorm3
      exact (((hContCoord3 0).abs.max (hContCoord3 1).abs).max (hContCoord3 2).abs)
    have hContGv : Continuous (fun w : Fin K₁.n → ℝ => K₁.starGeom u w - P_u) :=
      hContStarGeom.sub continuous_const
    have hContTheta : ContinuousOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) := by
      change ContinuousOn
        (fun w => (ρ / cubeNorm3 (K₁.starGeom u w - P_u)) • (K₁.starGeom u w - P_u))
        (zhvlp_linkCarrier K₁ u)
      refine (continuousOn_const.div (hContCubeNorm.comp hContGv).continuousOn ?_).smul
        hContGv.continuousOn
      intro w hw
      exact ne_of_gt (lt_trans hρ_pos (hLinkNormBdry w hw).1)

    have hSimpBaryU : ∀ i : Fin K₁.n, simpBarycenter K₁.n {u} i = if i = u then 1 else 0 := by
      intro i
      simp [simpBarycenter]
    have hStarGeomBaryU : K₁.starGeom u (simpBarycenter K₁.n {u}) = P_u := by
      unfold ZHLoopMan3.starGeom
      simp only [hSimpBaryU, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, P_u]

    have hRadialLift : ∀ w ∈ zhvlp_linkCarrier K₁ u,
        let s := ρ / cubeNorm3 (K₁.starGeom u w - P_u)
        let z := (1 - s) • simpBarycenter K₁.n {u} + s • w
        w u = 0 ∧ 0 < s ∧ s < 1 ∧ z ∈ K₁.closedStar u ∧
        K₁.starGeom u z = P_u + zhvlp_theta K₁ u ρ w ∧
        z u = 1 - s ∧ (∀ i : Fin K₁.n, i ≠ u → z i = s * w i) := by
      intro w hw_lk
      dsimp only
      set s : ℝ := ρ / cubeNorm3 (K₁.starGeom u w - P_u)
      set z : Fin K₁.n → ℝ := (1 - s) • simpBarycenter K₁.n {u} + s • w
      obtain ⟨t₁, ht₁, hu_t₁, hw⟩ := hw_lk
      have hwu : w u = 0 := hw.2.2 u (by simp)
      have hgt : ρ < cubeNorm3 (K₁.starGeom u w - P_u) :=
        (hLinkNormBdry w ⟨t₁, ht₁, hu_t₁, hw⟩).1
      have hNormPos : 0 < cubeNorm3 (K₁.starGeom u w - P_u) := lt_trans hρ_pos hgt
      have hs_pos : 0 < s := div_pos hρ_pos hNormPos
      have hs_lt1 : s < 1 := (div_lt_one hNormPos).mpr hgt
      have hz_star : z ∈ K₁.closedStar u := by
        refine ⟨t₁, ht₁, hu_t₁, ?_, ?_, ?_⟩
        · intro i
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSimpBaryU]
          split_ifs <;> nlinarith [hw.1 i]
        · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSimpBaryU,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hw.2.1]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu_t₁)
          have hi_sd : i ∉ tetFinset t₁ \ {u} := fun hs => hi_not (Finset.mem_sdiff.mp hs).1
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSimpBaryU,
            hiu, ↓reduceIte, hw.2.2 i hi_sd]
          ring
      have hz_geom : K₁.starGeom u z = P_u + zhvlp_theta K₁ u ρ w := by
        change zhcpsStarLin K₁ u z = P_u + s • (K₁.starGeom u w - P_u)
        rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
        change (1 - s) • K₁.starGeom u (simpBarycenter K₁.n {u}) + s • K₁.starGeom u w =
          P_u + s • (K₁.starGeom u w - P_u)
        rw [hStarGeomBaryU, sub_smul, one_smul, smul_sub]
        abel
      have hzu : z u = 1 - s := by
        simp [z, hSimpBaryU, hwu]
      have hzi : ∀ i : Fin K₁.n, i ≠ u → z i = s * w i := fun i hiu => by
        simp [z, hSimpBaryU, hiu]
      exact ⟨hwu, hs_pos, hs_lt1, hz_star, hz_geom, hzu, hzi⟩

    have hInjTheta : Set.InjOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨hw₁_u, hs₁_pos, _, hz₁_star, hz₁_geom, hz₁_u, hz₁_i⟩ := hRadialLift w₁ hw₁
      obtain ⟨hw₂_u, _, _, hz₂_star, hz₂_geom, hz₂_u, hz₂_i⟩ := hRadialLift w₂ hw₂
      have hGeomEq :
          K₁.starGeom u ((1 - ρ / cubeNorm3 (K₁.starGeom u w₁ - P_u)) • simpBarycenter K₁.n {u} +
            (ρ / cubeNorm3 (K₁.starGeom u w₁ - P_u)) • w₁) =
          K₁.starGeom u ((1 - ρ / cubeNorm3 (K₁.starGeom u w₂ - P_u)) • simpBarycenter K₁.n {u} +
            (ρ / cubeNorm3 (K₁.starGeom u w₂ - P_u)) • w₂) := by
        rw [hz₁_geom, hEq, ← hz₂_geom]
      have hz_eq := hInjStar hz₁_star hz₂_star hGeomEq
      have hs_eq :
          ρ / cubeNorm3 (K₁.starGeom u w₁ - P_u) = ρ / cubeNorm3 (K₁.starGeom u w₂ - P_u) := by
        have hu_eq := congrFun hz_eq u
        linarith [hz₁_u, hz₂_u]
      funext i
      by_cases hiu : i = u
      · subst hiu; rw [hw₁_u, hw₂_u]
      · have hi_eq := congrFun hz_eq i
        rw [hz₁_i i hiu, hz₂_i i hiu, ← hs_eq] at hi_eq
        exact mul_left_cancel₀ (ne_of_gt hs₁_pos) hi_eq

    refine ⟨hLinkNormBdry, hContTheta, hInjTheta, ?_⟩
    intro q_out i₀ hq_bdry hq_i0 hq_j hq_out
    let q_c : R3 := q_out - P_u
    have hqc_apply : ∀ k : Fin 3, q_c k = q_out k - P_u k := fun _ => rfl
    let σ₀ : ℝ := if 0 ≤ q_c i₀ then 1 else -1
    have hσ₀ : σ₀ = 1 ∨ σ₀ = -1 := by
      dsimp [σ₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hqc_i0 : q_c i₀ = σ₀ * ρ := by
      have habs : |q_c i₀| = ρ := by rw [hqc_apply]; exact hq_i0
      dsimp [σ₀]
      split_ifs with hnonneg
      · rw [one_mul, ← habs, abs_of_nonneg hnonneg]
      · have hneg : -q_c i₀ = ρ := by rw [← habs, abs_of_neg (lt_of_not_ge hnonneg)]
        linarith
    let δ_face : ℝ :=
      if i₀ = 0 then min (ρ - |q_c 1|) (ρ - |q_c 2|)
      else if i₀ = 1 then min (ρ - |q_c 0|) (ρ - |q_c 2|)
      else min (ρ - |q_c 0|) (ρ - |q_c 1|)
    have hδ_props : 0 < δ_face ∧ ∀ j : Fin 3, j ≠ i₀ → δ_face ≤ ρ - |q_c j| := by
      fin_cases i₀ <;> dsimp [δ_face]
      · have h1 : |q_c 1| < ρ := by rw [hqc_apply]; exact hq_j 1 (by decide)
        have h2 : |q_c 2| < ρ := by rw [hqc_apply]; exact hq_j 2 (by decide)
        refine ⟨lt_min (by linarith) (by linarith), fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact min_le_left _ _
        · exact min_le_right _ _
      · have h0 : |q_c 0| < ρ := by rw [hqc_apply]; exact hq_j 0 (by decide)
        have h2 : |q_c 2| < ρ := by rw [hqc_apply]; exact hq_j 2 (by decide)
        refine ⟨lt_min (by linarith) (by linarith), fun j hj => ?_⟩
        fin_cases j
        · exact min_le_left _ _
        · exact absurd rfl hj
        · exact min_le_right _ _
      · have h0 : |q_c 0| < ρ := by rw [hqc_apply]; exact hq_j 0 (by decide)
        have h1 : |q_c 1| < ρ := by rw [hqc_apply]; exact hq_j 1 (by decide)
        refine ⟨lt_min (by linarith) (by linarith), fun j hj => ?_⟩
        fin_cases j
        · exact min_le_left _ _
        · exact min_le_right _ _
        · exact absurd rfl hj
    obtain ⟨hδ_pos, hδ_le⟩ := hδ_props

    by_cases hNe : (zhvlp_linkCarrier K₁ u).Nonempty
    · have hCompactSimp : ∀ S : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n S) := by
        intro S
        let boxSet : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1)
        have hCompBox : IsCompact boxSet := isCompact_univ_pi (fun _ => isCompact_Icc)
        let sumLin : (Fin K₁.n → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun w => ∑ i : Fin K₁.n, w i
            map_add' := fun _ _ => Finset.sum_add_distrib
            map_smul' := fun _ _ => by simp [Finset.mul_sum] }
        have hClosed : IsClosed (simplexCarrier K₁.n S) := by
          have hEq : simplexCarrier K₁.n S =
              (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
              {w : Fin K₁.n → ℝ | sumLin w = 1} ∩
              (⋂ i : Fin K₁.n, if i ∈ S then Set.univ else {w : Fin K₁.n → ℝ | w i = 0}) := by
            ext w
            simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
              sumLin, LinearMap.coe_mk, AddHom.coe_mk]
            refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun i => ?_⟩,
              fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun i hi => ?_⟩⟩
            · split_ifs with hi
              · exact Set.mem_univ _
              · exact h3 i hi
            · have h3i := h3 i
              simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at h3i
              exact h3i
          rw [hEq]
          refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq sumLin.continuous_of_finiteDimensional continuous_const)).inter
            (isClosed_iInter fun i => ?_)
          split_ifs
          · exact isClosed_univ
          · exact isClosed_eq (continuous_apply i) continuous_const
        refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin K₁.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2.1
      have hCompactLink : IsCompact (zhvlp_linkCarrier K₁ u) := by
        have hListComp : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
            IsCompact {w : Fin K₁.n → ℝ | ∃ t₁ ∈ L,
              u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} := by
          intro L
          induction L with
          | nil =>
            have hEmpty : {w : Fin K₁.n → ℝ | ∃ t₁ ∈ ([] : List _),
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} = ∅ := by
              ext w; simp
            rw [hEmpty]
            exact isCompact_empty
          | cons a as ih =>
            have hUnion : {w : Fin K₁.n → ℝ | ∃ t₁ ∈ a :: as,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} =
              (if u ∈ tetFinset a then simplexCarrier K₁.n (tetFinset a \ {u}) else ∅) ∪
              {w : Fin K₁.n → ℝ | ∃ t₁ ∈ as,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} := by
              ext w
              simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
              constructor
              · rintro ⟨t₁, rfl | hmem, hut, hw⟩
                · left; simp [hut, hw]
                · exact Or.inr ⟨t₁, hmem, hut, hw⟩
              · rintro (hhead | ⟨t₁, hmem, hut, hw⟩)
                · split_ifs at hhead with hut
                  · exact ⟨a, Or.inl rfl, hut, hhead⟩
                  · exact False.elim hhead
                · exact ⟨t₁, Or.inr hmem, hut, hw⟩
            rw [hUnion]
            refine IsCompact.union ?_ ih
            split_ifs
            · exact hCompactSimp _
            · exact isCompact_empty
        exact hListComp K₁.tets
      let K_img : Set R3 := zhvlp_theta K₁ u ρ '' zhvlp_linkCarrier K₁ u
      have hCompImg : IsCompact K_img := hCompactLink.image_of_continuousOn hContTheta
      have hNeImg : K_img.Nonempty := hNe.image (zhvlp_theta K₁ u ρ)
      have hqc_not_img : q_c ∉ K_img := by
        rintro ⟨w, hw_lk, hθ_eq⟩
        obtain ⟨_, _, _, hz_star, hz_geom, _, _⟩ := hRadialLift w hw_lk
        apply hq_out
        refine ⟨_, hz_star, ?_⟩
        rw [hz_geom, hθ_eq]
        dsimp [q_c]
        abel
      have hContDist : Continuous (fun q : R3 => cubeNorm3 (q - q_c)) :=
        hContCubeNorm.comp (continuous_id.sub continuous_const)
      obtain ⟨q_min, hq_min_mem, hMin⟩ :=
        hCompImg.exists_isMinOn hNeImg hContDist.continuousOn
      have hMin' : ∀ q ∈ K_img, cubeNorm3 (q_min - q_c) ≤ cubeNorm3 (q - q_c) :=
        isMinOn_iff.mp hMin
      let d_min : ℝ := cubeNorm3 (q_min - q_c)
      have hd_pos : 0 < d_min := by
        rcases lt_or_eq_of_le (hNormNonneg (q_min - q_c)) with hpos | hzero
        · exact hpos
        · exfalso
          have hq_eq : q_min = q_c := by
            ext k
            have hk_le : |(q_min - q_c) k| ≤ 0 := by
              calc |(q_min - q_c) k| ≤ cubeNorm3 (q_min - q_c) := hCoordLeNorm _ k
                _ = 0 := hzero.symm
            have hk0 : q_min k - q_c k = 0 :=
              abs_eq_zero.mp (le_antisymm hk_le (abs_nonneg _))
            linarith
          exact hqc_not_img (hq_eq ▸ hq_min_mem)
      let η : ℝ := min (δ_face / 2) (d_min / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      refine ⟨q_c, σ₀, η, hσ₀, hq_bdry, hqc_i0, hη_pos, ?_, ?_⟩
      · intro j hj
        have h1 : η ≤ δ_face / 2 := min_le_left _ _
        have h2 := hδ_le j hj
        linarith
      · intro w hw_lk hInPatch
        set q := zhvlp_theta K₁ u ρ w
        have hq_img : q ∈ K_img := ⟨w, hw_lk, rfl⟩
        have hd_le : d_min ≤ cubeNorm3 (q - q_c) := hMin' q hq_img
        have hNormLt : cubeNorm3 (q - q_c) < η := by
          rw [← hOpenCubeIff]
          intro k
          change |q k - q_c k| < η
          by_cases hki : k = i₀
          · subst hki
            rw [hInPatch.2.1, hqc_i0, sub_self, abs_zero]
            exact hη_pos
          · exact hInPatch.2.2 k hki
        have hη_le : η ≤ d_min / 2 := min_le_right _ _
        linarith
    · refine ⟨q_c, σ₀, δ_face / 2, hσ₀, hq_bdry, hqc_i0, by linarith, ?_, ?_⟩
      · intro j hj
        have := hδ_le j hj
        linarith
      · intro w hw_lk
        exact False.elim (hNe ⟨w, hw_lk⟩)

  have hS2 : ∀ (z₀ z₁ : Fin K₁.n) (τ₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
      dTriFinset τ₀ = ({u, z₀, z₁} : Finset (Fin K₁.n)) →
      0 < det2D (qPos z₀ - qPos u) (qPos z₁ - qPos u) →
      0 < det2D (qPos τ₀.2.1 - qPos τ₀.1) (qPos τ₀.2.2 - qPos τ₀.1) →
      z₀ ≠ z₁ ∧
      ∀ w : Fin K₁.n,
        det3Vec (K₁.starPos u z₀ - K₁.starPos u u)
                (K₁.starPos u z₁ - K₁.starPos u u)
                (K₁.starPos u w - K₁.starPos u u) =
          det3Vec (K₁.starPos u τ₀.2.1 - K₁.starPos u τ₀.1)
                  (K₁.starPos u τ₀.2.2 - K₁.starPos u τ₀.1)
                  (K₁.starPos u w - K₁.starPos u τ₀.1) := by
    rintro z₀ z₁ ⟨a, b, c⟩ hdTri hDet_uz hDet_τ
    dsimp only at hDet_τ ⊢
    have hz₀₁_ne : z₀ ≠ z₁ := by
      intro h
      subst h
      have h0 : det2D (qPos z₀ - qPos u) (qPos z₀ - qPos u) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hab : a ≠ b := by
      intro h; subst h
      have h0 : det2D (qPos a - qPos a) (qPos c - qPos a) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hac : a ≠ c := by
      intro h; subst h
      have h0 : det2D (qPos b - qPos a) (qPos a - qPos a) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hbc : b ≠ c := by
      intro h; subst h
      have h0 : det2D (qPos b - qPos a) (qPos b - qPos a) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have ha : a = u ∨ a = z₀ ∨ a = z₁ := by
      have : a ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      rw [hdTri] at this
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hb : b = u ∨ b = z₀ ∨ b = z₁ := by
      have : b ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      rw [hdTri] at this
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hc : c = u ∨ c = z₀ ∨ c = z₁ := by
      have : c ∈ dTriFinset (a, b, c) := by simp [dTriFinset]
      rw [hdTri] at this
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    refine ⟨hz₀₁_ne, ?_⟩
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      try { exact False.elim (hab rfl) } <;>
      try { exact False.elim (hac rfl) } <;>
      try { exact False.elim (hbc rfl) }
    · intro w; rfl
    · exfalso
      have hPos := add_pos hDet_τ hDet_uz
      simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hPos
      ring_nf at hPos
      linarith
    · exfalso
      have hPos := add_pos hDet_τ hDet_uz
      simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hPos
      ring_nf at hPos
      linarith
    · intro w
      dsimp only [det3Vec]
      simp only [PiLp.sub_apply]
      ring
    · intro w
      dsimp only [det3Vec]
      simp only [PiLp.sub_apply]
      ring
    · exfalso
      have hPos := add_pos hDet_τ hDet_uz
      simp only [det2D, Prod.fst_sub, Prod.snd_sub] at hPos
      ring_nf at hPos
      linarith

  have hS3 : ∀ (zs : List (Fin K₁.n)) (bdryEdges : Finset (Finset (Fin K₁.n)))
      (hLen2 : 2 ≤ zs.length),
      zs.Nodup →
      u ∉ zs →
      (∀ w ∈ zs, w ∈ DVerts) →
      (∀ e ∈ bdryEdges, e.card = 2 ∧ u ∉ e) →
      Relation.ReflTransGen (fun a b => ∃ e ∈ bdryEdges, a ∈ e ∧ b ∈ e)
        (zs[zs.length - 1]'(by omega)) (zs[0]'(by omega)) →
      ({zs[zs.length - 1]'(by omega), zs[0]'(by omega)} : Finset (Fin K₁.n)) ∉ bdryEdges →
      (∀ e ∈ bdryEdges, ∀ v ∈ e, v ∈ DVerts →
        v = zs[0]'(by omega) ∨ v = zs[zs.length - 1]'(by omega)) →
      ∃ L_loop : List (Fin K₁.n),
        3 ≤ L_loop.length ∧
        L_loop.Nodup ∧
        u ∉ L_loop ∧
        (∀ hLen3 : 3 ≤ L_loop.length,
          L_loop[0]'(by omega) = zs[0]'(by omega) ∧
          L_loop[1]'(by omega) = zs[1]'(by omega)) ∧
        ∀ k : Fin L_loop.length,
          let e_k : Finset (Fin K₁.n) :=
            {L_loop[k.val]'k.isLt,
              L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}
          (∃ (j : ℕ) (hj : j + 1 < zs.length),
            e_k = {zs[j]'(Nat.lt_of_succ_lt hj), zs[j + 1]'hj}) ∨
          e_k ∈ bdryEdges := by
    intro zs bdryEdges hLen2 hzs_nodup hu_not_zs hzs_in_D hBdryCard hWalk hNoChord hBdryDVerts
    set z_first : Fin K₁.n := zs[0]'(by omega)
    set z_last : Fin K₁.n := zs[zs.length - 1]'(by omega)
    have hz_last_ne_first : z_last ≠ z_first := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hzs_nodup).mp heq
      omega
    let R : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ e ∈ bdryEdges, a ∈ e ∧ b ∈ e
    have hLoopErase : ∀ x : Fin K₁.n, Relation.ReflTransGen R x z_first →
        ∃ (B : List (Fin K₁.n)) (hB1 : 1 ≤ B.length),
          B.Nodup ∧
          B[0]'(by omega) = x ∧
          B[B.length - 1]'(by omega) = z_first ∧
          ∀ (j : ℕ) (hj : j + 1 < B.length), R (B[j]'(Nat.lt_of_succ_lt hj)) (B[j + 1]'hj) := by
      intro x hRel
      refine Relation.ReflTransGen.head_induction_on hRel ?_ ?_
      · refine ⟨[z_first], by simp, List.nodup_singleton z_first, rfl, rfl, ?_⟩
        intro j hj
        simp at hj
      · intro a c hStep _ ih
        obtain ⟨B, hB1, hB_nodup, hB_head, hB_last, hB_adj⟩ := ih
        by_cases ha : a ∈ B
        · obtain ⟨idx, hidx, hB_idx⟩ := List.mem_iff_getElem.mp ha
          let B' := B.drop idx
          have hB'len : B'.length = B.length - idx := List.length_drop
          have hB'1 : 1 ≤ B'.length := by omega
          refine ⟨B', hB'1, (List.drop_sublist idx B).nodup hB_nodup, ?_, ?_, ?_⟩
          · dsimp only [B']
            rw [List.getElem_drop]
            exact (hGetEq B (idx + 0) idx _ _ (by omega)).trans hB_idx
          · dsimp only [B']
            rw [List.getElem_drop]
            exact (hGetEq B (idx + (B'.length - 1)) (B.length - 1) _ _ (by omega)).trans hB_last
          · intro j hj
            dsimp only [B']
            rw [List.getElem_drop, List.getElem_drop]
            rw [hGetEq B (idx + (j + 1)) ((idx + j) + 1) _ (by omega) (by omega)]
            exact hB_adj (idx + j) (by omega)
        · let B' := a :: B
          have hB'len : B'.length = B.length + 1 := rfl
          have hB'1 : 1 ≤ B'.length := by omega
          refine ⟨B', hB'1, List.nodup_cons.mpr ⟨ha, hB_nodup⟩, rfl, ?_, ?_⟩
          · rw [hGetEq B' (B'.length - 1) ((B.length - 1) + 1) _ (by omega) (by omega)]
            dsimp only [B']
            rw [List.getElem_cons_succ]
            exact hB_last
          · intro j hj
            cases j with
            | zero =>
              have h1 : B'[0]'(by omega) = a := rfl
              have h2 : B'[1]'hj = c := by
                dsimp only [B']
                rw [List.getElem_cons_succ]
                exact hB_head
              rw [h1, h2]
              exact hStep
            | succ j' =>
              have hj' : j' + 1 < B.length := by
                change (j' + 1) + 1 < B.length + 1 at hj
                omega
              dsimp only [B']
              rw [List.getElem_cons_succ, List.getElem_cons_succ]
              exact hB_adj j' hj'

    obtain ⟨B, hB1, hB_nodup, hB_head, hB_last, hB_R⟩ := hLoopErase z_last hWalk
    have hB_edge : ∀ (j : ℕ) (hj : j + 1 < B.length),
        ({B[j]'(Nat.lt_of_succ_lt hj), B[j + 1]'hj} : Finset (Fin K₁.n)) ∈ bdryEdges := by
      intro j hj
      obtain ⟨e, he_mem, h0, h1⟩ := hB_R j hj
      have hne_j : B[j]'(Nat.lt_of_succ_lt hj) ≠ B[j + 1]'hj := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hB_nodup).mp heq
        omega
      have hsub : ({B[j]'(Nat.lt_of_succ_lt hj), B[j + 1]'hj} : Finset (Fin K₁.n)) ⊆ e := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have hcard_pair : ({B[j]'(Nat.lt_of_succ_lt hj), B[j + 1]'hj} : Finset (Fin K₁.n)).card = 2 :=
        Finset.card_pair hne_j
      have hcard_e : e.card = 2 := (hBdryCard e he_mem).1
      have heq_e : ({B[j]'(Nat.lt_of_succ_lt hj), B[j + 1]'hj} : Finset (Fin K₁.n)) = e :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      rwa [heq_e]

    have hB3 : 3 ≤ B.length := by
      by_contra hlt3
      have hcases : B.length = 1 ∨ B.length = 2 := by omega
      rcases hcases with h1 | h2
      · have h0_eq : B[B.length - 1]'(by omega) = B[0]'(by omega) :=
          hGetEq B (B.length - 1) 0 _ _ (by omega)
        rw [hB_last, hB_head] at h0_eq
        exact hz_last_ne_first h0_eq.symm
      · have he01 := hB_edge 0 (by omega)
        have hB1_eq : B[1]'(by omega) = z_first := by
          rw [hGetEq B 1 (B.length - 1) _ (by omega) (by omega)]
          exact hB_last
        rw [hB_head, hB1_eq] at he01
        exact hNoChord he01

    have hB_int : ∀ (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < B.length),
        B[j]'(Nat.lt_of_succ_lt hj1) ≠ u ∧ B[j]'(Nat.lt_of_succ_lt hj1) ∉ DVerts := by
      intro j hj0 hj1
      have he_j := hB_edge j hj1
      have hu_not_ej : u ∉ ({B[j]'(Nat.lt_of_succ_lt hj1), B[j + 1]'hj1} : Finset (Fin K₁.n)) :=
        (hBdryCard _ he_j).2
      refine ⟨fun hEq => hu_not_ej (by simp [hEq]), fun hd => ?_⟩
      rcases hBdryDVerts _ he_j _ (by simp) hd with hfirst | hlast
      · rw [← hB_last] at hfirst
        have := (List.Nodup.getElem_inj_iff hB_nodup).mp hfirst
        omega
      · rw [← hB_head] at hlast
        have := (List.Nodup.getElem_inj_iff hB_nodup).mp hlast
        omega

    let m := zs.length
    let r := B.length - 2
    have hm_def : m = zs.length := rfl
    have hr_def : r = B.length - 2 := rfl
    let B_mid := (B.drop 1).take r
    have hBmid_len : B_mid.length = r := by
      simp [B_mid, r, List.length_take]
      omega
    have hBmid_get : ∀ (i : ℕ) (hi : i < B_mid.length),
        B_mid[i]'hi = B[1 + i]'(by omega) := by
      intro i hi
      simp only [B_mid, List.getElem_take, List.getElem_drop]
    have hBmid_nodup : B_mid.Nodup :=
      ((List.take_sublist r (B.drop 1)).trans (List.drop_sublist 1 B)).nodup hB_nodup
    have hBmid_props : ∀ y ∈ B_mid, y ≠ u ∧ y ∉ DVerts := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [hBmid_get i hi]
      exact hB_int (1 + i) (by omega) (by omega)

    let L_loop := zs ++ B_mid
    have hL_len : L_loop.length = m + r := by
      simp [L_loop, m, hBmid_len]
    have hL_len3 : 3 ≤ L_loop.length := by omega
    have hL_nodup : L_loop.Nodup :=
      List.Nodup.append hzs_nodup hBmid_nodup
        (fun x hx_zs hx_B => (hBmid_props x hx_B).2 (hzs_in_D x hx_zs))
    have hu_not_L : u ∉ L_loop := by
      intro hu_mem
      rcases List.mem_append.mp hu_mem with h1 | h2
      · exact hu_not_zs h1
      · exact (hBmid_props u h2).1 rfl

    refine ⟨L_loop, hL_len3, hL_nodup, hu_not_L, ?_, ?_⟩
    · intro _
      exact ⟨List.getElem_append_left (by omega), List.getElem_append_left (by omega)⟩
    · intro k
      dsimp only
      by_cases hk : k.val + 1 < m
      · left
        have hmod : (k.val + 1) % L_loop.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨k.val, hk, ?_⟩
        have h0 : L_loop[k.val]'k.isLt = zs[k.val]'(Nat.lt_of_succ_lt hk) :=
          List.getElem_append_left (Nat.lt_of_succ_lt hk)
        have h1 : L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            zs[k.val + 1]'hk := by
          rw [hGetEq L_loop ((k.val + 1) % L_loop.length) (k.val + 1) _ (by omega) hmod]
          exact List.getElem_append_left hk
        rw [h0, h1]
      · right
        let j : ℕ := k.val - (m - 1)
        have hj : j + 1 < B.length := by omega
        have hCur : L_loop[k.val]'k.isLt = B[j]'(Nat.lt_of_succ_lt hj) := by
          by_cases hkm : k.val < m
          · have hk_eq : k.val = m - 1 := by omega
            have hj0 : j = 0 := by omega
            rw [List.getElem_append_left hkm,
              hGetEq zs k.val (zs.length - 1) hkm (by omega) hk_eq,
              hGetEq B j 0 _ (by omega) hj0, hB_head]
          · have hge : zs.length ≤ k.val := Nat.le_of_not_lt hkm
            rw [List.getElem_append_right hge, hBmid_get (k.val - zs.length) (by omega)]
            exact hGetEq B (1 + (k.val - zs.length)) j _ _ (by omega)
        have hNext : L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            B[j + 1]'hj := by
          by_cases hk1_lt : k.val + 1 < L_loop.length
          · have hmod : (k.val + 1) % L_loop.length = k.val + 1 := Nat.mod_eq_of_lt hk1_lt
            have hge1 : zs.length ≤ k.val + 1 := by omega
            rw [hGetEq L_loop ((k.val + 1) % L_loop.length) (k.val + 1) _ hk1_lt hmod,
              List.getElem_append_right hge1, hBmid_get (k.val + 1 - zs.length) (by omega)]
            exact hGetEq B (1 + (k.val + 1 - zs.length)) (j + 1) _ _ (by omega)
          · have hk1_eq : k.val + 1 = L_loop.length := by omega
            have hmod0 : (k.val + 1) % L_loop.length = 0 := by rw [hk1_eq, Nat.mod_self]
            have hj1_last : j + 1 = B.length - 1 := by omega
            rw [hGetEq L_loop ((k.val + 1) % L_loop.length) 0 _ (by omega) hmod0,
              List.getElem_append_left (by omega : 0 < zs.length),
              hGetEq B (j + 1) (B.length - 1) hj (by omega) hj1_last, hB_last]
        rw [hCur, hNext]
        exact hB_edge j hj

  obtain ⟨_, _, _, _, _, _, _, hTetCard4, _, hStarProp, _, _, hSqTri, _,
    hDVertsIff, hDiskTris, _, hFull1D, hFull2D, _, _, _, _, hStarSlice⟩ := hConf
  obtain ⟨hzs_nodup, hu_not_zs, hzs_in_D, hFanInt, hFanBdry⟩ := hFans u hu
  have hNotEqU : ∀ (i : ℕ) (hi : i < (dStarVerts u).length),
      (dStarVerts u)[i]'hi ≠ u := by
    intro i hi h
    have hm : (dStarVerts u)[i]'hi ∈ dStarVerts u := List.getElem_mem hi
    rw [h] at hm
    exact hu_not_zs hm

  have hMaxCases :
      max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨ max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
    obtain ⟨τ_u, hτ_u, hu_τu⟩ := (hDVertsIff u).mp hu
    let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (qPos τ_u.1, qPos τ_u.2.1, qPos τ_u.2.2)
    have hT_mem : T ∈ dTris.map (fun s => (qPos s.1, qPos s.2.1, qPos s.2.2)) :=
      List.mem_map.mpr ⟨τ_u, hτ_u, rfl⟩
    have hqu_vert : qPos u ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τu
      rcases hu_τu with rfl | rfl | rfl <;> simp [T]
    have hqu_hull : qPos u ∈ triHull2D T := subset_convexHull ℝ _ hqu_vert
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨T, hT_mem, hqu_hull⟩
    exact lt_or_eq_of_le (max_le hqu_sq.1 hqu_sq.2)

  obtain ⟨_, ρ, hρ_pos, hCubeDisj, _, hBdrySlice⟩ := hStarSlice u hu
  obtain ⟨hLinkNormBdry, hContTheta, hInjTheta, hExtPunc⟩ :=
    hS1 ρ hρ_pos (hStarProp u).2 hCubeDisj

  have hCarrierSub : ∀ (L : List (Fin K₁.n)),
      (∀ k : Fin L.length, ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧
        ({L[k.val]'k.isLt,
          L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K₁.n)) ⊆ tetFinset t₁ \ {u}) →
      zhvlp_loopCarrier K₁.n L ⊆ zhvlp_linkCarrier K₁ u := by
    rintro L hEdges w ⟨k, hw_k⟩
    obtain ⟨t₁, ht₁, hu_t₁, hsub⟩ := hEdges k
    exact ⟨t₁, ht₁, hu_t₁, hw_k.1, hw_k.2.1, fun i hi => hw_k.2.2 i (fun he => hi (hsub he))⟩

  rcases hMaxCases with hMaxLt | hMaxEq
  · obtain ⟨hLen3, _, hConsecInt⟩ := hFanInt hMaxLt
    obtain ⟨hDet01_raw, τ₀, hτ₀, hdTri01_raw⟩ := hConsecInt ⟨0, by omega⟩
    have hmod01 : (0 + 1) % (dStarVerts u).length = 1 := Nat.mod_eq_of_lt (by omega)
    have hGet1 : (dStarVerts u)[(0 + 1) % (dStarVerts u).length]'(Nat.mod_lt _ (by omega)) =
        (dStarVerts u)[1]'(by omega) :=
      hGetEq (dStarVerts u) ((0 + 1) % (dStarVerts u).length) 1 _ _ hmod01
    dsimp only at hDet01_raw hdTri01_raw
    rw [hGet1] at hDet01_raw hdTri01_raw
    have hDet_τ₀ : 0 < det2D (qPos τ₀.2.1 - qPos τ₀.1) (qPos τ₀.2.2 - qPos τ₀.1) :=
      hSqTri.1 (qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2) (List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩)
    obtain ⟨hz₀₁_ne, hDetShift⟩ :=
      hS2 ((dStarVerts u)[0]'(by omega)) ((dStarVerts u)[1]'(by omega))
        τ₀ hdTri01_raw hDet01_raw hDet_τ₀
    have hLoopEdgesInt : ∀ k : Fin (dStarVerts u).length,
        ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧
          ({(dStarVerts u)[k.val]'k.isLt,
            (dStarVerts u)[(k.val + 1) % (dStarVerts u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) ⊆ tetFinset t₁ \ {u} := by
      intro k
      obtain ⟨_, τ_k, hτ_k, hdTri_k⟩ := hConsecInt k
      obtain ⟨_, t₁, ht₁, hsub_k⟩ := (hDiskTris τ_k hτ_k).1
      rw [hdTri_k] at hsub_k
      refine ⟨t₁, ht₁, hsub_k (by simp), ?_⟩
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hsub_k (by simp), hNotEqU k.val k.isLt⟩
      · exact ⟨hsub_k (by simp), hNotEqU _ _⟩
    refine ⟨ρ, τ₀, dStarVerts u, hρ_pos, hCubeDisj, hLinkNormBdry, hContTheta, hInjTheta,
      hLen3, hzs_nodup, hu_not_zs, hCarrierSub (dStarVerts u) hLoopEdgesInt,
      ?_, hLoopEdgesInt, ?_, ?_, ?_⟩
    · intro _
      exact ⟨hτ₀, hdTri01_raw, hzs_in_D _ (List.getElem_mem _),
        hzs_in_D _ (List.getElem_mem _), hz₀₁_ne, hDetShift⟩
    · intro t₁ t₂ hStep k hEq
      apply hStep.2.2.2.2.2
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ hu
      · have hx_sd : x ∈ (tetFinset t₁ ∩ tetFinset t₂) \ {u} :=
          Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxu⟩
        rw [hEq] at hx_sd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_sd
        rcases hx_sd with rfl | rfl <;> exact hzs_in_D _ (List.getElem_mem _)
    · intro _
      exact hzs_in_D
    · intro hEq1
      linarith

  · obtain ⟨hLen2, hMemIff, hConsecBdry, hEndIff⟩ := hFanBdry hMaxEq
    obtain ⟨hDet01, τ₀, hτ₀, hdTri01⟩ := hConsecBdry 0 (by omega)
    have hDet_τ₀ : 0 < det2D (qPos τ₀.2.1 - qPos τ₀.1) (qPos τ₀.2.2 - qPos τ₀.1) :=
      hSqTri.1 (qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2) (List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩)
    obtain ⟨hz₀₁_ne, hDetShift⟩ :=
      hS2 ((dStarVerts u)[0]'(by omega)) ((dStarVerts u)[1]'(by omega))
        τ₀ hdTri01 hDet01 hDet_τ₀

    let bdryLkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
      (fun e' => e'.card = 2 ∧ u ∉ e' ∧
        ((e' ∪ {u}).card = 3 ∧
          (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
    let bdryLkVerts := Finset.univ.filter (fun w => ∃ e' ∈ bdryLkEdgesSet, w ∈ e')
    obtain ⟨_, hBdryWalk, _, q_out, i₀, hq_bdry, hq_i0, hq_j, hq_out⟩ := hBdrySlice hMaxEq

    have hBdryEdgeUnpack : ∀ e' ∈ bdryLkEdgesSet,
        e'.card = 2 ∧ u ∉ e' ∧ K₁.isBdryFace (e' ∪ {u}) ∧
        ∃ t₁ ∈ K₁.tets, e' ∪ {u} ⊆ tetFinset t₁ ∧
          u ∈ tetFinset t₁ ∧ e' ⊆ tetFinset t₁ \ {u} := by
      intro e' he'
      obtain ⟨_, he'_card, hu_not_e', hf_card, hf_len⟩ := Finset.mem_filter.mp he'
      have hpos : 0 < (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length := by omega
      obtain ⟨t₁, ht₁_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
      simp only [List.mem_filter, decide_eq_true_eq] at ht₁_filt
      rcases ht₁_filt with ⟨ht₁, hsub⟩
      refine ⟨he'_card, hu_not_e', ⟨hf_card, hf_len⟩, t₁, ht₁, hsub, hsub (by simp), ?_⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_left _ hx),
        Finset.notMem_singleton.mpr (fun h => hu_not_e' (h ▸ hx))⟩

    have hEndInBdryVerts : ∀ k : Fin (dStarVerts u).length,
        (k.val = 0 ∨ k.val + 1 = (dStarVerts u).length) →
          (dStarVerts u)[k.val]'k.isLt ∈ bdryLkVerts := by
      intro k hk_end
      obtain ⟨f, hf_bdry, huf_sub⟩ := (hEndIff k).mpr hk_end
      let e' := f \ {u}
      have hu_f : ({u} : Finset (Fin K₁.n)) ⊆ f :=
        Finset.singleton_subset_iff.mpr (huf_sub (by simp))
      have he'_union : e' ∪ {u} = f := Finset.sdiff_union_of_subset hu_f
      have he'_card : e'.card = 2 := by
        have hadd : e'.card + ({u} : Finset (Fin K₁.n)).card = f.card :=
          Finset.card_sdiff_add_card_eq_card hu_f
        have hc3 := hf_bdry.1
        simp only [Finset.card_singleton] at hadd
        omega
      have he'_mem : e' ∈ bdryLkEdgesSet := by
        simp only [bdryLkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [he'_union]
        exact ⟨he'_card, by simp [e'], hf_bdry.1, hf_bdry.2⟩
      have hzk_e' : (dStarVerts u)[k.val]'k.isLt ∈ e' :=
        Finset.mem_sdiff.mpr ⟨huf_sub (by simp),
          Finset.notMem_singleton.mpr (hNotEqU k.val k.isLt)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'_mem, hzk_e'⟩

    have hz_last_mem :
        (dStarVerts u)[(dStarVerts u).length - 1]'(by omega) ∈ bdryLkVerts :=
      hEndInBdryVerts ⟨(dStarVerts u).length - 1, by omega⟩ (Or.inr (by dsimp; omega))
    have hz_0_mem : (dStarVerts u)[0]'(by omega) ∈ bdryLkVerts :=
      hEndInBdryVerts ⟨0, by omega⟩ (Or.inl rfl)

    have hNoChord :
        ({(dStarVerts u)[(dStarVerts u).length - 1]'(by omega),
          (dStarVerts u)[0]'(by omega)} : Finset (Fin K₁.n)) ∉ bdryLkEdgesSet := by
      intro he₀
      obtain ⟨_, _, hf_bdry, t₁, ht₁, hsub_t₁, _, _⟩ := hBdryEdgeUnpack _ he₀
      let s := ({(dStarVerts u)[(dStarVerts u).length - 1]'(by omega),
        (dStarVerts u)[0]'(by omega)} : Finset (Fin K₁.n)) ∪ {u}
      have hs_D : s ⊆ DVerts := by
        intro x hx
        simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | rfl
        · exact hzs_in_D _ (List.getElem_mem _)
        · exact hzs_in_D _ (List.getElem_mem _)
        · exact hu
      have hs_simp : K₁.isSimplexOf s := ⟨⟨u, by simp [s]⟩, t₁, ht₁, hsub_t₁⟩
      obtain ⟨τ, hτ, hs_eq⟩ := hFull2D s hf_bdry.1 hs_D hs_simp
      exact (hDiskTris τ hτ).2.1 (hs_eq ▸ hf_bdry)

    have hBdryDVerts : ∀ e ∈ bdryLkEdgesSet, ∀ v ∈ e, v ∈ DVerts →
        v = (dStarVerts u)[0]'(by omega) ∨
        v = (dStarVerts u)[(dStarVerts u).length - 1]'(by omega) := by
      intro e he v hv_e hv_D
      obtain ⟨_, hu_not_e, hf_bdry, t₁, ht₁, hsub_t₁, _, _⟩ := hBdryEdgeUnpack e he
      have huv_ne : u ≠ v := fun h => hu_not_e (h ▸ hv_e)
      have huv_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ e ∪ {u} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxu | hxv
        · rw [hxu]; exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
        · rw [hxv]; exact Finset.mem_union_left _ hv_e
      have huv_simp : K₁.isSimplexOf {u, v} :=
        ⟨⟨u, by simp⟩, t₁, ht₁, huv_sub.trans hsub_t₁⟩
      obtain ⟨τ, hτ, huv_τ⟩ := hFull1D u hu v hv_D huv_ne huv_simp
      have hv_zs : v ∈ dStarVerts u := (hMemIff v hv_D huv_ne.symm).mpr ⟨τ, hτ, huv_τ⟩
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv_zs
      have hk_end : k = 0 ∨ k + 1 = (dStarVerts u).length :=
        (hEndIff ⟨k, hk⟩).mp ⟨e ∪ {u}, hf_bdry, by dsimp only; rwa [hvk]⟩
      rcases hk_end with hk0 | hkL
      · exact Or.inl (hvk.symm.trans (hGetEq (dStarVerts u) k 0 hk (by omega) hk0))
      · exact Or.inr (hvk.symm.trans
          (hGetEq (dStarVerts u) k ((dStarVerts u).length - 1) hk (by omega) (by omega)))

    have hEdgeProps : ∀ e : Finset (Fin K₁.n),
        ((∃ (j : ℕ) (hj : j + 1 < (dStarVerts u).length),
            e = {(dStarVerts u)[j]'(Nat.lt_of_succ_lt hj), (dStarVerts u)[j + 1]'hj}) ∨
          e ∈ bdryLkEdgesSet) →
        (∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧ e ⊆ tetFinset t₁ \ {u}) ∧
        (∀ t₁ t₂, ZHNonDiskDualStep K₁ DVerts u t₁ t₂ →
          (tetFinset t₁ ∩ tetFinset t₂) \ {u} ≠ e) := by
      intro e hDichot
      rcases hDichot with ⟨j, hj, rfl⟩ | he_bdry
      · obtain ⟨_, τ_j, hτ_j, hdTri_j⟩ := hConsecBdry j hj
        obtain ⟨_, t₁, ht₁, hsub_j⟩ := (hDiskTris τ_j hτ_j).1
        rw [hdTri_j] at hsub_j
        refine ⟨⟨t₁, ht₁, hsub_j (by simp), ?_⟩, ?_⟩
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨hsub_j (by simp), hNotEqU j (Nat.lt_of_succ_lt hj)⟩
          · exact ⟨hsub_j (by simp), hNotEqU (j + 1) hj⟩
        · intro t_a t_b hStep hEq
          apply hStep.2.2.2.2.2
          intro x hx
          by_cases hxu : x = u
          · exact hxu ▸ hu
          · have hx_sd : x ∈ (tetFinset t_a ∩ tetFinset t_b) \ {u} :=
              Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxu⟩
            rw [hEq] at hx_sd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_sd
            rcases hx_sd with rfl | rfl <;> exact hzs_in_D _ (List.getElem_mem _)
      · obtain ⟨_, _, hf_bdry, t₁, ht₁, _, hu_t₁, he_sub⟩ := hBdryEdgeUnpack e he_bdry
        refine ⟨⟨t₁, ht₁, hu_t₁, he_sub⟩, ?_⟩
        intro t_a t_b hStep hEq
        have hu_inter : ({u} : Finset (Fin K₁.n)) ⊆ tetFinset t_a ∩ tetFinset t_b :=
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hStep.2.2.1, hStep.2.2.2.1⟩)
        have he_union : e ∪ {u} = tetFinset t_a ∩ tetFinset t_b := by
          rw [← hEq]
          exact Finset.sdiff_union_of_subset hu_inter
        let L_f := K₁.tets.filter (fun t => decide (e ∪ {u} ⊆ tetFinset t))
        have hta_Lf : t_a ∈ L_f := by
          simp only [L_f, List.mem_filter, decide_eq_true_eq]
          rw [he_union]
          exact ⟨hStep.1, Finset.inter_subset_left⟩
        have htb_Lf : t_b ∈ L_f := by
          simp only [L_f, List.mem_filter, decide_eq_true_eq]
          rw [he_union]
          exact ⟨hStep.2.1, Finset.inter_subset_right⟩
        obtain ⟨t₀, ht₀_eq⟩ := List.length_eq_one_iff.mp hf_bdry.2
        dsimp only [L_f] at hta_Lf htb_Lf
        rw [ht₀_eq, List.mem_singleton] at hta_Lf htb_Lf
        have htab_eq : t_a = t_b := hta_Lf.trans htb_Lf.symm
        have hc3 := hStep.2.2.2.2.1
        rw [← htab_eq, Finset.inter_self, hTetCard4 t_a hStep.1] at hc3
        omega

    obtain ⟨L_loop, hLoopLen3, hLoopNodup, hu_not_loop, hHead01, hLoopDichot⟩ :=
      hS3 (dStarVerts u) bdryLkEdgesSet hLen2 hzs_nodup hu_not_zs hzs_in_D
        (fun e he => ⟨(hBdryEdgeUnpack e he).1, (hBdryEdgeUnpack e he).2.1⟩)
        (hBdryWalk _ hz_last_mem _ hz_0_mem)
        hNoChord hBdryDVerts

    obtain ⟨q_c, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hPatchAvoid⟩ :=
      hExtPunc q_out i₀ hq_bdry hq_i0 hq_j hq_out

    have hLoopEdgesBdry : ∀ k : Fin L_loop.length,
        ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧
          ({L_loop[k.val]'k.isLt,
            L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) ⊆ tetFinset t₁ \ {u} :=
      fun k => (hEdgeProps _ (hLoopDichot k)).1

    refine ⟨ρ, τ₀, L_loop, hρ_pos, hCubeDisj, hLinkNormBdry, hContTheta, hInjTheta,
      hLoopLen3, hLoopNodup, hu_not_loop, hCarrierSub L_loop hLoopEdgesBdry,
      ?_, hLoopEdgesBdry, ?_, ?_, ?_⟩
    · intro hLen
      obtain ⟨h0_eq, h1_eq⟩ := hHead01 hLen
      dsimp only
      rw [h0_eq, h1_eq]
      exact ⟨hτ₀, hdTri01, hzs_in_D _ (List.getElem_mem _),
        hzs_in_D _ (List.getElem_mem _), hz₀₁_ne, hDetShift⟩
    · intro t₁ t₂ hStep k
      exact (hEdgeProps _ (hLoopDichot k)).2 t₁ t₂ hStep
    · intro hLt1
      linarith
    · intro _
      exact ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hPatchAvoid⟩


theorem zh_link_loop_r3_projection_props : ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n) (ρ : ℝ)
      (L_loop : List (Fin K₁.n)) (hLen3 : 3 ≤ L_loop.length),
      let P_u := K₁.starPos u u
      let V_loop : List R3 := L_loop.map (fun z => K₁.starPos u z - P_u)
      let M := V_loop.length
      let segAt := fun k : Fin M =>
        segment ℝ (V_loop[k.val]'k.isLt)
          (V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      0 < ρ →
      Set.InjOn (K₁.starGeom u) (K₁.closedStar u) →
      (∀ w ∈ zhvlp_linkCarrier K₁ u, 0 < cubeNorm3 (K₁.starGeom u w - P_u)) →
      Set.InjOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) →
      L_loop.Nodup →
      u ∉ L_loop →
      (∀ k : Fin L_loop.length, ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧
        ({L_loop[k.val]'k.isLt,
          L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K₁.n)) ⊆ tetFinset t₁ \ {u}) →
      zhvlp_theta K₁ u ρ '' zhvlp_loopCarrier K₁.n L_loop =
        (⋃ k : Fin M, cubeSphereProj ρ '' segAt k) ∧
      (∀ k : Fin M,
        V_loop[k.val]'k.isLt ≠
          V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
      (∀ k : Fin M, ∀ v ∈ segAt k,
        ∃ w ∈ zhvlp_loopCarrier K₁.n L_loop,
          K₁.starGeom u w - P_u = v ∧
          cubeSphereProj ρ v = zhvlp_theta K₁ u ρ w) ∧
      (∀ k : Fin M, Set.InjOn (cubeSphereProj ρ) (segAt k)) ∧
      (∀ k : Fin M,
        let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        (cubeSphereProj ρ '' segAt k) ∩ (cubeSphereProj ρ '' segAt kn) ⊆
          {cubeSphereProj ρ (V_loop[kn.val]'kn.isLt)}) ∧
      (∀ i j : Fin M, i.val ≠ j.val → (i.val + 1) % M ≠ j.val → (j.val + 1) % M ≠ i.val →
        Disjoint (cubeSphereProj ρ '' segAt i) (cubeSphereProj ρ '' segAt j)) ∧
      (∀ (t_s : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (z₀ z₁ b_s : Fin K₁.n),
        t_s ∈ K₁.tets → u ∈ tetFinset t_s →
        z₀ ∈ tetFinset t_s \ {u} → z₁ ∈ tetFinset t_s \ {u} → b_s ∈ tetFinset t_s \ {u} →
        z₀ ≠ z₁ → z₀ ≠ b_s → z₁ ≠ b_s →
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let v_α := α₀ • (K₁.starPos u z₀ - P_u) + α₁ • (K₁.starPos u z₁ - P_u) +
            α₂ • (K₁.starPos u b_s - P_u)
          let w_α := α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
            α₂ • simpBarycenter K₁.n {b_s}
          w_α ∈ simplexCarrier K₁.n (tetFinset t_s \ {u}) ∧
          K₁.starGeom u w_α - P_u = v_α ∧
          0 < cubeNorm3 v_α ∧
          cubeSphereProj ρ v_α = zhvlp_theta K₁ u ρ w_α ∧
          (0 < α₀ → 0 < α₁ → 0 < α₂ →
            cubeSphereProj ρ v_α ∉ ⋃ k : Fin M, cubeSphereProj ρ '' segAt k)) :=
by
  intro N_base K₁ u ρ L_loop hLen3 P_u V_loop M segAt
    _hρ_pos hInjGeom hLinkPos hInjTheta hNodup _hu_not_loop hLoopEdges
  have hM : M = L_loop.length := List.length_map _
  have hM3 : 3 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hL_pos : 0 < L_loop.length := by omega

  
  have hSingleApply : ∀ x i : Fin K₁.n,
      simpBarycenter K₁.n {x} i = if i = x then (1 : ℝ) else 0 := by
    intro x i
    simp only [simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]

  have hSingleNonneg : ∀ x i : Fin K₁.n, 0 ≤ simpBarycenter K₁.n {x} i := by
    intro x i
    rw [hSingleApply]
    split_ifs <;> norm_num

  have hSingleSum : ∀ x : Fin K₁.n, ∑ i : Fin K₁.n, simpBarycenter K₁.n {x} i = 1 := by
    intro x
    simp_rw [hSingleApply]
    exact Fintype.sum_ite_eq' x (fun _ => (1 : ℝ))

  have hSingleMemStar : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n} {x : Fin K₁.n},
      t₁ ∈ K₁.tets → u ∈ tetFinset t₁ → x ∈ tetFinset t₁ →
      simpBarycenter K₁.n {x} ∈ K₁.closedStar u := by
    intro t₁ x ht₁ hu_t₁ hx_t₁
    refine ⟨t₁, ht₁, hu_t₁, fun i => hSingleNonneg x i, hSingleSum x, fun i hi_not => ?_⟩
    have hne : i ≠ x := fun h => hi_not (h ▸ hx_t₁)
    rw [hSingleApply, if_neg hne]

  have hGeomAdd : ∀ w₁ w₂ : Fin K₁.n → ℝ,
      K₁.starGeom u (w₁ + w₂) = K₁.starGeom u w₁ + K₁.starGeom u w₂ :=
    (zhcpsStarLin K₁ u).map_add

  have hGeomSmul : ∀ (c : ℝ) (w : Fin K₁.n → ℝ),
      K₁.starGeom u (c • w) = c • K₁.starGeom u w :=
    (zhcpsStarLin K₁ u).map_smul

  have hGeomSingle : ∀ x : Fin K₁.n,
      K₁.starGeom u (simpBarycenter K₁.n {x}) = K₁.starPos u x := by
    intro x
    have hite : ∀ i : Fin K₁.n,
        (simpBarycenter K₁.n {x} i) • K₁.starPos u i =
          if i = x then K₁.starPos u i else 0 := by
      intro i
      rw [hSingleApply]
      split_ifs <;> simp
    unfold ZHLoopMan3.starGeom
    simp_rw [hite]
    exact Fintype.sum_ite_eq' x (fun i => K₁.starPos u i)

  have hGeomShift2 : ∀ (a b : Fin K₁.n) (c₀ c₁ : ℝ), c₀ + c₁ = 1 →
      K₁.starGeom u (c₀ • simpBarycenter K₁.n {a} + c₁ • simpBarycenter K₁.n {b}) - P_u =
        c₀ • (K₁.starPos u a - P_u) + c₁ • (K₁.starPos u b - P_u) := by
    intro a b c₀ c₁ hc
    calc K₁.starGeom u (c₀ • simpBarycenter K₁.n {a} + c₁ • simpBarycenter K₁.n {b}) - P_u
        = (c₀ • K₁.starPos u a + c₁ • K₁.starPos u b) - (c₀ + c₁) • P_u := by
            rw [hGeomAdd, hGeomSmul, hGeomSmul, hGeomSingle, hGeomSingle, hc, one_smul]
      _ = (c₀ • K₁.starPos u a + c₁ • K₁.starPos u b) - (c₀ • P_u + c₁ • P_u) := by
            rw [add_smul]
      _ = c₀ • (K₁.starPos u a - P_u) + c₁ • (K₁.starPos u b - P_u) := by
            rw [smul_sub, smul_sub]; abel

  have hGeomShift3 : ∀ (z₀ z₁ b_s : Fin K₁.n) (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
      K₁.starGeom u
        (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
          α₂ • simpBarycenter K₁.n {b_s}) - P_u =
        α₀ • (K₁.starPos u z₀ - P_u) + α₁ • (K₁.starPos u z₁ - P_u) +
          α₂ • (K₁.starPos u b_s - P_u) := by
    intro z₀ z₁ b_s α₀ α₁ α₂ hsum
    calc K₁.starGeom u
          (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
            α₂ • simpBarycenter K₁.n {b_s}) - P_u
        = (α₀ • K₁.starPos u z₀ + α₁ • K₁.starPos u z₁ + α₂ • K₁.starPos u b_s) -
            (α₀ + α₁ + α₂) • P_u := by
            rw [hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul,
              hGeomSingle, hGeomSingle, hGeomSingle, hsum, one_smul]
      _ = (α₀ • K₁.starPos u z₀ + α₁ • K₁.starPos u z₁ + α₂ • K₁.starPos u b_s) -
            (α₀ • P_u + α₁ • P_u + α₂ • P_u) := by
            rw [add_smul, add_smul]
      _ = α₀ • (K₁.starPos u z₀ - P_u) + α₁ • (K₁.starPos u z₁ - P_u) +
            α₂ • (K₁.starPos u b_s - P_u) := by
            rw [smul_sub, smul_sub, smul_sub]; abel

  
  have hModAdjNe : ∀ i : ℕ, i < M → i ≠ (i + 1) % M := by
    intro i hi
    by_cases h1 : i + 1 < M
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have heq : i + 1 = M := by omega
      rw [heq, Nat.mod_self]; omega

  have hModStep2Ne : ∀ i : ℕ, i < M → i ≠ ((i + 1) % M + 1) % M := by
    intro i hi
    by_cases h2 : i + 2 < M
    · have h1 : i + 1 < M := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
    · by_cases h2eq : i + 2 = M
      · have h1 : i + 1 < M := by omega
        rw [Nat.mod_eq_of_lt h1, h2eq, Nat.mod_self]; omega
      · have h1eq : i + 1 = M := by omega
        have h1lt : 1 < M := by omega
        rw [h1eq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1lt]; omega

  have hModSuccInj : ∀ i j : ℕ, i < M → j < M → (i + 1) % M = (j + 1) % M → i = j := by
    intro i j hi hj hmod
    by_cases hi1 : i + 1 < M
    · rw [Nat.mod_eq_of_lt hi1] at hmod
      by_cases hj1 : j + 1 < M
      · rw [Nat.mod_eq_of_lt hj1] at hmod; omega
      · have hjeq : j + 1 = M := by omega
        rw [hjeq, Nat.mod_self] at hmod; omega
    · have hieq : i + 1 = M := by omega
      rw [hieq, Nat.mod_self] at hmod
      by_cases hj1 : j + 1 < M
      · rw [Nat.mod_eq_of_lt hj1] at hmod; omega
      · omega

  have hVGet : ∀ (idx : ℕ) (hidx : idx < M) (hidxL : idx < L_loop.length),
      V_loop[idx]'hidx = K₁.starPos u (L_loop[idx]'hidxL) - P_u := by
    intro idx hidx hidxL
    simp only [V_loop, List.getElem_map]

  have hLNextEq : ∀ (idx : ℕ) (h1 : (idx + 1) % M < L_loop.length)
      (h2 : (idx + 1) % L_loop.length < L_loop.length),
      L_loop[(idx + 1) % M]'h1 = L_loop[(idx + 1) % L_loop.length]'h2 := by
    intro idx h1 h2
    have hmod : (idx + 1) % M = (idx + 1) % L_loop.length := by rw [hM]
    simp only [hmod]

  
  have hC2 : ∀ k : Fin M,
      V_loop[k.val]'k.isLt ≠
        V_loop[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
    intro k hEq
    have hkL : k.val < L_loop.length := hM ▸ k.isLt
    have hknM : (k.val + 1) % M < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    have hknL : (k.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    set a := L_loop[k.val]'hkL
    set b := L_loop[(k.val + 1) % L_loop.length]'hknL
    have hV0 : V_loop[k.val]'k.isLt = K₁.starPos u a - P_u := hVGet k.val k.isLt hkL
    have hV1 : V_loop[(k.val + 1) % M]'hknM = K₁.starPos u b - P_u := by
      rw [hVGet ((k.val + 1) % M) hknM (hM ▸ hknM), hLNextEq k.val (hM ▸ hknM) hknL]
    rw [hV0, hV1] at hEq
    have hPosEq : K₁.starPos u a = K₁.starPos u b := sub_left_inj.mp hEq
    have hab_ne : a ≠ b := by
      intro hab
      have hidx_eq : k.val = (k.val + 1) % L_loop.length :=
        (List.Nodup.getElem_inj_iff hNodup).mp hab
      rw [← hM] at hidx_eq
      exact hModAdjNe k.val k.isLt hidx_eq
    obtain ⟨t₁, ht₁, hu_t₁, hsub_k⟩ := hLoopEdges ⟨k.val, hkL⟩
    have ha_t1 : a ∈ tetFinset t₁ :=
      (Finset.mem_sdiff.mp (hsub_k (by simp [a, b]))).1
    have hb_t1 : b ∈ tetFinset t₁ :=
      (Finset.mem_sdiff.mp (hsub_k (by simp [a, b]))).1
    have hGeomEq : K₁.starGeom u (simpBarycenter K₁.n {a}) =
        K₁.starGeom u (simpBarycenter K₁.n {b}) := by
      rw [hGeomSingle, hGeomSingle, hPosEq]
    have hBaryEq : simpBarycenter K₁.n {a} = simpBarycenter K₁.n {b} :=
      hInjGeom (hSingleMemStar ht₁ hu_t₁ ha_t1) (hSingleMemStar ht₁ hu_t₁ hb_t1) hGeomEq
    have hEval := congr_fun hBaryEq a
    rw [hSingleApply, hSingleApply, if_pos rfl, if_neg hab_ne] at hEval
    norm_num at hEval

  
  have hPairSimplexMem : ∀ (a b : Fin K₁.n) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • simpBarycenter K₁.n {a} + α • simpBarycenter K₁.n {b} ∈
        simplexCarrier K₁.n ({a, b} : Finset (Fin K₁.n)) := by
    intro a b α ⟨hα0, hα1⟩
    have h1α : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h1α (hSingleNonneg a i))
        (mul_nonneg hα0 (hSingleNonneg b i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum a, hSingleSum b]
      ring
    · intro i hi_not
      have hia : i ≠ a := fun h => hi_not (by simp [h])
      have hib : i ≠ b := fun h => hi_not (by simp [h])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply,
        if_neg hia, if_neg hib, mul_zero, add_zero]

  have hPairSimplexUnpack : ∀ {a b : Fin K₁.n}, a ≠ b →
      ∀ {w : Fin K₁.n → ℝ}, w ∈ simplexCarrier K₁.n ({a, b} : Finset (Fin K₁.n)) →
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        w = (1 - α) • simpBarycenter K₁.n {a} + α • simpBarycenter K₁.n {b} := by
    intro a b hab w ⟨hw_nn, hw_sum, hw_supp⟩
    have hsum_ab : w a + w b = 1 := by
      have hsub : ({a, b} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
      have heq : ∑ x ∈ ({a, b} : Finset (Fin K₁.n)), w x = ∑ x : Fin K₁.n, w x :=
        Finset.sum_subset hsub (fun x _ hx => hw_supp x hx)
      rw [Finset.sum_pair hab, hw_sum] at heq
      exact heq
    refine ⟨w b, ⟨hw_nn b, by linarith [hw_nn a]⟩, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, if_neg hab, mul_one, mul_zero, add_zero]
      linarith
    · by_cases hib : i = b
      · subst hib
        simp only [if_neg hia, ↓reduceIte, mul_zero, mul_one, zero_add]
      · have hi_not : i ∉ ({a, b} : Finset (Fin K₁.n)) := by simp [hia, hib]
        simp only [if_neg hia, if_neg hib, mul_zero, add_zero, hw_supp i hi_not]

  have hLoopSubLink : ∀ {w : Fin K₁.n → ℝ},
      w ∈ zhvlp_loopCarrier K₁.n L_loop → w ∈ zhvlp_linkCarrier K₁ u := by
    rintro w ⟨k', hw_ek'⟩
    obtain ⟨t₁, ht₁, hu_t₁, hsub_k'⟩ := hLoopEdges k'
    exact ⟨t₁, ht₁, hu_t₁, hw_ek'.1, hw_ek'.2.1, fun i hi => hw_ek'.2.2 i (fun he => hi (hsub_k' he))⟩

  have hSegEdgePull : ∀ (k : Fin M) (v : R3), v ∈ segAt k →
      ∃ w : Fin K₁.n → ℝ,
        w ∈ simplexCarrier K₁.n
          ({L_loop[k.val]'(hM ▸ k.isLt),
            L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ hL_pos)} :
            Finset (Fin K₁.n)) ∧
        w ∈ zhvlp_loopCarrier K₁.n L_loop ∧
        K₁.starGeom u w - P_u = v ∧
        cubeSphereProj ρ v = zhvlp_theta K₁ u ρ w := by
    intro k v hv
    have hkL : k.val < L_loop.length := hM ▸ k.isLt
    have hknM : (k.val + 1) % M < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    have hknL : (k.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    set a := L_loop[k.val]'hkL
    set b := L_loop[(k.val + 1) % L_loop.length]'hknL
    have hv_img : v ∈ (fun α : ℝ =>
        (1 - α) • (V_loop[k.val]'k.isLt) + α • (V_loop[(k.val + 1) % M]'hknM)) ''
          Set.Icc (0 : ℝ) 1 := by
      simpa only [segAt, segment_eq_image ℝ] using hv
    rcases hv_img with ⟨α, hα, rfl⟩
    let w : Fin K₁.n → ℝ := (1 - α) • simpBarycenter K₁.n {a} + α • simpBarycenter K₁.n {b}
    have hw_ab : w ∈ simplexCarrier K₁.n ({a, b} : Finset (Fin K₁.n)) :=
      hPairSimplexMem a b hα
    have hw_loop : w ∈ zhvlp_loopCarrier K₁.n L_loop :=
      ⟨⟨k.val, hkL⟩, hw_ab⟩
    have hV0 : V_loop[k.val]'k.isLt = K₁.starPos u a - P_u := hVGet k.val k.isLt hkL
    have hV1 : V_loop[(k.val + 1) % M]'hknM = K₁.starPos u b - P_u := by
      rw [hVGet ((k.val + 1) % M) hknM (hM ▸ hknM), hLNextEq k.val (hM ▸ hknM) hknL]
    have hw_geom : K₁.starGeom u w - P_u =
        (1 - α) • (V_loop[k.val]'k.isLt) + α • (V_loop[(k.val + 1) % M]'hknM) := by
      rw [hV0, hV1]
      exact hGeomShift2 a b (1 - α) α (by ring)
    refine ⟨w, hw_ab, hw_loop, hw_geom, ?_⟩
    unfold zhvlp_theta
    change _ = cubeSphereProj ρ (K₁.starGeom u w - P_u)
    rw [hw_geom]

  
  have hC3 : ∀ k : Fin M, ∀ v ∈ segAt k,
      ∃ w ∈ zhvlp_loopCarrier K₁.n L_loop,
        K₁.starGeom u w - P_u = v ∧
        cubeSphereProj ρ v = zhvlp_theta K₁ u ρ w := by
    intro k v hv
    obtain ⟨w, _, hw_loop, hw_geom, hw_proj⟩ := hSegEdgePull k v hv
    exact ⟨w, hw_loop, hw_geom, hw_proj⟩

  
  have hC1 : zhvlp_theta K₁ u ρ '' zhvlp_loopCarrier K₁.n L_loop =
      (⋃ k : Fin M, cubeSphereProj ρ '' segAt k) := by
    apply Set.Subset.antisymm
    · rintro q ⟨w, ⟨k', hw_ek'⟩, rfl⟩
      have hkM : k'.val < M := hM.symm ▸ k'.isLt
      let k : Fin M := ⟨k'.val, hkM⟩
      have hknM : (k.val + 1) % M < M := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hknL : (k'.val + 1) % L_loop.length < L_loop.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt)
      set a := L_loop[k'.val]'k'.isLt
      set b := L_loop[(k'.val + 1) % L_loop.length]'hknL
      have hab_ne : a ≠ b := by
        intro hab
        have hidx_eq : k'.val = (k'.val + 1) % L_loop.length :=
          (List.Nodup.getElem_inj_iff hNodup).mp hab
        have hidx_M : k.val = (k.val + 1) % M := by
          change k'.val = (k'.val + 1) % M
          rw [hM]
          exact hidx_eq
        exact hModAdjNe k.val hkM hidx_M
      obtain ⟨α, hα, rfl⟩ := hPairSimplexUnpack hab_ne hw_ek'
      have hV0 : V_loop[k.val]'k.isLt = K₁.starPos u a - P_u := hVGet k.val k.isLt k'.isLt
      have hV1 : V_loop[(k.val + 1) % M]'hknM = K₁.starPos u b - P_u := by
        rw [hVGet ((k.val + 1) % M) hknM (hM ▸ hknM), hLNextEq k.val (hM ▸ hknM) hknL]
      let v : R3 := (1 - α) • (V_loop[k.val]'k.isLt) + α • (V_loop[(k.val + 1) % M]'hknM)
      have hv_seg : v ∈ segAt k := by
        simp only [segAt, segment_eq_image ℝ]
        exact ⟨α, hα, rfl⟩
      have hw_geom : K₁.starGeom u
          ((1 - α) • simpBarycenter K₁.n {a} + α • simpBarycenter K₁.n {b}) - P_u = v := by
        dsimp only [v]
        rw [hV0, hV1]
        exact hGeomShift2 a b (1 - α) α (by ring)
      refine Set.mem_iUnion.mpr ⟨k, v, hv_seg, ?_⟩
      unfold zhvlp_theta
      change cubeSphereProj ρ v = cubeSphereProj ρ (K₁.starGeom u _ - P_u)
      rw [hw_geom]
    · intro q hq
      rcases Set.mem_iUnion.mp hq with ⟨k, v, hv, rfl⟩
      obtain ⟨w, hw_loop, _, hw_proj⟩ := hC3 k v hv
      exact ⟨w, hw_loop, hw_proj.symm⟩

  
  have hC4 : ∀ k : Fin M, Set.InjOn (cubeSphereProj ρ) (segAt k) := by
    intro k v₁ hv₁ v₂ hv₂ hEq
    obtain ⟨w₁, hw₁_loop, hw₁_geom, hw₁_proj⟩ := hC3 k v₁ hv₁
    obtain ⟨w₂, hw₂_loop, hw₂_geom, hw₂_proj⟩ := hC3 k v₂ hv₂
    have hθ : zhvlp_theta K₁ u ρ w₁ = zhvlp_theta K₁ u ρ w₂ :=
      hw₁_proj.symm.trans (hEq.trans hw₂_proj)
    have hw_eq : w₁ = w₂ := hInjTheta (hLoopSubLink hw₁_loop) (hLoopSubLink hw₂_loop) hθ
    rw [← hw₁_geom, ← hw₂_geom, hw_eq]

  
  have hC5 : ∀ k : Fin M,
      let kn : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      (cubeSphereProj ρ '' segAt k) ∩ (cubeSphereProj ρ '' segAt kn) ⊆
        {cubeSphereProj ρ (V_loop[kn.val]'kn.isLt)} := by
    intro k kn
    rintro q ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hq_eq⟩⟩
    obtain ⟨w₁, hw₁_ab, hw₁_loop, _, hw₁_proj⟩ := hSegEdgePull k v₁ hv₁
    obtain ⟨w₂, hw₂_bc, hw₂_loop, _, hw₂_proj⟩ := hSegEdgePull kn v₂ hv₂
    have hθ : zhvlp_theta K₁ u ρ w₁ = zhvlp_theta K₁ u ρ w₂ :=
      hw₁_proj.symm.trans (hq_eq.symm.trans hw₂_proj)
    have hw_eq : w₁ = w₂ := hInjTheta (hLoopSubLink hw₁_loop) (hLoopSubLink hw₂_loop) hθ
    have hkL : k.val < L_loop.length := hM ▸ k.isLt
    have hknL : (k.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    have hknL' : kn.val < L_loop.length := hM ▸ kn.isLt
    have hknnL : (kn.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    set a := L_loop[k.val]'hkL
    set b := L_loop[(k.val + 1) % L_loop.length]'hknL
    set c := L_loop[(kn.val + 1) % L_loop.length]'hknnL
    have hb_eq : L_loop[kn.val]'hknL' = b := hLNextEq k.val hknL' hknL
    rw [hb_eq] at hw₂_bc
    have hab : a ≠ b := by
      intro heq
      have hidx_eq : k.val = (k.val + 1) % L_loop.length :=
        (List.Nodup.getElem_inj_iff hNodup).mp heq
      rw [← hM] at hidx_eq
      exact hModAdjNe k.val k.isLt hidx_eq
    have hac : a ≠ c := by
      intro heq
      have hidx_eq : k.val = (kn.val + 1) % L_loop.length :=
        (List.Nodup.getElem_inj_iff hNodup).mp heq
      change k.val = ((k.val + 1) % M + 1) % L_loop.length at hidx_eq
      rw [← hM] at hidx_eq
      exact hModStep2Ne k.val k.isLt hidx_eq
    have ha_not_bc : a ∉ ({b, c} : Finset (Fin K₁.n)) := by simp [hab, hac]
    have hw₁_a : w₁ a = 0 := by
      rw [hw_eq]
      exact hw₂_bc.2.2 a ha_not_bc
    have hw₁_other : ∀ x : Fin K₁.n, x ≠ b → w₁ x = 0 := by
      intro x hxb
      by_cases hxa : x = a
      · subst hxa; exact hw₁_a
      · exact hw₁_ab.2.2 x (by simp [hxa, hxb])
    have hw₁_b : w₁ b = 1 := by
      have hsum_single : ∑ x : Fin K₁.n, w₁ x = w₁ b := Fintype.sum_eq_single b hw₁_other
      linarith [hw₁_ab.2.1, hsum_single]
    have hw₁_single : w₁ = simpBarycenter K₁.n {b} := by
      ext x
      rw [hSingleApply]
      by_cases hxb : x = b
      · subst hxb; simp [hw₁_b]
      · simp [hxb, hw₁_other x hxb]
    have hVkn : V_loop[kn.val]'kn.isLt = K₁.starPos u b - P_u := by
      rw [hVGet kn.val kn.isLt hknL', hb_eq]
    rw [Set.mem_singleton_iff, hw₁_proj, hw₁_single]
    unfold zhvlp_theta
    change cubeSphereProj ρ (K₁.starGeom u (simpBarycenter K₁.n {b}) - P_u) = _
    rw [hGeomSingle, ← hVkn]

  
  have hC6 : ∀ i j : Fin M, i.val ≠ j.val → (i.val + 1) % M ≠ j.val → (j.val + 1) % M ≠ i.val →
      Disjoint (cubeSphereProj ρ '' segAt i) (cubeSphereProj ρ '' segAt j) := by
    intro i j hij hi1j hj1i
    rw [Set.disjoint_left]
    rintro q ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hq_eq⟩
    obtain ⟨w₁, hw₁_i, hw₁_loop, _, hw₁_proj⟩ := hSegEdgePull i v₁ hv₁
    obtain ⟨w₂, hw₂_j, hw₂_loop, _, hw₂_proj⟩ := hSegEdgePull j v₂ hv₂
    have hθ : zhvlp_theta K₁ u ρ w₁ = zhvlp_theta K₁ u ρ w₂ :=
      hw₁_proj.symm.trans (hq_eq.symm.trans hw₂_proj)
    have hw_eq : w₁ = w₂ := hInjTheta (hLoopSubLink hw₁_loop) (hLoopSubLink hw₂_loop) hθ
    have hiL : i.val < L_loop.length := hM ▸ i.isLt
    have hi1L : (i.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    have hjL : j.val < L_loop.length := hM ▸ j.isLt
    have hj1L : (j.val + 1) % L_loop.length < L_loop.length := Nat.mod_lt _ hL_pos
    set a_i := L_loop[i.val]'hiL
    set b_i := L_loop[(i.val + 1) % L_loop.length]'hi1L
    set a_j := L_loop[j.val]'hjL
    set b_j := L_loop[(j.val + 1) % L_loop.length]'hj1L
    have haiaj : a_i ≠ a_j := fun h => hij ((List.Nodup.getElem_inj_iff hNodup).mp h)
    have hbiaj : b_i ≠ a_j := by
      intro h
      have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h
      rw [← hM] at hidx
      exact hi1j hidx
    have haibj : a_i ≠ b_j := by
      intro h
      have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h
      rw [← hM] at hidx
      exact hj1i hidx.symm
    have hbibj : b_i ≠ b_j := by
      intro h
      have hidx := (List.Nodup.getElem_inj_iff hNodup).mp h
      rw [← hM] at hidx
      exact hij (hModSuccInj i.val j.val i.isLt j.isLt hidx)
    have hw₁_zero : ∀ x : Fin K₁.n, w₁ x = 0 := by
      intro x
      by_cases hx_i : x ∈ ({a_i, b_i} : Finset (Fin K₁.n))
      · rw [hw_eq]
        apply hw₂_j.2.2 x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_i ⊢
        rcases hx_i with rfl | rfl
        · exact not_or.mpr ⟨haiaj, haibj⟩
        · exact not_or.mpr ⟨hbiaj, hbibj⟩
      · exact hw₁_i.2.2 x hx_i
    have hsum_zero : ∑ x : Fin K₁.n, w₁ x = 0 := by
      simp [hw₁_zero]
    linarith [hw₁_i.2.1, hsum_zero]

  
  have hC7 : ∀ (t_s : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (z₀ z₁ b_s : Fin K₁.n),
      t_s ∈ K₁.tets → u ∈ tetFinset t_s →
      z₀ ∈ tetFinset t_s \ {u} → z₁ ∈ tetFinset t_s \ {u} → b_s ∈ tetFinset t_s \ {u} →
      z₀ ≠ z₁ → z₀ ≠ b_s → z₁ ≠ b_s →
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let v_α := α₀ • (K₁.starPos u z₀ - P_u) + α₁ • (K₁.starPos u z₁ - P_u) +
          α₂ • (K₁.starPos u b_s - P_u)
        let w_α := α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
          α₂ • simpBarycenter K₁.n {b_s}
        w_α ∈ simplexCarrier K₁.n (tetFinset t_s \ {u}) ∧
        K₁.starGeom u w_α - P_u = v_α ∧
        0 < cubeNorm3 v_α ∧
        cubeSphereProj ρ v_α = zhvlp_theta K₁ u ρ w_α ∧
        (0 < α₀ → 0 < α₁ → 0 < α₂ →
          cubeSphereProj ρ v_α ∉ ⋃ k : Fin M, cubeSphereProj ρ '' segAt k) := by
    intro t_s z₀ z₁ b_s ht_s hu_ts hz₀ hz₁ hb_s hz₀₁ hz₀b hz₁b
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum v_α w_α
    have hw_α : w_α ∈ simplexCarrier K₁.n (tetFinset t_s \ {u}) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg (mul_nonneg hα₀ (hSingleNonneg z₀ i))
            (mul_nonneg hα₁ (hSingleNonneg z₁ i)))
          (mul_nonneg hα₂ (hSingleNonneg b_s i))
      · simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum z₀, hSingleSum z₁, hSingleSum b_s]
        linarith
      · intro i hi_not
        have hi0 : i ≠ z₀ := fun h => hi_not (h ▸ hz₀)
        have hi1 : i ≠ z₁ := fun h => hi_not (h ▸ hz₁)
        have hib : i ≠ b_s := fun h => hi_not (h ▸ hb_s)
        simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply,
          if_neg hi0, if_neg hi1, if_neg hib, mul_zero, add_zero]
    have hGeom_α : K₁.starGeom u w_α - P_u = v_α :=
      hGeomShift3 z₀ z₁ b_s α₀ α₁ α₂ hsum
    have hw_α_lk : w_α ∈ zhvlp_linkCarrier K₁ u := ⟨t_s, ht_s, hu_ts, hw_α⟩
    have hNorm_α : 0 < cubeNorm3 v_α := by
      rw [← hGeom_α]
      exact hLinkPos w_α hw_α_lk
    have hProj_α : cubeSphereProj ρ v_α = zhvlp_theta K₁ u ρ w_α := by
      unfold zhvlp_theta
      change cubeSphereProj ρ v_α = cubeSphereProj ρ (K₁.starGeom u w_α - P_u)
      rw [hGeom_α]
    refine ⟨hw_α, hGeom_α, hNorm_α, hProj_α, ?_⟩
    intro hα₀_pos hα₁_pos hα₂_pos hInUnion
    rw [← hC1, hProj_α] at hInUnion
    rcases hInUnion with ⟨w', hw'_loop, hθ_eq⟩
    have hw'_eq : w' = w_α := hInjTheta (hLoopSubLink hw'_loop) hw_α_lk hθ_eq
    rcases hw'_loop with ⟨k', hw'_ek⟩
    set ek : Finset (Fin K₁.n) :=
      {L_loop[k'.val]'k'.isLt,
        L_loop[(k'.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt))}
    have hw_z0 : w_α z₀ = α₀ := by
      simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply,
        ↓reduceIte, if_neg hz₀₁, if_neg hz₀b, mul_one, mul_zero, add_zero]
    have hw_z1 : w_α z₁ = α₁ := by
      simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply,
        if_neg hz₀₁.symm, ↓reduceIte, if_neg hz₁b, mul_one, mul_zero, zero_add, add_zero]
    have hw_bs : w_α b_s = α₂ := by
      simp only [w_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleApply,
        if_neg hz₀b.symm, if_neg hz₁b.symm, ↓reduceIte, mul_one, mul_zero, zero_add]
    have hSub32 : ({z₀, z₁, b_s} : Finset (Fin K₁.n)) ⊆ ek := by
      intro x hx
      have hpos : 0 < w' x := by
        rw [hw'_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · linarith
        · linarith
        · linarith
      by_contra hnot
      have hz := hw'_ek.2.2 x hnot
      linarith
    have hCard3 : ({z₀, z₁, b_s} : Finset (Fin K₁.n)).card = 3 := by
      have hnot0 : z₀ ∉ ({z₁, b_s} : Finset (Fin K₁.n)) := by simp [hz₀₁, hz₀b]
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_pair hz₁b]
    have hCard2 : ek.card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
    have hLe := Finset.card_le_card hSub32
    omega

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩


theorem zh_link_collar_detour_and_dual_step_constancy : WindingEngineSpec →
    ∀ {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n)) (u : Fin K₁.n)
      (ρ : ℝ) (L_loop : List (Fin K₁.n)) (hLen3 : 3 ≤ L_loop.length)
      (S_dom : Set R3) (Φ_chart : R3 → ℝ × ℝ) (Q : List (ℝ × ℝ))
      (t_pos t_neg : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (b_pos b_neg : Fin K₁.n) (isInt : Bool) (s_mid ε : ℝ),
      let z₀ := L_loop[0]'(by omega)
      let z₁ := L_loop[1]'(by omega)
      let P_u := K₁.starPos u u
      let V_mid := (1 - s_mid) • (K₁.starPos u z₀ - P_u) + s_mid • (K₁.starPos u z₁ - P_u)
      (K₁.tets.map tetFinset).Nodup →
      (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) →
      u ∈ DVerts → z₀ ∈ DVerts → z₁ ∈ DVerts →
      b_pos ∉ DVerts → b_neg ∉ DVerts →
      z₀ ≠ z₁ → b_pos ≠ b_neg →
      t_pos ∈ K₁.tets → tetFinset t_pos = {u, z₀, z₁, b_pos} →
      t_neg ∈ K₁.tets → tetFinset t_neg = {u, z₀, z₁, b_neg} →
      0 < ρ →
      ContinuousOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) →
      Set.InjOn (zhvlp_theta K₁ u ρ) (zhvlp_linkCarrier K₁ u) →
      zhvlp_loopCarrier K₁.n L_loop ⊆ zhvlp_linkCarrier K₁ u →
      (∀ w ∈ zhvlp_loopCarrier K₁.n L_loop, zhvlp_theta K₁ u ρ w ∈ S_dom) →
      ContinuousOn Φ_chart S_dom →
      Set.InjOn Φ_chart S_dom →
      3 ≤ Q.length →
      polyEdgeSet2D Q = Φ_chart '' (zhvlp_theta K₁ u ρ '' zhvlp_loopCarrier K₁.n L_loop) →
      (∀ t₁ t₂, ZHNonDiskDualStep K₁ DVerts u t₁ t₂ → ∀ k : Fin L_loop.length,
        (tetFinset t₁ ∩ tetFinset t₂) \ {u} ≠
          ({L_loop[k.val]'k.isLt,
            L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n))) →
      (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ → (isInt = false ∨ t₁ ≠ t_neg) →
        ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}), zhvlp_theta K₁ u ρ w ∈ S_dom) →
      (isInt = true →
        (∀ v ∈ L_loop, v ∈ DVerts) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
          zhvlp_theta K₁ u ρ (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
            α₂ • simpBarycenter K₁.n {b_neg}) ∈ S_dom)) →
      0 < s_mid → s_mid < 1 → 0 < ε → ε ≤ 1 / 8 →
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_pos t_neg →
      wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_pos - P_u)))) =
        wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_neg - P_u)))) :=
by
  intro hWind N_base K₁ DVerts u ρ L_loop hLen3 S_dom Φ_chart Q t_pos t_neg b_pos b_neg
    isInt s_mid ε z₀ z₁ P_u V_mid _hNodupMap hTetCard4 hu hz₀_D hz₁_D hb_pos_notD hb_neg_notD
    hz₀₁_ne hb_pos_ne_neg ht_pos htet_pos ht_neg htet_neg _hρ_pos hContTheta hInjTheta
    hLoopSubLink hLoopInSdom hContChart hInjChart hQLen3 hQEdges hDualStepNotLoop
    hOtherTetsInSdom hIntProps hs0 hs1 hε0 hε_le hPath
  let Θ : (Fin K₁.n → ℝ) → R3 := zhvlp_theta K₁ u ρ
  let Ψ : (Fin K₁.n → ℝ) → ℝ × ℝ := fun w => Φ_chart (Θ w)
  let Ω : Set (Fin K₁.n → ℝ) :=
    {w | w ∈ zhvlp_linkCarrier K₁ u ∧ Θ w ∈ S_dom ∧ w ∉ zhvlp_loopCarrier K₁.n L_loop}
  have hConstOmega : ∀ (C : Set (Fin K₁.n → ℝ)), IsPreconnected C → C ⊆ Ω →
      ∀ w₀ ∈ C, ∀ w₁ ∈ C, wRay Q (Ψ w₀) = wRay Q (Ψ w₁) := by
    intro C hPreC hSub w₀ hw₀ w₁ hw₁
    have hContPsi : ContinuousOn Ψ C :=
      hContChart.comp (hContTheta.mono (fun w hw => (hSub hw).1)) (fun w hw => (hSub hw).2.1)
    have hPreImg : IsPreconnected (Ψ '' C) := hPreC.image Ψ hContPsi
    have hDisj : Disjoint (Ψ '' C) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      rintro p ⟨wa, hwa_C, rfl⟩ hpQ
      rw [hQEdges] at hpQ
      rcases hpQ with ⟨_, ⟨wb, hwb_loop, rfl⟩, hChartEq⟩
      have hwa_Ω := hSub hwa_C
      have hThetaEq : Θ wa = Θ wb :=
        hInjChart hwa_Ω.2.1 (hLoopInSdom wb hwb_loop) hChartEq.symm
      have hwEq : wa = wb :=
        hInjTheta hwa_Ω.1 (hLoopSubLink hwb_loop) hThetaEq
      exact hwa_Ω.2.2 (hwEq ▸ hwb_loop)
    exact hWind.2.2.1 Q hQLen3 (Ψ '' C) hPreImg hDisj
      (Ψ w₀) (Set.mem_image_of_mem Ψ hw₀) (Ψ w₁) (Set.mem_image_of_mem Ψ hw₁)
  have hConstSeg : ∀ (w₀ w₁ : Fin K₁.n → ℝ), segment ℝ w₀ w₁ ⊆ Ω →
      wRay Q (Ψ w₀) = wRay Q (Ψ w₁) := by
    intro w₀ w₁ hSub
    exact hConstOmega (segment ℝ w₀ w₁) (convex_segment (𝕜 := ℝ) w₀ w₁).isPreconnected hSub
      w₀ (left_mem_segment ℝ w₀ w₁) w₁ (right_mem_segment ℝ w₀ w₁)

  have hConvSimp : ∀ s : Finset (Fin K₁.n), Convex ℝ (simplexCarrier K₁.n s) := by
    intro s w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₁.2.1, hw₂.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]
  have hMonoSimp : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      simplexCarrier K₁.n s₁ ⊆ simplexCarrier K₁.n s₂ :=
    fun hsub _ hw => ⟨hw.1, hw.2.1, fun i hi2 => hw.2.2 i (fun hi1 => hi2 (hsub hi1))⟩
  have hBaryMem : ∀ {s : Finset (Fin K₁.n)}, s.Nonempty →
      simpBarycenter K₁.n s ∈ simplexCarrier K₁.n s ∧
      ∀ x ∈ s, 0 < simpBarycenter K₁.n s x := by
    intro s hs
    have hcard_pos_nat : 0 < s.card := Finset.card_pos.mpr hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [simpBarycenter]
      split_ifs
      · exact le_of_lt (one_div_pos.mpr hcard_pos)
      · exact le_rfl
    · dsimp only [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hcard_pos)]
    · intro i hi
      simp [simpBarycenter, hi]
    · intro x hx
      simp only [simpBarycenter, hx, ↓reduceIte]
      exact one_div_pos.mpr hcard_pos

  let eV : Fin K₁.n → (Fin K₁.n → ℝ) := fun x => simpBarycenter K₁.n {x}
  have heV_apply : ∀ x i : Fin K₁.n, eV x i = if i = x then 1 else 0 := by
    intro x i
    simp [eV, simpBarycenter]
  have hSingleGeom : ∀ x : Fin K₁.n, K₁.starGeom u (eV x) = K₁.starPos u x := by
    intro x
    dsimp only [ZHLoopMan3.starGeom]
    simp [heV_apply]
  have hLinGeom3 : ∀ (x₀ x₁ x₂ : Fin K₁.n) (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
      K₁.starGeom u (c₀ • eV x₀ + c₁ • eV x₁ + c₂ • eV x₂) - P_u =
        c₀ • (K₁.starPos u x₀ - P_u) + c₁ • (K₁.starPos u x₁ - P_u) +
          c₂ • (K₁.starPos u x₂ - P_u) := by
    intro x₀ x₁ x₂ c₀ c₁ c₂ hc
    have hAdd := (zhcpsStarLin K₁ u).map_add
    have hSmul := (zhcpsStarLin K₁ u).map_smul
    change (zhcpsStarLin K₁ u) (c₀ • eV x₀ + c₁ • eV x₁ + c₂ • eV x₂) - P_u = _
    rw [hAdd, hAdd, hSmul, hSmul, hSmul]
    change c₀ • K₁.starGeom u (eV x₀) + c₁ • K₁.starGeom u (eV x₁) +
      c₂ • K₁.starGeom u (eV x₂) - P_u = _
    rw [hSingleGeom, hSingleGeom, hSingleGeom]
    calc c₀ • K₁.starPos u x₀ + c₁ • K₁.starPos u x₁ + c₂ • K₁.starPos u x₂ - P_u
        = c₀ • K₁.starPos u x₀ + c₁ • K₁.starPos u x₁ + c₂ • K₁.starPos u x₂ -
            (c₀ + c₁ + c₂) • P_u := by rw [hc, one_smul]
      _ = c₀ • (K₁.starPos u x₀ - P_u) + c₁ • (K₁.starPos u x₁ - P_u) +
            c₂ • (K₁.starPos u x₂ - P_u) := by
            simp only [add_smul, smul_sub]
            abel

  have hu_ne_bp : u ≠ b_pos := fun h => hb_pos_notD (h ▸ hu)
  have hz₀_ne_bp : z₀ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₀_D)
  have hz₁_ne_bp : z₁ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₁_D)
  have hu_ne_bn : u ≠ b_neg := fun h => hb_neg_notD (h ▸ hu)
  have hz₀_ne_bn : z₀ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₀_D)
  have hz₁_ne_bn : z₁ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₁_D)
  have hu_ne_z₀ : u ≠ z₀ := by
    intro h
    have hsub : tetFinset t_pos = {z₀, z₁, b_pos} := by
      rw [htet_pos, h]
      simp
    have hc4 : (tetFinset t_pos).card = 4 := hTetCard4 t_pos ht_pos
    rw [hsub] at hc4
    have hle1 := Finset.card_insert_le z₀ ({z₁, b_pos} : Finset (Fin K₁.n))
    have hle2 := Finset.card_insert_le z₁ ({b_pos} : Finset (Fin K₁.n))
    have hle3 : ({b_pos} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton b_pos
    omega
  have hu_ne_z₁ : u ≠ z₁ := by
    intro h
    have hsub : tetFinset t_pos = {z₀, z₁, b_pos} := by
      rw [htet_pos, h]
      ext x
      simp
    have hc4 : (tetFinset t_pos).card = 4 := hTetCard4 t_pos ht_pos
    rw [hsub] at hc4
    have hle1 := Finset.card_insert_le z₀ ({z₁, b_pos} : Finset (Fin K₁.n))
    have hle2 := Finset.card_insert_le z₁ ({b_pos} : Finset (Fin K₁.n))
    have hle3 : ({b_pos} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton b_pos
    omega
  have hu_tpos : u ∈ tetFinset t_pos := by rw [htet_pos]; simp
  have hu_tneg : u ∈ tetFinset t_neg := by rw [htet_neg]; simp
  have hsdiff_pos : tetFinset t_pos \ {u} = {z₀, z₁, b_pos} := by
    ext x
    rw [htet_pos]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hu_ne_z₀.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_z₁.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu_ne_bp.symm⟩
  have hsdiff_neg : tetFinset t_neg \ {u} = {z₀, z₁, b_neg} := by
    ext x
    rw [htet_neg]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hu_ne_z₀.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_z₁.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu_ne_bn.symm⟩
  have ht_pos_ne_neg : t_pos ≠ t_neg := by
    intro heq
    have hmem : b_pos ∈ tetFinset t_neg := by rw [← heq, htet_pos]; simp
    rw [htet_neg] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | hbn
    · exact hb_pos_notD hu
    · exact hb_pos_notD hz₀_D
    · exact hb_pos_notD hz₁_D
    · exact hb_pos_ne_neg hbn
  have hFaceCard3 : ∀ t ∈ K₁.tets, u ∈ tetFinset t → (tetFinset t \ {u}).card = 3 := by
    intro t ht hu_t
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_t)
    have h2 := hTetCard4 t ht
    have h3 : ({u} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton u
    omega

  have hSuppSub : ∀ {s : Finset (Fin K₁.n)} {w : Fin K₁.n → ℝ},
      w ∈ simplexCarrier K₁.n s → ∀ x : Fin K₁.n, 0 < w x → x ∈ s := by
    intro s w hw x hpos
    by_contra hxs
    linarith [hw.2.2 x hxs]
  have hLoopEdgeCardLe2 : ∀ k : Fin L_loop.length,
      ({L_loop[k.val]'k.isLt,
        L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K₁.n)).card ≤ 2 := by
    intro k
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hNotLoopCard3 : ∀ (f : Finset (Fin K₁.n)) (w : Fin K₁.n → ℝ),
      f.card = 3 → (∀ x ∈ f, 0 < w x) → w ∉ zhvlp_loopCarrier K₁.n L_loop := by
    rintro f w hf3 hpos ⟨k, hw_k⟩
    have hsub : f ⊆
        ({L_loop[k.val]'k.isLt,
          L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) := fun x hx => hSuppSub hw_k x (hpos x hx)
    have hle1 := Finset.card_le_card hsub
    have hle2 := hLoopEdgeCardLe2 k
    omega
  have hNotLoopDualBary : ∀ {t₁ t₂}, ZHNonDiskDualStep K₁ DVerts u t₁ t₂ →
      let e₁₂ := (tetFinset t₁ ∩ tetFinset t₂) \ {u}
      e₁₂.card = 2 ∧ ¬ (e₁₂ ⊆ DVerts) ∧
        simpBarycenter K₁.n e₁₂ ∉ zhvlp_loopCarrier K₁.n L_loop := by
    intro t₁ t₂ hStep
    rcases hStep with ⟨ht₁, ht₂, hu₁, hu₂, hc3, hnotD⟩
    dsimp only
    set e₁₂ : Finset (Fin K₁.n) := (tetFinset t₁ ∩ tetFinset t₂) \ {u}
    have hu_inter : u ∈ tetFinset t₁ ∩ tetFinset t₂ := Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
    have hcard_e : e₁₂.card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_inter)
      change e₁₂.card + ({u} : Finset (Fin K₁.n)).card = (tetFinset t₁ ∩ tetFinset t₂).card at h1
      rw [hc3, Finset.card_singleton] at h1
      omega
    have he_notD : ¬ (e₁₂ ⊆ DVerts) := by
      intro hsubD
      apply hnotD
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ hu
      · exact hsubD (Finset.mem_sdiff.mpr ⟨hx, by simp [hxu]⟩)
    refine ⟨hcard_e, he_notD, ?_⟩
    rintro ⟨k, hw_k⟩
    have he_ne : e₁₂.Nonempty := Finset.card_pos.mp (by omega)
    have hpos_e := (hBaryMem he_ne).2
    have hsub_ek : e₁₂ ⊆
        ({L_loop[k.val]'k.isLt,
          L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) :=
      fun x hx => hSuppSub hw_k x (hpos_e x hx)
    have hle_ek := hLoopEdgeCardLe2 k
    have heq_ek := Finset.eq_of_subset_of_card_le hsub_ek (by omega)
    exact hDualStepNotLoop t₁ t₂ ⟨ht₁, ht₂, hu₁, hu₂, hc3, hnotD⟩ k heq_ek
  have hNotLoopPosBneg : ∀ (hisInt : isInt = true) (w : Fin K₁.n → ℝ),
      0 < w b_neg → w ∉ zhvlp_loopCarrier K₁.n L_loop := by
    rintro hisInt w hpos ⟨k, hw_k⟩
    have hb_ek := hSuppSub hw_k b_neg hpos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_ek
    have hb_mem : b_neg ∈ L_loop := by
      rcases hb_ek with h1 | h2
      · rw [h1]; exact List.getElem_mem _
      · rw [h2]; exact List.getElem_mem _
    exact hb_neg_notD ((hIntProps hisInt).1 b_neg hb_mem)

  let w_neg_rep : Fin K₁.n → ℝ :=
    (7 / 16 : ℝ) • eV z₀ + (7 / 16 : ℝ) • eV z₁ + (1 / 8 : ℝ) • eV b_neg
  let rep : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → (Fin K₁.n → ℝ) :=
    fun t => if isInt && decide (t = t_neg) then w_neg_rep
             else simpBarycenter K₁.n (tetFinset t \ {u})
  let α₀ : ℝ := (1 - ε) * (1 - s_mid)
  let α₁ : ℝ := (1 - ε) * s_mid
  let α₂ : ℝ := ε
  let w_pos : Fin K₁.n → ℝ := α₀ • eV z₀ + α₁ • eV z₁ + α₂ • eV b_pos
  let w_neg : Fin K₁.n → ℝ := α₀ • eV z₀ + α₁ • eV z₁ + α₂ • eV b_neg
  have h1s_pos : 0 < 1 - s_mid := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hα₀_pos : 0 < α₀ := mul_pos h1ε_pos h1s_pos
  have hα₁_pos : 0 < α₁ := mul_pos h1ε_pos hs0
  have hα₂_pos : 0 < α₂ := hε0
  have hα_sum : α₀ + α₁ + α₂ = 1 := by
    dsimp only [α₀, α₁, α₂]
    ring
  have hThetaPos :
      Θ w_pos = cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_pos - P_u)) := by
    dsimp only [Θ, zhvlp_theta, w_pos]
    rw [hLinGeom3 z₀ z₁ b_pos α₀ α₁ α₂ hα_sum]
    congr 1
    dsimp only [V_mid, α₀, α₁, α₂]
    rw [smul_add, smul_smul, smul_smul]
  have hThetaNeg :
      Θ w_neg = cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_neg - P_u)) := by
    dsimp only [Θ, zhvlp_theta, w_neg]
    rw [hLinGeom3 z₀ z₁ b_neg α₀ α₁ α₂ hα_sum]
    congr 1
    dsimp only [V_mid, α₀, α₁, α₂]
    rw [smul_add, smul_smul, smul_smul]

  have hFaceCombMem : ∀ {s : Finset (Fin K₁.n)} {x₀ x₁ x₂ : Fin K₁.n} {c₀ c₁ c₂ : ℝ},
      x₀ ∈ s → x₁ ∈ s → x₂ ∈ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      c₀ • eV x₀ + c₁ • eV x₁ + c₂ • eV x₂ ∈ simplexCarrier K₁.n s := by
    intro s x₀ x₁ x₂ c₀ c₁ c₂ hx₀ hx₁ hx₂ hc₀ hc₁ hc₂ hcsum
    have hm₀ : eV x₀ ∈ simplexCarrier K₁.n s :=
      hMonoSimp (Finset.singleton_subset_iff.mpr hx₀) (hBaryMem (Finset.singleton_nonempty x₀)).1
    have hm₁ : eV x₁ ∈ simplexCarrier K₁.n s :=
      hMonoSimp (Finset.singleton_subset_iff.mpr hx₁) (hBaryMem (Finset.singleton_nonempty x₁)).1
    have hm₂ : eV x₂ ∈ simplexCarrier K₁.n s :=
      hMonoSimp (Finset.singleton_subset_iff.mpr hx₂) (hBaryMem (Finset.singleton_nonempty x₂)).1
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hc₀ (hm₀.1 i)) (mul_nonneg hc₁ (hm₁.1 i)))
        (mul_nonneg hc₂ (hm₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hm₀.2.1, hm₁.2.1, hm₂.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm₀.2.2 i hi, hm₁.2.2 i hi,
        hm₂.2.2 i hi, mul_zero, add_zero]

  have hz₀_fpos : z₀ ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hz₁_fpos : z₁ ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hbp_fpos : b_pos ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hz₀_fneg : z₀ ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp
  have hz₁_fneg : z₁ ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp
  have hbn_fneg : b_neg ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp

  have hSegNeg : ∀ (hisInt : isInt = true) (a₀ a₁ a₂ c₀ c₁ c₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
      0 ≤ c₀ → 0 ≤ c₁ → 0 < c₂ → c₀ + c₁ + c₂ = 1 →
      ((a₀ ≤ 1 / 4 ∧ c₀ ≤ 1 / 4) ∨ (a₁ ≤ 1 / 4 ∧ c₁ ≤ 1 / 4) ∨ (a₂ ≤ 1 / 4 ∧ c₂ ≤ 1 / 4)) →
      let w_a := a₀ • eV z₀ + a₁ • eV z₁ + a₂ • eV b_neg
      let w_c := c₀ • eV z₀ + c₁ • eV z₁ + c₂ • eV b_neg
      wRay Q (Ψ w_a) = wRay Q (Ψ w_c) := by
    intro hisInt a₀ a₁ a₂ c₀ c₁ c₂ ha₀ ha₁ ha₂ ha_sum hc₀ hc₁ hc₂ hc_sum hCol w_a w_c
    apply hConstSeg w_a w_c
    rintro w ⟨t₁, t₂, ht₁, ht₂, ht_sum, hw_eq⟩
    subst hw_eq
    let β₀ : ℝ := t₁ * a₀ + t₂ * c₀
    let β₁ : ℝ := t₁ * a₁ + t₂ * c₁
    let β₂ : ℝ := t₁ * a₂ + t₂ * c₂
    have hcomb : t₁ • w_a + t₂ • w_c = β₀ • eV z₀ + β₁ • eV z₁ + β₂ • eV b_neg := by
      ext i
      simp only [w_a, w_c, β₀, β₁, β₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hβ₀ : 0 ≤ β₀ := add_nonneg (mul_nonneg ht₁ ha₀) (mul_nonneg ht₂ hc₀)
    have hβ₁ : 0 ≤ β₁ := add_nonneg (mul_nonneg ht₁ ha₁) (mul_nonneg ht₂ hc₁)
    have hβ₂ : 0 < β₂ := by
      dsimp only [β₂]
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos <;> nlinarith
    have hβ_sum : β₀ + β₁ + β₂ = 1 := by
      dsimp only [β₀, β₁, β₂]
      nlinarith
    have hβ_col : β₀ ≤ 1 / 4 ∨ β₁ ≤ 1 / 4 ∨ β₂ ≤ 1 / 4 := by
      rcases hCol with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by dsimp only [β₀]; nlinarith)
      · exact Or.inr (Or.inl (by dsimp only [β₁]; nlinarith))
      · exact Or.inr (Or.inr (by dsimp only [β₂]; nlinarith))
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomb]
      exact ⟨t_neg, ht_neg, hu_tneg,
        hFaceCombMem hz₀_fneg hz₁_fneg hbn_fneg hβ₀ hβ₁ (le_of_lt hβ₂) hβ_sum⟩
    · rw [hcomb]
      exact (hIntProps hisInt).2 β₀ β₁ β₂ hβ₀ hβ₁ (le_of_lt hβ₂) hβ_sum hβ_col
    · apply hNotLoopPosBneg hisInt
      rw [hcomb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
        hz₀_ne_bn.symm, hz₁_ne_bn.symm, ↓reduceIte, mul_zero, mul_one, zero_add]
      exact hβ₂

  have hEndPos : wRay Q (Ψ (rep t_pos)) = wRay Q (Ψ w_pos) := by
    have hrep_eq : rep t_pos = simpBarycenter K₁.n (tetFinset t_pos \ {u}) := by
      simp [rep, ht_pos_ne_neg]
    rw [hrep_eq]
    set f_pos := tetFinset t_pos \ {u}
    have hf_ne : f_pos.Nonempty := ⟨z₀, hz₀_fpos⟩
    have hbary := hBaryMem hf_ne
    have hw_pos_mem : w_pos ∈ simplexCarrier K₁.n f_pos :=
      hFaceCombMem hz₀_fpos hz₁_fpos hbp_fpos
        (le_of_lt hα₀_pos) (le_of_lt hα₁_pos) (le_of_lt hα₂_pos) hα_sum
    have hw_pos_coord : ∀ x ∈ f_pos, 0 < w_pos x := by
      intro x hx
      have hx' : x ∈ ({z₀, z₁, b_pos} : Finset (Fin K₁.n)) := hsdiff_pos ▸ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · simp only [w_pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
          ↓reduceIte, hz₀₁_ne, hz₀_ne_bp, mul_one, mul_zero, add_zero]
        exact hα₀_pos
      · simp only [w_pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
          hz₀₁_ne.symm, ↓reduceIte, hz₁_ne_bp, mul_one, mul_zero, zero_add, add_zero]
        exact hα₁_pos
      · simp only [w_pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
          hz₀_ne_bp.symm, hz₁_ne_bp.symm, ↓reduceIte, mul_one, mul_zero, zero_add]
        exact hα₂_pos
    apply hConstSeg
    intro w hw
    have hw_f : w ∈ simplexCarrier K₁.n f_pos :=
      (hConvSimp f_pos).segment_subset hbary.1 hw_pos_mem hw
    refine ⟨⟨t_pos, ht_pos, hu_tpos, hw_f⟩,
      hOtherTetsInSdom t_pos ht_pos hu_tpos (Or.inr ht_pos_ne_neg) w hw_f, ?_⟩
    rcases hw with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hw_eq⟩
    subst hw_eq
    apply hNotLoopCard3 f_pos _ (hFaceCard3 t_pos ht_pos hu_tpos)
    intro x hx
    have h1 := hbary.2 x hx
    have h2 := hw_pos_coord x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos <;> nlinarith

  have hEndNeg : wRay Q (Ψ (rep t_neg)) = wRay Q (Ψ w_neg) := by
    cases hisInt : isInt
    · have hrep_eq : rep t_neg = simpBarycenter K₁.n (tetFinset t_neg \ {u}) := by
        simp [rep, hisInt]
      rw [hrep_eq]
      set f_neg := tetFinset t_neg \ {u}
      have hf_ne : f_neg.Nonempty := ⟨z₀, hz₀_fneg⟩
      have hbary := hBaryMem hf_ne
      have hw_neg_mem : w_neg ∈ simplexCarrier K₁.n f_neg :=
        hFaceCombMem hz₀_fneg hz₁_fneg hbn_fneg
          (le_of_lt hα₀_pos) (le_of_lt hα₁_pos) (le_of_lt hα₂_pos) hα_sum
      have hw_neg_coord : ∀ x ∈ f_neg, 0 < w_neg x := by
        intro x hx
        have hx' : x ∈ ({z₀, z₁, b_neg} : Finset (Fin K₁.n)) := hsdiff_neg ▸ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · simp only [w_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
            ↓reduceIte, hz₀₁_ne, hz₀_ne_bn, mul_one, mul_zero, add_zero]
          exact hα₀_pos
        · simp only [w_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
            hz₀₁_ne.symm, ↓reduceIte, hz₁_ne_bn, mul_one, mul_zero, zero_add, add_zero]
          exact hα₁_pos
        · simp only [w_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heV_apply,
            hz₀_ne_bn.symm, hz₁_ne_bn.symm, ↓reduceIte, mul_one, mul_zero, zero_add]
          exact hα₂_pos
      apply hConstSeg
      intro w hw
      have hw_f : w ∈ simplexCarrier K₁.n f_neg :=
        (hConvSimp f_neg).segment_subset hbary.1 hw_neg_mem hw
      refine ⟨⟨t_neg, ht_neg, hu_tneg, hw_f⟩,
        hOtherTetsInSdom t_neg ht_neg hu_tneg (Or.inl hisInt) w hw_f, ?_⟩
      rcases hw with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hw_eq⟩
      subst hw_eq
      apply hNotLoopCard3 f_neg _ (hFaceCard3 t_neg ht_neg hu_tneg)
      intro x hx
      have h1 := hbary.2 x hx
      have h2 := hw_neg_coord x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos <;> nlinarith
    · have hrep_eq : rep t_neg = w_neg_rep := by
        simp [rep, hisInt]
      rw [hrep_eq]
      exact hSegNeg hisInt (7 / 16) (7 / 16) (1 / 8) α₀ α₁ α₂
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (le_of_lt hα₀_pos) (le_of_lt hα₁_pos) hα₂_pos hα_sum
        (Or.inr (Or.inr ⟨by norm_num, by dsimp only [α₂]; linarith⟩))

  have hTetToEdge : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (e : Finset (Fin K₁.n)),
      t ∈ K₁.tets → u ∈ tetFinset t →
      e ⊆ tetFinset t \ {u} →
      e.card = 2 →
      ¬ (e ⊆ DVerts) →
      simpBarycenter K₁.n e ∉ zhvlp_loopCarrier K₁.n L_loop →
      wRay Q (Ψ (rep t)) = wRay Q (Ψ (simpBarycenter K₁.n e)) := by
    intro t e ht hu_t he_sub he_card he_notD he_notLoop
    by_cases hcond : isInt = false ∨ t ≠ t_neg
    · have hrep_eq : rep t = simpBarycenter K₁.n (tetFinset t \ {u}) := by
        rcases hcond with hF | hne
        · simp [rep, hF]
        · simp [rep, hne]
      rw [hrep_eq]
      set f := tetFinset t \ {u}
      have hf_card3 : f.card = 3 := hFaceCard3 t ht hu_t
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      have hbary_f := hBaryMem hf_ne
      have hbary_e := hBaryMem he_ne
      have he_mem_f : simpBarycenter K₁.n e ∈ simplexCarrier K₁.n f :=
        hMonoSimp he_sub hbary_e.1
      apply hConstSeg
      intro w hw
      have hw_f : w ∈ simplexCarrier K₁.n f :=
        (hConvSimp f).segment_subset hbary_f.1 he_mem_f hw
      refine ⟨⟨t, ht, hu_t, hw_f⟩,
        hOtherTetsInSdom t ht hu_t hcond w hw_f, ?_⟩
      rcases hw with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hw_eq⟩
      subst hw_eq
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · have ht₂1 : t₂ = 1 := by linarith
        rw [ht₂1, zero_smul, one_smul, zero_add]
        exact he_notLoop
      · apply hNotLoopCard3 f _ hf_card3
        intro x hx
        have hpos_f := hbary_f.2 x hx
        have hnonneg_e := hbary_e.1.1 x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
    · push_neg at hcond
      rcases hcond with ⟨hisInt_ne_false, ht_eq⟩
      rw [ht_eq] at he_sub ⊢
      have hisInt : isInt = true := Bool.eq_true_of_not_eq_false hisInt_ne_false
      have hrep_eq : rep t_neg = w_neg_rep := by simp [rep, hisInt]
      rw [hrep_eq]
      have he_sub_neg : e ⊆ ({z₀, z₁, b_neg} : Finset (Fin K₁.n)) := hsdiff_neg ▸ he_sub
      have hb_e : b_neg ∈ e := by
        by_contra hbn_not
        apply he_notD
        intro x hx
        have hx3 := he_sub_neg hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
        rcases hx3 with rfl | rfl | rfl
        · exact hz₀_D
        · exact hz₁_D
        · exact False.elim (hbn_not hx)
      have hcard_er : (e.erase b_neg).card = 1 := by
        have h1 := Finset.card_erase_of_mem hb_e
        omega
      obtain ⟨v, hv_er⟩ := Finset.card_eq_one.mp hcard_er
      have hv_mem_er : v ∈ e.erase b_neg := by rw [hv_er]; simp
      have hv_ne_bn : v ≠ b_neg := (Finset.mem_erase.mp hv_mem_er).1
      have hv_in_e : v ∈ e := (Finset.mem_erase.mp hv_mem_er).2
      have he_pair : e = {v, b_neg} := by
        ext x
        rw [← Finset.insert_erase hb_e, hv_er]
        simp [or_comm]
      have hv_cases : v = z₀ ∨ v = z₁ := by
        have hv3 := he_sub_neg hv_in_e
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | hbn
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hv_ne_bn hbn)
      rcases hv_cases with rfl | rfl
      · rw [he_pair]
        have he_bary0 : simpBarycenter K₁.n {z₀, b_neg} =
            (1 / 2 : ℝ) • eV z₀ + (0 : ℝ) • eV z₁ + (1 / 2 : ℝ) • eV b_neg := by
          ext i
          simp only [simpBarycenter, Finset.card_pair hz₀_ne_bn, Nat.cast_ofNat,
            Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, heV_apply, zero_mul, add_zero]
          by_cases h0 : i = z₀
          · subst h0; simp [hz₀_ne_bn]
          · by_cases hb : i = b_neg
            · subst hb; simp [h0]
            · simp [h0, hb]
        rw [he_bary0]
        have hLeg1 := hSegNeg hisInt (7 / 16) (7 / 16) (1 / 8) (7 / 8) 0 (1 / 8)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
        have hLeg2 := hSegNeg hisInt (7 / 8) 0 (1 / 8) (1 / 2) 0 (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
        exact hLeg1.trans hLeg2
      · rw [he_pair]
        have he_bary1 : simpBarycenter K₁.n {z₁, b_neg} =
            (0 : ℝ) • eV z₀ + (1 / 2 : ℝ) • eV z₁ + (1 / 2 : ℝ) • eV b_neg := by
          ext i
          simp only [simpBarycenter, Finset.card_pair hz₁_ne_bn, Nat.cast_ofNat,
            Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, heV_apply, zero_mul, zero_add]
          by_cases h1 : i = z₁
          · subst h1; simp [hz₁_ne_bn]
          · by_cases hb : i = b_neg
            · subst hb; simp [h1]
            · simp [h1, hb]
        rw [he_bary1]
        have hLeg1 := hSegNeg hisInt (7 / 16) (7 / 16) (1 / 8) 0 (7 / 8) (1 / 8)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
        have hLeg2 := hSegNeg hisInt 0 (7 / 8) (1 / 8) 0 (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inl ⟨by norm_num, by norm_num⟩)
        exact hLeg1.trans hLeg2

  have hStepInv : ∀ {t₁ t₂}, ZHNonDiskDualStep K₁ DVerts u t₁ t₂ →
      wRay Q (Ψ (rep t₁)) = wRay Q (Ψ (rep t₂)) := by
    intro t₁ t₂ hStep
    set e₁₂ := (tetFinset t₁ ∩ tetFinset t₂) \ {u}
    have he_sub1 : e₁₂ ⊆ tetFinset t₁ \ {u} :=
      Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl
    have he_sub2 : e₁₂ ⊆ tetFinset t₂ \ {u} :=
      Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl
    obtain ⟨he_card, he_notD, he_notLoop⟩ := hNotLoopDualBary hStep
    exact (hTetToEdge t₁ e₁₂ hStep.1 hStep.2.2.1 he_sub1 he_card he_notD he_notLoop).trans
      (hTetToEdge t₂ e₁₂ hStep.2.1 hStep.2.2.2.1 he_sub2 he_card he_notD he_notLoop).symm

  have hPathGen : ∀ {t_a t_b}, Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_a t_b →
      wRay Q (Ψ (rep t_a)) = wRay Q (Ψ (rep t_b)) := by
    intro t_a t_b hp
    induction hp with
    | refl => rfl
    | tail _ hStep ih => exact ih.trans (hStepInv hStep)
  have hPathInv : wRay Q (Ψ (rep t_pos)) = wRay Q (Ψ (rep t_neg)) := hPathGen hPath

  calc wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_pos - P_u))))
      = wRay Q (Ψ w_pos) := by dsimp only [Ψ]; rw [hThetaPos]
    _ = wRay Q (Ψ (rep t_pos)) := hEndPos.symm
    _ = wRay Q (Ψ (rep t_neg)) := hPathInv
    _ = wRay Q (Ψ w_neg) := hEndNeg
    _ = wRay Q (Φ_chart (cubeSphereProj ρ ((1 - ε) • V_mid + ε • (K₁.starPos u b_neg - P_u)))) := by
          dsimp only [Ψ]; rw [hThetaNeg]

