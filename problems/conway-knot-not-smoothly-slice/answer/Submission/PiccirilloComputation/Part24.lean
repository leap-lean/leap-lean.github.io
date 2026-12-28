import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part10

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_elim_trie_and_setup_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec → KhElimTrieAndSetupSpec :=
by
  intro hTF hData hPrim
  rcases hTF with
    ⟨hCanEmpty, hCanSet, hCan2Empty, hCan2Set, hGetSet, hGetSet2, _, _, _, hEmpIff,
     hToListSpec, _, _, hIntEq, _, _, _, _, hWfZero, hWfOne, _, _, _, hFracZeroIff,
     hRatZero, hRatOne, _, _, _, hFracMul, hFracNeg, hFracInv, hEvalToList, hAddLc, hAddNat⟩
  rcases hData with
    ⟨_, hRNat, hRInt, _, hRTrie, _, _, hRMatch, _, _, _, hRComb, hRPair, _,
     _, _, _, hV256Set, hV4096Const, hV4096Set, hGetFast, _, _, hStrictSet,
     _, hTrieExt, hTrieSubFilter, hRedNorm, _, hBitSetClear, _, _, _, _, _, _, _, hPackLc, hUnpackLc, _⟩
  rcases hPrim with ⟨_, _, _, hMatchEq, _⟩
  have hRNat1 : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNat n).1
  have hPingNat1 : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNat n).2
  have hRInt1 : ∀ z : ℤ, khReifyInt z = some z := fun z => (hRInt z).1

  have h_testBit_beq : ∀ m s : ℕ, Nat.beq (Nat.land (Nat.shiftRight m s) 1) 1 = m.testBit s := by
    intro m s
    change Nat.beq ((m >>> s) &&& 1) 1 = m.testBit s
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    rw [Nat.beq_eq, decide_eq_true_iff]

  have h_bitSet_lt : ∀ {B mask i : ℕ}, mask < 2 ^ B → i < B → khBitSet mask i < 2 ^ B := by
    intro B mask i hm hi
    unfold khBitSet
    change (mask ||| (1 <<< i)) < 2 ^ B
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) hi)

  have h_bitClear_lt : ∀ {B mask i : ℕ}, mask < 2 ^ B → khBitClear mask i < 2 ^ B := by
    intro B mask i hm
    unfold khBitClear
    cases Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1
    · exact hm
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm

  have h_range_set_opt : ∀ {α : Type} (f : ℕ → Option α) (n : ℕ),
      let tr := (List.range n).foldl (fun t i => khTrieSet t i (f i)) .empty
      IsCanonicalTrie tr ∧ ∀ k : ℕ, khTrieGet tr k = if k < n then f k else none := by
    intro α f n
    induction n with
    | zero =>
        refine ⟨hCanEmpty, ?_⟩
        intro k
        simp [khTrieGet]
    | succ n ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨hCanSet _ n (f n) ih.1, ?_⟩
        intro k
        rw [hGetSet, ih.2 k]
        by_cases hkn : k = n
        · subst hkn
          simp
        · by_cases hk : k < n
          · have hk1 : k < n + 1 := by omega
            simp [hkn, hk, hk1]
          · have hk1 : ¬ (k < n + 1) := by omega
            simp [hkn, hk, hk1]

  have h_isNil_false_of_get : ∀ {α : Type} (u : KhNatTrie α) (k : ℕ) (v : α),
      khTrieGet u k = some v → khTrieIsNil u = false := by
    intro α u k v hget
    cases u with
    | empty => cases hget
    | node _ _ _ => rfl

  have h_pair_list_eq : ∀ {γ : Type} (L₁ L₂ : List (ℕ × γ)),
      L₁.map Prod.fst = L₂.map Prod.fst →
      (L₂.map Prod.fst).Nodup →
      (∀ p ∈ L₁, p ∈ L₂) →
      L₁ = L₂ := by
    intro γ L₁
    induction L₁ with
    | nil =>
        intro L₂ hmap _ _
        cases L₂ with
        | nil => rfl
        | cons _ _ => cases hmap
    | cons p₁ xs₁ ih =>
        intro L₂ hmap hnd hsub
        cases L₂ with
        | nil => cases hmap
        | cons p₂ xs₂ =>
            rcases p₁ with ⟨k₁, v₁⟩
            rcases p₂ with ⟨k₂, v₂⟩
            simp only [List.map_cons, List.cons.injEq] at hmap
            rcases hmap with ⟨rfl, hmap_tl⟩
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases hnd with ⟨hk_not_mem, hnd_tl⟩
            have hp₁_in : (k₁, v₁) ∈ (k₁, v₂) :: xs₂ := hsub (k₁, v₁) List.mem_cons_self
            have hv_eq : v₁ = v₂ := by
              rcases List.mem_cons.mp hp₁_in with heq | hmem_tl
              · exact (Prod.mk.inj heq).2
              · exfalso
                exact hk_not_mem (List.mem_map.mpr ⟨(k₁, v₁), hmem_tl, rfl⟩)
            subst hv_eq
            have hsub_tl : ∀ p ∈ xs₁, p ∈ xs₂ := by
              intro p hp
              have hp_in : p ∈ (k₁, v₁) :: xs₂ := hsub p (List.mem_cons_of_mem _ hp)
              rcases List.mem_cons.mp hp_in with rfl | hmem_tl
              · exfalso
                have hk_in : k₁ ∈ xs₁.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
                rw [hmap_tl] at hk_in
                exact hk_not_mem hk_in
              · exact hmem_tl
            rw [ih xs₂ hmap_tl hnd_tl hsub_tl]

  have hConj1 : ∀ {α β : Type} (t₁ : KhNatTrie α) (t₂ : KhNatTrie β),
      IsCanonicalTrie t₁ → IsCanonicalTrie t₂ →
      (∀ k : ℕ, (khTrieGet t₁ k).isSome = (khTrieGet t₂ k).isSome) →
      (khTrieToList t₁).map Prod.fst = (khTrieToList t₂).map Prod.fst ∧
      (khTrieToList t₁).length = (khTrieToList t₂).length ∧
      ∀ f : α → β, (∀ k v, khTrieGet t₁ k = some v → khTrieGet t₂ k = some (f v)) →
        (khTrieToList t₁).map (fun p => (p.1, f p.2)) = khTrieToList t₂ := by
    intro α β t₁ t₂ ht₁ ht₂ hDom
    have hKeys : (khTrieToList t₁).map Prod.fst = (khTrieToList t₂).map Prod.fst := by
      have hSub := hTrieSubFilter t₁ t₂ ht₁ ht₂ (fun k hk => by rw [← hDom k]; exact hk)
      rw [hSub, List.filter_eq_self]
      intro k hk
      obtain ⟨⟨k', w⟩, hmem, rfl⟩ := List.mem_map.mp hk
      have hGet₂ : khTrieGet t₂ k' = some w := ((hToListSpec t₂ ht₂).2 k' w).mp hmem
      rw [hDom k', hGet₂]
      rfl
    have hLen : (khTrieToList t₁).length = (khTrieToList t₂).length := by
      have h := congrArg List.length hKeys
      simpa only [List.length_map] using h
    refine ⟨hKeys, hLen, ?_⟩
    intro f hf
    apply h_pair_list_eq
    · rw [List.map_map]
      exact hKeys
    · exact (hToListSpec t₂ ht₂).1
    · intro p hp
      obtain ⟨⟨k, v⟩, hmem₁, rfl⟩ := List.mem_map.mp hp
      have hGet₁ : khTrieGet t₁ k = some v := ((hToListSpec t₁ ht₁).2 k v).mp hmem₁
      exact ((hToListSpec t₂ ht₂).2 k (f v)).mpr (hf k v hGet₁)

  have h_mem_fst : ∀ {α : Type} (u : KhNatTrie α), IsCanonicalTrie u →
      ∀ x : ℕ, x ∈ (khTrieToList u).map Prod.fst ↔ (khTrieGet u x).isSome = true := by
    intro α u hu x
    rw [List.mem_map, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨x', y⟩, hmem, rfl⟩
      exact ⟨y, ((hToListSpec u hu).2 x' y).mp hmem⟩
    · rintro ⟨y, hget⟩
      exact ⟨(x, y), ((hToListSpec u hu).2 x y).mpr hget, rfl⟩

  have hConj2_ins : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), IsCanonicalTrie t →
      khTrieGet t k = none → ∀ v : α,
      (khTrieToList (khTrieSet t k (some v))).length = (khTrieToList t).length + 1 := by
    intro α t k ht hk_none v
    let t' := khTrieSet t k (some v)
    have ht' : IsCanonicalTrie t' := hCanSet t k (some v) ht
    have hk_not_mem : k ∉ (khTrieToList t).map Prod.fst := by
      intro hmem
      have hs := (h_mem_fst t ht k).mp hmem
      rw [hk_none] at hs
      cases hs
    have hnd_cons : (k :: (khTrieToList t).map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hk_not_mem, (hToListSpec t ht).1⟩
    have hperm : ((khTrieToList t').map Prod.fst).Perm (k :: (khTrieToList t).map Prod.fst) := by
      apply (List.perm_ext_iff_of_nodup (hToListSpec t' ht').1 hnd_cons).mpr
      intro x
      rw [h_mem_fst t' ht' x, List.mem_cons, h_mem_fst t ht x, hGetSet]
      by_cases hxk : x = k <;> simp [hxk]
    have hlen := hperm.length_eq
    simpa only [List.length_map, List.length_cons] using hlen

  have hConj2 : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ), IsCanonicalTrie t →
      ((khTrieGet t k = none → ∀ v : α,
        (khTrieToList (khTrieSet t k (some v))).length = (khTrieToList t).length + 1) ∧
       ((khTrieGet t k).isSome = true → ∀ v : α,
        (khTrieToList (khTrieSet t k (some v))).length = (khTrieToList t).length) ∧
       ((khTrieGet t k).isSome = true →
        (khTrieToList (khTrieSet t k none)).length + 1 = (khTrieToList t).length)) := by
    intro α t k ht
    refine ⟨hConj2_ins t k ht, ?_, ?_⟩
    · intro hk_some v
      let t' := khTrieSet t k (some v)
      have ht' : IsCanonicalTrie t' := hCanSet t k (some v) ht
      refine (hConj1 t' t ht' ht ?_).2.1
      intro x
      dsimp only [t']
      rw [hGetSet]
      by_cases hxk : x = k
      · subst hxk; simp [hk_some]
      · simp [hxk]
    · intro hk_some
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hk_some
      let t' := khTrieSet t k none
      have ht' : IsCanonicalTrie t' := hCanSet t k none ht
      have ht'_none : khTrieGet t' k = none := by
        dsimp only [t']
        rw [hGetSet, if_pos rfl]
      have hRestore : khTrieSet t' k (some v₀) = t := by
        apply hTrieExt _ _ (hCanSet t' k (some v₀) ht') ht
        intro x
        rw [hGetSet]
        by_cases hxk : x = k
        · subst hxk; simp [hv₀]
        · dsimp only [t']; rw [if_neg hxk, hGetSet, if_neg hxk]
      have hIns := hConj2_ins t' k ht' ht'_none v₀
      rw [hRestore] at hIns
      exact hIns.symm

  unfold KhElimTrieAndSetupSpec
  refine ⟨hConj1, hConj2, ?_, ?_, ?_, ?_, ?_⟩

  
  · intro mS mPiv mT phi dLc gLc oldOpt hPhi hdWf hgWf hOld
    dsimp only
    let IsZeroOrRed (q : KhFrac) : Prop := khFracIsZero q = true ∨ IsReducedPosFrac q
    let IsRedTrie (t : KhNatTrie KhFrac) : Prop :=
      IsCanonicalTrie t ∧ ∀ m v, khTrieGet t m = some v → IsReducedPosFrac v
    have h_red_wf : ∀ v : KhFrac, IsReducedPosFrac v → IsWfFrac v ∧ khFracIsZero v = false := by
      intro v hv
      refine ⟨hv.2.1, ?_⟩
      unfold khFracIsZero
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
      have := hv.1
      omega
    have h_redTrie_wf : ∀ t, IsRedTrie t → IsWfFracTrie t :=
      fun t ht => ⟨ht.1, fun m v hget => h_red_wf v (ht.2 m v hget)⟩
    have h_norm_zr : ∀ (pos : Bool) (n d : ℕ), IsZeroOrRed (khFracNormSigned pos n d) := by
      intro pos n d
      by_cases hn : n = 0
      · subst hn; left; unfold khFracNormSigned; rfl
      · by_cases hd : d = 0
        · subst hd; left; unfold khFracNormSigned; simp [khFracZero, khFracIsZero]
        · right; exact hRedNorm pos n d (by omega) (by omega)
    have h_mul_zr : ∀ a b : KhFrac, IsZeroOrRed (khFracMul a b) := by
      intro a b
      unfold khFracMul
      cases Nat.beq a.2.1 0 || Nat.beq b.2.1 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact h_norm_zr _ _ _
      · simp only [↓reduceIte]
        exact Or.inl rfl
    have h_add_zr : ∀ a b : KhFrac, IsZeroOrRed a → IsZeroOrRed b → IsZeroOrRed (khFracAdd a b) := by
      rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ha hb
      unfold khFracAdd
      dsimp only
      cases hna : Nat.beq na 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hnb : Nat.beq nb 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hdd : Nat.beq da db
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact h_norm_zr _ _ _
            · exact Or.inl rfl
            · exact h_norm_zr _ _ _
            · exact h_norm_zr _ _ _
          · simp only [↓reduceIte]
            split_ifs
            · exact h_norm_zr _ _ _
            · exact Or.inl rfl
            · exact h_norm_zr _ _ _
            · exact h_norm_zr _ _ _
        · simp only [↓reduceIte]
          exact ha
      · simp only [↓reduceIte]
        exact hb
    have h_addLc_red : ∀ (t : KhNatTrie KhFrac) (items : KhCobLinComb) (scale : KhFrac),
        IsRedTrie t → IsRedTrie (khAddLinCombTrie t items scale) := by
      intro t items scale ht
      unfold khAddLinCombTrie
      cases khFracIsZero scale
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hFold : ∀ (xs : KhCobLinComb) (acc : KhNatTrie KhFrac),
            IsRedTrie acc →
            IsRedTrie (xs.foldl (fun acc (m, v) =>
              let cur := (khTrieGet acc m).getD khFracZero
              let nv := khFracAdd cur (khFracMul scale v)
              if khFracIsZero nv then khTrieSet acc m none else khTrieSet acc m (some nv)) acc) := by
          intro xs
          induction xs with
          | nil => intro acc hacc; exact hacc
          | cons hd tl ih =>
              rcases hd with ⟨m, v⟩
              intro acc hacc
              simp only [List.foldl_cons]
              apply ih
              let cur := (khTrieGet acc m).getD khFracZero
              have hcur_zr : IsZeroOrRed cur := by
                dsimp only [cur]
                cases hget : khTrieGet acc m with
                | none => exact Or.inl rfl
                | some c => exact Or.inr (hacc.2 m c hget)
              let nv := khFracAdd cur (khFracMul scale v)
              have hnv_zr : IsZeroOrRed nv := h_add_zr cur (khFracMul scale v) hcur_zr (h_mul_zr scale v)
              change IsRedTrie (if khFracIsZero nv then khTrieSet acc m none else khTrieSet acc m (some nv))
              cases hnv0 : khFracIsZero nv
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnv_red : IsReducedPosFrac nv := by
                  rcases hnv_zr with h0 | hred
                  · rw [hnv0] at h0; cases h0
                  · exact hred
                refine ⟨hCanSet acc m (some nv) hacc.1, ?_⟩
                intro m' w hw
                rw [hGetSet] at hw
                by_cases hm' : m' = m
                · rw [if_pos hm'] at hw
                  rw [← Option.some.inj hw]
                  exact hnv_red
                · rw [if_neg hm'] at hw
                  exact hacc.2 m' w hw
              · simp only [↓reduceIte]
                refine ⟨hCanSet acc m none hacc.1, ?_⟩
                intro m' w hw
                rw [hGetSet] at hw
                by_cases hm' : m' = m
                · rw [if_pos hm'] at hw; cases hw
                · rw [if_neg hm'] at hw
                  exact hacc.2 m' w hw
        exact hFold items t ht
      · simp only [↓reduceIte]
        exact ht
    have h_nonzero_of_canon : ∀ lc : KhCobLinComb, IsCanonicalCobLc lc → ∃ m₀ : ℕ, evalCobLc lc m₀ ≠ 0 := by
      rintro lc ⟨hne, tr, htr_can, htr_red, rfl⟩
      cases hlist : khTrieToList tr with
      | nil => exact absurd hlist hne
      | cons p₀ rest =>
          rcases p₀ with ⟨m₀, v₀⟩
          have hmem : (m₀, v₀) ∈ khTrieToList tr := by rw [hlist]; exact List.mem_cons_self
          have hget : khTrieGet tr m₀ = some v₀ := ((hToListSpec tr htr_can).2 m₀ v₀).mp hmem
          have hv₀_wf := h_red_wf v₀ (htr_red m₀ v₀ hget)
          have htr_wf : IsWfFracTrie tr := h_redTrie_wf tr ⟨htr_can, htr_red⟩
          refine ⟨m₀, ?_⟩
          rw [← hlist, hEvalToList tr htr_wf m₀, hget]
          dsimp only [Option.getD]
          intro hrat0
          have hz := (hFracZeroIff v₀ hv₀_wf.1).mpr hrat0
          rw [hv₀_wf.2] at hz
          cases hz
    have hEmpRed : IsRedTrie .empty := ⟨hCanEmpty, fun _ _ h => by cases h⟩
    have hEmpWf : IsWfFracTrie .empty := h_redTrie_wf .empty hEmpRed
    have hCorrWf : IsWfFracTrie (khRefCorrTrie mS mPiv mT dLc gLc) := by
      unfold khRefCorrTrie
      have hInner : ∀ (gs : KhCobLinComb) (m01 : ℕ) (v1 : KhFrac) (tr : KhNatTrie KhFrac),
          IsWfFrac v1 → (∀ q ∈ gs, IsWfFrac q.2) → IsWfFracTrie tr →
          IsWfFracTrie (gs.foldl (fun tr2 (m12, v2) =>
            khAddNatItemsTrie tr2 (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2)) tr) := by
        intro gs m01 v1
        induction gs with
        | nil => intro tr _ _ htr; exact htr
        | cons g gs ih =>
            rcases g with ⟨m12, v2⟩
            intro tr hv1 hgs htr
            simp only [List.foldl_cons]
            have hv2 : IsWfFrac v2 := hgs (m12, v2) List.mem_cons_self
            have hmul : IsWfFrac (khFracMul v1 v2) := (hFracMul v1 v2 hv1 hv2).1
            exact ih _ hv1 (fun q hq => hgs q (List.mem_cons_of_mem _ hq))
              ((hAddNat tr (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2) htr hmul).1)
      have hOuter : ∀ (ds : KhCobLinComb) (tr : KhNatTrie KhFrac),
          (∀ p ∈ ds, IsWfFrac p.2) → IsWfFracTrie tr →
          IsWfFracTrie (ds.foldl (fun tr1 (m01, v1) =>
            gLc.foldl (fun tr2 (m12, v2) =>
              khAddNatItemsTrie tr2 (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2)) tr1) tr) := by
        intro ds
        induction ds with
        | nil => intro tr _ htr; exact htr
        | cons d ds ih =>
            rcases d with ⟨m01, v1⟩
            intro tr hds htr
            simp only [List.foldl_cons]
            have hv1 : IsWfFrac v1 := hds (m01, v1) List.mem_cons_self
            exact ih _ (fun p hp => hds p (List.mem_cons_of_mem _ hp))
              (hInner gLc m01 v1 tr hv1 hgWf htr)
      exact hOuter dLc .empty hdWf hEmpWf
    refine ⟨hCorrWf, ?_⟩
    have hEvalNil : ∀ m : ℕ, evalCobLc [] m = 0 := fun _ => rfl
    unfold khRefUpdatedEntry
    dsimp only
    cases hCorrEmp : (khTrieToList (khRefCorrTrie mS mPiv mT dLc gLc)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let corr := khTrieToList (khRefCorrTrie mS mPiv mT dLc gLc)
      obtain ⟨hPhiWf, hPhiNz⟩ := h_red_wf phi hPhi
      obtain ⟨hInvWf, hInvRat⟩ := hFracInv phi hPhiWf hPhiNz
      obtain ⟨hNegInvWf, hNegInvRat⟩ := hFracNeg (khFracInv phi) hInvWf
      let curLc := oldOpt.getD []
      let curTrie := khAddLinCombTrie .empty curLc khFracOne
      let newTrie := khAddLinCombTrie curTrie corr (khFracNeg (khFracInv phi))
      let newLc := khTrieToList newTrie
      have hCurItemsWf : ∀ p ∈ curLc, IsWfFrac p.2 := by
        dsimp only [curLc]
        cases oldOpt with
        | none => intro _ h; cases h
        | some oldLc =>
            obtain ⟨_, tr, htr_can, htr_red, rfl⟩ := hOld oldLc rfl
            rintro ⟨m, v⟩ hp
            have hget := ((hToListSpec tr htr_can).2 m v).mp hp
            exact (h_red_wf v (htr_red m v hget)).1
      have hCorrItemsWf : ∀ p ∈ corr, IsWfFrac p.2 := by
        rintro ⟨m, v⟩ hp
        have hget := ((hToListSpec _ hCorrWf.1).2 m v).mp hp
        exact (hCorrWf.2 m v hget).1
      have hCurRed : IsRedTrie curTrie := h_addLc_red .empty curLc khFracOne hEmpRed
      have hNewRed : IsRedTrie newTrie := h_addLc_red curTrie corr (khFracNeg (khFracInv phi)) hCurRed
      have hCurWf : IsWfFracTrie curTrie := h_redTrie_wf curTrie hCurRed
      have hNewWf : IsWfFracTrie newTrie := h_redTrie_wf newTrie hNewRed
      have hEvalNew : ∀ m : ℕ,
          evalCobLc newLc m = evalCobLc curLc m - (khFracToRat phi)⁻¹ * evalCobLc corr m := by
        intro m
        dsimp only [newLc]
        rw [hEvalToList newTrie hNewWf m]
        dsimp only [newTrie]
        rw [(hAddLc curTrie corr (khFracNeg (khFracInv phi)) hCurWf hCorrItemsWf hNegInvWf).2 m]
        dsimp only [curTrie]
        rw [(hAddLc .empty curLc khFracOne hEmpWf hCurItemsWf hWfOne).2 m]
        change (khFracToRat khFracZero + khFracToRat khFracOne * evalCobLc curLc m) +
          khFracToRat (khFracNeg (khFracInv phi)) * evalCobLc corr m = _
        rw [hRatZero, hRatOne, hNegInvRat, hInvRat]
        ring
      change
        (∀ resLc, (if newLc.isEmpty then none else some newLc) = some resLc → IsCanonicalCobLc resLc) ∧
        ((if newLc.isEmpty then none else some newLc) = none ↔ ∀ m : ℕ,
          evalCobLc curLc m - (khFracToRat phi)⁻¹ * evalCobLc corr m = 0) ∧
        (∀ resLc, (if newLc.isEmpty then none else some newLc) = some resLc → ∀ m : ℕ,
          evalCobLc resLc m = evalCobLc curLc m - (khFracToRat phi)⁻¹ * evalCobLc corr m)
      cases hNewEmp : newLc.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hNewNe : newLc ≠ [] := by
          intro hnil
          rw [hnil] at hNewEmp
          cases hNewEmp
        have hNewCan : IsCanonicalCobLc newLc := ⟨hNewNe, newTrie, hNewRed.1, hNewRed.2, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro resLc hEq
          injection hEq with hEq'
          rw [← hEq']
          exact hNewCan
        · constructor
          · intro h; cases h
          · intro hAll0
            obtain ⟨m₀, hm₀⟩ := h_nonzero_of_canon newLc hNewCan
            exact absurd ((hEvalNew m₀).trans (hAll0 m₀)) hm₀
        · intro resLc hEq m
          injection hEq with hEq'
          rw [← hEq']
          exact hEvalNew m
      · simp only [↓reduceIte]
        have hNewNil : newLc = [] := List.isEmpty_iff.mp hNewEmp
        refine ⟨(fun _ h => by cases h), ⟨?_, fun _ => trivial⟩, (fun _ h => by cases h)⟩
        intro _ m
        rw [← hEvalNew m, hNewNil]
        rfl
    · simp only [↓reduceIte]
      have hCorrNil : khTrieToList (khRefCorrTrie mS mPiv mT dLc gLc) = [] :=
        List.isEmpty_iff.mp hCorrEmp
      refine ⟨hOld, ?_, ?_⟩
      · cases oldOpt with
        | none =>
            simp only [Option.getD, true_iff]
            intro m
            rw [hCorrNil, hEvalNil]
            ring
        | some oldLc =>
            constructor
            · intro h; cases h
            · intro hAll0
              exfalso
              obtain ⟨m₀, hm₀⟩ := h_nonzero_of_canon oldLc (hOld oldLc rfl)
              apply hm₀
              have h0 := hAll0 m₀
              dsimp only [Option.getD] at h0
              rw [hCorrNil, hEvalNil] at h0
              linarith
      · intro newLc hEq m
        subst hEq
        dsimp only [Option.getD]
        rw [hCorrNil, hEvalNil]
        ring

  
  · intro oH oH1 nMs mVec idHVec idH1Vec hnS_le hnT_le hIntern
    dsimp only
    have h_getD_idx : ∀ {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length),
        xs[i]? = some (xs.getD i d) ∧ xs[i]'hi = xs.getD i d := by
      intro α xs d
      induction xs with
      | nil =>
          intro i hi
          cases hi
      | cons x tl ih =>
          intro i hi
          cases i with
          | zero => simp [List.getD]
          | succ i =>
              have hi' : i < tl.length := by simpa using hi
              simpa [List.getD] using ih i hi'
    have h_getD_snoc : ∀ {α : Type} (xs : List α) (y d : α) (i : ℕ),
        (i < xs.length → (xs ++ [y]).getD i d = xs.getD i d) ∧
        (xs ++ [y]).getD xs.length d = y := by
      intro α xs y d
      induction xs with
      | nil =>
          intro i
          refine ⟨(fun h => by cases h), ?_⟩
          simp [List.getD]
      | cons x tl ih =>
          intro i
          refine ⟨?_, ?_⟩
          · intro hi
            cases i with
            | zero => simp [List.getD]
            | succ i =>
                have hi' : i < tl.length := by simpa using hi
                simpa [List.getD] using (ih i).1 hi'
          · simpa [List.getD] using (ih 0).2
    let addM (ms : List KhMatching) (M : KhMatching) : (List KhMatching × ℕ) :=
      match (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
      | some i => (ms, i)
      | none => (ms ++ [M], ms.length)
    let internObjs : List (KhMatching × ℤ) → List KhMatching → List KhMatching × List (ℕ × ℤ) :=
      fun xs => List.rec
        (fun ms => (ms, []))
        (fun hd _ rec_tl ms =>
          let r1 := addM ms hd.1
          let r2 := rec_tl r1.1
          (r2.1, (r1.2, hd.2) :: r2.2))
        xs
    have hInternCons : ∀ (M : KhMatching) (q : ℤ) (tl : List (KhMatching × ℤ)) (ms : List KhMatching),
        internObjs ((M, q) :: tl) ms =
          ((internObjs tl (addM ms M).1).1, ((addM ms M).2, q) :: (internObjs tl (addM ms M).1).2) :=
      fun _ _ _ _ => rfl
    have hFoldIm : ∀ {f : (List KhMatching × List (ℕ × ℤ)) → (KhMatching × ℤ) → (List KhMatching × List (ℕ × ℤ))}
        (xs : List (KhMatching × ℤ)) (ms : List KhMatching) (acc : List (ℕ × ℤ)),
        (∀ ms0 acc0 M q, f (ms0, acc0) (M, q) = ((addM ms0 M).1, ((addM ms0 M).2, q) :: acc0)) →
        xs.foldl f (ms, acc) =
        ((internObjs xs ms).1, (internObjs xs ms).2.reverse ++ acc) := by
      intro f xs
      induction xs with
      | nil =>
          intro ms acc _
          rfl
      | cons hd tl ih =>
          rcases hd with ⟨M, q⟩
          intro ms acc hf
          rw [List.foldl_cons, hf ms acc M q, ih (addM ms M).1 (((addM ms M).2, q) :: acc) hf,
              List.reverse_cons, List.append_assoc, List.singleton_append]
    have hInternMatchEq : khInternMatchings oH oH1 =
        ((internObjs oH1 (internObjs oH []).1).1,
         (internObjs oH []).2,
         (internObjs oH1 (internObjs oH []).1).2) := by
      unfold khInternMatchings
      dsimp only
      rw [hFoldIm oH [] []]
      · rw [List.append_nil]
        try dsimp only
        rw [hFoldIm oH1 (internObjs oH []).1 []]
        · rw [List.append_nil]
          try dsimp only
          rw [List.reverse_reverse, List.reverse_reverse]
        · intro ms0 acc0 M q
          dsimp only [addM]
          cases (List.range ms0.length).find? (fun i => khMatchingEq (ms0.getD i []) M) <;> rfl
      · intro ms0 acc0 M q
        dsimp only [addM]
        cases (List.range ms0.length).find? (fun i => khMatchingEq (ms0.getD i []) M) <;> rfl
    let InternTableInv (ms : List KhMatching) (cnt : ℕ) (mV : KhVec256 KhMatching)
        (hT : KhNatTrie (List (KhMatching × ℕ))) : Prop :=
      ms.Nodup ∧ cnt = ms.length ∧ cnt ≤ 256 ∧
      (∀ i < cnt, khVec256Get mV i = ms.getD i []) ∧
      (∀ hk M' mid, (M', mid) ∈ (khTrieGet hT hk).getD [] →
        khHashMatchingAux M' 7 = hk ∧ mid < cnt ∧ ms.getD mid [] = M') ∧
      (∀ i < cnt, (ms.getD i [], i) ∈ (khTrieGet hT (khHashMatchingAux (ms.getD i []) 7)).getD [])
    let rfBkt := khReifyHead (khReifyPair khReifyMatching khReifyNat)
    let rfId := khReifyPair khReifyNat khReifyInt
    have hRfBkt : ∀ xs, rfBkt xs = some xs :=
      (hRComb _ (hRPair _ _ hRMatch hRNat1)).2.2.1
    have hRfId : ∀ p, rfId p = some p :=
      hRPair _ _ hRNat1 hRInt1
    have hLoop1 : ∀ (rest : List (KhMatching × ℤ)) (idx : ℕ) (ms : List KhMatching) (cnt : ℕ)
        (mV : KhVec256 KhMatching) (hT : KhNatTrie (List (KhMatching × ℕ))) (idV : KhVec4096 (ℕ × ℤ))
        (cnt' : ℕ) (mV' : KhVec256 KhMatching) (hT' : KhNatTrie (List (KhMatching × ℕ)))
        (idV' : KhVec4096 (ℕ × ℤ)),
        idx + rest.length ≤ 4096 →
        InternTableInv ms cnt mV hT →
        khInternElimPair.loop1 rfBkt idx rest cnt mV hT idV = some (cnt', mV', hT', idV') →
        cnt ≤ cnt' ∧
        InternTableInv (internObjs rest ms).1 cnt' mV' hT' ∧
        (internObjs rest ms).2.length = rest.length ∧
        (∀ k < idx, khVec4096Get idV' k = khVec4096Get idV k) ∧
        (∀ j < rest.length,
          khVec4096Get idV' (idx + j) = (internObjs rest ms).2.getD j (0, 0) ∧
          ((internObjs rest ms).2.getD j (0, 0)).1 < cnt') := by
      intro rest
      induction rest with
      | nil =>
          intro idx ms cnt mV hT idV cnt' mV' hT' idV' _ hInv hL
          unfold khInternElimPair.loop1 at hL
          injection hL with hEq
          injection hEq with hc hEq1
          injection hEq1 with hm hEq2
          injection hEq2 with hh hid
          subst hc; subst hm; subst hh; subst hid
          refine ⟨le_refl _, hInv, rfl, (fun _ _ => rfl), (fun _ hj => by cases hj)⟩
      | cons hd tl ih =>
          rcases hd with ⟨M, q⟩
          intro idx ms cnt mV hT idV cnt' mV' hT' idV' hIdxBound hInv hL
          rcases hInv with ⟨hms_nd, hcnt_len, hcnt_256, hmV_get, hbkt_sound, hbkt_comp⟩
          have hIdxLt : idx < 4096 := by simp at hIdxBound; omega
          have hNextBound : (idx + 1) + tl.length ≤ 4096 := by simp at hIdxBound; omega
          unfold khInternElimPair.loop1 at hL
          dsimp only at hL
          let hk := khHashMatchingAux M 7
          cases hFind : ((khTrieGetFast hT hk).getD []).find? (fun p => khMatchingEq M p.1) with
          | some pHit =>
              rcases pHit with ⟨M', mid⟩
              rw [hFind] at hL
              dsimp only at hL
              rw [(hV4096Set rfId hRfId idV idx (mid, q)).1, hRNat1 (Nat.add idx 1)] at hL
              dsimp only at hL
              have hMemBkt : (M', mid) ∈ (khTrieGet hT hk).getD [] := by
                have hm := List.mem_of_find?_eq_some hFind
                rwa [hGetFast] at hm
              have hMEq : M = M' :=
                (hMatchEq M M').mp (List.find?_some (p := fun p : KhMatching × ℕ => khMatchingEq M p.1) hFind)
              obtain ⟨_, hmid_cnt, hms_mid⟩ := hbkt_sound hk M' mid hMemBkt
              rw [← hMEq] at hms_mid
              have hmid_len : mid < ms.length := by omega
              have hAddHit : addM ms M = (ms, mid) := by
                dsimp only [addM]
                cases hRangeFind : (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
                | none =>
                    exfalso
                    have hNot := List.find?_eq_none.mp hRangeFind mid (List.mem_range.mpr hmid_len)
                    exact hNot ((hMatchEq (ms.getD mid []) M).mpr hms_mid)
                | some i₀ =>
                    have hi₀_len : i₀ < ms.length :=
                      List.mem_range.mp (List.mem_of_find?_eq_some hRangeFind)
                    have hms_i₀ : ms.getD i₀ [] = M :=
                      (hMatchEq (ms.getD i₀ []) M).mp
                        (List.find?_some (p := fun i => khMatchingEq (ms.getD i []) M) hRangeFind)
                    have hElemEq : ms[i₀]'hi₀_len = ms[mid]'hmid_len := by
                      rw [(h_getD_idx ms [] i₀ hi₀_len).2, hms_i₀, ← hms_mid,
                          ← (h_getD_idx ms [] mid hmid_len).2]
                    have hi_eq : i₀ = mid := (List.Nodup.getElem_inj_iff hms_nd).mp hElemEq
                    rw [hi_eq]
              have hInvSame : InternTableInv ms cnt mV hT :=
                ⟨hms_nd, hcnt_len, hcnt_256, hmV_get, hbkt_sound, hbkt_comp⟩
              obtain ⟨hCntLe, hInv', hLen', hKeep', hIds'⟩ :=
                ih (idx + 1) ms cnt mV hT (khVec4096Set rfId idV idx (mid, q))
                   cnt' mV' hT' idV' hNextBound hInvSame hL
              rw [hInternCons, hAddHit]
              try dsimp only
              have hLenCons : ((mid, q) :: (internObjs tl ms).2).length = ((M, q) :: tl).length := by
                simp [hLen']
              refine ⟨hCntLe, hInv', hLenCons, ?_, ?_⟩
              · intro k hk
                rw [hKeep' k (by omega), (hV4096Set rfId hRfId idV idx (mid, q)).2 hIdxLt k (by omega)]
                exact if_neg (by omega)
              · intro j hj
                cases j with
                | zero =>
                    have h0 : khVec4096Get idV' (idx + 0) = (mid, q) := by
                      rw [Nat.add_zero, hKeep' idx (by omega),
                          (hV4096Set rfId hRfId idV idx (mid, q)).2 hIdxLt idx hIdxLt, if_pos rfl]
                    have hgd : (((mid, q) :: (internObjs tl ms).2).getD 0 (0, 0)) = (mid, q) := by
                      simp [List.getD]
                    rw [h0, hgd]
                    exact ⟨rfl, (by omega)⟩
                | succ j =>
                    have hj' : j < tl.length := by simpa using hj
                    have hEqIdx : idx + (j + 1) = (idx + 1) + j := by omega
                    rw [hEqIdx]
                    simpa [List.getD] using hIds' j hj'
          | none =>
              rw [hFind] at hL
              try dsimp only at hL
              cases hBle256 : Nat.ble 256 cnt
              · try rw [hBle256] at hL
                try dsimp only at hL
                have hCntLt : cnt < 256 := by
                  have hne : ¬ (256 ≤ cnt) := by
                    rw [← Nat.ble_eq, hBle256]
                    decide
                  omega
                rw [(hV256Set khReifyMatching hRMatch mV cnt M).1,
                    (hStrictSet rfBkt hRfBkt hT hk (some ((M, cnt) :: (khTrieGetFast hT hk).getD []))).1,
                    (hV4096Set rfId hRfId idV idx (cnt, q)).1,
                    hRNat1 (Nat.add idx 1),
                    hRNat1 (Nat.add cnt 1)] at hL
                try dsimp only at hL
                have hNotInBkt : ∀ p ∈ (khTrieGet hT hk).getD [], M ≠ p.1 := by
                  intro p hp hEqM
                  have hpFast : p ∈ (khTrieGetFast hT hk).getD [] := by rwa [hGetFast]
                  exact List.find?_eq_none.mp hFind p hpFast ((hMatchEq M p.1).mpr hEqM)
                have hMNotMem : M ∉ ms := by
                  intro hMemMs
                  obtain ⟨i₀, hi₀, hElem⟩ := List.getElem_of_mem hMemMs
                  have hGetD_i₀ : ms.getD i₀ [] = M := by
                    rw [← (h_getD_idx ms [] i₀ hi₀).2, hElem]
                  have hi₀_cnt : i₀ < cnt := by omega
                  have hInBkt := hbkt_comp i₀ hi₀_cnt
                  rw [hGetD_i₀] at hInBkt
                  exact hNotInBkt (M, i₀) hInBkt rfl
                have hAddMiss : addM ms M = (ms ++ [M], cnt) := by
                  dsimp only [addM]
                  cases hRangeFind : (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
                  | none => rw [hcnt_len]
                  | some i₀ =>
                      exfalso
                      have hi₀_len : i₀ < ms.length :=
                        List.mem_range.mp (List.mem_of_find?_eq_some hRangeFind)
                      have hms_i₀ : ms.getD i₀ [] = M :=
                        (hMatchEq (ms.getD i₀ []) M).mp
                          (List.find?_some (p := fun i => khMatchingEq (ms.getD i []) M) hRangeFind)
                      rw [← (h_getD_idx ms [] i₀ hi₀_len).2] at hms_i₀
                      rw [← hms_i₀] at hMNotMem
                      exact hMNotMem (List.getElem_mem hi₀_len)
                let mV_step := khVec256Set khReifyMatching mV cnt M
                let bkt := (khTrieGetFast hT hk).getD []
                let hT_step := khTrieSet hT hk (some ((M, cnt) :: bkt))
                let idV_step := khVec4096Set rfId idV idx (cnt, q)
                have hInvStep : InternTableInv (ms ++ [M]) (cnt + 1) mV_step hT_step := by
                  refine ⟨?_, ?_, (by omega), ?_, ?_, ?_⟩
                  · rw [List.nodup_middle, List.append_nil, List.nodup_cons]
                    exact ⟨hMNotMem, hms_nd⟩
                  · rw [List.length_append, List.length_singleton, hcnt_len]
                  · intro i hi
                    dsimp only [mV_step]
                    rw [(hV256Set khReifyMatching hRMatch mV cnt M).2 hCntLt i (by omega)]
                    by_cases hic : i = cnt
                    · subst hic
                      rw [if_pos rfl, hcnt_len, (h_getD_snoc ms M [] ms.length).2]
                    · have hi_lt : i < cnt := by omega
                      rw [if_neg hic, hmV_get i hi_lt, ((h_getD_snoc ms M [] i).1 (by omega)).symm]
                  · intro hk' M' mid hMem'
                    dsimp only [hT_step] at hMem'
                    rw [hGetSet] at hMem'
                    by_cases hhk : hk' = hk
                    · rw [hhk] at hMem'
                      simp only [↓reduceIte, Option.getD_some] at hMem'
                      rcases List.mem_cons.mp hMem' with heq | hOldBkt
                      · injection heq with hM_eq hmid_eq
                        rw [hM_eq, hmid_eq]
                        refine ⟨hhk.symm, by omega, ?_⟩
                        rw [hcnt_len, (h_getD_snoc ms M [] ms.length).2]
                      · dsimp only [bkt] at hOldBkt
                        rw [hGetFast] at hOldBkt
                        obtain ⟨hh, hmid_lt, hms_eq⟩ := hbkt_sound hk M' mid hOldBkt
                        refine ⟨hh.trans hhk.symm, by omega, ?_⟩
                        rw [(h_getD_snoc ms M [] mid).1 (by omega), hms_eq]
                    · rw [if_neg hhk] at hMem'
                      obtain ⟨hh, hmid_lt, hms_eq⟩ := hbkt_sound hk' M' mid hMem'
                      refine ⟨hh, by omega, ?_⟩
                      rw [(h_getD_snoc ms M [] mid).1 (by omega), hms_eq]
                  · intro i hi
                    dsimp only [hT_step]
                    by_cases hic : i = cnt
                    · rw [hic, hcnt_len, (h_getD_snoc ms M [] ms.length).2]
                      change (M, ms.length) ∈ (khTrieGet (khTrieSet hT hk (some ((M, ms.length) :: bkt))) hk).getD []
                      rw [hGetSet, if_pos rfl]
                      exact List.mem_cons_self
                    · have hi_lt : i < cnt := by omega
                      rw [(h_getD_snoc ms M [] i).1 (by omega)]
                      let hki := khHashMatchingAux (ms.getD i []) 7
                      have hOldIn : (ms.getD i [], i) ∈ (khTrieGet hT hki).getD [] := hbkt_comp i hi_lt
                      change (ms.getD i [], i) ∈ (khTrieGet (khTrieSet hT hk (some ((M, cnt) :: bkt))) hki).getD []
                      rw [hGetSet]
                      by_cases hhki : hki = hk
                      · rw [if_pos hhki]
                        dsimp only [Option.getD, bkt]
                        rw [hGetFast, ← hhki]
                        exact List.mem_cons_of_mem _ hOldIn
                      · rw [if_neg hhki]
                        exact hOldIn
                obtain ⟨hCntLe, hInv', hLen', hKeep', hIds'⟩ :=
                  ih (idx + 1) (ms ++ [M]) (cnt + 1) mV_step hT_step idV_step
                     cnt' mV' hT' idV' hNextBound hInvStep hL
                rw [hInternCons, hAddMiss]
                try dsimp only
                have hCntLe0 : cnt ≤ cnt' := by omega
                have hLenCons : ((cnt, q) :: (internObjs tl (ms ++ [M])).2).length = ((M, q) :: tl).length := by
                  simp [hLen']
                refine ⟨hCntLe0, hInv', hLenCons, ?_, ?_⟩
                · intro k hk_lt
                  rw [hKeep' k (by omega), (hV4096Set rfId hRfId idV idx (cnt, q)).2 hIdxLt k (by omega)]
                  exact if_neg (by omega)
                · intro j hj
                  cases j with
                  | zero =>
                      have h0 : khVec4096Get idV' (idx + 0) = (cnt, q) := by
                        rw [Nat.add_zero, hKeep' idx (by omega),
                            (hV4096Set rfId hRfId idV idx (cnt, q)).2 hIdxLt idx hIdxLt, if_pos rfl]
                      have hgd : (((cnt, q) :: (internObjs tl (ms ++ [M])).2).getD 0 (0, 0)) = (cnt, q) := by
                        simp [List.getD]
                      rw [h0, hgd]
                      exact ⟨rfl, (by omega)⟩
                  | succ j =>
                      have hj' : j < tl.length := by simpa using hj
                      have hEqIdx : idx + (j + 1) = (idx + 1) + j := by omega
                      rw [hEqIdx]
                      simpa [List.getD] using hIds' j hj'
              · try rw [hBle256] at hL
                cases hL
    unfold khInternElimPair at hIntern
    try dsimp only at hIntern
    rcases hL1 : khInternElimPair.loop1 rfBkt 0 oH 0 (khVec256Const []) .empty (khVec4096Const (0, 0)) with
      _ | ⟨cnt1, mV1, hT1, idV1⟩
    · change (match khInternElimPair.loop1 rfBkt 0 oH 0 (khVec256Const []) .empty (khVec4096Const (0, 0)) with
        | none => none
        | some (cnt1, mV1, hT1, idHVec) =>
            match khInternElimPair.loop1 rfBkt 0 oH1 cnt1 mV1 hT1 (khVec4096Const (1, 0)) with
            | none => none
            | some (cnt2, mV2, _, idH1Vec) => some (cnt2, mV2, idHVec, idH1Vec)) = _ at hIntern
      try rw [hL1] at hIntern
      cases hIntern
    · change (match khInternElimPair.loop1 rfBkt 0 oH 0 (khVec256Const []) .empty (khVec4096Const (0, 0)) with
        | none => none
        | some (cnt1, mV1, hT1, idHVec) =>
            match khInternElimPair.loop1 rfBkt 0 oH1 cnt1 mV1 hT1 (khVec4096Const (1, 0)) with
            | none => none
            | some (cnt2, mV2, _, idH1Vec) => some (cnt2, mV2, idHVec, idH1Vec)) = _ at hIntern
      try rw [hL1] at hIntern
      try dsimp only at hIntern
      rcases hL2 : khInternElimPair.loop1 rfBkt 0 oH1 cnt1 mV1 hT1 (khVec4096Const (1, 0)) with
        _ | ⟨cnt2, mV2, hT2, idV2⟩
      · try rw [hL2] at hIntern
        cases hIntern
      · try rw [hL2] at hIntern
        try dsimp only at hIntern
        injection hIntern with hTuple
        injection hTuple with hc2 hTuple1
        injection hTuple1 with hm2 hTuple2
        injection hTuple2 with hid1 hid2
        subst hc2; subst hm2; subst hid1; subst hid2
        have hInv0 : InternTableInv [] 0 (khVec256Const []) .empty := by
          refine ⟨List.nodup_nil, rfl, (by omega), (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
          intro _ _ _ h; cases h
        obtain ⟨_, hInv1, hLen1, _, hIds1⟩ :=
          hLoop1 oH 0 [] 0 (khVec256Const []) .empty (khVec4096Const (0, 0))
            cnt1 mV1 hT1 idV1 (by omega) hInv0 hL1
        obtain ⟨hCnt1Le2, hInv2, hLen2, _, hIds2⟩ :=
          hLoop1 oH1 0 (internObjs oH []).1 cnt1 mV1 hT1 (khVec4096Const (1, 0))
            cnt2 mV2 hT2 idV2 (by omega) hInv1 hL2
        rcases hInv2 with ⟨_, hCnt2Len, hCnt2_256, hmV2_get, _, _⟩
        unfold KhElimHeaderInv
        rw [hInternMatchEq]
        try dsimp only
        let msFinal := (internObjs oH1 (internObjs oH []).1).1
        let idL1 := (internObjs oH []).2
        let idL2 := (internObjs oH1 (internObjs oH []).1).2
        have hMTable := (h_range_set_opt (fun i => msFinal[i]?) msFinal.length).2
        have hIdH := (h_range_set_opt (fun s => idL1[s]?) oH.length).2
        have hIdH1 := (h_range_set_opt (fun t => idL2[t]?) oH1.length).2
        refine ⟨hnS_le, hnT_le, hCnt2_256, hCnt2Len, rfl, ?_, ?_, ?_⟩
        · intro mid hmid
          have hmid_len : mid < msFinal.length := by dsimp only [msFinal]; omega
          rw [hmV2_get mid hmid, hMTable mid, if_pos hmid_len, (h_getD_idx msFinal [] mid hmid_len).1]
          rfl
        · intro s hs
          have hs_len : s < idL1.length := by dsimp only [idL1]; omega
          obtain ⟨hEqS, hLtS⟩ := hIds1 s hs
          simp only [Nat.zero_add] at hEqS
          rw [hIdH s, if_pos hs, (h_getD_idx idL1 (0, 0) s hs_len).1]
          dsimp only [Option.getD]
          exact ⟨hEqS, (by rw [hEqS]; omega)⟩
        · intro t ht
          have ht_len : t < idL2.length := by dsimp only [idL2]; omega
          obtain ⟨hEqT, hLtT⟩ := hIds2 t ht
          simp only [Nat.zero_add] at hEqT
          rw [hIdH1 t, if_pos ht, (h_getD_idx idL2 (0, 0) t ht_len).1]
          dsimp only [Option.getD]
          exact ⟨hEqT, hEqT, (by rw [hEqT]; exact hLtT)⟩

  
  · dsimp only
    intro nS nT idHVec idH1Vec hnS hnT
    try dsimp only
    obtain ⟨hCanAS0, hGetAS0⟩ := h_range_set_opt (fun _ => some true) nS
    obtain ⟨hCanAT0, hGetAT0⟩ := h_range_set_opt (fun _ => some true) nT
    have hPowS : 0 < 2 ^ nS := Nat.two_pow_pos nS
    have hPowT : 0 < 2 ^ nT := Nat.two_pow_pos nT
    unfold KhElimCoupled
    refine ⟨hnS, hnT, hCanAS0, hCanAT0, hCan2Empty, hCan2Empty,
            ?_, ?_, hPowS, hPowS, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
    · intro s
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, hGetAS0 s]
      by_cases hs : s < nS <;> simp [hs]
    · intro t
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, hGetAT0 t]
      by_cases ht : t < nT <;> simp [ht]
    · intro _ _; rfl
    · intro _ _ _ h; cases h
    · intro s _
      rw [hV4096Const (.empty : KhNatTrie ℕ) s, hV4096Const (.empty : KhNatTrie ℤ) s, hV4096Const (0 : ℕ) s]
      refine ⟨hCanEmpty, hCanEmpty, ?_, ?_, rfl, ?_, ?_⟩
      · intro t
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      · intro t pf4
        constructor
        · intro h; cases h
        · rintro ⟨_, h, _⟩; cases h
      · rw [Nat.zero_testBit]; rfl
      · rw [Nat.zero_testBit]; rfl
    · intro t _
      rw [hV4096Const (0 : ℕ) t]
      refine ⟨hPowS, ?_, rfl⟩
      intro s
      rw [Nat.zero_testBit, hV4096Const (.empty : KhNatTrie ℕ) s]
      simp [khTrieGet]

  
  · intro nS nT idHVec idH1Vec aliveSMask aliveTMask rneM hpM rdV cdV prV oV cmV
      aliveS aliveT oAcc iAcc s t lc pk hCoup hs ht hAliveS hAliveT hNoneST hLcCan hPk
    dsimp only
    rcases hCoup with
      ⟨hnS_le, hnT_le, hCanAliveS, hCanAliveT, hCan2O, hCan2I,
       hASLt, hATLt, hRNeLt, hHpLt, hBitS, hBitT, hTrans, hEdgeBounds, hRowCoup, hColCoup⟩
    let rTr := khVec4096Get oV s
    have hRTrNone : khTrieGet rTr t = none := by
      cases hgt : khTrieGet rTr t with
      | none => rfl
      | some pk0 =>
          exfalso
          have hSome := ((hRowCoup s hs).2.2.1 t).1 pk0 hgt
          rw [hNoneST] at hSome
          cases hSome.2.2.2
    have hHadFalse : (khTrieGetFast rTr t).isSome = false := by
      rw [hGetFast, hRTrNone]; rfl
    refine ⟨hHadFalse, ?_⟩
    obtain ⟨hPkValid, _, _, hPkUnpackImp⟩ := hPackLc lc pk hPk
    have hPkUnpack : khUnpackLcQ4 pk = lc := hPkUnpackImp hLcCan
    have hPkNz : pk ≠ khZeroLc64 := by
      intro hZero
      have hNil : khUnpackLcQ4 pk = [] := ((hUnpackLc pk hPkValid).1).mp hZero
      rw [hPkUnpack] at hNil
      exact hLcCan.1 hNil
    have hLane0 : khLaneS16 pk 0 = Int.sub (Int.ofNat (Nat.land pk 65535)) 32768 := by
      unfold khLaneS16 khLaneU16
      rw [if_pos (by decide)]
      rfl
    have hPrNone : khTrieGet (khVec4096Get prV s) t = none := by
      cases hgp : khTrieGet (khVec4096Get prV s) t with
      | none => rfl
      | some pf0 =>
          exfalso
          obtain ⟨pk0, hgt0, _⟩ := ((hRowCoup s hs).2.2.2.1 t pf0).mp hgp
          change khTrieGet rTr t = some pk0 at hgt0
          rw [hRTrNone] at hgt0
          cases hgt0
    let idS := khVec4096Get idHVec s
    let idT := khVec4096Get idH1Vec t
    have hs4096 : s < 4096 := by omega
    have ht4096 : t < 4096 := by omega
    have hPivEx : ∃ (prV' : KhVec4096 (KhNatTrie ℤ)) (hpM' : ℕ),
        (if Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2 then
          let l0 := Nat.land pk 65535
          let prTr' :=
            if Nat.beq l0 32768 then khTrieSet (khVec4096Get prV s) t none
            else khTrieSet (khVec4096Get prV s) t (some (Int.sub (Int.ofNat l0) 32768))
          let hpNext := if khTrieIsNil prTr' then khBitClear hpM s else khBitSet hpM s
          (khVec4096Set khReifyTrie prV s prTr', hpNext)
         else (prV, hpM)) = (prV', hpM') ∧
        hpM' < 2 ^ nS ∧
        (∀ s' < nS, s' ≠ s →
          khVec4096Get prV' s' = khVec4096Get prV s' ∧ hpM'.testBit s' = hpM.testBit s') ∧
        IsCanonicalTrie (khVec4096Get prV' s) ∧
        (∀ t' : ℕ, ∀ pf4 : ℤ,
          khTrieGet (khVec4096Get prV' s) t' = some pf4 ↔
            ∃ pk' : ℕ, khTrieGet (khTrieSet rTr t (some pk)) t' = some pk' ∧
              khVec4096Get idHVec s = khVec4096Get idH1Vec t' ∧
              pf4 = khLaneS16 pk' 0 ∧ pf4 ≠ 0) ∧
        hpM'.testBit s = !(khTrieIsNil (khVec4096Get prV' s)) := by
      cases hIdEqB : (Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hIdNe : idS ≠ idT := by
          intro hEq
          have h1 : Nat.beq idS.1 idT.1 = true := by
            rw [Nat.beq_eq]
            exact congrArg Prod.fst hEq
          have h2 : khIntEq idS.2 idT.2 = true := (hIntEq idS.2 idT.2).mpr (congrArg Prod.snd hEq)
          rw [h1, h2] at hIdEqB
          cases hIdEqB
        obtain ⟨_, hPrCan_s, _, hPivIff_s, _, _, hHP_s⟩ := hRowCoup s hs
        refine ⟨prV, hpM, rfl, hHpLt, (fun _ _ _ => ⟨rfl, rfl⟩), hPrCan_s, ?_, hHP_s⟩
        intro t' pf4
        by_cases ht' : t' = t
        · subst ht'
          rw [hPrNone]
          constructor
          · intro h; cases h
          · rintro ⟨_, _, hEqId, _⟩
            exact absurd hEqId hIdNe
        · rw [hGetSet, if_neg ht']
          exact hPivIff_s t' pf4
      · simp only [↓reduceIte]
        have hIdEq : idS = idT := by
          cases h1 : Nat.beq idS.1 idT.1
          · rw [h1] at hIdEqB; cases hIdEqB
          · cases h2 : khIntEq idS.2 idT.2
            · rw [h1, h2] at hIdEqB; cases hIdEqB
            · rw [Nat.beq_eq] at h1
              exact Prod.ext h1 ((hIntEq idS.2 idT.2).mp h2)
        obtain ⟨_, hPrCan_s, _, hPivIff_s, _, _, _⟩ := hRowCoup s hs
        let l0 := Nat.land pk 65535
        let prTr' :=
          if Nat.beq l0 32768 then khTrieSet (khVec4096Get prV s) t none
          else khTrieSet (khVec4096Get prV s) t (some (Int.sub (Int.ofNat l0) 32768))
        let hpNext := if khTrieIsNil prTr' then khBitClear hpM s else khBitSet hpM s
        let prV' := khVec4096Set khReifyTrie prV s prTr'
        have hGetPrV'S : khVec4096Get prV' s = prTr' := by
          dsimp only [prV']
          rw [(hV4096Set khReifyTrie hRTrie prV s prTr').2 hs4096 s hs4096, if_pos rfl]
        have hPrTr'Can : IsCanonicalTrie prTr' := by
          dsimp only [prTr']
          cases Nat.beq l0 32768
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hCanSet _ t _ hPrCan_s
          · simp only [↓reduceIte]
            exact hCanSet _ t _ hPrCan_s
        refine ⟨prV', hpNext, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [hpNext]
          cases khTrieIsNil prTr'
          · exact h_bitSet_lt hHpLt hs
          · exact h_bitClear_lt hHpLt
        · intro s' hs' hne
          refine ⟨?_, ?_⟩
          · dsimp only [prV']
            rw [(hV4096Set khReifyTrie hRTrie prV s prTr').2 hs4096 s' (by omega), if_neg hne]
          · dsimp only [hpNext]
            cases khTrieIsNil prTr'
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(hBitSetClear hpM s s').1, if_neg hne]
            · simp only [↓reduceIte]
              rw [(hBitSetClear hpM s s').2, if_neg hne]
        · rw [hGetPrV'S]
          exact hPrTr'Can
        · intro t' pf4
          rw [hGetPrV'S]
          by_cases ht' : t' = t
          · subst ht'
            rw [hGetSet, if_pos rfl]
            dsimp only [prTr']
            cases hl0 : Nat.beq l0 32768
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hGetSet, if_pos rfl]
              have hLaneNz : khLaneS16 pk 0 ≠ 0 := by
                rw [hLane0]
                have hne : l0 ≠ 32768 := by
                  intro heq
                  have hb : Nat.beq l0 32768 = true := by
                    rw [Nat.beq_eq]
                    exact heq
                  rw [hl0] at hb
                  cases hb
                dsimp only [l0] at hne
                change (Nat.land pk 65535 : ℤ) - 32768 ≠ 0
                omega
              rw [← hLane0]
              constructor
              · intro hSome
                injection hSome with hEqPf
                exact ⟨pk, rfl, hIdEq, hEqPf.symm, hEqPf ▸ hLaneNz⟩
              · rintro ⟨pk', hPk', _, rfl, _⟩
                injection hPk' with hPkEq
                rw [hPkEq]
            · simp only [↓reduceIte]
              rw [hGetSet, if_pos rfl]
              have hLaneZ : khLaneS16 pk 0 = 0 := by
                rw [hLane0]
                have heq : l0 = 32768 := by
                  rwa [Nat.beq_eq] at hl0
                dsimp only [l0] at heq
                change (Nat.land pk 65535 : ℤ) - 32768 = 0
                omega
              constructor
              · intro h; cases h
              · rintro ⟨pk', hPk', _, rfl, hNz⟩
                injection hPk' with hPkEq
                subst hPkEq
                exact absurd hLaneZ hNz
          · rw [hGetSet, if_neg ht']
            have hPrOther : khTrieGet prTr' t' = khTrieGet (khVec4096Get prV s) t' := by
              dsimp only [prTr']
              cases Nat.beq l0 32768
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hGetSet, if_neg ht']
              · simp only [↓reduceIte]
                rw [hGetSet, if_neg ht']
            rw [hPrOther]
            exact hPivIff_s t' pf4
        · rw [hGetPrV'S]
          dsimp only [hpNext]
          cases hNil : khTrieIsNil prTr'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hBitSetClear hpM s s).1, if_pos rfl]; rfl
          · simp only [↓reduceIte]
            rw [(hBitSetClear hpM s s).2, if_pos rfl]; rfl
    obtain ⟨prV', hpM', hPairEq, hHpLt', hPrOtherRow, hPrCanS', hPivIffS', hHpBitS'⟩ := hPivEx
    change (let rdV' := khVec4096Set khReifyNat rdV s (Nat.add (khVec4096Get rdV s) 1)
      let cdV' := khVec4096Set khReifyNat cdV t (Nat.add (khVec4096Get cdV t) 1)
      let cmV' := khVec4096Set khPingBigNat cmV t (khBitSet (khVec4096Get cmV t) s)
      let (prV'_in, hpM'_in) :=
        if Nat.beq idS.1 idT.1 && khIntEq idS.2 idT.2 then
          let l0 := Nat.land pk 65535
          let prTr' :=
            if Nat.beq l0 32768 then khTrieSet (khVec4096Get prV s) t none
            else khTrieSet (khVec4096Get prV s) t (some (Int.sub (Int.ofNat l0) 32768))
          let hpNext := if khTrieIsNil prTr' then khBitClear hpM s else khBitSet hpM s
          (khVec4096Set khReifyTrie prV s prTr', hpNext)
        else (prV, hpM)
      let oV' := khVec4096Set khReifyTrie oV s (khTrieSet rTr t (some pk))
      let rneM' := khBitSet rneM s
      KhElimCoupled nS nT idHVec idH1Vec aliveSMask aliveTMask rneM' hpM'_in rdV' cdV' prV'_in oV' cmV'
        aliveS aliveT (khTrieSet2 oAcc s t (some lc)) (khTrieSet2 iAcc t s (some lc)))
    rw [hPairEq]
    try dsimp only
    let rdV' := khVec4096Set khReifyNat rdV s (Nat.add (khVec4096Get rdV s) 1)
    let cdV' := khVec4096Set khReifyNat cdV t (Nat.add (khVec4096Get cdV t) 1)
    let cmV' := khVec4096Set khPingBigNat cmV t (khBitSet (khVec4096Get cmV t) s)
    let oV' := khVec4096Set khReifyTrie oV s (khTrieSet rTr t (some pk))
    let rneM' := khBitSet rneM s
    let oAcc' := khTrieSet2 oAcc s t (some lc)
    let iAcc' := khTrieSet2 iAcc t s (some lc)
    unfold KhElimCoupled
    refine ⟨hnS_le, hnT_le, hCanAliveS, hCanAliveT,
            hCan2Set oAcc s t (some lc) hCan2O,
            hCan2Set iAcc t s (some lc) hCan2I,
            hASLt, hATLt, h_bitSet_lt hRNeLt hs, hHpLt',
            hBitS, hBitT, ?_, ?_, ?_, ?_⟩
    · intro s' t'
      try dsimp only [iAcc', oAcc']
      rw [hGetSet2, hGetSet2, hTrans s' t']
      by_cases hst : s' = s ∧ t' = t
      · rw [if_pos ⟨hst.2, hst.1⟩, if_pos hst]
      · have hts : ¬ (t' = t ∧ s' = s) := fun h => hst ⟨h.2, h.1⟩
        rw [if_neg hts, if_neg hst]
    · intro s' t' lc' hGet2'
      try dsimp only [oAcc'] at hGet2'
      rw [hGetSet2] at hGet2'
      by_cases hst : s' = s ∧ t' = t
      · rw [if_pos hst] at hGet2'
        injection hGet2' with hLcEq
        rcases hst with ⟨rfl, rfl⟩
        subst hLcEq
        exact ⟨hs, ht, hAliveS, hAliveT, hLcCan⟩
      · rw [if_neg hst] at hGet2'
        exact hEdgeBounds s' t' lc' hGet2'
    · intro s' hs'
      have hs'4096 : s' < 4096 := by omega
      by_cases hss : s' = s
      · subst s'
        obtain ⟨hRTrCan, _, hEntry_s, _, hRDeg_s, _, _⟩ := hRowCoup s hs
        have hOV'S : khVec4096Get oV' s = khTrieSet rTr t (some pk) := by
          dsimp only [oV']
          rw [(hV4096Set khReifyTrie hRTrie oV s (khTrieSet rTr t (some pk))).2 hs4096 s hs4096, if_pos rfl]
        have hRDV'S : khVec4096Get rdV' s = khVec4096Get rdV s + 1 := by
          dsimp only [rdV']
          rw [(hV4096Set khReifyNat hRNat1 rdV s (Nat.add (khVec4096Get rdV s) 1)).2 hs4096 s hs4096,
              if_pos rfl]
        rw [hOV'S, hRDV'S]
        refine ⟨hCanSet rTr t (some pk) hRTrCan, hPrCanS', ?_, hPivIffS', ?_, ?_, hHpBitS'⟩
        · intro t'
          try dsimp only [oAcc']
          by_cases htt : t' = t
          · subst htt
            rw [hGetSet, if_pos rfl, hGetSet2, if_pos ⟨rfl, rfl⟩]
            constructor
            · intro pk' hPk'
              injection hPk' with hPkEq
              subst hPkEq
              exact ⟨ht, hPkValid, hPkNz, congrArg some hPkUnpack.symm⟩
            · intro lc' hLc'
              injection hLc' with hLcEq
              subst hLcEq
              exact ⟨pk, rfl, hPkUnpack⟩
          · rw [hGetSet, if_neg htt, hGetSet2, if_neg (fun h => htt h.2)]
            exact hEntry_s t'
        · rw [hRDeg_s]
          exact (hConj2_ins rTr t hRTrCan hRTrNone pk).symm
        · try dsimp only [rneM']
          rw [(hBitSetClear rneM s s).1, if_pos rfl]
          have hGetSome : khTrieGet (khTrieSet rTr t (some pk)) t = some pk := by
            rw [hGetSet, if_pos rfl]
          rw [h_isNil_false_of_get _ t pk hGetSome]
          rfl
      · obtain ⟨hOutCan', hPivCan', hEntry', hPivIff', hRDeg', hRNe', hHP'⟩ := hRowCoup s' hs'
        obtain ⟨hPrEq', hHpBitEq'⟩ := hPrOtherRow s' hs' hss
        have hOV'Other : khVec4096Get oV' s' = khVec4096Get oV s' := by
          dsimp only [oV']
          rw [(hV4096Set khReifyTrie hRTrie oV s (khTrieSet rTr t (some pk))).2 hs4096 s' hs'4096,
              if_neg hss]
        have hRDV'Other : khVec4096Get rdV' s' = khVec4096Get rdV s' := by
          dsimp only [rdV']
          rw [(hV4096Set khReifyNat hRNat1 rdV s _).2 hs4096 s' hs'4096, if_neg hss]
        have hRNe'Other : rneM'.testBit s' = rneM.testBit s' := by
          dsimp only [rneM']
          rw [(hBitSetClear rneM s s').1, if_neg hss]
        rw [hOV'Other, hPrEq', hRDV'Other, hRNe'Other, hHpBitEq']
        refine ⟨hOutCan', hPivCan', ?_, hPivIff', hRDeg', hRNe', hHP'⟩
        intro t'
        try dsimp only [oAcc']
        rw [hGetSet2, if_neg (fun h => hss h.1)]
        exact hEntry' t'
    · intro t' ht'
      have ht'4096 : t' < 4096 := by omega
      have hOV'Lookup : ∀ s'' < nS,
          khTrieGet (khVec4096Get oV' s'') t' =
            if s'' = s ∧ t' = t then some pk else khTrieGet (khVec4096Get oV s'') t' := by
        intro s'' hs''
        dsimp only [oV']
        rw [(hV4096Set khReifyTrie hRTrie oV s (khTrieSet rTr t (some pk))).2 hs4096 s'' (by omega)]
        by_cases hss : s'' = s
        · subst s''
          rw [if_pos rfl, hGetSet]
          by_cases htt : t' = t <;> simp [htt, rTr]
        · simp [hss]
      by_cases htt : t' = t
      · subst t'
        obtain ⟨hCmLt, hCmBit, hCDeg⟩ := hColCoup t ht
        have hCmV'T : khVec4096Get cmV' t = khBitSet (khVec4096Get cmV t) s := by
          dsimp only [cmV']
          rw [(hV4096Set khPingBigNat hPingNat1 cmV t _).2 ht4096 t ht4096, if_pos rfl]
        have hCdV'T : khVec4096Get cdV' t = khVec4096Get cdV t + 1 := by
          dsimp only [cdV']
          rw [(hV4096Set khReifyNat hRNat1 cdV t _).2 ht4096 t ht4096, if_pos rfl]
        rw [hCmV'T, hCdV'T]
        refine ⟨h_bitSet_lt hCmLt hs, ?_, ?_⟩
        · intro s''
          rw [(hBitSetClear (khVec4096Get cmV t) s s'').1]
          by_cases hss : s'' = s
          · subst s''
            rw [if_pos rfl, decide_eq_true_iff.mpr hs, hOV'Lookup s hs, if_pos ⟨rfl, rfl⟩]
            rfl
          · rw [if_neg hss, hCmBit s'']
            by_cases hs'' : s'' < nS
            · rw [hOV'Lookup s'' hs'', if_neg (fun h => hss h.1)]
            · simp [hs'']
        · let sub := (khTrieGet iAcc t).getD .empty
          have hSubCan : IsCanonicalTrie sub := by
            dsimp only [sub]
            cases hgi : khTrieGet iAcc t with
            | none => exact hCanEmpty
            | some sub0 => exact (hCan2I.2 t sub0 hgi).1
          have hSubNone : khTrieGet sub s = none := by
            have hTr0 : khTrieGet2 iAcc t s = none := (hTrans s t).trans hNoneST
            unfold khTrieGet2 at hTr0
            dsimp only [sub]
            cases hgi : khTrieGet iAcc t with
            | none => rfl
            | some sub0 => rw [hgi] at hTr0; exact hTr0
          let sub' := khTrieSet sub s (some lc)
          have hSub'Can : IsCanonicalTrie sub' := hCanSet sub s (some lc) hSubCan
          have hSub'NeEmp : sub' ≠ .empty := by
            intro hEmp
            have hgs : khTrieGet sub' s = some lc := by
              dsimp only [sub']; rw [hGetSet, if_pos rfl]
            rw [hEmp] at hgs
            cases hgs
          have hSub'NotEmpB : khTrieIsEmpty sub' = false := by
            cases hb : khTrieIsEmpty sub'
            · rfl
            · exfalso; exact hSub'NeEmp ((hEmpIff sub' hSub'Can).mp hb)
          have hGetIAcc'T : (khTrieGet iAcc' t).getD .empty = sub' := by
            dsimp only [iAcc', khTrieSet2]
            change (khTrieGet (khTrieSet iAcc t (if khTrieIsEmpty sub' then none else some sub')) t).getD .empty = sub'
            rw [hSub'NotEmpB]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hGetSet, if_pos rfl]
            rfl
          rw [hGetIAcc'T, hCDeg]
          exact (hConj2_ins sub s hSubCan hSubNone lc).symm
      · obtain ⟨hCmLt', hCmBit', hCDeg'⟩ := hColCoup t' ht'
        have hCmV'Other : khVec4096Get cmV' t' = khVec4096Get cmV t' := by
          dsimp only [cmV']
          rw [(hV4096Set khPingBigNat hPingNat1 cmV t _).2 ht4096 t' ht'4096, if_neg htt]
        have hCdV'Other : khVec4096Get cdV' t' = khVec4096Get cdV t' := by
          dsimp only [cdV']
          rw [(hV4096Set khReifyNat hRNat1 cdV t _).2 ht4096 t' ht'4096, if_neg htt]
        have hIAcc'Other : khTrieGet iAcc' t' = khTrieGet iAcc t' := by
          dsimp only [iAcc', khTrieSet2]
          rw [hGetSet, if_neg htt]
        rw [hCmV'Other, hCdV'Other, hIAcc'Other]
        refine ⟨hCmLt', ?_, hCDeg'⟩
        intro s''
        rw [hCmBit' s'']
        by_cases hs'' : s'' < nS
        · rw [hOV'Lookup s'' hs'', if_neg (fun h => htt h.2)]
        · simp [hs'']

  
  · dsimp only
    intro oH oH1 idHVec idH1Vec aliveSMask aliveTMask rneM hpM rdV cdV prV outFinal cmV
      aliveS aliveT outFinal_ref inFinal_ref hCoup
    rcases hCoup with
      ⟨_, _, _, _, hCan2Out, _, _, _, _, _, hBitS, hBitT, _, hEdgeBounds, hRowCoup, _⟩
    let buildSurv (objs : List (KhMatching × ℤ)) (alive : KhNatTrie Bool) :
        ℕ → KhNatTrie ℕ × List (KhMatching × ℤ) :=
      Nat.rec (.empty, []) (fun i prev =>
        if (khTrieGet alive i).getD false then
          match objs[i]? with
          | some obj => (khTrieSet prev.1 i (some prev.2.length), obj :: prev.2)
          | none => prev
        else prev)
    have hFoldSurv : ∀ (objs : List (KhMatching × ℤ)) (alive : KhNatTrie Bool)
        {f : (KhNatTrie ℕ × List (KhMatching × ℤ)) → ℕ → (KhNatTrie ℕ × List (KhMatching × ℤ))}
        (k : ℕ),
        (∀ mp lst i, f (mp, lst) i =
          if (khTrieGet alive i).getD false then
            match objs[i]? with
            | some obj => (khTrieSet mp i (some lst.length), obj :: lst)
            | none => (mp, lst)
          else (mp, lst)) →
        (List.range k).foldl f (.empty, []) = buildSurv objs alive k := by
      intro objs alive f k hf
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          change f (buildSurv objs alive k) k =
            if (khTrieGet alive k).getD false then
              match objs[k]? with
              | some obj => (khTrieSet (buildSurv objs alive k).1 k (some (buildSurv objs alive k).2.length),
                             obj :: (buildSurv objs alive k).2)
              | none => buildSurv objs alive k
            else buildSurv objs alive k
          rcases buildSurv objs alive k with ⟨mp, lst⟩
          exact hf mp lst k
    try dsimp only
    rw [hFoldSurv oH aliveS oH.length]
    swap
    · intro mp lst s
      dsimp only
      rw [h_testBit_beq aliveSMask s, hBitS s, (hStrictSet khReifyNat hRNat1 mp s (some lst.length)).2]
      cases (khTrieGet aliveS s).getD false <;> cases oH[s]? <;> rfl
    rw [hFoldSurv oH aliveS oH.length]
    swap
    · intro mp lst s
      dsimp only
      cases (khTrieGet aliveS s).getD false <;> cases oH[s]? <;> rfl
    rw [hFoldSurv oH1 aliveT oH1.length]
    swap
    · intro mp lst t
      dsimp only
      rw [h_testBit_beq aliveTMask t, hBitT t, (hStrictSet khReifyNat hRNat1 mp t (some lst.length)).2]
      cases (khTrieGet aliveT t).getD false <;> cases oH1[t]? <;> rfl
    rw [hFoldSurv oH1 aliveT oH1.length]
    swap
    · intro mp lst t
      dsimp only
      cases (khTrieGet aliveT t).getD false <;> cases oH1[t]? <;> rfl
    let sMap_ref : KhNatTrie ℕ := (buildSurv oH aliveS oH.length).1
    let tMap_ref : KhNatTrie ℕ := (buildSurv oH1 aliveT oH1.length).1
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    have hFoldSGe : ∀ (k : ℕ),
        ∀ s : ℕ, k ≤ s → khTrieGet (buildSurv oH aliveS k).1 s = none := by
      intro k
      induction k with
      | zero =>
          intro s _
          rfl
      | succ k ih =>
          intro s hs
          have hPrevNone : khTrieGet (buildSurv oH aliveS k).1 s = none := ih s (by omega)
          change khTrieGet (if (khTrieGet aliveS k).getD false then
            match oH[k]? with
            | some obj => (khTrieSet (buildSurv oH aliveS k).1 k (some (buildSurv oH aliveS k).2.length),
                           obj :: (buildSurv oH aliveS k).2)
            | none => buildSurv oH aliveS k
          else buildSurv oH aliveS k).1 s = none
          cases (khTrieGet aliveS k).getD false
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hPrevNone
          · simp only [↓reduceIte]
            cases oH[k]? with
            | none => exact hPrevNone
            | some obj =>
                try dsimp only
                rw [hGetSet, if_neg (by omega)]
                exact hPrevNone
    have hSMapGe : ∀ s : ℕ, oH.length ≤ s → khTrieGet sMap_ref s = none :=
      fun s hs => hFoldSGe oH.length s hs
    have hFilterFlatMap : ∀ {β : Type} (xs : List ℕ) (P : ℕ → Bool) (g : ℕ → List β),
        (∀ x ∈ xs, P x = false → g x = []) →
        xs.flatMap g = (xs.filter P).flatMap g := by
      intro β xs P g hg
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          have ih' := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
          cases hPx : P x
          · have hPxNe : ¬ (P x = true) := by rw [hPx]; decide
            simp only [List.flatMap_cons, List.filter_cons_of_neg hPxNe,
              hg x List.mem_cons_self hPx, List.nil_append, ih']
          · simp only [List.flatMap_cons, List.filter_cons_of_pos hPx, ih']
    have hFlatMapCongr : ∀ {α β : Type} (xs : List α) (f g : α → List β),
        (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
      intro α β xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.flatMap_cons, hfg x List.mem_cons_self,
            ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
    let fullS := (List.range oH.length).foldl (fun tr s => khTrieSet tr s (some true)) .empty
    obtain ⟨hFullSCan, hFullSGet⟩ := h_range_set_opt (fun _ => some true) oH.length
    have hHasColOfRTr : ∀ (s : ℕ) (rTr_ref : KhNatTrie KhCobLinComb),
        khTrieGet outFinal_ref s = some rTr_ref →
        ∃ t lc, khTrieGet rTr_ref t = some lc ∧ khTrieGet2 outFinal_ref s t = some lc := by
      intro s rTr_ref hGetR
      obtain ⟨hRCan, hRNeEmp⟩ := hCan2Out.2 s rTr_ref hGetR
      have hEx : ∃ t lc, khTrieGet rTr_ref t = some lc := by
        by_contra hNoneAll
        apply hRNeEmp
        apply hTrieExt rTr_ref .empty hRCan hCanEmpty
        intro t
        cases hgt : khTrieGet rTr_ref t with
        | none => rfl
        | some lc => exact absurd ⟨t, lc, hgt⟩ hNoneAll
      obtain ⟨t, lc, hgt⟩ := hEx
      refine ⟨t, lc, hgt, ?_⟩
      unfold khTrieGet2
      rw [hGetR]
      exact hgt
    have hOutSubFull : ∀ s : ℕ,
        (khTrieGet outFinal_ref s).isSome = true → (khTrieGet fullS s).isSome = true := by
      intro s hsSome
      obtain ⟨rTr_ref, hGetR⟩ := Option.isSome_iff_exists.mp hsSome
      obtain ⟨t, lc, _, hGet2⟩ := hHasColOfRTr s rTr_ref hGetR
      have hs_lt : s < oH.length := (hEdgeBounds s t lc hGet2).1
      dsimp only [fullS]
      rw [hFullSGet s, if_pos hs_lt]
      rfl
    have hSubOrder : (khTrieToList outFinal_ref).map Prod.fst =
        ((khTrieToList fullS).map Prod.fst).filter (fun s => (khTrieGet outFinal_ref s).isSome) :=
      hTrieSubFilter outFinal_ref fullS hCan2Out.1 hFullSCan hOutSubFull
    rw [hFilterFlatMap ((khTrieToList fullS).map Prod.fst) (fun s => (khTrieGet outFinal_ref s).isSome)]
    · rw [← hSubOrder, List.flatMap_map]
      apply hFlatMapCongr
      rintro ⟨s, rTr_ref⟩ hMemOut
      dsimp only [Function.comp_def]
      have hGetR : khTrieGet outFinal_ref s = some rTr_ref :=
        ((hToListSpec outFinal_ref hCan2Out.1).2 s rTr_ref).mp hMemOut
      obtain ⟨hRCan, _⟩ := hCan2Out.2 s rTr_ref hGetR
      obtain ⟨t₀, lc₀, hgt₀, hGet2₀⟩ := hHasColOfRTr s rTr_ref hGetR
      have hs_lt : s < oH.length := (hEdgeBounds s t₀ lc₀ hGet2₀).1
      obtain ⟨hV3Can, _, hEntry_s, _, _, _, _⟩ := hRowCoup s hs_lt
      let rTr_v3 := khVec4096Get outFinal s
      have hGet2Eq : ∀ t : ℕ, khTrieGet2 outFinal_ref s t = khTrieGet rTr_ref t := by
        intro t; unfold khTrieGet2; rw [hGetR]
      have hDomEq : ∀ t : ℕ, (khTrieGet rTr_v3 t).isSome = (khTrieGet rTr_ref t).isSome := by
        intro t
        cases hgv : khTrieGet rTr_v3 t with
        | none =>
            symm
            cases hgr : khTrieGet rTr_ref t with
            | none => rfl
            | some lc =>
                exfalso
                obtain ⟨pk, hpk, _⟩ := (hEntry_s t).2 lc ((hGet2Eq t).trans hgr)
                change khTrieGet rTr_v3 t = some pk at hpk
                rw [hgv] at hpk
                cases hpk
        | some pk =>
            have hgr : khTrieGet rTr_ref t = some (khUnpackLcQ4 pk) :=
              (hGet2Eq t).symm.trans (((hEntry_s t).1 pk hgv).2.2.2)
            rw [hgr]
            rfl
      have hMapPairs :
          (khTrieToList rTr_v3).map (fun p => (p.1, khUnpackLcQ4 p.2)) = khTrieToList rTr_ref := by
        refine (hConj1 rTr_v3 rTr_ref hV3Can hRCan hDomEq).2.2 khUnpackLcQ4 ?_
        intro t pk hgv
        exact (hGet2Eq t).symm.trans (((hEntry_s t).1 pk hgv).2.2.2)
      obtain ⟨pk₀, hpk₀, _⟩ := (hEntry_s t₀).2 lc₀ hGet2₀
      have hNilFalse : khTrieIsNil rTr_v3 = false := h_isNil_false_of_get rTr_v3 t₀ pk₀ hpk₀
      rw [hGetFast sMap_ref s]
      cases khTrieGet sMap_ref s with
      | none => rfl
      | some ns =>
          try dsimp only
          rw [hNilFalse]
          try dsimp only
          rw [← hMapPairs, List.filterMap_map]
          congr 1
          funext ⟨t, pk⟩
          dsimp only [Function.comp_def]
          rw [hGetFast tMap_ref t]
          cases khTrieGet tMap_ref t <;> rfl
    · intro s _ hsFalse
      have hOutNone : khTrieGet outFinal_ref s = none := by
        cases hg : khTrieGet outFinal_ref s with
        | none => rfl
        | some _ => rw [hg] at hsFalse; cases hsFalse
      rw [hGetFast sMap_ref s]
      by_cases hs_lt : s < oH.length
      · obtain ⟨hV3Can, _, hEntry_s, _, _, _, _⟩ := hRowCoup s hs_lt
        have hV3Emp : khVec4096Get outFinal s = .empty := by
          apply hTrieExt _ .empty hV3Can hCanEmpty
          intro t
          cases hgv : khTrieGet (khVec4096Get outFinal s) t with
          | none => rfl
          | some pk =>
              exfalso
              have hGet2 := ((hEntry_s t).1 pk hgv).2.2.2
              unfold khTrieGet2 at hGet2
              rw [hOutNone] at hGet2
              cases hGet2
        cases khTrieGet sMap_ref s with
        | none => rfl
        | some ns =>
            try dsimp only
            rw [hV3Emp]
            rfl
      · rw [hSMapGe s (by omega)]
        try rfl


theorem kh_elim_pick_and_col_spec : TrieAndFracSpec → KhFastDataSpec → KhElimTrieAndSetupSpec → KhElimPickAndColSpec :=
by
  intro hTF hData hTrie
  have hTrieMap :
      ∀ {α β : Type} (t₁ : KhNatTrie α) (t₂ : KhNatTrie β),
        IsCanonicalTrie t₁ → IsCanonicalTrie t₂ →
        (∀ k : ℕ, (khTrieGet t₁ k).isSome = (khTrieGet t₂ k).isSome) →
        (khTrieToList t₁).map Prod.fst = (khTrieToList t₂).map Prod.fst ∧
        (khTrieToList t₁).length = (khTrieToList t₂).length ∧
        ∀ f : α → β, (∀ k v, khTrieGet t₁ k = some v → khTrieGet t₂ k = some (f v)) →
          (khTrieToList t₁).map (fun p => (p.1, f p.2)) = khTrieToList t₂ := by
    rcases hTrie with ⟨h1, _⟩
    exact @h1
  have hTF_sub :
      (∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α)) ∧
      (∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
        IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val)) ∧
      (∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
        khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k') ∧
      (∀ {α : Type} (t : KhNatTrie α), khTrieIsEmpty t = true → ∀ k, khTrieGet t k = none) ∧
      (∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t → (khTrieIsEmpty t = true ↔ t = .empty)) ∧
      (∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t →
        ((khTrieToList t).map Prod.fst).Nodup ∧
        (∀ k x, (k, x) ∈ khTrieToList t ↔ khTrieGet t k = some x)) ∧
      (∀ a b : ℤ, khIntEq a b = true ↔ a = b) ∧
      (∀ a : KhFrac, IsWfFrac a → (khFracIsZero a = true ↔ khFracToRat a = 0)) ∧
      khFracToRat khFracZero = 0 ∧
      (∀ t : KhNatTrie KhFrac, IsWfFracTrie t →
        ∀ m : ℕ, evalCobLc (khTrieToList t) m = khFracToRat ((khTrieGet t m).getD khFracZero)) := by
    rcases hTF with
      ⟨hCanEmpty, hCanSet, _, _, hGetSet, _, _, _, hEmptyGet, hIsEmptyIff,
       hToList, _, _, hIntEq, _, _, _, _, _, _, _, _, _, hFracZeroIff,
       hRatZero, _, _, _, _, _, _, _, hEvalTrie, _, _⟩
    exact ⟨@hCanEmpty, @hCanSet, @hGetSet, @hEmptyGet, @hIsEmptyIff,
      @hToList, hIntEq, hFracZeroIff, hRatZero, hEvalTrie⟩
  have hData_sub :
      (∀ n : ℕ, khPingBigNat n = some n) ∧
      (∀ {α : Type} (t : KhNatTrie α) (k : ℕ), khTrieGetFast t k = khTrieGet t k) ∧
      (∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t → khTrieIsNil t = khTrieIsEmpty t) ∧
      (∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) →
        ∀ (t : KhNatTrie α) (k : ℕ) (val : Option α),
          khStrictSetForceOpt rf t k val = some (khTrieSet t k val) ∧
          khStrictSet rf t k val = khTrieSet t k val) ∧
      (∀ {α : Type} (t₁ t₂ : KhNatTrie α),
        IsCanonicalTrie t₁ → IsCanonicalTrie t₂ →
        (∀ k, khTrieGet t₁ k = khTrieGet t₂ k) → t₁ = t₂) ∧
      (∀ {α β : Type} (t : KhNatTrie α) (u : KhNatTrie β),
        IsCanonicalTrie t → IsCanonicalTrie u →
        (∀ k, (khTrieGet t k).isSome = true → (khTrieGet u k).isSome = true) →
        (khTrieToList t).map Prod.fst = ((khTrieToList u).map Prod.fst).filter (fun k => (khTrieGet t k).isSome)) ∧
      (∀ mask i j : ℕ,
        (khBitSet mask i).testBit j = (if j = i then true else mask.testBit j) ∧
        (khBitClear mask i).testBit j = (if j = i then false else mask.testBit j)) ∧
      (∀ (k mask : ℕ), (∃ m < 2 ^ k, mask.testBit m = true) →
        let i := khCtzBin k mask 0
        i < 2 ^ k ∧ mask.testBit i = true ∧ (∀ j < i, mask.testBit j = false)) ∧
      (∀ pk : ℕ, IsValidQ4Word pk →
        ∀ m : ℕ, evalCobLc (khUnpackLcQ4 pk) m = (khLaneS16 pk m : ℚ) / 4) := by
    rcases hData with
      ⟨_, hRNat, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, hGetFast, _, hIsNil, hStrictSet, _,
       hTrieExt, hSubFilter, _, _, hBitSetClr, hCtzBin,
       _, _, _, _, _, _, _, hUnpackQ4, _, _⟩
    exact ⟨fun n => (hRNat n).2, @hGetFast, @hIsNil, @hStrictSet,
      @hTrieExt, @hSubFilter, hBitSetClr, hCtzBin,
      fun pk hV m => (hUnpackQ4 pk hV).2.2.1 m⟩
  clear hTF hData hTrie
  rcases hTF_sub with
    ⟨hCanEmpty, hCanSet, hGetSet, hEmptyGet, hIsEmptyIff,
     hToList, hIntEq, hFracZeroIff, hRatZero, hEvalTrie⟩
  rcases hData_sub with
    ⟨hPingNat1, hGetFast, hIsNil, hStrictSet,
     hTrieExt, hSubFilter, hBitSetClr, hCtzBin, hUnpackEval⟩

  
  have h_beq_bit : ∀ w s : ℕ,
      Nat.beq (Nat.land (Nat.shiftRight w s) 1) 1 = w.testBit s := by
    intro w s
    have h_and : Nat.land (Nat.shiftRight w s) 1 = (w >>> s) % 2 := by
      change (w >>> s) &&& (2 ^ 1 - 1) = (w >>> s) % 2
      rw [Nat.and_two_pow_sub_one_eq_mod]
    have h_tb : w.testBit s = decide ((w >>> s) % 2 = 1) := by
      have h0 : (w >>> s).testBit 0 = w.testBit (s + 0) := Nat.testBit_shiftRight w
      rw [Nat.add_zero] at h0
      rw [← h0, Nat.testBit_zero]
    rw [h_and, h_tb, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

  have h_blt_eq_ble_succ : ∀ a b : ℕ, Nat.ble (Nat.add a 1) b = Nat.blt a b := by
    intro a b
    rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.blt_eq]
    change a + 1 ≤ b ↔ a < b
    omega

  have h_filter_drop_one : ∀ (L : List ℕ) (i : ℕ) (p₁ p₂ : ℕ → Bool),
      L.Nodup → i ∈ L → p₁ i = false → p₂ i = true →
      (∀ j, j ≠ i → p₁ j = p₂ j) →
      (L.filter p₁).length + 1 = (L.filter p₂).length := by
    intro L i p₁ p₂ hnd hi hp1 hp2 hp_eq
    induction L with
    | nil => cases hi
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨hx_nin, hxs_nd⟩ := hnd
        by_cases hxi : x = i
        · subst hxi
          have h_eq : xs.filter p₁ = xs.filter p₂ :=
            List.filter_congr (fun y hy => hp_eq y (fun hyi => hx_nin (hyi ▸ hy)))
          simp [List.filter, hp1, hp2, h_eq]
        · have hi_xs : i ∈ xs := by
            rcases List.mem_cons.mp hi with rfl | h
            · exact absurd rfl hxi
            · exact h
          have ih_xs := ih hxs_nd hi_xs
          have hpx : p₁ x = p₂ x := hp_eq x hxi
          simp only [List.filter, hpx]
          cases p₂ x <;> simp only [List.length_cons] <;> omega

  
  have hPartA : ∀ (k B mask : ℕ), B ≤ 2 ^ k → mask < 2 ^ B → mask ≠ 0 →
      let i := khCtzBin k mask 0
      i < B ∧ mask.testBit i = true ∧
      (∀ j < i, mask.testBit j = false) ∧
      Nat.sub mask (Nat.shiftLeft 1 i) = khBitClear mask i ∧
      Nat.sub mask (Nat.shiftLeft 1 i) < 2 ^ B ∧
      ((List.range B).filter (fun j => (Nat.sub mask (Nat.shiftLeft 1 i)).testBit j)).length + 1 =
        ((List.range B).filter (fun j => mask.testBit j)).length := by
    intro k B mask hB hMask hNe
    have hExB : ∃ m < B, mask.testBit m = true := by
      by_contra hNone
      apply hNe
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.zero_testBit]
      by_cases hm : m < B
      · cases htb : mask.testBit m
        · rfl
        · exfalso; exact hNone ⟨m, hm, htb⟩
      · have hPow : 2 ^ B ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hMask hPow)
    obtain ⟨m0, hm0_B, hm0_tb⟩ := hExB
    have hEx2k : ∃ m < 2 ^ k, mask.testBit m = true := ⟨m0, Nat.lt_of_lt_of_le hm0_B hB, hm0_tb⟩
    obtain ⟨_, hi_tb, hi_min⟩ := hCtzBin k mask hEx2k
    set i := khCtzBin k mask 0
    have hi_lt : i < B := by
      by_contra hge
      have hPow : 2 ^ B ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hFalse : mask.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hMask hPow)
      rw [hi_tb] at hFalse
      cases hFalse
    have hClrEq : Nat.sub mask (Nat.shiftLeft 1 i) = khBitClear mask i := by
      unfold khBitClear
      rw [h_beq_bit mask i, hi_tb]
    have hSubLt : Nat.sub mask (Nat.shiftLeft 1 i) < 2 ^ B :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hMask
    have hPopDec :
        ((List.range B).filter (fun j => (Nat.sub mask (Nat.shiftLeft 1 i)).testBit j)).length + 1 =
          ((List.range B).filter (fun j => mask.testBit j)).length := by
      apply h_filter_drop_one (List.range B) i
        (fun j => (Nat.sub mask (Nat.shiftLeft 1 i)).testBit j)
        (fun j => mask.testBit j)
        List.nodup_range
        (List.mem_range.mpr hi_lt)
      · rw [hClrEq, (hBitSetClr mask i i).2]; simp
      · exact hi_tb
      · intro j hj
        rw [hClrEq, (hBitSetClr mask i j).2]; simp [hj]
    exact ⟨hi_lt, hi_tb, hi_min, hClrEq, hSubLt, hPopDec⟩

  
  have h_extract_col : ∀ (nS : ℕ), nS ≤ 4096 →
      ∀ (outPk : KhVec4096 (KhNatTrie ℕ)) (t0 fuel_c cm : ℕ) (acc : KhNatTrie ℕ),
      cm < 2 ^ nS →
      ((List.range nS).filter (fun j => cm.testBit j)).length ≤ fuel_c →
      IsCanonicalTrie acc →
      (∀ j : ℕ, cm.testBit j = true → (khTrieGet (khVec4096Get outPk j) t0).isSome = true) →
      (∀ j : ℕ, cm.testBit j = false →
        khTrieGet acc j = (if j < nS then khTrieGet (khVec4096Get outPk j) t0 else none)) →
      let res := khExtractColMaskTrie fuel_c cm outPk t0 acc
      IsCanonicalTrie res ∧
      ∀ j : ℕ, khTrieGet res j = (if j < nS then khTrieGet (khVec4096Get outPk j) t0 else none) := by
    intro nS hnS_le outPk t0 fuel_c
    have hB12 : nS ≤ 2 ^ 12 := le_trans hnS_le (by norm_num)
    induction fuel_c with
    | zero =>
        intro cm acc hCmLt hPopLe hCan hSome hDone
        have hStep0 : khExtractColMaskTrie 0 cm outPk t0 acc = acc := rfl
        dsimp only
        rw [hStep0]
        have hCm0 : cm = 0 := by
          by_contra hNe
          have hA := hPartA 12 nS cm hB12 hCmLt hNe
          have hMem : khCtzBin 12 cm 0 ∈ (List.range nS).filter (fun j => cm.testBit j) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hA.1, hA.2.1⟩
          exact absurd (List.length_pos_of_mem hMem) (Nat.not_lt_of_ge hPopLe)
        subst hCm0
        exact ⟨hCan, fun j => hDone j (Nat.zero_testBit j)⟩
    | succ fuel_c ih =>
        intro cm acc hCmLt hPopLe hCan hSome hDone
        dsimp only
        cases hBeq0 : Nat.beq cm 0 with
        | true =>
            have hCm0 : cm = 0 := Nat.beq_eq.mp hBeq0
            subst hCm0
            have hExtrStop : khExtractColMaskTrie (fuel_c + 1) 0 outPk t0 acc = acc := rfl
            rw [hExtrStop]
            exact ⟨hCan, fun j => hDone j (Nat.zero_testBit j)⟩
        | false =>
            have hNe : cm ≠ 0 := by
              intro h
              subst h
              cases hBeq0
            obtain ⟨s, hsDef⟩ : ∃ s, khCtzBin 12 cm 0 = s := ⟨_, rfl⟩
            obtain ⟨cmNext, hCmNextDef⟩ : ∃ c, Nat.sub cm (Nat.shiftLeft 1 s) = c := ⟨_, rfl⟩
            have hA := hPartA 12 nS cm hB12 hCmLt hNe
            dsimp only at hA
            rw [hsDef, hCmNextDef] at hA
            obtain ⟨hs_lt, hs_tb, _, hClrEq, hNextLt, hPopDec⟩ := hA
            have hSuccLe :
                ((List.range nS).filter (fun j => cmNext.testBit j)).length + 1 ≤ fuel_c + 1 := by
              rw [hPopDec]
              exact hPopLe
            have hNextPopLe :
                ((List.range nS).filter (fun j => cmNext.testBit j)).length ≤ fuel_c :=
              Nat.le_of_succ_le_succ hSuccLe
            obtain ⟨pk0, hGetPk0⟩ := Option.isSome_iff_exists.mp (hSome s hs_tb)
            have hExtrStep :
                khExtractColMaskTrie (fuel_c + 1) cm outPk t0 acc =
                  khExtractColMaskTrie fuel_c cmNext outPk t0 (khTrieSet acc s (some pk0)) := by
              delta khExtractColMaskTrie
              conv_lhs => whnf
              rw [hsDef]
              rw [hBeq0]
              dsimp only
              have hGetD : (some pk0).getD khZeroLc64 = pk0 := rfl
              rw [hCmNextDef, hGetFast (khVec4096Get outPk s) t0, hGetPk0, hGetD,
                  hPingNat1 cmNext, (hStrictSet khPingBigNat hPingNat1 acc s (some pk0)).1]
            rw [hExtrStep]
            apply ih cmNext (khTrieSet acc s (some pk0)) hNextLt hNextPopLe (hCanSet acc s (some pk0) hCan)
            · intro j hj
              rw [hClrEq, (hBitSetClr cm s j).2] at hj
              by_cases hjs : j = s
              · simp only [hjs, ↓reduceIte] at hj; cases hj
              · simp only [hjs, ↓reduceIte] at hj
                exact hSome j hj
            · intro j hj
              rw [hGetSet]
              by_cases hjs : j = s
              · subst hjs
                simp only [↓reduceIte, hs_lt, hGetPk0]
              · simp only [hjs, ↓reduceIte]
                rw [hClrEq, (hBitSetClr cm s j).2] at hj
                simp only [hjs, ↓reduceIte] at hj
                exact hDone j hj

  refine ⟨hPartA, ?_⟩

  
  have h_not_nil_iff : ∀ {α : Type} (tr : KhNatTrie α),
      IsCanonicalTrie tr →
      ((!(khTrieIsNil tr)) = true ↔ ∃ k v, khTrieGet tr k = some v) := by
    intro α tr hCan
    rw [hIsNil tr hCan]
    constructor
    · intro hNotEmp
      have hEmpF : khTrieIsEmpty tr = false := by
        cases h : khTrieIsEmpty tr
        · rfl
        · rw [h] at hNotEmp; cases hNotEmp
      have hNeEmp : tr ≠ .empty := by
        intro hEq
        have hT : khTrieIsEmpty tr = true := (hIsEmptyIff tr hCan).mpr hEq
        rw [hT] at hEmpF
        cases hEmpF
      by_contra hNo
      apply hNeEmp
      apply hTrieExt tr .empty hCan hCanEmpty
      intro k
      obtain ⟨vOpt, hg⟩ : ∃ vOpt, khTrieGet tr k = vOpt := ⟨_, rfl⟩
      rcases vOpt with _ | v
      · exact hg
      · exfalso; exact hNo ⟨k, v, hg⟩
    · rintro ⟨k, v, hkv⟩
      cases h : khTrieIsEmpty tr
      · rfl
      · have hNone := hEmptyGet tr h k
        rw [hkv] at hNone
        cases hNone

  have h_sub2 : ∀ (M : KhNatTrie (KhNatTrie KhCobLinComb)) (a : ℕ),
      IsCanonicalTrie2 M →
      IsCanonicalTrie ((khTrieGet M a).getD .empty) ∧
      (∀ b : ℕ, khTrieGet ((khTrieGet M a).getD .empty) b = khTrieGet2 M a b) ∧
      ((khTrieGet M a).isSome = true ↔ ∃ b lc, khTrieGet2 M a b = some lc) := by
    intro M a hCan2
    obtain ⟨mOpt, hga⟩ : ∃ mOpt, khTrieGet M a = mOpt := ⟨_, rfl⟩
    unfold khTrieGet2
    rw [hga]
    rcases mOpt with _ | sub
    · dsimp only [Option.getD, Option.isSome]
      refine ⟨hCanEmpty, fun _ => rfl, ?_⟩
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h⟩; cases h
    · obtain ⟨hSubCan, hSubNe⟩ := hCan2.2 a sub hga
      dsimp only [Option.getD, Option.isSome]
      refine ⟨hSubCan, fun _ => rfl, ?_⟩
      constructor
      · intro _
        have hNotNil : (!(khTrieIsNil sub)) = true := by
          rw [hIsNil sub hSubCan]
          cases hE : khTrieIsEmpty sub
          · rfl
          · exfalso; exact hSubNe ((hIsEmptyIff sub hSubCan).mp hE)
        exact (h_not_nil_iff sub hSubCan).mp hNotNil
      · intro _; rfl

  have h_range_trie : ∀ m : ℕ,
      let tr := (List.range m).foldl (fun tr s => khTrieSet tr s (some true)) .empty
      IsCanonicalTrie tr ∧ ∀ s < m, (khTrieGet tr s).isSome = true := by
    intro m
    induction m with
    | zero =>
        exact ⟨hCanEmpty, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
    | succ m ih =>
        obtain ⟨ihCan, ihSome⟩ := ih
        dsimp only
        rw [List.range_succ, List.foldl_append]
        dsimp only [List.foldl]
        set tr_m := (List.range m).foldl (fun tr s => khTrieSet tr s (some true)) .empty
        refine ⟨hCanSet tr_m m (some true) ihCan, ?_⟩
        intro s hs
        rw [hGetSet]
        by_cases hsm : s = m
        · simp [hsm]
        · simp only [hsm, ↓reduceIte]
          exact ihSome s (by omega)

  have h_foldl_congr_mem : ∀ {α β : Type} (xs : List α) (f g : β → α → β) (init : β),
      (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldl f init = xs.foldl g init := by
    intro α β xs f g init hfg
    induction xs generalizing init with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldl_cons, hfg x List.mem_cons_self init]
        exact ih (g init x) (fun y hy b => hfg y (List.mem_cons_of_mem x hy) b)

  have h_find0_lane0 : ∀ (pk : ℕ) (lc : KhCobLinComb),
      IsValidQ4Word pk → IsCanonicalCobLc lc → khUnpackLcQ4 pk = lc →
      (khLaneS16 pk 0 = 0 ∧ lc.find? (fun p => Nat.beq p.1 0) = none) ∨
      (∃ phi : KhFrac,
        IsReducedPosFrac phi ∧
        khLaneS16 pk 0 ≠ 0 ∧
        (khLaneS16 pk 0 : ℚ) = 4 * khFracToRat phi ∧
        lc.find? (fun p => Nat.beq p.1 0) = some (0, phi)) := by
    intro pk lc hValidPk hCanLc hUnpEq
    obtain ⟨_, cTr, hCanCTr, hRedCTr, hLcEq⟩ := hCanLc
    have hWfCTr : IsWfFracTrie cTr := by
      refine ⟨hCanCTr, ?_⟩
      intro m v hmv
      obtain ⟨hNum, hDen, _⟩ := hRedCTr m v hmv
      refine ⟨hDen, ?_⟩
      unfold khFracIsZero
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
      omega
    have hEval0 : khFracToRat ((khTrieGet cTr 0).getD khFracZero) = (khLaneS16 pk 0 : ℚ) / 4 := by
      have h1 := hEvalTrie cTr hWfCTr 0
      have h2 := hUnpackEval pk hValidPk 0
      rw [← hLcEq, ← hUnpEq, h2] at h1
      exact h1.symm
    obtain ⟨vOpt, hg0⟩ : ∃ vOpt, khTrieGet cTr 0 = vOpt := ⟨_, rfl⟩
    rcases vOpt with _ | phi
    · left
      rw [hg0] at hEval0
      dsimp only [Option.getD] at hEval0
      rw [hRatZero] at hEval0
      have hLane0Q : (khLaneS16 pk 0 : ℚ) = 0 := by linarith
      have hLane0 : khLaneS16 pk 0 = 0 := Int.cast_eq_zero.mp hLane0Q
      refine ⟨hLane0, ?_⟩
      obtain ⟨fOpt, hF⟩ : ∃ fOpt, lc.find? (fun p => Nat.beq p.1 0) = fOpt := ⟨_, rfl⟩
      rcases fOpt with _ | ⟨m0, phi0⟩
      · exact hF
      · exfalso
        have hm0_beq : Nat.beq m0 0 = true :=
          List.find?_some (p := fun p : ℕ × KhFrac => Nat.beq p.1 0) hF
        have hm0 : m0 = 0 := Nat.beq_eq.mp hm0_beq
        subst hm0
        have hMem : (0, phi0) ∈ khTrieToList cTr := by
          rw [← hLcEq]
          exact List.mem_of_find?_eq_some hF
        have hGetPhi0 : khTrieGet cTr 0 = some phi0 :=
          ((hToList cTr hCanCTr).2 0 phi0).mp hMem
        rw [hg0] at hGetPhi0
        cases hGetPhi0
    · right
      rw [hg0] at hEval0
      dsimp only [Option.getD] at hEval0
      have hRedPhi : IsReducedPosFrac phi := hRedCTr 0 phi hg0
      obtain ⟨hWfPhi, hNzPhiB⟩ := hWfCTr.2 0 phi hg0
      have hRatPhiNe : khFracToRat phi ≠ 0 := by
        intro h0
        have hTrue : khFracIsZero phi = true := (hFracZeroIff phi hWfPhi).mpr h0
        rw [hNzPhiB] at hTrue
        cases hTrue
      have hLaneEq : (khLaneS16 pk 0 : ℚ) = 4 * khFracToRat phi := by linarith
      have hLaneNe : khLaneS16 pk 0 ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hLaneEq
        exact hRatPhiNe (by linarith)
      have hMemPhi : (0, phi) ∈ lc := by
        rw [hLcEq]
        exact ((hToList cTr hCanCTr).2 0 phi).mpr hg0
      have hFindPhi : lc.find? (fun p => Nat.beq p.1 0) = some (0, phi) := by
        obtain ⟨fOpt, hF⟩ : ∃ fOpt, lc.find? (fun p => Nat.beq p.1 0) = fOpt := ⟨_, rfl⟩
        rcases fOpt with _ | ⟨m0, phi0⟩
        · exfalso
          exact (List.find?_eq_none.mp hF) (0, phi) hMemPhi rfl
        · have hm0_beq : Nat.beq m0 0 = true :=
            List.find?_some (p := fun p : ℕ × KhFrac => Nat.beq p.1 0) hF
          have hm0 : m0 = 0 := Nat.beq_eq.mp hm0_beq
          subst hm0
          have hMem0 : (0, phi0) ∈ khTrieToList cTr := by
            rw [← hLcEq]
            exact List.mem_of_find?_eq_some hF
          have hGet0 : khTrieGet cTr 0 = some phi0 :=
            ((hToList cTr hCanCTr).2 0 phi0).mp hMem0
          rw [hg0] at hGet0
          injection hGet0 with hEqPhi
          subst hEqPhi
          exact hF
      exact ⟨phi, hRedPhi, hLaneNe, hLaneEq, hFindPhi⟩

  intro oH oH1 nMs sTrieOrder mVec idHVec idH1Vec fuel candS
    aliveSMask aliveTMask rowNeMask hasPivMask rowDeg colDeg pivRow outPk colMask
    aliveS aliveT outF inT compCache
  unfold KhElimHeaderInv
  obtain ⟨im, hIm⟩ : ∃ im, khInternMatchings oH oH1 = im := ⟨_, rfl⟩
  rcases im with ⟨ms, idL1, idL2⟩
  rw [hIm]
  dsimp only
  set nS := oH.length
  set nT := oH1.length
  set mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
  set idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
  set idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
  intro hHdr hCoup
  rcases hHdr with ⟨hnS_le, _, _, _, hsTrieOrd, _, hIdHSpec, hIdH1Spec⟩
  rcases hCoup with
    ⟨_, _, _, _, hCan2OutF, hCan2InT, hAliveSLt, _, hRowNeLt, _,
     hBitAliveS, _, hInEqOut, hOutWf, hRowSpec, hColSpec⟩

  
  have hRowNeIff : ∀ s : ℕ, rowNeMask.testBit s = (khTrieGet outF s).isSome := by
    intro s
    rw [Bool.eq_iff_iff]
    have hSubOut := h_sub2 outF s hCan2OutF
    by_cases hs : s < nS
    · obtain ⟨hCanPk, _, hOutPkIff, _, _, hRowNeBit, _⟩ := hRowSpec s hs
      rw [hRowNeBit, h_not_nil_iff _ hCanPk, hSubOut.2.2]
      constructor
      · rintro ⟨t, pk, hPk⟩
        exact ⟨t, khUnpackLcQ4 pk, ((hOutPkIff t).1 pk hPk).2.2.2⟩
      · rintro ⟨t, lc, hLc⟩
        obtain ⟨pk, hPk, _⟩ := (hOutPkIff t).2 lc hLc
        exact ⟨t, pk, hPk⟩
    · constructor
      · intro hTb
        have hPow : 2 ^ nS ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        have hF : rowNeMask.testBit s = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hRowNeLt hPow)
        rw [hF] at hTb
        cases hTb
      · intro hSome
        obtain ⟨t, lc, hLc⟩ := hSubOut.2.2.mp hSome
        exact absurd (hOutWf s t lc hLc).1 hs

  set cands_v3 :=
    match candS.isEmpty with
    | true => sTrieOrder.filter (fun s => Nat.beq (Nat.land (Nat.shiftRight rowNeMask s) 1) 1)
    | false => candS

  have hB1 : cands_v3 = (if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS) := by
    dsimp only [cands_v3]
    cases hEmp : candS.isEmpty
    · rfl
    · simp only [↓reduceIte]
      obtain ⟨hCanFullS, hSomeFullS⟩ := h_range_trie nS
      have hPredEq :
          (fun s => Nat.beq (Nat.land (Nat.shiftRight rowNeMask s) 1) 1) =
            (fun s => (khTrieGet outF s).isSome) := by
        funext s
        rw [h_beq_bit rowNeMask s, hRowNeIff s]
      rw [hsTrieOrd, hPredEq]
      symm
      apply hSubFilter outF _ hCan2OutF.1 hCanFullS
      intro s hOutSome
      obtain ⟨t, lc, hLc⟩ := (h_sub2 outF s hCan2OutF).2.2.mp hOutSome
      exact hSomeFullS s (hOutWf s t lc hLc).1

  
  have h_row_bridge : ∀ s : ℕ, s < nS →
      khVec4096Get rowDeg s = (khTrieToList ((khTrieGet outF s).getD .empty)).length ∧
      (khTrieToList (khVec4096Get outPk s)).map (fun p => (p.1, khUnpackLcQ4 p.2)) =
        khTrieToList ((khTrieGet outF s).getD .empty) := by
    intro s hs
    obtain ⟨hCanPk, _, hOutPkIff, _, hRowDegEq, _, _⟩ := hRowSpec s hs
    obtain ⟨hCanRef, hGetRef, _⟩ := h_sub2 outF s hCan2OutF
    have hSupp : ∀ t : ℕ,
        (khTrieGet (khVec4096Get outPk s) t).isSome =
          (khTrieGet ((khTrieGet outF s).getD .empty) t).isSome := by
      intro t
      rw [Bool.eq_iff_iff, hGetRef t]
      constructor
      · intro hS
        obtain ⟨pk, hPk⟩ := Option.isSome_iff_exists.mp hS
        rw [((hOutPkIff t).1 pk hPk).2.2.2]
        rfl
      · intro hS
        obtain ⟨lc, hLc⟩ := Option.isSome_iff_exists.mp hS
        obtain ⟨pk, hPk, _⟩ := (hOutPkIff t).2 lc hLc
        rw [hPk]
        rfl
    have hMapCl := hTrieMap (khVec4096Get outPk s) ((khTrieGet outF s).getD .empty)
      hCanPk hCanRef hSupp
    refine ⟨hRowDegEq.trans hMapCl.2.1, hMapCl.2.2 khUnpackLcQ4 ?_⟩
    intro t pk hPk
    rw [hGetRef t]
    exact ((hOutPkIff t).1 pk hPk).2.2.2

  let PickBestRel (bV3 : Option (ℕ × ℕ × ℕ × ℤ)) (bRef : Option (ℕ × ℕ × ℕ × KhFrac)) : Prop :=
    match bV3, bRef with
    | none, none => True
    | some (c, s, t, pf4), some (c', s', t', phi) =>
        c' = c ∧ s' = s ∧ t' = t ∧
        s < nS ∧ t < nT ∧
        (khTrieGet aliveS s).getD false = true ∧
        (khTrieGet aliveT t).getD false = true ∧
        IsReducedPosFrac phi ∧
        pf4 ≠ 0 ∧
        (pf4 : ℚ) = 4 * khFracToRat phi
    | _, _ => False

  let stepV3 (s : ℕ) (bAcc : Option (ℕ × ℕ × ℕ × ℤ)) (p : ℕ × ℤ) :
      Option (ℕ × ℕ × ℕ × ℤ) :=
    match p with
    | (t, pf4) =>
        let colLen := khVec4096Get colDeg t
        let cost := Nat.mul (khVec4096Get rowDeg s) colLen
        match bAcc with
        | none => some (cost, s, t, pf4)
        | some (cOld, _, _, _) =>
            match Nat.ble (Nat.add cost 1) cOld with
            | true => some (cost, s, t, pf4)
            | false => bAcc

  let stepRef (s degS midS : ℕ) (qS : ℤ) :
      Option (ℕ × ℕ × ℕ × KhFrac) → (ℕ × KhCobLinComb) →
      Option (ℕ × ℕ × ℕ × KhFrac) :=
    fun bAcc (t, lc) =>
      let (midT, qT) := (khTrieGet idH1 t).getD (1, 0)
      if Nat.beq midS midT && khIntEq qS qT then
        match lc.find? (fun p => Nat.beq p.1 0) with
        | some (_, phi) =>
            let colLen := (khTrieToList ((khTrieGet inT t).getD .empty)).length
            let cost := degS * colLen
            match bAcc with
            | none => some (cost, s, t, phi)
            | some (cOld, _, _, _) =>
                if Nat.blt cost cOld then some (cost, s, t, phi) else bAcc
        | none => bAcc
      else bAcc

  have h_row_fold : ∀ (s midS : ℕ) (qS : ℤ),
      s < nS →
      (khTrieGet aliveS s).getD false = true →
      (khTrieGet idH s).getD (0, 0) = (midS, qS) →
      let row := khTrieToList ((khTrieGet outF s).getD .empty)
      PickBestRel
        ((khTrieToList (khVec4096Get pivRow s)).foldl (stepV3 s) none)
        (row.foldl (stepRef s row.length midS qS) none) := by
    intro s midS qS hs_lt hAliveS_s hIdSPair
    dsimp only
    obtain ⟨_, hCanPiv, hOutPkIff, hPivIff, _, _, _⟩ := hRowSpec s hs_lt
    obtain ⟨hCanRef, hGetRef, _⟩ := h_sub2 outF s hCan2OutF
    let rPiv := khVec4096Get pivRow s
    let rRef := (khTrieGet outF s).getD .empty
    let prList := khTrieToList rPiv
    let row := khTrieToList rRef
    let stepV3Key (bAcc : Option (ℕ × ℕ × ℕ × ℤ)) (t : ℕ) : Option (ℕ × ℕ × ℕ × ℤ) :=
      match khTrieGet rPiv t with
      | some pf4 => stepV3 s bAcc (t, pf4)
      | none => bAcc
    have hPivSubKeys :
        prList.map Prod.fst = (row.map Prod.fst).filter (fun t => (khTrieGet rPiv t).isSome) := by
      apply hSubFilter rPiv rRef hCanPiv hCanRef
      intro t hSomePiv
      obtain ⟨pf4, hPf4⟩ := Option.isSome_iff_exists.mp hSomePiv
      obtain ⟨pk, hPk, _, _, _⟩ := (hPivIff t pf4).mp hPf4
      rw [hGetRef t, ((hOutPkIff t).1 pk hPk).2.2.2]
      rfl
    have hFoldAlign :
        prList.foldl (stepV3 s) none =
          row.foldl (fun bAcc p => stepV3Key bAcc p.1) none := by
      have h1 : prList.foldl (stepV3 s) none =
          prList.foldl (fun bAcc p => stepV3Key bAcc p.1) none := by
        apply h_foldl_congr_mem
        rintro ⟨t, pf4⟩ hp bAcc
        have hg : khTrieGet rPiv t = some pf4 := ((hToList rPiv hCanPiv).2 t pf4).mp hp
        dsimp only [stepV3Key]
        rw [hg]
      have hIte :
          (fun (bAcc : Option (ℕ × ℕ × ℕ × ℤ)) (t : ℕ) =>
            if (khTrieGet rPiv t).isSome = true then stepV3Key bAcc t else bAcc) = stepV3Key := by
        funext bAcc t
        dsimp only [stepV3Key]
        cases khTrieGet rPiv t <;> simp
      calc
        prList.foldl (stepV3 s) none
          = prList.foldl (fun bAcc p => stepV3Key bAcc p.1) none := h1
        _ = (prList.map Prod.fst).foldl stepV3Key none :=
              (List.foldl_map (f := Prod.fst) (g := stepV3Key) (l := prList) (init := none)).symm
        _ = ((row.map Prod.fst).filter (fun t => (khTrieGet rPiv t).isSome)).foldl stepV3Key none := by
              rw [hPivSubKeys]
        _ = (row.map Prod.fst).foldl (fun bAcc t =>
              if (khTrieGet rPiv t).isSome = true then stepV3Key bAcc t else bAcc) none :=
              List.foldl_filter
        _ = (row.map Prod.fst).foldl stepV3Key none := by rw [hIte]
        _ = row.foldl (fun bAcc p => stepV3Key bAcc p.1) none := List.foldl_map
    change PickBestRel (prList.foldl (stepV3 s) none) (row.foldl (stepRef s row.length midS qS) none)
    rw [hFoldAlign]
    have h_walk : ∀ (xs : List (ℕ × KhCobLinComb))
        (bV3 : Option (ℕ × ℕ × ℕ × ℤ))
        (bRef : Option (ℕ × ℕ × ℕ × KhFrac)),
        (∀ p ∈ xs, p ∈ row) →
        PickBestRel bV3 bRef →
        PickBestRel (xs.foldl (fun bAcc p => stepV3Key bAcc p.1) bV3)
          (xs.foldl (stepRef s row.length midS qS) bRef) := by
      intro xs
      induction xs with
      | nil =>
          intro bV3 bRef _ hRel
          exact hRel
      | cons p xs ih =>
          rcases p with ⟨t, lc⟩
          intro bV3 bRef hSub hRel
          simp only [List.foldl_cons]
          apply ih _ _ (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
          have hMemRow : (t, lc) ∈ row := hSub (t, lc) List.mem_cons_self
          have hGetRefT : khTrieGet rRef t = some lc := ((hToList rRef hCanRef).2 t lc).mp hMemRow
          have hOutST : khTrieGet2 outF s t = some lc := by
            rw [← hGetRef t]
            exact hGetRefT
          obtain ⟨_, ht_lt, _, hAliveT_t, hCanLc⟩ := hOutWf s t lc hOutST
          obtain ⟨pk, hPkST, hUnpPk⟩ := (hOutPkIff t).2 lc hOutST
          obtain ⟨_, hValidPk, _, _⟩ := (hOutPkIff t).1 pk hPkST
          obtain ⟨idTPair, hIdTPair⟩ : ∃ p, (khTrieGet idH1 t).getD (1, 0) = p := ⟨_, rfl⟩
          rcases idTPair with ⟨midT, qT⟩
          have hIdB_iff : (Nat.beq midS midT && khIntEq qS qT) = true ↔
              khVec4096Get idHVec s = khVec4096Get idH1Vec t := by
            rw [(hIdHSpec s hs_lt).1, hIdSPair, (hIdH1Spec t ht_lt).1, hIdTPair]
            rw [Bool.and_eq_true, Nat.beq_eq, hIntEq, Prod.mk.injEq]
          obtain ⟨pOpt, hPivGet⟩ : ∃ pOpt, khTrieGet rPiv t = pOpt := ⟨_, rfl⟩
          rcases pOpt with _ | pf4
          · have hV3Step : stepV3Key bV3 t = bV3 := by
              dsimp only [stepV3Key]
              rw [hPivGet]
            rw [hV3Step]
            dsimp only [stepRef]
            rw [hIdTPair]
            dsimp only
            cases hIdB : (Nat.beq midS midT && khIntEq qS qT)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hRel
            · simp only [↓reduceIte]
              have hIdEq : khVec4096Get idHVec s = khVec4096Get idH1Vec t :=
                hIdB_iff.mp hIdB
              rcases h_find0_lane0 pk lc hValidPk hCanLc hUnpPk with ⟨_, hFindNone⟩ | ⟨_, _, hLaneNe, _, _⟩
              · rw [hFindNone]
                exact hRel
              · exfalso
                have hSomePiv : khTrieGet rPiv t = some (khLaneS16 pk 0) :=
                  (hPivIff t (khLaneS16 pk 0)).mpr ⟨pk, hPkST, hIdEq, rfl, hLaneNe⟩
                rw [hPivGet] at hSomePiv
                cases hSomePiv
          · have hV3Step : stepV3Key bV3 t = stepV3 s bV3 (t, pf4) := by
              dsimp only [stepV3Key]
              rw [hPivGet]
            rw [hV3Step]
            obtain ⟨pk', hPkST', hIdEq, hPf4Lane, hPf4Ne⟩ := (hPivIff t pf4).mp hPivGet
            have hPkEq : pk' = pk := by
              rw [hPkST] at hPkST'
              exact Option.some.inj hPkST'.symm
            subst pk'
            have hIdB : (Nat.beq midS midT && khIntEq qS qT) = true := hIdB_iff.mpr hIdEq
            rcases h_find0_lane0 pk lc hValidPk hCanLc hUnpPk with
              ⟨hLane0, _⟩ | ⟨phi, hRedPhi, _, hLaneRat, hFindSome⟩
            · exfalso
              exact hPf4Ne (hPf4Lane.trans hLane0)
            · have hPf4Rat : (pf4 : ℚ) = 4 * khFracToRat phi := by
                rw [hPf4Lane]
                exact hLaneRat
              have hDegSEq : khVec4096Get rowDeg s = row.length := (h_row_bridge s hs_lt).1
              have hColDegEq :
                  khVec4096Get colDeg t = (khTrieToList ((khTrieGet inT t).getD .empty)).length :=
                (hColSpec t ht_lt).2.2
              dsimp only [stepV3, stepRef]
              rw [hIdTPair]
              dsimp only
              rw [hIdB, hFindSome, hDegSEq, hColDegEq]
              simp only [↓reduceIte]
              rcases bV3 with _ | ⟨cOld, sOld, tOld, pfOld⟩ <;>
                rcases bRef with _ | ⟨cOld', sOld', tOld', phiOld⟩
              · exact ⟨rfl, rfl, rfl, hs_lt, ht_lt, hAliveS_s, hAliveT_t, hRedPhi, hPf4Ne, hPf4Rat⟩
              · cases hRel
              · cases hRel
              · have hcEq : cOld' = cOld := hRel.1
                subst cOld'
                dsimp only
                rw [h_blt_eq_ble_succ]
                cases Nat.blt (row.length * (khTrieToList ((khTrieGet inT t).getD .empty)).length) cOld
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hRel
                · simp only [↓reduceIte]
                  exact ⟨rfl, rfl, rfl, hs_lt, ht_lt, hAliveS_s, hAliveT_t, hRedPhi, hPf4Ne, hPf4Rat⟩
    exact h_walk row none none (fun _ h => h) trivial

  
  have h_pick_lockstep : ∀ (cs : List ℕ)
      (bestV3 : Option (ℕ × ℕ × ℕ × ℤ))
      (bestRef : Option (ℕ × ℕ × ℕ × KhFrac))
      (rem : List ℕ),
      PickBestRel bestV3 bestRef →
      let resV3 := khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow cs bestV3 rem
      let resRef := khElimLoopFast5.pickFrom idH idH1 aliveS outF inT cs bestRef rem
      resV3.2 = resRef.2 ∧ PickBestRel resV3.1 resRef.1 := by
    intro cs
    induction cs with
    | nil =>
        intro bestV3 bestRef rem hBestRel
        dsimp only [khPickFromFastV3, khElimLoopFast5.pickFrom]
        exact ⟨rfl, hBestRel⟩
    | cons s rest ih =>
        intro bestV3 bestRef rem hBestRel
        dsimp only
        unfold khPickFromFastV3 khElimLoopFast5.pickFrom
        have hLandTb : (Nat.land aliveSMask hasPivMask).testBit s =
            (aliveSMask.testBit s && hasPivMask.testBit s) :=
          Nat.testBit_and aliveSMask hasPivMask s
        rw [h_beq_bit (Nat.land aliveSMask hasPivMask) s, hLandTb, hBitAliveS s]
        obtain ⟨aB, hAliveB⟩ : ∃ aB, (khTrieGet aliveS s).getD false = aB := ⟨_, rfl⟩
        rw [hAliveB]
        rcases aB with _ | _
        · dsimp only [Bool.false_and, Bool.not_false]
          exact ih bestV3 bestRef rem hBestRel
        · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hs_lt : s < nS := by
            by_contra hge
            have hPow : 2 ^ nS ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
            have hFalse : aliveSMask.testBit s = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hAliveSLt hPow)
            rw [hBitAliveS s, hAliveB] at hFalse
            cases hFalse
          obtain ⟨idSPair, hIdSPair⟩ : ∃ p, (khTrieGet idH s).getD (0, 0) = p := ⟨_, rfl⟩
          rcases idSPair with ⟨midS, qS⟩
          rw [hIdSPair]
          dsimp only
          have hRowFold := h_row_fold s midS qS hs_lt hAliveB hIdSPair
          dsimp only at hRowFold
          set rbV3 := (khTrieToList (khVec4096Get pivRow s)).foldl (stepV3 s) none with hRbV3Def
          set rbRef :=
            (khTrieToList ((khTrieGet outF s).getD .empty)).foldl
              (stepRef s (khTrieToList ((khTrieGet outF s).getD .empty)).length midS qS) none with hRbRefDef
          obtain ⟨pB, hPivB⟩ : ∃ pB, hasPivMask.testBit s = pB := ⟨_, rfl⟩
          rw [hPivB]
          rcases pB with _ | _
          · dsimp only
            obtain ⟨_, hCanPiv, _, _, _, _, hHasPivBit⟩ := hRowSpec s hs_lt
            rw [hPivB, hIsNil _ hCanPiv] at hHasPivBit
            have hEmpT : khTrieIsEmpty (khVec4096Get pivRow s) = true := by
              cases hE : khTrieIsEmpty (khVec4096Get pivRow s)
              · rw [hE] at hHasPivBit; cases hHasPivBit
              · rfl
            have hPivEmp : khVec4096Get pivRow s = .empty := (hIsEmptyIff _ hCanPiv).mp hEmpT
            have hRbV3None : rbV3 = none := by
              rw [hRbV3Def, hPivEmp]
              rfl
            rw [hRbV3None] at hRowFold
            revert hBestRel
            change PickBestRel bestV3 bestRef →
              (let resV3 := khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow rest bestV3 rem
               let resRef := match rbRef with
                 | none => khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest bestRef rem
                 | some (cost, _, t, phi) =>
                     if Nat.ble cost 1 then (some (cost, s, t, phi), rest ++ rem)
                     else
                       match bestRef with
                       | none => khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest rbRef (s :: rem)
                       | some (cBest, _, _, _) =>
                           if Nat.blt cost cBest then khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest rbRef (s :: rem)
                           else khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest bestRef (s :: rem)
               resV3.2 = resRef.2 ∧ PickBestRel resV3.1 resRef.1)
            intro hBestRel
            rcases rbRef with _ | _
            · exact ih bestV3 bestRef rem hBestRel
            · cases hRowFold
          · dsimp only
            revert hBestRel
            change PickBestRel bestV3 bestRef →
              (let resV3 := match rbV3 with
                 | none => khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow rest bestV3 rem
                 | some (cost, _, t, pf4) =>
                     match Nat.ble cost 1 with
                     | true => (some (cost, s, t, pf4), rest ++ rem)
                     | false =>
                         match bestV3 with
                         | none => khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow rest rbV3 (s :: rem)
                         | some (cBest, _, _, _) =>
                             match Nat.ble (Nat.add cost 1) cBest with
                             | true => khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow rest rbV3 (s :: rem)
                             | false => khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow rest bestV3 (s :: rem)
               let resRef := match rbRef with
                 | none => khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest bestRef rem
                 | some (cost, _, t, phi) =>
                     if Nat.ble cost 1 then (some (cost, s, t, phi), rest ++ rem)
                     else
                       match bestRef with
                       | none => khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest rbRef (s :: rem)
                       | some (cBest, _, _, _) =>
                           if Nat.blt cost cBest then khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest rbRef (s :: rem)
                           else khElimLoopFast5.pickFrom idH idH1 aliveS outF inT rest bestRef (s :: rem)
               resV3.2 = resRef.2 ∧ PickBestRel resV3.1 resRef.1)
            intro hBestRel
            rcases rbV3 with _ | ⟨cost, s1, t, pf4⟩ <;>
              rcases rbRef with _ | ⟨cost', s1', t', phi⟩
            · exact ih bestV3 bestRef rem hBestRel
            · cases hRowFold
            · cases hRowFold
            · obtain ⟨hcEq, hs1Eq, htEq, hs1_lt, ht_lt, hAliveS_s1, hAliveT_t, hRedPhi, hPf4Ne, hPf4Rat⟩ := hRowFold
              subst cost'; subst s1'; subst t'
              have hRowFold' : PickBestRel (some (cost, s1, t, pf4)) (some (cost, s1, t, phi)) :=
                ⟨rfl, rfl, rfl, hs1_lt, ht_lt, hAliveS_s1, hAliveT_t, hRedPhi, hPf4Ne, hPf4Rat⟩
              dsimp only
              cases Nat.ble cost 1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rcases bestV3 with _ | ⟨cBest, sB, tB, pfB⟩ <;>
                  rcases bestRef with _ | ⟨cBest', sB', tB', phiB⟩
                · exact ih _ _ (s :: rem) hRowFold'
                · cases hBestRel
                · cases hBestRel
                · have hcBEq : cBest' = cBest := hBestRel.1
                  subst cBest'
                  dsimp only
                  rw [h_blt_eq_ble_succ cost cBest]
                  cases Nat.blt cost cBest
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih _ _ (s :: rem) hBestRel
                  · simp only [↓reduceIte]
                    exact ih _ _ (s :: rem) hRowFold'
              · simp only [↓reduceIte]
                exact ⟨trivial, rfl, rfl, rfl, hs_lt, ht_lt, hAliveB, hAliveT_t, hRedPhi, hPf4Ne, hPf4Rat⟩

  have hPickInit := h_pick_lockstep cands_v3 none none [] trivial
  dsimp only at hPickInit

  
  refine ⟨hB1, ?_, ?_⟩
  · 
    intro rem_v3 hPickV3
    obtain ⟨hRemEq, hBestRel0⟩ := hPickInit
    change khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow cands_v3 none [] =
      (none, rem_v3) at hPickV3
    rw [hPickV3] at hRemEq hBestRel0
    dsimp only at hRemEq hBestRel0
    set refRes := khElimLoopFast5.pickFrom idH idH1 aliveS outF inT cands_v3 none [] with hRefResDef
    rcases refRes with ⟨pivOpt_ref, nextCands_ref⟩
    rcases pivOpt_ref with _ | _
    · have hPickRefEq :
          khElimLoopFast5.pickFrom idH idH1 aliveS outF inT
            (if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS) none [] =
            (none, nextCands_ref) := by
        rw [← hB1, ← hRefResDef]
      conv_lhs => unfold khElimLoopFast5
      dsimp only
      rw [hPickRefEq]
    · cases hBestRel0
  · 
    intro cost s0 t0 pf4 nextCands hPickV3
    obtain ⟨hRemEq, hBestRel0⟩ := hPickInit
    change khPickFromFastV3 (Nat.land aliveSMask hasPivMask) rowDeg colDeg pivRow cands_v3 none [] =
      (some (cost, s0, t0, pf4), nextCands) at hPickV3
    rw [hPickV3] at hRemEq hBestRel0
    dsimp only at hRemEq hBestRel0
    set refRes := khElimLoopFast5.pickFrom idH idH1 aliveS outF inT cands_v3 none [] with hRefResDef
    rcases refRes with ⟨pivOpt_ref, nextCands_ref⟩
    dsimp only at hRemEq hBestRel0
    rcases pivOpt_ref with _ | ⟨cost', s0', t0', phi⟩
    · cases hBestRel0
    · obtain ⟨hcEq, hs0Eq, ht0Eq, hs0_lt, ht0_lt, hAliveS0, hAliveT0, hRedPhi, hPf4Ne, hPf4Rat⟩ := hBestRel0
      subst cost'; subst s0'; subst t0'; subst nextCands_ref
      have hPickRefEq :
          khElimLoopFast5.pickFrom idH idH1 aliveS outF inT
            (if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS) none [] =
            (some (cost, s0, t0, phi), nextCands) := by
        rw [← hB1, ← hRefResDef]
      have hLoopStep :
          khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
            khElimLoopFast5 mTable idH idH1 fuel
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).1
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).2.1
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).2.2.1
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).2.2.2.1
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).2.2.2.2.1
              (khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache).2.2.2.2.2 := by
        have hUnf :
            khElimLoopFast5 mTable idH idH1 (fuel + 1) candS aliveS aliveT outF inT compCache =
              (let (touchedS, aliveS', aliveT', outF3, inT3, compCache') :=
                 khRefPivotStep mTable idH idH1 s0 t0 phi nextCands aliveS aliveT outF inT compCache
               khElimLoopFast5 mTable idH idH1 fuel touchedS aliveS' aliveT' outF3 inT3 compCache') := by
          conv_lhs => unfold khElimLoopFast5
          dsimp only
          rw [hPickRefEq]
          rfl
        rw [hUnf]
      obtain ⟨hCmLt0, hCmBit0, _⟩ := hColSpec t0 ht0_lt
      have hPopLe0 :
          ((List.range nS).filter (fun j => (khVec4096Get colMask t0).testBit j)).length ≤ nS := by
        calc
          ((List.range nS).filter (fun j => (khVec4096Get colMask t0).testBit j)).length
            ≤ (List.range nS).length := List.length_filter_le _ _
          _ = nS := List.length_range
      have hColExtr := h_extract_col nS hnS_le outPk t0 nS (khVec4096Get colMask t0) .empty
        hCmLt0 hPopLe0 hCanEmpty
        (fun j hj => by
          rw [hCmBit0 j] at hj
          exact ((Bool.and_eq_true _ _).mp hj).2)
        (fun j hj => by
          change none = _
          by_cases hjn : j < nS
          · simp only [hjn, ↓reduceIte]
            rw [hCmBit0 j, decide_eq_true hjn, Bool.true_and] at hj
            cases hg : khTrieGet (khVec4096Get outPk j) t0
            · rfl
            · rw [hg] at hj; cases hj
          · simp only [hjn, ↓reduceIte])
      dsimp only at hColExtr
      obtain ⟨hCanColT0, hGetColT0⟩ := hColExtr
      set colT0Trie := khExtractColMaskTrie nS (khVec4096Get colMask t0) outPk t0 .empty
      obtain ⟨hCanInT0, hGetInT0, _⟩ := h_sub2 inT t0 hCan2InT
      have hColSupp : ∀ s : ℕ,
          (khTrieGet colT0Trie s).isSome =
            (khTrieGet ((khTrieGet inT t0).getD .empty) s).isSome := by
        intro s
        rw [hGetColT0 s, hGetInT0 s, hInEqOut s t0, Bool.eq_iff_iff]
        by_cases hs : s < nS
        · simp only [hs, ↓reduceIte]
          obtain ⟨_, _, hOutPkIff, _, _, _, _⟩ := hRowSpec s hs
          constructor
          · intro hS
            obtain ⟨pk, hPk⟩ := Option.isSome_iff_exists.mp hS
            rw [((hOutPkIff t0).1 pk hPk).2.2.2]
            rfl
          · intro hS
            obtain ⟨lc, hLc⟩ := Option.isSome_iff_exists.mp hS
            obtain ⟨pk, hPk, _⟩ := (hOutPkIff t0).2 lc hLc
            rw [hPk]
            rfl
        · simp only [hs, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro hS
            obtain ⟨lc, hLc⟩ := Option.isSome_iff_exists.mp hS
            exact absurd (hOutWf s t0 lc hLc).1 hs
      have hColMapEq :
          (khTrieToList colT0Trie).map (fun p => (p.1, khUnpackLcQ4 p.2)) =
            khTrieToList ((khTrieGet inT t0).getD .empty) := by
        apply (hTrieMap colT0Trie ((khTrieGet inT t0).getD .empty) hCanColT0 hCanInT0 hColSupp).2.2
        intro s pk hPk
        rw [hGetColT0 s] at hPk
        by_cases hs : s < nS
        · simp only [hs, ↓reduceIte] at hPk
          rw [hGetInT0 s, hInEqOut s t0]
          exact (((hRowSpec s hs).2.2.1 t0).1 pk hPk).2.2.2
        · simp only [hs, ↓reduceIte] at hPk
          cases hPk
      exact ⟨hs0_lt, ht0_lt, hAliveS0, hAliveT0, hPf4Ne,
        phi, hRedPhi, hPf4Rat, hLoopStep,
        hCanColT0, hGetColT0, (h_row_bridge s0 hs0_lt).2, hColMapEq⟩


theorem kh_elim_q4_schur_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec → KhElimTrieAndSetupSpec →
      KhElimQ4SchurSpec :=
by
  intro hTF hData _hPrim hTrie
  rcases hTF with ⟨hCanEmpty, hCanSet, _, hCan2Set, hGetSet, hGetSet2, _, hGetSet5, _, _, hToList,
    _, _, _, hIntNonneg, _, _, _, _, _, _, _, _, hFracIsZero, hRatZero, _, _, _, _, hFracMul,
    _, _, hEvalTrie, _, hAddNatItemsTrie⟩
  rcases hData with ⟨_, hRNat, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hValidZero, hZeroEqWord, hZeroLane, hWordOfValid, hWordU16, hWordS16,
    _, hUnpackLc, hExtractLanes, hDivNegPf4⟩
  have hRefUpdSpec := hTrie.2.2.1

  have hWfOfRed : ∀ (v : KhFrac), IsReducedPosFrac v → IsWfFrac v ∧ khFracIsZero v = false := by
    intro v hv
    refine ⟨hv.2.1, ?_⟩
    unfold khFracIsZero
    cases h : Nat.beq v.2.1 0
    · rfl
    · have hv0 := Nat.beq_eq.mp h
      have hv1 := hv.1
      omega

  have hUnpackMemSpec : ∀ (pk : ℕ), IsValidQ4Word pk →
      ∀ m v, (m, v) ∈ khUnpackLcQ4 pk →
        IsWfFrac v ∧ m < 64 ∧ (m, khLaneS16 pk m) ∈ khExtractLanes pk ∧
        (khLaneS16 pk m : ℚ) = 4 * khFracToRat v := by
    intro pk hValid m v hMem
    have hUnp := hUnpackLc pk hValid
    have hNeZero : pk ≠ khZeroLc64 := by
      intro hEqZ
      rw [hUnp.1.mp hEqZ] at hMem
      cases hMem
    obtain ⟨_, tr, hCanTr, hRedTr, hEqList⟩ := hUnp.2.2.2.1 hNeZero
    have hWfTr : IsWfFracTrie tr := ⟨hCanTr, fun k w hkw => hWfOfRed w (hRedTr k w hkw)⟩
    rw [hEqList] at hMem
    have hGetM : khTrieGet tr m = some v := ((hToList tr hCanTr).2 m v).mp hMem
    obtain ⟨hWfV, hNzV⟩ := hWfOfRed v (hRedTr m v hGetM)
    have hEvalM : evalCobLc (khUnpackLcQ4 pk) m = khFracToRat v := by
      rw [hEqList, hEvalTrie tr hWfTr m, hGetM]
      rfl
    have hScale : (khLaneS16 pk m : ℚ) = 4 * khFracToRat v := by
      have hL := hUnp.2.2.1 m
      rw [hEvalM] at hL
      linarith
    have hRatNe : khFracToRat v ≠ 0 := by
      intro h0
      have hTrue := (hFracIsZero v hWfV).mpr h0
      rw [hNzV] at hTrue
      cases hTrue
    have hLaneNe : khLaneS16 pk m ≠ 0 := by
      intro h0
      apply hRatNe
      have : (0 : ℚ) = 4 * khFracToRat v := by
        simpa [h0] using hScale
      linarith
    have hm64 : m < 64 := by
      by_contra hge
      apply hLaneNe
      unfold khLaneS16
      simp [hge]
    have hMemLanes : (m, khLaneS16 pk m) ∈ khExtractLanes pk :=
      ((hExtractLanes pk hValid).2 m (khLaneS16 pk m)).mpr ⟨hm64, hLaneNe, rfl⟩
    exact ⟨hWfV, hm64, hMemLanes, hScale⟩

  unfold KhElimQ4SchurSpec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩

  
  · intro pk hValid m v hMem
    exact (hUnpackMemSpec pk hValid m v hMem).2

  
  · have hInsPerm : ∀ (mid0 pk0 t0 : ℕ) (ug : List (ℕ × ℕ × List ℕ)),
        ((khInsertGammaGroup mid0 pk0 t0 ug).flatMap (fun g => g.2.2)).Perm
          (t0 :: ug.flatMap (fun g => g.2.2)) := by
      intro mid0 pk0 t0 ug
      induction ug with
      | nil => exact List.Perm.refl _
      | cons g rest ih =>
          rcases g with ⟨m, pk, ts⟩
          unfold khInsertGammaGroup
          cases Nat.beq mid0 m && Nat.beq pk0 pk
          · dsimp only [List.flatMap_cons]
            exact (ih.append_left ts).trans List.perm_middle
          · dsimp only [List.flatMap_cons, List.cons_append]
            exact List.Perm.refl _
    have hInsSound : ∀ (mid0 pk0 t0 : ℕ) (ug : List (ℕ × ℕ × List ℕ)) (midT gPk : ℕ) (ts : List ℕ),
        (midT, gPk, ts) ∈ khInsertGammaGroup mid0 pk0 t0 ug →
        (midT, gPk, ts) ∈ ug ∨
        (midT = mid0 ∧ gPk = pk0 ∧ ts = [t0]) ∨
        (∃ ts0, (mid0, pk0, ts0) ∈ ug ∧ midT = mid0 ∧ gPk = pk0 ∧ ts = t0 :: ts0) := by
      intro mid0 pk0 t0 ug
      induction ug with
      | nil =>
          intro midT gPk ts hMem
          simp only [khInsertGammaGroup, List.mem_singleton, Prod.mk.injEq] at hMem
          exact Or.inr (Or.inl hMem)
      | cons g rest ih =>
          rcases g with ⟨m, pk, ts0⟩
          intro midT gPk ts hMem
          unfold khInsertGammaGroup at hMem
          cases hB : (Nat.beq mid0 m && Nat.beq pk0 pk)
          · rw [hB] at hMem
            dsimp only at hMem
            rcases List.mem_cons.mp hMem with hHd | hTl
            · exact Or.inl (List.mem_cons.mpr (Or.inl hHd))
            · rcases ih midT gPk ts hTl with h1 | h2 | ⟨ts1, hMem1, hEqs⟩
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨ts1, List.mem_cons_of_mem _ hMem1, hEqs⟩)
          · rw [hB] at hMem
            dsimp only at hMem
            have ⟨hBm, hBp⟩ := (Bool.and_eq_true _ _).mp hB
            have hmEq : mid0 = m := Nat.beq_eq.mp hBm
            have hpEq : pk0 = pk := Nat.beq_eq.mp hBp
            rcases List.mem_cons.mp hMem with hHd | hTl
            · rcases Prod.mk.inj hHd with ⟨rfl, hHd2⟩
              rcases Prod.mk.inj hHd2 with ⟨rfl, rfl⟩
              subst hmEq; subst hpEq
              exact Or.inr (Or.inr ⟨ts0, List.mem_cons_self, rfl, rfl, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem _ hTl)
    have hInsCompHead : ∀ (mid0 pk0 t0 : ℕ) (ug : List (ℕ × ℕ × List ℕ)),
        ∃ ts, (mid0, pk0, ts) ∈ khInsertGammaGroup mid0 pk0 t0 ug ∧ t0 ∈ ts := by
      intro mid0 pk0 t0 ug
      induction ug with
      | nil => exact ⟨[t0], List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩
      | cons g rest ih =>
          rcases g with ⟨m, pk, ts0⟩
          unfold khInsertGammaGroup
          cases hB : (Nat.beq mid0 m && Nat.beq pk0 pk)
          · obtain ⟨ts, hMem, ht0⟩ := ih
            exact ⟨ts, List.mem_cons_of_mem _ hMem, ht0⟩
          · have ⟨hBm, hBp⟩ := (Bool.and_eq_true _ _).mp hB
            have hmEq : mid0 = m := Nat.beq_eq.mp hBm
            have hpEq : pk0 = pk := Nat.beq_eq.mp hBp
            subst hmEq; subst hpEq
            exact ⟨t0 :: ts0, List.mem_cons_self, List.mem_cons_self⟩
    have hInsCompTail : ∀ (mid0 pk0 t0 : ℕ) (ug : List (ℕ × ℕ × List ℕ)) (m pk : ℕ) (ts0 : List ℕ),
        (m, pk, ts0) ∈ ug →
        ∃ ts, (m, pk, ts) ∈ khInsertGammaGroup mid0 pk0 t0 ug ∧ ∀ x ∈ ts0, x ∈ ts := by
      intro mid0 pk0 t0 ug
      induction ug with
      | nil => intro _ _ _ h; cases h
      | cons g rest ih =>
          rcases g with ⟨m1, pk1, ts1⟩
          intro m pk ts0 hMem
          unfold khInsertGammaGroup
          cases hB : (Nat.beq mid0 m1 && Nat.beq pk0 pk1)
          · rcases List.mem_cons.mp hMem with hHd | hTl
            · rcases Prod.mk.inj hHd with ⟨rfl, hHd2⟩
              rcases Prod.mk.inj hHd2 with ⟨rfl, rfl⟩
              exact ⟨ts0, List.mem_cons_self, fun _ hx => hx⟩
            · obtain ⟨ts, hMem', hSub⟩ := ih m pk ts0 hTl
              exact ⟨ts, List.mem_cons_of_mem _ hMem', hSub⟩
          · rcases List.mem_cons.mp hMem with hHd | hTl
            · rcases Prod.mk.inj hHd with ⟨rfl, hHd2⟩
              rcases Prod.mk.inj hHd2 with ⟨rfl, rfl⟩
              exact ⟨t0 :: ts0, List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
            · exact ⟨ts0, List.mem_cons_of_mem _ hTl, fun _ hx => hx⟩
    intro gammas idH1Vec
    induction gammas using List.reverseRecOn with
    | nil =>
        intro _
        dsimp only [List.foldl_nil, List.flatMap_nil]
        refine ⟨List.nodup_nil, ?_, ?_⟩
        · intro _ _ _ h; cases h
        · intro _ _ h; cases h
    | append_singleton init last ih =>
        rcases last with ⟨t0, pk0⟩
        intro hNd
        rw [List.map_append, List.map_singleton, List.nodup_append] at hNd
        obtain ⟨hNdInit, _, hDisj⟩ := hNd
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hFlatNd, hSoundInit, hCompInit⟩ := ih hNdInit
        dsimp only at hFlatNd hSoundInit hCompInit
        let ugInit := init.foldl (fun acc (t, gPk) =>
          khInsertGammaGroup (khVec4096Get idH1Vec t).1 gPk t acc) []
        let mid0 := (khVec4096Get idH1Vec t0).1
        have ht0NotMem : t0 ∉ ugInit.flatMap (fun g => g.2.2) := by
          intro hInFlat
          rw [List.mem_flatMap] at hInFlat
          rcases hInFlat with ⟨⟨midT, gPk, ts⟩, hGrpMem, ht0InTs⟩
          have ht0InInit : (t0, gPk) ∈ init := ((hSoundInit midT gPk ts hGrpMem).2 t0 ht0InTs).1
          have ht0InFst : t0 ∈ init.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) ht0InInit
          exact hDisj t0 ht0InFst t0 (List.mem_singleton.mpr rfl) rfl
        have hConsNd : (t0 :: ugInit.flatMap (fun g => g.2.2)).Nodup :=
          List.nodup_cons.mpr ⟨ht0NotMem, hFlatNd⟩
        refine ⟨(hInsPerm mid0 pk0 t0 ugInit).nodup_iff.mpr hConsNd, ?_, ?_⟩
        · intro midT gPk ts hGrp
          rcases hInsSound mid0 pk0 t0 ugInit midT gPk ts hGrp with
            hOld | ⟨rfl, rfl, rfl⟩ | ⟨ts0, hOld0, rfl, rfl, rfl⟩
          · obtain ⟨hNeNil, hAll⟩ := hSoundInit midT gPk ts hOld
            exact ⟨hNeNil, fun t ht =>
              ⟨List.mem_append_left _ (hAll t ht).1, (hAll t ht).2⟩⟩
          · refine ⟨List.cons_ne_nil _ _, fun t ht => ?_⟩
            rw [List.mem_singleton.mp ht]
            exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
          · obtain ⟨_, hAll0⟩ := hSoundInit mid0 gPk ts0 hOld0
            refine ⟨List.cons_ne_nil _ _, fun t ht => ?_⟩
            rcases List.mem_cons.mp ht with rfl | htTail
            · exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
            · exact ⟨List.mem_append_left _ (hAll0 t htTail).1, (hAll0 t htTail).2⟩
        · intro t gPk hMem
          rcases List.mem_append.mp hMem with hInInit | hInLast
          · obtain ⟨ts0, hGrp0, htIn0⟩ := hCompInit t gPk hInInit
            obtain ⟨ts, hGrp, hSub⟩ :=
              hInsCompTail mid0 pk0 t0 ugInit (khVec4096Get idH1Vec t).1 gPk ts0 hGrp0
            exact ⟨ts, hGrp, hSub t htIn0⟩
          · rw [List.mem_singleton] at hInLast
            rcases Prod.mk.inj hInLast with ⟨rfl, rfl⟩
            exact hInsCompHead mid0 gPk t ugInit

  
  · have hTestBitHi : ∀ (x b k : ℕ), x < 2 ^ b → b ≤ k → x.testBit k = false := by
      intro x b k hx hbk
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hbk)
    have hTriKBits : ∀ (a b c : ℕ), a < 256 → b < 256 → c < 256 → ∀ i < 8,
        (Nat.lor (Nat.shiftLeft a 16) (Nat.lor (Nat.shiftLeft b 8) c)).testBit (16 + i) = a.testBit i ∧
        (Nat.lor (Nat.shiftLeft a 16) (Nat.lor (Nat.shiftLeft b 8) c)).testBit (8 + i) = b.testBit i ∧
        (Nat.lor (Nat.shiftLeft a 16) (Nat.lor (Nat.shiftLeft b 8) c)).testBit i = c.testBit i := by
      intro a b c ha hb hc i hi
      have ha8 : a < 2 ^ 8 := ha
      have hb8 : b < 2 ^ 8 := hb
      have hc8 : c < 2 ^ 8 := hc
      change (((a <<< 16) ||| ((b <<< 8) ||| c)).testBit (16 + i) = a.testBit i) ∧
             (((a <<< 16) ||| ((b <<< 8) ||| c)).testBit (8 + i) = b.testBit i) ∧
             (((a <<< 16) ||| ((b <<< 8) ||| c)).testBit i = c.testBit i)
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
        have h1 : decide (16 + i ≥ 16) = true := decide_eq_true (by omega)
        have h2 : 16 + i - 16 = i := by omega
        have h3 : decide (16 + i ≥ 8) = true := decide_eq_true (by omega)
        have h4 : 16 + i - 8 = 8 + i := by omega
        rw [h1, h2, h3, h4, hTestBitHi b 8 (8 + i) hb8 (by omega),
            hTestBitHi c 8 (16 + i) hc8 (by omega)]
        simp
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
        have h1 : decide (8 + i ≥ 16) = false := decide_eq_false (by omega)
        have h2 : decide (8 + i ≥ 8) = true := decide_eq_true (by omega)
        have h3 : 8 + i - 8 = i := by omega
        rw [h1, h2, h3, hTestBitHi c 8 (8 + i) hc8 (by omega)]
        simp
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
        have h1 : decide (i ≥ 16) = false := decide_eq_false (by omega)
        have h2 : decide (i ≥ 8) = false := decide_eq_false (by omega)
        rw [h1, h2]
        simp
    have hTriKInj : ∀ (a1 b1 c1 a2 b2 c2 : ℕ),
        a1 < 256 → b1 < 256 → c1 < 256 → a2 < 256 → b2 < 256 → c2 < 256 →
        Nat.lor (Nat.shiftLeft a1 16) (Nat.lor (Nat.shiftLeft b1 8) c1) =
          Nat.lor (Nat.shiftLeft a2 16) (Nat.lor (Nat.shiftLeft b2 8) c2) →
        a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
      intro a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 ha2 hb2 hc2 hEq
      refine ⟨Nat.eq_of_testBit_eq fun i => ?_,
              Nat.eq_of_testBit_eq fun i => ?_,
              Nat.eq_of_testBit_eq fun i => ?_⟩
      · by_cases hi : i < 8
        · rw [← (hTriKBits a1 b1 c1 ha1 hb1 hc1 i hi).1,
              ← (hTriKBits a2 b2 c2 ha2 hb2 hc2 i hi).1, hEq]
        · rw [hTestBitHi a1 8 i ha1 (by omega), hTestBitHi a2 8 i ha2 (by omega)]
      · by_cases hi : i < 8
        · rw [← (hTriKBits a1 b1 c1 ha1 hb1 hc1 i hi).2.1,
              ← (hTriKBits a2 b2 c2 ha2 hb2 hc2 i hi).2.1, hEq]
        · rw [hTestBitHi b1 8 i hb1 (by omega), hTestBitHi b2 8 i hb2 (by omega)]
      · by_cases hi : i < 8
        · rw [← (hTriKBits a1 b1 c1 ha1 hb1 hc1 i hi).2.2,
              ← (hTriKBits a2 b2 c2 ha2 hb2 hc2 i hi).2.2, hEq]
        · rw [hTestBitHi c1 8 i hc1 (by omega), hTestBitHi c2 8 i hc2 (by omega)]
    have hMmKBits : ∀ (x y : ℕ), x < 64 → y < 64 → ∀ i < 6,
        (Nat.lor (Nat.shiftLeft x 6) y).testBit (6 + i) = x.testBit i ∧
        (Nat.lor (Nat.shiftLeft x 6) y).testBit i = y.testBit i := by
      intro x y hx hy i hi
      have hy6 : y < 2 ^ 6 := hy
      change (((x <<< 6) ||| y).testBit (6 + i) = x.testBit i) ∧
             (((x <<< 6) ||| y).testBit i = y.testBit i)
      refine ⟨?_, ?_⟩
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : decide (6 + i ≥ 6) = true := decide_eq_true (by omega)
        have h2 : 6 + i - 6 = i := by omega
        rw [h1, h2, hTestBitHi y 6 (6 + i) hy6 (by omega)]
        simp
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : decide (i ≥ 6) = false := decide_eq_false (by omega)
        rw [h1]
        simp
    have hMmKInj : ∀ (x1 y1 x2 y2 : ℕ),
        x1 < 64 → y1 < 64 → x2 < 64 → y2 < 64 →
        Nat.lor (Nat.shiftLeft x1 6) y1 = Nat.lor (Nat.shiftLeft x2 6) y2 →
        x1 = x2 ∧ y1 = y2 := by
      intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 hEq
      refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
      · by_cases hi : i < 6
        · rw [← (hMmKBits x1 y1 hx1 hy1 i hi).1, ← (hMmKBits x2 y2 hx2 hy2 i hi).1, hEq]
        · rw [hTestBitHi x1 6 i hx1 (by omega), hTestBitHi x2 6 i hx2 (by omega)]
      · by_cases hi : i < 6
        · rw [← (hMmKBits x1 y1 hx1 hy1 i hi).2, ← (hMmKBits x2 y2 hx2 hy2 i hi).2, hEq]
        · rw [hTestBitHi y1 6 i hy1 (by omega), hTestBitHi y2 6 i hy2 (by omega)]
    intro nMs mVec tCache vCache compCache hnMs hCaches
    rcases hCaches with ⟨hCanT, hCanV, hTVal, hVVal, hCVal⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      intro msId hms midPiv hmp mtId hmt
      refine ⟨hCanSet tCache _ _ hCanT, hCanV, ?_, hVVal, hCVal⟩
      dsimp only
      intro msId' hms' midPiv' hmp' mtId' hmt' tp' hGet
      rw [hGetSet] at hGet
      split_ifs at hGet with hKeyEq
      · obtain ⟨rfl, rfl, rfl⟩ := hTriKInj msId' midPiv' mtId' msId midPiv mtId
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hKeyEq
        exact (Option.some.inj hGet).symm
      · exact hTVal msId' hms' midPiv' hmp' mtId' hmt' tp' hGet
    · dsimp only
      intro msId hms midPiv hmp mtId hmt m01 hm01 m12 hm12 wtPair hPack
      refine ⟨hCanT, hCan2Set vCache _ _ _ hCanV, hTVal, ?_, hCVal⟩
      dsimp only
      intro msId' hms' midPiv' hmp' mtId' hmt' m01' hm01' m12' hm12' wtPair' hGet2
      rw [hGetSet2] at hGet2
      split_ifs at hGet2 with hKeysEq
      · obtain ⟨rfl, rfl, rfl⟩ := hTriKInj msId' midPiv' mtId' msId midPiv mtId
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hKeysEq.1
        obtain ⟨rfl, rfl⟩ := hMmKInj m01' m12' m01 m12 hm01' hm12' hm01 hm12 hKeysEq.2
        rw [← Option.some.inj hGet2]
        exact hPack
      · exact hVVal msId' hms' midPiv' hmp' mtId' hmt' m01' hm01' m12' hm12' wtPair' hGet2
    · dsimp only
      intro midS hms m01 midPiv hmp midT hmt m12
      refine ⟨hCanT, hCanV, hTVal, hVVal, ?_⟩
      intro midS' hms' m01' midPiv' hmp' midT' hmt' m12' it' hGet5
      rw [hGetSet5] at hGet5
      split_ifs at hGet5 with hEq5
      · rcases hEq5 with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact (Option.some.inj hGet5).symm
      · exact hCVal midS' hms' m01' midPiv' hmp' midT' hmt' m12' it' hGet5

  
  · let itemSum (xs : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
      ((xs.filter (fun p => Nat.beq p.1 m)).map Prod.snd).sum
    have hItemSumNil : ∀ m, itemSum [] m = 0 := fun _ => rfl
    have hItemSumCons : ∀ m0 wt rest m,
        itemSum ((m0, wt) :: rest) m = (if m0 = m then wt else 0) + itemSum rest m := by
      intro m0 wt rest m
      dsimp only [itemSum, List.filter_cons]
      cases hB : Nat.beq m0 m
      · have hNe : m0 ≠ m := fun hEq => by rw [Nat.beq_eq.mpr hEq] at hB; cases hB
        simp [hNe]
      · have hEq : m0 = m := Nat.beq_eq.mp hB
        simp [hEq]
    have hItemSumRat : ∀ xs m,
        (itemSum xs m : ℚ) = ((xs.filter (fun p => Nat.beq p.1 m)).map (fun p => (p.2 : ℚ))).sum := by
      intro xs m
      dsimp only [itemSum]
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    have hPackInv : ∀ (xs : List (ℕ × ℕ)) (w tot wOut totOut : ℕ) (u : ℕ → ℕ),
        w = khWord64OfU16 u →
        tot ≤ 64 →
        (∀ k < 64, u k ≤ tot) →
        khPackComposeItems xs w tot = some (wOut, totOut) →
        totOut ≤ 64 ∧
        (∀ m wt, (m, wt) ∈ xs → wt ≠ 0 → m < 64) ∧
        ∃ uOut : ℕ → ℕ,
          wOut = khWord64OfU16 uOut ∧
          ∀ m < 64, uOut m ≤ totOut ∧ uOut m = u m + itemSum xs m := by
      intro xs
      induction xs with
      | nil =>
          intro w tot wOut totOut u hw htot hu hPack
          unfold khPackComposeItems at hPack
          rw [(hRNat w).2, (hRNat tot).1] at hPack
          injection hPack with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          refine ⟨htot, (fun _ _ h => by cases h), u, hw, fun m hm => ⟨hu m hm, ?_⟩⟩
          rw [hItemSumNil, Nat.add_zero]
      | cons hd rest ih =>
          rcases hd with ⟨m0, wt⟩
          intro w tot wOut totOut u hw htot hu hPack
          unfold khPackComposeItems at hPack
          cases hWt0 : Nat.beq wt 0
          · rw [hWt0] at hPack
            dsimp only at hPack
            have hWtNe : wt ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at hWt0; cases hWt0
            cases h64 : Nat.ble 64 m0
            · rw [h64] at hPack
              dsimp only at hPack
              have hm0 : m0 < 64 := by
                by_contra hge
                have hBleT : Nat.ble 64 m0 = true := Nat.ble_eq.mpr (by omega)
                rw [hBleT] at h64; cases h64
              cases hTot' : Nat.ble (Nat.add tot wt) 64
              · rw [hTot'] at hPack; cases hPack
              · rw [hTot'] at hPack
                dsimp only at hPack
                have htot1 : tot + wt ≤ 64 := Nat.ble_eq.mp hTot'
                let u' : ℕ → ℕ := fun k => if k = m0 then u k + wt else u k
                have huBnd : ∀ k < 64, u k < 65536 := fun k hk => by have := hu k hk; omega
                have hu'Le : ∀ k < 64, u' k ≤ tot + wt := by
                  intro k hk; dsimp only [u']; split_ifs <;> [have := hu k hk; have := hu k hk] <;> omega
                have hu'Bnd : ∀ k < 64, u' k < 65536 := fun k hk => by have := hu'Le k hk; omega
                let w' : ℕ := Nat.add w (Nat.shiftLeft wt (Nat.shiftLeft m0 4))
                have hw'Eq : w' = khWord64OfU16 u' := by
                  apply Int.ofNat.inj
                  have hSumU := (hWordU16 u huBnd).2.2
                  have hSumU' := (hWordU16 u' hu'Bnd).2.2
                  have hSh1 : Nat.shiftLeft m0 4 = 16 * m0 := by
                    change m0 <<< 4 = 16 * m0
                    rw [Nat.shiftLeft_eq]; ring
                  have hSh2 : Nat.shiftLeft wt (16 * m0) = wt * 2 ^ (16 * m0) := by
                    change wt <<< (16 * m0) = wt * 2 ^ (16 * m0)
                    rw [Nat.shiftLeft_eq]
                  change ((w + Nat.shiftLeft wt (Nat.shiftLeft m0 4) : ℕ) : ℤ) = (khWord64OfU16 u' : ℤ)
                  rw [hSh1, hSh2, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hw, hSumU, hSumU']
                  have hDiff : (∑ m ∈ Finset.range 64, (u' m : ℤ) * (2 : ℤ) ^ (16 * m)) -
                      (∑ m ∈ Finset.range 64, (u m : ℤ) * (2 : ℤ) ^ (16 * m)) =
                      (wt : ℤ) * (2 : ℤ) ^ (16 * m0) := by
                    rw [← Finset.sum_sub_distrib]
                    rw [Finset.sum_eq_single m0]
                    · dsimp only [u']; simp [add_mul]
                    · intro k _ hkNe; dsimp only [u']; simp [hkNe]
                    · intro hNot; exact absurd (Finset.mem_range.mpr hm0) hNot
                  linarith
                change (match khPingBigNat w', khReifyNat (tot + wt) with
                  | some wFin, some tFin => khPackComposeItems rest wFin tFin
                  | _, _ => none) = some (wOut, totOut) at hPack
                rw [(hRNat w').2, (hRNat (tot + wt)).1] at hPack
                obtain ⟨htotOut, hMemRest, uOut, hwOut, huOut⟩ :=
                  ih w' (tot + wt) wOut totOut u' hw'Eq htot1 hu'Le hPack
                refine ⟨htotOut, ?_, uOut, hwOut, ?_⟩
                · intro m wt1 hMem hNe0
                  rcases List.mem_cons.mp hMem with hHd | hTl
                  · rcases Prod.mk.inj hHd with ⟨rfl, rfl⟩; exact hm0
                  · exact hMemRest m wt1 hTl hNe0
                · intro m hm
                  obtain ⟨hLe, hEqU⟩ := huOut m hm
                  refine ⟨hLe, ?_⟩
                  rw [hEqU, hItemSumCons]
                  dsimp only [u']
                  by_cases hmEq : m = m0
                  · subst hmEq; simp; omega
                  · have hmNe : m0 ≠ m := fun h => hmEq h.symm
                    simp [hmEq, hmNe]
            · rw [h64] at hPack; cases hPack
          · rw [hWt0] at hPack
            dsimp only at hPack
            have hWtEq0 : wt = 0 := Nat.beq_eq.mp hWt0
            subst hWtEq0
            obtain ⟨htotOut, hMemRest, uOut, hwOut, huOut⟩ := ih w tot wOut totOut u hw htot hu hPack
            refine ⟨htotOut, ?_, uOut, hwOut, ?_⟩
            · intro m wt1 hMem hNe0
              rcases List.mem_cons.mp hMem with hHd | hTl
              · rcases Prod.mk.inj hHd with ⟨rfl, rfl⟩; exact absurd rfl hNe0
              · exact hMemRest m wt1 hTl hNe0
            · intro m hm
              obtain ⟨hLe, hEqU⟩ := huOut m hm
              refine ⟨hLe, ?_⟩
              rw [hEqU, hItemSumCons]
              split_ifs <;> omega
    dsimp only
    intro items w1024 wtSum hPack0
    have hZeroU16 : 0 = khWord64OfU16 (fun _ => 0) := by
      apply Int.ofNat.inj
      change ((0 : ℕ) : ℤ) = (khWord64OfU16 (fun _ => 0) : ℤ)
      rw [(hWordU16 (fun _ => 0) (by intro _ _; omega)).2.2]
      simp
    obtain ⟨hWtLe64, hItemsLt64, uOut, hw1024, huOut⟩ :=
      hPackInv items 0 0 w1024 wtSum (fun _ => 0) hZeroU16 (by omega) (fun _ _ => le_refl 0) hPack0
    refine ⟨hWtLe64, hItemsLt64, ?_⟩
    intro gF devG v4_2 hgBnd hDevG'
    change devG + v4_2.natAbs * wtSum ≤ 16000 at hDevG'
    let gF' : ℕ → ℤ := fun m => if m < 64 then gF m + v4_2 * (uOut m : ℤ) else 0
    have hgF'Abs : ∀ m < 64, (gF' m).natAbs ≤ devG + v4_2.natAbs * wtSum := by
      intro m hm
      dsimp only [gF']
      simp only [hm, ↓reduceIte]
      have h1 := Int.natAbs_add_le (gF m) (v4_2 * (uOut m : ℤ))
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      have h2 := hgBnd m hm
      have h3 := Nat.mul_le_mul_left v4_2.natAbs (huOut m hm).1
      omega
    have hgBnd30k : ∀ m < 64, -30000 ≤ gF m ∧ gF m ≤ 30000 := by
      intro m hm; have := hgBnd m hm; omega
    have hg'Bnd30k : ∀ m < 64, -30000 ≤ gF' m ∧ gF' m ≤ 30000 := by
      intro m hm; have := hgF'Abs m hm; omega
    have huOutBnd : ∀ m < 64, uOut m < 65536 := by
      intro m hm; have := (huOut m hm).1; omega
    have hSumEq : (khWord64OfS16 gF' : ℤ) = (khWord64OfS16 gF : ℤ) + v4_2 * (w1024 : ℤ) := by
      rw [(hWordS16 gF' hg'Bnd30k).2.2.1, (hWordS16 gF hgBnd30k).2.2.1,
          hw1024, (hWordU16 uOut huOutBnd).2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm64 : m < 64 := Finset.mem_range.mp hm
      dsimp only [gF']
      simp only [hm64, ↓reduceIte]
      ring
    refine ⟨gF', ?_, fun m hm => ⟨hgF'Abs m hm, ?_⟩⟩
    · cases hSign : khIntNonneg v4_2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hNeg : v4_2 < 0 := by
          by_contra hge
          have hT := (hIntNonneg v4_2).mpr (by omega)
          rw [hT] at hSign; cases hSign
        have hv4Eq : v4_2 = -(v4_2.natAbs : ℤ) := by omega
        have hAddEq : khWord64OfS16 gF' + v4_2.natAbs * w1024 = khWord64OfS16 gF := by
          apply Int.ofNat.inj
          change ((khWord64OfS16 gF' + v4_2.natAbs * w1024 : ℕ) : ℤ) = (khWord64OfS16 gF : ℤ)
          rw [Nat.cast_add, Nat.cast_mul, hSumEq]
          linarith [congrArg (· * (w1024 : ℤ)) hv4Eq]
        change khWord64OfS16 gF - v4_2.natAbs * w1024 = khWord64OfS16 gF'
        rw [← hAddEq, Nat.add_sub_cancel]
      · simp only [↓reduceIte]
        have hNonneg : 0 ≤ v4_2 := (hIntNonneg v4_2).mp hSign
        have hv4Eq : v4_2 = (v4_2.natAbs : ℤ) := by omega
        apply Int.ofNat.inj
        change ((khWord64OfS16 gF + v4_2.natAbs * w1024 : ℕ) : ℤ) = (khWord64OfS16 gF' : ℤ)
        rw [Nat.cast_add, Nat.cast_mul, hSumEq]
        linarith [congrArg (· * (w1024 : ℤ)) hv4Eq]
    · dsimp only [gF']
      simp only [hm, ↓reduceIte]
      have hU := (huOut m hm).2
      rw [Nat.zero_add] at hU
      rw [hU, Int.cast_add, Int.cast_mul, Int.cast_natCast, hItemSumRat]

  
  · dsimp only
    intro aF gF cDev gDev v4_1 haBnd hgBnd hcDev'
    by_cases hv0 : v4_1 = 0
    · subst hv0
      have hAbs0 : (0 : ℤ).natAbs = 0 := rfl
      have hNn0 : khIntNonneg 0 = true := rfl
      refine ⟨aF, ?_, fun m hm => ⟨?_, ?_⟩⟩
      · simp only [hAbs0, hNn0, ↓reduceIte]
        change (khWord64OfS16 aF + 0 * khWord64OfS16 gF) - 0 * khZeroLc64 = khWord64OfS16 aF
        simp
      · simpa [hAbs0] using haBnd m hm
      · simp
    · change cDev + v4_1.natAbs * gDev ≤ 30000 at hcDev'
      have hMagPos : 1 ≤ v4_1.natAbs := Int.natAbs_pos.mpr hv0
      have hgDevLe : gDev ≤ cDev + v4_1.natAbs * gDev := by
        have h1 : 1 * gDev ≤ v4_1.natAbs * gDev := Nat.mul_le_mul_right gDev hMagPos
        omega
      let aF' : ℕ → ℤ := fun m => if m < 64 then aF m + v4_1 * gF m else 0
      have haF'Abs : ∀ m < 64, (aF' m).natAbs ≤ cDev + v4_1.natAbs * gDev := by
        intro m hm
        dsimp only [aF']
        simp only [hm, ↓reduceIte]
        have h1 := Int.natAbs_add_le (aF m) (v4_1 * gF m)
        rw [Int.natAbs_mul] at h1
        have h2 := haBnd m hm
        have h3 := Nat.mul_le_mul_left v4_1.natAbs (hgBnd m hm)
        omega
      have ha30k : ∀ m < 64, -30000 ≤ aF m ∧ aF m ≤ 30000 := by
        intro m hm; have := haBnd m hm; omega
      have hg30k : ∀ m < 64, -30000 ≤ gF m ∧ gF m ≤ 30000 := by
        intro m hm; have := hgBnd m hm; omega
      have hz30k : ∀ m < 64, (-30000 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 30000 := fun _ _ => by omega
      have ha'30k : ∀ m < 64, -30000 ≤ aF' m ∧ aF' m ≤ 30000 := by
        intro m hm; have := haF'Abs m hm; omega
      have hSumEq : (khWord64OfS16 aF' : ℤ) =
          (khWord64OfS16 aF : ℤ) + v4_1 * ((khWord64OfS16 gF : ℤ) - (khZeroLc64 : ℤ)) := by
        rw [(hWordS16 aF' ha'30k).2.2.1, (hWordS16 aF ha30k).2.2.1,
            (hWordS16 gF hg30k).2.2.1, hZeroEqWord, (hWordS16 (fun _ => 0) hz30k).2.2.1,
            ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm64 : m < 64 := Finset.mem_range.mp hm
        dsimp only [aF']
        simp only [hm64, ↓reduceIte]
        ring
      refine ⟨aF', ?_, fun m hm => ⟨haF'Abs m hm, ?_⟩⟩
      · cases hSign1 : khIntNonneg v4_1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNeg : v4_1 < 0 := by
            by_contra hge
            have hT := (hIntNonneg v4_1).mpr (by omega)
            rw [hT] at hSign1; cases hSign1
          have hv1Eq : v4_1 = -(v4_1.natAbs : ℤ) := by omega
          have hAddEq : khWord64OfS16 aF' + v4_1.natAbs * khWord64OfS16 gF =
              khWord64OfS16 aF + v4_1.natAbs * khZeroLc64 := by
            apply Int.ofNat.inj
            change ((khWord64OfS16 aF' + v4_1.natAbs * khWord64OfS16 gF : ℕ) : ℤ) =
              ((khWord64OfS16 aF + v4_1.natAbs * khZeroLc64 : ℕ) : ℤ)
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hSumEq]
            have hSub := congrArg (· * ((khWord64OfS16 gF : ℤ) - (khZeroLc64 : ℤ))) hv1Eq
            linarith
          change (khWord64OfS16 aF + v4_1.natAbs * khZeroLc64) - v4_1.natAbs * khWord64OfS16 gF =
            khWord64OfS16 aF'
          rw [← hAddEq, Nat.add_sub_cancel]
        · simp only [↓reduceIte]
          have hNonneg : 0 ≤ v4_1 := (hIntNonneg v4_1).mp hSign1
          have hv1Eq : v4_1 = (v4_1.natAbs : ℤ) := by omega
          have hAddEq : khWord64OfS16 aF' + v4_1.natAbs * khZeroLc64 =
              khWord64OfS16 aF + v4_1.natAbs * khWord64OfS16 gF := by
            apply Int.ofNat.inj
            change ((khWord64OfS16 aF' + v4_1.natAbs * khZeroLc64 : ℕ) : ℤ) =
              ((khWord64OfS16 aF + v4_1.natAbs * khWord64OfS16 gF : ℕ) : ℤ)
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hSumEq]
            have hSub := congrArg (· * ((khWord64OfS16 gF : ℤ) - (khZeroLc64 : ℤ))) hv1Eq
            linarith
          change (khWord64OfS16 aF + v4_1.natAbs * khWord64OfS16 gF) - v4_1.natAbs * khZeroLc64 =
            khWord64OfS16 aF'
          rw [← hAddEq, Nat.add_sub_cancel]
      · dsimp only [aF']
        simp only [hm, ↓reduceIte]
        push_cast
        ring

  
  · dsimp only
    intro mS mPiv mT phi pf4 dPk gPk hPhiRed hPf4Ne0 hPf4Rat hdValid hgValid hSupp
    let dLc := khUnpackLcQ4 dPk
    let gLc := khUnpackLcQ4 gPk
    let corrTrie := khRefCorrTrie mS mPiv mT dLc gLc
    let corr := khTrieToList corrTrie
    have hdWf : ∀ p ∈ dLc, IsWfFrac p.2 :=
      fun p hp => (hUnpackMemSpec dPk hdValid p.1 p.2 hp).1
    have hgWf : ∀ p ∈ gLc, IsWfFrac p.2 :=
      fun p hp => (hUnpackMemSpec gPk hgValid p.1 p.2 hp).1
    obtain ⟨hPhiWf, hPhiNzB⟩ := hWfOfRed phi hPhiRed
    have hPhiNe0 : khFracToRat phi ≠ 0 := by
      intro h0
      have hT := (hFracIsZero phi hPhiWf).mpr h0
      rw [hPhiNzB] at hT; cases hT
    have hEmptyWf : IsWfFracTrie .empty :=
      ⟨hCanEmpty, fun _ _ h => by cases h⟩
    have hInnerFold : ∀ (m01 : ℕ) (v1 : KhFrac), IsWfFrac v1 →
        ∀ (gs : KhCobLinComb), (∀ p ∈ gs, IsWfFrac p.2) →
        ∀ (tr1 : KhNatTrie KhFrac), IsWfFracTrie tr1 →
        let tr1' := gs.foldl (fun tr2 (m12, v2) =>
          khAddNatItemsTrie tr2 (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2)) tr1
        IsWfFracTrie tr1' ∧
        ∀ m : ℕ, khFracToRat ((khTrieGet tr1' m).getD khFracZero) =
          khFracToRat ((khTrieGet tr1 m).getD khFracZero) +
            khFracToRat v1 * khGammaRowRat mS mPiv mT gs m01 m := by
      intro m01 v1 hv1 gs
      induction gs with
      | nil =>
          intro _ tr1 htr1
          refine ⟨htr1, fun m => ?_⟩
          simp [khGammaRowRat]
      | cons g rest ih =>
          rcases g with ⟨m12, v2⟩
          intro hgs tr1 htr1
          have hv2 : IsWfFrac v2 := hgs (m12, v2) List.mem_cons_self
          have hgsRest : ∀ p ∈ rest, IsWfFrac p.2 :=
            fun p hp => hgs p (List.mem_cons_of_mem _ hp)
          obtain ⟨hMulWf, hMulRat⟩ := hFracMul v1 v2 hv1 hv2
          obtain ⟨htrMidWf, htrMidEval⟩ :=
            hAddNatItemsTrie tr1 (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2) htr1 hMulWf
          obtain ⟨htrOutWf, htrOutEval⟩ := ih hgsRest _ htrMidWf
          refine ⟨htrOutWf, fun m => ?_⟩
          dsimp only [List.foldl_cons]
          rw [htrOutEval m, htrMidEval m, hMulRat]
          unfold khGammaRowRat khComposeItemRat
          simp only [List.map_cons, List.sum_cons]
          ring
    have hOuterFold : ∀ (ds : KhCobLinComb), (∀ p ∈ ds, IsWfFrac p.2) →
        ∀ (tr0 : KhNatTrie KhFrac), IsWfFracTrie tr0 →
        let trOut := ds.foldl (fun tr1 (m01, v1) =>
          gLc.foldl (fun tr2 (m12, v2) =>
            khAddNatItemsTrie tr2 (khComposeBasis mS m01 mPiv m12 mT) (khFracMul v1 v2)) tr1) tr0
        IsWfFracTrie trOut ∧
        ∀ m : ℕ, khFracToRat ((khTrieGet trOut m).getD khFracZero) =
          khFracToRat ((khTrieGet tr0 m).getD khFracZero) +
            (ds.map (fun (m01, v1) => khFracToRat v1 * khGammaRowRat mS mPiv mT gLc m01 m)).sum := by
      intro ds
      induction ds with
      | nil =>
          intro _ tr0 htr0
          exact ⟨htr0, fun m => by simp⟩
      | cons d rest ih =>
          rcases d with ⟨m01, v1⟩
          intro hds tr0 htr0
          have hv1 : IsWfFrac v1 := hds (m01, v1) List.mem_cons_self
          have hdsRest : ∀ p ∈ rest, IsWfFrac p.2 :=
            fun p hp => hds p (List.mem_cons_of_mem _ hp)
          obtain ⟨htr1Wf, htr1Eval⟩ := hInnerFold m01 v1 hv1 gLc hgWf tr0 htr0
          obtain ⟨htrOutWf, htrOutEval⟩ := ih hdsRest _ htr1Wf
          refine ⟨htrOutWf, fun m => ?_⟩
          dsimp only [List.foldl_cons]
          simp only [List.map_cons, List.sum_cons]
          rw [htrOutEval m, htr1Eval m]
          ring
    obtain ⟨hCorrWf, hCorrTrieEval⟩ := hOuterFold dLc hdWf .empty hEmptyWf
    have hCorrEvalAll : ∀ m : ℕ,
        evalCobLc corr m =
          (dLc.map (fun (m01, v1) => khFracToRat v1 * khGammaRowRat mS mPiv mT gLc m01 m)).sum := by
      intro m
      change evalCobLc (khTrieToList corrTrie) m = _
      rw [hEvalTrie corrTrie hCorrWf m]
      have h0 : khFracToRat ((khTrieGet (.empty : KhNatTrie KhFrac) m).getD khFracZero) = 0 := hRatZero
      have h1 := hCorrTrieEval m
      change khFracToRat ((khTrieGet corrTrie m).getD khFracZero) = _ at h1
      rw [h1, h0, zero_add]
    have hCorrGe64 : ∀ m : ℕ, 64 ≤ m → evalCobLc corr m = 0 := by
      intro m hmGe
      rw [hCorrEvalAll m]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨⟨m01, v1⟩, hdMem, rfl⟩
      have hGamma0 : khGammaRowRat mS mPiv mT gLc m01 m = 0 := by
        unfold khGammaRowRat
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨⟨m12, v2⟩, hgMem, rfl⟩
        have hItem0 : khComposeItemRat mS mPiv mT m01 m12 m = 0 := by
          unfold khComposeItemRat
          apply List.sum_eq_zero
          intro z hz
          rw [List.mem_map] at hz
          rcases hz with ⟨⟨m', wt⟩, hFilt, rfl⟩
          rw [List.mem_filter] at hFilt
          have hm'Eq : m' = m := Nat.beq_eq.mp hFilt.2
          have hWt0 : wt = 0 := by
            by_contra hWtNe
            have hLt := hSupp m01 v1 hdMem m12 v2 hgMem m' wt hFilt.1 hWtNe
            omega
          simp [hWt0]
        dsimp only
        rw [hItem0, mul_zero]
      dsimp only
      rw [hGamma0, mul_zero]
    have hZeroShort : (∀ m < 64, evalCobLc corr m = 0) →
        ∀ oldOpt, khRefUpdatedEntry mS mPiv mT phi dLc gLc oldOpt = oldOpt := by
      intro hZeroLt64 oldOpt
      have hCorrNil : corr = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨k, v⟩ hMem
        have hGetK : khTrieGet corrTrie k = some v :=
          ((hToList corrTrie hCorrWf.1).2 k v).mp hMem
        obtain ⟨hWfV, hNzV⟩ := hCorrWf.2 k v hGetK
        have hEvalK : evalCobLc corr k = khFracToRat v := by
          change evalCobLc (khTrieToList corrTrie) k = _
          rw [hEvalTrie corrTrie hCorrWf k, hGetK]
          rfl
        have hEval0 : evalCobLc corr k = 0 := by
          by_cases hk64 : k < 64
          · exact hZeroLt64 k hk64
          · exact hCorrGe64 k (by omega)
        rw [hEval0] at hEvalK
        have hTrue := (hFracIsZero v hWfV).mpr hEvalK.symm
        rw [hNzV] at hTrue
        cases hTrue
      unfold khRefUpdatedEntry
      change (if corr.isEmpty then oldOpt else _) = oldOpt
      rw [hCorrNil]
      rfl
    refine ⟨fun m _ => hCorrEvalAll m, hZeroShort, ?_⟩
    intro aF signedDeltaPk hABnd hAEval hDiv
    obtain ⟨hValidDelta, hDeltaLt64⟩ := hDivNegPf4 pf4 aF signedDeltaPk hPf4Ne0 hABnd hDiv
    have hDeltaAll : ∀ m : ℕ,
        (khLaneS16 signedDeltaPk m : ℚ) / 4 = -(khFracToRat phi)⁻¹ * evalCobLc corr m := by
      intro m
      by_cases hm64 : m < 64
      · rw [hDeltaLt64 m hm64, hAEval m hm64, hPf4Rat]
        dsimp only [corr, corrTrie, dLc, gLc]
        field_simp [hPhiNe0]
        ring
      · have hL0 : khLaneS16 signedDeltaPk m = 0 := by
          unfold khLaneS16; simp [hm64]
        rw [hL0, hCorrGe64 m (by omega)]
        simp
    refine ⟨?_, ?_⟩
    · intro hEqZ oldOpt
      apply hZeroShort
      intro m hm64
      have h0 := hDeltaAll m
      rw [hEqZ, hZeroLane m] at h0
      have hInvNe0 : (khFracToRat phi)⁻¹ ≠ 0 := inv_ne_zero hPhiNe0
      have hProd0 : (khFracToRat phi)⁻¹ * evalCobLc corr m = 0 := by linarith
      exact (mul_eq_zero.mp hProd0).resolve_left hInvNe0
    · intro _hNeZ oldPkOpt oldOpt hOldSome hOldNone hChk128
      let curPk := oldPkOpt.getD khZeroLc64
      let newPk := Nat.sub (Nat.add curPk signedDeltaPk) khZeroLc64
      have hCurProps : IsValidQ4Word curPk ∧
          (∀ oldLc, oldOpt = some oldLc → IsCanonicalCobLc oldLc) ∧
          (∀ m : ℕ, evalCobLc (oldOpt.getD []) m = (khLaneS16 curPk m : ℚ) / 4) := by
        cases hOpt : oldPkOpt with
        | none =>
            have hOptNone : oldOpt = none := hOldNone hOpt
            subst hOptNone
            have hCurEq : curPk = khZeroLc64 := by dsimp only [curPk]; rw [hOpt]; rfl
            rw [hCurEq]
            refine ⟨hValidZero, (fun _ h => by cases h), fun m => ?_⟩
            rw [hZeroLane m]
            simp [evalCobLc]
        | some pk0 =>
            obtain ⟨hVal0, hNe0, hOptSome⟩ := hOldSome pk0 hOpt
            subst hOptSome
            have hCurEq : curPk = pk0 := by dsimp only [curPk]; rw [hOpt]; rfl
            rw [hCurEq]
            have hCan0 : IsCanonicalCobLc (khUnpackLcQ4 pk0) :=
              (hUnpackLc pk0 hVal0).2.2.2.1 hNe0
            refine ⟨hVal0, ?_, fun m => (hUnpackLc pk0 hVal0).2.2.1 m⟩
            intro oldLc hEqSome
            rw [← Option.some.inj hEqSome]
            exact hCan0
      obtain ⟨hValidCur, hOldCan, hCurEval⟩ := hCurProps
      let F : ℕ → ℤ := fun m => khLaneS16 curPk m + khLaneS16 signedDeltaPk m
      have hCur30k : ∀ m < 64, -30000 ≤ khLaneS16 curPk m ∧ khLaneS16 curPk m ≤ 30000 := by
        intro m hm; have := hValidCur.2 m hm; omega
      have hDel30k : ∀ m < 64, -30000 ≤ khLaneS16 signedDeltaPk m ∧ khLaneS16 signedDeltaPk m ≤ 30000 := by
        intro m hm; have := hValidDelta.2 m hm; omega
      have hz30k : ∀ m < 64, (-30000 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 30000 := fun _ _ => by omega
      have hF30k : ∀ m < 64, -30000 ≤ F m ∧ F m ≤ 30000 := by
        intro m hm
        have h1 := hValidCur.2 m hm
        have h2 := hValidDelta.2 m hm
        dsimp only [F]; omega
      have hNewPkEq : newPk = khWord64OfS16 F := by
        have hAddEq : khWord64OfS16 F + khZeroLc64 = curPk + signedDeltaPk := by
          apply Int.ofNat.inj
          change ((khWord64OfS16 F + khZeroLc64 : ℕ) : ℤ) = ((curPk + signedDeltaPk : ℕ) : ℤ)
          have hCurW := hWordOfValid curPk hValidCur
          have hDelW := hWordOfValid signedDeltaPk hValidDelta
          rw [Nat.cast_add, Nat.cast_add,
              (hWordS16 F hF30k).2.2.1,
              hCurW, (hWordS16 (khLaneS16 curPk) hCur30k).2.2.1,
              hDelW, (hWordS16 (khLaneS16 signedDeltaPk) hDel30k).2.2.1,
              hZeroEqWord, (hWordS16 (fun _ => 0) hz30k).2.2.1,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [F]
          ring
        change (curPk + signedDeltaPk) - khZeroLc64 = khWord64OfS16 F
        rw [← hAddEq, Nat.add_sub_cancel]
      have hWS := hWordS16 F hF30k
      have hNewLt : newPk < 2 ^ 1024 := by rw [hNewPkEq]; exact hWS.1
      have hNewLaneLt : ∀ m < 64, khLaneS16 newPk m = F m := by
        intro m hm; rw [hNewPkEq]; exact hWS.2.1 m hm
      have hFBnd128 : ∀ m < 64, -128 ≤ F m ∧ F m ≤ 127 := by
        apply hWS.2.2.2.mp
        rw [← hNewPkEq]
        exact hChk128
      have hValidNew : IsValidQ4Word newPk := by
        refine ⟨hNewLt, fun m hm => ?_⟩
        rw [hNewLaneLt m hm]
        exact hFBnd128 m hm
      have hNewLaneAll : ∀ m : ℕ, khLaneS16 newPk m = F m := by
        intro m
        by_cases hm : m < 64
        · exact hNewLaneLt m hm
        · dsimp only [F, khLaneS16]
          simp [hm]
      have hNewEvalAll : ∀ m : ℕ,
          (khLaneS16 newPk m : ℚ) / 4 =
            evalCobLc (oldOpt.getD []) m - (khFracToRat phi)⁻¹ * evalCobLc corr m := by
        intro m
        rw [hNewLaneAll m]
        dsimp only [F]
        rw [Int.cast_add, add_div, ← hCurEval m, hDeltaAll m]
        ring
      have hUpdProps := hRefUpdSpec mS mPiv mT phi dLc gLc oldOpt hPhiRed hdWf hgWf hOldCan
      dsimp only at hUpdProps
      rcases hUpdProps with ⟨_, hUpdCan, hUpdNoneIff, hUpdSomeEval⟩
      refine ⟨hValidNew, ?_, ?_⟩
      · intro hNewZ
        change newPk = khZeroLc64 at hNewZ
        apply hUpdNoneIff.mpr
        intro m
        rw [← hNewEvalAll m, hNewZ, hZeroLane m]
        simp
      · intro hNewNeZ
        change newPk ≠ khZeroLc64 at hNewNeZ
        have hUnpNew := hUnpackLc newPk hValidNew
        have hCanUnp : IsCanonicalCobLc (khUnpackLcQ4 newPk) := hUnpNew.2.2.2.1 hNewNeZ
        refine ⟨hCanUnp, ?_⟩
        cases hUpd : khRefUpdatedEntry mS mPiv mT phi dLc gLc oldOpt with
        | none =>
            exfalso
            apply hNewNeZ
            apply hUnpNew.2.1.mpr
            intro m
            have h0 := (hUpdNoneIff.mp hUpd) m
            rw [← hNewEvalAll m] at h0
            have hCast0 : (khLaneS16 newPk m : ℚ) = 0 := by linarith
            exact Int.cast_eq_zero.mp hCast0
        | some newLc =>
            have hCanNewLc : IsCanonicalCobLc newLc := hUpdCan newLc hUpd
            have hEqLc : khUnpackLcQ4 newPk = newLc := by
              apply hUnpNew.2.2.2.2 newLc hNewNeZ hCanNewLc
              intro m
              rw [hUpdSomeEval newLc hUpd m, ← hNewEvalAll m]
            rw [hEqLc]


theorem kh_elim_v3_clear_piv_spec : TrieAndFracSpec → KhFastDataSpec → KhElimTrieAndSetupSpec →
    ∀ (nS nT : ℕ) (idHVec idH1Vec : KhVec4096 (ℕ × ℤ))
      (aliveSMask aliveTMask rowNeMask hasPivMask : ℕ)
      (rowDeg colDeg : KhVec4096 ℕ) (pivRow : KhVec4096 (KhNatTrie ℤ))
      (outPk : KhVec4096 (KhNatTrie ℕ)) (colMask : KhVec4096 ℕ)
      (aliveS aliveT : KhNatTrie Bool) (outF inT : KhNatTrie (KhNatTrie KhCobLinComb))
      (s0 t0 : ℕ) (colT0Trie : KhNatTrie ℕ)
      (colMask1 colDeg1 : KhVec4096 ℕ)
      (outPk2 : KhVec4096 (KhNatTrie ℕ)) (pivRow2 : KhVec4096 (KhNatTrie ℤ))
      (rowDeg2 : KhVec4096 ℕ) (rowNe2 hasPiv2 : ℕ),
      KhElimCoupled nS nT idHVec idH1Vec aliveSMask aliveTMask rowNeMask hasPivMask
        rowDeg colDeg pivRow outPk colMask aliveS aliveT outF inT →
      s0 < nS →
      t0 < nT →
      IsCanonicalTrie colT0Trie →
      (∀ s : ℕ, khTrieGet colT0Trie s = if s < nS then khTrieGet (khVec4096Get outPk s) t0 else none) →
      let rowS0 := khTrieToList (khVec4096Get outPk s0)
      let colT0 := khTrieToList colT0Trie
      let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
      let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
      let aliveS1 := khBitClear aliveSMask s0
      let aliveT1 := khBitClear aliveTMask t0
      let rowNe1 := khBitClear rowNeMask s0
      let hasPiv1 := khBitClear hasPivMask s0
      let outPk1 := khVec4096Set khReifyTrie outPk s0 .empty
      let pivRow1 := khVec4096Set khReifyTrie pivRow s0 .empty
      let rowDeg1 := khVec4096Set khReifyNat rowDeg s0 0
      let colMask0 := khVec4096Set khPingBigNat colMask t0 0
      let colDeg0 := khVec4096Set khReifyNat colDeg t0 0
      khV3ClearGammas s0 gammas colMask0 colDeg0 = some (colMask1, colDeg1) →
      khV3ClearDeltas t0 deltas outPk1 pivRow1 rowDeg1 rowNe1 hasPiv1 =
        some (outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2) →
      let rowS0_ref := khTrieToList ((khTrieGet outF s0).getD .empty)
      let colT0_ref := khTrieToList ((khTrieGet inT t0).getD .empty)
      let aliveS' := khTrieSet aliveS s0 none
      let aliveT' := khTrieSet aliveT t0 none
      let inT1 := rowS0_ref.foldl (fun acc (t, _) => khTrieSet2 acc t s0 none) inT
      let outF1 := khTrieSet outF s0 none
      let outF2 := colT0_ref.foldl (fun acc (s, _) => khTrieSet2 acc s t0 none) outF1
      let inT2 := khTrieSet inT1 t0 none
      KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rowNe2 hasPiv2
        rowDeg2 colDeg1 pivRow2 outPk2 colMask1 aliveS' aliveT' outF2 inT2 :=
by
  intro hTF hData hTrie
    nS nT idHVec idH1Vec
    aliveSMask aliveTMask rowNeMask hasPivMask
    rowDeg colDeg pivRow outPk colMask
    aliveS aliveT outF inT
    s0 t0 colT0Trie
    colMask1 colDeg1 outPk2 pivRow2 rowDeg2 rowNe2 hasPiv2
    hCoup hs0 ht0 hColCan hColGet
  dsimp only
  intro hCG hCD
  let rowS0 := khTrieToList (khVec4096Get outPk s0)
  let colT0 := khTrieToList colT0Trie
  let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
  let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
  let aliveS1 := khBitClear aliveSMask s0
  let aliveT1 := khBitClear aliveTMask t0
  let rowNe1 := khBitClear rowNeMask s0
  let hasPiv1 := khBitClear hasPivMask s0
  let outPk1 := khVec4096Set khReifyTrie outPk s0 .empty
  let pivRow1 := khVec4096Set khReifyTrie pivRow s0 .empty
  let rowDeg1 := khVec4096Set khReifyNat rowDeg s0 0
  let colMask0 := khVec4096Set khPingBigNat colMask t0 0
  let colDeg0 := khVec4096Set khReifyNat colDeg t0 0
  let rowS0_ref := khTrieToList ((khTrieGet outF s0).getD .empty)
  let colT0_ref := khTrieToList ((khTrieGet inT t0).getD .empty)
  let aliveS' := khTrieSet aliveS s0 none
  let aliveT' := khTrieSet aliveT t0 none
  let inT1 := rowS0_ref.foldl (fun acc (t, _) => khTrieSet2 acc t s0 none) inT
  let outF1 := khTrieSet outF s0 none
  let outF2 := colT0_ref.foldl (fun acc (s, _) => khTrieSet2 acc s t0 none) outF1
  let inT2 := khTrieSet inT1 t0 none
  change khV3ClearGammas s0 gammas colMask0 colDeg0 = some (colMask1, colDeg1) at hCG
  change khV3ClearDeltas t0 deltas outPk1 pivRow1 rowDeg1 rowNe1 hasPiv1 =
    some (outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2) at hCD
  change KhElimCoupled nS nT idHVec idH1Vec aliveS1 aliveT1 rowNe2 hasPiv2
    rowDeg2 colDeg1 pivRow2 outPk2 colMask1 aliveS' aliveT' outF2 inT2
  
  rcases hTF with ⟨hCanEmpty, hCanSet, _, hCan2Set, hGetSet, hGetSet2, _, _, _, _, hToListSpec, _⟩
  rcases hData with
    ⟨_, hRNat, hRInt, _, hRTrie, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, hV4096Set, hGetFast, hGet2Fast, _, hStrictSet, _, hTrieExt, _, _, _, hBitSetClear, _⟩
  rcases hTrie with ⟨_, hTrieLen, _⟩
  have hDelLen : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ),
      IsCanonicalTrie t → (khTrieGet t k).isSome = true →
      (khTrieToList (khTrieSet t k none)).length + 1 = (khTrieToList t).length :=
    fun t k ht => (hTrieLen t k ht).2.2
  rcases hCoup with
    ⟨hnS_le, hnT_le, hCanAliveS, hCanAliveT, hCan2O, hCan2I,
     hASLt, hATLt, hRNeLt, hHpLt, hBitS, hBitT, hTrans, hEdgeBounds, hRowCoup, hColCoup⟩
  have hRNat1 : ∀ n : ℕ, khReifyNat n = some n := fun n => (hRNat n).1
  have hPingNat1 : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hRNat n).2
  have hRInt1 : ∀ z : ℤ, khReifyInt z = some z := fun z => (hRInt z).1
  have hs0_4096 : s0 < 4096 := by omega
  have ht0_4096 : t0 < 4096 := by omega
  have h_get_empty : ∀ {α : Type} (k : ℕ), khTrieGet (.empty : KhNatTrie α) k = none := by
    intro α k
    rw [← hGetFast .empty k]
    rfl
  have h_toList_empty : ∀ {α : Type}, khTrieToList (.empty : KhNatTrie α) = [] := by
    intro α
    cases hL : khTrieToList (.empty : KhNatTrie α) with
    | nil => rfl
    | cons p ps =>
        rcases p with ⟨k, x⟩
        have hMem : (k, x) ∈ khTrieToList (.empty : KhNatTrie α) := by
          rw [hL]; exact List.mem_cons_self
        have hGet := ((hToListSpec (.empty : KhNatTrie α) hCanEmpty).2 k x).mp hMem
        rw [h_get_empty k] at hGet
        cases hGet
  have h_testBit_beq : ∀ m i : ℕ,
      Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1 = m.testBit i := by
    intro m i
    change Nat.beq ((m >>> i) &&& 1) 1 = m.testBit i
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  have h_not_beq_true : ∀ a b : ℕ, (!Nat.beq a b) = true ↔ a ≠ b := by
    intro a b
    rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq]
  have h_bitClear_lt : ∀ {B mask i : ℕ}, mask < 2 ^ B → khBitClear mask i < 2 ^ B := by
    intro B mask i hm
    unfold khBitClear
    cases Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1
    · exact hm
    · change mask - Nat.shiftLeft 1 i < 2 ^ B
      omega
  have h_bitClear_eq_self : ∀ (mask i : ℕ), mask.testBit i = false → khBitClear mask i = mask := by
    intro mask i hb
    unfold khBitClear
    rw [h_testBit_beq mask i, hb]
  have h_isNil_iff : ∀ {α : Type} (u : KhNatTrie α),
      (khTrieIsNil u = true ↔ u = .empty) ∧ (khTrieIsNil u = false ↔ u ≠ .empty) := by
    intro α u
    cases u <;> simp [khTrieIsNil]
  have h_set_empty_none : ∀ {α : Type} (k : ℕ),
      khTrieSet (.empty : KhNatTrie α) k none = .empty := by
    intro α k
    apply hTrieExt (khTrieSet (.empty : KhNatTrie α) k none) .empty
      (hCanSet .empty k none hCanEmpty) hCanEmpty
    intro x
    rw [hGetSet .empty k none x, h_get_empty x]
    by_cases hxk : x = k <;> simp [hxk]
  have h_empty_of_toList_len_zero : ∀ {α : Type} (u : KhNatTrie α),
      IsCanonicalTrie u → (khTrieToList u).length = 0 → u = .empty := by
    intro α u hu hLen
    have hNil : khTrieToList u = [] := by
      cases hL : khTrieToList u with
      | nil => rfl
      | cons _ _ => rw [hL] at hLen; cases hLen
    apply hTrieExt u .empty hu hCanEmpty
    intro x
    rw [h_get_empty x]
    cases hGx : khTrieGet u x with
    | none => rfl
    | some v =>
        have hMem : (x, v) ∈ khTrieToList u := ((hToListSpec u hu).2 x v).mpr hGx
        rw [hNil] at hMem
        cases hMem
  have h_get2_def : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet2 u k1 k2 =
        match khTrieGet u k1 with | none => none | some t2 => khTrieGet t2 k2 := by
    intro α u k1 k2
    rw [← hGet2Fast u k1 k2]
    unfold khTrieGet2Fast
    rw [hGetFast u k1]
    cases khTrieGet u k1 with
    | none => rfl
    | some t2 => exact hGetFast t2 k2
  have h_get2_eq_sub : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ),
      khTrieGet ((khTrieGet u k1).getD .empty) k2 = khTrieGet2 u k1 k2 := by
    intro α u k1 k2
    rw [h_get2_def u k1 k2]
    cases khTrieGet u k1 with
    | none => exact h_get_empty k2
    | some sub => rfl
  have h_sub_can : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k1 : ℕ),
      IsCanonicalTrie2 u → IsCanonicalTrie ((khTrieGet u k1).getD .empty) := by
    intro α u k1 hu
    cases hG : khTrieGet u k1 with
    | none => exact hCanEmpty
    | some sub => exact (hu.2 k1 sub hG).1
  have h_nodup_map_filter : ∀ {α β : Type} (f : α → β) (q : α → Bool) (xs : List α),
      (xs.map f).Nodup → ((xs.filter q).map f).Nodup := by
    intro α β f q xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
        intro hNd
        rw [List.map_cons, List.nodup_cons] at hNd
        dsimp only [List.filter]
        cases q x <;> dsimp only [List.map]
        · exact ih hNd.2
        · rw [List.nodup_cons]
          refine ⟨fun hm => hNd.1 ?_, ih hNd.2⟩
          rcases List.mem_map.mp hm with ⟨a, ha, hfa⟩
          rw [← hfa]
          exact List.mem_map_of_mem (List.mem_of_mem_filter ha)
  
  have h_can2_del1 : ∀ {α : Type} (u : KhNatTrie (KhNatTrie α)) (k0 : ℕ),
      IsCanonicalTrie2 u →
      IsCanonicalTrie2 (khTrieSet u k0 none) ∧
      (∀ k1 k2 : ℕ, khTrieGet2 (khTrieSet u k0 none) k1 k2 =
        if k1 = k0 then none else khTrieGet2 u k1 k2) := by
    intro α u k0 hu
    refine ⟨⟨hCanSet u k0 none hu.1, ?_⟩, ?_⟩
    · intro k1 sub hG
      rw [hGetSet u k0 none k1] at hG
      by_cases hk : k1 = k0
      · rw [if_pos hk] at hG; cases hG
      · rw [if_neg hk] at hG; exact hu.2 k1 sub hG
    · intro k1 k2
      rw [h_get2_def (khTrieSet u k0 none) k1 k2, hGetSet u k0 none k1, h_get2_def u k1 k2]
      by_cases hk : k1 = k0 <;> simp [hk]
  have h_fold_del2 : ∀ {α β : Type} (L : List (ℕ × β)) (c0 : ℕ)
      (u0 : KhNatTrie (KhNatTrie α)),
      IsCanonicalTrie2 u0 →
      let u' := L.foldl (fun acc (k, _) => khTrieSet2 acc k c0 none) u0
      IsCanonicalTrie2 u' ∧
      (∀ k1 k2 : ℕ, khTrieGet2 u' k1 k2 =
        if k1 ∈ L.map Prod.fst ∧ k2 = c0 then none else khTrieGet2 u0 k1 k2) := by
    intro α β L c0 u0 hu0
    induction L generalizing u0 with
    | nil =>
        dsimp only [List.foldl_nil, List.map_nil]
        exact ⟨hu0, fun k1 k2 => by simp⟩
    | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        simp only [List.foldl_cons, List.map_cons, List.mem_cons]
        obtain ⟨hCanFin, hGetFin⟩ := ih (khTrieSet2 u0 k c0 none) (hCan2Set u0 k c0 none hu0)
        refine ⟨hCanFin, fun k1 k2 => ?_⟩
        rw [hGetFin k1 k2, hGetSet2 u0 k c0 none k1 k2]
        by_cases hc : k2 = c0
        · by_cases htl : k1 ∈ tl.map Prod.fst
          · simp [hc, htl]
          · by_cases hk : k1 = k <;> simp [hc, htl, hk]
        · simp [hc]
  have hInT_not_mem : ∀ t : ℕ, t ∉ rowS0_ref.map Prod.fst → khTrieGet2 inT t s0 = none := by
    intro t hNotMem
    cases hG : khTrieGet2 inT t s0 with
    | none => rfl
    | some lc =>
        exfalso
        have hSubCan : IsCanonicalTrie ((khTrieGet outF s0).getD .empty) := h_sub_can outF s0 hCan2O
        have hSubGet : khTrieGet ((khTrieGet outF s0).getD .empty) t = some lc := by
          rw [h_get2_eq_sub outF s0 t, ← hTrans s0 t]
          exact hG
        have hMemPair : (t, lc) ∈ rowS0_ref :=
          ((hToListSpec ((khTrieGet outF s0).getD .empty) hSubCan).2 t lc).mpr hSubGet
        exact hNotMem (List.mem_map.mpr ⟨(t, lc), hMemPair, rfl⟩)
  obtain ⟨hCan2InT1, hInT1_raw⟩ := h_fold_del2 rowS0_ref s0 inT hCan2I
  have hInT1_get : ∀ t s : ℕ, khTrieGet2 inT1 t s =
      if s = s0 then none else khTrieGet2 inT t s := by
    intro t s
    change khTrieGet2 (rowS0_ref.foldl (fun acc (k, _) => khTrieSet2 acc k s0 none) inT) t s = _
    rw [hInT1_raw t s]
    by_cases hs : s = s0
    · rw [hs]
      by_cases hm : t ∈ rowS0_ref.map Prod.fst
      · simp [hm]
      · simp [hm, hInT_not_mem t hm]
    · simp [hs]
  obtain ⟨hCan2InT2, hInT2_raw⟩ := h_can2_del1 inT1 t0 hCan2InT1
  have hInT2_get : ∀ t s : ℕ, khTrieGet2 inT2 t s =
      if t = t0 ∨ s = s0 then none else khTrieGet2 inT t s := by
    intro t s
    change khTrieGet2 (khTrieSet inT1 t0 none) t s = _
    rw [hInT2_raw t s, hInT1_get t s]
    by_cases ht : t = t0
    · simp [ht]
    · by_cases hs : s = s0 <;> simp [ht, hs]
  have hOutF_not_mem : ∀ s : ℕ, s ∉ colT0_ref.map Prod.fst → khTrieGet2 outF s t0 = none := by
    intro s hNotMem
    cases hG : khTrieGet2 outF s t0 with
    | none => rfl
    | some lc =>
        exfalso
        have hSubCan : IsCanonicalTrie ((khTrieGet inT t0).getD .empty) := h_sub_can inT t0 hCan2I
        have hSubGet : khTrieGet ((khTrieGet inT t0).getD .empty) s = some lc := by
          rw [h_get2_eq_sub inT t0 s, hTrans s t0]
          exact hG
        have hMemPair : (s, lc) ∈ colT0_ref :=
          ((hToListSpec ((khTrieGet inT t0).getD .empty) hSubCan).2 s lc).mpr hSubGet
        exact hNotMem (List.mem_map.mpr ⟨(s, lc), hMemPair, rfl⟩)
  obtain ⟨hCan2OutF1, hOutF1_get⟩ := h_can2_del1 outF s0 hCan2O
  obtain ⟨hCan2OutF2, hOutF2_raw⟩ := h_fold_del2 colT0_ref t0 outF1 hCan2OutF1
  have hOutF2_get : ∀ s t : ℕ, khTrieGet2 outF2 s t =
      if s = s0 ∨ t = t0 then none else khTrieGet2 outF s t := by
    intro s t
    change khTrieGet2 (colT0_ref.foldl (fun acc (k, _) => khTrieSet2 acc k t0 none) outF1) s t = _
    rw [hOutF2_raw s t, hOutF1_get s t]
    by_cases hs : s = s0
    · simp [hs]
    · by_cases ht : t = t0
      · rw [ht]
        by_cases hm : s ∈ colT0_ref.map Prod.fst
        · simp [hs, hm]
        · simp [hs, hm, hOutF_not_mem s hm]
      · simp [hs, ht]
  have h_inT2_sub : ∀ t : ℕ, t ≠ t0 →
      (khTrieGet inT2 t).getD .empty = khTrieSet ((khTrieGet inT t).getD .empty) s0 none := by
    intro t ht_ne
    apply hTrieExt _ _ (h_sub_can inT2 t hCan2InT2)
      (hCanSet ((khTrieGet inT t).getD .empty) s0 none (h_sub_can inT t hCan2I))
    intro s
    rw [h_get2_eq_sub inT2 t s, hInT2_get t s,
        hGetSet ((khTrieGet inT t).getD .empty) s0 none s, h_get2_eq_sub inT t s]
    by_cases hs : s = s0 <;> simp [ht_ne, hs]
  
  let rS0 := khVec4096Get outPk s0
  have hCanRS0 : IsCanonicalTrie rS0 := (hRowCoup s0 hs0).1
  have hGammasNd : (gammas.map Prod.fst).Nodup :=
    h_nodup_map_filter Prod.fst (fun p => !Nat.beq p.1 t0) rowS0 (hToListSpec rS0 hCanRS0).1
  have hGammasMem : ∀ t gPk : ℕ,
      (t, gPk) ∈ gammas ↔ khTrieGet rS0 t = some gPk ∧ t ≠ t0 := by
    intro t gPk
    change (t, gPk) ∈ rowS0.filter (fun p => !Nat.beq p.1 t0) ↔ _
    rw [List.mem_filter, (hToListSpec rS0 hCanRS0).2 t gPk, h_not_beq_true t t0]
  have hGammasKey : ∀ t : ℕ,
      t ∈ gammas.map Prod.fst ↔ (khTrieGet rS0 t).isSome = true ∧ t ≠ t0 := by
    intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨t', gPk⟩, hMem, hEq⟩
      cases hEq
      obtain ⟨hG, hNe⟩ := (hGammasMem t' gPk).mp hMem
      rw [hG]
      exact ⟨rfl, hNe⟩
    · rintro ⟨hSome, hNe⟩
      cases hG : khTrieGet rS0 t with
      | none => rw [hG] at hSome; cases hSome
      | some gPk => exact ⟨(t, gPk), (hGammasMem t gPk).mpr ⟨hG, hNe⟩, rfl⟩
  have h_cg_ind : ∀ (gs : List (ℕ × ℕ)) (cmV cdV : KhVec4096 ℕ),
      (gs.map Prod.fst).Nodup →
      (∀ p ∈ gs, p ∈ gammas) →
      (khVec4096Get cmV t0 = 0 ∧ khVec4096Get cdV t0 = 0) →
      (∀ t < nT, t ∈ gs.map Prod.fst →
        khVec4096Get cmV t = khVec4096Get colMask t ∧
        khVec4096Get cdV t = khVec4096Get colDeg t) →
      (∀ t < nT, t ≠ t0 → t ∉ gs.map Prod.fst →
        khVec4096Get cmV t = khBitClear (khVec4096Get colMask t) s0 ∧
        khVec4096Get cdV t = (khTrieToList ((khTrieGet inT2 t).getD .empty)).length) →
      khV3ClearGammas s0 gs cmV cdV = some (colMask1, colDeg1) →
      (khVec4096Get colMask1 t0 = 0 ∧ khVec4096Get colDeg1 t0 = 0) ∧
      (∀ t < nT, t ≠ t0 →
        khVec4096Get colMask1 t = khBitClear (khVec4096Get colMask t) s0 ∧
        khVec4096Get colDeg1 t = (khTrieToList ((khTrieGet inT2 t).getD .empty)).length) := by
    intro gs
    induction gs with
    | nil =>
        intro cmV cdV _ _ hT0 _ hCleared hStep
        unfold khV3ClearGammas at hStep
        injection hStep with hPair
        injection hPair with hCm hCd
        subst hCm; subst hCd
        refine ⟨hT0, fun t ht ht_ne => hCleared t ht ht_ne ?_⟩
        simp
    | cons g gsRest ih =>
        rcases g with ⟨t, gPk⟩
        intro cmV cdV hNd hSub hT0 hPend hCleared hStep
        rw [List.map_cons, List.nodup_cons] at hNd
        obtain ⟨ht_not_mem, hNdRest⟩ := hNd
        have hMemG : (t, gPk) ∈ gammas := hSub (t, gPk) List.mem_cons_self
        obtain ⟨hGetRS0, ht_ne⟩ := (hGammasMem t gPk).mp hMemG
        obtain ⟨_, _, hEntryS0, _, _, _, _⟩ := hRowCoup s0 hs0
        obtain ⟨ht, _, _, hOutF_s0t⟩ := (hEntryS0 t).1 gPk hGetRS0
        have ht_4096 : t < 4096 := by omega
        obtain ⟨hCmEq, hCdEq⟩ := hPend t ht (by simp)
        obtain ⟨_, hCmBitT, hCdLenT⟩ := hColCoup t ht
        unfold khV3ClearGammas at hStep
        try dsimp only at hStep
        rw [hCmEq, hCdEq] at hStep
        have hBitCol : Nat.beq (Nat.land (Nat.shiftRight (khVec4096Get colMask t) s0) 1) 1 = true := by
          rw [h_testBit_beq, hCmBitT s0, hGetRS0]
          simp [hs0]
        rw [hBitCol] at hStep
        try dsimp only at hStep
        let cmNew := Nat.sub (khVec4096Get colMask t) (Nat.shiftLeft 1 s0)
        let cdNew := Nat.sub (khVec4096Get colDeg t) 1
        rw [(hV4096Set khPingBigNat hPingNat1 cmV t _).1,
            (hV4096Set khReifyNat hRNat1 cdV t _).1] at hStep
        try dsimp only at hStep
        have hCmNewEq : cmNew = khBitClear (khVec4096Get colMask t) s0 := by
          unfold khBitClear
          rw [hBitCol]
        have hCdNewEq : cdNew = (khTrieToList ((khTrieGet inT2 t).getD .empty)).length := by
          let cSub := (khTrieGet inT t).getD .empty
          have hcSubCan : IsCanonicalTrie cSub := h_sub_can inT t hCan2I
          have hcSubSome : (khTrieGet cSub s0).isSome = true := by
            have hGs0 : khTrieGet cSub s0 = some (khUnpackLcQ4 gPk) := by
              rw [h_get2_eq_sub inT t s0, hTrans s0 t]
              exact hOutF_s0t
            rw [hGs0]; rfl
          have hLen1 := hDelLen cSub s0 hcSubCan hcSubSome
          rw [← h_inT2_sub t ht_ne, ← hCdLenT] at hLen1
          change khVec4096Get colDeg t - 1 = (khTrieToList ((khTrieGet inT2 t).getD .empty)).length
          omega
        apply ih (khVec4096Set khPingBigNat cmV t cmNew) (khVec4096Set khReifyNat cdV t cdNew)
          hNdRest (fun p hp => hSub p (List.mem_cons_of_mem _ hp))
        · refine ⟨?_, ?_⟩
          · rw [(hV4096Set khPingBigNat hPingNat1 cmV t cmNew).2 ht_4096 t0 ht0_4096,
                if_neg ht_ne.symm]
            exact hT0.1
          · rw [(hV4096Set khReifyNat hRNat1 cdV t cdNew).2 ht_4096 t0 ht0_4096,
                if_neg ht_ne.symm]
            exact hT0.2
        · intro t' ht' ht'Mem
          have ht'_4096 : t' < 4096 := by omega
          have htt' : t' ≠ t := fun h => ht_not_mem (h ▸ ht'Mem)
          rw [(hV4096Set khPingBigNat hPingNat1 cmV t cmNew).2 ht_4096 t' ht'_4096,
              (hV4096Set khReifyNat hRNat1 cdV t cdNew).2 ht_4096 t' ht'_4096,
              if_neg htt', if_neg htt']
          exact hPend t' ht' (List.mem_cons_of_mem _ ht'Mem)
        · intro t' ht' ht'_ne ht'_not
          have ht'_4096 : t' < 4096 := by omega
          rw [(hV4096Set khPingBigNat hPingNat1 cmV t cmNew).2 ht_4096 t' ht'_4096,
              (hV4096Set khReifyNat hRNat1 cdV t cdNew).2 ht_4096 t' ht'_4096]
          by_cases htt' : t' = t
          · subst htt'
            rw [if_pos rfl, if_pos rfl, hCmNewEq, hCdNewEq]
            exact ⟨rfl, rfl⟩
          · rw [if_neg htt', if_neg htt']
            apply hCleared t' ht' ht'_ne
            simp [htt', ht'_not]
        · exact hStep
  obtain ⟨hGammasT0, hGammasOther⟩ := h_cg_ind gammas colMask0 colDeg0 hGammasNd
    (fun _ hp => hp)
    (by
      refine ⟨?_, ?_⟩
      · change khVec4096Get (khVec4096Set khPingBigNat colMask t0 0) t0 = 0
        rw [(hV4096Set khPingBigNat hPingNat1 colMask t0 0).2 ht0_4096 t0 ht0_4096, if_pos rfl]
      · change khVec4096Get (khVec4096Set khReifyNat colDeg t0 0) t0 = 0
        rw [(hV4096Set khReifyNat hRNat1 colDeg t0 0).2 ht0_4096 t0 ht0_4096, if_pos rfl])
    (by
      intro t ht htMem
      have ht_4096 : t < 4096 := by omega
      have ht_ne : t ≠ t0 := ((hGammasKey t).mp htMem).2
      refine ⟨?_, ?_⟩
      · change khVec4096Get (khVec4096Set khPingBigNat colMask t0 0) t = _
        rw [(hV4096Set khPingBigNat hPingNat1 colMask t0 0).2 ht0_4096 t ht_4096, if_neg ht_ne]
      · change khVec4096Get (khVec4096Set khReifyNat colDeg t0 0) t = _
        rw [(hV4096Set khReifyNat hRNat1 colDeg t0 0).2 ht0_4096 t ht_4096, if_neg ht_ne])
    (by
      intro t ht ht_ne ht_not
      have ht_4096 : t < 4096 := by omega
      have hNotSome : (khTrieGet rS0 t).isSome = false := by
        cases hS : (khTrieGet rS0 t).isSome
        · rfl
        · exfalso; exact ht_not ((hGammasKey t).mpr ⟨hS, ht_ne⟩)
      obtain ⟨_, hCmBitT, hCdLenT⟩ := hColCoup t ht
      refine ⟨?_, ?_⟩
      · change khVec4096Get (khVec4096Set khPingBigNat colMask t0 0) t = _
        rw [(hV4096Set khPingBigNat hPingNat1 colMask t0 0).2 ht0_4096 t ht_4096, if_neg ht_ne]
        symm
        apply h_bitClear_eq_self
        rw [hCmBitT s0, hNotSome, Bool.and_false]
      · change khVec4096Get (khVec4096Set khReifyNat colDeg t0 0) t = _
        rw [(hV4096Set khReifyNat hRNat1 colDeg t0 0).2 ht0_4096 t ht_4096, if_neg ht_ne]
        have hOutNone : khTrieGet2 outF s0 t = none := by
          cases hO : khTrieGet2 outF s0 t with
          | none => rfl
          | some lc =>
              exfalso
              obtain ⟨_, _, hEntryS0, _, _, _, _⟩ := hRowCoup s0 hs0
              obtain ⟨pk, hPk, _⟩ := (hEntryS0 t).2 lc hO
              rw [hPk] at hNotSome
              cases hNotSome
        let cSub := (khTrieGet inT t).getD .empty
        have hcSubCan : IsCanonicalTrie cSub := h_sub_can inT t hCan2I
        have hcSubSet : khTrieSet cSub s0 none = cSub := by
          apply hTrieExt _ _ (hCanSet cSub s0 none hcSubCan) hcSubCan
          intro s
          rw [hGetSet cSub s0 none s]
          by_cases hs : s = s0
          · rw [hs, if_pos rfl, h_get2_eq_sub inT t s0, hTrans s0 t, hOutNone]
          · rw [if_neg hs]
        rw [h_inT2_sub t ht_ne, hcSubSet]
        exact hCdLenT)
    hCG
  
  have hDeltasNd : (deltas.map Prod.fst).Nodup :=
    h_nodup_map_filter Prod.fst (fun p => !Nat.beq p.1 s0) colT0 (hToListSpec colT0Trie hColCan).1
  have hDeltasMem : ∀ s dPk : ℕ,
      (s, dPk) ∈ deltas ↔ s < nS ∧ khTrieGet (khVec4096Get outPk s) t0 = some dPk ∧ s ≠ s0 := by
    intro s dPk
    change (s, dPk) ∈ colT0.filter (fun p => !Nat.beq p.1 s0) ↔ _
    rw [List.mem_filter, (hToListSpec colT0Trie hColCan).2 s dPk, hColGet s, h_not_beq_true s s0]
    by_cases hs : s < nS <;> simp [hs]
  have hDeltasKey : ∀ s : ℕ, s < nS →
      (s ∈ deltas.map Prod.fst ↔ (khTrieGet (khVec4096Get outPk s) t0).isSome = true ∧ s ≠ s0) := by
    intro s hs
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨s', dPk⟩, hMem, hEq⟩
      cases hEq
      obtain ⟨_, hG, hNe⟩ := (hDeltasMem s' dPk).mp hMem
      rw [hG]
      exact ⟨rfl, hNe⟩
    · rintro ⟨hSome, hNe⟩
      cases hG : khTrieGet (khVec4096Get outPk s) t0 with
      | none => rw [hG] at hSome; cases hSome
      | some dPk => exact ⟨(s, dPk), (hDeltasMem s dPk).mpr ⟨hs, hG, hNe⟩, rfl⟩
  have h_cd_ind : ∀ (ds : List (ℕ × ℕ))
      (oV : KhVec4096 (KhNatTrie ℕ)) (prV : KhVec4096 (KhNatTrie ℤ))
      (rdV : KhVec4096 ℕ) (rneM hpM : ℕ),
      (ds.map Prod.fst).Nodup →
      (∀ p ∈ ds, p ∈ deltas) →
      (rneM < 2 ^ nS ∧ hpM < 2 ^ nS) →
      (khVec4096Get oV s0 = .empty ∧ khVec4096Get prV s0 = .empty ∧
       khVec4096Get rdV s0 = 0 ∧ rneM.testBit s0 = false ∧ hpM.testBit s0 = false) →
      (∀ s < nS, s ∈ ds.map Prod.fst →
        khVec4096Get oV s = khVec4096Get outPk s ∧
        khVec4096Get prV s = khVec4096Get pivRow s ∧
        khVec4096Get rdV s = khVec4096Get rowDeg s ∧
        rneM.testBit s = rowNeMask.testBit s ∧
        hpM.testBit s = hasPivMask.testBit s) →
      (∀ s < nS, s ≠ s0 → s ∉ ds.map Prod.fst →
        khVec4096Get oV s = khTrieSet (khVec4096Get outPk s) t0 none ∧
        khVec4096Get prV s = khTrieSet (khVec4096Get pivRow s) t0 none ∧
        khVec4096Get rdV s = (khTrieToList (khVec4096Get oV s)).length ∧
        rneM.testBit s = !(khTrieIsNil (khVec4096Get oV s)) ∧
        hpM.testBit s = !(khTrieIsNil (khVec4096Get prV s))) →
      khV3ClearDeltas t0 ds oV prV rdV rneM hpM =
        some (outPk2, pivRow2, rowDeg2, rowNe2, hasPiv2) →
      (rowNe2 < 2 ^ nS ∧ hasPiv2 < 2 ^ nS) ∧
      (khVec4096Get outPk2 s0 = .empty ∧ khVec4096Get pivRow2 s0 = .empty ∧
       khVec4096Get rowDeg2 s0 = 0 ∧ rowNe2.testBit s0 = false ∧ hasPiv2.testBit s0 = false) ∧
      (∀ s < nS, s ≠ s0 →
        khVec4096Get outPk2 s = khTrieSet (khVec4096Get outPk s) t0 none ∧
        khVec4096Get pivRow2 s = khTrieSet (khVec4096Get pivRow s) t0 none ∧
        khVec4096Get rowDeg2 s = (khTrieToList (khVec4096Get outPk2 s)).length ∧
        rowNe2.testBit s = !(khTrieIsNil (khVec4096Get outPk2 s)) ∧
        hasPiv2.testBit s = !(khTrieIsNil (khVec4096Get pivRow2 s))) := by
    intro ds
    induction ds with
    | nil =>
        intro oV prV rdV rneM hpM _ _ hBnd hS0 _ hCleared hStep
        unfold khV3ClearDeltas at hStep
        injection hStep with hTup
        injection hTup with hO hTup1
        injection hTup1 with hPr hTup2
        injection hTup2 with hRd hTup3
        injection hTup3 with hRne hHp
        subst hO; subst hPr; subst hRd; subst hRne; subst hHp
        refine ⟨hBnd, hS0, fun s hs hs_ne => hCleared s hs hs_ne ?_⟩
        simp
    | cons d dsRest ih =>
        rcases d with ⟨s, dPk⟩
        intro oV prV rdV rneM hpM hNd hSub hBnd hS0 hPend hCleared hStep
        rw [List.map_cons, List.nodup_cons] at hNd
        obtain ⟨hs_not_mem, hNdRest⟩ := hNd
        have hMemD : (s, dPk) ∈ deltas := hSub (s, dPk) List.mem_cons_self
        obtain ⟨hs, hGetS, hs_ne⟩ := (hDeltasMem s dPk).mp hMemD
        have hs_4096 : s < 4096 := by omega
        obtain ⟨hoEq, hprEq, hrdEq, hrneEq, hhpEq⟩ := hPend s hs (by simp)
        obtain ⟨hCanOutS, hCanPivS, _, _, hDegS, hRneS, hHpS⟩ := hRowCoup s hs
        unfold khV3ClearDeltas at hStep
        try dsimp only at hStep
        rw [hoEq, hprEq, hrdEq] at hStep
        have hFastSome : (khTrieGetFast (khVec4096Get outPk s) t0).isSome = true := by
          rw [hGetFast, hGetS]; rfl
        rw [hFastSome] at hStep
        try dsimp only at hStep
        rw [(hStrictSet khPingBigNat hPingNat1 (khVec4096Get outPk s) t0 none).1,
            (hStrictSet khReifyInt hRInt1 (khVec4096Get pivRow s) t0 none).1] at hStep
        try dsimp only at hStep
        let rTr' := khTrieSet (khVec4096Get outPk s) t0 none
        let prTr' := khTrieSet (khVec4096Get pivRow s) t0 none
        let rdNew := Nat.sub (khVec4096Get rowDeg s) 1
        let rneNext := match Nat.beq rdNew 0 with | true => khBitClear rneM s | false => rneM
        let hpNext := match khTrieIsNil prTr' with | true => khBitClear hpM s | false => hpM
        have hrneDef : rneNext =
            (match Nat.beq rdNew 0 with | true => khBitClear rneM s | false => rneM) := rfl
        have hhpDef : hpNext =
            (match khTrieIsNil prTr' with | true => khBitClear hpM s | false => hpM) := rfl
        rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s _).1,
            (hV4096Set khReifyTrie (fun a => hRTrie a) prV s _).1,
            (hV4096Set khReifyNat hRNat1 rdV s _).1,
            hPingNat1, hPingNat1] at hStep
        try dsimp only at hStep
        have hCanRTr' : IsCanonicalTrie rTr' := hCanSet (khVec4096Get outPk s) t0 none hCanOutS
        have hRdNewEq : rdNew = (khTrieToList rTr').length := by
          have hLen1 := hDelLen (khVec4096Get outPk s) t0 hCanOutS (by rw [hGetS]; rfl)
          rw [← hDegS] at hLen1
          change (khTrieToList rTr').length + 1 = khVec4096Get rowDeg s at hLen1
          change khVec4096Get rowDeg s - 1 = (khTrieToList rTr').length
          omega
        have hRneProps : rneNext < 2 ^ nS ∧
            (∀ j : ℕ, j ≠ s → rneNext.testBit j = rneM.testBit j) ∧
            rneNext.testBit s = !(khTrieIsNil rTr') := by
          rw [hrneDef]
          cases hBeqRd : Nat.beq rdNew 0
          · refine ⟨hBnd.1, fun _ _ => rfl, ?_⟩
            have hOutNeEmp : khVec4096Get outPk s ≠ .empty := by
              intro hE
              rw [hE, h_get_empty t0] at hGetS
              cases hGetS
            have hOutNilF : khTrieIsNil (khVec4096Get outPk s) = false :=
              (h_isNil_iff (khVec4096Get outPk s)).2.mpr hOutNeEmp
            have hRTrNeEmp : rTr' ≠ .empty := by
              intro hE'
              have hRd0 : rdNew = 0 := by rw [hRdNewEq, hE', h_toList_empty]; rfl
              rw [hRd0] at hBeqRd
              cases hBeqRd
            have hRTrNilF : khTrieIsNil rTr' = false := (h_isNil_iff rTr').2.mpr hRTrNeEmp
            rw [hrneEq, hRneS, hOutNilF, hRTrNilF]
          · refine ⟨h_bitClear_lt hBnd.1, ?_, ?_⟩
            · intro j hj
              rw [(hBitSetClear rneM s j).2, if_neg hj]
            · rw [(hBitSetClear rneM s s).2, if_pos rfl]
              have hRd0 : rdNew = 0 := Nat.beq_eq.mp hBeqRd
              rw [hRdNewEq] at hRd0
              have hRTrEmp : rTr' = .empty := h_empty_of_toList_len_zero rTr' hCanRTr' hRd0
              rw [(h_isNil_iff rTr').1.mpr hRTrEmp]
              rfl
        have hHpProps : hpNext < 2 ^ nS ∧
            (∀ j : ℕ, j ≠ s → hpNext.testBit j = hpM.testBit j) ∧
            hpNext.testBit s = !(khTrieIsNil prTr') := by
          rw [hhpDef]
          cases hPrNil : khTrieIsNil prTr'
          · refine ⟨hBnd.2, fun _ _ => rfl, ?_⟩
            have hPrTrNeEmp : prTr' ≠ .empty := (h_isNil_iff prTr').2.mp hPrNil
            have hPivNeEmp : khVec4096Get pivRow s ≠ .empty := by
              intro hE
              apply hPrTrNeEmp
              change khTrieSet (khVec4096Get pivRow s) t0 none = .empty
              rw [hE]
              exact h_set_empty_none t0
            have hPivNilF : khTrieIsNil (khVec4096Get pivRow s) = false :=
              (h_isNil_iff (khVec4096Get pivRow s)).2.mpr hPivNeEmp
            rw [hhpEq, hHpS, hPivNilF]
          · refine ⟨h_bitClear_lt hBnd.2, ?_, ?_⟩
            · intro j hj
              rw [(hBitSetClear hpM s j).2, if_neg hj]
            · rw [(hBitSetClear hpM s s).2, if_pos rfl]
              rfl
        apply ih
          (khVec4096Set khReifyTrie oV s rTr')
          (khVec4096Set khReifyTrie prV s prTr')
          (khVec4096Set khReifyNat rdV s rdNew)
          rneNext hpNext
          hNdRest (fun p hp => hSub p (List.mem_cons_of_mem _ hp))
          ⟨hRneProps.1, hHpProps.1⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s rTr').2 hs_4096 s0 hs0_4096,
                if_neg hs_ne.symm]
            exact hS0.1
          · rw [(hV4096Set khReifyTrie (fun a => hRTrie a) prV s prTr').2 hs_4096 s0 hs0_4096,
                if_neg hs_ne.symm]
            exact hS0.2.1
          · rw [(hV4096Set khReifyNat hRNat1 rdV s rdNew).2 hs_4096 s0 hs0_4096,
                if_neg hs_ne.symm]
            exact hS0.2.2.1
          · rw [hRneProps.2.1 s0 hs_ne.symm]
            exact hS0.2.2.2.1
          · rw [hHpProps.2.1 s0 hs_ne.symm]
            exact hS0.2.2.2.2
        · intro s' hs' hs'Mem
          have hs'_4096 : s' < 4096 := by omega
          have hss' : s' ≠ s := fun h => hs_not_mem (h ▸ hs'Mem)
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s rTr').2 hs_4096 s' hs'_4096,
              (hV4096Set khReifyTrie (fun a => hRTrie a) prV s prTr').2 hs_4096 s' hs'_4096,
              (hV4096Set khReifyNat hRNat1 rdV s rdNew).2 hs_4096 s' hs'_4096,
              if_neg hss', if_neg hss', if_neg hss',
              hRneProps.2.1 s' hss', hHpProps.2.1 s' hss']
          exact hPend s' hs' (List.mem_cons_of_mem _ hs'Mem)
        · intro s' hs' hs'_ne hs'_not
          have hs'_4096 : s' < 4096 := by omega
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) oV s rTr').2 hs_4096 s' hs'_4096,
              (hV4096Set khReifyTrie (fun a => hRTrie a) prV s prTr').2 hs_4096 s' hs'_4096,
              (hV4096Set khReifyNat hRNat1 rdV s rdNew).2 hs_4096 s' hs'_4096]
          by_cases hss' : s' = s
          · subst hss'
            rw [if_pos rfl, if_pos rfl, if_pos rfl]
            exact ⟨rfl, rfl, hRdNewEq, hRneProps.2.2, hHpProps.2.2⟩
          · rw [if_neg hss', if_neg hss', if_neg hss',
                hRneProps.2.1 s' hss', hHpProps.2.1 s' hss']
            apply hCleared s' hs' hs'_ne
            simp [hss', hs'_not]
        · exact hStep
  obtain ⟨⟨hRNe2Lt, hHp2Lt⟩, hDeltasS0, hDeltasOther⟩ :=
    h_cd_ind deltas outPk1 pivRow1 rowDeg1 rowNe1 hasPiv1 hDeltasNd
      (fun _ hp => hp)
      ⟨h_bitClear_lt hRNeLt, h_bitClear_lt hHpLt⟩
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change khVec4096Get (khVec4096Set khReifyTrie outPk s0 .empty) s0 = .empty
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) outPk s0 .empty).2 hs0_4096 s0 hs0_4096, if_pos rfl]
        · change khVec4096Get (khVec4096Set khReifyTrie pivRow s0 .empty) s0 = .empty
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) pivRow s0 .empty).2 hs0_4096 s0 hs0_4096, if_pos rfl]
        · change khVec4096Get (khVec4096Set khReifyNat rowDeg s0 0) s0 = 0
          rw [(hV4096Set khReifyNat hRNat1 rowDeg s0 0).2 hs0_4096 s0 hs0_4096, if_pos rfl]
        · change (khBitClear rowNeMask s0).testBit s0 = false
          rw [(hBitSetClear rowNeMask s0 s0).2, if_pos rfl]
        · change (khBitClear hasPivMask s0).testBit s0 = false
          rw [(hBitSetClear hasPivMask s0 s0).2, if_pos rfl])
      (by
        intro s hs hsMem
        have hs_4096 : s < 4096 := by omega
        have hs_ne : s ≠ s0 := ((hDeltasKey s hs).mp hsMem).2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change khVec4096Get (khVec4096Set khReifyTrie outPk s0 .empty) s = _
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) outPk s0 .empty).2 hs0_4096 s hs_4096, if_neg hs_ne]
        · change khVec4096Get (khVec4096Set khReifyTrie pivRow s0 .empty) s = _
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) pivRow s0 .empty).2 hs0_4096 s hs_4096, if_neg hs_ne]
        · change khVec4096Get (khVec4096Set khReifyNat rowDeg s0 0) s = _
          rw [(hV4096Set khReifyNat hRNat1 rowDeg s0 0).2 hs0_4096 s hs_4096, if_neg hs_ne]
        · change (khBitClear rowNeMask s0).testBit s = _
          rw [(hBitSetClear rowNeMask s0 s).2, if_neg hs_ne]
        · change (khBitClear hasPivMask s0).testBit s = _
          rw [(hBitSetClear hasPivMask s0 s).2, if_neg hs_ne])
      (by
        intro s hs hs_ne hs_not
        have hs_4096 : s < 4096 := by omega
        obtain ⟨hCanOutS, hCanPivS, _, hPivIffS, hDegS, hRneS, hHpS⟩ := hRowCoup s hs
        have hOutNone : khTrieGet (khVec4096Get outPk s) t0 = none := by
          cases hO : khTrieGet (khVec4096Get outPk s) t0 with
          | none => rfl
          | some pk =>
              exfalso
              exact hs_not ((hDeltasKey s hs).mpr ⟨by rw [hO]; rfl, hs_ne⟩)
        have hPivNone : khTrieGet (khVec4096Get pivRow s) t0 = none := by
          cases hP : khTrieGet (khVec4096Get pivRow s) t0 with
          | none => rfl
          | some pf4 =>
              exfalso
              obtain ⟨pk, hPk, _⟩ := (hPivIffS t0 pf4).mp hP
              rw [hOutNone] at hPk
              cases hPk
        have hOutSetSelf : khVec4096Get outPk s = khTrieSet (khVec4096Get outPk s) t0 none := by
          apply hTrieExt _ _ hCanOutS (hCanSet _ t0 none hCanOutS)
          intro t
          rw [hGetSet _ t0 none t]
          by_cases ht : t = t0
          · rw [ht, if_pos rfl, hOutNone]
          · rw [if_neg ht]
        have hPivSetSelf : khVec4096Get pivRow s = khTrieSet (khVec4096Get pivRow s) t0 none := by
          apply hTrieExt _ _ hCanPivS (hCanSet _ t0 none hCanPivS)
          intro t
          rw [hGetSet _ t0 none t]
          by_cases ht : t = t0
          · rw [ht, if_pos rfl, hPivNone]
          · rw [if_neg ht]
        have ho1Eq : khVec4096Get outPk1 s = khVec4096Get outPk s := by
          change khVec4096Get (khVec4096Set khReifyTrie outPk s0 .empty) s = _
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) outPk s0 .empty).2 hs0_4096 s hs_4096, if_neg hs_ne]
        have hpr1Eq : khVec4096Get pivRow1 s = khVec4096Get pivRow s := by
          change khVec4096Get (khVec4096Set khReifyTrie pivRow s0 .empty) s = _
          rw [(hV4096Set khReifyTrie (fun a => hRTrie a) pivRow s0 .empty).2 hs0_4096 s hs_4096, if_neg hs_ne]
        have hrd1Eq : khVec4096Get rowDeg1 s = khVec4096Get rowDeg s := by
          change khVec4096Get (khVec4096Set khReifyNat rowDeg s0 0) s = _
          rw [(hV4096Set khReifyNat hRNat1 rowDeg s0 0).2 hs0_4096 s hs_4096, if_neg hs_ne]
        have hrne1Eq : rowNe1.testBit s = rowNeMask.testBit s := by
          change (khBitClear rowNeMask s0).testBit s = _
          rw [(hBitSetClear rowNeMask s0 s).2, if_neg hs_ne]
        have hhp1Eq : hasPiv1.testBit s = hasPivMask.testBit s := by
          change (khBitClear hasPivMask s0).testBit s = _
          rw [(hBitSetClear hasPivMask s0 s).2, if_neg hs_ne]
        rw [ho1Eq, hpr1Eq, hrd1Eq, hrne1Eq, hhp1Eq]
        exact ⟨hOutSetSelf, hPivSetSelf, hDegS, hRneS, hHpS⟩)
      hCD
  
  have h_outPk2_get : ∀ s : ℕ, s < nS → ∀ t : ℕ,
      khTrieGet (khVec4096Get outPk2 s) t =
        if s = s0 ∨ t = t0 then none else khTrieGet (khVec4096Get outPk s) t := by
    intro s hs t
    by_cases hs_s0 : s = s0
    · rw [hs_s0, hDeltasS0.1, h_get_empty t, if_pos (Or.inl rfl)]
    · rw [(hDeltasOther s hs hs_s0).1, hGetSet _ t0 none t]
      by_cases ht_t0 : t = t0 <;> simp [hs_s0, ht_t0]
  refine ⟨hnS_le, hnT_le,
    hCanSet aliveS s0 none hCanAliveS,
    hCanSet aliveT t0 none hCanAliveT,
    hCan2OutF2, hCan2InT2,
    h_bitClear_lt hASLt, h_bitClear_lt hATLt,
    hRNe2Lt, hHp2Lt,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    change (khBitClear aliveSMask s0).testBit s = (khTrieGet (khTrieSet aliveS s0 none) s).getD false
    rw [(hBitSetClear aliveSMask s0 s).2, hGetSet aliveS s0 none s]
    by_cases hs : s = s0
    · simp [hs]
    · simp [hs, hBitS s]
  · intro t
    change (khBitClear aliveTMask t0).testBit t = (khTrieGet (khTrieSet aliveT t0 none) t).getD false
    rw [(hBitSetClear aliveTMask t0 t).2, hGetSet aliveT t0 none t]
    by_cases ht : t = t0
    · simp [ht]
    · simp [ht, hBitT t]
  · intro s t
    rw [hInT2_get t s, hOutF2_get s t, hTrans s t]
    by_cases hs : s = s0 <;> by_cases ht : t = t0 <;> simp [hs, ht]
  · intro s t lc hG
    rw [hOutF2_get s t] at hG
    by_cases hCross : s = s0 ∨ t = t0
    · rw [if_pos hCross] at hG; cases hG
    · rw [if_neg hCross] at hG
      have hs_ne : s ≠ s0 := fun h => hCross (Or.inl h)
      have ht_ne : t ≠ t0 := fun h => hCross (Or.inr h)
      obtain ⟨hs, ht, hAS, hAT, hLc⟩ := hEdgeBounds s t lc hG
      refine ⟨hs, ht, ?_, ?_, hLc⟩
      · change (khTrieGet (khTrieSet aliveS s0 none) s).getD false = true
        rw [hGetSet aliveS s0 none s, if_neg hs_ne]
        exact hAS
      · change (khTrieGet (khTrieSet aliveT t0 none) t).getD false = true
        rw [hGetSet aliveT t0 none t, if_neg ht_ne]
        exact hAT
  · intro s hs
    by_cases hs_s0 : s = s0
    · rw [hs_s0]
      obtain ⟨ho2S0, hpr2S0, hrd2S0, hrne2S0, hhp2S0⟩ := hDeltasS0
      rw [ho2S0, hpr2S0, hrd2S0, hrne2S0, hhp2S0]
      refine ⟨hCanEmpty, hCanEmpty, ?_, ?_, ?_, rfl, rfl⟩
      · intro t
        refine ⟨?_, ?_⟩
        · intro pk hPk
          rw [h_get_empty t] at hPk
          cases hPk
        · intro lc hLc
          rw [hOutF2_get s0 t, if_pos (Or.inl rfl)] at hLc
          cases hLc
      · intro t pf4
        constructor
        · intro hPf
          rw [h_get_empty t] at hPf
          cases hPf
        · rintro ⟨pk, hPk, _⟩
          rw [h_get_empty t] at hPk
          cases hPk
      · rw [h_toList_empty]; rfl
    · obtain ⟨hOut2S, hPiv2S, hDeg2S, hRne2S, hHp2S⟩ := hDeltasOther s hs hs_s0
      obtain ⟨hCanOutS, hCanPivS, hEntryS, hPivIffS, _, _, _⟩ := hRowCoup s hs
      refine ⟨by rw [hOut2S]; exact hCanSet _ t0 none hCanOutS,
              by rw [hPiv2S]; exact hCanSet _ t0 none hCanPivS,
              ?_, ?_, hDeg2S, hRne2S, hHp2S⟩
      · intro t
        rw [hOut2S, hGetSet _ t0 none t, hOutF2_get s t]
        by_cases ht_t0 : t = t0
        · rw [ht_t0, if_pos rfl, if_pos (Or.inr rfl)]
          refine ⟨?_, ?_⟩
          · intro _ h; cases h
          · intro _ h; cases h
        · have hNotCross : ¬(s = s0 ∨ t = t0) := by simp [hs_s0, ht_t0]
          rw [if_neg ht_t0, if_neg hNotCross]
          exact hEntryS t
      · intro t pf4
        rw [hPiv2S, hOut2S, hGetSet _ t0 none t, hGetSet _ t0 none t]
        by_cases ht_t0 : t = t0
        · rw [ht_t0]
          simp
        · rw [if_neg ht_t0, if_neg ht_t0]
          exact hPivIffS t pf4
  · intro t ht
    by_cases ht_t0 : t = t0
    · rw [ht_t0, hGammasT0.1, hGammasT0.2]
      refine ⟨by omega, ?_, ?_⟩
      · intro s
        have hZeroBit : (0 : ℕ).testBit s = false := by simp
        rw [hZeroBit]
        by_cases hs : s < nS
        · rw [h_outPk2_get s hs t0, if_pos (Or.inr rfl)]
          simp
        · simp [hs]
      · change 0 = (khTrieToList ((khTrieGet (khTrieSet inT1 t0 none) t0).getD .empty)).length
        rw [hGetSet inT1 t0 none t0, if_pos rfl]
        change 0 = (khTrieToList (.empty : KhNatTrie KhCobLinComb)).length
        rw [h_toList_empty]
        rfl
    · obtain ⟨hCm1T, hCd1T⟩ := hGammasOther t ht ht_t0
      obtain ⟨hCmLtT, hCmBitT, _⟩ := hColCoup t ht
      refine ⟨by rw [hCm1T]; exact h_bitClear_lt hCmLtT, ?_, hCd1T⟩
      intro s
      rw [hCm1T, (hBitSetClear (khVec4096Get colMask t) s0 s).2]
      by_cases hs_s0 : s = s0
      · rw [hs_s0, if_pos rfl, h_outPk2_get s0 hs0 t, if_pos (Or.inl rfl)]
        simp
      · rw [if_neg hs_s0, hCmBitT s]
        by_cases hs : s < nS
        · have hNotCross : ¬(s = s0 ∨ t = t0) := by simp [hs_s0, ht_t0]
          rw [h_outPk2_get s hs t, if_neg hNotCross]
        · simp [hs]


theorem kh_elim_v3_build_gop_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    KhElimPickAndColSpec → KhElimQ4SchurSpec →
    ∀ (nS nT nMs : ℕ) (mVec : KhVec256 KhMatching)
      (idHVec idH1Vec : KhVec4096 (ℕ × ℤ)) (midPiv : ℕ)
      (gammas deltas : List (ℕ × ℕ))
      (tCache : KhFastTopoCache) (vCache : KhFastValCache)
      (compCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))))
      (activeMsMask : ℕ) (activeM01ByMs : KhVec256 ℕ)
      (dExtracted : List (ℕ × ℕ × List (ℕ × ℤ)))
      (gOpVec : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
      (tCache' : KhFastTopoCache) (vCache' : KhFastValCache),
      nMs ≤ 256 →
      midPiv < nMs →
      (∀ s < nS, (khVec4096Get idHVec s).1 < nMs) →
      (∀ t < nT, (khVec4096Get idH1Vec t).1 < nMs) →
      (gammas.map Prod.fst).Nodup →
      (∀ t gPk, (t, gPk) ∈ gammas → t < nT ∧ IsValidQ4Word gPk ∧ gPk ≠ khZeroLc64) →
      (∀ s dPk, (s, dPk) ∈ deltas → s < nS ∧ IsValidQ4Word dPk ∧ dPk ≠ khZeroLc64) →
      KhElimCachesValid nMs mVec tCache vCache compCache →
      khV3ExtractDeltas idHVec deltas 0 (khVec256Const 0) [] =
        some (activeMsMask, activeM01ByMs, dExtracted) →
      let ugRaw := gammas.foldl (fun acc (t, gPk) =>
        khInsertGammaGroup (khVec4096Get idH1Vec t).1 gPk t acc) []
      let ugList := ugRaw.map (fun (midT, gPk, ts) => (midT, khExtractLanes gPk, ts))
      khV3BuildGOpMs mVec midPiv (khVec256Get mVec midPiv) activeM01ByMs ugList
        256 activeMsMask (khVec256Const []) tCache vCache =
        some (gOpVec, tCache', vCache') →
      dExtracted = deltas.map (fun p => (p.1, (khVec4096Get idHVec p.1).1, khExtractLanes p.2)) ∧
      (∀ s dPk, (s, dPk) ∈ deltas →
        let msId := (khVec4096Get idHVec s).1
        activeMsMask.testBit msId = true ∧
        ∀ m01 v4, (m01, v4) ∈ khExtractLanes dPk →
          (khVec256Get activeM01ByMs msId).testBit m01 = true) ∧
      KhElimCachesValid nMs mVec tCache' vCache' compCache ∧
      KhValidGOpVec nMs mVec idH1Vec midPiv gammas activeMsMask activeM01ByMs gOpVec :=
by
  
  have hDiv4Zero : ∀ x : ℚ, 0 = x / 4 → x = 0 := by
    intro x hx; linarith
  have hMul4Zero : ∀ r : ℚ, (0 : ℚ) = 4 * r → r = 0 := by
    intro r hr; linarith
  have hIntZeroMul : ∀ x : ℚ, ((0 : ℤ) : ℚ) * x = 0 := by
    intro x; rw [Int.cast_zero, zero_mul]
  have hIntBoundOfNatAbs : ∀ (z : ℤ) (d : ℕ), z.natAbs ≤ d → d ≤ 16000 → -30000 ≤ z ∧ z ≤ 30000 := by
    intro z d h1 h2; omega
  have hLeOfAddOneEq : ∀ a b k : ℕ, a + 1 = b → b ≤ k + 1 → a ≤ k :=
    fun _ _ _ hEq hLe => Nat.le_of_succ_le_succ (by rw [← hEq] at hLe; exact hLe)
  have hMulListSum : ∀ (c : ℚ) (xs : List ℚ),
      c * xs.sum = (xs.map (fun x => c * x)).sum := by
    intro c xs
    induction xs with
    | nil => simp only [List.sum_nil, List.map_nil, mul_zero]
    | cons x xs ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
  have hLorTestBit : ∀ (a b j : ℕ),
      (Nat.lor a (Nat.shiftLeft 1 b)).testBit j = (a.testBit j || decide (j = b)) := by
    intro a b j
    change (a ||| (1 <<< b)).testBit j = (a.testBit j || decide (j = b))
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    congr 1
    by_cases hjb : j = b
    · subst hjb
      have h0 : (1 : ℕ).testBit 0 = true := by decide
      simp [h0]
    · by_cases hlt : j < b
      · have hng : ¬(j ≥ b) := by omega
        simp [hjb, hng]
      · have hge : j ≥ b := by omega
        have h1lt : 1 < 2 ^ (j - b) :=
          lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have htb0 : (1 : ℕ).testBit (j - b) = false := Nat.testBit_lt_two_pow h1lt
        simp [hjb, hge, htb0]
  have hLorLt : ∀ (a b B : ℕ), a < 2 ^ B → b < B →
      Nat.lor a (Nat.shiftLeft 1 b) < 2 ^ B := by
    intro a b B ha hb
    let c := Nat.lor a (Nat.shiftLeft 1 b)
    have hAnd : c &&& (2 ^ B - 1) = c := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < B
      · rw [decide_eq_true hj, Bool.and_true]
      · have hBge : B ≤ j := Nat.le_of_not_lt hj
        have haLt : a < 2 ^ j :=
          lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hBge)
        have haBit : a.testBit j = false := Nat.testBit_lt_two_pow haLt
        have hne : j ≠ b := by omega
        have hcBit : c.testBit j = false := by
          dsimp only [c]
          rw [hLorTestBit, haBit, decide_eq_false hne, Bool.false_or]
        rw [hcBit, Bool.false_and]
    rw [Nat.and_two_pow_sub_one_eq_mod] at hAnd
    change c < 2 ^ B
    rw [← hAnd]
    exact Nat.mod_lt c (Nat.two_pow_pos B)
  have hFoldM01 : ∀ (B : ℕ) (ls : List (ℕ × ℤ)) (cur : ℕ),
      (∀ p ∈ ls, p.1 < B) →
      cur < 2 ^ B →
      let res := ls.foldl (fun mAcc lp => Nat.lor mAcc (Nat.shiftLeft 1 lp.1)) cur
      res < 2 ^ B ∧
      (∀ k, cur.testBit k = true → res.testBit k = true) ∧
      (∀ m01 v4, (m01, v4) ∈ ls → res.testBit m01 = true) := by
    intro B ls
    induction ls with
    | nil =>
        intro cur _ hCur
        exact ⟨hCur, fun _ h => h, fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | cons hd tl ih =>
        rcases hd with ⟨m0, v0⟩
        intro cur hLs hCur
        have hm0 : m0 < B := hLs (m0, v0) List.mem_cons_self
        have hTl : ∀ p ∈ tl, p.1 < B := fun p hp => hLs p (List.mem_cons_of_mem _ hp)
        let cur' := Nat.lor cur (Nat.shiftLeft 1 m0)
        have hCur'Lt : cur' < 2 ^ B := hLorLt cur m0 B hCur hm0
        obtain ⟨hResLt, hResMono, hResTl⟩ := ih cur' hTl hCur'Lt
        refine ⟨hResLt, ?_, ?_⟩
        · intro k hk
          apply hResMono k
          dsimp only [cur']
          rw [hLorTestBit, hk, Bool.true_or]
        · intro m01 v4 hMem
          rcases List.mem_cons.mp hMem with hEq | hInTl
          · cases hEq
            apply hResMono m0
            dsimp only [cur']
            rw [hLorTestBit, decide_eq_true rfl, Bool.or_true]
          · exact hResTl m01 v4 hInTl
  
  obtain ⟨z64, hz64⟩ : ∃ z : ℕ, khZeroLc64 = z := ⟨_, rfl⟩
  have hEDNil : ∀ (idHV : KhVec4096 (ℕ × ℤ)) (msM : ℕ) (m01V : KhVec256 ℕ)
      (acc : List (ℕ × ℕ × List (ℕ × ℤ))),
      khV3ExtractDeltas idHV [] msM m01V acc = some (msM, m01V, acc.reverse) :=
    fun _ _ _ _ => rfl
  have hEDCons : ∀ (idHV : KhVec4096 (ℕ × ℤ)) (s dPk : ℕ) (ds : List (ℕ × ℕ))
      (msM : ℕ) (m01V : KhVec256 ℕ) (acc : List (ℕ × ℕ × List (ℕ × ℤ))),
      khV3ExtractDeltas idHV ((s, dPk) :: ds) msM m01V acc =
        (let msId := (khVec4096Get idHV s).1
         let lanes := khExtractLanes dPk
         let curM01 := khVec256Get m01V msId
         let nextM01 := khFoldlOpt khPingBigNat (fun mAcc lp => Nat.lor mAcc (Nat.shiftLeft 1 lp.1)) curM01 lanes
         let msNext := Nat.lor msM (Nat.shiftLeft 1 msId)
         match khPingBigNat msNext, khVec256SetOpt khPingBigNat m01V msId nextM01 with
         | some msM', some m01V' =>
             khV3ExtractDeltas idHV ds msM' m01V' ((s, msId, lanes) :: acc)
         | _, _ => none) :=
    fun _ _ _ _ _ _ _ => rfl
  have hGLNil : ∀ (triK : ℕ) (topoOpt : Option (List KhCompSurfDesc)) (m01 accG devG : ℕ)
      (vCg : KhFastValCache),
      khV3GLaneLoop triK topoOpt m01 [] accG devG vCg =
        (match khPingBigNat accG, khReifyNat devG with
         | some aG, some dG => some (aG, dG, vCg)
         | _, _ => none) :=
    fun _ _ _ _ _ _ => rfl
  have hGLCons : ∀ (triK : ℕ) (topoOpt : Option (List KhCompSurfDesc)) (m01 m12 : ℕ) (v4_2 : ℤ)
      (glRest : List (ℕ × ℤ)) (accG devG : ℕ) (vCg : KhFastValCache),
      khV3GLaneLoop triK topoOpt m01 ((m12, v4_2) :: glRest) accG devG vCg =
        (let mmKey := Nat.lor (Nat.shiftLeft m01 6) m12
         let valStepOpt : Option ((ℕ × ℕ) × KhFastValCache) :=
           match khTrieGet2Fast vCg triK mmKey with
           | some wtPair => some (wtPair, vCg)
           | none =>
               let items := khEvalComposeTopo topoOpt m01 m12
               match khPackComposeItems items 0 0 with
               | none => none
               | some wtPair =>
                   match khStrictSet2ForceOpt (khReifyPair khPingBigNat khReifyNat) vCg triK mmKey (some wtPair) with
                   | some vCg' => some (wtPair, vCg')
                   | none => none
         match valStepOpt with
         | none => none
         | some ((w1024, wtSum), vCg') =>
             let mag2 := v4_2.natAbs
             let devG' := Nat.add devG (Nat.mul mag2 wtSum)
             match Nat.ble devG' 16000 with
             | false => none
             | true =>
                 let accG' :=
                   match khIntNonneg v4_2 with
                   | true => Nat.add accG (Nat.mul mag2 w1024)
                   | false => Nat.sub accG (Nat.mul mag2 w1024)
                 match khPingBigNat accG', khReifyNat devG' with
                 | some aGF, some dGF => khV3GLaneLoop triK topoOpt m01 glRest aGF dGF vCg'
                 | _, _ => none) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  have hM01Zero : ∀ (triK : ℕ) (topoOpt : Option (List KhCompSurfDesc)) (gLanes : List (ℕ × ℤ))
      (mMask : ℕ) (mAcc : List (ℕ × ℕ × ℕ)) (vCm : KhFastValCache),
      khV3M01Loop triK topoOpt gLanes 0 mMask mAcc vCm = some (mAcc, vCm) :=
    fun _ _ _ _ _ _ => rfl
  have hM01Succ : ∀ (triK : ℕ) (topoOpt : Option (List KhCompSurfDesc)) (gLanes : List (ℕ × ℤ))
      (kRem mMask : ℕ) (mAcc : List (ℕ × ℕ × ℕ)) (vCm : KhFastValCache),
      khV3M01Loop triK topoOpt gLanes (kRem + 1) mMask mAcc vCm =
        (match Nat.beq mMask 0 with
         | true => some (mAcc, vCm)
         | false =>
             let m01 := khCtzBin 6 mMask 0
             let mMaskNext := Nat.sub mMask (Nat.shiftLeft 1 m01)
             match khPingBigNat mMaskNext with
             | none => none
             | some mMask' =>
                 match khV3GLaneLoop triK topoOpt m01 gLanes z64 0 vCm with
                 | none => none
                 | some (accG, devG, vCm') =>
                     let mAcc' :=
                       match Nat.beq accG z64 with
                       | true => mAcc
                       | false => (m01, accG, devG) :: mAcc
                     khV3M01Loop triK topoOpt gLanes kRem mMask' mAcc' vCm') := by
    intro triK topoOpt gLanes kRem mMask mAcc vCm
    rw [← hz64]
    rfl
  have hUGNil : ∀ (mVec : KhVec256 KhMatching) (midPiv : ℕ) (mPiv : KhMatching)
      (msId : ℕ) (mS : KhMatching) (m01MaskInit : ℕ)
      (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
      (tCu : KhFastTopoCache) (vCu : KhFastValCache),
      khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit [] gAcc tCu vCu = some (gAcc, tCu, vCu) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  have hUGCons : ∀ (mVec : KhVec256 KhMatching) (midPiv : ℕ) (mPiv : KhMatching)
      (msId : ℕ) (mS : KhMatching) (m01MaskInit mtId : ℕ)
      (gLanes : List (ℕ × ℤ)) (tList : List ℕ)
      (ugRest : List (ℕ × List (ℕ × ℤ) × List ℕ))
      (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
      (tCu : KhFastTopoCache) (vCu : KhFastValCache),
      khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit ((mtId, gLanes, tList) :: ugRest) gAcc tCu vCu =
        (let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
         let tpStepOpt : Option (Option (List KhCompSurfDesc) × KhFastTopoCache) :=
           match khTrieGetFast tCu triK with
           | some tp => some (tp, tCu)
           | none =>
               let mT := khVec256Get mVec mtId
               let tp := khBuildComposeTopo mS mPiv mT
               match khStrictSetForceOpt (khReifyOpt (khReifyHead some)) tCu triK (some tp) with
               | some tCu' => some (tp, tCu')
               | none => none
         match tpStepOpt with
         | none => none
         | some (topoOpt, tCu1) =>
             match khV3M01Loop triK topoOpt gLanes 64 m01MaskInit [] vCu with
             | none => none
             | some (m01List, vCu1) =>
                 let gAcc' :=
                   match m01List.isEmpty with
                   | true => gAcc
                   | false => (m01List, tList) :: gAcc
                 khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit ugRest gAcc' tCu1 vCu1) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hBGZero : ∀ (mVec : KhVec256 KhMatching) (midPiv : ℕ) (mPiv : KhMatching)
      (activeM01ByMs : KhVec256 ℕ) (ugL : List (ℕ × List (ℕ × ℤ) × List ℕ))
      (msMask : ℕ) (gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
      (tC : KhFastTopoCache) (vC : KhFastValCache),
      khV3BuildGOpMs mVec midPiv mPiv activeM01ByMs ugL 0 msMask gOpV tC vC = some (gOpV, tC, vC) :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  have hBGSucc : ∀ (mVec : KhVec256 KhMatching) (midPiv : ℕ) (mPiv : KhMatching)
      (activeM01ByMs : KhVec256 ℕ) (ugL : List (ℕ × List (ℕ × ℤ) × List ℕ))
      (mRem msMask : ℕ) (gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
      (tC : KhFastTopoCache) (vC : KhFastValCache),
      khV3BuildGOpMs mVec midPiv mPiv activeM01ByMs ugL (mRem + 1) msMask gOpV tC vC =
        (match Nat.beq msMask 0 with
         | true => some (gOpV, tC, vC)
         | false =>
             let msId := khCtzBin 8 msMask 0
             let msMaskNext := Nat.sub msMask (Nat.shiftLeft 1 msId)
             match khPingBigNat msMaskNext with
             | none => none
             | some msMask' =>
                 let mS := khVec256Get mVec msId
                 let m01MaskInit := khVec256Get activeM01ByMs msId
                 match khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit ugL [] tC vC with
                 | none => none
                 | some (msGOps, tC', vC') =>
                     match khVec256SetOpt (khReifyHead some) gOpV msId msGOps with
                     | some gOpV' =>
                         khV3BuildGOpMs mVec midPiv mPiv activeM01ByMs ugL mRem msMask' gOpV' tC' vC'
                     | none => none) :=
    fun _ _ _ _ _ _ _ _ _ _ => rfl
  
  intro hTF hData hPrim hPick hSchur
  rcases hTF with ⟨_, _, _, _, _, _, _, _, _, _, hToList, _⟩
  rcases hData with
    ⟨_, hRNat, _, _, _, _, _, _, _, _,
     _, hRComb, hRPair, hFoldlOpt, _, _, hV256Const, hV256Set, _, _,
     hGetFast, hGet2Fast, _, hStrictSet, hStrictSet2, _, _, _, _, hBitSetClear,
     _, _, hZeroEqWord, hZeroLane, _, _, hWordS16, _, hUnpackSpec, hExtractSpec,
     _⟩
  rcases hPrim with ⟨_, _, _, _, _, _, _, _, _, _, hEvalBuildTopo⟩
  rcases hPick with ⟨hCtzClear, _⟩
  rcases hSchur with ⟨hSchurUnpack, hSchurUg, hSchurCache, hSchurGLane, _, _⟩
  intro nS nT nMs mVec idHVec idH1Vec midPiv gammas deltas
    tCache vCache compCache activeMsMask activeM01ByMs dExtracted gOpVec tCache' vCache'
    hnMs hMidPiv hIdH hIdH1 hGammasNd hGammas hDeltas hCaches hED
  dsimp only
  intro hBG
  rw [hz64] at hZeroEqWord hZeroLane hUnpackSpec hGammas hDeltas
  let ugRaw := gammas.foldl (fun acc (t, gPk) =>
    khInsertGammaGroup (khVec4096Get idH1Vec t).1 gPk t acc) []
  let ugList := ugRaw.map (fun (midT, gPk, ts) => (midT, khExtractLanes gPk, ts))
  change khV3BuildGOpMs mVec midPiv (khVec256Get mVec midPiv) activeM01ByMs ugList
    256 activeMsMask (khVec256Const []) tCache vCache =
    some (gOpVec, tCache', vCache') at hBG
  
  have hSumExtract : ∀ (pk : ℕ), IsValidQ4Word pk → ∀ H : ℕ → ℚ,
      (((khExtractLanes pk).map (fun p => (p.2 : ℚ) * H p.1)).sum) =
        ∑ k ∈ Finset.range 64, (khLaneS16 pk k : ℚ) * H k := by
    intro pk hValid H
    obtain ⟨hPw, hMem⟩ := hExtractSpec pk hValid
    have hNd : ((khExtractLanes pk).map Prod.fst).Nodup :=
      List.pairwise_map.mpr (hPw.imp (fun hlt => Nat.ne_of_lt hlt))
    have hMapEq : (khExtractLanes pk).map (fun p => (p.2 : ℚ) * H p.1) =
        ((khExtractLanes pk).map Prod.fst).map (fun k => (khLaneS16 pk k : ℚ) * H k) := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨k, v4⟩ hp
      have hv : v4 = khLaneS16 pk k := ((hMem k v4).mp hp).2.2
      dsimp only [Function.comp]
      rw [hv]
    rw [hMapEq, ← List.sum_toFinset (fun k => (khLaneS16 pk k : ℚ) * H k) hNd]
    apply Finset.sum_subset
    · intro k hk
      rw [List.mem_toFinset, List.mem_map] at hk
      rcases hk with ⟨⟨k', v4⟩, hp, rfl⟩
      exact Finset.mem_range.mpr ((hMem k' v4).mp hp).1
    · intro k hk hNotMem
      have hk64 : k < 64 := Finset.mem_range.mp hk
      have hZero : khLaneS16 pk k = 0 := by
        by_contra hNe
        have hIn : (k, khLaneS16 pk k) ∈ khExtractLanes pk :=
          (hMem k (khLaneS16 pk k)).mpr ⟨hk64, hNe, rfl⟩
        apply hNotMem
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨(k, khLaneS16 pk k), hIn, rfl⟩
      rw [hZero]
      exact hIntZeroMul (H k)
  have hSumUnpack : ∀ (pk : ℕ), IsValidQ4Word pk → ∀ H : ℕ → ℚ,
      4 * (((khUnpackLcQ4 pk).map (fun p => khFracToRat p.2 * H p.1)).sum) =
        ∑ k ∈ Finset.range 64, (khLaneS16 pk k : ℚ) * H k := by
    intro pk hValid H
    obtain ⟨hZeroIffNil, _, hEvalUnpack, hCanonUnpack, _⟩ := hUnpackSpec pk hValid
    by_cases hPkZero : pk = z64
    · have hNil : khUnpackLcQ4 pk = [] := hZeroIffNil.mp hPkZero
      rw [hNil, List.map_nil, List.sum_nil, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [hPkZero, hZeroLane k]
      exact hIntZeroMul (H k)
    · obtain ⟨_, tr, hTrCanon, _, hEqToList⟩ := hCanonUnpack hPkZero
      have hNd : ((khUnpackLcQ4 pk).map Prod.fst).Nodup := by
        rw [hEqToList]
        exact (hToList tr hTrCanon).1
      rw [hMulListSum]
      have hMapEq : ((khUnpackLcQ4 pk).map (fun p => khFracToRat p.2 * H p.1)).map (fun x => 4 * x) =
          ((khUnpackLcQ4 pk).map Prod.fst).map (fun k => (khLaneS16 pk k : ℚ) * H k) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        rintro ⟨k, v⟩ hp
        have hSu := (hSchurUnpack pk hValid k v hp).2.2
        dsimp only [Function.comp]
        rw [← mul_assoc, ← hSu]
      rw [hMapEq, ← List.sum_toFinset (fun k => (khLaneS16 pk k : ℚ) * H k) hNd]
      apply Finset.sum_subset
      · intro k hk
        rw [List.mem_toFinset, List.mem_map] at hk
        rcases hk with ⟨⟨k', v⟩, hp, rfl⟩
        exact Finset.mem_range.mpr (hSchurUnpack pk hValid k' v hp).1
      · intro k _ hNotMem
        have hFiltNil : (khUnpackLcQ4 pk).filter (fun p => Nat.beq p.1 k) = [] := by
          rw [List.filter_eq_nil_iff]
          rintro ⟨k', v⟩ hp hBeq
          have hkEq : k' = k := Nat.beq_eq.mp hBeq
          subst hkEq
          apply hNotMem
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨(k', v), hp, rfl⟩
        have hEv0 : evalCobLc (khUnpackLcQ4 pk) k = 0 := by
          unfold evalCobLc
          rw [hFiltNil, List.map_nil, List.sum_nil]
        have hLaneQ0 : (khLaneS16 pk k : ℚ) = 0 := by
          have hEvEq := hEvalUnpack k
          rw [hEv0] at hEvEq
          exact hDiv4Zero _ hEvEq
        rw [hLaneQ0, zero_mul]
  have hGammaBridge : ∀ (mS mPiv mT : KhMatching) (gPk m01 m : ℕ),
      IsValidQ4Word gPk →
      (((khExtractLanes gPk).map (fun p =>
          (p.2 : ℚ) * khComposeItemRat mS mPiv mT m01 p.1 m)).sum) =
        4 * khGammaRowRat mS mPiv mT (khUnpackLcQ4 gPk) m01 m := by
    intro mS mPiv mT gPk m01 m hValid
    rw [hSumExtract gPk hValid (fun m12 => khComposeItemRat mS mPiv mT m01 m12 m)]
    have hUnp := hSumUnpack gPk hValid (fun m12 => khComposeItemRat mS mPiv mT m01 m12 m)
    have hGammaEq : khGammaRowRat mS mPiv mT (khUnpackLcQ4 gPk) m01 m =
        ((khUnpackLcQ4 gPk).map (fun p =>
          khFracToRat p.2 * khComposeItemRat mS mPiv mT m01 p.1 m)).sum := rfl
    rw [hGammaEq, hUnp]
  
  have hPingInj : ∀ x y : ℕ, khPingBigNat x = some y → y = x := by
    intro x y hxy
    exact (Option.some.inj (((hRNat x).2).symm.trans hxy)).symm
  have hExtractInv : ∀ (rest : List (ℕ × ℕ)) (msM : ℕ) (m01V : KhVec256 ℕ)
      (acc : List (ℕ × ℕ × List (ℕ × ℤ)))
      (msM_out : ℕ) (m01V_out : KhVec256 ℕ) (dExt_out : List (ℕ × ℕ × List (ℕ × ℤ))),
      (∀ s dPk, (s, dPk) ∈ rest → s < nS ∧ IsValidQ4Word dPk ∧ dPk ≠ z64) →
      msM < 2 ^ nMs →
      (∀ i < 256, khVec256Get m01V i < 2 ^ 64) →
      khV3ExtractDeltas idHVec rest msM m01V acc = some (msM_out, m01V_out, dExt_out) →
      msM_out < 2 ^ nMs ∧
      (∀ i < 256, khVec256Get m01V_out i < 2 ^ 64) ∧
      (∀ j, msM.testBit j = true → msM_out.testBit j = true) ∧
      (∀ i < 256, ∀ k, (khVec256Get m01V i).testBit k = true →
        (khVec256Get m01V_out i).testBit k = true) ∧
      dExt_out = acc.reverse ++ rest.map (fun p => (p.1, (khVec4096Get idHVec p.1).1, khExtractLanes p.2)) ∧
      (∀ s dPk, (s, dPk) ∈ rest →
        let msId := (khVec4096Get idHVec s).1
        msM_out.testBit msId = true ∧
        ∀ m01 v4, (m01, v4) ∈ khExtractLanes dPk →
          (khVec256Get m01V_out msId).testBit m01 = true) := by
    intro rest
    induction rest with
    | nil =>
        intro msM m01V acc msM_out m01V_out dExt_out _ hMsLt hV256Lt hRun
        rw [hEDNil] at hRun
        obtain ⟨rfl, hRunP⟩ := Prod.mk.inj (Option.some.inj hRun)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRunP
        refine ⟨hMsLt, hV256Lt, fun _ h => h, fun _ _ _ h => h, ?_, ?_⟩
        · rw [List.map_nil, List.append_nil]
        · intro _ _ h
          exact False.elim (List.not_mem_nil h)
    | cons hd ds ih =>
        rcases hd with ⟨s, dPk⟩
        intro msM m01V acc msM_out m01V_out dExt_out hRest hMsLt hV256Lt hRun
        obtain ⟨hsLt, hdValid, _⟩ := hRest s dPk List.mem_cons_self
        have hDs : ∀ s' dPk', (s', dPk') ∈ ds → s' < nS ∧ IsValidQ4Word dPk' ∧ dPk' ≠ z64 :=
          fun s' dPk' h => hRest s' dPk' (List.mem_cons_of_mem _ h)
        rw [hEDCons] at hRun
        dsimp only at hRun
        obtain ⟨msId, hmsIdDef⟩ : ∃ x : ℕ, (khVec4096Get idHVec s).1 = x := ⟨_, rfl⟩
        obtain ⟨lanes, hlanesDef⟩ : ∃ ls : List (ℕ × ℤ), khExtractLanes dPk = ls := ⟨_, rfl⟩
        rw [hmsIdDef, hlanesDef] at hRun
        have hMsIdLt : msId < nMs := hmsIdDef ▸ hIdH s hsLt
        have hMsId256 : msId < 256 := lt_of_lt_of_le hMsIdLt hnMs
        obtain ⟨curM01, hcurDef⟩ : ∃ x : ℕ, khVec256Get m01V msId = x := ⟨_, rfl⟩
        rw [hcurDef] at hRun
        have hLanesLt : ∀ p ∈ lanes, p.1 < 64 := by
          rw [← hlanesDef]
          rintro ⟨k, v4⟩ hp
          exact (((hExtractSpec dPk hdValid).2 k v4).mp hp).1
        have hCurLt : curM01 < 2 ^ 64 := hcurDef ▸ hV256Lt msId hMsId256
        rw [hFoldlOpt khPingBigNat hPingInj] at hRun
        obtain ⟨nextM01, hnextDef⟩ :
            ∃ x : ℕ, lanes.foldl (fun mAcc lp => Nat.lor mAcc (Nat.shiftLeft 1 lp.1)) curM01 = x :=
          ⟨_, rfl⟩
        have hFoldRes := hFoldM01 64 lanes curM01 hLanesLt hCurLt
        dsimp only at hFoldRes
        rw [hnextDef] at hFoldRes hRun
        obtain ⟨hNextLt, hNextMono, hNextMem⟩ := hFoldRes
        obtain ⟨msNext, hmsNextDef⟩ : ∃ x : ℕ, Nat.lor msM (Nat.shiftLeft 1 msId) = x := ⟨_, rfl⟩
        have hMsNextLt : msNext < 2 ^ nMs := hmsNextDef ▸ hLorLt msM msId nMs hMsLt hMsIdLt
        rw [hmsNextDef] at hRun
        have hVSetSpec := hV256Set khPingBigNat (fun a => (hRNat a).2) m01V msId nextM01
        obtain ⟨m01V', hm01V'Def⟩ : ∃ v : KhVec256 ℕ, khVec256Set khPingBigNat m01V msId nextM01 = v := ⟨_, rfl⟩
        rw [hm01V'Def] at hVSetSpec
        rw [(hRNat msNext).2, hVSetSpec.1] at hRun
        dsimp only at hRun
        have hV256'Lt : ∀ i < 256, khVec256Get m01V' i < 2 ^ 64 := by
          intro i hi
          rw [hVSetSpec.2 hMsId256 i hi]
          by_cases hEq : i = msId
          · rw [if_pos hEq]
            exact hNextLt
          · rw [if_neg hEq]
            exact hV256Lt i hi
        obtain ⟨hOutMsLt, hOutVLt, hOutMsMono, hOutVMono, hOutExt, hOutDs⟩ :=
          ih msNext m01V' ((s, msId, lanes) :: acc) msM_out m01V_out dExt_out
            hDs hMsNextLt hV256'Lt hRun
        refine ⟨hOutMsLt, hOutVLt, ?_, ?_, ?_, ?_⟩
        · intro j hj
          apply hOutMsMono j
          rw [← hmsNextDef, hLorTestBit, hj, Bool.true_or]
        · intro i hi k hk
          apply hOutVMono i hi k
          rw [hVSetSpec.2 hMsId256 i hi]
          by_cases hEq : i = msId
          · rw [if_pos hEq]
            apply hNextMono k
            rw [← hcurDef, ← hEq]
            exact hk
          · rw [if_neg hEq]
            exact hk
        · rw [hOutExt, List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
          dsimp only
          rw [hmsIdDef, hlanesDef]
        · intro s' dPk' hMem
          rcases List.mem_cons.mp hMem with hEq | hInDs
          · cases hEq
            dsimp only
            rw [hmsIdDef, hlanesDef]
            refine ⟨?_, ?_⟩
            · apply hOutMsMono msId
              rw [← hmsNextDef, hLorTestBit, decide_eq_true rfl, Bool.or_true]
            · intro m01 v4 hLane
              apply hOutVMono msId hMsId256 m01
              rw [hVSetSpec.2 hMsId256 msId hMsId256, if_pos rfl]
              exact hNextMem m01 v4 hLane
          · exact hOutDs s' dPk' hInDs
  have hInitV256Lt : ∀ i < 256, khVec256Get (khVec256Const (0 : ℕ)) i < 2 ^ 64 := by
    intro i _
    rw [hV256Const 0 i]
    exact Nat.two_pow_pos 64
  obtain ⟨hActMsLt, hActM01Lt, _, _, hDExtEq, hDeltaBits⟩ :=
    hExtractInv deltas 0 (khVec256Const 0) [] activeMsMask activeM01ByMs dExtracted
      hDeltas (Nat.two_pow_pos nMs) hInitV256Lt hED
  rw [List.reverse_nil, List.nil_append] at hDExtEq
  
  have hRPairNat : ∀ p : ℕ × ℕ, khReifyPair khPingBigNat khReifyNat p = some p :=
    hRPair khPingBigNat khReifyNat (fun x => (hRNat x).2) (fun y => (hRNat y).1)
  have hGLaneInv : ∀ (msId mtId : ℕ) (topoOpt : Option (List KhCompSurfDesc))
      (m01 : ℕ) (tCu : KhFastTopoCache),
      msId < nMs → mtId < nMs → m01 < 64 →
      topoOpt = khBuildComposeTopo (khVec256Get mVec msId) (khVec256Get mVec midPiv) (khVec256Get mVec mtId) →
      let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
      let mS := khVec256Get mVec msId
      let mPiv := khVec256Get mVec midPiv
      let mT := khVec256Get mVec mtId
      ∀ (gl : List (ℕ × ℤ)) (accG devG : ℕ) (gF : ℕ → ℤ) (vCg : KhFastValCache)
        (accG_out devG_out : ℕ) (vCg_out : KhFastValCache),
        (∀ p ∈ gl, p.1 < 64) →
        accG = khWord64OfS16 gF →
        devG ≤ 16000 →
        (∀ m < 64, (gF m).natAbs ≤ devG) →
        KhElimCachesValid nMs mVec tCu vCg compCache →
        khV3GLaneLoop triK topoOpt m01 gl accG devG vCg = some (accG_out, devG_out, vCg_out) →
        KhElimCachesValid nMs mVec tCu vCg_out compCache ∧
        devG_out ≤ 16000 ∧
        (∀ m12 v4_2, (m12, v4_2) ∈ gl →
          ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
        (∃ gF_out : ℕ → ℤ,
          accG_out = khWord64OfS16 gF_out ∧
          ∀ m < 64, (gF_out m).natAbs ≤ devG_out ∧
            (gF_out m : ℚ) = (gF m : ℚ) +
              ((gl.map (fun p => (p.2 : ℚ) * khComposeItemRat mS mPiv mT m01 p.1 m)).sum)) := by
    intro msId mtId topoOpt m01 tCu hMsId hMtId hM01 hTopo
    dsimp only
    let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
    let mS := khVec256Get mVec msId
    let mPiv := khVec256Get mVec midPiv
    let mT := khVec256Get mVec mtId
    intro gl
    induction gl with
    | nil =>
        intro accG devG gF vCg accG_out devG_out vCg_out _ hAccG hDevLe hGFB hCv hRun
        rw [hGLNil, (hRNat accG).2, (hRNat devG).1] at hRun
        dsimp only at hRun
        obtain ⟨rfl, hRunP⟩ := Prod.mk.inj (Option.some.inj hRun)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRunP
        refine ⟨hCv, hDevLe, ?_, gF, hAccG, ?_⟩
        · intro _ _ h
          exact False.elim (List.not_mem_nil h)
        · intro m hm
          refine ⟨hGFB m hm, ?_⟩
          rw [List.map_nil, List.sum_nil, add_zero]
    | cons hd glRest ih =>
        rcases hd with ⟨m12, v4_2⟩
        intro accG devG gF vCg accG_out devG_out vCg_out hGlLt hAccG _ hGFB hCv hRun
        have hm12 : m12 < 64 := hGlLt (m12, v4_2) List.mem_cons_self
        have hRestLt : ∀ p ∈ glRest, p.1 < 64 := fun p hp => hGlLt p (List.mem_cons_of_mem _ hp)
        rw [hGLCons] at hRun
        dsimp only at hRun
        rw [hGet2Fast] at hRun
        obtain ⟨mmKey, hmmKeyDef⟩ : ∃ x : ℕ, Nat.lor (Nat.shiftLeft m01 6) m12 = x := ⟨_, rfl⟩
        rw [hmmKeyDef] at hRun
        have hStepCache : ∃ (w1024 wtSum : ℕ) (vCg' : KhFastValCache),
            khPackComposeItems (khComposeBasis mS m01 mPiv m12 mT) 0 0 = some (w1024, wtSum) ∧
            KhElimCachesValid nMs mVec tCu vCg' compCache ∧
            (let mag2 := v4_2.natAbs
             let devG' := Nat.add devG (Nat.mul mag2 wtSum)
             match Nat.ble devG' 16000 with
             | false => none
             | true =>
                 let accG' :=
                   match khIntNonneg v4_2 with
                   | true => Nat.add accG (Nat.mul mag2 w1024)
                   | false => Nat.sub accG (Nat.mul mag2 w1024)
                 match khPingBigNat accG', khReifyNat devG' with
                 | some aGF, some dGF => khV3GLaneLoop triK topoOpt m01 glRest aGF dGF vCg'
                 | _, _ => none) = some (accG_out, devG_out, vCg_out) := by
          cases hVGet : khTrieGet2 vCg triK mmKey with
          | some wtPair =>
              rw [hVGet] at hRun
              dsimp only at hRun
              rcases wtPair with ⟨w1024, wtSum⟩
              have hCv4 := hCv.2.2.2.1 msId hMsId midPiv hMidPiv mtId hMtId m01 hM01 m12 hm12 (w1024, wtSum)
              dsimp only at hCv4
              rw [hmmKeyDef] at hCv4
              exact ⟨w1024, wtSum, vCg, hCv4 hVGet, hCv, hRun⟩
          | none =>
              rw [hVGet] at hRun
              dsimp only at hRun
              have hEvalEq : khEvalComposeTopo topoOpt m01 m12 = khComposeBasis mS m01 mPiv m12 mT := by
                rw [hTopo]
                exact hEvalBuildTopo mS m01 mPiv m12 mT
              rw [hEvalEq] at hRun
              cases hPack : khPackComposeItems (khComposeBasis mS m01 mPiv m12 mT) 0 0 with
              | none =>
                  rw [hPack] at hRun
                  dsimp only at hRun
                  cases hRun
              | some wtPair =>
                  rw [hPack] at hRun
                  dsimp only at hRun
                  rw [hStrictSet2 (khReifyPair khPingBigNat khReifyNat) hRPairNat vCg triK mmKey (some wtPair) hCv.2.1] at hRun
                  dsimp only at hRun
                  rcases wtPair with ⟨w1024, wtSum⟩
                  have hCv' := (hSchurCache nMs mVec tCu vCg compCache hnMs hCv).2.1
                    msId hMsId midPiv hMidPiv mtId hMtId m01 hM01 m12 hm12 (w1024, wtSum) hPack
                  dsimp only at hCv'
                  rw [hmmKeyDef] at hCv'
                  exact ⟨w1024, wtSum, khTrieSet2 vCg triK mmKey (some (w1024, wtSum)), rfl, hCv', hRun⟩
        rcases hStepCache with ⟨w1024, wtSum, vCg', hPack, hCv', hRun2⟩
        dsimp only at hRun2
        obtain ⟨devG', hdevG'Def⟩ : ∃ x : ℕ, Nat.add devG (Nat.mul v4_2.natAbs wtSum) = x := ⟨_, rfl⟩
        rw [hdevG'Def] at hRun2
        cases hBle : Nat.ble devG' 16000 with
        | false =>
            rw [hBle] at hRun2
            dsimp only at hRun2
            cases hRun2
        | true =>
            rw [hBle] at hRun2
            dsimp only at hRun2
            have hDev'Le : devG' ≤ 16000 := Nat.ble_eq.mp hBle
            obtain ⟨accG', haccG'Def⟩ : ∃ x : ℕ,
                (match khIntNonneg v4_2 with
                 | true => Nat.add accG (Nat.mul v4_2.natAbs w1024)
                 | false => Nat.sub accG (Nat.mul v4_2.natAbs w1024)) = x := ⟨_, rfl⟩
            rw [haccG'Def] at hRun2
            have hAccG'If : accG' = if khIntNonneg v4_2 then Nat.add accG (Nat.mul v4_2.natAbs w1024)
                else Nat.sub accG (Nat.mul v4_2.natAbs w1024) := by
              rw [← haccG'Def]
              cases khIntNonneg v4_2 <;> rfl
            obtain ⟨_, hBasisLt, hStepLane⟩ := hSchurGLane (khComposeBasis mS m01 mPiv m12 mT) w1024 wtSum hPack
            have hStepApplied := hStepLane gF devG v4_2 hGFB (hdevG'Def ▸ hDev'Le)
            dsimp only at hStepApplied
            rcases hStepApplied with ⟨gF', hGF'Word, hGF'Spec⟩
            have hAccG'Word : accG' = khWord64OfS16 gF' := by
              rw [hAccG'If, hAccG]
              exact hGF'Word
            rw [(hRNat accG').2, (hRNat devG').1] at hRun2
            dsimp only at hRun2
            obtain ⟨hCvOut, hDevOutLe, hBasisRest, gF_out, hAccOutWord, hGFOutSpec⟩ :=
              ih accG' devG' gF' vCg' accG_out devG_out vCg_out
                hRestLt hAccG'Word hDev'Le (fun m hm => hdevG'Def ▸ (hGF'Spec m hm).1) hCv' hRun2
            refine ⟨hCvOut, hDevOutLe, ?_, gF_out, hAccOutWord, ?_⟩
            · intro m12' v4' hMem
              rcases List.mem_cons.mp hMem with hEq | hInRest
              · cases hEq
                exact hBasisLt
              · exact hBasisRest m12' v4' hInRest
            · intro m hm
              obtain ⟨hOutAbs, hOutEq⟩ := hGFOutSpec m hm
              have hMidEq := (hGF'Spec m hm).2
              refine ⟨hOutAbs, ?_⟩
              rw [hOutEq, hMidEq, List.map_cons, List.sum_cons, add_assoc]
              rfl
  have hGLaneFull : ∀ (msId mtId : ℕ) (topoOpt : Option (List KhCompSurfDesc))
      (m01 gPk : ℕ) (tCu : KhFastTopoCache) (vCm : KhFastValCache)
      (accG devG : ℕ) (vCm' : KhFastValCache),
      msId < nMs → mtId < nMs → m01 < 64 → IsValidQ4Word gPk →
      topoOpt = khBuildComposeTopo (khVec256Get mVec msId) (khVec256Get mVec midPiv) (khVec256Get mVec mtId) →
      KhElimCachesValid nMs mVec tCu vCm compCache →
      let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
      khV3GLaneLoop triK topoOpt m01 (khExtractLanes gPk) z64 0 vCm = some (accG, devG, vCm') →
      let mS := khVec256Get mVec msId
      let mPiv := khVec256Get mVec midPiv
      let mT := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      KhElimCachesValid nMs mVec tCu vCm' compCache ∧
      devG ≤ 16000 ∧
      (∀ m12 v2, (m12, v2) ∈ gLc →
        ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
      (∃ gF : ℕ → ℤ,
        accG = khWord64OfS16 gF ∧
        ∀ m < 64, (gF m).natAbs ≤ devG ∧
          (gF m : ℚ) = 4 * khGammaRowRat mS mPiv mT gLc m01 m) ∧
      (accG = z64 → ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0) := by
    intro msId mtId topoOpt m01 gPk tCu vCm accG devG vCm'
      hMsId hMtId hM01 hValid hTopo hCv
    dsimp only
    intro hRun
    have hLanesLt : ∀ p ∈ khExtractLanes gPk, p.1 < 64 := by
      rintro ⟨k, v4⟩ hp
      exact (((hExtractSpec gPk hValid).2 k v4).mp hp).1
    obtain ⟨hCv', hDevLe, hBasisLanes, gF, hAccWord, hGFSpec⟩ :=
      hGLaneInv msId mtId topoOpt m01 tCu hMsId hMtId hM01 hTopo
        (khExtractLanes gPk) z64 0 (fun _ => 0) vCm accG devG vCm'
        hLanesLt hZeroEqWord (Nat.zero_le _) (fun _ _ => Nat.le_refl 0) hCv hRun
    have hGF4Gamma : ∀ m < 64,
        (gF m).natAbs ≤ devG ∧
        (gF m : ℚ) = 4 * khGammaRowRat (khVec256Get mVec msId) (khVec256Get mVec midPiv)
          (khVec256Get mVec mtId) (khUnpackLcQ4 gPk) m01 m := by
      intro m hm
      obtain ⟨hAbs, hEqSum⟩ := hGFSpec m hm
      refine ⟨hAbs, ?_⟩
      rw [hEqSum, Int.cast_zero, zero_add]
      exact hGammaBridge _ _ _ gPk m01 m hValid
    refine ⟨hCv', hDevLe, ?_, ⟨gF, hAccWord, hGF4Gamma⟩, ?_⟩
    · intro m12 v2 hInLc
      have hInLanes : (m12, khLaneS16 gPk m12) ∈ khExtractLanes gPk :=
        (hSchurUnpack gPk hValid m12 v2 hInLc).2.1
      exact hBasisLanes m12 (khLaneS16 gPk m12) hInLanes
    · intro hEqZero m hm
      have hGF30000 : ∀ k < 64, -30000 ≤ gF k ∧ gF k ≤ 30000 :=
        fun k hk => hIntBoundOfNatAbs (gF k) devG (hGF4Gamma k hk).1 hDevLe
      have hLaneEq : khLaneS16 (khWord64OfS16 gF) m = gF m :=
        (hWordS16 gF hGF30000).2.1 m hm
      have hGFm0 : gF m = 0 := by
        rw [← hLaneEq, ← hAccWord, hEqZero, hZeroLane m]
      have hQEq := (hGF4Gamma m hm).2
      rw [hGFm0, Int.cast_zero] at hQEq
      exact hMul4Zero _ hQEq
  have hM01Inv : ∀ (msId mtId : ℕ) (topoOpt : Option (List KhCompSurfDesc))
      (gPk m01MaskInit : ℕ) (tCu : KhFastTopoCache),
      msId < nMs → mtId < nMs → IsValidQ4Word gPk → m01MaskInit < 2 ^ 64 →
      topoOpt = khBuildComposeTopo (khVec256Get mVec msId) (khVec256Get mVec midPiv) (khVec256Get mVec mtId) →
      let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
      let mS := khVec256Get mVec msId
      let mPiv := khVec256Get mVec midPiv
      let mT := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      ∀ (kRem mMask : ℕ) (mAcc : List (ℕ × ℕ × ℕ)) (vCm : KhFastValCache)
        (m01List : List (ℕ × ℕ × ℕ)) (vCm_out : KhFastValCache),
        mMask < 2 ^ 64 →
        ((List.range 64).filter (fun j => mMask.testBit j)).length ≤ kRem →
        (mAcc.map Prod.fst).Nodup →
        (∀ m01 ∈ mAcc.map Prod.fst, mMask.testBit m01 = false) →
        (∀ m01 gw gDev, (m01, gw, gDev) ∈ mAcc →
          m01 < 64 ∧ gDev ≤ 16000 ∧
          ∃ gF : ℕ → ℤ, gw = khWord64OfS16 gF ∧
            ∀ m < 64, (gF m).natAbs ≤ gDev ∧ (gF m : ℚ) = 4 * khGammaRowRat mS mPiv mT gLc m01 m) →
        (∀ m01 < 64, m01MaskInit.testBit m01 = true → mMask.testBit m01 = false →
          (∀ m12 v2, (m12, v2) ∈ gLc →
            ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
          (m01 ∉ mAcc.map Prod.fst → ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0)) →
        KhElimCachesValid nMs mVec tCu vCm compCache →
        khV3M01Loop triK topoOpt (khExtractLanes gPk) kRem mMask mAcc vCm = some (m01List, vCm_out) →
        KhElimCachesValid nMs mVec tCu vCm_out compCache ∧
        (m01List.map Prod.fst).Nodup ∧
        (∀ m01 gw gDev, (m01, gw, gDev) ∈ m01List →
          m01 < 64 ∧ gDev ≤ 16000 ∧
          ∃ gF : ℕ → ℤ, gw = khWord64OfS16 gF ∧
            ∀ m < 64, (gF m).natAbs ≤ gDev ∧ (gF m : ℚ) = 4 * khGammaRowRat mS mPiv mT gLc m01 m) ∧
        (∀ m01 < 64, m01MaskInit.testBit m01 = true →
          (∀ m12 v2, (m12, v2) ∈ gLc →
            ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
          (m01 ∉ m01List.map Prod.fst → ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0)) := by
    intro msId mtId topoOpt gPk m01MaskInit tCu hMsId hMtId hValid hInitLt hTopo
    dsimp only
    let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
    let mS := khVec256Get mVec msId
    let mPiv := khVec256Get mVec midPiv
    let mT := khVec256Get mVec mtId
    let gLc := khUnpackLcQ4 gPk
    intro kRem
    induction kRem with
    | zero =>
        intro mMask mAcc vCm m01List vCm_out _ hPop hNd _ hAccSpec hCleared hCv hRun
        rw [hM01Zero] at hRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRun)
        refine ⟨hCv, hNd, hAccSpec, ?_⟩
        intro m01 hm01 hInitBit
        have hFalse : mMask.testBit m01 = false := by
          cases hBit : mMask.testBit m01 with
          | false => rfl
          | true =>
              have hInFilt : m01 ∈ (List.range 64).filter (fun j => mMask.testBit j) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hm01, hBit⟩
              exact absurd hPop (Nat.not_le_of_gt (List.length_pos_of_mem hInFilt))
        exact hCleared m01 hm01 hInitBit hFalse
    | succ kRem ih =>
        intro mMask mAcc vCm m01List vCm_out hMaskLt hPop hNd hAccDisj hAccSpec hCleared hCv hRun
        rw [hM01Succ] at hRun
        dsimp only at hRun
        cases hBeq0 : Nat.beq mMask 0 with
        | true =>
            rw [hBeq0] at hRun
            dsimp only at hRun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRun)
            have hMask0 : mMask = 0 := Nat.beq_eq.mp hBeq0
            subst hMask0
            refine ⟨hCv, hNd, hAccSpec, ?_⟩
            intro m01 hm01 hInitBit
            exact hCleared m01 hm01 hInitBit (Nat.zero_testBit m01)
        | false =>
            rw [hBeq0] at hRun
            dsimp only at hRun
            have hMaskNe0 : mMask ≠ 0 := fun hEq => by
              rw [Nat.beq_eq.mpr hEq] at hBeq0
              cases hBeq0
            have hCtzStep := hCtzClear 6 64 mMask (by decide) hMaskLt hMaskNe0
            dsimp only at hCtzStep
            obtain ⟨m01, hm01Def⟩ : ∃ x : ℕ, khCtzBin 6 mMask 0 = x := ⟨_, rfl⟩
            rw [hm01Def] at hCtzStep hRun
            rcases hCtzStep with ⟨hm01Lt, hm01Bit, _, hSubEqClear, hNextLt, hPopStep⟩
            obtain ⟨mMaskNext, hmMaskNextDef⟩ : ∃ x : ℕ, Nat.sub mMask (Nat.shiftLeft 1 m01) = x := ⟨_, rfl⟩
            rw [hmMaskNextDef] at hSubEqClear hNextLt hPopStep hRun
            have hNextPop : ((List.range 64).filter (fun j => mMaskNext.testBit j)).length ≤ kRem :=
              hLeOfAddOneEq _ _ kRem hPopStep hPop
            have hNextTest : ∀ j, mMaskNext.testBit j = (if j = m01 then false else mMask.testBit j) := by
              intro j
              rw [hSubEqClear]
              exact (hBitSetClear mMask m01 j).2
            have hm01NotIn : m01 ∉ mAcc.map Prod.fst := by
              intro hIn
              have hF := hAccDisj m01 hIn
              rw [hm01Bit] at hF
              cases hF
            rw [(hRNat mMaskNext).2] at hRun
            dsimp only at hRun
            cases hGLRun : khV3GLaneLoop triK topoOpt m01 (khExtractLanes gPk) z64 0 vCm with
            | none =>
                rw [hGLRun] at hRun
                dsimp only at hRun
                cases hRun
            | some resGL =>
                rw [hGLRun] at hRun
                rcases resGL with ⟨accG, devG, vCm'⟩
                dsimp only at hRun
                obtain ⟨hCv', hDevLe, hBasisM01, hGFEx, hZeroGamma⟩ :=
                  hGLaneFull msId mtId topoOpt m01 gPk tCu vCm accG devG vCm'
                    hMsId hMtId hm01Lt hValid hTopo hCv hGLRun
                cases hBeqZ : Nat.beq accG z64 with
                | true =>
                    rw [hBeqZ] at hRun
                    dsimp only at hRun
                    have hAccEqZ : accG = z64 := Nat.beq_eq.mp hBeqZ
                    apply ih mMaskNext mAcc vCm' m01List vCm_out hNextLt hNextPop hNd ?_ hAccSpec ?_ hCv' hRun
                    · intro j hjIn
                      rw [hNextTest j]
                      by_cases hjEq : j = m01
                      · rw [if_pos hjEq]
                      · rw [if_neg hjEq]
                        exact hAccDisj j hjIn
                    · intro j hjLt hjInit hjNextF
                      by_cases hjEq : j = m01
                      · rw [hjEq]
                        exact ⟨hBasisM01, fun _ => hZeroGamma hAccEqZ⟩
                      · rw [hNextTest j, if_neg hjEq] at hjNextF
                        exact hCleared j hjLt hjInit hjNextF
                | false =>
                    rw [hBeqZ] at hRun
                    dsimp only at hRun
                    have hNd' : (((m01, accG, devG) :: mAcc).map Prod.fst).Nodup := by
                      rw [List.map_cons]
                      exact List.nodup_cons.mpr ⟨hm01NotIn, hNd⟩
                    apply ih mMaskNext ((m01, accG, devG) :: mAcc) vCm' m01List vCm_out
                      hNextLt hNextPop hNd' ?_ ?_ ?_ hCv' hRun
                    · intro j hjIn
                      rw [hNextTest j]
                      by_cases hjEq : j = m01
                      · rw [if_pos hjEq]
                      · rw [if_neg hjEq]
                        rw [List.map_cons, List.mem_cons] at hjIn
                        rcases hjIn with hEq | hInOld
                        · exact False.elim (hjEq hEq)
                        · exact hAccDisj j hInOld
                    · intro j gw gDev hIn
                      rcases List.mem_cons.mp hIn with hEq | hInOld
                      · cases hEq
                        exact ⟨hm01Lt, hDevLe, hGFEx⟩
                      · exact hAccSpec j gw gDev hInOld
                    · intro j hjLt hjInit hjNextF
                      by_cases hjEq : j = m01
                      · rw [hjEq]
                        refine ⟨hBasisM01, ?_⟩
                        intro hNotIn
                        rw [List.map_cons] at hNotIn
                        exact False.elim (hNotIn List.mem_cons_self)
                      · rw [hNextTest j, if_neg hjEq] at hjNextF
                        obtain ⟨hBasJ, hVanJ⟩ := hCleared j hjLt hjInit hjNextF
                        refine ⟨hBasJ, ?_⟩
                        intro hNotInCons
                        apply hVanJ
                        intro hInOld
                        exact hNotInCons (List.mem_cons_of_mem _ hInOld)
  
  obtain ⟨hUgNd, hUgSound, hUgComplete⟩ := hSchurUg gammas idH1Vec hGammasNd
  change (ugRaw.flatMap (fun g => g.2.2)).Nodup at hUgNd
  change ∀ midT gPk ts, (midT, gPk, ts) ∈ ugRaw →
    ts ≠ [] ∧ ∀ t ∈ ts, (t, gPk) ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = midT at hUgSound
  change ∀ t gPk, (t, gPk) ∈ gammas →
    ∃ ts, ((khVec4096Get idH1Vec t).1, gPk, ts) ∈ ugRaw ∧ t ∈ ts at hUgComplete
  have hROptHead : ∀ o : Option (List KhCompSurfDesc),
      khReifyOpt (khReifyHead (some : KhCompSurfDesc → Option KhCompSurfDesc)) o = some o :=
    (hRComb (khReifyHead some) ((hRComb some (fun _ => rfl)).2.2.1)).2.1
  let GOpEntryValid (msId : ℕ) (m01List : List (ℕ × ℕ × ℕ)) (tList : List ℕ) : Prop :=
    ∃ mtId gPk,
      mtId < nMs ∧ IsValidQ4Word gPk ∧ gPk ≠ z64 ∧
      (∀ t ∈ tList, (t, gPk) ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = mtId) ∧
      (m01List.map Prod.fst).Nodup ∧
      let mS := khVec256Get mVec msId
      let mPiv := khVec256Get mVec midPiv
      let m01Mask := khVec256Get activeM01ByMs msId
      let mT := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      (∀ m01 gw gDev, (m01, gw, gDev) ∈ m01List →
        m01 < 64 ∧ gDev ≤ 16000 ∧
        ∃ gF : ℕ → ℤ,
          gw = khWord64OfS16 gF ∧
          ∀ m < 64, (gF m).natAbs ≤ gDev ∧
            (gF m : ℚ) = 4 * khGammaRowRat mS mPiv mT gLc m01 m) ∧
      (∀ m01 < 64, m01Mask.testBit m01 = true →
        (∀ m12 v2, (m12, v2) ∈ gLc →
          ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
        (m01 ∉ m01List.map Prod.fst → ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0))
  have hUgLoopInv : ∀ (msId : ℕ), msId < nMs →
      let mS := khVec256Get mVec msId
      let mPiv := khVec256Get mVec midPiv
      let m01MaskInit := khVec256Get activeM01ByMs msId
      ∀ (ugRem : List (ℕ × ℕ × List ℕ))
        (gAcc : List (List (ℕ × ℕ × ℕ) × List ℕ))
        (tCu : KhFastTopoCache) (vCu : KhFastValCache)
        (msGOps : List (List (ℕ × ℕ × ℕ) × List ℕ))
        (tC' : KhFastTopoCache) (vC' : KhFastValCache),
        (∀ midT gPk ts, (midT, gPk, ts) ∈ ugRem →
          ts ≠ [] ∧ ∀ t ∈ ts, (t, gPk) ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = midT) →
        (gAcc.flatMap Prod.snd ++ ugRem.flatMap (fun g => g.2.2)).Nodup →
        (∀ m01List tList, (m01List, tList) ∈ gAcc → GOpEntryValid msId m01List tList) →
        KhElimCachesValid nMs mVec tCu vCu compCache →
        khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit
          (ugRem.map (fun (midT, gPk, ts) => (midT, khExtractLanes gPk, ts)))
          gAcc tCu vCu = some (msGOps, tC', vC') →
        KhElimCachesValid nMs mVec tC' vC' compCache ∧
        (msGOps.flatMap Prod.snd).Nodup ∧
        (∀ x ∈ gAcc.flatMap Prod.snd, x ∈ msGOps.flatMap Prod.snd) ∧
        (∀ m01List tList, (m01List, tList) ∈ msGOps → GOpEntryValid msId m01List tList) ∧
        (∀ mtId gPk ts, (mtId, gPk, ts) ∈ ugRem →
          let mT := khVec256Get mVec mtId
          let gLc := khUnpackLcQ4 gPk
          (∀ m01 < 64, m01MaskInit.testBit m01 = true →
            ∀ m12 v2, (m12, v2) ∈ gLc →
              ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
          ((∀ t ∈ ts, t ∈ msGOps.flatMap Prod.snd) ∨
            (∀ m01 < 64, m01MaskInit.testBit m01 = true →
              ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0))) := by
    intro msId hMsId
    dsimp only
    let mS := khVec256Get mVec msId
    let mPiv := khVec256Get mVec midPiv
    let m01MaskInit := khVec256Get activeM01ByMs msId
    have hM01InitLt : m01MaskInit < 2 ^ 64 := hActM01Lt msId (lt_of_lt_of_le hMsId hnMs)
    intro ugRem
    induction ugRem with
    | nil =>
        intro gAcc tCu vCu msGOps tC' vC' _ hNd hAccValid hCv hRun
        rw [List.map_nil, hUGNil] at hRun
        obtain ⟨rfl, hRunP⟩ := Prod.mk.inj (Option.some.inj hRun)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRunP
        rw [List.flatMap_nil, List.append_nil] at hNd
        refine ⟨hCv, hNd, fun _ h => h, hAccValid, ?_⟩
        intro _ _ _ h
        exact False.elim (List.not_mem_nil h)
    | cons hd ugRest ih =>
        rcases hd with ⟨mtId, gPk, tList⟩
        intro gAcc tCu vCu msGOps tC' vC' hRemSound hNd hAccValid hCv hRun
        obtain ⟨htListNe, htListMem⟩ := hRemSound mtId gPk tList List.mem_cons_self
        have hRestSound : ∀ midT gPk' ts, (midT, gPk', ts) ∈ ugRest →
            ts ≠ [] ∧ ∀ t ∈ ts, (t, gPk') ∈ gammas ∧ (khVec4096Get idH1Vec t).1 = midT :=
          fun midT gPk' ts h => hRemSound midT gPk' ts (List.mem_cons_of_mem _ h)
        have hExT : ∃ t1, t1 ∈ tList := by
          cases tList with
          | nil => exact False.elim (htListNe rfl)
          | cons t1 _ => exact ⟨t1, List.mem_cons_self⟩
        rcases hExT with ⟨t1, ht1In⟩
        obtain ⟨ht1Gam, ht1Mt⟩ := htListMem t1 ht1In
        obtain ⟨ht1Lt, hgValid, hgNeZ⟩ := hGammas t1 gPk ht1Gam
        have hMtIdLt : mtId < nMs := by
          rw [← ht1Mt]
          exact hIdH1 t1 ht1Lt
        let triK := Nat.lor (Nat.shiftLeft msId 16) (Nat.lor (Nat.shiftLeft midPiv 8) mtId)
        let mT := khVec256Get mVec mtId
        rw [List.map_cons] at hRun
        dsimp only at hRun
        rw [hUGCons] at hRun
        dsimp only at hRun
        rw [hGetFast] at hRun
        have hTpStep : ∃ (topoOpt : Option (List KhCompSurfDesc)) (tCu1 : KhFastTopoCache),
            topoOpt = khBuildComposeTopo mS mPiv mT ∧
            KhElimCachesValid nMs mVec tCu1 vCu compCache ∧
            (match khV3M01Loop triK topoOpt (khExtractLanes gPk) 64 m01MaskInit [] vCu with
             | none => none
             | some (m01List, vCu1) =>
                 let gAcc' :=
                   match m01List.isEmpty with
                   | true => gAcc
                   | false => (m01List, tList) :: gAcc
                 khV3UgLoop mVec midPiv mPiv msId mS m01MaskInit
                   (ugRest.map (fun (midT, gPk', ts) => (midT, khExtractLanes gPk', ts)))
                   gAcc' tCu1 vCu1) = some (msGOps, tC', vC') := by
          cases hTGet : khTrieGet tCu triK with
          | some tp =>
              rw [hTGet] at hRun
              dsimp only at hRun
              have hTpEq := hCv.2.2.1 msId hMsId midPiv hMidPiv mtId hMtIdLt tp hTGet
              exact ⟨tp, tCu, hTpEq, hCv, hRun⟩
          | none =>
              rw [hTGet] at hRun
              dsimp only at hRun
              rw [(hStrictSet (khReifyOpt (khReifyHead some)) hROptHead tCu triK (some (khBuildComposeTopo mS mPiv mT))).1] at hRun
              dsimp only at hRun
              have hCv1 := (hSchurCache nMs mVec tCu vCu compCache hnMs hCv).1 msId hMsId midPiv hMidPiv mtId hMtIdLt
              exact ⟨khBuildComposeTopo mS mPiv mT, khTrieSet tCu triK (some (khBuildComposeTopo mS mPiv mT)), rfl, hCv1, hRun⟩
        rcases hTpStep with ⟨topoOpt, tCu1, hTopoEq, hCv1, hRun2⟩
        cases hM01Run : khV3M01Loop triK topoOpt (khExtractLanes gPk) 64 m01MaskInit [] vCu with
        | none =>
            rw [hM01Run] at hRun2
            dsimp only at hRun2
            cases hRun2
        | some resM01 =>
            rw [hM01Run] at hRun2
            rcases resM01 with ⟨m01List, vCu1⟩
            dsimp only at hRun2
            have hPopInit : ((List.range 64).filter (fun j => m01MaskInit.testBit j)).length ≤ 64 := by
              calc ((List.range 64).filter (fun j => m01MaskInit.testBit j)).length
                ≤ (List.range 64).length := List.length_filter_le _ _
              _ = 64 := List.length_range
            obtain ⟨hCv2, hM01Nd, hM01Items, hM01All⟩ :=
              hM01Inv msId mtId topoOpt gPk m01MaskInit tCu1 hMsId hMtIdLt hgValid hM01InitLt hTopoEq
                64 m01MaskInit [] vCu m01List vCu1
                hM01InitLt hPopInit List.nodup_nil
                (fun _ h => False.elim (List.not_mem_nil h))
                (fun _ _ _ h => False.elim (List.not_mem_nil h))
                (fun _ _ hT hF => by rw [hT] at hF; cases hF)
                hCv1 hM01Run
            rw [List.flatMap_cons] at hNd
            dsimp only at hNd
            rw [← List.append_assoc] at hNd
            cases hEmp : m01List.isEmpty with
            | true =>
                rw [hEmp] at hRun2
                dsimp only at hRun2
                have hM01Nil : m01List = [] := List.isEmpty_iff.mp hEmp
                have hNdSub : (gAcc.flatMap Prod.snd ++ ugRest.flatMap (fun g => g.2.2)).Nodup := by
                  have ⟨hNdAB, _, hDisjRest⟩ := List.nodup_append.mp hNd
                  have ⟨hNdA, _⟩ := List.nodup_append.mp hNdAB
                  exact List.nodup_append.mpr ⟨hNdA, (List.nodup_append.mp hNd).2.1,
                    fun a ha b hb => hDisjRest a (List.mem_append_left _ ha) b hb⟩
                obtain ⟨hCvOut, hNdOut, hMonoIH, hValidOut, hRestOut⟩ :=
                  ih gAcc tCu1 vCu1 msGOps tC' vC' hRestSound hNdSub hAccValid hCv2 hRun2
                refine ⟨hCvOut, hNdOut, hMonoIH, hValidOut, ?_⟩
                intro mtId' gPk' ts' hIn
                rcases List.mem_cons.mp hIn with hEq | hInRest
                · cases hEq
                  refine ⟨fun m01 hm01 hBit => (hM01All m01 hm01 hBit).1, Or.inr ?_⟩
                  intro m01 hm01 hBit
                  apply (hM01All m01 hm01 hBit).2
                  rw [hM01Nil, List.map_nil]
                  exact List.not_mem_nil
                · exact hRestOut mtId' gPk' ts' hInRest
            | false =>
                rw [hEmp] at hRun2
                dsimp only at hRun2
                have hPermNd : (((m01List, tList) :: gAcc).flatMap Prod.snd ++ ugRest.flatMap (fun g => g.2.2)).Nodup := by
                  rw [List.flatMap_cons]
                  dsimp only
                  have hPerm : List.Perm
                      ((tList ++ gAcc.flatMap Prod.snd) ++ ugRest.flatMap (fun g => g.2.2))
                      ((gAcc.flatMap Prod.snd ++ tList) ++ ugRest.flatMap (fun g => g.2.2)) :=
                    List.perm_append_comm.append_right _
                  exact hPerm.nodup_iff.mpr hNd
                have hHeadValid : GOpEntryValid msId m01List tList :=
                  ⟨mtId, gPk, hMtIdLt, hgValid, hgNeZ, htListMem, hM01Nd, hM01Items, hM01All⟩
                have hAccValid' : ∀ mL tL, (mL, tL) ∈ (m01List, tList) :: gAcc → GOpEntryValid msId mL tL := by
                  intro mL tL hMem
                  rcases List.mem_cons.mp hMem with hEq | hInOld
                  · cases hEq
                    exact hHeadValid
                  · exact hAccValid mL tL hInOld
                obtain ⟨hCvOut, hNdOut, hMonoIH, hValidOut, hRestOut⟩ :=
                  ih ((m01List, tList) :: gAcc) tCu1 vCu1 msGOps tC' vC' hRestSound hPermNd hAccValid' hCv2 hRun2
                refine ⟨hCvOut, hNdOut, ?_, hValidOut, ?_⟩
                · intro x hx
                  apply hMonoIH x
                  rw [List.flatMap_cons]
                  dsimp only
                  exact List.mem_append_right _ hx
                · intro mtId' gPk' ts' hIn
                  rcases List.mem_cons.mp hIn with hEq | hInRest
                  · cases hEq
                    refine ⟨fun m01 hm01 hBit => (hM01All m01 hm01 hBit).1, Or.inl ?_⟩
                    intro t ht
                    apply hMonoIH t
                    rw [List.flatMap_cons]
                    dsimp only
                    exact List.mem_append_left _ ht
                  · exact hRestOut mtId' gPk' ts' hInRest
  let PerMsValid (msId : ℕ) (msGOps : List (List (ℕ × ℕ × ℕ) × List ℕ)) : Prop :=
    let mS := khVec256Get mVec msId
    let mPiv := khVec256Get mVec midPiv
    let m01Mask := khVec256Get activeM01ByMs msId
    msId < nMs ∧
    (msGOps.flatMap Prod.snd).Nodup ∧
    (∀ m01List tList, (m01List, tList) ∈ msGOps → GOpEntryValid msId m01List tList) ∧
    (∀ t gPk, (t, gPk) ∈ gammas →
      let mtId := (khVec4096Get idH1Vec t).1
      let mT := khVec256Get mVec mtId
      let gLc := khUnpackLcQ4 gPk
      (∀ m01 < 64, m01Mask.testBit m01 = true →
        ∀ m12 v2, (m12, v2) ∈ gLc →
          ∀ m wt, (m, wt) ∈ khComposeBasis mS m01 mPiv m12 mT → wt ≠ 0 → m < 64) ∧
      (t ∉ msGOps.flatMap Prod.snd →
        ∀ m01 < 64, m01Mask.testBit m01 = true →
          ∀ m < 64, khGammaRowRat mS mPiv mT gLc m01 m = 0))
  have hUgFull : ∀ (msId : ℕ) (tC : KhFastTopoCache) (vC : KhFastValCache)
      (msGOps : List (List (ℕ × ℕ × ℕ) × List ℕ))
      (tC' : KhFastTopoCache) (vC' : KhFastValCache),
      msId < nMs →
      KhElimCachesValid nMs mVec tC vC compCache →
      khV3UgLoop mVec midPiv (khVec256Get mVec midPiv) msId (khVec256Get mVec msId)
        (khVec256Get activeM01ByMs msId) ugList [] tC vC = some (msGOps, tC', vC') →
      KhElimCachesValid nMs mVec tC' vC' compCache ∧ PerMsValid msId msGOps := by
    intro msId tC vC msGOps tC' vC' hMsId hCv hRun
    have hNdInit : (([] : List (List (ℕ × ℕ × ℕ) × List ℕ)).flatMap Prod.snd ++
        ugRaw.flatMap (fun g => g.2.2)).Nodup := by
      rw [List.flatMap_nil, List.nil_append]
      exact hUgNd
    obtain ⟨hCv', hNdOut, _, hEntriesOut, hGroupsOut⟩ :=
      hUgLoopInv msId hMsId ugRaw [] tC vC msGOps tC' vC'
        hUgSound hNdInit (fun _ _ h => False.elim (List.not_mem_nil h)) hCv hRun
    refine ⟨hCv', hMsId, hNdOut, hEntriesOut, ?_⟩
    intro t gPk htGam
    obtain ⟨ts, hTsInUg, htInTs⟩ := hUgComplete t gPk htGam
    obtain ⟨hBasGroup, hCaseGroup⟩ := hGroupsOut (khVec4096Get idH1Vec t).1 gPk ts hTsInUg
    refine ⟨hBasGroup, ?_⟩
    intro htNotIn
    rcases hCaseGroup with hAllIn | hAllZero
    · exact False.elim (htNotIn (hAllIn t htInTs))
    · exact hAllZero
  have hActBitLt : ∀ msId : ℕ, activeMsMask.testBit msId = true → msId < nMs := by
    intro msId hBit
    by_contra hGe
    have hLe : nMs ≤ msId := Nat.le_of_not_lt hGe
    have hLtPow : activeMsMask < 2 ^ msId :=
      lt_of_lt_of_le hActMsLt (Nat.pow_le_pow_right (by decide) hLe)
    rw [Nat.testBit_lt_two_pow hLtPow] at hBit
    cases hBit
  have hRHeadGOp : ∀ xs : List (List (ℕ × ℕ × ℕ) × List ℕ), khReifyHead some xs = some xs :=
    (hRComb some (fun _ => rfl)).2.2.1
  have hBuildInv : ∀ (mRem msMask : ℕ)
      (gOpV : KhVec256 (List (List (ℕ × ℕ × ℕ) × List ℕ)))
      (tC : KhFastTopoCache) (vC : KhFastValCache),
      msMask < 2 ^ nMs →
      ((List.range nMs).filter (fun j => msMask.testBit j)).length ≤ mRem →
      KhElimCachesValid nMs mVec tC vC compCache →
      (∀ msId : ℕ, activeMsMask.testBit msId = true → msMask.testBit msId = false →
        PerMsValid msId (khVec256Get gOpV msId)) →
      khV3BuildGOpMs mVec midPiv (khVec256Get mVec midPiv) activeM01ByMs ugList
        mRem msMask gOpV tC vC = some (gOpVec, tCache', vCache') →
      KhElimCachesValid nMs mVec tCache' vCache' compCache ∧
      (∀ msId : ℕ, activeMsMask.testBit msId = true → PerMsValid msId (khVec256Get gOpVec msId)) := by
    intro mRem
    induction mRem with
    | zero =>
        intro msMask gOpV tC vC _ hPop hCv hDone hRun
        rw [hBGZero] at hRun
        obtain ⟨rfl, hRunP⟩ := Prod.mk.inj (Option.some.inj hRun)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRunP
        refine ⟨hCv, ?_⟩
        intro msId hActBit
        have hMsIdLt : msId < nMs := hActBitLt msId hActBit
        have hFalse : msMask.testBit msId = false := by
          cases hBit : msMask.testBit msId with
          | false => rfl
          | true =>
              have hInFilt : msId ∈ (List.range nMs).filter (fun j => msMask.testBit j) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hMsIdLt, hBit⟩
              exact absurd hPop (Nat.not_le_of_gt (List.length_pos_of_mem hInFilt))
        exact hDone msId hActBit hFalse
    | succ mRem ih =>
        intro msMask gOpV tC vC hMaskLt hPop hCv hDone hRun
        rw [hBGSucc] at hRun
        dsimp only at hRun
        cases hBeq0 : Nat.beq msMask 0 with
        | true =>
            rw [hBeq0] at hRun
            dsimp only at hRun
            obtain ⟨rfl, hRunP⟩ := Prod.mk.inj (Option.some.inj hRun)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRunP
            have hMask0 : msMask = 0 := Nat.beq_eq.mp hBeq0
            subst hMask0
            exact ⟨hCv, fun msId hActBit => hDone msId hActBit (Nat.zero_testBit msId)⟩
        | false =>
            rw [hBeq0] at hRun
            dsimp only at hRun
            have hMaskNe0 : msMask ≠ 0 := fun hEq => by
              rw [Nat.beq_eq.mpr hEq] at hBeq0
              cases hBeq0
            have hnMs256Pow : nMs ≤ 2 ^ 8 := le_trans hnMs (by decide)
            have hCtzStep := hCtzClear 8 nMs msMask hnMs256Pow hMaskLt hMaskNe0
            dsimp only at hCtzStep
            obtain ⟨msId0, hmsId0Def⟩ : ∃ x : ℕ, khCtzBin 8 msMask 0 = x := ⟨_, rfl⟩
            rw [hmsId0Def] at hCtzStep hRun
            rcases hCtzStep with ⟨hMsId0Lt, _, _, hSubClear, hNextLt, hPopStep⟩
            obtain ⟨msMaskNext, hmsMaskNextDef⟩ : ∃ x : ℕ, Nat.sub msMask (Nat.shiftLeft 1 msId0) = x := ⟨_, rfl⟩
            rw [hmsMaskNextDef] at hSubClear hNextLt hPopStep hRun
            have hMsId0256 : msId0 < 256 := lt_of_lt_of_le hMsId0Lt hnMs
            have hNextPop : ((List.range nMs).filter (fun j => msMaskNext.testBit j)).length ≤ mRem :=
              hLeOfAddOneEq _ _ mRem hPopStep hPop
            rw [(hRNat msMaskNext).2] at hRun
            dsimp only at hRun
            cases hUgRun : khV3UgLoop mVec midPiv (khVec256Get mVec midPiv) msId0
                (khVec256Get mVec msId0) (khVec256Get activeM01ByMs msId0) ugList [] tC vC with
            | none =>
                rw [hUgRun] at hRun
                dsimp only at hRun
                cases hRun
            | some resUg =>
                rw [hUgRun] at hRun
                rcases resUg with ⟨msGOps, tC1, vC1⟩
                dsimp only at hRun
                obtain ⟨hCv1, hPerMs0⟩ := hUgFull msId0 tC vC msGOps tC1 vC1 hMsId0Lt hCv hUgRun
                have hVSet := hV256Set (khReifyHead some) hRHeadGOp gOpV msId0 msGOps
                rw [hVSet.1] at hRun
                dsimp only at hRun
                apply ih msMaskNext (khVec256Set (khReifyHead some) gOpV msId0 msGOps) tC1 vC1
                  hNextLt hNextPop hCv1 ?_ hRun
                intro j hjAct hjNextF
                have hjLt256 : j < 256 := lt_of_lt_of_le (hActBitLt j hjAct) hnMs
                rw [hVSet.2 hMsId0256 j hjLt256]
                by_cases hjEq : j = msId0
                · rw [if_pos hjEq, hjEq]
                  exact hPerMs0
                · rw [if_neg hjEq]
                  rw [hSubClear, (hBitSetClear msMask msId0 j).2, if_neg hjEq] at hjNextF
                  exact hDone j hjAct hjNextF
  have hInitMsPop : ((List.range nMs).filter (fun j => activeMsMask.testBit j)).length ≤ 256 := by
    calc ((List.range nMs).filter (fun j => activeMsMask.testBit j)).length
      ≤ (List.range nMs).length := List.length_filter_le _ _
    _ = nMs := List.length_range
    _ ≤ 256 := hnMs
  obtain ⟨hFinalCaches, hFinalPerMs⟩ :=
    hBuildInv 256 activeMsMask (khVec256Const []) tCache vCache
      hActMsLt hInitMsPop hCaches
      (fun _ hT hF => by rw [hT] at hF; cases hF)
      hBG
  have hFinalGOpVec : KhValidGOpVec nMs mVec idH1Vec midPiv gammas activeMsMask activeM01ByMs gOpVec := by
    unfold KhValidGOpVec
    rw [hz64]
    exact ⟨hSumUnpack, hFinalPerMs⟩
  exact ⟨hDExtEq, hDeltaBits, hFinalCaches, hFinalGOpVec⟩

