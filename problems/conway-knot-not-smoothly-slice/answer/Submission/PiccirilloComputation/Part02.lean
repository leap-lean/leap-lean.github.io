import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem jacques_perm_genus_and_matching_cycles : MatchingGenusSpec :=
by
  have h_part1 :
      ∀ (S Cα Cβ Cβα : Type) [Fintype S] [DecidableEq S]
        [Fintype Cα] [Fintype Cβ] [Fintype Cβα]
        (α β : Equiv.Perm S) (orb : Finset S)
        (qα : orb → Cα) (qβ : orb → Cβ) (qβα : orb → Cβα),
      orb.Nonempty →
      (∀ x : S, x ∈ orb ↔ α x ∈ orb) →
      (∀ x : S, x ∈ orb ↔ β x ∈ orb) →
      (∀ x ∈ orb, ∀ y ∈ orb, Relation.EqvGen (fun u v => α u = v ∨ β u = v) x y) →
      Function.Surjective qα → (∀ x y : orb, qα x = qα y ↔ α.SameCycle x.val y.val) →
      Function.Surjective qβ → (∀ x y : orb, qβ x = qβ y ↔ β.SameCycle x.val y.val) →
      Function.Surjective qβα → (∀ x y : orb, qβα x = qβα y ↔ (β * α).SameCycle x.val y.val) →
      ∃ g : ℕ, Fintype.card Cα + Fintype.card Cβ + Fintype.card Cβα + 2 * g =
        orb.card + 2 := by
    classical
    let qCard : ∀ {T : Type} [Fintype T], Setoid T → ℕ :=
      fun {T} _ s => @Fintype.card (Quotient s) (@Quotient.fintype T _ s (Classical.decRel _))
    have h_qCard_le : ∀ {T : Type} [Fintype T] (s : Setoid T), qCard s ≤ Fintype.card T := by
      intro T _ s
      exact @Fintype.card_quotient_le T _ s (Classical.decRel _)
    have h_qCard_surj : ∀ {T C : Type} [Fintype T] [Fintype C] (s : Setoid T) (q : T → C),
        Function.Surjective q → (∀ x y : T, q x = q y ↔ s.r x y) →
        qCard s = Fintype.card C := by
      intro T C _ _ s q hsurj hiff
      letI : Fintype (Quotient s) := @Quotient.fintype T _ s (Classical.decRel _)
      let f : Quotient s → C := @Quotient.lift T C s q (fun a b hab => (hiff a b).mpr hab)
      have hinj : Function.Injective f := by
        intro u v huv
        refine @Quotient.inductionOn₂ T T s s (fun u v => f u = f v → u = v) u v ?_ huv
        intro a b hab
        exact @Quotient.sound T s a b ((hiff a b).mp hab)
      have hfsurj : Function.Surjective f := by
        intro c
        obtain ⟨x, rfl⟩ := hsurj c
        exact ⟨@Quotient.mk T s x, rfl⟩
      exact Fintype.card_of_bijective ⟨hinj, hfsurj⟩
    have h_qCard_iff : ∀ {T : Type} [Fintype T] (s₀ s₁ : Setoid T),
        (∀ a b : T, s₀.r a b ↔ s₁.r a b) → qCard s₀ = qCard s₁ := by
      intro T _ s₀ s₁ hiff
      letI : Fintype (Quotient s₁) := @Quotient.fintype T _ s₁ (Classical.decRel _)
      apply h_qCard_surj s₀ (@Quotient.mk T s₁)
      · intro u
        exact @Quotient.inductionOn T s₁ (fun u => ∃ x, @Quotient.mk T s₁ x = u) u (fun a => ⟨a, rfl⟩)
      · intro x y
        exact ⟨fun h => (hiff x y).mpr (@Quotient.exact T s₁ x y h),
               fun h => @Quotient.sound T s₁ x y ((hiff x y).mp h)⟩
    let mergeRel : ∀ {T : Type}, (T → T → Prop) → T → T → T → T → Prop :=
      fun R₀ x y a b => R₀ a b ∨ (R₀ a x ∧ R₀ b y) ∨ (R₀ a y ∧ R₀ b x)
    have h_merge_equiv : ∀ {T : Type} {R₀ : T → T → Prop} (hE : Equivalence R₀) (x y : T),
        Equivalence (mergeRel R₀ x y) := by
      intro T R₀ hE x y
      refine ⟨?_, ?_, ?_⟩
      · intro a
        exact Or.inl (hE.refl a)
      · intro a b hab
        rcases hab with h1 | ⟨hax, hby⟩ | ⟨hay, hbx⟩
        · exact Or.inl (hE.symm h1)
        · exact Or.inr (Or.inr ⟨hby, hax⟩)
        · exact Or.inr (Or.inl ⟨hbx, hay⟩)
      · intro a b c hab hbc
        rcases hab with hab0 | ⟨hax, hby⟩ | ⟨hay, hbx⟩
        · rcases hbc with hbc0 | ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact Or.inl (hE.trans hab0 hbc0)
          · exact Or.inr (Or.inl ⟨hE.trans hab0 hbx, hcy⟩)
          · exact Or.inr (Or.inr ⟨hE.trans hab0 hby, hcx⟩)
        · rcases hbc with hbc0 | ⟨_, hcy⟩ | ⟨_, hcx⟩
          · exact Or.inr (Or.inl ⟨hax, hE.trans (hE.symm hbc0) hby⟩)
          · exact Or.inr (Or.inl ⟨hax, hcy⟩)
          · exact Or.inl (hE.trans hax (hE.symm hcx))
        · rcases hbc with hbc0 | ⟨_, hcy⟩ | ⟨_, hcx⟩
          · exact Or.inr (Or.inr ⟨hay, hE.trans (hE.symm hbc0) hbx⟩)
          · exact Or.inl (hE.trans hay (hE.symm hcy))
          · exact Or.inr (Or.inr ⟨hay, hcx⟩)
    have h_qCard_merge : ∀ {T : Type} [Fintype T] (s₀ s₁ : Setoid T) (x y : T),
        ¬ s₀.r x y →
        s₁.r x y →
        (∀ a b : T, s₀.r a b → s₁.r a b) →
        (∀ a b : T, s₁.r a b → mergeRel s₀.r x y a b) →
        qCard s₀ = qCard s₁ + 1 := by
      intro T _ s₀ s₁ x y hn hxy₁ h01 h10
      letI : Fintype (Quotient s₀) := @Quotient.fintype T _ s₀ (Classical.decRel _)
      letI : Fintype (Quotient s₁) := @Quotient.fintype T _ s₁ (Classical.decRel _)
      let π : Quotient s₀ → Quotient s₁ :=
        @Quotient.lift T (Quotient s₁) s₀ (@Quotient.mk T s₁)
          (fun a b hab => @Quotient.sound T s₁ a b (h01 a b hab))
      let qx : Quotient s₀ := @Quotient.mk T s₀ x
      let qy : Quotient s₀ := @Quotient.mk T s₀ y
      have hqxy : qx ≠ qy := fun h => hn (@Quotient.exact T s₀ x y h)
      have hπxy : π qx = π qy := @Quotient.sound T s₁ x y hxy₁
      let U : Finset (Quotient s₀) := Finset.univ.erase qy
      let V : Finset (Quotient s₁) := Finset.univ
      have hbij : U.card = V.card := by
        refine Finset.card_bij (fun u _ => π u) ?_ ?_ ?_
        · intro u _; exact Finset.mem_univ _
        · intro u₁ hu₁ u₂ hu₂ heq
          have hne₁ : u₁ ≠ qy := (Finset.mem_erase.mp hu₁).1
          have hne₂ : u₂ ≠ qy := (Finset.mem_erase.mp hu₂).1
          refine (@Quotient.inductionOn₂ T T s₀ s₀
            (fun u₁ u₂ => u₁ ≠ qy → u₂ ≠ qy → π u₁ = π u₂ → u₁ = u₂) u₁ u₂ ?_) hne₁ hne₂ heq
          intro a b ha_ne hb_ne hab_eq
          have hs1 : s₁.r a b := @Quotient.exact T s₁ a b hab_eq
          rcases h10 a b hs1 with hs0 | ⟨_, hby⟩ | ⟨hay, _⟩
          · exact @Quotient.sound T s₀ a b hs0
          · exact absurd (@Quotient.sound T s₀ b y hby) hb_ne
          · exact absurd (@Quotient.sound T s₀ a y hay) ha_ne
        · intro w _
          refine @Quotient.inductionOn T s₁ (fun w => ∃ u, ∃ hu : u ∈ U, π u = w) w ?_
          intro a
          let u₀ : Quotient s₀ := @Quotient.mk T s₀ a
          by_cases huy : u₀ = qy
          · refine ⟨qx, Finset.mem_erase.mpr ⟨hqxy, Finset.mem_univ _⟩, ?_⟩
            have hπu0 : π u₀ = @Quotient.mk T s₁ a := rfl
            rw [hπxy, ← huy, hπu0]
          · exact ⟨u₀, Finset.mem_erase.mpr ⟨huy, Finset.mem_univ _⟩, rfl⟩
      have herase : U.card + 1 = (Finset.univ : Finset (Quotient s₀)).card :=
        Finset.card_erase_add_one (Finset.mem_univ qy)
      dsimp [qCard]
      rw [← Finset.card_univ, ← Finset.card_univ, ← herase, hbij]
    have h_sameCycle_pow : ∀ {T : Type} (σ : Equiv.Perm T) (x : T) (n : ℕ),
        σ.SameCycle x ((σ ^ n) x) := by
      intro T σ x n
      induction n with
      | zero =>
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          exact Equiv.Perm.SameCycle.refl σ x
      | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact Equiv.Perm.sameCycle_apply_right.mpr ih
    have h_sameCycle_imp : ∀ {T : Type} [Fintype T] [DecidableEq T]
        (σ : Equiv.Perm T) {E : T → T → Prop} (hE : Equivalence E),
        (∀ z : T, E z (σ z)) → ∀ a b : T, σ.SameCycle a b → E a b := by
      intro T _ _ σ E hE hstep a b hab
      have hpow : ∀ n : ℕ, E a ((σ ^ n) a) := by
        intro n
        induction n with
        | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
            exact hE.refl a
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact hE.trans ih (hstep _)
      obtain ⟨i, _, _, hi_eq⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ hab
      rw [← hi_eq]
      exact hpow i
    have h_swap_merge : ∀ {T : Type} [Fintype T] [DecidableEq T]
        (γ : Equiv.Perm T) {x y : T},
        x ≠ y → ¬ γ.SameCycle x y →
        (Equiv.swap x y * γ).SameCycle x y ∧
        qCard (Equiv.Perm.SameCycle.setoid γ) =
          qCard (Equiv.Perm.SameCycle.setoid (Equiv.swap x y * γ)) + 1 := by
      intro T _ _ γ x y hxy_ne hn_sc
      let τ := Equiv.swap x y
      let γ' := τ * γ
      have hex_ret : ∃ i : ℕ, 0 < i ∧ (γ ^ i) x = x := by
        obtain ⟨i, hi_pos, _, hi_eq⟩ :=
          Equiv.Perm.SameCycle.exists_pow_eq γ (Equiv.Perm.SameCycle.refl γ x)
        exact ⟨i, hi_pos, hi_eq⟩
      let L := Nat.find hex_ret
      have hL_spec : 0 < L ∧ (γ ^ L) x = x := Nat.find_spec hex_ret
      have hL_pos : 0 < L := hL_spec.1
      have hL_eq : (γ ^ L) x = x := hL_spec.2
      have h_agree : ∀ t : ℕ, t < L → (γ' ^ t) x = (γ ^ t) x := by
        intro t
        induction t with
        | zero =>
            intro _
            simp
        | succ t ih =>
            intro ht1
            have ht : t < L := Nat.lt_of_succ_lt ht1
            rw [pow_succ', Equiv.Perm.mul_apply, ih ht]
            change τ (γ ((γ ^ t) x)) = (γ ^ (t + 1)) x
            have h_pow_t1 : γ ((γ ^ t) x) = (γ ^ (t + 1)) x := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [h_pow_t1]
            have h_ne_x : (γ ^ (t + 1)) x ≠ x := by
              intro hx_eq
              exact Nat.find_min hex_ret ht1 ⟨Nat.succ_pos t, hx_eq⟩
            have h_ne_y : (γ ^ (t + 1)) x ≠ y := by
              intro hy_eq
              apply hn_sc
              rw [← hy_eq]
              exact h_sameCycle_pow γ x (t + 1)
            exact Equiv.swap_apply_of_ne_of_ne h_ne_x h_ne_y
      have hγ'_L : (γ' ^ L) x = y := by
        have hL_pred : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
        rw [← hL_pred, pow_succ', Equiv.Perm.mul_apply, h_agree (L - 1) (by omega)]
        change τ (γ ((γ ^ (L - 1)) x)) = y
        have h_pow_L : γ ((γ ^ (L - 1)) x) = (γ ^ L) x := by
          conv_rhs => rw [← hL_pred]
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h_pow_L, hL_eq]
        exact Equiv.swap_apply_left x y
      have h_sc_xy : γ'.SameCycle x y := by
        rw [← hγ'_L]
        exact h_sameCycle_pow γ' x L
      have h01 : ∀ a b : T, γ.SameCycle a b → γ'.SameCycle a b := by
        apply h_sameCycle_imp γ (Equiv.Perm.SameCycle.equivalence γ')
        intro z
        have hz' : γ'.SameCycle z (τ (γ z)) :=
          Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl γ' z)
        by_cases hzx : γ z = x
        · rw [hzx] at hz' ⊢
          rw [Equiv.swap_apply_left] at hz'
          exact hz'.trans h_sc_xy.symm
        · by_cases hzy : γ z = y
          · rw [hzy] at hz' ⊢
            rw [Equiv.swap_apply_right] at hz'
            exact hz'.trans h_sc_xy
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz'
            exact hz'
      have h10 : ∀ a b : T, γ'.SameCycle a b → mergeRel γ.SameCycle x y a b := by
        apply h_sameCycle_imp γ' (h_merge_equiv (Equiv.Perm.SameCycle.equivalence γ) x y)
        intro z
        have hz : γ.SameCycle z (γ z) :=
          Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl γ z)
        change mergeRel γ.SameCycle x y z (τ (γ z))
        by_cases hzx : γ z = x
        · rw [hzx] at hz ⊢
          rw [Equiv.swap_apply_left]
          exact Or.inr (Or.inl ⟨hz, Equiv.Perm.SameCycle.refl γ y⟩)
        · by_cases hzy : γ z = y
          · rw [hzy] at hz ⊢
            rw [Equiv.swap_apply_right]
            exact Or.inr (Or.inr ⟨hz, Equiv.Perm.SameCycle.refl γ x⟩)
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
            exact Or.inl hz
      exact ⟨h_sc_xy, h_qCard_merge
        (Equiv.Perm.SameCycle.setoid γ) (Equiv.Perm.SameCycle.setoid γ') x y
        hn_sc h_sc_xy h01 h10⟩
    have h_swap_split : ∀ {T : Type} [Fintype T] [DecidableEq T]
        (γ : Equiv.Perm T) {x y : T},
        x ≠ y → γ.SameCycle x y →
        ¬ (Equiv.swap x y * γ).SameCycle x y ∧
        qCard (Equiv.Perm.SameCycle.setoid (Equiv.swap x y * γ)) =
          qCard (Equiv.Perm.SameCycle.setoid γ) + 1 := by
      intro T _ _ γ x y hxy_ne h_sc
      let τ := Equiv.swap x y
      let γ' := τ * γ
      have hex_xy : ∃ i : ℕ, 0 < i ∧ (γ ^ i) x = y := by
        obtain ⟨i, hi_pos, _, hi_eq⟩ := Equiv.Perm.SameCycle.exists_pow_eq γ h_sc
        exact ⟨i, hi_pos, hi_eq⟩
      let k := Nat.find hex_xy
      have hk_spec : 0 < k ∧ (γ ^ k) x = y := Nat.find_spec hex_xy
      have hk_pos : 0 < k := hk_spec.1
      have hk_eq : (γ ^ k) x = y := hk_spec.2
      have h_agree : ∀ t : ℕ, t < k → (γ' ^ t) x = (γ ^ t) x := by
        intro t
        induction t with
        | zero =>
            intro _
            simp
        | succ t ih =>
            intro ht1
            have ht : t < k := Nat.lt_of_succ_lt ht1
            rw [pow_succ', Equiv.Perm.mul_apply, ih ht]
            change τ (γ ((γ ^ t) x)) = (γ ^ (t + 1)) x
            have h_pow_t1 : γ ((γ ^ t) x) = (γ ^ (t + 1)) x := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [h_pow_t1]
            have h_ne_y : (γ ^ (t + 1)) x ≠ y := by
              intro hy_eq
              exact Nat.find_min hex_xy ht1 ⟨Nat.succ_pos t, hy_eq⟩
            have h_ne_x : (γ ^ (t + 1)) x ≠ x := by
              intro hx_eq
              have hkm_lt : k - (t + 1) < k := by omega
              have hkm_pos : 0 < k - (t + 1) := by omega
              have hkm_eq : (γ ^ (k - (t + 1))) x = y := by
                have h_add : k - (t + 1) + (t + 1) = k := by omega
                have h_app : (γ ^ k) x = (γ ^ (k - (t + 1))) ((γ ^ (t + 1)) x) := by
                  conv_lhs => rw [← h_add, pow_add, Equiv.Perm.mul_apply]
                rw [hx_eq, hk_eq] at h_app
                exact h_app.symm
              exact Nat.find_min hex_xy hkm_lt ⟨hkm_pos, hkm_eq⟩
            exact Equiv.swap_apply_of_ne_of_ne h_ne_x h_ne_y
      have hγ'_k : (γ' ^ k) x = x := by
        have hk_pred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        rw [← hk_pred, pow_succ', Equiv.Perm.mul_apply, h_agree (k - 1) (by omega)]
        change τ (γ ((γ ^ (k - 1)) x)) = x
        have h_pow_k : γ ((γ ^ (k - 1)) x) = (γ ^ k) x := by
          conv_rhs => rw [← hk_pred]
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h_pow_k, hk_eq]
        exact Equiv.swap_apply_right x y
      let P : T → Prop := fun z => ∃ t < k, z = (γ ^ t) x
      have hPx : P x := ⟨0, hk_pos, by simp⟩
      have hnPy : ¬ P y := by
        rintro ⟨t, htk, hty⟩
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp at hty
          exact hxy_ne hty.symm
        · exact Nat.find_min hex_xy htk ⟨ht_pos, hty.symm⟩
      have hP_step : ∀ z : T, P z → P (γ' z) := by
        rintro z ⟨t, htk, rfl⟩
        rw [← h_agree t htk]
        have h_succ : γ' ((γ' ^ t) x) = (γ' ^ (t + 1)) x := by
          rw [pow_succ']
          rfl
        rw [h_succ]
        by_cases ht1 : t + 1 < k
        · exact ⟨t + 1, ht1, h_agree (t + 1) ht1⟩
        · have htk_eq : t + 1 = k := by omega
          rw [htk_eq, hγ'_k]
          exact hPx
      have hP_pow : ∀ n : ℕ, P ((γ' ^ n) x) := by
        intro n
        induction n with
        | zero => simpa using hPx
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact hP_step _ ih
      have hn_sc' : ¬ γ'.SameCycle x y := by
        intro hsc'
        obtain ⟨n, _, _, hn_eq⟩ := Equiv.Perm.SameCycle.exists_pow_eq γ' hsc'
        have hPy : P y := hn_eq ▸ hP_pow n
        exact hnPy hPy
      have h_inv : τ * γ' = γ := by
        dsimp [γ', τ]
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hm := (h_swap_merge γ' hxy_ne hn_sc').2
      rw [h_inv] at hm
      exact ⟨hn_sc', hm⟩
    have h_global : ∀ (T : Type) [Fintype T] [DecidableEq T] (α β : Equiv.Perm T),
        ∃ g : ℕ,
          qCard (Equiv.Perm.SameCycle.setoid α) +
          qCard (Equiv.Perm.SameCycle.setoid β) +
          qCard (Equiv.Perm.SameCycle.setoid (β * α)) + 2 * g =
          Fintype.card T +
            2 * qCard (Relation.EqvGen.setoid (fun u v : T => α u = v ∨ β u = v)) := by
      intro T _ _ α
      suffices h_ind : ∀ (d : ℕ) (β : Equiv.Perm T),
          Fintype.card T - qCard (Equiv.Perm.SameCycle.setoid β) = d →
          ∃ g : ℕ,
            qCard (Equiv.Perm.SameCycle.setoid α) +
            qCard (Equiv.Perm.SameCycle.setoid β) +
            qCard (Equiv.Perm.SameCycle.setoid (β * α)) + 2 * g =
            Fintype.card T +
              2 * qCard (Relation.EqvGen.setoid (fun u v : T => α u = v ∨ β u = v)) by
        intro β
        exact h_ind _ β rfl
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
          intro β hd
          by_cases hβ1 : β = 1
          · subst hβ1
            rw [one_mul]
            have hc1 : qCard (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm T)) = Fintype.card T := by
              apply h_qCard_surj (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm T)) id
                Function.surjective_id
              intro x y
              exact (Equiv.Perm.sameCycle_one).symm
            have hk1 : qCard (Equiv.Perm.SameCycle.setoid α) =
                qCard (Relation.EqvGen.setoid (fun u v : T => α u = v ∨ (1 : Equiv.Perm T) u = v)) := by
              apply h_qCard_iff
              intro a b
              constructor
              · apply h_sameCycle_imp α (Relation.EqvGen.is_equivalence _)
                intro z
                exact Relation.EqvGen.rel z (α z) (Or.inl rfl)
              · intro hgen
                induction hgen with
                | rel u v huv =>
                    rcases huv with hαu | h1u
                    · rw [← hαu]
                      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl α u)
                    · have huv_eq : u = v := h1u
                      rw [huv_eq]
                | refl u => exact Equiv.Perm.SameCycle.refl α u
                | symm u v _ ihg => exact ihg.symm
                | trans u w v _ _ ih1 ih2 => exact ih1.trans ih2
            refine ⟨0, ?_⟩
            omega
          · have hex_ne : ∃ x : T, β x ≠ x := by
              by_contra hall
              apply hβ1
              ext x
              exact Classical.not_not.mp (fun hne => hall ⟨x, hne⟩)
            obtain ⟨x, hx_ne⟩ := hex_ne
            let y := β x
            have hxy_ne : x ≠ y := hx_ne.symm
            let τ := Equiv.swap x y
            let β₀ := τ * β
            have hτβ₀ : τ * β₀ = β := by
              dsimp [β₀, τ]
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
            have hβ₀_fix : β₀ x = x := by
              change τ (β x) = x
              exact Equiv.swap_apply_right x y
            have hβ₀_pow : ∀ n : ℕ, (β₀ ^ n) x = x := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                  rw [pow_succ', Equiv.Perm.mul_apply, ihn, hβ₀_fix]
            have hn_β₀_sc : ¬ β₀.SameCycle x y := by
              intro hsc
              obtain ⟨n, _, _, hn_eq⟩ := Equiv.Perm.SameCycle.exists_pow_eq β₀ hsc
              rw [hβ₀_pow n] at hn_eq
              exact hxy_ne hn_eq
            have hcβ₀ : qCard (Equiv.Perm.SameCycle.setoid β₀) =
                qCard (Equiv.Perm.SameCycle.setoid β) + 1 := by
              have hm := (h_swap_merge β₀ hxy_ne hn_β₀_sc).2
              rw [hτβ₀] at hm
              exact hm
            have hcβ₀_le : qCard (Equiv.Perm.SameCycle.setoid β₀) ≤ Fintype.card T :=
              h_qCard_le _
            have hd₀_lt : Fintype.card T - qCard (Equiv.Perm.SameCycle.setoid β₀) < d := by
              omega
            obtain ⟨g₀, hg₀⟩ := ih _ hd₀_lt β₀ rfl
            let sJ₀ := Relation.EqvGen.setoid (fun u v : T => α u = v ∨ β₀ u = v)
            let sJ₁ := Relation.EqvGen.setoid (fun u v : T => α u = v ∨ β u = v)
            have hJ₁_xy : sJ₁.r x y := Relation.EqvGen.rel x y (Or.inr rfl)
            have hJ_01 : ∀ a b : T, sJ₀.r a b → sJ₁.r a b := by
              intro a b hab
              induction hab with
              | rel u v huv =>
                  rcases huv with hαu | hβ₀u
                  · exact Relation.EqvGen.rel u v (Or.inl hαu)
                  · rw [← hβ₀u]
                    change sJ₁.r u (τ (β u))
                    have hbu : sJ₁.r u (β u) := Relation.EqvGen.rel u (β u) (Or.inr rfl)
                    by_cases hbx : β u = x
                    · rw [hbx] at hbu ⊢
                      rw [Equiv.swap_apply_left]
                      exact Relation.EqvGen.trans _ _ _ hbu hJ₁_xy
                    · by_cases hby : β u = y
                      · rw [hby] at hbu ⊢
                        rw [Equiv.swap_apply_right]
                        exact Relation.EqvGen.trans _ _ _ hbu (Relation.EqvGen.symm _ _ hJ₁_xy)
                      · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
                        exact hbu
              | refl u => exact Relation.EqvGen.refl u
              | symm u v _ ihg => exact Relation.EqvGen.symm _ _ ihg
              | trans u w v _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            have hJ_10 : ∀ a b : T, sJ₁.r a b → mergeRel sJ₀.r x y a b := by
              have hM_eqv := h_merge_equiv (Relation.EqvGen.is_equivalence
                (fun u v : T => α u = v ∨ β₀ u = v)) x y
              intro a b hab
              induction hab with
              | rel u v huv =>
                  rcases huv with hαu | hβu
                  · exact Or.inl (Relation.EqvGen.rel u v (Or.inl hαu))
                  · rw [← hβu, ← hτβ₀]
                    change mergeRel sJ₀.r x y u (τ (β₀ u))
                    have hb0u : sJ₀.r u (β₀ u) := Relation.EqvGen.rel u (β₀ u) (Or.inr rfl)
                    by_cases hb0x : β₀ u = x
                    · rw [hb0x] at hb0u ⊢
                      rw [Equiv.swap_apply_left]
                      exact Or.inr (Or.inl ⟨hb0u, Relation.EqvGen.refl y⟩)
                    · by_cases hb0y : β₀ u = y
                      · rw [hb0y] at hb0u ⊢
                        rw [Equiv.swap_apply_right]
                        exact Or.inr (Or.inr ⟨hb0u, Relation.EqvGen.refl x⟩)
                      · rw [Equiv.swap_apply_of_ne_of_ne hb0x hb0y]
                        exact Or.inl hb0u
              | refl u => exact hM_eqv.refl u
              | symm u v _ ihg => exact hM_eqv.symm ihg
              | trans u w v _ _ ih1 ih2 => exact hM_eqv.trans ih1 ih2
            have hJ_same : sJ₀.r x y → qCard sJ₀ = qCard sJ₁ := by
              intro hJ₀_xy
              apply h_qCard_iff
              intro a b
              refine ⟨hJ_01 a b, fun h1 => ?_⟩
              rcases hJ_10 a b h1 with h0 | ⟨hax, hby⟩ | ⟨hay, hbx⟩
              · exact h0
              · exact Relation.EqvGen.trans _ _ _ hax
                  (Relation.EqvGen.trans _ _ _ hJ₀_xy (Relation.EqvGen.symm _ _ hby))
              · exact Relation.EqvGen.trans _ _ _ hay
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hJ₀_xy)
                    (Relation.EqvGen.symm _ _ hbx))
            have h_mul_assoc : β * α = τ * (β₀ * α) := by
              rw [← hτβ₀, mul_assoc]
            by_cases h_sc_βα : (β₀ * α).SameCycle x y
            · have hc_βα : qCard (Equiv.Perm.SameCycle.setoid (β * α)) =
                  qCard (Equiv.Perm.SameCycle.setoid (β₀ * α)) + 1 := by
                rw [h_mul_assoc]
                exact (h_swap_split (β₀ * α) hxy_ne h_sc_βα).2
              have hJ₀_xy : sJ₀.r x y := by
                apply h_sameCycle_imp (β₀ * α) (Relation.EqvGen.is_equivalence _) _ x y h_sc_βα
                intro z
                exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel z (α z) (Or.inl rfl))
                  (Relation.EqvGen.rel (α z) (β₀ (α z)) (Or.inr rfl))
              have hk_eq := hJ_same hJ₀_xy
              refine ⟨g₀, ?_⟩
              change qCard _ + qCard _ + qCard _ + 2 * g₀ = Fintype.card T + 2 * qCard sJ₁
              change qCard _ + qCard _ + qCard _ + 2 * g₀ = Fintype.card T + 2 * qCard sJ₀ at hg₀
              omega
            · have hc_βα : qCard (Equiv.Perm.SameCycle.setoid (β₀ * α)) =
                  qCard (Equiv.Perm.SameCycle.setoid (β * α)) + 1 := by
                have hm := (h_swap_merge (β₀ * α) hxy_ne h_sc_βα).2
                rw [← h_mul_assoc] at hm
                exact hm
              change qCard _ + qCard _ + qCard _ + 2 * g₀ = Fintype.card T + 2 * qCard sJ₀ at hg₀
              by_cases hJ₀_xy : sJ₀.r x y
              · have hk_eq := hJ_same hJ₀_xy
                refine ⟨g₀ + 1, ?_⟩
                change qCard _ + qCard _ + qCard _ + 2 * (g₀ + 1) = Fintype.card T + 2 * qCard sJ₁
                omega
              · have hk_merge : qCard sJ₀ = qCard sJ₁ + 1 :=
                  h_qCard_merge sJ₀ sJ₁ x y hJ₀_xy hJ₁_xy hJ_01 hJ_10
                refine ⟨g₀, ?_⟩
                change qCard _ + qCard _ + qCard _ + 2 * g₀ = Fintype.card T + 2 * qCard sJ₁
                omega
    intro S Cα Cβ Cβα _ _ _ _ _ α β orb qα qβ qβα hne hα_inv hβ_inv hConn
      hqα_surj hqα_iff hqβ_surj hqβ_iff hqβα_surj hqβα_iff
    have hf : ∀ x : S, α x ∈ orb ↔ x ∈ orb := fun x => (hα_inv x).symm
    have hg : ∀ x : S, β x ∈ orb ↔ x ∈ orb := fun x => (hβ_inv x).symm
    have hβα_mem : ∀ x : S, (β * α) x ∈ orb ↔ x ∈ orb := fun x =>
      (hg (α x)).trans (hf x)
    let α₀ : Equiv.Perm orb := α.subtypePerm hf
    let β₀ : Equiv.Perm orb := β.subtypePerm hg
    have hβα_sub : β₀ * α₀ = (β * α).subtypePerm hβα_mem := by
      ext x
      rfl
    obtain ⟨g, hg_eq⟩ := h_global orb α₀ β₀
    have hcα : qCard (Equiv.Perm.SameCycle.setoid α₀) = Fintype.card Cα := by
      apply h_qCard_surj _ qα hqα_surj
      intro x y
      exact (hqα_iff x y).trans (Equiv.Perm.sameCycle_subtypePerm).symm
    have hcβ : qCard (Equiv.Perm.SameCycle.setoid β₀) = Fintype.card Cβ := by
      apply h_qCard_surj _ qβ hqβ_surj
      intro x y
      exact (hqβ_iff x y).trans (Equiv.Perm.sameCycle_subtypePerm).symm
    have hcβα : qCard (Equiv.Perm.SameCycle.setoid (β₀ * α₀)) = Fintype.card Cβα := by
      apply h_qCard_surj _ qβα hqβα_surj
      intro x y
      rw [hqβα_iff x y, hβα_sub]
      exact (Equiv.Perm.sameCycle_subtypePerm).symm
    have hConn_orb : ∀ a b : orb, Relation.EqvGen (fun u v : orb => α₀ u = v ∨ β₀ u = v) a b := by
      have h_lift : ∀ (u v : S),
          Relation.EqvGen (fun a b : S => α a = b ∨ β a = b) u v →
          (u ∈ orb ↔ v ∈ orb) ∧
          (∀ (hu : u ∈ orb) (hv : v ∈ orb),
            Relation.EqvGen (fun a b : orb => α₀ a = b ∨ β₀ a = b) ⟨u, hu⟩ ⟨v, hv⟩) := by
        intro u v hgen
        induction hgen with
        | rel a b hab =>
            rcases hab with hαa | hβa
            · refine ⟨by rw [← hαa]; exact hα_inv a, fun ha hb => ?_⟩
              apply Relation.EqvGen.rel
              left
              ext
              exact hαa
            · refine ⟨by rw [← hβa]; exact hβ_inv a, fun ha hb => ?_⟩
              apply Relation.EqvGen.rel
              right
              ext
              exact hβa
        | refl a =>
            refine ⟨Iff.rfl, fun ha hb => ?_⟩
            exact Relation.EqvGen.refl (⟨a, ha⟩ : orb)
        | symm a b _ ih =>
            refine ⟨ih.1.symm, fun hb ha => ?_⟩
            exact Relation.EqvGen.symm _ _ (ih.2 ha hb)
        | trans a w b _ _ ih1 ih2 =>
            refine ⟨ih1.1.trans ih2.1, fun ha hb => ?_⟩
            have hw : w ∈ orb := ih1.1.mp ha
            exact Relation.EqvGen.trans _ _ _ (ih1.2 ha hw) (ih2.2 hw hb)
      intro a b
      exact (h_lift a.val b.val (hConn a.val a.prop b.val b.prop)).2 a.prop b.prop
    have hkJ : qCard (Relation.EqvGen.setoid (fun u v : orb => α₀ u = v ∨ β₀ u = v)) = 1 := by
      rw [← Fintype.card_unit]
      apply h_qCard_surj _ (fun _ : orb => ())
      · intro u
        obtain ⟨x₀, hx₀⟩ := hne
        cases u
        exact ⟨⟨x₀, hx₀⟩, rfl⟩
      · intro x y
        exact ⟨fun _ => hConn_orb x y, fun _ => rfl⟩
    rw [hcα, hcβ, hcβα, hkJ, Fintype.card_coe] at hg_eq
    exact ⟨g, by omega⟩

  have h_part2 :
      ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
        List.Pairwise (· < ·) B ∧
        B.length = 2 * (B.length / 2) ∧
        (B.filter col).length = B.length / 2 ∧
        (B.filter (fun x => !col x)).length = B.length / 2 ∧
        ∀ M : KhMatching, IsBipartiteMatching B col M →
          M.Nodup ∧
          M.length = B.length / 2 ∧
          B.length = 2 * M.length ∧
          (∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 ∧ col p.1 ≠ col p.2 ∧
            khPartner M p.1 = p.2 ∧ khPartner M p.2 = p.1) ∧
          (∀ x ∈ B, khPartner M x ∈ B ∧ khPartner M x ≠ x ∧
            khPartner M (khPartner M x) = x ∧
            col (khPartner M x) = !col x ∧
            ∃! i : Fin M.length, (M[i.val]'i.isLt).1 = x ∨ (M[i.val]'i.isLt).2 = x) ∧
          (∀ u : ℕ, khPartner M (khPartner M u) = u) := by
    have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys ih =>
          unfold insertSortedNat
          cases Nat.ble x y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (ih.cons y).trans (List.Perm.swap x y ys)
          · simp only [↓reduceIte]
            exact List.Perm.refl _
    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x xs ih =>
          unfold sortNatList
          exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)
    have h_flat_idx : ∀ (L : KhMatching),
        (L.flatMap (fun p => [p.1, p.2])).length = 2 * L.length ∧
        (∀ (i : ℕ) (hi : i < L.length)
           (h0 : 2 * i < (L.flatMap (fun p => [p.1, p.2])).length)
           (h1 : 2 * i + 1 < (L.flatMap (fun p => [p.1, p.2])).length),
           (L.flatMap (fun p => [p.1, p.2]))[2 * i]'h0 = (L[i]'hi).1 ∧
           (L.flatMap (fun p => [p.1, p.2]))[2 * i + 1]'h1 = (L[i]'hi).2) ∧
        (∀ (k : ℕ) (hk : k < (L.flatMap (fun p => [p.1, p.2])).length)
           (hk2 : k / 2 < L.length),
           (L.flatMap (fun p => [p.1, p.2]))[k]'hk =
             if k % 2 = 0 then (L[k / 2]'hk2).1 else (L[k / 2]'hk2).2) := by
      intro L
      induction L with
      | nil =>
          refine ⟨rfl, ?_, ?_⟩
          · intro i hi; cases hi
          · intro k hk; cases hk
      | cons p ps ih =>
          obtain ⟨ih_len, ih_pair, ih_get⟩ := ih
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
            omega
          · intro i hi h0 h1
            cases i with
            | zero =>
                simp
            | succ j =>
                have hj : j < ps.length := Nat.lt_of_succ_lt_succ hi
                have hj0 : 2 * j < (ps.flatMap (fun q => [q.1, q.2])).length := by omega
                have hj1 : 2 * j + 1 < (ps.flatMap (fun q => [q.1, q.2])).length := by omega
                have h_idx0 : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
                have h_idx1 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
                have hp_sub := ih_pair j hj hj0 hj1
                refine ⟨?_, ?_⟩
                · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                    List.getElem_cons_succ, h_idx0]
                  exact hp_sub.1
                · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                    List.getElem_cons_succ, h_idx1]
                  exact hp_sub.2
          · intro k hk hk2
            match k with
            | 0 =>
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem_cons_zero]
                rfl
            | 1 =>
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem_cons_succ, List.getElem_cons_zero]
                rfl
            | k' + 2 =>
                have hk' : k' < (ps.flatMap (fun q => [q.1, q.2])).length := by
                  simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                    List.length_cons] at hk
                  omega
                have hk'2 : k' / 2 < ps.length := by
                  simp only [List.length_cons] at hk2
                  omega
                have hmod : (k' + 2) % 2 = k' % 2 := by omega
                have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem_cons_succ, hmod]
                rw [ih_get k' hk' hk'2]
                split_ifs <;> simp only [hdiv, List.getElem_cons_succ]
    intro B col hBip
    obtain ⟨hPwB, hEqCol⟩ := hBip
    have h_len_filter : ∀ (xs : List ℕ),
        xs.length = (xs.filter col).length + (xs.filter (fun x => !col x)).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.length_cons, List.filter_cons]
          cases col x <;> simp [ih] <;> omega
    have hB_len_sum := h_len_filter B
    have hB_even : B.length = 2 * (B.length / 2) := by omega
    have hFilT : (B.filter col).length = B.length / 2 := by omega
    have hFilF : (B.filter (fun x => !col x)).length = B.length / 2 := by omega
    have hNodupB : B.Nodup := hPwB.imp (fun h => Nat.ne_of_lt h)
    refine ⟨hPwB, hB_even, hFilT, hFilF, ?_⟩
    intro M ⟨_, hSortFlat, hPairs⟩
    let flatM := M.flatMap (fun p => [p.1, p.2])
    have hPerm : flatM.Perm B := by
      have hp := (h_sort_perm flatM).symm
      rw [hSortFlat] at hp
      exact hp
    have hNodupFlat : flatM.Nodup := hPerm.nodup_iff.mpr hNodupB
    obtain ⟨hFlatLen, hFlatPair, hFlatGet⟩ := h_flat_idx M
    change flatM.length = 2 * M.length at hFlatLen
    have hLenFlatB : flatM.length = B.length := hPerm.length_eq
    have hBLen2M : B.length = 2 * M.length := by omega
    have hMLenHalf : M.length = B.length / 2 := by omega
    have hNodupM : M.Nodup := by
      rw [List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj hij hEq
      have hi0 : 2 * i < flatM.length := by omega
      have hi1 : 2 * i + 1 < flatM.length := by omega
      have hj0 : 2 * j < flatM.length := by omega
      have hj1 : 2 * j + 1 < flatM.length := by omega
      have heq0 : flatM[2 * i]'hi0 = flatM[2 * j]'hj0 := by
        rw [(hFlatPair i hi hi0 hi1).1, (hFlatPair j hj hj0 hj1).1, hEq]
      have h2ij : 2 * i = 2 * j := (List.Nodup.getElem_inj_iff hNodupFlat).mp heq0
      omega
    have hUniqIdx : ∀ (x : ℕ) (i j : Fin M.length),
        ((M[i.val]'i.isLt).1 = x ∨ (M[i.val]'i.isLt).2 = x) →
        ((M[j.val]'j.isLt).1 = x ∨ (M[j.val]'j.isLt).2 = x) →
        i = j := by
      intro x i j hi_or hj_or
      have hi0 : 2 * i.val < flatM.length := by have := i.isLt; omega
      have hi1 : 2 * i.val + 1 < flatM.length := by have := i.isLt; omega
      have hj0 : 2 * j.val < flatM.length := by have := j.isLt; omega
      have hj1 : 2 * j.val + 1 < flatM.length := by have := j.isLt; omega
      have h_ex_i : ∃ b₁ : ℕ, b₁ < 2 ∧ ∃ hb₁ : 2 * i.val + b₁ < flatM.length,
          flatM[2 * i.val + b₁]'hb₁ = x := by
        rcases hi_or with h1 | h2
        · exact ⟨0, by omega, hi0, by simpa using (hFlatPair i.val i.isLt hi0 hi1).1.trans h1⟩
        · exact ⟨1, by omega, hi1, (hFlatPair i.val i.isLt hi0 hi1).2.trans h2⟩
      have h_ex_j : ∃ b₂ : ℕ, b₂ < 2 ∧ ∃ hb₂ : 2 * j.val + b₂ < flatM.length,
          flatM[2 * j.val + b₂]'hb₂ = x := by
        rcases hj_or with h1 | h2
        · exact ⟨0, by omega, hj0, by simpa using (hFlatPair j.val j.isLt hj0 hj1).1.trans h1⟩
        · exact ⟨1, by omega, hj1, (hFlatPair j.val j.isLt hj0 hj1).2.trans h2⟩
      obtain ⟨b₁, hb₁_lt, hb₁_len, hb₁_eq⟩ := h_ex_i
      obtain ⟨b₂, hb₂_lt, hb₂_len, hb₂_eq⟩ := h_ex_j
      have h_inj : 2 * i.val + b₁ = 2 * j.val + b₂ :=
        (List.Nodup.getElem_inj_iff hNodupFlat).mp (hb₁_eq.trans hb₂_eq.symm)
      exact Fin.ext (by omega)
    have hPairProps : ∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 ∧ col p.1 ≠ col p.2 ∧
        khPartner M p.1 = p.2 ∧ khPartner M p.2 = p.1 := by
      intro p hp
      have hp1_flat : p.1 ∈ flatM := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hp2_flat : p.2 ∈ flatM := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hp1_B : p.1 ∈ B := hPerm.subset hp1_flat
      have hp2_B : p.2 ∈ B := hPerm.subset hp2_flat
      obtain ⟨hlt, hcol_ne⟩ := hPairs p hp
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hp
      have h_find_eq : ∀ (x : ℕ), (p.1 = x ∨ p.2 = x) →
          M.find? (fun q => Nat.beq q.1 x || Nat.beq q.2 x) = some p := by
        intro x hx
        let pred : ℕ × ℕ → Bool := fun q => Nat.beq q.1 x || Nat.beq q.2 x
        have hpred_p : pred p = true := by
          dsimp [pred]
          rcases hx with rfl | rfl <;> simp
        cases hfind : M.find? pred with
        | none =>
            have hfalse := List.find?_eq_none.mp hfind p hp
            rw [hpred_p] at hfalse
            exact absurd rfl hfalse
        | some q =>
            have hq_mem : q ∈ M := List.mem_of_find?_eq_some hfind
            have hq_pred : pred q = true := List.find?_some hfind
            have hq_or : q.1 = x ∨ q.2 = x := by
              dsimp [pred] at hq_pred
              rw [Bool.or_eq_true] at hq_pred
              rcases hq_pred with h1 | h2
              · exact Or.inl (Nat.eq_of_beq_eq_true h1)
              · exact Or.inr (Nat.eq_of_beq_eq_true h2)
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hq_mem
            have hij_eq : (⟨i₀, hi₀_lt⟩ : Fin M.length) = ⟨j, hj_lt⟩ := by
              apply hUniqIdx x ⟨i₀, hi₀_lt⟩ ⟨j, hj_lt⟩
              · simpa [hi₀_eq] using hx
              · simpa [hj_eq] using hq_or
            have hij_val : i₀ = j := congrArg Fin.val hij_eq
            subst hij_val
            rw [← hj_eq, hi₀_eq]
      have h_part1_p : khPartner M p.1 = p.2 := by
        unfold khPartner
        rw [h_find_eq p.1 (Or.inl rfl)]
        simp
      have h_part2_p : khPartner M p.2 = p.1 := by
        unfold khPartner
        rw [h_find_eq p.2 (Or.inr rfl)]
        have hbeq_f : Nat.beq p.1 p.2 = false := by
          cases h : Nat.beq p.1 p.2
          · rfl
          · exfalso; have := Nat.eq_of_beq_eq_true h; omega
        simp [hbeq_f]
      exact ⟨hp1_B, hp2_B, hlt, hcol_ne, h_part1_p, h_part2_p⟩
    have hPtProps : ∀ x ∈ B, khPartner M x ∈ B ∧ khPartner M x ≠ x ∧
        khPartner M (khPartner M x) = x ∧
        col (khPartner M x) = !col x ∧
        ∃! i : Fin M.length, (M[i.val]'i.isLt).1 = x ∨ (M[i.val]'i.isLt).2 = x := by
      intro x hxB
      have hxFlat : x ∈ flatM := hPerm.symm.subset hxB
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hxFlat
      have hk2 : k / 2 < M.length := by omega
      let i₀ : Fin M.length := ⟨k / 2, hk2⟩
      have hi₀_or : (M[i₀.val]'i₀.isLt).1 = x ∨ (M[i₀.val]'i₀.isLt).2 = x := by
        have hget := hFlatGet k hk_lt hk2
        rw [hk_eq] at hget
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte] at hget
          exact Or.inl hget.symm
        · simp only [hmod, ↓reduceIte] at hget
          exact Or.inr hget.symm
      have hexUniq : ∃! i : Fin M.length, (M[i.val]'i.isLt).1 = x ∨ (M[i.val]'i.isLt).2 = x :=
        ⟨i₀, hi₀_or, fun j hj => hUniqIdx x j i₀ hj hi₀_or⟩
      let p := M[i₀.val]'i₀.isLt
      have hp_mem : p ∈ M := List.getElem_mem i₀.isLt
      obtain ⟨hp1B, hp2B, hlt, hcol_ne, hpart1, hpart2⟩ := hPairProps p hp_mem
      change p.1 = x ∨ p.2 = x at hi₀_or
      rcases hi₀_or with hx1 | hx2
      · rw [← hx1]
        have hcol_flip : col p.2 = !col p.1 := by
          cases h1 : col p.1 <;> cases h2 : col p.2
          · exact absurd (h1.trans h2.symm) hcol_ne
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hcol_ne
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hpart1]; exact hp2B
        · rw [hpart1]; omega
        · rw [hpart1, hpart2]
        · rw [hpart1]; exact hcol_flip
        · rw [hx1]; exact hexUniq
      · rw [← hx2]
        have hcol_flip : col p.1 = !col p.2 := by
          cases h1 : col p.1 <;> cases h2 : col p.2
          · exact absurd (h1.trans h2.symm) hcol_ne
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hcol_ne
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hpart2]; exact hp1B
        · rw [hpart2]; omega
        · rw [hpart2, hpart1]
        · rw [hpart2]; exact hcol_flip
        · rw [hx2]; exact hexUniq
    have hInvAll : ∀ u : ℕ, khPartner M (khPartner M u) = u := by
      intro u
      by_cases huB : u ∈ B
      · exact (hPtProps u huB).2.2.1
      · have hnone : M.find? (fun q => Nat.beq q.1 u || Nat.beq q.2 u) = none := by
          rw [List.find?_eq_none]
          intro q hq
          obtain ⟨hq1B, hq2B, _⟩ := hPairProps q hq
          intro htrue
          rw [Bool.or_eq_true] at htrue
          rcases htrue with h1 | h2
          · exact huB (Nat.eq_of_beq_eq_true h1 ▸ hq1B)
          · exact huB (Nat.eq_of_beq_eq_true h2 ▸ hq2B)
        have hpu : khPartner M u = u := by
          unfold khPartner
          rw [hnone]
        rw [hpu, hpu]
    exact ⟨hNodupM, hMLenHalf, hBLen2M, hPairProps, hPtProps, hInvAll⟩

  have h_part3 :
      ∀ (B : List ℕ) (col : ℕ → Bool) (M0 M1 : KhMatching),
        List.Pairwise (· < ·) B →
        sortNatList (M0.flatMap (fun p => [p.1, p.2])) = B →
        sortNatList (M1.flatMap (fun p => [p.1, p.2])) = B →
        (∀ u : ℕ, khPartner M0 (khPartner M0 u) = u) →
        (∀ u : ℕ, khPartner M1 (khPartner M1 u) = u) →
        (∀ x ∈ B, khPartner M0 x ∈ B ∧ khPartner M0 x ≠ x ∧ col (khPartner M0 x) = !col x) →
        (∀ x ∈ B, khPartner M1 x ∈ B ∧ khPartner M1 x ≠ x ∧ col (khPartner M1 x) = !col x) →
        let cycs := khCyclesOfMatchings M0 M1
        cycs = khCyclesOfMatchings M1 M0 ∧
        cycs.length ≤ B.length / 2 ∧
        (M0 = M1 → cycs.length = B.length / 2) ∧
        (∀ i < cycs.length,
          cycs.getD i [] ≠ [] ∧
          List.Pairwise (· < ·) (cycs.getD i []) ∧
          (∀ x ∈ cycs.getD i [], x ∈ B ∧
            khPartner M0 x ∈ cycs.getD i [] ∧ khPartner M1 x ∈ cycs.getD i [])) ∧
        (∀ x ∈ B,
          khCycleIdxOfPt cycs x < cycs.length ∧
          x ∈ cycs.getD (khCycleIdxOfPt cycs x) [] ∧
          (∀ i < cycs.length, x ∈ cycs.getD i [] ↔ i = khCycleIdxOfPt cycs x)) ∧
        (∀ x ∈ B, ∀ y ∈ B,
          (khCycleIdxOfPt cycs x = khCycleIdxOfPt cycs y ↔
            Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y)) := by
    classical
    have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
    have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
      intro a b
      rw [Bool.eq_false_iff, Ne, h_ble_t]
      omega
    have h_natMem : ∀ (x : ℕ) (ys : List ℕ), khNatMem x ys = true ↔ x ∈ ys := by
      intro x ys
      induction ys with
      | nil => simp [khNatMem]
      | cons y ys ih =>
          unfold khNatMem
          cases hxy : Nat.beq x y
          · have hne : x ≠ y := by
              intro h; subst h; simp at hxy
            simp [hne, ih]
          · have heq : x = y := Nat.eq_of_beq_eq_true hxy
            subst heq
            simp
    have h_natMem_f : ∀ (x : ℕ) (ys : List ℕ), khNatMem x ys = false ↔ x ∉ ys := by
      intro x ys
      rw [Bool.eq_false_iff, Ne, h_natMem]
    have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys ih =>
          unfold insertSortedNat
          cases Nat.ble x y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (ih.cons y).trans (List.Perm.swap x y ys)
          · simp only [↓reduceIte]
            exact List.Perm.refl _
    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x xs ih =>
          unfold sortNatList
          exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)
    have h_ins_sorted : ∀ (x : ℕ) (ys : List ℕ),
        List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
      intro x ys hpw
      induction ys with
      | nil => simp [insertSortedNat]
      | cons y ys ih =>
          rw [List.pairwise_cons] at hpw
          unfold insertSortedNat
          cases hxy : Nat.ble x y
          · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
            refine ⟨fun z hz => ?_, ih hpw.2⟩
            have hz' := (h_ins_perm x ys).subset hz
            rcases List.mem_cons.mp hz' with hzx | hzy
            · have := (h_ble_f x y).mp hxy; omega
            · exact hpw.1 z hzy
          · simp only [↓reduceIte]
            rw [List.pairwise_cons]
            have hle : x ≤ y := (h_ble_t x y).mp hxy
            refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
            rcases List.mem_cons.mp hz with rfl | hzy
            · exact hle
            · exact le_trans hle (hpw.1 z hzy)
    have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
      intro xs
      induction xs with
      | nil => simp [sortNatList]
      | cons x xs ih => exact h_ins_sorted x (sortNatList xs) ih
    have h_sort_nodup_lt : ∀ xs : List ℕ, xs.Nodup → List.Pairwise (· < ·) (sortNatList xs) := by
      intro xs hnd
      have hnd_s : (sortNatList xs).Nodup := (h_sort_perm xs).nodup_iff.mpr hnd
      have hle_s : List.Pairwise (· ≤ ·) (sortNatList xs) := h_sort_sorted xs
      rw [List.pairwise_iff_getElem] at hle_s ⊢
      rw [List.Nodup, List.pairwise_iff_getElem] at hnd_s
      intro i j hi hj hij
      have h1 := hle_s i j hi hj hij
      have h2 := hnd_s i j hi hj hij
      omega
    have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
        List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
        (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ _ _ hmem
          cases l₂ with
          | nil => rfl
          | cons b bs => cases (hmem b).mpr List.mem_cons_self
      | cons a as ih =>
          intro l₂ hpw1 hpw2 hmem
          cases l₂ with
          | nil => cases (hmem a).mp List.mem_cons_self
          | cons b bs =>
              rw [List.pairwise_cons] at hpw1 hpw2
              have hab : a = b := by
                have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
                have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
                rcases List.mem_cons.mp ha with rfl | habs
                · rfl
                · rcases List.mem_cons.mp hb with rfl | hbas
                  · rfl
                  · have h1 := hpw2.1 a habs
                    have h2 := hpw1.1 b hbas
                    omega
              subst hab
              congr 1
              apply ih bs hpw1.2 hpw2.2
              intro x
              constructor
              · intro hx
                have hxa : a < x := hpw1.1 x hx
                rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
                · omega
                · exact hxbs
              · intro hx
                have hxa : a < x := hpw2.1 x hx
                rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
                · omega
                · exact hxas
    intro B col M0 M1 hPwB hSort0 hSort1 hInv0 hInv1 hB0 hB1
    have hNodupB : B.Nodup := hPwB.imp (fun h => Nat.ne_of_lt h)
    have h_single_cycle : ∀ (Ma Mb : KhMatching),
        (∀ u : ℕ, khPartner Ma (khPartner Ma u) = u) →
        (∀ u : ℕ, khPartner Mb (khPartner Mb u) = u) →
        (∀ x ∈ B, khPartner Ma x ∈ B ∧ khPartner Ma x ≠ x ∧ col (khPartner Ma x) = !col x) →
        (∀ x ∈ B, khPartner Mb x ∈ B ∧ khPartner Mb x ≠ x ∧ col (khPartner Mb x) = !col x) →
        ∀ p ∈ B,
          let c := sortNatList (khTraceCycleAux Ma Mb (B.length + 1) p [])
          c.Nodup ∧
          2 ≤ c.length ∧
          (Ma = Mb → c.length = 2) ∧
          List.Pairwise (· < ·) c ∧
          (∀ x ∈ c, x ∈ B ∧ khPartner Ma x ∈ c ∧ khPartner Mb x ∈ c) ∧
          (∀ z : ℕ, z ∈ c ↔ Relation.EqvGen (fun u v => khPartner Ma u = v ∨ khPartner Mb u = v) p z) := by
      intro Ma Mb hInva hInvb hBa hBb p hpB
      let μa := khPartner Ma
      let μb := khPartner Mb
      let σ : ℕ → ℕ := fun u => μb (μa u)
      have hσ_inj : Function.Injective σ := by
        intro u v huv
        have h1 : μa (μb (σ u)) = μa (μb (σ v)) := congrArg (fun w => μa (μb w)) huv
        dsimp [σ, μa, μb] at h1
        rw [hInvb, hInva, hInvb, hInva] at h1
        exact h1
      let xSeq : ℕ → ℕ := fun t => (σ^[t]) p
      let ySeq : ℕ → ℕ := fun t => μa (xSeq t)
      let accSeq : ℕ → List ℕ := fun t => Nat.rec [] (fun s acc => xSeq s :: ySeq s :: acc) t
      have hacc_zero : accSeq 0 = [] := rfl
      have hacc_succ : ∀ t : ℕ, accSeq (t + 1) = xSeq t :: ySeq t :: accSeq t := fun _ => rfl
      have hx_step : ∀ t : ℕ, xSeq (t + 1) = σ (xSeq t) := fun t =>
        Function.iterate_succ_apply' σ t p
      have hx_in : ∀ t : ℕ, xSeq t ∈ B ∧ col (xSeq t) = col p := by
        intro t
        induction t with
        | zero => exact ⟨hpB, rfl⟩
        | succ t ih =>
            rw [hx_step t]
            obtain ⟨hxt_B, hxt_col⟩ := ih
            obtain ⟨hya_B, _, hya_col⟩ := hBa (xSeq t) hxt_B
            obtain ⟨hxb_B, _, hxb_col⟩ := hBb (μa (xSeq t)) hya_B
            refine ⟨hxb_B, ?_⟩
            dsimp [σ, μa, μb]
            rw [hxb_col, hya_col, hxt_col, Bool.not_not]
      have hy_in : ∀ t : ℕ, ySeq t ∈ B ∧ col (ySeq t) = !col p := by
        intro t
        obtain ⟨hxt_B, hxt_col⟩ := hx_in t
        obtain ⟨hya_B, _, hya_col⟩ := hBa (xSeq t) hxt_B
        exact ⟨hya_B, by dsimp [ySeq, μa]; rw [hya_col, hxt_col]⟩
      have hxy_ne : ∀ t s : ℕ, xSeq t ≠ ySeq s := by
        intro t s heq
        have h1 := (hx_in t).2
        have h2 := (hy_in s).2
        rw [heq] at h1
        rw [h1] at h2
        cases col p <;> simp at h2
      have hacc_mem : ∀ (t : ℕ) (z : ℕ),
          z ∈ accSeq t ↔ ∃ s < t, z = xSeq s ∨ z = ySeq s := by
        intro t
        induction t with
        | zero => intro z; simp [hacc_zero]
        | succ t ih =>
            intro z
            simp only [hacc_succ, List.mem_cons, ih]
            constructor
            · rintro (rfl | rfl | ⟨s, hst, hs_or⟩)
              · exact ⟨t, Nat.lt_succ_self t, Or.inl rfl⟩
              · exact ⟨t, Nat.lt_succ_self t, Or.inr rfl⟩
              · exact ⟨s, Nat.lt_succ_of_lt hst, hs_or⟩
            · rintro ⟨s, hst1, hs_or⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hst1 with hlt | rfl
              · exact Or.inr (Or.inr ⟨s, hlt, hs_or⟩)
              · rcases hs_or with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
      have hacc_len : ∀ t : ℕ, (accSeq t).length = 2 * t := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
            simp only [hacc_succ, List.length_cons, ih]
            omega
      have hex_per_le : ∃ k : ℕ, 0 < k ∧ k ≤ B.length ∧ xSeq k = p := by
        let f : Fin (B.length + 1) → B.toFinset :=
          fun i => ⟨xSeq i.val, List.mem_toFinset.mpr (hx_in i.val).1⟩
        have hcard_lt : Fintype.card B.toFinset < Fintype.card (Fin (B.length + 1)) := by
          rw [Fintype.card_coe, List.toFinset_card_of_nodup hNodupB, Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
        have hxij : xSeq i.val = xSeq j.val := congrArg Subtype.val hfij
        have hij_val_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hij_val_ne with hlt | hgt
        · refine ⟨j.val - i.val, by omega, by have := j.isLt; omega, ?_⟩
          have h_add : i.val + (j.val - i.val) = j.val := by omega
          have h_it : (σ^[i.val]) (xSeq (j.val - i.val)) = (σ^[i.val]) p := by
            dsimp [xSeq]
            rw [← Function.iterate_add_apply, h_add]
            exact hxij.symm
          exact Function.Injective.iterate hσ_inj i.val h_it
        · refine ⟨i.val - j.val, by omega, by have := i.isLt; omega, ?_⟩
          have h_add : j.val + (i.val - j.val) = i.val := by omega
          have h_it : (σ^[j.val]) (xSeq (i.val - j.val)) = (σ^[j.val]) p := by
            dsimp [xSeq]
            rw [← Function.iterate_add_apply, h_add]
            exact hxij
          exact Function.Injective.iterate hσ_inj j.val h_it
      have hex_per : ∃ k : ℕ, 0 < k ∧ xSeq k = p := by
        obtain ⟨k, hk_pos, _, hk_eq⟩ := hex_per_le
        exact ⟨k, hk_pos, hk_eq⟩
      let L := Nat.find hex_per
      have hL_spec : 0 < L ∧ xSeq L = p := Nat.find_spec hex_per
      have hL_pos : 0 < L := hL_spec.1
      have hL_eq : xSeq L = p := hL_spec.2
      have hL_le : L ≤ B.length := by
        obtain ⟨k, hk_pos, hk_le, hk_eq⟩ := hex_per_le
        exact le_trans (Nat.find_min' hex_per ⟨hk_pos, hk_eq⟩) hk_le
      have hx_inj_lt : ∀ {s t : ℕ}, s < t → t < L → xSeq s ≠ xSeq t := by
        intro s t hst htL heq
        have h_add : s + (t - s) = t := by omega
        have h_it : (σ^[s]) (xSeq (t - s)) = (σ^[s]) p := by
          dsimp [xSeq]
          rw [← Function.iterate_add_apply, h_add]
          exact heq.symm
        have h_diff : xSeq (t - s) = p := Function.Injective.iterate hσ_inj s h_it
        exact Nat.find_min hex_per (by omega : t - s < L) ⟨by omega, h_diff⟩
      have h_trace_eval : ∀ (d : ℕ), d ≤ L → ∀ (fuel : ℕ), d + 1 ≤ fuel →
          khTraceCycleAux Ma Mb fuel (xSeq (L - d)) (accSeq (L - d)) = accSeq L := by
        intro d
        induction d with
        | zero =>
            intro _ fuel hfuel
            cases fuel with
            | zero => omega
            | succ f =>
                simp only [Nat.sub_zero, khTraceCycleAux]
                have hmemL : khNatMem (xSeq L) (accSeq L) = true := by
                  rw [h_natMem, hL_eq, hacc_mem]
                  exact ⟨0, hL_pos, Or.inl rfl⟩
                rw [hmemL]
                rfl
        | succ d ih =>
            intro hd1 fuel hfuel
            cases fuel with
            | zero => omega
            | succ f =>
                let t := L - (d + 1)
                have ht_lt : t < L := by omega
                have ht1_eq : t + 1 = L - d := by omega
                have hnmem : khNatMem (xSeq t) (accSeq t) = false := by
                  rw [h_natMem_f, hacc_mem]
                  rintro ⟨s, hst, h_eq | h_eq⟩
                  · exact hx_inj_lt hst ht_lt h_eq.symm
                  · exact hxy_ne t s h_eq
                change khTraceCycleAux Ma Mb (f + 1) (xSeq t) (accSeq t) = accSeq L
                simp only [khTraceCycleAux, hnmem, Bool.false_eq_true, ↓reduceIte]
                have h_nxt : khPartner Mb (khPartner Ma (xSeq t)) = xSeq (L - d) := by
                  rw [← ht1_eq, hx_step t]
                have h_acc' : xSeq t :: khPartner Ma (xSeq t) :: accSeq t = accSeq (L - d) := by
                  rw [← ht1_eq]
                rw [h_nxt, h_acc']
                exact ih (by omega) f (by omega)
      have h_raw_eq : khTraceCycleAux Ma Mb (B.length + 1) p [] = accSeq L := by
        have h0 := h_trace_eval L (le_refl L) (B.length + 1) (by omega)
        simpa [Nat.sub_self, xSeq, hacc_zero] using h0
      have h_acc_nodup : ∀ t : ℕ, t ≤ L → (accSeq t).Nodup := by
        intro t
        induction t with
        | zero => intro _; rw [hacc_zero]; exact List.nodup_nil
        | succ t ih =>
            intro ht1
            have htL : t < L := ht1
            simp only [hacc_succ, List.nodup_cons, List.mem_cons]
            refine ⟨?_, ?_, ih (by omega)⟩
            · rintro (hxy | hmem)
              · exact hxy_ne t t hxy
              · rw [hacc_mem] at hmem
                rcases hmem with ⟨s, hst, hxs | hys⟩
                · exact hx_inj_lt hst htL hxs.symm
                · exact hxy_ne t s hys
            · intro hmem
              rw [hacc_mem] at hmem
              rcases hmem with ⟨s, hst, hxs | hys⟩
              · exact hxy_ne s t hxs.symm
              · have hx_eq : xSeq t = xSeq s := by
                  have hμ := congrArg μa hys
                  dsimp [ySeq, μa] at hμ
                  rw [hInva, hInva] at hμ
                  exact hμ
                exact hx_inj_lt hst htL hx_eq.symm
      let c := sortNatList (khTraceCycleAux Ma Mb (B.length + 1) p [])
      have hc_eq : c = sortNatList (accSeq L) := by
        dsimp [c]
        rw [h_raw_eq]
      have hc_perm : c.Perm (accSeq L) := by
        rw [hc_eq]
        exact h_sort_perm (accSeq L)
      have hc_pw : List.Pairwise (· < ·) c := by
        rw [hc_eq]
        exact h_sort_nodup_lt (accSeq L) (h_acc_nodup L (le_refl L))
      have hc_nd : c.Nodup := hc_pw.imp (fun h => Nat.ne_of_lt h)
      have hc_len : c.length = 2 * L := by
        rw [hc_perm.length_eq, hacc_len L]
      have hc_ge2 : 2 ≤ c.length := by omega
      have hc_eq2 : Ma = Mb → c.length = 2 := by
        intro hMaMb
        have hx1 : xSeq 1 = p := by
          dsimp [xSeq, σ, μa, μb]
          rw [← hMaMb, hInva]
        have hL1 : L ≤ 1 := @Nat.find_min' _ _ hex_per 1 ⟨by omega, hx1⟩
        omega
      have hc_closed : ∀ x ∈ c, x ∈ B ∧ μa x ∈ c ∧ μb x ∈ c := by
        intro x hxc
        have hx_acc : x ∈ accSeq L := hc_perm.subset hxc
        rw [hacc_mem] at hx_acc
        rcases hx_acc with ⟨s, hsL, rfl | rfl⟩
        · refine ⟨(hx_in s).1, ?_, ?_⟩
          · exact hc_perm.symm.subset ((hacc_mem L (ySeq s)).mpr ⟨s, hsL, Or.inr rfl⟩)
          · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
            · have hx0 : xSeq 0 = μb (ySeq (L - 1)) := by
                have hL_pred : (L - 1) + 1 = L := Nat.sub_add_cancel hL_pos
                have hstep := hx_step (L - 1)
                rw [hL_pred, hL_eq] at hstep
                exact hstep
              have hμbx : μb (xSeq 0) = ySeq (L - 1) := by
                rw [hx0]; dsimp [μb]; rw [hInvb]
              rw [hμbx]
              exact hc_perm.symm.subset ((hacc_mem L _).mpr ⟨L - 1, by omega, Or.inr rfl⟩)
            · have hxs : xSeq s = μb (ySeq (s - 1)) := by
                have hs_pred : (s - 1) + 1 = s := Nat.sub_add_cancel hs_pos
                have hstep := hx_step (s - 1)
                rw [hs_pred] at hstep
                exact hstep
              have hμbx : μb (xSeq s) = ySeq (s - 1) := by
                rw [hxs]; dsimp [μb]; rw [hInvb]
              rw [hμbx]
              exact hc_perm.symm.subset ((hacc_mem L _).mpr ⟨s - 1, by omega, Or.inr rfl⟩)
        · refine ⟨(hy_in s).1, ?_, ?_⟩
          · have hμay : μa (ySeq s) = xSeq s := by
              dsimp [ySeq, μa]; rw [hInva]
            rw [hμay]
            exact hc_perm.symm.subset ((hacc_mem L _).mpr ⟨s, hsL, Or.inl rfl⟩)
          · have hμby : μb (ySeq s) = xSeq (s + 1) := (hx_step s).symm
            rw [hμby]
            by_cases hs1 : s + 1 < L
            · exact hc_perm.symm.subset ((hacc_mem L _).mpr ⟨s + 1, hs1, Or.inl rfl⟩)
            · have hs1_eq : s + 1 = L := by omega
              rw [hs1_eq, hL_eq]
              exact hc_perm.symm.subset ((hacc_mem L _).mpr ⟨0, hL_pos, Or.inl rfl⟩)
      let Rel : ℕ → ℕ → Prop := fun u v => μa u = v ∨ μb u = v
      have h_eqv_x : ∀ s : ℕ, Relation.EqvGen Rel p (xSeq s) := by
        intro s
        induction s with
        | zero => exact Relation.EqvGen.refl p
        | succ s ih =>
            rw [hx_step s]
            exact Relation.EqvGen.trans _ _ _ ih
              (Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.rel _ _ (Or.inl rfl))
                (Relation.EqvGen.rel _ _ (Or.inr rfl)))
      have hp_in_c : p ∈ c :=
        hc_perm.symm.subset ((hacc_mem L p).mpr ⟨0, hL_pos, Or.inl rfl⟩)
      have hc_eqv : ∀ z : ℕ, z ∈ c ↔ Relation.EqvGen Rel p z := by
        intro z
        constructor
        · intro hzc
          have hz_acc : z ∈ accSeq L := hc_perm.subset hzc
          rw [hacc_mem] at hz_acc
          rcases hz_acc with ⟨s, _, rfl | rfl⟩
          · exact h_eqv_x s
          · exact Relation.EqvGen.trans _ _ _ (h_eqv_x s) (Relation.EqvGen.rel _ _ (Or.inl rfl))
        · intro hgen
          have h_pres : ∀ {u v : ℕ}, Relation.EqvGen Rel u v → (u ∈ c ↔ v ∈ c) := by
            intro u v huv
            induction huv with
            | rel a b hab =>
                rcases hab with ha | hb
                · rw [← ha]
                  exact ⟨fun hac => (hc_closed a hac).2.1,
                         fun hμac => by have h := (hc_closed (μa a) hμac).2.1; dsimp [μa] at h ⊢; rwa [hInva] at h⟩
                · rw [← hb]
                  exact ⟨fun hac => (hc_closed a hac).2.2,
                         fun hμbc => by have h := (hc_closed (μb a) hμbc).2.2; dsimp [μb] at h ⊢; rwa [hInvb] at h⟩
            | refl a => exact Iff.rfl
            | symm a b _ ih => exact ih.symm
            | trans a w b _ _ ih1 ih2 => exact ih1.trans ih2
          exact (h_pres hgen).mp hp_in_c
      exact ⟨hc_nd, hc_ge2, hc_eq2, hc_pw, hc_closed, hc_eqv⟩
    let cyc01 : ℕ → List ℕ := fun p => sortNatList (khTraceCycleAux M0 M1 (B.length + 1) p [])
    let cyc10 : ℕ → List ℕ := fun p => sortNatList (khTraceCycleAux M1 M0 (B.length + 1) p [])
    have h01 := h_single_cycle M0 M1 hInv0 hInv1 hB0 hB1
    have h10 := h_single_cycle M1 M0 hInv1 hInv0 hB1 hB0
    let Eqv01 : ℕ → ℕ → Prop :=
      Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v)
    have h_eqv_imp : ∀ {R₁ R₂ : ℕ → ℕ → Prop},
        (∀ u v : ℕ, R₁ u v → R₂ u v) →
        ∀ a b : ℕ, Relation.EqvGen R₁ a b → Relation.EqvGen R₂ a b := by
      intro R₁ R₂ himp a b hg
      induction hg with
      | rel u v huv => exact Relation.EqvGen.rel u v (himp u v huv)
      | refl u => exact Relation.EqvGen.refl u
      | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans u w v _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have h_cyc_symm_pt : ∀ p ∈ B, cyc01 p = cyc10 p := by
      intro p hpB
      apply h_strict_eq _ _ (h01 p hpB).2.2.2.1 (h10 p hpB).2.2.2.1
      intro z
      rw [(h01 p hpB).2.2.2.2.2 z, (h10 p hpB).2.2.2.2.2 z]
      exact ⟨h_eqv_imp (fun _ _ h => h.symm) p z, h_eqv_imp (fun _ _ h => h.symm) p z⟩
    let step01 : List ℕ × List (List ℕ) → ℕ → List ℕ × List (List ℕ) :=
      fun (vis, acc) p =>
        if khNatMem p vis then (vis, acc)
        else (vis ++ cyc01 p, acc ++ [cyc01 p])
    let step10 : List ℕ × List (List ℕ) → ℕ → List ℕ × List (List ℕ) :=
      fun (vis, acc) p =>
        if khNatMem p vis then (vis, acc)
        else (vis ++ cyc10 p, acc ++ [cyc10 p])
    have h_cycs01_eq : khCyclesOfMatchings M0 M1 = (B.foldl step01 ([], [])).2 := by
      unfold khCyclesOfMatchings
      simp only [hSort0]
      rfl
    have h_cycs10_eq : khCyclesOfMatchings M1 M0 = (B.foldl step10 ([], [])).2 := by
      unfold khCyclesOfMatchings
      simp only [hSort1]
      rfl
    have h_fold_eq : ∀ (xs : List ℕ), (∀ p ∈ xs, p ∈ B) →
        xs.foldl step01 ([], []) = xs.foldl step10 ([], []) := by
      intro xs
      induction xs using List.reverseRecOn with
      | nil => intro _; rfl
      | append_singleton xs p ih =>
          intro hmem
          have hxs : ∀ q ∈ xs, q ∈ B := fun q hq => hmem q (List.mem_append_left [p] hq)
          have hpB : p ∈ B := hmem p (List.mem_append_right xs List.mem_cons_self)
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
              List.foldl_nil, List.foldl_nil, ih hxs]
          rcases xs.foldl step10 ([], []) with ⟨vis, acc⟩
          dsimp [step01, step10]
          rw [h_cyc_symm_pt p hpB]
    have h_symm : khCyclesOfMatchings M0 M1 = khCyclesOfMatchings M1 M0 := by
      rw [h_cycs01_eq, h_cycs10_eq, h_fold_eq B (fun p hp => hp)]
    have h_fold_inv : ∀ (xs : List ℕ), (∀ p ∈ xs, p ∈ B) →
        let st := xs.foldl step01 ([], [])
        let vis := st.1
        let cycs := st.2
        vis.Nodup ∧
        (∀ z : ℕ, z ∈ vis ↔ ∃ i < cycs.length, z ∈ cycs.getD i []) ∧
        (∀ i < cycs.length, ∃ p ∈ B, cycs.getD i [] = cyc01 p) ∧
        (∀ i < cycs.length, ∀ j < cycs.length, ∀ x : ℕ,
          x ∈ cycs.getD i [] → x ∈ cycs.getD j [] → i = j) ∧
        (∀ q ∈ xs, q ∈ vis) ∧
        2 * cycs.length ≤ vis.length ∧
        (M0 = M1 → vis.length = 2 * cycs.length) := by
      intro xs
      induction xs using List.reverseRecOn with
      | nil =>
          intro _
          refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_, by simp, fun _ => rfl⟩
          · intro z; simp
          · intro i hi; simp at hi
          · intro i hi; simp at hi
          · intro q hq; cases hq
      | append_singleton xs p ih =>
          intro hmem
          have hxs : ∀ q ∈ xs, q ∈ B := fun q hq => hmem q (List.mem_append_left [p] hq)
          have hpB : p ∈ B := hmem p (List.mem_append_right xs List.mem_cons_self)
          obtain ⟨hvis_nd, hvis_iff, hcycs_rep, hcycs_disj, hxs_vis, hlen_le, hlen_eq⟩ := ih hxs
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases hst : xs.foldl step01 ([], []) with ⟨vis, cycs⟩
          rw [hst] at hvis_nd hvis_iff hcycs_rep hcycs_disj hxs_vis hlen_le hlen_eq
          dsimp only at hvis_nd hvis_iff hcycs_rep hcycs_disj hxs_vis hlen_le hlen_eq ⊢
          dsimp only [step01]
          cases hpmem : khNatMem p vis
          · have hp_nvis : p ∉ vis := (h_natMem_f p vis).mp hpmem
            simp only [Bool.false_eq_true, ↓reduceIte]
            let c := cyc01 p
            obtain ⟨hc_nd, hc_ge2, hc_eq2, _, _, hc_eqv⟩ := h01 p hpB
            change 2 ≤ c.length at hc_ge2
            change M0 = M1 → c.length = 2 at hc_eq2
            have hp_in_c : p ∈ c := (hc_eqv p).mpr (Relation.EqvGen.refl p)
            have h_disj_vc : ∀ z : ℕ, z ∈ vis → z ∈ c → False := by
              intro z hzv hzc
              obtain ⟨i, hi_lt, hzi⟩ := (hvis_iff z).mp hzv
              obtain ⟨pi, hpiB, hcyci_eq⟩ := hcycs_rep i hi_lt
              rw [hcyci_eq] at hzi
              have heqv_pi_z : Eqv01 pi z := ((h01 pi hpiB).2.2.2.2.2 z).mp hzi
              have heqv_p_z : Eqv01 p z := (hc_eqv z).mp hzc
              have heqv_pi_p : Eqv01 pi p :=
                Relation.EqvGen.trans _ _ _ heqv_pi_z (Relation.EqvGen.symm _ _ heqv_p_z)
              have hp_in_ci : p ∈ cycs.getD i [] := by
                rw [hcyci_eq]
                exact ((h01 pi hpiB).2.2.2.2.2 p).mpr heqv_pi_p
              exact hp_nvis ((hvis_iff p).mpr ⟨i, hi_lt, hp_in_ci⟩)
            have h_getD_lt : ∀ i < cycs.length, (cycs ++ [c]).getD i [] = cycs.getD i [] := by
              intro i hi
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hi]
            have h_getD_eq : (cycs ++ [c]).getD cycs.length [] = c := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
              rfl
            have h_len_app : (cycs ++ [c]).length = cycs.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact List.nodup_append.mpr ⟨hvis_nd, hc_nd, fun a hav b hbc hab =>
                h_disj_vc a hav (hab ▸ hbc)⟩
            · intro z
              rw [List.mem_append, hvis_iff, h_len_app]
              constructor
              · rintro (⟨i, hi, hzi⟩ | hzc)
                · exact ⟨i, Nat.lt_succ_of_lt hi, by rwa [h_getD_lt i hi]⟩
                · exact ⟨cycs.length, Nat.lt_succ_self _, by rwa [h_getD_eq]⟩
              · rintro ⟨i, hi1, hzi⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hi | rfl
                · rw [h_getD_lt i hi] at hzi
                  exact Or.inl ⟨i, hi, hzi⟩
                · rw [h_getD_eq] at hzi
                  exact Or.inr hzi
            · intro i hi1
              rw [h_len_app] at hi1
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hi | rfl
              · rw [h_getD_lt i hi]
                exact hcycs_rep i hi
              · rw [h_getD_eq]
                exact ⟨p, hpB, rfl⟩
            · intro i hi1 j hj1 x hxi hxj
              rw [h_len_app] at hi1 hj1
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hi | rfl <;>
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj | rfl
              · rw [h_getD_lt i hi] at hxi
                rw [h_getD_lt j hj] at hxj
                exact hcycs_disj i hi j hj x hxi hxj
              · rw [h_getD_lt i hi] at hxi
                rw [h_getD_eq] at hxj
                exact absurd hxj (h_disj_vc x ((hvis_iff x).mpr ⟨i, hi, hxi⟩))
              · rw [h_getD_eq] at hxi
                rw [h_getD_lt j hj] at hxj
                exact absurd hxi (h_disj_vc x ((hvis_iff x).mpr ⟨j, hj, hxj⟩))
              · rfl
            · intro q hq
              rw [List.mem_append] at hq ⊢
              rcases hq with hq_xs | hq_p
              · exact Or.inl (hxs_vis q hq_xs)
              · simp only [List.mem_singleton] at hq_p
                subst hq_p
                exact Or.inr hp_in_c
            · simp only [List.length_append, List.length_singleton]
              change 2 * (cycs.length + 1) ≤ vis.length + c.length
              omega
            · intro hM01
              have hc2 := hc_eq2 hM01
              have hv2 := hlen_eq hM01
              simp only [List.length_append, List.length_singleton]
              change vis.length + c.length = 2 * (cycs.length + 1)
              omega
          · have hp_vis : p ∈ vis := (h_natMem p vis).mp hpmem
            simp only [↓reduceIte]
            refine ⟨hvis_nd, hvis_iff, hcycs_rep, hcycs_disj, ?_, hlen_le, hlen_eq⟩
            intro q hq
            rcases List.mem_append.mp hq with hq_xs | hq_p
            · exact hxs_vis q hq_xs
            · simp only [List.mem_singleton] at hq_p
              subst hq_p
              exact hp_vis
    obtain ⟨hvis_nd, hvis_iff, hcycs_rep, hcycs_disj, hB_sub_vis, hlen_le, hlen_eq⟩ :=
      h_fold_inv B (fun p hp => hp)
    let vis := (B.foldl step01 ([], [])).1
    let cycs := khCyclesOfMatchings M0 M1
    have hcycs_def : (B.foldl step01 ([], [])).2 = cycs := h_cycs01_eq.symm
    rw [hcycs_def] at hvis_iff hcycs_rep hcycs_disj hlen_le hlen_eq
    have hvis_sub_B : ∀ z ∈ vis, z ∈ B := by
      intro z hzv
      obtain ⟨i, hi, hzi⟩ := (hvis_iff z).mp hzv
      obtain ⟨pi, hpiB, hcyci⟩ := hcycs_rep i hi
      rw [hcyci] at hzi
      exact ((h01 pi hpiB).2.2.2.2.1 z hzi).1
    have hvis_perm_B : vis.Perm B :=
      (List.perm_ext_iff_of_nodup hvis_nd hNodupB).mpr
        (fun z => ⟨hvis_sub_B z, hB_sub_vis z⟩)
    have hvis_len : vis.length = B.length := hvis_perm_B.length_eq
    change 2 * cycs.length ≤ vis.length at hlen_le
    change M0 = M1 → vis.length = 2 * cycs.length at hlen_eq
    have hcycs_le : cycs.length ≤ B.length / 2 := by omega
    have hcycs_eq_self : M0 = M1 → cycs.length = B.length / 2 := by
      intro hM01
      have hv := hlen_eq hM01
      omega
    have h_cyc_props : ∀ i < cycs.length,
        cycs.getD i [] ≠ [] ∧
        List.Pairwise (· < ·) (cycs.getD i []) ∧
        (∀ x ∈ cycs.getD i [], x ∈ B ∧
          khPartner M0 x ∈ cycs.getD i [] ∧ khPartner M1 x ∈ cycs.getD i []) := by
      intro i hi
      obtain ⟨pi, hpiB, hcyci⟩ := hcycs_rep i hi
      rw [hcyci]
      obtain ⟨_, hc_ge2, _, hc_pw, hc_closed, _⟩ := h01 pi hpiB
      change 2 ≤ (cyc01 pi).length at hc_ge2
      refine ⟨?_, hc_pw, hc_closed⟩
      intro hemp
      rw [hemp] at hc_ge2
      simp at hc_ge2
    have h_idx_props : ∀ x ∈ B,
        khCycleIdxOfPt cycs x < cycs.length ∧
        x ∈ cycs.getD (khCycleIdxOfPt cycs x) [] ∧
        (∀ i < cycs.length, x ∈ cycs.getD i [] ↔ i = khCycleIdxOfPt cycs x) := by
      intro x hxB
      obtain ⟨i₀, hi₀, hxi₀⟩ := (hvis_iff x).mp (hB_sub_vis x hxB)
      let pred : ℕ → Bool := fun i => khNatMem x (cycs.getD i [])
      have hpred_i₀ : pred i₀ = true := (h_natMem x _).mpr hxi₀
      have hi₀_range : i₀ ∈ List.range cycs.length := List.mem_range.mpr hi₀
      unfold khCycleIdxOfPt
      change ((List.range cycs.length).find? pred).getD 0 < cycs.length ∧
        x ∈ cycs.getD (((List.range cycs.length).find? pred).getD 0) [] ∧
        ∀ i < cycs.length, x ∈ cycs.getD i [] ↔ i = ((List.range cycs.length).find? pred).getD 0
      cases hfind : (List.range cycs.length).find? pred with
      | none =>
          have hfalse := List.find?_eq_none.mp hfind i₀ hi₀_range
          rw [hpred_i₀] at hfalse
          exact absurd rfl hfalse
      | some idx =>
          have hidx_lt : idx < cycs.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hpred_idx : pred idx = true := List.find?_some hfind
          have hidx_mem : x ∈ cycs.getD idx [] := (h_natMem x _).mp hpred_idx
          simp only [Option.getD_some]
          refine ⟨hidx_lt, hidx_mem, ?_⟩
          intro i hi
          exact ⟨fun hxi => hcycs_disj i hi idx hidx_lt x hxi hidx_mem,
                 fun heq => heq ▸ hidx_mem⟩
    have h_idx_eqv : ∀ x ∈ B, ∀ y ∈ B,
        (khCycleIdxOfPt cycs x = khCycleIdxOfPt cycs y ↔ Eqv01 x y) := by
      intro x hxB y hyB
      obtain ⟨hix_lt, hx_in_ix, _⟩ := h_idx_props x hxB
      obtain ⟨hiy_lt, hy_in_iy, hy_uniq⟩ := h_idx_props y hyB
      obtain ⟨px, hpxB, hcycx⟩ := hcycs_rep (khCycleIdxOfPt cycs x) hix_lt
      have heqv_px_x : Eqv01 px x := by
        rw [hcycx] at hx_in_ix
        exact ((h01 px hpxB).2.2.2.2.2 x).mp hx_in_ix
      constructor
      · intro h_eq_idx
        rw [← h_eq_idx, hcycx] at hy_in_iy
        have heqv_px_y : Eqv01 px y := ((h01 px hpxB).2.2.2.2.2 y).mp hy_in_iy
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heqv_px_x) heqv_px_y
      · intro heqv_xy
        have heqv_px_y : Eqv01 px y := Relation.EqvGen.trans _ _ _ heqv_px_x heqv_xy
        have hy_in_ix : y ∈ cycs.getD (khCycleIdxOfPt cycs x) [] := by
          rw [hcycx]
          exact ((h01 px hpxB).2.2.2.2.2 y).mpr heqv_px_y
        exact (hy_uniq (khCycleIdxOfPt cycs x) hix_lt).mp hy_in_ix
    exact ⟨h_symm, hcycs_le, hcycs_eq_self, h_cyc_props, h_idx_props, h_idx_eqv⟩

  refine ⟨h_part1, ?_⟩
  intro B col hBip
  obtain ⟨hPwB, hEvenB, hFilT, hFilF, hMatch⟩ := h_part2 B col hBip
  refine ⟨hPwB, hEvenB, hFilT, hFilF, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨hNd, hLenHalf, hLen2, hPairs, hPts, _⟩ := hMatch M hM
    exact ⟨hNd, hLenHalf, hLen2, hPairs, hPts⟩
  · intro M hM
    obtain ⟨_, _, _, _, hPts, hInv⟩ := hMatch M hM
    have hSortM : sortNatList (M.flatMap (fun p => [p.1, p.2])) = B := hM.2.1
    have hB_M : ∀ x ∈ B, khPartner M x ∈ B ∧ khPartner M x ≠ x ∧ col (khPartner M x) = !col x :=
      fun x hx => ⟨(hPts x hx).1, (hPts x hx).2.1, (hPts x hx).2.2.2.1⟩
    exact (h_part3 B col M M hPwB hSortM hSortM hInv hInv hB_M hB_M).2.2.1 rfl
  · intro M0 M1 hM0 hM1
    obtain ⟨_, _, _, _, hPts0, hInv0⟩ := hMatch M0 hM0
    obtain ⟨_, _, _, _, hPts1, hInv1⟩ := hMatch M1 hM1
    have hB0 : ∀ x ∈ B, khPartner M0 x ∈ B ∧ khPartner M0 x ≠ x ∧ col (khPartner M0 x) = !col x :=
      fun x hx => ⟨(hPts0 x hx).1, (hPts0 x hx).2.1, (hPts0 x hx).2.2.2.1⟩
    have hB1 : ∀ x ∈ B, khPartner M1 x ∈ B ∧ khPartner M1 x ≠ x ∧ col (khPartner M1 x) = !col x :=
      fun x hx => ⟨(hPts1 x hx).1, (hPts1 x hx).2.1, (hPts1 x hx).2.2.2.1⟩
    obtain ⟨h_symm, h_le, _, h_cyc, h_idx, h_eqv⟩ :=
      h_part3 B col M0 M1 hPwB hM0.2.1 hM1.2.1 hInv0 hInv1 hB0 hB1
    exact ⟨h_symm, h_le, h_cyc, h_idx, h_eqv⟩


theorem polar_surface_neck_gluing_and_degree : TrieAndFracSpec → PolarSurfaceSpec :=
by
  intro hTF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_pop_range, _⟩ := hTF

  
  have h_card_equiv : ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : J ≃ I) (P : I → Prop) [DecidablePred P],
      (Finset.univ.filter (fun j : J => P (e j))).card = (Finset.univ.filter P).card := by
    intro I J _ _ _ _ e P _
    apply Finset.card_bij (fun (j : J) _ => e j)
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact e.injective heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      rw [Finset.mem_filter, e.apply_symm_apply]
      exact ⟨Finset.mem_univ _, hi.2⟩

  have hReindex : ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : J ≃ I) (S : PolarSurface I),
      (∀ assign : I → Bool,
        evalPolarSurface (polarReindex e S) (fun j => assign (e j)) = evalPolarSurface S assign) ∧
      (∀ r : Fin S.nComps, polarChiPunc (polarReindex e S) r = polarChiPunc S r) := by
    intro I J _ _ _ _ e S
    refine ⟨?_, ?_⟩
    · intro assign
      unfold evalPolarSurface polarCompWeight polarCompZeros polarReindex
      dsimp only
      refine Finset.prod_congr rfl (fun r _ => ?_)
      have hc := h_card_equiv I J e (fun i : I => S.compOf i = r ∧ assign i ≠ S.pol i)
      rw [hc]
    · intro r
      unfold polarChiPunc polarReindex
      dsimp only
      have hc := h_card_equiv I J e (fun i : I => S.compOf i = r)
      rw [hc]

  
  have hIso : ∀ (I : Type) [Fintype I] [DecidableEq I] (S₁ S₂ : PolarSurface I),
      PolarIso S₁ S₂ → evalPolarSurface S₁ = evalPolarSurface S₂ := by
    intro I _ _ S₁ S₂ ⟨hpol, φ, hcomp, hd, hchi⟩
    funext assign
    have hw : ∀ r : Fin S₁.nComps,
        polarCompWeight S₁ r assign = polarCompWeight S₂ (φ r) assign := by
      intro r
      have hiff_comp : ∀ i : I, S₂.compOf i = φ r ↔ S₁.compOf i = r := by
        intro i
        rw [← hcomp i, φ.injective.eq_iff]
      have hf_comp : Finset.univ.filter (fun i : I => S₂.compOf i = φ r) =
          Finset.univ.filter (fun i : I => S₁.compOf i = r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_comp]
      have hchi_r := hchi r
      unfold polarChiPunc at hchi_r
      rw [hf_comp] at hchi_r
      have hg : S₂.g (φ r) = S₁.g r := by omega
      have hf_z : Finset.univ.filter (fun i : I => S₂.compOf i = φ r ∧ assign i ≠ S₂.pol i) =
          Finset.univ.filter (fun i : I => S₁.compOf i = r ∧ assign i ≠ S₁.pol i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff_comp, hpol]
      have hz : polarCompZeros S₂ (φ r) assign = polarCompZeros S₁ r assign := by
        unfold polarCompZeros
        rw [hf_z]
      unfold polarCompWeight
      rw [hd r, hg, hz]
    unfold evalPolarSurface
    calc
      ∏ r : Fin S₁.nComps, polarCompWeight S₁ r assign
        = ∏ r : Fin S₁.nComps, polarCompWeight S₂ (φ r) assign :=
            Finset.prod_congr rfl (fun r _ => hw r)
      _ = ∏ r' : Fin S₂.nComps, polarCompWeight S₂ r' assign :=
            Equiv.prod_comp φ (fun r' => polarCompWeight S₂ r' assign)

  
  have hUnion : ∀ (I₁ I₂ : Type) [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (S₁ : PolarSurface I₁) (S₂ : PolarSurface I₂),
      (∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool),
        evalPolarSurface (polarDisjointUnion S₁ S₂) (Sum.elim a₁ a₂) =
          evalPolarSurface S₁ a₁ * evalPolarSurface S₂ a₂) ∧
      (∀ r₁ : Fin S₁.nComps,
        polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.castAdd S₂.nComps r₁) = polarChiPunc S₁ r₁) ∧
      (∀ r₂ : Fin S₂.nComps,
        polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.natAdd S₁.nComps r₂) = polarChiPunc S₂ r₂) := by
    intro I₁ I₂ _ _ _ _ S₁ S₂
    let compU : I₁ ⊕ I₂ → Fin (S₁.nComps + S₂.nComps) :=
      Sum.elim (fun i₁ => Fin.castAdd S₂.nComps (S₁.compOf i₁))
               (fun i₂ => Fin.natAdd S₁.nComps (S₂.compOf i₂))
    have h_card_left : ∀ (r₁ : Fin S₁.nComps) (Q : (I₁ ⊕ I₂) → Prop) [DecidablePred Q],
        (Finset.univ.filter (fun x : I₁ ⊕ I₂ => compU x = Fin.castAdd S₂.nComps r₁ ∧ Q x)).card =
        (Finset.univ.filter (fun i₁ : I₁ => S₁.compOf i₁ = r₁ ∧ Q (Sum.inl i₁))).card := by
      intro r₁ Q _
      symm
      apply Finset.card_bij (fun (i₁ : I₁) _ => (Sum.inl i₁ : I₁ ⊕ I₂))
      · intro i₁ hi₁
        rw [Finset.mem_filter] at hi₁ ⊢
        refine ⟨Finset.mem_univ _, ?_, hi₁.2.2⟩
        simp only [compU, Sum.elim_inl]
        rw [hi₁.2.1]
      · intro a₁ _ a₂ _ h
        exact Sum.inl.inj h
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases x with i₁ | i₂
        · refine ⟨i₁, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Fin.castAdd_inj.mp hx.2.1, hx.2.2⟩
        · exfalso
          have hv := congrArg Fin.val hx.2.1
          simp only [compU, Sum.elim_inr, Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
    have h_card_right : ∀ (r₂ : Fin S₂.nComps) (Q : (I₁ ⊕ I₂) → Prop) [DecidablePred Q],
        (Finset.univ.filter (fun x : I₁ ⊕ I₂ => compU x = Fin.natAdd S₁.nComps r₂ ∧ Q x)).card =
        (Finset.univ.filter (fun i₂ : I₂ => S₂.compOf i₂ = r₂ ∧ Q (Sum.inr i₂))).card := by
      intro r₂ Q _
      symm
      apply Finset.card_bij (fun (i₂ : I₂) _ => (Sum.inr i₂ : I₁ ⊕ I₂))
      · intro i₂ hi₂
        rw [Finset.mem_filter] at hi₂ ⊢
        refine ⟨Finset.mem_univ _, ?_, hi₂.2.2⟩
        simp only [compU, Sum.elim_inr]
        rw [hi₂.2.1]
      · intro a₁ _ a₂ _ h
        exact Sum.inr.inj h
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases x with i₁ | i₂
        · exfalso
          have hv := congrArg Fin.val hx.2.1
          simp only [compU, Sum.elim_inl, Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        · refine ⟨i₂, ?_, rfl⟩
          rw [Finset.mem_filter]
          have hr₂_eq : S₂.compOf i₂ = r₂ := by
            ext
            have hv := congrArg Fin.val hx.2.1
            simp only [compU, Sum.elim_inr, Fin.val_natAdd] at hv
            omega
          exact ⟨Finset.mem_univ _, hr₂_eq, hx.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₂
      unfold evalPolarSurface polarCompWeight polarCompZeros polarDisjointUnion
      dsimp only
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl (fun r₁ _ => ?_)
        have hz := h_card_left r₁ (fun x => Sum.elim a₁ a₂ x ≠ Sum.elim S₁.pol S₂.pol x)
        dsimp only [compU] at hz
        simp only [Fin.addCases_left, hz, Sum.elim_inl]
        rfl
      · refine Finset.prod_congr rfl (fun r₂ _ => ?_)
        have hz := h_card_right r₂ (fun x => Sum.elim a₁ a₂ x ≠ Sum.elim S₁.pol S₂.pol x)
        dsimp only [compU] at hz
        simp only [Fin.addCases_right, hz, Sum.elim_inr]
        rfl
    · intro r₁
      unfold polarChiPunc polarDisjointUnion
      dsimp only
      have hc := h_card_left r₁ (fun _ => True)
      simp only [compU, and_true] at hc
      rw [Fin.addCases_left, hc]
    · intro r₂
      unfold polarChiPunc polarDisjointUnion
      dsimp only
      have hc := h_card_right r₂ (fun _ => True)
      simp only [compU, and_true] at hc
      rw [Fin.addCases_right, hc]

  
  have hDeg : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : PolarSurface I) (assign : I → Bool),
      (∀ r : Fin S.nComps, S.d r = 0) →
      evalPolarSurface S assign ≠ 0 →
      (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true),
        (if assign i then (1 : ℤ) else -1)) -
      (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = false),
        (if assign i then (1 : ℤ) else -1)) =
      - ∑ r : Fin S.nComps, polarChiPunc S r := by
    intro I _ _ S assign hd0 hne
    have h_gz : ∀ r : Fin S.nComps, S.g r + polarCompZeros S r assign = 1 := by
      intro r
      have hprod := (Finset.prod_ne_zero_iff.mp hne) r (Finset.mem_univ r)
      unfold polarCompWeight at hprod
      rw [hd0 r, zero_add] at hprod
      by_contra hneq
      simp only [hneq, ↓reduceIte] at hprod
      exact hprod rfl
    let sgn (b : Bool) : ℤ := if b then 1 else -1
    let contrib (i : I) : ℤ := if S.pol i = true then sgn (assign i) else - sgn (assign i)
    have h_lhs_eq :
        (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true), sgn (assign i)) -
        (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = false), sgn (assign i)) =
        ∑ i : I, contrib i := by
      have hf_false : Finset.univ.filter (fun i : I => S.pol i = false) =
          Finset.univ.filter (fun i : I => ¬ (S.pol i = true)) := by
        ext i
        cases S.pol i <;> simp
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true), sgn (assign i) =
          ∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true), contrib i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        simp [contrib, hi.2]
      have h2 : - (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (S.pol i = true)), sgn (assign i)) =
          ∑ i ∈ Finset.univ.filter (fun i : I => ¬ (S.pol i = true)), contrib i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        simp [contrib, hi.2]
      rw [hf_false, sub_eq_add_neg, h1, h2]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => S.pol i = true) contrib
    change (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true), sgn (assign i)) -
      (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = false), sgn (assign i)) = _
    rw [h_lhs_eq]
    have h_pt : ∀ i : I, contrib i = 1 - 2 * (if assign i ≠ S.pol i then (1 : ℤ) else 0) := by
      intro i
      dsimp only [contrib, sgn]
      cases S.pol i <;> cases assign i <;> decide
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := S.compOf) (fun i _ => Finset.mem_univ _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    let Or := Finset.univ.filter (fun i : I => S.compOf i = r)
    have h_step1 : ∑ i ∈ Or, contrib i =
        ∑ i ∈ Or, ((1 : ℤ) - 2 * (if assign i ≠ S.pol i then (1 : ℤ) else 0)) :=
      Finset.sum_congr rfl (fun i _ => h_pt i)
    have h_step2 : ∑ i ∈ Or, (if assign i ≠ S.pol i then (1 : ℤ) else 0) =
        (polarCompZeros S r assign : ℤ) := by
      simp only [Finset.sum_ite, Finset.sum_const,
        nsmul_eq_mul, mul_one, mul_zero, add_zero]
      unfold polarCompZeros
      rw [Finset.filter_filter]
    have h_fib_sum : ∑ i ∈ Or, contrib i =
        (Or.card : ℤ) - 2 * (polarCompZeros S r assign : ℤ) := by
      rw [h_step1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, h_step2]
    change ∑ i ∈ Or, contrib i = - polarChiPunc S r
    rw [h_fib_sum]
    unfold polarChiPunc
    change (Or.card : ℤ) - 2 * (polarCompZeros S r assign : ℤ) = - (2 - 2 * (S.g r : ℤ) - (Or.card : ℤ))
    have hgz_r := h_gz r
    omega

  
  have h_shift_pow : ∀ k : ℕ, 1 <<< k = 2 ^ k := by
    intro k
    rw [Nat.shiftLeft_eq, one_mul]
  have h_tb_zero : ∀ m : ℕ, khTestBit m 0 = Nat.beq (m % 2) 1 := by
    intro m
    unfold khTestBit
    rw [Nat.shiftRight_zero, Nat.and_one_is_mod]
  have h_tb_succ : ∀ m i : ℕ, khTestBit m (i + 1) = khTestBit (m / 2) i := by
    intro m i
    unfold khTestBit
    rw [Nat.add_comm i 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow m 1, pow_one]

  let bitsOfFn : ∀ (k : ℕ), (Fin k → Bool) → ℕ :=
    Nat.rec (fun _ => 0) (fun k recFn f =>
      (if f 0 then 1 else 0) + 2 * recFn (fun j : Fin k => f j.succ))

  have h_bits_lt : ∀ (k : ℕ) (f : Fin k → Bool), bitsOfFn k f < 1 <<< k := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [bitsOfFn, h_shift_pow]
    | succ k ih =>
        intro f
        have ih' := ih (fun j => f j.succ)
        rw [h_shift_pow] at ih' ⊢
        change (if f 0 then 1 else 0) + 2 * bitsOfFn k (fun j => f j.succ) < 2 ^ (k + 1)
        rw [pow_succ]
        cases f 0
        · simp; omega
        · simp; omega

  have h_bits_left : ∀ (k bits : ℕ), bits < 1 <<< k → bitsOfFn k (maskBits bits) = bits := by
    intro k
    induction k with
    | zero =>
        intro bits hb
        rw [h_shift_pow, pow_zero] at hb
        change 0 = bits
        omega
    | succ k ih =>
        intro bits hb
        rw [h_shift_pow, pow_succ] at hb
        have hb2 : bits / 2 < 1 <<< k := by
          rw [h_shift_pow]
          omega
        change (if maskBits bits 0 then 1 else 0) +
          2 * bitsOfFn k (fun j => maskBits bits j.succ) = bits
        have hfn : (fun j : Fin k => maskBits bits j.succ) = maskBits (bits / 2) := by
          funext j
          exact h_tb_succ bits j.val
        rw [hfn, ih (bits / 2) hb2]
        have h0 : (if maskBits bits (0 : Fin (k + 1)) then 1 else 0) = bits % 2 := by
          change (if khTestBit bits 0 then 1 else 0) = bits % 2
          rw [h_tb_zero]
          rcases Nat.mod_two_eq_zero_or_one bits with hm | hm <;> rw [hm] <;> rfl
        rw [h0]
        omega

  have h_bits_right : ∀ (k : ℕ) (f : Fin k → Bool), maskBits (bitsOfFn k f) = f := by
    intro k
    induction k with
    | zero =>
        intro f
        funext i
        exact Fin.elim0 i
    | succ k ih =>
        intro f
        funext i
        refine Fin.cases ?_ ?_ i
        · change khTestBit ((if f 0 then 1 else 0) + 2 * bitsOfFn k (fun j => f j.succ)) 0 = f 0
          rw [h_tb_zero]
          cases hf0 : f 0
          · have hm : (0 + 2 * bitsOfFn k (fun j => f j.succ)) % 2 = 0 := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hm]
            rfl
          · have hm : (1 + 2 * bitsOfFn k (fun j => f j.succ)) % 2 = 1 := by omega
            simp only [↓reduceIte, hm]
            rfl
        · intro j
          change khTestBit ((if f 0 then 1 else 0) + 2 * bitsOfFn k (fun j' => f j'.succ)) (j.val + 1) = f j.succ
          rw [h_tb_succ]
          have hdiv : ((if f 0 then 1 else 0) + 2 * bitsOfFn k (fun j' => f j'.succ)) / 2 =
              bitsOfFn k (fun j' => f j'.succ) := by
            cases f 0
            · simp
            · simp; omega
          rw [hdiv]
          exact congr_fun (ih (fun j' => f j'.succ)) j

  have hMaskEquiv : ∀ k : ℕ, ∃ e : { bits : ℕ // bits < 1 <<< k } ≃ (Fin k → Bool),
      ∀ x, e x = maskBits x.val := by
    intro k
    refine ⟨{
      toFun := fun x => maskBits x.val
      invFun := fun f => ⟨bitsOfFn k f, h_bits_lt k f⟩
      left_inv := fun x => Subtype.ext (h_bits_left k x.val x.2)
      right_inv := fun f => h_bits_right k f
    }, fun _ => rfl⟩

  have hPopSum : ∀ k bits : ℕ, bits < 1 <<< k →
      2 * (khPopcount bits : ℤ) - (k : ℤ) =
        ∑ i : Fin k, (if maskBits bits i then (1 : ℤ) else -1) := by
    intro k bits hbits
    rw [h_pop_range k bits hbits]
    have h_range_sum : ∀ n : ℕ,
        2 * (((List.range n).filter (khTestBit bits)).length : ℤ) - (n : ℤ) =
          ∑ i : Fin n, (if maskBits bits i then (1 : ℤ) else -1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
          have hcast : (∑ i : Fin n, (if maskBits bits i.castSucc then (1 : ℤ) else -1)) =
              ∑ i : Fin n, (if maskBits bits i then (1 : ℤ) else -1) := rfl
          rw [hcast, ← ih]
          change 2 * ((((List.range n).filter (khTestBit bits)).length +
              ([n].filter (khTestBit bits)).length : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) =
            (2 * (((List.range n).filter (khTestBit bits)).length : ℤ) - (n : ℤ)) +
              (if khTestBit bits n then (1 : ℤ) else -1)
          cases hbn : khTestBit bits n
          · simp [hbn]; omega
          · simp [hbn]; omega
    exact h_range_sum k

  have hMaskSplit : ∀ (m bits : ℕ), bits < 1 <<< m →
      maskBits bits (Fin.last m) = false ∧
      maskBits ((1 <<< m) + bits) (Fin.last m) = true ∧
      (∀ k : Fin m, maskBits bits k.castSucc = maskBits bits k) ∧
      (∀ k : Fin m, maskBits ((1 <<< m) + bits) k.castSucc = maskBits bits k) := by
    intro m bits hbits
    rw [h_shift_pow] at hbits
    refine ⟨?_, ?_, fun _ => rfl, ?_⟩
    · unfold maskBits khTestBit
      simp only [Fin.val_last, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hbits, Nat.and_one_is_mod]
      rfl
    · unfold maskBits khTestBit
      rw [h_shift_pow]
      have hdiv : (2 ^ m + bits) / 2 ^ m = 1 := by
        have h1 : 2 ^ m + bits = 2 ^ m * 1 + bits := by ring
        rw [h1, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hbits]
      simp only [Fin.val_last, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_one_is_mod]
      rfl
    · intro k
      unfold maskBits khTestBit
      simp only [Fin.val_castSucc, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [h_shift_pow]
      have hm_split : m = k.val + (m - 1 - k.val + 1) := by omega
      have hpow : 2 ^ m = 2 ^ k.val * (2 ^ (m - 1 - k.val) * 2) := by
        conv_lhs => rw [hm_split]
        rw [pow_add, pow_succ]
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k.val)]
      have hmod : (2 ^ (m - 1 - k.val) * 2 + bits / 2 ^ k.val) % 2 = (bits / 2 ^ k.val) % 2 := by
        omega
      rw [hmod]

  
  have hNeck1 : ∀ (J : Type) [Fintype J] [DecidableEq J]
      (S : PolarSurface (J ⊕ (Unit ⊕ Unit))),
      S.pol (Sum.inr (Sum.inl ())) = true →
      S.pol (Sum.inr (Sum.inr ())) = false →
      let r_pos := S.compOf (Sum.inr (Sum.inl ()))
      let r_neg := S.compOf (Sum.inr (Sum.inr ()))
      ∃ (S' : PolarSurface J) (π₁ : Fin S.nComps → Fin S'.nComps),
        Function.Surjective π₁ ∧
        S'.pol = (fun j => S.pol (Sum.inl j)) ∧
        (∀ j : J, S'.compOf j = π₁ (S.compOf (Sum.inl j))) ∧
        (∀ r₁ r₂ : Fin S.nComps,
          π₁ r₁ = π₁ r₂ ↔
            Relation.EqvGen (fun a b => a = r_pos ∧ b = r_neg) r₁ r₂) ∧
        (∀ c : Fin S'.nComps,
          S'.d c = ∑ r ∈ Finset.univ.filter (fun r => π₁ r = c), S.d r) ∧
        (∀ c : Fin S'.nComps,
          polarChiPunc S' c =
            ∑ r ∈ Finset.univ.filter (fun r => π₁ r = c), polarChiPunc S r) ∧
        (∀ assign : J → Bool,
          evalPolarSurface S
            (Sum.elim assign (Sum.elim (fun _ => false) (fun _ => false))) +
          evalPolarSurface S
            (Sum.elim assign (Sum.elim (fun _ => true) (fun _ => true))) =
          evalPolarSurface S' assign) := by
    intro J _ _ S hpol_pos hpol_neg
    rcases S with ⟨nComps, gS, dS, compOfS, polS⟩
    rcases nComps with _ | n'
    · exact Fin.elim0 (compOfS (Sum.inr (Sum.inl ())))
    let S0 : PolarSurface (J ⊕ (Unit ⊕ Unit)) := ⟨n' + 1, gS, dS, compOfS, polS⟩
    let p_pos : J ⊕ (Unit ⊕ Unit) := Sum.inr (Sum.inl ())
    let p_neg : J ⊕ (Unit ⊕ Unit) := Sum.inr (Sum.inr ())
    let r_pos : Fin (n' + 1) := compOfS p_pos
    let r_neg : Fin (n' + 1) := compOfS p_neg
    let extA (assign : J → Bool) (b : Bool) : J ⊕ (Unit ⊕ Unit) → Bool :=
      Sum.elim assign (Sum.elim (fun _ => b) (fun _ => b))

    have h_card_unit2 : ∀ (P : (J ⊕ (Unit ⊕ Unit)) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter (fun j : J => P (Sum.inl j))).card +
          (if P p_pos then 1 else 0) + (if P p_neg then 1 else 0) := by
      intro P _
      have hs : ∀ {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q],
          (Finset.univ.filter Q).card = ∑ x : α, (if Q x then 1 else 0) := by
        intro α _ Q _
        simp
      rw [hs P, Fintype.sum_sum_type, Fintype.sum_sum_type, ← hs (fun j : J => P (Sum.inl j))]
      simp only [Fintype.univ_punit, Finset.sum_singleton]
      change _ + ((if P p_pos then 1 else 0) + (if P p_neg then 1 else 0)) = _
      omega

    have h_card_S : ∀ r : Fin (n' + 1),
        (Finset.univ.filter (fun x : J ⊕ (Unit ⊕ Unit) => compOfS x = r)).card =
          (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r)).card +
          (if r_pos = r then 1 else 0) + (if r_neg = r then 1 else 0) := by
      intro r
      exact h_card_unit2 (fun x => compOfS x = r)

    have h_zeros_S : ∀ (r : Fin (n' + 1)) (assign : J → Bool) (b : Bool),
        polarCompZeros S0 r (extA assign b) =
          (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r ∧ assign j ≠ polS (Sum.inl j))).card +
          (if r_pos = r ∧ b = false then 1 else 0) +
          (if r_neg = r ∧ b = true then 1 else 0) := by
      intro r assign b
      unfold polarCompZeros
      have hc := h_card_unit2 (fun x => compOfS x = r ∧ extA assign b x ≠ polS x)
      have hp1 : (compOfS p_pos = r ∧ extA assign b p_pos ≠ polS p_pos) ↔ (r_pos = r ∧ b = false) := by
        have hp : polS p_pos = true := hpol_pos
        change (r_pos = r ∧ b ≠ polS p_pos) ↔ _
        rw [hp]
        cases b <;> simp
      have hp2 : (compOfS p_neg = r ∧ extA assign b p_neg ≠ polS p_neg) ↔ (r_neg = r ∧ b = true) := by
        have hn : polS p_neg = false := hpol_neg
        change (r_neg = r ∧ b ≠ polS p_neg) ↔ _
        rw [hn]
        cases b <;> simp
      simp only [hp1, hp2] at hc
      exact hc

    by_cases hr_eq : r_pos = r_neg
    · 
      let S' : PolarSurface J := {
        nComps := n' + 1
        g := fun r => if r = r_pos then gS r + 1 else gS r
        d := dS
        compOf := fun j => compOfS (Sum.inl j)
        pol := fun j => polS (Sum.inl j)
      }
      refine ⟨S', id, Function.surjective_id, rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r₁ r₂
        constructor
        · rintro rfl
          exact Relation.EqvGen.refl _
        · intro heqv
          induction heqv with
          | rel a b hab =>
              change a = r_pos ∧ b = r_neg at hab
              rw [hab.1, hab.2, hr_eq]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · intro c
        have hf : Finset.univ.filter (fun r : Fin (n' + 1) => id r = c) = {c} := by
          ext r
          simp
        rw [hf, Finset.sum_singleton]
      · intro c
        have hf : Finset.univ.filter (fun r : Fin (n' + 1) => id r = c) = {c} := by
          ext r
          simp
        rw [hf, Finset.sum_singleton]
        unfold polarChiPunc
        have hc := h_card_S c
        rw [← hr_eq] at hc
        change 2 - 2 * ((if c = r_pos then gS c + 1 else gS c : ℕ) : ℤ) -
          ((Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = c)).card : ℤ) =
          2 - 2 * (gS c : ℤ) -
          ((Finset.univ.filter (fun x : J ⊕ (Unit ⊕ Unit) => compOfS x = c)).card : ℤ)
        rw [hc]
        by_cases hcr : c = r_pos
        · subst hcr
          simp only [↓reduceIte]
          omega
        · have hne' : r_pos ≠ c := fun h => hcr h.symm
          simp only [hcr, hne', ↓reduceIte]
          omega
      · intro assign
        have hw_other : ∀ r ∈ Finset.univ.erase r_pos,
            polarCompWeight S0 r (extA assign false) = polarCompWeight S' r assign ∧
            polarCompWeight S0 r (extA assign true) = polarCompWeight S' r assign := by
          intro r hr
          have hr_ne_c : r ≠ r_pos := (Finset.mem_erase.mp hr).1
          have hpos_ne : r_pos ≠ r := hr_ne_c.symm
          have hneg_ne : r_neg ≠ r := by rw [← hr_eq]; exact hpos_ne
          have hzF := h_zeros_S r assign false
          have hzT := h_zeros_S r assign true
          simp only [hpos_ne, hneg_ne, false_and, ↓reduceIte, add_zero] at hzF hzT
          unfold polarCompWeight
          change (if dS r + gS r + polarCompZeros S0 r (extA assign false) = 1 then (2 : ℚ) ^ gS r else 0) =
              (if dS r + (if r = r_pos then gS r + 1 else gS r) + polarCompZeros S' r assign = 1 then
                (2 : ℚ) ^ (if r = r_pos then gS r + 1 else gS r) else 0) ∧
            (if dS r + gS r + polarCompZeros S0 r (extA assign true) = 1 then (2 : ℚ) ^ gS r else 0) =
              (if dS r + (if r = r_pos then gS r + 1 else gS r) + polarCompZeros S' r assign = 1 then
                (2 : ℚ) ^ (if r = r_pos then gS r + 1 else gS r) else 0)
          simp only [hr_ne_c, ↓reduceIte]
          rw [hzF, hzT]
          exact ⟨rfl, rfl⟩
        have hw_pos :
            polarCompWeight S0 r_pos (extA assign false) + polarCompWeight S0 r_pos (extA assign true) =
              polarCompWeight S' r_pos assign := by
          have hzF := h_zeros_S r_pos assign false
          have hzT := h_zeros_S r_pos assign true
          rw [← hr_eq] at hzF hzT
          simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero] at hzF hzT
          let ZJ := polarCompZeros S' r_pos assign
          have hzF' : polarCompZeros S0 r_pos (extA assign false) = ZJ + 1 := hzF
          have hzT' : polarCompZeros S0 r_pos (extA assign true) = ZJ + 1 := hzT
          unfold polarCompWeight
          change (if dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign false) = 1 then (2 : ℚ) ^ gS r_pos else 0) +
              (if dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign true) = 1 then (2 : ℚ) ^ gS r_pos else 0) =
              (if dS r_pos + (if r_pos = r_pos then gS r_pos + 1 else gS r_pos) + ZJ = 1 then
                (2 : ℚ) ^ (if r_pos = r_pos then gS r_pos + 1 else gS r_pos) else 0)
          rw [hzF', hzT']
          simp only [↓reduceIte]
          have hcond : (dS r_pos + gS r_pos + (ZJ + 1) = 1) ↔ (dS r_pos + (gS r_pos + 1) + ZJ = 1) := by omega
          by_cases hc1 : dS r_pos + (gS r_pos + 1) + ZJ = 1
          · have hc0 : dS r_pos + gS r_pos + (ZJ + 1) = 1 := hcond.mpr hc1
            simp only [hc0, hc1, ↓reduceIte, pow_succ']
            ring
          · have hc0 : ¬ (dS r_pos + gS r_pos + (ZJ + 1) = 1) := fun h => hc1 (hcond.mp h)
            simp only [hc0, hc1, ↓reduceIte, add_zero]
        change evalPolarSurface S0 (extA assign false) + evalPolarSurface S0 (extA assign true) =
          evalPolarSurface S' assign
        unfold evalPolarSurface
        rw [← Finset.mul_prod_erase Finset.univ (fun r => polarCompWeight S0 r (extA assign false)) (Finset.mem_univ r_pos),
            ← Finset.mul_prod_erase Finset.univ (fun r => polarCompWeight S0 r (extA assign true)) (Finset.mem_univ r_pos),
            ← Finset.mul_prod_erase Finset.univ (fun r => polarCompWeight S' r assign) (Finset.mem_univ r_pos)]
        have hpF : ∏ r ∈ Finset.univ.erase r_pos, polarCompWeight S0 r (extA assign false) =
            ∏ r ∈ Finset.univ.erase r_pos, polarCompWeight S' r assign :=
          Finset.prod_congr rfl (fun r hr => (hw_other r hr).1)
        have hpT : ∏ r ∈ Finset.univ.erase r_pos, polarCompWeight S0 r (extA assign true) =
            ∏ r ∈ Finset.univ.erase r_pos, polarCompWeight S' r assign :=
          Finset.prod_congr rfl (fun r hr => (hw_other r hr).2)
        rw [hpF, hpT, ← add_mul, hw_pos]

    · 
      have hr_ne : r_pos ≠ r_neg := hr_eq
      let σ : Fin (n' + 1) ≃ Fin (n' + 1) := Equiv.swap r_neg (Fin.last n')
      have hσ_neg : σ r_neg = Fin.last n' := Equiv.swap_apply_left r_neg (Fin.last n')
      have hσ_symm_last : σ.symm (Fin.last n') = r_neg :=
        σ.symm_apply_eq.mpr hσ_neg.symm
      have hσ_pos_ne_last : σ r_pos ≠ Fin.last n' := by
        rw [← hσ_neg]
        exact fun h => hr_ne (σ.injective h)
      have h_cpos_lt : (σ r_pos).val < n' := by
        have hlt := (σ r_pos).isLt
        have hne_val : (σ r_pos).val ≠ n' := by
          intro hv
          apply hσ_pos_ne_last
          ext
          exact hv
        omega
      let c_pos : Fin n' := ⟨(σ r_pos).val, h_cpos_lt⟩
      have hc_pos_cast : c_pos.castSucc = σ r_pos := by
        ext
        rfl
      have hσ_symm_cpos : σ.symm c_pos.castSucc = r_pos := by
        rw [hc_pos_cast, σ.symm_apply_apply]

      let π₀ : Fin (n' + 1) → Fin n' := Fin.lastCases c_pos id
      let π₁ : Fin (n' + 1) → Fin n' := fun r => π₀ (σ r)

      have hπ₁_pos : π₁ r_pos = c_pos := by
        change π₀ (σ r_pos) = c_pos
        rw [← hc_pos_cast]
        exact Fin.lastCases_castSucc c_pos
      have hπ₁_neg : π₁ r_neg = c_pos := by
        change π₀ (σ r_neg) = c_pos
        rw [hσ_neg]
        exact Fin.lastCases_last
      have hπ₁_sec : ∀ c : Fin n', π₁ (σ.symm c.castSucc) = c := by
        intro c
        change π₀ (σ (σ.symm c.castSucc)) = c
        rw [σ.apply_symm_apply]
        exact Fin.lastCases_castSucc c
      have hπ₁_surj : Function.Surjective π₁ :=
        fun c => ⟨σ.symm c.castSucc, hπ₁_sec c⟩

      have h_fiber_iff : ∀ (r : Fin (n' + 1)) (c : Fin n'),
          π₁ r = c ↔ r = σ.symm c.castSucc ∨ (c = c_pos ∧ r = r_neg) := by
        intro r c
        constructor
        · intro hπ
          change π₀ (σ r) = c at hπ
          refine Fin.lastCases
            (motive := fun u => σ r = u → π₀ u = c →
              r = σ.symm c.castSucc ∨ (c = c_pos ∧ r = r_neg))
            ?_ ?_ (σ r) rfl hπ
          · intro hu hlast
            dsimp only [π₀] at hlast
            rw [Fin.lastCases_last] at hlast
            have hr_neg_eq : r = r_neg := σ.injective (hu.trans hσ_neg.symm)
            exact Or.inr ⟨hlast.symm, hr_neg_eq⟩
          · intro c' hu hcast
            dsimp only [π₀] at hcast
            rw [Fin.lastCases_castSucc] at hcast
            dsimp only [id] at hcast
            subst hcast
            have hr_eq_c : r = σ.symm c'.castSucc := by
              rw [← hu, σ.symm_apply_apply]
            exact Or.inl hr_eq_c
        · rintro (rfl | ⟨rfl, rfl⟩)
          · exact hπ₁_sec c
          · exact hπ₁_neg

      have h_fiber_cpos : Finset.univ.filter (fun r : Fin (n' + 1) => π₁ r = c_pos) = {r_pos, r_neg} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, h_fiber_iff, hσ_symm_cpos, true_and]
      have h_fiber_other : ∀ c : Fin n', c ≠ c_pos →
          Finset.univ.filter (fun r : Fin (n' + 1) => π₁ r = c) = {σ.symm c.castSucc} := by
        intro c hc
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          h_fiber_iff, hc, false_and, or_false]
      have h_rc_ne : ∀ c : Fin n', c ≠ c_pos →
          σ.symm c.castSucc ≠ r_pos ∧ σ.symm c.castSucc ≠ r_neg := by
        intro c hc
        refine ⟨?_, ?_⟩
        · intro heq
          have h1 : c.castSucc = c_pos.castSucc := by
            rw [← σ.apply_symm_apply c.castSucc, heq, hc_pos_cast]
          exact hc (Fin.castSucc_inj.mp h1)
        · intro heq
          have h1 : c.castSucc = Fin.last n' := by
            rw [← σ.apply_symm_apply c.castSucc, heq, hσ_neg]
          exact Fin.castSucc_ne_last c h1

      let S' : PolarSurface J := {
        nComps := n'
        g := fun c => if c = c_pos then gS r_pos + gS r_neg else gS (σ.symm c.castSucc)
        d := fun c => if c = c_pos then dS r_pos + dS r_neg else dS (σ.symm c.castSucc)
        compOf := fun j => π₁ (compOfS (Sum.inl j))
        pol := fun j => polS (Sum.inl j)
      }
      refine ⟨S', π₁, hπ₁_surj, rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r₁ r₂
        constructor
        · intro hπ
          by_cases hc : π₁ r₂ = c_pos
          · have h1 : π₁ r₁ = c_pos := hπ.trans hc
            have h2 : π₁ r₂ = c_pos := hc
            rw [h_fiber_iff, hσ_symm_cpos] at h1 h2
            rcases h1 with rfl | ⟨_, rfl⟩ <;> rcases h2 with rfl | ⟨_, rfl⟩
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩
            · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
            · exact Relation.EqvGen.refl _
          · have h1 : π₁ r₁ = π₁ r₂ := hπ
            have h2 : π₁ r₂ = π₁ r₂ := rfl
            rw [h_fiber_iff (c := π₁ r₂)] at h1 h2
            simp only [hc, false_and, or_false] at h1 h2
            rw [h1.trans h2.symm]
            exact Relation.EqvGen.refl _
        · intro heqv
          induction heqv with
          | rel a b hab =>
              change a = r_pos ∧ b = r_neg at hab
              rw [hab.1, hab.2, hπ₁_pos, hπ₁_neg]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · intro c
        by_cases hc : c = c_pos
        · subst hc
          rw [h_fiber_cpos, Finset.sum_pair hr_ne]
          change (if c_pos = c_pos then dS r_pos + dS r_neg else _) = _
          simp
        · rw [h_fiber_other c hc, Finset.sum_singleton]
          change (if c = c_pos then dS r_pos + dS r_neg else dS (σ.symm c.castSucc)) = _
          simp [hc]
      · intro c
        by_cases hc : c = c_pos
        · subst hc
          rw [h_fiber_cpos, Finset.sum_pair hr_ne]
          have h_union : Finset.univ.filter (fun j : J => π₁ (compOfS (Sum.inl j)) = c_pos) =
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos)) ∪
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              h_fiber_iff, hσ_symm_cpos, true_and]
          have h_disj : Disjoint
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos))
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg)) := by
            rw [Finset.disjoint_filter]
            intro j _ h1 h2
            exact hr_ne (h1.symm.trans h2)
          have h_card_u : (Finset.univ.filter (fun j : J => π₁ (compOfS (Sum.inl j)) = c_pos)).card =
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos)).card +
              (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg)).card := by
            rw [h_union, Finset.card_union_of_disjoint h_disj]
          have hc_pos := h_card_S r_pos
          have hc_neg := h_card_S r_neg
          have hr_ne_symm : r_neg ≠ r_pos := hr_ne.symm
          simp only [hr_ne, hr_ne_symm, ↓reduceIte, add_zero] at hc_pos hc_neg
          unfold polarChiPunc
          change 2 - 2 * ((if c_pos = c_pos then gS r_pos + gS r_neg else gS (σ.symm c_pos.castSucc) : ℕ) : ℤ) -
              ((Finset.univ.filter (fun j : J => π₁ (compOfS (Sum.inl j)) = c_pos)).card : ℤ) =
            (2 - 2 * (gS r_pos : ℤ) -
              ((Finset.univ.filter (fun x : J ⊕ (Unit ⊕ Unit) => compOfS x = r_pos)).card : ℤ)) +
            (2 - 2 * (gS r_neg : ℤ) -
              ((Finset.univ.filter (fun x : J ⊕ (Unit ⊕ Unit) => compOfS x = r_neg)).card : ℤ))
          simp only [↓reduceIte]
          rw [h_card_u, hc_pos, hc_neg]
          omega
        · rw [h_fiber_other c hc, Finset.sum_singleton]
          let r_c := σ.symm c.castSucc
          obtain ⟨hrc_pos, hrc_neg⟩ := h_rc_ne c hc
          have hf_eq : Finset.univ.filter (fun j : J => π₁ (compOfS (Sum.inl j)) = c) =
              Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_c) := by
            ext j
            simp only [r_c, Finset.mem_filter, Finset.mem_univ, true_and, h_fiber_iff, hc, false_and, or_false]
          have hc_rc := h_card_S r_c
          have hpos_rc : r_pos ≠ r_c := hrc_pos.symm
          have hneg_rc : r_neg ≠ r_c := hrc_neg.symm
          simp only [hpos_rc, hneg_rc, ↓reduceIte, add_zero] at hc_rc
          unfold polarChiPunc
          change 2 - 2 * ((if c = c_pos then gS r_pos + gS r_neg else gS r_c : ℕ) : ℤ) -
              ((Finset.univ.filter (fun j : J => π₁ (compOfS (Sum.inl j)) = c)).card : ℤ) =
            2 - 2 * (gS r_c : ℤ) -
              ((Finset.univ.filter (fun x : J ⊕ (Unit ⊕ Unit) => compOfS x = r_c)).card : ℤ)
          simp only [hc, ↓reduceIte]
          rw [hf_eq, hc_rc]
      · intro assign
        have h_factor_S : ∀ b : Bool,
            evalPolarSurface S0 (extA assign b) =
              (polarCompWeight S0 r_pos (extA assign b) * polarCompWeight S0 r_neg (extA assign b)) *
              ∏ c ∈ Finset.univ.erase c_pos, polarCompWeight S' c assign := by
          intro b
          have hw_rest : ∀ c ∈ Finset.univ.erase c_pos,
              polarCompWeight S0 (σ.symm c.castSucc) (extA assign b) = polarCompWeight S' c assign := by
            intro c hc_mem
            have hc : c ≠ c_pos := (Finset.mem_erase.mp hc_mem).1
            let r_c := σ.symm c.castSucc
            obtain ⟨hrc_pos, hrc_neg⟩ := h_rc_ne c hc
            have hpos_rc : r_pos ≠ r_c := hrc_pos.symm
            have hneg_rc : r_neg ≠ r_c := hrc_neg.symm
            have hz_rc := h_zeros_S r_c assign b
            simp only [hpos_rc, hneg_rc, false_and, ↓reduceIte, add_zero] at hz_rc
            have hz_eq : polarCompZeros S' c assign =
                (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_c ∧ assign j ≠ polS (Sum.inl j))).card := by
              unfold polarCompZeros
              congr 1
              ext j
              simp only [r_c, Finset.mem_filter, Finset.mem_univ, true_and, S', h_fiber_iff, hc, false_and, or_false]
            unfold polarCompWeight
            change (if dS r_c + gS r_c + polarCompZeros S0 r_c (extA assign b) = 1 then (2 : ℚ) ^ gS r_c else 0) =
              (if (if c = c_pos then dS r_pos + dS r_neg else dS r_c) +
                  (if c = c_pos then gS r_pos + gS r_neg else gS r_c) + polarCompZeros S' c assign = 1 then
                (2 : ℚ) ^ (if c = c_pos then gS r_pos + gS r_neg else gS r_c) else 0)
            simp only [hc, ↓reduceIte]
            rw [hz_rc, hz_eq]
          unfold evalPolarSurface
          rw [← Equiv.prod_comp σ.symm (fun r => polarCompWeight S0 r (extA assign b)),
              Fin.prod_univ_castSucc, hσ_symm_last,
              ← Finset.mul_prod_erase Finset.univ
                (fun c : Fin n' => polarCompWeight S0 (σ.symm c.castSucc) (extA assign b))
                (Finset.mem_univ c_pos),
              hσ_symm_cpos, Finset.prod_congr rfl hw_rest]
          ring
        have h_pair_sum :
            polarCompWeight S0 r_pos (extA assign false) * polarCompWeight S0 r_neg (extA assign false) +
            polarCompWeight S0 r_pos (extA assign true) * polarCompWeight S0 r_neg (extA assign true) =
              polarCompWeight S' c_pos assign := by
          let Z_pos := (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos ∧ assign j ≠ polS (Sum.inl j))).card
          let Z_neg := (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg ∧ assign j ≠ polS (Sum.inl j))).card
          have hz_cpos : polarCompZeros S' c_pos assign = Z_pos + Z_neg := by
            unfold polarCompZeros
            have h_un : Finset.univ.filter (fun j : J => S'.compOf j = c_pos ∧ assign j ≠ S'.pol j) =
                (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos ∧ assign j ≠ polS (Sum.inl j))) ∪
                (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg ∧ assign j ≠ polS (Sum.inl j))) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                S', h_fiber_iff, hσ_symm_cpos, true_and]
              tauto
            have h_dj : Disjoint
                (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_pos ∧ assign j ≠ polS (Sum.inl j)))
                (Finset.univ.filter (fun j : J => compOfS (Sum.inl j) = r_neg ∧ assign j ≠ polS (Sum.inl j))) := by
              rw [Finset.disjoint_filter]
              intro j _ h1 h2
              exact hr_ne (h1.1.symm.trans h2.1)
            rw [h_un, Finset.card_union_of_disjoint h_dj]
          have hr_ne_symm : r_neg ≠ r_pos := hr_ne.symm
          have hz_pF := h_zeros_S r_pos assign false
          have hz_nF := h_zeros_S r_neg assign false
          have hz_pT := h_zeros_S r_pos assign true
          have hz_nT := h_zeros_S r_neg assign true
          simp only [hr_ne, hr_ne_symm, true_and, false_and, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte, add_zero] at hz_pF hz_nF hz_pT hz_nT
          let A_pos := dS r_pos + gS r_pos + Z_pos
          let A_neg := dS r_neg + gS r_neg + Z_neg
          have hpF_sum : dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign false) = A_pos + 1 := by
            rw [hz_pF]; omega
          have hnF_sum : dS r_neg + gS r_neg + polarCompZeros S0 r_neg (extA assign false) = A_neg := by
            rw [hz_nF]
          have hpT_sum : dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign true) = A_pos := by
            rw [hz_pT]
          have hnT_sum : dS r_neg + gS r_neg + polarCompZeros S0 r_neg (extA assign true) = A_neg + 1 := by
            rw [hz_nT]; omega
          have hcpos_sum : S'.d c_pos + S'.g c_pos + polarCompZeros S' c_pos assign = A_pos + A_neg := by
            change (if c_pos = c_pos then dS r_pos + dS r_neg else _) +
              (if c_pos = c_pos then gS r_pos + gS r_neg else _) + polarCompZeros S' c_pos assign = _
            simp only [↓reduceIte]
            rw [hz_cpos]
            omega
          have hcpos_g : S'.g c_pos = gS r_pos + gS r_neg := by
            change (if c_pos = c_pos then gS r_pos + gS r_neg else _) = _
            simp
          unfold polarCompWeight
          change (if dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign false) = 1 then (2 : ℚ) ^ gS r_pos else 0) *
              (if dS r_neg + gS r_neg + polarCompZeros S0 r_neg (extA assign false) = 1 then (2 : ℚ) ^ gS r_neg else 0) +
            (if dS r_pos + gS r_pos + polarCompZeros S0 r_pos (extA assign true) = 1 then (2 : ℚ) ^ gS r_pos else 0) *
              (if dS r_neg + gS r_neg + polarCompZeros S0 r_neg (extA assign true) = 1 then (2 : ℚ) ^ gS r_neg else 0) =
            (if S'.d c_pos + S'.g c_pos + polarCompZeros S' c_pos assign = 1 then (2 : ℚ) ^ S'.g c_pos else 0)
          rw [hpF_sum, hnF_sum, hpT_sum, hnT_sum, hcpos_sum, hcpos_g]
          by_cases h01 : A_pos = 0 ∧ A_neg = 1
          · rcases h01 with ⟨hA0, hA1⟩
            rw [hA0, hA1]
            simp [pow_add]
          · by_cases h10 : A_pos = 1 ∧ A_neg = 0
            · rcases h10 with ⟨hA0, hA1⟩
              rw [hA0, hA1]
              simp [pow_add]
            · have hsum_ne : A_pos + A_neg ≠ 1 := by omega
              have hF_bad : ¬ (A_pos + 1 = 1 ∧ A_neg = 1) := by omega
              have hT_bad : ¬ (A_pos = 1 ∧ A_neg + 1 = 1) := by omega
              simp only [hsum_ne, ↓reduceIte]
              have hF_zero : (if A_pos + 1 = 1 then (2 : ℚ) ^ gS r_pos else 0) *
                  (if A_neg = 1 then (2 : ℚ) ^ gS r_neg else 0) = 0 := by
                by_cases hp1 : A_pos + 1 = 1
                · have hn1 : A_neg ≠ 1 := fun h => hF_bad ⟨hp1, h⟩
                  simp only [hn1, ↓reduceIte, mul_zero]
                · simp only [hp1, ↓reduceIte, zero_mul]
              have hT_zero : (if A_pos = 1 then (2 : ℚ) ^ gS r_pos else 0) *
                  (if A_neg + 1 = 1 then (2 : ℚ) ^ gS r_neg else 0) = 0 := by
                by_cases hp1 : A_pos = 1
                · have hn1 : A_neg + 1 ≠ 1 := fun h => hT_bad ⟨hp1, h⟩
                  simp only [hn1, ↓reduceIte, mul_zero]
                · simp only [hp1, ↓reduceIte, zero_mul]
              rw [hF_zero, hT_zero, add_zero]
        change evalPolarSurface S0 (extA assign false) + evalPolarSurface S0 (extA assign true) =
          evalPolarSurface S' assign
        rw [h_factor_S false, h_factor_S true, ← add_mul, h_pair_sum]
        unfold evalPolarSurface
        rw [← Finset.mul_prod_erase Finset.univ (fun c => polarCompWeight S' c assign) (Finset.mem_univ c_pos)]

  
  have hBatch : ∀ (I : Type) [Fintype I] [DecidableEq I] (m : ℕ)
      (S : PolarSurface (I ⊕ (Fin m ⊕ Fin m))),
      (∀ k : Fin m,
        S.pol (Sum.inr (Sum.inl k)) = true ∧ S.pol (Sum.inr (Sum.inr k)) = false) →
      let R_neck (r₁ r₂ : Fin S.nComps) : Prop :=
        ∃ k : Fin m,
          S.compOf (Sum.inr (Sum.inl k)) = r₁ ∧ S.compOf (Sum.inr (Sum.inr k)) = r₂
      ∃ (S_glued : PolarSurface I) (π : Fin S.nComps → Fin S_glued.nComps),
        Function.Surjective π ∧
        S_glued.pol = (fun i => S.pol (Sum.inl i)) ∧
        (∀ i : I, S_glued.compOf i = π (S.compOf (Sum.inl i))) ∧
        (∀ r₁ r₂ : Fin S.nComps, π r₁ = π r₂ ↔ Relation.EqvGen R_neck r₁ r₂) ∧
        (∀ c : Fin S_glued.nComps,
          S_glued.d c = ∑ r ∈ Finset.univ.filter (fun r => π r = c), S.d r) ∧
        (∀ c : Fin S_glued.nComps,
          polarChiPunc S_glued c =
            ∑ r ∈ Finset.univ.filter (fun r => π r = c), polarChiPunc S r) ∧
        (∀ assign : I → Bool,
          ((List.range (1 <<< m)).map (fun bits =>
            evalPolarSurface S
              (Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits))))).sum =
            evalPolarSurface S_glued assign) := by
    intro I _ _ m
    induction m with
    | zero =>
        intro S _
        let e₀ : I ≃ (I ⊕ (Fin 0 ⊕ Fin 0)) := {
          toFun := Sum.inl
          invFun := fun x =>
            match x with
            | Sum.inl i => i
            | Sum.inr (Sum.inl k) => Fin.elim0 k
            | Sum.inr (Sum.inr k) => Fin.elim0 k
          left_inv := fun _ => rfl
          right_inv := fun x =>
            match x with
            | Sum.inl _ => rfl
            | Sum.inr (Sum.inl k) => Fin.elim0 k
            | Sum.inr (Sum.inr k) => Fin.elim0 k
        }
        let S_glued := polarReindex e₀ S
        refine ⟨S_glued, id, Function.surjective_id, rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
        · intro r₁ r₂
          constructor
          · rintro rfl
            exact Relation.EqvGen.refl _
          · intro heqv
            induction heqv with
            | rel _ _ hrel =>
                obtain ⟨k, _⟩ := hrel
                exact Fin.elim0 k
            | refl _ => rfl
            | symm _ _ _ ih_eq => exact ih_eq.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        · change ∀ c : Fin S.nComps, S.d c = ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => r = c), S.d r
          intro c
          have hf : Finset.univ.filter (fun r : Fin S.nComps => r = c) = {c} := by
            ext r; simp
          rw [hf, Finset.sum_singleton]
        · change ∀ c : Fin S.nComps, polarChiPunc S_glued c =
            ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => r = c), polarChiPunc S r
          intro c
          have hf : Finset.univ.filter (fun r : Fin S.nComps => r = c) = {c} := by
            ext r; simp
          rw [hf, Finset.sum_singleton]
          exact (hReindex (I ⊕ (Fin 0 ⊕ Fin 0)) I e₀ S).2 c
        · intro assign
          have hr0 : List.range (1 <<< 0) = [0] := rfl
          rw [hr0]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          let full₀ : I ⊕ (Fin 0 ⊕ Fin 0) → Bool :=
            Sum.elim assign (Sum.elim (maskBits 0) (maskBits 0))
          have h_eval := (hReindex (I ⊕ (Fin 0 ⊕ Fin 0)) I e₀ S).1 full₀
          have h_fn : (fun i : I => full₀ (e₀ i)) = assign := rfl
          rw [h_fn] at h_eval
          exact h_eval.symm
    | succ m ih =>
        intro S hpol
        let J := I ⊕ (Fin m ⊕ Fin m)
        let e_split : (J ⊕ (Unit ⊕ Unit)) ≃ (I ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) := {
          toFun := fun x =>
            match x with
            | Sum.inl (Sum.inl i) => Sum.inl i
            | Sum.inl (Sum.inr (Sum.inl k)) => Sum.inr (Sum.inl k.castSucc)
            | Sum.inl (Sum.inr (Sum.inr k)) => Sum.inr (Sum.inr k.castSucc)
            | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl (Fin.last m))
            | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr (Fin.last m))
          invFun := fun y =>
            match y with
            | Sum.inl i => Sum.inl (Sum.inl i)
            | Sum.inr (Sum.inl k) =>
                Fin.lastCases (Sum.inr (Sum.inl ())) (fun k₀ => Sum.inl (Sum.inr (Sum.inl k₀))) k
            | Sum.inr (Sum.inr k) =>
                Fin.lastCases (Sum.inr (Sum.inr ())) (fun k₀ => Sum.inl (Sum.inr (Sum.inr k₀))) k
          left_inv := by
            intro x
            rcases x with (i | (k | k)) | (⟨⟩ | ⟨⟩)
            · rfl
            · exact Fin.lastCases_castSucc k
            · exact Fin.lastCases_castSucc k
            · exact Fin.lastCases_last
            · exact Fin.lastCases_last
          right_inv := by
            intro y
            rcases y with i | (k | k)
            · rfl
            · refine Fin.lastCases ?_ ?_ k
              · simp [Fin.lastCases_last]
              · intro k₀
                simp [Fin.lastCases_castSucc]
            · refine Fin.lastCases ?_ ?_ k
              · simp [Fin.lastCases_last]
              · intro k₀
                simp [Fin.lastCases_castSucc]
        }
        let S_re : PolarSurface (J ⊕ (Unit ⊕ Unit)) := {
          nComps := S.nComps
          g := S.g
          d := S.d
          compOf := fun x => S.compOf (e_split x)
          pol := fun x => S.pol (e_split x)
        }
        have hS_re_def : polarReindex e_split S = S_re := rfl
        have hre_pos : S_re.pol (Sum.inr (Sum.inl ())) = true := (hpol (Fin.last m)).1
        have hre_neg : S_re.pol (Sum.inr (Sum.inr ())) = false := (hpol (Fin.last m)).2
        obtain ⟨S₁, π₁, hπ₁_surj, hS₁_pol, hS₁_comp, hπ₁_eqv, hS₁_d, hS₁_chi, hS₁_eval⟩ :=
          hNeck1 J S_re hre_pos hre_neg
        have hS₁_neck_pol : ∀ k : Fin m,
            S₁.pol (Sum.inr (Sum.inl k)) = true ∧ S₁.pol (Sum.inr (Sum.inr k)) = false := by
          intro k
          rw [hS₁_pol]
          exact ⟨(hpol k.castSucc).1, (hpol k.castSucc).2⟩
        obtain ⟨S_glued, π₂, hπ₂_surj, hSg_pol, hSg_comp, hπ₂_eqv, hSg_d, hSg_chi, hSg_eval⟩ :=
          ih S₁ hS₁_neck_pol
        let π : Fin S.nComps → Fin S_glued.nComps := fun r => π₂ (π₁ r)
        let R_neck (r₁ r₂ : Fin S.nComps) : Prop :=
          ∃ k : Fin (m + 1),
            S.compOf (Sum.inr (Sum.inl k)) = r₁ ∧ S.compOf (Sum.inr (Sum.inr k)) = r₂
        let R_neck₁ (u₁ u₂ : Fin S₁.nComps) : Prop :=
          ∃ k : Fin m,
            S₁.compOf (Sum.inr (Sum.inl k)) = u₁ ∧ S₁.compOf (Sum.inr (Sum.inr k)) = u₂

        have h_fib_comp : ∀ {M : Type} [AddCommMonoid M] (c : Fin S_glued.nComps)
            (f : Fin S.nComps → M),
            ∑ u ∈ Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c),
              ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => π₁ r = u), f r =
            ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => π r = c), f r := by
          intro M _ c f
          let s := Finset.univ.filter (fun r : Fin S.nComps => π r = c)
          let t := Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c)
          have hmaps : ∀ r ∈ s, π₁ r ∈ t := by
            intro r hr
            rw [Finset.mem_filter] at hr ⊢
            exact ⟨Finset.mem_univ _, hr.2⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [Finset.mem_filter] at hu
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r
          simp only [s, π, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨by rw [h]; exact hu.2, h⟩, fun h => h.2⟩

        refine ⟨S_glued, π, hπ₂_surj.comp hπ₁_surj, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · ext i
          rw [hSg_pol, hS₁_pol]
          rfl
        · intro i
          rw [hSg_comp i, hS₁_comp (Sum.inl i)]
          rfl
        · intro r₁ r₂
          have h_last_to_R : ∀ a b : Fin S.nComps, π₁ a = π₁ b → Relation.EqvGen R_neck a b := by
            intro a b hab
            have he1 := (hπ₁_eqv a b).mp hab
            clear hab
            induction he1 with
            | rel x y hxy =>
                exact Relation.EqvGen.rel _ _ ⟨Fin.last m, hxy.1.symm, hxy.2.symm⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih_e => exact Relation.EqvGen.symm _ _ ih_e
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          constructor
          · intro hπ
            have he2 : Relation.EqvGen R_neck₁ (π₁ r₁) (π₁ r₂) := (hπ₂_eqv (π₁ r₁) (π₁ r₂)).mp hπ
            have h_lift : ∀ u₁ u₂ : Fin S₁.nComps, Relation.EqvGen R_neck₁ u₁ u₂ →
                ∀ a b : Fin S.nComps, π₁ a = u₁ → π₁ b = u₂ → Relation.EqvGen R_neck a b := by
              intro u₁ u₂ he
              induction he with
              | rel u₁ u₂ hrel =>
                  intro a b ha hb
                  obtain ⟨k₀, hk1, hk2⟩ := hrel
                  let x₀ := S.compOf (Sum.inr (Sum.inl k₀.castSucc))
                  let y₀ := S.compOf (Sum.inr (Sum.inr k₀.castSucc))
                  have hx₀ : π₁ x₀ = u₁ := by
                    have hc := hS₁_comp (Sum.inr (Sum.inl k₀))
                    exact hc.symm.trans hk1
                  have hy₀ : π₁ y₀ = u₂ := by
                    have hc := hS₁_comp (Sum.inr (Sum.inr k₀))
                    exact hc.symm.trans hk2
                  have hax : Relation.EqvGen R_neck a x₀ := h_last_to_R a x₀ (ha.trans hx₀.symm)
                  have hxy : Relation.EqvGen R_neck x₀ y₀ :=
                    Relation.EqvGen.rel _ _ ⟨k₀.castSucc, rfl, rfl⟩
                  have hyb : Relation.EqvGen R_neck y₀ b := h_last_to_R y₀ b (hy₀.trans hb.symm)
                  exact Relation.EqvGen.trans _ _ _ hax (Relation.EqvGen.trans _ _ _ hxy hyb)
              | refl u =>
                  intro a b ha hb
                  exact h_last_to_R a b (ha.trans hb.symm)
              | symm _ _ _ ih_s =>
                  intro a b ha hb
                  exact Relation.EqvGen.symm _ _ (ih_s b a hb ha)
              | trans _ u_mid _ _ _ ih1 ih2 =>
                  intro a b ha hb
                  obtain ⟨mid, hmid⟩ := hπ₁_surj u_mid
                  exact Relation.EqvGen.trans _ _ _ (ih1 a mid ha hmid) (ih2 mid b hmid hb)
            exact h_lift (π₁ r₁) (π₁ r₂) he2 r₁ r₂ rfl rfl
          · intro heqv
            induction heqv with
            | rel a b hrel =>
                obtain ⟨k, hk1, hk2⟩ := hrel
                refine Fin.lastCases
                  (motive := fun k' =>
                    S.compOf (Sum.inr (Sum.inl k')) = a →
                    S.compOf (Sum.inr (Sum.inr k')) = b →
                    π a = π b)
                  ?_ ?_ k hk1 hk2
                · intro hlast1 hlast2
                  have h1 : π₁ a = π₁ b :=
                    (hπ₁_eqv a b).mpr (Relation.EqvGen.rel _ _ ⟨hlast1.symm, hlast2.symm⟩)
                  exact congrArg π₂ h1
                · intro k₀ hcast1 hcast2
                  have hu1 : S₁.compOf (Sum.inr (Sum.inl k₀)) = π₁ a := by
                    rw [hS₁_comp (Sum.inr (Sum.inl k₀))]
                    exact congrArg π₁ hcast1
                  have hu2 : S₁.compOf (Sum.inr (Sum.inr k₀)) = π₁ b := by
                    rw [hS₁_comp (Sum.inr (Sum.inr k₀))]
                    exact congrArg π₁ hcast2
                  exact (hπ₂_eqv (π₁ a) (π₁ b)).mpr (Relation.EqvGen.rel _ _ ⟨k₀, hu1, hu2⟩)
            | refl _ => rfl
            | symm _ _ _ ih_s => exact ih_s.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        · intro c
          rw [hSg_d c]
          have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c), S₁.d u =
              ∑ u ∈ Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c),
                ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => π₁ r = u), S.d r :=
            Finset.sum_congr rfl (fun u _ => hS₁_d u)
          rw [h1, h_fib_comp c S.d]
        · intro c
          rw [hSg_chi c]
          have h_chi_re : ∀ r : Fin S.nComps, polarChiPunc S_re r = polarChiPunc S r := by
            intro r
            exact (hReindex (I ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) (J ⊕ (Unit ⊕ Unit)) e_split S).2 r
          have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c), polarChiPunc S₁ u =
              ∑ u ∈ Finset.univ.filter (fun u : Fin S₁.nComps => π₂ u = c),
                ∑ r ∈ Finset.univ.filter (fun r : Fin S.nComps => π₁ r = u), polarChiPunc S r := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [hS₁_chi u]
            exact Finset.sum_congr rfl (fun r _ => h_chi_re r)
          rw [h1, h_fib_comp c (polarChiPunc S)]
        · intro assign
          let M2 := 1 <<< m
          have h_shift_succ : 1 <<< (m + 1) = M2 + M2 := by
            simp only [M2, h_shift_pow, pow_succ]
            omega
          let F (bits : ℕ) : ℚ :=
            evalPolarSurface S (Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits)))
          change ((List.range (1 <<< (m + 1))).map F).sum = evalPolarSurface S_glued assign
          rw [h_shift_succ, List.range_add, List.map_append, List.sum_append, List.map_map,
              ← List.sum_map_add]
          have h_pair_collapse : ∀ bits ∈ List.range M2,
              (F bits + F (M2 + bits)) =
                evalPolarSurface S₁ (Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits))) := by
            intro bits hmem
            have hbits : bits < 1 <<< m := List.mem_range.mp hmem
            obtain ⟨hb_last0, hb_last1, hb_cast0, hb_cast1⟩ := hMaskSplit m bits hbits
            let assign_J : J → Bool := Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits))
            let full0 : I ⊕ (Fin (m + 1) ⊕ Fin (m + 1)) → Bool :=
              Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits))
            let full1 : I ⊕ (Fin (m + 1) ⊕ Fin (m + 1)) → Bool :=
              Sum.elim assign (Sum.elim (maskBits (M2 + bits)) (maskBits (M2 + bits)))
            have h_fn0 : (fun x : J ⊕ (Unit ⊕ Unit) => full0 (e_split x)) =
                Sum.elim assign_J (Sum.elim (fun _ => false) (fun _ => false)) := by
              funext x
              rcases x with (i | (k | k)) | (⟨⟩ | ⟨⟩)
              · rfl
              · exact hb_cast0 k
              · exact hb_cast0 k
              · exact hb_last0
              · exact hb_last0
            have h_fn1 : (fun x : J ⊕ (Unit ⊕ Unit) => full1 (e_split x)) =
                Sum.elim assign_J (Sum.elim (fun _ => true) (fun _ => true)) := by
              funext x
              rcases x with (i | (k | k)) | (⟨⟩ | ⟨⟩)
              · rfl
              · exact hb_cast1 k
              · exact hb_cast1 k
              · exact hb_last1
              · exact hb_last1
            have he0 := (hReindex (I ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) (J ⊕ (Unit ⊕ Unit)) e_split S).1 full0
            have he1 := (hReindex (I ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) (J ⊕ (Unit ⊕ Unit)) e_split S).1 full1
            rw [hS_re_def, h_fn0] at he0
            rw [hS_re_def, h_fn1] at he1
            change evalPolarSurface S full0 + evalPolarSurface S full1 = _
            rw [← he0, ← he1]
            exact hS₁_eval assign_J
          dsimp only [Function.comp]
          rw [List.map_congr_left h_pair_collapse]
          exact hSg_eval assign

  exact ⟨hReindex, hIso, hUnion, hBatch, hMaskEquiv, hPopSum, hDeg⟩

