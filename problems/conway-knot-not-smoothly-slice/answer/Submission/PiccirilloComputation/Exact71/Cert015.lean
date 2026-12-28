import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert38
import Submission.PiccirilloComputation.Exact71.Cert013

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_fast_pack_eq : piccirilloD2Lo_FastPack71 = khPackInRowsSimd32 1393 7955 piccirilloE71InRows :=
by
  have h_land15 : ∀ n : ℕ, Nat.land n 15 < 16 := by
    intro n
    change n &&& (2 ^ 4 - 1) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt n (by decide)
  have h_rNat : ∀ n : ℕ, khReifyNat n = some n := by
    have h_nib : ∀ b : ℕ, b < 16 → khEvalNibbleFast b = b := by
      intro b hb
      rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;>
        first | rfl | omega
    have h_ble16_false : ∀ n : ℕ, Nat.ble 16 n = false → n < 16 := by
      intro n h
      have hne : ¬ (Nat.ble 16 n = true) := by rw [h]; decide
      rw [Nat.ble_eq] at hne
      omega
    have h_nibble_recon : ∀ n : ℕ,
        Nat.lor (Nat.shiftLeft (Nat.shiftRight n 4) 4) (Nat.land n 15) = n := by
      intro n
      apply Nat.eq_of_testBit_eq
      intro k
      change (((n >>> 4) <<< 4) ||| (n &&& 15)).testBit k = n.testBit k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
      by_cases hk : 4 ≤ k
      · have hk_ge : decide (k ≥ 4) = true := decide_eq_true hk
        have h15 : (15 : ℕ).testBit k = false := by
          apply Nat.testBit_lt_two_pow
          calc 15 < 2 ^ 4 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        have h4k : 4 + (k - 4) = k := by omega
        rw [hk_ge, Bool.true_and, Nat.testBit_shiftRight, h4k, h15, Bool.and_false, Bool.or_false]
      · have hk_nge : decide (k ≥ 4) = false := decide_eq_false hk
        have h15 : (15 : ℕ).testBit k = true := by
          have hk_lt : k < 4 := by omega
          rcases k with _ | _ | _ | _ | k <;> first | decide | omega
        rw [hk_nge, Bool.false_and, Bool.false_or, h15, Bool.and_true]
    have h_hex : ∀ (fuel n : ℕ), khEvalNatHexFast fuel n = some n := by
      intro fuel
      induction fuel with
      | zero => intro n; rfl
      | succ fuel ih =>
          intro n
          unfold khEvalNatHexFast
          cases h16 : Nat.ble 16 n
          · dsimp only
            rw [h_nib n (h_ble16_false n h16)]
          · dsimp only
            rw [ih (Nat.shiftRight n 4), h_nib (Nat.land n 15) (h_land15 n)]
            dsimp only
            rw [h_nibble_recon n]
    intro n
    unfold khReifyNat
    cases h16 : Nat.ble 16 n
    · dsimp only; rw [h_nib n (h_ble16_false n h16)]
    · exact h_hex 8 n
  have h_pingNat : ∀ n : ℕ, khPingBigNat n = some n := by
    intro n
    unfold khPingBigNat
    have h0 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
    rw [h0]

  have h_vec16Const : ∀ {α : Type} (d : α) (j : ℕ), khVec16Get (khVec16Const d) j = d := by
    intro α d j
    dsimp only [khVec16Get, khVec16Const]
    repeat' split
    all_goals rfl
  have h_reifyVec16 : ∀ {α : Type} (v : KhVec16 α), khReifyVec16 v = some v := by
    intro α v; cases v; rfl
  have h_vec256Const : ∀ {α : Type} (d : α) (j : ℕ), khVec256Get (khVec256Const d) j = d := by
    intro α d j
    unfold khVec256Get khVec256Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_vec16Const]
  have h_v4096_const : ∀ {α : Type} (d : α) (j : ℕ), khVec4096Get (khVec4096Const d) j = d := by
    intro α d j
    unfold khVec4096Get khVec4096Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_vec256Const]
  have h_v65536_const : ∀ {α : Type} (d : α) (j : ℕ), khVec65536Get (khVec65536Const d) j = d := by
    intro α d j
    unfold khVec65536Get khVec65536Const
    rw [h_reifyVec16]
    dsimp only
    rw [h_vec16Const, h_v4096_const]
  clear h_reifyVec16

  have h_vec65536Set : ∀ {α : Type} (rf : α → Option α),
      (∀ a : α, rf a = some a) →
      ∀ (v v' : KhVec65536 α) (i : ℕ) (x : α),
        i < 65536 → khVec65536SetOpt rf v i x = some v' →
        ∀ j : ℕ, j < 65536 → khVec65536Get v' j = if j = i then x else khVec65536Get v j := by
    clear h_rNat h_pingNat h_vec16Const h_vec256Const h_v4096_const h_v65536_const
    have h_vec16Mod : ∀ {α : Type} (f : α → Option α) (v v' : KhVec16 α) (i : ℕ),
        i < 16 → khVec16ModifyOpt f v i = some v' →
        ∃ y : α, f (khVec16Get v i) = some y ∧
          ∀ j : ℕ, j < 16 → khVec16Get v' j = if j = i then y else khVec16Get v j := by
      clear h_land15
      have h_not16 : ∀ k : ℕ, ¬ (k + 16 < 16) :=
        fun k h => Nat.lt_irrefl 16 (Nat.lt_of_le_of_lt (Nat.le_add_left 16 k) h)
      intro α f v v' i hi hmod
      rcases v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first
      | exact False.elim (h_not16 i hi)
      | ( dsimp only [khVec16ModifyOpt, khVec16Get] at hmod ⊢
          revert hmod
          cases hf : f _ with
          | none => intro h; cases h
          | some y =>
              intro h
              have hv' := Option.some.inj h
              subst hv'
              refine ⟨y, rfl, fun j hj => ?_⟩
              rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
                first | rfl | exact False.elim (h_not16 j hj) )
    have h_vec16Set : ∀ {α : Type} (rf : α → Option α),
        (∀ a : α, rf a = some a) →
        ∀ (v v' : KhVec16 α) (i : ℕ) (x : α),
          i < 16 → khVec16SetOpt rf v i x = some v' →
          ∀ j : ℕ, j < 16 → khVec16Get v' j = if j = i then x else khVec16Get v j := by
      intro α rf hrf v v' i x hi hset j hj
      obtain ⟨y, hy, hget⟩ := h_vec16Mod (fun _ => khForceOpt rf x) v v' i hi hset
      unfold khForceOpt at hy
      rw [hrf x] at hy
      have hyx := Option.some.inj hy
      subst hyx
      exact hget j hj
    have h_vec256Set : ∀ {α : Type} (rf : α → Option α),
        (∀ a : α, rf a = some a) →
        ∀ (v v' : KhVec256 α) (i : ℕ) (x : α),
          i < 256 → khVec256SetOpt rf v i x = some v' →
          ∀ j : ℕ, j < 256 → khVec256Get v' j = if j = i then x else khVec256Get v j := by
      intro α rf hrf v v' i x hi hset j hj
      have hi_hi : Nat.shiftRight i 4 < 16 := by
        change i >>> 4 < 16; rw [Nat.shiftRight_eq_div_pow]; omega
      have hi_lo : Nat.land i 15 < 16 := h_land15 i
      have hj_hi : Nat.shiftRight j 4 < 16 := by
        change j >>> 4 < 16; rw [Nat.shiftRight_eq_div_pow]; omega
      have hj_lo : Nat.land j 15 < 16 := h_land15 j
      obtain ⟨sub', hsub, houter⟩ :=
        h_vec16Mod (fun sub => khVec16SetOpt rf sub (Nat.land i 15) x) v v' (Nat.shiftRight i 4) hi_hi hset
      have hinner := h_vec16Set rf hrf _ sub' (Nat.land i 15) x hi_lo hsub (Nat.land j 15) hj_lo
      unfold khVec256Get
      rw [houter (Nat.shiftRight j 4) hj_hi]
      have dih : Nat.shiftRight i 4 = i / 16 := by change i >>> 4 = i / 16; rw [Nat.shiftRight_eq_div_pow]
      have dil : Nat.land i 15 = i % 16 := by change i &&& (2 ^ 4 - 1) = i % 16; rw [Nat.and_two_pow_sub_one_eq_mod]
      have djh : Nat.shiftRight j 4 = j / 16 := by change j >>> 4 = j / 16; rw [Nat.shiftRight_eq_div_pow]
      have djl : Nat.land j 15 = j % 16 := by change j &&& (2 ^ 4 - 1) = j % 16; rw [Nat.and_two_pow_sub_one_eq_mod]
      by_cases hq : Nat.shiftRight j 4 = Nat.shiftRight i 4
      · simp only [hq, ↓reduceIte]
        rw [hinner]
        split_ifs <;> first | rfl | omega
      · have hji : j ≠ i := by omega
        simp only [hq, hji, ↓reduceIte]
    have h_vec4096Set : ∀ {α : Type} (rf : α → Option α),
        (∀ a : α, rf a = some a) →
        ∀ (v v' : KhVec4096 α) (i : ℕ) (x : α),
          i < 4096 → khVec4096SetOpt rf v i x = some v' →
          ∀ j : ℕ, j < 4096 → khVec4096Get v' j = if j = i then x else khVec4096Get v j := by
      clear h_vec16Set h_land15
      intro α rf hrf v v' i x hi hset j hj
      have dih : Nat.shiftRight i 8 = i / 256 := by change i >>> 8 = i / 256; rw [Nat.shiftRight_eq_div_pow]
      have dil : Nat.land i 255 = i % 256 := by change i &&& (2 ^ 8 - 1) = i % 256; rw [Nat.and_two_pow_sub_one_eq_mod]
      have djh : Nat.shiftRight j 8 = j / 256 := by change j >>> 8 = j / 256; rw [Nat.shiftRight_eq_div_pow]
      have djl : Nat.land j 255 = j % 256 := by change j &&& (2 ^ 8 - 1) = j % 256; rw [Nat.and_two_pow_sub_one_eq_mod]
      have hi_hi : Nat.shiftRight i 8 < 16 := by omega
      have hi_lo : Nat.land i 255 < 256 := by omega
      have hj_hi : Nat.shiftRight j 8 < 16 := by omega
      have hj_lo : Nat.land j 255 < 256 := by omega
      obtain ⟨sub', hsub, houter⟩ :=
        h_vec16Mod (fun sub => khVec256SetOpt rf sub (Nat.land i 255) x) v v' (Nat.shiftRight i 8) hi_hi hset
      have hinner := h_vec256Set rf hrf _ sub' (Nat.land i 255) x hi_lo hsub (Nat.land j 255) hj_lo
      unfold khVec4096Get
      rw [houter (Nat.shiftRight j 8) hj_hi]
      by_cases hq : Nat.shiftRight j 8 = Nat.shiftRight i 8
      · simp only [hq, ↓reduceIte]
        rw [hinner]
        split_ifs <;> first | rfl | omega
      · have hji : j ≠ i := by omega
        simp only [hq, hji, ↓reduceIte]
    clear h_vec16Set h_vec256Set h_land15
    intro α rf hrf v v' i x hi hset j hj
    have dih : Nat.shiftRight i 12 = i / 4096 := by change i >>> 12 = i / 4096; rw [Nat.shiftRight_eq_div_pow]
    have dil : Nat.land i 4095 = i % 4096 := by change i &&& (2 ^ 12 - 1) = i % 4096; rw [Nat.and_two_pow_sub_one_eq_mod]
    have djh : Nat.shiftRight j 12 = j / 4096 := by change j >>> 12 = j / 4096; rw [Nat.shiftRight_eq_div_pow]
    have djl : Nat.land j 4095 = j % 4096 := by change j &&& (2 ^ 12 - 1) = j % 4096; rw [Nat.and_two_pow_sub_one_eq_mod]
    have hi_hi : Nat.shiftRight i 12 < 16 := by omega
    have hi_lo : Nat.land i 4095 < 4096 := by omega
    have hj_hi : Nat.shiftRight j 12 < 16 := by omega
    have hj_lo : Nat.land j 4095 < 4096 := by omega
    obtain ⟨sub', hsub, houter⟩ :=
      h_vec16Mod (fun sub => khVec4096SetOpt rf sub (Nat.land i 4095) x) v v' (Nat.shiftRight i 12) hi_hi hset
    have hinner := h_vec4096Set rf hrf _ sub' (Nat.land i 4095) x hi_lo hsub (Nat.land j 4095) hj_lo
    unfold khVec65536Get
    rw [houter (Nat.shiftRight j 12) hj_hi]
    by_cases hq : Nat.shiftRight j 12 = Nat.shiftRight i 12
    · simp only [hq, ↓reduceIte]
      rw [hinner]
      split_ifs <;> first | rfl | omega
    · have hji : j ≠ i := by omega
      simp only [hq, hji, ↓reduceIte]
  clear h_land15

  have h_rFrac : ∀ f : KhFrac, khReifyFrac f = some f := by
    have h_rBool : ∀ b : Bool, khReifyBool b = some b := by intro b; cases b <;> rfl
    intro f
    rcases f with ⟨b, n, d⟩
    dsimp only [khReifyFrac]
    rw [h_rBool b, h_rNat n, h_rNat d]
  have h_rfR_id : ∀ xs : List (ℕ × KhFrac),
      khReifyList (khReifyPair khReifyNat khReifyFrac) xs = some xs := by
    have h_rRevAux : ∀ {α : Type} (ra : α → Option α),
        (∀ x : α, ra x = some x) →
        ∀ (xs acc : List α), khReifyRevAux ra xs acc = some (List.reverseAux xs acc) := by
      intro α ra hra xs
      induction xs with
      | nil => intro acc; rfl
      | cons x xs ih =>
          intro acc
          unfold khReifyRevAux List.reverseAux
          rw [hra x]
          exact ih (x :: acc)
    intro xs
    have hp : ∀ p : ℕ × KhFrac, khReifyPair khReifyNat khReifyFrac p = some p := by
      intro p
      rcases p with ⟨s, f⟩
      dsimp only [khReifyPair]
      rw [h_rNat s, h_rFrac f]
    unfold khReifyList
    rw [h_rRevAux _ hp xs []]
    dsimp only
    rw [h_rRevAux some (fun _ => rfl) (List.reverseAux xs []) []]
    change some xs.reverse.reverse = some xs
    rw [List.reverse_reverse]

  have h_v65536Set_some : ∀ {α : Type} (rf : α → Option α) (v : KhVec65536 α) (i : ℕ) (x : α),
      ∃ v' : KhVec65536 α, khVec65536SetOpt rf v i x = some v' := by
    clear * -
    have h_v16Mod_some : ∀ {α : Type} (f : α → Option α),
        (∀ a : α, ∃ b : α, f a = some b) →
        ∀ (v : KhVec16 α) (i : ℕ), ∃ v' : KhVec16 α, khVec16ModifyOpt f v i = some v' := by
      intro α f hf v i
      rcases v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
      obtain ⟨x0, hx0⟩ := hf a0; obtain ⟨x1, hx1⟩ := hf a1
      obtain ⟨x2, hx2⟩ := hf a2; obtain ⟨x3, hx3⟩ := hf a3
      obtain ⟨x4, hx4⟩ := hf a4; obtain ⟨x5, hx5⟩ := hf a5
      obtain ⟨x6, hx6⟩ := hf a6; obtain ⟨x7, hx7⟩ := hf a7
      obtain ⟨x8, hx8⟩ := hf a8; obtain ⟨x9, hx9⟩ := hf a9
      obtain ⟨x10, hx10⟩ := hf a10; obtain ⟨x11, hx11⟩ := hf a11
      obtain ⟨x12, hx12⟩ := hf a12; obtain ⟨x13, hx13⟩ := hf a13
      obtain ⟨x14, hx14⟩ := hf a14; obtain ⟨x15, hx15⟩ := hf a15
      dsimp only [khVec16ModifyOpt]
      rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15]
      dsimp only
      repeat' split
      all_goals exact ⟨_, rfl⟩
    have h_v16Set_some : ∀ {α : Type} (rf : α → Option α) (v : KhVec16 α) (i : ℕ) (x : α),
        ∃ v' : KhVec16 α, khVec16SetOpt rf v i x = some v' := by
      intro α rf v i x
      exact h_v16Mod_some (fun _ => khForceOpt rf x)
        (fun _ => by unfold khForceOpt; cases rf x <;> exact ⟨_, rfl⟩) v i
    have h_v256Set_some : ∀ {α : Type} (rf : α → Option α) (v : KhVec256 α) (i : ℕ) (x : α),
        ∃ v' : KhVec256 α, khVec256SetOpt rf v i x = some v' := by
      intro α rf v i x
      exact h_v16Mod_some (fun sub => khVec16SetOpt rf sub (Nat.land i 15) x)
        (fun sub => h_v16Set_some rf sub (Nat.land i 15) x) v (Nat.shiftRight i 4)
    have h_v4096Set_some : ∀ {α : Type} (rf : α → Option α) (v : KhVec4096 α) (i : ℕ) (x : α),
        ∃ v' : KhVec4096 α, khVec4096SetOpt rf v i x = some v' := by
      intro α rf v i x
      exact h_v16Mod_some (fun sub => khVec256SetOpt rf sub (Nat.land i 255) x)
        (fun sub => h_v256Set_some rf sub (Nat.land i 255) x) v (Nat.shiftRight i 8)
    intro α rf v i x
    exact h_v16Mod_some (fun sub => khVec4096SetOpt rf sub (Nat.land i 4095) x)
      (fun sub => h_v4096Set_some rf sub (Nat.land i 4095) x) v (Nat.shiftRight i 12)

  have h_v16_ext : ∀ {α : Type} (u v : KhVec16 α),
      (∀ i < 16, khVec16Get u i = khVec16Get v i) → u = v := by
    clear * -
    intro α u v h
    rcases u with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
    rcases v with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    have e0 : a0 = b0 := h 0 (by decide); have e1 : a1 = b1 := h 1 (by decide)
    have e2 : a2 = b2 := h 2 (by decide); have e3 : a3 = b3 := h 3 (by decide)
    have e4 : a4 = b4 := h 4 (by decide); have e5 : a5 = b5 := h 5 (by decide)
    have e6 : a6 = b6 := h 6 (by decide); have e7 : a7 = b7 := h 7 (by decide)
    have e8 : a8 = b8 := h 8 (by decide); have e9 : a9 = b9 := h 9 (by decide)
    have e10 : a10 = b10 := h 10 (by decide); have e11 : a11 = b11 := h 11 (by decide)
    have e12 : a12 = b12 := h 12 (by decide); have e13 : a13 = b13 := h 13 (by decide)
    have e14 : a14 = b14 := h 14 (by decide); have e15 : a15 = b15 := h 15 (by decide)
    subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    rfl
  have h_v256_ext : ∀ {α : Type} (u v : KhVec256 α),
      (∀ idx < 256, khVec256Get u idx = khVec256Get v idx) → u = v := by
    clear * - h_v16_ext
    intro α u v h
    apply h_v16_ext; intro q hq
    apply h_v16_ext; intro r hr
    have hget := h (16 * q + r) (by omega)
    unfold khVec256Get at hget
    have hdiv : Nat.shiftRight (16 * q + r) 4 = q := by
      change (16 * q + r) >>> 4 = q; rw [Nat.shiftRight_eq_div_pow]; omega
    have hmod : Nat.land (16 * q + r) 15 = r := by
      change (16 * q + r) &&& (2 ^ 4 - 1) = r; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hdiv, hmod] at hget
    exact hget
  have h_v4096_ext : ∀ {α : Type} (u v : KhVec4096 α),
      (∀ idx < 4096, khVec4096Get u idx = khVec4096Get v idx) → u = v := by
    clear * - h_v16_ext h_v256_ext
    intro α u v h
    apply h_v16_ext; intro q hq
    apply h_v256_ext; intro r hr
    have hget := h (256 * q + r) (by omega)
    unfold khVec4096Get at hget
    have hdiv : Nat.shiftRight (256 * q + r) 8 = q := by
      change (256 * q + r) >>> 8 = q; rw [Nat.shiftRight_eq_div_pow]; omega
    have hmod : Nat.land (256 * q + r) 255 = r := by
      change (256 * q + r) &&& (2 ^ 8 - 1) = r; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hdiv, hmod] at hget
    exact hget
  have h_v65536_ext : ∀ {α : Type} (u v : KhVec65536 α),
      (∀ idx < 65536, khVec65536Get u idx = khVec65536Get v idx) → u = v := by
    clear * - h_v16_ext h_v4096_ext
    intro α u v h
    apply h_v16_ext; intro q hq
    apply h_v4096_ext; intro r hr
    have hget := h (4096 * q + r) (by omega)
    unfold khVec65536Get at hget
    have hdiv : Nat.shiftRight (4096 * q + r) 12 = q := by
      change (4096 * q + r) >>> 12 = q; rw [Nat.shiftRight_eq_div_pow]; omega
    have hmod : Nat.land (4096 * q + r) 4095 = r := by
      change (4096 * q + r) &&& (2 ^ 12 - 1) = r; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hdiv, hmod] at hget
    exact hget
  clear h_v16_ext

  have h_rf_len : ∀ (k lo : ℕ), (piccirilloD2Lo_PackEq_RangeFrom lo k).length = k := by
    clear * -
    intro k
    induction k with
    | zero => intro lo; rfl
    | succ k ih =>
        intro lo
        dsimp only [piccirilloD2Lo_PackEq_RangeFrom, List.length]
        rw [ih (Nat.add lo 1)]
  have h_range0_7955 : khRangeOffset 0 7955 = piccirilloD2Lo_PackEq_RangeFrom 0 7955 := by
    clear * - h_rNat
    have h_rf_snoc : ∀ (k lo : ℕ),
        piccirilloD2Lo_PackEq_RangeFrom lo (k + 1) =
          piccirilloD2Lo_PackEq_RangeFrom lo k ++ [lo + k] := by
      intro k
      induction k with
      | zero =>
          intro lo
          dsimp only [piccirilloD2Lo_PackEq_RangeFrom, List.nil_append]
          rw [Nat.add_zero]
      | succ k ih =>
          intro lo
          change lo :: piccirilloD2Lo_PackEq_RangeFrom (Nat.add lo 1) (k + 1) =
            lo :: (piccirilloD2Lo_PackEq_RangeFrom (Nat.add lo 1) k ++ [lo + (k + 1)])
          have hadd : Nat.add lo 1 + k = lo + (k + 1) := by
            change (lo + 1) + k = lo + (k + 1); omega
          rw [ih (Nat.add lo 1), hadd]
    have h_rangeAux_eq : ∀ (k lo : ℕ) (acc : List ℕ),
        khRangeOffsetAux k (lo + k) acc = piccirilloD2Lo_PackEq_RangeFrom lo k ++ acc := by
      intro k
      induction k with
      | zero => intro lo acc; rfl
      | succ k ih =>
          intro lo acc
          have hsub : Nat.sub (lo + (k + 1)) 1 = lo + k := by
            change (lo + (k + 1)) - 1 = lo + k; omega
          dsimp only [khRangeOffsetAux]
          rw [hsub, h_rNat (lo + k)]
          dsimp only
          rw [ih lo ((lo + k) :: acc), h_rf_snoc k lo, List.append_assoc, List.singleton_append]
    unfold khRangeOffset
    change khRangeOffsetAux 7955 (0 + 7955) [] = _
    rw [h_rangeAux_eq 7955 0 [], List.append_nil]

  have h_revAux_eq : ∀ {α : Type} (xs acc : List α),
      List.reverseAux xs acc = xs.reverse ++ acc := by
    clear * -
    intro α xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        change List.reverseAux xs (x :: acc) = List.reverseAux xs [x] ++ acc
        rw [ih (x :: acc), ih [x], List.append_assoc, List.singleton_append]
  have h_rev_cons : ∀ {α : Type} (x : α) (xs : List α),
      (x :: xs).reverse = xs.reverse ++ [x] :=
    fun x xs => h_revAux_eq xs [x]

  have h_varintsWords_eq : ∀ ws : List ℕ,
      khDecodeVarintsWords ws = piccirilloD2Lo_PackEq_VarintsSpec ws 0 0 := by
    clear * - h_rNat h_pingNat h_revAux_eq h_rev_cons
    have h_rev_append : ∀ {α : Type} (xs ys : List α),
        (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
      intro α xs
      induction xs with
      | nil => intro ys; rw [List.nil_append]; exact (List.append_nil _).symm
      | cons x xs ih =>
          intro ys
          change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
          rw [h_rev_cons, h_rev_cons, ih ys, List.append_assoc]
    have h_wordSextets : ∀ (k w cur sh : ℕ) (acc : List ℕ),
        khDecodeWordSextets k w cur sh acc =
          match piccirilloD2Lo_PackEq_WordVarints k w cur sh with
          | (cEnd, sEnd, vs) => (cEnd, sEnd, List.reverseAux vs acc) := by
      intro k
      induction k with
      | zero => intro w cur sh acc; rfl
      | succ k ih =>
          intro w cur sh acc
          dsimp only [khDecodeWordSextets, piccirilloD2Lo_PackEq_WordVarints]
          cases hb0 : Nat.beq (Nat.land (Nat.land w 63) 32) 0 with
          | true =>
              dsimp only
              cases hble : Nat.ble 65536 (Nat.lor cur (Nat.shiftLeft (Nat.land (Nat.land w 63) 31) sh)) with
              | false =>
                  dsimp only
                  rw [h_rNat, h_pingNat, h_pingNat]
                  dsimp only
                  rw [ih _ 0 0 _]
                  cases piccirilloD2Lo_PackEq_WordVarints k (Nat.shiftRight w 6) 0 0 with
                  | mk cE p => cases p with | mk sE vs => rfl
              | true =>
                  dsimp only
                  rw [h_pingNat, h_pingNat]
                  dsimp only
                  rw [ih _ 0 0 _]
                  cases piccirilloD2Lo_PackEq_WordVarints k (Nat.shiftRight w 6) 0 0 with
                  | mk cE p => cases p with | mk sE vs => rfl
          | false =>
              dsimp only
              rw [h_pingNat, h_rNat, h_pingNat]
              dsimp only
              exact ih _ _ _ _
    have h_packedAux : ∀ (fuel : ℕ) (ws : List ℕ) (cur sh : ℕ) (acc : List ℕ),
        ws.length ≤ fuel →
        khDecodePackedWordsAux ws cur sh acc =
          acc.reverse ++ piccirilloD2Lo_PackEq_VarintsSpec ws cur sh := by
      intro fuel
      induction fuel with
      | zero =>
          intro ws cur sh acc hlen
          cases ws with
          | nil => exact (List.append_nil _).symm
          | cons _ _ => simp only [List.length_cons] at hlen; omega
      | succ fuel ih =>
          intro ws cur sh acc hlen
          cases ws with
          | nil => exact (List.append_nil _).symm
          | cons cnt rest0 =>
              cases rest0 with
              | nil => exact (List.append_nil _).symm
              | cons w rest =>
                  simp only [List.length_cons] at hlen
                  unfold khDecodePackedWordsAux piccirilloD2Lo_PackEq_VarintsSpec
                  rw [h_wordSextets cnt w cur sh acc]
                  cases piccirilloD2Lo_PackEq_WordVarints cnt w cur sh with
                  | mk cur' p =>
                      cases p with
                      | mk sh' vs =>
                          dsimp only
                          rw [ih rest cur' sh' (List.reverseAux vs acc) (by omega),
                              h_revAux_eq, h_rev_append, List.reverse_reverse, List.append_assoc]
    intro ws
    exact h_packedAux ws.length ws 0 0 [] (Nat.le_refl _)
  clear h_revAux_eq

  have h_popVarint_sound : ∀ (vb vw : List ℕ) (vc vs v : ℕ) (vb' vw' : List ℕ) (vc' vs' : ℕ),
      piccirilloD2Lo_PackEq_PopVarint vb vw vc vs = some (v, vb', vw', vc', vs') →
      vb ++ piccirilloD2Lo_PackEq_VarintsSpec vw vc vs =
        v :: (vb' ++ piccirilloD2Lo_PackEq_VarintsSpec vw' vc' vs') := by
    clear * -
    have h_popWords : ∀ (fuel : ℕ) (vw : List ℕ) (vc vs v : ℕ) (vb' vw' : List ℕ) (vc' vs' : ℕ),
        vw.length ≤ fuel →
        piccirilloD2Lo_PackEq_PopFromWords vw vc vs = some (v, vb', vw', vc', vs') →
        piccirilloD2Lo_PackEq_VarintsSpec vw vc vs =
          v :: (vb' ++ piccirilloD2Lo_PackEq_VarintsSpec vw' vc' vs') := by
      intro fuel
      induction fuel with
      | zero =>
          intro vw vc vs v vb' vw' vc' vs' hlen hp
          cases vw with
          | nil => cases hp
          | cons _ _ => simp only [List.length_cons] at hlen; omega
      | succ fuel ih =>
          intro vw vc vs v vb' vw' vc' vs' hlen hp
          cases vw with
          | nil => cases hp
          | cons cnt r0 =>
              cases r0 with
              | nil => cases hp
              | cons w rest =>
                  simp only [List.length_cons] at hlen
                  unfold piccirilloD2Lo_PackEq_PopFromWords at hp
                  conv_lhs => unfold piccirilloD2Lo_PackEq_VarintsSpec
                  rcases hwv : piccirilloD2Lo_PackEq_WordVarints cnt w vc vs with ⟨cur', sh', vsOut⟩
                  rw [hwv] at hp
                  cases vsOut with
                  | nil =>
                      dsimp only [List.nil_append] at hp ⊢
                      exact ih rest cur' sh' v vb' vw' vc' vs' (by omega) hp
                  | cons v0 vs0 =>
                      dsimp only [List.cons_append] at hp ⊢
                      cases hp
                      rfl
    intro vb vw vc vs v vb' vw' vc' vs' hp
    cases vb with
    | cons x xs =>
        unfold piccirilloD2Lo_PackEq_PopVarint at hp
        cases hp
        rfl
    | nil =>
        unfold piccirilloD2Lo_PackEq_PopVarint at hp
        dsimp only [List.nil_append]
        exact h_popWords vw.length vw vc vs v vb' vw' vc' vs' (Nat.le_refl _) hp

  have h_popCmd_sound : ∀ (cs ws : List ℕ) (cmd : ℕ) (cs' ws' : List ℕ),
      piccirilloD2Lo_PackEq_PopCmd cs ws = some (cmd, cs', ws') →
      cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws =
        cmd :: (cs' ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws') := by
    clear * - h_pingNat
    have h_fastUnpack : ∀ (k w : ℕ),
        piccirilloD2Lo_PackEq_FastUnpackWord k w = piccirilloD2Lo_PackEq_UnpackWordList k w := by
      intro k
      induction k with
      | zero => intro w; rfl
      | succ k ih =>
          intro w
          dsimp only [piccirilloD2Lo_PackEq_FastUnpackWord, piccirilloD2Lo_PackEq_UnpackWordList]
          rw [h_pingNat, h_pingNat]
          dsimp only
          rw [ih]
    intro cs ws cmd cs' ws' hp
    cases cs with
    | cons c cs0 =>
        unfold piccirilloD2Lo_PackEq_PopCmd at hp
        cases hp
        rfl
    | nil =>
        cases ws with
        | nil => unfold piccirilloD2Lo_PackEq_PopCmd at hp; cases hp
        | cons w ws0 =>
            unfold piccirilloD2Lo_PackEq_PopCmd at hp
            dsimp only at hp
            rw [h_pingNat, h_pingNat, h_fastUnpack] at hp
            cases hp
            rfl

  have h_decodeWords_top : ∀ (z0 : ℕ) (ws : List ℕ),
      piccirilloD2Lo_DecodeWordsLoop z0 ws z0 [] =
        piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0 := by
    clear * - h_pingNat h_rev_cons
    have h_decodeWord15_eq : ∀ (k w z0 cur : ℕ) (acc restC : List ℕ),
        (piccirilloD2Lo_DecodeWord15 z0 k w cur acc).2.reverse ++
          piccirilloD2Lo_PackEq_ExecCmdsFwd z0 restC
            (piccirilloD2Lo_DecodeWord15 z0 k w cur acc).1 =
        acc.reverse ++ piccirilloD2Lo_PackEq_ExecCmdsFwd z0
          (piccirilloD2Lo_PackEq_UnpackWordList k w ++ restC) cur := by
      intro k
      induction k with
      | zero => intro w z0 cur acc restC; rfl
      | succ k ih =>
          intro w z0 cur acc restC
          dsimp only [piccirilloD2Lo_DecodeWord15, piccirilloD2Lo_PackEq_UnpackWordList, List.cons_append]
          cases hb : Nat.beq (Nat.land w 65535) 0 with
          | true =>
              dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
              rw [hb, h_pingNat, h_pingNat]
              dsimp only
              rw [ih _ z0 z0 (cur :: acc) restC, h_rev_cons, List.append_assoc, List.singleton_append]
          | false =>
              dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
              rw [hb, h_pingNat, h_pingNat]
              dsimp only
              exact ih _ z0 (piccirilloD2Lo_PackEq_StepNonzero (Nat.land w 65535) cur) acc restC
    have h_decodeWordsLoop_eq : ∀ (ws : List ℕ) (z0 cur : ℕ) (acc : List ℕ),
        piccirilloD2Lo_DecodeWordsLoop z0 ws cur acc =
          acc.reverse ++ piccirilloD2Lo_PackEq_ExecCmdsFwd z0
            (piccirilloD2Lo_PackEq_UnpackWordsSpec ws) cur := by
      intro ws
      induction ws with
      | nil =>
          intro z0 cur acc
          dsimp only [piccirilloD2Lo_DecodeWordsLoop, piccirilloD2Lo_PackEq_UnpackWordsSpec,
                      piccirilloD2Lo_PackEq_ExecCmdsFwd]
          exact (List.append_nil _).symm
      | cons w ws ih =>
          intro z0 cur acc
          dsimp only [piccirilloD2Lo_DecodeWordsLoop, piccirilloD2Lo_PackEq_UnpackWordsSpec]
          cases hdw : piccirilloD2Lo_DecodeWord15 z0 15 w cur acc with
          | mk cur' acc' =>
              dsimp only
              rw [ih z0 cur' acc']
              have hstep := h_decodeWord15_eq 15 w z0 cur acc (piccirilloD2Lo_PackEq_UnpackWordsSpec ws)
              rw [hdw] at hstep
              dsimp only at hstep
              exact hstep
    intro z0 ws
    rw [h_decodeWordsLoop_eq ws z0 z0 []]
    rfl

  have h_getD_nil : ∀ {α : Type} (d : α) (k : ℕ), ([] : List α).getD k d = d := by
    clear * -
    intro α d k
    exact List.getD_eq_default [] d (Nat.zero_le k)
  have h_getD_zero : ∀ {α : Type} (d x : α) (xs : List α), (x :: xs).getD 0 d = x := by
    clear * -
    intro α d x xs
    rw [List.getD_eq_getElem (x :: xs) d (by simp)]
    rfl
  have h_getD_succ : ∀ {α : Type} (d x : α) (xs : List α) (k : ℕ),
      (x :: xs).getD (k + 1) d = xs.getD k d := by
    clear * -
    intro α d x xs k
    by_cases hk : k < xs.length
    · have hk1 : k + 1 < (x :: xs).length := by simp only [List.length_cons]; omega
      rw [List.getD_eq_getElem (x :: xs) d hk1, List.getD_eq_getElem xs d hk]
      rfl
    · have hge : xs.length ≤ k := by omega
      have hge1 : (x :: xs).length ≤ k + 1 := by simp only [List.length_cons]; omega
      rw [List.getD_eq_default (x :: xs) d hge1, List.getD_eq_default xs d hge]

  have h_buildAbstract_spec : ∀ (z0 : ℕ) (rows : List ℕ),
      rows.length ≤ 7968 →
      ∃ fastVec : KhVec65536 ℕ,
        piccirilloD2Lo_PackEq_BuildAbstract z0 (khVec16Const z0) (khVec256Const z0)
          (khVec4096Const z0) (khVec65536Const z0) rows = some (z0, fastVec) ∧
        ∀ idx < 65536, khVec65536Get fastVec idx = rows.getD idx z0 := by
    clear * - h_vec16Const h_vec256Const h_v4096_const h_v65536_const h_v256_ext h_v4096_ext h_v65536_ext
      h_getD_nil h_getD_zero h_getD_succ
    have h_chunk16 : ∀ {α : Type} (d : α) (defV : KhVec16 α),
        (∀ r < 16, khVec16Get defV r = d) →
        ∀ (fuel m : ℕ) (xs : List α),
          xs.length ≤ 16 * m → m ≤ fuel →
          (piccirilloD2Lo_Chunk16Aux d fuel xs).length ≤ m ∧
          (∀ q r : ℕ, r < 16 →
            khVec16Get ((piccirilloD2Lo_Chunk16Aux d fuel xs).getD q defV) r =
              xs.getD (16 * q + r) d) := by
      clear * - h_getD_nil h_getD_zero h_getD_succ
      have h_not16 : ∀ k : ℕ, ¬ (k + 16 < 16) :=
        fun k h => Nat.lt_irrefl 16 (Nat.lt_of_le_of_lt (Nat.le_add_left 16 k) h)
      have h_mk_getD16 : ∀ {α : Type} (d : α) (defV : KhVec16 α)
          (hdef : ∀ r < 16, khVec16Get defV r = d)
          (ys : List α) (hy_len : ys.length ≤ 16) (q r : ℕ) (hr : r < 16),
          let v : KhVec16 α := .mk (ys.getD 0 d) (ys.getD 1 d) (ys.getD 2 d) (ys.getD 3 d)
                                   (ys.getD 4 d) (ys.getD 5 d) (ys.getD 6 d) (ys.getD 7 d)
                                   (ys.getD 8 d) (ys.getD 9 d) (ys.getD 10 d) (ys.getD 11 d)
                                   (ys.getD 12 d) (ys.getD 13 d) (ys.getD 14 d) (ys.getD 15 d)
          khVec16Get ([v].getD q defV) r = ys.getD (16 * q + r) d := by
        intro α d defV hdef ys hy_len q r hr
        dsimp only
        cases q with
        | zero =>
            rw [h_getD_zero, Nat.mul_zero, Nat.zero_add]
            rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
              first | rfl | exact False.elim (h_not16 r hr)
        | succ q =>
            rw [h_getD_succ, h_getD_nil, hdef r hr]
            exact (List.getD_eq_default ys d (by omega)).symm
      have h_getD_cons16 : ∀ {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α)
          (rest : List α) (k : ℕ),
          (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
           a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest).getD (k + 16) d =
            rest.getD k d := by
        intro α d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 rest k
        simp only [h_getD_succ]
      intro α d defV hdef fuel
      induction fuel with
      | zero =>
          intro m xs hlen hm
          dsimp only [piccirilloD2Lo_Chunk16Aux, List.length]
          refine ⟨Nat.zero_le m, fun q r hr => ?_⟩
          rw [h_getD_nil, hdef r hr]
          exact (List.getD_eq_default xs d (by omega)).symm
      | succ fuel ih =>
          intro m xs hlen hm
          cases xs with
          | nil =>
              dsimp only [piccirilloD2Lo_Chunk16Aux, List.length]
              refine ⟨Nat.zero_le m, fun q r hr => ?_⟩
              rw [h_getD_nil, hdef r hr, h_getD_nil]
          | cons a0 xs1 =>
              have hm_pos : 1 ≤ m := by simp only [List.length_cons] at hlen; omega
              rcases xs1 with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
                ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              all_goals
                first
                | ( dsimp only [piccirilloD2Lo_Chunk16Aux, List.length_cons, List.length_nil]
                    refine ⟨hm_pos, fun q r hr => h_mk_getD16 d defV hdef _ ?_ q r hr⟩
                    dsimp only [List.length_cons, List.length_nil]
                    decide )
                | skip
              simp only [List.length_cons] at hlen
              dsimp only [piccirilloD2Lo_Chunk16Aux]
              obtain ⟨hlen_rest, hget_rest⟩ := ih (m - 1) rest (by omega) (by omega)
              refine ⟨by simp only [List.length_cons]; omega, fun q r hr => ?_⟩
              cases q with
              | zero =>
                  rw [h_getD_zero, Nat.mul_zero, Nat.zero_add]
                  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
                    first | rfl | exact False.elim (h_not16 r hr)
              | succ q =>
                  rw [h_getD_succ, hget_rest q r hr]
                  have h16q : 16 * (q + 1) + r = (16 * q + r) + 16 := by omega
                  rw [h16q, h_getD_cons16]
    have h_wrap : ∀ (z0 : ℕ) (bz : KhVec4096 ℕ) (v0 : KhVec65536 ℕ) (v3 : List (KhVec4096 ℕ)),
        v0 = khVec16Const bz → v3.length ≤ 2 →
        ∃ fastVec : KhVec65536 ℕ,
          piccirilloD2Lo_PackEq_WrapMatch z0 bz v0 v3 = some (z0, fastVec) ∧
          ∀ q3 < 16, khVec16Get fastVec q3 = v3.getD q3 bz := by
      clear * - h_vec16Const h_getD_nil h_getD_zero h_getD_succ
      intro z0 bz v0 v3 hv0 hv3_len
      rcases v3 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest3⟩⟩⟩
      · refine ⟨v0, rfl, fun q3 _ => ?_⟩
        rw [hv0, h_vec16Const, h_getD_nil]
      · refine ⟨.mk b0 bz bz bz bz bz bz bz bz bz bz bz bz bz bz bz, rfl, fun q3 _ => ?_⟩
        rcases q3 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q3 <;>
          (simp only [h_getD_succ, h_getD_zero, h_getD_nil]; rfl)
      · refine ⟨.mk b0 b1 bz bz bz bz bz bz bz bz bz bz bz bz bz bz, rfl, fun q3 _ => ?_⟩
        rcases q3 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q3 <;>
          (simp only [h_getD_succ, h_getD_zero, h_getD_nil]; rfl)
      · simp only [List.length_cons] at hv3_len
        omega
    intro z0 rows hrows_len
    have hd1 : ∀ r < 16, khVec16Get (khVec16Const z0) r = z0 := fun r _ => h_vec16Const z0 r
    have hd2_eq : khVec256Const z0 = khVec16Const (khVec16Const z0) := by
      apply h_v256_ext; intro idx _
      rw [h_vec256Const]; unfold khVec256Get; rw [h_vec16Const, h_vec16Const]
    have hd2 : ∀ r < 16, khVec16Get (khVec256Const z0) r = khVec16Const z0 := by
      intro r _; rw [hd2_eq]; exact h_vec16Const _ r
    have hbz_eq : khVec4096Const z0 = khVec16Const (khVec256Const z0) := by
      apply h_v4096_ext; intro idx _
      rw [h_v4096_const]; unfold khVec4096Get; rw [h_vec16Const, h_vec256Const]
    have hbz : ∀ r < 16, khVec16Get (khVec4096Const z0) r = khVec256Const z0 := by
      intro r _; rw [hbz_eq]; exact h_vec16Const _ r
    have hv65536_eq : khVec65536Const z0 = khVec16Const (khVec4096Const z0) := by
      apply h_v65536_ext; intro idx _
      rw [h_v65536_const]; unfold khVec65536Get; rw [h_vec16Const, h_v4096_const]
    generalize khVec16Const z0 = d1 at hd1 hd2 ⊢
    generalize khVec256Const z0 = d2 at hd2 hbz ⊢
    generalize khVec4096Const z0 = bz at hbz hv65536_eq ⊢
    generalize khVec65536Const z0 = v0 at hv65536_eq ⊢
    unfold piccirilloD2Lo_PackEq_BuildAbstract
    dsimp only
    obtain ⟨hv1_len, hv1_get⟩ := h_chunk16 z0 d1 hd1 500 498 rows hrows_len (by omega)
    obtain ⟨hv2_len, hv2_get⟩ := h_chunk16 d1 d2 hd2 33 32 (piccirilloD2Lo_Chunk16Aux z0 500 rows) (by omega) (by omega)
    obtain ⟨hv3_len, hv3_get⟩ := h_chunk16 d2 bz hbz 3 2
      (piccirilloD2Lo_Chunk16Aux d1 33 (piccirilloD2Lo_Chunk16Aux z0 500 rows)) (by omega) (by omega)
    obtain ⟨fastVec, hbuild, hfv_q3⟩ := h_wrap z0 bz v0 _ hv65536_eq hv3_len
    refine ⟨fastVec, hbuild, fun idx hidx => ?_⟩
    have hq3_div : Nat.shiftRight idx 12 = idx / 4096 := by
      change idx >>> 12 = idx / 4096; rw [Nat.shiftRight_eq_div_pow]
    have hr3_mod : Nat.land idx 4095 = idx % 4096 := by
      change idx &&& (2 ^ 12 - 1) = idx % 4096; rw [Nat.and_two_pow_sub_one_eq_mod]
    have hr2_div : Nat.shiftRight (Nat.land idx 4095) 8 = (idx % 4096) / 256 := by
      rw [hr3_mod]; change (idx % 4096) >>> 8 = (idx % 4096) / 256; rw [Nat.shiftRight_eq_div_pow]
    have hr2_mod : Nat.land (Nat.land idx 4095) 255 = (idx % 4096) % 256 := by
      rw [hr3_mod]; change (idx % 4096) &&& (2 ^ 8 - 1) = (idx % 4096) % 256; rw [Nat.and_two_pow_sub_one_eq_mod]
    have hr1_div : Nat.shiftRight (Nat.land (Nat.land idx 4095) 255) 4 = ((idx % 4096) % 256) / 16 := by
      rw [hr2_mod]; change ((idx % 4096) % 256) >>> 4 = ((idx % 4096) % 256) / 16; rw [Nat.shiftRight_eq_div_pow]
    have hr1_mod : Nat.land (Nat.land (Nat.land idx 4095) 255) 15 = ((idx % 4096) % 256) % 16 := by
      rw [hr2_mod]; change ((idx % 4096) % 256) &&& (2 ^ 4 - 1) = ((idx % 4096) % 256) % 16; rw [Nat.and_two_pow_sub_one_eq_mod]
    unfold khVec65536Get khVec4096Get khVec256Get
    rw [hfv_q3 (Nat.shiftRight idx 12) (by omega),
        hv3_get (Nat.shiftRight idx 12) (Nat.shiftRight (Nat.land idx 4095) 8) (by omega),
        hv2_get _ (Nat.shiftRight (Nat.land (Nat.land idx 4095) 255) 4) (by omega),
        hv1_get _ (Nat.land (Nat.land (Nat.land idx 4095) 255) 15) (by omega)]
    have harith :
        16 * (16 * (16 * Nat.shiftRight idx 12 + Nat.shiftRight (Nat.land idx 4095) 8) +
          Nat.shiftRight (Nat.land (Nat.land idx 4095) 255) 4) +
          Nat.land (Nat.land (Nat.land idx 4095) 255) 15 = idx := by omega
    rw [harith]
  clear h_vec16Const h_vec256Const h_v4096_const h_v256_ext h_v4096_ext

  let RowPacksTo (z32 : ℕ) (row : List (ℕ × KhFrac)) (w : ℕ) : Prop :=
    khIsStrictIncBelow 1393 (sortNatListFast (row.map Prod.fst)) = true ∧
    khPackInRowsSimd32.packLoop.entryLoop row z32 = some w

  have h_lockstep_sound : ∀ (cnt prevTG z0 : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws : List ℕ)
      (vec : KhVec65536 (List (ℕ × KhFrac))),
      piccirilloD2Lo_PackEq_LockstepLoop cnt prevTG vb vw vc vs cs ws = true →
      (∀ idx, prevTG ≤ idx → idx < 7955 → khVec65536Get vec idx = []) →
      let remRows := piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0
      let finalVec := khDecodeCompactRowsVecLoop cnt prevTG (vb ++ piccirilloD2Lo_PackEq_VarintsSpec vw vc vs) vec
      (∀ idx < prevTG, khVec65536Get finalVec idx = khVec65536Get vec idx) ∧
      (prevTG ≤ 7955 ∧ remRows.length = 7968 - prevTG) ∧
      (∀ k, 7955 - prevTG ≤ k → remRows.getD k z0 = z0) ∧
      (∀ idx, prevTG ≤ idx → idx < 7955 →
        RowPacksTo z0 (khVec65536Get finalVec idx) (remRows.getD (idx - prevTG) z0)) := by
    clear * - h_rNat h_rFrac h_pingNat h_rfR_id h_rev_cons h_vec65536Set h_v65536Set_some
      h_popVarint_sound h_popCmd_sound h_getD_nil h_getD_zero h_getD_succ
    have h_emptyPacks : ∀ z32 : ℕ, RowPacksTo z32 [] z32 := by
      intro z32
      refine ⟨rfl, ?_⟩
      dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
      exact h_pingNat z32
    have h_replicate_getD : ∀ (z0 m k : ℕ), (List.replicate m z0).getD k z0 = z0 := by
      clear * - h_getD_nil h_getD_zero h_getD_succ
      intro z0 m
      induction m with
      | zero => intro k; exact h_getD_nil z0 k
      | succ m ih =>
          intro k
          change (z0 :: List.replicate m z0).getD k z0 = z0
          cases k with
          | zero => exact h_getD_zero z0 z0 _
          | succ k => rw [h_getD_succ]; exact ih k
    have h_rep_cons_getD : ∀ (d z0 w : ℕ) (ys : List ℕ) (k : ℕ),
        (List.replicate d z0 ++ (w :: ys)).getD k z0 =
          if k < d then z0 else if k = d then w else ys.getD (k - (d + 1)) z0 := by
      clear * - h_getD_zero h_getD_succ
      intro d
      induction d with
      | zero =>
          intro z0 w ys k
          change (w :: ys).getD k z0 = if k < 0 then z0 else if k = 0 then w else ys.getD (k - 1) z0
          cases k with
          | zero =>
              simp only [Nat.not_lt_zero, ↓reduceIte]
              exact h_getD_zero z0 w ys
          | succ k =>
              have hlt : ¬ (k + 1 < 0) := by omega
              have hne : k + 1 ≠ 0 := by omega
              have hsub : (k + 1) - 1 = k := by omega
              simp only [hlt, hne, ↓reduceIte, hsub]
              exact h_getD_succ z0 w ys k
      | succ d ih =>
          intro z0 w ys k
          change (z0 :: (List.replicate d z0 ++ (w :: ys))).getD k z0 =
            if k < d + 1 then z0 else if k = d + 1 then w else ys.getD (k - (d + 2)) z0
          cases k with
          | zero =>
              have hlt : 0 < d + 1 := by omega
              simp only [hlt, ↓reduceIte]
              exact h_getD_zero z0 z0 _
          | succ k =>
              rw [h_getD_succ, ih z0 w ys k]
              by_cases h1 : k < d
              · have h1' : k + 1 < d + 1 := by omega
                simp only [h1, h1', ↓reduceIte]
              · by_cases h2 : k = d
                · subst h2
                  have hnlt : ¬ (k + 1 < k + 1) := by omega
                  simp only [h1, hnlt, ↓reduceIte]
                · have hnlt : ¬ (k + 1 < d + 1) := by omega
                  have hne : k + 1 ≠ d + 1 := by omega
                  have hsub : (k + 1) - (d + 2) = k - (d + 1) := by omega
                  simp only [h1, h2, hnlt, hne, ↓reduceIte, hsub]
    clear h_getD_nil h_getD_zero h_getD_succ
    have h_consumeZeros_sound : ∀ (k : ℕ) (cs ws cs' ws' : List ℕ) (z0 : ℕ),
        piccirilloD2Lo_PackEq_ConsumeZeros k cs ws = some (cs', ws') →
        piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0 =
          List.replicate k z0 ++
            piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (cs' ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws') z0 := by
      clear * - h_popCmd_sound
      intro k
      induction k with
      | zero =>
          intro cs ws cs' ws' z0 hcz
          unfold piccirilloD2Lo_PackEq_ConsumeZeros at hcz
          cases hcz
          rfl
      | succ k ih =>
          intro cs ws cs' ws' z0 hcz
          unfold piccirilloD2Lo_PackEq_ConsumeZeros at hcz
          cases hp : piccirilloD2Lo_PackEq_PopCmd cs ws with
          | none => rw [hp] at hcz; cases hcz
          | some t =>
              rcases t with ⟨cmd, cs1, ws1⟩
              rw [hp] at hcz
              dsimp only at hcz
              rw [h_popCmd_sound cs ws cmd cs1 ws1 hp]
              cases hb : Nat.beq cmd 0 with
              | false => rw [hb] at hcz; cases hcz
              | true =>
                  rw [hb] at hcz
                  dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
                  rw [hb, ih cs1 ws1 cs' ws' z0 hcz]
                  rfl
    have h_entryLoop_snoc : ∀ (xs : List (ℕ × KhFrac)) (e : ℕ × KhFrac) (c0 c1 c2 : ℕ),
        khPackInRowsSimd32.packLoop.entryLoop xs c0 = some c1 →
        khPackInRowsSimd32.packLoop.entryLoop [e] c1 = some c2 →
        khPackInRowsSimd32.packLoop.entryLoop (xs ++ [e]) c0 = some c2 := by
      clear * - h_pingNat
      intro xs e
      induction xs with
      | nil =>
          intro c0 c1 c2 h0 h1
          dsimp only [List.nil_append, khPackInRowsSimd32.packLoop.entryLoop] at h0 ⊢
          rw [h_pingNat c0] at h0
          cases h0
          exact h1
      | cons x xs ih =>
          intro c0 c1 c2 h0 h1
          rcases x with ⟨xi, xpos, xcn, xcd⟩
          dsimp only [List.cons_append, khPackInRowsSimd32.packLoop.entryLoop] at h0 ⊢
          cases hok1 : (!Nat.beq xcn 0 && (Nat.beq xcd 1 || Nat.beq xcd 2)) with
          | false => rw [hok1] at h0; cases h0
          | true =>
              rw [hok1] at h0
              dsimp only at h0 ⊢
              cases hcd1 : Nat.beq xcd 1 <;>
              ( rw [hcd1] at h0
                dsimp only at h0 ⊢
                cases hok2 : Nat.ble _ 255 with
                | false => rw [hok2] at h0; cases h0
                | true =>
                    rw [hok2] at h0
                    dsimp only at h0 ⊢
                    rw [h_pingNat] at h0 ⊢
                    dsimp only at h0 ⊢
                    exact ih _ c1 c2 h0 h1 )
    have h_map_rev : ∀ (xs : List (ℕ × KhFrac)),
        (xs.map Prod.fst).reverse = xs.reverse.map Prod.fst := by
      clear * - h_rev_cons
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          dsimp only [List.map]
          rw [h_rev_cons, h_rev_cons, List.map_append]
          dsimp only [List.map]
          rw [ih]
    have h_fuseRow_sound : ∀ (k : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws : List ℕ)
        (acc : List (ℕ × KhFrac)) (z0 cur : ℕ)
        (vb' vw' : List ℕ) (vc' vs' : ℕ) (cs' ws' : List ℕ),
        piccirilloD2Lo_PackEq_FuseRowLoop k vb vw vc vs cs ws (acc.map Prod.fst) =
          some (vb', vw', vc', vs', cs', ws') →
        khPackInRowsSimd32.packLoop.entryLoop acc.reverse z0 = some cur →
        ∃ rList : List (ℕ × KhFrac), ∃ wRow : ℕ,
          khDecodeCompactRowEntries k (vb ++ piccirilloD2Lo_PackEq_VarintsSpec vw vc vs) acc =
            (rList, vb' ++ piccirilloD2Lo_PackEq_VarintsSpec vw' vc' vs') ∧
          RowPacksTo z0 rList wRow ∧
          piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) cur =
            wRow :: piccirilloD2Lo_PackEq_ExecCmdsFwd z0 (cs' ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws') z0 := by
      clear * - h_rNat h_rFrac h_pingNat h_rev_cons h_popVarint_sound h_popCmd_sound
        h_entryLoop_snoc h_map_rev
      intro k
      induction k with
      | zero =>
          intro vb vw vc vs cs ws acc z0 cur vb' vw' vc' vs' cs' ws' hfr hent_acc
          unfold piccirilloD2Lo_PackEq_FuseRowLoop at hfr
          cases hinc : khIsStrictIncBelow 1393 (sortNatListFast (acc.map Prod.fst).reverse) with
          | false => rw [hinc] at hfr; cases hfr
          | true =>
              rw [hinc] at hfr
              dsimp only at hfr
              cases hp : piccirilloD2Lo_PackEq_PopCmd cs ws with
              | none => rw [hp] at hfr; cases hfr
              | some tc =>
                  rcases tc with ⟨cmd, cs1, ws1⟩
                  rw [hp] at hfr
                  dsimp only at hfr
                  cases hb0 : Nat.beq cmd 0 with
                  | false => rw [hb0] at hfr; cases hfr
                  | true =>
                      rw [hb0] at hfr
                      cases hfr
                      rw [h_map_rev acc] at hinc
                      refine ⟨acc.reverse, cur, rfl, ⟨hinc, hent_acc⟩, ?_⟩
                      rw [h_popCmd_sound cs ws cmd cs' ws' hp]
                      dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
                      rw [hb0]
      | succ k ih =>
          intro vb vw vc vs cs ws acc z0 cur vb' vw' vc' vs' cs' ws' hfr hent_acc
          unfold piccirilloD2Lo_PackEq_FuseRowLoop at hfr
          cases hp1 : piccirilloD2Lo_PackEq_PopVarint vb vw vc vs with
          | none => rw [hp1] at hfr; cases hfr
          | some tv1 =>
              rcases tv1 with ⟨hdr, vb1, vw1, vc1, vs1⟩
              rw [hp1] at hfr
              dsimp only at hfr
              cases hpc : piccirilloD2Lo_PackEq_PopCmd cs ws with
              | none => rw [hpc] at hfr; cases hfr
              | some tc1 =>
                  rcases tc1 with ⟨cmd, cs1, ws1⟩
                  rw [hpc] at hfr
                  dsimp only at hfr
                  rw [h_popVarint_sound vb vw vc vs hdr vb1 vw1 vc1 vs1 hp1,
                      h_popCmd_sound cs ws cmd cs1 ws1 hpc]
                  dsimp only [khDecodeCompactRowEntries]
                  cases hb2 : Nat.beq (Nat.land hdr 2) 0 with
                  | true =>
                      rw [hb2] at hfr
                      dsimp only at hfr ⊢
                      cases hfc : piccirilloD2Lo_PackEq_FuseEntryCheck hdr none cmd with
                      | false => rw [hfc] at hfr; cases hfr
                      | true =>
                          rw [hfc, h_pingNat] at hfr
                          dsimp only at hfr
                          rw [h_rNat]
                          dsimp only
                          unfold piccirilloD2Lo_PackEq_FuseEntryCheck at hfc
                          dsimp only at hfc
                          obtain ⟨hnz_b, hf1⟩ := (Bool.and_eq_true _ _).mp hfc
                          obtain ⟨hcol_b, hf2⟩ := (Bool.and_eq_true _ _).mp hf1
                          obtain ⟨hmag_b, hpos_b⟩ := (Bool.and_eq_true _ _).mp hf2
                          have h_nz : Nat.beq cmd 0 = false := by
                            cases h : Nat.beq cmd 0
                            · rfl
                            · rw [h] at hnz_b; cases hnz_b
                          have h_col : Nat.sub (Nat.land cmd 2047) 1 = Nat.shiftRight hdr 2 :=
                            Nat.beq_eq.mp hcol_b
                          have h_mag : Nat.add (Nat.land (Nat.shiftRight cmd 12) 15) 1 = 2 :=
                            Nat.beq_eq.mp hmag_b
                          have h_pos : Nat.beq (Nat.land (Nat.shiftRight cmd 11) 1) 1 =
                              Nat.beq (Nat.land hdr 1) 1 := by
                            cases h1 : Nat.beq (Nat.land (Nat.shiftRight cmd 11) 1) 1 <;>
                            cases h2 : Nat.beq (Nat.land hdr 1) 1 <;>
                              first | rfl | (rw [h1, h2] at hpos_b; cases hpos_b)
                          let kf1 : KhFrac :=
                            match Nat.beq (Nat.land hdr 1) 1 with
                            | true => khFracOne
                            | false => khFracNegOne
                          let e1 : ℕ × KhFrac := (Nat.shiftRight hdr 2, kf1)
                          have hent_1 : khPackInRowsSimd32.packLoop.entryLoop [e1] cur =
                              some (piccirilloD2Lo_PackEq_StepNonzero cmd cur) := by
                            dsimp only [e1, kf1, piccirilloD2Lo_PackEq_StepNonzero]
                            rw [h_col, h_mag, h_pos]
                            clear hfc hf1 hf2 hmag_b hpos_b h_pos h_mag
                            cases hpos_v : Nat.beq (Nat.land hdr 1) 1
                            · dsimp only [khFracNegOne, khPackInRowsSimd32.packLoop.entryLoop]
                              rw [h_pingNat]
                              dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                              rw [h_pingNat]
                              rfl
                            · dsimp only [khFracOne, khPackInRowsSimd32.packLoop.entryLoop]
                              rw [h_pingNat]
                              dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                              rw [h_pingNat]
                              rfl
                          have hent_next : khPackInRowsSimd32.packLoop.entryLoop (e1 :: acc).reverse z0 =
                              some (piccirilloD2Lo_PackEq_StepNonzero cmd cur) := by
                            rw [h_rev_cons]
                            exact h_entryLoop_snoc acc.reverse e1 z0 cur _ hent_acc hent_1
                          obtain ⟨rList, wRow, hdec, hrp, hexec⟩ :=
                            ih vb1 vw1 vc1 vs1 cs1 ws1 (e1 :: acc) z0
                              (piccirilloD2Lo_PackEq_StepNonzero cmd cur)
                              vb' vw' vc' vs' cs' ws' hfr hent_next
                          refine ⟨rList, wRow, hdec, hrp, ?_⟩
                          dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
                          rw [h_nz]
                          exact hexec
                  | false =>
                      rw [hb2] at hfr
                      dsimp only at hfr ⊢
                      cases hp2 : piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 with
                      | none => rw [hp2] at hfr; cases hfr
                      | some tv2 =>
                          rcases tv2 with ⟨ex, vb2, vw2, vc2, vs2⟩
                          rw [hp2] at hfr
                          dsimp only at hfr
                          cases hfc : piccirilloD2Lo_PackEq_FuseEntryCheck hdr (some ex) cmd with
                          | false => rw [hfc] at hfr; cases hfr
                          | true =>
                              rw [hfc, h_pingNat] at hfr
                              dsimp only at hfr
                              rw [h_popVarint_sound vb1 vw1 vc1 vs1 ex vb2 vw2 vc2 vs2 hp2]
                              dsimp only
                              rw [h_rNat, h_rFrac]
                              dsimp only
                              unfold piccirilloD2Lo_PackEq_FuseEntryCheck at hfc
                              dsimp only at hfc
                              obtain ⟨hnz_b, hf1⟩ := (Bool.and_eq_true _ _).mp hfc
                              obtain ⟨hcn_b, hf2⟩ := (Bool.and_eq_true _ _).mp hf1
                              obtain ⟨hmag255_b, hf3⟩ := (Bool.and_eq_true _ _).mp hf2
                              obtain ⟨hcol_b, hf4⟩ := (Bool.and_eq_true _ _).mp hf3
                              obtain ⟨hmag_b, hpos_b⟩ := (Bool.and_eq_true _ _).mp hf4
                              have h_nz : Nat.beq cmd 0 = false := by
                                cases h : Nat.beq cmd 0
                                · rfl
                                · rw [h] at hnz_b; cases hnz_b
                              have h_col : Nat.sub (Nat.land cmd 2047) 1 = Nat.shiftRight hdr 2 :=
                                Nat.beq_eq.mp hcol_b
                              have h_mag : Nat.add (Nat.land (Nat.shiftRight cmd 12) 15) 1 =
                                  (match Nat.beq (Nat.land ex 1) 0 with
                                   | true => Nat.mul 2 (Nat.shiftRight ex 1)
                                   | false => Nat.shiftRight ex 1) :=
                                Nat.beq_eq.mp hmag_b
                              have h_pos : Nat.beq (Nat.land (Nat.shiftRight cmd 11) 1) 1 =
                                  Nat.beq (Nat.land hdr 1) 1 := by
                                cases h1 : Nat.beq (Nat.land (Nat.shiftRight cmd 11) 1) 1 <;>
                                cases h2 : Nat.beq (Nat.land hdr 1) 1 <;>
                                  first | rfl | (rw [h1, h2] at hpos_b; cases hpos_b)
                              let den2 : ℕ := match Nat.beq (Nat.land ex 1) 0 with | true => 1 | false => 2
                              let e2 : ℕ × KhFrac :=
                                (Nat.shiftRight hdr 2, (Nat.beq (Nat.land hdr 1) 1, Nat.shiftRight ex 1, den2))
                              have hent_2 : khPackInRowsSimd32.packLoop.entryLoop [e2] cur =
                                  some (piccirilloD2Lo_PackEq_StepNonzero cmd cur) := by
                                dsimp only [e2, den2, piccirilloD2Lo_PackEq_StepNonzero]
                                rw [h_col, h_mag, h_pos]
                                clear hfc hf1 hf2 hf3 hf4 hmag_b hpos_b h_pos h_mag
                                cases hcd : Nat.beq (Nat.land ex 1) 0
                                · rw [hcd] at hmag255_b
                                  dsimp only at hmag255_b
                                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                                  have hden_ok : ((!Nat.beq (Nat.shiftRight ex 1) 0) &&
                                      (Nat.beq 2 1 || Nat.beq 2 2)) = true := by
                                    rw [hcn_b]; rfl
                                  rw [hden_ok]
                                  dsimp only
                                  rw [hmag255_b]
                                  dsimp only
                                  rw [h_pingNat]
                                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                                  rw [h_pingNat]
                                  cases Nat.beq (Nat.land hdr 1) 1 <;> rfl
                                · rw [hcd] at hmag255_b
                                  dsimp only at hmag255_b
                                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                                  have hden_ok : ((!Nat.beq (Nat.shiftRight ex 1) 0) &&
                                      (Nat.beq 1 1 || Nat.beq 1 2)) = true := by
                                    rw [hcn_b]; rfl
                                  rw [hden_ok]
                                  dsimp only
                                  rw [hmag255_b]
                                  dsimp only
                                  rw [h_pingNat]
                                  dsimp only [khPackInRowsSimd32.packLoop.entryLoop]
                                  rw [h_pingNat]
                                  cases Nat.beq (Nat.land hdr 1) 1 <;> rfl
                              have hent_next : khPackInRowsSimd32.packLoop.entryLoop (e2 :: acc).reverse z0 =
                                  some (piccirilloD2Lo_PackEq_StepNonzero cmd cur) := by
                                rw [h_rev_cons]
                                exact h_entryLoop_snoc acc.reverse e2 z0 cur _ hent_acc hent_2
                              obtain ⟨rList, wRow, hdec, hrp, hexec⟩ :=
                                ih vb2 vw2 vc2 vs2 cs1 ws1 (e2 :: acc) z0
                                  (piccirilloD2Lo_PackEq_StepNonzero cmd cur)
                                  vb' vw' vc' vs' cs' ws' hfr hent_next
                              refine ⟨rList, wRow, hdec, hrp, ?_⟩
                              dsimp only [piccirilloD2Lo_PackEq_ExecCmdsFwd]
                              rw [h_nz]
                              exact hexec
    clear h_rFrac h_rev_cons h_popCmd_sound h_entryLoop_snoc h_map_rev
    intro cnt
    induction cnt with
    | zero =>
        intro prevTG z0 vb vw vc vs cs ws vec hls haft
        dsimp only
        unfold khDecodeCompactRowsVecLoop
        unfold piccirilloD2Lo_PackEq_LockstepLoop at hls
        obtain ⟨hprev_b, hcz_b⟩ := (Bool.and_eq_true _ _).mp hls
        have hprev_le : prevTG ≤ 7955 := Nat.ble_eq.mp hprev_b
        cases hcz : piccirilloD2Lo_PackEq_ConsumeZeros (Nat.sub 7968 prevTG) cs ws with
        | none => rw [hcz] at hcz_b; cases hcz_b
        | some remP =>
            rcases remP with ⟨csRem, wsRem⟩
            rw [hcz] at hcz_b
            dsimp only at hcz_b
            obtain ⟨hcs_emp, hws_emp⟩ := (Bool.and_eq_true _ _).mp hcz_b
            cases csRem with
            | cons _ _ => cases hcs_emp
            | nil =>
                cases wsRem with
                | cons _ _ => cases hws_emp
                | nil =>
                    have hrem : piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                        (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0 =
                        List.replicate (7968 - prevTG) z0 := by
                      have hc := h_consumeZeros_sound (Nat.sub 7968 prevTG) cs ws [] [] z0 hcz
                      dsimp only [List.nil_append, piccirilloD2Lo_PackEq_UnpackWordsSpec,
                                  piccirilloD2Lo_PackEq_ExecCmdsFwd] at hc
                      rw [List.append_nil] at hc
                      exact hc
                    rw [hrem]
                    refine ⟨fun _ _ => rfl, ⟨hprev_le, List.length_replicate⟩,
                            fun k _ => h_replicate_getD z0 (7968 - prevTG) k,
                            fun idx hge hlt => ?_⟩
                    rw [haft idx hge hlt, h_replicate_getD z0 (7968 - prevTG) (idx - prevTG)]
                    exact h_emptyPacks z0
    | succ cnt ih =>
        intro prevTG z0 vb vw vc vs cs ws vec hls haft
        dsimp only
        unfold piccirilloD2Lo_PackEq_LockstepLoop at hls
        cases hp1 : piccirilloD2Lo_PackEq_PopVarint vb vw vc vs with
        | none => rw [hp1] at hls; cases hls
        | some tv1 =>
            rcases tv1 with ⟨dTG, vb1, vw1, vc1, vs1⟩
            rw [hp1] at hls
            dsimp only at hls
            cases hp2 : piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 with
            | none => rw [hp2] at hls; cases hls
            | some tv2 =>
                rcases tv2 with ⟨rLen, vb2, vw2, vc2, vs2⟩
                rw [hp2] at hls
                dsimp only at hls
                obtain ⟨htG_b, hbody1⟩ := (Bool.and_eq_true _ _).mp hls
                let tG : ℕ := Nat.add prevTG dTG
                have htG_le : prevTG + dTG + 1 ≤ 7955 := by
                  simpa only [Nat.add_eq] using Nat.ble_eq.mp htG_b
                have htG_65536 : tG < 65536 := by change prevTG + dTG < 65536; omega
                cases hcz : piccirilloD2Lo_PackEq_ConsumeZeros dTG cs ws with
                | none => rw [hcz] at hbody1; cases hbody1
                | some tc1 =>
                    rcases tc1 with ⟨cs1, ws1⟩
                    rw [hcz] at hbody1
                    dsimp only at hbody1
                    cases hfr : piccirilloD2Lo_PackEq_FuseRowLoop rLen vb2 vw2 vc2 vs2 cs1 ws1 [] with
                    | none => rw [hfr] at hbody1; cases hbody1
                    | some tfr =>
                        rcases tfr with ⟨vb3, vw3, vc3, vs3, cs2, ws2⟩
                        rw [hfr] at hbody1
                        dsimp only at hbody1
                        have hrem1 := h_consumeZeros_sound dTG cs ws cs1 ws1 z0 hcz
                        obtain ⟨rList, wRow, hdec_true, hrp_tG, hrem2⟩ :=
                          h_fuseRow_sound rLen vb2 vw2 vc2 vs2 cs1 ws1 [] z0 z0
                            vb3 vw3 vc3 vs3 cs2 ws2 hfr (h_emptyPacks z0).2
                        have hrem_split :
                            piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                              (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0 =
                            List.replicate dTG z0 ++
                              (wRow :: piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                                (cs2 ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws2) z0) := by
                          rw [hrem1, hrem2]
                        rw [h_popVarint_sound vb vw vc vs dTG vb1 vw1 vc1 vs1 hp1,
                            h_popVarint_sound vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 hp2]
                        unfold khDecodeCompactRowsVecLoop
                        change
                          (let finalVec :=
                             match khDecodeCompactRowEntries rLen
                                     (vb2 ++ piccirilloD2Lo_PackEq_VarintsSpec vw2 vc2 vs2) [] with
                             | (rL, r') =>
                                 let rfR := khReifyList (khReifyPair khReifyNat khReifyFrac)
                                 match khVec65536SetOpt rfR vec tG rL, khReifyNat (Nat.add tG 1) with
                                 | some vec', some nextTG => khDecodeCompactRowsVecLoop cnt nextTG r' vec'
                                 | _, _ => vec
                           (∀ idx < prevTG, khVec65536Get finalVec idx = khVec65536Get vec idx) ∧
                           (prevTG ≤ 7955 ∧
                             (piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                               (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0).length = 7968 - prevTG) ∧
                           (∀ k, 7955 - prevTG ≤ k →
                             (piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                               (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0).getD k z0 = z0) ∧
                           (∀ idx, prevTG ≤ idx → idx < 7955 →
                             RowPacksTo z0 (khVec65536Get finalVec idx)
                               ((piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                                 (cs ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws) z0).getD (idx - prevTG) z0)))
                        rw [hdec_true]
                        dsimp only
                        obtain ⟨vec', hvec'⟩ :=
                          h_v65536Set_some (khReifyList (khReifyPair khReifyNat khReifyFrac)) vec tG rList
                        rw [hvec', h_rNat (Nat.add tG 1)]
                        dsimp only
                        have hget_vec' :=
                          h_vec65536Set (khReifyList (khReifyPair khReifyNat khReifyFrac))
                            h_rfR_id vec vec' tG rList htG_65536 hvec'
                        have haft' : ∀ j, Nat.add tG 1 ≤ j → j < 7955 → khVec65536Get vec' j = [] := by
                          intro j hj_ge hj_lt
                          have hj_ge' : prevTG + dTG + 1 ≤ j := by
                            simpa only [tG, Nat.add_eq] using hj_ge
                          have hj_ne : j ≠ tG := by change j ≠ prevTG + dTG; omega
                          rw [hget_vec' j (by omega)]
                          simp only [hj_ne, ↓reduceIte]
                          exact haft j (by omega) hj_lt
                        obtain ⟨hp_lo, ⟨_, hp2_len⟩, hp3, hp4⟩ :=
                          ih (Nat.add tG 1) z0 vb3 vw3 vc3 vs3 cs2 ws2 vec' hbody1 haft'
                        have hp2_len' :
                            (piccirilloD2Lo_PackEq_ExecCmdsFwd z0
                              (cs2 ++ piccirilloD2Lo_PackEq_UnpackWordsSpec ws2) z0).length =
                            7968 - (prevTG + dTG + 1) := by
                          simpa only [tG, Nat.add_eq] using hp2_len
                        refine ⟨?_, ⟨by omega, ?_⟩, ?_, ?_⟩
                        · intro idx hidx
                          have hlt_next : idx < Nat.add tG 1 := by
                            change idx < prevTG + dTG + 1; omega
                          have hne : idx ≠ tG := by change idx ≠ prevTG + dTG; omega
                          rw [hp_lo idx hlt_next, hget_vec' idx (by omega)]
                          simp only [hne, ↓reduceIte]
                        · rw [hrem_split, List.length_append, List.length_replicate, List.length_cons, hp2_len']
                          omega
                        · intro k hk
                          rw [hrem_split, h_rep_cons_getD]
                          have hnlt : ¬ (k < dTG) := by omega
                          have hne : k ≠ dTG := by omega
                          simp only [hnlt, hne, ↓reduceIte]
                          exact hp3 (k - (dTG + 1)) (by change 7955 - (prevTG + dTG + 1) ≤ k - (dTG + 1); omega)
                        · intro idx hge hlt
                          rw [hrem_split, h_rep_cons_getD]
                          by_cases hk_lt : idx - prevTG < dTG
                          · simp only [hk_lt, ↓reduceIte]
                            have hlt_next : idx < Nat.add tG 1 := by
                              change idx < prevTG + dTG + 1; omega
                            have hne : idx ≠ tG := by change idx ≠ prevTG + dTG; omega
                            rw [hp_lo idx hlt_next, hget_vec' idx (by omega)]
                            simp only [hne, ↓reduceIte]
                            rw [haft idx hge hlt]
                            exact h_emptyPacks z0
                          · by_cases hk_eq : idx - prevTG = dTG
                            · have hidx_eq : idx = prevTG + dTG := by omega
                              simp only [hk_lt, ↓reduceIte]
                              simp only [hk_eq, ↓reduceIte]
                              have hlt_next : idx < Nat.add tG 1 := by
                                change idx < prevTG + dTG + 1; omega
                              have hidx_tG : idx = tG := hidx_eq
                              rw [hp_lo idx hlt_next, hget_vec' idx (by omega)]
                              simp only [hidx_tG, ↓reduceIte]
                              exact hrp_tG
                            · simp only [hk_lt, hk_eq, ↓reduceIte]
                              have hge_next : Nat.add tG 1 ≤ idx := by
                                change prevTG + dTG + 1 ≤ idx; omega
                              have hsub_eq : (idx - prevTG) - (dTG + 1) = idx - Nat.add tG 1 := by
                                change (idx - prevTG) - (dTG + 1) = idx - (prevTG + dTG + 1); omega
                              rw [hsub_eq]
                              exact hp4 idx hge_next hlt
  clear h_rFrac h_rfR_id h_rev_cons h_popCmd_sound h_getD_nil h_getD_zero h_getD_succ

  have h_packLoop_spec : ∀ (rem j z0 : ℕ)
      (inVec : KhVec65536 (List (ℕ × KhFrac))) (fastVec curVec : KhVec65536 ℕ),
      j + rem = 7955 →
      (∀ r < 7955, RowPacksTo z0 (khVec65536Get inVec r) (khVec65536Get fastVec r)) →
      (∀ idx < j, khVec65536Get curVec idx = khVec65536Get fastVec idx) →
      (∀ idx, j ≤ idx → idx < 65536 → khVec65536Get curVec idx = z0) →
      ∃ outVec : KhVec65536 ℕ,
        khPackInRowsSimd32.packLoop 1393 z0 j
          ((piccirilloD2Lo_PackEq_RangeFrom j rem).map (khVec65536Get inVec)) curVec = some outVec ∧
        (∀ idx < 7955, khVec65536Get outVec idx = khVec65536Get fastVec idx) ∧
        (∀ idx, 7955 ≤ idx → idx < 65536 → khVec65536Get outVec idx = z0) := by
    clear * - h_rNat h_pingNat h_vec65536Set h_v65536Set_some
    intro rem
    induction rem with
    | zero =>
        intro j z0 inVec fastVec curVec hj _ hlo hhi
        have hj_eq : j = 7955 := by omega
        subst hj_eq
        refine ⟨curVec, ?_, hlo, hhi⟩
        dsimp only [piccirilloD2Lo_PackEq_RangeFrom, List.map, khPackInRowsSimd32.packLoop]
    | succ k ih =>
        intro j z0 inVec fastVec curVec hj hrp hlo hhi
        have hj_7955 : j < 7955 := by omega
        have hj_65536 : j < 65536 := by omega
        obtain ⟨hinc_j, hent_j⟩ := hrp j hj_7955
        obtain ⟨curVec', hset_j⟩ :=
          h_v65536Set_some khPingBigNat curVec j (khVec65536Get fastVec j)
        have hget_cur' :=
          h_vec65536Set khPingBigNat h_pingNat curVec curVec' j (khVec65536Get fastVec j)
            hj_65536 hset_j
        obtain ⟨outVec, hout, hout_lo, hout_hi⟩ :=
          ih (Nat.add j 1) z0 inVec fastVec curVec'
            (by change (j + 1) + k = 7955; omega) hrp
            (fun idx hidx => by
              have hidx_65536 : idx < 65536 := by change idx < j + 1 at hidx; omega
              rw [hget_cur' idx hidx_65536]
              by_cases heq : idx = j
              · subst heq; simp only [↓reduceIte]
              · simp only [heq, ↓reduceIte]
                exact hlo idx (by change idx < j + 1 at hidx; omega))
            (fun idx hge hlt => by
              have hne : idx ≠ j := by change j + 1 ≤ idx at hge; omega
              rw [hget_cur' idx hlt]
              simp only [hne, ↓reduceIte]
              exact hhi idx (by change j + 1 ≤ idx at hge; omega) hlt)
        refine ⟨outVec, ?_, hout_lo, hout_hi⟩
        dsimp only [piccirilloD2Lo_PackEq_RangeFrom, List.map, khPackInRowsSimd32.packLoop]
        rw [hinc_j]
        dsimp only
        rw [hent_j]
        dsimp only
        rw [hset_j, h_rNat (Nat.add j 1)]
        exact hout
  clear h_rNat h_pingNat h_vec65536Set h_v65536Set_some

  have hPackUnfold : ∀ (inRows : List (List (ℕ × KhFrac))),
      inRows.length = 7955 →
      khPackInRowsSimd32 1393 7955 inRows =
        (match khPackInRowsSimd32.packLoop 1393 (khZeroRow32 1393) 0 inRows
                 (khVec65536Const (khZeroRow32 1393)) with
         | none => none
         | some inVec => some (khZeroRow32 1393, inVec)) := by
    clear * -
    intro inRows hlen
    unfold khPackInRowsSimd32
    have hb0 : Nat.ble 1393 16384 = true := by decide
    have hb1 : Nat.ble 7955 65536 = true := by decide
    have hb2 : Nat.beq inRows.length 7955 = true := Nat.beq_eq.mpr hlen
    rw [hb0, hb1, hb2]
    rfl

  have hFast_def : piccirilloD2Lo_FastPack71 =
      piccirilloD2Lo_PackEq_BuildAbstract
        piccirilloD2Lo_ZeroRow1393
        (khVec16Const piccirilloD2Lo_ZeroRow1393)
        (khVec256Const piccirilloD2Lo_ZeroRow1393)
        (khVec4096Const piccirilloD2Lo_ZeroRow1393)
        (khVec65536Const piccirilloD2Lo_ZeroRow1393)
        (piccirilloD2Lo_DecodeWordsLoop piccirilloD2Lo_ZeroRow1393
          piccirilloD2Lo_FastInWords piccirilloD2Lo_ZeroRow1393 []) := by
    clear * -
    delta piccirilloD2Lo_FastPack71 piccirilloD2Lo_PackEq_BuildAbstract piccirilloD2Lo_PackEq_WrapMatch
    dsimp (config := { iota := false }) only

  have h_cert_gen : ∀ (zA zB : ℕ) (vWords fWords : List ℕ),
      piccirilloD2Lo_PackEq_SliceCertGen zA zB vWords fWords 5200 none false = true →
      piccirilloD2Lo_PackEq_SliceCertGen zA zB vWords fWords 2600 (some 5199) false = true →
      piccirilloD2Lo_PackEq_SliceCertGen zA zB vWords fWords 0 (some 2599) true = true →
      piccirilloD2Lo_PackEq_AllCertGen zA zB vWords fWords = true := by
    clear * -
    have h_fuse_skip : ∀ (k : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws accCols : List ℕ)
        (out : List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ),
        piccirilloD2Lo_PackEq_FuseRowLoop k vb vw vc vs cs ws accCols = some out →
        piccirilloD2Lo_PackEq_SkipRowLoop k vb vw vc vs cs ws = some out := by
      intro k
      induction k with
      | zero =>
          intro vb vw vc vs cs ws accCols out hfr
          unfold piccirilloD2Lo_PackEq_FuseRowLoop at hfr
          unfold piccirilloD2Lo_PackEq_SkipRowLoop
          cases hinc : khIsStrictIncBelow 1393 (sortNatListFast accCols.reverse) with
          | false => rw [hinc] at hfr; cases hfr
          | true => rw [hinc] at hfr; exact hfr
      | succ k ih =>
          intro vb vw vc vs cs ws accCols out hfr
          unfold piccirilloD2Lo_PackEq_FuseRowLoop at hfr
          unfold piccirilloD2Lo_PackEq_SkipRowLoop
          cases hp1 : piccirilloD2Lo_PackEq_PopVarint vb vw vc vs with
          | none => rw [hp1] at hfr; cases hfr
          | some tv1 =>
              rcases tv1 with ⟨hdr, vb1, vw1, vc1, vs1⟩
              rw [hp1] at hfr
              dsimp only at hfr ⊢
              cases hpc : piccirilloD2Lo_PackEq_PopCmd cs ws with
              | none => rw [hpc] at hfr; cases hfr
              | some tc1 =>
                  rcases tc1 with ⟨cmd, cs1, ws1⟩
                  rw [hpc] at hfr
                  dsimp only at hfr ⊢
                  cases hb2 : Nat.beq (Nat.land hdr 2) 0 with
                  | true =>
                      rw [hb2] at hfr
                      dsimp only at hfr ⊢
                      cases hfc : piccirilloD2Lo_PackEq_FuseEntryCheck hdr none cmd with
                      | false => rw [hfc] at hfr; cases hfr
                      | true =>
                          rw [hfc] at hfr
                          dsimp only at hfr
                          cases hpg : khPingBigNat (Nat.shiftRight hdr 2) <;>
                            (rw [hpg] at hfr; exact ih _ _ _ _ _ _ _ _ hfr)
                  | false =>
                      rw [hb2] at hfr
                      dsimp only at hfr ⊢
                      cases hp2 : piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 with
                      | none => rw [hp2] at hfr; cases hfr
                      | some tv2 =>
                          rcases tv2 with ⟨ex, vb2, vw2, vc2, vs2⟩
                          rw [hp2] at hfr
                          dsimp only at hfr ⊢
                          cases hfc : piccirilloD2Lo_PackEq_FuseEntryCheck hdr (some ex) cmd with
                          | false => rw [hfc] at hfr; cases hfr
                          | true =>
                              rw [hfc] at hfr
                              dsimp only at hfr
                              cases hpg : khPingBigNat (Nat.shiftRight hdr 2) <;>
                                (rw [hpg] at hfr; exact ih _ _ _ _ _ _ _ _ hfr)
    have h_extract : ∀ (lo : ℕ) (hiOpt : Option ℕ) (wt : Bool)
        (cnt prevTG : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws : List ℕ),
        piccirilloD2Lo_PackEq_InBand lo hiOpt cnt = true →
        piccirilloD2Lo_PackEq_LockstepSlice lo hiOpt wt (cnt + 1) prevTG vb vw vc vs cs ws = true →
        ∃ dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2,
          piccirilloD2Lo_PackEq_PopVarint vb vw vc vs = some (dTG, vb1, vw1, vc1, vs1) ∧
          piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 = some (rLen, vb2, vw2, vc2, vs2) ∧
          piccirilloD2Lo_PackEq_ConsumeZeros dTG cs ws = some (cs1, ws1) ∧
          Nat.ble (Nat.add (Nat.add prevTG dTG) 1) 7955 = true ∧
          piccirilloD2Lo_PackEq_FuseRowLoop rLen vb2 vw2 vc2 vs2 cs1 ws1 [] =
            some (vb3, vw3, vc3, vs3, cs2, ws2) := by
      intro lo hiOpt wt cnt prevTG vb vw vc vs cs ws hib hs
      unfold piccirilloD2Lo_PackEq_LockstepSlice at hs
      cases hp1 : piccirilloD2Lo_PackEq_PopVarint vb vw vc vs with
      | none => rw [hp1] at hs; cases hs
      | some tv1 =>
          rcases tv1 with ⟨dTG, vb1, vw1, vc1, vs1⟩
          rw [hp1] at hs; dsimp only at hs
          cases hp2 : piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 with
          | none => rw [hp2] at hs; cases hs
          | some tv2 =>
              rcases tv2 with ⟨rLen, vb2, vw2, vc2, vs2⟩
              rw [hp2] at hs; dsimp only at hs
              cases hcz : piccirilloD2Lo_PackEq_ConsumeZeros dTG cs ws with
              | none => rw [hcz] at hs; cases hs
              | some tc1 =>
                  rcases tc1 with ⟨cs1, ws1⟩
                  rw [hcz] at hs; dsimp only at hs
                  rw [hib] at hs; dsimp only at hs
                  obtain ⟨htG_b, hrest⟩ := (Bool.and_eq_true _ _).mp hs
                  cases hfr : piccirilloD2Lo_PackEq_FuseRowLoop rLen vb2 vw2 vc2 vs2 cs1 ws1 [] with
                  | none => rw [hfr] at hrest; cases hrest
                  | some tfr =>
                      rcases tfr with ⟨vb3, vw3, vc3, vs3, cs2, ws2⟩
                      exact ⟨dTG, vb1, vw1, vc1, vs1, rLen, vb2, vw2, vc2, vs2, cs1, ws1,
                             vb3, vw3, vc3, vs3, cs2, ws2, rfl, hp2, hcz, htG_b, hfr⟩
    have h_advance : ∀ (lo : ℕ) (hiOpt : Option ℕ) (wt : Bool)
        (cnt prevTG : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws : List ℕ)
        (dTG : ℕ) (vb1 vw1 : List ℕ) (vc1 vs1 rLen : ℕ) (vb2 vw2 : List ℕ) (vc2 vs2 : ℕ)
        (cs1 ws1 vb3 vw3 : List ℕ) (vc3 vs3 : ℕ) (cs2 ws2 : List ℕ),
        piccirilloD2Lo_PackEq_PopVarint vb vw vc vs = some (dTG, vb1, vw1, vc1, vs1) →
        piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 = some (rLen, vb2, vw2, vc2, vs2) →
        piccirilloD2Lo_PackEq_ConsumeZeros dTG cs ws = some (cs1, ws1) →
        piccirilloD2Lo_PackEq_FuseRowLoop rLen vb2 vw2 vc2 vs2 cs1 ws1 [] =
          some (vb3, vw3, vc3, vs3, cs2, ws2) →
        piccirilloD2Lo_PackEq_LockstepSlice lo hiOpt wt (cnt + 1) prevTG vb vw vc vs cs ws = true →
        piccirilloD2Lo_PackEq_LockstepSlice lo hiOpt wt cnt (Nat.add (Nat.add prevTG dTG) 1)
          vb3 vw3 vc3 vs3 cs2 ws2 = true := by
      intro lo hiOpt wt cnt prevTG vb vw vc vs cs ws
        dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2
        hp1 hp2 hcz hfr hs
      have hskip := h_fuse_skip rLen vb2 vw2 vc2 vs2 cs1 ws1 [] _ hfr
      unfold piccirilloD2Lo_PackEq_LockstepSlice at hs
      rw [hp1] at hs; dsimp only at hs
      rw [hp2] at hs; dsimp only at hs
      rw [hcz] at hs; dsimp only at hs
      cases hib : piccirilloD2Lo_PackEq_InBand lo hiOpt cnt with
      | false =>
          rw [hib] at hs; dsimp only at hs
          rw [hskip] at hs
          exact hs
      | true =>
          rw [hib] at hs; dsimp only at hs
          obtain ⟨_, hrest⟩ := (Bool.and_eq_true _ _).mp hs
          rw [hfr] at hrest
          exact hrest
    have h_cover : ∀ cnt : ℕ,
        piccirilloD2Lo_PackEq_InBand 5200 none cnt = true ∨
        piccirilloD2Lo_PackEq_InBand 2600 (some 5199) cnt = true ∨
        piccirilloD2Lo_PackEq_InBand 0 (some 2599) cnt = true := by
      intro cnt
      by_cases h1 : cnt ≤ 2599
      · right; right
        unfold piccirilloD2Lo_PackEq_InBand; dsimp only
        rw [Nat.ble_eq.mpr (Nat.zero_le cnt), Nat.ble_eq.mpr h1]
        rfl
      · by_cases h2 : cnt ≤ 5199
        · right; left
          unfold piccirilloD2Lo_PackEq_InBand; dsimp only
          have hge : 2600 ≤ cnt := by omega
          rw [Nat.ble_eq.mpr hge, Nat.ble_eq.mpr h2]
          rfl
        · left
          unfold piccirilloD2Lo_PackEq_InBand; dsimp only
          have hge : 5200 ≤ cnt := by omega
          rw [Nat.ble_eq.mpr hge]
          rfl
    have h_merge : ∀ (cnt prevTG : ℕ) (vb vw : List ℕ) (vc vs : ℕ) (cs ws : List ℕ),
        piccirilloD2Lo_PackEq_LockstepSlice 5200 none false cnt prevTG vb vw vc vs cs ws = true →
        piccirilloD2Lo_PackEq_LockstepSlice 2600 (some 5199) false cnt prevTG vb vw vc vs cs ws = true →
        piccirilloD2Lo_PackEq_LockstepSlice 0 (some 2599) true cnt prevTG vb vw vc vs cs ws = true →
        piccirilloD2Lo_PackEq_LockstepLoop cnt prevTG vb vw vc vs cs ws = true := by
      intro cnt
      induction cnt with
      | zero =>
          intro prevTG vb vw vc vs cs ws _ _ hs2
          exact hs2
      | succ cnt ih =>
          intro prevTG vb vw vc vs cs ws hs0 hs1 hs2
          have hex : ∃ dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2,
              piccirilloD2Lo_PackEq_PopVarint vb vw vc vs = some (dTG, vb1, vw1, vc1, vs1) ∧
              piccirilloD2Lo_PackEq_PopVarint vb1 vw1 vc1 vs1 = some (rLen, vb2, vw2, vc2, vs2) ∧
              piccirilloD2Lo_PackEq_ConsumeZeros dTG cs ws = some (cs1, ws1) ∧
              Nat.ble (Nat.add (Nat.add prevTG dTG) 1) 7955 = true ∧
              piccirilloD2Lo_PackEq_FuseRowLoop rLen vb2 vw2 vc2 vs2 cs1 ws1 [] =
                some (vb3, vw3, vc3, vs3, cs2, ws2) := by
            rcases h_cover cnt with hb0 | hb1 | hb2
            · exact h_extract 5200 none false cnt prevTG vb vw vc vs cs ws hb0 hs0
            · exact h_extract 2600 (some 5199) false cnt prevTG vb vw vc vs cs ws hb1 hs1
            · exact h_extract 0 (some 2599) true cnt prevTG vb vw vc vs cs ws hb2 hs2
          obtain ⟨dTG, vb1, vw1, vc1, vs1, rLen, vb2, vw2, vc2, vs2, cs1, ws1,
                  vb3, vw3, vc3, vs3, cs2, ws2, hp1, hp2, hcz, htG_b, hfr⟩ := hex
          have hs0' := h_advance 5200 none false cnt prevTG vb vw vc vs cs ws
            dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2
            hp1 hp2 hcz hfr hs0
          have hs1' := h_advance 2600 (some 5199) false cnt prevTG vb vw vc vs cs ws
            dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2
            hp1 hp2 hcz hfr hs1
          have hs2' := h_advance 0 (some 2599) true cnt prevTG vb vw vc vs cs ws
            dTG vb1 vw1 vc1 vs1 rLen vb2 vw2 vc2 vs2 cs1 ws1 vb3 vw3 vc3 vs3 cs2 ws2
            hp1 hp2 hcz hfr hs2
          have hnext := ih (Nat.add (Nat.add prevTG dTG) 1) vb3 vw3 vc3 vs3 cs2 ws2 hs0' hs1' hs2'
          unfold piccirilloD2Lo_PackEq_LockstepLoop
          rw [hp1]; dsimp only
          rw [hp2]; dsimp only
          rw [htG_b, Bool.true_and, hcz]; dsimp only
          rw [hfr]; exact hnext
    intro zA zB vWords fWords hS0 hS1 hS2
    unfold piccirilloD2Lo_PackEq_SliceCertGen at hS0 hS1 hS2
    unfold piccirilloD2Lo_PackEq_AllCertGen
    dsimp only at hS0 hS1 hS2
    obtain ⟨hz_b, hS2_pop⟩ := (Bool.and_eq_true _ _).mp hS2
    rw [hz_b, Bool.true_and]
    cases hp0 : piccirilloD2Lo_PackEq_PopVarint [] vWords 0 0 with
    | none => rw [hp0] at hS2_pop; cases hS2_pop
    | some tv0 =>
        rcases tv0 with ⟨nRows, vb0, vw0, vc0, vs0⟩
        rw [hp0] at hS0 hS1 hS2_pop
        dsimp only at hS0 hS1 hS2_pop ⊢
        exact h_merge nRows 0 vb0 vw0 vc0 vs0 [] fWords hS0 hS1 hS2_pop

  have h_finish_abstract : ∀ (zFast : ℕ) (vWords fWords : List ℕ),
      piccirilloD2Lo_PackEq_AllCertGen zFast (khZeroRow32 1393) vWords fWords = true →
      piccirilloD2Lo_PackEq_BuildAbstract zFast
        (khVec16Const zFast) (khVec256Const zFast)
        (khVec4096Const zFast) (khVec65536Const zFast)
        (piccirilloD2Lo_DecodeWordsLoop zFast fWords zFast []) =
      khPackInRowsSimd32 1393 7955
        ((khRangeOffset 0 7955).map (khVec65536Get (khDecodeCompactVec vWords))) := by
    intro zFast vWords fWords hCert
    unfold piccirilloD2Lo_PackEq_AllCertGen at hCert
    obtain ⟨hz_b, hPop0⟩ := (Bool.and_eq_true _ _).mp hCert
    rw [h_range0_7955]
    have hInRows_len :
        ((piccirilloD2Lo_PackEq_RangeFrom 0 7955).map
          (khVec65536Get (khDecodeCompactVec vWords))).length = 7955 := by
      rw [List.length_map, h_rf_len 7955 0]
    rw [hPackUnfold _ hInRows_len]
    generalize khZeroRow32 1393 = z0 at hz_b ⊢
    have hz_eq : zFast = z0 := Nat.beq_eq.mp hz_b
    subst hz_eq
    cases hp0 : piccirilloD2Lo_PackEq_PopVarint [] vWords 0 0 with
    | none => rw [hp0] at hPop0; cases hPop0
    | some tv0 =>
        rcases tv0 with ⟨nRows, vb0, vw0, vc0, vs0⟩
        rw [hp0] at hPop0
        dsimp only at hPop0
        have hInVec_eq : khDecodeCompactVec vWords =
            khDecodeCompactRowsVecLoop nRows 0
              (vb0 ++ piccirilloD2Lo_PackEq_VarintsSpec vw0 vc0 vs0) (khVec65536Const []) := by
          unfold khDecodeCompactVec
          have hv0 := h_popVarint_sound [] vWords 0 0 nRows vb0 vw0 vc0 vs0 hp0
          dsimp only [List.nil_append] at hv0
          rw [h_varintsWords_eq, hv0]
        have hEmpty_get : ∀ idx : ℕ,
            khVec65536Get (khVec65536Const ([] : List (ℕ × KhFrac))) idx = [] :=
          h_v65536_const []
        generalize khVec65536Const ([] : List (ℕ × KhFrac)) = vEmpty at hInVec_eq hEmpty_get
        obtain ⟨_, ⟨_, hRows_len_exec⟩, hRows_tail_exec, hRows_packs_exec⟩ :=
          h_lockstep_sound nRows 0 zFast vb0 vw0 vc0 vs0 [] fWords
            vEmpty hPop0 (fun idx _ _ => hEmpty_get idx)
        dsimp only [List.nil_append] at hRows_len_exec hRows_tail_exec hRows_packs_exec
        have hRows_eq := h_decodeWords_top zFast fWords
        have hRows_len : (piccirilloD2Lo_DecodeWordsLoop zFast fWords zFast []).length ≤ 7968 := by
          rw [hRows_eq, hRows_len_exec]
        obtain ⟨fastVec, hBuild, hFastGet⟩ :=
          h_buildAbstract_spec zFast (piccirilloD2Lo_DecodeWordsLoop zFast fWords zFast []) hRows_len
        rw [hBuild]
        have hRowsPacks : ∀ idx < 7955,
            RowPacksTo zFast (khVec65536Get (khDecodeCompactVec vWords) idx) (khVec65536Get fastVec idx) := by
          intro idx hlt
          rw [hInVec_eq, hFastGet idx (by omega), hRows_eq]
          have hidx0 : idx - 0 = idx := Nat.sub_zero idx
          simpa only [hidx0] using hRows_packs_exec idx (Nat.zero_le idx) hlt
        have hvInit_get : ∀ idx : ℕ, khVec65536Get (khVec65536Const zFast) idx = zFast :=
          h_v65536_const zFast
        generalize khVec65536Const zFast = vInit at hvInit_get ⊢
        obtain ⟨outVec, hpl_out, hout_lo, hout_hi⟩ :=
          h_packLoop_spec 7955 0 zFast (khDecodeCompactVec vWords) fastVec vInit (by omega) hRowsPacks
            (fun idx hlt => by omega)
            (fun idx _ _ => hvInit_get idx)
        rw [hpl_out]
        have hVec_eq : fastVec = outVec := by
          apply h_v65536_ext
          intro idx hlt
          by_cases h7955 : idx < 7955
          · exact (hout_lo idx h7955).symm
          · have hge : 7955 ≤ idx := by omega
            rw [hout_hi idx hge hlt, hFastGet idx hlt, hRows_eq]
            exact hRows_tail_exec idx (by omega)
        rw [hVec_eq]

  rw [hFast_def]
  delta piccirilloE71InRows
  delta piccirilloE71InVec
  exact h_finish_abstract piccirilloD2Lo_ZeroRow1393
    piccirilloE71DInCompactWords piccirilloD2Lo_FastInWords
    (h_cert_gen piccirilloD2Lo_ZeroRow1393 (khZeroRow32 1393)
      piccirilloE71DInCompactWords piccirilloD2Lo_FastInWords
      piccirillo_d2_lo_pack_slice0
      piccirillo_d2_lo_pack_slice1
      piccirillo_d2_lo_pack_slice2)

