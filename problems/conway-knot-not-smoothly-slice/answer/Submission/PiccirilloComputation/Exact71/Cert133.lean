import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert053
import Submission.PiccirilloComputation.Exact71.Cert128

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact71_gf3_out (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut) :
    khCheckGf3SubmatFullRank 7955 27377 piccirilloL71.evalOutRows piccirilloPiv71OutWords = some 6653 :=
by
  have h_pushNones_prop :
      ∀ {α : Type} (Q : Option α → Prop) (d : ℕ) (acc : List (Option α)),
        Q none → (∀ s ∈ acc, Q s) → ∀ s ∈ piccirilloGf3P71_PushNones d acc, Q s := by
    intro α Q d
    induction d with
    | zero =>
        intro acc _ hacc s hs
        exact hacc s hs
    | succ d ih =>
        intro acc hnone hacc s hs
        unfold piccirilloGf3P71_PushNones at hs
        apply ih (none :: acc) hnone _ s hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hnone
        · exact hacc x hmem
  have h_spread_prop :
      ∀ (ps : List (ℕ × List (ℕ × KhFrac))) (cur : ℕ)
        (acc : List (Option (ℕ × List (ℕ × KhFrac))))
        (P : ℕ × List (ℕ × KhFrac) → Prop),
        (∀ s ∈ acc, ∀ kr, s = some kr → P kr) →
        (∀ kr ∈ ps, P kr) →
        ∀ s ∈ piccirilloGf3P71_SpreadPairsAux cur ps acc, ∀ kr, s = some kr → P kr := by
    intro ps
    induction ps with
    | nil =>
        intro cur acc P hacc _ s hs kr hkr
        unfold piccirilloGf3P71_SpreadPairsAux at hs
        exact hacc s (List.mem_reverse.mp hs) kr hkr
    | cons p rest ih =>
        rcases p with ⟨tG, r⟩
        intro cur acc P hacc hps s hs kr hkr
        unfold piccirilloGf3P71_SpreadPairsAux at hs
        dsimp only at hs
        apply ih (Nat.add tG 1)
          (some (tG, r) :: piccirilloGf3P71_PushNones (Nat.sub tG cur) acc) P _ _ s hs kr hkr
        · intro x hx kr' hkr'
          rcases List.mem_cons.mp hx with rfl | hmem
          · have heq : (tG, r) = kr' := Option.some.inj hkr'
            rw [← heq]
            exact hps (tG, r) List.mem_cons_self
          · exact h_pushNones_prop (fun o => ∀ kr'', o = some kr'' → P kr'')
              (Nat.sub tG cur) acc (fun _ h => by cases h) hacc x hmem kr' hkr'
        · intro kr' hkr'
          exact hps kr' (List.mem_cons_of_mem _ hkr')
  have h_pop1_prop :
      ∀ {α : Type} (Q : α → Prop) (d : α) (xs : List α),
        Q d → (∀ x ∈ xs, Q x) →
        Q (piccirilloGf3P71_Pop1 d xs).1 ∧ (∀ y ∈ (piccirilloGf3P71_Pop1 d xs).2, Q y) := by
    intro α Q d xs hd hxs
    cases xs with
    | nil =>
        exact ⟨hd, fun _ hy => False.elim (List.not_mem_nil hy)⟩
    | cons x xs' =>
        exact ⟨hxs x List.mem_cons_self, fun y hy => hxs y (List.mem_cons_of_mem x hy)⟩
  have h_pop4_prop :
      ∀ {α : Type} (Q : α → Prop) (d : α) (xs : List α),
        Q d → (∀ x ∈ xs, Q x) →
        let r := piccirilloGf3P71_Pop4 d xs
        Q r.1.1 ∧ Q r.1.2.1 ∧ Q r.1.2.2.1 ∧ Q r.1.2.2.2 ∧ (∀ y ∈ r.2, Q y) := by
    intro α Q d xs hd hxs
    dsimp only
    unfold piccirilloGf3P71_Pop4
    rcases h1 : piccirilloGf3P71_Pop1 d xs with ⟨a0, xs1⟩
    dsimp only
    have hp1 := h_pop1_prop Q d xs hd hxs
    rw [h1] at hp1
    rcases h2 : piccirilloGf3P71_Pop1 d xs1 with ⟨a1, xs2⟩
    dsimp only
    have hp2 := h_pop1_prop Q d xs1 hd hp1.2
    rw [h2] at hp2
    rcases h3 : piccirilloGf3P71_Pop1 d xs2 with ⟨a2, xs3⟩
    dsimp only
    have hp3 := h_pop1_prop Q d xs2 hd hp2.2
    rw [h3] at hp3
    rcases h4 : piccirilloGf3P71_Pop1 d xs3 with ⟨a3, xs4⟩
    dsimp only
    have hp4 := h_pop1_prop Q d xs3 hd hp3.2
    rw [h4] at hp4
    exact ⟨hp1.1, hp2.1, hp3.1, hp4.1, hp4.2⟩
  have h_vec16Get_prop :
      ∀ {α : Type} (Q : α → Prop)
        (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α),
        Q a0 → Q a1 → Q a2 → Q a3 → Q a4 → Q a5 → Q a6 → Q a7 →
        Q a8 → Q a9 → Q a10 → Q a11 → Q a12 → Q a13 → Q a14 → Q a15 →
        ∀ i : ℕ, Q (khVec16Get (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) i) := by
    intro α Q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i
    unfold khVec16Get
    dsimp only
    cases Nat.ble 8 i
    · cases Nat.ble 4 i
      · cases Nat.ble 2 i
        · cases Nat.beq i 0 <;> assumption
        · cases Nat.beq i 2 <;> assumption
      · cases Nat.ble 6 i
        · cases Nat.beq i 4 <;> assumption
        · cases Nat.beq i 6 <;> assumption
    · cases Nat.ble 12 i
      · cases Nat.ble 10 i
        · cases Nat.beq i 8 <;> assumption
        · cases Nat.beq i 10 <;> assumption
      · cases Nat.ble 14 i
        · cases Nat.beq i 12 <;> assumption
        · cases Nat.beq i 14 <;> assumption
  have h_vec16Const_get : ∀ {α : Type} (d : α) (i : ℕ), khVec16Get (khVec16Const d) i = d := by
    intro α d i
    exact h_vec16Get_prop (fun x => x = d) d d d d d d d d d d d d d d d d
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i
  have h_vec256Const_get : ∀ {α : Type} (d : α) (i : ℕ), khVec256Get (khVec256Const d) i = d := by
    intro α d i
    change khVec16Get (khVec16Get (khVec16Const (khVec16Const d)) (Nat.shiftRight i 4)) (Nat.land i 15) = d
    rw [h_vec16Const_get, h_vec16Const_get]
  have h_vec4096Const_get : ∀ {α : Type} (d : α) (i : ℕ), khVec4096Get (khVec4096Const d) i = d := by
    intro α d i
    change khVec256Get (khVec16Get (khVec16Const (khVec256Const d)) (Nat.shiftRight i 8)) (Nat.land i 255) = d
    rw [h_vec16Const_get, h_vec256Const_get]
  have h_pop16_prop :
      ∀ {α : Type} (Q : α → Prop) (d : α) (xs : List α),
        Q d → (∀ x ∈ xs, Q x) →
        (∀ i : ℕ, Q (khVec16Get (piccirilloGf3P71_Pop16 d xs).1 i)) ∧
        (∀ y ∈ (piccirilloGf3P71_Pop16 d xs).2, Q y) := by
    intro α Q d xs hd hxs
    unfold piccirilloGf3P71_Pop16
    rcases h1 : piccirilloGf3P71_Pop4 d xs with ⟨⟨a0, a1, a2, a3⟩, xs4⟩
    dsimp only
    have hp1 := h_pop4_prop Q d xs hd hxs
    rw [h1] at hp1
    rcases h2 : piccirilloGf3P71_Pop4 d xs4 with ⟨⟨a4, a5, a6, a7⟩, xs8⟩
    dsimp only
    have hp2 := h_pop4_prop Q d xs4 hd hp1.2.2.2.2
    rw [h2] at hp2
    rcases h3 : piccirilloGf3P71_Pop4 d xs8 with ⟨⟨a8, a9, a10, a11⟩, xs12⟩
    dsimp only
    have hp3 := h_pop4_prop Q d xs8 hd hp2.2.2.2.2
    rw [h3] at hp3
    rcases h4 : piccirilloGf3P71_Pop4 d xs12 with ⟨⟨a12, a13, a14, a15⟩, xs16⟩
    dsimp only
    have hp4 := h_pop4_prop Q d xs12 hd hp3.2.2.2.2
    rw [h4] at hp4
    refine ⟨?_, hp4.2.2.2.2⟩
    intro i
    exact h_vec16Get_prop Q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
      hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1
      hp2.1 hp2.2.1 hp2.2.2.1 hp2.2.2.2.1
      hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1
      hp4.1 hp4.2.1 hp4.2.2.1 hp4.2.2.2.1 i
  have h_chunk16_prop :
      ∀ {α : Type} (Q : α → Prop) (d : α) (fuel : ℕ) (xs : List α) (acc : List (KhVec16 α)),
        Q d → (∀ x ∈ xs, Q x) → (∀ v ∈ acc, ∀ i : ℕ, Q (khVec16Get v i)) →
        ∀ v ∈ piccirilloGf3P71_Chunk16Aux d fuel xs acc, ∀ i : ℕ, Q (khVec16Get v i) := by
    intro α Q d fuel
    induction fuel with
    | zero =>
        intro xs acc _ _ hacc v hv i
        unfold piccirilloGf3P71_Chunk16Aux at hv
        exact hacc v (List.mem_reverse.mp hv) i
    | succ fuel ih =>
        intro xs acc hd hxs hacc v hv i
        cases xs with
        | nil =>
            unfold piccirilloGf3P71_Chunk16Aux at hv
            exact hacc v (List.mem_reverse.mp hv) i
        | cons x xs' =>
            unfold piccirilloGf3P71_Chunk16Aux at hv
            rcases hp : piccirilloGf3P71_Pop16 d (x :: xs') with ⟨u, rest⟩
            rw [hp] at hv
            have hp_prop := h_pop16_prop Q d (x :: xs') hd hxs
            rw [hp] at hp_prop
            apply ih rest (u :: acc) hd hp_prop.2 _ v hv i
            intro w hw j
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact hp_prop.1 j
            · exact hacc w hmem j
  have h_selfKeyed_mem :
      ∀ (pairs : List (ℕ × List (ℕ × KhFrac))) (k : ℕ) (kr : ℕ × List (ℕ × KhFrac)),
        khVec65536Get (piccirilloGf3P71_BuildSelfKeyedVec pairs) k = some kr → kr ∈ pairs := by
    intro pairs k kr hget
    let Q0 : Option (ℕ × List (ℕ × KhFrac)) → Prop := fun o => ∀ p, o = some p → p ∈ pairs
    let Q1 : KhVec16 (Option (ℕ × List (ℕ × KhFrac))) → Prop := fun u => ∀ i, Q0 (khVec16Get u i)
    let Q2 : KhVec256 (Option (ℕ × List (ℕ × KhFrac))) → Prop := fun u => ∀ i, Q0 (khVec256Get u i)
    let Q3 : KhVec4096 (Option (ℕ × List (ℕ × KhFrac))) → Prop := fun u => ∀ i, Q0 (khVec4096Get u i)
    have hQ0_none : Q0 none := fun _ h => by cases h
    have h_slots : ∀ s ∈ piccirilloGf3P71_SpreadPairsAux 0 pairs [], Q0 s :=
      h_spread_prop pairs 0 [] (fun p => p ∈ pairs)
        (fun _ hs => False.elim (List.not_mem_nil hs)) (fun _ hp => hp)
    have hQ1_d1 : Q1 (khVec16Const none) := fun i => by
      rw [h_vec16Const_get]
      exact hQ0_none
    have h_v1 : ∀ u ∈ piccirilloGf3P71_Chunk16Aux (none : Option (ℕ × List (ℕ × KhFrac))) 4096
        (piccirilloGf3P71_SpreadPairsAux 0 pairs []) [], Q1 u :=
      h_chunk16_prop Q0 none 4096 _ [] hQ0_none h_slots (fun _ hv => False.elim (List.not_mem_nil hv))
    have hQ2_d2 : Q2 (khVec256Const none) := fun i => by
      rw [h_vec256Const_get]
      exact hQ0_none
    have h_v2_raw := h_chunk16_prop Q1 (khVec16Const none) 256 _ [] hQ1_d1 h_v1
      (fun _ hv => False.elim (List.not_mem_nil hv))
    have h_v2 : ∀ u ∈ piccirilloGf3P71_Chunk16Aux (khVec16Const (none : Option (ℕ × List (ℕ × KhFrac)))) 256
        (piccirilloGf3P71_Chunk16Aux none 4096 (piccirilloGf3P71_SpreadPairsAux 0 pairs []) []) [], Q2 u := by
      intro u hu i
      exact h_v2_raw u hu (Nat.shiftRight i 4) (Nat.land i 15)
    have hQ3_d3 : Q3 (khVec4096Const none) := fun i => by
      rw [h_vec4096Const_get]
      exact hQ0_none
    have h_v3_raw := h_chunk16_prop Q2 (khVec256Const none) 16 _ [] hQ2_d2 h_v2
      (fun _ hv => False.elim (List.not_mem_nil hv))
    have h_v3 : ∀ u ∈ piccirilloGf3P71_Chunk16Aux (khVec256Const (none : Option (ℕ × List (ℕ × KhFrac)))) 16
        (piccirilloGf3P71_Chunk16Aux (khVec16Const none) 256
          (piccirilloGf3P71_Chunk16Aux none 4096 (piccirilloGf3P71_SpreadPairsAux 0 pairs []) []) []) [], Q3 u := by
      intro u hu i
      exact h_v3_raw u hu (Nat.shiftRight i 8) (Nat.land i 255)
    have h_top := (h_pop16_prop Q3 (khVec4096Const none) _ hQ3_d3 h_v3).1
    exact h_top (Nat.shiftRight k 12) (Nat.land k 4095) kr hget
  have h_segBounds_mem :
      ∀ ps : List (ℕ × List (ℕ × KhFrac)),
        piccirilloGf3P71_SegBoundsOk ps = true → ∀ kr ∈ ps, kr.1 < 27377 := by
    intro ps hOk kr hkr
    have hb : Nat.ble (Nat.add kr.1 1) 27377 = true := List.all_eq_true.mp hOk kr hkr
    rw [Nat.ble_eq] at hb
    exact Nat.lt_of_succ_le hb
  have h_mem_app :
      ∀ {α : Type} {P : α → Prop} {l1 l2 : List α},
        (∀ x ∈ l1, P x) → (∀ x ∈ l2, P x) → ∀ x ∈ l1 ++ l2, P x := by
    intro α P l1 l2 h1 h2 x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact h1 x hx1
    · exact h2 x hx2
  have h_evalFast_abstract :
      ∀ (evalRows : List ℕ → List (List (ℕ × KhFrac)))
        (pairs : List (ℕ × List (ℕ × KhFrac)))
        (pivVec : KhVec65536 (Option (ℕ × List (ℕ × KhFrac)))),
        (∀ ks : List ℕ, (∀ k ∈ ks, k < 27377) → evalRows ks = ks.map fOut) →
        pivVec = piccirilloGf3P71_BuildSelfKeyedVec pairs →
        (∀ kr ∈ pairs, kr.1 < 27377 ∧ fOut kr.1 = kr.2) →
        evalRows = piccirilloGf3P71_EvalPivFastAux pivVec evalRows := by
    intro evalRows pairs pivVec hMap hVec hPairs
    funext ks
    unfold piccirilloGf3P71_EvalPivFastAux
    cases hAll : ks.all (fun k =>
      match khVec65536Get pivVec k with
      | some (kStored, _) => Nat.beq k kStored
      | none => false)
    · rfl
    · have h_k_props : ∀ k ∈ ks, k < 27377 ∧
          fOut k = (match khVec65536Get pivVec k with | some (_, r) => r | none => []) := by
        intro k hk
        have hk_ok := List.all_eq_true.mp hAll k hk
        cases hGet : khVec65536Get pivVec k with
        | none =>
            rw [hGet] at hk_ok
            cases hk_ok
        | some kr =>
            rcases kr with ⟨kStored, r⟩
            rw [hGet] at hk_ok
            have hk_eq : k = kStored := Nat.beq_eq.mp hk_ok
            rw [hVec] at hGet
            have h_mem : (kStored, r) ∈ pairs := h_selfKeyed_mem pairs k (kStored, r) hGet
            rw [← hk_eq] at h_mem
            exact hPairs (k, r) h_mem
      rw [hMap ks (fun k hk => (h_k_props k hk).1)]
      apply List.map_congr_left
      intro k hk
      exact (h_k_props k hk).2
  have hb_n0 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_0 = true := by decide +kernel
  have hb_n1 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_1 = true := by decide +kernel
  have hb_n2 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_2 = true := by decide +kernel
  have hb_n3 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_3 = true := by decide +kernel
  have hb_n4 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_4 = true := by decide +kernel
  have hb_n5 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_NegSeg_5 = true := by decide +kernel
  have hb_z0 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_ZeroSeg_0 = true := by decide +kernel
  have hb_z1 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_ZeroSeg_1 = true := by decide +kernel
  have hb_z2 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_ZeroSeg_2 = true := by decide +kernel
  have hb_z3 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_ZeroSeg_3 = true := by decide +kernel
  have hb_z4 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_ZeroSeg_4 = true := by decide +kernel
  have hb_p12_0 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_0 = true := by decide +kernel
  have hb_p12_1 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_1 = true := by decide +kernel
  have hb_p12_2 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_2 = true := by decide +kernel
  have hb_p12_3 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_3 = true := by decide +kernel
  have hb_p12_4 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_4 = true := by decide +kernel
  have hb_p12_5 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_5 = true := by decide +kernel
  have hb_p12_6 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos12Seg_6 = true := by decide +kernel
  have hb_p3_0 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos3Seg_0 = true := by decide +kernel
  have hb_p3_1 : piccirilloGf3P71_SegBoundsOk piccirilloGf3P71_Pos3Seg_1 = true := by decide +kernel
  have hBdsNeg : ∀ kr ∈ piccirilloGf3P71_SectorNegPairs, kr.1 < 27377 :=
    h_mem_app (h_segBounds_mem _ hb_n0)
      (h_mem_app (h_segBounds_mem _ hb_n1)
        (h_mem_app (h_segBounds_mem _ hb_n2)
          (h_mem_app (h_segBounds_mem _ hb_n3)
            (h_mem_app (h_segBounds_mem _ hb_n4) (h_segBounds_mem _ hb_n5)))))
  have hBdsZero : ∀ kr ∈ piccirilloGf3P71_SectorZeroPairs, kr.1 < 27377 :=
    h_mem_app (h_segBounds_mem _ hb_z0)
      (h_mem_app (h_segBounds_mem _ hb_z1)
        (h_mem_app (h_segBounds_mem _ hb_z2)
          (h_mem_app (h_segBounds_mem _ hb_z3) (h_segBounds_mem _ hb_z4))))
  have hBdsPos12 : ∀ kr ∈ piccirilloGf3P71_SectorPos12Pairs, kr.1 < 27377 :=
    h_mem_app (h_segBounds_mem _ hb_p12_0)
      (h_mem_app (h_segBounds_mem _ hb_p12_1)
        (h_mem_app (h_segBounds_mem _ hb_p12_2)
          (h_mem_app (h_segBounds_mem _ hb_p12_3)
            (h_mem_app (h_segBounds_mem _ hb_p12_4)
              (h_mem_app (h_segBounds_mem _ hb_p12_5) (h_segBounds_mem _ hb_p12_6))))))
  have hBdsPos3 : ∀ kr ∈ piccirilloGf3P71_SectorPos3Pairs, kr.1 < 27377 :=
    h_mem_app (h_segBounds_mem _ hb_p3_0) (h_segBounds_mem _ hb_p3_1)
  have hEqNeg := piccirillo_gf3_p71_sector_neg fOut hOutMap hBdsNeg
  have hEqZero := piccirillo_gf3_p71_sector_zero fOut hOutMap hBdsZero
  have hEqPos12 := piccirillo_gf3_p71_sector_pos12 fOut hOutMap hBdsPos12
  have hEqPos3 := piccirillo_gf3_p71_sector_pos3 fOut hOutMap hBdsPos3
  have h_all_piv : ∀ kr ∈ piccirilloGf3P71_AllPivPairs, kr.1 < 27377 ∧ fOut kr.1 = kr.2 :=
    h_mem_app (fun kr hkr => ⟨hBdsNeg kr hkr, hEqNeg kr hkr⟩)
      (h_mem_app (fun kr hkr => ⟨hBdsZero kr hkr, hEqZero kr hkr⟩)
        (h_mem_app (fun kr hkr => ⟨hBdsPos12 kr hkr, hEqPos12 kr hkr⟩)
          (fun kr hkr => ⟨hBdsPos3 kr hkr, hEqPos3 kr hkr⟩)))
  have h_evalOut_eq : piccirilloL71.evalOutRows = piccirilloGf3P71_EvalPivFast :=
    h_evalFast_abstract piccirilloL71.evalOutRows piccirilloGf3P71_AllPivPairs
      piccirilloGf3P71_PivOptVec hOutMap rfl h_all_piv
  rw [h_evalOut_eq]
  exact piccirillo_gf3_p71_echelon_rank

