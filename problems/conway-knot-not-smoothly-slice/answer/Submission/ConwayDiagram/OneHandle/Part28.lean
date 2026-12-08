import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part27

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ms_strip_cyc_slit_disjoint_and_model_bdry_perm (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (hComb : IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot m_top) :
    let n_slit : ℕ := n_V + (msSlitVerts αs).length
    let cyc_slit : Fin αs.length → List (Fin n_slit) :=
      msStripCycSlit c_bot c_top hBot hTop αs m_bot m_top
    (∀ i : Fin αs.length, 3 ≤ (cyc_slit i).length ∧ (cyc_slit i).Nodup) ∧
    (∀ i i' : Fin αs.length, i ≠ i' → ∀ u ∈ cyc_slit i, u ∉ cyc_slit i') ∧
    ((List.finRange αs.length).flatMap (fun i => cycEdgeList (cyc_slit i))).Perm
      (msModelBdryEdges c_bot c_top αs) ∧
    (msModelBdryEdges c_bot c_top αs).length + 2 * αs.length =
      c_bot.length + c_top.length + 2 * (msSlitVerts αs).length :=
by
  intro n_slit cyc_slit
  rcases hComb with ⟨_, _, _, _, _, _, _, _, _, hBotNodup, hTopNodup, hBotTopDisj,
    _, hN2, hArcProps, hArcDisj, hMono_bot, hWrap_bot, hMono_top, hWrap_top, hEnd_bot, hEnd_top⟩
  have hArcLen : ∀ j : Fin αs.length, 2 ≤ (αs[j.val]'j.isLt).length := fun j => (hArcProps j).1
  have hArcNodup : ∀ j : Fin αs.length, (αs[j.val]'j.isLt).Nodup := fun j => (hArcProps j).2.1
  have hArcInt : ∀ j : Fin αs.length, ∀ k : Fin (αs[j.val]'j.isLt).length,
      0 < k.val → k.val + 1 < (αs[j.val]'j.isLt).length →
      (αs[j.val]'j.isLt)[k.val]'k.isLt ∉ c_bot ∧ (αs[j.val]'j.isLt)[k.val]'k.isLt ∉ c_top :=
    fun j => (hArcProps j).2.2.2.2
  let M_cl : ℕ := (msSlitVerts αs).length
  have h0N : 0 < αs.length := by omega
  have hLN : αs.length - 1 < αs.length := by omega
  let hRev_top : 0 < c_top.reverse.length :=
    Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm
  let nxt : Fin αs.length → Fin αs.length := fun i => ⟨(i.val + 1) % αs.length, Nat.mod_lt _ h0N⟩
  let prv : Fin αs.length → Fin αs.length :=
    fun i => ⟨(i.val + αs.length - 1) % αs.length, Nat.mod_lt _ h0N⟩
  have hPrvNxt : ∀ i : Fin αs.length, prv (nxt i) = i := by
    intro i
    apply Fin.ext
    dsimp only [nxt, prv]
    by_cases hlt : i.val + 1 < αs.length
    · rw [Nat.mod_eq_of_lt hlt]
      have hEq : i.val + 1 + αs.length - 1 = i.val + αs.length := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = αs.length := by have := i.isLt; omega
      rw [hi, Nat.mod_self]
      have hEq : 0 + αs.length - 1 = i.val := by omega
      rw [hEq, Nat.mod_eq_of_lt i.isLt]
  have hNxtPrv : ∀ i : Fin αs.length, nxt (prv i) = i := by
    intro i
    apply Fin.ext
    dsimp only [nxt, prv]
    by_cases hi0 : i.val = 0
    · rw [hi0]
      have hEq : 0 + αs.length - 1 = αs.length - 1 := by omega
      rw [hEq, Nat.mod_eq_of_lt hLN]
      have hEq2 : αs.length - 1 + 1 = αs.length := by omega
      rw [hEq2, Nat.mod_self]
    · have hlt : i.val - 1 < αs.length := by have := i.isLt; omega
      have hEq : i.val + αs.length - 1 = (i.val - 1) + αs.length := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hEq2 : i.val - 1 + 1 = i.val := by omega
      rw [hEq2, Nat.mod_eq_of_lt i.isLt]
  have hNxt_inj : Function.Injective nxt := Function.LeftInverse.injective hPrvNxt

  
  have hGet_congr : ∀ {α : Type} (L : List α) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro α L a b ha hb rfl
    rfl
  have hArc0_congr : ∀ {a b : Fin αs.length}, a = b →
      (αs[a.val]'a.isLt)[0]'(by have := hArcLen a; omega) =
      (αs[b.val]'b.isLt)[0]'(by have := hArcLen b; omega) := by
    rintro a b rfl
    rfl
  have hArcLast_congr : ∀ {a b : Fin αs.length}, a = b →
      (αs[a.val]'a.isLt)[(αs[a.val]'a.isLt).length - 1]'(by have := hArcLen a; omega) =
      (αs[b.val]'b.isLt)[(αs[b.val]'b.isLt).length - 1]'(by have := hArcLen b; omega) := by
    rintro a b rfl
    rfl
  have hCoeMap : ∀ {β : Type} (l : List ℕ) (f : ℤ → β),
      ((l : List ℤ)).map f = l.map (fun r : ℕ => f (r : ℤ)) := by
    intro β l f
    induction l with
    | nil => rfl
    | cons a as ih =>
      change f (a : ℤ) :: ((as : List ℤ)).map f = f (a : ℤ) :: as.map (fun r : ℕ => f (r : ℤ))
      rw [ih]
  have hNodup_range_map : ∀ {α : Type} (d : ℕ) (f : ℕ → α),
      (∀ r₁ < d, ∀ r₂ < d, f r₁ = f r₂ → r₁ = r₂) → ((List.range d).map f).Nodup := by
    intro α d f hInj
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    exact hInj a (List.mem_range.mp ha) b (List.mem_range.mp hb) hab
  have hSub_mod_zero : ∀ (m M : ℤ), (m - m % M) % M = 0 := by
    intro m M
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod m M).symm

  
  have hCycGet_mem : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      cycGet L hL m ∈ L := by
    intro L hL m
    dsimp only [cycGet]
    exact List.getElem_mem _
  have hCycGet_add_len : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      cycGet L hL (m + (L.length : ℤ)) = cycGet L hL m := by
    intro L hL m
    dsimp only [cycGet]
    apply hGet_congr
    rw [Int.add_emod_right]
  have hCycGet_inj : ∀ (L : List (Fin n_V)) (hL : 0 < L.length), L.Nodup →
      ∀ a b : ℤ, -(L.length : ℤ) < a - b → a - b < (L.length : ℤ) →
      cycGet L hL a = cycGet L hL b → a = b := by
    intro L hL hNd a b hLo hHi hEq
    dsimp only [cycGet] at hEq
    have hIdx : (a % (L.length : ℤ)).toNat = (b % (L.length : ℤ)).toNat :=
      (List.Nodup.getElem_inj_iff hNd).mp hEq
    have hMpos : (0 : ℤ) < (L.length : ℤ) := Int.natCast_pos.mpr hL
    have ha0 : 0 ≤ a % (L.length : ℤ) := Int.emod_nonneg a (ne_of_gt hMpos)
    have hb0 : 0 ≤ b % (L.length : ℤ) := Int.emod_nonneg b (ne_of_gt hMpos)
    have hModEq : a % (L.length : ℤ) = b % (L.length : ℤ) := by omega
    have hSubMod : (a - b) % (L.length : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hModEq
    by_cases hge : 0 ≤ a - b
    · have hEq0 : (a - b) % (L.length : ℤ) = a - b := Int.emod_eq_of_lt hge hHi
      omega
    · have hge' : 0 ≤ a - b + (L.length : ℤ) := by omega
      have hlt' : a - b + (L.length : ℤ) < (L.length : ℤ) := by omega
      have hEq1 : (a - b + (L.length : ℤ)) % (L.length : ℤ) = a - b + (L.length : ℤ) :=
        Int.emod_eq_of_lt hge' hlt'
      rw [Int.add_emod_right, hSubMod] at hEq1
      omega
  have hCycGet_step : ∀ (L : List (Fin n_V)) (hL : 0 < L.length) (m : ℤ),
      let q : ℕ := (m % (L.length : ℤ)).toNat
      ∃ hq : q < L.length,
        cycGet L hL m = L[q]'hq ∧
        cycGet L hL (m + 1) = L[(q + 1) % L.length]'(Nat.mod_lt _ hL) := by
    intro L hL m q
    have hMpos : (0 : ℤ) < (L.length : ℤ) := Int.natCast_pos.mpr hL
    have hm0 : 0 ≤ m % (L.length : ℤ) := Int.emod_nonneg m (ne_of_gt hMpos)
    have hm1 : m % (L.length : ℤ) < (L.length : ℤ) := Int.emod_lt_of_pos m hMpos
    have hq : q < L.length := by omega
    refine ⟨hq, rfl, ?_⟩
    dsimp only [cycGet]
    apply hGet_congr
    have hqZ : (q : ℤ) = m % (L.length : ℤ) := Int.toNat_of_nonneg hm0
    have hDiff : (m + 1) - ((q : ℤ) + 1) = m - m % (L.length : ℤ) := by omega
    have hm1_mod : (m + 1) % (L.length : ℤ) = ((q : ℤ) + 1) % (L.length : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hDiff]
      exact hSub_mod_zero m (L.length : ℤ)
    rw [hm1_mod]
    by_cases hq1 : q + 1 < L.length
    · have hModZ : ((q : ℤ) + 1) % (L.length : ℤ) = (q : ℤ) + 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hModZ, Nat.mod_eq_of_lt hq1]
      omega
    · have hqEq : q + 1 = L.length := by omega
      have hqEqZ : (q : ℤ) + 1 = (L.length : ℤ) := by omega
      rw [hqEq, hqEqZ, Int.emod_self, Nat.mod_self]
      rfl
  have hCycGet_rev : ∀ (L : List (Fin n_V)) (hL : 0 < L.length)
      (hRev : 0 < L.reverse.length) (m : ℤ),
      ((-1 - m) % (L.length : ℤ)).toNat = L.length - 1 - (m % (L.length : ℤ)).toNat ∧
      cycGet L.reverse hRev m = cycGet L hL (-1 - m) := by
    intro L hL hRev m
    have hMpos : (0 : ℤ) < (L.length : ℤ) := Int.natCast_pos.mpr hL
    have hm0 : 0 ≤ m % (L.length : ℤ) := Int.emod_nonneg m (ne_of_gt hMpos)
    have hm1 : m % (L.length : ℤ) < (L.length : ℤ) := Int.emod_lt_of_pos m hMpos
    let q : ℕ := (m % (L.length : ℤ)).toNat
    have hq : q < L.length := by omega
    have hqZ : (q : ℤ) = m % (L.length : ℤ) := Int.toNat_of_nonneg hm0
    have hDiff : ((L.length - 1 - q : ℕ) : ℤ) - ((-1 - m) + (L.length : ℤ)) =
        m - m % (L.length : ℤ) := by omega
    have hMod1 : ((L.length - 1 - q : ℕ) : ℤ) % (L.length : ℤ) =
        ((-1 - m) + (L.length : ℤ)) % (L.length : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hDiff]
      exact hSub_mod_zero m (L.length : ℤ)
    rw [Int.add_emod_right] at hMod1
    have hModNeg : (-1 - m) % (L.length : ℤ) = ((L.length - 1 - q : ℕ) : ℤ) := by
      rw [← hMod1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hToNat : ((-1 - m) % (L.length : ℤ)).toNat = L.length - 1 - q := by
      rw [hModNeg]
      omega
    refine ⟨hToNat, ?_⟩
    dsimp only [cycGet]
    have hLenRev : (L.reverse.length : ℤ) = (L.length : ℤ) := by simp
    have hRevElem : (L.reverse)[(m % (L.reverse.length : ℤ)).toNat]'(by
        have hpos : (0 : ℤ) < (L.reverse.length : ℤ) := Int.natCast_pos.mpr hRev
        have h0 : 0 ≤ m % (L.reverse.length : ℤ) := Int.emod_nonneg m (ne_of_gt hpos)
        have h1 : m % (L.reverse.length : ℤ) < (L.reverse.length : ℤ) := Int.emod_lt_of_pos m hpos
        omega) = (L.reverse)[q]'(by rw [List.length_reverse]; exact hq) := by
      apply hGet_congr
      rw [hLenRev]
    rw [hRevElem, List.getElem_reverse]
    apply hGet_congr
    omega

  
  let m_hi_bot : Fin αs.length → ℤ := fun i =>
    if i.val + 1 < αs.length then m_bot (nxt i) else m_bot ⟨0, h0N⟩ + (c_bot.length : ℤ)
  let m_hi_top : Fin αs.length → ℤ := fun i =>
    if i.val + 1 < αs.length then m_top (nxt i) else m_top ⟨0, h0N⟩ + (c_top.length : ℤ)

  have hBotBounds : ∀ i : Fin αs.length,
      m_bot ⟨0, h0N⟩ ≤ m_bot i ∧
      m_bot i < m_hi_bot i ∧
      m_hi_bot i - m_bot i < (c_bot.length : ℤ) ∧
      m_hi_bot i ≤ m_bot ⟨0, h0N⟩ + (c_bot.length : ℤ) ∧
      cycGet c_bot hBot (m_hi_bot i) = (αs[(nxt i).val]'(nxt i).isLt)[0]'(by
        have := hArcLen (nxt i); omega) := by
    intro i
    have h0_le : (⟨0, h0N⟩ : Fin αs.length) ≤ i := show 0 ≤ i.val from Nat.zero_le _
    have hLo0 : m_bot ⟨0, h0N⟩ ≤ m_bot i := hMono_bot.monotone h0_le
    have hWrap := hWrap_bot h0N hLN
    have hle_last : i ≤ (⟨αs.length - 1, hLN⟩ : Fin αs.length) := by
      change i.val ≤ αs.length - 1
      have := i.isLt
      omega
    have hHiLast : m_bot i ≤ m_bot ⟨αs.length - 1, hLN⟩ := hMono_bot.monotone hle_last
    dsimp only [m_hi_bot]
    by_cases hlt : i.val + 1 < αs.length
    · simp only [hlt, ↓reduceIte]
      have hNxtVal : (nxt i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hi_lt_nxt : i < nxt i := by
        change i.val < (nxt i).val
        omega
      have hlt_m : m_bot i < m_bot (nxt i) := hMono_bot hi_lt_nxt
      have hnxt_le_last : nxt i ≤ (⟨αs.length - 1, hLN⟩ : Fin αs.length) := by
        change (nxt i).val ≤ αs.length - 1
        omega
      have hnxt_m : m_bot (nxt i) ≤ m_bot ⟨αs.length - 1, hLN⟩ := hMono_bot.monotone hnxt_le_last
      refine ⟨hLo0, hlt_m, by omega, by omega, ?_⟩
      exact (hEnd_bot (nxt i) (by have := hArcLen (nxt i); omega)).symm
    · simp only [hlt, ↓reduceIte]
      have h0_lt_i : (⟨0, h0N⟩ : Fin αs.length) < i := by
        change 0 < i.val
        have := i.isLt
        omega
      have h0_lt_m : m_bot ⟨0, h0N⟩ < m_bot i := hMono_bot h0_lt_i
      have hNxt0 : nxt i = ⟨0, h0N⟩ := by
        apply Fin.ext
        dsimp only [nxt]
        have : i.val + 1 = αs.length := by have := i.isLt; omega
        rw [this, Nat.mod_self]
      refine ⟨hLo0, by omega, by omega, le_rfl, ?_⟩
      rw [hCycGet_add_len, hArc0_congr hNxt0]
      exact (hEnd_bot ⟨0, h0N⟩ (by have := hArcLen ⟨0, h0N⟩; omega)).symm

  have hBotSep : ∀ i i' : Fin αs.length, i < i' → m_hi_bot i ≤ m_bot i' := by
    intro i i' hii'
    have hlt : i.val + 1 < αs.length := by
      have : i.val < i'.val := hii'
      have := i'.isLt
      omega
    dsimp only [m_hi_bot]
    simp only [hlt, ↓reduceIte]
    have hle : nxt i ≤ i' := by
      change (i.val + 1) % αs.length ≤ i'.val
      rw [Nat.mod_eq_of_lt hlt]
      have : i.val < i'.val := hii'
      omega
    exact hMono_bot.monotone hle

  have hTopBounds : ∀ i : Fin αs.length,
      m_top ⟨0, h0N⟩ ≤ m_top i ∧
      m_top i < m_hi_top i ∧
      m_hi_top i - m_top i < (c_top.length : ℤ) ∧
      m_hi_top i ≤ m_top ⟨0, h0N⟩ + (c_top.length : ℤ) ∧
      cycGet c_top.reverse hRev_top (m_hi_top i) =
        (αs[(nxt i).val]'(nxt i).isLt)[(αs[(nxt i).val]'(nxt i).isLt).length - 1]'(by
          have := hArcLen (nxt i); omega) := by
    intro i
    have h0_le : (⟨0, h0N⟩ : Fin αs.length) ≤ i := show 0 ≤ i.val from Nat.zero_le _
    have hLo0 : m_top ⟨0, h0N⟩ ≤ m_top i := hMono_top.monotone h0_le
    have hWrap := hWrap_top h0N hLN
    have hle_last : i ≤ (⟨αs.length - 1, hLN⟩ : Fin αs.length) := by
      change i.val ≤ αs.length - 1
      have := i.isLt
      omega
    have hHiLast : m_top i ≤ m_top ⟨αs.length - 1, hLN⟩ := hMono_top.monotone hle_last
    dsimp only [m_hi_top]
    by_cases hlt : i.val + 1 < αs.length
    · simp only [hlt, ↓reduceIte]
      have hNxtVal : (nxt i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hi_lt_nxt : i < nxt i := by
        change i.val < (nxt i).val
        omega
      have hlt_m : m_top i < m_top (nxt i) := hMono_top hi_lt_nxt
      have hnxt_le_last : nxt i ≤ (⟨αs.length - 1, hLN⟩ : Fin αs.length) := by
        change (nxt i).val ≤ αs.length - 1
        omega
      have hnxt_m : m_top (nxt i) ≤ m_top ⟨αs.length - 1, hLN⟩ := hMono_top.monotone hnxt_le_last
      refine ⟨hLo0, hlt_m, by omega, by omega, ?_⟩
      exact (hEnd_top (nxt i) (by have := hArcLen (nxt i); omega)).symm
    · simp only [hlt, ↓reduceIte]
      have h0_lt_i : (⟨0, h0N⟩ : Fin αs.length) < i := by
        change 0 < i.val
        have := i.isLt
        omega
      have h0_lt_m : m_top ⟨0, h0N⟩ < m_top i := hMono_top h0_lt_i
      have hNxt0 : nxt i = ⟨0, h0N⟩ := by
        apply Fin.ext
        dsimp only [nxt]
        have : i.val + 1 = αs.length := by have := i.isLt; omega
        rw [this, Nat.mod_self]
      have hRevPeriod : cycGet c_top.reverse hRev_top (m_top ⟨0, h0N⟩ + (c_top.length : ℤ)) =
          cycGet c_top.reverse hRev_top (m_top ⟨0, h0N⟩) := by
        have hLenEq : (c_top.length : ℤ) = (c_top.reverse.length : ℤ) := by simp
        rw [hLenEq]
        exact hCycGet_add_len c_top.reverse hRev_top (m_top ⟨0, h0N⟩)
      refine ⟨hLo0, by omega, by omega, le_rfl, ?_⟩
      rw [hRevPeriod, hArcLast_congr hNxt0]
      exact (hEnd_top ⟨0, h0N⟩ (by have := hArcLen ⟨0, h0N⟩; omega)).symm

  have hTopSep : ∀ i i' : Fin αs.length, i < i' → m_hi_top i ≤ m_top i' := by
    intro i i' hii'
    have hlt : i.val + 1 < αs.length := by
      have : i.val < i'.val := hii'
      have := i'.isLt
      omega
    dsimp only [m_hi_top]
    simp only [hlt, ↓reduceIte]
    have hle : nxt i ≤ i' := by
      change (i.val + 1) % αs.length ≤ i'.val
      rw [Nat.mod_eq_of_lt hlt]
      have : i.val < i'.val := hii'
      omega
    exact hMono_top.monotone hle

  
  let E_bot : Fin αs.length → List (Fin n_V × Fin n_V) := fun i =>
    (List.range (m_hi_bot i - m_bot i).toNat).map (fun r : ℕ =>
      (cycGet c_bot hBot (m_bot i + (r : ℤ)),
       cycGet c_bot hBot (m_bot i + (r : ℤ) + 1)))
  let E_top : Fin αs.length → List (Fin n_V × Fin n_V) := fun i =>
    (List.range (m_hi_top i - m_top i).toNat).map (fun r : ℕ =>
      (cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ)),
       cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ) - 1)))

  have hCycEdge_nodup : ∀ (L : List (Fin n_V)), L.Nodup → (cycEdgeList L).Nodup := by
    intro L hNd
    have hMapFst : (cycEdgeList L).map Prod.fst = L := by
      apply List.ext_getElem
      · simp [cycEdgeList]
      · intro k hk1 hk2
        simp [cycEdgeList]
    exact List.Nodup.of_map Prod.fst (by rw [hMapFst]; exact hNd)

  have hPerm_bot : ((List.finRange αs.length).flatMap E_bot).Perm (cycEdgeList c_bot) := by
    have hNodupL : ((List.finRange αs.length).flatMap E_bot).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        dsimp only [E_bot]
        rw [List.map_map]
        refine hNodup_range_map _ _ ?_
        intro r₁ hr₁ r₂ hr₂ hEq
        dsimp only [Function.comp_apply] at hEq
        have hB := hBotBounds i
        have hEqZ : m_bot i + (r₁ : ℤ) = m_bot i + (r₂ : ℤ) :=
          hCycGet_inj c_bot hBot hBotNodup _ _ (by omega) (by omega) hEq
        omega
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx1 hx2
        have ha' : a < αs.length := by simpa using ha
        have hb' : b < αs.length := by simpa using hb
        have hFinA : (List.finRange αs.length)[a]'ha = ⟨a, ha'⟩ := by apply Fin.ext; simp
        have hFinB : (List.finRange αs.length)[b]'hb = ⟨b, hb'⟩ := by apply Fin.ext; simp
        rw [hFinA] at hx1
        rw [hFinB] at hx2
        have hab_fin : (⟨a, ha'⟩ : Fin αs.length) < ⟨b, hb'⟩ := hab
        rcases List.mem_map.mp hx1 with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.mp he₁ with ⟨r₁, hr₁, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨e₂, he₂, hEqFst⟩
        rcases List.mem_map.mp he₂ with ⟨r₂, hr₂, rfl⟩
        rw [List.mem_range] at hr₁ hr₂
        have hB1 := hBotBounds ⟨a, ha'⟩
        have hB2 := hBotBounds ⟨b, hb'⟩
        have hSep := hBotSep ⟨a, ha'⟩ ⟨b, hb'⟩ hab_fin
        have hEqZ : m_bot ⟨b, hb'⟩ + (r₂ : ℤ) = m_bot ⟨a, ha'⟩ + (r₁ : ℤ) :=
          hCycGet_inj c_bot hBot hBotNodup _ _ (by omega) (by omega) hEqFst
        omega
    rw [List.perm_ext_iff_of_nodup hNodupL (hCycEdge_nodup c_bot hBotNodup)]
    intro e
    constructor
    · intro he
      rcases List.mem_flatMap.mp he with ⟨i, _, hei⟩
      rcases List.mem_map.mp hei with ⟨r, _, rfl⟩
      obtain ⟨hq, h1, h2⟩ := hCycGet_step c_bot hBot (m_bot i + (r : ℤ))
      dsimp only [cycEdgeList]
      refine List.mem_map.mpr ⟨⟨_, hq⟩, List.mem_finRange _, ?_⟩
      rw [h1, h2]
    · intro he
      dsimp only [cycEdgeList] at he
      rcases List.mem_map.mp he with ⟨⟨q, hq⟩, _, rfl⟩
      let M_b : ℕ := c_bot.length
      let m₀ : ℤ := m_bot ⟨0, h0N⟩
      have hMb_pos : (0 : ℤ) < (M_b : ℤ) := Int.natCast_pos.mpr hBot
      let d : ℤ := ((q : ℤ) - m₀) % (M_b : ℤ)
      have hd0 : 0 ≤ d := Int.emod_nonneg _ (ne_of_gt hMb_pos)
      have hd1 : d < (M_b : ℤ) := Int.emod_lt_of_pos _ hMb_pos
      let mStar : ℤ := m₀ + d
      have hmStar_mod : (mStar % (M_b : ℤ)).toNat = q := by
        have hDiff : (q : ℤ) - mStar = ((q : ℤ) - m₀) - ((q : ℤ) - m₀) % (M_b : ℤ) := by
          dsimp only [mStar, d]; omega
        have hMod : mStar % (M_b : ℤ) = (q : ℤ) := by
          have hSymm : (q : ℤ) % (M_b : ℤ) = mStar % (M_b : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hDiff]
            exact hSub_mod_zero ((q : ℤ) - m₀) (M_b : ℤ)
          rw [← hSymm]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hMod]
        omega
      let S : Finset (Fin αs.length) := Finset.univ.filter (fun j : Fin αs.length => m_bot j ≤ mStar)
      have h0_mem : (⟨0, h0N⟩ : Fin αs.length) ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp only [mStar, m₀]; omega⟩
      let i : Fin αs.length := S.max' ⟨⟨0, h0N⟩, h0_mem⟩
      have hi_mem : i ∈ S := Finset.max'_mem S ⟨⟨0, h0N⟩, h0_mem⟩
      have hLo_le : m_bot i ≤ mStar := (Finset.mem_filter.mp hi_mem).2
      have hmStar_lt_hi : mStar < m_hi_bot i := by
        dsimp only [m_hi_bot]
        by_cases hlt : i.val + 1 < αs.length
        · simp only [hlt, ↓reduceIte]
          by_contra hNotLt
          have hNxt_mem : nxt i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hNxt_le : nxt i ≤ i := Finset.le_max' S (nxt i) hNxt_mem
          have hi_lt_nxt : i < nxt i := by
            change i.val < (i.val + 1) % αs.length
            rw [Nat.mod_eq_of_lt hlt]
            omega
          exact not_lt_of_ge hNxt_le hi_lt_nxt
        · simp only [hlt, ↓reduceIte]
          dsimp only [mStar, m₀, M_b]
          omega
      let r : ℕ := (mStar - m_bot i).toNat
      have hr_lt : r < (m_hi_bot i - m_bot i).toNat := by omega
      have hmStar_eq : m_bot i + (r : ℤ) = mStar := by omega
      obtain ⟨hq', h1, h2⟩ := hCycGet_step c_bot hBot mStar
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      refine List.mem_map.mpr ⟨r, List.mem_range.mpr hr_lt, ?_⟩
      rw [hmStar_eq, h1, h2]
      exact Prod.ext (hGet_congr c_bot hq' hq hmStar_mod)
        (hGet_congr c_bot _ _ (by rw [hmStar_mod]))

  have hPerm_top : ((List.finRange αs.length).flatMap E_top).Perm (cycEdgeList c_top) := by
    have hNodupL : ((List.finRange αs.length).flatMap E_top).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        dsimp only [E_top]
        rw [List.map_map]
        refine hNodup_range_map _ _ ?_
        intro r₁ hr₁ r₂ hr₂ hEq
        dsimp only [Function.comp_apply] at hEq
        have hB := hTopBounds i
        have hRevNd : c_top.reverse.Nodup := List.nodup_reverse.mpr hTopNodup
        have hLenRev : (c_top.reverse.length : ℤ) = (c_top.length : ℤ) := by simp
        have hEqZ : m_hi_top i - (r₁ : ℤ) = m_hi_top i - (r₂ : ℤ) :=
          hCycGet_inj c_top.reverse hRev_top hRevNd _ _ (by omega) (by omega) hEq
        omega
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx1 hx2
        have ha' : a < αs.length := by simpa using ha
        have hb' : b < αs.length := by simpa using hb
        have hFinA : (List.finRange αs.length)[a]'ha = ⟨a, ha'⟩ := by apply Fin.ext; simp
        have hFinB : (List.finRange αs.length)[b]'hb = ⟨b, hb'⟩ := by apply Fin.ext; simp
        rw [hFinA] at hx1
        rw [hFinB] at hx2
        have hab_fin : (⟨a, ha'⟩ : Fin αs.length) < ⟨b, hb'⟩ := hab
        rcases List.mem_map.mp hx1 with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.mp he₁ with ⟨r₁, hr₁, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨e₂, he₂, hEqFst⟩
        rcases List.mem_map.mp he₂ with ⟨r₂, hr₂, rfl⟩
        rw [List.mem_range] at hr₁ hr₂
        have hB1 := hTopBounds ⟨a, ha'⟩
        have hB2 := hTopBounds ⟨b, hb'⟩
        have hSep := hTopSep ⟨a, ha'⟩ ⟨b, hb'⟩ hab_fin
        have hRevNd : c_top.reverse.Nodup := List.nodup_reverse.mpr hTopNodup
        have hLenRev : (c_top.reverse.length : ℤ) = (c_top.length : ℤ) := by simp
        have hEqZ : m_hi_top ⟨b, hb'⟩ - (r₂ : ℤ) = m_hi_top ⟨a, ha'⟩ - (r₁ : ℤ) :=
          hCycGet_inj c_top.reverse hRev_top hRevNd _ _ (by omega) (by omega) hEqFst
        omega
    rw [List.perm_ext_iff_of_nodup hNodupL (hCycEdge_nodup c_top hTopNodup)]
    intro e
    constructor
    · intro he
      rcases List.mem_flatMap.mp he with ⟨i, _, hei⟩
      rcases List.mem_map.mp hei with ⟨r, _, rfl⟩
      let m : ℤ := m_hi_top i - (r : ℤ)
      have hRev1 := (hCycGet_rev c_top hTop hRev_top m).2
      have hRev2 := (hCycGet_rev c_top hTop hRev_top (m - 1)).2
      have hSubEq : -1 - (m - 1) = (-1 - m) + 1 := by ring
      obtain ⟨hq, h1, h2⟩ := hCycGet_step c_top hTop (-1 - m)
      dsimp only [cycEdgeList]
      refine List.mem_map.mpr ⟨⟨_, hq⟩, List.mem_finRange _, ?_⟩
      change (c_top[_]'_, c_top[_]'_) = (cycGet c_top.reverse hRev_top m,
        cycGet c_top.reverse hRev_top (m - 1))
      rw [hRev1, hRev2, hSubEq, h1, h2]
    · intro he
      dsimp only [cycEdgeList] at he
      rcases List.mem_map.mp he with ⟨⟨q, hq⟩, _, rfl⟩
      let M_t : ℕ := c_top.length
      let q_rev : ℕ := M_t - 1 - q
      have hq_rev : q_rev < M_t := by omega
      let t₀ : ℤ := m_top ⟨0, h0N⟩
      have hMt_pos : (0 : ℤ) < (M_t : ℤ) := Int.natCast_pos.mpr hTop
      let d : ℤ := ((q_rev : ℤ) - (t₀ + 1)) % (M_t : ℤ)
      have hd0 : 0 ≤ d := Int.emod_nonneg _ (ne_of_gt hMt_pos)
      have hd1 : d < (M_t : ℤ) := Int.emod_lt_of_pos _ hMt_pos
      let mStar : ℤ := (t₀ + 1) + d
      have hmStar_mod : (mStar % (M_t : ℤ)).toNat = q_rev := by
        have hDiff : (q_rev : ℤ) - mStar =
            ((q_rev : ℤ) - (t₀ + 1)) - ((q_rev : ℤ) - (t₀ + 1)) % (M_t : ℤ) := by
          dsimp only [mStar, d]; omega
        have hMod : mStar % (M_t : ℤ) = (q_rev : ℤ) := by
          have hSymm : (q_rev : ℤ) % (M_t : ℤ) = mStar % (M_t : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hDiff]
            exact hSub_mod_zero ((q_rev : ℤ) - (t₀ + 1)) (M_t : ℤ)
          rw [← hSymm]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hMod]
        omega
      let S : Finset (Fin αs.length) := Finset.univ.filter (fun j : Fin αs.length => m_top j < mStar)
      have h0_mem : (⟨0, h0N⟩ : Fin αs.length) ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp only [mStar, t₀]; omega⟩
      let i : Fin αs.length := S.max' ⟨⟨0, h0N⟩, h0_mem⟩
      have hi_mem : i ∈ S := Finset.max'_mem S ⟨⟨0, h0N⟩, h0_mem⟩
      have hLo_lt : m_top i < mStar := (Finset.mem_filter.mp hi_mem).2
      have hmStar_le_hi : mStar ≤ m_hi_top i := by
        dsimp only [m_hi_top]
        by_cases hlt : i.val + 1 < αs.length
        · simp only [hlt, ↓reduceIte]
          by_contra hNotLe
          have hNxt_mem : nxt i ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hNxt_le : nxt i ≤ i := Finset.le_max' S (nxt i) hNxt_mem
          have hi_lt_nxt : i < nxt i := by
            change i.val < (i.val + 1) % αs.length
            rw [Nat.mod_eq_of_lt hlt]
            omega
          exact not_lt_of_ge hNxt_le hi_lt_nxt
        · simp only [hlt, ↓reduceIte]
          dsimp only [mStar, t₀, M_t]
          omega
      let r : ℕ := (m_hi_top i - mStar).toNat
      have hr_lt : r < (m_hi_top i - m_top i).toNat := by omega
      have hmStar_eq : m_hi_top i - (r : ℤ) = mStar := by omega
      have hRevPair := hCycGet_rev c_top hTop hRev_top mStar
      have hRev2 := (hCycGet_rev c_top hTop hRev_top (mStar - 1)).2
      have hSubEq : -1 - (mStar - 1) = (-1 - mStar) + 1 := by ring
      have hNegMod : ((-1 - mStar) % (M_t : ℤ)).toNat = q := by
        have h1 := hRevPair.1
        dsimp only [M_t] at hmStar_mod ⊢
        rw [hmStar_mod] at h1
        dsimp only [q_rev, M_t] at h1
        omega
      obtain ⟨hq', h1, h2⟩ := hCycGet_step c_top hTop (-1 - mStar)
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      refine List.mem_map.mpr ⟨r, List.mem_range.mpr hr_lt, ?_⟩
      rw [hmStar_eq, hRevPair.2, hRev2, hSubEq, h1, h2]
      exact Prod.ext (hGet_congr c_top hq' hq hNegMod)
        (hGet_congr c_top _ _ (by rw [hNegMod]))

  
  have hPi_cast : ∀ v : Fin n_V, msPi αs (Fin.castAdd M_cl v) = v := by
    intro v
    dsimp only [msPi]
    simp
  have hPi_clone : ∀ v : Fin n_V, msPi αs (msCloneL αs v) = v := by
    intro v
    dsimp only [msCloneL]
    cases hFind : (List.finRange (msSlitVerts αs).length).find?
        (fun s => decide (((msSlitVerts αs)[s.val]'s.isLt).2.2 = v)) with
    | none =>
      exact hPi_cast v
    | some s =>
      have hs_dec := List.find?_some hFind
      have hs : ((msSlitVerts αs)[s.val]'s.isLt).2.2 = v := of_decide_eq_true hs_dec
      dsimp only [msPi]
      have hNotLt : ¬ (Fin.natAdd n_V s).val < n_V := by
        simp [Fin.natAdd]
      simp only [hNotLt, ↓reduceDIte]
      have hSub : (Fin.natAdd n_V s).val - n_V = s.val := by
        simp [Fin.natAdd]
      have hGetEq : (msSlitVerts αs)[(Fin.natAdd n_V s).val - n_V]'(by
          have := (Fin.natAdd n_V s).isLt; omega) = (msSlitVerts αs)[s.val]'s.isLt :=
        hGet_congr (msSlitVerts αs) _ _ hSub
      rw [hGetEq]
      exact hs
  have hClone_of_not_arc : ∀ v : Fin n_V,
      (∀ j : Fin αs.length, v ∉ αs[j.val]'j.isLt) → msCloneL αs v = Fin.castAdd M_cl v := by
    intro v hNotArc
    dsimp only [msCloneL]
    have hNone : (List.finRange (msSlitVerts αs).length).find?
        (fun s => decide (((msSlitVerts αs)[s.val]'s.isLt).2.2 = v)) = none := by
      rw [List.find?_eq_none]
      intro s _ hDec
      have hsEq : ((msSlitVerts αs)[s.val]'s.isLt).2.2 = v := of_decide_eq_true hDec
      have hMemSv : (msSlitVerts αs)[s.val]'s.isLt ∈
          (List.finRange αs.length).flatMap (fun j =>
            (List.finRange (αs[j.val]'j.isLt).length).map
              (fun k => (j, k.val, (αs[j.val]'j.isLt)[k.val]'k.isLt))) :=
        List.getElem_mem _
      rcases List.mem_flatMap.mp hMemSv with ⟨j, _, hMemJ⟩
      rcases List.mem_map.mp hMemJ with ⟨k, _, hEqTup⟩
      rw [← hEqTup] at hsEq
      exact hNotArc j (hsEq ▸ List.getElem_mem _)
    rw [hNone]
  have hClone_of_arc : ∀ (j : Fin αs.length) (v : Fin n_V),
      v ∈ αs[j.val]'j.isLt → n_V ≤ (msCloneL αs v).val := by
    intro j v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hMemSv : (j, k, (αs[j.val]'j.isLt)[k]'hk) ∈ msSlitVerts αs := by
      dsimp only [msSlitVerts]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩⟩
    rcases List.mem_iff_getElem.mp hMemSv with ⟨idx, hidx, hEqSv⟩
    dsimp only [msCloneL]
    cases hFind : (List.finRange (msSlitVerts αs).length).find?
        (fun s => decide (((msSlitVerts αs)[s.val]'s.isLt).2.2 = (αs[j.val]'j.isLt)[k]'hk)) with
    | some s =>
      simp [Fin.natAdd]
    | none =>
      exfalso
      have hFalse := List.find?_eq_none.mp hFind ⟨idx, hidx⟩ (List.mem_finRange _)
      exact hFalse (decide_eq_true (by rw [hEqSv]))

  have hArc_mem_bot : ∀ (j : Fin αs.length) (v : Fin n_V),
      v ∈ αs[j.val]'j.isLt → v ∈ c_bot → v = cycGet c_bot hBot (m_bot j) := by
    intro j v hvArc hvBot
    have hLenJ := hArcLen j
    rcases List.mem_iff_getElem.mp hvArc with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact hEnd_bot j hk
    · exfalso
      have hk_pos : 0 < k := by omega
      by_cases hkLast : k + 1 < (αs[j.val]'j.isLt).length
      · exact (hArcInt j ⟨k, hk⟩ hk_pos hkLast).1 hvBot
      · have hkEq : k = (αs[j.val]'j.isLt).length - 1 := by omega
        have hEqLast : (αs[j.val]'j.isLt)[k]'hk =
            (αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'(by omega) :=
          hGet_congr _ _ _ hkEq
        rw [hEqLast, hEnd_top j (by omega)] at hvBot
        have hvTopRev : cycGet c_top.reverse hRev_top (m_top j) ∈ c_top.reverse :=
          hCycGet_mem c_top.reverse hRev_top (m_top j)
        exact hBotTopDisj _ hvBot (List.mem_reverse.mp hvTopRev)

  have hArc_mem_top : ∀ (j : Fin αs.length) (v : Fin n_V),
      v ∈ αs[j.val]'j.isLt → v ∈ c_top → v = cycGet c_top.reverse hRev_top (m_top j) := by
    intro j v hvArc hvTop
    have hLenJ := hArcLen j
    rcases List.mem_iff_getElem.mp hvArc with ⟨k, hk, rfl⟩
    by_cases hkLast : k + 1 < (αs[j.val]'j.isLt).length
    · exfalso
      by_cases hk0 : k = 0
      · subst hk0
        rw [hEnd_bot j hk] at hvTop
        exact hBotTopDisj _ (hCycGet_mem c_bot hBot (m_bot j)) hvTop
      · have hk_pos : 0 < k := by omega
        exact (hArcInt j ⟨k, hk⟩ hk_pos hkLast).2 hvTop
    · have hkEq : k = (αs[j.val]'j.isLt).length - 1 := by omega
      have hEqLast : (αs[j.val]'j.isLt)[k]'hk =
          (αs[j.val]'j.isLt)[(αs[j.val]'j.isLt).length - 1]'(by omega) :=
        hGet_congr _ _ _ hkEq
      rw [hEqLast]
      exact hEnd_top j (by omega)

  have hIntBot_not_arc : ∀ (i : Fin αs.length) (m : ℤ),
      m_bot i < m → m < m_hi_bot i → ∀ j : Fin αs.length, cycGet c_bot hBot m ∉ αs[j.val]'j.isLt := by
    intro i m hmLo hmHi j hMem
    have hEq := hArc_mem_bot j _ hMem (hCycGet_mem c_bot hBot m)
    have hBi := hBotBounds i
    have hBj := hBotBounds j
    have hmEq : m = m_bot j :=
      hCycGet_inj c_bot hBot hBotNodup m (m_bot j) (by omega) (by omega) hEq
    by_cases hji : j ≤ i
    · have : m_bot j ≤ m_bot i := hMono_bot.monotone hji
      omega
    · have hij : i < j := lt_of_not_ge hji
      have hSep := hBotSep i j hij
      omega

  have hIntTop_not_arc : ∀ (i : Fin αs.length) (m : ℤ),
      m_top i < m → m < m_hi_top i →
      ∀ j : Fin αs.length, cycGet c_top.reverse hRev_top m ∉ αs[j.val]'j.isLt := by
    intro i m hmLo hmHi j hMem
    have hMemTop : cycGet c_top.reverse hRev_top m ∈ c_top :=
      List.mem_reverse.mp (hCycGet_mem c_top.reverse hRev_top m)
    have hEq := hArc_mem_top j _ hMem hMemTop
    have hBi := hTopBounds i
    have hBj := hTopBounds j
    have hRevNd : c_top.reverse.Nodup := List.nodup_reverse.mpr hTopNodup
    have hLenRev : (c_top.reverse.length : ℤ) = (c_top.length : ℤ) := by simp
    have hmEq : m = m_top j :=
      hCycGet_inj c_top.reverse hRev_top hRevNd m (m_top j) (by omega) (by omega) hEq
    by_cases hji : j ≤ i
    · have : m_top j ≤ m_top i := hMono_top.monotone hji
      omega
    · have hij : i < j := lt_of_not_ge hji
      have hSep := hTopSep i j hij
      omega

  
  let K₁ : Fin αs.length → List (Fin n_slit) := fun i =>
    (αs[(nxt i).val]'(nxt i).isLt).dropLast.map (msCloneL αs)
  let K₂ : Fin αs.length → List (Fin n_slit) := fun i =>
    [msCloneL αs (cycGet c_top.reverse hRev_top (m_hi_top i))]
  let K₃ : Fin αs.length → List (Fin n_slit) := fun i =>
    (List.range ((m_hi_top i - m_top i).toNat - 1)).map
      (fun r : ℕ => Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_hi_top i - ((r + 1 : ℕ) : ℤ))))
  let K₄ : Fin αs.length → List (Fin n_slit) := fun i =>
    (αs[i.val]'i.isLt).reverse.dropLast.map (Fin.castAdd M_cl)
  let K₅ : Fin αs.length → List (Fin n_slit) := fun i =>
    (List.range (m_hi_bot i - m_bot i).toNat).map
      (fun r : ℕ => Fin.castAdd M_cl (cycGet c_bot hBot (m_bot i + (r : ℤ))))

  have hCycSlit_eq : ∀ i : Fin αs.length,
      cyc_slit i = K₁ i ++ K₂ i ++ K₃ i ++ K₄ i ++ K₅ i := by
    intro i
    dsimp only [cyc_slit, msStripCycSlit, K₁, K₂, K₃, K₄, K₅, nxt, m_hi_bot,
      m_hi_top, hRev_top, M_cl]
    rw [hCoeMap]

  
  have hTier1_mem : ∀ (i : Fin αs.length) {u : Fin n_slit},
      u ∈ K₁ i ++ K₂ i → n_V ≤ u.val ∧ msPi αs u ∈ αs[(nxt i).val]'(nxt i).isLt := by
    intro i u hu
    rcases List.mem_append.mp hu with hk1 | hk2
    · rcases List.mem_map.mp hk1 with ⟨v, hvDrop, rfl⟩
      have hvArc : v ∈ αs[(nxt i).val]'(nxt i).isLt :=
        (List.dropLast_sublist _).subset hvDrop
      exact ⟨hClone_of_arc (nxt i) v hvArc, by rw [hPi_clone]; exact hvArc⟩
    · simp only [K₂, List.mem_singleton] at hk2
      subst hk2
      have hTopEnd := (hTopBounds i).2.2.2.2
      have hvArc : cycGet c_top.reverse hRev_top (m_hi_top i) ∈ αs[(nxt i).val]'(nxt i).isLt := by
        rw [hTopEnd]
        exact List.getElem_mem _
      exact ⟨hClone_of_arc (nxt i) _ hvArc, by rw [hPi_clone]; exact hvArc⟩

  have hTier2_lt : ∀ (i : Fin αs.length) {u : Fin n_slit},
      u ∈ K₃ i ++ K₄ i ++ K₅ i → u.val < n_V := by
    intro i u hu
    rcases List.mem_append.mp hu with hk34 | hk5
    · rcases List.mem_append.mp hk34 with hk3 | hk4
      · rcases List.mem_map.mp hk3 with ⟨r, _, rfl⟩
        simp only [Fin.val_castAdd]
        exact (cycGet c_top.reverse hRev_top _).isLt
      · rcases List.mem_map.mp hk4 with ⟨v, _, rfl⟩
        simp only [Fin.val_castAdd]
        exact v.isLt
    · rcases List.mem_map.mp hk5 with ⟨r, _, rfl⟩
      simp only [Fin.val_castAdd]
      exact (cycGet c_bot hBot _).isLt

  have hK3_props : ∀ (i : Fin αs.length) {u : Fin n_slit},
      u ∈ K₃ i →
      msPi αs u ∈ c_top ∧
      (∀ j : Fin αs.length, msPi αs u ∉ αs[j.val]'j.isLt) ∧
      ∃ r : ℕ, r < (m_hi_top i - m_top i).toNat - 1 ∧
        msPi αs u = cycGet c_top.reverse hRev_top (m_hi_top i - ((r + 1 : ℕ) : ℤ)) := by
    intro i u hu
    rcases List.mem_map.mp hu with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    rw [hPi_cast]
    let m : ℤ := m_hi_top i - ((r + 1 : ℕ) : ℤ)
    have hBi := hTopBounds i
    have hmLo : m_top i < m := by omega
    have hmHi : m < m_hi_top i := by omega
    refine ⟨List.mem_reverse.mp (hCycGet_mem c_top.reverse hRev_top m),
      hIntTop_not_arc i m hmLo hmHi, r, hr, rfl⟩

  have hK4_props : ∀ (i : Fin αs.length) {u : Fin n_slit},
      u ∈ K₄ i → msPi αs u ∈ αs[i.val]'i.isLt ∧ msPi αs u ∉ c_bot := by
    intro i u hu
    have hLenI := hArcLen i
    rcases List.mem_map.mp hu with ⟨v, hvDrop, rfl⟩
    rw [hPi_cast]
    let α := αs[i.val]'i.isLt
    rcases List.mem_iff_getElem.mp hvDrop with ⟨q, hq, hEqV⟩
    have hLenDrop : α.reverse.dropLast.length = α.length - 1 := by
      rw [List.length_dropLast, List.length_reverse]
    have hq_lt : q < α.length - 1 := hLenDrop ▸ hq
    have hDropGet : α.reverse.dropLast[q]'hq = α.reverse[q]'(by rw [List.length_reverse]; omega) :=
      List.getElem_dropLast hq
    rw [hDropGet, List.getElem_reverse] at hEqV
    let k : ℕ := α.length - 1 - q
    have hk_lt : k < α.length := by omega
    have hk_pos : 0 < k := by omega
    have hv_eq : v = α[k]'hk_lt := hEqV.symm
    refine ⟨hv_eq ▸ List.getElem_mem hk_lt, ?_⟩
    intro hvBot
    rw [hv_eq] at hvBot
    by_cases hkLast : k + 1 < α.length
    · exact (hArcInt i ⟨k, hk_lt⟩ hk_pos hkLast).1 hvBot
    · have hkEq : k = α.length - 1 := by omega
      have hEqLast : α[k]'hk_lt = α[α.length - 1]'(by dsimp only [α]; omega) :=
        hGet_congr α _ _ hkEq
      rw [hEqLast, hEnd_top i (by omega)] at hvBot
      exact hBotTopDisj _ hvBot
        (List.mem_reverse.mp (hCycGet_mem c_top.reverse hRev_top (m_top i)))

  have hK5_props : ∀ (i : Fin αs.length) {u : Fin n_slit},
      u ∈ K₅ i →
      msPi αs u ∈ c_bot ∧
      ∃ r : ℕ, r < (m_hi_bot i - m_bot i).toNat ∧
        msPi αs u = cycGet c_bot hBot (m_bot i + (r : ℤ)) := by
    intro i u hu
    rcases List.mem_map.mp hu with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    rw [hPi_cast]
    exact ⟨hCycGet_mem c_bot hBot _, r, hr, rfl⟩

  
  have hNxt_ne_self : ∀ i : Fin αs.length, nxt i ≠ i := by
    intro i hEq
    have hVal : (i.val + 1) % αs.length = i.val := congrArg Fin.val hEq
    by_cases hlt : i.val + 1 < αs.length
    · rw [Nat.mod_eq_of_lt hlt] at hVal
      omega
    · have hi : i.val + 1 = αs.length := by have := i.isLt; omega
      rw [hi, Nat.mod_self] at hVal
      omega

  have hConj1 : ∀ i : Fin αs.length, 3 ≤ (cyc_slit i).length ∧ (cyc_slit i).Nodup := by
    intro i
    have hLen3 : 3 ≤ (cyc_slit i).length := by
      rw [hCycSlit_eq i]
      simp only [List.length_append, K₁, K₂, K₃, K₄, K₅, List.length_map, List.length_dropLast,
        List.length_singleton, List.length_range, List.length_reverse]
      have hL1 := hArcLen (nxt i)
      have hL2 := hArcLen i
      have hB1 := (hBotBounds i).2.1
      have hT1 := (hTopBounds i).2.1
      omega
    refine ⟨hLen3, List.Nodup.of_map (msPi αs) ?_⟩
    let Q₁ : List (Fin n_V) := ((K₁ i ++ K₂ i)).map (msPi αs)
    let Q₂ : List (Fin n_V) := (K₃ i).map (msPi αs)
    let Q₃ : List (Fin n_V) := (K₄ i).map (msPi αs)
    let Q₄ : List (Fin n_V) := (K₅ i).map (msPi αs)
    have hMapEq : (cyc_slit i).map (msPi αs) = (Q₁ ++ Q₂) ++ (Q₃ ++ Q₄) := by
      rw [hCycSlit_eq i]
      simp only [Q₁, Q₂, Q₃, Q₄, List.map_append, List.append_assoc]
    rw [hMapEq]
    have hQ1_eq : Q₁ = αs[(nxt i).val]'(nxt i).isLt := by
      let α_R := αs[(nxt i).val]'(nxt i).isLt
      have hLenR : 2 ≤ α_R.length := hArcLen (nxt i)
      have hαR_ne : α_R ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hLastEq : cycGet c_top.reverse hRev_top (m_hi_top i) = α_R.getLast hαR_ne := by
        rw [(hTopBounds i).2.2.2.2, List.getLast_eq_getElem]
      dsimp only [Q₁, K₁, K₂]
      rw [List.map_append, List.map_map, List.map_singleton, hPi_clone, hLastEq]
      have hComp : (msPi αs ∘ msCloneL αs) = id := funext hPi_clone
      rw [hComp, List.map_id]
      exact List.dropLast_append_getLast hαR_ne
    have hQ1_nd : Q₁.Nodup := by
      rw [hQ1_eq]
      exact hArcNodup (nxt i)
    have hQ2_nd : Q₂.Nodup := by
      dsimp only [Q₂, K₃]
      rw [List.map_map]
      refine hNodup_range_map _ _ ?_
      intro r₁ hr₁ r₂ hr₂ hEq
      dsimp only [Function.comp_apply] at hEq
      rw [hPi_cast, hPi_cast] at hEq
      have hT := hTopBounds i
      have hRevNd : c_top.reverse.Nodup := List.nodup_reverse.mpr hTopNodup
      have hLenRev : (c_top.reverse.length : ℤ) = (c_top.length : ℤ) := by simp
      have hEqZ : m_hi_top i - ((r₁ + 1 : ℕ) : ℤ) = m_hi_top i - ((r₂ + 1 : ℕ) : ℤ) :=
        hCycGet_inj c_top.reverse hRev_top hRevNd _ _ (by omega) (by omega) hEq
      omega
    have hQ3_nd : Q₃.Nodup := by
      dsimp only [Q₃, K₄]
      rw [List.map_map]
      have hComp : (msPi αs ∘ Fin.castAdd M_cl) = id := funext hPi_cast
      rw [hComp, List.map_id]
      exact (List.nodup_reverse.mpr (hArcNodup i)).sublist (List.dropLast_sublist _)
    have hQ4_nd : Q₄.Nodup := by
      dsimp only [Q₄, K₅]
      rw [List.map_map]
      refine hNodup_range_map _ _ ?_
      intro r₁ hr₁ r₂ hr₂ hEq
      dsimp only [Function.comp_apply] at hEq
      rw [hPi_cast, hPi_cast] at hEq
      have hB := hBotBounds i
      have hEqZ : m_bot i + (r₁ : ℤ) = m_bot i + (r₂ : ℤ) :=
        hCycGet_inj c_bot hBot hBotNodup _ _ (by omega) (by omega) hEq
      omega
    have hNd12 : (Q₁ ++ Q₂).Nodup := by
      refine List.nodup_append'.mpr ⟨hQ1_nd, hQ2_nd, ?_⟩
      intro v hv1 hv2
      rw [hQ1_eq] at hv1
      rcases List.mem_map.mp hv2 with ⟨u, hu, rfl⟩
      exact (hK3_props i hu).2.1 (nxt i) hv1
    have hNd34 : (Q₃ ++ Q₄).Nodup := by
      refine List.nodup_append'.mpr ⟨hQ3_nd, hQ4_nd, ?_⟩
      intro v hv3 hv4
      rcases List.mem_map.mp hv3 with ⟨u₃, hu₃, rfl⟩
      rcases List.mem_map.mp hv4 with ⟨u₄, hu₄, hEqPi⟩
      exact (hK4_props i hu₃).2 (hEqPi ▸ (hK5_props i hu₄).1)
    refine List.nodup_append'.mpr ⟨hNd12, hNd34, ?_⟩
    intro v hv12 hv34
    rcases List.mem_append.mp hv12 with hv1 | hv2 <;>
      rcases List.mem_append.mp hv34 with hv3 | hv4
    · rw [hQ1_eq] at hv1
      rcases List.mem_map.mp hv3 with ⟨u₃, hu₃, rfl⟩
      exact hArcDisj (nxt i) i (hNxt_ne_self i) _ hv1 (hK4_props i hu₃).1
    · rw [hQ1_eq] at hv1
      rcases List.mem_map.mp hv4 with ⟨u₄, hu₄, rfl⟩
      obtain ⟨_, r, hr, hEqBot⟩ := hK5_props i hu₄
      rw [hEqBot] at hv1
      by_cases hr0 : r = 0
      · subst hr0
        have hAdd0 : m_bot i + ((0 : ℕ) : ℤ) = m_bot i := by simp
        rw [hAdd0, ← hEnd_bot i (by have := hArcLen i; omega)] at hv1
        exact hArcDisj i (nxt i) (hNxt_ne_self i).symm _ (List.getElem_mem _) hv1
      · have hB := (hBotBounds i).2.1
        exact hIntBot_not_arc i (m_bot i + (r : ℤ)) (by omega) (by omega) (nxt i) hv1
    · rcases List.mem_map.mp hv2 with ⟨u₂, hu₂, rfl⟩
      rcases List.mem_map.mp hv3 with ⟨u₃, hu₃, hEqPi⟩
      exact (hK3_props i hu₂).2.1 i (hEqPi ▸ (hK4_props i hu₃).1)
    · rcases List.mem_map.mp hv2 with ⟨u₂, hu₂, rfl⟩
      rcases List.mem_map.mp hv4 with ⟨u₄, hu₄, hEqPi⟩
      exact hBotTopDisj _ (hEqPi ▸ (hK5_props i hu₄).1) (hK3_props i hu₂).1

  have hMem5 : ∀ {α : Type} {w : α} {L₁ L₂ L₃ L₄ L₅ : List α},
      w ∈ L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₅ → w ∈ L₁ ++ L₂ ∨ w ∈ L₃ ++ L₄ ++ L₅ := by
    intro α w L₁ L₂ L₃ L₄ L₅ hw
    rcases List.mem_append.mp hw with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · exact Or.inl h12
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h3))
      · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h4))
    · exact Or.inr (List.mem_append_right _ h5)

  have hConj2 : ∀ i i' : Fin αs.length, i ≠ i' → ∀ u ∈ cyc_slit i, u ∉ cyc_slit i' := by
    intro i i' hNe u hui hui'
    rw [hCycSlit_eq i] at hui
    rw [hCycSlit_eq i'] at hui'
    rcases hMem5 hui with hi1 | hi2 <;> rcases hMem5 hui' with hi'1 | hi'2
    · obtain ⟨_, hMem1⟩ := hTier1_mem i hi1
      obtain ⟨_, hMem2⟩ := hTier1_mem i' hi'1
      have hNxtNe : nxt i ≠ nxt i' := fun hEq => hNe (hNxt_inj hEq)
      exact hArcDisj (nxt i) (nxt i') hNxtNe _ hMem1 hMem2
    · have h1 := (hTier1_mem i hi1).1
      have h2 := hTier2_lt i' hi'2
      omega
    · have h1 := hTier2_lt i hi2
      have h2 := (hTier1_mem i' hi'1).1
      omega
    · rcases List.mem_append.mp hi2 with hk34_i | hk5_i
      · rcases List.mem_append.mp hk34_i with hk3_i | hk4_i
        · obtain ⟨hTop_u, hNoArc_u, r₁, hr₁, hEq1⟩ := hK3_props i hk3_i
          rcases List.mem_append.mp hi'2 with hk34_i' | hk5_i'
          · rcases List.mem_append.mp hk34_i' with hk3_i' | hk4_i'
            · obtain ⟨_, _, r₂, hr₂, hEq2⟩ := hK3_props i' hk3_i'
              have hBi := hTopBounds i
              have hBi' := hTopBounds i'
              have hRevNd : c_top.reverse.Nodup := List.nodup_reverse.mpr hTopNodup
              have hLenRev : (c_top.reverse.length : ℤ) = (c_top.length : ℤ) := by simp
              have hEqZ : m_hi_top i - ((r₁ + 1 : ℕ) : ℤ) = m_hi_top i' - ((r₂ + 1 : ℕ) : ℤ) :=
                hCycGet_inj c_top.reverse hRev_top hRevNd _ _ (by omega) (by omega)
                  (hEq1.symm.trans hEq2)
              rcases lt_or_gt_of_ne hNe with hlt | hgt
              · have := hTopSep i i' hlt; omega
              · have := hTopSep i' i hgt; omega
            · exact hNoArc_u i' (hK4_props i' hk4_i').1
          · exact hBotTopDisj _ (hK5_props i' hk5_i').1 hTop_u
        · obtain ⟨hArc_i, hNotBot_i⟩ := hK4_props i hk4_i
          rcases List.mem_append.mp hi'2 with hk34_i' | hk5_i'
          · rcases List.mem_append.mp hk34_i' with hk3_i' | hk4_i'
            · exact (hK3_props i' hk3_i').2.1 i hArc_i
            · exact hArcDisj i i' hNe _ hArc_i (hK4_props i' hk4_i').1
          · exact hNotBot_i (hK5_props i' hk5_i').1
      · obtain ⟨hBot_i, r₁, hr₁, hEq1⟩ := hK5_props i hk5_i
        rcases List.mem_append.mp hi'2 with hk34_i' | hk5_i'
        · rcases List.mem_append.mp hk34_i' with hk3_i' | hk4_i'
          · exact hBotTopDisj _ hBot_i (hK3_props i' hk3_i').1
          · exact (hK4_props i' hk4_i').2 hBot_i
        · obtain ⟨_, r₂, hr₂, hEq2⟩ := hK5_props i' hk5_i'
          have hBi := hBotBounds i
          have hBi' := hBotBounds i'
          have hEqZ : m_bot i + (r₁ : ℤ) = m_bot i' + (r₂ : ℤ) :=
            hCycGet_inj c_bot hBot hBotNodup _ _ (by omega) (by omega) (hEq1.symm.trans hEq2)
          rcases lt_or_gt_of_ne hNe with hlt | hgt
          · have := hBotSep i i' hlt; omega
          · have := hBotSep i' i hgt; omega

  
  have hGet_cycEdge : ∀ {α : Type} (L : List α) (k : ℕ) (hk1 : k < (cycEdgeList L).length)
      (hk : k < L.length),
      (cycEdgeList L)[k]'hk1 =
        (L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
    intro α L k hk1 hk
    simp [cycEdgeList]

  have hGet_linFan : ∀ {α : Type} (L : List α) (k : ℕ) (hk1 : k < (combLinFanArrows L).length)
      (hk : k + 1 < L.length),
      (combLinFanArrows L)[k]'hk1 =
        (L[k]'(by omega), L[k + 1]'hk) := by
    intro α L k hk1 hk
    simp [combLinFanArrows]

  have hCycEdge_eq_lin : ∀ {α : Type} (L : List α) (hL : 0 < L.length),
      cycEdgeList L = combLinFanArrows (L ++ [L[0]'hL]) := by
    intro α L hL
    apply List.ext_getElem
    · simp [cycEdgeList, combLinFanArrows]
    · intro k hk1 hk2
      have hk : k < L.length := by simpa [cycEdgeList] using hk1
      rw [hGet_cycEdge L k hk1 hk, hGet_linFan (L ++ [L[0]'hL]) k hk2 (by simp; omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · exact (List.getElem_append_left hk).symm
      · by_cases hk1_lt : k + 1 < L.length
        · rw [List.getElem_append_left hk1_lt]
          exact hGet_congr L _ _ (Nat.mod_eq_of_lt hk1_lt)
        · have hkEq : k + 1 = L.length := by omega
          rw [List.getElem_append_right (by omega)]
          have hSub0 : k + 1 - L.length = 0 := by omega
          have hMod0 : (k + 1) % L.length = 0 := by rw [hkEq, Nat.mod_self]
          have hSing : ([L[0]'hL])[k + 1 - L.length]'(by simp; omega) = L[0]'hL := by
            simp [hSub0]
          rw [hSing]
          exact hGet_congr L _ _ hMod0

  have hLin_append : ∀ {α : Type} (A Q : List α) (hQ : 0 < Q.length),
      combLinFanArrows (A ++ Q) = combLinFanArrows (A ++ [Q[0]'hQ]) ++ combLinFanArrows Q := by
    intro α A Q hQ
    apply List.ext_getElem
    · simp only [combLinFanArrows, List.length_append, List.length_map, List.length_finRange,
        List.length_singleton]
      omega
    · intro k hk1 hk2
      have hkAQ : k + 1 < (A ++ Q).length := by
        simp only [combLinFanArrows, List.length_map, List.length_finRange, List.length_append] at hk1 ⊢
        omega
      rw [hGet_linFan (A ++ Q) k hk1 hkAQ]
      by_cases hkA : k < A.length
      · have hkL : k < (combLinFanArrows (A ++ [Q[0]'hQ])).length := by
          simp [combLinFanArrows, hkA]
        rw [List.getElem_append_left hkL]
        rw [hGet_linFan (A ++ [Q[0]'hQ]) k hkL (by simp; omega)]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · rw [List.getElem_append_left hkA, List.getElem_append_left hkA]
        · by_cases hk1A : k + 1 < A.length
          · rw [List.getElem_append_left hk1A, List.getElem_append_left hk1A]
          · have hkEq : k + 1 = A.length := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have h0 : k + 1 - A.length = 0 := by omega
            have hR : ([Q[0]'hQ])[k + 1 - A.length]'(by simp; omega) = Q[0]'hQ := by simp [h0]
            rw [hR]
            exact hGet_congr Q _ _ h0
      · have hLenL : (combLinFanArrows (A ++ [Q[0]'hQ])).length = A.length := by
          simp [combLinFanArrows]
        have hkNotL : (combLinFanArrows (A ++ [Q[0]'hQ])).length ≤ k := by omega
        rw [List.getElem_append_right hkNotL]
        have hkQ : (k - (combLinFanArrows (A ++ [Q[0]'hQ])).length) + 1 < Q.length := by
          rw [List.length_append] at hkAQ
          omega
        rw [hGet_linFan Q _ _ hkQ]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · rw [List.getElem_append_right (by omega)]
          exact hGet_congr Q _ _ (by omega)
        · rw [List.getElem_append_right (by omega)]
          exact hGet_congr Q _ _ (by omega)

  have hLin_map : ∀ {α β : Type} (L : List α) (f : α → β),
      combLinFanArrows (L.map f) = (combLinFanArrows L).map (fun e => (f e.1, f e.2)) := by
    intro α β L f
    apply List.ext_getElem
    · simp [combLinFanArrows]
    · intro k hk1 hk2
      simp [combLinFanArrows]

  let B₁ : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun i =>
    (combLinFanArrows (αs[(nxt i).val]'(nxt i).isLt)).map (fun e => (msCloneL αs e.1, msCloneL αs e.2))
  let B₂ : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun i =>
    (E_top i).map (fun e => (msCloneL αs e.1, Fin.castAdd M_cl e.2))
  let B₃ : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun i =>
    (combLinFanArrows (αs[i.val]'i.isLt).reverse).map (fun e => (Fin.castAdd M_cl e.1, Fin.castAdd M_cl e.2))
  let B₄ : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun i =>
    (E_bot i).map (fun e => (Fin.castAdd M_cl e.1, msCloneL αs e.2))

  have hCycEdges_split : ∀ i : Fin αs.length,
      cycEdgeList (cyc_slit i) = B₁ i ++ B₂ i ++ B₃ i ++ B₄ i := by
    intro i
    let P₁ := K₁ i
    let P₂ := K₂ i ++ K₃ i
    let P₃ := K₄ i
    let P₄ := K₅ i
    have hP_eq : cyc_slit i = P₁ ++ P₂ ++ P₃ ++ P₄ := by
      rw [hCycSlit_eq i]
      simp only [P₁, P₂, P₃, P₄, List.append_assoc]
    have hLenP₁ : 0 < P₁.length := by
      dsimp only [P₁, K₁]
      rw [List.length_map, List.length_dropLast]
      have := hArcLen (nxt i)
      omega
    have hLenP₂ : P₂.length = (m_hi_top i - m_top i).toNat := by
      dsimp only [P₂, K₂, K₃]
      rw [List.length_append, List.length_singleton, List.length_map, List.length_range]
      have := (hTopBounds i).2.1
      omega
    have hPosP₂ : 0 < P₂.length := by
      rw [hLenP₂]
      have := (hTopBounds i).2.1
      omega
    have hLenP₃ : 0 < P₃.length := by
      dsimp only [P₃, K₄]
      rw [List.length_map, List.length_dropLast, List.length_reverse]
      have := hArcLen i
      omega
    have hLenP₄ : P₄.length = (m_hi_bot i - m_bot i).toNat := by
      dsimp only [P₄, K₅]
      rw [List.length_map, List.length_range]
    have hPosP₄ : 0 < P₄.length := by
      rw [hLenP₄]
      have := (hBotBounds i).2.1
      omega
    have hPosAll : 0 < (P₁ ++ P₂ ++ P₃ ++ P₄).length := by
      simp only [List.length_append]
      omega
    have hHeadAll : (P₁ ++ P₂ ++ P₃ ++ P₄)[0]'hPosAll = P₁[0]'hLenP₁ := by
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_left (by simp; omega)]
      exact List.getElem_append_left hLenP₁
    rw [hP_eq, hCycEdge_eq_lin _ hPosAll, hHeadAll]
    have hStep4 : combLinFanArrows ((P₁ ++ P₂ ++ P₃ ++ P₄) ++ [P₁[0]'hLenP₁]) =
        combLinFanArrows (P₁ ++ P₂ ++ P₃ ++ [P₄[0]'hPosP₄]) ++
          combLinFanArrows (P₄ ++ [P₁[0]'hLenP₁]) := by
      rw [List.append_assoc (P₁ ++ P₂ ++ P₃) P₄ [P₁[0]'hLenP₁]]
      rw [hLin_append (P₁ ++ P₂ ++ P₃) (P₄ ++ [P₁[0]'hLenP₁]) (by simp)]
      have hH4 : (P₄ ++ [P₁[0]'hLenP₁])[0]'(by simp) = P₄[0]'hPosP₄ :=
        List.getElem_append_left hPosP₄
      rw [hH4]
    have hStep3 : combLinFanArrows (P₁ ++ P₂ ++ P₃ ++ [P₄[0]'hPosP₄]) =
        combLinFanArrows (P₁ ++ P₂ ++ [P₃[0]'hLenP₃]) ++
          combLinFanArrows (P₃ ++ [P₄[0]'hPosP₄]) := by
      rw [List.append_assoc (P₁ ++ P₂) P₃ [P₄[0]'hPosP₄]]
      rw [hLin_append (P₁ ++ P₂) (P₃ ++ [P₄[0]'hPosP₄]) (by simp)]
      have hH3 : (P₃ ++ [P₄[0]'hPosP₄])[0]'(by simp) = P₃[0]'hLenP₃ :=
        List.getElem_append_left hLenP₃
      rw [hH3]
    have hStep2 : combLinFanArrows (P₁ ++ P₂ ++ [P₃[0]'hLenP₃]) =
        combLinFanArrows (P₁ ++ [P₂[0]'hPosP₂]) ++
          combLinFanArrows (P₂ ++ [P₃[0]'hLenP₃]) := by
      rw [List.append_assoc P₁ P₂ [P₃[0]'hLenP₃]]
      rw [hLin_append P₁ (P₂ ++ [P₃[0]'hLenP₃]) (by simp)]
      have hH2 : (P₂ ++ [P₃[0]'hLenP₃])[0]'(by simp) = P₂[0]'hPosP₂ :=
        List.getElem_append_left hPosP₂
      rw [hH2]
    rw [hStep4, hStep3, hStep2]
    simp only [List.append_assoc]
    
    have hSeg1 : combLinFanArrows (P₁ ++ [P₂[0]'hPosP₂]) = B₁ i := by
      let α_R := αs[(nxt i).val]'(nxt i).isLt
      have hLenR : 2 ≤ α_R.length := hArcLen (nxt i)
      have hαR_ne : α_R ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP2_0 : P₂[0]'hPosP₂ = msCloneL αs (α_R.getLast hαR_ne) := by
        dsimp only [P₂, K₂, K₃]
        rw [List.getElem_append_left (by simp)]
        simp only [List.getElem_cons_zero]
        rw [(hTopBounds i).2.2.2.2, List.getLast_eq_getElem]
      have hList1 : P₁ ++ [P₂[0]'hPosP₂] = α_R.map (msCloneL αs) := by
        rw [hP2_0]
        dsimp only [P₁, K₁]
        rw [← List.map_singleton, ← List.map_append, List.dropLast_append_getLast hαR_ne]
      rw [hList1, hLin_map]
    
    have hSeg2 : combLinFanArrows (P₂ ++ [P₃[0]'hLenP₃]) = B₂ i := by
      have hP3_0 : P₃[0]'hLenP₃ = Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_top i)) := by
        dsimp only [P₃, K₄]
        let α_L := αs[i.val]'i.isLt
        have hLenL : 2 ≤ α_L.length := hArcLen i
        rw [List.getElem_map]
        congr 1
        have hDrop0 : α_L.reverse.dropLast[0]'(by
            rw [List.length_dropLast, List.length_reverse]; omega) =
            α_L.reverse[0]'(by rw [List.length_reverse]; omega) :=
          List.getElem_dropLast _
        rw [hDrop0, List.getElem_reverse]
        have hIdx : α_L.length - 1 - 0 = α_L.length - 1 := by omega
        have hEqG : α_L[α_L.length - 1 - 0]'(by omega) =
            α_L[α_L.length - 1]'(by omega) := hGet_congr α_L _ _ hIdx
        rw [hEqG]
        exact hEnd_top i (by have := hArcLen i; omega)
      have hP2_get : ∀ (r : ℕ) (hr : r < P₂.length),
          P₂[r]'hr = msCloneL αs (cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ))) ∧
            (0 < r → P₂[r]'hr =
              Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ)))) := by
        intro r hr
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
          dsimp only [P₂, K₂, K₃]
          rw [List.getElem_append_left (by simp)]
          simp
        · have hrK3 : r - 1 < (K₃ i).length := by
            dsimp only [K₃]
            rw [List.length_map, List.length_range]
            rw [hLenP₂] at hr
            omega
          have hVal : P₂[r]'hr =
              Fin.castAdd M_cl (cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ))) := by
            dsimp only [P₂]
            rw [List.getElem_append_right (by dsimp [K₂]; omega)]
            have hK2Len : (K₂ i).length = 1 := rfl
            have hGetK3 : (K₃ i)[r - (K₂ i).length]'(by omega) = (K₃ i)[r - 1]'hrK3 :=
              hGet_congr (K₃ i) _ _ (by rw [hK2Len])
            rw [hGetK3]
            dsimp only [K₃]
            rw [List.getElem_map, List.getElem_range]
            congr 2
            omega
          have hNotArc : ∀ j : Fin αs.length,
              cycGet c_top.reverse hRev_top (m_hi_top i - (r : ℤ)) ∉ αs[j.val]'j.isLt := by
            rw [hLenP₂] at hr
            have := (hTopBounds i).2.1
            exact hIntTop_not_arc i (m_hi_top i - (r : ℤ)) (by omega) (by omega)
          rw [hVal]
          exact ⟨(hClone_of_not_arc _ hNotArc).symm, fun _ => rfl⟩
      apply List.ext_getElem
      · simp only [combLinFanArrows, B₂, E_top, List.length_map, List.length_finRange,
          List.length_append, List.length_singleton, List.length_range, hLenP₂]
        omega
      · intro r hr1 hr2
        have hrP2 : r < P₂.length := by
          simpa [combLinFanArrows] using hr1
        rw [hGet_linFan (P₂ ++ [P₃[0]'hLenP₃]) r hr1 (by simp; omega)]
        simp only [B₂, E_top, List.getElem_map, List.getElem_range]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · rw [List.getElem_append_left hrP2]
          exact (hP2_get r hrP2).1
        · by_cases hr1_lt : r + 1 < P₂.length
          · rw [List.getElem_append_left hr1_lt]
            rw [(hP2_get (r + 1) hr1_lt).2 (by omega)]
            congr 2
            push_cast
            ring
          · have hrEq : r + 1 = P₂.length := by omega
            rw [List.getElem_append_right (by omega)]
            have hSub0 : r + 1 - P₂.length = 0 := by omega
            have hSing : ([P₃[0]'hLenP₃])[r + 1 - P₂.length]'(by simp; omega) = P₃[0]'hLenP₃ := by
              simp [hSub0]
            rw [hSing, hP3_0]
            congr 2
            have hB := (hTopBounds i).2.1
            have : (P₂.length : ℤ) = m_hi_top i - m_top i := by
              rw [hLenP₂]
              omega
            omega
    
    have hSeg3 : combLinFanArrows (P₃ ++ [P₄[0]'hPosP₄]) = B₃ i := by
      let α_L := αs[i.val]'i.isLt
      have hLenL : 2 ≤ α_L.length := hArcLen i
      have hRev_ne : α_L.reverse ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_reverse]; omega)
      have hP4_0 : P₄[0]'hPosP₄ = Fin.castAdd M_cl (α_L.reverse.getLast hRev_ne) := by
        dsimp only [P₄, K₅]
        rw [List.getElem_map, List.getElem_range]
        congr 1
        rw [List.getLast_eq_getElem]
        simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self]
        have hAdd0 : m_bot i + ((0 : ℕ) : ℤ) = m_bot i := by simp
        rw [hAdd0]
        exact (hEnd_bot i (by have := hArcLen i; omega)).symm
      have hList3 : P₃ ++ [P₄[0]'hPosP₄] = α_L.reverse.map (Fin.castAdd M_cl) := by
        rw [hP4_0]
        dsimp only [P₃, K₄]
        rw [← List.map_singleton, ← List.map_append, List.dropLast_append_getLast hRev_ne]
      rw [hList3, hLin_map]
    
    have hSeg4 : combLinFanArrows (P₄ ++ [P₁[0]'hLenP₁]) = B₄ i := by
      have hP1_0 : P₁[0]'hLenP₁ = msCloneL αs (cycGet c_bot hBot (m_hi_bot i)) := by
        dsimp only [P₁, K₁]
        let α_R := αs[(nxt i).val]'(nxt i).isLt
        have hLenR : 2 ≤ α_R.length := hArcLen (nxt i)
        rw [List.getElem_map]
        congr 1
        have hDrop0 : α_R.dropLast[0]'(by rw [List.length_dropLast]; omega) =
            α_R[0]'(by omega) := List.getElem_dropLast _
        rw [hDrop0]
        exact ((hBotBounds i).2.2.2.2).symm
      apply List.ext_getElem
      · simp only [combLinFanArrows, B₄, E_bot, List.length_map, List.length_finRange,
          List.length_append, List.length_singleton, List.length_range, hLenP₄]
        omega
      · intro r hr1 hr2
        have hrP4 : r < P₄.length := by
          simpa [combLinFanArrows] using hr1
        rw [hGet_linFan (P₄ ++ [P₁[0]'hLenP₁]) r hr1 (by simp; omega)]
        simp only [B₄, E_bot, List.getElem_map, List.getElem_range]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · rw [List.getElem_append_left hrP4]
          dsimp only [P₄, K₅]
          rw [List.getElem_map, List.getElem_range]
        · by_cases hr1_lt : r + 1 < P₄.length
          · rw [List.getElem_append_left hr1_lt]
            dsimp only [P₄, K₅]
            rw [List.getElem_map, List.getElem_range]
            have hr_lt_d : r + 1 < (m_hi_bot i - m_bot i).toNat := hLenP₄ ▸ hr1_lt
            have hB := (hBotBounds i).2.1
            have hNotArc : ∀ j : Fin αs.length,
                cycGet c_bot hBot (m_bot i + ((r + 1 : ℕ) : ℤ)) ∉ αs[j.val]'j.isLt :=
              hIntBot_not_arc i _ (by omega) (by omega)
            rw [← hClone_of_not_arc _ hNotArc]
            congr 2
            push_cast
            ring
          · have hrEq : r + 1 = P₄.length := by omega
            rw [List.getElem_append_right (by omega)]
            have hSub0 : r + 1 - P₄.length = 0 := by omega
            have hSing : ([P₁[0]'hLenP₁])[r + 1 - P₄.length]'(by simp; omega) = P₁[0]'hLenP₁ := by
              simp [hSub0]
            rw [hSing, hP1_0]
            congr 2
            have hB := (hBotBounds i).2.1
            have : (P₄.length : ℤ) = m_hi_bot i - m_bot i := by
              rw [hLenP₄]
              omega
            omega
    rw [hSeg1, hSeg2, hSeg3, hSeg4]

  
  have hFlatMap_append : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (xs.flatMap (fun x => f x ++ g x)).Perm (xs.flatMap f ++ xs.flatMap g) := by
    intro α β xs f g
    induction xs with
    | nil => exact List.Perm.refl _
    | cons a as ih =>
      simp only [List.flatMap_cons]
      have h1 : ((f a ++ g a) ++ as.flatMap (fun x => f x ++ g x)).Perm
          ((f a ++ g a) ++ (as.flatMap f ++ as.flatMap g)) :=
        List.Perm.append_left _ ih
      have h2 : ((f a ++ g a) ++ (as.flatMap f ++ as.flatMap g)) =
          f a ++ ((g a ++ as.flatMap f) ++ as.flatMap g) := by
        simp [List.append_assoc]
      have h3 : (f a ++ ((g a ++ as.flatMap f) ++ as.flatMap g)).Perm
          (f a ++ ((as.flatMap f ++ g a) ++ as.flatMap g)) :=
        List.Perm.append_left (f a)
          (List.Perm.append_right (as.flatMap g) List.perm_append_comm)
      have h4 : (f a ++ ((as.flatMap f ++ g a) ++ as.flatMap g)) =
          (f a ++ as.flatMap f) ++ (g a ++ as.flatMap g) := by
        simp [List.append_assoc]
      rw [h2] at h1
      rw [h4] at h3
      exact h1.trans h3

  have hFlatMap_perm_idx : ∀ {α β : Type} {xs ys : List α} (f : α → List β),
      xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f) := by
    intro α β xs ys f hPerm
    induction hPerm with
    | nil => exact List.Perm.refl _
    | cons x _ ih =>
      simp only [List.flatMap_cons]
      exact List.Perm.append_left (f x) ih
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

  have hFlatMap_perm_fn : ∀ {α β : Type} (xs : List α) {f g : α → List β},
      (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g) := by
    intro α β xs f g hFG
    induction xs with
    | nil => exact List.Perm.refl _
    | cons a as ih =>
      simp only [List.flatMap_cons]
      exact (hFG a List.mem_cons_self).append
        (ih (fun x hx => hFG x (List.mem_cons_of_mem a hx)))

  have hLin_rev : ∀ {α : Type} (L : List α),
      combLinFanArrows L.reverse = ((combLinFanArrows L).reverse).map Prod.swap := by
    intro α L
    apply List.ext_getElem
    · simp [combLinFanArrows]
    · intro k hk1 hk2
      have hkL : k + 1 < L.length := by
        simp only [combLinFanArrows, List.length_map, List.length_finRange, List.length_reverse] at hk1
        omega
      rw [hGet_linFan L.reverse k hk1 (by rw [List.length_reverse]; exact hkL)]
      simp only [List.getElem_map, List.getElem_reverse]
      have hLenLin : (combLinFanArrows L).length = L.length - 1 := by
        simp [combLinFanArrows]
      rw [hGet_linFan L ((combLinFanArrows L).length - 1 - k) _ (by omega)]
      simp only [Prod.swap]
      exact Prod.ext (hGet_congr L _ _ (by omega)) (hGet_congr L _ _ (by omega))

  have hConj3 : ((List.finRange αs.length).flatMap (fun i => cycEdgeList (cyc_slit i))).Perm
      (msModelBdryEdges c_bot c_top αs) := by
    have hEqFn : (List.finRange αs.length).flatMap (fun i => cycEdgeList (cyc_slit i)) =
        (List.finRange αs.length).flatMap (fun i => (B₁ i ++ B₂ i) ++ (B₃ i ++ B₄ i)) := by
      refine List.flatMap_congr fun i _ => ?_
      rw [hCycEdges_split i]
      simp [List.append_assoc]
    rw [hEqFn]
    have hSplit12_34 := hFlatMap_append (List.finRange αs.length)
      (fun i => B₁ i ++ B₂ i) (fun i => B₃ i ++ B₄ i)
    have hSplit12 := hFlatMap_append (List.finRange αs.length) B₁ B₂
    have hSplit34 := hFlatMap_append (List.finRange αs.length) B₃ B₄
    have hFour : ((List.finRange αs.length).flatMap (fun i => (B₁ i ++ B₂ i) ++ (B₃ i ++ B₄ i))).Perm
        (((List.finRange αs.length).flatMap B₁ ++ (List.finRange αs.length).flatMap B₂) ++
         ((List.finRange αs.length).flatMap B₃ ++ (List.finRange αs.length).flatMap B₄)) :=
      hSplit12_34.trans (hSplit12.append hSplit34)
    
    have hNxtPerm : ((List.finRange αs.length).map nxt).Perm (List.finRange αs.length) := by
      have hNdL : ((List.finRange αs.length).map nxt).Nodup :=
        (List.nodup_finRange αs.length).map hNxt_inj
      rw [List.perm_ext_iff_of_nodup hNdL (List.nodup_finRange αs.length)]
      intro j
      constructor
      · intro _; exact List.mem_finRange j
      · intro _
        exact List.mem_map.mpr ⟨prv j, List.mem_finRange _, hNxtPrv j⟩
    let F₁_blk : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun j =>
      (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (msCloneL αs e.1, msCloneL αs e.2))
    have hBlk1 : ((List.finRange αs.length).flatMap B₁).Perm ((List.finRange αs.length).flatMap F₁_blk) := by
      have hEqMap : (List.finRange αs.length).flatMap B₁ =
          ((List.finRange αs.length).map nxt).flatMap F₁_blk := by
        rw [List.flatMap_map]
      rw [hEqMap]
      exact hFlatMap_perm_idx F₁_blk hNxtPerm
    
    have hBlk2 : ((List.finRange αs.length).flatMap B₂).Perm
        ((cycEdgeList c_top).map (fun e => (msCloneL αs e.1, Fin.castAdd M_cl e.2))) := by
      dsimp only [B₂]
      rw [← List.map_flatMap]
      exact hPerm_top.map _
    
    let F₃_blk : Fin αs.length → List (Fin n_slit × Fin n_slit) := fun j =>
      (combLinFanArrows (αs[j.val]'j.isLt)).map (fun e => (Fin.castAdd M_cl e.2, Fin.castAdd M_cl e.1))
    have hBlk3 : ((List.finRange αs.length).flatMap B₃).Perm ((List.finRange αs.length).flatMap F₃_blk) := by
      refine hFlatMap_perm_fn (List.finRange αs.length) ?_
      intro j _
      dsimp only [B₃, F₃_blk]
      rw [hLin_rev, List.map_map]
      have hCompEq : ((fun e : Fin n_V × Fin n_V => (Fin.castAdd M_cl e.1, Fin.castAdd M_cl e.2)) ∘
          Prod.swap) = (fun e : Fin n_V × Fin n_V => (Fin.castAdd M_cl e.2, Fin.castAdd M_cl e.1)) :=
        rfl
      rw [hCompEq]
      exact (List.reverse_perm _).map _
    
    have hBlk4 : ((List.finRange αs.length).flatMap B₄).Perm
        ((cycEdgeList c_bot).map (fun e => (Fin.castAdd M_cl e.1, msCloneL αs e.2))) := by
      dsimp only [B₄]
      rw [← List.map_flatMap]
      exact hPerm_bot.map _
    have hCombPerm := hFour.trans ((hBlk1.append hBlk2).append (hBlk3.append hBlk4))
    dsimp only [msModelBdryEdges, F₁_blk, F₃_blk, M_cl] at hCombPerm ⊢
    simpa only [List.append_assoc] using hCombPerm

  
  have hLen_flatMap : ∀ {α β : Type} (xs : List α) (f : α → List β),
      (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
    intro α β xs f
    induction xs with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, ih]

  have hSum_sub_one : ∀ {α : Type} (xs : List α) (g : α → ℕ),
      (∀ x ∈ xs, 1 ≤ g x) →
      (xs.map (fun x => g x - 1)).sum + xs.length = (xs.map g).sum := by
    intro α xs g hg
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha1 : 1 ≤ g a := hg a List.mem_cons_self
      have has := ih (fun x hx => hg x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

  have hConj4 : (msModelBdryEdges c_bot c_top αs).length + 2 * αs.length =
      c_bot.length + c_top.length + 2 * M_cl := by
    let g : Fin αs.length → ℕ := fun j => (αs[j.val]'j.isLt).length
    have hg1 : ∀ j ∈ List.finRange αs.length, 1 ≤ g j := by
      intro j _
      have := hArcLen j
      dsimp only [g]
      omega
    have hSumEq : ((List.finRange αs.length).map (fun j => g j - 1)).sum + αs.length =
        ((List.finRange αs.length).map g).sum := by
      have h := hSum_sub_one (List.finRange αs.length) g hg1
      rwa [List.length_finRange] at h
    have hMcl_eq : M_cl = ((List.finRange αs.length).map g).sum := by
      dsimp only [M_cl, msSlitVerts, g]
      rw [hLen_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      simp
    dsimp only [msModelBdryEdges]
    simp only [List.length_append, hLen_flatMap, List.length_map, combLinFanArrows,
      cycEdgeList, List.length_finRange]
    dsimp only [g] at hMcl_eq hSumEq ⊢
    omega

  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem cloned_multi_slit_surf_links_bdry_and_euler (n_V : ℕ) (tris_K : List (CombTri n_V))
    (c_bot c_top : List (Fin n_V)) (hBot : 0 < c_bot.length) (hTop : 0 < c_top.length)
    (αs : List (List (Fin n_V))) (m_bot m_top : Fin αs.length → ℤ)
    (fan_R fan_L : Fin αs.length → ℕ → List (Fin n_V))
    (hComb : IsMultiArcCombInput n_V tris_K c_bot c_top hBot hTop αs m_bot m_top)
    (hFan : IsMultiArcFanSplit n_V tris_K c_bot c_top hBot hTop αs m_bot m_top fan_R fan_L)
    (hChi : combNegTwoChi n_V tris_K = 0)
    (hConn : ∀ u v : Fin n_V,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges tris_K ∨ (y, x) ∈ combDirEdges tris_K) u v) :
    let n_slit : ℕ := n_V + (msSlitVerts αs).length
    let F_slit : List (Finset (Fin n_slit)) := msSlitFinsetTris tris_K αs fan_L
    let π : Fin n_slit → Fin n_V := msPi αs
    let cyc_slit : Fin αs.length → List (Fin n_slit) :=
      msStripCycSlit c_bot c_top hBot hTop αs m_bot m_top
    F_slit ≠ [] ∧
    F_slit.Nodup ∧
    (∀ f ∈ F_slit, f.card = 3) ∧
    F_slit.map (fun f => f.image π) = tris_K.map combTriFinset ∧
    (∀ e ∈ surf2Edges n_slit F_slit,
      (F_slit.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (F_slit.filter (fun f => decide (e ⊆ f))).length = 2) ∧
    (∀ v ∈ surf2Verts n_slit F_slit,
      let lkEdges := (F_slit.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges n_slit F_slit, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges n_slit F_slit, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
    (∀ i : Fin αs.length,
      3 ≤ (cyc_slit i).length ∧
      (cyc_slit i).Nodup ∧
      (∀ k : Fin (cyc_slit i).length,
        ({(cyc_slit i)[k.val]'k.isLt,
          (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin n_slit)) ∈ surf2BdryEdges n_slit F_slit)) ∧
    (∀ i i' : Fin αs.length, i ≠ i' → ∀ u ∈ cyc_slit i, u ∉ cyc_slit i') ∧
    (∀ e ∈ surf2BdryEdges n_slit F_slit,
      ∃ (i : Fin αs.length) (k : Fin (cyc_slit i).length),
        e = {(cyc_slit i)[k.val]'k.isLt,
             (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
    (∀ u ∈ surf2Verts n_slit F_slit,
      ∃ w ∈ surf2Verts n_slit F_slit,
        (∃ e ∈ surf2BdryEdges n_slit F_slit, w ∈ e) ∧
        Relation.ReflTransGen (fun a b => ∃ f ∈ F_slit, a ∈ f ∧ b ∈ f) u w) ∧
    ((surf2Verts n_slit F_slit).card : ℤ) - ((surf2Edges n_slit F_slit).card : ℤ) +
      (F_slit.length : ℤ) = (αs.length : ℤ) :=
by
  let n_slit : ℕ := n_V + (msSlitVerts αs).length
  let T_slit : List (CombTri n_slit) := msSlitCombTris tris_K αs fan_L
  let F_slit : List (Finset (Fin n_slit)) := msSlitFinsetTris tris_K αs fan_L
  let π : Fin n_slit → Fin n_V := msPi αs
  let cyc_slit : Fin αs.length → List (Fin n_slit) :=
    msStripCycSlit c_bot c_top hBot hTop αs m_bot m_top
  have hTF_eq : T_slit.map combTriFinset = F_slit := by
    dsimp only [T_slit, F_slit, msSlitCombTris, msSlitFinsetTris, combTriFinset]
    rw [List.map_map]
    rfl
  obtain ⟨hT_ne, hT_map_nodup, hT_card3, hT_map_img, hDir_nodup, hFans_slit,
      hPerm_model, hOut_model, hFiber_uniq⟩ :=
    ms_slit_comb_tris_valid_fans_and_bdry n_V tris_K c_bot c_top hBot hTop αs m_bot m_top
      fan_R fan_L hComb hFan
  have hSurf2 :=
    ori_comb_surf2_finset_links_bdry_and_euler n_slit T_slit
      hT_ne hT_map_nodup hT_card3 hDir_nodup hFans_slit
  dsimp only at hSurf2
  rw [hTF_eq] at hSurf2 hT_map_img
  obtain ⟨hF_ne, hF_nodup, hF_card3, hVerts_univ, hF_mult, hBdry_iff, hBdry_surj,
      hF_link, hTwiceEuler⟩ := hSurf2
  obtain ⟨hCyc_len_nd, hCyc_disj, hPerm_cyc, hModel_len⟩ :=
    ms_strip_cyc_slit_disjoint_and_model_bdry_perm n_V tris_K c_bot c_top hBot hTop αs m_bot m_top
      hComb
  have hPerm_all :
      (combBdryEdges T_slit).Perm
        ((List.finRange αs.length).flatMap (fun i => cycEdgeList (cyc_slit i))) :=
    hPerm_model.trans hPerm_cyc.symm
  have hCyc_props : ∀ i : Fin αs.length,
      3 ≤ (cyc_slit i).length ∧
      (cyc_slit i).Nodup ∧
      (∀ k : Fin (cyc_slit i).length,
        ({(cyc_slit i)[k.val]'k.isLt,
          (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin n_slit)) ∈ surf2BdryEdges n_slit F_slit) := by
    intro i
    refine ⟨(hCyc_len_nd i).1, (hCyc_len_nd i).2, fun k => ?_⟩
    let a : Fin n_slit := (cyc_slit i)[k.val]'k.isLt
    let b : Fin n_slit :=
      (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hab_cyc : (a, b) ∈ cycEdgeList (cyc_slit i) := by
      dsimp only [cycEdgeList]
      exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hab_flat :
        (a, b) ∈ (List.finRange αs.length).flatMap (fun r => cycEdgeList (cyc_slit r)) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hab_cyc⟩
    have hab_bdry : (a, b) ∈ combBdryEdges T_slit :=
      hPerm_all.symm.mem_iff.mp hab_flat
    exact (hBdry_iff a b).mpr (Or.inl hab_bdry)
  have hBdry_cov : ∀ e ∈ surf2BdryEdges n_slit F_slit,
      ∃ (i : Fin αs.length) (k : Fin (cyc_slit i).length),
        e = {(cyc_slit i)[k.val]'k.isLt,
             (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} := by
    intro e he
    obtain ⟨d, hd_bdry, rfl⟩ := hBdry_surj e he
    have hd_flat :
        d ∈ (List.finRange αs.length).flatMap (fun i => cycEdgeList (cyc_slit i)) :=
      hPerm_all.mem_iff.mp hd_bdry
    rcases List.mem_flatMap.mp hd_flat with ⟨i, _, hd_cyc⟩
    dsimp only [cycEdgeList] at hd_cyc
    rcases List.mem_map.mp hd_cyc with ⟨k, _, hEq_d⟩
    refine ⟨i, k, ?_⟩
    rw [← hEq_d]
  have hF_reach : ∀ u ∈ surf2Verts n_slit F_slit,
      ∃ w ∈ surf2Verts n_slit F_slit,
        (∃ e ∈ surf2BdryEdges n_slit F_slit, w ∈ e) ∧
        Relation.ReflTransGen (fun a b => ∃ f ∈ F_slit, a ∈ f ∧ b ∈ f) u w := by
    let AdjF : Fin n_slit → Fin n_slit → Prop := fun a b => ∃ f ∈ F_slit, a ∈ f ∧ b ∈ f
    let AdjK : Fin n_V → Fin n_V → Prop :=
      fun x y => (x, y) ∈ combDirEdges tris_K ∨ (y, x) ∈ combDirEdges tris_K
    have hMem_verts_all : ∀ z : Fin n_slit, z ∈ surf2Verts n_slit F_slit := by
      intro z
      rw [hVerts_univ]
      exact Finset.mem_univ z
    have hIsBdry : ∀ u : Fin n_slit,
        ((∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt) ∨ π u ∈ c_bot) →
        ∃ w ∈ surf2Verts n_slit F_slit,
          (∃ e ∈ surf2BdryEdges n_slit F_slit, w ∈ e) ∧
          Relation.ReflTransGen AdjF u w := by
      intro u hCond
      obtain ⟨b, hub_model⟩ := hOut_model u hCond
      have hub_bdry : (u, b) ∈ combBdryEdges T_slit :=
        hPerm_model.symm.mem_iff.mp hub_model
      have hub_surf : ({u, b} : Finset (Fin n_slit)) ∈ surf2BdryEdges n_slit F_slit :=
        (hBdry_iff u b).mpr (Or.inl hub_bdry)
      exact ⟨u, hMem_verts_all u,
        ⟨{u, b}, hub_surf, Finset.mem_insert_self u {b}⟩,
        Relation.ReflTransGen.refl⟩
    have hStepLift : ∀ {x y : Fin n_V}, AdjK x y →
        ∃ f ∈ F_slit, (∃ u' ∈ f, π u' = x) ∧ (∃ u_y ∈ f, π u_y = y) := by
      intro x y hAdj
      have hExτ : ∃ τ ∈ tris_K, x ∈ combTriFinset τ ∧ y ∈ combTriFinset τ := by
        rcases hAdj with hxy | hyx
        · rcases List.mem_flatMap.mp hxy with ⟨τ, hτ, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
        · rcases List.mem_flatMap.mp hyx with ⟨τ, hτ, hm⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
          · exact ⟨τ, hτ, by simp [combTriFinset], by simp [combTriFinset]⟩
      obtain ⟨τ, hτ, hx_τ, hy_τ⟩ := hExτ
      have hMem_map : combTriFinset τ ∈ F_slit.map (fun f => f.image π) := by
        rw [hT_map_img]
        exact List.mem_map.mpr ⟨τ, hτ, rfl⟩
      rcases List.mem_map.mp hMem_map with ⟨f, hf, hf_img⟩
      have hx_img : x ∈ f.image π := by rw [hf_img]; exact hx_τ
      have hy_img : y ∈ f.image π := by rw [hf_img]; exact hy_τ
      exact ⟨f, hf, Finset.mem_image.mp hx_img, Finset.mem_image.mp hy_img⟩
    let v_bot : Fin n_V := c_bot[0]'hBot
    have hv_bot_mem : v_bot ∈ c_bot := List.getElem_mem hBot
    have hWalk : ∀ {x : Fin n_V}, Relation.ReflTransGen AdjK x v_bot →
        ∀ u : Fin n_slit, π u = x →
        ∃ w ∈ surf2Verts n_slit F_slit,
          (∃ e ∈ surf2BdryEdges n_slit F_slit, w ∈ e) ∧
          Relation.ReflTransGen AdjF u w := by
      intro x hPath
      refine Relation.ReflTransGen.head_induction_on hPath ?_ ?_
      · intro u hπu
        exact hIsBdry u (Or.inr (by rw [hπu]; exact hv_bot_mem))
      · intro a c hStep _ ih u hπu
        by_cases hArc : ∃ j : Fin αs.length, π u ∈ αs[j.val]'j.isLt
        · exact hIsBdry u (Or.inl hArc)
        · obtain ⟨f, hf, ⟨u', hu'_f, hπu'⟩, ⟨u_c, huc_f, hπuc⟩⟩ := hStepLift hStep
          have hu'_eq : u' = u := hFiber_uniq u hArc u' (hπu'.trans hπu.symm)
          have hu_f : u ∈ f := by rw [← hu'_eq]; exact hu'_f
          obtain ⟨w, hw_v, hw_b, hRT_cw⟩ := ih u_c hπuc
          exact ⟨w, hw_v, hw_b, Relation.ReflTransGen.head ⟨f, hf, hu_f, huc_f⟩ hRT_cw⟩
    intro u _
    exact hWalk (hConn (π u) v_bot) u rfl
  have hF_euler :
      ((surf2Verts n_slit F_slit).card : ℤ) - ((surf2Edges n_slit F_slit).card : ℤ) +
        (F_slit.length : ℤ) = (αs.length : ℤ) := by
    have hCardV : (surf2Verts n_slit F_slit).card = n_slit := by
      rw [hVerts_univ, Finset.card_univ, Fintype.card_fin]
    have hLenT : T_slit.length = tris_K.length := by
      dsimp only [T_slit, msSlitCombTris]
      exact List.length_map _
    have hLenF : F_slit.length = tris_K.length := by
      dsimp only [F_slit, msSlitFinsetTris]
      exact List.length_map _
    have hLenB_slit : (combBdryEdges T_slit).length = (msModelBdryEdges c_bot c_top αs).length :=
      hPerm_model.length_eq
    have hPerm_K : (combBdryEdges tris_K).Perm (cycEdgeList c_bot ++ cycEdgeList c_top) :=
      hComb.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hLenB_K : (combBdryEdges tris_K).length = c_bot.length + c_top.length := by
      rw [hPerm_K.length_eq, List.length_append]
      dsimp only [cycEdgeList]
      rw [List.length_map, List.length_finRange, List.length_map, List.length_finRange]
    have hChi_unfold :
        (tris_K.length : ℤ) + ((combBdryEdges tris_K).length : ℤ) - 2 * (n_V : ℤ) = 0 := by
      simpa [combNegTwoChi] using hChi
    rw [hCardV, hLenF, hLenT, hLenB_slit] at hTwiceEuler
    rw [hLenB_K] at hChi_unfold
    dsimp only [n_slit] at hTwiceEuler ⊢
    rw [hCardV, hLenF]
    omega
  exact ⟨hF_ne, hF_nodup, hF_card3, hT_map_img, hF_mult, hF_link,
    hCyc_props, hCyc_disj, hBdry_cov, hF_reach, hF_euler⟩


theorem surf2_multi_bdry_euler_disks_and_inj_relabel (n_slit N : ℕ) (hN : 1 ≤ N)
    (F_slit : List (Finset (Fin n_slit)))
    (cyc_slit : Fin N → List (Fin n_slit))
    (hF_ne : F_slit ≠ [])
    (hF_nodup : F_slit.Nodup)
    (hF_card3 : ∀ f ∈ F_slit, f.card = 3)
    (hF_mult : ∀ e ∈ surf2Edges n_slit F_slit,
      (F_slit.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (F_slit.filter (fun f => decide (e ⊆ f))).length = 2)
    (hF_link : ∀ v ∈ surf2Verts n_slit F_slit,
      let lkEdges := (F_slit.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges n_slit F_slit, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges n_slit F_slit, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))
    (hCyc_props : ∀ i : Fin N,
      3 ≤ (cyc_slit i).length ∧
      (cyc_slit i).Nodup ∧
      (∀ k : Fin (cyc_slit i).length,
        ({(cyc_slit i)[k.val]'k.isLt,
          (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin n_slit)) ∈ surf2BdryEdges n_slit F_slit))
    (hCyc_disj : ∀ i i' : Fin N, i ≠ i' → ∀ u ∈ cyc_slit i, u ∉ cyc_slit i')
    (hBdry_cov : ∀ e ∈ surf2BdryEdges n_slit F_slit,
      ∃ (i : Fin N) (k : Fin (cyc_slit i).length),
        e = {(cyc_slit i)[k.val]'k.isLt,
             (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})
    (hF_reach : ∀ u ∈ surf2Verts n_slit F_slit,
      ∃ w ∈ surf2Verts n_slit F_slit,
        (∃ e ∈ surf2BdryEdges n_slit F_slit, w ∈ e) ∧
        Relation.ReflTransGen (fun a b => ∃ f ∈ F_slit, a ∈ f ∧ b ∈ f) u w)
    (hF_euler : ((surf2Verts n_slit F_slit).card : ℤ) - ((surf2Edges n_slit F_slit).card : ℤ) +
      (F_slit.length : ℤ) = (N : ℤ)) :
    (∃ S_slit : Fin N → List (Finset (Fin n_slit)),
      (∀ i : Fin N,
        IsCombDisk2 n_slit (S_slit i) ∧
        IsBdryCycleWalk2 n_slit (S_slit i) (cyc_slit i)) ∧
      (∀ f : Finset (Fin n_slit), f ∈ F_slit ↔ ∃ i : Fin N, f ∈ S_slit i) ∧
      (∀ i i' : Fin N, i ≠ i' →
        Disjoint (surf2Verts n_slit (S_slit i)) (surf2Verts n_slit (S_slit i')))) ∧
    (∀ (n_dst : ℕ) (π : Fin n_slit → Fin n_dst)
       (S : List (Finset (Fin n_slit))) (cyc : List (Fin n_slit)),
      IsCombDisk2 n_slit S →
      IsBdryCycleWalk2 n_slit S cyc →
      Set.InjOn π (surf2Verts n_slit S : Set (Fin n_slit)) →
      IsCombDisk2 n_dst (S.map (fun f => f.image π)) ∧
      IsBdryCycleWalk2 n_dst (S.map (fun f => f.image π)) (cyc.map π) ∧
      surf2Verts n_dst (S.map (fun f => f.image π)) = (surf2Verts n_slit S).image π ∧
      surf2BdryEdges n_dst (S.map (fun f => f.image π)) =
        (surf2BdryEdges n_slit S).image (fun e => e.image π)) :=
by
  have _ := hN
  have _ := hF_ne
  have _ := hCyc_disj
  
  
  
  let V_all : Finset (Fin n_slit) := surf2Verts n_slit F_slit
  let E_all : Finset (Finset (Fin n_slit)) := surf2Edges n_slit F_slit
  let B_all : Finset (Finset (Fin n_slit)) := surf2BdryEdges n_slit F_slit
  let R_adj : Fin n_slit → Fin n_slit → Prop := fun a b => ∃ f ∈ F_slit, a ∈ f ∧ b ∈ f
  let sim : Fin n_slit → Fin n_slit → Prop := Relation.ReflTransGen R_adj
  let F_sub : Finset (Fin n_slit) → List (Finset (Fin n_slit)) :=
    fun C => F_slit.filter (fun f => decide (f ⊆ C))

  have sim_symm : ∀ {a b : Fin n_slit}, sim a b → sim b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail m x _ hstep ih =>
      rcases hstep with ⟨f, hf, hm, hx⟩
      exact (Relation.ReflTransGen.single ⟨f, hf, hx, hm⟩).trans ih

  have hClopenSub : ∀ (C : Finset (Fin n_slit)),
      C ⊆ V_all →
      C.Nonempty →
      (∀ f ∈ F_slit, (∃ x ∈ f, x ∈ C) → f ⊆ C) →
      (∀ u ∈ C, ∀ v ∈ C, sim u v) →
      let F_C := F_sub C
      F_C ≠ [] ∧
      F_C.Nodup ∧
      (∀ f ∈ F_C, f.card = 3) ∧
      surf2Verts n_slit F_C = C ∧
      surf2Edges n_slit F_C = E_all.filter (fun e => e ⊆ C) ∧
      surf2BdryEdges n_slit F_C = B_all.filter (fun e => e ⊆ C) ∧
      (∀ e ∈ surf2Edges n_slit F_C,
        (F_C.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (F_C.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ surf2Verts n_slit F_C,
        let lkEdges := (F_C.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      IsSimpleGraphConn (surf2Verts n_slit F_C) F_C := by
    intro C hC_sub hC_ne hClopen hC_conn
    let F_C := F_sub C
    have hFC_ne : F_C ≠ [] := by
      rcases hC_ne with ⟨r, hr⟩
      rcases (Finset.mem_filter.mp (hC_sub hr)).2 with ⟨f₀, hf₀, hrf₀⟩
      have hf₀_sub : f₀ ⊆ C := hClopen f₀ hf₀ ⟨r, hrf₀, hr⟩
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hf₀_sub⟩)
    have hFC_nodup : F_C.Nodup := hF_nodup.filter _
    have hFC_card3 : ∀ f ∈ F_C, f.card = 3 :=
      fun f hf => hF_card3 f (List.mem_filter.mp hf).1
    have hFC_verts : surf2Verts n_slit F_C = C := by
      ext u
      simp only [surf2Verts, F_C, F_sub, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨f, ⟨_, hf_sub⟩, huf⟩
        exact hf_sub huf
      · intro hu
        rcases (Finset.mem_filter.mp (hC_sub hu)).2 with ⟨f, hf, huf⟩
        exact ⟨f, ⟨hf, hClopen f hf ⟨u, huf, hu⟩⟩, huf⟩
    have hFilterSubEq : ∀ (s : Finset (Fin n_slit)),
        s.Nonempty → s ⊆ C →
        F_C.filter (fun f => decide (s ⊆ f)) = F_slit.filter (fun f => decide (s ⊆ f)) := by
      intro s hs_ne hs_sub
      dsimp only [F_C, F_sub]
      rw [List.filter_filter]
      refine List.filter_congr fun f hf => ?_
      by_cases hsf : s ⊆ f
      · rcases hs_ne with ⟨x, hxs⟩
        have hfC : f ⊆ C := hClopen f hf ⟨x, hsf hxs, hs_sub hxs⟩
        simp [hsf, hfC]
      · simp [hsf]
    have hFC_edges : surf2Edges n_slit F_C = E_all.filter (fun e => e ⊆ C) := by
      ext e
      simp only [surf2Edges, E_all, F_C, F_sub, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨he_card, f, ⟨hf, hf_sub⟩, hef⟩
        exact ⟨⟨he_card, f, hf, hef⟩, Finset.Subset.trans hef hf_sub⟩
      · rintro ⟨⟨he_card, f, hf, hef⟩, he_sub⟩
        rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨x, hxe⟩
        exact ⟨he_card, f, ⟨hf, hClopen f hf ⟨x, hef hxe, he_sub hxe⟩⟩, hef⟩
    have hFC_mult : ∀ e ∈ surf2Edges n_slit F_C,
        (F_C.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (F_C.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rw [hFC_edges] at he
      rcases Finset.mem_filter.mp he with ⟨he_E, he_sub⟩
      have he_card : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      rw [hFilterSubEq e he_ne he_sub]
      exact hF_mult e he_E
    have hFC_bdry : surf2BdryEdges n_slit F_C = B_all.filter (fun e => e ⊆ C) := by
      ext e
      simp only [surf2BdryEdges, B_all, hFC_edges, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he_E, he_sub⟩, hlen⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        rw [hFilterSubEq e he_ne he_sub] at hlen
        exact ⟨⟨he_E, hlen⟩, he_sub⟩
      · rintro ⟨⟨he_E, hlen⟩, he_sub⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨⟨he_E, he_sub⟩, ?_⟩
        rw [hFilterSubEq e he_ne he_sub]
        exact hlen
    have hFC_link : ∀ v ∈ surf2Verts n_slit F_C,
        let lkEdges := (F_C.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_FC
      have hv_C : v ∈ C := by rwa [hFC_verts] at hv_FC
      have hv_all : v ∈ V_all := hC_sub hv_C
      have hVertFiltEq :
          F_C.filter (fun f => decide (v ∈ f)) = F_slit.filter (fun f => decide (v ∈ f)) := by
        have h1 : F_C.filter (fun f => decide (v ∈ f)) =
            F_C.filter (fun f => decide (({v} : Finset (Fin n_slit)) ⊆ f)) :=
          List.filter_congr fun f _ => decide_eq_decide.mpr Finset.singleton_subset_iff.symm
        have h2 : F_slit.filter (fun f => decide (v ∈ f)) =
            F_slit.filter (fun f => decide (({v} : Finset (Fin n_slit)) ⊆ f)) :=
          List.filter_congr fun f _ => decide_eq_decide.mpr Finset.singleton_subset_iff.symm
        rw [h1, h2]
        exact hFilterSubEq {v} (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hv_C)
      have hBdryVertIff :
          (∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) ↔ (∃ e ∈ B_all, v ∈ e) := by
        rw [hFC_bdry]
        constructor
        · rintro ⟨e, he, hve⟩
          exact ⟨e, (Finset.mem_filter.mp he).1, hve⟩
        · rintro ⟨e, he_B, hve⟩
          have he_E : e ∈ E_all := (Finset.mem_filter.mp he_B).1
          rcases (Finset.mem_filter.mp he_E).2 with ⟨_, f, hf, hef⟩
          have hf_sub : f ⊆ C := hClopen f hf ⟨v, hef hve, hv_C⟩
          exact ⟨e, Finset.mem_filter.mpr ⟨he_B, Finset.Subset.trans hef hf_sub⟩, hve⟩
      have hLkOrig := hF_link v hv_all
      dsimp only at hLkOrig ⊢
      rw [hVertFiltEq, hBdryVertIff]
      exact hLkOrig
    have hFC_conn : IsSimpleGraphConn (surf2Verts n_slit F_C) F_C := by
      rw [hFC_verts]
      refine ⟨hC_ne, ?_⟩
      intro u hu v hv
      have hLift : ∀ {w : Fin n_slit},
          sim u w → w ∈ C ∧ Relation.ReflTransGen (fun a b => ∃ f ∈ F_C, a ∈ f ∧ b ∈ f) u w := by
        intro w hpath
        induction hpath with
        | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
        | @tail m b _ hstep ih =>
          rcases ih with ⟨hm_C, ih_path⟩
          rcases hstep with ⟨f, hf, hmf, hbf⟩
          have hf_sub : f ⊆ C := hClopen f hf ⟨m, hmf, hm_C⟩
          have hf_FC : f ∈ F_C := List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub⟩
          exact ⟨hf_sub hbf, ih_path.tail ⟨f, hf_FC, hmf, hbf⟩⟩
      exact (hLift (hC_conn u hu v hv)).2
    exact ⟨hFC_ne, hFC_nodup, hFC_card3, hFC_verts, hFC_edges, hFC_bdry,
      hFC_mult, hFC_link, hFC_conn⟩

  
  
  
  have hEulerLeOne : ∀ (K : List (Finset (Fin n_slit))),
      K ≠ [] →
      K.Nodup →
      (∀ f ∈ K, f.card = 3) →
      (∀ e ∈ surf2Edges n_slit K,
        (K.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (K.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ surf2Verts n_slit K,
        let lkEdges := (K.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      IsSimpleGraphConn (surf2Verts n_slit K) K →
      (surf2BdryEdges n_slit K).Nonempty →
      ((surf2Verts n_slit K).card : ℤ) - ((surf2Edges n_slit K).card : ℤ) + (K.length : ℤ) ≤ 1 := by
    intro K _hKne hKnodup hKcard3 hKmult hKlinkConn hKskelConn hKbdryNe
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hZ2_self : ∀ a : ZMod 2, a + a = 0 := by
      intro a; fin_cases a <;> rfl
    have hZ2_cancel : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by
      intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
    have hZ2_eq_of_add_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by
      intro a b h
      calc a = a + (b + b) := by rw [hZ2_self, add_zero]
        _ = (a + b) + b := by rw [add_assoc]
        _ = b := by rw [h, zero_add]
    let V_K : Finset (Fin n_slit) := surf2Verts n_slit K
    let E_K : Finset (Finset (Fin n_slit)) := surf2Edges n_slit K
    let F_K : Finset (Finset (Fin n_slit)) := K.toFinset
    have hFilterLen : ∀ e : Finset (Fin n_slit),
        (F_K.filter (fun f => e ⊆ f)).card =
          (K.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hEqSet : F_K.filter (fun f => e ⊆ f) =
          (K.filter (fun f => decide (e ⊆ f))).toFinset := by
        ext f
        simp only [F_K, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hEqSet, List.toFinset_card_of_nodup (hKnodup.filter _)]
    let eV : ↥V_K → (↥V_K → ZMod 2) := fun v u => if u = v then 1 else 0
    let d2 : (↥F_K → ZMod 2) →ₗ[ZMod 2] (↥E_K → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        funext e
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    }
    let d1 : (↥E_K → ZMod 2) →ₗ[ZMod 2] (↥V_K → ZMod 2) := {
      toFun := fun w v => ∑ e : ↥E_K, if v.1 ∈ e.1 then w e else 0
      map_add' := fun w₁ w₂ => by
        funext v
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r w => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    }
    let aug : Module.Dual (ZMod 2) (↥V_K → ZMod 2) := {
      toFun := fun x => ∑ v : ↥V_K, x v
      map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    
    have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      funext v
      change (∑ e : ↥E_K, if v.1 ∈ e.1 then (∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hPush : ∀ e : ↥E_K,
          (if v.1 ∈ e.1 then (∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥F_K, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hve : v.1 ∈ e.1 <;> simp [hve]
      simp_rw [hPush]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ K := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hKcard3 f.1 hf_mem
      by_cases hvf : v.1 ∈ f.1
      · have her_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hf_card]
        obtain ⟨u₁, u₂, hu12, hf_er⟩ := Finset.card_eq_two.mp her_card
        have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hf_er]; simp
        rcases Finset.mem_erase.mp hu₁_er with ⟨hu₁_ne, hu₁_f⟩
        rcases Finset.mem_erase.mp hu₂_er with ⟨hu₂_ne, hu₂_f⟩
        let e₁ : Finset (Fin n_slit) := {v.1, u₁}
        let e₂ : Finset (Fin n_slit) := {v.1, u₂}
        have he₁_sub : e₁ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₁_f⟩
        have he₂_sub : e₂ ⊆ f.1 :=
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₂_f⟩
        have he₁ : e₁ ∈ E_K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm, f.1, hf_mem, he₁_sub⟩
        have he₂ : e₂ ∈ E_K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm, f.1, hf_mem, he₂_sub⟩
        have he12_ne : (⟨e₁, he₁⟩ : ↥E_K) ≠ ⟨e₂, he₂⟩ := by
          intro hEq
          have hSetEq : e₁ = e₂ := Subtype.ext_iff.mp hEq
          have hu₁_in_e₂ : u₁ ∈ e₂ := by
            rw [← hSetEq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in_e₂ with h1 | h2
          · exact hu₁_ne h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hFiltEq : (Finset.univ : Finset ↥E_K).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) =
            {⟨e₁, he₁⟩, ⟨e₂, he₂⟩} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have he_er_card : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card2]
            obtain ⟨u, he_er⟩ := Finset.card_eq_one.mp he_er_card
            have hu_er : u ∈ e.1.erase v.1 := by rw [he_er]; simp
            rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_e⟩
            have hu_fer : u ∈ f.1.erase v.1 := Finset.mem_erase.mpr ⟨hu_ne, hef hu_e⟩
            rw [hf_er] at hu_fer
            have he_ins : e.1 = {v.1, u} := by
              rw [← Finset.insert_erase hve, he_er]
            rcases Finset.mem_insert.mp hu_fer with rfl | hu2
            · exact Or.inl he_ins
            · rw [Finset.mem_singleton.mp hu2] at he_ins
              exact Or.inr he_ins
          · rintro (hEq1 | hEq2)
            · rw [hEq1]
              exact ⟨Finset.mem_insert_self _ _, he₁_sub⟩
            · rw [hEq2]
              exact ⟨Finset.mem_insert_self _ _, he₂_sub⟩
        rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair he12_ne]
        exact hZ2_self (c f)
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hnot]
    
    obtain ⟨v₀, hv₀⟩ := hKskelConn.1
    let vhat₀ : ↥V_K := ⟨v₀, hv₀⟩
    have hAugNe : aug ≠ 0 := by
      intro h0
      have hEval : aug (eV vhat₀) = 0 := by rw [h0]; rfl
      change (∑ v : ↥V_K, if v = vhat₀ then (1 : ZMod 2) else 0) = 0 at hEval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
      exact one_ne_zero hEval
    have hKerAugCard : Module.finrank (ZMod 2) (LinearMap.ker aug) + 1 = V_K.card := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAugNe
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    have hAdjPair : ∀ (a b : Fin n_slit) (ha : a ∈ V_K) (hb : b ∈ V_K),
        a ≠ b → (∃ f ∈ K, a ∈ f ∧ b ∈ f) →
        eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
      intro a b ha hb hab ⟨f, hf, haf, hbf⟩
      let e : Finset (Fin n_slit) := {a, b}
      have he_sub : e ⊆ f :=
        Finset.insert_subset_iff.mpr ⟨haf, Finset.singleton_subset_iff.mpr hbf⟩
      have he : e ∈ E_K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f, hf, he_sub⟩
      refine ⟨fun e' => if e' = ⟨e, he⟩ then 1 else 0, ?_⟩
      funext u
      change (∑ e' : ↥E_K, if u.1 ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
        (if u = ⟨a, ha⟩ then (1 : ZMod 2) else 0) + (if u = ⟨b, hb⟩ then (1 : ZMod 2) else 0)
      rw [Finset.sum_eq_single ⟨e, he⟩
        (fun e' _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      change (if u.1 ∈ ({a, b} : Finset (Fin n_slit)) then (1 : ZMod 2) else 0) = _
      by_cases hua : u.1 = a
      · have hu_eq : u = ⟨a, ha⟩ := Subtype.ext hua
        simp [hu_eq, hab]
      · have hu_nea : u ≠ ⟨a, ha⟩ := fun h => hua (Subtype.ext_iff.mp h)
        by_cases hub : u.1 = b
        · have hu_eq : u = ⟨b, hb⟩ := Subtype.ext hub
          simp [hu_eq, hab.symm]
        · have hu_neb : u ≠ ⟨b, hb⟩ := fun h => hub (Subtype.ext_iff.mp h)
          simp [hua, hub, hu_nea, hu_neb]
    have hDeltaMem : ∀ {u : Fin n_slit},
        Relation.ReflTransGen (fun x y => ∃ f ∈ K, x ∈ f ∧ y ∈ f) v₀ u →
        ∀ hu : u ∈ V_K,
          eV vhat₀ + eV ⟨u, hu⟩ ∈ LinearMap.range d1 := by
      intro u hPath
      induction hPath with
      | refl =>
        intro hu
        have hEq : (⟨v₀, hu⟩ : ↥V_K) = vhat₀ := rfl
        rw [hEq]
        have hZero : eV vhat₀ + eV vhat₀ = 0 := by
          funext w
          exact hZ2_self _
        rw [hZero]
        exact Submodule.zero_mem _
      | @tail m b _ hstep ih =>
        intro hb
        rcases hstep with ⟨f, hf, hmf, hbf⟩
        have hm : m ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hmf⟩
        have hdm := ih hm
        by_cases hmb : m = b
        · subst hmb
          exact hdm
        · have he_mb := hAdjPair m b hm hb hmb ⟨f, hf, hmf, hbf⟩
          have hSumMem := Submodule.add_mem _ hdm he_mb
          have hSumEq : (eV vhat₀ + eV ⟨m, hm⟩) + (eV ⟨m, hm⟩ + eV ⟨b, hb⟩) =
              eV vhat₀ + eV ⟨b, hb⟩ := by
            funext w
            exact hZ2_cancel _ _ _
          rwa [hSumEq] at hSumMem
    have hKer_le_range_d1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      change (∑ v : ↥V_K, x v) = 0 at hx
      let S_vec : ↥V_K → ZMod 2 :=
        ∑ v : ↥V_K, x v • (eV vhat₀ + eV v)
      have hSMem : S_vec ∈ LinearMap.range d1 :=
        Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ (x v) (hDeltaMem (hKskelConn.2 v₀ hv₀ v.1 v.2) v.2)
      have hSEq : S_vec = x := by
        funext u
        simp only [S_vec, eV, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hu0 : u = vhat₀
        · simp only [hu0, ↓reduceIte, hx, zero_add]
        · simp only [hu0, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rwa [hSEq] at hSMem
    have hKerD1Bound :
        Module.finrank (ZMod 2) (LinearMap.ker d1) + V_K.card ≤ E_K.card + 1 := by
      have hMono := Submodule.finrank_mono hKer_le_range_d1
      have hRN := LinearMap.finrank_range_add_finrank_ker d1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
      omega
    
    have hInj_d2 : Function.Injective d2 := by
      intro c₁ c₂ hEq
      let c₀ : ↥F_K → ZMod 2 := c₁ - c₂
      have hc₀ : d2 c₀ = 0 := by
        dsimp only [c₀]
        rw [map_sub, hEq, sub_self]
      let c_ext : Finset (Fin n_slit) → ZMod 2 := fun f => if hf : f ∈ F_K then c₀ ⟨f, hf⟩ else 0
      have hc_ext_val : ∀ f : ↥F_K, c_ext f.1 = c₀ f :=
        fun f => by simp only [c_ext, f.2, ↓reduceDIte]
      have hEdgeZero : ∀ e ∈ E_K, (∑ f ∈ F_K, if e ⊆ f then c_ext f else 0) = 0 := by
        intro e he
        rw [← Finset.sum_coe_sort F_K (fun f => if e ⊆ f then c_ext f else 0)]
        have hCongr : (∑ f : ↥F_K, if e ⊆ f.1 then c_ext f.1 else 0) = (d2 c₀) ⟨e, he⟩ := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hc_ext_val f]
        rw [hCongr, hc₀]
        rfl
      have hAdjTri : ∀ (v x : Fin n_slit) (h₁ h₂ : Finset (Fin n_slit)),
          x ≠ v → h₁ ∈ K → h₂ ∈ K → v ∈ h₁ → x ∈ h₁ → v ∈ h₂ → x ∈ h₂ →
          c_ext h₁ = c_ext h₂ := by
        intro v x h₁ h₂ hxv hh₁ hh₂ hv₁ hx₁ hv₂ hx₂
        by_cases h12 : h₁ = h₂
        · rw [h12]
        · let e : Finset (Fin n_slit) := {v, x}
          have he_sub₁ : e ⊆ h₁ :=
            Finset.insert_subset_iff.mpr ⟨hv₁, Finset.singleton_subset_iff.mpr hx₁⟩
          have he_sub₂ : e ⊆ h₂ :=
            Finset.insert_subset_iff.mpr ⟨hv₂, Finset.singleton_subset_iff.mpr hx₂⟩
          have he_E : e ∈ E_K :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxv.symm, h₁, hh₁, he_sub₁⟩
          have hSubFilt : ({h₁, h₂} : Finset (Finset (Fin n_slit))) ⊆
              F_K.filter (fun f => e ⊆ f) := by
            refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₁, he_sub₁⟩
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh₂, he_sub₂⟩
          have hMultLe : (F_K.filter (fun f => e ⊆ f)).card ≤ 2 := by
            rw [hFilterLen e]
            rcases hKmult e he_E with h1 | h2 <;> omega
          have hPairCard : ({h₁, h₂} : Finset (Finset (Fin n_slit))).card = 2 :=
            Finset.card_pair h12
          have hFiltEq : F_K.filter (fun f => e ⊆ f) = {h₁, h₂} :=
            (Finset.eq_of_subset_of_card_le hSubFilt (by omega)).symm
          have hSum0 := hEdgeZero e he_E
          rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair h12] at hSum0
          exact hZ2_eq_of_add_zero _ _ hSum0
      have hVertConst : ∀ v ∈ V_K, ∀ f₁ ∈ K, ∀ f₂ ∈ K, v ∈ f₁ → v ∈ f₂ →
          c_ext f₁ = c_ext f₂ := by
        intro v hv f₁ hf₁ f₂ hf₂ hvf₁ hvf₂
        let lkEdges := (K.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hLkConn : IsSimpleGraphConn lkVerts lkEdges := hKlinkConn v hv
        have hf₁_sd_card : (f₁ \ {v}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf₁, hKcard3 f₁ hf₁]
        have hf₂_sd_card : (f₂ \ {v}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf₂, hKcard3 f₂ hf₂]
        obtain ⟨u₁, hu₁_sd⟩ := Finset.card_pos.mp (by omega : 0 < (f₁ \ {v}).card)
        obtain ⟨u₂, hu₂_sd⟩ := Finset.card_pos.mp (by omega : 0 < (f₂ \ {v}).card)
        have hu₁_lk : u₁ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v},
            List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hvf₁⟩, rfl⟩, hu₁_sd⟩
        have hu₂_lk : u₂ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {v},
            List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hvf₂⟩, rfl⟩, hu₂_sd⟩
        have hWalkLk : ∀ {w : Fin n_slit},
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₁ w →
            ∀ h_w ∈ K, v ∈ h_w → w ∈ h_w \ {v} → c_ext f₁ = c_ext h_w := by
          intro w hPath
          induction hPath with
          | refl =>
            intro h_w hh_w hv_hw hu₁_hw
            rcases Finset.mem_sdiff.mp hu₁_sd with ⟨hu₁_f₁, hu₁_nev⟩
            rcases Finset.mem_sdiff.mp hu₁_hw with ⟨hu₁_in_hw, _⟩
            exact hAdjTri v u₁ f₁ h_w (by simpa using hu₁_nev) hf₁ hh_w hvf₁ hu₁_f₁ hv_hw hu₁_in_hw
          | @tail m b _ hstep ih =>
            intro h_b hh_b hv_hb hb_hb
            rcases hstep with ⟨s, hs_lk, hm_s, hb_s⟩
            rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, rfl⟩
            rcases List.mem_filter.mp hg_filt with ⟨hg_K, hvg_dec⟩
            have hv_g : v ∈ g := of_decide_eq_true hvg_dec
            have h_f₁_g : c_ext f₁ = c_ext g := ih g hg_K hv_g hm_s
            rcases Finset.mem_sdiff.mp hb_s with ⟨hb_g, hb_nev⟩
            rcases Finset.mem_sdiff.mp hb_hb with ⟨hb_in_hb, _⟩
            exact h_f₁_g.trans
              (hAdjTri v b g h_b (by simpa using hb_nev) hg_K hh_b hv_g hb_g hv_hb hb_in_hb)
        exact hWalkLk (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) f₂ hf₂ hvf₂ hu₂_sd
      have hGlobalWalk : ∀ {a b : Fin n_slit},
          Relation.ReflTransGen (fun x y => ∃ g ∈ K, x ∈ g ∧ y ∈ g) a b →
          ∀ h_a ∈ K, a ∈ h_a → ∀ h_b ∈ K, b ∈ h_b → c_ext h_a = c_ext h_b := by
        intro a b hab
        induction hab with
        | refl =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_a, hh_a, ha_in⟩
          exact hVertConst a ha_V h_a hh_a h_b hh_b ha_in hb_in
        | @tail m b _ hstep ih =>
          intro h_a hh_a ha_in h_b hh_b hb_in
          rcases hstep with ⟨g, hg, hmg, hbg⟩
          have hb_V : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hbg⟩
          exact (ih h_a hh_a ha_in g hg hmg).trans (hVertConst b hb_V g hg h_b hh_b hbg hb_in)
      obtain ⟨e₀, he₀_bdry⟩ := hKbdryNe
      rcases Finset.mem_filter.mp he₀_bdry with ⟨he₀_edge, he₀_len1⟩
      have he₀_card1 : (F_K.filter (fun f => e₀ ⊆ f)).card = 1 := by
        rw [hFilterLen e₀]
        exact he₀_len1
      obtain ⟨f₀, hf₀_sing⟩ := Finset.card_eq_one.mp he₀_card1
      have hf₀_filt : f₀ ∈ F_K.filter (fun f => e₀ ⊆ f) := by rw [hf₀_sing]; simp
      have hf₀_mem : f₀ ∈ K := List.mem_toFinset.mp (Finset.mem_filter.mp hf₀_filt).1
      have hc_f₀ : c_ext f₀ = 0 := by
        have h0 := hEdgeZero e₀ he₀_edge
        rw [← Finset.sum_filter, hf₀_sing, Finset.sum_singleton] at h0
        exact h0
      obtain ⟨a₀, ha₀_f₀⟩ := Finset.card_pos.mp (by rw [hKcard3 f₀ hf₀_mem]; omega)
      have ha₀_V : a₀ ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, ha₀_f₀⟩
      have hc₀_zero : c₀ = 0 := by
        funext f
        have hf_mem : f.1 ∈ K := List.mem_toFinset.mp f.2
        obtain ⟨a, ha_f⟩ := Finset.card_pos.mp (by rw [hKcard3 f.1 hf_mem]; omega)
        have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.1, hf_mem, ha_f⟩
        calc c₀ f = c_ext f.1 := (hc_ext_val f).symm
          _ = c_ext f₀ := hGlobalWalk (hKskelConn.2 a ha_V a₀ ha₀_V) f.1 hf_mem ha_f f₀ hf₀_mem ha₀_f₀
          _ = 0 := hc_f₀
      exact sub_eq_zero.mp hc₀_zero
    have hRangeD2Card : Module.finrank (ZMod 2) (LinearMap.range d2) = K.length := by
      rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
      exact List.toFinset_card_of_nodup hKnodup
    have hRangeLeKerRank :
        K.length ≤ Module.finrank (ZMod 2) (LinearMap.ker d1) := by
      rw [← hRangeD2Card]
      exact Submodule.finrank_mono hRange_le_ker
    have hVCard : V_K.card = (surf2Verts n_slit K).card := rfl
    have hECard : E_K.card = (surf2Edges n_slit K).card := rfl
    omega

  
  
  
  refine ⟨?_, ?_⟩
  · 
    let simBool : Fin n_slit → Fin n_slit → Bool :=
      fun a b => @decide (sim a b) (Classical.propDecidable _)
    have hSimBool : ∀ a b : Fin n_slit, simBool a b = true ↔ sim a b :=
      fun a b => @decide_eq_true_iff (sim a b) (Classical.propDecidable _)
    let C_verts : Fin n_slit → Finset (Fin n_slit) :=
      fun r => V_all.filter (fun u => simBool r u = true)
    have hMemC : ∀ r u : Fin n_slit, u ∈ C_verts r ↔ u ∈ V_all ∧ sim r u := by
      intro r u
      simp only [C_verts, Finset.mem_filter, hSimBool]
    have hC_props : ∀ r ∈ V_all,
        C_verts r ⊆ V_all ∧
        (C_verts r).Nonempty ∧
        (∀ f ∈ F_slit, (∃ x ∈ f, x ∈ C_verts r) → f ⊆ C_verts r) ∧
        (∀ u ∈ C_verts r, ∀ v ∈ C_verts r, sim u v) := by
      intro r hr
      refine ⟨Finset.filter_subset _ _, ⟨r, (hMemC r r).mpr ⟨hr, Relation.ReflTransGen.refl⟩⟩, ?_, ?_⟩
      · intro f hf ⟨x, hxf, hxC⟩ y hyf
        have hx_sim : sim r x := ((hMemC r x).mp hxC).2
        have hy_V : y ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ y, f, hf, hyf⟩
        exact (hMemC r y).mpr ⟨hy_V, hx_sim.tail ⟨f, hf, hxf, hyf⟩⟩
      · intro u hu v hv
        exact (sim_symm ((hMemC r u).mp hu).2).trans ((hMemC r v).mp hv).2
    have hC_disj_of_ne : ∀ r₁ r₂ : Fin n_slit,
        C_verts r₁ ≠ C_verts r₂ → Disjoint (C_verts r₁) (C_verts r₂) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      have h1x : sim r₁ x := ((hMemC r₁ x).mp hx₁).2
      have h2x : sim r₂ x := ((hMemC r₂ x).mp hx₂).2
      have h12 : sim r₁ r₂ := h1x.trans (sim_symm h2x)
      have h21 : sim r₂ r₁ := sim_symm h12
      ext u
      simp only [hMemC]
      exact ⟨fun ⟨hu, h⟩ => ⟨hu, h21.trans h⟩, fun ⟨hu, h⟩ => ⟨hu, h12.trans h⟩⟩

    let b_anchor : Fin N → Fin n_slit :=
      fun i => (cyc_slit i)[0]'(by have := (hCyc_props i).1; omega)
    let C_comp : Fin N → Finset (Fin n_slit) := fun i => C_verts (b_anchor i)
    let S_slit : Fin N → List (Finset (Fin n_slit)) := fun i => F_sub (C_comp i)

    have hCycEdgeInB : ∀ (i : Fin N) (k : Fin (cyc_slit i).length),
        ({(cyc_slit i)[k.val]'k.isLt,
          (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin n_slit)) ∈ B_all :=
      fun i k => (hCyc_props i).2.2 k

    have hCycGetInV : ∀ (i : Fin N) (m : ℕ) (hm : m < (cyc_slit i).length),
        (cyc_slit i)[m]'hm ∈ V_all := by
      intro i m hm
      have he_B := hCycEdgeInB i ⟨m, hm⟩
      have he_E : _ ∈ E_all := (Finset.mem_filter.mp he_B).1
      rcases (Finset.mem_filter.mp he_E).2 with ⟨_, f, hf, hef⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf,
        hef (Finset.mem_insert_self _ _)⟩

    have hAnchorInV : ∀ i : Fin N, b_anchor i ∈ V_all :=
      fun i => hCycGetInV i 0 (by have := (hCyc_props i).1; omega)

    have hCycWalkSim : ∀ (i : Fin N) (m : ℕ) (hm : m < (cyc_slit i).length),
        sim (b_anchor i) ((cyc_slit i)[m]'hm) := by
      intro i m
      induction m with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm1
        have hm : m < (cyc_slit i).length := Nat.lt_of_succ_lt hm1
        have he_B := hCycEdgeInB i ⟨m, hm⟩
        have he_E : _ ∈ E_all := (Finset.mem_filter.mp he_B).1
        rcases (Finset.mem_filter.mp he_E).2 with ⟨_, f, hf, hef⟩
        have hMod : (m + 1) % (cyc_slit i).length = m + 1 := Nat.mod_eq_of_lt hm1
        have hm_f : (cyc_slit i)[m]'hm ∈ f := hef (Finset.mem_insert_self _ _)
        have hm1_raw : (cyc_slit i)[(m + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) ∈ f :=
          hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hEqElem :
            (cyc_slit i)[(m + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) =
              (cyc_slit i)[m + 1]'hm1 := by
          congr 1
        rw [hEqElem] at hm1_raw
        exact (ih hm).tail ⟨f, hf, hm_f, hm1_raw⟩

    have hCycMemInC : ∀ (i : Fin N) (u : Fin n_slit),
        u ∈ cyc_slit i → u ∈ C_comp i := by
      intro i u hu
      rcases List.mem_iff_getElem.mp hu with ⟨m, hm, rfl⟩
      exact (hMemC (b_anchor i) _).mpr ⟨hCycGetInV i m hm, hCycWalkSim i m hm⟩

    have hCycEdgeSubC : ∀ (i : Fin N) (k : Fin (cyc_slit i).length),
        ({(cyc_slit i)[k.val]'k.isLt,
          (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin n_slit)) ⊆ C_comp i := by
      intro i k
      refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
      · exact hCycMemInC i _ (List.getElem_mem _)
      · exact hCycMemInC i _ (List.getElem_mem _)

    have hVertCov : ∀ u ∈ V_all, ∃ i : Fin N, u ∈ C_comp i := by
      intro u hu
      obtain ⟨w, _, ⟨e, he_B, hwe⟩, h_uw⟩ := hF_reach u hu
      obtain ⟨i, k, rfl⟩ := hBdry_cov e he_B
      have hw_cyc : w ∈ cyc_slit i := by
        rcases Finset.mem_insert.mp hwe with rfl | hw2
        · exact List.getElem_mem _
        · rw [Finset.mem_singleton.mp hw2]
          exact List.getElem_mem _
      have hw_C : w ∈ C_comp i := hCycMemInC i w hw_cyc
      have h_bw : sim (b_anchor i) w := ((hMemC (b_anchor i) w).mp hw_C).2
      exact ⟨i, (hMemC (b_anchor i) u).mpr ⟨hu, h_bw.trans (sim_symm h_uw)⟩⟩

    let Reps : Finset (Finset (Fin n_slit)) :=
      (Finset.univ : Finset (Fin N)).image C_comp

    have hRepsDisj : ∀ C₁ ∈ Reps, ∀ C₂ ∈ Reps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨i₂, _, rfl⟩
      exact hC_disj_of_ne (b_anchor i₁) (b_anchor i₂) hne

    have hRepsSubInvariants : ∀ C ∈ Reps,
        let F_C := F_sub C
        F_C ≠ [] ∧
        F_C.Nodup ∧
        (∀ f ∈ F_C, f.card = 3) ∧
        surf2Verts n_slit F_C = C ∧
        surf2Edges n_slit F_C = E_all.filter (fun e => e ⊆ C) ∧
        surf2BdryEdges n_slit F_C = B_all.filter (fun e => e ⊆ C) ∧
        (∀ e ∈ surf2Edges n_slit F_C,
          (F_C.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (F_C.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (∀ v ∈ surf2Verts n_slit F_C,
          let lkEdges := (F_C.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges n_slit F_C, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        IsSimpleGraphConn (surf2Verts n_slit F_C) F_C := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
      rcases hC_props (b_anchor i) (hAnchorInV i) with ⟨hSub, hNe, hClop, hConn⟩
      exact hClopenSub (C_comp i) hSub hNe hClop hConn

    
    have hV_biUnion : Reps.biUnion (fun C => C) = V_all := by
      ext u
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨C, hC, huC⟩
        rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
        exact (hC_props (b_anchor i) (hAnchorInV i)).1 huC
      · intro hu
        obtain ⟨i, huC⟩ := hVertCov u hu
        exact ⟨C_comp i, Finset.mem_image_of_mem C_comp (Finset.mem_univ i), huC⟩

    have hV_card_sum :
        V_all.card = ∑ C ∈ Reps, (surf2Verts n_slit (F_sub C)).card := by
      rw [← hV_biUnion, Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne => hRepsDisj C₁ h₁ C₂ h₂ hne)]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [(hRepsSubInvariants C hC).2.2.2.1]

    have hE_biUnion : Reps.biUnion (fun C => E_all.filter (fun e => e ⊆ C)) = E_all := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, he_E, _⟩
        exact he_E
      · intro he_E
        rcases (Finset.mem_filter.mp he_E).2 with ⟨he_card, f, hf, hef⟩
        rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨x, hxe⟩
        have hx_V : x ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hef hxe⟩
        obtain ⟨i, hx_C⟩ := hVertCov x hx_V
        have hf_sub : f ⊆ C_comp i :=
          (hC_props (b_anchor i) (hAnchorInV i)).2.2.1 f hf ⟨x, hef hxe, hx_C⟩
        exact ⟨C_comp i, Finset.mem_image_of_mem C_comp (Finset.mem_univ i),
          he_E, Finset.Subset.trans hef hf_sub⟩

    have hE_card_sum :
        E_all.card = ∑ C ∈ Reps, (surf2Edges n_slit (F_sub C)).card := by
      have hPairwiseE : Set.PairwiseDisjoint (Reps : Set (Finset (Fin n_slit)))
          (fun C => E_all.filter (fun e => e ⊆ C)) := by
        intro C₁ hC₁ C₂ hC₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_filter.mp he₁ with ⟨he_E, he_sub₁⟩
        have he_sub₂ : e ⊆ C₂ := (Finset.mem_filter.mp he₂).2
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_E).2.1
        rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨x, hxe⟩
        exact Finset.disjoint_left.mp (hRepsDisj C₁ hC₁ C₂ hC₂ hne) (he_sub₁ hxe) (he_sub₂ hxe)
      rw [← hE_biUnion, Finset.card_biUnion hPairwiseE]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [(hRepsSubInvariants C hC).2.2.2.2.1]

    let F_set : Finset (Finset (Fin n_slit)) := F_slit.toFinset
    have hF_biUnion : Reps.biUnion (fun C => F_set.filter (fun f => f ⊆ C)) = F_set := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hf_set, _⟩
        exact hf_set
      · intro hf_set
        have hf : f ∈ F_slit := List.mem_toFinset.mp hf_set
        rcases Finset.card_pos.mp (by rw [hF_card3 f hf]; omega) with ⟨x, hxf⟩
        have hx_V : x ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hxf⟩
        obtain ⟨i, hx_C⟩ := hVertCov x hx_V
        have hf_sub : f ⊆ C_comp i :=
          (hC_props (b_anchor i) (hAnchorInV i)).2.2.1 f hf ⟨x, hxf, hx_C⟩
        exact ⟨C_comp i, Finset.mem_image_of_mem C_comp (Finset.mem_univ i), hf_set, hf_sub⟩

    have hF_len_sum :
        F_slit.length = ∑ C ∈ Reps, (F_sub C).length := by
      have hPairwiseF : Set.PairwiseDisjoint (Reps : Set (Finset (Fin n_slit)))
          (fun C => F_set.filter (fun f => f ⊆ C)) := by
        intro C₁ hC₁ C₂ hC₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        rcases Finset.mem_filter.mp hf₁ with ⟨hf_set, hf_sub₁⟩
        have hf_sub₂ : f ⊆ C₂ := (Finset.mem_filter.mp hf₂).2
        have hf : f ∈ F_slit := List.mem_toFinset.mp hf_set
        rcases Finset.card_pos.mp (by rw [hF_card3 f hf]; omega) with ⟨x, hxf⟩
        exact Finset.disjoint_left.mp (hRepsDisj C₁ hC₁ C₂ hC₂ hne) (hf_sub₁ hxf) (hf_sub₂ hxf)
      rw [← List.toFinset_card_of_nodup hF_nodup]
      change F_set.card = _
      rw [← hF_biUnion, Finset.card_biUnion hPairwiseF]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hEqSet : F_set.filter (fun f => f ⊆ C) = (F_sub C).toFinset := by
        ext f
        simp only [F_set, F_sub, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq]
      rw [hEqSet, List.toFinset_card_of_nodup (hF_nodup.filter _)]

    
    let chiSub : Finset (Fin n_slit) → ℤ := fun C =>
      ((surf2Verts n_slit (F_sub C)).card : ℤ) -
      ((surf2Edges n_slit (F_sub C)).card : ℤ) +
      ((F_sub C).length : ℤ)

    have hChiSumEqN : (∑ C ∈ Reps, chiSub C) = (N : ℤ) := by
      have hAlg : (∑ C ∈ Reps, chiSub C) =
          ((∑ C ∈ Reps, (surf2Verts n_slit (F_sub C)).card : ℕ) : ℤ) -
          ((∑ C ∈ Reps, (surf2Edges n_slit (F_sub C)).card : ℕ) : ℤ) +
          ((∑ C ∈ Reps, (F_sub C).length : ℕ) : ℤ) := by
        simp only [chiSub, Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hAlg, ← hV_card_sum, ← hE_card_sum, ← hF_len_sum]
      exact hF_euler

    have hChiSubLeOne : ∀ C ∈ Reps, chiSub C ≤ 1 := by
      intro C hC
      have hInv := hRepsSubInvariants C hC
      rcases Finset.mem_image.mp hC with ⟨i, _, hCi⟩
      have hBdryNeC : (surf2BdryEdges n_slit (F_sub C)).Nonempty := by
        rw [← hCi, (hRepsSubInvariants (C_comp i) (hCi ▸ hC)).2.2.2.2.2.1]
        let k₀ : Fin (cyc_slit i).length := ⟨0, by have := (hCyc_props i).1; omega⟩
        exact ⟨_, Finset.mem_filter.mpr ⟨hCycEdgeInB i k₀, hCycEdgeSubC i k₀⟩⟩
      exact hEulerLeOne (F_sub C)
        hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2.2.2.2.1
        (fun v hv => (hInv.2.2.2.2.2.2.2.1 v hv).1)
        hInv.2.2.2.2.2.2.2.2
        hBdryNeC

    have hGapNonneg : ∀ C ∈ Reps, (0 : ℤ) ≤ 1 - chiSub C := by
      intro C hC
      have := hChiSubLeOne C hC
      omega

    have hGapSumExpr : (∑ C ∈ Reps, (1 - chiSub C)) = (Reps.card : ℤ) - (N : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hChiSumEqN]

    have hRepsCardGeN : (N : ℤ) ≤ (Reps.card : ℤ) := by
      have hNonneg : (0 : ℤ) ≤ ∑ C ∈ Reps, (1 - chiSub C) := Finset.sum_nonneg hGapNonneg
      omega

    have hRepsCardLeN : Reps.card ≤ N := by
      have hle := Finset.card_image_le (f := C_comp) (s := (Finset.univ : Finset (Fin N)))
      simpa [Reps] using hle

    have hRepsCardEqN : Reps.card = N := by omega

    have hCompInjOn : Set.InjOn C_comp ((Finset.univ : Finset (Fin N)) : Set (Fin N)) := by
      apply Finset.card_image_iff.mp
      simpa [Reps] using hRepsCardEqN

    have hCompDisj : ∀ i i' : Fin N, i ≠ i' → Disjoint (C_comp i) (C_comp i') := by
      intro i i' hii'
      have hNeC : C_comp i ≠ C_comp i' := fun hEq =>
        hii' (hCompInjOn (Finset.mem_univ i) (Finset.mem_univ i') hEq)
      exact hC_disj_of_ne (b_anchor i) (b_anchor i') hNeC

    have hChiSubEqOne : ∀ i : Fin N, chiSub (C_comp i) = 1 := by
      intro i
      have hSumZero : (∑ C ∈ Reps, (1 - chiSub C)) = 0 := by
        rw [hGapSumExpr, hRepsCardEqN, sub_self]
      have hZeroAt := (Finset.sum_eq_zero_iff_of_nonneg hGapNonneg).mp hSumZero
        (C_comp i) (Finset.mem_image_of_mem C_comp (Finset.mem_univ i))
      omega

    
    have hBdryEdgesCompIff : ∀ (i : Fin N) (e : Finset (Fin n_slit)),
        e ∈ surf2BdryEdges n_slit (S_slit i) ↔
          ∃ k : Fin (cyc_slit i).length,
            e = {(cyc_slit i)[k.val]'k.isLt,
                 (cyc_slit i)[(k.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} := by
      intro i e
      have hMemCi : C_comp i ∈ Reps := Finset.mem_image_of_mem C_comp (Finset.mem_univ i)
      rw [(hRepsSubInvariants (C_comp i) hMemCi).2.2.2.2.2.1]
      constructor
      · intro he_filt
        rcases Finset.mem_filter.mp he_filt with ⟨he_B, he_sub⟩
        obtain ⟨i', k, he_eq⟩ := hBdry_cov e he_B
        have hx_e : (cyc_slit i')[k.val]'k.isLt ∈ e := by
          rw [he_eq]
          exact Finset.mem_insert_self _ _
        have hx_Ci : (cyc_slit i')[k.val]'k.isLt ∈ C_comp i := he_sub hx_e
        have hx_Ci' : (cyc_slit i')[k.val]'k.isLt ∈ C_comp i' :=
          hCycMemInC i' _ (List.getElem_mem _)
        have hi_eq : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hCompDisj i' i hne) hx_Ci' hx_Ci
        subst hi_eq
        exact ⟨k, he_eq⟩
      · rintro ⟨k, rfl⟩
        exact Finset.mem_filter.mpr ⟨hCycEdgeInB i k, hCycEdgeSubC i k⟩

    have hBdryVertCompIff : ∀ (i : Fin N) (v : Fin n_slit),
        v ∈ cyc_slit i ↔ ∃ e ∈ surf2BdryEdges n_slit (S_slit i), v ∈ e := by
      intro i v
      constructor
      · intro hv
        rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
        let k : Fin (cyc_slit i).length := ⟨m, hm⟩
        refine ⟨_, (hBdryEdgesCompIff i _).mpr ⟨k, rfl⟩, Finset.mem_insert_self _ _⟩
      · rintro ⟨e, he, hve⟩
        rcases (hBdryEdgesCompIff i e).mp he with ⟨k, rfl⟩
        rcases Finset.mem_insert.mp hve with rfl | hv2
        · exact List.getElem_mem _
        · rw [Finset.mem_singleton.mp hv2]
          exact List.getElem_mem _

    refine ⟨S_slit, ?_, ?_, ?_⟩
    · intro i
      have hMemCi : C_comp i ∈ Reps := Finset.mem_image_of_mem C_comp (Finset.mem_univ i)
      have hInv := hRepsSubInvariants (C_comp i) hMemCi
      let k₀ : Fin (cyc_slit i).length := ⟨0, by have := (hCyc_props i).1; omega⟩
      have hBdryNe_i : (surf2BdryEdges n_slit (S_slit i)).Nonempty :=
        ⟨_, (hBdryEdgesCompIff i _).mpr ⟨k₀, rfl⟩⟩
      have hBdryConn_i : ∀ u : Fin n_slit, (∃ e ∈ surf2BdryEdges n_slit (S_slit i), u ∈ e) →
          ∀ v : Fin n_slit, (∃ e ∈ surf2BdryEdges n_slit (S_slit i), v ∈ e) →
            Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges n_slit (S_slit i), a ∈ e ∧ b ∈ e) u v := by
        let R_Bi : Fin n_slit → Fin n_slit → Prop :=
          fun a b => ∃ e ∈ surf2BdryEdges n_slit (S_slit i), a ∈ e ∧ b ∈ e
        have hBi_symm : ∀ {a b : Fin n_slit},
            Relation.ReflTransGen R_Bi a b → Relation.ReflTransGen R_Bi b a := by
          intro a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail m x _ hstep ih =>
            rcases hstep with ⟨e, he, hm, hx⟩
            exact (Relation.ReflTransGen.single ⟨e, he, hx, hm⟩).trans ih
        have hBi_walk : ∀ (m : ℕ) (hm : m < (cyc_slit i).length),
            Relation.ReflTransGen R_Bi (b_anchor i) ((cyc_slit i)[m]'hm) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro hm1
            have hm : m < (cyc_slit i).length := Nat.lt_of_succ_lt hm1
            let km : Fin (cyc_slit i).length := ⟨m, hm⟩
            have he_mem :
                ({(cyc_slit i)[km.val]'km.isLt,
                  (cyc_slit i)[(km.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt km.isLt))} :
                    Finset (Fin n_slit)) ∈ surf2BdryEdges n_slit (S_slit i) :=
              (hBdryEdgesCompIff i _).mpr ⟨km, rfl⟩
            have hMod : (km.val + 1) % (cyc_slit i).length = m + 1 := Nat.mod_eq_of_lt hm1
            have hEqElem :
                (cyc_slit i)[(km.val + 1) % (cyc_slit i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt km.isLt)) =
                  (cyc_slit i)[m + 1]'hm1 := by
              congr 1
            refine (ih hm).tail ⟨_, he_mem, Finset.mem_insert_self _ _, ?_⟩
            rw [← hEqElem]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        intro u hu v hv
        rcases List.mem_iff_getElem.mp ((hBdryVertCompIff i u).mpr hu) with ⟨mu, hmu, rfl⟩
        rcases List.mem_iff_getElem.mp ((hBdryVertCompIff i v).mpr hv) with ⟨mv, hmv, rfl⟩
        exact (hBi_symm (hBi_walk mu hmu)).trans (hBi_walk mv hmv)
      refine ⟨?_, ?_⟩
      · exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.2.2.2.1,
          hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2,
          hBdryNe_i, hBdryConn_i, hChiSubEqOne i⟩
      · exact ⟨(hCyc_props i).1, (hCyc_props i).2.1, hBdryVertCompIff i,
          fun k => (hBdryEdgesCompIff i _).mpr ⟨k, rfl⟩⟩
    · intro f
      constructor
      · intro hf
        rcases Finset.card_pos.mp (by rw [hF_card3 f hf]; omega) with ⟨x, hxf⟩
        have hx_V : x ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hxf⟩
        obtain ⟨i, hx_C⟩ := hVertCov x hx_V
        have hf_sub : f ⊆ C_comp i :=
          (hC_props (b_anchor i) (hAnchorInV i)).2.2.1 f hf ⟨x, hxf, hx_C⟩
        exact ⟨i, List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub⟩⟩
      · rintro ⟨i, hf⟩
        exact (List.mem_filter.mp hf).1
    · intro i i' hii'
      have hMemCi : C_comp i ∈ Reps := Finset.mem_image_of_mem C_comp (Finset.mem_univ i)
      have hMemCi' : C_comp i' ∈ Reps := Finset.mem_image_of_mem C_comp (Finset.mem_univ i')
      rw [(hRepsSubInvariants (C_comp i) hMemCi).2.2.2.1,
        (hRepsSubInvariants (C_comp i') hMemCi').2.2.2.1]
      exact hCompDisj i i' hii'

  · 
    intro n_dst π S cyc hDisk hWalk hInj
    let V_S : Finset (Fin n_slit) := surf2Verts n_slit S
    let E_S : Finset (Finset (Fin n_slit)) := surf2Edges n_slit S
    let B_S : Finset (Finset (Fin n_slit)) := surf2BdryEdges n_slit S
    let S' : List (Finset (Fin n_dst)) := S.map (fun f => f.image π)

    have hTriSub : ∀ f ∈ S, f ⊆ V_S :=
      fun f hf x hxf => Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hxf⟩
    have hEdgeSub : ∀ e ∈ E_S, e ⊆ V_S := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨_, f, hf, hef⟩
      exact Finset.Subset.trans hef (hTriSub f hf)
    have hBdrySub : ∀ e ∈ B_S, e ⊆ V_S :=
      fun e he => hEdgeSub e (Finset.mem_filter.mp he).1
    have hCycSub : ∀ v ∈ cyc, v ∈ V_S := by
      intro v hv
      rcases (hWalk.2.2.1 v).mp hv with ⟨e, he, hve⟩
      exact hBdrySub e he hve

    have hCardImg : ∀ {s : Finset (Fin n_slit)}, s ⊆ V_S → (s.image π).card = s.card :=
      fun hs => Finset.card_image_of_injOn (hInj.mono (Finset.coe_subset.mpr hs))

    have hMemImg : ∀ {v : Fin n_slit} {t : Finset (Fin n_slit)},
        v ∈ V_S → t ⊆ V_S → (π v ∈ t.image π ↔ v ∈ t) := by
      intro v t hv ht
      constructor
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
        have hyv : y = v := hInj (ht hy) hv hy_eq
        rwa [← hyv]
      · exact Finset.mem_image_of_mem π

    have hSubImg : ∀ {s t : Finset (Fin n_slit)},
        s ⊆ V_S → t ⊆ V_S → (s.image π ⊆ t.image π ↔ s ⊆ t) := by
      intro s t hs ht
      constructor
      · intro hsub x hxs
        exact (hMemImg (hs hxs) ht).mp (hsub (Finset.mem_image_of_mem π hxs))
      · exact Finset.image_subset_image

    have hEqImg : ∀ {s t : Finset (Fin n_slit)},
        s ⊆ V_S → t ⊆ V_S → (s.image π = t.image π ↔ s = t) := by
      intro s t hs ht
      constructor
      · intro hEq
        exact Finset.Subset.antisymm
          ((hSubImg hs ht).mp hEq.subset)
          ((hSubImg ht hs).mp hEq.symm.subset)
      · rintro rfl
        rfl

    have hSdiffImg : ∀ {v : Fin n_slit} {t : Finset (Fin n_slit)},
        v ∈ V_S → t ⊆ V_S → (t.image π) \ {π v} = (t \ {v}).image π := by
      intro v t hv ht
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxt, rfl⟩, hne⟩
        exact ⟨x, ⟨hxt, fun hxv => hne (congrArg π hxv)⟩, rfl⟩
      · rintro ⟨x, ⟨hxt, hxv⟩, rfl⟩
        exact ⟨⟨x, hxt, rfl⟩, fun hπ => hxv (hInj (ht hxt) hv hπ)⟩

    have hPushGraphConn : ∀ (verts : Finset (Fin n_slit)) (cells : List (Finset (Fin n_slit))),
        IsSimpleGraphConn verts cells →
        IsSimpleGraphConn (verts.image π) (cells.map (fun c => c.image π)) := by
      intro verts cells ⟨hNe, hWalkConn⟩
      have hPushWalk : ∀ {x y : Fin n_slit},
          Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x y →
          Relation.ReflTransGen
            (fun a b => ∃ c' ∈ cells.map (fun c => c.image π), a ∈ c' ∧ b ∈ c') (π x) (π y) := by
        intro x y hPath
        induction hPath with
        | refl => exact Relation.ReflTransGen.refl
        | @tail m b _ hstep ih =>
          rcases hstep with ⟨c, hc, hm, hb⟩
          exact ih.tail ⟨c.image π, List.mem_map_of_mem hc,
            Finset.mem_image_of_mem π hm, Finset.mem_image_of_mem π hb⟩
      refine ⟨hNe.image π, ?_⟩
      intro u' hu' w' hw'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      exact hPushWalk (hWalkConn u hu w hw)

    have hVertsEq : surf2Verts n_dst S' = V_S.image π := by
      ext w
      simp only [surf2Verts, S', V_S, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hwf⟩
        rcases Finset.mem_image.mp hwf with ⟨x, hxf, rfl⟩
        exact ⟨x, ⟨f, hf, hxf⟩, rfl⟩
      · rintro ⟨x, ⟨f, hf, hxf⟩, rfl⟩
        exact ⟨f.image π, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem π hxf⟩

    have hEdgesEq : surf2Edges n_dst S' = E_S.image (fun e => e.image π) := by
      ext e'
      simp only [surf2Edges, E_S, S', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨he'_card, _, ⟨f, hf, rfl⟩, he'_sub⟩
        let e : Finset (Fin n_slit) := f.filter (fun x => π x ∈ e')
        have he_sub_f : e ⊆ f := Finset.filter_subset _ f
        have he_sub_V : e ⊆ V_S := Finset.Subset.trans he_sub_f (hTriSub f hf)
        have he_img : e.image π = e' := by
          ext w
          simp only [e, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hxw⟩, rfl⟩
            exact hxw
          · intro hw
            rcases Finset.mem_image.mp (he'_sub hw) with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hw⟩, rfl⟩
        have he_card : e.card = 2 := by
          rw [← hCardImg he_sub_V, he_img, he'_card]
        exact ⟨e, ⟨he_card, f, hf, he_sub_f⟩, he_img⟩
      · rintro ⟨e, ⟨he_card, f, hf, hef⟩, rfl⟩
        have he_sub_V : e ⊆ V_S := Finset.Subset.trans hef (hTriSub f hf)
        exact ⟨by rw [hCardImg he_sub_V, he_card],
          f.image π, ⟨f, hf, rfl⟩, Finset.image_subset_image hef⟩

    have hMultLen : ∀ {s : Finset (Fin n_slit)}, s ⊆ V_S →
        (S'.filter (fun f' => decide (s.image π ⊆ f'))).length =
          (S.filter (fun f => decide (s ⊆ f))).length := by
      intro s hs
      dsimp only [S']
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun f hf => ?_)
      exact decide_eq_decide.mpr (hSubImg hs (hTriSub f hf))

    have hBdryEdgesEq : surf2BdryEdges n_dst S' = B_S.image (fun e => e.image π) := by
      ext e'
      simp only [surf2BdryEdges, B_S, hEdgesEq, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hlen⟩
        rw [hMultLen (hEdgeSub e he)] at hlen
        exact ⟨e, ⟨he, hlen⟩, rfl⟩
      · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
        refine ⟨⟨e, he, rfl⟩, ?_⟩
        rw [hMultLen (hEdgeSub e he)]
        exact hlen

    
    have hDisk' : IsCombDisk2 n_dst S' := by
      have hS'_ne : S' ≠ [] := by
        intro hnil
        exact hDisk.1 (List.map_eq_nil_iff.mp hnil)
      have hS'_nodup : S'.Nodup :=
        hDisk.2.1.map_on fun f₁ hf₁ f₂ hf₂ hEq =>
          (hEqImg (hTriSub f₁ hf₁) (hTriSub f₂ hf₂)).mp hEq
      have hS'_card3 : ∀ f' ∈ S', f'.card = 3 := by
        intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [hCardImg (hTriSub f hf)]
        exact hDisk.2.2.1 f hf
      have hS'_mult : ∀ e' ∈ surf2Edges n_dst S',
          (S'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
          (S'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
        intro e' he'
        rw [hEdgesEq] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hMultLen (hEdgeSub e he)]
        exact hDisk.2.2.2.1 e he
      have hS'_link : ∀ v' ∈ surf2Verts n_dst S',
          let lkEdges' := (S'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          IsSimpleGraphConn lkVerts' lkEdges' ∧
          ((∃ e' ∈ surf2BdryEdges n_dst S', v' ∈ e') →
            (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts',
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges n_dst S', v' ∈ e') →
            ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
        intro v' hv'
        rw [hVertsEq] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        let lkEdges := (S.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let lkEdges' := (S'.filter (fun f' => decide (π v ∈ f'))).map (fun f' => f' \ {π v})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        have hLkSub : ∀ s ∈ lkEdges, s ⊆ V_S := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          exact Finset.Subset.trans Finset.sdiff_subset (hTriSub f (List.mem_filter.mp hf_filt).1)
        have hLkVertsSub : lkVerts ⊆ V_S := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
          exact hLkSub s hs hus
        have hLkEdgesEq : lkEdges' = lkEdges.map (fun s => s.image π) := by
          dsimp only [lkEdges', lkEdges, S']
          rw [List.filter_map, List.map_map, List.map_map]
          have hFiltCongr :
              S.filter ((fun f' => decide (π v ∈ f')) ∘ (fun f => f.image π)) =
                S.filter (fun f => decide (v ∈ f)) :=
            List.filter_congr fun f hf => decide_eq_decide.mpr (hMemImg hv (hTriSub f hf))
          rw [hFiltCongr]
          exact List.map_congr_left fun f hf =>
            hSdiffImg hv (hTriSub f (List.mem_filter.mp hf).1)
        have hLkVertsEq : lkVerts' = lkVerts.image π := by
          ext u'
          simp only [lkVerts', lkVerts, hLkEdgesEq, Finset.mem_filter, Finset.mem_univ,
            true_and, List.mem_map, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, hus⟩
            rcases Finset.mem_image.mp hus with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
          · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
            exact ⟨s.image π, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem π hus⟩
        have hLkDegEq : ∀ u ∈ lkVerts,
            (lkEdges'.filter (fun s' => decide (π u ∈ s'))).length =
              (lkEdges.filter (fun s => decide (u ∈ s))).length := by
          intro u hu
          rw [hLkEdgesEq, List.filter_map, List.length_map]
          refine congrArg List.length (List.filter_congr fun s hs => ?_)
          exact decide_eq_decide.mpr (hMemImg (hLkVertsSub hu) (hLkSub s hs))
        have hOnBdryIff :
            (∃ e' ∈ surf2BdryEdges n_dst S', π v ∈ e') ↔ (∃ e ∈ B_S, v ∈ e) := by
          rw [hBdryEdgesEq]
          constructor
          · rintro ⟨_, he', hmem⟩
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            exact ⟨e, he, (hMemImg hv (hBdrySub e he)).mp hmem⟩
          · rintro ⟨e, he, hve⟩
            exact ⟨e.image π, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem π hve⟩
        have hLkOrig := hDisk.2.2.2.2.1 v hv
        dsimp only at hLkOrig ⊢
        change IsSimpleGraphConn lkVerts' lkEdges' ∧
          ((∃ e' ∈ surf2BdryEdges n_dst S', π v ∈ e') →
            (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts',
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges n_dst S', π v ∈ e') →
            ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2)
        refine ⟨?_, ?_, ?_⟩
        · rw [hLkVertsEq, hLkEdgesEq]
          exact hPushGraphConn lkVerts lkEdges hLkOrig.1
        · intro hBdry'
          have hBdry : ∃ e ∈ B_S, v ∈ e := hOnBdryIff.mp hBdry'
          have hBOrig := hLkOrig.2.1 hBdry
          refine ⟨?_, ?_⟩
          · have hDeg1SetEq :
                lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                  (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image π := by
              ext u'
              simp only [hLkVertsEq, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, hdeg1⟩
                rw [hLkDegEq u hu] at hdeg1
                exact ⟨u, ⟨hu, hdeg1⟩, rfl⟩
              · rintro ⟨u, ⟨hu, hdeg1⟩, rfl⟩
                refine ⟨⟨u, hu, rfl⟩, ?_⟩
                rw [hLkDegEq u hu]
                exact hdeg1
            rw [hDeg1SetEq, hCardImg (Finset.Subset.trans (Finset.filter_subset _ _) hLkVertsSub)]
            exact hBOrig.1
          · intro u' hu'
            rw [hLkVertsEq] at hu'
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            rw [hLkDegEq u hu]
            exact hBOrig.2 u hu
        · intro hNotBdry' u' hu'
          have hNotBdry : ¬ ∃ e ∈ B_S, v ∈ e := fun h => hNotBdry' (hOnBdryIff.mpr h)
          rw [hLkVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hLkDegEq u hu]
          exact hLkOrig.2.2 hNotBdry u hu
      have hS'_conn : IsSimpleGraphConn (surf2Verts n_dst S') S' := by
        rw [hVertsEq]
        exact hPushGraphConn V_S S hDisk.2.2.2.2.2.1
      have hS'_bdryNe : (surf2BdryEdges n_dst S').Nonempty := by
        rw [hBdryEdgesEq]
        exact hDisk.2.2.2.2.2.2.1.image _
      have hS'_bdryConn : ∀ u' : Fin n_dst, (∃ e' ∈ surf2BdryEdges n_dst S', u' ∈ e') →
          ∀ w' : Fin n_dst, (∃ e' ∈ surf2BdryEdges n_dst S', w' ∈ e') →
            Relation.ReflTransGen (fun a b => ∃ e' ∈ surf2BdryEdges n_dst S', a ∈ e' ∧ b ∈ e') u' w' := by
        have hPushBdryWalk : ∀ {x y : Fin n_slit},
            Relation.ReflTransGen (fun a b => ∃ e ∈ B_S, a ∈ e ∧ b ∈ e) x y →
            Relation.ReflTransGen
              (fun a b => ∃ e' ∈ surf2BdryEdges n_dst S', a ∈ e' ∧ b ∈ e') (π x) (π y) := by
          intro x y hPath
          induction hPath with
          | refl => exact Relation.ReflTransGen.refl
          | @tail m b _ hstep ih =>
            rcases hstep with ⟨e, he, hm, hb⟩
            refine ih.tail ⟨e.image π, ?_, Finset.mem_image_of_mem π hm, Finset.mem_image_of_mem π hb⟩
            rw [hBdryEdgesEq]
            exact Finset.mem_image_of_mem _ he
        intro u' ⟨e₁', he₁', hu'⟩ w' ⟨e₂', he₂', hw'⟩
        rw [hBdryEdgesEq] at he₁' he₂'
        rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hue₁, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hwe₂, rfl⟩
        exact hPushBdryWalk (hDisk.2.2.2.2.2.2.2.1 u ⟨e₁, he₁, hue₁⟩ w ⟨e₂, he₂, hwe₂⟩)
      have hS'_euler :
          ((surf2Verts n_dst S').card : ℤ) - ((surf2Edges n_dst S').card : ℤ) + (S'.length : ℤ) = 1 := by
        have hVC : (surf2Verts n_dst S').card = V_S.card := by
          rw [hVertsEq, hCardImg Finset.Subset.rfl]
        have hEC : (surf2Edges n_dst S').card = E_S.card := by
          rw [hEdgesEq]
          refine Finset.card_image_of_injOn ?_
          intro e₁ he₁ e₂ he₂ hEq
          exact (hEqImg (hEdgeSub e₁ he₁) (hEdgeSub e₂ he₂)).mp hEq
        have hLC : S'.length = S.length := List.length_map _
        rw [hVC, hEC, hLC]
        exact hDisk.2.2.2.2.2.2.2.2
      exact ⟨hS'_ne, hS'_nodup, hS'_card3, hS'_mult, hS'_link,
        hS'_conn, hS'_bdryNe, hS'_bdryConn, hS'_euler⟩

    
    have hWalk' : IsBdryCycleWalk2 n_dst S' (cyc.map π) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_map]
        exact hWalk.1
      · exact hWalk.2.1.map_on fun x hx y hy hEq => hInj (hCycSub x hx) (hCycSub y hy) hEq
      · intro v'
        rw [hBdryEdgesEq]
        constructor
        · intro hv'
          rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
          rcases (hWalk.2.2.1 v).mp hv with ⟨e, he, hve⟩
          exact ⟨e.image π, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem π hve⟩
        · rintro ⟨_, he', hv'⟩
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨v, hve, rfl⟩
          exact List.mem_map_of_mem ((hWalk.2.2.1 v).mpr ⟨e, he, hve⟩)
      · intro k
        let k₀ : Fin cyc.length := ⟨k.val, by simpa using k.isLt⟩
        have hk1_lt : (k₀.val + 1) % cyc.length < cyc.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)
        have hGet0 : (cyc.map π)[k.val]'k.isLt = π (cyc[k₀.val]'k₀.isLt) := by
          simp [k₀]
        have hGet1 :
            (cyc.map π)[(k.val + 1) % (cyc.map π).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              π (cyc[(k₀.val + 1) % cyc.length]'hk1_lt) := by
          simp [k₀]
        rw [hGet0, hGet1, hBdryEdgesEq]
        have hPairImg :
            ({π (cyc[k₀.val]'k₀.isLt), π (cyc[(k₀.val + 1) % cyc.length]'hk1_lt)} : Finset (Fin n_dst)) =
              ({cyc[k₀.val]'k₀.isLt, cyc[(k₀.val + 1) % cyc.length]'hk1_lt} : Finset (Fin n_slit)).image π := by
          simp [Finset.image_insert, Finset.image_singleton]
        rw [hPairImg]
        exact Finset.mem_image_of_mem _ (hWalk.2.2.2 k₀)

    exact ⟨hDisk', hWalk', hVertsEq, hBdryEdgesEq⟩


theorem multi_arc_annulus_zero_cloning_disk_strips : ∀ (K : List AnnTri3) (C_bot C_top : List R3)
      (hPos_bot : 0 < C_bot.length) (hPos_top : 0 < C_top.length)
      (γs : List (List R3)) (m_bot m_top : Fin γs.length → ℤ),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      annNegTwoChi K = 0 →
      (∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w) →
      IsBdryCycleDecomposition K C_bot C_top →
      2 ≤ γs.length →
      (∀ i : Fin γs.length,
        IsChordlessSpanningArc K
          {y : R3 | ∃ e ∈ cycleDirEdges C_bot, y ∈ segment ℝ e.1 e.2}
          {y : R3 | ∃ e ∈ cycleDirEdges C_top, y ∈ segment ℝ e.1 e.2}
          (γs[i.val]'i.isLt)) →
      (∀ i j : Fin γs.length, i ≠ j →
        Disjoint (polyChain3D (γs[i.val]'i.isLt)) (polyChain3D (γs[j.val]'j.isLt))) →
      StrictMono m_bot →
      (∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
        m_bot ⟨γs.length - 1, hL⟩ < m_bot ⟨0, h0⟩ + (C_bot.length : ℤ)) →
      StrictMono m_top →
      (∀ (h0 : 0 < γs.length) (hL : γs.length - 1 < γs.length),
        m_top ⟨γs.length - 1, hL⟩ < m_top ⟨0, h0⟩ + (C_top.length : ℤ)) →
      (∀ i : Fin γs.length, ∀ h0 : 0 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[0]'h0 = cycGet C_bot hPos_bot (m_bot i)) →
      (∀ i : Fin γs.length, ∀ hL : (γs[i.val]'i.isLt).length - 1 < (γs[i.val]'i.isLt).length,
        (γs[i.val]'i.isLt)[(γs[i.val]'i.isLt).length - 1]'hL =
          cycGet C_top.reverse (Nat.lt_of_lt_of_eq hPos_top C_top.length_reverse.symm) (m_top i)) →
      ∃ (n_st : Fin γs.length → ℕ)
        (tris_st : (i : Fin γs.length) → List (Finset (Fin (n_st i))))
        (cyc_st : (i : Fin γs.length) → List (Fin (n_st i)))
        (pos_st : (i : Fin γs.length) → Fin (n_st i) → R3),
        (∀ i : Fin γs.length,
          let i_nxt : Fin γs.length :=
            ⟨(i.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          let m_lo_bot : ℤ := m_bot i
          let m_hi_bot : ℤ :=
            if i.val + 1 < γs.length then m_bot i_nxt
            else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (C_bot.length : ℤ)
          let m_lo_top : ℤ := m_top i
          let m_hi_top : ℤ :=
            if i.val + 1 < γs.length then m_top i_nxt
            else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (C_top.length : ℤ)
          let hRev_top : 0 < C_top.reverse.length :=
            Nat.lt_of_lt_of_eq hPos_top C_top.length_reverse.symm
          let γ_L := γs[i.val]'i.isLt
          let γ_R := γs[i_nxt.val]'i_nxt.isLt
          let B_top_walk : List R3 :=
            (List.range (m_hi_top - m_lo_top).toNat).map
              (fun r => cycGet C_top.reverse hRev_top (m_hi_top - (r : ℤ)))
          let B_bot_walk : List R3 :=
            (List.range (m_hi_bot - m_lo_bot).toNat).map
              (fun r => cycGet C_bot hPos_bot (m_lo_bot + (r : ℤ)))
          let geom_i : (Fin (n_st i) → ℝ) → R3 := fun w => ∑ v : Fin (n_st i), w v • pos_st i v
          IsCombDisk2 (n_st i) (tris_st i) ∧
          IsBdryCycleWalk2 (n_st i) (tris_st i) (cyc_st i) ∧
          Set.InjOn geom_i (surf2Carrier (n_st i) (tris_st i)) ∧
          (cyc_st i).map (pos_st i) =
            γ_R.dropLast ++ B_top_walk ++ γ_L.reverse.dropLast ++ B_bot_walk ∧
          (geom_i '' surf2Carrier (n_st i) (tris_st i)) ∩ annBdryCarrier K ⊆
            geom_i '' surf2BdryCarrier (n_st i) (tris_st i) ∧
          (∀ j : Fin γs.length, j ≠ i → j ≠ i_nxt →
            Disjoint (geom_i '' surf2Carrier (n_st i) (tris_st i))
              (polyChain3D (γs[j.val]'j.isLt)))) ∧
        (⋃ i : Fin γs.length,
          (fun w => ∑ v : Fin (n_st i), w v • pos_st i v) ''
            surf2Carrier (n_st i) (tris_st i)) = annSurfCarrier K ∧
        (∀ i i' : Fin γs.length, i ≠ i' →
          let i_nxt : Fin γs.length :=
            ⟨(i.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          let i'_nxt : Fin γs.length :=
            ⟨(i'.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
          let geom_i : (Fin (n_st i) → ℝ) → R3 := fun w => ∑ v : Fin (n_st i), w v • pos_st i v
          let geom_i' : (Fin (n_st i') → ℝ) → R3 := fun w => ∑ v : Fin (n_st i'), w v • pos_st i' v
          (geom_i '' surf2Carrier (n_st i) (tris_st i)) ∩
            (geom_i' '' surf2Carrier (n_st i') (tris_st i')) ⊆
              (polyChain3D (γs[i.val]'i.isLt) ∪ polyChain3D (γs[i_nxt.val]'i_nxt.isLt)) ∩
                (polyChain3D (γs[i'.val]'i'.isLt) ∪ polyChain3D (γs[i'_nxt.val]'i'_nxt.isLt))) :=
by
  intro K C_bot C_top hPos_bot hPos_top γs m_bot m_top
    hKne hOri hChi0 hConn3D hBdryDecomp hLen2 hArcs3D hDisj3D
    hMono_bot hWrap_bot hMono_top hWrap_top hEnd_bot hEnd_top
  obtain ⟨n_V, pos_V, tris_K, c_bot, c_top, hBot, hTop, αs, hLen_α,
      hInj_pos, hMap_bot, hMap_top, hMap_αs, hChi_eq, hConn_K, hComb,
      hSimplexHull, hCarrier_eq, hInj_geom, hBdry_sub, hInter_tri, hInter_seg⟩ :=
    oriented_tri_surf_comb_lift_and_bary_geom K C_bot C_top hPos_bot hPos_top γs m_bot m_top
      hKne hOri hConn3D hBdryDecomp hLen2 hArcs3D hDisj3D
      hMono_bot hWrap_bot hMono_top hWrap_top hEnd_bot hEnd_top
  let m_bot' : Fin αs.length → ℤ := fun j => m_bot ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
  let m_top' : Fin αs.length → ℤ := fun j => m_top ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen_α⟩
  let geom : (Fin n_V → ℝ) → R3 := fun w => ∑ v : Fin n_V, w v • pos_V v
  have hChi_comb : combNegTwoChi n_V tris_K = 0 := hChi_eq.trans hChi0
  obtain ⟨fan_R, fan_L, hFan, hBaseCyc, hArcClones, hDupClones, hBdryClones, hTwinEdges⟩ :=
    multi_arc_fan_sector_split_and_twin_edges n_V tris_K c_bot c_top hBot hTop αs m_bot' m_top' hComb
  let n_slit : ℕ := n_V + (msSlitVerts αs).length
  let F_slit : List (Finset (Fin n_slit)) := msSlitFinsetTris tris_K αs fan_L
  let π : Fin n_slit → Fin n_V := msPi αs
  let cyc_slit : Fin αs.length → List (Fin n_slit) :=
    msStripCycSlit c_bot c_top hBot hTop αs m_bot' m_top'
  obtain ⟨hF_ne, hF_nodup, hF_card3, hF_map_eq, hF_mult, hF_link,
      hCyc_props, hCyc_disj, hBdry_cov, hF_reach, hF_euler⟩ :=
    cloned_multi_slit_surf_links_bdry_and_euler n_V tris_K c_bot c_top hBot hTop αs m_bot' m_top'
      fan_R fan_L hComb hFan hChi_comb hConn_K
  have hN2_α : 2 ≤ αs.length := by omega
  have hN1_α : 1 ≤ αs.length := by omega
  obtain ⟨⟨S_slit, hS_disks, hS_part, hS_disj⟩, hRelabel⟩ :=
    surf2_multi_bdry_euler_disks_and_inj_relabel n_slit αs.length hN1_α F_slit cyc_slit
      hF_ne hF_nodup hF_card3 hF_mult hF_link hCyc_props hCyc_disj hBdry_cov hF_reach hF_euler
  have hCyc_mem_verts : ∀ (r : Fin αs.length) (u : Fin n_slit),
      u ∈ cyc_slit r → u ∈ surf2Verts n_slit (S_slit r) := by
    intro r u hu
    rcases ((hS_disks r).2.2.2.1 u).mp hu with ⟨e, he, hu_e⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨_, f, hf, he_f⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, he_f hu_e⟩
  have hMod_ne : ∀ (N x : ℕ), 2 ≤ N → x < N → (x + N - 1) % N ≠ x := by
    intro N x hN2 hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hMod_pred_eq : ∀ (N a b : ℕ), 2 ≤ N → a < N → b < N →
      (b + N - 1) % N = a → b = (a + 1) % N := by
    intro N a b hN2 ha hb hEq
    by_cases hb0 : b = 0
    · subst hb0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hEq
      have ha_eq : a + 1 = N := by omega
      rw [ha_eq, Nat.mod_self]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
      have ha1 : a + 1 = b := by omega
      rw [ha1, Nat.mod_eq_of_lt hb]
  have hInj_π : ∀ i : Fin αs.length,
      Set.InjOn π (surf2Verts n_slit (S_slit i) : Set (Fin n_slit)) := by
    intro i u₁ hu₁ u₂ hu₂ hEq
    by_contra hNe
    obtain ⟨j, _, hCases⟩ := hDupClones u₁ u₂ hNe hEq
    let j_prev : Fin αs.length :=
      ⟨(j.val + αs.length - 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hj_ne_prev : j_prev ≠ j := by
      intro hEqFin
      exact hMod_ne αs.length j.val hN2_α j.isLt (congrArg Fin.val hEqFin)
    rcases hCases with ⟨hu₁_j, hu₂_prev⟩ | ⟨hu₂_j, hu₁_prev⟩
    · have hij : i = j := by
        by_contra h_ij
        exact Finset.disjoint_left.mp (hS_disj i j h_ij) hu₁ (hCyc_mem_verts j u₁ hu₁_j)
      have hip : i = j_prev := by
        by_contra h_ip
        exact Finset.disjoint_left.mp (hS_disj i j_prev h_ip) hu₂ (hCyc_mem_verts j_prev u₂ hu₂_prev)
      exact hj_ne_prev (hip.symm.trans hij)
    · have hij : i = j := by
        by_contra h_ij
        exact Finset.disjoint_left.mp (hS_disj i j h_ij) hu₂ (hCyc_mem_verts j u₂ hu₂_j)
      have hip : i = j_prev := by
        by_contra h_ip
        exact Finset.disjoint_left.mp (hS_disj i j_prev h_ip) hu₁ (hCyc_mem_verts j_prev u₁ hu₁_prev)
      exact hj_ne_prev (hip.symm.trans hij)
  let toIdx : Fin γs.length → Fin αs.length :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLen_α.symm⟩
  let n_st : Fin γs.length → ℕ := fun _ => n_V
  let tris_st : (i : Fin γs.length) → List (Finset (Fin (n_st i))) :=
    fun i => (S_slit (toIdx i)).map (fun f => f.image π)
  let cyc_st : (i : Fin γs.length) → List (Fin (n_st i)) :=
    fun i => (cyc_slit (toIdx i)).map π
  let pos_st : (i : Fin γs.length) → Fin (n_st i) → R3 := fun _ => pos_V
  have hRel_i : ∀ i : Fin γs.length,
      IsCombDisk2 n_V (tris_st i) ∧
      IsBdryCycleWalk2 n_V (tris_st i) (cyc_st i) ∧
      surf2Verts n_V (tris_st i) = (surf2Verts n_slit (S_slit (toIdx i))).image π ∧
      surf2BdryEdges n_V (tris_st i) =
        (surf2BdryEdges n_slit (S_slit (toIdx i))).image (fun e => e.image π) := by
    intro i
    exact hRelabel n_V π (S_slit (toIdx i)) (cyc_slit (toIdx i))
      (hS_disks (toIdx i)).1 (hS_disks (toIdx i)).2 (hInj_π (toIdx i))
  have hSub_trisK : ∀ i : Fin γs.length, ∀ f ∈ tris_st i, f ∈ tris_K.map combTriFinset := by
    intro i f hf
    rcases List.mem_map.mp hf with ⟨f_sl, hf_sl, rfl⟩
    have hf_F : f_sl ∈ F_slit := (hS_part f_sl).mpr ⟨toIdx i, hf_sl⟩
    rw [← hF_map_eq]
    exact List.mem_map.mpr ⟨f_sl, hf_F, rfl⟩
  have hSimplex_empty : geom '' simplexCarrier n_V ∅ = ∅ := by
    rw [hSimplexHull ∅]
    simp
  have hSimplex_singleton : ∀ z : Fin n_V, geom '' simplexCarrier n_V {z} = {pos_V z} := by
    intro z
    rw [hSimplexHull {z}]
    simp
  have hSimplex_pair : ∀ u v : Fin n_V,
      geom '' simplexCarrier n_V {u, v} = segment ℝ (pos_V u) (pos_V v) := by
    intro u v
    rw [hSimplexHull {u, v}]
    simp [Set.image_insert_eq, convexHull_pair]
  have hSimplex_mono : ∀ {s₁ s₂ : Finset (Fin n_V)},
      s₁ ⊆ s₂ → simplexCarrier n_V s₁ ⊆ simplexCarrier n_V s₂ := by
    intro s₁ s₂ hsub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun x hx => hws x (fun hx1 => hx (hsub hx1))⟩
  have hCycGet_map : ∀ (L : List (Fin n_V)) (M : List R3) (hL : 0 < L.length)
      (hM : 0 < M.length) (_ : L.map pos_V = M) (m : ℤ),
      pos_V (cycGet L hL m) = cycGet M hM m := by
    intro L M hL hM hEq m
    subst hEq
    simp [cycGet]
  have hGet_αs : ∀ (j : ℕ) (hj1 : j < αs.length) (hj2 : j < γs.length),
      (αs[j]'hj1).map pos_V = γs[j]'hj2 := by
    have hAux : ∀ (As : List (List (Fin n_V))) (Gs : List (List R3)),
        As.map (List.map pos_V) = Gs →
        ∀ (j : ℕ) (hj1 : j < As.length) (hj2 : j < Gs.length),
          (As[j]'hj1).map pos_V = Gs[j]'hj2 := by
      intro As Gs hEq j hj1 hj2
      subst hEq
      simp
    exact hAux αs γs hMap_αs
  have hMem_polyChain3D : ∀ (L : List R3), 2 ≤ L.length → ∀ x ∈ L, x ∈ polyChain3D L := by
    intro L hL2 x hx
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    by_cases hk_lt : k < L.length - 1
    · exact ⟨⟨k, hk_lt⟩, left_mem_segment ℝ _ _⟩
    · let idx : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
      have hEqIdx : idx.val + 1 = k := by dsimp [idx]; omega
      have hEqElem : L[idx.val + 1]'(Nat.add_lt_of_lt_sub idx.isLt) = L[k]'hk := by
        congr 1
      refine ⟨idx, ?_⟩
      rw [hEqElem]
      exact right_mem_segment ℝ _ _
  have hArcInc : ∀ (i j : Fin γs.length) (z : Fin n_V),
      z ∈ surf2Verts n_V (tris_st i) →
      z ∈ αs[j.val]'(Nat.lt_of_lt_of_eq j.isLt hLen_α.symm) →
      j = i ∨ j = ⟨(i.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
    intro i j z hz_verts hz_arc
    rw [(hRel_i i).2.2.1] at hz_verts
    rcases Finset.mem_image.mp hz_verts with ⟨w, hw_verts, rfl⟩
    let j_α : Fin αs.length := toIdx j
    rcases hArcClones w j_α hz_arc with hw_j | hw_prev
    · left
      have hij : toIdx i = j_α := by
        by_contra h_ne
        exact Finset.disjoint_left.mp (hS_disj (toIdx i) j_α h_ne)
          hw_verts (hCyc_mem_verts j_α w hw_j)
      have hVal : j_α.val = (toIdx i).val := congrArg Fin.val hij.symm
      exact Fin.ext hVal
    · right
      let j_prev : Fin αs.length :=
        ⟨(j_α.val + αs.length - 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j_α.isLt)⟩
      have hip : toIdx i = j_prev := by
        by_contra h_ne
        exact Finset.disjoint_left.mp (hS_disj (toIdx i) j_prev h_ne)
          hw_verts (hCyc_mem_verts j_prev w hw_prev)
      have hModEq : (j.val + αs.length - 1) % αs.length = i.val :=
        (congrArg Fin.val hip).symm
      have hj_eq : j.val = (i.val + 1) % αs.length :=
        hMod_pred_eq αs.length i.val j.val hN2_α (toIdx i).isLt j_α.isLt hModEq
      rw [hLen_α] at hj_eq
      exact Fin.ext hj_eq
  have hBdryEdgeUniqueTri : ∀ (u v : Fin n_V),
      (u, v) ∈ combBdryEdges tris_K → u ≠ v →
      ∀ g₁ ∈ tris_K.map combTriFinset, {u, v} ⊆ g₁ →
      ∀ g₂ ∈ tris_K.map combTriFinset, {u, v} ⊆ g₂ → g₁ = g₂ := by
    intro u v huv_bdry huv_ne g₁ hg₁ hsub₁ g₂ hg₂ hsub₂
    have hBdryFilt := List.mem_filter.mp huv_bdry
    have hNotRev : (v, u) ∉ combDirEdges tris_K := of_decide_eq_true hBdryFilt.2
    let triEdges : CombTri n_V → List (Fin n_V × Fin n_V) :=
      fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    have hInTriEdges : ∀ τ ∈ tris_K, {u, v} ⊆ combTriFinset τ → (u, v) ∈ triEdges τ := by
      intro τ hτ hsub
      have hu_τ : u ∈ combTriFinset τ := hsub (Finset.mem_insert_self u {v})
      have hv_τ : v ∈ combTriFinset τ :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ hv_τ
      rcases hu_τ with rfl | rfl | rfl <;> rcases hv_τ with rfl | rfl | rfl
      · exact absurd rfl huv_ne
      · simp [triEdges]
      · exfalso
        exact hNotRev (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
      · exfalso
        exact hNotRev (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
      · exact absurd rfl huv_ne
      · simp [triEdges]
      · simp [triEdges]
      · exfalso
        exact hNotRev (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
      · exact absurd rfl huv_ne
    rcases List.mem_map.mp hg₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨τ₂, hτ₂, rfl⟩
    have he₁ : (u, v) ∈ triEdges τ₁ := hInTriEdges τ₁ hτ₁ hsub₁
    have he₂ : (u, v) ∈ triEdges τ₂ := hInTriEdges τ₂ hτ₂ hsub₂
    have hDirNodup : (tris_K.flatMap triEdges).Nodup := hComb.2.2.2.2.2.1
    have hPairDisj := (List.nodup_flatMap.mp hDirNodup).2
    rcases List.mem_iff_getElem.mp hτ₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases List.mem_iff_getElem.mp hτ₂ with ⟨idx₂, hidx₂, rfl⟩
    by_cases hEqIdx : idx₁ = idx₂
    · subst hEqIdx
      rfl
    · exfalso
      rcases Nat.lt_or_gt_of_ne hEqIdx with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPairDisj idx₁ idx₂ hidx₁ hidx₂ hlt) he₁ he₂
      · exact (List.pairwise_iff_getElem.mp hPairDisj idx₂ idx₁ hidx₂ hidx₁ hgt) he₂ he₁
  refine ⟨n_st, tris_st, cyc_st, pos_st, ?_, ?_, ?_⟩
  · intro i
    dsimp only [n_st, pos_st]
    let i_nxt : Fin γs.length :=
      ⟨(i.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    refine ⟨(hRel_i i).1, (hRel_i i).2.1, ?_, ?_, ?_, ?_⟩
    · refine Set.InjOn.mono ?_ hInj_geom
      intro w ⟨f, hf, hw⟩
      exact ⟨f, hSub_trisK i f hf, hw⟩
    · have hMap_cyc : (cyc_st i).map pos_V =
          (msBaseStripCyc c_bot c_top hBot hTop αs m_bot' m_top' (toIdx i)).map pos_V := by
        dsimp only [cyc_st]
        rw [(hBaseCyc (toIdx i)).2.2.1]
      rw [hMap_cyc]
      dsimp only [msBaseStripCyc]
      simp only [List.map_append, List.map_map, List.map_dropLast, List.map_reverse]
      have hLen_bot : c_bot.length = C_bot.length := by
        simpa using congrArg List.length hMap_bot
      have hLen_top : c_top.length = C_top.length := by
        simpa using congrArg List.length hMap_top
      have hMap_top_rev : c_top.reverse.map pos_V = C_top.reverse := by
        rw [List.map_reverse, hMap_top]
      have hNxt_val : ((toIdx i).val + 1) % αs.length = i_nxt.val := by
        dsimp [toIdx, i_nxt]
        rw [hLen_α]
      have hR_eq : (αs[((toIdx i).val + 1) % αs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (toIdx i).isLt))).map pos_V =
          γs[i_nxt.val]'i_nxt.isLt := by
        have h1 := hGet_αs (((toIdx i).val + 1) % αs.length)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (toIdx i).isLt))
          (by rw [hNxt_val]; exact i_nxt.isLt)
        simpa [hNxt_val] using h1
      have hL_eq : (αs[(toIdx i).val]'(toIdx i).isLt).map pos_V = γs[i.val]'i.isLt :=
        hGet_αs i.val (toIdx i).isLt i.isLt
      have hLo_bot : m_bot' (toIdx i) = m_bot i := by
        dsimp [m_bot', toIdx]
      have hHi_bot :
          (if (toIdx i).val + 1 < αs.length then
            m_bot' ⟨((toIdx i).val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt (toIdx i).isLt)⟩
           else m_bot' ⟨0, Nat.zero_lt_of_lt (toIdx i).isLt⟩ + (c_bot.length : ℤ)) =
          (if i.val + 1 < γs.length then m_bot i_nxt
           else m_bot ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (C_bot.length : ℤ)) := by
        dsimp [m_bot', toIdx, i_nxt]
        simp only [hLen_α, hLen_bot]
      have hLo_top : m_top' (toIdx i) = m_top i := by
        dsimp [m_top', toIdx]
      have hHi_top :
          (if (toIdx i).val + 1 < αs.length then
            m_top' ⟨((toIdx i).val + 1) % αs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt (toIdx i).isLt)⟩
           else m_top' ⟨0, Nat.zero_lt_of_lt (toIdx i).isLt⟩ + (c_top.length : ℤ)) =
          (if i.val + 1 < γs.length then m_top i_nxt
           else m_top ⟨0, Nat.zero_lt_of_lt i.isLt⟩ + (C_top.length : ℤ)) := by
        dsimp [m_top', toIdx, i_nxt]
        simp only [hLen_α, hLen_top]
      rw [hR_eq, hL_eq, hLo_bot, hHi_bot, hLo_top, hHi_top]
      congr 1
      · congr 1
        · congr 1
          refine List.map_congr_left ?_
          intro r _
          exact hCycGet_map c_top.reverse C_top.reverse
            (Nat.lt_of_lt_of_eq hTop c_top.length_reverse.symm)
            (Nat.lt_of_lt_of_eq hPos_top C_top.length_reverse.symm)
            hMap_top_rev _
      · refine List.map_congr_left ?_
        intro r _
        exact hCycGet_map c_bot C_bot hBot hPos_bot hMap_bot _
    · rintro y ⟨⟨w_y, ⟨f, hf, hw_f⟩, rfl⟩, hy_bdry⟩
      obtain ⟨e, he_bdry, hy_seg⟩ := hBdry_sub _ hy_bdry
      have he_dir : e ∈ combDirEdges tris_K := (List.mem_filter.mp he_bdry).1
      have hf_K : f ∈ tris_K.map combTriFinset := hSub_trisK i f hf
      have hy_inter : geom w_y ∈ geom '' simplexCarrier n_V (f ∩ {e.1, e.2}) := by
        rw [← hInter_seg f hf_K e he_dir]
        exact ⟨⟨w_y, hw_f, rfl⟩, hy_seg⟩
      let I : Finset (Fin n_V) := f ∩ {e.1, e.2}
      have hI_card_le : I.card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_insert_le e.1 {e.2})
      rcases (by omega : I.card = 0 ∨ I.card = 1 ∨ I.card = 2) with hC0 | hC1 | hC2
      · rw [show f ∩ {e.1, e.2} = ∅ from Finset.card_eq_zero.mp hC0, hSimplex_empty] at hy_inter
        exact False.elim hy_inter
      · rcases Finset.card_eq_one.mp hC1 with ⟨z, hz_eq⟩
        have hz_I : z ∈ I := by
          rw [hz_eq]
          exact Finset.mem_singleton_self z
        have hz_f : z ∈ f := Finset.inter_subset_left hz_I
        have hz_e : z ∈ ({e.1, e.2} : Finset (Fin n_V)) := Finset.inter_subset_right hz_I
        have hy_z : geom w_y = pos_V z := by
          rw [show f ∩ {e.1, e.2} = {z} from hz_eq, hSimplex_singleton z] at hy_inter
          exact Set.mem_singleton_iff.mp hy_inter
        have he_perm : e ∈ cycEdgeList c_bot ++ cycEdgeList c_top :=
          (hComb.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_iff).mp he_bdry
        have hz_bt : z ∈ c_bot ∨ z ∈ c_top := by
          have he_bt : (e.1 ∈ c_bot ∧ e.2 ∈ c_bot) ∨ (e.1 ∈ c_top ∧ e.2 ∈ c_top) := by
            rcases List.mem_append.mp he_perm with h_eb | h_et
            · left
              rcases List.mem_map.mp h_eb with ⟨idx, _, hEqE⟩
              rw [← hEqE]
              exact ⟨List.getElem_mem _, List.getElem_mem _⟩
            · right
              rcases List.mem_map.mp h_et with ⟨idx, _, hEqE⟩
              rw [← hEqE]
              exact ⟨List.getElem_mem _, List.getElem_mem _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_e
          rcases hz_e with rfl | rfl <;> rcases he_bt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr h1
          · exact Or.inl h2
          · exact Or.inr h2
        have hz_verts : z ∈ surf2Verts n_V (tris_st i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hz_f⟩
        rw [(hRel_i i).2.2.1] at hz_verts
        rcases Finset.mem_image.mp hz_verts with ⟨w_sl, hw_sl_verts, hπ_w⟩
        have hw_bt : π w_sl ∈ c_bot ∨ π w_sl ∈ c_top := hπ_w ▸ hz_bt
        obtain ⟨i', hw_cyc_i'⟩ := hBdryClones w_sl hw_bt
        have hi'_eq : toIdx i = i' := by
          by_contra h_ne
          exact Finset.disjoint_left.mp (hS_disj (toIdx i) i' h_ne)
            hw_sl_verts (hCyc_mem_verts i' w_sl hw_cyc_i')
        have hz_cyc : z ∈ cyc_st i := by
          rw [← hπ_w]
          exact List.mem_map.mpr ⟨w_sl, hi'_eq ▸ hw_cyc_i', rfl⟩
        rcases (((hRel_i i).2.1.2.2.1 z).mp hz_cyc) with ⟨e_b, he_b, hz_eb⟩
        have hSub_zb : ({z} : Finset (Fin n_V)) ⊆ e_b := Finset.singleton_subset_iff.mpr hz_eb
        have hy_z_carr : geom w_y ∈ geom '' simplexCarrier n_V {z} := by
          rw [hSimplex_singleton z, hy_z]
          exact Set.mem_singleton _
        rcases hy_z_carr with ⟨w_z, hw_z, hw_z_eq⟩
        exact ⟨w_z, ⟨e_b, he_b, hSimplex_mono hSub_zb hw_z⟩, hw_z_eq⟩
      · have hPairCard_le : ({e.1, e.2} : Finset (Fin n_V)).card ≤ I.card := by
          have h_le2 : ({e.1, e.2} : Finset (Fin n_V)).card ≤ 2 := Finset.card_insert_le e.1 {e.2}
          omega
        have hI_eq_pair : I = {e.1, e.2} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right hPairCard_le
        have hPair_card2 : ({e.1, e.2} : Finset (Fin n_V)).card = 2 := by
          rw [← hI_eq_pair, hC2]
        have he_ne : e.1 ≠ e.2 := by
          intro hEq
          simp [hEq] at hPair_card2
        have hSub_ef : ({e.1, e.2} : Finset (Fin n_V)) ⊆ f := by
          rw [← hI_eq_pair]
          exact Finset.inter_subset_left
        have hEdge_mem : ({e.1, e.2} : Finset (Fin n_V)) ∈ surf2Edges n_V (tris_st i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPair_card2, f, hf, hSub_ef⟩
        let L_inc := (tris_st i).filter (fun g => decide (({e.1, e.2} : Finset (Fin n_V)) ⊆ g))
        have hL_nodup : L_inc.Nodup := (hRel_i i).1.2.1.filter _
        have hL_toFinset : L_inc.toFinset = {f} := by
          ext g
          simp only [L_inc, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hg_mem, hg_sub⟩
            exact hBdryEdgeUniqueTri e.1 e.2 he_bdry he_ne
              g (hSub_trisK i g hg_mem) hg_sub f hf_K hSub_ef
          · rintro rfl
            exact ⟨hf, hSub_ef⟩
        have hL_len1 : L_inc.length = 1 := by
          rw [← List.toFinset_card_of_nodup hL_nodup, hL_toFinset, Finset.card_singleton]
        have he_bdry_st : ({e.1, e.2} : Finset (Fin n_V)) ∈ surf2BdryEdges n_V (tris_st i) :=
          Finset.mem_filter.mpr ⟨hEdge_mem, hL_len1⟩
        rw [show f ∩ {e.1, e.2} = {e.1, e.2} from hI_eq_pair] at hy_inter
        rcases hy_inter with ⟨w_e, hw_e, hw_e_eq⟩
        exact ⟨w_e, ⟨{e.1, e.2}, he_bdry_st, hw_e⟩, hw_e_eq⟩
    · intro j hj_ne_i hj_ne_nxt
      rw [Set.disjoint_left]
      rintro y ⟨w_y, ⟨f, hf, hw_f⟩, rfl⟩ ⟨r, hy_seg⟩
      let j_α : Fin αs.length := toIdx j
      have hMap_j : (αs[j_α.val]'j_α.isLt).map pos_V = γs[j.val]'j.isLt :=
        hGet_αs j.val j_α.isLt j.isLt
      have hLen_j : (αs[j_α.val]'j_α.isLt).length = (γs[j.val]'j.isLt).length := by
        simpa using congrArg List.length hMap_j
      let r_α : Fin ((αs[j_α.val]'j_α.isLt).length - 1) := ⟨r.val, by omega⟩
      let u := (αs[j_α.val]'j_α.isLt)[r_α.val]'(Nat.lt_of_lt_of_le r_α.isLt (Nat.sub_le _ _))
      let v := (αs[j_α.val]'j_α.isLt)[r_α.val + 1]'(Nat.add_lt_of_lt_sub r_α.isLt)
      have hu_eq : pos_V u = (γs[j.val]'j.isLt)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) := by
        have h := congrArg (fun L => L[r.val]?) hMap_j
        simp [Nat.lt_of_lt_of_le r_α.isLt (Nat.sub_le _ _),
          Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _), r_α] at h
        exact h
      have hv_eq : pos_V v = (γs[j.val]'j.isLt)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) := by
        have h := congrArg (fun L => L[r.val + 1]?) hMap_j
        simp [Nat.add_lt_of_lt_sub r_α.isLt, Nat.add_lt_of_lt_sub r.isLt, r_α] at h
        exact h
      rw [← hu_eq, ← hv_eq] at hy_seg
      have huv_dir : (u, v) ∈ combDirEdges tris_K :=
        ((hComb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j_α).2.2.1 r_α).1
      have hy_inter : geom w_y ∈ geom '' simplexCarrier n_V (f ∩ {u, v}) := by
        rw [← hInter_seg f (hSub_trisK i f hf) (u, v) huv_dir]
        exact ⟨⟨w_y, hw_f, rfl⟩, hy_seg⟩
      have hNonempty : (f ∩ {u, v}).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, hSimplex_empty] at hy_inter
        exact hy_inter
      rcases hNonempty with ⟨z, hz_inter⟩
      have hz_f : z ∈ f := (Finset.mem_inter.mp hz_inter).1
      have hz_uv : z ∈ ({u, v} : Finset (Fin n_V)) := (Finset.mem_inter.mp hz_inter).2
      have hz_verts : z ∈ surf2Verts n_V (tris_st i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hz_f⟩
      have hz_arc : z ∈ αs[j_α.val]'j_α.isLt := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_uv
        rcases hz_uv with rfl | rfl <;> exact List.getElem_mem _
      rcases hArcInc i j z hz_verts hz_arc with rfl | h_jnxt
      · exact hj_ne_i rfl
      · exact hj_ne_nxt h_jnxt
  · dsimp only [n_st, pos_st]
    have hUnion_carr : (⋃ i : Fin γs.length, surf2Carrier n_V (tris_st i)) =
        surf2Carrier n_V (tris_K.map combTriFinset) := by
      ext w
      simp only [Set.mem_iUnion, surf2Carrier, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, f, hf, hw⟩
        exact ⟨f, hSub_trisK i f hf, hw⟩
      · rintro ⟨f, hf_K, hw⟩
        rw [← hF_map_eq] at hf_K
        rcases List.mem_map.mp hf_K with ⟨f_sl, hf_F, rfl⟩
        rcases (hS_part f_sl).mp hf_F with ⟨i_α, hf_S⟩
        let i : Fin γs.length := ⟨i_α.val, Nat.lt_of_lt_of_eq i_α.isLt hLen_α⟩
        have hIdx : toIdx i = i_α := Fin.ext rfl
        refine ⟨i, f_sl.image π, ?_, hw⟩
        dsimp only [tris_st]
        rw [hIdx]
        exact List.mem_map.mpr ⟨f_sl, hf_S, rfl⟩
    change (⋃ i : Fin γs.length, geom '' surf2Carrier n_V (tris_st i)) = annSurfCarrier K
    rw [← Set.image_iUnion, hUnion_carr, hCarrier_eq]
  · intro i i' h_ii'
    dsimp only [n_st, pos_st]
    let i_nxt : Fin γs.length :=
      ⟨(i.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let i'_nxt : Fin γs.length :=
      ⟨(i'.val + 1) % γs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
    have hPoly_eq : ∀ (a b : Fin γs.length), a = b →
        polyChain3D (γs[a.val]'a.isLt) = polyChain3D (γs[b.val]'b.isLt) := by
      intro a b hab
      rw [hab]
    rintro y ⟨⟨w₁, ⟨f₁, hf₁, hw₁⟩, rfl⟩, ⟨w₂, ⟨f₂, hf₂, hw₂⟩, hw_eq⟩⟩
    rcases List.mem_map.mp hf₁ with ⟨f_sl₁, hf_sl₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨f_sl₂, hf_sl₂, rfl⟩
    have hf_F₁ : f_sl₁ ∈ F_slit := (hS_part f_sl₁).mpr ⟨toIdx i, hf_sl₁⟩
    have hf_F₂ : f_sl₂ ∈ F_slit := (hS_part f_sl₂).mpr ⟨toIdx i', hf_sl₂⟩
    have hf₁_K : f_sl₁.image π ∈ tris_K.map combTriFinset :=
      hSub_trisK i (f_sl₁.image π) hf₁
    have hf₂_K : f_sl₂.image π ∈ tris_K.map combTriFinset :=
      hSub_trisK i' (f_sl₂.image π) hf₂
    have hIdx_ne : toIdx i ≠ toIdx i' := by
      intro hEq
      have hVal : (toIdx i).val = (toIdx i').val := congrArg Fin.val hEq
      exact h_ii' (Fin.ext hVal)
    have hDisj_verts : Disjoint (surf2Verts n_slit (S_slit (toIdx i)))
        (surf2Verts n_slit (S_slit (toIdx i'))) := hS_disj (toIdx i) (toIdx i') hIdx_ne
    have hDisj_fsl : Disjoint f_sl₁ f_sl₂ := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Finset.disjoint_left.mp hDisj_verts
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_sl₁, hf_sl₁, hu₁⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_sl₂, hf_sl₂, hu₂⟩)
    have hCard_fsl_inter : (f_sl₁ ∩ f_sl₂).card < 2 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hDisj_fsl, Finset.card_empty]
      omega
    let I : Finset (Fin n_V) := f_sl₁.image π ∩ f_sl₂.image π
    have hy_I : geom w₁ ∈ geom '' simplexCarrier n_V I := by
      dsimp only [I]
      rw [← hInter_tri (f_sl₁.image π) hf₁_K (f_sl₂.image π) hf₂_K]
      exact ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw_eq⟩⟩
    have hf₁_card3 : (f_sl₁.image π).card = 3 := by
      rcases List.mem_map.mp hf₁_K with ⟨τ, hτ, hτ_eq⟩
      rw [← hτ_eq]
      exact hComb.2.2.2.2.1 τ hτ
    have hf₂_card3 : (f_sl₂.image π).card = 3 := by
      rcases List.mem_map.mp hf₂_K with ⟨τ, hτ, hτ_eq⟩
      rw [← hτ_eq]
      exact hComb.2.2.2.2.1 τ hτ
    have hI_card_le : I.card ≤ 3 := by
      have h_le : I.card ≤ (f_sl₁.image π).card := Finset.card_le_card Finset.inter_subset_left
      omega
    rcases (by omega : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3) with h0 | h1 | h2 | h3
    · rw [show I = ∅ from Finset.card_eq_zero.mp h0, hSimplex_empty] at hy_I
      exact False.elim hy_I
    · rcases Finset.card_eq_one.mp h1 with ⟨z, hz_eq⟩
      have hy_z : geom w₁ = pos_V z := by
        rw [hz_eq, hSimplex_singleton z] at hy_I
        exact Set.mem_singleton_iff.mp hy_I
      have hz_I : z ∈ I := by
        rw [hz_eq]
        exact Finset.mem_singleton_self z
      have hz_f₁ : z ∈ f_sl₁.image π := Finset.inter_subset_left hz_I
      have hz_f₂ : z ∈ f_sl₂.image π := Finset.inter_subset_right hz_I
      rcases Finset.mem_image.mp hz_f₁ with ⟨u₁, hu₁, hπ₁⟩
      rcases Finset.mem_image.mp hz_f₂ with ⟨u₂, hu₂, hπ₂⟩
      have hu_ne : u₁ ≠ u₂ := by
        intro hEqU
        exact Finset.disjoint_left.mp hDisj_fsl hu₁ (hEqU ▸ hu₂)
      obtain ⟨j_α, hz_arc₀, _⟩ := hDupClones u₁ u₂ hu_ne (hπ₁.trans hπ₂.symm)
      have hz_arc : z ∈ αs[j_α.val]'j_α.isLt := by
        have hπ₁' : msPi αs u₁ = z := hπ₁
        rw [← hπ₁']
        exact hz_arc₀
      let j : Fin γs.length := ⟨j_α.val, Nat.lt_of_lt_of_eq j_α.isLt hLen_α⟩
      have hz_v₁ : z ∈ surf2Verts n_V (tris_st i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f_sl₁.image π, hf₁, hz_f₁⟩
      have hz_v₂ : z ∈ surf2Verts n_V (tris_st i') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f_sl₂.image π, hf₂, hz_f₂⟩
      have hj_i : j = i ∨ j = i_nxt := hArcInc i j z hz_v₁ hz_arc
      have hj_i' : j = i' ∨ j = i'_nxt := hArcInc i' j z hz_v₂ hz_arc
      have hy_mem_γ : geom w₁ ∈ γs[j.val]'j.isLt := by
        rw [hy_z, ← hGet_αs j.val j_α.isLt j.isLt]
        exact List.mem_map.mpr ⟨z, hz_arc, rfl⟩
      have hy_poly : geom w₁ ∈ polyChain3D (γs[j.val]'j.isLt) :=
        hMem_polyChain3D (γs[j.val]'j.isLt) (hArcs3D j).1 (geom w₁) hy_mem_γ
      refine ⟨?_, ?_⟩
      · rcases hj_i with hj_eq | hj_eq
        · left; rw [← hPoly_eq j i hj_eq]; exact hy_poly
        · right; rw [← hPoly_eq j i_nxt hj_eq]; exact hy_poly
      · rcases hj_i' with hj_eq | hj_eq
        · left; rw [← hPoly_eq j i' hj_eq]; exact hy_poly
        · right; rw [← hPoly_eq j i'_nxt hj_eq]; exact hy_poly
    · obtain ⟨j_α, k, hI_pair⟩ := hTwinEdges f_sl₁ hf_F₁ f_sl₂ hf_F₂ h2 hCard_fsl_inter
      let j : Fin γs.length := ⟨j_α.val, Nat.lt_of_lt_of_eq j_α.isLt hLen_α⟩
      let u := (αs[j_α.val]'j_α.isLt)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
      let v := (αs[j_α.val]'j_α.isLt)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
      have hu_I : u ∈ I := by
        dsimp only [I]
        rw [hI_pair]
        exact Finset.mem_insert_self u {v}
      have hu_v₁ : u ∈ surf2Verts n_V (tris_st i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_sl₁.image π, hf₁,
          (Finset.inter_subset_left : I ⊆ f_sl₁.image π) hu_I⟩
      have hu_v₂ : u ∈ surf2Verts n_V (tris_st i') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_sl₂.image π, hf₂,
          (Finset.inter_subset_right : I ⊆ f_sl₂.image π) hu_I⟩
      have hu_arc : u ∈ αs[j_α.val]'j_α.isLt := List.getElem_mem _
      have hj_i : j = i ∨ j = i_nxt := hArcInc i j u hu_v₁ hu_arc
      have hj_i' : j = i' ∨ j = i'_nxt := hArcInc i' j u hu_v₂ hu_arc
      have hMap_j : (αs[j_α.val]'j_α.isLt).map pos_V = γs[j.val]'j.isLt :=
        hGet_αs j.val j_α.isLt j.isLt
      have hLen_j : (αs[j_α.val]'j_α.isLt).length = (γs[j.val]'j.isLt).length := by
        simpa using congrArg List.length hMap_j
      let k_γ : Fin ((γs[j.val]'j.isLt).length - 1) := ⟨k.val, by omega⟩
      have hu_pos : pos_V u = (γs[j.val]'j.isLt)[k_γ.val]'(Nat.lt_of_lt_of_le k_γ.isLt (Nat.sub_le _ _)) := by
        have h := congrArg (fun L => L[k.val]?) hMap_j
        simp [Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _),
          Nat.lt_of_lt_of_le k_γ.isLt (Nat.sub_le _ _), k_γ] at h
        exact h
      have hv_pos : pos_V v = (γs[j.val]'j.isLt)[k_γ.val + 1]'(Nat.add_lt_of_lt_sub k_γ.isLt) := by
        have h := congrArg (fun L => L[k.val + 1]?) hMap_j
        simp [Nat.add_lt_of_lt_sub k.isLt, Nat.add_lt_of_lt_sub k_γ.isLt, k_γ] at h
        exact h
      have hy_seg : geom w₁ ∈ segment ℝ (pos_V u) (pos_V v) := by
        dsimp only [I] at hy_I
        rw [hI_pair, hSimplex_pair u v] at hy_I
        exact hy_I
      have hy_poly : geom w₁ ∈ polyChain3D (γs[j.val]'j.isLt) := by
        refine ⟨k_γ, ?_⟩
        rw [← hu_pos, ← hv_pos]
        exact hy_seg
      refine ⟨?_, ?_⟩
      · rcases hj_i with hj_eq | hj_eq
        · left; rw [← hPoly_eq j i hj_eq]; exact hy_poly
        · right; rw [← hPoly_eq j i_nxt hj_eq]; exact hy_poly
      · rcases hj_i' with hj_eq | hj_eq
        · left; rw [← hPoly_eq j i' hj_eq]; exact hy_poly
        · right; rw [← hPoly_eq j i'_nxt hj_eq]; exact hy_poly
    · exfalso
      have hEq₁ : I = f_sl₁.image π :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hEq₂ : I = f_sl₂.image π :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hImgEq : f_sl₁.image π = f_sl₂.image π := hEq₁.symm.trans hEq₂
      have hMapNodup : (F_slit.map (fun f => f.image π)).Nodup := by
        rw [hF_map_eq]
        exact hComb.2.2.2.1
      have hf_sl_eq : f_sl₁ = f_sl₂ :=
        List.inj_on_of_nodup_map hMapNodup hf_F₁ hf_F₂ hImgEq
      have hf_sl₁_card : f_sl₁.card = 3 := hF_card3 f_sl₁ hf_F₁
      rcases Finset.card_pos.mp (by omega : 0 < f_sl₁.card) with ⟨u, hu⟩
      exact Finset.disjoint_left.mp hDisj_fsl hu (hf_sl_eq ▸ hu)


theorem comb_disk2_aligned_square_param : ∀ (_hDisk : CombDisk2SquareParamProp) (_hCut : CutSurfByPlanesProp)
      (N_v : ℕ) (tris : List (Finset (Fin N_v))) (cyc : List (Fin N_v))
      (pos : Fin N_v → R3) (β_perim : ℝ → R3)
      (u_v : Fin (cyc.length + 1) → ℝ) (u_aff : List ℝ),
      IsCombDisk2 N_v tris →
      IsBdryCycleWalk2 N_v tris cyc →
      Set.InjOn (fun w : Fin N_v → ℝ => ∑ v : Fin N_v, w v • pos v) (surf2Carrier N_v tris) →
      Continuous β_perim →
      (∀ u : ℝ, β_perim (u + 8) = β_perim u) →
      (∀ u₁ u₂ : ℝ, β_perim u₁ = β_perim u₂ ↔ ∃ k : ℤ, u₁ - u₂ = 8 * (k : ℝ)) →
      StrictMono u_v →
      u_v ⟨0, Nat.zero_lt_succ _⟩ = 0 →
      u_v ⟨cyc.length, Nat.lt_succ_self _⟩ = 8 →
      (∀ k : Fin cyc.length,
        let a := pos (cyc[k.val]'k.isLt)
        let b := pos (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        β_perim (u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = a ∧
        β_perim '' Set.Icc (u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          (u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = segment ℝ a b) →
      2 ≤ u_aff.length →
      List.IsChain (· < ·) u_aff →
      (∀ h0 : 0 < u_aff.length, u_aff[0]'h0 = 0) →
      (∀ hL : u_aff.length - 1 < u_aff.length, u_aff[u_aff.length - 1]'hL = 8) →
      (∀ r : Fin (u_aff.length - 1),
        let a := u_aff[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
        let b := u_aff[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          β_perim ((1 - lam) * a + lam * b) = (1 - lam) • β_perim a + lam • β_perim b) →
      ∃ (sqTris_al : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Ψ_al : ℝ × ℝ → R3),
        (∀ T ∈ sqTris_al, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        closedSquare2 1 = {q : ℝ × ℝ | ∃ T ∈ sqTris_al, q ∈ triHull2D T} ∧
        ContinuousOn Ψ_al (closedSquare2 1) ∧
        Set.InjOn Ψ_al (closedSquare2 1) ∧
        Ψ_al '' closedSquare2 1 =
          (fun w : Fin N_v → ℝ => ∑ v : Fin N_v, w v • pos v) '' surf2Carrier N_v tris ∧
        (∀ T ∈ sqTris_al, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ_al A (triHull2D T)) ∧
        (∀ q ∈ closedSquare2 1,
          Ψ_al q ∈ (fun w : Fin N_v → ℝ => ∑ v : Fin N_v, w v • pos v) '' surf2BdryCarrier N_v tris ↔
            max (|q.1|) (|q.2|) = 1) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 8, Ψ_al (sqPerimParam 1 u) = β_perim u) :=
by
  classical
  intro _hDisk _hCut N_v tris cyc pos β_perim u_v u_aff
    hDisk hWalk hInj_geom hCont_β hβ_per hβ_eq_iff hMono_uv hu_v0 hu_vM hEdgeCal
    hu_aff2 hu_aff_chain hu_aff0 hu_affL hu_aff_aff

  
  
  
  let edgeFn : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun a b q => det2D (b - a) (q - a)

  have hBaryMem : ∀ (p₀ p₁ p₂ : ℝ × ℝ) {w₀ w₁ w₂ : ℝ},
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ triHull2D (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have hp₀ : p₀ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hp₁ : p₁ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ))
    rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hzero | hpos
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      simpa [hw₀1, hw₁0, hw₂0] using hp₀
    · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hpos
      have hr : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ triHull2D (p₀, p₁, p₂) :=
        hconv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hpos)) (div_nonneg hw₂ (le_of_lt hpos))
          (by field_simp [hne])
      have hcomb : w₀ • p₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) ∈
          triHull2D (p₀, p₁, p₂) :=
        hconv hp₀ hr hw₀ (le_of_lt hpos) (by linarith)
      convert hcomb using 1
      ext <;> simp <;> field_simp [hne] <;> ring

  have hTriHull_iff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ q : ℝ × ℝ, q ∈ triHull2D T ↔
        0 ≤ edgeFn T.2.1 T.2.2 q ∧ 0 ≤ edgeFn T.2.2 T.1 q ∧ 0 ≤ edgeFn T.1 T.2.1 q := by
    rintro ⟨p₀, p₁, p₂⟩ hD q
    let S : Set (ℝ × ℝ) := {x | 0 ≤ edgeFn p₁ p₂ x ∧ 0 ≤ edgeFn p₂ p₀ x ∧ 0 ≤ edgeFn p₀ p₁ x}
    have hSub : triHull2D (p₀, p₁, p₂) ⊆ S := by
      refine convexHull_min ?_ ?_
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · refine ⟨?_, ?_, ?_⟩ <;> dsimp [edgeFn, det2D] at hD ⊢ <;> linarith
        · rcases Set.mem_insert_iff.mp hx with rfl | hx
          · refine ⟨?_, ?_, ?_⟩ <;> dsimp [edgeFn, det2D] at hD ⊢ <;> linarith
          · rw [Set.mem_singleton_iff.mp hx]
            refine ⟨?_, ?_, ?_⟩ <;> dsimp [edgeFn, det2D] at hD ⊢ <;> linarith
      · intro x hx y hy a b ha hb hab
        have hAff : ∀ u v : ℝ × ℝ,
            edgeFn u v (a • x + b • y) = a * edgeFn u v x + b * edgeFn u v y := by
          intro u v
          have hb' : b = 1 - a := by linarith
          subst hb'
          dsimp [edgeFn, det2D]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hAff]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
        · rw [hAff]; exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
        · rw [hAff]; exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)
    constructor
    · exact fun hq => hSub hq
    · rintro ⟨h0, h1, h2⟩
      let D := det2D (p₁ - p₀) (p₂ - p₀)
      have hD_pos : 0 < D := hD
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let w₀ := edgeFn p₁ p₂ q / D
      let w₁ := edgeFn p₂ p₀ q / D
      let w₂ := edgeFn p₀ p₁ q / D
      have hwsum : w₀ + w₁ + w₂ = 1 := by
        dsimp only [w₀, w₁, w₂]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hD_ne]
        dsimp [edgeFn, D, det2D]; ring
      have hq_eq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = q := by
        ext
        · simp only [w₀, w₁, w₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            ← mul_div_right_comm, ← add_div]
          rw [div_eq_iff hD_ne]; dsimp [edgeFn, D, det2D]; ring
        · simp only [w₀, w₁, w₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
            ← mul_div_right_comm, ← add_div]
          rw [div_eq_iff hD_ne]; dsimp [edgeFn, D, det2D]; ring
      rw [← hq_eq]
      exact hBaryMem p₀ p₁ p₂ (div_nonneg h0 (le_of_lt hD_pos))
        (div_nonneg h1 (le_of_lt hD_pos)) (div_nonneg h2 (le_of_lt hD_pos)) hwsum

  have hTriHull_closed : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) → IsClosed (triHull2D T) := by
    intro T hD
    have hEq : triHull2D T = {q | 0 ≤ edgeFn T.2.1 T.2.2 q} ∩
        ({q | 0 ≤ edgeFn T.2.2 T.1 q} ∩ {q | 0 ≤ edgeFn T.1 T.2.1 q}) := by
      ext q; exact hTriHull_iff T hD q
    rw [hEq]
    have hContEdge : ∀ a b : ℝ × ℝ, Continuous (edgeFn a b) := by
      intro a b; dsimp [edgeFn, det2D]; fun_prop
    exact (isClosed_le continuous_const (hContEdge _ _)).inter
      ((isClosed_le continuous_const (hContEdge _ _)).inter
        (isClosed_le continuous_const (hContEdge _ _)))

  have hTriHull_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ q ∈ triHull2D T, ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2 := by
    rintro ⟨p₀, p₁, p₂⟩ hD q hq
    obtain ⟨h0, h1, h2⟩ := (hTriHull_iff (p₀, p₁, p₂) hD q).mp hq
    let D := det2D (p₁ - p₀) (p₂ - p₀)
    have hD_pos : 0 < D := hD
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    refine ⟨edgeFn p₁ p₂ q / D, edgeFn p₂ p₀ q / D, edgeFn p₀ p₁ q / D,
      div_nonneg h0 (le_of_lt hD_pos), div_nonneg h1 (le_of_lt hD_pos),
      div_nonneg h2 (le_of_lt hD_pos), ?_, ?_⟩
    · rw [← add_div, ← add_div, div_eq_one_iff_eq hD_ne]
      dsimp [edgeFn, D, det2D]; ring
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← mul_div_right_comm, ← add_div]
        rw [eq_div_iff hD_ne]; dsimp [edgeFn, D, det2D]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← mul_div_right_comm, ← add_div]
        rw [eq_div_iff hD_ne]; dsimp [edgeFn, D, det2D]; ring

  have hSqPerim_period : ∀ u : ℝ, sqPerimParam 1 (u + 8) = sqPerimParam 1 u := by
    intro u
    unfold sqPerimParam
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one]
    have hdiv : (u + 8) / 8 = u / 8 + (1 : ℤ) := by push_cast; ring
    have hfl : Int.floor ((u + 8) / 8) = Int.floor (u / 8) + 1 := by
      rw [hdiv, Int.floor_add_intCast]
    have hu_eq : (u + 8) - 8 * (Int.floor ((u + 8) / 8) : ℝ) =
        u - 8 * (Int.floor (u / 8) : ℝ) := by
      rw [hfl]; push_cast; ring
    simp only [hu_eq]

  have hSqPerim_eval : ∀ {u : ℝ}, 0 ≤ u → u < 8 →
      sqPerimParam 1 u =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro u hu0 hu8
    unfold sqPerimParam
    have hfl : Int.floor (u / 8) = 0 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith, by linarith⟩
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one, hfl,
      Int.cast_zero, mul_zero, sub_zero]

  let sidePt : Fin 4 → ℝ × ℝ := ![((1 : ℝ), -1), (3, 1), (-1, 5), (-7, -1)]
  let sideDir : Fin 4 → ℝ × ℝ := ![((0 : ℝ), 1), (-1, 0), (0, -1), (1, 0)]

  have hSqPerim_side : ∀ (s : Fin 4) {v : ℝ},
      2 * (s.val : ℝ) ≤ v → v ≤ 2 * (s.val : ℝ) + 2 →
      sqPerimParam 1 v = sidePt s + v • sideDir s := by
    rintro ⟨s_val, hs_lt⟩ v hlo hhi
    interval_cases s_val
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · rw [hSqPerim_eval hlo (by linarith), if_pos hlt]
        ext <;> simp [sidePt, sideDir]
      · rw [hSqPerim_eval (by norm_num) (by norm_num)]
        norm_num [sidePt, sideDir]
    · norm_num at hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith), if_pos (by linarith)]
        ext <;> simp [sidePt, sideDir] <;> ring
      · rw [hSqPerim_eval (by norm_num) (by norm_num)]
        norm_num [sidePt, sideDir]
    · norm_num at hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_pos (by linarith)]
        ext <;> simp [sidePt, sideDir] <;> ring
      · rw [hSqPerim_eval (by norm_num) (by norm_num)]
        norm_num [sidePt, sideDir]
    · norm_num at hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_neg (by linarith)]
        ext <;> simp [sidePt, sideDir] <;> ring
      · have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
        rw [h80, hSqPerim_eval le_rfl (by norm_num)]
        norm_num [sidePt, sideDir]

  have hSqPerim_max : ∀ u ∈ Set.Icc (0 : ℝ) 8,
      max (|(sqPerimParam 1 u).1|) (|(sqPerimParam 1 u).2|) = 1 ∧
      sqPerimParam 1 u ∈ closedSquare2 1 := by
    rintro u ⟨hu0, hu8⟩
    have hm : max (|(sqPerimParam 1 u).1|) (|(sqPerimParam 1 u).2|) = 1 := by
      rcases lt_or_eq_of_le hu8 with hlt8 | rfl
      · rw [hSqPerim_eval hu0 hlt8]
        split_ifs with h2 h4 h6
        · dsimp; rw [abs_one, max_eq_left]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp; rw [abs_one, max_eq_right]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp; rw [abs_neg, abs_one, max_eq_left]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp; rw [abs_neg, abs_one, max_eq_right]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
        rw [h80, hSqPerim_eval le_rfl (by norm_num)]; norm_num
    exact ⟨hm, le_trans (le_max_left _ _) (le_of_eq hm), le_trans (le_max_right _ _) (le_of_eq hm)⟩

  have hSqPerim_leftInv : ∀ {u : ℝ}, 0 ≤ u → u < 8 →
      (sqPerimCoord (sqPerimParam 1 u).1 (sqPerimParam 1 u).2).2 = u := by
    intro u hu0 hu8
    have hm := (hSqPerim_max u ⟨hu0, le_of_lt hu8⟩).1
    unfold sqPerimCoord
    simp only [hm, one_ne_zero, ↓reduceIte, mul_one]
    rw [hSqPerim_eval hu0 hu8]
    rcases lt_or_ge u 2 with hu2 | hu2
    · rw [if_pos hu2]; dsimp
      rw [if_pos ⟨rfl, by linarith⟩]; dsimp; ring
    · rw [if_neg (not_lt.mpr hu2)]
      rcases lt_or_ge u 4 with hu4 | hu4
      · rw [if_pos hu4]; dsimp
        rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨rfl, by linarith⟩]; dsimp; ring
      · rw [if_neg (not_lt.mpr hu4)]
        rcases lt_or_ge u 6 with hu6 | hu6
        · rw [if_pos hu6]; dsimp
          rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.2]),
              if_pos ⟨rfl, by linarith⟩]; dsimp; ring
        · rw [if_neg (not_lt.mpr hu6)]; dsimp
          rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
              if_neg (fun h => by linarith [h.2])]; dsimp; ring

  have hSqPerim_rightInv : ∀ {w : ℝ × ℝ}, max (|w.1|) (|w.2|) = 1 →
      0 ≤ (sqPerimCoord w.1 w.2).2 ∧ (sqPerimCoord w.1 w.2).2 < 8 ∧
      sqPerimParam 1 (sqPerimCoord w.1 w.2).2 = w := by
    intro w hm
    have hw1 : |w.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hm)
    have hw2 : |w.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hm)
    rcases abs_le.mp hw1 with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hw2 with ⟨hw2_lo, hw2_hi⟩
    have hor : |w.1| = 1 ∨ |w.2| = 1 := by
      rcases max_choice (|w.1|) (|w.2|) with h | h <;> rw [h] at hm
      · exact Or.inl hm
      · exact Or.inr hm
    unfold sqPerimCoord
    simp only [hm, one_ne_zero, ↓reduceIte, mul_one]
    split_ifs with hB1 hB2 hB3
    · dsimp
      have hu0 : 0 ≤ 1 + w.2 := by linarith
      have hu2 : 1 + w.2 < 2 := by linarith [hB1.2]
      refine ⟨hu0, by linarith, ?_⟩
      rw [hSqPerim_eval hu0 (by linarith), if_pos hu2]
      exact Prod.ext hB1.1.symm (by ring)
    · dsimp
      have hu2 : 2 ≤ 3 - w.1 := by linarith
      have hu4 : 3 - w.1 < 4 := by linarith [hB2.2]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith), if_pos hu4]
      exact Prod.ext (by ring) hB2.1.symm
    · dsimp
      have hu4 : 4 ≤ 5 - w.2 := by linarith
      have hu6 : 5 - w.2 < 6 := by linarith [hB3.2]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_pos hu6]
      exact Prod.ext hB3.1.symm (by ring)
    · dsimp
      have hw2_eq : w.2 = -1 ∧ w.1 < 1 := by
        rcases hor with habs1 | habs2
        · rcases (abs_eq zero_le_one).mp habs1 with h1 | hm1
          · have hw2_1 : w.2 = 1 := by by_contra hne; exact hB1 ⟨h1, lt_of_le_of_ne hw2_hi hne⟩
            exfalso; exact hB2 ⟨hw2_1, by linarith⟩
          · have hw2_m1 : w.2 = -1 := by
              by_contra hne; exact hB3 ⟨hm1, lt_of_le_of_ne hw2_lo (Ne.symm hne)⟩
            exact ⟨hw2_m1, by linarith⟩
        · rcases (abs_eq zero_le_one).mp habs2 with h2 | hm2
          · have hw1_m1 : w.1 = -1 := by
              by_contra hne; exact hB2 ⟨h2, lt_of_le_of_ne hw1_lo (Ne.symm hne)⟩
            exfalso; exact hB3 ⟨hw1_m1, by linarith⟩
          · refine ⟨hm2, ?_⟩
            by_contra hge
            have hw1_1 : w.1 = 1 := by linarith
            exact hB1 ⟨hw1_1, by linarith⟩
      have hu6 : 6 ≤ 7 + w.1 := by linarith
      have hu8 : 7 + w.1 < 8 := by linarith [hw2_eq.2]
      refine ⟨by linarith, hu8, ?_⟩
      rw [hSqPerim_eval (by linarith) hu8, if_neg (by linarith),
          if_neg (by linarith), if_neg (by linarith)]
      exact Prod.ext (by ring) hw2_eq.1.symm

  
  
  
  have hMonoIVT : ∀ {a b : ℝ} {f : ℝ → ℝ},
      a < b → ContinuousOn f (Set.Icc a b) → Set.InjOn f (Set.Icc a b) → f a < f b →
      StrictMonoOn f (Set.Icc a b) ∧ f '' Set.Icc a b = Set.Icc (f a) (f b) := by
    intro a b f hab hCont hInj hfab
    have hgt_a : ∀ x ∈ Set.Ioo a b, f a < f x := by
      intro x ⟨hax, hxb⟩
      by_contra hle
      have hle' : f x ≤ f a := le_of_not_gt hle
      have hlt : f x < f a := lt_of_le_of_ne hle' (fun hEq =>
        ne_of_gt hax (hInj ⟨le_of_lt hax, le_of_lt hxb⟩ ⟨le_rfl, le_of_lt hab⟩ hEq))
      have hmem : f a ∈ f '' Set.Icc x b :=
        intermediate_value_Icc (le_of_lt hxb)
          (hCont.mono (Set.Icc_subset_Icc_left (le_of_lt hax))) ⟨le_of_lt hlt, le_of_lt hfab⟩
      rcases hmem with ⟨z, ⟨hxz, hzb⟩, hfz⟩
      have hza : z = a := hInj ⟨le_trans (le_of_lt hax) hxz, hzb⟩ ⟨le_rfl, le_of_lt hab⟩ hfz
      linarith
    have hStrict : StrictMonoOn f (Set.Icc a b) := by
      intro x ⟨hax, hxb⟩ y ⟨hay, hyb⟩ hxy
      rcases eq_or_lt_of_le hax with rfl | hax_lt
      · rcases eq_or_lt_of_le hyb with rfl | hyb_lt
        · exact hfab
        · exact hgt_a y ⟨hxy, hyb_lt⟩
      · by_contra hle
        have hle' : f y ≤ f x := le_of_not_gt hle
        have hlt : f y < f x := lt_of_le_of_ne hle' (fun hEq =>
          ne_of_lt hxy (hInj ⟨hay, hyb⟩ ⟨hax, hxb⟩ hEq).symm)
        have hfa_fy : f a ≤ f y := by
          rcases eq_or_lt_of_le hyb with rfl | hyb_lt
          · exact le_of_lt hfab
          · exact le_of_lt (hgt_a y ⟨lt_trans hax_lt hxy, hyb_lt⟩)
        have hmem : f y ∈ f '' Set.Icc a x :=
          intermediate_value_Icc (le_of_lt hax_lt)
            (hCont.mono (Set.Icc_subset_Icc_right hxb)) ⟨hfa_fy, le_of_lt hlt⟩
        rcases hmem with ⟨z, ⟨haz, hzx⟩, hfz⟩
        have hzy : z = y := hInj ⟨haz, le_trans hzx hxb⟩ ⟨hay, hyb⟩ hfz
        linarith
    refine ⟨hStrict, Set.Subset.antisymm ?_ (intermediate_value_Icc (le_of_lt hab) hCont)⟩
    rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨hStrict.monotoneOn ⟨le_rfl, le_of_lt hab⟩ ⟨hax, hxb⟩ hax,
      hStrict.monotoneOn ⟨hax, hxb⟩ ⟨le_of_lt hab, le_rfl⟩ hxb⟩

  obtain ⟨sqTris, Φ, θ, hSqTri, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hBdry_Φ,
      hCont_θ, hθ0, hθ1, hθ_Icc, hθ_sync⟩ :=
    _hDisk N_v tris cyc hDisk hWalk
  have hDet_sq : ∀ T ∈ sqTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSqTri.1
  have hCov_sq : closedSquare2 1 = {q : ℝ × ℝ | ∃ T ∈ sqTris, q ∈ triHull2D T} := hSqTri.2.2

  let L_geom : (Fin N_v → ℝ) →ₗ[ℝ] R3 := {
    toFun := fun w => ∑ v : Fin N_v, w v • pos v
    map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_Lgeom : Continuous L_geom := LinearMap.continuous_of_finiteDimensional L_geom
  let Ψ : ℝ × ℝ → R3 := fun q => L_geom (Φ q)

  have hBdry_sub_Car : surf2BdryCarrier N_v tris ⊆ surf2Carrier N_v tris := by
    rintro w ⟨e, he_bdry, hw_e⟩
    have he_edges : e ∈ surf2Edges N_v tris := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, _, f, hf_tris, hef⟩ := Finset.mem_filter.mp he_edges
    refine ⟨f, hf_tris, hw_e.1, hw_e.2.1, ?_⟩
    intro i hi_nf
    exact hw_e.2.2 i (fun hi_e => hi_nf (hef hi_e))

  have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (surf2Carrier N_v tris) := by
    intro q hq; rw [← hImg_Φ]; exact Set.mem_image_of_mem Φ hq
  have hCont_Ψ : ContinuousOn Ψ (closedSquare2 1) := hCont_Lgeom.comp_continuousOn hCont_Φ
  have hInj_Ψ : Set.InjOn Ψ (closedSquare2 1) :=
    fun _ hq₁ _ hq₂ hEq => hInj_Φ hq₁ hq₂ (hInj_geom (hMaps_Φ hq₁) (hMaps_Φ hq₂) hEq)
  have hImg_Ψ : Ψ '' closedSquare2 1 =
      (fun w : Fin N_v → ℝ => ∑ v : Fin N_v, w v • pos v) '' surf2Carrier N_v tris := by
    change (L_geom ∘ Φ) '' closedSquare2 1 = ⇑L_geom '' surf2Carrier N_v tris
    rw [Set.image_comp, hImg_Φ]
  have hAff_Ψ : ∀ T ∈ sqTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ A (triHull2D T) := by
    intro T hT
    obtain ⟨A_Φ, hEq⟩ := (hAff_Φ T hT).1
    exact ⟨L_geom.toAffineMap.comp A_Φ, fun q hq => congrArg L_geom (hEq hq)⟩
  have hBdry_Ψ : ∀ q ∈ closedSquare2 1,
      Ψ q ∈ (fun w : Fin N_v → ℝ => ∑ v : Fin N_v, w v • pos v) '' surf2BdryCarrier N_v tris ↔
        max (|q.1|) (|q.2|) = 1 := by
    intro q hq
    rw [← hBdry_Φ q hq]
    constructor
    · rintro ⟨w', hw'_bdry, hEq⟩
      have hw'_eq : w' = Φ q := hInj_geom (hBdry_sub_Car hw'_bdry) (hMaps_Φ hq) hEq
      rwa [← hw'_eq]
    · intro hΦq; exact ⟨Φ q, hΦq, rfl⟩

  have hCalib : ∃ τ τ_inv : ℝ → ℝ,
      StrictMonoOn τ (Set.Icc (0 : ℝ) 8) ∧
      τ 0 = 0 ∧ τ 8 = 8 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 8, τ u ∈ Set.Icc (0 : ℝ) 8 ∧ τ_inv (τ u) = u) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) 8, τ_inv v ∈ Set.Icc (0 : ℝ) 8 ∧ τ (τ_inv v) = v) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 8, Ψ (sqPerimParam 1 (τ u)) = β_perim u) := by
    let M : ℕ := cyc.length
    have hM3 : 3 ≤ M := hWalk.1
    have hM_pos : 0 < M := by omega
    have hM_ne : M ≠ 0 := by omega
    have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hMr_ne : (M : ℝ) ≠ 0 := ne_of_gt hMr_pos

    have hLoop10 : polyCycleLoop cyc 1 = polyCycleLoop cyc 0 := by
      unfold polyCycleLoop; simp

    have hLoopEval : ∀ (k : Fin M) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
        L_geom (polyCycleLoop cyc (((k.val : ℝ) + α) / (M : ℝ))) =
          (1 - α) • pos (cyc[k.val]'k.isLt) +
          α • pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      intro k α ⟨hα0, hα1⟩
      have hk_lt_r : (k.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr k.isLt
      have hk1_le_r : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.isLt
      rcases lt_or_eq_of_le hα1 with hα_lt1 | rfl
      · have hy0 : 0 ≤ ((k.val : ℝ) + α) / (M : ℝ) :=
          div_nonneg (by positivity) (le_of_lt hMr_pos)
        have hy1 : ((k.val : ℝ) + α) / (M : ℝ) < 1 :=
          (div_lt_one hMr_pos).mpr (by linarith)
        have hfl_y : Int.floor (((k.val : ℝ) + α) / (M : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]; norm_num; exact ⟨hy0, hy1⟩
        have hs_eq : (M : ℝ) * ((((k.val : ℝ) + α) / (M : ℝ)) -
            (Int.floor (((k.val : ℝ) + α) / (M : ℝ)) : ℝ)) = (k.val : ℝ) + α := by
          rw [hfl_y, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hMr_ne]
        have hfl_s : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        have hk_min : min (M - 1) (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
          rw [hfl_s, Int.toNat_natCast]; exact min_eq_right (Nat.le_sub_one_of_lt k.isLt)
        unfold polyCycleLoop
        simp only [show cyc.length = M from rfl, hM_ne, ↓reduceDIte, hs_eq, hk_min]
        have hsub : (k.val : ℝ) + α - (k.val : ℝ) = α := by ring
        simp only [hsub]
        change ∑ v : Fin N_v, ((if v = cyc[k.val]'k.isLt then 1 - α else 0) +
            (if v = cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) then α else 0)) • pos v = _
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · by_cases hk1 : k.val + 1 < M
        · have hy_eq : ((k.val : ℝ) + 1) / (M : ℝ) = ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
            push_cast; rfl
          have hy0 : 0 ≤ ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
          have hy1 : ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) < 1 :=
            (div_lt_one hMr_pos).mpr (Nat.cast_lt.mpr hk1)
          have hfl_y : Int.floor (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) = 0 := by
            rw [Int.floor_eq_iff]; exact ⟨by simpa using hy0, by simpa using hy1⟩
          rw [hy_eq]
          unfold polyCycleLoop
          have hs_eq : (M : ℝ) * ((((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) -
              (Int.floor (((k.val + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)) = ((k.val + 1 : ℕ) : ℝ) := by
            rw [hfl_y, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hMr_ne]
          have hfl_s : (Int.floor ((k.val + 1 : ℕ) : ℝ)).toNat = k.val + 1 := by
            rw [Int.floor_natCast, Int.toNat_natCast]
          have hk_min : min (M - 1) (k.val + 1) = k.val + 1 :=
            min_eq_right (Nat.le_sub_one_of_lt hk1)
          simp only [show cyc.length = M from rfl, hM_ne, ↓reduceDIte, hs_eq, hfl_s, hk_min, sub_self]
          change ∑ v : Fin N_v, ((if v = cyc[k.val + 1]'hk1 then (1 : ℝ) - 0 else 0) +
              (if v = cyc[(k.val + 2) % M]'(Nat.mod_lt _ hM_pos) then (0 : ℝ) else 0)) • pos v = _
          simp only [sub_zero, ite_self, add_zero, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
          congr 2; exact (Nat.mod_eq_of_lt hk1).symm
        · have hk_eq : k.val + 1 = M := by omega
          have hy_eq : ((k.val : ℝ) + 1) / (M : ℝ) = 1 := by
            have : (k.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk_eq
            rw [this, div_self hMr_ne]
          rw [hy_eq, hLoop10]
          unfold polyCycleLoop
          simp only [show cyc.length = M from rfl, hM_ne, ↓reduceDIte, Int.floor_zero,
            Int.cast_zero, sub_zero, mul_zero, Int.toNat_zero, Nat.min_zero, Nat.cast_zero]
          change ∑ v : Fin N_v, ((if v = cyc[0]'hM_pos then (1 : ℝ) else 0) +
              (if v = cyc[1 % M]'(Nat.mod_lt _ hM_pos) then (0 : ℝ) else 0)) • pos v = _
          simp only [ite_self, add_zero, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, zero_add]
          congr 2; simp [hk_eq]

    have hInj_θ_Ico : Set.InjOn (fun t : ℝ => polyCycleLoop cyc (θ t)) (Set.Ico (0 : ℝ) 1) := by
      intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hEq
      dsimp only at hEq
      rw [← hθ_sync t₁ ⟨ht₁0, le_of_lt ht₁1⟩, ← hθ_sync t₂ ⟨ht₂0, le_of_lt ht₂1⟩] at hEq
      have hsq_eq : sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * t₂) :=
        hInj_Φ (hSqPerim_max _ ⟨by linarith, by linarith⟩).2
               (hSqPerim_max _ ⟨by linarith, by linarith⟩).2 hEq
      have hcoord := congrArg (fun p => (sqPerimCoord p.1 p.2).2) hsq_eq
      rw [hSqPerim_leftInv (by linarith) (by linarith),
          hSqPerim_leftInv (by linarith) (by linarith)] at hcoord
      linarith

    have hInj_θ : Set.InjOn θ (Set.Icc (0 : ℝ) 1) := by
      have hne1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, θ t ≠ 1 := by
        intro t ht h1
        have hEq : polyCycleLoop cyc (θ t) = polyCycleLoop cyc (θ 0) := by
          rw [h1, hθ0, hLoop10]
        have ht0 : t = 0 := hInj_θ_Ico ht ⟨le_rfl, zero_lt_one⟩ hEq
        rw [ht0, hθ0] at h1; norm_num at h1
      intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hEq
      rcases lt_or_eq_of_le ht₁1 with hlt₁ | rfl
      · rcases lt_or_eq_of_le ht₂1 with hlt₂ | rfl
        · exact hInj_θ_Ico ⟨ht₁0, hlt₁⟩ ⟨ht₂0, hlt₂⟩ (congrArg (polyCycleLoop cyc) hEq)
        · exfalso; rw [hθ1] at hEq; exact hne1 t₁ ⟨ht₁0, hlt₁⟩ hEq
      · rcases lt_or_eq_of_le ht₂1 with hlt₂ | rfl
        · exfalso; rw [hθ1] at hEq; exact hne1 t₂ ⟨ht₂0, hlt₂⟩ hEq.symm
        · rfl

    obtain ⟨hMono_θ, hImg_θ⟩ := hMonoIVT zero_lt_one hCont_θ hInj_θ (by rw [hθ0, hθ1]; exact zero_lt_one)
    rw [hθ0, hθ1] at hImg_θ

    let ψ_perim : ℝ → R3 := fun v => Ψ (sqPerimParam 1 v)
    have hψ_per : ∀ v : ℝ, ψ_perim (v + 8) = ψ_perim v :=
      fun v => congrArg Ψ (hSqPerim_period v)
    have hInj_ψ_Ico : Set.InjOn ψ_perim (Set.Ico (0 : ℝ) 8) := by
      intro v₁ ⟨hv₁0, hv₁8⟩ v₂ ⟨hv₂0, hv₂8⟩ hEq
      have hsq : sqPerimParam 1 v₁ = sqPerimParam 1 v₂ :=
        hInj_Ψ (hSqPerim_max _ ⟨hv₁0, le_of_lt hv₁8⟩).2
               (hSqPerim_max _ ⟨hv₂0, le_of_lt hv₂8⟩).2 hEq
      have hc := congrArg (fun p => (sqPerimCoord p.1 p.2).2) hsq
      rwa [hSqPerim_leftInv hv₁0 hv₁8, hSqPerim_leftInv hv₂0 hv₂8] at hc

    have hInj_β_lt8 : ∀ {u₁ u₂ : ℝ}, |u₁ - u₂| < 8 → β_perim u₁ = β_perim u₂ → u₁ = u₂ := by
      intro u₁ u₂ hlt hEq
      obtain ⟨m, hm⟩ := (hβ_eq_iff u₁ u₂).mp hEq
      have habs : |(8 : ℝ) * (m : ℝ)| < 8 := by rwa [← hm]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at habs
      have h1 : |(m : ℝ)| < 1 := by linarith
      rcases abs_lt.mp h1 with ⟨hlo, hhi⟩
      have hm_gt : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hm_lt : m < (1 : ℤ) := by exact_mod_cast hhi
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero, mul_zero] at hm; linarith

    have hEx_tk : ∀ k : Fin (M + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, θ t = (k.val : ℝ) / (M : ℝ) := by
      intro k
      have hk_mem : (k.val : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hMr_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
      rw [← hImg_θ] at hk_mem
      rcases hk_mem with ⟨t, ht, hθt⟩
      exact ⟨t, ht, hθt⟩

    let t_v : Fin (M + 1) → ℝ := fun k => Classical.choose (hEx_tk k)
    have ht_spec : ∀ k : Fin (M + 1), t_v k ∈ Set.Icc (0 : ℝ) 1 ∧ θ (t_v k) = (k.val : ℝ) / (M : ℝ) :=
      fun k => Classical.choose_spec (hEx_tk k)
    let v_p : Fin (M + 1) → ℝ := fun k => 8 * t_v k
    have hv_p0 : v_p ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
      have h0 := (ht_spec ⟨0, Nat.zero_lt_succ _⟩).2
      rw [Nat.cast_zero, zero_div, ← hθ0] at h0
      have ht0 : t_v ⟨0, Nat.zero_lt_succ _⟩ = 0 :=
        hInj_θ (ht_spec _).1 ⟨le_rfl, zero_le_one⟩ h0
      dsimp only [v_p]; rw [ht0]; ring
    have hv_pM : v_p ⟨M, Nat.lt_succ_self _⟩ = 8 := by
      have hM := (ht_spec ⟨M, Nat.lt_succ_self _⟩).2
      dsimp only at hM
      rw [div_self hMr_ne, ← hθ1] at hM
      have htM : t_v ⟨M, Nat.lt_succ_self _⟩ = 1 :=
        hInj_θ (ht_spec _).1 ⟨zero_le_one, le_rfl⟩ hM
      dsimp only [v_p]; rw [htM]; ring
    have hMono_vp : StrictMono v_p := by
      intro i j hij
      have hθ_lt : θ (t_v i) < θ (t_v j) := by
        rw [(ht_spec i).2, (ht_spec j).2]
        exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hMr_pos
      have ht_lt : t_v i < t_v j := by
        by_contra hle
        exact not_le_of_gt hθ_lt (hMono_θ.monotoneOn (ht_spec j).1 (ht_spec i).1 (le_of_not_gt hle))
      dsimp [v_p]; linarith

    have hEdgeProps : ∀ k : Fin M,
        let k0 : Fin (M + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        let k1 : Fin (M + 1) := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        let a := pos (cyc[k.val]'k.isLt)
        let b := pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
        let d := b - a
        0 < inner ℝ d d ∧
        β_perim (u_v k0) = a ∧ β_perim (u_v k1) = b ∧
        ψ_perim (v_p k0) = a ∧ ψ_perim (v_p k1) = b ∧
        (let f_k : ℝ → ℝ := fun u => inner ℝ (β_perim u - a) d / inner ℝ d d
         let g_k : ℝ → ℝ := fun v => (M : ℝ) * θ (v / 8) - (k.val : ℝ)
         StrictMonoOn f_k (Set.Icc (u_v k0) (u_v k1)) ∧
         f_k '' Set.Icc (u_v k0) (u_v k1) = Set.Icc (0 : ℝ) 1 ∧
         (∀ u ∈ Set.Icc (u_v k0) (u_v k1), β_perim u = a + f_k u • d) ∧
         StrictMonoOn g_k (Set.Icc (v_p k0) (v_p k1)) ∧
         g_k '' Set.Icc (v_p k0) (v_p k1) = Set.Icc (0 : ℝ) 1 ∧
         (∀ v ∈ Set.Icc (v_p k0) (v_p k1), ψ_perim v = a + g_k v • d)) := by
      intro k k0 k1 a b d
      have hu_lt : u_v k0 < u_v k1 := hMono_uv (Nat.lt_succ_self k.val)
      have hu_diff_lt8 : u_v k1 - u_v k0 < 8 := by
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
        · have hu0_eq : u_v k0 = 0 := by
            have : k0 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
            rw [this, hu_v0]
          have hk1_lt_M : k1 < ⟨M, Nat.lt_succ_self _⟩ := by
            change k.val + 1 < M; omega
          have hu1_lt8 : u_v k1 < 8 := by rw [← hu_vM]; exact hMono_uv hk1_lt_M
          linarith
        · have h0_lt : u_v ⟨0, Nat.zero_lt_succ _⟩ < u_v k0 := hMono_uv hk_pos
          rw [hu_v0] at h0_lt
          have hk1_le : u_v k1 ≤ u_v ⟨M, Nat.lt_succ_self _⟩ :=
            hMono_uv.monotone (Nat.succ_le_of_lt k.isLt)
          rw [hu_vM] at hk1_le
          linarith
      have hβ_k0 : β_perim (u_v k0) = a := (hEdgeCal k).1
      have hβ_k1 : β_perim (u_v k1) = b := by
        by_cases hk1_lt : k.val + 1 < M
        · have hmod : (k.val + 1) % M = k.val + 1 := Nat.mod_eq_of_lt hk1_lt
          simpa [b, hmod] using (hEdgeCal ⟨k.val + 1, hk1_lt⟩).1
        · have hk1_eq : k.val + 1 = M := by omega
          have hk1_fin : k1 = ⟨M, Nat.lt_succ_self _⟩ := Fin.ext hk1_eq
          rw [hk1_fin, hu_vM]
          have h80 : β_perim 8 = β_perim 0 := by simpa using hβ_per 0
          rw [h80, ← hu_v0, (hEdgeCal ⟨0, hM_pos⟩).1]
          dsimp [b]; simp [hk1_eq]
      have hab_ne : a ≠ b := by
        intro hEq
        have := hInj_β_lt8 (by rw [abs_of_pos (sub_pos.mpr hu_lt)]; exact hu_diff_lt8)
          (hβ_k1.trans (hEq.symm.trans hβ_k0.symm))
        linarith
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab_ne.symm
      have hdd_pos : 0 < inner ℝ d d :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hd_ne))
      have hdd_ne : inner ℝ d d ≠ 0 := ne_of_gt hdd_pos

      let f_k : ℝ → ℝ := fun u => inner ℝ (β_perim u - a) d / inner ℝ d d
      have hf_eval : ∀ u ∈ Set.Icc (u_v k0) (u_v k1), β_perim u = a + f_k u • d := by
        intro u hu
        have hmem : β_perim u ∈ segment ℝ a b := by
          rw [← (hEdgeCal k).2]; exact Set.mem_image_of_mem _ hu
        rw [segment_eq_image] at hmem
        rcases hmem with ⟨μ, _, hμ_eq⟩
        have hrew : (1 - μ) • a + μ • b = a + μ • d := by
          dsimp [d]; rw [sub_smul, smul_sub, one_smul]; abel
        have hβu : β_perim u = a + μ • d := hμ_eq.symm.trans hrew
        have hf_μ : f_k u = μ := by
          dsimp [f_k]; rw [hβu, add_sub_cancel_left, inner_smul_left]
          change (starRingEnd ℝ μ) * inner ℝ d d / inner ℝ d d = μ
          rw [RCLike.conj_to_real, mul_div_cancel_right₀ μ hdd_ne]
        rwa [hf_μ]
      have hf_0 : f_k (u_v k0) = 0 := by dsimp [f_k]; rw [hβ_k0, sub_self, inner_zero_left, zero_div]
      have hf_1 : f_k (u_v k1) = 1 := by
        dsimp [f_k]; rw [hβ_k1]; exact div_self hdd_ne
      have hCont_fk : ContinuousOn f_k (Set.Icc (u_v k0) (u_v k1)) :=
        (((hCont_β.sub continuous_const).inner continuous_const).div_const _).continuousOn
      have hInj_fk : Set.InjOn f_k (Set.Icc (u_v k0) (u_v k1)) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hβ_eq : β_perim u₁ = β_perim u₂ := by
          rw [hf_eval u₁ hu₁, hf_eval u₂ hu₂, hEq]
        refine hInj_β_lt8 ?_ hβ_eq
        rw [abs_lt]; exact ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
      obtain ⟨hMono_fk, hImg_fk⟩ := hMonoIVT hu_lt hCont_fk hInj_fk (by rw [hf_0, hf_1]; exact zero_lt_one)
      rw [hf_0, hf_1] at hImg_fk

      let g_k : ℝ → ℝ := fun v => (M : ℝ) * θ (v / 8) - (k.val : ℝ)
      have hv_lt : v_p k0 < v_p k1 := hMono_vp (Nat.lt_succ_self k.val)
      have hg_0 : g_k (v_p k0) = 0 := by
        dsimp [g_k, v_p]
        have : 8 * t_v k0 / 8 = t_v k0 := by ring
        rw [this, (ht_spec k0).2, mul_div_cancel₀ _ hMr_ne, sub_self]
      have hg_1 : g_k (v_p k1) = 1 := by
        dsimp [g_k, v_p]
        have : 8 * t_v k1 / 8 = t_v k1 := by ring
        rw [this, (ht_spec k1).2, mul_div_cancel₀ _ hMr_ne]
        change ((k.val + 1 : ℕ) : ℝ) - (k.val : ℝ) = 1; push_cast; ring
      have hv_in08 : ∀ v ∈ Set.Icc (v_p k0) (v_p k1), v / 8 ∈ Set.Icc (0 : ℝ) 1 := by
        intro v ⟨hlo, hhi⟩
        have h0_le : 0 ≤ v_p k0 := by
          rw [← hv_p0]; exact hMono_vp.monotone (Nat.zero_le _)
        have h_le8 : v_p k1 ≤ 8 := by
          rw [← hv_pM]; exact hMono_vp.monotone (Nat.succ_le_of_lt k.isLt)
        exact ⟨by linarith, by linarith⟩
      have hMono_gk : StrictMonoOn g_k (Set.Icc (v_p k0) (v_p k1)) := by
        intro v₁ hv₁ v₂ hv₂ h12
        have hθ_lt : θ (v₁ / 8) < θ (v₂ / 8) :=
          hMono_θ (hv_in08 v₁ hv₁) (hv_in08 v₂ hv₂) (by linarith)
        dsimp [g_k]; nlinarith
      have hCont_gk : ContinuousOn g_k (Set.Icc (v_p k0) (v_p k1)) :=
        (continuousOn_const.mul (hCont_θ.comp (continuous_id.div_const 8).continuousOn hv_in08)).sub
          continuousOn_const
      have hImg_gk : g_k '' Set.Icc (v_p k0) (v_p k1) = Set.Icc (0 : ℝ) 1 := by
        have := (hMonoIVT hv_lt hCont_gk hMono_gk.injOn (by rw [hg_0, hg_1]; exact zero_lt_one)).2
        rwa [hg_0, hg_1] at this
      have hψ_eval : ∀ v ∈ Set.Icc (v_p k0) (v_p k1), ψ_perim v = a + g_k v • d := by
        intro v hv
        have hv8 : v / 8 ∈ Set.Icc (0 : ℝ) 1 := hv_in08 v hv
        have hg_mem : g_k v ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← hImg_gk]; exact Set.mem_image_of_mem _ hv
        have hsync_v : Φ (sqPerimParam 1 v) = polyCycleLoop cyc (θ (v / 8)) :=
          calc Φ (sqPerimParam 1 v) = Φ (sqPerimParam 1 (8 * (v / 8))) := by congr 2; ring
            _ = polyCycleLoop cyc (θ (v / 8)) := hθ_sync (v / 8) hv8
        have hθ_eq : θ (v / 8) = ((k.val : ℝ) + g_k v) / (M : ℝ) := by
          dsimp [g_k]; field_simp [hMr_ne]; ring
        change L_geom (Φ (sqPerimParam 1 v)) = _
        rw [hsync_v, hθ_eq, hLoopEval k hg_mem]
        dsimp [a, b, d]; rw [sub_smul, smul_sub, one_smul]; abel
      have hψ_k0 : ψ_perim (v_p k0) = a := by
        rw [hψ_eval _ ⟨le_rfl, le_of_lt hv_lt⟩, hg_0, zero_smul, add_zero]
      have hψ_k1 : ψ_perim (v_p k1) = b := by
        rw [hψ_eval _ ⟨le_of_lt hv_lt, le_rfl⟩, hg_1, one_smul, add_sub_cancel]
      exact ⟨hdd_pos, hβ_k0, hβ_k1, hψ_k0, hψ_k1,
        hMono_fk, hImg_fk, hf_eval, hMono_gk, hImg_gk, hψ_eval⟩

    have hψ0_eq_β0 : ψ_perim 0 = β_perim 0 := by
      obtain ⟨_, hβ0, _, hψ0, _⟩ := hEdgeProps ⟨0, hM_pos⟩
      calc ψ_perim 0 = ψ_perim (v_p ⟨0, Nat.zero_lt_succ _⟩) := by rw [hv_p0]
        _ = pos (cyc[0]'hM_pos) := hψ0
        _ = β_perim (u_v ⟨0, Nat.zero_lt_succ _⟩) := hβ0.symm
        _ = β_perim 0 := by rw [hu_v0]

    have hCover_u : ∀ u ∈ Set.Icc (0 : ℝ) 8, ∃ k : Fin M,
        u ∈ Set.Icc (u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
                    (u_v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      rintro u ⟨hu0, hu8⟩
      let S : Finset (Fin M) := Finset.univ.filter
        (fun k : Fin M => u_v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≤ u)
      have hSne : S.Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hu_v0]⟩⟩
      let k := S.max' hSne
      refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
      by_cases hk1 : k.val + 1 < M
      · by_contra hgt
        have hmem : (⟨k.val + 1, hk1⟩ : Fin M) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_not_ge hgt)⟩
        have hle := Finset.le_max' S ⟨k.val + 1, hk1⟩ hmem
        change k.val + 1 ≤ k.val at hle; omega
      · have hk_eq : k.val + 1 = M := by omega
        have hfin : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (M + 1)) =
            ⟨M, Nat.lt_succ_self _⟩ := Fin.ext hk_eq
        rwa [hfin, hu_vM]

    have hCover_v : ∀ v ∈ Set.Icc (0 : ℝ) 8, ∃ k : Fin M,
        v ∈ Set.Icc (v_p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
                    (v_p ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      rintro v ⟨hv0, hv8⟩
      let S : Finset (Fin M) := Finset.univ.filter
        (fun k : Fin M => v_p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≤ v)
      have hSne : S.Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hv_p0]⟩⟩
      let k := S.max' hSne
      refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
      by_cases hk1 : k.val + 1 < M
      · by_contra hgt
        have hmem : (⟨k.val + 1, hk1⟩ : Fin M) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_not_ge hgt)⟩
        have hle := Finset.le_max' S ⟨k.val + 1, hk1⟩ hmem
        change k.val + 1 ≤ k.val at hle; omega
      · have hk_eq : k.val + 1 = M := by omega
        have hfin : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (M + 1)) =
            ⟨M, Nat.lt_succ_self _⟩ := Fin.ext hk_eq
        rwa [hfin, hv_pM]

    have hEx_tau : ∀ u ∈ Set.Ico (0 : ℝ) 8, ∃ v ∈ Set.Ico (0 : ℝ) 8, ψ_perim v = β_perim u := by
      rintro u ⟨hu0, hu8⟩
      obtain ⟨k, huk⟩ := hCover_u u ⟨hu0, le_of_lt hu8⟩
      obtain ⟨_, _, _, _, _, _, hImg_fk, hf_eval, _, hImg_gk, hψ_eval⟩ := hEdgeProps k
      have hfk_mem : (inner ℝ (β_perim u - pos (cyc[k.val]'k.isLt))
          (pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) - pos (cyc[k.val]'k.isLt)) /
          inner ℝ (pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) - pos (cyc[k.val]'k.isLt))
                  (pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) - pos (cyc[k.val]'k.isLt))) ∈
          Set.Icc (0 : ℝ) 1 := by
        rw [← hImg_fk]; exact Set.mem_image_of_mem _ huk
      rw [← hImg_gk] at hfk_mem
      rcases hfk_mem with ⟨v, hvk, hgv⟩
      have hEq : ψ_perim v = β_perim u := by
        rw [hψ_eval v hvk, hf_eval u huk, hgv]
      have hv0 : 0 ≤ v := le_trans (by rw [← hv_p0]; exact hMono_vp.monotone (Nat.zero_le _)) hvk.1
      have hv_le8 : v ≤ 8 := le_trans hvk.2 (by rw [← hv_pM]; exact hMono_vp.monotone (Nat.succ_le_of_lt k.isLt))
      rcases lt_or_eq_of_le hv_le8 with hv_lt8 | rfl
      · exact ⟨v, ⟨hv0, hv_lt8⟩, hEq⟩
      · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        have : ψ_perim 8 = ψ_perim 0 := by simpa using hψ_per 0
        exact this.symm.trans hEq

    have hEx_inv : ∀ v ∈ Set.Ico (0 : ℝ) 8, ∃ u ∈ Set.Ico (0 : ℝ) 8, β_perim u = ψ_perim v := by
      rintro v ⟨hv0, hv8⟩
      obtain ⟨k, hvk⟩ := hCover_v v ⟨hv0, le_of_lt hv8⟩
      obtain ⟨_, _, _, _, _, _, hImg_fk, hf_eval, _, hImg_gk, hψ_eval⟩ := hEdgeProps k
      have hgk_mem : ((M : ℝ) * θ (v / 8) - (k.val : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hImg_gk]; exact Set.mem_image_of_mem _ hvk
      rw [← hImg_fk] at hgk_mem
      rcases hgk_mem with ⟨u, huk, hfu⟩
      have hEq : β_perim u = ψ_perim v := by
        rw [hf_eval u huk, hψ_eval v hvk, hfu]
      have hu0 : 0 ≤ u := le_trans (by rw [← hu_v0]; exact hMono_uv.monotone (Nat.zero_le _)) huk.1
      have hu_le8 : u ≤ 8 := le_trans huk.2 (by rw [← hu_vM]; exact hMono_uv.monotone (Nat.succ_le_of_lt k.isLt))
      rcases lt_or_eq_of_le hu_le8 with hu_lt8 | rfl
      · exact ⟨u, ⟨hu0, hu_lt8⟩, hEq⟩
      · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        have : β_perim 8 = β_perim 0 := by simpa using hβ_per 0
        exact this.symm.trans hEq

    let τ : ℝ → ℝ := fun u =>
      if hu : u ∈ Set.Ico (0 : ℝ) 8 then Classical.choose (hEx_tau u hu) else 8
    let τ_inv : ℝ → ℝ := fun v =>
      if hv : v ∈ Set.Ico (0 : ℝ) 8 then Classical.choose (hEx_inv v hv) else 8

    have hτ_Ico : ∀ {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 8),
        τ u ∈ Set.Ico (0 : ℝ) 8 ∧ ψ_perim (τ u) = β_perim u := by
      intro u hu; dsimp [τ]; rw [dif_pos hu]; exact Classical.choose_spec (hEx_tau u hu)
    have hτinv_Ico : ∀ {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 8),
        τ_inv v ∈ Set.Ico (0 : ℝ) 8 ∧ β_perim (τ_inv v) = ψ_perim v := by
      intro v hv; dsimp [τ_inv]; rw [dif_pos hv]; exact Classical.choose_spec (hEx_inv v hv)

    have hτ0 : τ 0 = 0 := by
      have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 8 := ⟨le_rfl, by norm_num⟩
      obtain ⟨hτ0_mem, hEq⟩ := hτ_Ico h0_mem
      exact hInj_ψ_Ico hτ0_mem h0_mem (hEq.trans hψ0_eq_β0.symm)
    have hτ8 : τ 8 = 8 := by
      dsimp [τ]; rw [dif_neg (fun h => lt_irrefl (8 : ℝ) h.2)]
    have hτinv8 : τ_inv 8 = 8 := by
      dsimp [τ_inv]; rw [dif_neg (fun h => lt_irrefl (8 : ℝ) h.2)]

    have hLeft : ∀ u ∈ Set.Icc (0 : ℝ) 8, τ u ∈ Set.Icc (0 : ℝ) 8 ∧ τ_inv (τ u) = u := by
      rintro u ⟨hu0, hu8⟩
      rcases lt_or_eq_of_le hu8 with hlt | rfl
      · obtain ⟨hτu_mem, hEq₁⟩ := hτ_Ico ⟨hu0, hlt⟩
        obtain ⟨hinv_mem, hEq₂⟩ := hτinv_Ico hτu_mem
        refine ⟨⟨hτu_mem.1, le_of_lt hτu_mem.2⟩, ?_⟩
        exact hInj_β_lt8
          (abs_lt.mpr ⟨by linarith [hinv_mem.1, hlt], by linarith [hinv_mem.2, hu0]⟩)
          (hEq₂.trans hEq₁)
      · rw [hτ8, hτinv8]; exact ⟨⟨by norm_num, le_rfl⟩, rfl⟩

    have hRight : ∀ v ∈ Set.Icc (0 : ℝ) 8, τ_inv v ∈ Set.Icc (0 : ℝ) 8 ∧ τ (τ_inv v) = v := by
      rintro v ⟨hv0, hv8⟩
      rcases lt_or_eq_of_le hv8 with hlt | rfl
      · obtain ⟨hinv_mem, hEq₁⟩ := hτinv_Ico ⟨hv0, hlt⟩
        obtain ⟨hτ_mem, hEq₂⟩ := hτ_Ico hinv_mem
        refine ⟨⟨hinv_mem.1, le_of_lt hinv_mem.2⟩, ?_⟩
        exact hInj_ψ_Ico hτ_mem ⟨hv0, hlt⟩ (hEq₂.trans hEq₁)
      · rw [hτinv8, hτ8]; exact ⟨⟨by norm_num, le_rfl⟩, rfl⟩

    have hSync : ∀ u ∈ Set.Icc (0 : ℝ) 8, ψ_perim (τ u) = β_perim u := by
      rintro u ⟨hu0, hu8⟩
      rcases lt_or_eq_of_le hu8 with hlt | rfl
      · exact (hτ_Ico ⟨hu0, hlt⟩).2
      · rw [hτ8]
        have h1 : ψ_perim 8 = ψ_perim 0 := by simpa using hψ_per 0
        have h2 : β_perim 8 = β_perim 0 := by simpa using hβ_per 0
        rw [h1, h2, hψ0_eq_β0]

    have hτ_on_edge : ∀ k : Fin M,
        let k0 : Fin (M + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        let k1 : Fin (M + 1) := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        (∀ u ∈ Set.Icc (u_v k0) (u_v k1), τ u ∈ Set.Icc (v_p k0) (v_p k1)) ∧
        StrictMonoOn τ (Set.Icc (u_v k0) (u_v k1)) := by
      intro k k0 k1
      obtain ⟨hdd_pos, _, _, _, _, hMono_fk, hImg_fk, hf_eval, hMono_gk, hImg_gk, hψ_eval⟩ :=
        hEdgeProps k
      let a := pos (cyc[k.val]'k.isLt)
      let b := pos (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      let d := b - a
      let f_k : ℝ → ℝ := fun u => inner ℝ (β_perim u - a) d / inner ℝ d d
      let g_k : ℝ → ℝ := fun v => (M : ℝ) * θ (v / 8) - (k.val : ℝ)
      have hdd_ne : inner ℝ d d ≠ 0 := ne_of_gt hdd_pos
      have hMap_k : ∀ u ∈ Set.Icc (u_v k0) (u_v k1),
          τ u ∈ Set.Icc (v_p k0) (v_p k1) ∧ g_k (τ u) = f_k u := by
        intro u huk
        have hfk_mem : f_k u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← hImg_fk]; exact Set.mem_image_of_mem _ huk
        rw [← hImg_gk] at hfk_mem
        rcases hfk_mem with ⟨v, hvk, hgv⟩
        have hEq_v : ψ_perim v = β_perim u := by
          rw [hψ_eval v hvk, hf_eval u huk, hgv]
        change g_k v = f_k u at hgv
        have hu_le8 : u ≤ 8 := le_trans huk.2
          (by rw [← hu_vM]; exact hMono_uv.monotone (Nat.succ_le_of_lt k.isLt))
        have hu0 : 0 ≤ u := le_trans
          (by rw [← hu_v0]; exact hMono_uv.monotone (Nat.zero_le _)) huk.1
        rcases lt_or_eq_of_le hu_le8 with hu_lt8 | rfl
        · have hv0 : 0 ≤ v := le_trans
            (by rw [← hv_p0]; exact hMono_vp.monotone (Nat.zero_le _)) hvk.1
          have hv_lt8 : v < 8 := by
            have hv_le8 : v ≤ 8 := le_trans hvk.2
              (by rw [← hv_pM]; exact hMono_vp.monotone (Nat.succ_le_of_lt k.isLt))
            rcases lt_or_eq_of_le hv_le8 with hlt | rfl
            · exact hlt
            · have hψ80 : ψ_perim 8 = ψ_perim 0 := by simpa using hψ_per 0
              have hβu0 : β_perim u = β_perim 0 := hEq_v.symm.trans (hψ80.trans hψ0_eq_β0)
              have hu_eq0 : u = 0 := hInj_β_lt8
                (abs_lt.mpr ⟨by linarith, by linarith⟩) hβu0
              have hk_val0 : k.val = 0 := by
                by_contra hne
                have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hne
                have : 0 < u_v k0 := by rw [← hu_v0]; exact hMono_uv hk_pos
                linarith [huk.1]
              have hk1_lt_M : k1 < ⟨M, Nat.lt_succ_self _⟩ := by
                change k.val + 1 < M; omega
              have hvp1_lt8 : v_p k1 < 8 := by rw [← hv_pM]; exact hMono_vp hk1_lt_M
              linarith [hvk.2]
          have hτu_eq : τ u = v :=
            hInj_ψ_Ico (hτ_Ico ⟨hu0, hu_lt8⟩).1 ⟨hv0, hv_lt8⟩
              ((hτ_Ico ⟨hu0, hu_lt8⟩).2.trans hEq_v.symm)
          rw [hτu_eq]; exact ⟨hvk, hgv⟩
        · have hk1_eq : k.val + 1 = M := by
            by_contra hne
            have hk1_lt : k1 < ⟨M, Nat.lt_succ_self _⟩ := by
              change k.val + 1 < M; omega
            have : u_v k1 < 8 := by rw [← hu_vM]; exact hMono_uv hk1_lt
            linarith [huk.2]
          have hk1_fin : k1 = ⟨M, Nat.lt_succ_self _⟩ := Fin.ext hk1_eq
          have hv_eq8 : v = 8 := by
            have hfu1 : f_k 8 = 1 := by
              rw [← hu_vM, ← hk1_fin]; dsimp [f_k]
              rw [(hEdgeProps k).2.2.1]; exact div_self hdd_ne
            have hgv1 : g_k v = g_k (v_p k1) := by
              rw [hgv, hfu1, hk1_fin, hv_pM]
              dsimp [g_k]
              have hdiv1 : (8 : ℝ) / 8 = 1 := by norm_num
              rw [hdiv1, hθ1, mul_one]
              have : (M : ℝ) - (k.val : ℝ) = 1 := by
                have : (k.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk1_eq
                linarith
              exact this.symm
            have hv_vp1 : v = v_p k1 :=
              hMono_gk.injOn hvk ⟨le_of_lt (hMono_vp (Nat.lt_succ_self k.val)), le_rfl⟩ hgv1
            rwa [hk1_fin, hv_pM] at hv_vp1
          rw [hτ8]
          rw [hv_eq8] at hvk hgv
          exact ⟨hvk, hgv⟩
      refine ⟨fun u hu => (hMap_k u hu).1, ?_⟩
      intro u₁ hu₁ u₂ hu₂ h12
      have hfk_lt : f_k u₁ < f_k u₂ := hMono_fk hu₁ hu₂ h12
      rw [← (hMap_k u₁ hu₁).2, ← (hMap_k u₂ hu₂).2] at hfk_lt
      by_contra hle
      exact not_le_of_gt hfk_lt
        (hMono_gk.monotoneOn (hMap_k u₂ hu₂).1 (hMap_k u₁ hu₁).1 (le_of_not_gt hle))

    have hτ_knot : ∀ k : Fin (M + 1), τ (u_v k) = v_p k := by
      intro k
      by_cases hk_lt : k.val < M
      · let k' : Fin M := ⟨k.val, hk_lt⟩
        have hmem := (hτ_on_edge k').1 (u_v k) ⟨le_rfl, le_of_lt (hMono_uv (Nat.lt_succ_self _))⟩
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
        · have hfin : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
          rw [hfin, hu_v0, hτ0, hv_p0]
        · let km1 : Fin M := ⟨k.val - 1, by omega⟩
          have hsub1 : km1.val + 1 = k.val := by dsimp [km1]; omega
          have hkm1_le : (⟨km1.val, Nat.lt_succ_of_lt km1.isLt⟩ : Fin (M + 1)) ≤ k :=
            Fin.mk_le_mk.mpr (by dsimp [km1]; omega)
          have hmem_prev : τ (u_v k) ≤ v_p k := by
            have hm := (hτ_on_edge km1).1 (u_v k)
              ⟨hMono_uv.monotone hkm1_le,
               le_of_eq (congrArg u_v (Fin.ext hsub1.symm))⟩
            have hvp_eq : v_p ⟨km1.val + 1, Nat.succ_lt_succ km1.isLt⟩ = v_p k :=
              congrArg v_p (Fin.ext hsub1)
            linarith [hm.2]
          exact le_antisymm hmem_prev hmem.1
      · have hk_le : k.val ≤ M := Nat.le_of_lt_succ k.isLt
        have hk_val : k.val = M := by omega
        have hk_eq : k = ⟨M, Nat.lt_succ_self _⟩ := Fin.ext hk_val
        rw [hk_eq, hu_vM, hτ8, hv_pM]

    have hMono_τ : StrictMonoOn τ (Set.Icc (0 : ℝ) 8) := by
      intro u₁ hu₁ u₂ hu₂ h12
      obtain ⟨k₁, hk₁⟩ := hCover_u u₁ hu₁
      obtain ⟨k₂, hk₂⟩ := hCover_u u₂ hu₂
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · have h1 : τ u₁ ≤ v_p ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ := by
          rw [← hτ_knot ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩]
          exact (hτ_on_edge k₁).2.monotoneOn hk₁
            ⟨le_of_lt (hMono_uv (Nat.lt_succ_self _)), le_rfl⟩ hk₁.2
        have h2 : v_p ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ ≤
            v_p ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ :=
          hMono_vp.monotone (Nat.succ_le_of_lt hlt)
        have h3 : v_p ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ ≤ τ u₂ := by
          rw [← hτ_knot ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩]
          exact (hτ_on_edge k₂).2.monotoneOn
            ⟨le_rfl, le_of_lt (hMono_uv (Nat.lt_succ_self _))⟩ hk₂ hk₂.1
        rcases lt_or_eq_of_le hk₁.2 with hu₁_lt | hu₁_eq
        · have h1' : τ u₁ < v_p ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ := by
            rw [← hτ_knot ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩]
            exact (hτ_on_edge k₁).2 hk₁
              ⟨le_of_lt (hMono_uv (Nat.lt_succ_self _)), le_rfl⟩ hu₁_lt
          linarith
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hk_gap | hk_adj
          · have h2' : v_p ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ <
                v_p ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ := hMono_vp hk_gap
            linarith
          · have hu₂_gt : u_v ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ < u₂ := by
              have huv_eq : u_v ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ =
                  u_v ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ := congrArg u_v (Fin.ext hk_adj)
              linarith
            have h3' : v_p ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩ < τ u₂ := by
              rw [← hτ_knot ⟨k₂.val, Nat.lt_succ_of_lt k₂.isLt⟩]
              exact (hτ_on_edge k₂).2
                ⟨le_rfl, le_of_lt (hMono_uv (Nat.lt_succ_self _))⟩ hk₂ hu₂_gt
            linarith
      · have hk_eq : k₁ = k₂ := Fin.ext heq
        subst hk_eq
        exact (hτ_on_edge k₁).2 hk₁ hk₂ h12
      · have huv_le : u_v ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩ ≤
            u_v ⟨k₁.val, Nat.lt_succ_of_lt k₁.isLt⟩ :=
          hMono_uv.monotone (Nat.succ_le_of_lt hgt)
        linarith [hk₁.1, hk₂.2]

    exact ⟨τ, τ_inv, hMono_τ, hτ0, hτ8, hLeft, hRight, hSync⟩

  obtain ⟨τ, τ_inv, hMono_τ, hτ0, hτ8, hτ_left, hτ_right, hSync_τ⟩ := hCalib
  
  
  
  have hLeToLt : ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
    intro l hle hnd
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      rw [List.pairwise_cons] at hle ⊢
      rw [List.nodup_cons] at hnd
      exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun h => hnd.1 (h ▸ hy)),
        ih hle.2 hnd.2⟩

  have hSortProps : ∀ (S : Finset ℝ),
      (0 : ℝ) ∈ S → (8 : ℝ) ∈ S → (∀ x ∈ S, 0 ≤ x ∧ x ≤ 8) →
      let L := S.sort (· ≤ ·)
      2 ≤ L.length ∧ L.Pairwise (· < ·) ∧
      (∀ h0 : 0 < L.length, L[0]'h0 = 0) ∧
      (∀ hL : L.length - 1 < L.length, L[L.length - 1]'hL = 8) ∧
      (∀ r : Fin (L.length - 1), ∀ x ∈ S,
        ¬ (L[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) < x ∧
           x < L[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt))) := by
    intro S h0S h8S hBounds L
    have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hPairLt : L.Pairwise (· < ·) := hLeToLt (Finset.pairwise_sort S (· ≤ ·)) hnd
    have h0L : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0S
    have h8L : (8 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h8S
    have hLen2 : 2 ≤ L.length := by
      match hEq : L with
      | [] => cases h0L
      | [a] =>
        rw [List.mem_singleton] at h0L h8L
        linarith
      | _ :: _ :: _ => simp
    have hGetLt := List.pairwise_iff_getElem.mp hPairLt
    have hFirst : ∀ h0 : 0 < L.length, L[0]'h0 = 0 := by
      intro h0
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h0L
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hi_eq
      · have hlt : L[0]'h0 < L[i]'hi := hGetLt 0 i h0 hi hpos
        have hge0 : (0 : ℝ) ≤ L[0]'h0 :=
          (hBounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0))).1
        linarith
    have hLast : ∀ hL : L.length - 1 < L.length, L[L.length - 1]'hL = 8 := by
      intro hL
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h8L
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | rfl
      · have hlt8 : L[i]'hi < L[L.length - 1]'hL := hGetLt i (L.length - 1) hi hL hlt
        have hle8 : L[L.length - 1]'hL ≤ 8 :=
          (hBounds _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hL))).2
        linarith
      · exact hi_eq
    refine ⟨hLen2, hPairLt, hFirst, hLast, ?_⟩
    intro r x hxS ⟨hgt, hlt⟩
    have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxS
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hxL
    rcases le_or_gt k r.val with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt_k
      · linarith
      · have := hGetLt k r.val hk (Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) hlt_k
        linarith
    · have hk1 : r.val + 1 ≤ k := hge
      rcases eq_or_lt_of_le hk1 with rfl | hgt_k
      · linarith
      · have := hGetLt (r.val + 1) k (Nat.add_lt_of_lt_sub r.isLt) hk hgt_k
        linarith

  have hBoxInPart : ∀ {P : List ℝ} {x y : ℝ},
      2 ≤ P.length → P.Pairwise (· < ·) →
      (∀ h0 : 0 < P.length, P[0]'h0 = 0) →
      (∀ hL : P.length - 1 < P.length, P[P.length - 1]'hL = 8) →
      0 ≤ x → x < y → y ≤ 8 →
      (∀ p ∈ P, ¬ (x < p ∧ p < y)) →
      ∃ m : Fin (P.length - 1),
        P[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) ≤ x ∧
        y ≤ P[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) := by
    intro P x y hP2 hPPair hP0 hPL hx0 hxy hy8 hNoGap
    have hP_pos : 0 < P.length := by omega
    have hGetLt := List.pairwise_iff_getElem.mp hPPair
    let S : Finset (Fin P.length) := Finset.univ.filter (fun i => P[i.val]'i.isLt ≤ x)
    have hSne : S.Nonempty := ⟨⟨0, hP_pos⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hP0 hP_pos]; exact hx0⟩⟩
    let i_m := S.max' hSne
    have him_le : P[i_m.val]'i_m.isLt ≤ x :=
      (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have him_lt_sub : i_m.val < P.length - 1 := by
      by_contra hge
      have heq : i_m.val = P.length - 1 := by omega
      have h8 : P[i_m.val]'i_m.isLt = 8 := by simp only [heq]; exact hPL (by omega)
      linarith
    refine ⟨⟨i_m.val, him_lt_sub⟩, him_le, ?_⟩
    have hnxt_gt : x < P[i_m.val + 1]'(Nat.add_lt_of_lt_sub him_lt_sub) := by
      by_contra hle
      have hmem : (⟨i_m.val + 1, Nat.add_lt_of_lt_sub him_lt_sub⟩ : Fin P.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
      have hmax := Finset.le_max' S ⟨i_m.val + 1, _⟩ hmem
      change i_m.val + 1 ≤ i_m.val at hmax; omega
    by_contra hgt
    exact hNoGap _ (List.getElem_mem _) ⟨hnxt_gt, lt_of_not_ge hgt⟩

  have hSideConfine : ∀ {x y : ℝ},
      0 ≤ x → x < y → y ≤ 8 →
      ¬ (x < 2 ∧ 2 < y) → ¬ (x < 4 ∧ 4 < y) → ¬ (x < 6 ∧ 6 < y) →
      ∃ s : Fin 4, 2 * (s.val : ℝ) ≤ x ∧ y ≤ 2 * (s.val : ℝ) + 2 := by
    intro x y hx0 hxy hy8 h2 h4 h6
    rcases le_or_gt y 2 with hy2 | hy2
    · exact ⟨⟨0, by decide⟩, by norm_num; exact hx0, by norm_num; exact hy2⟩
    · have hx2 : 2 ≤ x := by by_contra hlt; exact h2 ⟨lt_of_not_ge hlt, hy2⟩
      rcases le_or_gt y 4 with hy4 | hy4
      · exact ⟨⟨1, by decide⟩, by norm_num; exact hx2, by norm_num; exact hy4⟩
      · have hx4 : 4 ≤ x := by by_contra hlt; exact h4 ⟨lt_of_not_ge hlt, hy4⟩
        rcases le_or_gt y 6 with hy6 | hy6
        · exact ⟨⟨2, by decide⟩, by norm_num; exact hx4, by norm_num; exact hy6⟩
        · have hx6 : 6 ≤ x := by by_contra hlt; exact h6 ⟨lt_of_not_ge hlt, hy6⟩
          exact ⟨⟨3, by decide⟩, by norm_num; exact hx6, by norm_num; exact hy8⟩

  
  let triEdgesList : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun T => [(T.2.1, T.2.2), (T.2.2, T.1), (T.1, T.2.1)]
  let rawRoots : List ℝ :=
    sqTris.flatMap (fun T =>
      (triEdgesList T).flatMap (fun e =>
        (List.finRange 4).filterMap (fun s =>
          let α := det2D (e.2 - e.1) (sideDir s)
          let β := edgeFn e.1 e.2 (sidePt s)
          let r := -β / α
          if α ≠ 0 ∧ 0 < r ∧ r < 8 then some r else none)))
  let W_set : Finset ℝ := ({0, 2, 4, 6, 8} : Finset ℝ) ∪ rawRoots.toFinset
  have hW_bounds : ∀ x ∈ W_set, 0 ≤ x ∧ x ≤ 8 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hcorn | hroot
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hcorn
      rcases hcorn with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · obtain ⟨T, _, h1⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hroot)
      obtain ⟨e, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨s, _, h3⟩ := List.mem_filterMap.mp h2
      dsimp only at h3
      split_ifs at h3 with hcond
      injection h3 with hr_eq
      exact ⟨le_of_lt (hr_eq ▸ hcond.2.1), le_of_lt (hr_eq ▸ hcond.2.2)⟩

  let w_brks : List ℝ := W_set.sort (· ≤ ·)
  obtain ⟨hw_len2, hw_pair, hw_0, hw_L, hw_nogap⟩ :=
    hSortProps W_set (by simp [W_set]) (by simp [W_set]) hW_bounds

  have hw_aff_ψ : ∀ b : Fin (w_brks.length - 1),
      let w₀ := w_brks[b.val]'(Nat.lt_of_lt_of_le b.isLt (Nat.sub_le _ _))
      let w₁ := w_brks[b.val + 1]'(Nat.add_lt_of_lt_sub b.isLt)
      let p_b := Ψ (sqPerimParam 1 w₀)
      let d_b := Ψ (sqPerimParam 1 w₁) - p_b
      0 < w₁ - w₀ ∧ 0 < inner ℝ d_b d_b ∧
      ∀ v ∈ Set.Icc w₀ w₁,
        Ψ (sqPerimParam 1 v) = p_b + ((v - w₀) / (w₁ - w₀)) • d_b := by
    intro b w₀ w₁ p_b d_b
    have hw_lt : w₀ < w₁ :=
      (List.pairwise_iff_getElem.mp hw_pair) b.val (b.val + 1) _ _ (Nat.lt_succ_self _)
    have hw₀_ge0 : 0 ≤ w₀ :=
      (hW_bounds w₀ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hw₁_le8 : w₁ ≤ 8 :=
      (hW_bounds w₁ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    obtain ⟨s, hs_lo, hs_hi⟩ := hSideConfine hw₀_ge0 hw_lt hw₁_le8
      (hw_nogap b 2 (by simp [W_set]))
      (hw_nogap b 4 (by simp [W_set]))
      (hw_nogap b 6 (by simp [W_set]))
    have hw_diff_pos : 0 < w₁ - w₀ := sub_pos.mpr hw_lt
    have hw_diff_le2 : w₁ - w₀ ≤ 2 := by linarith
    let v_mid : ℝ := (w₀ + w₁) / 2
    have hvmid_in : w₀ < v_mid ∧ v_mid < w₁ := ⟨by dsimp [v_mid]; linarith, by dsimp [v_mid]; linarith⟩
    have hmid_sq : sqPerimParam 1 v_mid ∈ closedSquare2 1 :=
      (hSqPerim_max v_mid ⟨by linarith, by linarith⟩).2
    rw [hCov_sq] at hmid_sq
    rcases hmid_sq with ⟨T, hT_mem, hmid_T⟩
    have hDT : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet_sq T hT_mem
    have hEdgeStayNonneg : ∀ e ∈ triEdgesList T,
        0 ≤ edgeFn e.1 e.2 (sqPerimParam 1 v_mid) →
        ∀ v ∈ Set.Icc w₀ w₁, 0 ≤ edgeFn e.1 e.2 (sqPerimParam 1 v) := by
      intro e he_mem hmid_ge v ⟨hv_lo, hv_hi⟩
      rw [hSqPerim_side s (by linarith) (by linarith)] at hmid_ge
      rw [hSqPerim_side s (by linarith) (by linarith)]
      let α := det2D (e.2 - e.1) (sideDir s)
      let β := edgeFn e.1 e.2 (sidePt s)
      have hLin : ∀ t : ℝ, edgeFn e.1 e.2 (sidePt s + t • sideDir s) = α * t + β := by
        intro t; dsimp [α, β, edgeFn, det2D]; ring
      rw [hLin] at hmid_ge ⊢
      by_cases hα : α = 0
      · rw [hα, zero_mul, zero_add] at hmid_ge ⊢; exact hmid_ge
      · let r := -β / α
        have hfac : ∀ t : ℝ, α * t + β = α * (t - r) := by
          intro t; dsimp [r]; field_simp [hα]; ring
        rw [hfac] at hmid_ge ⊢
        have hr_not_in : ¬ (w₀ < r ∧ r < w₁) := by
          intro hr_in
          have hr08 : 0 < r ∧ r < 8 := ⟨by linarith, by linarith⟩
          have hr_raw : r ∈ rawRoots := by
            refine List.mem_flatMap.mpr ⟨T, hT_mem, List.mem_flatMap.mpr ⟨e, he_mem, ?_⟩⟩
            exact List.mem_filterMap.mpr ⟨s, List.mem_finRange s, by simp [α, β, r, hα, hr08]⟩
          exact hw_nogap b r (Finset.mem_union_right _ (List.mem_toFinset.mpr hr_raw)) hr_in
        rcases le_or_gt r w₀ with hr_le | hr_gt
        · have hpos : 0 < v_mid - r := by linarith
          have hα_ge : 0 ≤ α := by nlinarith
          exact mul_nonneg hα_ge (by linarith)
        · have hr_ge : w₁ ≤ r := by by_contra hlt; exact hr_not_in ⟨hr_gt, lt_of_not_ge hlt⟩
          have hneg : v_mid - r < 0 := by linarith
          have hα_le : α ≤ 0 := by nlinarith
          exact mul_nonneg_of_nonpos_of_nonpos hα_le (by linarith)

    obtain ⟨h0_mid, h1_mid, h2_mid⟩ := (hTriHull_iff T hDT _).mp hmid_T
    have hAll_in_T : ∀ v ∈ Set.Icc w₀ w₁, sqPerimParam 1 v ∈ triHull2D T := by
      intro v hv
      exact (hTriHull_iff T hDT _).mpr
        ⟨hEdgeStayNonneg (T.2.1, T.2.2) (by simp [triEdgesList]) h0_mid v hv,
         hEdgeStayNonneg (T.2.2, T.1) (by simp [triEdgesList]) h1_mid v hv,
         hEdgeStayNonneg (T.1, T.2.1) (by simp [triEdgesList]) h2_mid v hv⟩

    obtain ⟨A_T, hEq_AT⟩ := hAff_Ψ T hT_mem
    have hdb_ne : d_b ≠ 0 := by
      intro h0
      have hΨ_eq : Ψ (sqPerimParam 1 w₀) = Ψ (sqPerimParam 1 w₁) :=
        (sub_eq_zero.mp h0).symm
      have hsq_eq : sqPerimParam 1 w₀ = sqPerimParam 1 w₁ :=
        hInj_Ψ (hSqPerim_max w₀ ⟨hw₀_ge0, by linarith⟩).2
               (hSqPerim_max w₁ ⟨by linarith, hw₁_le8⟩).2 hΨ_eq
      rcases lt_or_eq_of_le hw₁_le8 with hw₁_lt8 | hw₁_eq8
      · have hc := congrArg (fun p => (sqPerimCoord p.1 p.2).2) hsq_eq
        rw [hSqPerim_leftInv hw₀_ge0 (by linarith), hSqPerim_leftInv (by linarith) hw₁_lt8] at hc
        linarith
      · have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
        rw [hw₁_eq8, h80] at hsq_eq
        have hc := congrArg (fun p => (sqPerimCoord p.1 p.2).2) hsq_eq
        rw [hSqPerim_leftInv hw₀_ge0 (by linarith), hSqPerim_leftInv le_rfl (by norm_num)] at hc
        linarith
    have hddb_pos : 0 < inner ℝ d_b d_b :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hdb_ne))

    refine ⟨hw_diff_pos, hddb_pos, ?_⟩
    intro v hv
    let μ : ℝ := (v - w₀) / (w₁ - w₀)
    have hne : w₁ - w₀ ≠ 0 := ne_of_gt hw_diff_pos
    have hsq_comb : sqPerimParam 1 v = (1 - μ) • sqPerimParam 1 w₀ + μ • sqPerimParam 1 w₁ := by
      rw [hSqPerim_side s (by linarith [hv.1]) (by linarith [hv.2]),
          hSqPerim_side s hs_lo (by linarith),
          hSqPerim_side s (by linarith) hs_hi]
      have hv_eq : v = (1 - μ) * w₀ + μ * w₁ := by dsimp [μ]; field_simp [hne]; ring
      conv_lhs => rw [hv_eq]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hA_comb : A_T ((1 - μ) • sqPerimParam 1 w₀ + μ • sqPerimParam 1 w₁) =
        (1 - μ) • A_T (sqPerimParam 1 w₀) + μ • A_T (sqPerimParam 1 w₁) := by
      simpa only [AffineMap.lineMap_apply_module] using
        A_T.apply_lineMap (sqPerimParam 1 w₀) (sqPerimParam 1 w₁) μ
    rw [hEq_AT (hAll_in_T v hv), hsq_comb, hA_comb,
        ← hEq_AT (hAll_in_T w₀ ⟨le_rfl, le_of_lt hw_lt⟩),
        ← hEq_AT (hAll_in_T w₁ ⟨le_of_lt hw_lt, le_rfl⟩)]
    dsimp [p_b, d_b, μ]; rw [sub_smul, smul_sub, one_smul]; abel

  
  have hu_aff_pair : u_aff.Pairwise (· < ·) := List.IsChain.pairwise hu_aff_chain
  have hu_aff_bounds : ∀ x ∈ u_aff, 0 ≤ x ∧ x ≤ 8 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hGetLt := List.pairwise_iff_getElem.mp hu_aff_pair
    have h0_pos : 0 < u_aff.length := by omega
    have hL_lt : u_aff.length - 1 < u_aff.length := by omega
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hu_aff0 h0_pos]
      · exact le_of_lt ((hu_aff0 h0_pos) ▸ hGetLt 0 i h0_pos hi hpos)
    · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
      · exact le_of_lt ((hu_affL hL_lt) ▸ hGetLt i (u_aff.length - 1) hi hL_lt hlt)
      · simp only [heq]; rw [hu_affL hL_lt]

  let cornersList : List ℝ := [0, 2, 4, 6, 8]
  let U_set : Finset ℝ :=
    u_aff.toFinset ∪ ({0, 2, 4, 6, 8} : Finset ℝ) ∪
      (cornersList.map τ_inv).toFinset ∪ (w_brks.map τ_inv).toFinset
  have hU_bounds : ∀ x ∈ U_set, 0 ≤ x ∧ x ≤ 8 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h123 | hw_inv
    · rcases Finset.mem_union.mp h123 with h12 | hc_inv
      · rcases Finset.mem_union.mp h12 with hu | hc
        · exact hu_aff_bounds x (List.mem_toFinset.mp hu)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · rcases List.mem_map.mp (List.mem_toFinset.mp hc_inv) with ⟨c, hc, rfl⟩
        have hc_mem : c ∈ Set.Icc (0 : ℝ) 8 := by
          simp only [cornersList, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
        exact (hτ_right c hc_mem).1
    · rcases List.mem_map.mp (List.mem_toFinset.mp hw_inv) with ⟨w, hw, rfl⟩
      have hw_mem : w ∈ Set.Icc (0 : ℝ) 8 :=
        hW_bounds w ((Finset.mem_sort (· ≤ ·)).mp hw)
      exact (hτ_right w hw_mem).1

  let u_ref : List ℝ := U_set.sort (· ≤ ·)
  have h0_in_U : (0 : ℝ) ∈ U_set := by simp [U_set]
  have h8_in_U : (8 : ℝ) ∈ U_set := by simp [U_set]
  obtain ⟨hu_len2, hu_pair, hu_0, hu_L, hu_nogap⟩ := hSortProps U_set h0_in_U h8_in_U hU_bounds

  have hu_sector_props : ∀ r : Fin (u_ref.length - 1),
      let a := u_ref[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
      let b := u_ref[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
      0 ≤ a ∧ a < b ∧ b ≤ 8 ∧
      (∃ s : Fin 4, 2 * (s.val : ℝ) ≤ a ∧ b ≤ 2 * (s.val : ℝ) + 2) ∧
      (∃ s' : Fin 4, 2 * (s'.val : ℝ) ≤ τ a ∧ τ b ≤ 2 * (s'.val : ℝ) + 2) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, τ ((1 - lam) * a + lam * b) = (1 - lam) * τ a + lam * τ b) := by
    intro r a b
    have hab : a < b :=
      (List.pairwise_iff_getElem.mp hu_pair) r.val (r.val + 1) _ _ (Nat.lt_succ_self _)
    have ha0 : 0 ≤ a := (hU_bounds a ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hb8 : b ≤ 8 := (hU_bounds b ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) 8 := ⟨ha0, by linarith⟩
    have hb_Icc : b ∈ Set.Icc (0 : ℝ) 8 := ⟨by linarith, hb8⟩
    have hτab : τ a < τ b := hMono_τ ha_Icc hb_Icc hab
    have hτa0 : 0 ≤ τ a := (hτ_left a ha_Icc).1.1
    have hτb8 : τ b ≤ 8 := (hτ_left b hb_Icc).1.2

    have hs_src : ∃ s : Fin 4, 2 * (s.val : ℝ) ≤ a ∧ b ≤ 2 * (s.val : ℝ) + 2 :=
      hSideConfine ha0 hab hb8
        (hu_nogap r 2 (by simp [U_set]))
        (hu_nogap r 4 (by simp [U_set]))
        (hu_nogap r 6 (by simp [U_set]))

    have hNoGap_tgt : ∀ y ∈ Set.Icc (0 : ℝ) 8, τ_inv y ∈ U_set → ¬ (τ a < y ∧ y < τ b) := by
      intro y hy hinv_U ⟨hgt, hlt⟩
      obtain ⟨hinv_Icc, hτ_inv_eq⟩ := hτ_right y hy
      rw [← hτ_inv_eq] at hgt hlt
      have hgt' : a < τ_inv y := by
        by_contra hle; exact not_le_of_gt hgt (hMono_τ.monotoneOn hinv_Icc ha_Icc (le_of_not_gt hle))
      have hlt' : τ_inv y < b := by
        by_contra hge; exact not_le_of_gt hlt (hMono_τ.monotoneOn hb_Icc hinv_Icc (le_of_not_gt hge))
      exact hu_nogap r (τ_inv y) hinv_U ⟨hgt', hlt'⟩

    have hs_tgt : ∃ s' : Fin 4, 2 * (s'.val : ℝ) ≤ τ a ∧ τ b ≤ 2 * (s'.val : ℝ) + 2 := by
      have hc_in_U : ∀ c ∈ cornersList, τ_inv c ∈ U_set := by
        intro c hc
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map_of_mem hc)))
      exact hSideConfine hτa0 hτab hτb8
        (hNoGap_tgt 2 ⟨by norm_num, by norm_num⟩ (hc_in_U 2 (by simp [cornersList])))
        (hNoGap_tgt 4 ⟨by norm_num, by norm_num⟩ (hc_in_U 4 (by simp [cornersList])))
        (hNoGap_tgt 6 ⟨by norm_num, by norm_num⟩ (hc_in_U 6 (by simp [cornersList])))

    
    obtain ⟨m, hm_lo, hm_hi⟩ := hBoxInPart hu_aff2 hu_aff_pair hu_aff0 hu_affL ha0 hab hb8
      (fun p hp => hu_nogap r p
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hp)))))
    let A_u := u_aff[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _))
    let B_u := u_aff[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt)
    have hAB_lt : A_u < B_u :=
      (List.pairwise_iff_getElem.mp hu_aff_pair) m.val (m.val + 1) _ _ (Nat.lt_succ_self _)
    have hAB_pos : 0 < B_u - A_u := sub_pos.mpr hAB_lt
    have hAB_ne : B_u - A_u ≠ 0 := ne_of_gt hAB_pos
    have hβ_aff_ab : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        β_perim ((1 - lam) * a + lam * b) = (1 - lam) • β_perim a + lam • β_perim b := by
      intro lam ⟨hlam0, hlam1⟩
      let μ_a : ℝ := (a - A_u) / (B_u - A_u)
      let μ_b : ℝ := (b - A_u) / (B_u - A_u)
      let μ : ℝ := (1 - lam) * μ_a + lam * μ_b
      have hμa_Icc : μ_a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hAB_pos), (div_le_one hAB_pos).mpr (by linarith)⟩
      have hμb_Icc : μ_b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hAB_pos), (div_le_one hAB_pos).mpr (by linarith)⟩
      have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨add_nonneg (mul_nonneg (by linarith) hμa_Icc.1) (mul_nonneg hlam0 hμb_Icc.1),
         by nlinarith [hμa_Icc.2, hμb_Icc.2]⟩
      have ha_eq : a = (1 - μ_a) * A_u + μ_a * B_u := by dsimp [μ_a]; field_simp [hAB_ne]; ring
      have hb_eq : b = (1 - μ_b) * A_u + μ_b * B_u := by dsimp [μ_b]; field_simp [hAB_ne]; ring
      have hm_eq : (1 - lam) * a + lam * b = (1 - μ) * A_u + μ * B_u := by
        dsimp [μ]; rw [ha_eq, hb_eq]; ring
      rw [hm_eq, hu_aff_aff m μ hμ_Icc]
      conv_rhs => rw [ha_eq, hb_eq, hu_aff_aff m μ_a hμa_Icc, hu_aff_aff m μ_b hμb_Icc]
      dsimp [μ]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

    
    obtain ⟨b₀, hb₀_lo, hb₀_hi⟩ := hBoxInPart hw_len2 hw_pair hw_0 hw_L hτa0 hτab hτb8
      (fun w hw => hNoGap_tgt w (hW_bounds w ((Finset.mem_sort (· ≤ ·)).mp hw))
        (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hw))))
    let w₀ := w_brks[b₀.val]'(Nat.lt_of_lt_of_le b₀.isLt (Nat.sub_le _ _))
    let w₁ := w_brks[b₀.val + 1]'(Nat.add_lt_of_lt_sub b₀.isLt)
    let p_b := Ψ (sqPerimParam 1 w₀)
    let d_b := Ψ (sqPerimParam 1 w₁) - p_b
    obtain ⟨hw_diff_pos, hddb_pos, hψ_aff⟩ := hw_aff_ψ b₀
    have hw_diff_ne : w₁ - w₀ ≠ 0 := ne_of_gt hw_diff_pos
    have hddb_ne : inner ℝ d_b d_b ≠ 0 := ne_of_gt hddb_pos

    have hProjFormula : ∀ u ∈ Set.Icc a b,
        τ u = w₀ + (w₁ - w₀) * inner ℝ (β_perim u - p_b) d_b / inner ℝ d_b d_b := by
      rintro u ⟨hau, hub⟩
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 8 := ⟨by linarith, by linarith⟩
      have hτu_in : τ u ∈ Set.Icc w₀ w₁ :=
        ⟨le_trans hb₀_lo (hMono_τ.monotoneOn ha_Icc hu_Icc hau),
         le_trans (hMono_τ.monotoneOn hu_Icc hb_Icc hub) hb₀_hi⟩
      have hβ_eq : β_perim u = p_b + ((τ u - w₀) / (w₁ - w₀)) • d_b := by
        rw [← hSync_τ u hu_Icc]; exact hψ_aff (τ u) hτu_in
      rw [hβ_eq, add_sub_cancel_left, inner_smul_left]
      change τ u = w₀ + (w₁ - w₀) * ((starRingEnd ℝ ((τ u - w₀) / (w₁ - w₀))) * inner ℝ d_b d_b) /
          inner ℝ d_b d_b
      rw [RCLike.conj_to_real]
      field_simp [hw_diff_ne, hddb_ne]; ring

    refine ⟨ha0, hab, hb8, hs_src, hs_tgt, ?_⟩
    intro lam ⟨hlam0, hlam1⟩
    have hu_in : (1 - lam) * a + lam * b ∈ Set.Icc a b :=
      ⟨by nlinarith, by nlinarith⟩
    rw [hProjFormula _ hu_in, hProjFormula a ⟨le_rfl, le_of_lt hab⟩,
        hProjFormula b ⟨le_of_lt hab, le_rfl⟩, hβ_aff_ab lam ⟨hlam0, hlam1⟩]
    have hsub_comb : ((1 - lam) • β_perim a + lam • β_perim b) - p_b =
        (1 - lam) • (β_perim a - p_b) + lam • (β_perim b - p_b) := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub_comb, inner_add_left, inner_smul_left, inner_smul_left]
    change w₀ + (w₁ - w₀) * ((starRingEnd ℝ (1 - lam)) * inner ℝ (β_perim a - p_b) d_b +
        (starRingEnd ℝ lam) * inner ℝ (β_perim b - p_b) d_b) / inner ℝ d_b d_b = _
    rw [RCLike.conj_to_real, RCLike.conj_to_real]
    field_simp [hddb_ne]; ring

  
  
  
  have hSameSide : ∀ (s : Fin 4) {x y : ℝ},
      x < y → 2 * (s.val : ℝ) ≤ x → y ≤ 2 * (s.val : ℝ) + 2 →
      let a := sqPerimParam 1 x
      let b := sqPerimParam 1 y
      det2D a b = y - x ∧
      (∀ μ ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 ((1 - μ) * x + μ * y) = (1 - μ) • a + μ • b) ∧
      (∀ {c₁ c₂ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ →
        max (|(c₁ • a + c₂ • b).1|) (|(c₁ • a + c₂ • b).2|) = c₁ + c₂) := by
    rintro ⟨s_val, hs_lt⟩ x y hxy hx_lo hy_hi a b
    have ha_eq : a = sidePt ⟨s_val, hs_lt⟩ + x • sideDir ⟨s_val, hs_lt⟩ :=
      hSqPerim_side ⟨s_val, hs_lt⟩ hx_lo (by linarith)
    have hb_eq : b = sidePt ⟨s_val, hs_lt⟩ + y • sideDir ⟨s_val, hs_lt⟩ :=
      hSqPerim_side ⟨s_val, hs_lt⟩ (by linarith) hy_hi
    have hComb : ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 ((1 - μ) * x + μ * y) = (1 - μ) • a + μ • b := by
      rintro μ ⟨hμ0, hμ1⟩
      rw [hSqPerim_side ⟨s_val, hs_lt⟩ (by nlinarith) (by nlinarith), ha_eq, hb_eq]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    refine ⟨?_, hComb, ?_⟩
    · rw [ha_eq, hb_eq]
      interval_cases s_val <;> simp [sidePt, sideDir, det2D] <;> ring
    · intro c₁ c₂ hc₁ hc₂
      interval_cases s_val
      · simp only [Nat.cast_zero, mul_zero, zero_add] at hx_lo hy_hi
        have hp : c₁ • a + c₂ • b = (c₁ + c₂, c₁ * (-1 + x) + c₂ * (-1 + y)) := by
          rw [ha_eq, hb_eq]; ext <;> simp [sidePt, sideDir] <;> ring
        rw [hp]; dsimp only
        rw [abs_of_nonneg (add_nonneg hc₁ hc₂), max_eq_left]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · norm_num at hx_lo hy_hi
        have hp : c₁ • a + c₂ • b = (c₁ * (3 - x) + c₂ * (3 - y), c₁ + c₂) := by
          rw [ha_eq, hb_eq]; ext <;> simp [sidePt, sideDir] <;> ring
        rw [hp]; dsimp only
        rw [abs_of_nonneg (add_nonneg hc₁ hc₂), max_eq_right]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · norm_num at hx_lo hy_hi
        have hp : c₁ • a + c₂ • b = (-(c₁ + c₂), c₁ * (5 - x) + c₂ * (5 - y)) := by
          rw [ha_eq, hb_eq]; ext <;> simp [sidePt, sideDir] <;> ring
        rw [hp]; dsimp only
        rw [abs_neg, abs_of_nonneg (add_nonneg hc₁ hc₂), max_eq_left]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · norm_num at hx_lo hy_hi
        have hp : c₁ • a + c₂ • b = (c₁ * (-7 + x) + c₂ * (-7 + y), -(c₁ + c₂)) := by
          rw [ha_eq, hb_eq]; ext <;> simp [sidePt, sideDir] <;> ring
        rw [hp]; dsimp only
        rw [abs_neg, abs_of_nonneg (add_nonneg hc₁ hc₂), max_eq_right]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

  let G : ℝ × ℝ → ℝ × ℝ := fun q =>
    let ρ := max (|q.1|) (|q.2|)
    if ρ = 0 then (0, 0)
    else ρ • sqPerimParam 1 (τ ((sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2))

  let G_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    let ρ := max (|q.1|) (|q.2|)
    if ρ = 0 then (0, 0)
    else ρ • sqPerimParam 1 (τ_inv ((sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2))

  have hMax_G : ∀ q : ℝ × ℝ, max (|(G q).1|) (|(G q).2|) = max (|q.1|) (|q.2|) := by
    intro q
    let ρ := max (|q.1|) (|q.2|)
    change max (|(if ρ = 0 then (0, 0) else ρ • sqPerimParam 1 (τ ((sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2))).1|)
               (|(if ρ = 0 then (0, 0) else ρ • sqPerimParam 1 (τ ((sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2))).2|) = ρ
    by_cases hρ0 : ρ = 0
    · simp [hρ0]
    · rw [if_neg hρ0]
      have hρ_pos : 0 < ρ := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ0)
      let w : ℝ × ℝ := (q.1 / ρ, q.2 / ρ)
      have hw_max : max (|w.1|) (|w.2|) = 1 := by
        dsimp [w]
        rw [abs_div, abs_div, abs_of_pos hρ_pos, max_div_div_right (le_of_lt hρ_pos)]
        exact div_self hρ0
      obtain ⟨huw0, huw8, _⟩ := hSqPerim_rightInv hw_max
      have hτ_mem : τ ((sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2) ∈ Set.Icc (0 : ℝ) 8 :=
        (hτ_left _ ⟨huw0, le_of_lt huw8⟩).1
      have hp_max := (hSqPerim_max _ hτ_mem).1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hρ_pos,
        ← mul_max_of_nonneg _ _ (le_of_lt hρ_pos), hp_max, mul_one]

  have hPerim_G : ∀ u ∈ Set.Icc (0 : ℝ) 8, G (sqPerimParam 1 u) = sqPerimParam 1 (τ u) := by
    rintro u ⟨hu0, hu8⟩
    rcases lt_or_eq_of_le hu8 with hlt | rfl
    · have hm := (hSqPerim_max u ⟨hu0, le_of_lt hlt⟩).1
      dsimp only [G]
      simp only [hm, one_ne_zero, ↓reduceIte, div_one, one_smul]
      rw [hSqPerim_leftInv hu0 hlt]
    · have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
      rw [h80, hτ8, h80]
      have hm := (hSqPerim_max 0 ⟨le_rfl, by norm_num⟩).1
      dsimp only [G]
      simp only [hm, one_ne_zero, ↓reduceIte, div_one, one_smul]
      rw [hSqPerim_leftInv le_rfl (by norm_num), hτ0]

  
  let K : ℕ := u_ref.length - 1
  have hK_pos : 0 < K := by dsimp [K, u_ref]; omega

  let mkCramerLin : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    fun a b a' b' => {
      toFun := fun q => (det2D q b / det2D a b) • a' + (det2D a q / det2D a b) • b'
      map_add' := fun x y => by
        ext <;> simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      map_smul' := fun c x => by
        ext <;> simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply, Prod.fst_add, Prod.snd_add] <;> ring
    }

  have hCramerProps : ∀ {a b a' b' : ℝ × ℝ},
      0 < det2D a b → 0 < det2D a' b' →
      let L := mkCramerLin a b a' b'
      let L' := mkCramerLin a' b' a b
      L a = a' ∧ L b = b' ∧ L' a' = a ∧ L' b' = b ∧
      (∀ q : ℝ × ℝ, L' (L q) = q) ∧
      (∀ q' : ℝ × ℝ, L (L' q') = q') ∧
      (∀ u v : ℝ × ℝ, det2D (L' u) (L' v) = (det2D a b / det2D a' b') * det2D u v) := by
    intro a b a' b' hD hD' L L'
    have hD_ne : det2D a b ≠ 0 := ne_of_gt hD
    have hD'_ne : det2D a' b' ≠ 0 := ne_of_gt hD'
    have hself : ∀ x : ℝ × ℝ, det2D x x = 0 := fun x => by dsimp [det2D]; ring
    have hLa : L a = a' := by
      change (det2D a b / det2D a b) • a' + (det2D a a / det2D a b) • b' = a'
      rw [div_self hD_ne, hself, zero_div, one_smul, zero_smul, add_zero]
    have hLb : L b = b' := by
      change (det2D b b / det2D a b) • a' + (det2D a b / det2D a b) • b' = b'
      rw [hself, zero_div, div_self hD_ne, zero_smul, one_smul, zero_add]
    have hL'a : L' a' = a := by
      change (det2D a' b' / det2D a' b') • a + (det2D a' a' / det2D a' b') • b = a
      rw [div_self hD'_ne, hself, zero_div, one_smul, zero_smul, add_zero]
    have hL'b : L' b' = b := by
      change (det2D b' b' / det2D a' b') • a + (det2D a' b' / det2D a' b') • b = b
      rw [hself, zero_div, div_self hD'_ne, zero_smul, one_smul, zero_add]
    have hId : ∀ {x y : ℝ × ℝ}, det2D x y ≠ 0 → ∀ q : ℝ × ℝ,
        (det2D q y / det2D x y) • x + (det2D x q / det2D x y) • y = q := by
      intro x y hne q
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← mul_div_right_comm, ← add_div]
        rw [div_eq_iff hne]; dsimp [det2D]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← mul_div_right_comm, ← add_div]
        rw [div_eq_iff hne]; dsimp [det2D]; ring
    refine ⟨hLa, hLb, hL'a, hL'b, ?_, ?_, ?_⟩
    · intro q
      change L' ((det2D q b / det2D a b) • a' + (det2D a q / det2D a b) • b') = q
      rw [map_add, map_smul, map_smul, hL'a, hL'b]
      exact hId hD_ne q
    · intro q'
      change L ((det2D q' b' / det2D a' b') • a + (det2D a' q' / det2D a' b') • b) = q'
      rw [map_add, map_smul, map_smul, hLa, hLb]
      exact hId hD'_ne q'
    · intro u v
      let D' := det2D a' b'
      have hD'_eq : D' = a'.1 * b'.2 - a'.2 * b'.1 := rfl
      have hne' : D' ≠ 0 := hD'_ne
      change det2D ((det2D u b' / D') • a + (det2D a' u / D') • b)
                   ((det2D v b' / D') • a + (det2D a' v / D') • b) =
             (det2D a b / D') * det2D u v
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hne']
      rw [hD'_eq]; ring

  let u_pt : Fin K → ℝ := fun r => u_ref[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
  let u_nxt : Fin K → ℝ := fun r => u_ref[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
  let a_sec : Fin K → ℝ × ℝ := fun r => sqPerimParam 1 (u_pt r)
  let b_sec : Fin K → ℝ × ℝ := fun r => sqPerimParam 1 (u_nxt r)
  let a'_sec : Fin K → ℝ × ℝ := fun r => sqPerimParam 1 (τ (u_pt r))
  let b'_sec : Fin K → ℝ × ℝ := fun r => sqPerimParam 1 (τ (u_nxt r))
  let Δ_sec : Fin K → Set (ℝ × ℝ) := fun r => triHull2D ((0, 0), a_sec r, b_sec r)
  let Δ'_sec : Fin K → Set (ℝ × ℝ) := fun r => triHull2D ((0, 0), a'_sec r, b'_sec r)
  let L_sec : Fin K → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    fun r => mkCramerLin (a_sec r) (b_sec r) (a'_sec r) (b'_sec r)
  let L'_sec : Fin K → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    fun r => mkCramerLin (a'_sec r) (b'_sec r) (a_sec r) (b_sec r)

  have hSectorAll : ∀ r : Fin K,
      0 < det2D (a_sec r) (b_sec r) ∧
      0 < det2D (a'_sec r) (b'_sec r) ∧
      IsClosed (Δ_sec r) ∧
      Set.EqOn G (L_sec r) (Δ_sec r) ∧
      Set.EqOn G_inv (L'_sec r) (Δ'_sec r) ∧
      (L_sec r) '' (Δ_sec r) = Δ'_sec r ∧
      (L'_sec r) '' (Δ'_sec r) = Δ_sec r ∧
      (∀ q : ℝ × ℝ, L'_sec r (L_sec r q) = q) ∧
      (∀ q' : ℝ × ℝ, L_sec r (L'_sec r q') = q') ∧
      (∀ u v : ℝ × ℝ,
        det2D (L'_sec r u) (L'_sec r v) =
          (det2D (a_sec r) (b_sec r) / det2D (a'_sec r) (b'_sec r)) * det2D u v) := by
    intro r
    obtain ⟨hur0, hlt_r, hur8, ⟨s, hs_lo, hs_hi⟩, ⟨s', hs'_lo, hs'_hi⟩, hτ_aff_r⟩ :=
      hu_sector_props r
    have hτ_lt_r : τ (u_pt r) < τ (u_nxt r) :=
      hMono_τ ⟨hur0, by linarith⟩ ⟨by linarith, hur8⟩ hlt_r
    obtain ⟨hDr_eq, hComb_src, hMax_src⟩ := hSameSide s hlt_r hs_lo hs_hi
    obtain ⟨hD'r_eq, hComb_tgt, hMax_tgt⟩ := hSameSide s' hτ_lt_r hs'_lo hs'_hi
    have hDr : 0 < det2D (a_sec r) (b_sec r) := by dsimp [a_sec, b_sec]; linarith
    have hD'r : 0 < det2D (a'_sec r) (b'_sec r) := by dsimp [a'_sec, b'_sec]; linarith
    obtain ⟨hLa, hLb, hL'a, hL'b, hLL', hL'L, hDetScale⟩ := hCramerProps hDr hD'r
    change L_sec r (a_sec r) = a'_sec r at hLa
    change L_sec r (b_sec r) = b'_sec r at hLb
    change L'_sec r (a'_sec r) = a_sec r at hL'a
    change L'_sec r (b'_sec r) = b_sec r at hL'b
    have hL0 : L_sec r (0, 0) = (0, 0) := map_zero (L_sec r)
    have hL'0 : L'_sec r (0, 0) = (0, 0) := map_zero (L'_sec r)
    have hDr0 : 0 < det2D (a_sec r - (0, 0)) (b_sec r - (0, 0)) := by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, sub_zero]; exact hDr
    have hD'r0 : 0 < det2D (a'_sec r - (0, 0)) (b'_sec r - (0, 0)) := by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, sub_zero]; exact hD'r

    have hImg_L : (L_sec r) '' (Δ_sec r) = Δ'_sec r := by
      dsimp only [Δ_sec, Δ'_sec, triHull2D]
      rw [LinearMap.image_convexHull]
      simp only [Set.image_insert_eq, Set.image_singleton, hL0, hLa, hLb]
    have hImg_L' : (L'_sec r) '' (Δ'_sec r) = Δ_sec r := by
      dsimp only [Δ_sec, Δ'_sec, triHull2D]
      rw [LinearMap.image_convexHull]
      simp only [Set.image_insert_eq, Set.image_singleton, hL'0, hL'a, hL'b]

    have hEq_G : Set.EqOn G (L_sec r) (Δ_sec r) := by
      intro q hq
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, _, hq_bary⟩ :=
        hTriHull_bary ((0, 0), a_sec r, b_sec r) hDr0 q hq
      have hq_eq : q = c₁ • a_sec r + c₂ • b_sec r := by ext <;> simp [hq_bary]
      have hLq : L_sec r q = c₁ • a'_sec r + c₂ • b'_sec r := by
        rw [hq_eq, map_add, map_smul, map_smul, hLa, hLb]
      have hρ_eq : max (|q.1|) (|q.2|) = c₁ + c₂ := by
        rw [hq_eq]; exact hMax_src hc₁ hc₂
      rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with hρ0 | hρ_pos
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hq0 : q = (0, 0) := by ext <;> simp [hq_eq, hc₁0, hc₂0]
        have hG0 : G (0, 0) = (0, 0) := by dsimp [G]; simp
        rw [hq0, hG0, hL0]
      · have hρ_ne : c₁ + c₂ ≠ 0 := ne_of_gt hρ_pos
        let μ : ℝ := c₂ / (c₁ + c₂)
        have h1μ : 1 - μ = c₁ / (c₁ + c₂) := by dsimp [μ]; field_simp [hρ_ne]; ring
        have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hc₂ (le_of_lt hρ_pos), (div_le_one hρ_pos).mpr (by linarith)⟩
        let u_star : ℝ := (1 - μ) * u_pt r + μ * u_nxt r
        have hw_eq : (q.1 / (c₁ + c₂), q.2 / (c₁ + c₂)) = sqPerimParam 1 u_star := by
          dsimp [u_star]
          rw [hComb_src μ hμ_Icc, h1μ, hq_eq]
          dsimp only [μ, a_sec, b_sec, u_pt, u_nxt]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, add_div] <;> field_simp [hρ_ne] <;> ring
        have hw_fst : q.1 / (c₁ + c₂) = (sqPerimParam 1 u_star).1 := congrArg Prod.fst hw_eq
        have hw_snd : q.2 / (c₁ + c₂) = (sqPerimParam 1 u_star).2 := congrArg Prod.snd hw_eq
        have hu_star_lo : 0 ≤ u_star := by dsimp [u_star]; nlinarith [hμ_Icc.1, hμ_Icc.2]
        have hu_star_hi : u_star ≤ 8 := by dsimp [u_star]; nlinarith [hμ_Icc.1, hμ_Icc.2]
        dsimp only [G]
        rw [hρ_eq, if_neg hρ_ne, hw_fst, hw_snd]
        rcases lt_or_eq_of_le hu_star_hi with hlt8 | h_eq8
        · rw [hSqPerim_leftInv hu_star_lo hlt8]
          have hτ_u : τ u_star = (1 - μ) * τ (u_pt r) + μ * τ (u_nxt r) := hτ_aff_r μ hμ_Icc
          rw [hτ_u, hComb_tgt μ hμ_Icc, h1μ, hLq]
          dsimp only [μ, a'_sec, b'_sec]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> field_simp [hρ_ne] <;> ring
        · have h1μ_0 : 1 - μ = 0 := by
            by_contra hne0
            have hpos1 : 0 < 1 - μ := lt_of_le_of_ne (by linarith [hμ_Icc.2]) (Ne.symm hne0)
            have : u_star < 8 := by dsimp [u_star]; nlinarith [hμ_Icc.1]
            linarith
          have hμ1 : μ = 1 := by linarith
          have hc₁0 : c₁ = 0 := by
            have := h1μ; rw [h1μ_0] at this; exact (div_eq_zero_iff.mp this.symm).resolve_right hρ_ne
          have hunxt_8 : u_nxt r = 8 := by dsimp [u_star] at h_eq8; rw [h1μ_0, hμ1] at h_eq8; linarith
          have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
          rw [h_eq8, h80, hSqPerim_leftInv le_rfl (by norm_num), hτ0, hLq, hc₁0]
          dsimp [b'_sec]
          rw [hunxt_8, hτ8, h80]
          ext <;> simp

    have hEq_Ginv : Set.EqOn G_inv (L'_sec r) (Δ'_sec r) := by
      intro q' hq'
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, _, hq'_bary⟩ :=
        hTriHull_bary ((0, 0), a'_sec r, b'_sec r) hD'r0 q' hq'
      have hq'_eq : q' = c₁ • a'_sec r + c₂ • b'_sec r := by ext <;> simp [hq'_bary]
      have hL'q : L'_sec r q' = c₁ • a_sec r + c₂ • b_sec r := by
        rw [hq'_eq, map_add, map_smul, map_smul, hL'a, hL'b]
      have hρ_eq : max (|q'.1|) (|q'.2|) = c₁ + c₂ := by
        rw [hq'_eq]; exact hMax_tgt hc₁ hc₂
      rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with hρ0 | hρ_pos
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hq'0 : q' = (0, 0) := by ext <;> simp [hq'_eq, hc₁0, hc₂0]
        have hGinv0 : G_inv (0, 0) = (0, 0) := by dsimp [G_inv]; simp
        rw [hq'0, hGinv0, hL'0]
      · have hρ_ne : c₁ + c₂ ≠ 0 := ne_of_gt hρ_pos
        let μ : ℝ := c₂ / (c₁ + c₂)
        have h1μ : 1 - μ = c₁ / (c₁ + c₂) := by dsimp [μ]; field_simp [hρ_ne]; ring
        have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hc₂ (le_of_lt hρ_pos), (div_le_one hρ_pos).mpr (by linarith)⟩
        let u_star : ℝ := (1 - μ) * u_pt r + μ * u_nxt r
        let v_star : ℝ := (1 - μ) * τ (u_pt r) + μ * τ (u_nxt r)
        have hv_eq_τ : v_star = τ u_star := (hτ_aff_r μ hμ_Icc).symm
        have hu_star_Icc : u_star ∈ Set.Icc (0 : ℝ) 8 :=
          ⟨by dsimp [u_star]; nlinarith [hμ_Icc.1, hμ_Icc.2],
           by dsimp [u_star]; nlinarith [hμ_Icc.1, hμ_Icc.2]⟩
        have hτinv_v : τ_inv v_star = u_star := by
          rw [hv_eq_τ]; exact (hτ_left u_star hu_star_Icc).2
        have hw_eq : (q'.1 / (c₁ + c₂), q'.2 / (c₁ + c₂)) = sqPerimParam 1 v_star := by
          dsimp [v_star]
          rw [hComb_tgt μ hμ_Icc, h1μ, hq'_eq]
          dsimp only [μ, a'_sec, b'_sec]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, add_div] <;> field_simp [hρ_ne] <;> ring
        have hw_fst : q'.1 / (c₁ + c₂) = (sqPerimParam 1 v_star).1 := congrArg Prod.fst hw_eq
        have hw_snd : q'.2 / (c₁ + c₂) = (sqPerimParam 1 v_star).2 := congrArg Prod.snd hw_eq
        have hv_star_lo : 0 ≤ v_star := by
          rw [hv_eq_τ]; exact (hτ_left u_star hu_star_Icc).1.1
        have hv_star_hi : v_star ≤ 8 := by
          rw [hv_eq_τ]; exact (hτ_left u_star hu_star_Icc).1.2
        dsimp only [G_inv]
        rw [hρ_eq, if_neg hρ_ne, hw_fst, hw_snd]
        rcases lt_or_eq_of_le hv_star_hi with hlt8 | h_eq8
        · rw [hSqPerim_leftInv hv_star_lo hlt8, hτinv_v]
          dsimp only [u_star]
          rw [hComb_src μ hμ_Icc, h1μ, hL'q]
          dsimp only [μ, a_sec, b_sec, u_pt, u_nxt]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> field_simp [hρ_ne] <;> ring
        · have h1μ_0 : 1 - μ = 0 := by
            by_contra hne0
            have hpos1 : 0 < 1 - μ := lt_of_le_of_ne (by linarith [hμ_Icc.2]) (Ne.symm hne0)
            have hτnxt_le8 : τ (u_nxt r) ≤ 8 := (hτ_left _ ⟨by linarith, hur8⟩).1.2
            have : v_star < 8 := by dsimp [v_star]; nlinarith [hμ_Icc.1]
            linarith
          have hμ1 : μ = 1 := by linarith
          have hc₁0 : c₁ = 0 := by
            have := h1μ; rw [h1μ_0] at this; exact (div_eq_zero_iff.mp this.symm).resolve_right hρ_ne
          have hunxt_8 : u_nxt r = 8 := by
            have hτnxt_8 : τ (u_nxt r) = 8 := by
              dsimp [v_star] at h_eq8; rw [h1μ_0, hμ1] at h_eq8; linarith
            rw [← hτ8] at hτnxt_8
            exact hMono_τ.injOn ⟨by linarith, hur8⟩ ⟨by norm_num, le_rfl⟩ hτnxt_8
          have h80 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hSqPerim_period 0
          have hτinv0 : τ_inv 0 = 0 := by
            have := (hτ_left 0 ⟨le_rfl, by norm_num⟩).2; rwa [hτ0] at this
          rw [h_eq8, h80, hSqPerim_leftInv le_rfl (by norm_num), hτinv0, hL'q, hc₁0]
          dsimp [b_sec]
          rw [hunxt_8, h80]
          ext <;> simp

    exact ⟨hDr, hD'r, hTriHull_closed _ hDr0, hEq_G, hEq_Ginv, hImg_L, hImg_L', hLL', hL'L, hDetScale⟩

  
  have hConvSq1 : Convex ℝ (closedSquare2 1) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
                                        (mul_le_mul_of_nonneg_left hy1 hb)
        _ = 1 := by linarith
    · calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx2 ha)
                                        (mul_le_mul_of_nonneg_left hy2 hb)
        _ = 1 := by linarith

  have hUnion_Δ : closedSquare2 1 = ⋃ r : Fin K, Δ_sec r := by
    apply Set.Subset.antisymm
    · intro q hq
      let ρ := max (|q.1|) (|q.2|)
      have hρ_le1 : ρ ≤ 1 := max_le hq.1 hq.2
      by_cases hρ0 : ρ = 0
      · have hq0 : q = (0, 0) := by
          have h1 : |q.1| ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hρ0)
          have h2 : |q.2| ≤ 0 := le_trans (le_max_right _ _) (le_of_eq hρ0)
          exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
        rw [Set.mem_iUnion]
        refine ⟨⟨0, hK_pos⟩, ?_⟩
        rw [hq0]; exact subset_convexHull ℝ _ (by simp)
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ0)
        let w : ℝ × ℝ := (q.1 / ρ, q.2 / ρ)
        have hw_max : max (|w.1|) (|w.2|) = 1 := by
          dsimp [w]
          rw [abs_div, abs_div, abs_of_pos hρ_pos, max_div_div_right (le_of_lt hρ_pos)]
          exact div_self hρ0
        obtain ⟨huw0, huw8, hw_param⟩ := hSqPerim_rightInv hw_max
        let u_w := (sqPerimCoord (q.1 / ρ) (q.2 / ρ)).2
        
        let S : Finset (Fin K) := Finset.univ.filter (fun r : Fin K => u_pt r ≤ u_w)
        have hSne : S.Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp [u_pt]; rw [hu_0 (by omega)]; exact huw0⟩⟩
        let r := S.max' hSne
        have hr_lo : u_pt r ≤ u_w := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hr_hi : u_w ≤ u_nxt r := by
          by_cases hr1 : r.val + 1 < K
          · by_contra hgt
            have hmem : (⟨r.val + 1, hr1⟩ : Fin K) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_not_ge hgt)⟩
            have hmax := Finset.le_max' S ⟨r.val + 1, hr1⟩ hmem
            change r.val + 1 ≤ r.val at hmax; omega
          · have hr_eq : r.val + 1 = u_ref.length - 1 := by dsimp [K] at hr1 ⊢; omega
            dsimp [u_nxt]; simp only [hr_eq]; rw [hu_L (by omega)]; exact le_of_lt huw8
        obtain ⟨_, hlt_r, _, ⟨s, hs_lo, hs_hi⟩, _, _⟩ := hu_sector_props r
        obtain ⟨_, hComb_src, _⟩ := hSameSide s hlt_r hs_lo hs_hi
        let μ : ℝ := (u_w - u_pt r) / (u_nxt r - u_pt r)
        have hdiff_pos : 0 < u_nxt r - u_pt r := sub_pos.mpr hlt_r
        have hdiff_ne : u_nxt r - u_pt r ≠ 0 := ne_of_gt hdiff_pos
        have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt hdiff_pos), (div_le_one hdiff_pos).mpr (by linarith)⟩
        have huw_comb : (1 - μ) * u_pt r + μ * u_nxt r = u_w := by
          dsimp [μ]; field_simp [hdiff_ne]; ring
        have hw_comb : (q.1 / ρ, q.2 / ρ) = (1 - μ) • a_sec r + μ • b_sec r := by
          change w = (1 - μ) • a_sec r + μ • b_sec r
          rw [← hw_param]
          change sqPerimParam 1 u_w = (1 - μ) • a_sec r + μ • b_sec r
          rw [← huw_comb]; exact hComb_src μ hμ_Icc
        have hq_bary : q = (1 - ρ) • ((0 : ℝ), (0 : ℝ)) + (ρ * (1 - μ)) • a_sec r + (ρ * μ) • b_sec r := by
          have hq_ρ : q = ρ • (q.1 / ρ, q.2 / ρ) := by
            ext <;> dsimp <;> exact (mul_div_cancel₀ _ hρ0).symm
          rw [hq_ρ, hw_comb]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        rw [Set.mem_iUnion]
        refine ⟨r, ?_⟩
        rw [hq_bary]
        exact hBaryMem (0, 0) (a_sec r) (b_sec r)
          (by linarith) (mul_nonneg (le_of_lt hρ_pos) (by linarith [hμ_Icc.2]))
          (mul_nonneg (le_of_lt hρ_pos) hμ_Icc.1) (by ring)
    · refine Set.iUnion_subset (fun r => convexHull_min ?_ hConvSq1)
      obtain ⟨hur0, _, hur8, _⟩ := hu_sector_props r
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨by norm_num, by norm_num⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (hSqPerim_max _ ⟨hur0, by linarith⟩).2
        · rw [Set.mem_singleton_iff.mp hx]
          exact (hSqPerim_max _ ⟨by linarith, hur8⟩).2

  have hUnion_Δ' : closedSquare2 1 = ⋃ r : Fin K, Δ'_sec r := by
    apply Set.Subset.antisymm
    · intro q' hq'
      let ρ := max (|q'.1|) (|q'.2|)
      have hρ_le1 : ρ ≤ 1 := max_le hq'.1 hq'.2
      by_cases hρ0 : ρ = 0
      · have hq0 : q' = (0, 0) := by
          have h1 : |q'.1| ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hρ0)
          have h2 : |q'.2| ≤ 0 := le_trans (le_max_right _ _) (le_of_eq hρ0)
          exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
        rw [Set.mem_iUnion]
        refine ⟨⟨0, hK_pos⟩, ?_⟩
        rw [hq0]; exact subset_convexHull ℝ _ (by simp)
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ0)
        let w : ℝ × ℝ := (q'.1 / ρ, q'.2 / ρ)
        have hw_max : max (|w.1|) (|w.2|) = 1 := by
          dsimp [w]
          rw [abs_div, abs_div, abs_of_pos hρ_pos, max_div_div_right (le_of_lt hρ_pos)]
          exact div_self hρ0
        obtain ⟨hvw0, hvw8, hw_param⟩ := hSqPerim_rightInv hw_max
        let v_w := (sqPerimCoord (q'.1 / ρ) (q'.2 / ρ)).2
        let S : Finset (Fin K) := Finset.univ.filter (fun r : Fin K => τ (u_pt r) ≤ v_w)
        have hSne : S.Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp [u_pt]; rw [hu_0 (by omega), hτ0]; exact hvw0⟩⟩
        let r := S.max' hSne
        have hr_lo : τ (u_pt r) ≤ v_w := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hr_hi : v_w ≤ τ (u_nxt r) := by
          by_cases hr1 : r.val + 1 < K
          · by_contra hgt
            have hmem : (⟨r.val + 1, hr1⟩ : Fin K) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_not_ge hgt)⟩
            have hmax := Finset.le_max' S ⟨r.val + 1, hr1⟩ hmem
            change r.val + 1 ≤ r.val at hmax; omega
          · have hr_eq : r.val + 1 = u_ref.length - 1 := by dsimp [K] at hr1 ⊢; omega
            dsimp [u_nxt]; simp only [hr_eq]; rw [hu_L (by omega), hτ8]; exact le_of_lt hvw8
        obtain ⟨hur0, hlt_r, hur8, _, ⟨s', hs'_lo, hs'_hi⟩, _⟩ := hu_sector_props r
        have hτ_lt_r : τ (u_pt r) < τ (u_nxt r) :=
          hMono_τ ⟨hur0, by linarith⟩ ⟨by linarith, hur8⟩ hlt_r
        obtain ⟨_, hComb_tgt, _⟩ := hSameSide s' hτ_lt_r hs'_lo hs'_hi
        let μ : ℝ := (v_w - τ (u_pt r)) / (τ (u_nxt r) - τ (u_pt r))
        have hdiff_pos : 0 < τ (u_nxt r) - τ (u_pt r) := sub_pos.mpr hτ_lt_r
        have hdiff_ne : τ (u_nxt r) - τ (u_pt r) ≠ 0 := ne_of_gt hdiff_pos
        have hμ_Icc : μ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt hdiff_pos), (div_le_one hdiff_pos).mpr (by linarith)⟩
        have hvw_comb : (1 - μ) * τ (u_pt r) + μ * τ (u_nxt r) = v_w := by
          dsimp [μ]; field_simp [hdiff_ne]; ring
        have hw_comb : (q'.1 / ρ, q'.2 / ρ) = (1 - μ) • a'_sec r + μ • b'_sec r := by
          change w = (1 - μ) • a'_sec r + μ • b'_sec r
          rw [← hw_param]
          change sqPerimParam 1 v_w = (1 - μ) • a'_sec r + μ • b'_sec r
          rw [← hvw_comb]; exact hComb_tgt μ hμ_Icc
        have hq'_bary : q' = (1 - ρ) • ((0 : ℝ), (0 : ℝ)) + (ρ * (1 - μ)) • a'_sec r + (ρ * μ) • b'_sec r := by
          have hq'_ρ : q' = ρ • (q'.1 / ρ, q'.2 / ρ) := by
            ext <;> dsimp <;> exact (mul_div_cancel₀ _ hρ0).symm
          rw [hq'_ρ, hw_comb]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        rw [Set.mem_iUnion]
        refine ⟨r, ?_⟩
        rw [hq'_bary]
        exact hBaryMem (0, 0) (a'_sec r) (b'_sec r)
          (by linarith) (mul_nonneg (le_of_lt hρ_pos) (by linarith [hμ_Icc.2]))
          (mul_nonneg (le_of_lt hρ_pos) hμ_Icc.1) (by ring)
    · refine Set.iUnion_subset (fun r => convexHull_min ?_ hConvSq1)
      obtain ⟨hur0, _, hur8, _⟩ := hu_sector_props r
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨by norm_num, by norm_num⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (hSqPerim_max _ (hτ_left _ ⟨hur0, by linarith⟩).1).2
        · rw [Set.mem_singleton_iff.mp hx]
          exact (hSqPerim_max _ (hτ_left _ ⟨by linarith, hur8⟩).1).2

  have hCont_G : ContinuousOn G (closedSquare2 1) := by
    rw [hUnion_Δ]
    refine (locallyFinite_of_finite Δ_sec).continuousOn_iUnion
      (fun r => (hSectorAll r).2.2.1) (fun r => ?_)
    exact (LinearMap.continuous_of_finiteDimensional (L_sec r)).continuousOn.congr
      (fun q hq => (hSectorAll r).2.2.2.1 hq)

  have hLeft_G : ∀ q ∈ closedSquare2 1, G_inv (G q) = q := by
    intro q hq
    rw [hUnion_Δ, Set.mem_iUnion] at hq
    rcases hq with ⟨r, hqr⟩
    obtain ⟨_, _, _, hEqG, hEqGinv, hImgL, _, hLL', _⟩ := hSectorAll r
    have hGq : G q = L_sec r q := hEqG hqr
    have hLq_mem : L_sec r q ∈ Δ'_sec r := by rw [← hImgL]; exact Set.mem_image_of_mem _ hqr
    rw [hGq, hEqGinv hLq_mem, hLL']

  have hRight_G : ∀ q' ∈ closedSquare2 1, G_inv q' ∈ closedSquare2 1 ∧ G (G_inv q') = q' := by
    intro q' hq'
    rw [hUnion_Δ', Set.mem_iUnion] at hq'
    rcases hq' with ⟨r, hq'r⟩
    obtain ⟨_, _, _, hEqG, hEqGinv, _, hImgL', _, hL'L, _⟩ := hSectorAll r
    have hGinvq : G_inv q' = L'_sec r q' := hEqGinv hq'r
    have hL'q_mem : L'_sec r q' ∈ Δ_sec r := by rw [← hImgL']; exact Set.mem_image_of_mem _ hq'r
    refine ⟨?_, ?_⟩
    · rw [hGinvq, hUnion_Δ, Set.mem_iUnion]; exact ⟨r, hL'q_mem⟩
    · rw [hGinvq, hEqG hL'q_mem, hL'L]

  have hMaps_G : Set.MapsTo G (closedSquare2 1) (closedSquare2 1) := by
    intro q hq
    have hm := hMax_G q
    have hle : max (|q.1|) (|q.2|) ≤ 1 := max_le hq.1 hq.2
    rw [← hm] at hle
    exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

  have hInj_G : Set.InjOn G (closedSquare2 1) :=
    fun q₁ hq₁ q₂ hq₂ hEq => by rw [← hLeft_G q₁ hq₁, ← hLeft_G q₂ hq₂, hEq]

  have hImg_G : G '' closedSquare2 1 = closedSquare2 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩; exact hMaps_G hq
    · intro q' hq'; exact ⟨G_inv q', (hRight_G q' hq').1, (hRight_G q' hq').2⟩

  
  let stepEdge : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun e T =>
      let v₁ := edgeFn e.1 e.2 T.2.1
      let v₂ := edgeFn e.1 e.2 T.2.2
      if v₁ * v₂ < 0 then
        let t := v₁ / (v₁ - v₂)
        let m := (1 - t) • T.2.1 + t • T.2.2
        [(T.2.1, m, T.1), (m, T.2.2, T.1)]
      else
        [(T.2.1, T.2.2, T.1)]

  have hStepEdge : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ T' ∈ stepEdge e T, 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1)) ∧
      triHull2D T = {q : ℝ × ℝ | ∃ T' ∈ stepEdge e T, q ∈ triHull2D T'} ∧
      (∀ T' ∈ stepEdge e T, 0 ≤ edgeFn e.1 e.2 T'.1 * edgeFn e.1 e.2 T'.2.1) ∧
      (0 ≤ edgeFn e.1 e.2 T.1 * edgeFn e.1 e.2 T.2.1 →
        ∀ T' ∈ stepEdge e T, 0 ≤ edgeFn e.1 e.2 T'.2.2 * edgeFn e.1 e.2 T'.1) ∧
      (0 ≤ edgeFn e.1 e.2 T.2.2 * edgeFn e.1 e.2 T.1 →
        ∀ T' ∈ stepEdge e T, 0 ≤ edgeFn e.1 e.2 T'.2.1 * edgeFn e.1 e.2 T'.2.2) := by
    rintro e ⟨p₀, p₁, p₂⟩ hD
    let v₁ := edgeFn e.1 e.2 p₁
    let v₂ := edgeFn e.1 e.2 p₂
    dsimp only [stepEdge]
    by_cases hopp : v₁ * v₂ < 0
    · rw [if_pos hopp]
      let t : ℝ := v₁ / (v₁ - v₂)
      let m : ℝ × ℝ := (1 - t) • p₁ + t • p₂
      have h_cases : (v₁ < 0 ∧ 0 < v₂) ∨ (0 < v₁ ∧ v₂ < 0) := by
        rcases lt_trichotomy v₁ 0 with hv1_neg | h0 | hv1_pos
        · exact Or.inl ⟨hv1_neg, by nlinarith⟩
        · exfalso; rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
        · exact Or.inr ⟨hv1_pos, by nlinarith⟩
      have hdiff_ne : v₁ - v₂ ≠ 0 := by
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have h1t_eq : 1 - t = -v₂ / (v₁ - v₂) := by dsimp [t]; field_simp [hdiff_ne]; ring
      have ht_pos : 0 < t := by
        dsimp [t]
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos_of_neg_of_neg h1 (by linarith)
        · exact div_pos h1 (by linarith)
      have h1t_pos : 0 < 1 - t := by
        rw [h1t_eq]
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact div_pos (by linarith) (by linarith)
      have hAff_m : edgeFn e.1 e.2 m = (1 - t) * v₁ + t * v₂ := by
        dsimp [m, v₁, v₂, edgeFn, det2D]; ring
      have hm_zero : edgeFn e.1 e.2 m = 0 := by
        rw [hAff_m, h1t_eq]; dsimp [t]; field_simp [hdiff_ne]; ring
      have hdet1 : 0 < det2D (m - p₁) (p₀ - p₁) := by
        have hid : det2D (m - p₁) (p₀ - p₁) = t * det2D (p₁ - p₀) (p₂ - p₀) := by
          dsimp [m, det2D]; ring
        rw [hid]; exact mul_pos ht_pos hD
      have hdet2 : 0 < det2D (p₂ - m) (p₀ - m) := by
        have hid : det2D (p₂ - m) (p₀ - m) = (1 - t) * det2D (p₁ - p₀) (p₂ - p₀) := by
          dsimp [m, det2D]; ring
        rw [hid]; exact mul_pos h1t_pos hD
      have hw₀_eq : ∀ {w₀ w₁ w₂ : ℝ}, w₀ + w₁ + w₂ = 1 → w₀ = 1 - w₁ - w₂ := fun h => by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro T' hT'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
        rcases hT' with rfl | rfl
        · exact hdet1
        · exact hdet2
      · apply Set.Subset.antisymm
        · intro q hq
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hq_eq⟩ := hTriHull_bary (p₀, p₁, p₂) hD q hq
          simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left]
          rcases le_total ((1 - t) * w₂) (t * w₁) with hle | hge
          · left
            have ht_ne : t ≠ 0 := ne_of_gt ht_pos
            let α₁ := (t * w₁ - (1 - t) * w₂) / t
            let α₂ := w₂ / t
            have hq1 : q = α₁ • p₁ + α₂ • m + w₀ • p₀ := by
              rw [hq_eq]; dsimp [α₁, α₂, m]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> field_simp [ht_ne] <;> ring
            rw [hq1]
            exact hBaryMem p₁ m p₀ (div_nonneg (by linarith) (le_of_lt ht_pos))
              (div_nonneg hw₂ (le_of_lt ht_pos)) hw₀
              (by dsimp [α₁, α₂]; rw [hw₀_eq hwsum]; field_simp [ht_ne]; ring)
          · right
            have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
            let β₁ := w₁ / (1 - t)
            let β₂ := ((1 - t) * w₂ - t * w₁) / (1 - t)
            have hq2 : q = β₁ • m + β₂ • p₂ + w₀ • p₀ := by
              rw [hq_eq]; dsimp [β₁, β₂, m]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> field_simp [h1t_ne] <;> ring
            rw [hq2]
            exact hBaryMem m p₂ p₀ (div_nonneg hw₁ (le_of_lt h1t_pos))
              (div_nonneg (by linarith) (le_of_lt h1t_pos)) hw₀
              (by dsimp [β₁, β₂]; rw [hw₀_eq hwsum]; field_simp [h1t_ne]; ring)
        · rintro q ⟨T', hT', hqT'⟩
          have hm_mem : m ∈ triHull2D (p₀, p₁, p₂) := by
            have hm_eq : m = (0 : ℝ) • p₀ + (1 - t) • p₁ + t • p₂ := by ext <;> simp [m]
            rw [hm_eq]
            exact hBaryMem p₀ p₁ p₂ le_rfl (le_of_lt h1t_pos) (le_of_lt ht_pos) (by ring)
          have hp₀_mem : p₀ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
          have hp₁_mem : p₁ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
          have hp₂_mem : p₂ ∈ triHull2D (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
          have hconv := convex_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
          rcases hT' with rfl | rfl
          · refine convexHull_min ?_ hconv hqT'
            intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · refine convexHull_min ?_ hconv hqT'
            intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
      · intro T' hT'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
        rcases hT' with rfl | rfl
        · change 0 ≤ edgeFn e.1 e.2 p₁ * edgeFn e.1 e.2 m; rw [hm_zero, mul_zero]
        · change 0 ≤ edgeFn e.1 e.2 m * edgeFn e.1 e.2 p₂; rw [hm_zero, zero_mul]
      · intro h01 T' hT'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
        rcases hT' with rfl | rfl
        · exact h01
        · change 0 ≤ edgeFn e.1 e.2 p₀ * edgeFn e.1 e.2 m; rw [hm_zero, mul_zero]
      · intro h20 T' hT'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
        rcases hT' with rfl | rfl
        · change 0 ≤ edgeFn e.1 e.2 m * edgeFn e.1 e.2 p₀; rw [hm_zero, zero_mul]
        · exact h20
    · rw [if_neg hopp]
      have h12 : 0 ≤ v₁ * v₂ := not_lt.mp hopp
      have hrot_det : det2D (p₂ - p₁) (p₀ - p₁) = det2D (p₁ - p₀) (p₂ - p₀) := by
        dsimp [det2D]; ring
      have hrot_hull : triHull2D (p₁, p₂, p₀) = triHull2D (p₀, p₁, p₂) := by
        dsimp [triHull2D]; congr 1; ext x; simp [or_comm, or_left_comm]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro T' hT'; rw [List.mem_singleton.mp hT']; dsimp; linarith
      · ext q; simp [hrot_hull]
      · intro T' hT'; rw [List.mem_singleton.mp hT']; exact h12
      · intro h01 T' hT'; rw [List.mem_singleton.mp hT']; exact h01
      · intro h20 T' hT'; rw [List.mem_singleton.mp hT']; exact h20

  let cutOneEdge : ((ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun e S => ((S.flatMap (stepEdge e)).flatMap (stepEdge e)).flatMap (stepEdge e)

  let carrier2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set (ℝ × ℝ) :=
    fun S => {q | ∃ T ∈ S, q ∈ triHull2D T}

  have hStepList : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)) (S : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ T ∈ S, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      let S₁ := S.flatMap (stepEdge e)
      (∀ T' ∈ S₁, 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1)) ∧
      carrier2D S₁ = carrier2D S ∧
      (∀ T' ∈ S₁, ∃ T ∈ S, triHull2D T' ⊆ triHull2D T) := by
    intro e S hPos S₁
    refine ⟨?_, ?_, ?_⟩
    · intro T' hT'
      obtain ⟨T, hT, hstep⟩ := List.mem_flatMap.mp hT'
      exact (hStepEdge e T (hPos T hT)).1 T' hstep
    · ext q
      simp only [carrier2D, S₁, Set.mem_setOf_eq, List.mem_flatMap]
      constructor
      · rintro ⟨T', ⟨T, hT, hstep⟩, hq⟩
        refine ⟨T, hT, ?_⟩
        rw [(hStepEdge e T (hPos T hT)).2.1]
        exact ⟨T', hstep, hq⟩
      · rintro ⟨T, hT, hq⟩
        rw [(hStepEdge e T (hPos T hT)).2.1] at hq
        rcases hq with ⟨T', hstep, hq'⟩
        exact ⟨T', ⟨T, hT, hstep⟩, hq'⟩
    · intro T' hT'
      obtain ⟨T, hT, hstep⟩ := List.mem_flatMap.mp hT'
      refine ⟨T, hT, fun q hq => ?_⟩
      rw [(hStepEdge e T (hPos T hT)).2.1]
      exact ⟨T', hstep, hq⟩

  have hCutOneEdge : ∀ (e : (ℝ × ℝ) × (ℝ × ℝ)) (S : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ T ∈ S, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      let S' := cutOneEdge e S
      (∀ T' ∈ S', 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1)) ∧
      carrier2D S' = carrier2D S ∧
      (∀ T' ∈ S', ∃ T ∈ S, triHull2D T' ⊆ triHull2D T) ∧
      (∀ T' ∈ S', (∀ q ∈ triHull2D T', edgeFn e.1 e.2 q ≤ 0) ∨
                  (∀ q ∈ triHull2D T', 0 ≤ edgeFn e.1 e.2 q)) := by
    intro e S hPos0 S'
    let S₁ := S.flatMap (stepEdge e)
    let S₂ := S₁.flatMap (stepEdge e)
    obtain ⟨hPos1, hCar1, hSub1⟩ := hStepList e S hPos0
    obtain ⟨hPos2, hCar2, hSub2⟩ := hStepList e S₁ hPos1
    obtain ⟨hPos3, hCar3, hSub3⟩ := hStepList e S₂ hPos2
    refine ⟨hPos3, hCar3.trans (hCar2.trans hCar1), ?_, ?_⟩
    · intro T₃ hT₃
      obtain ⟨T₂, hT₂, hsub23⟩ := hSub3 T₃ hT₃
      obtain ⟨T₁, hT₁, hsub12⟩ := hSub2 T₂ hT₂
      obtain ⟨T₀, hT₀, hsub01⟩ := hSub1 T₁ hT₁
      exact ⟨T₀, hT₀, hsub23.trans (hsub12.trans hsub01)⟩
    · intro T₃ hT₃
      obtain ⟨T₂, hT₂, hs3⟩ := List.mem_flatMap.mp hT₃
      obtain ⟨T₁, hT₁, hs2⟩ := List.mem_flatMap.mp hT₂
      obtain ⟨T₀, hT₀, hs1⟩ := List.mem_flatMap.mp hT₁
      have hp1_01 : 0 ≤ edgeFn e.1 e.2 T₁.1 * edgeFn e.1 e.2 T₁.2.1 :=
        (hStepEdge e T₀ (hPos0 T₀ hT₀)).2.2.1 T₁ hs1
      have hp2_01 : 0 ≤ edgeFn e.1 e.2 T₂.1 * edgeFn e.1 e.2 T₂.2.1 :=
        (hStepEdge e T₁ (hPos1 T₁ hT₁)).2.2.1 T₂ hs2
      have hp2_20 : 0 ≤ edgeFn e.1 e.2 T₂.2.2 * edgeFn e.1 e.2 T₂.1 :=
        (hStepEdge e T₁ (hPos1 T₁ hT₁)).2.2.2.1 hp1_01 T₂ hs2
      have hp3_01 : 0 ≤ edgeFn e.1 e.2 T₃.1 * edgeFn e.1 e.2 T₃.2.1 :=
        (hStepEdge e T₂ (hPos2 T₂ hT₂)).2.2.1 T₃ hs3
      have hp3_20 : 0 ≤ edgeFn e.1 e.2 T₃.2.2 * edgeFn e.1 e.2 T₃.1 :=
        (hStepEdge e T₂ (hPos2 T₂ hT₂)).2.2.2.1 hp2_01 T₃ hs3
      have hp3_12 : 0 ≤ edgeFn e.1 e.2 T₃.2.1 * edgeFn e.1 e.2 T₃.2.2 :=
        (hStepEdge e T₂ (hPos2 T₂ hT₂)).2.2.2.2 hp2_20 T₃ hs3
      let f₀ := edgeFn e.1 e.2 T₃.1
      let f₁ := edgeFn e.1 e.2 T₃.2.1
      let f₂ := edgeFn e.1 e.2 T₃.2.2
      have hVertSigns : (f₀ ≤ 0 ∧ f₁ ≤ 0 ∧ f₂ ≤ 0) ∨ (0 ≤ f₀ ∧ 0 ≤ f₁ ∧ 0 ≤ f₂) := by
        change 0 ≤ f₀ * f₁ at hp3_01
        change 0 ≤ f₂ * f₀ at hp3_20
        change 0 ≤ f₁ * f₂ at hp3_12
        rcases lt_trichotomy f₀ 0 with hf0_neg | hf0_0 | hf0_pos
        · exact Or.inl ⟨le_of_lt hf0_neg, by nlinarith, by nlinarith⟩
        · rcases lt_trichotomy f₁ 0 with hf1_neg | hf1_0 | hf1_pos
          · exact Or.inl ⟨le_of_eq hf0_0, le_of_lt hf1_neg, by nlinarith⟩
          · rcases le_or_gt f₂ 0 with hf2_le | hf2_gt
            · exact Or.inl ⟨le_of_eq hf0_0, le_of_eq hf1_0, hf2_le⟩
            · exact Or.inr ⟨le_of_eq hf0_0.symm, le_of_eq hf1_0.symm, le_of_lt hf2_gt⟩
          · exact Or.inr ⟨le_of_eq hf0_0.symm, le_of_lt hf1_pos, by nlinarith⟩
        · exact Or.inr ⟨le_of_lt hf0_pos, by nlinarith, by nlinarith⟩
      have hAff3 : ∀ q ∈ triHull2D T₃,
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
            edgeFn e.1 e.2 q = w₀ * f₀ + w₁ * f₁ + w₂ * f₂ := by
        intro q hq
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hq_eq⟩ :=
          hTriHull_bary T₃ (hPos3 T₃ hT₃) q hq
        refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, ?_⟩
        rw [hq_eq]
        have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith
        rw [hw₀_eq]
        dsimp [f₀, f₁, f₂, edgeFn, det2D]; ring
      rcases hVertSigns with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left; intro q hq
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hfeq⟩ := hAff3 q hq
        rw [hfeq]; nlinarith
      · right; intro q hq
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hfeq⟩ := hAff3 q hq
        rw [hfeq]; nlinarith

  let cutManyEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun es S => es.foldl (fun acc e => cutOneEdge e acc) S

  have hCutMany2D : ∀ (es : List ((ℝ × ℝ) × (ℝ × ℝ))) (S : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ T ∈ S, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      let S' := cutManyEdges es S
      (∀ T' ∈ S', 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1)) ∧
      carrier2D S' = carrier2D S ∧
      (∀ T' ∈ S', ∃ T ∈ S, triHull2D T' ⊆ triHull2D T) ∧
      (∀ T' ∈ S', ∀ e ∈ es,
        (∀ q ∈ triHull2D T', edgeFn e.1 e.2 q ≤ 0) ∨
        (∀ q ∈ triHull2D T', 0 ≤ edgeFn e.1 e.2 q)) := by
    intro es
    induction es with
    | nil =>
      intro S hPos
      refine ⟨hPos, rfl, fun T' hT' => ⟨T', hT', Set.Subset.rfl⟩, ?_⟩
      intro _ _ e he; cases he
    | cons e es ih =>
      intro S hPos
      obtain ⟨hPos1, hCar1, hSub1, hSgn1⟩ := hCutOneEdge e S hPos
      obtain ⟨hPos2, hCar2, hSub2, hSgn2⟩ := ih (cutOneEdge e S) hPos1
      change (∀ T' ∈ cutManyEdges es (cutOneEdge e S), _) ∧ _
      refine ⟨hPos2, hCar2.trans hCar1, ?_, ?_⟩
      · intro T' hT'
        obtain ⟨T₁, hT₁, hsub12⟩ := hSub2 T' hT'
        obtain ⟨T₀, hT₀, hsub01⟩ := hSub1 T₁ hT₁
        exact ⟨T₀, hT₀, hsub12.trans hsub01⟩
      · intro T' hT' e' he'
        rcases List.mem_cons.mp he' with rfl | he_rest
        · obtain ⟨T₁, hT₁, hsub12⟩ := hSub2 T' hT'
          rcases hSgn1 T₁ hT₁ with hle | hge
          · exact Or.inl (fun q hq => hle q (hsub12 hq))
          · exact Or.inr (fun q hq => hge q (hsub12 hq))
        · exact hSgn2 T' hT' e' he_rest

  let edges_sq : List ((ℝ × ℝ) × (ℝ × ℝ)) := sqTris.flatMap triEdgesList
  let t2_sec : Fin K → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun r => ((0, 0), a'_sec r, b'_sec r)
  let S'_sec : Fin K → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun r => cutManyEdges edges_sq [t2_sec r]
  let pullbackTri : Fin K → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun r τ' => (L'_sec r τ'.1, L'_sec r τ'.2.1, L'_sec r τ'.2.2)

  let sqTris_al : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange K).flatMap (fun r => (S'_sec r).map (pullbackTri r))

  
  have hSubTriProps : ∀ (r : Fin K) (τ' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), τ' ∈ S'_sec r →
      let T' := pullbackTri r τ'
      0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) ∧
      L'_sec r '' triHull2D τ' = triHull2D T' ∧
      L_sec r '' triHull2D T' = triHull2D τ' ∧
      triHull2D T' ⊆ Δ_sec r ∧
      ∃ T ∈ sqTris, triHull2D τ' ⊆ triHull2D T := by
    intro r τ' hτ' T'
    obtain ⟨hDr, hD'r, _, _, _, _, hImgL', _, hL'L, hDetScale⟩ := hSectorAll r
    have hD'r0 : 0 < det2D (a'_sec r - (0, 0)) (b'_sec r - (0, 0)) := by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, sub_zero]; exact hD'r
    have hPos_init : ∀ t ∈ ([t2_sec r] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro t ht; rw [List.mem_singleton] at ht; subst ht; exact hD'r0
    obtain ⟨hPos_d, _, hSub_d, hSgn_d⟩ := hCutMany2D edges_sq [t2_sec r] hPos_init
    have hdet_τ' : 0 < det2D (τ'.2.1 - τ'.1) (τ'.2.2 - τ'.1) := hPos_d τ' hτ'
    obtain ⟨t₀, ht₀_mem, hτ'_sub_Δ'⟩ := hSub_d τ' hτ'
    rw [List.mem_singleton] at ht₀_mem; subst ht₀_mem
    change triHull2D τ' ⊆ Δ'_sec r at hτ'_sub_Δ'

    have hdet_T' : 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) := by
      change 0 < det2D (L'_sec r τ'.2.1 - L'_sec r τ'.1) (L'_sec r τ'.2.2 - L'_sec r τ'.1)
      rw [← map_sub, ← map_sub, hDetScale]
      exact mul_pos (div_pos hDr hD'r) hdet_τ'

    have hL'_hull : L'_sec r '' triHull2D τ' = triHull2D T' := by
      dsimp [T', pullbackTri, triHull2D]
      rw [LinearMap.image_convexHull]; simp [Set.image_insert_eq]

    have hL_hull : L_sec r '' triHull2D T' = triHull2D τ' := by
      rw [← hL'_hull, Set.image_image]
      simp [hL'L]

    have hT'_sub_Δ : triHull2D T' ⊆ Δ_sec r := by
      rw [← hL'_hull, ← hImgL']
      exact Set.image_mono hτ'_sub_Δ'

    
    let cent : ℝ × ℝ := (1 / 3 : ℝ) • τ'.1 + (1 / 3 : ℝ) • τ'.2.1 + (1 / 3 : ℝ) • τ'.2.2
    have hcent_in_τ' : cent ∈ triHull2D τ' :=
      hBaryMem τ'.1 τ'.2.1 τ'.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcent_in_sq : cent ∈ closedSquare2 1 := by
      have hΔ'_in_sq : Δ'_sec r ⊆ closedSquare2 1 := by
        rw [hUnion_Δ']; exact Set.subset_iUnion Δ'_sec r
      exact hΔ'_in_sq (hτ'_sub_Δ' hcent_in_τ')
    rw [hCov_sq] at hcent_in_sq
    rcases hcent_in_sq with ⟨T, hT_mem, hcent_T⟩
    have hDT : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet_sq T hT_mem
    obtain ⟨hc0, hc1, hc2⟩ := (hTriHull_iff T hDT cent).mp hcent_T

    have hHostEdge : ∀ e ∈ triEdgesList T,
        e.2 - e.1 ≠ (0, 0) → 0 ≤ edgeFn e.1 e.2 cent →
        ∀ q ∈ triHull2D τ', 0 ≤ edgeFn e.1 e.2 q := by
      intro e he_mem he_ne hcent_ge
      have he_in : e ∈ edges_sq := List.mem_flatMap.mpr ⟨T, hT_mem, he_mem⟩
      rcases hSgn_d τ' hτ' e he_in with hle2D | hge2D
      · exfalso
        have hv0_le : edgeFn e.1 e.2 τ'.1 ≤ 0 := hle2D τ'.1 (subset_convexHull ℝ _ (by simp))
        have hv1_le : edgeFn e.1 e.2 τ'.2.1 ≤ 0 := hle2D τ'.2.1 (subset_convexHull ℝ _ (by simp))
        have hv2_le : edgeFn e.1 e.2 τ'.2.2 ≤ 0 := hle2D τ'.2.2 (subset_convexHull ℝ _ (by simp))
        have hcent_avg : edgeFn e.1 e.2 cent =
            (1 / 3 : ℝ) * (edgeFn e.1 e.2 τ'.1 + edgeFn e.1 e.2 τ'.2.1 + edgeFn e.1 e.2 τ'.2.2) := by
          dsimp [cent, edgeFn, det2D]; ring
        have hv0_0 : edgeFn e.1 e.2 τ'.1 = 0 := by linarith
        have hv1_0 : edgeFn e.1 e.2 τ'.2.1 = 0 := by linarith
        have hv2_0 : edgeFn e.1 e.2 τ'.2.2 = 0 := by linarith
        have hx_mul : (e.2.1 - e.1.1) * det2D (τ'.2.1 - τ'.1) (τ'.2.2 - τ'.1) =
            (τ'.1.1 - τ'.2.2.1) * (edgeFn e.1 e.2 τ'.2.1 - edgeFn e.1 e.2 τ'.1) +
            (τ'.2.1.1 - τ'.1.1) * (edgeFn e.1 e.2 τ'.2.2 - edgeFn e.1 e.2 τ'.1) := by
          dsimp [edgeFn, det2D]; ring
        have hy_mul : (e.2.2 - e.1.2) * det2D (τ'.2.1 - τ'.1) (τ'.2.2 - τ'.1) =
            (τ'.1.2 - τ'.2.2.2) * (edgeFn e.1 e.2 τ'.2.1 - edgeFn e.1 e.2 τ'.1) +
            (τ'.2.1.2 - τ'.1.2) * (edgeFn e.1 e.2 τ'.2.2 - edgeFn e.1 e.2 τ'.1) := by
          dsimp [edgeFn, det2D]; ring
        rw [hv0_0, hv1_0, hv2_0] at hx_mul hy_mul
        simp only [sub_self, mul_zero, add_zero] at hx_mul hy_mul
        have hx0 : e.2.1 - e.1.1 = 0 :=
          (mul_eq_zero.mp hx_mul).resolve_right (ne_of_gt hdet_τ')
        have hy0 : e.2.2 - e.1.2 = 0 :=
          (mul_eq_zero.mp hy_mul).resolve_right (ne_of_gt hdet_τ')
        exact he_ne (Prod.ext hx0 hy0)
      · exact hge2D

    have he0_ne : T.2.2 - T.2.1 ≠ (0, 0) := by
      intro h0
      have hx : T.2.2.1 = T.2.1.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      have hy : T.2.2.2 = T.2.1.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
      dsimp [det2D] at hDT; rw [hx, hy] at hDT; linarith
    have he1_ne : T.1 - T.2.2 ≠ (0, 0) := by
      intro h0
      have hx : T.1.1 = T.2.2.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      have hy : T.1.2 = T.2.2.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
      dsimp [det2D] at hDT; rw [hx, hy] at hDT; linarith
    have he2_ne : T.2.1 - T.1 ≠ (0, 0) := by
      intro h0
      have hx : T.2.1.1 = T.1.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      have hy : T.2.1.2 = T.1.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
      dsimp [det2D] at hDT; rw [hx, hy] at hDT; linarith

    refine ⟨hdet_T', hL'_hull, hL_hull, hT'_sub_Δ, T, hT_mem, ?_⟩
    intro q hq
    exact (hTriHull_iff T hDT q).mpr
      ⟨hHostEdge (T.2.1, T.2.2) (by simp [triEdgesList]) he0_ne hc0 q hq,
       hHostEdge (T.2.2, T.1) (by simp [triEdgesList]) he1_ne hc1 q hq,
       hHostEdge (T.1, T.2.1) (by simp [triEdgesList]) he2_ne hc2 q hq⟩

  
  have hCov_al : closedSquare2 1 = {q : ℝ × ℝ | ∃ T' ∈ sqTris_al, q ∈ triHull2D T'} := by
    rw [hUnion_Δ]
    ext q
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r, hqr⟩
      obtain ⟨_, hD'r, _, _, _, hImgL, _, hLL', _⟩ := hSectorAll r
      have hD'r0 : 0 < det2D (a'_sec r - (0, 0)) (b'_sec r - (0, 0)) := by
        rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, sub_zero]; exact hD'r
      have hPos_init : ∀ t ∈ ([t2_sec r] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        intro t ht; rw [List.mem_singleton] at ht; subst ht; exact hD'r0
      have hCar_eq := (hCutMany2D edges_sq [t2_sec r] hPos_init).2.1
      have hLq_in_t2 : L_sec r q ∈ carrier2D [t2_sec r] :=
        ⟨t2_sec r, List.mem_singleton_self _, by
          change L_sec r q ∈ Δ'_sec r
          rw [← hImgL]; exact Set.mem_image_of_mem _ hqr⟩
      rw [← hCar_eq] at hLq_in_t2
      rcases hLq_in_t2 with ⟨τ', hτ'_mem, hLq_in_τ'⟩
      have hq_in_T' : q ∈ triHull2D (pullbackTri r τ') := by
        rw [← (hSubTriProps r τ' hτ'_mem).2.1, ← hLL' q]
        exact Set.mem_image_of_mem _ hLq_in_τ'
      refine ⟨pullbackTri r τ', ?_, hq_in_T'⟩
      exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_map_of_mem hτ'_mem⟩
    · rintro ⟨T', hT'_mem, hqT'⟩
      obtain ⟨r, _, hd_map⟩ := List.mem_flatMap.mp hT'_mem
      rcases List.mem_map.mp hd_map with ⟨τ', hτ'_mem, rfl⟩
      exact ⟨r, (hSubTriProps r τ' hτ'_mem).2.2.2.1 hqT'⟩

  
  let Ψ_al : ℝ × ℝ → R3 := fun q => Ψ (G q)
  refine ⟨sqTris_al, Ψ_al, ?_, hCov_al, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T' hT'
    obtain ⟨r, _, hd_map⟩ := List.mem_flatMap.mp hT'
    rcases List.mem_map.mp hd_map with ⟨d, hd_mem, rfl⟩
    exact (hSubTriProps r d hd_mem).1
  · exact hCont_Ψ.comp hCont_G hMaps_G
  · intro q₁ hq₁ q₂ hq₂ hEq
    exact hInj_G hq₁ hq₂ (hInj_Ψ (hMaps_G hq₁) (hMaps_G hq₂) hEq)
  · change (Ψ ∘ G) '' closedSquare2 1 = _
    rw [Set.image_comp, hImg_G, hImg_Ψ]
  · intro T' hT'
    obtain ⟨r, _, hd_map⟩ := List.mem_flatMap.mp hT'
    rcases List.mem_map.mp hd_map with ⟨d, hd_mem, rfl⟩
    obtain ⟨_, _, hL_hull, hT'_sub_Δ, T, hT_mem, hτ'_sub_T⟩ := hSubTriProps r d hd_mem
    obtain ⟨A_T, hEq_AT⟩ := hAff_Ψ T hT_mem
    refine ⟨A_T.comp (L_sec r).toAffineMap, ?_⟩
    intro q hq
    have hGq : G q = L_sec r q := (hSectorAll r).2.2.2.1 (hT'_sub_Δ hq)
    have hLq_in_T : L_sec r q ∈ triHull2D T := by
      apply hτ'_sub_T
      rw [← hL_hull]; exact Set.mem_image_of_mem _ hq
    change Ψ (G q) = A_T (L_sec r q)
    rw [hGq, hEq_AT hLq_in_T]
  · intro q hq
    exact (hBdry_Ψ (G q) (hMaps_G hq)).trans (by rw [hMax_G q])
  · intro u hu
    change Ψ (G (sqPerimParam 1 u)) = β_perim u
    rw [hPerim_G u hu, hSync_τ u hu]

