import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part141

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sbw_wall_branch_indep_cont_and_cup_symm : Cut2SBWInterpAndRimListSpec →
    Cut2SBWHalfSectorSpec →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph)
      (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
      (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
        List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
      (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        usOf tChainOf wChainOf cycLidOf →
      Cut2SBWFanRimSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j) usOf tChainOf wChainOf →
      Cut2SBWBranchAndSeamSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j) usOf tChainOf wChainOf :=
by
  intro hInterpRim hHalf W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
    usOf tChainOf wChainOf cycLidOf _hFC1 hSph hLid hFanRim
  let S : PBTCCombSurf2 := S_sph j
  let M : ZHCombMan3 := M₂_ext
  let ι_S : Fin S.n → Fin M.n := ι_sph₂ j
  let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
  have hOrient : IsPBTCClosedOrientSurf2 S := (hSph.1 j).1.1
  have hInj_ιS : Function.Injective ι_S := (hSph.1 j).2.1
  have hFan := hLid.2.1
  have hChainRev := hLid.1

  have hGet_eq : ∀ {α : Type} (l : List α) {i r : ℕ} (hi : i < l.length) (hr : r < l.length),
      i = r → l[i]'hi = l[r]'hr := by
    rintro α l i _ hi hr rfl
    rfl

  have hListGet_eq : ∀ {α : Type} {l₁ l₂ : List α} {i r : ℕ}
      (hi : i < l₁.length) (hr : r < l₂.length),
      l₁ = l₂ → i = r → l₁[i]'hi = l₂[r]'hr := by
    rintro α l₁ _ i _ hi hr rfl rfl
    rfl

  have hIdx_arith : ∀ {d : ℕ}, 3 ≤ d → ∀ k : Fin d,
      let kp := (k.val + d - 1) % d
      let kn := (k.val + 1) % d
      (kp + 1) % d = k.val ∧
      (kn + d - 1) % d = k.val ∧
      kp ≠ k.val ∧
      kn ≠ k.val ∧
      kp ≠ kn := by
    intro d hd3 k
    have hk_lt_d : k.val < d := k.isLt
    dsimp only
    by_cases hk0 : k.val = 0
    · have hkp : (k.val + d - 1) % d = d - 1 := by
        rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hkn : (k.val + 1) % d = 1 := by
        rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hkp1 : (d - 1 + 1) % d = 0 := by
        have : d - 1 + 1 = d := by omega
        rw [this, Nat.mod_self]
      have hknp : (1 + d - 1) % d = 0 := by
        have : 1 + d - 1 = d := by omega
        rw [this, Nat.mod_self]
      rw [hkp, hkn, hkp1, hknp, hk0]
      exact ⟨rfl, rfl, by omega, by omega, by omega⟩
    · by_cases hk_last : k.val + 1 = d
      · have hkp : (k.val + d - 1) % d = d - 2 := by
          have : k.val + d - 1 = (d - 2) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hkn : (k.val + 1) % d = 0 := by rw [hk_last, Nat.mod_self]
        have hkp1 : (d - 2 + 1) % d = k.val := by
          have : d - 2 + 1 = k.val := by omega
          rw [this, Nat.mod_eq_of_lt k.isLt]
        have hknp : (0 + d - 1) % d = k.val := by
          have : 0 + d - 1 = k.val := by omega
          rw [this, Nat.mod_eq_of_lt k.isLt]
        rw [hkp, hkn, hkp1, hknp]
        exact ⟨rfl, rfl, by omega, by omega, by omega⟩
      · have hk_lt : k.val + 1 < d := by omega
        have hkp : (k.val + d - 1) % d = k.val - 1 := by
          have : k.val + d - 1 = (k.val - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hkn : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hk_lt
        have hkp1 : (k.val - 1 + 1) % d = k.val := by
          have : k.val - 1 + 1 = k.val := by omega
          rw [this, Nat.mod_eq_of_lt k.isLt]
        have hknp : (k.val + 1 + d - 1) % d = k.val := by
          have : k.val + 1 + d - 1 = k.val + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        rw [hkp, hkn, hkp1, hknp]
        exact ⟨rfl, rfl, by omega, by omega, by omega⟩

  have hVerts_distinct : ∀ (u : Fin S.n) (k : Fin (usOf u).length),
      let us := usOf u
      let d := us.length
      let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := us[k.val]'k.isLt
      let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      u ≠ v_cur ∧ u ≠ v_prev ∧ u ≠ v_next ∧
      v_cur ≠ v_prev ∧ v_cur ≠ v_next ∧ v_prev ≠ v_next := by
    intro u k
    obtain ⟨hd3, hNodup, hu_not, _, _⟩ := hFan u
    obtain ⟨_, _, hkp_ne, hkn_ne, hkpn_ne⟩ := hIdx_arith hd3 k
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hmem : (usOf u)[k.val]'k.isLt ∈ usOf u := List.getElem_mem _
      rw [← h] at hmem; exact hu_not hmem
    · intro h
      have hmem : (usOf u)[(k.val + (usOf u).length - 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ usOf u :=
        List.getElem_mem _
      rw [← h] at hmem; exact hu_not hmem
    · intro h
      have hmem : (usOf u)[(k.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ usOf u :=
        List.getElem_mem _
      rw [← h] at hmem; exact hu_not hmem
    · intro h; exact hkp_ne (hNodup.getElem_inj_iff.mp h.symm)
    · intro h; exact hkn_ne (hNodup.getElem_inj_iff.mp h.symm)
    · intro h; exact hkpn_ne (hNodup.getElem_inj_iff.mp h)

  have hCard3_set : ∀ {N : ℕ} {a b c : Fin N}, a ≠ b → a ≠ c → b ≠ c →
      ({a, b, c} : Finset (Fin N)).card = 3 := by
    intro N a b c hab hac hbc
    have ha_not : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset (Fin N)) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_singleton]

  have hSum3 : ∀ {N : ℕ} {a b c : Fin N}, a ≠ b → a ≠ c → b ≠ c →
      ∀ g : Fin N → ℝ, (∀ i : Fin N, i ∉ ({a, b, c} : Finset (Fin N)) → g i = 0) →
      ∑ i : Fin N, g i = g a + g b + g c := by
    intro N a b c hab hac hbc g hsupp
    have hsub : ∑ i ∈ ({a, b, c} : Finset (Fin N)), g i = ∑ i : Fin N, g i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hsupp i hi)
    have ha_not : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset (Fin N)) := by simp [hbc]
    rw [← hsub, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
    ring

  have hHalfSeg_fwd : ∀ {a b c : Fin S.n}, a ≠ b → a ≠ c → b ≠ c →
      ∀ q ∈ cut2sbwDualHalfSeg S a b c,
        3 * q c ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - 3 * q c) • simpBarycenter S.n {a, b} +
              (3 * q c) • simpBarycenter S.n {a, b, c} ∧
        q a = (3 - 3 * q c) / 6 ∧
        q b = (3 - 3 * q c) / 6 ∧
        (∀ z : Fin S.n, z ∉ ({a, b, c} : Finset (Fin S.n)) → q z = 0) ∧
        (∀ f ∈ S.tris, pbtcTriFinset f = {a, b, c} →
          q ∈ cut2sbDualStar S a ∧
          q ∈ cut2sbDualStar S b ∧
          q ∈ cut2sbDualBdry S a ∧
          (3 * q c = 1 → q ∈ cut2sbDualStar S c)) := by
    intro a b c hab hac hbc q hq
    rw [cut2sbwDualHalfSeg, segment_eq_image] at hq
    rcases hq with ⟨β, ⟨hβ0, hβ1⟩, hq_eq⟩
    have hc2 : ({a, b} : Finset (Fin S.n)).card = 2 := Finset.card_pair hab
    have hc3 : ({a, b, c} : Finset (Fin S.n)).card = 3 := hCard3_set hab hac hbc
    have hqc : q c = β / 3 := by
      rw [← hq_eq]
      dsimp [simpBarycenter]
      have hc_not2 : c ∉ ({a, b} : Finset (Fin S.n)) := by simp [hac.symm, hbc.symm]
      have hc_in3 : c ∈ ({a, b, c} : Finset (Fin S.n)) := by simp
      rw [hc2, hc3, if_neg hc_not2, if_pos hc_in3]
      norm_num; ring
    have hβ_eq : 3 * q c = β := by linarith
    have hqa : q a = (3 - β) / 6 := by
      rw [← hq_eq]
      dsimp [simpBarycenter]
      have ha_in2 : a ∈ ({a, b} : Finset (Fin S.n)) := by simp
      have ha_in3 : a ∈ ({a, b, c} : Finset (Fin S.n)) := by simp
      rw [hc2, hc3, if_pos ha_in2, if_pos ha_in3]
      norm_num; ring
    have hqb : q b = (3 - β) / 6 := by
      rw [← hq_eq]
      dsimp [simpBarycenter]
      have hb_in2 : b ∈ ({a, b} : Finset (Fin S.n)) := by simp
      have hb_in3 : b ∈ ({a, b, c} : Finset (Fin S.n)) := by simp
      rw [hc2, hc3, if_pos hb_in2, if_pos hb_in3]
      norm_num; ring
    have hsupp : ∀ z : Fin S.n, z ∉ ({a, b, c} : Finset (Fin S.n)) → q z = 0 := by
      intro z hz
      have hz2 : z ∉ ({a, b} : Finset (Fin S.n)) := fun h =>
        hz (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
      rw [← hq_eq]
      dsimp [simpBarycenter]
      rw [if_neg hz2, if_neg hz]
      ring
    refine ⟨by rw [hβ_eq]; exact ⟨hβ0, hβ1⟩, by rw [hβ_eq, ← hq_eq],
      by rw [hβ_eq, hqa], by rw [hβ_eq, hqb], hsupp, ?_⟩
    intro f hf_mem hf_set
    have hq_nn : ∀ i : Fin S.n, 0 ≤ q i := by
      intro i
      by_cases hi : i ∈ ({a, b, c} : Finset (Fin S.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · rw [hqa]; linarith
        · rw [hqb]; linarith
        · rw [hqc]; linarith
      · rw [hsupp i hi]
    have hq_sum : ∑ i : Fin S.n, q i = 1 := by
      rw [hSum3 hab hac hbc q hsupp, hqa, hqb, hqc]
      ring
    have hq_carr : q ∈ S.carrier := by
      refine ⟨f, hf_mem, hq_nn, hq_sum, ?_⟩
      intro i hi
      rw [hf_set] at hi
      exact hsupp i hi
    have hq_le_a : ∀ v : Fin S.n, q v ≤ q a := by
      intro v
      by_cases hv : v ∈ ({a, b, c} : Finset (Fin S.n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact le_rfl
        · rw [hqa, hqb]
        · rw [hqa, hqc]; linarith
      · rw [hsupp v hv, hqa]; linarith
    have hstar_a : q ∈ cut2sbDualStar S a := ⟨hq_carr, hq_le_a⟩
    have hstar_b : q ∈ cut2sbDualStar S b :=
      ⟨hq_carr, fun v => (hq_le_a v).trans_eq (hqa.trans hqb.symm)⟩
    have hbdry_a : q ∈ cut2sbDualBdry S a :=
      ⟨hstar_a, b, hab.symm, hqb.trans hqa.symm⟩
    refine ⟨hstar_a, hstar_b, hbdry_a, ?_⟩
    intro h3c
    have hβ1_eq : β = 1 := by linarith
    have hqc_eq_a : q a = q c := by rw [hqa, hqc, hβ1_eq]; norm_num
    exact ⟨hq_carr, fun v => (hq_le_a v).trans_eq hqc_eq_a⟩

  have hHalfSeg_bwd : ∀ {a b c : Fin S.n}, a ≠ b → a ≠ c → b ≠ c →
      ∀ q ∈ zhSimplexCarrier S.n {a, b, c}, q a = q b → q c ≤ q a →
        q ∈ cut2sbwDualHalfSeg S a b c := by
    intro a b c hab hac hbc q ⟨hq_nn, hq_sum, hq_supp⟩ hqab hqca
    have hsum3 : q a + q b + q c = 1 := (hSum3 hab hac hbc q hq_supp).symm.trans hq_sum
    have hqc_nn : 0 ≤ q c := hq_nn c
    have hc2 : ({a, b} : Finset (Fin S.n)).card = 2 := Finset.card_pair hab
    have hc3 : ({a, b, c} : Finset (Fin S.n)).card = 3 := hCard3_set hab hac hbc
    rw [cut2sbwDualHalfSeg, segment_eq_image]
    refine ⟨3 * q c, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    dsimp [simpBarycenter]
    rw [hc2, hc3]
    by_cases hi : i ∈ ({a, b, c} : Finset (Fin S.n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte]
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or, ↓reduceIte]
        linarith
      · have hc_not2 : i ∉ ({a, b} : Finset (Fin S.n)) := by simp [hac.symm, hbc.symm]
        have hc_in3 : i ∈ ({a, b, i} : Finset (Fin S.n)) := by simp
        rw [if_neg hc_not2, if_pos hc_in3]
        norm_num; ring
    · have hi2 : i ∉ ({a, b} : Finset (Fin S.n)) := fun h =>
        hi (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
      rw [if_neg hi2, if_neg hi, hq_supp i hi]
      ring

  have hFanTri_prev_next : ∀ (u : Fin S.n) (k : Fin (usOf u).length),
      let us := usOf u
      let d := us.length
      let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := us[k.val]'k.isLt
      let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (∃ f_prev ∈ S.tris, pbtcTriFinset f_prev = {u, v_cur, v_prev}) ∧
      (∃ f_next ∈ S.tris, pbtcTriFinset f_next = {u, v_cur, v_next}) := by
    intro u k
    obtain ⟨hd3, _, _, hExU, _⟩ := hFan u
    obtain ⟨hkp1, _, _, _, _⟩ := hIdx_arith hd3 k
    let d := (usOf u).length
    let k_prev : Fin d := ⟨(k.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨f_next, ⟨hfn_mem, hfn_set, _⟩, _⟩ := hExU k
    obtain ⟨f_prev, ⟨hfp_mem, hfp_set, _⟩, _⟩ := hExU k_prev
    have hcur_eq : (usOf u)[(k_prev.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_prev.isLt)) =
        (usOf u)[k.val]'k.isLt :=
      hGet_eq (usOf u) _ _ hkp1
    refine ⟨⟨f_prev, hfp_mem, ?_⟩, ⟨f_next, hfn_mem, hfn_set⟩⟩
    rw [hfp_set, hcur_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hDualBdry_cover : ∀ u : Fin S.n,
      let us := usOf u
      let d := us.length
      cut2sbDualBdry S u =
        ⋃ k : Fin d,
          (cut2sbwDualHalfSeg S u (us[k.val]'k.isLt)
              (us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∪
           cut2sbwDualHalfSeg S u (us[k.val]'k.isLt)
              (us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    intro u
    let us := usOf u
    let d := us.length
    obtain ⟨hd3, _, _, _, hCovU⟩ := hFan u
    ext q
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨⟨⟨f, hf_mem, hq_nn, hq_sum, hq_supp⟩, hq_le⟩, v, hvu, hqv⟩
      have hqu_pos : 0 < q u := by
        by_contra hnot
        have hzero : ∀ i : Fin S.n, q i = 0 :=
          fun i => le_antisymm ((hq_le i).trans (not_lt.mp hnot)) (hq_nn i)
        have h0 : ∑ i : Fin S.n, q i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
        linarith
      have hu_in_f : u ∈ pbtcTriFinset f := by
        by_contra hnot; linarith [hq_supp u hnot]
      have hv_in_f : v ∈ pbtcTriFinset f := by
        by_contra hnot; linarith [hq_supp v hnot]
      obtain ⟨k₀, hk₀_set⟩ := hCovU f hf_mem hu_in_f
      rw [hk₀_set] at hv_in_f
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_f
      rcases hv_in_f with rfl | rfl | hv_next
      · exact absurd rfl hvu
      · refine ⟨k₀, Or.inr ?_⟩
        obtain ⟨huvc, _, huvn, _, hvcn, _⟩ := hVerts_distinct u k₀
        have hq_simp : q ∈ zhSimplexCarrier S.n
            {u, us[k₀.val]'k₀.isLt, us[(k₀.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))} := by
          rw [← hk₀_set]; exact ⟨hq_nn, hq_sum, hq_supp⟩
        exact hHalfSeg_bwd huvc huvn hvcn q hq_simp hqv.symm (hq_le _)
      · let k₁ : Fin d := ⟨(k₀.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)⟩
        obtain ⟨_, hknp, _, _, _⟩ := hIdx_arith hd3 k₀
        have hprev_eq : us[(k₁.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) =
            us[k₀.val]'k₀.isLt :=
          hGet_eq us _ _ hknp
        have hcur_eq : us[k₁.val]'k₁.isLt = v := hv_next.symm
        refine ⟨k₁, Or.inl ?_⟩
        obtain ⟨huvc₁, huvp₁, _, hvcp₁, _, _⟩ := hVerts_distinct u k₁
        have hset_eq : pbtcTriFinset f =
            {u, us[k₁.val]'k₁.isLt, us[(k₁.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} := by
          rw [hk₀_set, hprev_eq]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, k₁]; tauto
        have hq_simp : q ∈ zhSimplexCarrier S.n
            {u, us[k₁.val]'k₁.isLt, us[(k₁.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} := by
          rw [← hset_eq]; exact ⟨hq_nn, hq_sum, hq_supp⟩
        have hqu_eq : q u = q (us[k₁.val]'k₁.isLt) := by rw [hcur_eq, hqv]
        exact hHalfSeg_bwd huvc₁ huvp₁ hvcp₁ q hq_simp hqu_eq (hq_le _)
    · rintro ⟨k, hq_prev | hq_next⟩
      · obtain ⟨huvc, huvp, _, hvcp, _, _⟩ := hVerts_distinct u k
        obtain ⟨⟨f_prev, hfp_mem, hfp_set⟩, _⟩ := hFanTri_prev_next u k
        exact ((hHalfSeg_fwd huvc huvp hvcp q hq_prev).2.2.2.2.2 f_prev hfp_mem hfp_set).2.2.1
      · obtain ⟨huvc, _, huvn, _, hvcn, _⟩ := hVerts_distinct u k
        obtain ⟨_, ⟨f_next, hfn_mem, hfn_set⟩⟩ := hFanTri_prev_next u k
        exact ((hHalfSeg_fwd huvc huvn hvcn q hq_next).2.2.2.2.2 f_next hfn_mem hfn_set).2.2.1

  have hHalfSeg_ties : ∀ (u : Fin S.n) (k : Fin (usOf u).length),
      let us := usOf u
      let d := us.length
      let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := us[k.val]'k.isLt
      let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_prev,
        q ∈ cut2sbDualStar S u ∧ q ∈ cut2sbDualStar S v_cur ∧
        (3 * q v_prev = 1 → q ∈ cut2sbDualStar S v_prev)) ∧
      (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_next,
        q ∈ cut2sbDualStar S u ∧ q ∈ cut2sbDualStar S v_cur ∧
        (3 * q v_next = 1 → q ∈ cut2sbDualStar S v_next)) := by
    intro u k
    obtain ⟨huvc, huvp, huvn, hvcp, hvcn, _⟩ := hVerts_distinct u k
    obtain ⟨⟨f_prev, hfp_mem, hfp_set⟩, ⟨f_next, hfn_mem, hfn_set⟩⟩ := hFanTri_prev_next u k
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨hs1, hs2, _, hs3⟩ :=
        (hHalfSeg_fwd huvc huvp hvcp q hq).2.2.2.2.2 f_prev hfp_mem hfp_set
      exact ⟨hs1, hs2, hs3⟩
    · obtain ⟨hs1, hs2, _, hs3⟩ :=
        (hHalfSeg_fwd huvc huvn hvcn q hq).2.2.2.2.2 f_next hfn_mem hfn_set
      exact ⟨hs1, hs2, hs3⟩

  have hTriSetInj : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris,
      pbtcTriFinset f₁ = pbtcTriFinset f₂ → f₁ = f₂ :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map pbtcTriFinset hOrient.2.1)).mp hOrient.2.1

  have hTriSlotsDistinct : ∀ f ∈ S.tris, f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
    intro f hf
    have hcard : (pbtcTriFinset f).card = 3 := hOrient.2.2.1 f hf
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hset : pbtcTriFinset f = {f.2.1, f.2.2} := by
        dsimp [pbtcTriFinset]; rw [h]; ext x; simp
      have hle : (pbtcTriFinset f).card ≤ 2 := hset ▸ Finset.card_le_two
      omega
    · intro h
      have hset : pbtcTriFinset f = {f.1, f.2.1} := by
        dsimp [pbtcTriFinset]; rw [h]; ext x; simp; tauto
      have hle : (pbtcTriFinset f).card ≤ 2 := hset ▸ Finset.card_le_two
      omega
    · intro h
      have hset : pbtcTriFinset f = {f.1, f.2.1} := by
        dsimp [pbtcTriFinset]; rw [h]; ext x; simp
      have hle : (pbtcTriFinset f).card ≤ 2 := hset ▸ Finset.card_le_two
      omega

  have hDirEdge_uniq : ∀ f ∈ S.tris, ∀ x y₁ y₂ : Fin S.n,
      pbtcTriHasDirEdge f x y₁ = true → pbtcTriHasDirEdge f x y₂ = true → y₁ = y₂ := by
    intro f hf x y₁ y₂ h1 h2
    obtain ⟨h12, h13, h23⟩ := hTriSlotsDistinct f hf
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨hA, rfl⟩ | ⟨hA, rfl⟩ | ⟨hA, rfl⟩
    · rfl
    · exact absurd hA h12
    · exact absurd hA h13
    · exact absurd hA h12.symm
    · rfl
    · exact absurd hA h23
    · exact absurd hA h13.symm
    · exact absurd hA h23.symm
    · rfl

  have hDirEdge_cyc : ∀ f ∈ S.tris, ∀ x y z : Fin S.n,
      x ≠ y → x ≠ z → y ≠ z →
      pbtcTriFinset f = {x, y, z} →
      pbtcTriHasDirEdge f x y = true →
      pbtcTriHasDirEdge f y z = true ∧ pbtcTriHasDirEdge f z x = true := by
    intro f hf x y z hxy hxz hyz hf_set hxy_dir
    have hz_in : z ∈ pbtcTriFinset f := by rw [hf_set]; simp
    dsimp [pbtcTriFinset] at hz_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hxy_dir ⊢
    rcases hxy_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hz_in with rfl | rfl | rfl
      · exact absurd rfl hxz
      · exact absurd rfl hyz
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases hz_in with rfl | rfl | rfl
      · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd rfl hxz
      · exact absurd rfl hyz
    · rcases hz_in with rfl | rfl | rfl
      · exact absurd rfl hyz
      · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact absurd rfl hxz

  have hFanSetDir : ∀ (u : Fin S.n) (r : Fin (usOf u).length) (f : Fin S.n × Fin S.n × Fin S.n),
      f ∈ S.tris →
      pbtcTriFinset f =
        {u, (usOf u)[r.val]'r.isLt,
          (usOf u)[(r.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} →
      pbtcTriHasDirEdge f u ((usOf u)[r.val]'r.isLt) = true := by
    intro u r f hf hf_set
    obtain ⟨f_star, ⟨hfs_mem, hfs_set, hfs_dir⟩, _⟩ := (hFan u).2.2.2.1 r
    have hEq : f = f_star := hTriSetInj f hf f_star hfs_mem (hf_set.trans hfs_set.symm)
    rwa [hEq]

  have hDirAlign : ∀ (a c : Fin S.n), a ≠ c →
      ∀ q ∈ cut2sbDualStar S a ∩ cut2sbDualStar S c,
      ∀ f ∈ S.tris, q ∈ zhSimplexCarrier S.n (pbtcTriFinset f) →
      pbtcTriHasDirEdge f a c = true →
      let d_a := (usOf a).length
      let d_c := (usOf c).length
      ∃ (k_a : Fin d_a) (k_c : Fin d_c) (y : Fin S.n),
        (usOf a)[k_a.val]'k_a.isLt = c ∧
        (usOf c)[k_c.val]'k_c.isLt = a ∧
        (usOf a)[(k_a.val + 1) % d_a]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_a.isLt)) = y ∧
        (usOf c)[(k_c.val + d_c - 1) % d_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_c.isLt)) = y ∧
        (∃ f' ∈ S.tris, pbtcTriHasDirEdge f' a c = true) ∧
        q ∈ cut2sbwDualHalfSeg S a c y ∧
        q ∈ cut2sbwDualHalfSeg S c a y := by
    intro a c hac q ⟨hqa_star, hqc_star⟩ f hf hq_f hdir_ac
    have ha_in_f : a ∈ pbtcTriFinset f := by
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir_ac
      dsimp [pbtcTriFinset]
      rcases hdir_ac with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    obtain ⟨k_a, hka_set⟩ := (hFan a).2.2.2.2 f hf ha_in_f
    have hdir_ka : pbtcTriHasDirEdge f a ((usOf a)[k_a.val]'k_a.isLt) = true :=
      hFanSetDir a k_a f hf hka_set
    have hka_eq_c : (usOf a)[k_a.val]'k_a.isLt = c :=
      hDirEdge_uniq f hf a _ c hdir_ka hdir_ac
    let d_a := (usOf a).length
    let d_c := (usOf c).length
    let y : Fin S.n := (usOf a)[(k_a.val + 1) % d_a]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_a.isLt))
    obtain ⟨_, _, hay, _, hka_y, _⟩ := hVerts_distinct a k_a
    have hcy : c ≠ y := by rwa [← hka_eq_c]
    have hf_acy : pbtcTriFinset f = {a, c, y} := by
      rw [hka_set, hka_eq_c]
    have hdir_cy : pbtcTriHasDirEdge f c y = true :=
      (hDirEdge_cyc f hf a c y hac hay hcy hf_acy hdir_ac).1
    have hc_in_f : c ∈ pbtcTriFinset f := by rw [hf_acy]; simp
    obtain ⟨r_c, hrc_set⟩ := (hFan c).2.2.2.2 f hf hc_in_f
    have hdir_rc : pbtcTriHasDirEdge f c ((usOf c)[r_c.val]'r_c.isLt) = true :=
      hFanSetDir c r_c f hf hrc_set
    have hrc_eq_y : (usOf c)[r_c.val]'r_c.isLt = y :=
      hDirEdge_uniq f hf c _ y hdir_rc hdir_cy
    have ha_in_rc : a ∈ ({c, y,
        (usOf c)[(r_c.val + 1) % d_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_c.isLt))} :
        Finset (Fin S.n)) := by
      rw [← hrc_eq_y, ← hrc_set, hf_acy]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_rc
    have hrc_next_a :
        (usOf c)[(r_c.val + 1) % d_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_c.isLt)) = a := by
      rcases ha_in_rc with h1 | h2 | h3
      · exact absurd h1 hac
      · exact absurd h2 hay
      · exact h3.symm
    let k_c : Fin d_c := ⟨(r_c.val + 1) % d_c, Nat.mod_lt _ (Nat.zero_lt_of_lt r_c.isLt)⟩
    obtain ⟨hd_c3, _, _, _, _⟩ := hFan c
    obtain ⟨_, hknp_c, _, _, _⟩ := hIdx_arith hd_c3 r_c
    have hkc_prev_y :
        (usOf c)[(k_c.val + d_c - 1) % d_c]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_c.isLt)) = y :=
      (hGet_eq (usOf c) _ _ hknp_c).trans hrc_eq_y
    have hq_ac_eq : q a = q c := le_antisymm (hqc_star.2 a) (hqa_star.2 c)
    have hq_acy : q ∈ zhSimplexCarrier S.n {a, c, y} := hf_acy ▸ hq_f
    have hq_cay : q ∈ zhSimplexCarrier S.n {c, a, y} := by
      have hcomm : ({c, a, y} : Finset (Fin S.n)) = {a, c, y} := Finset.insert_comm c a {y}
      rwa [hcomm]
    refine ⟨k_a, k_c, y, hka_eq_c, hrc_next_a, rfl, hkc_prev_y, ⟨f, hf, hdir_ac⟩,
      hHalfSeg_bwd hac hay hcy q hq_acy hq_ac_eq (hqa_star.2 y),
      hHalfSeg_bwd hac.symm hcy hay q hq_cay hq_ac_eq.symm (hqc_star.2 y)⟩

  have hOverlap : ∀ u₁ u₂ : Fin S.n, u₁ ≠ u₂ →
      ∀ q ∈ cut2sbDualStar S u₁ ∩ cut2sbDualStar S u₂,
      let d₁ := (usOf u₁).length
      let d₂ := (usOf u₂).length
      ∃ (k₁ : Fin d₁) (k₂ : Fin d₂) (y : Fin S.n),
        (usOf u₁)[k₁.val]'k₁.isLt = u₂ ∧
        (usOf u₂)[k₂.val]'k₂.isLt = u₁ ∧
        (((usOf u₁)[(k₁.val + 1) % d₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) = y ∧
          (usOf u₂)[(k₂.val + d₂ - 1) % d₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) = y ∧
          (∃ f ∈ S.tris, pbtcTriHasDirEdge f u₁ u₂ = true) ∧
          q ∈ cut2sbwDualHalfSeg S u₁ u₂ y ∧
          q ∈ cut2sbwDualHalfSeg S u₂ u₁ y) ∨
         ((usOf u₂)[(k₂.val + 1) % d₂]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) = y ∧
          (usOf u₁)[(k₁.val + d₁ - 1) % d₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) = y ∧
          (∃ f ∈ S.tris, pbtcTriHasDirEdge f u₂ u₁ = true) ∧
          q ∈ cut2sbwDualHalfSeg S u₂ u₁ y ∧
          q ∈ cut2sbwDualHalfSeg S u₁ u₂ y)) := by
    intro u₁ u₂ hu₁₂ q hq
    rcases hq.1.1 with ⟨f, hf_mem, hq_nn, hq_sum, hq_supp⟩
    have hq_f : q ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := ⟨hq_nn, hq_sum, hq_supp⟩
    have hqu₁_pos : 0 < q u₁ := by
      by_contra hnot
      have hzero : ∀ i : Fin S.n, q i = 0 :=
        fun i => le_antisymm ((hq.1.2 i).trans (not_lt.mp hnot)) (hq_nn i)
      have h0 : ∑ i : Fin S.n, q i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
      linarith
    have hqu₂_eq : q u₁ = q u₂ := le_antisymm (hq.2.2 u₁) (hq.1.2 u₂)
    have hu₁_in_f : u₁ ∈ pbtcTriFinset f := by
      by_contra hnot; linarith [hq_supp u₁ hnot]
    have hu₂_in_f : u₂ ∈ pbtcTriFinset f := by
      by_contra hnot; linarith [hq_supp u₂ hnot]
    obtain ⟨r₁, hr₁_set⟩ := (hFan u₁).2.2.2.2 f hf_mem hu₁_in_f
    have hdir_r₁ : pbtcTriHasDirEdge f u₁ ((usOf u₁)[r₁.val]'r₁.isLt) = true :=
      hFanSetDir u₁ r₁ f hf_mem hr₁_set
    rw [hr₁_set] at hu₂_in_f
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂_in_f
    rcases hu₂_in_f with rfl | rfl | hu₂_next
    · exact absurd rfl hu₁₂
    · obtain ⟨k₁, k₂, y, hk₁, hk₂, hy₁, hy₂, hExDir, hseg₁, hseg₂⟩ :=
        hDirAlign u₁ _ hu₁₂ q hq f hf_mem hq_f hdir_r₁
      exact ⟨k₁, k₂, y, hk₁, hk₂, Or.inl ⟨hy₁, hy₂, hExDir, hseg₁, hseg₂⟩⟩
    · obtain ⟨hu₁_vc, _, _, _, hvc_vn, _⟩ := hVerts_distinct u₁ r₁
      have hvc_u₂ : (usOf u₁)[r₁.val]'r₁.isLt ≠ u₂ := by rwa [hu₂_next]
      have hf_set2 : pbtcTriFinset f = {u₁, (usOf u₁)[r₁.val]'r₁.isLt, u₂} := by
        rwa [← hu₂_next] at hr₁_set
      have hdir_21 : pbtcTriHasDirEdge f u₂ u₁ = true :=
        (hDirEdge_cyc f hf_mem u₁ ((usOf u₁)[r₁.val]'r₁.isLt) u₂
          hu₁_vc hu₁₂ hvc_u₂ hf_set2 hdir_r₁).2
      obtain ⟨k₂, k₁, y, hk₂, hk₁, hy₂, hy₁, hExDir, hseg₂, hseg₁⟩ :=
        hDirAlign u₂ u₁ hu₁₂.symm q ⟨hq.2, hq.1⟩ f hf_mem hq_f hdir_21
      exact ⟨k₁, k₂, y, hk₁, hk₂, Or.inr ⟨hy₂, hy₁, hExDir, hseg₂, hseg₁⟩⟩

  
  have hSector_0_1 : ∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      let d := (usOf u).length
      let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := (usOf u)[k.val]'k.isLt
      let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let tC := tChainOf u v_cur b
      let wC := wChainOf u v_cur b
      let m_k := wC.length
      let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC
      ∃ hLen : rim.length = 2 * m_k + 1,
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (rim.drop m_k) 0 s =
          (1 - s) • simpBarycenter M.n {ι_S u, ι_S v_cur} +
            s • cut2epSplitBaryPt M V_S (rim[m_k]'(by omega)) ∧
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
            ((rim.take (m_k + 1)).reverse) 0 s =
          (1 - s) • simpBarycenter M.n {ι_S u, ι_S v_cur} +
            s • cut2epSplitBaryPt M V_S (rim[m_k]'(by omega)) ∧
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (rim.drop m_k) 1 s =
          (1 - s) • simpBarycenter M.n {ι_S u, ι_S v_cur, ι_S v_next} +
            s • cut2epSplitBaryPt M V_S (rim[2 * m_k]'(by omega)) ∧
        cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
            ((rim.take (m_k + 1)).reverse) 1 s =
          (1 - s) • simpBarycenter M.n {ι_S u, ι_S v_cur, ι_S v_prev} +
            s • cut2epSplitBaryPt M V_S (rim[0]'(by omega)) := by
    intro u b k s hs
    let d := (usOf u).length
    let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := (usOf u)[k.val]'k.isLt
    let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let tC := tChainOf u v_cur b
    let wC := wChainOf u v_cur b
    let m_k := wC.length
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC
    have hHyp_fwd := (hFanRim u b k).2.2.1
    have hHyp_rev := (hFanRim u b k).2.2.2.1
    have hw1 : 1 ≤ wC.length := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.1
    have htLen : tC.length = wC.length + 1 := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hInterpRim.2.1 (ι_S u) (ι_S v_cur) tC wC hw1 htLen with
      ⟨⟨hLen, _, _⟩, _, hRim_same_rev, _, hDrop_rev⟩
    change rim.length = 2 * m_k + 1 at hLen
    change cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse = rim.reverse at hRim_same_rev
    change rim.reverse.drop m_k = (rim.take (m_k + 1)).reverse at hDrop_rev
    have hm_lt : m_k < rim.length := by omega
    have h2m_lt : 2 * m_k < rim.length := by omega
    have h0_lt : 0 < rim.length := by omega
    have hHalf_fwd := hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next) b
      tC wC hHyp_fwd
    have hHalf_rev := hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (ι_S v_prev) b
      tC.reverse wC.reverse hHyp_rev
    have hNext0 := hHalf_fwd.2.2.1 s hs hm_lt
    have hNext1 := hHalf_fwd.2.2.2.1 s hs h2m_lt
    let rim_rev := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse
    have hm_rev_lt : wC.reverse.length < rim_rev.length := by
      dsimp only [rim_rev, m_k] at hm_lt ⊢
      rw [hRim_same_rev]; simp only [List.length_reverse]; exact hm_lt
    have h2m_rev_lt : 2 * wC.reverse.length < rim_rev.length := by
      dsimp only [rim_rev, m_k] at h2m_lt ⊢
      rw [hRim_same_rev]; simp only [List.length_reverse]; exact h2m_lt
    have hDrop_eq : rim_rev.drop wC.reverse.length = (rim.take (m_k + 1)).reverse := by
      dsimp only [rim_rev]; rw [hRim_same_rev, List.length_reverse]; exact hDrop_rev
    have hRev_idx_m : rim_rev[wC.reverse.length]'hm_rev_lt = rim[m_k]'hm_lt := by
      have hidx : rim.length - 1 - m_k = m_k := by omega
      exact (hListGet_eq hm_rev_lt (by rw [List.length_reverse]; exact hm_lt)
        hRim_same_rev List.length_reverse).trans
        ((List.getElem_reverse _).trans (hGet_eq rim _ _ hidx))
    have hRev_idx_2m : rim_rev[2 * wC.reverse.length]'h2m_rev_lt = rim[0]'h0_lt := by
      have hidx : rim.length - 1 - 2 * m_k = 0 := by omega
      exact (hListGet_eq h2m_rev_lt (by rw [List.length_reverse]; exact h2m_lt)
        hRim_same_rev (congrArg (2 * ·) List.length_reverse)).trans
        ((List.getElem_reverse _).trans (hGet_eq rim _ _ hidx))
    have hPrev0_raw := hHalf_rev.2.2.1 s hs hm_rev_lt
    have hPrev1_raw := hHalf_rev.2.2.2.1 s hs h2m_rev_lt
    change cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
      (rim_rev.drop wC.reverse.length) 0 s = _ at hPrev0_raw
    change cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
      (rim_rev.drop wC.reverse.length) 1 s = _ at hPrev1_raw
    rw [hDrop_eq, hRev_idx_m] at hPrev0_raw
    rw [hDrop_eq, hRev_idx_2m] at hPrev1_raw
    exact ⟨hLen, hNext0, hPrev0_raw, hNext1, hPrev1_raw⟩

  have hWall_at_some : ∀ (u : Fin S.n) (b : Bool) (q : Fin S.n → ℝ) (s : ℝ)
      (k' : Fin (usOf u).length),
      (List.finRange (usOf u).length).find?
        (fun i => @decide (q ((usOf u)[i.val]'i.isLt) = q u) (Classical.propDecidable _)) =
        some k' →
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
        let us := usOf u
        let d := us.length
        let v'_prev := us[(k'.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt))
        let v'_cur := us[k'.val]'k'.isLt
        let v'_next := us[(k'.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt))
        let rim' := cut2epEdgeRimSimps (ι_S u) (ι_S v'_cur) (tChainOf u v'_cur b) (wChainOf u v'_cur b)
        let m' := (wChainOf u v'_cur b).length
        @ite _ (q v'_prev ≥ q v'_next) (Classical.propDecidable _)
          (cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v'_cur) (ι_S v'_prev)
            ((rim'.take (m' + 1)).reverse) (3 * q v'_prev) s)
          (cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v'_cur) (ι_S v'_next)
            (rim'.drop m') (3 * q v'_next) s) := by
    intro u b q s k' hfind
    have hVS_cl : @Finset.image (Fin S.n) (Fin M.n)
        (fun a b => Classical.propDecidable (a = b)) ι_S Finset.univ = V_S := by
      ext x; simp [V_S]
    dsimp only [cut2sbEvalWall]
    rw [hfind]
    dsimp only
    rw [hVS_cl]

  have hBranch_next : ∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      let d := (usOf u).length
      let v_cur := (usOf u)[k.val]'k.isLt
      let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
      let m_k := (wChainOf u v_cur b).length
      ∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_next,
        3 * q v_next ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - 3 * q v_next) • simpBarycenter S.n {u, v_cur} +
              (3 * q v_next) • simpBarycenter S.n {u, v_cur, v_next} ∧
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
          cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next)
            (rim.drop m_k) (3 * q v_next) s := by
    intro u b k s hs
    dsimp only
    let us := usOf u
    let d := us.length
    let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := us[k.val]'k.isLt
    let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
    let m_k := (wChainOf u v_cur b).length
    obtain ⟨hd3, hNodup, hu_not, _, _⟩ := hFan u
    obtain ⟨huvc, huvp, huvn, hvcp, hvcn, hvpn⟩ := (hFanRim u b k).1
    intro q hq
    obtain ⟨hσ, hq_eq, hqu, hqcur, hq_supp, _⟩ := hHalfSeg_fwd huvc huvn hvcn q hq
    have hq_prev0 : q v_prev = 0 := by
      apply hq_supp v_prev
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huvp.symm, hvcp.symm, hvpn⟩
    let pred : Fin d → Bool :=
      fun i => @decide (q (us[i.val]'i.isLt) = q u) (Classical.propDecidable _)
    have hpred_k : pred k = true := by
      dsimp only [pred]
      rw [decide_eq_true_eq]
      exact hqcur.trans hqu.symm
    have hnot_none : (List.finRange d).find? pred ≠ none := by
      intro hnone
      exact List.find?_eq_none.mp hnone k (List.mem_finRange k) hpred_k
    obtain ⟨k', hk'_find⟩ : ∃ k', (List.finRange d).find? pred = some k' :=
      Option.ne_none_iff_exists'.mp hnot_none
    have hqk'_eq : q (us[k'.val]'k'.isLt) = q u := by
      have hp := List.find?_some hk'_find
      dsimp only [pred] at hp
      exact decide_eq_true_eq.mp hp
    have hqu_pos : 0 < q u := by rw [hqu]; linarith [hσ.2]
    have husk'_in : us[k'.val]'k'.isLt ∈ ({u, v_cur, v_next} : Finset (Fin S.n)) := by
      by_contra hnot
      have h0 := hq_supp _ hnot
      linarith [hqk'_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at husk'_in
    refine ⟨hσ, hq_eq, ?_⟩
    rw [hWall_at_some u b q s k' hk'_find]
    rcases husk'_in with h_eq_u | h_eq_cur | h_eq_next
    · exfalso
      have hmem : us[k'.val]'k'.isLt ∈ usOf u := List.getElem_mem _
      rw [h_eq_u] at hmem; exact hu_not hmem
    · have hk'_eq_k : k' = k := Fin.ext (hNodup.getElem_inj_iff.mp h_eq_cur)
      subst k'
      dsimp only
      rcases lt_or_eq_of_le hσ.1 with hσ_pos | hσ_zero
      · have hnot_ge : ¬ (q v_prev ≥ q v_next) := by
          rw [hq_prev0]; linarith
        exact if_neg hnot_ge
      · have hqn0 : q v_next = 0 := by linarith
        have hge : q v_prev ≥ q v_next := by rw [hq_prev0, hqn0]
        rw [if_pos hge]
        have h3p : 3 * q v_prev = 0 := by rw [hq_prev0]; ring
        have h3n : 3 * q v_next = 0 := hσ_zero.symm
        obtain ⟨_, hN0, hP0, _, _⟩ := hSector_0_1 u b k s hs
        rw [h3p, h3n, hP0, hN0]
    · let k_next : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have hk'_eq_kn : k' = k_next := Fin.ext (hNodup.getElem_inj_iff.mp h_eq_next)
      subst k'
      have hqn_eq_u : q v_next = q u := by rwa [h_eq_next] at hqk'_eq
      have h3n1 : 3 * q v_next = 1 := by linarith [hqu, hqn_eq_u]
      have h3cur1 : 3 * q v_cur = 1 := by rw [hqcur, h3n1]; norm_num
      obtain ⟨_, hknp, _, _, _⟩ := hIdx_arith hd3 k
      let v'_prev := us[(k_next.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_next.isLt))
      let v'_next := us[(k_next.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_next.isLt))
      have hv'_prev_eq : v'_prev = v_cur := hGet_eq us _ _ hknp
      obtain ⟨_, _, hu_vn2, _, hvn_vn2, hvp'_vn2⟩ := (hFanRim u b k_next).1
      have hcur_vn2 : v_cur ≠ v'_next := by
        change _ ≠ v'_next
        rw [← hv'_prev_eq]
        exact hvp'_vn2
      have hq_vn2 : q v'_next = 0 := by
        apply hq_supp v'_next
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu_vn2.symm, hcur_vn2.symm, hvn_vn2.symm⟩
      have hge_kn : q v'_prev ≥ q v'_next := by
        rw [hv'_prev_eq, hq_vn2]; linarith [h3cur1]
      dsimp only
      change @ite _ (q v'_prev ≥ q v'_next) (Classical.propDecidable _) _ _ = _
      rw [if_pos hge_kn]
      obtain ⟨hLen_k, _, _, hNext1_k, _⟩ := hSector_0_1 u b k s hs
      obtain ⟨hLen_kn, _, _, _, hPrev1_kn⟩ := hSector_0_1 u b k_next s hs
      have h3vp'1 : 3 * q v'_prev = 1 := by rw [hv'_prev_eq]; exact h3cur1
      rw [h3vp'1, hPrev1_kn, h3n1, hNext1_k]
      dsimp only [ι_S, k_next, us, d] at hLen_kn hLen_k
      have hCorner := (hFanRim u b k).2.2.2.2.1 (by omega) (by omega)
      have hSet_comm : ({ι_S u, ι_S v_next, ι_S v'_prev} : Finset (Fin M.n)) =
          {ι_S u, ι_S v_cur, ι_S v_next} := by
        rw [hv'_prev_eq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hSet_comm, ← hCorner]

  have hBranch : ∀ (u : Fin S.n) (b : Bool) (k : Fin (usOf u).length) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      let d := (usOf u).length
      let v_prev := (usOf u)[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := (usOf u)[k.val]'k.isLt
      let v_next := (usOf u)[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
      let m_k := (wChainOf u v_cur b).length
      (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_prev,
        3 * q v_prev ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - 3 * q v_prev) • simpBarycenter S.n {u, v_cur} +
              (3 * q v_prev) • simpBarycenter S.n {u, v_cur, v_prev} ∧
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
          cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
            ((rim.take (m_k + 1)).reverse) (3 * q v_prev) s) ∧
      (∀ q ∈ cut2sbwDualHalfSeg S u v_cur v_next,
        3 * q v_next ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - 3 * q v_next) • simpBarycenter S.n {u, v_cur} +
              (3 * q v_next) • simpBarycenter S.n {u, v_cur, v_next} ∧
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s =
          cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_next)
            (rim.drop m_k) (3 * q v_next) s) := by
    intro u b k s hs
    dsimp only
    refine ⟨?_, hBranch_next u b k s hs⟩
    let us := usOf u
    let d := us.length
    let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let v_cur := us[k.val]'k.isLt
    let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) (tChainOf u v_cur b) (wChainOf u v_cur b)
    let m_k := (wChainOf u v_cur b).length
    obtain ⟨hd3, hNodup, hu_not, _, _⟩ := hFan u
    obtain ⟨huvc, huvp, huvn, hvcp, hvcn, hvpn⟩ := (hFanRim u b k).1
    intro q hq
    obtain ⟨hσ, hq_eq, hqu, hqcur, hq_supp, _⟩ := hHalfSeg_fwd huvc huvp hvcp q hq
    refine ⟨hσ, hq_eq, ?_⟩
    rcases lt_or_eq_of_le hσ.2 with hσ_lt1 | hσ_eq1
    · have hq_next0 : q v_next = 0 := by
        apply hq_supp v_next
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huvn.symm, hvcn.symm, hvpn.symm⟩
      let pred : Fin d → Bool :=
        fun i => @decide (q (us[i.val]'i.isLt) = q u) (Classical.propDecidable _)
      have hpred_k : pred k = true := by
        dsimp only [pred]
        rw [decide_eq_true_eq]
        exact hqcur.trans hqu.symm
      have hnot_none : (List.finRange d).find? pred ≠ none := by
        intro hnone
        exact List.find?_eq_none.mp hnone k (List.mem_finRange k) hpred_k
      obtain ⟨k', hk'_find⟩ : ∃ k', (List.finRange d).find? pred = some k' :=
        Option.ne_none_iff_exists'.mp hnot_none
      have hqk'_eq : q (us[k'.val]'k'.isLt) = q u := by
        have hp := List.find?_some hk'_find
        dsimp only [pred] at hp
        exact decide_eq_true_eq.mp hp
      have hqu_pos : 0 < q u := by rw [hqu]; linarith
      have husk'_in : us[k'.val]'k'.isLt ∈ ({u, v_cur, v_prev} : Finset (Fin S.n)) := by
        by_contra hnot
        have h0 := hq_supp _ hnot
        linarith [hqk'_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at husk'_in
      have hk'_eq_k : k' = k := by
        rcases husk'_in with h_eq_u | h_eq_cur | h_eq_prev
        · exfalso
          have hmem : us[k'.val]'k'.isLt ∈ usOf u := List.getElem_mem _
          rw [h_eq_u] at hmem; exact hu_not hmem
        · exact Fin.ext (hNodup.getElem_inj_iff.mp h_eq_cur)
        · exfalso
          rw [h_eq_prev, hqu] at hqk'_eq
          linarith
      subst k'
      rw [hWall_at_some u b q s k hk'_find]
      dsimp only
      have hge : q v_prev ≥ q v_next := by rw [hq_next0]; linarith [hσ.1]
      exact if_pos hge
    · let k_prev : Fin d := ⟨(k.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      obtain ⟨hkp1, _, _, _, _⟩ := hIdx_arith hd3 k
      let v_kp_next := us[(k_prev.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_prev.isLt))
      have hv_kp_next : v_kp_next = v_cur := hGet_eq us _ _ hkp1
      have hq_bary : q = simpBarycenter S.n {u, v_prev, v_kp_next} := by
        rw [hq_eq, hσ_eq1, sub_self, zero_smul, one_smul, zero_add, hv_kp_next]
        congr 1
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hq_mem_kp : q ∈ cut2sbwDualHalfSeg S u v_prev v_kp_next := by
        rw [hq_bary]
        exact right_mem_segment ℝ _ _
      have h3cur1 : 3 * q v_kp_next = 1 := by
        rw [hv_kp_next, hqcur, hσ_eq1]; norm_num
      have hEval_kp := (hBranch_next u b k_prev s hs q hq_mem_kp).2.2
      obtain ⟨hLen_kp, _, _, hNext1_kp, _⟩ := hSector_0_1 u b k_prev s hs
      obtain ⟨hLen_k, _, _, _, hPrev1_k⟩ := hSector_0_1 u b k s hs
      rw [hEval_kp, h3cur1, hNext1_kp, hσ_eq1, hPrev1_k]
      have hSet_comm : ({ι_S u, ι_S v_prev, ι_S v_kp_next} : Finset (Fin M.n)) =
          {ι_S u, ι_S v_cur, ι_S v_prev} := by
        rw [hv_kp_next]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      let rim_kp := cut2epEdgeRimSimps (ι_S u) (ι_S v_prev) (tChainOf u v_prev b) (wChainOf u v_prev b)
      let rim_kp_next := cut2epEdgeRimSimps (ι_S u) (ι_S v_kp_next)
        (tChainOf u v_kp_next b) (wChainOf u v_kp_next b)
      change rim_kp.length = 2 * (wChainOf u v_prev b).length + 1 at hLen_kp
      change rim.length = 2 * m_k + 1 at hLen_k
      have hlen_kp_next : rim_kp_next.length = rim.length := by
        dsimp only [rim_kp_next, rim]; rw [hv_kp_next]
      have hCorner_kp : rim_kp[2 * (wChainOf u v_prev b).length]'(by omega) =
          rim[0]'(by omega) := by
        have h2m_kp : 2 * (wChainOf u v_prev b).length < rim_kp.length := by omega
        have h0_kpn : 0 < rim_kp_next.length := by omega
        have hraw := (hFanRim u b k_prev).2.2.2.2.1 h2m_kp h0_kpn
        have hrim_eq : rim_kp_next = rim :=
          congrArg (fun v => cut2epEdgeRimSimps (ι_S u) (ι_S v) (tChainOf u v b) (wChainOf u v b))
            hv_kp_next
        exact hraw.trans (hListGet_eq _ _ hrim_eq rfl)
      rw [hSet_comm, hCorner_kp]

  have hPush_bary : ∀ A : Finset (Fin S.n),
      pbtcPushLinear ι_S (simpBarycenter S.n A) = simpBarycenter M.n (A.image ι_S) := by
    intro A
    have hcard : (A.image ι_S).card = A.card := Finset.card_image_of_injective A hInj_ιS
    ext z
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hz : z ∈ A.image ι_S
    · obtain ⟨i₀, hi₀_A, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.sum_eq_single i₀]
      · dsimp [simpBarycenter]
        rw [hcard, if_pos hi₀_A, if_pos hz, Pi.single_eq_same, mul_one]
      · intro i _ hi_ne
        have hne_img : ι_S i₀ ≠ ι_S i := hInj_ιS.ne hi_ne.symm
        rw [Pi.single_eq_of_ne hne_img, mul_zero]
      · intro h_abs
        exact absurd (Finset.mem_univ i₀) h_abs
    · have hzero : ∑ i : Fin S.n, simpBarycenter S.n A i *
          (Pi.single (ι_S i) (1 : ℝ) : Fin M.n → ℝ) z = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases hi_A : i ∈ A
        · have hne_z : z ≠ ι_S i := fun hEq =>
            hz (hEq ▸ Finset.mem_image_of_mem ι_S hi_A)
          rw [Pi.single_eq_of_ne hne_z, mul_zero]
        · dsimp [simpBarycenter]
          rw [if_neg hi_A, zero_mul]
      rw [hzero]
      dsimp [simpBarycenter]
      rw [if_neg hz]

  have hSector_ptwise : ∀ (u v_cur y : Fin S.n) (y_other : Fin M.n) (b : Bool)
      (tC : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)) (wC : List (Fin M.n))
      (rimHalf : List (Finset (Fin M.n))) (q : Fin S.n → ℝ) (s : ℝ),
      Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S v_cur) y_other (ι_S y) b tC wC →
      rimHalf = (cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC).drop wC.length →
      3 * q y ∈ Set.Icc (0 : ℝ) 1 →
      (q ∈ cut2sbDualStar S u ∧ q ∈ cut2sbDualStar S v_cur ∧
        (3 * q y = 1 → q ∈ cut2sbDualStar S y)) →
      s ∈ Set.Icc (0 : ℝ) 1 →
      let w := cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S y) rimHalf (3 * q y) s
      w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b ∧
      (∑ v ∈ V_S, w v) = 1 - s / 2 ∧
      cut2sbCupGamma V_S (ι_S u) w = 1 ∧
      (∀ u' : Fin S.n, w (ι_S u') = w (ι_S u) → q ∈ cut2sbDualStar S u') := by
    intro u v_cur y y_other b tC wC rimHalf q s hHyp hrimH hσ hTies hs
    subst hrimH
    rcases (hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) y_other (ι_S y) b tC wC hHyp).2.2.2.2.2
        (3 * q y) hσ s hs with
      ⟨hw_cup, hw_sum, _, _, hw_supp, hw_gam, _, hw_tie_y, _⟩
    let w := cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S y)
      ((cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC).drop wC.length) (3 * q y) s
    change w ∈ _ at hw_cup
    change (∑ z ∈ V_S, w z) = 1 - s / 2 at hw_sum
    change ∀ z ∈ V_S, z ≠ ι_S u → z ≠ ι_S v_cur → z ≠ ι_S y → w z = 0 at hw_supp
    change cut2sbCupGamma V_S (ι_S u) w = 1 at hw_gam
    change w (ι_S y) = w (ι_S u) ↔ 3 * q y = 1 at hw_tie_y
    have hwu_pos : 0 < w (ι_S u) := by
      by_contra hnotpos
      rcases hw_cup with ⟨_, _, _, _, _, _, hw_le_u⟩
      have hsum_nonpos : ∑ z ∈ V_S, w z ≤ 0 :=
        Finset.sum_nonpos (fun z hz => (hw_le_u z hz).trans (not_lt.mp hnotpos))
      linarith [hs.2, hw_sum]
    refine ⟨hw_cup, hw_sum, hw_gam, ?_⟩
    intro u' hwu'
    by_cases hu'_u : u' = u
    · subst hu'_u; exact hTies.1
    · by_cases hu'_cur : u' = v_cur
      · subst hu'_cur; exact hTies.2.1
      · by_cases hu'_y : u' = y
        · subst hu'_y; exact hTies.2.2 (hw_tie_y.mp hwu')
        · exfalso
          have hu'_in : ι_S u' ∈ V_S := Finset.mem_image_of_mem ι_S (Finset.mem_univ u')
          have hw0 : w (ι_S u') = 0 :=
            hw_supp (ι_S u') hu'_in (hInj_ιS.ne hu'_u) (hInj_ιS.ne hu'_cur) (hInj_ιS.ne hu'_y)
          linarith

  have hPosEq : ∀ (a c : Fin S.n) (k_a : Fin (usOf a).length) (k_c : Fin (usOf c).length)
      (y : Fin S.n) (b : Bool) (q : Fin S.n → ℝ) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 →
      (usOf a)[k_a.val]'k_a.isLt = c →
      (usOf c)[k_c.val]'k_c.isLt = a →
      (usOf a)[(k_a.val + 1) % (usOf a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_a.isLt)) = y →
      (usOf c)[(k_c.val + (usOf c).length - 1) % (usOf c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_c.isLt)) = y →
      (∃ f ∈ S.tris, pbtcTriHasDirEdge f a c = true) →
      q ∈ cut2sbwDualHalfSeg S a c y →
      q ∈ cut2sbwDualHalfSeg S c a y →
      cut2sbEvalWall S M ι_S usOf tChainOf wChainOf a b q s =
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf c b q s := by
    intro a c k_a k_c y b q s hs hk_a hk_c hy_a hy_c hDir hq_ac hq_ca
    have hEval_a : cut2sbEvalWall S M ι_S usOf tChainOf wChainOf a b q s =
        cut2sbEvalWallHalf M V_S (ι_S a) (ι_S c) (ι_S y)
          ((cut2epEdgeRimSimps (ι_S a) (ι_S c) (tChainOf a c b) (wChainOf a c b)).drop
            (wChainOf a c b).length) (3 * q y) s := by
      have hraw := (hBranch a b k_a s hs).2
      rw [hk_a, hy_a] at hraw
      exact (hraw q hq_ac).2.2
    have hEval_c : cut2sbEvalWall S M ι_S usOf tChainOf wChainOf c b q s =
        cut2sbEvalWallHalf M V_S (ι_S c) (ι_S a) (ι_S y)
          (((cut2epEdgeRimSimps (ι_S c) (ι_S a) (tChainOf c a b) (wChainOf c a b)).take
            ((wChainOf c a b).length + 1)).reverse) (3 * q y) s := by
      have hraw := (hBranch c b k_c s hs).1
      rw [hk_c, hy_c] at hraw
      exact (hraw q hq_ca).2.2
    have hHyp_ac := (hFanRim a b k_a).2.2.1
    rw [hk_a] at hHyp_ac
    have hw1 : 1 ≤ (wChainOf a c b).length := hHyp_ac.2.2.2.2.2.2.2.2.2.2.1
    have htLen : (tChainOf a c b).length = (wChainOf a c b).length + 1 :=
      hHyp_ac.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, ht_rev, hw_rev⟩ := hChainRev a c hDir b
    rcases hInterpRim.2.1 (ι_S a) (ι_S c) (tChainOf a c b) (wChainOf a c b) hw1 htLen with
      ⟨_, hRim_swap_rev, _, hTake_rev, _⟩
    have hRimHalf_eq :
        ((cut2epEdgeRimSimps (ι_S c) (ι_S a) (tChainOf c a b) (wChainOf c a b)).take
          ((wChainOf c a b).length + 1)).reverse =
        (cut2epEdgeRimSimps (ι_S a) (ι_S c) (tChainOf a c b) (wChainOf a c b)).drop
          (wChainOf a c b).length := by
      rw [ht_rev, hw_rev, List.length_reverse, hRim_swap_rev]
      exact hTake_rev
    rw [hEval_a, hEval_c, hRimHalf_eq]
    unfold cut2sbEvalWallHalf
    rw [Finset.pair_comm (ι_S c) (ι_S a), Finset.insert_comm (ι_S c) (ι_S a) {ι_S y}]

  refine ⟨hDualBdry_cover, hBranch, ?_, ?_⟩
  · intro u b
    let us := usOf u
    let d := us.length
    let segOf : Fin d × Bool → Set (Fin S.n → ℝ) := fun idx =>
      if idx.2 then
        cut2sbwDualHalfSeg S u (us[idx.1.val]'idx.1.isLt)
          (us[(idx.1.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.1.isLt)))
      else
        cut2sbwDualHalfSeg S u (us[idx.1.val]'idx.1.isLt)
          (us[(idx.1.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.1.isLt)))
    let cylOf : Fin d × Bool → Set ((Fin S.n → ℝ) × ℝ) :=
      fun idx => segOf idx ×ˢ Set.Icc (0 : ℝ) 1
    have hCyl_union : cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1 = ⋃ idx : Fin d × Bool, cylOf idx := by
      ext ⟨q, s⟩
      simp only [Set.mem_prod, hDualBdry_cover u, Set.mem_iUnion, Set.mem_union, cylOf, segOf]
      constructor
      · rintro ⟨⟨k, hprev | hnext⟩, hs⟩
        · exact ⟨(k, false), hprev, hs⟩
        · exact ⟨(k, true), hnext, hs⟩
      · rintro ⟨⟨k, dir⟩, hseg, hs⟩
        cases dir
        · exact ⟨⟨k, Or.inl hseg⟩, hs⟩
        · exact ⟨⟨k, Or.inr hseg⟩, hs⟩
    have hComp_seg : ∀ x z : Fin S.n → ℝ, IsCompact (segment ℝ x z) := by
      intro x z
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hClosed_cyl : ∀ idx : Fin d × Bool, IsClosed (cylOf idx) := by
      intro ⟨k, dir⟩
      have hComp_s : IsCompact (segOf (k, dir)) := by
        cases dir <;> exact hComp_seg _ _
      exact (hComp_s.prod isCompact_Icc).isClosed
    have hCont_wall : ContinuousOn
        (fun p : (Fin S.n → ℝ) × ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b p.1 p.2)
        (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hCyl_union]
      refine (locallyFinite_of_finite cylOf).continuousOn_iUnion hClosed_cyl ?_
      rintro ⟨k, dir⟩
      let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let v_cur := us[k.val]'k.isLt
      let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let tC := tChainOf u v_cur b
      let wC := wChainOf u v_cur b
      let m_k := wC.length
      let rim := cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC
      cases dir
      · have hHyp_fwd := (hFanRim u b k).2.2.1
        have hHyp_rev := (hFanRim u b k).2.2.2.1
        have hw1 : 1 ≤ wC.length := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.1
        have htLen : tC.length = wC.length + 1 := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.2.1
        rcases hInterpRim.2.1 (ι_S u) (ι_S v_cur) tC wC hw1 htLen with
          ⟨_, _, hRim_same_rev, _, hDrop_rev⟩
        have hCont_half :=
          (hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (ι_S v_prev) b
            tC.reverse wC.reverse hHyp_rev).1
        have hDrop_eq :
            (cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse).drop wC.reverse.length =
            (rim.take (m_k + 1)).reverse := by
          rw [hRim_same_rev, List.length_reverse]; exact hDrop_rev
        change ContinuousOn
          (fun x : ℝ × ℝ => cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
            ((cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse).drop wC.reverse.length)
            x.1 x.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) at hCont_half
        rw [hDrop_eq] at hCont_half
        let coord_prev : (Fin S.n → ℝ) × ℝ → ℝ × ℝ := fun p => (3 * p.1 v_prev, p.2)
        have hCont_coord : Continuous coord_prev :=
          (continuous_const.mul ((continuous_apply v_prev).comp continuous_fst)).prodMk continuous_snd
        have hMaps : Set.MapsTo coord_prev (cylOf (k, false))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          fun p hp => ⟨((hBranch u b k p.2 hp.2).1 p.1 hp.1).1, hp.2⟩
        refine (hCont_half.comp hCont_coord.continuousOn hMaps).congr ?_
        intro p hp
        exact ((hBranch u b k p.2 hp.2).1 p.1 hp.1).2.2
      · have hHyp_fwd := (hFanRim u b k).2.2.1
        have hCont_half :=
          (hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next) b tC wC hHyp_fwd).1
        let coord_next : (Fin S.n → ℝ) × ℝ → ℝ × ℝ := fun p => (3 * p.1 v_next, p.2)
        have hCont_coord : Continuous coord_next :=
          (continuous_const.mul ((continuous_apply v_next).comp continuous_fst)).prodMk continuous_snd
        have hMaps : Set.MapsTo coord_next (cylOf (k, true))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          fun p hp => ⟨((hBranch u b k p.2 hp.2).2 p.1 hp.1).1, hp.2⟩
        refine (hCont_half.comp hCont_coord.continuousOn hMaps).congr ?_
        intro p hp
        exact ((hBranch u b k p.2 hp.2).2 p.1 hp.1).2.2
    have hBase0 : ∀ q ∈ cut2sbDualBdry S u,
        cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q 0 = pbtcPushLinear ι_S q := by
      intro q hq
      have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [hDualBdry_cover u, Set.mem_iUnion] at hq
      rcases hq with ⟨k, hq_prev | hq_next⟩
      · obtain ⟨hσ, hq_eq, hEval⟩ := (hBranch u b k 0 hs0).1 q hq_prev
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let tC := tChainOf u v_cur b
        let wC := wChainOf u v_cur b
        have hHyp_fwd := (hFanRim u b k).2.2.1
        have hHyp_rev := (hFanRim u b k).2.2.2.1
        have hw1 : 1 ≤ wC.length := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.1
        have htLen : tC.length = wC.length + 1 := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.2.1
        rcases hInterpRim.2.1 (ι_S u) (ι_S v_cur) tC wC hw1 htLen with
          ⟨_, _, hRim_same_rev, _, hDrop_rev⟩
        have hBase_rev :=
          (hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_next) (ι_S v_prev) b
            tC.reverse wC.reverse hHyp_rev).2.1 (3 * q v_prev) hσ
        change cut2sbEvalWallHalf M V_S (ι_S u) (ι_S v_cur) (ι_S v_prev)
          ((cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse).drop wC.reverse.length)
          (3 * q v_prev) 0 = _ at hBase_rev
        rw [hRim_same_rev, List.length_reverse, hDrop_rev] at hBase_rev
        rw [hEval, hBase_rev]
        conv_rhs => rw [hq_eq]
        rw [map_add, map_smul, map_smul, hPush_bary, hPush_bary]
        simp [v_prev, v_cur, us, d]
      · obtain ⟨hσ, hq_eq, hEval⟩ := (hBranch u b k 0 hs0).2 q hq_next
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        have hHyp_fwd := (hFanRim u b k).2.2.1
        have hBase_fwd :=
          (hHalf M c₁ h_ext V_S (ι_S u) (ι_S v_cur) (ι_S v_prev) (ι_S v_next) b
            (tChainOf u v_cur b) (wChainOf u v_cur b) hHyp_fwd).2.1 (3 * q v_next) hσ
        rw [hEval, hBase_fwd]
        conv_rhs => rw [hq_eq]
        rw [map_add, map_smul, map_smul, hPush_bary, hPush_bary]
        simp [v_next, v_cur, us, d]
    have hPtwise : ∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        let w := cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s
        w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b ∧
        (∑ v ∈ V_S, w v) = 1 - s / 2 ∧
        cut2sbCupGamma V_S (ι_S u) w = 1 ∧
        (∀ u' : Fin S.n, w (ι_S u') = w (ι_S u) → q ∈ cut2sbDualStar S u') := by
      intro q hq s hs
      rw [hDualBdry_cover u, Set.mem_iUnion] at hq
      rcases hq with ⟨k, hq_prev | hq_next⟩
      · obtain ⟨hσ, _, hEval⟩ := (hBranch u b k s hs).1 q hq_prev
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let tC := tChainOf u v_cur b
        let wC := wChainOf u v_cur b
        have hHyp_fwd := (hFanRim u b k).2.2.1
        have hHyp_rev := (hFanRim u b k).2.2.2.1
        have hw1 : 1 ≤ wC.length := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.1
        have htLen : tC.length = wC.length + 1 := hHyp_fwd.2.2.2.2.2.2.2.2.2.2.2.1
        rcases hInterpRim.2.1 (ι_S u) (ι_S v_cur) tC wC hw1 htLen with
          ⟨_, _, hRim_same_rev, _, hDrop_rev⟩
        have hrimH : ((cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC wC).take (wC.length + 1)).reverse =
            (cut2epEdgeRimSimps (ι_S u) (ι_S v_cur) tC.reverse wC.reverse).drop wC.reverse.length := by
          rw [hRim_same_rev, List.length_reverse, hDrop_rev]
        dsimp only
        rw [hEval]
        exact hSector_ptwise u v_cur v_prev (ι_S v_next) b tC.reverse wC.reverse _ q s
          hHyp_rev hrimH hσ ((hHalfSeg_ties u k).1 q hq_prev) hs
      · obtain ⟨hσ, _, hEval⟩ := (hBranch u b k s hs).2 q hq_next
        let v_prev := us[(k.val + d - 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let v_cur := us[k.val]'k.isLt
        let v_next := us[(k.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        have hHyp_fwd := (hFanRim u b k).2.2.1
        dsimp only
        rw [hEval]
        exact hSector_ptwise u v_cur v_next (ι_S v_prev) b
          (tChainOf u v_cur b) (wChainOf u v_cur b) _ q s
          hHyp_fwd rfl hσ ((hHalfSeg_ties u k).2 q hq_next) hs
    exact ⟨hCont_wall, hBase0, hPtwise⟩
  · intro u₁ u₂ hu₁₂ b q hq s hs
    obtain ⟨k₁, k₂, y, hk₁, hk₂, hCase⟩ := hOverlap u₁ u₂ hu₁₂ q hq
    rcases hCase with ⟨hy₁, hy₂, hDir₁₂, hseg₁, hseg₂⟩ | ⟨hy₂, hy₁, hDir₂₁, hseg₂, hseg₁⟩
    · exact hPosEq u₁ u₂ k₁ k₂ y b q s hs hk₁ hk₂ hy₁ hy₂ hDir₁₂ hseg₁ hseg₂
    · exact (hPosEq u₂ u₁ k₂ k₁ y b q s hs hk₂ hk₁ hy₂ hy₁ hDir₂₁ hseg₂ hseg₁).symm


theorem cut2sbw_wall_2d_bij_and_lid_rim_bij : (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    Cut2SBWInterpAndRimListSpec →
    Cut2SBWHalfSectorSpec →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph)
      (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
      (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
        List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
      (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        usOf tChainOf wChainOf cycLidOf →
      Cut2SBWFanRimSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j) usOf tChainOf wChainOf →
      Cut2SBWBranchAndSeamSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j) usOf tChainOf wChainOf →
      let S := S_sph j
      let M := M₂_ext
      let ι_S := ι_sph₂ j
      let V_S : Finset (Fin M.n) := Finset.univ.image ι_S
      ∀ (u : Fin S.n) (b : Bool),
        let lidT := cut2epSphLidTris M c₁ h_ext V_S (ι_S u) b
        Set.BijOn
          (fun p : (Fin S.n → ℝ) × ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b p.1 p.2)
          (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1)
          {w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) w = 1} ∧
        Set.BijOn
          (fun q : Fin S.n → ℝ => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q 1)
          (cut2sbDualBdry S u)
          (cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT) ∧
        (cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT =
          {p ∈ cut2sbLocalLidSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) p = 1}) :=
by
  classical
  intro hDiskHom hInterp hHalf W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
    usOf tChainOf wChainOf cycLidOf hFC1 hSph hLid hFanRim hSeam
  intro S M ι_S V_S u b lidT
  have hTetCard4 : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  have hInj_ι : Function.Injective ι_S := (hSph.1 j).2.1
  have hNoSub : ∀ t ∈ M.tets, ¬ (zhTetFinset t ⊆ V_S) := (hSph.1 j).2.2.2.2.1
  have hFull2 : ∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ V_S →
      (∃ t ∈ M.tets, e ⊆ zhTetFinset t) →
      ∃ f ∈ S.tris, e ⊆ (pbtcTriFinset f).image ι_S := (hSph.1 j).2.2.2.2.2.1
  have hFull3 : ∀ g : Finset (Fin M.n), g.card = 3 → g ⊆ V_S →
      (∃ t ∈ M.tets, g ⊆ zhTetFinset t) →
      ∃ f ∈ S.tris, g = (pbtcTriFinset f).image ι_S := (hSph.1 j).2.2.2.2.2.2.1
  rcases hLid.2.1 u with ⟨hd3, husNd, huNotUs, _hFanUniq, hFanExh⟩
  rcases hSeam with ⟨hBdryUnion, hBranchEval, hWallBasic, _hCupSymm⟩
  rcases hWallBasic u b with ⟨_hWallCont, hWallZero, hWallProps⟩

  let us := usOf u
  let d := us.length
  have hd3_d : 3 ≤ d := hd3
  have hd_pos : 0 < d := by omega
  have hGetCongr : ∀ {α : Type} (l : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂) (hi : i₁ < l.length),
      l[i₁]'hi = l[i₂]'(h ▸ hi) := by
    intro α l i₁ i₂ h hi; subst h; rfl
  let W_eval : (Fin S.n → ℝ) → ℝ → (Fin M.n → ℝ) :=
    fun q s => cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s

  have hPushAt : ∀ (q : Fin S.n → ℝ) (x : Fin S.n),
      pbtcPushLinear ι_S q (ι_S x) = q x := by
    intro q x
    change (∑ i : Fin S.n, q i • Pi.single (ι_S i) (1 : ℝ)) (ι_S x) = q x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix
      have hne : ι_S x ≠ ι_S i := fun h => hix (hInj_ι h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))

  have hPushOut : ∀ (q : Fin S.n → ℝ) (z : Fin M.n),
      z ∉ V_S → pbtcPushLinear ι_S q z = 0 := by
    intro q z hz
    change (∑ i : Fin S.n, q i • Pi.single (ι_S i) (1 : ℝ)) z = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : z ≠ ι_S i := fun h => hz (by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [Pi.single_eq_of_ne hne]

  have hHalfSegBuild : ∀ {x y z : Fin S.n}, x ≠ y → x ≠ z → y ≠ z →
      ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        let q := (1 - σ) • simpBarycenter S.n {x, y} + σ • simpBarycenter S.n {x, y, z}
        q ∈ cut2sbwDualHalfSeg S x y z ∧ 3 * q z = σ := by
    intro x y z hxy hxz hyz σ hσ
    dsimp only
    constructor
    · change _ ∈ segment ℝ _ _
      rw [segment_eq_image]
      exact ⟨σ, hσ, rfl⟩
    · have hz2 : z ∉ ({x, y} : Finset (Fin S.n)) := by
        simp [Ne.symm hxz, Ne.symm hyz]
      have hc3 : ({x, y, z} : Finset (Fin S.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      have hb2 : simpBarycenter S.n {x, y} z = 0 := by
        simp [simpBarycenter, hz2]
      have hb3 : simpBarycenter S.n {x, y, z} z = 1 / 3 := by
        simp [simpBarycenter, hc3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb2, hb3]
      ring

  have hSum4 : ∀ {x₀ x₁ x₂ x₃ : Fin M.n} (z : Fin M.n → ℝ),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (∑ i : Fin M.n, z i = 1) →
      (∀ i : Fin M.n, i ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin M.n)) → z i = 0) →
      z x₀ + z x₁ + z x₂ + z x₃ = 1 := by
    intro x₀ x₁ x₂ x₃ z h01 h02 h03 h12 h13 h23 hsum hzero
    have hsub : ({x₀, x₁, x₂, x₃} : Finset (Fin M.n)) ⊆ Finset.univ := Finset.subset_univ _
    have hs : ∑ i ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin M.n)), z i = 1 := by
      rw [Finset.sum_subset hsub (fun i _ hi => hzero i hi)]
      exact hsum
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_pair h23] at hs
    linarith

  let vOf : Fin d → Fin S.n := fun k => us[k.val]'k.isLt
  let yOf : Fin d → Bool → Fin S.n := fun k dir =>
    if dir then us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
    else us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
  let yOtherOf : Fin d → Bool → Fin S.n := fun k dir =>
    if dir then us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)
    else us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)
  let tCOf : Fin d → Bool → List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) := fun k dir =>
    if dir then tChainOf u (vOf k) b else (tChainOf u (vOf k) b).reverse
  let wCOf : Fin d → Bool → List (Fin M.n) := fun k dir =>
    if dir then wChainOf u (vOf k) b else (wChainOf u (vOf k) b).reverse

  have hSectorSpec : ∀ (k : Fin d) (dir : Bool),
      (u ≠ vOf k ∧ u ≠ yOf k dir ∧ vOf k ≠ yOf k dir) ∧
      Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
        (ι_S (yOtherOf k dir)) (ι_S (yOf k dir)) b (tCOf k dir) (wCOf k dir) ∧
      cut2sbwDualHalfSeg S u (vOf k) (yOf k dir) ⊆ cut2sbDualBdry S u ∧
      (∀ q ∈ cut2sbwDualHalfSeg S u (vOf k) (yOf k dir), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        3 * q (yOf k dir) ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - 3 * q (yOf k dir)) • simpBarycenter S.n {u, vOf k} +
              (3 * q (yOf k dir)) • simpBarycenter S.n {u, vOf k, yOf k dir} ∧
        W_eval q s = cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k)) (ι_S (yOf k dir))
          ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir)).drop
            (wCOf k dir).length) (3 * q (yOf k dir)) s) := by
    intro k dir
    rcases hFanRim u b k with ⟨⟨hu_vc, hu_vp, hu_vn, hvc_vp, hvc_vn, _⟩, _, hHCFwd, hHCRev, _, _⟩
    cases dir
    · refine ⟨⟨hu_vc, hu_vp, hvc_vp⟩, hHCRev, ?_, ?_⟩
      · intro q hq
        rw [hBdryUnion u]
        exact Set.mem_iUnion.mpr ⟨k, Or.inl hq⟩
      · intro q hq s hs
        rcases (hBranchEval u b k s hs).1 q hq with ⟨h3q, hq_eq, hWeq⟩
        rcases hHCFwd with ⟨_, _, _, _, _, _, _, _, _, _, hw1, htLen, _⟩
        have hRimRev := hInterp.2.1 (ι_S u) (ι_S (vOf k))
          (tChainOf u (vOf k) b) (wChainOf u (vOf k) b) hw1 htLen
        have hEqRim : cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k))
            (tChainOf u (vOf k) b).reverse (wChainOf u (vOf k) b).reverse =
            (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k))
              (tChainOf u (vOf k) b) (wChainOf u (vOf k) b)).reverse := hRimRev.2.2.1
        have hDropRev : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k))
            (tChainOf u (vOf k) b) (wChainOf u (vOf k) b)).reverse.drop
            (wChainOf u (vOf k) b).length =
            ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k))
              (tChainOf u (vOf k) b) (wChainOf u (vOf k) b)).take
              ((wChainOf u (vOf k) b).length + 1)).reverse := hRimRev.2.2.2.2
        refine ⟨h3q, hq_eq, ?_⟩
        dsimp only [yOf, tCOf, wCOf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
        rw [hEqRim, hDropRev]
        exact hWeq
    · refine ⟨⟨hu_vc, hu_vn, hvc_vn⟩, hHCFwd, ?_, ?_⟩
      · intro q hq
        rw [hBdryUnion u]
        exact Set.mem_iUnion.mpr ⟨k, Or.inr hq⟩
      · intro q hq s hs
        exact (hBranchEval u b k s hs).2 q hq

  
  
  
  have hInj : Set.InjOn (fun p : (Fin S.n → ℝ) × ℝ => W_eval p.1 p.2)
      (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨q₁, s₁⟩ ⟨hq₁, hs₁⟩ ⟨q₂, s₂⟩ ⟨hq₂, hs₂⟩ hEqW
    dsimp only at hEqW
    have hsum₁ := (hWallProps q₁ hq₁ s₁ hs₁).2.1
    have hsum₂ := (hWallProps q₂ hq₂ s₂ hs₂).2.1
    have hs_eq : s₁ = s₂ := by
      have h : 1 - s₁ / 2 = 1 - s₂ / 2 := by
        calc 1 - s₁ / 2 = ∑ v ∈ V_S, W_eval q₁ s₁ v := hsum₁.symm
          _ = ∑ v ∈ V_S, W_eval q₂ s₂ v := by rw [hEqW]
          _ = 1 - s₂ / 2 := hsum₂
      linarith
    subst hs_eq
    refine Prod.ext ?_ rfl
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs_pos
    · 
      have h0₁ : W_eval q₁ 0 = pbtcPushLinear ι_S q₁ := hWallZero q₁ hq₁
      have h0₂ : W_eval q₂ 0 = pbtcPushLinear ι_S q₂ := hWallZero q₂ hq₂
      ext x
      calc q₁ x = pbtcPushLinear ι_S q₁ (ι_S x) := (hPushAt q₁ x).symm
        _ = W_eval q₁ 0 (ι_S x) := by rw [h0₁]
        _ = W_eval q₂ 0 (ι_S x) := by rw [hEqW]
        _ = pbtcPushLinear ι_S q₂ (ι_S x) := by rw [h0₂]
        _ = q₂ x := hPushAt q₂ x
    · 
      have hMemDir : ∀ q ∈ cut2sbDualBdry S u,
          ∃ (k : Fin d) (dir : Bool), q ∈ cut2sbwDualHalfSeg S u (vOf k) (yOf k dir) := by
        intro q hq
        rw [hBdryUnion u] at hq
        rcases Set.mem_iUnion.mp hq with ⟨k, hprev | hnext⟩
        · exact ⟨k, false, hprev⟩
        · exact ⟨k, true, hnext⟩
      obtain ⟨k₁, dir₁, hq₁_seg⟩ := hMemDir q₁ hq₁
      obtain ⟨k₂, dir₂, hq₂_seg⟩ := hMemDir q₂ hq₂
      obtain ⟨_, hHC₁, _, hSec₁⟩ := hSectorSpec k₁ dir₁
      obtain ⟨_, hHC₂, _, hSec₂⟩ := hSectorSpec k₂ dir₂
      obtain ⟨hσ₁, hq₁_form, hW₁_eq⟩ := hSec₁ q₁ hq₁_seg s₁ hs₁
      obtain ⟨hσ₂, hq₂_form, hW₂_eq⟩ := hSec₂ q₂ hq₂_seg s₁ hs₁
      let σ₁ := 3 * q₁ (yOf k₁ dir₁)
      let σ₂ := 3 * q₂ (yOf k₂ dir₂)
      let m₁ := (wCOf k₁ dir₁).length
      let m₂ := (wCOf k₂ dir₂).length
      let w := W_eval q₁ s₁
      let supp_VS := V_S.filter (fun z => 0 < w z)

      have hSuppChar : ∀ (k : Fin d) (dir : Bool) (σ : ℝ),
          σ ∈ Set.Icc (0 : ℝ) 1 →
          ∀ hHC : Cut2SBWHalfChainHyp M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
            (ι_S (yOtherOf k dir)) (ι_S (yOf k dir)) b (tCOf k dir) (wCOf k dir),
          cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k)) (ι_S (yOf k dir))
            ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir)).drop
              (wCOf k dir).length) σ s₁ = w →
          let m := (wCOf k dir).length
          (((m : ℝ) * σ ≤ ((m : ℝ) - 1) * s₁ →
              supp_VS = {ι_S u, ι_S (vOf k)} ∧ supp_VS.card = 2) ∧
           (((m : ℝ) - 1) * s₁ < (m : ℝ) * σ →
              supp_VS = {ι_S u, ι_S (vOf k), ι_S (yOf k dir)} ∧ supp_VS.card = 3)) := by
        intro k dir σ hσ hHC hw_half
        dsimp only
        rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
          (ι_S (yOtherOf k dir)) (ι_S (yOf k dir)) b (tCOf k dir) (wCOf k dir) hHC with
          ⟨_, _, _, _, _, hW_pt⟩
        rcases hW_pt σ hσ s₁ hs₁ with ⟨hw_cup, hw_sumVS, _, hw_uv, hw_zeroVS, _, hw_3y, _, _, _, _⟩
        rw [hw_half] at hw_cup hw_sumVS hw_uv hw_zeroVS hw_3y
        rcases hHC with ⟨hu_in, hv_in, _, hy_in, huv, _, huy, _, hvy, _, hw1_len, _⟩
        rcases hw_cup with ⟨t, _, _, _, hw_simp, _, hw_le_u⟩
        have hw_nonneg : ∀ i, 0 ≤ w i := hw_simp.1
        have hsub3 : ({ι_S u, ι_S (vOf k), ι_S (yOf k dir)} : Finset (Fin M.n)) ⊆ V_S := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu_in
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact hv_in
            · rw [Finset.mem_singleton.mp hz'']; exact hy_in
        have hsum3 : w (ι_S u) + w (ι_S (vOf k)) + w (ι_S (yOf k dir)) = 1 - s₁ / 2 := by
          have hs_eq3 : ∑ z ∈ V_S, w z =
              ∑ z ∈ ({ι_S u, ι_S (vOf k), ι_S (yOf k dir)} : Finset (Fin M.n)), w z := by
            refine (Finset.sum_subset hsub3 ?_).symm
            intro z hz hnot
            exact hw_zeroVS z hz
              (fun h => hnot (by simp [h]))
              (fun h => hnot (by simp [h]))
              (fun h => hnot (by simp [h]))
          rw [hs_eq3, Finset.sum_insert (by simp [huv, huy]), Finset.sum_pair hvy] at hw_sumVS
          linarith
        have hu_pos : 0 < w (ι_S u) := by
          have hy_le : w (ι_S (yOf k dir)) ≤ w (ι_S u) := hw_le_u _ hy_in
          have hs_le1 : s₁ ≤ 1 := hs₁.2
          linarith
        have hv_pos : 0 < w (ι_S (vOf k)) := by linarith [hw_uv]
        constructor
        · intro hle
          have hy_zero : w (ι_S (yOf k dir)) = 0 := by
            rw [if_pos hle] at hw_3y
            linarith
          have hsupp_eq : supp_VS = {ι_S u, ι_S (vOf k)} := by
            ext z
            simp only [supp_VS, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzVS, hz_pos⟩
              by_contra hnot
              push_neg at hnot
              by_cases hzy : z = ι_S (yOf k dir)
              · rw [hzy, hy_zero] at hz_pos; exact lt_irrefl 0 hz_pos
              · have h0 := hw_zeroVS z hzVS hnot.1 hnot.2 hzy
                rw [h0] at hz_pos; exact lt_irrefl 0 hz_pos
            · rintro (rfl | rfl)
              · exact ⟨hu_in, hu_pos⟩
              · exact ⟨hv_in, hv_pos⟩
          exact ⟨hsupp_eq, by rw [hsupp_eq, Finset.card_pair huv]⟩
        · intro hgt
          have hy_pos : 0 < w (ι_S (yOf k dir)) := by
            split_ifs at hw_3y with hc1 hc2
            · linarith
            · linarith
            · linarith
          have hsupp_eq : supp_VS = {ι_S u, ι_S (vOf k), ι_S (yOf k dir)} := by
            ext z
            simp only [supp_VS, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzVS, hz_pos⟩
              by_contra hnot
              push_neg at hnot
              have h0 := hw_zeroVS z hzVS hnot.1 hnot.2.1 hnot.2.2
              rw [h0] at hz_pos; exact lt_irrefl 0 hz_pos
            · rintro (rfl | rfl | rfl)
              · exact ⟨hu_in, hu_pos⟩
              · exact ⟨hv_in, hv_pos⟩
              · exact ⟨hy_in, hy_pos⟩
          have hcard3 : ({ι_S u, ι_S (vOf k), ι_S (yOf k dir)} : Finset (Fin M.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, huy]), Finset.card_pair hvy]
          exact ⟨hsupp_eq, by rw [hsupp_eq, hcard3]⟩

      have hSC₁ := hSuppChar k₁ dir₁ σ₁ hσ₁ hHC₁ hW₁_eq.symm
      have hSC₂ := hSuppChar k₂ dir₂ σ₂ hσ₂ hHC₂ (hW₂_eq.symm.trans hEqW.symm)
      by_cases hReg₁ : (m₁ : ℝ) * σ₁ ≤ ((m₁ : ℝ) - 1) * s₁
      · 
        obtain ⟨hsupp₁, hcard₁⟩ := hSC₁.1 hReg₁
        have hReg₂ : (m₂ : ℝ) * σ₂ ≤ ((m₂ : ℝ) - 1) * s₁ := by
          by_contra hnot₂
          have hgt₂ : ((m₂ : ℝ) - 1) * s₁ < (m₂ : ℝ) * σ₂ := lt_of_not_ge hnot₂
          have hcard₂ := (hSC₂.2 hgt₂).2
          omega
        obtain ⟨hsupp₂, _⟩ := hSC₂.1 hReg₂
        have hpair_eq : ({ι_S u, ι_S (vOf k₁)} : Finset (Fin M.n)) = {ι_S u, ι_S (vOf k₂)} :=
          hsupp₁.symm.trans hsupp₂
        have huv₁_ne : ι_S u ≠ ι_S (vOf k₁) := fun h => (hSectorSpec k₁ dir₁).1.1 (hInj_ι h)
        have huv₂_ne : ι_S u ≠ ι_S (vOf k₂) := fun h => (hSectorSpec k₂ dir₂).1.1 (hInj_ι h)
        have hv_eq : vOf k₁ = vOf k₂ := by
          have hmem : ι_S (vOf k₁) ∈ ({ι_S u, ι_S (vOf k₂)} : Finset (Fin M.n)) := by
            rw [← hpair_eq]; simp
          rcases Finset.mem_insert.mp hmem with h | h
          · exact False.elim (huv₁_ne h.symm)
          · exact hInj_ι (Finset.mem_singleton.mp h)
        have hk_eq : k₁ = k₂ := by
          apply Fin.ext
          exact (husNd.getElem_inj_iff).mp hv_eq
        subst hk_eq
        let wC := wChainOf u (vOf k₁) b
        let m := wC.length
        have hm_pos : 1 ≤ m := by
          rcases (hFanRim u b k₁).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, _⟩
          exact hw1
        have hm_rpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        let Φ : ℝ := ∑ c : Fin m, (c.val : ℝ) * w (wC[c.val]'c.isLt)
        have hPhiOf : ∀ (dir : Bool) (σ : ℝ),
            σ ∈ Set.Icc (0 : ℝ) 1 →
            ((wCOf k₁ dir).length : ℝ) * σ ≤ (((wCOf k₁ dir).length : ℝ) - 1) * s₁ →
            cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k₁)) (ι_S (yOf k₁ dir))
              ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k₁)) (tCOf k₁ dir) (wCOf k₁ dir)).drop
                (wCOf k₁ dir).length) σ s₁ = w →
            4 * Φ = s₁ * ((m : ℝ) - 1) + (if dir then 1 else -1) * (m : ℝ) * σ := by
          intro dir σ hσ hReg hw_eq
          have hHC := (hSectorSpec k₁ dir).2.1
          rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k₁))
            (ι_S (yOtherOf k₁ dir)) (ι_S (yOf k₁ dir)) b (tCOf k₁ dir) (wCOf k₁ dir) hHC with
            ⟨_, _, _, _, _, hW_pt⟩
          rcases hW_pt σ hσ s₁ hs₁ with ⟨_, _, hw_sumWC, _, _, _, _, _, _, hw_phi, _⟩
          have hphi_raw := hw_phi hs_pos hReg
          rw [hw_eq] at hw_sumWC hphi_raw
          cases dir
          · dsimp only [wCOf] at hw_sumWC hphi_raw
            simp only [Bool.false_eq_true, ↓reduceIte] at hw_sumWC hphi_raw
            have hw_sumWC' : (∑ c : Fin wC.reverse.length, w (wC.reverse[c.val]'c.isLt)) = s₁ / 2 := hw_sumWC
            have hphi_raw' : 4 * (∑ c : Fin wC.reverse.length, (c.val : ℝ) * w (wC.reverse[c.val]'c.isLt)) =
                s₁ * ((wC.reverse.length : ℝ) - 1) + (wC.reverse.length : ℝ) * σ := hphi_raw
            have hlen_rev : wC.reverse.length = m := List.length_reverse
            have hrev_id :
                (∑ c : Fin wC.reverse.length, (c.val : ℝ) * w (wC.reverse[c.val]'c.isLt)) =
                  ((m : ℝ) - 1) * (∑ c : Fin m, w (wC[c.val]'c.isLt)) - Φ := by
              have hcast :
                  (∑ c : Fin wC.reverse.length, (c.val : ℝ) * w (wC.reverse[c.val]'c.isLt)) =
                    ∑ c : Fin m, (c.val : ℝ) * w (wC.reverse[c.val]'(by rw [List.length_reverse]; exact c.isLt)) := by
                refine Finset.sum_equiv (finCongr hlen_rev) (fun _ => by simp) ?_
                intro c _
                rfl
              rw [hcast]
              have h1 :
                  (∑ c : Fin m, (c.val : ℝ) * w (wC.reverse[c.val]'(by rw [List.length_reverse]; exact c.isLt))) =
                    ∑ c : Fin m, ((c.rev.val : ℝ) * w (wC[c.val]'c.isLt)) := by
                refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) ?_
                intro c _
                have hget : wC.reverse[c.val]'(by rw [List.length_reverse]; exact c.isLt) =
                    wC[(Fin.revPerm c).val]'(Fin.revPerm c).isLt := by
                  rw [List.getElem_reverse]
                  congr 1
                  change wC.length - 1 - c.val = c.rev.val
                  rw [Fin.val_rev]
                  have := c.isLt; dsimp only [m] at this; omega
                rw [hget]
                have hval : c.val = (Fin.revPerm c).rev.val := by simp [Fin.revPerm]
                congr 2
              rw [h1]
              have h2 :
                  (∑ c : Fin m, ((c.rev.val : ℝ) * w (wC[c.val]'c.isLt))) =
                    ∑ c : Fin m, (((m : ℝ) - 1 - (c.val : ℝ)) * w (wC[c.val]'c.isLt)) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                have hnat : c.rev.val + c.val + 1 = m := by
                  rw [Fin.val_rev]; have := c.isLt; omega
                have hreal : (c.rev.val : ℝ) + (c.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hnat
                have hsub : (c.rev.val : ℝ) = (m : ℝ) - 1 - (c.val : ℝ) := by linarith
                rw [hsub]
              rw [h2]
              simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Φ]
            have hsum_m : (∑ c : Fin m, w (wC[c.val]'c.isLt)) = s₁ / 2 := by
              have hcast2 :
                  (∑ c : Fin m, w (wC[c.val]'c.isLt)) =
                    ∑ c : Fin wC.reverse.length, w (wC.reverse[c.val]'c.isLt) := by
                calc (∑ c : Fin m, w (wC[c.val]'c.isLt))
                    = ∑ c : Fin m, w (wC.reverse[c.val]'(by rw [List.length_reverse]; exact c.isLt)) := by
                      refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) ?_
                      intro c _
                      have hget : wC.reverse[(Fin.revPerm c).val]'(by rw [List.length_reverse]; exact (Fin.revPerm c).isLt) =
                          wC[c.val]'c.isLt := by
                        rw [List.getElem_reverse]
                        congr 1
                        change wC.length - 1 - (Fin.revPerm c).val = c.val
                        change wC.length - 1 - c.rev.val = c.val
                        rw [Fin.val_rev]
                        have := c.isLt; dsimp only [m] at this; omega
                      exact congrArg w hget.symm
                  _ = ∑ c : Fin wC.reverse.length, w (wC.reverse[c.val]'c.isLt) := by
                      refine Finset.sum_equiv (finCongr hlen_rev.symm) (fun _ => by simp) ?_
                      intro c _; rfl
              rw [hcast2, hw_sumWC']
            rw [hrev_id, hsum_m] at hphi_raw'
            have hm_eq : (wC.reverse.length : ℝ) = (m : ℝ) := by rw [List.length_reverse]
            rw [hm_eq] at hphi_raw'
            simp only [Bool.false_eq_true, ↓reduceIte]
            linarith [hphi_raw']
          · dsimp only [wCOf] at hphi_raw
            simp only [↓reduceIte] at hphi_raw ⊢
            simpa [one_mul] using hphi_raw
        have hPhi₁ := hPhiOf dir₁ σ₁ hσ₁ hReg₁ hW₁_eq.symm
        have hPhi₂ := hPhiOf dir₂ σ₂ hσ₂ hReg₂ (hW₂_eq.symm.trans hEqW.symm)
        have hEqRhs : s₁ * ((m : ℝ) - 1) + (if dir₁ then 1 else -1) * (m : ℝ) * σ₁ =
            s₁ * ((m : ℝ) - 1) + (if dir₂ then 1 else -1) * (m : ℝ) * σ₂ :=
          hPhi₁.symm.trans hPhi₂
        cases dir₁ <;> cases dir₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEqRhs
          have hσ_eq : σ₁ = σ₂ := by nlinarith [hm_rpos]
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [hσ_eq]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEqRhs
          have h0_1 : σ₁ = 0 := by nlinarith [hm_rpos, hσ₁.1, hσ₂.1]
          have h0_2 : σ₂ = 0 := by nlinarith [hm_rpos, hσ₁.1, hσ₂.1]
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [h0_1, h0_2]; simp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hEqRhs
          have h0_1 : σ₁ = 0 := by nlinarith [hm_rpos, hσ₁.1, hσ₂.1]
          have h0_2 : σ₂ = 0 := by nlinarith [hm_rpos, hσ₁.1, hσ₂.1]
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [h0_1, h0_2]; simp
        · simp only [↓reduceIte] at hEqRhs
          have hσ_eq : σ₁ = σ₂ := by nlinarith [hm_rpos]
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [hσ_eq]
      · 
        have hgt₁ : ((m₁ : ℝ) - 1) * s₁ < (m₁ : ℝ) * σ₁ := lt_of_not_ge hReg₁
        obtain ⟨hsupp₁, hcard₁⟩ := hSC₁.2 hgt₁
        have hgt₂ : ((m₂ : ℝ) - 1) * s₁ < (m₂ : ℝ) * σ₂ := by
          by_contra hnot₂
          have hle₂ : (m₂ : ℝ) * σ₂ ≤ ((m₂ : ℝ) - 1) * s₁ := le_of_not_gt hnot₂
          have hcard₂ := (hSC₂.1 hle₂).2
          omega
        obtain ⟨hsupp₂, _⟩ := hSC₂.2 hgt₂
        have htri_eq : ({ι_S u, ι_S (vOf k₁), ι_S (yOf k₁ dir₁)} : Finset (Fin M.n)) =
            {ι_S u, ι_S (vOf k₂), ι_S (yOf k₂ dir₂)} := hsupp₁.symm.trans hsupp₂
        have hvy_pair : ({vOf k₁, yOf k₁ dir₁} : Finset (Fin S.n)) = {vOf k₂, yOf k₂ dir₂} := by
          have herase : (({ι_S u, ι_S (vOf k₁), ι_S (yOf k₁ dir₁)} : Finset (Fin M.n)).erase (ι_S u)) =
              (({ι_S u, ι_S (vOf k₂), ι_S (yOf k₂ dir₂)} : Finset (Fin M.n)).erase (ι_S u)) :=
            congrArg (fun s => s.erase (ι_S u)) htri_eq
          have hn1 : ι_S u ∉ ({ι_S (vOf k₁), ι_S (yOf k₁ dir₁)} : Finset (Fin M.n)) := by
            rw [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => (hSectorSpec k₁ dir₁).1.1 (hInj_ι h),
                   fun h => (hSectorSpec k₁ dir₁).1.2.1 (hInj_ι h)⟩
          have hn2 : ι_S u ∉ ({ι_S (vOf k₂), ι_S (yOf k₂ dir₂)} : Finset (Fin M.n)) := by
            rw [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => (hSectorSpec k₂ dir₂).1.1 (hInj_ι h),
                   fun h => (hSectorSpec k₂ dir₂).1.2.1 (hInj_ι h)⟩
          rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at herase
          ext x
          constructor
          · intro hx
            have hmem : ι_S x ∈ ({ι_S (vOf k₂), ι_S (yOf k₂ dir₂)} : Finset (Fin M.n)) := by
              rw [← herase]
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · simp
              · rw [Finset.mem_singleton.mp hx']; simp
            rcases Finset.mem_insert.mp hmem with h | h
            · simp [hInj_ι h]
            · simp [hInj_ι (Finset.mem_singleton.mp h)]
          · intro hx
            have hmem : ι_S x ∈ ({ι_S (vOf k₁), ι_S (yOf k₁ dir₁)} : Finset (Fin M.n)) := by
              rw [herase]
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · simp
              · rw [Finset.mem_singleton.mp hx']; simp
            rcases Finset.mem_insert.mp hmem with h | h
            · simp [hInj_ι h]
            · simp [hInj_ι (Finset.mem_singleton.mp h)]

        let rOf : Fin d → Bool → ℕ := fun k dir =>
          if dir then k.val else (k.val + d - 1) % d
        have hr_lt : ∀ (k : Fin d) (dir : Bool), rOf k dir < d := by
          intro k dir; dsimp only [rOf]; split_ifs
          · exact k.isLt
          · exact Nat.mod_lt _ hd_pos
        have hr_succ : ∀ k : Fin d, ((k.val + d - 1) % d + 1) % d = k.val := by
          intro k
          have hk : k.val < d := k.isLt
          by_cases hk0 : k.val = 0
          · have hd1_mod : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hk0, Nat.zero_add, hd1_mod, show d - 1 + 1 = d by omega, Nat.mod_self]
          · have hlt : k.val - 1 < d := by omega
            have heq : k.val + d - 1 = d + (k.val - 1) := by omega
            have hm1 : (k.val - 1) % d = k.val - 1 := Nat.mod_eq_of_lt hlt
            rw [heq, Nat.add_mod_left, hm1,
                show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk]
        have hPairAsR : ∀ (k : Fin d) (dir : Bool),
            ({vOf k, yOf k dir} : Finset (Fin S.n)) =
              {us[rOf k dir]'(hr_lt k dir),
               us[(rOf k dir + 1) % d]'(Nat.mod_lt _ hd_pos)} := by
          intro k dir
          cases dir
          · dsimp only [vOf, yOf, rOf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.pair_comm]
            congr 2
            exact (hGetCongr us (hr_succ k) _).symm
          · dsimp only [vOf, yOf, rOf]
            simp only [↓reduceIte]
        have hr_eq : rOf k₁ dir₁ = rOf k₂ dir₂ := by
          have hp : ({us[rOf k₁ dir₁]'(hr_lt k₁ dir₁),
                      us[(rOf k₁ dir₁ + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin S.n)) =
                    {us[rOf k₂ dir₂]'(hr_lt k₂ dir₂),
                     us[(rOf k₂ dir₂ + 1) % d]'(Nat.mod_lt _ hd_pos)} :=
            (hPairAsR k₁ dir₁).symm.trans (hvy_pair.trans (hPairAsR k₂ dir₂))
          have hr₁ := hr_lt k₁ dir₁
          have hr₂ := hr_lt k₂ dir₂
          have hm1 : us[rOf k₁ dir₁]'hr₁ ∈
              ({us[rOf k₂ dir₂]'hr₂, us[(rOf k₂ dir₂ + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin S.n)) := by
            rw [← hp]; exact Finset.mem_insert_self _ _
          have hm2 : us[(rOf k₁ dir₁ + 1) % d]'(Nat.mod_lt _ hd_pos) ∈
              ({us[rOf k₂ dir₂]'hr₂, us[(rOf k₂ dir₂ + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin S.n)) := by
            rw [← hp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have h1_idx : rOf k₁ dir₁ = rOf k₂ dir₂ ∨ rOf k₁ dir₁ = (rOf k₂ dir₂ + 1) % d := by
            rcases Finset.mem_insert.mp hm1 with h | h
            · left; exact (husNd.getElem_inj_iff).mp h
            · right; exact (husNd.getElem_inj_iff).mp (Finset.mem_singleton.mp h)
          have h2_idx : (rOf k₁ dir₁ + 1) % d = rOf k₂ dir₂ ∨ (rOf k₁ dir₁ + 1) % d = (rOf k₂ dir₂ + 1) % d := by
            rcases Finset.mem_insert.mp hm2 with h | h
            · left; exact (husNd.getElem_inj_iff).mp h
            · right; exact (husNd.getElem_inj_iff).mp (Finset.mem_singleton.mp h)
          rcases h1_idx with h1 | h1
          · exact h1
          · rcases h2_idx with h2 | h2
            · exfalso
              by_cases c2 : rOf k₂ dir₂ + 1 < d
              · rw [Nat.mod_eq_of_lt c2] at h1
                by_cases c1 : rOf k₁ dir₁ + 1 < d
                · rw [Nat.mod_eq_of_lt c1] at h2; omega
                · have hc1 : rOf k₁ dir₁ + 1 = d := by omega
                  rw [hc1, Nat.mod_self] at h2; omega
              · have hc2 : rOf k₂ dir₂ + 1 = d := by omega
                rw [hc2, Nat.mod_self] at h1
                rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h2
                omega
            · exfalso
              rw [h1] at h2
              by_cases c2 : (rOf k₂ dir₂ + 1) % d + 1 < d
              · rw [Nat.mod_eq_of_lt c2] at h2; omega
              · have hlt2 : (rOf k₂ dir₂ + 1) % d < d := Nat.mod_lt _ hd_pos
                have hc2 : (rOf k₂ dir₂ + 1) % d + 1 = d := by omega
                rw [hc2, Nat.mod_self] at h2; omega

        by_cases hdir : dir₁ = dir₂
        · subst hdir
          have hk_eq : k₁ = k₂ := by
            apply Fin.ext
            cases dir₁
            · dsimp only [rOf] at hr_eq
              simp only [Bool.false_eq_true, ↓reduceIte] at hr_eq
              calc k₁.val = ((k₁.val + d - 1) % d + 1) % d := (hr_succ k₁).symm
                _ = ((k₂.val + d - 1) % d + 1) % d := by rw [hr_eq]
                _ = k₂.val := hr_succ k₂
            · dsimp only [rOf] at hr_eq
              simpa using hr_eq
          subst hk_eq
          rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k₁))
            (ι_S (yOtherOf k₁ dir₁)) (ι_S (yOf k₁ dir₁)) b (tCOf k₁ dir₁) (wCOf k₁ dir₁) hHC₁ with
            ⟨_, _, _, _, _, hW_pt⟩
          have h3y₁ := (hW_pt σ₁ hσ₁ s₁ hs₁).2.2.2.2.2.2.1
          have h3y₂ := (hW_pt σ₂ hσ₂ s₁ hs₁).2.2.2.2.2.2.1
          rw [hW₁_eq.symm] at h3y₁
          rw [hW₂_eq.symm, ← hEqW] at h3y₂
          have hm1_pos : 0 < (m₁ : ℝ) := by
            rcases hHC₁ with ⟨_, _, _, _, _, _, _, _, _, _, hw1, _⟩
            exact Nat.cast_pos.mpr (by omega)
          have hEq3y :
              (letI := Classical.propDecidable
               if (m₁ : ℝ) * σ₁ ≤ ((m₁ : ℝ) - 1) * s₁ then 0
               else if σ₁ ≤ s₁ then ((m₁ : ℝ) * σ₁ - ((m₁ : ℝ) - 1) * s₁) / 2
               else σ₁ - s₁ / 2) =
              (letI := Classical.propDecidable
               if (m₁ : ℝ) * σ₂ ≤ ((m₁ : ℝ) - 1) * s₁ then 0
               else if σ₂ ≤ s₁ then ((m₁ : ℝ) * σ₂ - ((m₁ : ℝ) - 1) * s₁) / 2
               else σ₂ - s₁ / 2) := h3y₁.symm.trans h3y₂
          have hnot1 : ¬ ((m₁ : ℝ) * σ₁ ≤ ((m₁ : ℝ) - 1) * s₁) := not_le_of_gt hgt₁
          have hnot2 : ¬ ((m₁ : ℝ) * σ₂ ≤ ((m₁ : ℝ) - 1) * s₁) := by
            change ¬ ((m₂ : ℝ) * σ₂ ≤ ((m₂ : ℝ) - 1) * s₁)
            exact not_le_of_gt hgt₂
          rw [if_neg hnot1, if_neg hnot2] at hEq3y
          have hσ_eq : σ₁ = σ₂ := by
            by_cases hc1 : σ₁ ≤ s₁ <;> by_cases hc2 : σ₂ ≤ s₁
            · rw [if_pos hc1, if_pos hc2] at hEq3y; nlinarith [hm1_pos]
            · rw [if_pos hc1, if_neg hc2] at hEq3y; nlinarith [hm1_pos]
            · rw [if_neg hc1, if_pos hc2] at hEq3y; nlinarith [hm1_pos]
            · rw [if_neg hc1, if_neg hc2] at hEq3y; linarith
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [hσ_eq]
        · 
          have hy_cross : yOf k₁ dir₁ = vOf k₂ ∧ yOf k₂ dir₂ = vOf k₁ := by
            cases dir₁ <;> cases dir₂
            · exact False.elim (hdir rfl)
            · dsimp only [rOf] at hr_eq
              simp only [Bool.false_eq_true, ↓reduceIte] at hr_eq
              dsimp only [vOf, yOf]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hGetCongr us hr_eq _, ?_⟩
              have hs := hr_succ k₁
              rw [hr_eq] at hs
              exact hGetCongr us hs _
            · dsimp only [rOf] at hr_eq
              simp only [Bool.false_eq_true, ↓reduceIte] at hr_eq
              dsimp only [vOf, yOf]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, hGetCongr us hr_eq.symm _⟩
              have hs := hr_succ k₂
              rw [← hr_eq] at hs
              exact hGetCongr us hs _
            · exact False.elim (hdir rfl)
          rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k₁))
            (ι_S (yOtherOf k₁ dir₁)) (ι_S (yOf k₁ dir₁)) b (tCOf k₁ dir₁) (wCOf k₁ dir₁) hHC₁ with
            ⟨_, _, _, _, _, hW_pt₁⟩
          rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k₂))
            (ι_S (yOtherOf k₂ dir₂)) (ι_S (yOf k₂ dir₂)) b (tCOf k₂ dir₂) (wCOf k₂ dir₂) hHC₂ with
            ⟨_, _, _, _, _, hW_pt₂⟩
          have huv₁ := (hW_pt₁ σ₁ hσ₁ s₁ hs₁).2.2.2.1
          have hy_iff₁ := (hW_pt₁ σ₁ hσ₁ s₁ hs₁).2.2.2.2.2.2.2.1
          have huv₂ := (hW_pt₂ σ₂ hσ₂ s₁ hs₁).2.2.2.1
          have hy_iff₂ := (hW_pt₂ σ₂ hσ₂ s₁ hs₁).2.2.2.2.2.2.2.1
          rw [hW₁_eq.symm] at huv₁ hy_iff₁
          rw [hW₂_eq.symm, ← hEqW] at huv₂ hy_iff₂
          have hσ₁_one : σ₁ = 1 := hy_iff₁.mp (by rw [hy_cross.1]; exact huv₂.symm)
          have hσ₂_one : σ₂ = 1 := hy_iff₂.mp (by rw [hy_cross.2]; exact huv₁.symm)
          have hset_eq : ({u, vOf k₁, yOf k₁ dir₁} : Finset (Fin S.n)) = {u, vOf k₂, yOf k₂ dir₂} :=
            congrArg (insert u) hvy_pair
          rw [hq₁_form, hq₂_form]
          change (1 - σ₁) • _ + σ₁ • _ = (1 - σ₂) • _ + σ₂ • _
          rw [hσ₁_one, hσ₂_one, hset_eq]
          simp

  
  
  
  have hSurj : ∀ w : Fin M.n → ℝ,
      w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b →
      cut2sbCupGamma V_S (ι_S u) w = 1 →
      ∃ q ∈ cut2sbDualBdry S u, ∃ s ∈ Set.Icc (0 : ℝ) 1, W_eval q s = w := by
    intro w hw_cup hw_gam
    rcases hw_cup with ⟨t, ht_mem, hu_tet, hSide, ⟨hw_nonneg, hw_sum1, hw_out_tet⟩, hw_half, hw_le_u⟩
    have hsumVS_le1 : (∑ v ∈ V_S, w v) ≤ 1 := by
      calc (∑ v ∈ V_S, w v) ≤ ∑ i : Fin M.n, w i := Finset.sum_le_univ_sum_of_nonneg hw_nonneg
        _ = 1 := hw_sum1
    let s : ℝ := 2 * (1 - ∑ v ∈ V_S, w v)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hsumVS_s : (∑ v ∈ V_S, w v) = 1 - s / 2 := by dsimp only [s]; ring

    
    have hne_erase : (V_S.erase (ι_S u)).Nonempty := by
      let v₀ := us[0]'hd_pos
      have huNotUs' : u ∉ us := huNotUs
      have hv₀_ne_u : v₀ ≠ u := by
        intro h
        have hmem : v₀ ∈ us := List.getElem_mem hd_pos
        rw [h] at hmem
        exact huNotUs' hmem
      refine ⟨ι_S v₀, Finset.mem_erase.mpr ⟨fun h => hv₀_ne_u (hInj_ι h), ?_⟩⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
    have hsup_eq : (V_S.erase (ι_S u)).sup' hne_erase (fun v => w v) = w (ι_S u) := by
      unfold cut2sbCupGamma at hw_gam
      rw [dif_pos hne_erase] at hw_gam
      linarith
    obtain ⟨z_star, hz_star_mem, hz_star_eq⟩ :=
      Finset.exists_mem_eq_sup' hne_erase (fun v => w v)
    obtain ⟨hz_ne_u, hz_in_VS⟩ := Finset.mem_erase.mp hz_star_mem
    obtain ⟨v_star, _, rfl⟩ := Finset.mem_image.mp hz_in_VS
    have hv_star_ne : v_star ≠ u := fun h => hz_ne_u (congrArg ι_S h)
    have hw_vstar : w (ι_S v_star) = w (ι_S u) := hz_star_eq.symm.trans hsup_eq

    
    have hInterCard_le3 : (zhTetFinset t ∩ V_S).card ≤ 3 := by
      have hssub : zhTetFinset t ∩ V_S ⊂ zhTetFinset t := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
        intro hEq
        apply hNoSub t ht_mem
        rw [← hEq]
        exact Finset.inter_subset_right
      have hlt : (zhTetFinset t ∩ V_S).card < (zhTetFinset t).card := Finset.card_lt_card hssub
      rw [hTetCard4 t ht_mem] at hlt
      omega
    have hsum_inter : (∑ z ∈ zhTetFinset t ∩ V_S, w z) = ∑ v ∈ V_S, w v := by
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro z hz hnot
      exact hw_out_tet z (fun ht => hnot (Finset.mem_inter.mpr ⟨ht, hz⟩))
    have hu_pos : 0 < w (ι_S u) := by
      have hle_sum : (∑ z ∈ zhTetFinset t ∩ V_S, w z) ≤ 3 * w (ι_S u) := by
        have h1 : (∑ z ∈ zhTetFinset t ∩ V_S, w z) ≤
            ∑ _z ∈ zhTetFinset t ∩ V_S, w (ι_S u) :=
          Finset.sum_le_sum fun z hz => hw_le_u z (Finset.mem_inter.mp hz).2
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hcard_r : ((zhTetFinset t ∩ V_S).card : ℝ) ≤ 3 := by exact_mod_cast hInterCard_le3
        have hu_nn : 0 ≤ w (ι_S u) := hw_nonneg (ι_S u)
        nlinarith
      linarith [hw_half, hsum_inter]
    let supp_VS := V_S.filter (fun z => 0 < w z)
    have hPairSubSupp : ({ι_S u, ι_S v_star} : Finset (Fin M.n)) ⊆ supp_VS := by
      intro z hz
      simp only [supp_VS, Finset.mem_filter]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), hu_pos⟩
      · rw [Finset.mem_singleton.mp hz']
        exact ⟨hz_in_VS, by linarith [hw_vstar]⟩
    have hSuppSubInter : supp_VS ⊆ zhTetFinset t ∩ V_S := by
      intro z hz
      obtain ⟨hzVS, hz_pos⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_inter.mpr ⟨?_, hzVS⟩
      by_contra hnot_t
      have h0 := hw_out_tet z hnot_t
      linarith
    have hPairCard2 : ({ι_S u, ι_S v_star} : Finset (Fin M.n)).card = 2 :=
      Finset.card_pair (Ne.symm hz_ne_u)
    have hSuppCardBounds : 2 ≤ supp_VS.card ∧ supp_VS.card ≤ (zhTetFinset t ∩ V_S).card :=
      ⟨by linarith [Finset.card_le_card hPairSubSupp], Finset.card_le_card hSuppSubInter⟩

    rcases eq_or_lt_of_le hs_Icc.1 with hs0 | hs_pos
    · 
      have hs_zero : s = 0 := hs0.symm
      have hsumVS_one : (∑ v ∈ V_S, w v) = 1 := by rw [hsumVS_s, hs_zero]; norm_num
      have hw_out_VS : ∀ i : Fin M.n, i ∉ V_S → w i = 0 := by
        have hcomp : (∑ i ∈ Finset.univ \ V_S, w i) = 0 := by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ V_S) (f := w)
          linarith [hw_sum1, hsumVS_one]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw_nonneg i)).mp hcomp
        intro i hi
        exact hall i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      have hex_tri : ∃ f ∈ S.tris, zhTetFinset t ∩ V_S ⊆ (pbtcTriFinset f).image ι_S := by
        have hcard_cases : (zhTetFinset t ∩ V_S).card = 2 ∨ (zhTetFinset t ∩ V_S).card = 3 := by
          omega
        rcases hcard_cases with hc2 | hc3
        · exact hFull2 (zhTetFinset t ∩ V_S) hc2 Finset.inter_subset_right
            ⟨t, ht_mem, Finset.inter_subset_left⟩
        · obtain ⟨f, hf, hEq⟩ := hFull3 (zhTetFinset t ∩ V_S) hc3 Finset.inter_subset_right
            ⟨t, ht_mem, Finset.inter_subset_left⟩
          exact ⟨f, hf, hEq.subset⟩
      obtain ⟨f, hf_mem, hf_sub⟩ := hex_tri
      let q : Fin S.n → ℝ := fun x => w (ι_S x)
      have hq_bdry : q ∈ cut2sbDualBdry S u := by
        refine ⟨⟨⟨f, hf_mem, ?_⟩, ?_⟩, v_star, hv_star_ne, hw_vstar⟩
        · refine ⟨fun x => hw_nonneg (ι_S x), ?_, ?_⟩
          · have himg : (∑ v ∈ V_S, w v) = ∑ x ∈ Finset.univ, w (ι_S x) :=
              Finset.sum_image (fun x _ y _ h => hInj_ι h)
            dsimp only [q]
            linarith [himg, hsumVS_one]
          · intro x hx_not
            dsimp only [q]
            by_contra hne0
            have hx_t : ι_S x ∈ zhTetFinset t := by
              by_contra hnt; exact hne0 (hw_out_tet (ι_S x) hnt)
            have hx_img : ι_S x ∈ (pbtcTriFinset f).image ι_S :=
              hf_sub (Finset.mem_inter.mpr ⟨hx_t, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
            rcases Finset.mem_image.mp hx_img with ⟨x', hx'_f, hx'_eq⟩
            exact hx_not (hInj_ι hx'_eq ▸ hx'_f)
        · intro x
          exact hw_le_u (ι_S x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      refine ⟨q, hq_bdry, s, hs_Icc, ?_⟩
      change cut2sbEvalWall S M ι_S usOf tChainOf wChainOf u b q s = w
      rw [hs_zero, hWallZero q hq_bdry]
      ext z
      by_cases hz : z ∈ V_S
      · rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        exact hPushAt q x
      · rw [hPushOut q z hz, hw_out_VS z hz]
    · 
      have hcard_2_or_3 : supp_VS.card = 2 ∨ supp_VS.card = 3 := by omega
      rcases hcard_2_or_3 with hSupp2 | hSupp3
      · 
        have hSuppEq : supp_VS = {ι_S u, ι_S v_star} :=
          (Finset.eq_of_subset_of_card_le hPairSubSupp (by omega)).symm
        have hw_zero_other_VS : ∀ z ∈ V_S, z ≠ ι_S u → z ≠ ι_S v_star → w z = 0 := by
          intro z hzVS hzu hzv
          by_contra hne0
          have hpos : 0 < w z := lt_of_le_of_ne (hw_nonneg z) (Ne.symm hne0)
          have hmem : z ∈ ({ι_S u, ι_S v_star} : Finset (Fin M.n)) := by
            rw [← hSuppEq]
            exact Finset.mem_filter.mpr ⟨hzVS, hpos⟩
          rcases Finset.mem_insert.mp hmem with rfl | hz'
          · exact hzu rfl
          · exact hzv (Finset.mem_singleton.mp hz')
        have hw_u_val : w (ι_S u) = (1 - s / 2) / 2 := by
          have hsum2 : (∑ z ∈ V_S, w z) = ∑ z ∈ ({ι_S u, ι_S v_star} : Finset (Fin M.n)), w z := by
            refine (Finset.sum_subset (hPairSubSupp.trans (Finset.filter_subset _ _)) ?_).symm
            intro z hz hnot
            exact hw_zero_other_VS z hz (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))
          rw [hsum2, Finset.sum_pair (Ne.symm hz_ne_u), hw_vstar] at hsumVS_s
          linarith
        have hw_vstar_val : w (ι_S v_star) = (1 - s / 2) / 2 := hw_vstar.trans hw_u_val

        
        have hPairInT : ({ι_S u, ι_S v_star} : Finset (Fin M.n)) ⊆ zhTetFinset t :=
          (hSuppEq ▸ hSuppSubInter).trans Finset.inter_subset_left
        have hPairInVS : ({ι_S u, ι_S v_star} : Finset (Fin M.n)) ⊆ V_S :=
          hSuppEq ▸ Finset.filter_subset _ _
        obtain ⟨f, hf_mem, hf_sub⟩ := hFull2 {ι_S u, ι_S v_star} hPairCard2 hPairInVS ⟨t, ht_mem, hPairInT⟩
        have hu_in_f : u ∈ pbtcTriFinset f := by
          rcases Finset.mem_image.mp (hf_sub (Finset.mem_insert_self _ _)) with ⟨x, hx, heq⟩
          rw [← hInj_ι heq]; exact hx
        have hv_in_f : v_star ∈ pbtcTriFinset f := by
          rcases Finset.mem_image.mp (hf_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨x, hx, heq⟩
          rw [← hInj_ι heq]; exact hx
        obtain ⟨k₀, hk₀_tri⟩ := hFanExh f hf_mem hu_in_f
        have hex_k : ∃ k : Fin d, vOf k = v_star := by
          rw [hk₀_tri] at hv_in_f
          rcases Finset.mem_insert.mp hv_in_f with rfl | hv'
          · exact False.elim (hv_star_ne rfl)
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact ⟨k₀, rfl⟩
            · exact ⟨⟨(k₀.val + 1) % d, Nat.mod_lt _ hd_pos⟩, (Finset.mem_singleton.mp hv'').symm⟩
        obtain ⟨k, hk_v⟩ := hex_k
        rcases hFanRim u b k with ⟨_, hEdgeLink, hHCFwd, hHCRev, _, _⟩
        let tC := tChainOf u (vOf k) b
        let wC := wChainOf u (vOf k) b
        let m := wC.length
        let rim := cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) tC wC
        let b_e := simpBarycenter M.n {ι_S u, ι_S (vOf k)}
        rcases hHCFwd with ⟨hu_in_raw, hv_in_raw, hyp_in_raw, hyn_in_raw,
          huv_ne_raw, huy_p_raw, huy_n_raw, hvy_p_raw, hvy_n_raw, _,
          hw1_len, htLen, hwNd, hwOutVS, _, ht0_eq_raw, hta_eq_raw, htL_eq_raw⟩
        obtain ⟨hRimLen_raw, hRimEven_raw, hRimOdd_raw⟩ :=
          (hInterp.2.1 (ι_S u) (ι_S (vOf k)) tC wC hw1_len htLen).1
        have hu_in : ι_S u ∈ V_S := hu_in_raw
        have hv_in : ι_S (vOf k) ∈ V_S := hv_in_raw
        have hyp_in : ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)) ∈ V_S := hyp_in_raw
        have hyn_in : ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)) ∈ V_S := hyn_in_raw
        have huv_ne : ι_S u ≠ ι_S (vOf k) := huv_ne_raw
        have huy_p : ι_S u ≠ ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)) := huy_p_raw
        have huy_n : ι_S u ≠ ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)) := huy_n_raw
        have hvy_p : ι_S (vOf k) ≠ ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)) := hvy_p_raw
        have hvy_n : ι_S (vOf k) ≠ ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)) := hvy_n_raw
        have hm_ge1 : 1 ≤ m := hw1_len
        have htC_len : tC.length = m + 1 := htLen
        have hwC_nd : wC.Nodup := hwNd
        have hwC_out : ∀ w ∈ wC, w ∉ V_S := hwOutVS
        have hRimLen : rim.length = 2 * m + 1 := hRimLen_raw
        have ht0_eq : ∀ (h0 : 0 < m) (ht0 : 0 < tC.length),
            zhTetFinset (tC[0]'ht0) =
              {ι_S u, ι_S (vOf k), ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos)), wC[0]'h0} := ht0_eq_raw
        have hta_eq : ∀ (a : ℕ) (ha : a + 1 < m) (hta : a + 1 < tC.length),
            zhTetFinset (tC[a + 1]'hta) =
              {ι_S u, ι_S (vOf k), wC[a]'(Nat.lt_of_succ_lt ha), wC[a + 1]'ha} := hta_eq_raw
        have htL_eq : ∀ (hL : 0 < m) (htL : m < tC.length),
            zhTetFinset (tC[m]'htL) =
              {ι_S u, ι_S (vOf k), ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos)),
               wC[m - 1]'(Nat.sub_lt hL Nat.zero_lt_one)} := htL_eq_raw
        have hRimEven : ∀ (a : ℕ) (ha : a ≤ m),
            rim[2 * a]'(by omega) = zhTetFinset (tC[a]'(by omega)) := hRimEven_raw
        have hRimOdd : ∀ (a : ℕ) (ha : a < m),
            rim[2 * a + 1]'(by omega) = {ι_S u, ι_S (vOf k), wC[a]'ha} := hRimOdd_raw

        
        have hRealizeSeg : ∀ (r : ℕ) (hr : r < 2 * m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
            ∃ q ∈ cut2sbDualBdry S u,
              W_eval q s = (1 - s) • b_e +
                s • ((1 - β) • cut2epSplitBaryPt M V_S (rim[r]'(by omega)) +
                     β • cut2epSplitBaryPt M V_S (rim[r + 1]'(by omega))) := by
          intro r hr β hβ
          have hm_rpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          by_cases hmr : m ≤ r
          · let j_idx : Fin m := ⟨r - m, by omega⟩
            have hfrac : (((j_idx.val : ℝ) + β) / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · exact div_nonneg (by have : (0 : ℝ) ≤ j_idx.val := Nat.cast_nonneg _; linarith [hβ.1])
                  (le_of_lt hm_rpos)
              · rw [div_le_one hm_rpos]
                have hj_lt : j_idx.val + 1 ≤ m := j_idx.isLt
                have hj_r : (j_idx.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
                linarith [hβ.2]
            let σ : ℝ := s * (((j_idx.val : ℝ) + β) / (m : ℝ))
            have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (le_of_lt hs_pos) hfrac.1,
               mul_le_one₀ hs_Icc.2 hfrac.1 hfrac.2⟩
            obtain ⟨hdist, hHC_t, hSubBdry, hSec_t⟩ := hSectorSpec k true
            obtain ⟨hq_seg, h3q_eq⟩ := hHalfSegBuild hdist.1 hdist.2.1 hdist.2.2 σ hσ
            let q := (1 - σ) • simpBarycenter S.n {u, vOf k} + σ • simpBarycenter S.n {u, vOf k, yOf k true}
            have hW_eq := (hSec_t q hq_seg s hs_Icc).2.2
            rw [h3q_eq] at hW_eq
            rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
              (ι_S (yOtherOf k true)) (ι_S (yOf k true)) b (tCOf k true) (wCOf k true) hHC_t with
              ⟨_, _, _, _, _, hW_pt⟩
            have hseg := (hW_pt 0 ⟨le_rfl, zero_le_one⟩ s hs_Icc).2.2.2.2.2.2.2.2.2.2 hs_pos j_idx β hβ hRimLen_raw
            refine ⟨q, hSubBdry hq_seg, ?_⟩
            rw [hW_eq]
            dsimp only [tCOf, wCOf, σ] at hseg ⊢
            simp only [↓reduceIte] at hseg ⊢
            change cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k)) (ι_S (yOf k true))
                (List.drop m rim) (s * (((j_idx.val : ℝ) + β) / (m : ℝ))) s = _ at hseg ⊢
            rw [hseg]
            have hidx0 : m + j_idx.val = r := by dsimp only [j_idx]; omega
            have hidx1 : m + j_idx.val + 1 = r + 1 := by dsimp only [j_idx]; omega
            congr 3
            · congr 2; exact hGetCongr rim hidx0 _
            · congr 2; exact hGetCongr rim hidx1 _
          · let j_idx : Fin m := ⟨m - 1 - r, by omega⟩
            let β' : ℝ := 1 - β
            have hβ' : β' ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [β']; linarith [hβ.2], by dsimp only [β']; linarith [hβ.1]⟩
            have hfrac : (((j_idx.val : ℝ) + β') / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · exact div_nonneg (by have : (0 : ℝ) ≤ j_idx.val := Nat.cast_nonneg _; linarith [hβ'.1])
                  (le_of_lt hm_rpos)
              · rw [div_le_one hm_rpos]
                have hj_lt : j_idx.val + 1 ≤ m := j_idx.isLt
                have hj_r : (j_idx.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
                linarith [hβ'.2]
            let σ : ℝ := s * (((j_idx.val : ℝ) + β') / (m : ℝ))
            have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (le_of_lt hs_pos) hfrac.1,
               mul_le_one₀ hs_Icc.2 hfrac.1 hfrac.2⟩
            obtain ⟨hdist, hHC_f, hSubBdry, hSec_f⟩ := hSectorSpec k false
            obtain ⟨hq_seg, h3q_eq⟩ := hHalfSegBuild hdist.1 hdist.2.1 hdist.2.2 σ hσ
            let q := (1 - σ) • simpBarycenter S.n {u, vOf k} + σ • simpBarycenter S.n {u, vOf k, yOf k false}
            have hW_eq := (hSec_f q hq_seg s hs_Icc).2.2
            rw [h3q_eq] at hW_eq
            have hEqRimRev : cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) tC.reverse wC.reverse = rim.reverse :=
              (hInterp.2.1 (ι_S u) (ι_S (vOf k)) tC wC hm_ge1 htC_len).2.2.1
            have hRimRevLen : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) tC.reverse wC.reverse).length =
                2 * wC.reverse.length + 1 := by
              rw [hEqRimRev, List.length_reverse, List.length_reverse]; exact hRimLen
            have hLen_f : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false)).length =
                2 * (wCOf k false).length + 1 := by
              dsimp only [tCOf, wCOf]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hRimRevLen
            rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
              (ι_S (yOtherOf k false)) (ι_S (yOf k false)) b (tCOf k false) (wCOf k false) hHC_f with
              ⟨_, _, _, _, _, hW_pt⟩
            let j_rev : Fin (wCOf k false).length := ⟨j_idx.val, by
              dsimp only [wCOf]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
              exact j_idx.isLt⟩
            have hseg := (hW_pt 0 ⟨le_rfl, zero_le_one⟩ s hs_Icc).2.2.2.2.2.2.2.2.2.2 hs_pos j_rev β' hβ' hLen_f
            refine ⟨q, hSubBdry hq_seg, ?_⟩
            rw [hW_eq]
            have hσ_eq : s * (((j_rev.val : ℝ) + β') / ((wCOf k false).length : ℝ)) = σ := by
              dsimp only [j_rev, wCOf, m, σ]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
              rfl
            rw [← hσ_eq, hseg]
            have hget0 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_rev.val]'(by
                have := j_rev.isLt; omega) = rim[r + 1]'(by omega) := by
              dsimp only [tCOf, wCOf, j_rev]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcongr : ∀ (l₁ l₂ : List (Finset (Fin M.n))) (heq : l₁ = l₂) (idx : ℕ) (h₁ : idx < l₁.length),
                  l₁[idx]'h₁ = l₂[idx]'(heq ▸ h₁) := by
                rintro l₁ _ rfl idx _; rfl
              rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
              refine hGetCongr rim ?_ _
              rw [List.length_reverse]
              dsimp only [j_idx] at hmr hRimLen ⊢
              change rim.length - 1 - (m + (m - 1 - r)) = r + 1
              omega
            have hget1 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_rev.val + 1]'(by
                have := j_rev.isLt; omega) = rim[r]'(by omega) := by
              dsimp only [tCOf, wCOf, j_rev]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcongr : ∀ (l₁ l₂ : List (Finset (Fin M.n))) (heq : l₁ = l₂) (idx : ℕ) (h₁ : idx < l₁.length),
                  l₁[idx]'h₁ = l₂[idx]'(heq ▸ h₁) := by
                rintro l₁ _ rfl idx _; rfl
              rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
              refine hGetCongr rim ?_ _
              rw [List.length_reverse]
              dsimp only [j_idx] at hmr hRimLen ⊢
              change rim.length - 1 - (m + (m - 1 - r) + 1) = r
              omega
            rw [hget0, hget1]
            dsimp only [β', b_e]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring

        
        have hSplitOdd : ∀ (c : ℕ) (hc : c < m),
            cut2epSplitBaryPt M V_S (rim[2 * c + 1]'(by omega)) =
              (1 / 2 : ℝ) • b_e + (1 / 2 : ℝ) • simpBarycenter M.n {wC[c]'hc} := by
          intro c hc
          rw [hRimOdd c hc]
          have hwc_out : wC[c]'hc ∉ V_S := hwC_out _ (List.getElem_mem hc)
          have hinter : ({ι_S u, ι_S (vOf k), wC[c]'hc} : Finset (Fin M.n)) ∩ V_S = {ι_S u, ι_S (vOf k)} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hzVS⟩
              · left; rfl
              · right; rfl
              · exact False.elim (hwc_out hzVS)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu_in⟩
              · exact ⟨Or.inr (Or.inl rfl), hv_in⟩
          have hsdiff : ({ι_S u, ι_S (vOf k), wC[c]'hc} : Finset (Fin M.n)) \ V_S = {wC[c]'hc} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hzOut⟩
              · exact False.elim (hzOut hu_in)
              · exact False.elim (hzOut hv_in)
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hwc_out⟩
          unfold cut2epSplitBaryPt
          rw [hinter, hsdiff, if_pos ⟨⟨ι_S u, by simp⟩, ⟨wC[c]'hc, by simp⟩⟩]

        have hSplitEven : ∀ (c : ℕ) (hc1 : c + 1 < m),
            cut2epSplitBaryPt M V_S (rim[2 * (c + 1)]'(by omega)) =
              (1 / 2 : ℝ) • b_e +
              (1 / 4 : ℝ) • simpBarycenter M.n {wC[c]'(Nat.lt_of_succ_lt hc1)} +
              (1 / 4 : ℝ) • simpBarycenter M.n {wC[c + 1]'hc1} := by
          intro c hc1
          have hc : c < m := Nat.lt_of_succ_lt hc1
          rw [hRimEven (c + 1) (by omega), hta_eq c hc1 (by omega)]
          have hw0_out : wC[c]'hc ∉ V_S := hwC_out _ (List.getElem_mem hc)
          have hw1_out : wC[c + 1]'hc1 ∉ V_S := hwC_out _ (List.getElem_mem hc1)
          have hw_ne : wC[c]'hc ≠ wC[c + 1]'hc1 := by
            intro h; have := (hwC_nd.getElem_inj_iff).mp h; omega
          have hinter : ({ι_S u, ι_S (vOf k), wC[c]'hc, wC[c + 1]'hc1} : Finset (Fin M.n)) ∩ V_S =
              {ι_S u, ι_S (vOf k)} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzVS⟩
              · left; rfl
              · right; rfl
              · exact False.elim (hw0_out hzVS)
              · exact False.elim (hw1_out hzVS)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hu_in⟩
              · exact ⟨Or.inr (Or.inl rfl), hv_in⟩
          have hsdiff : ({ι_S u, ι_S (vOf k), wC[c]'hc, wC[c + 1]'hc1} : Finset (Fin M.n)) \ V_S =
              {wC[c]'hc, wC[c + 1]'hc1} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hzOut⟩
              · exact False.elim (hzOut hu_in)
              · exact False.elim (hzOut hv_in)
              · left; rfl
              · right; rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw0_out⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw1_out⟩
          have hPairBary : (1 / 2 : ℝ) • simpBarycenter M.n {wC[c]'hc, wC[c + 1]'hc1} =
              (1 / 4 : ℝ) • simpBarycenter M.n {wC[c]'hc} +
              (1 / 4 : ℝ) • simpBarycenter M.n {wC[c + 1]'hc1} := by
            have hc_pair : ({wC[c]'hc, wC[c + 1]'hc1} : Finset (Fin M.n)).card = 2 := Finset.card_pair hw_ne
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hc_pair,
              Finset.card_singleton, Finset.mem_insert, Finset.mem_singleton]
            by_cases hi0 : i = wC[c]'hc
            · rw [hi0]; simp [hw_ne]; norm_num
            · by_cases hi1 : i = wC[c + 1]'hc1
              · rw [hi1]; simp [Ne.symm hw_ne]; norm_num
              · simp [hi0, hi1]
          unfold cut2epSplitBaryPt
          rw [hinter, hsdiff, if_pos ⟨⟨ι_S u, by simp⟩, ⟨wC[c]'hc, by simp⟩⟩]
          change (1 / 2 : ℝ) • b_e + (1 / 2 : ℝ) • simpBarycenter M.n {wC[c]'hc, wC[c + 1]'hc1} = _
          rw [hPairBary, ← add_assoc]

        
        have ht_in_tC : t ∈ tC := by
          have hpair_eq : ({ι_S u, ι_S (vOf k)} : Finset (Fin M.n)) = {ι_S u, ι_S v_star} := by
            rw [hk_v]
          exact hEdgeLink.2.2.2.2.2.2.1 t ht_mem (hpair_eq ▸ hPairInT) hSide
        obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp ht_in_tC
        have hbe_u : b_e (ι_S u) = 1 / 2 := by
          dsimp only [b_e]; simp [simpBarycenter, Finset.card_pair huv_ne]
        have hbe_v : b_e (ι_S (vOf k)) = 1 / 2 := by
          dsimp only [b_e]; simp [simpBarycenter, Finset.card_pair huv_ne]
        have hw_vk_val : w (ι_S (vOf k)) = (1 - s / 2) / 2 := by rw [hk_v]; exact hw_vstar_val

        by_cases ha0 : a = 0
        · 
          subst ha0
          have h0_m : 0 < m := by omega
          have htet0 := ht0_eq h0_m ha_lt
          rw [htet0] at hw_out_tet
          have hw0_out : wC[0]'h0_m ∉ V_S := hwC_out _ (List.getElem_mem h0_m)
          have hyp_zero : w (ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos))) = 0 :=
            hw_zero_other_VS _ hyp_in (Ne.symm huy_p) (by rw [← hk_v]; exact Ne.symm hvy_p)
          have hsum_4 := @hSum4 (ι_S u) (ι_S (vOf k))
            (ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos))) (wC[0]'h0_m) w
            huv_ne huy_p (by intro h; rw [h] at hu_in; exact hw0_out hu_in)
            hvy_p (by intro h; rw [h] at hv_in; exact hw0_out hv_in)
            (by intro h; rw [h] at hyp_in; exact hw0_out hyp_in)
            hw_sum1 hw_out_tet
          have hw_w0 : w (wC[0]'h0_m) = s / 2 := by linarith [hw_u_val, hw_vk_val, hyp_zero, hsum_4]
          obtain ⟨q, hq_b, hW_q⟩ := hRealizeSeg 0 (by omega) 1 ⟨zero_le_one, le_rfl⟩
          refine ⟨q, hq_b, s, hs_Icc, ?_⟩
          rw [hW_q]
          have hR1 := hSplitOdd 0 h0_m
          simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [hR1]
          ext i
          by_cases hiu : i = ι_S u
          · rw [hiu]
            have hne_w : ι_S u ≠ wC[0]'h0_m := by intro h; rw [h] at hu_in; exact hw0_out hu_in
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_u, simpBarycenter, hne_w, hw_u_val]
            ring
          · by_cases hiv : i = ι_S (vOf k)
            · rw [hiv]
              have hne_w : ι_S (vOf k) ≠ wC[0]'h0_m := by intro h; rw [h] at hv_in; exact hw0_out hv_in
              simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_v, simpBarycenter, hne_w, hw_vk_val]
              ring
            · by_cases hiw : i = wC[0]'h0_m
              · rw [hiw]
                have hbe_0 : b_e (wC[0]'h0_m) = 0 := by
                  rw [← hiw]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hw_w0]
                ring
              · have hw_i0 : w i = 0 := by
                  by_cases hi_yp : i = ι_S (us[(k.val + d - 1) % d]'(Nat.mod_lt _ hd_pos))
                  · rw [hi_yp]; exact hyp_zero
                  · exact hw_out_tet i (by simp [hiu, hiv, hi_yp, hiw])
                have hbe_0 : b_e i = 0 := by dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hiw, hw_i0]
        · by_cases ham : a = m
          · 
            subst ham
            have h0_m : 0 < m := by omega
            have hm1_lt : m - 1 < m := Nat.sub_lt h0_m Nat.zero_lt_one
            have htetm := htL_eq h0_m ha_lt
            rw [htetm] at hw_out_tet
            have hwm_out : wC[m - 1]'hm1_lt ∉ V_S := hwC_out _ (List.getElem_mem hm1_lt)
            have hyn_zero : w (ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos))) = 0 :=
              hw_zero_other_VS _ hyn_in (Ne.symm huy_n) (by rw [← hk_v]; exact Ne.symm hvy_n)
            have hsum_4 := @hSum4 (ι_S u) (ι_S (vOf k))
              (ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos))) (wC[m - 1]'hm1_lt) w
              huv_ne huy_n (by intro h; rw [h] at hu_in; exact hwm_out hu_in)
              hvy_n (by intro h; rw [h] at hv_in; exact hwm_out hv_in)
              (by intro h; rw [h] at hyn_in; exact hwm_out hyn_in)
              hw_sum1 hw_out_tet
            have hw_wm : w (wC[m - 1]'hm1_lt) = s / 2 := by linarith [hw_u_val, hw_vk_val, hyn_zero, hsum_4]
            obtain ⟨q, hq_b, hW_q⟩ := hRealizeSeg (2 * m - 1) (by omega) 0 ⟨le_rfl, zero_le_one⟩
            refine ⟨q, hq_b, s, hs_Icc, ?_⟩
            rw [hW_q]
            have hidx_odd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
            have hR_last : cut2epSplitBaryPt M V_S (rim[2 * m - 1]'(by omega)) =
                (1 / 2 : ℝ) • b_e + (1 / 2 : ℝ) • simpBarycenter M.n {wC[m - 1]'hm1_lt} := by
              rw [show (rim[2 * m - 1]'(by omega)) = rim[2 * (m - 1) + 1]'(by omega) from
                hGetCongr rim hidx_odd _]
              exact hSplitOdd (m - 1) hm1_lt
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            rw [hR_last]
            ext i
            by_cases hiu : i = ι_S u
            · rw [hiu]
              have hne_w : ι_S u ≠ wC[m - 1]'hm1_lt := by intro h; rw [h] at hu_in; exact hwm_out hu_in
              simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_u, simpBarycenter, hne_w, hw_u_val]
              ring
            · by_cases hiv : i = ι_S (vOf k)
              · rw [hiv]
                have hne_w : ι_S (vOf k) ≠ wC[m - 1]'hm1_lt := by intro h; rw [h] at hv_in; exact hwm_out hv_in
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_v, simpBarycenter, hne_w, hw_vk_val]
                ring
              · by_cases hiw : i = wC[m - 1]'hm1_lt
                · rw [hiw]
                  have hbe_0 : b_e (wC[m - 1]'hm1_lt) = 0 := by
                    rw [← hiw]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hw_wm]
                  ring
                · have hw_i0 : w i = 0 := by
                    by_cases hi_yn : i = ι_S (us[(k.val + 1) % d]'(Nat.mod_lt _ hd_pos))
                    · rw [hi_yn]; exact hyn_zero
                    · exact hw_out_tet i (by simp [hiu, hiv, hi_yn, hiw])
                  have hbe_0 : b_e i = 0 := by dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hiw, hw_i0]
          · 
            let c : ℕ := a - 1
            have ha_eq_c : a = c + 1 := by omega
            have hc1_lt : c + 1 < m := by omega
            have hc_lt : c < m := Nat.lt_of_succ_lt hc1_lt
            have htet_c : zhTetFinset (tC[a]'ha_lt) =
                {ι_S u, ι_S (vOf k), wC[c]'hc_lt, wC[c + 1]'hc1_lt} := by
              rw [show (tC[a]'ha_lt) = tC[c + 1]'(by omega) from hGetCongr tC ha_eq_c _]
              exact hta_eq c hc1_lt (by omega)
            rw [htet_c] at hw_out_tet
            have hw0_out : wC[c]'hc_lt ∉ V_S := hwC_out _ (List.getElem_mem hc_lt)
            have hw1_out : wC[c + 1]'hc1_lt ∉ V_S := hwC_out _ (List.getElem_mem hc1_lt)
            have hw_ne : wC[c]'hc_lt ≠ wC[c + 1]'hc1_lt := by
              intro h; have := (hwC_nd.getElem_inj_iff).mp h; omega
            have hsum_4 := @hSum4 (ι_S u) (ι_S (vOf k)) (wC[c]'hc_lt) (wC[c + 1]'hc1_lt) w
              huv_ne
              (by intro h; rw [h] at hu_in; exact hw0_out hu_in)
              (by intro h; rw [h] at hu_in; exact hw1_out hu_in)
              (by intro h; rw [h] at hv_in; exact hw0_out hv_in)
              (by intro h; rw [h] at hv_in; exact hw1_out hv_in)
              hw_ne hw_sum1 hw_out_tet
            have hw_pair_sum : w (wC[c]'hc_lt) + w (wC[c + 1]'hc1_lt) = s / 2 := by
              linarith [hw_u_val, hw_vk_val, hsum_4]
            let lam : ℝ := w (wC[c + 1]'hc1_lt) / (s / 2)
            have hlam0 : 0 ≤ lam := div_nonneg (hw_nonneg _) (by linarith)
            have hlam1 : lam ≤ 1 := by
              rw [div_le_one (by linarith)]
              linarith [hw_nonneg (wC[c]'hc_lt), hw_pair_sum]
            have hw1_lam : w (wC[c + 1]'hc1_lt) = (s / 2) * lam := by
              dsimp only [lam]; field_simp [ne_of_gt hs_pos]
            have hw0_lam : w (wC[c]'hc_lt) = (s / 2) * (1 - lam) := by
              linarith [hw_pair_sum, hw1_lam]
            by_cases hlam_half : lam ≤ 1 / 2
            · obtain ⟨q, hq_b, hW_q⟩ := hRealizeSeg (2 * c + 1) (by omega) (2 * lam)
                ⟨by linarith, by linarith⟩
              refine ⟨q, hq_b, s, hs_Icc, ?_⟩
              rw [hW_q, hSplitOdd c hc_lt,
                  show (rim[2 * c + 1 + 1]'(by omega)) = rim[2 * (c + 1)]'(by omega) from
                    hGetCongr rim (by omega) _,
                  hSplitEven c hc1_lt]
              ext i
              by_cases hiu : i = ι_S u
              · rw [hiu]
                have hn0 : ι_S u ≠ wC[c]'hc_lt := by intro h; rw [h] at hu_in; exact hw0_out hu_in
                have hn1 : ι_S u ≠ wC[c + 1]'hc1_lt := by intro h; rw [h] at hu_in; exact hw1_out hu_in
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_u, simpBarycenter, hn0, hn1, hw_u_val]
                ring
              · by_cases hiv : i = ι_S (vOf k)
                · rw [hiv]
                  have hn0 : ι_S (vOf k) ≠ wC[c]'hc_lt := by intro h; rw [h] at hv_in; exact hw0_out hv_in
                  have hn1 : ι_S (vOf k) ≠ wC[c + 1]'hc1_lt := by intro h; rw [h] at hv_in; exact hw1_out hv_in
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_v, simpBarycenter, hn0, hn1, hw_vk_val]
                  ring
                · by_cases hi0 : i = wC[c]'hc_lt
                  · rw [hi0]
                    have hbe_0 : b_e (wC[c]'hc_lt) = 0 := by
                      rw [← hi0]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hw_ne, hw0_lam]
                    ring
                  · by_cases hi1 : i = wC[c + 1]'hc1_lt
                    · rw [hi1]
                      have hbe_0 : b_e (wC[c + 1]'hc1_lt) = 0 := by
                        rw [← hi1]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, Ne.symm hw_ne, hw1_lam]
                      ring
                    · have hw_i0 : w i = 0 := hw_out_tet i (by simp [hiu, hiv, hi0, hi1])
                      have hbe_0 : b_e i = 0 := by dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hi0, hi1, hw_i0]
            · obtain ⟨q, hq_b, hW_q⟩ := hRealizeSeg (2 * (c + 1)) (by omega) (2 * lam - 1)
                ⟨by linarith, by linarith⟩
              refine ⟨q, hq_b, s, hs_Icc, ?_⟩
              rw [hW_q, hSplitEven c hc1_lt, hSplitOdd (c + 1) hc1_lt]
              ext i
              by_cases hiu : i = ι_S u
              · rw [hiu]
                have hn0 : ι_S u ≠ wC[c]'hc_lt := by intro h; rw [h] at hu_in; exact hw0_out hu_in
                have hn1 : ι_S u ≠ wC[c + 1]'hc1_lt := by intro h; rw [h] at hu_in; exact hw1_out hu_in
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_u, simpBarycenter, hn0, hn1, hw_u_val]
                ring
              · by_cases hiv : i = ι_S (vOf k)
                · rw [hiv]
                  have hn0 : ι_S (vOf k) ≠ wC[c]'hc_lt := by intro h; rw [h] at hv_in; exact hw0_out hv_in
                  have hn1 : ι_S (vOf k) ≠ wC[c + 1]'hc1_lt := by intro h; rw [h] at hv_in; exact hw1_out hv_in
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_v, simpBarycenter, hn0, hn1, hw_vk_val]
                  ring
                · by_cases hi0 : i = wC[c]'hc_lt
                  · rw [hi0]
                    have hbe_0 : b_e (wC[c]'hc_lt) = 0 := by
                      rw [← hi0]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hw_ne, hw0_lam]
                    ring
                  · by_cases hi1 : i = wC[c + 1]'hc1_lt
                    · rw [hi1]
                      have hbe_0 : b_e (wC[c + 1]'hc1_lt) = 0 := by
                        rw [← hi1]; dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, Ne.symm hw_ne, hw1_lam]
                      ring
                    · have hw_i0 : w i = 0 := hw_out_tet i (by simp [hiu, hiv, hi0, hi1])
                      have hbe_0 : b_e i = 0 := by dsimp only [b_e]; simp [simpBarycenter, hiu, hiv]
                      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbe_0, simpBarycenter, hi0, hi1, hw_i0]
      · 
        have hSuppEqInter : supp_VS = zhTetFinset t ∩ V_S :=
          Finset.eq_of_subset_of_card_le hSuppSubInter (by omega)
        have hInterCard3 : (zhTetFinset t ∩ V_S).card = 3 := by rw [← hSuppEqInter]; exact hSupp3
        obtain ⟨f, hf_mem, hf_eq⟩ := hFull3 (zhTetFinset t ∩ V_S) hInterCard3
          Finset.inter_subset_right ⟨t, ht_mem, Finset.inter_subset_left⟩
        have hu_in_f : u ∈ pbtcTriFinset f := by
          have hu_img : ι_S u ∈ (pbtcTriFinset f).image ι_S :=
            hf_eq ▸ Finset.mem_inter.mpr ⟨hu_tet, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
          rcases Finset.mem_image.mp hu_img with ⟨x, hx, heq⟩
          rw [← hInj_ι heq]; exact hx
        obtain ⟨k₀, hk₀_tri⟩ := hFanExh f hf_mem hu_in_f
        let v₀ := us[k₀.val]'k₀.isLt
        let k₁ : Fin d := ⟨(k₀.val + 1) % d, Nat.mod_lt _ hd_pos⟩
        let v₁ := us[k₁.val]'k₁.isLt
        have hSupp3Set : supp_VS = {ι_S u, ι_S v₀, ι_S v₁} := by
          rw [hSuppEqInter, hf_eq, hk₀_tri]
          simp [v₀, v₁, k₁]
          rfl
        have hTetUniq := (hFanRim u b k₀).2.2.2.2.2 t ht_mem
          (by rw [← hSupp3Set, hSuppEqInter]; exact Finset.inter_subset_left) hSide
        have hm₀_lt : (wChainOf u v₀ b).length < (tChainOf u v₀ b).length := by
          rcases (hFanRim u b k₀).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, htLen, _⟩
          have htLen' : (tChainOf u v₀ b).length = (wChainOf u v₀ b).length + 1 := htLen
          omega
        have ht_eq_m0 : t = (tChainOf u v₀ b)[(wChainOf u v₀ b).length]'hm₀_lt := hTetUniq hm₀_lt

        have hvstar_cases : v_star = v₀ ∨ v_star = v₁ := by
          have hmem : ι_S v_star ∈ ({ι_S u, ι_S v₀, ι_S v₁} : Finset (Fin M.n)) := by
            rw [← hSupp3Set]; exact hPairSubSupp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases Finset.mem_insert.mp hmem with h | h'
          · exact False.elim (hz_ne_u h)
          · rcases Finset.mem_insert.mp h' with h0 | h1
            · left; exact hInj_ι h0
            · right; exact hInj_ι (Finset.mem_singleton.mp h1)

        
        have hex_sel : ∃ (k_sel : Fin d) (dir_sel : Bool),
            vOf k_sel = v_star ∧
            ({ι_S u, ι_S (vOf k_sel), ι_S (yOf k_sel dir_sel)} : Finset (Fin M.n)) = supp_VS ∧
            ∀ htL : (wCOf k_sel dir_sel).length < (tCOf k_sel dir_sel).length,
              zhTetFinset ((tCOf k_sel dir_sel)[(wCOf k_sel dir_sel).length]'htL) = zhTetFinset t := by
          rcases hvstar_cases with rfl | rfl
          · refine ⟨k₀, true, rfl, hSupp3Set.symm, ?_⟩
            intro htL
            dsimp only [tCOf, wCOf]
            simp only [↓reduceIte]
            rw [ht_eq_m0]
          · have hk₁_prev : (k₁.val + d - 1) % d = k₀.val := by
              have hk₀_lt : k₀.val < d := k₀.isLt
              dsimp only [k₁]
              by_cases hc : k₀.val + 1 < d
              · rw [Nat.mod_eq_of_lt hc, show k₀.val + 1 + d - 1 = d + k₀.val by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt hk₀_lt]
              · have hcd : k₀.val + 1 = d := by omega
                rw [hcd, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            have hy_k₁ : yOf k₁ false = v₀ := by
              dsimp only [yOf, v₀]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hGetCongr us hk₁_prev _
            refine ⟨k₁, false, rfl, ?_, ?_⟩
            · rw [hy_k₁, hSupp3Set]
              ext z; simp [vOf, v₁]; tauto
            · intro htL
              rcases (hFanRim u b k₀).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1_0_raw, htLen_0_raw, _⟩
              rcases (hFanRim u b k₁).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1_1_raw, htLen_1_raw, _⟩
              have hw1_0 : 1 ≤ (wChainOf u v₀ b).length := hw1_0_raw
              have htLen_0 : (tChainOf u v₀ b).length = (wChainOf u v₀ b).length + 1 := htLen_0_raw
              have hw1_1 : 1 ≤ (wChainOf u v₁ b).length := hw1_1_raw
              have htLen_1 : (tChainOf u v₁ b).length = (wChainOf u v₁ b).length + 1 := htLen_1_raw
              obtain ⟨hRimLen0, hRimEven0, _⟩ :=
                (hInterp.2.1 (ι_S u) (ι_S v₀) (tChainOf u v₀ b) (wChainOf u v₀ b) hw1_0 htLen_0).1
              obtain ⟨hRimLen1, hRimEven1, _⟩ :=
                (hInterp.2.1 (ι_S u) (ι_S v₁) (tChainOf u v₁ b) (wChainOf u v₁ b) hw1_1 htLen_1).1
              have hJoin : (cut2epEdgeRimSimps (ι_S u) (ι_S v₀) (tChainOf u v₀ b) (wChainOf u v₀ b))[2 * (wChainOf u v₀ b).length]'(by omega) =
                  (cut2epEdgeRimSimps (ι_S u) (ι_S v₁) (tChainOf u v₁ b) (wChainOf u v₁ b))[0]'(by omega) :=
                (hFanRim u b k₀).2.2.2.2.1
                  (by dsimp only [v₀, us, ι_S] at hRimLen0; omega)
                  (by dsimp only [v₁, k₁, d, us, ι_S] at hRimLen1; omega)
              have h0_eq := hRimEven0 (wChainOf u v₀ b).length le_rfl
              have h1_eq := hRimEven1 0 (Nat.zero_le _)
              dsimp only [tCOf, wCOf]
              simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_reverse]
              have hidx0 : (tChainOf u v₁ b).length - 1 - (wChainOf u v₁ b).reverse.length = 0 := by
                rw [List.length_reverse]; omega
              have hget_t : (tChainOf u (vOf k₁) b)[(tChainOf u (vOf k₁) b).length - 1 -
                  (wChainOf u (vOf k₁) b).reverse.length]'(by
                    rw [List.length_reverse]; change (tChainOf u v₁ b).length - 1 - (wChainOf u v₁ b).length < (tChainOf u v₁ b).length; omega) =
                  (tChainOf u v₁ b)[0]'(by omega) :=
                hGetCongr (tChainOf u v₁ b) hidx0 _
              rw [hget_t, ← h1_eq, ← hJoin, h0_eq, ← ht_eq_m0]

        obtain ⟨k_sel, dir_sel, hv_sel, hTriSupp, hTetLastEq⟩ := hex_sel
        obtain ⟨hdist_sel, hHC_sel, hSubBdry_sel, hSec_sel⟩ := hSectorSpec k_sel dir_sel
        let y_sel := yOf k_sel dir_sel
        let m := (wCOf k_sel dir_sel).length
        rcases hHC_sel with ⟨hu_in, hv_in, hyp_in, hy_in, huv_ne, _, huy_ne, _, hvy_ne, _,
          hw1_len, htLen_sel, _, hwOut_sel, _, _, _, htL_sel⟩
        have huy_ne' : ι_S u ≠ ι_S y_sel := huy_ne
        have hvy_ne' : ι_S (vOf k_sel) ≠ ι_S y_sel := hvy_ne
        have hm_ge1_nat : 1 ≤ m := hw1_len
        have hm_rpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_ge1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge1_nat
        have hy_in_supp : ι_S y_sel ∈ supp_VS := by rw [← hTriSupp]; dsimp only [y_sel]; simp
        have hy_pos : 0 < w (ι_S y_sel) := (Finset.mem_filter.mp hy_in_supp).2
        have hw_vsel : w (ι_S (vOf k_sel)) = w (ι_S u) := by rw [hv_sel]; exact hw_vstar
        have hsum3_w : 2 * w (ι_S u) + w (ι_S y_sel) = 1 - s / 2 := by
          have hs3 : (∑ z ∈ zhTetFinset t ∩ V_S, w z) = 1 - s / 2 := hsum_inter.trans hsumVS_s
          rw [← hSuppEqInter, ← hTriSupp, Finset.sum_insert (by simp [huv_ne, huy_ne]),
              Finset.sum_pair hvy_ne, hw_vsel] at hs3
          dsimp only [y_sel]; linarith
        let Y : ℝ := 3 * w (ι_S y_sel)
        have hY_pos : 0 < Y := by dsimp only [Y]; linarith
        have hY_hi : Y ≤ 1 - s / 2 := by
          have hy_le : w (ι_S y_sel) ≤ w (ι_S u) := hw_le_u _ hy_in
          dsimp only [Y]; linarith [hsum3_w, hy_le]
        let σ : ℝ := if Y ≤ s / 2 then (((m : ℝ) - 1) * s + 2 * Y) / (m : ℝ) else Y + s / 2
        have hσ_props : σ ∈ Set.Icc (0 : ℝ) 1 ∧ ((m : ℝ) - 1) * s < (m : ℝ) * σ ∧
            (letI := Classical.propDecidable
             if (m : ℝ) * σ ≤ ((m : ℝ) - 1) * s then 0
             else if σ ≤ s then ((m : ℝ) * σ - ((m : ℝ) - 1) * s) / 2
             else σ - s / 2) = Y := by
          by_cases hYs : Y ≤ s / 2
          · have hσ_def : σ = (((m : ℝ) - 1) * s + 2 * Y) / (m : ℝ) := if_pos hYs
            have hmσ_eq : (m : ℝ) * σ = ((m : ℝ) - 1) * s + 2 * Y := by
              rw [hσ_def]; field_simp [ne_of_gt hm_rpos]
            have hgt : ((m : ℝ) - 1) * s < (m : ℝ) * σ := by linarith [hmσ_eq, hY_pos]
            have hσ0 : 0 ≤ σ := by
              have hnn : 0 ≤ (m : ℝ) * σ := by nlinarith [hm_ge1, hs_pos, hY_pos, hmσ_eq]
              nlinarith [hm_rpos]
            have hσ_le_s : σ ≤ s := by
              have hle : (m : ℝ) * σ ≤ (m : ℝ) * s := by linarith [hmσ_eq, hYs]
              nlinarith [hm_rpos]
            refine ⟨⟨hσ0, le_trans hσ_le_s hs_Icc.2⟩, hgt, ?_⟩
            rw [if_neg (not_le_of_gt hgt), if_pos hσ_le_s]
            linarith [hmσ_eq]
          · have hYs_gt : s / 2 < Y := lt_of_not_ge hYs
            have hσ_def : σ = Y + s / 2 := if_neg hYs
            have hσ_gt_s : s < σ := by linarith [hσ_def, hYs_gt]
            have hσ1 : σ ≤ 1 := by linarith [hσ_def, hY_hi]
            have hgt : ((m : ℝ) - 1) * s < (m : ℝ) * σ := by
              have : (m : ℝ) * s < (m : ℝ) * σ := mul_lt_mul_of_pos_left hσ_gt_s hm_rpos
              linarith [hs_pos]
            refine ⟨⟨by linarith [hs_pos, hσ_gt_s], hσ1⟩, hgt, ?_⟩
            rw [if_neg (not_le_of_gt hgt), if_neg (not_le_of_gt hσ_gt_s)]
            linarith [hσ_def]

        obtain ⟨hσ_Icc, hmσ_gt, h3y_val⟩ := hσ_props
        obtain ⟨hq_seg, h3q_eq⟩ := hHalfSegBuild hdist_sel.1 hdist_sel.2.1 hdist_sel.2.2 σ hσ_Icc
        let q := (1 - σ) • simpBarycenter S.n {u, vOf k_sel} + σ • simpBarycenter S.n {u, vOf k_sel, y_sel}
        refine ⟨q, hSubBdry_sel hq_seg, s, hs_Icc, ?_⟩
        have hW_eq := (hSec_sel q hq_seg s hs_Icc).2.2
        rw [h3q_eq] at hW_eq
        rw [hW_eq]
        have hHC_sel' := (hSectorSpec k_sel dir_sel).2.1
        let w' := cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k_sel)) (ι_S y_sel)
          ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k_sel)) (tCOf k_sel dir_sel) (wCOf k_sel dir_sel)).drop m) σ s
        change w' = w
        rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k_sel))
          (ι_S (yOtherOf k_sel dir_sel)) (ι_S y_sel) b (tCOf k_sel dir_sel) (wCOf k_sel dir_sel) hHC_sel' with
          ⟨_, _, _, _, _, hW_pt⟩
        rcases hW_pt σ hσ_Icc s hs_Icc with
          ⟨_, hw'_sumVS_raw, _, hw'_uv_raw, hw'_zeroVS_raw, _, hw'_3y, _, hw'_tet_m, _, _⟩
        have hw'_sumVS : (∑ z ∈ V_S, w' z) = 1 - s / 2 := hw'_sumVS_raw
        have hw'_uv : w' (ι_S u) = w' (ι_S (vOf k_sel)) := hw'_uv_raw
        have hw'_zeroVS : ∀ z ∈ V_S, z ≠ ι_S u → z ≠ ι_S (vOf k_sel) → z ≠ ι_S y_sel → w' z = 0 :=
          hw'_zeroVS_raw
        have hw'_y : w' (ι_S y_sel) = w (ι_S y_sel) := by
          have h3 : 3 * w' (ι_S y_sel) = Y := hw'_3y.trans h3y_val
          dsimp only [Y] at h3; linarith
        have hw'_sum3 : 2 * w' (ι_S u) + w' (ι_S y_sel) = 1 - s / 2 := by
          have hsub3 : ({ι_S u, ι_S (vOf k_sel), ι_S y_sel} : Finset (Fin M.n)) ⊆ V_S :=
            hTriSupp ▸ Finset.filter_subset _ _
          have hs3 : (∑ z ∈ V_S, w' z) =
              ∑ z ∈ ({ι_S u, ι_S (vOf k_sel), ι_S y_sel} : Finset (Fin M.n)), w' z := by
            refine (Finset.sum_subset hsub3 ?_).symm
            intro z hz hnot
            exact hw'_zeroVS z hz
              (fun h => hnot (by simp [h]))
              (fun h => hnot (by simp [h]))
              (fun h => hnot (by simp [h]))
          rw [hs3, Finset.sum_insert (by simp [huv_ne, huy_ne']), Finset.sum_pair hvy_ne', ← hw'_uv] at hw'_sumVS
          linarith
        have hw'_u : w' (ι_S u) = w (ι_S u) := by linarith [hw'_sum3, hsum3_w, hw'_y]
        have hw'_v : w' (ι_S (vOf k_sel)) = w (ι_S (vOf k_sel)) := by
          rw [← hw'_uv, hw'_u, hw_vsel]
        have htL_idx : m < (tCOf k_sel dir_sel).length := by
          change (wCOf k_sel dir_sel).length < (tCOf k_sel dir_sel).length; omega
        have hw'_simp : w' ∈ zhSimplexCarrier M.n (zhTetFinset ((tCOf k_sel dir_sel)[m]'htL_idx)) :=
          hw'_tet_m (le_of_lt hmσ_gt) htL_idx
        have hTet4Eq : zhTetFinset t =
            {ι_S u, ι_S (vOf k_sel), ι_S y_sel,
             (wCOf k_sel dir_sel)[m - 1]'(Nat.sub_lt hw1_len Nat.zero_lt_one)} :=
          (hTetLastEq htL_idx).symm.trans (htL_sel hw1_len htL_idx)
        let w_last := (wCOf k_sel dir_sel)[m - 1]'(Nat.sub_lt hw1_len Nat.zero_lt_one)
        have hwlast_out : w_last ∉ V_S := hwOut_sel _ (List.getElem_mem _)
        have hu_ne_wl : ι_S u ≠ w_last := by intro h; rw [h] at hu_in; exact hwlast_out hu_in
        have hv_ne_wl : ι_S (vOf k_sel) ≠ w_last := by intro h; rw [h] at hv_in; exact hwlast_out hv_in
        have hy_ne_wl : ι_S y_sel ≠ w_last := by
          intro h; dsimp only [y_sel] at h; rw [h] at hy_in; exact hwlast_out hy_in
        have hw'_out4 : ∀ i : Fin M.n,
            i ∉ ({ι_S u, ι_S (vOf k_sel), ι_S y_sel, w_last} : Finset (Fin M.n)) → w' i = 0 := by
          have h := hw'_simp.2.2
          rw [hTetLastEq htL_idx, hTet4Eq] at h
          exact h
        have hw_out4 : ∀ i : Fin M.n,
            i ∉ ({ι_S u, ι_S (vOf k_sel), ι_S y_sel, w_last} : Finset (Fin M.n)) → w i = 0 := by
          have h := hw_out_tet
          rw [hTet4Eq] at h
          exact h
        have hsum4_w' := @hSum4 (ι_S u) (ι_S (vOf k_sel)) (ι_S y_sel) w_last w'
          huv_ne huy_ne' hu_ne_wl hvy_ne' hv_ne_wl hy_ne_wl
          hw'_simp.2.1 hw'_out4
        have hsum4_w := @hSum4 (ι_S u) (ι_S (vOf k_sel)) (ι_S y_sel) w_last w
          huv_ne huy_ne' hu_ne_wl hvy_ne' hv_ne_wl hy_ne_wl
          hw_sum1 hw_out4
        have hw'_wlast : w' w_last = w w_last := by
          linarith [hsum4_w', hsum4_w, hw'_u, hw'_v, hw'_y]
        ext i
        by_cases hiu : i = ι_S u
        · rw [hiu, hw'_u]
        · by_cases hiv : i = ι_S (vOf k_sel)
          · rw [hiv, hw'_v]
          · by_cases hiy : i = ι_S y_sel
            · rw [hiy, hw'_y]
            · by_cases hiw : i = w_last
              · rw [hiw, hw'_wlast]
              · rw [hw'_out4 i (by simp [hiu, hiv, hiy, hiw]),
                    hw_out4 i (by simp [hiu, hiv, hiy, hiw])]

  
  
  
  have hLidImg : cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT =
      (fun q : Fin S.n → ℝ => W_eval q 1) '' (cut2sbDualBdry S u) := by
    let N_sd := cut2epSdCard M
    let L_incl := cut2epSplitBaryIncl M V_S
    let g_sd : Fin N_sd → Finset (Fin M.n) := fun idx => ((cut2epSdEquiv M).symm idx).1
    have hL_single : ∀ idx : Fin N_sd,
        L_incl (Pi.single idx (1 : ℝ)) = cut2epSplitBaryPt M V_S (g_sd idx) := by
      intro idx
      dsimp only [L_incl, cut2epSplitBaryIncl, g_sd]
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hSimpSeg : ∀ j₀ j₁ : Fin N_sd,
        L_incl '' simplexCarrier N_sd {j₀, j₁} =
          segment ℝ (cut2epSplitBaryPt M V_S (g_sd j₀)) (cut2epSplitBaryPt M V_S (g_sd j₁)) := by
      intro j₀ j₁
      rw [← hL_single j₀, ← hL_single j₁]
      ext p
      constructor
      · rintro ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
        have hw_decomp : w = ∑ i : Fin N_sd, w i • (Pi.single i (1 : ℝ) : Fin N_sd → ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hLw : L_incl w = ∑ i : Fin N_sd, w i • L_incl (Pi.single i (1 : ℝ)) := by
          conv_lhs => rw [hw_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => L_incl.map_smul (w i) (Pi.single i 1)
        have hsub : ({j₀, j₁} : Finset (Fin N_sd)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum1 : ∑ i ∈ ({j₀, j₁} : Finset (Fin N_sd)), w i = 1 := by
          rw [Finset.sum_subset hsub (fun i _ hi => hws i hi)]; exact hw1
        have hsumL : L_incl w = ∑ i ∈ ({j₀, j₁} : Finset (Fin N_sd)), w i • L_incl (Pi.single i 1) := by
          rw [hLw, ← Finset.sum_subset hsub]
          intro i _ hi; rw [hws i hi, zero_smul]
        by_cases hne : j₀ = j₁
        · subst hne
          simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at hsum1 hsumL
          rw [hsumL, hsum1, one_smul]
          exact left_mem_segment ℝ _ _
        · rw [Finset.sum_pair hne] at hsum1 hsumL
          rw [hsumL]
          exact ⟨w j₀, w j₁, hw0 j₀, hw0 j₁, hsum1, rfl⟩
      · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
        refine ⟨α • (Pi.single j₀ (1 : ℝ) : Fin N_sd → ℝ) +
                β • (Pi.single j₁ (1 : ℝ) : Fin N_sd → ℝ), ⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h0 : (0 : ℝ) ≤ (Pi.single j₀ (1 : ℝ) : Fin N_sd → ℝ) i := by
            simp [Pi.single_apply]; split_ifs <;> norm_num
          have h1 : (0 : ℝ) ≤ (Pi.single j₁ (1 : ℝ) : Fin N_sd → ℝ) i := by
            simp [Pi.single_apply]; split_ifs <;> norm_num
          nlinarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs0 : (∑ i : Fin N_sd, (Pi.single j₀ (1 : ℝ) : Fin N_sd → ℝ) i) = 1 := by simp
          have hs1 : (∑ i : Fin N_sd, (Pi.single j₁ (1 : ℝ) : Fin N_sd → ℝ) i) = 1 := by simp
          rw [hs0, hs1]; linarith
        · intro i hi
          have hij0 : i ≠ j₀ := fun h => hi (by simp [h])
          have hij1 : i ≠ j₁ := fun h => hi (by simp [h])
          simp [Pi.single_eq_of_ne hij0, Pi.single_eq_of_ne hij1]
        · rw [map_add, L_incl.map_smul, L_incl.map_smul]

    have hSegPairCongr : ∀ (a₁ b₁ a₂ b₂ : Finset (Fin M.n)),
        ({a₁, b₁} : Finset (Finset (Fin M.n))) = {a₂, b₂} →
        segment ℝ (cut2epSplitBaryPt M V_S a₁) (cut2epSplitBaryPt M V_S b₁) =
          segment ℝ (cut2epSplitBaryPt M V_S a₂) (cut2epSplitBaryPt M V_S b₂) := by
      intro a₁ b₁ a₂ b₂ hEq
      have ha : a₁ = a₂ ∨ a₁ = b₂ := by
        have : a₁ ∈ ({a₂, b₂} : Finset _) := by rw [← hEq]; simp
        simpa using this
      have hb : b₁ = a₂ ∨ b₁ = b₂ := by
        have : b₁ ∈ ({a₂, b₂} : Finset _) := by rw [← hEq]; simp
        simpa using this
      have hc : a₂ = a₁ ∨ a₂ = b₁ := by
        have : a₂ ∈ ({a₁, b₁} : Finset _) := by rw [hEq]; simp
        simpa using this
      have hd_m : b₂ = a₁ ∨ b₂ = b₁ := by
        have : b₂ ∈ ({a₁, b₁} : Finset _) := by rw [hEq]; simp
        simpa using this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rcases hd_m with h1 | h2
        · rw [h1]
        · rw [h2]
      · rfl
      · exact segment_symm ℝ _ _
      · rcases hc with h1 | h2
        · rw [h1]
        · rw [h2]

    rcases hLid.2.2 u b with ⟨hDiskLid, hWalkLid, hCycMapEq, _⟩
    let cyc := cycLidOf u b
    have hBdryEdgesIff := ((hDiskHom N_sd lidT hDiskLid).2 cyc hWalkLid).2.1
    let Ls : Fin d → List (Finset (Fin M.n)) := fun k =>
      cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tChainOf u (vOf k) b) (wChainOf u (vOf k) b)
    let C := (List.finRange d).flatMap (fun k => (Ls k).dropLast)

    have hLsLen : ∀ k : Fin d, (Ls k).length = 2 * (wChainOf u (vOf k) b).length + 1 := by
      intro k
      rcases (hFanRim u b k).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, htLen, _⟩
      exact (hInterp.2.1 (ι_S u) (ι_S (vOf k)) (tChainOf u (vOf k) b) (wChainOf u (vOf k) b) hw1 htLen).1.choose
    have hLsGe2 : ∀ k : Fin d, 2 ≤ (Ls k).length := by
      intro k
      rcases (hFanRim u b k).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, _⟩
      have hw1' : 1 ≤ (wChainOf u (vOf k) b).length := hw1
      have hL := hLsLen k
      omega
    have hLsJoin : ∀ (k : Fin d) (hkL : 0 < (Ls k).length)
        (hk1 : 0 < (Ls ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩).length),
        (Ls k)[(Ls k).length - 1]'(Nat.sub_lt hkL Nat.zero_lt_one) =
          (Ls ⟨(k.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)[0]'hk1 := by
      intro k hkL hk1
      have hL := hLsLen k
      have hidx : (Ls k).length - 1 = 2 * (wChainOf u (vOf k) b).length := by omega
      rw [show ((Ls k)[(Ls k).length - 1]'(Nat.sub_lt hkL Nat.zero_lt_one)) =
          (Ls k)[2 * (wChainOf u (vOf k) b).length]'(by omega) from hGetCongr (Ls k) hidx _]
      exact (hFanRim u b k).2.2.2.2.1 (by dsimp only [Ls, vOf, us, ι_S] at hL; omega) hk1
    have hFlatPairs : ∀ s : Finset (Finset (Fin M.n)),
        (∃ r : Fin C.length,
          s = ({C[r.val]'r.isLt,
                C[(r.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Finset (Finset (Fin M.n)))) ↔
        (∃ (k : Fin d) (j : ℕ) (hj : j + 1 < (Ls k).length),
          s = ({(Ls k)[j]'(Nat.lt_of_succ_lt hj), (Ls k)[j + 1]'hj} : Finset (Finset (Fin M.n)))) :=
      hInterp.2.2 d Ls (by omega) hLsGe2 hLsJoin

    
    have hLHS_eq : L_incl '' surf2BdryCarrier N_sd lidT =
        {p | ∃ (k : Fin d) (idx : ℕ) (hidx : idx + 1 < (Ls k).length),
          p ∈ segment ℝ (cut2epSplitBaryPt M V_S ((Ls k)[idx]'(Nat.lt_of_succ_lt hidx)))
                        (cut2epSplitBaryPt M V_S ((Ls k)[idx + 1]'hidx))} := by
      have hC_len : cyc.length = C.length := by
        calc cyc.length = (cyc.map g_sd).length := (List.length_map _).symm
          _ = C.length := congrArg List.length hCycMapEq
      have hC_get : ∀ (r : ℕ) (hr : r < cyc.length),
          g_sd (cyc[r]'hr) = C[r]'(hC_len ▸ hr) := by
        intro r hr
        calc g_sd (cyc[r]'hr) = (cyc.map g_sd)[r]'(by simp [hr]) := (List.getElem_map _).symm
          _ = C[r]'(hC_len ▸ hr) := by
            have hcongr : ∀ (l₁ l₂ : List (Finset (Fin M.n))) (heq : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
                l₁[i]'hi = l₂[i]'(heq ▸ hi) := by rintro l₁ _ rfl i _; rfl
            exact hcongr _ _ hCycMapEq r _
      ext p
      constructor
      · rintro ⟨w, ⟨e, he_bdry, hw_e⟩, rfl⟩
        obtain ⟨r, rfl⟩ := (hBdryEdgesIff e).mp he_bdry
        have hp_seg : L_incl w ∈
            segment ℝ (cut2epSplitBaryPt M V_S (g_sd (cyc[r.val]'r.isLt)))
                      (cut2epSplitBaryPt M V_S
                        (g_sd (cyc[(r.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))) := by
          rw [← hSimpSeg]
          exact ⟨w, hw_e, rfl⟩
        let rC : Fin C.length := ⟨r.val, hC_len ▸ r.isLt⟩
        have hr1_eq : g_sd (cyc[(r.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
            C[(rC.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt rC.isLt)) := by
          rw [hC_get]
          have hidx_eq : (r.val + 1) % cyc.length = (rC.val + 1) % C.length :=
            congrArg ((r.val + 1) % ·) hC_len
          exact hGetCongr C hidx_eq _
        rw [hC_get r.val r.isLt, hr1_eq] at hp_seg
        obtain ⟨k, idx, hidx, hpair⟩ := (hFlatPairs _).mp ⟨rC, rfl⟩
        rw [hSegPairCongr _ _ _ _ hpair] at hp_seg
        exact ⟨k, idx, hidx, hp_seg⟩
      · rintro ⟨k, idx, hidx, hp_seg⟩
        obtain ⟨rC, hpair⟩ := (hFlatPairs _).mpr ⟨k, idx, hidx, rfl⟩
        rw [hSegPairCongr _ _ _ _ hpair] at hp_seg
        let r : Fin cyc.length := ⟨rC.val, hC_len.symm ▸ rC.isLt⟩
        have hr0_eq : C[rC.val]'rC.isLt = g_sd (cyc[r.val]'r.isLt) := (hC_get r.val r.isLt).symm
        have hr1_eq : C[(rC.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt rC.isLt)) =
            g_sd (cyc[(r.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
          rw [hC_get]
          have hidx_eq : (rC.val + 1) % C.length = (r.val + 1) % cyc.length :=
            congrArg ((rC.val + 1) % ·) hC_len.symm
          exact hGetCongr C hidx_eq _
        rw [hr0_eq, hr1_eq, ← hSimpSeg] at hp_seg
        rcases hp_seg with ⟨w, hw_e, rfl⟩
        refine ⟨w, ⟨{cyc[r.val]'r.isLt, cyc[(r.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))},
          (hBdryEdgesIff _).mpr ⟨r, rfl⟩, hw_e⟩, rfl⟩

    
    have hHalfDirLen : ∀ (k : Fin d) (dir : Bool),
        (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir)).length =
          2 * (wCOf k dir).length + 1 := by
      intro k dir
      rcases (hSectorSpec k dir).2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, htLen, _⟩
      exact (hInterp.2.1 (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir) hw1 htLen).1.choose

    have hHalfOneImg : ∀ (k : Fin d) (dir : Bool),
        (fun q : Fin S.n → ℝ => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k dir) =
          ⋃ j_idx : Fin (wCOf k dir).length,
            segment ℝ (cut2epSplitBaryPt M V_S
                        ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir))[(wCOf k dir).length + j_idx.val]'(by
                          have := hHalfDirLen k dir; have := j_idx.isLt; omega)))
                      (cut2epSplitBaryPt M V_S
                        ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir))[(wCOf k dir).length + j_idx.val + 1]'(by
                          have := hHalfDirLen k dir; have := j_idx.isLt; omega))) := by
      intro k dir
      obtain ⟨hdist, hHC_dir, _, hSec_dir⟩ := hSectorSpec k dir
      have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hImgEq :
          (fun q : Fin S.n → ℝ => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k dir) =
            (fun σ : ℝ => cut2sbEvalWallHalf M V_S (ι_S u) (ι_S (vOf k)) (ι_S (yOf k dir))
              ((cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k dir) (wCOf k dir)).drop
                (wCOf k dir).length) σ 1) '' Set.Icc (0 : ℝ) 1 := by
        ext p
        constructor
        · rintro ⟨q, hq_seg, rfl⟩
          obtain ⟨h3q, _, hWeq⟩ := hSec_dir q hq_seg 1 h1_Icc
          exact ⟨3 * q (yOf k dir), h3q, hWeq.symm⟩
        · rintro ⟨σ, hσ, rfl⟩
          obtain ⟨hq_seg, h3q_eq⟩ := hHalfSegBuild hdist.1 hdist.2.1 hdist.2.2 σ hσ
          let q := (1 - σ) • simpBarycenter S.n {u, vOf k} + σ • simpBarycenter S.n {u, vOf k, yOf k dir}
          have hWeq := (hSec_dir q hq_seg 1 h1_Icc).2.2
          rw [h3q_eq] at hWeq
          exact ⟨q, hq_seg, hWeq⟩
      rw [hImgEq]
      rcases hHalf M c₁ h_ext V_S (ι_S u) (ι_S (vOf k))
        (ι_S (yOtherOf k dir)) (ι_S (yOf k dir)) b (tCOf k dir) (wCOf k dir) hHC_dir with
        ⟨_, _, _, _, hW_img1, _⟩
      exact hW_img1 (hHalfDirLen k dir)

    rw [hLHS_eq, hBdryUnion u, Set.image_iUnion]
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.image_union, Set.mem_union]
    constructor
    · rintro ⟨k, idx, hidx, hp_seg⟩
      refine ⟨k, ?_⟩
      let m_k := (wChainOf u (vOf k) b).length
      have hLk_len : (Ls k).length = 2 * m_k + 1 := hLsLen k
      by_cases hlt : idx < m_k
      · left
        change p ∈ (fun q => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k false)
        rw [hHalfOneImg k false, Set.mem_iUnion]
        let j_idx : Fin (wCOf k false).length := ⟨m_k - 1 - idx, by
          dsimp only [wCOf]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
          change m_k - 1 - idx < m_k
          omega⟩
        refine ⟨j_idx, ?_⟩
        rcases (hFanRim u b k).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, htLen, _⟩
        have hEqRimRev : cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false) =
            (Ls k).reverse := by
          dsimp only [tCOf, wCOf, Ls]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hInterp.2.1 (ι_S u) (ι_S (vOf k)) (tChainOf u (vOf k) b) (wChainOf u (vOf k) b) hw1 htLen).2.2.1
        have hcongr : ∀ (l₁ l₂ : List (Finset (Fin M.n))) (heq : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
            l₁[i]'hi = l₂[i]'(heq ▸ hi) := by rintro l₁ _ rfl i _; rfl
        have hLenF := hHalfDirLen k false
        have hget0 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_idx.val]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx + 1]'hidx := by
          rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
          refine hGetCongr (Ls k) ?_ _
          dsimp only [wCOf, j_idx]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
          change (Ls k).length - 1 - (m_k + (m_k - 1 - idx)) = idx + 1
          omega
        have hget1 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_idx.val + 1]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx]'(Nat.lt_of_succ_lt hidx) := by
          rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
          refine hGetCongr (Ls k) ?_ _
          dsimp only [wCOf, j_idx]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
          change (Ls k).length - 1 - (m_k + (m_k - 1 - idx) + 1) = idx
          omega
        rw [hget0, hget1, segment_symm ℝ]
        exact hp_seg
      · right
        change p ∈ (fun q => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k true)
        rw [hHalfOneImg k true, Set.mem_iUnion]
        let j_idx : Fin (wCOf k true).length := ⟨idx - m_k, by
          dsimp only [wCOf]
          simp only [↓reduceIte]
          change idx - m_k < m_k
          omega⟩
        refine ⟨j_idx, ?_⟩
        have hLenT := hHalfDirLen k true
        have hget0 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k true) (wCOf k true))[(wCOf k true).length + j_idx.val]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx]'(Nat.lt_of_succ_lt hidx) := by
          dsimp only [tCOf, wCOf, j_idx]
          simp only [↓reduceIte]
          exact hGetCongr (Ls k) (by change m_k + (idx - m_k) = idx; omega) _
        have hget1 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k true) (wCOf k true))[(wCOf k true).length + j_idx.val + 1]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx + 1]'hidx := by
          dsimp only [tCOf, wCOf, j_idx]
          simp only [↓reduceIte]
          exact hGetCongr (Ls k) (by change m_k + (idx - m_k) + 1 = idx + 1; omega) _
        rw [hget0, hget1]
        exact hp_seg
    · rintro ⟨k, hp_prev | hp_next⟩
      · change p ∈ (fun q => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k false) at hp_prev
        rw [hHalfOneImg k false, Set.mem_iUnion] at hp_prev
        rcases hp_prev with ⟨j_idx, hp_seg⟩
        let m_k := (wChainOf u (vOf k) b).length
        have hj_lt : j_idx.val < m_k := by
          have h := j_idx.isLt
          dsimp only [wCOf] at h
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse] at h
          exact h
        have hLk_len : (Ls k).length = 2 * m_k + 1 := hLsLen k
        let idx := m_k - 1 - j_idx.val
        have hidx : idx + 1 < (Ls k).length := by dsimp only [idx]; omega
        rcases (hFanRim u b k).2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, hw1, htLen, _⟩
        have hEqRimRev : cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false) =
            (Ls k).reverse := by
          dsimp only [tCOf, wCOf, Ls]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hInterp.2.1 (ι_S u) (ι_S (vOf k)) (tChainOf u (vOf k) b) (wChainOf u (vOf k) b) hw1 htLen).2.2.1
        have hcongr : ∀ (l₁ l₂ : List (Finset (Fin M.n))) (heq : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
            l₁[i]'hi = l₂[i]'(heq ▸ hi) := by rintro l₁ _ rfl i _; rfl
        have hLenF := hHalfDirLen k false
        have hget0 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_idx.val]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx + 1]'hidx := by
          rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
          refine hGetCongr (Ls k) ?_ _
          dsimp only [wCOf, idx]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
          change (Ls k).length - 1 - (m_k + j_idx.val) = m_k - 1 - j_idx.val + 1
          omega
        have hget1 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k false) (wCOf k false))[(wCOf k false).length + j_idx.val + 1]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx]'(Nat.lt_of_succ_lt hidx) := by
          rw [hcongr _ _ hEqRimRev, List.getElem_reverse]
          refine hGetCongr (Ls k) ?_ _
          dsimp only [wCOf, idx]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse]
          change (Ls k).length - 1 - (m_k + j_idx.val + 1) = m_k - 1 - j_idx.val
          omega
        rw [hget0, hget1, segment_symm ℝ] at hp_seg
        exact ⟨k, idx, hidx, hp_seg⟩
      · change p ∈ (fun q => W_eval q 1) '' cut2sbwDualHalfSeg S u (vOf k) (yOf k true) at hp_next
        rw [hHalfOneImg k true, Set.mem_iUnion] at hp_next
        rcases hp_next with ⟨j_idx, hp_seg⟩
        let m_k := (wChainOf u (vOf k) b).length
        have hj_lt : j_idx.val < m_k := by
          have h := j_idx.isLt
          dsimp only [wCOf] at h
          simp only [↓reduceIte] at h
          exact h
        have hLk_len : (Ls k).length = 2 * m_k + 1 := hLsLen k
        let idx := m_k + j_idx.val
        have hidx : idx + 1 < (Ls k).length := by dsimp only [idx]; omega
        have hLenT := hHalfDirLen k true
        have hget0 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k true) (wCOf k true))[(wCOf k true).length + j_idx.val]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx]'(Nat.lt_of_succ_lt hidx) := by
          dsimp only [tCOf, wCOf]
          simp only [↓reduceIte]
          exact hGetCongr (Ls k) rfl _
        have hget1 : (cut2epEdgeRimSimps (ι_S u) (ι_S (vOf k)) (tCOf k true) (wCOf k true))[(wCOf k true).length + j_idx.val + 1]'(by
            have := j_idx.isLt; omega) = (Ls k)[idx + 1]'hidx := by
          dsimp only [tCOf, wCOf]
          simp only [↓reduceIte]
          exact hGetCongr (Ls k) rfl _
        rw [hget0, hget1] at hp_seg
        exact ⟨k, idx, hidx, hp_seg⟩

  
  
  
  have hBij2D : Set.BijOn (fun p : (Fin S.n → ℝ) × ℝ => W_eval p.1 p.2)
      (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1)
      {w ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) w = 1} := by
    refine ⟨?_, hInj, ?_⟩
    · rintro ⟨q, s⟩ ⟨hq, hs⟩
      obtain ⟨hw_cup, _, hw_gam, _⟩ := hWallProps q hq s hs
      exact ⟨hw_cup, hw_gam⟩
    · rintro w ⟨hw_cup, hw_gam⟩
      obtain ⟨q, hq, s, hs, hEq⟩ := hSurj w hw_cup hw_gam
      exact ⟨(q, s), ⟨hq, hs⟩, hEq⟩

  have hLidIff : ∀ p : Fin M.n → ℝ,
      p ∈ cut2sbLocalLidSet M c₁ h_ext V_S (ι_S u) b ↔
        p ∈ cut2sbLocalHalfCupSet M c₁ h_ext V_S (ι_S u) b ∧ (∑ v ∈ V_S, p v) = 1 / 2 := by
    intro p
    constructor
    · rintro ⟨t, ht, hu_t, hSide, hp_simp, hp_eq, hp_le⟩
      exact ⟨⟨t, ht, hu_t, hSide, hp_simp, le_of_eq hp_eq.symm, hp_le⟩, hp_eq⟩
    · rintro ⟨⟨t, ht, hu_t, hSide, hp_simp, _, hp_le⟩, hp_eq⟩
      exact ⟨t, ht, hu_t, hSide, hp_simp, hp_eq, hp_le⟩

  have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hBij1 : Set.BijOn (fun q : Fin S.n → ℝ => W_eval q 1)
      (cut2sbDualBdry S u)
      {p ∈ cut2sbLocalLidSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) p = 1} := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨hw_cup, hw_sum_raw, hw_gam, _⟩ := hWallProps q hq 1 h1_Icc
      have hw_sum : (∑ v ∈ V_S, W_eval q 1 v) = 1 - (1 : ℝ) / 2 := hw_sum_raw
      have hw_half_eq : (∑ v ∈ V_S, W_eval q 1 v) = 1 / 2 := by linarith [hw_sum]
      exact ⟨(hLidIff _).mpr ⟨hw_cup, hw_half_eq⟩, hw_gam⟩
    · intro q₁ hq₁ q₂ hq₂ hEq
      have hpair := @hInj (q₁, 1) ⟨hq₁, h1_Icc⟩ (q₂, 1) ⟨hq₂, h1_Icc⟩ hEq
      exact congrArg Prod.fst hpair
    · rintro p ⟨hp_lid, hp_gam⟩
      obtain ⟨hp_cup, hp_sum⟩ := (hLidIff p).mp hp_lid
      obtain ⟨q, hq, s, hs, hEq⟩ := hSurj p hp_cup hp_gam
      have hsum_s : (∑ v ∈ V_S, W_eval q s v) = 1 - s / 2 := (hWallProps q hq s hs).2.1
      rw [hEq] at hsum_s
      have hs1 : s = 1 := by linarith [hp_sum, hsum_s]
      subst hs1
      exact ⟨q, hq, hEq⟩

  have hConj3 : cut2epSplitBaryIncl M V_S '' surf2BdryCarrier (cut2epSdCard M) lidT =
      {p ∈ cut2sbLocalLidSet M c₁ h_ext V_S (ι_S u) b | cut2sbCupGamma V_S (ι_S u) p = 1} :=
    hLidImg.trans hBij1.image_eq

  refine ⟨hBij2D, ?_, hConj3⟩
  rw [hConj3]
  exact hBij1


theorem cut2sb_wall_fan_seam_and_rim_bij : (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph)
      (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
      (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
        List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
      (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        usOf tChainOf wChainOf cycLidOf →
      IsCut2SBWallSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j) usOf tChainOf wChainOf :=
by
  intro hDiskHom W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
    usOf tChainOf wChainOf cycLidOf hFC1 hSph hLid
  have hComb := cut2sbw_interp_and_edge_rim_fan_comb
  have hInterpRim : Cut2SBWInterpAndRimListSpec := hComb.1
  have hFanRim : Cut2SBWFanRimSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j) usOf tChainOf wChainOf :=
    hComb.2 W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      usOf tChainOf wChainOf cycLidOf hFC1 hSph hLid
  have hHalf : Cut2SBWHalfSectorSpec :=
    cut2sbw_eval_wall_half_props_and_cont hInterpRim
  have hSeam : Cut2SBWBranchAndSeamSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j)
      usOf tChainOf wChainOf :=
    cut2sbw_wall_branch_indep_cont_and_cup_symm hInterpRim hHalf
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      usOf tChainOf wChainOf cycLidOf hFC1 hSph hLid hFanRim
  have hBij :=
    cut2sbw_wall_2d_bij_and_lid_rim_bij hDiskHom hInterpRim hHalf
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      usOf tChainOf wChainOf cycLidOf hFC1 hSph hLid hFanRim hSeam
  refine ⟨fun u b => ?_, hSeam.2.2.2⟩
  obtain ⟨hCont, hBase, hPt⟩ := hSeam.2.2.1 u b
  obtain ⟨hBij2D, hBijRim, hLidEq⟩ := hBij u b
  exact ⟨hCont, hBase, hPt, hBij2D, hBijRim, hLidEq⟩


theorem cut2sb_half_cup_cone_and_unweighted_collar : (∀ g_bdry : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn g_bdry cut2sbSqBdrySet →
      Set.BijOn g_bdry cut2sbSqBdrySet cut2sbSqBdrySet →
      ContinuousOn (cut2sbAlexSqCone g_bdry) (closedSquare2 1) ∧
      Set.BijOn (cut2sbAlexSqCone g_bdry) (closedSquare2 1) (closedSquare2 1) ∧
      ∀ y ∈ cut2sbSqBdrySet, cut2sbAlexSqCone g_bdry y = g_bdry y) →
    CombDisk2SquareParamProp →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph)
      (usOf : Fin (S_sph j).n → List (Fin (S_sph j).n))
      (tChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool →
        List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n))
      (wChainOf : Fin (S_sph j).n → Fin (S_sph j).n → Bool → List (Fin M₂_ext.n))
      (cycLidOf : Fin (S_sph j).n → Bool → List (Fin (cut2epSdCard M₂_ext))),
      IsFC1CombMan3 M₂_ext →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        usOf tChainOf wChainOf cycLidOf →
      IsCut2SBDualStarSpec (S_sph j) usOf →
      IsCut2SBWallSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j) usOf tChainOf wChainOf →
      let S := S_sph j
      let ι_S := ι_sph₂ j
      let V_S : Finset (Fin M₂_ext.n) := Finset.univ.image ι_S
      ∃ bic_unwt : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ),
        ContinuousOn bic_unwt (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        Set.InjOn bic_unwt (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        bic_unwt '' (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) =
          {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ 1 / 2 ≤ ∑ v ∈ V_S, z v} ∧
        (∀ q ∈ S.carrier, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          (∑ v ∈ V_S, bic_unwt (q, τ) v) = 1 - |τ| / 2 ∧
          (τ = 0 → bic_unwt (q, τ) = pbtcPushLinear ι_S q) ∧
          (τ < 0 → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_S).Nonempty ∧
            (∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
            bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
          (0 < τ → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_S).Nonempty ∧
            (∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y) ∧
            bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t))) :=
by
  classical
  intro hAlexCone hDiskParam W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
    usOf tChainOf wChainOf cycLidOf _hFC1 hSph hLid hDual hWall S ι_S V_S

  
  have hSphere : IsPBTCClosedOrientSurf2 S := (hSph.1 j).1.1
  have hInj_ιS : Function.Injective ι_S := (hSph.1 j).2.1
  have hTetPads := (hSph.1 j).2.2.2.2.2.2.2.1
  have hTetDichot : ∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_S).Nonempty →
      (∀ w ∈ zhTetFinset t \ V_S, h_ext w < c₁) ∨ (∀ w ∈ zhTetFinset t \ V_S, c₁ < h_ext w) :=
    fun t ht hne => ((hSph.1 j).2.2.2.2.2.2.2.2 t ht hne).2.2.1

  have hSn3 : 3 ≤ S.n := by
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hSphere.1
    have hc3 : (pbtcTriFinset f₀).card = 3 := hSphere.2.2.1 f₀ hf₀
    have hle : (pbtcTriFinset f₀).card ≤ S.n := by
      simpa using Finset.card_le_univ (pbtcTriFinset f₀)
    omega

  have hMem_VS : ∀ u : Fin S.n, ι_S u ∈ V_S :=
    fun u => Finset.mem_image_of_mem ι_S (Finset.mem_univ u)

  have hPush_apply : ∀ (q : Fin S.n → ℝ) (i : Fin S.n),
      pbtcPushLinear ι_S q (ι_S i) = q i := by
    intro q i
    change (∑ k : Fin S.n, q k • (Pi.single (ι_S k) (1 : ℝ) : Fin M₂_ext.n → ℝ)) (ι_S i) = q i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : ι_S i ≠ ι_S k := fun h => hki (hInj_ιS h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h_abs
      exact absurd (Finset.mem_univ i) h_abs

  have hPush_single : ∀ i : Fin S.n,
      pbtcPushLinear ι_S (Pi.single i (1 : ℝ)) = Pi.single (ι_S i) (1 : ℝ) := by
    intro i
    change (∑ k : Fin S.n,
        (Pi.single i (1 : ℝ) : Fin S.n → ℝ) k •
          (Pi.single (ι_S k) (1 : ℝ) : Fin M₂_ext.n → ℝ)) =
      Pi.single (ι_S i) (1 : ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro h_abs
      exact absurd (Finset.mem_univ i) h_abs

  have hSingle_simp : ∀ {N : ℕ} (v : Fin N) (s : Finset (Fin N)),
      v ∈ s → (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ zhSimplexCarrier N s := by
    intro N v s hvs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro h_abs; exact absurd (Finset.mem_univ v) h_abs
    · intro i his
      have hiv : i ≠ v := fun h => his (h ▸ hvs)
      exact Pi.single_eq_of_ne hiv _

  have hSingle_sum_VS : ∀ u : Fin S.n,
      (∑ v ∈ V_S, (Pi.single (ι_S u) (1 : ℝ) : Fin M₂_ext.n → ℝ) v) = 1 := by
    intro u
    rw [Finset.sum_eq_single (ι_S u)]
    · simp
    · intro v _ hvu; exact Pi.single_eq_of_ne hvu _
    · intro h_abs; exact absurd (hMem_VS u) h_abs

  have hApex : ∀ (u : Fin S.n) (b : Bool),
      Pi.single (ι_S u) (1 : ℝ) ∈ cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) b := by
    intro u b
    obtain ⟨f, hf_mem, hu_f⟩ := hSphere.2.2.2.1 u
    let g : Finset (Fin M₂_ext.n) := (pbtcTriFinset f).image ι_S
    have hu_g : ι_S u ∈ g := Finset.mem_image_of_mem ι_S hu_f
    have hg_sub : g ⊆ V_S := Finset.image_subset_image (Finset.subset_univ _)
    have hDom : ∀ v ∈ V_S,
        (Pi.single (ι_S u) (1 : ℝ) : Fin M₂_ext.n → ℝ) v ≤
          (Pi.single (ι_S u) (1 : ℝ) : Fin M₂_ext.n → ℝ) (ι_S u) := by
      intro v _
      by_cases hvu : v = ι_S u
      · rw [hvu]
      · simp [Pi.single_eq_of_ne hvu]
    have hSumGe : (1 / 2 : ℝ) ≤
        ∑ v ∈ V_S, (Pi.single (ι_S u) (1 : ℝ) : Fin M₂_ext.n → ℝ) v := by
      rw [hSingle_sum_VS u]; norm_num
    cases b
    · obtain ⟨t_neg, ht_mem, hg_t, hlt⟩ := (hTetPads f hf_mem).1
      have hu_t : ι_S u ∈ zhTetFinset t_neg := hg_t hu_g
      refine ⟨t_neg, ht_mem, hu_t, ?_, hSingle_simp (ι_S u) _ hu_t, hSumGe, hDom⟩
      intro y hy
      rw [Finset.mem_sdiff] at hy
      exact hlt y (Finset.mem_sdiff.mpr ⟨hy.1, fun hyg => hy.2 (hg_sub hyg)⟩)
    · obtain ⟨t_pos, ht_mem, hg_t, hgt⟩ := (hTetPads f hf_mem).2
      have hu_t : ι_S u ∈ zhTetFinset t_pos := hg_t hu_g
      refine ⟨t_pos, ht_mem, hu_t, ?_, hSingle_simp (ι_S u) _ hu_t, hSumGe, hDom⟩
      intro y hy
      rw [Finset.mem_sdiff] at hy
      exact hgt y (Finset.mem_sdiff.mpr ⟨hy.1, fun hyg => hy.2 (hg_sub hyg)⟩)

  
  
  
  have hInvHelper : ∀ {β : Type} [TopologicalSpace β] [T2Space β]
      {K K₀ : Set (ℝ × ℝ)} {L L₀ : Set β} {f : ℝ × ℝ → β},
      IsCompact K → K₀ ⊆ K → L₀ ⊆ L →
      ContinuousOn f K → Set.BijOn f K L → Set.BijOn f K₀ L₀ →
      ∃ f_inv : β → ℝ × ℝ,
        ContinuousOn f_inv L ∧
        Set.BijOn f_inv L K ∧
        Set.BijOn f_inv L₀ K₀ ∧
        (∀ x ∈ K, f_inv (f x) = x) ∧
        (∀ z ∈ L, f (f_inv z) = z) := by
    intro β _ _ K K₀ L L₀ f hK hK₀ hL₀ hCont hBij hBij₀
    haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    let e : ↥K ≃ ↥L := Equiv.ofBijective
      (fun x : ↥K => ⟨K.domRestrict f x, hBij.mapsTo x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hBij.injOn x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, hy⟩ => let ⟨x, hxK, hfx⟩ := hBij.surjOn hy; ⟨⟨x, hxK⟩, Subtype.ext hfx⟩⟩
    have hCont_dom : Continuous (K.domRestrict f) :=
      continuousOn_iff_continuous_domRestrict.mp hCont
    have hCont_e : Continuous ⇑e :=
      hCont_dom.subtype_mk (fun x : ↥K => hBij.mapsTo x.2)
    have hCont_symm : Continuous ⇑e.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    let f_inv : β → ℝ × ℝ := fun z => if hz : z ∈ L then (e.symm ⟨z, hz⟩).1 else (0, 0)
    have hCont_inv : ContinuousOn f_inv L := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : L.domRestrict f_inv = fun z : ↥L => (e.symm z).1 := by
        funext ⟨z, hz⟩
        exact dif_pos hz
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_symm
    have hMaps_inv : Set.MapsTo f_inv L K := by
      intro z hz
      dsimp only [f_inv]
      rw [dif_pos hz]
      exact (e.symm ⟨z, hz⟩).2
    have hRight : ∀ z ∈ L, f (f_inv z) = z := by
      intro z hz
      dsimp only [f_inv]
      rw [dif_pos hz]
      exact Subtype.ext_iff.mp (e.apply_symm_apply ⟨z, hz⟩)
    have hLeft : ∀ x ∈ K, f_inv (f x) = x := by
      intro x hx
      have hfx : f x ∈ L := hBij.mapsTo hx
      exact hBij.injOn (hMaps_inv hfx) hx (hRight (f x) hfx)
    have hBij_inv : Set.BijOn f_inv L K :=
      ⟨hMaps_inv,
       fun z₁ hz₁ z₂ hz₂ hEq => by
         calc z₁ = f (f_inv z₁) := (hRight z₁ hz₁).symm
           _ = f (f_inv z₂) := by rw [hEq]
           _ = z₂ := hRight z₂ hz₂,
       fun x hx => ⟨f x, hBij.mapsTo hx, hLeft x hx⟩⟩
    have hBij_inv₀ : Set.BijOn f_inv L₀ K₀ := by
      refine ⟨?_, hBij_inv.injOn.mono hL₀, ?_⟩
      · intro z hz₀
        obtain ⟨x, hx₀, rfl⟩ := hBij₀.surjOn hz₀
        rw [hLeft x (hK₀ hx₀)]
        exact hx₀
      · intro x hx₀
        exact ⟨f x, hBij₀.mapsTo hx₀, hLeft x (hK₀ hx₀)⟩
    exact ⟨f_inv, hCont_inv, hBij_inv, hBij_inv₀, hLeft, hRight⟩

  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  have hSqBdry_sub : cut2sbSqBdrySet ⊆ closedSquare2 1 := by
    intro y hy
    change |y.1| ≤ 1 ∧ |y.2| ≤ 1
    have hm : max (|y.1|) (|y.2|) = 1 := hy
    exact ⟨le_trans (le_max_left _ _) (le_of_eq hm), le_trans (le_max_right _ _) (le_of_eq hm)⟩

  have hBdrySubCarr : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
    rintro N tris w ⟨e, he_bdry, hw_e⟩
    have he_edges : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, f, hf_mem, hef⟩ := (Finset.mem_filter.mp he_edges).2
    refine ⟨f, hf_mem, hw_e.1, hw_e.2.1, ?_⟩
    intro i hif
    exact hw_e.2.2 i (fun hie => hif (hef hie))

  have hLidEx : ∀ (u : Fin S.n) (b : Bool),
      ∃ Ψ_lid : (Fin S.n → ℝ) → (Fin M₂_ext.n → ℝ),
        ContinuousOn Ψ_lid (cut2sbDualStar S u) ∧
        Set.BijOn Ψ_lid (cut2sbDualStar S u)
          (cut2sbLocalLidSet M₂_ext c₁ h_ext V_S (ι_S u) b) ∧
        Set.BijOn Ψ_lid (cut2sbDualBdry S u)
          {p ∈ cut2sbLocalLidSet M₂_ext c₁ h_ext V_S (ι_S u) b |
            cut2sbCupGamma V_S (ι_S u) p = 1} ∧
        (∀ q ∈ cut2sbDualBdry S u,
          Ψ_lid q = cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b q 1) := by
    intro u b
    let lidT := cut2epSphLidTris M₂_ext c₁ h_ext V_S (ι_S u) b
    let cyc := cycLidOf u b
    let incl := cut2epSplitBaryIncl M₂_ext V_S
    let L_ub := cut2sbLocalLidSet M₂_ext c₁ h_ext V_S (ι_S u) b
    let dL_ub := incl '' surf2BdryCarrier (cut2epSdCard M₂_ext) lidT
    obtain ⟨hDisk_lid, hCyc_lid, _, hInj_incl, hImg_incl⟩ := hLid.2.2 u b
    have hImg_incl' : incl '' surf2Carrier (cut2epSdCard M₂_ext) lidT = L_ub := hImg_incl
    have hdL_sub : dL_ub ⊆ L_ub := by
      rw [← hImg_incl']
      exact Set.image_mono (hBdrySubCarr _ lidT)
    obtain ⟨_, Φ, _, _, hCont_Φ, hInj_Φ, hImg_Φ, _, hBdry_Φ, _⟩ :=
      hDiskParam (cut2epSdCard M₂_ext) lidT cyc hDisk_lid hCyc_lid
    have hCont_incl : Continuous incl := LinearMap.continuous_of_finiteDimensional incl
    let Φ_lid : ℝ × ℝ → (Fin M₂_ext.n → ℝ) := incl ∘ Φ
    have hCont_Φlid : ContinuousOn Φ_lid (closedSquare2 1) :=
      hCont_incl.comp_continuousOn hCont_Φ
    have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (surf2Carrier (cut2epSdCard M₂_ext) lidT) := by
      intro y hy; rw [← hImg_Φ]; exact ⟨y, hy, rfl⟩
    have hBij_Φ : Set.BijOn Φ (closedSquare2 1) (surf2Carrier (cut2epSdCard M₂_ext) lidT) :=
      ⟨hMaps_Φ, hInj_Φ, fun w hw => by rw [← hImg_Φ] at hw; exact hw⟩
    have hBij_incl : Set.BijOn incl (surf2Carrier (cut2epSdCard M₂_ext) lidT) L_ub :=
      ⟨fun w hw => by rw [← hImg_incl']; exact ⟨w, hw, rfl⟩,
       hInj_incl,
       fun z hz => by rw [← hImg_incl'] at hz; exact hz⟩
    have hBij_Φlid : Set.BijOn Φ_lid (closedSquare2 1) L_ub := hBij_incl.comp hBij_Φ
    have hBij_Φlid₀ : Set.BijOn Φ_lid cut2sbSqBdrySet dL_ub := by
      refine ⟨?_, hBij_Φlid.injOn.mono hSqBdry_sub, ?_⟩
      · intro y hy
        exact ⟨Φ y, (hBdry_Φ y (hSqBdry_sub hy)).mpr hy, rfl⟩
      · rintro z ⟨w, hw_bdry, rfl⟩
        have hw_carr : w ∈ surf2Carrier (cut2epSdCard M₂_ext) lidT := hBdrySubCarr _ lidT hw_bdry
        rw [← hImg_Φ] at hw_carr
        rcases hw_carr with ⟨y, hy_sq, rfl⟩
        exact ⟨y, (hBdry_Φ y hy_sq).mp hw_bdry, rfl⟩
    obtain ⟨Φ_lid_inv, hCont_Φinv, hBij_Φinv, hBij_Φinv₀, _, hRight_Φinv⟩ :=
      hInvHelper hComp_sq hSqBdry_sub hdL_sub hCont_Φlid hBij_Φlid hBij_Φlid₀

    obtain ⟨_, _, _, _, hCont_Ω, hBij_Ω, hBij_Ω₀, _, _⟩ := hDual.2 u
    have hDualBdry_sub : cut2sbDualBdry S u ⊆ cut2sbDualStar S u := fun _ hq => hq.1
    obtain ⟨Ω_inv, hCont_Ωinv, hBij_Ωinv, hBij_Ωinv₀, _, hRight_Ωinv⟩ :=
      hInvHelper hComp_sq hSqBdry_sub hDualBdry_sub hCont_Ω hBij_Ω hBij_Ω₀

    obtain ⟨hCont_W, _, _, _, hBij_W1, hdL_eq⟩ := hWall.1 u b
    let W1 : (Fin S.n → ℝ) → (Fin M₂_ext.n → ℝ) :=
      fun q => cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b q 1
    have hCont_W1 : ContinuousOn W1 (cut2sbDualBdry S u) := by
      change ContinuousOn
        ((fun p : (Fin S.n → ℝ) × ℝ =>
            cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b p.1 p.2) ∘
          fun q : Fin S.n → ℝ => (q, (1 : ℝ)))
        (cut2sbDualBdry S u)
      exact hCont_W.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hq, by norm_num⟩)

    let g_bdry : ℝ × ℝ → ℝ × ℝ := Φ_lid_inv ∘ W1 ∘ cut2sbDualSqMap S u (usOf u)
    have hCont_W1_Ω : ContinuousOn (W1 ∘ cut2sbDualSqMap S u (usOf u)) cut2sbSqBdrySet :=
      hCont_W1.comp (hCont_Ω.mono hSqBdry_sub) hBij_Ω₀.mapsTo
    have hBij_W1_Ω : Set.BijOn (W1 ∘ cut2sbDualSqMap S u (usOf u)) cut2sbSqBdrySet dL_ub :=
      hBij_W1.comp hBij_Ω₀
    have hCont_g : ContinuousOn g_bdry cut2sbSqBdrySet :=
      (hCont_Φinv.mono hdL_sub).comp hCont_W1_Ω hBij_W1_Ω.mapsTo
    have hBij_g : Set.BijOn g_bdry cut2sbSqBdrySet cut2sbSqBdrySet :=
      hBij_Φinv₀.comp hBij_W1_Ω

    obtain ⟨hCont_G, hBij_G, hG_bdry⟩ := hAlexCone g_bdry hCont_g hBij_g
    let G := cut2sbAlexSqCone g_bdry
    have hBij_G₀ : Set.BijOn G cut2sbSqBdrySet cut2sbSqBdrySet :=
      hBij_g.congr (fun y hy => (hG_bdry y hy).symm)

    let Ψ_lid : (Fin S.n → ℝ) → (Fin M₂_ext.n → ℝ) := Φ_lid ∘ G ∘ Ω_inv
    have hCont_G_Ωinv : ContinuousOn (G ∘ Ω_inv) (cut2sbDualStar S u) :=
      hCont_G.comp hCont_Ωinv hBij_Ωinv.mapsTo
    have hBij_G_Ωinv : Set.BijOn (G ∘ Ω_inv) (cut2sbDualStar S u) (closedSquare2 1) :=
      hBij_G.comp hBij_Ωinv
    have hCont_Ψlid : ContinuousOn Ψ_lid (cut2sbDualStar S u) :=
      hCont_Φlid.comp hCont_G_Ωinv hBij_G_Ωinv.mapsTo
    have hBij_Ψlid : Set.BijOn Ψ_lid (cut2sbDualStar S u) L_ub :=
      hBij_Φlid.comp hBij_G_Ωinv
    have hBij_Ψlid₀ : Set.BijOn Ψ_lid (cut2sbDualBdry S u)
        {p ∈ L_ub | cut2sbCupGamma V_S (ι_S u) p = 1} := by
      rw [← hdL_eq]
      exact hBij_Φlid₀.comp (hBij_G₀.comp hBij_Ωinv₀)
    have hAgree_Ψlid : ∀ q ∈ cut2sbDualBdry S u, Ψ_lid q = W1 q := by
      intro q hq
      have hy_bdry : Ω_inv q ∈ cut2sbSqBdrySet := hBij_Ωinv₀.mapsTo hq
      have hΩy : cut2sbDualSqMap S u (usOf u) (Ω_inv q) = q := hRight_Ωinv q hq.1
      have hW1q_mem : W1 q ∈ L_ub := hdL_sub (hBij_W1.mapsTo hq)
      dsimp only [Ψ_lid, G, Function.comp_apply]
      rw [hG_bdry (Ω_inv q) hy_bdry]
      dsimp only [g_bdry, Function.comp_apply]
      rw [hΩy, hRight_Φinv (W1 q) hW1q_mem]
    exact ⟨Ψ_lid, hCont_Ψlid, hBij_Ψlid, hBij_Ψlid₀, hAgree_Ψlid⟩

  let Ψ_lid_of : Fin S.n → Bool → (Fin S.n → ℝ) → (Fin M₂_ext.n → ℝ) :=
    fun u b => Classical.choose (hLidEx u b)
  have hΨ_lid_spec : ∀ (u : Fin S.n) (b : Bool),
      ContinuousOn (Ψ_lid_of u b) (cut2sbDualStar S u) ∧
      Set.BijOn (Ψ_lid_of u b) (cut2sbDualStar S u)
        (cut2sbLocalLidSet M₂_ext c₁ h_ext V_S (ι_S u) b) ∧
      Set.BijOn (Ψ_lid_of u b) (cut2sbDualBdry S u)
        {p ∈ cut2sbLocalLidSet M₂_ext c₁ h_ext V_S (ι_S u) b |
          cut2sbCupGamma V_S (ι_S u) p = 1} ∧
      (∀ q ∈ cut2sbDualBdry S u,
        Ψ_lid_of u b q = cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b q 1) :=
    fun u b => Classical.choose_spec (hLidEx u b)

  
  
  
  let Ψ_cup : Fin S.n → Bool → ((Fin S.n → ℝ) × ℝ) → (Fin M₂_ext.n → ℝ) :=
    fun u b p =>
      let q := p.1
      let s := p.2
      let r := cut2sbDualRho S u q
      let e_u : Fin S.n → ℝ := Pi.single u (1 : ℝ)
      let e_uh : Fin M₂_ext.n → ℝ := Pi.single (ι_S u) (1 : ℝ)
      if max r s ≤ 0 then e_uh
      else if r ≤ s then
        (1 - s) • e_uh + s • Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u))
      else
        (1 - r) • e_uh + r • cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b
          (e_u + r⁻¹ • (q - e_u)) (r⁻¹ * s)

  have hSupScale : ∀ {α : Type} (A : Finset α) (hA : A.Nonempty) (g : α → ℝ)
      {c : ℝ} (_hc : 0 ≤ c),
      A.sup' hA (fun v => c * g v) = c * A.sup' hA g := by
    intro α A hA g c hc
    apply le_antisymm
    · exact Finset.sup'_le hA _ (fun v hv => mul_le_mul_of_nonneg_left (Finset.le_sup' g hv) hc)
    · obtain ⟨v₀, hv₀, hEq⟩ := Finset.exists_mem_eq_sup' hA g
      rw [hEq]
      exact Finset.le_sup' (fun v => c * g v) hv₀

  have hCup_spec : ∀ (u : Fin S.n) (b : Bool),
      ContinuousOn (Ψ_cup u b) (cut2sbDualStar S u ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Set.BijOn (Ψ_cup u b) (cut2sbDualStar S u ×ˢ Set.Icc (0 : ℝ) 1)
        (cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) b) ∧
      (∀ q ∈ cut2sbDualStar S u, Ψ_cup u b (q, 0) = pbtcPushLinear ι_S q) ∧
      (∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Ψ_cup u b (q, s) = cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b q s) ∧
      (∀ q ∈ cut2sbDualStar S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (∑ v ∈ V_S, Ψ_cup u b (q, s) v) = 1 - s / 2 ∧
        ∀ u' : Fin S.n,
          Ψ_cup u b (q, s) (ι_S u') = Ψ_cup u b (q, s) (ι_S u) →
            q ∈ cut2sbDualStar S u') := by
    intro u b
    let u_hat : Fin M₂_ext.n := ι_S u
    let e_u : Fin S.n → ℝ := Pi.single u (1 : ℝ)
    let e_uh : Fin M₂_ext.n → ℝ := Pi.single u_hat (1 : ℝ)
    let ρ : (Fin S.n → ℝ) → ℝ := cut2sbDualRho S u
    let γ : (Fin M₂_ext.n → ℝ) → ℝ := cut2sbCupGamma V_S u_hat
    let s_star : (Fin M₂_ext.n → ℝ) → ℝ := fun z => 2 * (1 - ∑ v ∈ V_S, z v)
    let L_ub := cut2sbLocalLidSet M₂_ext c₁ h_ext V_S u_hat b
    let C_cup := cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S u_hat b
    let W_ub := cut2sbEvalWall S M₂_ext ι_S usOf tChainOf wChainOf u b
    let D : Set ((Fin S.n → ℝ) × ℝ) := cut2sbDualStar S u ×ˢ Set.Icc (0 : ℝ) 1
    let F := Ψ_cup u b

    obtain ⟨hComp_star, hCont_ρ, hρ_props_raw, hρ_ray_raw, _, _, _, _, _⟩ := hDual.2 u
    obtain ⟨hCont_W, hW_zero_raw, hW_props_raw, hBij_W, _, _⟩ := hWall.1 u b
    obtain ⟨hCont_lid, hBij_lid, hBij_lid₀, hAgree_lid⟩ := hΨ_lid_spec u b

    have hρ_props : ∀ q ∈ cut2sbDualStar S u,
        ρ q ∈ Set.Icc (0 : ℝ) 1 ∧
        (ρ q = 0 ↔ q = e_u) ∧
        (ρ q = 1 ↔ q ∈ cut2sbDualBdry S u) := hρ_props_raw
    have hρ_ray : ∀ q ∈ cut2sbDualStar S u, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ρ q ≤ r →
        e_u + r⁻¹ • (q - e_u) ∈ cut2sbDualStar S u ∧
        ρ (e_u + r⁻¹ • (q - e_u)) = r⁻¹ * ρ q := hρ_ray_raw
    have hW_zero : ∀ q ∈ cut2sbDualBdry S u, W_ub q 0 = pbtcPushLinear ι_S q := hW_zero_raw
    have hW_props : ∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        W_ub q s ∈ C_cup ∧
        (∑ v ∈ V_S, W_ub q s v) = 1 - s / 2 ∧
        γ (W_ub q s) = 1 ∧
        (∀ u' : Fin S.n, W_ub q s (ι_S u') = W_ub q s u_hat → q ∈ cut2sbDualStar S u') :=
      hW_props_raw

    have hLub_sub_Ccup : L_ub ⊆ C_cup := by
      rintro z ⟨t, ht, hu_t, hb_t, hz_simp, hsum_half, hdom⟩
      exact ⟨t, ht, hu_t, hb_t, hz_simp, by linarith, hdom⟩

    have hne_S : ((Finset.univ : Finset (Fin S.n)).erase u).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega

    have hne_V : (V_S.erase u_hat).Nonempty := by
      apply Finset.card_pos.mp
      have hcard_VS : V_S.card = S.n := by
        dsimp only [V_S]
        rw [Finset.card_image_of_injective _ hInj_ιS, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_erase_of_mem (hMem_VS u), hcard_VS]
      omega

    have hρ_eq : ∀ q : Fin S.n → ℝ,
        ρ q = 1 - q u + ((Finset.univ : Finset (Fin S.n)).erase u).sup' hne_S (fun v => q v) := by
      intro q
      dsimp only [ρ, cut2sbDualRho]
      rw [dif_pos hne_S]

    have hγ_eq : ∀ z : Fin M₂_ext.n → ℝ,
        γ z = 1 - z u_hat + (V_S.erase u_hat).sup' hne_V (fun v => z v) := by
      intro z
      dsimp only [γ, cut2sbCupGamma]
      rw [dif_pos hne_V]

    have hRay_eq_S : ∀ (c : ℝ) (q : Fin S.n → ℝ),
        (1 - c) • e_u + c • q = e_u + c • (q - e_u) := by
      intro c q; ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring

    have hRay_eq_M : ∀ (c : ℝ) (x : Fin M₂_ext.n → ℝ),
        (1 - c) • e_uh + c • x = e_uh + c • (x - e_uh) := by
      intro c x; ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring

    have hρ_scale : ∀ {c : ℝ} (_hc : 0 ≤ c) (q : Fin S.n → ℝ),
        ρ (e_u + c • (q - e_u)) = c * ρ q := by
      intro c hc q
      rw [hρ_eq, hρ_eq]
      have hu_val : (e_u + c • (q - e_u)) u = 1 + c * (q u - 1) := by
        simp [e_u]
      have hsup_eq : ((Finset.univ : Finset (Fin S.n)).erase u).sup' hne_S
          (fun v => (e_u + c • (q - e_u)) v) =
          ((Finset.univ : Finset (Fin S.n)).erase u).sup' hne_S (fun v => c * q v) := by
        refine Finset.sup'_congr hne_S rfl (fun v hv => ?_)
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        simp [e_u, Pi.single_eq_of_ne hvu]
      rw [hu_val, hsup_eq, hSupScale _ hne_S _ hc]
      ring

    have hγ_scale : ∀ {c : ℝ} (_hc : 0 ≤ c) (x : Fin M₂_ext.n → ℝ),
        γ (e_uh + c • (x - e_uh)) = c * γ x := by
      intro c hc x
      rw [hγ_eq, hγ_eq]
      have hu_val : (e_uh + c • (x - e_uh)) u_hat = 1 + c * (x u_hat - 1) := by
        simp [e_uh]
      have hsup_eq : (V_S.erase u_hat).sup' hne_V (fun v => (e_uh + c • (x - e_uh)) v) =
          (V_S.erase u_hat).sup' hne_V (fun v => c * x v) := by
        refine Finset.sup'_congr hne_V rfl (fun v hv => ?_)
        have hvu : v ≠ u_hat := (Finset.mem_erase.mp hv).1
        simp [e_uh, Pi.single_eq_of_ne hvu]
      rw [hu_val, hsup_eq, hSupScale _ hne_V _ hc]
      ring

    have hSumVS_ray : ∀ (c : ℝ) (x : Fin M₂_ext.n → ℝ),
        (∑ v ∈ V_S, (e_uh + c • (x - e_uh)) v) = 1 - c * (1 - ∑ v ∈ V_S, x v) := by
      intro c x
      have h1 : (∑ v ∈ V_S, (e_uh + c • (x - e_uh)) v) =
          (∑ v ∈ V_S, e_uh v) + c * ((∑ v ∈ V_S, x v) - (∑ v ∈ V_S, e_uh v)) := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1, hSingle_sum_VS u]
      ring

    have hsstar_scale : ∀ (c : ℝ) (x : Fin M₂_ext.n → ℝ),
        s_star (e_uh + c • (x - e_uh)) = c * s_star x := by
      intro c x
      dsimp only [s_star]
      rw [hSumVS_ray c x]
      ring

    have heu_star : e_u ∈ cut2sbDualStar S u := by
      obtain ⟨f, hf_mem, hu_f⟩ := hSphere.2.2.2.1 u
      refine ⟨⟨f, hf_mem, hSingle_simp u _ hu_f⟩, ?_⟩
      intro v
      by_cases hvu : v = u
      · rw [hvu]
      · simp [e_u, Pi.single_eq_of_ne hvu]

    have hStar_conv : ∀ {q₀ : Fin S.n → ℝ}, q₀ ∈ cut2sbDualStar S u →
        ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → (1 - c) • e_u + c • q₀ ∈ cut2sbDualStar S u := by
      intro q₀ hq₀ c hc
      rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
      · simp [heu_star]
      · rcases hq₀.1 with ⟨f, hf_mem, hq₀_simp⟩
        have hu_f : u ∈ pbtcTriFinset f := by
          by_contra hu_not
          have hqu0 : q₀ u = 0 := hq₀_simp.2.2 u hu_not
          have hall0 : ∀ i : Fin S.n, q₀ i = 0 := fun i =>
            le_antisymm (le_trans (hq₀.2 i) (le_of_eq hqu0)) (hq₀_simp.1 i)
          have hsum0 : ∑ i : Fin S.n, q₀ i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
          linarith [hq₀_simp.2.1]
        have heu_f := hSingle_simp u (pbtcTriFinset f) hu_f
        have h1c : 0 ≤ 1 - c := by linarith [hc.2]
        refine ⟨⟨f, hf_mem, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          exact add_nonneg (mul_nonneg h1c (heu_f.1 i)) (mul_nonneg hc.1 (hq₀_simp.1 i))
        · simp only [e_u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, heu_f.2.1, hq₀_simp.2.1]
          ring
        · intro i hi
          simp [e_u, heu_f.2.2 i hi, hq₀_simp.2.2 i hi]
        · intro v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hv1 : e_u v ≤ e_u u := heu_star.2 v
          exact add_le_add (mul_le_mul_of_nonneg_left hv1 h1c)
            (mul_le_mul_of_nonneg_left (hq₀.2 v) hc.1)

    have hCup_conv : ∀ {x : Fin M₂_ext.n → ℝ}, x ∈ C_cup →
        ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → (1 - c) • e_uh + c • x ∈ C_cup := by
      rintro x ⟨t, ht, hu_t, hb_t, hx_simp, hsum_x, hdom_x⟩ c hc
      have heuh_t := hSingle_simp u_hat (zhTetFinset t) hu_t
      have h1c : 0 ≤ 1 - c := by linarith [hc.2]
      refine ⟨t, ht, hu_t, hb_t, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg h1c (heuh_t.1 i)) (mul_nonneg hc.1 (hx_simp.1 i))
      · simp only [e_uh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, heuh_t.2.1, hx_simp.2.1]
        ring
      · intro i hi
        simp [e_uh, heuh_t.2.2 i hi, hx_simp.2.2 i hi]
      · rw [hRay_eq_M c x, hSumVS_ray c x]
        nlinarith [hc.1, h1c, hsum_x]
      · intro v hv
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hv1 : e_uh v ≤ e_uh u_hat := by
          by_cases hvu : v = u_hat
          · rw [hvu]
          · simp [e_uh, Pi.single_eq_of_ne hvu]
        exact add_le_add (mul_le_mul_of_nonneg_left hv1 h1c)
          (mul_le_mul_of_nonneg_left (hdom_x v hv) hc.1)

    
    have hNorm_cup : ∀ {x : Fin M₂_ext.n → ℝ}, x ∈ C_cup → ‖x - e_uh‖ ≤ 1 := by
      rintro x ⟨t, _, _, _, hx_simp, _, _⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have hxi0 : 0 ≤ x i := hx_simp.1 i
      have hxi1 : x i ≤ 1 := by
        calc x i ≤ ∑ k : Fin M₂_ext.n, x k :=
            Finset.single_le_sum (fun k _ => hx_simp.1 k) (Finset.mem_univ i)
          _ = 1 := hx_simp.2.1
      have he0 : 0 ≤ e_uh i := by
        by_cases hi : i = u_hat
        · subst hi; simp [e_uh]
        · simp [e_uh, Pi.single_eq_of_ne hi]
      have he1 : e_uh i ≤ 1 := by
        by_cases hi : i = u_hat
        · subst hi; simp [e_uh]
        · simp [e_uh, Pi.single_eq_of_ne hi]
      exact ⟨by linarith, by linarith⟩

    
    have hCont_F : ContinuousOn F D := by
      let K_lid : Set ((Fin S.n → ℝ) × ℝ) := {p ∈ D | ρ p.1 ≤ p.2}
      let K_wall : Set ((Fin S.n → ℝ) × ℝ) := {p ∈ D | p.2 ≤ ρ p.1}
      have hClosed_D : IsClosed D := hComp_star.isClosed.prod isClosed_Icc
      have hClosed_Klid : IsClosed K_lid :=
        hClosed_D.inter (isClosed_le (hCont_ρ.comp continuous_fst) continuous_snd)
      have hClosed_Kwall : IsClosed K_wall :=
        hClosed_D.inter (isClosed_le continuous_snd (hCont_ρ.comp continuous_fst))
      have hUnion_D : D = K_lid ∪ K_wall := by
        ext p
        simp only [K_lid, K_wall, Set.mem_union, Set.mem_setOf_eq]
        exact ⟨fun hp => (le_total (ρ p.1) p.2).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
               fun h => h.elim And.left And.left⟩

      let F_lid : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) := fun p =>
        if p.2 ≤ 0 then e_uh
        else (1 - p.2) • e_uh + p.2 • Ψ_lid_of u b (e_u + p.2⁻¹ • (p.1 - e_u))
      let F_wall : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) := fun p =>
        if ρ p.1 ≤ 0 then e_uh
        else (1 - ρ p.1) • e_uh + (ρ p.1) • W_ub (e_u + (ρ p.1)⁻¹ • (p.1 - e_u)) ((ρ p.1)⁻¹ * p.2)

      have hEq_lid : Set.EqOn F F_lid K_lid := by
        rintro ⟨q, s⟩ ⟨_, hρs⟩
        have hmax : max (ρ q) s = s := max_eq_right hρs
        change (if max (ρ q) s ≤ 0 then e_uh
          else if ρ q ≤ s then (1 - s) • e_uh + s • Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u))
          else _) = F_lid (q, s)
        rw [hmax]
        by_cases hs0 : s ≤ 0
        · simp [F_lid, hs0]
        · simp [F_lid, hs0, hρs]

      have hEq_wall : Set.EqOn F F_wall K_wall := by
        rintro ⟨q, s⟩ ⟨⟨hq, hs⟩, hsρ⟩
        have hmax : max (ρ q) s = ρ q := max_eq_left hsρ
        change (if max (ρ q) s ≤ 0 then e_uh
          else if ρ q ≤ s then (1 - s) • e_uh + s • Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u))
          else (1 - ρ q) • e_uh + (ρ q) • W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * s)) =
          F_wall (q, s)
        rw [hmax]
        by_cases hρ0 : ρ q ≤ 0
        · simp [F_wall, hρ0]
        · have hρ_pos : 0 < ρ q := not_le.mp hρ0
          have hρ_le1 : ρ q ≤ 1 := (hρ_props q hq).1.2
          by_cases hρs : ρ q ≤ s
          · have h_eq : ρ q = s := le_antisymm hρs hsρ
            obtain ⟨hq_proj_star, hρ_proj⟩ := hρ_ray q hq (ρ q) ⟨hρ_pos, hρ_le1⟩ le_rfl
            rw [inv_mul_cancel₀ (ne_of_gt hρ_pos)] at hρ_proj
            have hq_proj_bdry : e_u + (ρ q)⁻¹ • (q - e_u) ∈ cut2sbDualBdry S u :=
              (hρ_props _ hq_proj_star).2.2.mp hρ_proj
            simp only [F_wall, hρ0, hρs, ↓reduceIte]
            rw [← h_eq, hAgree_lid _ hq_proj_bdry, inv_mul_cancel₀ (ne_of_gt hρ_pos)]
          · simp [F_wall, hρ0, hρs]

      have hBound_lid : ∀ p ∈ K_lid, ‖F_lid p - e_uh‖ ≤ p.2 := by
        rintro ⟨q, s⟩ ⟨⟨hq, hs⟩, hρs⟩
        by_cases hs0 : s ≤ 0
        · simp only [F_lid, hs0, ↓reduceIte, sub_self, norm_zero]
          exact hs.1
        · have hs_pos : 0 < s := not_le.mp hs0
          have hq_proj : e_u + s⁻¹ • (q - e_u) ∈ cut2sbDualStar S u :=
            (hρ_ray q hq s ⟨hs_pos, hs.2⟩ hρs).1
          have hp_cup : Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u)) ∈ C_cup :=
            hLub_sub_Ccup (hBij_lid.mapsTo hq_proj)
          simp only [F_lid, hs0, ↓reduceIte]
          rw [hRay_eq_M s _, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hs_pos]
          exact mul_le_of_le_one_right (le_of_lt hs_pos) (hNorm_cup hp_cup)

      have hBound_wall : ∀ p ∈ K_wall, ‖F_wall p - e_uh‖ ≤ ρ p.1 := by
        rintro ⟨q, s⟩ ⟨⟨hq, hs⟩, hsρ⟩
        by_cases hρ0 : ρ q ≤ 0
        · simp only [F_wall, hρ0, ↓reduceIte, sub_self, norm_zero]
          exact (hρ_props q hq).1.1
        · have hρ_pos : 0 < ρ q := not_le.mp hρ0
          have hρ_le1 : ρ q ≤ 1 := (hρ_props q hq).1.2
          obtain ⟨hq_proj_star, hρ_proj⟩ := hρ_ray q hq (ρ q) ⟨hρ_pos, hρ_le1⟩ le_rfl
          rw [inv_mul_cancel₀ (ne_of_gt hρ_pos)] at hρ_proj
          have hq_proj_bdry : e_u + (ρ q)⁻¹ • (q - e_u) ∈ cut2sbDualBdry S u :=
            (hρ_props _ hq_proj_star).2.2.mp hρ_proj
          have hs'_mem : (ρ q)⁻¹ * s ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hρ_pos)) hs.1, ?_⟩
            calc (ρ q)⁻¹ * s ≤ (ρ q)⁻¹ * ρ q :=
                mul_le_mul_of_nonneg_left hsρ (inv_nonneg.mpr (le_of_lt hρ_pos))
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hρ_pos)
          have hw_cup : W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * s) ∈ C_cup :=
            (hW_props _ hq_proj_bdry _ hs'_mem).1
          simp only [F_wall, hρ0, ↓reduceIte]
          rw [hRay_eq_M (ρ q) _, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hρ_pos]
          exact mul_le_of_le_one_right (le_of_lt hρ_pos) (hNorm_cup hw_cup)

      have hCont_Flid : ContinuousOn F_lid K_lid := by
        intro p₀ hp₀
        rcases eq_or_lt_of_le hp₀.1.2.1 with hs0_eq | hs0_pos
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          refine ⟨ε, hε, fun p hp hdist => ?_⟩
          have hp0_val : F_lid p₀ = e_uh := by
            simp [F_lid, ← hs0_eq]
          rw [hp0_val, dist_eq_norm]
          have hp2_lt : p.2 < ε := by
            have hd2 : dist p.2 p₀.2 ≤ dist p p₀ := by
              rw [Prod.dist_eq]; exact le_max_right _ _
            rw [← hs0_eq, Real.dist_eq, sub_zero, abs_of_nonneg hp.1.2.1] at hd2
            linarith
          exact lt_of_le_of_lt (hBound_lid p hp) hp2_lt
        · let U_pos : Set ((Fin S.n → ℝ) × ℝ) := {p | 0 < p.2}
          have hOpen_U : IsOpen U_pos := isOpen_lt continuous_const continuous_snd
          let G_lid : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) := fun p =>
            (1 - p.2) • e_uh + p.2 • Ψ_lid_of u b (e_u + p.2⁻¹ • (p.1 - e_u))
          let ray_lid : (Fin S.n → ℝ) × ℝ → (Fin S.n → ℝ) := fun p =>
            e_u + p.2⁻¹ • (p.1 - e_u)
          have hCont_ray : ContinuousOn ray_lid (K_lid ∩ U_pos) :=
            continuousOn_const.add
              ((continuousOn_snd.inv₀ (fun p hp => ne_of_gt hp.2)).smul
                (continuousOn_fst.sub continuousOn_const))
          have hMaps_ray : Set.MapsTo ray_lid (K_lid ∩ U_pos) (cut2sbDualStar S u) :=
            fun p hp => (hρ_ray p.1 hp.1.1.1 p.2 ⟨hp.2, hp.1.1.2.2⟩ hp.1.2).1
          have hCont_G : ContinuousOn G_lid (K_lid ∩ U_pos) :=
            ((continuousOn_const.sub continuousOn_snd).smul continuousOn_const).add
              (continuousOn_snd.smul (hCont_lid.comp hCont_ray hMaps_ray))
          have hCont_Flid_pos : ContinuousOn F_lid (K_lid ∩ U_pos) :=
            hCont_G.congr (fun p hp => if_neg (not_le_of_gt hp.2))
          exact (hCont_Flid_pos.continuousWithinAt ⟨hp₀, hs0_pos⟩).mono_of_mem_nhdsWithin
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hOpen_U.mem_nhds hs0_pos)))

      have hCont_Fwall : ContinuousOn F_wall K_wall := by
        intro p₀ hp₀
        have hρ0_nonneg : 0 ≤ ρ p₀.1 := (hρ_props p₀.1 hp₀.1.1).1.1
        rcases eq_or_lt_of_le hρ0_nonneg with hρ0_eq | hρ0_pos
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hContAt_ρ1 : ContinuousAt (fun p : (Fin S.n → ℝ) × ℝ => ρ p.1) p₀ :=
            (hCont_ρ.comp continuous_fst).continuousAt
          obtain ⟨δ₀, hδ₀, hρ_ball⟩ := Metric.continuousAt_iff.mp hContAt_ρ1 ε hε
          refine ⟨δ₀, hδ₀, fun p hp hdist => ?_⟩
          have hp0_val : F_wall p₀ = e_uh := by
            simp [F_wall, ← hρ0_eq]
          rw [hp0_val, dist_eq_norm]
          have hρp_lt : ρ p.1 < ε := by
            have hd := hρ_ball hdist
            rw [← hρ0_eq, Real.dist_eq, sub_zero,
              abs_of_nonneg (hρ_props p.1 hp.1.1).1.1] at hd
            exact hd
          exact lt_of_le_of_lt (hBound_wall p hp) hρp_lt
        · let V_pos : Set ((Fin S.n → ℝ) × ℝ) := {p | 0 < ρ p.1}
          have hOpen_V : IsOpen V_pos :=
            isOpen_lt continuous_const (hCont_ρ.comp continuous_fst)
          let G_wall : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) := fun p =>
            (1 - ρ p.1) • e_uh +
              (ρ p.1) • W_ub (e_u + (ρ p.1)⁻¹ • (p.1 - e_u)) ((ρ p.1)⁻¹ * p.2)
          let ray_wall : (Fin S.n → ℝ) × ℝ → (Fin S.n → ℝ) × ℝ := fun p =>
            (e_u + (ρ p.1)⁻¹ • (p.1 - e_u), (ρ p.1)⁻¹ * p.2)
          have hCont_ρfst : ContinuousOn (fun p : (Fin S.n → ℝ) × ℝ => ρ p.1) (K_wall ∩ V_pos) :=
            (hCont_ρ.comp continuous_fst).continuousOn
          have hCont_ρinv : ContinuousOn (fun p : (Fin S.n → ℝ) × ℝ => (ρ p.1)⁻¹) (K_wall ∩ V_pos) :=
            hCont_ρfst.inv₀ (fun p hp => ne_of_gt hp.2)
          have hCont_ray : ContinuousOn ray_wall (K_wall ∩ V_pos) :=
            (continuousOn_const.add (hCont_ρinv.smul (continuousOn_fst.sub continuousOn_const))).prodMk
              (hCont_ρinv.mul continuousOn_snd)
          have hMaps_ray : Set.MapsTo ray_wall (K_wall ∩ V_pos)
              (cut2sbDualBdry S u ×ˢ Set.Icc (0 : ℝ) 1) := by
            intro p hp
            have hρ_le1 : ρ p.1 ≤ 1 := (hρ_props p.1 hp.1.1.1).1.2
            obtain ⟨hq_star, hρ_proj⟩ := hρ_ray p.1 hp.1.1.1 (ρ p.1) ⟨hp.2, hρ_le1⟩ le_rfl
            rw [inv_mul_cancel₀ (ne_of_gt hp.2)] at hρ_proj
            refine ⟨(hρ_props _ hq_star).2.2.mp hρ_proj,
              mul_nonneg (inv_nonneg.mpr (le_of_lt hp.2)) hp.1.1.2.1, ?_⟩
            calc (ρ p.1)⁻¹ * p.2 ≤ (ρ p.1)⁻¹ * ρ p.1 :=
                mul_le_mul_of_nonneg_left hp.1.2 (inv_nonneg.mpr (le_of_lt hp.2))
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hp.2)
          have hCont_G : ContinuousOn G_wall (K_wall ∩ V_pos) :=
            ((continuousOn_const.sub hCont_ρfst).smul continuousOn_const).add
              (hCont_ρfst.smul (hCont_W.comp hCont_ray hMaps_ray))
          have hCont_Fwall_pos : ContinuousOn F_wall (K_wall ∩ V_pos) :=
            hCont_G.congr (fun p hp => if_neg (not_le_of_gt hp.2))
          exact (hCont_Fwall_pos.continuousWithinAt ⟨hp₀, hρ0_pos⟩).mono_of_mem_nhdsWithin
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hOpen_V.mem_nhds hρ0_pos)))

      rw [hUnion_D]
      exact (hCont_Flid.congr hEq_lid).union_of_isClosed (hCont_Fwall.congr hEq_wall)
        hClosed_Klid hClosed_Kwall

    
    have hF_zero : ∀ q ∈ cut2sbDualStar S u, F (q, 0) = pbtcPushLinear ι_S q := by
      intro q hq
      have hρ_nonneg : 0 ≤ ρ q := (hρ_props q hq).1.1
      have hρ_le1 : ρ q ≤ 1 := (hρ_props q hq).1.2
      have hmax : max (ρ q) (0 : ℝ) = ρ q := max_eq_left hρ_nonneg
      change (if max (ρ q) 0 ≤ 0 then e_uh
        else if ρ q ≤ 0 then _
        else (1 - ρ q) • e_uh + (ρ q) • W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * 0)) =
        pbtcPushLinear ι_S q
      rw [hmax]
      by_cases hρ0 : ρ q ≤ 0
      · have hρ_eq0 : ρ q = 0 := le_antisymm hρ0 hρ_nonneg
        have hq_eu : q = e_u := (hρ_props q hq).2.1.mp hρ_eq0
        rw [if_pos hρ0, hq_eu]
        exact (hPush_single u).symm
      · have hρ_pos : 0 < ρ q := not_le.mp hρ0
        obtain ⟨hq_star, hρ_proj⟩ := hρ_ray q hq (ρ q) ⟨hρ_pos, hρ_le1⟩ le_rfl
        rw [inv_mul_cancel₀ (ne_of_gt hρ_pos)] at hρ_proj
        have hq_bdry : e_u + (ρ q)⁻¹ • (q - e_u) ∈ cut2sbDualBdry S u :=
          (hρ_props _ hq_star).2.2.mp hρ_proj
        simp only [hρ0, ↓reduceIte, mul_zero]
        rw [hW_zero _ hq_bdry]
        have heuh_push : e_uh = pbtcPushLinear ι_S e_u := (hPush_single u).symm
        rw [heuh_push, ← map_smul, ← map_smul, ← map_add]
        congr 1
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hne : ρ q ≠ 0 := ne_of_gt hρ_pos
        calc (1 - ρ q) * e_u i + ρ q * (e_u i + (ρ q)⁻¹ * (q i - e_u i))
            = e_u i + (ρ q * (ρ q)⁻¹) * (q i - e_u i) := by ring
          _ = e_u i + 1 * (q i - e_u i) := by rw [mul_inv_cancel₀ hne]
          _ = q i := by ring

    
    have hF_bdry : ∀ q ∈ cut2sbDualBdry S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        F (q, s) = W_ub q s := by
      intro q hq s hs
      have hρ1 : ρ q = 1 := (hρ_props q hq.1).2.2.mpr hq
      have hmax : max (ρ q) s = 1 := by rw [hρ1]; exact max_eq_left hs.2
      change (if max (ρ q) s ≤ 0 then e_uh
        else if ρ q ≤ s then (1 - s) • e_uh + s • Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u))
        else (1 - ρ q) • e_uh + (ρ q) • W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * s)) =
        W_ub q s
      rw [hmax, hρ1]
      have hnot0 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hnot0, ↓reduceIte]
      by_cases h1s : (1 : ℝ) ≤ s
      · have hs1 : s = 1 := le_antisymm hs.2 h1s
        subst hs1
        simp only [le_refl, ↓reduceIte, sub_self, zero_smul, zero_add, inv_one, one_smul,
          add_sub_cancel]
        exact hAgree_lid q hq
      · simp only [h1s, ↓reduceIte, sub_self, zero_smul, zero_add, inv_one, one_smul,
          one_mul, add_sub_cancel]

    
    have hCup_bounds : ∀ {z : Fin M₂_ext.n → ℝ}, z ∈ C_cup →
        s_star z ∈ Set.Icc (0 : ℝ) 1 ∧
        γ z ∈ Set.Icc (0 : ℝ) 1 ∧
        (γ z ≤ 0 → z = e_uh) := by
      rintro z ⟨t, _, _, _, hz_simp, hsum_ge, hdom⟩
      have hsum_le1 : ∑ v ∈ V_S, z v ≤ 1 := by
        calc ∑ v ∈ V_S, z v ≤ ∑ i : Fin M₂_ext.n, z i :=
            Finset.sum_le_univ_sum_of_nonneg hz_simp.1
          _ = 1 := hz_simp.2.1
      have hs_mem : s_star z ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [s_star]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨v₀, hv₀⟩ := id hne_V
      have hsup_nonneg : 0 ≤ (V_S.erase u_hat).sup' hne_V (fun v => z v) :=
        le_trans (hz_simp.1 v₀) (Finset.le_sup' (fun v => z v) hv₀)
      have hsup_le : (V_S.erase u_hat).sup' hne_V (fun v => z v) ≤ z u_hat :=
        Finset.sup'_le hne_V _ (fun v hv => hdom v (Finset.mem_of_mem_erase hv))
      have hzu_le1 : z u_hat ≤ 1 := by
        calc z u_hat ≤ ∑ i : Fin M₂_ext.n, z i :=
            Finset.single_le_sum (fun i _ => hz_simp.1 i) (Finset.mem_univ u_hat)
          _ = 1 := hz_simp.2.1
      have hγ_mem : γ z ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hγ_eq z]
        exact ⟨by linarith, by linarith⟩
      refine ⟨hs_mem, hγ_mem, ?_⟩
      intro hγ0
      rw [hγ_eq z] at hγ0
      have hzu1 : z u_hat = 1 := by linarith
      ext i
      by_cases hiu : i = u_hat
      · subst hiu; simp [e_uh, hzu1]
      · have hpair : z u_hat + z i ≤ 1 := by
          calc z u_hat + z i = ∑ k ∈ ({u_hat, i} : Finset (Fin M₂_ext.n)), z k := by
                rw [Finset.sum_pair (Ne.symm hiu)]
            _ ≤ ∑ k : Fin M₂_ext.n, z k := Finset.sum_le_univ_sum_of_nonneg hz_simp.1
            _ = 1 := hz_simp.2.1
        have hzi0 : z i = 0 := le_antisymm (by linarith) (hz_simp.1 i)
        simp [e_uh, Pi.single_eq_of_ne hiu, hzi0]

    
    have hF_branch_props : ∀ q ∈ cut2sbDualStar S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        F (q, s) ∈ C_cup ∧
        (∑ v ∈ V_S, F (q, s) v) = 1 - s / 2 ∧
        (0 < s → ρ q ≤ s → γ (F (q, s)) ≤ s) ∧
        (s < ρ q → γ (F (q, s)) = ρ q) := by
      intro q hq s hs
      have hρ_mem := (hρ_props q hq).1
      by_cases h0 : max (ρ q) s ≤ 0
      · have hs_le0 : s ≤ 0 := le_trans (le_max_right _ _) h0
        have hρ_le0 : ρ q ≤ 0 := le_trans (le_max_left _ _) h0
        have hs_eq0 : s = 0 := le_antisymm hs_le0 hs.1
        have hF_val : F (q, s) = e_uh := if_pos h0
        rw [hF_val]
        refine ⟨hApex u b, ?_, ?_, ?_⟩
        · rw [hSingle_sum_VS u, hs_eq0]; norm_num
        · intro hs_pos; linarith
        · intro hs_lt; linarith [hs.1]
      · by_cases hρs : ρ q ≤ s
        · have hs_pos : 0 < s := by
            have hm := not_le.mp h0
            rwa [max_eq_right hρs] at hm
          have hq_proj : e_u + s⁻¹ • (q - e_u) ∈ cut2sbDualStar S u :=
            (hρ_ray q hq s ⟨hs_pos, hs.2⟩ hρs).1
          let p_lid := Ψ_lid_of u b (e_u + s⁻¹ • (q - e_u))
          have hp_lub : p_lid ∈ L_ub := hBij_lid.mapsTo hq_proj
          have hp_cup : p_lid ∈ C_cup := hLub_sub_Ccup hp_lub
          have hF_val : F (q, s) = (1 - s) • e_uh + s • p_lid := by
            change (if max (ρ q) s ≤ 0 then _ else if ρ q ≤ s then _ else _) = _
            rw [if_neg h0, if_pos hρs]
          rw [hF_val]
          refine ⟨hCup_conv hp_cup hs, ?_, ?_, ?_⟩
          · obtain ⟨_, _, _, _, _, hsum_p, _⟩ := hp_lub
            rw [hRay_eq_M s p_lid, hSumVS_ray s p_lid, hsum_p]
            ring
          · intro _ _
            rw [hRay_eq_M s p_lid, hγ_scale hs.1 p_lid]
            exact mul_le_of_le_one_right hs.1 (hCup_bounds hp_cup).2.1.2
          · intro hs_lt; linarith
        · have hs_lt : s < ρ q := not_le.mp hρs
          have hρ_pos : 0 < ρ q := lt_of_le_of_lt hs.1 hs_lt
          obtain ⟨hq_star, hρ_proj⟩ := hρ_ray q hq (ρ q) ⟨hρ_pos, hρ_mem.2⟩ le_rfl
          rw [inv_mul_cancel₀ (ne_of_gt hρ_pos)] at hρ_proj
          have hq_bdry : e_u + (ρ q)⁻¹ • (q - e_u) ∈ cut2sbDualBdry S u :=
            (hρ_props _ hq_star).2.2.mp hρ_proj
          have hs'_mem : (ρ q)⁻¹ * s ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hρ_pos)) hs.1,
             by calc (ρ q)⁻¹ * s ≤ (ρ q)⁻¹ * ρ q :=
                      mul_le_mul_of_nonneg_left (le_of_lt hs_lt) (inv_nonneg.mpr (le_of_lt hρ_pos))
                  _ = 1 := inv_mul_cancel₀ (ne_of_gt hρ_pos)⟩
          let w_wall := W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * s)
          obtain ⟨hw_cup, hsum_w, hγ_w, _⟩ := hW_props _ hq_bdry _ hs'_mem
          have hF_val : F (q, s) = (1 - ρ q) • e_uh + (ρ q) • w_wall := by
            change (if max (ρ q) s ≤ 0 then _ else if ρ q ≤ s then _ else _) = _
            rw [if_neg h0, if_neg hρs]
          rw [hF_val]
          refine ⟨hCup_conv hw_cup hρ_mem, ?_, ?_, ?_⟩
          · rw [hRay_eq_M (ρ q) w_wall, hSumVS_ray (ρ q) w_wall, hsum_w]
            have hne : ρ q ≠ 0 := ne_of_gt hρ_pos
            calc 1 - ρ q * (1 - (1 - (ρ q)⁻¹ * s / 2))
                = 1 - (ρ q * (ρ q)⁻¹) * s / 2 := by ring
              _ = 1 - 1 * s / 2 := by rw [mul_inv_cancel₀ hne]
              _ = 1 - s / 2 := by ring
          · intro _ hle; exact absurd hle hρs
          · intro _
            rw [hRay_eq_M (ρ q) w_wall, hγ_scale hρ_mem.1 w_wall, hγ_w, mul_one]

    
    have hBackRay : ∀ {z : Fin M₂_ext.n → ℝ}, z ∈ C_cup →
        ∀ {c : ℝ}, 0 < c → c ≤ 1 → γ z ≤ c →
        let x := e_uh + c⁻¹ • (z - e_uh)
        (∃ t ∈ M₂_ext.tets, u_hat ∈ zhTetFinset t ∧
          (if b then ∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y
           else ∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
          x ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) ∧
          ∀ v ∈ V_S, x v ≤ x u_hat) ∧
        γ x = c⁻¹ * γ z ∧
        s_star x = c⁻¹ * s_star z := by
      rintro z ⟨t, ht, hu_t, hb_t, hz_simp, _, _⟩ c hc_pos _ hγ_le_c
      let x := e_uh + c⁻¹ • (z - e_uh)
      have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have hc_inv_nonneg : 0 ≤ c⁻¹ := le_of_lt hc_inv_pos
      have hDom_x : ∀ v ∈ V_S.erase u_hat, x v ≤ x u_hat := by
        intro v hv
        have hvu : v ≠ u_hat := (Finset.mem_erase.mp hv).1
        have hv_le_sup : z v ≤ (V_S.erase u_hat).sup' hne_V (fun w => z w) :=
          Finset.le_sup' (fun w => z w) hv
        have h1zv_le_c : 1 - z u_hat + z v ≤ c := by
          have hγz := hγ_eq z
          linarith
        have hmul_le1 : c⁻¹ * (1 - z u_hat + z v) ≤ 1 := by
          calc c⁻¹ * (1 - z u_hat + z v) ≤ c⁻¹ * c :=
              mul_le_mul_of_nonneg_left h1zv_le_c hc_inv_nonneg
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hc_pos)
        have hxu : x u_hat = 1 - c⁻¹ * (1 - z u_hat) := by
          dsimp only [x, e_uh]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
          ring
        have hxv : x v = c⁻¹ * z v := by
          dsimp only [x, e_uh]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hvu,
            smul_eq_mul, sub_zero, zero_add]
        linarith
      have hDom_all : ∀ v ∈ V_S, x v ≤ x u_hat := by
        intro v hv
        by_cases hvu : v = u_hat
        · rw [hvu]
        · exact hDom_x v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
      have hx_nonneg : ∀ i : Fin M₂_ext.n, 0 ≤ x i := by
        intro i
        by_cases hiu : i = u_hat
        · subst hiu
          obtain ⟨v₀, hv₀⟩ := id hne_V
          have hv₀_ne : v₀ ≠ u_hat := (Finset.mem_erase.mp hv₀).1
          have hxv₀ : 0 ≤ x v₀ := by
            dsimp only [x, e_uh]
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hv₀_ne,
              smul_eq_mul, sub_zero, zero_add]
            exact mul_nonneg hc_inv_nonneg (hz_simp.1 v₀)
          exact le_trans hxv₀ (hDom_x v₀ hv₀)
        · dsimp only [x, e_uh]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hiu,
            smul_eq_mul, sub_zero, zero_add]
          exact mul_nonneg hc_inv_nonneg (hz_simp.1 i)
      have hx_sum : ∑ i : Fin M₂_ext.n, x i = 1 := by
        have he_sum : ∑ i : Fin M₂_ext.n, e_uh i = 1 := (hSingle_simp u_hat _ hu_t).2.1
        dsimp only [x]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          he_sum, hz_simp.2.1]
        ring
      have hx_supp : ∀ i : Fin M₂_ext.n, i ∉ zhTetFinset t → x i = 0 := by
        intro i hit
        have hiu : i ≠ u_hat := fun h => hit (h ▸ hu_t)
        dsimp only [x, e_uh]
        simp [Pi.single_eq_of_ne hiu, hz_simp.2.2 i hit]
      exact ⟨⟨t, ht, hu_t, hb_t, ⟨hx_nonneg, hx_sum, hx_supp⟩, hDom_all⟩,
        hγ_scale hc_inv_nonneg z, hsstar_scale c⁻¹ z⟩

    
    have hBij_F : Set.BijOn F D C_cup := by
      refine ⟨fun p hp => (hF_branch_props p.1 hp.1 p.2 hp.2).1, ?_, ?_⟩
      · 
        rintro ⟨q₁, s₁⟩ ⟨hq₁, hs₁⟩ ⟨q₂, s₂⟩ ⟨hq₂, hs₂⟩ hEq
        have hsum₁ := (hF_branch_props q₁ hq₁ s₁ hs₁).2.1
        have hsum₂ := (hF_branch_props q₂ hq₂ s₂ hs₂).2.1
        rw [hEq] at hsum₁
        have hs_eq : s₁ = s₂ := by linarith
        subst hs_eq
        rcases eq_or_lt_of_le hs₁.1 with rfl | hs_pos
        · rw [hF_zero q₁ hq₁, hF_zero q₂ hq₂] at hEq
          have hq_eq : q₁ = q₂ := by
            ext i
            have hi := congrFun hEq (ι_S i)
            rwa [hPush_apply, hPush_apply] at hi
          rw [hq_eq]
        · let z := F (q₂, s₁)
          have hEq' : F (q₁, s₁) = z := hEq
          have hnot0_1 : ¬ (max (ρ q₁) s₁ ≤ 0) :=
            not_le_of_gt (lt_of_lt_of_le hs_pos (le_max_right _ _))
          have hnot0_2 : ¬ (max (ρ q₂) s₁ ≤ 0) :=
            not_le_of_gt (lt_of_lt_of_le hs_pos (le_max_right _ _))
          by_cases hγs : γ z ≤ s₁
          · have hρ₁_le : ρ q₁ ≤ s₁ := by
              by_contra hnot
              have hγ₁ := (hF_branch_props q₁ hq₁ s₁ hs₁).2.2.2 (not_le.mp hnot)
              rw [hEq'] at hγ₁
              linarith [not_le.mp hnot]
            have hρ₂_le : ρ q₂ ≤ s₁ := by
              by_contra hnot
              have hγ₂ := (hF_branch_props q₂ hq₂ s₁ hs₁).2.2.2 (not_le.mp hnot)
              change γ z = ρ q₂ at hγ₂
              linarith [not_le.mp hnot]
            have hF1 : F (q₁, s₁) = (1 - s₁) • e_uh + s₁ • Ψ_lid_of u b (e_u + s₁⁻¹ • (q₁ - e_u)) := by
              change (if max (ρ q₁) s₁ ≤ 0 then _ else if ρ q₁ ≤ s₁ then _ else _) = _
              rw [if_neg hnot0_1, if_pos hρ₁_le]
            have hF2 : F (q₂, s₁) = (1 - s₁) • e_uh + s₁ • Ψ_lid_of u b (e_u + s₁⁻¹ • (q₂ - e_u)) := by
              change (if max (ρ q₂) s₁ ≤ 0 then _ else if ρ q₂ ≤ s₁ then _ else _) = _
              rw [if_neg hnot0_2, if_pos hρ₂_le]
            rw [hF1, hF2] at hEq
            have hΨ_eq : Ψ_lid_of u b (e_u + s₁⁻¹ • (q₁ - e_u)) =
                Ψ_lid_of u b (e_u + s₁⁻¹ • (q₂ - e_u)) := by
              ext i
              have hi := congrFun hEq i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
              have hs_ne : s₁ ≠ 0 := ne_of_gt hs_pos
              exact mul_left_cancel₀ hs_ne (by linarith)
            have hproj_eq : e_u + s₁⁻¹ • (q₁ - e_u) = e_u + s₁⁻¹ • (q₂ - e_u) :=
              hBij_lid.injOn (hρ_ray q₁ hq₁ s₁ ⟨hs_pos, hs₁.2⟩ hρ₁_le).1
                (hρ_ray q₂ hq₂ s₁ ⟨hs_pos, hs₁.2⟩ hρ₂_le).1 hΨ_eq
            have hq_eq : q₁ = q₂ := by
              ext i
              have hi := congrFun hproj_eq i
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
              have hinv_ne : s₁⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hs_pos)
              have hsub : q₁ i - e_u i = q₂ i - e_u i := mul_left_cancel₀ hinv_ne (by linarith)
              linarith
            rw [hq_eq]
          · have hs_lt_γ : s₁ < γ z := not_le.mp hγs
            have hs_lt_ρ₁ : s₁ < ρ q₁ := by
              by_contra hle
              have hγ₁ := (hF_branch_props q₁ hq₁ s₁ hs₁).2.2.1 hs_pos (not_lt.mp hle)
              rw [hEq'] at hγ₁
              linarith
            have hs_lt_ρ₂ : s₁ < ρ q₂ := by
              by_contra hle
              have hγ₂ := (hF_branch_props q₂ hq₂ s₁ hs₁).2.2.1 hs_pos (not_lt.mp hle)
              change γ z ≤ s₁ at hγ₂
              linarith
            have hρ₁_eq_γ : ρ q₁ = γ z := by
              have h1 := (hF_branch_props q₁ hq₁ s₁ hs₁).2.2.2 hs_lt_ρ₁
              rw [hEq'] at h1; exact h1.symm
            have hρ₂_eq_γ : ρ q₂ = γ z :=
              ((hF_branch_props q₂ hq₂ s₁ hs₁).2.2.2 hs_lt_ρ₂).symm
            have hr_eq : ρ q₁ = ρ q₂ := hρ₁_eq_γ.trans hρ₂_eq_γ.symm
            let r := ρ q₂
            have hr_pos : 0 < r := lt_of_lt_of_le hs_pos (le_of_lt hs_lt_ρ₂)
            have hr_le1 : r ≤ 1 := (hρ_props q₂ hq₂).1.2
            have hF1 : F (q₁, s₁) = (1 - r) • e_uh + r • W_ub (e_u + r⁻¹ • (q₁ - e_u)) (r⁻¹ * s₁) := by
              change (if max (ρ q₁) s₁ ≤ 0 then e_uh
                else if ρ q₁ ≤ s₁ then _
                else (1 - ρ q₁) • e_uh + (ρ q₁) • W_ub (e_u + (ρ q₁)⁻¹ • (q₁ - e_u)) ((ρ q₁)⁻¹ * s₁)) = _
              rw [if_neg hnot0_1, if_neg (not_le_of_gt hs_lt_ρ₁), hr_eq]
            have hF2 : F (q₂, s₁) = (1 - r) • e_uh + r • W_ub (e_u + r⁻¹ • (q₂ - e_u)) (r⁻¹ * s₁) := by
              change (if max (ρ q₂) s₁ ≤ 0 then e_uh
                else if ρ q₂ ≤ s₁ then _
                else (1 - r) • e_uh + r • W_ub (e_u + r⁻¹ • (q₂ - e_u)) (r⁻¹ * s₁)) = _
              rw [if_neg hnot0_2, if_neg (not_le_of_gt hs_lt_ρ₂)]
            rw [hF1, hF2] at hEq
            have hW_eq : W_ub (e_u + r⁻¹ • (q₁ - e_u)) (r⁻¹ * s₁) =
                W_ub (e_u + r⁻¹ • (q₂ - e_u)) (r⁻¹ * s₁) := by
              ext i
              have hi := congrFun hEq i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
              exact mul_left_cancel₀ (ne_of_gt hr_pos) (by linarith)
            obtain ⟨hq1_star, hρ1_proj⟩ := hρ_ray q₁ hq₁ r ⟨hr_pos, hr_le1⟩ (le_of_eq hr_eq)
            have hρ1_proj' : ρ (e_u + r⁻¹ • (q₁ - e_u)) = 1 := by
              rw [hr_eq] at hρ1_proj
              change ρ (e_u + r⁻¹ • (q₁ - e_u)) = r⁻¹ * r at hρ1_proj
              rwa [inv_mul_cancel₀ (ne_of_gt hr_pos)] at hρ1_proj
            have hq1_bdry : e_u + r⁻¹ • (q₁ - e_u) ∈ cut2sbDualBdry S u :=
              (hρ_props _ hq1_star).2.2.mp hρ1_proj'
            obtain ⟨hq2_star, hρ2_proj⟩ := hρ_ray q₂ hq₂ r ⟨hr_pos, hr_le1⟩ le_rfl
            rw [inv_mul_cancel₀ (ne_of_gt hr_pos)] at hρ2_proj
            have hq2_bdry : e_u + r⁻¹ • (q₂ - e_u) ∈ cut2sbDualBdry S u :=
              (hρ_props _ hq2_star).2.2.mp hρ2_proj
            have hs'_mem : r⁻¹ * s₁ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) hs₁.1,
               by calc r⁻¹ * s₁ ≤ r⁻¹ * r :=
                        mul_le_mul_of_nonneg_left (le_of_lt hs_lt_ρ₂) (inv_nonneg.mpr (le_of_lt hr_pos))
                    _ = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)⟩
            have hpair_eq :=
              hBij_W.injOn
                (x₁ := (e_u + r⁻¹ • (q₁ - e_u), r⁻¹ * s₁))
                (x₂ := (e_u + r⁻¹ • (q₂ - e_u), r⁻¹ * s₁))
                ⟨hq1_bdry, hs'_mem⟩ ⟨hq2_bdry, hs'_mem⟩ hW_eq
            have hproj_eq : e_u + r⁻¹ • (q₁ - e_u) = e_u + r⁻¹ • (q₂ - e_u) :=
              congrArg Prod.fst hpair_eq
            have hq_eq : q₁ = q₂ := by
              ext i
              have hi := congrFun hproj_eq i
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
              have hinv_ne : r⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hr_pos)
              have hsub : q₁ i - e_u i = q₂ i - e_u i := mul_left_cancel₀ hinv_ne (by linarith)
              linarith
            rw [hq_eq]
      · 
        intro z hz
        obtain ⟨hs_mem, hγ_mem, hγ0_imp⟩ := hCup_bounds hz
        by_cases h0 : max (γ z) (s_star z) ≤ 0
        · have hγ0 : γ z ≤ 0 := le_trans (le_max_left _ _) h0
          rw [hγ0_imp hγ0]
          refine ⟨(e_u, 0), ⟨heu_star, by norm_num⟩, ?_⟩
          have hρ_eu : ρ e_u = 0 := (hρ_props e_u heu_star).2.1.mpr rfl
          change (if max (ρ e_u) 0 ≤ 0 then e_uh else _) = e_uh
          rw [hρ_eu]
          simp
        · by_cases hγs : γ z ≤ s_star z
          · let s := s_star z
            have hs_pos : 0 < s := by
              have hm := not_le.mp h0
              rwa [max_eq_right hγs] at hm
            obtain ⟨⟨t, ht, hu_t, hb_t, hx_simp, hdom_x⟩, _, hsx⟩ :=
              hBackRay hz hs_pos hs_mem.2 hγs
            let x := e_uh + s⁻¹ • (z - e_uh)
            rw [inv_mul_cancel₀ (ne_of_gt hs_pos)] at hsx
            have hx_sum_VS : ∑ v ∈ V_S, x v = 1 / 2 := by
              dsimp only [s_star] at hsx
              linarith
            have hx_lub : x ∈ L_ub := ⟨t, ht, hu_t, hb_t, hx_simp, hx_sum_VS, hdom_x⟩
            obtain ⟨q_proj, hq_proj_star, hΨ_qproj⟩ := hBij_lid.surjOn hx_lub
            let q := (1 - s) • e_u + s • q_proj
            have hq_star : q ∈ cut2sbDualStar S u := hStar_conv hq_proj_star hs_mem
            have hρ_q : ρ q ≤ s := by
              dsimp only [q]
              rw [hRay_eq_S s q_proj, hρ_scale hs_mem.1 q_proj]
              exact mul_le_of_le_one_right hs_mem.1 (hρ_props q_proj hq_proj_star).1.2
            have hnot0 : ¬ (max (ρ q) s ≤ 0) :=
              not_le_of_gt (lt_of_lt_of_le hs_pos (le_max_right _ _))
            have hrec_q : e_u + s⁻¹ • (q - e_u) = q_proj := by
              dsimp only [q]
              rw [hRay_eq_S s q_proj, add_sub_cancel_left, smul_smul,
                inv_mul_cancel₀ (ne_of_gt hs_pos), one_smul, add_sub_cancel]
            refine ⟨(q, s), ⟨hq_star, hs_mem⟩, ?_⟩
            change (if max (ρ q) s ≤ 0 then _ else if ρ q ≤ s then _ else _) = z
            rw [if_neg hnot0, if_pos hρ_q, hrec_q, hΨ_qproj]
            dsimp only [x]
            rw [hRay_eq_M s _, add_sub_cancel_left, smul_smul,
              mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul, add_sub_cancel]
          · have hs_lt_γ : s_star z < γ z := not_le.mp hγs
            let r := γ z
            let s := s_star z
            have hr_pos : 0 < r := lt_of_le_of_lt hs_mem.1 hs_lt_γ
            obtain ⟨⟨t, ht, hu_t, hb_t, hx_simp, hdom_x⟩, hγx, hsx⟩ :=
              hBackRay hz hr_pos hγ_mem.2 le_rfl
            let x := e_uh + r⁻¹ • (z - e_uh)
            rw [inv_mul_cancel₀ (ne_of_gt hr_pos)] at hγx
            have hsx_le1 : s_star x ≤ 1 := by
              rw [hsx]
              calc r⁻¹ * s ≤ r⁻¹ * r :=
                  mul_le_mul_of_nonneg_left (le_of_lt hs_lt_γ) (inv_nonneg.mpr (le_of_lt hr_pos))
                _ = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)
            have hx_sum_ge : (1 / 2 : ℝ) ≤ ∑ v ∈ V_S, x v := by
              dsimp only [s_star] at hsx_le1
              linarith
            have hx_wall_tgt : x ∈ {w ∈ C_cup | γ w = 1} :=
              ⟨⟨t, ht, hu_t, hb_t, hx_simp, hx_sum_ge, hdom_x⟩, hγx⟩
            obtain ⟨⟨q_proj, s'⟩, ⟨hq_proj_bdry, hs'_mem⟩, hW_eq_x_raw⟩ :=
              hBij_W.surjOn hx_wall_tgt
            have hW_eq_x : W_ub q_proj s' = x := hW_eq_x_raw
            have hsum_w := (hW_props q_proj hq_proj_bdry s' hs'_mem).2.1
            rw [hW_eq_x] at hsum_w
            have hs'_eq : s' = r⁻¹ * s := by
              have h1 : s_star x = s' := by
                dsimp only [s_star]
                linarith
              exact h1.symm.trans hsx
            let q := (1 - r) • e_u + r • q_proj
            have hq_star : q ∈ cut2sbDualStar S u := hStar_conv hq_proj_bdry.1 hγ_mem
            have hρ_q : ρ q = r := by
              dsimp only [q]
              rw [hRay_eq_S r q_proj, hρ_scale hγ_mem.1 q_proj,
                (hρ_props q_proj hq_proj_bdry.1).2.2.mpr hq_proj_bdry, mul_one]
            have hnot0 : ¬ (max (ρ q) s ≤ 0) := by
              rw [hρ_q]
              exact not_le_of_gt (lt_of_lt_of_le hr_pos (le_max_left _ _))
            have hnot_le : ¬ (ρ q ≤ s) := by
              rw [hρ_q]
              exact not_le_of_gt hs_lt_γ
            have hrec_q : e_u + (ρ q)⁻¹ • (q - e_u) = q_proj := by
              rw [hρ_q]
              dsimp only [q]
              rw [hRay_eq_S r q_proj, add_sub_cancel_left, smul_smul,
                inv_mul_cancel₀ (ne_of_gt hr_pos), one_smul, add_sub_cancel]
            refine ⟨(q, s), ⟨hq_star, hs_mem⟩, ?_⟩
            change (if max (ρ q) s ≤ 0 then e_uh
              else if ρ q ≤ s then _
              else (1 - ρ q) • e_uh + (ρ q) • W_ub (e_u + (ρ q)⁻¹ • (q - e_u)) ((ρ q)⁻¹ * s)) = z
            rw [if_neg hnot0, if_neg hnot_le, hrec_q, hρ_q, ← hs'_eq, hW_eq_x]
            dsimp only [x]
            rw [hRay_eq_M r _, add_sub_cancel_left, smul_smul,
              mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul, add_sub_cancel]

    
    have hTie : ∀ q ∈ cut2sbDualStar S u, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ u' : Fin S.n, F (q, s) (ι_S u') = F (q, s) u_hat → q ∈ cut2sbDualStar S u' := by
      intro q hq s hs u' htie
      by_cases hu' : u' = u
      · rwa [hu']
      · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rw [hF_zero q hq] at htie
          change pbtcPushLinear ι_S q (ι_S u') = pbtcPushLinear ι_S q (ι_S u) at htie
          rw [hPush_apply, hPush_apply] at htie
          exact ⟨hq.1, fun v => le_trans (hq.2 v) (le_of_eq htie.symm)⟩
        · let z := F (q, s)
          have hz_cup : z ∈ C_cup := (hF_branch_props q hq s hs).1
          obtain ⟨_, _, _, _, _, _, hdom_z⟩ := hz_cup
          have hu'_erase : ι_S u' ∈ V_S.erase u_hat :=
            Finset.mem_erase.mpr ⟨fun h => hu' (hInj_ιS h), hMem_VS u'⟩
          have hsup_ge : z u_hat ≤ (V_S.erase u_hat).sup' hne_V (fun v => z v) := by
            have h1 : z (ι_S u') = z u_hat := htie
            rw [← h1]
            exact Finset.le_sup' (fun v => z v) hu'_erase
          have hsup_le : (V_S.erase u_hat).sup' hne_V (fun v => z v) ≤ z u_hat :=
            Finset.sup'_le hne_V _ (fun v hv => hdom_z v (Finset.mem_of_mem_erase hv))
          have hγ1 : γ z = 1 := by
            rw [hγ_eq z, le_antisymm hsup_le hsup_ge]
            ring
          have hq_bdry : q ∈ cut2sbDualBdry S u := by
            rcases lt_or_eq_of_le hs.2 with hs_lt1 | rfl
            · have hs_lt_ρ : s < ρ q := by
                by_contra hle
                have hγ_le_s := (hF_branch_props q hq s hs).2.2.1 hs_pos (not_lt.mp hle)
                change γ z ≤ s at hγ_le_s
                linarith
              have hρ1 : ρ q = 1 := by
                have hγ_eq_ρ := (hF_branch_props q hq s hs).2.2.2 hs_lt_ρ
                change γ z = ρ q at hγ_eq_ρ
                linarith
              exact (hρ_props q hq).2.2.mp hρ1
            · have hρ_le1 : ρ q ≤ 1 := (hρ_props q hq).1.2
              have hnot0 : ¬ (max (ρ q) (1 : ℝ) ≤ 0) := by
                rw [max_eq_right hρ_le1]; norm_num
              have hF1 : z = Ψ_lid_of u b q := by
                change (if max (ρ q) 1 ≤ 0 then _ else if ρ q ≤ 1 then _ else _) = _
                rw [if_neg hnot0, if_pos hρ_le1]
                simp [add_sub_cancel]
              have hΨq_bdry_tgt : Ψ_lid_of u b q ∈ {p ∈ L_ub | γ p = 1} :=
                ⟨hBij_lid.mapsTo hq, hF1 ▸ hγ1⟩
              obtain ⟨q₀, hq₀_bdry, hΨ_eq⟩ := hBij_lid₀.surjOn hΨq_bdry_tgt
              have hq_eq : q = q₀ := hBij_lid.injOn hq hq₀_bdry.1 hΨ_eq.symm
              rwa [hq_eq]
          have hW_eq : F (q, s) = W_ub q s := hF_bdry q hq_bdry s hs
          rw [hW_eq] at htie
          exact (hW_props q hq_bdry s hs).2.2.2 u' htie

    exact ⟨hCont_F, hBij_F, hF_zero, hF_bdry,
      fun q hq s hs => ⟨(hF_branch_props q hq s hs).2.1, hTie q hq s hs⟩⟩

  
  
  
  have hOverlap : ∀ (u₁ u₂ : Fin S.n) (b : Bool),
      ∀ q ∈ cut2sbDualStar S u₁ ∩ cut2sbDualStar S u₂, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Ψ_cup u₁ b (q, s) = Ψ_cup u₂ b (q, s) := by
    intro u₁ u₂ b q ⟨hq₁, hq₂⟩ s hs
    by_cases h12 : u₁ = u₂
    · rw [h12]
    · have hqu : q u₁ = q u₂ := le_antisymm (hq₂.2 u₁) (hq₁.2 u₂)
      have hq_bdry₁ : q ∈ cut2sbDualBdry S u₁ := ⟨hq₁, u₂, Ne.symm h12, hqu.symm⟩
      have hq_bdry₂ : q ∈ cut2sbDualBdry S u₂ := ⟨hq₂, u₁, h12, hqu⟩
      rw [(hCup_spec u₁ b).2.2.2.1 q hq_bdry₁ s hs,
          (hCup_spec u₂ b).2.2.2.1 q hq_bdry₂ s hs]
      exact hWall.2 u₁ u₂ h12 b q ⟨hq₁, hq₂⟩ s hs

  let bic_unwt : (Fin S.n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) := fun p =>
    if hq : ∃ u : Fin S.n, p.1 ∈ cut2sbDualStar S u then
      let u := Classical.choose hq
      if 0 ≤ p.2 then Ψ_cup u true (p.1, p.2)
      else Ψ_cup u false (p.1, -p.2)
    else 0

  have hCellPos : ∀ (u : Fin S.n), ∀ q ∈ cut2sbDualStar S u, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      bic_unwt (q, τ) = Ψ_cup u true (q, τ) := by
    intro u q hqu τ hτ
    have hq_ex : ∃ u' : Fin S.n, q ∈ cut2sbDualStar S u' := ⟨u, hqu⟩
    dsimp only [bic_unwt]
    rw [dif_pos hq_ex, if_pos hτ.1]
    exact hOverlap (Classical.choose hq_ex) u true q ⟨Classical.choose_spec hq_ex, hqu⟩ τ hτ

  have hCellNeg : ∀ (u : Fin S.n), ∀ q ∈ cut2sbDualStar S u, ∀ τ ∈ Set.Icc (-1 : ℝ) 0,
      bic_unwt (q, τ) = Ψ_cup u false (q, -τ) := by
    intro u q hqu τ hτ
    have hq_ex : ∃ u' : Fin S.n, q ∈ cut2sbDualStar S u' := ⟨u, hqu⟩
    have hnτ : -τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    by_cases h0τ : 0 ≤ τ
    · have hτ0 : τ = 0 := le_antisymm hτ.2 h0τ
      subst hτ0
      rw [hCellPos u q hqu 0 ⟨le_rfl, zero_le_one⟩, neg_zero,
        (hCup_spec u true).2.2.1 q hqu, (hCup_spec u false).2.2.1 q hqu]
    · dsimp only [bic_unwt]
      rw [dif_pos hq_ex, if_neg h0τ]
      exact hOverlap (Classical.choose hq_ex) u false q ⟨Classical.choose_spec hq_ex, hqu⟩ (-τ) hnτ

  have hCarr_star : ∀ {q : Fin S.n → ℝ}, q ∈ S.carrier → ∃ u : Fin S.n, q ∈ cut2sbDualStar S u := by
    intro q hq
    rw [hDual.1, Set.mem_iUnion] at hq
    exact hq

  
  have hCont_bic : ContinuousOn bic_unwt (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) := by
    let A : Fin S.n × Bool → Set ((Fin S.n → ℝ) × ℝ) := fun idx =>
      if idx.2 then cut2sbDualStar S idx.1 ×ˢ Set.Icc (0 : ℝ) 1
      else cut2sbDualStar S idx.1 ×ˢ Set.Icc (-1 : ℝ) 0
    have hDual1 : S.carrier = ⋃ u : Fin S.n, cut2sbDualStar S u := hDual.1
    have hUnion_A : (⋃ idx : Fin S.n × Bool, A idx) = S.carrier ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨q, τ⟩
      simp only [Set.mem_iUnion, Set.mem_prod, hDual1]
      constructor
      · rintro ⟨⟨u, b⟩, hmem⟩
        cases b
        · simp only [A, Bool.false_eq_true, ↓reduceIte, Set.mem_prod] at hmem
          exact ⟨⟨u, hmem.1⟩, hmem.2.1, le_trans hmem.2.2 zero_le_one⟩
        · simp only [A, ↓reduceIte, Set.mem_prod] at hmem
          exact ⟨⟨u, hmem.1⟩, le_trans (by norm_num) hmem.2.1, hmem.2.2⟩
      · rintro ⟨⟨u, hqu⟩, hτ⟩
        rcases le_total τ 0 with hle0 | hge0
        · exact ⟨(u, false), hqu, hτ.1, hle0⟩
        · exact ⟨(u, true), hqu, hge0, hτ.2⟩
    have hClosed_A : ∀ idx : Fin S.n × Bool, IsClosed (A idx) := by
      rintro ⟨u, b⟩
      have hCl_u : IsClosed (cut2sbDualStar S u) := (hDual.2 u).1.isClosed
      cases b <;> exact hCl_u.prod isClosed_Icc
    have hCont_A : ∀ idx : Fin S.n × Bool, ContinuousOn bic_unwt (A idx) := by
      rintro ⟨u, b⟩
      cases b
      · dsimp only [A]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hCont_neg : ContinuousOn (fun p : (Fin S.n → ℝ) × ℝ => Ψ_cup u false (p.1, -p.2))
            (cut2sbDualStar S u ×ˢ Set.Icc (-1 : ℝ) 0) :=
          (hCup_spec u false).1.comp
            (continuous_fst.prodMk continuous_snd.neg).continuousOn
            (fun p hp => ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩)
        exact hCont_neg.congr (fun p hp => hCellNeg u p.1 hp.1 p.2 hp.2)
      · dsimp only [A]
        simp only [↓reduceIte]
        exact (hCup_spec u true).1.congr (fun p hp => hCellPos u p.1 hp.1 p.2 hp.2)
    rw [← hUnion_A]
    exact (locallyFinite_of_finite A).continuousOn_iUnion hClosed_A hCont_A

  
  have hPts_bic : ∀ q ∈ S.carrier, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      (∑ v ∈ V_S, bic_unwt (q, τ) v) = 1 - |τ| / 2 ∧
      (τ = 0 → bic_unwt (q, τ) = pbtcPushLinear ι_S q) ∧
      (τ < 0 → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_S).Nonempty ∧
        (∀ y ∈ zhTetFinset t \ V_S, h_ext y < c₁) ∧
        bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
      (0 < τ → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_S).Nonempty ∧
        (∀ y ∈ zhTetFinset t \ V_S, c₁ < h_ext y) ∧
        bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) := by
    intro q hq τ hτ
    obtain ⟨u, hqu⟩ := hCarr_star hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_or_gt 0 τ with hge0 | hlt0
      · rw [hCellPos u q hqu τ ⟨hge0, hτ.2⟩,
          ((hCup_spec u true).2.2.2.2 q hqu τ ⟨hge0, hτ.2⟩).1, abs_of_nonneg hge0]
      · have hnτ : -τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hτ.1]⟩
        rw [hCellNeg u q hqu τ ⟨hτ.1, le_of_lt hlt0⟩,
          ((hCup_spec u false).2.2.2.2 q hqu (-τ) hnτ).1, abs_of_neg hlt0]
    · rintro rfl
      rw [hCellPos u q hqu 0 ⟨le_rfl, zero_le_one⟩, (hCup_spec u true).2.2.1 q hqu]
    · intro hlt0
      have hnτ : -τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hτ.1]⟩
      have hmem_cup : Ψ_cup u false (q, -τ) ∈
          cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) false :=
        (hCup_spec u false).2.1.mapsTo ⟨hqu, hnτ⟩
      rw [hCellNeg u q hqu τ ⟨hτ.1, le_of_lt hlt0⟩]
      obtain ⟨t, ht_mem, hu_t, hlt_t, hz_simp, _, _⟩ := hmem_cup
      exact ⟨t, ht_mem, ⟨ι_S u, Finset.mem_inter.mpr ⟨hu_t, hMem_VS u⟩⟩, hlt_t, hz_simp⟩
    · intro hgt0
      have hτ_pos : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hgt0, hτ.2⟩
      have hmem_cup : Ψ_cup u true (q, τ) ∈
          cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) true :=
        (hCup_spec u true).2.1.mapsTo ⟨hqu, hτ_pos⟩
      rw [hCellPos u q hqu τ hτ_pos]
      obtain ⟨t, ht_mem, hu_t, hgt_t, hz_simp, _, _⟩ := hmem_cup
      exact ⟨t, ht_mem, ⟨ι_S u, Finset.mem_inter.mpr ⟨hu_t, hMem_VS u⟩⟩, hgt_t, hz_simp⟩

  
  have hInj_bic : Set.InjOn bic_unwt (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨q₁, τ₁⟩ ⟨hq₁, hτ₁⟩ ⟨q₂, τ₂⟩ ⟨hq₂, hτ₂⟩ hEq
    have hsum₁ := (hPts_bic q₁ hq₁ τ₁ hτ₁).1
    have hsum₂ := (hPts_bic q₂ hq₂ τ₂ hτ₂).1
    rw [hEq] at hsum₁
    have habs_eq : |τ₁| = |τ₂| := by linarith
    by_cases hτ₁0 : τ₁ = 0
    · have hτ₂0 : τ₂ = 0 := abs_eq_zero.mp (by rw [← habs_eq, hτ₁0, abs_zero])
      subst hτ₁0; subst hτ₂0
      rw [(hPts_bic q₁ hq₁ 0 ⟨by norm_num, by norm_num⟩).2.1 rfl,
          (hPts_bic q₂ hq₂ 0 ⟨by norm_num, by norm_num⟩).2.1 rfl] at hEq
      have hq_eq : q₁ = q₂ := by
        ext i
        have hi := congrFun hEq (ι_S i)
        rwa [hPush_apply, hPush_apply] at hi
      rw [hq_eq]
    · have habs_pos : 0 < |τ₁| := abs_pos.mpr hτ₁0
      have hτ₂0 : τ₂ ≠ 0 := fun h => by rw [h, abs_zero] at habs_eq; linarith
      have hNoOppSign : ∀ {z : Fin M₂_ext.n → ℝ},
          (∑ v ∈ V_S, z v) = 1 - |τ₁| / 2 →
          ¬ ((∃ t_neg ∈ M₂_ext.tets, (∀ y ∈ zhTetFinset t_neg \ V_S, h_ext y < c₁) ∧
                z ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_neg)) ∧
             (∃ t_pos ∈ M₂_ext.tets, (∀ y ∈ zhTetFinset t_pos \ V_S, c₁ < h_ext y) ∧
                z ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_pos))) := by
        rintro z hsum_z ⟨⟨t_neg, _, hlt_neg, hz_neg⟩, ⟨t_pos, _, hgt_pos, hz_pos⟩⟩
        have hsdiff := Finset.sum_sdiff (Finset.subset_univ V_S) (f := z)
        rw [hz_neg.2.1, hsum_z] at hsdiff
        have hsum_off_pos : 0 < ∑ w ∈ Finset.univ \ V_S, z w := by linarith
        have hex_off : ∃ w₀ ∈ Finset.univ \ V_S, 0 < z w₀ := by
          by_contra hall_le
          push_neg at hall_le
          have hle0 : ∑ w ∈ Finset.univ \ V_S, z w ≤ 0 := Finset.sum_nonpos hall_le
          linarith
        obtain ⟨w₀, hw₀_sdiff, hw₀_pos⟩ := hex_off
        have hw₀_not_VS : w₀ ∉ V_S := (Finset.mem_sdiff.mp hw₀_sdiff).2
        have hw₀_tneg : w₀ ∈ zhTetFinset t_neg := by
          by_contra hnot; linarith [hz_neg.2.2 w₀ hnot]
        have hw₀_tpos : w₀ ∈ zhTetFinset t_pos := by
          by_contra hnot; linarith [hz_pos.2.2 w₀ hnot]
        have h1 := hlt_neg w₀ (Finset.mem_sdiff.mpr ⟨hw₀_tneg, hw₀_not_VS⟩)
        have h2 := hgt_pos w₀ (Finset.mem_sdiff.mpr ⟨hw₀_tpos, hw₀_not_VS⟩)
        linarith

      have hτ_eq : τ₁ = τ₂ := by
        rcases lt_or_gt_of_ne hτ₁0 with h1_neg | h1_pos <;>
          rcases lt_or_gt_of_ne hτ₂0 with h2_neg | h2_pos
        · rw [abs_of_neg h1_neg, abs_of_neg h2_neg] at habs_eq; linarith
        · exfalso
          obtain ⟨t_neg, ht_neg, _, hlt_neg, hz_neg⟩ := (hPts_bic q₁ hq₁ τ₁ hτ₁).2.2.1 h1_neg
          obtain ⟨t_pos, ht_pos, _, hgt_pos, hz_pos⟩ := (hPts_bic q₂ hq₂ τ₂ hτ₂).2.2.2 h2_pos
          rw [hEq] at hz_neg
          exact hNoOppSign hsum₁ ⟨⟨t_neg, ht_neg, hlt_neg, hz_neg⟩, ⟨t_pos, ht_pos, hgt_pos, hz_pos⟩⟩
        · exfalso
          obtain ⟨t_pos, ht_pos, _, hgt_pos, hz_pos⟩ := (hPts_bic q₁ hq₁ τ₁ hτ₁).2.2.2 h1_pos
          obtain ⟨t_neg, ht_neg, _, hlt_neg, hz_neg⟩ := (hPts_bic q₂ hq₂ τ₂ hτ₂).2.2.1 h2_neg
          rw [hEq] at hz_pos
          exact hNoOppSign hsum₁ ⟨⟨t_neg, ht_neg, hlt_neg, hz_neg⟩, ⟨t_pos, ht_pos, hgt_pos, hz_pos⟩⟩
        · rw [abs_of_pos h1_pos, abs_of_pos h2_pos] at habs_eq; exact habs_eq
      subst hτ_eq

      obtain ⟨u₁, hqu₁⟩ := hCarr_star hq₁
      obtain ⟨u₂, hqu₂⟩ := hCarr_star hq₂
      let b : Bool := decide (0 < τ₁)
      let s : ℝ := |τ₁|
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨abs_nonneg τ₁, abs_le.mpr ⟨hτ₁.1, hτ₁.2⟩⟩
      have hbic_eq_cup : ∀ (u : Fin S.n) {q : Fin S.n → ℝ}, q ∈ cut2sbDualStar S u →
          bic_unwt (q, τ₁) = Ψ_cup u b (q, s) := by
        intro u q hqu
        rcases lt_or_gt_of_ne hτ₁0 with hneg | hpos
        · have hb_f : b = false := decide_eq_false (not_lt_of_gt hneg)
          have hs_n : s = -τ₁ := abs_of_neg hneg
          rw [hb_f, hs_n]
          exact hCellNeg u q hqu τ₁ ⟨hτ₁.1, le_of_lt hneg⟩
        · have hb_t : b = true := decide_eq_true hpos
          have hs_p : s = τ₁ := abs_of_pos hpos
          rw [hb_t, hs_p]
          exact hCellPos u q hqu τ₁ ⟨le_of_lt hpos, hτ₁.2⟩
      rw [hbic_eq_cup u₁ hqu₁, hbic_eq_cup u₂ hqu₂] at hEq
      obtain ⟨_, _, _, _, _, _, hdom₁⟩ :=
        (hCup_spec u₁ b).2.1.mapsTo (x := (q₁, s)) ⟨hqu₁, hs_mem⟩
      obtain ⟨_, _, _, _, _, _, hdom₂⟩ :=
        (hCup_spec u₂ b).2.1.mapsTo (x := (q₂, s)) ⟨hqu₂, hs_mem⟩
      have hle_21 : Ψ_cup u₁ b (q₁, s) (ι_S u₂) ≤ Ψ_cup u₁ b (q₁, s) (ι_S u₁) :=
        hdom₁ (ι_S u₂) (hMem_VS u₂)
      have hle_12 : Ψ_cup u₂ b (q₂, s) (ι_S u₁) ≤ Ψ_cup u₂ b (q₂, s) (ι_S u₂) :=
        hdom₂ (ι_S u₁) (hMem_VS u₁)
      rw [← hEq] at hle_12
      have htie_eq : Ψ_cup u₁ b (q₁, s) (ι_S u₂) = Ψ_cup u₁ b (q₁, s) (ι_S u₁) :=
        le_antisymm hle_21 hle_12
      have hq₁_in_u₂ : q₁ ∈ cut2sbDualStar S u₂ :=
        ((hCup_spec u₁ b).2.2.2.2 q₁ hqu₁ s hs_mem).2 u₂ htie_eq
      have hover : Ψ_cup u₂ b (q₁, s) = Ψ_cup u₂ b (q₂, s) := by
        rw [← hOverlap u₁ u₂ b q₁ ⟨hqu₁, hq₁_in_u₂⟩ s hs_mem, hEq]
      have hpair_eq :=
        (hCup_spec u₂ b).2.1.injOn (x₁ := (q₁, s)) (x₂ := (q₂, s))
          ⟨hq₁_in_u₂, hs_mem⟩ ⟨hqu₂, hs_mem⟩ hover
      rw [(Prod.mk.inj hpair_eq).1]

  
  have hImg_bic : bic_unwt '' (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) =
      {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ 1 / 2 ≤ ∑ v ∈ V_S, z v} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨q, τ⟩, ⟨hq, hτ⟩, rfl⟩
      obtain ⟨u, hqu⟩ := hCarr_star hq
      rcases le_or_gt 0 τ with hge0 | hlt0
      · rw [hCellPos u q hqu τ ⟨hge0, hτ.2⟩]
        obtain ⟨t, ht_mem, _, _, hz_simp, hsum_ge, _⟩ :=
          (hCup_spec u true).2.1.mapsTo (x := (q, τ)) ⟨hqu, hge0, hτ.2⟩
        exact ⟨⟨t, ht_mem, hz_simp⟩, hsum_ge⟩
      · have hnτ : -τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hτ.1]⟩
        rw [hCellNeg u q hqu τ ⟨hτ.1, le_of_lt hlt0⟩]
        obtain ⟨t, ht_mem, _, _, hz_simp, hsum_ge, _⟩ :=
          (hCup_spec u false).2.1.mapsTo (x := (q, -τ)) ⟨hqu, hnτ⟩
        exact ⟨⟨t, ht_mem, hz_simp⟩, hsum_ge⟩
    · rintro z ⟨⟨t, ht_mem, hz_simp⟩, hsum_ge⟩
      have hex_VS : ∃ v₀ ∈ V_S, 0 < z v₀ := by
        by_contra hall_le
        push_neg at hall_le
        have hle0 : ∑ v ∈ V_S, z v ≤ 0 := Finset.sum_nonpos hall_le
        linarith
      obtain ⟨v₀, hv₀_VS, hv₀_pos⟩ := hex_VS
      have hv₀_t : v₀ ∈ zhTetFinset t := by
        by_contra hnot; linarith [hz_simp.2.2 v₀ hnot]
      have ht_inter : (zhTetFinset t ∩ V_S).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_VS⟩⟩
      have hUniv_ne : (Finset.univ : Finset (Fin S.n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨u, _, hu_max⟩ :=
        Finset.exists_max_image Finset.univ (fun u' : Fin S.n => z (ι_S u')) hUniv_ne
      have hdom_u : ∀ v ∈ V_S, z v ≤ z (ι_S u) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u', _, rfl⟩
        exact hu_max u' (Finset.mem_univ u')
      have hu_t : ι_S u ∈ zhTetFinset t := by
        have hpos_u : 0 < z (ι_S u) := lt_of_lt_of_le hv₀_pos (hdom_u v₀ hv₀_VS)
        by_contra hnot; linarith [hz_simp.2.2 (ι_S u) hnot]
      rcases hTetDichot t ht_mem ht_inter with hlt_t | hgt_t
      · have hz_cup : z ∈ cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) false :=
          ⟨t, ht_mem, hu_t, hlt_t, hz_simp, hsum_ge, hdom_u⟩
        obtain ⟨⟨q, s⟩, ⟨hqu, hs_mem⟩, hΨ_eq⟩ := (hCup_spec u false).2.1.surjOn hz_cup
        refine ⟨(q, -s), ⟨hqu.1, by linarith [hs_mem.2], by linarith [hs_mem.1]⟩, ?_⟩
        rw [hCellNeg u q hqu (-s) ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩,
          neg_neg, hΨ_eq]
      · have hz_cup : z ∈ cut2sbLocalHalfCupSet M₂_ext c₁ h_ext V_S (ι_S u) true :=
          ⟨t, ht_mem, hu_t, hgt_t, hz_simp, hsum_ge, hdom_u⟩
        obtain ⟨⟨q, s⟩, ⟨hqu, hs_mem⟩, hΨ_eq⟩ := (hCup_spec u true).2.1.surjOn hz_cup
        refine ⟨(q, s), ⟨hqu.1, by linarith [hs_mem.1], hs_mem.2⟩, ?_⟩
        rw [hCellPos u q hqu s hs_mem, hΨ_eq]

  exact ⟨bic_unwt, hCont_bic, hInj_bic, hImg_bic, hPts_bic⟩


theorem cut2sb_weighted_rescaling_theta_mu : ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n)
      (j : Fin m_sph),
      0 < δ →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      let V_j : Finset (Fin M₂_ext.n) := Finset.univ.image (ι_sph₂ j)
      let Θ := cut2sbThetaMu c₁ δ h_ext V_j
      let Θ_inv := cut2sbThetaMuInv c₁ δ h_ext V_j
      ContinuousOn Θ M₂_ext.carrier ∧
      ContinuousOn Θ_inv M₂_ext.carrier ∧
      Set.MapsTo Θ M₂_ext.carrier M₂_ext.carrier ∧
      Set.MapsTo Θ_inv M₂_ext.carrier M₂_ext.carrier ∧
      (∀ z ∈ M₂_ext.carrier, Θ_inv (Θ z) = z) ∧
      (∀ zt ∈ M₂_ext.carrier, Θ (Θ_inv zt) = zt) ∧
      (∀ t ∈ M₂_ext.tets, ∀ zt ∈ M₂_ext.carrier,
        zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) ↔
          Θ_inv zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
      (∀ q ∈ (S_sph j).carrier,
        Θ_inv (pbtcPushLinear (ι_sph₂ j) q) = pbtcPushLinear (ι_sph₂ j) q ∧
        ψ_ext (pbtcPushLinear (ι_sph₂ j) q) = QuotientAddGroup.mk c₁) ∧
      (∀ zt ∈ M₂_ext.carrier, 1 / 2 ≤ (∑ v ∈ V_j, zt v) →
        (∃ v ∈ V_j, 0 < Θ_inv zt v) ∧
        Θ_inv zt ∈ M₂_ext.carrier \ M₂_ext.bdryCarrier ∧
        ι₂_ext (Θ_inv zt) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
      (∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_j).Nonempty →
        ∀ zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t),
          (∑ v ∈ V_j, zt v) = 1 / 2 →
          ((∀ y ∈ zhTetFinset t \ V_j, h_ext y < c₁) →
            ψ_ext (Θ_inv zt) = QuotientAddGroup.mk (c₁ - δ)) ∧
          ((∀ y ∈ zhTetFinset t \ V_j, c₁ < h_ext y) →
            ψ_ext (Θ_inv zt) = QuotientAddGroup.mk (c₁ + δ))) ∧
      IsCompact {z ∈ M₂_ext.carrier | (∑ v ∈ V_j, Θ z v) ≤ 1 / 2} :=
by
  intro W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j hδ hSph V_j Θ Θ_inv
  let μ : Fin M₂_ext.n → ℝ := cut2sbWeight c₁ δ h_ext V_j
  have hμ_on : ∀ i ∈ V_j, μ i = 1 := by
    intro i hi
    dsimp only [μ, cut2sbWeight]
    split_ifs
    rfl
  have hμ_off : ∀ i : Fin M₂_ext.n, i ∉ V_j → μ i = max 1 (|h_ext i - c₁| / δ - 1) := by
    intro i hi
    dsimp only [μ, cut2sbWeight]
    split_ifs
    rfl
  have hμ_ge_one : ∀ i : Fin M₂_ext.n, 1 ≤ μ i := by
    intro i
    dsimp only [μ, cut2sbWeight]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hμ_pos : ∀ i : Fin M₂_ext.n, 0 < μ i :=
    fun i => lt_of_lt_of_le zero_lt_one (hμ_ge_one i)
  have hμ_inv_pos : ∀ i : Fin M₂_ext.n, 0 < (μ i)⁻¹ :=
    fun i => inv_pos.mpr (hμ_pos i)
  let R : (Fin M₂_ext.n → ℝ) → (Fin M₂_ext.n → ℝ) → (Fin M₂_ext.n → ℝ) :=
    fun w z i => (w i * z i) / (∑ k : Fin M₂_ext.n, w k * z k)
  have hΘ_eq : Θ = R μ := rfl
  have hΘ_inv_eq : Θ_inv = R (fun i => (μ i)⁻¹) := rfl
  have hR_denom_pos : ∀ (w : Fin M₂_ext.n → ℝ), (∀ i, 0 < w i) →
      ∀ (s : Finset (Fin M₂_ext.n)) (z : Fin M₂_ext.n → ℝ),
        z ∈ zhSimplexCarrier M₂_ext.n s →
        0 < ∑ k : Fin M₂_ext.n, w k * z k := by
    intro w hw s z hz
    have hsum_ne : (∑ i ∈ (Finset.univ : Finset (Fin M₂_ext.n)), z i) ≠ 0 := by
      rw [hz.2.1]
      exact one_ne_zero
    obtain ⟨i₀, hi₀_univ, hzi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hzi₀_pos : 0 < z i₀ := lt_of_le_of_ne (hz.1 i₀) (Ne.symm hzi₀_ne)
    have hterm_pos : 0 < w i₀ * z i₀ := mul_pos (hw i₀) hzi₀_pos
    have hterm_le : w i₀ * z i₀ ≤ ∑ k : Fin M₂_ext.n, w k * z k :=
      Finset.single_le_sum (fun k _ => mul_nonneg (le_of_lt (hw k)) (hz.1 k)) hi₀_univ
    exact lt_of_lt_of_le hterm_pos hterm_le
  have hR_simp : ∀ (w : Fin M₂_ext.n → ℝ), (∀ i, 0 < w i) →
      ∀ (s : Finset (Fin M₂_ext.n)) (z : Fin M₂_ext.n → ℝ),
        z ∈ zhSimplexCarrier M₂_ext.n s →
        R w z ∈ zhSimplexCarrier M₂_ext.n s := by
    intro w hw s z hz
    have hD : 0 < ∑ k : Fin M₂_ext.n, w k * z k := hR_denom_pos w hw s z hz
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact div_nonneg (mul_nonneg (le_of_lt (hw i)) (hz.1 i)) (le_of_lt hD)
    · dsimp only [R]
      rw [← Finset.sum_div, div_self (ne_of_gt hD)]
    · intro i hi
      dsimp only [R]
      rw [hz.2.2 i hi, mul_zero, zero_div]
  have hR_carr_denom : ∀ (w : Fin M₂_ext.n → ℝ), (∀ i, 0 < w i) →
      ∀ z ∈ M₂_ext.carrier, 0 < ∑ k : Fin M₂_ext.n, w k * z k := by
    rintro w hw z ⟨t, _, hz⟩
    exact hR_denom_pos w hw (zhTetFinset t) z hz
  have hR_maps : ∀ (w : Fin M₂_ext.n → ℝ), (∀ i, 0 < w i) →
      Set.MapsTo (R w) M₂_ext.carrier M₂_ext.carrier := by
    rintro w hw z ⟨t, ht, hz⟩
    exact ⟨t, ht, hR_simp w hw (zhTetFinset t) z hz⟩
  have hR_cont : ∀ (w : Fin M₂_ext.n → ℝ), (∀ i, 0 < w i) →
      ContinuousOn (R w) M₂_ext.carrier := by
    intro w hw
    rw [continuousOn_pi]
    intro i
    have h_num : ContinuousOn (fun z : Fin M₂_ext.n → ℝ => w i * z i) M₂_ext.carrier :=
      (continuous_const.mul (continuous_apply i)).continuousOn
    have h_den : ContinuousOn
        (fun z : Fin M₂_ext.n → ℝ => ∑ k : Fin M₂_ext.n, w k * z k) M₂_ext.carrier :=
      (continuous_finsetSum Finset.univ fun k _ =>
        continuous_const.mul (continuous_apply k)).continuousOn
    exact h_num.div h_den (fun z hz => ne_of_gt (hR_carr_denom w hw z hz))
  have hR_inv : ∀ (w₁ w₂ : Fin M₂_ext.n → ℝ),
      (∀ i, 0 < w₁ i) → (∀ i, w₂ i * w₁ i = 1) →
      ∀ z ∈ M₂_ext.carrier, R w₂ (R w₁ z) = z := by
    intro w₁ w₂ hw₁ hprod z hz_carr
    rcases hz_carr with ⟨t, _, hz⟩
    have hD₁ : 0 < ∑ k : Fin M₂_ext.n, w₁ k * z k := hR_denom_pos w₁ hw₁ (zhTetFinset t) z hz
    have hD₁_ne : (∑ k : Fin M₂_ext.n, w₁ k * z k) ≠ 0 := ne_of_gt hD₁
    have hterm : ∀ k : Fin M₂_ext.n,
        w₂ k * R w₁ z k = z k / (∑ m : Fin M₂_ext.n, w₁ m * z m) := by
      intro k
      dsimp only [R]
      rw [← mul_div_assoc, ← mul_assoc, hprod k, one_mul]
    have hD₂ : (∑ k : Fin M₂_ext.n, w₂ k * R w₁ z k) =
        1 / (∑ m : Fin M₂_ext.n, w₁ m * z m) := by
      calc ∑ k : Fin M₂_ext.n, w₂ k * R w₁ z k
          = ∑ k : Fin M₂_ext.n, z k / (∑ m : Fin M₂_ext.n, w₁ m * z m) :=
            Finset.sum_congr rfl (fun k _ => hterm k)
        _ = (∑ k : Fin M₂_ext.n, z k) / (∑ m : Fin M₂_ext.n, w₁ m * z m) := by
            rw [← Finset.sum_div]
        _ = 1 / (∑ m : Fin M₂_ext.n, w₁ m * z m) := by rw [hz.2.1]
    ext i
    change (w₂ i * R w₁ z i) / (∑ k : Fin M₂_ext.n, w₂ k * R w₁ z k) = z i
    rw [hterm i, hD₂]
    field_simp [hD₁_ne]
  have hCont_Θ : ContinuousOn Θ M₂_ext.carrier := by
    rw [hΘ_eq]
    exact hR_cont μ hμ_pos
  have hCont_Θ_inv : ContinuousOn Θ_inv M₂_ext.carrier := by
    rw [hΘ_inv_eq]
    exact hR_cont (fun i => (μ i)⁻¹) hμ_inv_pos
  have hMaps_Θ : Set.MapsTo Θ M₂_ext.carrier M₂_ext.carrier := by
    rw [hΘ_eq]
    exact hR_maps μ hμ_pos
  have hMaps_Θ_inv : Set.MapsTo Θ_inv M₂_ext.carrier M₂_ext.carrier := by
    rw [hΘ_inv_eq]
    exact hR_maps (fun i => (μ i)⁻¹) hμ_inv_pos
  have hLeft_inv : ∀ z ∈ M₂_ext.carrier, Θ_inv (Θ z) = z := by
    intro z hz
    rw [hΘ_eq, hΘ_inv_eq]
    exact hR_inv μ (fun i => (μ i)⁻¹) hμ_pos (fun i => inv_mul_cancel₀ (ne_of_gt (hμ_pos i))) z hz
  have hRight_inv : ∀ zt ∈ M₂_ext.carrier, Θ (Θ_inv zt) = zt := by
    intro zt hzt
    rw [hΘ_eq, hΘ_inv_eq]
    exact hR_inv (fun i => (μ i)⁻¹) μ hμ_inv_pos
      (fun i => mul_inv_cancel₀ (ne_of_gt (hμ_pos i))) zt hzt
  have hTet_iff : ∀ t ∈ M₂_ext.tets, ∀ zt ∈ M₂_ext.carrier,
      zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) ↔
        Θ_inv zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
    intro t _ zt hzt_carr
    constructor
    · intro hzt_tet
      rw [hΘ_inv_eq]
      exact hR_simp (fun i => (μ i)⁻¹) hμ_inv_pos (zhTetFinset t) zt hzt_tet
    · intro hinv_tet
      have h_app : Θ (Θ_inv zt) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
        rw [hΘ_eq]
        exact hR_simp μ hμ_pos (zhTetFinset t) (Θ_inv zt) hinv_tet
      rwa [hRight_inv zt hzt_carr] at h_app
  have hSph_j := hSph.1 j
  have hPush_spec : ∀ q ∈ (S_sph j).carrier,
      Θ_inv (pbtcPushLinear (ι_sph₂ j) q) = pbtcPushLinear (ι_sph₂ j) q ∧
      ψ_ext (pbtcPushLinear (ι_sph₂ j) q) = QuotientAddGroup.mk c₁ := by
    rintro q ⟨f, hf, hq⟩
    let w := pbtcPushLinear (ι_sph₂ j) q
    let g : Finset (Fin M₂_ext.n) := (pbtcTriFinset f).image (ι_sph₂ j)
    have hg_sub_V : g ⊆ V_j :=
      Finset.image_subset_image (Finset.subset_univ _)
    have hw_apply : ∀ k : Fin M₂_ext.n,
        w k = ∑ a : Fin (S_sph j).n, q a * (Pi.single (ι_sph₂ j a) (1 : ℝ) : Fin M₂_ext.n → ℝ) k := by
      intro k
      simp only [w, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    have hw_simp : w ∈ zhSimplexCarrier M₂_ext.n g := by
      refine ⟨?_, ?_, ?_⟩
      · intro k
        rw [hw_apply k]
        refine Finset.sum_nonneg fun a _ => mul_nonneg (hq.1 a) ?_
        by_cases hka : k = ι_sph₂ j a <;> simp [hka]
      · simp_rw [hw_apply]
        rw [Finset.sum_comm]
        have h_inner : ∀ a : Fin (S_sph j).n,
            (∑ k : Fin M₂_ext.n, q a * (Pi.single (ι_sph₂ j a) (1 : ℝ) : Fin M₂_ext.n → ℝ) k) = q a := by
          intro a
          rw [Finset.sum_eq_single (ι_sph₂ j a)]
          · simp
          · intro k _ hk
            rw [Pi.single_eq_of_ne hk, mul_zero]
          · intro ha_abs
            exact False.elim (ha_abs (Finset.mem_univ _))
        simp_rw [h_inner]
        exact hq.2.1
      · intro k hk_not_g
        rw [hw_apply k]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a ∈ pbtcTriFinset f
        · have hmem_g : ι_sph₂ j a ∈ g := Finset.mem_image_of_mem (ι_sph₂ j) ha
          have hk_ne : k ≠ ι_sph₂ j a := fun hEq => hk_not_g (hEq ▸ hmem_g)
          rw [Pi.single_eq_of_ne hk_ne, mul_zero]
        · rw [hq.2.2 a ha, zero_mul]
    have hw_wt : ∀ k : Fin M₂_ext.n, (μ k)⁻¹ * w k = w k := by
      intro k
      by_cases hk : k ∈ V_j
      · rw [hμ_on k hk, inv_one, one_mul]
      · have hk_not_g : k ∉ g := fun hg => hk (hg_sub_V hg)
        rw [hw_simp.2.2 k hk_not_g, mul_zero]
    have hFix : Θ_inv w = w := by
      ext i
      rw [hΘ_inv_eq]
      dsimp only [R]
      have hden : (∑ k : Fin M₂_ext.n, (μ k)⁻¹ * w k) = 1 := by
        calc ∑ k : Fin M₂_ext.n, (μ k)⁻¹ * w k
            = ∑ k : Fin M₂_ext.n, w k := Finset.sum_congr rfl (fun k _ => hw_wt k)
          _ = 1 := hw_simp.2.1
      rw [hw_wt i, hden, div_one]
    obtain ⟨t_pos, ht_pos, hg_sub_tet, _⟩ := (hSph_j.2.2.2.2.2.2.2.1 f hf).2
    have hw_tet : w ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t_pos) :=
      ⟨hw_simp.1, hw_simp.2.1, fun k hk => hw_simp.2.2 k (fun hg => hk (hg_sub_tet hg))⟩
    have hf1_mem : f.1 ∈ pbtcTriFinset f := by simp [pbtcTriFinset]
    have hv₀_g : ι_sph₂ j f.1 ∈ g := Finset.mem_image_of_mem (ι_sph₂ j) hf1_mem
    have hv₀_V : ι_sph₂ j f.1 ∈ V_j := Finset.mem_image_of_mem (ι_sph₂ j) (Finset.mem_univ _)
    have hne_tpos : (zhTetFinset t_pos ∩ V_j).Nonempty :=
      ⟨ι_sph₂ j f.1, Finset.mem_inter.mpr ⟨hg_sub_tet hv₀_g, hv₀_V⟩⟩
    have hψ_w : ψ_ext w = QuotientAddGroup.mk (∑ k : Fin M₂_ext.n, w k * h_ext k) :=
      (hSph_j.2.2.2.2.2.2.2.2 t_pos ht_pos hne_tpos).2.2.2 w hw_tet
    have hsum_c1 : (∑ k : Fin M₂_ext.n, w k * h_ext k) = c₁ := by
      have hterm_c1 : ∀ k : Fin M₂_ext.n, w k * h_ext k = w k * c₁ := by
        intro k
        by_cases hk : k ∈ V_j
        · rw [hSph_j.2.2.2.1 k hk]
        · have hk_not_g : k ∉ g := fun hg => hk (hg_sub_V hg)
          rw [hw_simp.2.2 k hk_not_g, zero_mul, zero_mul]
      calc ∑ k : Fin M₂_ext.n, w k * h_ext k
          = ∑ k : Fin M₂_ext.n, w k * c₁ := Finset.sum_congr rfl (fun k _ => hterm_c1 k)
        _ = (∑ k : Fin M₂_ext.n, w k) * c₁ := by rw [← Finset.sum_mul]
        _ = c₁ := by rw [hw_simp.2.1, one_mul]
    rw [hsum_c1] at hψ_w
    exact ⟨hFix, hψ_w⟩
  have hHalf_int : ∀ zt ∈ M₂_ext.carrier, 1 / 2 ≤ (∑ v ∈ V_j, zt v) →
      (∃ v ∈ V_j, 0 < Θ_inv zt v) ∧
      Θ_inv zt ∈ M₂_ext.carrier \ M₂_ext.bdryCarrier ∧
      ι₂_ext (Θ_inv zt) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ := by
    rintro zt ⟨t, ht, hzt_tet⟩ h_half
    have hD_inv : 0 < ∑ k : Fin M₂_ext.n, (μ k)⁻¹ * zt k :=
      hR_denom_pos (fun i => (μ i)⁻¹) hμ_inv_pos (zhTetFinset t) zt hzt_tet
    have hz_tet : Θ_inv zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
      rw [hΘ_inv_eq]
      exact hR_simp (fun i => (μ i)⁻¹) hμ_inv_pos (zhTetFinset t) zt hzt_tet
    have hsum_pos : 0 < ∑ v ∈ V_j, zt v := by linarith
    obtain ⟨v, hv_Vj, hzt_v_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hzt_v_pos : 0 < zt v := lt_of_le_of_ne (hzt_tet.1 v) (Ne.symm hzt_v_ne)
    have hz_v_pos : 0 < Θ_inv zt v := by
      rw [hΘ_inv_eq]
      exact div_pos (mul_pos (hμ_inv_pos v) hzt_v_pos) hD_inv
    have hv_tet : v ∈ zhTetFinset t := by
      by_contra hv_not
      have hz_zero : Θ_inv zt v = 0 := hz_tet.2.2 v hv_not
      linarith
    have hne : (zhTetFinset t ∩ V_j).Nonempty :=
      ⟨v, Finset.mem_inter.mpr ⟨hv_tet, hv_Vj⟩⟩
    have hz_not_bdry : Θ_inv zt ∉ M₂_ext.bdryCarrier := by
      rintro ⟨f_b, hf_b, hz_fb⟩
      have hv_fb : v ∈ f_b := by
        by_contra hv_not_fb
        have hz_zero : Θ_inv zt v = 0 := hz_fb.2.2 v hv_not_fb
        linarith
      rcases Finset.mem_image.mp hv_Vj with ⟨a, _, rfl⟩
      exact hSph_j.2.2.1 a f_b hf_b hv_fb
    have hDisj_buf := (hSph_j.2.2.2.2.2.2.2.2 t ht hne).1
    have h_not_buf : ι₂_ext (Θ_inv zt) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ :=
      Set.disjoint_left.mp hDisj_buf ⟨Θ_inv zt, hz_tet, rfl⟩
    exact ⟨⟨v, hv_Vj, hz_v_pos⟩, ⟨⟨t, ht, hz_tet⟩, hz_not_bdry⟩, h_not_buf⟩
  have hLid_eval : ∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_j).Nonempty →
      ∀ zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t),
        (∑ v ∈ V_j, zt v) = 1 / 2 →
        ((∀ y ∈ zhTetFinset t \ V_j, h_ext y < c₁) →
          ψ_ext (Θ_inv zt) = QuotientAddGroup.mk (c₁ - δ)) ∧
        ((∀ y ∈ zhTetFinset t \ V_j, c₁ < h_ext y) →
          ψ_ext (Θ_inv zt) = QuotientAddGroup.mk (c₁ + δ)) := by
    intro t ht hne zt hzt_tet h_eq_half
    let z := Θ_inv zt
    let D_inv : ℝ := ∑ k : Fin M₂_ext.n, (μ k)⁻¹ * zt k
    have hD_inv : 0 < D_inv :=
      hR_denom_pos (fun i => (μ i)⁻¹) hμ_inv_pos (zhTetFinset t) zt hzt_tet
    have hD_inv_ne : D_inv ≠ 0 := ne_of_gt hD_inv
    have hz_tet : z ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
      dsimp only [z]
      rw [hΘ_inv_eq]
      exact hR_simp (fun i => (μ i)⁻¹) hμ_inv_pos (zhTetFinset t) zt hzt_tet
    have hTet_props := hSph_j.2.2.2.2.2.2.2.2 t ht hne
    have hGap : ∀ y ∈ zhTetFinset t \ V_j, 3 * δ ≤ |h_ext y - c₁| := hTet_props.2.1
    have hψ_z : ψ_ext z = QuotientAddGroup.mk (∑ k : Fin M₂_ext.n, z k * h_ext k) :=
      hTet_props.2.2.2 z hz_tet
    have hAbs_eq : ∀ y ∈ zhTetFinset t \ V_j, |h_ext y - c₁| = δ * (μ y + 1) := by
      intro y hy
      have hy_not_V : y ∉ V_j := (Finset.mem_sdiff.mp hy).2
      have h_three_le : 3 ≤ |h_ext y - c₁| / δ := (le_div_iff₀ hδ).mpr (hGap y hy)
      have h_one_le : 1 ≤ |h_ext y - c₁| / δ - 1 := by linarith
      have hμ_y : μ y = |h_ext y - c₁| / δ - 1 := by
        rw [hμ_off y hy_not_V, max_eq_right h_one_le]
      have hμ_add : μ y + 1 = |h_ext y - c₁| / δ := by linarith
      calc |h_ext y - c₁|
          = δ * (|h_ext y - c₁| / δ) := (mul_div_cancel₀ _ (ne_of_gt hδ)).symm
        _ = δ * (μ y + 1) := by rw [← hμ_add]
    have hSum_compl_zt : (∑ k ∈ V_jᶜ, zt k) = 1 / 2 := by
      have hsplit := Finset.sum_add_sum_compl V_j zt
      rw [hzt_tet.2.1, h_eq_half] at hsplit
      linarith
    have hSum_compl_wt : (∑ k ∈ V_jᶜ, (μ k)⁻¹ * zt k) = D_inv - 1 / 2 := by
      have hsplit := Finset.sum_add_sum_compl V_j (fun k => (μ k)⁻¹ * zt k)
      have hon_V : (∑ v ∈ V_j, (μ v)⁻¹ * zt v) = 1 / 2 := by
        calc ∑ v ∈ V_j, (μ v)⁻¹ * zt v
            = ∑ v ∈ V_j, zt v := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [hμ_on v hv, inv_one, one_mul]
          _ = 1 / 2 := h_eq_half
      change (∑ v ∈ V_j, (μ v)⁻¹ * zt v) + (∑ k ∈ V_jᶜ, (μ k)⁻¹ * zt k) = D_inv at hsplit
      linarith
    have hEvalSign : ∀ ε : ℝ,
        (∀ y ∈ zhTetFinset t \ V_j, h_ext y - c₁ = ε * |h_ext y - c₁|) →
        (∑ k : Fin M₂_ext.n, z k * h_ext k) = c₁ + ε * δ := by
      intro ε hSign
      have h_on_V : (∑ v ∈ V_j, z v * (h_ext v - c₁)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hSph_j.2.2.2.1 v hv, sub_self, mul_zero]
      have h_term_compl : ∀ k ∈ V_jᶜ,
          z k * (h_ext k - c₁) = (ε * δ * (zt k + (μ k)⁻¹ * zt k)) / D_inv := by
        intro k hk_compl
        have hk_not_V : k ∉ V_j := Finset.mem_compl.mp hk_compl
        by_cases hk_t : k ∈ zhTetFinset t
        · have hk_sdiff : k ∈ zhTetFinset t \ V_j := Finset.mem_sdiff.mpr ⟨hk_t, hk_not_V⟩
          have h_diff : h_ext k - c₁ = ε * (δ * (μ k + 1)) := by
            rw [hSign k hk_sdiff, hAbs_eq k hk_sdiff]
          have hz_def : z k = ((μ k)⁻¹ * zt k) / D_inv := rfl
          have hμk_ne : μ k ≠ 0 := ne_of_gt (hμ_pos k)
          rw [hz_def, h_diff]
          field_simp [hμk_ne, hD_inv_ne]
        · rw [hz_tet.2.2 k hk_t, hzt_tet.2.2 k hk_t]
          simp
      have h_on_compl : (∑ k ∈ V_jᶜ, z k * (h_ext k - c₁)) = ε * δ := by
        calc ∑ k ∈ V_jᶜ, z k * (h_ext k - c₁)
            = ∑ k ∈ V_jᶜ, (ε * δ * (zt k + (μ k)⁻¹ * zt k)) / D_inv :=
              Finset.sum_congr rfl h_term_compl
          _ = (∑ k ∈ V_jᶜ, ε * δ * (zt k + (μ k)⁻¹ * zt k)) / D_inv := by
              rw [← Finset.sum_div]
          _ = (ε * δ * ((∑ k ∈ V_jᶜ, zt k) + (∑ k ∈ V_jᶜ, (μ k)⁻¹ * zt k))) / D_inv := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = (ε * δ * D_inv) / D_inv := by
              rw [hSum_compl_zt, hSum_compl_wt]
              ring_nf
          _ = ε * δ := mul_div_cancel_right₀ (ε * δ) hD_inv_ne
      have h_shift_sum : (∑ k : Fin M₂_ext.n, z k * (h_ext k - c₁)) = ε * δ := by
        rw [← Finset.sum_add_sum_compl V_j (fun k => z k * (h_ext k - c₁)),
          h_on_V, h_on_compl, zero_add]
      calc ∑ k : Fin M₂_ext.n, z k * h_ext k
          = ∑ k : Fin M₂_ext.n, (z k * c₁ + z k * (h_ext k - c₁)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin M₂_ext.n, z k) * c₁ + ∑ k : Fin M₂_ext.n, z k * (h_ext k - c₁) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = c₁ + ε * δ := by rw [hz_tet.2.1, one_mul, h_shift_sum]
    constructor
    · intro hLt
      have hsum : (∑ k : Fin M₂_ext.n, z k * h_ext k) = c₁ - δ := by
        have h1 := hEvalSign (-1) (fun y hy => by
          rw [abs_of_neg (sub_neg.mpr (hLt y hy))]
          ring)
        linarith
      dsimp only [z] at hψ_z hsum
      rw [hψ_z, hsum]
    · intro hGt
      have hsum : (∑ k : Fin M₂_ext.n, z k * h_ext k) = c₁ + δ := by
        have h1 := hEvalSign 1 (fun y hy => by
          rw [abs_of_pos (sub_pos.mpr (hGt y hy)), one_mul])
        linarith
      dsimp only [z] at hψ_z hsum
      rw [hψ_z, hsum]
  have hComp_sub : IsCompact {z ∈ M₂_ext.carrier | (∑ v ∈ V_j, Θ z v) ≤ 1 / 2} := by
    have hComp_simp : ∀ s : Finset (Fin M₂_ext.n), IsCompact (zhSimplexCarrier M₂_ext.n s) := by
      intro s
      let K_box : Set (Fin M₂_ext.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M₂_ext.n s) := by
        have hEq : zhSimplexCarrier M₂_ext.n s =
            ((⋂ i : Fin M₂_ext.n, {w : Fin M₂_ext.n → ℝ | 0 ≤ w i}) ∩
             {w : Fin M₂_ext.n → ℝ | (∑ i : Fin M₂_ext.n, w i) = 1}) ∩
            (⋂ i : Fin M₂_ext.n, if i ∈ s then Set.univ else {w : Fin M₂_ext.n → ℝ | w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h1, h2⟩, fun i => ?_⟩
            by_cases hi : i ∈ s
            · simp [hi]
            · simp [hi, h3 i hi]
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, h2, fun i hi => ?_⟩
            have h3i := h3 i
            simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at h3i
            exact h3i
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte]
          exact isClosed_univ
        · simp only [hi, ↓reduceIte]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hClosed_s ?_
      intro w hw i _
      exact ⟨hw.1 i, le_trans
        (Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)) (le_of_eq hw.2.1)⟩
    have hComp_M2 : IsCompact M₂_ext.carrier := by
      have hEq_M2 : M₂_ext.carrier =
          ⋃ t ∈ M₂_ext.tets.toFinset, zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
        ext w
        simp [ZHCombMan3.carrier]
      rw [hEq_M2]
      exact M₂_ext.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))
    let H_le : Set (Fin M₂_ext.n → ℝ) :=
      {z : Fin M₂_ext.n → ℝ | 2 * (∑ v ∈ V_j, z v) ≤ ∑ k : Fin M₂_ext.n, μ k * z k}
    have hClosed_H : IsClosed H_le :=
      isClosed_le
        (continuous_const.mul (continuous_finsetSum V_j fun v _ => continuous_apply v))
        (continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))
    have hSub_eq : {z ∈ M₂_ext.carrier | (∑ v ∈ V_j, Θ z v) ≤ 1 / 2} = M₂_ext.carrier ∩ H_le := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, H_le]
      have hsum_Θ : ∀ (_ : z ∈ M₂_ext.carrier),
          (∑ v ∈ V_j, Θ z v) = (∑ v ∈ V_j, z v) / (∑ k : Fin M₂_ext.n, μ k * z k) := by
        intro _
        rw [hΘ_eq]
        dsimp only [R]
        rw [← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hμ_on v hv, one_mul]
      constructor
      · rintro ⟨hz_carr, hle⟩
        have hD : 0 < ∑ k : Fin M₂_ext.n, μ k * z k := hR_carr_denom μ hμ_pos z hz_carr
        rw [hsum_Θ hz_carr, div_le_iff₀ hD] at hle
        exact ⟨hz_carr, by linarith⟩
      · rintro ⟨hz_carr, hle⟩
        have hD : 0 < ∑ k : Fin M₂_ext.n, μ k * z k := hR_carr_denom μ hμ_pos z hz_carr
        refine ⟨hz_carr, ?_⟩
        rw [hsum_Θ hz_carr, div_le_iff₀ hD]
        linarith
    rw [hSub_eq]
    exact hComp_M2.inter_right hClosed_H
  exact ⟨hCont_Θ, hCont_Θ_inv, hMaps_Θ, hMaps_Θ_inv, hLeft_inv, hRight_inv,
    hTet_iff, hPush_spec, hHalf_int, hLid_eval, hComp_sub⟩


theorem cut2ep_sphere_cup_gluing_and_shell_bicollars : CombDisk2SquareParamProp →
    (∀ S : PBTCCombSurf2, IsPBTCComb2Sphere S →
      ∃ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv S.carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
        Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ S.carrier, β (β_inv w) = w)) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (K_comp : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ δ : ℝ)
      (h_ext : Fin M₂_ext.n → ℝ)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph₂ : (j : Fin m_sph) → Fin (S_sph j).n → Fin M₂_ext.n),
      IsFC1CombMan3 M₂_ext →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      0 < δ →
      IsCompact K_comp →
      W₁₁.carrier ⊆ (ι₂_ext '' M₂_ext.carrier) ∪ K_comp →
      (ι₂_ext '' M₂_ext.carrier) ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' (M₂_ext.carrier \ M₂_ext.bdryCarrier)) K_comp →
      IsCut2EPPostExcisionSpheres W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ →
      (∀ j : Fin m_sph,
        ∃ usOf tChainOf wChainOf cycLidOf,
          IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
            usOf tChainOf wChainOf cycLidOf) →
      ∃ e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ),
        (∀ j : Fin m_sph,
          ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
            (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
          Disjoint (ι₂_ext '' (e_sph j '' (closedCube3 (5 / 4) \ openCube3 (3 / 4))))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
          (∃ O_j : Set (Fin W₁₁.n → ℝ),
            IsOpen O_j ∧
            O_j ∩ W₁₁.carrier =
              ι₂_ext '' (e_sph j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)))) ∧
          (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1,
            ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ))) ∧
        (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
          Disjoint (e_sph j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                   (e_sph j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) ∧
        (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
          ∃ j : Fin m_sph, ∃ x ∈ closedCube3 1 \ openCube3 1, e_sph j x = w) :=
by
  classical
  intro hDiskParam hSphParam
    W₁₁ M₂_ext t₀ ι₂_ext K_comp r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂
    hFC1_M2 hInj_ι2 hδ_pos hComp_Kcomp hW11_sub hM2_sub_W11 hDisj_int_Kcomp
    hSph hLid

  have hs2 := cut2sb_sq_cone_and_dual_star_homeo
  have hAlexCone := hs2.1.2
  have hDualStarEngine := hs2.2

  let r_cube : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_rcube : Continuous r_cube :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)

  have hClosedCube_iff : ∀ (R : ℝ) (x : R3), x ∈ closedCube3 R ↔ r_cube x ≤ R := by
    intro R x
    simp only [closedCube3, Set.mem_ofPred_eq, r_cube, max_le_iff]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2

  have hOpenCube_iff : ∀ (R : ℝ) (x : R3), x ∈ openCube3 R ↔ r_cube x < R := by
    intro R x
    simp only [openCube3, Set.mem_ofPred_eq, r_cube, max_lt_iff]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2

  have hBdryCube_iff : ∀ (R : ℝ) (x : R3),
      x ∈ closedCube3 R \ openCube3 R ↔ r_cube x = R := by
    intro R x
    rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hShellCl_iff : ∀ x : R3,
      x ∈ closedCube3 (5 / 4) \ openCube3 (3 / 4) ↔
        (3 / 4 : ℝ) ≤ r_cube x ∧ r_cube x ≤ 5 / 4 := by
    intro x
    rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact and_comm

  have hShellOp_iff : ∀ x : R3,
      x ∈ openCube3 (5 / 4) \ closedCube3 (3 / 4) ↔
        (3 / 4 : ℝ) < r_cube x ∧ r_cube x < 5 / 4 := by
    intro x
    rw [Set.mem_sdiff, hOpenCube_iff, hClosedCube_iff, not_le]
    exact and_comm

  have hrcube_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → r_cube (c • x) = c * r_cube x := by
    intro c x hc
    have hcoord : ∀ i : Fin 3, |(c • x) i| = c * |x i| := by
      intro i
      change |c * x i| = c * |x i|
      rw [abs_mul, abs_of_nonneg hc]
    dsimp only [r_cube]
    rw [hcoord 0, hcoord 1, hcoord 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  let V_of : (j : Fin m_sph) → Finset (Fin M₂_ext.n) :=
    fun j => Finset.univ.image (ι_sph₂ j)

  have hSphEx : ∀ j : Fin m_sph,
      ∃ (β : R3 → (Fin (S_sph j).n → ℝ)) (β_inv : (Fin (S_sph j).n → ℝ) → R3),
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv (S_sph j).carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) (S_sph j).carrier ∧
        Set.MapsTo β_inv (S_sph j).carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ (S_sph j).carrier, β (β_inv w) = w) :=
    fun j => hSphParam (S_sph j) (hSph.1 j).1

  let β_of : (j : Fin m_sph) → R3 → (Fin (S_sph j).n → ℝ) :=
    fun j => Classical.choose (hSphEx j)
  let β_inv_of : (j : Fin m_sph) → (Fin (S_sph j).n → ℝ) → R3 :=
    fun j => Classical.choose (Classical.choose_spec (hSphEx j))
  have hβ_spec : ∀ j : Fin m_sph,
      ContinuousOn (β_of j) (closedCube3 1 \ openCube3 1) ∧
      ContinuousOn (β_inv_of j) (S_sph j).carrier ∧
      Set.MapsTo (β_of j) (closedCube3 1 \ openCube3 1) (S_sph j).carrier ∧
      Set.MapsTo (β_inv_of j) (S_sph j).carrier (closedCube3 1 \ openCube3 1) ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv_of j (β_of j x) = x) ∧
      (∀ w ∈ (S_sph j).carrier, β_of j (β_inv_of j w) = w) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hSphEx j))

  let usOf_j : (j : Fin m_sph) → Fin (S_sph j).n → List (Fin (S_sph j).n) :=
    fun j => Classical.choose (hLid j)
  let tChainOf_j : (j : Fin m_sph) → Fin (S_sph j).n → Fin (S_sph j).n → Bool →
      List (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) :=
    fun j => Classical.choose (Classical.choose_spec (hLid j))
  let wChainOf_j : (j : Fin m_sph) → Fin (S_sph j).n → Fin (S_sph j).n → Bool →
      List (Fin M₂_ext.n) :=
    fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hLid j)))
  let cycLidOf_j : (j : Fin m_sph) → Fin (S_sph j).n → Bool →
      List (Fin (cut2epSdCard M₂_ext)) :=
    fun j => Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hLid j))))
  have hLid_spec : ∀ j : Fin m_sph,
      IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
        (usOf_j j) (tChainOf_j j) (wChainOf_j j) (cycLidOf_j j) :=
    fun j => Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hLid j))))

  have hDual_j : ∀ j : Fin m_sph, IsCut2SBDualStarSpec (S_sph j) (usOf_j j) :=
    fun j => hDualStarEngine (S_sph j) (usOf_j j) (hSph.1 j).1.1 (hLid_spec j).2.1

  have hWall_j : ∀ j : Fin m_sph,
      IsCut2SBWallSpec (S_sph j) M₂_ext c₁ h_ext (ι_sph₂ j)
        (usOf_j j) (tChainOf_j j) (wChainOf_j j) :=
    fun j => cut2sb_wall_fan_seam_and_rim_bij comb_disk2_f2_homology_and_bdry_spec
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      (usOf_j j) (tChainOf_j j) (wChainOf_j j) (cycLidOf_j j)
      hFC1_M2 hSph (hLid_spec j)

  have hColEx : ∀ j : Fin m_sph,
      ∃ bic_unwt : (Fin (S_sph j).n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ),
        ContinuousOn bic_unwt ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        Set.InjOn bic_unwt ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        bic_unwt '' ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) =
          {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ 1 / 2 ≤ ∑ v ∈ V_of j, z v} ∧
        (∀ q ∈ (S_sph j).carrier, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          (∑ v ∈ V_of j, bic_unwt (q, τ) v) = 1 - |τ| / 2 ∧
          (τ = 0 → bic_unwt (q, τ) = pbtcPushLinear (ι_sph₂ j) q) ∧
          (τ < 0 → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_of j).Nonempty ∧
            (∀ y ∈ zhTetFinset t \ V_of j, h_ext y < c₁) ∧
            bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
          (0 < τ → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_of j).Nonempty ∧
            (∀ y ∈ zhTetFinset t \ V_of j, c₁ < h_ext y) ∧
            bic_unwt (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t))) :=
    fun j => cut2sb_half_cup_cone_and_unweighted_collar hAlexCone hDiskParam
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j
      (usOf_j j) (tChainOf_j j) (wChainOf_j j) (cycLidOf_j j)
      hFC1_M2 hSph (hLid_spec j) (hDual_j j) (hWall_j j)

  let bic_of : (j : Fin m_sph) → (Fin (S_sph j).n → ℝ) × ℝ → (Fin M₂_ext.n → ℝ) :=
    fun j => Classical.choose (hColEx j)
  have hbic_spec : ∀ j : Fin m_sph,
      ContinuousOn (bic_of j) ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      Set.InjOn (bic_of j) ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      bic_of j '' ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) =
        {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ 1 / 2 ≤ ∑ v ∈ V_of j, z v} ∧
      (∀ q ∈ (S_sph j).carrier, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        (∑ v ∈ V_of j, bic_of j (q, τ) v) = 1 - |τ| / 2 ∧
        (τ = 0 → bic_of j (q, τ) = pbtcPushLinear (ι_sph₂ j) q) ∧
        (τ < 0 → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_of j).Nonempty ∧
          (∀ y ∈ zhTetFinset t \ V_of j, h_ext y < c₁) ∧
          bic_of j (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
        (0 < τ → ∃ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_of j).Nonempty ∧
          (∀ y ∈ zhTetFinset t \ V_of j, c₁ < h_ext y) ∧
          bic_of j (q, τ) ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t))) :=
    fun j => Classical.choose_spec (hColEx j)

  let Θ_of : (j : Fin m_sph) → (Fin M₂_ext.n → ℝ) → (Fin M₂_ext.n → ℝ) :=
    fun j => cut2sbThetaMu c₁ δ h_ext (V_of j)
  let Θ_inv_of : (j : Fin m_sph) → (Fin M₂_ext.n → ℝ) → (Fin M₂_ext.n → ℝ) :=
    fun j => cut2sbThetaMuInv c₁ δ h_ext (V_of j)
  have hΘ_spec : ∀ j : Fin m_sph,
      ContinuousOn (Θ_of j) M₂_ext.carrier ∧
      ContinuousOn (Θ_inv_of j) M₂_ext.carrier ∧
      Set.MapsTo (Θ_of j) M₂_ext.carrier M₂_ext.carrier ∧
      Set.MapsTo (Θ_inv_of j) M₂_ext.carrier M₂_ext.carrier ∧
      (∀ z ∈ M₂_ext.carrier, Θ_inv_of j (Θ_of j z) = z) ∧
      (∀ zt ∈ M₂_ext.carrier, Θ_of j (Θ_inv_of j zt) = zt) ∧
      (∀ t ∈ M₂_ext.tets, ∀ zt ∈ M₂_ext.carrier,
        zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t) ↔
          Θ_inv_of j zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t)) ∧
      (∀ q ∈ (S_sph j).carrier,
        Θ_inv_of j (pbtcPushLinear (ι_sph₂ j) q) = pbtcPushLinear (ι_sph₂ j) q ∧
        ψ_ext (pbtcPushLinear (ι_sph₂ j) q) = QuotientAddGroup.mk c₁) ∧
      (∀ zt ∈ M₂_ext.carrier, 1 / 2 ≤ (∑ v ∈ V_of j, zt v) →
        (∃ v ∈ V_of j, 0 < Θ_inv_of j zt v) ∧
        Θ_inv_of j zt ∈ M₂_ext.carrier \ M₂_ext.bdryCarrier ∧
        ι₂_ext (Θ_inv_of j zt) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
      (∀ t ∈ M₂_ext.tets, (zhTetFinset t ∩ V_of j).Nonempty →
        ∀ zt ∈ zhSimplexCarrier M₂_ext.n (zhTetFinset t),
          (∑ v ∈ V_of j, zt v) = 1 / 2 →
          ((∀ y ∈ zhTetFinset t \ V_of j, h_ext y < c₁) →
            ψ_ext (Θ_inv_of j zt) = QuotientAddGroup.mk (c₁ - δ)) ∧
          ((∀ y ∈ zhTetFinset t \ V_of j, c₁ < h_ext y) →
            ψ_ext (Θ_inv_of j zt) = QuotientAddGroup.mk (c₁ + δ))) ∧
      IsCompact {z ∈ M₂_ext.carrier | (∑ v ∈ V_of j, Θ_of j z v) ≤ 1 / 2} :=
    fun j => cut2sb_weighted_rescaling_theta_mu
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ j hδ_pos hSph

  let Shell_cl : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let Shell_op : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let Bdry_1 : Set R3 := closedCube3 1 \ openCube3 1
  let proj1 : R3 → R3 := fun x => (r_cube x)⁻¹ • x
  let tau_fn : R3 → ℝ := fun x => 4 * (r_cube x - 1)
  let pair_of : (j : Fin m_sph) → R3 → (Fin (S_sph j).n → ℝ) × ℝ :=
    fun j x => (β_of j (proj1 x), tau_fn x)
  let e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ) :=
    fun j x => Θ_inv_of j (bic_of j (pair_of j x))

  have hrcube_pos_on_cl : ∀ x ∈ Shell_cl, 0 < r_cube x := by
    intro x hx
    have h := (hShellCl_iff x).mp hx
    linarith

  have hMaps_proj1 : Set.MapsTo proj1 Shell_cl Bdry_1 := by
    intro x hx
    have hr_pos : 0 < r_cube x := hrcube_pos_on_cl x hx
    rw [hBdryCube_iff]
    dsimp only [proj1]
    rw [hrcube_smul (r_cube x)⁻¹ x (inv_nonneg.mpr (le_of_lt hr_pos)),
      inv_mul_cancel₀ (ne_of_gt hr_pos)]

  have hCont_proj1 : ContinuousOn proj1 Shell_cl := by
    have hInv : ContinuousOn (fun x : R3 => (r_cube x)⁻¹) Shell_cl :=
      continuousOn_inv₀.comp hCont_rcube.continuousOn
        (fun x hx => ne_of_gt (hrcube_pos_on_cl x hx))
    exact hInv.smul continuousOn_id

  have hMaps_tau : Set.MapsTo tau_fn Shell_cl (Set.Icc (-1 : ℝ) 1) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := (hShellCl_iff x).mp hx
    dsimp only [tau_fn]
    exact ⟨by linarith, by linarith⟩

  have hCont_tau : Continuous tau_fn :=
    continuous_const.mul (hCont_rcube.sub continuous_const)

  have hMaps_pair : ∀ j : Fin m_sph,
      Set.MapsTo (pair_of j) Shell_cl ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
    fun j x hx => ⟨(hβ_spec j).2.2.1 (hMaps_proj1 hx), hMaps_tau hx⟩

  have hMaps_bic_half : ∀ j : Fin m_sph, ∀ x ∈ Shell_cl,
      bic_of j (pair_of j x) ∈ M₂_ext.carrier ∧
      1 / 2 ≤ ∑ v ∈ V_of j, bic_of j (pair_of j x) v := by
    intro j x hx
    have hmem_img : bic_of j (pair_of j x) ∈
        bic_of j '' ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
      ⟨pair_of j x, hMaps_pair j hx, rfl⟩
    rw [(hbic_spec j).2.2.1] at hmem_img
    exact hmem_img

  have hCont_ι2 : Continuous ι₂_ext :=
    LinearMap.continuous_of_finiteDimensional ι₂_ext

  refine ⟨e_sph, ?_, ?_, ?_⟩
  · intro j
    have hCont_pair_j : ContinuousOn (pair_of j) Shell_cl :=
      ((hβ_spec j).1.comp hCont_proj1 hMaps_proj1).prodMk hCont_tau.continuousOn
    have hCont_bic_j : ContinuousOn (fun x => bic_of j (pair_of j x)) Shell_cl :=
      (hbic_spec j).1.comp hCont_pair_j (hMaps_pair j)
    have hCont_esph_j : ContinuousOn (e_sph j) Shell_cl :=
      (hΘ_spec j).2.1.comp hCont_bic_j (fun x hx => (hMaps_bic_half j x hx).1)

    have hInj_esph_j : Set.InjOn (e_sph j) Shell_cl := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hzt₁ := (hMaps_bic_half j x₁ hx₁).1
      have hzt₂ := (hMaps_bic_half j x₂ hx₂).1
      have hbic_eq : bic_of j (pair_of j x₁) = bic_of j (pair_of j x₂) := by
        calc bic_of j (pair_of j x₁)
            = Θ_of j (Θ_inv_of j (bic_of j (pair_of j x₁))) :=
              ((hΘ_spec j).2.2.2.2.2.1 _ hzt₁).symm
          _ = Θ_of j (Θ_inv_of j (bic_of j (pair_of j x₂))) := by
              change Θ_of j (e_sph j x₁) = Θ_of j (e_sph j x₂)
              rw [hEq]
          _ = bic_of j (pair_of j x₂) :=
              (hΘ_spec j).2.2.2.2.2.1 _ hzt₂
      have hpair_eq : pair_of j x₁ = pair_of j x₂ :=
        (hbic_spec j).2.1 (hMaps_pair j hx₁) (hMaps_pair j hx₂) hbic_eq
      have hβ_eq : β_of j (proj1 x₁) = β_of j (proj1 x₂) := congrArg Prod.fst hpair_eq
      have htau_eq : tau_fn x₁ = tau_fn x₂ := congrArg Prod.snd hpair_eq
      have hr_eq : r_cube x₁ = r_cube x₂ := by
        dsimp only [tau_fn] at htau_eq
        linarith
      have hproj_eq : proj1 x₁ = proj1 x₂ := by
        calc proj1 x₁
            = β_inv_of j (β_of j (proj1 x₁)) :=
              ((hβ_spec j).2.2.2.2.1 _ (hMaps_proj1 hx₁)).symm
          _ = β_inv_of j (β_of j (proj1 x₂)) := by rw [hβ_eq]
          _ = proj1 x₂ := (hβ_spec j).2.2.2.2.1 _ (hMaps_proj1 hx₂)
      have hr1_ne : r_cube x₁ ≠ 0 := ne_of_gt (hrcube_pos_on_cl x₁ hx₁)
      have hr2_ne : r_cube x₂ ≠ 0 := ne_of_gt (hrcube_pos_on_cl x₂ hx₂)
      calc x₁ = (r_cube x₁) • proj1 x₁ := by
            dsimp only [proj1]
            rw [smul_smul, mul_inv_cancel₀ hr1_ne, one_smul]
        _ = (r_cube x₂) • proj1 x₂ := by rw [hr_eq, hproj_eq]
        _ = x₂ := by
            dsimp only [proj1]
            rw [smul_smul, mul_inv_cancel₀ hr2_ne, one_smul]

    have hMaps_int_j : Set.MapsTo (e_sph j) Shell_cl (M₂_ext.carrier \ M₂_ext.bdryCarrier) := by
      intro x hx
      obtain ⟨hzt_carr, hzt_ge⟩ := hMaps_bic_half j x hx
      exact ((hΘ_spec j).2.2.2.2.2.2.2.2.1 _ hzt_carr hzt_ge).2.1

    have hDisj_r3_j : Disjoint (ι₂_ext '' (e_sph j '' Shell_cl))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hmem_r3
      obtain ⟨hzt_carr, hzt_ge⟩ := hMaps_bic_half j x hx
      exact ((hΘ_spec j).2.2.2.2.2.2.2.2.1 _ hzt_carr hzt_ge).2.2 hmem_r3

    have hOpenImg_eq : e_sph j '' Shell_op =
        {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ 1 / 2 < ∑ v ∈ V_of j, Θ_of j z v} := by
      ext z
      constructor
      · rintro ⟨x, hx_op, rfl⟩
        obtain ⟨hlo_lt, hhi_lt⟩ := (hShellOp_iff x).mp hx_op
        have hx_cl : x ∈ Shell_cl := (hShellCl_iff x).mpr ⟨le_of_lt hlo_lt, le_of_lt hhi_lt⟩
        obtain ⟨hzt_carr, _⟩ := hMaps_bic_half j x hx_cl
        have hz_carr : e_sph j x ∈ M₂_ext.carrier :=
          (hΘ_spec j).2.2.2.1 hzt_carr
        have hΘ_z : Θ_of j (e_sph j x) = bic_of j (pair_of j x) :=
          (hΘ_spec j).2.2.2.2.2.1 _ hzt_carr
        have hsum_eq : (∑ v ∈ V_of j, bic_of j (pair_of j x) v) = 1 - |tau_fn x| / 2 :=
          ((hbic_spec j).2.2.2 (β_of j (proj1 x))
            ((hβ_spec j).2.2.1 (hMaps_proj1 hx_cl)) (tau_fn x) (hMaps_tau hx_cl)).1
        have htau_abs : |tau_fn x| < 1 := by
          dsimp only [tau_fn]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        refine ⟨hz_carr, ?_⟩
        rw [hΘ_z, hsum_eq]
        linarith
      · rintro ⟨hz_carr, hz_gt⟩
        let zt := Θ_of j z
        have hzt_carr : zt ∈ M₂_ext.carrier := (hΘ_spec j).2.2.1 hz_carr
        have hzt_mem : zt ∈ bic_of j '' ((S_sph j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) := by
          rw [(hbic_spec j).2.2.1]
          exact ⟨hzt_carr, le_of_lt hz_gt⟩
        rcases hzt_mem with ⟨⟨q, τ⟩, ⟨hq_carr, hτ_Icc⟩, hbic_qτ⟩
        have hsum_qτ : (∑ v ∈ V_of j, zt v) = 1 - |τ| / 2 := by
          rw [← hbic_qτ]
          exact ((hbic_spec j).2.2.2 q hq_carr τ hτ_Icc).1
        have hτ_abs : |τ| < 1 := by
          have hgt : 1 / 2 < 1 - |τ| / 2 := by rwa [← hsum_qτ]
          linarith
        obtain ⟨hτ_gt, hτ_lt⟩ := abs_lt.mp hτ_abs
        let u := β_inv_of j q
        have hu_bdry : u ∈ Bdry_1 := (hβ_spec j).2.2.2.1 hq_carr
        have hu_rcube : r_cube u = 1 := (hBdryCube_iff 1 u).mp hu_bdry
        let c : ℝ := 1 + τ / 4
        have hc_lo : 3 / 4 < c := by dsimp only [c]; linarith
        have hc_hi : c < 5 / 4 := by dsimp only [c]; linarith
        have hc_pos : 0 < c := by linarith
        let x : R3 := c • u
        have hx_rcube : r_cube x = c := by
          dsimp only [x]
          rw [hrcube_smul c u (le_of_lt hc_pos), hu_rcube, mul_one]
        have hx_op : x ∈ Shell_op :=
          (hShellOp_iff x).mpr ⟨by linarith [hx_rcube], by linarith [hx_rcube]⟩
        have hx_proj1 : proj1 x = u := by
          dsimp only [proj1, x]
          rw [hx_rcube, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
        have hx_tau : tau_fn x = τ := by
          dsimp only [tau_fn, c]
          rw [hx_rcube]
          ring
        refine ⟨x, hx_op, ?_⟩
        dsimp only [e_sph, pair_of]
        rw [hx_proj1, (hβ_spec j).2.2.2.2.2 q hq_carr, hx_tau, hbic_qτ]
        exact (hΘ_spec j).2.2.2.2.1 z hz_carr

    let C_j : Set (Fin M₂_ext.n → ℝ) :=
      {z : Fin M₂_ext.n → ℝ | z ∈ M₂_ext.carrier ∧ (∑ v ∈ V_of j, Θ_of j z v) ≤ 1 / 2}
    let O_j : Set (Fin W₁₁.n → ℝ) := (ι₂_ext '' C_j ∪ K_comp)ᶜ
    have hComp_Cj : IsCompact C_j := (hΘ_spec j).2.2.2.2.2.2.2.2.2.2
    have hOpen_Oj : IsOpen O_j :=
      ((hComp_Cj.image hCont_ι2).union hComp_Kcomp).isClosed.isOpen_compl

    have hOj_inter : O_j ∩ W₁₁.carrier = ι₂_ext '' (e_sph j '' Shell_op) := by
      rw [hOpenImg_eq]
      ext p
      constructor
      · rintro ⟨hp_Oj, hp_W11⟩
        have hp_not_Cj : p ∉ ι₂_ext '' C_j := fun h => hp_Oj (Or.inl h)
        have hp_not_K : p ∉ K_comp := fun h => hp_Oj (Or.inr h)
        rcases hW11_sub hp_W11 with ⟨z, hz_carr, rfl⟩ | hp_K
        · refine ⟨z, ⟨hz_carr, ?_⟩, rfl⟩
          by_contra h_not_gt
          have hle : (∑ v ∈ V_of j, Θ_of j z v) ≤ 1 / 2 := le_of_not_gt h_not_gt
          exact hp_not_Cj ⟨z, ⟨hz_carr, hle⟩, rfl⟩
        · exact False.elim (hp_not_K hp_K)
      · rintro ⟨z, ⟨hz_carr, hz_gt⟩, rfl⟩
        have hp_W11 : ι₂_ext z ∈ W₁₁.carrier := hM2_sub_W11 ⟨z, hz_carr, rfl⟩
        refine ⟨?_, hp_W11⟩
        rintro (⟨z', ⟨hz'_carr, hz'_le⟩, hEq_ι⟩ | hp_K)
        · have hz_eq : z' = z := hInj_ι2 hz'_carr hz_carr hEq_ι
          rw [hz_eq] at hz'_le
          linarith
        · have hzt_carr : Θ_of j z ∈ M₂_ext.carrier := (hΘ_spec j).2.2.1 hz_carr
          have hz_int_raw :=
            ((hΘ_spec j).2.2.2.2.2.2.2.2.1 (Θ_of j z) hzt_carr (le_of_lt hz_gt)).2.1
          rw [(hΘ_spec j).2.2.2.2.1 z hz_carr] at hz_int_raw
          exact Set.disjoint_left.mp hDisj_int_Kcomp ⟨z, hz_int_raw, rfl⟩ hp_K

    have hLev_lo : ∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
        ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ) := by
      intro x hx
      have hr : r_cube x = 3 / 4 := (hBdryCube_iff (3 / 4) x).mp hx
      have hx_cl : x ∈ Shell_cl := (hShellCl_iff x).mpr ⟨by linarith, by linarith⟩
      have hq_carr : β_of j (proj1 x) ∈ (S_sph j).carrier :=
        (hβ_spec j).2.2.1 (hMaps_proj1 hx_cl)
      have htau_val : tau_fn x = -1 := by
        dsimp only [tau_fn]
        rw [hr]
        ring
      have hbic_props := (hbic_spec j).2.2.2 (β_of j (proj1 x)) hq_carr (-1) (by norm_num)
      obtain ⟨t, ht_mem, ht_ne, ht_lt, hzt_t⟩ := hbic_props.2.2.1 (by norm_num)
      have hsum_half : (∑ v ∈ V_of j, bic_of j (β_of j (proj1 x), -1) v) = 1 / 2 := by
        rw [hbic_props.1]
        norm_num
      dsimp only [e_sph, pair_of]
      rw [htau_val]
      exact (((hΘ_spec j).2.2.2.2.2.2.2.2.2.1 t ht_mem ht_ne _ hzt_t hsum_half).1 ht_lt)

    have hLev_mid : ∀ x ∈ closedCube3 1 \ openCube3 1,
        ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁ := by
      intro x hx
      have hr : r_cube x = 1 := (hBdryCube_iff 1 x).mp hx
      have hx_proj1 : proj1 x = x := by
        dsimp only [proj1]
        rw [hr, inv_one, one_smul]
      have htau_val : tau_fn x = 0 := by
        dsimp only [tau_fn]
        rw [hr]
        ring
      have hq_carr : β_of j x ∈ (S_sph j).carrier := (hβ_spec j).2.2.1 hx
      have hbic_zero : bic_of j (β_of j x, 0) = pbtcPushLinear (ι_sph₂ j) (β_of j x) :=
        ((hbic_spec j).2.2.2 (β_of j x) hq_carr 0 (by norm_num)).2.1 rfl
      dsimp only [e_sph, pair_of]
      rw [hx_proj1, htau_val, hbic_zero, ((hΘ_spec j).2.2.2.2.2.2.2.1 (β_of j x) hq_carr).1]
      exact ((hΘ_spec j).2.2.2.2.2.2.2.1 (β_of j x) hq_carr).2

    have hLev_hi : ∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
        ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ) := by
      intro x hx
      have hr : r_cube x = 5 / 4 := (hBdryCube_iff (5 / 4) x).mp hx
      have hx_cl : x ∈ Shell_cl := (hShellCl_iff x).mpr ⟨by linarith, by linarith⟩
      have hq_carr : β_of j (proj1 x) ∈ (S_sph j).carrier :=
        (hβ_spec j).2.2.1 (hMaps_proj1 hx_cl)
      have htau_val : tau_fn x = 1 := by
        dsimp only [tau_fn]
        rw [hr]
        ring
      have hbic_props := (hbic_spec j).2.2.2 (β_of j (proj1 x)) hq_carr 1 (by norm_num)
      obtain ⟨t, ht_mem, ht_ne, ht_gt, hzt_t⟩ := hbic_props.2.2.2 (by norm_num)
      have hsum_half : (∑ v ∈ V_of j, bic_of j (β_of j (proj1 x), 1) v) = 1 / 2 := by
        rw [hbic_props.1]
        norm_num
      dsimp only [e_sph, pair_of]
      rw [htau_val]
      exact (((hΘ_spec j).2.2.2.2.2.2.2.2.2.1 t ht_mem ht_ne _ hzt_t hsum_half).2 ht_gt)

    exact ⟨hCont_esph_j, hInj_esph_j, hMaps_int_j, hDisj_r3_j,
      ⟨O_j, hOpen_Oj, hOj_inter⟩, hLev_lo, hLev_mid, hLev_hi⟩

  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    obtain ⟨hzt₁_carr, hzt₁_ge⟩ := hMaps_bic_half j₁ x₁ hx₁
    obtain ⟨hzt₂_carr, hzt₂_ge⟩ := hMaps_bic_half j₂ x₂ hx₂
    obtain ⟨⟨v₁, hv₁_mem, hv₁_pos⟩, hz₁_int, _⟩ :=
      (hΘ_spec j₁).2.2.2.2.2.2.2.2.1 _ hzt₁_carr hzt₁_ge
    obtain ⟨⟨v₂, hv₂_mem, hv₂_pos⟩, _, _⟩ :=
      (hΘ_spec j₂).2.2.2.2.2.2.2.2.1 _ hzt₂_carr hzt₂_ge
    change 0 < e_sph j₁ x₁ v₁ at hv₁_pos
    change 0 < e_sph j₂ x₂ v₂ at hv₂_pos
    rw [hEq] at hv₂_pos
    rcases hz₁_int.1 with ⟨t, ht_mem, hzt_simp⟩
    have hv₁_t : v₁ ∈ zhTetFinset t := by
      by_contra hv₁_not
      have hzero : e_sph j₁ x₁ v₁ = 0 := hzt_simp.2.2 v₁ hv₁_not
      linarith
    have hv₂_t : v₂ ∈ zhTetFinset t := by
      by_contra hv₂_not
      have hzero : e_sph j₁ x₁ v₂ = 0 := hzt_simp.2.2 v₂ hv₂_not
      linarith
    exact (hSph.2.1 j₁ j₂ hne).2 t ht_mem
      ⟨⟨v₁, Finset.mem_inter.mpr ⟨hv₁_t, hv₁_mem⟩⟩,
       ⟨v₂, Finset.mem_inter.mpr ⟨hv₂_t, hv₂_mem⟩⟩⟩

  · intro w hw_carr hψ_w
    obtain ⟨j, q, hq_carr, hpush_eq⟩ := hSph.2.2 w hw_carr hψ_w
    let x : R3 := β_inv_of j q
    have hx_bdry : x ∈ Bdry_1 := (hβ_spec j).2.2.2.1 hq_carr
    have hr : r_cube x = 1 := (hBdryCube_iff 1 x).mp hx_bdry
    have hx_proj1 : proj1 x = x := by
      dsimp only [proj1]
      rw [hr, inv_one, one_smul]
    have htau_val : tau_fn x = 0 := by
      dsimp only [tau_fn]
      rw [hr]
      ring
    have hbic_zero : bic_of j (q, 0) = pbtcPushLinear (ι_sph₂ j) q :=
      ((hbic_spec j).2.2.2 q hq_carr 0 (by norm_num)).2.1 rfl
    refine ⟨j, x, hx_bdry, ?_⟩
    dsimp only [e_sph, pair_of]
    rw [hx_proj1, (hβ_spec j).2.2.2.2.2 q hq_carr, htau_val, hbic_zero,
      ((hΘ_spec j).2.2.2.2.2.2.2.1 q hq_carr).1, hpush_eq]


theorem cut2e_pushforward_method2a_cut_and_sphere_bicollars : CombDisk2SquareParamProp →
    (∀ S : PBTCCombSurf2, IsPBTCComb2Sphere S →
      ∃ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv S.carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
        Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ S.carrier, β (β_inv w) = w)) →
    ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ)
      (sh₁ sh₂ : CombTri N₂ → ℤ),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      X₁ ⊆ W₁₁.carrier →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
      ∃ (δ : ℝ)
        (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
        (h' : Fin K'.n → ℝ)
        (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
        (vMap : Fin N₂ → Fin K'.n)
        (M₂_ext : ZHCombMan3)
        (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
        (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
        (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
        (e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ)),
        IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
          r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
          K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
          M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext ∧
        (∀ j : Fin m_sph,
          ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
            (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
          Disjoint (ι₂_ext '' (e_sph j '' (closedCube3 (5 / 4) \ openCube3 (3 / 4))))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
          (∃ O_j : Set (Fin W₁₁.n → ℝ),
            IsOpen O_j ∧
            O_j ∩ W₁₁.carrier =
              ι₂_ext '' (e_sph j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)))) ∧
          (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1,
            ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ))) ∧
        (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
          Disjoint (e_sph j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                   (e_sph j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) ∧
        (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
          ∃ j : Fin m_sph, ∃ x ∈ closedCube3 1 \ openCube3 1, e_sph j x = w) :=
by
  classical
  intro hDiskParam hSphParam
    W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂
    hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hX1_sub
    hImg_M1 hDisj_M1_r2 hInter_X1_M1
    hPrep hRef hStrip

  have hBis :=
    c2is_bdry_fullness_and_weighted_edge_bisect
      fc1imb_surf2_relabel_and_cycle_susp
      fc1imb_surf2_interior_edge_subdiv
      c2is_surf2_path_susp_and_bdry_edge_subdiv

  have hOriAnn : IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p :=
    hPrep.2.2.2.2.1

  have hPatch : IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf :=
    cut2ep_annulus_patch_disk_and_bdry_chains tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hOriAnn hRef

  obtain ⟨δ, K', ι_K', T_K'_m, T_K'_p, S_mid_K', h', ψ', y₂', vMap, v_r2', v_r3', ι_sph', hPush⟩ :=
    cut2ep_zero_bary_annulus_pushforward_man3 W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁
      X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂
      v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 C_ann tris_ann cyc_m cyc_p z_m z_p
      m_sph S_sph ι_sph N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂
      hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hX1_sub
      hPrep hRef hStrip hPatch

  obtain ⟨M₂_ext, ι₂_ext, T_mer, S_mid₂, v_r2₂, v_r3₂, ψ_ext, h_ext, ι_sph₂, hExc, hSph⟩ :=
    cut2ep_weighted_method2a_annulus_excision hBis
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁ δ s₂
      N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
      K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph'
      hComp_X1 hDisj_M1_r2 hInter_X1_M1 hStrip hPush

  have ⟨_, _, _, _, _, hδ_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hFC1_M2, hInj_ι2, _, _, hDisj_M2_r2, hM2_sub_M1, _, hM1_eq_union,
      _, _, _, hBdry_M2, hShell_M2,
      hImg_Tmer, hInter_M2_Ncol, hInter_X1_M2, _, _, _, _, _⟩ := hExc

  have hLid : ∀ j : Fin m_sph,
      ∃ usOf tChainOf wChainOf cycLidOf,
        IsCut2EPSphereLidSpec M₂_ext c₁ h_ext (S_sph j) (ι_sph₂ j)
          usOf tChainOf wChainOf cycLidOf :=
    cut2ep_sphere_hemi_and_lid_comb_disk pecs_surf2_euler_le_two_and_essential_loop.1
      W₁₁ M₂_ext t₀ ι₂_ext r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂ hFC1_M2 hSph

  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let N_col : Set (Fin W₁₁.n → ℝ) := cut2eWeightedCollarSet K' ι_K' h' c₁ δ C'₂
  let K_comp : Set (Fin W₁₁.n → ℝ) :=
    N_col ∪ X₁ ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    have hClosed : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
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
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hClosed : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
            ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
        ext u; simp [stdTetSet3]
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hComp_cube1 hClosed ?_
    intro u ⟨hu0, hu1, hu2, husum⟩ i
    fin_cases i
    · change |u 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hComp_r2 : IsCompact (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) := by
    have hEq_hom : wtClosedHomTet r₂ =
        (fun v : R3 => (1 - r₂) • wtBary3 + r₂ • v) '' stdTetSet3 := by
      ext u
      simp [wtClosedHomTet, eq_comm]
    have hComp_hom : IsCompact (wtClosedHomTet r₂) := by
      rw [hEq_hom]
      exact hComp_stdTet.image
        (continuous_const.add ((continuous_const : Continuous (fun _ : R3 => r₂)).smul continuous_id))
    have hCont_emb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
      have hEq_emb : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
          (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
          u 0 • Pi.single t₀.2.1 (1 : ℝ) +
          u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
          u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
        ext u m
        simp [zhStdTetEmbed, zhTetBaryComb]
      rw [hEq_emb]
      exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
          (hCont_coord 2)).smul continuous_const).add
        ((hCont_coord 0).smul continuous_const)).add
          ((hCont_coord 1).smul continuous_const) |>.add
            ((hCont_coord 2).smul continuous_const)
    exact hComp_hom.image hCont_emb

  have hComp_Ncol : IsCompact N_col := by
    let F_tets := K'.tets.toFinset.filter (fun t => (zhTetFinset t ∩ C'₂).Nonempty)
    let S_sub : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Set (Fin K'.n → ℝ) :=
      fun t => {w : Fin K'.n → ℝ | w ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
        |(∑ i : Fin K'.n, w i * h' i) - c₁| ≤ δ}
    have hComp_box : IsCompact (Set.pi Set.univ (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hComp_sub : ∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n, IsCompact (S_sub t) := by
      intro t
      have hClosed_sub : IsClosed (S_sub t) := by
        have hEq_sub : S_sub t =
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
            ({w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = 1} ∩
              ((⋂ i : Fin K'.n, ⋂ (_ : i ∉ zhTetFinset t), {w : Fin K'.n → ℝ | w i = 0}) ∩
               {w : Fin K'.n → ℝ | |(∑ i : Fin K'.n, w i * h' i) - c₁| ≤ δ})) := by
          ext w
          simp [S_sub, zhSimplexCarrier, and_assoc]
        rw [hEq_sub]
        refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
        refine (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
          continuous_const).inter ?_
        refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const).inter ?_
        exact isClosed_le
          (((continuous_finsetSum _ fun i _ =>
            (continuous_apply i).mul continuous_const).sub continuous_const).abs)
          continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hClosed_sub ?_
      intro w ⟨⟨hw_nonneg, hw_sum, _⟩, _⟩ i _
      refine ⟨hw_nonneg i, ?_⟩
      calc w i ≤ ∑ j : Fin K'.n, w j :=
          Finset.single_le_sum (fun j _ => hw_nonneg j) (Finset.mem_univ i)
        _ = 1 := hw_sum
    have hEq_Ncol : N_col = ⋃ t ∈ F_tets, ι_K' '' S_sub t := by
      ext z
      simp only [N_col, cut2eWeightedCollarSet, F_tets, S_sub, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_filter, List.mem_toFinset, Set.mem_image]
      constructor
      · rintro ⟨t, ht, hne, w, hw, hle, hiz⟩
        exact ⟨t, ⟨ht, hne⟩, w, ⟨hw, hle⟩, hiz⟩
      · rintro ⟨t, ⟨ht, hne⟩, w, ⟨hw, hle⟩, hiz⟩
        exact ⟨t, ht, hne, w, hw, hle, hiz⟩
    rw [hEq_Ncol]
    exact F_tets.isCompact_biUnion (fun t _ =>
      (hComp_sub t).image ι_K'.continuous_of_finiteDimensional)

  have hComp_Kcomp : IsCompact K_comp :=
    (hComp_Ncol.union hComp_X1).union hComp_r2

  have hW11_sub : W₁₁.carrier ⊆ (ι₂_ext '' M₂_ext.carrier) ∪ K_comp := by
    intro z hz
    by_cases hzX1 : z ∈ X₁
    · right; left; right; exact hzX1
    · by_cases hzr2 : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂
      · right; right
        rcases hzr2 with ⟨u, ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩, rfl⟩
        exact ⟨(1 - r₂) • wtBary3 + r₂ • v,
          ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvsum⟩, rfl⟩, rfl⟩
      · have hz_M1 : z ∈ ι₁_ext '' M₁_ext.carrier := by
          rw [hImg_M1]
          exact ⟨hz, fun h => h.elim (fun hx => hzX1 hx.1) hzr2⟩
        rw [hM1_eq_union] at hz_M1
        rcases hz_M1 with hz_M2 | hz_Ncol
        · left; exact hz_M2
        · right; left; left; exact hz_Ncol

  have hM2_sub_W11 : (ι₂_ext '' M₂_ext.carrier) ⊆ W₁₁.carrier := by
    intro z hz
    have hz_M1 : z ∈ ι₁_ext '' M₁_ext.carrier := hM2_sub_M1 hz
    rw [hImg_M1] at hz_M1
    exact hz_M1.1

  have hBdry_sub_carr : M₂_ext.bdryCarrier ⊆ M₂_ext.carrier := by
    rintro w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    refine ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, ?_⟩
    intro i hi
    exact hw_f.2.2 i (fun hf => hi (ht_mem.2 hf))

  have hDisj_int_Kcomp : Disjoint (ι₂_ext '' (M₂_ext.carrier \ M₂_ext.bdryCarrier)) K_comp := by
    rw [Set.disjoint_left]
    rintro z ⟨w, ⟨hw_carr, hw_not_bdry⟩, rfl⟩ hz_K
    have hNotInBdryImg : ι₂_ext w ∉ ι₂_ext '' M₂_ext.bdryCarrier := by
      rintro ⟨w', hw'_bdry, hEq⟩
      have hw_eq : w = w' := hInj_ι2 hw_carr (hBdry_sub_carr hw'_bdry) hEq.symm
      exact hw_not_bdry (hw_eq ▸ hw'_bdry)
    have hz_M2 : ι₂_ext w ∈ ι₂_ext '' M₂_ext.carrier := ⟨w, hw_carr, rfl⟩
    rcases hz_K with (hz_Ncol | hz_X1) | hz_r2
    · have hz_A : ι₂_ext w ∈ cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false ∪
          cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true := by
        rw [← hInter_M2_Ncol]
        exact ⟨hz_M2, hz_Ncol⟩
      have hz_Tmer : ι₂_ext w ∈ ι₂_ext '' T_mer := by
        rw [hImg_Tmer]
        exact Or.inl hz_A
      apply hNotInBdryImg
      rw [hBdry_M2]
      exact Set.image_mono Set.subset_union_left hz_Tmer
    · have hz_rem : ι₂_ext w ∈ ι_K' '' {w' ∈ T_K'_m ∪ T_K'_p |
          ψ' w' ∉ QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ)} := by
        rw [← hInter_X1_M2]
        exact ⟨hz_X1, hz_M2⟩
      have hz_Tmer : ι₂_ext w ∈ ι₂_ext '' T_mer := by
        rw [hImg_Tmer]
        exact Or.inr hz_rem
      apply hNotInBdryImg
      rw [hBdry_M2]
      exact Set.image_mono Set.subset_union_left hz_Tmer
    · rcases hz_r2 with ⟨u, ⟨v, hv_std, rfl⟩, hu_eq⟩
      by_cases hv_open : v ∈ wtOpenTet3
      · have hz_open : ι₂_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ :=
          ⟨(1 - r₂) • wtBary3 + r₂ • v, ⟨v, hv_open, rfl⟩, hu_eq⟩
        exact Set.disjoint_left.mp hDisj_M2_r2 hz_M2 hz_open
      · rcases hv_std with ⟨hv0, hv1, hv2, hvsum⟩
        let lam : Fin 4 → ℝ := ![1 - v 0 - v 1 - v 2, v 0, v 1, v 2]
        have hlam_nonneg : ∀ j : Fin 4, 0 ≤ lam j := by
          intro j; fin_cases j <;> simp [lam] <;> linarith
        have hlam_sum : ∑ j : Fin 4, lam j = 1 := by
          simp [Fin.sum_univ_four, lam]
          ring
        have hlam_zero : ∃ i₀ : Fin 4, lam i₀ = 0 := by
          by_cases h0 : v 0 = 0
          · exact ⟨1, by simp [lam, h0]⟩
          · by_cases h1 : v 1 = 0
            · exact ⟨2, by simp [lam, h1]⟩
            · by_cases h2 : v 2 = 0
              · exact ⟨3, by simp [lam, h2]⟩
              · by_cases h3 : v 0 + v 1 + v 2 = 1
                · exact ⟨0, by simp [lam]; linarith⟩
                · exfalso
                  apply hv_open
                  exact ⟨lt_of_le_of_ne hv0 (Ne.symm h0),
                    lt_of_le_of_ne hv1 (Ne.symm h1),
                    lt_of_le_of_ne hv2 (Ne.symm h2),
                    lt_of_le_of_ne hvsum h3⟩
        obtain ⟨i₀, hi₀⟩ := hlam_zero
        have hu_comb : (1 - r₂) • wtBary3 + r₂ • v =
            ∑ j : Fin 4, lam j • wtHomTetVert r₂ j := by
          ext k
          fin_cases k <;>
            simp [Fin.sum_univ_four, lam, wtHomTetVert, BraidClosure.mkR3] <;>
            ring
        have hemb_comb : zhStdTetEmbed W₁₁.n t₀ ((1 - r₂) • wtBary3 + r₂ • v) =
            ∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
          rw [hu_comb]
          ext m
          simp [zhStdTetEmbed, zhTetBaryComb, Fin.sum_univ_four, lam]
          ring
        have hShell_v2 := hShell_M2.2.2.2.1
        have hShell_Smid := hShell_M2.2.2.2.2.2.1
        let w' : Fin M₂_ext.n → ℝ := ∑ j : Fin 4, lam j • Pi.single (v_r2₂ j) (1 : ℝ)
        have hw'_Smid : w' ∈ S_mid₂ := by
          rw [hShell_Smid, Set.mem_iUnion]
          refine ⟨i₀, ?_, ?_, ?_⟩
          · intro m
            simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_nonneg fun j _ => mul_nonneg (hlam_nonneg j) ?_
            by_cases hjm : m = v_r2₂ j <;> simp [hjm]
          · have h1 : ∑ m : Fin M₂_ext.n, w' m =
                ∑ m : Fin M₂_ext.n, ∑ j : Fin 4,
                  lam j * (Pi.single (v_r2₂ j) (1 : ℝ) : Fin M₂_ext.n → ℝ) m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [h1, Finset.sum_comm]
            have h2 : ∀ j : Fin 4,
                (∑ m : Fin M₂_ext.n,
                  lam j * (Pi.single (v_r2₂ j) (1 : ℝ) : Fin M₂_ext.n → ℝ) m) = lam j := by
              intro j
              rw [Finset.sum_eq_single (v_r2₂ j)]
              · simp
              · intro m _ hm
                rw [Pi.single_eq_of_ne hm, mul_zero]
              · intro h_abs
                exact absurd (Finset.mem_univ _) h_abs
            simp_rw [h2]
            exact hlam_sum
          · intro m hm_not
            simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j = i₀
            · rw [hj, hi₀, zero_mul]
            · have hne_m : m ≠ v_r2₂ j := by
                intro heq
                apply hm_not
                exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, heq.symm⟩
              simp [Pi.single_eq_of_ne hne_m]
        have hι_w' : ι₂_ext w' = ι₂_ext w := by
          calc ι₂_ext w'
              = ∑ j : Fin 4, lam j • ι₂_ext (Pi.single (v_r2₂ j) (1 : ℝ)) := by
                simp only [w', map_sum, map_smul]
            _ = ∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hShell_v2 j]
            _ = zhStdTetEmbed W₁₁.n t₀ ((1 - r₂) • wtBary3 + r₂ • v) := hemb_comb.symm
            _ = ι₂_ext w := hu_eq
        apply hNotInBdryImg
        rw [hBdry_M2]
        exact ⟨w', Or.inr hw'_Smid, hι_w'⟩

  obtain ⟨e_sph, he_sph_props, he_sph_disj, he_sph_cov⟩ :=
    cut2ep_sphere_cup_gluing_and_shell_bicollars hDiskParam hSphParam
      W₁₁ M₂_ext t₀ ι₂_ext K_comp r₃ c₁ δ h_ext ψ_ext m_sph S_sph ι_sph₂
      hFC1_M2 hInj_ι2 hδ_pos hComp_Kcomp hW11_sub hM2_sub_W11 hDisj_int_Kcomp
      hSph hLid

  exact ⟨δ, K', ι_K', T_K'_m, T_K'_p, h', ψ', y₂', vMap,
    M₂_ext, ι₂_ext, T_mer, S_mid₂, v_r2₂, v_r3₂, ψ_ext, e_sph,
    hExc, he_sph_props, he_sph_disj, he_sph_cov⟩

