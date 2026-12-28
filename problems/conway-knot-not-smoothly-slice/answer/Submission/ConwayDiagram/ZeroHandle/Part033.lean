import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_kst_carrier_bij_and_star_lift_criteria : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) →
      (∀ v : Fin M.n, u v ≠ c) →
      (∃ w₀ ∈ M.carrier, c < pecsLinEval u w₀) →
      M_cut.tets ≠ [] ∧
      (M_cut.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ M_cut.tets, (zhTetFinset t').card = 4) ∧
      (∀ z : Fin M_cut.n, ∃ t' ∈ M_cut.tets, z ∈ zhTetFinset t') ∧
      (∀ t' ∈ M_cut.tets, ∃ t ∈ M.tets,
        π_cut '' zhSimplexCarrier M_cut.n (zhTetFinset t') ⊆
          zhSimplexCarrier M.n (zhTetFinset t)) ∧
      Set.InjOn π_cut M_cut.carrier ∧
      π_cut '' M_cut.carrier = {w ∈ M.carrier | c ≤ pecsLinEval u w} ∧
      (∀ z : Fin M_cut.n, kstIsCut M u c z = false →
        ∃ b : Fin M.n,
          c < u b ∧
          π_cut (Pi.single z 1) = Pi.single b 1 ∧
          (∀ w' ∈ M_cut.closedStar z, ∃ t ∈ M.tets,
            b ∈ zhTetFinset t ∧ π_cut w' ∈ zhSimplexCarrier M.n (zhTetFinset t)) ∧
          (∀ t ∈ M.tets, b ∈ zhTetFinset t → (∀ x ∈ zhTetFinset t, c < u x) →
            ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
              ∃ w' ∈ M_cut.closedStar z, π_cut w' = w) ∧
          (∀ t ∈ M.tets, b ∈ zhTetFinset t →
            ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
              (∑ x : Fin M.n, w x * max 0 (c - u x)) < w b * (u b - c) →
              ∃ w' ∈ M_cut.closedStar z, π_cut w' = w)) ∧
      (∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        ∃ a b : Fin M.n,
          u a < c ∧ c < u b ∧
          (∃ t₀ ∈ M.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) ∧
          π_cut (Pi.single z 1) =
            ((u b - c) / (u b - u a)) • (Pi.single a 1 : Fin M.n → ℝ) +
            ((c - u a) / (u b - u a)) • (Pi.single b 1 : Fin M.n → ℝ) ∧
          (∀ w' ∈ M_cut.closedStar z, ∃ t ∈ M.tets,
            a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
            π_cut w' ∈ zhSimplexCarrier M.n (zhTetFinset t)) ∧
          (∀ t ∈ M.tets, a ∈ zhTetFinset t → b ∈ zhTetFinset t →
            ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
              c ≤ pecsLinEval u w →
              (∑ x ∈ zhTetFinset t \ {a, b}, w x * |u x - c|) <
                min (w a * (c - u a)) (w b * (u b - c)) →
              ∃ w' ∈ M_cut.closedStar z, π_cut w' = w)) :=
by
  intro M u c
  dsimp only [ZHCombMan3.carrier, ZHCombMan3.closedStar, kstCutMan, kstIotaCarr]
  intro hNodup hCard4 hNoOrph hAv hSuper

  have hFU_sing4 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀} : Finset α) ∪ ({x₁} ∪ ({x₂} ∪ {x₃})) = {x₀, x₁, x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃; ext v; simp; try tauto
  have hFU_31_bi : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b : α),
      ({a₀, b} : Finset α) ∪ ({a₁, b} ∪ ({a₂, b} ∪ {b})) = {a₀, a₁, a₂, b} := by
    intro α _ a₀ a₁ a₂ b; ext v; simp; try tauto
  have hFU_13_1 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({a, b₀} : Finset α) ∪ ({a, b₁} ∪ ({a, b₂} ∪ {b₂})) = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto
  have hFU_13_2 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({a, b₀} : Finset α) ∪ ({a, b₁} ∪ ({b₂} ∪ {b₁})) = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto
  have hFU_13_3 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({a, b₀} : Finset α) ∪ ({b₀} ∪ ({b₁} ∪ {b₂})) = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto
  have hFU_22_1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₁, b₀} ∪ ({b₀} ∪ {b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto
  have hFU_22_2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₁, b₀} ∪ ({b₁} ∪ {a₁, b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto
  have hFU_22_3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₀, b₁} ∪ ({a₁, b₁} ∪ {b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto
  have hFU_split31 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b : α),
      ({a₀, a₁, a₂, b} : Finset α) = {a₀, a₁, a₂} ∪ {b} := by
    intro α _ a₀ a₁ a₂ b; ext v; simp; try tauto
  have hFU_split13 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({a, b₀, b₁, b₂} : Finset α) = {a} ∪ {b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto
  have hFU_split22 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, a₁, b₀, b₁} : Finset α) = {a₀, a₁} ∪ {b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto
  have hListFU_13 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ([a] : List α).toFinset ∪ ([b₀, b₁, b₂] : List α).toFinset = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext v; simp; try tauto
  have hListFU_22 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ([a₀, a₁] : List α).toFinset ∪ ([b₀, b₁] : List α).toFinset = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext v; simp; try tauto

  let E_cut := kstCutEdges M u c
  let V_orig := kstOrigVerts M u c
  let n_cut := E_cut.length
  let N₀ := kstNumVerts M u c
  let L_carr : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
    Fintype.linearCombination ℝ (kstVertCarrier M u c)

  have hOrigBound : ∀ {z : Fin N₀}, ¬ z.val < n_cut → z.val - n_cut < V_orig.length := by
    intro z hnc
    have hlt : z.val < n_cut + V_orig.length := z.isLt
    omega

  have hDivInj : ∀ {x y d : ℝ}, d ≠ 0 → x / d = y / d → x = y := by
    intro x y d hd h
    have h1 : (x / d) * d = (y / d) * d := congrArg (· * d) h
    field_simp [hd] at h1
    linarith

  have hDivMul : ∀ (x d : ℝ), d ≠ 0 → (x / d) * d = x := by
    intro x d hd
    field_simp [hd]

  have hDecEq : ∀ (P : Prop), (@decide P (Classical.propDecidable _) = true) ↔ P :=
    fun P => @decide_eq_true_iff P (Classical.propDecidable P)

  have hSumSingle : ∀ (b : Fin M.n), ∑ i : Fin M.n, (Pi.single b (1 : ℝ) : Fin M.n → ℝ) i = 1 := by
    intro b
    rw [Finset.sum_eq_single b (fun i _ hi => Pi.single_eq_of_ne hi 1)
      (fun hb => absurd (Finset.mem_univ b) hb), Pi.single_eq_same]

  have hEvalSingle : ∀ (b : Fin M.n), pecsLinEval u (Pi.single b (1 : ℝ)) = u b := by
    intro b
    unfold pecsLinEval
    rw [Finset.sum_eq_single b (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun hb => absurd (Finset.mem_univ b) hb), Pi.single_eq_same, mul_one]

  have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    ext x
    cases posPar <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hCard4_of_ne : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ({x₀, x₁, x₂, x₃} : Finset α).card = 4 := by
    intro α _ x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
    simp [h01, h02, h03, h12, h13, h23]

  have hNe_of_card4 : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ : α},
      ({x₀, x₁, x₂, x₃} : Finset α).card = 4 →
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    intro α _ x₀ x₁ x₂ x₃ hc4
    have hle3 : ∀ (a b d : α), ({a, b, d} : Finset α).card ≤ 3 := by
      intro a b d
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h
      have hsub : ({x₀, x₀, x₂, x₃} : Finset α) = {x₀, x₂, x₃} := by ext z; simp
      rw [hsub] at hc4; have := hle3 x₀ x₂ x₃; omega
    · intro h; subst h
      have hsub : ({x₀, x₁, x₀, x₃} : Finset α) = {x₀, x₁, x₃} := by ext z; simp; tauto
      rw [hsub] at hc4; have := hle3 x₀ x₁ x₃; omega
    · intro h; subst h
      have hsub : ({x₀, x₁, x₂, x₀} : Finset α) = {x₀, x₁, x₂} := by ext z; simp; tauto
      rw [hsub] at hc4; have := hle3 x₀ x₁ x₂; omega
    · intro h; subst h
      have hsub : ({x₀, x₁, x₁, x₃} : Finset α) = {x₀, x₁, x₃} := by ext z; simp
      rw [hsub] at hc4; have := hle3 x₀ x₁ x₃; omega
    · intro h; subst h
      have hsub : ({x₀, x₁, x₂, x₁} : Finset α) = {x₀, x₁, x₂} := by ext z; simp; tauto
      rw [hsub] at hc4; have := hle3 x₀ x₁ x₂; omega
    · intro h; subst h
      have hsub : ({x₀, x₁, x₂, x₂} : Finset α) = {x₀, x₁, x₂} := by ext z; simp
      rw [hsub] at hc4; have := hle3 x₀ x₁ x₂; omega

  have hSum4 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α) (f : α → ℝ),
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ∑ x ∈ ({x₀, x₁, x₂, x₃} : Finset α), f x = f x₀ + f x₁ + f x₂ + f x₃ := by
    intro α _ x₀ x₁ x₂ x₃ f h01 h02 h03 h12 h13 h23
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_pair h23]
    ring

  
  have hFindFin : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
      (x : α) (i : Fin l.length),
      kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
    intro α _ l hl x i
    unfold kstFindFin
    constructor
    · intro h
      have hp := @List.find?_some _ (fun j : Fin l.length => l[j.val]'j.isLt == x) _ _ h
      exact beq_iff_eq.mp hp
    · intro h
      cases hfind : (List.finRange l.length).find? (fun j : Fin l.length => l[j.val]'j.isLt == x) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfind i (List.mem_finRange i) (beq_iff_eq.mpr h)
      | some j =>
        have hp := @List.find?_some _ (fun k : Fin l.length => l[k.val]'k.isLt == x) _ _ hfind
        have hj : l[j.val]'j.isLt = x := beq_iff_eq.mp hp
        have hij : j.val = i.val := (hl.getElem_inj_iff).mp (hj.trans h.symm)
        exact congrArg some (Fin.ext hij)

  have hFindFin_of_mem : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {x : α},
      x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i := by
    intro α _ l hl x hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, hk⟩, (hFindFin hl x ⟨k, hk⟩).mpr hget⟩

  have hVorig_nodup : V_orig.Nodup := (List.nodup_finRange M.n).filter _

  have hVorig_mem : ∀ b : Fin M.n, b ∈ V_orig ↔ c < u b := by
    intro b
    dsimp only [V_orig, kstOrigVerts]
    rw [List.mem_filter, hDecEq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange b, h⟩⟩

  have hProd_nodup :
      ((List.finRange M.n).flatMap fun a => (List.finRange M.n).map fun b => (a, b)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange M.n)).imp ?_
    intro a₁ a₂ hne x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

  have hEcut_nodup : E_cut.Nodup := hProd_nodup.filter _

  have hEcut_mem : ∀ ab : Fin M.n × Fin M.n,
      ab ∈ E_cut ↔
        (u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) := by
    intro ab
    dsimp only [E_cut, kstCutEdges]
    rw [List.mem_filter, hDecEq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [List.mem_flatMap]
    exact ⟨ab.1, List.mem_finRange ab.1,
      List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, Prod.eta ab⟩⟩

  have hCutIdx_iff : ∀ (ab : Fin M.n × Fin M.n) (z : Fin N₀),
      kstCutIdx M u c ab = some z ↔ ∃ h : z.val < n_cut, E_cut[z.val]'h = ab := by
    intro ab z
    unfold kstCutIdx
    constructor
    · intro h
      cases hff : kstFindFin E_cut ab with
      | none => rw [hff] at h; cases h
      | some i =>
        rw [hff] at h
        injection h with hz_eq
        have hval : i.val = z.val := congrArg Fin.val hz_eq
        have hz_lt : z.val < n_cut := hval ▸ i.isLt
        have hget : E_cut[i.val]'i.isLt = ab := (hFindFin hEcut_nodup ab i).mp hff
        exact ⟨hz_lt, by simpa [hval] using hget⟩
    · rintro ⟨hz, hget⟩
      have hff : kstFindFin E_cut ab = some ⟨z.val, hz⟩ :=
        (hFindFin hEcut_nodup ab ⟨z.val, hz⟩).mpr hget
      rw [hff]

  have hCutIdx_of_mem : ∀ ab ∈ E_cut, ∃ z : Fin N₀, kstCutIdx M u c ab = some z := by
    intro ab hab
    obtain ⟨i, hi⟩ := hFindFin_of_mem hEcut_nodup hab
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, ?_⟩
    unfold kstCutIdx
    rw [hi]

  have hOrigIdx_iff : ∀ (b : Fin M.n) (z : Fin N₀),
      kstOrigIdx M u c b = some z ↔
        ∃ (hnc : ¬ z.val < n_cut) (h' : z.val - n_cut < V_orig.length),
          V_orig[z.val - n_cut]'h' = b := by
    intro b z
    unfold kstOrigIdx
    constructor
    · intro h
      cases hff : kstFindFin V_orig b with
      | none => rw [hff] at h; cases h
      | some j =>
        rw [hff] at h
        injection h with hz_eq
        have hval : n_cut + j.val = z.val := congrArg Fin.val hz_eq
        have hnc : ¬ z.val < n_cut := by omega
        have hsub : z.val - n_cut = j.val := by omega
        have h' : z.val - n_cut < V_orig.length := hsub ▸ j.isLt
        have hget : V_orig[j.val]'j.isLt = b := (hFindFin hVorig_nodup b j).mp hff
        exact ⟨hnc, h', by simpa [hsub] using hget⟩
    · rintro ⟨hnc, h', hget⟩
      have hff : kstFindFin V_orig b = some ⟨z.val - n_cut, h'⟩ :=
        (hFindFin hVorig_nodup b ⟨z.val - n_cut, h'⟩).mpr hget
      rw [hff]
      dsimp only
      congr 1
      apply Fin.ext
      change n_cut + (z.val - n_cut) = z.val
      omega

  have hOrigIdx_of_mem : ∀ b ∈ V_orig, ∃ z : Fin N₀, kstOrigIdx M u c b = some z := by
    intro b hb
    obtain ⟨j, hj⟩ := hFindFin_of_mem hVorig_nodup hb
    refine ⟨⟨n_cut + j.val, Nat.add_lt_add_left j.isLt _⟩, ?_⟩
    unfold kstOrigIdx
    rw [hj]

  
  obtain ⟨suppRaw, hSupp_inj, hSupp_of_cut, hSupp_of_orig, hSupp_isCut_false,
      hSupp_isCut_true, hSupp_sub_dich, hVC_props⟩ :
      ∃ suppRaw : Fin N₀ → Finset (Fin M.n),
        Function.Injective suppRaw ∧
        (∀ (ab : Fin M.n × Fin M.n) (z : Fin N₀),
          kstCutIdx M u c ab = some z → suppRaw z = {ab.1, ab.2}) ∧
        (∀ (b : Fin M.n) (z : Fin N₀),
          kstOrigIdx M u c b = some z → suppRaw z = {b}) ∧
        (∀ z : Fin N₀, kstIsCut M u c z = false →
          ∃ b : Fin M.n,
            c < u b ∧
            kstOrigIdx M u c b = some z ∧
            suppRaw z = {b} ∧
            kstVertCarrier M u c z = Pi.single b 1) ∧
        (∀ z : Fin N₀, kstIsCut M u c z = true →
          ∃ a b : Fin M.n,
            u a < c ∧ c < u b ∧
            (∃ t₀ ∈ M.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) ∧
            kstCutIdx M u c (a, b) = some z ∧
            suppRaw z = {a, b} ∧
            kstVertCarrier M u c z =
              ((u b - c) / (u b - u a)) • (Pi.single a 1 : Fin M.n → ℝ) +
              ((c - u a) / (u b - u a)) • (Pi.single b 1 : Fin M.n → ℝ)) ∧
        (∀ (z : Fin N₀) (s : Finset (Fin M.n)), suppRaw z ⊆ s →
          (∃ a b : Fin M.n, a ∈ s ∧ b ∈ s ∧ u a < c ∧ c < u b ∧
            kstCutIdx M u c (a, b) = some z) ∨
          (∃ b : Fin M.n, b ∈ s ∧ c < u b ∧ kstOrigIdx M u c b = some z)) ∧
        (∀ z : Fin N₀,
          (∀ v : Fin M.n, 0 ≤ kstVertCarrier M u c z v) ∧
          (∑ v : Fin M.n, kstVertCarrier M u c z v = 1) ∧
          (∀ v : Fin M.n, v ∉ suppRaw z → kstVertCarrier M u c z v = 0) ∧
          c ≤ pecsLinEval u (kstVertCarrier M u c z)) := by
    let sr : Fin N₀ → Finset (Fin M.n) := fun z =>
      if hz : z.val < n_cut then
        let ab := E_cut[z.val]'hz
        {ab.1, ab.2}
      else
        have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        {V_orig[z.val - n_cut]'h'}
    refine ⟨sr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z₁ z₂ hEq
      by_cases hz₁ : z₁.val < n_cut <;> by_cases hz₂ : z₂.val < n_cut
      · dsimp only [sr] at hEq
        rw [dif_pos hz₁, dif_pos hz₂] at hEq
        set ab₁ := E_cut[z₁.val]'hz₁
        set ab₂ := E_cut[z₂.val]'hz₂
        rcases (hEcut_mem ab₁).mp (List.getElem_mem hz₁) with ⟨ha₁, hb₁, _⟩
        rcases (hEcut_mem ab₂).mp (List.getElem_mem hz₂) with ⟨ha₂, hb₂, _⟩
        have ha₁_in : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by
          rw [← hEq]; simp
        have hb₁_in : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by
          rw [← hEq]; simp
        have ha_eq : ab₁.1 = ab₂.1 := by
          rcases Finset.mem_insert.mp ha₁_in with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at ha₁; exfalso; linarith
        have hb_eq : ab₁.2 = ab₂.2 := by
          rcases Finset.mem_insert.mp hb₁_in with h | h
          · rw [h] at hb₁; exfalso; linarith
          · exact Finset.mem_singleton.mp h
        have hab_eq : ab₁ = ab₂ := Prod.ext ha_eq hb_eq
        exact Fin.ext ((hEcut_nodup.getElem_inj_iff).mp hab_eq)
      · exfalso
        dsimp only [sr] at hEq
        rw [dif_pos hz₁, dif_neg hz₂] at hEq
        set ab₁ := E_cut[z₁.val]'hz₁
        rcases (hEcut_mem ab₁).mp (List.getElem_mem hz₁) with ⟨ha₁, hb₁, _⟩
        have h1 : ab₁.1 ∈ ({ab₁.1, ab₁.2} : Finset (Fin M.n)) := by simp
        have h2 : ab₁.2 ∈ ({ab₁.1, ab₁.2} : Finset (Fin M.n)) := by simp
        rw [hEq] at h1 h2
        have heq12 : ab₁.1 = ab₁.2 :=
          (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
        rw [heq12] at ha₁; linarith
      · exfalso
        dsimp only [sr] at hEq
        rw [dif_neg hz₁, dif_pos hz₂] at hEq
        set ab₂ := E_cut[z₂.val]'hz₂
        rcases (hEcut_mem ab₂).mp (List.getElem_mem hz₂) with ⟨ha₂, hb₂, _⟩
        have h1 : ab₂.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by simp
        have h2 : ab₂.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by simp
        rw [← hEq] at h1 h2
        have heq12 : ab₂.1 = ab₂.2 :=
          (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
        rw [heq12] at ha₂; linarith
      · dsimp only [sr] at hEq
        rw [dif_neg hz₁, dif_neg hz₂] at hEq
        have hb_eq := Finset.singleton_injective hEq
        have hidx_eq := (hVorig_nodup.getElem_inj_iff).mp hb_eq
        apply Fin.ext
        omega
    · intro ab z h
      rcases (hCutIdx_iff ab z).mp h with ⟨hz, hget⟩
      dsimp only [sr]
      rw [dif_pos hz, hget]
    · intro b z h
      rcases (hOrigIdx_iff b z).mp h with ⟨hnc, h', hget⟩
      dsimp only [sr]
      rw [dif_neg hnc]
      congr 1
    · intro z hCutF
      have hnc : ¬ z.val < n_cut := by
        simpa [kstIsCut, n_cut, E_cut] using hCutF
      have h' : z.val - n_cut < V_orig.length := hOrigBound hnc
      let b := V_orig[z.val - n_cut]'h'
      have hb_gt : c < u b := (hVorig_mem b).mp (List.getElem_mem h')
      have hOrig_z : kstOrigIdx M u c b = some z :=
        (hOrigIdx_iff b z).mpr ⟨hnc, h', rfl⟩
      refine ⟨b, hb_gt, hOrig_z, ?_, ?_⟩
      · dsimp only [sr]; rw [dif_neg hnc]
      · unfold kstVertCarrier; rw [dif_neg hnc]
    · intro z hCutT
      have hz : z.val < n_cut := by
        simpa [kstIsCut, n_cut, E_cut] using hCutT
      let ab := E_cut[z.val]'hz
      rcases (hEcut_mem ab).mp (List.getElem_mem hz) with ⟨ha_lt, hb_gt, ht₀_ex⟩
      have hCut_z : kstCutIdx M u c (ab.1, ab.2) = some z :=
        (hCutIdx_iff (ab.1, ab.2) z).mpr ⟨hz, Prod.eta ab⟩
      refine ⟨ab.1, ab.2, ha_lt, hb_gt, ht₀_ex, hCut_z, ?_, ?_⟩
      · dsimp only [sr]; rw [dif_pos hz]
      · unfold kstVertCarrier; rw [dif_pos hz]
    · intro z s hsub
      by_cases hz : z.val < n_cut
      · left
        let ab := E_cut[z.val]'hz
        rcases (hEcut_mem ab).mp (List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
        have hsr : sr z = {ab.1, ab.2} := by dsimp only [sr]; rw [dif_pos hz]
        rw [hsr] at hsub
        exact ⟨ab.1, ab.2, hsub (by simp), hsub (by simp), ha_lt, hb_gt,
          (hCutIdx_iff (ab.1, ab.2) z).mpr ⟨hz, Prod.eta ab⟩⟩
      · right
        have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        let b := V_orig[z.val - n_cut]'h'
        have hb_gt : c < u b := (hVorig_mem b).mp (List.getElem_mem h')
        have hsr : sr z = {b} := by dsimp only [sr]; rw [dif_neg hz]
        rw [hsr] at hsub
        exact ⟨b, hsub (by simp), hb_gt, (hOrigIdx_iff b z).mpr ⟨hz, h', rfl⟩⟩
    · intro z
      by_cases hz : z.val < n_cut
      · let ab := E_cut[z.val]'hz
        rcases (hEcut_mem ab).mp (List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
        have hsr : sr z = {ab.1, ab.2} := by dsimp only [sr]; rw [dif_pos hz]
        have hvc : kstVertCarrier M u c z =
            ((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
            ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ) := by
          unfold kstVertCarrier; rw [dif_pos hz]
        have hden_pos : 0 < u ab.2 - u ab.1 := by linarith
        have hc1_nn : 0 ≤ (u ab.2 - c) / (u ab.2 - u ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden_pos)
        have hc2_nn : 0 ≤ (c - u ab.1) / (u ab.2 - u ab.1) :=
          div_nonneg (by linarith) (le_of_lt hden_pos)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v
          rw [hvc, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          have hs1 : 0 ≤ (Pi.single ab.1 (1 : ℝ) : Fin M.n → ℝ) v := by
            by_cases h : v = ab.1
            · subst h; simp
            · rw [Pi.single_eq_of_ne h]
          have hs2 : 0 ≤ (Pi.single ab.2 (1 : ℝ) : Fin M.n → ℝ) v := by
            by_cases h : v = ab.2
            · subst h; simp
            · rw [Pi.single_eq_of_ne h]
          exact add_nonneg (mul_nonneg hc1_nn hs1) (mul_nonneg hc2_nn hs2)
        · rw [hvc]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSumSingle, mul_one]
          field_simp [ne_of_gt hden_pos]
          ring
        · intro v hv
          rw [hsr] at hv
          have hva : v ≠ ab.1 := fun h => hv (by simp [h])
          have hvb : v ≠ ab.2 := fun h => hv (by simp [h])
          rw [hvc, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.single_eq_of_ne hva, Pi.single_eq_of_ne hvb]
          simp
        · rw [hvc]
          have hlin : pecsLinEval u
              (((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 (1 : ℝ) +
               ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 (1 : ℝ)) =
              ((u ab.2 - c) / (u ab.2 - u ab.1)) * pecsLinEval u (Pi.single ab.1 (1 : ℝ)) +
              ((c - u ab.1) / (u ab.2 - u ab.1)) * pecsLinEval u (Pi.single ab.2 (1 : ℝ)) := by
            unfold pecsLinEval
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
            congr 1 <;>
              (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring)
          rw [hlin, hEvalSingle, hEvalSingle]
          have heq_c :
              (u ab.2 - c) / (u ab.2 - u ab.1) * u ab.1 +
              (c - u ab.1) / (u ab.2 - u ab.1) * u ab.2 = c := by
            field_simp [ne_of_gt hden_pos]
            ring
          linarith
      · have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        let b := V_orig[z.val - n_cut]'h'
        have hb_gt : c < u b := (hVorig_mem b).mp (List.getElem_mem h')
        have hsr : sr z = {b} := by dsimp only [sr]; rw [dif_neg hz]
        have hvc : kstVertCarrier M u c z = Pi.single b (1 : ℝ) := by
          unfold kstVertCarrier; rw [dif_neg hz]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v
          rw [hvc]
          by_cases h : v = b
          · subst h; simp
          · rw [Pi.single_eq_of_ne h]
        · rw [hvc]; exact hSumSingle b
        · intro v hv
          rw [hsr, Finset.mem_singleton] at hv
          rw [hvc, Pi.single_eq_of_ne hv]
        · rw [hvc, hEvalSingle]; linarith

  have hbiU4 : ∀ (x₀ x₁ x₂ x₃ : Fin N₀),
      ({x₀, x₁, x₂, x₃} : Finset (Fin N₀)).biUnion suppRaw =
        suppRaw x₀ ∪ (suppRaw x₁ ∪ (suppRaw x₂ ∪ suppRaw x₃)) := by
    intro x₀ x₁ x₂ x₃
    ext v
    simp

  
  have hPrism6 : ∀ (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool) (s : Finset (Fin M.n)),
      suppRaw B₀ ≠ suppRaw B₁ → suppRaw B₀ ≠ suppRaw B₂ → suppRaw B₀ ≠ suppRaw T₀ →
      suppRaw B₀ ≠ suppRaw T₁ → suppRaw B₀ ≠ suppRaw T₂ →
      suppRaw B₁ ≠ suppRaw B₂ → suppRaw B₁ ≠ suppRaw T₀ → suppRaw B₁ ≠ suppRaw T₁ →
      suppRaw B₁ ≠ suppRaw T₂ →
      suppRaw B₂ ≠ suppRaw T₀ → suppRaw B₂ ≠ suppRaw T₁ → suppRaw B₂ ≠ suppRaw T₂ →
      suppRaw T₀ ≠ suppRaw T₁ → suppRaw T₀ ≠ suppRaw T₂ →
      suppRaw T₁ ≠ suppRaw T₂ →
      suppRaw B₀ ∪ (suppRaw B₁ ∪ (suppRaw B₂ ∪ suppRaw T₂)) = s →
      suppRaw B₀ ∪ (suppRaw B₁ ∪ (suppRaw T₂ ∪ suppRaw T₁)) = s →
      suppRaw B₀ ∪ (suppRaw T₀ ∪ (suppRaw T₁ ∪ suppRaw T₂)) = s →
      let L := kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
      (L.map zhTetFinset).Nodup ∧
      (∀ τ ∈ L,
        (zhTetFinset τ).card = 4 ∧
        (zhTetFinset τ).biUnion suppRaw = s ∧
        (zhTetFinset τ = {B₀, B₁, B₂, T₂} ∨
         zhTetFinset τ = {B₀, B₁, T₂, T₁} ∨
         zhTetFinset τ = {B₀, T₀, T₁, T₂})) ∧
      (∀ z ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin N₀)),
        ∃ τ ∈ L, z ∈ zhTetFinset τ) := by
    intro B₀ B₁ B₂ T₀ T₁ T₂ posPar s
      hs01 hs02 hs03 hs04 hs05 hs12 hs13 hs14 hs15 hs23 hs24 hs25 hs34 hs35 hs45
      hu1 hu2 hu3
    have h01 : B₀ ≠ B₁ := fun h => hs01 (congrArg suppRaw h)
    have h02 : B₀ ≠ B₂ := fun h => hs02 (congrArg suppRaw h)
    have h03 : B₀ ≠ T₀ := fun h => hs03 (congrArg suppRaw h)
    have h04 : B₀ ≠ T₁ := fun h => hs04 (congrArg suppRaw h)
    have h05 : B₀ ≠ T₂ := fun h => hs05 (congrArg suppRaw h)
    have h12 : B₁ ≠ B₂ := fun h => hs12 (congrArg suppRaw h)
    have h13 : B₁ ≠ T₀ := fun h => hs13 (congrArg suppRaw h)
    have h14 : B₁ ≠ T₁ := fun h => hs14 (congrArg suppRaw h)
    have h15 : B₁ ≠ T₂ := fun h => hs15 (congrArg suppRaw h)
    have h23 : B₂ ≠ T₀ := fun h => hs23 (congrArg suppRaw h)
    have h24 : B₂ ≠ T₁ := fun h => hs24 (congrArg suppRaw h)
    have h25 : B₂ ≠ T₂ := fun h => hs25 (congrArg suppRaw h)
    have h34 : T₀ ≠ T₁ := fun h => hs34 (congrArg suppRaw h)
    have h35 : T₀ ≠ T₂ := fun h => hs35 (congrArg suppRaw h)
    have h45 : T₁ ≠ T₂ := fun h => hs45 (congrArg suppRaw h)
    dsimp only [kstPrism3]
    have hf1 : zhTetFinset (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = {B₀, B₁, B₂, T₂} := by
      rw [hOrientFinset]; rfl
    have hf2 : zhTetFinset (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = {B₀, B₁, T₂, T₁} := by
      rw [hOrientFinset]; rfl
    have hf3 : zhTetFinset (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = {B₀, T₀, T₁, T₂} := by
      rw [hOrientFinset]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map, hf1, hf2, hf3, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro heq
        have hm : B₂ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N₀)) := by simp
        rw [heq] at hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact h02 h.symm
        · rcases Finset.mem_insert.mp h with h | h
          · exact h12 h.symm
          · rcases Finset.mem_insert.mp h with h | h
            · exact h25 h
            · exact h24 (Finset.mem_singleton.mp h)
      · intro heq
        have hm : B₂ ∈ ({B₀, B₁, B₂, T₂} : Finset (Fin N₀)) := by simp
        rw [heq] at hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact h02 h.symm
        · rcases Finset.mem_insert.mp h with h | h
          · exact h23 h
          · rcases Finset.mem_insert.mp h with h | h
            · exact h24 h
            · exact h25 (Finset.mem_singleton.mp h)
      · intro heq
        have hm : B₁ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N₀)) := by simp
        rw [heq] at hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact h01 h.symm
        · rcases Finset.mem_insert.mp h with h | h
          · exact h13 h
          · rcases Finset.mem_insert.mp h with h | h
            · exact h14 h
            · exact h15 (Finset.mem_singleton.mp h)
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with hτ | hτ | hτ
      · rw [hτ, hf1]
        exact ⟨hCard4_of_ne B₀ B₁ B₂ T₂ h01 h02 h05 h12 h15 h25,
          (hbiU4 B₀ B₁ B₂ T₂).trans hu1, Or.inl rfl⟩
      · rw [hτ, hf2]
        exact ⟨hCard4_of_ne B₀ B₁ T₂ T₁ h01 h05 h04 h15 h14 h45.symm,
          (hbiU4 B₀ B₁ T₂ T₁).trans hu2, Or.inr (Or.inl rfl)⟩
      · rw [hτ, hf3]
        exact ⟨hCard4_of_ne B₀ T₀ T₁ T₂ h03 h04 h05 h34 h35 h45,
          (hbiU4 B₀ T₀ T₁ T₂).trans hu3, Or.inr (Or.inr rfl)⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz | hz
      · rw [hz]; exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp, by rw [hf1]; simp⟩
      · rw [hz]; exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp, by rw [hf1]; simp⟩
      · rw [hz]; exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp, by rw [hf1]; simp⟩
      · rw [hz]; exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp, by rw [hf3]; simp⟩
      · rw [hz]; exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar, by simp, by rw [hf3]; simp⟩
      · rw [hz]; exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar, by simp, by rw [hf1]; simp⟩

  
  have hSplitAB : ∀ t ∈ M.tets,
      let s := zhTetFinset t
      ((∀ x ∈ s, u x < c) ∧ kstEmitTets M u c t = []) ∨
      ((∀ y ∈ s, c < u y) ∧
        ∃ z₀ z₁ z₂ z₃ : Fin N₀,
          kstOrigIdx M u c t.1 = some z₀ ∧
          kstOrigIdx M u c t.2.1 = some z₁ ∧
          kstOrigIdx M u c t.2.2.1 = some z₂ ∧
          kstOrigIdx M u c t.2.2.2 = some z₃ ∧
          kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)]) ∨
      (∃ (a₀ a₁ a₂ b : Fin M.n) (e₀ e₁ e₂ zb : Fin N₀) (posPar : Bool),
        a₀ < a₁ ∧ a₁ < a₂ ∧ s = {a₀, a₁, a₂, b} ∧
        u a₀ < c ∧ u a₁ < c ∧ u a₂ < c ∧ c < u b ∧
        kstCutIdx M u c (a₀, b) = some e₀ ∧
        kstCutIdx M u c (a₁, b) = some e₁ ∧
        kstCutIdx M u c (a₂, b) = some e₂ ∧
        kstOrigIdx M u c b = some zb ∧
        kstEmitTets M u c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar]) ∨
      (∃ (a b₀ b₁ b₂ : Fin M.n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
        b₀ < b₁ ∧ b₁ < b₂ ∧ s = {a, b₀, b₁, b₂} ∧
        u a < c ∧ c < u b₀ ∧ c < u b₁ ∧ c < u b₂ ∧
        kstCutIdx M u c (a, b₀) = some B₀ ∧
        kstCutIdx M u c (a, b₁) = some B₁ ∧
        kstCutIdx M u c (a, b₂) = some B₂ ∧
        kstOrigIdx M u c b₀ = some T₀ ∧
        kstOrigIdx M u c b₁ = some T₁ ∧
        kstOrigIdx M u c b₂ = some T₂ ∧
        kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∨
      (∃ (a₀ a₁ b₀ b₁ : Fin M.n) (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
        a₀ < a₁ ∧ b₀ < b₁ ∧ s = {a₀, a₁, b₀, b₁} ∧
        u a₀ < c ∧ u a₁ < c ∧ c < u b₀ ∧ c < u b₁ ∧
        kstCutIdx M u c (a₀, b₀) = some B₀ ∧
        kstCutIdx M u c (a₁, b₀) = some B₁ ∧
        kstOrigIdx M u c b₀ = some B₂ ∧
        kstCutIdx M u c (a₀, b₁) = some T₀ ∧
        kstCutIdx M u c (a₁, b₁) = some T₁ ∧
        kstOrigIdx M u c b₁ = some T₂ ∧
        kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) := by
    intro t ht
    set s := zhTetFinset t
    let pA : Fin M.n → Bool := fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _)
    let pB : Fin M.n → Bool := fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _)
    let A := (List.finRange M.n).filter pA
    let Bp := (List.finRange M.n).filter pB
    have hEmitEq : kstEmitTets M u c t =
        (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
         match A, Bp with
         | [], [_, _, _, _] =>
             match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                   kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
             | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
             | _, _, _, _ => []
         | [a₀, a₁, a₂], [b] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
             match kstCutIdx M u c (a₀, b), kstCutIdx M u c (a₁, b),
                   kstCutIdx M u c (a₂, b), kstOrigIdx M u c b with
             | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
             | _, _, _, _ => []
         | [a], [b₀, b₁, b₂] =>
             let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
             match kstCutIdx M u c (a, b₀), kstCutIdx M u c (a, b₁),
                   kstCutIdx M u c (a, b₂),
                   kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | [a₀, a₁], [b₀, b₁] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
             match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                   kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | _, _ => []) := rfl
    have hA_nodup : A.Nodup := (List.nodup_finRange M.n).filter pA
    have hBp_nodup : Bp.Nodup := (List.nodup_finRange M.n).filter pB
    have hA_pw : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange M.n).filter pA
    have hBp_pw : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange M.n).filter pB
    have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v ∈ s ∧ u v < c := by
      intro v
      dsimp only [A, pA]
      rw [List.mem_filter, hDecEq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩
    have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v ∈ s ∧ c < u v := by
      intro v
      dsimp only [Bp, pB]
      rw [List.mem_filter, hDecEq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩
    have hDisj : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rw [List.mem_toFinset, hA_mem] at hvA
      rw [List.mem_toFinset, hBp_mem] at hvB
      linarith
    have hUnion : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hA_mem, hBp_mem]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hvs
        rcases lt_or_gt_of_ne (hAv v) with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hLenSum : A.length + Bp.length = 4 := by
      have hc := congrArg Finset.card hUnion
      rw [Finset.card_union_of_disjoint hDisj,
          List.toFinset_card_of_nodup hA_nodup,
          List.toFinset_card_of_nodup hBp_nodup,
          hCard4 t ht] at hc
      exact hc
    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, tlA⟩⟩⟩⟩⟩
    · 
      rw [hA_eq] at hLenSum hUnion hEmitEq
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons, List.length_nil] at hLenSum; omega)
        subst htl
        right; left
        have hAllGt : ∀ y ∈ s, c < u y := by
          intro y hy
          rw [← hUnion] at hy
          simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hy
          exact ((hBp_mem y).mp hy).2
        obtain ⟨z₀, hz₀⟩ := hOrigIdx_of_mem t.1 ((hVorig_mem t.1).mpr (hAllGt t.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₁, hz₁⟩ := hOrigIdx_of_mem t.2.1 ((hVorig_mem t.2.1).mpr (hAllGt t.2.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₂, hz₂⟩ := hOrigIdx_of_mem t.2.2.1 ((hVorig_mem t.2.2.1).mpr (hAllGt t.2.2.1 (by simp [s, zhTetFinset])))
        obtain ⟨z₃, hz₃⟩ := hOrigIdx_of_mem t.2.2.2 ((hVorig_mem t.2.2.2).mpr (hAllGt t.2.2.2 (by simp [s, zhTetFinset])))
        refine ⟨hAllGt, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, ?_⟩
        rw [hEmitEq, hB_eq]
        dsimp only
        rw [hz₀, hz₁, hz₂, hz₃]
    · 
      rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; right; left
        rw [hB_eq] at hBp_pw hUnion
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_pw).1 b₁ (by simp)
        have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hBp_pw).2).1 b₂ (by simp)
        have ha₀_in : a₀ ∈ A := by rw [hA_eq]; simp
        have hb₀_in : b₀ ∈ Bp := by rw [hB_eq]; simp
        have hb₁_in : b₁ ∈ Bp := by rw [hB_eq]; simp
        have hb₂_in : b₂ ∈ Bp := by rw [hB_eq]; simp
        rcases (hA_mem a₀).mp ha₀_in with ⟨ha₀_s, ha₀_lt⟩
        rcases (hBp_mem b₀).mp hb₀_in with ⟨hb₀_s, hb₀_gt⟩
        rcases (hBp_mem b₁).mp hb₁_in with ⟨hb₁_s, hb₁_gt⟩
        rcases (hBp_mem b₂).mp hb₂_in with ⟨hb₂_s, hb₂_gt⟩
        have hs_eq : s = {a₀, b₀, b₁, b₂} := by
          rw [← hUnion]; exact hListFU_13 a₀ b₀ b₁ b₂
        obtain ⟨B₀, hB₀⟩ := hCutIdx_of_mem (a₀, b₀) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₀_gt, t, ht, ha₀_s, hb₀_s⟩)
        obtain ⟨B₁, hB₁⟩ := hCutIdx_of_mem (a₀, b₁) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₁_gt, t, ht, ha₀_s, hb₁_s⟩)
        obtain ⟨B₂, hB₂⟩ := hCutIdx_of_mem (a₀, b₂) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₂_gt, t, ht, ha₀_s, hb₂_s⟩)
        obtain ⟨T₀, hT₀⟩ := hOrigIdx_of_mem b₀ ((hVorig_mem _).mpr hb₀_gt)
        obtain ⟨T₁, hT₁⟩ := hOrigIdx_of_mem b₁ ((hVorig_mem _).mpr hb₁_gt)
        obtain ⟨T₂, hT₂⟩ := hOrigIdx_of_mem b₂ ((hVorig_mem _).mpr hb₂_gt)
        refine ⟨a₀, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2),
          hb01, hb12, hs_eq, ha₀_lt, hb₀_gt, hb₁_gt, hb₂_gt,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
        rw [hEmitEq, hB_eq]
        dsimp only
        rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · 
      rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, tlB⟩⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; right; right
        rw [hB_eq] at hBp_pw hUnion
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_pw).1 a₁ (by simp)
        have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_pw).1 b₁ (by simp)
        rcases (hA_mem a₀).mp (by rw [hA_eq]; simp) with ⟨ha₀_s, ha₀_lt⟩
        rcases (hA_mem a₁).mp (by rw [hA_eq]; simp) with ⟨ha₁_s, ha₁_lt⟩
        rcases (hBp_mem b₀).mp (by rw [hB_eq]; simp) with ⟨hb₀_s, hb₀_gt⟩
        rcases (hBp_mem b₁).mp (by rw [hB_eq]; simp) with ⟨hb₁_s, hb₁_gt⟩
        have hs_eq : s = {a₀, a₁, b₀, b₁} := by
          rw [← hUnion]; exact hListFU_22 a₀ a₁ b₀ b₁
        obtain ⟨B₀, hB₀⟩ := hCutIdx_of_mem (a₀, b₀) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₀_gt, t, ht, ha₀_s, hb₀_s⟩)
        obtain ⟨B₁, hB₁⟩ := hCutIdx_of_mem (a₁, b₀) ((hEcut_mem _).mpr ⟨ha₁_lt, hb₀_gt, t, ht, ha₁_s, hb₀_s⟩)
        obtain ⟨B₂, hB₂⟩ := hOrigIdx_of_mem b₀ ((hVorig_mem _).mpr hb₀_gt)
        obtain ⟨T₀, hT₀⟩ := hCutIdx_of_mem (a₀, b₁) ((hEcut_mem _).mpr ⟨ha₀_lt, hb₁_gt, t, ht, ha₀_s, hb₁_s⟩)
        obtain ⟨T₁, hT₁⟩ := hCutIdx_of_mem (a₁, b₁) ((hEcut_mem _).mpr ⟨ha₁_lt, hb₁_gt, t, ht, ha₁_s, hb₁_s⟩)
        obtain ⟨T₂, hT₂⟩ := hOrigIdx_of_mem b₁ ((hVorig_mem _).mpr hb₁_gt)
        refine ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2),
          ha01, hb01, hs_eq, ha₀_lt, ha₁_lt, hb₀_gt, hb₁_gt,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
        rw [hEmitEq, hB_eq]
        dsimp only
        rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · 
      rw [hA_eq] at hLenSum hUnion hEmitEq hA_pw
      rcases hB_eq : Bp with _ | ⟨b, tlB⟩
      · rw [hB_eq] at hLenSum; simp at hLenSum
      · rw [hB_eq] at hLenSum
        have htl : tlB = [] := List.eq_nil_of_length_eq_zero (by simp at hLenSum; omega)
        subst htl
        right; right; left
        rw [hB_eq] at hUnion
        have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_pw).1 a₁ (by simp)
        have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hA_pw).2).1 a₂ (by simp)
        rcases (hA_mem a₀).mp (by rw [hA_eq]; simp) with ⟨ha₀_s, ha₀_lt⟩
        rcases (hA_mem a₁).mp (by rw [hA_eq]; simp) with ⟨ha₁_s, ha₁_lt⟩
        rcases (hA_mem a₂).mp (by rw [hA_eq]; simp) with ⟨ha₂_s, ha₂_lt⟩
        rcases (hBp_mem b).mp (by rw [hB_eq]; simp) with ⟨hb_s, hb_gt⟩
        have hs_eq : s = {a₀, a₁, a₂, b} := by
          rw [← hUnion]; ext v; simp
        obtain ⟨e₀, he₀⟩ := hCutIdx_of_mem (a₀, b) ((hEcut_mem _).mpr ⟨ha₀_lt, hb_gt, t, ht, ha₀_s, hb_s⟩)
        obtain ⟨e₁, he₁⟩ := hCutIdx_of_mem (a₁, b) ((hEcut_mem _).mpr ⟨ha₁_lt, hb_gt, t, ht, ha₁_s, hb_s⟩)
        obtain ⟨e₂, he₂⟩ := hCutIdx_of_mem (a₂, b) ((hEcut_mem _).mpr ⟨ha₂_lt, hb_gt, t, ht, ha₂_s, hb_s⟩)
        obtain ⟨zb, hzb⟩ := hOrigIdx_of_mem b ((hVorig_mem _).mpr hb_gt)
        refine ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb,
          decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 a₀.val a₁.val a₂.val b.val % 2),
          ha01, ha12, hs_eq, ha₀_lt, ha₁_lt, ha₂_lt, hb_gt,
          he₀, he₁, he₂, hzb, ?_⟩
        rw [hEmitEq, hB_eq]
        dsimp only
        rw [he₀, he₁, he₂, hzb]
    · 
      rw [hA_eq] at hLenSum hUnion hEmitEq
      have hB_eq : Bp = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.length_nil] at hLenSum; omega)
      left
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [← hUnion, hB_eq] at hx
        simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hx
        rw [← hA_eq] at hx
        exact ((hA_mem x).mp hx).2
      · rw [hEmitEq, hB_eq]
    · 
      rw [hA_eq] at hLenSum; simp at hLenSum; omega

  
  have hEmitComb : ∀ t ∈ M.tets,
      ((kstEmitTets M u c t).map zhTetFinset).Nodup ∧
      ∀ τ ∈ kstEmitTets M u c t,
        (zhTetFinset τ).card = 4 ∧
        (zhTetFinset τ).biUnion suppRaw = zhTetFinset t := by
    intro t ht
    rcases hSplitAB t ht with
      ⟨_, hEm⟩ |
      ⟨_, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
      ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, ha01, ha12, hs_eq, ha₀, ha₁, ha₂, hb,
        he₀, he₁, he₂, hzb, hEm⟩ |
      ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
    · rw [hEm]; simp
    · rw [hEm]
      have hs0 := hSupp_of_orig t.1 z₀ hz₀
      have hs1 := hSupp_of_orig t.2.1 z₁ hz₁
      have hs2 := hSupp_of_orig t.2.2.1 z₂ hz₂
      have hs3 := hSupp_of_orig t.2.2.2 z₃ hz₃
      rcases hNe_of_card4 (hCard4 t ht) with ⟨hn01, hn02, hn03, hn12, hn13, hn23⟩
      have hz01 : z₀ ≠ z₁ := fun h => hn01 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs1)))
      have hz02 : z₀ ≠ z₂ := fun h => hn02 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs2)))
      have hz03 : z₀ ≠ z₃ := fun h => hn03 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs3)))
      have hz12 : z₁ ≠ z₂ := fun h => hn12 (Finset.singleton_injective (hs1.symm.trans ((congrArg suppRaw h).trans hs2)))
      have hz13 : z₁ ≠ z₃ := fun h => hn13 (Finset.singleton_injective (hs1.symm.trans ((congrArg suppRaw h).trans hs3)))
      have hz23 : z₂ ≠ z₃ := fun h => hn23 (Finset.singleton_injective (hs2.symm.trans ((congrArg suppRaw h).trans hs3)))
      refine ⟨by simp, ?_⟩
      intro τ hτ
      rw [List.mem_singleton.mp hτ]
      refine ⟨hCard4_of_ne z₀ z₁ z₂ z₃ hz01 hz02 hz03 hz12 hz13 hz23, ?_⟩
      change ({z₀, z₁, z₂, z₃} : Finset (Fin N₀)).biUnion suppRaw = zhTetFinset t
      rw [hbiU4, hs0, hs1, hs2, hs3]
      exact hFU_sing4 t.1 t.2.1 t.2.2.1 t.2.2.2
    · rw [hEm]
      have hs0 : suppRaw e₀ = {a₀, b} := hSupp_of_cut (a₀, b) e₀ he₀
      have hs1 : suppRaw e₁ = {a₁, b} := hSupp_of_cut (a₁, b) e₁ he₁
      have hs2 : suppRaw e₂ = {a₂, b} := hSupp_of_cut (a₂, b) e₂ he₂
      have hsb : suppRaw zb = {b} := hSupp_of_orig b zb hzb
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have hPairNe : ∀ {x y : Fin M.n}, x ≠ y → u x < c →
          ({x, b} : Finset (Fin M.n)) ≠ {y, b} := by
        intro x y hxy hux heq
        have hx_in : x ∈ ({y, b} : Finset (Fin M.n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hx_in with h | h
        · exact hxy h
        · rw [Finset.mem_singleton.mp h] at hux; linarith
      have hPairSingNe : ∀ {x : Fin M.n}, u x < c →
          ({x, b} : Finset (Fin M.n)) ≠ {b} := by
        intro x hux heq
        have hx_in : x ∈ ({b} : Finset (Fin M.n)) := by rw [← heq]; simp
        rw [Finset.mem_singleton.mp hx_in] at hux; linarith
      have he01 : e₀ ≠ e₁ := fun h => hPairNe (ne_of_lt ha01) ha₀ (hs0.symm.trans ((congrArg suppRaw h).trans hs1))
      have he02 : e₀ ≠ e₂ := fun h => hPairNe (ne_of_lt ha02) ha₀ (hs0.symm.trans ((congrArg suppRaw h).trans hs2))
      have he12 : e₁ ≠ e₂ := fun h => hPairNe (ne_of_lt ha12) ha₁ (hs1.symm.trans ((congrArg suppRaw h).trans hs2))
      have he0b : e₀ ≠ zb := fun h => hPairSingNe ha₀ (hs0.symm.trans ((congrArg suppRaw h).trans hsb))
      have he1b : e₁ ≠ zb := fun h => hPairSingNe ha₁ (hs1.symm.trans ((congrArg suppRaw h).trans hsb))
      have he2b : e₂ ≠ zb := fun h => hPairSingNe ha₂ (hs2.symm.trans ((congrArg suppRaw h).trans hsb))
      refine ⟨by simp, ?_⟩
      intro τ hτ
      rw [List.mem_singleton.mp hτ, hOrientFinset]
      refine ⟨hCard4_of_ne e₀ e₁ e₂ zb he01 he02 he0b he12 he1b he2b, ?_⟩
      change ({e₀, e₁, e₂, zb} : Finset (Fin N₀)).biUnion suppRaw = zhTetFinset t
      rw [hbiU4, hs0, hs1, hs2, hsb, hs_eq]
      exact hFU_31_bi a₀ a₁ a₂ b
    · rw [hEm]
      have hsB0 : suppRaw B₀ = {a, b₀} := hSupp_of_cut (a, b₀) B₀ hB₀
      have hsB1 : suppRaw B₁ = {a, b₁} := hSupp_of_cut (a, b₁) B₁ hB₁
      have hsB2 : suppRaw B₂ = {a, b₂} := hSupp_of_cut (a, b₂) B₂ hB₂
      have hsT0 : suppRaw T₀ = {b₀} := hSupp_of_orig b₀ T₀ hT₀
      have hsT1 : suppRaw T₁ = {b₁} := hSupp_of_orig b₁ T₁ hT₁
      have hsT2 : suppRaw T₂ = {b₂} := hSupp_of_orig b₂ T₂ hT₂
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hPairR : ∀ {x y : Fin M.n}, x ≠ y → c < u x →
          ({a, x} : Finset (Fin M.n)) ≠ {a, y} := by
        intro x y hxy hux heq
        have hx_in : x ∈ ({a, y} : Finset (Fin M.n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hx_in with h | h
        · rw [h] at hux; linarith
        · exact hxy (Finset.mem_singleton.mp h)
      have hPairSing : ∀ {x y : Fin M.n}, c < u y →
          ({a, x} : Finset (Fin M.n)) ≠ {y} := by
        intro x y huy heq
        have ha_in : a ∈ ({y} : Finset (Fin M.n)) := by rw [← heq]; simp
        rw [Finset.mem_singleton.mp ha_in] at ha; linarith
      have hSingNe : ∀ {x y : Fin M.n}, x ≠ y → ({x} : Finset (Fin M.n)) ≠ {y} :=
        fun hxy heq => hxy (Finset.singleton_injective heq)
      have hP := hPrism6 B₀ B₁ B₂ T₀ T₁ T₂ posPar (zhTetFinset t)
        (by rw [hsB0, hsB1]; exact hPairR (ne_of_lt hb01) hb₀)
        (by rw [hsB0, hsB2]; exact hPairR (ne_of_lt hb02) hb₀)
        (by rw [hsB0, hsT0]; exact hPairSing hb₀)
        (by rw [hsB0, hsT1]; exact hPairSing hb₁)
        (by rw [hsB0, hsT2]; exact hPairSing hb₂)
        (by rw [hsB1, hsB2]; exact hPairR (ne_of_lt hb12) hb₁)
        (by rw [hsB1, hsT0]; exact hPairSing hb₀)
        (by rw [hsB1, hsT1]; exact hPairSing hb₁)
        (by rw [hsB1, hsT2]; exact hPairSing hb₂)
        (by rw [hsB2, hsT0]; exact hPairSing hb₀)
        (by rw [hsB2, hsT1]; exact hPairSing hb₁)
        (by rw [hsB2, hsT2]; exact hPairSing hb₂)
        (by rw [hsT0, hsT1]; exact hSingNe (ne_of_lt hb01))
        (by rw [hsT0, hsT2]; exact hSingNe (ne_of_lt hb02))
        (by rw [hsT1, hsT2]; exact hSingNe (ne_of_lt hb12))
        (by rw [hsB0, hsB1, hsB2, hsT2, hs_eq]; exact hFU_13_1 a b₀ b₁ b₂)
        (by rw [hsB0, hsB1, hsT2, hsT1, hs_eq]; exact hFU_13_2 a b₀ b₁ b₂)
        (by rw [hsB0, hsT0, hsT1, hsT2, hs_eq]; exact hFU_13_3 a b₀ b₁ b₂)
      exact ⟨hP.1, fun τ hτ => ⟨(hP.2.1 τ hτ).1, (hP.2.1 τ hτ).2.1⟩⟩
    · rw [hEm]
      have hsB0 : suppRaw B₀ = {a₀, b₀} := hSupp_of_cut (a₀, b₀) B₀ hB₀
      have hsB1 : suppRaw B₁ = {a₁, b₀} := hSupp_of_cut (a₁, b₀) B₁ hB₁
      have hsB2 : suppRaw B₂ = {b₀} := hSupp_of_orig b₀ B₂ hB₂
      have hsT0 : suppRaw T₀ = {a₀, b₁} := hSupp_of_cut (a₀, b₁) T₀ hT₀
      have hsT1 : suppRaw T₁ = {a₁, b₁} := hSupp_of_cut (a₁, b₁) T₁ hT₁
      have hsT2 : suppRaw T₂ = {b₁} := hSupp_of_orig b₁ T₂ hT₂
      have hCutCut : ∀ {x₁ y₁ x₂ y₂ : Fin M.n},
          (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → u x₁ < c → c < u y₁ → u x₂ < c → c < u y₂ →
          ({x₁, y₁} : Finset (Fin M.n)) ≠ {x₂, y₂} := by
        intro x₁ y₁ x₂ y₂ hne hx₁ hy₁ hx₂ hy₂ heq
        have hx_in : x₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        have hy_in : y₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        have hxeq : x₁ = x₂ := by
          rcases Finset.mem_insert.mp hx_in with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at hx₁; exfalso; linarith
        have hyeq : y₁ = y₂ := by
          rcases Finset.mem_insert.mp hy_in with h | h
          · rw [h] at hy₁; exfalso; linarith
          · exact Finset.mem_singleton.mp h
        rcases hne with h | h
        · exact h hxeq
        · exact h hyeq
      have hCutSing : ∀ {x y₁ y₂ : Fin M.n}, u x < c → c < u y₂ →
          ({x, y₁} : Finset (Fin M.n)) ≠ {y₂} := by
        intro x y₁ y₂ hux huy₂ heq
        have hx_in : x ∈ ({y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        rw [Finset.mem_singleton.mp hx_in] at hux; linarith
      have hP := hPrism6 B₀ B₁ B₂ T₀ T₁ T₂ posPar (zhTetFinset t)
        (by rw [hsB0, hsB1]; exact hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₀ ha₁ hb₀)
        (by rw [hsB0, hsB2]; exact hCutSing ha₀ hb₀)
        (by rw [hsB0, hsT0]; exact hCutCut (Or.inr (ne_of_lt hb01)) ha₀ hb₀ ha₀ hb₁)
        (by rw [hsB0, hsT1]; exact hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₀ ha₁ hb₁)
        (by rw [hsB0, hsT2]; exact hCutSing ha₀ hb₁)
        (by rw [hsB1, hsB2]; exact hCutSing ha₁ hb₀)
        (by rw [hsB1, hsT0]; exact hCutCut (Or.inl (ne_of_gt ha01)) ha₁ hb₀ ha₀ hb₁)
        (by rw [hsB1, hsT1]; exact hCutCut (Or.inr (ne_of_lt hb01)) ha₁ hb₀ ha₁ hb₁)
        (by rw [hsB1, hsT2]; exact hCutSing ha₁ hb₁)
        (by rw [hsB2, hsT0]; exact (hCutSing ha₀ hb₀).symm)
        (by rw [hsB2, hsT1]; exact (hCutSing ha₁ hb₀).symm)
        (by rw [hsB2, hsT2]; intro heq; exact (ne_of_lt hb01) (Finset.singleton_injective heq))
        (by rw [hsT0, hsT1]; exact hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₁ ha₁ hb₁)
        (by rw [hsT0, hsT2]; exact hCutSing ha₀ hb₁)
        (by rw [hsT1, hsT2]; exact hCutSing ha₁ hb₁)
        (by rw [hsB0, hsB1, hsB2, hsT2, hs_eq]; exact hFU_22_1 a₀ a₁ b₀ b₁)
        (by rw [hsB0, hsB1, hsT2, hsT1, hs_eq]; exact hFU_22_2 a₀ a₁ b₀ b₁)
        (by rw [hsB0, hsT0, hsT1, hsT2, hs_eq]; exact hFU_22_3 a₀ a₁ b₀ b₁)
      exact ⟨hP.1, fun τ hτ => ⟨(hP.2.1 τ hτ).1, (hP.2.1 τ hτ).2.1⟩⟩

  
  let P_lt : (Fin M.n → ℝ) → Fin M.n → ℝ :=
    fun w a => ∑ x ∈ Finset.univ.filter (· < a), w x * max 0 (c - u x)
  let P_le : (Fin M.n → ℝ) → Fin M.n → ℝ :=
    fun w a => P_lt w a + w a * max 0 (c - u a)
  let Q_lt : (Fin M.n → ℝ) → Fin M.n → ℝ :=
    fun w b => ∑ y ∈ Finset.univ.filter (· < b), w y * max 0 (u y - c)
  let Q_le : (Fin M.n → ℝ) → Fin M.n → ℝ :=
    fun w b => Q_lt w b + w b * max 0 (u b - c)
  let S_neg : (Fin M.n → ℝ) → ℝ :=
    fun w => ∑ x : Fin M.n, w x * max 0 (c - u x)
  let S_pos : (Fin M.n → ℝ) → ℝ :=
    fun w => ∑ y : Fin M.n, w y * max 0 (u y - c)

  have hMaxSub : ∀ r : ℝ, max 0 r - max 0 (-r) = r := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hr, max_eq_right (by linarith)]; ring

  have hLevelDiff : ∀ w : Fin M.n → ℝ, ∑ i : Fin M.n, w i = 1 →
      S_pos w - S_neg w = pecsLinEval u w - c := by
    intro w hw1
    dsimp only [S_pos, S_neg, pecsLinEval]
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin M.n, (w x * max 0 (u x - c) - w x * max 0 (c - u x))) =
        ∑ x : Fin M.n, (u x * w x - c * w x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hm := hMaxSub (u x - c)
      have hneg : -(u x - c) = c - u x := by ring
      rw [hneg] at hm
      calc w x * max 0 (u x - c) - w x * max 0 (c - u x)
          = w x * (max 0 (u x - c) - max 0 (c - u x)) := by ring
        _ = w x * (u x - c) := by rw [hm]
        _ = u x * w x - c * w x := by ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]

  have hLcarr_apply : ∀ (z_vec : Fin N₀ → ℝ) (v : Fin M.n),
      L_carr z_vec v = ∑ z : Fin N₀, z_vec z * kstVertCarrier M u c z v := by
    intro z_vec v
    dsimp only [L_carr]
    rw [Fintype.linearCombination_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

  have hLcarr_single : ∀ (z : Fin N₀),
      L_carr (Pi.single z (1 : ℝ)) = kstVertCarrier M u c z := by
    intro z
    dsimp only [L_carr]
    rw [Fintype.linearCombination_apply_single, one_smul]

  have hLcarr_sum : ∀ (z_vec : Fin N₀ → ℝ),
      ∑ v : Fin M.n, L_carr z_vec v = ∑ z : Fin N₀, z_vec z := by
    intro z_vec
    simp_rw [hLcarr_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum, (hVC_props z).2.1, mul_one]

  have hLcarr_eval : ∀ (z_vec : Fin N₀ → ℝ),
      pecsLinEval u (L_carr z_vec) =
        ∑ z : Fin N₀, z_vec z * pecsLinEval u (kstVertCarrier M u c z) := by
    intro z_vec
    calc pecsLinEval u (L_carr z_vec)
        = ∑ v : Fin M.n, u v * ∑ z : Fin N₀, z_vec z * kstVertCarrier M u c z v := by
            dsimp only [pecsLinEval]; simp_rw [hLcarr_apply]
      _ = ∑ v : Fin M.n, ∑ z : Fin N₀, u v * (z_vec z * kstVertCarrier M u c z v) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ z : Fin N₀, ∑ v : Fin M.n, u v * (z_vec z * kstVertCarrier M u c z v) :=
            Finset.sum_comm
      _ = ∑ z : Fin N₀, z_vec z * pecsLinEval u (kstVertCarrier M u c z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            dsimp only [pecsLinEval]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring

  have hRefinement : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ M.tets →
      ∀ τ ∈ kstEmitTets M u c t,
      ∀ w' ∈ zhSimplexCarrier N₀ (zhTetFinset τ),
        L_carr w' ∈ zhSimplexCarrier M.n (zhTetFinset t) ∧
        c ≤ pecsLinEval u (L_carr w') := by
    intro t ht τ hτ w' ⟨hw'_nn, hw'_sum, hw'_supp⟩
    have hbiU : (zhTetFinset τ).biUnion suppRaw = zhTetFinset t :=
      ((hEmitComb t ht).2 τ hτ).2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rw [hLcarr_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hw'_nn z) ((hVC_props z).1 v)
    · rw [hLcarr_sum, hw'_sum]
    · intro v hv_not
      rw [← hbiU] at hv_not
      rw [hLcarr_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ zhTetFinset τ
      · have hv_ns : v ∉ suppRaw z := fun hvs =>
          hv_not (Finset.mem_biUnion.mpr ⟨z, hz, hvs⟩)
        rw [(hVC_props z).2.2.1 v hv_ns, mul_zero]
      · rw [hw'_supp z hz, zero_mul]
    · rw [hLcarr_eval]
      calc c = (∑ z : Fin N₀, w' z) * c := by rw [hw'_sum, one_mul]
        _ = ∑ z : Fin N₀, w' z * c := Finset.sum_mul Finset.univ w' c
        _ ≤ ∑ z : Fin N₀, w' z * pecsLinEval u (kstVertCarrier M u c z) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hVC_props z).2.2.2 (hw'_nn z)

  
  obtain ⟨σ_inv, hσ_nn, hσ_zero_not_sub, hσ_cut_mass, hσ_orig_mass, hσ_pos_orig, hσ_pos_cut⟩ :
      ∃ σ_inv : (Fin M.n → ℝ) → (Fin N₀ → ℝ),
        (∀ (w : Fin M.n → ℝ) (z : Fin N₀), 0 ≤ σ_inv w z) ∧
        (∀ (w : Fin M.n → ℝ) (s : Finset (Fin M.n)) (z : Fin N₀),
          w ∈ zhSimplexCarrier M.n s → ¬ (suppRaw z ⊆ s) → σ_inv w z = 0) ∧
        (∀ (w : Fin M.n → ℝ) (a b : Fin M.n) (z : Fin N₀),
          kstCutIdx M u c (a, b) = some z →
          σ_inv w z * ((c - u a) * (u b - c) / (u b - u a)) =
            max 0 (min (P_le w a) (Q_le w b) - max (P_lt w a) (Q_lt w b))) ∧
        (∀ (w : Fin M.n → ℝ) (b : Fin M.n) (z : Fin N₀),
          kstOrigIdx M u c b = some z →
          σ_inv w z * (u b - c) = max 0 (Q_le w b - max (Q_lt w b) (S_neg w))) ∧
        (∀ (w : Fin M.n → ℝ) (b : Fin M.n) (z : Fin N₀),
          kstOrigIdx M u c b = some z →
          max (Q_lt w b) (S_neg w) < Q_lt w b + w b * (u b - c) →
          0 < σ_inv w z) ∧
        (∀ (w : Fin M.n → ℝ) (a b : Fin M.n) (z : Fin N₀),
          kstCutIdx M u c (a, b) = some z →
          max (P_lt w a) (Q_lt w b) < min (P_lt w a + w a * (c - u a)) (Q_lt w b + w b * (u b - c)) →
          0 < σ_inv w z) := by
    let sig : (Fin M.n → ℝ) → (Fin N₀ → ℝ) := fun w z =>
      if hz : z.val < n_cut then
        let ab := E_cut[z.val]'hz
        ((u ab.2 - u ab.1) / ((c - u ab.1) * (u ab.2 - c))) *
          max 0 (min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2))
      else
        have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        let b := V_orig[z.val - n_cut]'h'
        (1 / (u b - c)) * max 0 (Q_le w b - max (Q_lt w b) (S_neg w))
    refine ⟨sig, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w z
      by_cases hz : z.val < n_cut
      · dsimp only [sig]; rw [dif_pos hz]
        let ab := E_cut[z.val]'hz
        rcases (hEcut_mem ab).mp (List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
        have hp : 0 < c - u ab.1 := by linarith
        have hq : 0 < u ab.2 - c := by linarith
        exact mul_nonneg
          (div_nonneg (by linarith) (le_of_lt (mul_pos hp hq)))
          (le_max_left 0 _)
      · dsimp only [sig]; rw [dif_neg hz]
        have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        let b := V_orig[z.val - n_cut]'h'
        have hb_gt : c < u b := (hVorig_mem b).mp (List.getElem_mem h')
        exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (le_max_left 0 _)
    · intro w s z hw hnsub
      by_cases hz : z.val < n_cut
      · let ab := E_cut[z.val]'hz
        have hcut : kstCutIdx M u c ab = some z := (hCutIdx_iff ab z).mpr ⟨hz, rfl⟩
        have hsr : suppRaw z = {ab.1, ab.2} := hSupp_of_cut ab z hcut
        rw [hsr] at hnsub
        have hnot_both : ¬ (ab.1 ∈ s ∧ ab.2 ∈ s) := fun ⟨h1, h2⟩ => hnsub (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h1
          · rw [Finset.mem_singleton.mp hx2]; exact h2)
        dsimp only [sig]; rw [dif_pos hz]
        have hmax0 : max 0 (min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2)) = 0 := by
          apply max_eq_left
          by_cases ha_s : ab.1 ∈ s
          · have hb_ns : ab.2 ∉ s := fun hb_s => hnot_both ⟨ha_s, hb_s⟩
            have hwb0 : w ab.2 = 0 := hw.2.2 ab.2 hb_ns
            have hQeq : Q_le w ab.2 = Q_lt w ab.2 := by dsimp [Q_le]; rw [hwb0, zero_mul, add_zero]
            have h1 : min (P_le w ab.1) (Q_le w ab.2) ≤ Q_lt w ab.2 := by
              rw [← hQeq]; exact min_le_right _ _
            have h2 : Q_lt w ab.2 ≤ max (P_lt w ab.1) (Q_lt w ab.2) := le_max_right _ _
            linarith
          · have hwa0 : w ab.1 = 0 := hw.2.2 ab.1 ha_s
            have hPeq : P_le w ab.1 = P_lt w ab.1 := by dsimp [P_le]; rw [hwa0, zero_mul, add_zero]
            have h1 : min (P_le w ab.1) (Q_le w ab.2) ≤ P_lt w ab.1 := by
              rw [← hPeq]; exact min_le_left _ _
            have h2 : P_lt w ab.1 ≤ max (P_lt w ab.1) (Q_lt w ab.2) := le_max_left _ _
            linarith
        rw [hmax0, mul_zero]
      · have h' : z.val - n_cut < V_orig.length := hOrigBound hz
        let b := V_orig[z.val - n_cut]'h'
        have horig : kstOrigIdx M u c b = some z := (hOrigIdx_iff b z).mpr ⟨hz, h', rfl⟩
        have hsr : suppRaw z = {b} := hSupp_of_orig b z horig
        rw [hsr, Finset.singleton_subset_iff] at hnsub
        have hwb0 : w b = 0 := hw.2.2 b hnsub
        have hQeq : Q_le w b = Q_lt w b := by dsimp [Q_le]; rw [hwb0, zero_mul, add_zero]
        dsimp only [sig]; rw [dif_neg hz]
        have hmax0 : max 0 (Q_le w b - max (Q_lt w b) (S_neg w)) = 0 := by
          apply max_eq_left
          have h2 : Q_lt w b ≤ max (Q_lt w b) (S_neg w) := le_max_left _ _
          linarith
        rw [hmax0, mul_zero]
    · intro w a b z hcut
      rcases (hCutIdx_iff (a, b) z).mp hcut with ⟨hz, hget⟩
      rcases (hEcut_mem (a, b)).mp (hget ▸ List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
      have hp_ne : c - u a ≠ 0 := ne_of_gt (by linarith)
      have hq_ne : u b - c ≠ 0 := ne_of_gt (by linarith)
      have hden_ne : u b - u a ≠ 0 := ne_of_gt (by linarith)
      dsimp only [sig]
      rw [dif_pos hz, hget]
      dsimp only
      field_simp [hp_ne, hq_ne, hden_ne]
    · intro w b z horig
      rcases (hOrigIdx_iff b z).mp horig with ⟨hnc, h', hget⟩
      have hb_gt : c < u b := (hVorig_mem b).mp (hget ▸ List.getElem_mem h')
      have hq_ne : u b - c ≠ 0 := ne_of_gt (by linarith)
      dsimp only [sig]
      rw [dif_neg hnc, hget]
      field_simp [hq_ne]
    · intro w b z horig hlt
      rcases (hOrigIdx_iff b z).mp horig with ⟨hnc, h', hget⟩
      have hb_gt : c < u b := (hVorig_mem b).mp (hget ▸ List.getElem_mem h')
      have hq_pos : 0 < u b - c := by linarith
      have hQle : Q_le w b = Q_lt w b + w b * (u b - c) := by
        dsimp [Q_le]; rw [max_eq_right (le_of_lt hq_pos)]
      dsimp only [sig]
      rw [dif_neg hnc, hget, hQle]
      exact mul_pos (div_pos one_pos hq_pos) (lt_max_of_lt_right (by linarith))
    · intro w a b z hcut hlt
      rcases (hCutIdx_iff (a, b) z).mp hcut with ⟨hz, hget⟩
      rcases (hEcut_mem (a, b)).mp (hget ▸ List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
      have hp_pos : 0 < c - u a := by linarith
      have hq_pos : 0 < u b - c := by linarith
      have hPle : P_le w a = P_lt w a + w a * (c - u a) := by
        dsimp [P_le]; rw [max_eq_right (le_of_lt hp_pos)]
      have hQle : Q_le w b = Q_lt w b + w b * (u b - c) := by
        dsimp [Q_le]; rw [max_eq_right (le_of_lt hq_pos)]
      dsimp only [sig]
      rw [dif_pos hz, hget]
      dsimp only
      rw [hPle, hQle]
      exact mul_pos
        (div_pos (by linarith) (mul_pos hp_pos hq_pos))
        (lt_max_of_lt_right (by linarith))

  
  have hTerm_cut : ∀ (z_vec : Fin N₀ → ℝ) (a b : Fin M.n) (z : Fin N₀),
      kstCutIdx M u c (a, b) = some z →
      ∀ v : Fin M.n,
        z_vec z * kstVertCarrier M u c z v =
          (if v = a then (z_vec z * ((c - u a) * (u b - c) / (u b - u a))) / (c - u a) else 0) +
          (if v = b then (z_vec z * ((c - u a) * (u b - c) / (u b - u a))) / (u b - c) else 0) := by
    intro z_vec a b z hcut v
    rcases (hCutIdx_iff (a, b) z).mp hcut with ⟨hz, hget⟩
    rcases (hEcut_mem (a, b)).mp (hget ▸ List.getElem_mem hz) with ⟨ha_lt, hb_gt, _⟩
    have hab_ne : a ≠ b := fun h => by rw [h] at ha_lt; linarith
    have hp_ne : c - u a ≠ 0 := ne_of_gt (by linarith)
    have hq_ne : u b - c ≠ 0 := ne_of_gt (by linarith)
    have hden_ne : u b - u a ≠ 0 := ne_of_gt (by linarith)
    have hvc : kstVertCarrier M u c z =
        ((u b - c) / (u b - u a)) • Pi.single a (1 : ℝ) +
        ((c - u a) / (u b - u a)) • Pi.single b (1 : ℝ) := by
      unfold kstVertCarrier; rw [dif_pos hz, hget]
    rw [hvc, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hva : v = a
    · subst hva
      rw [if_pos rfl, if_neg hab_ne, add_zero, Pi.single_eq_same, Pi.single_eq_of_ne hab_ne]
      field_simp [hp_ne, hden_ne]
      ring
    · by_cases hvb : v = b
      · subst hvb
        rw [if_neg hab_ne.symm, if_pos rfl, zero_add, Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same]
        field_simp [hq_ne, hden_ne]
        ring
      · rw [if_neg hva, if_neg hvb, Pi.single_eq_of_ne hva, Pi.single_eq_of_ne hvb]
        simp

  have hTerm_orig : ∀ (z_vec : Fin N₀ → ℝ) (b : Fin M.n) (z : Fin N₀),
      kstOrigIdx M u c b = some z →
      ∀ v : Fin M.n,
        z_vec z * kstVertCarrier M u c z v =
          if v = b then (z_vec z * (u b - c)) / (u b - c) else 0 := by
    intro z_vec b z horig v
    rcases (hOrigIdx_iff b z).mp horig with ⟨hnc, h', hget⟩
    have hb_gt : c < u b := (hVorig_mem b).mp (hget ▸ List.getElem_mem h')
    have hq_ne : u b - c ≠ 0 := ne_of_gt (by linarith)
    have hvc : kstVertCarrier M u c z = Pi.single b (1 : ℝ) := by
      rw [← hget]
      unfold kstVertCarrier
      rw [dif_neg hnc]
    rw [hvc]
    by_cases hvb : v = b
    · subst hvb
      rw [if_pos rfl, Pi.single_eq_same, mul_one, mul_div_cancel_right₀ _ hq_ne]
    · rw [if_neg hvb, Pi.single_eq_of_ne hvb, mul_zero]

  
  let clamp : ℝ → ℝ → ℝ → ℝ := fun u₀ v x => min v (max u₀ x)

  have hClamp_diff : ∀ (u₀ v x₀ x₁ : ℝ), u₀ ≤ v → x₀ ≤ x₁ →
      max 0 (min v x₁ - max u₀ x₀) = clamp u₀ v x₁ - clamp u₀ v x₀ := by
    intro u₀ v x₀ x₁ huv hx
    dsimp only [clamp]
    rcases le_total x₁ u₀ with hx1_u | hu_x1
    · have h1 : min v x₁ = x₁ := min_eq_right (le_trans hx1_u huv)
      have h2 : max u₀ x₀ = u₀ := max_eq_left (le_trans hx hx1_u)
      have h3 : max u₀ x₁ = u₀ := max_eq_left hx1_u
      have h4 : min v u₀ = u₀ := min_eq_right huv
      rw [h1, h2, h3, h4, max_eq_left (by linarith)]
      ring
    · have h1 : max u₀ x₁ = x₁ := max_eq_right hu_x1
      rcases le_total v x₀ with hv_x0 | hx0_v
      · have h2 : min v x₁ = v := min_eq_left (le_trans hv_x0 hx)
        have h3 : max u₀ x₀ = x₀ := max_eq_right (le_trans huv hv_x0)
        have h4 : min v x₀ = v := min_eq_left hv_x0
        rw [h1, h2, h3, h4, max_eq_left (by linarith)]
        ring
      · have h2 : min v (max u₀ x₀) = max u₀ x₀ := min_eq_right (max_le huv hx0_v)
        have hge : max u₀ x₀ ≤ min v x₁ := le_min (max_le huv hx0_v) (max_le hu_x1 hx)
        rw [h1, h2, max_eq_right (sub_nonneg.mpr hge)]

  have hClamp_orig : ∀ (u₀ v s_lo s_hi : ℝ), u₀ ≤ v → v ≤ s_hi → s_lo ≤ s_hi →
      max 0 (v - max u₀ s_lo) = clamp u₀ v s_hi - clamp u₀ v s_lo := by
    intro u₀ v s_lo s_hi huv hv_hi hlo_hi
    have heq : v = min v s_hi := (min_eq_left hv_hi).symm
    conv_lhs => rw [heq]
    exact hClamp_diff u₀ v s_lo s_hi huv hlo_hi

  have hClamp_lo : ∀ (u₀ v x : ℝ), u₀ ≤ v → x ≤ u₀ → clamp u₀ v x = u₀ := by
    intro u₀ v x huv hx
    dsimp only [clamp]
    rw [max_eq_left hx, min_eq_right huv]

  have hClamp_hi : ∀ (u₀ v x : ℝ), u₀ ≤ v → v ≤ x → clamp u₀ v x = v := by
    intro u₀ v x huv hx
    dsimp only [clamp]
    rw [max_eq_right (le_trans huv hx), min_eq_left hx]

  
  have hSimpSums : ∀ {s A_set Bp_set : Finset (Fin M.n)} {w : Fin M.n → ℝ},
      w ∈ zhSimplexCarrier M.n s →
      s = A_set ∪ Bp_set →
      (∀ x ∈ A_set, u x < c) →
      (∀ y ∈ Bp_set, c < u y) →
      (S_neg w = ∑ x ∈ A_set, w x * (c - u x)) ∧
      (S_pos w = ∑ y ∈ Bp_set, w y * (u y - c)) ∧
      (∀ a : Fin M.n, P_lt w a = ∑ x ∈ A_set.filter (· < a), w x * (c - u x)) ∧
      (∀ b : Fin M.n, Q_lt w b = ∑ y ∈ Bp_set.filter (· < b), w y * (u y - c)) := by
    intro s A_set Bp_set w hw hs_eq hA_lt hB_gt
    have hf_neg_zero : ∀ x : Fin M.n, x ∉ A_set → w x * max 0 (c - u x) = 0 := by
      intro x hxA
      by_cases hxs : x ∈ s
      · rw [hs_eq, Finset.mem_union] at hxs
        have hxB : x ∈ Bp_set := hxs.resolve_left hxA
        have hgt : c < u x := hB_gt x hxB
        rw [max_eq_left (by linarith), mul_zero]
      · rw [hw.2.2 x hxs, zero_mul]
    have hf_pos_zero : ∀ y : Fin M.n, y ∉ Bp_set → w y * max 0 (u y - c) = 0 := by
      intro y hyB
      by_cases hys : y ∈ s
      · rw [hs_eq, Finset.mem_union] at hys
        have hyA : y ∈ A_set := hys.resolve_right hyB
        have hlt : u y < c := hA_lt y hyA
        rw [max_eq_left (by linarith), mul_zero]
      · rw [hw.2.2 y hys, zero_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [S_neg]
      rw [← Finset.sum_subset (Finset.subset_univ A_set) (fun x _ hx => hf_neg_zero x hx)]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [max_eq_right (le_of_lt (sub_pos.mpr (hA_lt x hx)))]
    · dsimp only [S_pos]
      rw [← Finset.sum_subset (Finset.subset_univ Bp_set) (fun y _ hy => hf_pos_zero y hy)]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [max_eq_right (le_of_lt (sub_pos.mpr (hB_gt y hy)))]
    · intro a
      dsimp only [P_lt]
      have hsub : A_set.filter (· < a) ⊆ Finset.univ.filter (· < a) :=
        Finset.filter_subset_filter _ (Finset.subset_univ A_set)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxA : x ∈ A_set := (Finset.mem_filter.mp hx).1
        rw [max_eq_right (le_of_lt (sub_pos.mpr (hA_lt x hxA)))]
      · intro x hx_univ hx_not
        have hxa : x < a := (Finset.mem_filter.mp hx_univ).2
        have hxA : x ∉ A_set := fun h => hx_not (Finset.mem_filter.mpr ⟨h, hxa⟩)
        exact hf_neg_zero x hxA
    · intro b
      dsimp only [Q_lt]
      have hsub : Bp_set.filter (· < b) ⊆ Finset.univ.filter (· < b) :=
        Finset.filter_subset_filter _ (Finset.subset_univ Bp_set)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hyB : y ∈ Bp_set := (Finset.mem_filter.mp hy).1
        rw [max_eq_right (le_of_lt (sub_pos.mpr (hB_gt y hyB)))]
      · intro y hy_univ hy_not
        have hyb : y < b := (Finset.mem_filter.mp hy_univ).2
        have hyB : y ∉ Bp_set := fun h => hy_not (Finset.mem_filter.mpr ⟨h, hyb⟩)
        exact hf_pos_zero y hyB

  
  have hPerTet : ∀ t ∈ M.tets,
      (∀ τ ∈ kstEmitTets M u c t,
        ∀ w' ∈ zhSimplexCarrier N₀ (zhTetFinset τ),
          σ_inv (L_carr w') = w') ∧
      (∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
        c ≤ pecsLinEval u w →
        L_carr (σ_inv w) = w ∧
        ∃ τ ∈ kstEmitTets M u c t, σ_inv w ∈ zhSimplexCarrier N₀ (zhTetFinset τ)) := by
    intro t ht
    rcases hSplitAB t ht with
      ⟨hAllLt, hEm⟩ |
      ⟨hAllGt, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
      ⟨a₀, a₁, a₂, b, e₀, e₁, e₂, zb, posPar, ha01, ha12, hs_eq, ha₀, ha₁, ha₂, hb,
        he₀, he₁, he₂, hzb, hEm⟩ |
      ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
    · 
      refine ⟨by rw [hEm]; simp, ?_⟩
      intro w hw hcw
      exfalso
      rcases hSimpSums hw (s := zhTetFinset t) (A_set := zhTetFinset t) (Bp_set := ∅)
        (by simp) hAllLt (by simp) with ⟨hSn, hSp, _, _⟩
      simp only [Finset.sum_empty] at hSp
      have hdiff := hLevelDiff w hw.2.1
      have hSn_le : S_neg w ≤ 0 := by linarith
      have hw_sum_s : ∑ x ∈ zhTetFinset t, w x = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hw.2.2 x hx), hw.2.1]
      have hex_pos : ∃ x ∈ zhTetFinset t, 0 < w x := by
        by_contra hnot
        push_neg at hnot
        have h0 : ∑ x ∈ zhTetFinset t, w x = 0 :=
          Finset.sum_eq_zero fun x hx => le_antisymm (hnot x hx) (hw.1 x)
        linarith
      rcases hex_pos with ⟨x₀, hx₀, hwx₀⟩
      have hterm_pos : 0 < w x₀ * (c - u x₀) :=
        mul_pos hwx₀ (sub_pos.mpr (hAllLt x₀ hx₀))
      have hle_Sn : w x₀ * (c - u x₀) ≤ S_neg w := by
        rw [hSn]
        exact Finset.single_le_sum
          (fun x hx => mul_nonneg (hw.1 x) (le_of_lt (sub_pos.mpr (hAllLt x hx)))) hx₀
      linarith

    · 
      let τ : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀ := (z₀, z₁, z₂, z₃)
      have hs0 := hSupp_of_orig t.1 z₀ hz₀
      have hs1 := hSupp_of_orig t.2.1 z₁ hz₁
      have hs2 := hSupp_of_orig t.2.2.1 z₂ hz₂
      have hs3 := hSupp_of_orig t.2.2.2 z₃ hz₃
      rcases hNe_of_card4 (hCard4 t ht) with ⟨hn01, hn02, hn03, hn12, hn13, hn23⟩
      have hz01 : z₀ ≠ z₁ := fun h => hn01 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs1)))
      have hz02 : z₀ ≠ z₂ := fun h => hn02 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs2)))
      have hz03 : z₀ ≠ z₃ := fun h => hn03 (Finset.singleton_injective (hs0.symm.trans ((congrArg suppRaw h).trans hs3)))
      have hz12 : z₁ ≠ z₂ := fun h => hn12 (Finset.singleton_injective (hs1.symm.trans ((congrArg suppRaw h).trans hs2)))
      have hz13 : z₁ ≠ z₃ := fun h => hn13 (Finset.singleton_injective (hs1.symm.trans ((congrArg suppRaw h).trans hs3)))
      have hz23 : z₂ ≠ z₃ := fun h => hn23 (Finset.singleton_injective (hs2.symm.trans ((congrArg suppRaw h).trans hs3)))
      have hSubZ : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ zhTetFinset τ := by
        intro z hsub
        rcases hSupp_sub_dich z (zhTetFinset t) hsub with
          ⟨a, _, ha_s, _, ha_lt, _, _⟩ | ⟨b', hb'_s, _, horig⟩
        · exfalso; linarith [hAllGt a ha_s]
        · dsimp only [zhTetFinset] at hb'_s
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'_s
          dsimp only [τ, zhTetFinset]
          rcases hb'_s with hb' | hb' | hb' | hb'
          · rw [hb', hz₀] at horig; injection horig with h; rw [← h]; simp
          · rw [hb', hz₁] at horig; injection horig with h; rw [← h]; simp
          · rw [hb', hz₂] at horig; injection horig with h; rw [← h]; simp
          · rw [hb', hz₃] at horig; injection horig with h; rw [← h]; simp
      have hCoord04 : ∀ (z_vec : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ zhTetFinset τ → z_vec z = 0) →
          ∀ v : Fin M.n,
            L_carr z_vec v =
              (if v = t.1 then z_vec z₀ else 0) +
              (if v = t.2.1 then z_vec z₁ else 0) +
              (if v = t.2.2.1 then z_vec z₂ else 0) +
              (if v = t.2.2.2 then z_vec z₃ else 0) := by
        intro z_vec hsupp v
        rw [hLcarr_apply, ← Finset.sum_subset (Finset.subset_univ (zhTetFinset τ))
          (fun z _ hz => by rw [hsupp z hz, zero_mul])]
        dsimp only [τ, zhTetFinset]
        rw [hSum4 z₀ z₁ z₂ z₃ _ hz01 hz02 hz03 hz12 hz13 hz23]
        have ht0 := hTerm_orig z_vec t.1 z₀ hz₀ v
        have ht1 := hTerm_orig z_vec t.2.1 z₁ hz₁ v
        have ht2 := hTerm_orig z_vec t.2.2.1 z₂ hz₂ v
        have ht3 := hTerm_orig z_vec t.2.2.2 z₃ hz₃ v
        have hq0 : u t.1 - c ≠ 0 := ne_of_gt (sub_pos.mpr (hAllGt t.1 (by simp [zhTetFinset])))
        have hq1 : u t.2.1 - c ≠ 0 := ne_of_gt (sub_pos.mpr (hAllGt t.2.1 (by simp [zhTetFinset])))
        have hq2 : u t.2.2.1 - c ≠ 0 := ne_of_gt (sub_pos.mpr (hAllGt t.2.2.1 (by simp [zhTetFinset])))
        have hq3 : u t.2.2.2 - c ≠ 0 := ne_of_gt (sub_pos.mpr (hAllGt t.2.2.2 (by simp [zhTetFinset])))
        rw [ht0, ht1, ht2, ht3]
        simp only [mul_div_cancel_right₀ _ hq0, mul_div_cancel_right₀ _ hq1,
          mul_div_cancel_right₀ _ hq2, mul_div_cancel_right₀ _ hq3]
      have hSigVal04 : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          ∀ (b' : Fin M.n) (z : Fin N₀),
            b' ∈ zhTetFinset t → kstOrigIdx M u c b' = some z → σ_inv w z = w b' := by
        intro w hw b' z hb'_s horig
        rcases hSimpSums hw (s := zhTetFinset t) (A_set := ∅) (Bp_set := zhTetFinset t)
          (by simp) (by simp) hAllGt with ⟨hSn, _, _, _⟩
        simp only [Finset.sum_empty] at hSn
        have hQlt_nn : 0 ≤ Q_lt w b' :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hw.1 y) (le_max_left 0 _)
        have hq_pos : 0 < u b' - c := sub_pos.mpr (hAllGt b' hb'_s)
        have hm := hσ_orig_mass w b' z horig
        have hQle : Q_le w b' = Q_lt w b' + w b' * (u b' - c) := by
          dsimp [Q_le]; rw [max_eq_right (le_of_lt hq_pos)]
        rw [hQle, hSn, max_eq_left hQlt_nn] at hm
        have hsub : Q_lt w b' + w b' * (u b' - c) - Q_lt w b' = w b' * (u b' - c) := by ring
        rw [hsub, max_eq_right (mul_nonneg (hw.1 b') (le_of_lt hq_pos))] at hm
        exact mul_right_cancel₀ (ne_of_gt hq_pos) hm
      have hRight04 : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          L_carr (σ_inv w) = w ∧ σ_inv w ∈ zhSimplexCarrier N₀ (zhTetFinset τ) := by
        intro w hw
        have hsupp_sig : ∀ z : Fin N₀, z ∉ zhTetFinset τ → σ_inv w z = 0 :=
          fun z hz => hσ_zero_not_sub w (zhTetFinset t) z hw (fun hsub => hz (hSubZ z hsub))
        have hLw : L_carr (σ_inv w) = w := by
          ext v
          rw [hCoord04 (σ_inv w) hsupp_sig v,
              hSigVal04 w hw t.1 z₀ (by simp [zhTetFinset]) hz₀,
              hSigVal04 w hw t.2.1 z₁ (by simp [zhTetFinset]) hz₁,
              hSigVal04 w hw t.2.2.1 z₂ (by simp [zhTetFinset]) hz₂,
              hSigVal04 w hw t.2.2.2 z₃ (by simp [zhTetFinset]) hz₃]
          by_cases hv0 : v = t.1
          · subst hv0; simp [hn01, hn02, hn03]
          · by_cases hv1 : v = t.2.1
            · subst hv1; simp [hn01.symm, hn12, hn13]
            · by_cases hv2 : v = t.2.2.1
              · subst hv2; simp [hn02.symm, hn12.symm, hn23]
              · by_cases hv3 : v = t.2.2.2
                · subst hv3; simp [hn03.symm, hn13.symm, hn23.symm]
                · simp only [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3, add_zero]
                  exact (hw.2.2 v (by simp [zhTetFinset, hv0, hv1, hv2, hv3])).symm
        refine ⟨hLw, ⟨fun z => hσ_nn w z, ?_, hsupp_sig⟩⟩
        rw [← hLcarr_sum, hLw, hw.2.1]
      refine ⟨?_, ?_⟩
      · intro τ' hτ' w' hw'
        rw [hEm] at hτ'
        have hτ'_eq : τ' = τ := List.mem_singleton.mp hτ'
        rw [hτ'_eq] at hw'
        have hw_mem : L_carr w' ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
          (hRefinement t ht τ (by rw [hEm]; simp [τ]) w' hw').1
        ext z
        by_cases hz : z ∈ zhTetFinset τ
        · dsimp only [τ, zhTetFinset] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz
          · rw [hz, hSigVal04 (L_carr w') hw_mem t.1 z₀ (by simp [zhTetFinset]) hz₀,
                hCoord04 w' hw'.2.2 t.1]
            simp [hn01, hn02, hn03]
          · rw [hz, hSigVal04 (L_carr w') hw_mem t.2.1 z₁ (by simp [zhTetFinset]) hz₁,
                hCoord04 w' hw'.2.2 t.2.1]
            simp [hn01.symm, hn12, hn13]
          · rw [hz, hSigVal04 (L_carr w') hw_mem t.2.2.1 z₂ (by simp [zhTetFinset]) hz₂,
                hCoord04 w' hw'.2.2 t.2.2.1]
            simp [hn02.symm, hn12.symm, hn23]
          · rw [hz, hSigVal04 (L_carr w') hw_mem t.2.2.2 z₃ (by simp [zhTetFinset]) hz₃,
                hCoord04 w' hw'.2.2 t.2.2.2]
            simp [hn03.symm, hn13.symm, hn23.symm]
        · rw [hσ_zero_not_sub (L_carr w') (zhTetFinset t) z hw_mem (fun hsub => hz (hSubZ z hsub)),
              hw'.2.2 z hz]
      · intro w hw _
        exact ⟨(hRight04 w hw).1, τ, by rw [hEm]; simp [τ], (hRight04 w hw).2⟩

    · 
      let τ := kstOrientFix (e₀, e₁, e₂, zb) posPar
      have hs_τ : zhTetFinset τ = {e₀, e₁, e₂, zb} := by
        dsimp only [τ]; rw [hOrientFinset]; rfl
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have ha0b : a₀ ≠ b := fun h => by rw [h] at ha₀; linarith
      have ha1b : a₁ ≠ b := fun h => by rw [h] at ha₁; linarith
      have ha2b : a₂ ≠ b := fun h => by rw [h] at ha₂; linarith
      have hp0 : 0 < c - u a₀ := by linarith
      have hp1 : 0 < c - u a₁ := by linarith
      have hp2 : 0 < c - u a₂ := by linarith
      have hqb : 0 < u b - c := by linarith
      have hc4_τ : (zhTetFinset τ).card = 4 :=
        ((hEmitComb t ht).2 τ (by rw [hEm]; simp [τ])).1
      rw [hs_τ] at hc4_τ
      rcases hNe_of_card4 hc4_τ with ⟨he01, he02, he0b, he12, he1b, he2b⟩
      have hSubZ31 : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ zhTetFinset τ := by
        intro z hsub
        rw [hs_eq] at hsub
        rw [hs_τ]
        rcases hSupp_sub_dich z {a₀, a₁, a₂, b} hsub with
          ⟨x, y, hx_s, hy_s, hx_lt, hy_gt, hcut⟩ | ⟨y, hy_s, hy_gt, horig⟩
        · have hy_eq : y = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
            rcases hy_s with hy | hy | hy | hy
            · exfalso; rw [hy] at hy_gt; linarith
            · exfalso; rw [hy] at hy_gt; linarith
            · exfalso; rw [hy] at hy_gt; linarith
            · exact hy
          rw [hy_eq] at hcut
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_s
          rcases hx_s with hx | hx | hx | hx
          · rw [hx, he₀] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hx, he₁] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hx, he₂] at hcut; injection hcut with h; rw [← h]; simp
          · exfalso; rw [hx] at hx_lt; linarith
        · have hy_eq : y = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
            rcases hy_s with hy | hy | hy | hy
            · exfalso; rw [hy] at hy_gt; linarith
            · exfalso; rw [hy] at hy_gt; linarith
            · exfalso; rw [hy] at hy_gt; linarith
            · exact hy
          rw [hy_eq, hzb] at horig; injection horig with h; rw [← h]; simp
      have hCoord31 : ∀ (z_vec : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ zhTetFinset τ → z_vec z = 0) →
          ∀ v : Fin M.n,
            L_carr z_vec v =
              (if v = a₀ then (z_vec e₀ * ((c - u a₀) * (u b - c) / (u b - u a₀))) / (c - u a₀) else 0) +
              (if v = a₁ then (z_vec e₁ * ((c - u a₁) * (u b - c) / (u b - u a₁))) / (c - u a₁) else 0) +
              (if v = a₂ then (z_vec e₂ * ((c - u a₂) * (u b - c) / (u b - u a₂))) / (c - u a₂) else 0) +
              (if v = b then
                (z_vec e₀ * ((c - u a₀) * (u b - c) / (u b - u a₀)) +
                 z_vec e₁ * ((c - u a₁) * (u b - c) / (u b - u a₁)) +
                 z_vec e₂ * ((c - u a₂) * (u b - c) / (u b - u a₂)) +
                 z_vec zb * (u b - c)) / (u b - c) else 0) := by
        intro z_vec hsupp v
        rw [hLcarr_apply, ← Finset.sum_subset (Finset.subset_univ (zhTetFinset τ))
          (fun z _ hz => by rw [hsupp z hz, zero_mul])]
        rw [hs_τ, hSum4 e₀ e₁ e₂ zb _ he01 he02 he0b he12 he1b he2b]
        have ht0 := hTerm_cut z_vec a₀ b e₀ he₀ v
        have ht1 := hTerm_cut z_vec a₁ b e₁ he₁ v
        have ht2 := hTerm_cut z_vec a₂ b e₂ he₂ v
        have htb := hTerm_orig z_vec b zb hzb v
        rw [ht0, ht1, ht2, htb]
        by_cases hv : v = b
        · subst hv
          simp only [ite_true, if_neg ha0b.symm, if_neg ha1b.symm, if_neg ha2b.symm]
          ring
        · simp only [if_neg hv]
          ring
      have hRight31 : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          c ≤ pecsLinEval u w →
          L_carr (σ_inv w) = w ∧ σ_inv w ∈ zhSimplexCarrier N₀ (zhTetFinset τ) := by
        intro w hw hcw
        have hU_split : zhTetFinset t = ({a₀, a₁, a₂} : Finset (Fin M.n)) ∪ {b} := by
          rw [hs_eq]; exact hFU_split31 a₀ a₁ a₂ b
        have hA_lt31 : ∀ x ∈ ({a₀, a₁, a₂} : Finset (Fin M.n)), u x < c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx <;> [rw [hx]; rw [hx]; rw [hx]] <;> assumption
        have hB_gt31 : ∀ y ∈ ({b} : Finset (Fin M.n)), c < u y := by
          intro y hy; rw [Finset.mem_singleton.mp hy]; exact hb
        rcases hSimpSums hw hU_split hA_lt31 hB_gt31 with ⟨hSn, hSp, _, hQlt_fn⟩
        have hSp_val : S_pos w = w b * (u b - c) := by
          rw [hSp, Finset.sum_singleton]
        have hQlt_b : Q_lt w b = 0 := by
          rw [hQlt_fn b]
          have hemp : ({b} : Finset (Fin M.n)).filter (· < b) = ∅ := by
            ext y; simp; intro h; rw [h]
          rw [hemp, Finset.sum_empty]
        have hQle_b : Q_le w b = S_pos w := by
          dsimp [Q_le]; rw [hQlt_b, zero_add, max_eq_right (le_of_lt hqb), hSp_val]
        have hSn_le_Sp : S_neg w ≤ S_pos w := by
          have := hLevelDiff w hw.2.1; linarith
        have hSn_nn : 0 ≤ S_neg w :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (le_max_left 0 _)
        have hPle_le_Sn : ∀ a' : Fin M.n, P_le w a' ≤ S_neg w := by
          intro a'
          have ha'_not : a' ∉ Finset.univ.filter (· < a') := by simp
          have hins : P_le w a' =
              ∑ x ∈ insert a' (Finset.univ.filter (· < a')), w x * max 0 (c - u x) := by
            rw [Finset.sum_insert ha'_not]; dsimp [P_le]; ring
          rw [hins]
          exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hw.1 x) (le_max_left 0 _)
        have hm_ai : ∀ (a' : Fin M.n) (z : Fin N₀),
            u a' < c → kstCutIdx M u c (a', b) = some z →
            σ_inv w z * ((c - u a') * (u b - c) / (u b - u a')) = w a' * (c - u a') := by
          intro a' z ha'_lt hcut
          rw [hσ_cut_mass w a' b z hcut, hQle_b, hQlt_b]
          have hPlt_nn : 0 ≤ P_lt w a' :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (le_max_left 0 _)
          have hPle_le : P_le w a' ≤ S_pos w := le_trans (hPle_le_Sn a') hSn_le_Sp
          rw [min_eq_left hPle_le, max_eq_left hPlt_nn]
          have hdiff_p : P_le w a' - P_lt w a' = w a' * (c - u a') := by
            dsimp [P_le]; rw [max_eq_right (by linarith)]; ring
          rw [hdiff_p, max_eq_right (mul_nonneg (hw.1 a') (by linarith))]
        have hm0 := hm_ai a₀ e₀ ha₀ he₀
        have hm1 := hm_ai a₁ e₁ ha₁ he₁
        have hm2 := hm_ai a₂ e₂ ha₂ he₂
        have hnb : σ_inv w zb * (u b - c) = S_pos w - S_neg w := by
          rw [hσ_orig_mass w b zb hzb, hQle_b, hQlt_b, max_eq_right hSn_nn,
              max_eq_right (by linarith)]
        have hSn_expand : S_neg w =
            w a₀ * (c - u a₀) + w a₁ * (c - u a₁) + w a₂ * (c - u a₂) := by
          rw [hSn, Finset.sum_insert (by simp [ne_of_lt ha01, ne_of_lt ha02]),
              Finset.sum_pair (ne_of_lt ha12)]
          ring
        have hsupp_sig : ∀ z : Fin N₀, z ∉ zhTetFinset τ → σ_inv w z = 0 :=
          fun z hz => hσ_zero_not_sub w (zhTetFinset t) z hw (fun hsub => hz (hSubZ31 z hsub))
        have hLw : L_carr (σ_inv w) = w := by
          ext v
          have hc := hCoord31 (σ_inv w) hsupp_sig v
          rw [hc, hm0, hm1, hm2, hnb]
          have hsum_b : w a₀ * (c - u a₀) + w a₁ * (c - u a₁) + w a₂ * (c - u a₂) +
              (S_pos w - S_neg w) = w b * (u b - c) := by linarith
          rw [hsum_b, mul_div_cancel_right₀ _ (ne_of_gt hp0),
              mul_div_cancel_right₀ _ (ne_of_gt hp1),
              mul_div_cancel_right₀ _ (ne_of_gt hp2),
              mul_div_cancel_right₀ _ (ne_of_gt hqb)]
          by_cases hv0 : v = a₀
          · subst hv0; simp [ne_of_lt ha01, ne_of_lt ha02, ha0b]
          · by_cases hv1 : v = a₁
            · subst hv1; simp [ne_of_gt ha01, ne_of_lt ha12, ha1b]
            · by_cases hv2 : v = a₂
              · subst hv2; simp [ne_of_gt ha02, ne_of_gt ha12, ha2b]
              · by_cases hvb : v = b
                · subst hvb; simp [ha0b.symm, ha1b.symm, ha2b.symm]
                · simp only [if_neg hv0, if_neg hv1, if_neg hv2, if_neg hvb, add_zero]
                  exact (hw.2.2 v (by rw [hs_eq]; simp [hv0, hv1, hv2, hvb])).symm
        refine ⟨hLw, ⟨fun z => hσ_nn w z, ?_, hsupp_sig⟩⟩
        rw [← hLcarr_sum, hLw, hw.2.1]
      refine ⟨?_, ?_⟩
      · intro τ' hτ' w' hw'
        rw [hEm] at hτ'
        have hτ'_eq : τ' = τ := List.mem_singleton.mp hτ'
        rw [hτ'_eq] at hw'
        rcases hRefinement t ht τ (by rw [hEm]; simp [τ]) w' hw' with ⟨hw_mem, hcw⟩
        rcases hRight31 (L_carr w') hw_mem hcw with ⟨hL_eq, hsig_mem⟩
        have hEq_a0 : L_carr (σ_inv (L_carr w')) a₀ = L_carr w' a₀ := congrFun hL_eq a₀
        have hEq_a1 : L_carr (σ_inv (L_carr w')) a₁ = L_carr w' a₁ := congrFun hL_eq a₁
        have hEq_a2 : L_carr (σ_inv (L_carr w')) a₂ = L_carr w' a₂ := congrFun hL_eq a₂
        have hEq_b  : L_carr (σ_inv (L_carr w')) b  = L_carr w' b  := congrFun hL_eq b
        rw [hCoord31 (σ_inv (L_carr w')) hsig_mem.2.2, hCoord31 w' hw'.2.2] at hEq_a0 hEq_a1 hEq_a2 hEq_b
        simp only [ite_true, if_neg (ne_of_lt ha01), if_neg (ne_of_lt ha02), if_neg ha0b,
          if_neg (ne_of_gt ha01), if_neg (ne_of_lt ha12), if_neg ha1b,
          if_neg (ne_of_gt ha02), if_neg (ne_of_gt ha12), if_neg ha2b,
          if_neg ha0b.symm, if_neg ha1b.symm, if_neg ha2b.symm, add_zero, zero_add] at hEq_a0 hEq_a1 hEq_a2 hEq_b
        have hfac0 : (c - u a₀) * (u b - c) / (u b - u a₀) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp0 hqb) (by linarith))
        have hfac1 : (c - u a₁) * (u b - c) / (u b - u a₁) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp1 hqb) (by linarith))
        have hfac2 : (c - u a₂) * (u b - c) / (u b - u a₂) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp2 hqb) (by linarith))
        have hm0_eq : σ_inv (L_carr w') e₀ * ((c - u a₀) * (u b - c) / (u b - u a₀)) =
            w' e₀ * ((c - u a₀) * (u b - c) / (u b - u a₀)) :=
          hDivInj (ne_of_gt hp0) hEq_a0
        have hm1_eq : σ_inv (L_carr w') e₁ * ((c - u a₁) * (u b - c) / (u b - u a₁)) =
            w' e₁ * ((c - u a₁) * (u b - c) / (u b - u a₁)) :=
          hDivInj (ne_of_gt hp1) hEq_a1
        have hm2_eq : σ_inv (L_carr w') e₂ * ((c - u a₂) * (u b - c) / (u b - u a₂)) =
            w' e₂ * ((c - u a₂) * (u b - c) / (u b - u a₂)) :=
          hDivInj (ne_of_gt hp2) hEq_a2
        have hnb_sum := hDivInj (ne_of_gt hqb) hEq_b
        have hnb_eq : σ_inv (L_carr w') zb * (u b - c) = w' zb * (u b - c) := by
          linarith [hm0_eq, hm1_eq, hm2_eq, hnb_sum]
        ext z
        by_cases hz : z ∈ zhTetFinset τ
        · rw [hs_τ] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz
          · rw [hz]; exact mul_right_cancel₀ hfac0 hm0_eq
          · rw [hz]; exact mul_right_cancel₀ hfac1 hm1_eq
          · rw [hz]; exact mul_right_cancel₀ hfac2 hm2_eq
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hqb) hnb_eq
        · rw [hsig_mem.2.2 z hz, hw'.2.2 z hz]
      · intro w hw hcw
        rcases hRight31 w hw hcw with ⟨hL_eq, hsig_mem⟩
        exact ⟨hL_eq, τ, by rw [hEm]; simp [τ], hsig_mem⟩

    · 
      let Z₆ : Finset (Fin N₀) := {B₀, B₁, B₂, T₀, T₁, T₂}
      let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
      let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
      let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
      have hs_τ₁ : zhTetFinset τ₁ = {B₀, B₁, B₂, T₂} := by dsimp [τ₁]; rw [hOrientFinset]; rfl
      have hs_τ₂ : zhTetFinset τ₂ = {B₀, B₁, T₂, T₁} := by dsimp [τ₂]; rw [hOrientFinset]; rfl
      have hs_τ₃ : zhTetFinset τ₃ = {B₀, T₀, T₁, T₂} := by dsimp [τ₃]; rw [hOrientFinset]; rfl
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hab0 : a ≠ b₀ := fun h => by rw [h] at ha; linarith
      have hab1 : a ≠ b₁ := fun h => by rw [h] at ha; linarith
      have hab2 : a ≠ b₂ := fun h => by rw [h] at ha; linarith
      have hpa : 0 < c - u a := by linarith
      have hq0_pos : 0 < u b₀ - c := by linarith
      have hq1_pos : 0 < u b₁ - c := by linarith
      have hq2_pos : 0 < u b₂ - c := by linarith
      have hsB0 : suppRaw B₀ = {a, b₀} := hSupp_of_cut (a, b₀) B₀ hB₀
      have hsB1 : suppRaw B₁ = {a, b₁} := hSupp_of_cut (a, b₁) B₁ hB₁
      have hsB2 : suppRaw B₂ = {a, b₂} := hSupp_of_cut (a, b₂) B₂ hB₂
      have hsT0 : suppRaw T₀ = {b₀} := hSupp_of_orig b₀ T₀ hT₀
      have hsT1 : suppRaw T₁ = {b₁} := hSupp_of_orig b₁ T₁ hT₁
      have hsT2 : suppRaw T₂ = {b₂} := hSupp_of_orig b₂ T₂ hT₂
      have hPairR : ∀ {x y : Fin M.n}, x ≠ y → c < u x →
          ({a, x} : Finset (Fin M.n)) ≠ {a, y} := by
        intro x y hxy hux heq
        have hx_in : x ∈ ({a, y} : Finset (Fin M.n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hx_in with h | h
        · rw [h] at hux; linarith
        · exact hxy (Finset.mem_singleton.mp h)
      have hPairSing : ∀ {x y : Fin M.n}, c < u y →
          ({a, x} : Finset (Fin M.n)) ≠ {y} := by
        intro x y _ heq
        have ha_in : a ∈ ({y} : Finset (Fin M.n)) := by rw [← heq]; simp
        rw [Finset.mem_singleton.mp ha_in] at ha; linarith
      have h01 : B₀ ≠ B₁ := fun h => hPairR (ne_of_lt hb01) hb₀ (hsB0.symm.trans ((congrArg suppRaw h).trans hsB1))
      have h02 : B₀ ≠ B₂ := fun h => hPairR (ne_of_lt hb02) hb₀ (hsB0.symm.trans ((congrArg suppRaw h).trans hsB2))
      have h03 : B₀ ≠ T₀ := fun h => hPairSing hb₀ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h04 : B₀ ≠ T₁ := fun h => hPairSing hb₁ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h05 : B₀ ≠ T₂ := fun h => hPairSing hb₂ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h12 : B₁ ≠ B₂ := fun h => hPairR (ne_of_lt hb12) hb₁ (hsB1.symm.trans ((congrArg suppRaw h).trans hsB2))
      have h13 : B₁ ≠ T₀ := fun h => hPairSing hb₀ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h14 : B₁ ≠ T₁ := fun h => hPairSing hb₁ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h15 : B₁ ≠ T₂ := fun h => hPairSing hb₂ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h23 : B₂ ≠ T₀ := fun h => hPairSing hb₀ (hsB2.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h24 : B₂ ≠ T₁ := fun h => hPairSing hb₁ (hsB2.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h25 : B₂ ≠ T₂ := fun h => hPairSing hb₂ (hsB2.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h34 : T₀ ≠ T₁ := fun h => (ne_of_lt hb01) (Finset.singleton_injective (hsT0.symm.trans ((congrArg suppRaw h).trans hsT1)))
      have h35 : T₀ ≠ T₂ := fun h => (ne_of_lt hb02) (Finset.singleton_injective (hsT0.symm.trans ((congrArg suppRaw h).trans hsT2)))
      have h45 : T₁ ≠ T₂ := fun h => (ne_of_lt hb12) (Finset.singleton_injective (hsT1.symm.trans ((congrArg suppRaw h).trans hsT2)))
      have hSubZ13 : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ Z₆ := by
        intro z hsub
        rw [hs_eq] at hsub
        dsimp only [Z₆]
        rcases hSupp_sub_dich z {a, b₀, b₁, b₂} hsub with
          ⟨x, y, hx_s, hy_s, hx_lt, hy_gt, hcut⟩ | ⟨y, hy_s, hy_gt, horig⟩
        · have hx_eq : x = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_s
            rcases hx_s with hx | hx | hx | hx
            · exact hx
            · exfalso; rw [hx] at hx_lt; linarith
            · exfalso; rw [hx] at hx_lt; linarith
            · exfalso; rw [hx] at hx_lt; linarith
          rw [hx_eq] at hcut
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
          rcases hy_s with hy | hy | hy | hy
          · exfalso; rw [hy] at hy_gt; linarith
          · rw [hy, hB₀] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hy, hB₁] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hy, hB₂] at hcut; injection hcut with h; rw [← h]; simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
          rcases hy_s with hy | hy | hy | hy
          · exfalso; rw [hy] at hy_gt; linarith
          · rw [hy, hT₀] at horig; injection horig with h; rw [← h]; simp
          · rw [hy, hT₁] at horig; injection horig with h; rw [← h]; simp
          · rw [hy, hT₂] at horig; injection horig with h; rw [← h]; simp
      have hCoord13 : ∀ (z_vec : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ Z₆ → z_vec z = 0) →
          ∀ v : Fin M.n,
            L_carr z_vec v =
              (if v = a then
                (z_vec B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) +
                 z_vec B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) +
                 z_vec B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a))) / (c - u a) else 0) +
              (if v = b₀ then
                (z_vec B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) +
                 z_vec T₀ * (u b₀ - c)) / (u b₀ - c) else 0) +
              (if v = b₁ then
                (z_vec B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) +
                 z_vec T₁ * (u b₁ - c)) / (u b₁ - c) else 0) +
              (if v = b₂ then
                (z_vec B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) +
                 z_vec T₂ * (u b₂ - c)) / (u b₂ - c) else 0) := by
        intro z_vec hsupp v
        rw [hLcarr_apply, ← Finset.sum_subset (Finset.subset_univ Z₆)
          (fun z _ hz => by rw [hsupp z hz, zero_mul])]
        dsimp only [Z₆]
        rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05]),
            Finset.sum_insert (by simp [h12, h13, h14, h15]),
            Finset.sum_insert (by simp [h23, h24, h25]),
            Finset.sum_insert (by simp [h34, h35]),
            Finset.sum_pair h45]
        have htB0 := hTerm_cut z_vec a b₀ B₀ hB₀ v
        have htB1 := hTerm_cut z_vec a b₁ B₁ hB₁ v
        have htB2 := hTerm_cut z_vec a b₂ B₂ hB₂ v
        have htT0 := hTerm_orig z_vec b₀ T₀ hT₀ v
        have htT1 := hTerm_orig z_vec b₁ T₁ hT₁ v
        have htT2 := hTerm_orig z_vec b₂ T₂ hT₂ v
        rw [htB0, htB1, htB2, htT0, htT1, htT2]
        by_cases hva : v = a
        · subst hva
          simp only [ite_true, if_neg hab0, if_neg hab1, if_neg hab2]
          ring
        · by_cases hv0 : v = b₀
          · subst hv0
            simp only [if_neg hab0.symm, ite_true, if_neg (ne_of_lt hb01), if_neg (ne_of_lt hb02)]
            ring
          · by_cases hv1 : v = b₁
            · subst hv1
              simp only [if_neg hab1.symm, if_neg (ne_of_gt hb01), ite_true, if_neg (ne_of_lt hb12)]
              ring
            · by_cases hv2 : v = b₂
              · subst hv2
                simp only [if_neg hab2.symm, if_neg (ne_of_gt hb02), if_neg (ne_of_gt hb12), ite_true]
                ring
              · simp [hva, hv0, hv1, hv2]
      have hCore13 : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          c ≤ pecsLinEval u w →
          let q0 := w b₀ * (u b₀ - c)
          let q1 := q0 + w b₁ * (u b₁ - c)
          L_carr (σ_inv w) = w ∧
          (∀ z : Fin N₀, z ∉ Z₆ → σ_inv w z = 0) ∧
          (∑ z : Fin N₀, σ_inv w z = 1) ∧
          (q1 ≤ S_neg w → σ_inv w T₀ = 0 ∧ σ_inv w T₁ = 0) ∧
          (q0 ≤ S_neg w → S_neg w ≤ q1 → σ_inv w B₂ = 0 ∧ σ_inv w T₀ = 0) ∧
          (S_neg w ≤ q0 → σ_inv w B₁ = 0 ∧ σ_inv w B₂ = 0) := by
        intro w hw hcw q0 q1
        have hU_split : zhTetFinset t = ({a} : Finset (Fin M.n)) ∪ {b₀, b₁, b₂} := by
          rw [hs_eq]; exact hFU_split13 a b₀ b₁ b₂
        have hA_lt13 : ∀ x ∈ ({a} : Finset (Fin M.n)), u x < c := by
          intro x hx; rw [Finset.mem_singleton.mp hx]; exact ha
        have hB_gt13 : ∀ y ∈ ({b₀, b₁, b₂} : Finset (Fin M.n)), c < u y := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy | hy <;> [rw [hy]; rw [hy]; rw [hy]] <;> assumption
        rcases hSimpSums hw hU_split hA_lt13 hB_gt13 with ⟨hSn, hSp, hPlt_fn, hQlt_fn⟩
        have hSn_val : S_neg w = w a * (c - u a) := by rw [hSn, Finset.sum_singleton]
        have hSp_val : S_pos w = q1 + w b₂ * (u b₂ - c) := by
          rw [hSp, Finset.sum_insert (by simp [ne_of_lt hb01, ne_of_lt hb02]),
              Finset.sum_pair (ne_of_lt hb12)]
          dsimp only [q1, q0]; ring
        have hPlt_a : P_lt w a = 0 := by
          rw [hPlt_fn a]
          have hemp : ({a} : Finset (Fin M.n)).filter (· < a) = ∅ := by
            ext x; simp; intro h; rw [h]
          rw [hemp, Finset.sum_empty]
        have hPle_a : P_le w a = S_neg w := by
          dsimp [P_le]; rw [hPlt_a, zero_add, max_eq_right (le_of_lt hpa), hSn_val]
        have hQlt_b0 : Q_lt w b₀ = 0 := by
          rw [hQlt_fn b₀]
          have hemp : ({b₀, b₁, b₂} : Finset (Fin M.n)).filter (· < b₀) = ∅ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy | hy | hy, hlt⟩
              · rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
              · rw [hy] at hlt; exact absurd hlt (not_lt_of_gt hb01)
              · rw [hy] at hlt; exact absurd hlt (not_lt_of_gt hb02)
            · intro hy; simp at hy
          rw [hemp, Finset.sum_empty]
        have hQle_b0 : Q_le w b₀ = q0 := by
          dsimp [Q_le, q0]; rw [hQlt_b0, zero_add, max_eq_right (le_of_lt hq0_pos)]
        have hQlt_b1 : Q_lt w b₁ = q0 := by
          rw [hQlt_fn b₁]
          have hflt : ({b₀, b₁, b₂} : Finset (Fin M.n)).filter (· < b₁) = {b₀} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy | hy | hy, hlt⟩
              · exact hy
              · rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
              · rw [hy] at hlt; exact absurd hlt (not_lt_of_gt hb12)
            · intro hy; rw [hy]; exact ⟨Or.inl rfl, hb01⟩
          rw [hflt, Finset.sum_singleton]
        have hQle_b1 : Q_le w b₁ = q1 := by
          dsimp [Q_le, q1]; rw [hQlt_b1, max_eq_right (le_of_lt hq1_pos)]
        have hQlt_b2 : Q_lt w b₂ = q1 := by
          rw [hQlt_fn b₂]
          have hflt : ({b₀, b₁, b₂} : Finset (Fin M.n)).filter (· < b₂) = {b₀, b₁} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy | hy | hy, hlt⟩
              · exact Or.inl hy
              · exact Or.inr hy
              · rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
            · rintro (hy | hy)
              · rw [hy]; exact ⟨Or.inl rfl, hb02⟩
              · rw [hy]; exact ⟨Or.inr (Or.inl rfl), hb12⟩
          rw [hflt, Finset.sum_pair (ne_of_lt hb01)]
        have hQle_b2 : Q_le w b₂ = S_pos w := by
          dsimp [Q_le]; rw [hQlt_b2, max_eq_right (le_of_lt hq2_pos), hSp_val]
        have hq0_nn : 0 ≤ q0 := mul_nonneg (hw.1 b₀) (le_of_lt hq0_pos)
        have hq01 : q0 ≤ q1 := by
          dsimp [q1]; linarith [mul_nonneg (hw.1 b₁) (le_of_lt hq1_pos)]
        have hq1S : q1 ≤ S_pos w := by
          rw [hSp_val]; linarith [mul_nonneg (hw.1 b₂) (le_of_lt hq2_pos)]
        have hSn_nn : 0 ≤ S_neg w := by
          rw [hSn_val]; exact mul_nonneg (hw.1 a) (le_of_lt hpa)
        have hSn_le_Sp : S_neg w ≤ S_pos w := by
          have := hLevelDiff w hw.2.1; linarith
        have hm0 := hσ_cut_mass w a b₀ B₀ hB₀
        have hm1 := hσ_cut_mass w a b₁ B₁ hB₁
        have hm2 := hσ_cut_mass w a b₂ B₂ hB₂
        have hn0 := hσ_orig_mass w b₀ T₀ hT₀
        have hn1 := hσ_orig_mass w b₁ T₁ hT₁
        have hn2 := hσ_orig_mass w b₂ T₂ hT₂
        rw [hPle_a, hPlt_a, hQle_b0, hQlt_b0] at hm0
        rw [hPle_a, hPlt_a, hQle_b1, hQlt_b1] at hm1
        rw [hPle_a, hPlt_a, hQle_b2, hQlt_b2] at hm2
        rw [hQle_b0, hQlt_b0] at hn0
        rw [hQle_b1, hQlt_b1] at hn1
        rw [hQle_b2, hQlt_b2] at hn2
        
        have hRow_a :
            σ_inv w B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) +
            σ_inv w B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) +
            σ_inv w B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) = w a * (c - u a) := by
          rw [hm0, hm1, hm2,
              hClamp_diff 0 (S_neg w) 0 q0 hSn_nn hq0_nn,
              hClamp_diff 0 (S_neg w) q0 q1 hSn_nn hq01,
              hClamp_diff 0 (S_neg w) q1 (S_pos w) hSn_nn hq1S,
              hClamp_lo 0 (S_neg w) 0 hSn_nn le_rfl,
              hClamp_hi 0 (S_neg w) (S_pos w) hSn_nn hSn_le_Sp]
          linarith [hSn_val]
        
        have hCol_b0 :
            σ_inv w B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) +
            σ_inv w T₀ * (u b₀ - c) = w b₀ * (u b₀ - c) := by
          rw [hm0, hn0, min_comm (S_neg w) q0,
              hClamp_diff 0 q0 0 (S_neg w) hq0_nn hSn_nn,
              hClamp_orig 0 q0 (S_neg w) (S_pos w) hq0_nn (le_trans hq01 hq1S) hSn_le_Sp,
              hClamp_lo 0 q0 0 hq0_nn le_rfl,
              hClamp_hi 0 q0 (S_pos w) hq0_nn (le_trans hq01 hq1S)]
          dsimp [q0]; ring
        
        have hCol_b1 :
            σ_inv w B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) +
            σ_inv w T₁ * (u b₁ - c) = w b₁ * (u b₁ - c) := by
          rw [hm1, hn1, min_comm (S_neg w) q1, max_comm (0 : ℝ) q0,
              hClamp_diff q0 q1 0 (S_neg w) hq01 hSn_nn,
              hClamp_orig q0 q1 (S_neg w) (S_pos w) hq01 hq1S hSn_le_Sp,
              hClamp_lo q0 q1 0 hq01 hq0_nn,
              hClamp_hi q0 q1 (S_pos w) hq01 hq1S]
          dsimp [q1]; ring
        
        have hCol_b2 :
            σ_inv w B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) +
            σ_inv w T₂ * (u b₂ - c) = w b₂ * (u b₂ - c) := by
          rw [hm2, hn2, min_comm (S_neg w) (S_pos w), max_comm (0 : ℝ) q1,
              hClamp_diff q1 (S_pos w) 0 (S_neg w) hq1S hSn_nn,
              hClamp_orig q1 (S_pos w) (S_neg w) (S_pos w) hq1S le_rfl hSn_le_Sp,
              hClamp_lo q1 (S_pos w) 0 hq1S (le_trans hq0_nn hq01),
              hClamp_hi q1 (S_pos w) (S_pos w) hq1S le_rfl]
          linarith [hSp_val]
        have hsupp_Z6 : ∀ z : Fin N₀, z ∉ Z₆ → σ_inv w z = 0 :=
          fun z hz => hσ_zero_not_sub w (zhTetFinset t) z hw (fun hsub => hz (hSubZ13 z hsub))
        have hLw : L_carr (σ_inv w) = w := by
          ext v
          have hc := hCoord13 (σ_inv w) hsupp_Z6 v
          rw [hc, hRow_a, hCol_b0, hCol_b1, hCol_b2,
              mul_div_cancel_right₀ _ (ne_of_gt hpa),
              mul_div_cancel_right₀ _ (ne_of_gt hq0_pos),
              mul_div_cancel_right₀ _ (ne_of_gt hq1_pos),
              mul_div_cancel_right₀ _ (ne_of_gt hq2_pos)]
          by_cases hva : v = a
          · subst hva; simp [hab0, hab1, hab2]
          · by_cases hv0 : v = b₀
            · subst hv0; simp [hab0.symm, ne_of_lt hb01, ne_of_lt hb02]
            · by_cases hv1 : v = b₁
              · subst hv1; simp [hab1.symm, ne_of_gt hb01, ne_of_lt hb12]
              · by_cases hv2 : v = b₂
                · subst hv2; simp [hab2.symm, ne_of_gt hb02, ne_of_gt hb12]
                · simp only [if_neg hva, if_neg hv0, if_neg hv1, if_neg hv2, add_zero]
                  exact (hw.2.2 v (by rw [hs_eq]; simp [hva, hv0, hv1, hv2])).symm
        have hsum1 : ∑ z : Fin N₀, σ_inv w z = 1 := by
          rw [← hLcarr_sum, hLw, hw.2.1]
        have hfacB1 : (c - u a) * (u b₁ - c) / (u b₁ - u a) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hpa hq1_pos) (by linarith))
        have hfacB2 : (c - u a) * (u b₂ - c) / (u b₂ - u a) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hpa hq2_pos) (by linarith))
        refine ⟨hLw, hsupp_Z6, hsum1, ?_, ?_, ?_⟩
        · intro hq1_le
          have hn0_0 : σ_inv w T₀ * (u b₀ - c) = 0 := by
            rw [hn0]; exact max_eq_left (by linarith [le_max_right (0 : ℝ) (S_neg w)])
          have hn1_0 : σ_inv w T₁ * (u b₁ - c) = 0 := by
            rw [hn1]; exact max_eq_left (by linarith [le_max_right q0 (S_neg w)])
          exact ⟨(mul_eq_zero.mp hn0_0).resolve_right (ne_of_gt hq0_pos),
                 (mul_eq_zero.mp hn1_0).resolve_right (ne_of_gt hq1_pos)⟩
        · intro hq0_le hle_q1
          have hm2_0 : σ_inv w B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) = 0 := by
            rw [hm2]
            exact max_eq_left (by linarith [min_le_left (S_neg w) (S_pos w), le_max_right (0 : ℝ) q1])
          have hn0_0 : σ_inv w T₀ * (u b₀ - c) = 0 := by
            rw [hn0]; exact max_eq_left (by linarith [le_max_right (0 : ℝ) (S_neg w)])
          exact ⟨(mul_eq_zero.mp hm2_0).resolve_right hfacB2,
                 (mul_eq_zero.mp hn0_0).resolve_right (ne_of_gt hq0_pos)⟩
        · intro hle_q0
          have hm1_0 : σ_inv w B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) = 0 := by
            rw [hm1]
            exact max_eq_left (by linarith [min_le_left (S_neg w) q1, le_max_right (0 : ℝ) q0])
          have hm2_0 : σ_inv w B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) = 0 := by
            rw [hm2]
            exact max_eq_left (by linarith [min_le_left (S_neg w) (S_pos w), le_max_right (0 : ℝ) q1])
          exact ⟨(mul_eq_zero.mp hm1_0).resolve_right hfacB1,
                 (mul_eq_zero.mp hm2_0).resolve_right hfacB2⟩
      
      have hUniq13 : ∀ (z₁ z₂ : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ Z₆ → z₁ z = 0) →
          (∀ z : Fin N₀, z ∉ Z₆ → z₂ z = 0) →
          L_carr z₁ = L_carr z₂ →
          ((z₁ T₀ = 0 ∧ z₁ T₁ = 0 ∧ z₂ T₀ = 0 ∧ z₂ T₁ = 0) ∨
           (z₁ B₂ = 0 ∧ z₁ T₀ = 0 ∧ z₂ B₂ = 0 ∧ z₂ T₀ = 0) ∨
           (z₁ B₁ = 0 ∧ z₁ B₂ = 0 ∧ z₂ B₁ = 0 ∧ z₂ B₂ = 0)) →
          z₁ = z₂ := by
        intro z₁ z₂ hs₁ hs₂ hL hcases
        have hEq_a  := congrFun hL a
        have hEq_b0 := congrFun hL b₀
        have hEq_b1 := congrFun hL b₁
        have hEq_b2 := congrFun hL b₂
        rw [hCoord13 z₁ hs₁, hCoord13 z₂ hs₂] at hEq_a hEq_b0 hEq_b1 hEq_b2
        simp only [ite_true, if_neg hab0, if_neg hab1, if_neg hab2,
          if_neg hab0.symm, if_neg hab1.symm, if_neg hab2.symm,
          if_neg (ne_of_lt hb01), if_neg (ne_of_lt hb02), if_neg (ne_of_lt hb12),
          if_neg (ne_of_gt hb01), if_neg (ne_of_gt hb02), if_neg (ne_of_gt hb12),
          add_zero, zero_add] at hEq_a hEq_b0 hEq_b1 hEq_b2
        have eq_a  := hDivInj (ne_of_gt hpa) hEq_a
        have eq_b0 := hDivInj (ne_of_gt hq0_pos) hEq_b0
        have eq_b1 := hDivInj (ne_of_gt hq1_pos) hEq_b1
        have eq_b2 := hDivInj (ne_of_gt hq2_pos) hEq_b2
        have hfac0 : (c - u a) * (u b₀ - c) / (u b₀ - u a) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hpa hq0_pos) (by linarith))
        have hfac1 : (c - u a) * (u b₁ - c) / (u b₁ - u a) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hpa hq1_pos) (by linarith))
        have hfac2 : (c - u a) * (u b₂ - c) / (u b₂ - u a) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hpa hq2_pos) (by linarith))
        have hMassEq :
            z₁ B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) =
              z₂ B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) ∧
            z₁ B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) =
              z₂ B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) ∧
            z₁ B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) =
              z₂ B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) ∧
            z₁ T₀ * (u b₀ - c) = z₂ T₀ * (u b₀ - c) ∧
            z₁ T₁ * (u b₁ - c) = z₂ T₁ * (u b₁ - c) ∧
            z₁ T₂ * (u b₂ - c) = z₂ T₂ * (u b₂ - c) := by
          rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a eq_b0 eq_b1 eq_b2 ⊢
            refine ⟨by linarith, by linarith, by linarith, trivial, trivial, by linarith⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a eq_b0 eq_b1 eq_b2 ⊢
            refine ⟨by linarith, by linarith, trivial, trivial, by linarith, by linarith⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a eq_b0 eq_b1 eq_b2 ⊢
            refine ⟨by linarith, trivial, trivial, by linarith, by linarith, by linarith⟩
        ext z
        by_cases hz : z ∈ Z₆
        · dsimp only [Z₆] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz | hz
          · rw [hz]; exact mul_right_cancel₀ hfac0 hMassEq.1
          · rw [hz]; exact mul_right_cancel₀ hfac1 hMassEq.2.1
          · rw [hz]; exact mul_right_cancel₀ hfac2 hMassEq.2.2.1
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hq0_pos) hMassEq.2.2.2.1
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hq1_pos) hMassEq.2.2.2.2.1
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hq2_pos) hMassEq.2.2.2.2.2
        · rw [hs₁ z hz, hs₂ z hz]
      refine ⟨?_, ?_⟩
      · intro τ' hτ' w' hw'
        have hτ'_mem : τ' = τ₁ ∨ τ' = τ₂ ∨ τ' = τ₃ := by
          rw [hEm] at hτ'; simpa [kstPrism3, τ₁, τ₂, τ₃] using hτ'
        have hw'_Z6 : ∀ z : Fin N₀, z ∉ Z₆ → w' z = 0 := by
          intro z hz
          apply hw'.2.2 z
          intro hz_τ
          apply hz
          dsimp only [Z₆]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hτ'_mem with hτ' | hτ' | hτ'
          · rw [hτ', hs_τ₁] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · rw [hτ', hs_τ₂] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [hτ', hs_τ₃] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        rcases hRefinement t ht τ' hτ' w' hw' with ⟨hw_mem, hcw⟩
        obtain ⟨w, hw_eq⟩ : ∃ w, w = L_carr w' := ⟨L_carr w', rfl⟩
        rw [← hw_eq] at hw_mem hcw
        rcases hCore13 w hw_mem hcw with ⟨hLw, hsupp_sig, _, hC1, hC2, hC3⟩
        have hSn_w : S_neg w = w a * (c - u a) := by
          have hU_split : zhTetFinset t = ({a} : Finset (Fin M.n)) ∪ {b₀, b₁, b₂} := by
            rw [hs_eq]; exact hFU_split13 a b₀ b₁ b₂
          rcases hSimpSums hw_mem hU_split
            (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ha)
            (fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy | hy | hy <;> [rw [hy]; rw [hy]; rw [hy]] <;> assumption) with ⟨hSn, _, _, _⟩
          rw [hSn, Finset.sum_singleton]
        have hwa_eq : w a * (c - u a) =
            w' B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) +
            w' B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) +
            w' B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) := by
          rw [hw_eq, hCoord13 w' hw'_Z6 a]
          simp only [ite_true, if_neg hab0, if_neg hab1, if_neg hab2, add_zero]
          exact hDivMul _ _ (ne_of_gt hpa)
        have hwb0_eq : w b₀ * (u b₀ - c) =
            w' B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) + w' T₀ * (u b₀ - c) := by
          rw [hw_eq, hCoord13 w' hw'_Z6 b₀]
          simp only [if_neg hab0.symm, ite_true, if_neg (ne_of_lt hb01), if_neg (ne_of_lt hb02),
            zero_add, add_zero]
          exact hDivMul _ _ (ne_of_gt hq0_pos)
        have hwb1_eq : w b₁ * (u b₁ - c) =
            w' B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) + w' T₁ * (u b₁ - c) := by
          rw [hw_eq, hCoord13 w' hw'_Z6 b₁]
          simp only [if_neg hab1.symm, if_neg (ne_of_gt hb01), ite_true, if_neg (ne_of_lt hb12),
            zero_add, add_zero]
          exact hDivMul _ _ (ne_of_gt hq1_pos)
        have hm0'_nn : 0 ≤ w' B₀ * ((c - u a) * (u b₀ - c) / (u b₀ - u a)) :=
          mul_nonneg (hw'.1 B₀) (div_nonneg (le_of_lt (mul_pos hpa hq0_pos)) (by linarith))
        have hm1'_nn : 0 ≤ w' B₁ * ((c - u a) * (u b₁ - c) / (u b₁ - u a)) :=
          mul_nonneg (hw'.1 B₁) (div_nonneg (le_of_lt (mul_pos hpa hq1_pos)) (by linarith))
        have hm2'_nn : 0 ≤ w' B₂ * ((c - u a) * (u b₂ - c) / (u b₂ - u a)) :=
          mul_nonneg (hw'.1 B₂) (div_nonneg (le_of_lt (mul_pos hpa hq2_pos)) (by linarith))
        have hn0'_nn : 0 ≤ w' T₀ * (u b₀ - c) := mul_nonneg (hw'.1 T₀) (le_of_lt hq0_pos)
        have hn1'_nn : 0 ≤ w' T₁ * (u b₁ - c) := mul_nonneg (hw'.1 T₁) (le_of_lt hq1_pos)
        rcases hτ'_mem with hτ' | hτ' | hτ'
        · rw [hτ'] at hw'
          have hw'T0 : w' T₀ = 0 := hw'.2.2 T₀ (by rw [hs_τ₁]; simp [h03.symm, h13.symm, h23.symm, h35])
          have hw'T1 : w' T₁ = 0 := hw'.2.2 T₁ (by rw [hs_τ₁]; simp [h04.symm, h14.symm, h24.symm, h45])
          have hq1_le : w b₀ * (u b₀ - c) + w b₁ * (u b₁ - c) ≤ S_neg w := by
            simp only [hSn_w, hwa_eq, hwb0_eq, hwb1_eq, hw'T0, hw'T1, zero_mul, add_zero]
            linarith
          rcases hC1 hq1_le with ⟨hsT0_0, hsT1_0⟩
          rw [← hw_eq]
          exact hUniq13 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inl ⟨hsT0_0, hsT1_0, hw'T0, hw'T1⟩)
        · rw [hτ'] at hw'
          have hw'B2 : w' B₂ = 0 := hw'.2.2 B₂ (by rw [hs_τ₂]; simp [h02.symm, h12.symm, h25, h24])
          have hw'T0 : w' T₀ = 0 := hw'.2.2 T₀ (by rw [hs_τ₂]; simp [h03.symm, h13.symm, h35, h34])
          have hq0_le : w b₀ * (u b₀ - c) ≤ S_neg w := by
            simp only [hSn_w, hwa_eq, hwb0_eq, hw'B2, hw'T0, zero_mul, add_zero]
            linarith
          have hle_q1 : S_neg w ≤ w b₀ * (u b₀ - c) + w b₁ * (u b₁ - c) := by
            simp only [hSn_w, hwa_eq, hwb0_eq, hwb1_eq, hw'B2, hw'T0, zero_mul, add_zero]
            linarith
          rcases hC2 hq0_le hle_q1 with ⟨hsB2_0, hsT0_0⟩
          rw [← hw_eq]
          exact hUniq13 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inr (Or.inl ⟨hsB2_0, hsT0_0, hw'B2, hw'T0⟩))
        · rw [hτ'] at hw'
          have hw'B1 : w' B₁ = 0 := hw'.2.2 B₁ (by rw [hs_τ₃]; simp [h01.symm, h13, h14, h15])
          have hw'B2 : w' B₂ = 0 := hw'.2.2 B₂ (by rw [hs_τ₃]; simp [h02.symm, h23, h24, h25])
          have hle_q0 : S_neg w ≤ w b₀ * (u b₀ - c) := by
            simp only [hSn_w, hwa_eq, hwb0_eq, hw'B1, hw'B2, zero_mul, add_zero]
            linarith
          rcases hC3 hle_q0 with ⟨hsB1_0, hsB2_0⟩
          rw [← hw_eq]
          exact hUniq13 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inr (Or.inr ⟨hsB1_0, hsB2_0, hw'B1, hw'B2⟩))
      · intro w hw hcw
        rcases hCore13 w hw hcw with ⟨hLw, hsupp_sig, hsum1, hC1, hC2, hC3⟩
        refine ⟨hLw, ?_⟩
        let q0 := w b₀ * (u b₀ - c)
        let q1 := q0 + w b₁ * (u b₁ - c)
        rcases le_total q1 (S_neg w) with h1 | h1
        · rcases hC1 h1 with ⟨hzT0, hzT1⟩
          refine ⟨τ₁, by rw [hEm]; simp [kstPrism3, τ₁], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
          intro z hz_not
          by_cases hzZ : z ∈ Z₆
          · dsimp only [Z₆] at hzZ
            rw [hs_τ₁] at hz_not
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
            rcases hzZ with hz | hz | hz | hz | hz | hz
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
            · rw [hz]; exact hzT0
            · rw [hz]; exact hzT1
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
          · exact hsupp_sig z hzZ
        · rcases le_total q0 (S_neg w) with h2 | h2
          · rcases hC2 h2 h1 with ⟨hzB2, hzT0⟩
            refine ⟨τ₂, by rw [hEm]; simp [kstPrism3, τ₂], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
            intro z hz_not
            by_cases hzZ : z ∈ Z₆
            · dsimp only [Z₆] at hzZ
              rw [hs_τ₂] at hz_not
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
              rcases hzZ with hz | hz | hz | hz | hz | hz
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
              · rw [hz]; exact hzB2
              · rw [hz]; exact hzT0
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
            · exact hsupp_sig z hzZ
          · rcases hC3 h2 with ⟨hzB1, hzB2⟩
            refine ⟨τ₃, by rw [hEm]; simp [kstPrism3, τ₃], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
            intro z hz_not
            by_cases hzZ : z ∈ Z₆
            · dsimp only [Z₆] at hzZ
              rw [hs_τ₃] at hz_not
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
              rcases hzZ with hz | hz | hz | hz | hz | hz
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
              · rw [hz]; exact hzB1
              · rw [hz]; exact hzB2
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
            · exact hsupp_sig z hzZ

    · 
      let Z₆ : Finset (Fin N₀) := {B₀, B₁, B₂, T₀, T₁, T₂}
      let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
      let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
      let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
      have hs_τ₁ : zhTetFinset τ₁ = {B₀, B₁, B₂, T₂} := by dsimp [τ₁]; rw [hOrientFinset]; rfl
      have hs_τ₂ : zhTetFinset τ₂ = {B₀, B₁, T₂, T₁} := by dsimp [τ₂]; rw [hOrientFinset]; rfl
      have hs_τ₃ : zhTetFinset τ₃ = {B₀, T₀, T₁, T₂} := by dsimp [τ₃]; rw [hOrientFinset]; rfl
      have ha0b0 : a₀ ≠ b₀ := fun h => by rw [h] at ha₀; linarith
      have ha0b1 : a₀ ≠ b₁ := fun h => by rw [h] at ha₀; linarith
      have ha1b0 : a₁ ≠ b₀ := fun h => by rw [h] at ha₁; linarith
      have ha1b1 : a₁ ≠ b₁ := fun h => by rw [h] at ha₁; linarith
      have hp0_pos : 0 < c - u a₀ := by linarith
      have hp1_pos : 0 < c - u a₁ := by linarith
      have hq0_pos : 0 < u b₀ - c := by linarith
      have hq1_pos : 0 < u b₁ - c := by linarith
      have hsB0 : suppRaw B₀ = {a₀, b₀} := hSupp_of_cut (a₀, b₀) B₀ hB₀
      have hsB1 : suppRaw B₁ = {a₁, b₀} := hSupp_of_cut (a₁, b₀) B₁ hB₁
      have hsB2 : suppRaw B₂ = {b₀} := hSupp_of_orig b₀ B₂ hB₂
      have hsT0 : suppRaw T₀ = {a₀, b₁} := hSupp_of_cut (a₀, b₁) T₀ hT₀
      have hsT1 : suppRaw T₁ = {a₁, b₁} := hSupp_of_cut (a₁, b₁) T₁ hT₁
      have hsT2 : suppRaw T₂ = {b₁} := hSupp_of_orig b₁ T₂ hT₂
      have hCutCut : ∀ {x₁ y₁ x₂ y₂ : Fin M.n},
          (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → u x₁ < c → c < u y₁ → u x₂ < c → c < u y₂ →
          ({x₁, y₁} : Finset (Fin M.n)) ≠ {x₂, y₂} := by
        intro x₁ y₁ x₂ y₂ hne hx₁ hy₁ hx₂ hy₂ heq
        have hx_in : x₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        have hy_in : y₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        have hxeq : x₁ = x₂ := by
          rcases Finset.mem_insert.mp hx_in with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at hx₁; exfalso; linarith
        have hyeq : y₁ = y₂ := by
          rcases Finset.mem_insert.mp hy_in with h | h
          · rw [h] at hy₁; exfalso; linarith
          · exact Finset.mem_singleton.mp h
        rcases hne with h | h
        · exact h hxeq
        · exact h hyeq
      have hCutSing : ∀ {x y₁ y₂ : Fin M.n}, u x < c → c < u y₂ →
          ({x, y₁} : Finset (Fin M.n)) ≠ {y₂} := by
        intro x y₁ y₂ hux huy₂ heq
        have hx_in : x ∈ ({y₂} : Finset (Fin M.n)) := by rw [← heq]; simp
        rw [Finset.mem_singleton.mp hx_in] at hux; linarith
      have h01 : B₀ ≠ B₁ := fun h => hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₀ ha₁ hb₀ (hsB0.symm.trans ((congrArg suppRaw h).trans hsB1))
      have h02 : B₀ ≠ B₂ := fun h => hCutSing ha₀ hb₀ (hsB0.symm.trans ((congrArg suppRaw h).trans hsB2))
      have h03 : B₀ ≠ T₀ := fun h => hCutCut (Or.inr (ne_of_lt hb01)) ha₀ hb₀ ha₀ hb₁ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h04 : B₀ ≠ T₁ := fun h => hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₀ ha₁ hb₁ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h05 : B₀ ≠ T₂ := fun h => hCutSing ha₀ hb₁ (hsB0.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h12 : B₁ ≠ B₂ := fun h => hCutSing ha₁ hb₀ (hsB1.symm.trans ((congrArg suppRaw h).trans hsB2))
      have h13 : B₁ ≠ T₀ := fun h => hCutCut (Or.inl (ne_of_gt ha01)) ha₁ hb₀ ha₀ hb₁ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h14 : B₁ ≠ T₁ := fun h => hCutCut (Or.inr (ne_of_lt hb01)) ha₁ hb₀ ha₁ hb₁ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h15 : B₁ ≠ T₂ := fun h => hCutSing ha₁ hb₁ (hsB1.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h23 : B₂ ≠ T₀ := fun h => (hCutSing ha₀ hb₀).symm (hsB2.symm.trans ((congrArg suppRaw h).trans hsT0))
      have h24 : B₂ ≠ T₁ := fun h => (hCutSing ha₁ hb₀).symm (hsB2.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h25 : B₂ ≠ T₂ := fun h => (ne_of_lt hb01) (Finset.singleton_injective (hsB2.symm.trans ((congrArg suppRaw h).trans hsT2)))
      have h34 : T₀ ≠ T₁ := fun h => hCutCut (Or.inl (ne_of_lt ha01)) ha₀ hb₁ ha₁ hb₁ (hsT0.symm.trans ((congrArg suppRaw h).trans hsT1))
      have h35 : T₀ ≠ T₂ := fun h => hCutSing ha₀ hb₁ (hsT0.symm.trans ((congrArg suppRaw h).trans hsT2))
      have h45 : T₁ ≠ T₂ := fun h => hCutSing ha₁ hb₁ (hsT1.symm.trans ((congrArg suppRaw h).trans hsT2))
      have hSubZ22 : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ Z₆ := by
        intro z hsub
        rw [hs_eq] at hsub
        dsimp only [Z₆]
        rcases hSupp_sub_dich z {a₀, a₁, b₀, b₁} hsub with
          ⟨x, y, hx_s, hy_s, hx_lt, hy_gt, hcut⟩ | ⟨y, hy_s, hy_gt, horig⟩
        · have hx_or : x = a₀ ∨ x = a₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_s
            rcases hx_s with hx | hx | hx | hx
            · exact Or.inl hx
            · exact Or.inr hx
            · exfalso; rw [hx] at hx_lt; linarith
            · exfalso; rw [hx] at hx_lt; linarith
          have hy_or : y = b₀ ∨ y = b₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
            rcases hy_s with hy | hy | hy | hy
            · exfalso; rw [hy] at hy_gt; linarith
            · exfalso; rw [hy] at hy_gt; linarith
            · exact Or.inl hy
            · exact Or.inr hy
          rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
          · rw [hx, hy, hB₀] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hx, hy, hT₀] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hx, hy, hB₁] at hcut; injection hcut with h; rw [← h]; simp
          · rw [hx, hy, hT₁] at hcut; injection hcut with h; rw [← h]; simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy_s
          rcases hy_s with hy | hy | hy | hy
          · exfalso; rw [hy] at hy_gt; linarith
          · exfalso; rw [hy] at hy_gt; linarith
          · rw [hy, hB₂] at horig; injection horig with h; rw [← h]; simp
          · rw [hy, hT₂] at horig; injection horig with h; rw [← h]; simp
      have hCoord22 : ∀ (z_vec : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ Z₆ → z_vec z = 0) →
          ∀ v : Fin M.n,
            L_carr z_vec v =
              (if v = a₀ then
                (z_vec B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
                 z_vec T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀))) / (c - u a₀) else 0) +
              (if v = a₁ then
                (z_vec B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
                 z_vec T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁))) / (c - u a₁) else 0) +
              (if v = b₀ then
                (z_vec B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
                 z_vec B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
                 z_vec B₂ * (u b₀ - c)) / (u b₀ - c) else 0) +
              (if v = b₁ then
                (z_vec T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) +
                 z_vec T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) +
                 z_vec T₂ * (u b₁ - c)) / (u b₁ - c) else 0) := by
        intro z_vec hsupp v
        rw [hLcarr_apply, ← Finset.sum_subset (Finset.subset_univ Z₆)
          (fun z _ hz => by rw [hsupp z hz, zero_mul])]
        dsimp only [Z₆]
        rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05]),
            Finset.sum_insert (by simp [h12, h13, h14, h15]),
            Finset.sum_insert (by simp [h23, h24, h25]),
            Finset.sum_insert (by simp [h34, h35]),
            Finset.sum_pair h45]
        have htB0 := hTerm_cut z_vec a₀ b₀ B₀ hB₀ v
        have htB1 := hTerm_cut z_vec a₁ b₀ B₁ hB₁ v
        have htB2 := hTerm_orig z_vec b₀ B₂ hB₂ v
        have htT0 := hTerm_cut z_vec a₀ b₁ T₀ hT₀ v
        have htT1 := hTerm_cut z_vec a₁ b₁ T₁ hT₁ v
        have htT2 := hTerm_orig z_vec b₁ T₂ hT₂ v
        rw [htB0, htB1, htB2, htT0, htT1, htT2]
        by_cases hva0 : v = a₀
        · subst hva0
          simp only [ite_true, if_neg (ne_of_lt ha01), if_neg ha0b0, if_neg ha0b1]
          ring
        · by_cases hva1 : v = a₁
          · subst hva1
            simp only [if_neg (ne_of_gt ha01), ite_true, if_neg ha1b0, if_neg ha1b1]
            ring
          · by_cases hvb0 : v = b₀
            · subst hvb0
              simp only [if_neg ha0b0.symm, if_neg ha1b0.symm, ite_true, if_neg (ne_of_lt hb01)]
              ring
            · by_cases hvb1 : v = b₁
              · subst hvb1
                simp only [if_neg ha0b1.symm, if_neg ha1b1.symm, if_neg (ne_of_gt hb01), ite_true]
                ring
              · simp [hva0, hva1, hvb0, hvb1]
      have hCore22 : ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
          c ≤ pecsLinEval u w →
          let p0 := w a₀ * (c - u a₀)
          let q0 := w b₀ * (u b₀ - c)
          L_carr (σ_inv w) = w ∧
          (∀ z : Fin N₀, z ∉ Z₆ → σ_inv w z = 0) ∧
          (∑ z : Fin N₀, σ_inv w z = 1) ∧
          (S_neg w ≤ q0 → σ_inv w T₀ = 0 ∧ σ_inv w T₁ = 0) ∧
          (p0 ≤ q0 → q0 ≤ S_neg w → σ_inv w B₂ = 0 ∧ σ_inv w T₀ = 0) ∧
          (q0 ≤ p0 → σ_inv w B₁ = 0 ∧ σ_inv w B₂ = 0) := by
        intro w hw hcw p0 q0
        have hU_split : zhTetFinset t = ({a₀, a₁} : Finset (Fin M.n)) ∪ {b₀, b₁} := by
          rw [hs_eq]; exact hFU_split22 a₀ a₁ b₀ b₁
        have hA_lt22 : ∀ x ∈ ({a₀, a₁} : Finset (Fin M.n)), u x < c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx <;> [rw [hx]; rw [hx]] <;> assumption
        have hB_gt22 : ∀ y ∈ ({b₀, b₁} : Finset (Fin M.n)), c < u y := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> [rw [hy]; rw [hy]] <;> assumption
        rcases hSimpSums hw hU_split hA_lt22 hB_gt22 with ⟨hSn, hSp, hPlt_fn, hQlt_fn⟩
        have hSn_val : S_neg w = p0 + w a₁ * (c - u a₁) := by
          rw [hSn, Finset.sum_pair (ne_of_lt ha01)]
        have hSp_val : S_pos w = q0 + w b₁ * (u b₁ - c) := by
          rw [hSp, Finset.sum_pair (ne_of_lt hb01)]
        have hPlt_a0 : P_lt w a₀ = 0 := by
          rw [hPlt_fn a₀]
          have hemp : ({a₀, a₁} : Finset (Fin M.n)).filter (· < a₀) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx, hlt⟩
              · rw [hx] at hlt; exact absurd hlt (lt_irrefl _)
              · rw [hx] at hlt; exact absurd hlt (not_lt_of_gt ha01)
            · intro hx; simp at hx
          rw [hemp, Finset.sum_empty]
        have hPle_a0 : P_le w a₀ = p0 := by
          dsimp [P_le, p0]; rw [hPlt_a0, zero_add, max_eq_right (le_of_lt hp0_pos)]
        have hPlt_a1 : P_lt w a₁ = p0 := by
          rw [hPlt_fn a₁]
          have hflt : ({a₀, a₁} : Finset (Fin M.n)).filter (· < a₁) = {a₀} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx, hlt⟩
              · exact hx
              · rw [hx] at hlt; exact absurd hlt (lt_irrefl _)
            · intro hx; rw [hx]; exact ⟨Or.inl rfl, ha01⟩
          rw [hflt, Finset.sum_singleton]
        have hPle_a1 : P_le w a₁ = S_neg w := by
          dsimp [P_le]; rw [hPlt_a1, max_eq_right (le_of_lt hp1_pos), hSn_val]
        have hQlt_b0 : Q_lt w b₀ = 0 := by
          rw [hQlt_fn b₀]
          have hemp : ({b₀, b₁} : Finset (Fin M.n)).filter (· < b₀) = ∅ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy | hy, hlt⟩
              · rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
              · rw [hy] at hlt; exact absurd hlt (not_lt_of_gt hb01)
            · intro hy; simp at hy
          rw [hemp, Finset.sum_empty]
        have hQle_b0 : Q_le w b₀ = q0 := by
          dsimp [Q_le, q0]; rw [hQlt_b0, zero_add, max_eq_right (le_of_lt hq0_pos)]
        have hQlt_b1 : Q_lt w b₁ = q0 := by
          rw [hQlt_fn b₁]
          have hflt : ({b₀, b₁} : Finset (Fin M.n)).filter (· < b₁) = {b₀} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hy | hy, hlt⟩
              · exact hy
              · rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
            · intro hy; rw [hy]; exact ⟨Or.inl rfl, hb01⟩
          rw [hflt, Finset.sum_singleton]
        have hQle_b1 : Q_le w b₁ = S_pos w := by
          dsimp [Q_le]; rw [hQlt_b1, max_eq_right (le_of_lt hq1_pos), hSp_val]
        have hp0_nn : 0 ≤ p0 := mul_nonneg (hw.1 a₀) (le_of_lt hp0_pos)
        have hp0S : p0 ≤ S_neg w := by
          rw [hSn_val]; linarith [mul_nonneg (hw.1 a₁) (le_of_lt hp1_pos)]
        have hq0_nn : 0 ≤ q0 := mul_nonneg (hw.1 b₀) (le_of_lt hq0_pos)
        have hq0S : q0 ≤ S_pos w := by
          rw [hSp_val]; linarith [mul_nonneg (hw.1 b₁) (le_of_lt hq1_pos)]
        have hSn_le_Sp : S_neg w ≤ S_pos w := by
          have := hLevelDiff w hw.2.1; linarith
        have hm00 := hσ_cut_mass w a₀ b₀ B₀ hB₀
        have hm10 := hσ_cut_mass w a₁ b₀ B₁ hB₁
        have hn0  := hσ_orig_mass w b₀ B₂ hB₂
        have hm01 := hσ_cut_mass w a₀ b₁ T₀ hT₀
        have hm11 := hσ_cut_mass w a₁ b₁ T₁ hT₁
        have hn1  := hσ_orig_mass w b₁ T₂ hT₂
        rw [hPle_a0, hPlt_a0, hQle_b0, hQlt_b0] at hm00
        rw [hPle_a1, hPlt_a1, hQle_b0, hQlt_b0] at hm10
        rw [hQle_b0, hQlt_b0] at hn0
        rw [hPle_a0, hPlt_a0, hQle_b1, hQlt_b1] at hm01
        rw [hPle_a1, hPlt_a1, hQle_b1, hQlt_b1] at hm11
        rw [hQle_b1, hQlt_b1] at hn1
        
        have hRow_a0 :
            σ_inv w B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
            σ_inv w T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) = w a₀ * (c - u a₀) := by
          rw [hm00, hm01,
              hClamp_diff 0 p0 0 q0 hp0_nn hq0_nn,
              hClamp_diff 0 p0 q0 (S_pos w) hp0_nn hq0S,
              hClamp_lo 0 p0 0 hp0_nn le_rfl,
              hClamp_hi 0 p0 (S_pos w) hp0_nn (le_trans hp0S hSn_le_Sp)]
          dsimp [p0]; ring
        
        have hRow_a1 :
            σ_inv w B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
            σ_inv w T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) = w a₁ * (c - u a₁) := by
          rw [hm10, hm11,
              hClamp_diff p0 (S_neg w) 0 q0 hp0S hq0_nn,
              hClamp_diff p0 (S_neg w) q0 (S_pos w) hp0S hq0S,
              hClamp_lo p0 (S_neg w) 0 hp0S hp0_nn,
              hClamp_hi p0 (S_neg w) (S_pos w) hp0S hSn_le_Sp]
          linarith [hSn_val]
        
        have hCol_b0 :
            σ_inv w B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
            σ_inv w B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
            σ_inv w B₂ * (u b₀ - c) = w b₀ * (u b₀ - c) := by
          rw [hm00, hm10, hn0,
              min_comm p0 q0, min_comm (S_neg w) q0, max_comm p0 (0 : ℝ),
              hClamp_diff 0 q0 0 p0 hq0_nn hp0_nn,
              hClamp_diff 0 q0 p0 (S_neg w) hq0_nn hp0S,
              hClamp_orig 0 q0 (S_neg w) (S_pos w) hq0_nn hq0S hSn_le_Sp,
              hClamp_lo 0 q0 0 hq0_nn le_rfl,
              hClamp_hi 0 q0 (S_pos w) hq0_nn hq0S]
          dsimp [q0]; ring
        
        have hCol_b1 :
            σ_inv w T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) +
            σ_inv w T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) +
            σ_inv w T₂ * (u b₁ - c) = w b₁ * (u b₁ - c) := by
          rw [hm01, hm11, hn1,
              min_comm p0 (S_pos w), min_comm (S_neg w) (S_pos w),
              max_comm (0 : ℝ) q0, max_comm p0 q0,
              hClamp_diff q0 (S_pos w) 0 p0 hq0S hp0_nn,
              hClamp_diff q0 (S_pos w) p0 (S_neg w) hq0S hp0S,
              hClamp_orig q0 (S_pos w) (S_neg w) (S_pos w) hq0S le_rfl hSn_le_Sp,
              hClamp_lo q0 (S_pos w) 0 hq0S hq0_nn,
              hClamp_hi q0 (S_pos w) (S_pos w) hq0S le_rfl]
          linarith [hSp_val]
        have hsupp_Z6 : ∀ z : Fin N₀, z ∉ Z₆ → σ_inv w z = 0 :=
          fun z hz => hσ_zero_not_sub w (zhTetFinset t) z hw (fun hsub => hz (hSubZ22 z hsub))
        have hLw : L_carr (σ_inv w) = w := by
          ext v
          have hc := hCoord22 (σ_inv w) hsupp_Z6 v
          rw [hc, hRow_a0, hRow_a1, hCol_b0, hCol_b1,
              mul_div_cancel_right₀ _ (ne_of_gt hp0_pos),
              mul_div_cancel_right₀ _ (ne_of_gt hp1_pos),
              mul_div_cancel_right₀ _ (ne_of_gt hq0_pos),
              mul_div_cancel_right₀ _ (ne_of_gt hq1_pos)]
          by_cases hva0 : v = a₀
          · subst hva0; simp [ne_of_lt ha01, ha0b0, ha0b1]
          · by_cases hva1 : v = a₁
            · subst hva1; simp [ne_of_gt ha01, ha1b0, ha1b1]
            · by_cases hvb0 : v = b₀
              · subst hvb0; simp [ha0b0.symm, ha1b0.symm, ne_of_lt hb01]
              · by_cases hvb1 : v = b₁
                · subst hvb1; simp [ha0b1.symm, ha1b1.symm, ne_of_gt hb01]
                · simp only [if_neg hva0, if_neg hva1, if_neg hvb0, if_neg hvb1, add_zero]
                  exact (hw.2.2 v (by rw [hs_eq]; simp [hva0, hva1, hvb0, hvb1])).symm
        have hsum1 : ∑ z : Fin N₀, σ_inv w z = 1 := by
          rw [← hLcarr_sum, hLw, hw.2.1]
        have hfacB1 : (c - u a₁) * (u b₀ - c) / (u b₀ - u a₁) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp1_pos hq0_pos) (by linarith))
        have hfacT0 : (c - u a₀) * (u b₁ - c) / (u b₁ - u a₀) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp0_pos hq1_pos) (by linarith))
        have hfacT1 : (c - u a₁) * (u b₁ - c) / (u b₁ - u a₁) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp1_pos hq1_pos) (by linarith))
        refine ⟨hLw, hsupp_Z6, hsum1, ?_, ?_, ?_⟩
        · intro hSn_le_q0
          have hm01_0 : σ_inv w T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) = 0 := by
            rw [hm01]
            exact max_eq_left (by linarith [min_le_left p0 (S_pos w), le_max_right (0 : ℝ) q0])
          have hm11_0 : σ_inv w T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) = 0 := by
            rw [hm11]
            exact max_eq_left (by linarith [min_le_left (S_neg w) (S_pos w), le_max_right p0 q0])
          exact ⟨(mul_eq_zero.mp hm01_0).resolve_right hfacT0,
                 (mul_eq_zero.mp hm11_0).resolve_right hfacT1⟩
        · intro hp0_le_q0 hq0_le_Sn
          have hn0_0 : σ_inv w B₂ * (u b₀ - c) = 0 := by
            rw [hn0]; exact max_eq_left (by linarith [le_max_right (0 : ℝ) (S_neg w)])
          have hm01_0 : σ_inv w T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) = 0 := by
            rw [hm01]
            exact max_eq_left (by linarith [min_le_left p0 (S_pos w), le_max_right (0 : ℝ) q0])
          exact ⟨(mul_eq_zero.mp hn0_0).resolve_right (ne_of_gt hq0_pos),
                 (mul_eq_zero.mp hm01_0).resolve_right hfacT0⟩
        · intro hq0_le_p0
          have hm10_0 : σ_inv w B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) = 0 := by
            rw [hm10]
            exact max_eq_left (by linarith [min_le_right (S_neg w) q0, le_max_left p0 (0 : ℝ)])
          have hn0_0 : σ_inv w B₂ * (u b₀ - c) = 0 := by
            rw [hn0]; exact max_eq_left (by linarith [le_max_right (0 : ℝ) (S_neg w)])
          exact ⟨(mul_eq_zero.mp hm10_0).resolve_right hfacB1,
                 (mul_eq_zero.mp hn0_0).resolve_right (ne_of_gt hq0_pos)⟩
      
      have hUniq22 : ∀ (z₁ z₂ : Fin N₀ → ℝ),
          (∀ z : Fin N₀, z ∉ Z₆ → z₁ z = 0) →
          (∀ z : Fin N₀, z ∉ Z₆ → z₂ z = 0) →
          L_carr z₁ = L_carr z₂ →
          ((z₁ T₀ = 0 ∧ z₁ T₁ = 0 ∧ z₂ T₀ = 0 ∧ z₂ T₁ = 0) ∨
           (z₁ B₂ = 0 ∧ z₁ T₀ = 0 ∧ z₂ B₂ = 0 ∧ z₂ T₀ = 0) ∨
           (z₁ B₁ = 0 ∧ z₁ B₂ = 0 ∧ z₂ B₁ = 0 ∧ z₂ B₂ = 0)) →
          z₁ = z₂ := by
        intro z₁ z₂ hs₁ hs₂ hL hcases
        have hEq_a0 := congrFun hL a₀
        have hEq_a1 := congrFun hL a₁
        have hEq_b0 := congrFun hL b₀
        have hEq_b1 := congrFun hL b₁
        rw [hCoord22 z₁ hs₁, hCoord22 z₂ hs₂] at hEq_a0 hEq_a1 hEq_b0 hEq_b1
        simp only [ite_true, if_neg (ne_of_lt ha01), if_neg (ne_of_gt ha01),
          if_neg ha0b0, if_neg ha0b1, if_neg ha1b0, if_neg ha1b1,
          if_neg ha0b0.symm, if_neg ha0b1.symm, if_neg ha1b0.symm, if_neg ha1b1.symm,
          if_neg (ne_of_lt hb01), if_neg (ne_of_gt hb01),
          add_zero, zero_add] at hEq_a0 hEq_a1 hEq_b0 hEq_b1
        have eq_a0 := hDivInj (ne_of_gt hp0_pos) hEq_a0
        have eq_a1 := hDivInj (ne_of_gt hp1_pos) hEq_a1
        have eq_b0 := hDivInj (ne_of_gt hq0_pos) hEq_b0
        have eq_b1 := hDivInj (ne_of_gt hq1_pos) hEq_b1
        have hfacB0 : (c - u a₀) * (u b₀ - c) / (u b₀ - u a₀) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp0_pos hq0_pos) (by linarith))
        have hfacB1 : (c - u a₁) * (u b₀ - c) / (u b₀ - u a₁) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp1_pos hq0_pos) (by linarith))
        have hfacT0 : (c - u a₀) * (u b₁ - c) / (u b₁ - u a₀) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp0_pos hq1_pos) (by linarith))
        have hfacT1 : (c - u a₁) * (u b₁ - c) / (u b₁ - u a₁) ≠ 0 :=
          ne_of_gt (div_pos (mul_pos hp1_pos hq1_pos) (by linarith))
        have hMassEq :
            z₁ B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) =
              z₂ B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) ∧
            z₁ B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) =
              z₂ B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) ∧
            z₁ B₂ * (u b₀ - c) = z₂ B₂ * (u b₀ - c) ∧
            z₁ T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) =
              z₂ T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) ∧
            z₁ T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) =
              z₂ T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) ∧
            z₁ T₂ * (u b₁ - c) = z₂ T₂ * (u b₁ - c) := by
          rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a0 eq_a1 eq_b0 eq_b1 ⊢
            refine ⟨by linarith, by linarith, by linarith, trivial, trivial, by linarith⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a0 eq_a1 eq_b0 eq_b1 ⊢
            refine ⟨by linarith, by linarith, trivial, trivial, by linarith, by linarith⟩
          · simp only [h1, h2, h3, h4, zero_mul, add_zero, zero_add] at eq_a0 eq_a1 eq_b0 eq_b1 ⊢
            refine ⟨by linarith, trivial, trivial, by linarith, by linarith, by linarith⟩
        ext z
        by_cases hz : z ∈ Z₆
        · dsimp only [Z₆] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz | hz
          · rw [hz]; exact mul_right_cancel₀ hfacB0 hMassEq.1
          · rw [hz]; exact mul_right_cancel₀ hfacB1 hMassEq.2.1
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hq0_pos) hMassEq.2.2.1
          · rw [hz]; exact mul_right_cancel₀ hfacT0 hMassEq.2.2.2.1
          · rw [hz]; exact mul_right_cancel₀ hfacT1 hMassEq.2.2.2.2.1
          · rw [hz]; exact mul_right_cancel₀ (ne_of_gt hq1_pos) hMassEq.2.2.2.2.2
        · rw [hs₁ z hz, hs₂ z hz]
      refine ⟨?_, ?_⟩
      · intro τ' hτ' w' hw'
        have hτ'_mem : τ' = τ₁ ∨ τ' = τ₂ ∨ τ' = τ₃ := by
          rw [hEm] at hτ'; simpa [kstPrism3, τ₁, τ₂, τ₃] using hτ'
        have hw'_Z6 : ∀ z : Fin N₀, z ∉ Z₆ → w' z = 0 := by
          intro z hz
          apply hw'.2.2 z
          intro hz_τ
          apply hz
          dsimp only [Z₆]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hτ'_mem with hτ' | hτ' | hτ'
          · rw [hτ', hs_τ₁] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · rw [hτ', hs_τ₂] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · rw [hτ', hs_τ₃] at hz_τ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_τ
            rcases hz_τ with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        rcases hRefinement t ht τ' hτ' w' hw' with ⟨hw_mem, hcw⟩
        obtain ⟨w, hw_eq⟩ : ∃ w, w = L_carr w' := ⟨L_carr w', rfl⟩
        rw [← hw_eq] at hw_mem hcw
        rcases hCore22 w hw_mem hcw with ⟨hLw, hsupp_sig, _, hC1, hC2, hC3⟩
        have hSn_w : S_neg w = w a₀ * (c - u a₀) + w a₁ * (c - u a₁) := by
          have hU_split : zhTetFinset t = ({a₀, a₁} : Finset (Fin M.n)) ∪ {b₀, b₁} := by
            rw [hs_eq]; exact hFU_split22 a₀ a₁ b₀ b₁
          rcases hSimpSums hw_mem hU_split
            (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx <;> [rw [hx]; rw [hx]] <;> assumption)
            (fun y hy => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy | hy <;> [rw [hy]; rw [hy]] <;> assumption) with ⟨hSn, _, _, _⟩
          rw [hSn, Finset.sum_pair (ne_of_lt ha01)]
        have hwa0_eq : w a₀ * (c - u a₀) =
            w' B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
            w' T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) := by
          rw [hw_eq, hCoord22 w' hw'_Z6 a₀]
          simp only [ite_true, if_neg (ne_of_lt ha01), if_neg ha0b0, if_neg ha0b1, add_zero]
          exact hDivMul _ _ (ne_of_gt hp0_pos)
        have hwa1_eq : w a₁ * (c - u a₁) =
            w' B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
            w' T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) := by
          rw [hw_eq, hCoord22 w' hw'_Z6 a₁]
          simp only [if_neg (ne_of_gt ha01), ite_true, if_neg ha1b0, if_neg ha1b1,
            zero_add, add_zero]
          exact hDivMul _ _ (ne_of_gt hp1_pos)
        have hwb0_eq : w b₀ * (u b₀ - c) =
            w' B₀ * ((c - u a₀) * (u b₀ - c) / (u b₀ - u a₀)) +
            w' B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) +
            w' B₂ * (u b₀ - c) := by
          rw [hw_eq, hCoord22 w' hw'_Z6 b₀]
          simp only [if_neg ha0b0.symm, if_neg ha1b0.symm, ite_true, if_neg (ne_of_lt hb01),
            zero_add, add_zero]
          exact hDivMul _ _ (ne_of_gt hq0_pos)
        have hm10'_nn : 0 ≤ w' B₁ * ((c - u a₁) * (u b₀ - c) / (u b₀ - u a₁)) :=
          mul_nonneg (hw'.1 B₁) (div_nonneg (le_of_lt (mul_pos hp1_pos hq0_pos)) (by linarith))
        have hn0'_nn : 0 ≤ w' B₂ * (u b₀ - c) := mul_nonneg (hw'.1 B₂) (le_of_lt hq0_pos)
        have hm01'_nn : 0 ≤ w' T₀ * ((c - u a₀) * (u b₁ - c) / (u b₁ - u a₀)) :=
          mul_nonneg (hw'.1 T₀) (div_nonneg (le_of_lt (mul_pos hp0_pos hq1_pos)) (by linarith))
        have hm11'_nn : 0 ≤ w' T₁ * ((c - u a₁) * (u b₁ - c) / (u b₁ - u a₁)) :=
          mul_nonneg (hw'.1 T₁) (div_nonneg (le_of_lt (mul_pos hp1_pos hq1_pos)) (by linarith))
        rcases hτ'_mem with hτ' | hτ' | hτ'
        · rw [hτ'] at hw'
          have hw'T0 : w' T₀ = 0 := hw'.2.2 T₀ (by rw [hs_τ₁]; simp [h03.symm, h13.symm, h23.symm, h35])
          have hw'T1 : w' T₁ = 0 := hw'.2.2 T₁ (by rw [hs_τ₁]; simp [h04.symm, h14.symm, h24.symm, h45])
          have hSn_le_q0 : S_neg w ≤ w b₀ * (u b₀ - c) := by
            simp only [hSn_w, hwa0_eq, hwa1_eq, hwb0_eq, hw'T0, hw'T1, zero_mul, add_zero]
            linarith
          rcases hC1 hSn_le_q0 with ⟨hsT0_0, hsT1_0⟩
          rw [← hw_eq]
          exact hUniq22 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inl ⟨hsT0_0, hsT1_0, hw'T0, hw'T1⟩)
        · rw [hτ'] at hw'
          have hw'B2 : w' B₂ = 0 := hw'.2.2 B₂ (by rw [hs_τ₂]; simp [h02.symm, h12.symm, h25, h24])
          have hw'T0 : w' T₀ = 0 := hw'.2.2 T₀ (by rw [hs_τ₂]; simp [h03.symm, h13.symm, h35, h34])
          have hp0_le_q0 : w a₀ * (c - u a₀) ≤ w b₀ * (u b₀ - c) := by
            simp only [hwa0_eq, hwb0_eq, hw'B2, hw'T0, zero_mul, add_zero]
            linarith
          have hq0_le_Sn : w b₀ * (u b₀ - c) ≤ S_neg w := by
            simp only [hSn_w, hwa0_eq, hwa1_eq, hwb0_eq, hw'B2, hw'T0, zero_mul, add_zero]
            linarith
          rcases hC2 hp0_le_q0 hq0_le_Sn with ⟨hsB2_0, hsT0_0⟩
          rw [← hw_eq]
          exact hUniq22 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inr (Or.inl ⟨hsB2_0, hsT0_0, hw'B2, hw'T0⟩))
        · rw [hτ'] at hw'
          have hw'B1 : w' B₁ = 0 := hw'.2.2 B₁ (by rw [hs_τ₃]; simp [h01.symm, h13, h14, h15])
          have hw'B2 : w' B₂ = 0 := hw'.2.2 B₂ (by rw [hs_τ₃]; simp [h02.symm, h23, h24, h25])
          have hq0_le_p0 : w b₀ * (u b₀ - c) ≤ w a₀ * (c - u a₀) := by
            simp only [hwa0_eq, hwb0_eq, hw'B1, hw'B2, zero_mul, add_zero]
            linarith
          rcases hC3 hq0_le_p0 with ⟨hsB1_0, hsB2_0⟩
          rw [← hw_eq]
          exact hUniq22 (σ_inv w) w' hsupp_sig hw'_Z6 (hLw.trans hw_eq) (Or.inr (Or.inr ⟨hsB1_0, hsB2_0, hw'B1, hw'B2⟩))
      · intro w hw hcw
        rcases hCore22 w hw hcw with ⟨hLw, hsupp_sig, hsum1, hC1, hC2, hC3⟩
        refine ⟨hLw, ?_⟩
        let p0 := w a₀ * (c - u a₀)
        let q0 := w b₀ * (u b₀ - c)
        rcases le_total (S_neg w) q0 with h1 | h1
        · rcases hC1 h1 with ⟨hzT0, hzT1⟩
          refine ⟨τ₁, by rw [hEm]; simp [kstPrism3, τ₁], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
          intro z hz_not
          by_cases hzZ : z ∈ Z₆
          · dsimp only [Z₆] at hzZ
            rw [hs_τ₁] at hz_not
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
            rcases hzZ with hz | hz | hz | hz | hz | hz
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
            · rw [hz]; exact hzT0
            · rw [hz]; exact hzT1
            · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
          · exact hsupp_sig z hzZ
        · rcases le_total p0 q0 with h2 | h2
          · rcases hC2 h2 h1 with ⟨hzB2, hzT0⟩
            refine ⟨τ₂, by rw [hEm]; simp [kstPrism3, τ₂], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
            intro z hz_not
            by_cases hzZ : z ∈ Z₆
            · dsimp only [Z₆] at hzZ
              rw [hs_τ₂] at hz_not
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
              rcases hzZ with hz | hz | hz | hz | hz | hz
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
              · rw [hz]; exact hzB2
              · rw [hz]; exact hzT0
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
            · exact hsupp_sig z hzZ
          · rcases hC3 h2 with ⟨hzB1, hzB2⟩
            refine ⟨τ₃, by rw [hEm]; simp [kstPrism3, τ₃], ⟨fun z => hσ_nn w z, hsum1, ?_⟩⟩
            intro z hz_not
            by_cases hzZ : z ∈ Z₆
            · dsimp only [Z₆] at hzZ
              rw [hs_τ₃] at hz_not
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzZ hz_not
              rcases hzZ with hz | hz | hz | hz | hz | hz
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inl rfl)
              · rw [hz]; exact hzB1
              · rw [hz]; exact hzB2
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inl rfl))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inl rfl)))
              · exfalso; rw [hz] at hz_not; exact hz_not (Or.inr (Or.inr (Or.inr rfl)))
            · exact hsupp_sig z hzZ

  
  have hOrigOverlapBound : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ} {b : Fin M.n},
      w ∈ zhSimplexCarrier M.n s →
      c < u b →
      S_neg w < w b * (u b - c) →
      c ≤ pecsLinEval u w ∧ max (Q_lt w b) (S_neg w) < Q_lt w b + w b * (u b - c) := by
    intro s w b hw hb_gt hOsc
    have hq_pos : 0 < u b - c := sub_pos.mpr hb_gt
    have hwb_le_Sp : w b * (u b - c) ≤ S_pos w := by
      have heq : w b * (u b - c) = w b * max 0 (u b - c) := by
        rw [max_eq_right (le_of_lt hq_pos)]
      rw [heq]
      dsimp only [S_pos]
      exact Finset.single_le_sum
        (fun y _ => mul_nonneg (hw.1 y) (le_max_left 0 (u y - c))) (Finset.mem_univ b)
    have hSn_nn : 0 ≤ S_neg w :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (le_max_left 0 _)
    have hQlt_nn : 0 ≤ Q_lt w b :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hw.1 y) (le_max_left 0 _)
    have hdiff := hLevelDiff w hw.2.1
    exact ⟨by linarith, max_lt (by linarith) (by linarith)⟩

  have hCutOverlapBound : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ} {a b : Fin M.n},
      w ∈ zhSimplexCarrier M.n s →
      u a < c → c < u b →
      (∑ x ∈ s \ {a, b}, w x * |u x - c|) < min (w a * (c - u a)) (w b * (u b - c)) →
      max (P_lt w a) (Q_lt w b) <
        min (P_lt w a + w a * (c - u a)) (Q_lt w b + w b * (u b - c)) := by
    intro s w a b hw ha_lt hb_gt hMargin
    let rest := s \ ({a, b} : Finset (Fin M.n))
    let E := ∑ x ∈ rest, w x * |u x - c|
    have hPlt_nn : 0 ≤ P_lt w a :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (le_max_left 0 _)
    have hQlt_nn : 0 ≤ Q_lt w b :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hw.1 y) (le_max_left 0 _)
    have hPlt_le : P_lt w a ≤ E := by
      have hsub1 : rest.filter (· < a) ⊆ Finset.univ.filter (· < a) :=
        Finset.filter_subset_filter _ (Finset.subset_univ rest)
      have heq1 : P_lt w a = ∑ x ∈ rest.filter (· < a), w x * max 0 (c - u x) := by
        dsimp only [P_lt]
        rw [← Finset.sum_subset hsub1]
        intro x hx_u hx_not
        have hxa : x < a := (Finset.mem_filter.mp hx_u).2
        have hx_ne_a : x ≠ a := ne_of_lt hxa
        have hx_nrest : x ∉ rest := fun hr => hx_not (Finset.mem_filter.mpr ⟨hr, hxa⟩)
        by_cases hxs : x ∈ s
        · have hxb : x = b := by
            by_contra hne_b
            exact hx_nrest (Finset.mem_sdiff.mpr ⟨hxs, by simp [hx_ne_a, hne_b]⟩)
          rw [hxb, max_eq_left (by linarith), mul_zero]
        · rw [hw.2.2 x hxs, zero_mul]
      rw [heq1]
      calc ∑ x ∈ rest.filter (· < a), w x * max 0 (c - u x)
          ≤ ∑ x ∈ rest.filter (· < a), w x * |u x - c| := by
            refine Finset.sum_le_sum fun x _ => ?_
            apply mul_le_mul_of_nonneg_left _ (hw.1 x)
            rw [abs_sub_comm]
            exact max_le (abs_nonneg _) (le_abs_self _)
        _ ≤ E :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ rest)
              fun x _ _ => mul_nonneg (hw.1 x) (abs_nonneg _)
    have hQlt_le : Q_lt w b ≤ E := by
      have hsub1 : rest.filter (· < b) ⊆ Finset.univ.filter (· < b) :=
        Finset.filter_subset_filter _ (Finset.subset_univ rest)
      have heq1 : Q_lt w b = ∑ y ∈ rest.filter (· < b), w y * max 0 (u y - c) := by
        dsimp only [Q_lt]
        rw [← Finset.sum_subset hsub1]
        intro y hy_u hy_not
        have hyb : y < b := (Finset.mem_filter.mp hy_u).2
        have hy_ne_b : y ≠ b := ne_of_lt hyb
        have hy_nrest : y ∉ rest := fun hr => hy_not (Finset.mem_filter.mpr ⟨hr, hyb⟩)
        by_cases hys : y ∈ s
        · have hya : y = a := by
            by_contra hne_a
            exact hy_nrest (Finset.mem_sdiff.mpr ⟨hys, by simp [hne_a, hy_ne_b]⟩)
          rw [hya, max_eq_left (by linarith), mul_zero]
        · rw [hw.2.2 y hys, zero_mul]
      rw [heq1]
      calc ∑ y ∈ rest.filter (· < b), w y * max 0 (u y - c)
          ≤ ∑ y ∈ rest.filter (· < b), w y * |u y - c| := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (le_abs_self _)) (hw.1 y)
        _ ≤ E :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ rest)
              fun y _ _ => mul_nonneg (hw.1 y) (abs_nonneg _)
    have hE_lt1 : E < w a * (c - u a) := lt_of_lt_of_le hMargin (min_le_left _ _)
    have hE_lt2 : E < w b * (u b - c) := lt_of_lt_of_le hMargin (min_le_right _ _)
    have hmax_le : max (P_lt w a) (Q_lt w b) ≤ E := max_le hPlt_le hQlt_le
    exact lt_min (by linarith) (by linarith)

  
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  
  · rcases hSuper with ⟨w₀, ⟨t₀, ht₀, hw₀⟩, hcw₀⟩
    intro hEmpty
    have hEm₀ : kstEmitTets M u c t₀ = [] := by
      cases h : kstEmitTets M u c t₀ with
      | nil => rfl
      | cons τ tl =>
        exfalso
        have hmem : τ ∈ M.tets.flatMap (kstEmitTets M u c) :=
          List.mem_flatMap.mpr ⟨t₀, ht₀, by rw [h]; simp⟩
        rw [hEmpty] at hmem; cases hmem
    rcases hSplitAB t₀ ht₀ with
      ⟨hAllLt, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hEm⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEm⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEm⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEm⟩
    · rcases hSimpSums hw₀ (s := zhTetFinset t₀) (A_set := zhTetFinset t₀) (Bp_set := ∅)
        (by simp) hAllLt (by simp) with ⟨_, hSp, _, _⟩
      simp only [Finset.sum_empty] at hSp
      have hSn_nn : 0 ≤ S_neg w₀ :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hw₀.1 x) (le_max_left 0 _)
      have hdiff := hLevelDiff w₀ hw₀.2.1
      linarith
    · rw [hEm] at hEm₀; cases hEm₀
    · rw [hEm] at hEm₀; cases hEm₀
    · rw [hEm] at hEm₀; cases hEm₀
    · rw [hEm] at hEm₀; cases hEm₀

  
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t ht => (hEmitComb t ht).1, ?_⟩
    have hpw_mem : ∀ {α : Type} {R : α → α → Prop} {l : List α},
        l.Pairwise R → l.Pairwise (fun x y => x ∈ l ∧ y ∈ l ∧ R x y) := by
      intro α R l hp
      induction hp with
      | nil => exact List.Pairwise.nil
      | cons ha _ ih =>
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ⟨by simp, by simp [hb], ha b hb⟩, ?_⟩
        exact ih.imp fun h => ⟨by simp [h.1], by simp [h.2.1], h.2.2⟩
    have hpw : M.tets.Pairwise (fun t₁ t₂ => zhTetFinset t₁ ≠ zhTetFinset t₂) :=
      List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hNodup)
    refine (hpw_mem hpw).imp ?_
    rintro t₁ t₂ ⟨ht₁, ht₂, hne⟩ s' hs₁ hs₂
    rcases List.mem_map.mp hs₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨τ₂, hτ₂, hs_eq⟩
    have hb₁ := ((hEmitComb t₁ ht₁).2 τ₁ hτ₁).2
    have hb₂ := ((hEmitComb t₂ ht₂).2 τ₂ hτ₂).2
    rw [hs_eq] at hb₂
    exact hne (hb₁.symm.trans hb₂)

  
  · intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, hτ⟩
    exact ((hEmitComb t ht).2 t' hτ).1

  
  · intro z
    cases hCut : kstIsCut M u c z
    · obtain ⟨b, hb_gt, hOrig_z, _, _⟩ := hSupp_isCut_false z hCut
      obtain ⟨t, ht, hb_t⟩ := hNoOrph b
      rcases hSplitAB t ht with
        ⟨hAllLt, _⟩ |
        ⟨_, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
        ⟨a₀, a₁, a₂, b', e₀, e₁, e₂, zb, posPar, _, _, hs_eq, ha₀, ha₁, ha₂, _,
          _, _, _, hzb, hEm⟩ |
        ⟨a, b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, ha, _, _, _,
          _, _, _, hT₀, hT₁, hT₂, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, ha₀, ha₁, _, _,
          _, _, hB₂, _, _, hT₂, hEm⟩
      · exfalso; linarith [hAllLt b hb_t]
      · refine ⟨(z₀, z₁, z₂, z₃), List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩, ?_⟩
        dsimp only [zhTetFinset] at hb_t ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t ⊢
        rcases hb_t with hb | hb | hb | hb
        · rw [hb, hz₀] at hOrig_z; injection hOrig_z with h; exact Or.inl h.symm
        · rw [hb, hz₁] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inl h.symm)
        · rw [hb, hz₂] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inr (Or.inl h.symm))
        · rw [hb, hz₃] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inr (Or.inr h.symm))
      · rw [hs_eq] at hb_t
        have hb_eq : b = b' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
          rcases hb_t with hb | hb | hb | hb
          · exfalso; rw [hb] at hb_gt; linarith
          · exfalso; rw [hb] at hb_gt; linarith
          · exfalso; rw [hb] at hb_gt; linarith
          · exact hb
        rw [hb_eq, hzb] at hOrig_z; injection hOrig_z with h; rw [← h]
        exact ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩,
          by rw [hOrientFinset]; simp [zhTetFinset]⟩
      · rw [hs_eq] at hb_t
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
        rcases hb_t with hb | hb | hb | hb
        · exfalso; rw [hb] at hb_gt; linarith
        · rw [hb, hT₀] at hOrig_z; injection hOrig_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb, hT₁] at hOrig_z; injection hOrig_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb, hT₂] at hOrig_z; injection hOrig_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
      · rw [hs_eq] at hb_t
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
        rcases hb_t with hb | hb | hb | hb
        · exfalso; rw [hb] at hb_gt; linarith
        · exfalso; rw [hb] at hb_gt; linarith
        · rw [hb, hB₂] at hOrig_z; injection hOrig_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb, hT₂] at hOrig_z; injection hOrig_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
    · obtain ⟨a, b, ha_lt, hb_gt, ⟨t, ht, ha_t, hb_t⟩, hCut_z, _, _⟩ := hSupp_isCut_true z hCut
      rcases hSplitAB t ht with
        ⟨hAllLt, _⟩ |
        ⟨hAllGt, _⟩ |
        ⟨a₀, a₁, a₂, b', e₀, e₁, e₂, zb, posPar, _, _, hs_eq, ha₀, ha₁, ha₂, hb',
          he₀, he₁, he₂, _, hEm⟩ |
        ⟨a', b₀, b₁, b₂, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, ha', hb₀, hb₁, hb₂,
          hB₀, hB₁, hB₂, _, _, _, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, B₀, B₁, B₂, T₀, T₁, T₂, posPar, _, _, hs_eq, ha₀, ha₁, hb₀, hb₁,
          hB₀, hB₁, _, hT₀, hT₁, _, hEm⟩
      · exfalso; linarith [hAllLt b hb_t]
      · exfalso; linarith [hAllGt a ha_t]
      · rw [hs_eq] at ha_t hb_t
        have hb_eq : b = b' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
          rcases hb_t with hb | hb | hb | hb
          · exfalso; rw [hb] at hb_gt; linarith
          · exfalso; rw [hb] at hb_gt; linarith
          · exfalso; rw [hb] at hb_gt; linarith
          · exact hb
        rw [hb_eq] at hCut_z
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_t
        rcases ha_t with ha | ha | ha | ha
        · rw [ha, he₀] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [ha, he₁] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [ha, he₂] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · exfalso; rw [ha] at ha_lt; linarith
      · rw [hs_eq] at ha_t hb_t
        have ha_eq : a = a' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_t
          rcases ha_t with ha | ha | ha | ha
          · exact ha
          · exfalso; rw [ha] at ha_lt; linarith
          · exfalso; rw [ha] at ha_lt; linarith
          · exfalso; rw [ha] at ha_lt; linarith
        rw [ha_eq] at hCut_z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
        rcases hb_t with hb | hb | hb | hb
        · exfalso; rw [hb] at hb_gt; linarith
        · rw [hb, hB₀] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb, hB₁] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb, hB₂] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
      · rw [hs_eq] at ha_t hb_t
        have ha_or : a = a₀ ∨ a = a₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_t
          rcases ha_t with ha | ha | ha | ha
          · exact Or.inl ha
          · exact Or.inr ha
          · exfalso; rw [ha] at ha_lt; linarith
          · exfalso; rw [ha] at ha_lt; linarith
        have hb_or : b = b₀ ∨ b = b₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t
          rcases hb_t with hb | hb | hb | hb
          · exfalso; rw [hb] at hb_gt; linarith
          · exfalso; rw [hb] at hb_gt; linarith
          · exact Or.inl hb
          · exact Or.inr hb
        rcases ha_or with ha | ha <;> rcases hb_or with hb | hb
        · rw [ha, hb, hB₀] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [ha, hb, hT₀] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [ha, hb, hB₁] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩
        · rw [ha, hb, hT₁] at hCut_z; injection hCut_z with h; rw [← h]
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [hOrientFinset]; simp [zhTetFinset]⟩

  
  · intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, hτ⟩
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact (hRefinement t ht t' hτ w' hw').1

  
  · rintro w'₁ ⟨t'₁, ht'₁, hw'₁⟩ w'₂ ⟨t'₂, ht'₂, hw'₂⟩ hEq
    rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, hτ₁⟩
    rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, hτ₂⟩
    have hL1 := (hPerTet t₁ ht₁).1 t'₁ hτ₁ w'₁ hw'₁
    have hL2 := (hPerTet t₂ ht₂).1 t'₂ hτ₂ w'₂ hw'₂
    calc w'₁ = σ_inv (L_carr w'₁) := hL1.symm
      _ = σ_inv (L_carr w'₂) := congrArg σ_inv hEq
      _ = w'₂ := hL2

  
  · ext w
    constructor
    · rintro ⟨w', ⟨t', ht', hw'⟩, rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, hτ⟩
      rcases hRefinement t ht t' hτ w' hw' with ⟨hw_mem, hcw⟩
      exact ⟨⟨t, ht, hw_mem⟩, hcw⟩
    · rintro ⟨⟨t, ht, hw⟩, hcw⟩
      rcases (hPerTet t ht).2 w hw hcw with ⟨hLw, τ, hτ, hsig_mem⟩
      exact ⟨σ_inv w, ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ⟩, hsig_mem⟩, hLw⟩

  
  · intro z hCutF
    obtain ⟨b, hb_gt, hOrig_z, hsr_z, hvc_z⟩ := hSupp_isCut_false z hCutF
    refine ⟨b, hb_gt, ?_, ?_, ?_, ?_⟩
    · exact (hLcarr_single z).trans hvc_z
    · rintro w' ⟨t', ht', hz_t', hw'⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, hτ⟩
      have hbiU := ((hEmitComb t ht).2 t' hτ).2
      have hb_in : b ∈ zhTetFinset t := by
        rw [← hbiU]
        exact Finset.mem_biUnion.mpr ⟨z, hz_t', by rw [hsr_z]; simp⟩
      exact ⟨t, ht, hb_in, (hRefinement t ht t' hτ w' hw').1⟩
    · intro t ht hb_t hAllGt w hw
      have hcw : c ≤ pecsLinEval u w := by
        rcases hSimpSums hw (s := zhTetFinset t) (A_set := ∅) (Bp_set := zhTetFinset t)
          (by simp) (by simp) hAllGt with ⟨hSn, _, _, _⟩
        simp only [Finset.sum_empty] at hSn
        have hSp_nn : 0 ≤ S_pos w :=
          Finset.sum_nonneg fun y _ => mul_nonneg (hw.1 y) (le_max_left 0 _)
        have hdiff := hLevelDiff w hw.2.1
        linarith
      rcases (hPerTet t ht).2 w hw hcw with ⟨hLw, τ, hτ, hsig_mem⟩
      rcases hSplitAB t ht with
        ⟨hAllLt, _⟩ |
        ⟨_, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
        ⟨a₀, _, _, _, _, _, _, _, _, _, _, hs_eq, ha₀, _, _, _, _, _, _, _, _⟩ |
        ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, hs_eq, ha, _, _, _, _, _, _, _, _, _, _⟩ |
        ⟨a₀, _, _, _, _, _, _, _, _, _, _, _, _, hs_eq, ha₀, _, _, _, _, _, _, _, _, _, _⟩
      · exfalso; linarith [hAllLt b hb_t]
      · rw [hEm] at hτ
        have hτ_eq : τ = (z₀, z₁, z₂, z₃) := List.mem_singleton.mp hτ
        rw [hτ_eq] at hsig_mem
        have hz_in : z ∈ zhTetFinset (z₀, z₁, z₂, z₃) := by
          dsimp only [zhTetFinset] at hb_t ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t ⊢
          rcases hb_t with hb | hb | hb | hb
          · rw [hb, hz₀] at hOrig_z; injection hOrig_z with h; exact Or.inl h.symm
          · rw [hb, hz₁] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inl h.symm)
          · rw [hb, hz₂] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inr (Or.inl h.symm))
          · rw [hb, hz₃] at hOrig_z; injection hOrig_z with h; exact Or.inr (Or.inr (Or.inr h.symm))
        exact ⟨σ_inv w,
          ⟨(z₀, z₁, z₂, z₃), List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩, hz_in, hsig_mem⟩,
          hLw⟩
      · exfalso; linarith [hAllGt a₀ (by rw [hs_eq]; simp)]
      · exfalso; linarith [hAllGt a (by rw [hs_eq]; simp)]
      · exfalso; linarith [hAllGt a₀ (by rw [hs_eq]; simp)]
    · intro t ht _ w hw hOsc
      rcases hOrigOverlapBound hw hb_gt hOsc with ⟨hcw, hIneq⟩
      rcases (hPerTet t ht).2 w hw hcw with ⟨hLw, τ, hτ, hsig_mem⟩
      have hpos : 0 < σ_inv w z := hσ_pos_orig w b z hOrig_z hIneq
      have hz_in : z ∈ zhTetFinset τ := by
        by_contra hz_not
        linarith [hsig_mem.2.2 z hz_not]
      exact ⟨σ_inv w, ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ⟩, hz_in, hsig_mem⟩, hLw⟩

  
  · intro z hCutT
    obtain ⟨a, b, ha_lt, hb_gt, ht₀_ex, hCut_z, hsr_z, hvc_z⟩ := hSupp_isCut_true z hCutT
    refine ⟨a, b, ha_lt, hb_gt, ht₀_ex, ?_, ?_, ?_⟩
    · exact (hLcarr_single z).trans hvc_z
    · rintro w' ⟨t', ht', hz_t', hw'⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, hτ⟩
      have hbiU := ((hEmitComb t ht).2 t' hτ).2
      have ha_in : a ∈ zhTetFinset t := by
        rw [← hbiU]
        exact Finset.mem_biUnion.mpr ⟨z, hz_t', by rw [hsr_z]; simp⟩
      have hb_in : b ∈ zhTetFinset t := by
        rw [← hbiU]
        exact Finset.mem_biUnion.mpr ⟨z, hz_t', by rw [hsr_z]; simp⟩
      exact ⟨t, ht, ha_in, hb_in, (hRefinement t ht t' hτ w' hw').1⟩
    · intro t ht _ _ w hw hcw hMargin
      have hIneq := hCutOverlapBound hw ha_lt hb_gt hMargin
      rcases (hPerTet t ht).2 w hw hcw with ⟨hLw, τ, hτ, hsig_mem⟩
      have hpos : 0 < σ_inv w z := hσ_pos_cut w a b z hCut_z hIneq
      have hz_in : z ∈ zhTetFinset τ := by
        by_contra hz_not
        linarith [hsig_mem.2.2 z hz_not]
      exact ⟨σ_inv w, ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ⟩, hz_in, hsig_mem⟩, hLw⟩

