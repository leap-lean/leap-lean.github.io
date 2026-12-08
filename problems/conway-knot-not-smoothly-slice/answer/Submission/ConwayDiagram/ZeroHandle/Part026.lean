import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kst_carrier_superlevel_bij_and_buffer : ∀ (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
      (K_col : ZHCombMan3)
      (Q_col : List (Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n))
      (t₀_col : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n)
      (ψ_col : R3 → (Fin K_col.n → ℝ))
      (φ_col : (Fin K_col.n → ℝ) → R3)
      (A_t0 : R3 →ᵃ[ℝ] R3)
      (ι_col : Fin K_col.n → Fin K_raw.n),
      let B_col := {w : Fin K_col.n → ℝ | ∃ t ∈ Q_col, w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      let E_col := {w : Fin K_col.n → ℝ | ∃ t ∈ K_col.tets, t ∉ Q_col ∧ w ∈ zhSimplexCarrier K_col.n (zhTetFinset t)}
      let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ v : Fin K_raw.n, w v * u₀ v
      let K₀ := kstCutMan K_raw u₀ c
      let ι_carr := kstIotaCarr K_raw u₀ c
      (K_raw.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) →
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K_raw.n, u₀ v ≠ c) →
      (∀ t ∈ Q_col, t ∈ K_col.tets) →
      t₀_col ∈ Q_col →
      IsZHChartPAOn (closedCube3 1) ψ_col →
      ContinuousOn φ_col B_col →
      Set.MapsTo ψ_col (closedCube3 1) B_col →
      Set.MapsTo φ_col B_col (closedCube3 1) →
      (∀ x ∈ closedCube3 1, φ_col (ψ_col x) = x) →
      (∀ w ∈ B_col, ψ_col (φ_col w) = w) →
      B_col ∩ E_col = ψ_col '' (closedCube3 1 \ openCube3 1) →
      Function.Injective A_t0 →
      A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) →
      (∀ u ∈ stdTetSet3, ψ_col (A_t0 u) = zhStdTetEmbed K_col.n t₀_col u) →
      Function.Injective ι_col →
      (∀ v : Fin K_col.n, c < u₀ (ι_col v)) →
      (∀ t ∈ K_col.tets, pbtcMapTet ι_col t ∈ K_raw.tets) →
      (∀ t_raw ∈ K_raw.tets,
        (∃ t_q ∈ Q_col, ∃ v_q ∈ zhTetFinset t_q, ι_col v_q ∈ zhTetFinset t_raw) →
        ∃ t_c ∈ K_col.tets, t_raw = pbtcMapTet ι_col t_c) →
      K₀.tets ≠ [] ∧
      (K₀.tets.map zhTetFinset).Nodup ∧
      (∀ t ∈ K₀.tets, (zhTetFinset t).card = 4) ∧
      (∀ v : Fin K₀.n, ∃ t ∈ K₀.tets, v ∈ zhTetFinset t) ∧
      Set.InjOn ι_carr K₀.carrier ∧
      ι_carr '' K₀.carrier = {w ∈ K_raw.carrier | c ≤ u_PL w} ∧
      ∃ (ι_col₀ : Fin K_col.n → Fin K₀.n) (φ_buf : (Fin K₀.n → ℝ) → R3),
        let Q_buf := Q_col.map (pbtcMapTet ι_col₀)
        let t₀ := pbtcMapTet ι_col₀ t₀_col
        let ψ_buf := pbtcPushLinear ι_col₀ ∘ ψ_col
        let B_buf := {w : Fin K₀.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}
        let E_ext := {w : Fin K₀.n → ℝ | ∃ t ∈ K₀.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K₀.n (zhTetFinset t)}
        Function.Injective ι_col₀ ∧
        (∀ w : Fin K_col.n → ℝ, ι_carr (pbtcPushLinear ι_col₀ w) = pbtcPushLinear ι_col w) ∧
        (∀ w ∈ B_buf, c < u_PL (ι_carr w)) ∧
        (∀ t ∈ Q_buf, t ∈ K₀.tets) ∧
        t₀ ∈ Q_buf ∧
        IsZHChartPAOn (closedCube3 1) ψ_buf ∧
        ContinuousOn φ_buf B_buf ∧
        Set.MapsTo ψ_buf (closedCube3 1) B_buf ∧
        Set.MapsTo φ_buf B_buf (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, φ_buf (ψ_buf x) = x) ∧
        (∀ w ∈ B_buf, ψ_buf (φ_buf w) = w) ∧
        B_buf ∩ E_ext = ψ_buf '' (closedCube3 1 \ openCube3 1) ∧
        (∀ u ∈ stdTetSet3, ψ_buf (A_t0 u) = zhStdTetEmbed K₀.n t₀ u) :=
by
  intro K_raw u₀ c K_col Q_col t₀_col ψ_col φ_col A_t0 ι_col
    B_col E_col u_PL K₀ ι_carr
    hNodup_raw hNoOrph_raw hCard4_raw hc_reg
    hQ_sub_col ht₀_col hPA_ψcol hCont_φcol hMaps_ψcol hMaps_φcol
    hLeft_col hRight_col hInter_col _hInj_At0 _hSub_At0 hAt0_embed
    hInj_ιcol hAbove_col hMap_col hFull_Qcol

  dsimp only [ZHCombMan3.carrier, K₀, kstCutMan, ι_carr, kstIotaCarr]
  let E_cut := kstCutEdges K_raw u₀ c
  let V_orig := kstOrigVerts K_raw u₀ c
  let n_cut := E_cut.length
  let N₀ := kstNumVerts K_raw u₀ c
  let T₀_list := K_raw.tets.flatMap (kstEmitTets K_raw u₀ c)
  let L_carr := Fintype.linearCombination ℝ (kstVertCarrier K_raw u₀ c)

  have hMemFilter : ∀ {α : Type} (l : List α) (P : α → Prop) (x : α),
      x ∈ l.filter (fun v => @decide (P v) (Classical.propDecidable _)) ↔ x ∈ l ∧ P x := by
    intro α l P x
    rw [List.mem_filter, @decide_eq_true_eq (P x) (Classical.propDecidable _)]

  have hMem_Vorig : ∀ v : Fin K_raw.n, v ∈ V_orig ↔ c < u₀ v := by
    intro v
    dsimp [V_orig, kstOrigVerts]
    rw [hMemFilter]
    simp [List.mem_finRange]

  have hMem_Ecut : ∀ ab : Fin K_raw.n × Fin K_raw.n,
      ab ∈ E_cut ↔ u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
        ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
    intro ab
    dsimp [E_cut, kstCutEdges]
    rw [hMemFilter, List.mem_flatMap]
    constructor
    · exact fun ⟨_, h⟩ => h
    · intro h
      exact ⟨⟨ab.1, List.mem_finRange _, List.mem_map.mpr ⟨ab.2, List.mem_finRange _, Prod.eta ab⟩⟩, h⟩

  have hNodup_Vorig : V_orig.Nodup :=
    List.Nodup.filter _ (List.nodup_finRange K_raw.n)

  have hNodup_Ecut : E_cut.Nodup := by
    dsimp [E_cut, kstCutEdges]
    refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    · intro a _
      exact (List.nodup_finRange K_raw.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2)
    · refine List.Pairwise.imp ?_ (List.nodup_finRange K_raw.n)
      intro a₁ a₂ hne x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

  have hFind_iff : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      ∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
    intro α _ l hl x i
    dsimp [kstFindFin]
    constructor
    · intro h
      exact eq_of_beq (List.find?_some (p := fun j : Fin l.length => l[j.val]'j.isLt == x) h)
    · intro hx
      rcases h : (List.finRange l.length).find? (fun j : Fin l.length => l[j.val]'j.isLt == x) with _ | j
      · exfalso
        have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
        exact hnone (beq_iff_eq.mpr hx)
      · have hj : l[j.val]'j.isLt = x :=
          eq_of_beq (List.find?_some (p := fun k : Fin l.length => l[k.val]'k.isLt == x) h)
        congr 1
        exact Fin.ext ((hl.getElem_inj_iff).mp (hj.trans hx.symm))

  have hFind_mem : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      ∀ x : α, x ∈ l ↔ ∃ i : Fin l.length, kstFindFin l x = some i := by
    intro α _ l hl x
    constructor
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, (hFind_iff l hl x ⟨k, hk⟩).mpr hget⟩
    · rintro ⟨i, hi⟩
      rw [← (hFind_iff l hl x i).mp hi]
      exact List.getElem_mem i.isLt

  have hOrigBound : ∀ z : Fin N₀, ¬ (z.val < n_cut) → z.val - n_cut < V_orig.length := by
    intro z hz
    have hlt : z.val < n_cut + V_orig.length := z.isLt
    omega

  have hCutIdx_iff : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (z : Fin N₀),
      kstCutIdx K_raw u₀ c ab = some z ↔ ∃ h : z.val < n_cut, E_cut[z.val]'h = ab := by
    intro ab z
    dsimp [kstCutIdx, E_cut]
    constructor
    · intro h
      cases hfind : kstFindFin (kstCutEdges K_raw u₀ c) ab with
      | none => rw [hfind] at h; cases h
      | some i =>
        rw [hfind] at h
        injection h with hz
        have hval : z.val = i.val := by rw [← hz]
        refine ⟨hval ▸ i.isLt, ?_⟩
        have hi := (hFind_iff E_cut hNodup_Ecut ab i).mp hfind
        simpa [E_cut, hval] using hi
    · rintro ⟨hz, hget⟩
      have hfind : kstFindFin (kstCutEdges K_raw u₀ c) ab = some ⟨z.val, hz⟩ :=
        (hFind_iff E_cut hNodup_Ecut ab ⟨z.val, hz⟩).mpr hget
      rw [hfind]

  have hOrigIdx_iff : ∀ (b : Fin K_raw.n) (z : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some z ↔
        ∃ h : ¬ (z.val < n_cut), V_orig[z.val - n_cut]'(hOrigBound z h) = b := by
    intro b z
    dsimp [kstOrigIdx, V_orig]
    constructor
    · intro h
      cases hfind : kstFindFin (kstOrigVerts K_raw u₀ c) b with
      | none => rw [hfind] at h; cases h
      | some j =>
        rw [hfind] at h
        injection h with hz
        have hval : z.val = n_cut + j.val := by
          have := congrArg Fin.val hz
          simpa [n_cut, E_cut] using this.symm
        have hnc : ¬ (z.val < n_cut) := by omega
        refine ⟨hnc, ?_⟩
        have hj := (hFind_iff V_orig hNodup_Vorig b j).mp hfind
        have hsub : z.val - n_cut = j.val := by omega
        simpa [V_orig, hsub] using hj
    · rintro ⟨hnc, hget⟩
      let j : Fin V_orig.length := ⟨z.val - n_cut, hOrigBound z hnc⟩
      have hfind : kstFindFin (kstOrigVerts K_raw u₀ c) b = some j :=
        (hFind_iff V_orig hNodup_Vorig b j).mpr hget
      rw [hfind]
      refine congrArg some (Fin.ext ?_)
      change (kstCutEdges K_raw u₀ c).length + (z.val - n_cut) = z.val
      have : (kstCutEdges K_raw u₀ c).length = n_cut := rfl
      omega

  let suppRaw : Fin N₀ → Finset (Fin K_raw.n) := fun z =>
    if h : z.val < n_cut then
      let ab := E_cut[z.val]'h
      {ab.1, ab.2}
    else
      {V_orig[z.val - n_cut]'(hOrigBound z h)}

  have hSupp_cut : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (z : Fin N₀),
      kstCutIdx K_raw u₀ c ab = some z → suppRaw z = {ab.1, ab.2} := by
    intro ab z h
    rcases (hCutIdx_iff ab z).mp h with ⟨hz, hget⟩
    simp only [suppRaw, hz, ↓reduceDIte, hget]

  have hSupp_orig : ∀ (b : Fin K_raw.n) (z : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some z → suppRaw z = {b} := by
    intro b z h
    rcases (hOrigIdx_iff b z).mp h with ⟨hnc, hget⟩
    simp only [suppRaw, hnc, ↓reduceDIte, hget]

  have hInj_supp : Function.Injective suppRaw := by
    intro z₁ z₂ heq
    by_cases h₁ : z₁.val < n_cut <;> by_cases h₂ : z₂.val < n_cut
    · simp only [suppRaw, h₁, h₂, ↓reduceDIte] at heq
      set ab₁ := E_cut[z₁.val]'h₁
      set ab₂ := E_cut[z₂.val]'h₂
      have hm₁ := (hMem_Ecut ab₁).mp (List.getElem_mem h₁)
      have hm₂ := (hMem_Ecut ab₂).mp (List.getElem_mem h₂)
      have ha₁_mem : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin K_raw.n)) := by
        rw [← heq]; simp
      have hb₁_mem : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin K_raw.n)) := by
        rw [← heq]; simp
      have ha_eq : ab₁.1 = ab₂.1 := by
        rcases Finset.mem_insert.mp ha₁_mem with h | h
        · exact h
        · rw [Finset.mem_singleton.mp h] at hm₁
          linarith [hm₁.1, hm₂.2.1]
      have hb_eq : ab₁.2 = ab₂.2 := by
        rcases Finset.mem_insert.mp hb₁_mem with h | h
        · rw [h] at hm₁
          linarith [hm₁.2.1, hm₂.1]
        · exact Finset.mem_singleton.mp h
      have hab_eq : ab₁ = ab₂ := Prod.ext ha_eq hb_eq
      exact Fin.ext ((hNodup_Ecut.getElem_inj_iff).mp hab_eq)
    · exfalso
      simp only [suppRaw, h₁, h₂, ↓reduceDIte] at heq
      set ab₁ := E_cut[z₁.val]'h₁
      set b₂ := V_orig[z₂.val - n_cut]'(hOrigBound z₂ h₂)
      have hm₁ := (hMem_Ecut ab₁).mp (List.getElem_mem h₁)
      have ha₁ : ab₁.1 = b₂ := by
        have : ab₁.1 ∈ ({b₂} : Finset (Fin K_raw.n)) := by rw [← heq]; simp
        exact Finset.mem_singleton.mp this
      have hb₁ : ab₁.2 = b₂ := by
        have : ab₁.2 ∈ ({b₂} : Finset (Fin K_raw.n)) := by rw [← heq]; simp
        exact Finset.mem_singleton.mp this
      rw [ha₁, hb₁] at hm₁
      linarith [hm₁.1, hm₁.2.1]
    · exfalso
      simp only [suppRaw, h₁, h₂, ↓reduceDIte] at heq
      set b₁ := V_orig[z₁.val - n_cut]'(hOrigBound z₁ h₁)
      set ab₂ := E_cut[z₂.val]'h₂
      have hm₂ := (hMem_Ecut ab₂).mp (List.getElem_mem h₂)
      have ha₂ : ab₂.1 = b₁ := by
        have : ab₂.1 ∈ ({b₁} : Finset (Fin K_raw.n)) := by rw [heq]; simp
        exact Finset.mem_singleton.mp this
      have hb₂ : ab₂.2 = b₁ := by
        have : ab₂.2 ∈ ({b₁} : Finset (Fin K_raw.n)) := by rw [heq]; simp
        exact Finset.mem_singleton.mp this
      rw [ha₂, hb₂] at hm₂
      linarith [hm₂.1, hm₂.2.1]
    · simp only [suppRaw, h₁, h₂, ↓reduceDIte] at heq
      have hb_eq : V_orig[z₁.val - n_cut]'(hOrigBound z₁ h₁) =
          V_orig[z₂.val - n_cut]'(hOrigBound z₂ h₂) :=
        Finset.singleton_injective heq
      have hsub := (hNodup_Vorig.getElem_inj_iff).mp hb_eq
      exact Fin.ext (by omega)

  have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar <;> ext x <;> simp [kstOrientFix, zhTetFinset] <;> tauto

  have hCard4_of_ne : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ : α},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ({x₀, x₁, x₂, x₃} : Finset α).card = 4 := by
    intro α _ x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
    simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]

  have hPrismMap : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset =
        [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}] := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar
    simp only [kstPrism3, List.map_cons, List.map_nil, hOrientFinset]
    rfl

  have hBi4 : ∀ (x₀ x₁ x₂ x₃ : Fin N₀),
      ({x₀, x₁, x₂, x₃} : Finset (Fin N₀)).biUnion suppRaw =
        suppRaw x₀ ∪ suppRaw x₁ ∪ suppRaw x₂ ∪ suppRaw x₃ := by
    intro x₀ x₁ x₂ x₃
    simp [Finset.biUnion_insert, Finset.union_assoc]

  have hPrismCardNodup : ∀ (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
      List.Pairwise (· ≠ ·) [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] →
      List.Pairwise (· ≠ ·) [B₀, B₁, B₂, T₀, T₁, T₂] ∧
      (∀ τ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar, (zhTetFinset τ).card = 4) ∧
      ((kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset).Nodup := by
    intro B₀ B₁ B₂ T₀ T₁ T₂ posPar hSuppPW
    have hPW : List.Pairwise (· ≠ ·) [B₀, B₁, B₂, T₀, T₁, T₂] := by
      have hm : [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] =
          [B₀, B₁, B₂, T₀, T₁, T₂].map suppRaw := rfl
      rw [hm, List.pairwise_map] at hSuppPW
      exact List.Pairwise.imp (fun h hEq => h (congrArg suppRaw hEq)) hSuppPW
    have hPW_copy := hPW
    simp [List.pairwise_cons] at hPW
    rcases hPW with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩,
      ⟨h34, h35⟩, h45⟩
    refine ⟨hPW_copy, ?_, ?_⟩
    · intro τ hτ
      have hmem : zhTetFinset τ ∈ (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset :=
        List.mem_map_of_mem hτ
      rw [hPrismMap] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hf | hf | hf <;> rw [hf]
      · exact hCard4_of_ne h01 h02 h05 h12 h15 h25
      · exact hCard4_of_ne h01 h05 h04 h15 h14 (Ne.symm h45)
      · exact hCard4_of_ne h03 h04 h05 h34 h35 h45
    · rw [hPrismMap]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_⟩, ?_, not_false⟩
      · intro hEq
        have : B₂ ∈ ({B₀, B₁, T₂, T₁} : Finset (Fin N₀)) := by rw [← hEq]; simp
        simp [Ne.symm h02, Ne.symm h12, h25, h24] at this
      · intro hEq
        have : B₂ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N₀)) := by rw [← hEq]; simp
        simp [Ne.symm h02, h23, h24, h25] at this
      · intro hEq
        have : B₁ ∈ ({B₀, T₀, T₁, T₂} : Finset (Fin N₀)) := by rw [← hEq]; simp
        simp [Ne.symm h01, h13, h14, h15] at this

  have hCutEx : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      t ∈ K_raw.tets → ∀ a b : Fin K_raw.n,
      a ∈ zhTetFinset t → u₀ a < c → b ∈ zhTetFinset t → c < u₀ b →
      ∃ z : Fin N₀, kstCutIdx K_raw u₀ c (a, b) = some z := by
    intro t ht a b ha hua hb hub
    have hab : (a, b) ∈ E_cut := (hMem_Ecut (a, b)).mpr ⟨hua, hub, t, ht, ha, hb⟩
    rcases List.mem_iff_getElem.mp hab with ⟨k, hk, hget⟩
    exact ⟨⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩,
      (hCutIdx_iff (a, b) _).mpr ⟨hk, hget⟩⟩

  have hOrigExRaw : ∀ b : Fin K_raw.n, c < u₀ b →
      ∃ z : Fin N₀, kstOrigIdx K_raw u₀ c b = some z := by
    intro b hub
    have hb : b ∈ V_orig := (hMem_Vorig b).mpr hub
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, hget⟩
    refine ⟨⟨n_cut + k, Nat.add_lt_add_left hk _⟩,
      (hOrigIdx_iff b _).mpr ⟨by dsimp; omega, ?_⟩⟩
    simpa using hget

  let filtA (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) : List (Fin K_raw.n) :=
    (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u₀ v < c) (Classical.propDecidable _))
  let filtBp (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) : List (Fin K_raw.n) :=
    (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c < u₀ v) (Classical.propDecidable _))

  have hFiltAB : ∀ t ∈ K_raw.tets,
      (∀ v, v ∈ filtA t ↔ v ∈ zhTetFinset t ∧ u₀ v < c) ∧
      (∀ v, v ∈ filtBp t ↔ v ∈ zhTetFinset t ∧ c < u₀ v) ∧
      List.Pairwise (· < ·) (filtA t) ∧
      List.Pairwise (· < ·) (filtBp t) ∧
      (filtA t).toFinset ∪ (filtBp t).toFinset = zhTetFinset t ∧
      (filtA t).length + (filtBp t).length = 4 := by
    intro t ht
    have hAm : ∀ v, v ∈ filtA t ↔ v ∈ zhTetFinset t ∧ u₀ v < c := by
      intro v; dsimp [filtA]; rw [hMemFilter]; simp [List.mem_finRange]
    have hBm : ∀ v, v ∈ filtBp t ↔ v ∈ zhTetFinset t ∧ c < u₀ v := by
      intro v; dsimp [filtBp]; rw [hMemFilter]; simp [List.mem_finRange]
    have hAnod : (filtA t).Nodup := List.Nodup.filter _ (List.nodup_finRange K_raw.n)
    have hBnod : (filtBp t).Nodup := List.Nodup.filter _ (List.nodup_finRange K_raw.n)
    have hAlt : List.Pairwise (· < ·) (filtA t) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange K_raw.n)
    have hBlt : List.Pairwise (· < ·) (filtBp t) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange K_raw.n)
    have hUnion : (filtA t).toFinset ∪ (filtBp t).toFinset = zhTetFinset t := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hAm, hBm]
      constructor
      · rintro (⟨hvs, _⟩ | ⟨hvs, _⟩) <;> exact hvs
      · intro hvs
        rcases lt_or_gt_of_ne (hc_reg v) with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hDisj : Disjoint (filtA t).toFinset (filtBp t).toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 := (hAm v).mp (List.mem_toFinset.mp hvA)
      have h2 := (hBm v).mp (List.mem_toFinset.mp hvB)
      linarith [h1.2, h2.2]
    have hLen : (filtA t).length + (filtBp t).length = 4 := by
      rw [← List.toFinset_card_of_nodup hAnod, ← List.toFinset_card_of_nodup hBnod,
        ← Finset.card_union_of_disjoint hDisj, hUnion, hCard4_raw t ht]
    exact ⟨hAm, hBm, hAlt, hBlt, hUnion, hLen⟩

  have hSplitAB : ∀ t ∈ K_raw.tets,
      (filtBp t = [] ∧ (∃ a₀ a₁ a₂ a₃, filtA t = [a₀, a₁, a₂, a₃] ∧ a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃) ∧
        kstEmitTets K_raw u₀ c t = []) ∨
      (filtA t = [] ∧ (∃ b₀ b₁ b₂ b₃, filtBp t = [b₀, b₁, b₂, b₃] ∧ b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃) ∧
        ∃ z₀ z₁ z₂ z₃ : Fin N₀,
          kstOrigIdx K_raw u₀ c t.1 = some z₀ ∧
          kstOrigIdx K_raw u₀ c t.2.1 = some z₁ ∧
          kstOrigIdx K_raw u₀ c t.2.2.1 = some z₂ ∧
          kstOrigIdx K_raw u₀ c t.2.2.2 = some z₃ ∧
          kstEmitTets K_raw u₀ c t = [(z₀, z₁, z₂, z₃)]) ∨
      (∃ a₀ a₁ a₂ b, filtA t = [a₀, a₁, a₂] ∧ filtBp t = [b] ∧ a₀ < a₁ ∧ a₁ < a₂ ∧
        ∃ (e₀ e₁ e₂ zb : Fin N₀) (posPar : Bool),
          kstCutIdx K_raw u₀ c (a₀, b) = some e₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b) = some e₁ ∧
          kstCutIdx K_raw u₀ c (a₂, b) = some e₂ ∧
          kstOrigIdx K_raw u₀ c b = some zb ∧
          kstEmitTets K_raw u₀ c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar]) ∨
      (∃ a b₀ b₁ b₂, filtA t = [a] ∧ filtBp t = [b₀, b₁, b₂] ∧ b₀ < b₁ ∧ b₁ < b₂ ∧
        ∃ (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
          kstCutIdx K_raw u₀ c (a, b₀) = some B₀ ∧
          kstCutIdx K_raw u₀ c (a, b₁) = some B₁ ∧
          kstCutIdx K_raw u₀ c (a, b₂) = some B₂ ∧
          kstOrigIdx K_raw u₀ c b₀ = some T₀ ∧
          kstOrigIdx K_raw u₀ c b₁ = some T₁ ∧
          kstOrigIdx K_raw u₀ c b₂ = some T₂ ∧
          kstEmitTets K_raw u₀ c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∨
      (∃ a₀ a₁ b₀ b₁, filtA t = [a₀, a₁] ∧ filtBp t = [b₀, b₁] ∧ a₀ < a₁ ∧ b₀ < b₁ ∧
        ∃ (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N₀) (posPar : Bool),
          kstCutIdx K_raw u₀ c (a₀, b₀) = some B₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b₀) = some B₁ ∧
          kstOrigIdx K_raw u₀ c b₀ = some B₂ ∧
          kstCutIdx K_raw u₀ c (a₀, b₁) = some T₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b₁) = some T₁ ∧
          kstOrigIdx K_raw u₀ c b₁ = some T₂ ∧
          kstEmitTets K_raw u₀ c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) := by
    intro t ht
    rcases hFiltAB t ht with ⟨hAm, hBm, hAlt, hBlt, hUnion, hLen⟩
    have hEmitEq : kstEmitTets K_raw u₀ c t = (
        let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
        match filtA t, filtBp t with
        | [], [_, _, _, _] =>
            match kstOrigIdx K_raw u₀ c t.1, kstOrigIdx K_raw u₀ c t.2.1,
                  kstOrigIdx K_raw u₀ c t.2.2.1, kstOrigIdx K_raw u₀ c t.2.2.2 with
            | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
            | _, _, _, _ => []
        | [a₀, a₁, a₂], [b] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
            match kstCutIdx K_raw u₀ c (a₀, b), kstCutIdx K_raw u₀ c (a₁, b),
                  kstCutIdx K_raw u₀ c (a₂, b), kstOrigIdx K_raw u₀ c b with
            | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
            | _, _, _, _ => []
        | [a], [b₀, b₁, b₂] =>
            let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
            match kstCutIdx K_raw u₀ c (a, b₀), kstCutIdx K_raw u₀ c (a, b₁),
                  kstCutIdx K_raw u₀ c (a, b₂),
                  kstOrigIdx K_raw u₀ c b₀, kstOrigIdx K_raw u₀ c b₁, kstOrigIdx K_raw u₀ c b₂ with
            | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
            | _, _, _, _, _, _ => []
        | [a₀, a₁], [b₀, b₁] =>
            let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
            match kstCutIdx K_raw u₀ c (a₀, b₀), kstCutIdx K_raw u₀ c (a₁, b₀), kstOrigIdx K_raw u₀ c b₀,
                  kstCutIdx K_raw u₀ c (a₀, b₁), kstCutIdx K_raw u₀ c (a₁, b₁), kstOrigIdx K_raw u₀ c b₁ with
            | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
            | _, _, _, _, _, _ => []
        | _, _ => []) := rfl
    rcases hA_eq : filtA t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩
    · 
      rw [hA_eq] at hLen hUnion
      rcases hB_eq : filtBp t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;>
        try (rw [hB_eq] at hLen; simp at hLen; try omega)
      right; left
      rw [hB_eq] at hBlt
      simp at hBlt
      have hAllPos : ∀ v ∈ zhTetFinset t, c < u₀ v := by
        intro v hv
        rw [← hUnion] at hv
        simp only [List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
        exact ((hBm v).mp hv).2
      obtain ⟨z₀, hz₀⟩ := hOrigExRaw t.1 (hAllPos t.1 (by simp [zhTetFinset]))
      obtain ⟨z₁, hz₁⟩ := hOrigExRaw t.2.1 (hAllPos t.2.1 (by simp [zhTetFinset]))
      obtain ⟨z₂, hz₂⟩ := hOrigExRaw t.2.2.1 (hAllPos t.2.2.1 (by simp [zhTetFinset]))
      obtain ⟨z₃, hz₃⟩ := hOrigExRaw t.2.2.2 (hAllPos t.2.2.2 (by simp [zhTetFinset]))
      refine ⟨rfl, ⟨b₀, b₁, b₂, b₃, rfl, hBlt.1.1, hBlt.2.1.1, hBlt.2.2⟩,
        z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, ?_⟩
      rw [hEmitEq, hA_eq, hB_eq, hz₀, hz₁, hz₂, hz₃]
    · 
      rw [hA_eq] at hLen
      rcases hB_eq : filtBp t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
        try (rw [hB_eq] at hLen; simp at hLen; try omega)
      right; right; right; left
      rw [hB_eq] at hBlt
      simp at hBlt
      have ha₀ := (hAm a₀).mp (by rw [hA_eq]; simp)
      have hb₀ := (hBm b₀).mp (by rw [hB_eq]; simp)
      have hb₁ := (hBm b₁).mp (by rw [hB_eq]; simp)
      have hb₂ := (hBm b₂).mp (by rw [hB_eq]; simp)
      obtain ⟨B₀, hB₀⟩ := hCutEx t ht a₀ b₀ ha₀.1 ha₀.2 hb₀.1 hb₀.2
      obtain ⟨B₁, hB₁⟩ := hCutEx t ht a₀ b₁ ha₀.1 ha₀.2 hb₁.1 hb₁.2
      obtain ⟨B₂, hB₂⟩ := hCutEx t ht a₀ b₂ ha₀.1 ha₀.2 hb₂.1 hb₂.2
      obtain ⟨T₀, hT₀⟩ := hOrigExRaw b₀ hb₀.2
      obtain ⟨T₁, hT₁⟩ := hOrigExRaw b₁ hb₁.2
      obtain ⟨T₂, hT₂⟩ := hOrigExRaw b₂ hb₂.2
      refine ⟨a₀, b₀, b₁, b₂, rfl, rfl, hBlt.1.1, hBlt.2, B₀, B₁, B₂, T₀, T₁, T₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2),
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
      rw [hEmitEq, hA_eq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · 
      rw [hA_eq] at hLen hAlt
      rcases hB_eq : filtBp t with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;>
        try (rw [hB_eq] at hLen; simp at hLen; try omega)
      right; right; right; right
      rw [hB_eq] at hBlt
      simp at hAlt hBlt
      have ha₀ := (hAm a₀).mp (by rw [hA_eq]; simp)
      have ha₁ := (hAm a₁).mp (by rw [hA_eq]; simp)
      have hb₀ := (hBm b₀).mp (by rw [hB_eq]; simp)
      have hb₁ := (hBm b₁).mp (by rw [hB_eq]; simp)
      obtain ⟨B₀, hB₀⟩ := hCutEx t ht a₀ b₀ ha₀.1 ha₀.2 hb₀.1 hb₀.2
      obtain ⟨B₁, hB₁⟩ := hCutEx t ht a₁ b₀ ha₁.1 ha₁.2 hb₀.1 hb₀.2
      obtain ⟨B₂, hB₂⟩ := hOrigExRaw b₀ hb₀.2
      obtain ⟨T₀, hT₀⟩ := hCutEx t ht a₀ b₁ ha₀.1 ha₀.2 hb₁.1 hb₁.2
      obtain ⟨T₁, hT₁⟩ := hCutEx t ht a₁ b₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2
      obtain ⟨T₂, hT₂⟩ := hOrigExRaw b₁ hb₁.2
      refine ⟨a₀, a₁, b₀, b₁, rfl, rfl, hAlt, hBlt, B₀, B₁, B₂, T₀, T₁, T₂,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2),
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, ?_⟩
      rw [hEmitEq, hA_eq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
    · 
      rw [hA_eq] at hLen hAlt
      rcases hB_eq : filtBp t with _ | ⟨b₀, _ | _⟩ <;>
        try (rw [hB_eq] at hLen; simp at hLen; try omega)
      right; right; left
      simp at hAlt
      have ha₀ := (hAm a₀).mp (by rw [hA_eq]; simp)
      have ha₁ := (hAm a₁).mp (by rw [hA_eq]; simp)
      have ha₂ := (hAm a₂).mp (by rw [hA_eq]; simp)
      have hb₀ := (hBm b₀).mp (by rw [hB_eq]; simp)
      obtain ⟨e₀, he₀⟩ := hCutEx t ht a₀ b₀ ha₀.1 ha₀.2 hb₀.1 hb₀.2
      obtain ⟨e₁, he₁⟩ := hCutEx t ht a₁ b₀ ha₁.1 ha₁.2 hb₀.1 hb₀.2
      obtain ⟨e₂, he₂⟩ := hCutEx t ht a₂ b₀ ha₂.1 ha₂.2 hb₀.1 hb₀.2
      obtain ⟨zb, hzb⟩ := hOrigExRaw b₀ hb₀.2
      refine ⟨a₀, a₁, a₂, b₀, rfl, rfl, hAlt.1.1, hAlt.2, e₀, e₁, e₂, zb,
        decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2),
        he₀, he₁, he₂, hzb, ?_⟩
      rw [hEmitEq, hA_eq, hB_eq]; dsimp only; rw [he₀, he₁, he₂, hzb]
    · 
      rw [hA_eq] at hLen hAlt
      rcases hB_eq : filtBp t with _ | _ <;>
        try (rw [hB_eq] at hLen; simp at hLen; try omega)
      left
      simp at hAlt
      refine ⟨rfl, ⟨a₀, a₁, a₂, a₃, rfl, hAlt.1.1, hAlt.2.1.1, hAlt.2.2⟩, ?_⟩
      rw [hEmitEq, hA_eq, hB_eq]
    · rw [hA_eq] at hLen; simp at hLen; try omega

  have hPairSetNe : ∀ {x y b : Fin K_raw.n}, x ≠ y → x ≠ b →
      ({x, b} : Finset (Fin K_raw.n)) ≠ {y, b} := by
    intro x y b hxy hxb hEq
    have hx : x ∈ ({y, b} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
    rcases Finset.mem_insert.mp hx with h | h
    · exact hxy h
    · exact hxb (Finset.mem_singleton.mp h)

  have hPairSingNe : ∀ {x b d : Fin K_raw.n}, x ≠ b →
      ({x, b} : Finset (Fin K_raw.n)) ≠ {d} := by
    intro x b d hxb hEq
    have hx : x ∈ ({d} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
    have hb : b ∈ ({d} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
    exact hxb ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hb).symm)

  have hEmitProps : ∀ t ∈ K_raw.tets,
      ((kstEmitTets K_raw u₀ c t).map zhTetFinset).Nodup ∧
      ∀ τ ∈ kstEmitTets K_raw u₀ c t,
        (zhTetFinset τ).card = 4 ∧
        (zhTetFinset τ).biUnion suppRaw = zhTetFinset t := by
    intro t ht
    rcases hFiltAB t ht with ⟨hAm, hBm, _, _, hUnion, _⟩
    rcases hSplitAB t ht with
      ⟨_, _, hEm⟩ |
      ⟨_, _, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
      ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12, e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, hzb, hEm⟩ |
      ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
    · rw [hEm]; simp
    · rw [hEm]
      have hs₀ := hSupp_orig t.1 z₀ hz₀
      have hs₁ := hSupp_orig t.2.1 z₁ hz₁
      have hs₂ := hSupp_orig t.2.2.1 z₂ hz₂
      have hs₃ := hSupp_orig t.2.2.2 z₃ hz₃
      have hBi : (zhTetFinset (z₀, z₁, z₂, z₃)).biUnion suppRaw = zhTetFinset t := by
        dsimp [zhTetFinset]
        rw [hBi4, hs₀, hs₁, hs₂, hs₃]
        ext v; simp
      refine ⟨by simp, ?_⟩
      intro τ hτ
      simp only [List.mem_singleton] at hτ; subst hτ
      refine ⟨?_, hBi⟩
      have hle4 : (zhTetFinset (z₀, z₁, z₂, z₃)).card ≤ 4 := by
        dsimp [zhTetFinset]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (Finset.card_le_two) 1)) 1)
      have hge4 : 4 ≤ (zhTetFinset (z₀, z₁, z₂, z₃)).card := by
        have h1 : ∀ z ∈ zhTetFinset (z₀, z₁, z₂, z₃), (suppRaw z).card = 1 := by
          intro z hz
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> simp [hs₀, hs₁, hs₂, hs₃]
        have hbi := Finset.card_biUnion_le (s := zhTetFinset (z₀, z₁, z₂, z₃)) (t := suppRaw)
        rw [hBi, hCard4_raw t ht, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at hbi
        exact hbi
      omega
    · rw [hEm]
      have ha₀_lt : u₀ a₀ < c := ((hAm a₀).mp (by rw [hA]; simp)).2
      have ha₁_lt : u₀ a₁ < c := ((hAm a₁).mp (by rw [hA]; simp)).2
      have ha₂_lt : u₀ a₂ < c := ((hAm a₂).mp (by rw [hA]; simp)).2
      have hb_gt : c < u₀ b := ((hBm b).mp (by rw [hB]; simp)).2
      have ha₀b : a₀ ≠ b := fun h => by rw [h] at ha₀_lt; linarith
      have ha₁b : a₁ ≠ b := fun h => by rw [h] at ha₁_lt; linarith
      have ha₂b : a₂ ≠ b := fun h => by rw [h] at ha₂_lt; linarith
      have hs_e₀ := hSupp_cut (a₀, b) e₀ he₀
      have hs_e₁ := hSupp_cut (a₁, b) e₁ he₁
      have hs_e₂ := hSupp_cut (a₂, b) e₂ he₂
      have hs_zb := hSupp_orig b zb hzb
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      refine ⟨by simp, ?_⟩
      intro τ hτ
      simp only [List.mem_singleton] at hτ; subst hτ
      rw [hOrientFinset]
      refine ⟨?_, ?_⟩
      · refine hCard4_of_ne ?_ ?_ ?_ ?_ ?_ ?_
        · intro h; exact hPairSetNe (ne_of_lt ha01) ha₀b (hs_e₀.symm.trans ((congrArg suppRaw h).trans hs_e₁))
        · intro h; exact hPairSetNe (ne_of_lt ha02) ha₀b (hs_e₀.symm.trans ((congrArg suppRaw h).trans hs_e₂))
        · intro h; exact hPairSingNe ha₀b (hs_e₀.symm.trans ((congrArg suppRaw h).trans hs_zb))
        · intro h; exact hPairSetNe (ne_of_lt ha12) ha₁b (hs_e₁.symm.trans ((congrArg suppRaw h).trans hs_e₂))
        · intro h; exact hPairSingNe ha₁b (hs_e₁.symm.trans ((congrArg suppRaw h).trans hs_zb))
        · intro h; exact hPairSingNe ha₂b (hs_e₂.symm.trans ((congrArg suppRaw h).trans hs_zb))
      · rw [← hUnion, hA, hB]
        dsimp [zhTetFinset]
        rw [hBi4, hs_e₀, hs_e₁, hs_e₂, hs_zb]
        ext v; simp; tauto
    · rw [hEm]
      have ha_lt : u₀ a < c := ((hAm a).mp (by rw [hA]; simp)).2
      have hb₀_gt : c < u₀ b₀ := ((hBm b₀).mp (by rw [hB]; simp)).2
      have hb₁_gt : c < u₀ b₁ := ((hBm b₁).mp (by rw [hB]; simp)).2
      have hb₂_gt : c < u₀ b₂ := ((hBm b₂).mp (by rw [hB]; simp)).2
      have hab₀ : a ≠ b₀ := fun h => by rw [h] at ha_lt; linarith
      have hab₁ : a ≠ b₁ := fun h => by rw [h] at ha_lt; linarith
      have hab₂ : a ≠ b₂ := fun h => by rw [h] at ha_lt; linarith
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hsB₀ := hSupp_cut (a, b₀) B₀ hB₀
      have hsB₁ := hSupp_cut (a, b₁) B₁ hB₁
      have hsB₂ := hSupp_cut (a, b₂) B₂ hB₂
      have hsT₀ := hSupp_orig b₀ T₀ hT₀
      have hsT₁ := hSupp_orig b₁ T₁ hT₁
      have hsT₂ := hSupp_orig b₂ T₂ hT₂
      have hSuppPW : List.Pairwise (· ≠ ·)
          [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] := by
        rw [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        simp only [Finset.pair_comm a]
        simp [List.pairwise_cons]
        exact ⟨⟨hPairSetNe (ne_of_lt hb01) hab₀.symm, hPairSetNe (ne_of_lt hb02) hab₀.symm,
            hPairSingNe hab₀.symm, hPairSingNe hab₀.symm, hPairSingNe hab₀.symm⟩,
          ⟨hPairSetNe (ne_of_lt hb12) hab₁.symm, hPairSingNe hab₁.symm,
            hPairSingNe hab₁.symm, hPairSingNe hab₁.symm⟩,
          ⟨hPairSingNe hab₂.symm, hPairSingNe hab₂.symm, hPairSingNe hab₂.symm⟩,
          ⟨ne_of_lt hb01, ne_of_lt hb02⟩,
          ne_of_lt hb12⟩
      rcases hPrismCardNodup B₀ B₁ B₂ T₀ T₁ T₂ posPar hSuppPW with ⟨_, hCards, hNod⟩
      refine ⟨hNod, ?_⟩
      intro τ hτ
      refine ⟨hCards τ hτ, ?_⟩
      have hmem : zhTetFinset τ ∈ (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset :=
        List.mem_map_of_mem hτ
      rw [hPrismMap] at hmem
      rw [← hUnion, hA, hB]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hf | hf | hf <;> {
        rw [hf, hBi4]
        simp only [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        ext v; simp; try tauto
      }
    · rw [hEm]
      have ha₀_lt : u₀ a₀ < c := ((hAm a₀).mp (by rw [hA]; simp)).2
      have ha₁_lt : u₀ a₁ < c := ((hAm a₁).mp (by rw [hA]; simp)).2
      have hb₀_gt : c < u₀ b₀ := ((hBm b₀).mp (by rw [hB]; simp)).2
      have hb₁_gt : c < u₀ b₁ := ((hBm b₁).mp (by rw [hB]; simp)).2
      have ha₀b₀ : a₀ ≠ b₀ := fun h => by rw [h] at ha₀_lt; linarith
      have ha₁b₀ : a₁ ≠ b₀ := fun h => by rw [h] at ha₁_lt; linarith
      have ha₀b₁ : a₀ ≠ b₁ := fun h => by rw [h] at ha₀_lt; linarith
      have ha₁b₁ : a₁ ≠ b₁ := fun h => by rw [h] at ha₁_lt; linarith
      have hsB₀ := hSupp_cut (a₀, b₀) B₀ hB₀
      have hsB₁ := hSupp_cut (a₁, b₀) B₁ hB₁
      have hsB₂ := hSupp_orig b₀ B₂ hB₂
      have hsT₀ := hSupp_cut (a₀, b₁) T₀ hT₀
      have hsT₁ := hSupp_cut (a₁, b₁) T₁ hT₁
      have hsT₂ := hSupp_orig b₁ T₂ hT₂
      have hCrossNe : ({a₁, b₀} : Finset (Fin K_raw.n)) ≠ {a₀, b₁} := by
        intro hEq
        have : a₁ ∈ ({a₀, b₁} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp this with h | h
        · exact (ne_of_lt ha01) h.symm
        · exact ha₁b₁ (Finset.mem_singleton.mp h)
      have hSuppPW : List.Pairwise (· ≠ ·)
          [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] := by
        rw [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        simp [List.pairwise_cons]
        refine ⟨⟨hPairSetNe (ne_of_lt ha01) ha₀b₀, ha₀b₀, ?_, ?_, hPairSingNe ha₀b₀⟩,
          ⟨ha₁b₀, hCrossNe, ?_, hPairSingNe ha₁b₀⟩,
          ⟨(hPairSingNe ha₀b₁).symm, (hPairSingNe ha₁b₁).symm, ne_of_lt hb01⟩,
          ⟨hPairSetNe (ne_of_lt ha01) ha₀b₁, ha₀b₁⟩,
          ha₁b₁⟩
        · rw [Finset.pair_comm a₀ b₀, Finset.pair_comm a₀ b₁]
          exact hPairSetNe (ne_of_lt hb01) ha₀b₀.symm
        · intro hEq
          have : a₀ ∈ ({a₁, b₁} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp this with h | h
          · exact (ne_of_lt ha01) h
          · exact ha₀b₁ (Finset.mem_singleton.mp h)
        · rw [Finset.pair_comm a₁ b₀, Finset.pair_comm a₁ b₁]
          exact hPairSetNe (ne_of_lt hb01) ha₁b₀.symm
      rcases hPrismCardNodup B₀ B₁ B₂ T₀ T₁ T₂ posPar hSuppPW with ⟨_, hCards, hNod⟩
      refine ⟨hNod, ?_⟩
      intro τ hτ
      refine ⟨hCards τ hτ, ?_⟩
      have hmem : zhTetFinset τ ∈ (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset :=
        List.mem_map_of_mem hτ
      rw [hPrismMap] at hmem
      rw [← hUnion, hA, hB]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hf | hf | hf <;> {
        rw [hf, hBi4]
        simp only [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        ext v; simp; try tauto
      }

  have hCard4_K₀ : ∀ τ ∈ T₀_list, (zhTetFinset τ).card = 4 := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_em⟩
    exact ((hEmitProps t ht).2 τ hτ_em).1

  have hNodup_K₀ : (T₀_list.map zhTetFinset).Nodup := by
    dsimp [T₀_list]
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun t ht => (hEmitProps t ht).1, ?_⟩
    have hPW_raw : List.Pairwise (fun t₁ t₂ => zhTetFinset t₁ ≠ zhTetFinset t₂) K_raw.tets :=
      (List.pairwise_map.mp hNodup_raw)
    have hPW_mem : ∀ {α : Type} {R : α → α → Prop} {l : List α},
        List.Pairwise R l → List.Pairwise (fun a b => a ∈ l ∧ b ∈ l ∧ R a b) l := by
      intro α R l hp
      induction hp with
      | nil => exact List.Pairwise.nil
      | @cons a l ha hp ih =>
        refine List.Pairwise.cons ?_ (List.Pairwise.imp ?_ ih)
        · intro b hb
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hb, ha b hb⟩
        · rintro x y ⟨hx, hy, hxy⟩
          exact ⟨List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, hxy⟩
    refine List.Pairwise.imp ?_ (hPW_mem hPW_raw)
    rintro t₁ t₂ ⟨ht₁, ht₂, hne⟩ f hf₁ hf₂
    rcases List.mem_map.mp hf₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨τ₂, hτ₂, hEq⟩
    have hBi₁ := ((hEmitProps t₁ ht₁).2 τ₁ hτ₁).2
    have hBi₂ := ((hEmitProps t₂ ht₂).2 τ₂ hτ₂).2
    exact hne (by rw [← hBi₁, ← hBi₂, hEq])

  have hNoOrph_K₀ : ∀ z : Fin N₀, ∃ τ ∈ T₀_list, z ∈ zhTetFinset τ := by
    intro z
    by_cases hz : z.val < n_cut
    · set ab := E_cut[z.val]'hz
      have hm := (hMem_Ecut ab).mp (List.getElem_mem hz)
      rcases hm with ⟨hua, hub, t, ht, ha_s, hb_s⟩
      have hz_cut : kstCutIdx K_raw u₀ c ab = some z := (hCutIdx_iff ab z).mpr ⟨hz, rfl⟩
      rcases hFiltAB t ht with ⟨hAm, hBm, _, _, _, _⟩
      have ha_A : ab.1 ∈ filtA t := (hAm ab.1).mpr ⟨ha_s, hua⟩
      have hb_B : ab.2 ∈ filtBp t := (hBm ab.2).mpr ⟨hb_s, hub⟩
      rcases hSplitAB t ht with
        ⟨hB, _, _⟩ | ⟨hA, _, _⟩ |
        ⟨a₀, a₁, a₂, b, hA, hB, _, _, e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, _, hEm⟩ |
        ⟨a, b₀, b₁, b₂, hA, hB, _, _, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
          hB₀, hB₁, hB₂, _, _, _, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB, _, _, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
          hB₀, hB₁, _, hT₀, hT₁, _, hEm⟩
      · rw [hB] at hb_B; cases hb_B
      · rw [hA] at ha_A; cases ha_A
      · rw [hA] at ha_A; rw [hB] at hb_B
        simp only [List.mem_singleton] at hb_B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_A
        refine ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩, ?_⟩
        rw [hOrientFinset]
        rcases ha_A with ha | ha | ha
        · have hEq : ab = (a₀, b) := Prod.ext ha hb_B
          rw [hEq] at hz_cut
          have hze : e₀ = z := Option.some.inj (he₀.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
        · have hEq : ab = (a₁, b) := Prod.ext ha hb_B
          rw [hEq] at hz_cut
          have hze : e₁ = z := Option.some.inj (he₁.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
        · have hEq : ab = (a₂, b) := Prod.ext ha hb_B
          rw [hEq] at hz_cut
          have hze : e₂ = z := Option.some.inj (he₂.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
      · rw [hA] at ha_A; rw [hB] at hb_B
        simp only [List.mem_singleton] at ha_A
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_B
        refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩, ?_⟩
        rw [hOrientFinset]
        rcases hb_B with hb | hb | hb
        · have hEq : ab = (a, b₀) := Prod.ext ha_A hb
          rw [hEq] at hz_cut
          have hze : B₀ = z := Option.some.inj (hB₀.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
        · have hEq : ab = (a, b₁) := Prod.ext ha_A hb
          rw [hEq] at hz_cut
          have hze : B₁ = z := Option.some.inj (hB₁.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
        · have hEq : ab = (a, b₂) := Prod.ext ha_A hb
          rw [hEq] at hz_cut
          have hze : B₂ = z := Option.some.inj (hB₂.symm.trans hz_cut)
          rw [← hze]; simp [zhTetFinset]
      · rw [hA] at ha_A; rw [hB] at hb_B
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_A hb_B
        rcases hb_B with hb | hb
        · refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩, ?_⟩
          rw [hOrientFinset]
          rcases ha_A with ha | ha
          · have hEq : ab = (a₀, b₀) := Prod.ext ha hb
            rw [hEq] at hz_cut
            have hze : B₀ = z := Option.some.inj (hB₀.symm.trans hz_cut)
            rw [← hze]; simp [zhTetFinset]
          · have hEq : ab = (a₁, b₀) := Prod.ext ha hb
            rw [hEq] at hz_cut
            have hze : B₁ = z := Option.some.inj (hB₁.symm.trans hz_cut)
            rw [← hze]; simp [zhTetFinset]
        · refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩, ?_⟩
          rw [hOrientFinset]
          rcases ha_A with ha | ha
          · have hEq : ab = (a₀, b₁) := Prod.ext ha hb
            rw [hEq] at hz_cut
            have hze : T₀ = z := Option.some.inj (hT₀.symm.trans hz_cut)
            rw [← hze]; simp [zhTetFinset]
          · have hEq : ab = (a₁, b₁) := Prod.ext ha hb
            rw [hEq] at hz_cut
            have hze : T₁ = z := Option.some.inj (hT₁.symm.trans hz_cut)
            rw [← hze]; simp [zhTetFinset]
    · set b := V_orig[z.val - n_cut]'(hOrigBound z hz)
      have hub : c < u₀ b := (hMem_Vorig b).mp (List.getElem_mem (hOrigBound z hz))
      have hz_orig : kstOrigIdx K_raw u₀ c b = some z := (hOrigIdx_iff b z).mpr ⟨hz, rfl⟩
      obtain ⟨t, ht, hb_s⟩ := hNoOrph_raw b
      rcases hFiltAB t ht with ⟨_, hBm, _, _, _, _⟩
      have hb_B : b ∈ filtBp t := (hBm b).mpr ⟨hb_s, hub⟩
      rcases hSplitAB t ht with
        ⟨hB, _, _⟩ |
        ⟨_, _, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
        ⟨_, _, _, b', _, hB, _, _, e₀, e₁, e₂, zb, posPar, _, _, _, hzb, hEm⟩ |
        ⟨_, b₀, b₁, b₂, _, hB, _, _, B₀, _, _, T₀, T₁, T₂, posPar,
          _, _, _, hT₀, hT₁, hT₂, hEm⟩ |
        ⟨_, _, b₀, b₁, _, hB, _, _, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
          _, _, hB₂, _, _, hT₂, hEm⟩
      · rw [hB] at hb_B; cases hb_B
      · refine ⟨(z₀, z₁, z₂, z₃),
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩, ?_⟩
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hb_s ⊢
        rcases hb_s with hb | hb | hb | hb
        · rw [hb] at hz_orig; left; exact (Option.some.inj (hz₀.symm.trans hz_orig)).symm
        · rw [hb] at hz_orig; right; left; exact (Option.some.inj (hz₁.symm.trans hz_orig)).symm
        · rw [hb] at hz_orig; right; right; left; exact (Option.some.inj (hz₂.symm.trans hz_orig)).symm
        · rw [hb] at hz_orig; right; right; right; exact (Option.some.inj (hz₃.symm.trans hz_orig)).symm
      · rw [hB] at hb_B; simp only [List.mem_singleton] at hb_B
        rw [hb_B] at hz_orig
        have hze : zb = z := Option.some.inj (hzb.symm.trans hz_orig)
        exact ⟨kstOrientFix (e₀, e₁, e₂, zb) posPar,
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp⟩,
          by rw [← hze, hOrientFinset]; simp [zhTetFinset]⟩
      · rw [hB] at hb_B; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_B
        refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
          List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩, ?_⟩
        rw [hOrientFinset]
        rcases hb_B with hb | hb | hb
        · rw [hb] at hz_orig
          have hze : T₀ = z := Option.some.inj (hT₀.symm.trans hz_orig)
          rw [← hze]; simp [zhTetFinset]
        · rw [hb] at hz_orig
          have hze : T₁ = z := Option.some.inj (hT₁.symm.trans hz_orig)
          rw [← hze]; simp [zhTetFinset]
        · rw [hb] at hz_orig
          have hze : T₂ = z := Option.some.inj (hT₂.symm.trans hz_orig)
          rw [← hze]; simp [zhTetFinset]
      · rw [hB] at hb_B; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_B
        rcases hb_B with hb | hb
        · rw [hb] at hz_orig
          have hze : B₂ = z := Option.some.inj (hB₂.symm.trans hz_orig)
          exact ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [← hze, hOrientFinset]; simp [zhTetFinset]⟩
        · rw [hb] at hz_orig
          have hze : T₂ = z := Option.some.inj (hT₂.symm.trans hz_orig)
          exact ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
            List.mem_flatMap.mpr ⟨t, ht, by rw [hEm]; simp [kstPrism3]⟩,
            by rw [← hze, hOrientFinset]; simp [zhTetFinset]⟩

  
  have hColOrigEx : ∀ v : Fin K_col.n,
      ∃ z : Fin N₀, kstOrigIdx K_raw u₀ c (ι_col v) = some z :=
    fun v => hOrigExRaw (ι_col v) (hAbove_col v)
  let ι_col₀ : Fin K_col.n → Fin N₀ := fun v => Classical.choose (hColOrigEx v)
  have hColOrig_spec : ∀ v : Fin K_col.n,
      kstOrigIdx K_raw u₀ c (ι_col v) = some (ι_col₀ v) :=
    fun v => Classical.choose_spec (hColOrigEx v)

  have hSupp_col₀ : ∀ v : Fin K_col.n, suppRaw (ι_col₀ v) = {ι_col v} :=
    fun v => hSupp_orig (ι_col v) (ι_col₀ v) (hColOrig_spec v)

  have hInj_ιcol₀ : Function.Injective ι_col₀ := by
    intro v₁ v₂ hEq
    apply hInj_ιcol
    apply Finset.singleton_injective
    rw [← hSupp_col₀ v₁, ← hSupp_col₀ v₂, hEq]

  have hVertCarr_orig : ∀ (b : Fin K_raw.n) (z : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some z →
      kstVertCarrier K_raw u₀ c z = Pi.single b (1 : ℝ) := by
    intro b z h
    rcases (hOrigIdx_iff b z).mp h with ⟨hnc, hget⟩
    dsimp [kstVertCarrier]
    change (if h : z.val < n_cut then
        let ab := E_cut[z.val]'h
        ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
        ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ)
      else Pi.single (V_orig[z.val - n_cut]'(hOrigBound z h)) (1 : ℝ)) = Pi.single b (1 : ℝ)
    simp only [hnc, ↓reduceDIte, hget]

  have hPush_comm : ∀ w : Fin K_col.n → ℝ,
      L_carr (pbtcPushLinear ι_col₀ w) = pbtcPushLinear ι_col w := by
    intro w
    dsimp [L_carr, pbtcPushLinear]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [map_smul, Fintype.linearCombination_apply_single, one_smul,
      hVertCarr_orig (ι_col v) (ι_col₀ v) (hColOrig_spec v)]

  have hEmit_col : ∀ t_c ∈ K_col.tets,
      kstEmitTets K_raw u₀ c (pbtcMapTet ι_col t_c) = [pbtcMapTet ι_col₀ t_c] := by
    intro t_c ht_c
    have ht_raw : pbtcMapTet ι_col t_c ∈ K_raw.tets := hMap_col t_c ht_c
    rcases hFiltAB (pbtcMapTet ι_col t_c) ht_raw with ⟨hAm, _, _, _, _, _⟩
    have hA_nil : filtA (pbtcMapTet ι_col t_c) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      rcases (hAm u).mp hu with ⟨hus, hult⟩
      simp only [pbtcMapTet, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hus
      rcases hus with rfl | rfl | rfl | rfl <;> linarith [hAbove_col t_c.1,
        hAbove_col t_c.2.1, hAbove_col t_c.2.2.1, hAbove_col t_c.2.2.2]
    rcases hSplitAB (pbtcMapTet ι_col t_c) ht_raw with
      ⟨_, ⟨a₀, a₁, a₂, a₃, hA, _⟩, _⟩ |
      ⟨_, _, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
      ⟨a₀, a₁, a₂, b, hA, _⟩ |
      ⟨a, b₀, b₁, b₂, hA, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, _⟩
    · rw [hA_nil] at hA; cases hA
    · rw [hEm]
      dsimp [pbtcMapTet] at hz₀ hz₁ hz₂ hz₃ ⊢
      have e0 : z₀ = ι_col₀ t_c.1 := Option.some.inj (hz₀.symm.trans (hColOrig_spec t_c.1))
      have e1 : z₁ = ι_col₀ t_c.2.1 := Option.some.inj (hz₁.symm.trans (hColOrig_spec t_c.2.1))
      have e2 : z₂ = ι_col₀ t_c.2.2.1 := Option.some.inj (hz₂.symm.trans (hColOrig_spec t_c.2.2.1))
      have e3 : z₃ = ι_col₀ t_c.2.2.2 := Option.some.inj (hz₃.symm.trans (hColOrig_spec t_c.2.2.2))
      rw [e0, e1, e2, e3]
    · rw [hA_nil] at hA; cases hA
    · rw [hA_nil] at hA; cases hA
    · rw [hA_nil] at hA; cases hA

  have hColTet_mem : ∀ t_c ∈ K_col.tets, pbtcMapTet ι_col₀ t_c ∈ T₀_list := by
    intro t_c ht_c
    exact List.mem_flatMap.mpr ⟨pbtcMapTet ι_col t_c, hMap_col t_c ht_c,
      by rw [hEmit_col t_c ht_c]; simp⟩

  let Q_buf := Q_col.map (pbtcMapTet ι_col₀)
  let t₀ := pbtcMapTet ι_col₀ t₀_col
  let ψ_buf := pbtcPushLinear ι_col₀ ∘ ψ_col
  let B_buf := {w : Fin N₀ → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier N₀ (zhTetFinset t)}
  let E_ext := {w : Fin N₀ → ℝ | ∃ t ∈ T₀_list, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier N₀ (zhTetFinset t)}
  let pull_col₀ : (Fin N₀ → ℝ) → (Fin K_col.n → ℝ) := fun w v => w (ι_col₀ v)
  let φ_buf : (Fin N₀ → ℝ) → R3 := fun w => φ_col (pull_col₀ w)

  have hQbuf_sub : ∀ t ∈ Q_buf, t ∈ T₀_list := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨t_c, ht_q, rfl⟩
    exact hColTet_mem t_c (hQ_sub_col t_c ht_q)

  have ht₀_mem : t₀ ∈ Q_buf := List.mem_map_of_mem ht₀_col

  have hNe_K₀ : T₀_list ≠ [] :=
    List.ne_nil_of_mem (hQbuf_sub t₀ ht₀_mem)

  have hPull_push : ∀ w_c : Fin K_col.n → ℝ,
      pull_col₀ (pbtcPushLinear ι_col₀ w_c) = w_c := by
    intro w_c
    ext v
    simp only [pull_col₀, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hInj_ιcol₀.eq_iff]
    simp

  have hPush_sum : ∀ {m n : ℕ} (ι : Fin m → Fin n) (w_c : Fin m → ℝ),
      ∑ k : Fin n, (pbtcPushLinear ι w_c) k = ∑ v : Fin m, w_c v := by
    intro m n ι w_c
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← Finset.mul_sum]
    have h1 : ∑ k : Fin n, (Pi.single (ι v) (1 : ℝ) : Fin n → ℝ) k = 1 := by
      simp [Pi.single_apply]
    rw [h1, mul_one]

  have hTetFinset_map : ∀ t_c : Fin K_col.n × Fin K_col.n × Fin K_col.n × Fin K_col.n,
      zhTetFinset (pbtcMapTet ι_col₀ t_c) = (zhTetFinset t_c).image ι_col₀ := by
    intro t_c
    ext k
    simp [zhTetFinset, pbtcMapTet]

  have hPush_simp : ∀ (f : Finset (Fin K_col.n)) (w_c : Fin K_col.n → ℝ),
      w_c ∈ zhSimplexCarrier K_col.n f →
      pbtcPushLinear ι_col₀ w_c ∈ zhSimplexCarrier N₀ (f.image ι_col₀) := by
    intro f w_c ⟨hnn, hsum, hsupp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k
      simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg ?_
      intro v _
      refine mul_nonneg (hnn v) ?_
      by_cases h : k = ι_col₀ v <;> simp [h]
    · rw [hPush_sum, hsum]
    · intro k hk
      simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero ?_
      intro v _
      by_cases hvf : v ∈ f
      · have hne : k ≠ ι_col₀ v := fun hEq => hk (hEq ▸ Finset.mem_image_of_mem ι_col₀ hvf)
        simp [hne]
      · rw [hsupp v hvf, zero_mul]

  have hPull_simp : ∀ (f : Finset (Fin K_col.n)) (w : Fin N₀ → ℝ),
      w ∈ zhSimplexCarrier N₀ (f.image ι_col₀) →
      pbtcPushLinear ι_col₀ (pull_col₀ w) = w ∧ pull_col₀ w ∈ zhSimplexCarrier K_col.n f := by
    intro f w ⟨hnn, hsum, hsupp⟩
    have hEq : pbtcPushLinear ι_col₀ (pull_col₀ w) = w := by
      ext k
      by_cases hk : ∃ v : Fin K_col.n, ι_col₀ v = k
      · rcases hk with ⟨v, rfl⟩
        exact congrFun (hPull_push (pull_col₀ w)) v
      · have hnot : k ∉ f.image ι_col₀ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
          exact hk ⟨v, hv⟩
        rw [hsupp k hnot]
        simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero ?_
        intro v _
        have hne : k ≠ ι_col₀ v := fun h => hk ⟨v, h.symm⟩
        simp [hne]
    refine ⟨hEq, ?_, ?_, ?_⟩
    · intro v; exact hnn (ι_col₀ v)
    · rw [← hPush_sum ι_col₀ (pull_col₀ w), hEq, hsum]
    · intro v hvf
      apply hsupp (ι_col₀ v)
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v', hv'f, hv'Eq⟩
      exact hvf (hInj_ιcol₀ hv'Eq ▸ hv'f)

  have hBbuf_push_pull : (∀ w_c ∈ B_col, pbtcPushLinear ι_col₀ w_c ∈ B_buf) ∧
      (∀ w ∈ B_buf, pbtcPushLinear ι_col₀ (pull_col₀ w) = w ∧ pull_col₀ w ∈ B_col) := by
    refine ⟨?_, ?_⟩
    · rintro w_c ⟨t_q, ht_q, hw_c⟩
      refine ⟨pbtcMapTet ι_col₀ t_q, List.mem_map_of_mem ht_q, ?_⟩
      rw [hTetFinset_map]
      exact hPush_simp (zhTetFinset t_q) w_c hw_c
    · rintro w ⟨t_b, ht_b, hw⟩
      rcases List.mem_map.mp ht_b with ⟨t_q, ht_q, rfl⟩
      rw [hTetFinset_map] at hw
      rcases hPull_simp (zhTetFinset t_q) w hw with ⟨hEq, hw_c⟩
      exact ⟨hEq, t_q, ht_q, hw_c⟩

  have hAbove_Bbuf : ∀ w ∈ B_buf, c < u_PL (L_carr w) := by
    intro w hw
    rcases hBbuf_push_pull.2 w hw with ⟨hw_eq, t_q, _, hw_c⟩
    rw [← hw_eq, hPush_comm]
    set w_c := pull_col₀ w
    rcases hw_c with ⟨hnn, hsum, _⟩
    have hu_eq : u_PL (pbtcPushLinear ι_col w_c) = ∑ v : Fin K_col.n, w_c v * u₀ (ι_col v) := by
      dsimp [u_PL, pbtcPushLinear]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro v _
      simp only [mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hu_eq]
    have hex_pos : ∃ v : Fin K_col.n, 0 < w_c v := by
      by_contra hall
      have hzero : ∀ v ∈ (Finset.univ : Finset (Fin K_col.n)), w_c v = 0 :=
        fun v _ => le_antisymm (le_of_not_gt fun hp => hall ⟨v, hp⟩) (hnn v)
      have := Finset.sum_eq_zero hzero
      linarith
    rcases hex_pos with ⟨v_star, hv_star⟩
    have hlt_sum : ∑ v : Fin K_col.n, w_c v * c < ∑ v : Fin K_col.n, w_c v * u₀ (ι_col v) :=
      Finset.sum_lt_sum
        (fun v _ => mul_le_mul_of_nonneg_left (le_of_lt (hAbove_col v)) (hnn v))
        ⟨v_star, Finset.mem_univ v_star, mul_lt_mul_of_pos_left (hAbove_col v_star) hv_star⟩
    rwa [← Finset.sum_mul, hsum, one_mul] at hlt_sum

  have hCont_push : Continuous (pbtcPushLinear ι_col₀) := by
    refine continuous_pi fun k => ?_
    simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const

  have hCont_pull : Continuous pull_col₀ :=
    continuous_pi fun v => continuous_apply (ι_col₀ v)

  have hPA_ψbuf : IsZHChartPAOn (closedCube3 1) ψ_buf := by
    rcases hPA_ψcol with ⟨hCont_ψcol, cells, hPart, hAff⟩
    refine ⟨hCont_push.comp_continuousOn hCont_ψcol, cells, hPart, ?_⟩
    intro H hH
    rcases hAff H hH with ⟨A, hEqOn⟩
    refine ⟨(pbtcPushLinear ι_col₀).toAffineMap.comp A, ?_⟩
    intro x hx
    change pbtcPushLinear ι_col₀ (ψ_col x) = pbtcPushLinear ι_col₀ (A x)
    rw [hEqOn hx]

  have hMaps_ψbuf : Set.MapsTo ψ_buf (closedCube3 1) B_buf :=
    fun x hx => hBbuf_push_pull.1 (ψ_col x) (hMaps_ψcol hx)

  have hMaps_pull_Bbuf : Set.MapsTo pull_col₀ B_buf B_col :=
    fun w hw => (hBbuf_push_pull.2 w hw).2

  have hCont_φbuf : ContinuousOn φ_buf B_buf :=
    hCont_φcol.comp hCont_pull.continuousOn hMaps_pull_Bbuf

  have hMaps_φbuf : Set.MapsTo φ_buf B_buf (closedCube3 1) :=
    fun w hw => hMaps_φcol (hMaps_pull_Bbuf hw)

  have hLeft_buf : ∀ x ∈ closedCube3 1, φ_buf (ψ_buf x) = x := by
    intro x hx
    dsimp [φ_buf, ψ_buf]
    rw [hPull_push, hLeft_col x hx]

  have hRight_buf : ∀ w ∈ B_buf, ψ_buf (φ_buf w) = w := by
    intro w hw
    rcases hBbuf_push_pull.2 w hw with ⟨hw_eq, hw_c⟩
    dsimp [ψ_buf, φ_buf]
    rw [hRight_col (pull_col₀ w) hw_c, hw_eq]

  have hPush_single : ∀ v : Fin K_col.n,
      pbtcPushLinear ι_col₀ (Pi.single v (1 : ℝ)) = Pi.single (ι_col₀ v) (1 : ℝ) := by
    intro v
    ext k
    simp [pbtcPushLinear, Pi.single_apply, ite_apply]

  have hAt0_buf : ∀ u ∈ stdTetSet3, ψ_buf (A_t0 u) = zhStdTetEmbed N₀ t₀ u := by
    intro u hu
    dsimp [ψ_buf]
    rw [hAt0_embed u hu]
    dsimp [zhStdTetEmbed, zhTetBaryComb, t₀, pbtcMapTet]
    simp only [map_add, map_smul, hPush_single]

  have hMapTet_inj : Function.Injective (pbtcMapTet ι_col₀) := by
    intro t₁ t₂ h
    dsimp [pbtcMapTet] at h
    rcases Prod.mk.inj h with ⟨h1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h2, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨h3, h4⟩
    exact Prod.ext (hInj_ιcol₀ h1)
      (Prod.ext (hInj_ιcol₀ h2) (Prod.ext (hInj_ιcol₀ h3) (hInj_ιcol₀ h4)))

  have hInter_buf : B_buf ∩ E_ext = ψ_buf '' (closedCube3 1 \ openCube3 1) := by
    have hImgEq : ψ_buf '' (closedCube3 1 \ openCube3 1) =
        pbtcPushLinear ι_col₀ '' (B_col ∩ E_col) := by
      dsimp [ψ_buf]
      rw [Set.image_comp, ← hInter_col]
    rw [hImgEq]
    ext w
    constructor
    · rintro ⟨hwB, τ_e, hτ_e_mem, hτ_e_notQ, hw_τe⟩
      rcases hBbuf_push_pull.2 w hwB with ⟨hw_eq, t_q, ht_q, hw_tq⟩
      let w_c := pull_col₀ w
      have hex_vq : ∃ v_q ∈ zhTetFinset t_q, 0 < w_c v_q := by
        by_contra hall
        have hzero : ∀ v ∈ (Finset.univ : Finset (Fin K_col.n)), w_c v = 0 := by
          intro v _
          by_cases hvt : v ∈ zhTetFinset t_q
          · exact le_antisymm (le_of_not_gt fun hp => hall ⟨v, hvt, hp⟩) (hw_tq.1 v)
          · exact hw_tq.2.2 v hvt
        have := Finset.sum_eq_zero hzero
        linarith [hw_tq.2.1]
      rcases hex_vq with ⟨v_q, hv_q, hpos_vq⟩
      have hw_vq_pos : 0 < w (ι_col₀ v_q) := hpos_vq
      have h_in_τe : ι_col₀ v_q ∈ zhTetFinset τ_e := by
        by_contra hnot
        have := hw_τe.2.2 (ι_col₀ v_q) hnot
        linarith
      rcases List.mem_flatMap.mp hτ_e_mem with ⟨t_raw, ht_raw, hτ_em⟩
      have hBi := ((hEmitProps t_raw ht_raw).2 τ_e hτ_em).2
      have h_in_raw : ι_col v_q ∈ zhTetFinset t_raw := by
        rw [← hBi, Finset.mem_biUnion]
        exact ⟨ι_col₀ v_q, h_in_τe, by rw [hSupp_col₀ v_q]; simp⟩
      obtain ⟨t_c, ht_c, ht_raw_eq⟩ :=
        hFull_Qcol t_raw ht_raw ⟨t_q, ht_q, v_q, hv_q, h_in_raw⟩
      rw [ht_raw_eq, hEmit_col t_c ht_c, List.mem_singleton] at hτ_em
      have htc_notQ : t_c ∉ Q_col := fun hmem => hτ_e_notQ (hτ_em ▸ List.mem_map_of_mem hmem)
      rw [hτ_em, hTetFinset_map] at hw_τe
      have hw_tc : w_c ∈ zhSimplexCarrier K_col.n (zhTetFinset t_c) :=
        (hPull_simp (zhTetFinset t_c) w hw_τe).2
      exact ⟨w_c, ⟨⟨t_q, ht_q, hw_tq⟩, ⟨t_c, ht_c, htc_notQ, hw_tc⟩⟩, hw_eq⟩
    · rintro ⟨w_c, ⟨hw_Bcol, t_e, ht_e, ht_e_notQ, hw_te⟩, rfl⟩
      refine ⟨hBbuf_push_pull.1 w_c hw_Bcol, pbtcMapTet ι_col₀ t_e, hColTet_mem t_e ht_e, ?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨t_q, ht_q, hEq⟩
        exact ht_e_notQ (hMapTet_inj hEq.symm ▸ ht_q)
      · rw [hTetFinset_map]
        exact hPush_simp (zhTetFinset t_e) w_c hw_te

  
  have hVertCarr_cut : ∀ (a b : Fin K_raw.n) (z : Fin N₀),
      kstCutIdx K_raw u₀ c (a, b) = some z →
      kstVertCarrier K_raw u₀ c z =
        ((u₀ b - c) / (u₀ b - u₀ a)) • Pi.single a (1 : ℝ) +
        ((c - u₀ a) / (u₀ b - u₀ a)) • Pi.single b (1 : ℝ) := by
    intro a b z h
    rcases (hCutIdx_iff (a, b) z).mp h with ⟨hz, hget⟩
    dsimp [kstVertCarrier]
    change (if h : z.val < n_cut then
        let ab := E_cut[z.val]'h
        ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
        ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ)
      else Pi.single (V_orig[z.val - n_cut]'(hOrigBound z h)) (1 : ℝ)) = _
    simp only [hz, ↓reduceDIte, hget]

  have hVertCarr_props : ∀ z : Fin N₀,
      (∀ v : Fin K_raw.n, 0 ≤ kstVertCarrier K_raw u₀ c z v) ∧
      (∑ v : Fin K_raw.n, kstVertCarrier K_raw u₀ c z v = 1) ∧
      (∀ v : Fin K_raw.n, v ∉ suppRaw z → kstVertCarrier K_raw u₀ c z v = 0) ∧
      (c ≤ u_PL (kstVertCarrier K_raw u₀ c z)) := by
    intro z
    by_cases hz : z.val < n_cut
    · set ab := E_cut[z.val]'hz
      rcases (hMem_Ecut ab).mp (List.getElem_mem hz) with ⟨hua, hub, _⟩
      have hz_cut : kstCutIdx K_raw u₀ c ab = some z := (hCutIdx_iff ab z).mpr ⟨hz, rfl⟩
      rw [hVertCarr_cut ab.1 ab.2 z hz_cut, hSupp_cut ab z hz_cut]
      have hden : 0 < u₀ ab.2 - u₀ ab.1 := by linarith
      have hnum1 : 0 ≤ u₀ ab.2 - c := by linarith
      have hnum2 : 0 ≤ c - u₀ ab.1 := by linarith
      have hw1 : 0 ≤ (u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1) := div_nonneg hnum1 (le_of_lt hden)
      have hw2 : 0 ≤ (c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1) := div_nonneg hnum2 (le_of_lt hden)
      have hSingle_sum : ∀ x : Fin K_raw.n,
          ∑ v : Fin K_raw.n, (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) v = 1 := by
        intro x; simp [Pi.single_apply]
      have hSingle_uPL : ∀ x : Fin K_raw.n,
          u_PL (Pi.single x (1 : ℝ)) = u₀ x := by
        intro x
        dsimp [u_PL]
        simp [Pi.single_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (mul_nonneg hw1 ?_) (mul_nonneg hw2 ?_)
        · by_cases h : v = ab.1 <;> simp [h]
        · by_cases h : v = ab.2 <;> simp [h]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum, mul_one]
        field_simp [ne_of_gt hden]
        ring
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
      · dsimp [u_PL]
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        have hu1 : ∑ v : Fin K_raw.n, (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) v * u₀ v = u₀ ab.1 :=
          hSingle_uPL ab.1
        have hu2 : ∑ v : Fin K_raw.n, (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) v * u₀ v = u₀ ab.2 :=
          hSingle_uPL ab.2
        rw [hu1, hu2]
        have heq_c : ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) * u₀ ab.1 +
            ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) * u₀ ab.2 = c := by
          field_simp [ne_of_gt hden]
          ring
        linarith
    · set b := V_orig[z.val - n_cut]'(hOrigBound z hz)
      have hub : c < u₀ b := (hMem_Vorig b).mp (List.getElem_mem (hOrigBound z hz))
      have hz_orig : kstOrigIdx K_raw u₀ c b = some z := (hOrigIdx_iff b z).mpr ⟨hz, rfl⟩
      rw [hVertCarr_orig b z hz_orig, hSupp_orig b z hz_orig]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v; by_cases h : v = b <;> simp [h]
      · simp
      · intro v hv
        have hvb : v ≠ b := Finset.notMem_singleton.mp hv
        simp [hvb]
      · dsimp [u_PL]
        have : ∑ v : Fin K_raw.n, (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) v * u₀ v = u₀ b := by
          simp [Pi.single_apply]
        linarith

  have hLcarr_apply : ∀ (z_vec : Fin N₀ → ℝ) (v : Fin K_raw.n),
      L_carr z_vec v = ∑ z : Fin N₀, z_vec z * kstVertCarrier K_raw u₀ c z v := by
    intro z_vec v
    dsimp [L_carr]
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rfl

  have hLcarr_sum : ∀ z_vec : Fin N₀ → ℝ,
      ∑ v : Fin K_raw.n, L_carr z_vec v = ∑ z : Fin N₀, z_vec z := by
    intro z_vec
    simp only [hLcarr_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [← Finset.mul_sum, (hVertCarr_props z).2.1, mul_one]

  have hLcarr_forward : ∀ z_vec : Fin N₀ → ℝ,
      (∃ τ ∈ T₀_list, z_vec ∈ zhSimplexCarrier N₀ (zhTetFinset τ)) →
      (∃ t ∈ K_raw.tets, L_carr z_vec ∈ zhSimplexCarrier K_raw.n (zhTetFinset t)) ∧
      c ≤ u_PL (L_carr z_vec) := by
    rintro z_vec ⟨τ, hτ_mem, hz_nn, hz_sum, hz_supp⟩
    rcases List.mem_flatMap.mp hτ_mem with ⟨t, ht, hτ_em⟩
    have hBi := ((hEmitProps t ht).2 τ hτ_em).2
    refine ⟨⟨t, ht, ?_, ?_, ?_⟩, ?_⟩
    · intro v
      rw [hLcarr_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hz_nn z) ((hVertCarr_props z).1 v)
    · rw [hLcarr_sum, hz_sum]
    · intro v hv_not
      rw [hLcarr_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz_in : z ∈ zhTetFinset τ
      · have hv_not_z : v ∉ suppRaw z := fun hvz =>
          hv_not (hBi ▸ Finset.mem_biUnion.mpr ⟨z, hz_in, hvz⟩)
        rw [(hVertCarr_props z).2.2.1 v hv_not_z, mul_zero]
      · rw [hz_supp z hz_in, zero_mul]
    · have hu_eq : u_PL (L_carr z_vec) =
          ∑ z : Fin N₀, z_vec z * u_PL (kstVertCarrier K_raw u₀ c z) := by
        dsimp [u_PL]
        simp only [hLcarr_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum]
      rw [hu_eq]
      calc c = (∑ z : Fin N₀, z_vec z) * c := by rw [hz_sum, one_mul]
        _ = ∑ z : Fin N₀, z_vec z * c := Finset.sum_mul _ _ _
        _ ≤ ∑ z : Fin N₀, z_vec z * u_PL (kstVertCarrier K_raw u₀ c z) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ((hVertCarr_props z).2.2.2) (hz_nn z)

  classical
  let p_fn : Fin K_raw.n → ℝ := fun a => c - u₀ a
  let q_fn : Fin K_raw.n → ℝ := fun b => u₀ b - c
  let P_lt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w a =>
    ∑ u ∈ Finset.univ.filter (fun u : Fin K_raw.n => u < a ∧ u₀ u < c), w u * p_fn u
  let P_le : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w a => P_lt w a + w a * p_fn a
  let Q_lt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w b =>
    ∑ v ∈ Finset.univ.filter (fun v : Fin K_raw.n => v < b ∧ c < u₀ v), w v * q_fn v
  let Q_le : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ := fun w b => Q_lt w b + w b * q_fn b
  let S_neg : (Fin K_raw.n → ℝ) → ℝ := fun w =>
    ∑ u ∈ Finset.univ.filter (fun u : Fin K_raw.n => u₀ u < c), w u * p_fn u
  let S_pos : (Fin K_raw.n → ℝ) → ℝ := fun w =>
    ∑ v ∈ Finset.univ.filter (fun v : Fin K_raw.n => c < u₀ v), w v * q_fn v

  let σ_inv : (Fin K_raw.n → ℝ) → (Fin N₀ → ℝ) := fun w z =>
    if h : z.val < n_cut then
      let ab := E_cut[z.val]'h
      ((p_fn ab.1 + q_fn ab.2) / (p_fn ab.1 * q_fn ab.2)) *
        max 0 (min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2))
    else
      let b := V_orig[z.val - n_cut]'(hOrigBound z h)
      (1 / q_fn b) * max 0 (Q_le w b - max (Q_lt w b) (S_neg w))

  have hLevel_diff : ∀ w : Fin K_raw.n → ℝ, (∑ v : Fin K_raw.n, w v = 1) →
      u_PL w - c = S_pos w - S_neg w := by
    intro w hsum
    have hLHS : u_PL w - c = ∑ v : Fin K_raw.n, w v * (u₀ v - c) := by
      dsimp [u_PL]
      calc (∑ v : Fin K_raw.n, w v * u₀ v) - c
          = (∑ v : Fin K_raw.n, w v * u₀ v) - (∑ v : Fin K_raw.n, w v) * c := by rw [hsum, one_mul]
        _ = ∑ v : Fin K_raw.n, (w v * u₀ v - w v * c) := by rw [Finset.sum_mul, Finset.sum_sub_distrib]
        _ = ∑ v : Fin K_raw.n, w v * (u₀ v - c) :=
            Finset.sum_congr rfl fun v _ => by ring
    rw [hLHS]
    dsimp [S_pos, S_neg, p_fn, q_fn]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases lt_or_gt_of_ne (hc_reg v) with hlt | hgt
    · have hnot : ¬ (c < u₀ v) := not_lt_of_gt hlt
      simp [hlt, hnot]; ring
    · have hnot : ¬ (u₀ v < c) := not_lt_of_gt hgt
      simp [hgt, hnot]

  have hSigma_nonneg : ∀ (w : Fin K_raw.n → ℝ) (z : Fin N₀), 0 ≤ σ_inv w z := by
    intro w z
    by_cases hz : z.val < n_cut
    · simp only [σ_inv, hz, ↓reduceDIte]
      set ab := E_cut[z.val]'hz
      rcases (hMem_Ecut ab).mp (List.getElem_mem hz) with ⟨hua, hub, _⟩
      have hp : 0 < p_fn ab.1 := by dsimp [p_fn]; linarith
      have hq : 0 < q_fn ab.2 := by dsimp [q_fn]; linarith
      exact mul_nonneg
        (div_nonneg (by linarith) (le_of_lt (mul_pos hp hq)))
        (le_max_left 0 _)
    · simp only [σ_inv, hz, ↓reduceDIte]
      set b := V_orig[z.val - n_cut]'(hOrigBound z hz)
      have hub : c < u₀ b := (hMem_Vorig b).mp (List.getElem_mem (hOrigBound z hz))
      have hq : 0 < q_fn b := by dsimp [q_fn]; linarith
      exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hq)) (le_max_left 0 _)

  have hSigma_zero_of_vert_zero : ∀ (w : Fin K_raw.n → ℝ) (z : Fin N₀),
      (∃ v ∈ suppRaw z, w v = 0) → σ_inv w z = 0 := by
    intro w z ⟨v, hv_supp, hwv⟩
    by_cases hz : z.val < n_cut
    · simp only [suppRaw, hz, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hv_supp
      simp only [σ_inv, hz, ↓reduceDIte]
      set ab := E_cut[z.val]'hz
      rcases hv_supp with rfl | rfl
      · have hPle : P_le w ab.1 = P_lt w ab.1 := by dsimp [P_le]; rw [hwv, zero_mul, add_zero]
        have hle : min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2) ≤ 0 := by
          linarith [min_le_left (P_le w ab.1) (Q_le w ab.2),
            le_max_left (P_lt w ab.1) (Q_lt w ab.2)]
        rw [max_eq_left hle, mul_zero]
      · have hQle : Q_le w ab.2 = Q_lt w ab.2 := by dsimp [Q_le]; rw [hwv, zero_mul, add_zero]
        have hle : min (P_le w ab.1) (Q_le w ab.2) - max (P_lt w ab.1) (Q_lt w ab.2) ≤ 0 := by
          linarith [min_le_right (P_le w ab.1) (Q_le w ab.2),
            le_max_right (P_lt w ab.1) (Q_lt w ab.2)]
        rw [max_eq_left hle, mul_zero]
    · simp only [suppRaw, hz, ↓reduceDIte, Finset.mem_singleton] at hv_supp
      simp only [σ_inv, hz, ↓reduceDIte]
      set b := V_orig[z.val - n_cut]'(hOrigBound z hz)
      subst hv_supp
      have hQle : Q_le w b = Q_lt w b := by dsimp [Q_le]; rw [hwv, zero_mul, add_zero]
      have hle : Q_le w b - max (Q_lt w b) (S_neg w) ≤ 0 := by
        linarith [le_max_left (Q_lt w b) (S_neg w)]
      rw [max_eq_left hle, mul_zero]

  have hSigma_cut_mass : ∀ (w : Fin K_raw.n → ℝ) (a b : Fin K_raw.n) (z : Fin N₀),
      kstCutIdx K_raw u₀ c (a, b) = some z →
      σ_inv w z * (p_fn a * q_fn b / (p_fn a + q_fn b)) =
        max 0 (min (P_le w a) (Q_le w b) - max (P_lt w a) (Q_lt w b)) := by
    intro w a b z h
    rcases (hCutIdx_iff (a, b) z).mp h with ⟨hz, hget⟩
    have hm := (hMem_Ecut (a, b)).mp (hget ▸ List.getElem_mem hz)
    have hp : 0 < p_fn a := by dsimp [p_fn]; linarith [hm.1]
    have hq : 0 < q_fn b := by dsimp [q_fn]; linarith [hm.2.1]
    simp only [σ_inv, hz, ↓reduceDIte, hget]
    field_simp [ne_of_gt hp, ne_of_gt hq, show p_fn a + q_fn b ≠ 0 by linarith]

  have hSigma_orig_mass : ∀ (w : Fin K_raw.n → ℝ) (b : Fin K_raw.n) (z : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some z →
      σ_inv w z * q_fn b = max 0 (Q_le w b - max (Q_lt w b) (S_neg w)) := by
    intro w b z h
    rcases (hOrigIdx_iff b z).mp h with ⟨hnc, hget⟩
    have hub : c < u₀ b := (hMem_Vorig b).mp (hget ▸ List.getElem_mem (hOrigBound z hnc))
    have hq : 0 < q_fn b := by dsimp [q_fn]; linarith
    simp only [σ_inv, hnc, ↓reduceDIte, hget]
    field_simp [ne_of_gt hq]

  let clamp (u v t : ℝ) : ℝ := min v (max u t)

  have hClamp_diff : ∀ {u v x₀ x₁ : ℝ}, u ≤ v → x₀ ≤ x₁ →
      max (0 : ℝ) (min v x₁ - max u x₀) = clamp u v x₁ - clamp u v x₀ := by
    intro u v x₀ x₁ huv hx
    dsimp [clamp]
    rcases le_total u x₀ with hu0 | hu0 <;>
    rcases le_total u x₁ with hu1 | hu1 <;>
    rcases le_total v x₀ with hv0 | hv0 <;>
    rcases le_total v x₁ with hv1 | hv1 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, *] <;>
    try (first | (rw [max_eq_left (by linarith)]; try linarith) | (rw [max_eq_right (by linarith)]; try linarith))

  have hClamp_lo : ∀ {u v x₀ : ℝ}, u ≤ v → x₀ ≤ u → clamp u v x₀ = u := by
    intro u v x₀ huv hx
    dsimp [clamp]
    rw [max_eq_left hx, min_eq_right huv]

  have hClamp_hi : ∀ {u v x₁ : ℝ}, u ≤ v → v ≤ x₁ → clamp u v x₁ = v := by
    intro u v x₁ huv hx
    dsimp [clamp]
    rw [max_eq_right (le_trans huv hx), min_eq_left hx]

  have hClamp_orig : ∀ {u v s_lo s_hi : ℝ}, u ≤ v → v ≤ s_hi → s_lo ≤ s_hi →
      max (0 : ℝ) (v - max u s_lo) = clamp u v s_hi - clamp u v s_lo := by
    intro u v s_lo s_hi huv hvhi hslo
    have hv_eq : v = min v s_hi := (min_eq_left hvhi).symm
    conv_lhs => rw [hv_eq]
    exact hClamp_diff huv hslo

  have hSum_filt_eq : ∀ (P : Fin K_raw.n → Prop) [DecidablePred P]
      (f : Fin K_raw.n → ℝ) (X : Finset (Fin K_raw.n)),
      (∀ x ∈ X, P x) → (∀ x, P x → x ∉ X → f x = 0) →
      ∑ x ∈ Finset.univ.filter P, f x = ∑ x ∈ X, f x := by
    intro P _ f X hX hZero
    refine (Finset.sum_subset (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hX x hx⟩) ?_).symm
    intro x hx hnot
    exact hZero x (Finset.mem_filter.mp hx).2 hnot

  have hSum4 : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ : α} (f : α → ℝ),
      List.Pairwise (· ≠ ·) [x₀, x₁, x₂, x₃] →
      ∑ x ∈ ({x₀, x₁, x₂, x₃} : Finset α), f x = f x₀ + f x₁ + f x₂ + f x₃ := by
    intro α _ x₀ x₁ x₂ x₃ f hpw
    simp [List.pairwise_cons] at hpw
    rcases hpw with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
    simp [Finset.sum_insert, h01, h02, h03, h12, h13, h23]
    ring

  have hSum6 : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ x₄ x₅ : α} (f : α → ℝ),
      List.Pairwise (· ≠ ·) [x₀, x₁, x₂, x₃, x₄, x₅] →
      ∑ x ∈ ({x₀, x₁, x₂, x₃, x₄, x₅} : Finset α), f x =
        f x₀ + f x₁ + f x₂ + f x₃ + f x₄ + f x₅ := by
    intro α _ x₀ x₁ x₂ x₃ x₄ x₅ f hpw
    simp [List.pairwise_cons] at hpw
    rcases hpw with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
      ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    simp [Finset.sum_insert, h01, h02, h03, h04, h05, h12, h13, h14, h15,
      h23, h24, h25, h34, h35, h45]
    ring

  have hCutCoord : ∀ (z_vec : Fin N₀ → ℝ) (a b : Fin K_raw.n) (z : Fin N₀),
      kstCutIdx K_raw u₀ c (a, b) = some z →
      let m := z_vec z * (p_fn a * q_fn b / (p_fn a + q_fn b))
      ∀ v : Fin K_raw.n,
        z_vec z * kstVertCarrier K_raw u₀ c z v =
          (if v = a then m / p_fn a else 0) + (if v = b then m / q_fn b else 0) := by
    intro z_vec a b z hz m v
    rcases (hCutIdx_iff (a, b) z).mp hz with ⟨hz_lt, hget⟩
    have hm_mem := (hMem_Ecut (a, b)).mp (hget ▸ List.getElem_mem hz_lt)
    have hp : p_fn a ≠ 0 := by dsimp [p_fn]; linarith [hm_mem.1]
    have hq : q_fn b ≠ 0 := by dsimp [q_fn]; linarith [hm_mem.2.1]
    have hpq : p_fn a + q_fn b ≠ 0 := by dsimp [p_fn, q_fn]; linarith [hm_mem.1, hm_mem.2.1]
    have hba : u₀ b - u₀ a = p_fn a + q_fn b := by dsimp [p_fn, q_fn]; ring
    rw [hVertCarr_cut a b z hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add]
    change z_vec z * (((q_fn b) / (u₀ b - u₀ a)) * (if v = a then 1 else 0)) +
        z_vec z * (((p_fn a) / (u₀ b - u₀ a)) * (if v = b then 1 else 0)) = _
    rw [hba]
    dsimp [m]
    by_cases hva : v = a <;> by_cases hvb : v = b <;> simp [hva, hvb] <;>
      field_simp [hp, hq, hpq] <;> ring

  have hOrigCoord : ∀ (z_vec : Fin N₀ → ℝ) (b : Fin K_raw.n) (z : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some z →
      let n_val := z_vec z * q_fn b
      ∀ v : Fin K_raw.n,
        z_vec z * kstVertCarrier K_raw u₀ c z v =
          if v = b then n_val / q_fn b else 0 := by
    intro z_vec b z hz n_val v
    rcases (hOrigIdx_iff b z).mp hz with ⟨hnc, hget⟩
    have hub : c < u₀ b := (hMem_Vorig b).mp (hget ▸ List.getElem_mem (hOrigBound z hnc))
    have hq : q_fn b ≠ 0 := by dsimp [q_fn]; linarith
    rw [hVertCarr_orig b z hz]
    simp only [Pi.single_apply]
    dsimp [n_val]
    by_cases hvb : v = b <;> simp [hvb]
    field_simp [hq]

  have hLocal_supp : ∀ t ∈ K_raw.tets, ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t →
      (∃ a ∈ filtA t, ∃ b ∈ filtBp t, kstCutIdx K_raw u₀ c (a, b) = some z) ∨
      (∃ b ∈ filtBp t, kstOrigIdx K_raw u₀ c b = some z) := by
    intro t ht z hsub
    rcases hFiltAB t ht with ⟨hAm, hBm, _, _, _, _⟩
    by_cases hz : z.val < n_cut
    · left
      set ab := E_cut[z.val]'hz
      rcases (hMem_Ecut ab).mp (List.getElem_mem hz) with ⟨hua, hub, _⟩
      simp only [suppRaw, hz, ↓reduceDIte] at hsub
      have ha_s : ab.1 ∈ zhTetFinset t := hsub (Finset.mem_insert_self _ _)
      have hb_s : ab.2 ∈ zhTetFinset t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact ⟨ab.1, (hAm ab.1).mpr ⟨ha_s, hua⟩, ab.2, (hBm ab.2).mpr ⟨hb_s, hub⟩,
        (hCutIdx_iff ab z).mpr ⟨hz, rfl⟩⟩
    · right
      set b := V_orig[z.val - n_cut]'(hOrigBound z hz)
      have hub : c < u₀ b := (hMem_Vorig b).mp (List.getElem_mem (hOrigBound z hz))
      simp only [suppRaw, hz, ↓reduceDIte, Finset.singleton_subset_iff] at hsub
      exact ⟨b, (hBm b).mpr ⟨hsub, hub⟩, (hOrigIdx_iff b z).mpr ⟨hz, rfl⟩⟩

  have hLcarr_on_S : ∀ (s : Finset (Fin K_raw.n)) (S_loc : Finset (Fin N₀)) (z_vec : Fin N₀ → ℝ),
      (∀ z : Fin N₀, suppRaw z ⊆ s → z ∈ S_loc) →
      (∀ z : Fin N₀, ¬ (suppRaw z ⊆ s) → z_vec z = 0) →
      ∀ v : Fin K_raw.n,
        L_carr z_vec v = ∑ z ∈ S_loc, z_vec z * kstVertCarrier K_raw u₀ c z v := by
    intro s S_loc z_vec hS_loc hz_out v
    rw [hLcarr_apply]
    refine (Fintype.sum_subset ?_).symm
    intro z hne
    apply hS_loc z
    by_contra hnot
    exact hne (by rw [hz_out z hnot, zero_mul])

  have hSigma_supp_s : ∀ (s : Finset (Fin K_raw.n)) (w : Fin K_raw.n → ℝ),
      w ∈ zhSimplexCarrier K_raw.n s →
      ∀ z : Fin N₀, ¬ (suppRaw z ⊆ s) → σ_inv w z = 0 := by
    intro s w hw z hnot
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨v, hv_in, hv_not⟩
    exact hSigma_zero_of_vert_zero w z ⟨v, hv_in, hw.2.2 v hv_not⟩

  have hZvec_supp_s : ∀ t ∈ K_raw.tets, ∀ τ ∈ kstEmitTets K_raw u₀ c t,
      ∀ z_vec ∈ zhSimplexCarrier N₀ (zhTetFinset τ),
      ∀ z : Fin N₀, ¬ (suppRaw z ⊆ zhTetFinset t) → z_vec z = 0 := by
    intro t ht τ hτ z_vec hz_vec z hnot
    apply hz_vec.2.2 z
    intro hzin
    apply hnot
    intro v hv
    rw [← ((hEmitProps t ht).2 τ hτ).2]
    exact Finset.mem_biUnion.mpr ⟨z, hzin, hv⟩

  have hMkSimp : ∀ (s : Finset (Fin K_raw.n)) (S_loc f : Finset (Fin N₀)) (w : Fin K_raw.n → ℝ),
      w ∈ zhSimplexCarrier K_raw.n s →
      L_carr (σ_inv w) = w →
      (∀ z : Fin N₀, suppRaw z ⊆ s → z ∈ S_loc) →
      (∀ z ∈ S_loc, z ∉ f → σ_inv w z = 0) →
      σ_inv w ∈ zhSimplexCarrier N₀ f := by
    intro s S_loc f w hw hLw hS_loc hVanish
    refine ⟨fun z => hSigma_nonneg w z, ?_, ?_⟩
    · rw [← hLcarr_sum, hLw, hw.2.1]
    · intro z hzf
      by_cases hsub : suppRaw z ⊆ s
      · exact hVanish z (hS_loc z hsub) hzf
      · exact hSigma_supp_s s w hw z hsub

  have hEq_of_same_on_S : ∀ (s : Finset (Fin K_raw.n)) (S_loc : Finset (Fin N₀))
      (z₁ z₂ : Fin N₀ → ℝ),
      (∀ z : Fin N₀, suppRaw z ⊆ s → z ∈ S_loc) →
      (∀ z : Fin N₀, ¬ (suppRaw z ⊆ s) → z₁ z = 0) →
      (∀ z : Fin N₀, ¬ (suppRaw z ⊆ s) → z₂ z = 0) →
      (∀ z ∈ S_loc, z₁ z = z₂ z) →
      z₁ = z₂ := by
    intro s S_loc z₁ z₂ hS_loc h1 h2 hEq
    ext z
    by_cases hsub : suppRaw z ⊆ s
    · exact hEq z (hS_loc z hsub)
    · rw [h1 z hsub, h2 z hsub]

  have hCutEq_of_mass : ∀ (a b : Fin K_raw.n) (z : Fin N₀) (z₁ z₂ : Fin N₀ → ℝ),
      kstCutIdx K_raw u₀ c (a, b) = some z →
      z₁ z * (p_fn a * q_fn b / (p_fn a + q_fn b)) =
        z₂ z * (p_fn a * q_fn b / (p_fn a + q_fn b)) →
      z₁ z = z₂ z := by
    intro a b z z₁ z₂ hz hEq
    rcases (hCutIdx_iff (a, b) z).mp hz with ⟨hz_lt, hget⟩
    have hm := (hMem_Ecut (a, b)).mp (hget ▸ List.getElem_mem hz_lt)
    have hp : 0 < p_fn a := by dsimp [p_fn]; linarith [hm.1]
    have hq : 0 < q_fn b := by dsimp [q_fn]; linarith [hm.2.1]
    have hfac : p_fn a * q_fn b / (p_fn a + q_fn b) ≠ 0 :=
      ne_of_gt (div_pos (mul_pos hp hq) (by linarith))
    exact mul_right_cancel₀ hfac hEq

  have hOrigEq_of_mass : ∀ (b : Fin K_raw.n) (z : Fin N₀) (z₁ z₂ : Fin N₀ → ℝ),
      kstOrigIdx K_raw u₀ c b = some z →
      z₁ z * q_fn b = z₂ z * q_fn b →
      z₁ z = z₂ z := by
    intro b z z₁ z₂ hz hEq
    rcases (hOrigIdx_iff b z).mp hz with ⟨hnc, hget⟩
    have hub : c < u₀ b := (hMem_Vorig b).mp (hget ▸ List.getElem_mem (hOrigBound z hnc))
    have hq : q_fn b ≠ 0 := by dsimp [q_fn]; linarith
    exact mul_right_cancel₀ hq hEq

  have hLcarr_simp_on_t : ∀ t ∈ K_raw.tets, ∀ τ ∈ kstEmitTets K_raw u₀ c t,
      ∀ z_vec ∈ zhSimplexCarrier N₀ (zhTetFinset τ),
      L_carr z_vec ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) ∧ c ≤ u_PL (L_carr z_vec) := by
    intro t ht τ hτ_em z_vec ⟨hz_nn, hz_sum, hz_supp⟩
    have hBi := ((hEmitProps t ht).2 τ hτ_em).2
    refine ⟨⟨?_, ?_, ?_⟩,
      (hLcarr_forward z_vec ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ_em⟩, hz_nn, hz_sum, hz_supp⟩).2⟩
    · intro v
      rw [hLcarr_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hz_nn z) ((hVertCarr_props z).1 v)
    · rw [hLcarr_sum, hz_sum]
    · intro v hv_not
      rw [hLcarr_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz_in : z ∈ zhTetFinset τ
      · have hv_not_z : v ∉ suppRaw z := fun hvz =>
          hv_not (hBi ▸ Finset.mem_biUnion.mpr ⟨z, hz_in, hvz⟩)
        rw [(hVertCarr_props z).2.2.1 v hv_not_z, mul_zero]
      · rw [hz_supp z hz_in, zero_mul]

  have hPerTet : ∀ t ∈ K_raw.tets,
      (∀ τ ∈ kstEmitTets K_raw u₀ c t,
        ∀ z_vec ∈ zhSimplexCarrier N₀ (zhTetFinset τ), σ_inv (L_carr z_vec) = z_vec) ∧
      (∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), c ≤ u_PL w →
        L_carr (σ_inv w) = w ∧
        ∃ τ ∈ kstEmitTets K_raw u₀ c t, σ_inv w ∈ zhSimplexCarrier N₀ (zhTetFinset τ)) := by
    intro t ht
    rcases hFiltAB t ht with ⟨hAm, hBm, _, _, hUnion, _⟩
    rcases hSplitAB t ht with
      ⟨hB, ⟨a₀, a₁, a₂, a₃, hA, _⟩, hEm⟩ |
      ⟨hA, ⟨b₀, b₁, b₂, b₃, hB, hb01, hb12, hb23⟩, z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEm⟩ |
      ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12, e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, hzb, hEm⟩ |
      ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01, B₀, B₁, B₂, T₀, T₁, T₂, posPar,
        hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hEm⟩
    · 
      refine ⟨(fun τ hτ => by rw [hEm] at hτ; cases hτ), ?_⟩
      intro w hw hcw
      exfalso
      have hSpos_zero : S_pos w = 0 := by
        dsimp [S_pos]
        rw [hSum_filt_eq (fun v : Fin K_raw.n => c < u₀ v) _ ∅ (by simp) ?_]; simp
        intro v hv_pos _
        have hv_not : v ∉ zhTetFinset t := fun hvs => by
          have : v ∈ filtBp t := (hBm v).mpr ⟨hvs, hv_pos⟩
          rw [hB] at this; cases this
        rw [hw.2.2 v hv_not, zero_mul]
      have hSneg_le : S_neg w ≤ 0 := by
        have hd := hLevel_diff w hw.2.1
        linarith
      have hex_pos : ∃ v ∈ zhTetFinset t, 0 < w v := by
        by_contra hall
        have hzero : ∀ v ∈ (Finset.univ : Finset (Fin K_raw.n)), w v = 0 := by
          intro v _
          by_cases hvs : v ∈ zhTetFinset t
          · exact le_antisymm (le_of_not_gt fun hp => hall ⟨v, hvs, hp⟩) (hw.1 v)
          · exact hw.2.2 v hvs
        have := Finset.sum_eq_zero hzero
        linarith [hw.2.1]
      rcases hex_pos with ⟨v_star, hv_s, hv_pos⟩
      have hv_lt : u₀ v_star < c := by
        rcases lt_or_gt_of_ne (hc_reg v_star) with hlt | hgt
        · exact hlt
        · exfalso
          have : v_star ∈ filtBp t := (hBm v_star).mpr ⟨hv_s, hgt⟩
          rw [hB] at this; cases this
      have hp_pos : 0 < p_fn v_star := by dsimp [p_fn]; linarith
      have hterm_pos : 0 < w v_star * p_fn v_star := mul_pos hv_pos hp_pos
      have hterm_le : w v_star * p_fn v_star ≤ S_neg w := by
        dsimp [S_neg]
        have hmem_filt : v_star ∈ Finset.univ.filter (fun u : Fin K_raw.n => u₀ u < c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v_star, hv_lt⟩
        refine Finset.single_le_sum (f := fun u : Fin K_raw.n => w u * p_fn u) (fun u hu => ?_) hmem_filt
        have hu_lt := (Finset.mem_filter.mp hu).2
        exact mul_nonneg (hw.1 u) (by dsimp [p_fn]; linarith)
      linarith

    · 
      have hs_eq : zhTetFinset t = {b₀, b₁, b₂, b₃} := by
        rw [← hUnion, hA, hB]; simp
      have hb0_gt : c < u₀ b₀ := ((hBm b₀).mp (by rw [hB]; simp)).2
      have hb1_gt : c < u₀ b₁ := ((hBm b₁).mp (by rw [hB]; simp)).2
      have hb2_gt : c < u₀ b₂ := ((hBm b₂).mp (by rw [hB]; simp)).2
      have hb3_gt : c < u₀ b₃ := ((hBm b₃).mp (by rw [hB]; simp)).2
      obtain ⟨O₀, hO₀⟩ := hOrigExRaw b₀ hb0_gt
      obtain ⟨O₁, hO₁⟩ := hOrigExRaw b₁ hb1_gt
      obtain ⟨O₂, hO₂⟩ := hOrigExRaw b₂ hb2_gt
      obtain ⟨O₃, hO₃⟩ := hOrigExRaw b₃ hb3_gt
      have hsO₀ := hSupp_orig b₀ O₀ hO₀
      have hsO₁ := hSupp_orig b₁ O₁ hO₁
      have hsO₂ := hSupp_orig b₂ O₂ hO₂
      have hsO₃ := hSupp_orig b₃ O₃ hO₃
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hb03 : b₀ < b₃ := lt_trans hb02 hb23
      have hb13 : b₁ < b₃ := lt_trans hb12 hb23
      have hPW_O : List.Pairwise (· ≠ ·) [O₀, O₁, O₂, O₃] := by
        simp [List.pairwise_cons]
        exact ⟨⟨fun h => ne_of_lt hb01 (Finset.singleton_injective (hsO₀.symm.trans ((congrArg suppRaw h).trans hsO₁))),
            fun h => ne_of_lt hb02 (Finset.singleton_injective (hsO₀.symm.trans ((congrArg suppRaw h).trans hsO₂))),
            fun h => ne_of_lt hb03 (Finset.singleton_injective (hsO₀.symm.trans ((congrArg suppRaw h).trans hsO₃)))⟩,
          ⟨fun h => ne_of_lt hb12 (Finset.singleton_injective (hsO₁.symm.trans ((congrArg suppRaw h).trans hsO₂))),
            fun h => ne_of_lt hb13 (Finset.singleton_injective (hsO₁.symm.trans ((congrArg suppRaw h).trans hsO₃)))⟩,
          fun h => ne_of_lt hb23 (Finset.singleton_injective (hsO₂.symm.trans ((congrArg suppRaw h).trans hsO₃)))⟩
      let S_loc : Finset (Fin N₀) := {O₀, O₁, O₂, O₃}
      have hInS : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ S_loc := by
        intro z hsub
        rcases hLocal_supp t ht z hsub with ⟨a, ha, _⟩ | ⟨b, hb_in, hbz⟩
        · rw [hA] at ha; cases ha
        · rw [hB] at hb_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in
          dsimp [S_loc]
          rcases hb_in with rfl | rfl | rfl | rfl
          · have := Option.some.inj (hO₀.symm.trans hbz); subst this; simp
          · have := Option.some.inj (hO₁.symm.trans hbz); subst this; simp
          · have := Option.some.inj (hO₂.symm.trans hbz); subst this; simp
          · have := Option.some.inj (hO₃.symm.trans hbz); subst this; simp
      have hTetEqS : zhTetFinset (z₀, z₁, z₂, z₃) = S_loc := by
        ext z
        constructor
        · intro hz_in
          apply hInS z
          intro v hv
          rw [← ((hEmitProps t ht).2 (z₀, z₁, z₂, z₃) (by rw [hEm]; simp)).2]
          exact Finset.mem_biUnion.mpr ⟨z, hz_in, hv⟩
        · intro hz_S
          dsimp [S_loc] at hz_S
          have hmem_t : ∀ (b : Fin K_raw.n) (O : Fin N₀),
              b ∈ zhTetFinset t → kstOrigIdx K_raw u₀ c b = some O →
              O ∈ zhTetFinset (z₀, z₁, z₂, z₃) := by
            intro b O hbs hbO
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hbs ⊢
            rcases hbs with rfl | rfl | rfl | rfl
            · left; exact Option.some.inj (hbO.symm.trans hz₀)
            · right; left; exact Option.some.inj (hbO.symm.trans hz₁)
            · right; right; left; exact Option.some.inj (hbO.symm.trans hz₂)
            · right; right; right; exact Option.some.inj (hbO.symm.trans hz₃)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_S
          rcases hz_S with h | h | h | h
          · rw [h]; exact hmem_t b₀ O₀ (by rw [hs_eq]; simp) hO₀
          · rw [h]; exact hmem_t b₁ O₁ (by rw [hs_eq]; simp) hO₁
          · rw [h]; exact hmem_t b₂ O₂ (by rw [hs_eq]; simp) hO₂
          · rw [h]; exact hmem_t b₃ O₃ (by rw [hs_eq]; simp) hO₃
      have hEval_L : ∀ z_vec : Fin N₀ → ℝ,
          (∀ z : Fin N₀, ¬ (suppRaw z ⊆ zhTetFinset t) → z_vec z = 0) →
          L_carr z_vec b₀ = z_vec O₀ ∧
          L_carr z_vec b₁ = z_vec O₁ ∧
          L_carr z_vec b₂ = z_vec O₂ ∧
          L_carr z_vec b₃ = z_vec O₃ ∧
          (∀ v : Fin K_raw.n, v ∉ zhTetFinset t → L_carr z_vec v = 0) := by
        intro z_vec hz_out
        have hexp : ∀ v : Fin K_raw.n, L_carr z_vec v =
            (if v = b₀ then (z_vec O₀ * q_fn b₀) / q_fn b₀ else 0) +
            (if v = b₁ then (z_vec O₁ * q_fn b₁) / q_fn b₁ else 0) +
            (if v = b₂ then (z_vec O₂ * q_fn b₂) / q_fn b₂ else 0) +
            (if v = b₃ then (z_vec O₃ * q_fn b₃) / q_fn b₃ else 0) := by
          intro v
          rw [hLcarr_on_S (zhTetFinset t) S_loc z_vec hInS hz_out v,
            hSum4 _ hPW_O,
            hOrigCoord z_vec b₀ O₀ hO₀ v, hOrigCoord z_vec b₁ O₁ hO₁ v,
            hOrigCoord z_vec b₂ O₂ hO₂ v, hOrigCoord z_vec b₃ O₃ hO₃ v]
        have hq0 : q_fn b₀ ≠ 0 := by dsimp [q_fn]; linarith
        have hq1 : q_fn b₁ ≠ 0 := by dsimp [q_fn]; linarith
        have hq2 : q_fn b₂ ≠ 0 := by dsimp [q_fn]; linarith
        have hq3 : q_fn b₃ ≠ 0 := by dsimp [q_fn]; linarith
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hexp b₀]; simp [ne_of_lt hb01, ne_of_lt hb02, ne_of_lt hb03, mul_div_cancel_right₀ _ hq0]
        · rw [hexp b₁]; simp [ne_of_gt hb01, ne_of_lt hb12, ne_of_lt hb13, mul_div_cancel_right₀ _ hq1]
        · rw [hexp b₂]; simp [ne_of_gt hb02, ne_of_gt hb12, ne_of_lt hb23, mul_div_cancel_right₀ _ hq2]
        · rw [hexp b₃]; simp [ne_of_gt hb03, ne_of_gt hb13, ne_of_gt hb23, mul_div_cancel_right₀ _ hq3]
        · intro v hv
          rw [hs_eq] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [hexp v]; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hSigma_O : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
          σ_inv w O₀ = w b₀ ∧ σ_inv w O₁ = w b₁ ∧ σ_inv w O₂ = w b₂ ∧ σ_inv w O₃ = w b₃ := by
        intro w hw
        have hSneg_zero : S_neg w = 0 := by
          dsimp [S_neg]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u₀ u < c) _ ∅ (by simp) ?_]; simp
          intro u hu_lt _
          have hu_not : u ∉ zhTetFinset t := fun hus => by
            have : u ∈ filtA t := (hAm u).mpr ⟨hus, hu_lt⟩
            rw [hA] at this; cases this
          rw [hw.2.2 u hu_not, zero_mul]
        have hOne : ∀ (b : Fin K_raw.n) (O : Fin N₀),
            c < u₀ b → kstOrigIdx K_raw u₀ c b = some O → σ_inv w O = w b := by
          intro b O hub hbO
          have hq : 0 < q_fn b := by dsimp [q_fn]; linarith
          have hQlt_nn : 0 ≤ Q_lt w b := by
            dsimp [Q_lt]
            refine Finset.sum_nonneg fun v hv => ?_
            have hv_gt := (Finset.mem_filter.mp hv).2.2
            exact mul_nonneg (hw.1 v) (by dsimp [q_fn]; linarith)
          have hmass := hSigma_orig_mass w b O hbO
          rw [hSneg_zero, max_eq_left hQlt_nn] at hmass
          dsimp [Q_le] at hmass
          rw [add_sub_cancel_left, max_eq_right (mul_nonneg (hw.1 b) (le_of_lt hq))] at hmass
          exact mul_right_cancel₀ (ne_of_gt hq) hmass
        exact ⟨hOne b₀ O₀ hb0_gt hO₀, hOne b₁ O₁ hb1_gt hO₁,
          hOne b₂ O₂ hb2_gt hO₂, hOne b₃ O₃ hb3_gt hO₃⟩
      have hRight04 : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t),
          L_carr (σ_inv w) = w := by
        intro w hw
        rcases hSigma_O w hw with ⟨h0, h1, h2, h3⟩
        rcases hEval_L (σ_inv w) (hSigma_supp_s (zhTetFinset t) w hw) with
          ⟨e0, e1, e2, e3, eout⟩
        ext v
        by_cases hvs : v ∈ zhTetFinset t
        · rw [hs_eq] at hvs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
          rcases hvs with rfl | rfl | rfl | rfl <;> linarith
        · rw [eout v hvs, hw.2.2 v hvs]
      refine ⟨?_, ?_⟩
      · intro τ hτ z_vec hz_vec
        rw [hEm, List.mem_singleton] at hτ; subst hτ
        have hw_mem : L_carr z_vec ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) := by
          
          rcases hEval_L z_vec (hZvec_supp_s t ht _ (by rw [hEm]; simp) z_vec hz_vec) with
            ⟨e0, e1, e2, e3, eout⟩
          refine ⟨?_, ?_, eout⟩
          · intro v
            by_cases hvs : v ∈ zhTetFinset t
            · rw [hs_eq] at hvs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
              rcases hvs with rfl | rfl | rfl | rfl
              · rw [e0]; exact hz_vec.1 O₀
              · rw [e1]; exact hz_vec.1 O₁
              · rw [e2]; exact hz_vec.1 O₂
              · rw [e3]; exact hz_vec.1 O₃
            · rw [eout v hvs]
          · rw [hLcarr_sum, hz_vec.2.1]
        rcases hSigma_O (L_carr z_vec) hw_mem with ⟨s0, s1, s2, s3⟩
        rcases hEval_L z_vec (hZvec_supp_s t ht _ (by rw [hEm]; simp) z_vec hz_vec) with
          ⟨e0, e1, e2, e3, _⟩
        refine hEq_of_same_on_S (zhTetFinset t) S_loc (σ_inv (L_carr z_vec)) z_vec
          hInS (hSigma_supp_s _ _ hw_mem)
          (hZvec_supp_s t ht _ (by rw [hEm]; simp) z_vec hz_vec) ?_
        intro z hzS
        dsimp [S_loc] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with h | h | h | h <;> rw [h] <;> linarith
      · intro w hw _
        have hLw := hRight04 w hw
        refine ⟨hLw, (z₀, z₁, z₂, z₃), by rw [hEm]; simp, ?_⟩
        rw [hTetEqS]
        exact hMkSimp (zhTetFinset t) S_loc S_loc w hw hLw hInS (fun _ h hnot => (hnot h).elim)

    · 
      have hs_eq : zhTetFinset t = {a₀, a₁, a₂, b} := by
        rw [← hUnion, hA, hB]; ext v; simp; try tauto
      have ha0_lt : u₀ a₀ < c := ((hAm a₀).mp (by rw [hA]; simp)).2
      have ha1_lt : u₀ a₁ < c := ((hAm a₁).mp (by rw [hA]; simp)).2
      have ha2_lt : u₀ a₂ < c := ((hAm a₂).mp (by rw [hA]; simp)).2
      have hb_gt : c < u₀ b := ((hBm b).mp (by rw [hB]; simp)).2
      have ha0b : a₀ ≠ b := fun h => by rw [h] at ha0_lt; linarith
      have ha1b : a₁ ≠ b := fun h => by rw [h] at ha1_lt; linarith
      have ha2b : a₂ ≠ b := fun h => by rw [h] at ha2_lt; linarith
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have hs_e0 := hSupp_cut (a₀, b) e₀ he₀
      have hs_e1 := hSupp_cut (a₁, b) e₁ he₁
      have hs_e2 := hSupp_cut (a₂, b) e₂ he₂
      have hs_zb := hSupp_orig b zb hzb
      have hPW_S : List.Pairwise (· ≠ ·) [e₀, e₁, e₂, zb] := by
        simp [List.pairwise_cons]
        exact ⟨⟨fun h => hPairSetNe (ne_of_lt ha01) ha0b (hs_e0.symm.trans ((congrArg suppRaw h).trans hs_e1)),
            fun h => hPairSetNe (ne_of_lt ha02) ha0b (hs_e0.symm.trans ((congrArg suppRaw h).trans hs_e2)),
            fun h => hPairSingNe ha0b (hs_e0.symm.trans ((congrArg suppRaw h).trans hs_zb))⟩,
          ⟨fun h => hPairSetNe (ne_of_lt ha12) ha1b (hs_e1.symm.trans ((congrArg suppRaw h).trans hs_e2)),
            fun h => hPairSingNe ha1b (hs_e1.symm.trans ((congrArg suppRaw h).trans hs_zb))⟩,
          fun h => hPairSingNe ha2b (hs_e2.symm.trans ((congrArg suppRaw h).trans hs_zb))⟩
      let S_loc : Finset (Fin N₀) := {e₀, e₁, e₂, zb}
      have hInS : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ S_loc := by
        intro z hsub
        dsimp [S_loc]
        rcases hLocal_supp t ht z hsub with ⟨a', ha', b', hb', hcz⟩ | ⟨b', hb', hoz⟩
        · rw [hA] at ha'; rw [hB] at hb'
          simp only [List.mem_singleton] at hb'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          subst hb'
          rcases ha' with rfl | rfl | rfl
          · have := Option.some.inj (he₀.symm.trans hcz); subst this; simp
          · have := Option.some.inj (he₁.symm.trans hcz); subst this; simp
          · have := Option.some.inj (he₂.symm.trans hcz); subst this; simp
        · rw [hB] at hb'; simp only [List.mem_singleton] at hb'
          subst hb'
          have := Option.some.inj (hzb.symm.trans hoz); subst this; simp
      let m0_of (z_vec : Fin N₀ → ℝ) := z_vec e₀ * (p_fn a₀ * q_fn b / (p_fn a₀ + q_fn b))
      let m1_of (z_vec : Fin N₀ → ℝ) := z_vec e₁ * (p_fn a₁ * q_fn b / (p_fn a₁ + q_fn b))
      let m2_of (z_vec : Fin N₀ → ℝ) := z_vec e₂ * (p_fn a₂ * q_fn b / (p_fn a₂ + q_fn b))
      let nb_of (z_vec : Fin N₀ → ℝ) := z_vec zb * q_fn b
      have hp0 : 0 < p_fn a₀ := by dsimp [p_fn]; linarith
      have hp1 : 0 < p_fn a₁ := by dsimp [p_fn]; linarith
      have hp2 : 0 < p_fn a₂ := by dsimp [p_fn]; linarith
      have hqb : 0 < q_fn b := by dsimp [q_fn]; linarith
      have hEval_L : ∀ z_vec : Fin N₀ → ℝ,
          (∀ z : Fin N₀, ¬ (suppRaw z ⊆ zhTetFinset t) → z_vec z = 0) →
          L_carr z_vec a₀ * p_fn a₀ = m0_of z_vec ∧
          L_carr z_vec a₁ * p_fn a₁ = m1_of z_vec ∧
          L_carr z_vec a₂ * p_fn a₂ = m2_of z_vec ∧
          L_carr z_vec b * q_fn b = m0_of z_vec + m1_of z_vec + m2_of z_vec + nb_of z_vec ∧
          (∀ v : Fin K_raw.n, v ∉ zhTetFinset t → L_carr z_vec v = 0) := by
        intro z_vec hz_out
        have hexp : ∀ v : Fin K_raw.n, L_carr z_vec v =
            ((if v = a₀ then m0_of z_vec / p_fn a₀ else 0) + (if v = b then m0_of z_vec / q_fn b else 0)) +
            ((if v = a₁ then m1_of z_vec / p_fn a₁ else 0) + (if v = b then m1_of z_vec / q_fn b else 0)) +
            ((if v = a₂ then m2_of z_vec / p_fn a₂ else 0) + (if v = b then m2_of z_vec / q_fn b else 0)) +
            (if v = b then nb_of z_vec / q_fn b else 0) := by
          intro v
          rw [hLcarr_on_S (zhTetFinset t) S_loc z_vec hInS hz_out v,
            hSum4 _ hPW_S,
            hCutCoord z_vec a₀ b e₀ he₀ v, hCutCoord z_vec a₁ b e₁ he₁ v,
            hCutCoord z_vec a₂ b e₂ he₂ v, hOrigCoord z_vec b zb hzb v]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hexp a₀]
          simp [ha0b, ne_of_lt ha01, ne_of_lt ha02, div_mul_cancel₀ _ (ne_of_gt hp0)]
        · rw [hexp a₁]
          simp [ha1b, ne_of_gt ha01, ne_of_lt ha12, div_mul_cancel₀ _ (ne_of_gt hp1)]
        · rw [hexp a₂]
          simp [ha2b, ne_of_gt ha02, ne_of_gt ha12, div_mul_cancel₀ _ (ne_of_gt hp2)]
        · rw [hexp b]
          simp [Ne.symm ha0b, Ne.symm ha1b, Ne.symm ha2b]
          field_simp [ne_of_gt hqb]
        · intro v hv
          rw [hs_eq] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [hexp v]; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hSigma31 : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), c ≤ u_PL w →
          m0_of (σ_inv w) = w a₀ * p_fn a₀ ∧
          m1_of (σ_inv w) = w a₁ * p_fn a₁ ∧
          m2_of (σ_inv w) = w a₂ * p_fn a₂ ∧
          nb_of (σ_inv w) = w b * q_fn b - (w a₀ * p_fn a₀ + w a₁ * p_fn a₁ + w a₂ * p_fn a₂) := by
        intro w hw hcw
        have hZeroA : ∀ u : Fin K_raw.n, u₀ u < c → u ∉ ({a₀, a₁, a₂} : Finset (Fin K_raw.n)) →
            w u * p_fn u = 0 := by
          intro u hu_lt hu_not
          have hu_not_s : u ∉ zhTetFinset t := fun hus => by
            have : u ∈ filtA t := (hAm u).mpr ⟨hus, hu_lt⟩
            rw [hA] at this
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            apply hu_not; simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
          rw [hw.2.2 u hu_not_s, zero_mul]
        have hZeroB : ∀ v : Fin K_raw.n, c < u₀ v → v ≠ b → w v * q_fn v = 0 := by
          intro v hv_gt hvb
          have hv_not_s : v ∉ zhTetFinset t := fun hvs => by
            have : v ∈ filtBp t := (hBm v).mpr ⟨hvs, hv_gt⟩
            rw [hB, List.mem_singleton] at this
            exact hvb this
          rw [hw.2.2 v hv_not_s, zero_mul]
        have hPlt0 : P_lt w a₀ = 0 := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a₀ ∧ u₀ u < c) _ ∅ (by simp) ?_]; simp
          intro u ⟨hu_lt0, hu_c⟩ _
          apply hZeroA u hu_c
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ne_of_lt hu_lt0, ne_of_lt (lt_trans hu_lt0 ha01), ne_of_lt (lt_trans hu_lt0 ha02)⟩
        have hPlt1 : P_lt w a₁ = w a₀ * p_fn a₀ := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a₁ ∧ u₀ u < c) _ {a₀}
            (by simp [ha01, ha0_lt]) ?_, Finset.sum_singleton]
          intro u ⟨hu_lt1, hu_c⟩ hu_not
          apply hZeroA u hu_c
          simp only [Finset.mem_singleton] at hu_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu_not, ne_of_lt hu_lt1, ne_of_lt (lt_trans hu_lt1 ha12)⟩
        have hPlt2 : P_lt w a₂ = w a₀ * p_fn a₀ + w a₁ * p_fn a₁ := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a₂ ∧ u₀ u < c) _ {a₀, a₁} ?_ ?_,
            Finset.sum_pair (ne_of_lt ha01)]
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨ha02, ha0_lt⟩
            · exact ⟨ha12, ha1_lt⟩
          · intro u ⟨hu_lt2, hu_c⟩ hu_not
            apply hZeroA u hu_c
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not ⊢
            exact ⟨hu_not.1, hu_not.2, ne_of_lt hu_lt2⟩
        have hSneg : S_neg w = w a₀ * p_fn a₀ + w a₁ * p_fn a₁ + w a₂ * p_fn a₂ := by
          dsimp [S_neg]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u₀ u < c) _ {a₀, a₁, a₂} ?_ hZeroA]
          · simp [Finset.sum_insert, ne_of_lt ha01, ne_of_lt ha02, ne_of_lt ha12]; ring
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        have hQltb : Q_lt w b = 0 := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b ∧ c < u₀ v) _ ∅ (by simp) ?_]; simp
          intro v ⟨hv_ltb, hv_c⟩ _
          exact hZeroB v hv_c (ne_of_lt hv_ltb)
        have hSpos : S_pos w = w b * q_fn b := by
          dsimp [S_pos]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => c < u₀ v) _ {b}
            (by simp [hb_gt]) ?_, Finset.sum_singleton]
          intro v hv_c hv_not
          exact hZeroB v hv_c (Finset.notMem_singleton.mp hv_not)
        have hwa0 : 0 ≤ w a₀ * p_fn a₀ := mul_nonneg (hw.1 a₀) (le_of_lt hp0)
        have hwa1 : 0 ≤ w a₁ * p_fn a₁ := mul_nonneg (hw.1 a₁) (le_of_lt hp1)
        have hwa2 : 0 ≤ w a₂ * p_fn a₂ := mul_nonneg (hw.1 a₂) (le_of_lt hp2)
        have hS_le : S_neg w ≤ S_pos w := by linarith [hLevel_diff w hw.2.1]
        have hQleb : Q_le w b = S_pos w := by dsimp [Q_le]; rw [hQltb, zero_add, hSpos]
        have hm0 : m0_of (σ_inv w) = w a₀ * p_fn a₀ := by
          dsimp [m0_of]
          rw [hSigma_cut_mass w a₀ b e₀ he₀, hQltb, hQleb, hPlt0]
          dsimp [P_le]; rw [hPlt0, zero_add]
          rw [min_eq_left (by linarith), max_eq_left (le_refl 0), sub_zero, max_eq_right hwa0]
        have hm1 : m1_of (σ_inv w) = w a₁ * p_fn a₁ := by
          dsimp [m1_of]
          rw [hSigma_cut_mass w a₁ b e₁ he₁, hQltb, hQleb]
          dsimp [P_le]; rw [hPlt1]
          rw [min_eq_left (by linarith), max_eq_left hwa0, add_sub_cancel_left, max_eq_right hwa1]
        have hm2 : m2_of (σ_inv w) = w a₂ * p_fn a₂ := by
          dsimp [m2_of]
          rw [hSigma_cut_mass w a₂ b e₂ he₂, hQltb, hQleb]
          dsimp [P_le]; rw [hPlt2]
          have hmin : min (w a₀ * p_fn a₀ + w a₁ * p_fn a₁ + w a₂ * p_fn a₂) (S_pos w) =
              w a₀ * p_fn a₀ + w a₁ * p_fn a₁ + w a₂ * p_fn a₂ := min_eq_left (by linarith)
          have hmax : max (w a₀ * p_fn a₀ + w a₁ * p_fn a₁) 0 =
              w a₀ * p_fn a₀ + w a₁ * p_fn a₁ := max_eq_left (by linarith)
          rw [hmin, hmax, add_sub_cancel_left, max_eq_right hwa2]
        have hnb : nb_of (σ_inv w) = w b * q_fn b - (w a₀ * p_fn a₀ + w a₁ * p_fn a₁ + w a₂ * p_fn a₂) := by
          dsimp [nb_of]
          rw [hSigma_orig_mass w b zb hzb, hQltb, hQleb]
          have hmax : max 0 (S_neg w) = S_neg w := max_eq_right (by linarith)
          rw [hmax, max_eq_right (by linarith), hSpos, hSneg]
        exact ⟨hm0, hm1, hm2, hnb⟩
      have hRight31 : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), c ≤ u_PL w →
          L_carr (σ_inv w) = w := by
        intro w hw hcw
        rcases hSigma31 w hw hcw with ⟨hm0, hm1, hm2, hnb⟩
        rcases hEval_L (σ_inv w) (hSigma_supp_s (zhTetFinset t) w hw) with
          ⟨e0, e1, e2, eb, eout⟩
        ext v
        by_cases hvs : v ∈ zhTetFinset t
        · rw [hs_eq] at hvs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
          rcases hvs with rfl | rfl | rfl | rfl
          · exact mul_right_cancel₀ (ne_of_gt hp0) (e0.trans hm0)
          · exact mul_right_cancel₀ (ne_of_gt hp1) (e1.trans hm1)
          · exact mul_right_cancel₀ (ne_of_gt hp2) (e2.trans hm2)
          · exact mul_right_cancel₀ (ne_of_gt hqb) (by linarith)
        · rw [eout v hvs, hw.2.2 v hvs]
      refine ⟨?_, ?_⟩
      · intro τ hτ z_vec hz_vec
        have hτ_copy := hτ
        rw [hEm, List.mem_singleton] at hτ; subst hτ
        rcases hLcarr_simp_on_t t ht _ hτ_copy z_vec hz_vec with ⟨hw_mem, hcw⟩
        rcases hSigma31 (L_carr z_vec) hw_mem hcw with ⟨sm0, sm1, sm2, snb⟩
        rcases hEval_L z_vec (hZvec_supp_s t ht _ hτ_copy z_vec hz_vec) with
          ⟨e0, e1, e2, eb, _⟩
        refine hEq_of_same_on_S (zhTetFinset t) S_loc (σ_inv (L_carr z_vec)) z_vec
          hInS (hSigma_supp_s _ _ hw_mem) (hZvec_supp_s t ht _ hτ_copy z_vec hz_vec) ?_
        intro z hzS
        dsimp [S_loc] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with h | h | h | h <;> rw [h]
        · exact hCutEq_of_mass a₀ b e₀ _ _ he₀ (sm0.trans e0)
        · exact hCutEq_of_mass a₁ b e₁ _ _ he₁ (sm1.trans e1)
        · exact hCutEq_of_mass a₂ b e₂ _ _ he₂ (sm2.trans e2)
        · exact hOrigEq_of_mass b zb _ _ hzb (by dsimp [nb_of] at snb eb ⊢; linarith)
      · intro w hw hcw
        have hLw := hRight31 w hw hcw
        refine ⟨hLw, kstOrientFix (e₀, e₁, e₂, zb) posPar, by rw [hEm]; simp, ?_⟩
        rw [hOrientFinset]
        exact hMkSimp (zhTetFinset t) S_loc S_loc w hw hLw hInS (fun _ h hnot => (hnot h).elim)

    · 
      have hs_eq : zhTetFinset t = {a, b₀, b₁, b₂} := by
        rw [← hUnion, hA, hB]; ext v; simp; tauto
      have ha_lt : u₀ a < c := ((hAm a).mp (by rw [hA]; simp)).2
      have hb0_gt : c < u₀ b₀ := ((hBm b₀).mp (by rw [hB]; simp)).2
      have hb1_gt : c < u₀ b₁ := ((hBm b₁).mp (by rw [hB]; simp)).2
      have hb2_gt : c < u₀ b₂ := ((hBm b₂).mp (by rw [hB]; simp)).2
      have hab0 : a ≠ b₀ := fun h => by rw [h] at ha_lt; linarith
      have hab1 : a ≠ b₁ := fun h => by rw [h] at ha_lt; linarith
      have hab2 : a ≠ b₂ := fun h => by rw [h] at ha_lt; linarith
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hsB₀ := hSupp_cut (a, b₀) B₀ hB₀
      have hsB₁ := hSupp_cut (a, b₁) B₁ hB₁
      have hsB₂ := hSupp_cut (a, b₂) B₂ hB₂
      have hsT₀ := hSupp_orig b₀ T₀ hT₀
      have hsT₁ := hSupp_orig b₁ T₁ hT₁
      have hsT₂ := hSupp_orig b₂ T₂ hT₂
      have hSuppPW : List.Pairwise (· ≠ ·)
          [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] := by
        rw [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        simp only [Finset.pair_comm a]
        simp [List.pairwise_cons]
        exact ⟨⟨hPairSetNe (ne_of_lt hb01) hab0.symm, hPairSetNe (ne_of_lt hb02) hab0.symm,
            hPairSingNe hab0.symm, hPairSingNe hab0.symm, hPairSingNe hab0.symm⟩,
          ⟨hPairSetNe (ne_of_lt hb12) hab1.symm, hPairSingNe hab1.symm,
            hPairSingNe hab1.symm, hPairSingNe hab1.symm⟩,
          ⟨hPairSingNe hab2.symm, hPairSingNe hab2.symm, hPairSingNe hab2.symm⟩,
          ⟨ne_of_lt hb01, ne_of_lt hb02⟩,
          ne_of_lt hb12⟩
      have hPW_S : List.Pairwise (· ≠ ·) [B₀, B₁, B₂, T₀, T₁, T₂] :=
        (hPrismCardNodup B₀ B₁ B₂ T₀ T₁ T₂ posPar hSuppPW).1
      have hPW_unpack := hPW_S
      simp [List.pairwise_cons] at hPW_unpack
      rcases hPW_unpack with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
        ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
      let S_loc : Finset (Fin N₀) := {B₀, B₁, B₂, T₀, T₁, T₂}
      have hInS : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ S_loc := by
        intro z hsub
        dsimp [S_loc]
        rcases hLocal_supp t ht z hsub with ⟨a', ha', b', hb', hcz⟩ | ⟨b', hb', hoz⟩
        · rw [hA, List.mem_singleton] at ha'; rw [hB] at hb'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
          subst ha'
          rcases hb' with rfl | rfl | rfl
          · have := Option.some.inj (hB₀.symm.trans hcz); subst this; simp
          · have := Option.some.inj (hB₁.symm.trans hcz); subst this; simp
          · have := Option.some.inj (hB₂.symm.trans hcz); subst this; simp
        · rw [hB] at hb'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl | rfl
          · have := Option.some.inj (hT₀.symm.trans hoz); subst this; simp
          · have := Option.some.inj (hT₁.symm.trans hoz); subst this; simp
          · have := Option.some.inj (hT₂.symm.trans hoz); subst this; simp
      let m0_of (z_vec : Fin N₀ → ℝ) := z_vec B₀ * (p_fn a * q_fn b₀ / (p_fn a + q_fn b₀))
      let m1_of (z_vec : Fin N₀ → ℝ) := z_vec B₁ * (p_fn a * q_fn b₁ / (p_fn a + q_fn b₁))
      let m2_of (z_vec : Fin N₀ → ℝ) := z_vec B₂ * (p_fn a * q_fn b₂ / (p_fn a + q_fn b₂))
      let n0_of (z_vec : Fin N₀ → ℝ) := z_vec T₀ * q_fn b₀
      let n1_of (z_vec : Fin N₀ → ℝ) := z_vec T₁ * q_fn b₁
      let n2_of (z_vec : Fin N₀ → ℝ) := z_vec T₂ * q_fn b₂
      have hpa : 0 < p_fn a := by dsimp [p_fn]; linarith
      have hq0 : 0 < q_fn b₀ := by dsimp [q_fn]; linarith
      have hq1 : 0 < q_fn b₁ := by dsimp [q_fn]; linarith
      have hq2 : 0 < q_fn b₂ := by dsimp [q_fn]; linarith
      have hEval_L : ∀ z_vec : Fin N₀ → ℝ,
          (∀ z : Fin N₀, ¬ (suppRaw z ⊆ zhTetFinset t) → z_vec z = 0) →
          L_carr z_vec a * p_fn a = m0_of z_vec + m1_of z_vec + m2_of z_vec ∧
          L_carr z_vec b₀ * q_fn b₀ = m0_of z_vec + n0_of z_vec ∧
          L_carr z_vec b₁ * q_fn b₁ = m1_of z_vec + n1_of z_vec ∧
          L_carr z_vec b₂ * q_fn b₂ = m2_of z_vec + n2_of z_vec ∧
          (∀ v : Fin K_raw.n, v ∉ zhTetFinset t → L_carr z_vec v = 0) := by
        intro z_vec hz_out
        have hexp : ∀ v : Fin K_raw.n, L_carr z_vec v =
            ((if v = a then m0_of z_vec / p_fn a else 0) + (if v = b₀ then m0_of z_vec / q_fn b₀ else 0)) +
            ((if v = a then m1_of z_vec / p_fn a else 0) + (if v = b₁ then m1_of z_vec / q_fn b₁ else 0)) +
            ((if v = a then m2_of z_vec / p_fn a else 0) + (if v = b₂ then m2_of z_vec / q_fn b₂ else 0)) +
            (if v = b₀ then n0_of z_vec / q_fn b₀ else 0) +
            (if v = b₁ then n1_of z_vec / q_fn b₁ else 0) +
            (if v = b₂ then n2_of z_vec / q_fn b₂ else 0) := by
          intro v
          rw [hLcarr_on_S (zhTetFinset t) S_loc z_vec hInS hz_out v,
            hSum6 _ hPW_S,
            hCutCoord z_vec a b₀ B₀ hB₀ v, hCutCoord z_vec a b₁ B₁ hB₁ v,
            hCutCoord z_vec a b₂ B₂ hB₂ v,
            hOrigCoord z_vec b₀ T₀ hT₀ v, hOrigCoord z_vec b₁ T₁ hT₁ v,
            hOrigCoord z_vec b₂ T₂ hT₂ v]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hexp a]; simp [hab0, hab1, hab2]; field_simp [ne_of_gt hpa]
        · rw [hexp b₀]; simp [Ne.symm hab0, ne_of_lt hb01, ne_of_lt hb02]; field_simp [ne_of_gt hq0]
        · rw [hexp b₁]; simp [Ne.symm hab1, ne_of_gt hb01, ne_of_lt hb12]; field_simp [ne_of_gt hq1]
        · rw [hexp b₂]; simp [Ne.symm hab2, ne_of_gt hb02, ne_of_gt hb12]; field_simp [ne_of_gt hq2]
        · intro v hv
          rw [hs_eq] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [hexp v]; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hSigma13 : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), c ≤ u_PL w →
          L_carr (σ_inv w) = w ∧
          ((w b₀ * q_fn b₀ + w b₁ * q_fn b₁ ≤ w a * p_fn a →
              σ_inv w T₀ = 0 ∧ σ_inv w T₁ = 0) ∧
           (w b₀ * q_fn b₀ ≤ w a * p_fn a ∧ w a * p_fn a ≤ w b₀ * q_fn b₀ + w b₁ * q_fn b₁ →
              σ_inv w B₂ = 0 ∧ σ_inv w T₀ = 0) ∧
           (w a * p_fn a ≤ w b₀ * q_fn b₀ →
              σ_inv w B₁ = 0 ∧ σ_inv w B₂ = 0)) := by
        intro w hw hcw
        have hZeroA : ∀ u : Fin K_raw.n, u₀ u < c → u ≠ a → w u * p_fn u = 0 := by
          intro u hu_lt hua
          have hu_not : u ∉ zhTetFinset t := fun hus =>
            hua (by have := (hAm u).mpr ⟨hus, hu_lt⟩; rwa [hA, List.mem_singleton] at this)
          rw [hw.2.2 u hu_not, zero_mul]
        have hZeroB : ∀ v : Fin K_raw.n, c < u₀ v → v ∉ ({b₀, b₁, b₂} : Finset (Fin K_raw.n)) →
            w v * q_fn v = 0 := by
          intro v hv_gt hv_not
          have hv_not_s : v ∉ zhTetFinset t := fun hvs => by
            have : v ∈ filtBp t := (hBm v).mpr ⟨hvs, hv_gt⟩
            rw [hB] at this
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            apply hv_not; simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
          rw [hw.2.2 v hv_not_s, zero_mul]
        have hPlta : P_lt w a = 0 := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a ∧ u₀ u < c) _ ∅ (by simp) ?_]; simp
          intro u ⟨hu_lta, hu_c⟩ _; exact hZeroA u hu_c (ne_of_lt hu_lta)
        have hSneg : S_neg w = w a * p_fn a := by
          dsimp [S_neg]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u₀ u < c) _ {a}
            (by simp [ha_lt]) ?_, Finset.sum_singleton]
          intro u hu_c hu_not; exact hZeroA u hu_c (Finset.notMem_singleton.mp hu_not)
        have hPlea : P_le w a = S_neg w := by dsimp [P_le]; rw [hPlta, zero_add, hSneg]
        have hQlt0 : Q_lt w b₀ = 0 := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b₀ ∧ c < u₀ v) _ ∅ (by simp) ?_]; simp
          intro v ⟨hv_lt0, hv_c⟩ _
          apply hZeroB v hv_c
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ne_of_lt hv_lt0, ne_of_lt (lt_trans hv_lt0 hb01), ne_of_lt (lt_trans hv_lt0 hb02)⟩
        have hQlt1 : Q_lt w b₁ = w b₀ * q_fn b₀ := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b₁ ∧ c < u₀ v) _ {b₀}
            (by simp [hb01, hb0_gt]) ?_, Finset.sum_singleton]
          intro v ⟨hv_lt1, hv_c⟩ hv_not
          apply hZeroB v hv_c
          simp only [Finset.mem_singleton] at hv_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv_not, ne_of_lt hv_lt1, ne_of_lt (lt_trans hv_lt1 hb12)⟩
        have hQlt2 : Q_lt w b₂ = w b₀ * q_fn b₀ + w b₁ * q_fn b₁ := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b₂ ∧ c < u₀ v) _ {b₀, b₁} ?_ ?_,
            Finset.sum_pair (ne_of_lt hb01)]
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨hb02, hb0_gt⟩
            · exact ⟨hb12, hb1_gt⟩
          · intro v ⟨hv_lt2, hv_c⟩ hv_not
            apply hZeroB v hv_c
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not ⊢
            exact ⟨hv_not.1, hv_not.2, ne_of_lt hv_lt2⟩
        have hSpos : S_pos w = w b₀ * q_fn b₀ + w b₁ * q_fn b₁ + w b₂ * q_fn b₂ := by
          dsimp [S_pos]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => c < u₀ v) _ {b₀, b₁, b₂} ?_ hZeroB]
          · simp [Finset.sum_insert, ne_of_lt hb01, ne_of_lt hb02, ne_of_lt hb12]; ring
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        set q0_w := w b₀ * q_fn b₀
        set q1_w := q0_w + w b₁ * q_fn b₁
        have hQle0 : Q_le w b₀ = q0_w := by dsimp [Q_le, q0_w]; rw [hQlt0, zero_add]
        have hQle1 : Q_le w b₁ = q1_w := by dsimp [Q_le, q1_w]; rw [hQlt1]
        have hQle2 : Q_le w b₂ = S_pos w := by dsimp [Q_le]; rw [hQlt2, hSpos]
        have hwa_nn : 0 ≤ S_neg w := by rw [hSneg]; exact mul_nonneg (hw.1 a) (le_of_lt hpa)
        have hwb0_nn : 0 ≤ w b₀ * q_fn b₀ := mul_nonneg (hw.1 b₀) (le_of_lt hq0)
        have hwb1_nn : 0 ≤ w b₁ * q_fn b₁ := mul_nonneg (hw.1 b₁) (le_of_lt hq1)
        have hwb2_nn : 0 ≤ w b₂ * q_fn b₂ := mul_nonneg (hw.1 b₂) (le_of_lt hq2)
        have hq0_le_q1 : q0_w ≤ q1_w := by dsimp [q1_w]; linarith
        have hq1_le_Sp : q1_w ≤ S_pos w := by rw [hSpos]; dsimp [q1_w, q0_w]; linarith
        have hS_le : S_neg w ≤ S_pos w := by linarith [hLevel_diff w hw.2.1]
        have hm0_eq := hSigma_cut_mass w a b₀ B₀ hB₀
        have hm1_eq := hSigma_cut_mass w a b₁ B₁ hB₁
        have hm2_eq := hSigma_cut_mass w a b₂ B₂ hB₂
        have hn0_eq := hSigma_orig_mass w b₀ T₀ hT₀
        have hn1_eq := hSigma_orig_mass w b₁ T₁ hT₁
        have hn2_eq := hSigma_orig_mass w b₂ T₂ hT₂
        have hRow_a : m0_of (σ_inv w) + m1_of (σ_inv w) + m2_of (σ_inv w) = w a * p_fn a := by
          dsimp [m0_of, m1_of, m2_of]
          rw [hm0_eq, hm1_eq, hm2_eq, hPlta, hPlea, hQlt0, hQle0, hQlt1, hQle1, hQlt2, hQle2]
          rw [hClamp_diff hwa_nn hwb0_nn, hClamp_diff hwa_nn hq0_le_q1, hClamp_diff hwa_nn hq1_le_Sp]
          have c0 := hClamp_lo hwa_nn (le_refl 0)
          have chi := hClamp_hi hwa_nn hS_le
          rw [c0, chi, hSneg]; ring
        have hCol0 : m0_of (σ_inv w) + n0_of (σ_inv w) = w b₀ * q_fn b₀ := by
          dsimp [m0_of, n0_of]
          rw [hm0_eq, hn0_eq, hPlta, hPlea, hQlt0, hQle0,
            min_comm (S_neg w) q0_w, max_comm 0 0,
            hClamp_diff hwb0_nn hwa_nn,
            hClamp_orig hwb0_nn (le_trans hq0_le_q1 hq1_le_Sp) hS_le]
          have c0 := hClamp_lo hwb0_nn (le_refl 0)
          have chi := hClamp_hi hwb0_nn (le_trans hq0_le_q1 hq1_le_Sp)
          rw [c0, chi]; ring
        have hCol1 : m1_of (σ_inv w) + n1_of (σ_inv w) = w b₁ * q_fn b₁ := by
          dsimp [m1_of, n1_of]
          rw [hm1_eq, hn1_eq, hPlta, hPlea, hQlt1, hQle1,
            min_comm (S_neg w) q1_w, max_comm 0 q0_w,
            hClamp_diff hq0_le_q1 hwa_nn,
            hClamp_orig hq0_le_q1 hq1_le_Sp hS_le]
          have c0 := hClamp_lo hq0_le_q1 hwb0_nn
          have chi := hClamp_hi hq0_le_q1 hq1_le_Sp
          rw [c0, chi]; dsimp [q1_w]; ring
        have hCol2 : m2_of (σ_inv w) + n2_of (σ_inv w) = w b₂ * q_fn b₂ := by
          dsimp [m2_of, n2_of]
          rw [hm2_eq, hn2_eq, hPlta, hPlea, hQlt2, hQle2,
            min_comm (S_neg w) (S_pos w), max_comm 0 q1_w,
            hClamp_diff hq1_le_Sp hwa_nn,
            hClamp_orig hq1_le_Sp (le_refl _) hS_le]
          have c0 := hClamp_lo hq1_le_Sp (le_trans hwb0_nn hq0_le_q1)
          have chi := hClamp_hi hq1_le_Sp (le_refl (S_pos w))
          rw [c0, chi, hSpos]; dsimp [q1_w, q0_w]; ring
        have hLw : L_carr (σ_inv w) = w := by
          rcases hEval_L (σ_inv w) (hSigma_supp_s (zhTetFinset t) w hw) with
            ⟨ea, eb0, eb1, eb2, eout⟩
          ext v
          by_cases hvs : v ∈ zhTetFinset t
          · rw [hs_eq] at hvs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
            rcases hvs with rfl | rfl | rfl | rfl
            · exact mul_right_cancel₀ (ne_of_gt hpa) (ea.trans hRow_a)
            · exact mul_right_cancel₀ (ne_of_gt hq0) (eb0.trans hCol0)
            · exact mul_right_cancel₀ (ne_of_gt hq1) (eb1.trans hCol1)
            · exact mul_right_cancel₀ (ne_of_gt hq2) (eb2.trans hCol2)
          · rw [eout v hvs, hw.2.2 v hvs]
        refine ⟨hLw, ?_, ?_, ?_⟩
        · intro hcase
          have hSn_ge_q1 : q1_w ≤ S_neg w := by rwa [hSneg]
          have zT0 : σ_inv w T₀ = 0 := by
            have := hn0_eq
            rw [hQle0, hQlt0, max_eq_left (by linarith [le_max_right 0 (S_neg w)])] at this
            exact mul_right_cancel₀ (ne_of_gt hq0) (by linarith)
          have zT1 : σ_inv w T₁ = 0 := by
            have := hn1_eq
            rw [hQle1, hQlt1, max_eq_left (by linarith [le_max_right q0_w (S_neg w)])] at this
            exact mul_right_cancel₀ (ne_of_gt hq1) (by linarith)
          exact ⟨zT0, zT1⟩
        · rintro ⟨hcase_lo, hcase_hi⟩
          have zB2 : σ_inv w B₂ = 0 := by
            have := hm2_eq
            rw [hPlea, hPlta, hQle2, hQlt2, hSneg] at this
            have hle : min (w a * p_fn a) (S_pos w) - max 0 q1_w ≤ 0 := by
              linarith [min_le_left (w a * p_fn a) (S_pos w), le_max_right 0 q1_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a b₂ B₂ (σ_inv w) 0 hB₂ (by simpa using this)
          have zT0 : σ_inv w T₀ = 0 := by
            have := hn0_eq
            rw [hQle0, hQlt0, hSneg, max_eq_left (by linarith [le_max_right 0 (w a * p_fn a)])] at this
            exact mul_right_cancel₀ (ne_of_gt hq0) (by linarith)
          exact ⟨zB2, zT0⟩
        · intro hcase
          have zB1 : σ_inv w B₁ = 0 := by
            have := hm1_eq
            rw [hPlea, hPlta, hQle1, hQlt1, hSneg] at this
            have hle : min (w a * p_fn a) q1_w - max 0 q0_w ≤ 0 := by
              linarith [min_le_left (w a * p_fn a) q1_w, le_max_right 0 q0_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a b₁ B₁ (σ_inv w) 0 hB₁ (by simpa using this)
          have zB2 : σ_inv w B₂ = 0 := by
            have := hm2_eq
            rw [hPlea, hPlta, hQle2, hQlt2, hSneg] at this
            have hle : min (w a * p_fn a) (S_pos w) - max 0 q1_w ≤ 0 := by
              linarith [min_le_left (w a * p_fn a) (S_pos w), le_max_right 0 q1_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a b₂ B₂ (σ_inv w) 0 hB₂ (by simpa using this)
          exact ⟨zB1, zB2⟩
      refine ⟨?_, ?_⟩
      · intro τ hτ z_vec hz_vec
        rcases hLcarr_simp_on_t t ht τ hτ z_vec hz_vec with ⟨hw_mem, hcw⟩
        rcases hSigma13 (L_carr z_vec) hw_mem hcw with ⟨hLw_id, hv_τ1, hv_τ2, hv_τ3⟩
        have hz_out := hZvec_supp_s t ht τ hτ z_vec hz_vec
        have hσ_out := hSigma_supp_s (zhTetFinset t) (L_carr z_vec) hw_mem
        rcases hEval_L z_vec hz_out with ⟨ea_z, eb0_z, eb1_z, eb2_z, _⟩
        rcases hEval_L (σ_inv (L_carr z_vec)) hσ_out with ⟨ea_s, eb0_s, eb1_s, eb2_s, _⟩
        rw [hLw_id] at ea_s eb0_s eb1_s eb2_s
        have hm0_nn : 0 ≤ m0_of z_vec :=
          mul_nonneg (hz_vec.1 B₀) (div_nonneg (mul_nonneg (le_of_lt hpa) (le_of_lt hq0)) (by linarith))
        have hm1_nn : 0 ≤ m1_of z_vec :=
          mul_nonneg (hz_vec.1 B₁) (div_nonneg (mul_nonneg (le_of_lt hpa) (le_of_lt hq1)) (by linarith))
        have hm2_nn : 0 ≤ m2_of z_vec :=
          mul_nonneg (hz_vec.1 B₂) (div_nonneg (mul_nonneg (le_of_lt hpa) (le_of_lt hq2)) (by linarith))
        have hn0_nn : 0 ≤ n0_of z_vec := mul_nonneg (hz_vec.1 T₀) (le_of_lt hq0)
        have hn1_nn : 0 ≤ n1_of z_vec := mul_nonneg (hz_vec.1 T₁) (le_of_lt hq1)
        have hmem_map : zhTetFinset τ ∈ (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset :=
          List.mem_map_of_mem (hEm ▸ hτ)
        rw [hPrismMap] at hmem_map
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_map
        refine hEq_of_same_on_S (zhTetFinset t) S_loc (σ_inv (L_carr z_vec)) z_vec hInS hσ_out hz_out ?_
        rcases hmem_map with hf | hf | hf
        · have zT0 : z_vec T₀ = 0 := hz_vec.2.2 T₀ (by rw [hf]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23, h35])
          have zT1 : z_vec T₁ = 0 := hz_vec.2.2 T₁ (by rw [hf]; simp [Ne.symm h04, Ne.symm h14, Ne.symm h24, h45])
          have hn0z : n0_of z_vec = 0 := by dsimp [n0_of]; rw [zT0, zero_mul]
          have hn1z : n1_of z_vec = 0 := by dsimp [n1_of]; rw [zT1, zero_mul]
          rcases hv_τ1 (by linarith) with ⟨sT0, sT1⟩
          have hn0s : n0_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [n0_of]; rw [sT0, zero_mul]
          have hn1s : n1_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [n1_of]; rw [sT1, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a b₀ B₀ _ _ hB₀ (by dsimp [m0_of] at *; linarith)
          · exact hCutEq_of_mass a b₁ B₁ _ _ hB₁ (by dsimp [m1_of] at *; linarith)
          · exact hCutEq_of_mass a b₂ B₂ _ _ hB₂ (by dsimp [m2_of] at *; linarith)
          · rw [sT0, zT0]
          · rw [sT1, zT1]
          · exact hOrigEq_of_mass b₂ T₂ _ _ hT₂ (by dsimp [n2_of] at *; linarith)
        · have zB2 : z_vec B₂ = 0 := hz_vec.2.2 B₂ (by rw [hf]; simp [Ne.symm h02, Ne.symm h12, h25, h24])
          have zT0 : z_vec T₀ = 0 := hz_vec.2.2 T₀ (by rw [hf]; simp [Ne.symm h03, Ne.symm h13, h35, h34])
          have hm2z : m2_of z_vec = 0 := by dsimp [m2_of]; rw [zB2, zero_mul]
          have hn0z : n0_of z_vec = 0 := by dsimp [n0_of]; rw [zT0, zero_mul]
          rcases hv_τ2 ⟨by linarith, by linarith⟩ with ⟨sB2, sT0⟩
          have hm2s : m2_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m2_of]; rw [sB2, zero_mul]
          have hn0s : n0_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [n0_of]; rw [sT0, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a b₀ B₀ _ _ hB₀ (by dsimp [m0_of] at *; linarith)
          · exact hCutEq_of_mass a b₁ B₁ _ _ hB₁ (by dsimp [m1_of] at *; linarith)
          · rw [sB2, zB2]
          · rw [sT0, zT0]
          · exact hOrigEq_of_mass b₁ T₁ _ _ hT₁ (by dsimp [n1_of] at *; linarith)
          · exact hOrigEq_of_mass b₂ T₂ _ _ hT₂ (by dsimp [n2_of] at *; linarith)
        · have zB1 : z_vec B₁ = 0 := hz_vec.2.2 B₁ (by rw [hf]; simp [Ne.symm h01, h13, h14, h15])
          have zB2 : z_vec B₂ = 0 := hz_vec.2.2 B₂ (by rw [hf]; simp [Ne.symm h02, h23, h24, h25])
          have hm1z : m1_of z_vec = 0 := by dsimp [m1_of]; rw [zB1, zero_mul]
          have hm2z : m2_of z_vec = 0 := by dsimp [m2_of]; rw [zB2, zero_mul]
          rcases hv_τ3 (by linarith) with ⟨sB1, sB2⟩
          have hm1s : m1_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m1_of]; rw [sB1, zero_mul]
          have hm2s : m2_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m2_of]; rw [sB2, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a b₀ B₀ _ _ hB₀ (by dsimp [m0_of] at *; linarith)
          · rw [sB1, zB1]
          · rw [sB2, zB2]
          · exact hOrigEq_of_mass b₀ T₀ _ _ hT₀ (by dsimp [n0_of] at *; linarith)
          · exact hOrigEq_of_mass b₁ T₁ _ _ hT₁ (by dsimp [n1_of] at *; linarith)
          · exact hOrigEq_of_mass b₂ T₂ _ _ hT₂ (by dsimp [n2_of] at *; linarith)
      · intro w hw hcw
        rcases hSigma13 w hw hcw with ⟨hLw, hv_τ1, hv_τ2, hv_τ3⟩
        refine ⟨hLw, ?_⟩
        rcases le_total (w b₀ * q_fn b₀ + w b₁ * q_fn b₁) (w a * p_fn a) with hhi | hlo1
        · rcases hv_τ1 hhi with ⟨sT0, sT1⟩
          refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            by rw [hEm]; simp [kstPrism3], ?_⟩
          rw [hOrientFinset]
          refine hMkSimp (zhTetFinset t) S_loc {B₀, B₁, B₂, T₂} w hw hLw hInS ?_
          intro z hzS hzf; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
          rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
            first | exact sT0 | exact sT1 | (exfalso; apply hzf; simp)
        · rcases le_total (w b₀ * q_fn b₀) (w a * p_fn a) with hmid | hlo0
          · rcases hv_τ2 ⟨hmid, hlo1⟩ with ⟨sB2, sT0⟩
            refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar,
              by rw [hEm]; simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            refine hMkSimp (zhTetFinset t) S_loc {B₀, B₁, T₂, T₁} w hw hLw hInS ?_
            intro z hzS hzf; dsimp [S_loc] at hzS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
            rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
              first | exact sB2 | exact sT0 | (exfalso; apply hzf; simp)
          · rcases hv_τ3 hlo0 with ⟨sB1, sB2⟩
            refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
              by rw [hEm]; simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            refine hMkSimp (zhTetFinset t) S_loc {B₀, T₀, T₁, T₂} w hw hLw hInS ?_
            intro z hzS hzf; dsimp [S_loc] at hzS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
            rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
              first | exact sB1 | exact sB2 | (exfalso; apply hzf; simp)

    · 
      have hs_eq : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
        rw [← hUnion, hA, hB]; ext v; simp; tauto
      have ha0_lt : u₀ a₀ < c := ((hAm a₀).mp (by rw [hA]; simp)).2
      have ha1_lt : u₀ a₁ < c := ((hAm a₁).mp (by rw [hA]; simp)).2
      have hb0_gt : c < u₀ b₀ := ((hBm b₀).mp (by rw [hB]; simp)).2
      have hb1_gt : c < u₀ b₁ := ((hBm b₁).mp (by rw [hB]; simp)).2
      have ha0b0 : a₀ ≠ b₀ := fun h => by rw [h] at ha0_lt; linarith
      have ha1b0 : a₁ ≠ b₀ := fun h => by rw [h] at ha1_lt; linarith
      have ha0b1 : a₀ ≠ b₁ := fun h => by rw [h] at ha0_lt; linarith
      have ha1b1 : a₁ ≠ b₁ := fun h => by rw [h] at ha1_lt; linarith
      have hsB₀ := hSupp_cut (a₀, b₀) B₀ hB₀
      have hsB₁ := hSupp_cut (a₁, b₀) B₁ hB₁
      have hsB₂ := hSupp_orig b₀ B₂ hB₂
      have hsT₀ := hSupp_cut (a₀, b₁) T₀ hT₀
      have hsT₁ := hSupp_cut (a₁, b₁) T₁ hT₁
      have hsT₂ := hSupp_orig b₁ T₂ hT₂
      have hCrossNe : ({a₁, b₀} : Finset (Fin K_raw.n)) ≠ {a₀, b₁} := by
        intro hEq
        have : a₁ ∈ ({a₀, b₁} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp this with h | h
        · exact (ne_of_lt ha01) h.symm
        · exact ha1b1 (Finset.mem_singleton.mp h)
      have hSuppPW : List.Pairwise (· ≠ ·)
          [suppRaw B₀, suppRaw B₁, suppRaw B₂, suppRaw T₀, suppRaw T₁, suppRaw T₂] := by
        rw [hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        simp [List.pairwise_cons]
        refine ⟨⟨hPairSetNe (ne_of_lt ha01) ha0b0, ha0b0, ?_, ?_, hPairSingNe ha0b0⟩,
          ⟨ha1b0, hCrossNe, ?_, hPairSingNe ha1b0⟩,
          ⟨(hPairSingNe ha0b1).symm, (hPairSingNe ha1b1).symm, ne_of_lt hb01⟩,
          ⟨hPairSetNe (ne_of_lt ha01) ha0b1, ha0b1⟩,
          ha1b1⟩
        · rw [Finset.pair_comm a₀ b₀, Finset.pair_comm a₀ b₁]
          exact hPairSetNe (ne_of_lt hb01) ha0b0.symm
        · intro hEq
          have : a₀ ∈ ({a₁, b₁} : Finset (Fin K_raw.n)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp this with h | h
          · exact (ne_of_lt ha01) h
          · exact ha0b1 (Finset.mem_singleton.mp h)
        · rw [Finset.pair_comm a₁ b₀, Finset.pair_comm a₁ b₁]
          exact hPairSetNe (ne_of_lt hb01) ha1b0.symm
      have hPW_S : List.Pairwise (· ≠ ·) [B₀, B₁, B₂, T₀, T₁, T₂] :=
        (hPrismCardNodup B₀ B₁ B₂ T₀ T₁ T₂ posPar hSuppPW).1
      have hPW_unpack := hPW_S
      simp [List.pairwise_cons] at hPW_unpack
      rcases hPW_unpack with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
        ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
      let S_loc : Finset (Fin N₀) := {B₀, B₁, B₂, T₀, T₁, T₂}
      have hInS : ∀ z : Fin N₀, suppRaw z ⊆ zhTetFinset t → z ∈ S_loc := by
        intro z hsub
        dsimp [S_loc]
        rcases hLocal_supp t ht z hsub with ⟨a', ha', b', hb', hcz⟩ | ⟨b', hb', hoz⟩
        · rw [hA] at ha'; rw [hB] at hb'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
          rcases hb' with rfl | rfl
          · rcases ha' with rfl | rfl
            · have := Option.some.inj (hB₀.symm.trans hcz); subst this; simp
            · have := Option.some.inj (hB₁.symm.trans hcz); subst this; simp
          · rcases ha' with rfl | rfl
            · have := Option.some.inj (hT₀.symm.trans hcz); subst this; simp
            · have := Option.some.inj (hT₁.symm.trans hcz); subst this; simp
        · rw [hB] at hb'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl
          · have := Option.some.inj (hB₂.symm.trans hoz); subst this; simp
          · have := Option.some.inj (hT₂.symm.trans hoz); subst this; simp
      let m00_of (z_vec : Fin N₀ → ℝ) := z_vec B₀ * (p_fn a₀ * q_fn b₀ / (p_fn a₀ + q_fn b₀))
      let m10_of (z_vec : Fin N₀ → ℝ) := z_vec B₁ * (p_fn a₁ * q_fn b₀ / (p_fn a₁ + q_fn b₀))
      let n0_of  (z_vec : Fin N₀ → ℝ) := z_vec B₂ * q_fn b₀
      let m01_of (z_vec : Fin N₀ → ℝ) := z_vec T₀ * (p_fn a₀ * q_fn b₁ / (p_fn a₀ + q_fn b₁))
      let m11_of (z_vec : Fin N₀ → ℝ) := z_vec T₁ * (p_fn a₁ * q_fn b₁ / (p_fn a₁ + q_fn b₁))
      let n1_of  (z_vec : Fin N₀ → ℝ) := z_vec T₂ * q_fn b₁
      have hp0 : 0 < p_fn a₀ := by dsimp [p_fn]; linarith
      have hp1 : 0 < p_fn a₁ := by dsimp [p_fn]; linarith
      have hq0 : 0 < q_fn b₀ := by dsimp [q_fn]; linarith
      have hq1 : 0 < q_fn b₁ := by dsimp [q_fn]; linarith
      have hEval_L : ∀ z_vec : Fin N₀ → ℝ,
          (∀ z : Fin N₀, ¬ (suppRaw z ⊆ zhTetFinset t) → z_vec z = 0) →
          L_carr z_vec a₀ * p_fn a₀ = m00_of z_vec + m01_of z_vec ∧
          L_carr z_vec a₁ * p_fn a₁ = m10_of z_vec + m11_of z_vec ∧
          L_carr z_vec b₀ * q_fn b₀ = m00_of z_vec + m10_of z_vec + n0_of z_vec ∧
          L_carr z_vec b₁ * q_fn b₁ = m01_of z_vec + m11_of z_vec + n1_of z_vec ∧
          (∀ v : Fin K_raw.n, v ∉ zhTetFinset t → L_carr z_vec v = 0) := by
        intro z_vec hz_out
        have hexp : ∀ v : Fin K_raw.n, L_carr z_vec v =
            ((if v = a₀ then m00_of z_vec / p_fn a₀ else 0) + (if v = b₀ then m00_of z_vec / q_fn b₀ else 0)) +
            ((if v = a₁ then m10_of z_vec / p_fn a₁ else 0) + (if v = b₀ then m10_of z_vec / q_fn b₀ else 0)) +
            (if v = b₀ then n0_of z_vec / q_fn b₀ else 0) +
            ((if v = a₀ then m01_of z_vec / p_fn a₀ else 0) + (if v = b₁ then m01_of z_vec / q_fn b₁ else 0)) +
            ((if v = a₁ then m11_of z_vec / p_fn a₁ else 0) + (if v = b₁ then m11_of z_vec / q_fn b₁ else 0)) +
            (if v = b₁ then n1_of z_vec / q_fn b₁ else 0) := by
          intro v
          rw [hLcarr_on_S (zhTetFinset t) S_loc z_vec hInS hz_out v,
            hSum6 _ hPW_S,
            hCutCoord z_vec a₀ b₀ B₀ hB₀ v, hCutCoord z_vec a₁ b₀ B₁ hB₁ v,
            hOrigCoord z_vec b₀ B₂ hB₂ v,
            hCutCoord z_vec a₀ b₁ T₀ hT₀ v, hCutCoord z_vec a₁ b₁ T₁ hT₁ v,
            hOrigCoord z_vec b₁ T₂ hT₂ v]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hexp a₀]; simp [ne_of_lt ha01, ha0b0, ha0b1]; field_simp [ne_of_gt hp0]
        · rw [hexp a₁]; simp [ne_of_gt ha01, ha1b0, ha1b1]; field_simp [ne_of_gt hp1]
        · rw [hexp b₀]; simp [Ne.symm ha0b0, Ne.symm ha1b0, ne_of_lt hb01]; field_simp [ne_of_gt hq0]
        · rw [hexp b₁]; simp [Ne.symm ha0b1, Ne.symm ha1b1, ne_of_gt hb01]; field_simp [ne_of_gt hq1]
        · intro v hv
          rw [hs_eq] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [hexp v]; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hSigma22 : ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t), c ≤ u_PL w →
          L_carr (σ_inv w) = w ∧
          ((w a₀ * p_fn a₀ + w a₁ * p_fn a₁ ≤ w b₀ * q_fn b₀ →
              σ_inv w T₀ = 0 ∧ σ_inv w T₁ = 0) ∧
           (w a₀ * p_fn a₀ ≤ w b₀ * q_fn b₀ ∧ w b₀ * q_fn b₀ ≤ w a₀ * p_fn a₀ + w a₁ * p_fn a₁ →
              σ_inv w T₀ = 0 ∧ σ_inv w B₂ = 0) ∧
           (w b₀ * q_fn b₀ ≤ w a₀ * p_fn a₀ →
              σ_inv w B₁ = 0 ∧ σ_inv w B₂ = 0)) := by
        intro w hw hcw
        have hZeroA : ∀ u : Fin K_raw.n, u₀ u < c → u ∉ ({a₀, a₁} : Finset (Fin K_raw.n)) →
            w u * p_fn u = 0 := by
          intro u hu_lt hu_not
          have hu_not_s : u ∉ zhTetFinset t := fun hus => by
            have : u ∈ filtA t := (hAm u).mpr ⟨hus, hu_lt⟩
            rw [hA] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            apply hu_not; simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
          rw [hw.2.2 u hu_not_s, zero_mul]
        have hZeroB : ∀ v : Fin K_raw.n, c < u₀ v → v ∉ ({b₀, b₁} : Finset (Fin K_raw.n)) →
            w v * q_fn v = 0 := by
          intro v hv_gt hv_not
          have hv_not_s : v ∉ zhTetFinset t := fun hvs => by
            have : v ∈ filtBp t := (hBm v).mpr ⟨hvs, hv_gt⟩
            rw [hB] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            apply hv_not; simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
          rw [hw.2.2 v hv_not_s, zero_mul]
        have hPlt0 : P_lt w a₀ = 0 := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a₀ ∧ u₀ u < c) _ ∅ (by simp) ?_]; simp
          intro u ⟨hu_lt0, hu_c⟩ _
          apply hZeroA u hu_c
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ne_of_lt hu_lt0, ne_of_lt (lt_trans hu_lt0 ha01)⟩
        have hPlt1 : P_lt w a₁ = w a₀ * p_fn a₀ := by
          dsimp [P_lt]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u < a₁ ∧ u₀ u < c) _ {a₀}
            (by simp [ha01, ha0_lt]) ?_, Finset.sum_singleton]
          intro u ⟨hu_lt1, hu_c⟩ hu_not
          apply hZeroA u hu_c
          simp only [Finset.mem_singleton] at hu_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu_not, ne_of_lt hu_lt1⟩
        have hSneg : S_neg w = w a₀ * p_fn a₀ + w a₁ * p_fn a₁ := by
          dsimp [S_neg]
          rw [hSum_filt_eq (fun u : Fin K_raw.n => u₀ u < c) _ {a₀, a₁} ?_ hZeroA,
            Finset.sum_pair (ne_of_lt ha01)]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hQlt0 : Q_lt w b₀ = 0 := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b₀ ∧ c < u₀ v) _ ∅ (by simp) ?_]; simp
          intro v ⟨hv_lt0, hv_c⟩ _
          apply hZeroB v hv_c
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ne_of_lt hv_lt0, ne_of_lt (lt_trans hv_lt0 hb01)⟩
        have hQlt1 : Q_lt w b₁ = w b₀ * q_fn b₀ := by
          dsimp [Q_lt]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => v < b₁ ∧ c < u₀ v) _ {b₀}
            (by simp [hb01, hb0_gt]) ?_, Finset.sum_singleton]
          intro v ⟨hv_lt1, hv_c⟩ hv_not
          apply hZeroB v hv_c
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.notMem_singleton.mp hv_not, ne_of_lt hv_lt1⟩
        have hSpos : S_pos w = w b₀ * q_fn b₀ + w b₁ * q_fn b₁ := by
          dsimp [S_pos]
          rw [hSum_filt_eq (fun v : Fin K_raw.n => c < u₀ v) _ {b₀, b₁} ?_ hZeroB,
            Finset.sum_pair (ne_of_lt hb01)]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        set p0_w := w a₀ * p_fn a₀
        set q0_w := w b₀ * q_fn b₀
        have hPle0 : P_le w a₀ = p0_w := by dsimp [P_le, p0_w]; rw [hPlt0, zero_add]
        have hPle1 : P_le w a₁ = S_neg w := by dsimp [P_le]; rw [hPlt1, hSneg]
        have hQle0 : Q_le w b₀ = q0_w := by dsimp [Q_le, q0_w]; rw [hQlt0, zero_add]
        have hQle1 : Q_le w b₁ = S_pos w := by dsimp [Q_le]; rw [hQlt1, hSpos]
        have hp0_nn : 0 ≤ p0_w := mul_nonneg (hw.1 a₀) (le_of_lt hp0)
        have hwa1_nn : 0 ≤ w a₁ * p_fn a₁ := mul_nonneg (hw.1 a₁) (le_of_lt hp1)
        have hq0_nn : 0 ≤ q0_w := mul_nonneg (hw.1 b₀) (le_of_lt hq0)
        have hwb1_nn : 0 ≤ w b₁ * q_fn b₁ := mul_nonneg (hw.1 b₁) (le_of_lt hq1)
        have hp0_le_Sn : p0_w ≤ S_neg w := by rw [hSneg]; dsimp [p0_w]; linarith
        have hq0_le_Sp : q0_w ≤ S_pos w := by rw [hSpos]; dsimp [q0_w]; linarith
        have hS_le : S_neg w ≤ S_pos w := by linarith [hLevel_diff w hw.2.1]
        have hm00_eq := hSigma_cut_mass w a₀ b₀ B₀ hB₀
        have hm10_eq := hSigma_cut_mass w a₁ b₀ B₁ hB₁
        have hn0_eq  := hSigma_orig_mass w b₀ B₂ hB₂
        have hm01_eq := hSigma_cut_mass w a₀ b₁ T₀ hT₀
        have hm11_eq := hSigma_cut_mass w a₁ b₁ T₁ hT₁
        have hn1_eq  := hSigma_orig_mass w b₁ T₂ hT₂
        have hRow0 : m00_of (σ_inv w) + m01_of (σ_inv w) = w a₀ * p_fn a₀ := by
          dsimp [m00_of, m01_of]
          rw [hm00_eq, hm01_eq, hPlt0, hPle0, hQlt0, hQle0, hQlt1, hQle1,
            hClamp_diff hp0_nn hq0_nn, hClamp_diff hp0_nn hq0_le_Sp]
          have c0 := hClamp_lo hp0_nn (le_refl 0)
          have chi := hClamp_hi hp0_nn (le_trans hp0_le_Sn hS_le)
          rw [c0, chi]; dsimp [p0_w]; ring
        have hRow1 : m10_of (σ_inv w) + m11_of (σ_inv w) = w a₁ * p_fn a₁ := by
          dsimp [m10_of, m11_of]
          rw [hm10_eq, hm11_eq, hPlt1, hPle1, hQlt0, hQle0, hQlt1, hQle1,
            hClamp_diff hp0_le_Sn hq0_nn, hClamp_diff hp0_le_Sn hq0_le_Sp]
          have c0 := hClamp_lo hp0_le_Sn hp0_nn
          have chi := hClamp_hi hp0_le_Sn hS_le
          rw [c0, chi, hSneg]; dsimp [p0_w]; ring
        have hCol0 : m00_of (σ_inv w) + m10_of (σ_inv w) + n0_of (σ_inv w) = w b₀ * q_fn b₀ := by
          dsimp [m00_of, m10_of, n0_of]
          rw [hm00_eq, hm10_eq, hn0_eq, hPlt0, hPle0, hPlt1, hPle1, hQlt0, hQle0,
            min_comm p0_w q0_w, max_comm 0 0,
            min_comm (S_neg w) q0_w, max_comm p0_w 0,
            hClamp_diff hq0_nn hp0_nn,
            hClamp_diff hq0_nn hp0_le_Sn,
            hClamp_orig hq0_nn hq0_le_Sp hS_le]
          have c0 := hClamp_lo hq0_nn (le_refl 0)
          have chi := hClamp_hi hq0_nn hq0_le_Sp
          rw [c0, chi]; dsimp [q0_w]; ring
        have hCol1 : m01_of (σ_inv w) + m11_of (σ_inv w) + n1_of (σ_inv w) = w b₁ * q_fn b₁ := by
          dsimp [m01_of, m11_of, n1_of]
          rw [hm01_eq, hm11_eq, hn1_eq, hPlt0, hPle0, hPlt1, hPle1, hQlt1, hQle1,
            min_comm p0_w (S_pos w), max_comm 0 q0_w,
            min_comm (S_neg w) (S_pos w), max_comm p0_w q0_w,
            hClamp_diff hq0_le_Sp hp0_nn,
            hClamp_diff hq0_le_Sp hp0_le_Sn,
            hClamp_orig hq0_le_Sp (le_refl _) hS_le]
          have c0 := hClamp_lo hq0_le_Sp hq0_nn
          have chi := hClamp_hi hq0_le_Sp (le_refl (S_pos w))
          rw [c0, chi, hSpos]; dsimp [q0_w]; ring
        have hLw : L_carr (σ_inv w) = w := by
          rcases hEval_L (σ_inv w) (hSigma_supp_s (zhTetFinset t) w hw) with
            ⟨ea0, ea1, eb0, eb1, eout⟩
          ext v
          by_cases hvs : v ∈ zhTetFinset t
          · rw [hs_eq] at hvs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
            rcases hvs with rfl | rfl | rfl | rfl
            · exact mul_right_cancel₀ (ne_of_gt hp0) (ea0.trans hRow0)
            · exact mul_right_cancel₀ (ne_of_gt hp1) (ea1.trans hRow1)
            · exact mul_right_cancel₀ (ne_of_gt hq0) (eb0.trans hCol0)
            · exact mul_right_cancel₀ (ne_of_gt hq1) (eb1.trans hCol1)
          · rw [eout v hvs, hw.2.2 v hvs]
        refine ⟨hLw, ?_, ?_, ?_⟩
        · intro hcase
          have hSn_le_q0 : S_neg w ≤ q0_w := by rw [hSneg]; exact hcase
          have zT0 : σ_inv w T₀ = 0 := by
            have := hm01_eq
            rw [hPle0, hPlt0, hQle1, hQlt1] at this
            have hle : min p0_w (S_pos w) - max 0 q0_w ≤ 0 := by
              linarith [min_le_left p0_w (S_pos w), le_max_right 0 q0_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a₀ b₁ T₀ (σ_inv w) 0 hT₀ (by simpa using this)
          have zT1 : σ_inv w T₁ = 0 := by
            have := hm11_eq
            rw [hPle1, hPlt1, hQle1, hQlt1] at this
            have hle : min (S_neg w) (S_pos w) - max p0_w q0_w ≤ 0 := by
              linarith [min_le_left (S_neg w) (S_pos w), le_max_right p0_w q0_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a₁ b₁ T₁ (σ_inv w) 0 hT₁ (by simpa using this)
          exact ⟨zT0, zT1⟩
        · rintro ⟨hcase_lo, hcase_hi⟩
          have hp0_le_q0 : p0_w ≤ q0_w := hcase_lo
          have hq0_le_Sn : q0_w ≤ S_neg w := by rw [hSneg]; exact hcase_hi
          have zT0 : σ_inv w T₀ = 0 := by
            have := hm01_eq
            rw [hPle0, hPlt0, hQle1, hQlt1] at this
            have hle : min p0_w (S_pos w) - max 0 q0_w ≤ 0 := by
              linarith [min_le_left p0_w (S_pos w), le_max_right 0 q0_w]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a₀ b₁ T₀ (σ_inv w) 0 hT₀ (by simpa using this)
          have zB2 : σ_inv w B₂ = 0 := by
            have := hn0_eq
            rw [hQle0, hQlt0, max_eq_left (by linarith [le_max_right 0 (S_neg w)])] at this
            exact mul_right_cancel₀ (ne_of_gt hq0) (by linarith)
          exact ⟨zT0, zB2⟩
        · intro hcase
          have hq0_le_p0 : q0_w ≤ p0_w := hcase
          have zB1 : σ_inv w B₁ = 0 := by
            have := hm10_eq
            rw [hPle1, hPlt1, hQle0, hQlt0] at this
            have hle : min (S_neg w) q0_w - max p0_w 0 ≤ 0 := by
              linarith [min_le_right (S_neg w) q0_w, le_max_left p0_w 0]
            rw [max_eq_left hle] at this
            exact hCutEq_of_mass a₁ b₀ B₁ (σ_inv w) 0 hB₁ (by simpa using this)
          have zB2 : σ_inv w B₂ = 0 := by
            have := hn0_eq
            rw [hQle0, hQlt0, max_eq_left (by linarith [le_max_right 0 (S_neg w)])] at this
            exact mul_right_cancel₀ (ne_of_gt hq0) (by linarith)
          exact ⟨zB1, zB2⟩
      refine ⟨?_, ?_⟩
      · intro τ hτ z_vec hz_vec
        rcases hLcarr_simp_on_t t ht τ hτ z_vec hz_vec with ⟨hw_mem, hcw⟩
        rcases hSigma22 (L_carr z_vec) hw_mem hcw with ⟨hLw_id, hv_τ1, hv_τ2, hv_τ3⟩
        have hz_out := hZvec_supp_s t ht τ hτ z_vec hz_vec
        have hσ_out := hSigma_supp_s (zhTetFinset t) (L_carr z_vec) hw_mem
        rcases hEval_L z_vec hz_out with ⟨ea0_z, ea1_z, eb0_z, eb1_z, _⟩
        rcases hEval_L (σ_inv (L_carr z_vec)) hσ_out with ⟨ea0_s, ea1_s, eb0_s, eb1_s, _⟩
        rw [hLw_id] at ea0_s ea1_s eb0_s eb1_s
        have hm00_nn : 0 ≤ m00_of z_vec :=
          mul_nonneg (hz_vec.1 B₀) (div_nonneg (mul_nonneg (le_of_lt hp0) (le_of_lt hq0)) (by linarith))
        have hm10_nn : 0 ≤ m10_of z_vec :=
          mul_nonneg (hz_vec.1 B₁) (div_nonneg (mul_nonneg (le_of_lt hp1) (le_of_lt hq0)) (by linarith))
        have hn0_nn  : 0 ≤ n0_of z_vec  := mul_nonneg (hz_vec.1 B₂) (le_of_lt hq0)
        have hm01_nn : 0 ≤ m01_of z_vec :=
          mul_nonneg (hz_vec.1 T₀) (div_nonneg (mul_nonneg (le_of_lt hp0) (le_of_lt hq1)) (by linarith))
        have hm11_nn : 0 ≤ m11_of z_vec :=
          mul_nonneg (hz_vec.1 T₁) (div_nonneg (mul_nonneg (le_of_lt hp1) (le_of_lt hq1)) (by linarith))
        have hmem_map : zhTetFinset τ ∈ (kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar).map zhTetFinset :=
          List.mem_map_of_mem (hEm ▸ hτ)
        rw [hPrismMap] at hmem_map
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_map
        refine hEq_of_same_on_S (zhTetFinset t) S_loc (σ_inv (L_carr z_vec)) z_vec hInS hσ_out hz_out ?_
        rcases hmem_map with hf | hf | hf
        · have zT0 : z_vec T₀ = 0 := hz_vec.2.2 T₀ (by rw [hf]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23, h35])
          have zT1 : z_vec T₁ = 0 := hz_vec.2.2 T₁ (by rw [hf]; simp [Ne.symm h04, Ne.symm h14, Ne.symm h24, h45])
          have hm01z : m01_of z_vec = 0 := by dsimp [m01_of]; rw [zT0, zero_mul]
          have hm11z : m11_of z_vec = 0 := by dsimp [m11_of]; rw [zT1, zero_mul]
          rcases hv_τ1 (by linarith) with ⟨sT0, sT1⟩
          have hm01s : m01_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m01_of]; rw [sT0, zero_mul]
          have hm11s : m11_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m11_of]; rw [sT1, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a₀ b₀ B₀ _ _ hB₀ (by dsimp [m00_of] at *; linarith)
          · exact hCutEq_of_mass a₁ b₀ B₁ _ _ hB₁ (by dsimp [m10_of] at *; linarith)
          · exact hOrigEq_of_mass b₀ B₂ _ _ hB₂ (by dsimp [n0_of] at *; linarith)
          · rw [sT0, zT0]
          · rw [sT1, zT1]
          · exact hOrigEq_of_mass b₁ T₂ _ _ hT₂ (by dsimp [n1_of] at *; linarith)
        · have zB2 : z_vec B₂ = 0 := hz_vec.2.2 B₂ (by rw [hf]; simp [Ne.symm h02, Ne.symm h12, h25, h24])
          have zT0 : z_vec T₀ = 0 := hz_vec.2.2 T₀ (by rw [hf]; simp [Ne.symm h03, Ne.symm h13, h35, h34])
          have hn0z  : n0_of z_vec  = 0 := by dsimp [n0_of]; rw [zB2, zero_mul]
          have hm01z : m01_of z_vec = 0 := by dsimp [m01_of]; rw [zT0, zero_mul]
          rcases hv_τ2 ⟨by linarith, by linarith⟩ with ⟨sT0, sB2⟩
          have hn0s  : n0_of (σ_inv (L_carr z_vec))  = 0 := by dsimp [n0_of]; rw [sB2, zero_mul]
          have hm01s : m01_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m01_of]; rw [sT0, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a₀ b₀ B₀ _ _ hB₀ (by dsimp [m00_of] at *; linarith)
          · exact hCutEq_of_mass a₁ b₀ B₁ _ _ hB₁ (by dsimp [m10_of] at *; linarith)
          · rw [sB2, zB2]
          · rw [sT0, zT0]
          · exact hCutEq_of_mass a₁ b₁ T₁ _ _ hT₁ (by dsimp [m11_of] at *; linarith)
          · exact hOrigEq_of_mass b₁ T₂ _ _ hT₂ (by dsimp [n1_of] at *; linarith)
        · have zB1 : z_vec B₁ = 0 := hz_vec.2.2 B₁ (by rw [hf]; simp [Ne.symm h01, h13, h14, h15])
          have zB2 : z_vec B₂ = 0 := hz_vec.2.2 B₂ (by rw [hf]; simp [Ne.symm h02, h23, h24, h25])
          have hm10z : m10_of z_vec = 0 := by dsimp [m10_of]; rw [zB1, zero_mul]
          have hn0z  : n0_of z_vec  = 0 := by dsimp [n0_of]; rw [zB2, zero_mul]
          rcases hv_τ3 (by linarith) with ⟨sB1, sB2⟩
          have hm10s : m10_of (σ_inv (L_carr z_vec)) = 0 := by dsimp [m10_of]; rw [sB1, zero_mul]
          have hn0s  : n0_of (σ_inv (L_carr z_vec))  = 0 := by dsimp [n0_of]; rw [sB2, zero_mul]
          intro z hzS; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with h | h | h | h | h | h <;> rw [h]
          · exact hCutEq_of_mass a₀ b₀ B₀ _ _ hB₀ (by dsimp [m00_of] at *; linarith)
          · rw [sB1, zB1]
          · rw [sB2, zB2]
          · exact hCutEq_of_mass a₀ b₁ T₀ _ _ hT₀ (by dsimp [m01_of] at *; linarith)
          · exact hCutEq_of_mass a₁ b₁ T₁ _ _ hT₁ (by dsimp [m11_of] at *; linarith)
          · exact hOrigEq_of_mass b₁ T₂ _ _ hT₂ (by dsimp [n1_of] at *; linarith)
      · intro w hw hcw
        rcases hSigma22 w hw hcw with ⟨hLw, hv_τ1, hv_τ2, hv_τ3⟩
        refine ⟨hLw, ?_⟩
        rcases le_total (w a₀ * p_fn a₀ + w a₁ * p_fn a₁) (w b₀ * q_fn b₀) with hhi | hlo1
        · rcases hv_τ1 hhi with ⟨sT0, sT1⟩
          refine ⟨kstOrientFix (B₀, B₁, B₂, T₂) posPar,
            by rw [hEm]; simp [kstPrism3], ?_⟩
          rw [hOrientFinset]
          refine hMkSimp (zhTetFinset t) S_loc {B₀, B₁, B₂, T₂} w hw hLw hInS ?_
          intro z hzS hzf; dsimp [S_loc] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
          rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
            first | exact sT0 | exact sT1 | (exfalso; apply hzf; simp)
        · rcases le_total (w a₀ * p_fn a₀) (w b₀ * q_fn b₀) with hmid | hlo0
          · rcases hv_τ2 ⟨hmid, hlo1⟩ with ⟨sT0, sB2⟩
            refine ⟨kstOrientFix (B₀, B₁, T₂, T₁) posPar,
              by rw [hEm]; simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            refine hMkSimp (zhTetFinset t) S_loc {B₀, B₁, T₂, T₁} w hw hLw hInS ?_
            intro z hzS hzf; dsimp [S_loc] at hzS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
            rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
              first | exact sT0 | exact sB2 | (exfalso; apply hzf; simp)
          · rcases hv_τ3 hlo0 with ⟨sB1, sB2⟩
            refine ⟨kstOrientFix (B₀, T₀, T₁, T₂) posPar,
              by rw [hEm]; simp [kstPrism3], ?_⟩
            rw [hOrientFinset]
            refine hMkSimp (zhTetFinset t) S_loc {B₀, T₀, T₁, T₂} w hw hLw hInS ?_
            intro z hzS hzf; dsimp [S_loc] at hzS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzS hzf
            rcases hzS with h | h | h | h | h | h <;> rw [h] at hzf ⊢ <;>
              first | exact sB1 | exact sB2 | (exfalso; apply hzf; simp)

  refine ⟨hNe_K₀, hNodup_K₀, hCard4_K₀, hNoOrph_K₀, ?_, ?_,
    ι_col₀, φ_buf, hInj_ιcol₀, hPush_comm, hAbove_Bbuf, hQbuf_sub, ht₀_mem,
    hPA_ψbuf, hCont_φbuf, hMaps_ψbuf, hMaps_φbuf, hLeft_buf, hRight_buf,
    hInter_buf, hAt0_buf⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    rcases hz₁ with ⟨τ₁, hτ₁_mem, hz₁_τ⟩
    rcases hz₂ with ⟨τ₂, hτ₂_mem, hz₂_τ⟩
    rcases List.mem_flatMap.mp hτ₁_mem with ⟨t₁, ht₁, hτ₁_em⟩
    rcases List.mem_flatMap.mp hτ₂_mem with ⟨t₂, ht₂, hτ₂_em⟩
    have inv₁ := (hPerTet t₁ ht₁).1 τ₁ hτ₁_em z₁ hz₁_τ
    have inv₂ := (hPerTet t₂ ht₂).1 τ₂ hτ₂_em z₂ hz₂_τ
    change L_carr z₁ = L_carr z₂ at hEq
    rw [← inv₁, ← inv₂, hEq]
  · ext w
    constructor
    · rintro ⟨z_vec, hz_vec, rfl⟩
      exact hLcarr_forward z_vec hz_vec
    · rintro ⟨⟨t, ht, hw⟩, hcw⟩
      rcases (hPerTet t ht).2 w hw hcw with ⟨hLw, τ, hτ_em, hσ⟩
      exact ⟨σ_inv w, ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ_em⟩, hσ⟩, hLw⟩


theorem kst_combinatorial_faces_and_bdry_level : ∀ (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ),
      let u_PL : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ v : Fin K_raw.n, w v * u₀ v
      let K₀ := kstCutMan K_raw u₀ c
      let ι_carr := kstIotaCarr K_raw u₀ c
      (K_raw.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) →
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
        ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k) →
      (∀ v : Fin K_raw.n, u₀ v ≠ c) →
      (∀ v : Fin K_raw.n, c < u₀ v → IsPKSTFullStar24 K_raw m_of v) →
      (∀ f : Finset (Fin K₀.n), f.card = 3 → (∃ t ∈ K₀.tets, f ⊆ zhTetFinset t) →
        ((K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
         (K₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
        (K₀.isBdryFace f ↔ ∀ v ∈ f, kstIsCut K_raw u₀ c v = true)) ∧
      (∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = true →
        ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) ∧
      ι_carr '' K₀.bdryCarrier = {w ∈ K_raw.carrier | u_PL w = c} :=
by
  intro K_raw m_of u₀ c u_PL K₀ ι_carr hNodup_raw _hNoOrph_raw hTets_raw hc_reg hStar24_raw
  have hRaw_nodup : K_raw.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_raw
  have hCard4_raw : ∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 := fun t ht => (hTets_raw t ht).1

  
  have hSum_single : ∀ {α : Type} [DecidableEq α] {l : List α} {g : α → ℕ} {x₀ : α},
      l.Nodup → x₀ ∈ l → (∀ x ∈ l, x ≠ x₀ → g x = 0) → (l.map g).sum = g x₀ := by
    intro α _ l g x₀ hnd hx₀ hzero
    induction l with
    | nil => cases hx₀
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hhd_not, hnd_tl⟩
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hmem_tl
      · have htl0 : (tl.map g).sum = 0 := by
          apply List.sum_eq_zero
          intro n hn
          rcases List.mem_map.mp hn with ⟨x, hx_tl, rfl⟩
          exact hzero x (List.mem_cons_of_mem _ hx_tl) (fun h => hhd_not (h ▸ hx_tl))
        omega
      · have hhd0 : g hd = 0 :=
          hzero hd List.mem_cons_self (fun h => hhd_not (h ▸ hmem_tl))
        have ih_val := ih hnd_tl hmem_tl (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)
        omega

  have hSum_ind : ∀ {α : Type} {l : List α} {g : α → ℕ} {q : α → Bool},
      (∀ x ∈ l, g x = if q x then 1 else 0) →
      (l.map g).sum = (l.filter q).length := by
    intro α l g q hfg
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [hfg hd List.mem_cons_self, ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
      cases q hd
      · simp
      · simp [Nat.add_comm]

  have hCard3_sub4 : ∀ {α : Type} [DecidableEq α] {x₀ x₁ x₂ x₃ : α} {F : Finset α},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      F.card = 3 → F ⊆ ({x₀, x₁, x₂, x₃} : Finset α) →
      F = {x₀, x₁, x₂} ∨ F = {x₀, x₁, x₃} ∨ F = {x₀, x₂, x₃} ∨ F = {x₁, x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃ F h01 h02 h03 h12 h13 h23 hF3 hFsub
    let S₄ : Finset α := {x₀, x₁, x₂, x₃}
    have hS4_card : S₄.card = 4 := by
      dsimp [S₄]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]),
          Finset.card_singleton]
    have hnot_sub : ¬ S₄ ⊆ F := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨y, hyS, hyF⟩ := Finset.not_subset.mp hnot_sub
    have hsub_erase : F ⊆ S₄.erase y := Finset.subset_erase.mpr ⟨hFsub, hyF⟩
    have herase_card : (S₄.erase y).card = 3 := by
      rw [Finset.card_erase_of_mem hyS, hS4_card]
    have hFeq : F = S₄.erase y :=
      Finset.eq_of_subset_of_card_le hsub_erase (by omega)
    rw [hFeq]
    dsimp [S₄] at hyS ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
    rcases hyS with rfl | rfl | rfl | rfl
    · right; right; right
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Ne.symm h01, Or.inr (Or.inl rfl)⟩
        · exact ⟨Ne.symm h02, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Ne.symm h03, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; right; left
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨h01, Or.inl rfl⟩
        · exact ⟨Ne.symm h12, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Ne.symm h13, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; left
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨h02, Or.inl rfl⟩
        · exact ⟨h12, Or.inr (Or.inl rfl)⟩
        · exact ⟨Ne.symm h23, Or.inr (Or.inr (Or.inr rfl))⟩
    · left
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
      · rintro (rfl | rfl | rfl)
        · exact ⟨h03, Or.inl rfl⟩
        · exact ⟨h13, Or.inr (Or.inl rfl)⟩
        · exact ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩

  
  let zSub : PKSTZ3 → PKSTZ3 → PKSTZ3 := fun q m => (q.1 - m.1, q.2.1 - m.2.1, q.2.2 - m.2.2)
  have hzSub_inj : ∀ {q₁ q₂ m : PKSTZ3}, zSub q₁ m = zSub q₂ m → q₁ = q₂ := by
    intro q₁ q₂ m h
    have h1 : q₁.1 - m.1 = q₂.1 - m.1 := congrArg Prod.fst h
    have h2 : q₁.2.1 - m.2.1 = q₂.2.1 - m.2.1 := congrArg (fun p => p.2.1) h
    have h3 : q₁.2.2 - m.2.2 = q₂.2.2 - m.2.2 := congrArg (fun p => p.2.2) h
    exact Prod.ext (sub_left_inj.mp h1) (Prod.ext (sub_left_inj.mp h2) (sub_left_inj.mp h3))
  have hzSub_self : ∀ m : PKSTZ3, zSub m m = (0, 0, 0) := by
    rintro ⟨m₁, m₂, m₃⟩; simp [zSub]
  have hzSub_add : ∀ m d : PKSTZ3, zSub (pkstZAdd m d) m = d := by
    rintro ⟨m₁, m₂, m₃⟩ ⟨d₁, d₂, d₃⟩; simp [zSub, pkstZAdd]
  have hZAdd_assoc : ∀ m d e : PKSTZ3, pkstZAdd (pkstZAdd m d) e = pkstZAdd m (pkstZAdd d e) := by
    rintro ⟨m₁, m₂, m₃⟩ ⟨d₁, d₂, d₃⟩ ⟨e₁, e₂, e₃⟩
    simp only [pkstZAdd, add_assoc]
  have hKuhn_shift : ∀ (m d : PKSTZ3) (k : Fin 6),
      (pkstTetZFinset (pkstKuhnTet (pkstZAdd m d) k)).image (fun q => zSub q m) =
        pkstTetZFinset (pkstKuhnTet d k) := by
    intro m d k
    fin_cases k <;> simp [pkstKuhnTet, pkstTetZFinset, hZAdd_assoc, hzSub_add]

  have hRawFace2 : ∀ (U : Finset (Fin K_raw.n)),
      U.card = 3 → (∃ b ∈ U, c < u₀ b) → (∃ t ∈ K_raw.tets, U ⊆ zhTetFinset t) →
      (K_raw.tets.filter (fun t => decide (U ⊆ zhTetFinset t))).length = 2 := by
    have hOff_nodup :
        (pkstStar24Offsets.map (fun dk => pkstTetZFinset (pkstKuhnTet dk.1 dk.2))).Nodup := by
      decide
    have hOff_face2 :
        ∀ dk₀ ∈ pkstStar24Offsets,
          ∀ S ∈ (pkstTetZFinset (pkstKuhnTet dk₀.1 dk₀.2)).powersetCard 3,
            (0, 0, 0) ∈ S →
            (pkstStar24Offsets.filter (fun dk =>
              decide (S ⊆ pkstTetZFinset (pkstKuhnTet dk.1 dk.2)))).length = 2 := by
      decide
    intro U hU3 ⟨b_star, hb_U, hb_gt⟩ ⟨t₀, ht₀_mem, hU_sub₀⟩
    have hStar := hStar24_raw b_star hb_gt
    let φ : Fin K_raw.n → PKSTZ3 := fun u => zSub (m_of u) (m_of b_star)
    let St : Set (Fin K_raw.n) :=
      {u | ∃ t ∈ K_raw.tets, b_star ∈ zhTetFinset t ∧ u ∈ zhTetFinset t}
    have hInj_φ : Set.InjOn φ St := by
      intro u₁ hu₁ u₂ hu₂ hφ
      exact hStar.1 u₁ u₂ hu₁ hu₂ (hzSub_inj hφ)
    have hMap_tet : ∀ {t} {dk : PKSTZ3 × Fin 6},
        pkstMapTet m_of t = pkstKuhnTet (pkstZAdd (m_of b_star) dk.1) dk.2 →
        (zhTetFinset t).image φ = pkstTetZFinset (pkstKuhnTet dk.1 dk.2) := by
      intro t dk hmt
      have h1 : (zhTetFinset t).image m_of = pkstTetZFinset (pkstMapTet m_of t) := by
        simp [zhTetFinset, pkstTetZFinset, pkstMapTet]
      have h2 : (zhTetFinset t).image φ =
          ((zhTetFinset t).image m_of).image (fun q => zSub q (m_of b_star)) := by
        rw [Finset.image_image]; rfl
      rw [h2, h1, hmt, hKuhn_shift]
    have hU_St : (U : Set (Fin K_raw.n)) ⊆ St :=
      fun u hu => ⟨t₀, ht₀_mem, hU_sub₀ hb_U, hU_sub₀ hu⟩
    let S : Finset PKSTZ3 := U.image φ
    have hS3 : S.card = 3 := by
      rw [Finset.card_image_of_injOn (hInj_φ.mono hU_St), hU3]
    have h0_S : (0, 0, 0) ∈ S := by
      rw [← hzSub_self (m_of b_star)]
      exact Finset.mem_image_of_mem φ hb_U
    obtain ⟨dk₀, hdk₀_mem, hdk₀_map⟩ := hStar.2.1 t₀ ht₀_mem (hU_sub₀ hb_U)
    have hS_sub₀ : S ⊆ pkstTetZFinset (pkstKuhnTet dk₀.1 dk₀.2) := by
      rw [← hMap_tet hdk₀_map]
      exact Finset.image_subset_image hU_sub₀
    let L_off := pkstStar24Offsets.filter (fun dk =>
      decide (S ⊆ pkstTetZFinset (pkstKuhnTet dk.1 dk.2)))
    have hLoff_len : L_off.length = 2 :=
      hOff_face2 dk₀ hdk₀_mem S (Finset.mem_powersetCard.mpr ⟨hS_sub₀, hS3⟩) h0_S
    let L_raw := K_raw.tets.filter (fun t => decide (U ⊆ zhTetFinset t))
    have hLraw_nd : L_raw.Nodup := hRaw_nodup.filter _
    have hLoff_nd : L_off.Nodup := (List.Nodup.of_map _ hOff_nodup).filter _
    let Ψ := fun t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n => (zhTetFinset t).image φ
    let Ω := fun dk : PKSTZ3 × Fin 6 => pkstTetZFinset (pkstKuhnTet dk.1 dk.2)
    have hInj_Ω : Set.InjOn Ω (L_off.toFinset : Set (PKSTZ3 × Fin 6)) := by
      intro dk₁ h₁ dk₂ h₂ hEq
      have hm₁ : dk₁ ∈ pkstStar24Offsets := (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
      have hm₂ : dk₂ ∈ pkstStar24Offsets := (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
      exact List.inj_on_of_nodup_map hOff_nodup hm₁ hm₂ hEq
    have hInj_Ψ : Set.InjOn Ψ (L_raw.toFinset : Set _) := by
      intro t₁ h₁ t₂ h₂ hEq
      rcases List.mem_filter.mp (List.mem_toFinset.mp h₁) with ⟨ht₁, hsub₁_dec⟩
      rcases List.mem_filter.mp (List.mem_toFinset.mp h₂) with ⟨ht₂, hsub₂_dec⟩
      have hsub₁ : U ⊆ zhTetFinset t₁ := of_decide_eq_true hsub₁_dec
      have hsub₂ : U ⊆ zhTetFinset t₂ := of_decide_eq_true hsub₂_dec
      have hSt₁ : (zhTetFinset t₁ : Set _) ⊆ St := fun u hu => ⟨t₁, ht₁, hsub₁ hb_U, hu⟩
      have hSt₂ : (zhTetFinset t₂ : Set _) ⊆ St := fun u hu => ⟨t₂, ht₂, hsub₂ hb_U, hu⟩
      have hfeq : zhTetFinset t₁ = zhTetFinset t₂ := by
        change (zhTetFinset t₁).image φ = (zhTetFinset t₂).image φ at hEq
        ext u
        constructor
        · intro hu
          have hmem : φ u ∈ (zhTetFinset t₂).image φ := by
            rw [← hEq]; exact Finset.mem_image_of_mem φ hu
          rcases Finset.mem_image.mp hmem with ⟨u', hu', hφu⟩
          exact (hInj_φ (hSt₂ hu') (hSt₁ hu) hφu) ▸ hu'
        · intro hu
          have hmem : φ u ∈ (zhTetFinset t₁).image φ := by
            rw [hEq]; exact Finset.mem_image_of_mem φ hu
          rcases Finset.mem_image.mp hmem with ⟨u', hu', hφu⟩
          exact (hInj_φ (hSt₁ hu') (hSt₂ hu) hφu) ▸ hu'
      exact List.inj_on_of_nodup_map hNodup_raw ht₁ ht₂ hfeq
    have hImg_eq : L_raw.toFinset.image Ψ = L_off.toFinset.image Ω := by
      ext X
      simp only [Finset.mem_image, List.mem_toFinset, L_raw, L_off, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ⟨ht, hU_t⟩, rfl⟩
        obtain ⟨dk, hdk, hmt⟩ := hStar.2.1 t ht (hU_t hb_U)
        have hΨΩ : Ψ t = Ω dk := hMap_tet hmt
        refine ⟨dk, ⟨hdk, ?_⟩, hΨΩ.symm⟩
        change S ⊆ Ω dk
        rw [← hΨΩ]
        exact Finset.image_subset_image hU_t
      · rintro ⟨dk, ⟨hdk, hS_dk⟩, rfl⟩
        obtain ⟨t, ht, hb_t, hmt⟩ := hStar.2.2 dk hdk
        have hΨΩ : Ψ t = Ω dk := hMap_tet hmt
        refine ⟨t, ⟨ht, ?_⟩, hΨΩ⟩
        intro u hu
        have hφ_mem : φ u ∈ (zhTetFinset t).image φ := by
          change φ u ∈ Ψ t
          rw [hΨΩ]
          exact hS_dk (Finset.mem_image_of_mem φ hu)
        rcases Finset.mem_image.mp hφ_mem with ⟨u', hu', hφ_eq⟩
        have hu'_St : u' ∈ St := ⟨t, ht, hb_t, hu'⟩
        exact (hInj_φ hu'_St (hU_St hu) hφ_eq) ▸ hu'
    calc L_raw.length
        = L_raw.toFinset.card := (List.toFinset_card_of_nodup hLraw_nd).symm
      _ = (L_raw.toFinset.image Ψ).card := (Finset.card_image_of_injOn hInj_Ψ).symm
      _ = (L_off.toFinset.image Ω).card := by rw [hImg_eq]
      _ = L_off.toFinset.card := Finset.card_image_of_injOn hInj_Ω
      _ = L_off.length := List.toFinset_card_of_nodup hLoff_nd
      _ = 2 := hLoff_len

  
  let E_cut := kstCutEdges K_raw u₀ c
  let V_orig := kstOrigVerts K_raw u₀ c

  have hOrig_nodup : V_orig.Nodup := (List.nodup_finRange K_raw.n).filter _
  have hOrig_mem : ∀ v : Fin K_raw.n, v ∈ V_orig ↔ c < u₀ v := by
    intro v
    simp only [V_orig, kstOrigVerts, List.mem_filter, List.mem_finRange, true_and,
      @decide_eq_true_eq _ (Classical.propDecidable _)]

  have hCut_nodup : E_cut.Nodup := by
    have hPairs_nd : (((List.finRange K_raw.n).flatMap fun a =>
        (List.finRange K_raw.n).map fun b => (a, b))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => (List.nodup_finRange K_raw.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange K_raw.n).pairwise_of_forall_ne ?_
      intro a₁ _ a₂ _ hne
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    exact hPairs_nd.filter _

  have hCut_mem : ∀ ab : Fin K_raw.n × Fin K_raw.n,
      ab ∈ E_cut ↔ u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
        ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
    rintro ⟨a, b⟩
    simp only [E_cut, kstCutEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, @decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨⟨a, b, rfl⟩, h⟩

  have hFindFin_some : ∀ {α : Type} [DecidableEq α] {l : List α} {x : α} {i : Fin l.length},
      kstFindFin l x = some i → l[i.val]'i.isLt = x := by
    intro α _ l x i hfind
    unfold kstFindFin at hfind
    have hp := List.find?_some hfind
    exact beq_iff_eq.mp hp

  have hFindFin_of_mem : ∀ {α : Type} [DecidableEq α] {l : List α} {x : α},
      x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i ∧ l[i.val]'i.isLt = x := by
    intro α _ l x hx
    rcases h : kstFindFin l x with _ | i
    · exfalso
      unfold kstFindFin at h
      have hnone := List.find?_eq_none.mp h
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      exact hnone ⟨k, hk⟩ (List.mem_finRange _) (beq_iff_eq.mpr hget)
    · exact ⟨i, rfl, hFindFin_some h⟩

  let N₀ : ℕ := kstNumVerts K_raw u₀ c
  let tets₀ := K_raw.tets.flatMap (kstEmitTets K_raw u₀ c)
  let isBdry₀ := fun f : Finset (Fin N₀) =>
    f.card = 3 ∧ (tets₀.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1
  let bdryCarr₀ : Set (Fin N₀ → ℝ) :=
    {w | ∃ f : Finset (Fin N₀), isBdry₀ f ∧ w ∈ zhSimplexCarrier N₀ f}
  let ι_lin : (Fin N₀ → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) :=
    Fintype.linearCombination ℝ (kstVertCarrier K_raw u₀ c)

  have hN₀_eq : N₀ = E_cut.length + V_orig.length := rfl

  let suppRaw : Fin N₀ → Finset (Fin K_raw.n) := fun z =>
    if h : z.val < E_cut.length then
      let ab := E_cut[z.val]'h
      {ab.1, ab.2}
    else
      have h' : z.val - E_cut.length < V_orig.length := by
        have hz := z.isLt
        omega
      {V_orig[z.val - E_cut.length]'h'}

  have hPair_eq : ∀ {a₁ b₁ a₂ b₂ : Fin K_raw.n},
      u₀ a₁ < c → c < u₀ b₁ → u₀ a₂ < c → c < u₀ b₂ →
      (({a₁, b₁} : Finset (Fin K_raw.n)) = {a₂, b₂} ↔ a₁ = a₂ ∧ b₁ = b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
    constructor
    · intro heq
      have hm1 : a₁ ∈ ({a₂, b₂} : Finset (Fin K_raw.n)) := heq ▸ by simp
      have hm2 : b₁ ∈ ({a₂, b₂} : Finset (Fin K_raw.n)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl
      · rcases hm2 with rfl | rfl
        · linarith
        · exact ⟨rfl, rfl⟩
      · linarith
    · rintro ⟨rfl, rfl⟩; rfl

  have hPair_ne_sing : ∀ {a b d : Fin K_raw.n},
      u₀ a < c → c < u₀ b → ({a, b} : Finset (Fin K_raw.n)) ≠ {d} := by
    intro a b d ha hb heq
    have hab_ne : a ≠ b := fun h => by subst h; linarith
    have hc1 : ({a, b} : Finset (Fin K_raw.n)).card = 2 := Finset.card_pair hab_ne
    rw [heq, Finset.card_singleton] at hc1
    omega

  have hSing_ne_pair : ∀ {d a b : Fin K_raw.n},
      u₀ a < c → c < u₀ b → ({d} : Finset (Fin K_raw.n)) ≠ {a, b} :=
    fun ha hb h => hPair_ne_sing ha hb h.symm

  have hCutIdx_some : ∀ {ab : Fin K_raw.n × Fin K_raw.n} {z : Fin N₀},
      kstCutIdx K_raw u₀ c ab = some z →
      ∃ hlt : z.val < E_cut.length,
        E_cut[z.val]'hlt = ab ∧ kstIsCut K_raw u₀ c z = true ∧ suppRaw z = {ab.1, ab.2} := by
    intro ab z hidx
    unfold kstCutIdx at hidx
    rcases hfind : kstFindFin E_cut ab with _ | i
    · dsimp [E_cut] at hfind; rw [hfind] at hidx; cases hidx
    · dsimp [E_cut] at hfind; rw [hfind] at hidx
      injection hidx with hz
      have hz_val : z.val = i.val := by rw [← hz]
      have hlt : z.val < E_cut.length := by rw [hz_val]; exact i.isLt
      have hget : E_cut[z.val]'hlt = ab := by
        have := hFindFin_some hfind
        simpa only [hz_val] using this
      refine ⟨hlt, hget, decide_eq_true hlt, ?_⟩
      dsimp only [suppRaw]
      simp only [hlt, ↓reduceDIte, hget]

  have hCutIdx_of_mem : ∀ {ab : Fin K_raw.n × Fin K_raw.n},
      ab ∈ E_cut →
      ∃ z : Fin N₀, kstCutIdx K_raw u₀ c ab = some z ∧
        kstIsCut K_raw u₀ c z = true ∧ suppRaw z = {ab.1, ab.2} := by
    intro ab hab
    obtain ⟨i, hfind, _⟩ := hFindFin_of_mem hab
    let z : Fin N₀ := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    have hidx : kstCutIdx K_raw u₀ c ab = some z := by
      unfold kstCutIdx; dsimp [E_cut] at hfind; rw [hfind]
    obtain ⟨_, _, hcut, hsupp⟩ := hCutIdx_some hidx
    exact ⟨z, hidx, hcut, hsupp⟩

  have hOrigIdx_some : ∀ {b : Fin K_raw.n} {z : Fin N₀},
      kstOrigIdx K_raw u₀ c b = some z →
      kstIsCut K_raw u₀ c z = false ∧ suppRaw z = {b} := by
    intro b z hidx
    unfold kstOrigIdx at hidx
    rcases hfind : kstFindFin V_orig b with _ | j
    · dsimp [V_orig] at hfind; rw [hfind] at hidx; cases hidx
    · dsimp [V_orig] at hfind; rw [hfind] at hidx
      injection hidx with hz
      have hz_val : z.val = E_cut.length + j.val := by rw [← hz]
      have hnot_lt : ¬ (z.val < E_cut.length) := by omega
      have hget : V_orig[j.val]'j.isLt = b := hFindFin_some hfind
      refine ⟨decide_eq_false hnot_lt, ?_⟩
      dsimp only [suppRaw]
      simp only [hnot_lt, ↓reduceDIte]
      have hsub : z.val - E_cut.length = j.val := by omega
      congr 1
      simpa only [hsub] using hget

  have hOrigIdx_of_mem : ∀ {b : Fin K_raw.n},
      b ∈ V_orig →
      ∃ z : Fin N₀, kstOrigIdx K_raw u₀ c b = some z ∧
        kstIsCut K_raw u₀ c z = false ∧ suppRaw z = {b} := by
    intro b hb
    obtain ⟨j, hfind, _⟩ := hFindFin_of_mem hb
    let z : Fin N₀ := ⟨E_cut.length + j.val, Nat.add_lt_add_left j.isLt _⟩
    have hidx : kstOrigIdx K_raw u₀ c b = some z := by
      unfold kstOrigIdx; dsimp [V_orig] at hfind; rw [hfind]
    obtain ⟨hcut, hsupp⟩ := hOrigIdx_some hidx
    exact ⟨z, hidx, hcut, hsupp⟩

  have hIsCut_iff_card2 : ∀ z : Fin N₀,
      kstIsCut K_raw u₀ c z = true ↔ (suppRaw z).card = 2 := by
    intro z
    by_cases hlt : z.val < E_cut.length
    · have hcut : kstIsCut K_raw u₀ c z = true := decide_eq_true hlt
      have hab_mem : E_cut[z.val]'hlt ∈ E_cut := List.getElem_mem _
      rcases (hCut_mem _).mp hab_mem with ⟨ha, hb, _⟩
      have hne : (E_cut[z.val]'hlt).1 ≠ (E_cut[z.val]'hlt).2 := fun h => by rw [h] at ha; linarith
      have hcard : (suppRaw z).card = 2 := by
        dsimp only [suppRaw]; simp only [hlt, ↓reduceDIte]; exact Finset.card_pair hne
      simp [hcut, hcard]
    · have hcut : kstIsCut K_raw u₀ c z = false := decide_eq_false hlt
      have hcard : (suppRaw z).card = 1 := by
        dsimp only [suppRaw]; simp only [hlt, ↓reduceDIte]; exact Finset.card_singleton _
      simp [hcut, hcard]

  have hInj_suppRaw : Function.Injective suppRaw := by
    intro z₁ z₂ heq
    by_cases h₁ : z₁.val < E_cut.length <;> by_cases h₂ : z₂.val < E_cut.length
    · dsimp only [suppRaw] at heq
      simp only [h₁, h₂, ↓reduceDIte] at heq
      rcases (hCut_mem _).mp (List.getElem_mem h₁) with ⟨ha₁, hb₁, _⟩
      rcases (hCut_mem _).mp (List.getElem_mem h₂) with ⟨ha₂, hb₂, _⟩
      have hab_eq : E_cut[z₁.val]'h₁ = E_cut[z₂.val]'h₂ :=
        Prod.ext ((hPair_eq ha₁ hb₁ ha₂ hb₂).mp heq).1 ((hPair_eq ha₁ hb₁ ha₂ hb₂).mp heq).2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hCut_nodup).mp hab_eq)
    · exfalso
      have hc1 : (suppRaw z₁).card = 2 := (hIsCut_iff_card2 z₁).mp (decide_eq_true h₁)
      have hc2 : (suppRaw z₂).card = 1 := by
        dsimp only [suppRaw]; simp only [h₂, ↓reduceDIte]; exact Finset.card_singleton _
      rw [heq] at hc1
      omega
    · exfalso
      have hc1 : (suppRaw z₁).card = 1 := by
        dsimp only [suppRaw]; simp only [h₁, ↓reduceDIte]; exact Finset.card_singleton _
      have hc2 : (suppRaw z₂).card = 2 := (hIsCut_iff_card2 z₂).mp (decide_eq_true h₂)
      rw [heq] at hc1
      omega
    · dsimp only [suppRaw] at heq
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hv_eq := Finset.singleton_inj.mp heq
      have hidx_eq := (List.Nodup.getElem_inj_iff hOrig_nodup).mp hv_eq
      exact Fin.ext (by omega)

  have hOrientFix_finset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar
    · ext x; simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]; tauto
    · rfl

  let emitSupp := fun t_raw : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n =>
    (kstEmitTets K_raw u₀ c t_raw).map (fun τ => (zhTetFinset τ).image suppRaw)

  have hEmit_cases : ∀ t_raw ∈ K_raw.tets,
      ((∀ v ∈ zhTetFinset t_raw, u₀ v < c) ∧ kstEmitTets K_raw u₀ c t_raw = [] ∧ emitSupp t_raw = []) ∨
      (∃ b₀ b₁ b₂ b₃, b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ zhTetFinset t_raw = {b₀, b₁, b₂, b₃} ∧
        (∀ v ∈ zhTetFinset t_raw, c < u₀ v) ∧ emitSupp t_raw = [{{b₀}, {b₁}, {b₂}, {b₃}}]) ∨
      (∃ a₀ a₁ a₂ b, a₀ < a₁ ∧ a₁ < a₂ ∧ zhTetFinset t_raw = {a₀, a₁, a₂, b} ∧
        u₀ a₀ < c ∧ u₀ a₁ < c ∧ u₀ a₂ < c ∧ c < u₀ b ∧
        emitSupp t_raw = [{{a₀, b}, {a₁, b}, {a₂, b}, {b}}] ∧
        ∃ e₀ e₁ e₂ zb τ,
          kstEmitTets K_raw u₀ c t_raw = [τ] ∧
          zhTetFinset τ = {e₀, e₁, e₂, zb} ∧
          kstCutIdx K_raw u₀ c (a₀, b) = some e₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b) = some e₁ ∧
          kstCutIdx K_raw u₀ c (a₂, b) = some e₂ ∧
          kstOrigIdx K_raw u₀ c b = some zb) ∨
      (∃ a b₀ b₁ b₂, b₀ < b₁ ∧ b₁ < b₂ ∧ zhTetFinset t_raw = {a, b₀, b₁, b₂} ∧
        u₀ a < c ∧ c < u₀ b₀ ∧ c < u₀ b₁ ∧ c < u₀ b₂ ∧
        emitSupp t_raw =
          [{{a, b₀}, {a, b₁}, {a, b₂}, {b₂}},
           {{a, b₀}, {a, b₁}, {b₂}, {b₁}},
           {{a, b₀}, {b₀}, {b₁}, {b₂}}] ∧
        ∃ B₀ B₁ B₂ T₀ T₁ T₂ τ₁ τ₂ τ₃,
          kstEmitTets K_raw u₀ c t_raw = [τ₁, τ₂, τ₃] ∧
          zhTetFinset τ₁ = {B₀, B₁, B₂, T₂} ∧
          zhTetFinset τ₂ = {B₀, B₁, T₂, T₁} ∧
          zhTetFinset τ₃ = {B₀, T₀, T₁, T₂} ∧
          kstCutIdx K_raw u₀ c (a, b₀) = some B₀ ∧
          kstCutIdx K_raw u₀ c (a, b₁) = some B₁ ∧
          kstCutIdx K_raw u₀ c (a, b₂) = some B₂ ∧
          kstOrigIdx K_raw u₀ c b₀ = some T₀ ∧
          kstOrigIdx K_raw u₀ c b₁ = some T₁ ∧
          kstOrigIdx K_raw u₀ c b₂ = some T₂) ∨
      (∃ a₀ a₁ b₀ b₁, a₀ < a₁ ∧ b₀ < b₁ ∧ zhTetFinset t_raw = {a₀, a₁, b₀, b₁} ∧
        u₀ a₀ < c ∧ u₀ a₁ < c ∧ c < u₀ b₀ ∧ c < u₀ b₁ ∧
        emitSupp t_raw =
          [{{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}},
           {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}},
           {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}}] ∧
        ∃ B₀ B₁ B₂ T₀ T₁ T₂ τ₁ τ₂ τ₃,
          kstEmitTets K_raw u₀ c t_raw = [τ₁, τ₂, τ₃] ∧
          zhTetFinset τ₁ = {B₀, B₁, B₂, T₂} ∧
          zhTetFinset τ₂ = {B₀, B₁, T₂, T₁} ∧
          zhTetFinset τ₃ = {B₀, T₀, T₁, T₂} ∧
          kstCutIdx K_raw u₀ c (a₀, b₀) = some B₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b₀) = some B₁ ∧
          kstOrigIdx K_raw u₀ c b₀ = some B₂ ∧
          kstCutIdx K_raw u₀ c (a₀, b₁) = some T₀ ∧
          kstCutIdx K_raw u₀ c (a₁, b₁) = some T₁ ∧
          kstOrigIdx K_raw u₀ c b₁ = some T₂) := by
    intro t_raw ht_raw
    let s := zhTetFinset t_raw
    let A := (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ s ∧ u₀ v < c) (Classical.propDecidable _))
    let Bp := (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ s ∧ c < u₀ v) (Classical.propDecidable _))
    let emitMatch := fun (la lb : List (Fin K_raw.n)) =>
      let rawPar := kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2
      match la, lb with
      | [], [_, _, _, _] =>
          match kstOrigIdx K_raw u₀ c t_raw.1, kstOrigIdx K_raw u₀ c t_raw.2.1,
                kstOrigIdx K_raw u₀ c t_raw.2.2.1, kstOrigIdx K_raw u₀ c t_raw.2.2.2 with
          | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
          | _, _, _, _ => []
      | [a₀, a₁, a₂], [b] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
          match kstCutIdx K_raw u₀ c (a₀, b), kstCutIdx K_raw u₀ c (a₁, b),
                kstCutIdx K_raw u₀ c (a₂, b), kstOrigIdx K_raw u₀ c b with
          | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
          | _, _, _, _ => []
      | [a], [b₀, b₁, b₂] =>
          let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
          match kstCutIdx K_raw u₀ c (a, b₀), kstCutIdx K_raw u₀ c (a, b₁),
                kstCutIdx K_raw u₀ c (a, b₂),
                kstOrigIdx K_raw u₀ c b₀, kstOrigIdx K_raw u₀ c b₁, kstOrigIdx K_raw u₀ c b₂ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | [a₀, a₁], [b₀, b₁] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
          match kstCutIdx K_raw u₀ c (a₀, b₀), kstCutIdx K_raw u₀ c (a₁, b₀), kstOrigIdx K_raw u₀ c b₀,
                kstCutIdx K_raw u₀ c (a₀, b₁), kstCutIdx K_raw u₀ c (a₁, b₁), kstOrigIdx K_raw u₀ c b₁ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | _, _ => []
    have hEmit_eq : kstEmitTets K_raw u₀ c t_raw = emitMatch A Bp := rfl
    have hA_mem : ∀ v, v ∈ A ↔ v ∈ s ∧ u₀ v < c := by
      intro v; simp [A, List.mem_filter, List.mem_finRange, @decide_eq_true_eq _ (Classical.propDecidable _)]
    have hBp_mem : ∀ v, v ∈ Bp ↔ v ∈ s ∧ c < u₀ v := by
      intro v; simp [Bp, List.mem_filter, List.mem_finRange, @decide_eq_true_eq _ (Classical.propDecidable _)]
    have hA_pw : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange K_raw.n).filter _
    have hBp_pw : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange K_raw.n).filter _
    have hA_nd : A.Nodup := hA_pw.imp ne_of_lt
    have hBp_nd : Bp.Nodup := hBp_pw.imp ne_of_lt
    have hs_union : s = A.toFinset ∪ Bp.toFinset := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hA_mem, hBp_mem]
      constructor
      · intro hvs
        rcases lt_trichotomy (u₀ v) c with hlt | heq | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact absurd heq (hc_reg v)
        · exact Or.inr ⟨hvs, hgt⟩
      · rintro (⟨hvs, _⟩ | ⟨hvs, _⟩) <;> exact hvs
    have hDisj : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 := ((hA_mem v).mp (List.mem_toFinset.mp hvA)).2
      have h2 := ((hBp_mem v).mp (List.mem_toFinset.mp hvB)).2
      linarith
    have hLen : A.length + Bp.length = 4 := by
      have hc := hCard4_raw t_raw ht_raw
      dsimp [s] at hs_union
      rw [hs_union, Finset.card_union_of_disjoint hDisj,
          List.toFinset_card_of_nodup hA_nd, List.toFinset_card_of_nodup hBp_nd] at hc
      exact hc
    have hMkCut : ∀ {a b : Fin K_raw.n}, a ∈ A → b ∈ Bp →
        ∃ z : Fin N₀, kstCutIdx K_raw u₀ c (a, b) = some z ∧ suppRaw z = {a, b} := by
      intro a b ha hb
      rcases (hA_mem a).mp ha with ⟨has, hau⟩
      rcases (hBp_mem b).mp hb with ⟨hbs, hbu⟩
      have hab_mem : (a, b) ∈ E_cut := (hCut_mem (a, b)).mpr ⟨hau, hbu, t_raw, ht_raw, has, hbs⟩
      obtain ⟨z, hidx, _, hsupp⟩ := hCutIdx_of_mem hab_mem
      exact ⟨z, hidx, hsupp⟩
    have hMkOrig : ∀ {b : Fin K_raw.n}, b ∈ Bp →
        ∃ z : Fin N₀, kstOrigIdx K_raw u₀ c b = some z ∧ suppRaw z = {b} := by
      intro b hb
      have hbu := ((hBp_mem b).mp hb).2
      obtain ⟨z, hidx, _, hsupp⟩ := hOrigIdx_of_mem ((hOrig_mem b).mpr hbu)
      exact ⟨z, hidx, hsupp⟩
    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, As⟩⟩⟩⟩⟩
    · 
      rw [hA_eq] at hLen hs_union hEmit_eq
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, Bps⟩⟩⟩⟩⟩
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · rw [hBp_eq] at hBp_pw hs_union hMkOrig hEmit_eq
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hBp_pw
        rcases hBp_pw with ⟨hb0_lt, hb1_lt, hb2_lt, _⟩
        have hs_eq : s = {b₀, b₁, b₂, b₃} := by simpa using hs_union
        have hall_gt : ∀ v ∈ s, c < u₀ v := by
          intro v hv
          have hvBp : v ∈ ([b₀, b₁, b₂, b₃] : List _) := by
            rw [hs_eq] at hv; simpa using hv
          exact ((hBp_mem v).mp (hBp_eq ▸ hvBp)).2
        have ht0_Bp : t_raw.1 ∈ ([b₀, b₁, b₂, b₃] : List _) := by
          have : t_raw.1 ∈ s := by simp [s, zhTetFinset]
          rw [hs_eq] at this; simpa using this
        have ht1_Bp : t_raw.2.1 ∈ ([b₀, b₁, b₂, b₃] : List _) := by
          have : t_raw.2.1 ∈ s := by simp [s, zhTetFinset]
          rw [hs_eq] at this; simpa using this
        have ht2_Bp : t_raw.2.2.1 ∈ ([b₀, b₁, b₂, b₃] : List _) := by
          have : t_raw.2.2.1 ∈ s := by simp [s, zhTetFinset]
          rw [hs_eq] at this; simpa using this
        have ht3_Bp : t_raw.2.2.2 ∈ ([b₀, b₁, b₂, b₃] : List _) := by
          have : t_raw.2.2.2 ∈ s := by simp [s, zhTetFinset]
          rw [hs_eq] at this; simpa using this
        obtain ⟨z₀, hz₀, hsz₀⟩ := hMkOrig ht0_Bp
        obtain ⟨z₁, hz₁, hsz₁⟩ := hMkOrig ht1_Bp
        obtain ⟨z₂, hz₂, hsz₂⟩ := hMkOrig ht2_Bp
        obtain ⟨z₃, hz₃, hsz₃⟩ := hMkOrig ht3_Bp
        have hemit04 : kstEmitTets K_raw u₀ c t_raw = [(z₀, z₁, z₂, z₃)] := by
          rw [hEmit_eq]; dsimp only [emitMatch]; rw [hz₀, hz₁, hz₂, hz₃]
        right; left
        refine ⟨b₀, b₁, b₂, b₃, hb0_lt b₁ (Or.inl rfl), hb1_lt b₂ (Or.inl rfl), hb2_lt b₃ rfl,
          hs_eq, hall_gt, ?_⟩
        dsimp [emitSupp]
        rw [hemit04]
        simp only [List.map_cons, List.map_nil]
        congr 1
        have himg1 : (zhTetFinset (z₀, z₁, z₂, z₃)).image suppRaw =
            s.image (fun v => ({v} : Finset (Fin K_raw.n))) := by
          dsimp [zhTetFinset, s]
          simp only [Finset.image_insert, Finset.image_singleton, hsz₀, hsz₁, hsz₂, hsz₃]
        rw [himg1, hs_eq]
        simp
      · simp [hBp_eq] at hLen
    · 
      rw [hA_eq] at hLen hs_union hMkCut hEmit_eq
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, Bps⟩⟩⟩⟩
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · rw [hBp_eq] at hBp_pw hs_union hMkCut hMkOrig hEmit_eq
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hBp_pw
        rcases hBp_pw with ⟨hb0_lt, hb1_lt, _⟩
        have hs_eq : s = {a₀, b₀, b₁, b₂} := by
          ext v; rw [hs_union]
          simp only [List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
        have ha₀_lt : u₀ a₀ < c := ((hA_mem a₀).mp (by simp [hA_eq])).2
        have hb₀_gt : c < u₀ b₀ := ((hBp_mem b₀).mp (by simp [hBp_eq])).2
        have hb₁_gt : c < u₀ b₁ := ((hBp_mem b₁).mp (by simp [hBp_eq])).2
        have hb₂_gt : c < u₀ b₂ := ((hBp_mem b₂).mp (by simp [hBp_eq])).2
        obtain ⟨B₀, hB₀, hsB₀⟩ := hMkCut (a := a₀) (b := b₀) (by simp) (by simp)
        obtain ⟨B₁, hB₁, hsB₁⟩ := hMkCut (a := a₀) (b := b₁) (by simp) (by simp)
        obtain ⟨B₂, hB₂, hsB₂⟩ := hMkCut (a := a₀) (b := b₂) (by simp) (by simp)
        obtain ⟨T₀, hT₀, hsT₀⟩ := hMkOrig (b := b₀) (by simp)
        obtain ⟨T₁, hT₁, hsT₁⟩ := hMkOrig (b := b₁) (by simp)
        obtain ⟨T₂, hT₂, hsT₂⟩ := hMkOrig (b := b₂) (by simp)
        let posPar13 := decide (kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2 =
          kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
        have hemit13 : kstEmitTets K_raw u₀ c t_raw =
            [kstOrientFix (B₀, B₁, B₂, T₂) posPar13,
             kstOrientFix (B₀, B₁, T₂, T₁) posPar13,
             kstOrientFix (B₀, T₀, T₁, T₂) posPar13] := by
          rw [hEmit_eq]; dsimp only [emitMatch]; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]; rfl
        have hesupp13 : emitSupp t_raw =
            [{{a₀, b₀}, {a₀, b₁}, {a₀, b₂}, {b₂}},
             {{a₀, b₀}, {a₀, b₁}, {b₂}, {b₁}},
             {{a₀, b₀}, {b₀}, {b₁}, {b₂}}] := by
          dsimp only [emitSupp]
          rw [hemit13]
          simp only [List.map_cons, List.map_nil, hOrientFix_finset]
          simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
            hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        right; right; right; left
        exact ⟨a₀, b₀, b₁, b₂, hb0_lt b₁ (Or.inl rfl), hb1_lt b₂ rfl, hs_eq,
          ha₀_lt, hb₀_gt, hb₁_gt, hb₂_gt, hesupp13, B₀, B₁, B₂, T₀, T₁, T₂,
          kstOrientFix (B₀, B₁, B₂, T₂) posPar13,
          kstOrientFix (B₀, B₁, T₂, T₁) posPar13,
          kstOrientFix (B₀, T₀, T₁, T₂) posPar13,
          hemit13, hOrientFix_finset _ _, hOrientFix_finset _ _, hOrientFix_finset _ _,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂⟩
      · simp [hBp_eq] at hLen; omega
    · 
      rw [hA_eq] at hLen hA_pw hs_union hMkCut hEmit_eq
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, Bps⟩⟩⟩
      · simp [hBp_eq] at hLen
      · simp [hBp_eq] at hLen
      · rw [hBp_eq] at hBp_pw hs_union hMkCut hMkOrig hEmit_eq
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hA_pw hBp_pw
        have hs_eq : s = {a₀, a₁, b₀, b₁} := by
          ext v; rw [hs_union]
          simp only [List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
        have ha₀_lt : u₀ a₀ < c := ((hA_mem a₀).mp (by simp [hA_eq])).2
        have ha₁_lt : u₀ a₁ < c := ((hA_mem a₁).mp (by simp [hA_eq])).2
        have hb₀_gt : c < u₀ b₀ := ((hBp_mem b₀).mp (by simp [hBp_eq])).2
        have hb₁_gt : c < u₀ b₁ := ((hBp_mem b₁).mp (by simp [hBp_eq])).2
        obtain ⟨B₀, hB₀, hsB₀⟩ := hMkCut (a := a₀) (b := b₀) (by simp) (by simp)
        obtain ⟨B₁, hB₁, hsB₁⟩ := hMkCut (a := a₁) (b := b₀) (by simp) (by simp)
        obtain ⟨B₂, hB₂, hsB₂⟩ := hMkOrig (b := b₀) (by simp)
        obtain ⟨T₀, hT₀, hsT₀⟩ := hMkCut (a := a₀) (b := b₁) (by simp) (by simp)
        obtain ⟨T₁, hT₁, hsT₁⟩ := hMkCut (a := a₁) (b := b₁) (by simp) (by simp)
        obtain ⟨T₂, hT₂, hsT₂⟩ := hMkOrig (b := b₁) (by simp)
        let posPar22 := decide (kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
        have hemit22 : kstEmitTets K_raw u₀ c t_raw =
            [kstOrientFix (B₀, B₁, B₂, T₂) posPar22,
             kstOrientFix (B₀, B₁, T₂, T₁) posPar22,
             kstOrientFix (B₀, T₀, T₁, T₂) posPar22] := by
          rw [hEmit_eq]; dsimp only [emitMatch]; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]; rfl
        have hesupp22 : emitSupp t_raw =
            [{{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}},
             {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}},
             {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}}] := by
          dsimp only [emitSupp]
          rw [hemit22]
          simp only [List.map_cons, List.map_nil, hOrientFix_finset]
          simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
            hsB₀, hsB₁, hsB₂, hsT₀, hsT₁, hsT₂]
        right; right; right; right
        exact ⟨a₀, a₁, b₀, b₁, hA_pw.1 a₁ rfl, hBp_pw.1 b₁ rfl, hs_eq,
          ha₀_lt, ha₁_lt, hb₀_gt, hb₁_gt, hesupp22, B₀, B₁, B₂, T₀, T₁, T₂,
          kstOrientFix (B₀, B₁, B₂, T₂) posPar22,
          kstOrientFix (B₀, B₁, T₂, T₁) posPar22,
          kstOrientFix (B₀, T₀, T₁, T₂) posPar22,
          hemit22, hOrientFix_finset _ _, hOrientFix_finset _ _, hOrientFix_finset _ _,
          hB₀, hB₁, hB₂, hT₀, hT₁, hT₂⟩
      · simp [hBp_eq] at hLen; omega
    · 
      rw [hA_eq] at hLen hA_pw hs_union hMkCut hEmit_eq
      rcases hBp_eq : Bp with _ | ⟨b, _ | ⟨b₁, Bps⟩⟩
      · simp [hBp_eq] at hLen
      · rw [hBp_eq] at hs_union hMkCut hMkOrig hEmit_eq
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hA_pw
        rcases hA_pw with ⟨ha0_lt, ha1_lt, _⟩
        have hs_eq : s = {a₀, a₁, a₂, b} := by
          ext v; rw [hs_union]
          simp only [List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
        have ha₀_lt : u₀ a₀ < c := ((hA_mem a₀).mp (by simp [hA_eq])).2
        have ha₁_lt : u₀ a₁ < c := ((hA_mem a₁).mp (by simp [hA_eq])).2
        have ha₂_lt : u₀ a₂ < c := ((hA_mem a₂).mp (by simp [hA_eq])).2
        have hb_gt : c < u₀ b := ((hBp_mem b).mp (by simp [hBp_eq])).2
        obtain ⟨e₀, he₀, hse₀⟩ := hMkCut (a := a₀) (b := b) (by simp) (by simp)
        obtain ⟨e₁, he₁, hse₁⟩ := hMkCut (a := a₁) (b := b) (by simp) (by simp)
        obtain ⟨e₂, he₂, hse₂⟩ := hMkCut (a := a₂) (b := b) (by simp) (by simp)
        obtain ⟨zb, hzb, hszb⟩ := hMkOrig (b := b) (by simp)
        let posPar31 := decide (kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2 =
          kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
        have hemit31 : kstEmitTets K_raw u₀ c t_raw = [kstOrientFix (e₀, e₁, e₂, zb) posPar31] := by
          rw [hEmit_eq]; dsimp only [emitMatch]; rw [he₀, he₁, he₂, hzb]
        have hesupp31 : emitSupp t_raw = [{{a₀, b}, {a₁, b}, {a₂, b}, {b}}] := by
          dsimp only [emitSupp]
          rw [hemit31]
          simp only [List.map_cons, List.map_nil, hOrientFix_finset]
          simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton, hse₀, hse₁, hse₂, hszb]
        right; right; left
        exact ⟨a₀, a₁, a₂, b, ha0_lt a₁ (Or.inl rfl), ha1_lt a₂ rfl, hs_eq,
          ha₀_lt, ha₁_lt, ha₂_lt, hb_gt, hesupp31, e₀, e₁, e₂, zb,
          kstOrientFix (e₀, e₁, e₂, zb) posPar31, hemit31, hOrientFix_finset _ _,
          he₀, he₁, he₂, hzb⟩
      · simp [hBp_eq] at hLen; omega
    · 
      rw [hA_eq] at hLen hs_union hEmit_eq
      rcases hBp_eq : Bp with _ | ⟨b₀, Bps⟩
      · rw [hBp_eq] at hs_union hEmit_eq
        left
        have hall_lt : ∀ v ∈ s, u₀ v < c := by
          intro v hv
          rw [hs_union] at hv
          simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
          exact ((hA_mem v).mp (hA_eq ▸ hv)).2
        have hemit40 : kstEmitTets K_raw u₀ c t_raw = [] := by rw [hEmit_eq]
        exact ⟨hall_lt, hemit40, by dsimp [emitSupp]; rw [hemit40]; rfl⟩
      · simp [hBp_eq] at hLen
    · simp [hA_eq] at hLen; omega

  
  have hEmit_supp_sub : ∀ t_raw ∈ K_raw.tets, ∀ T ∈ emitSupp t_raw,
      T.biUnion id ⊆ zhTetFinset t_raw := by
    intro t_raw ht_raw T hT x hx
    rcases Finset.mem_biUnion.mp hx with ⟨σ, hσT, hxσ⟩
    dsimp only [id] at hxσ
    rcases hEmit_cases t_raw ht_raw with
      ⟨_, _, he⟩ |
      ⟨b₀, b₁, b₂, b₃, _, _, _, hs_eq, _, he⟩ |
      ⟨a₀, a₁, a₂, b, _, _, hs_eq, _, _, _, _, he, _⟩ |
      ⟨a, b₀, b₁, b₂, _, _, hs_eq, _, _, _, _, he, _⟩ |
      ⟨a₀, a₁, b₀, b₁, _, _, hs_eq, _, _, _, _, he, _⟩
    · rw [he] at hT; cases hT
    · rw [he] at hT; rw [hs_eq]
      simp only [List.mem_singleton] at hT; subst hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
      rcases hσT with rfl | rfl | rfl | rfl <;>
        { simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp }
    · rw [he] at hT; rw [hs_eq]
      simp only [List.mem_singleton] at hT; subst hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
      rcases hσT with rfl | rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
      · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
    · rw [he] at hT; rw [hs_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
    · rw [he] at hT; rw [hs_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hσT
        rcases hσT with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ; rcases hxσ with rfl | rfl <;> simp
        · simp only [Finset.mem_singleton] at hxσ; subst hxσ; simp

  let locF := fun (F : Finset (Finset (Fin K_raw.n)))
      (t_raw : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) =>
    ((emitSupp t_raw).filter (fun T => decide (F ⊆ T))).length

  have hGlob_eq : ∀ f : Finset (Fin N₀),
      (tets₀.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length =
        (K_raw.tets.map (locF (f.image suppRaw))).sum := by
    intro f
    dsimp only [tets₀]
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro t_raw _
    dsimp only [locF, emitSupp]
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro τ _
    dsimp only [Function.comp]
    rw [decide_eq_decide]
    exact (Finset.image_subset_image_iff hInj_suppRaw).symm

  have hLoc_zero_of_not_sub : ∀ {F : Finset (Finset (Fin K_raw.n))}
      {t_raw : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      t_raw ∈ K_raw.tets → ¬ (F.biUnion id ⊆ zhTetFinset t_raw) → locF F t_raw = 0 := by
    intro F t_raw ht_raw hnot_sub
    dsimp only [locF]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro T hT
    simp only [decide_eq_true_eq]
    intro hFT
    apply hnot_sub
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨σ, hσ, hxσ⟩
    exact hEmit_supp_sub t_raw ht_raw T hT (Finset.mem_biUnion.mpr ⟨σ, hFT hσ, hxσ⟩)

  have hGlob_of_U4 : ∀ {F : Finset (Finset (Fin K_raw.n))}
      {t_raw₀ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      t_raw₀ ∈ K_raw.tets → zhTetFinset t_raw₀ ⊆ F.biUnion id →
      (K_raw.tets.map (locF F)).sum = locF F t_raw₀ := by
    intro F t_raw₀ ht_raw₀ hsub4
    refine hSum_single hRaw_nodup ht_raw₀ ?_
    intro t_raw ht_raw hne
    refine hLoc_zero_of_not_sub ht_raw ?_
    intro hsub
    have h4₀ := hCard4_raw t_raw₀ ht_raw₀
    have h4 := hCard4_raw t_raw ht_raw
    have heq : zhTetFinset t_raw₀ = zhTetFinset t_raw :=
      Finset.eq_of_subset_of_card_le (hsub4.trans hsub) (by omega)
    exact hne (List.inj_on_of_nodup_map hNodup_raw ht_raw ht_raw₀ heq.symm)

  have hGlob_of_ind : ∀ {F : Finset (Finset (Fin K_raw.n))} {U : Finset (Fin K_raw.n)},
      U.card = 3 → (∃ b ∈ U, c < u₀ b) → (∃ t ∈ K_raw.tets, U ⊆ zhTetFinset t) →
      U ⊆ F.biUnion id →
      (∀ t_raw ∈ K_raw.tets, U ⊆ zhTetFinset t_raw → locF F t_raw = 1) →
      (K_raw.tets.map (locF F)).sum = 2 := by
    intro F U hU3 hex_b hex_t hUF hloc1
    have hsum_eq : (K_raw.tets.map (locF F)).sum =
        (K_raw.tets.filter (fun t => decide (U ⊆ zhTetFinset t))).length := by
      refine hSum_ind ?_
      intro t_raw ht_raw
      by_cases hU : U ⊆ zhTetFinset t_raw
      · rw [hloc1 t_raw ht_raw hU, decide_eq_true hU]; simp
      · have hnot : ¬ (F.biUnion id ⊆ zhTetFinset t_raw) := fun h => hU (hUF.trans h)
        rw [hLoc_zero_of_not_sub ht_raw hnot, decide_eq_false hU]; simp
    rw [hsum_eq, hRawFace2 U hU3 hex_b hex_t]

  have hShapeC1 : ∀ {w₀ w₁ w₂ : Fin K_raw.n}
      {t_raw₀ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      w₀ < w₁ → w₁ < w₂ → c < u₀ w₀ → c < u₀ w₁ → c < u₀ w₂ →
      t_raw₀ ∈ K_raw.tets → ({w₀, w₁, w₂} : Finset (Fin K_raw.n)) ⊆ zhTetFinset t_raw₀ →
      (K_raw.tets.map (locF ({{w₀}, {w₁}, {w₂}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
    intro w₀ w₁ w₂ t_raw₀ hw01 hw12 hu0 hu1 hu2 ht_raw₀ hU_sub₀
    have hw02 : w₀ < w₂ := lt_trans hw01 hw12
    let U : Finset (Fin K_raw.n) := {w₀, w₁, w₂}
    have hU3 : U.card = 3 := by
      dsimp [U]
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hw01, ne_of_lt hw02]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hw12]), Finset.card_singleton]
    refine hGlob_of_ind hU3 ⟨w₀, by simp [U], hu0⟩ ⟨t_raw₀, ht_raw₀, hU_sub₀⟩
      (by intro x hx; dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp) ?_
    intro t_raw ht_raw hU_sub
    have hw0_s : w₀ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw1_s : w₁ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw2_s : w₂ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    rcases hEmit_cases t_raw ht_raw with
      ⟨hall_lt, _, _⟩ |
      ⟨b₀, b₁, b₂, b₃, _, _, _, hs_eq, _, he⟩ |
      ⟨a₀, a₁, a₂, b, _, _, hs_eq, ha₀, ha₁, ha₂, _, _, _⟩ |
      ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, _, _, _, he, _⟩ |
      ⟨a₀, a₁, b₀, b₁, _, _, hs_eq, ha₀, ha₁, _, _, _, _⟩
    · linarith [hall_lt w₀ hw0_s]
    · dsimp only [locF]; rw [he]
      have hsubT : ({{w₀}, {w₁}, {w₂}} : Finset (Finset (Fin K_raw.n))) ⊆
          {{b₀}, {b₁}, {b₂}, {b₃}} := by
        rw [hs_eq] at hw0_s hw1_s hw2_s
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hw0_s hw1_s hw2_s ⊢
        exact ⟨hw0_s, hw1_s, hw2_s⟩
      simp [decide_eq_true hsubT]
    · exfalso
      rw [hs_eq] at hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_s hw1_s
      have hw0b : w₀ = b := by rcases hw0_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      have hw1b : w₁ = b := by rcases hw1_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      exact (ne_of_lt hw01) (hw0b.trans hw1b.symm)
    · dsimp only [locF]; rw [he]
      have hU_subB : U ⊆ ({b₀, b₁, b₂} : Finset (Fin K_raw.n)) := by
        intro x hx
        have hxs : x ∈ zhTetFinset t_raw := hU_sub hx
        rw [hs_eq] at hxs
        have hux : c < u₀ x := by
          dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxs ⊢
        rcases hxs with rfl | hrest
        · linarith
        · exact hrest
      have hB_le : ({b₀, b₁, b₂} : Finset (Fin K_raw.n)).card ≤ 3 := by
        calc ({b₀, b₁, b₂} : Finset (Fin K_raw.n)).card ≤ ({b₁, b₂} : Finset (Fin K_raw.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b₂} : Finset (Fin K_raw.n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      have hUB : U = {b₀, b₁, b₂} := Finset.eq_of_subset_of_card_le hU_subB (by omega)
      have hFB : ({{w₀}, {w₁}, {w₂}} : Finset (Finset (Fin K_raw.n))) = {{b₀}, {b₁}, {b₂}} := by
        have := congrArg (fun S : Finset (Fin K_raw.n) => S.image (fun v => ({v} : Finset (Fin K_raw.n)))) hUB
        simpa [U] using this
      rw [hFB]
      have hb02 : b₀ ≠ b₂ := ne_of_lt (lt_trans hb01 hb12)
      have hb01_ne : b₀ ≠ b₁ := ne_of_lt hb01
      have hn1 : ¬ (({{b₀}, {b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {a, b₂}, {b₂}}) := by
        intro hsub
        have hm : ({b₀} : Finset (Fin K_raw.n)) ∈ ({{a, b₀}, {a, b₁}, {a, b₂}, {b₂}} : Finset (Finset (Fin K_raw.n))) :=
          hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
        rcases hm with h | h | h | h
        · exact hSing_ne_pair ha (by have : b₀ ∈ U := by rw [hUB]; simp
                                     dsimp [U] at this; simp at this; rcases this with rfl | rfl | rfl <;> assumption) h
        · exact hSing_ne_pair ha (by have : b₁ ∈ U := by rw [hUB]; simp
                                     dsimp [U] at this; simp at this; rcases this with rfl | rfl | rfl <;> assumption) h
        · exact hSing_ne_pair ha (by have : b₂ ∈ U := by rw [hUB]; simp
                                     dsimp [U] at this; simp at this; rcases this with rfl | rfl | rfl <;> assumption) h
        · exact hb02 h
      have hb₀_gt : c < u₀ b₀ := by
        have : b₀ ∈ U := by rw [hUB]; simp
        dsimp [U] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hb₁_gt : c < u₀ b₁ := by
        have : b₁ ∈ U := by rw [hUB]; simp
        dsimp [U] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hn2 : ¬ (({{b₀}, {b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {b₂}, {b₁}}) := by
        intro hsub
        have hm : ({b₀} : Finset (Fin K_raw.n)) ∈ ({{a, b₀}, {a, b₁}, {b₂}, {b₁}} : Finset (Finset (Fin K_raw.n))) :=
          hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
        rcases hm with h | h | h | h
        · exact hSing_ne_pair ha hb₀_gt h
        · exact hSing_ne_pair ha hb₁_gt h
        · exact hb02 h
        · exact hb01_ne h
      simp [decide_eq_false hn1, decide_eq_false hn2]
    · exfalso
      have hU_subB : U ⊆ ({b₀, b₁} : Finset (Fin K_raw.n)) := by
        intro x hx
        have hxs : x ∈ zhTetFinset t_raw := hU_sub hx
        rw [hs_eq] at hxs
        have hux : c < u₀ x := by
          dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxs ⊢
        rcases hxs with rfl | rfl | hrest
        · linarith
        · linarith
        · exact hrest
      have hc1 := Finset.card_le_card hU_subB
      have hc2 : ({b₀, b₁} : Finset (Fin K_raw.n)).card ≤ 2 := Finset.card_le_two
      omega

  have hShapeC2 : ∀ {u₀' u₁' w : Fin K_raw.n}
      {t_raw₀ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      u₀' < u₁' → u₀ u₀' < c → u₀ u₁' < c → c < u₀ w →
      t_raw₀ ∈ K_raw.tets → ({u₀', u₁', w} : Finset (Fin K_raw.n)) ⊆ zhTetFinset t_raw₀ →
      (K_raw.tets.map (locF ({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
    intro u₀' u₁' w t_raw₀ hu01 hu0_lt hu1_lt hw_gt ht_raw₀ hU_sub₀
    let U : Finset (Fin K_raw.n) := {u₀', u₁', w}
    have hU3 : U.card = 3 := by
      dsimp [U]
      have h0w : u₀' ≠ w := fun h => by subst h; linarith
      have h1w : u₁' ≠ w := fun h => by subst h; linarith
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hu01, h0w]),
          Finset.card_insert_of_notMem (by simp [h1w]), Finset.card_singleton]
    refine hGlob_of_ind hU3 ⟨w, by simp [U], hw_gt⟩ ⟨t_raw₀, ht_raw₀, hU_sub₀⟩
      (by intro x hx; dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp) ?_
    intro t_raw ht_raw hU_sub
    have hu0_s : u₀' ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hu1_s : u₁' ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw_s : w ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    rcases hEmit_cases t_raw ht_raw with
      ⟨hall_lt, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hall_gt, _⟩ |
      ⟨a₀, a₁, a₂, b, _, _, hs_eq, ha₀, ha₁, ha₂, hb, he, _⟩ |
      ⟨a, b₀, b₁, b₂, _, _, hs_eq, _, hb₀, hb₁, hb₂, _, _⟩ |
      ⟨a₀, a₁, b₀, b₁, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, he, _⟩
    · linarith [hall_lt w hw_s]
    · linarith [hall_gt u₀' hu0_s]
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu0_s hu1_s hw_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_s hu1_s hw_s
      have hwb : w = b := by
        rcases hw_s with rfl | rfl | rfl | rfl
        · linarith
        · linarith
        · linarith
        · rfl
      subst hwb
      have hu0_a : u₀' = a₀ ∨ u₀' = a₁ ∨ u₀' = a₂ := by
        rcases hu0_s with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · linarith
      have hu1_a : u₁' = a₀ ∨ u₁' = a₁ ∨ u₁' = a₂ := by
        rcases hu1_s with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · linarith
      have hsubT : ({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w}, {a₁, w}, {a₂, w}, {w}} := by
        rcases hu0_a with rfl | rfl | rfl <;> rcases hu1_a with rfl | rfl | rfl <;>
          simp [Finset.insert_subset_iff]
      simp [decide_eq_true hsubT]
    · exfalso
      rw [hs_eq] at hu0_s hu1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_s hu1_s
      have h0a : u₀' = a := by rcases hu0_s with rfl | rfl | rfl | rfl; rfl; linarith; linarith; linarith
      have h1a : u₁' = a := by rcases hu1_s with rfl | rfl | rfl | rfl; rfl; linarith; linarith; linarith
      exact (ne_of_lt hu01) (h0a.trans h1a.symm)
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu0_s hu1_s hw_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_s hu1_s hw_s
      have hu_pair : u₀' = a₀ ∧ u₁' = a₁ := by
        have h0 : u₀' = a₀ ∨ u₀' = a₁ := by
          rcases hu0_s with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; linarith; linarith
        have h1 : u₁' = a₀ ∨ u₁' = a₁ := by
          rcases hu1_s with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; linarith; linarith
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · exact absurd rfl (ne_of_lt hu01)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hu01 ha01) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hu01)
      rcases hu_pair with ⟨rfl, rfl⟩
      have hw_pair : w = b₀ ∨ w = b₁ := by
        rcases hw_s with rfl | rfl | rfl | rfl; linarith; linarith; exact Or.inl rfl; exact Or.inr rfl
      have ha01_ne : u₀' ≠ u₁' := ne_of_lt hu01
      have hb01_ne : b₀ ≠ b₁ := ne_of_lt hb01
      rcases hw_pair with rfl | rfl
      · have hy1 : ({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u₀', w}, {u₁', w}, {w}, {b₁}} := by
          simp [Finset.insert_subset_iff]
        have hn2 : ¬ (({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u₀', w}, {u₁', w}, {b₁}, {u₁', b₁}}) := by
          intro hsub
          have hm : ({w} : Finset (Fin K_raw.n)) ∈ ({{u₀', w}, {u₁', w}, {b₁}, {u₁', b₁}} : Finset (Finset (Fin K_raw.n))) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha₀ hb₀ h
          · exact hSing_ne_pair ha₁ hb₀ h
          · exact hb01_ne h
          · exact hSing_ne_pair ha₁ hb₁ h
        have hn3 : ¬ (({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u₀', w}, {u₀', b₁}, {u₁', b₁}, {b₁}}) := by
          intro hsub
          have hm : ({w} : Finset (Fin K_raw.n)) ∈ ({{u₀', w}, {u₀', b₁}, {u₁', b₁}, {b₁}} : Finset (Finset (Fin K_raw.n))) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha₀ hb₀ h
          · exact hSing_ne_pair ha₀ hb₁ h
          · exact hSing_ne_pair ha₁ hb₁ h
          · exact hb01_ne h
        simp [decide_eq_true hy1, decide_eq_false hn2, decide_eq_false hn3]
      · have hn1 : ¬ (({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u₀', b₀}, {u₁', b₀}, {b₀}, {w}}) := by
          intro hsub
          have hm : ({u₀', w} : Finset (Fin K_raw.n)) ∈ ({{u₀', b₀}, {u₁', b₀}, {b₀}, {w}} : Finset (Finset (Fin K_raw.n))) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hb01_ne ((hPair_eq ha₀ hb₁ ha₀ hb₀).mp h).2.symm
          · exact ha01_ne ((hPair_eq ha₀ hb₁ ha₁ hb₀).mp h).1
          · exact hPair_ne_sing ha₀ hb₁ h
          · exact hPair_ne_sing ha₀ hb₁ h
        have hn2 : ¬ (({{u₀', w}, {u₁', w}, {w}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u₀', b₀}, {u₁', b₀}, {w}, {u₁', w}}) := by
          intro hsub
          have hm : ({u₀', w} : Finset (Fin K_raw.n)) ∈ ({{u₀', b₀}, {u₁', b₀}, {w}, {u₁', w}} : Finset (Finset (Fin K_raw.n))) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hb01_ne ((hPair_eq ha₀ hb₁ ha₀ hb₀).mp h).2.symm
          · exact ha01_ne ((hPair_eq ha₀ hb₁ ha₁ hb₀).mp h).1
          · exact hPair_ne_sing ha₀ hb₁ h
          · exact ha01_ne ((hPair_eq ha₀ hb₁ ha₁ hb₁).mp h).1
        simp [decide_eq_false hn1, decide_eq_false hn2]

  have hShapeC3 : ∀ {u w₀ w₁ : Fin K_raw.n}
      {t_raw₀ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      w₀ < w₁ → u₀ u < c → c < u₀ w₀ → c < u₀ w₁ →
      t_raw₀ ∈ K_raw.tets → ({u, w₀, w₁} : Finset (Fin K_raw.n)) ⊆ zhTetFinset t_raw₀ →
      (K_raw.tets.map (locF ({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
    intro u w₀ w₁ t_raw₀ hw01 hu_lt hw0_gt hw1_gt ht_raw₀ hU_sub₀
    let U : Finset (Fin K_raw.n) := {u, w₀, w₁}
    have hU3 : U.card = 3 := by
      dsimp [U]
      have huw0 : u ≠ w₀ := fun h => by subst h; linarith
      have huw1 : u ≠ w₁ := fun h => by subst h; linarith
      rw [Finset.card_insert_of_notMem (by simp [huw0, huw1]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hw01]), Finset.card_singleton]
    refine hGlob_of_ind hU3 ⟨w₀, by simp [U], hw0_gt⟩ ⟨t_raw₀, ht_raw₀, hU_sub₀⟩
      (by intro x hx; dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp) ?_
    intro t_raw ht_raw hU_sub
    have hu_s : u ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw0_s : w₀ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw1_s : w₁ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    rcases hEmit_cases t_raw ht_raw with
      ⟨hall_lt, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hall_gt, _⟩ |
      ⟨a₀, a₁, a₂, b, _, _, hs_eq, ha₀, ha₁, ha₂, _, _, _⟩ |
      ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂, he, _⟩ |
      ⟨a₀, a₁, b₀, b₁, _, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, he, _⟩
    · linarith [hall_lt w₀ hw0_s]
    · linarith [hall_gt u hu_s]
    · exfalso
      rw [hs_eq] at hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_s hw1_s
      have h0b : w₀ = b := by rcases hw0_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      have h1b : w₁ = b := by rcases hw1_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      exact (ne_of_lt hw01) (h0b.trans h1b.symm)
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu_s hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s hw0_s hw1_s
      have hua : u = a := by rcases hu_s with rfl | rfl | rfl | rfl; rfl; linarith; linarith; linarith
      subst hua
      have hw0_b : w₀ = b₀ ∨ w₀ = b₁ ∨ w₀ = b₂ := by
        rcases hw0_s with rfl | rfl | rfl | rfl; linarith; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hw1_b : w₁ = b₀ ∨ w₁ = b₁ ∨ w₁ = b₂ := by
        rcases hw1_s with rfl | rfl | rfl | rfl; linarith; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hcases : (w₀ = b₀ ∧ w₁ = b₁) ∨ (w₀ = b₀ ∧ w₁ = b₂) ∨ (w₀ = b₁ ∧ w₁ = b₂) := by
        rcases hw0_b with rfl | rfl | rfl <;> rcases hw1_b with rfl | rfl | rfl
        · exact absurd rfl (ne_of_lt hw01)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd (lt_trans hw01 hb01) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd (lt_trans hw01 hb02) (lt_irrefl _)
        · exact absurd (lt_trans hw01 hb12) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hn1 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, w₁}, {u, b₂}, {b₂}}) := by
          intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact hSing_ne_pair ha hb₂ h
          · exact (ne_of_lt hb02) h
        have hn2 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, w₁}, {b₂}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact (ne_of_lt hb02) h
          · exact (ne_of_lt hb01) h
        have hy3 : ({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {w₀}, {w₁}, {b₂}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_false hn1, decide_eq_false hn2, decide_eq_true hy3]
      · have hn1 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, b₁}, {u, w₁}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact hSing_ne_pair ha hb₂ h
          · exact (ne_of_lt hb02) h
        have hn2 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, b₁}, {w₁}, {b₁}}) := by
          intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact (ne_of_lt hb02) h
          · exact (ne_of_lt hb01) h
        have hy3 : ({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {w₀}, {b₁}, {w₁}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_false hn1, decide_eq_false hn2, decide_eq_true hy3]
      · have hn1 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, b₀}, {u, w₀}, {u, w₁}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact hSing_ne_pair ha hb₂ h
          · exact (ne_of_lt hb12) h
        have hy2 : ({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, b₀}, {u, w₀}, {w₁}, {w₀}} := by
          simp [Finset.insert_subset_iff]
        have hn3 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, b₀}, {b₀}, {w₀}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb01) ((hPair_eq ha hb₁ ha hb₀).mp h).2.symm
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
        simp [decide_eq_false hn1, decide_eq_true hy2, decide_eq_false hn3]
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu_s hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s hw0_s hw1_s
      have hw_pair : w₀ = b₀ ∧ w₁ = b₁ := by
        have h0 : w₀ = b₀ ∨ w₀ = b₁ := by
          rcases hw0_s with rfl | rfl | rfl | rfl; linarith; linarith; exact Or.inl rfl; exact Or.inr rfl
        have h1 : w₁ = b₀ ∨ w₁ = b₁ := by
          rcases hw1_s with rfl | rfl | rfl | rfl; linarith; linarith; exact Or.inl rfl; exact Or.inr rfl
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · exact absurd rfl (ne_of_lt hw01)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hw01 hb01) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
      rcases hw_pair with ⟨rfl, rfl⟩
      have hu_pair : u = a₀ ∨ u = a₁ := by
        rcases hu_s with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; linarith; linarith
      have hy1 : ({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {a₁, w₀}, {w₀}, {w₁}} := by
        rcases hu_pair with rfl | rfl <;> simp [Finset.insert_subset_iff]
      have hn2 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {a₁, w₀}, {w₁}, {a₁, w₁}}) := by
        intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
        rcases hm with h | h | h | h
        · exact hSing_ne_pair ha₀ hb₀ h
        · exact hSing_ne_pair ha₁ hb₀ h
        · exact (ne_of_lt hb01) h
        · exact hSing_ne_pair ha₁ hb₁ h
      have hn3 : ¬ (({{u, w₀}, {w₀}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {a₀, w₁}, {a₁, w₁}, {w₁}}) := by
        intro hsub; have hm := hsub (show ({w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
        rcases hm with h | h | h | h
        · exact hSing_ne_pair ha₀ hb₀ h
        · exact hSing_ne_pair ha₀ hb₁ h
        · exact hSing_ne_pair ha₁ hb₁ h
        · exact (ne_of_lt hb01) h
      simp [decide_eq_true hy1, decide_eq_false hn2, decide_eq_false hn3]

  have hShapeC4 : ∀ {u w₀ w₁ : Fin K_raw.n}
      {t_raw₀ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      w₀ < w₁ → u₀ u < c → c < u₀ w₀ → c < u₀ w₁ →
      t_raw₀ ∈ K_raw.tets → ({u, w₀, w₁} : Finset (Fin K_raw.n)) ⊆ zhTetFinset t_raw₀ →
      (K_raw.tets.map (locF ({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
    intro u w₀ w₁ t_raw₀ hw01 hu_lt hw0_gt hw1_gt ht_raw₀ hU_sub₀
    let U : Finset (Fin K_raw.n) := {u, w₀, w₁}
    have hU3 : U.card = 3 := by
      dsimp [U]
      have huw0 : u ≠ w₀ := fun h => by subst h; linarith
      have huw1 : u ≠ w₁ := fun h => by subst h; linarith
      rw [Finset.card_insert_of_notMem (by simp [huw0, huw1]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hw01]), Finset.card_singleton]
    refine hGlob_of_ind hU3 ⟨w₀, by simp [U], hw0_gt⟩ ⟨t_raw₀, ht_raw₀, hU_sub₀⟩
      (by intro x hx; dsimp [U] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp) ?_
    intro t_raw ht_raw hU_sub
    have hu_s : u ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw0_s : w₀ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    have hw1_s : w₁ ∈ zhTetFinset t_raw := hU_sub (by simp [U])
    rcases hEmit_cases t_raw ht_raw with
      ⟨hall_lt, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hall_gt, _⟩ |
      ⟨a₀, a₁, a₂, b, _, _, hs_eq, ha₀, ha₁, ha₂, _, _, _⟩ |
      ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂, he, _⟩ |
      ⟨a₀, a₁, b₀, b₁, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, he, _⟩
    · linarith [hall_lt w₀ hw0_s]
    · linarith [hall_gt u hu_s]
    · exfalso
      rw [hs_eq] at hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_s hw1_s
      have h0b : w₀ = b := by rcases hw0_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      have h1b : w₁ = b := by rcases hw1_s with rfl | rfl | rfl | rfl; linarith; linarith; linarith; rfl
      exact (ne_of_lt hw01) (h0b.trans h1b.symm)
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu_s hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s hw0_s hw1_s
      have hua : u = a := by rcases hu_s with rfl | rfl | rfl | rfl; rfl; linarith; linarith; linarith
      subst hua
      have hw0_b : w₀ = b₀ ∨ w₀ = b₁ ∨ w₀ = b₂ := by
        rcases hw0_s with rfl | rfl | rfl | rfl; linarith; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hw1_b : w₁ = b₀ ∨ w₁ = b₁ ∨ w₁ = b₂ := by
        rcases hw1_s with rfl | rfl | rfl | rfl; linarith; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hcases : (w₀ = b₀ ∧ w₁ = b₁) ∨ (w₀ = b₀ ∧ w₁ = b₂) ∨ (w₀ = b₁ ∧ w₁ = b₂) := by
        rcases hw0_b with rfl | rfl | rfl <;> rcases hw1_b with rfl | rfl | rfl
        · exact absurd rfl (ne_of_lt hw01)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd (lt_trans hw01 hb01) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd (lt_trans hw01 hb02) (lt_irrefl _)
        · exact absurd (lt_trans hw01 hb12) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hn1 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, w₁}, {u, b₂}, {b₂}}) := by
          intro hsub; have hm := hsub (show ({w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact hSing_ne_pair ha hb₂ h
          · exact (ne_of_lt hb12) h
        have hy2 : ({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, w₁}, {b₂}, {w₁}} := by
          simp [Finset.insert_subset_iff]
        have hn3 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {w₀}, {w₁}, {b₂}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb01) ((hPair_eq ha hb₁ ha hb₀).mp h).2.symm
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
        simp [decide_eq_false hn1, decide_eq_true hy2, decide_eq_false hn3]
      · have hn2 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, b₁}, {w₁}, {b₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb02) ((hPair_eq ha hb₂ ha hb₀).mp h).2.symm
          · exact (ne_of_lt hb12) ((hPair_eq ha hb₂ ha hb₁).mp h).2.symm
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
        have hn3 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {w₀}, {b₁}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb02) ((hPair_eq ha hb₂ ha hb₀).mp h).2.symm
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
        simp [decide_eq_false hn2, decide_eq_false hn3]
      · have hn2 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, b₀}, {u, w₀}, {w₁}, {w₀}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb02) ((hPair_eq ha hb₂ ha hb₀).mp h).2.symm
          · exact (ne_of_lt hb12) ((hPair_eq ha hb₂ ha hb₁).mp h).2.symm
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
        have hn3 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, b₀}, {b₀}, {w₀}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb02) ((hPair_eq ha hb₂ ha hb₀).mp h).2.symm
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
          · exact hPair_ne_sing ha hb₂ h
        simp [decide_eq_false hn2, decide_eq_false hn3]
    · dsimp only [locF]; rw [he]
      rw [hs_eq] at hu_s hw0_s hw1_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s hw0_s hw1_s
      have hw_pair : w₀ = b₀ ∧ w₁ = b₁ := by
        have h0 : w₀ = b₀ ∨ w₀ = b₁ := by
          rcases hw0_s with rfl | rfl | rfl | rfl; linarith; linarith; exact Or.inl rfl; exact Or.inr rfl
        have h1 : w₁ = b₀ ∨ w₁ = b₁ := by
          rcases hw1_s with rfl | rfl | rfl | rfl; linarith; linarith; exact Or.inl rfl; exact Or.inr rfl
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · exact absurd rfl (ne_of_lt hw01)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hw01 hb01) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hw01)
      rcases hw_pair with ⟨rfl, rfl⟩
      have hu_pair : u = a₀ ∨ u = a₁ := by
        rcases hu_s with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; linarith; linarith
      have hn1 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {a₁, w₀}, {w₀}, {w₁}}) := by
        intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact (ne_of_lt hb01) ((hPair_eq hu_lt hw1_gt ha₀ hb₀).mp h).2.symm
        · exact (ne_of_lt hb01) ((hPair_eq hu_lt hw1_gt ha₁ hb₀).mp h).2.symm
        · exact hPair_ne_sing hu_lt hw1_gt h
        · exact hPair_ne_sing hu_lt hw1_gt h
      rcases hu_pair with rfl | rfl
      · have hn2 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {a₁, w₀}, {w₁}, {a₁, w₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt hb01) ((hPair_eq ha₀ hb₁ ha₀ hb₀).mp h).2.symm
          · exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₁ ha₁ hb₀).mp h).1
          · exact hPair_ne_sing ha₀ hb₁ h
          · exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₁ ha₁ hb₁).mp h).1
        have hy3 : ({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{u, w₀}, {u, w₁}, {a₁, w₁}, {w₁}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_false hn1, decide_eq_false hn2, decide_eq_true hy3]
      · have hy2 : ({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {u, w₀}, {w₁}, {u, w₁}} := by
          simp [Finset.insert_subset_iff]
        have hn3 : ¬ (({{u, w₀}, {u, w₁}, {w₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, w₀}, {a₀, w₁}, {u, w₁}, {w₁}}) := by
          intro hsub; have hm := hsub (show ({u, w₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (ne_of_lt ha01) ((hPair_eq ha₁ hb₀ ha₀ hb₀).mp h).1.symm
          · exact (ne_of_lt ha01) ((hPair_eq ha₁ hb₀ ha₀ hb₁).mp h).1.symm
          · exact (ne_of_lt hb01) ((hPair_eq ha₁ hb₀ ha₁ hb₁).mp h).2
          · exact hPair_ne_sing ha₁ hb₀ h
        simp [decide_eq_false hn1, decide_eq_true hy2, decide_eq_false hn3]

  have hNotPure_of_sing : ∀ {d : Fin K_raw.n} {F : Finset (Finset (Fin K_raw.n))},
      ({d} : Finset (Fin K_raw.n)) ∈ F → ¬ (∀ σ ∈ F, σ.card = 2) := by
    intro d F hd hall
    have hc := hall {d} hd
    rw [Finset.card_singleton] at hc
    omega

  have hPure3 : ∀ {a₀ b₀ a₁ b₁ a₂ b₂ : Fin K_raw.n},
      u₀ a₀ < c → c < u₀ b₀ → u₀ a₁ < c → c < u₀ b₁ → u₀ a₂ < c → c < u₀ b₂ →
      ∀ σ ∈ ({{a₀, b₀}, {a₁, b₁}, {a₂, b₂}} : Finset (Finset (Fin K_raw.n))), σ.card = 2 := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ ha₀ hb₀ ha₁ hb₁ ha₂ hb₂ σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact Finset.card_pair (fun h => by subst h; linarith)
    · exact Finset.card_pair (fun h => by subst h; linarith)
    · exact Finset.card_pair (fun h => by subst h; linarith)

  have hFaces_K₀ : ∀ f : Finset (Fin N₀), f.card = 3 → (∃ t ∈ tets₀, f ⊆ zhTetFinset t) →
      ((tets₀.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
       (tets₀.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (isBdry₀ f ↔ ∀ v ∈ f, kstIsCut K_raw u₀ c v = true) := by
    intro f hf3 ⟨τ₀, hτ₀_mem, hf_sub₀⟩
    let F : Finset (Finset (Fin K_raw.n)) := f.image suppRaw
    have hF3 : F.card = 3 := by rw [Finset.card_image_of_injective f hInj_suppRaw, hf3]
    have hPure_iff : (∀ v ∈ f, kstIsCut K_raw u₀ c v = true) ↔ (∀ σ ∈ F, σ.card = 2) := by
      dsimp [F]
      rw [Finset.forall_mem_image]
      exact forall₂_congr fun v _ => hIsCut_iff_card2 v
    suffices hPF : ((K_raw.tets.map (locF F)).sum = 1 ∧ (∀ σ ∈ F, σ.card = 2)) ∨
        ((K_raw.tets.map (locF F)).sum = 2 ∧ ¬ (∀ σ ∈ F, σ.card = 2)) by
      have hgeq := hGlob_eq f
      dsimp [F] at hPF
      rcases hPF with ⟨h1, hpure⟩ | ⟨h2, hnpure⟩
      · refine ⟨Or.inl (hgeq.trans h1), ?_⟩
        dsimp only [isBdry₀]
        rw [hgeq, h1, hPure_iff]
        exact ⟨fun _ => hpure, fun _ => ⟨hf3, rfl⟩⟩
      · refine ⟨Or.inr (hgeq.trans h2), ?_⟩
        dsimp only [isBdry₀]
        rw [hgeq, h2, hPure_iff]
        exact ⟨fun ⟨_, hc⟩ => by omega, fun hp => absurd hp hnpure⟩
    dsimp only [tets₀] at hτ₀_mem
    rcases List.mem_flatMap.mp hτ₀_mem with ⟨t_raw₀, ht_raw₀, hτ₀_emit⟩
    let T₀ : Finset (Finset (Fin K_raw.n)) := (zhTetFinset τ₀).image suppRaw
    have hT₀_mem : T₀ ∈ emitSupp t_raw₀ := List.mem_map.mpr ⟨τ₀, hτ₀_emit, rfl⟩
    have hF_sub : F ⊆ T₀ := Finset.image_subset_image hf_sub₀
    have hSub_from_hs : ∀ {x y z : Fin K_raw.n},
        x ∈ zhTetFinset t_raw₀ → y ∈ zhTetFinset t_raw₀ → z ∈ zhTetFinset t_raw₀ →
        ({x, y, z} : Finset (Fin K_raw.n)) ⊆ zhTetFinset t_raw₀ := by
      intro x y z hx hy hz
      simp [Finset.insert_subset_iff, hx, hy, hz]
    rcases hEmit_cases t_raw₀ ht_raw₀ with
      ⟨_, _, he⟩ |
      ⟨b₀, b₁, b₂, b₃, hb01, hb12, hb23, hs_eq, hall_gt, he⟩ |
      ⟨a₀, a₁, a₂, b, ha01, ha12, hs_eq, ha₀, ha₁, ha₂, hb, he, _⟩ |
      ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂, he, _⟩ |
      ⟨a₀, a₁, b₀, b₁, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, he, _⟩
    · rw [he] at hT₀_mem; cases hT₀_mem
    · 
      rw [he] at hT₀_mem; simp only [List.mem_singleton] at hT₀_mem; rw [hT₀_mem] at hF_sub
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hb03 : b₀ < b₃ := lt_trans hb02 hb23
      have hb13 : b₁ < b₃ := lt_trans hb12 hb23
      have hm0 : b₀ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm1 : b₁ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm2 : b₂ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm3 : b₃ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      rcases hCard3_sub4
          (Finset.singleton_injective.ne (ne_of_lt hb01))
          (Finset.singleton_injective.ne (ne_of_lt hb02))
          (Finset.singleton_injective.ne (ne_of_lt hb03))
          (Finset.singleton_injective.ne (ne_of_lt hb12))
          (Finset.singleton_injective.ne (ne_of_lt hb13))
          (Finset.singleton_injective.ne (ne_of_lt hb23))
          hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
      · exact Or.inr ⟨hShapeC1 hb01 hb12 (hall_gt b₀ hm0) (hall_gt b₁ hm1) (hall_gt b₂ hm2)
          ht_raw₀ (hSub_from_hs hm0 hm1 hm2), hNotPure_of_sing (d := b₀) (by simp)⟩
      · exact Or.inr ⟨hShapeC1 hb01 hb13 (hall_gt b₀ hm0) (hall_gt b₁ hm1) (hall_gt b₃ hm3)
          ht_raw₀ (hSub_from_hs hm0 hm1 hm3), hNotPure_of_sing (d := b₀) (by simp)⟩
      · exact Or.inr ⟨hShapeC1 hb02 hb23 (hall_gt b₀ hm0) (hall_gt b₂ hm2) (hall_gt b₃ hm3)
          ht_raw₀ (hSub_from_hs hm0 hm2 hm3), hNotPure_of_sing (d := b₀) (by simp)⟩
      · exact Or.inr ⟨hShapeC1 hb12 hb23 (hall_gt b₁ hm1) (hall_gt b₂ hm2) (hall_gt b₃ hm3)
          ht_raw₀ (hSub_from_hs hm1 hm2 hm3), hNotPure_of_sing (d := b₁) (by simp)⟩
    · 
      rw [he] at hT₀_mem; simp only [List.mem_singleton] at hT₀_mem; rw [hT₀_mem] at hF_sub
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have hm0 : a₀ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm1 : a₁ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm2 : a₂ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hmb : b ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hne01 : ({a₀, b} : Finset (Fin K_raw.n)) ≠ {a₁, b} := fun h =>
        (ne_of_lt ha01) ((hPair_eq ha₀ hb ha₁ hb).mp h).1
      have hne02 : ({a₀, b} : Finset (Fin K_raw.n)) ≠ {a₂, b} := fun h =>
        (ne_of_lt ha02) ((hPair_eq ha₀ hb ha₂ hb).mp h).1
      have hne12 : ({a₁, b} : Finset (Fin K_raw.n)) ≠ {a₂, b} := fun h =>
        (ne_of_lt ha12) ((hPair_eq ha₁ hb ha₂ hb).mp h).1
      rcases hCard3_sub4 hne01 hne02 (hPair_ne_sing ha₀ hb) hne12 (hPair_ne_sing ha₁ hb)
          (hPair_ne_sing ha₂ hb) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
      · left
        refine ⟨?_, hPure3 ha₀ hb ha₁ hb ha₂ hb⟩
        rw [hGlob_of_U4 ht_raw₀ (by
          rw [hs_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)]
        dsimp only [locF]; rw [he]
        have hy : ({{a₀, b}, {a₁, b}, {a₂, b}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b}, {a₁, b}, {a₂, b}, {b}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_true hy]
      · exact Or.inr ⟨hShapeC2 ha01 ha₀ ha₁ hb ht_raw₀ (hSub_from_hs hm0 hm1 hmb),
          hNotPure_of_sing (d := b) (by simp)⟩
      · exact Or.inr ⟨hShapeC2 ha02 ha₀ ha₂ hb ht_raw₀ (hSub_from_hs hm0 hm2 hmb),
          hNotPure_of_sing (d := b) (by simp)⟩
      · exact Or.inr ⟨hShapeC2 ha12 ha₁ ha₂ hb ht_raw₀ (hSub_from_hs hm1 hm2 hmb),
          hNotPure_of_sing (d := b) (by simp)⟩
    · 
      rw [he] at hT₀_mem
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      have hma : a ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm0 : b₀ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm1 : b₁ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hm2 : b₂ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hp01 : ({a, b₀} : Finset (Fin K_raw.n)) ≠ {a, b₁} := fun h =>
        (ne_of_lt hb01) ((hPair_eq ha hb₀ ha hb₁).mp h).2
      have hp02 : ({a, b₀} : Finset (Fin K_raw.n)) ≠ {a, b₂} := fun h =>
        (ne_of_lt hb02) ((hPair_eq ha hb₀ ha hb₂).mp h).2
      have hp12 : ({a, b₁} : Finset (Fin K_raw.n)) ≠ {a, b₂} := fun h =>
        (ne_of_lt hb12) ((hPair_eq ha hb₁ ha hb₂).mp h).2
      have hWall1 : (K_raw.tets.map (locF ({{a, b₀}, {a, b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
        rw [hGlob_of_U4 ht_raw₀ (by
          rw [hs_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)]
        dsimp only [locF]; rw [he]
        have hy1 : ({{a, b₀}, {a, b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {a, b₂}, {b₂}} := by
          simp [Finset.insert_subset_iff]
        have hy2 : ({{a, b₀}, {a, b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {b₂}, {b₁}} := by
          simp [Finset.insert_subset_iff]
        have hn3 : ¬ (({{a, b₀}, {a, b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {b₀}, {b₁}, {b₂}}) := by
          intro hsub; have hm := hsub (show ({a, b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hp01 h.symm
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
          · exact hPair_ne_sing ha hb₁ h
        simp [decide_eq_true hy1, decide_eq_true hy2, decide_eq_false hn3]
      have hWall2 : (K_raw.tets.map (locF ({{a, b₀}, {b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
        rw [hGlob_of_U4 ht_raw₀ (by
          rw [hs_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)]
        dsimp only [locF]; rw [he]
        have hn1 : ¬ (({{a, b₀}, {b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {a, b₂}, {b₂}}) := by
          intro hsub; have hm := hsub (show ({b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hm
          rcases hm with h | h | h | h
          · exact hSing_ne_pair ha hb₀ h
          · exact hSing_ne_pair ha hb₁ h
          · exact hSing_ne_pair ha hb₂ h
          · exact (ne_of_lt hb12) h
        have hy2 : ({{a, b₀}, {b₁}, {b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {b₂}, {b₁}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_false hn1, decide_eq_true hy2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₀_mem
      rcases hT₀_mem with hT | hT | hT <;> rw [hT] at hF_sub
      · rcases hCard3_sub4 hp01 hp02 (hPair_ne_sing ha hb₀) hp12 (hPair_ne_sing ha hb₁)
            (hPair_ne_sing ha hb₂) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · left
          refine ⟨?_, hPure3 ha hb₀ ha hb₁ ha hb₂⟩
          rw [hGlob_of_U4 ht_raw₀ (by
            rw [hs_eq]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp)]
          dsimp only [locF]; rw [he]
          have hy1 : ({{a, b₀}, {a, b₁}, {a, b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {a, b₂}, {b₂}} := by
            simp [Finset.insert_subset_iff]
          have hn2 : ¬ (({{a, b₀}, {a, b₁}, {a, b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {a, b₁}, {b₂}, {b₁}}) := by
            intro hsub; have hm := hsub (show ({a, b₂} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp02 h.symm
            · exact hp12 h.symm
            · exact hPair_ne_sing ha hb₂ h
            · exact hPair_ne_sing ha hb₂ h
          have hn3 : ¬ (({{a, b₀}, {a, b₁}, {a, b₂}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a, b₀}, {b₀}, {b₁}, {b₂}}) := by
            intro hsub; have hm := hsub (show ({a, b₂} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp02 h.symm
            · exact hPair_ne_sing ha hb₂ h
            · exact hPair_ne_sing ha hb₂ h
            · exact hPair_ne_sing ha hb₂ h
          simp [decide_eq_true hy1, decide_eq_false hn2, decide_eq_false hn3]
        · exact Or.inr ⟨hWall1, hNotPure_of_sing (d := b₂) (by simp)⟩
        · exact Or.inr ⟨hShapeC4 hb02 ha hb₀ hb₂ ht_raw₀ (hSub_from_hs hma hm0 hm2),
            hNotPure_of_sing (d := b₂) (by simp)⟩
        · exact Or.inr ⟨hShapeC4 hb12 ha hb₁ hb₂ ht_raw₀ (hSub_from_hs hma hm1 hm2),
            hNotPure_of_sing (d := b₂) (by simp)⟩
      · rcases hCard3_sub4 hp01 (hPair_ne_sing ha hb₀) (hPair_ne_sing ha hb₀)
            (hPair_ne_sing ha hb₁) (hPair_ne_sing ha hb₁)
            (Finset.singleton_injective.ne (ne_of_gt hb12)) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · exact Or.inr ⟨hWall1, hNotPure_of_sing (d := b₂) (by simp)⟩
        · exact Or.inr ⟨hShapeC4 hb01 ha hb₀ hb₁ ht_raw₀ (hSub_from_hs hma hm0 hm1),
            hNotPure_of_sing (d := b₁) (by simp)⟩
        · have hswap : ({{a, b₀}, {b₂}, {b₁}} : Finset (Finset (Fin K_raw.n))) =
              {{a, b₀}, {b₁}, {b₂}} := by ext z; simp; tauto
          rw [hswap]
          exact Or.inr ⟨hWall2, hNotPure_of_sing (d := b₁) (by simp)⟩
        · have hswap : ({{a, b₁}, {b₂}, {b₁}} : Finset (Finset (Fin K_raw.n))) =
              {{a, b₁}, {b₁}, {b₂}} := by ext z; simp; tauto
          rw [hswap]
          exact Or.inr ⟨hShapeC3 hb12 ha hb₁ hb₂ ht_raw₀ (hSub_from_hs hma hm1 hm2),
            hNotPure_of_sing (d := b₁) (by simp)⟩
      · rcases hCard3_sub4 (hPair_ne_sing ha hb₀) (hPair_ne_sing ha hb₀) (hPair_ne_sing ha hb₀)
            (Finset.singleton_injective.ne (ne_of_lt hb01))
            (Finset.singleton_injective.ne (ne_of_lt hb02))
            (Finset.singleton_injective.ne (ne_of_lt hb12)) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · exact Or.inr ⟨hShapeC3 hb01 ha hb₀ hb₁ ht_raw₀ (hSub_from_hs hma hm0 hm1),
            hNotPure_of_sing (d := b₀) (by simp)⟩
        · exact Or.inr ⟨hShapeC3 hb02 ha hb₀ hb₂ ht_raw₀ (hSub_from_hs hma hm0 hm2),
            hNotPure_of_sing (d := b₀) (by simp)⟩
        · exact Or.inr ⟨hWall2, hNotPure_of_sing (d := b₁) (by simp)⟩
        · exact Or.inr ⟨hShapeC1 hb01 hb12 hb₀ hb₁ hb₂ ht_raw₀ (hSub_from_hs hm0 hm1 hm2),
            hNotPure_of_sing (d := b₀) (by simp)⟩
    · 
      rw [he] at hT₀_mem
      have hma0 : a₀ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hma1 : a₁ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hmb0 : b₀ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hmb1 : b₁ ∈ zhTetFinset t_raw₀ := by rw [hs_eq]; simp
      have hp_00_10 : ({a₀, b₀} : Finset (Fin K_raw.n)) ≠ {a₁, b₀} := fun h =>
        (ne_of_lt ha01) ((hPair_eq ha₀ hb₀ ha₁ hb₀).mp h).1
      have hp_00_01 : ({a₀, b₀} : Finset (Fin K_raw.n)) ≠ {a₀, b₁} := fun h =>
        (ne_of_lt hb01) ((hPair_eq ha₀ hb₀ ha₀ hb₁).mp h).2
      have hp_00_11 : ({a₀, b₀} : Finset (Fin K_raw.n)) ≠ {a₁, b₁} := fun h =>
        (ne_of_lt ha01) ((hPair_eq ha₀ hb₀ ha₁ hb₁).mp h).1
      have hp_10_11 : ({a₁, b₀} : Finset (Fin K_raw.n)) ≠ {a₁, b₁} := fun h =>
        (ne_of_lt hb01) ((hPair_eq ha₁ hb₀ ha₁ hb₁).mp h).2
      have hp_01_11 : ({a₀, b₁} : Finset (Fin K_raw.n)) ≠ {a₁, b₁} := fun h =>
        (ne_of_lt ha01) ((hPair_eq ha₀ hb₁ ha₁ hb₁).mp h).1
      have hp_10_01 : ({a₁, b₀} : Finset (Fin K_raw.n)) ≠ {a₀, b₁} := fun h =>
        (ne_of_lt ha01) ((hPair_eq ha₁ hb₀ ha₀ hb₁).mp h).1.symm
      have hWall22_1 : (K_raw.tets.map (locF ({{a₀, b₀}, {a₁, b₀}, {b₁}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
        rw [hGlob_of_U4 ht_raw₀ (by
          rw [hs_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)]
        dsimp only [locF]; rw [he]
        have hy1 : ({{a₀, b₀}, {a₁, b₀}, {b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}} := by
          simp [Finset.insert_subset_iff]
        have hy2 : ({{a₀, b₀}, {a₁, b₀}, {b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}} := by
          simp [Finset.insert_subset_iff]
        have hn3 : ¬ (({{a₀, b₀}, {a₁, b₀}, {b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}}) := by
          intro hsub; have hm := hsub (show ({a₁, b₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hp_00_10 h.symm
          · exact hp_10_01 h
          · exact hp_10_11 h
          · exact hPair_ne_sing ha₁ hb₀ h
        simp [decide_eq_true hy1, decide_eq_true hy2, decide_eq_false hn3]
      have hWall22_2 : (K_raw.tets.map (locF ({{a₀, b₀}, {a₁, b₁}, {b₁}} : Finset (Finset (Fin K_raw.n))))).sum = 2 := by
        rw [hGlob_of_U4 ht_raw₀ (by
          rw [hs_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)]
        dsimp only [locF]; rw [he]
        have hn1 : ¬ (({{a₀, b₀}, {a₁, b₁}, {b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}}) := by
          intro hsub; have hm := hsub (show ({a₁, b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hp_00_11 h.symm
          · exact hp_10_11 h.symm
          · exact hPair_ne_sing ha₁ hb₁ h
          · exact hPair_ne_sing ha₁ hb₁ h
        have hy2 : ({{a₀, b₀}, {a₁, b₁}, {b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}} := by
          simp [Finset.insert_subset_iff]
        simp [decide_eq_false hn1, decide_eq_true hy2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT₀_mem
      rcases hT₀_mem with hT | hT | hT <;> rw [hT] at hF_sub
      · rcases hCard3_sub4 hp_00_10 (hPair_ne_sing ha₀ hb₀) (hPair_ne_sing ha₀ hb₀)
            (hPair_ne_sing ha₁ hb₀) (hPair_ne_sing ha₁ hb₀)
            (Finset.singleton_injective.ne (ne_of_lt hb01)) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · exact Or.inr ⟨hShapeC2 ha01 ha₀ ha₁ hb₀ ht_raw₀ (hSub_from_hs hma0 hma1 hmb0),
            hNotPure_of_sing (d := b₀) (by simp)⟩
        · exact Or.inr ⟨hWall22_1, hNotPure_of_sing (d := b₁) (by simp)⟩
        · exact Or.inr ⟨hShapeC3 hb01 ha₀ hb₀ hb₁ ht_raw₀ (hSub_from_hs hma0 hmb0 hmb1),
            hNotPure_of_sing (d := b₀) (by simp)⟩
        · exact Or.inr ⟨hShapeC3 hb01 ha₁ hb₀ hb₁ ht_raw₀ (hSub_from_hs hma1 hmb0 hmb1),
            hNotPure_of_sing (d := b₀) (by simp)⟩
      · rcases hCard3_sub4 hp_00_10 (hPair_ne_sing ha₀ hb₀) hp_00_11
            (hPair_ne_sing ha₁ hb₀) hp_10_11 (hSing_ne_pair ha₁ hb₁) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · exact Or.inr ⟨hWall22_1, hNotPure_of_sing (d := b₁) (by simp)⟩
        · left
          refine ⟨?_, hPure3 ha₀ hb₀ ha₁ hb₀ ha₁ hb₁⟩
          rw [hGlob_of_U4 ht_raw₀ (by
            rw [hs_eq]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp)]
          dsimp only [locF]; rw [he]
          have hn1 : ¬ (({{a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}}) := by
            intro hsub; have hm := hsub (show ({a₁, b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp_00_11 h.symm
            · exact hp_10_11 h.symm
            · exact hPair_ne_sing ha₁ hb₁ h
            · exact hPair_ne_sing ha₁ hb₁ h
          have hy2 : ({{a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}} := by
            simp [Finset.insert_subset_iff]
          have hn3 : ¬ (({{a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}}) := by
            intro hsub; have hm := hsub (show ({a₁, b₀} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp_00_10 h.symm
            · exact hp_10_01 h
            · exact hp_10_11 h
            · exact hPair_ne_sing ha₁ hb₀ h
          simp [decide_eq_false hn1, decide_eq_true hy2, decide_eq_false hn3]
        · have hswap : ({{a₀, b₀}, {b₁}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) =
              {{a₀, b₀}, {a₁, b₁}, {b₁}} := by ext z; simp; tauto
          rw [hswap]
          exact Or.inr ⟨hWall22_2, hNotPure_of_sing (d := b₁) (by simp)⟩
        · have hswap : ({{a₁, b₀}, {b₁}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) =
              {{a₁, b₀}, {a₁, b₁}, {b₁}} := by ext z; simp; tauto
          rw [hswap]
          exact Or.inr ⟨hShapeC4 hb01 ha₁ hb₀ hb₁ ht_raw₀ (hSub_from_hs hma1 hmb0 hmb1),
            hNotPure_of_sing (d := b₁) (by simp)⟩
      · rcases hCard3_sub4 hp_00_01 hp_00_11 (hPair_ne_sing ha₀ hb₀)
            hp_01_11 (hPair_ne_sing ha₀ hb₁) (hPair_ne_sing ha₁ hb₁) hF3 hF_sub with hF | hF | hF | hF <;> rw [hF]
        · left
          refine ⟨?_, hPure3 ha₀ hb₀ ha₀ hb₁ ha₁ hb₁⟩
          rw [hGlob_of_U4 ht_raw₀ (by
            rw [hs_eq]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp)]
          dsimp only [locF]; rw [he]
          have hn1 : ¬ (({{a₀, b₀}, {a₀, b₁}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}}) := by
            intro hsub; have hm := hsub (show ({a₀, b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp_00_01 h.symm
            · exact hp_10_01.symm h
            · exact hPair_ne_sing ha₀ hb₁ h
            · exact hPair_ne_sing ha₀ hb₁ h
          have hn2 : ¬ (({{a₀, b₀}, {a₀, b₁}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}}) := by
            intro hsub; have hm := hsub (show ({a₀, b₁} : Finset (Fin K_raw.n)) ∈ _ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hp_00_01 h.symm
            · exact hp_10_01.symm h
            · exact hPair_ne_sing ha₀ hb₁ h
            · exact hp_01_11 h
          have hy3 : ({{a₀, b₀}, {a₀, b₁}, {a₁, b₁}} : Finset (Finset (Fin K_raw.n))) ⊆ {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}} := by
            simp [Finset.insert_subset_iff]
          simp [decide_eq_false hn1, decide_eq_false hn2, decide_eq_true hy3]
        · exact Or.inr ⟨hShapeC4 hb01 ha₀ hb₀ hb₁ ht_raw₀ (hSub_from_hs hma0 hmb0 hmb1),
            hNotPure_of_sing (d := b₁) (by simp)⟩
        · exact Or.inr ⟨hWall22_2, hNotPure_of_sing (d := b₁) (by simp)⟩
        · exact Or.inr ⟨hShapeC2 ha01 ha₀ ha₁ hb₁ ht_raw₀ (hSub_from_hs hma0 hma1 hmb1),
            hNotPure_of_sing (d := b₁) (by simp)⟩

  have hCut_cover : ∀ v : Fin N₀, kstIsCut K_raw u₀ c v = true →
      ∃ f : Finset (Fin N₀), isBdry₀ f ∧ v ∈ f := by
    intro v hv_cut
    have hlt : v.val < E_cut.length := of_decide_eq_true hv_cut
    let ab := E_cut[v.val]'hlt
    have hv_supp : suppRaw v = {ab.1, ab.2} := by
      dsimp only [suppRaw, ab]; simp only [hlt, ↓reduceDIte]
    rcases (hCut_mem ab).mp (List.getElem_mem hlt) with ⟨ha_lt, hb_gt, t_raw, ht_raw, ha_s, hb_s⟩
    have hMkBdry3 : ∀ {z₀ z₁ z₂ : Fin N₀}
        {τ : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀},
        τ ∈ kstEmitTets K_raw u₀ c t_raw →
        ({z₀, z₁, z₂} : Finset (Fin N₀)) ⊆ zhTetFinset τ →
        suppRaw z₀ ≠ suppRaw z₁ → suppRaw z₀ ≠ suppRaw z₂ → suppRaw z₁ ≠ suppRaw z₂ →
        kstIsCut K_raw u₀ c z₀ = true → kstIsCut K_raw u₀ c z₁ = true → kstIsCut K_raw u₀ c z₂ = true →
        (suppRaw v = suppRaw z₀ ∨ suppRaw v = suppRaw z₁ ∨ suppRaw v = suppRaw z₂) →
        ∃ f : Finset (Fin N₀), isBdry₀ f ∧ v ∈ f := by
      intro z₀ z₁ z₂ τ hτ_emit hsub h01 h02 h12 hc0 hc1 hc2 hv_or
      let f : Finset (Fin N₀) := {z₀, z₁, z₂}
      have hne01 : z₀ ≠ z₁ := fun h => h01 (congrArg suppRaw h)
      have hne02 : z₀ ≠ z₂ := fun h => h02 (congrArg suppRaw h)
      have hne12 : z₁ ≠ z₂ := fun h => h12 (congrArg suppRaw h)
      have hf3 : f.card = 3 := by
        dsimp [f]
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
            Finset.card_insert_of_notMem (by simp [hne12]),
            Finset.card_singleton]
      have hτ_K₀ : τ ∈ tets₀ := List.mem_flatMap.mpr ⟨t_raw, ht_raw, hτ_emit⟩
      have hbdry : isBdry₀ f := by
        refine (hFaces_K₀ f hf3 ⟨τ, hτ_K₀, hsub⟩).2.mpr ?_
        intro z hz
        dsimp [f] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hv_f : v ∈ f := by
        dsimp [f]
        rcases hv_or with h | h | h
        · simp [hInj_suppRaw h]
        · simp [hInj_suppRaw h]
        · simp [hInj_suppRaw h]
      exact ⟨f, hbdry, hv_f⟩
    rcases hEmit_cases t_raw ht_raw with
      ⟨hall_lt, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hall_gt, _⟩ |
      ⟨a₀, a₁, a₂, b, ha01, ha12, hs_eq, ha₀, ha₁, ha₂, hb, _,
        e₀, e₁, e₂, zb, τ, hemit, hτ_fs, he₀, he₁, he₂, _⟩ |
      ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂, _,
        B₀, B₁, B₂, T₀, T₁, T₂, τ₁, τ₂, τ₃, hemit, hτ₁_fs, _, _, hB₀, hB₁, hB₂, _, _, _⟩ |
      ⟨a₀, a₁, b₀, b₁, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, _,
        B₀, B₁, B₂, T₀, T₁, T₂, τ₁, τ₂, τ₃, hemit, _, hτ₂_fs, hτ₃_fs, hB₀, hB₁, _, hT₀, hT₁, _⟩
    · linarith [hall_lt ab.2 hb_s]
    · linarith [hall_gt ab.1 ha_s]
    · obtain ⟨_, _, hc0, hs0⟩ := hCutIdx_some he₀
      obtain ⟨_, _, hc1, hs1⟩ := hCutIdx_some he₁
      obtain ⟨_, _, hc2, hs2⟩ := hCutIdx_some he₂
      rw [hs_eq] at ha_s hb_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s hb_s
      have hbb : ab.2 = b := by rcases hb_s with h | h | h | h <;> try { rw [h] at hb_gt; linarith }; exact h
      have ha_or : ab.1 = a₀ ∨ ab.1 = a₁ ∨ ab.1 = a₂ := by
        rcases ha_s with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · rw [h] at ha_lt; linarith
      refine hMkBdry3 (z₀ := e₀) (z₁ := e₁) (z₂ := e₂) (τ := τ)
        (by rw [hemit]; simp)
        (by rw [hτ_fs]; simp [Finset.insert_subset_iff])
        (by rw [hs0, hs1]; intro h; exact (ne_of_lt ha01) ((hPair_eq ha₀ hb ha₁ hb).mp h).1)
        (by rw [hs0, hs2]; intro h; exact (ne_of_lt (lt_trans ha01 ha12)) ((hPair_eq ha₀ hb ha₂ hb).mp h).1)
        (by rw [hs1, hs2]; intro h; exact (ne_of_lt ha12) ((hPair_eq ha₁ hb ha₂ hb).mp h).1)
        hc0 hc1 hc2 ?_
      rw [hv_supp, hs0, hs1, hs2, hbb]
      rcases ha_or with h | h | h <;> simp [h]
    · obtain ⟨_, _, hc0, hs0⟩ := hCutIdx_some hB₀
      obtain ⟨_, _, hc1, hs1⟩ := hCutIdx_some hB₁
      obtain ⟨_, _, hc2, hs2⟩ := hCutIdx_some hB₂
      rw [hs_eq] at ha_s hb_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s hb_s
      have haa : ab.1 = a := by rcases ha_s with h | h | h | h; exact h; all_goals { rw [h] at ha_lt; linarith }
      have hb_or : ab.2 = b₀ ∨ ab.2 = b₁ ∨ ab.2 = b₂ := by
        rcases hb_s with h | h | h | h
        · rw [h] at hb_gt; linarith
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      refine hMkBdry3 (z₀ := B₀) (z₁ := B₁) (z₂ := B₂) (τ := τ₁)
        (by rw [hemit]; simp)
        (by rw [hτ₁_fs]; simp [Finset.insert_subset_iff])
        (by rw [hs0, hs1]; intro h; exact (ne_of_lt hb01) ((hPair_eq ha hb₀ ha hb₁).mp h).2)
        (by rw [hs0, hs2]; intro h; exact (ne_of_lt (lt_trans hb01 hb12)) ((hPair_eq ha hb₀ ha hb₂).mp h).2)
        (by rw [hs1, hs2]; intro h; exact (ne_of_lt hb12) ((hPair_eq ha hb₁ ha hb₂).mp h).2)
        hc0 hc1 hc2 ?_
      rw [hv_supp, hs0, hs1, hs2, haa]
      rcases hb_or with h | h | h <;> simp [h]
    · obtain ⟨_, _, hcB₀, hsB₀⟩ := hCutIdx_some hB₀
      obtain ⟨_, _, hcB₁, hsB₁⟩ := hCutIdx_some hB₁
      obtain ⟨_, _, hcT₀, hsT₀⟩ := hCutIdx_some hT₀
      obtain ⟨_, _, hcT₁, hsT₁⟩ := hCutIdx_some hT₁
      rw [hs_eq] at ha_s hb_s
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s hb_s
      have ha_or : ab.1 = a₀ ∨ ab.1 = a₁ := by
        rcases ha_s with h | h | h | h; exact Or.inl h; exact Or.inr h; all_goals { rw [h] at ha_lt; linarith }
      have hb_or : ab.2 = b₀ ∨ ab.2 = b₁ := by
        rcases hb_s with h | h | h | h; rw [h] at hb_gt; linarith; rw [h] at hb_gt; linarith; exact Or.inl h; exact Or.inr h
      by_cases h_a0b1 : ab.1 = a₀ ∧ ab.2 = b₁
      · refine hMkBdry3 (z₀ := B₀) (z₁ := T₀) (z₂ := T₁) (τ := τ₃)
          (by rw [hemit]; simp)
          (by rw [hτ₃_fs]; simp [Finset.insert_subset_iff])
          (by rw [hsB₀, hsT₀]; intro h; exact (ne_of_lt hb01) ((hPair_eq ha₀ hb₀ ha₀ hb₁).mp h).2)
          (by rw [hsB₀, hsT₁]; intro h; exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₀ ha₁ hb₁).mp h).1)
          (by rw [hsT₀, hsT₁]; intro h; exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₁ ha₁ hb₁).mp h).1)
          hcB₀ hcT₀ hcT₁ ?_
        rw [hv_supp, hsT₀, h_a0b1.1, h_a0b1.2]; exact Or.inr (Or.inl rfl)
      · refine hMkBdry3 (z₀ := B₀) (z₁ := B₁) (z₂ := T₁) (τ := τ₂)
          (by rw [hemit]; simp)
          (by rw [hτ₂_fs]; simp [Finset.insert_subset_iff])
          (by rw [hsB₀, hsB₁]; intro h; exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₀ ha₁ hb₀).mp h).1)
          (by rw [hsB₀, hsT₁]; intro h; exact (ne_of_lt ha01) ((hPair_eq ha₀ hb₀ ha₁ hb₁).mp h).1)
          (by rw [hsB₁, hsT₁]; intro h; exact (ne_of_lt hb01) ((hPair_eq ha₁ hb₀ ha₁ hb₁).mp h).2)
          hcB₀ hcB₁ hcT₁ ?_
        rw [hv_supp, hsB₀, hsB₁, hsT₁]
        rcases ha_or with ha_eq | ha_eq <;> rcases hb_or with hb_eq | hb_eq
        · rw [ha_eq, hb_eq]; exact Or.inl rfl
        · exact absurd ⟨ha_eq, hb_eq⟩ h_a0b1
        · rw [ha_eq, hb_eq]; exact Or.inr (Or.inl rfl)
        · rw [ha_eq, hb_eq]; exact Or.inr (Or.inr rfl)

  
  have hSingle_nn : ∀ {N : ℕ} (v i : Fin N), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin N → ℝ) i := by
    intro N v i; by_cases h : i = v <;> simp [h]

  have hSingle_sum : ∀ {N : ℕ} (v : Fin N), ∑ i : Fin N, (Pi.single v (1 : ℝ) : Fin N → ℝ) i = 1 := by
    intro N v; simp [Pi.single_apply]

  have hCutVert_props : ∀ {z : Fin N₀}
      {t_raw : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n},
      kstIsCut K_raw u₀ c z = true →
      suppRaw z ⊆ zhTetFinset t_raw →
      let vz := kstVertCarrier K_raw u₀ c z
      vz ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) ∧ u_PL vz = c := by
    intro z t_raw hz_cut hz_sub
    have hlt : z.val < E_cut.length := of_decide_eq_true hz_cut
    let ab := E_cut[z.val]'hlt
    rcases (hCut_mem ab).mp (List.getElem_mem hlt) with ⟨ha_lt, hb_gt, _⟩
    have hsupp : suppRaw z = {ab.1, ab.2} := by
      dsimp only [suppRaw, ab]; simp only [hlt, ↓reduceDIte]
    rw [hsupp] at hz_sub
    have ha_s : ab.1 ∈ zhTetFinset t_raw := hz_sub (by simp)
    have hb_s : ab.2 ∈ zhTetFinset t_raw := hz_sub (by simp)
    have hvz_eq : kstVertCarrier K_raw u₀ c z =
        ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
        ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ) := by
      dsimp only [kstVertCarrier, E_cut, ab] at hlt ⊢
      simp only [hlt, ↓reduceDIte]
    have hden_pos : 0 < u₀ ab.2 - u₀ ab.1 := by linarith
    have hden_ne : u₀ ab.2 - u₀ ab.1 ≠ 0 := ne_of_gt hden_pos
    have hc1_nn : 0 ≤ (u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1) :=
      div_nonneg (by linarith) (le_of_lt hden_pos)
    have hc2_nn : 0 ≤ (c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1) :=
      div_nonneg (by linarith) (le_of_lt hden_pos)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [hvz_eq]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc1_nn (hSingle_nn ab.1 i)) (mul_nonneg hc2_nn (hSingle_nn ab.2 i))
    · rw [hvz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one]
      field_simp
      ring
    · intro i hi_not
      have hia : i ≠ ab.1 := fun h => hi_not (h ▸ ha_s)
      have hib : i ≠ ab.2 := fun h => hi_not (h ▸ hb_s)
      rw [hvz_eq]
      simp [hia, hib]
    · dsimp only [u_PL]
      rw [hvz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      field_simp
      ring

  have hCutCarrier_cancel : ∀ {a b : Fin K_raw.n} {e : Fin N₀} (M : ℝ),
      kstCutIdx K_raw u₀ c (a, b) = some e →
      u₀ a < c → c < u₀ b → 0 ≤ M →
      let p := c - u₀ a
      let q := u₀ b - c
      let lam := M * (1 / p + 1 / q)
      0 ≤ lam ∧
      lam • kstVertCarrier K_raw u₀ c e =
        (M / p) • Pi.single a (1 : ℝ) + (M / q) • Pi.single b (1 : ℝ) := by
    intro a b e M hidx ha_lt hb_gt hM p q lam
    obtain ⟨hlt, hget, _, _⟩ := hCutIdx_some hidx
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hpq_pos : 0 < u₀ b - u₀ a := by linarith
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hpq_ne : u₀ b - u₀ a ≠ 0 := ne_of_gt hpq_pos
    have hlam_nn : 0 ≤ lam := mul_nonneg hM (add_nonneg (one_div_nonneg.mpr (le_of_lt hp_pos))
      (one_div_nonneg.mpr (le_of_lt hq_pos)))
    refine ⟨hlam_nn, ?_⟩
    have hv_eq : kstVertCarrier K_raw u₀ c e =
        (q / (p + q)) • Pi.single a (1 : ℝ) + (p / (p + q)) • Pi.single b (1 : ℝ) := by
      dsimp only [kstVertCarrier, E_cut] at hlt hget ⊢
      simp only [hlt, ↓reduceDIte, hget]
      have hden : u₀ b - u₀ a = p + q := by dsimp [p, q]; ring
      rw [hden]
    rw [hv_eq, smul_add, smul_smul, smul_smul]
    have h1 : lam * (q / (p + q)) = M / p := by
      dsimp [lam]; have hpq2 : p + q ≠ 0 := by linarith
      field_simp; ring
    have h2 : lam * (p / (p + q)) = M / q := by
      dsimp [lam]; have hpq2 : p + q ≠ 0 := by linarith
      field_simp; ring
    rw [h1, h2]

  have hBuild3 : ∀ {t_raw : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n}
      {w_raw : Fin K_raw.n → ℝ}
      {τ : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀}
      {e₀ e₁ e₂ : Fin N₀}
      {a₀ b₀ a₁ b₁ a₂ b₂ : Fin K_raw.n}
      (M₀ M₁ M₂ : ℝ),
      t_raw ∈ K_raw.tets →
      w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) →
      τ ∈ kstEmitTets K_raw u₀ c t_raw →
      ({e₀, e₁, e₂} : Finset (Fin N₀)) ⊆ zhTetFinset τ →
      (a₀, b₀) ≠ (a₁, b₁) → (a₀, b₀) ≠ (a₂, b₂) → (a₁, b₁) ≠ (a₂, b₂) →
      kstCutIdx K_raw u₀ c (a₀, b₀) = some e₀ →
      kstCutIdx K_raw u₀ c (a₁, b₁) = some e₁ →
      kstCutIdx K_raw u₀ c (a₂, b₂) = some e₂ →
      u₀ a₀ < c → c < u₀ b₀ → u₀ a₁ < c → c < u₀ b₁ → u₀ a₂ < c → c < u₀ b₂ →
      0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ →
      ((M₀ / (c - u₀ a₀)) • Pi.single a₀ (1 : ℝ) + (M₀ / (u₀ b₀ - c)) • Pi.single b₀ (1 : ℝ)) +
      ((M₁ / (c - u₀ a₁)) • Pi.single a₁ (1 : ℝ) + (M₁ / (u₀ b₁ - c)) • Pi.single b₁ (1 : ℝ)) +
      ((M₂ / (c - u₀ a₂)) • Pi.single a₂ (1 : ℝ) + (M₂ / (u₀ b₂ - c)) • Pi.single b₂ (1 : ℝ)) = w_raw →
      w_raw ∈ ι_lin '' bdryCarr₀ := by
    intro t_raw w_raw τ e₀ e₁ e₂ a₀ b₀ a₁ b₁ a₂ b₂ M₀ M₁ M₂
      ht_raw hw_raw hτ_emit hf_sub hne01 hne02 hne12
      he₀ he₁ he₂ ha₀ hb₀ ha₁ hb₁ ha₂ hb₂ hM₀ hM₁ hM₂ hw_sum
    obtain ⟨_, _, hc₀, hs₀⟩ := hCutIdx_some he₀
    obtain ⟨_, _, hc₁, hs₁⟩ := hCutIdx_some he₁
    obtain ⟨_, _, hc₂, hs₂⟩ := hCutIdx_some he₂
    have he_ne01 : e₀ ≠ e₁ := by
      intro h; rw [h] at hs₀
      rcases (hPair_eq ha₁ hb₁ ha₀ hb₀).mp (hs₁.symm.trans hs₀) with ⟨rfl, rfl⟩
      exact hne01 rfl
    have he_ne02 : e₀ ≠ e₂ := by
      intro h; rw [h] at hs₀
      rcases (hPair_eq ha₂ hb₂ ha₀ hb₀).mp (hs₂.symm.trans hs₀) with ⟨rfl, rfl⟩
      exact hne02 rfl
    have he_ne12 : e₁ ≠ e₂ := by
      intro h; rw [h] at hs₁
      rcases (hPair_eq ha₂ hb₂ ha₁ hb₁).mp (hs₂.symm.trans hs₁) with ⟨rfl, rfl⟩
      exact hne12 rfl
    let f : Finset (Fin N₀) := {e₀, e₁, e₂}
    have hf3 : f.card = 3 := by
      dsimp [f]
      rw [Finset.card_insert_of_notMem (by simp [he_ne01, he_ne02]),
          Finset.card_insert_of_notMem (by simp [he_ne12]), Finset.card_singleton]
    have hτ_K₀ : τ ∈ tets₀ := List.mem_flatMap.mpr ⟨t_raw, ht_raw, hτ_emit⟩
    have hbdry : isBdry₀ f := by
      refine (hFaces_K₀ f hf3 ⟨τ, hτ_K₀, hf_sub⟩).2.mpr ?_
      intro z hz; dsimp [f] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    obtain ⟨hlam₀_nn, hcan₀⟩ := hCutCarrier_cancel M₀ he₀ ha₀ hb₀ hM₀
    obtain ⟨hlam₁_nn, hcan₁⟩ := hCutCarrier_cancel M₁ he₁ ha₁ hb₁ hM₁
    obtain ⟨hlam₂_nn, hcan₂⟩ := hCutCarrier_cancel M₂ he₂ ha₂ hb₂ hM₂
    let lam₀ := M₀ * (1 / (c - u₀ a₀) + 1 / (u₀ b₀ - c))
    let lam₁ := M₁ * (1 / (c - u₀ a₁) + 1 / (u₀ b₁ - c))
    let lam₂ := M₂ * (1 / (c - u₀ a₂) + 1 / (u₀ b₂ - c))
    let w : Fin N₀ → ℝ :=
      lam₀ • Pi.single e₀ (1 : ℝ) + lam₁ • Pi.single e₁ (1 : ℝ) + lam₂ • Pi.single e₂ (1 : ℝ)
    have hι_single : ∀ e : Fin N₀, ι_lin (Pi.single e (1 : ℝ)) = kstVertCarrier K_raw u₀ c e := by
      intro e
      dsimp only [ι_lin, N₀]
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hι_w : ι_lin w = w_raw := by
      dsimp only [w]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hι_single, hι_single, hι_single]
      change lam₀ • kstVertCarrier K_raw u₀ c e₀ +
             lam₁ • kstVertCarrier K_raw u₀ c e₁ +
             lam₂ • kstVertCarrier K_raw u₀ c e₂ = w_raw
      rw [hcan₀, hcan₁, hcan₂, hw_sum]
    have hT₀_mem : (zhTetFinset τ).image suppRaw ∈ emitSupp t_raw :=
      List.mem_map.mpr ⟨τ, hτ_emit, rfl⟩
    have hsub_t : ∀ e ∈ f, suppRaw e ⊆ zhTetFinset t_raw := by
      intro e he x hx
      exact hEmit_supp_sub t_raw ht_raw _ hT₀_mem
        (Finset.mem_biUnion.mpr ⟨suppRaw e, Finset.mem_image_of_mem suppRaw (hf_sub he), hx⟩)
    have hv0_sum : ∑ i : Fin K_raw.n, kstVertCarrier K_raw u₀ c e₀ i = 1 :=
      (hCutVert_props hc₀ (hsub_t e₀ (by simp [f]))).1.2.1
    have hv1_sum : ∑ i : Fin K_raw.n, kstVertCarrier K_raw u₀ c e₁ i = 1 :=
      (hCutVert_props hc₁ (hsub_t e₁ (by simp [f]))).1.2.1
    have hv2_sum : ∑ i : Fin K_raw.n, kstVertCarrier K_raw u₀ c e₂ i = 1 :=
      (hCutVert_props hc₂ (hsub_t e₂ (by simp [f]))).1.2.1
    have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := by
      have h1 : ∑ i : Fin K_raw.n, (ι_lin w) i = ∑ i : Fin K_raw.n, w_raw i := by rw [hι_w]
      rw [hw_raw.2.1] at h1
      have h2 : ι_lin w = lam₀ • kstVertCarrier K_raw u₀ c e₀ +
          lam₁ • kstVertCarrier K_raw u₀ c e₁ + lam₂ • kstVertCarrier K_raw u₀ c e₂ := by
        dsimp only [w]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hι_single, hι_single, hι_single]
      rw [h2] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv0_sum, hv1_sum, hv2_sum, mul_one] at h1
      exact h1
    refine ⟨w, ⟨f, hbdry, ?_, ?_, ?_⟩, hι_w⟩
    · intro j
      dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hlam₀_nn (hSingle_nn e₀ j))
        (mul_nonneg hlam₁_nn (hSingle_nn e₁ j))) (mul_nonneg hlam₂_nn (hSingle_nn e₂ j))
    · dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, mul_one]
      exact hlam_sum
    · intro j hj_not
      dsimp [f] at hj_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      rcases hj_not with ⟨hj0, hj1, hj2⟩
      dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [hj0, hj1, hj2]

  have hImg_bdry : ι_lin '' bdryCarr₀ = {w ∈ K_raw.carrier | u_PL w = c} := by
    ext w_raw
    constructor
    · 
      rintro ⟨w, ⟨f, hf_bdry, hw_f⟩, rfl⟩
      have hflt_ne : tets₀.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
        intro hnil
        have hlen := hf_bdry.2
        rw [hnil] at hlen; simp at hlen
      obtain ⟨τ, hτ_flt⟩ := List.exists_mem_of_ne_nil _ hflt_ne
      rcases List.mem_filter.mp hτ_flt with ⟨hτ_K₀, hf_sub_dec⟩
      have hf_sub : f ⊆ zhTetFinset τ := of_decide_eq_true hf_sub_dec
      have hall_cut : ∀ z ∈ f, kstIsCut K_raw u₀ c z = true :=
        (hFaces_K₀ f hf_bdry.1 ⟨τ, hτ_K₀, hf_sub⟩).2.mp hf_bdry
      dsimp only [tets₀] at hτ_K₀
      rcases List.mem_flatMap.mp hτ_K₀ with ⟨t_raw, ht_raw, hτ_emit⟩
      have hT_mem : (zhTetFinset τ).image suppRaw ∈ emitSupp t_raw :=
        List.mem_map.mpr ⟨τ, hτ_emit, rfl⟩
      have hz_props : ∀ z ∈ f,
          kstVertCarrier K_raw u₀ c z ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) ∧
          u_PL (kstVertCarrier K_raw u₀ c z) = c := by
        intro z hz
        refine hCutVert_props (hall_cut z hz) ?_
        intro x hx
        exact hEmit_supp_sub t_raw ht_raw _ hT_mem
          (Finset.mem_biUnion.mpr ⟨suppRaw z, Finset.mem_image_of_mem suppRaw (hf_sub hz), hx⟩)
      have hι_eq : ι_lin w = ∑ z ∈ f, w z • kstVertCarrier K_raw u₀ c z := by
        dsimp only [ι_lin, N₀]
        rw [Fintype.linearCombination_apply]
        symm
        refine Finset.sum_subset (Finset.subset_univ f) ?_
        intro z _ hzf
        rw [hw_f.2.2 z hzf, zero_smul]
      have hw_sum_f : ∑ z ∈ f, w z = 1 := by
        rw [← hw_f.2.1]
        refine Finset.sum_subset (Finset.subset_univ f) ?_
        intro z _ hzf
        exact hw_f.2.2 z hzf
      refine ⟨⟨t_raw, ht_raw, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        rw [hι_eq, Finset.sum_apply]
        exact Finset.sum_nonneg fun z hz =>
          mul_nonneg (hw_f.1 z) ((hz_props z hz).1.1 i)
      · rw [hι_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc ∑ x ∈ f, ∑ y : Fin K_raw.n, w x * kstVertCarrier K_raw u₀ c x y
            = ∑ x ∈ f, w x * (∑ y : Fin K_raw.n, kstVertCarrier K_raw u₀ c x y) := by
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ x ∈ f, w x * 1 := by
              refine Finset.sum_congr rfl fun x hx => by rw [(hz_props x hx).1.2.1]
          _ = 1 := by simp [hw_sum_f]
      · intro i hi_not
        rw [hι_eq, Finset.sum_apply]
        refine Finset.sum_eq_zero fun z hz => ?_
        simp [Pi.smul_apply, (hz_props z hz).1.2.2 i hi_not]
      · dsimp only [u_PL]
        rw [hι_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ x ∈ f, ∑ v : Fin K_raw.n, w x * kstVertCarrier K_raw u₀ c x v * u₀ v
            = ∑ x ∈ f, w x * (∑ v : Fin K_raw.n, kstVertCarrier K_raw u₀ c x v * u₀ v) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ x ∈ f, w x * c := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hval : ∑ v : Fin K_raw.n, kstVertCarrier K_raw u₀ c x v * u₀ v = c := (hz_props x hx).2
              rw [hval]
          _ = (∑ x ∈ f, w x) * c := (Finset.sum_mul f w c).symm
          _ = c := by rw [hw_sum_f, one_mul]
    · 
      rintro ⟨⟨t_raw, ht_raw, hw_simp⟩, hu_eq_c⟩
      let s := zhTetFinset t_raw
      have hw_sum_s : ∑ v ∈ s, w_raw v = 1 := by
        rw [← hw_simp.2.1]
        refine Finset.sum_subset (Finset.subset_univ s) ?_
        intro v _ hvs; exact hw_simp.2.2 v hvs
      have hu_sum_s : ∑ v ∈ s, w_raw v * u₀ v = c := by
        rw [← hu_eq_c]
        dsimp only [u_PL]
        refine Finset.sum_subset (Finset.subset_univ s) ?_
        intro v _ hvs; rw [hw_simp.2.2 v hvs, zero_mul]
      have hex_pos : ∃ v ∈ s, 0 < w_raw v := by
        by_contra hall_le
        push Not at hall_le
        have h0 : ∀ v ∈ s, w_raw v = 0 := fun v hv => le_antisymm (hall_le v hv) (hw_simp.1 v)
        have := Finset.sum_eq_zero h0
        linarith
      have hExpand4 : ∀ {x₀ x₁ x₂ x₃ : Fin K_raw.n},
          x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          s = {x₀, x₁, x₂, x₃} →
          w_raw x₀ + w_raw x₁ + w_raw x₂ + w_raw x₃ = 1 ∧
          w_raw x₀ * u₀ x₀ + w_raw x₁ * u₀ x₁ + w_raw x₂ * u₀ x₂ + w_raw x₃ * u₀ x₃ = c ∧
          (∀ (d₀ d₁ d₂ d₃ : ℝ),
            d₀ = w_raw x₀ → d₁ = w_raw x₁ → d₂ = w_raw x₂ → d₃ = w_raw x₃ →
            d₀ • Pi.single x₀ (1 : ℝ) + d₁ • Pi.single x₁ (1 : ℝ) +
            d₂ • Pi.single x₂ (1 : ℝ) + d₃ • Pi.single x₃ (1 : ℝ) = w_raw) := by
        intro x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23 hs4
        have hsum1 : ∑ v ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K_raw.n)), w_raw v =
            w_raw x₀ + w_raw x₁ + w_raw x₂ + w_raw x₃ := by
          rw [Finset.sum_insert (by simp [h01, h02, h03]),
              Finset.sum_insert (by simp [h12, h13]),
              Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          ring
        have hsum2 : ∑ v ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K_raw.n)), w_raw v * u₀ v =
            w_raw x₀ * u₀ x₀ + w_raw x₁ * u₀ x₁ + w_raw x₂ * u₀ x₂ + w_raw x₃ * u₀ x₃ := by
          rw [Finset.sum_insert (by simp [h01, h02, h03]),
              Finset.sum_insert (by simp [h12, h13]),
              Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          ring
        refine ⟨by rw [← hw_sum_s, hs4, hsum1], by rw [← hu_sum_s, hs4, hsum2], ?_⟩
        intro d₀ d₁ d₂ d₃ rfl rfl rfl rfl
        ext i
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = x₀
        · subst hi0; simp [h01, h02, h03]
        · by_cases hi1 : i = x₁
          · subst hi1; simp [Ne.symm h01, h12, h13]
          · by_cases hi2 : i = x₂
            · subst hi2; simp [Ne.symm h02, Ne.symm h12, h23]
            · by_cases hi3 : i = x₃
              · subst hi3; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
              · have hnot : i ∉ s := by rw [hs4]; simp [hi0, hi1, hi2, hi3]
                rw [hw_simp.2.2 i hnot]
                simp [hi0, hi1, hi2, hi3]
      rcases hEmit_cases t_raw ht_raw with
        ⟨hall_lt, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, hall_gt, _⟩ |
        ⟨a₀, a₁, a₂, b, ha01, ha12, hs_eq, ha₀, ha₁, ha₂, hb, _,
          e₀, e₁, e₂, zb, τ, hemit, hτ_fs, he₀, he₁, he₂, _⟩ |
        ⟨a, b₀, b₁, b₂, hb01, hb12, hs_eq, ha, hb₀, hb₁, hb₂, _,
          B₀, B₁, B₂, T₀, T₁, T₂, τ₁, τ₂, τ₃, hemit, hτ₁_fs, _, _, hB₀, hB₁, hB₂, _, _, _⟩ |
        ⟨a₀, a₁, b₀, b₁, ha01, hb01, hs_eq, ha₀, ha₁, hb₀, hb₁, _,
          B₀, B₁, B₂, T₀, T₁, T₂, τ₁, τ₂, τ₃, hemit, _, hτ₂_fs, hτ₃_fs, hB₀, hB₁, _, hT₀, hT₁, _⟩
      · exfalso
        obtain ⟨v_pos, hv_s, hv_gt0⟩ := hex_pos
        have hlt_sum : ∑ v ∈ s, w_raw v * u₀ v < ∑ v ∈ s, w_raw v * c :=
          Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hall_lt v hv)) (hw_simp.1 v))
            ⟨v_pos, hv_s, mul_lt_mul_of_pos_left (hall_lt v_pos hv_s) hv_gt0⟩
        rw [← Finset.sum_mul, hw_sum_s, one_mul, hu_sum_s] at hlt_sum
        exact lt_irrefl c hlt_sum
      · exfalso
        obtain ⟨v_pos, hv_s, hv_gt0⟩ := hex_pos
        have hlt_sum : ∑ v ∈ s, w_raw v * c < ∑ v ∈ s, w_raw v * u₀ v :=
          Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hall_gt v hv)) (hw_simp.1 v))
            ⟨v_pos, hv_s, mul_lt_mul_of_pos_left (hall_gt v_pos hv_s) hv_gt0⟩
        rw [← Finset.sum_mul, hw_sum_s, one_mul, hu_sum_s] at hlt_sum
        exact lt_irrefl c hlt_sum
      · 
        have ha02 : a₀ < a₂ := lt_trans ha01 ha12
        obtain ⟨hw1, hu1, hvec⟩ := hExpand4 (ne_of_lt ha01) (ne_of_lt ha02)
          (fun h => by subst h; linarith) (ne_of_lt ha12)
          (fun h => by subst h; linarith) (fun h => by subst h; linarith) hs_eq
        let p₀ := c - u₀ a₀; let p₁ := c - u₀ a₁; let p₂ := c - u₀ a₂; let qb := u₀ b - c
        have hp₀ : p₀ ≠ 0 := ne_of_gt (by dsimp [p₀]; linarith)
        have hp₁ : p₁ ≠ 0 := ne_of_gt (by dsimp [p₁]; linarith)
        have hp₂ : p₂ ≠ 0 := ne_of_gt (by dsimp [p₂]; linarith)
        have hqb : qb ≠ 0 := ne_of_gt (by dsimp [qb]; linarith)
        have hbal : w_raw a₀ * p₀ + w_raw a₁ * p₁ + w_raw a₂ * p₂ = w_raw b * qb := by
          dsimp [p₀, p₁, p₂, qb]; linear_combination c * hw1 - hu1
        refine hBuild3 (τ := τ) (w_raw a₀ * p₀) (w_raw a₁ * p₁) (w_raw a₂ * p₂)
          ht_raw hw_simp (by rw [hemit]; simp) (by rw [hτ_fs]; simp [Finset.insert_subset_iff])
          (fun h => (ne_of_lt ha01) (Prod.mk.inj h).1)
          (fun h => (ne_of_lt ha02) (Prod.mk.inj h).1)
          (fun h => (ne_of_lt ha12) (Prod.mk.inj h).1)
          he₀ he₁ he₂ ha₀ hb ha₁ hb ha₂ hb
          (mul_nonneg (hw_simp.1 a₀) (by dsimp [p₀]; linarith))
          (mul_nonneg (hw_simp.1 a₁) (by dsimp [p₁]; linarith))
          (mul_nonneg (hw_simp.1 a₂) (by dsimp [p₂]; linarith)) ?_
        refine Eq.trans ?_ (hvec ((w_raw a₀ * p₀) / p₀) ((w_raw a₁ * p₁) / p₁) ((w_raw a₂ * p₂) / p₂)
          ((w_raw a₀ * p₀ + w_raw a₁ * p₁ + w_raw a₂ * p₂) / qb)
          (mul_div_cancel_right₀ _ hp₀) (mul_div_cancel_right₀ _ hp₁) (mul_div_cancel_right₀ _ hp₂)
          (by rw [hbal, mul_div_cancel_right₀ _ hqb]))
        ext i; dsimp only [p₀, p₁, p₂, qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · 
        have hb02 : b₀ < b₂ := lt_trans hb01 hb12
        obtain ⟨hw1, hu1, hvec⟩ := hExpand4
          (fun h => by subst h; linarith) (fun h => by subst h; linarith) (fun h => by subst h; linarith)
          (ne_of_lt hb01) (ne_of_lt hb02) (ne_of_lt hb12) hs_eq
        let pa := c - u₀ a; let q₀ := u₀ b₀ - c; let q₁ := u₀ b₁ - c; let q₂ := u₀ b₂ - c
        have hpa : pa ≠ 0 := ne_of_gt (by dsimp [pa]; linarith)
        have hq₀ : q₀ ≠ 0 := ne_of_gt (by dsimp [q₀]; linarith)
        have hq₁ : q₁ ≠ 0 := ne_of_gt (by dsimp [q₁]; linarith)
        have hq₂ : q₂ ≠ 0 := ne_of_gt (by dsimp [q₂]; linarith)
        have hbal : w_raw b₀ * q₀ + w_raw b₁ * q₁ + w_raw b₂ * q₂ = w_raw a * pa := by
          dsimp [pa, q₀, q₁, q₂]; linear_combination hu1 - c * hw1
        refine hBuild3 (τ := τ₁) (w_raw b₀ * q₀) (w_raw b₁ * q₁) (w_raw b₂ * q₂)
          ht_raw hw_simp (by rw [hemit]; simp) (by rw [hτ₁_fs]; simp [Finset.insert_subset_iff])
          (fun h => (ne_of_lt hb01) (Prod.mk.inj h).2)
          (fun h => (ne_of_lt hb02) (Prod.mk.inj h).2)
          (fun h => (ne_of_lt hb12) (Prod.mk.inj h).2)
          hB₀ hB₁ hB₂ ha hb₀ ha hb₁ ha hb₂
          (mul_nonneg (hw_simp.1 b₀) (by dsimp [q₀]; linarith))
          (mul_nonneg (hw_simp.1 b₁) (by dsimp [q₁]; linarith))
          (mul_nonneg (hw_simp.1 b₂) (by dsimp [q₂]; linarith)) ?_
        refine Eq.trans ?_ (hvec ((w_raw b₀ * q₀ + w_raw b₁ * q₁ + w_raw b₂ * q₂) / pa)
          ((w_raw b₀ * q₀) / q₀) ((w_raw b₁ * q₁) / q₁) ((w_raw b₂ * q₂) / q₂)
          (by rw [hbal, mul_div_cancel_right₀ _ hpa])
          (mul_div_cancel_right₀ _ hq₀) (mul_div_cancel_right₀ _ hq₁) (mul_div_cancel_right₀ _ hq₂))
        ext i; dsimp only [pa, q₀, q₁, q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · 
        obtain ⟨hw1, hu1, hvec⟩ := hExpand4 (ne_of_lt ha01)
          (fun h => by subst h; linarith) (fun h => by subst h; linarith)
          (fun h => by subst h; linarith) (fun h => by subst h; linarith) (ne_of_lt hb01) hs_eq
        let p₀ := c - u₀ a₀; let p₁ := c - u₀ a₁; let q₀ := u₀ b₀ - c; let q₁ := u₀ b₁ - c
        have hp₀ : p₀ ≠ 0 := ne_of_gt (by dsimp [p₀]; linarith)
        have hp₁ : p₁ ≠ 0 := ne_of_gt (by dsimp [p₁]; linarith)
        have hq₀ : q₀ ≠ 0 := ne_of_gt (by dsimp [q₀]; linarith)
        have hq₁ : q₁ ≠ 0 := ne_of_gt (by dsimp [q₁]; linarith)
        let R₀ := w_raw a₀ * p₀; let R₁ := w_raw a₁ * p₁
        let C₀ := w_raw b₀ * q₀; let C₁ := w_raw b₁ * q₁
        have hR₀_nn : 0 ≤ R₀ := mul_nonneg (hw_simp.1 a₀) (by dsimp [p₀]; linarith)
        have hR₁_nn : 0 ≤ R₁ := mul_nonneg (hw_simp.1 a₁) (by dsimp [p₁]; linarith)
        have hC₀_nn : 0 ≤ C₀ := mul_nonneg (hw_simp.1 b₀) (by dsimp [q₀]; linarith)
        have hC₁_nn : 0 ≤ C₁ := mul_nonneg (hw_simp.1 b₁) (by dsimp [q₁]; linarith)
        have hbal : R₀ + R₁ = C₀ + C₁ := by
          dsimp [R₀, R₁, C₀, C₁, p₀, p₁, q₀, q₁]; linear_combination c * hw1 - hu1
        rcases le_or_gt R₀ C₀ with hRC | hCR
        · refine hBuild3 (τ := τ₂) R₀ (C₀ - R₀) C₁
            ht_raw hw_simp (by rw [hemit]; simp) (by rw [hτ₂_fs]; simp [Finset.insert_subset_iff])
            (fun h => (ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (ne_of_lt hb01) (Prod.mk.inj h).2)
            hB₀ hB₁ hT₁ ha₀ hb₀ ha₁ hb₀ ha₁ hb₁
            hR₀_nn (by linarith) hC₁_nn ?_
          refine Eq.trans ?_ (hvec (R₀ / p₀) (((C₀ - R₀) + C₁) / p₁) ((R₀ + (C₀ - R₀)) / q₀) (C₁ / q₁)
            (mul_div_cancel_right₀ _ hp₀)
            (by have : (C₀ - R₀) + C₁ = R₁ := by linarith
                rw [this]; exact mul_div_cancel_right₀ _ hp₁)
            (by have : R₀ + (C₀ - R₀) = C₀ := by ring
                rw [this]; exact mul_div_cancel_right₀ _ hq₀)
            (mul_div_cancel_right₀ _ hq₁))
          ext i; dsimp only [p₀, p₁, q₀, q₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · refine hBuild3 (τ := τ₃) C₀ (R₀ - C₀) R₁
            ht_raw hw_simp (by rw [hemit]; simp) (by rw [hτ₃_fs]; simp [Finset.insert_subset_iff])
            (fun h => (ne_of_lt hb01) (Prod.mk.inj h).2)
            (fun h => (ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (ne_of_lt ha01) (Prod.mk.inj h).1)
            hB₀ hT₀ hT₁ ha₀ hb₀ ha₀ hb₁ ha₁ hb₁
            hC₀_nn (by linarith) hR₁_nn ?_
          refine Eq.trans ?_ (hvec ((C₀ + (R₀ - C₀)) / p₀) (R₁ / p₁) (C₀ / q₀) (((R₀ - C₀) + R₁) / q₁)
            (by have : C₀ + (R₀ - C₀) = R₀ := by ring
                rw [this]; exact mul_div_cancel_right₀ _ hp₀)
            (mul_div_cancel_right₀ _ hp₁)
            (mul_div_cancel_right₀ _ hq₀)
            (by have : (R₀ - C₀) + R₁ = C₁ := by linarith
                rw [this]; exact mul_div_cancel_right₀ _ hq₁))
          ext i; dsimp only [p₀, p₁, q₀, q₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

  exact ⟨hFaces_K₀, hCut_cover, hImg_bdry⟩


theorem kios_kuhn_det_hat_and_cube_star24 : (∀ (m : PKSTZ3) (k : Fin 6),
      let qt := pkstKuhnTet m k
      det3Vec (kiosZPt qt.2.1 - kiosZPt qt.1)
              (kiosZPt qt.2.2.1 - kiosZPt qt.1)
              (kiosZPt qt.2.2.2 - kiosZPt qt.1) = 1 ∧
      [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup) ∧
    (∀ (m : PKSTZ3) (k : Fin 6) (lam : Fin 4 → ℝ),
      (∀ j : Fin 4, 0 ≤ lam j) →
      (∑ j : Fin 4, lam j = 1) →
      let qt := pkstKuhnTet m k
      let y := lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
               lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2
      (∀ j : Fin 4, kiosHat (![qt.1, qt.2.1, qt.2.2.1, qt.2.2.2] j) y = lam j) ∧
      (∀ q : PKSTZ3, q ∉ pkstTetZFinset qt → kiosHat q y = 0)) ∧
    (∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 →
      ∀ y ∈ closedCube3 δ,
        1 - 2 * δ ≤ kiosHat (0, 0, 0) y ∧
        ∃ dk ∈ pkstStar24Offsets, ∃ lam : Fin 4 → ℝ,
          (∀ j : Fin 4, 0 ≤ lam j) ∧
          (∑ j : Fin 4, lam j = 1) ∧
          (let qt := pkstKuhnTet dk.1 dk.2
           y = lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
               lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2)) :=
by
  let mn3 (d₀ d₁ d₂ : ℝ) : ℝ := min 0 (min d₀ (min d₁ d₂))
  let mx3 (d₀ d₁ d₂ : ℝ) : ℝ := max 0 (max d₀ (max d₁ d₂))
  let hat3 (d₀ d₁ d₂ : ℝ) : ℝ := max 0 (1 + mn3 d₀ d₁ d₂ - mx3 d₀ d₁ d₂)
  have hHat_eq : ∀ (q : PKSTZ3) (y : R3),
      kiosHat q y = hat3 (y 0 - (q.1 : ℝ)) (y 1 - (q.2.1 : ℝ)) (y 2 - (q.2.2 : ℝ)) :=
    fun _ _ => rfl
  have mn3_le : ∀ x d₀ d₁ d₂ : ℝ, x ≤ 0 → x ≤ d₀ → x ≤ d₁ → x ≤ d₂ → x ≤ mn3 d₀ d₁ d₂ :=
    fun _ _ _ _ h0 h1 h2 h3 => le_min h0 (le_min h1 (le_min h2 h3))
  have mx3_le : ∀ x d₀ d₁ d₂ : ℝ, 0 ≤ x → d₀ ≤ x → d₁ ≤ x → d₂ ≤ x → mx3 d₀ d₁ d₂ ≤ x :=
    fun _ _ _ _ h0 h1 h2 h3 => max_le h0 (max_le h1 (max_le h2 h3))
  have mn3_ub : ∀ d₀ d₁ d₂ : ℝ,
      mn3 d₀ d₁ d₂ ≤ 0 ∧ mn3 d₀ d₁ d₂ ≤ d₀ ∧ mn3 d₀ d₁ d₂ ≤ d₁ ∧ mn3 d₀ d₁ d₂ ≤ d₂ :=
    fun _ _ _ =>
      ⟨min_le_left _ _,
       le_trans (min_le_right _ _) (min_le_left _ _),
       le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
       le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have mx3_lb : ∀ d₀ d₁ d₂ : ℝ,
      0 ≤ mx3 d₀ d₁ d₂ ∧ d₀ ≤ mx3 d₀ d₁ d₂ ∧ d₁ ≤ mx3 d₀ d₁ d₂ ∧ d₂ ≤ mx3 d₀ d₁ d₂ :=
    fun _ _ _ =>
      ⟨le_max_left _ _,
       le_trans (le_max_left _ _) (le_max_right _ _),
       le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
       le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hat3_swap12 : ∀ d₀ d₁ d₂ : ℝ, hat3 d₀ d₁ d₂ = hat3 d₀ d₂ d₁ := by
    intro d₀ d₁ d₂
    dsimp only [hat3, mn3, mx3]
    rw [min_comm d₁ d₂, max_comm d₁ d₂]
  have hat3_swap01 : ∀ d₀ d₁ d₂ : ℝ, hat3 d₀ d₁ d₂ = hat3 d₁ d₀ d₂ := by
    intro d₀ d₁ d₂
    dsimp only [hat3, mn3, mx3]
    rw [min_left_comm d₀ d₁ d₂, max_left_comm d₀ d₁ d₂]
  have hat3_120 : ∀ d₀ d₁ d₂ : ℝ, hat3 d₀ d₁ d₂ = hat3 d₁ d₂ d₀ :=
    fun d₀ d₁ d₂ => (hat3_swap01 d₀ d₁ d₂).trans (hat3_swap12 d₁ d₀ d₂)
  have hat3_201 : ∀ d₀ d₁ d₂ : ℝ, hat3 d₀ d₁ d₂ = hat3 d₂ d₀ d₁ :=
    fun d₀ d₁ d₂ => (hat3_swap12 d₀ d₁ d₂).trans (hat3_swap01 d₀ d₂ d₁)
  have hat3_210 : ∀ d₀ d₁ d₂ : ℝ, hat3 d₀ d₁ d₂ = hat3 d₂ d₁ d₀ :=
    fun d₀ d₁ d₂ => (hat3_120 d₀ d₁ d₂).trans (hat3_swap01 d₁ d₂ d₀)
  have hat3_ordered : ∀ (a b c : ℝ), 0 ≤ c → c ≤ b → b ≤ a → a ≤ 1 →
      hat3 a b c = 1 - a ∧
      hat3 (a - 1) b c = a - b ∧
      hat3 (a - 1) (b - 1) c = b - c ∧
      hat3 (a - 1) (b - 1) (c - 1) = c ∧
      (∀ r₀ r₁ r₂ : ℤ,
        ¬ (r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0) →
        ¬ (r₀ = 1 ∧ r₁ = 0 ∧ r₂ = 0) →
        ¬ (r₀ = 1 ∧ r₁ = 1 ∧ r₂ = 0) →
        ¬ (r₀ = 1 ∧ r₁ = 1 ∧ r₂ = 1) →
        hat3 (a - (r₀ : ℝ)) (b - (r₁ : ℝ)) (c - (r₂ : ℝ)) = 0) := by
    intro a b c hc0 hcb hba ha1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hmn1 := mn3_le 0 a b c le_rfl (by linarith) (by linarith) hc0
      have hmn2 := (mn3_ub a b c).1
      have hmx1 := mx3_le a a b c (by linarith) le_rfl hba (by linarith)
      have hmx2 := (mx3_lb a b c).2.1
      dsimp only [hat3]
      rw [max_eq_right (by linarith)]
      linarith
    · have hmn1 := mn3_le (a - 1) (a - 1) b c (by linarith) le_rfl (by linarith) (by linarith)
      have hmn2 := (mn3_ub (a - 1) b c).2.1
      have hmx1 := mx3_le b (a - 1) b c (by linarith) (by linarith) le_rfl hcb
      have hmx2 := (mx3_lb (a - 1) b c).2.2.1
      dsimp only [hat3]
      rw [max_eq_right (by linarith)]
      linarith
    · have hmn1 := mn3_le (b - 1) (a - 1) (b - 1) c (by linarith) (by linarith) le_rfl (by linarith)
      have hmn2 := (mn3_ub (a - 1) (b - 1) c).2.2.1
      have hmx1 := mx3_le c (a - 1) (b - 1) c hc0 (by linarith) (by linarith) le_rfl
      have hmx2 := (mx3_lb (a - 1) (b - 1) c).2.2.2
      dsimp only [hat3]
      rw [max_eq_right (by linarith)]
      linarith
    · have hmn1 := mn3_le (c - 1) (a - 1) (b - 1) (c - 1) (by linarith) (by linarith) (by linarith) le_rfl
      have hmn2 := (mn3_ub (a - 1) (b - 1) (c - 1)).2.2.2
      have hmx1 := mx3_le 0 (a - 1) (b - 1) (c - 1) le_rfl (by linarith) (by linarith) (by linarith)
      have hmx2 := (mx3_lb (a - 1) (b - 1) (c - 1)).1
      dsimp only [hat3]
      rw [max_eq_right (by linarith)]
      linarith
    · intro r₀ r₁ r₂ hn000 hn100 hn110 hn111
      obtain ⟨u0, u1, u2, u3⟩ := mn3_ub (a - (r₀ : ℝ)) (b - (r₁ : ℝ)) (c - (r₂ : ℝ))
      obtain ⟨l0, l1, l2, l3⟩ := mx3_lb (a - (r₀ : ℝ)) (b - (r₁ : ℝ)) (c - (r₂ : ℝ))
      dsimp only [hat3]
      apply max_eq_left
      by_cases hr0_lo : r₀ ≤ -1
      · have : (r₀ : ℝ) ≤ -1 := by exact_mod_cast hr0_lo
        linarith
      by_cases hr1_lo : r₁ ≤ -1
      · have : (r₁ : ℝ) ≤ -1 := by exact_mod_cast hr1_lo
        linarith
      by_cases hr2_lo : r₂ ≤ -1
      · have : (r₂ : ℝ) ≤ -1 := by exact_mod_cast hr2_lo
        linarith
      by_cases hr0_hi : 2 ≤ r₀
      · have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0_hi
        linarith
      by_cases hr1_hi : 2 ≤ r₁
      · have : (2 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr1_hi
        linarith
      by_cases hr2_hi : 2 ≤ r₂
      · have : (2 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr2_hi
        linarith
      have hb0 : r₀ = 0 ∨ r₀ = 1 := by omega
      have hb1 : r₁ = 0 ∨ r₁ = 1 := by omega
      have hb2 : r₂ = 0 ∨ r₂ = 1 := by omega
      rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · exfalso; exact hn000 ⟨rfl, rfl, rfl⟩
      · push_cast at u0 u1 u2 u3 l0 l1 l2 l3 ⊢; linarith
      · push_cast at u0 u1 u2 u3 l0 l1 l2 l3 ⊢; linarith
      · push_cast at u0 u1 u2 u3 l0 l1 l2 l3 ⊢; linarith
      · exfalso; exact hn100 ⟨rfl, rfl, rfl⟩
      · push_cast at u0 u1 u2 u3 l0 l1 l2 l3 ⊢; linarith
      · exfalso; exact hn110 ⟨rfl, rfl, rfl⟩
      · exfalso; exact hn111 ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · 
    rintro ⟨m₀, m₁, m₂⟩ k
    dsimp only
    constructor
    · fin_cases k <;>
      · simp only [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, det3Vec,
          PiLp.sub_apply, Int.cast_add, Int.cast_zero, Int.cast_one]
        norm_num
    · fin_cases k <;> simp [pkstKuhnTet, pkstZAdd]
  · 
    rintro ⟨m₀, m₁, m₂⟩ k lam hlam0 hlam1
    dsimp only
    set qt := pkstKuhnTet (m₀, m₁, m₂) k
    set y : R3 := lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
                  lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2
    have h0 := hlam0 0; have h1 := hlam0 1; have h2 := hlam0 2; have h3 := hlam0 3
    have hsum : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      simpa only [Fin.sum_univ_four] using hlam1
    have hlam0_eq : lam 0 = 1 - lam 1 - lam 2 - lam 3 := by linarith
    let f₀ : ℝ := y 0 - (m₀ : ℝ)
    let f₁ : ℝ := y 1 - (m₁ : ℝ)
    let f₂ : ℝ := y 2 - (m₂ : ℝ)
    have hHat_rel : ∀ q : PKSTZ3,
        kiosHat q y = hat3 (f₀ - ((q.1 - m₀ : ℤ) : ℝ))
                           (f₁ - ((q.2.1 - m₁ : ℤ) : ℝ))
                           (f₂ - ((q.2.2 - m₂ : ℤ) : ℝ)) := by
      rintro ⟨q₀, q₁, q₂⟩
      have e0 : y 0 - (q₀ : ℝ) = f₀ - ((q₀ - m₀ : ℤ) : ℝ) := by dsimp [f₀]; push_cast; ring
      have e1 : y 1 - (q₁ : ℝ) = f₁ - ((q₁ - m₁ : ℤ) : ℝ) := by dsimp [f₁]; push_cast; ring
      have e2 : y 2 - (q₂ : ℝ) = f₂ - ((q₂ - m₂ : ℤ) : ℝ) := by dsimp [f₂]; push_cast; ring
      rw [hHat_eq, e0, e1, e2]
    fin_cases k
    · 
      have hf₀ : f₀ = lam 1 + lam 2 + lam 3 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 2 + lam 3 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 3 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₀ f₁ f₂ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel]
        exact hoff (q₀ - m₀) (q₁ - m₁) (q₂ - m₂) (by omega) (by omega) (by omega) (by omega)
    · 
      have hf₀ : f₀ = lam 3 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 1 + lam 2 + lam 3 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 2 + lam 3 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₁ f₂ f₀ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel, hat3_120]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel, hat3_120]
        exact hoff (q₁ - m₁) (q₂ - m₂) (q₀ - m₀) (by omega) (by omega) (by omega) (by omega)
    · 
      have hf₀ : f₀ = lam 2 + lam 3 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 3 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 1 + lam 2 + lam 3 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₂ f₀ f₁ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel, hat3_201]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel, hat3_201]
        exact hoff (q₂ - m₂) (q₀ - m₀) (q₁ - m₁) (by omega) (by omega) (by omega) (by omega)
    · 
      have hf₀ : f₀ = lam 1 + lam 2 + lam 3 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 2 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 2 + lam 3 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₀ f₂ f₁ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel, hat3_swap12]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel, hat3_swap12]
        exact hoff (q₀ - m₀) (q₂ - m₂) (q₁ - m₁) (by omega) (by omega) (by omega) (by omega)
    · 
      have hf₀ : f₀ = lam 2 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 2 + lam 3 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 1 + lam 2 + lam 3 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₂ f₁ f₀ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel, hat3_210]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel, hat3_210]
        exact hoff (q₂ - m₂) (q₁ - m₁) (q₀ - m₀) (by omega) (by omega) (by omega) (by omega)
    · 
      have hf₀ : f₀ = lam 2 + lam 3 := by
        simp [f₀, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₁ : f₁ = lam 1 + lam 2 + lam 3 := by
        simp [f₁, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      have hf₂ : f₂ = lam 2 := by
        simp [f₂, y, qt, pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3]; rw [hlam0_eq]; ring
      obtain ⟨hv0, hv1, hv2, hv3, hoff⟩ :=
        hat3_ordered f₁ f₀ f₂ (by linarith) (by linarith) (by linarith) (by linarith)
      constructor
      · intro j; fin_cases j <;>
        · rw [hHat_rel, hat3_swap01]
          simp [qt, pkstKuhnTet, pkstZAdd]
          linarith
      · rintro ⟨q₀, q₁, q₂⟩ hq
        simp only [pkstTetZFinset, qt, pkstKuhnTet, pkstZAdd,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
        rw [hHat_rel, hat3_swap01]
        exact hoff (q₁ - m₁) (q₀ - m₀) (q₂ - m₂) (by omega) (by omega) (by omega) (by omega)
  · 
    intro δ hδ0 hδ4 y hy
    rcases abs_le.mp (hy 0) with ⟨hy0_lo, hy0_hi⟩
    rcases abs_le.mp (hy 1) with ⟨hy1_lo, hy1_hi⟩
    rcases abs_le.mp (hy 2) with ⟨hy2_lo, hy2_hi⟩
    constructor
    · rw [hHat_eq]
      simp only [Int.cast_zero, sub_zero]
      have hmn_ge : -δ ≤ mn3 (y 0) (y 1) (y 2) :=
        mn3_le (-δ) (y 0) (y 1) (y 2) (by linarith) hy0_lo hy1_lo hy2_lo
      have hmx_le : mx3 (y 0) (y 1) (y 2) ≤ δ :=
        mx3_le δ (y 0) (y 1) (y 2) hδ0 hy0_hi hy1_hi hy2_hi
      have h_inner : 1 - 2 * δ ≤ 1 + mn3 (y 0) (y 1) (y 2) - mx3 (y 0) (y 1) (y 2) := by
        linarith
      exact le_trans h_inner (le_max_right 0 _)
    · have hSplitCoord : ∀ t : ℝ, -δ ≤ t → t ≤ δ →
          ∃ di : ℤ,
            0 ≤ t - (di : ℝ) ∧ t - (di : ℝ) ≤ 1 ∧
            ((di = -1 ∧ 3 / 4 ≤ t - (di : ℝ)) ∨ (di = 0 ∧ t - (di : ℝ) ≤ 1 / 4)) := by
        intro t hlo hhi
        by_cases hneg : t < 0
        · exact ⟨-1, by push_cast; linarith, by push_cast; linarith,
            Or.inl ⟨rfl, by push_cast; linarith⟩⟩
        · exact ⟨0, by push_cast; linarith, by push_cast; linarith,
            Or.inr ⟨rfl, by push_cast; linarith⟩⟩
      obtain ⟨d₀, hf₀_0, hf₀_1, hd₀⟩ := hSplitCoord (y 0) hy0_lo hy0_hi
      obtain ⟨d₁, hf₁_0, hf₁_1, hd₁⟩ := hSplitCoord (y 1) hy1_lo hy1_hi
      obtain ⟨d₂, hf₂_0, hf₂_1, hd₂⟩ := hSplitCoord (y 2) hy2_lo hy2_hi
      set f₀ : ℝ := y 0 - (d₀ : ℝ)
      set f₁ : ℝ := y 1 - (d₁ : ℝ)
      set f₂ : ℝ := y 2 - (d₂ : ℝ)
      rcases le_total f₀ f₁ with h01 | h10
      · rcases le_total f₁ f₂ with h12 | h21
        · 
          refine ⟨((d₀, d₁, d₂), 4), ?_, ![1 - f₂, f₂ - f₁, f₀, f₁ - f₀], ?_, ?_, ?_⟩
          · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
            rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
            rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
            first | decide | linarith
          · intro j; fin_cases j <;> simp <;> linarith
          · rw [Fin.sum_univ_four]; dsimp; ring
          · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring
        · rcases le_total f₀ f₂ with h02 | h20
          · 
            refine ⟨((d₀, d₁, d₂), 1), ?_, ![1 - f₁, f₁ - f₂, f₂ - f₀, f₀], ?_, ?_, ?_⟩
            · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
              rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
              rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
              first | decide | linarith
            · intro j; fin_cases j <;> simp <;> linarith
            · rw [Fin.sum_univ_four]; dsimp; ring
            · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring
          · 
            refine ⟨((d₀, d₁, d₂), 5), ?_, ![1 - f₁, f₁ - f₀, f₂, f₀ - f₂], ?_, ?_, ?_⟩
            · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
              rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
              rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
              first | decide | linarith
            · intro j; fin_cases j <;> simp <;> linarith
            · rw [Fin.sum_univ_four]; dsimp; ring
            · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring
      · rcases le_total f₁ f₂ with h12 | h21
        · rcases le_total f₀ f₂ with h02 | h20
          · 
            refine ⟨((d₀, d₁, d₂), 2), ?_, ![1 - f₂, f₂ - f₀, f₀ - f₁, f₁], ?_, ?_, ?_⟩
            · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
              rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
              rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
              first | decide | linarith
            · intro j; fin_cases j <;> simp <;> linarith
            · rw [Fin.sum_univ_four]; dsimp; ring
            · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring
          · 
            refine ⟨((d₀, d₁, d₂), 3), ?_, ![1 - f₀, f₀ - f₂, f₁, f₂ - f₁], ?_, ?_, ?_⟩
            · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
              rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
              rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
              first | decide | linarith
            · intro j; fin_cases j <;> simp <;> linarith
            · rw [Fin.sum_univ_four]; dsimp; ring
            · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring
        · 
          refine ⟨((d₀, d₁, d₂), 0), ?_, ![1 - f₀, f₀ - f₁, f₁ - f₂, f₂], ?_, ?_, ?_⟩
          · rcases hd₀ with ⟨rfl, h0_ge⟩ | ⟨rfl, h0_le⟩ <;>
            rcases hd₁ with ⟨rfl, h1_ge⟩ | ⟨rfl, h1_le⟩ <;>
            rcases hd₂ with ⟨rfl, h2_ge⟩ | ⟨rfl, h2_le⟩ <;>
            first | decide | linarith
          · intro j; fin_cases j <;> simp <;> linarith
          · rw [Fin.sum_univ_four]; dsimp; ring
          · ext i; fin_cases i <;> · simp [pkstKuhnTet, pkstZAdd, kiosZPt, BraidClosure.mkR3, f₀, f₁, f₂]; ring

