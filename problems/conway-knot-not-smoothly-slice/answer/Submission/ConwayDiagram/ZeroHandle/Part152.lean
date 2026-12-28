import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part096
import Submission.ConwayDiagram.ZeroHandle.Part149
import Submission.ConwayDiagram.ZeroHandle.Part150
import Submission.ConwayDiagram.ZeroHandle.Part151

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_tau_rho_sep_and_cup_inj (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let D_lid := cut2cwLidSetP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) (pFund u) vMap us Q_u
      (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) isInt
    let Ψ_cup := cut2cwCupMap (vMap u) (pFund u) D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets (pFund u) lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
      M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
    IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
    (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
      (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
      (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
        (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
      F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      ∀ v ∈ usOf u,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
          (tChainInt u v b) (wChainInt u v b)) ∧
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
          (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)))) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    Ψ_lid '' D_lid = cut2cLocalLidSet K' h' c₁ δ vMap u b →
    Set.InjOn Ψ_lid D_lid →
    Cyl_u = cut2cSlantedCupModelSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt →
    (∀ T ∈ cupTets, 0 < tetDet T) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    (∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
    Set.InjOn Ψ_cup Cyl_u :=
by
  
  have finset3_swap23 : ∀ {α : Type} [DecidableEq α] (a b_x c : α),
      ({a, b_x, c} : Finset α) = {a, c, b_x} := by
    intro α _ a b_x c; ext z; simp; tauto
  have finset3_rot1 : ∀ {α : Type} [DecidableEq α] (a b_x c : α),
      ({b_x, c, a} : Finset α) = {a, b_x, c} := by
    intro α _ a b_x c; ext z; simp; tauto
  have finset3_rot2 : ∀ {α : Type} [DecidableEq α] (a b_x c : α),
      ({c, a, b_x} : Finset α) = {a, b_x, c} := by
    intro α _ a b_x c; ext z; simp; tauto
  have finset3_eq_insert_last : ∀ {α : Type} [DecidableEq α] (a b_x c : α),
      ({a, b_x, c} : Finset α) = insert c {a, b_x} := by
    intro α _ a b_x c; ext z; simp; tauto
  have finset4_congr3 : ∀ {α : Type} [DecidableEq α] {a₁ a₂ a₃ b₁ b₂ b₃ d : α},
      ({a₁, a₂, a₃} : Finset α) = {b₁, b₂, b₃} →
      ({a₁, a₂, a₃, d} : Finset α) = {b₁, b₂, b₃, d} := by
    intro α _ a₁ a₂ a₃ b₁ b₂ b₃ d h; ext z
    have hm : z ∈ ({a₁, a₂, a₃} : Finset α) ↔ z ∈ ({b₁, b₂, b₃} : Finset α) := by rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  have finset4_swap23 : ∀ {α : Type} [DecidableEq α] (a b_x c d : α),
      ({a, b_x, c, d} : Finset α) = {a, c, b_x, d} := by
    intro α _ a b_x c d; ext z; simp; tauto
  have finset2_sub3 : ∀ {α : Type} [DecidableEq α] (a b_x c : α),
      ({a, b_x} : Finset α) ⊆ {a, b_x, c} := by
    intro α _ a b_x c z hz; simp at hz ⊢; tauto
  have finset3_sub4_3 : ∀ {α : Type} [DecidableEq α] (a b_x c d : α),
      ({a, b_x, c} : Finset α) ⊆ {a, b_x, c, d} := by
    intro α _ a b_x c d z hz; simp at hz ⊢; tauto
  have finset3_sub4_4 : ∀ {α : Type} [DecidableEq α] (a b_x c d : α),
      ({a, b_x, d} : Finset α) ⊆ {a, b_x, c, d} := by
    intro α _ a b_x c d z hz; simp at hz ⊢; tauto
  have not_notMem_and : ∀ {α : Type} {x_el : α} {l₁ l₂ : List α},
      ¬ (x_el ∉ l₁ ∧ x_el ∉ l₂) → x_el ∈ l₁ ∨ x_el ∈ l₂ := by
    intro α x_el l₁ l₂ h; by_contra hc
    exact h ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩

  
  have hPairFlat : ∀ {α : Type} (m : ℕ) (F G : Fin m → α),
      let L := (List.finRange m).flatMap (fun r => [F r, G r])
      L.length = 2 * m ∧
      (∀ (a : ℕ) (ha : a < m) (h0 : 2 * a < L.length) (h1 : 2 * a + 1 < L.length),
        L[2 * a]'h0 = F ⟨a, ha⟩ ∧ L[2 * a + 1]'h1 = G ⟨a, ha⟩) := by
    intro α m
    induction m with
    | zero => exact fun _ _ => ⟨by simp, fun _ ha => by omega⟩
    | succ m ih =>
      intro F G L
      have hSplit : L = [F 0, G 0] ++ (List.finRange m).flatMap (fun r => [F r.succ, G r.succ]) := by
        dsimp [L]; rw [List.finRange_succ]; simp [List.flatMap_cons, List.flatMap_map]
      obtain ⟨hLen0, hGet0⟩ := ih (fun r => F r.succ) (fun r => G r.succ)
      have hLen : L.length = 2 * (m + 1) := by rw [hSplit, List.length_append, hLen0]; simp; omega
      refine ⟨hLen, fun a ha h0 h1 => ?_⟩
      cases a with
      | zero => simp [hSplit]
      | succ a' =>
        have ha' : a' < m := Nat.lt_of_succ_lt_succ ha
        have h0' : 2 * a' < ((List.finRange m).flatMap (fun r => [F r.succ, G r.succ])).length := by
          rw [hLen0]; omega
        have h1' : 2 * a' + 1 < ((List.finRange m).flatMap (fun r => [F r.succ, G r.succ])).length := by
          rw [hLen0]; omega
        obtain ⟨hG0, hG1⟩ := hGet0 a' ha' h0' h1'
        have hge0 : ([F 0, G 0] : List α).length ≤ 2 * (a' + 1) := by dsimp; omega
        have hge1 : ([F 0, G 0] : List α).length ≤ 2 * (a' + 1) + 1 := by dsimp; omega
        have hL0 : L[2 * (a' + 1)]'h0 =
            ((List.finRange m).flatMap (fun r => [F r.succ, G r.succ]))[2 * (a' + 1) - ([F 0, G 0] : List α).length]'(by
              rw [hLen0]; dsimp; omega) := by
          simp only [hSplit]; exact List.getElem_append_right hge0
        have hL1 : L[2 * (a' + 1) + 1]'h1 =
            ((List.finRange m).flatMap (fun r => [F r.succ, G r.succ]))[2 * (a' + 1) + 1 - ([F 0, G 0] : List α).length]'(by
              rw [hLen0]; dsimp; omega) := by
          simp only [hSplit]; exact List.getElem_append_right hge1
        have idx0 : 2 * (a' + 1) - ([F 0, G 0] : List α).length = 2 * a' := by dsimp; omega
        have idx1 : 2 * (a' + 1) + 1 - ([F 0, G 0] : List α).length = 2 * a' + 1 := by dsimp; omega
        have hSucc : (⟨a' + 1, ha⟩ : Fin (m + 1)) = (⟨a', ha'⟩ : Fin m).succ := rfl
        rw [hL0, hL1, hSucc]
        exact ⟨by simpa only [idx0] using hG0, by simpa only [idx1] using hG1⟩

  have hRimBdry : ∀ {n : ℕ} (v_u v_v : Fin n)
      (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n))
      (_hm1 : 1 ≤ wC.length) (htLen : wC.length = tC.length),
      let m := wC.length
      let rim := cut2cBdryEdgeRimSimps v_u v_v tC wC
      rim.length = 2 * m ∧
      (∀ (a : ℕ) (ha : a < m) (h0 : 2 * a < rim.length) (h1 : 2 * a + 1 < rim.length),
        rim[2 * a]'h0 = ({v_u, v_v, wC[a]'ha} : Finset (Fin n)) ∧
        rim[2 * a + 1]'h1 = zhTetFinset (tC[a]'(htLen ▸ ha))) ∧
      (∀ d, rim.getLastD d = zhTetFinset (tC[m - 1]'(by omega))) := by
    intro n v_u v_v tC wC hm1 htLen m rim
    have hp := hPairFlat m
      (fun r => ({v_u, v_v, wC[r.val]'r.isLt} : Finset (Fin n)))
      (fun r => zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)))
    have hRimLen : rim.length = 2 * m := hp.1
    have hGetD : ∀ (a : ℕ) (ha : a < m),
        tC.getD a (v_u, v_u, v_u, v_u) = tC[a]'(htLen ▸ ha) := by
      intro a ha
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (htLen ▸ ha)]; rfl
    refine ⟨hRimLen, fun a ha h0 h1 => ?_, fun d => ?_⟩
    · obtain ⟨he0, he1⟩ := hp.2 a ha h0 h1
      rw [hGetD a ha] at he1; exact ⟨he0, he1⟩
    · have hLastLt : 2 * (m - 1) + 1 < rim.length := by rw [hRimLen]; omega
      have hIdx : rim.length - 1 = 2 * (m - 1) + 1 := by rw [hRimLen]; omega
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by rw [hRimLen]; omega)]
      simp only [Option.getD_some, hIdx]
      have hm1_lt : m - 1 < m := by omega
      have h0' : 2 * (m - 1) < rim.length := by rw [hRimLen]; omega
      have he1 := (hp.2 (m - 1) hm1_lt h0' hLastLt).2
      rwa [hGetD (m - 1) hm1_lt] at he1

  have hRimInt : ∀ {n : ℕ} (v_u v_v : Fin n)
      (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n))
      (_hm1 : 1 ≤ wC.length) (htLen : wC.length + 1 = tC.length),
      let m := wC.length
      let R := cut2cIntEdgeRimSimps v_u v_v tC wC
      R.length = 2 * m + 1 ∧
      (∀ (b_idx : ℕ) (hb : b_idx < tC.length) (h2b : 2 * b_idx < R.length),
        R[2 * b_idx]'h2b = zhTetFinset (tC[b_idx]'hb)) ∧
      (∀ (a : ℕ) (ha : a < m) (h2a : 2 * a + 1 < R.length),
        R[2 * a + 1]'h2a = ({v_u, v_v, wC[a]'ha} : Finset (Fin n))) := by
    intro n v_u v_v tC wC hm1 htLen m R
    let pre := (List.finRange m).flatMap (fun r =>
      [zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)),
       ({v_u, v_v, wC[r.val]'r.isLt} : Finset (Fin n))])
    have hp := hPairFlat m
      (fun r => zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)))
      (fun r => ({v_u, v_v, wC[r.val]'r.isLt} : Finset (Fin n)))
    have hPreLen : pre.length = 2 * m := hp.1
    have hGetD : ∀ (a : ℕ) (ha : a < tC.length),
        tC.getD a (v_u, v_u, v_u, v_u) = tC[a]'ha := by
      intro a ha; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
    have htLast : tC.getLast? = some (tC[m]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp only [show tC.length - 1 = m by omega]
      exact List.getElem?_eq_getElem (by omega)
    have hREq : R = pre ++ [zhTetFinset (tC[m]'(by omega))] := by
      dsimp [R, cut2cIntEdgeRimSimps, pre, m]; rw [htLast]
    have hRLen : R.length = 2 * m + 1 := by rw [hREq, List.length_append, hPreLen]; simp
    refine ⟨hRLen, fun b_idx hb h2b => ?_, fun a ha h2a => ?_⟩
    · by_cases hbm : b_idx < m
      · have h0' : 2 * b_idx < pre.length := by rw [hPreLen]; omega
        have h1' : 2 * b_idx + 1 < pre.length := by rw [hPreLen]; omega
        simp only [hREq]; rw [List.getElem_append_left h0']
        have he0 := (hp.2 b_idx hbm h0' h1').1
        rwa [hGetD b_idx hb] at he0
      · have hb_eq : b_idx = m := by omega
        subst hb_eq; simp only [hREq]
        rw [List.getElem_append_right (by rw [hPreLen])]; simp
    · have h0' : 2 * a < pre.length := by rw [hPreLen]; omega
      have h1' : 2 * a + 1 < pre.length := by rw [hPreLen]; omega
      simp only [hREq]; rw [List.getElem_append_left h1']
      exact (hp.2 a ha h0' h1').2

  
  have hConeCombo : ∀ {p₀ : ℝ × ℝ} {D_s S_sub : Set (ℝ × ℝ)},
      Convex ℝ S_sub → S_sub ⊆ D_s →
      ∀ {q₁ q₂ q₃ : ℝ × ℝ}, q₁ ∈ S_sub → q₂ ∈ S_sub → q₃ ∈ S_sub →
      ∀ {b₀ b₁ b₂ b₃ : ℝ}, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        b₀ + b₁ + b₂ + b₃ = 1 →
        b₀ • cut2cMkColPt 0 p₀ + b₁ • cut2cMkColPt 1 q₁ +
          b₂ • cut2cMkColPt 1 q₂ + b₃ • cut2cMkColPt 1 q₃ ∈
          cut2cwLidConeSet p₀ D_s := by
    intro p₀ D_s S_sub hConv hSub q₁ q₂ q₃ hq₁ hq₂ hq₃ b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbSum
    let x := b₀ • cut2cMkColPt 0 p₀ + b₁ • cut2cMkColPt 1 q₁ +
      b₂ • cut2cMkColPt 1 q₂ + b₃ • cut2cMkColPt 1 q₃
    have hx1 : x 1 = b₁ + b₂ + b₃ := by simp [x, cut2cMkColPt, BraidClosure.mkR3]
    have hxProj : cut2cProj02 x = b₀ • p₀ + b₁ • q₁ + b₂ • q₂ + b₃ • q₃ := by
      ext <;> simp [x, cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]
    refine ⟨⟨by rw [hx1]; linarith, by rw [hx1]; linarith⟩, ?_⟩
    by_cases hτ0 : b₁ + b₂ + b₃ = 0
    · left
      have hb10 : b₁ = 0 := by linarith
      have hb20 : b₂ = 0 := by linarith
      have hb30 : b₃ = 0 := by linarith
      have hb01 : b₀ = 1 := by linarith
      refine ⟨by rw [hx1, hτ0], ?_⟩
      rw [hxProj, hb01, hb10, hb20, hb30]; simp
    · right
      have hτ_pos : 0 < b₁ + b₂ + b₃ := lt_of_le_of_ne (by linarith) (Ne.symm hτ0)
      refine ⟨by rw [hx1]; exact hτ_pos, ?_⟩
      let τ := b₁ + b₂ + b₃
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      have hRayEq : p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) =
          (b₁ / τ) • q₁ + (b₂ / τ) • q₂ + (b₃ / τ) • q₃ := by
        rw [hx1, hxProj, show b₀ = 1 - τ by dsimp [τ]; linarith]
        ext <;> {
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          dsimp [τ]; field_simp [hτ_ne]; ring
        }
      rw [hRayEq]
      refine hSub ?_
      by_cases hb12 : b₁ + b₂ = 0
      · have hb10 : b₁ = 0 := by linarith
        have hb20 : b₂ = 0 := by linarith
        have hb3τ : b₃ = τ := by dsimp [τ]; linarith
        rw [hb10, hb20, hb3τ, zero_div, div_self hτ_ne]; simpa using hq₃
      · have hb12_pos : 0 < b₁ + b₂ := lt_of_le_of_ne (by linarith) (Ne.symm hb12)
        have hb12_ne : b₁ + b₂ ≠ 0 := ne_of_gt hb12_pos
        have hq12 : (b₁ / (b₁ + b₂)) • q₁ + (b₂ / (b₁ + b₂)) • q₂ ∈ S_sub :=
          hConv hq₁ hq₂ (div_nonneg hb₁ (by linarith)) (div_nonneg hb₂ (by linarith))
            (by field_simp [hb12_ne])
        have hReassoc : (b₁ / τ) • q₁ + (b₂ / τ) • q₂ + (b₃ / τ) • q₃ =
            ((b₁ + b₂) / τ) • ((b₁ / (b₁ + b₂)) • q₁ + (b₂ / (b₁ + b₂)) • q₂) +
              (b₃ / τ) • q₃ := by
          ext <;> {
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hτ_ne, hb12_ne]
          }
        rw [hReassoc]
        exact hConv hq12 hq₃ (div_nonneg (by linarith) (by linarith)) (div_nonneg hb₃ (by linarith))
          (by dsimp [τ]; field_simp [hτ_ne])

  have hCramer : ∀ (T : Tet3), 0 < tetDet T → ∀ x ∈ polyCellSet (tetCell T),
      let b_c := cut2cwTetBary T x
      (∀ m : Fin 4, 0 ≤ b_c m) ∧ (∑ m : Fin 4, b_c m = 1) ∧
      b_c 0 • T.1 + b_c 1 • T.2.1 + b_c 2 • T.2.2.1 + b_c 3 • T.2.2.2 = x := by
    intro T hDet x hx b_c
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hInnerCross : ∀ (u_v v_v w_v : R3), inner ℝ (crossR3 u_v v_v) w_v = det3Vec w_v u_v v_v := by
      intro u_v v_v w_v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3, det3Vec]
      ring
    have hN1 : inner ℝ (tetNormal1 T) (x - T.1) = tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
      unfold tetNormal1 tetDet; rw [hInnerCross]
    have hN2 : inner ℝ (tetNormal2 T) (x - T.1) = tetDet (T.1, T.2.1, x, T.2.2.2) := by
      unfold tetNormal2 tetDet; rw [hInnerCross]; simp [det3Vec]; ring
    have hN3 : inner ℝ (tetNormal3 T) (x - T.1) = tetDet (T.1, T.2.1, T.2.2.1, x) := by
      unfold tetNormal3 tetDet; rw [hInnerCross]; simp [det3Vec]; ring
    have hSumDet :
        tetDet (x, T.2.1, T.2.2.1, T.2.2.2) +
        tetDet (T.1, x, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, x, T.2.2.2) +
        tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
      unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
    have hSum1 : ∑ m : Fin 4, b_c m = 1 := by
      rw [Fin.sum_univ_four]; dsimp [b_c, cut2cwTetBary]; field_simp [hD_ne]; linarith [hSumDet]
    have hPoly : ∀ j : Fin 3,
        tetDet (x, T.2.1, T.2.2.1, T.2.2.2) * T.1 j +
        tetDet (T.1, x, T.2.2.1, T.2.2.2) * T.2.1 j +
        tetDet (T.1, T.2.1, x, T.2.2.2) * T.2.2.1 j +
        tetDet (T.1, T.2.1, T.2.2.1, x) * T.2.2.2 j = tetDet T * x j := by
      intro j; fin_cases j
      · change _ * T.1 0 + _ * T.2.1 0 + _ * T.2.2.1 0 + _ * T.2.2.2 0 = tetDet T * x 0
        unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
      · change _ * T.1 1 + _ * T.2.1 1 + _ * T.2.2.1 1 + _ * T.2.2.2 1 = tetDet T * x 1
        unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
      · change _ * T.1 2 + _ * T.2.1 2 + _ * T.2.2.1 2 + _ * T.2.2.2 2 = tetDet T * x 2
        unfold tetDet det3Vec; simp only [PiLp.sub_apply]; ring
    have hComb : b_c 0 • T.1 + b_c 1 • T.2.1 + b_c 2 • T.2.2.1 + b_c 3 • T.2.2.2 = x := by
      ext j
      change (b_c 0 • T.1 + b_c 1 • T.2.1 + b_c 2 • T.2.2.1 + b_c 3 • T.2.2.2) j = x j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [b_c, cut2cwTetBary]; field_simp [hD_ne]; linarith [hPoly j]
    simp only [polyCellSet, tetCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hx
    rcases hx with ⟨hc1, hc2, hc3, hc0⟩
    have hb1 : 0 ≤ b_c 1 := by
      have h0 : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
        rw [inner_sub_right]; simp only [inner_neg_left] at hc1; linarith
      rw [hN1] at h0; exact div_nonneg h0 (le_of_lt hDet)
    have hb2 : 0 ≤ b_c 2 := by
      have h0 : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
        rw [inner_sub_right]; simp only [inner_neg_left] at hc2; linarith
      rw [hN2] at h0; exact div_nonneg h0 (le_of_lt hDet)
    have hb3 : 0 ≤ b_c 3 := by
      have h0 : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
        rw [inner_sub_right]; simp only [inner_neg_left] at hc3; linarith
      rw [hN3] at h0; exact div_nonneg h0 (le_of_lt hDet)
    have hb0 : 0 ≤ b_c 0 := by
      have hleD : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by rw [inner_sub_right]; linarith
      have hN0_eq : inner ℝ (tetNormal0 T) (x - T.1) =
          tetDet (T.1, x, T.2.2.1, T.2.2.2) +
          tetDet (T.1, T.2.1, x, T.2.2.2) +
          tetDet (T.1, T.2.1, T.2.2.1, x) := by
        unfold tetNormal0; rw [inner_add_left, inner_add_left, hN1, hN2, hN3]
      exact div_nonneg (by linarith) (le_of_lt hDet)
    refine ⟨fun m => ?_, hSum1, hComb⟩
    fin_cases m
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3

  
  have hSecPairUniq : ∀ {n : ℕ} (vM : Fin N₂ → Fin n), Function.Injective vM →
      ∀ (u₀ : Fin N₂) (us_l : List (Fin N₂)), 3 ≤ us_l.length → us_l.Nodup → u₀ ∉ us_l →
      ∀ (a₁ a₂ : Fin us_l.length),
        ({vM u₀, vM (us_l[a₁.val]'a₁.isLt),
          vM (us_l[(a₁.val + 1) % us_l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a₁.isLt)))} : Finset (Fin n)) =
        {vM u₀, vM (us_l[a₂.val]'a₂.isLt),
          vM (us_l[(a₂.val + 1) % us_l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a₂.isLt)))} →
        a₁ = a₂ := by
    intro n vM hvM u₀ us_l hk3 hus_nd hu_not a₁ a₂ hEq
    have hk_pos : 0 < us_l.length := by omega
    let n₁ : Fin us_l.length := ⟨(a₁.val + 1) % us_l.length, Nat.mod_lt _ hk_pos⟩
    let n₂ : Fin us_l.length := ⟨(a₂.val + 1) % us_l.length, Nat.mod_lt _ hk_pos⟩
    have hEq' : ({vM u₀, vM (us_l[a₁.val]'a₁.isLt), vM (us_l[n₁.val]'n₁.isLt)} : Finset (Fin n)) =
        {vM u₀, vM (us_l[a₂.val]'a₂.isLt), vM (us_l[n₂.val]'n₂.isLt)} := hEq
    have hIdxEq : ∀ x y : Fin us_l.length, vM (us_l[x.val]'x.isLt) = vM (us_l[y.val]'y.isLt) → x.val = y.val :=
      fun x y hxy => (hus_nd.getElem_inj_iff (hi := x.isLt) (hj := y.isLt)).mp (hvM hxy)
    have hNeU : ∀ x : Fin us_l.length, vM (us_l[x.val]'x.isLt) ≠ vM u₀ :=
      fun x hx => hu_not (hvM hx ▸ List.getElem_mem x.isLt)
    have hm₁ : vM (us_l[a₁.val]'a₁.isLt) ∈
        ({vM u₀, vM (us_l[a₂.val]'a₂.isLt), vM (us_l[n₂.val]'n₂.isLt)} : Finset (Fin n)) := by
      rw [← hEq']; simp
    have hm₂ : vM (us_l[n₁.val]'n₁.isLt) ∈
        ({vM u₀, vM (us_l[a₂.val]'a₂.isLt), vM (us_l[n₂.val]'n₂.isLt)} : Finset (Fin n)) := by
      rw [← hEq']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
    have hc₁ : a₁.val = a₂.val ∨ a₁.val = n₂.val := by
      rcases hm₁ with h | h | h
      · exact absurd h (hNeU a₁)
      · exact Or.inl (hIdxEq a₁ a₂ h)
      · exact Or.inr (hIdxEq a₁ n₂ h)
    have hc₂ : n₁.val = a₂.val ∨ n₁.val = n₂.val := by
      rcases hm₂ with h | h | h
      · exact absurd h (hNeU n₁)
      · exact Or.inl (hIdxEq n₁ a₂ h)
      · exact Or.inr (hIdxEq n₁ n₂ h)
    rcases hc₁ with ha | ha
    · exact Fin.ext ha
    · have hn1_ne_a1 : n₁.val ≠ a₁.val := by
        dsimp [n₁]; have := a₁.isLt
        by_cases hlt : a₁.val + 1 < us_l.length
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show a₁.val + 1 = us_l.length by omega, Nat.mod_self]; omega
      rcases hc₂ with hb | hb
      · dsimp [n₁, n₂] at ha hb
        have := a₁.isLt; have := a₂.isLt
        by_cases hlt1 : a₁.val + 1 < us_l.length <;> by_cases hlt2 : a₂.val + 1 < us_l.length
        · rw [Nat.mod_eq_of_lt hlt1] at hb; rw [Nat.mod_eq_of_lt hlt2] at ha; omega
        · rw [show a₂.val + 1 = us_l.length by omega, Nat.mod_self] at ha
          rw [Nat.mod_eq_of_lt hlt1] at hb; omega
        · rw [show a₁.val + 1 = us_l.length by omega, Nat.mod_self] at hb
          rw [Nat.mod_eq_of_lt hlt2] at ha; omega
        · exact Fin.ext (by omega)
      · exact absurd (hb.trans ha.symm) hn1_ne_a1

  have hCoreRecov : ∀ {n : ℕ} (vM : Fin N₂ → Fin n), Function.Injective vM →
      ∀ (u₀ : Fin N₂) (us_l : List (Fin N₂)) (Q_l : List (ℝ × ℝ)) (hlen : Q_l.length = us_l.length),
      us_l.Nodup → u₀ ∉ us_l →
      ∀ (p₀ : ℝ × ℝ) (i : Fin us_l.length) (α₀ α₁ α₂ : ℝ) (z : Fin n → ℝ),
        z = α₀ • simpBarycenter n {vM u₀} +
          α₁ • simpBarycenter n {vM (us_l[i.val]'i.isLt)} +
          α₂ • simpBarycenter n
            {vM (us_l[(i.val + 1) % us_l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} →
        α₀ • p₀ + α₁ • (Q_l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) +
          α₂ • (Q_l[(i.val + 1) % us_l.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) =
        z (vM u₀) • p₀ +
          ∑ r : Fin us_l.length, z (vM (us_l[r.val]'r.isLt)) • (Q_l[r.val]'(Nat.lt_of_lt_of_eq r.isLt hlen.symm)) := by
    intro n vM hvM u₀ us_l Q_l hlen hus_nd hu_not p₀ i α₀ α₁ α₂ z hz
    let next : Fin us_l.length := ⟨(i.val + 1) % us_l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hz' : z = α₀ • simpBarycenter n {vM u₀} +
        α₁ • simpBarycenter n {vM (us_l[i.val]'i.isLt)} +
        α₂ • simpBarycenter n {vM (us_l[next.val]'next.isLt)} := hz
    have hNeU : ∀ r : Fin us_l.length, vM (us_l[r.val]'r.isLt) ≠ vM u₀ :=
      fun r hr => hu_not (hvM hr ▸ List.getElem_mem r.isLt)
    have hIdxInj : ∀ r₁ r₂ : Fin us_l.length,
        vM (us_l[r₁.val]'r₁.isLt) = vM (us_l[r₂.val]'r₂.isLt) ↔ r₁ = r₂ := by
      intro r₁ r₂; constructor
      · exact fun hEq => Fin.ext ((hus_nd.getElem_inj_iff (hi := r₁.isLt) (hj := r₂.isLt)).mp (hvM hEq))
      · intro hEq; rw [hEq]
    have hSingleBary : ∀ (w y : Fin n), simpBarycenter n {w} y = if y = w then 1 else 0 := by
      intro w y; simp [simpBarycenter]
    have hz_u : z (vM u₀) = α₀ := by
      rw [hz']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleBary, ite_true,
        Ne.symm (hNeU i), Ne.symm (hNeU next), ite_false]
      ring
    have hz_r : ∀ r : Fin us_l.length,
        z (vM (us_l[r.val]'r.isLt)) = (if r = i then α₁ else 0) + (if r = next then α₂ else 0) := by
      intro r; rw [hz']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleBary, hNeU r, ite_false, hIdxInj]
      by_cases hri : r = i <;> by_cases hrn : r = next <;> simp [hri, hrn]
    rw [hz_u]
    have hSum : (∑ r : Fin us_l.length,
        z (vM (us_l[r.val]'r.isLt)) • (Q_l[r.val]'(Nat.lt_of_lt_of_eq r.isLt hlen.symm))) =
        α₁ • (Q_l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) +
        α₂ • (Q_l[next.val]'(Nat.lt_of_lt_of_eq next.isLt hlen.symm)) := by
      simp only [hz_r, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSum, add_assoc]

  have hFlagAnnLaw : ∀ {n : ℕ} (h_fn : Fin n → ℝ) (c₀ δ₀ : ℝ), 0 < δ₀ →
      ∀ (C2 tetS s : Finset (Fin n)) (v_u : Fin n),
        v_u ∈ C2 → v_u ∈ s → s ⊆ tetS →
        (∀ b_w ∈ tetS \ C2, 3 * δ₀ ≤ |h_fn b_w - c₀|) →
        let p_s := cut2cFlagPt n h_fn c₀ δ₀ C2 s
        0 ≤ p_s v_u ∧ ∀ y ∈ C2, p_s y = if y ∈ s then p_s v_u else 0 := by
    intro n h_fn c₀ δ₀ hδ0 C2 tetS s v_u hvu_C2 hvu_s hs_sub h3δ p_s
    let sA := s ∩ C2
    let sB := s \ C2
    by_cases hsB0 : sB.card = 0
    · have hp_eq : p_s = simpBarycenter n s := if_pos hsB0
      have hp_vu : p_s v_u = (1 : ℝ) / (s.card : ℝ) := by rw [hp_eq]; simp [simpBarycenter, hvu_s]
      exact ⟨by rw [hp_vu]; positivity, fun y _ => by rw [hp_eq]; simp [simpBarycenter, hvu_s]⟩
    · have hp_eq : p_s = ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
          ∑ u_a ∈ sA, ∑ b_w ∈ sB, cut2cCrossPt n h_fn c₀ δ₀ u_a b_w := if_neg hsB0
      let S_sum : ℝ := ∑ b_w ∈ sB, (1 - δ₀ / |h_fn b_w - c₀|)
      let μ : ℝ := ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ * S_sum
      have hμ_nonneg : 0 ≤ μ := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b_w hb_w => ?_)
        have hb_tet : b_w ∈ tetS \ C2 :=
          Finset.mem_sdiff.mpr ⟨hs_sub (Finset.mem_sdiff.mp hb_w).1, (Finset.mem_sdiff.mp hb_w).2⟩
        have h3 : 3 * δ₀ ≤ |h_fn b_w - c₀| := h3δ b_w hb_tet
        have hdiv : δ₀ / |h_fn b_w - c₀| ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hp_y : ∀ y ∈ C2, p_s y = if y ∈ s then μ else 0 := by
        intro y hyC2
        rw [hp_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have hInner : ∀ u_a ∈ sA,
            (∑ b_w ∈ sB, cut2cCrossPt n h_fn c₀ δ₀ u_a b_w) y = if y = u_a then S_sum else 0 := by
          intro u_a _; rw [Finset.sum_apply]
          have hTerm : ∀ b_w ∈ sB,
              cut2cCrossPt n h_fn c₀ δ₀ u_a b_w y =
                if y = u_a then 1 - δ₀ / |h_fn b_w - c₀| else 0 := by
            intro b_w hb_w
            have hy_ne_b : y ≠ b_w := fun hEq => (Finset.mem_sdiff.mp hb_w).2 (hEq ▸ hyC2)
            simp [cut2cCrossPt, Pi.single_apply, hy_ne_b]
          rw [Finset.sum_congr rfl hTerm]
          by_cases hyu : y = u_a <;> simp [hyu, S_sum]
        rw [Finset.sum_congr rfl hInner, Finset.sum_ite_eq]
        have hMemiff : (y ∈ sA) ↔ (y ∈ s) := by simp [sA, hyC2]
        by_cases hys : y ∈ s
        · rw [if_pos (hMemiff.mpr hys), if_pos hys]
        · rw [if_neg (mt hMemiff.mp hys), if_neg hys, mul_zero]
      have hp_vu : p_s v_u = μ := by rw [hp_y v_u hvu_C2, if_pos hvu_s]
      exact ⟨hp_vu ▸ hμ_nonneg, fun y hyC2 => by rw [hp_y y hyC2, hp_vu]⟩

  have hGradedUniq : ∀ {n : ℕ} (p_fl : Finset (Fin n) → (Fin n → ℝ))
      (C2 : Finset (Fin n)) (P_tet : Finset (Fin n) → Prop),
      (∀ {a b_s : Finset (Fin n)}, a ⊆ b_s → P_tet b_s → P_tet a) →
      (∀ (F₁ F₂ : List (Finset (Fin n))) (α β : Finset (Fin n) → ℝ),
        (∀ s ∈ F₁, (s ∩ C2).Nonempty ∧ P_tet s ∧ 0 < α s) →
        (∀ s ∈ F₂, (s ∩ C2).Nonempty ∧ P_tet s ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b_s ∈ F₁, a ⊆ b_s ∨ b_s ⊆ a) →
        (∀ a ∈ F₂, ∀ b_s ∈ F₂, a ⊆ b_s ∨ b_s ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • p_fl s) = (∑ s ∈ F₂.toFinset, β s • p_fl s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
      ∀ (S₁ S₂ : Fin 4 → Finset (Fin n)) (w₁ w₂ : Fin 4 → ℝ),
        (∀ m : Fin 4, (S₁ m).card = m.val + 1) →
        (∀ m : Fin 4, (S₂ m).card = m.val + 1) →
        (∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S₁ m₁ ⊆ S₁ m₂) →
        (∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S₂ m₁ ⊆ S₂ m₂) →
        (S₁ 0 ∩ C2).Nonempty → (S₂ 0 ∩ C2).Nonempty →
        P_tet (S₁ 3) → P_tet (S₂ 3) →
        (∀ m : Fin 4, 0 ≤ w₁ m) → (∀ m : Fin 4, 0 ≤ w₂ m) →
        (∑ m : Fin 4, w₁ m • p_fl (S₁ m)) = (∑ m : Fin 4, w₂ m • p_fl (S₂ m)) →
        ∀ m : Fin 4, w₁ m = w₂ m ∧ (0 < w₁ m → S₁ m = S₂ m) := by
    intro n p_fl C2 P_tet hSubP hFU S₁ S₂ w₁ w₂ hCard₁ hCard₂ hMono₁ hMono₂ hNe₁ hNe₂ hTet₁ hTet₂ hw₁ hw₂ hSumEq
    classical
    let α_of : (Fin 4 → ℝ) → Finset (Fin n) → ℝ := fun w s =>
      if s.card = 1 then w 0 else if s.card = 2 then w 1 else if s.card = 3 then w 2 else w 3
    have hInj₁ : Function.Injective S₁ := fun a b_m hab => by
      have h1 := hCard₁ a; have h2 := hCard₁ b_m; rw [hab] at h1; exact Fin.ext (by omega)
    have hInj₂ : Function.Injective S₂ := fun a b_m hab => by
      have h1 := hCard₂ a; have h2 := hCard₂ b_m; rw [hab] at h1; exact Fin.ext (by omega)
    have hAlpha₁ : ∀ m : Fin 4, α_of w₁ (S₁ m) = w₁ m := by intro m; fin_cases m <;> simp [α_of, hCard₁]
    have hAlpha₂ : ∀ m : Fin 4, α_of w₂ (S₂ m) = w₂ m := by intro m; fin_cases m <;> simp [α_of, hCard₂]
    let I₁ : Finset (Fin 4) := Finset.univ.filter (fun m => 0 < w₁ m)
    let I₂ : Finset (Fin 4) := Finset.univ.filter (fun m => 0 < w₂ m)
    let F₁ : List (Finset (Fin n)) := (I₁.image S₁).toList
    let F₂ : List (Finset (Fin n)) := (I₂.image S₂).toList
    have hF₁_set : F₁.toFinset = I₁.image S₁ := Finset.toList_toFinset _
    have hF₂_set : F₂.toFinset = I₂.image S₂ := Finset.toList_toFinset _
    have hSum₁ : (∑ s ∈ F₁.toFinset, α_of w₁ s • p_fl s) = ∑ m : Fin 4, w₁ m • p_fl (S₁ m) := by
      rw [hF₁_set, Finset.sum_image (fun a _ b_m _ hab => hInj₁ hab)]
      simp only [hAlpha₁]
      refine Finset.sum_subset (Finset.subset_univ I₁) (fun m _ hm_not => ?_)
      have hm_le : w₁ m ≤ 0 :=
        not_lt.mp (fun hpos => hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩))
      rw [le_antisymm hm_le (hw₁ m), zero_smul]
    have hSum₂ : (∑ s ∈ F₂.toFinset, α_of w₂ s • p_fl s) = ∑ m : Fin 4, w₂ m • p_fl (S₂ m) := by
      rw [hF₂_set, Finset.sum_image (fun a _ b_m _ hab => hInj₂ hab)]
      simp only [hAlpha₂]
      refine Finset.sum_subset (Finset.subset_univ I₂) (fun m _ hm_not => ?_)
      have hm_le : w₂ m ≤ 0 :=
        not_lt.mp (fun hpos => hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩))
      rw [le_antisymm hm_le (hw₂ m), zero_smul]
    have hValid₁ : ∀ s ∈ F₁, (s ∩ C2).Nonempty ∧ P_tet s ∧ 0 < α_of w₁ s := by
      intro s hs
      rcases Finset.mem_image.mp (hF₁_set ▸ List.mem_toFinset.mpr hs) with ⟨m, hmI, rfl⟩
      rcases hNe₁ with ⟨x_el, hx_el⟩
      exact ⟨⟨x_el, Finset.mem_inter.mpr ⟨hMono₁ 0 m (Fin.zero_le m) (Finset.mem_inter.mp hx_el).1,
        (Finset.mem_inter.mp hx_el).2⟩⟩,
        hSubP (hMono₁ m 3 (Fin.le_last m)) hTet₁, by rw [hAlpha₁]; exact (Finset.mem_filter.mp hmI).2⟩
    have hValid₂ : ∀ s ∈ F₂, (s ∩ C2).Nonempty ∧ P_tet s ∧ 0 < α_of w₂ s := by
      intro s hs
      rcases Finset.mem_image.mp (hF₂_set ▸ List.mem_toFinset.mpr hs) with ⟨m, hmI, rfl⟩
      rcases hNe₂ with ⟨x_el, hx_el⟩
      exact ⟨⟨x_el, Finset.mem_inter.mpr ⟨hMono₂ 0 m (Fin.zero_le m) (Finset.mem_inter.mp hx_el).1,
        (Finset.mem_inter.mp hx_el).2⟩⟩,
        hSubP (hMono₂ m 3 (Fin.le_last m)) hTet₂, by rw [hAlpha₂]; exact (Finset.mem_filter.mp hmI).2⟩
    have hChain₁ : ∀ a ∈ F₁, ∀ b_s ∈ F₁, a ⊆ b_s ∨ b_s ⊆ a := by
      intro a ha b_s hb
      rcases Finset.mem_image.mp (hF₁_set ▸ List.mem_toFinset.mpr ha) with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp (hF₁_set ▸ List.mem_toFinset.mpr hb) with ⟨m₂, _, rfl⟩
      exact (le_total m₁ m₂).imp (hMono₁ m₁ m₂) (hMono₁ m₂ m₁)
    have hChain₂ : ∀ a ∈ F₂, ∀ b_s ∈ F₂, a ⊆ b_s ∨ b_s ⊆ a := by
      intro a ha b_s hb
      rcases Finset.mem_image.mp (hF₂_set ▸ List.mem_toFinset.mpr ha) with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp (hF₂_set ▸ List.mem_toFinset.mpr hb) with ⟨m₂, _, rfl⟩
      exact (le_total m₁ m₂).imp (hMono₂ m₁ m₂) (hMono₂ m₂ m₁)
    obtain ⟨hSetEq, hWtEq⟩ := hFU F₁ F₂ (α_of w₁) (α_of w₂) hValid₁ hValid₂ hChain₁ hChain₂
      (by rw [hSum₁, hSum₂, hSumEq])
    have hImgEq : I₁.image S₁ = I₂.image S₂ := by rwa [← hF₁_set, ← hF₂_set]
    intro m
    by_cases hm1 : 0 < w₁ m
    · have hmI₁ : m ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1⟩
      rcases Finset.mem_image.mp (hImgEq ▸ Finset.mem_image_of_mem S₁ hmI₁) with ⟨m', _, hSmEq⟩
      have hm_eq : m' = m := by
        have h1 := hCard₂ m'; have h2 := hCard₁ m; rw [hSmEq] at h1; exact Fin.ext (by omega)
      subst hm_eq
      have hα := hWtEq (S₁ m') (hF₁_set ▸ Finset.mem_image_of_mem S₁ hmI₁)
      rw [hAlpha₁ m', hSmEq.symm, hAlpha₂ m'] at hα
      exact ⟨hα, fun _ => hSmEq.symm⟩
    · have hw1_0 : w₁ m = 0 := le_antisymm (not_lt.mp hm1) (hw₁ m)
      have hm2 : ¬ (0 < w₂ m) := by
        intro hm2_pos
        have hmI₂ : m ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm2_pos⟩
        rcases Finset.mem_image.mp (hImgEq.symm ▸ Finset.mem_image_of_mem S₂ hmI₂) with ⟨m', hm'I₁, hSmEq⟩
        have hm_eq : m' = m := by
          have h1 := hCard₁ m'; have h2 := hCard₂ m; rw [hSmEq] at h1; exact Fin.ext (by omega)
        subst hm_eq; exact hm1 (Finset.mem_filter.mp hm'I₁).2
      exact ⟨by rw [hw1_0, le_antisymm (not_lt.mp hm2) (hw₂ m)], fun hpos => absurd hpos hm1⟩

  have hModelSlice0 : ∀ (p₀ : ℝ × ℝ) (us_l : List (Fin N₂))
      (Q_l : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (isInt_b : Bool)
      (x : R3), x ∈ cut2cSlantedCupModelSet p₀ us_l Q_l mBotZOf isInt_b →
      (0 ≤ x 1 ∧ x 1 ≤ 1) ∧
      (x 1 = 0 → ∃ (i : Fin us_l.length),
        Q_l.length = us_l.length ∧ (isInt_b = true ∨ i.val + 1 < us_l.length) ∧
        ∀ (hiQ : i.val < Q_l.length) (hjQ : (i.val + 1) % us_l.length < Q_l.length),
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          x = cut2cMkColPt 0 (α₀ • p₀ + α₁ • (Q_l[i.val]'hiQ) + α₂ • (Q_l[(i.val + 1) % us_l.length]'hjQ))) := by
    intro p₀ us_l Q_l mBotZOf isInt_b x hx
    have hMk1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
      intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]
    have hProjMk : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q := by
      intro τ q; ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]
    have hMkProj : ∀ y : R3, cut2cMkColPt (y 1) (cut2cProj02 y) = y := by
      intro y; ext j; fin_cases j <;> simp [cut2cMkColPt, cut2cProj02, BraidClosure.mkR3]
    have hProjLin : ∀ (a b_w : ℝ) (y₁ y₂ : R3),
        cut2cProj02 (a • y₁ + b_w • y₂) = a • cut2cProj02 y₁ + b_w • cut2cProj02 y₂ := by
      intro a b_w y₁ y₂; ext <;> simp [cut2cProj02]
    simp only [cut2cSlantedCupModelSet, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hx_i⟩
    split_ifs at hx_i with hcond
    · let j_idx : Fin us_l.length := ⟨(i.val + 1) % us_l.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let B := Q_l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcond.1.symm)
      let C := Q_l[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hcond.1.symm)
      let S_tri : Set (ℝ × ℝ) := {q | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ q = α₀ • p₀ + α₁ • B + α₂ • C}
      have hConvS : Convex ℝ S_tri := by
        rintro q₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩ q₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩
          a b_w ha hb hab
        refine ⟨a * α₀ + b_w * β₀, a * α₁ + b_w * β₁, a * α₂ + b_w * β₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
      let K : Set R3 := {y : R3 | 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ (y 1 = 0 → cut2cProj02 y ∈ S_tri)}
      have hConvK : Convex ℝ K := by
        intro y₁ hy₁ y₂ hy₂ a b_w ha hb hab
        have hc1 : (a • y₁ + b_w • y₂) 1 = a * y₁ 1 + b_w * y₂ 1 := by simp
        refine ⟨by rw [hc1]; nlinarith [hy₁.1, hy₂.1], by rw [hc1]; nlinarith [hy₁.2.1, hy₂.2.1], fun h0 => ?_⟩
        rw [hc1] at h0
        by_cases ha0 : a = 0
        · have hb1 : b_w = 1 := by linarith
          rw [ha0, hb1, zero_smul, one_smul, zero_add]
          exact hy₂.2.2 (by rw [ha0, hb1] at h0; linarith)
        · by_cases hb0 : b_w = 0
          · have ha1 : a = 1 := by linarith
            rw [ha1, hb0, one_smul, zero_smul, add_zero]
            exact hy₁.2.2 (by rw [ha1, hb0] at h0; linarith)
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb_pos : 0 < b_w := lt_of_le_of_ne hb (Ne.symm hb0)
            rw [hProjLin]
            exact hConvS (hy₁.2.2 (by nlinarith [hy₁.1, hy₂.1]))
              (hy₂.2.2 (by nlinarith [hy₁.1, hy₂.1])) ha hb hab
      have hp0_S : p₀ ∈ S_tri := ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hmB_S : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B ∈ S_tri :=
        ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hmC_S : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C ∈ S_tri :=
        ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hcT_S : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C ∈ S_tri :=
        ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      have hGen0 : ∀ q : ℝ × ℝ, q ∈ S_tri → cut2cMkColPt 0 q ∈ K :=
        fun q hq => ⟨by rw [hMk1], by rw [hMk1]; norm_num, fun _ => by rw [hProjMk]; exact hq⟩
      have hGen1 : ∀ q : ℝ × ℝ, cut2cMkColPt 1 q ∈ K :=
        fun q => ⟨by rw [hMk1]; norm_num, by rw [hMk1], fun h => absurd (by rw [hMk1] at h; exact h : (1 : ℝ) = 0) one_ne_zero⟩
      have hHull4 : ∀ {a₁ a₂ a₃ a₄ : R3}, a₁ ∈ K → a₂ ∈ K → a₃ ∈ K → a₄ ∈ K →
          convexHull ℝ ({a₁, a₂, a₃, a₄} : Set R3) ⊆ K := by
        intro a₁ a₂ a₃ a₄ h1 h2 h3 h4
        refine convexHull_min (fun v hv => ?_) hConvK
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hxK : x ∈ K := by
        rcases hx_i with ((((h1 | h2) | h3) | h4) | h5) | h6
        · exact hHull4 (hGen0 _ hp0_S) (hGen1 _) (hGen1 _) (hGen1 _) h1
        · exact hHull4 (hGen0 _ hp0_S) (hGen0 _ hmB_S) (hGen1 _) (hGen1 _) h2
        · exact hHull4 (hGen0 _ hp0_S) (hGen0 _ hmB_S) (hGen0 _ hcT_S) (hGen1 _) h3
        · exact hHull4 (hGen0 _ hp0_S) (hGen1 _) (hGen1 _) (hGen1 _) h4
        · exact hHull4 (hGen0 _ hp0_S) (hGen0 _ hmC_S) (hGen1 _) (hGen1 _) h5
        · exact hHull4 (hGen0 _ hp0_S) (hGen0 _ hmC_S) (hGen0 _ hcT_S) (hGen1 _) h6
      refine ⟨⟨hxK.1, hxK.2.1⟩, fun hx0 => ⟨i, hcond.1, hcond.2, fun hiQ hjQ => ?_⟩⟩
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hqEq⟩ := hxK.2.2 hx0
      refine ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, ?_⟩
      have hx_mk : x = cut2cMkColPt 0 (cut2cProj02 x) := by rw [← hx0]; exact (hMkProj x).symm
      rw [hx_mk, hqEq]
    · exact False.elim hx_i

  have hLidConeProps : ∀ {n : ℕ} (vM : Fin N₂ → Fin n), Function.Injective vM →
      ∀ (u₀ : Fin N₂) (U_oth : Finset (Fin N₂)), U_oth = Finset.univ.erase u₀ →
      ∀ (hU_ne : U_oth.Nonempty) (p₀ : ℝ × ℝ) (D_s : Set (ℝ × ℝ)) (Ψ_l : ℝ × ℝ → (Fin n → ℝ)),
        (∀ q ∈ D_s, ∀ y : Fin N₂, Ψ_l q (vM y) ≤ Ψ_l q (vM u₀)) →
        Set.InjOn Ψ_l D_s →
        (∀ x ∈ cut2cwLidConeSet p₀ D_s, 0 < x 1 →
          let z := cut2cwLidEval (vM u₀) p₀ Ψ_l x
          U_oth.sup' hU_ne (fun y => z (vM y)) + (1 - z (vM u₀)) ≤ x 1) ∧
        (∀ x₁ ∈ cut2cwLidConeSet p₀ D_s, ∀ x₂ ∈ cut2cwLidConeSet p₀ D_s,
          0 < x₁ 1 → x₁ 1 = x₂ 1 →
          cut2cwLidEval (vM u₀) p₀ Ψ_l x₁ = cut2cwLidEval (vM u₀) p₀ Ψ_l x₂ →
          x₁ = x₂) := by
    intro n vM hvM_inj u₀ U_oth hU_def hU_ne p₀ D_s Ψ_l hLidMax hInjL
    have hConePos : ∀ x ∈ cut2cwLidConeSet p₀ D_s, 0 < x 1 →
        p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) ∈ D_s ∧
        cut2cwLidEval (vM u₀) p₀ Ψ_l x =
          (1 - x 1) • simpBarycenter n {vM u₀} +
            (x 1) • Ψ_l (p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀)) := by
      intro x hx hx_pos
      rcases hx.2 with ⟨hx0, _⟩ | ⟨_, hq_in⟩
      · linarith
      · refine ⟨hq_in, ?_⟩
        unfold cut2cwLidEval; rw [if_neg (not_le.mpr hx_pos)]
    refine ⟨?_, ?_⟩
    · intro x hx hx_pos z
      obtain ⟨hq_in, hz_eq⟩ := hConePos x hx hx_pos
      let q_x := p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀)
      have hzu : z (vM u₀) = (1 - x 1) + x 1 * Ψ_l q_x (vM u₀) := by
        change cut2cwLidEval (vM u₀) p₀ Ψ_l x (vM u₀) = _
        rw [hz_eq]; simp [simpBarycenter, q_x]
      have hzy : ∀ y ∈ U_oth, z (vM y) ≤ x 1 * Ψ_l q_x (vM u₀) := by
        intro y hy
        have hy_ne : y ≠ u₀ := (Finset.mem_erase.mp (hU_def ▸ hy)).1
        have hvy_ne : vM y ≠ vM u₀ := fun h => hy_ne (hvM_inj h)
        have hzy_eq : z (vM y) = x 1 * Ψ_l q_x (vM y) := by
          change cut2cwLidEval (vM u₀) p₀ Ψ_l x (vM y) = _
          rw [hz_eq]; simp [simpBarycenter, hvy_ne, q_x]
        rw [hzy_eq]
        exact mul_le_mul_of_nonneg_left (hLidMax q_x hq_in y) (le_of_lt hx_pos)
      have hsup : U_oth.sup' hU_ne (fun y => z (vM y)) ≤ x 1 * Ψ_l q_x (vM u₀) :=
        Finset.sup'_le hU_ne _ hzy
      linarith
    · intro x₁ hx₁ x₂ hx₂ hx1_pos hτ hEvalEq
      obtain ⟨hq1_in, he1⟩ := hConePos x₁ hx₁ hx1_pos
      obtain ⟨hq2_in, he2⟩ := hConePos x₂ hx₂ (hτ ▸ hx1_pos)
      have hτ' : x₁.ofLp 1 = x₂.ofLp 1 := hτ
      rw [he1, he2] at hEvalEq
      simp only [← hτ'] at hEvalEq hq2_in
      have hLidEq : Ψ_l (p₀ + (x₁ 1)⁻¹ • (cut2cProj02 x₁ - p₀)) =
          Ψ_l (p₀ + (x₁ 1)⁻¹ • (cut2cProj02 x₂ - p₀)) :=
        (smul_right_inj (ne_of_gt hx1_pos)).mp (add_left_cancel hEvalEq)
      have hqEq := hInjL hq1_in hq2_in hLidEq
      have hProjEq : cut2cProj02 x₁ = cut2cProj02 x₂ :=
        sub_left_inj.mp ((smul_right_inj (inv_ne_zero (ne_of_gt hx1_pos))).mp (add_left_cancel hqEq))
      ext j; fin_cases j
      · exact congrArg Prod.fst hProjEq
      · exact hτ
      · exact congrArg Prod.snd hProjEq

  have hWallRhoEval : ∀ {n : ℕ} (vM : Fin N₂ → Fin n), Function.Injective vM →
      ∀ (C2 : Finset (Fin n)), C2 = Finset.univ.image vM →
      ∀ (u₀ v₀ : Fin N₂), v₀ ≠ u₀ →
      ∀ (U_oth : Finset (Fin N₂)), U_oth = Finset.univ.erase u₀ →
      ∀ (hU_ne : U_oth.Nonempty) (p_fl : Finset (Fin n) → (Fin n → ℝ))
        (S : Fin 4 → Finset (Fin n)) (w : Fin 4 → ℝ),
        S 0 = {vM u₀} → S 1 = {vM u₀, vM v₀} →
        (∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S m₁ ⊆ S m₂) →
        p_fl (S 0) (vM u₀) = 1 →
        (∀ m : Fin 4, 0 ≤ p_fl (S m) (vM u₀) ∧
          ∀ y' ∈ C2, p_fl (S m) y' = if y' ∈ S m then p_fl (S m) (vM u₀) else 0) →
        (∀ m : Fin 4, 0 ≤ w m) → ∑ m : Fin 4, w m = 1 →
        let z := ∑ m : Fin 4, w m • p_fl (S m)
        U_oth.sup' hU_ne (fun y => z (vM y)) + (1 - z (vM u₀)) = w 1 + w 2 + w 3 := by
    intro n vM hvM_inj C2 hC2_def u₀ v₀ hv_ne_u U_oth hU_def hU_ne p_fl S w hS0 hS1 hMono hp0_u hLaw hw_nonneg hw_sum z
    have hv_U : v₀ ∈ U_oth := hU_def ▸ Finset.mem_erase.mpr ⟨hv_ne_u, Finset.mem_univ v₀⟩
    have hvM_C2 : ∀ y : Fin N₂, vM y ∈ C2 := fun y => hC2_def ▸ Finset.mem_image_of_mem vM (Finset.mem_univ y)
    have hvv_in : ∀ m : Fin 4, m ≠ 0 → vM v₀ ∈ S m := by
      intro m hm0
      have h1m : (1 : Fin 4) ≤ m := by fin_cases m <;> simp at hm0 ⊢
      exact hMono 1 m h1m (by rw [hS1]; simp)
    have hp0_not : ∀ y ∈ U_oth, vM y ∉ S 0 := by
      intro y hy hmem; rw [hS0, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.mp (hU_def ▸ hy)).1 (hvM_inj hmem)
    have hzv : z (vM v₀) = w 1 * p_fl (S 1) (vM u₀) + w 2 * p_fl (S 2) (vM u₀) + w 3 * p_fl (S 3) (vM u₀) := by
      dsimp [z]; rw [Fin.sum_univ_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [(hLaw 0).2 (vM v₀) (hvM_C2 v₀), if_neg (hp0_not v₀ hv_U),
          (hLaw 1).2 (vM v₀) (hvM_C2 v₀), if_pos (hvv_in 1 (by decide)),
          (hLaw 2).2 (vM v₀) (hvM_C2 v₀), if_pos (hvv_in 2 (by decide)),
          (hLaw 3).2 (vM v₀) (hvM_C2 v₀), if_pos (hvv_in 3 (by decide))]
      ring
    have hzy_le : ∀ y ∈ U_oth, z (vM y) ≤ z (vM v₀) := by
      intro y hy
      rw [hzv]; dsimp [z]; rw [Fin.sum_univ_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [(hLaw 0).2 (vM y) (hvM_C2 y), if_neg (hp0_not y hy), mul_zero, zero_add]
      have hle_m : ∀ m : Fin 4, w m * p_fl (S m) (vM y) ≤ w m * p_fl (S m) (vM u₀) := by
        intro m
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg m)
        rw [(hLaw m).2 (vM y) (hvM_C2 y)]
        by_cases hm_in : vM y ∈ S m
        · rw [if_pos hm_in]
        · rw [if_neg hm_in]; exact (hLaw m).1
      linarith [hle_m 1, hle_m 2, hle_m 3]
    have hSupEq : U_oth.sup' hU_ne (fun y => z (vM y)) = z (vM v₀) :=
      le_antisymm (Finset.sup'_le hU_ne _ hzy_le) (Finset.le_sup' (fun y => z (vM y)) hv_U)
    have hzu : z (vM u₀) = w 0 + z (vM v₀) := by
      rw [hzv]; dsimp [z]; rw [Fin.sum_univ_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0_u, mul_one]; ring
    have hw4 : w 0 + w 1 + w 2 + w 3 = 1 := by simpa only [Fin.sum_univ_four] using hw_sum
    rw [hSupEq, hzu]; linarith

  
  have hS4 : ∀ (p₀ : ℝ × ℝ) (us_l : List (Fin N₂)) (Q_l : List (ℝ × ℝ))
      (mBotZOf : Fin N₂ → ℝ)
      (tC_int : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC_int : Fin N₂ → List (Fin K'.n))
      (tC_bdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC_bdry : Fin N₂ → List (Fin K'.n)),
      3 ≤ us_l.length → us_l.Nodup → u ∉ us_l →
      Function.Injective vMap →
      (∀ t ∈ K'.tets, (zhTetFinset t).card = 4) →
      (∀ i : Fin us_l.length, (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i.val + 1 < us_l.length) →
        ∃ τ ∈ tris₂,
          (u, us_l[i.val]'i.isLt, us_l[(i.val + 1) % us_l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ us_l, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b (tC_int v) (wC_int v)) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin us_l.length, i.val ≠ 0 → i.val ≠ us_l.length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us_l[i.val]'i.isLt) b
              (tC_int (us_l[i.val]'i.isLt)) (wC_int (us_l[i.val]'i.isLt))) ∧
          (∀ h0 : 0 < us_l.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us_l[0]'h0) b
              (tC_bdry (us_l[0]'h0)) (wC_bdry (us_l[0]'h0))) ∧
          (∀ hL : us_l.length - 1 < us_l.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us_l[us_l.length - 1]'hL) b
              (tC_bdry (us_l[us_l.length - 1]'hL)) (wC_bdry (us_l[us_l.length - 1]'hL))))) →
      let C2 : Finset (Fin K'.n) := Finset.univ.image vMap
      let v_u : Fin K'.n := vMap u
      let isInt_b : Bool := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let D_s : Set (ℝ × ℝ) := cut2cwLidSetP0 p₀ us_l Q_l mBotZOf isInt_b
      ∀ rec ∈ cut2cwWallRecords h' c₁ δ C2 v_u p₀ vMap us_l Q_l mBotZOf tC_int wC_int tC_bdry wC_bdry isInt_b,
        0 < tetDet rec.1 →
        ∀ x ∈ polyCellSet (tetCell rec.1), x ∉ cut2cwLidConeSet p₀ D_s →
          ∃ (S : Fin 4 → Finset (Fin K'.n)) (w : Fin 4 → ℝ) (i : Fin us_l.length) (P : Fin 4 → R3),
            let v := us_l[i.val]'i.isLt
            let prev := (i.val + us_l.length - 1) % us_l.length
            let next := (i.val + 1) % us_l.length
            let A := Q_l.getD prev p₀
            let B := Q_l.getD i.val p₀
            let C := Q_l.getD next p₀
            let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
            let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
            let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
            let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
            (∀ m : Fin 4, (S m).card = m.val + 1) ∧
            (∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S m₁ ⊆ S m₂) ∧
            S 0 = {v_u} ∧ S 1 = {v_u, vMap v} ∧
            (∃ t ∈ K'.tets, S 3 = zhTetFinset t) ∧
            (∀ m : Fin 4, 0 ≤ w m) ∧ ∑ m : Fin 4, w m = 1 ∧
            x = ∑ m : Fin 4, w m • P m ∧
            cut2cwTetAffEval rec.1 rec.2 x = ∑ m : Fin 4, w m • cut2cFlagPt K'.n h' c₁ δ C2 (S m) ∧
            ((x 1 = w 3 ∧ 0 < w 1 + w 2 ∧ S 2 ⊆ C2) ∨
             (x 1 = w 2 + w 3 ∧ 0 < w 1 ∧ ¬ (S 2 ⊆ C2))) ∧
            P 0 = cut2cMkColPt 0 p₀ ∧
            P 1 = cut2cMkColPt 0 m₀_2d ∧
            (S 2 ⊆ C2 →
              ∃ a : Fin us_l.length, (isInt_b = true ∨ a.val + 1 < us_l.length) ∧
                S 2 = {v_u, vMap (us_l[a.val]'a.isLt),
                  vMap (us_l[(a.val + 1) % us_l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)))} ∧
                let c_a := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_l.getD a.val p₀ +
                  (1 / 3 : ℝ) • Q_l.getD ((a.val + 1) % us_l.length) p₀
                P 2 = cut2cMkColPt 0 c_a ∧ P 3 = cut2cMkColPt 1 c_a) ∧
            (¬ (S 2 ⊆ C2) →
              if isInt_b = false ∧ (i.val = 0 ∨ i.val = us_l.length - 1) then
                let m_b := (wC_bdry v).length
                let c_end := if i.val = 0 then c_L else c_R
                ∃ a : Fin m_b, S 2 = {v_u, vMap v, (wC_bdry v)[a.val]'a.isLt} ∧
                  let s_a : ℝ := ((2 * a.val : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
                  P 2 = cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_end)
              else
                let m_i := (wC_int v).length
                ∃ a : Fin m_i, S 2 = {v_u, vMap v, (wC_int v)[a.val]'a.isLt} ∧
                  P 2 = if 2 * a.val + 1 ≤ m_i then
                    let s_a : ℝ := ((m_i - (2 * a.val + 1) : ℕ) : ℝ) / (m_i : ℝ)
                    cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_R)
                  else
                    let s_a : ℝ := (((2 * a.val + 1) - m_i : ℕ) : ℝ) / (m_i : ℝ)
                    cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_L)) ∧
            (if isInt_b = false ∧ (i.val = 0 ∨ i.val = us_l.length - 1) then
              let m_b := (wC_bdry v).length
              let c_end := if i.val = 0 then c_L else c_R
              ∃ b_idx : Fin (tC_bdry v).length,
                S 3 = zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt) ∧
                let s_b : ℝ := ((2 * b_idx.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
                P 3 = cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_end)
            else
              let m_i := (wC_int v).length
              ∃ b_idx : Fin (tC_int v).length,
                S 3 = zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt) ∧
                P 3 = if 2 * b_idx.val ≤ m_i then
                  let s_b : ℝ := ((m_i - 2 * b_idx.val : ℕ) : ℝ) / (m_i : ℝ)
                  cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_R)
                else
                  let s_b : ℝ := ((2 * b_idx.val - m_i : ℕ) : ℝ) / (m_i : ℝ)
                  cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_L)) := by
    intro p₀ us_l Q_l mBotZOf tC_int wC_int tC_bdry wC_bdry hk3 hus_nd hu_not hvMap_inj hManTetCard
      hSecTri hChs C2 v_u isInt_b D_s rec hrec_unfold hDet x hx hx_not_lid
    have hk_pos : 0 < us_l.length := by omega
    have hFlagPrimal : ∀ s : Finset (Fin K'.n), s ⊆ C2 →
        cut2cFlagPt K'.n h' c₁ δ C2 s = simpBarycenter K'.n s := by
      intro s hs; unfold cut2cFlagPt
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hs]; simp
    have hvu_C2 : v_u ∈ C2 := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvMap_C2 : ∀ y : Fin N₂, vMap y ∈ C2 := fun y => Finset.mem_image_of_mem vMap (Finset.mem_univ y)
    obtain ⟨htb_nonneg, htb_sum, htb_comb⟩ := hCramer rec.1 hDet x hx
    let tb := cut2cwTetBary rec.1 x
    unfold cut2cwWallRecords at hrec_unfold
    rcases List.mem_flatMap.mp hrec_unfold with ⟨i, hi_mem_range, hrec_i⟩
    clear hrec_unfold hi_mem_range
    let k := us_l.length
    let v := us_l[i.val]'i.isLt
    let prev := (i.val + k - 1) % k
    let next := (i.val + 1) % k
    let A := Q_l.getD prev p₀
    let B := Q_l.getD i.val p₀
    let C := Q_l.getD next p₀
    let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZOf v)
    let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let O₀ := cut2cMkColPt 0 p₀
    let M₀ := cut2cMkColPt 0 m₀_2d
    let b_u := simpBarycenter K'.n {v_u}
    let b_e := simpBarycenter K'.n {v_u, vMap v}
    have hv_ne_u : v ≠ u := fun h => hu_not (h ▸ List.getElem_mem i.isLt)
    have hvMap_ne : v_u ≠ vMap v := fun h => hv_ne_u (hvMap_inj h.symm)
    have hbu_eq : b_u = cut2cFlagPt K'.n h' c₁ δ C2 {v_u} :=
      (hFlagPrimal {v_u} (Finset.singleton_subset_iff.mpr hvu_C2)).symm
    have hbe_eq : b_e = cut2cFlagPt K'.n h' c₁ δ C2 {v_u, vMap v} :=
      (hFlagPrimal {v_u, vMap v} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [hvu_C2, hvMap_C2])).symm
    have hCard0 : ({v_u} : Finset (Fin K'.n)).card = 1 := Finset.card_singleton v_u
    have hCard1 : ({v_u, vMap v} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvMap_ne
    have hFinish : ∀ (S₂ S₃ : Finset (Fin K'.n)) (P₂ P₃ : R3) (swap23 : Bool),
        S₂.card = 3 → S₃.card = 4 →
        ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ S₂ → S₂ ⊆ S₃ →
        (∃ t ∈ K'.tets, S₃ = zhTetFinset t) →
        (if swap23 then
          rec = ((O₀, M₀, P₃, P₂), ![b_u, b_e, cut2cFlagPt K'.n h' c₁ δ C2 S₃, cut2cFlagPt K'.n h' c₁ δ C2 S₂])
        else
          rec = ((O₀, M₀, P₂, P₃), ![b_u, b_e, cut2cFlagPt K'.n h' c₁ δ C2 S₂, cut2cFlagPt K'.n h' c₁ δ C2 S₃])) →
        (∀ w : Fin 4 → ℝ,
         x = ∑ m : Fin 4, w m • (![O₀, M₀, P₂, P₃] m) →
         (∀ m : Fin 4, 0 ≤ w m) → ∑ m : Fin 4, w m = 1 →
         ((x 1 = w 3 ∧ 0 < w 1 + w 2 ∧ S₂ ⊆ C2) ∨
          (x 1 = w 2 + w 3 ∧ 0 < w 1 ∧ ¬ (S₂ ⊆ C2)))) →
        (S₂ ⊆ C2 →
          ∃ a : Fin us_l.length, (isInt_b = true ∨ a.val + 1 < us_l.length) ∧
            S₂ = {v_u, vMap (us_l[a.val]'a.isLt),
              vMap (us_l[(a.val + 1) % us_l.length]'(Nat.mod_lt _ hk_pos))} ∧
            let c_a := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_l.getD a.val p₀ +
              (1 / 3 : ℝ) • Q_l.getD ((a.val + 1) % us_l.length) p₀
            P₂ = cut2cMkColPt 0 c_a ∧ P₃ = cut2cMkColPt 1 c_a) →
        (¬ (S₂ ⊆ C2) →
          if isInt_b = false ∧ (i.val = 0 ∨ i.val = us_l.length - 1) then
            let m_b := (wC_bdry v).length
            let c_end := if i.val = 0 then c_L else c_R
            ∃ a : Fin m_b, S₂ = {v_u, vMap v, (wC_bdry v)[a.val]'a.isLt} ∧
              let s_a : ℝ := ((2 * a.val : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
              P₂ = cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_end)
          else
            let m_i := (wC_int v).length
            ∃ a : Fin m_i, S₂ = {v_u, vMap v, (wC_int v)[a.val]'a.isLt} ∧
              P₂ = if 2 * a.val + 1 ≤ m_i then
                let s_a : ℝ := ((m_i - (2 * a.val + 1) : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_R)
              else
                let s_a : ℝ := (((2 * a.val + 1) - m_i : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_L)) →
        (if isInt_b = false ∧ (i.val = 0 ∨ i.val = us_l.length - 1) then
          let m_b := (wC_bdry v).length
          let c_end := if i.val = 0 then c_L else c_R
          ∃ b_idx : Fin (tC_bdry v).length,
            S₃ = zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt) ∧
            let s_b : ℝ := ((2 * b_idx.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
            P₃ = cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_end)
        else
          let m_i := (wC_int v).length
          ∃ b_idx : Fin (tC_int v).length,
            S₃ = zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt) ∧
            P₃ = if 2 * b_idx.val ≤ m_i then
              let s_b : ℝ := ((m_i - 2 * b_idx.val : ℕ) : ℝ) / (m_i : ℝ)
              cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_R)
            else
              let s_b : ℝ := ((2 * b_idx.val - m_i : ℕ) : ℝ) / (m_i : ℝ)
              cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_L)) →
        ∃ (S : Fin 4 → Finset (Fin K'.n)) (w : Fin 4 → ℝ) (i_out : Fin us_l.length) (P : Fin 4 → R3),
          let v' := us_l[i_out.val]'i_out.isLt
          let prev' := (i_out.val + us_l.length - 1) % us_l.length
          let next' := (i_out.val + 1) % us_l.length
          let A' := Q_l.getD prev' p₀
          let B' := Q_l.getD i_out.val p₀
          let C' := Q_l.getD next' p₀
          let m₀_2d' := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B'
          let m₁_2d' : ℝ × ℝ := (m₀_2d'.1, mBotZOf v')
          let c_R' := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A' + (1 / 3 : ℝ) • B'
          let c_L' := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'
          (∀ m : Fin 4, (S m).card = m.val + 1) ∧
          (∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S m₁ ⊆ S m₂) ∧
          S 0 = {v_u} ∧ S 1 = {v_u, vMap v'} ∧
          (∃ t ∈ K'.tets, S 3 = zhTetFinset t) ∧
          (∀ m : Fin 4, 0 ≤ w m) ∧ ∑ m : Fin 4, w m = 1 ∧
          x = ∑ m : Fin 4, w m • P m ∧
          cut2cwTetAffEval rec.1 rec.2 x = ∑ m : Fin 4, w m • cut2cFlagPt K'.n h' c₁ δ C2 (S m) ∧
          ((x 1 = w 3 ∧ 0 < w 1 + w 2 ∧ S 2 ⊆ C2) ∨
           (x 1 = w 2 + w 3 ∧ 0 < w 1 ∧ ¬ (S 2 ⊆ C2))) ∧
          P 0 = cut2cMkColPt 0 p₀ ∧ P 1 = cut2cMkColPt 0 m₀_2d' ∧
          (S 2 ⊆ C2 →
            ∃ a : Fin us_l.length, (isInt_b = true ∨ a.val + 1 < us_l.length) ∧
              S 2 = {v_u, vMap (us_l[a.val]'a.isLt),
                vMap (us_l[(a.val + 1) % us_l.length]'(Nat.mod_lt _ hk_pos))} ∧
              let c_a := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_l.getD a.val p₀ +
                (1 / 3 : ℝ) • Q_l.getD ((a.val + 1) % us_l.length) p₀
              P 2 = cut2cMkColPt 0 c_a ∧ P 3 = cut2cMkColPt 1 c_a) ∧
          (¬ (S 2 ⊆ C2) →
            if isInt_b = false ∧ (i_out.val = 0 ∨ i_out.val = us_l.length - 1) then
              let m_b := (wC_bdry v').length
              let c_end := if i_out.val = 0 then c_L' else c_R'
              ∃ a : Fin m_b, S 2 = {v_u, vMap v', (wC_bdry v')[a.val]'a.isLt} ∧
                let s_a : ℝ := ((2 * a.val : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
                P 2 = cut2cMkColPt 1 ((1 - s_a) • m₁_2d' + s_a • c_end)
            else
              let m_i := (wC_int v').length
              ∃ a : Fin m_i, S 2 = {v_u, vMap v', (wC_int v')[a.val]'a.isLt} ∧
                P 2 = if 2 * a.val + 1 ≤ m_i then
                  let s_a : ℝ := ((m_i - (2 * a.val + 1) : ℕ) : ℝ) / (m_i : ℝ)
                  cut2cMkColPt 1 ((1 - s_a) • m₁_2d' + s_a • c_R')
                else
                  let s_a : ℝ := (((2 * a.val + 1) - m_i : ℕ) : ℝ) / (m_i : ℝ)
                  cut2cMkColPt 1 ((1 - s_a) • m₁_2d' + s_a • c_L')) ∧
          (if isInt_b = false ∧ (i_out.val = 0 ∨ i_out.val = us_l.length - 1) then
            let m_b := (wC_bdry v').length
            let c_end := if i_out.val = 0 then c_L' else c_R'
            ∃ b_idx : Fin (tC_bdry v').length,
              S 3 = zhTetFinset ((tC_bdry v')[b_idx.val]'b_idx.isLt) ∧
              let s_b : ℝ := ((2 * b_idx.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
              P 3 = cut2cMkColPt 1 ((1 - s_b) • m₁_2d' + s_b • c_end)
          else
            let m_i := (wC_int v').length
            ∃ b_idx : Fin (tC_int v').length,
              S 3 = zhTetFinset ((tC_int v')[b_idx.val]'b_idx.isLt) ∧
              P 3 = if 2 * b_idx.val ≤ m_i then
                let s_b : ℝ := ((m_i - 2 * b_idx.val : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_b) • m₁_2d' + s_b • c_R')
              else
                let s_b : ℝ := ((2 * b_idx.val - m_i : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_b) • m₁_2d' + s_b • c_L')) := by
      intro S₂ S₃ P₂ P₃ swap23 hC2 hC3 hSub12 hSub23 hTet3 hRec hDich hP2C2 hP2Not hP3
      let S : Fin 4 → Finset (Fin K'.n) := ![{v_u}, {v_u, vMap v}, S₂, S₃]
      let P : Fin 4 → R3 := ![O₀, M₀, P₂, P₃]
      let w : Fin 4 → ℝ := if swap23 then ![tb 0, tb 1, tb 3, tb 2] else tb
      have hSub01 : ({v_u} : Finset (Fin K'.n)) ⊆ {v_u, vMap v} := by intro z hz; simp at hz ⊢; left; exact hz
      have hCards : ∀ m : Fin 4, (S m).card = m.val + 1 := by
        intro m; fin_cases m
        · exact hCard0
        · exact hCard1
        · exact hC2
        · exact hC3
      have hMonos : ∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → S m₁ ⊆ S m₂ := by
        intro m₁ m₂ hle
        fin_cases m₁ <;> fin_cases m₂ <;> simp only [S] at hle ⊢
        all_goals try exact Finset.Subset.rfl
        all_goals try exact absurd hle (by decide)
        · exact hSub01
        · exact hSub01.trans hSub12
        · exact hSub01.trans (hSub12.trans hSub23)
        · exact hSub12
        · exact hSub12.trans hSub23
        · exact hSub23
      have hw_props : (∀ m : Fin 4, 0 ≤ w m) ∧ ∑ m : Fin 4, w m = 1 ∧
          x = ∑ m : Fin 4, w m • P m ∧
          cut2cwTetAffEval rec.1 rec.2 x = ∑ m : Fin 4, w m • cut2cFlagPt K'.n h' c₁ δ C2 (S m) := by
        cases swap23
        · simp only [Bool.false_eq_true, ↓reduceIte] at hRec
          have hw_eq : w = tb := rfl
          have h10 : rec.1.1 = O₀ := by rw [hRec]
          have h11 : rec.1.2.1 = M₀ := by rw [hRec]
          have h12 : rec.1.2.2.1 = P₂ := by rw [hRec]
          have h13 : rec.1.2.2.2 = P₃ := by rw [hRec]
          have hc : x = tb 0 • rec.1.1 + tb 1 • rec.1.2.1 + tb 2 • rec.1.2.2.1 + tb 3 • rec.1.2.2.2 := htb_comb.symm
          rw [h10, h11, h12, h13] at hc
          refine ⟨htb_nonneg, htb_sum, ?_, ?_⟩
          · rw [Fin.sum_univ_four, hw_eq]; dsimp [P]; exact hc
          · unfold cut2cwTetAffEval
            rw [Fin.sum_univ_four, Fin.sum_univ_four, hw_eq]; dsimp [S, tb]
            have h2 : rec.2 = ![b_u, b_e, cut2cFlagPt K'.n h' c₁ δ C2 S₂, cut2cFlagPt K'.n h' c₁ δ C2 S₃] := by
              rw [hRec]
            rw [h2]; simp [hbu_eq, hbe_eq]
        · simp only [↓reduceIte] at hRec
          have h10 : rec.1.1 = O₀ := by rw [hRec]
          have h11 : rec.1.2.1 = M₀ := by rw [hRec]
          have h12 : rec.1.2.2.1 = P₃ := by rw [hRec]
          have h13 : rec.1.2.2.2 = P₂ := by rw [hRec]
          have hc : x = tb 0 • rec.1.1 + tb 1 • rec.1.2.1 + tb 2 • rec.1.2.2.1 + tb 3 • rec.1.2.2.2 := htb_comb.symm
          rw [h10, h11, h12, h13] at hc
          refine ⟨fun m => by fin_cases m <;> { dsimp [w]; exact htb_nonneg _ }, ?_, ?_, ?_⟩
          · rw [Fin.sum_univ_four]
            have hs := htb_sum; rw [Fin.sum_univ_four] at hs; dsimp [w]; linarith
          · rw [Fin.sum_univ_four]; dsimp [w, P]; rw [hc]; abel
          · unfold cut2cwTetAffEval
            rw [Fin.sum_univ_four, Fin.sum_univ_four]; dsimp [w, S]
            have h2 : rec.2 = ![b_u, b_e, cut2cFlagPt K'.n h' c₁ δ C2 S₃, cut2cFlagPt K'.n h' c₁ δ C2 S₂] := by
              rw [hRec]
            rw [h2]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hbu_eq, hbe_eq]
            abel
      exact ⟨S, w, i, P, hCards, hMonos, rfl, rfl, hTet3, hw_props.1, hw_props.2.1, hw_props.2.2.1,
        hw_props.2.2.2, hDich w hw_props.2.2.1 hw_props.1 hw_props.2.1, rfl, rfl, hP2C2, hP2Not, hP3⟩
    have hBaseDich : ∀ {S₂ : Finset (Fin K'.n)} {c_side : ℝ × ℝ} {S_lid : Set (ℝ × ℝ)},
        Convex ℝ S_lid → S_lid ⊆ D_s → c_side ∈ S_lid → S₂ ⊆ C2 →
        ∀ (w : Fin 4 → ℝ),
          x = ∑ m : Fin 4, w m • (![O₀, M₀, cut2cMkColPt 0 c_side, cut2cMkColPt 1 c_side] m) →
          (∀ m : Fin 4, 0 ≤ w m) → ∑ m : Fin 4, w m = 1 →
          ((x 1 = w 3 ∧ 0 < w 1 + w 2 ∧ S₂ ⊆ C2) ∨
           (x 1 = w 2 + w 3 ∧ 0 < w 1 ∧ ¬ (S₂ ⊆ C2))) := by
      intro S₂ c_side S_lid hConv hSub hc_in hS2C2 w hx_eq hw0 hwSum
      left
      have hx_exp : x = w 0 • O₀ + w 1 • M₀ + w 2 • cut2cMkColPt 0 c_side + w 3 • cut2cMkColPt 1 c_side := by
        rw [hx_eq, Fin.sum_univ_four]; rfl
      have hx1 : x 1 = w 3 := by rw [hx_exp]; simp [O₀, M₀, cut2cMkColPt, BraidClosure.mkR3]
      refine ⟨hx1, ?_, hS2C2⟩
      by_contra hle
      have hw10 : w 1 = 0 := by linarith [hw0 1, hw0 2]
      have hw20 : w 2 = 0 := by linarith [hw0 1, hw0 2]
      have hw03 : w 0 + 0 + 0 + w 3 = 1 := by
        have hs := hwSum; rw [Fin.sum_univ_four] at hs; linarith
      have hx_cone : x ∈ cut2cwLidConeSet p₀ D_s := by
        have hEq : x = w 0 • cut2cMkColPt 0 p₀ + (0 : ℝ) • cut2cMkColPt 1 c_side +
            (0 : ℝ) • cut2cMkColPt 1 c_side + w 3 • cut2cMkColPt 1 c_side := by
          rw [hx_exp, hw10, hw20]; dsimp [O₀]; simp
        rw [hEq]
        exact hConeCombo (D_s := D_s) hConv hSub hc_in hc_in hc_in (hw0 0) le_rfl le_rfl (hw0 3) hw03
      exact hx_not_lid hx_cone
    have hRimDich : ∀ {S₂ : Finset (Fin K'.n)} {q₂ q₃ : ℝ × ℝ} {S_lid : Set (ℝ × ℝ)},
        Convex ℝ S_lid → S_lid ⊆ D_s → q₂ ∈ S_lid → q₃ ∈ S_lid → ¬ (S₂ ⊆ C2) →
        ∀ (w : Fin 4 → ℝ),
          x = ∑ m : Fin 4, w m • (![O₀, M₀, cut2cMkColPt 1 q₂, cut2cMkColPt 1 q₃] m) →
          (∀ m : Fin 4, 0 ≤ w m) → ∑ m : Fin 4, w m = 1 →
          ((x 1 = w 3 ∧ 0 < w 1 + w 2 ∧ S₂ ⊆ C2) ∨
           (x 1 = w 2 + w 3 ∧ 0 < w 1 ∧ ¬ (S₂ ⊆ C2))) := by
      intro S₂ q₂ q₃ S_lid hConv hSub hq2 hq3 hS2Not w hx_eq hw0 hwSum
      right
      have hx_exp : x = w 0 • O₀ + w 1 • M₀ + w 2 • cut2cMkColPt 1 q₂ + w 3 • cut2cMkColPt 1 q₃ := by
        rw [hx_eq, Fin.sum_univ_four]; rfl
      have hx1 : x 1 = w 2 + w 3 := by rw [hx_exp]; simp [O₀, M₀, cut2cMkColPt, BraidClosure.mkR3]
      refine ⟨hx1, ?_, hS2Not⟩
      by_contra hle
      have hw10 : w 1 = 0 := le_antisymm (not_lt.mp hle) (hw0 1)
      have hw023 : w 0 + 0 + w 2 + w 3 = 1 := by
        have hs := hwSum; rw [Fin.sum_univ_four] at hs; linarith
      have hx_cone : x ∈ cut2cwLidConeSet p₀ D_s := by
        have hEq : x = w 0 • cut2cMkColPt 0 p₀ + (0 : ℝ) • cut2cMkColPt 1 q₂ +
            w 2 • cut2cMkColPt 1 q₂ + w 3 • cut2cMkColPt 1 q₃ := by
          rw [hx_exp, hw10]; dsimp [O₀]; simp
        rw [hEq]
        exact hConeCombo (D_s := D_s) hConv hSub hq2 hq2 hq3 (hw0 0) le_rfl (hw0 2) (hw0 3) hw023
      exact hx_not_lid hx_cone
    have hTriUnpack : ∀ (a : Fin k), (isInt_b = true ∨ a.val + 1 < k) →
        let an : Fin k := ⟨(a.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        ∃ τ ∈ tris₂,
          ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
            {v_u, vMap (us_l[a.val]'a.isLt), vMap (us_l[an.val]'an.isLt)} ∧
          (u, us_l[a.val]'a.isLt) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
          (us_l[an.val]'an.isLt, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
      intro a ha an
      obtain ⟨τ, hτ_mem, hcyc⟩ := hSecTri a ha
      refine ⟨τ, hτ_mem, ?_⟩
      change (u, us_l[a.val]'a.isLt, us_l[an.val]'an.isLt) ∈
        [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] at hcyc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
      rcases hcyc with h1 | h2 | h3
      · have hu1 : τ.1 = u := (Prod.mk.inj h1).1.symm
        have ha1 : τ.2.1 = us_l[a.val]'a.isLt := (Prod.mk.inj (Prod.mk.inj h1).2).1.symm
        have han1 : τ.2.2 = us_l[an.val]'an.isLt := (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
        rw [hu1, ha1, han1]; exact ⟨rfl, by simp, by simp⟩
      · have hu1 : τ.2.1 = u := (Prod.mk.inj h2).1.symm
        have ha1 : τ.2.2 = us_l[a.val]'a.isLt := (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        have han1 : τ.1 = us_l[an.val]'an.isLt := (Prod.mk.inj (Prod.mk.inj h2).2).2.symm
        rw [hu1, ha1, han1]; exact ⟨finset3_rot2 _ _ _, by simp, by simp⟩
      · have hu1 : τ.2.2 = u := (Prod.mk.inj h3).1.symm
        have ha1 : τ.1 = us_l[a.val]'a.isLt := (Prod.mk.inj (Prod.mk.inj h3).2).1.symm
        have han1 : τ.2.1 = us_l[an.val]'an.isLt := (Prod.mk.inj (Prod.mk.inj h3).2).2.symm
        rw [hu1, ha1, han1]; exact ⟨finset3_rot1 _ _ _, by simp, by simp⟩
    have hSecCard3 : ∀ (a : Fin k),
        let an : Fin k := ⟨(a.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        ({v_u, vMap (us_l[a.val]'a.isLt), vMap (us_l[an.val]'an.isLt)} : Finset (Fin K'.n)).card = 3 ∧
        ({v_u, vMap (us_l[a.val]'a.isLt), vMap (us_l[an.val]'an.isLt)} : Finset (Fin K'.n)) ⊆ C2 := by
      intro a an
      have han_ne_a : an ≠ a := by
        intro hEq
        have hv : (a.val + 1) % k = a.val := congrArg Fin.val hEq
        have := a.isLt
        by_cases hlt : a.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show a.val + 1 = k by omega, Nat.mod_self] at hv; omega
      have hva_ne_u : vMap (us_l[a.val]'a.isLt) ≠ v_u := fun h =>
        hu_not (hvMap_inj h ▸ List.getElem_mem a.isLt)
      have hvan_ne_u : vMap (us_l[an.val]'an.isLt) ≠ v_u := fun h =>
        hu_not (hvMap_inj h ▸ List.getElem_mem an.isLt)
      have hva_ne_van : vMap (us_l[a.val]'a.isLt) ≠ vMap (us_l[an.val]'an.isLt) := fun h =>
        han_ne_a.symm (Fin.ext ((hus_nd.getElem_inj_iff (hi := a.isLt) (hj := an.isLt)).mp (hvMap_inj h)))
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hva_ne_u.symm, hvan_ne_u.symm]),
            Finset.card_pair hva_ne_van]
      · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> simp [hvu_C2, hvMap_C2]
    have hOffCard3 : ∀ (w_pt : Fin K'.n), w_pt ∉ C2 →
        ({v_u, vMap v, w_pt} : Finset (Fin K'.n)).card = 3 ∧
        ¬ (({v_u, vMap v, w_pt} : Finset (Fin K'.n)) ⊆ C2) ∧
        ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ {v_u, vMap v, w_pt} := by
      intro w_pt hw_not
      have hw_ne_u : w_pt ≠ v_u := fun h => hw_not (h ▸ hvu_C2)
      have hw_ne_v : w_pt ≠ vMap v := fun h => hw_not (h ▸ hvMap_C2 v)
      exact ⟨by rw [finset3_eq_insert_last v_u (vMap v) w_pt,
                    Finset.card_insert_of_notMem (by simp [hw_ne_u, hw_ne_v]), hCard1],
        fun hsub => hw_not (hsub (by simp)), finset2_sub3 _ _ _⟩
    have hSegInHull : ∀ {S_lid : Set (ℝ × ℝ)} {c_side : ℝ × ℝ},
        Convex ℝ S_lid → m₁_2d ∈ S_lid → c_side ∈ S_lid →
        ∀ (idx S_len : ℕ), idx ≤ S_len → 1 ≤ S_len →
          (1 - (idx : ℝ) / (S_len : ℝ)) • m₁_2d + ((idx : ℝ) / (S_len : ℝ)) • c_side ∈ S_lid := by
      intro S_lid c_side hConv hm1 hc idx S_len hle hS1
      have hS_pos : (0 : ℝ) < (S_len : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs0 : 0 ≤ (idx : ℝ) / (S_len : ℝ) := div_nonneg (Nat.cast_nonneg idx) (le_of_lt hS_pos)
      have hs1 : (idx : ℝ) / (S_len : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (Nat.cast_le.mpr hle)
      exact hConv hm1 hc (by linarith) hs0 (by ring)
    have hm0_fst : m₀_2d.1 = (p₀.1 + B.1) / 2 := by dsimp [m₀_2d]; ring
    have hIntChainHelper : ¬ (isInt_b = false ∧ (i.val = 0 ∨ i.val = k - 1)) →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b (tC_int v) (wC_int v) ∧
        (isInt_b = true ∨ 0 < i.val) ∧ (isInt_b = true ∨ i.val + 1 < k) := by
      intro hNotBdry
      cases hIntBool : isInt_b
      · have hi_ne_0 : i.val ≠ 0 := fun h0 => hNotBdry ⟨hIntBool, Or.inl h0⟩
        have hi_ne_last : i.val ≠ k - 1 := fun hL => hNotBdry ⟨hIntBool, Or.inr hL⟩
        have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
          not_notMem_and (decide_eq_false_iff_not.mp hIntBool)
        exact ⟨(hChs.2 hu_bdry).1 i hi_ne_0 hi_ne_last,
          Or.inr (Nat.pos_of_ne_zero hi_ne_0),
          Or.inr (by have := i.isLt; dsimp [k] at hi_ne_last ⊢; omega)⟩
      · have hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p := of_decide_eq_true hIntBool
        exact ⟨hChs.1 hu_int v (List.getElem_mem i.isLt), Or.inl rfl, Or.inl rfl⟩
    dsimp only at hrec_i
    rcases List.mem_append.mp hrec_i with hrec_R | hrec_L
    · 
      clear hrec_i
      by_cases hActR : isInt_b = true ∨ 0 < i.val
      · rw [if_pos hActR] at hrec_R
        have hk_prev : prev < k := Nat.mod_lt _ hk_pos
        let prev_fin : Fin k := ⟨prev, hk_prev⟩
        have hPrevProps : (isInt_b = true ∨ prev_fin.val + 1 < k) ∧ (prev_fin.val + 1) % k = i.val := by
          by_cases hi0 : 0 < i.val
          · have h1 : i.val + k - 1 = (i.val - 1) + k := by have := i.isLt; omega
            have hp : prev_fin.val = i.val - 1 := by
              dsimp [prev_fin, prev]
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
            exact ⟨Or.inr (by have := i.isLt; omega),
              by rw [hp, show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt i.isLt]⟩
          · rcases hActR with hInt | hPos
            · have hi_eq : i.val = 0 := by omega
              have hp : prev_fin.val = k - 1 := by
                dsimp [prev_fin, prev]
                rw [hi_eq, zero_add, Nat.mod_eq_of_lt (by dsimp [k]; omega)]
              exact ⟨Or.inl hInt,
                by rw [hp, show k - 1 + 1 = k from by dsimp [k]; omega, Nat.mod_self, hi_eq]⟩
            · omega
        have hi_eq_next_prev : (⟨(prev_fin.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i :=
          Fin.ext hPrevProps.2
        have hv_next_prev : us_l[(prev_fin.val + 1) % k]'(Nat.mod_lt _ hk_pos) = v := by
          simpa [v] using congrArg (fun idx : Fin k => us_l[idx.val]'idx.isLt) hi_eq_next_prev
        let S_lidR := triHull2D (p₀, c_R, m₁_2d)
        have hConvR : Convex ℝ S_lidR := convex_convexHull ℝ _
        have hLidSubR : S_lidR ⊆ D_s := by
          intro q hq; refine ⟨(p₀, c_R, m₁_2d), ?_, hq⟩
          unfold cut2cwLidSectorsP0
          refine List.mem_flatMap.mpr ⟨prev_fin, List.mem_finRange prev_fin, ?_⟩
          rw [if_pos hPrevProps.1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right; simp [hPrevProps.2, A, B, c_R, m₁_2d, hm0_fst, prev_fin, k, v]
        have hm1_in_R : m₁_2d ∈ S_lidR := subset_convexHull ℝ _ (by simp)
        have hcR_in_R : c_R ∈ S_lidR := subset_convexHull ℝ _ (by simp)
        obtain ⟨τ_R, hτR_mem, hτR_set, _, hτR_vu⟩ := hTriUnpack prev_fin hPrevProps.1
        rw [hv_next_prev] at hτR_vu hτR_set
        let y_R := us_l[prev]'hk_prev
        have hSR_eq_prev : ({v_u, vMap v, vMap y_R} : Finset (Fin K'.n)) =
            {v_u, vMap (us_l[prev_fin.val]'prev_fin.isLt),
              vMap (us_l[(prev_fin.val + 1) % k]'(Nat.mod_lt _ hk_pos))} := by
          rw [hv_next_prev]; exact finset3_swap23 v_u (vMap v) (vMap y_R)
        have hSub12_fR : ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ {v_u, vMap v, vMap y_R} :=
          finset2_sub3 _ _ _
        have hcR_eq_prev : c_R = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_l.getD prev_fin.val p₀ +
            (1 / 3 : ℝ) • Q_l.getD ((prev_fin.val + 1) % k) p₀ := by rw [hPrevProps.2]
        have hbfR_eq : simpBarycenter K'.n {v_u, vMap v, vMap y_R} =
            cut2cFlagPt K'.n h' c₁ δ C2 {v_u, vMap v, vMap y_R} :=
          (hFlagPrimal _ (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).2)).symm
        split_ifs at hrec_R with hBdryR
        · 
          have hBdryCond : isInt_b = false ∧ (i.val = 0 ∨ i.val = k - 1) := ⟨hBdryR.1, Or.inr hBdryR.2⟩
          have hi_ne_0 : i.val ≠ 0 := by rw [hBdryR.2]; dsimp [k]; omega
          have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
            not_notMem_and (decide_eq_false_iff_not.mp hBdryR.1)
          have hL_lt : k - 1 < k := by dsimp [k]; omega
          have hi_eq_last : i = ⟨k - 1, hL_lt⟩ := Fin.ext hBdryR.2
          have hChB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b (tC_bdry v) (wC_bdry v) := by
            simpa [v, hi_eq_last] using (hChs.2 hu_bdry).2.2 hL_lt
          rcases hChB with ⟨ht1, hwtLen, _, _, hwNotC2, htMemIff, _, htMid, htEnd⟩
          let m_b := (wC_bdry v).length
          have hm_b1 : 1 ≤ m_b := by dsimp [m_b]; omega
          obtain ⟨hRimLen, hRimGet, hRimLast⟩ := hRimBdry v_u (vMap v) (tC_bdry v) (wC_bdry v) hm_b1 hwtLen
          let rim_R := cut2cBdryEdgeRimSimps v_u (vMap v) (tC_bdry v) (wC_bdry v)
          have hSR_len : rim_R.length - 1 = 2 * m_b - 1 := by dsimp [rim_R]; rw [hRimLen]
          have hTetMem : ∀ b_idx : Fin (tC_bdry v).length, (tC_bdry v)[b_idx.val]'b_idx.isLt ∈ K'.tets :=
            fun b_idx => ((htMemIff _).mpr (List.getElem_mem b_idx.isLt)).1
          have hEndSet : zhTetFinset ((tC_bdry v)[m_b - 1]'(by omega)) =
              {v_u, vMap v, vMap y_R, (wC_bdry v)[m_b - 1]'(by omega)} := by
            have he := htEnd τ_R hτR_mem (Or.inr hτR_vu) (by omega) (by omega)
            have hidx_t : (tC_bdry v).length - 1 = m_b - 1 := by dsimp [m_b]; omega
            simp only [hidx_t] at he; rw [he]
            exact finset4_congr3 (hτR_set.trans (finset3_swap23 _ _ _))
          have hSubTriTet : ∀ (a : ℕ) (ha : a < m_b),
              ({v_u, vMap v, (wC_bdry v)[a]'ha} : Finset (Fin K'.n)) ⊆
                zhTetFinset ((tC_bdry v)[a]'(hwtLen ▸ ha)) := by
            intro a ha
            by_cases ha1 : a + 1 < m_b
            · rw [htMid a ha1 (hwtLen ▸ ha)]; exact finset3_sub4_3 _ _ _ _
            · have ha_eq : a = m_b - 1 := by omega
              subst ha_eq; rw [hEndSet]; exact finset3_sub4_4 _ _ _ _
          rcases List.mem_cons.mp hrec_R with hBase | hRim
          · clear hrec_R
            let b_last : Fin (tC_bdry v).length := ⟨m_b - 1, by omega⟩
            have hLastEq : rim_R.getLastD {v_u, vMap v, vMap y_R} =
                zhTetFinset ((tC_bdry v)[b_last.val]'b_last.isLt) := hRimLast _
            refine hFinish {v_u, vMap v, vMap y_R} (zhTetFinset ((tC_bdry v)[b_last.val]'b_last.isLt))
              (cut2cMkColPt 0 c_R) (cut2cMkColPt 1 c_R) false
              (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).1)
              (hManTetCard _ (hTetMem b_last)) hSub12_fR
              (by dsimp [b_last]; rw [hEndSet]; exact finset3_sub4_3 _ _ _ _)
              ⟨_, hTetMem b_last, rfl⟩
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hBase, hbfR_eq, hLastEq])
              (hBaseDich hConvR hLidSubR hcR_in_R (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).2))
              (fun _ => ⟨prev_fin, hPrevProps.1, hSR_eq_prev, by rw [← hcR_eq_prev], by rw [← hcR_eq_prev]⟩)
              (fun hNot => absurd (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).2) hNot)
              ?_
            rw [if_pos hBdryCond]; refine ⟨b_last, rfl, ?_⟩
            simp only [if_neg hi_ne_0]
            have hs1 : ((2 * b_last.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ) = 1 := by
              have hnum : 2 * b_last.val + 1 = 2 * m_b - 1 := by dsimp [b_last]; omega
              rw [hnum, div_self (ne_of_gt (Nat.cast_pos.mpr (by omega)))]
            rw [hs1]; simp
          · rcases List.mem_map.mp hRim with ⟨r, _, hRecR⟩
            have hSR_len' : (cut2cBdryEdgeRimSimps v_u (vMap (us_l[i.val]'i.isLt))
                (tC_bdry (us_l[i.val]'i.isLt)) (wC_bdry (us_l[i.val]'i.isLt))).length - 1 = 2 * m_b - 1 := hSR_len
            have hr_lt : r.val < 2 * m_b - 1 :=
              lt_of_lt_of_eq r.isLt (by rw [if_pos hBdryR]; exact hSR_len')
            let s₀ : ℝ := (r.val : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
            have hq0_in : (1 - s₀) • m₁_2d + s₀ • c_R ∈ S_lidR :=
              hSegInHull hConvR hm1_in_R hcR_in_R r.val (2 * m_b - 1) (by omega) (by omega)
            have hq1_in : (1 - s₁) • m₁_2d + s₁ • c_R ∈ S_lidR :=
              hSegInHull hConvR hm1_in_R hcR_in_R (r.val + 1) (2 * m_b - 1) (by omega) (by omega)
            rcases Nat.even_or_odd' r.val with ⟨a_val, hr_even | hr_odd⟩
            · have ha_lt : a_val < m_b := by omega
              let a_fin : Fin m_b := ⟨a_val, ha_lt⟩
              let b_idx : Fin (tC_bdry v).length := ⟨a_val, hwtLen ▸ ha_lt⟩
              have h0_lt : 2 * a_val < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              have h1_lt : 2 * a_val + 1 < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              obtain ⟨he0, he1⟩ := hRimGet a_val ha_lt h0_lt h1_lt
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem ha_lt)).1
              refine hFinish {v_u, vMap v, (wC_bdry v)[a_val]'ha_lt}
                (zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt)) Q₀ Q₁ true
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hSubTriTet a_val ha_lt)
                ⟨_, hTetMem b_idx, rfl⟩
                (by
                  simp only [↓reduceIte]; rw [← hRecR]
                  dsimp only [Q₀, Q₁, s₀, s₁]
                  simp only [hSR_len', hr_even]
                  rw [he0, he1])
                (hRimDich hConvR hLidSubR hq0_in hq1_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_pos hBdryCond]; simp only [if_neg hi_ne_0]
                  exact ⟨a_fin, rfl, by simp [Q₀, s₀, hr_even, a_fin, m_b]⟩)
                (by
                  rw [if_pos hBdryCond]; simp only [if_neg hi_ne_0]
                  exact ⟨b_idx, rfl, by simp [Q₁, s₁, hr_even, b_idx, m_b]⟩)
            · have ha1_lt : a_val + 1 < m_b := by omega
              let a_fin : Fin m_b := ⟨a_val + 1, ha1_lt⟩
              let b_idx : Fin (tC_bdry v).length := ⟨a_val, hwtLen ▸ (Nat.lt_of_succ_lt ha1_lt)⟩
              have h0_lt : 2 * a_val < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              have h1_lt : 2 * a_val + 1 < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              have h2_lt : 2 * (a_val + 1) < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              have h3_lt : 2 * (a_val + 1) + 1 < rim_R.length := by dsimp [rim_R]; rw [hRimLen]; omega
              have he_tet := (hRimGet a_val (Nat.lt_of_succ_lt ha1_lt) h0_lt h1_lt).2
              have he_tri := (hRimGet (a_val + 1) ha1_lt h2_lt h3_lt).1
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem ha1_lt)).1
              have hSub23 : ({v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt} : Finset _) ⊆
                  zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt) := by
                dsimp [b_idx]; rw [htMid a_val ha1_lt (hwtLen ▸ Nat.lt_of_succ_lt ha1_lt)]
                exact finset3_sub4_4 _ _ _ _
              refine hFinish {v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt}
                (zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt)) Q₁ Q₀ false
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 hSub23
                ⟨_, hTetMem b_idx, rfl⟩
                (by
                  have he_tri' : (cut2cBdryEdgeRimSimps v_u (vMap v) (tC_bdry v) (wC_bdry v))[2 * a_val + 1 + 1]'(by
                      dsimp [rim_R] at h2_lt; omega) =
                      {v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt} := by
                    simpa only [show 2 * a_val + 1 + 1 = 2 * (a_val + 1) from by omega] using he_tri
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hRecR]
                  dsimp only [Q₀, Q₁, s₀, s₁]
                  simp only [hSR_len', hr_odd]
                  rw [he_tet, he_tri'])
                (hRimDich hConvR hLidSubR hq1_in hq0_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_pos hBdryCond]; simp only [if_neg hi_ne_0]
                  refine ⟨a_fin, rfl, ?_⟩
                  have hs : ((2 * a_fin.val : ℕ) : ℝ) / ((2 * (wC_bdry v).length - 1 : ℕ) : ℝ) = s₁ := by
                    dsimp [s₁, a_fin, m_b]; rw [hr_odd]; push_cast; ring
                  dsimp only [Q₁]; rw [hs])
                (by
                  rw [if_pos hBdryCond]; simp only [if_neg hi_ne_0]
                  exact ⟨b_idx, rfl, by simp [Q₀, s₀, hr_odd, b_idx, m_b]⟩)
        · 
          have hNotBdryCond : ¬ (isInt_b = false ∧ (i.val = 0 ∨ i.val = k - 1)) := by
            rintro ⟨hF, h0 | hL⟩
            · rw [hF] at hActR; simp [h0] at hActR
            · exact hBdryR ⟨hF, hL⟩
          obtain ⟨hChI, _, hActL_int⟩ := hIntChainHelper hNotBdryCond
          obtain ⟨τ_L, hτL_mem, hτL_set, hτL_uv, _⟩ := hTriUnpack i hActL_int
          rcases hChI with ⟨_, _, _, ht2, hwtLen, _, _, hwNotC2, htMemIff, ht0, htMid, htEnd⟩
          let m_i := (wC_int v).length
          have hm_i1 : 1 ≤ m_i := by dsimp [m_i]; omega
          obtain ⟨hRLen, hRGetTet, hRGetTri⟩ := hRimInt v_u (vMap v) (tC_int v) (wC_int v) hm_i1 hwtLen
          let R_full := cut2cIntEdgeRimSimps v_u (vMap v) (tC_int v) (wC_int v)
          let rim_R := (R_full.take (m_i + 1)).reverse
          have hRimRLen : rim_R.length = m_i + 1 := by
            dsimp [rim_R]; rw [List.length_reverse, List.length_take, hRLen]; omega
          have hRimRGet : ∀ (idx : ℕ) (hidx : idx < rim_R.length),
              rim_R[idx]'hidx = R_full[m_i - idx]'(by rw [hRLen]; rw [hRimRLen] at hidx; omega) := by
            intro idx hidx; dsimp [rim_R]
            rw [List.getElem_reverse, List.getElem_take]
            congr 1; rw [List.length_take, hRLen]; rw [hRimRLen] at hidx; omega
          have hSR_len : rim_R.length - 1 = m_i := by rw [hRimRLen]; omega
          have hTetMem : ∀ b_idx : Fin (tC_int v).length, (tC_int v)[b_idx.val]'b_idx.isLt ∈ K'.tets :=
            fun b_idx => ((htMemIff _).mpr (List.getElem_mem b_idx.isLt)).1
          have hSet0 : zhTetFinset ((tC_int v)[0]'(by omega)) =
              {v_u, vMap v, vMap y_R, (wC_int v)[0]'(by omega)} := by
            have he := ht0 τ_R hτR_mem hτR_vu (by omega) (by omega)
            rw [he]; exact finset4_congr3 (hτR_set.trans (finset3_swap23 _ _ _))
          have hSetEnd : zhTetFinset ((tC_int v)[m_i]'(by omega)) =
              {v_u, vMap v, vMap (us_l[next]'(Nat.mod_lt _ hk_pos)), (wC_int v)[m_i - 1]'(by omega)} := by
            have he := htEnd τ_L hτL_mem hτL_uv (by omega) (by omega)
            simp only [show (tC_int v).length - 1 = m_i by omega] at he
            rw [he]; exact finset4_congr3 hτL_set
          have hAdj0 : ∀ (a : ℕ) (ha : a < m_i),
              ({v_u, vMap v, (wC_int v)[a]'ha} : Finset _) ⊆ zhTetFinset ((tC_int v)[a]'(by omega)) := by
            intro a ha; cases a with
            | zero => rw [hSet0]; exact finset3_sub4_4 _ _ _ _
            | succ a' => rw [htMid a' ha (by omega)]; exact finset3_sub4_4 _ _ _ _
          have hAdj1 : ∀ (a : ℕ) (ha : a < m_i),
              ({v_u, vMap v, (wC_int v)[a]'ha} : Finset _) ⊆ zhTetFinset ((tC_int v)[a + 1]'(by omega)) := by
            intro a ha
            by_cases ha1 : a + 1 < m_i
            · rw [htMid a ha1 (by omega)]; exact finset3_sub4_3 _ _ _ _
            · have ha_eq : a + 1 = m_i := by omega
              have ha_sub : a = m_i - 1 := by omega
              simp only [ha_eq]; rw [hSetEnd]; subst ha_sub; exact finset3_sub4_4 _ _ _ _
          rcases List.mem_cons.mp hrec_R with hBase | hRim
          · clear hrec_R
            let b0 : Fin (tC_int v).length := ⟨0, by omega⟩
            have hLastEq : rim_R.getLastD {v_u, vMap v, vMap y_R} =
                zhTetFinset ((tC_int v)[b0.val]'b0.isLt) := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by rw [hRimRLen]; omega)]
              simp only [Option.getD_some]
              rw [hRimRGet (rim_R.length - 1) (by rw [hRimRLen]; omega)]
              have hsub : m_i - (rim_R.length - 1) = 2 * 0 := by rw [hRimRLen]; omega
              simp only [hsub]; exact hRGetTet 0 (by omega) (by rw [hRLen]; omega)
            refine hFinish {v_u, vMap v, vMap y_R} (zhTetFinset ((tC_int v)[b0.val]'b0.isLt))
              (cut2cMkColPt 0 c_R) (cut2cMkColPt 1 c_R) false
              (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).1)
              (hManTetCard _ (hTetMem b0)) hSub12_fR
              (by dsimp [b0]; rw [hSet0]; exact finset3_sub4_3 _ _ _ _)
              ⟨_, hTetMem b0, rfl⟩
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hBase, hbfR_eq, hLastEq])
              (hBaseDich hConvR hLidSubR hcR_in_R (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).2))
              (fun _ => ⟨prev_fin, hPrevProps.1, hSR_eq_prev, by rw [← hcR_eq_prev], by rw [← hcR_eq_prev]⟩)
              (fun hNot => absurd (hSR_eq_prev.symm ▸ (hSecCard3 prev_fin).2) hNot)
              ?_
            rw [if_neg hNotBdryCond]; refine ⟨b0, rfl, ?_⟩
            rw [if_pos (by dsimp [b0]; omega)]
            have hs1 : ((m_i - 2 * b0.val : ℕ) : ℝ) / (m_i : ℝ) = 1 := by
              dsimp [b0]; exact div_self (ne_of_gt (Nat.cast_pos.mpr hm_i1))
            rw [hs1]; simp
          · rcases List.mem_map.mp hRim with ⟨r, _, hRecR⟩
            have hSR_len' : ((cut2cIntEdgeRimSimps v_u (vMap (us_l[i.val]'i.isLt))
                (tC_int (us_l[i.val]'i.isLt)) (wC_int (us_l[i.val]'i.isLt))).take
                ((wC_int (us_l[i.val]'i.isLt)).length + 1)).reverse.length - 1 = m_i := hSR_len
            have hr_lt : r.val < m_i :=
              lt_of_lt_of_eq r.isLt (by rw [if_neg hBdryR]; exact hSR_len')
            let s₀ : ℝ := (r.val : ℝ) / (m_i : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (m_i : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
            have hq0_in : (1 - s₀) • m₁_2d + s₀ • c_R ∈ S_lidR :=
              hSegInHull hConvR hm1_in_R hcR_in_R r.val m_i (by omega) hm_i1
            have hq1_in : (1 - s₁) • m₁_2d + s₁ • c_R ∈ S_lidR :=
              hSegInHull hConvR hm1_in_R hcR_in_R (r.val + 1) m_i (by omega) hm_i1
            have hr0_rim : r.val < rim_R.length := by rw [hRimRLen]; omega
            have hr1_rim : r.val + 1 < rim_R.length := by rw [hRimRLen]; omega
            rcases Nat.even_or_odd' (m_i - (r.val + 1)) with ⟨q_val, hq_even | hq_odd⟩
            · have hq_lt_m : q_val < m_i := by omega
              let a_fin : Fin m_i := ⟨q_val, hq_lt_m⟩
              let b_idx : Fin (tC_int v).length := ⟨q_val, by omega⟩
              have he_r : rim_R[r.val]'hr0_rim = {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m} := by
                rw [hRimRGet r.val hr0_rim]
                have hidx : m_i - r.val = 2 * q_val + 1 := by omega
                simpa only [hidx] using hRGetTri q_val hq_lt_m (by rw [hRLen]; omega)
              have he_r1 : rim_R[r.val + 1]'hr1_rim = zhTetFinset ((tC_int v)[q_val]'(by omega)) := by
                rw [hRimRGet (r.val + 1) hr1_rim]
                simpa only [hq_even] using hRGetTet q_val (by omega) (by rw [hRLen]; omega)
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem hq_lt_m)).1
              refine hFinish {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m}
                (zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt)) Q₀ Q₁ true
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hAdj0 q_val hq_lt_m)
                ⟨_, hTetMem b_idx, rfl⟩
                (by simp only [↓reduceIte]; rw [← hRecR]; simp only [hSR_len']; rw [he_r, he_r1])
                (hRimDich hConvR hLidSubR hq0_in hq1_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_neg hNotBdryCond]; refine ⟨a_fin, rfl, ?_⟩
                  rw [if_pos (by dsimp [a_fin]; omega)]
                  have hsub : (wC_int v).length - (2 * a_fin.val + 1) = r.val := by dsimp [a_fin, m_i] at *; omega
                  dsimp only [Q₀, s₀, m_i]; rw [hsub])
                (by
                  rw [if_neg hNotBdryCond]; refine ⟨b_idx, rfl, ?_⟩
                  rw [if_pos (by dsimp [b_idx]; omega)]
                  have hsub : (wC_int v).length - 2 * b_idx.val = r.val + 1 := by dsimp [b_idx, m_i] at *; omega
                  dsimp only [Q₁, s₁, m_i]; rw [hsub])
            · have hq_lt_m : q_val < m_i := by omega
              let a_fin : Fin m_i := ⟨q_val, hq_lt_m⟩
              let b_idx : Fin (tC_int v).length := ⟨q_val + 1, by omega⟩
              have he_r1 : rim_R[r.val + 1]'hr1_rim = {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m} := by
                rw [hRimRGet (r.val + 1) hr1_rim]
                simpa only [hq_odd] using hRGetTri q_val hq_lt_m (by rw [hRLen]; omega)
              have he_r : rim_R[r.val]'hr0_rim = zhTetFinset ((tC_int v)[q_val + 1]'(by omega)) := by
                rw [hRimRGet r.val hr0_rim]
                have hidx : m_i - r.val = 2 * (q_val + 1) := by omega
                simpa only [hidx] using hRGetTet (q_val + 1) (by omega) (by rw [hRLen]; omega)
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem hq_lt_m)).1
              refine hFinish {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m}
                (zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt)) Q₁ Q₀ false
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hAdj1 q_val hq_lt_m)
                ⟨_, hTetMem b_idx, rfl⟩
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hRecR]; simp only [hSR_len']; rw [he_r, he_r1])
                (hRimDich hConvR hLidSubR hq1_in hq0_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_neg hNotBdryCond]; refine ⟨a_fin, rfl, ?_⟩
                  rw [if_pos (by dsimp [a_fin]; omega)]
                  have hsub : (wC_int v).length - (2 * a_fin.val + 1) = r.val + 1 := by dsimp [a_fin, m_i] at *; omega
                  dsimp only [Q₁, s₁, m_i]; rw [hsub])
                (by
                  rw [if_neg hNotBdryCond]; refine ⟨b_idx, rfl, ?_⟩
                  rw [if_pos (by dsimp [b_idx]; omega)]
                  have hsub : (wC_int v).length - 2 * b_idx.val = r.val := by dsimp [b_idx, m_i] at *; omega
                  dsimp only [Q₀, s₀, m_i]; rw [hsub])
      · rw [if_neg hActR] at hrec_R; simp at hrec_R
    · 
      clear hrec_i
      by_cases hActL : isInt_b = true ∨ i.val + 1 < k
      · rw [if_pos hActL] at hrec_L
        have hk_next : next < k := Nat.mod_lt _ hk_pos
        let y_L := us_l[next]'hk_next
        let S_lidL := triHull2D (p₀, m₁_2d, c_L)
        have hConvL : Convex ℝ S_lidL := convex_convexHull ℝ _
        have hLidSubL : S_lidL ⊆ D_s := by
          intro q hq; refine ⟨(p₀, m₁_2d, c_L), ?_, hq⟩
          unfold cut2cwLidSectorsP0
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          rw [if_pos hActL]; simp [B, C, c_L, m₁_2d, hm0_fst, v, next, k]
        have hm1_in_L : m₁_2d ∈ S_lidL := subset_convexHull ℝ _ (by simp)
        have hcL_in_L : c_L ∈ S_lidL := subset_convexHull ℝ _ (by simp)
        obtain ⟨τ_L, hτL_mem, hτL_set, hτL_uv, _⟩ := hTriUnpack i hActL
        have hSub12_fL : ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ {v_u, vMap v, vMap y_L} :=
          finset2_sub3 _ _ _
        have hbfL_eq : simpBarycenter K'.n {v_u, vMap v, vMap y_L} =
            cut2cFlagPt K'.n h' c₁ δ C2 {v_u, vMap v, vMap y_L} :=
          (hFlagPrimal _ (hSecCard3 i).2).symm
        split_ifs at hrec_L with hBdryL
        · 
          have hBdryCond : isInt_b = false ∧ (i.val = 0 ∨ i.val = k - 1) := ⟨hBdryL.1, Or.inl hBdryL.2⟩
          have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
            not_notMem_and (decide_eq_false_iff_not.mp hBdryL.1)
          have hi_eq_0 : i = ⟨0, hk_pos⟩ := Fin.ext hBdryL.2
          have hChB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b (tC_bdry v) (wC_bdry v) := by
            simpa [v, hi_eq_0] using (hChs.2 hu_bdry).2.1 hk_pos
          rcases hChB with ⟨ht1, hwtLen, _, _, hwNotC2, htMemIff, _, htMid, htEnd⟩
          let m_b := (wC_bdry v).length
          have hm_b1 : 1 ≤ m_b := by dsimp [m_b]; omega
          obtain ⟨hRimLen, hRimGet, hRimLast⟩ := hRimBdry v_u (vMap v) (tC_bdry v) (wC_bdry v) hm_b1 hwtLen
          let rim_L := cut2cBdryEdgeRimSimps v_u (vMap v) (tC_bdry v) (wC_bdry v)
          have hSL_len : rim_L.length - 1 = 2 * m_b - 1 := by dsimp [rim_L]; rw [hRimLen]
          have hTetMem : ∀ b_idx : Fin (tC_bdry v).length, (tC_bdry v)[b_idx.val]'b_idx.isLt ∈ K'.tets :=
            fun b_idx => ((htMemIff _).mpr (List.getElem_mem b_idx.isLt)).1
          have hEndSet : zhTetFinset ((tC_bdry v)[m_b - 1]'(by omega)) =
              {v_u, vMap v, vMap y_L, (wC_bdry v)[m_b - 1]'(by omega)} := by
            have he := htEnd τ_L hτL_mem (Or.inl hτL_uv) (by omega) (by omega)
            have hidx_t : (tC_bdry v).length - 1 = m_b - 1 := by dsimp [m_b]; omega
            simp only [hidx_t] at he; rw [he]; exact finset4_congr3 hτL_set
          have hSubTriTet : ∀ (a : ℕ) (ha : a < m_b),
              ({v_u, vMap v, (wC_bdry v)[a]'ha} : Finset (Fin K'.n)) ⊆
                zhTetFinset ((tC_bdry v)[a]'(hwtLen ▸ ha)) := by
            intro a ha
            by_cases ha1 : a + 1 < m_b
            · rw [htMid a ha1 (hwtLen ▸ ha)]; exact finset3_sub4_3 _ _ _ _
            · have ha_eq : a = m_b - 1 := by omega
              subst ha_eq; rw [hEndSet]; exact finset3_sub4_4 _ _ _ _
          rcases List.mem_cons.mp hrec_L with hBase | hRim
          · clear hrec_L
            let b_last : Fin (tC_bdry v).length := ⟨m_b - 1, by omega⟩
            have hLastEq : rim_L.getLastD {v_u, vMap v, vMap y_L} =
                zhTetFinset ((tC_bdry v)[b_last.val]'b_last.isLt) := hRimLast _
            refine hFinish {v_u, vMap v, vMap y_L} (zhTetFinset ((tC_bdry v)[b_last.val]'b_last.isLt))
              (cut2cMkColPt 0 c_L) (cut2cMkColPt 1 c_L) true
              (hSecCard3 i).1 (hManTetCard _ (hTetMem b_last)) hSub12_fL
              (by dsimp [b_last]; rw [hEndSet]; exact finset3_sub4_3 _ _ _ _)
              ⟨_, hTetMem b_last, rfl⟩
              (by simp only [↓reduceIte]; rw [hBase, hbfL_eq, hLastEq])
              (hBaseDich hConvL hLidSubL hcL_in_L (hSecCard3 i).2)
              (fun _ => ⟨i, hActL, rfl, rfl, rfl⟩)
              (fun hNot => absurd (hSecCard3 i).2 hNot)
              ?_
            rw [if_pos hBdryCond]; refine ⟨b_last, rfl, ?_⟩
            simp only [if_pos hBdryL.2]
            have hs1 : ((2 * b_last.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ) = 1 := by
              have hnum : 2 * b_last.val + 1 = 2 * m_b - 1 := by dsimp [b_last]; omega
              rw [hnum, div_self (ne_of_gt (Nat.cast_pos.mpr (by omega)))]
            rw [hs1]; simp
          · rcases List.mem_map.mp hRim with ⟨r, _, hRecL⟩
            have hSL_len' : (cut2cBdryEdgeRimSimps v_u (vMap (us_l[i.val]'i.isLt))
                (tC_bdry (us_l[i.val]'i.isLt)) (wC_bdry (us_l[i.val]'i.isLt))).length - 1 = 2 * m_b - 1 := hSL_len
            have hr_lt : r.val < 2 * m_b - 1 :=
              lt_of_lt_of_eq r.isLt (by rw [if_pos hBdryL]; exact hSL_len')
            let s₀ : ℝ := (r.val : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / ((2 * m_b - 1 : ℕ) : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
            have hq0_in : (1 - s₀) • m₁_2d + s₀ • c_L ∈ S_lidL :=
              hSegInHull hConvL hm1_in_L hcL_in_L r.val (2 * m_b - 1) (by omega) (by omega)
            have hq1_in : (1 - s₁) • m₁_2d + s₁ • c_L ∈ S_lidL :=
              hSegInHull hConvL hm1_in_L hcL_in_L (r.val + 1) (2 * m_b - 1) (by omega) (by omega)
            rcases Nat.even_or_odd' r.val with ⟨a_val, hr_even | hr_odd⟩
            · have ha_lt : a_val < m_b := by omega
              let a_fin : Fin m_b := ⟨a_val, ha_lt⟩
              let b_idx : Fin (tC_bdry v).length := ⟨a_val, hwtLen ▸ ha_lt⟩
              have h0_lt : 2 * a_val < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              have h1_lt : 2 * a_val + 1 < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              obtain ⟨he0, he1⟩ := hRimGet a_val ha_lt h0_lt h1_lt
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem ha_lt)).1
              refine hFinish {v_u, vMap v, (wC_bdry v)[a_val]'ha_lt}
                (zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt)) Q₀ Q₁ false
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hSubTriTet a_val ha_lt)
                ⟨_, hTetMem b_idx, rfl⟩
                (by
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hRecL]
                  dsimp only [Q₀, Q₁, s₀, s₁]
                  simp only [hSL_len', hr_even]; rw [he0, he1])
                (hRimDich hConvL hLidSubL hq0_in hq1_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_pos hBdryCond]; simp only [if_pos hBdryL.2]
                  exact ⟨a_fin, rfl, by simp [Q₀, s₀, hr_even, a_fin, m_b]⟩)
                (by
                  rw [if_pos hBdryCond]; simp only [if_pos hBdryL.2]
                  exact ⟨b_idx, rfl, by simp [Q₁, s₁, hr_even, b_idx, m_b]⟩)
            · have ha1_lt : a_val + 1 < m_b := by omega
              let a_fin : Fin m_b := ⟨a_val + 1, ha1_lt⟩
              let b_idx : Fin (tC_bdry v).length := ⟨a_val, hwtLen ▸ (Nat.lt_of_succ_lt ha1_lt)⟩
              have h0_lt : 2 * a_val < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              have h1_lt : 2 * a_val + 1 < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              have h2_lt : 2 * (a_val + 1) < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              have h3_lt : 2 * (a_val + 1) + 1 < rim_L.length := by dsimp [rim_L]; rw [hRimLen]; omega
              have he_tet := (hRimGet a_val (Nat.lt_of_succ_lt ha1_lt) h0_lt h1_lt).2
              have he_tri := (hRimGet (a_val + 1) ha1_lt h2_lt h3_lt).1
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem ha1_lt)).1
              have hSub23 : ({v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt} : Finset _) ⊆
                  zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt) := by
                dsimp [b_idx]; rw [htMid a_val ha1_lt (hwtLen ▸ Nat.lt_of_succ_lt ha1_lt)]
                exact finset3_sub4_4 _ _ _ _
              refine hFinish {v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt}
                (zhTetFinset ((tC_bdry v)[b_idx.val]'b_idx.isLt)) Q₁ Q₀ true
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 hSub23
                ⟨_, hTetMem b_idx, rfl⟩
                (by
                  have he_tri' : (cut2cBdryEdgeRimSimps v_u (vMap v) (tC_bdry v) (wC_bdry v))[2 * a_val + 1 + 1]'(by
                      dsimp [rim_L] at h2_lt; omega) =
                      {v_u, vMap v, (wC_bdry v)[a_val + 1]'ha1_lt} := by
                    simpa only [show 2 * a_val + 1 + 1 = 2 * (a_val + 1) from by omega] using he_tri
                  simp only [↓reduceIte]; rw [← hRecL]
                  dsimp only [Q₀, Q₁, s₀, s₁]
                  simp only [hSL_len', hr_odd]
                  rw [he_tet, he_tri'])
                (hRimDich hConvL hLidSubL hq1_in hq0_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_pos hBdryCond]; simp only [if_pos hBdryL.2]
                  refine ⟨a_fin, rfl, ?_⟩
                  have hs : ((2 * a_fin.val : ℕ) : ℝ) / ((2 * (wC_bdry v).length - 1 : ℕ) : ℝ) = s₁ := by
                    dsimp [s₁, a_fin, m_b]; rw [hr_odd]; push_cast; ring
                  dsimp only [Q₁]; rw [hs])
                (by
                  rw [if_pos hBdryCond]; simp only [if_pos hBdryL.2]
                  exact ⟨b_idx, rfl, by simp [Q₀, s₀, hr_odd, b_idx, m_b]⟩)
        · 
          have hNotBdryCond : ¬ (isInt_b = false ∧ (i.val = 0 ∨ i.val = k - 1)) := by
            rintro ⟨hF, h0 | hL⟩
            · exact hBdryL ⟨hF, h0⟩
            · simp [hF] at hActL; dsimp [k] at hL hActL; omega
          obtain ⟨hChI, hActR_int, _⟩ := hIntChainHelper hNotBdryCond
          have hk_prev : prev < k := Nat.mod_lt _ hk_pos
          let prev_fin : Fin k := ⟨prev, hk_prev⟩
          have hPrevProps : (isInt_b = true ∨ prev_fin.val + 1 < k) ∧ (prev_fin.val + 1) % k = i.val := by
            by_cases hi0 : 0 < i.val
            · have h1 : i.val + k - 1 = (i.val - 1) + k := by have := i.isLt; omega
              have hp : prev_fin.val = i.val - 1 := by
                dsimp [prev_fin, prev]
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
              exact ⟨Or.inr (by have := i.isLt; omega),
                by rw [hp, show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt i.isLt]⟩
            · rcases hActR_int with hInt | hPos
              · have hi_eq : i.val = 0 := by omega
                have hp : prev_fin.val = k - 1 := by
                  dsimp [prev_fin, prev]
                  rw [hi_eq, zero_add, Nat.mod_eq_of_lt (by dsimp [k]; omega)]
                exact ⟨Or.inl hInt,
                  by rw [hp, show k - 1 + 1 = k from by dsimp [k]; omega, Nat.mod_self, hi_eq]⟩
              · omega
          obtain ⟨τ_R, hτR_mem, hτR_set, _, hτR_vu⟩ := hTriUnpack prev_fin hPrevProps.1
          have hv_next_prev : us_l[(prev_fin.val + 1) % k]'(Nat.mod_lt _ hk_pos) = v := by
            have : (⟨(prev_fin.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := Fin.ext hPrevProps.2
            simpa [v] using congrArg (fun idx : Fin k => us_l[idx.val]'idx.isLt) this
          rw [hv_next_prev] at hτR_vu hτR_set
          rcases hChI with ⟨_, _, _, ht2, hwtLen, _, _, hwNotC2, htMemIff, ht0, htMid, htEnd⟩
          let m_i := (wC_int v).length
          have hm_i1 : 1 ≤ m_i := by dsimp [m_i]; omega
          obtain ⟨hRLen, hRGetTet, hRGetTri⟩ := hRimInt v_u (vMap v) (tC_int v) (wC_int v) hm_i1 hwtLen
          let R_full := cut2cIntEdgeRimSimps v_u (vMap v) (tC_int v) (wC_int v)
          let rim_L := R_full.drop m_i
          have hRimLLen : rim_L.length = m_i + 1 := by
            dsimp [rim_L]; rw [List.length_drop, hRLen]; omega
          have hRimLGet : ∀ (idx : ℕ) (hidx : idx < rim_L.length),
              rim_L[idx]'hidx = R_full[m_i + idx]'(by rw [hRLen]; rw [hRimLLen] at hidx; omega) := by
            intro idx hidx; dsimp [rim_L]; rw [List.getElem_drop]
          have hSL_len : rim_L.length - 1 = m_i := by rw [hRimLLen]; omega
          have hTetMem : ∀ b_idx : Fin (tC_int v).length, (tC_int v)[b_idx.val]'b_idx.isLt ∈ K'.tets :=
            fun b_idx => ((htMemIff _).mpr (List.getElem_mem b_idx.isLt)).1
          have hSet0 : zhTetFinset ((tC_int v)[0]'(by omega)) =
              {v_u, vMap v, vMap (us_l[prev]'hk_prev), (wC_int v)[0]'(by omega)} := by
            have he := ht0 τ_R hτR_mem hτR_vu (by omega) (by omega)
            rw [he]; exact (finset4_congr3 hτR_set).trans (finset4_swap23 _ _ _ _)
          have hSetEnd : zhTetFinset ((tC_int v)[m_i]'(by omega)) =
              {v_u, vMap v, vMap y_L, (wC_int v)[m_i - 1]'(by omega)} := by
            have he := htEnd τ_L hτL_mem hτL_uv (by omega) (by omega)
            simp only [show (tC_int v).length - 1 = m_i by omega] at he
            rw [he]; exact finset4_congr3 hτL_set
          have hAdj0 : ∀ (a : ℕ) (ha : a < m_i),
              ({v_u, vMap v, (wC_int v)[a]'ha} : Finset _) ⊆ zhTetFinset ((tC_int v)[a]'(by omega)) := by
            intro a ha; cases a with
            | zero => rw [hSet0]; exact finset3_sub4_4 _ _ _ _
            | succ a' => rw [htMid a' ha (by omega)]; exact finset3_sub4_4 _ _ _ _
          have hAdj1 : ∀ (a : ℕ) (ha : a < m_i),
              ({v_u, vMap v, (wC_int v)[a]'ha} : Finset _) ⊆ zhTetFinset ((tC_int v)[a + 1]'(by omega)) := by
            intro a ha
            by_cases ha1 : a + 1 < m_i
            · rw [htMid a ha1 (by omega)]; exact finset3_sub4_3 _ _ _ _
            · have ha_eq : a + 1 = m_i := by omega
              have ha_sub : a = m_i - 1 := by omega
              simp only [ha_eq]; rw [hSetEnd]; subst ha_sub; exact finset3_sub4_4 _ _ _ _
          have hMidTriEval : ∀ (a_fin : Fin m_i) (idx : ℕ), m_i + idx = 2 * a_fin.val + 1 →
              (if 2 * a_fin.val + 1 ≤ m_i then
                let s_a : ℝ := ((m_i - (2 * a_fin.val + 1) : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_R)
              else
                let s_a : ℝ := (((2 * a_fin.val + 1) - m_i : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_a) • m₁_2d + s_a • c_L)) =
              cut2cMkColPt 1 ((1 - (idx : ℝ) / (m_i : ℝ)) • m₁_2d + ((idx : ℝ) / (m_i : ℝ)) • c_L) := by
            intro a_fin idx hEqIdx
            by_cases hle : 2 * a_fin.val + 1 ≤ m_i
            · have hidx0 : idx = 0 := by omega
              have hsub0 : m_i - (2 * a_fin.val + 1) = 0 := by omega
              rw [if_pos hle, hidx0, hsub0]; simp
            · rw [if_neg hle]
              have hsub : (2 * a_fin.val + 1) - m_i = idx := by omega
              simp [hsub]
          have hMidTetEval : ∀ (b_idx : Fin (tC_int v).length) (idx : ℕ), m_i + idx = 2 * b_idx.val →
              (if 2 * b_idx.val ≤ m_i then
                let s_b : ℝ := ((m_i - 2 * b_idx.val : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_R)
              else
                let s_b : ℝ := ((2 * b_idx.val - m_i : ℕ) : ℝ) / (m_i : ℝ)
                cut2cMkColPt 1 ((1 - s_b) • m₁_2d + s_b • c_L)) =
              cut2cMkColPt 1 ((1 - (idx : ℝ) / (m_i : ℝ)) • m₁_2d + ((idx : ℝ) / (m_i : ℝ)) • c_L) := by
            intro b_idx idx hEqIdx
            by_cases hle : 2 * b_idx.val ≤ m_i
            · have hidx0 : idx = 0 := by omega
              have hsub0 : m_i - 2 * b_idx.val = 0 := by omega
              rw [if_pos hle, hidx0, hsub0]; simp
            · rw [if_neg hle]
              have hsub : 2 * b_idx.val - m_i = idx := by omega
              simp [hsub]
          rcases List.mem_cons.mp hrec_L with hBase | hRim
          · clear hrec_L
            let b_end : Fin (tC_int v).length := ⟨m_i, by omega⟩
            have hLastEq : rim_L.getLastD {v_u, vMap v, vMap y_L} =
                zhTetFinset ((tC_int v)[b_end.val]'b_end.isLt) := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by rw [hRimLLen]; omega)]
              simp only [Option.getD_some]
              rw [hRimLGet (rim_L.length - 1) (by rw [hRimLLen]; omega)]
              have hidx : m_i + (rim_L.length - 1) = 2 * m_i := by rw [hRimLLen]; omega
              simpa only [hidx] using hRGetTet m_i (by omega) (by rw [hRLen]; omega)
            refine hFinish {v_u, vMap v, vMap y_L} (zhTetFinset ((tC_int v)[b_end.val]'b_end.isLt))
              (cut2cMkColPt 0 c_L) (cut2cMkColPt 1 c_L) true
              (hSecCard3 i).1 (hManTetCard _ (hTetMem b_end)) hSub12_fL
              (by dsimp [b_end]; rw [hSetEnd]; exact finset3_sub4_3 _ _ _ _)
              ⟨_, hTetMem b_end, rfl⟩
              (by simp only [↓reduceIte]; rw [hBase, hbfL_eq, hLastEq])
              (hBaseDich hConvL hLidSubL hcL_in_L (hSecCard3 i).2)
              (fun _ => ⟨i, hActL, rfl, rfl, rfl⟩)
              (fun hNot => absurd (hSecCard3 i).2 hNot)
              ?_
            rw [if_neg hNotBdryCond]; refine ⟨b_end, rfl, ?_⟩
            rw [hMidTetEval b_end m_i (by dsimp [b_end]; omega)]
            rw [div_self (ne_of_gt (Nat.cast_pos.mpr hm_i1))]; simp
          · rcases List.mem_map.mp hRim with ⟨r, _, hRecL⟩
            have hSL_len' : ((cut2cIntEdgeRimSimps v_u (vMap (us_l[i.val]'i.isLt))
                (tC_int (us_l[i.val]'i.isLt)) (wC_int (us_l[i.val]'i.isLt))).drop
                (wC_int (us_l[i.val]'i.isLt)).length).length - 1 = m_i := hSL_len
            have hr_lt : r.val < m_i :=
              lt_of_lt_of_eq r.isLt (by rw [if_neg hBdryL]; exact hSL_len')
            let s₀ : ℝ := (r.val : ℝ) / (m_i : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (m_i : ℝ)
            let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
            let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
            have hq0_in : (1 - s₀) • m₁_2d + s₀ • c_L ∈ S_lidL :=
              hSegInHull hConvL hm1_in_L hcL_in_L r.val m_i (by omega) hm_i1
            have hq1_in : (1 - s₁) • m₁_2d + s₁ • c_L ∈ S_lidL :=
              hSegInHull hConvL hm1_in_L hcL_in_L (r.val + 1) m_i (by omega) hm_i1
            have hr0_rim : r.val < rim_L.length := by rw [hRimLLen]; omega
            have hr1_rim : r.val + 1 < rim_L.length := by rw [hRimLLen]; omega
            rcases Nat.even_or_odd' (m_i + r.val) with ⟨q_val, hq_even | hq_odd⟩
            · have hq_lt_m : q_val < m_i := by omega
              let a_fin : Fin m_i := ⟨q_val, hq_lt_m⟩
              let b_idx : Fin (tC_int v).length := ⟨q_val, by omega⟩
              have he_r : rim_L[r.val]'hr0_rim = zhTetFinset ((tC_int v)[q_val]'(by omega)) := by
                rw [hRimLGet r.val hr0_rim]
                simpa only [hq_even] using hRGetTet q_val (by omega) (by rw [hRLen]; omega)
              have he_r1 : rim_L[r.val + 1]'hr1_rim = {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m} := by
                rw [hRimLGet (r.val + 1) hr1_rim]
                have hidx : m_i + (r.val + 1) = 2 * q_val + 1 := by omega
                simpa only [hidx] using hRGetTri q_val hq_lt_m (by rw [hRLen]; omega)
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem hq_lt_m)).1
              refine hFinish {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m}
                (zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt)) Q₁ Q₀ true
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hAdj0 q_val hq_lt_m)
                ⟨_, hTetMem b_idx, rfl⟩
                (by simp only [↓reduceIte]; rw [← hRecL]; simp only [hSL_len']; rw [he_r, he_r1])
                (hRimDich hConvL hLidSubL hq1_in hq0_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_neg hNotBdryCond]
                  exact ⟨a_fin, rfl, (hMidTriEval a_fin (r.val + 1) (by dsimp [a_fin]; omega)).symm⟩)
                (by
                  rw [if_neg hNotBdryCond]
                  exact ⟨b_idx, rfl, (hMidTetEval b_idx r.val (by dsimp [b_idx]; omega)).symm⟩)
            · have hq_lt_m : q_val < m_i := by omega
              let a_fin : Fin m_i := ⟨q_val, hq_lt_m⟩
              let b_idx : Fin (tC_int v).length := ⟨q_val + 1, by omega⟩
              have he_r : rim_L[r.val]'hr0_rim = {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m} := by
                rw [hRimLGet r.val hr0_rim]
                simpa only [hq_odd] using hRGetTri q_val hq_lt_m (by rw [hRLen]; omega)
              have he_r1 : rim_L[r.val + 1]'hr1_rim = zhTetFinset ((tC_int v)[q_val + 1]'(by omega)) := by
                rw [hRimLGet (r.val + 1) hr1_rim]
                have hidx : m_i + (r.val + 1) = 2 * (q_val + 1) := by omega
                simpa only [hidx] using hRGetTet (q_val + 1) (by omega) (by rw [hRLen]; omega)
              obtain ⟨hC2, hNotC2, hSub12⟩ := hOffCard3 _ (hwNotC2 _ (List.getElem_mem hq_lt_m)).1
              refine hFinish {v_u, vMap v, (wC_int v)[q_val]'hq_lt_m}
                (zhTetFinset ((tC_int v)[b_idx.val]'b_idx.isLt)) Q₀ Q₁ false
                hC2 (hManTetCard _ (hTetMem b_idx)) hSub12 (hAdj1 q_val hq_lt_m)
                ⟨_, hTetMem b_idx, rfl⟩
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hRecL]; simp only [hSL_len']; rw [he_r, he_r1])
                (hRimDich hConvL hLidSubL hq0_in hq1_in hNotC2)
                (fun hSub => absurd hSub hNotC2)
                (fun _ => by
                  rw [if_neg hNotBdryCond]
                  exact ⟨a_fin, rfl, (hMidTriEval a_fin r.val (by dsimp [a_fin]; omega)).symm⟩)
                (by
                  rw [if_neg hNotBdryCond]
                  exact ⟨b_idx, rfl, (hMidTetEval b_idx (r.val + 1) (by dsimp [b_idx]; omega)).symm⟩)
      · rw [if_neg hActL] at hrec_L; simp at hrec_L

  
  intro C'₂ us Q_u isInt D_lid wallRecs Ψ_cup cupTets Cyl_u
    hExc hStarSys hFlagUniq hChains hLidCover hPsiLidImg hPsiLidInj hCylEq
    hTetDet hWallEq hTauEq hCore
  obtain ⟨_, _, _, _, _, hδ_pos, _, _, _, hManK', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hvMap_inj, _, _, _, _, _, _, hActiveTet, _⟩ := hExc
  have hManTetCard : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 := hManK'.2.2.1
  clear hManK'
  obtain ⟨_, hStarFan, _, hFanLift, _⟩ := hStarSys
  obtain ⟨hk3, hus_nd, hu_not, _⟩ := hStarFan u
  clear hStarFan
  have hk_pos : 0 < us.length := by dsimp [us]; omega
  have hSecTri : ∀ i : Fin us.length,
      (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i.val + 1 < us.length) →
      ∃ τ ∈ tris₂,
        (u, us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] := by
    intro i hi
    have hi' : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length :=
      hi.imp of_decide_eq_true id
    obtain ⟨τ, hτ_mem, _, hcyc, _⟩ := (hFanLift u i hi').2
    exact ⟨τ, hτ_mem, hcyc⟩
  clear hFanLift

  let U_oth : Finset (Fin N₂) := Finset.univ.erase u
  have hU_ne : U_oth.Nonempty :=
    ⟨us[0]'hk_pos, Finset.mem_erase.mpr
      ⟨fun h => by
        have hm : us[0]'hk_pos ∈ us := List.getElem_mem hk_pos
        rw [h] at hm; exact hu_not hm, Finset.mem_univ _⟩⟩
  have hvu_C2 : vMap u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hvMap_C2 : ∀ y : Fin N₂, vMap y ∈ C'₂ :=
    fun y => Finset.mem_image_of_mem vMap (Finset.mem_univ y)

  have hWallDet : ∀ rec ∈ wallRecs, 0 < tetDet rec.1 := by
    intro rec hrec
    exact hTetDet rec.1 (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hrec))

  have hLidRoute : ∀ x ∈ Cyl_u, x ∉ cut2cwLidConeSet (pFund u) D_lid →
      ∃ rec ∈ wallRecs, x ∈ polyCellSet (tetCell rec.1) := by
    intro x hxCyl hxNotLid
    rcases hxCyl with ⟨T, hT_mem, hxT⟩
    have hDetT : 0 < tetDet T := hTetDet T hT_mem
    rcases List.mem_append.mp hT_mem with hT_lid | hT_wall
    · rcases List.mem_map.mp hT_lid with ⟨d, hd_mem, hT_eq⟩
      obtain ⟨hb_nonneg, hb_sum, hb_comb⟩ := hCramer T hDetT x hxT
      have hSubD : triHull2D d ⊆ D_lid := by
        intro q hq; rw [hLidCover]; exact ⟨d, hd_mem, hq⟩
      have hd1 : d.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hd21 : d.2.1 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      have hd22 : d.2.2 ∈ triHull2D d := subset_convexHull ℝ _ (by simp)
      let tb := cut2cwTetBary T x
      have hComb' : x = tb 0 • cut2cMkColPt 0 (pFund u) + tb 1 • cut2cMkColPt 1 d.1 +
          tb 2 • cut2cMkColPt 1 d.2.2 + tb 3 • cut2cMkColPt 1 d.2.1 := by
        have hc : x = tb 0 • T.1 + tb 1 • T.2.1 + tb 2 • T.2.2.1 + tb 3 • T.2.2.2 := hb_comb.symm
        have h0 : T.1 = cut2cMkColPt 0 (pFund u) := by rw [← hT_eq]
        have h1 : T.2.1 = cut2cMkColPt 1 d.1 := by rw [← hT_eq]
        have h2 : T.2.2.1 = cut2cMkColPt 1 d.2.2 := by rw [← hT_eq]
        have h3 : T.2.2.2 = cut2cMkColPt 1 d.2.1 := by rw [← hT_eq]
        rw [h0, h1, h2, h3] at hc; exact hc
      have hb4 : tb 0 + tb 1 + tb 2 + tb 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hb_sum
      have hx_in : x ∈ cut2cwLidConeSet (pFund u) D_lid := by
        rw [hComb']
        exact hConeCombo (D_s := D_lid) (convex_convexHull ℝ _) hSubD hd1 hd22 hd21
          (hb_nonneg 0) (hb_nonneg 1) (hb_nonneg 2) (hb_nonneg 3) hb4
      exact absurd hx_in hxNotLid
    · rcases List.mem_map.mp hT_wall with ⟨rec, hrec_mem, hfst⟩
      exact ⟨rec, hrec_mem, hfst ▸ hxT⟩

  have hLidMax : ∀ q ∈ D_lid, ∀ y : Fin N₂, Ψ_lid q (vMap y) ≤ Ψ_lid q (vMap u) := by
    intro q hq y
    have hmem : Ψ_lid q ∈ cut2cLocalLidSet K' h' c₁ δ vMap u b := by
      rw [← hPsiLidImg]; exact Set.mem_image_of_mem Ψ_lid hq
    rcases hmem with ⟨_, _, _, _, _, _, hw_max⟩
    exact hw_max y

  obtain ⟨hLidRhoLe, hLidConeInj⟩ :=
    hLidConeProps vMap hvMap_inj u U_oth rfl hU_ne (pFund u) D_lid Ψ_lid hLidMax hPsiLidInj

  
  intro x₁ hx₁ x₂ hx₂ hEq
  have hτ : x₁ 1 = x₂ 1 := by rw [← hTauEq x₁ hx₁, ← hTauEq x₂ hx₂, hEq]
  have hx₁_sl := hModelSlice0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt x₁ (hCylEq ▸ hx₁)
  have hx₂_sl := hModelSlice0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt x₂ (hCylEq ▸ hx₂)

  by_cases hτ0 : x₁ 1 = 0
  · 
    have hτ20 : x₂ 1 = 0 := hτ.symm.trans hτ0
    obtain ⟨i₁, hlen₁, hact₁, hEx₁⟩ := hx₁_sl.2 hτ0
    obtain ⟨i₂, hlen₂, hact₂, hEx₂⟩ := hx₂_sl.2 hτ20
    have hiQ₁ : i₁.val < Q_u.length := Nat.lt_of_lt_of_eq i₁.isLt hlen₁.symm
    have hjQ₁ : (i₁.val + 1) % us.length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen₁.symm
    have hiQ₂ : i₂.val < Q_u.length := Nat.lt_of_lt_of_eq i₂.isLt hlen₂.symm
    have hjQ₂ : (i₂.val + 1) % us.length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen₂.symm
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hx₁_mk⟩ := hEx₁ hiQ₁ hjQ₁
    obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hx₂_mk⟩ := hEx₂ hiQ₂ hjQ₂
    have hz₁ := hCore i₁ hact₁ hiQ₁ hjQ₁ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum (hx₁_mk ▸ hx₁)
    have hz₂ := hCore i₂ hact₂ hiQ₂ hjQ₂ β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum (hx₂_mk ▸ hx₂)
    rw [← hx₁_mk] at hz₁
    rw [← hx₂_mk] at hz₂
    have hq₁ := hCoreRecov vMap hvMap_inj u us Q_u hlen₁ hus_nd hu_not (pFund u) i₁ α₀ α₁ α₂ (Ψ_cup x₁) hz₁
    have hq₂ := hCoreRecov vMap hvMap_inj u us Q_u hlen₁ hus_nd hu_not (pFund u) i₂ β₀ β₁ β₂ (Ψ_cup x₂) hz₂
    rw [hx₁_mk, hx₂_mk, hq₁, hq₂, hEq]
  · 
    have hx1_pos : 0 < x₁ 1 := lt_of_le_of_ne hx₁_sl.1.1 (Ne.symm hτ0)
    have hx2_pos : 0 < x₂ 1 := hτ ▸ hx1_pos
    have hLidCupEval : ∀ y ∈ cut2cwLidConeSet (pFund u) D_lid,
        Ψ_cup y = cut2cwLidEval (vMap u) (pFund u) Ψ_lid y := by
      intro y hy; dsimp [Ψ_cup, cut2cwCupMap]; exact if_pos hy
    have hWallRhoGt : ∀ y ∈ Cyl_u, y ∉ cut2cwLidConeSet (pFund u) D_lid →
        y 1 < U_oth.sup' hU_ne (fun v_y => Ψ_cup y (vMap v_y)) + (1 - Ψ_cup y (vMap u)) := by
      intro y hyCyl hyNot
      obtain ⟨rec, hrec, hyRec⟩ := hLidRoute y hyCyl hyNot
      obtain ⟨S, w, i, P, _, hMonos, hS0, hS1, ⟨t_y, ht_mem, hS3_tet⟩, hw_nonneg, hw_sum,
        _, hAffEq, hDich, _, _, _, _, _⟩ :=
        hS4 (pFund u) us Q_u (fun v => mBotZ u v b) (fun v => tChainInt u v b)
          (fun v => wChainInt u v b) (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
          hk3 hus_nd hu_not hvMap_inj hManTetCard hSecTri hChains rec hrec (hWallDet rec hrec) y hyRec hyNot
      have hz_eq : Ψ_cup y = ∑ m : Fin 4, w m • cut2cFlagPt K'.n h' c₁ δ C'₂ (S m) :=
        (hWallEq rec hrec hyRec).trans hAffEq
      have hvu_tet : vMap u ∈ zhTetFinset t_y :=
        hS3_tet ▸ hMonos 0 3 (Fin.zero_le 3) (by rw [hS0]; simp)
      have h3δ : ∀ b_w ∈ zhTetFinset t_y \ C'₂, 3 * δ ≤ |h' b_w - c₁| :=
        (hActiveTet t_y ht_mem ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_tet, hvu_C2⟩⟩).2.2.1
      let p_fl := cut2cFlagPt K'.n h' c₁ δ C'₂
      have hLaw : ∀ m : Fin 4, 0 ≤ p_fl (S m) (vMap u) ∧
          ∀ y' ∈ C'₂, p_fl (S m) y' = if y' ∈ S m then p_fl (S m) (vMap u) else 0 := by
        intro m
        exact hFlagAnnLaw h' c₁ δ hδ_pos C'₂ (zhTetFinset t_y) (S m) (vMap u) hvu_C2
          (hMonos 0 m (Fin.zero_le m) (by rw [hS0]; simp))
          (hS3_tet ▸ hMonos m 3 (Fin.le_last m)) h3δ
      have hp0_u : p_fl (S 0) (vMap u) = 1 := by
        dsimp [p_fl]; rw [hS0]; unfold cut2cFlagPt
        rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hvu_C2)]
        simp [simpBarycenter]
      have hv_ne_u : us[i.val]'i.isLt ≠ u := fun h => by
        have hm : us[i.val]'i.isLt ∈ us := List.getElem_mem i.isLt
        rw [h] at hm; exact hu_not hm
      have hRhoEq := hWallRhoEval vMap hvMap_inj C'₂ rfl u (us[i.val]'i.isLt) hv_ne_u
        U_oth rfl hU_ne p_fl S w hS0 hS1 hMonos hp0_u hLaw hw_nonneg hw_sum
      dsimp only at hRhoEq
      rw [hz_eq, hRhoEq]
      rcases hDich with ⟨hy1, hw12, _⟩ | ⟨hy1, hw1, _⟩ <;> linarith [hw_nonneg 2, hw_nonneg 3]

    by_cases hc₁ : x₁ ∈ cut2cwLidConeSet (pFund u) D_lid <;>
      by_cases hc₂ : x₂ ∈ cut2cwLidConeSet (pFund u) D_lid
    · 
      have hEvalEq : cut2cwLidEval (vMap u) (pFund u) Ψ_lid x₁ =
          cut2cwLidEval (vMap u) (pFund u) Ψ_lid x₂ := by
        rw [← hLidCupEval x₁ hc₁, ← hLidCupEval x₂ hc₂, hEq]
      exact hLidConeInj x₁ hc₁ x₂ hc₂ hx1_pos hτ hEvalEq
    · 
      have hle := hLidRhoLe x₁ hc₁ hx1_pos
      dsimp only at hle
      rw [← hLidCupEval x₁ hc₁, hEq] at hle
      linarith [hWallRhoGt x₂ hx₂ hc₂]
    · 
      have hle := hLidRhoLe x₂ hc₂ hx2_pos
      dsimp only at hle
      rw [← hLidCupEval x₂ hc₂, ← hEq] at hle
      linarith [hWallRhoGt x₁ hx₁ hc₁]
    · 
      obtain ⟨rec₁, hrec₁, hx₁_rec⟩ := hLidRoute x₁ hx₁ hc₁
      obtain ⟨rec₂, hrec₂, hx₂_rec⟩ := hLidRoute x₂ hx₂ hc₂
      obtain ⟨S₁, w₁, i₁, P₁, hCards₁, hMonos₁, hS0₁, hS1₁, ⟨t₁, ht₁_mem, hS3₁_tet⟩,
        hw₁_nonneg, _hw₁_sum, hx₁_comb, hAff₁, hDich₁, hP0₁, hP1₁, hP2C2₁, hP2Not₁, hP3₁⟩ :=
        hS4 (pFund u) us Q_u (fun v => mBotZ u v b) (fun v => tChainInt u v b)
          (fun v => wChainInt u v b) (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
          hk3 hus_nd hu_not hvMap_inj hManTetCard hSecTri hChains rec₁ hrec₁ (hWallDet rec₁ hrec₁) x₁ hx₁_rec hc₁
      obtain ⟨S₂, w₂, i₂, P₂, hCards₂, hMonos₂, hS0₂, hS1₂, ⟨t₂, ht₂_mem, hS3₂_tet⟩,
        hw₂_nonneg, _hw₂_sum, hx₂_comb, hAff₂, hDich₂, hP0₂, hP1₂, hP2C2₂, hP2Not₂, hP3₂⟩ :=
        hS4 (pFund u) us Q_u (fun v => mBotZ u v b) (fun v => tChainInt u v b)
          (fun v => wChainInt u v b) (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
          hk3 hus_nd hu_not hvMap_inj hManTetCard hSecTri hChains rec₂ hrec₂ (hWallDet rec₂ hrec₂) x₂ hx₂_rec hc₂
      have hSumFlagEq : (∑ m : Fin 4, w₁ m • cut2cFlagPt K'.n h' c₁ δ C'₂ (S₁ m)) =
          ∑ m : Fin 4, w₂ m • cut2cFlagPt K'.n h' c₁ δ C'₂ (S₂ m) := by
        rw [← hAff₁, ← hWallEq rec₁ hrec₁ hx₁_rec, hEq, hWallEq rec₂ hrec₂ hx₂_rec, hAff₂]
      have hNe0₁ : (S₁ 0 ∩ C'₂).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨by rw [hS0₁]; simp, hvu_C2⟩⟩
      have hNe0₂ : (S₂ 0 ∩ C'₂).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨by rw [hS0₂]; simp, hvu_C2⟩⟩
      have hGrad := hGradedUniq (cut2cFlagPt K'.n h' c₁ δ C'₂) C'₂
        (fun s => ∃ t ∈ K'.tets, s ⊆ zhTetFinset t)
        (fun hab ⟨t, ht, hsub⟩ => ⟨t, ht, hab.trans hsub⟩)
        hFlagUniq S₁ S₂ w₁ w₂ hCards₁ hCards₂ hMonos₁ hMonos₂ hNe0₁ hNe0₂
        ⟨t₁, ht₁_mem, by rw [hS3₁_tet]⟩ ⟨t₂, ht₂_mem, by rw [hS3₂_tet]⟩
        hw₁_nonneg hw₂_nonneg hSumFlagEq
      have hw_eq : ∀ m : Fin 4, w₁ m = w₂ m := fun m => (hGrad m).1
      have hS_eq : ∀ m : Fin 4, 0 < w₁ m → S₁ m = S₂ m := fun m => (hGrad m).2

      by_cases hw1_pos : 0 < w₁ 1
      · 
        have hS1_eq : ({vMap u, vMap (us[i₁.val]'i₁.isLt)} : Finset (Fin K'.n)) =
            {vMap u, vMap (us[i₂.val]'i₂.isLt)} := by
          rw [← hS1₁, ← hS1₂]; exact hS_eq 1 hw1_pos
        have hi_eq : i₁ = i₂ := by
          have hm : vMap (us[i₁.val]'i₁.isLt) ∈ ({vMap u, vMap (us[i₂.val]'i₂.isLt)} : Finset (Fin K'.n)) := by
            rw [← hS1_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · have hm' : us[i₁.val]'i₁.isLt ∈ us := List.getElem_mem i₁.isLt
            rw [hvMap_inj h] at hm'; exact absurd hm' hu_not
          · exact Fin.ext ((hus_nd.getElem_inj_iff (hi := i₁.isLt) (hj := i₂.isLt)).mp (hvMap_inj h))
        subst hi_eq
        let v_nb := us[i₁.val]'i₁.isLt
        have hOffTriUniq : ∀ (wC : List (Fin K'.n)), wC.Nodup → (∀ z ∈ wC, z ∉ C'₂) →
            ∀ (a₁ a₂ : Fin wC.length),
              ({vMap u, vMap v_nb, wC[a₁.val]'a₁.isLt} : Finset (Fin K'.n)) =
                {vMap u, vMap v_nb, wC[a₂.val]'a₂.isLt} → a₁ = a₂ := by
          intro wC hwNd hwNot a₁ a₂ hEqS
          have hw1_not : wC[a₁.val]'a₁.isLt ∉ C'₂ := hwNot _ (List.getElem_mem a₁.isLt)
          have hm : wC[a₁.val]'a₁.isLt ∈ ({vMap u, vMap v_nb, wC[a₂.val]'a₂.isLt} : Finset (Fin K'.n)) := by
            rw [← hEqS]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd (h ▸ hvu_C2) hw1_not
          · exact absurd (h ▸ hvMap_C2 v_nb) hw1_not
          · exact Fin.ext ((hwNd.getElem_inj_iff (hi := a₁.isLt) (hj := a₂.isLt)).mp h)
        have hTetChainUniq : ∀ (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
            (tC.map zhTetFinset).Nodup →
            ∀ (b₁ b₂ : Fin tC.length),
              zhTetFinset (tC[b₁.val]'b₁.isLt) = zhTetFinset (tC[b₂.val]'b₂.isLt) → b₁ = b₂ := by
          intro tC htNd b₁ b₂ hEqS
          have hb1_m : b₁.val < (tC.map zhTetFinset).length := by rw [List.length_map]; exact b₁.isLt
          have hb2_m : b₂.val < (tC.map zhTetFinset).length := by rw [List.length_map]; exact b₂.isLt
          have hMapEq : (tC.map zhTetFinset)[b₁.val]'hb1_m = (tC.map zhTetFinset)[b₂.val]'hb2_m := by
            rw [List.getElem_map, List.getElem_map]; exact hEqS
          exact Fin.ext ((htNd.getElem_inj_iff (hi := hb1_m) (hj := hb2_m)).mp hMapEq)
        have hChainBdryProps : isInt = false ∧ (i₁.val = 0 ∨ i₁.val = us.length - 1) →
            ((tChainBdry u v_nb b).map zhTetFinset).Nodup ∧
            (wChainBdry u v_nb b).Nodup ∧
            (∀ z ∈ wChainBdry u v_nb b, z ∉ C'₂) := by
          rintro ⟨hIntF, hi0 | hiL⟩
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := not_notMem_and (decide_eq_false_iff_not.mp hIntF)
            have hi_eq0 : i₁ = ⟨0, hk_pos⟩ := Fin.ext hi0
            have hCh : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v_nb b
                (tChainBdry u v_nb b) (wChainBdry u v_nb b) := by
              simpa [v_nb, us, hi_eq0] using (hChains.2 hu_bdry).2.1 hk_pos
            exact ⟨hCh.2.2.1, hCh.2.2.2.1, fun z hz => (hCh.2.2.2.2.1 z hz).1⟩
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := not_notMem_and (decide_eq_false_iff_not.mp hIntF)
            have hL_lt : (usOf u).length - 1 < (usOf u).length := by dsimp [us] at hk_pos; omega
            have hi_eqL : i₁ = ⟨(usOf u).length - 1, hL_lt⟩ := Fin.ext hiL
            have hCh : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v_nb b
                (tChainBdry u v_nb b) (wChainBdry u v_nb b) := by
              simpa [v_nb, us, hi_eqL] using (hChains.2 hu_bdry).2.2 hL_lt
            exact ⟨hCh.2.2.1, hCh.2.2.2.1, fun z hz => (hCh.2.2.2.2.1 z hz).1⟩
        have hChainIntProps : ¬ (isInt = false ∧ (i₁.val = 0 ∨ i₁.val = us.length - 1)) →
            ((tChainInt u v_nb b).map zhTetFinset).Nodup ∧
            (wChainInt u v_nb b).Nodup ∧
            (∀ z ∈ wChainInt u v_nb b, z ∉ C'₂) := by
          intro hNotB
          have hCh : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v_nb b
              (tChainInt u v_nb b) (wChainInt u v_nb b) := by
            cases hIntB : isInt
            · have hi_ne0 : i₁.val ≠ 0 := fun h0 => hNotB ⟨hIntB, Or.inl h0⟩
              have hi_neL : i₁.val ≠ us.length - 1 := fun hL => hNotB ⟨hIntB, Or.inr hL⟩
              have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := not_notMem_and (decide_eq_false_iff_not.mp hIntB)
              exact (hChains.2 hu_bdry).1 i₁ hi_ne0 hi_neL
            · exact hChains.1 (of_decide_eq_true hIntB) v_nb (List.getElem_mem i₁.isLt)
          exact ⟨hCh.2.2.2.2.2.1, hCh.2.2.2.2.2.2.1, fun z hz => (hCh.2.2.2.2.2.2.2.1 z hz).1⟩

        have hTermEq : ∀ m : Fin 4, w₁ m • P₁ m = w₂ m • P₂ m := by
          intro m; rw [← hw_eq m]
          by_cases hwm : 0 < w₁ m
          · congr 1
            have hSm := hS_eq m hwm
            fin_cases m
            · exact hP0₁.trans hP0₂.symm
            · exact hP1₁.trans hP1₂.symm
            · by_cases hS2C : S₁ 2 ⊆ C'₂
              · obtain ⟨a₁, _, ha1_S, hP2_1, _⟩ := hP2C2₁ hS2C
                obtain ⟨a₂, _, ha2_S, hP2_2, _⟩ := hP2C2₂ (hSm ▸ hS2C)
                have ha_eq : a₁ = a₂ := hSecPairUniq vMap hvMap_inj u us hk3 hus_nd hu_not a₁ a₂
                  (ha1_S.symm.trans (hSm.trans ha2_S))
                subst ha_eq; exact hP2_1.trans hP2_2.symm
              · have hp1 := hP2Not₁ hS2C
                have hp2 := hP2Not₂ (hSm ▸ hS2C)
                by_cases hBC : isInt = false ∧ (i₁.val = 0 ∨ i₁.val = us.length - 1)
                · rw [if_pos hBC] at hp1 hp2
                  obtain ⟨a₁, ha1_S, hP2_1⟩ := hp1
                  obtain ⟨a₂, ha2_S, hP2_2⟩ := hp2
                  obtain ⟨_, hwNd, hwNot⟩ := hChainBdryProps hBC
                  have ha_eq : a₁ = a₂ := hOffTriUniq _ hwNd hwNot a₁ a₂
                    (ha1_S.symm.trans (hSm.trans ha2_S))
                  subst ha_eq; exact hP2_1.trans hP2_2.symm
                · rw [if_neg hBC] at hp1 hp2
                  obtain ⟨a₁, ha1_S, hP2_1⟩ := hp1
                  obtain ⟨a₂, ha2_S, hP2_2⟩ := hp2
                  obtain ⟨_, hwNd, hwNot⟩ := hChainIntProps hBC
                  have ha_eq : a₁ = a₂ := hOffTriUniq _ hwNd hwNot a₁ a₂
                    (ha1_S.symm.trans (hSm.trans ha2_S))
                  subst ha_eq; exact hP2_1.trans hP2_2.symm
            · by_cases hBC : isInt = false ∧ (i₁.val = 0 ∨ i₁.val = us.length - 1)
              · rw [if_pos hBC] at hP3₁ hP3₂
                obtain ⟨b₁, hb1_S, hP3_1⟩ := hP3₁
                obtain ⟨b₂, hb2_S, hP3_2⟩ := hP3₂
                obtain ⟨htNd, _, _⟩ := hChainBdryProps hBC
                have hb_eq : b₁ = b₂ := hTetChainUniq _ htNd b₁ b₂
                  (hb1_S.symm.trans (hSm.trans hb2_S))
                subst hb_eq; exact hP3_1.trans hP3_2.symm
              · rw [if_neg hBC] at hP3₁ hP3₂
                obtain ⟨b₁, hb1_S, hP3_1⟩ := hP3₁
                obtain ⟨b₂, hb2_S, hP3_2⟩ := hP3₂
                obtain ⟨htNd, _, _⟩ := hChainIntProps hBC
                have hb_eq : b₁ = b₂ := hTetChainUniq _ htNd b₁ b₂
                  (hb1_S.symm.trans (hSm.trans hb2_S))
                subst hb_eq; exact hP3_1.trans hP3_2.symm
          · have hw0 : w₁ m = 0 := le_antisymm (not_lt.mp hwm) (hw₁_nonneg m)
            rw [hw0, zero_smul, zero_smul]
        rw [hx₁_comb, hx₂_comb]
        exact Finset.sum_congr rfl (fun m _ => hTermEq m)
      · 
        have hw1_0 : w₁ 1 = 0 := le_antisymm (not_lt.mp hw1_pos) (hw₁_nonneg 1)
        have hw2_1_0 : w₂ 1 = 0 := (hw_eq 1).symm.trans hw1_0
        have hD1 : 0 < w₁ 2 ∧ S₁ 2 ⊆ C'₂ := by
          rcases hDich₁ with ⟨_, hw12, hS2C⟩ | ⟨_, hw1, _⟩
          · exact ⟨by linarith, hS2C⟩
          · exact absurd hw1 hw1_pos
        have hS2_eq : S₁ 2 = S₂ 2 := hS_eq 2 hD1.1
        obtain ⟨a₁, _, ha1_S, hP2_1, hP3_1⟩ := hP2C2₁ hD1.2
        obtain ⟨a₂, _, ha2_S, hP2_2, hP3_2⟩ := hP2C2₂ (hS2_eq ▸ hD1.2)
        have ha_eq : a₁ = a₂ := hSecPairUniq vMap hvMap_inj u us hk3 hus_nd hu_not a₁ a₂
          (ha1_S.symm.trans (hS2_eq.trans ha2_S))
        subst ha_eq
        rw [hx₁_comb, hx₂_comb, Fin.sum_univ_four, Fin.sum_univ_four]
        rw [hw1_0, hw2_1_0, zero_smul, zero_smul, hw_eq 0, hw_eq 2, hw_eq 3,
            hP0₁, hP0₂, hP2_1, hP2_2, hP3_1, hP3_2]


theorem cut2cw_cup_bijection_and_wall_ties (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (bChainOf : Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (cyc_lid : List (Fin (cut2cSdCard K')))
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let P_rim := cut2cwRimVerts2D (pFund u) us Q_u
      (fun v => mBotZ u v b) (fun w => pVertZ u w)
      (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) isInt
    let D_lid := cut2cwLidSetP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) (pFund u) vMap us Q_u
      (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) isInt
    let Ψ_cup := cut2cwCupMap (vMap u) (pFund u) D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets (pFund u) lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
      M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
    IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
    (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
      (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
      (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
        (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
      F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      ∀ v ∈ usOf u,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
          (tChainInt u v b) (wChainInt u v b)) ∧
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
          (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)) ∧
      (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0)
          ((usOf u)[(usOf u).length - 1]'hL) b (bChainOf u b)))) →
    IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) →
    IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid →
    (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (List.finRange (usOf u).length).flatMap (fun i =>
          let v := (usOf u)[i.val]'i.isLt
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) →
    (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[0]'h0))
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)).dropLast ++
        ((List.finRange ((usOf u).length - 2)).flatMap (fun i =>
          let v := (usOf u)[i.val + 1]'(by omega)
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[(usOf u).length - 1]'hL))
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)).reverse ++
        cut2cBdryArcRimSimps (vMap u) (bChainOf u b)) →
    cut2cSdWeightedIncl K' h' c₁ δ C'₂ '' surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) =
      cut2cLocalLidSet K' h' c₁ δ vMap u b →
    Set.InjOn (cut2cSdWeightedIncl K' h' c₁ δ C'₂)
      (surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b)) →
    ∀ (hLenP : P_rim.length = cyc_lid.length),
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    Set.InjOn Φ_star D_lid →
    Φ_star '' D_lid = surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) →
    (∀ d ∈ lidTris2D,
      ∃ f ∈ cut2cLidTris K' h' c₁ vMap u b, Φ_star '' (triHull2D d) ⊆ simplexCarrier (cut2cSdCard K') f) →
    (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
              β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
        β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ)) →
    Cyl_u = cut2cSlantedCupModelSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt →
    (∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
      Ψ_cup x = cut2cwTetAffEval T ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] x) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    (∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
    Set.InjOn Ψ_cup Cyl_u ∧
    Ψ_cup '' Cyl_u = cut2cLocalHalfCupSet K' h' c₁ δ vMap u b ∧
    Ψ_cup '' {x ∈ Cyl_u | x 1 = 1} = cut2cLocalLidSet K' h' c₁ δ vMap u b ∧
    (∀ x ∈ Cyl_u,
      let z := Ψ_cup x
      (∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)) ∧
      (x 1 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) ∧
      (0 < x 1 → (∃ w : Fin K'.n, w ∉ C'₂ ∧ 0 < z w) ∧
        (∀ w : Fin K'.n, w ∉ C'₂ → 0 < z w → cut2cSidePred h' c₁ b w)) ∧
      (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
        ∀ hlen : Q_u.length = us.length,
        ∃ i : Fin us.length,
          us[i.val]'i.isLt = u' ∧
          x ∈ cut2cDualWallSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt i hlen)) :=
by
  intro C'₂ us Q_u isInt P_rim D_lid Ψ_lid wallRecs Ψ_cup cupTets Cyl_u
    hExc hStarSys hFlagUniq hChains _hDisk_lid _hCyc_lid hCyc_int hCyc_bdry hLidImg hLidInj
    hLenP hLidCover hInjStar hImgStar hTriStar hPhiRim hCylEq hTetBary hWallEq hTauEq hCore

  
  have hPsiLidImg : Ψ_lid '' D_lid = cut2cLocalLidSet K' h' c₁ δ vMap u b := by
    have hComp : Ψ_lid '' D_lid =
        cut2cSdWeightedIncl K' h' c₁ δ C'₂ '' (Φ_star '' D_lid) := by
      rw [Set.image_image]
    rw [hComp, hImgStar, hLidImg]

  have hPsiLidInj : Set.InjOn Ψ_lid D_lid := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hΦ₁ : Φ_star q₁ ∈ surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) := by
      rw [← hImgStar]
      exact Set.mem_image_of_mem Φ_star hq₁
    have hΦ₂ : Φ_star q₂ ∈ surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) := by
      rw [← hImgStar]
      exact Set.mem_image_of_mem Φ_star hq₂
    exact hInjStar hq₁ hq₂ (hLidInj hΦ₁ hΦ₂ hEq)

  
  have hMk1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
    intro τ q
    simp [cut2cMkColPt, BraidClosure.mkR3]

  have hProjMk : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q := by
    intro τ q
    ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]

  have hMkProj : ∀ x : R3, cut2cMkColPt (x 1) (cut2cProj02 x) = x := by
    intro x
    ext j
    fin_cases j <;> simp [cut2cMkColPt, cut2cProj02, BraidClosure.mkR3]

  have hMk1Aff : ∀ (a b_w : ℝ) (q₁ q₂ : ℝ × ℝ), a + b_w = 1 →
      cut2cMkColPt 1 (a • q₁ + b_w • q₂) =
        a • cut2cMkColPt 1 q₁ + b_w • cut2cMkColPt 1 q₂ := by
    intro a b_w q₁ q₂ hab
    ext j
    fin_cases j <;> simp [cut2cMkColPt, BraidClosure.mkR3] <;> linarith

  have hProjLin : ∀ (a b_w : ℝ) (x y : R3),
      cut2cProj02 (a • x + b_w • y) = a • cut2cProj02 x + b_w • cut2cProj02 y := by
    intro a b_w x y
    ext <;> simp [cut2cProj02]

  have hLiftHull2D : ∀ (u₁ u₂ u₃ : ℝ × ℝ) (W : Set R3),
      cut2cMkColPt 1 u₁ ∈ W →
      cut2cMkColPt 1 u₂ ∈ W →
      cut2cMkColPt 1 u₃ ∈ W →
      ∀ q ∈ triHull2D (u₁, u₂, u₃), cut2cMkColPt 1 q ∈ convexHull ℝ W := by
    intro u₁ u₂ u₃ W hu₁ hu₂ hu₃ q hq
    have hConvPre : Convex ℝ {y : ℝ × ℝ | cut2cMkColPt 1 y ∈ convexHull ℝ W} := by
      intro y₁ hy₁ y₂ hy₂ a b_w ha hb hab
      change cut2cMkColPt 1 (a • y₁ + b_w • y₂) ∈ convexHull ℝ W
      rw [hMk1Aff a b_w y₁ y₂ hab]
      exact convex_convexHull ℝ W hy₁ hy₂ ha hb hab
    have hSub : ({u₁, u₂, u₃} : Set (ℝ × ℝ)) ⊆
        {y : ℝ × ℝ | cut2cMkColPt 1 y ∈ convexHull ℝ W} := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull ℝ W hu₁
      · exact subset_convexHull ℝ W hu₂
      · exact subset_convexHull ℝ W hu₃
    exact convexHull_min hSub hConvPre hq

  have hSlice1Hull3D : ∀ (T : Set (ℝ × ℝ)), Convex ℝ T →
      ∀ (W : Set R3),
        (∀ v ∈ W, v 1 ≤ 1 ∧ (v 1 = 1 → cut2cProj02 v ∈ T)) →
        ∀ y ∈ convexHull ℝ W, y 1 ≤ 1 ∧ (y 1 = 1 → cut2cProj02 y ∈ T) := by
    intro T hConvT W hW
    have hConvK : Convex ℝ {y : R3 | y 1 ≤ 1 ∧ (y 1 = 1 → cut2cProj02 y ∈ T)} := by
      intro y₁ hy₁ y₂ hy₂ a b_w ha hb hab
      have hc1 : (a • y₁ + b_w • y₂) 1 = a * y₁ 1 + b_w * y₂ 1 := by simp
      refine ⟨?_, ?_⟩
      · rw [hc1]
        nlinarith [hy₁.1, hy₂.1]
      · intro hsum1
        rw [hc1] at hsum1
        by_cases ha0 : a = 0
        · have hb1 : b_w = 1 := by linarith
          have hy2_1 : y₂ 1 = 1 := by rw [ha0, hb1] at hsum1; linarith
          rw [ha0, hb1, zero_smul, one_smul, zero_add]
          exact hy₂.2 hy2_1
        · by_cases hb0 : b_w = 0
          · have ha1 : a = 1 := by linarith
            have hy1_1 : y₁ 1 = 1 := by rw [ha1, hb0] at hsum1; linarith
            rw [ha1, hb0, one_smul, zero_smul, add_zero]
            exact hy₁.2 hy1_1
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb_pos : 0 < b_w := lt_of_le_of_ne hb (Ne.symm hb0)
            have hy1_1 : y₁ 1 = 1 := by nlinarith [hy₁.1, hy₂.1]
            have hy2_1 : y₂ 1 = 1 := by nlinarith [hy₁.1, hy₂.1]
            rw [hProjLin a b_w y₁ y₂]
            exact hConvT (hy₁.2 hy1_1) (hy₂.2 hy2_1) ha hb hab
    exact convexHull_min hW hConvK

  have hlenQ : Q_u.length = us.length := List.length_ofFn

  have hGetDQ : ∀ (idx : ℕ) (hidx : idx < us.length),
      Q_u.getD idx (pFund u) = Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlenQ.symm) := by
    intro idx hidx
    have hlt : idx < Q_u.length := Nat.lt_of_lt_of_eq hidx hlenQ.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl

  have hTopSlice : {x ∈ Cyl_u | x 1 = 1} = cut2cMkColPt 1 '' D_lid := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxCyl, hx1⟩
      rw [hCylEq] at hxCyl
      simp only [cut2cSlantedCupModelSet, Set.mem_iUnion] at hxCyl
      rcases hxCyl with ⟨i, hx_i⟩
      split_ifs at hx_i with hcond
      · let next : ℕ := (i.val + 1) % us.length
        have hnext : next < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        let B_pt : ℝ × ℝ := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcond.1.symm)
        let C_pt : ℝ × ℝ := Q_u[next]'(Nat.lt_of_lt_of_eq hnext hcond.1.symm)
        let c_T : ℝ × ℝ := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B_pt + (1 / 3 : ℝ) • C_pt
        let m_B1_2d : ℝ × ℝ := (((pFund u).1 + B_pt.1) / 2, mBotZ u (us[i.val]'i.isLt) b)
        let m_C1_2d : ℝ × ℝ := (((pFund u).1 + C_pt.1) / 2, mBotZ u (us[next]'hnext) b)
        have hSecB : (pFund u, m_B1_2d, c_T) ∈
            cut2cwLidSectorsP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt := by
          unfold cut2cwLidSectorsP0
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          rw [if_pos hcond.2]
          dsimp only
          rw [hGetDQ i.val i.isLt, hGetDQ next hnext]
          simp [B_pt, C_pt, c_T, m_B1_2d, next]
        have hSecC : (pFund u, c_T, m_C1_2d) ∈
            cut2cwLidSectorsP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt := by
          unfold cut2cwLidSectorsP0
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          rw [if_pos hcond.2]
          dsimp only
          rw [hGetDQ i.val i.isLt, hGetDQ next hnext]
          simp [B_pt, C_pt, c_T, m_C1_2d, next]
        have hGen0 : ∀ q₀ : ℝ × ℝ, ∀ T : Set (ℝ × ℝ),
            (cut2cMkColPt 0 q₀) 1 ≤ 1 ∧ ((cut2cMkColPt 0 q₀) 1 = 1 → cut2cProj02 (cut2cMkColPt 0 q₀) ∈ T) := by
          intro q₀ T
          rw [hMk1]
          exact ⟨by norm_num, fun h01 => absurd h01 (by norm_num)⟩
        have hGen1 : ∀ q₁ : ℝ × ℝ, ∀ T : Set (ℝ × ℝ), q₁ ∈ T →
            (cut2cMkColPt 1 q₁) 1 ≤ 1 ∧ ((cut2cMkColPt 1 q₁) 1 = 1 → cut2cProj02 (cut2cMkColPt 1 q₁) ∈ T) := by
          intro q₁ T hq₁
          rw [hMk1, hProjMk]
          exact ⟨le_rfl, fun _ => hq₁⟩
        have hVert4 : ∀ {a₁ a₂ a₃ a₄ : R3} {T : Set (ℝ × ℝ)},
            (a₁ 1 ≤ 1 ∧ (a₁ 1 = 1 → cut2cProj02 a₁ ∈ T)) →
            (a₂ 1 ≤ 1 ∧ (a₂ 1 = 1 → cut2cProj02 a₂ ∈ T)) →
            (a₃ 1 ≤ 1 ∧ (a₃ 1 = 1 → cut2cProj02 a₃ ∈ T)) →
            (a₄ 1 ≤ 1 ∧ (a₄ 1 = 1 → cut2cProj02 a₄ ∈ T)) →
            ∀ v ∈ ({a₁, a₂, a₃, a₄} : Set R3), v 1 ≤ 1 ∧ (v 1 = 1 → cut2cProj02 v ∈ T) := by
          intro a₁ a₂ a₃ a₄ T h1 h2 h3 h4 v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact h1
          · exact h2
          · exact h3
          · exact h4
        let TB : Set (ℝ × ℝ) := triHull2D (pFund u, m_B1_2d, c_T)
        let TC : Set (ℝ × ℝ) := triHull2D (pFund u, c_T, m_C1_2d)
        have hp_TB : pFund u ∈ TB := subset_convexHull ℝ _ (by simp)
        have hmB_TB : m_B1_2d ∈ TB := subset_convexHull ℝ _ (by simp)
        have hc_TB : c_T ∈ TB := subset_convexHull ℝ _ (by simp)
        have hp_TC : pFund u ∈ TC := subset_convexHull ℝ _ (by simp)
        have hc_TC : c_T ∈ TC := subset_convexHull ℝ _ (by simp)
        have hmC_TC : m_C1_2d ∈ TC := subset_convexHull ℝ _ (by simp)
        have hProjIn : cut2cProj02 x ∈ D_lid := by
          rcases hx_i with ((((h1 | h2) | h3) | h4) | h5) | h6
          · exact ⟨(pFund u, m_B1_2d, c_T), hSecB,
              (hSlice1Hull3D TB (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen1 _ _ hp_TB) (hGen1 _ _ hmB_TB) (hGen1 _ _ hc_TB)) x h1).2 hx1⟩
          · exact ⟨(pFund u, m_B1_2d, c_T), hSecB,
              (hSlice1Hull3D TB (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen0 _ _) (hGen1 _ _ hc_TB) (hGen1 _ _ hmB_TB)) x h2).2 hx1⟩
          · exact ⟨(pFund u, m_B1_2d, c_T), hSecB,
              (hSlice1Hull3D TB (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen0 _ _) (hGen0 _ _) (hGen1 _ _ hc_TB)) x h3).2 hx1⟩
          · exact ⟨(pFund u, c_T, m_C1_2d), hSecC,
              (hSlice1Hull3D TC (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen1 _ _ hp_TC) (hGen1 _ _ hc_TC) (hGen1 _ _ hmC_TC)) x h4).2 hx1⟩
          · exact ⟨(pFund u, c_T, m_C1_2d), hSecC,
              (hSlice1Hull3D TC (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen0 _ _) (hGen1 _ _ hc_TC) (hGen1 _ _ hmC_TC)) x h5).2 hx1⟩
          · exact ⟨(pFund u, c_T, m_C1_2d), hSecC,
              (hSlice1Hull3D TC (convex_convexHull ℝ _) _
                (hVert4 (hGen0 _ _) (hGen0 _ _) (hGen0 _ _) (hGen1 _ _ hc_TC)) x h6).2 hx1⟩
        exact ⟨cut2cProj02 x, hProjIn, by rw [← hx1]; exact hMkProj x⟩
      · exact False.elim hx_i
    · rintro x ⟨q, hq, rfl⟩
      refine ⟨?_, hMk1 1 q⟩
      rw [hCylEq]
      rcases hq with ⟨S, hS_mem, hq_S⟩
      unfold cut2cwLidSectorsP0 at hS_mem
      rcases List.mem_flatMap.mp hS_mem with ⟨i, _, hS_i⟩
      split_ifs at hS_i with hact
      · dsimp only at hS_i
        rw [hGetDQ i.val i.isLt,
            hGetDQ ((i.val + 1) % us.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))] at hS_i
        simp only [cut2cSlantedCupModelSet, Set.mem_iUnion]
        refine ⟨i, ?_⟩
        rw [dif_pos ⟨hlenQ, hact⟩]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_i
        rcases hS_i with rfl | rfl
        · left; left; left; left; left
          exact hLiftHull2D _ _ _ _ (by simp) (by simp) (by simp) q hq_S
        · left; left; right
          exact hLiftHull2D _ _ _ _ (by simp) (by simp) (by simp) q hq_S
      · simp at hS_i

  
  have hCupImgLid : Ψ_cup '' {x ∈ Cyl_u | x 1 = 1} = cut2cLocalLidSet K' h' c₁ δ vMap u b := by
    have hEvalTop : ∀ q ∈ D_lid, Ψ_cup (cut2cMkColPt 1 q) = Ψ_lid q := by
      intro q hq
      have hx_cone : cut2cMkColPt 1 q ∈ cut2cwLidConeSet (pFund u) D_lid := by
        simp only [cut2cwLidConeSet, Set.mem_setOf_eq, Set.mem_Icc, hMk1, hProjMk]
        refine ⟨⟨zero_le_one, le_rfl⟩, Or.inr ⟨zero_lt_one, ?_⟩⟩
        rw [inv_one, one_smul, add_sub_cancel]
        exact hq
      change cut2cwCupMap (vMap u) (pFund u) D_lid Ψ_lid wallRecs (cut2cMkColPt 1 q) = Ψ_lid q
      rw [cut2cwCupMap, if_pos hx_cone, cut2cwLidEval, if_neg (by rw [hMk1]; norm_num)]
      rw [hMk1, hProjMk, sub_self, zero_smul, zero_add, one_smul, inv_one, one_smul, add_sub_cancel]
    rw [hTopSlice, Set.image_image, ← hPsiLidImg]
    exact Set.image_congr hEvalTop

  
  have hTetDet : ∀ T ∈ cupTets, 0 < tetDet T := fun T hT => (hTetBary T hT).1
  have hChains3 :
      (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
        ∀ v ∈ usOf u,
          IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt u v b) (wChainInt u v b)) ∧
      ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
          IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
            (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
        (∀ h0 : 0 < (usOf u).length,
          IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
            (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
        (∀ hL : (usOf u).length - 1 < (usOf u).length,
          IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
            (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
            (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b))) :=
    ⟨hChains.1, fun hb => ⟨(hChains.2 hb).1, (hChains.2 hb).2.1, (hChains.2 hb).2.2.1⟩⟩

  have hCupImgHalf : Ψ_cup '' Cyl_u = cut2cLocalHalfCupSet K' h' c₁ δ vMap u b :=
    cut2cw_half_cup_image_and_preimage W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry u b lidTris2D Ψ_lid
      hExc hStarSys hChains3 hLidCover hPsiLidImg hCylEq hTetDet hWallEq hCore

  have hLidRimTie :=
    cut2cw_lid_rim_tie_preimage W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry bChainOf u b cyc_lid lidTris2D Φ_star
      hExc hStarSys hChains hCyc_int hCyc_bdry hLenP hLidCover hInjStar hTriStar hPhiRim

  have hConeTies :=
    cut2cw_wall_record_and_cone_ties W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry u b lidTris2D Ψ_lid
      hExc hStarSys hChains3 hLidCover hPsiLidImg hTetDet hWallEq

  have hCupInj : Set.InjOn Ψ_cup Cyl_u :=
    cut2cw_tau_rho_sep_and_cup_inj W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry u b lidTris2D Ψ_lid
      hExc hStarSys hFlagUniq hChains3 hLidCover hPsiLidImg hPsiLidInj hCylEq
      hTetDet hWallEq hTauEq hCore

  
  obtain ⟨_, _, _, _, _, hδ_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hActiveTet, _⟩ := hExc

  refine ⟨hCupInj, hCupImgHalf, hCupImgLid, ?_⟩
  intro x hx
  let z := Ψ_cup x
  have hz_mem : z ∈ cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
    rw [← hCupImgHalf]
    exact Set.mem_image_of_mem Ψ_cup hx
  rcases hz_mem with ⟨t, ht_mem, hvu_t, hSide_t, hz_carr, _hz_slab, h12a⟩
  have hvu_C2 : vMap u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have ht_ne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvu_C2⟩⟩
  have h3δ : ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁| := (hActiveTet t ht_mem ht_ne).2.2.1
  have h12b : x 1 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0 := by
    rw [← hTauEq x hx]
    unfold cut2cwTauExt
    constructor
    · intro hsum0 w hw_not
      have hnonneg : ∀ y ∈ Finset.univ \ C'₂, 0 ≤ z y * (|h' y - c₁| / δ) := by
        intro y _
        exact mul_nonneg (hz_carr.1 y) (div_nonneg (abs_nonneg _) (le_of_lt hδ_pos))
      have hw_term0 : z w * (|h' w - c₁| / δ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 w
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩)
      by_cases hw_tet : w ∈ zhTetFinset t
      · have hw_diff : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hw_tet, hw_not⟩
        have h_abs_pos : 0 < |h' w - c₁| := by linarith [h3δ w hw_diff]
        have h_div_ne : |h' w - c₁| / δ ≠ 0 := ne_of_gt (div_pos h_abs_pos hδ_pos)
        exact (mul_eq_zero.mp hw_term0).resolve_right h_div_ne
      · exact hz_carr.2.2 w hw_tet
    · intro hAll0
      refine Finset.sum_eq_zero (fun w hw => ?_)
      change z w * (|h' w - c₁| / δ) = 0
      rw [hAll0 w (Finset.mem_sdiff.mp hw).2, zero_mul]
  have h12c : 0 < x 1 →
      (∃ w : Fin K'.n, w ∉ C'₂ ∧ 0 < z w) ∧
      (∀ w : Fin K'.n, w ∉ C'₂ → 0 < z w → cut2cSidePred h' c₁ b w) := by
    intro hx1_pos
    refine ⟨?_, ?_⟩
    · by_contra hNoPos
      have hAll0 : ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0 := by
        intro w hw_not
        have hle : z w ≤ 0 := le_of_not_gt (fun hpos => hNoPos ⟨w, hw_not, hpos⟩)
        exact le_antisymm hle (hz_carr.1 w)
      linarith [h12b.mpr hAll0]
    · intro w hw_not hzw_pos
      have hw_tet : w ∈ zhTetFinset t := by
        by_contra hw_not_tet
        linarith [hz_carr.2.2 w hw_not_tet]
      exact hSide_t w (Finset.mem_sdiff.mpr ⟨hw_tet, hw_not⟩)
  have h12d : ∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
      ∀ hlen : Q_u.length = us.length,
      ∃ i : Fin us.length,
        us[i.val]'i.isLt = u' ∧
        x ∈ cut2cDualWallSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt i hlen := by
    intro u' hu' hz_eq hlen
    rcases hConeTies x hx u' hu' hz_eq hlen with ⟨hx_eq, hq_in, hLidEq⟩ | hWall
    · obtain ⟨i, hi_u, hi_mem⟩ := hLidRimTie (cut2cProj02 x) hq_in u' hu' hLidEq hlen
      rw [← hx_eq] at hi_mem
      exact ⟨i, hi_u, hi_mem⟩
    · exact hWall
  exact ⟨h12a, h12b, h12c, h12d⟩


theorem cut2c_slanted_cup_cone_bijection : CombDisk2SquareParamProp →
    ∀ (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n)
      (usOf : Fin N₂ → List (Fin N₂))
      (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
      (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
      (pVertZ : Fin N₂ → Fin K'.n → ℝ)
      (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
      (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
      (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
      (bChainOf : Fin N₂ → Bool → List (Fin K'.n)),
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
        K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
        M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
      IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
        pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
      (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
        (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
        (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
          (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
      ∀ (u : Fin N₂) (b : Bool),
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ usOf u,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
              (tChainInt u v b) (wChainInt u v b)) ∧
         ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
              (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
          (∀ h0 : 0 < (usOf u).length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
              (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
          (∀ hL : (usOf u).length - 1 < (usOf u).length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
              (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
              (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)) ∧
          (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
            IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0)
              ((usOf u)[(usOf u).length - 1]'hL) b (bChainOf u b)))) →
        (∃ cyc_lid : List (Fin (cut2cSdCard K')),
          IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) ∧
          IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid ∧
          (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
            (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
              (List.finRange (usOf u).length).flatMap (fun i =>
                let v := (usOf u)[i.val]'i.isLt
                (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ∧
          (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
            (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
            (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
              (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[0]'h0))
                (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)).dropLast ++
              ((List.finRange ((usOf u).length - 2)).flatMap (fun i =>
                let v := (usOf u)[i.val + 1]'(by omega)
                (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
              (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[(usOf u).length - 1]'hL))
                (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
                (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)).reverse ++
              cut2cBdryArcRimSimps (vMap u) (bChainOf u b)) ∧
          cut2cSdWeightedIncl K' h' c₁ δ C'₂ '' surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) =
            cut2cLocalLidSet K' h' c₁ δ vMap u b ∧
          Set.InjOn (cut2cSdWeightedIncl K' h' c₁ δ C'₂)
            (surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b))) →
        let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
          cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
        ∃ (Ψ_cup : R3 → (Fin K'.n → ℝ)) (cupTets : List Tet3),
          IsCut2CCupWitness K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ cyc₂_m cyc₂_p vMap pFund
            (usOf u) Q_u (fun v => mBotZ u v b)
            (fun v => tChainInt u v b) (fun v => wChainInt u v b)
            (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
            u b Ψ_cup cupTets :=
by
  intro hCombDiskParam W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ T'_minus T'_plus
    T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext
    N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
    tChainInt wChainInt tChainBdry wChainBdry bChainOf C'₂
    hExc hStarSys hFlagUniq u b hChains hLid Q_u
  obtain ⟨cyc_lid, hDisk_lid, hCyc_lid, hCyc_int, hCyc_bdry, hLidImg, hLidInj⟩ := hLid

  let N_sd := cut2cSdCard K'
  let tris_lid := cut2cLidTris K' h' c₁ vMap u b
  let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
  let P_rim := cut2cwRimVerts2D (pFund u) (usOf u) Q_u
    (fun v => mBotZ u v b) (fun w => pVertZ u w)
    (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) isInt
  let D_lid := cut2cwLidSetP0 (pFund u) (usOf u) Q_u (fun v => mBotZ u v b) isInt
  let q_ctr := qCtrOf u b
  let M := P_rim.length
  let ρ := cut2cwStarGauge q_ctr P_rim
  let rimTri : Fin M → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
    (q_ctr, P_rim[r.val]'r.isLt, P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))

  
  obtain ⟨sqTris, Φ, θ, hSqTris, hContΦ, hInjΦ, hImgΦ, hTriΦ, hBdryΦ,
    hContθ, hθ0, hθ1, hθIcc, hPerimΦ⟩ :=
    hCombDiskParam N_sd tris_lid cyc_lid hDisk_lid hCyc_lid

  obtain ⟨hStrictθ, hLoopSeg, M_sub, tCut, hMsub4, htCut0, htCutLast, hStrictCut,
    hQtrHits, hRimHits_cyc, hSubProps, hBetaLookup⟩ :=
    fc1ls_perim_strict_mono_and_cuts N_sd cyc_lid sqTris Φ θ hCyc_lid.1 hCyc_lid.2.1
      hSqTris hInjΦ hContθ hθ0 hθ1 hθIcc hPerimΦ

  obtain ⟨hLenP, hM3, hDet_rim, hGauge_rim, hDLid_union, hInter_rim⟩ :=
    cut2cw_slanted_lid_fan_and_star_param W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry bChainOf u b cyc_lid
      hExc hStarSys hChains hDisk_lid hCyc_lid hCyc_int hCyc_bdry

  have hM3' : 3 ≤ M := hM3

  have hLen_cast : (cyc_lid.length : ℝ) = (M : ℝ) := by
    dsimp only [M]
    exact_mod_cast hLenP.symm

  have hRimHits : ∀ r : Fin M, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧ θ (tCut a) = (r.val : ℝ) / (M : ℝ) ∧
      θ (tCut b) = ((r.val : ℝ) + 1) / (M : ℝ) := by
    intro r
    obtain ⟨a, b, hab, ha, hb⟩ := hRimHits_cyc ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenP⟩
    rw [hLen_cast] at ha hb
    exact ⟨a, b, hab, ha, hb⟩

  have hSubQtrRim : ∀ m : Fin M_sub,
      (∃ s : Fin 4, (s.val : ℝ) / 4 ≤ tCut m.castSucc ∧ tCut m.succ ≤ ((s.val : ℝ) + 1) / 4) ∧
      (∃ r : Fin M,
        (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧
        θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ)) := by
    intro m
    obtain ⟨hQtr_m, _hSeg_m, ⟨r_c, hlo, hhi⟩⟩ := hSubProps m
    rw [hLen_cast] at hlo hhi
    exact ⟨hQtr_m, ⟨⟨r_c.val, Nat.lt_of_lt_of_eq r_c.isLt hLenP.symm⟩, hlo, hhi⟩⟩

  
  have hTriBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) :=
        {z | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          z = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
          y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hc hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hc hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hc hβ₂),
          by linear_combination a * hα + c * hβ + hac, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      have hH_conv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw_mem : w ∈ triHull2D (A, B, C) :=
          hH_conv hB hC (div_nonneg hα₁ (le_of_lt h12_pos))
            (div_nonneg hα₂ (le_of_lt h12_pos)) (by field_simp)
        have hEq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp only [w]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEq]
        exact hH_conv hA hw_mem hα₀ (le_of_lt h12_pos) (by linarith)

  have hBaryUniq : ∀ {A B C : ℝ × ℝ} {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
      det2D (B - A) (C - A) ≠ 0 →
      α₀ + α₁ + α₂ = 1 →
      β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C α₀ α₁ α₂ β₀ β₁ β₂ hdet hα hβ hEq
    have h1 : α₀ * A.1 + α₁ * B.1 + α₂ * C.1 = β₀ * A.1 + β₁ * B.1 + β₂ * C.1 := by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
    have h2 : α₀ * A.2 + α₁ * B.2 + α₂ * C.2 = β₀ * A.2 + β₁ * B.2 + β₂ * C.2 := by
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
    have hd1 : (α₁ - β₁) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
          ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hd2 : (α₂ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]
      linear_combination
        -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
          ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα₁ : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hdet)
    have hα₂ : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hdet)
    exact ⟨by linarith, hα₁, hα₂⟩

  
  let Z : Fin M_sub → ℝ × ℝ := fun m => sqPerimParam 1 (8 * tCut m.castSucc)
  let W : Fin M_sub → ℝ × ℝ := fun m => cut2cwPolyLoop2D P_rim (θ (tCut m.castSucc))
  let T_sq : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
    ((0, 0), Z m, Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
  let T_dom : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
    (q_ctr, W m, W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)

  have htCut_Icc : ∀ i : Fin (M_sub + 1), tCut i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [← htCut0]; exact hStrictCut.monotone (Fin.zero_le i)
    · rw [← htCutLast]; exact hStrictCut.monotone (Fin.le_last i)

  have hStrict_θCut : StrictMono (fun i : Fin (M_sub + 1) => θ (tCut i)) := by
    intro i j hij
    exact hStrictθ (htCut_Icc i) (htCut_Icc j) (hStrictCut hij)

  have hGetEq : ∀ {i j : ℕ} (hi : i < P_rim.length) (hj : j < P_rim.length),
      i = j → P_rim[i]'hi = P_rim[j]'hj := by
    rintro i j hi hj rfl
    rfl

  have hPolyEvalAt : ∀ (u_t : ℝ) (k₀ : ℕ) (hk₀ : k₀ < M) (α₀ : ℝ),
      min (M - 1) (Int.floor ((M : ℝ) * (u_t - (Int.floor u_t : ℝ)))).toNat = k₀ →
      (M : ℝ) * (u_t - (Int.floor u_t : ℝ)) - (k₀ : ℝ) = α₀ →
      cut2cwPolyLoop2D P_rim u_t =
        (1 - α₀) • (P_rim[k₀]'hk₀) +
        α₀ • (P_rim[(k₀ + 1) % M]'(Nat.mod_lt _ (by omega))) := by
    intro u_t k₀ hk₀ α₀ hk_eq hα_eq
    have hM_ne0 : P_rim.length ≠ 0 := by change M ≠ 0; omega
    simp only [cut2cwPolyLoop2D, hM_ne0, ↓reduceDIte]
    have hk_eq' :
        min (P_rim.length - 1) (Int.floor ((P_rim.length : ℝ) * (u_t - (Int.floor u_t : ℝ)))).toNat =
          k₀ := hk_eq
    have h1 := hGetEq (by omega) hk₀ hk_eq'
    have h2 := hGetEq (Nat.mod_lt _ (Nat.pos_of_ne_zero hM_ne0)) (Nat.mod_lt _ (by omega))
      (congrArg (fun x => (x + 1) % P_rim.length) hk_eq')
    rw [h1, h2]
    have hα' :
        (P_rim.length : ℝ) * (u_t - (Int.floor u_t : ℝ)) -
          ((min (P_rim.length - 1)
            (Int.floor ((P_rim.length : ℝ) * (u_t - (Int.floor u_t : ℝ)))).toNat : ℕ) : ℝ) = α₀ := by
      change (M : ℝ) * (u_t - (Int.floor u_t : ℝ)) -
        ((min (M - 1) (Int.floor ((M : ℝ) * (u_t - (Int.floor u_t : ℝ)))).toNat : ℕ) : ℝ) = α₀
      rw [hk_eq]
      exact hα_eq
    rw [hα']

  have hPoly2DSeg : ∀ r : Fin M, ∀ u_t ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)),
      let γ : ℝ := (M : ℝ) * u_t - (r.val : ℝ)
      cut2cwPolyLoop2D P_rim u_t =
        (1 - γ) • (P_rim[r.val]'r.isLt) +
        γ • (P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
    intro r u_t hu γ
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hu0 : 0 ≤ u_t := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)) hu.1
    have hr1_le_M : ((r.val : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast r.isLt
    rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
    · have hu_lt1 : u_t < 1 := lt_of_lt_of_le hu_lt ((div_le_one hM_pos).mpr hr1_le_M)
      have hfl_u : Int.floor u_t = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; exact hu0, by norm_num; exact hu_lt1⟩
      have hs_lo : (r.val : ℝ) ≤ (M : ℝ) * (u_t - (Int.floor u_t : ℝ)) := by
        rw [hfl_u, Int.cast_zero, sub_zero]
        have hmul := mul_le_mul_of_nonneg_left hu.1 (le_of_lt hM_pos)
        have hdiv : (M : ℝ) * ((r.val : ℝ) / (M : ℝ)) = (r.val : ℝ) := mul_div_cancel₀ _ hM_ne
        linarith
      have hs_hi : (M : ℝ) * (u_t - (Int.floor u_t : ℝ)) < (r.val : ℝ) + 1 := by
        rw [hfl_u, Int.cast_zero, sub_zero]
        have hmul := mul_lt_mul_of_pos_left hu_lt hM_pos
        have hdiv : (M : ℝ) * (((r.val : ℝ) + 1) / (M : ℝ)) = (r.val : ℝ) + 1 :=
          mul_div_cancel₀ _ hM_ne
        linarith
      have hfl_s : Int.floor ((M : ℝ) * (u_t - (Int.floor u_t : ℝ))) = (r.val : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using hs_lo, by simpa using hs_hi⟩
      have hk_eq : min (M - 1) (Int.floor ((M : ℝ) * (u_t - (Int.floor u_t : ℝ)))).toNat = r.val := by
        rw [hfl_s, Int.toNat_natCast]
        exact min_eq_right (by omega)
      exact hPolyEvalAt u_t r.val r.isLt γ hk_eq (by rw [hfl_u, Int.cast_zero, sub_zero])
    · have hγ1 : γ = 1 := by dsimp only [γ]; field_simp; ring
      rw [hγ1, sub_self, zero_smul, zero_add, one_smul]
      by_cases hr1 : r.val + 1 < M
      · have hu_lt1 : ((r.val : ℝ) + 1) / (M : ℝ) < 1 := by
          rw [div_lt_one hM_pos]; exact_mod_cast hr1
        have hfl_u : Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; exact hu0, by norm_num; exact hu_lt1⟩
        have hs_eq : (M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
            (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)) = ((r.val + 1 : ℕ) : ℝ) := by
          rw [hfl_u, Int.cast_zero, sub_zero]; push_cast; field_simp
        have hk_eq : min (M - 1)
            (Int.floor ((M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
              (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)))).toNat = r.val + 1 := by
          rw [hs_eq, Int.floor_natCast, Int.toNat_natCast]
          exact min_eq_right (by omega)
        have hmod_eq : (r.val + 1) % M = r.val + 1 := Nat.mod_eq_of_lt hr1
        rw [hPolyEvalAt _ (r.val + 1) hr1 0 hk_eq (by rw [hs_eq, sub_self])]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact hGetEq hr1 _ hmod_eq.symm
      · have hr1_eq : r.val + 1 = M := by omega
        have hu_eq1 : ((r.val : ℝ) + 1) / (M : ℝ) = 1 := by
          have : (r.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hr1_eq
          rw [this, div_self hM_ne]
        have hmod_eq : (r.val + 1) % M = 0 := by rw [hr1_eq, Nat.mod_self]
        rw [hu_eq1, hPolyEvalAt 1 0 (by omega) 0 (by simp) (by simp)]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact hGetEq (by omega) _ hmod_eq.symm

  have hPoly01 : cut2cwPolyLoop2D P_rim 0 = cut2cwPolyLoop2D P_rim 1 := by
    have hM_pos_nat : 0 < M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have h0 := hPoly2DSeg ⟨0, hM_pos_nat⟩ 0 ⟨by simp, by positivity⟩
    dsimp only at h0
    have h0' : cut2cwPolyLoop2D P_rim 0 = P_rim[0]'hM_pos_nat := by rw [h0]; simp
    have hlast : M - 1 < M := by omega
    have h1_mem : (1 : ℝ) ∈ Set.Icc (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ((((M - 1 : ℕ) : ℝ) + 1) / (M : ℝ)) := by
      have hnum : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (show (M - 1) + 1 = M by omega)
      refine ⟨?_, ?_⟩
      · rw [div_le_one hM_pos]; linarith
      · rw [hnum, div_self hM_ne]
    have h1 := hPoly2DSeg ⟨M - 1, hlast⟩ 1 h1_mem
    dsimp only at h1
    have hγ1 : (M : ℝ) * 1 - ((M - 1 : ℕ) : ℝ) = 1 := by
      have hnum : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (show (M - 1) + 1 = M by omega)
      linarith
    have hmod : (M - 1 + 1) % M = 0 := by rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    rw [h0', h1, hγ1, sub_self, zero_smul, zero_add, one_smul]
    exact hGetEq _ _ hmod.symm

  have hSqSeg : ∀ s : Fin 4, ∀ t ∈ Set.Icc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4),
      let σ : ℝ := 4 * t - (s.val : ℝ)
      sqPerimParam 1 (8 * t) =
        (1 - σ) • stdCorner2 s + σ • stdCorner2 ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro s t ht σ
    have h1_not_le : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv8 : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    fin_cases s
    · have ht' : 0 ≤ t ∧ t ≤ 1 / 4 := by simpa [Set.mem_Icc] using ht
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t := by dsimp [σ]; norm_num
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · dsimp [stdCorner2]; (ext <;> simp); ring
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl4 : Int.floor ((8 * (1 / 4 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (1 / 4 : ℝ)) / (8 * 1) = 1 / 4 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl4]; dsimp [stdCorner2]; norm_num
    · have ht' : (1 : ℝ) / 4 ≤ t ∧ t ≤ 1 / 2 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by simpa using h1, by norm_num at h2 ⊢; exact h2⟩
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t - 1 := by dsimp [σ]; norm_num
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · dsimp [stdCorner2]; (ext <;> simp); ring
        · exfalso; linarith
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl2 : Int.floor ((8 * (1 / 2 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (1 / 2 : ℝ)) / (8 * 1) = 1 / 2 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl2]; dsimp [stdCorner2]; norm_num
    · have ht' : (1 : ℝ) / 2 ≤ t ∧ t ≤ 3 / 4 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hσ_eq : σ = 4 * t - 2 := rfl
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · exfalso; linarith
        · dsimp [stdCorner2]; ext <;> simp <;> ring
        · exfalso; linarith
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl3 : Int.floor ((8 * (3 / 4 : ℝ)) / (8 * 1)) = 0 := by
          rw [show (8 * (3 / 4 : ℝ)) / (8 * 1) = 3 / 4 by ring, Int.floor_eq_iff]; norm_num
        rw [hfl3]; dsimp [stdCorner2]; norm_num
    · have ht' : (3 : ℝ) / 4 ≤ t ∧ t ≤ 1 := by
        rcases ht with ⟨h1, h2⟩
        exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
      have hσ_eq : σ = 4 * t - 3 := rfl
      rw [hσ_eq]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · have hfl : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        simp only [sqPerimParam, h1_not_le, ↓reduceIte, hdiv8, hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs with h1 h2 h3
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · dsimp [stdCorner2]; ext <;> simp <;> ring
      · simp only [sqPerimParam, h1_not_le, ↓reduceIte]
        have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * 1)) = 1 := by
          rw [show (8 * (1 : ℝ)) / (8 * 1) = 1 by ring, Int.floor_one]
        rw [hfl1]; dsimp [stdCorner2]; norm_num

  have hSq08 : sqPerimParam 1 (8 * 0) = sqPerimParam 1 (8 * 1) := by
    have h0 := hSqSeg 0 0 ⟨by norm_num, by norm_num⟩
    have h1 := hSqSeg 3 1 ⟨by norm_num, by norm_num⟩
    dsimp only at h0 h1
    rw [h0, h1]; dsimp [stdCorner2]; norm_num

  have hZW_succ : ∀ m : Fin M_sub,
      Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        sqPerimParam 1 (8 * tCut m.succ) ∧
      W ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ =
        cut2cwPolyLoop2D P_rim (θ (tCut m.succ)) := by
    intro m
    let nxt : Fin M_sub := ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    change sqPerimParam 1 (8 * tCut nxt.castSucc) = sqPerimParam 1 (8 * tCut m.succ) ∧
      cut2cwPolyLoop2D P_rim (θ (tCut nxt.castSucc)) = cut2cwPolyLoop2D P_rim (θ (tCut m.succ))
    by_cases hm : m.val + 1 < M_sub
    · have hcast : nxt.castSucc = m.succ := by
        ext; dsimp [nxt]; exact Nat.mod_eq_of_lt hm
      rw [hcast]; exact ⟨rfl, rfl⟩
    · have hm_eq : m.val + 1 = M_sub := by omega
      have hcast0 : nxt.castSucc = 0 := by
        ext; dsimp [nxt]; rw [hm_eq, Nat.mod_self]
      have hsuccLast : m.succ = Fin.last M_sub := by ext; exact hm_eq
      rw [hcast0, hsuccLast, htCut0, htCutLast, hθ0, hθ1]
      exact ⟨hSq08, hPoly01⟩

  
  let Q_sq : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun s =>
    ((0, 0), stdCorner2 s, stdCorner2 ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)

  have hSqBaseDet : ∀ s : Fin 4, 0 < det2D ((Q_sq s).2.1 - (0, 0)) ((Q_sq s).2.2 - (0, 0)) := by
    intro s; fin_cases s <;> norm_num [Q_sq, stdCorner2, det2D]

  have hSqBaseGauge : ∀ s : Fin 4, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₀ • ((0 : ℝ), (0 : ℝ)) + α₁ • (Q_sq s).2.1 + α₂ • (Q_sq s).2.2).1|)
          (|(α₀ • ((0 : ℝ), (0 : ℝ)) + α₁ • (Q_sq s).2.1 + α₂ • (Q_sq s).2.2).2|) = α₁ + α₂ := by
    intro s α₀ α₁ α₂ _ hα₁ hα₂ _
    have hsum : 0 ≤ α₁ + α₂ := by linarith
    fin_cases s
    · change max |α₀ * 0 + α₁ * 1 + α₂ * 1| |α₀ * 0 + α₁ * (-1) + α₂ * 1| = α₁ + α₂
      have h1 : |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * 1 + α₂ * 1 = α₁ + α₂ by ring, abs_of_nonneg hsum]
      have h2 : |α₀ * 0 + α₁ * (-1) + α₂ * 1| ≤ α₁ + α₂ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1]; exact max_eq_left h2
    · change max |α₀ * 0 + α₁ * 1 + α₂ * (-1)| |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂
      have h2 : |α₀ * 0 + α₁ * 1 + α₂ * 1| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * 1 + α₂ * 1 = α₁ + α₂ by ring, abs_of_nonneg hsum]
      have h1 : |α₀ * 0 + α₁ * 1 + α₂ * (-1)| ≤ α₁ + α₂ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h2]; exact max_eq_right h1
    · change max |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| |α₀ * 0 + α₁ * 1 + α₂ * (-1)| = α₁ + α₂
      have h1 : |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * (-1) + α₂ * (-1) = -(α₁ + α₂) by ring, abs_neg, abs_of_nonneg hsum]
      have h2 : |α₀ * 0 + α₁ * 1 + α₂ * (-1)| ≤ α₁ + α₂ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1]; exact max_eq_left h2
    · change max |α₀ * 0 + α₁ * (-1) + α₂ * 1| |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂
      have h2 : |α₀ * 0 + α₁ * (-1) + α₂ * (-1)| = α₁ + α₂ := by
        rw [show α₀ * 0 + α₁ * (-1) + α₂ * (-1) = -(α₁ + α₂) by ring, abs_neg, abs_of_nonneg hsum]
      have h1 : |α₀ * 0 + α₁ * (-1) + α₂ * 1| ≤ α₁ + α₂ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h2]; exact max_eq_right h1

  have hWedge0 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 0) ↔ p.1 ≤ 1 ∧ |p.2| ≤ p.1 := by
    intro p; rw [hTriBary]; dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hlo, hhi⟩
      refine ⟨1 - p.1, (p.1 - p.2) / 2, (p.1 + p.2) / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge1 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 1) ↔ p.2 ≤ 1 ∧ |p.1| ≤ p.2 := by
    intro p; rw [hTriBary]; dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp2, hp1⟩
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      refine ⟨1 - p.2, (p.2 + p.1) / 2, (p.2 - p.1) / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge2 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 2) ↔ -1 ≤ p.1 ∧ |p.2| ≤ -p.1 := by
    intro p; rw [hTriBary]; dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp2 with ⟨hlo, hhi⟩
      refine ⟨1 + p.1, (-p.1 + p.2) / 2, (-p.1 - p.2) / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hWedge3 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 3) ↔ -1 ≤ p.2 ∧ |p.1| ≤ -p.2 := by
    intro p; rw [hTriBary]; dsimp [Q_sq, stdCorner2]
    constructor
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hp2, hp1⟩
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      refine ⟨1 + p.2, (-p.2 - p.1) / 2, (-p.2 + p.1) / 2, by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp <;> ring

  have hSqBaseCover : closedSquare2 1 = ⋃ s : Fin 4, triHull2D (Q_sq s) := by
    ext p
    simp only [closedSquare2, Set.mem_ofPred, Set.mem_iUnion]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      rcases le_total |p.2| |p.1| with h21 | h12
      · rcases le_total 0 p.1 with hpos | hneg
        · exact ⟨0, (hWedge0 p).mpr ⟨hp1_hi, by rwa [abs_of_nonneg hpos] at h21⟩⟩
        · exact ⟨2, (hWedge2 p).mpr ⟨hp1_lo, by rwa [abs_of_nonpos hneg] at h21⟩⟩
      · rcases le_total 0 p.2 with hpos | hneg
        · exact ⟨1, (hWedge1 p).mpr ⟨hp2_hi, by rwa [abs_of_nonneg hpos] at h12⟩⟩
        · exact ⟨3, (hWedge3 p).mpr ⟨hp2_lo, by rwa [abs_of_nonpos hneg] at h12⟩⟩
    · rintro ⟨s, hs⟩
      fin_cases s
      · rcases (hWedge0 p).mp hs with ⟨h1, h2⟩
        have h0 : 0 ≤ p.1 := le_trans (abs_nonneg _) h2
        exact ⟨abs_le.mpr ⟨by linarith, h1⟩, le_trans h2 h1⟩
      · rcases (hWedge1 p).mp hs with ⟨h2, h1⟩
        have h0 : 0 ≤ p.2 := le_trans (abs_nonneg _) h1
        exact ⟨le_trans h1 h2, abs_le.mpr ⟨by linarith, h2⟩⟩
      · rcases (hWedge2 p).mp hs with ⟨h1, h2⟩
        have h0 : p.1 ≤ 0 := by linarith [abs_nonneg p.2]
        exact ⟨abs_le.mpr ⟨h1, by linarith⟩, le_trans h2 (by linarith)⟩
      · rcases (hWedge3 p).mp hs with ⟨h2, h1⟩
        have h0 : p.2 ≤ 0 := by linarith [abs_nonneg p.1]
        exact ⟨le_trans h1 (by linarith), abs_le.mpr ⟨h2, by linarith⟩⟩

  have hRayCorner : ∀ (s : Fin 4) (p : ℝ × ℝ) (t : ℝ),
      0 ≤ t → t ≤ 1 → p = t • stdCorner2 s → p ∈ segment ℝ (0, 0) (stdCorner2 s) := by
    intro s p t ht0 ht1 hp
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    rw [hp]; simp

  have hAdj01 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 0) → p ∈ triHull2D (Q_sq 1) →
      p ∈ segment ℝ (0, 0) (stdCorner2 1) := by
    intro p h0 h1
    rcases (hWedge0 p).mp h0 with ⟨hp1_le, h2_le_1⟩
    rcases (hWedge1 p).mp h1 with ⟨_, h1_le_2⟩
    have hp1_nonneg : 0 ≤ p.1 := le_trans (abs_nonneg _) h2_le_1
    have hp_eq : p.2 = p.1 := by linarith [(abs_le.mp h2_le_1).2, (abs_le.mp h1_le_2).2]
    refine hRayCorner 1 p p.1 hp1_nonneg hp1_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj12 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 1) → p ∈ triHull2D (Q_sq 2) →
      p ∈ segment ℝ (0, 0) (stdCorner2 2) := by
    intro p h1 h2
    rcases (hWedge1 p).mp h1 with ⟨hp2_le, h1_le_2⟩
    rcases (hWedge2 p).mp h2 with ⟨_, h2_le_n1⟩
    have hp2_nonneg : 0 ≤ p.2 := le_trans (abs_nonneg _) h1_le_2
    have hp_eq : p.1 = -p.2 := by linarith [(abs_le.mp h1_le_2).1, (abs_le.mp h2_le_n1).2]
    refine hRayCorner 2 p p.2 hp2_nonneg hp2_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj23 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 2) → p ∈ triHull2D (Q_sq 3) →
      p ∈ segment ℝ (0, 0) (stdCorner2 3) := by
    intro p h2 h3
    rcases (hWedge2 p).mp h2 with ⟨hp1_ge, h2_le_n1⟩
    rcases (hWedge3 p).mp h3 with ⟨_, h1_le_n2⟩
    have hnp1_nonneg : 0 ≤ -p.1 := le_trans (abs_nonneg _) h2_le_n1
    have hp_eq : p.2 = p.1 := by linarith [(abs_le.mp h2_le_n1).1, (abs_le.mp h1_le_n2).1]
    refine hRayCorner 3 p (-p.1) hnp1_nonneg (by linarith) ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hAdj30 : ∀ p : ℝ × ℝ, p ∈ triHull2D (Q_sq 3) → p ∈ triHull2D (Q_sq 0) →
      p ∈ segment ℝ (0, 0) (stdCorner2 0) := by
    intro p h3 h0
    rcases (hWedge3 p).mp h3 with ⟨hp2_ge, h1_le_n2⟩
    rcases (hWedge0 p).mp h0 with ⟨hp1_le, h2_le_1⟩
    have hp1_nonneg : 0 ≤ p.1 := le_trans (abs_nonneg _) h2_le_1
    have hp_eq : p.2 = -p.1 := by linarith [(abs_le.mp h1_le_n2).2, (abs_le.mp h2_le_1).1]
    refine hRayCorner 0 p p.1 hp1_nonneg hp1_le ?_
    ext <;> simp [stdCorner2, hp_eq]

  have hSqBaseInter : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
      ∀ p ∈ triHull2D (Q_sq s₁) ∩ triHull2D (Q_sq s₂),
        p = (0, 0) ∨
        ((s₁.val + 1) % 4 = s₂.val ∧ p ∈ segment ℝ (0, 0) (stdCorner2 s₂)) ∨
        ((s₂.val + 1) % 4 = s₁.val ∧ p ∈ segment ℝ (0, 0) (stdCorner2 s₁)) := by
    intro s₁ s₂ hne p ⟨hp1, hp2⟩
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj01 p hp1 hp2⟩)
    · left
      rcases (hWedge0 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge2 p).mp hp2 with ⟨_, hb⟩
      exact Prod.ext (by linarith [abs_nonneg p.2]) (abs_nonpos_iff.mp (by linarith))
    · exact Or.inr (Or.inr ⟨rfl, hAdj30 p hp2 hp1⟩)
    · exact Or.inr (Or.inr ⟨rfl, hAdj01 p hp2 hp1⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj12 p hp1 hp2⟩)
    · left
      rcases (hWedge1 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge3 p).mp hp2 with ⟨_, hb⟩
      exact Prod.ext (abs_nonpos_iff.mp (by linarith)) (by linarith [abs_nonneg p.1])
    · left
      rcases (hWedge2 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge0 p).mp hp2 with ⟨_, hb⟩
      exact Prod.ext (by linarith [abs_nonneg p.2]) (abs_nonpos_iff.mp (by linarith))
    · exact Or.inr (Or.inr ⟨rfl, hAdj12 p hp2 hp1⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inl ⟨rfl, hAdj23 p hp1 hp2⟩)
    · exact Or.inr (Or.inl ⟨rfl, hAdj30 p hp1 hp2⟩)
    · left
      rcases (hWedge3 p).mp hp1 with ⟨_, ha⟩
      rcases (hWedge1 p).mp hp2 with ⟨_, hb⟩
      exact Prod.ext (abs_nonpos_iff.mp (by linarith)) (by linarith [abs_nonneg p.1])
    · exact Or.inr (Or.inr ⟨rfl, hAdj23 p hp2 hp1⟩)
    · exact absurd rfl hne

  have hRadialSubdiv : ∀ (c₀ : ℝ × ℝ) (L : ℕ) (V : Fin L → ℝ × ℝ) (g : ℝ × ℝ → ℝ)
      (uCut : Fin (M_sub + 1) → ℝ) (evalLoop : ℝ → ℝ × ℝ) (U : Fin M_sub → ℝ × ℝ),
      let baseTri : Fin L → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
        (c₀, V r, V ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)
      let subTri : Fin M_sub → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
        (c₀, U m, U ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩)
      3 ≤ L →
      (∀ r : Fin L, 0 < det2D ((baseTri r).2.1 - c₀) ((baseTri r).2.2 - c₀)) →
      (∀ r : Fin L, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        g (α₀ • c₀ + α₁ • (baseTri r).2.1 + α₂ • (baseTri r).2.2) = α₁ + α₂) →
      (∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
        ∀ q ∈ triHull2D (baseTri r₁) ∩ triHull2D (baseTri r₂),
          q = c₀ ∨
          ((r₁.val + 1) % L = r₂.val ∧ q ∈ segment ℝ c₀ (V r₂)) ∨
          ((r₂.val + 1) % L = r₁.val ∧ q ∈ segment ℝ c₀ (V r₁))) →
      uCut 0 = 0 →
      uCut (Fin.last M_sub) = 1 →
      StrictMono uCut →
      (∀ r : Fin L, ∃ a b : Fin (M_sub + 1),
        a.val < b.val ∧ uCut a = (r.val : ℝ) / (L : ℝ) ∧ uCut b = ((r.val : ℝ) + 1) / (L : ℝ)) →
      (∀ m : Fin M_sub, ∃ r : Fin L,
        (r.val : ℝ) / (L : ℝ) ≤ uCut m.castSucc ∧ uCut m.succ ≤ ((r.val : ℝ) + 1) / (L : ℝ)) →
      (∀ r : Fin L, ∀ u_t ∈ Set.Icc ((r.val : ℝ) / (L : ℝ)) (((r.val : ℝ) + 1) / (L : ℝ)),
        let γ : ℝ := (L : ℝ) * u_t - (r.val : ℝ)
        evalLoop u_t =
          (1 - γ) • V r + γ • V ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩) →
      (∀ m : Fin M_sub,
        U m = evalLoop (uCut m.castSucc) ∧
        U ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ = evalLoop (uCut m.succ)) →
      (∀ m : Fin M_sub, 0 < det2D ((subTri m).2.1 - c₀) ((subTri m).2.2 - c₀)) ∧
      (∀ m : Fin M_sub,
        (∃ r : Fin L, triHull2D (subTri m) ⊆ triHull2D (baseTri r)) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          g (α₀ • c₀ + α₁ • (subTri m).2.1 + α₂ • (subTri m).2.2) = α₁ + α₂)) ∧
      (⋃ r : Fin L, triHull2D (baseTri r)) = (⋃ m : Fin M_sub, triHull2D (subTri m)) ∧
      (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        ∀ q ∈ triHull2D (subTri m₁) ∩ triHull2D (subTri m₂),
          q = c₀ ∨
          ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ c₀ (U m₂)) ∨
          ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ c₀ (U m₁))) ∧
      (∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        Disjoint (interior (triHull2D (subTri m₁))) (interior (triHull2D (subTri m₂)))) := by
    intro c₀ L V g uCut evalLoop U baseTri subTri hL3 hDet_b hGauge_b hInter_b
      hu0 huLast hStrict hHits hSub hLoopSeg_b hUEnds
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
    let nxtBase : Fin L → Fin L := fun r =>
      ⟨(r.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    let nxtSub : Fin M_sub → Fin M_sub := fun m =>
      ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let rOf : Fin M_sub → Fin L := fun m => Classical.choose (hSub m)
    have hrOf : ∀ m : Fin M_sub,
        ((rOf m).val : ℝ) / (L : ℝ) ≤ uCut m.castSucc ∧
        uCut m.succ ≤ (((rOf m).val : ℝ) + 1) / (L : ℝ) :=
      fun m => Classical.choose_spec (hSub m)
    let γ₀ : Fin M_sub → ℝ := fun m => (L : ℝ) * uCut m.castSucc - ((rOf m).val : ℝ)
    let γ₁ : Fin M_sub → ℝ := fun m => (L : ℝ) * uCut m.succ - ((rOf m).val : ℝ)
    have hu_lt : ∀ m : Fin M_sub, uCut m.castSucc < uCut m.succ :=
      fun m => hStrict Fin.castSucc_lt_succ
    have hγ_props : ∀ m : Fin M_sub,
        0 ≤ γ₀ m ∧ γ₀ m < γ₁ m ∧ γ₁ m ≤ 1 ∧
        U m = (1 - γ₀ m) • V (rOf m) + γ₀ m • V (nxtBase (rOf m)) ∧
        U (nxtSub m) = (1 - γ₁ m) • V (rOf m) + γ₁ m • V (nxtBase (rOf m)) := by
      intro m
      obtain ⟨hlo, hhi⟩ := hrOf m
      have hlt := hu_lt m
      have hγ₀_nonneg : 0 ≤ γ₀ m := by
        have hmul := mul_le_mul_of_nonneg_left hlo (le_of_lt hL_pos)
        have hdiv : (L : ℝ) * (((rOf m).val : ℝ) / (L : ℝ)) = ((rOf m).val : ℝ) :=
          mul_div_cancel₀ _ hL_ne
        dsimp [γ₀]; linarith
      have hγ_lt : γ₀ m < γ₁ m := by
        have hdiff : γ₁ m - γ₀ m = (L : ℝ) * (uCut m.succ - uCut m.castSucc) := by
          dsimp [γ₀, γ₁]; ring
        linarith [mul_pos hL_pos (sub_pos.mpr hlt)]
      have hγ₁_le : γ₁ m ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hhi (le_of_lt hL_pos)
        have hdiv : (L : ℝ) * ((((rOf m).val : ℝ) + 1) / (L : ℝ)) = ((rOf m).val : ℝ) + 1 :=
          mul_div_cancel₀ _ hL_ne
        dsimp [γ₁]; linarith
      have hUm : U m = (1 - γ₀ m) • V (rOf m) + γ₀ m • V (nxtBase (rOf m)) := by
        rw [(hUEnds m).1]
        exact hLoopSeg_b (rOf m) (uCut m.castSucc) ⟨hlo, le_trans (le_of_lt hlt) hhi⟩
      have hUnxt : U (nxtSub m) = (1 - γ₁ m) • V (rOf m) + γ₁ m • V (nxtBase (rOf m)) := by
        dsimp [nxtSub]
        rw [(hUEnds m).2]
        exact hLoopSeg_b (rOf m) (uCut m.succ) ⟨le_trans hlo (le_of_lt hlt), hhi⟩
      exact ⟨hγ₀_nonneg, hγ_lt, hγ₁_le, hUm, hUnxt⟩
    have hCombEq : ∀ (m : Fin M_sub) (α₀ α₁ α₂ : ℝ),
        α₀ • c₀ + α₁ • U m + α₂ • U (nxtSub m) =
          α₀ • c₀ + (α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m)) • V (rOf m) +
            (α₁ * γ₀ m + α₂ * γ₁ m) • V (nxtBase (rOf m)) := by
      intro m α₀ α₁ α₂
      obtain ⟨_, _, _, hUm, hUnxt⟩ := hγ_props m
      rw [hUm, hUnxt]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hDet_sub : ∀ m : Fin M_sub, 0 < det2D ((subTri m).2.1 - c₀) ((subTri m).2.2 - c₀) := by
      intro m
      obtain ⟨_, hγ_lt, _, hUm, hUnxt⟩ := hγ_props m
      change 0 < det2D (U m - c₀) (U (nxtSub m) - c₀)
      have hdet_eq : det2D (U m - c₀) (U (nxtSub m) - c₀) =
          (γ₁ m - γ₀ m) * det2D (V (rOf m) - c₀) (V (nxtBase (rOf m)) - c₀) := by
        rw [hUm, hUnxt]; dsimp [det2D]; ring
      rw [hdet_eq]
      exact mul_pos (sub_pos.mpr hγ_lt) (hDet_b (rOf m))
    have hSubBase : ∀ m : Fin M_sub, triHull2D (subTri m) ⊆ triHull2D (baseTri (rOf m)) := by
      intro m q hq
      obtain ⟨hγ₀, hγ_lt, hγ₁, _, _⟩ := hγ_props m
      rcases (hTriBary c₀ (U m) (U (nxtSub m)) q).mp hq with ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
      rw [hCombEq m α₀ α₁ α₂, hTriBary]
      exact ⟨α₀, α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m), α₁ * γ₀ m + α₂ * γ₁ m, hα₀,
        add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)),
        add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)),
        by linear_combination hα, rfl⟩
    have hContGauge_sub : ∀ m : Fin M_sub,
        (∃ r : Fin L, triHull2D (subTri m) ⊆ triHull2D (baseTri r)) ∧
        (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          g (α₀ • c₀ + α₁ • (subTri m).2.1 + α₂ • (subTri m).2.2) = α₁ + α₂) := by
      intro m
      obtain ⟨hγ₀, hγ_lt, hγ₁, _, _⟩ := hγ_props m
      refine ⟨⟨rOf m, hSubBase m⟩, ?_⟩
      intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
      change g (α₀ • c₀ + α₁ • U m + α₂ • U (nxtSub m)) = α₁ + α₂
      rw [hCombEq m α₀ α₁ α₂]
      have hg := hGauge_b (rOf m) α₀
        (α₁ * (1 - γ₀ m) + α₂ * (1 - γ₁ m)) (α₁ * γ₀ m + α₂ * γ₁ m) hα₀
        (add_nonneg (mul_nonneg hα₁ (by linarith)) (mul_nonneg hα₂ (by linarith)))
        (add_nonneg (mul_nonneg hα₁ hγ₀) (mul_nonneg hα₂ (by linarith)))
        (by linear_combination hα)
      dsimp [baseTri, nxtBase] at hg ⊢
      linarith
    have hUnion_sub : (⋃ r : Fin L, triHull2D (baseTri r)) = (⋃ m : Fin M_sub, triHull2D (subTri m)) := by
      apply Set.Subset.antisymm
      · intro q hq
        rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
        rcases (hTriBary c₀ (V r) (V (nxtBase r)) q).mp hr with ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩
        by_cases hβ12 : β₁ + β₂ = 0
        · have hb1 : β₁ = 0 := by linarith
          have hb2 : β₂ = 0 := by linarith
          have hb0 : β₀ = 1 := by linarith
          rw [hb0, hb1, hb2]
          simp only [one_smul, zero_smul, add_zero, Set.mem_iUnion]
          exact ⟨⟨0, by omega⟩, subset_convexHull ℝ _ (by simp [subTri])⟩
        · have hβ12_pos : 0 < β₁ + β₂ := lt_of_le_of_ne (by linarith) (Ne.symm hβ12)
          have hβ12_ne : β₁ + β₂ ≠ 0 := ne_of_gt hβ12_pos
          let γ : ℝ := β₂ / (β₁ + β₂)
          have hγ0 : 0 ≤ γ := div_nonneg hβ₂ (le_of_lt hβ12_pos)
          have h1γ : 1 - γ = β₁ / (β₁ + β₂) := by dsimp [γ]; field_simp; ring
          have hγ1 : γ ≤ 1 := by
            have : 0 ≤ 1 - γ := by rw [h1γ]; exact div_nonneg hβ₁ (le_of_lt hβ12_pos)
            linarith
          let u_star : ℝ := ((r.val : ℝ) + γ) / (L : ℝ)
          have hu_lo : (r.val : ℝ) / (L : ℝ) ≤ u_star := by
            dsimp [u_star]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          have hu_hi : u_star ≤ ((r.val : ℝ) + 1) / (L : ℝ) := by
            dsimp [u_star]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          obtain ⟨a, b_cut, hab, ha, hb⟩ := hHits r
          classical
          let S_cand : Finset (Fin M_sub) := Finset.univ.filter
            (fun m => a.val ≤ m.val ∧ m.val < b_cut.val ∧ uCut m.castSucc ≤ u_star)
          have hS_ne : S_cand.Nonempty := by
            have ha_lt : a.val < M_sub := by omega
            refine ⟨⟨a.val, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab, ?_⟩⟩
            have hcast_a : (⟨a.val, ha_lt⟩ : Fin M_sub).castSucc = a := Fin.ext rfl
            rw [hcast_a, ha]; exact hu_lo
          let m := S_cand.max' hS_ne
          obtain ⟨_, ha_le_m, hm_lt_b, hm_lo_star⟩ := Finset.mem_filter.mp (Finset.max'_mem S_cand hS_ne)
          have hm_hi_star : u_star ≤ uCut m.succ := by
            by_cases hmb : m.val + 1 = b_cut.val
            · have hsucc_b : m.succ = b_cut := Fin.ext hmb
              rw [hsucc_b, hb]; exact hu_hi
            · have hm1_lt_b : m.val + 1 < b_cut.val := by omega
              have hm1_lt_M : m.val + 1 < M_sub := by omega
              let m' : Fin M_sub := ⟨m.val + 1, hm1_lt_M⟩
              by_contra hnot
              have hle' : uCut m'.castSucc ≤ u_star := by
                have hcast' : m'.castSucc = m.succ := Fin.ext rfl
                rw [hcast']; linarith
              have hm'_mem : m' ∈ S_cand :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [m']; omega, hm1_lt_b, hle'⟩
              have hle_max : m'.val ≤ m.val := Finset.le_max' S_cand m' hm'_mem
              dsimp [m'] at hle_max; omega
          have hm_lo_r : (r.val : ℝ) / (L : ℝ) ≤ uCut m.castSucc := by
            rw [← ha]; exact hStrict.monotone (show a ≤ m.castSucc from ha_le_m)
          have hm_hi_r : uCut m.succ ≤ ((r.val : ℝ) + 1) / (L : ℝ) := by
            rw [← hb]; exact hStrict.monotone (show m.succ ≤ b_cut by change m.val + 1 ≤ b_cut.val; omega)
          have hm_lt : uCut m.castSucc < uCut m.succ := hu_lt m
          let g₀ : ℝ := (L : ℝ) * uCut m.castSucc - (r.val : ℝ)
          let g₁ : ℝ := (L : ℝ) * uCut m.succ - (r.val : ℝ)
          have hg_diff_pos : 0 < g₁ - g₀ := by
            have : g₁ - g₀ = (L : ℝ) * (uCut m.succ - uCut m.castSucc) := by dsimp [g₀, g₁]; ring
            linarith [mul_pos hL_pos (sub_pos.mpr hm_lt)]
          have hg_diff_ne : g₁ - g₀ ≠ 0 := ne_of_gt hg_diff_pos
          have hustar_L : (L : ℝ) * u_star - (r.val : ℝ) = γ := by dsimp [u_star]; field_simp; ring
          have hg₀_le_γ : g₀ ≤ γ := by
            have := mul_le_mul_of_nonneg_left hm_lo_star (le_of_lt hL_pos)
            dsimp [g₀]; linarith
          have hγ_le_g₁ : γ ≤ g₁ := by
            have := mul_le_mul_of_nonneg_left hm_hi_star (le_of_lt hL_pos)
            dsimp [g₁]; linarith
          let δ_m : ℝ := (γ - g₀) / (g₁ - g₀)
          have hδ0 : 0 ≤ δ_m := div_nonneg (by linarith) (le_of_lt hg_diff_pos)
          have h1δ_eq : 1 - δ_m = (g₁ - γ) / (g₁ - g₀) := by dsimp [δ_m]; field_simp; ring
          have h1δ0 : 0 ≤ 1 - δ_m := by
            rw [h1δ_eq]; exact div_nonneg (by linarith) (le_of_lt hg_diff_pos)
          have hUm_r : U m = (1 - g₀) • V r + g₀ • V (nxtBase r) := by
            rw [(hUEnds m).1]
            exact hLoopSeg_b r (uCut m.castSucc) ⟨hm_lo_r, le_trans (le_of_lt hm_lt) hm_hi_r⟩
          have hUnxt_r : U (nxtSub m) = (1 - g₁) • V r + g₁ • V (nxtBase r) := by
            dsimp [nxtSub]; rw [(hUEnds m).2]
            exact hLoopSeg_b r (uCut m.succ) ⟨le_trans hm_lo_r (le_of_lt hm_lt), hm_hi_r⟩
          have hc1 : (β₁ + β₂) * ((1 - δ_m) * (1 - g₀) + δ_m * (1 - g₁)) = β₁ := by
            have hmid : (1 - δ_m) * (1 - g₀) + δ_m * (1 - g₁) = 1 - γ := by dsimp [δ_m]; field_simp; ring
            rw [hmid, h1γ]; field_simp
          have hc2 : (β₁ + β₂) * ((1 - δ_m) * g₀ + δ_m * g₁) = β₂ := by
            have hmid : (1 - δ_m) * g₀ + δ_m * g₁ = γ := by dsimp [δ_m]; field_simp; ring
            rw [hmid]; dsimp [γ]; field_simp
          rw [Set.mem_iUnion]
          refine ⟨m, (hTriBary c₀ (U m) (U (nxtSub m)) _).mpr
            ⟨β₀, (β₁ + β₂) * (1 - δ_m), (β₁ + β₂) * δ_m,
              hβ₀, mul_nonneg (le_of_lt hβ12_pos) h1δ0, mul_nonneg (le_of_lt hβ12_pos) hδ0,
              by linear_combination hβ, ?_⟩⟩
          rw [hUm_r, hUnxt_r]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · linear_combination -hc1 * (V r).1 - hc2 * (V (nxtBase r)).1
          · linear_combination -hc1 * (V r).2 - hc2 * (V (nxtBase r)).2
      · intro q hq
        rcases Set.mem_iUnion.mp hq with ⟨m, hm⟩
        obtain ⟨⟨r, hSub_r⟩, _⟩ := hContGauge_sub m
        exact Set.mem_iUnion.mpr ⟨r, hSub_r hm⟩
    have hSameLt : ∀ (a b_idx : Fin M_sub) (q : ℝ × ℝ),
        q ≠ c₀ → a.val < b_idx.val → rOf a = rOf b_idx →
        q ∈ triHull2D (subTri a) → q ∈ triHull2D (subTri b_idx) →
        (a.val + 1) % M_sub = b_idx.val ∧ q ∈ segment ℝ c₀ (U b_idx) := by
      intro a b_idx q hq_ne hab hr_eq hqa hqb
      rcases (hTriBary c₀ (U a) (U (nxtSub a)) q).mp hqa with ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_a⟩
      rcases (hTriBary c₀ (U b_idx) (U (nxtSub b_idx)) q).mp hqb with ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hq_b⟩
      have hα12_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        apply hq_ne; rw [hq_a, h0, h1, h2]; simp
      let r := rOf a
      have hComb_a : q = α₀ • c₀ + (α₁ * (1 - γ₀ a) + α₂ * (1 - γ₁ a)) • V r +
          (α₁ * γ₀ a + α₂ * γ₁ a) • V (nxtBase r) := by rw [hq_a, hCombEq a α₀ α₁ α₂]
      have hComb_b : q = β₀ • c₀ + (β₁ * (1 - γ₀ b_idx) + β₂ * (1 - γ₁ b_idx)) • V r +
          (β₁ * γ₀ b_idx + β₂ * γ₁ b_idx) • V (nxtBase r) := by
        rw [hq_b, hCombEq b_idx β₀ β₁ β₂]; dsimp [r]; rw [hr_eq]
      obtain ⟨h0_eq, _, h2_eq⟩ := hBaryUniq (ne_of_gt (hDet_b r))
        (by linear_combination hα) (by linear_combination hβ) (hComb_a.symm.trans hComb_b)
      have hS_eq : β₁ + β₂ = α₁ + α₂ := by linarith
      obtain ⟨_, hγa_lt, _, _, _⟩ := hγ_props a
      obtain ⟨_, hγb_lt, _, _, _⟩ := hγ_props b_idx
      have hu_ab : uCut a.succ ≤ uCut b_idx.castSucc :=
        hStrict.monotone (show a.succ ≤ b_idx.castSucc by change a.val + 1 ≤ b_idx.val; omega)
      have hγ_ab : γ₁ a ≤ γ₀ b_idx := by
        have hmul := mul_le_mul_of_nonneg_left hu_ab (le_of_lt hL_pos)
        dsimp [γ₁, γ₀]; rw [← hr_eq]; linarith
      have h_upper : α₁ * γ₀ a + α₂ * γ₁ a ≤ (α₁ + α₂) * γ₁ a := by nlinarith
      have h_lower : (β₁ + β₂) * γ₀ b_idx ≤ β₁ * γ₀ b_idx + β₂ * γ₁ b_idx := by nlinarith
      have hγ_eq : γ₁ a = γ₀ b_idx := by nlinarith
      have hα₁_zero : α₁ = 0 := by nlinarith
      have hu_eq : uCut a.succ = uCut b_idx.castSucc := by
        have h1 : (L : ℝ) * uCut a.succ - ((rOf a).val : ℝ) =
            (L : ℝ) * uCut b_idx.castSucc - ((rOf b_idx).val : ℝ) := hγ_eq
        rw [← hr_eq] at h1
        have hdiff : (L : ℝ) * (uCut a.succ - uCut b_idx.castSucc) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hL_ne)
      have hab_succ : a.val + 1 = b_idx.val := congrArg Fin.val (hStrict.injective hu_eq)
      have hmod : (a.val + 1) % M_sub = b_idx.val := by rw [hab_succ, Nat.mod_eq_of_lt b_idx.isLt]
      have hnxt_eq : nxtSub a = b_idx := Fin.ext hmod
      refine ⟨hmod, α₀, α₂, hα₀, hα₂, by linarith, ?_⟩
      rw [hq_a, hα₁_zero, hnxt_eq]; simp
    have hDiffAdj : ∀ (a b_idx : Fin M_sub) (q : ℝ × ℝ),
        q ≠ c₀ → ((rOf a).val + 1) % L = (rOf b_idx).val →
        q ∈ segment ℝ c₀ (V (rOf b_idx)) →
        q ∈ triHull2D (subTri a) → q ∈ triHull2D (subTri b_idx) →
        (a.val + 1) % M_sub = b_idx.val ∧ q ∈ segment ℝ c₀ (U b_idx) := by
      intro a b_idx q hq_ne hr_adj hq_seg hqa hqb
      rcases hq_seg with ⟨s₀, s₁, hs₀, hs₁, hs_sum, hq_s⟩
      rcases (hTriBary c₀ (U a) (U (nxtSub a)) q).mp hqa with ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hq_a⟩
      rcases (hTriBary c₀ (U b_idx) (U (nxtSub b_idx)) q).mp hqb with ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hq_b⟩
      have hα12_pos : 0 < α₁ + α₂ := by
        by_contra hle
        have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        apply hq_ne; rw [hq_a, h0, h1, h2]; simp
      have hβ12_pos : 0 < β₁ + β₂ := by
        by_contra hle
        have h1 : β₁ = 0 := by linarith
        have h2 : β₂ = 0 := by linarith
        have h0 : β₀ = 1 := by linarith
        apply hq_ne; rw [hq_b, h0, h1, h2]; simp
      let r₁ := rOf a
      let r₂ := rOf b_idx
      have hnxt_r : nxtBase r₁ = r₂ := Fin.ext hr_adj
      obtain ⟨_, hγa_lt, hγa_le1, _, _⟩ := hγ_props a
      obtain ⟨hγb_0, hγb_lt, _, _, _⟩ := hγ_props b_idx
      have hEq_r1 : α₀ • c₀ + (α₁ * (1 - γ₀ a) + α₂ * (1 - γ₁ a)) • V r₁ +
          (α₁ * γ₀ a + α₂ * γ₁ a) • V (nxtBase r₁) =
          s₀ • c₀ + (0 : ℝ) • V r₁ + s₁ • V (nxtBase r₁) := by
        rw [← hCombEq a α₀ α₁ α₂, ← hq_a, ← hq_s, hnxt_r]; dsimp [r₂]; simp
      obtain ⟨_, hα1'_zero, _⟩ := hBaryUniq (ne_of_gt (hDet_b r₁))
        (by linear_combination hα) (by linarith) hEq_r1
      have hα₁_zero : α₁ = 0 := by nlinarith
      have hα₂_pos : 0 < α₂ := by linarith
      have hγ₁a_one : γ₁ a = 1 := by nlinarith
      have hu_a : uCut a.succ = ((r₁.val : ℝ) + 1) / (L : ℝ) := by
        have h1 : (L : ℝ) * uCut a.succ - (r₁.val : ℝ) = 1 := hγ₁a_one
        field_simp; linarith
      have hEq_r2 : β₀ • c₀ + (β₁ * (1 - γ₀ b_idx) + β₂ * (1 - γ₁ b_idx)) • V r₂ +
          (β₁ * γ₀ b_idx + β₂ * γ₁ b_idx) • V (nxtBase r₂) =
          s₀ • c₀ + s₁ • V r₂ + (0 : ℝ) • V (nxtBase r₂) := by
        rw [← hCombEq b_idx β₀ β₁ β₂, ← hq_b, ← hq_s]; dsimp [r₂]; simp
      obtain ⟨_, _, hβ2'_zero⟩ := hBaryUniq (ne_of_gt (hDet_b r₂))
        (by linear_combination hβ) (by linarith) hEq_r2
      have hβ₂_zero : β₂ = 0 := by nlinarith
      have hβ₁_pos : 0 < β₁ := by linarith
      have hγ₀b_zero : γ₀ b_idx = 0 := by nlinarith
      have hu_b : uCut b_idx.castSucc = (r₂.val : ℝ) / (L : ℝ) := by
        have h1 : (L : ℝ) * uCut b_idx.castSucc - (r₂.val : ℝ) = 0 := hγ₀b_zero
        field_simp; linarith
      have hmod : (a.val + 1) % M_sub = b_idx.val := by
        by_cases hr_lt : r₁.val + 1 < L
        · have hr2_val : r₂.val = r₁.val + 1 := by rw [← hr_adj, Nat.mod_eq_of_lt hr_lt]
          have hr2_cast : (r₂.val : ℝ) = (r₁.val : ℝ) + 1 := by exact_mod_cast hr2_val
          have hu_eq : uCut a.succ = uCut b_idx.castSucc := by rw [hu_a, hu_b, hr2_cast]
          have hab_val : a.val + 1 = b_idx.val := congrArg Fin.val (hStrict.injective hu_eq)
          rw [hab_val, Nat.mod_eq_of_lt b_idx.isLt]
        · have hr1_eq : r₁.val + 1 = L := by omega
          have hr2_val : r₂.val = 0 := by rw [← hr_adj, hr1_eq, Nat.mod_self]
          have hu_a1 : uCut a.succ = uCut (Fin.last M_sub) := by
            rw [hu_a, huLast]
            have : (r₁.val : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hr1_eq
            rw [this, div_self hL_ne]
          have ha_last : a.val + 1 = M_sub := congrArg Fin.val (hStrict.injective hu_a1)
          have hu_b0 : uCut b_idx.castSucc = uCut 0 := by rw [hu_b, hu0, hr2_val]; simp
          have hb_zero : b_idx.val = 0 := congrArg Fin.val (hStrict.injective hu_b0)
          rw [ha_last, Nat.mod_self, hb_zero]
      have hnxt_eq : nxtSub a = b_idx := Fin.ext hmod
      refine ⟨hmod, α₀, α₂, hα₀, hα₂, by linarith, ?_⟩
      rw [hq_a, hα₁_zero, hnxt_eq]; simp
    have hInter_sub : ∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        ∀ q ∈ triHull2D (subTri m₁) ∩ triHull2D (subTri m₂),
          q = c₀ ∨
          ((m₁.val + 1) % M_sub = m₂.val ∧ q ∈ segment ℝ c₀ (U m₂)) ∨
          ((m₂.val + 1) % M_sub = m₁.val ∧ q ∈ segment ℝ c₀ (U m₁)) := by
      intro m₁ m₂ hm_ne q ⟨hq1, hq2⟩
      by_cases hq_eq : q = c₀
      · exact Or.inl hq_eq
      · by_cases hr : rOf m₁ = rOf m₂
        · have hval_ne : m₁.val ≠ m₂.val := fun h => hm_ne (Fin.ext h)
          rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
          · exact Or.inr (Or.inl (hSameLt m₁ m₂ q hq_eq hlt hr hq1 hq2))
          · exact absurd heq hval_ne
          · exact Or.inr (Or.inr (hSameLt m₂ m₁ q hq_eq hgt hr.symm hq2 hq1))
        · have hq1_b : q ∈ triHull2D (baseTri (rOf m₁)) := hSubBase m₁ hq1
          have hq2_b : q ∈ triHull2D (baseTri (rOf m₂)) := hSubBase m₂ hq2
          rcases hInter_b (rOf m₁) (rOf m₂) hr q ⟨hq1_b, hq2_b⟩ with
            rfl | ⟨hadj12, hseg2⟩ | ⟨hadj21, hseg1⟩
          · exact absurd rfl hq_eq
          · exact Or.inr (Or.inl (hDiffAdj m₁ m₂ q hq_eq hadj12 hseg2 hq1 hq2))
          · exact Or.inr (Or.inr (hDiffAdj m₂ m₁ q hq_eq hadj21 hseg1 hq2 hq1))
    have hDisj_sub : ∀ m₁ m₂ : Fin M_sub, m₁ ≠ m₂ →
        Disjoint (interior (triHull2D (subTri m₁))) (interior (triHull2D (subTri m₂))) := by
      intro m₁ m₂ hm_ne
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hNotBothAdj : ¬ ((m₁.val + 1) % M_sub = m₂.val ∧ (m₂.val + 1) % M_sub = m₁.val) := by
        rintro ⟨h12, h21⟩
        have hm1 := m₁.isLt; have hm2 := m₂.isLt
        by_cases ha : m₁.val + 1 < M_sub <;> by_cases hb : m₂.val + 1 < M_sub
        · rw [Nat.mod_eq_of_lt ha] at h12; rw [Nat.mod_eq_of_lt hb] at h21; omega
        · rw [Nat.mod_eq_of_lt ha] at h12
          have hb' : m₂.val + 1 = M_sub := by omega
          rw [hb', Nat.mod_self] at h21; omega
        · have ha' : m₁.val + 1 = M_sub := by omega
          rw [ha', Nat.mod_self] at h12; rw [Nat.mod_eq_of_lt hb] at h21; omega
        · omega
      let m_ray : Fin M_sub := if (m₁.val + 1) % M_sub = m₂.val then m₂ else m₁
      let w : ℝ × ℝ := U m_ray
      have hSubSeg : triHull2D (subTri m₁) ∩ triHull2D (subTri m₂) ⊆ segment ℝ c₀ w := by
        intro z hz
        rcases hInter_sub m₁ m₂ hm_ne z hz with hz_eq | ⟨h12, hseg2⟩ | ⟨h21, hseg1⟩
        · rw [hz_eq]; exact left_mem_segment ℝ c₀ w
        · have hw_eq : w = U m₂ := by dsimp [w, m_ray]; simp [h12]
          rw [hw_eq]; exact hseg2
        · have hnot12 : (m₁.val + 1) % M_sub ≠ m₂.val := fun h12 => hNotBothAdj ⟨h12, h21⟩
          have hw_eq : w = U m₁ := by dsimp [w, m_ray]; simp [hnot12]
          rw [hw_eq]; exact hseg1
      have hSegDet0 : ∀ z ∈ segment ℝ c₀ w, det2D (w - c₀) (z - c₀) = 0 := by
        rintro z ⟨a, b_w, _, _, hab, hcomb⟩
        have hz1 : z.1 = a * c₀.1 + b_w * w.1 := by
          simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using (congrArg Prod.fst hcomb).symm
        have hz2 : z.2 = a * c₀.2 + b_w * w.2 := by
          simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using (congrArg Prod.snd hcomb).symm
        have ha_eq : a = 1 - b_w := by linarith
        dsimp [det2D]; rw [hz1, hz2, ha_eq]; ring
      let d : ℝ × ℝ := w - c₀
      have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
        by_contra hle
        have hd1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        have hd2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        have hdet_m := hDet_sub m_ray
        change 0 < (U m_ray - c₀).1 * (U (nxtSub m_ray) - c₀).2 -
          (U m_ray - c₀).2 * (U (nxtSub m_ray) - c₀).1 at hdet_m
        change (U m_ray - c₀).1 = 0 at hd1
        change (U m_ray - c₀).2 = 0 at hd2
        rw [hd1, hd2] at hdet_m; linarith
      let v_perp : ℝ × ℝ := (-d.2, d.1)
      let φ : ℝ → ℝ × ℝ := fun t => q + t • v_perp
      have hCont_φ : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
      let I_set := triHull2D (subTri m₁) ∩ triHull2D (subTri m₂)
      have hq_int : q ∈ interior I_set := by dsimp [I_set]; rw [interior_inter]; exact ⟨hq1, hq2⟩
      have hOpen_pre : IsOpen (φ ⁻¹' interior I_set) := isOpen_interior.preimage hCont_φ
      have h0_mem : (0 : ℝ) ∈ φ ⁻¹' interior I_set := by simpa [φ] using hq_int
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_mem
      have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      have hq_mem : q ∈ I_set := interior_subset hq_int
      have hφ_mem : φ (ε / 2) ∈ I_set := interior_subset (hBall hInBall)
      have hdet_q : det2D d (q - c₀) = 0 := hSegDet0 q (hSubSeg hq_mem)
      have hdet_φ : det2D d (φ (ε / 2) - c₀) = 0 := hSegDet0 (φ (ε / 2)) (hSubSeg hφ_mem)
      have hdiff_eq : det2D d (φ (ε / 2) - c₀) - det2D d (q - c₀) = (ε / 2) * (d.1 ^ 2 + d.2 ^ 2) := by
        dsimp [det2D, φ, v_perp]; ring
      have hpos_rhs : 0 < (ε / 2) * (d.1 ^ 2 + d.2 ^ 2) := mul_pos (by linarith) hd_pos
      linarith
    exact ⟨hDet_sub, hContGauge_sub, hUnion_sub, hInter_sub, hDisj_sub⟩

  
  obtain ⟨hSqDet, hSqGauge, hSqUnion, hSqInter, hSqDisj⟩ :=
    hRadialSubdiv (0, 0) 4 stdCorner2 (fun p => max (|p.1|) (|p.2|))
      tCut (fun t => sqPerimParam 1 (8 * t)) Z
      (by decide) hSqBaseDet hSqBaseGauge hSqBaseInter
      htCut0 htCutLast hStrictCut hQtrHits
      (fun m => (hSubQtrRim m).1) hSqSeg
      (fun m => ⟨rfl, (hZW_succ m).1⟩)

  obtain ⟨hDomDet, hDomGauge, hDomUnion, hDomInter, _⟩ :=
    hRadialSubdiv q_ctr M (fun r => P_rim[r.val]'r.isLt) ρ
      (fun i => θ (tCut i)) (cut2cwPolyLoop2D P_rim) W
      hM3 hDet_rim hGauge_rim hInter_rim
      (by simp only [htCut0, hθ0])
      (by simp only [htCutLast, hθ1])
      hStrict_θCut hRimHits
      (fun m => (hSubQtrRim m).2) hPoly2DSeg
      (fun m => ⟨rfl, (hZW_succ m).2⟩)

  have hSqFan : IsSquareTri2 (List.ofFn T_sq) := by
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_ofFn.mp hT with ⟨m, rfl⟩
      exact hSqDet m
    · intro i j hij
      let mi : Fin M_sub := ⟨i.val, by simpa [List.length_ofFn] using i.isLt⟩
      let mj : Fin M_sub := ⟨j.val, by simpa [List.length_ofFn] using j.isLt⟩
      have hmij : mi ≠ mj := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hi_eq : (List.ofFn T_sq)[i] = T_sq mi := by simp [mi]
      have hj_eq : (List.ofFn T_sq)[j] = T_sq mj := by simp [mj]
      rw [hi_eq, hj_eq]
      exact hSqDisj mi mj hmij
    · rw [hSqBaseCover, hSqUnion]
      ext p
      simp [List.mem_ofFn, T_sq]

  have hNorm_sq : ∀ m : Fin M_sub, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      max (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).1|)
          (|(α₁ • Z m + α₂ • Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩).2|) =
        α₁ + α₂ := by
    intro m α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
    have hg := (hSqGauge m).2 α₀ α₁ α₂ hα₀ hα₁ hα₂ hα
    simpa using hg

  have hSecGauge_dom : ∀ m : Fin M_sub,
      (∃ S ∈ cut2cwStarSectors q_ctr P_rim, triHull2D (T_dom m) ⊆ triHull2D S) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        ρ (α₀ • q_ctr + α₁ • (T_dom m).2.1 + α₂ • (T_dom m).2.2) = α₁ + α₂) := by
    intro m
    obtain ⟨⟨r, hSub_r⟩, hGauge_m⟩ := hDomGauge m
    have hMemSec : rimTri r ∈ cut2cwStarSectors q_ctr P_rim :=
      List.mem_map_of_mem (List.mem_finRange r)
    exact ⟨⟨rimTri r, hMemSec, hSub_r⟩, hGauge_m⟩

  have hSeg_sq : ∀ m : Fin M_sub, ∃ U ∈ sqTris,
      segment ℝ (Z m) (Z ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ⊆
        triHull2D U := by
    intro m
    obtain ⟨_hQtr_m, ⟨U, hU_mem, hSeg_U⟩, _hRim_m⟩ := hSubProps m
    refine ⟨U, hU_mem, ?_⟩
    rw [(hZW_succ m).1]
    exact hSeg_U

  obtain ⟨lidTris2D, Φ_star, hLidDet, hLidDisj, hLidCover, hLidTri,
    _hContStar, hInjStar, hImgStar, _hBdryStar, hChord⟩ :=
    fc1ls_sector_homeo_and_clipped_lid fc1c_common_tri_refinement_2d N_sd tris_lid sqTris Φ q_ctr
      (cut2cwStarSectors q_ctr P_rim) ρ D_lid M_sub W Z
      hSqTris hContΦ hInjΦ hImgΦ hTriΦ hBdryΦ (by omega)
      hSqFan hSqInter hNorm_sq hDomDet hSecGauge_dom
      (hDLid_union.trans hDomUnion) hDomInter hSeg_sq

  have hPhiRim : ∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
              β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin N_sd → ℝ) +
        β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin N_sd → ℝ) := by
    intro r β hβ
    let r_c : Fin cyc_lid.length := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hLenP⟩
    obtain ⟨m, hθ_lo_r, hθ_hi_r, hθ_lo_β, hθ_hi_β⟩ := hBetaLookup r_c β hβ
    have ht_lo_Icc : tCut m.castSucc ∈ Set.Icc (0 : ℝ) 1 := htCut_Icc m.castSucc
    have ht_hi_Icc : tCut m.succ ∈ Set.Icc (0 : ℝ) 1 := htCut_Icc m.succ
    have ht_lt : tCut m.castSucc < tCut m.succ := hStrictCut Fin.castSucc_lt_succ
    have hθ_lt : θ (tCut m.castSucc) < θ (tCut m.succ) := hStrictθ ht_lo_Icc ht_hi_Icc ht_lt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hu₀_Icc_c : θ (tCut m.castSucc) ∈
        Set.Icc ((r_c.val : ℝ) / (cyc_lid.length : ℝ)) (((r_c.val : ℝ) + 1) / (cyc_lid.length : ℝ)) :=
      ⟨hθ_lo_r, le_trans (le_of_lt hθ_lt) hθ_hi_r⟩
    have hu₁_Icc_c : θ (tCut m.succ) ∈
        Set.Icc ((r_c.val : ℝ) / (cyc_lid.length : ℝ)) (((r_c.val : ℝ) + 1) / (cyc_lid.length : ℝ)) :=
      ⟨le_trans hθ_lo_r (le_of_lt hθ_lt), hθ_hi_r⟩
    have hu₀_Icc_P : θ (tCut m.castSucc) ∈
        Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)) := by
      simpa only [r_c, hLen_cast] using hu₀_Icc_c
    have hu₁_Icc_P : θ (tCut m.succ) ∈
        Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)) := by
      simpa only [r_c, hLen_cast] using hu₁_Icc_c
    let γ₀ : ℝ := (M : ℝ) * θ (tCut m.castSucc) - (r.val : ℝ)
    let γ₁ : ℝ := (M : ℝ) * θ (tCut m.succ) - (r.val : ℝ)
    have hγ_diff_pos : 0 < γ₁ - γ₀ := by
      have heq : γ₁ - γ₀ = (M : ℝ) * (θ (tCut m.succ) - θ (tCut m.castSucc)) := by
        dsimp only [γ₀, γ₁]; ring
      rw [heq]; exact mul_pos hM_pos (sub_pos.mpr hθ_lt)
    have hγ_diff_ne : γ₁ - γ₀ ≠ 0 := ne_of_gt hγ_diff_pos
    have hβ_ge_γ₀ : γ₀ ≤ β := by
      have hmul := mul_le_mul_of_nonneg_left hθ_lo_β (le_of_lt hM_pos)
      have hrhs : (M : ℝ) * (((r_c.val : ℝ) + β) / (cyc_lid.length : ℝ)) = (r.val : ℝ) + β := by
        dsimp only [r_c]; rw [hLen_cast]; field_simp
      dsimp only [γ₀]; linarith
    have hβ_le_γ₁ : β ≤ γ₁ := by
      have hmul := mul_le_mul_of_nonneg_left hθ_hi_β (le_of_lt hM_pos)
      have hlhs : (M : ℝ) * (((r_c.val : ℝ) + β) / (cyc_lid.length : ℝ)) = (r.val : ℝ) + β := by
        dsimp only [r_c]; rw [hLen_cast]; field_simp
      dsimp only [γ₁]; linarith
    let δ_c : ℝ := (β - γ₀) / (γ₁ - γ₀)
    have hδ0 : 0 ≤ δ_c := div_nonneg (by linarith) (le_of_lt hγ_diff_pos)
    have h1δ_eq : 1 - δ_c = (γ₁ - β) / (γ₁ - γ₀) := by dsimp only [δ_c]; field_simp; ring
    have hδ1 : δ_c ≤ 1 := by
      have h1δ_nonneg : 0 ≤ 1 - δ_c := by
        rw [h1δ_eq]; exact div_nonneg (by linarith) (le_of_lt hγ_diff_pos)
      linarith
    have hδ_Icc : δ_c ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
    have hw_coeff1 : (1 - δ_c) * (1 - γ₀) + δ_c * (1 - γ₁) = 1 - β := by
      dsimp only [δ_c]; field_simp; ring
    have hw_coeff2 : (1 - δ_c) * γ₀ + δ_c * γ₁ = β := by
      dsimp only [δ_c]; field_simp; ring
    let nxt : Fin M_sub := ⟨(m.val + 1) % M_sub, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    have hWm : W m =
        (1 - γ₀) • (P_rim[r.val]'r.isLt) +
        γ₀ • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) :=
      hPoly2DSeg r (θ (tCut m.castSucc)) hu₀_Icc_P
    have hWnxt : W nxt =
        (1 - γ₁) • (P_rim[r.val]'r.isLt) +
        γ₁ • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
      dsimp only [nxt]; rw [(hZW_succ m).2]; exact hPoly2DSeg r (θ (tCut m.succ)) hu₁_Icc_P
    have hDomPt :
        (1 - β) • (P_rim[r.val]'r.isLt) +
        β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
        (1 - δ_c) • W m + δ_c • W nxt := by
      rw [hWm, hWnxt]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination -hw_coeff1 * (P_rim[r.val]'r.isLt).1 -
          hw_coeff2 * (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))).1
      · linear_combination -hw_coeff1 * (P_rim[r.val]'r.isLt).2 -
          hw_coeff2 * (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))).2
    have hΦZm : Φ (Z m) =
        (1 - γ₀) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin N_sd → ℝ) +
        γ₀ • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin N_sd → ℝ) := by
      dsimp only [Z]
      rw [hPerimΦ (tCut m.castSucc) ht_lo_Icc]
      have hseg := hLoopSeg r_c (θ (tCut m.castSucc)) hu₀_Icc_c
      dsimp only [r_c] at hseg; rw [hLen_cast] at hseg; exact hseg
    have hΦZnxt : Φ (Z nxt) =
        (1 - γ₁) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin N_sd → ℝ) +
        γ₁ • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin N_sd → ℝ) := by
      dsimp only [nxt]
      rw [(hZW_succ m).1, hPerimΦ (tCut m.succ) ht_hi_Icc]
      have hseg := hLoopSeg r_c (θ (tCut m.succ)) hu₁_Icc_c
      dsimp only [r_c] at hseg; rw [hLen_cast] at hseg; exact hseg
    rw [hDomPt]; dsimp only [nxt]; rw [hChord m δ_c hδ_Icc]
    change (1 - δ_c) • Φ (Z m) + δ_c • Φ (Z nxt) = _
    rw [hΦZm, hΦZnxt]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      hw_coeff1 * (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin N_sd → ℝ) j +
      hw_coeff2 * (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin N_sd → ℝ) j

  
  let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
  let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) (pFund u) vMap (usOf u) Q_u
    (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
    (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) isInt
  let Ψ_cup := cut2cwCupMap (vMap u) (pFund u) D_lid Ψ_lid wallRecs
  let cupTets := cut2cwCupTets (pFund u) lidTris2D wallRecs

  obtain ⟨hC1, hC2, hC3, hC4, hC6_and_bary, hWallEq, hTauEq, hC9, hC10, hC11⟩ :=
    cut2cw_slanted_cone_partition_and_affinity W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry bChainOf u b cyc_lid lidTris2D Φ_star
      hExc hStarSys hChains hCyc_int hCyc_bdry hLenP
      hLidDet hLidDisj hLidCover
      (fun d hd => ⟨(hLidTri d hd).2.1, (hLidTri d hd).2.2.2⟩)
      hPhiRim

  obtain ⟨hC5, hC7, hC8, hC12⟩ :=
    cut2cw_cup_bijection_and_wall_ties W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁
      T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂
      h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry bChainOf u b cyc_lid lidTris2D Φ_star
      hExc hStarSys hFlagUniq hChains hDisk_lid hCyc_lid hCyc_int hCyc_bdry hLidImg hLidInj
      hLenP hLidCover hInjStar hImgStar
      (fun d hd => (hLidTri d hd).2.2.2)
      hPhiRim hC1
      (fun T hT => ⟨(hC2 T hT).1, (hC6_and_bary T hT).2⟩)
      hWallEq hTauEq hC9

  exact ⟨Ψ_cup, cupTets, hC1, hC2, hC3, hC4, hC5,
    fun T hT => (hC6_and_bary T hT).1, hC7, hC8, hC9, hC10, hC11, hC12⟩


theorem cut2c_collar_boxes_pa_charts : ∀ {n_amb : ℕ} (c₁ δ s₂ : ℝ)
      (F_slab_neg F_slab_pos F_cup_pos F_cup_neg : R3 → (Fin n_amb → ℝ))
      (tets_pos tets_neg : List Tet3),
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      3 / 8 < c₁ → c₁ < 7 / 16 → 0 < δ → δ < 1 / 32 → (s₂ = 1 ∨ s₂ = -1) →
      IsZHChartPAOn B_slab_neg F_slab_neg →
      IsZHChartPAOn B_slab_pos F_slab_pos →
      (∀ x₀ ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), ∀ x₂ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        F_slab_pos (BraidClosure.mkR3 x₀ (-1 / 2) x₂) =
          F_slab_pos (BraidClosure.mkR3 x₀ (1 / 2) x₂)) →
      (∀ x₀ ∈ Set.Icc (-(1 / 4 : ℝ)) (-1 / 8), ∀ x₂ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        F_slab_neg (BraidClosure.mkR3 x₀ (-1 / 2) x₂) =
          F_slab_neg (BraidClosure.mkR3 x₀ (1 / 2) x₂)) →
      ContinuousOn F_cup_pos cut2cBStdCol →
      (∀ T ∈ tets_pos, 0 < tetDet T) →
      (∀ i j : Fin tets_pos.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets_pos[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets_pos[j.val]'j.isLt))))) →
      (∀ u ∈ cut2cBStdCol, ∃ T ∈ tets_pos, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets_pos, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F_cup_pos A (cut2cBStdCol ∩ polyCellSet (tetCell T))) →
      ContinuousOn F_cup_neg cut2cBStdCol →
      (∀ T ∈ tets_neg, 0 < tetDet T) →
      (∀ i j : Fin tets_neg.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets_neg[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets_neg[j.val]'j.isLt))))) →
      (∀ u ∈ cut2cBStdCol, ∃ T ∈ tets_neg, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets_neg, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F_cup_neg A (cut2cBStdCol ∩ polyCellSet (tetCell T))) →
      (∃ G_0 : R3 → (Fin n_amb → ℝ),
        IsZHChartPAOn (wtColBox 0) G_0 ∧
        ∀ x ∈ wtColBox 0, ∃ y ∈ B_slab_pos,
          torus3Proj y = (QuotientAddGroup.mk (x 0),
            QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
            QuotientAddGroup.mk (s₂ * x 2)) ∧
          G_0 x = F_slab_pos y) ∧
      (∃ G_1 : R3 → (Fin n_amb → ℝ),
        IsZHChartPAOn (wtColBox 1) G_1 ∧
        ∀ x ∈ wtColBox 1, ∃ y ∈ B_slab_neg,
          torus3Proj y = (QuotientAddGroup.mk (x 0),
            QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
            QuotientAddGroup.mk (s₂ * x 2)) ∧
          G_1 x = F_slab_neg y) ∧
      IsZHChartPAOn (wtColBox 2) (F_cup_pos ∘ cut2cAffColPos) ∧
      IsZHChartPAOn (wtColBox 3) (F_cup_neg ∘ cut2cAffColNeg) :=
by
  intro n_amb c₁ δ s₂ F_slab_neg F_slab_pos F_cup_pos F_cup_neg tets_pos tets_neg
  intro B_slab_neg B_slab_pos
  intro hc1_lo hc1_hi hδ_pos hδ_hi hs₂
  intro hPA_neg hPA_pos hSeam_pos hSeam_neg
  intro hCont_cup_pos _hDet_pos hDisj_pos hCov_pos hAff_pos
  intro hCont_cup_neg _hDet_neg hDisj_neg hCov_neg hAff_neg

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ h0 h1 h2
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [h0, h1, h2]

  have hInnerMkR3 : ∀ (a₀ a₁ a₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) x = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 := by
    intro a₀ a₁ a₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [boxPolyCell, polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInnerMkR3, closedBox3]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        exact ⟨by linarith, by linarith⟩
    · intro hx
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, Set.mem_setOf_eq, Set.mem_inter_iff, List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) :=
    fun a b => hBoxCellSet a b ▸ hClosedCell (boxPolyCell a b)

  have hClosedUnion : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H rest ih =>
      have hEq : {x : R3 | ∃ H' ∈ (H :: rest), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
        ext x; simp [exists_or]
      rw [hEq]; exact (hClosedCell H).union ih

  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)

  have hIntBox : ∀ a b : R3, interior (closedBox3 a b) = openBox3 a b := by
    intro a b
    apply Set.Subset.antisymm
    · intro x hx i
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let e_i : R3 :=
        if i = 0 then BraidClosure.mkR3 (ε / 2) 0 0
        else if i = 1 then BraidClosure.mkR3 0 (ε / 2) 0
        else BraidClosure.mkR3 0 0 (ε / 2)
      have he_norm_sq : ‖e_i‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e_i, Fin.sum_univ_three]
        fin_cases i <;> simp [e_i, BraidClosure.mkR3, Real.norm_eq_abs, abs_of_pos hε_pos]
      have he_norm : ‖e_i‖ = ε / 2 := by
        have hnn : 0 ≤ ‖e_i‖ := norm_nonneg e_i
        nlinarith
      have hplus_in : x + e_i ∈ closedBox3 a b := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]
        linarith
      have hminus_in : x - e_i ∈ closedBox3 a b := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]
        linarith
      have hp := (hplus_in i).2
      have hm := (hminus_in i).1
      have hei_val : e_i i = ε / 2 := by
        fin_cases i <;> simp [e_i, hMkR3_0, hMkR3_1, hMkR3_2]
      have hpi : (x + e_i) i = x i + ε / 2 := by
        simp [PiLp.add_apply, hei_val]
      have hmi : (x - e_i) i = x i - ε / 2 := by
        simp [PiLp.sub_apply, hei_val]
      rw [hpi] at hp
      rw [hmi] at hm
      exact ⟨by linarith, by linarith⟩
    · exact interior_maximal
        (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩)
        (hOpenBox a b)

  have hBoxClosure : ∀ {a b : R3},
      (∀ i : Fin 3, a i < b i) → closedBox3 a b ⊆ closure (openBox3 a b) := by
    intro a b hab u hu
    rw [Metric.mem_closure_iff]
    intro ε hε_pos
    let c_mid : R3 := (1 / 2 : ℝ) • (a + b)
    let D : ℝ := 2 * (‖u - c_mid‖ + 1)
    have hnorm_nn : 0 ≤ ‖u - c_mid‖ := norm_nonneg _
    have hD_pos : 0 < D := by dsimp [D]; linarith
    have hdiv_pos : 0 < ε / D := div_pos hε_pos hD_pos
    let θ : ℝ := min (1 / 2 : ℝ) (ε / D)
    have hθ_pos : 0 < θ := lt_min (by norm_num) hdiv_pos
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_div : θ ≤ ε / D := min_le_right _ _
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    let y : R3 := (1 - θ) • u + θ • c_mid
    refine ⟨y, ?_, ?_⟩
    · intro i
      have hui := hu i
      have habi := hab i
      have hyi : y i = (1 - θ) * u i + θ * ((1 / 2 : ℝ) * (a i + b i)) := by
        simp [y, c_mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hyi]
      have h1 : (1 - θ) * a i ≤ (1 - θ) * u i := mul_le_mul_of_nonneg_left hui.1 h1θ_nn
      have h2 : (1 - θ) * u i ≤ (1 - θ) * b i := mul_le_mul_of_nonneg_left hui.2 h1θ_nn
      have h3 : θ * a i < θ * ((1 / 2 : ℝ) * (a i + b i)) :=
        mul_lt_mul_of_pos_left (by linarith) hθ_pos
      have h4 : θ * ((1 / 2 : ℝ) * (a i + b i)) < θ * b i :=
        mul_lt_mul_of_pos_left (by linarith) hθ_pos
      exact ⟨by linarith, by linarith⟩
    · have huy : u - y = θ • (u - c_mid) := by
        ext i
        simp [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [dist_eq_norm, huy, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
      have hle1 : θ * ‖u - c_mid‖ ≤ (ε / D) * ‖u - c_mid‖ :=
        mul_le_mul_of_nonneg_right hθ_div hnorm_nn
      have hltD : ‖u - c_mid‖ < D := by dsimp [D]; linarith
      have hlt2 : (ε / D) * ‖u - c_mid‖ < (ε / D) * D :=
        mul_lt_mul_of_pos_left hltD hdiv_pos
      have hDD : (ε / D) * D = ε := div_mul_cancel₀ ε (ne_of_gt hD_pos)
      linarith

  have hEmptyIntUnion : ∀ {S T : Set R3},
      IsClosed S → interior S = ∅ → interior T = ∅ → interior (S ∪ T) = ∅ := by
    intro S T hClS hIntS hIntT
    have hDiffEmpty : interior (S ∪ T) \ S ⊆ ∅ := by
      rw [← hIntT]
      refine interior_maximal (fun x hx => ?_) (isOpen_interior.sdiff hClS)
      rcases interior_subset hx.1 with hxS | hxT
      · exact False.elim (hx.2 hxS)
      · exact hxT
    have hSubS : interior (S ∪ T) ⊆ S := by
      intro x hx
      by_contra hxS
      exact hDiffEmpty ⟨hx, hxS⟩
    exact Set.subset_empty_iff.mp (hIntS ▸ interior_maximal hSubS isOpen_interior)

  have hEmptyIntList : ∀ (L : List PolyCell3),
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L hL
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact interior_empty
    | cons H rest ih =>
      have hEq : {x : R3 | ∃ H' ∈ (H :: rest), x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
        ext x; simp [exists_or]
      rw [hEq]
      exact hEmptyIntUnion (hClosedCell H)
        (hL H (List.mem_cons_self ..))
        (ih (fun H' hH' => hL H' (List.mem_cons_of_mem H hH')))

  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))

  have hBoxClipFromCover : ∀ {a b : R3} (hab : ∀ i : Fin 3, a i < b i)
      {G : R3 → (Fin n_amb → ℝ)} (hCont : ContinuousOn G (closedBox3 a b))
      (cells_raw : List PolyCell3)
      (hDisj_raw : ∀ i j : Fin cells_raw.length, i ≠ j →
        DisjInt (cells_raw[i.val]'i.isLt) (cells_raw[j.val]'j.isLt))
      (hCov_raw : ∀ u ∈ closedBox3 a b, ∃ H ∈ cells_raw, u ∈ polyCellSet H)
      (hAff_raw : ∀ H ∈ cells_raw, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn G A (closedBox3 a b ∩ polyCellSet H)),
      IsZHChartPAOn (closedBox3 a b) G := by
    intro a b hab G hCont cells_raw hDisj_raw hCov_raw hAff_raw
    let B := closedBox3 a b
    let clipH : PolyCell3 → PolyCell3 := fun H => boxPolyCell a b ++ H
    have hClipSet : ∀ H : PolyCell3, polyCellSet (clipH H) = B ∩ polyCellSet H := by
      intro H
      dsimp [clipH, B]
      rw [hCellAppend, hBoxCellSet]
    let clipped : List PolyCell3 := cells_raw.map clipH
    let isGood : PolyCell3 → Bool :=
      fun H => @decide ((interior (polyCellSet H)).Nonempty) (Classical.propDecidable _)
    let goodCells : List PolyCell3 := clipped.filter isGood
    let badCells : List PolyCell3 := clipped.filter (fun H => !isGood H)
    have hPairwiseClipped : List.Pairwise DisjInt clipped := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hlen : clipped.length = cells_raw.length := List.length_map ..
      have hi' : i < cells_raw.length := hlen ▸ hi
      have hj' : j < cells_raw.length := hlen ▸ hj
      have hne : (⟨i, hi'⟩ : Fin cells_raw.length) ≠ ⟨j, hj'⟩ :=
        fun h => Nat.ne_of_lt hij (Fin.mk.inj h)
      have hget_i : clipped[i]'hi = clipH (cells_raw[i]'hi') := List.getElem_map ..
      have hget_j : clipped[j]'hj = clipH (cells_raw[j]'hj') := List.getElem_map ..
      rw [hget_i, hget_j]
      refine (hDisj_raw ⟨i, hi'⟩ ⟨j, hj'⟩ hne).mono ?_ ?_
      · exact interior_mono (by rw [hClipSet]; exact Set.inter_subset_right)
      · exact interior_mono (by rw [hClipSet]; exact Set.inter_subset_right)
    have hPairwiseGood : List.Pairwise DisjInt goodCells :=
      hPairwiseClipped.filter isGood
    let F_good : Set R3 := {u : R3 | ∃ H ∈ goodCells, u ∈ polyCellSet H}
    let F_bad : Set R3 := {u : R3 | ∃ H ∈ badCells, u ∈ polyCellSet H}
    have hIntBad : interior F_bad = ∅ := by
      refine hEmptyIntList badCells (fun H' hH' => ?_)
      have hfilt := List.mem_filter.mp hH'
      have hnot : ¬ (interior (polyCellSet H')).Nonempty := by
        intro hne
        have htrue : isGood H' = true :=
          @decide_eq_true _ (Classical.propDecidable _) hne
        rw [htrue] at hfilt
        exact Bool.false_ne_true hfilt.2
      exact Set.not_nonempty_iff_eq_empty.mp hnot
    have hCovBoth : B ⊆ F_good ∪ F_bad := by
      intro u hu
      obtain ⟨H, hH, huH⟩ := hCov_raw u hu
      have hMemClipped : clipH H ∈ clipped := List.mem_map_of_mem hH
      have huClip : u ∈ polyCellSet (clipH H) := by
        rw [hClipSet]; exact ⟨hu, huH⟩
      cases hb : isGood (clipH H)
      · right
        exact ⟨clipH H, List.mem_filter.mpr ⟨hMemClipped, by simp [hb]⟩, huClip⟩
      · left
        exact ⟨clipH H, List.mem_filter.mpr ⟨hMemClipped, hb⟩, huClip⟩
    have hOpenSubGood : openBox3 a b ⊆ F_good := by
      have hDiffEmpty : openBox3 a b \ F_good ⊆ ∅ := by
        rw [← hIntBad]
        refine interior_maximal (fun x hx => ?_)
          ((hOpenBox a b).sdiff (hClosedUnion goodCells))
        have hxB : x ∈ B := fun i => ⟨le_of_lt (hx.1 i).1, le_of_lt (hx.1 i).2⟩
        rcases hCovBoth hxB with hxG | hxBad
        · exact False.elim (hx.2 hxG)
        · exact hxBad
      intro x hx
      by_contra hxG
      exact hDiffEmpty ⟨hx, hxG⟩
    have hB_eq_Fgood : B = F_good := by
      apply Set.Subset.antisymm
      · exact (hBoxClosure hab).trans (closure_minimal hOpenSubGood (hClosedUnion goodCells))
      · rintro u ⟨H', hH', huH'⟩
        rcases List.mem_map.mp (List.mem_filter.mp hH').1 with ⟨H, _, rfl⟩
        rw [hClipSet] at huH'
        exact huH'.1
    refine ⟨hCont, goodCells, ⟨?_, ?_, hB_eq_Fgood⟩, ?_⟩
    · intro H' hH'
      exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hH').2
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact List.pairwise_iff_getElem.mp hPairwiseGood i.val j.val i.isLt j.isLt hlt
      · exact False.elim (hij (Fin.ext heq))
      · exact (List.pairwise_iff_getElem.mp hPairwiseGood j.val i.val j.isLt i.isLt hgt).symm
    · intro H' hH'
      rcases List.mem_map.mp (List.mem_filter.mp hH').1 with ⟨H, hH, rfl⟩
      obtain ⟨A, hA⟩ := hAff_raw H hH
      exact ⟨A, by rwa [hClipSet]⟩

  have hPullbackCellSet : ∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
      polyCellSet (H.map (pullbackPlane3 M)) = M ⁻¹' polyCellSet H := by
    intro M H
    ext x
    simp only [polyCellSet, Set.mem_preimage, Set.mem_setOf_eq, List.forall_mem_map]
    refine forall₂_congr fun p _ => ?_
    have hMx : M x = M.linear x + M 0 := by
      simpa [vadd_eq_add] using M.map_vadd (0 : R3) x
    unfold pullbackPlane3
    dsimp only
    rw [LinearMap.adjoint_inner_left M.linear x p.1, hMx, inner_add_right]
    constructor <;> intro h <;> linarith

  have hPullbackCellInt : ∀ (M : R3 →ᵃ[ℝ] R3) (M_inv : R3 → R3),
      Continuous M_inv →
      (∀ x : R3, M_inv (M x) = x) →
      (∀ y : R3, M (M_inv y) = y) →
      ∀ H : PolyCell3,
        interior (polyCellSet (H.map (pullbackPlane3 M))) = M ⁻¹' interior (polyCellSet H) := by
    intro M M_inv hContInv hLeft hRight H
    let eM : R3 ≃ₜ R3 := {
      toFun := M
      invFun := M_inv
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := M.continuous_of_finiteDimensional
      continuous_invFun := hContInv
    }
    rw [hPullbackCellSet M H]
    exact (eM.preimage_interior (polyCellSet H)).symm

  have hPullbackPA : ∀ {Y D : Set R3} {F : R3 → (Fin n_amb → ℝ)}
      (M : R3 →ᵃ[ℝ] R3) (M_inv : R3 → R3),
      Continuous M_inv →
      (∀ x : R3, M_inv (M x) = x) →
      (∀ y : R3, M (M_inv y) = y) →
      IsZHChartPAOn Y F →
      M ⁻¹' Y = D →
      IsZHChartPAOn D (F ∘ M) := by
    rintro Y D F M M_inv hContInv hLeft hRight ⟨hCont, cells, ⟨hNe, hDisj, hUnion⟩, hAff⟩ hPre
    let cells_D : List PolyCell3 := cells.map (fun H => H.map (pullbackPlane3 M))
    refine ⟨hCont.comp M.continuous_of_finiteDimensional.continuousOn
      (fun x hx => by rw [← hPre] at hx; exact hx),
      cells_D, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hPullbackCellInt M M_inv hContInv hLeft hRight H]
      obtain ⟨y₀, hy₀⟩ := hNe H hH
      exact ⟨M_inv y₀, by simpa [hRight y₀] using hy₀⟩
    · intro i j hij
      have hlen : cells_D.length = cells.length := List.length_map ..
      let i' : Fin cells.length := ⟨i.val, hlen ▸ i.isLt⟩
      let j' : Fin cells.length := ⟨j.val, hlen ▸ j.isLt⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hi_eq : cells_D[i.val] = (cells[i'.val]'i'.isLt).map (pullbackPlane3 M) :=
        List.getElem_map ..
      have hj_eq : cells_D[j.val] = (cells[j'.val]'j'.isLt).map (pullbackPlane3 M) :=
        List.getElem_map ..
      change Disjoint (interior (polyCellSet (cells_D[i.val]'i.isLt)))
        (interior (polyCellSet (cells_D[j.val]'j.isLt)))
      rw [hi_eq, hj_eq,
        hPullbackCellInt M M_inv hContInv hLeft hRight,
        hPullbackCellInt M M_inv hContInv hLeft hRight]
      exact (hDisj i' j' hij').preimage M
    · ext x
      rw [← hPre, Set.mem_preimage, hUnion]
      simp only [cells_D, Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨H, hH, hxH⟩
        exact ⟨H.map (pullbackPlane3 M), ⟨H, hH, rfl⟩,
          by rwa [hPullbackCellSet M H]⟩
      · rintro ⟨_, ⟨H, hH, rfl⟩, hxH⟩
        rw [hPullbackCellSet M H] at hxH
        exact ⟨H, hH, hxH⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨A, hA⟩ := hAff H hH
      refine ⟨A.comp M, fun x hx => ?_⟩
      rw [hPullbackCellSet M H] at hx
      exact hA hx

  have hSubBoxPullbackPA : ∀ {B_slab : Set R3} {F_slab : R3 → (Fin n_amb → ℝ)}
      {a_m b_m : R3} (hab_m : ∀ i : Fin 3, a_m i < b_m i)
      (M : R3 →ᵃ[ℝ] R3) (M_inv : R3 → R3),
      Continuous M_inv →
      (∀ x : R3, M_inv (M x) = x) →
      (∀ y : R3, M (M_inv y) = y) →
      IsZHChartPAOn B_slab F_slab →
      Set.MapsTo M (closedBox3 a_m b_m) B_slab →
      IsZHChartPAOn (closedBox3 a_m b_m) (F_slab ∘ M) := by
    rintro B_slab F_slab a_m b_m hab_m M M_inv hContInv hLeft hRight
      ⟨hCont, cells, ⟨_hNe, hDisj, hUnion⟩, hAff⟩ hMaps
    let cells_raw : List PolyCell3 := cells.map (fun H => H.map (pullbackPlane3 M))
    refine hBoxClipFromCover hab_m
      (hCont.comp M.continuous_of_finiteDimensional.continuousOn hMaps)
      cells_raw ?_ ?_ ?_
    · intro i j hij
      have hlen : cells_raw.length = cells.length := List.length_map ..
      let i' : Fin cells.length := ⟨i.val, hlen ▸ i.isLt⟩
      let j' : Fin cells.length := ⟨j.val, hlen ▸ j.isLt⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hi_eq : cells_raw[i.val]'i.isLt = (cells[i'.val]'i'.isLt).map (pullbackPlane3 M) :=
        List.getElem_map ..
      have hj_eq : cells_raw[j.val]'j.isLt = (cells[j'.val]'j'.isLt).map (pullbackPlane3 M) :=
        List.getElem_map ..
      dsimp [DisjInt]
      rw [hi_eq, hj_eq,
        hPullbackCellInt M M_inv hContInv hLeft hRight,
        hPullbackCellInt M M_inv hContInv hLeft hRight]
      exact (hDisj i' j' hij').preimage M
    · intro u hu
      have hMu : M u ∈ B_slab := hMaps hu
      rw [hUnion] at hMu
      obtain ⟨H, hH, hMuH⟩ := hMu
      exact ⟨H.map (pullbackPlane3 M), List.mem_map_of_mem hH,
        by rw [hPullbackCellSet M H]; exact hMuH⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨A, hA⟩ := hAff H hH
      refine ⟨A.comp M, fun x hx => ?_⟩
      have hxM : M x ∈ polyCellSet H := by
        have hx' := hx.2
        rwa [hPullbackCellSet M H] at hx'
      exact hA hxM

  have hHab_BStdCol : ∀ i : Fin 3,
      (BraidClosure.mkR3 (-1 / 8) (2 / 3) (-1 / 2)) i <
        (BraidClosure.mkR3 (1 / 8) 1 (1 / 2)) i := by
    intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> norm_num

  have hCupStdPA : ∀ (F_cup : R3 → (Fin n_amb → ℝ)) (tets : List Tet3),
      ContinuousOn F_cup cut2cBStdCol →
      (∀ i j : Fin tets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets[j.val]'j.isLt))))) →
      (∀ u ∈ cut2cBStdCol, ∃ T ∈ tets, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F_cup A (cut2cBStdCol ∩ polyCellSet (tetCell T))) →
      IsZHChartPAOn cut2cBStdCol F_cup := by
    intro F_cup tets hCont hDisj hCov hAff
    change IsZHChartPAOn
      (closedBox3 (BraidClosure.mkR3 (-1 / 8) (2 / 3) (-1 / 2)) (BraidClosure.mkR3 (1 / 8) 1 (1 / 2)))
      F_cup
    refine hBoxClipFromCover hHab_BStdCol hCont (tets.map tetCell) ?_ ?_ ?_
    · intro i j hij
      have hlen : (tets.map tetCell).length = tets.length := List.length_map ..
      let i' : Fin tets.length := ⟨i.val, hlen ▸ i.isLt⟩
      let j' : Fin tets.length := ⟨j.val, hlen ▸ j.isLt⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      dsimp [DisjInt]
      rw [List.getElem_map, List.getElem_map]
      exact hDisj i' j' hij'
    · intro u hu
      obtain ⟨T, hT, huT⟩ := hCov u hu
      exact ⟨tetCell T, List.mem_map_of_mem hT, huT⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact hAff T hT

  have hPA_cup_pos : IsZHChartPAOn cut2cBStdCol F_cup_pos :=
    hCupStdPA F_cup_pos tets_pos hCont_cup_pos hDisj_pos hCov_pos hAff_pos
  have hPA_cup_neg : IsZHChartPAOn cut2cBStdCol F_cup_neg :=
    hCupStdPA F_cup_neg tets_neg hCont_cup_neg hDisj_neg hCov_neg hAff_neg

  let affColPosInv : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) ((4 - 3 * u 1) / 8) (u 2)
  have hCont_affPosInv : Continuous affColPosInv :=
    hCont_mkR3 (hCont_coord 0)
      ((continuous_const.sub (continuous_const.mul (hCont_coord 1))).div_const _)
      (hCont_coord 2)
  have hLeft_affPos : ∀ x : R3, affColPosInv (cut2cAffColPos x) = x := by
    intro x; ext i
    fin_cases i <;> simp [affColPosInv, cut2cAffColPos, BraidClosure.mkR3] <;> ring
  have hRight_affPos : ∀ u : R3, cut2cAffColPos (affColPosInv u) = u := by
    intro u; ext i
    fin_cases i <;> simp [affColPosInv, cut2cAffColPos, BraidClosure.mkR3] <;> ring
  have hPre_affPos : cut2cAffColPos ⁻¹' cut2cBStdCol = wtColBox 2 := by
    ext x
    change (∀ i : Fin 3, (BraidClosure.mkR3 (-1 / 8) (2 / 3) (-1 / 2)) i ≤ (cut2cAffColPos x) i ∧
        (cut2cAffColPos x) i ≤ (BraidClosure.mkR3 (1 / 8) 1 (1 / 2)) i) ↔
      (∀ i : Fin 3, (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2)) i ≤ x i ∧
        x i ≤ (BraidClosure.mkR3 (1 / 8) (1 / 4) (1 / 2)) i)
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [cut2cAffColPos, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cut2cAffColPos, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        exact ⟨by linarith, by linarith⟩

  have hPA_wtCol2 : IsZHChartPAOn (wtColBox 2) (F_cup_pos ∘ cut2cAffColPos) :=
    hPullbackPA cut2cAffColPos affColPosInv hCont_affPosInv hLeft_affPos hRight_affPos
      hPA_cup_pos hPre_affPos

  let affColNegInv : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) ((3 * u 1 - 4) / 8) (u 2)
  have hCont_affNegInv : Continuous affColNegInv :=
    hCont_mkR3 (hCont_coord 0)
      (((continuous_const.mul (hCont_coord 1)).sub continuous_const).div_const _)
      (hCont_coord 2)
  have hLeft_affNeg : ∀ x : R3, affColNegInv (cut2cAffColNeg x) = x := by
    intro x; ext i
    fin_cases i <;> simp [affColNegInv, cut2cAffColNeg, BraidClosure.mkR3] <;> ring
  have hRight_affNeg : ∀ u : R3, cut2cAffColNeg (affColNegInv u) = u := by
    intro u; ext i
    fin_cases i <;> simp [affColNegInv, cut2cAffColNeg, BraidClosure.mkR3] <;> ring
  have hPre_affNeg : cut2cAffColNeg ⁻¹' cut2cBStdCol = wtColBox 3 := by
    ext x
    change (∀ i : Fin 3, (BraidClosure.mkR3 (-1 / 8) (2 / 3) (-1 / 2)) i ≤ (cut2cAffColNeg x) i ∧
        (cut2cAffColNeg x) i ≤ (BraidClosure.mkR3 (1 / 8) 1 (1 / 2)) i) ↔
      (∀ i : Fin 3, (BraidClosure.mkR3 (-1 / 8) (-1 / 4) (-1 / 2)) i ≤ x i ∧
        x i ≤ (BraidClosure.mkR3 (1 / 8) (-1 / 8) (1 / 2)) i)
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [cut2cAffColNeg, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cut2cAffColNeg, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        exact ⟨by linarith, by linarith⟩

  have hPA_wtCol3 : IsZHChartPAOn (wtColBox 3) (F_cup_neg ∘ cut2cAffColNeg) :=
    hPullbackPA cut2cAffColNeg affColNegInv hCont_affNegInv hLeft_affNeg hRight_affNeg
      hPA_cup_neg hPre_affNeg

  have hPACongr : ∀ {X : Set R3} {φ ψ : R3 → (Fin n_amb → ℝ)},
      IsZHChartPAOn X φ → Set.EqOn ψ φ X → IsZHChartPAOn X ψ := by
    rintro X φ ψ ⟨hCont, cells, hPart, hAff⟩ hEq
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨A, (hEq.mono (fun x hx => by rw [hPart.2.2]; exact ⟨H, hH, hx⟩)).trans hA⟩

  have hGlueAdjBox1 : ∀ {x0_lo x0_hi t_a t_b t_c : ℝ}
      (hab : t_a ≤ t_b) (hbc : t_b ≤ t_c)
      {G : R3 → (Fin n_amb → ℝ)},
      let B_ab := closedBox3 (BraidClosure.mkR3 x0_lo t_a (-1 / 2))
        (BraidClosure.mkR3 x0_hi t_b (1 / 2))
      let B_bc := closedBox3 (BraidClosure.mkR3 x0_lo t_b (-1 / 2))
        (BraidClosure.mkR3 x0_hi t_c (1 / 2))
      let B_ac := closedBox3 (BraidClosure.mkR3 x0_lo t_a (-1 / 2))
        (BraidClosure.mkR3 x0_hi t_c (1 / 2))
      IsZHChartPAOn B_ab G → IsZHChartPAOn B_bc G → IsZHChartPAOn B_ac G := by
    intro x0_lo x0_hi t_a t_b t_c hab hbc G B_ab B_bc B_ac
    rintro ⟨hCont1, L₁, ⟨hNe1, hDisj1, hU1⟩, hAff1⟩ ⟨hCont2, L₂, ⟨hNe2, hDisj2, hU2⟩, hAff2⟩
    have hBoxUnion : B_ab ∪ B_bc = B_ac := by
      ext x
      constructor
      · rintro (hx | hx) i
        · have hi := hx i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            B_ab, B_ac, closedBox3, hMkR3_0, hMkR3_1, hMkR3_2] at hi ⊢ <;>
            exact ⟨by linarith, by linarith⟩
        · have hi := hx i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            B_bc, B_ac, closedBox3, hMkR3_0, hMkR3_1, hMkR3_2] at hi ⊢ <;>
            exact ⟨by linarith, by linarith⟩
      · intro hx
        rcases le_total (x 1) t_b with hle | hge
        · left
          intro i; have hi := hx i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            B_ab, B_ac, closedBox3, hMkR3_0, hMkR3_1, hMkR3_2] at hi ⊢ <;>
            exact ⟨by linarith, by linarith⟩
        · right
          intro i; have hi := hx i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            B_bc, B_ac, closedBox3, hMkR3_0, hMkR3_1, hMkR3_2] at hi ⊢ <;>
            exact ⟨by linarith, by linarith⟩
    have hDisjIntBoxes : Disjoint (interior B_ab) (interior B_bc) := by
      dsimp [B_ab, B_bc]
      rw [hIntBox, hIntBox, Set.disjoint_left]
      intro x hx1 hx2
      have h1 := (hx1 1).2
      have h2 := (hx2 1).1
      simp only [hMkR3_1] at h1 h2
      linarith
    have hPW1 : List.Pairwise DisjInt L₁ :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        hDisj1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (Fin.mk.inj h))
    have hPW2 : List.Pairwise DisjInt L₂ :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        hDisj2 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (Fin.mk.inj h))
    have hPW12 : List.Pairwise DisjInt (L₁ ++ L₂) := by
      refine List.pairwise_append.mpr ⟨hPW1, hPW2, fun H₁ hH₁ H₂ hH₂ => ?_⟩
      have hSub1 : polyCellSet H₁ ⊆ B_ab := fun x hx => by rw [hU1]; exact ⟨H₁, hH₁, hx⟩
      have hSub2 : polyCellSet H₂ ⊆ B_bc := fun x hx => by rw [hU2]; exact ⟨H₂, hH₂, hx⟩
      exact hDisjIntBoxes.mono (interior_mono hSub1) (interior_mono hSub2)
    have hCont_ac : ContinuousOn G B_ac := by
      rw [← hBoxUnion]
      exact hCont1.union_of_isClosed hCont2 (hClosedBox _ _) (hClosedBox _ _)
    refine ⟨hCont_ac, L₁ ++ L₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hNe1 H h1
      · exact hNe2 H h2
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact List.pairwise_iff_getElem.mp hPW12 i.val j.val i.isLt j.isLt hlt
      · exact False.elim (hij (Fin.ext heq))
      · exact (List.pairwise_iff_getElem.mp hPW12 j.val i.val j.isLt i.isLt hgt).symm
    · rw [← hBoxUnion, hU1, hU2]
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append]
      exact ⟨fun h => h.elim (fun ⟨H, h1, hx⟩ => ⟨H, Or.inl h1, hx⟩)
          (fun ⟨H, h2, hx⟩ => ⟨H, Or.inr h2, hx⟩),
        fun ⟨H, h12, hx⟩ => h12.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
          (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hAff1 H h1
      · exact hAff2 H h2

  let m_mid : ℝ := 4 * (1 - 2 * δ)
  let m_side : ℝ := 8 * δ / 3
  have hm_mid_pos : 0 < m_mid := by dsimp [m_mid]; linarith
  have hm_side_pos : 0 < m_side := by dsimp [m_side]; linarith
  let x1_star : ℝ := -c₁ / m_mid
  have hx1_star_gt : -1 / 8 < x1_star := by
    dsimp [x1_star]
    rw [lt_div_iff₀ hm_mid_pos]
    dsimp [m_mid]; linarith
  have hx1_star_lt : x1_star < 1 / 8 := by
    dsimp [x1_star]
    rw [div_lt_iff₀ hm_mid_pos]
    dsimp [m_mid]; linarith

  let u1_1 : ℝ → ℝ := fun t => m_side * t + (c₁ + 4 * δ / 3)
  let u1_2 : ℝ → ℝ := fun t => m_mid * t + (c₁ + 1 / 2)
  let u1_3 : ℝ → ℝ := fun t => m_mid * t + (c₁ - 1 / 2)
  let u1_4 : ℝ → ℝ := fun t => m_side * t + (c₁ - 4 * δ / 3)

  have hu12_joint : u1_1 (-1 / 8) = u1_2 (-1 / 8) := by dsimp [u1_1, u1_2, m_side, m_mid]; ring
  have hu34_joint : u1_3 (1 / 8) = u1_4 (1 / 8) := by dsimp [u1_3, u1_4, m_side, m_mid]; ring
  have hu2_star : u1_2 x1_star = 1 / 2 := by
    dsimp [u1_2, x1_star]
    rw [mul_div_cancel₀ (-c₁) (ne_of_gt hm_mid_pos)]
    ring
  have hu3_star : u1_3 x1_star = -1 / 2 := by
    dsimp [u1_3, x1_star]
    rw [mul_div_cancel₀ (-c₁) (ne_of_gt hm_mid_pos)]
    ring

  have hu1_range : ∀ t : ℝ, -1 / 4 ≤ t → t ≤ -1 / 8 → -1 / 2 ≤ u1_1 t ∧ u1_1 t ≤ 1 / 2 := by
    intro t hlo hhi
    have h1 : m_side * (-1 / 4) ≤ m_side * t := mul_le_mul_of_nonneg_left hlo (le_of_lt hm_side_pos)
    have h2 : m_side * t ≤ m_side * (-1 / 8) := mul_le_mul_of_nonneg_left hhi (le_of_lt hm_side_pos)
    dsimp [u1_1, m_side] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩

  have hu2_range : ∀ t : ℝ, -1 / 8 ≤ t → t ≤ x1_star → -1 / 2 ≤ u1_2 t ∧ u1_2 t ≤ 1 / 2 := by
    intro t hlo hhi
    have h1 : m_mid * (-1 / 8) ≤ m_mid * t := mul_le_mul_of_nonneg_left hlo (le_of_lt hm_mid_pos)
    have h2 : m_mid * t ≤ m_mid * x1_star := mul_le_mul_of_nonneg_left hhi (le_of_lt hm_mid_pos)
    have hlo_val : u1_2 (-1 / 8) = c₁ + δ := by dsimp [u1_2, m_mid]; ring
    have h_u1 : u1_2 (-1 / 8) ≤ u1_2 t := by dsimp [u1_2]; linarith
    have h_u2 : u1_2 t ≤ u1_2 x1_star := by dsimp [u1_2]; linarith
    rw [hlo_val] at h_u1
    rw [hu2_star] at h_u2
    exact ⟨by linarith, h_u2⟩

  have hu3_range : ∀ t : ℝ, x1_star ≤ t → t ≤ 1 / 8 → -1 / 2 ≤ u1_3 t ∧ u1_3 t ≤ 1 / 2 := by
    intro t hlo hhi
    have h1 : m_mid * x1_star ≤ m_mid * t := mul_le_mul_of_nonneg_left hlo (le_of_lt hm_mid_pos)
    have h2 : m_mid * t ≤ m_mid * (1 / 8) := mul_le_mul_of_nonneg_left hhi (le_of_lt hm_mid_pos)
    have hhi_val : u1_3 (1 / 8) = c₁ - δ := by dsimp [u1_3, m_mid]; ring
    have h_u1 : u1_3 x1_star ≤ u1_3 t := by dsimp [u1_3]; linarith
    have h_u2 : u1_3 t ≤ u1_3 (1 / 8) := by dsimp [u1_3]; linarith
    rw [hu3_star] at h_u1
    rw [hhi_val] at h_u2
    exact ⟨h_u1, by linarith⟩

  have hu4_range : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 1 / 4 → -1 / 2 ≤ u1_4 t ∧ u1_4 t ≤ 1 / 2 := by
    intro t hlo hhi
    have h1 : m_side * (1 / 8) ≤ m_side * t := mul_le_mul_of_nonneg_left hlo (le_of_lt hm_side_pos)
    have h2 : m_side * t ≤ m_side * (1 / 4) := mul_le_mul_of_nonneg_left hhi (le_of_lt hm_side_pos)
    dsimp [u1_4, m_side] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩

  have hMkAddOne : ∀ s : ℝ,
      (QuotientAddGroup.mk (s + 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk s :=
    fun s => AddCircle.coe_add_period (1 : ℝ) s

  have hSig_mid : ∀ t : ℝ, -1 / 8 ≤ t → t ≤ 1 / 8 → cut2cSigma1 c₁ δ t = u1_3 t := by
    intro t hlo hhi
    have hfl : Int.floor (t + 1 / 8) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold cut2cSigma1
    rw [hfl]
    simp only [neg_zero, Int.cast_zero, add_zero, sub_zero, if_pos hhi]
    dsimp [u1_3, m_mid]; ring

  have hSig_I1 : ∀ t : ℝ, -1 / 4 ≤ t → t ≤ -1 / 8 →
      (QuotientAddGroup.mk (u1_1 t) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (cut2cSigma1 c₁ δ t) := by
    intro t hlo hhi
    suffices hEq : u1_1 t = cut2cSigma1 c₁ δ t + 1 by
      rw [hEq, hMkAddOne]
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · have hfl : Int.floor (t + 1 / 8) = -1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      unfold cut2cSigma1
      rw [hfl]
      have hgt : ¬ (t + ((-(-1 : ℤ) : ℤ) : ℝ) ≤ 1 / 8) := by push_cast; linarith
      rw [if_neg hgt]
      push_cast; dsimp [u1_1, m_side]; ring
    · rw [hSig_mid (-1 / 8) (by norm_num) (by norm_num)]
      dsimp [u1_1, u1_3, m_side, m_mid]; ring

  have hSig_I2 : ∀ t : ℝ, -1 / 8 ≤ t → t ≤ x1_star →
      (QuotientAddGroup.mk (u1_2 t) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (cut2cSigma1 c₁ δ t) := by
    intro t hlo hhi
    rw [hSig_mid t hlo (le_trans hhi (le_of_lt hx1_star_lt))]
    have hEq : u1_2 t = u1_3 t + 1 := by dsimp [u1_2, u1_3]; ring
    rw [hEq, hMkAddOne]

  have hSig_I3 : ∀ t : ℝ, x1_star ≤ t → t ≤ 1 / 8 →
      (QuotientAddGroup.mk (u1_3 t) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (cut2cSigma1 c₁ δ t) := by
    intro t hlo hhi
    rw [hSig_mid t (le_trans (le_of_lt hx1_star_gt) hlo) hhi]

  have hSig_I4 : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 1 / 4 →
      (QuotientAddGroup.mk (u1_4 t) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (cut2cSigma1 c₁ δ t) := by
    intro t hlo hhi
    suffices hEq : u1_4 t = cut2cSigma1 c₁ δ t by rw [hEq]
    rcases lt_or_eq_of_le hlo with hlt | hEq
    · have hfl : Int.floor (t + 1 / 8) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      unfold cut2cSigma1
      rw [hfl]
      have hgt : ¬ (t + ((-(0 : ℤ) : ℤ) : ℝ) ≤ 1 / 8) := by push_cast; linarith
      rw [if_neg hgt]
      push_cast; dsimp [u1_4, m_side]; ring
    · rw [← hEq, hSig_mid (1 / 8) (by norm_num) (by norm_num), hu34_joint]

  have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num

  have hs₂_range : ∀ z : ℝ, -1 / 2 ≤ z → z ≤ 1 / 2 → -1 / 2 ≤ s₂ * z ∧ s₂ * z ≤ 1 / 2 := by
    intro z h1 h2
    rcases hs₂ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

  let mkSlabAff : ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun α β => {
    toFun := fun x => BraidClosure.mkR3 (x 0) (α * x 1 + β) (s₂ * x 2)
    linear := {
      toFun := fun v => BraidClosure.mkR3 (v 0) (α * v 1) (s₂ * v 2)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    map_vadd' := fun p v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }

  let mkSlabAffInv : ℝ → ℝ → (R3 → R3) :=
    fun α β y => BraidClosure.mkR3 (y 0) ((y 1 - β) / α) (s₂ * y 2)

  have hCont_mkSlabInv : ∀ α β : ℝ, Continuous (mkSlabAffInv α β) := by
    intro α β
    exact hCont_mkR3 (hCont_coord 0)
      (((hCont_coord 1).sub continuous_const).div_const _)
      (continuous_const.mul (hCont_coord 2))

  have hLeft_mkSlab : ∀ {α : ℝ} (hα : α ≠ 0) (β : ℝ) (x : R3),
      mkSlabAffInv α β (mkSlabAff α β x) = x := by
    intro α hα β x; ext i
    fin_cases i
    · simp [mkSlabAffInv, mkSlabAff, BraidClosure.mkR3]
    · simp [mkSlabAffInv, mkSlabAff, BraidClosure.mkR3]
      field_simp
    · simp only [mkSlabAffInv, mkSlabAff, AffineMap.coe_mk, BraidClosure.mkR3,
        WithLp.ofLp_toLp, Fin.reduceFinMk, Fin.isValue]
      calc s₂ * (s₂ * x 2) = (s₂ * s₂) * x 2 := by ring
        _ = x 2 := by rw [hs₂_sq, one_mul]

  have hRight_mkSlab : ∀ {α : ℝ} (hα : α ≠ 0) (β : ℝ) (y : R3),
      mkSlabAff α β (mkSlabAffInv α β y) = y := by
    intro α hα β y; ext i
    fin_cases i
    · simp [mkSlabAffInv, mkSlabAff, BraidClosure.mkR3]
    · simp [mkSlabAffInv, mkSlabAff, BraidClosure.mkR3]
      field_simp; ring
    · simp only [mkSlabAffInv, mkSlabAff, AffineMap.coe_mk, BraidClosure.mkR3,
        WithLp.ofLp_toLp, Fin.reduceFinMk, Fin.isValue]
      calc s₂ * (s₂ * y 2) = (s₂ * s₂) * y 2 := by ring
        _ = y 2 := by rw [hs₂_sq, one_mul]

  let A₁ : R3 →ᵃ[ℝ] R3 := mkSlabAff m_side (c₁ + 4 * δ / 3)
  let A₂ : R3 →ᵃ[ℝ] R3 := mkSlabAff m_mid (c₁ + 1 / 2)
  let A₃ : R3 →ᵃ[ℝ] R3 := mkSlabAff m_mid (c₁ - 1 / 2)
  let A₄ : R3 →ᵃ[ℝ] R3 := mkSlabAff m_side (c₁ - 4 * δ / 3)

  have hSlabWrapPA : ∀ (x0_lo x0_hi X0_lo X0_hi : ℝ)
      (hx0_lt : x0_lo < x0_hi) (hX0_lo : X0_lo ≤ x0_lo) (hX0_hi : x0_hi ≤ X0_hi)
      (F_slab : R3 → (Fin n_amb → ℝ)),
      let B_slab := closedBox3 (BraidClosure.mkR3 X0_lo (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 X0_hi (1 / 2) (1 / 2))
      let B_col := closedBox3 (BraidClosure.mkR3 x0_lo (-1 / 4) (-1 / 2))
        (BraidClosure.mkR3 x0_hi (1 / 4) (1 / 2))
      IsZHChartPAOn B_slab F_slab →
      (∀ x₀ ∈ Set.Icc x0_lo x0_hi, ∀ y₂ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        F_slab (BraidClosure.mkR3 x₀ (-1 / 2) y₂) =
          F_slab (BraidClosure.mkR3 x₀ (1 / 2) y₂)) →
      ∃ G : R3 → (Fin n_amb → ℝ),
        IsZHChartPAOn B_col G ∧
        ∀ x ∈ B_col, ∃ y ∈ B_slab,
          torus3Proj y = (QuotientAddGroup.mk (x 0),
            QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
            QuotientAddGroup.mk (s₂ * x 2)) ∧
          G x = F_slab y := by
    intro x0_lo x0_hi X0_lo X0_hi hx0_lt hX0_lo hX0_hi F_slab B_slab B_col hPA_slab hSeam
    let B₁ := closedBox3 (BraidClosure.mkR3 x0_lo (-1 / 4) (-1 / 2))
      (BraidClosure.mkR3 x0_hi (-1 / 8) (1 / 2))
    let B₂ := closedBox3 (BraidClosure.mkR3 x0_lo (-1 / 8) (-1 / 2))
      (BraidClosure.mkR3 x0_hi x1_star (1 / 2))
    let B₃ := closedBox3 (BraidClosure.mkR3 x0_lo x1_star (-1 / 2))
      (BraidClosure.mkR3 x0_hi (1 / 8) (1 / 2))
    let B₄ := closedBox3 (BraidClosure.mkR3 x0_lo (1 / 8) (-1 / 2))
      (BraidClosure.mkR3 x0_hi (1 / 4) (1 / 2))
    have hHabSub : ∀ {t_lo t_hi : ℝ}, t_lo < t_hi →
        ∀ i : Fin 3, (BraidClosure.mkR3 x0_lo t_lo (-1 / 2)) i <
          (BraidClosure.mkR3 x0_hi t_hi (1 / 2)) i := by
      intro t_lo t_hi ht i
      fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> linarith
    have hMapsSub : ∀ {α β t_lo t_hi : ℝ},
        (∀ t : ℝ, t_lo ≤ t → t ≤ t_hi → -1 / 2 ≤ α * t + β ∧ α * t + β ≤ 1 / 2) →
        Set.MapsTo (mkSlabAff α β)
          (closedBox3 (BraidClosure.mkR3 x0_lo t_lo (-1 / 2))
            (BraidClosure.mkR3 x0_hi t_hi (1 / 2)))
          B_slab := by
      intro α β t_lo t_hi hRange x hx i
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at hx0 hx1 hx2
      have hu := hRange (x 1) hx1.1 hx1.2
      have hz := hs₂_range (x 2) hx2.1 hx2.2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        mkSlabAff, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        exact ⟨by linarith, by linarith⟩
    have hMaps₁ : Set.MapsTo A₁ B₁ B_slab := hMapsSub hu1_range
    have hMaps₂ : Set.MapsTo A₂ B₂ B_slab := hMapsSub hu2_range
    have hMaps₃ : Set.MapsTo A₃ B₃ B_slab := hMapsSub hu3_range
    have hMaps₄ : Set.MapsTo A₄ B₄ B_slab := hMapsSub hu4_range
    have hPA₁_raw : IsZHChartPAOn B₁ (F_slab ∘ A₁) :=
      hSubBoxPullbackPA (hHabSub (by norm_num)) A₁ (mkSlabAffInv m_side (c₁ + 4 * δ / 3))
        (hCont_mkSlabInv _ _) (hLeft_mkSlab (ne_of_gt hm_side_pos) _)
        (hRight_mkSlab (ne_of_gt hm_side_pos) _) hPA_slab hMaps₁
    have hPA₂_raw : IsZHChartPAOn B₂ (F_slab ∘ A₂) :=
      hSubBoxPullbackPA (hHabSub hx1_star_gt) A₂ (mkSlabAffInv m_mid (c₁ + 1 / 2))
        (hCont_mkSlabInv _ _) (hLeft_mkSlab (ne_of_gt hm_mid_pos) _)
        (hRight_mkSlab (ne_of_gt hm_mid_pos) _) hPA_slab hMaps₂
    have hPA₃_raw : IsZHChartPAOn B₃ (F_slab ∘ A₃) :=
      hSubBoxPullbackPA (hHabSub hx1_star_lt) A₃ (mkSlabAffInv m_mid (c₁ - 1 / 2))
        (hCont_mkSlabInv _ _) (hLeft_mkSlab (ne_of_gt hm_mid_pos) _)
        (hRight_mkSlab (ne_of_gt hm_mid_pos) _) hPA_slab hMaps₃
    have hPA₄_raw : IsZHChartPAOn B₄ (F_slab ∘ A₄) :=
      hSubBoxPullbackPA (hHabSub (by norm_num)) A₄ (mkSlabAffInv m_side (c₁ - 4 * δ / 3))
        (hCont_mkSlabInv _ _) (hLeft_mkSlab (ne_of_gt hm_side_pos) _)
        (hRight_mkSlab (ne_of_gt hm_side_pos) _) hPA_slab hMaps₄

    let G : R3 → (Fin n_amb → ℝ) := fun x =>
      @ite _ (x 1 ≤ -1 / 8) (Classical.propDecidable _) (F_slab (A₁ x))
        (@ite _ (x 1 ≤ x1_star) (Classical.propDecidable _) (F_slab (A₂ x))
          (@ite _ (x 1 ≤ 1 / 8) (Classical.propDecidable _) (F_slab (A₃ x))
            (F_slab (A₄ x))))

    have hEq₁ : Set.EqOn G (F_slab ∘ A₁) B₁ := by
      intro x hx
      have hx1 := hx 1; simp only [hMkR3_1] at hx1
      dsimp only [G, Function.comp]
      rw [if_pos hx1.2]

    have hEq₂ : Set.EqOn G (F_slab ∘ A₂) B₂ := by
      intro x hx
      have hx1 := hx 1; simp only [hMkR3_1] at hx1
      dsimp only [G, Function.comp]
      by_cases h1 : x 1 ≤ -1 / 8
      · rw [if_pos h1]
        have hx1_eq : x 1 = -1 / 8 := le_antisymm h1 hx1.1
        have hA_eq : A₁ x = A₂ x := by
          change BraidClosure.mkR3 (x 0) (u1_1 (x 1)) (s₂ * x 2) =
            BraidClosure.mkR3 (x 0) (u1_2 (x 1)) (s₂ * x 2)
          rw [hx1_eq, hu12_joint]
        rw [hA_eq]
      · rw [if_neg h1, if_pos hx1.2]

    have hEq₃ : Set.EqOn G (F_slab ∘ A₃) B₃ := by
      intro x hx
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at hx0 hx1 hx2
      have hnot1 : ¬ (x 1 ≤ -1 / 8) := by linarith [hx1.1, hx1_star_gt]
      dsimp only [G, Function.comp]
      rw [if_neg hnot1]
      by_cases h2 : x 1 ≤ x1_star
      · rw [if_pos h2]
        have hx1_eq : x 1 = x1_star := le_antisymm h2 hx1.1
        have hA₂_val : A₂ x = BraidClosure.mkR3 (x 0) (1 / 2) (s₂ * x 2) := by
          change BraidClosure.mkR3 (x 0) (u1_2 (x 1)) (s₂ * x 2) = _
          rw [hx1_eq, hu2_star]
        have hA₃_val : A₃ x = BraidClosure.mkR3 (x 0) (-1 / 2) (s₂ * x 2) := by
          change BraidClosure.mkR3 (x 0) (u1_3 (x 1)) (s₂ * x 2) = _
          rw [hx1_eq, hu3_star]
        have hz := hs₂_range (x 2) hx2.1 hx2.2
        rw [hA₂_val, hA₃_val]
        exact (hSeam (x 0) ⟨hx0.1, hx0.2⟩ (s₂ * x 2) ⟨by linarith [hz.1], hz.2⟩).symm
      · rw [if_neg h2, if_pos hx1.2]

    have hEq₄ : Set.EqOn G (F_slab ∘ A₄) B₄ := by
      intro x hx
      have hx1 := hx 1; simp only [hMkR3_1] at hx1
      have hnot1 : ¬ (x 1 ≤ -1 / 8) := by linarith [hx1.1]
      have hnot2 : ¬ (x 1 ≤ x1_star) := by linarith [hx1.1, hx1_star_lt]
      dsimp only [G, Function.comp]
      rw [if_neg hnot1, if_neg hnot2]
      by_cases h3 : x 1 ≤ 1 / 8
      · rw [if_pos h3]
        have hx1_eq : x 1 = 1 / 8 := le_antisymm h3 hx1.1
        have hA_eq : A₃ x = A₄ x := by
          change BraidClosure.mkR3 (x 0) (u1_3 (x 1)) (s₂ * x 2) =
            BraidClosure.mkR3 (x 0) (u1_4 (x 1)) (s₂ * x 2)
          rw [hx1_eq, hu34_joint]
        rw [hA_eq]
      · rw [if_neg h3]

    have hPA₁ : IsZHChartPAOn B₁ G := hPACongr hPA₁_raw hEq₁
    have hPA₂ : IsZHChartPAOn B₂ G := hPACongr hPA₂_raw hEq₂
    have hPA₃ : IsZHChartPAOn B₃ G := hPACongr hPA₃_raw hEq₃
    have hPA₄ : IsZHChartPAOn B₄ G := hPACongr hPA₄_raw hEq₄

    have hPA₁₂ := hGlueAdjBox1 (by norm_num : (-1 / 4 : ℝ) ≤ -1 / 8) (le_of_lt hx1_star_gt)
      hPA₁ hPA₂
    have hPA₁₂₃ := hGlueAdjBox1 (by linarith [hx1_star_gt] : (-1 / 4 : ℝ) ≤ x1_star)
      (le_of_lt hx1_star_lt) hPA₁₂ hPA₃
    have hPA_col : IsZHChartPAOn B_col G :=
      hGlueAdjBox1 (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
        hPA₁₂₃ hPA₄

    refine ⟨G, hPA_col, fun x hx => ?_⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    simp only [B_col, closedBox3, hMkR3_0, hMkR3_1, hMkR3_2] at hx0 hx1 hx2
    by_cases h1 : x 1 ≤ -1 / 8
    · have hx_B₁ : x ∈ B₁ := by
        intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
      refine ⟨A₁ x, hMaps₁ hx_B₁, ?_, hEq₁ hx_B₁⟩
      unfold torus3Proj
      change (QuotientAddGroup.mk ((A₁ x) 0), QuotientAddGroup.mk ((A₁ x) 1),
        QuotientAddGroup.mk ((A₁ x) 2)) = _
      simp only [A₁, mkSlabAff, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact hSig_I1 (x 1) hx1.1 h1
    · by_cases h2 : x 1 ≤ x1_star
      · have hx_B₂ : x ∈ B₂ := by
          intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;>
            exact ⟨by linarith, by linarith⟩
        refine ⟨A₂ x, hMaps₂ hx_B₂, ?_, hEq₂ hx_B₂⟩
        unfold torus3Proj
        change (QuotientAddGroup.mk ((A₂ x) 0), QuotientAddGroup.mk ((A₂ x) 1),
          QuotientAddGroup.mk ((A₂ x) 2)) = _
        simp only [A₂, mkSlabAff, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        exact hSig_I2 (x 1) (le_of_not_ge h1) h2
      · by_cases h3 : x 1 ≤ 1 / 8
        · have hx_B₃ : x ∈ B₃ := by
            intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;>
              exact ⟨by linarith, by linarith⟩
          refine ⟨A₃ x, hMaps₃ hx_B₃, ?_, hEq₃ hx_B₃⟩
          unfold torus3Proj
          change (QuotientAddGroup.mk ((A₃ x) 0), QuotientAddGroup.mk ((A₃ x) 1),
            QuotientAddGroup.mk ((A₃ x) 2)) = _
          simp only [A₃, mkSlabAff, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          exact hSig_I3 (x 1) (le_of_not_ge h2) h3
        · have hx_B₄ : x ∈ B₄ := by
            intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;>
              exact ⟨by linarith, by linarith⟩
          refine ⟨A₄ x, hMaps₄ hx_B₄, ?_, hEq₄ hx_B₄⟩
          unfold torus3Proj
          change (QuotientAddGroup.mk ((A₄ x) 0), QuotientAddGroup.mk ((A₄ x) 1),
            QuotientAddGroup.mk ((A₄ x) 2)) = _
          simp only [A₄, mkSlabAff, AffineMap.coe_mk, hMkR3_0, hMkR3_1, hMkR3_2]
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          exact hSig_I4 (x 1) (le_of_not_ge h3) hx1.2

  have hCol0 : ∃ G_0 : R3 → (Fin n_amb → ℝ),
      IsZHChartPAOn (wtColBox 0) G_0 ∧
      ∀ x ∈ wtColBox 0, ∃ y ∈ B_slab_pos,
        torus3Proj y = (QuotientAddGroup.mk (x 0),
          QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
          QuotientAddGroup.mk (s₂ * x 2)) ∧
        G_0 x = F_slab_pos y :=
    hSlabWrapPA (1 / 8) (1 / 4) (1 / 8) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) F_slab_pos hPA_pos hSeam_pos

  have hCol1 : ∃ G_1 : R3 → (Fin n_amb → ℝ),
      IsZHChartPAOn (wtColBox 1) G_1 ∧
      ∀ x ∈ wtColBox 1, ∃ y ∈ B_slab_neg,
        torus3Proj y = (QuotientAddGroup.mk (x 0),
          QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
          QuotientAddGroup.mk (s₂ * x 2)) ∧
        G_1 x = F_slab_neg y :=
    hSlabWrapPA (-1 / 4) (-1 / 8) (-1 / 2) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) F_slab_neg hPA_neg
      (fun x₀ hx₀ y₂ hy₂ => hSeam_neg x₀ ⟨by linarith [hx₀.1], hx₀.2⟩ y₂ hy₂)

  exact ⟨hCol0, hCol1, hPA_wtCol2, hPA_wtCol3⟩

