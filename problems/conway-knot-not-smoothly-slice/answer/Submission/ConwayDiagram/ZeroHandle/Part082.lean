import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part081

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tp_bary_sd_comb_and_links : ∀ (V : ℕ) (S : List (CombTri V)),
      IsClosedOriSurf2 V S →
      (S.map dTriFinset).Nodup →
      (V : ℤ) - ((combUndirEdges V S).card : ℤ) + (S.length : ℤ) = 0 →
      FC1TPBSdCombSpec V S :=
by
  intro V S hOri _hNodup hChi
  rcases hOri with ⟨hV_pos, hS_ne, _hS_nodup, hS_dist, hDE_nodup, hDE_rev, hS_links, hS_conn⟩
  let E_L : List (Fin V × Fin V) := fc1tpbUndirEdgeList S
  let V' : ℕ := fc1tpbSdNumVerts V S
  let S' : List (CombTri V') := fc1tpbSdTris S

  
  
  
  have hFlatMap_nil : ∀ {α β : Type} (l : List α) (g : α → List β),
      (∀ x ∈ l, g x = []) → l.flatMap g = [] := by
    intro α β l g hg
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, hg a List.mem_cons_self, List.nil_append]
      exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))

  have hFlatMap_single : ∀ {α β : Type} (l : List α) (hl : l.Nodup) (x : α) (hx : x ∈ l)
      (g : α → List β), (∀ y ∈ l, y ≠ x → g y = []) → l.flatMap g = g x := by
    intro α β l hl x hx g hzero
    induction l with
    | nil => cases hx
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hx with rfl | hxtl
      · rw [hFlatMap_nil tl g (fun y hy => hzero y (List.mem_cons_of_mem _ hy)
          (fun h => hl.1 (h ▸ hy))), List.append_nil]
      · rw [hzero a List.mem_cons_self (fun h => hl.1 (h ▸ hxtl)), List.nil_append]
        exact ih hl.2 hxtl (fun y hy hne => hzero y (List.mem_cons_of_mem _ hy) hne)

  have hFlatMap_two : ∀ {α β : Type} (l : List α) (hl : l.Nodup)
      (x₁ x₂ : α) (hx₁ : x₁ ∈ l) (hx₂ : x₂ ∈ l) (hne : x₁ ≠ x₂) (g : α → List β),
      (∀ y ∈ l, y ≠ x₁ → y ≠ x₂ → g y = []) → (l.flatMap g).Perm (g x₁ ++ g x₂) := by
    intro α β l hl x₁ x₂ hx₁ hx₂ hne g hzero
    induction l with
    | nil => cases hx₁
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons]
      by_cases ha1 : a = x₁
      · subst ha1
        have hx₂_tl : x₂ ∈ tl := by
          rcases List.mem_cons.mp hx₂ with rfl | hmem
          · exact absurd rfl hne
          · exact hmem
        have htl_eq : tl.flatMap g = g x₂ :=
          hFlatMap_single tl hl.2 x₂ hx₂_tl g (fun y hy hy₂ =>
            hzero y (List.mem_cons_of_mem _ hy) (fun hy₁ => hl.1 (hy₁ ▸ hy)) hy₂)
        rw [htl_eq]
      · by_cases ha2 : a = x₂
        · subst ha2
          have hx₁_tl : x₁ ∈ tl := by
            rcases List.mem_cons.mp hx₁ with rfl | hmem
            · exact absurd rfl hne.symm
            · exact hmem
          have htl_eq : tl.flatMap g = g x₁ :=
            hFlatMap_single tl hl.2 x₁ hx₁_tl g (fun y hy hy₁ =>
              hzero y (List.mem_cons_of_mem _ hy) hy₁ (fun hy₂ => hl.1 (hy₂ ▸ hy)))
          rw [htl_eq]
          exact List.perm_append_comm
        · rw [hzero a List.mem_cons_self ha1 ha2, List.nil_append]
          have hx₁_tl : x₁ ∈ tl := by
            rcases List.mem_cons.mp hx₁ with rfl | hmem
            · exact absurd rfl ha1
            · exact hmem
          have hx₂_tl : x₂ ∈ tl := by
            rcases List.mem_cons.mp hx₂ with rfl | hmem
            · exact absurd rfl ha2
            · exact hmem
          exact ih hl.2 hx₁_tl hx₂_tl (fun y hy h1 h2 =>
            hzero y (List.mem_cons_of_mem _ hy) h1 h2)

  have hNodup_append_disj : ∀ {γ : Type} {l₁ l₂ : List γ},
      (l₁ ++ l₂).Nodup → (∀ x ∈ l₁, x ∉ l₂) ∧ l₂.Nodup := by
    intro γ l₁ l₂ h
    induction l₁ with
    | nil => exact ⟨fun _ hx => False.elim (List.not_mem_nil hx), h⟩
    | cons c cs ih =>
      rw [List.cons_append, List.nodup_cons] at h
      obtain ⟨hc, hcs⟩ := h
      obtain ⟨hdisj, hl₂⟩ := ih hcs
      refine ⟨fun x hx hx₂ => ?_, hl₂⟩
      rcases List.mem_cons.mp hx with rfl | hxcs
      · exact hc (List.mem_append_right _ hx₂)
      · exact hdisj x hxcs hx₂

  have hNodup_flatMap_uniq : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup → (l.flatMap f).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, ∀ b : β, b ∈ f x → b ∈ f y → x = y := by
    intro α β l f hl hfl
    induction l with
    | nil => intro x hx; cases hx
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons] at hfl
      obtain ⟨hdisj, hfl_tl⟩ := hNodup_append_disj hfl
      intro x hx y hy b hbx hby
      rcases List.mem_cons.mp hx with hxa | hxtl
      · subst hxa
        rcases List.mem_cons.mp hy with hya | hytl
        · exact hya.symm
        · exact absurd (List.mem_flatMap.mpr ⟨y, hytl, hby⟩) (hdisj b hbx)
      · rcases List.mem_cons.mp hy with hya | hytl
        · subst hya
          exact absurd (List.mem_flatMap.mpr ⟨x, hxtl, hbx⟩) (hdisj b hby)
        · exact ih hl.2 hfl_tl x hxtl y hytl b hbx hby

  have hFilterMap_flatMap : ∀ {α β γ : Type} (l : List α) (g : α → List β) (f : β → Option γ),
      (l.flatMap g).filterMap f = l.flatMap (fun a => (g a).filterMap f) := by
    intro α β γ l g f
    induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.flatMap_cons, List.filterMap_append, ih]

  have hFlatMap_filter_eq : ∀ {α β : Type} (l : List α) (p : α → Bool) (g : α → List β),
      (∀ a ∈ l, p a = false → g a = []) → l.flatMap g = (l.filter p).flatMap g := by
    intro α β l p g hzero
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hzero a List.mem_cons_self hp, List.nil_append]
        exact ih (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
      · simp only [↓reduceIte, List.flatMap_cons]
        congr 1
        exact ih (fun x hx => hzero x (List.mem_cons_of_mem _ hx))

  have hPerm_flatMap_right : ∀ {α β : Type} {l₁ l₂ : List α},
      l₁.Perm l₂ → ∀ (g : α → List β), (l₁.flatMap g).Perm (l₂.flatMap g) := by
    intro α β l₁ l₂ hp
    induction hp with
    | nil => intro _; exact List.Perm.nil
    | cons x _ ih =>
      intro g
      simpa only [List.flatMap_cons] using List.Perm.append (List.Perm.refl (g x)) (ih g)
    | swap x y l =>
      intro g
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append List.perm_append_comm (List.Perm.refl (l.flatMap g))
    | trans _ _ ih₁ ih₂ =>
      intro g
      exact (ih₁ g).trans (ih₂ g)

  have hFlatMap_pair_len : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → β),
      (l.flatMap (fun a => [g₁ a, g₂ a])).length = 2 * l.length := by
    intro α β l g₁ g₂
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
      rw [ih]
      omega

  have hFlatMap_pair_get : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → β)
      (k : ℕ) (hk : k < l.length)
      (h0 : 2 * k < (l.flatMap (fun a => [g₁ a, g₂ a])).length)
      (h1 : 2 * k + 1 < (l.flatMap (fun a => [g₁ a, g₂ a])).length),
      (l.flatMap (fun a => [g₁ a, g₂ a]))[2 * k]'h0 = g₁ (l[k]'hk) ∧
      (l.flatMap (fun a => [g₁ a, g₂ a]))[2 * k + 1]'h1 = g₂ (l[k]'hk) := by
    intro α β l g₁ g₂
    induction l with
    | nil => intro k hk; cases hk
    | cons a tl ih =>
      intro k hk h0 h1
      cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k' =>
        have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
        have h0' : 2 * k' < (tl.flatMap (fun x => [g₁ x, g₂ x])).length := by
          rw [hFlatMap_pair_len]; omega
        have h1' : 2 * k' + 1 < (tl.flatMap (fun x => [g₁ x, g₂ x])).length := by
          rw [hFlatMap_pair_len]; omega
        have hrec := ih k' hk' h0' h1'
        refine ⟨?_, ?_⟩
        · change (g₁ a :: g₂ a :: tl.flatMap (fun x => [g₁ x, g₂ x]))[2 * k' + 2]'h0 =
            g₁ (tl[k']'hk')
          exact hrec.1
        · change (g₁ a :: g₂ a :: tl.flatMap (fun x => [g₁ x, g₂ x]))[(2 * k' + 1) + 2]'h1 =
            g₂ (tl[k']'hk')
          exact hrec.2

  
  
  
  have hUndirTwoMul : ∀ (nV : ℕ) (T : List (CombTri nV)),
      (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (combDirEdges T).Nodup →
      (∀ e ∈ combDirEdges T, (e.2, e.1) ∈ combDirEdges T) →
      2 * (combUndirEdges nV T).card = 3 * T.length := by
    intro nV T hDist hNod hRev
    have hLenDE_gen : ∀ L : List (CombTri nV), (combDirEdges L).length = 3 * L.length := by
      intro L
      unfold combDirEdges
      induction L with
      | nil => rfl
      | cons t tl ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
        rw [ih]
        omega
    have hLenDE : (combDirEdges T).length = 3 * T.length := hLenDE_gen T
    have hNeDE : ∀ e ∈ combDirEdges T, e.1 ≠ e.2 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
      rcases hDist t ht with ⟨h12, h23, h31⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl
      · exact h12
      · exact h23
      · exact h31
    let D : Finset (Fin nV × Fin nV) := (combDirEdges T).toFinset
    have hD_card : D.card = 3 * T.length :=
      (List.toFinset_card_of_nodup hNod).trans hLenDE
    have hPart :=
      Finset.card_filter_add_card_filter_not (s := D) (fun e : Fin nV × Fin nV => e.1 < e.2)
    have hBij :
        (D.filter (fun e : Fin nV × Fin nV => e.1 < e.2)).card =
        (D.filter (fun e : Fin nV × Fin nV => ¬ e.1 < e.2)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, hlt⟩
        refine Finset.mem_filter.mpr ⟨?_, lt_asymm hlt⟩
        exact List.mem_toFinset.mpr (hRev e (List.mem_toFinset.mp heD))
      · intro a₁ _ a₂ _ heq
        exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbD, hnlt⟩
        have hb_mem : b ∈ combDirEdges T := List.mem_toFinset.mp hbD
        have hgt : b.2 < b.1 := lt_of_le_of_ne (not_lt.mp hnlt) (hNeDE b hb_mem).symm
        refine ⟨(b.2, b.1), Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (hRev b hb_mem), hgt⟩, Prod.ext rfl rfl⟩
    change 2 * (D.filter (fun e : Fin nV × Fin nV => e.1 < e.2)).card = 3 * T.length
    omega

  have hEL_nodup : E_L.Nodup := hDE_nodup.filter _
  have hEL_toFinset : E_L.toFinset = combUndirEdges V S := by
    ext e
    simp only [E_L, fc1tpbUndirEdgeList, combUndirEdges, List.mem_toFinset,
      List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  have hEL_card : (combUndirEdges V S).card = E_L.length := by
    rw [← hEL_toFinset]
    exact List.toFinset_card_of_nodup hEL_nodup
  have hTwoEL : 2 * E_L.length = 3 * S.length := by
    rw [← hEL_card]
    exact hUndirTwoMul V S hS_dist hDE_nodup hDE_rev

  
  
  
  have hOrig_inj : ∀ {v₁ v₂ : Fin V},
      fc1tpbOrigVert S v₁ = fc1tpbOrigVert S v₂ ↔ v₁ = v₂ := by
    intro v₁ v₂
    simp only [fc1tpbOrigVert, Fin.ext_iff]

  have hFace_inj : ∀ {i₁ i₂ : Fin S.length},
      fc1tpbFaceVert S i₁ = fc1tpbFaceVert S i₂ ↔ i₁ = i₂ := by
    intro i₁ i₂
    simp only [fc1tpbFaceVert, Fin.ext_iff]
    omega

  have hFace_ge : ∀ i : Fin S.length, V + E_L.length ≤ (fc1tpbFaceVert S i).val := by
    intro i
    dsimp only [E_L, fc1tpbFaceVert]
    omega

  have hPairSymm : ∀ a b : Fin V, fc1tpbMinMaxPair a b = fc1tpbMinMaxPair b a := by
    intro a b
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, lt_asymm hab]
    · rfl
    · simp [hba, lt_asymm hba]

  have hEdgeSymm : ∀ a b : Fin V, fc1tpbEdgeVert S a b = fc1tpbEdgeVert S b a := by
    intro a b
    let edgeOfPair (p : Fin V × Fin V) : Fin V' :=
      if h : E_L.idxOf p < E_L.length then
        ⟨V + E_L.idxOf p, by dsimp only [V', fc1tpbSdNumVerts, E_L] at h ⊢; omega⟩
      else
        fc1tpbOrigVert S p.1
    change edgeOfPair (fc1tpbMinMaxPair a b) = edgeOfPair (fc1tpbMinMaxPair b a)
    exact congrArg edgeOfPair (hPairSymm a b)

  have hDE_S_ne : ∀ {a b : Fin V}, (a, b) ∈ combDirEdges S → a ≠ b := by
    intro a b hab
    rcases List.mem_flatMap.mp hab with ⟨t, ht, het⟩
    rcases hS_dist t ht with ⟨h12, h23, h31⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with h | h | h
    · exact (Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h12
    · exact (Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h23
    · exact (Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ h31

  have hPairProps : ∀ {a b : Fin V}, (a, b) ∈ combDirEdges S →
      let p := fc1tpbMinMaxPair a b
      p ∈ E_L ∧ p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin V)) = {a, b} := by
    intro a b hab
    have hne : a ≠ b := hDE_S_ne hab
    have hba : (b, a) ∈ combDirEdges S := hDE_rev (a, b) hab
    dsimp only
    unfold fc1tpbMinMaxPair
    by_cases hlt : a < b
    · rw [if_pos hlt]
      exact ⟨List.mem_filter.mpr ⟨hab, decide_eq_true hlt⟩, hlt, rfl⟩
    · rw [if_neg hlt]
      have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact ⟨List.mem_filter.mpr ⟨hba, decide_eq_true hgt⟩, hgt, Finset.pair_comm b a⟩

  have hEdgeIdx : ∀ {a b : Fin V}, (a, b) ∈ combDirEdges S →
      E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length ∧
      (fc1tpbEdgeVert S a b).val = V + E_L.idxOf (fc1tpbMinMaxPair a b) := by
    intro a b hab
    have hp := (hPairProps hab).1
    have hidx : E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length :=
      List.idxOf_lt_length_of_mem hp
    refine ⟨hidx, ?_⟩
    unfold fc1tpbEdgeVert
    change (if h : E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length then
      (⟨V + E_L.idxOf (fc1tpbMinMaxPair a b), _⟩ : Fin V') else _).val = _
    rw [dif_pos hidx]

  have hC4 : ∀ a b : Fin V, (a, b) ∈ combDirEdges S →
      V ≤ (fc1tpbEdgeVert S a b).val ∧ (fc1tpbEdgeVert S a b).val < V + E_L.length := by
    intro a b hab
    obtain ⟨hidx, hval⟩ := hEdgeIdx hab
    omega

  have hC5 : ∀ a₁ b₁ a₂ b₂ : Fin V,
      (a₁, b₁) ∈ combDirEdges S → (a₂, b₂) ∈ combDirEdges S →
      (fc1tpbEdgeVert S a₁ b₁ = fc1tpbEdgeVert S a₂ b₂ ↔
        ({a₁, b₁} : Finset (Fin V)) = {a₂, b₂}) := by
    intro a₁ b₁ a₂ b₂ h1 h2
    set p₁ : Fin V × Fin V := fc1tpbMinMaxPair a₁ b₁
    set p₂ : Fin V × Fin V := fc1tpbMinMaxPair a₂ b₂
    obtain ⟨hp₁_mem, hp₁_lt, hp₁_set⟩ :
        p₁ ∈ E_L ∧ p₁.1 < p₁.2 ∧ ({p₁.1, p₁.2} : Finset (Fin V)) = {a₁, b₁} := hPairProps h1
    obtain ⟨hp₂_mem, hp₂_lt, hp₂_set⟩ :
        p₂ ∈ E_L ∧ p₂.1 < p₂.2 ∧ ({p₂.1, p₂.2} : Finset (Fin V)) = {a₂, b₂} := hPairProps h2
    obtain ⟨hidx₁, hval₁⟩ :
        E_L.idxOf p₁ < E_L.length ∧ (fc1tpbEdgeVert S a₁ b₁).val = V + E_L.idxOf p₁ := hEdgeIdx h1
    obtain ⟨hidx₂, hval₂⟩ :
        E_L.idxOf p₂ < E_L.length ∧ (fc1tpbEdgeVert S a₂ b₂).val = V + E_L.idxOf p₂ := hEdgeIdx h2
    constructor
    · intro heq
      have hv : (fc1tpbEdgeVert S a₁ b₁).val = (fc1tpbEdgeVert S a₂ b₂).val :=
        congrArg Fin.val heq
      rw [hval₁, hval₂] at hv
      have hidx_eq : E_L.idxOf p₁ = E_L.idxOf p₂ := by omega
      have hp_eq : p₁ = p₂ := by
        have hg₁ : E_L[E_L.idxOf p₁]'hidx₁ = p₁ := List.getElem_idxOf hidx₁
        have hg₂ : E_L[E_L.idxOf p₂]'hidx₂ = p₂ := List.getElem_idxOf hidx₂
        rw [← hg₁, ← hg₂]
        simp only [hidx_eq]
      rw [← hp₁_set, ← hp₂_set, hp_eq]
    · intro hset
      rw [← hp₁_set, ← hp₂_set] at hset
      have hp_eq : p₁ = p₂ := by
        have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin V)) := by
          rw [← hset]; simp
        have hm₂ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin V)) := by
          rw [hset]; simp
        have hle₁ : p₁.1 ≤ p₂.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm₂
          rcases hm₂ with h | h
          · exact le_of_eq h.symm
          · rw [h]; exact le_of_lt hp₁_lt
        have hle₂ : p₂.1 ≤ p₁.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁
          rcases hm₁ with h | h
          · exact le_of_eq h.symm
          · rw [h]; exact le_of_lt hp₂_lt
        have hf1 : p₁.1 = p₂.1 := le_antisymm hle₁ hle₂
        have hm₃ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin V)) := by
          rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm₃
        rcases hm₃ with h | h
        · exfalso; rw [← hf1] at h; exact absurd h (ne_of_gt hp₁_lt)
        · exact Prod.ext hf1 h
      apply Fin.ext
      rw [hval₁, hval₂, hp_eq]

  have hC6 : ∀ u : Fin V',
      (∃ v : Fin V, u = fc1tpbOrigVert S v) ∨
      (∃ a b : Fin V, (a, b) ∈ combDirEdges S ∧ u = fc1tpbEdgeVert S a b) ∨
      (∃ i : Fin S.length, u = fc1tpbFaceVert S i) := by
    intro u
    by_cases h1 : u.val < V
    · exact Or.inl ⟨⟨u.val, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : u.val < V + E_L.length
      · right; left
        let k : ℕ := u.val - V
        have hk : k < E_L.length := by omega
        set e : Fin V × Fin V := E_L[k]'hk with he_def
        have he_mem : e ∈ E_L := by rw [he_def]; exact List.getElem_mem hk
        obtain ⟨he_de, he_lt_dec⟩ := List.mem_filter.mp he_mem
        have he_lt : e.1 < e.2 := of_decide_eq_true he_lt_dec
        have hp_eq : fc1tpbMinMaxPair e.1 e.2 = e := by
          unfold fc1tpbMinMaxPair
          simp [he_lt]
        have he_de_pair : (e.1, e.2) ∈ combDirEdges S := he_de
        obtain ⟨hidx, hval⟩ := hEdgeIdx he_de_pair
        rw [hp_eq] at hidx hval
        have hget : E_L[E_L.idxOf e]'hidx = E_L[k]'hk :=
          (List.getElem_idxOf hidx).trans he_def
        have hidx_eq : E_L.idxOf e = k := (hEL_nodup.getElem_inj_iff).mp hget
        refine ⟨e.1, e.2, he_de_pair, Fin.ext ?_⟩
        rw [hval, hidx_eq]
        omega
      · right; right
        have hu_lt : u.val - V - E_L.length < S.length := by
          have hu := u.isLt
          dsimp only [V', fc1tpbSdNumVerts, E_L] at hu h2 ⊢
          omega
        refine ⟨⟨u.val - V - E_L.length, hu_lt⟩, Fin.ext ?_⟩
        simp only [fc1tpbFaceVert]
        dsimp only [E_L] at h1 h2 ⊢
        omega

  
  
  
  let modelSixTris : List (CombTri 7) :=
    [(0, 3, 6), (3, 1, 6), (1, 4, 6), (4, 2, 6), (2, 5, 6), (5, 0, 6)]

  have hMod_tri_dist : ∀ τ ∈ modelSixTris,
      τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 ∧ τ.2.2 = 6 ∧
      τ.1.val < 6 ∧ τ.2.1.val < 6 := by
    dsimp only [modelSixTris]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro τ (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  have hMod_dTri_nodup : (modelSixTris.map dTriFinset).Nodup := by decide
  have hMod_de_nodup : (combDirEdges modelSixTris).Nodup := by decide
  have hMod_de_spokes :
      ((0 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((1 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((2 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((3 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((4 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((5 : Fin 7), (6 : Fin 7)) ∈ combDirEdges modelSixTris := by
    simp [modelSixTris, combDirEdges]
  have hMod_de_bdry :
      ((0 : Fin 7), (3 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((3 : Fin 7), (1 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((1 : Fin 7), (4 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((4 : Fin 7), (2 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((2 : Fin 7), (5 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((5 : Fin 7), (0 : Fin 7)) ∈ combDirEdges modelSixTris := by
    simp [modelSixTris, combDirEdges]
  have hMod_de_rev6 : ∀ p ∈ combDirEdges modelSixTris,
      (p.1 = 6 ∨ p.2 = 6) → (p.2, p.1) ∈ combDirEdges modelSixTris := by decide
  have hMod_de_non6 : ∀ p ∈ combDirEdges modelSixTris, p.1 ≠ 6 → p.2 ≠ 6 →
      p = (0, 3) ∨ p = (1, 4) ∨ p = (2, 5) ∨
      p = (3, 1) ∨ p = (4, 2) ∨ p = (5, 0) := by decide
  have hMod_lk6_nodup : ([0, 3, 1, 4, 2, 5] : List (Fin 7)).Nodup := by decide
  have hMod_lk6_nmem : (6 : Fin 7) ∉ ([0, 3, 1, 4, 2, 5] : List (Fin 7)) := by decide

  let blockVert (i : Fin S.length) (k : Fin 7) : Fin V' :=
    let t := S[i.val]'i.isLt
    match k.val with
    | 0 => fc1tpbOrigVert S t.1
    | 1 => fc1tpbOrigVert S t.2.1
    | 2 => fc1tpbOrigVert S t.2.2
    | 3 => fc1tpbEdgeVert S t.1 t.2.1
    | 4 => fc1tpbEdgeVert S t.2.1 t.2.2
    | 5 => fc1tpbEdgeVert S t.2.2 t.1
    | _ => fc1tpbFaceVert S i

  let blockTris (i : Fin S.length) : List (CombTri V') :=
    modelSixTris.map (fun τ => (blockVert i τ.1, blockVert i τ.2.1, blockVert i τ.2.2))

  have hS'_eq : S' = (List.finRange S.length).flatMap blockTris := rfl

  let triDir3 (i : Fin S.length) : List (Fin V × Fin V) :=
    let t := S[i.val]'i.isLt
    [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hS_finRange : S = (List.finRange S.length).map (fun i => S[i.val]'i.isLt) := by
    refine List.ext_getElem (by simp) ?_
    intro n h1 h2
    simp

  have hDE_S_flat : combDirEdges S = (List.finRange S.length).flatMap triDir3 := by
    conv_lhs => rw [hS_finRange]
    unfold combDirEdges
    rw [List.flatMap_map]

  have hTriMemEdges : ∀ i : Fin S.length,
      let t := S[i.val]'i.isLt
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) ∧
      (t.1, t.2.1) ∈ combDirEdges S ∧
      (t.2.1, t.2.2) ∈ combDirEdges S ∧
      (t.2.2, t.1) ∈ combDirEdges S := by
    intro i
    have ht : S[i.val]'i.isLt ∈ S := List.getElem_mem i.isLt
    refine ⟨hS_dist _ ht, ?_, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨_, ht, List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_, ht, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_, ht,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

  have hBv_tier : ∀ (i : Fin S.length) (k : Fin 7),
      (k.val < 3 → (blockVert i k).val < V) ∧
      (3 ≤ k.val → k.val < 6 →
        V ≤ (blockVert i k).val ∧ (blockVert i k).val < V + E_L.length) ∧
      (k = 6 → blockVert i k = fc1tpbFaceVert S i ∧
        V + E_L.length ≤ (blockVert i k).val) := by
    intro i k
    obtain ⟨_, he12, he23, he31⟩ := hTriMemEdges i
    have hc12 := hC4 _ _ he12
    have hc23 := hC4 _ _ he23
    have hc31 := hC4 _ _ he31
    have hfi := hFace_ge i
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, blockVert]
    · exact ⟨fun _ => (S[i.val]'i.isLt).1.isLt, fun h => by omega, fun h => by cases h⟩
    · exact ⟨fun _ => (S[i.val]'i.isLt).2.1.isLt, fun h => by omega, fun h => by cases h⟩
    · exact ⟨fun _ => (S[i.val]'i.isLt).2.2.isLt, fun h => by omega, fun h => by cases h⟩
    · exact ⟨fun h => by omega, fun _ _ => hc12, fun h => by cases h⟩
    · exact ⟨fun h => by omega, fun _ _ => hc23, fun h => by cases h⟩
    · exact ⟨fun h => by omega, fun _ _ => hc31, fun h => by cases h⟩
    · exact ⟨fun h => by omega, fun _ h => by omega, fun _ => ⟨rfl, hfi⟩⟩

  have hBv_inj : ∀ i : Fin S.length, Function.Injective (blockVert i) := by
    intro i
    obtain ⟨⟨h12, h23, h31⟩, he12, he23, he31⟩ := hTriMemEdges i
    set t := S[i.val]'i.isLt
    have hc12 := hC4 t.1 t.2.1 he12
    have hc23 := hC4 t.2.1 t.2.2 he23
    have hc31 := hC4 t.2.2 t.1 he31
    have hfi := hFace_ge i
    have hv0 : (fc1tpbOrigVert S t.1).val < V := t.1.isLt
    have hv1 : (fc1tpbOrigVert S t.2.1).val < V := t.2.1.isLt
    have hv2 : (fc1tpbOrigVert S t.2.2).val < V := t.2.2.isLt
    have hne34 : fc1tpbEdgeVert S t.1 t.2.1 ≠ fc1tpbEdgeVert S t.2.1 t.2.2 := by
      intro heq
      have hset := (hC5 t.1 t.2.1 t.2.1 t.2.2 he12 he23).mp heq
      have hm : t.1 ∈ ({t.2.1, t.2.2} : Finset (Fin V)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact h12 h
      · exact h31 h.symm
    have hne45 : fc1tpbEdgeVert S t.2.1 t.2.2 ≠ fc1tpbEdgeVert S t.2.2 t.1 := by
      intro heq
      have hset := (hC5 t.2.1 t.2.2 t.2.2 t.1 he23 he31).mp heq
      have hm : t.2.1 ∈ ({t.2.2, t.1} : Finset (Fin V)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact h23 h
      · exact h12 h.symm
    have hne53 : fc1tpbEdgeVert S t.2.2 t.1 ≠ fc1tpbEdgeVert S t.1 t.2.1 := by
      intro heq
      have hset := (hC5 t.2.2 t.1 t.1 t.2.1 he31 he12).mp heq
      have hm : t.2.2 ∈ ({t.1, t.2.1} : Finset (Fin V)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact h31 h
      · exact h23 h.symm
    have hbv0 : blockVert i 0 = fc1tpbOrigVert S t.1 := rfl
    have hbv1 : blockVert i 1 = fc1tpbOrigVert S t.2.1 := rfl
    have hbv2 : blockVert i 2 = fc1tpbOrigVert S t.2.2 := rfl
    have hbv3 : blockVert i 3 = fc1tpbEdgeVert S t.1 t.2.1 := rfl
    have hbv4 : blockVert i 4 = fc1tpbEdgeVert S t.2.1 t.2.2 := rfl
    have hbv5 : blockVert i 5 = fc1tpbEdgeVert S t.2.2 t.1 := rfl
    have hbv6 : blockVert i 6 = fc1tpbFaceVert S i := rfl
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals try rfl
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      hbv0, hbv1, hbv2, hbv3, hbv4, hbv5, hbv6] at hxy ⊢
    all_goals try (exfalso; have := congrArg Fin.val hxy; omega)
    · exact absurd (hOrig_inj.mp hxy) h12
    · exact absurd (hOrig_inj.mp hxy) h31.symm
    · exact absurd (hOrig_inj.mp hxy) h12.symm
    · exact absurd (hOrig_inj.mp hxy) h23
    · exact absurd (hOrig_inj.mp hxy) h31
    · exact absurd (hOrig_inj.mp hxy) h23.symm

  have hDE_map : ∀ (g : Fin 7 → Fin V') (L : List (CombTri 7)),
      combDirEdges (L.map (fun τ => (g τ.1, g τ.2.1, g τ.2.2))) =
        (combDirEdges L).map (fun e => (g e.1, g e.2)) := by
    intro g L
    unfold combDirEdges
    induction L with
    | nil => rfl
    | cons τ tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.map, ih]

  have hLink_map : ∀ (g : Fin 7 → Fin V') (hg : Function.Injective g)
      (L : List (CombTri 7)) (k : Fin 7),
      combLinkArrows (L.map (fun τ => (g τ.1, g τ.2.1, g τ.2.2))) (g k) =
        (combLinkArrows L k).map (fun e => (g e.1, g e.2)) := by
    intro g hg L k
    unfold combLinkArrows
    induction L with
    | nil => rfl
    | cons τ tl ih =>
      simp only [List.map_cons, List.filterMap_cons, hg.eq_iff]
      split_ifs <;> simp only [List.map_cons, ih]

  have hLink_miss : ∀ (g : Fin 7 → Fin V') (w : Fin V'),
      (∀ k : Fin 7, w ≠ g k) →
      combLinkArrows (modelSixTris.map (fun τ => (g τ.1, g τ.2.1, g τ.2.2))) w = [] := by
    intro g w hw
    simp only [modelSixTris, List.map, combLinkArrows, List.filterMap_cons, List.filterMap_nil,
      hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, ↓reduceIte]

  have hC7 : ∀ τ ∈ S', ∃ i : Fin S.length, τ.2.2 = fc1tpbFaceVert S i := by
    intro τ hτ
    rw [hS'_eq, List.mem_flatMap] at hτ
    rcases hτ with ⟨i, _, hτ_i⟩
    rcases List.mem_map.mp hτ_i with ⟨σ, hσ, rfl⟩
    have h6 := (hMod_tri_dist σ hσ).2.2.2.1
    exact ⟨i, by rw [h6]; rfl⟩

  have hTri_dist' : ∀ τ ∈ S', τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    rw [hS'_eq, List.mem_flatMap] at hτ
    rcases hτ with ⟨i, _, hτ_i⟩
    rcases List.mem_map.mp hτ_i with ⟨σ, hσ, rfl⟩
    obtain ⟨h12, h23, h31, _⟩ := hMod_tri_dist σ hσ
    have hinj := hBv_inj i
    exact ⟨fun h => h12 (hinj h), fun h => h23 (hinj h), fun h => h31 (hinj h)⟩

  have hNodup' : (S'.map dTriFinset).Nodup := by
    rw [hS'_eq, List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      have hEqMap : (blockTris i).map dTriFinset =
          (modelSixTris.map dTriFinset).map (Finset.image (blockVert i)) := by
        dsimp only [blockTris]
        rw [List.map_map, List.map_map]
        refine List.map_congr_left ?_
        intro σ _
        simp only [Function.comp_apply, dTriFinset, Finset.image_insert, Finset.image_singleton]
      rw [hEqMap]
      exact hMod_dTri_nodup.map (Finset.image_injective (hBv_inj i))
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange S.length)
      intro i₁ i₂ _ _ hne f hf₁ hf₂
      have hFaceOfMem : ∀ (j : Fin S.length),
          f ∈ (blockTris j).map dTriFinset →
          fc1tpbFaceVert S j ∈ f ∧ ∀ u ∈ f, V + E_L.length ≤ u.val → u = fc1tpbFaceVert S j := by
        intro j hfj
        rcases List.mem_map.mp hfj with ⟨τ, hτ_bt, rfl⟩
        rcases List.mem_map.mp hτ_bt with ⟨σ, hσ, rfl⟩
        obtain ⟨_, _, _, hσ6, hσ1_lt, hσ2_lt⟩ := hMod_tri_dist σ hσ
        have hEqF : dTriFinset (blockVert j σ.1, blockVert j σ.2.1, blockVert j σ.2.2) =
            (dTriFinset σ).image (blockVert j) := by
          simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
        rw [hEqF]
        refine ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨6, by simp [dTriFinset, hσ6], rfl⟩
        · intro u hu hge
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hk
          have hk_or : k = 6 ∨ k.val < 6 := by
            rcases hk with rfl | rfl | rfl
            · exact Or.inr hσ1_lt
            · exact Or.inr hσ2_lt
            · exact Or.inl hσ6
          rcases hk_or with rfl | hk_lt
          · rfl
          · exfalso
            have htk := hBv_tier j k
            rcases Nat.lt_or_ge k.val 3 with hk3 | hk3
            · have := htk.1 hk3; omega
            · have := (htk.2.1 hk3 hk_lt).2; omega
      obtain ⟨hfi₁_mem, _⟩ := hFaceOfMem i₁ hf₁
      obtain ⟨_, hfi₂_uniq⟩ := hFaceOfMem i₂ hf₂
      have hfeq : fc1tpbFaceVert S i₁ = fc1tpbFaceVert S i₂ :=
        hfi₂_uniq _ hfi₁_mem (hFace_ge i₁)
      exact hne (hFace_inj.mp hfeq)

  have hS'_nodup : S'.Nodup := List.Nodup.of_map dTriFinset hNodup'

  have hDE_S'_flat :
      combDirEdges S' = (List.finRange S.length).flatMap (fun i => combDirEdges (blockTris i)) := by
    rw [hS'_eq]
    unfold combDirEdges
    rw [List.flatMap_assoc]

  have hMemDE_block : ∀ (i : Fin S.length) (a b : Fin 7),
      (a, b) ∈ combDirEdges modelSixTris →
      (blockVert i a, blockVert i b) ∈ combDirEdges S' := by
    intro i a b hab
    rw [hDE_S'_flat, List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    dsimp only [blockTris]
    rw [hDE_map]
    exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩

  have hC8 : ∀ i : Fin S.length,
      let t := S[i.val]'i.isLt
      (fc1tpbOrigVert S t.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
      (fc1tpbOrigVert S t.2.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
      (fc1tpbOrigVert S t.2.2, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
      (fc1tpbEdgeVert S t.1 t.2.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
      (fc1tpbEdgeVert S t.2.1 t.2.2, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
      (fc1tpbEdgeVert S t.2.2 t.1, fc1tpbFaceVert S i) ∈ combDirEdges S' := by
    intro i
    exact ⟨hMemDE_block i 0 6 hMod_de_spokes.1,
      hMemDE_block i 1 6 hMod_de_spokes.2.1,
      hMemDE_block i 2 6 hMod_de_spokes.2.2.1,
      hMemDE_block i 3 6 hMod_de_spokes.2.2.2.1,
      hMemDE_block i 4 6 hMod_de_spokes.2.2.2.2.1,
      hMemDE_block i 5 6 hMod_de_spokes.2.2.2.2.2⟩

  have hSubdivPair : ∀ {a b : Fin V}, (a, b) ∈ combDirEdges S →
      (fc1tpbOrigVert S a, fc1tpbEdgeVert S a b) ∈ combDirEdges S' ∧
      (fc1tpbEdgeVert S a b, fc1tpbOrigVert S b) ∈ combDirEdges S' := by
    intro a b hab
    rw [hDE_S_flat, List.mem_flatMap] at hab
    rcases hab with ⟨i, _, hab_i⟩
    simp only [triDir3, List.mem_cons, List.not_mem_nil, or_false] at hab_i
    rcases hab_i with h | h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hMemDE_block i 0 3 hMod_de_bdry.1, hMemDE_block i 3 1 hMod_de_bdry.2.1⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hMemDE_block i 1 4 hMod_de_bdry.2.2.1, hMemDE_block i 4 2 hMod_de_bdry.2.2.2.1⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hMemDE_block i 2 5 hMod_de_bdry.2.2.2.2.1,
        hMemDE_block i 5 0 hMod_de_bdry.2.2.2.2.2⟩

  have hC9 : ∀ x y : Fin V', (x, y) ∈ combDirEdges S' →
      (∀ i : Fin S.length, x ≠ fc1tpbFaceVert S i ∧ y ≠ fc1tpbFaceVert S i) →
      ∃ a b : Fin V, (a, b) ∈ combDirEdges S ∧
        ({x, y} : Finset (Fin V')) = {fc1tpbOrigVert S a, fc1tpbEdgeVert S a b} := by
    intro x y hxy hnoFace
    rw [hDE_S'_flat, List.mem_flatMap] at hxy
    rcases hxy with ⟨i, _, hxy_i⟩
    dsimp only [blockTris] at hxy_i
    rw [hDE_map] at hxy_i
    rcases List.mem_map.mp hxy_i with ⟨p, hp, hp_eq⟩
    have hx_eq : x = blockVert i p.1 := (Prod.mk.inj hp_eq).1.symm
    have hy_eq : y = blockVert i p.2 := (Prod.mk.inj hp_eq).2.symm
    have hp1_ne6 : p.1 ≠ 6 := fun h => (hnoFace i).1 (by rw [hx_eq, h]; rfl)
    have hp2_ne6 : p.2 ≠ 6 := fun h => (hnoFace i).2 (by rw [hy_eq, h]; rfl)
    obtain ⟨_, he12, he23, he31⟩ := hTriMemEdges i
    let t := S[i.val]'i.isLt
    rcases hMod_de_non6 p hp hp1_ne6 hp2_ne6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨t.1, t.2.1, he12, by rw [hx_eq, hy_eq]; rfl⟩
    · exact ⟨t.2.1, t.2.2, he23, by rw [hx_eq, hy_eq]; rfl⟩
    · exact ⟨t.2.2, t.1, he31, by rw [hx_eq, hy_eq]; rfl⟩
    · refine ⟨t.2.1, t.1, hDE_rev _ he12, ?_⟩
      rw [hx_eq, hy_eq]
      change ({fc1tpbEdgeVert S t.1 t.2.1, fc1tpbOrigVert S t.2.1} : Finset (Fin V')) = _
      rw [Finset.pair_comm, hEdgeSymm t.1 t.2.1]
    · refine ⟨t.2.2, t.2.1, hDE_rev _ he23, ?_⟩
      rw [hx_eq, hy_eq]
      change ({fc1tpbEdgeVert S t.2.1 t.2.2, fc1tpbOrigVert S t.2.2} : Finset (Fin V')) = _
      rw [Finset.pair_comm, hEdgeSymm t.2.1 t.2.2]
    · refine ⟨t.1, t.2.2, hDE_rev _ he31, ?_⟩
      rw [hx_eq, hy_eq]
      change ({fc1tpbEdgeVert S t.2.2 t.1, fc1tpbOrigVert S t.1} : Finset (Fin V')) = _
      rw [Finset.pair_comm, hEdgeSymm t.2.2 t.1]

  have hDE_nodup' : (combDirEdges S').Nodup := by
    rw [hDE_S'_flat, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      dsimp only [blockTris]
      rw [hDE_map]
      have hinj_pair : Function.Injective
          (fun e : Fin 7 × Fin 7 => (blockVert i e.1, blockVert i e.2)) := by
        intro e₁ e₂ heq
        exact Prod.ext (hBv_inj i (Prod.mk.inj heq).1) (hBv_inj i (Prod.mk.inj heq).2)
      exact hMod_de_nodup.map hinj_pair
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange S.length)
      intro i₁ i₂ _ _ hne e he₁ he₂
      dsimp only [blockTris] at he₁ he₂
      rw [hDE_map] at he₁ he₂
      rcases List.mem_map.mp he₁ with ⟨p₁, hp₁, hp₁_eq⟩
      rcases List.mem_map.mp he₂ with ⟨p₂, hp₂, hp₂_eq⟩
      have hfst : blockVert i₁ p₁.1 = blockVert i₂ p₂.1 :=
        (Prod.mk.inj hp₁_eq).1.trans (Prod.mk.inj hp₂_eq).1.symm
      have hsnd : blockVert i₁ p₁.2 = blockVert i₂ p₂.2 :=
        (Prod.mk.inj hp₁_eq).2.trans (Prod.mk.inj hp₂_eq).2.symm
      have hSame6 : ∀ {x y : Fin 7}, blockVert i₁ x = blockVert i₂ y → (x = 6 ↔ y = 6) := by
        intro x y hxy
        have htx := hBv_tier i₁ x
        have hty := hBv_tier i₂ y
        have hv : (blockVert i₁ x).val = (blockVert i₂ y).val := congrArg Fin.val hxy
        constructor
        · intro hx6
          by_contra hy6
          have hge := (htx.2.2 hx6).2
          have hy_lt6 : y.val < 6 := by omega
          rcases Nat.lt_or_ge y.val 3 with hy3 | hy3
          · have := hty.1 hy3; omega
          · have := (hty.2.1 hy3 hy_lt6).2; omega
        · intro hy6
          by_contra hx6
          have hge := (hty.2.2 hy6).2
          have hx_lt6 : x.val < 6 := by omega
          rcases Nat.lt_or_ge x.val 3 with hx3 | hx3
          · have := htx.1 hx3; omega
          · have := (htx.2.1 hx3 hx_lt6).2; omega
      by_cases hp1_1 : p₁.1 = 6
      · have hp2_1 : p₂.1 = 6 := (hSame6 hfst).mp hp1_1
        rw [hp1_1, hp2_1] at hfst
        exact hne (hFace_inj.mp hfst)
      · by_cases hp1_2 : p₁.2 = 6
        · have hp2_2 : p₂.2 = 6 := (hSame6 hsnd).mp hp1_2
          rw [hp1_2, hp2_2] at hsnd
          exact hne (hFace_inj.mp hsnd)
        · have hp2_1 : p₂.1 ≠ 6 := fun h => hp1_1 ((hSame6 hfst).mpr h)
          have hp2_2 : p₂.2 ≠ 6 := fun h => hp1_2 ((hSame6 hsnd).mpr h)
          have hSubEdgeOf : ∀ (j : Fin S.length) (p : Fin 7 × Fin 7),
              p ∈ combDirEdges modelSixTris → p.1 ≠ 6 → p.2 ≠ 6 →
              ((p = (0, 3) ∨ p = (1, 4) ∨ p = (2, 5)) ∧
                ∃ u w : Fin V, (u, w) ∈ triDir3 j ∧
                  blockVert j p.1 = fc1tpbOrigVert S u ∧
                  blockVert j p.2 = fc1tpbEdgeVert S u w) ∨
              ((p = (3, 1) ∨ p = (4, 2) ∨ p = (5, 0)) ∧
                ∃ u w : Fin V, (u, w) ∈ triDir3 j ∧
                  blockVert j p.1 = fc1tpbEdgeVert S u w ∧
                  blockVert j p.2 = fc1tpbOrigVert S w) := by
            intro j p hp h6a h6b
            let t := S[j.val]'j.isLt
            rcases hMod_de_non6 p hp h6a h6b with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl ⟨Or.inl rfl, t.1, t.2.1, List.mem_cons_self, rfl, rfl⟩
            · exact Or.inl ⟨Or.inr (Or.inl rfl), t.2.1, t.2.2,
                List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
            · exact Or.inl ⟨Or.inr (Or.inr rfl), t.2.2, t.1,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
            · exact Or.inr ⟨Or.inl rfl, t.1, t.2.1, List.mem_cons_self, rfl, rfl⟩
            · exact Or.inr ⟨Or.inr (Or.inl rfl), t.2.1, t.2.2,
                List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
            · exact Or.inr ⟨Or.inr (Or.inr rfl), t.2.2, t.1,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
          have hDE_nodup_flat : ((List.finRange S.length).flatMap triDir3).Nodup := by
            rwa [← hDE_S_flat]
          rcases hSubEdgeOf i₁ p₁ hp₁ hp1_1 hp1_2 with
            ⟨_, u₁, w₁, huw₁, hb1_1, hb1_2⟩ | ⟨_, u₁, w₁, huw₁, hb1_1, hb1_2⟩
          · rcases hSubEdgeOf i₂ p₂ hp₂ hp2_1 hp2_2 with
              ⟨_, u₂, w₂, huw₂, hb2_1, hb2_2⟩ | ⟨_, u₂, w₂, huw₂, hb2_1, _⟩
            · have he1 : (u₁, w₁) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
              have he2 : (u₂, w₂) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
              have hu_eq : u₁ = u₂ := hOrig_inj.mp (hb1_1.symm.trans (hfst.trans hb2_1))
              have hset : ({u₁, w₁} : Finset (Fin V)) = {u₂, w₂} :=
                (hC5 u₁ w₁ u₂ w₂ he1 he2).mp (hb1_2.symm.trans (hsnd.trans hb2_2))
              subst hu_eq
              have hw_in : w₁ ∈ ({u₁, w₂} : Finset (Fin V)) := by rw [← hset]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              have hw_eq : w₁ = w₂ := hw_in.resolve_left (hDE_S_ne he1).symm
              subst hw_eq
              exact hne (hNodup_flatMap_uniq (List.finRange S.length) triDir3
                (List.nodup_finRange S.length) hDE_nodup_flat
                i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂) (u₁, w₁) huw₁ huw₂)
            · have he2 : (u₂, w₂) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
              have hv1 : (fc1tpbOrigVert S u₁).val < V := u₁.isLt
              have hv2 : V ≤ (fc1tpbEdgeVert S u₂ w₂).val := (hC4 u₂ w₂ he2).1
              have heq_v : (fc1tpbOrigVert S u₁).val = (fc1tpbEdgeVert S u₂ w₂).val :=
                congrArg Fin.val (hb1_1.symm.trans (hfst.trans hb2_1))
              omega
          · rcases hSubEdgeOf i₂ p₂ hp₂ hp2_1 hp2_2 with
              ⟨_, u₂, w₂, _, hb2_1, _⟩ | ⟨_, u₂, w₂, huw₂, hb2_1, hb2_2⟩
            · have he1 : (u₁, w₁) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
              have hv1 : V ≤ (fc1tpbEdgeVert S u₁ w₁).val := (hC4 u₁ w₁ he1).1
              have hv2 : (fc1tpbOrigVert S u₂).val < V := u₂.isLt
              have heq_v : (fc1tpbEdgeVert S u₁ w₁).val = (fc1tpbOrigVert S u₂).val :=
                congrArg Fin.val (hb1_1.symm.trans (hfst.trans hb2_1))
              omega
            · have he1 : (u₁, w₁) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
              have he2 : (u₂, w₂) ∈ combDirEdges S := by
                rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
              have hw_eq : w₁ = w₂ := hOrig_inj.mp (hb1_2.symm.trans (hsnd.trans hb2_2))
              have hset : ({u₁, w₁} : Finset (Fin V)) = {u₂, w₂} :=
                (hC5 u₁ w₁ u₂ w₂ he1 he2).mp (hb1_1.symm.trans (hfst.trans hb2_1))
              subst hw_eq
              have hu_in : u₁ ∈ ({u₂, w₁} : Finset (Fin V)) := by rw [← hset]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
              have hu_eq : u₁ = u₂ := by
                rcases hu_in with h | h
                · exact h
                · exact absurd h (hDE_S_ne he1)
              subst hu_eq
              exact hne (hNodup_flatMap_uniq (List.finRange S.length) triDir3
                (List.nodup_finRange S.length) hDE_nodup_flat
                i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂) (u₁, w₁) huw₁ huw₂)

  have hDE_rev' : ∀ e ∈ combDirEdges S', (e.2, e.1) ∈ combDirEdges S' := by
    intro e he
    rw [hDE_S'_flat, List.mem_flatMap] at he
    rcases he with ⟨i, _, he_i⟩
    dsimp only [blockTris] at he_i
    rw [hDE_map] at he_i
    rcases List.mem_map.mp he_i with ⟨p, hp, rfl⟩
    by_cases hp6 : p.1 = 6 ∨ p.2 = 6
    · exact hMemDE_block i p.2 p.1 (hMod_de_rev6 p hp hp6)
    · push_neg at hp6
      obtain ⟨_, he12, he23, he31⟩ := hTriMemEdges i
      let t := S[i.val]'i.isLt
      rcases hMod_de_non6 p hp hp6.1 hp6.2 with rfl | rfl | rfl | rfl | rfl | rfl
      · change (fc1tpbEdgeVert S t.1 t.2.1, fc1tpbOrigVert S t.1) ∈ combDirEdges S'
        rw [hEdgeSymm t.1 t.2.1]
        exact (hSubdivPair (hDE_rev _ he12)).2
      · change (fc1tpbEdgeVert S t.2.1 t.2.2, fc1tpbOrigVert S t.2.1) ∈ combDirEdges S'
        rw [hEdgeSymm t.2.1 t.2.2]
        exact (hSubdivPair (hDE_rev _ he23)).2
      · change (fc1tpbEdgeVert S t.2.2 t.1, fc1tpbOrigVert S t.2.2) ∈ combDirEdges S'
        rw [hEdgeSymm t.2.2 t.1]
        exact (hSubdivPair (hDE_rev _ he31)).2
      · change (fc1tpbOrigVert S t.2.1, fc1tpbEdgeVert S t.1 t.2.1) ∈ combDirEdges S'
        rw [hEdgeSymm t.1 t.2.1]
        exact (hSubdivPair (hDE_rev _ he12)).1
      · change (fc1tpbOrigVert S t.2.2, fc1tpbEdgeVert S t.2.1 t.2.2) ∈ combDirEdges S'
        rw [hEdgeSymm t.2.1 t.2.2]
        exact (hSubdivPair (hDE_rev _ he23)).1
      · change (fc1tpbOrigVert S t.1, fc1tpbEdgeVert S t.2.2 t.1) ∈ combDirEdges S'
        rw [hEdgeSymm t.2.2 t.1]
        exact (hSubdivPair (hDE_rev _ he31)).1

  have hS'_len : S'.length = 6 * S.length := by
    rw [hS'_eq]
    have hAux : ∀ L : List (Fin S.length), (L.flatMap blockTris).length = 6 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons j tl ih =>
        have hbt_len : (blockTris j).length = 6 := by simp [blockTris, modelSixTris]
        simp only [List.flatMap_cons, List.length_append, hbt_len, List.length_cons, ih]
        omega
    rw [hAux, List.length_finRange]

  have hV'_pos : 0 < V' := by
    dsimp only [V', fc1tpbSdNumVerts]
    omega

  have hS'_ne : S' ≠ [] := by
    have hpos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
    intro hnil
    have h0 : S'.length = 0 := by rw [hnil]; rfl
    omega

  have hChi' : (V' : ℤ) - ((combUndirEdges V' S').card : ℤ) + (S'.length : ℤ) = 0 := by
    have hTwoE' : 2 * (combUndirEdges V' S').card = 3 * S'.length :=
      hUndirTwoMul V' S' hTri_dist' hDE_nodup' hDE_rev'
    have hV'_def : V' = V + E_L.length + S.length := rfl
    rw [hEL_card] at hChi
    omega

  
  
  
  have hLink_S'_flat : ∀ w : Fin V',
      combLinkArrows S' w =
        (List.finRange S.length).flatMap (fun j => combLinkArrows (blockTris j) w) := by
    intro w
    rw [hS'_eq]
    unfold combLinkArrows
    exact hFilterMap_flatMap (List.finRange S.length) blockTris _

  have hLk_face : ∀ i : Fin S.length,
      ∃ us : List (Fin V'), us.Nodup ∧ fc1tpbFaceVert S i ∉ us ∧ 3 ≤ us.length ∧
        (combLinkArrows S' (fc1tpbFaceVert S i)).Perm ((List.finRange us.length).map fun r =>
          (us[r.val]'r.isLt,
           us[(r.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
    intro i
    have hEqI : combLinkArrows S' (fc1tpbFaceVert S i) =
        combLinkArrows (blockTris i) (fc1tpbFaceVert S i) := by
      rw [hLink_S'_flat]
      refine hFlatMap_single (List.finRange S.length) (List.nodup_finRange S.length)
        i (List.mem_finRange i) _ ?_
      intro j _ hjne
      refine hLink_miss (blockVert j) (fc1tpbFaceVert S i) ?_
      intro k
      rcases eq_or_ne k 6 with rfl | hk6
      · exact fun h => hjne (hFace_inj.mp h.symm)
      · intro h
        have hge := hFace_ge i
        have hk_lt : k.val < 6 := by omega
        have htk := hBv_tier j k
        have hv : (fc1tpbFaceVert S i).val = (blockVert j k).val := congrArg Fin.val h
        rcases Nat.lt_or_ge k.val 3 with hk3 | hk3
        · have := htk.1 hk3; omega
        · have := (htk.2.1 hk3 hk_lt).2; omega
    have hEvalI : combLinkArrows (blockTris i) (fc1tpbFaceVert S i) =
        (combLinkArrows modelSixTris 6).map (fun e => (blockVert i e.1, blockVert i e.2)) :=
      hLink_map (blockVert i) (hBv_inj i) modelSixTris 6
    let modUs6 : List (Fin 7) := [0, 3, 1, 4, 2, 5]
    have hModLk6_eq : combLinkArrows modelSixTris 6 =
        (List.finRange modUs6.length).map (fun r =>
          (modUs6[r.val]'r.isLt,
           modUs6[(r.val + 1) % modUs6.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
      decide
    let us : List (Fin V') := modUs6.map (blockVert i)
    refine ⟨us, hMod_lk6_nodup.map (hBv_inj i), ?_, by simp [us, modUs6], ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨k, hk, hk_eq⟩
      have hk6 : k = 6 := hBv_inj i (show blockVert i k = blockVert i 6 from hk_eq)
      exact hMod_lk6_nmem (hk6 ▸ hk)
    · rw [hEqI, hEvalI, hModLk6_eq, List.map_map]
      apply List.Perm.of_eq
      change (List.finRange modUs6.length).map _ = (List.finRange modUs6.length).map _
      congr 1
      funext r
      simp only [Function.comp_apply, us, List.getElem_map, List.length_map]

  have hLk_edge : ∀ a b : Fin V, (a, b) ∈ combDirEdges S →
      ∃ us : List (Fin V'), us.Nodup ∧ fc1tpbEdgeVert S a b ∉ us ∧ 3 ≤ us.length ∧
        (combLinkArrows S' (fc1tpbEdgeVert S a b)).Perm ((List.finRange us.length).map fun r =>
          (us[r.val]'r.isLt,
           us[(r.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
    intro a b hab
    have hne_ab : a ≠ b := hDE_S_ne hab
    have hba : (b, a) ∈ combDirEdges S := hDE_rev (a, b) hab
    have hDE_nodup_flat : ((List.finRange S.length).flatMap triDir3).Nodup := by
      rwa [← hDE_S_flat]
    have hex_pos : ∃ i : Fin S.length, (a, b) ∈ triDir3 i := by
      have hab' := hab; rw [hDE_S_flat, List.mem_flatMap] at hab'
      rcases hab' with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    have hex_neg : ∃ i : Fin S.length, (b, a) ∈ triDir3 i := by
      have hba' := hba; rw [hDE_S_flat, List.mem_flatMap] at hba'
      rcases hba' with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let i_pos : Fin S.length := Classical.choose hex_pos
    have hi_pos : (a, b) ∈ triDir3 i_pos := Classical.choose_spec hex_pos
    let i_neg : Fin S.length := Classical.choose hex_neg
    have hi_neg : (b, a) ∈ triDir3 i_neg := Classical.choose_spec hex_neg
    have hUniq_pos : ∀ j : Fin S.length, (a, b) ∈ triDir3 j → j = i_pos := fun j hj =>
      hNodup_flatMap_uniq (List.finRange S.length) triDir3 (List.nodup_finRange S.length)
        hDE_nodup_flat j (List.mem_finRange j) i_pos (List.mem_finRange i_pos) (a, b) hj hi_pos
    have hUniq_neg : ∀ j : Fin S.length, (b, a) ∈ triDir3 j → j = i_neg := fun j hj =>
      hNodup_flatMap_uniq (List.finRange S.length) triDir3 (List.nodup_finRange S.length)
        hDE_nodup_flat j (List.mem_finRange j) i_neg (List.mem_finRange i_neg) (b, a) hj hi_neg
    have hip_ne_in : i_pos ≠ i_neg := by
      intro heq
      rw [← heq] at hi_neg
      obtain ⟨⟨h12, h23, h31⟩, _, _, _⟩ := hTriMemEdges i_pos
      simp only [triDir3, List.mem_cons, List.not_mem_nil, or_false] at hi_pos hi_neg
      rcases hi_pos with hp | hp | hp <;> rcases hi_neg with hn | hn | hn
      all_goals
        rcases Prod.mk.inj hp with ⟨ha1, hb1⟩
        rcases Prod.mk.inj hn with ⟨hb2, ha2⟩
      · exact h12 (ha1.symm.trans ha2)
      · exact h31 (ha2.symm.trans ha1)
      · exact h23 (hb1.symm.trans hb2)
      · exact h31 (hb1.symm.trans hb2)
      · exact h23 (ha1.symm.trans ha2)
      · exact h12 (ha2.symm.trans ha1)
      · exact h23 (ha2.symm.trans ha1)
      · exact h12 (hb1.symm.trans hb2)
      · exact h31 (ha1.symm.trans ha2)
    have hBlockEdgeLk : ∀ (j : Fin S.length) (p q : Fin V),
        (p, q) ∈ triDir3 j →
        combLinkArrows (blockTris j) (fc1tpbEdgeVert S p q) =
          [(fc1tpbFaceVert S j, fc1tpbOrigVert S p),
           (fc1tpbOrigVert S q, fc1tpbFaceVert S j)] := by
      intro j p q hpq
      simp only [triDir3, List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hLink_map (blockVert j) (hBv_inj j) modelSixTris 3
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hLink_map (blockVert j) (hBv_inj j) modelSixTris 4
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hLink_map (blockVert j) (hBv_inj j) modelSixTris 5
    let w : Fin V' := fc1tpbEdgeVert S a b
    have hw_bounds := hC4 a b hab
    have hMissOther : ∀ j : Fin S.length, j ≠ i_pos → j ≠ i_neg →
        combLinkArrows (blockTris j) w = [] := by
      intro j hjp hjn
      refine hLink_miss (blockVert j) w ?_
      intro k hk_eq
      have htk := hBv_tier j k
      have hval_eq : w.val = (blockVert j k).val := congrArg Fin.val hk_eq
      have hNotEdgeInJ : ∀ p q : Fin V, (p, q) ∈ triDir3 j → w ≠ fc1tpbEdgeVert S p q := by
        intro p q hpq hw_pq
        have hpq_de : (p, q) ∈ combDirEdges S := by
          rw [hDE_S_flat]; exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hpq⟩
        have hset : ({a, b} : Finset (Fin V)) = {p, q} := (hC5 a b p q hab hpq_de).mp hw_pq
        have hp_in : p ∈ ({a, b} : Finset (Fin V)) := by rw [hset]; simp
        have hq_in : q ∈ ({a, b} : Finset (Fin V)) := by rw [hset]; simp
        have hpq_ne : p ≠ q := hDE_S_ne hpq_de
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
        rcases hp_in with rfl | rfl
        · rcases hq_in with rfl | rfl
          · exact hpq_ne rfl
          · exact hjp (hUniq_pos j hpq)
        · rcases hq_in with rfl | rfl
          · exact hjn (hUniq_neg j hpq)
          · exact hpq_ne rfl
      fin_cases k
      · have := htk.1 (by decide); omega
      · have := htk.1 (by decide); omega
      · have := htk.1 (by decide); omega
      · exact hNotEdgeInJ _ _ List.mem_cons_self hk_eq
      · exact hNotEdgeInJ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) hk_eq
      · exact hNotEdgeInJ _ _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hk_eq
      · have := (htk.2.2 rfl).2; omega
    have hPerm4 : (combLinkArrows S' w).Perm
        ([(fc1tpbFaceVert S i_pos, fc1tpbOrigVert S a),
          (fc1tpbOrigVert S b, fc1tpbFaceVert S i_pos)] ++
         [(fc1tpbFaceVert S i_neg, fc1tpbOrigVert S b),
          (fc1tpbOrigVert S a, fc1tpbFaceVert S i_neg)]) := by
      rw [hLink_S'_flat]
      have hp2 := hFlatMap_two (List.finRange S.length) (List.nodup_finRange S.length)
        i_pos i_neg (List.mem_finRange i_pos) (List.mem_finRange i_neg) hip_ne_in
        (fun j => combLinkArrows (blockTris j) w) (fun j _ h1 h2 => hMissOther j h1 h2)
      have h_pos_eq : combLinkArrows (blockTris i_pos) w =
          [(fc1tpbFaceVert S i_pos, fc1tpbOrigVert S a),
           (fc1tpbOrigVert S b, fc1tpbFaceVert S i_pos)] :=
        hBlockEdgeLk i_pos a b hi_pos
      have h_neg_eq : combLinkArrows (blockTris i_neg) w =
          [(fc1tpbFaceVert S i_neg, fc1tpbOrigVert S b),
           (fc1tpbOrigVert S a, fc1tpbFaceVert S i_neg)] := by
        dsimp only [w]
        rw [hEdgeSymm a b]
        exact hBlockEdgeLk i_neg b a hi_neg
      rwa [h_pos_eq, h_neg_eq] at hp2
    let va : Fin V' := fc1tpbOrigVert S a
    let vb : Fin V' := fc1tpbOrigVert S b
    let fi_n : Fin V' := fc1tpbFaceVert S i_neg
    let fi_p : Fin V' := fc1tpbFaceVert S i_pos
    let us : List (Fin V') := [va, fi_n, vb, fi_p]
    have hva_lt : va.val < V := a.isLt
    have hvb_lt : vb.val < V := b.isLt
    have hfin_ge : V + E_L.length ≤ fi_n.val := hFace_ge i_neg
    have hfip_ge : V + E_L.length ≤ fi_p.val := hFace_ge i_pos
    have hus_nodup : us.Nodup := by
      simp only [us, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; omega
      · exact fun h => hne_ab (hOrig_inj.mp h)
      · intro h; have := congrArg Fin.val h; omega
      · intro h; have := congrArg Fin.val h; omega
      · exact fun h => hip_ne_in.symm (hFace_inj.mp h)
      · intro h; have := congrArg Fin.val h; omega
    have hw_nmem : w ∉ us := by
      simp only [us, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; omega)
    let modUs4 : List (Fin 4) := [0, 1, 2, 3]
    let bv4 : Fin 4 → Fin V' := fun k =>
      match k.val with
      | 0 => va
      | 1 => fi_n
      | 2 => vb
      | _ => fi_p
    have hus_map : us = modUs4.map bv4 := rfl
    have hModLk4_eq : ([(3, 0), (2, 3), (1, 2), (0, 1)] : List (Fin 4 × Fin 4)).reverse =
        (List.finRange modUs4.length).map (fun r =>
          (modUs4[r.val]'r.isLt,
           modUs4[(r.val + 1) % modUs4.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
      decide
    let mapped4 : List (Fin V' × Fin V') :=
      ([(3, 0), (2, 3), (1, 2), (0, 1)] : List (Fin 4 × Fin 4)).map
        (fun e => (bv4 e.1, bv4 e.2))
    have hPerm4_map : (combLinkArrows S' w).Perm mapped4 := hPerm4
    have hRev4_symm : mapped4.reverse.Perm mapped4 :=
      List.reverse_perm'.mpr (List.Perm.refl mapped4)
    have hRev4 : mapped4.Perm
        ((([(3, 0), (2, 3), (1, 2), (0, 1)] : List (Fin 4 × Fin 4)).reverse).map
          (fun e => (bv4 e.1, bv4 e.2))) := hRev4_symm.symm
    refine ⟨us, hus_nodup, hw_nmem, by simp [us], ?_⟩
    refine (hPerm4_map.trans hRev4).trans (List.Perm.of_eq ?_)
    rw [hModLk4_eq, List.map_map]
    change (List.finRange modUs4.length).map _ = (List.finRange modUs4.length).map _
    congr 1
    funext r
    simp only [Function.comp_apply, hus_map, List.getElem_map, List.length_map]

  have hC10 : ∀ (v : Fin V) (us_v : List (Fin V)),
      us_v.Nodup → v ∉ us_v → 3 ≤ us_v.length →
      (combLinkArrows S v).Perm ((List.finRange us_v.length).map fun r =>
        (us_v[r.val]'r.isLt,
         us_v[(r.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) →
      ∃ us' : List (Fin V'),
        us'.length = 2 * us_v.length ∧
        us'.Nodup ∧
        fc1tpbOrigVert S v ∉ us' ∧
        (combLinkArrows S' (fc1tpbOrigVert S v)).Perm ((List.finRange us'.length).map fun r =>
          (us'[r.val]'r.isLt,
           us'[(r.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) ∧
        (∀ r : Fin us_v.length,
          ∀ h_ev : 2 * r.val < us'.length, ∀ h_od : 2 * r.val + 1 < us'.length,
            us'[2 * r.val]'h_ev = fc1tpbEdgeVert S v (us_v[r.val]'r.isLt) ∧
            ∃ i : Fin S.length, us'[2 * r.val + 1]'h_od = fc1tpbFaceVert S i) := by
    intro v us_v hus_nodup hv_nmem h3_us hPerm_v
    let d : ℕ := us_v.length
    have hd_pos : 0 < d := by omega
    let lkOpt (t : CombTri V) : Option (Fin V × Fin V) :=
      if v = t.1 then some (t.2.1, t.2.2)
      else if v = t.2.1 then some (t.2.2, t.1)
      else if v = t.2.2 then some (t.1, t.2.1)
      else none
    have hLkS_eq : combLinkArrows S v =
        (List.finRange S.length).filterMap (fun j => lkOpt (S[j.val]'j.isLt)) := by
      conv_lhs => rw [hS_finRange]
      unfold combLinkArrows
      rw [List.filterMap_map]
      rfl
    have hBlockOrigLk : ∀ j : Fin S.length,
        (lkOpt (S[j.val]'j.isLt) = none →
          combLinkArrows (blockTris j) (fc1tpbOrigVert S v) = []) ∧
        (∀ x y : Fin V, lkOpt (S[j.val]'j.isLt) = some (x, y) →
          (v, x) ∈ combDirEdges S ∧
          (combLinkArrows (blockTris j) (fc1tpbOrigVert S v)).Perm
            [(fc1tpbEdgeVert S v x, fc1tpbFaceVert S j),
             (fc1tpbFaceVert S j, fc1tpbEdgeVert S v y)]) := by
      intro j
      obtain ⟨_, he12, he23, he31⟩ := hTriMemEdges j
      let t := S[j.val]'j.isLt
      constructor
      · intro hnone
        dsimp only [lkOpt] at hnone
        split_ifs at hnone with hv1 hv2 hv3
        refine hLink_miss (blockVert j) (fc1tpbOrigVert S v) ?_
        intro k hk_eq
        have htk := hBv_tier j k
        have hv_lt : (fc1tpbOrigVert S v).val < V := v.isLt
        have hval_eq : (fc1tpbOrigVert S v).val = (blockVert j k).val := congrArg Fin.val hk_eq
        fin_cases k
        · exact hv1 (hOrig_inj.mp hk_eq)
        · exact hv2 (hOrig_inj.mp hk_eq)
        · exact hv3 (hOrig_inj.mp hk_eq)
        · have := (htk.2.1 (by decide) (by decide)).1; omega
        · have := (htk.2.1 (by decide) (by decide)).1; omega
        · have := (htk.2.1 (by decide) (by decide)).1; omega
        · have := (htk.2.2 rfl).2; omega
      · intro x y hsome
        dsimp only [lkOpt] at hsome
        by_cases hv1 : v = t.1
        · rw [if_pos hv1] at hsome
          injection hsome with hxy
          rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
          refine ⟨hv1 ▸ he12, ?_⟩
          have hv_bv : fc1tpbOrigVert S v = blockVert j 0 := congrArg (fc1tpbOrigVert S) hv1
          rw [hv_bv, hLink_map (blockVert j) (hBv_inj j) modelSixTris 0]
          change [(fc1tpbEdgeVert S t.1 t.2.1, fc1tpbFaceVert S j),
                  (fc1tpbFaceVert S j, fc1tpbEdgeVert S t.2.2 t.1)].Perm _
          rw [hv1, hEdgeSymm t.2.2 t.1]
        · rw [if_neg hv1] at hsome
          by_cases hv2 : v = t.2.1
          · rw [if_pos hv2] at hsome
            injection hsome with hxy
            rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
            refine ⟨hv2 ▸ he23, ?_⟩
            have hv_bv : fc1tpbOrigVert S v = blockVert j 1 := congrArg (fc1tpbOrigVert S) hv2
            rw [hv_bv, hLink_map (blockVert j) (hBv_inj j) modelSixTris 1]
            change [(fc1tpbFaceVert S j, fc1tpbEdgeVert S t.1 t.2.1),
                    (fc1tpbEdgeVert S t.2.1 t.2.2, fc1tpbFaceVert S j)].Perm _
            rw [hv2, hEdgeSymm t.1 t.2.1]
            exact List.Perm.swap _ _ []
          · rw [if_neg hv2] at hsome
            by_cases hv3 : v = t.2.2
            · rw [if_pos hv3] at hsome
              injection hsome with hxy
              rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
              refine ⟨hv3 ▸ he31, ?_⟩
              have hv_bv : fc1tpbOrigVert S v = blockVert j 2 := congrArg (fc1tpbOrigVert S) hv3
              rw [hv_bv, hLink_map (blockVert j) (hBv_inj j) modelSixTris 2]
              change [(fc1tpbFaceVert S j, fc1tpbEdgeVert S t.2.1 t.2.2),
                      (fc1tpbEdgeVert S t.2.2 t.1, fc1tpbFaceVert S j)].Perm _
              rw [hv3, hEdgeSymm t.2.1 t.2.2]
              exact List.Perm.swap _ _ []
            · rw [if_neg hv3] at hsome
              cases hsome
    have hSlotEx : ∀ r : Fin d, ∃ j : Fin S.length,
        lkOpt (S[j.val]'j.isLt) =
          some (us_v[r.val]'r.isLt, us_v[(r.val + 1) % d]'(Nat.mod_lt _ hd_pos)) := by
      intro r
      have hmem_rhs :
          (us_v[r.val]'r.isLt, us_v[(r.val + 1) % d]'(Nat.mod_lt _ hd_pos)) ∈
            (List.finRange d).map (fun i =>
              (us_v[i.val]'i.isLt, us_v[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos))) :=
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
      have hmem_lhs := hPerm_v.symm.subset hmem_rhs
      rw [hLkS_eq, List.mem_filterMap] at hmem_lhs
      rcases hmem_lhs with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let idxOfSlot (r : Fin d) : Fin S.length := Classical.choose (hSlotEx r)
    have hSlotSpec : ∀ r : Fin d,
        lkOpt (S[(idxOfSlot r).val]'(idxOfSlot r).isLt) =
          some (us_v[r.val]'r.isLt, us_v[(r.val + 1) % d]'(Nat.mod_lt _ hd_pos)) :=
      fun r => Classical.choose_spec (hSlotEx r)
    have hInj_slot : Function.Injective idxOfSlot := by
      intro r₁ r₂ heq
      have hs₁ := hSlotSpec r₁
      have hs₂ := hSlotSpec r₂
      have heq_opt :
          some (us_v[r₁.val]'r₁.isLt, us_v[(r₁.val + 1) % d]'(Nat.mod_lt _ hd_pos)) =
          some (us_v[r₂.val]'r₂.isLt, us_v[(r₂.val + 1) % d]'(Nat.mod_lt _ hd_pos)) := by
        rw [← hs₁, ← hs₂]
        simp only [heq]
      injection heq_opt with hpair
      have hget_eq : us_v[r₁.val]'r₁.isLt = us_v[r₂.val]'r₂.isLt := (Prod.mk.inj hpair).1
      exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hget_eq)
    let lkIdx : List (Fin S.length) :=
      (List.finRange S.length).filter (fun j => (lkOpt (S[j.val]'j.isLt)).isSome)
    have hLkIdx_nodup : lkIdx.Nodup := (List.nodup_finRange S.length).filter _
    have hMapSlot_nodup : ((List.finRange d).map idxOfSlot).Nodup :=
      (List.nodup_finRange d).map hInj_slot
    have hFilterMapLen : ∀ {α β : Type} (L : List α) (f : α → Option β),
        (L.filterMap f).length = (L.filter (fun a => (f a).isSome)).length := by
      intro α β L f
      induction L with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases f a <;> simp [ih]
    have hLkIdx_len : lkIdx.length = d := by
      dsimp only [lkIdx]
      rw [← hFilterMapLen (List.finRange S.length) (fun j => lkOpt (S[j.val]'j.isLt)),
          ← hLkS_eq, hPerm_v.length_eq, List.length_map, List.length_finRange]
    have hPerm_lkIdx : lkIdx.Perm ((List.finRange d).map idxOfSlot) := by
      have hSub : ((List.finRange d).map idxOfSlot).toFinset ⊆ lkIdx.toFinset := by
        intro j hj
        rw [List.mem_toFinset] at hj ⊢
        rcases List.mem_map.mp hj with ⟨r, _, rfl⟩
        refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [hSlotSpec r]
        rfl
      have hCardEq : lkIdx.toFinset.card ≤ ((List.finRange d).map idxOfSlot).toFinset.card := by
        rw [List.toFinset_card_of_nodup hLkIdx_nodup,
            List.toFinset_card_of_nodup hMapSlot_nodup,
            hLkIdx_len, List.length_map, List.length_finRange]
      have hFinEq : ((List.finRange d).map idxOfSlot).toFinset = lkIdx.toFinset :=
        Finset.eq_of_subset_of_card_le hSub hCardEq
      rw [List.perm_iff_count]
      intro j
      by_cases hj : j ∈ lkIdx
      · have hj' : j ∈ (List.finRange d).map idxOfSlot :=
          List.mem_toFinset.mp (hFinEq ▸ List.mem_toFinset.mpr hj)
        rw [hLkIdx_nodup.count, hMapSlot_nodup.count, if_pos hj, if_pos hj']
      · have hj' : j ∉ (List.finRange d).map idxOfSlot := fun hm =>
          hj (List.mem_toFinset.mp (hFinEq.symm ▸ List.mem_toFinset.mpr hm))
        rw [List.count_eq_zero_of_not_mem hj, List.count_eq_zero_of_not_mem hj']
    let gEdge (r : Fin d) : Fin V' := fc1tpbEdgeVert S v (us_v[r.val]'r.isLt)
    let gFace (r : Fin d) : Fin V' := fc1tpbFaceVert S (idxOfSlot r)
    let us' : List (Fin V') := (List.finRange d).flatMap (fun r => [gEdge r, gFace r])
    have hus'_len : us'.length = 2 * d := by
      dsimp only [us']
      rw [hFlatMap_pair_len, List.length_finRange]
    have hus'_get : ∀ (r : Fin d) (h0 : 2 * r.val < us'.length)
        (h1 : 2 * r.val + 1 < us'.length),
        us'[2 * r.val]'h0 = gEdge r ∧ us'[2 * r.val + 1]'h1 = gFace r := by
      intro r h0 h1
      have hr_fin : r.val < (List.finRange d).length := by rw [List.length_finRange]; exact r.isLt
      have hp := hFlatMap_pair_get (List.finRange d) gEdge gFace r.val hr_fin h0 h1
      have hfr : (List.finRange d)[r.val]'hr_fin = r := List.getElem_finRange hr_fin
      rw [hfr] at hp
      exact hp
    have hv_edge_mem : ∀ r : Fin d, (v, us_v[r.val]'r.isLt) ∈ combDirEdges S := fun r =>
      ((hBlockOrigLk (idxOfSlot r)).2 _ _ (hSlotSpec r)).1
    have hgEdge_bounds : ∀ r : Fin d,
        V ≤ (gEdge r).val ∧ (gEdge r).val < V + E_L.length :=
      fun r => hC4 v _ (hv_edge_mem r)
    have hgFace_ge : ∀ r : Fin d, V + E_L.length ≤ (gFace r).val :=
      fun r => hFace_ge (idxOfSlot r)
    have hus'_nmem : fc1tpbOrigVert S v ∉ us' := by
      intro hmem
      dsimp only [us'] at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨r, _, hr_mem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      have hv_lt : (fc1tpbOrigVert S v).val < V := v.isLt
      rcases hr_mem with heq | heq
      · have hge := (hgEdge_bounds r).1
        have := congrArg Fin.val heq; omega
      · have hge := hgFace_ge r
        have := congrArg Fin.val heq; omega
    have hus'_nodup : us'.Nodup := by
      dsimp only [us']
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro r _
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro heq
        have hlt := (hgEdge_bounds r).2
        have hge := hgFace_ge r
        have := congrArg Fin.val heq
        omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange d)
        intro r₁ r₂ _ _ hne z hz₁ hz₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · have hset := (hC5 v _ v _ (hv_edge_mem r₁) (hv_edge_mem r₂)).mp h
          have hm : us_v[r₁.val]'r₁.isLt ∈ ({v, us_v[r₂.val]'r₂.isLt} : Finset (Fin V)) := by
            rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h_eq_v | h_eq_u
          · exact hv_nmem (h_eq_v ▸ List.getElem_mem r₁.isLt)
          · exact hne (Fin.ext ((hus_nodup.getElem_inj_iff).mp h_eq_u))
        · have hlt := (hgEdge_bounds r₁).2
          have hge := hgFace_ge r₂
          have := congrArg Fin.val h; omega
        · have hge := hgFace_ge r₁
          have hlt := (hgEdge_bounds r₂).2
          have := congrArg Fin.val h; omega
        · exact hne (hInj_slot (hFace_inj.mp h))
    have hPerm_us' :
        (combLinkArrows S' (fc1tpbOrigVert S v)).Perm ((List.finRange us'.length).map fun m =>
          (us'[m.val]'m.isLt,
           us'[(m.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
      have hDropNone : combLinkArrows S' (fc1tpbOrigVert S v) =
          lkIdx.flatMap (fun j => combLinkArrows (blockTris j) (fc1tpbOrigVert S v)) := by
        rw [hLink_S'_flat]
        refine hFlatMap_filter_eq (List.finRange S.length)
          (fun j => (lkOpt (S[j.val]'j.isLt)).isSome) _ ?_
        intro j _ his
        cases hopt : lkOpt (S[j.val]'j.isLt) with
        | none => exact (hBlockOrigLk j).1 hopt
        | some p => rw [hopt] at his; cases his
      let pairArrows (r : Fin d) : List (Fin V' × Fin V') :=
        [(gEdge r, gFace r),
         (gFace r, gEdge ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩)]
      have hStep1 :
          (lkIdx.flatMap (fun j => combLinkArrows (blockTris j) (fc1tpbOrigVert S v))).Perm
          (((List.finRange d).map idxOfSlot).flatMap
            (fun j => combLinkArrows (blockTris j) (fc1tpbOrigVert S v))) :=
        hPerm_flatMap_right hPerm_lkIdx _
      rw [List.flatMap_map] at hStep1
      have hStep2 :
          ((List.finRange d).flatMap
            (fun r => combLinkArrows (blockTris (idxOfSlot r)) (fc1tpbOrigVert S v))).Perm
          ((List.finRange d).flatMap pairArrows) := by
        refine List.Perm.flatMap_left (List.finRange d) ?_
        intro r _
        exact ((hBlockOrigLk (idxOfSlot r)).2 _ _ (hSlotSpec r)).2
      have hEqArrows :
          (List.finRange d).flatMap pairArrows =
          (List.finRange us'.length).map (fun m =>
            (us'[m.val]'m.isLt,
             us'[(m.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
        have hLenL : ((List.finRange d).flatMap pairArrows).length = 2 * d := by
          dsimp only [pairArrows]
          rw [hFlatMap_pair_len, List.length_finRange]
        have hLenR : ((List.finRange us'.length).map (fun m =>
            (us'[m.val]'m.isLt,
             us'[(m.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))).length =
            2 * d := by
          rw [List.length_map, List.length_finRange, hus'_len]
        have hUsGetEq : ∀ (i j : ℕ) (hi : i < us'.length) (hj : j < us'.length),
            i = j → us'[i]'hi = us'[j]'hj := by
          intro i j hi hj hij; subst hij; rfl
        refine List.ext_getElem (hLenL.trans hLenR.symm) ?_
        intro m hm1 hm2
        rw [List.getElem_map]
        have hm_val : ∀ (hm_fr : m < (List.finRange us'.length).length),
            ((List.finRange us'.length)[m]'hm_fr).val = m := fun _ => by simp
        let k : ℕ := m / 2
        have hk : k < d := by omega
        let rk : Fin d := ⟨k, hk⟩
        have hrk_fin : k < (List.finRange d).length := by rw [List.length_finRange]; exact hk
        have hfr : (List.finRange d)[k]'hrk_fin = rk := List.getElem_finRange hrk_fin
        have h0_pa : 2 * k < ((List.finRange d).flatMap pairArrows).length := by omega
        have h1_pa : 2 * k + 1 < ((List.finRange d).flatMap pairArrows).length := by omega
        have hpa := hFlatMap_pair_get (List.finRange d)
          (fun r => (gEdge r, gFace r))
          (fun r => (gFace r, gEdge ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩))
          k hrk_fin h0_pa h1_pa
        rw [hfr] at hpa
        rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_od
        · have hm_eq : m = 2 * k := by omega
          have hm1_mod : (m + 1) % us'.length = 2 * k + 1 := by
            rw [hus'_len, hm_eq]
            exact Nat.mod_eq_of_lt (by omega)
          have h0_u : 2 * k < us'.length := by omega
          have h1_u : 2 * k + 1 < us'.length := by omega
          have hu_get := hus'_get rk h0_u h1_u
          have hL : ((List.finRange d).flatMap pairArrows)[m]'hm1 = (gEdge rk, gFace rk) := by
            simpa only [hm_eq] using hpa.1
          rw [hL]
          refine Prod.ext ?_ ?_
          · exact hu_get.1.symm.trans (hUsGetEq _ _ _ _ (by rw [hm_val]; exact hm_eq.symm))
          · exact hu_get.2.symm.trans (hUsGetEq _ _ _ _ (by rw [hm_val]; exact hm1_mod.symm))
        · have hm_eq : m = 2 * k + 1 := by omega
          let k_next : Fin d := ⟨(k + 1) % d, Nat.mod_lt _ hd_pos⟩
          have hm1_mod : (m + 1) % us'.length = 2 * k_next.val := by
            rw [hus'_len, hm_eq]
            change (2 * (k + 1)) % (2 * d) = 2 * ((k + 1) % d)
            exact Nat.mul_mod_mul_left 2 (k + 1) d
          have h1_u : 2 * k + 1 < us'.length := by omega
          have hnext_u : 2 * k_next.val < us'.length := by
            rw [hus'_len]; have := k_next.isLt; omega
          have hnext_od : 2 * k_next.val + 1 < us'.length := by
            rw [hus'_len]; have := k_next.isLt; omega
          have hu_get := hus'_get rk (by omega) h1_u
          have hu_next := hus'_get k_next hnext_u hnext_od
          have hL : ((List.finRange d).flatMap pairArrows)[m]'hm1 =
              (gFace rk, gEdge k_next) := by
            simpa only [hm_eq] using hpa.2
          rw [hL]
          refine Prod.ext ?_ ?_
          · exact hu_get.2.symm.trans (hUsGetEq _ _ _ _ (by rw [hm_val]; exact hm_eq.symm))
          · exact hu_next.1.symm.trans (hUsGetEq _ _ _ _ (by rw [hm_val]; exact hm1_mod.symm))
      rw [hDropNone, ← hEqArrows]
      exact hStep1.trans hStep2
    refine ⟨us', hus'_len, hus'_nodup, hus'_nmem, hPerm_us', ?_⟩
    intro r h_ev h_od
    obtain ⟨hev_eq, hod_eq⟩ := hus'_get r h_ev h_od
    exact ⟨hev_eq, idxOfSlot r, hod_eq⟩

  have hLk_all : ∀ w : Fin V', ∃ us : List (Fin V'),
      us.Nodup ∧ w ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows S' w).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro w
    rcases hC6 w with ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨us_v, hus_nodup, hv_nmem, h3_v, hPerm_v⟩ := hS_links v
      obtain ⟨us', hlen', hnodup', hnmem', hPerm', _⟩ :=
        hC10 v us_v hus_nodup hv_nmem h3_v hPerm_v
      exact ⟨us', hnodup', hnmem', by omega, hPerm'⟩
    · exact hLk_edge a b hab
    · exact hLk_face i

  
  
  
  have hConn' : ∀ u w : Fin V',
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges S' ∨ (y, x) ∈ combDirEdges S') u w := by
    let Adj' (x y : Fin V') : Prop := (x, y) ∈ combDirEdges S' ∨ (y, x) ∈ combDirEdges S'
    have hSymm_rtg : ∀ {x y : Fin V'},
        Relation.ReflTransGen Adj' x y → Relation.ReflTransGen Adj' y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih
    have hOrigWalk : ∀ v₁ v₂ : Fin V,
        Relation.ReflTransGen Adj' (fc1tpbOrigVert S v₁) (fc1tpbOrigVert S v₂) := by
      intro v₁ v₂
      have hw := hS_conn v₁ v₂
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hstep ih =>
        have hxy : (x, y) ∈ combDirEdges S := by
          rcases hstep with h | h
          · exact h
          · exact hDE_rev (y, x) h
        obtain ⟨h1, h2⟩ := hSubdivPair hxy
        exact (ih.tail (Or.inl h1)).tail (Or.inl h2)
    have hToOrig : ∀ u : Fin V', ∃ v : Fin V,
        Relation.ReflTransGen Adj' u (fc1tpbOrigVert S v) := by
      intro u
      rcases hC6 u with ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨v, Relation.ReflTransGen.refl⟩
      · exact ⟨a, Relation.ReflTransGen.single (Or.inr (hSubdivPair hab).1)⟩
      · exact ⟨(S[i.val]'i.isLt).1, Relation.ReflTransGen.single (Or.inr (hC8 i).1)⟩
    intro u w
    obtain ⟨v_u, hu⟩ := hToOrig u
    obtain ⟨v_w, hw⟩ := hToOrig w
    exact (hu.trans (hOrigWalk v_u v_w)).trans (hSymm_rtg hw)

  have hC11 : ∀ C : List (Fin V),
      3 ≤ C.length → C.Nodup →
      (∀ k : Fin C.length,
        (C[k.val]'k.isLt,
         C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈ combDirEdges S) →
      let C' := fc1tpbLiftCycle S C
      C'.length = 2 * C.length ∧
      C'.Nodup ∧
      (∀ m : Fin C'.length,
        (C'[m.val]'m.isLt,
         C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∈ combDirEdges S') ∧
      (∀ k : Fin C.length,
        ∀ h0 : 2 * k.val < C'.length, ∀ h1 : 2 * k.val + 1 < C'.length,
          C'[2 * k.val]'h0 = fc1tpbOrigVert S (C[k.val]'k.isLt) ∧
          C'[2 * k.val + 1]'h1 =
            fc1tpbEdgeVert S (C[k.val]'k.isLt)
              (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      (∀ u : Fin V',
        u ∈ C' ↔
          (∃ v ∈ C, u = fc1tpbOrigVert S v) ∨
          (∃ k : Fin C.length,
            u = fc1tpbEdgeVert S (C[k.val]'k.isLt)
              (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) := by
    intro C h3_C hC_nodup hC_edges
    let L : ℕ := C.length
    have hL_pos : 0 < L := by omega
    let cOrig (k : Fin L) : Fin V' := fc1tpbOrigVert S (C[k.val]'k.isLt)
    let cEdge (k : Fin L) : Fin V' :=
      fc1tpbEdgeVert S (C[k.val]'k.isLt) (C[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos))
    let C' : List (Fin V') := fc1tpbLiftCycle S C
    have hC'_eq : C' = (List.finRange L).flatMap (fun k => [cOrig k, cEdge k]) := rfl
    have hC'_len : C'.length = 2 * L := by
      rw [hC'_eq, hFlatMap_pair_len, List.length_finRange]
    have hC'_get : ∀ (k : Fin L) (h0 : 2 * k.val < C'.length) (h1 : 2 * k.val + 1 < C'.length),
        C'[2 * k.val]'h0 = cOrig k ∧ C'[2 * k.val + 1]'h1 = cEdge k := by
      intro k h0 h1
      have hk_fin : k.val < (List.finRange L).length := by rw [List.length_finRange]; exact k.isLt
      have hp := hFlatMap_pair_get (List.finRange L) cOrig cEdge k.val hk_fin h0 h1
      have hfr : (List.finRange L)[k.val]'hk_fin = k := List.getElem_finRange hk_fin
      rw [hfr] at hp
      exact hp
    have hcOrig_lt : ∀ k : Fin L, (cOrig k).val < V := fun k => (C[k.val]'k.isLt).isLt
    have hcEdge_ge : ∀ k : Fin L, V ≤ (cEdge k).val := fun k => (hC4 _ _ (hC_edges k)).1
    have hC'_nodup : C'.Nodup := by
      rw [hC'_eq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro heq
        have hlt := hcOrig_lt k
        have hge := hcEdge_ge k
        have := congrArg Fin.val heq
        omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange L)
        intro k₁ k₂ _ _ hne z hz₁ hz₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · have hc_eq : C[k₁.val]'k₁.isLt = C[k₂.val]'k₂.isLt := hOrig_inj.mp h
          exact hne (Fin.ext ((hC_nodup.getElem_inj_iff).mp hc_eq))
        · have hlt := hcOrig_lt k₁
          have hge := hcEdge_ge k₂
          have := congrArg Fin.val h; omega
        · have hge := hcEdge_ge k₁
          have hlt := hcOrig_lt k₂
          have := congrArg Fin.val h; omega
        · have hset := (hC5 _ _ _ _ (hC_edges k₁) (hC_edges k₂)).mp h
          have hm₁ : C[k₁.val]'k₁.isLt ∈
              ({C[k₂.val]'k₂.isLt, C[(k₂.val + 1) % L]'(Nat.mod_lt _ hL_pos)} : Finset (Fin V)) := by
            rw [← hset]; simp
          have hm₂ : C[k₂.val]'k₂.isLt ∈
              ({C[k₁.val]'k₁.isLt, C[(k₁.val + 1) % L]'(Nat.mod_lt _ hL_pos)} : Finset (Fin V)) := by
            rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
          have hk1_mod : k₁.val = (k₂.val + 1) % L := by
            rcases hm₁ with h1 | h1
            · exact absurd (Fin.ext ((hC_nodup.getElem_inj_iff).mp h1)) hne
            · exact (hC_nodup.getElem_inj_iff).mp h1
          have hk2_mod : k₂.val = (k₁.val + 1) % L := by
            rcases hm₂ with h2 | h2
            · exact absurd (Fin.ext ((hC_nodup.getElem_inj_iff).mp h2)).symm hne
            · exact (hC_nodup.getElem_inj_iff).mp h2
          have hk1_cases : k₁.val = k₂.val + 1 ∨ (k₂.val + 1 = L ∧ k₁.val = 0) := by
            by_cases hlt2 : k₂.val + 1 < L
            · left; rwa [Nat.mod_eq_of_lt hlt2] at hk1_mod
            · right
              have heq2 : k₂.val + 1 = L := by have := k₂.isLt; omega
              rw [heq2, Nat.mod_self] at hk1_mod
              exact ⟨heq2, hk1_mod⟩
          have hk2_cases : k₂.val = k₁.val + 1 ∨ (k₁.val + 1 = L ∧ k₂.val = 0) := by
            by_cases hlt1 : k₁.val + 1 < L
            · left; rwa [Nat.mod_eq_of_lt hlt1] at hk2_mod
            · right
              have heq1 : k₁.val + 1 = L := by have := k₁.isLt; omega
              rw [heq1, Nat.mod_self] at hk2_mod
              exact ⟨heq1, hk2_mod⟩
          omega
    have hC'_edges : ∀ m : Fin C'.length,
        (C'[m.val]'m.isLt,
         C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∈
          combDirEdges S' := by
      intro m
      let k : Fin L := ⟨m.val / 2, by have := m.isLt; omega⟩
      rcases Nat.mod_two_eq_zero_or_one m.val with hm_ev | hm_od
      · have hm_eq : m.val = 2 * k.val := by dsimp only [k]; omega
        have hm1_mod : (m.val + 1) % C'.length = 2 * k.val + 1 := by
          rw [hm_eq, hC'_len]
          exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
        have h0 : 2 * k.val < C'.length := by have := k.isLt; omega
        have h1 : 2 * k.val + 1 < C'.length := by have := k.isLt; omega
        obtain ⟨hg0, hg1⟩ := hC'_get k h0 h1
        have hfst : C'[m.val]'m.isLt = cOrig k := by simpa only [hm_eq] using hg0
        have hsnd : C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
            cEdge k := by simpa only [hm1_mod] using hg1
        rw [hfst, hsnd]
        exact (hSubdivPair (hC_edges k)).1
      · have hm_eq : m.val = 2 * k.val + 1 := by dsimp only [k]; omega
        let k_next : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hm1_mod : (m.val + 1) % C'.length = 2 * k_next.val := by
          rw [hm_eq, hC'_len]
          change (2 * (k.val + 1)) % (2 * L) = 2 * ((k.val + 1) % L)
          exact Nat.mul_mod_mul_left 2 (k.val + 1) L
        have h0 : 2 * k.val < C'.length := by have := k.isLt; omega
        have h1 : 2 * k.val + 1 < C'.length := by have := k.isLt; omega
        have hn0 : 2 * k_next.val < C'.length := by have := k_next.isLt; omega
        have hn1 : 2 * k_next.val + 1 < C'.length := by have := k_next.isLt; omega
        obtain ⟨_, hg1⟩ := hC'_get k h0 h1
        obtain ⟨hgn0, _⟩ := hC'_get k_next hn0 hn1
        have hfst : C'[m.val]'m.isLt = cEdge k := by simpa only [hm_eq] using hg1
        have hsnd : C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
            cOrig k_next := by simpa only [hm1_mod] using hgn0
        rw [hfst, hsnd]
        exact (hSubdivPair (hC_edges k)).2
    have hC'_mem : ∀ u : Fin V',
        u ∈ C' ↔
          (∃ v ∈ C, u = fc1tpbOrigVert S v) ∨
          (∃ k : Fin L, u = cEdge k) := by
      intro u
      rw [hC'_eq, List.mem_flatMap]
      constructor
      · rintro ⟨k, _, hk_mem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        rcases hk_mem with rfl | rfl
        · exact Or.inl ⟨C[k.val]'k.isLt, List.getElem_mem k.isLt, rfl⟩
        · exact Or.inr ⟨k, rfl⟩
      · rintro (⟨v, hv_mem, rfl⟩ | ⟨k, rfl⟩)
        · rcases List.mem_iff_getElem.mp hv_mem with ⟨n, hn, rfl⟩
          exact ⟨⟨n, hn⟩, List.mem_finRange _, List.mem_cons_self⟩
        · exact ⟨k, List.mem_finRange k, List.mem_cons_of_mem _ List.mem_cons_self⟩
    exact ⟨hC'_len, hC'_nodup, hC'_edges, hC'_get, hC'_mem⟩

  exact ⟨⟨hV'_pos, hS'_ne, hS'_nodup, hTri_dist', hDE_nodup', hDE_rev', hLk_all, hConn'⟩,
    hNodup', hChi', hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11⟩


theorem fc1tp_bary_sd_carrier_and_det : ∀ (V : ℕ) (S : List (CombTri V)),
      IsClosedOriSurf2 V S →
      (S.map dTriFinset).Nodup →
      FC1TPBSdGeomSpec V S :=
by
  intro V S hOri hNodup
  let E_L : List (Fin V × Fin V) := fc1tpbUndirEdgeList S
  let V' : ℕ := fc1tpbSdNumVerts V S
  let S' : List (CombTri V') := fc1tpbSdTris S
  let ι : (Fin V' → ℝ) →ₗ[ℝ] (Fin V → ℝ) := fc1tpbSdIota S
  have hTriNe : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hOri.2.2.2.1
  have hEdgeSymm : ∀ e ∈ combDirEdges S, (e.2, e.1) ∈ combDirEdges S := hOri.2.2.2.2.2.1

  have hIotaSingle : ∀ u : Fin V',
      ι (Pi.single u (1 : ℝ)) = fc1tpbSdVertBary S u := by
    intro u
    change ∑ x : Fin V', (Pi.single u (1 : ℝ) : Fin V' → ℝ) x • fc1tpbSdVertBary S x =
      fc1tpbSdVertBary S u
    rw [Finset.sum_eq_single u]
    · simp only [Pi.single_eq_same, one_smul]
    · intro x _ hxu
      simp only [Pi.single_eq_of_ne hxu, zero_smul]
    · intro hu
      exact absurd (Finset.mem_univ u) hu

  have hOrigHit : ∀ v : Fin V, ι (Pi.single (fc1tpbOrigVert S v) 1) = Pi.single v 1 := by
    intro v
    rw [hIotaSingle]
    dsimp only [fc1tpbOrigVert, fc1tpbSdVertBary]
    rw [dif_pos v.isLt]

  have hMinMaxComm : ∀ a b : Fin V, fc1tpbMinMaxPair a b = fc1tpbMinMaxPair b a := by
    intro a b
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hnba : ¬ (b < a) := lt_asymm hab
      simp only [hab, hnba, ↓reduceIte]
    · rfl
    · have hnab : ¬ (a < b) := lt_asymm hba
      simp only [hnab, hba, ↓reduceIte]

  have hEdgeComm : ∀ a b : Fin V, fc1tpbEdgeVert S a b = fc1tpbEdgeVert S b a := by
    intro a b
    simp only [fc1tpbEdgeVert, hMinMaxComm a b]

  have hEdgeProps : ∀ a b : Fin V, (a, b) ∈ combDirEdges S →
      V ≤ (fc1tpbEdgeVert S a b).val ∧
      (fc1tpbEdgeVert S a b).val < V + E_L.length ∧
      ι (Pi.single (fc1tpbEdgeVert S a b) 1) =
        (1 / 2 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ)) := by
    intro a b hab_dir
    have hab_ne : a ≠ b := by
      rcases List.mem_flatMap.mp hab_dir with ⟨t, ht_mem, ht_in⟩
      obtain ⟨h12, h23, h31⟩ := hTriNe t ht_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
      rcases ht_in with hEq | hEq | hEq
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h12
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h23
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h31
    have hba_dir : (b, a) ∈ combDirEdges S := hEdgeSymm (a, b) hab_dir
    let p : Fin V × Fin V := fc1tpbMinMaxPair a b
    have hp_mem : p ∈ E_L := by
      dsimp only [p, E_L, fc1tpbMinMaxPair, fc1tpbUndirEdgeList]
      by_cases hlt : a < b
      · rw [if_pos hlt]
        exact List.mem_filter.mpr ⟨hab_dir, decide_eq_true hlt⟩
      · rw [if_neg hlt]
        have hgt : b < a := by
          rcases lt_trichotomy a b with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd h2 hab_ne
          · exact h3
        exact List.mem_filter.mpr ⟨hba_dir, decide_eq_true hgt⟩
    have hp_sum : (Pi.single p.1 (1 : ℝ) : Fin V → ℝ) + Pi.single p.2 (1 : ℝ) =
        (Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ) := by
      dsimp only [p, fc1tpbMinMaxPair]
      by_cases hlt : a < b
      · rw [if_pos hlt]
      · rw [if_neg hlt]; exact add_comm _ _
    let idx : ℕ := E_L.idxOf p
    have hidx : idx < E_L.length := List.idxOf_lt_length_of_mem hp_mem
    have hu_eq : fc1tpbEdgeVert S a b =
        ⟨V + idx, by unfold fc1tpbSdNumVerts; change V + idx < V + E_L.length + S.length; omega⟩ := by
      dsimp only [fc1tpbEdgeVert]
      exact dif_pos hidx
    refine ⟨?_, ?_, ?_⟩
    · rw [hu_eq]; dsimp only; omega
    · rw [hu_eq]; dsimp only; omega
    · rw [hIotaSingle, hu_eq]
      dsimp only [fc1tpbSdVertBary]
      have hn1 : ¬ (V + idx < V) := by omega
      have h2 : V + idx < V + (fc1tpbUndirEdgeList S).length := by
        change V + idx < V + E_L.length
        omega
      rw [dif_neg hn1, dif_pos h2]
      have hget : ∀ (h_lt : V + idx - V < (fc1tpbUndirEdgeList S).length),
          (fc1tpbUndirEdgeList S)[V + idx - V]'h_lt = p := by
        intro h_lt
        have hsub : V + idx - V = idx := Nat.add_sub_cancel_left V idx
        simp only [hsub]
        exact List.getElem_idxOf hidx
      rw [hget, hp_sum]

  have hFaceProps : ∀ i : Fin S.length,
      V + E_L.length ≤ (fc1tpbFaceVert S i).val ∧
      ι (Pi.single (fc1tpbFaceVert S i) 1) =
        (1 / 3 : ℝ) • ((Pi.single (S[i.val]'i.isLt).1 (1 : ℝ) : Fin V → ℝ) +
          Pi.single (S[i.val]'i.isLt).2.1 (1 : ℝ) +
          Pi.single (S[i.val]'i.isLt).2.2 (1 : ℝ)) := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp only [fc1tpbFaceVert, E_L]; omega
    · rw [hIotaSingle]
      dsimp only [fc1tpbFaceVert, fc1tpbSdVertBary]
      have hn1 : ¬ (V + (fc1tpbUndirEdgeList S).length + i.val < V) := by omega
      have hn2 : ¬ (V + (fc1tpbUndirEdgeList S).length + i.val <
          V + (fc1tpbUndirEdgeList S).length) := by omega
      rw [dif_neg hn1, dif_neg hn2]
      have hget : ∀ (h_lt : V + (fc1tpbUndirEdgeList S).length + i.val - V -
            (fc1tpbUndirEdgeList S).length < S.length),
          S[V + (fc1tpbUndirEdgeList S).length + i.val - V -
            (fc1tpbUndirEdgeList S).length]'h_lt = S[i.val]'i.isLt := by
        intro h_lt
        have hsub : V + (fc1tpbUndirEdgeList S).length + i.val - V -
            (fc1tpbUndirEdgeList S).length = i.val := by omega
        simp only [hsub]
      rw [hget]

  have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {u : Fin n}, u ∈ s →
      (Pi.single u (1 : ℝ) : Fin n → ℝ) ∈ simplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, Fintype.sum_pi_single' u (1 : ℝ), ?_⟩
    · intro j
      by_cases hj : j = u
      · subst hj; simp only [Pi.single_eq_same, zero_le_one]
      · simp only [Pi.single_eq_of_ne hj, le_refl]
    · intro j hj
      have hne : j ≠ u := by rintro rfl; exact hj hu
      simp only [Pi.single_eq_of_ne hne]

  have hComb3 : ∀ {n : ℕ} {s : Finset (Fin n)} {p₀ p₁ p₂ : Fin n → ℝ},
      p₀ ∈ simplexCarrier n s → p₁ ∈ simplexCarrier n s → p₂ ∈ simplexCarrier n s →
      ∀ {c₀ c₁ c₂ : ℝ}, 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ simplexCarrier n s := by
    intro n s p₀ p₁ p₂ hp₀ hp₁ hp₂ c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hc₀ (hp₀.1 j)) (mul_nonneg hc₁ (hp₁.1 j)))
        (mul_nonneg hc₂ (hp₂.1 j))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp₀.2.1, hp₁.2.1, hp₂.2.1]
      linarith
    · intro j hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hp₀.2.2 j hj, hp₁.2.2 j hj, hp₂.2.2 j hj]
      ring

  have hBary3 : ∀ {n : ℕ} {a b c : Fin n}, a ≠ b → b ≠ c → c ≠ a →
      ∀ {q : Fin n → ℝ}, q ∈ simplexCarrier n ({a, b, c} : Finset (Fin n)) →
        0 ≤ q a ∧ 0 ≤ q b ∧ 0 ≤ q c ∧ q a + q b + q c = 1 ∧
        q = q a • (Pi.single a (1 : ℝ) : Fin n → ℝ) +
            q b • (Pi.single b (1 : ℝ) : Fin n → ℝ) +
            q c • (Pi.single c (1 : ℝ) : Fin n → ℝ) := by
    intro n a b c hab hbc hca q ⟨hq_nn, hq_sum, hq_supp⟩
    have hq_eq : q = q a • (Pi.single a (1 : ℝ) : Fin n → ℝ) +
                     q b • (Pi.single b (1 : ℝ) : Fin n → ℝ) +
                     q c • (Pi.single c (1 : ℝ) : Fin n → ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hja : j = a
      · subst hja
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
        ring
      · by_cases hjb : j = b
        · subst hjb
          rw [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
          ring
        · by_cases hjc : j = c
          · subst hjc
            rw [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
            ring
          · have hj_not : j ∉ ({a, b, c} : Finset (Fin n)) := by simp [hja, hjb, hjc]
            rw [hq_supp j hj_not, Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb,
              Pi.single_eq_of_ne hjc]
            ring
    have hsum_abc : q a + q b + q c = 1 := by
      have hsub : ∑ j ∈ ({a, b, c} : Finset (Fin n)), q j = ∑ j : Fin n, q j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hq_supp j hj)
      have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hca.symm]
      have hb_not : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
      rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton] at hsub
      linarith
    exact ⟨hq_nn a, hq_nn b, hq_nn c, hsum_abc, hq_eq⟩

  have hSubFlags : ∀ τ ∈ S', ∃ σ ∈ S,
      (∀ u ∈ dTriFinset τ, ι (Pi.single u 1) ∈ simplexCarrier V (dTriFinset σ)) ∧
      let p0 := ι (Pi.single τ.1 1)
      let p1 := ι (Pi.single τ.2.1 1)
      let p2 := ι (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨i, _, hτ_in⟩
    let σ : CombTri V := S[i.val]'i.isLt
    have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
    let a : Fin V := σ.1
    let b : Fin V := σ.2.1
    let c : Fin V := σ.2.2
    have hab : a ≠ b := (hTriNe σ hσ_mem).1
    have hbc : b ≠ c := (hTriNe σ hσ_mem).2.1
    have hca : c ≠ a := (hTriNe σ hσ_mem).2.2
    have hab_dir : (a, b) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [a, b]⟩
    have hbc_dir : (b, c) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [b, c]⟩
    have hca_dir : (c, a) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [c, a]⟩
    let va := fc1tpbOrigVert S a
    let vb := fc1tpbOrigVert S b
    let vc := fc1tpbOrigVert S c
    let eab := fc1tpbEdgeVert S a b
    let ebc := fc1tpbEdgeVert S b c
    let eca := fc1tpbEdgeVert S c a
    let fi := fc1tpbFaceVert S i
    have hpa : ι (Pi.single va 1) = Pi.single a 1 := hOrigHit a
    have hpb : ι (Pi.single vb 1) = Pi.single b 1 := hOrigHit b
    have hpc : ι (Pi.single vc 1) = Pi.single c 1 := hOrigHit c
    have hpab : ι (Pi.single eab 1) =
        (1 / 2 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ)) :=
      (hEdgeProps a b hab_dir).2.2
    have hpbc : ι (Pi.single ebc 1) =
        (1 / 2 : ℝ) • ((Pi.single b (1 : ℝ) : Fin V → ℝ) + Pi.single c (1 : ℝ)) :=
      (hEdgeProps b c hbc_dir).2.2
    have hpca : ι (Pi.single eca 1) =
        (1 / 2 : ℝ) • ((Pi.single c (1 : ℝ) : Fin V → ℝ) + Pi.single a (1 : ℝ)) :=
      (hEdgeProps c a hca_dir).2.2
    have hpfi : ι (Pi.single fi 1) =
        (1 / 3 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) +
          Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ)) :=
      (hFaceProps i).2
    have ha_mem : (Pi.single a (1 : ℝ) : Fin V → ℝ) ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (by simp [dTriFinset, a])
    have hb_mem : (Pi.single b (1 : ℝ) : Fin V → ℝ) ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (by simp [dTriFinset, b])
    have hc_mem : (Pi.single c (1 : ℝ) : Fin V → ℝ) ∈ simplexCarrier V (dTriFinset σ) :=
      hSingleMem (by simp [dTriFinset, c])
    have hva_mem : ι (Pi.single va 1) ∈ simplexCarrier V (dTriFinset σ) := hpa ▸ ha_mem
    have hvb_mem : ι (Pi.single vb 1) ∈ simplexCarrier V (dTriFinset σ) := hpb ▸ hb_mem
    have hvc_mem : ι (Pi.single vc 1) ∈ simplexCarrier V (dTriFinset σ) := hpc ▸ hc_mem
    have heab_mem : ι (Pi.single eab 1) ∈ simplexCarrier V (dTriFinset σ) := by
      rw [hpab, show (1 / 2 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ)) =
        (1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin V → ℝ) +
        (1 / 2 : ℝ) • (Pi.single b (1 : ℝ) : Fin V → ℝ) +
        (0 : ℝ) • (Pi.single c (1 : ℝ) : Fin V → ℝ) by ext; simp; ring]
      exact hComb3 ha_mem hb_mem hc_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hebc_mem : ι (Pi.single ebc 1) ∈ simplexCarrier V (dTriFinset σ) := by
      rw [hpbc, show (1 / 2 : ℝ) • ((Pi.single b (1 : ℝ) : Fin V → ℝ) + Pi.single c (1 : ℝ)) =
        (0 : ℝ) • (Pi.single a (1 : ℝ) : Fin V → ℝ) +
        (1 / 2 : ℝ) • (Pi.single b (1 : ℝ) : Fin V → ℝ) +
        (1 / 2 : ℝ) • (Pi.single c (1 : ℝ) : Fin V → ℝ) by ext; simp; ring]
      exact hComb3 ha_mem hb_mem hc_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heca_mem : ι (Pi.single eca 1) ∈ simplexCarrier V (dTriFinset σ) := by
      rw [hpca, show (1 / 2 : ℝ) • ((Pi.single c (1 : ℝ) : Fin V → ℝ) + Pi.single a (1 : ℝ)) =
        (1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin V → ℝ) +
        (0 : ℝ) • (Pi.single b (1 : ℝ) : Fin V → ℝ) +
        (1 / 2 : ℝ) • (Pi.single c (1 : ℝ) : Fin V → ℝ) by ext; simp; ring]
      exact hComb3 ha_mem hb_mem hc_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hfi_mem : ι (Pi.single fi 1) ∈ simplexCarrier V (dTriFinset σ) := by
      rw [hpfi, show (1 / 3 : ℝ) • ((Pi.single a (1 : ℝ) : Fin V → ℝ) +
          Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ)) =
        (1 / 3 : ℝ) • (Pi.single a (1 : ℝ) : Fin V → ℝ) +
        (1 / 3 : ℝ) • (Pi.single b (1 : ℝ) : Fin V → ℝ) +
        (1 / 3 : ℝ) • (Pi.single c (1 : ℝ) : Fin V → ℝ) by ext; simp; ring]
      exact hComb3 ha_mem hb_mem hc_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h_va_b : ι (Pi.single va 1) b = 0 := by rw [hpa, Pi.single_eq_of_ne hab.symm]
    have h_va_c : ι (Pi.single va 1) c = 0 := by rw [hpa, Pi.single_eq_of_ne hca]
    have h_vb_b : ι (Pi.single vb 1) b = 1 := by rw [hpb, Pi.single_eq_same]
    have h_vb_c : ι (Pi.single vb 1) c = 0 := by rw [hpb, Pi.single_eq_of_ne hbc.symm]
    have h_vc_b : ι (Pi.single vc 1) b = 0 := by rw [hpc, Pi.single_eq_of_ne hbc]
    have h_vc_c : ι (Pi.single vc 1) c = 1 := by rw [hpc, Pi.single_eq_same]
    have h_eab_b : ι (Pi.single eab 1) b = 1 / 2 := by
      rw [hpab]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
      norm_num
    have h_eab_c : ι (Pi.single eab 1) c = 0 := by
      rw [hpab]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm]
      norm_num
    have h_ebc_b : ι (Pi.single ebc 1) b = 1 / 2 := by
      rw [hpbc]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hbc]
      norm_num
    have h_ebc_c : ι (Pi.single ebc 1) c = 1 / 2 := by
      rw [hpbc]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
      norm_num
    have h_eca_b : ι (Pi.single eca 1) b = 0 := by
      rw [hpca]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hab.symm]
      norm_num
    have h_eca_c : ι (Pi.single eca 1) c = 1 / 2 := by
      rw [hpca]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hca]
      norm_num
    have h_fi_b : ι (Pi.single fi 1) b = 1 / 3 := by
      rw [hpfi]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
      norm_num
    have h_fi_c : ι (Pi.single fi 1) c = 1 / 3 := by
      rw [hpfi]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
      norm_num
    refine ⟨σ, hσ_mem, ?_⟩
    change τ ∈ [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
      (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)] at hτ_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
    rcases hτ_in with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single eab 1) b - ι (Pi.single va 1) b,
                          ι (Pi.single eab 1) c - ι (Pi.single va 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single va 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single va 1) c)
        rw [h_eab_b, h_va_b, h_eab_c, h_va_c, h_fi_b, h_fi_c]; unfold det2D; norm_num
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single vb 1) b - ι (Pi.single eab 1) b,
                          ι (Pi.single vb 1) c - ι (Pi.single eab 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single eab 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single eab 1) c)
        rw [h_vb_b, h_eab_b, h_vb_c, h_eab_c, h_fi_b, h_fi_c]; unfold det2D; norm_num
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single ebc 1) b - ι (Pi.single vb 1) b,
                          ι (Pi.single ebc 1) c - ι (Pi.single vb 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single vb 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single vb 1) c)
        rw [h_ebc_b, h_vb_b, h_ebc_c, h_vb_c, h_fi_b, h_fi_c]; unfold det2D; norm_num
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single vc 1) b - ι (Pi.single ebc 1) b,
                          ι (Pi.single vc 1) c - ι (Pi.single ebc 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single ebc 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single ebc 1) c)
        rw [h_vc_b, h_ebc_b, h_vc_c, h_ebc_c, h_fi_b, h_fi_c]; unfold det2D; norm_num
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single eca 1) b - ι (Pi.single vc 1) b,
                          ι (Pi.single eca 1) c - ι (Pi.single vc 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single vc 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single vc 1) c)
        rw [h_eca_b, h_vc_b, h_eca_c, h_vc_c, h_fi_b, h_fi_c]; unfold det2D; norm_num
    · refine ⟨?_, ?_⟩
      · intro u hu; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · change 0 < det2D (ι (Pi.single va 1) b - ι (Pi.single eca 1) b,
                          ι (Pi.single va 1) c - ι (Pi.single eca 1) c)
                         (ι (Pi.single fi 1) b - ι (Pi.single eca 1) b,
                          ι (Pi.single fi 1) c - ι (Pi.single eca 1) c)
        rw [h_va_b, h_eca_b, h_va_c, h_eca_c, h_fi_b, h_fi_c]; unfold det2D; norm_num

  have hFlagRep : ∀ z ∈ surf2Carrier V' (S'.map dTriFinset),
      ∃ (i : Fin S.length) (x y u : Fin V) (lv le lf : ℝ),
        x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
        ({x, y, u} : Finset (Fin V)) = dTriFinset (S[i.val]'i.isLt) ∧
        (x, y) ∈ combDirEdges S ∧
        0 ≤ lv ∧ 0 ≤ le ∧ 0 ≤ lf ∧ lv + le + lf = 1 ∧
        z = lv • (Pi.single (fc1tpbOrigVert S x) (1 : ℝ) : Fin V' → ℝ) +
            le • (Pi.single (fc1tpbEdgeVert S x y) (1 : ℝ) : Fin V' → ℝ) +
            lf • (Pi.single (fc1tpbFaceVert S i) (1 : ℝ) : Fin V' → ℝ) ∧
        ι z = (lv + le / 2 + lf / 3) • (Pi.single x (1 : ℝ) : Fin V → ℝ) +
              (le / 2 + lf / 3) • (Pi.single y (1 : ℝ) : Fin V → ℝ) +
              (lf / 3) • (Pi.single u (1 : ℝ) : Fin V → ℝ) ∧
        (ι z) x = lv + le / 2 + lf / 3 ∧
        (ι z) y = le / 2 + lf / 3 ∧
        (ι z) u = lf / 3 ∧
        (∀ q : Fin V, q ∉ ({x, y, u} : Finset (Fin V)) → (ι z) q = 0) := by
    intro z ⟨f, hf_map, hz_f⟩
    rcases List.mem_map.mp hf_map with ⟨τ, hτ_S', rfl⟩
    rcases List.mem_flatMap.mp hτ_S' with ⟨i, _, hτ_in⟩
    let σ : CombTri V := S[i.val]'i.isLt
    have hσ_mem : σ ∈ S := List.getElem_mem i.isLt
    let a : Fin V := σ.1
    let b : Fin V := σ.2.1
    let c : Fin V := σ.2.2
    have hab : a ≠ b := (hTriNe σ hσ_mem).1
    have hbc : b ≠ c := (hTriNe σ hσ_mem).2.1
    have hca : c ≠ a := (hTriNe σ hσ_mem).2.2
    have hab_dir : (a, b) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [a, b]⟩
    have hbc_dir : (b, c) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [b, c]⟩
    have hca_dir : (c, a) ∈ combDirEdges S :=
      List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp [c, a]⟩
    let va := fc1tpbOrigVert S a
    let vb := fc1tpbOrigVert S b
    let vc := fc1tpbOrigVert S c
    let eab := fc1tpbEdgeVert S a b
    let ebc := fc1tpbEdgeVert S b c
    let eca := fc1tpbEdgeVert S c a
    let fi := fc1tpbFaceVert S i
    change τ ∈ [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
      (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)] at hτ_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
    have hSlot : ∃ (x y u : Fin V),
        x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
        ({x, y, u} : Finset (Fin V)) = dTriFinset σ ∧
        ((Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) =
         (Pi.single x (1 : ℝ) : Fin V → ℝ) + Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ)) ∧
        (x, y) ∈ combDirEdges S ∧
        dTriFinset τ = {fc1tpbOrigVert S x, fc1tpbEdgeVert S x y, fc1tpbFaceVert S i} := by
      rcases hτ_in with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, b, c, hab, hbc, hca, rfl, rfl, hab_dir, rfl⟩
      · refine ⟨b, a, c, hab.symm, hca.symm, hbc.symm, ?_, by abel, hEdgeSymm (a, b) hab_dir, ?_⟩
        · ext q; simp [dTriFinset, a, b, c]; tauto
        · rw [← hEdgeComm a b]; ext q; simp [dTriFinset, vb, eab, fi]; tauto
      · refine ⟨b, c, a, hbc, hca, hab, ?_, by abel, hbc_dir, rfl⟩
        ext q; simp [dTriFinset, a, b, c]; tauto
      · refine ⟨c, b, a, hbc.symm, hab.symm, hca.symm, ?_, by abel, hEdgeSymm (b, c) hbc_dir, ?_⟩
        · ext q; simp [dTriFinset, a, b, c]; tauto
        · rw [← hEdgeComm b c]; ext q; simp [dTriFinset, vc, ebc, fi]; tauto
      · refine ⟨c, a, b, hca, hab, hbc, ?_, by abel, hca_dir, rfl⟩
        ext q; simp [dTriFinset, a, b, c]; tauto
      · refine ⟨a, c, b, hca.symm, hbc.symm, hab.symm, ?_, by abel, hEdgeSymm (c, a) hca_dir, ?_⟩
        · ext q; simp [dTriFinset, a, b, c]; tauto
        · rw [← hEdgeComm c a]; ext q; simp [dTriFinset, va, eca, fi]; tauto
    obtain ⟨x, y, u, hxy, hyu, hux, hSet, hSumE, hDir, hdTri⟩ := hSlot
    let v_v : Fin V' := fc1tpbOrigVert S x
    let v_e : Fin V' := fc1tpbEdgeVert S x y
    let v_f : Fin V' := fc1tpbFaceVert S i
    have hv_lt : v_v.val < V := x.isLt
    obtain ⟨he_lo, he_hi, he_img⟩ := hEdgeProps x y hDir
    obtain ⟨hf_lo, hf_img⟩ := hFaceProps i
    have hve_ne : v_v ≠ v_e := fun h => by have := congrArg Fin.val h; omega
    have hef_ne : v_e ≠ v_f := fun h => by have := congrArg Fin.val h; omega
    have hfv_ne : v_f ≠ v_v := fun h => by have := congrArg Fin.val h; omega
    rw [hdTri] at hz_f
    obtain ⟨hlv, hle, hlf, hsum, hz_eq⟩ := hBary3 hve_ne hef_ne hfv_ne hz_f
    let lv : ℝ := z v_v
    let le : ℝ := z v_e
    let lf : ℝ := z v_f
    have h_iz : ι z =
        (lv + le / 2 + lf / 3) • (Pi.single x (1 : ℝ) : Fin V → ℝ) +
        (le / 2 + lf / 3) • (Pi.single y (1 : ℝ) : Fin V → ℝ) +
        (lf / 3) • (Pi.single u (1 : ℝ) : Fin V → ℝ) := by
      conv_lhs => rw [hz_eq]
      simp only [map_add, map_smul]
      change lv • ι (Pi.single v_v 1) + le • ι (Pi.single v_e 1) + lf • ι (Pi.single v_f 1) = _
      rw [hOrigHit x, he_img, hf_img, hSumE]
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨i, x, y, u, lv, le, lf, hxy, hyu, hux, hSet, hDir, hlv, hle, hlf, hsum,
      hz_eq, h_iz, ?_, ?_, ?_, ?_⟩
    · rw [h_iz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hxy, Pi.single_eq_of_ne hux.symm]
      ring
    · rw [h_iz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hxy.symm, Pi.single_eq_same, Pi.single_eq_of_ne hyu]
      ring
    · rw [h_iz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hux, Pi.single_eq_of_ne hyu.symm, Pi.single_eq_same]
      ring
    · intro q hq
      have hqx : q ≠ x := fun h => hq (by simp [h])
      have hqy : q ≠ y := fun h => hq (by simp [h])
      have hqu : q ≠ u := fun h => hq (by simp [h])
      rw [h_iz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hqx, Pi.single_eq_of_ne hqy, Pi.single_eq_of_ne hqu]
      ring

  have hImgEq :
      ι '' (surf2Carrier V' (S'.map dTriFinset)) = surf2Carrier V (S.map dTriFinset) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, x, y, u, lv, le, lf, _, _, _, hSet, _, hlv, hle, hlf, hsum, _, h_iz,
        _, _, _, _⟩ := hFlagRep z hz
      let σ : CombTri V := S[i.val]'i.isLt
      have hσ_map : dTriFinset σ ∈ S.map dTriFinset :=
        List.mem_map_of_mem (List.getElem_mem i.isLt)
      refine ⟨dTriFinset σ, hσ_map, ?_⟩
      rw [h_iz, ← hSet]
      exact hComb3 (hSingleMem (by simp)) (hSingleMem (by simp)) (hSingleMem (by simp))
        (by linarith) (by linarith) (by linarith) (by linarith)
    · rintro w ⟨f, hf_map, hw_f⟩
      rcases List.mem_map.mp hf_map with ⟨σ, hσ_mem, rfl⟩
      rcases List.mem_iff_getElem.mp hσ_mem with ⟨idx, hidx, hS_idx⟩
      let i : Fin S.length := ⟨idx, hidx⟩
      have hSi : S[i.val]'i.isLt = σ := hS_idx
      let a : Fin V := (S[i.val]'i.isLt).1
      let b : Fin V := (S[i.val]'i.isLt).2.1
      let c : Fin V := (S[i.val]'i.isLt).2.2
      have hSi_mem : S[i.val]'i.isLt ∈ S := List.getElem_mem i.isLt
      have hab : a ≠ b := (hTriNe _ hSi_mem).1
      have hbc : b ≠ c := (hTriNe _ hSi_mem).2.1
      have hca : c ≠ a := (hTriNe _ hSi_mem).2.2
      have hab_dir : (a, b) ∈ combDirEdges S :=
        List.mem_flatMap.mpr ⟨S[i.val]'i.isLt, hSi_mem, by simp [a, b]⟩
      have hbc_dir : (b, c) ∈ combDirEdges S :=
        List.mem_flatMap.mpr ⟨S[i.val]'i.isLt, hSi_mem, by simp [b, c]⟩
      have hca_dir : (c, a) ∈ combDirEdges S :=
        List.mem_flatMap.mpr ⟨S[i.val]'i.isLt, hSi_mem, by simp [c, a]⟩
      have hw_abc : w ∈ simplexCarrier V ({a, b, c} : Finset (Fin V)) := by
        simpa [← hSi, dTriFinset, a, b, c] using hw_f
      obtain ⟨hwa, hwb, hwc, hw_sum, hw_eq⟩ := hBary3 hab hbc hca hw_abc
      have hLiftPerm : ∀ (x y u : Fin V) (τ : CombTri V'),
          τ ∈ S' →
          (x, y) ∈ combDirEdges S →
          ((Pi.single a (1 : ℝ) : Fin V → ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) =
           (Pi.single x (1 : ℝ) : Fin V → ℝ) + Pi.single y (1 : ℝ) + Pi.single u (1 : ℝ)) →
          w = w x • (Pi.single x (1 : ℝ) : Fin V → ℝ) +
              w y • (Pi.single y (1 : ℝ) : Fin V → ℝ) +
              w u • (Pi.single u (1 : ℝ) : Fin V → ℝ) →
          0 ≤ w u → w u ≤ w y → w y ≤ w x → w x + w y + w u = 1 →
          ({fc1tpbOrigVert S x, fc1tpbEdgeVert S x y, fc1tpbFaceVert S i} : Finset (Fin V')) =
            dTriFinset τ →
          w ∈ ι '' surf2Carrier V' (S'.map dTriFinset) := by
        intro x y u τ hτ_mem hDir hSumE hw_perm h0u huy hyx hsum_perm hdTri
        let lv : ℝ := w x - w y
        let le : ℝ := 2 * (w y - w u)
        let lf : ℝ := 3 * w u
        let v_v : Fin V' := fc1tpbOrigVert S x
        let v_e : Fin V' := fc1tpbEdgeVert S x y
        let v_f : Fin V' := fc1tpbFaceVert S i
        let z : Fin V' → ℝ :=
          lv • (Pi.single v_v (1 : ℝ) : Fin V' → ℝ) +
          le • (Pi.single v_e (1 : ℝ) : Fin V' → ℝ) +
          lf • (Pi.single v_f (1 : ℝ) : Fin V' → ℝ)
        have hz_mem : z ∈ simplexCarrier V' (dTriFinset τ) := by
          rw [← hdTri]
          exact hComb3 (hSingleMem (by simp [v_v])) (hSingleMem (by simp [v_e]))
            (hSingleMem (by simp [v_f])) (by dsimp [lv]; linarith) (by dsimp [le]; linarith)
            (by dsimp [lf]; linarith) (by dsimp [lv, le, lf]; linarith)
        refine ⟨z, ⟨dTriFinset τ, List.mem_map_of_mem hτ_mem, hz_mem⟩, ?_⟩
        dsimp only [z]
        simp only [map_add, map_smul]
        change lv • ι (Pi.single v_v 1) + le • ι (Pi.single v_e 1) + lf • ι (Pi.single v_f 1) = w
        rw [hOrigHit x, (hEdgeProps x y hDir).2.2, (hFaceProps i).2, hSumE, hw_perm]
        funext q
        dsimp only [lv, le, lf]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      let va := fc1tpbOrigVert S a
      let vb := fc1tpbOrigVert S b
      let vc := fc1tpbOrigVert S c
      let eab := fc1tpbEdgeVert S a b
      let ebc := fc1tpbEdgeVert S b c
      let eca := fc1tpbEdgeVert S c a
      let fi := fc1tpbFaceVert S i
      have hτ0 : (va, eab, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [va, eab, fi, a, b]⟩
      have hτ1 : (eab, vb, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [eab, vb, fi, a, b]⟩
      have hτ2 : (vb, ebc, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [vb, ebc, fi, b, c]⟩
      have hτ3 : (ebc, vc, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [ebc, vc, fi, b, c]⟩
      have hτ4 : (vc, eca, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [vc, eca, fi, c, a]⟩
      have hτ5 : (eca, va, fi) ∈ S' :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [eca, va, fi, c, a]⟩
      rcases le_total (w a) (w b) with hab_le | hba_le
      · rcases le_total (w b) (w c) with hbc_le | hcb_le
        · refine hLiftPerm c b a (ebc, vc, fi) hτ3 (hEdgeSymm (b, c) hbc_dir)
            (by abel) (by (conv_lhs => rw [hw_eq]); abel) hwa hab_le hbc_le (by linarith) ?_
          rw [← hEdgeComm b c]; ext q; simp [dTriFinset, vc, ebc, fi]; tauto
        · rcases le_total (w a) (w c) with hac_le | hca_le
          · exact hLiftPerm b c a (vb, ebc, fi) hτ2 hbc_dir
              (by abel) (by (conv_lhs => rw [hw_eq]); abel) hwa hac_le hcb_le (by linarith) rfl
          · refine hLiftPerm b a c (eab, vb, fi) hτ1 (hEdgeSymm (a, b) hab_dir)
              (by abel) (by (conv_lhs => rw [hw_eq]); abel) hwc hca_le hab_le (by linarith) ?_
            rw [← hEdgeComm a b]; ext q; simp [dTriFinset, vb, eab, fi]; tauto
      · rcases le_total (w b) (w c) with hbc_le | hcb_le
        · rcases le_total (w a) (w c) with hac_le | hca_le
          · exact hLiftPerm c a b (vc, eca, fi) hτ4 hca_dir
              (by abel) (by (conv_lhs => rw [hw_eq]); abel) hwb hba_le hac_le (by linarith) rfl
          · refine hLiftPerm a c b (eca, va, fi) hτ5 (hEdgeSymm (c, a) hca_dir)
              (by abel) (by (conv_lhs => rw [hw_eq]); abel) hwb hbc_le hca_le (by linarith) ?_
            rw [← hEdgeComm c a]; ext q; simp [dTriFinset, va, eca, fi]; tauto
        · exact hLiftPerm a b c (va, eab, fi) hτ0 hab_dir
            rfl hw_eq hwc hcb_le hba_le hw_sum rfl

  have hInjOn : Set.InjOn ι (surf2Carrier V' (S'.map dTriFinset)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let w : Fin V → ℝ := ι z₁
    let IsRep (i : Fin S.length) (x y u : Fin V) (lv le lf : ℝ) : Prop :=
      x ≠ y ∧ y ≠ u ∧ u ≠ x ∧
      ({x, y, u} : Finset (Fin V)) = dTriFinset (S[i.val]'i.isLt) ∧
      0 ≤ lv ∧ 0 ≤ le ∧ 0 ≤ lf ∧ lv + le + lf = 1 ∧
      w x = lv + le / 2 + lf / 3 ∧
      w y = le / 2 + lf / 3 ∧
      w u = lf / 3 ∧
      (∀ q : Fin V, q ∉ ({x, y, u} : Finset (Fin V)) → w q = 0)
    have hRepMax : ∀ {i x y u lv le lf}, IsRep i x y u lv le lf → ∀ q : Fin V, w q ≤ w x := by
      rintro i x y u lv le lf ⟨_, _, _, _, hlv, hle, hlf, _, hwx, hwy, hwu, hw_out⟩ q
      by_cases hq : q ∈ ({x, y, u} : Finset (Fin V))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> linarith
      · have hq0 := hw_out q hq
        linarith
    have hCard3 : ∀ {x y u : Fin V}, x ≠ y → y ≠ u → u ≠ x →
        ({x, y, u} : Finset (Fin V)).card = 3 := by
      intro x y u hxy hyu hux
      have hx_not : x ∉ ({y, u} : Finset (Fin V)) := by simp [hxy, hux.symm]
      have hy_not : y ∉ ({u} : Finset (Fin V)) := by simp [hyu]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_singleton]
    have hFacePos : ∀ {i_a x_a y_a u_a lv_a le_a lf_a i_b x_b y_b u_b lv_b le_b lf_b},
        IsRep i_a x_a y_a u_a lv_a le_a lf_a →
        IsRep i_b x_b y_b u_b lv_b le_b lf_b →
        0 < lf_a →
        i_a = i_b ∧ w u_a = w u_b := by
      rintro i_a x_a y_a u_a lv_a le_a lf_a i_b x_b y_b u_b lv_b le_b lf_b
        ⟨hxy_a, hyu_a, hux_a, hSet_a, hlv_a, hle_a, _, _, hwx_a, hwy_a, hwu_a, _⟩
        ⟨hxy_b, hyu_b, hux_b, hSet_b, hlv_b, hle_b, hlf_b, _, hwx_b, hwy_b, hwu_b, hw_out_b⟩
        hlf_pos
      have hSub : ({x_a, y_a, u_a} : Finset (Fin V)) ⊆ {x_b, y_b, u_b} := by
        intro q hq
        have hwq_pos : 0 < w q := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> linarith
        by_contra hq_not
        have hwq_zero := hw_out_b q hq_not
        linarith
      have hcard_a := hCard3 hxy_a hyu_a hux_a
      have hcard_b := hCard3 hxy_b hyu_b hux_b
      have hFinEq : ({x_a, y_a, u_a} : Finset (Fin V)) = {x_b, y_b, u_b} :=
        (Finset.subset_iff_eq_of_card_le (by omega)).mp hSub
      have hwu_le1 : w u_a ≤ w u_b := by
        have hub_in : u_b ∈ ({x_a, y_a, u_a} : Finset (Fin V)) := by rw [hFinEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hub_in
        rcases hub_in with rfl | rfl | rfl <;> linarith
      have hwu_le2 : w u_b ≤ w u_a := by
        have hua_in : u_a ∈ ({x_b, y_b, u_b} : Finset (Fin V)) := by rw [← hFinEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hua_in
        rcases hua_in with rfl | rfl | rfl <;> linarith
      have hia_len : i_a.val < (S.map dTriFinset).length := by simp [i_a.isLt]
      have hib_len : i_b.val < (S.map dTriFinset).length := by simp [i_b.isLt]
      have hMapEq : (S.map dTriFinset)[i_a.val]'hia_len = (S.map dTriFinset)[i_b.val]'hib_len := by
        rw [List.getElem_map, List.getElem_map, ← hSet_a, hFinEq, hSet_b]
      have hval_eq : i_a.val = i_b.val := (hNodup.getElem_inj_iff).mp hMapEq
      exact ⟨Fin.ext hval_eq, le_antisymm hwu_le1 hwu_le2⟩
    obtain ⟨i₁, x₁, y₁, u₁, lv₁, le₁, lf₁, hx₁y₁, hy₁u₁, hu₁x₁, hSet₁, _,
      hlv₁, hle₁, hlf₁, hsum₁, hz₁_eq, _, hwx₁, hwy₁, hwu₁, hw_out₁⟩ := hFlagRep z₁ hz₁
    obtain ⟨i₂, x₂, y₂, u₂, lv₂, le₂, lf₂, hx₂y₂, hy₂u₂, hu₂x₂, hSet₂, _,
      hlv₂, hle₂, hlf₂, hsum₂, hz₂_eq, _, hwx₂, hwy₂, hwu₂, hw_out₂⟩ := hFlagRep z₂ hz₂
    have hwx₂' : w x₂ = lv₂ + le₂ / 2 + lf₂ / 3 := by dsimp [w]; rw [hEq]; exact hwx₂
    have hwy₂' : w y₂ = le₂ / 2 + lf₂ / 3 := by dsimp [w]; rw [hEq]; exact hwy₂
    have hwu₂' : w u₂ = lf₂ / 3 := by dsimp [w]; rw [hEq]; exact hwu₂
    have hw_out₂' : ∀ q : Fin V, q ∉ ({x₂, y₂, u₂} : Finset (Fin V)) → w q = 0 := by
      intro q hq; dsimp [w]; rw [hEq]; exact hw_out₂ q hq
    have hRep₁ : IsRep i₁ x₁ y₁ u₁ lv₁ le₁ lf₁ :=
      ⟨hx₁y₁, hy₁u₁, hu₁x₁, hSet₁, hlv₁, hle₁, hlf₁, hsum₁, hwx₁, hwy₁, hwu₁, hw_out₁⟩
    have hRep₂ : IsRep i₂ x₂ y₂ u₂ lv₂ le₂ lf₂ :=
      ⟨hx₂y₂, hy₂u₂, hu₂x₂, hSet₂, hlv₂, hle₂, hlf₂, hsum₂, hwx₂', hwy₂', hwu₂', hw_out₂'⟩
    have hwx_eq : w x₁ = w x₂ := le_antisymm (hRepMax hRep₂ x₁) (hRepMax hRep₁ x₂)
    have hwu_eq : w u₁ = w u₂ := by
      rcases lt_or_eq_of_le hlf₁ with hlf₁_pos | hlf₁_zero
      · exact (hFacePos hRep₁ hRep₂ hlf₁_pos).2
      · rcases lt_or_eq_of_le hlf₂ with hlf₂_pos | hlf₂_zero
        · have hrev := (hFacePos hRep₂ hRep₁ hlf₂_pos).2
          linarith
        · linarith
    have hlf_eq : lf₁ = lf₂ := by linarith
    have hwy_eq : w y₁ = w y₂ := by linarith
    have hle_eq : le₁ = le₂ := by linarith
    have hlv_eq : lv₁ = lv₂ := by linarith
    have hTermV :
        lv₁ • (Pi.single (fc1tpbOrigVert S x₁) (1 : ℝ) : Fin V' → ℝ) =
        lv₂ • (Pi.single (fc1tpbOrigVert S x₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hlv₁ with hlv₁_zero | hlv₁_pos
      · rw [← hlv₁_zero, ← hlv_eq, ← hlv₁_zero, zero_smul, zero_smul]
      · have hx_eq : x₁ = x₂ := by
          have hx₁_in : x₁ ∈ ({x₂, y₂, u₂} : Finset (Fin V)) := by
            by_contra hx₁_not
            have := hw_out₂' x₁ hx₁_not
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_in
          rcases hx₁_in with rfl | hxy_eq | hxu_eq
          · rfl
          · exfalso; rw [hxy_eq] at hwx_eq; linarith
          · exfalso; rw [hxu_eq] at hwx_eq; linarith
        rw [hlv_eq, hx_eq]
    have hTermE :
        le₁ • (Pi.single (fc1tpbEdgeVert S x₁ y₁) (1 : ℝ) : Fin V' → ℝ) =
        le₂ • (Pi.single (fc1tpbEdgeVert S x₂ y₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hle₁ with hle₁_zero | hle₁_pos
      · rw [← hle₁_zero, ← hle_eq, ← hle₁_zero, zero_smul, zero_smul]
      · have hInTop2 : ∀ q : Fin V, w y₂ ≤ w q → q = x₂ ∨ q = y₂ := by
          intro q hq_ge
          have hq_in : q ∈ ({x₂, y₂, u₂} : Finset (Fin V)) := by
            by_contra hq_not
            have := hw_out₂' q hq_not
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
          rcases hq_in with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; linarith
        have hx₁_top : x₁ = x₂ ∨ x₁ = y₂ := hInTop2 x₁ (by linarith)
        have hy₁_top : y₁ = x₂ ∨ y₁ = y₂ := hInTop2 y₁ (by linarith)
        have hedge_eq : fc1tpbEdgeVert S x₁ y₁ = fc1tpbEdgeVert S x₂ y₂ := by
          rcases hx₁_top with rfl | rfl <;> rcases hy₁_top with rfl | rfl
          · exact absurd rfl hx₁y₁
          · rfl
          · exact hEdgeComm _ _
          · exact absurd rfl hx₁y₁
        rw [hle_eq, hedge_eq]
    have hTermF :
        lf₁ • (Pi.single (fc1tpbFaceVert S i₁) (1 : ℝ) : Fin V' → ℝ) =
        lf₂ • (Pi.single (fc1tpbFaceVert S i₂) (1 : ℝ) : Fin V' → ℝ) := by
      rcases eq_or_lt_of_le hlf₁ with hlf₁_zero | hlf₁_pos
      · rw [← hlf₁_zero, ← hlf_eq, ← hlf₁_zero, zero_smul, zero_smul]
      · have hi_eq : i₁ = i₂ := (hFacePos hRep₁ hRep₂ hlf₁_pos).1
        rw [hlf_eq, hi_eq]
    rw [hz₁_eq, hz₂_eq, hTermV, hTermE, hTermF]

  exact ⟨hInjOn, hImgEq, hOrigHit, hSubFlags⟩


theorem fc1tp_bary_sd1_transverse_beta_and_sd2_cut : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (T_star : Finset (Fin N₁ × Fin N₁)) (α₀ : List (Fin N₁)),
      let N_sd1 := fc1tpbSdNumVerts N₁ tris_ori
      let tris_sd1 := fc1tpbSdTris tris_ori
      let tris_sd2 := fc1tpbSdTris tris_sd1
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TPBTreeCotreeCycle tris_ori T_star α₀ →
      FC1TPBSdCombSpec N₁ tris_ori →
      FC1TPBSdCombSpec N_sd1 tris_sd1 →
      ∃ (α β : List (Fin (fc1tpbSdNumVerts N_sd1 tris_sd1))),
        IsFC1TPBCutCyclesOn tris_sd2 α β :=
by
  intro N₁ tris_ori T_star α₀
  dsimp only
  intro hOri _hNodup hTC hComb1 hComb2
  let N_sd1 : ℕ := fc1tpbSdNumVerts N₁ tris_ori
  let tris_sd1 : List (CombTri N_sd1) := fc1tpbSdTris tris_ori
  let N_sd2 : ℕ := fc1tpbSdNumVerts N_sd1 tris_sd1
  let tris_sd2 : List (CombTri N_sd2) := fc1tpbSdTris tris_sd1

  
  have hGetEq : ∀ {α_t : Type} (xs : List α_t) {i j : ℕ}
      (hi : i < xs.length) (hj : j < xs.length), i = j → xs[i]'hi = xs[j]'hj := by
    intro α_t xs i j hi _ h
    subst h
    rfl

  have hNodupInj : ∀ {α_t : Type} {xs : List α_t} (hnd : xs.Nodup)
      {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j := by
    intro α_t xs hnd i j hi hj heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq

  have hMinMaxSymm : ∀ {V : ℕ} (a b : Fin V),
      fc1tpbMinMaxPair a b = fc1tpbMinMaxPair b a := by
    intro V a b
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hna : ¬ b < a := lt_asymm hab
      simp [hab, hna]
    · rfl
    · have hnb : ¬ a < b := lt_asymm hba
      simp [hba, hnb]

  have hEdgeSymm : ∀ {V : ℕ} (S : List (CombTri V)) (a b : Fin V),
      fc1tpbEdgeVert S a b = fc1tpbEdgeVert S b a := by
    intro V S a b
    let mkE : Fin V × Fin V → Fin (fc1tpbSdNumVerts V S) := fun p =>
      let E_L := fc1tpbUndirEdgeList S
      let idx := E_L.idxOf p
      if h : idx < E_L.length then
        ⟨V + idx, by unfold fc1tpbSdNumVerts; dsimp only [E_L] at h; omega⟩
      else
        fc1tpbOrigVert S p.1
    exact congrArg mkE (hMinMaxSymm a b)

  have hDirToLink : ∀ {V : ℕ} {S : List (CombTri V)},
      IsClosedOriSurf2 V S →
      ∀ v w : Fin V, (v, w) ∈ combDirEdges S → ∃ z : Fin V, (w, z) ∈ combLinkArrows S v := by
    intro V S hS v w hvw
    rcases List.mem_flatMap.mp hvw with ⟨t, ht, hmem⟩
    obtain ⟨hne12, hne23, hne31⟩ := hS.2.2.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq
    · rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩
      exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, by simp⟩⟩
    · rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩
      exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hne12.symm]⟩⟩
    · rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩
      exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hne31, hne23.symm]⟩⟩

  have hModAdd : ∀ x y n : ℕ, (x % n + y) % n = (x + y) % n := by
    intro x y n
    calc (x % n + y) % n
        = (x % n % n + y % n) % n := Nat.add_mod (x % n) y n
      _ = (x % n + y % n) % n := by rw [Nat.mod_mod]
      _ = (x + y) % n := (Nat.add_mod x y n).symm

  have hLinkToDir : ∀ {V : ℕ} {S : List (CombTri V)} {v w z : Fin V},
      (w, z) ∈ combLinkArrows S v → (v, w) ∈ combDirEdges S := by
    intro V S v w z hwz
    rcases List.mem_filterMap.mp hwz with ⟨t, ht, hopt⟩
    refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
    by_cases h1 : v = t.1
    · simp only [h1, ↓reduceIte] at hopt
      injection hopt with hpair
      rcases Prod.mk.injEq _ _ _ _ ▸ hpair with ⟨rfl, _⟩
      simp [h1]
    · simp only [h1, ↓reduceIte] at hopt
      by_cases h2 : v = t.2.1
      · simp only [h2, ↓reduceIte] at hopt
        injection hopt with hpair
        rcases Prod.mk.injEq _ _ _ _ ▸ hpair with ⟨rfl, _⟩
        simp [h2]
      · simp only [h2, ↓reduceIte] at hopt
        by_cases h3 : v = t.2.2
        · simp only [h3, ↓reduceIte] at hopt
          injection hopt with hpair
          rcases Prod.mk.injEq _ _ _ _ ▸ hpair with ⟨rfl, _⟩
          simp [h3]
        · simp only [h3, ↓reduceIte] at hopt
          cases hopt

  have hVertInTri : ∀ {V : ℕ} {S : List (CombTri V)},
      IsClosedOriSurf2 V S →
      ∀ v : Fin V, ∃ i : Fin S.length,
        let t := S[i.val]'i.isLt
        v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro V S hS v
    obtain ⟨us, _, _, hus3, hPerm⟩ := hS.2.2.2.2.2.2.1 v
    have h0 : 0 < us.length := by omega
    let r0 : Fin us.length := ⟨0, h0⟩
    have hmem_rhs :
        (us[r0.val]'r0.isLt,
         us[(r0.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r0.isLt))) ∈
          (List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
      List.mem_map_of_mem (List.mem_finRange r0)
    have hmem_lk := hPerm.mem_iff.mpr hmem_rhs
    rcases List.mem_filterMap.mp hmem_lk with ⟨t, ht, hopt⟩
    rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, hteq⟩
    refine ⟨⟨idx, hidx⟩, ?_⟩
    dsimp only
    rw [hteq]
    by_cases h1 : v = t.1
    · exact Or.inl h1
    · by_cases h2 : v = t.2.1
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : v = t.2.2
        · exact Or.inr (Or.inr h3)
        · simp [h1, h2, h3] at hopt

  have hFaceNotMemLift : ∀ {V : ℕ} {S : List (CombTri V)},
      FC1TPBSdCombSpec V S →
      ∀ C : List (Fin V),
        3 ≤ C.length → C.Nodup →
        (∀ k : Fin C.length,
          (C[k.val]'k.isLt,
           C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
            combDirEdges S) →
        ∀ i : Fin S.length, fc1tpbFaceVert S i ∉ fc1tpbLiftCycle S C := by
    intro V S hSpec C hC3 hCnd hCed i hmem
    have hEdgeBnd := hSpec.2.2.2.1
    have hLiftMem := (hSpec.2.2.2.2.2.2.2.2.2.2 C hC3 hCnd hCed).2.2.2.2
    rcases (hLiftMem (fc1tpbFaceVert S i)).mp hmem with ⟨v, _, hv_eq⟩ | ⟨k, hk_eq⟩
    · have hval : (fc1tpbFaceVert S i).val = (fc1tpbOrigVert S v).val := congrArg Fin.val hv_eq
      dsimp only [fc1tpbFaceVert, fc1tpbOrigVert] at hval
      have hv_lt : v.val < V := v.isLt
      omega
    · have hval : (fc1tpbFaceVert S i).val =
          (fc1tpbEdgeVert S (C[k.val]'k.isLt)
            (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))).val :=
        congrArg Fin.val hk_eq
      have he_lt := (hEdgeBnd _ _ (hCed k)).2
      dsimp only [fc1tpbFaceVert] at hval
      omega

  
  obtain ⟨hT_sub, hDualConn, hLen0, hNodup0, hTC_cyc⟩ := hTC
  have hEdges0 : ∀ k : Fin α₀.length,
      (α₀[k.val]'k.isLt,
       α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
        combDirEdges tris_ori := fun k => (hTC_cyc k).1
  obtain ⟨hOri1, _hNodup1, _hChi1, hEdgeRange1, hEdgeInj1, hVertTri1,
    _hTriFace1, hSpokes1, _hNonFaceEdge1, hLinkDouble1, hLiftSpec1⟩ := id hComb1

  let α₁ : List (Fin N_sd1) := fc1tpbLiftCycle tris_ori α₀
  obtain ⟨hα₁_len_raw, hα₁_nodup, hα₁_edges, hα₁_slots, hα₁_mem⟩ :=
    hLiftSpec1 α₀ hLen0 hNodup0 hEdges0
  have hα₁_len : α₁.length = 2 * α₀.length := hα₁_len_raw
  have hα₁_len3 : 3 ≤ α₁.length := by omega

  
  let OffAdj : Fin N_sd1 → Fin N_sd1 → Prop := fun u w =>
    u ∉ α₁ ∧ w ∉ α₁ ∧ (u, w) ∈ combDirEdges tris_sd1

  have hOffSymm : ∀ {u w : Fin N_sd1}, OffAdj u w → OffAdj w u := by
    rintro u w ⟨hu, hw, huw⟩
    exact ⟨hw, hu, hOri1.2.2.2.2.2.1 (u, w) huw⟩

  have hOffRTGSymm : ∀ {x y : Fin N_sd1},
      Relation.ReflTransGen OffAdj x y → Relation.ReflTransGen OffAdj y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hyz ih => exact Relation.ReflTransGen.head (hOffSymm hyz) ih

  have hFaceOff1 : ∀ i : Fin tris_ori.length, fc1tpbFaceVert tris_ori i ∉ α₁ :=
    hFaceNotMemLift hComb1 α₀ hLen0 hNodup0 hEdges0

  have hTreeEdgeOff1 : ∀ e ∈ T_star, fc1tpbEdgeVert tris_ori e.1 e.2 ∉ α₁ := by
    intro e he_T hmem
    have he_undir := hT_sub he_T
    obtain ⟨he_dir_fin, he_lt⟩ := Finset.mem_filter.mp he_undir
    have he_dir : (e.1, e.2) ∈ combDirEdges tris_ori := List.mem_toFinset.mp he_dir_fin
    have he_ge : N₁ ≤ (fc1tpbEdgeVert tris_ori e.1 e.2).val := (hEdgeRange1 e.1 e.2 he_dir).1
    rcases (hα₁_mem (fc1tpbEdgeVert tris_ori e.1 e.2)).mp hmem with ⟨v, _, hv_eq⟩ | ⟨k, hk_eq⟩
    · have hval := congrArg Fin.val hv_eq
      dsimp only [fc1tpbOrigVert] at hval
      have hv_lt : v.val < N₁ := v.isLt
      omega
    · let u_k := α₀[k.val]'k.isLt
      let w_k := α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hPairEq : ({e.1, e.2} : Finset (Fin N₁)) = {u_k, w_k} :=
        (hEdgeInj1 e.1 e.2 u_k w_k he_dir (hEdges0 k)).mp hk_eq
      have he1_in : e.1 ∈ ({u_k, w_k} : Finset (Fin N₁)) := by
        rw [← hPairEq]; simp
      have he2_in : e.2 ∈ ({u_k, w_k} : Finset (Fin N₁)) := by
        rw [← hPairEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in he2_in
      have hne_e : e.1 ≠ e.2 := ne_of_lt he_lt
      have hmm_eq : fc1tpbMinMaxPair u_k w_k = e := by
        rcases he1_in with h1u | h1w <;> rcases he2_in with h2u | h2w
        · exfalso; exact hne_e (h1u.trans h2u.symm)
        · rw [← h1u, ← h2w]
          unfold fc1tpbMinMaxPair
          simp only [he_lt, ↓reduceIte]
        · rw [← h1w, ← h2u]
          have hnlt : ¬ e.2 < e.1 := lt_asymm he_lt
          unfold fc1tpbMinMaxPair
          simp only [hnlt, ↓reduceIte]
        · exfalso; exact hne_e (h1w.trans h2w.symm)
      exact (hTC_cyc k).2 (hmm_eq ▸ he_T)

  have hTriDirSpoke1 : ∀ (i : Fin tris_ori.length) (x y : Fin N₁),
      fc1tpbTriHasDirEdge (tris_ori[i.val]'i.isLt) x y →
      (fc1tpbEdgeVert tris_ori x y, fc1tpbFaceVert tris_ori i) ∈ combDirEdges tris_sd1 := by
    intro i x y hhas
    have hsp := hSpokes1 i
    rcases hhas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsp.2.2.2.1
    · exact hsp.2.2.2.2.1
    · exact hsp.2.2.2.2.2

  have hFaceStep1 : ∀ i j : Fin tris_ori.length,
      fc1tpbDualTreeAdj tris_ori T_star i j →
      Relation.ReflTransGen OffAdj (fc1tpbFaceVert tris_ori i) (fc1tpbFaceVert tris_ori j) := by
    rintro i j ⟨e, he_T, ⟨hi_e, hj_e⟩ | ⟨hi_e, hj_e⟩⟩
    · let u_e := fc1tpbEdgeVert tris_ori e.1 e.2
      have hue_off : u_e ∉ α₁ := hTreeEdgeOff1 e he_T
      have h1 : (u_e, fc1tpbFaceVert tris_ori i) ∈ combDirEdges tris_sd1 :=
        hTriDirSpoke1 i e.1 e.2 hi_e
      have h2 : (u_e, fc1tpbFaceVert tris_ori j) ∈ combDirEdges tris_sd1 := by
        rw [show u_e = fc1tpbEdgeVert tris_ori e.2 e.1 from hEdgeSymm tris_ori e.1 e.2]
        exact hTriDirSpoke1 j e.2 e.1 hj_e
      exact Relation.ReflTransGen.head
        (hOffSymm ⟨hue_off, hFaceOff1 i, h1⟩)
        (Relation.ReflTransGen.single ⟨hue_off, hFaceOff1 j, h2⟩)
    · let u_e := fc1tpbEdgeVert tris_ori e.1 e.2
      have hue_off : u_e ∉ α₁ := hTreeEdgeOff1 e he_T
      have h1 : (u_e, fc1tpbFaceVert tris_ori i) ∈ combDirEdges tris_sd1 := by
        rw [show u_e = fc1tpbEdgeVert tris_ori e.2 e.1 from hEdgeSymm tris_ori e.1 e.2]
        exact hTriDirSpoke1 i e.2 e.1 hi_e
      have h2 : (u_e, fc1tpbFaceVert tris_ori j) ∈ combDirEdges tris_sd1 :=
        hTriDirSpoke1 j e.1 e.2 hj_e
      exact Relation.ReflTransGen.head
        (hOffSymm ⟨hue_off, hFaceOff1 i, h1⟩)
        (Relation.ReflTransGen.single ⟨hue_off, hFaceOff1 j, h2⟩)

  have hFaceConn1 : ∀ i j : Fin tris_ori.length,
      Relation.ReflTransGen OffAdj (fc1tpbFaceVert tris_ori i) (fc1tpbFaceVert tris_ori j) := by
    intro i j
    have h := hDualConn i j
    induction h with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.trans (hFaceStep1 _ _ hyz)

  have hAttachToFace1 : ∀ u : Fin N_sd1, u ∉ α₁ →
      ∃ i : Fin tris_ori.length, Relation.ReflTransGen OffAdj u (fc1tpbFaceVert tris_ori i) := by
    intro u hu
    rcases hVertTri1 u with ⟨v, rfl⟩ | ⟨a, b, hab_dir, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨i, hvi⟩ := hVertInTri hOri v
      refine ⟨i, Relation.ReflTransGen.single ⟨hu, hFaceOff1 i, ?_⟩⟩
      have hsp := hSpokes1 i
      rcases hvi with h1 | h2 | h3
      · rw [h1]; exact hsp.1
      · rw [h2]; exact hsp.2.1
      · rw [h3]; exact hsp.2.2.1
    · rcases List.mem_flatMap.mp hab_dir with ⟨t, ht, hmem_e⟩
      rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, hteq⟩
      let i : Fin tris_ori.length := ⟨idx, hidx⟩
      have hhas : fc1tpbTriHasDirEdge (tris_ori[i.val]'i.isLt) a b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_e
        unfold fc1tpbTriHasDirEdge
        dsimp only [i]
        rw [hteq]
        rcases hmem_e with heq | heq | heq
        · exact Or.inl (Prod.mk.injEq _ _ _ _ ▸ heq)
        · exact Or.inr (Or.inl (Prod.mk.injEq _ _ _ _ ▸ heq))
        · exact Or.inr (Or.inr (Prod.mk.injEq _ _ _ _ ▸ heq))
      exact ⟨i, Relation.ReflTransGen.single ⟨hu, hFaceOff1 i, hTriDirSpoke1 i a b hhas⟩⟩
    · exact ⟨i, .refl⟩

  have hOffConn1 : ∀ u w : Fin N_sd1, u ∉ α₁ → w ∉ α₁ →
      Relation.ReflTransGen OffAdj u w := by
    intro u w hu hw
    obtain ⟨iu, hiu⟩ := hAttachToFace1 u hu
    obtain ⟨iw, hiw⟩ := hAttachToFace1 w hw
    exact (hiu.trans (hFaceConn1 iu iw)).trans (hOffRTGSymm hiw)

  
  let L₀ : ℕ := α₀.length
  have hL₀_ge3 : 3 ≤ L₀ := hLen0
  let v₀ : Fin N₁ := α₀[0]'(by omega)
  let u_out₀ : Fin N₁ := α₀[1]'(by omega)
  let u_in₀ : Fin N₁ := α₀[L₀ - 1]'(by omega)

  have hu_out_ne_in : u_out₀ ≠ u_in₀ := by
    intro heq
    have hidx := hNodupInj hNodup0 (by omega : 1 < L₀) (by omega : L₀ - 1 < L₀) heq
    omega

  have hv₀_out_dir : (v₀, u_out₀) ∈ combDirEdges tris_ori := by
    have h0 := hEdges0 ⟨0, by omega⟩
    dsimp only at h0
    have hmod : (0 + 1) % α₀.length = 1 := Nat.mod_eq_of_lt (by omega)
    rwa [hGetEq α₀ _ (by omega) hmod] at h0

  have hv₀_in_dir : (v₀, u_in₀) ∈ combDirEdges tris_ori := by
    have hlast := hEdges0 ⟨L₀ - 1, by omega⟩
    dsimp only at hlast
    have hmod : (L₀ - 1 + 1) % α₀.length = 0 := by
      have hsum : L₀ - 1 + 1 = α₀.length := by omega
      rw [hsum, Nat.mod_self]
    rw [hGetEq α₀ _ (by omega) hmod] at hlast
    exact hOri.2.2.2.2.2.1 (u_in₀, v₀) hlast

  obtain ⟨us₀, hus₀_nodup, hv₀_not_us₀, hd3, hPerm₀⟩ := hOri.2.2.2.2.2.2.1 v₀
  let d : ℕ := us₀.length

  have hUs0Hit : ∀ w : Fin N₁, (v₀, w) ∈ combDirEdges tris_ori →
      ∃ r : Fin d, us₀[r.val]'r.isLt = w := by
    intro w hvw
    obtain ⟨z, hwz⟩ := hDirToLink hOri v₀ w hvw
    have hwz_rhs := hPerm₀.mem_iff.mp hwz
    rcases List.mem_map.mp hwz_rhs with ⟨r, _, hpair⟩
    exact ⟨r, (Prod.mk.injEq _ _ _ _ ▸ hpair).1⟩

  have hUs0Dir : ∀ r : Fin d, (v₀, us₀[r.val]'r.isLt) ∈ combDirEdges tris_ori := by
    intro r
    have hmem_rhs :
        (us₀[r.val]'r.isLt,
         us₀[(r.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ∈
          (List.finRange d).map fun i =>
            (us₀[i.val]'i.isLt,
             us₀[(i.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
      List.mem_map_of_mem (List.mem_finRange r)
    exact hLinkToDir (hPerm₀.mem_iff.mpr hmem_rhs)

  obtain ⟨r_out, hr_out⟩ := hUs0Hit u_out₀ hv₀_out_dir
  obtain ⟨r_in, hr_in⟩ := hUs0Hit u_in₀ hv₀_in_dir
  have hr_ne : r_out.val ≠ r_in.val := by
    intro heq
    apply hu_out_ne_in
    rw [← hr_out, ← hr_in]
    exact hGetEq us₀ r_out.isLt r_in.isLt heq

  let v_star1 : Fin N_sd1 := fc1tpbOrigVert tris_ori v₀
  obtain ⟨us'₁, hus'₁_len, hus'₁_nodup, hv_star1_not', hPerm'₁, hus'₁_slots⟩ :=
    hLinkDouble1 v₀ us₀ hus₀_nodup hv₀_not_us₀ hd3 hPerm₀
  let D' : ℕ := us'₁.length
  have hD'_eq : D' = 2 * d := hus'₁_len

  have hα₁_0 : α₁[0]'(by omega) = v_star1 := by
    have hs0 := (hα₁_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
    dsimp only at hs0
    exact hs0

  have hα₁_1 : α₁[1]'(by omega) = us'₁[2 * r_out.val]'(by have := r_out.isLt; omega) := by
    have h1 := (hα₁_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
    dsimp only at h1
    have hmod : (0 + 1) % α₀.length = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hGetEq α₀ _ (by omega) hmod] at h1
    have hev := (hus'₁_slots r_out (by have := r_out.isLt; omega)
      (by have := r_out.isLt; omega)).1
    rw [hr_out] at hev
    exact h1.trans hev.symm

  have hα₁_last :
      α₁[α₁.length - 1]'(by omega) = us'₁[2 * r_in.val]'(by have := r_in.isLt; omega) := by
    have hk := (hα₁_slots ⟨L₀ - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
    dsimp only at hk
    have hmod : (L₀ - 1 + 1) % α₀.length = 0 := by
      have hsum : L₀ - 1 + 1 = α₀.length := by omega
      rw [hsum, Nat.mod_self]
    rw [hGetEq α₀ _ (by omega) hmod] at hk
    have hidx : α₁.length - 1 = 2 * (L₀ - 1) + 1 := by omega
    have hev := (hus'₁_slots r_in (by have := r_in.isLt; omega)
      (by have := r_in.isLt; omega)).1
    rw [hr_in] at hev
    calc α₁[α₁.length - 1]'(by omega)
        = α₁[2 * (L₀ - 1) + 1]'(by omega) := hGetEq α₁ _ _ hidx
      _ = fc1tpbEdgeVert tris_ori u_in₀ v₀ := hk
      _ = fc1tpbEdgeVert tris_ori v₀ u_in₀ := hEdgeSymm tris_ori u_in₀ v₀
      _ = us'₁[2 * r_in.val]'(by have := r_in.isLt; omega) := hev.symm

  have hus'₁_hit : ∀ q : Fin D',
      us'₁[q.val]'q.isLt ∈ α₁ ↔ (q.val = 2 * r_out.val ∨ q.val = 2 * r_in.val) := by
    intro q
    constructor
    · intro hmem
      have hq_lt : q.val < 2 * d := by have := q.isLt; omega
      let r : Fin d := ⟨q.val / 2, by omega⟩
      rcases (show q.val = 2 * r.val ∨ q.val = 2 * r.val + 1 by dsimp [r]; omega) with hev | hod
      · have hslot_eq : us'₁[q.val]'q.isLt = fc1tpbEdgeVert tris_ori v₀ (us₀[r.val]'r.isLt) := by
          rw [hGetEq us'₁ q.isLt (by omega : 2 * r.val < D') hev]
          exact (hus'₁_slots r (by omega) (by omega)).1
        rw [hslot_eq] at hmem
        have hv₀_ur_dir := hUs0Dir r
        have hge_N1 := (hEdgeRange1 v₀ (us₀[r.val]'r.isLt) hv₀_ur_dir).1
        rcases (hα₁_mem _).mp hmem with ⟨v, _, hv_eq⟩ | ⟨k, hk_eq⟩
        · have hval := congrArg Fin.val hv_eq
          dsimp only [fc1tpbOrigVert] at hval
          have hv_lt : v.val < N₁ := v.isLt
          omega
        · let u_k := α₀[k.val]'k.isLt
          let w_k := α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          have hSetEq : ({v₀, us₀[r.val]'r.isLt} : Finset (Fin N₁)) = {u_k, w_k} :=
            (hEdgeInj1 v₀ (us₀[r.val]'r.isLt) u_k w_k hv₀_ur_dir (hEdges0 k)).mp hk_eq
          have hv₀_in : v₀ ∈ ({u_k, w_k} : Finset (Fin N₁)) := by
            rw [← hSetEq]; simp
          have hur_in : us₀[r.val]'r.isLt ∈ ({u_k, w_k} : Finset (Fin N₁)) := by
            rw [← hSetEq]; simp
          have hur_ne_v₀ : us₀[r.val]'r.isLt ≠ v₀ := by
            intro hEqV
            exact hv₀_not_us₀ (hEqV ▸ List.getElem_mem r.isLt)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_in hur_in
          rcases hv₀_in with hv0_uk | hv0_wk
          · have hk0 : k.val = 0 :=
              (hNodupInj hNodup0 (by omega : 0 < α₀.length) k.isLt hv0_uk).symm
            have hmod1 : (k.val + 1) % α₀.length = 1 := by
              rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
            have hwk_eq : w_k = u_out₀ := hGetEq α₀ _ (by omega) hmod1
            rcases hur_in with hur_uk | hur_wk
            · exfalso; exact hur_ne_v₀ (hur_uk.trans hv0_uk.symm)
            · have hur_out : us₀[r.val]'r.isLt = us₀[r_out.val]'r_out.isLt :=
                (hur_wk.trans hwk_eq).trans hr_out.symm
              have hr_eq := hNodupInj hus₀_nodup r.isLt r_out.isLt hur_out
              exact Or.inl (by omega)
          · have hmod0 : (k.val + 1) % α₀.length = 0 :=
              (hNodupInj hNodup0 (by omega : 0 < α₀.length)
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hv0_wk).symm
            have hk_last : k.val = L₀ - 1 := by
              have hk_lt : k.val < α₀.length := k.isLt
              by_cases hlt : k.val + 1 < α₀.length
              · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
              · omega
            have huk_eq : u_k = u_in₀ := hGetEq α₀ k.isLt (by omega) hk_last
            rcases hur_in with hur_uk | hur_wk
            · have hur_in0 : us₀[r.val]'r.isLt = us₀[r_in.val]'r_in.isLt :=
                (hur_uk.trans huk_eq).trans hr_in.symm
              have hr_eq := hNodupInj hus₀_nodup r.isLt r_in.isLt hur_in0
              exact Or.inr (by omega)
            · exfalso; exact hur_ne_v₀ (hur_wk.trans hv0_wk.symm)
      · obtain ⟨i_f, hface_eq⟩ := (hus'₁_slots r (by omega) (by omega)).2
        have hq_eq : us'₁[q.val]'q.isLt = fc1tpbFaceVert tris_ori i_f :=
          (hGetEq us'₁ q.isLt (by omega : 2 * r.val + 1 < D') hod).trans hface_eq
        exfalso
        exact hFaceOff1 i_f (hq_eq ▸ hmem)
    · rintro (hq_out | hq_in)
      · rw [hGetEq us'₁ q.isLt (by have := r_out.isLt; omega) hq_out, ← hα₁_1]
        exact List.getElem_mem _
      · rw [hGetEq us'₁ q.isLt (by have := r_in.isLt; omega) hq_in, ← hα₁_last]
        exact List.getElem_mem _

  
  let s₀ : ℕ := 2 * r_out.val
  have hs₀_lt : s₀ < D' := by have := r_out.isLt; omega
  let us_star : List (Fin N_sd1) := us'₁.drop s₀ ++ us'₁.take s₀
  let D : ℕ := us_star.length
  let p_in : ℕ := (2 * r_in.val + D' - s₀) % D'

  have hPerm_rot : us_star.Perm us'₁ := by
    dsimp only [us_star]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

  have hD_eq : D = D' := hPerm_rot.length_eq
  have hD_ge6 : 6 ≤ D := by omega
  have hus_star_nodup : us_star.Nodup := hPerm_rot.nodup_iff.mpr hus'₁_nodup
  have hv_star1_not : v_star1 ∉ us_star := fun h => hv_star1_not' (hPerm_rot.mem_iff.mp h)

  have hus_star_get : ∀ (r : ℕ) (hr : r < D),
      us_star[r]'hr = us'₁[(r + s₀) % D']'(Nat.mod_lt _ (by omega)) := by
    intro r hr
    have hdrop_len : (us'₁.drop s₀).length = D' - s₀ := List.length_drop
    by_cases hlt : r < D' - s₀
    · have hr_drop : r < (us'₁.drop s₀).length := hdrop_len ▸ hlt
      have h1 : us_star[r]'hr = (us'₁.drop s₀)[r]'hr_drop :=
        List.getElem_append_left hr_drop
      have h2 : (us'₁.drop s₀)[r]'hr_drop = us'₁[s₀ + r]'(by omega) := List.getElem_drop
      have hmod : s₀ + r = (r + s₀) % D' := by
        rw [Nat.mod_eq_of_lt (by omega : r + s₀ < D')]
        omega
      exact (h1.trans h2).trans (hGetEq us'₁ (by omega) _ hmod)
    · have hr_ge : (us'₁.drop s₀).length ≤ r := by omega
      have h1 : us_star[r]'hr = (us'₁.take s₀)[r - (us'₁.drop s₀).length]'(by
          rw [List.length_take]; omega) :=
        List.getElem_append_right hr_ge
      have h2 : (us'₁.take s₀)[r - (us'₁.drop s₀).length]'(by rw [List.length_take]; omega) =
          us'₁[r - (D' - s₀)]'(by omega) := by
        rw [List.getElem_take]
        exact hGetEq us'₁ _ (by omega) (by rw [hdrop_len])
      have hmod : r - (D' - s₀) = (r + s₀) % D' := by
        have hsum : r + s₀ = (r - (D' - s₀)) + D' := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - (D' - s₀) < D')]
      exact (h1.trans h2).trans (hGetEq us'₁ (by omega) _ hmod)

  have hModShift1 : ∀ r : ℕ,
      ((r + 1) % D' + s₀) % D' = ((r + s₀) % D' + 1) % D' := by
    intro r
    calc ((r + 1) % D' + s₀) % D'
        = (r + 1 + s₀) % D' := hModAdd (r + 1) s₀ D'
      _ = (r + s₀ + 1) % D' := by congr 1; omega
      _ = ((r + s₀) % D' + 1) % D' := (hModAdd (r + s₀) 1 D').symm

  let φ : Fin D → Fin D' := fun r => ⟨(r.val + s₀) % D', Nat.mod_lt _ (by omega)⟩
  let ψ : Fin D' → Fin D := fun q =>
    ⟨(q.val + (D' - s₀)) % D', by rw [hD_eq]; exact Nat.mod_lt _ (by omega)⟩

  have hψφ : ∀ r : Fin D, ψ (φ r) = r := by
    intro r
    apply Fin.ext
    dsimp only [φ, ψ]
    calc ((r.val + s₀) % D' + (D' - s₀)) % D'
        = (r.val + s₀ + (D' - s₀)) % D' := hModAdd (r.val + s₀) (D' - s₀) D'
      _ = (r.val + D') % D' := by congr 1; omega
      _ = r.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]

  have hφψ : ∀ q : Fin D', φ (ψ q) = q := by
    intro q
    apply Fin.ext
    dsimp only [φ, ψ]
    calc ((q.val + (D' - s₀)) % D' + s₀) % D'
        = (q.val + (D' - s₀) + s₀) % D' := hModAdd (q.val + (D' - s₀)) s₀ D'
      _ = (q.val + D') % D' := by congr 1; omega
      _ = q.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]

  have hPerm_fin : ((List.finRange D).map φ).Perm (List.finRange D') := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      ((List.nodup_finRange D).map (Function.LeftInverse.injective hψφ))
      (List.nodup_finRange D') ?_
    ext q
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨ψ q, hφψ q⟩⟩

  have hPerm_star :
      (combLinkArrows tris_sd1 v_star1).Perm ((List.finRange D).map fun r =>
        (us_star[r.val]'r.isLt,
         us_star[(r.val + 1) % D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
    have hmap := hPerm_fin.symm.map (fun q : Fin D' =>
      (us'₁[q.val]'q.isLt,
       us'₁[(q.val + 1) % D']'(Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt))))
    rw [List.map_map] at hmap
    have heq_map :
        ((List.finRange D).map
          ((fun q : Fin D' =>
            (us'₁[q.val]'q.isLt,
             us'₁[(q.val + 1) % D']'(Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)))) ∘ φ)) =
        ((List.finRange D).map fun r =>
          (us_star[r.val]'r.isLt,
           us_star[(r.val + 1) % D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
      refine List.map_congr_left ?_
      intro r _
      dsimp only [Function.comp_apply, φ]
      refine Prod.ext (hus_star_get r.val r.isLt).symm ?_
      have h_next := hus_star_get ((r.val + 1) % D) (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      have hmod_D : (r.val + 1) % D = (r.val + 1) % D' :=
        congrArg ((r.val + 1) % ·) hD_eq
      have hmod_eq : ((r.val + 1) % D + s₀) % D' = ((r.val + s₀) % D' + 1) % D' := by
        rw [hmod_D]
        exact hModShift1 r.val
      exact (h_next.trans (hGetEq us'₁ _ _ hmod_eq)).symm
    exact hPerm'₁.trans (heq_map ▸ hmap)

  have hp_in_bounds : 2 ≤ p_in ∧ p_in ≤ D - 2 := by
    dsimp only [p_in]
    have h1 := r_out.isLt
    have h2 := r_in.isLt
    rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hgt
    · have hsum : 2 * r_in.val + D' - s₀ = (2 * r_in.val - s₀) + D' := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * r_in.val - s₀ < D')]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * r_in.val + D' - s₀ < D')]
      omega

  have hus_star_0 : us_star[0]'(by omega) = α₁[1]'(by omega) := by
    rw [hus_star_get 0 (by omega)]
    have hmod : (0 + s₀) % D' = 2 * r_out.val := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hs₀_lt]
    exact (hGetEq us'₁ _ _ hmod).trans hα₁_1.symm

  have hp_in_psi : (ψ ⟨2 * r_in.val, by have := r_in.isLt; omega⟩).val = p_in := by
    dsimp only [ψ, p_in]
    congr 1
    omega

  have hus_star_pin : us_star[p_in]'(by omega) = α₁[α₁.length - 1]'(by omega) := by
    rw [hus_star_get p_in (by omega)]
    have hphi := congrArg Fin.val (hφψ ⟨2 * r_in.val, by have := r_in.isLt; omega⟩)
    dsimp only [φ] at hphi
    rw [hp_in_psi] at hphi
    exact (hGetEq us'₁ _ _ hphi).trans hα₁_last.symm

  have hus_star_hit : ∀ r : Fin D,
      us_star[r.val]'r.isLt ∈ α₁ ↔ (r.val = 0 ∨ r.val = p_in) := by
    intro r
    rw [hus_star_get r.val r.isLt]
    have hiff := hus'₁_hit (φ r)
    dsimp only [φ] at hiff
    rw [hiff]
    constructor
    · rintro (h_out | h_in)
      · have h_fin : φ r = ⟨s₀, hs₀_lt⟩ := Fin.ext h_out
        have hr_eq : r = ψ ⟨s₀, hs₀_lt⟩ := by rw [← hψφ r, h_fin]
        left
        have hval := congrArg Fin.val hr_eq
        dsimp only [ψ] at hval
        have hsum : s₀ + (D' - s₀) = D' := by omega
        rw [hsum, Nat.mod_self] at hval
        exact hval
      · have h_fin : φ r = ⟨2 * r_in.val, by have := r_in.isLt; omega⟩ := Fin.ext h_in
        have hr_eq : r = ψ ⟨2 * r_in.val, by have := r_in.isLt; omega⟩ := by
          rw [← hψφ r, h_fin]
        right
        exact (congrArg Fin.val hr_eq).trans hp_in_psi
    · rintro (hr0 | hrp)
      · left
        rw [hr0, Nat.zero_add]
        exact Nat.mod_eq_of_lt hs₀_lt
      · right
        have hphi := congrArg Fin.val (hφψ ⟨2 * r_in.val, by have := r_in.isLt; omega⟩)
        dsimp only [φ] at hphi
        rw [hp_in_psi] at hphi
        rwa [hrp]

  
  let A_left : Set (Fin N_sd1) :=
    {w | ∃ r : Fin D, 0 < r.val ∧ r.val < p_in ∧ w = us_star[r.val]'r.isLt}
  let A_right : Set (Fin N_sd1) :=
    {w | ∃ r : Fin D, p_in < r.val ∧ w = us_star[r.val]'r.isLt}

  have hAL_off : ∀ w ∈ A_left, w ∉ α₁ := by
    rintro w ⟨r, hr0, hrp, rfl⟩ hmem
    have hor := (hus_star_hit r).mp hmem
    omega

  have hAR_off : ∀ w ∈ A_right, w ∉ α₁ := by
    rintro w ⟨r, hrp, rfl⟩ hmem
    have hor := (hus_star_hit r).mp hmem
    omega

  have hDisj_LR : ∀ w : Fin N_sd1, w ∈ A_left → w ∈ A_right → False := by
    rintro w ⟨rL, _, hrLp, rfl⟩ ⟨rR, hrRp, heq⟩
    have hidx := hNodupInj hus_star_nodup rL.isLt rR.isLt heq
    omega

  have hUsStarEdges : ∀ r : Fin D,
      (v_star1, us_star[r.val]'r.isLt) ∈ combDirEdges tris_sd1 ∧
      (us_star[r.val]'r.isLt, v_star1) ∈ combDirEdges tris_sd1 := by
    intro r
    have hmem_rhs :
        (us_star[r.val]'r.isLt,
         us_star[(r.val + 1) % D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ∈
          (List.finRange D).map fun i =>
            (us_star[i.val]'i.isLt,
             us_star[(i.val + 1) % D]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
      List.mem_map_of_mem (List.mem_finRange r)
    have hfwd := hLinkToDir (hPerm_star.mem_iff.mpr hmem_rhs)
    exact ⟨hfwd, hOri1.2.2.2.2.2.1 _ hfwd⟩

  let IsOffWalk : List (Fin N_sd1) → Prop := fun γ =>
    ∃ hne : 0 < γ.length,
      γ[0]'hne ∈ A_right ∧
      γ[γ.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) ∈ A_left ∧
      (∀ u ∈ γ, u ∉ α₁) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < γ.length,
        (γ[m]'(Nat.lt_of_succ_lt hm), γ[m + 1]'hm) ∈ combDirEdges tris_sd1)

  have hRTGToWalk : ∀ {x y : Fin N_sd1}, x ∉ α₁ →
      Relation.ReflTransGen OffAdj x y →
      ∃ γ : List (Fin N_sd1), ∃ hne : 0 < γ.length,
        γ[0]'hne = x ∧
        γ[γ.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = y ∧
        (∀ u ∈ γ, u ∉ α₁) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < γ.length,
          (γ[m]'(Nat.lt_of_succ_lt hm), γ[m + 1]'hm) ∈ combDirEdges tris_sd1) := by
    intro x y hx hrel
    induction hrel with
    | refl =>
      refine ⟨[x], by simp, rfl, rfl, ?_, ?_⟩
      · intro u hu; simp only [List.mem_singleton] at hu; rwa [hu]
      · intro m hm; simp at hm
    | @tail y z _ hyz ih =>
      obtain ⟨γ, hne, h0, hlast, havoid, hsteps⟩ := ih
      rcases hyz with ⟨_, hz_off, hyz_dir⟩
      refine ⟨γ ++ [z], by simp, ?_, ?_, ?_, ?_⟩
      · exact (List.getElem_append_left hne).trans h0
      · have hge : γ.length ≤ (γ ++ [z]).length - 1 := by simp
        rw [List.getElem_append_right hge]
        simp
      · intro u hu
        rcases List.mem_append.mp hu with hu_γ | hu_z
        · exact havoid u hu_γ
        · simp only [List.mem_singleton] at hu_z
          rwa [hu_z]
      · intro m hm
        have hm_len : m + 1 < γ.length + 1 := by simpa using hm
        by_cases hlt : m + 1 < γ.length
        · have hm0 : m < γ.length := by omega
          rw [List.getElem_append_left hm0, List.getElem_append_left hlt]
          exact hsteps m hlt
        · have hm_eq : m = γ.length - 1 := by omega
          have hm0 : m < γ.length := by omega
          have hm1_ge : γ.length ≤ m + 1 := by omega
          have hleft : (γ ++ [z])[m]'(Nat.lt_of_succ_lt hm) = y := by
            rw [List.getElem_append_left hm0]
            exact (hGetEq γ hm0 (Nat.sub_lt hne Nat.zero_lt_one) hm_eq).trans hlast
          have hright : (γ ++ [z])[m + 1]'hm = z := by
            rw [List.getElem_append_right hm1_ge]
            have hsub : m + 1 - γ.length = 0 := by omega
            simp [hsub]
          rw [hleft, hright]
          exact hyz_dir

  have hExOffWalk : ∃ n : ℕ, ∃ γ : List (Fin N_sd1), γ.length = n ∧ IsOffWalk γ := by
    let w_R0 : Fin N_sd1 := us_star[D - 1]'(by omega)
    let w_L0 : Fin N_sd1 := us_star[1]'(by omega)
    have hw_R0 : w_R0 ∈ A_right := ⟨⟨D - 1, by omega⟩, by dsimp; omega, rfl⟩
    have hw_L0 : w_L0 ∈ A_left := ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
    obtain ⟨γ₀, hne₀, h0₀, hlast₀, havoid₀, hsteps₀⟩ :=
      hRTGToWalk (hAR_off w_R0 hw_R0) (hOffConn1 w_R0 w_L0 (hAR_off w_R0 hw_R0) (hAL_off w_L0 hw_L0))
    exact ⟨γ₀.length, γ₀, rfl, hne₀, h0₀.symm ▸ hw_R0, hlast₀.symm ▸ hw_L0, havoid₀, hsteps₀⟩

  have hBeta1Ex : ∃ (β₁ : List (Fin N_sd1)) (q_L q_R : ℕ),
      3 ≤ β₁.length ∧ β₁.Nodup ∧
      (∀ j : Fin β₁.length,
        (β₁[j.val]'j.isLt,
         β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
          combDirEdges tris_sd1) ∧
      (∀ hβ0 : 0 < β₁.length, β₁[0]'hβ0 = v_star1) ∧
      (∀ u : Fin N_sd1, (u ∈ α₁ ∧ u ∈ β₁) ↔ u = v_star1) ∧
      0 < q_L ∧ q_L < p_in ∧ p_in < q_R ∧ q_R < D ∧
      (∀ hL : q_L < D, ∀ hR : q_R < D, ∀ hβ2 : 2 < β₁.length,
        us_star[q_L]'hL = β₁[β₁.length - 1]'(by omega) ∧
        us_star[q_R]'hR = β₁[1]'(by omega)) := by
    classical
    let n_min : ℕ := Nat.find hExOffWalk
    obtain ⟨γ₁, hγ₁_len, hne₁, hStart₁, hEnd₁, hAvoid₁, hSteps₁⟩ := Nat.find_spec hExOffWalk
    let M : ℕ := γ₁.length
    have hM_ge2 : 2 ≤ M := by
      by_contra hlt2
      have hM1 : M = 1 := by omega
      have h0_eq : γ₁[0]'hne₁ = γ₁[M - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) :=
        hGetEq γ₁ hne₁ _ (by omega)
      exact hDisj_LR (γ₁[0]'hne₁) (h0_eq ▸ hEnd₁) hStart₁

    have hNoRepeat : ∀ (a b : ℕ) (ha : a < M) (hb : b < M),
        a < b → γ₁[a]'ha = γ₁[b]'hb → False := by
      intro a b ha hb hab heq_ab
      let γ_s : List (Fin N_sd1) := γ₁.take a ++ γ₁.drop b
      have htake_len : (γ₁.take a).length = a := List.length_take_of_le (by omega)
      have hdrop_len : (γ₁.drop b).length = M - b := List.length_drop
      have hlen_s : γ_s.length = a + (M - b) := by
        dsimp only [γ_s]
        rw [List.length_append, htake_len, hdrop_len]
      have hne_s : 0 < γ_s.length := by omega
      have hlt_min : γ_s.length < n_min := by omega
      have hStart_s : γ_s[0]'hne_s ∈ A_right := by
        by_cases ha0 : a = 0
        · have hge0 : (γ₁.take a).length ≤ 0 := by omega
          have h1 : γ_s[0]'hne_s = (γ₁.drop b)[0 - (γ₁.take a).length]'(by omega) :=
            List.getElem_append_right hge0
          have h2 : (γ₁.drop b)[0 - (γ₁.take a).length]'(by omega) = γ₁[b]'hb := by
            rw [List.getElem_drop]
            exact hGetEq γ₁ _ hb (by omega)
          have hb_eq_0 : γ₁[b]'hb = γ₁[0]'hne₁ :=
            heq_ab.symm.trans (hGetEq γ₁ ha hne₁ ha0)
          rwa [h1, h2, hb_eq_0]
        · have hlt0 : 0 < (γ₁.take a).length := by omega
          have h1 : γ_s[0]'hne_s = (γ₁.take a)[0]'hlt0 := List.getElem_append_left hlt0
          rw [h1, List.getElem_take]
          exact hStart₁
      have hEnd_s : γ_s[γ_s.length - 1]'(Nat.sub_lt hne_s Nat.zero_lt_one) ∈ A_left := by
        have hge_last : (γ₁.take a).length ≤ γ_s.length - 1 := by omega
        have h1 : γ_s[γ_s.length - 1]'(Nat.sub_lt hne_s Nat.zero_lt_one) =
            (γ₁.drop b)[γ_s.length - 1 - (γ₁.take a).length]'(by omega) :=
          List.getElem_append_right hge_last
        have h2 : (γ₁.drop b)[γ_s.length - 1 - (γ₁.take a).length]'(by omega) =
            γ₁[M - 1]'(Nat.sub_lt hne₁ Nat.zero_lt_one) := by
          rw [List.getElem_drop]
          exact hGetEq γ₁ _ _ (by omega)
        rwa [h1, h2]
      have hAvoid_s : ∀ u ∈ γ_s, u ∉ α₁ := by
        intro u hu
        rcases List.mem_append.mp hu with hu_t | hu_d
        · exact hAvoid₁ u (List.mem_of_mem_take hu_t)
        · exact hAvoid₁ u (List.mem_of_mem_drop hu_d)
      have hSteps_s : ∀ m : ℕ, ∀ hm : m + 1 < γ_s.length,
          (γ_s[m]'(Nat.lt_of_succ_lt hm), γ_s[m + 1]'hm) ∈ combDirEdges tris_sd1 := by
        intro m hm
        by_cases hm1_lt : m + 1 < a
        · have hm0 : m < (γ₁.take a).length := by omega
          have hm1 : m + 1 < (γ₁.take a).length := by omega
          have hL : γ_s[m]'(Nat.lt_of_succ_lt hm) = γ₁[m]'(by omega) := by
            rw [List.getElem_append_left hm0, List.getElem_take]
          have hR : γ_s[m + 1]'hm = γ₁[m + 1]'(by omega) := by
            rw [List.getElem_append_left hm1, List.getElem_take]
          rw [hL, hR]
          exact hSteps₁ m (by omega)
        · by_cases hm1_eq : m + 1 = a
          · have hm0 : m < (γ₁.take a).length := by omega
            have hm1 : (γ₁.take a).length ≤ m + 1 := by omega
            have hL : γ_s[m]'(Nat.lt_of_succ_lt hm) = γ₁[m]'(by omega) := by
              rw [List.getElem_append_left hm0, List.getElem_take]
            have hR : γ_s[m + 1]'hm = γ₁[m + 1]'(by omega) := by
              rw [List.getElem_append_right hm1, List.getElem_drop]
              have h_idx : b + (m + 1 - (γ₁.take a).length) = b := by omega
              exact (hGetEq γ₁ _ hb h_idx).trans
                (heq_ab.symm.trans (hGetEq γ₁ ha (by omega) hm1_eq.symm))
            rw [hL, hR]
            exact hSteps₁ m (by omega)
          · have hm0 : (γ₁.take a).length ≤ m := by omega
            have hm1 : (γ₁.take a).length ≤ m + 1 := by omega
            let k_d : ℕ := b + (m - a)
            have hk_d1 : k_d + 1 < M := by omega
            have hL : γ_s[m]'(Nat.lt_of_succ_lt hm) = γ₁[k_d]'(Nat.lt_of_succ_lt hk_d1) := by
              rw [List.getElem_append_right hm0, List.getElem_drop]
              exact hGetEq γ₁ _ _ (by omega)
            have hR : γ_s[m + 1]'hm = γ₁[k_d + 1]'hk_d1 := by
              rw [List.getElem_append_right hm1, List.getElem_drop]
              exact hGetEq γ₁ _ _ (by omega)
            rw [hL, hR]
            exact hSteps₁ k_d hk_d1
      exact Nat.find_min hExOffWalk hlt_min ⟨γ_s, rfl, hne_s, hStart_s, hEnd_s, hAvoid_s, hSteps_s⟩

    have hγ₁_nodup : γ₁.Nodup := by
      refine List.nodup_iff_injective_get.mpr ?_
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso; exact hNoRepeat i.val j.val i.isLt j.isLt hlt hij
      · exact Fin.ext heq
      · exfalso; exact hNoRepeat j.val i.val j.isLt i.isLt hgt hij.symm

    let β₁ : List (Fin N_sd1) := v_star1 :: γ₁
    have hβ₁_len : β₁.length = M + 1 := rfl
    have hv_star1_mem_a1 : v_star1 ∈ α₁ := hα₁_0 ▸ List.getElem_mem (by omega : 0 < α₁.length)
    have hv_star1_not_γ₁ : v_star1 ∉ γ₁ := fun h => hAvoid₁ v_star1 h hv_star1_mem_a1
    have hβ₁_nodup : β₁.Nodup := List.nodup_cons.mpr ⟨hv_star1_not_γ₁, hγ₁_nodup⟩

    obtain ⟨r_R, hr_R_gt, hγ₁_0_eq⟩ := hStart₁
    obtain ⟨r_L, hr_L_pos, hr_L_lt, hγ₁_last_eq⟩ := hEnd₁

    refine ⟨β₁, r_L.val, r_R.val, by omega, hβ₁_nodup, ?_, fun _ => rfl, ?_,
      hr_L_pos, hr_L_lt, hr_R_gt, r_R.isLt, ?_⟩
    · intro j
      have hj_lt : j.val < M + 1 := j.isLt
      by_cases hj0 : j.val = 0
      · have hmod : (j.val + 1) % β₁.length = 1 := by
          rw [hj0, hβ₁_len]
          exact Nat.mod_eq_of_lt (by omega)
        have hL : β₁[j.val]'j.isLt = v_star1 :=
          hGetEq β₁ j.isLt (by omega : 0 < β₁.length) hj0
        have hR : β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            us_star[r_R.val]'r_R.isLt := by
          have h1 : β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              β₁[1]'(by omega) := hGetEq β₁ _ (by omega) hmod
          exact h1.trans hγ₁_0_eq
        rw [hL, hR]
        exact (hUsStarEdges r_R).1
      · by_cases hj_last : j.val = M
        · have hmod : (j.val + 1) % β₁.length = 0 := by
            rw [hj_last, hβ₁_len, Nat.mod_self]
          have hL : β₁[j.val]'j.isLt = us_star[r_L.val]'r_L.isLt := by
            have h1 : β₁[j.val]'j.isLt = β₁[(M - 1) + 1]'(by omega) :=
              hGetEq β₁ j.isLt (by omega) (by omega)
            exact h1.trans hγ₁_last_eq
          have hR : β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              v_star1 :=
            hGetEq β₁ _ (by omega : 0 < β₁.length) hmod
          rw [hL, hR]
          exact (hUsStarEdges r_L).2
        · let m : ℕ := j.val - 1
          have hm1_lt : m + 1 < M := by omega
          have hmod : (j.val + 1) % β₁.length = (m + 1) + 1 := by
            rw [congrArg ((j.val + 1) % ·) hβ₁_len,
              Nat.mod_eq_of_lt (by omega : j.val + 1 < M + 1)]
            omega
          have hL : β₁[j.val]'j.isLt = γ₁[m]'(Nat.lt_of_succ_lt hm1_lt) := by
            have h1 : β₁[j.val]'j.isLt = β₁[m + 1]'(by omega) :=
              hGetEq β₁ j.isLt (by omega) (by omega)
            exact h1
          have hR : β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              γ₁[m + 1]'hm1_lt := by
            have h1 : β₁[(j.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                β₁[(m + 1) + 1]'(by omega) :=
              hGetEq β₁ _ (by omega) hmod
            exact h1
          rw [hL, hR]
          exact hSteps₁ m hm1_lt
    · intro u
      constructor
      · rintro ⟨hu_a, hu_b⟩
        rcases List.mem_cons.mp hu_b with rfl | hu_g
        · rfl
        · exfalso; exact hAvoid₁ u hu_g hu_a
      · rintro rfl
        exact ⟨hv_star1_mem_a1, List.mem_cons_self⟩
    · intro hL hR hβ2
      constructor
      · have h1 : β₁[β₁.length - 1]'(by omega) = β₁[(M - 1) + 1]'(by omega) :=
          hGetEq β₁ _ (by omega) (by omega)
        exact hγ₁_last_eq.symm.trans h1.symm
      · exact hγ₁_0_eq.symm

  obtain ⟨β₁, q_L, q_R, hβ₁_len3, hβ₁_nodup, hβ₁_edges, hβ₁_0, hInter1,
    hq_L_pos, hq_L_lt, hq_R_gt, hq_R_lt, hβ₁_ends⟩ := hBeta1Ex

  
  obtain ⟨_hOri2, _hNodup2, _hChi2, hEdgeRange2, hEdgeInj2, _hVertTri2,
    hTriFace2, _hSpokes2, hNonFaceEdge2, hLinkDouble2, hLiftSpec2⟩ := id hComb2

  let α : List (Fin N_sd2) := fc1tpbLiftCycle tris_sd1 α₁
  let β : List (Fin N_sd2) := fc1tpbLiftCycle tris_sd1 β₁

  obtain ⟨hα_len_raw, hα_nodup, hα_edges, hα_slots, hα_mem⟩ :=
    hLiftSpec2 α₁ hα₁_len3 hα₁_nodup hα₁_edges
  have hα_len : α.length = 2 * α₁.length := hα_len_raw
  obtain ⟨hβ_len_raw, hβ_nodup, hβ_edges, hβ_slots, hβ_mem⟩ :=
    hLiftSpec2 β₁ hβ₁_len3 hβ₁_nodup hβ₁_edges
  have hβ_len : β.length = 2 * β₁.length := hβ_len_raw

  have hFaceOff_α : ∀ j : Fin tris_sd1.length, fc1tpbFaceVert tris_sd1 j ∉ α :=
    hFaceNotMemLift hComb2 α₁ hα₁_len3 hα₁_nodup hα₁_edges
  have hFaceOff_β : ∀ j : Fin tris_sd1.length, fc1tpbFaceVert tris_sd1 j ∉ β :=
    hFaceNotMemLift hComb2 β₁ hβ₁_len3 hβ₁_nodup hβ₁_edges

  have hLiftChord2 : ∀ (C : List (Fin N_sd1)) (hC3 : 3 ≤ C.length) (hCnd : C.Nodup)
      (hCed : ∀ k : Fin C.length,
        (C[k.val]'k.isLt,
         C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
          combDirEdges tris_sd1)
      (a b : Fin N_sd1),
      (a, b) ∈ combDirEdges tris_sd1 →
      fc1tpbEdgeVert tris_sd1 a b ∈ fc1tpbLiftCycle tris_sd1 C →
      let C' := fc1tpbLiftCycle tris_sd1 C
      ∃ m : Fin C'.length,
        ({fc1tpbOrigVert tris_sd1 a, fc1tpbEdgeVert tris_sd1 a b} : Finset (Fin N_sd2)) =
          {C'[m.val]'m.isLt,
           C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))} := by
    intro C hC3 hCnd hCed a b hab_dir he_mem
    let C' := fc1tpbLiftCycle tris_sd1 C
    obtain ⟨hC'_len_raw, _, _, hC'_slots, hC'_mem⟩ := hLiftSpec2 C hC3 hCnd hCed
    have hC'_len : C'.length = 2 * C.length := hC'_len_raw
    have hge_N : N_sd1 ≤ (fc1tpbEdgeVert tris_sd1 a b).val := (hEdgeRange2 a b hab_dir).1
    rcases (hC'_mem (fc1tpbEdgeVert tris_sd1 a b)).mp he_mem with ⟨v, _, hv_eq⟩ | ⟨r, hr_eq⟩
    · have hval := congrArg Fin.val hv_eq
      dsimp only [fc1tpbOrigVert] at hval
      have hv_lt : v.val < N_sd1 := v.isLt
      omega
    · let u_r := C[r.val]'r.isLt
      let w_r := C[(r.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      have hPairEq : ({a, b} : Finset (Fin N_sd1)) = {u_r, w_r} :=
        (hEdgeInj2 a b u_r w_r hab_dir (hCed r)).mp hr_eq
      have ha_in : a ∈ ({u_r, w_r} : Finset (Fin N_sd1)) := by
        rw [← hPairEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with ha_ur | ha_wr
      · let m : Fin C'.length := ⟨2 * r.val, by have := r.isLt; omega⟩
        refine ⟨m, ?_⟩
        obtain ⟨hs0, hs1⟩ := hC'_slots r (by have := r.isLt; omega) (by have := r.isLt; omega)
        have hmod : (m.val + 1) % C'.length = 2 * r.val + 1 := by
          dsimp only [m]
          exact Nat.mod_eq_of_lt (by have := r.isLt; omega)
        have hL : C'[m.val]'m.isLt = fc1tpbOrigVert tris_sd1 a :=
          hs0.trans (congrArg (fc1tpbOrigVert tris_sd1) ha_ur.symm)
        have hR : C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
            fc1tpbEdgeVert tris_sd1 a b :=
          (hGetEq C' _ (by have := r.isLt; omega) hmod).trans (hs1.trans hr_eq.symm)
        rw [hL, hR]
      · let m : Fin C'.length := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
        let r_next : Fin C.length := ⟨(r.val + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
        refine ⟨m, ?_⟩
        have hs1 := (hC'_slots r (by have := r.isLt; omega) (by have := r.isLt; omega)).2
        have hs_next0 := (hC'_slots r_next (by have := r_next.isLt; omega)
          (by have := r_next.isLt; omega)).1
        have hmod : (m.val + 1) % C'.length = 2 * r_next.val := by
          dsimp only [m, r_next]
          rw [hC'_len]
          have hr_lt : r.val < C.length := r.isLt
          by_cases hlt : r.val + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 * r.val + 1 + 1 < 2 * C.length)]
            omega
          · have hsum1 : r.val + 1 = C.length := by omega
            have hsum2 : 2 * r.val + 1 + 1 = 2 * C.length := by omega
            rw [hsum1, hsum2, Nat.mod_self, Nat.mod_self]
        have hL : C'[m.val]'m.isLt = fc1tpbEdgeVert tris_sd1 a b := hs1.trans hr_eq.symm
        have hR : C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
            fc1tpbOrigVert tris_sd1 a :=
          (hGetEq C' _ (by have := r_next.isLt; omega) hmod).trans
            (hs_next0.trans (congrArg (fc1tpbOrigVert tris_sd1) ha_wr.symm))
        rw [hL, hR, Finset.pair_comm]

  refine ⟨α, β, ?_, hα_nodup, ?_, hβ_nodup, hα_edges, hβ_edges, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · 
    intro hα0 hβ0
    have hα0_eq : α[0]'hα0 = fc1tpbOrigVert tris_sd1 v_star1 := by
      have hs0 := (hα_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at hs0
      exact hs0.trans (congrArg (fc1tpbOrigVert tris_sd1) hα₁_0)
    have hβ0_eq : β[0]'hβ0 = fc1tpbOrigVert tris_sd1 v_star1 := by
      have hs0 := (hβ_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at hs0
      exact hs0.trans (congrArg (fc1tpbOrigVert tris_sd1) (hβ₁_0 (by omega)))
    refine ⟨hα0_eq.trans hβ0_eq.symm, ?_⟩
    intro u
    constructor
    · rintro ⟨hu_α, hu_β⟩
      rcases (hα_mem u).mp hu_α with ⟨x, hx_mem, hx_eq⟩ | ⟨r, hr_eq⟩ <;>
        rcases (hβ_mem u).mp hu_β with ⟨y, hy_mem, hy_eq⟩ | ⟨s, hs_eq⟩
      · have hxy_val : x.val = y.val := by
          have h1 := congrArg Fin.val hx_eq
          have h2 := congrArg Fin.val hy_eq
          dsimp only [fc1tpbOrigVert] at h1 h2
          omega
        have hxy : x = y := Fin.ext hxy_val
        have hx_star : x = v_star1 := (hInter1 x).mp ⟨hx_mem, hxy ▸ hy_mem⟩
        rw [hx_eq, hx_star, ← hα0_eq]
      · exfalso
        have h1 := congrArg Fin.val hx_eq
        have h2 := congrArg Fin.val hs_eq
        dsimp only [fc1tpbOrigVert] at h1
        have hx_lt : x.val < N_sd1 := x.isLt
        have hs_ge := (hEdgeRange2 _ _ (hβ₁_edges s)).1
        omega
      · exfalso
        have heq_val :
            (fc1tpbEdgeVert tris_sd1 (α₁[r.val]'r.isLt)
              (α₁[(r.val + 1) % α₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))).val =
              y.val :=
          congrArg Fin.val (hr_eq.symm.trans hy_eq)
        have hy_lt : y.val < N_sd1 := y.isLt
        have hr_ge :
            N_sd1 ≤ (fc1tpbEdgeVert tris_sd1 (α₁[r.val]'r.isLt)
              (α₁[(r.val + 1) % α₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))).val :=
          (hEdgeRange2 _ _ (hα₁_edges r)).1
        omega
      · exfalso
        let x1 := α₁[r.val]'r.isLt
        let x2 := α₁[(r.val + 1) % α₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        let y1 := β₁[s.val]'s.isLt
        let y2 := β₁[(s.val + 1) % β₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))
        have hSetEq : ({x1, x2} : Finset (Fin N_sd1)) = {y1, y2} :=
          (hEdgeInj2 x1 x2 y1 y2 (hα₁_edges r) (hβ₁_edges s)).mp (hr_eq.symm.trans hs_eq)
        have hx1_in : x1 ∈ ({y1, y2} : Finset (Fin N_sd1)) := by rw [← hSetEq]; simp
        have hx2_in : x2 ∈ ({y1, y2} : Finset (Fin N_sd1)) := by rw [← hSetEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in hx2_in
        have hx1_β : x1 ∈ β₁ := by
          rcases hx1_in with h1 | h2
          · rw [h1]; exact List.getElem_mem _
          · rw [h2]; exact List.getElem_mem _
        have hx2_β : x2 ∈ β₁ := by
          rcases hx2_in with h1 | h2
          · rw [h1]; exact List.getElem_mem _
          · rw [h2]; exact List.getElem_mem _
        have hx1_star : x1 = v_star1 := (hInter1 x1).mp ⟨List.getElem_mem _, hx1_β⟩
        have hx2_star : x2 = v_star1 := (hInter1 x2).mp ⟨List.getElem_mem _, hx2_β⟩
        have hr_idx := hNodupInj hα₁_nodup r.isLt
          (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) (hx1_star.trans hx2_star.symm)
        have hr_lt : r.val < α₁.length := r.isLt
        by_cases hlt : r.val + 1 < α₁.length
        · rw [Nat.mod_eq_of_lt hlt] at hr_idx; omega
        · have hsum : r.val + 1 = α₁.length := by omega
          rw [hsum, Nat.mod_self] at hr_idx; omega
    · rintro rfl
      exact ⟨List.getElem_mem hα0, (hα0_eq.trans hβ0_eq.symm) ▸ List.getElem_mem hβ0⟩
  · 
    intro t ht
    obtain ⟨j, hj_eq⟩ := hTriFace2 t ht
    refine ⟨t.2.2, by simp [dTriFinset], ?_, ?_⟩
    · rw [hj_eq]; exact hFaceOff_α j
    · rw [hj_eq]; exact hFaceOff_β j
  · 
    intro x y hxy hx_cut hy_cut
    have hno_face : ∀ j : Fin tris_sd1.length,
        x ≠ fc1tpbFaceVert tris_sd1 j ∧ y ≠ fc1tpbFaceVert tris_sd1 j := by
      intro j
      constructor
      · rintro rfl
        rcases hx_cut with hx_a | hx_b
        · exact hFaceOff_α j hx_a
        · exact hFaceOff_β j hx_b
      · rintro rfl
        rcases hy_cut with hy_a | hy_b
        · exact hFaceOff_α j hy_a
        · exact hFaceOff_β j hy_b
    obtain ⟨a, b, hab_dir, hxy_set⟩ := hNonFaceEdge2 x y hxy hno_face
    have he_in_xy : fc1tpbEdgeVert tris_sd1 a b ∈ ({x, y} : Finset (Fin N_sd2)) := by
      rw [hxy_set]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_in_xy
    have he_cut : fc1tpbEdgeVert tris_sd1 a b ∈ α ∨ fc1tpbEdgeVert tris_sd1 a b ∈ β := by
      rcases he_in_xy with he_x | he_y
      · exact he_x.symm ▸ hx_cut
      · exact he_y.symm ▸ hy_cut
    rcases he_cut with he_α | he_β
    · obtain ⟨k, hk_set⟩ := hLiftChord2 α₁ hα₁_len3 hα₁_nodup hα₁_edges a b hab_dir he_α
      exact Or.inl ⟨k, hxy_set.trans hk_set⟩
    · obtain ⟨j, hj_set⟩ := hLiftChord2 β₁ hβ₁_len3 hβ₁_nodup hβ₁_edges a b hab_dir he_β
      exact Or.inr ⟨j, hxy_set.trans hj_set⟩
  · 
    intro hα2 hβ2
    dsimp only
    have hα0_star : α[0]'(by omega) = fc1tpbOrigVert tris_sd1 v_star1 := by
      have hs0 := (hα_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at hs0
      exact hs0.trans (congrArg (fc1tpbOrigVert tris_sd1) hα₁_0)
    obtain ⟨us, hus_len, hus_nodup, hv_star_not_us, hPerm_us, hus_slots⟩ :=
      hLinkDouble2 v_star1 us_star hus_star_nodup hv_star1_not (by omega : 3 ≤ D) hPerm_star
    refine ⟨us, hus_nodup, hα0_star ▸ hv_star_not_us, by omega, hα0_star ▸ hPerm_us,
      2 * q_L, 2 * p_in, 2 * q_R, ⟨by omega, by omega, by omega, by omega⟩,
      ?_, ?_, ?_, ?_⟩
    · 
      have hu0 := (hus_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at hu0
      have ha1 := (hα_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
      dsimp only at ha1
      have hmod : (0 + 1) % α₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hGetEq α₁ _ (by omega) hmod, hα₁_0] at ha1
      rw [hus_star_0] at hu0
      exact hu0.trans ha1.symm
    · 
      have huL := (hus_slots ⟨q_L, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at huL
      have hb_end := (hβ₁_ends (by omega) hq_R_lt (by omega)).1
      rw [hb_end] at huL
      have hb_last := (hβ_slots ⟨β₁.length - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
      dsimp only at hb_last
      have hmod : (β₁.length - 1 + 1) % β₁.length = 0 := by
        have hsum : β₁.length - 1 + 1 = β₁.length := by omega
        rw [hsum, Nat.mod_self]
      rw [hGetEq β₁ _ (by omega) hmod, hβ₁_0 (by omega)] at hb_last
      have hidx : β.length - 1 = 2 * (β₁.length - 1) + 1 := by omega
      exact huL.trans ((hEdgeSymm tris_sd1 v_star1 _).trans
        (hb_last.symm.trans (hGetEq β _ _ hidx.symm)))
    · 
      have huA := (hus_slots ⟨p_in, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at huA
      rw [hus_star_pin] at huA
      have ha_last := (hα_slots ⟨α₁.length - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
      dsimp only at ha_last
      have hmod : (α₁.length - 1 + 1) % α₁.length = 0 := by
        have hsum : α₁.length - 1 + 1 = α₁.length := by omega
        rw [hsum, Nat.mod_self]
      rw [hGetEq α₁ _ (by omega) hmod, hα₁_0] at ha_last
      have hidx : α.length - 1 = 2 * (α₁.length - 1) + 1 := by omega
      exact huA.trans ((hEdgeSymm tris_sd1 v_star1 _).trans
        (ha_last.symm.trans (hGetEq α _ _ hidx.symm)))
    · 
      have huR := (hus_slots ⟨q_R, hq_R_lt⟩ (by dsimp; omega) (by dsimp; omega)).1
      dsimp only at huR
      have hb_start := (hβ₁_ends (by omega) hq_R_lt (by omega)).2
      rw [hb_start] at huR
      have hb1 := (hβ_slots ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
      dsimp only at hb1
      have hmod : (0 + 1) % β₁.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hGetEq β₁ _ (by omega) hmod, hβ₁_0 (by omega)] at hb1
      exact huR.trans hb1.symm


theorem fc1tp_bary_subdiv_and_transverse_cut_cycles : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      (N₁ : ℤ) - ((combUndirEdges N₁ tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 →
      ∃ (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
        (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (α β : List (Fin N_sd)),
        IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β :=
by
  intro N₁ tris_ori hOri hNodup hChi
  let N_sd1 : ℕ := fc1tpbSdNumVerts N₁ tris_ori
  let tris_sd1 : List (CombTri N_sd1) := fc1tpbSdTris tris_ori
  let N_sd2 : ℕ := fc1tpbSdNumVerts N_sd1 tris_sd1
  let tris_sd2 : List (CombTri N_sd2) := fc1tpbSdTris tris_sd1
  let ι_1 : (Fin N_sd1 → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := fc1tpbSdIota tris_ori
  let ι_2 : (Fin N_sd2 → ℝ) →ₗ[ℝ] (Fin N_sd1 → ℝ) := fc1tpbSdIota tris_sd1
  let ι_sd : (Fin N_sd2 → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) := ι_1.comp ι_2
  obtain ⟨T_star, α₀, hTC⟩ :=
    fc1tp_bary_tree_cotree_primal_cycle N₁ tris_ori hOri hNodup hChi
  have hComb1 : FC1TPBSdCombSpec N₁ tris_ori :=
    fc1tp_bary_sd_comb_and_links N₁ tris_ori hOri hNodup hChi
  have hOri1 : IsClosedOriSurf2 N_sd1 tris_sd1 := hComb1.1
  have hNodup1 : (tris_sd1.map dTriFinset).Nodup := hComb1.2.1
  have hChi1 :
      (N_sd1 : ℤ) - ((combUndirEdges N_sd1 tris_sd1).card : ℤ) + (tris_sd1.length : ℤ) = 0 :=
    hComb1.2.2.1
  have hComb2 : FC1TPBSdCombSpec N_sd1 tris_sd1 :=
    fc1tp_bary_sd_comb_and_links N_sd1 tris_sd1 hOri1 hNodup1 hChi1
  obtain ⟨α, β, hCut⟩ :=
    fc1tp_bary_sd1_transverse_beta_and_sd2_cut N₁ tris_ori T_star α₀
      hOri hNodup hTC hComb1 hComb2
  have hGeom1 : FC1TPBSdGeomSpec N₁ tris_ori :=
    fc1tp_bary_sd_carrier_and_det N₁ tris_ori hOri hNodup
  have hGeom2 : FC1TPBSdGeomSpec N_sd1 tris_sd1 :=
    fc1tp_bary_sd_carrier_and_det N_sd1 tris_sd1 hOri1 hNodup1
  have hMaps2 : Set.MapsTo ι_2
      (surf2Carrier N_sd2 (tris_sd2.map dTriFinset))
      (surf2Carrier N_sd1 (tris_sd1.map dTriFinset)) := by
    rw [Set.mapsTo_iff_image_subset, hGeom2.2.1]
  have hInj_sd : Set.InjOn ι_sd (surf2Carrier N_sd2 (tris_sd2.map dTriFinset)) := by
    dsimp only [ι_sd]
    rw [LinearMap.coe_comp]
    exact hGeom1.1.comp hGeom2.1 hMaps2
  have hImg_sd :
      ι_sd '' (surf2Carrier N_sd2 (tris_sd2.map dTriFinset)) =
        surf2Carrier N₁ (tris_ori.map dTriFinset) := by
    dsimp only [ι_sd]
    rw [LinearMap.coe_comp, Set.image_comp, hGeom2.2.1, hGeom1.2.1]
  have hHit_sd : ∀ v : Fin N₁, ∃ u : Fin N_sd2, ι_sd (Pi.single u 1) = Pi.single v 1 := by
    intro v
    refine ⟨fc1tpbOrigVert tris_sd1 (fc1tpbOrigVert tris_ori v), ?_⟩
    dsimp only [ι_sd]
    rw [LinearMap.comp_apply]
    exact (congrArg ι_1 (hGeom2.2.2.1 (fc1tpbOrigVert tris_ori v))).trans (hGeom1.2.2.1 v)
  have hTri_sd : ∀ t ∈ tris_sd2, ∃ σ ∈ tris_ori,
      (∀ u ∈ dTriFinset t, ι_sd (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := ι_sd (Pi.single t.1 1)
      let p1 := ι_sd (Pi.single t.2.1 1)
      let p2 := ι_sd (Pi.single t.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro t ht
    obtain ⟨τ, hτ_mem, hτ_inc, hτ_det⟩ := hGeom2.2.2.2 t ht
    obtain ⟨σ, hσ_mem, hσ_inc, hσ_det⟩ := hGeom1.2.2.2 τ hτ_mem
    obtain ⟨hab, hbc, hca⟩ := hOri1.2.2.2.1 τ hτ_mem
    have hBary : ∀ q ∈ simplexCarrier N_sd1 (dTriFinset τ),
        0 ≤ q τ.1 ∧ 0 ≤ q τ.2.1 ∧ 0 ≤ q τ.2.2 ∧
        q τ.1 + q τ.2.1 + q τ.2.2 = 1 ∧
        ι_1 q = q τ.1 • ι_1 (Pi.single τ.1 1) +
                q τ.2.1 • ι_1 (Pi.single τ.2.1 1) +
                q τ.2.2 • ι_1 (Pi.single τ.2.2 1) := by
      intro q hq
      rcases hq with ⟨hq_nn, hq_sum, hq_supp⟩
      have hq_eq : q = q τ.1 • Pi.single τ.1 (1 : ℝ) +
                       q τ.2.1 • Pi.single τ.2.1 (1 : ℝ) +
                       q τ.2.2 • Pi.single τ.2.2 (1 : ℝ) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hia : i = τ.1
        · subst hia
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
          ring
        · by_cases hib : i = τ.2.1
          · subst hib
            rw [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
            ring
          · by_cases hic : i = τ.2.2
            · subst hic
              rw [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
              ring
            · have hi_not : i ∉ dTriFinset τ := by
                simp [dTriFinset, hia, hib, hic]
              rw [hq_supp i hi_not,
                  Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]
              ring
      have hsum_tri : q τ.1 + q τ.2.1 + q τ.2.2 = 1 := by
        have hsub : ∑ i ∈ dTriFinset τ, q i = ∑ i : Fin N_sd1, q i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hq_supp i hi)
        have ha_not : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin N_sd1)) := by
          simp [hab, hca.symm]
        have hb_not : τ.2.1 ∉ ({τ.2.2} : Finset (Fin N_sd1)) := by
          simp [hbc]
        have hcard_sum : ∑ i ∈ dTriFinset τ, q i = q τ.1 + (q τ.2.1 + q τ.2.2) := by
          change ∑ i ∈ insert τ.1 ({τ.2.1, τ.2.2} : Finset (Fin N_sd1)), q i = _
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
        linarith
      refine ⟨hq_nn τ.1, hq_nn τ.2.1, hq_nn τ.2.2, hsum_tri, ?_⟩
      conv_lhs => rw [hq_eq]
      simp only [map_add, map_smul]
    let r0 : Fin N₁ → ℝ := ι_1 (Pi.single τ.1 1)
    let r1 : Fin N₁ → ℝ := ι_1 (Pi.single τ.2.1 1)
    let r2 : Fin N₁ → ℝ := ι_1 (Pi.single τ.2.2 1)
    have hr0 : r0 ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.1 (by simp [dTriFinset])
    have hr1 : r1 ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.2.1 (by simp [dTriFinset])
    have hr2 : r2 ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hσ_inc τ.2.2 (by simp [dTriFinset])
    refine ⟨σ, hσ_mem, ?_, ?_⟩
    · intro u hu
      obtain ⟨hqa, hqb, hqc, hq1, hιq⟩ := hBary (ι_2 (Pi.single u 1)) (hτ_inc u hu)
      change ι_1 (ι_2 (Pi.single u 1)) ∈ simplexCarrier N₁ (dTriFinset σ)
      rw [hιq]
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (mul_nonneg hqa (hr0.1 j)) (mul_nonneg hqb (hr1.1 j)))
          (mul_nonneg hqc (hr2.1 j))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [hr0.2.1, hr1.2.1, hr2.2.1]
        linarith
      · intro j hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hz0 : ι_1 (Pi.single τ.1 1) j = 0 := hr0.2.2 j hj
        have hz1 : ι_1 (Pi.single τ.2.1 1) j = 0 := hr1.2.2 j hj
        have hz2 : ι_1 (Pi.single τ.2.2 1) j = 0 := hr2.2.2 j hj
        rw [hz0, hz1, hz2]
        ring
    · let q0 : Fin N_sd1 → ℝ := ι_2 (Pi.single t.1 1)
      let q1 : Fin N_sd1 → ℝ := ι_2 (Pi.single t.2.1 1)
      let q2 : Fin N_sd1 → ℝ := ι_2 (Pi.single t.2.2 1)
      obtain ⟨_, _, _, hq0_sum, hq0_eq⟩ := hBary q0 (hτ_inc t.1 (by simp [dTriFinset]))
      obtain ⟨_, _, _, hq1_sum, hq1_eq⟩ := hBary q1 (hτ_inc t.2.1 (by simp [dTriFinset]))
      obtain ⟨_, _, _, hq2_sum, hq2_eq⟩ := hBary q2 (hτ_inc t.2.2 (by simp [dTriFinset]))
      have hq0a : q0 τ.1 = 1 - q0 τ.2.1 - q0 τ.2.2 := by linarith
      have hq1a : q1 τ.1 = 1 - q1 τ.2.1 - q1 τ.2.2 := by linarith
      have hq2a : q2 τ.1 = 1 - q2 τ.2.1 - q2 τ.2.2 := by linarith
      have hp0 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.1 1) k =
            r0 k + q0 τ.2.1 * (r1 k - r0 k) + q0 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q0 k = r0 k + q0 τ.2.1 * (r1 k - r0 k) + q0 τ.2.2 * (r2 k - r0 k)
        rw [hq0_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q0 τ.1 * r0 k + q0 τ.2.1 * r1 k + q0 τ.2.2 * r2 k = _
        rw [hq0a]
        ring
      have hp1 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.2.1 1) k =
            r0 k + q1 τ.2.1 * (r1 k - r0 k) + q1 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q1 k = r0 k + q1 τ.2.1 * (r1 k - r0 k) + q1 τ.2.2 * (r2 k - r0 k)
        rw [hq1_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q1 τ.1 * r0 k + q1 τ.2.1 * r1 k + q1 τ.2.2 * r2 k = _
        rw [hq1a]
        ring
      have hp2 : ∀ k : Fin N₁,
          ι_sd (Pi.single t.2.2 1) k =
            r0 k + q2 τ.2.1 * (r1 k - r0 k) + q2 τ.2.2 * (r2 k - r0 k) := by
        intro k
        change ι_1 q2 k = r0 k + q2 τ.2.1 * (r1 k - r0 k) + q2 τ.2.2 * (r2 k - r0 k)
        rw [hq2_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change q2 τ.1 * r0 k + q2 τ.2.1 * r1 k + q2 τ.2.2 * r2 k = _
        rw [hq2a]
        ring
      have hDetProd :
          det2D (ι_sd (Pi.single t.2.1 1) σ.2.1 - ι_sd (Pi.single t.1 1) σ.2.1,
                 ι_sd (Pi.single t.2.1 1) σ.2.2 - ι_sd (Pi.single t.1 1) σ.2.2)
                (ι_sd (Pi.single t.2.2 1) σ.2.1 - ι_sd (Pi.single t.1 1) σ.2.1,
                 ι_sd (Pi.single t.2.2 1) σ.2.2 - ι_sd (Pi.single t.1 1) σ.2.2) =
          det2D (q1 τ.2.1 - q0 τ.2.1, q1 τ.2.2 - q0 τ.2.2)
                (q2 τ.2.1 - q0 τ.2.1, q2 τ.2.2 - q0 τ.2.2) *
          det2D (r1 σ.2.1 - r0 σ.2.1, r1 σ.2.2 - r0 σ.2.2)
                (r2 σ.2.1 - r0 σ.2.1, r2 σ.2.2 - r0 σ.2.2) := by
        rw [hp0 σ.2.1, hp0 σ.2.2, hp1 σ.2.1, hp1 σ.2.2, hp2 σ.2.1, hp2 σ.2.2]
        unfold det2D
        dsimp only
        ring
      dsimp only
      rw [hDetProd]
      exact mul_pos hτ_det hσ_det
  exact ⟨N_sd2, tris_sd2, ι_sd, α, β,
    hComb2.1, hComb2.2.1, hComb2.2.2.1,
    hInj_sd, hImg_sd, hHit_sd, hTri_sd, hCut⟩


theorem fc1tps_link_walk_and_off_cut_constancy : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (α β : List (Fin N_sd)),
      IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β →
      IsFC1TPSLinkAndSlotSpec tris_sd α β :=
by
  intro N₁ tris_ori N_sd tris_sd ι_sd α β hCut
  rcases hCut with ⟨hOri, hNodupF, _, _, _, _, _, hLa3, hNodupA, hLb3, hNodupB,
    hEdgesA, hEdgesB, hInter, hOffCut, hFull, hLinkStar⟩
  have hDistinct : ∀ t ∈ tris_sd, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    hOri.2.2.2.1
  have hSymmEdge : ∀ e ∈ combDirEdges tris_sd, (e.2, e.1) ∈ combDirEdges tris_sd :=
    hOri.2.2.2.2.2.1
  have hLinkAll : ∀ v : Fin N_sd, ∃ us : List (Fin N_sd),
      us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
    hOri.2.2.2.2.2.2.1
  have h0a : 0 < α.length := by omega
  have h0b : 0 < β.length := by omega
  have hBaseEq : α[0]'h0a = β[0]'h0b := (hInter h0a h0b).1
  have hInterIff : ∀ u : Fin N_sd, (u ∈ α ∧ u ∈ β) ↔ u = α[0]'h0a := (hInter h0a h0b).2
  have hLen : 3 ≤ α.length ∧ 3 ≤ β.length := ⟨hLa3, hLb3⟩

  
  have hBdryCorner : ∀ w : Fin (2 * α.length + 2 * β.length),
      (w.val = 0 ∨ w.val = α.length ∨ w.val = α.length + β.length ∨
        w.val = 2 * α.length + β.length) →
      fc1tpsBdryOrig α β w = α[0]'h0a := by
    intro w hw
    unfold fc1tpsBdryOrig
    split_ifs <;> first | rfl | omega

  have hBdryAlpha : ∀ (w : Fin (2 * α.length + 2 * β.length)) (k : ℕ) (hk : k < α.length),
      0 < k → (w.val = k ∨ w.val = 2 * α.length + β.length - k) →
      fc1tpsBdryOrig α β w = α[k]'hk := by
    intro w k hk hk_pos hw
    rcases hw with hw | hw
    · unfold fc1tpsBdryOrig
      split_ifs
      · omega
      · simp only [hw]
      all_goals omega
    · unfold fc1tpsBdryOrig
      split_ifs
      · omega
      · omega
      · omega
      · omega
      · omega
      · have h_idx : 2 * α.length + β.length - w.val = k := by omega
        simp only [h_idx]
      all_goals omega

  have hBdryBeta : ∀ (w : Fin (2 * α.length + 2 * β.length)) (j : ℕ) (hj : j < β.length),
      0 < j → (w.val = 2 * α.length + β.length + j ∨ w.val = α.length + β.length - j) →
      fc1tpsBdryOrig α β w = β[j]'hj := by
    intro w j hj hj_pos hw
    rcases hw with hw | hw
    · unfold fc1tpsBdryOrig
      split_ifs
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have h_idx : w.val - (2 * α.length + β.length) = j := by omega
        simp only [h_idx]
    · unfold fc1tpsBdryOrig
      split_ifs
      · omega
      · omega
      · omega
      · have h_idx : α.length + β.length - w.val = j := by omega
        simp only [h_idx]
      all_goals omega

  have hOrig : ∀ v x : Fin N_sd, fc1tpsOrig α β (fc1tpsLiftCorner tris_sd α β v x) = v := by
    intro v x
    unfold fc1tpsLiftCorner
    rw [dif_pos hLen]
    by_cases hv0 : v = α[0]'h0a
    · rw [dif_pos hv0]
      dsimp only [fc1tpsOrig]
      rw [Fin.addCases_right]
      refine (hBdryCorner _ ?_).trans hv0.symm
      dsimp only
      split_ifs <;> omega
    · rw [dif_neg hv0]
      by_cases hvα : v ∈ α
      · rw [dif_pos hvα]
        dsimp only [fc1tpsOrig]
        rw [Fin.addCases_right]
        set k := List.idxOf v α
        have hk_lt : k < α.length := List.idxOf_lt_length_of_mem hvα
        have hv_eq : α[k]'hk_lt = v := List.getElem_idxOf hk_lt
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_z : k = 0 := by omega
          exact hv0 (by simpa [hk_z] using hv_eq.symm)
        refine (hBdryAlpha _ k hk_lt hk_pos ?_).trans hv_eq
        dsimp only
        split_ifs <;> omega
      · rw [dif_neg hvα]
        by_cases hvβ : v ∈ β
        · rw [dif_pos hvβ]
          dsimp only [fc1tpsOrig]
          rw [Fin.addCases_right]
          set j := List.idxOf v β
          have hj_lt : j < β.length := List.idxOf_lt_length_of_mem hvβ
          have hv_eq : β[j]'hj_lt = v := List.getElem_idxOf hj_lt
          have hj_ne0 : j ≠ 0 := by
            intro hj0
            have hv_b0 : β[0]'h0b = v := by simpa [hj0] using hv_eq
            exact hv0 (hv_b0.symm.trans hBaseEq.symm)
          have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne0
          refine (hBdryBeta _ j hj_lt hj_pos ?_).trans hv_eq
          dsimp only
          rw [if_neg hj_ne0]
          split_ifs <;> omega
        · rw [dif_neg hvβ]
          dsimp only [fc1tpsOrig]
          rw [Fin.addCases_left]
          rfl

  have hSlit : ∀ t ∈ tris_sd,
      (fc1tpsSlitTri tris_sd α β t).card = 3 ∧
      (fc1tpsSlitTri tris_sd α β t).image (fc1tpsOrig α β) = dTriFinset t := by
    intro t ht
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    have hImg : (fc1tpsSlitTri tris_sd α β t).image (fc1tpsOrig α β) = dTriFinset t := by
      unfold fc1tpsSlitTri dTriFinset
      simp only [Finset.image_insert, Finset.image_singleton, hOrig]
    refine ⟨?_, hImg⟩
    have hCardOrig : (dTriFinset t).card = 3 := by
      unfold dTriFinset
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h31.symm]
    have hGe : 3 ≤ (fc1tpsSlitTri tris_sd α β t).card := by
      have hle := Finset.card_image_le (s := fc1tpsSlitTri tris_sd α β t) (f := fc1tpsOrig α β)
      rw [hImg, hCardOrig] at hle
      exact hle
    have hLe : (fc1tpsSlitTri tris_sd α β t).card ≤ 3 := by
      unfold fc1tpsSlitTri
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))))
    omega

  have hNodupD : (fc1tpsTrisD tris_sd α β).Nodup := by
    have hMapEq : (fc1tpsTrisD tris_sd α β).map (Finset.image (fc1tpsOrig α β)) =
        tris_sd.map dTriFinset := by
      unfold fc1tpsTrisD
      rw [List.map_map]
      exact List.map_congr_left (fun t ht => (hSlit t ht).2)
    exact List.Nodup.of_map (Finset.image (fc1tpsOrig α β)) (hMapEq.symm ▸ hNodupF)

  
  have hArrowProps : ∀ v x y : Fin N_sd, (x, y) ∈ combLinkArrows tris_sd v →
      (v, x) ∈ combDirEdges tris_sd ∧
      ∃ t ∈ tris_sd, ({v, x, y} : Finset (Fin N_sd)) = dTriFinset t := by
    intro v x y hmem
    unfold combLinkArrows at hmem
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    by_cases hv1 : v = t.1
    · rw [if_pos hv1] at hopt
      injection hopt with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨List.mem_flatMap.mpr ⟨t, ht, by simp [hv1]⟩, t, ht, ?_⟩
      ext z; simp [dTriFinset, hv1]
    · by_cases hv2 : v = t.2.1
      · rw [if_neg hv1, if_pos hv2] at hopt
        injection hopt with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨List.mem_flatMap.mpr ⟨t, ht, by simp [hv2]⟩, t, ht, ?_⟩
        ext z; simp [dTriFinset, hv2]; tauto
      · by_cases hv3 : v = t.2.2
        · rw [if_neg hv1, if_neg hv2, if_pos hv3] at hopt
          injection hopt with hpair
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨List.mem_flatMap.mpr ⟨t, ht, by simp [hv3]⟩, t, ht, ?_⟩
          ext z; simp [dTriFinset, hv3]; tauto
        · rw [if_neg hv1, if_neg hv2, if_neg hv3] at hopt
          cases hopt

  have hEdgeToArrow : ∀ v x : Fin N_sd, (v, x) ∈ combDirEdges tris_sd →
      ∃ y : Fin N_sd, (x, y) ∈ combLinkArrows tris_sd v := by
    intro v x hedge
    unfold combDirEdges at hedge
    rcases List.mem_flatMap.mp hedge with ⟨t, ht, hpair⟩
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      rw [if_pos rfl]
    · refine ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      rw [if_neg h12.symm, if_pos rfl]
    · refine ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      rw [if_neg h31, if_neg h23.symm, if_pos rfl]

  have hPairEq : ∀ {a b c d : Fin N_sd},
      ({a, b} : Finset (Fin N_sd)) = {c, d} → a ≠ b →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hEq hne
    have ha : a ∈ ({c, d} : Finset (Fin N_sd)) := hEq ▸ by simp
    have hb : b ∈ ({c, d} : Finset (Fin N_sd)) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne

  have hWalkRot : ∀ (v : Fin N_sd) (us₀ : List (Fin N_sd)) (s₀ : ℕ) (hs₀ : s₀ < us₀.length),
      us₀.Nodup → v ∉ us₀ → 3 ≤ us₀.length →
      (combLinkArrows tris_sd v).Perm ((List.finRange us₀.length).map fun i =>
        (us₀[i.val]'i.isLt,
         us₀[(i.val + 1) % us₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      let L := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length (us₀[s₀]'hs₀)
      L.Perm us₀ ∧
      L.Nodup ∧
      v ∉ L ∧
      L.length = us₀.length ∧
      (∀ (q : ℕ) (hq : q < L.length),
        L[q]'hq = us₀[(s₀ + q) % us₀.length]'(Nat.mod_lt _ (by omega))) ∧
      (s₀ = 0 → L = us₀) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange L.length).map fun i =>
        (L[i.val]'i.isLt,
         L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro v us₀ s₀ hs₀ hus₀ hv_not hd3 hPerm₀
    set d := us₀.length
    have hd_pos : 0 < d := by omega
    have hLenArrows : (combLinkArrows tris_sd v).length = d := by
      simpa using hPerm₀.length_eq
    have hNext : ∀ (r : ℕ) (hr : r < d),
        fc1tpsLinkNext tris_sd v (us₀[r]'hr) = us₀[(r + 1) % d]'(Nat.mod_lt _ hd_pos) := by
      intro r hr
      have hmem_arr : (us₀[r]'hr, us₀[(r + 1) % d]'(Nat.mod_lt _ hd_pos)) ∈
          combLinkArrows tris_sd v :=
        hPerm₀.mem_iff.mpr (List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩)
      unfold fc1tpsLinkNext
      cases hfind : (combLinkArrows tris_sd v).find? (fun p => p.1 == us₀[r]'hr) with
      | none =>
        exfalso
        have hnone := (List.find?_eq_none.mp hfind) _ hmem_arr
        simp at hnone
      | some p =>
        have hp_mem : p ∈ combLinkArrows tris_sd v := List.mem_of_find?_eq_some hfind
        have hp_true := List.find?_some hfind
        have hp1 : p.1 = us₀[r]'hr := beq_iff_eq.mp hp_true
        rcases List.mem_map.mp (hPerm₀.mem_iff.mp hp_mem) with ⟨i, _, hi_eq⟩
        have hi1 : us₀[i.val]'i.isLt = p.1 := congrArg Prod.fst hi_eq
        have hi2 : us₀[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos) = p.2 := congrArg Prod.snd hi_eq
        have hir : i.val = r := (List.Nodup.getElem_inj_iff hus₀).mp (hi1.trans hp1)
        dsimp only
        rw [← hi2]
        simp only [hir]
    let elemAt : ℕ → Fin N_sd := fun a => us₀[a % d]'(Nat.mod_lt a hd_pos)
    have hNextElem : ∀ a : ℕ, fc1tpsLinkNext tris_sd v (elemAt a) = elemAt (a + 1) := by
      intro a
      dsimp only [elemAt]
      rw [hNext (a % d) (Nat.mod_lt a hd_pos)]
      have hmod : (a % d + 1) % d = (a + 1) % d := Nat.mod_add_mod a d 1
      simp only [hmod]
    have hWalkMap : ∀ (m a : ℕ),
        fc1tpsLinkWalk tris_sd v m (elemAt a) = (List.range m).map (fun q => elemAt (a + q)) := by
      intro m
      induction m with
      | zero => intro a; rfl
      | succ m ih =>
        intro a
        simp only [fc1tpsLinkWalk, hNextElem a, ih (a + 1), List.range_succ_eq_map,
          List.map_cons, Nat.add_zero, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        dsimp only [Function.comp_apply]
        have h_add : a + 1 + q = a + Nat.succ q := by omega
        rw [h_add]
    intro L
    have hs0_elem : us₀[s₀]'hs₀ = elemAt s₀ := by
      dsimp only [elemAt]
      have hmod : s₀ % d = s₀ := Nat.mod_eq_of_lt hs₀
      simp only [hmod]
    let idxRot : List ℕ := (List.range d).map (fun q => (s₀ + q) % d)
    have hL_eq_range : L = (List.range d).map (fun q => elemAt (s₀ + q)) := by
      dsimp only [L]
      rw [hLenArrows, hs0_elem, hWalkMap d s₀]
    have hL_eq_rot : L = idxRot.map elemAt := by
      rw [hL_eq_range]
      dsimp only [idxRot]
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      dsimp only [Function.comp_apply, elemAt]
      simp only [Nat.mod_mod]
    have hr1 : List.range d = List.range (d - s₀) ++ (List.range s₀).map ((d - s₀) + ·) := by
      calc List.range d = List.range ((d - s₀) + s₀) := congrArg List.range (by omega)
        _ = List.range (d - s₀) ++ (List.range s₀).map ((d - s₀) + ·) := List.range_add
    have hIdxRot_split : idxRot = (List.range (d - s₀)).map (s₀ + ·) ++ List.range s₀ := by
      dsimp only [idxRot]
      rw [hr1, List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro q hq
        have hq_lt : q < d - s₀ := List.mem_range.mp hq
        exact Nat.mod_eq_of_lt (by omega)
      · conv_rhs => rw [← List.map_id (List.range s₀)]
        apply List.map_congr_left
        intro x hx
        have hx_lt : x < s₀ := List.mem_range.mp hx
        dsimp only [Function.comp_apply, id_eq]
        have h_eq : s₀ + (d - s₀ + x) = x + d := by omega
        rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hRange_split : List.range d = List.range s₀ ++ (List.range (d - s₀)).map (s₀ + ·) := by
      calc List.range d = List.range (s₀ + (d - s₀)) := congrArg List.range (by omega)
        _ = List.range s₀ ++ (List.range (d - s₀)).map (s₀ + ·) := List.range_add
    have hIdxPerm : idxRot.Perm (List.range d) := by
      rw [hIdxRot_split, hRange_split]
      exact List.perm_append_comm
    have hRangeElem : (List.range d).map elemAt = us₀ := by
      apply List.ext_getElem
      · simp [d]
      · intro q hq1 hq2
        simp only [List.getElem_map, List.getElem_range, elemAt]
        have hmod : q % d = q := Nat.mod_eq_of_lt hq2
        simp only [hmod]
    have hLPerm : L.Perm us₀ := by
      rw [hL_eq_rot, ← hRangeElem]
      exact hIdxPerm.map elemAt
    have hLNodup : L.Nodup := hLPerm.nodup_iff.mpr hus₀
    have hv_notL : v ∉ L := fun h => hv_not (hLPerm.mem_iff.mp h)
    have hLLen : L.length = d := hLPerm.length_eq
    have hLGet : ∀ (q : ℕ) (hq : q < L.length),
        L[q]'hq = us₀[(s₀ + q) % d]'(Nat.mod_lt _ hd_pos) := by
      intro q hq
      have hq_d : q < d := hLLen ▸ hq
      have hL_q : L[q]'hq = ((List.range d).map (fun r => elemAt (s₀ + r)))[q]'(by simp [hq_d]) := by
        simp only [← hL_eq_range]
      rw [hL_q, List.getElem_map, List.getElem_range]
    have hLs0 : s₀ = 0 → L = us₀ := by
      intro hs0_zero
      apply List.ext_getElem hLLen
      intro q hq1 hq2
      rw [hLGet q hq1]
      have hmod : (s₀ + q) % d = q := by
        rw [hs0_zero, Nat.zero_add]
        exact Nat.mod_eq_of_lt hq2
      simp only [hmod]
    let pairAt : ℕ → Fin N_sd × Fin N_sd := fun r => (elemAt r, elemAt (r + 1))
    have hPairsL : ((List.finRange L.length).map fun i =>
        (L[i.val]'i.isLt, L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        idxRot.map pairAt := by
      apply List.ext_getElem
      · simp [idxRot, hLLen]
      · intro q hq1 hq2
        have hq_d : q < d := by simpa [idxRot] using hq2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, idxRot,
          List.getElem_range, pairAt]
        rw [hLGet q (by omega), hLGet ((q + 1) % L.length) (Nat.mod_lt _ (by omega))]
        dsimp only [elemAt]
        have hm1 : ((s₀ + q) % d) % d = (s₀ + q) % d := Nat.mod_mod _ _
        have hm2 : (s₀ + (q + 1) % L.length) % d = ((s₀ + q) % d + 1) % d := by
          rw [hLLen, Nat.add_mod s₀ ((q + 1) % d) d, Nat.mod_mod, ← Nat.add_mod,
            Nat.mod_add_mod, ← Nat.add_assoc]
        refine Prod.ext ?_ ?_
        · simp only [hm1]
        · simp only [hm2]
    have hPairs0 : ((List.finRange d).map fun i =>
        (us₀[i.val]'i.isLt, us₀[(i.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        (List.range d).map pairAt := by
      apply List.ext_getElem
      · simp
      · intro q hq1 hq2
        have hq_d : q < d := by simpa using hq2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_range,
          pairAt, elemAt]
        have hm1 : q % d = q := Nat.mod_eq_of_lt hq_d
        refine Prod.ext ?_ rfl
        simp only [hm1]
    have hPermL : (combLinkArrows tris_sd v).Perm ((List.finRange L.length).map fun i =>
        (L[i.val]'i.isLt, L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      rw [hPairsL]
      exact hPerm₀.trans (hPairs0 ▸ (hIdxPerm.map pairAt).symm)
    exact ⟨hLPerm, hLNodup, hv_notL, hLLen, hLGet, hLs0, hPermL⟩

  have hNoAdjCut : ∀ v x y : Fin N_sd, (x, y) ∈ combLinkArrows tris_sd v →
      (v ∈ α ∨ v ∈ β) → (x ∈ α ∨ x ∈ β) → (y ∈ α ∨ y ∈ β) → False := by
    intro v x y harr hv_c hx_c hy_c
    obtain ⟨_, t, ht, hTriEq⟩ := hArrowProps v x y harr
    obtain ⟨z, hz_mem, hz_na, hz_nb⟩ := hOffCut t ht
    rw [← hTriEq] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · exact hv_c.elim hz_na hz_nb
    · exact hx_c.elim hz_na hz_nb
    · exact hy_c.elim hz_na hz_nb

  
  have hVstar : ∀ hα : 3 ≤ α.length, ∀ hβ : 3 ≤ β.length,
      let v_star := α[0]'(by omega)
      let us := fc1tpsLinkWalk tris_sd v_star (combLinkArrows tris_sd v_star).length (α[1]'(by omega))
      let ib_in := List.idxOf (β[β.length - 1]'(by omega)) us
      let ia_in := List.idxOf (α[α.length - 1]'(by omega)) us
      let ib_out := List.idxOf (β[1]'(by omega)) us
      us.Nodup ∧ v_star ∉ us ∧ 8 ≤ us.length ∧
      ∃ (h_ord : 2 ≤ ib_in ∧ ib_in + 2 ≤ ia_in ∧ ia_in + 2 ≤ ib_out ∧ ib_out + 2 ≤ us.length),
        us[0]'(by omega) = α[1]'(by omega) ∧
        us[ib_in]'(by omega) = β[β.length - 1]'(by omega) ∧
        us[ia_in]'(by omega) = α[α.length - 1]'(by omega) ∧
        us[ib_out]'(by omega) = β[1]'(by omega) ∧
        (combLinkArrows tris_sd v_star).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
        (∀ r : Fin us.length,
          (us[r.val]'r.isLt ∈ α ∨ us[r.val]'r.isLt ∈ β) ↔
            (r.val = 0 ∨ r.val = ib_in ∨ r.val = ia_in ∨ r.val = ib_out)) := by
    intro hα hβ v_star us ib_in ia_in ib_out
    obtain ⟨us₀, hus₀_nodup, hv_not₀, hlen4₀, hPerm₀, ib₀, ia₀, ibo₀, h_ord₀,
      hu0_eq, hu_ibin_eq, hu_iain_eq, hu_ibout_eq⟩ := hLinkStar (by omega) (by omega)
    have hRot := hWalkRot v_star us₀ 0 (by omega) hus₀_nodup hv_not₀ (by omega) hPerm₀
    dsimp only at hRot
    have hus_eq : us = us₀ := by
      have hL_eq : fc1tpsLinkWalk tris_sd v_star (combLinkArrows tris_sd v_star).length
          (us₀[0]'(by omega)) = us₀ := hRot.2.2.2.2.2.1 rfl
      dsimp only [us]
      rw [← hu0_eq]
      exact hL_eq
    have hus_nodup : us.Nodup := hus_eq ▸ hus₀_nodup
    have hv_not : v_star ∉ us := hus_eq ▸ hv_not₀
    have hPerm : (combLinkArrows tris_sd v_star).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      rw [hus_eq]
      exact hPerm₀
    have hib_lt : ib₀ < us.length := by rw [hus_eq]; exact lt_trans h_ord₀.2.1 (lt_trans h_ord₀.2.2.1 h_ord₀.2.2.2)
    have hia_lt : ia₀ < us.length := by rw [hus_eq]; exact lt_trans h_ord₀.2.2.1 h_ord₀.2.2.2
    have hibo_lt : ibo₀ < us.length := by rw [hus_eq]; exact h_ord₀.2.2.2
    have h0_lt : 0 < us.length := by rw [hus_eq]; omega
    have hGet0 : us[0]'h0_lt = α[1]'(by omega) := by simpa only [hus_eq] using hu0_eq
    have hGetIbIn : us[ib₀]'hib_lt = β[β.length - 1]'(by omega) := by simpa only [hus_eq] using hu_ibin_eq
    have hGetIaIn : us[ia₀]'hia_lt = α[α.length - 1]'(by omega) := by simpa only [hus_eq] using hu_iain_eq
    have hGetIbOut : us[ibo₀]'hibo_lt = β[1]'(by omega) := by simpa only [hus_eq] using hu_ibout_eq
    have hib_eq : ib_in = ib₀ := by
      dsimp only [ib_in]
      rw [← hGetIbIn]
      exact List.Nodup.idxOf_getElem hus_nodup ib₀ hib_lt
    have hia_eq : ia_in = ia₀ := by
      dsimp only [ia_in]
      rw [← hGetIaIn]
      exact List.Nodup.idxOf_getElem hus_nodup ia₀ hia_lt
    have hibo_eq : ib_out = ibo₀ := by
      dsimp only [ib_out]
      rw [← hGetIbOut]
      exact List.Nodup.idxOf_getElem hus_nodup ibo₀ hibo_lt
    have hv_star_cut : v_star ∈ α ∨ v_star ∈ β := Or.inl (List.getElem_mem h0a)
    have hStepNotCut : ∀ (q : ℕ) (hq : q < us.length),
        (us[q]'hq ∈ α ∨ us[q]'hq ∈ β) →
        ¬ (us[(q + 1) % us.length]'(Nat.mod_lt _ h0_lt) ∈ α ∨
           us[(q + 1) % us.length]'(Nat.mod_lt _ h0_lt) ∈ β) := by
      intro q hq hq_cut hnext_cut
      have harr : (us[q]'hq, us[(q + 1) % us.length]'(Nat.mod_lt _ h0_lt)) ∈
          combLinkArrows tris_sd v_star :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)
      exact hNoAdjCut v_star _ _ harr hv_star_cut hq_cut hnext_cut
    have hc0 : us[0]'h0_lt ∈ α ∨ us[0]'h0_lt ∈ β := by
      rw [hGet0]; exact Or.inl (List.getElem_mem (by omega))
    have hc_ibin : us[ib₀]'hib_lt ∈ α ∨ us[ib₀]'hib_lt ∈ β := by
      rw [hGetIbIn]; exact Or.inr (List.getElem_mem (by omega))
    have hc_iain : us[ia₀]'hia_lt ∈ α ∨ us[ia₀]'hia_lt ∈ β := by
      rw [hGetIaIn]; exact Or.inl (List.getElem_mem (by omega))
    have hc_ibout : us[ibo₀]'hibo_lt ∈ α ∨ us[ibo₀]'hibo_lt ∈ β := by
      rw [hGetIbOut]; exact Or.inr (List.getElem_mem (by omega))
    have hne1 : ib₀ ≠ 1 := by
      intro heq
      have hm : (0 + 1) % us.length = ib₀ := by
        rw [heq, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      exact hStepNotCut 0 h0_lt hc0 (by simpa only [hm] using hc_ibin)
    have hne2 : ia₀ ≠ ib₀ + 1 := by
      intro heq
      have hm : (ib₀ + 1) % us.length = ia₀ := by rw [← heq]; exact Nat.mod_eq_of_lt hia_lt
      exact hStepNotCut ib₀ hib_lt hc_ibin (by simpa only [hm] using hc_iain)
    have hne3 : ibo₀ ≠ ia₀ + 1 := by
      intro heq
      have hm : (ia₀ + 1) % us.length = ibo₀ := by rw [← heq]; exact Nat.mod_eq_of_lt hibo_lt
      exact hStepNotCut ia₀ hia_lt hc_iain (by simpa only [hm] using hc_ibout)
    have hne4 : us.length ≠ ibo₀ + 1 := by
      intro heq
      have hm : (ibo₀ + 1) % us.length = 0 := by rw [← heq, Nat.mod_self]
      exact hStepNotCut ibo₀ hibo_lt hc_ibout (by simpa only [hm] using hc0)
    have h_ord : 2 ≤ ib_in ∧ ib_in + 2 ≤ ia_in ∧ ia_in + 2 ≤ ib_out ∧ ib_out + 2 ≤ us.length := by
      omega
    have h8 : 8 ≤ us.length := by omega
    refine ⟨hus_nodup, hv_not, h8, h_ord, hGet0, ?_, ?_, ?_, hPerm, ?_⟩
    · simpa only [hib_eq] using hGetIbIn
    · simpa only [hia_eq] using hGetIaIn
    · simpa only [hibo_eq] using hGetIbOut
    · intro r
      constructor
      · intro hr_cut
        set u := us[r.val]'r.isLt
        have harr : (u, us[(r.val + 1) % us.length]'(Nat.mod_lt _ h0_lt)) ∈
            combLinkArrows tris_sd v_star :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩)
        have hedge : (v_star, u) ∈ combDirEdges tris_sd := (hArrowProps v_star _ _ harr).1
        have hv_ne_u : v_star ≠ u := fun h => hv_not (h ▸ List.getElem_mem r.isLt)
        rcases hFull v_star u hedge hv_star_cut hr_cut with ⟨k, hk_pair⟩ | ⟨j, hj_pair⟩
        · rcases hPairEq hk_pair hv_ne_u with ⟨hvk, huk⟩ | ⟨hvk, huk⟩
          · have hk0 : k.val = 0 := (List.Nodup.getElem_inj_iff hNodupA).mp hvk.symm
            have hk_mod : (k.val + 1) % α.length = 1 := by
              rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            have hu_eq : u = us[0]'h0_lt := by
              rw [hGet0, huk]; simp only [hk_mod]
            exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq)
          · have hk_mod0 : (k.val + 1) % α.length = 0 :=
              (List.Nodup.getElem_inj_iff hNodupA).mp hvk.symm
            have hk_last : k.val = α.length - 1 := by
              by_contra hne_last
              have hlt : k.val + 1 < α.length := by have := k.isLt; omega
              rw [Nat.mod_eq_of_lt hlt] at hk_mod0
              omega
            have hu_eq : u = us[ia₀]'hia_lt := by
              rw [hGetIaIn, huk]; simp only [hk_last]
            exact Or.inr (Or.inr (Or.inl (((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq).trans hia_eq.symm)))
        · have hv_b0 : v_star = β[0]'h0b := hBaseEq
          rcases hPairEq hj_pair hv_ne_u with ⟨hvj, huj⟩ | ⟨hvj, huj⟩
          · have hj0 : j.val = 0 :=
              (List.Nodup.getElem_inj_iff hNodupB).mp (hvj.symm.trans hv_b0)
            have hj_mod : (j.val + 1) % β.length = 1 := by
              rw [hj0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            have hu_eq : u = us[ibo₀]'hibo_lt := by
              rw [hGetIbOut, huj]; simp only [hj_mod]
            exact Or.inr (Or.inr (Or.inr (((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq).trans hibo_eq.symm)))
          · have hj_mod0 : (j.val + 1) % β.length = 0 :=
              (List.Nodup.getElem_inj_iff hNodupB).mp (hvj.symm.trans hv_b0)
            have hj_last : j.val = β.length - 1 := by
              by_contra hne_last
              have hlt : j.val + 1 < β.length := by have := j.isLt; omega
              rw [Nat.mod_eq_of_lt hlt] at hj_mod0
              omega
            have hu_eq : u = us[ib₀]'hib_lt := by
              rw [hGetIbIn, huj]; simp only [hj_last]
            exact Or.inr (Or.inl (((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq).trans hib_eq.symm))
      · rintro (hr | hr | hr | hr)
        · simp only [hr]; exact hc0
        · rw [hib_eq] at hr; simp only [hr]; exact hc_ibin
        · rw [hia_eq] at hr; simp only [hr]; exact hc_iain
        · rw [hibo_eq] at hr; simp only [hr]; exact hc_ibout

  
  have hInternalLink : ∀ (γ δ : List (Fin N_sd)),
      3 ≤ γ.length → γ.Nodup → 3 ≤ δ.length →
      (∀ m : Fin γ.length,
        (γ[m.val]'m.isLt,
         γ[(m.val + 1) % γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∈
          combDirEdges tris_sd) →
      (∀ (h0g : 0 < γ.length) (u : Fin N_sd), u ∈ γ → u ∈ δ → u = γ[0]'h0g) →
      (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ γ ∧ z ∉ δ) →
      (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
        (x ∈ γ ∨ x ∈ δ) → (y ∈ γ ∨ y ∈ δ) →
        (∃ m : Fin γ.length,
          ({x, y} : Finset (Fin N_sd)) =
            {γ[m.val]'m.isLt, γ[(m.val + 1) % γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))}) ∨
        (∃ j : Fin δ.length,
          ({x, y} : Finset (Fin N_sd)) =
            {δ[j.val]'j.isLt, δ[(j.val + 1) % δ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))})) →
      ∀ (k : ℕ) (hk : k < γ.length), 0 < k →
        let v := γ[k]'hk
        let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
          (γ[(k + 1) % γ.length]'(Nat.mod_lt _ (by omega)))
        let i_prev := List.idxOf (γ[k - 1]'(by omega)) us_v
        us_v.Nodup ∧ v ∉ us_v ∧ 4 ≤ us_v.length ∧
        ∃ (h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length),
          us_v[0]'(by omega) = γ[(k + 1) % γ.length]'(Nat.mod_lt _ (by omega)) ∧
          us_v[i_prev]'(by omega) = γ[k - 1]'(by omega) ∧
          (combLinkArrows tris_sd v).Perm ((List.finRange us_v.length).map fun i =>
            (us_v[i.val]'i.isLt,
             us_v[(i.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
          (∀ r : Fin us_v.length,
            (us_v[r.val]'r.isLt ∈ γ ∨ us_v[r.val]'r.isLt ∈ δ) ↔ (r.val = 0 ∨ r.val = i_prev)) := by
    intro γ δ hLg hNodupG hLd hEdgesG hInterGD hOffGD hFullGD k hk hk_pos v us_v i_prev
    have h0g : 0 < γ.length := by omega
    set u_next := γ[(k + 1) % γ.length]'(Nat.mod_lt _ h0g)
    set u_prev := γ[k - 1]'(by omega)
    have hv_mem : v ∈ γ := List.getElem_mem hk
    have hv_ne0 : v ≠ γ[0]'h0g := by
      intro heq
      have hk0 : k = 0 := (List.Nodup.getElem_inj_iff hNodupG).mp heq
      omega
    have hv_not_δ : v ∉ δ := fun hv_d => hv_ne0 (hInterGD h0g v hv_mem hv_d)
    have hu_next_ne_prev : u_next ≠ u_prev := by
      intro heq
      have hidx_eq : (k + 1) % γ.length = k - 1 := (List.Nodup.getElem_inj_iff hNodupG).mp heq
      by_cases hk1 : k + 1 < γ.length
      · rw [Nat.mod_eq_of_lt hk1] at hidx_eq; omega
      · have hk_end : k + 1 = γ.length := by omega
        rw [hk_end, Nat.mod_self] at hidx_eq
        omega
    have hEdgeNext : (v, u_next) ∈ combDirEdges tris_sd := hEdgesG ⟨k, hk⟩
    have hEdgePrev : (v, u_prev) ∈ combDirEdges tris_sd := by
      have h_fwd := hEdgesG ⟨k - 1, by omega⟩
      dsimp only at h_fwd
      have hm : (k - 1 + 1) % γ.length = k := by
        rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
      have h_pv : (u_prev, v) ∈ combDirEdges tris_sd := by
        simpa only [u_prev, v, hm] using h_fwd
      exact hSymmEdge (u_prev, v) h_pv
    obtain ⟨us₀, hus₀_nodup, hv_not₀, hd3₀, hPerm₀⟩ := hLinkAll v
    obtain ⟨y₁, hy₁⟩ := hEdgeToArrow v u_next hEdgeNext
    rcases List.mem_map.mp (hPerm₀.mem_iff.mp hy₁) with ⟨i₀, _, hi₀_eq⟩
    have hs₀_eq : us₀[i₀.val]'i₀.isLt = u_next := congrArg Prod.fst hi₀_eq
    obtain ⟨y₂, hy₂⟩ := hEdgeToArrow v u_prev hEdgePrev
    rcases List.mem_map.mp (hPerm₀.mem_iff.mp hy₂) with ⟨i₁, _, hi₁_eq⟩
    have hu_prev_mem₀ : u_prev ∈ us₀ := by
      have h1 : us₀[i₁.val]'i₁.isLt = u_prev := congrArg Prod.fst hi₁_eq
      exact h1 ▸ List.getElem_mem i₁.isLt
    have hRot := hWalkRot v us₀ i₀.val i₀.isLt hus₀_nodup hv_not₀ hd3₀ hPerm₀
    dsimp only at hRot
    have hus_v_eq : us_v = fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
        (us₀[i₀.val]'i₀.isLt) := by
      dsimp only [us_v]
      rw [hs₀_eq]
    rw [← hus_v_eq] at hRot
    obtain ⟨hLPerm, hus_nodup, hv_not, hLLen, hLGet, _, hPerm⟩ := hRot
    have hd_pos : 0 < us_v.length := by omega
    have hus0_eq : us_v[0]'hd_pos = u_next := by
      rw [hLGet 0 hd_pos]
      have hm : (i₀.val + 0) % us₀.length = i₀.val := by
        rw [Nat.add_zero]; exact Nat.mod_eq_of_lt i₀.isLt
      simpa only [hm] using hs₀_eq
    have hu_prev_mem : u_prev ∈ us_v := hLPerm.mem_iff.mpr hu_prev_mem₀
    have hi_lt : i_prev < us_v.length := List.idxOf_lt_length_of_mem hu_prev_mem
    have hi_eq : us_v[i_prev]'hi_lt = u_prev := List.getElem_idxOf hi_lt
    have hi_ne0 : i_prev ≠ 0 := by
      intro hz
      have h_eq : us_v[0]'hd_pos = u_prev := by simpa only [hz] using hi_eq
      exact hu_next_ne_prev (hus0_eq.symm.trans h_eq)
    have hStepNotCut : ∀ (q : ℕ) (hq : q < us_v.length),
        (us_v[q]'hq ∈ γ ∨ us_v[q]'hq ∈ δ) →
        ¬ (us_v[(q + 1) % us_v.length]'(Nat.mod_lt _ hd_pos) ∈ γ ∨
           us_v[(q + 1) % us_v.length]'(Nat.mod_lt _ hd_pos) ∈ δ) := by
      intro q hq hq_c hn_c
      have harr : (us_v[q]'hq, us_v[(q + 1) % us_v.length]'(Nat.mod_lt _ hd_pos)) ∈
          combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)
      obtain ⟨_, t, ht, hTriEq⟩ := hArrowProps v _ _ harr
      obtain ⟨z, hz_mem, hz_ng, hz_nd⟩ := hOffGD t ht
      rw [← hTriEq] at hz_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · exact hz_ng hv_mem
      · exact hq_c.elim hz_ng hz_nd
      · exact hn_c.elim hz_ng hz_nd
    have hc0 : us_v[0]'hd_pos ∈ γ ∨ us_v[0]'hd_pos ∈ δ := by
      rw [hus0_eq]; exact Or.inl (List.getElem_mem (Nat.mod_lt _ h0g))
    have hc_prev : us_v[i_prev]'hi_lt ∈ γ ∨ us_v[i_prev]'hi_lt ∈ δ := by
      rw [hi_eq]; exact Or.inl (List.getElem_mem (by omega))
    have hi_ne1 : i_prev ≠ 1 := by
      intro heq
      have hm : (0 + 1) % us_v.length = i_prev := by
        rw [heq, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      exact hStepNotCut 0 hd_pos hc0 (by simpa only [hm] using hc_prev)
    have hlen_ne : us_v.length ≠ i_prev + 1 := by
      intro heq
      have hm : (i_prev + 1) % us_v.length = 0 := by rw [← heq, Nat.mod_self]
      exact hStepNotCut i_prev hi_lt hc_prev (by simpa only [hm] using hc0)
    have h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length := by omega
    have h4 : 4 ≤ us_v.length := by omega
    refine ⟨hus_nodup, hv_not, h4, h_ord, hus0_eq, hi_eq, hPerm, ?_⟩
    intro r
    constructor
    · intro hr_cut
      set u := us_v[r.val]'r.isLt
      have harr : (u, us_v[(r.val + 1) % us_v.length]'(Nat.mod_lt _ hd_pos)) ∈
          combLinkArrows tris_sd v :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩)
      have hedge : (v, u) ∈ combDirEdges tris_sd := (hArrowProps v _ _ harr).1
      have hv_ne_u : v ≠ u := fun h => hv_not (h ▸ List.getElem_mem r.isLt)
      rcases hFullGD v u hedge (Or.inl hv_mem) hr_cut with ⟨m, hm_pair⟩ | ⟨j, hj_pair⟩
      · rcases hPairEq hm_pair hv_ne_u with ⟨hvm, hum⟩ | ⟨hvm, hum⟩
        · have hmk : m.val = k := (List.Nodup.getElem_inj_iff hNodupG).mp hvm.symm
          have hu_eq : u = us_v[0]'hd_pos := by
            rw [hus0_eq, hum]; simp only [u_next, hmk]
          exact Or.inl ((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq)
        · have hmk_mod : (m.val + 1) % γ.length = k :=
            (List.Nodup.getElem_inj_iff hNodupG).mp hvm.symm
          have hmk_prev : m.val = k - 1 := by
            by_cases hm1 : m.val + 1 < γ.length
            · rw [Nat.mod_eq_of_lt hm1] at hmk_mod; omega
            · have hm_end : m.val + 1 = γ.length := by have := m.isLt; omega
              rw [hm_end, Nat.mod_self] at hmk_mod
              omega
          have hu_eq : u = us_v[i_prev]'hi_lt := by
            rw [hi_eq, hum]; simp only [u_prev, hmk_prev]
          exact Or.inr ((List.Nodup.getElem_inj_iff hus_nodup).mp hu_eq)
      · exfalso
        have hv_in : v ∈ ({δ[j.val]'j.isLt,
            δ[(j.val + 1) % δ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Finset (Fin N_sd)) :=
          hj_pair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with hv_eq | hv_eq
        · exact hv_not_δ (hv_eq ▸ List.getElem_mem j.isLt)
        · exact hv_not_δ (hv_eq ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
    · rintro (hr | hr)
      · simp only [hr]; exact hc0
      · simp only [hr]; exact hc_prev

  
  have hAlpha : ∀ hα : 3 ≤ α.length, ∀ hβ : 3 ≤ β.length, ∀ k : ℕ, ∀ hk : k < α.length, 0 < k →
      let v := α[k]'hk
      let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
        (α[(k + 1) % α.length]'(Nat.mod_lt _ (by omega)))
      let i_prev := List.idxOf (α[k - 1]'(by omega)) us_v
      us_v.Nodup ∧ v ∉ us_v ∧ 4 ≤ us_v.length ∧
      ∃ (h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length),
        us_v[0]'(by omega) = α[(k + 1) % α.length]'(Nat.mod_lt _ (by omega)) ∧
        us_v[i_prev]'(by omega) = α[k - 1]'(by omega) ∧
        (combLinkArrows tris_sd v).Perm ((List.finRange us_v.length).map fun i =>
          (us_v[i.val]'i.isLt,
           us_v[(i.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
        (∀ r : Fin us_v.length,
          (us_v[r.val]'r.isLt ∈ α ∨ us_v[r.val]'r.isLt ∈ β) ↔ (r.val = 0 ∨ r.val = i_prev)) := by
    intro hα hβ k hk hk_pos
    exact hInternalLink α β hα hNodupA hβ hEdgesA
      (fun _ u huα huβ => (hInterIff u).mp ⟨huα, huβ⟩) hOffCut hFull k hk hk_pos

  
  have hBeta : ∀ hα : 3 ≤ α.length, ∀ hβ : 3 ≤ β.length, ∀ j : ℕ, ∀ hj : j < β.length, 0 < j →
      let v := β[j]'hj
      let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
        (β[(j + 1) % β.length]'(Nat.mod_lt _ (by omega)))
      let i_prev := List.idxOf (β[j - 1]'(by omega)) us_v
      us_v.Nodup ∧ v ∉ us_v ∧ 4 ≤ us_v.length ∧
      ∃ (h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length),
        us_v[0]'(by omega) = β[(j + 1) % β.length]'(Nat.mod_lt _ (by omega)) ∧
        us_v[i_prev]'(by omega) = β[j - 1]'(by omega) ∧
        (combLinkArrows tris_sd v).Perm ((List.finRange us_v.length).map fun i =>
          (us_v[i.val]'i.isLt,
           us_v[(i.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
        (∀ r : Fin us_v.length,
          (us_v[r.val]'r.isLt ∈ α ∨ us_v[r.val]'r.isLt ∈ β) ↔ (r.val = 0 ∨ r.val = i_prev)) := by
    intro hα hβ j hj hj_pos
    obtain ⟨hus_nodup, hv_not, h4, h_ord, hus0, hi_eq, hPerm, hCutBA⟩ :=
      hInternalLink β α hβ hNodupB hα hEdgesB
        (fun _ u huβ huα => ((hInterIff u).mp ⟨huα, huβ⟩).trans hBaseEq)
        (fun t ht => let ⟨z, hz, hna, hnb⟩ := hOffCut t ht; ⟨z, hz, hnb, hna⟩)
        (fun x y hedge hx hy => (hFull x y hedge hx.symm hy.symm).symm)
        j hj hj_pos
    refine ⟨hus_nodup, hv_not, h4, h_ord, hus0, hi_eq, hPerm, fun r => ?_⟩
    rw [or_comm]
    exact hCutBA r

  
  have hConst : ∀ x y u : Fin N_sd,
      (y, u) ∈ combLinkArrows tris_sd x → u ∉ α → u ∉ β →
      fc1tpsLiftCorner tris_sd α β x y = fc1tpsLiftCorner tris_sd α β x u := by
    intro x y u hyu huα huβ
    have hu_not : ¬ (u ∈ α ∨ u ∈ β) := fun h => h.elim huα huβ
    unfold fc1tpsLiftCorner
    rw [dite_cond_eq_true (eq_true hLen), dite_cond_eq_true (eq_true hLen)]
    by_cases hx0 : x = α[0]'h0a
    · rw [dite_cond_eq_true (eq_true hx0), dite_cond_eq_true (eq_true hx0)]
      subst hx0
      obtain ⟨hus_nodup, _, h8, _, _, _, _, _, hPerm, hCutIff⟩ := hVstar hLa3 hLb3
      set us := fc1tpsLinkWalk tris_sd (α[0]'h0a) (combLinkArrows tris_sd (α[0]'h0a)).length
        (α[1]'(by omega))
      rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
      set q := i.val
      have hq_lt : q < us.length := i.isLt
      have hqn_lt : (q + 1) % us.length < us.length := Nat.mod_lt _ (by omega)
      rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
      have hy_idx : List.idxOf y us = q := by
        rw [← hy_eq]
        exact List.Nodup.idxOf_getElem hus_nodup q hq_lt
      have hu_idx : List.idxOf u us = (q + 1) % us.length := by
        rw [← hu_eq]
        exact List.Nodup.idxOf_getElem hus_nodup ((q + 1) % us.length) hqn_lt
      have hnot_idx : ¬ ((q + 1) % us.length = 0 ∨
          (q + 1) % us.length = List.idxOf (β[β.length - 1]'(by omega)) us ∨
          (q + 1) % us.length = List.idxOf (α[α.length - 1]'(by omega)) us ∨
          (q + 1) % us.length = List.idxOf (β[1]'(by omega)) us) := by
        intro h_in
        have hc := (hCutIff ⟨(q + 1) % us.length, hqn_lt⟩).mpr h_in
        dsimp only at hc
        rw [hu_eq] at hc
        exact hu_not hc
      have hq1_lt : q + 1 < us.length := by
        by_contra hge
        have heq_len : q + 1 = us.length := by omega
        exact hnot_idx (Or.inl (by rw [heq_len, Nat.mod_self]))
      have hmod_eq : (q + 1) % us.length = q + 1 := Nat.mod_eq_of_lt hq1_lt
      rw [hmod_eq] at hu_idx hnot_idx
      refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
      dsimp only
      rw [hy_idx, hu_idx]
      dsimp only [us] at hnot_idx
      split_ifs <;> omega
    · rw [dite_cond_eq_false (eq_false hx0), dite_cond_eq_false (eq_false hx0)]
      by_cases hxα : x ∈ α
      · rw [dite_cond_eq_true (eq_true hxα), dite_cond_eq_true (eq_true hxα)]
        set k := List.idxOf x α
        have hk_lt : k < α.length := List.idxOf_lt_length_of_mem hxα
        have hx_eq : α[k]'hk_lt = x := List.getElem_idxOf hk_lt
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_z : k = 0 := by omega
          exact hx0 (by simpa [hk_z] using hx_eq.symm)
        obtain ⟨hus_nodup, _, h4, _, _, _, hPerm, hCutIff⟩ := hAlpha hLa3 hLb3 k hk_lt hk_pos
        rw [hx_eq] at hus_nodup h4 hPerm hCutIff
        set us_v := fc1tpsLinkWalk tris_sd x (combLinkArrows tris_sd x).length
          (α[(k + 1) % α.length]'(Nat.mod_lt _ (by omega)))
        rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
        set q := i.val
        have hq_lt : q < us_v.length := i.isLt
        have hqn_lt : (q + 1) % us_v.length < us_v.length := Nat.mod_lt _ (by omega)
        rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
        have hy_idx : List.idxOf y us_v = q := by
          rw [← hy_eq]
          exact List.Nodup.idxOf_getElem hus_nodup q hq_lt
        have hu_idx : List.idxOf u us_v = (q + 1) % us_v.length := by
          rw [← hu_eq]
          exact List.Nodup.idxOf_getElem hus_nodup ((q + 1) % us_v.length) hqn_lt
        have hnot_idx : ¬ ((q + 1) % us_v.length = 0 ∨
            (q + 1) % us_v.length = List.idxOf (α[k - 1]'(by omega)) us_v) := by
          intro h_in
          have hc := (hCutIff ⟨(q + 1) % us_v.length, hqn_lt⟩).mpr h_in
          dsimp only at hc
          rw [hu_eq] at hc
          exact hu_not hc
        have hq1_lt : q + 1 < us_v.length := by
          by_contra hge
          have heq_len : q + 1 = us_v.length := by omega
          exact hnot_idx (Or.inl (by rw [heq_len, Nat.mod_self]))
        have hmod_eq : (q + 1) % us_v.length = q + 1 := Nat.mod_eq_of_lt hq1_lt
        rw [hmod_eq] at hu_idx hnot_idx
        refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
        dsimp only
        rw [hy_idx, hu_idx]
        dsimp only [us_v, k] at hnot_idx
        split_ifs <;> omega
      · rw [dite_cond_eq_false (eq_false hxα), dite_cond_eq_false (eq_false hxα)]
        by_cases hxβ : x ∈ β
        · rw [dite_cond_eq_true (eq_true hxβ), dite_cond_eq_true (eq_true hxβ)]
          set j := List.idxOf x β
          have hj_lt : j < β.length := List.idxOf_lt_length_of_mem hxβ
          have hx_eq : β[j]'hj_lt = x := List.getElem_idxOf hj_lt
          have hj_ne0 : j ≠ 0 := by
            intro hj0
            have hx_b0 : β[0]'h0b = x := by simpa [hj0] using hx_eq
            exact hx0 (hx_b0.symm.trans hBaseEq.symm)
          have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne0
          obtain ⟨hus_nodup, _, h4, _, _, _, hPerm, hCutIff⟩ := hBeta hLa3 hLb3 j hj_lt hj_pos
          rw [hx_eq] at hus_nodup h4 hPerm hCutIff
          set us_v := fc1tpsLinkWalk tris_sd x (combLinkArrows tris_sd x).length
            (β[(j + 1) % β.length]'(Nat.mod_lt _ (by omega)))
          rcases List.mem_map.mp (hPerm.mem_iff.mp hyu) with ⟨i, _, hi_eq⟩
          set q := i.val
          have hq_lt : q < us_v.length := i.isLt
          have hqn_lt : (q + 1) % us_v.length < us_v.length := Nat.mod_lt _ (by omega)
          rcases Prod.mk.inj hi_eq with ⟨hy_eq, hu_eq⟩
          have hy_idx : List.idxOf y us_v = q := by
            rw [← hy_eq]
            exact List.Nodup.idxOf_getElem hus_nodup q hq_lt
          have hu_idx : List.idxOf u us_v = (q + 1) % us_v.length := by
            rw [← hu_eq]
            exact List.Nodup.idxOf_getElem hus_nodup ((q + 1) % us_v.length) hqn_lt
          have hnot_idx : ¬ ((q + 1) % us_v.length = 0 ∨
              (q + 1) % us_v.length = List.idxOf (β[j - 1]'(by omega)) us_v) := by
            intro h_in
            have hc := (hCutIff ⟨(q + 1) % us_v.length, hqn_lt⟩).mpr h_in
            dsimp only at hc
            rw [hu_eq] at hc
            exact hu_not hc
          have hq1_lt : q + 1 < us_v.length := by
            by_contra hge
            have heq_len : q + 1 = us_v.length := by omega
            exact hnot_idx (Or.inl (by rw [heq_len, Nat.mod_self]))
          have hmod_eq : (q + 1) % us_v.length = q + 1 := Nat.mod_eq_of_lt hq1_lt
          rw [hmod_eq] at hu_idx hnot_idx
          refine congrArg (Fin.natAdd N_sd) (Fin.ext ?_)
          dsimp only
          rw [hy_idx, hu_idx]
          dsimp only [us_v, j] at hj_ne0 hnot_idx
          split_ifs <;> omega
        · rw [dite_cond_eq_false (eq_false hxβ), dite_cond_eq_false (eq_false hxβ)]

  exact ⟨hOrig, hNodupD, hSlit, hConst, hVstar, hAlpha, hBeta⟩


theorem fc1tps_slit_sector_link_paths_and_cycles : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (α β : List (Fin N_sd)),
      IsFC1TPTransverseTorusCut tris_ori N_sd tris_sd ι_sd α β →
      IsFC1TPSLinkAndSlotSpec tris_sd α β →
      IsFC1TPSSlitLinkDecomp tris_sd α β :=
by
  intro N₁ tris_ori N_sd tris_sd ι_sd α β hCut hSlot
  rcases hCut with ⟨hOri, _, _, _, _, _, _, hLa0, hNodupA, hLb0, hNodupB, _, _, hInter, _⟩
  rcases hOri with ⟨_, _, _, hTriDist, _, _, hLinkOri, _⟩
  rcases hSlot with ⟨hOrigLift, _, _, hOffCutConst, hSpecV0, hSpecVA, hSpecVB⟩
  let L_a : ℕ := α.length
  let L_b : ℕ := β.length
  let M : ℕ := 2 * L_a + 2 * L_b
  let N_D : ℕ := N_sd + M
  let tris_D : List (Finset (Fin N_D)) := fc1tpsTrisD tris_sd α β
  let lift : Fin N_sd → Fin N_sd → Fin N_D := fc1tpsLiftCorner tris_sd α β
  let orig : Fin N_D → Fin N_sd := fc1tpsOrig α β
  have hLa_def : L_a = α.length := rfl
  have hLb_def : L_b = β.length := rfl
  have hM_def : M = 2 * L_a + 2 * L_b := rfl
  have hLa : 3 ≤ L_a := hLa0
  have hLb : 3 ≤ L_b := hLb0
  have hLa_pos : 0 < α.length := by omega
  have hLb_pos : 0 < β.length := by omega
  have hM_ge12 : 12 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  obtain ⟨hv0_eq, hInterIff⟩ := hInter hLa_pos hLb_pos

  
  have hModSucc : ∀ {n x : ℕ}, x < n → (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro n x hx
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hModPred : ∀ {n x : ℕ}, 0 < n → x < n →
      (x + n - 1) % n = if x = 0 then n - 1 else x - 1 := by
    intro n x hn hx
    split_ifs with h
    · subst h
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have h1 : x + n - 1 = (x - 1) + n := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hGetEq : ∀ {xs : List (Fin N_sd)} {i₁ i₂ : ℕ} (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length),
      i₁ = i₂ → xs[i₁]'h₁ = xs[i₂]'h₂ := by
    rintro xs i₁ _ h₁ h₂ rfl
    rfl

  have hOrigCast : ∀ u : Fin N_sd, orig (Fin.castAdd M u) = u := by
    intro u
    unfold orig fc1tpsOrig
    exact Fin.addCases_left u
  have hOrigNat : ∀ m : Fin M, orig (Fin.natAdd N_sd m) = fc1tpsBdryOrig α β m := by
    intro m
    unfold orig fc1tpsOrig
    exact Fin.addCases_right m

  have hLiftOff : ∀ u x : Fin N_sd, u ∉ α → u ∉ β → lift u x = Fin.castAdd M u := by
    intro u x huα huβ
    have hv0 : ∀ h0 : 0 < α.length, u ≠ α[0]'h0 :=
      fun h0 h => huα (h ▸ List.getElem_mem h0)
    simp only [lift, fc1tpsLiftCorner, hLa0, hLb0, and_self, ↓reduceDIte, hv0, huα, huβ]
    rfl

  have hArrowSymm : ∀ v x y : Fin N_sd,
      (x, y) ∈ combLinkArrows tris_sd v → (y, v) ∈ combLinkArrows tris_sd x := by
    intro v x y hmem
    unfold combLinkArrows at hmem ⊢
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
    by_cases hv1 : v = t.1
    · rw [if_pos hv1] at hopt
      rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
      subst hx; subst hy
      rw [if_neg h12.symm, if_pos rfl, hv1]
    · rw [if_neg hv1] at hopt
      by_cases hv2 : v = t.2.1
      · rw [if_pos hv2] at hopt
        rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
        subst hx; subst hy
        rw [if_neg h31, if_neg h23.symm, if_pos rfl, hv2]
      · rw [if_neg hv2] at hopt
        by_cases hv3 : v = t.2.2
        · rw [if_pos hv3] at hopt
          rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
          subst hx; subst hy
          rw [if_pos rfl, hv3]
        · rw [if_neg hv3] at hopt
          cases hopt

  
  have hSdiff1 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₁ ≠ w₂ → w₃ ≠ w₁ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₁} = {w₂, w₃} := by
    intro w₁ w₂ w₃ h12 h31
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), h31⟩
  have hSdiff2 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₁ ≠ w₂ → w₂ ≠ w₃ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₂} = {w₃, w₁} := by
    intro w₁ w₂ w₃ h12 h23
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inr rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
      · exact ⟨Or.inl rfl, h12⟩
  have hSdiff3 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₂ ≠ w₃ → w₃ ≠ w₁ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₃} = {w₁, w₂} := by
    intro w₁ w₂ w₃ h23 h31
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h31.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), h23⟩

  have hLkFilterMap : ∀ (w₀ : Fin N_D) (S : List (CombTri N_sd)),
      (∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (((S.map (fc1tpsSlitTri tris_sd α β)).filter (fun f => decide (w₀ ∈ f))).map
        (fun f => f \ {w₀})) =
      (((combLinkArrows S (orig w₀)).filter (fun p => decide (lift (orig w₀) p.1 = w₀))).map
        (fun p => ({lift p.1 p.2, lift p.2 (orig w₀)} : Finset (Fin N_D)))) := by
    intro w₀ S hSDist
    induction S with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨h12, h23, h31⟩ := hSDist t List.mem_cons_self
      have htsDist : ∀ t' ∈ ts, t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1 :=
        fun t' ht' => hSDist t' (List.mem_cons_of_mem t ht')
      let w₁ : Fin N_D := lift t.1 t.2.1
      let w₂ : Fin N_D := lift t.2.1 t.2.2
      let w₃ : Fin N_D := lift t.2.2 t.1
      have hw12 : w₁ ≠ w₂ := fun h =>
        h12 (by simpa [w₁, w₂, orig, lift, hOrigLift] using congrArg orig h)
      have hw23 : w₂ ≠ w₃ := fun h =>
        h23 (by simpa [w₂, w₃, orig, lift, hOrigLift] using congrArg orig h)
      have hw31 : w₃ ≠ w₁ := fun h =>
        h31 (by simpa [w₃, w₁, orig, lift, hOrigLift] using congrArg orig h)
      have hSlit : fc1tpsSlitTri tris_sd α β t = ({w₁, w₂, w₃} : Finset (Fin N_D)) := rfl
      by_cases hv1 : orig w₀ = t.1
      · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
            (t.2.1, t.2.2) :: combLinkArrows ts (orig w₀) := by
          unfold combLinkArrows
          simp only [List.filterMap_cons, eq_true hv1, ↓reduceIte]
        have hw0_ne2 : w₀ ≠ w₂ := fun h =>
          h12 (hv1.symm.trans ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)))
        have hw0_ne3 : w₀ ≠ w₃ := fun h =>
          h31.symm (hv1.symm.trans ((congrArg orig h).trans (hOrigLift t.2.2 t.1)))
        by_cases hw : w₁ = w₀
        · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
            decide_eq_true (by simp [hw])
          have hcond : decide (lift (orig w₀) t.2.1 = w₀) = true :=
            decide_eq_true (by simpa [hv1, w₁] using hw)
          rw [List.map_cons, hSlit, hCLA]
          simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
          congr 1
          · rw [hv1, ← hw, hSdiff1 hw12 hw31]
          · exact ih htsDist
        · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
            refine decide_eq_false ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hw, hw0_ne2, hw0_ne3⟩
          have hncond : decide (lift (orig w₀) t.2.1 = w₀) = false :=
            decide_eq_false (by simpa [hv1, w₁] using hw)
          rw [List.map_cons, hSlit, hCLA]
          simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
          exact ih htsDist
      · by_cases hv2 : orig w₀ = t.2.1
        · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
              (t.2.2, t.1) :: combLinkArrows ts (orig w₀) := by
            unfold combLinkArrows
            simp only [List.filterMap_cons, eq_false hv1, eq_true hv2, ↓reduceIte]
          have hw0_ne1 : w₀ ≠ w₁ := fun h =>
            h12.symm (hv2.symm.trans ((congrArg orig h).trans (hOrigLift t.1 t.2.1)))
          have hw0_ne3 : w₀ ≠ w₃ := fun h =>
            h23 (hv2.symm.trans ((congrArg orig h).trans (hOrigLift t.2.2 t.1)))
          by_cases hw : w₂ = w₀
          · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
              decide_eq_true (by simp [hw])
            have hcond : decide (lift (orig w₀) t.2.2 = w₀) = true :=
              decide_eq_true (by simpa [hv2, w₂] using hw)
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
            congr 1
            · rw [hv2, ← hw, hSdiff2 hw12 hw23]
            · exact ih htsDist
          · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
              refine decide_eq_false ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hw0_ne1, Ne.symm hw, hw0_ne3⟩
            have hncond : decide (lift (orig w₀) t.2.2 = w₀) = false :=
              decide_eq_false (by simpa [hv2, w₂] using hw)
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
            exact ih htsDist
        · by_cases hv3 : orig w₀ = t.2.2
          · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
                (t.1, t.2.1) :: combLinkArrows ts (orig w₀) := by
              unfold combLinkArrows
              simp only [List.filterMap_cons, eq_false hv1, eq_false hv2, eq_true hv3, ↓reduceIte]
            have hw0_ne1 : w₀ ≠ w₁ := fun h =>
              h31 (hv3.symm.trans ((congrArg orig h).trans (hOrigLift t.1 t.2.1)))
            have hw0_ne2 : w₀ ≠ w₂ := fun h =>
              h23.symm (hv3.symm.trans ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)))
            by_cases hw : w₃ = w₀
            · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
                decide_eq_true (by simp [hw])
              have hcond : decide (lift (orig w₀) t.1 = w₀) = true :=
                decide_eq_true (by simpa [hv3, w₃] using hw)
              rw [List.map_cons, hSlit, hCLA]
              simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
              congr 1
              · rw [hv3, ← hw, hSdiff3 hw23 hw31]
              · exact ih htsDist
            · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
                refine decide_eq_false ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hw0_ne1, hw0_ne2, Ne.symm hw⟩
              have hncond : decide (lift (orig w₀) t.1 = w₀) = false :=
                decide_eq_false (by simpa [hv3, w₃] using hw)
              rw [List.map_cons, hSlit, hCLA]
              simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
              exact ih htsDist
          · have hCLA : combLinkArrows (t :: ts) (orig w₀) = combLinkArrows ts (orig w₀) := by
              unfold combLinkArrows
              simp only [List.filterMap_cons, eq_false hv1, eq_false hv2, eq_false hv3, ↓reduceIte]
            have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
              refine decide_eq_false ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => hv1 ((congrArg orig h).trans (hOrigLift t.1 t.2.1)),
                      fun h => hv2 ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)),
                      fun h => hv3 ((congrArg orig h).trans (hOrigLift t.2.2 t.1))⟩
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hnmem, Bool.false_eq_true, ↓reduceIte]
            exact ih htsDist

  
  have hIntCyc : ∀ u : Fin N_sd, u ∉ α → u ∉ β →
      let w := Fin.castAdd M u
      let lkEdges := (tris_D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      ∃ U : List (Fin N_D),
        3 ≤ U.length ∧ U.Nodup ∧
        lkEdges.Perm ((List.finRange U.length).map (fun r =>
          ({U[r.val]'r.isLt,
            U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
              Finset (Fin N_D)))) := by
    intro u huα huβ
    dsimp only
    let w : Fin N_D := Fin.castAdd M u
    let w_u : Fin N_sd → Fin N_D := fun x => lift x u
    have hw_u_inj : Function.Injective w_u := by
      intro x₁ x₂ h
      have := congrArg orig h
      simpa [w_u, orig, lift, hOrigLift] using this
    have hLk1 := hLkFilterMap w tris_sd hTriDist
    rw [hOrigCast u] at hLk1
    have hFiltAll : (combLinkArrows tris_sd u).filter (fun p => decide (lift u p.1 = w)) =
        combLinkArrows tris_sd u := by
      rw [List.filter_eq_self]
      intro p _
      simp only [decide_eq_true_eq]
      exact hLiftOff u p.1 huα huβ
    rw [hFiltAll] at hLk1
    have hMapCongr :
        ((combLinkArrows tris_sd u).map (fun p => ({lift p.1 p.2, lift p.2 u} : Finset (Fin N_D)))) =
        ((combLinkArrows tris_sd u).map (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))) := by
      refine List.map_congr_left (fun p hp => ?_)
      have hSymm : (p.2, u) ∈ combLinkArrows tris_sd p.1 := hArrowSymm u p.1 p.2 hp
      have hEq1 : lift p.1 p.2 = w_u p.1 := hOffCutConst p.1 p.2 u hSymm huα huβ
      rw [hEq1]
    obtain ⟨us_u, hNodup_u, _, hLen3_u, hPerm_u⟩ := hLinkOri u
    let U : List (Fin N_D) := us_u.map w_u
    have hLenU : U.length = us_u.length := List.length_map _
    refine ⟨U, by omega, hNodup_u.map hw_u_inj, ?_⟩
    have hPermMap := hPerm_u.map (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))
    have hRhsEq :
        (((List.finRange us_u.length).map fun i =>
          (us_u[i.val]'i.isLt,
           us_u[(i.val + 1) % us_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
            (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))) =
        ((List.finRange U.length).map (fun r =>
          ({U[r.val]'r.isLt,
            U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
              Finset (Fin N_D)))) := by
      refine List.ext_getElem (by simp [U]) (fun r h1 h2 => ?_)
      simp [U]
    change (((tris_sd.map (fc1tpsSlitTri tris_sd α β)).filter (fun f => decide (w ∈ f))).map
      (fun f => f \ {w})).Perm _
    rw [hLk1, hMapCongr, ← hRhsEq]
    exact hPermMap

  
  let IsSectorSlice (m : Fin M) (v : Fin N_sd) (L : List (Fin N_sd)) (a c : ℕ) : Prop :=
    orig (Fin.natAdd N_sd m) = v ∧
    L.Nodup ∧
    a + 2 ≤ c ∧ c ≤ L.length ∧
    (combLinkArrows tris_sd v).Perm ((List.finRange L.length).map fun i =>
      (L[i.val]'i.isLt,
       L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
    (∀ r : Fin L.length, (lift v (L[r.val]'r.isLt)).val = N_sd + m.val ↔ a ≤ r.val ∧ r.val < c) ∧
    (∀ r : Fin L.length, a < r.val → r.val < c → L[r.val]'r.isLt ∉ α ∧ L[r.val]'r.isLt ∉ β) ∧
    (∀ ha1 : a + 1 < L.length,
      (lift (L[a]'(Nat.lt_of_succ_lt ha1)) (L[a + 1]'ha1)).val = N_sd + (m.val + 1) % M) ∧
    (∀ hpos : 0 < L.length,
      (lift (L[c % L.length]'(Nat.mod_lt c hpos)) v).val = N_sd + (m.val + M - 1) % M)

  have hSliceToPath : ∀ (m : Fin M) (v : Fin N_sd) (L : List (Fin N_sd)) (a c : ℕ),
      IsSectorSlice m v L a c →
      let b := Fin.natAdd N_sd m
      let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
      ∃ W : List (Fin N_D),
        3 ≤ W.length ∧ W.Nodup ∧
        (∀ h0 : 0 < W.length,
          W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ hL : W.length - 1 < W.length,
          W[W.length - 1]'hL =
            Fin.natAdd N_sd ⟨(m.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
          (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
        lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
          ({W[s.val]'(by have := s.isLt; omega),
            W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) := by
    intro m v L a c hSlice
    rcases hSlice with ⟨hv_orig, hLNodup, hac, hcd, hLPerm, hSecIff, hOpenOff, hInitC, hTermC⟩
    dsimp only
    let b : Fin N_D := Fin.natAdd N_sd m
    let d : ℕ := L.length
    let p : ℕ := c - a
    have hd_def : d = L.length := rfl
    have hp_def : p = c - a := rfl
    have hp2 : 2 ≤ p := by omega
    have hd_pos : 0 < d := by omega
    have hLk := hLkFilterMap b tris_sd hTriDist
    rw [hv_orig] at hLk
    let arrowNat : ℕ → Fin N_sd × Fin N_sd := fun r =>
      if hr : r < d then
        (L[r]'hr, L[(r + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)))
      else (v, v)
    have hArrowMapEq :
        ((List.finRange d).map fun i =>
          (L[i.val]'i.isLt,
           L[(i.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        (List.range d).map arrowNat := by
      refine List.ext_getElem (by simp [d]) (fun r h1 h2 => ?_)
      have hr : r < d := by simpa using h2
      simp [arrowNat, hr, d]
    let predB : Fin N_sd × Fin N_sd → Bool := fun q => decide (lift v q.1 = b)
    have hPermFilt :
        ((combLinkArrows tris_sd v).filter predB).Perm
          (((List.range d).map arrowNat).filter predB) :=
      (hArrowMapEq ▸ hLPerm).filter predB
    rw [List.filter_map] at hPermFilt
    have hFiltCongr :
        List.filter (predB ∘ arrowNat) (List.range d) =
        List.filter (fun r => decide (a ≤ r ∧ r < c)) (List.range d) := by
      refine List.filter_congr (fun r hr_mem => ?_)
      have hr : r < d := List.mem_range.mp hr_mem
      have hIff : lift v (L[r]'hr) = b ↔ a ≤ r ∧ r < c := by
        rw [Fin.ext_iff, Fin.val_natAdd]
        exact hSecIff ⟨r, hr⟩
      simp only [Function.comp_apply, arrowNat, hr, ↓reduceDIte, predB, hIff]
    have hRangeSlice :
        List.filter (fun r => decide (a ≤ r ∧ r < c)) (List.range d) =
        List.map (fun s => a + s) (List.range p) := by
      have hd_split : d = (a + p) + (d - c) := by omega
      rw [hd_split, @List.range_add (a + p) (d - c), @List.range_add a p,
          List.filter_append, List.filter_append]
      have hf1 : List.filter (fun r => decide (a ≤ r ∧ r < c)) (List.range a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have := List.mem_range.mp hr
        simp only [decide_eq_true_eq]
        omega
      have hf2 : List.filter (fun r => decide (a ≤ r ∧ r < c))
          (List.map (fun s => a + s) (List.range p)) =
          List.map (fun s => a + s) (List.range p) := by
        rw [List.filter_eq_self]
        intro r hr
        rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
        have := List.mem_range.mp hs
        simp only [decide_eq_true_eq]
        omega
      have hf3 : List.filter (fun r => decide (a ≤ r ∧ r < c))
          (List.map (fun s => (a + p) + s) (List.range (d - c))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rcases List.mem_map.mp hr with ⟨s, _, rfl⟩
        simp only [decide_eq_true_eq]
        omega
      rw [hf1, hf2, hf3, List.nil_append, List.append_nil]
    rw [hFiltCongr, hRangeSlice] at hPermFilt
    let edgeFn : Fin N_sd × Fin N_sd → Finset (Fin N_D) :=
      fun q => ({lift q.1 q.2, lift q.2 v} : Finset (Fin N_D))
    have hPermEdges := hPermFilt.map edgeFn
    let b_next : Fin N_D :=
      Fin.natAdd N_sd ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let b_prev : Fin N_D :=
      Fin.natAdd N_sd ⟨(m.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    have hb_ne : b_next ≠ b_prev := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      simp only [b_next, b_prev, Fin.val_natAdd] at hVal
      have hModEq : (m.val + 1) % M = (m.val + M - 1) % M := by omega
      rw [hModSucc m.isLt, hModPred hM_pos m.isLt] at hModEq
      have hm_lt := m.isLt
      split_ifs at hModEq <;> omega
    let wFn : Fin (p + 1) → Fin N_D := fun k =>
      if hk0 : k.val = 0 then b_next
      else if hkp : k.val = p then b_prev
      else Fin.castAdd M (L[a + k.val]'(by omega))
    let W : List (Fin N_D) := List.ofFn wFn
    have hWLen : W.length = p + 1 := List.length_ofFn
    have hwFn_inj : Function.Injective wFn := by
      intro k₁ k₂ hEq
      have hk1 := k₁.isLt
      have hk2 := k₂.isLt
      dsimp only [wFn] at hEq
      split_ifs at hEq with h10 h1p h20 h2p h20' h2p' h20'' h2p''
      · exact Fin.ext (by omega)
      · exact absurd hEq hb_ne
      · have hv := congrArg Fin.val hEq
        simp only [b_next, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (L[a + k₂.val]'(by omega)).isLt
        omega
      · exact absurd hEq.symm hb_ne
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hEq
        simp only [b_prev, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (L[a + k₂.val]'(by omega)).isLt
        omega
      · have hv := congrArg Fin.val hEq
        simp only [b_next, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (L[a + k₁.val]'(by omega)).isLt
        omega
      · have hv := congrArg Fin.val hEq
        simp only [b_prev, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (L[a + k₁.val]'(by omega)).isLt
        omega
      · have hL_eq : L[a + k₁.val]'(by omega) = L[a + k₂.val]'(by omega) :=
          Fin.castAdd_injective N_sd M hEq
        have hIdxEq := hLNodup.getElem_inj_iff.mp hL_eq
        exact Fin.ext (by omega)
    refine ⟨W, by omega, List.nodup_ofFn.mpr hwFn_inj, ?_, ?_, ?_, ?_⟩
    · intro h0
      simp only [W, List.getElem_ofFn, wFn, ↓reduceDIte]
      rfl
    · intro hL
      have hp_ne0 : p ≠ 0 := by omega
      have hSub : W.length - 1 = p := by omega
      simp only [W, List.getElem_ofFn, wFn, hSub, hp_ne0, ↓reduceDIte]
      rfl
    · intro s hs hs_pos
      have hs0 : s ≠ 0 := by omega
      have hsp : s ≠ p := by omega
      simp only [W, List.getElem_ofFn, wFn, hs0, hsp, ↓reduceDIte, Fin.val_castAdd]
      exact (L[a + s]'(by omega)).isLt
    · have hFinCast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (i : ℕ) (hi : i < n₁),
          (Fin.cast h ⟨i, hi⟩).val = i := fun _ _ _ => rfl
      have hSliceListEq :
          List.map edgeFn (List.map arrowNat (List.map (fun s => a + s) (List.range p))) =
          (List.finRange (W.length - 1)).map (fun s =>
            ({W[s.val]'(by have := s.isLt; omega),
              W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D))) := by
        refine List.ext_getElem (by simp [hWLen]) (fun s h1 h2 => ?_)
        have hs_lt : s < p := by simpa using h1
        have has_lt : a + s < d := by omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hFinCast,
          arrowNat, has_lt, ↓reduceDIte, edgeFn, W, List.getElem_ofFn]
        by_cases hs0 : s = 0
        · subst hs0
          have ha1_lt : a + 1 < d := by omega
          have hmod1 : (a + 0 + 1) % d = a + 1 := by
            rw [Nat.add_zero]
            exact Nat.mod_eq_of_lt ha1_lt
          have hFirst : lift (L[a + 0]'has_lt)
              (L[(a + 0 + 1) % d]'(Nat.mod_lt _ hd_pos)) = b_next := by
            have h1Eq : L[a + 0]'has_lt = L[a]'(Nat.lt_of_succ_lt ha1_lt) :=
              hGetEq _ _ (Nat.add_zero a)
            have h2Eq : L[(a + 0 + 1) % d]'(Nat.mod_lt _ hd_pos) = L[a + 1]'ha1_lt :=
              hGetEq _ _ hmod1
            rw [h1Eq, h2Eq]
            exact Fin.ext (by simp only [b_next, Fin.val_natAdd]; exact hInitC ha1_lt)
          have hOff1 := hOpenOff ⟨a + 1, ha1_lt⟩ (show a < a + 1 by omega) (show a + 1 < c by omega)
          have hSecond : lift (L[(a + 0 + 1) % d]'(Nat.mod_lt _ hd_pos)) v =
              Fin.castAdd M (L[a + 1]'ha1_lt) := by
            have h2Eq : L[(a + 0 + 1) % d]'(Nat.mod_lt _ hd_pos) = L[a + 1]'ha1_lt :=
              hGetEq _ _ hmod1
            rw [h2Eq]
            exact hLiftOff _ v hOff1.1 hOff1.2
          have hp_ne1 : 1 ≠ p := by omega
          rw [hFirst, hSecond]
          simp only [wFn, ↓reduceDIte, Nat.zero_add, one_ne_zero, hp_ne1]
        · by_cases hsp : s + 1 = p
          · have hs_ne_p : s ≠ p := by omega
            have hOff_s := hOpenOff ⟨a + s, has_lt⟩ (show a < a + s by omega) (show a + s < c by omega)
            have hFirst : lift (L[a + s]'has_lt)
                (L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos)) =
                Fin.castAdd M (L[a + s]'has_lt) :=
              hLiftOff _ _ hOff_s.1 hOff_s.2
            have hc_eq : a + s + 1 = c := by omega
            have hSecond : lift (L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos)) v = b_prev := by
              have h2Eq : L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos) =
                  L[c % d]'(Nat.mod_lt c hd_pos) :=
                hGetEq _ _ (by rw [hc_eq])
              rw [h2Eq]
              exact Fin.ext (by simp only [b_prev, Fin.val_natAdd]; exact hTermC hd_pos)
            have hp_ne0 : p ≠ 0 := by omega
            rw [hFirst, hSecond]
            simp only [wFn, hs0, hs_ne_p, hsp, hp_ne0, ↓reduceDIte]
          · have hs_ne_p : s ≠ p := by omega
            have hs1_ne0 : s + 1 ≠ 0 := by omega
            have has1_lt : a + (s + 1) < d := by omega
            have hmod1 : (a + s + 1) % d = a + (s + 1) := by
              have : a + s + 1 = a + (s + 1) := by omega
              rw [this]
              exact Nat.mod_eq_of_lt has1_lt
            have hOff_s := hOpenOff ⟨a + s, has_lt⟩ (show a < a + s by omega) (show a + s < c by omega)
            have hOff_s1 := hOpenOff ⟨a + (s + 1), has1_lt⟩
              (show a < a + (s + 1) by omega) (show a + (s + 1) < c by omega)
            have hFirst : lift (L[a + s]'has_lt)
                (L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos)) =
                Fin.castAdd M (L[a + s]'has_lt) :=
              hLiftOff _ _ hOff_s.1 hOff_s.2
            have hSecond : lift (L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos)) v =
                Fin.castAdd M (L[a + (s + 1)]'has1_lt) := by
              have h2Eq : L[(a + s + 1) % d]'(Nat.mod_lt _ hd_pos) = L[a + (s + 1)]'has1_lt :=
                hGetEq _ _ hmod1
              rw [h2Eq]
              exact hLiftOff _ v hOff_s1.1 hOff_s1.2
            rw [hFirst, hSecond]
            simp only [wFn, hs0, hs_ne_p, hs1_ne0, hsp, ↓reduceDIte]
      change (((tris_sd.map (fc1tpsSlitTri tris_sd α β)).filter (fun f => decide (b ∈ f))).map
        (fun f => f \ {b})).Perm _
      rw [hLk, ← hSliceListEq]
      exact hPermEdges

  
  have hArrowAt : ∀ (v₀ : Fin N_sd) (L' : List (Fin N_sd)),
      (combLinkArrows tris_sd v₀).Perm ((List.finRange L'.length).map fun i =>
        (L'[i.val]'i.isLt,
         L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      ∀ (r : ℕ) (hr : r < L'.length),
      (L'[(r + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)), v₀) ∈
        combLinkArrows tris_sd (L'[r]'hr) := by
    intro v₀ L' hPerm' r hr
    apply hArrowSymm v₀
    refine hPerm'.symm.mem_iff.mp ?_
    exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange ⟨r, hr⟩, rfl⟩

  have hPredSlot : ∀ (u₀ v z : Fin N_sd) (L' : List (Fin N_sd)),
      L'.Nodup →
      ∀ hpos' : 0 < L'.length,
      (combLinkArrows tris_sd u₀).Perm ((List.finRange L'.length).map fun i =>
        (L'[i.val]'i.isLt,
         L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      (z, v) ∈ combLinkArrows tris_sd u₀ →
      ∀ (q_v : ℕ) (hq_lt : q_v < L'.length),
      L'[q_v]'hq_lt = v →
      List.idxOf z L' = if q_v = 0 then L'.length - 1 else q_v - 1 := by
    intro u₀ v z L' hNodup' hpos' hPerm' hMem' q_v hq_lt hq_eq
    have hMemMap := hPerm'.mem_iff.mp hMem'
    rcases List.mem_map.mp hMemMap with ⟨i, _, hi_eq⟩
    rcases Prod.mk.inj hi_eq with ⟨hz_eq, hv_eq⟩
    have hv_eq' : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ hpos') = L'[q_v]'hq_lt :=
      hv_eq.trans hq_eq.symm
    have hmod_eq : (i.val + 1) % L'.length = q_v := hNodup'.getElem_inj_iff.mp hv_eq'
    rw [hModSucc i.isLt] at hmod_eq
    have hi_idx : List.idxOf z L' = i.val := by
      rw [← hz_eq]
      exact hNodup'.idxOf_getElem i.val i.isLt
    rw [hi_idx]
    have hi_lt := i.isLt
    split_ifs at hmod_eq ⊢ <;> omega

  let v_star : Fin N_sd := α[0]'hLa_pos
  let us_star : List (Fin N_sd) :=
    fc1tpsLinkWalk tris_sd v_star (combLinkArrows tris_sd v_star).length (α[1]'(by omega))
  let ib_in : ℕ := List.idxOf (β[L_b - 1]'(by omega)) us_star
  let ia_in : ℕ := List.idxOf (α[L_a - 1]'(by omega)) us_star
  let ib_out : ℕ := List.idxOf (β[1]'(by omega)) us_star

  let us_α (k : ℕ) (hk : k < L_a) : List (Fin N_sd) :=
    fc1tpsLinkWalk tris_sd (α[k]'hk) (combLinkArrows tris_sd (α[k]'hk)).length
      (α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos))
  let i_prev_α (k : ℕ) (hk : k < L_a) : ℕ :=
    List.idxOf (α[k - 1]'(by omega)) (us_α k hk)

  let us_β (j : ℕ) (hj : j < L_b) : List (Fin N_sd) :=
    fc1tpsLinkWalk tris_sd (β[j]'hj) (combLinkArrows tris_sd (β[j]'hj)).length
      (β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos))
  let i_prev_β (j : ℕ) (hj : j < L_b) : ℕ :=
    List.idxOf (β[j - 1]'(by omega)) (us_β j hj)

  have hLiftV0 : ∀ x : Fin N_sd,
      (lift v_star x).val = N_sd +
        (if List.idxOf x us_star < ib_in then 0
         else if List.idxOf x us_star < ia_in then L_a
         else if List.idxOf x us_star < ib_out then L_a + L_b
         else 2 * L_a + L_b) := by
    intro x
    simp only [lift, fc1tpsLiftCorner, hLa0, hLb0, and_self, ↓reduceDIte, v_star, us_star,
      ib_in, ia_in, ib_out, L_a, L_b, Fin.val_natAdd]

  have hLiftVA : ∀ (k : ℕ) (hk : k < L_a), 0 < k → ∀ x : Fin N_sd,
      (lift (α[k]'hk) x).val = N_sd +
        (if List.idxOf x (us_α k hk) < i_prev_α k hk then k else 2 * L_a + L_b - k) := by
    intro k hk hk_pos x
    have hv0 : ∀ h0 : 0 < α.length, α[k]'hk ≠ α[0]'h0 := by
      intro h0 hEq
      have := hNodupA.getElem_inj_iff.mp hEq
      omega
    have hvα : α[k]'hk ∈ α := List.getElem_mem hk
    have hk_idx : List.idxOf (α[k]'hk) α = k := hNodupA.idxOf_getElem k hk
    simp only [lift, fc1tpsLiftCorner, hLa0, hLb0, and_self, ↓reduceDIte, hv0, hvα, Fin.val_natAdd]
    have hNextEq : α[(List.idxOf (α[k]'hk) α + 1) % α.length]'(Nat.mod_lt _ hLa_pos) =
        α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos) :=
      hGetEq _ _ (by rw [hk_idx])
    have hPrevEq : α[List.idxOf (α[k]'hk) α - 1]'(by
          have := List.idxOf_lt_length_of_mem hvα; omega) =
        α[k - 1]'(by omega) :=
      hGetEq _ _ (by rw [hk_idx])
    rw [hNextEq, hPrevEq]
    simp only [hk_idx]
    rfl

  have hLiftVB : ∀ (j : ℕ) (hj : j < L_b), 0 < j → ∀ x : Fin N_sd,
      (lift (β[j]'hj) x).val = N_sd +
        (if List.idxOf x (us_β j hj) < i_prev_β j hj then 2 * L_a + L_b + j
         else L_a + L_b - j) := by
    intro j hj hj_pos x
    have hv0_b : β[j]'hj ≠ β[0]'hLb_pos := by
      intro hEq
      have := hNodupB.getElem_inj_iff.mp hEq
      omega
    have hv0 : ∀ h0 : 0 < α.length, β[j]'hj ≠ α[0]'h0 := by
      intro h0 hEq
      exact hv0_b (hEq.trans hv0_eq)
    have hvβ : β[j]'hj ∈ β := List.getElem_mem hj
    have hvα : β[j]'hj ∉ α := fun h_in =>
      hv0 hLa_pos ((hInterIff (β[j]'hj)).mp ⟨h_in, hvβ⟩)
    have hj_idx : List.idxOf (β[j]'hj) β = j := hNodupB.idxOf_getElem j hj
    have hj_ne0 : j ≠ 0 := by omega
    simp only [lift, fc1tpsLiftCorner, hLa0, hLb0, and_self, ↓reduceDIte, hv0, hvα, hvβ,
      Fin.val_natAdd]
    have hNextEq : β[(List.idxOf (β[j]'hj) β + 1) % β.length]'(Nat.mod_lt _ hLb_pos) =
        β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos) :=
      hGetEq _ _ (by rw [hj_idx])
    have hPrevEq : β[List.idxOf (β[j]'hj) β - 1]'(by
          have := List.idxOf_lt_length_of_mem hvβ; omega) =
        β[j - 1]'(by omega) :=
      hGetEq _ _ (by rw [hj_idx])
    rw [hNextEq, hPrevEq, hj_idx]
    simp only [hj_ne0, ↓reduceIte]
    rfl

  
  obtain ⟨hNodup_star0, _, hLen8_star0, ⟨⟨hOrd1_0, hOrd2_0, hOrd3_0, hOrd4_0⟩,
    hus0_0, hus_ibin_0, hus_iain_0, hus_ibout_0, hPerm_star0, hCut_star0⟩⟩ := hSpecV0 hLa hLb
  have hNodup_star : us_star.Nodup := hNodup_star0
  have hLen8_star : 8 ≤ us_star.length := hLen8_star0
  have hOrd1 : 2 ≤ ib_in := hOrd1_0
  have hOrd2 : ib_in + 2 ≤ ia_in := hOrd2_0
  have hOrd3 : ia_in + 2 ≤ ib_out := hOrd3_0
  have hOrd4 : ib_out + 2 ≤ us_star.length := hOrd4_0
  have hus0 : us_star[0]'(by omega) = α[1]'(by omega) := hus0_0
  have hus_ibin : us_star[ib_in]'(by omega) = β[L_b - 1]'(by omega) := hus_ibin_0
  have hus_iain : us_star[ia_in]'(by omega) = α[L_a - 1]'(by omega) := hus_iain_0
  have hus_ibout : us_star[ib_out]'(by omega) = β[1]'(by omega) := hus_ibout_0
  have hPerm_star : (combLinkArrows tris_sd v_star).Perm ((List.finRange us_star.length).map fun i =>
      (us_star[i.val]'i.isLt,
       us_star[(i.val + 1) % us_star.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
    hPerm_star0
  have hCut_star : ∀ r : Fin us_star.length,
      (us_star[r.val]'r.isLt ∈ α ∨ us_star[r.val]'r.isLt ∈ β) ↔
        (r.val = 0 ∨ r.val = ib_in ∨ r.val = ia_in ∨ r.val = ib_out) := hCut_star0

  have hOrdVA : ∀ (k : ℕ) (hk : k < L_a), 0 < k →
      4 ≤ (us_α k hk).length ∧ 2 ≤ i_prev_α k hk ∧ i_prev_α k hk + 2 ≤ (us_α k hk).length := by
    intro k hk hk_pos
    obtain ⟨_, _, h4, ⟨⟨ho1, ho2⟩, _⟩⟩ := hSpecVA hLa hLb k hk hk_pos
    exact ⟨h4, ho1, ho2⟩

  have hUnpackVA : ∀ (k : ℕ) (hk : k < L_a) (hk_pos : 0 < k),
      (us_α k hk).Nodup ∧
      4 ≤ (us_α k hk).length ∧
      2 ≤ i_prev_α k hk ∧
      i_prev_α k hk + 2 ≤ (us_α k hk).length ∧
      (us_α k hk)[0]'(by have := hOrdVA k hk hk_pos; omega) =
        α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos) ∧
      (us_α k hk)[i_prev_α k hk]'(by have := hOrdVA k hk hk_pos; omega) =
        α[k - 1]'(by omega) ∧
      (combLinkArrows tris_sd (α[k]'hk)).Perm ((List.finRange (us_α k hk).length).map fun i =>
        ((us_α k hk)[i.val]'i.isLt,
         (us_α k hk)[(i.val + 1) % (us_α k hk).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ r : Fin (us_α k hk).length,
        ((us_α k hk)[r.val]'r.isLt ∈ α ∨ (us_α k hk)[r.val]'r.isLt ∈ β) ↔
          (r.val = 0 ∨ r.val = i_prev_α k hk)) := by
    intro k hk hk_pos
    obtain ⟨h1, _, h3, ⟨⟨ho1, ho2⟩, hg0, hgp, hperm, hcut⟩⟩ := hSpecVA hLa hLb k hk hk_pos
    exact ⟨h1, h3, ho1, ho2, hg0, hgp, hperm, hcut⟩

  have hOrdVB : ∀ (j : ℕ) (hj : j < L_b), 0 < j →
      4 ≤ (us_β j hj).length ∧ 2 ≤ i_prev_β j hj ∧ i_prev_β j hj + 2 ≤ (us_β j hj).length := by
    intro j hj hj_pos
    obtain ⟨_, _, h4, ⟨⟨ho1, ho2⟩, _⟩⟩ := hSpecVB hLa hLb j hj hj_pos
    exact ⟨h4, ho1, ho2⟩

  have hUnpackVB : ∀ (j : ℕ) (hj : j < L_b) (hj_pos : 0 < j),
      (us_β j hj).Nodup ∧
      4 ≤ (us_β j hj).length ∧
      2 ≤ i_prev_β j hj ∧
      i_prev_β j hj + 2 ≤ (us_β j hj).length ∧
      (us_β j hj)[0]'(by have := hOrdVB j hj hj_pos; omega) =
        β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos) ∧
      (us_β j hj)[i_prev_β j hj]'(by have := hOrdVB j hj hj_pos; omega) =
        β[j - 1]'(by omega) ∧
      (combLinkArrows tris_sd (β[j]'hj)).Perm ((List.finRange (us_β j hj).length).map fun i =>
        ((us_β j hj)[i.val]'i.isLt,
         (us_β j hj)[(i.val + 1) % (us_β j hj).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ r : Fin (us_β j hj).length,
        ((us_β j hj)[r.val]'r.isLt ∈ α ∨ (us_β j hj)[r.val]'r.isLt ∈ β) ↔
          (r.val = 0 ∨ r.val = i_prev_β j hj)) := by
    intro j hj hj_pos
    obtain ⟨h1, _, h3, ⟨⟨ho1, ho2⟩, hg0, hgp, hperm, hcut⟩⟩ := hSpecVB hLa hLb j hj hj_pos
    exact ⟨h1, h3, ho1, ho2, hg0, hgp, hperm, hcut⟩

  
  have hCornerSlices : ∀ m : Fin M,
      (m.val = 0 ∨ m.val = L_a ∨ m.val = L_a + L_b ∨ m.val = 2 * L_a + L_b) →
      ∃ (v : Fin N_sd) (L : List (Fin N_sd)) (a c : ℕ), IsSectorSlice m v L a c := by
    intro m hCorner
    have hv_m : orig (Fin.natAdd N_sd m) = v_star := by
      rw [hOrigNat]
      unfold fc1tpsBdryOrig
      rcases hCorner with hm | hm | hm | hm <;>
        (split_ifs <;> first | rfl | omega)
    rcases hCorner with hm | hm | hm | hm
    · 
      refine ⟨v_star, us_star, 0, ib_in, hv_m, hNodup_star, by omega, by omega, hPerm_star,
        ?_, ?_, ?_, ?_⟩
      · intro r
        have := r.isLt
        rw [hLiftV0, hNodup_star.idxOf_getElem r.val r.isLt, hm]
        split_ifs <;> omega
      · intro r hr_lo hr_hi
        have hNot := mt (hCut_star r).mp (by omega)
        exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
      · intro ha1
        have hArr0 := hArrowAt v_star us_star hPerm_star 0 (by omega)
        have hmod1 : (0 + 1) % us_star.length = 1 := Nat.mod_eq_of_lt ha1
        have hArr : (us_star[0 + 1]'ha1, v_star) ∈ combLinkArrows tris_sd (α[1]'(by omega)) := by
          have h1Eq : us_star[(0 + 1) % us_star.length]'(Nat.mod_lt _ (by omega)) =
              us_star[0 + 1]'ha1 := hGetEq _ _ hmod1
          rw [← h1Eq, ← hus0]
          exact hArr0
        obtain ⟨hNodup_1, hLen4_1, hOrd1_1, hOrd2_1, _, hus1_prev, hPerm_1, _⟩ :=
          hUnpackVA 1 (by omega) (by omega)
        have hIdx := hPredSlot (α[1]'(by omega)) v_star (us_star[0 + 1]'ha1) (us_α 1 (by omega))
          hNodup_1 (by omega) hPerm_1 hArr (i_prev_α 1 (by omega)) (by omega) hus1_prev
        rw [hus0, hLiftVA 1 (by omega) (by omega), hIdx, hModSucc m.isLt, hm]
        split_ifs <;> omega
      · intro hpos
        have hmod_c : ib_in % us_star.length = ib_in := Nat.mod_eq_of_lt (by omega)
        have hcEq : us_star[ib_in % us_star.length]'(Nat.mod_lt _ hpos) =
            β[L_b - 1]'(by omega) :=
          (hGetEq _ _ hmod_c).trans hus_ibin
        obtain ⟨hNodup_b, hLen4_b, hOrd1_b, hOrd2_b, hus_b0, _, _, _⟩ :=
          hUnpackVB (L_b - 1) (by omega) (by omega)
        have hb0_vstar : (us_β (L_b - 1) (by omega))[0]'(by omega) = v_star := by
          have hmod_b : (L_b - 1 + 1) % L_b = 0 := by
            rw [hModSucc (by omega)]; split_ifs <;> omega
          exact hus_b0.trans ((hGetEq _ _ hmod_b).trans hv0_eq.symm)
        have hIdx : List.idxOf v_star (us_β (L_b - 1) (by omega)) = 0 := by
          rw [← hb0_vstar]
          exact hNodup_b.idxOf_getElem 0 (by omega)
        rw [hcEq, hLiftVB (L_b - 1) (by omega) (by omega), hIdx, hModPred hM_pos m.isLt, hm]
        split_ifs <;> omega
    · 
      refine ⟨v_star, us_star, ib_in, ia_in, hv_m, hNodup_star, by omega, by omega, hPerm_star,
        ?_, ?_, ?_, ?_⟩
      · intro r
        have := r.isLt
        rw [hLiftV0, hNodup_star.idxOf_getElem r.val r.isLt, hm]
        split_ifs <;> omega
      · intro r hr_lo hr_hi
        have hNot := mt (hCut_star r).mp (by omega)
        exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
      · intro ha1
        have hArr0 := hArrowAt v_star us_star hPerm_star ib_in (by omega)
        have hmod1 : (ib_in + 1) % us_star.length = ib_in + 1 := Nat.mod_eq_of_lt ha1
        have hArr : (us_star[ib_in + 1]'ha1, v_star) ∈
            combLinkArrows tris_sd (β[L_b - 1]'(by omega)) := by
          have h1Eq : us_star[(ib_in + 1) % us_star.length]'(Nat.mod_lt _ (by omega)) =
              us_star[ib_in + 1]'ha1 := hGetEq _ _ hmod1
          rw [← h1Eq, ← hus_ibin]
          exact hArr0
        obtain ⟨hNodup_b, hLen4_b, hOrd1_b, hOrd2_b, hus_b0, _, hPerm_b, _⟩ :=
          hUnpackVB (L_b - 1) (by omega) (by omega)
        have hb0_vstar : (us_β (L_b - 1) (by omega))[0]'(by omega) = v_star := by
          have hmod_b : (L_b - 1 + 1) % L_b = 0 := by
            rw [hModSucc (by omega)]; split_ifs <;> omega
          exact hus_b0.trans ((hGetEq _ _ hmod_b).trans hv0_eq.symm)
        have hIdx := hPredSlot (β[L_b - 1]'(by omega)) v_star (us_star[ib_in + 1]'ha1)
          (us_β (L_b - 1) (by omega)) hNodup_b (by omega) hPerm_b hArr 0 (by omega) hb0_vstar
        rw [hus_ibin, hLiftVB (L_b - 1) (by omega) (by omega), hIdx, hModSucc m.isLt, hm]
        split_ifs <;> omega
      · intro hpos
        have hmod_c : ia_in % us_star.length = ia_in := Nat.mod_eq_of_lt (by omega)
        have hcEq : us_star[ia_in % us_star.length]'(Nat.mod_lt _ hpos) =
            α[L_a - 1]'(by omega) :=
          (hGetEq _ _ hmod_c).trans hus_iain
        obtain ⟨hNodup_a, hLen4_a, hOrd1_a, hOrd2_a, hus_a0, _, _, _⟩ :=
          hUnpackVA (L_a - 1) (by omega) (by omega)
        have ha0_vstar : (us_α (L_a - 1) (by omega))[0]'(by omega) = v_star := by
          have hmod_a : (L_a - 1 + 1) % L_a = 0 := by
            rw [hModSucc (by omega)]; split_ifs <;> omega
          exact hus_a0.trans (hGetEq _ _ hmod_a)
        have hIdx : List.idxOf v_star (us_α (L_a - 1) (by omega)) = 0 := by
          rw [← ha0_vstar]
          exact hNodup_a.idxOf_getElem 0 (by omega)
        rw [hcEq, hLiftVA (L_a - 1) (by omega) (by omega), hIdx, hModPred hM_pos m.isLt, hm]
        split_ifs <;> omega
    · 
      refine ⟨v_star, us_star, ia_in, ib_out, hv_m, hNodup_star, by omega, by omega, hPerm_star,
        ?_, ?_, ?_, ?_⟩
      · intro r
        have := r.isLt
        rw [hLiftV0, hNodup_star.idxOf_getElem r.val r.isLt, hm]
        split_ifs <;> omega
      · intro r hr_lo hr_hi
        have hNot := mt (hCut_star r).mp (by omega)
        exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
      · intro ha1
        have hArr0 := hArrowAt v_star us_star hPerm_star ia_in (by omega)
        have hmod1 : (ia_in + 1) % us_star.length = ia_in + 1 := Nat.mod_eq_of_lt ha1
        have hArr : (us_star[ia_in + 1]'ha1, v_star) ∈
            combLinkArrows tris_sd (α[L_a - 1]'(by omega)) := by
          have h1Eq : us_star[(ia_in + 1) % us_star.length]'(Nat.mod_lt _ (by omega)) =
              us_star[ia_in + 1]'ha1 := hGetEq _ _ hmod1
          rw [← h1Eq, ← hus_iain]
          exact hArr0
        obtain ⟨hNodup_a, hLen4_a, hOrd1_a, hOrd2_a, hus_a0, _, hPerm_a, _⟩ :=
          hUnpackVA (L_a - 1) (by omega) (by omega)
        have ha0_vstar : (us_α (L_a - 1) (by omega))[0]'(by omega) = v_star := by
          have hmod_a : (L_a - 1 + 1) % L_a = 0 := by
            rw [hModSucc (by omega)]; split_ifs <;> omega
          exact hus_a0.trans (hGetEq _ _ hmod_a)
        have hIdx := hPredSlot (α[L_a - 1]'(by omega)) v_star (us_star[ia_in + 1]'ha1)
          (us_α (L_a - 1) (by omega)) hNodup_a (by omega) hPerm_a hArr 0 (by omega) ha0_vstar
        rw [hus_iain, hLiftVA (L_a - 1) (by omega) (by omega), hIdx, hModSucc m.isLt, hm]
        split_ifs <;> omega
      · intro hpos
        have hmod_c : ib_out % us_star.length = ib_out := Nat.mod_eq_of_lt (by omega)
        have hcEq : us_star[ib_out % us_star.length]'(Nat.mod_lt _ hpos) =
            β[1]'(by omega) :=
          (hGetEq _ _ hmod_c).trans hus_ibout
        obtain ⟨hNodup_b, hLen4_b, hOrd1_b, hOrd2_b, _, hus_bprev, _, _⟩ :=
          hUnpackVB 1 (by omega) (by omega)
        have hbprev_vstar : (us_β 1 (by omega))[i_prev_β 1 (by omega)]'(by omega) = v_star :=
          hus_bprev.trans hv0_eq.symm
        have hIdx : List.idxOf v_star (us_β 1 (by omega)) = i_prev_β 1 (by omega) := by
          rw [← hbprev_vstar]
          exact hNodup_b.idxOf_getElem _ (by omega)
        rw [hcEq, hLiftVB 1 (by omega) (by omega), hIdx, hModPred hM_pos m.isLt, hm]
        split_ifs <;> omega
    · 
      refine ⟨v_star, us_star, ib_out, us_star.length, hv_m, hNodup_star, by omega, le_rfl,
        hPerm_star, ?_, ?_, ?_, ?_⟩
      · intro r
        have := r.isLt
        rw [hLiftV0, hNodup_star.idxOf_getElem r.val r.isLt, hm]
        split_ifs <;> omega
      · intro r hr_lo hr_hi
        have hNot := mt (hCut_star r).mp (by omega)
        exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
      · intro ha1
        have hArr0 := hArrowAt v_star us_star hPerm_star ib_out (by omega)
        have hmod1 : (ib_out + 1) % us_star.length = ib_out + 1 := Nat.mod_eq_of_lt ha1
        have hArr : (us_star[ib_out + 1]'ha1, v_star) ∈
            combLinkArrows tris_sd (β[1]'(by omega)) := by
          have h1Eq : us_star[(ib_out + 1) % us_star.length]'(Nat.mod_lt _ (by omega)) =
              us_star[ib_out + 1]'ha1 := hGetEq _ _ hmod1
          rw [← h1Eq, ← hus_ibout]
          exact hArr0
        obtain ⟨hNodup_b, hLen4_b, hOrd1_b, hOrd2_b, _, hus_bprev, hPerm_b, _⟩ :=
          hUnpackVB 1 (by omega) (by omega)
        have hbprev_vstar : (us_β 1 (by omega))[i_prev_β 1 (by omega)]'(by omega) = v_star :=
          hus_bprev.trans hv0_eq.symm
        have hIdx := hPredSlot (β[1]'(by omega)) v_star (us_star[ib_out + 1]'ha1)
          (us_β 1 (by omega)) hNodup_b (by omega) hPerm_b hArr
          (i_prev_β 1 (by omega)) (by omega) hbprev_vstar
        rw [hus_ibout, hLiftVB 1 (by omega) (by omega), hIdx, hModSucc m.isLt, hm]
        split_ifs <;> omega
      · intro hpos
        have hcEq : us_star[us_star.length % us_star.length]'(Nat.mod_lt _ hpos) =
            α[1]'(by omega) :=
          (hGetEq _ _ (Nat.mod_self _)).trans hus0
        obtain ⟨hNodup_a, hLen4_a, hOrd1_a, hOrd2_a, _, hus_aprev, _, _⟩ :=
          hUnpackVA 1 (by omega) (by omega)
        have haprev_vstar : (us_α 1 (by omega))[i_prev_α 1 (by omega)]'(by omega) = v_star :=
          hus_aprev
        have hIdx : List.idxOf v_star (us_α 1 (by omega)) = i_prev_α 1 (by omega) := by
          rw [← haprev_vstar]
          exact hNodup_a.idxOf_getElem _ (by omega)
        rw [hcEq, hLiftVA 1 (by omega) (by omega), hIdx, hModPred hM_pos m.isLt, hm]
        split_ifs <;> omega

  
  have hCurveSlices : ∀ m : Fin M,
      ¬ (m.val = 0 ∨ m.val = L_a ∨ m.val = L_a + L_b ∨ m.val = 2 * L_a + L_b) →
      ∃ (v : Fin N_sd) (L : List (Fin N_sd)) (a c : ℕ), IsSectorSlice m v L a c := by
    intro m hNotCorner
    have hm_lt := m.isLt
    by_cases hSide1 : m.val < L_a
    · 
      let k : ℕ := m.val
      have hk_def : k = m.val := rfl
      have hk : k < L_a := hSide1
      have hk_pos : 0 < k := by omega
      have hv_m : orig (Fin.natAdd N_sd m) = α[k]'hk := by
        rw [hOrigNat]
        unfold fc1tpsBdryOrig
        split_ifs <;> first | rfl | omega
      obtain ⟨hNodup_k, hLen4_k, hOrd1_k, hOrd2_k, hus_k0, hus_kprev, hPerm_k, hCut_k⟩ :=
        hUnpackVA k hk hk_pos
      refine ⟨α[k]'hk, us_α k hk, 0, i_prev_α k hk, hv_m, hNodup_k, hOrd1_k,
        by omega, hPerm_k, ?_, ?_, ?_, ?_⟩
      · intro r
        have := r.isLt
        rw [hLiftVA k hk hk_pos, hNodup_k.idxOf_getElem r.val r.isLt]
        split_ifs <;> omega
      · intro r hr_lo hr_hi
        have hNot := mt (hCut_k r).mp (by omega)
        exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
      · intro ha1
        have hArr0 := hArrowAt (α[k]'hk) (us_α k hk) hPerm_k 0 (by omega)
        have hmod1 : (0 + 1) % (us_α k hk).length = 1 := Nat.mod_eq_of_lt ha1
        have h1Eq : (us_α k hk)[(0 + 1) % (us_α k hk).length]'(Nat.mod_lt _ (by omega)) =
            (us_α k hk)[0 + 1]'ha1 := hGetEq _ _ hmod1
        by_cases hk1 : k + 1 = L_a
        · have h0Eq : (us_α k hk)[0]'(by omega) = v_star := by
            have hmod_a : (k + 1) % L_a = 0 := by rw [hk1, Nat.mod_self]
            exact hus_k0.trans (hGetEq _ _ hmod_a)
          have hArr : ((us_α k hk)[0 + 1]'ha1, α[k]'hk) ∈ combLinkArrows tris_sd v_star := by
            rw [← h1Eq, ← h0Eq]; exact hArr0
          have h_iain_k : us_star[ia_in]'(by omega) = α[k]'hk :=
            hus_iain.trans (hGetEq _ _ (by omega))
          have hIdx := hPredSlot v_star (α[k]'hk) ((us_α k hk)[0 + 1]'ha1) us_star
            hNodup_star (by omega) hPerm_star hArr ia_in (by omega) h_iain_k
          rw [h0Eq, hLiftV0, hIdx, hModSucc m.isLt]
          split_ifs <;> omega
        · have hk1_lt : k + 1 < L_a := by omega
          have h0Eq : (us_α k hk)[0]'(by omega) = α[k + 1]'hk1_lt :=
            hus_k0.trans (hGetEq _ _ (Nat.mod_eq_of_lt hk1_lt))
          have hArr : ((us_α k hk)[0 + 1]'ha1, α[k]'hk) ∈
              combLinkArrows tris_sd (α[k + 1]'hk1_lt) := by
            rw [← h1Eq, ← h0Eq]; exact hArr0
          obtain ⟨hNodup_n, hLen4_n, hOrd1_n, hOrd2_n, _, hus_nprev, hPerm_n, _⟩ :=
            hUnpackVA (k + 1) hk1_lt (by omega)
          have hn_prev_k : (us_α (k + 1) hk1_lt)[i_prev_α (k + 1) hk1_lt]'(by omega) = α[k]'hk :=
            hus_nprev.trans (hGetEq _ _ (by omega))
          have hIdx := hPredSlot (α[k + 1]'hk1_lt) (α[k]'hk) ((us_α k hk)[0 + 1]'ha1)
            (us_α (k + 1) hk1_lt) hNodup_n (by omega) hPerm_n hArr
            (i_prev_α (k + 1) hk1_lt) (by omega) hn_prev_k
          rw [h0Eq, hLiftVA (k + 1) hk1_lt (by omega), hIdx, hModSucc m.isLt]
          split_ifs <;> omega
      · intro hpos
        have hmod_c : i_prev_α k hk % (us_α k hk).length = i_prev_α k hk :=
          Nat.mod_eq_of_lt (by omega)
        have hcEq : (us_α k hk)[i_prev_α k hk % (us_α k hk).length]'(Nat.mod_lt _ hpos) =
            α[k - 1]'(by omega) :=
          (hGetEq _ _ hmod_c).trans hus_kprev
        by_cases hk_one : k = 1
        · have hk_vstar : α[k - 1]'(by omega) = v_star := hGetEq _ _ (by omega)
          have hus0_k : us_star[0]'(by omega) = α[k]'hk :=
            hus0.trans (hGetEq _ _ hk_one.symm)
          have hIdx : List.idxOf (α[k]'hk) us_star = 0 := by
            rw [← hus0_k]; exact hNodup_star.idxOf_getElem 0 (by omega)
          rw [hcEq, hk_vstar, hLiftV0, hIdx, hModPred hM_pos m.isLt]
          split_ifs <;> omega
        · have hk1_lt : k - 1 < L_a := by omega
          have hk1_pos : 0 < k - 1 := by omega
          obtain ⟨hNodup_p, hLen4_p, hOrd1_p, hOrd2_p, hus_p0, _, _, _⟩ :=
            hUnpackVA (k - 1) hk1_lt hk1_pos
          have hp0_k : (us_α (k - 1) hk1_lt)[0]'(by omega) = α[k]'hk := by
            have hmod_p : (k - 1 + 1) % L_a = k := by
              rw [show k - 1 + 1 = k by omega]
              exact Nat.mod_eq_of_lt hk
            exact hus_p0.trans (hGetEq _ _ hmod_p)
          have hIdx : List.idxOf (α[k]'hk) (us_α (k - 1) hk1_lt) = 0 := by
            rw [← hp0_k]; exact hNodup_p.idxOf_getElem 0 (by omega)
          rw [hcEq, hLiftVA (k - 1) hk1_lt hk1_pos, hIdx, hModPred hM_pos m.isLt]
          split_ifs <;> omega
    · by_cases hSide2 : m.val < L_a + L_b
      · 
        let j : ℕ := L_a + L_b - m.val
        have hj_def : j = L_a + L_b - m.val := rfl
        have hj : j < L_b := by omega
        have hj_pos : 0 < j := by omega
        have hv_m : orig (Fin.natAdd N_sd m) = β[j]'hj := by
          rw [hOrigNat]
          unfold fc1tpsBdryOrig
          split_ifs <;> first | rfl | omega
        obtain ⟨hNodup_j, hLen4_j, hOrd1_j, hOrd2_j, hus_j0, hus_jprev, hPerm_j, hCut_j⟩ :=
          hUnpackVB j hj hj_pos
        refine ⟨β[j]'hj, us_β j hj, i_prev_β j hj, (us_β j hj).length, hv_m, hNodup_j,
          hOrd2_j, le_rfl, hPerm_j, ?_, ?_, ?_, ?_⟩
        · intro r
          have := r.isLt
          rw [hLiftVB j hj hj_pos, hNodup_j.idxOf_getElem r.val r.isLt]
          split_ifs <;> omega
        · intro r hr_lo hr_hi
          have hNot := mt (hCut_j r).mp (by omega)
          exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
        · intro ha1
          have hArr0 := hArrowAt (β[j]'hj) (us_β j hj) hPerm_j (i_prev_β j hj) (by omega)
          have hmod1 : (i_prev_β j hj + 1) % (us_β j hj).length = i_prev_β j hj + 1 :=
            Nat.mod_eq_of_lt ha1
          have h1Eq : (us_β j hj)[(i_prev_β j hj + 1) % (us_β j hj).length]'(Nat.mod_lt _ (by omega)) =
              (us_β j hj)[i_prev_β j hj + 1]'ha1 := hGetEq _ _ hmod1
          by_cases hj_one : j = 1
          · have haEq : (us_β j hj)[i_prev_β j hj]'(by omega) = v_star :=
              hus_jprev.trans ((hGetEq _ _ (by omega)).trans hv0_eq.symm)
            have hArr : ((us_β j hj)[i_prev_β j hj + 1]'ha1, β[j]'hj) ∈
                combLinkArrows tris_sd v_star := by
              rw [← h1Eq, ← haEq]; exact hArr0
            have h_ibout_j : us_star[ib_out]'(by omega) = β[j]'hj :=
              hus_ibout.trans (hGetEq _ _ hj_one.symm)
            have hIdx := hPredSlot v_star (β[j]'hj) ((us_β j hj)[i_prev_β j hj + 1]'ha1) us_star
              hNodup_star (by omega) hPerm_star hArr ib_out (by omega) h_ibout_j
            rw [haEq, hLiftV0, hIdx, hModSucc m.isLt]
            split_ifs <;> omega
          · have hj1_lt : j - 1 < L_b := by omega
            have hj1_pos : 0 < j - 1 := by omega
            have hArr : ((us_β j hj)[i_prev_β j hj + 1]'ha1, β[j]'hj) ∈
                combLinkArrows tris_sd (β[j - 1]'hj1_lt) := by
              rw [← h1Eq, ← hus_jprev]; exact hArr0
            obtain ⟨hNodup_p, hLen4_p, hOrd1_p, hOrd2_p, hus_p0, _, hPerm_p, _⟩ :=
              hUnpackVB (j - 1) hj1_lt hj1_pos
            have hp0_j : (us_β (j - 1) hj1_lt)[0]'(by omega) = β[j]'hj := by
              have hmod_p : (j - 1 + 1) % L_b = j := by
                rw [show j - 1 + 1 = j by omega]
                exact Nat.mod_eq_of_lt hj
              exact hus_p0.trans (hGetEq _ _ hmod_p)
            have hIdx := hPredSlot (β[j - 1]'hj1_lt) (β[j]'hj)
              ((us_β j hj)[i_prev_β j hj + 1]'ha1) (us_β (j - 1) hj1_lt)
              hNodup_p (by omega) hPerm_p hArr 0 (by omega) hp0_j
            rw [hus_jprev, hLiftVB (j - 1) hj1_lt hj1_pos, hIdx, hModSucc m.isLt]
            split_ifs <;> omega
        · intro hpos
          have hcEq : (us_β j hj)[(us_β j hj).length % (us_β j hj).length]'(Nat.mod_lt _ hpos) =
              β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos) :=
            (hGetEq _ _ (Nat.mod_self _)).trans hus_j0
          by_cases hj1 : j + 1 = L_b
          · have hj_vstar : β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos) = v_star := by
              have hmod_b : (j + 1) % L_b = 0 := by rw [hj1, Nat.mod_self]
              exact (hGetEq _ _ hmod_b).trans hv0_eq.symm
            have h_ibin_j : us_star[ib_in]'(by omega) = β[j]'hj :=
              hus_ibin.trans (hGetEq _ _ (by omega))
            have hIdx : List.idxOf (β[j]'hj) us_star = ib_in := by
              rw [← h_ibin_j]; exact hNodup_star.idxOf_getElem ib_in (by omega)
            rw [hcEq, hj_vstar, hLiftV0, hIdx, hModPred hM_pos m.isLt]
            split_ifs <;> omega
          · have hj1_lt : j + 1 < L_b := by omega
            have hj_next : β[(j + 1) % L_b]'(Nat.mod_lt _ hLb_pos) = β[j + 1]'hj1_lt :=
              hGetEq _ _ (Nat.mod_eq_of_lt hj1_lt)
            obtain ⟨hNodup_n, hLen4_n, hOrd1_n, hOrd2_n, _, hus_nprev, _, _⟩ :=
              hUnpackVB (j + 1) hj1_lt (by omega)
            have hn_prev_j : (us_β (j + 1) hj1_lt)[i_prev_β (j + 1) hj1_lt]'(by omega) = β[j]'hj :=
              hus_nprev.trans (hGetEq _ _ (by omega))
            have hIdx : List.idxOf (β[j]'hj) (us_β (j + 1) hj1_lt) = i_prev_β (j + 1) hj1_lt := by
              rw [← hn_prev_j]; exact hNodup_n.idxOf_getElem _ (by omega)
            rw [hcEq, hj_next, hLiftVB (j + 1) hj1_lt (by omega), hIdx, hModPred hM_pos m.isLt]
            split_ifs <;> omega
      · by_cases hSide3 : m.val < 2 * L_a + L_b
        · 
          let k : ℕ := 2 * L_a + L_b - m.val
          have hk_def : k = 2 * L_a + L_b - m.val := rfl
          have hk : k < L_a := by omega
          have hk_pos : 0 < k := by omega
          have hv_m : orig (Fin.natAdd N_sd m) = α[k]'hk := by
            rw [hOrigNat]
            unfold fc1tpsBdryOrig
            split_ifs <;> first | rfl | omega
          obtain ⟨hNodup_k, hLen4_k, hOrd1_k, hOrd2_k, hus_k0, hus_kprev, hPerm_k, hCut_k⟩ :=
            hUnpackVA k hk hk_pos
          refine ⟨α[k]'hk, us_α k hk, i_prev_α k hk, (us_α k hk).length, hv_m, hNodup_k,
            hOrd2_k, le_rfl, hPerm_k, ?_, ?_, ?_, ?_⟩
          · intro r
            have := r.isLt
            rw [hLiftVA k hk hk_pos, hNodup_k.idxOf_getElem r.val r.isLt]
            split_ifs <;> omega
          · intro r hr_lo hr_hi
            have hNot := mt (hCut_k r).mp (by omega)
            exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
          · intro ha1
            have hArr0 := hArrowAt (α[k]'hk) (us_α k hk) hPerm_k (i_prev_α k hk) (by omega)
            have hmod1 : (i_prev_α k hk + 1) % (us_α k hk).length = i_prev_α k hk + 1 :=
              Nat.mod_eq_of_lt ha1
            have h1Eq :
                (us_α k hk)[(i_prev_α k hk + 1) % (us_α k hk).length]'(Nat.mod_lt _ (by omega)) =
                (us_α k hk)[i_prev_α k hk + 1]'ha1 := hGetEq _ _ hmod1
            by_cases hk_one : k = 1
            · have haEq : (us_α k hk)[i_prev_α k hk]'(by omega) = v_star :=
                hus_kprev.trans (hGetEq _ _ (by omega))
              have hArr : ((us_α k hk)[i_prev_α k hk + 1]'ha1, α[k]'hk) ∈
                  combLinkArrows tris_sd v_star := by
                rw [← h1Eq, ← haEq]; exact hArr0
              have hus0_k : us_star[0]'(by omega) = α[k]'hk :=
                hus0.trans (hGetEq _ _ hk_one.symm)
              have hIdx := hPredSlot v_star (α[k]'hk) ((us_α k hk)[i_prev_α k hk + 1]'ha1) us_star
                hNodup_star (by omega) hPerm_star hArr 0 (by omega) hus0_k
              rw [haEq, hLiftV0, hIdx, hModSucc m.isLt]
              split_ifs <;> omega
            · have hk1_lt : k - 1 < L_a := by omega
              have hk1_pos : 0 < k - 1 := by omega
              have hArr : ((us_α k hk)[i_prev_α k hk + 1]'ha1, α[k]'hk) ∈
                  combLinkArrows tris_sd (α[k - 1]'hk1_lt) := by
                rw [← h1Eq, ← hus_kprev]; exact hArr0
              obtain ⟨hNodup_p, hLen4_p, hOrd1_p, hOrd2_p, hus_p0, _, hPerm_p, _⟩ :=
                hUnpackVA (k - 1) hk1_lt hk1_pos
              have hp0_k : (us_α (k - 1) hk1_lt)[0]'(by omega) = α[k]'hk := by
                have hmod_p : (k - 1 + 1) % L_a = k := by
                  rw [show k - 1 + 1 = k by omega]
                  exact Nat.mod_eq_of_lt hk
                exact hus_p0.trans (hGetEq _ _ hmod_p)
              have hIdx := hPredSlot (α[k - 1]'hk1_lt) (α[k]'hk)
                ((us_α k hk)[i_prev_α k hk + 1]'ha1) (us_α (k - 1) hk1_lt)
                hNodup_p (by omega) hPerm_p hArr 0 (by omega) hp0_k
              rw [hus_kprev, hLiftVA (k - 1) hk1_lt hk1_pos, hIdx, hModSucc m.isLt]
              split_ifs <;> omega
          · intro hpos
            have hcEq : (us_α k hk)[(us_α k hk).length % (us_α k hk).length]'(Nat.mod_lt _ hpos) =
                α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos) :=
              (hGetEq _ _ (Nat.mod_self _)).trans hus_k0
            by_cases hk1 : k + 1 = L_a
            · have hk_vstar : α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos) = v_star := by
                have hmod_a : (k + 1) % L_a = 0 := by rw [hk1, Nat.mod_self]
                exact hGetEq _ _ hmod_a
              have h_iain_k : us_star[ia_in]'(by omega) = α[k]'hk :=
                hus_iain.trans (hGetEq _ _ (by omega))
              have hIdx : List.idxOf (α[k]'hk) us_star = ia_in := by
                rw [← h_iain_k]; exact hNodup_star.idxOf_getElem ia_in (by omega)
              rw [hcEq, hk_vstar, hLiftV0, hIdx, hModPred hM_pos m.isLt]
              split_ifs <;> omega
            · have hk1_lt : k + 1 < L_a := by omega
              have hk_next : α[(k + 1) % L_a]'(Nat.mod_lt _ hLa_pos) = α[k + 1]'hk1_lt :=
                hGetEq _ _ (Nat.mod_eq_of_lt hk1_lt)
              obtain ⟨hNodup_n, hLen4_n, hOrd1_n, hOrd2_n, _, hus_nprev, _, _⟩ :=
                hUnpackVA (k + 1) hk1_lt (by omega)
              have hn_prev_k : (us_α (k + 1) hk1_lt)[i_prev_α (k + 1) hk1_lt]'(by omega) = α[k]'hk :=
                hus_nprev.trans (hGetEq _ _ (by omega))
              have hIdx : List.idxOf (α[k]'hk) (us_α (k + 1) hk1_lt) = i_prev_α (k + 1) hk1_lt := by
                rw [← hn_prev_k]; exact hNodup_n.idxOf_getElem _ (by omega)
              rw [hcEq, hk_next, hLiftVA (k + 1) hk1_lt (by omega), hIdx, hModPred hM_pos m.isLt]
              split_ifs <;> omega
        · 
          let j : ℕ := m.val - (2 * L_a + L_b)
          have hj_def : j = m.val - (2 * L_a + L_b) := rfl
          have hj : j < L_b := by omega
          have hj_pos : 0 < j := by omega
          have hv_m : orig (Fin.natAdd N_sd m) = β[j]'hj := by
            rw [hOrigNat]
            unfold fc1tpsBdryOrig
            split_ifs <;> first | rfl | omega
          obtain ⟨hNodup_j, hLen4_j, hOrd1_j, hOrd2_j, hus_j0, hus_jprev, hPerm_j, hCut_j⟩ :=
            hUnpackVB j hj hj_pos
          refine ⟨β[j]'hj, us_β j hj, 0, i_prev_β j hj, hv_m, hNodup_j, hOrd1_j,
            by omega, hPerm_j, ?_, ?_, ?_, ?_⟩
          · intro r
            have := r.isLt
            rw [hLiftVB j hj hj_pos, hNodup_j.idxOf_getElem r.val r.isLt]
            split_ifs <;> omega
          · intro r hr_lo hr_hi
            have hNot := mt (hCut_j r).mp (by omega)
            exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩
          · intro ha1
            have hArr0 := hArrowAt (β[j]'hj) (us_β j hj) hPerm_j 0 (by omega)
            have hmod1 : (0 + 1) % (us_β j hj).length = 1 := Nat.mod_eq_of_lt ha1
            have h1Eq : (us_β j hj)[(0 + 1) % (us_β j hj).length]'(Nat.mod_lt _ (by omega)) =
                (us_β j hj)[0 + 1]'ha1 := hGetEq _ _ hmod1
            by_cases hj1 : j + 1 = L_b
            · have h0Eq : (us_β j hj)[0]'(by omega) = v_star := by
                have hmod_b : (j + 1) % L_b = 0 := by rw [hj1, Nat.mod_self]
                exact hus_j0.trans ((hGetEq _ _ hmod_b).trans hv0_eq.symm)
              have hArr : ((us_β j hj)[0 + 1]'ha1, β[j]'hj) ∈ combLinkArrows tris_sd v_star := by
                rw [← h1Eq, ← h0Eq]; exact hArr0
              have h_ibin_j : us_star[ib_in]'(by omega) = β[j]'hj :=
                hus_ibin.trans (hGetEq _ _ (by omega))
              have hIdx := hPredSlot v_star (β[j]'hj) ((us_β j hj)[0 + 1]'ha1) us_star
                hNodup_star (by omega) hPerm_star hArr ib_in (by omega) h_ibin_j
              rw [h0Eq, hLiftV0, hIdx, hModSucc m.isLt]
              split_ifs <;> omega
            · have hj1_lt : j + 1 < L_b := by omega
              have h0Eq : (us_β j hj)[0]'(by omega) = β[j + 1]'hj1_lt :=
                hus_j0.trans (hGetEq _ _ (Nat.mod_eq_of_lt hj1_lt))
              have hArr : ((us_β j hj)[0 + 1]'ha1, β[j]'hj) ∈
                  combLinkArrows tris_sd (β[j + 1]'hj1_lt) := by
                rw [← h1Eq, ← h0Eq]; exact hArr0
              obtain ⟨hNodup_n, hLen4_n, hOrd1_n, hOrd2_n, _, hus_nprev, hPerm_n, _⟩ :=
                hUnpackVB (j + 1) hj1_lt (by omega)
              have hn_prev_j : (us_β (j + 1) hj1_lt)[i_prev_β (j + 1) hj1_lt]'(by omega) =
                  β[j]'hj :=
                hus_nprev.trans (hGetEq _ _ (by omega))
              have hIdx := hPredSlot (β[j + 1]'hj1_lt) (β[j]'hj) ((us_β j hj)[0 + 1]'ha1)
                (us_β (j + 1) hj1_lt) hNodup_n (by omega) hPerm_n hArr
                (i_prev_β (j + 1) hj1_lt) (by omega) hn_prev_j
              rw [h0Eq, hLiftVB (j + 1) hj1_lt (by omega), hIdx, hModSucc m.isLt]
              split_ifs <;> omega
          · intro hpos
            have hmod_c : i_prev_β j hj % (us_β j hj).length = i_prev_β j hj :=
              Nat.mod_eq_of_lt (by omega)
            have hcEq : (us_β j hj)[i_prev_β j hj % (us_β j hj).length]'(Nat.mod_lt _ hpos) =
                β[j - 1]'(by omega) :=
              (hGetEq _ _ hmod_c).trans hus_jprev
            by_cases hj_one : j = 1
            · have hj_vstar : β[j - 1]'(by omega) = v_star :=
                (hGetEq _ _ (by omega)).trans hv0_eq.symm
              have h_ibout_j : us_star[ib_out]'(by omega) = β[j]'hj :=
                hus_ibout.trans (hGetEq _ _ hj_one.symm)
              have hIdx : List.idxOf (β[j]'hj) us_star = ib_out := by
                rw [← h_ibout_j]; exact hNodup_star.idxOf_getElem ib_out (by omega)
              rw [hcEq, hj_vstar, hLiftV0, hIdx, hModPred hM_pos m.isLt]
              split_ifs <;> omega
            · have hj1_lt : j - 1 < L_b := by omega
              have hj1_pos : 0 < j - 1 := by omega
              obtain ⟨hNodup_p, hLen4_p, hOrd1_p, hOrd2_p, hus_p0, _, _, _⟩ :=
                hUnpackVB (j - 1) hj1_lt hj1_pos
              have hp0_j : (us_β (j - 1) hj1_lt)[0]'(by omega) = β[j]'hj := by
                have hmod_p : (j - 1 + 1) % L_b = j := by
                  rw [show j - 1 + 1 = j by omega]
                  exact Nat.mod_eq_of_lt hj
                exact hus_p0.trans (hGetEq _ _ hmod_p)
              have hIdx : List.idxOf (β[j]'hj) (us_β (j - 1) hj1_lt) = 0 := by
                rw [← hp0_j]; exact hNodup_p.idxOf_getElem 0 (by omega)
              rw [hcEq, hLiftVB (j - 1) hj1_lt hj1_pos, hIdx, hModPred hM_pos m.isLt]
              split_ifs <;> omega

  
  have hBdryPath : ∀ m : Fin M,
      let b := Fin.natAdd N_sd m
      let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
      ∃ W : List (Fin N_D),
        3 ≤ W.length ∧ W.Nodup ∧
        (∀ h0 : 0 < W.length,
          W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ hL : W.length - 1 < W.length,
          W[W.length - 1]'hL =
            Fin.natAdd N_sd ⟨(m.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
          (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
        lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
          ({W[s.val]'(by have := s.isLt; omega),
            W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) := by
    intro m
    by_cases hC : m.val = 0 ∨ m.val = L_a ∨ m.val = L_a + L_b ∨ m.val = 2 * L_a + L_b
    · obtain ⟨v, L, a, c, hSlice⟩ := hCornerSlices m hC
      exact hSliceToPath m v L a c hSlice
    · obtain ⟨v, L, a, c, hSlice⟩ := hCurveSlices m hC
      exact hSliceToPath m v L a c hSlice

  
  have hMemOfLkPos : ∀ w₀ : Fin N_D,
      0 < ((tris_D.filter (fun f => decide (w₀ ∈ f))).map (fun f => f \ {w₀})).length →
      w₀ ∈ surf2Verts N_D tris_D := by
    intro w₀ hPos
    rw [List.length_map] at hPos
    obtain ⟨f, hf_filt⟩ := List.length_pos_iff_exists_mem.mp hPos
    obtain ⟨hf_mem, hw₀_dec⟩ := List.mem_filter.mp hf_filt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, f, hf_mem, of_decide_eq_true hw₀_dec⟩

  have hLiftShape : ∀ u x : Fin N_sd,
      (∃ u₀ : Fin N_sd, u₀ ∉ α ∧ u₀ ∉ β ∧ lift u x = Fin.castAdd M u₀) ∨
      (∃ m : Fin M, lift u x = Fin.natAdd N_sd m) := by
    intro u x
    unfold lift fc1tpsLiftCorner
    simp only [eq_true (⟨hLa0, hLb0⟩ : 3 ≤ α.length ∧ 3 ≤ β.length), ↓reduceDIte]
    by_cases hv0 : u = α[0]'hLa_pos
    · simp only [eq_true hv0, ↓reduceDIte]; exact Or.inr ⟨_, rfl⟩
    · simp only [eq_false hv0, ↓reduceDIte]
      by_cases hvα : u ∈ α
      · simp only [eq_true hvα, ↓reduceDIte]; exact Or.inr ⟨_, rfl⟩
      · simp only [eq_false hvα, ↓reduceDIte]
        by_cases hvβ : u ∈ β
        · simp only [eq_true hvβ, ↓reduceDIte]; exact Or.inr ⟨_, rfl⟩
        · simp only [eq_false hvβ, ↓reduceDIte]; exact Or.inl ⟨u, hvα, hvβ, rfl⟩

  have hVertsIff : ∀ w : Fin N_D,
      w ∈ surf2Verts N_D tris_D ↔
        (∃ u : Fin N_sd, u ∉ α ∧ u ∉ β ∧ w = Fin.castAdd M u) ∨
        (∃ m : Fin M, w = Fin.natAdd N_sd m) := by
    intro w
    constructor
    · intro hw
      rcases Finset.mem_filter.mp hw with ⟨_, f, hf_mem, hw_f⟩
      rcases List.mem_map.mp hf_mem with ⟨t, _, rfl⟩
      simp only [fc1tpsSlitTri, Finset.mem_insert, Finset.mem_singleton] at hw_f
      rcases hw_f with rfl | rfl | rfl
      · exact hLiftShape t.1 t.2.1
      · exact hLiftShape t.2.1 t.2.2
      · exact hLiftShape t.2.2 t.1
    · rintro (⟨u, huα, huβ, rfl⟩ | ⟨m, rfl⟩)
      · obtain ⟨U, hLenU, _, hPermU⟩ := hIntCyc u huα huβ
        apply hMemOfLkPos
        have hEqLen := hPermU.length_eq
        simp only [List.length_map, List.length_finRange] at hEqLen ⊢
        omega
      · obtain ⟨W, hLenW, _, _, _, _, hPermW⟩ := hBdryPath m
        apply hMemOfLkPos
        have hEqLen := hPermW.length_eq
        simp only [List.length_map, List.length_finRange] at hEqLen ⊢
        omega

  exact ⟨hVertsIff, hIntCyc, hBdryPath⟩

