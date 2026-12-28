import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.ConwayDiagram.SharedPL.Part32
import Submission.ConwayDiagram.ZeroHandle.Part110

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_direct_split_proper_half_link_is_disk2 : (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
      Function.Injective g →
      let tris' := tris.map (fun f => f.image g)
      IsCombDisk2 n tris →
      IsCombDisk2 m tris' ∧
      ∀ e' : Finset (Fin m),
        e' ∈ surf2BdryEdges m tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image g) →
    ∀ (K_sd : ZHCombMan3) (X₀_sd : Finset (Fin K_sd.n)) (σ_sd : Fin K_sd.n → ℤ),
      IsFC1CombMan3 K_sd →
      (∀ t_sd ∈ K_sd.tets, ¬ (zhTetFinset t_sd ⊆ X₀_sd)) →
      (∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
        (∃ t_sd ∈ K_sd.tets, e ⊆ zhTetFinset t_sd) →
          e ∈ surf2Edges K_sd.n (fc1SurfTris K_sd X₀_sd)) →
      (∀ f ∈ fc1SurfTris K_sd X₀_sd,
        ¬ K_sd.isBdryFace f ∧
        (∃ t_neg ∈ K_sd.tets, f ⊆ zhTetFinset t_neg ∧
          ∀ u ∈ zhTetFinset t_neg \ X₀_sd, σ_sd u = -1) ∧
        (∃ t_pos ∈ K_sd.tets, f ⊆ zhTetFinset t_pos ∧
          ∀ u ∈ zhTetFinset t_pos \ X₀_sd, σ_sd u = 1)) →
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
        (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∨
        (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1)) →
      (∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
        ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ e ⊆ F_b) ↔
          e ∈ surf2BdryEdges K_sd.n (fc1SurfTris K_sd X₀_sd))) →
      (∀ x ∈ X₀_sd,
        ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ x ∈ F_b) ↔
          ∃ e ∈ surf2BdryEdges K_sd.n (fc1SurfTris K_sd X₀_sd), x ∈ e)) →
      (let trisS := fc1SurfTris K_sd X₀_sd
       surf2Verts K_sd.n trisS = X₀_sd ∧
       (∀ e ∈ surf2Edges K_sd.n trisS,
         (trisS.filter (fun f => decide (e ⊆ f))).length = 1 ∨
         (trisS.filter (fun f => decide (e ⊆ f))).length = 2) ∧
       (∀ x ∈ X₀_sd,
         let lkEdges := (trisS.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         ((∃ e ∈ surf2BdryEdges K_sd.n trisS, x ∈ e) →
           (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
           ∀ u ∈ lkVerts,
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
         ((¬ ∃ e ∈ surf2BdryEdges K_sd.n trisS, x ∈ e) →
           ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) →
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      ∀ x ∈ X₀_sd,
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (fc1s1EmbNeg K_sd X₀_sd x)) ∧
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (fc1s1EmbPos K_sd X₀_sd x)) :=
by
  
  have hRTSymm : ∀ {α : Type} (R : α → α → Prop),
      (∀ a b, R a b → R b a) →
      ∀ u v, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro α R hSymm u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hSymm _ _ hbc) ih

  have hBarrier : ∀ {α : Type} (R R_sub : α → α → Prop) (P_dom P_bar : α → Prop) (z₀ : α),
      (∀ a, P_bar a → Relation.ReflTransGen R_sub a z₀) →
      (∀ a c, P_dom a → ¬ P_bar a → R a c → R_sub a c ∧ P_dom c) →
      ∀ w, Relation.ReflTransGen R w z₀ → P_dom w → Relation.ReflTransGen R_sub w z₀ := by
    intro α R R_sub P_dom P_bar z₀ hBar hStep w hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _
      exact Relation.ReflTransGen.refl
    | @head a c hab _ ih =>
      intro ha_dom
      by_cases hbar : P_bar a
      · exact hBar a hbar
      · obtain ⟨hsub, hc_dom⟩ := hStep a c ha_dom hbar hab
        exact Relation.ReflTransGen.head hsub (ih hc_dom)

  have hFilterLenCard : ∀ {α : Type} [DecidableEq α] (L : List α) (hNodup : L.Nodup)
      (p : α → Prop) [DecidablePred p],
      (L.filter (fun x => decide (p x))).length = (L.toFinset.filter p).card := by
    intro α _ L hNodup p _
    rw [← List.toFinset_card_of_nodup (hNodup.filter _)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]

  have hCompFilterLen : ∀ {α : Type} (L : List α) (p₁ p₂ : α → Bool),
      (∀ a ∈ L, p₂ a = !(p₁ a)) →
      (L.filter p₁).length + (L.filter p₂).length = L.length := by
    intro α L p₁ p₂ hComp
    induction L with
    | nil => simp
    | cons a tl ih =>
      have ha : p₂ a = !(p₁ a) := hComp a List.mem_cons_self
      have htl_eq := ih (fun x hx => hComp x (List.mem_cons_of_mem a hx))
      rw [List.filter_cons, List.filter_cons, ha]
      cases hp : p₁ a <;> simp <;> omega

  have hLkDegEqMult : ∀ {M : ℕ} (T : List (Finset (Fin M))) (v u : Fin M),
      u ≠ v →
      (((T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
        (fun s => decide (u ∈ s))).length =
      (T.filter (fun f => decide (({v, u} : Finset (Fin M)) ⊆ f))).length := by
    intro M T v u huv
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨fun ⟨⟨huf, _⟩, hvf⟩ => ⟨hvf, huf⟩, fun ⟨hvf, huf⟩ => ⟨⟨huf, huv⟩, hvf⟩⟩

  have hGraphHandshake : ∀ {M : ℕ} (E : List (Finset (Fin M))) (U : Finset (Fin M)),
      E.Nodup →
      (∀ d ∈ E, d.card = 2) →
      (∀ d ∈ E, ∀ a ∈ d, ∀ b ∈ d, a ∈ U → b ∈ U) →
      ∑ u ∈ U, (E.filter (fun d => decide (u ∈ d))).length =
        2 * (E.toFinset.filter (fun d => d ⊆ U)).card := by
    intro M E U hENodup hECard2 hUClosed
    have hLHS : ∑ u ∈ U, (E.filter (fun d => decide (u ∈ d))).length =
        ∑ u ∈ U, ∑ d ∈ E.toFinset, (if u ∈ d then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hFilterLenCard E hENodup (fun d => u ∈ d), Finset.card_filter]
    rw [hLHS, Finset.sum_comm]
    have hInner : ∀ d ∈ E.toFinset,
        (∑ u ∈ U, (if u ∈ d then 1 else 0)) = if d ⊆ U then 2 else 0 := by
      intro d hd_fin
      have hd : d ∈ E := List.mem_toFinset.mp hd_fin
      rw [← Finset.card_filter]
      by_cases hdU : d ⊆ U
      · simp only [hdU, ↓reduceIte]
        have hEq : U.filter (fun u => u ∈ d) = d := by
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hud => ⟨hdU hud, hud⟩⟩
        rw [hEq, hECard2 d hd]
      · simp only [hdU, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u huU hud
        exact hdU (fun b hbd => hUClosed d hd u hud b hbd huU)
    rw [Finset.sum_congr rfl hInner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, smul_eq_mul, mul_comm]

  have hZMod2DiskHomology : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] →
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      (∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      (surf2BdryEdges N tris).Nonempty →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂) →
      (((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1) ∧
      ((((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1) →
        (∀ v ∈ surf2Verts N tris, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2) →
        ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) := by
    intro N tris _hNe hNodup hCard3 hMult hBdryNe hConn hDualConn
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F_set : Finset (Finset (Fin N)) := tris.toFinset
    let E_set : Finset (Finset (Fin N)) := surf2Edges N tris
    let B : Finset (Finset (Fin N)) := surf2BdryEdges N tris
    let V_set : Finset (Fin N) := surf2Verts N tris
    have hF_card : F_set.card = tris.length := List.toFinset_card_of_nodup hNodup
    let d2 : (↥F_set → ZMod 2) →ₗ[ZMod 2] (↥E_set → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        ext e
        simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum]
    }
    let d1 : (↥E_set → ZMod 2) →ₗ[ZMod 2] (↥V_set → ZMod 2) := {
      toFun := fun z v => ∑ e : ↥E_set, if v.1 ∈ e.1 then z e else 0
      map_add' := fun z₁ z₂ => by
        ext v
        simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum]
    }
    let aug : (↥V_set → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun g => ∑ v : ↥V_set, g v
      map_add' := fun g₁ g₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    have hBdryUnique : ∀ (e : Finset (Fin N)) (heB : e ∈ B), ∃ f₀ : ↥F_set,
        e ⊆ f₀.1 ∧ ∀ c : ↥F_set → ZMod 2, d2 c ⟨e, (Finset.mem_filter.mp heB).1⟩ = c f₀ := by
      intro e heB
      have he_pair := Finset.mem_filter.mp heB
      have hlen1 : (F_set.filter (fun f => e ⊆ f)).card = 1 := by
        dsimp only [F_set]
        rw [← hFilterLenCard tris hNodup (fun f => e ⊆ f)]
        exact he_pair.2
      obtain ⟨f₀_val, hf₀_eq⟩ := Finset.card_eq_one.mp hlen1
      have hf₀_mem : f₀_val ∈ F_set.filter (fun f => e ⊆ f) := by rw [hf₀_eq]; simp
      obtain ⟨hf₀_F, he_sub_f₀⟩ := Finset.mem_filter.mp hf₀_mem
      refine ⟨⟨f₀_val, hf₀_F⟩, he_sub_f₀, fun c => ?_⟩
      change (∑ f : ↥F_set, if e ⊆ f.1 then c f else 0) = c ⟨f₀_val, hf₀_F⟩
      have hIff : ∀ f : ↥F_set, e ⊆ f.1 ↔ f = ⟨f₀_val, hf₀_F⟩ := by
        intro f
        constructor
        · intro hef
          have hmem : f.1 ∈ F_set.filter (fun g => e ⊆ g) := Finset.mem_filter.mpr ⟨f.2, hef⟩
          rw [hf₀_eq, Finset.mem_singleton] at hmem
          exact Subtype.ext hmem
        · rintro rfl
          exact he_sub_f₀
      have hSumEq : (∑ f : ↥F_set, if e ⊆ f.1 then c f else 0) =
          ∑ f : ↥F_set, if f = ⟨f₀_val, hf₀_F⟩ then c f else 0 :=
        Finset.sum_congr rfl fun f _ => by simp only [hIff f]
      rw [hSumEq, Finset.sum_ite_eq']
      simp

    have hConstD2 : ∀ c : ↥F_set → ZMod 2,
        (∀ e : ↥E_set, e.1 ∉ B → d2 c e = 0) →
        ∀ (f₁ : Finset (Fin N)) (hf₁ : f₁ ∈ tris) (f₂ : Finset (Fin N)) (hf₂ : f₂ ∈ tris),
          c ⟨f₁, List.mem_toFinset.mpr hf₁⟩ =
          c ⟨f₂, List.mem_toFinset.mpr hf₂⟩ := by
      intro c hc0 f₁ hf₁ f₂ hf₂
      have hStep : ∀ a b : Finset (Fin N),
          (ha : a ∈ tris) → (hb : b ∈ tris) → (a ∩ b).card = 2 →
          c ⟨a, List.mem_toFinset.mpr ha⟩ = c ⟨b, List.mem_toFinset.mpr hb⟩ := by
        intro a b ha hb hcard2
        let e := a ∩ b
        have he_sub_a : e ⊆ a := Finset.inter_subset_left
        have he_sub_b : e ⊆ b := Finset.inter_subset_right
        have heE : e ∈ E_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, a, ha, he_sub_a⟩
        have hab_ne : a ≠ b := by
          intro hEq
          have hc3 := hCard3 a ha
          have hc2 : (a ∩ b).card = 2 := hcard2
          rw [← hEq, Finset.inter_self, hc3] at hc2
          omega
        let fa : ↥F_set := ⟨a, List.mem_toFinset.mpr ha⟩
        let fb : ↥F_set := ⟨b, List.mem_toFinset.mpr hb⟩
        have hfab_ne : fa ≠ fb := fun h => hab_ne (congrArg Subtype.val h)
        have hSubPair : ({a, b} : Finset (Finset (Fin N))) ⊆ F_set.filter (fun f => e ⊆ f) := by
          intro g hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, he_sub_a⟩
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, he_sub_b⟩
        have hPairCard : ({a, b} : Finset (Finset (Fin N))).card = 2 := Finset.card_pair hab_ne
        have hFiltCardLe : (F_set.filter (fun f => e ⊆ f)).card ≤ 2 := by
          dsimp only [F_set]
          rw [← hFilterLenCard tris hNodup (fun f => e ⊆ f)]
          rcases hMult e heE with h1 | h2 <;> omega
        have hFiltEq : F_set.filter (fun f => e ⊆ f) = {a, b} :=
          (Finset.eq_of_subset_of_card_le hSubPair (by omega)).symm
        have he_notB : e ∉ B := by
          intro heB
          have hlen1 : (tris.filter (fun f => decide (e ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp heB).2
          rw [hFilterLenCard tris hNodup (fun f => e ⊆ f)] at hlen1
          change (F_set.filter (fun f => e ⊆ f)).card = 1 at hlen1
          rw [hFiltEq, hPairCard] at hlen1
          omega
        have hd2_zero : d2 c ⟨e, heE⟩ = 0 := hc0 ⟨e, heE⟩ he_notB
        change (∑ f : ↥F_set, if e ⊆ f.1 then c f else 0) = 0 at hd2_zero
        have hIff : ∀ f : ↥F_set, e ⊆ f.1 ↔ f = fa ∨ f = fb := by
          intro f
          constructor
          · intro hef
            have hmem : f.1 ∈ F_set.filter (fun g => e ⊆ g) := Finset.mem_filter.mpr ⟨f.2, hef⟩
            rw [hFiltEq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          · rintro (rfl | rfl)
            · exact he_sub_a
            · exact he_sub_b
        have hSumEq : (∑ f : ↥F_set, if e ⊆ f.1 then c f else 0) = c fa + c fb := by
          have h1 : (∑ f : ↥F_set, if e ⊆ f.1 then c f else 0) =
              ∑ f ∈ (Finset.univ : Finset ↥F_set).filter (fun f => f = fa ∨ f = fb), c f := by
            rw [← Finset.sum_filter]
            congr 1
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIff f]
          have h2 : (Finset.univ : Finset ↥F_set).filter (fun f => f = fa ∨ f = fb) = {fa, fb} := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
          rw [h1, h2, Finset.sum_pair hfab_ne]
        rw [hSumEq] at hd2_zero
        exact CharTwo.add_eq_zero.mp hd2_zero
      have hRel := hDualConn f₁ hf₁ f₂ hf₂
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab _ ih =>
        obtain ⟨ha, hb, hcard2⟩ := hab
        exact (hStep a b ha hb hcard2).trans (ih hb)

    have hInjD2 : Function.Injective d2 := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨e₀, he₀B⟩ := hBdryNe
      obtain ⟨f₀, _, hf₀_eval⟩ := hBdryUnique e₀ he₀B
      have hc0_all : ∀ e : ↥E_set, e.1 ∉ B → d2 c e = 0 := fun e _ => by rw [hc]; rfl
      have hf₀_zero : c f₀ = 0 := by
        rw [← hf₀_eval c, hc]
        rfl
      ext f
      have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf₀_tris : f₀.1 ∈ tris := List.mem_toFinset.mp f₀.2
      exact (hConstD2 c hc0_all f.1 hf_tris f₀.1 hf₀_tris).trans hf₀_zero

    have hRangeD2_rank : Module.finrank (ZMod 2) ↥(LinearMap.range d2) = tris.length := by
      rw [LinearMap.finrank_range_of_inj hInjD2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hF_card]

    have hRangeD2_le_KerD1 : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      change (∑ e : ↥E_set, if v.1 ∈ e.1 then (∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hPush : (∑ e : ↥E_set, if v.1 ∈ e.1 then (∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0) else 0) =
          ∑ e : ↥E_set, ∑ f : ↥F_set, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hve : v.1 ∈ e.1 <;> simp [hve]
      rw [hPush, Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hvf : v.1 ∈ f.1
      · have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
        have hEraseCard : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hCard3 f.1 hf_tris]
        obtain ⟨a, b, hab, hEraseEq⟩ := Finset.card_eq_two.mp hEraseCard
        have ha_mem : a ∈ f.1.erase v.1 := by rw [hEraseEq]; simp
        have hb_mem : b ∈ f.1.erase v.1 := by rw [hEraseEq]; simp
        obtain ⟨hav, haf⟩ := Finset.mem_erase.mp ha_mem
        obtain ⟨hbv, hbf⟩ := Finset.mem_erase.mp hb_mem
        let e₁_val : Finset (Fin N) := {v.1, a}
        let e₂_val : Finset (Fin N) := {v.1, b}
        have he₁_sub : e₁_val ⊆ f.1 := by
          intro x hx; simp only [e₁_val, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₂_sub : e₂_val ⊆ f.1 := by
          intro x hx; simp only [e₂_val, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₁E : e₁_val ∈ E_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hav.symm, f.1, hf_tris, he₁_sub⟩
        have he₂E : e₂_val ∈ E_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hbv.symm, f.1, hf_tris, he₂_sub⟩
        let e₁ : ↥E_set := ⟨e₁_val, he₁E⟩
        let e₂ : ↥E_set := ⟨e₂_val, he₂E⟩
        have he12_ne : e₁ ≠ e₂ := by
          intro hEq
          have hval : e₁_val = e₂_val := congrArg Subtype.val hEq
          have ha_in : a ∈ e₂_val := by
            have : a ∈ e₁_val := by simp [e₁_val]
            rwa [hval] at this
          simp only [e₂_val, Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with rfl | rfl
          · exact hav rfl
          · exact hab rfl
        have hIff : ∀ e : ↥E_set, (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) ↔ e = e₁ ∨ e = e₂ := by
          intro e
          constructor
          · rintro ⟨hve, hef⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have hEr1 : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card2]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hEr1
            have hw_in : w ∈ f.1.erase v.1 := by
              have : w ∈ e.1.erase v.1 := by rw [hw_eq]; simp
              exact Finset.erase_subset_erase v.1 hef this
            rw [hEraseEq, Finset.mem_insert, Finset.mem_singleton] at hw_in
            have he_eq : e.1 = {v.1, w} := by
              rw [← Finset.insert_erase hve, hw_eq]
            rcases hw_in with rfl | rfl
            · exact Or.inl (Subtype.ext he_eq)
            · exact Or.inr (Subtype.ext he_eq)
          · rintro (rfl | rfl)
            · exact ⟨by simp [e₁, e₁_val], he₁_sub⟩
            · exact ⟨by simp [e₂, e₂_val], he₂_sub⟩
        have h1 : (∑ e : ↥E_set, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0) =
            ∑ e ∈ (Finset.univ : Finset ↥E_set).filter (fun e => e = e₁ ∨ e = e₂), c f := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIff e]
        have h2 : (Finset.univ : Finset ↥E_set).filter (fun e => e = e₁ ∨ e = e₂) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
        rw [h1, h2, Finset.sum_pair he12_ne, CharTwo.add_self_eq_zero]
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun ⟨hve, hef⟩ => hvf (hef hve)
        simp only [hnot, ↓reduceIte]

    have hRangeD1_le_KerAug : LinearMap.range d1 ≤ LinearMap.ker aug := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ v : ↥V_set, ∑ e : ↥E_set, if v.1 ∈ e.1 then z e else 0) = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      obtain ⟨_, he_card2, f, hf, hef⟩ := Finset.mem_filter.mp e.2
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card2
      have haV : a ∈ V_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hef (by rw [he_eq]; simp)⟩
      have hbV : b ∈ V_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hef (by rw [he_eq]; simp)⟩
      let va : ↥V_set := ⟨a, haV⟩
      let vb : ↥V_set := ⟨b, hbV⟩
      have hvab : va ≠ vb := fun h => hab (congrArg Subtype.val h)
      have hIff : ∀ v : ↥V_set, v.1 ∈ e.1 ↔ v = va ∨ v = vb := by
        intro v
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.imp Subtype.ext Subtype.ext,
          fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
      have h1 : (∑ v : ↥V_set, if v.1 ∈ e.1 then z e else 0) =
          ∑ v ∈ (Finset.univ : Finset ↥V_set).filter (fun v => v = va ∨ v = vb), z e := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIff v]
      have h2 : (Finset.univ : Finset ↥V_set).filter (fun v => v = va ∨ v = vb) = {va, vb} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [h1, h2, Finset.sum_pair hvab, CharTwo.add_self_eq_zero]

    let indV : ↥V_set → (↥V_set → ZMod 2) := fun u w => if w = u then 1 else 0
    obtain ⟨v₀_val, hv₀_mem⟩ := hConn.1
    let v₀ : ↥V_set := ⟨v₀_val, hv₀_mem⟩

    have hStepRangeD1 : ∀ (a b : Fin N) (ha : a ∈ V_set) (hb : b ∈ V_set),
        (∃ c ∈ tris, a ∈ c ∧ b ∈ c) →
        indV ⟨a, ha⟩ + indV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
      rintro a b ha hb ⟨c, hc, hac, hbc⟩
      by_cases hab : a = b
      · subst hab
        have hZero : indV ⟨a, ha⟩ + indV ⟨a, hb⟩ = 0 := by
          ext w
          simp only [Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]
        rw [hZero]
        exact Submodule.zero_mem _
      · let e_val : Finset (Fin N) := {a, b}
        have he_sub : e_val ⊆ c := by
          intro x hx; simp only [e_val, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have heE : e_val ∈ E_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, c, hc, he_sub⟩
        let e₀ : ↥E_set := ⟨e_val, heE⟩
        refine ⟨fun e => if e = e₀ then 1 else 0, ?_⟩
        ext w
        change (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e = e₀ then (1 : ZMod 2) else 0) else 0) =
          (if w = ⟨a, ha⟩ then 1 else 0) + (if w = ⟨b, hb⟩ then 1 else 0)
        have hSum : (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e = e₀ then (1 : ZMod 2) else 0) else 0) =
            if w.1 ∈ e_val then 1 else 0 := by
          have hCon : ∀ e : ↥E_set,
              (if w.1 ∈ e.1 then (if e = e₀ then (1 : ZMod 2) else 0) else 0) =
              if e = e₀ then (if w.1 ∈ e.1 then 1 else 0) else 0 := fun e => by
            by_cases h1 : e = e₀ <;> by_cases h2 : w.1 ∈ e.1 <;> simp [h1, h2]
          rw [Finset.sum_congr rfl fun e _ => hCon e, Finset.sum_ite_eq']
          simp [e₀]
        rw [hSum]
        by_cases hwa : w = ⟨a, ha⟩
        · subst hwa
          have hne : (⟨a, ha⟩ : ↥V_set) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
          simp [e_val, hne]
        · by_cases hwb : w = ⟨b, hb⟩
          · subst hwb
            simp [e_val, hwa]
          · have hnot : w.1 ∉ e_val := by
              simp only [e_val, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hwa (Subtype.ext h), fun h => hwb (Subtype.ext h)⟩
            simp [hnot, hwa, hwb]

    have hWalkRangeD1 : ∀ u : ↥V_set, indV u + indV v₀ ∈ LinearMap.range d1 := by
      intro u
      have hRel := hConn.2 u.1 u.2 v₀.1 v₀.2
      have hGen : ∀ x : Fin N, Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) x v₀.1 →
          ∀ hx : x ∈ V_set, indV ⟨x, hx⟩ + indV v₀ ∈ LinearMap.range d1 := by
        intro x hxRel
        induction hxRel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hx
          have hEq : (⟨v₀.1, hx⟩ : ↥V_set) = v₀ := rfl
          rw [hEq]
          have hZero : indV v₀ + indV v₀ = 0 := by
            ext w; simp only [Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]
          rw [hZero]
          exact Submodule.zero_mem _
        | @head a b hab _ ih =>
          intro ha
          obtain ⟨c, hc, hac, hbc⟩ := hab
          have hb : b ∈ V_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hbc⟩
          have h1 := hStepRangeD1 a b ha hb ⟨c, hc, hac, hbc⟩
          have h2 := ih hb
          have hAdd := Submodule.add_mem _ h1 h2
          have hEqSum : (indV ⟨a, ha⟩ + indV ⟨b, hb⟩) + (indV ⟨b, hb⟩ + indV v₀) =
              indV ⟨a, ha⟩ + indV v₀ := by
            ext w
            simp only [Pi.add_apply]
            have hmid : indV ⟨b, hb⟩ w + indV ⟨b, hb⟩ w = 0 := CharTwo.add_self_eq_zero _
            calc (indV ⟨a, ha⟩ w + indV ⟨b, hb⟩ w) + (indV ⟨b, hb⟩ w + indV v₀ w)
                = indV ⟨a, ha⟩ w + (indV ⟨b, hb⟩ w + indV ⟨b, hb⟩ w) + indV v₀ w := by ring
              _ = indV ⟨a, ha⟩ w + indV v₀ w := by rw [hmid, add_zero]
          rwa [hEqSum] at hAdd
      exact hGen u.1 hRel u.2

    have hRangeD1_eq_KerAug : LinearMap.range d1 = LinearMap.ker aug := by
      refine le_antisymm hRangeD1_le_KerAug ?_
      intro g hg
      rw [LinearMap.mem_ker] at hg
      have hg_sum : ∑ u : ↥V_set, g u = 0 := hg
      have hMem : (∑ u : ↥V_set, g u • (indV u + indV v₀)) ∈ LinearMap.range d1 :=
        Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (g u) (hWalkRangeD1 u)
      have hEqG : (∑ u : ↥V_set, g u • (indV u + indV v₀)) = g := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, indV]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hg_sum, zero_mul, add_zero]
        have hCon : ∀ u : ↥V_set, g u * (if w = u then 1 else 0) = if u = w then g u else 0 := by
          intro u
          by_cases hwu : w = u
          · subst hwu; simp
          · have huw : u ≠ w := Ne.symm hwu
            simp [hwu, huw]
        rw [Finset.sum_congr rfl fun u _ => hCon u, Finset.sum_ite_eq']
        simp
      rwa [hEqG] at hMem

    have hAug_ne_zero : aug ≠ 0 := by
      intro h0
      have h1 : aug (indV v₀) = 0 := by rw [h0]; rfl
      change (∑ w : ↥V_set, if w = v₀ then (1 : ZMod 2) else 0) = 0 at h1
      rw [Finset.sum_ite_eq'] at h1
      simp at h1

    have hRangeD1_rank :
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) + 1 = (surf2Verts N tris).card := by
      rw [hRangeD1_eq_KerAug]
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAug_ne_zero
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
      exact h

    have hD1_rn : Module.finrank (ZMod 2) ↥(LinearMap.range d1) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) = (surf2Edges N tris).card := by
      have h := LinearMap.finrank_range_add_finrank_ker d1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
      exact h

    have hLeKerD1 : tris.length ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      have hMono := Submodule.finrank_mono hRangeD2_le_KerD1
      omega

    have hChiLe1 : ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
        (tris.length : ℤ) ≤ 1 := by
      omega

    refine ⟨hChiLe1, ?_⟩
    intro hChi1 hBdryLkDeg u₀ hu₀B v₀_pt hv₀B
    have hRankEq : Module.finrank (ZMod 2) ↥(LinearMap.range d2) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      omega
    have hExact : LinearMap.range d2 = LinearMap.ker d1 :=
      Submodule.eq_of_le_of_finrank_eq hRangeD2_le_KerD1 hRankEq

    have hBdryDeg2 : ∀ w : Fin N, (∃ e ∈ B, w ∈ e) → (B.filter (fun e => w ∈ e)).card = 2 := by
      intro w hwB
      obtain ⟨e_w, he_wB, hw_ew⟩ := hwB
      obtain ⟨_, _, f_w, hf_w, hef_w⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he_wB).1
      have hwV : w ∈ V_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_w, hf_w, hef_w hw_ew⟩
      let lkEdges := (tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let L₁ := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hL₁_card : L₁.card = 2 := hBdryLkDeg w hwV ⟨e_w, he_wB, hw_ew⟩
      have hImgEq : B.filter (fun e => w ∈ e) = L₁.image (fun u => ({w, u} : Finset (Fin N))) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨heB, hwe⟩
          obtain ⟨heE, hmult1⟩ := Finset.mem_filter.mp heB
          obtain ⟨_, he_card2, f₀, hf₀, hef₀⟩ := Finset.mem_filter.mp heE
          have hEr1 : (e.erase w).card = 1 := by
            rw [Finset.card_erase_of_mem hwe, he_card2]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hEr1
          have hu_mem_er : u ∈ e.erase w := by rw [hu_eq]; simp
          obtain ⟨huw, hue⟩ := Finset.mem_erase.mp hu_mem_er
          have he_pair : e = {w, u} := by rw [← Finset.insert_erase hwe, hu_eq]
          have hu_lkV : u ∈ lkVerts := by
            simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨f₀ \ {w}, ⟨f₀, ⟨hf₀, hef₀ hwe⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hef₀ hue, Finset.notMem_singleton.mpr huw⟩⟩
          have hu_deg1 : (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
            dsimp only [lkEdges]
            rw [hLkDegEqMult tris w u huw, ← he_pair]
            exact hmult1
          exact ⟨u, Finset.mem_filter.mpr ⟨hu_lkV, hu_deg1⟩, he_pair.symm⟩
        · rintro ⟨u, huL₁, rfl⟩
          obtain ⟨hu_lkV, hu_deg1⟩ := Finset.mem_filter.mp huL₁
          simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_map, List.mem_filter, decide_eq_true_eq] at hu_lkV
          obtain ⟨_, ⟨f₀, ⟨hf₀, hwf₀⟩, rfl⟩, huf₀_sdiff⟩ := hu_lkV
          obtain ⟨huf₀, huw_sing⟩ := Finset.mem_sdiff.mp huf₀_sdiff
          have huw : u ≠ w := Finset.notMem_singleton.mp huw_sing
          have hsub_f₀ : ({w, u} : Finset (Fin N)) ⊆ f₀ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have heE : ({w, u} : Finset (Fin N)) ∈ E_set :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw.symm, f₀, hf₀, hsub_f₀⟩
          dsimp only [lkEdges] at hu_deg1
          rw [hLkDegEqMult tris w u huw] at hu_deg1
          exact ⟨Finset.mem_filter.mpr ⟨heE, hu_deg1⟩, by simp⟩
      have hInjOn : Set.InjOn (fun u : Fin N => ({w, u} : Finset (Fin N))) (L₁ : Set (Fin N)) := by
        intro u₁ hu₁ u₂ _ hEq
        dsimp only at hEq
        have hu₁_lkV := (Finset.mem_filter.mp hu₁).1
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq] at hu₁_lkV
        obtain ⟨_, ⟨_, _, rfl⟩, hu₁_sdiff⟩ := hu₁_lkV
        have hu₁w : u₁ ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu₁_sdiff).2
        have hu₁_in : u₁ ∈ ({w, u₂} : Finset (Fin N)) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in
        rcases hu₁_in with rfl | rfl
        · exact (hu₁w rfl).elim
        · rfl
      rw [hImgEq, Finset.card_image_of_injOn hInjOn, hL₁_card]

    let R_B : Fin N → Fin N → Prop := fun a b => ∃ e ∈ B, a ∈ e ∧ b ∈ e
    let V_0 : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun w => Relation.ReflTransGen R_B u₀ w) (Classical.decPred _) Finset.univ
    let B_0 : Finset (Finset (Fin N)) := B.filter (fun e => e ⊆ V_0)

    have hEdgeV0 : ∀ e ∈ B, ∀ w ∈ e, w ∈ V_0 → e ⊆ V_0 := by
      intro e heB w hwe hwV0 y hye
      have hwRel : Relation.ReflTransGen R_B u₀ w :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hwV0 |>.2
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hwRel ⟨e, heB, hwe, hye⟩⟩

    have hV0_inB : ∀ w ∈ V_0, ∃ e ∈ B, w ∈ e := by
      intro w hwV0
      have hwRel : Relation.ReflTransGen R_B u₀ w :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hwV0 |>.2
      cases hwRel with
      | refl => exact hu₀B
      | tail _ hstep =>
        obtain ⟨e, heB, _, hwe⟩ := hstep
        exact ⟨e, heB, hwe⟩

    let z₀ : ↥E_set → ZMod 2 := fun e => if e.1 ∈ B_0 then 1 else 0
    have hz₀_ker : z₀ ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker]
      ext w
      change (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e.1 ∈ B_0 then (1 : ZMod 2) else 0) else 0) = 0
      let S_w : Finset (Finset (Fin N)) := B_0.filter (fun e => w.1 ∈ e)
      have hSw_sub : S_w ⊆ E_set := by
        intro e he
        dsimp only [S_w, B_0, B, E_set] at he ⊢
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
      have hSumEq : (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e.1 ∈ B_0 then (1 : ZMod 2) else 0) else 0) =
          ((Finset.univ.filter (fun e : ↥E_set => e.1 ∈ S_w)).card : ZMod 2) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [S_w, Finset.mem_filter]
        by_cases h1 : w.1 ∈ e.1 <;> by_cases h2 : e.1 ∈ B_0 <;> simp [h1, h2]
      have hCardSub : (Finset.univ.filter (fun e : ↥E_set => e.1 ∈ S_w)).card = S_w.card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        congr 1
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e', he', hval⟩ => hval ▸ he', fun he => ⟨⟨e, hSw_sub he⟩, he, rfl⟩⟩
      rw [hSumEq, hCardSub]
      by_cases hw0 : w.1 ∈ V_0
      · have hSw_eq : S_w = B.filter (fun e => w.1 ∈ e) := by
          ext e
          simp only [S_w, B_0, Finset.mem_filter]
          exact ⟨fun ⟨⟨heB, _⟩, hwe⟩ => ⟨heB, hwe⟩,
            fun ⟨heB, hwe⟩ => ⟨⟨heB, hEdgeV0 e heB w.1 hwe hw0⟩, hwe⟩⟩
        rw [hSw_eq, hBdryDeg2 w.1 (hV0_inB w.1 hw0)]
        decide
      · have hSw_empty : S_w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          dsimp only [S_w, B_0] at he
          simp only [Finset.mem_filter] at he
          exact hw0 (he.1.2 he.2)
        rw [hSw_empty, Finset.card_empty]
        rfl

    rw [← hExact] at hz₀_ker
    obtain ⟨c, hc_eq⟩ := hz₀_ker
    have hc0_int : ∀ e : ↥E_set, e.1 ∉ B → d2 c e = 0 := by
      intro e he_notB
      rw [hc_eq]
      have he_notB0 : e.1 ∉ B_0 := fun h => he_notB (Finset.mem_filter.mp h).1
      simp [z₀, he_notB0]

    obtain ⟨e_u, he_uB, hu₀_eu⟩ := hu₀B
    obtain ⟨e_v, he_vB, hv₀_ev⟩ := hv₀B
    have hu₀_V0 : u₀ ∈ V_0 :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have he_u_B0 : e_u ∈ B_0 :=
      Finset.mem_filter.mpr ⟨he_uB, hEdgeV0 e_u he_uB u₀ hu₀_eu hu₀_V0⟩
    obtain ⟨f_u, _, hf_u_eval⟩ := hBdryUnique e_u he_uB
    obtain ⟨f_v, _, hf_v_eval⟩ := hBdryUnique e_v he_vB
    have hcf_u : c f_u = 1 := by
      rw [← hf_u_eval c, hc_eq]
      simp [z₀, he_u_B0]
    have hcf_v : c f_v = 1 := by
      have hf_v_tris : f_v.1 ∈ tris := List.mem_toFinset.mp f_v.2
      have hf_u_tris : f_u.1 ∈ tris := List.mem_toFinset.mp f_u.2
      exact (hConstD2 c hc0_int f_v.1 hf_v_tris f_u.1 hf_u_tris).trans hcf_u
    have hz_ev : z₀ ⟨e_v, (Finset.mem_filter.mp he_vB).1⟩ = 1 := by
      rw [← hc_eq, hf_v_eval c, hcf_v]
    have he_v_B0 : e_v ∈ B_0 := by
      by_contra hnot
      simp [z₀, hnot] at hz_ev
    have hv₀_V0 : v₀_pt ∈ V_0 := (Finset.mem_filter.mp he_v_B0).2 hv₀_ev
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv₀_V0).2

  
  intro hRelabel K_sd X₀_sd σ_sd hFC1 hNoSub hEdgeFull hSurf2Side hTetSign
    hBdryEdgeIff hBdryVertIff hSurfLink M_split x hx

  obtain ⟨_hTetsNe, _hTetsNodup, hTetCard4, _hVertInTet, hFaceMult, _hOriCoh, hVertLinks⟩ := hFC1
  obtain ⟨hSurfVerts, hSurfEdgeMult, hSurfVertLk⟩ := hSurfLink
  let N : ℕ := K_sd.n
  let trisS : List (Finset (Fin N)) := fc1SurfTris K_sd X₀_sd
  let L_full : List (Finset (Fin N)) := fc1s1LkTris K_sd x
  let P_sign : ℤ → Finset (Fin N) → Bool :=
    fun ε s => decide (∀ u ∈ s \ X₀_sd, σ_sd u = ε)
  let L_half : ℤ → List (Finset (Fin N)) :=
    fun ε => L_full.filter (P_sign ε)
  let A_x : List (Finset (Fin N)) :=
    (trisS.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
  let V_Ax : Finset (Fin N) := Finset.univ.filter (fun u => ∃ e ∈ A_x, u ∈ e)

  have hTrisS_nodup : trisS.Nodup := (Finset.nodup_toList _).filter _
  have hTrisS_iff : ∀ f : Finset (Fin N),
      f ∈ trisS ↔ (f ⊆ X₀_sd ∧ f.card = 3 ∧ ∃ t ∈ K_sd.tets, f ⊆ zhTetFinset t) := by
    intro f
    simp only [trisS, fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
      decide_eq_true_eq]
    tauto

  have hLfull_mem : ∀ s ∈ L_full,
      s.card = 3 ∧ x ∉ s ∧ ∃ t ∈ K_sd.tets, x ∈ zhTetFinset t ∧ s = zhTetFinset t \ {x} := by
    intro s hs
    simp only [L_full, fc1s1LkTris, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs
    obtain ⟨t, ⟨ht, hxt⟩, rfl⟩ := hs
    have hcard : (zhTetFinset t \ {x}).card = 3 := by
      have her : zhTetFinset t \ {x} = (zhTetFinset t).erase x := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [her, Finset.card_erase_of_mem hxt, hTetCard4 t ht]
    exact ⟨hcard, by simp, t, ht, hxt, rfl⟩

  have hLkMult3D : ∀ d : Finset (Fin N), x ∉ d →
      (L_full.filter (fun s => decide (d ⊆ s))).length =
        (K_sd.tets.filter (fun t => decide (insert x d ⊆ zhTetFinset t))).length := by
    intro d hxd
    dsimp only [L_full, fc1s1LkTris]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro t _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
      Finset.insert_subset_iff]
    constructor
    · rintro ⟨hd_sub, hxt⟩
      exact ⟨hxt, hd_sub.trans Finset.sdiff_subset⟩
    · rintro ⟨hxt, hd_sub⟩
      refine ⟨fun u hud => Finset.mem_sdiff.mpr ⟨hd_sub hud, ?_⟩, hxt⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact hxd hud

  have hLfull_unif :
      L_full.Nodup ∧
      (∀ e ∈ surf2Edges N L_full,
        (L_full.filter (fun s => decide (e ⊆ s))).length = 1 ∨
        (L_full.filter (fun s => decide (e ⊆ s))).length = 2) ∧
      IsSimpleGraphConn (surf2Verts N L_full) L_full ∧
      (∀ e : Finset (Fin N),
        e ∈ surf2BdryEdges N L_full ↔ (e.card = 2 ∧ x ∉ e ∧ K_sd.isBdryFace (insert x e))) ∧
      (∀ y ∈ surf2Verts N L_full,
        let lkEdges := (L_full.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N L_full, y ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N L_full, y ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    by_cases hbx : ∃ f : Finset (Fin N), K_sd.isBdryFace f ∧ x ∈ f
    · obtain ⟨hDisk, hBdryIff, _⟩ := (hVertLinks x).2 hbx
      exact ⟨hDisk.2.1, hDisk.2.2.2.1, hDisk.2.2.2.2.2.1, hBdryIff, hDisk.2.2.2.2.1⟩
    · have hnbx : ∀ f : Finset (Fin N), K_sd.isBdryFace f → x ∉ f :=
        fun f hf hxf => hbx ⟨f, hf, hxf⟩
      obtain ⟨hClosed, hConn, _⟩ := (hVertLinks x).1 hnbx
      have hBdryEmpty : ∀ e : Finset (Fin N), e ∉ surf2BdryEdges N L_full := by
        intro e heB
        obtain ⟨heE, hlen1⟩ := Finset.mem_filter.mp heB
        have hlen2 : (L_full.filter (fun s => decide (e ⊆ s))).length = 2 := hClosed.2.2.2.1 e heE
        omega
      refine ⟨hClosed.2.1, fun e he => Or.inr (hClosed.2.2.2.1 e he), hConn, ?_, ?_⟩
      · intro e
        constructor
        · intro heB
          exact (hBdryEmpty e heB).elim
        · rintro ⟨_, _, hbf⟩
          exact (hnbx (insert x e) hbf (Finset.mem_insert_self x e)).elim
      · intro y hy
        obtain ⟨hCy, hDeg2y⟩ := hClosed.2.2.2.2 y hy
        refine ⟨hCy, ?_, fun _ => hDeg2y⟩
        rintro ⟨e, heB, _⟩
        exact (hBdryEmpty e heB).elim

  obtain ⟨hLfull_nodup, hLfull_mult, hLfull_conn, hLfull_bdry_iff, hLfull_vlk⟩ := hLfull_unif

  have hSdiffX : ∀ s : Finset (Fin N), (s \ {x}) \ X₀_sd = s \ X₀_sd := by
    intro s
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hus, _⟩, huX⟩ => ⟨hus, huX⟩,
      fun ⟨hus, huX⟩ => ⟨⟨hus, fun hEq => huX (hEq ▸ hx)⟩, huX⟩⟩

  have hSignDich : ∀ s ∈ L_full,
      (s \ X₀_sd).Nonempty ∧
      ((∀ u ∈ s \ X₀_sd, σ_sd u = -1) ∨ (∀ u ∈ s \ X₀_sd, σ_sd u = 1)) ∧
      ¬ ((∀ u ∈ s \ X₀_sd, σ_sd u = -1) ∧ (∀ u ∈ s \ X₀_sd, σ_sd u = 1)) ∧
      P_sign 1 s = !(P_sign (-1) s) := by
    intro s hs
    obtain ⟨_, _, t, ht, hxt, rfl⟩ := hLfull_mem s hs
    rw [hSdiffX (zhTetFinset t)]
    have hNotSub : ¬ (zhTetFinset t ⊆ X₀_sd) := hNoSub t ht
    obtain ⟨u₀, hu₀_t, hu₀_notX⟩ := Finset.not_subset.mp hNotSub
    have hu₀_sdiff : u₀ ∈ zhTetFinset t \ X₀_sd := Finset.mem_sdiff.mpr ⟨hu₀_t, hu₀_notX⟩
    have hNe_inter : (zhTetFinset t ∩ X₀_sd).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
    have hOr := hTetSign t ht hNe_inter
    have hNotBoth : ¬ ((∀ u ∈ zhTetFinset t \ X₀_sd, σ_sd u = -1) ∧
        (∀ u ∈ zhTetFinset t \ X₀_sd, σ_sd u = 1)) := by
      rintro ⟨hneg, hpos⟩
      have h1 := hneg u₀ hu₀_sdiff
      have h2 := hpos u₀ hu₀_sdiff
      omega
    have hBool : P_sign 1 (zhTetFinset t \ {x}) = !(P_sign (-1) (zhTetFinset t \ {x})) := by
      dsimp only [P_sign]
      rw [hSdiffX (zhTetFinset t), Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨fun hp hn => hNotBoth ⟨hn, hp⟩, fun hn => hOr.resolve_left hn⟩
    exact ⟨⟨u₀, hu₀_sdiff⟩, hOr, hNotBoth, hBool⟩

  have hHalfLenSum : (L_half (-1)).length + (L_half 1).length = L_full.length :=
    hCompFilterLen L_full (P_sign (-1)) (P_sign 1) (fun s hs => (hSignDich s hs).2.2.2)

  have hHalfMultSum : ∀ e : Finset (Fin N),
      ((L_half (-1)).filter (fun s => decide (e ⊆ s))).length +
      ((L_half 1).filter (fun s => decide (e ⊆ s))).length =
      (L_full.filter (fun s => decide (e ⊆ s))).length := by
    intro e
    dsimp only [L_half]
    rw [List.filter_comm _ (P_sign (-1)), List.filter_comm _ (P_sign 1)]
    exact hCompFilterLen (L_full.filter (fun s => decide (e ⊆ s))) (P_sign (-1)) (P_sign 1)
      (fun s hs => (hSignDich s (List.mem_of_mem_filter hs)).2.2.2)

  have hMemAx : ∀ e : Finset (Fin N), e ∈ A_x ↔ (x ∉ e ∧ insert x e ∈ trisS) := by
    intro e
    simp only [A_x, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨f, ⟨hf, hxf⟩, rfl⟩
      refine ⟨by simp, ?_⟩
      have hIns : insert x (f \ {x}) = f := by
        ext u; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun hux => hux ▸ hxf) And.left,
          fun huf => if hux : u = x then Or.inl hux else Or.inr ⟨huf, hux⟩⟩
      rwa [hIns]
    · rintro ⟨hxe, hIns⟩
      refine ⟨insert x e, ⟨hIns, Finset.mem_insert_self x e⟩, ?_⟩
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hux⟩ => h.resolve_left hux, fun hue => ⟨Or.inr hue, fun hux => hxe (hux ▸ hue)⟩⟩

  have hAx_props : ∀ e ∈ A_x, e.card = 2 ∧ x ∉ e ∧ e ⊆ X₀_sd := by
    intro e he
    obtain ⟨hxe, hIns⟩ := (hMemAx e).mp he
    obtain ⟨hSub, hCard3, _⟩ := (hTrisS_iff (insert x e)).mp hIns
    rw [Finset.card_insert_of_notMem hxe] at hCard3
    exact ⟨by omega, hxe, (Finset.subset_insert x e).trans hSub⟩

  have hAx_nodup : A_x.Nodup := by
    refine List.Nodup.map_on ?_ (hTrisS_nodup.filter _)
    intro f₁ hf₁ f₂ hf₂ hEq
    have hxf₁ : x ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hxf₂ : x ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    calc f₁ = insert x (f₁ \ {x}) := by ext u; simp; exact ⟨fun h => if hux : u = x then Or.inl hux else Or.inr ⟨h, hux⟩, fun h => h.elim (· ▸ hxf₁) And.left⟩
      _ = insert x (f₂ \ {x}) := by rw [hEq]
      _ = f₂ := by ext u; simp; exact ⟨fun h => h.elim (· ▸ hxf₂) And.left, fun h => if hux : u = x then Or.inl hux else Or.inr ⟨h, hux⟩⟩

  have hAx_nonempty : A_x ≠ [] := by
    have hx_verts : x ∈ surf2Verts N trisS := by rwa [hSurfVerts]
    obtain ⟨_, f₀, hf₀, hxf₀⟩ := Finset.mem_filter.mp hx_verts
    intro hNil
    have hMem : f₀ \ {x} ∈ A_x :=
      List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀, decide_eq_true hxf₀⟩, rfl⟩
    rw [hNil] at hMem
    exact List.not_mem_nil hMem

  have hAx_in_bdry : ∀ e ∈ A_x,
      ((L_half (-1)).filter (fun s => decide (e ⊆ s))).length = 1 ∧
      ((L_half 1).filter (fun s => decide (e ⊆ s))).length = 1 ∧
      e ∈ surf2BdryEdges N (L_half (-1)) ∧
      e ∈ surf2BdryEdges N (L_half 1) := by
    intro e he
    obtain ⟨he_card2, hxe, _⟩ := hAx_props e he
    have hf_mem : insert x e ∈ trisS := ((hMemAx e).mp he).2
    obtain ⟨_, hf_card3, hf_tet⟩ := (hTrisS_iff (insert x e)).mp hf_mem
    obtain ⟨hNotBdry, ⟨t_neg, ht_neg, hf_tneg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_tpos, hσ_pos⟩⟩ :=
      hSurf2Side (insert x e) hf_mem
    have hTetMult2 : (K_sd.tets.filter (fun t => decide (insert x e ⊆ zhTetFinset t))).length = 2 := by
      rcases hFaceMult (insert x e) hf_card3 hf_tet with h1 | h2
      · exfalso; exact hNotBdry ⟨hf_card3, h1⟩
      · exact h2
    have hFullMult2 : (L_full.filter (fun s => decide (e ⊆ s))).length = 2 := by
      rw [hLkMult3D e hxe, hTetMult2]
    let s_neg := zhTetFinset t_neg \ {x}
    have hs_neg_L : s_neg ∈ L_half (-1) := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩
      · exact List.mem_map.mpr ⟨t_neg, List.mem_filter.mpr
          ⟨ht_neg, decide_eq_true (hf_tneg (Finset.mem_insert_self x e))⟩, rfl⟩
      · rw [hSdiffX (zhTetFinset t_neg)]
        exact hσ_neg
    have he_sneg : e ⊆ s_neg := fun u hue =>
      Finset.mem_sdiff.mpr ⟨hf_tneg (Finset.mem_insert_of_mem hue),
        Finset.notMem_singleton.mpr (fun hux => hxe (hux ▸ hue))⟩
    let s_pos := zhTetFinset t_pos \ {x}
    have hs_pos_L : s_pos ∈ L_half 1 := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩
      · exact List.mem_map.mpr ⟨t_pos, List.mem_filter.mpr
          ⟨ht_pos, decide_eq_true (hf_tpos (Finset.mem_insert_self x e))⟩, rfl⟩
      · rw [hSdiffX (zhTetFinset t_pos)]
        exact hσ_pos
    have he_spos : e ⊆ s_pos := fun u hue =>
      Finset.mem_sdiff.mpr ⟨hf_tpos (Finset.mem_insert_of_mem hue),
        Finset.notMem_singleton.mpr (fun hux => hxe (hux ▸ hue))⟩
    have hPos1 : 1 ≤ ((L_half (-1)).filter (fun s => decide (e ⊆ s))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_neg_L, decide_eq_true he_sneg⟩)
    have hPos2 : 1 ≤ ((L_half 1).filter (fun s => decide (e ⊆ s))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_pos_L, decide_eq_true he_spos⟩)
    have hSum := hHalfMultSum e
    have hm1 : ((L_half (-1)).filter (fun s => decide (e ⊆ s))).length = 1 := by omega
    have hp1 : ((L_half 1).filter (fun s => decide (e ⊆ s))).length = 1 := by omega
    have heE_m : e ∈ surf2Edges N (L_half (-1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s_neg, hs_neg_L, he_sneg⟩
    have heE_p : e ∈ surf2Edges N (L_half 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s_pos, hs_pos_L, he_spos⟩
    exact ⟨hm1, hp1, Finset.mem_filter.mpr ⟨heE_m, hm1⟩, Finset.mem_filter.mpr ⟨heE_p, hp1⟩⟩

  have hNonAx_mult : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      ∀ e ∈ surf2Edges N (L_half ε), e ∉ A_x →
        ((L_half (-ε)).filter (fun s => decide (e ⊆ s))).length = 0 ∧
        ((L_half ε).filter (fun s => decide (e ⊆ s))).length =
          (L_full.filter (fun s => decide (e ⊆ s))).length := by
    intro ε hε e heE he_notAx
    obtain ⟨_, he_card2, s₀, hs₀_half, he_s₀⟩ := Finset.mem_filter.mp heE
    have hs₀_full : s₀ ∈ L_full := (List.mem_filter.mp hs₀_half).1
    have hs₀_sign : ∀ u ∈ s₀ \ X₀_sd, σ_sd u = ε := of_decide_eq_true (List.mem_filter.mp hs₀_half).2
    obtain ⟨_, hxs₀, t₀, ht₀, hxt₀, hs₀_eq⟩ := hLfull_mem s₀ hs₀_full
    have hxe : x ∉ e := fun h => hxs₀ (he_s₀ h)
    have hNotSubX : ¬ (e ⊆ X₀_sd) := by
      intro heX
      apply he_notAx
      rw [hMemAx]
      refine ⟨hxe, (hTrisS_iff (insert x e)).mpr ?_⟩
      refine ⟨Finset.insert_subset_iff.mpr ⟨hx, heX⟩, ?_, t₀, ht₀, ?_⟩
      · rw [Finset.card_insert_of_notMem hxe, he_card2]
      · refine Finset.insert_subset_iff.mpr ⟨hxt₀, ?_⟩
        exact he_s₀.trans (hs₀_eq ▸ Finset.sdiff_subset)
    obtain ⟨w, hwe, hw_notX⟩ := Finset.not_subset.mp hNotSubX
    have hσw : σ_sd w = ε := hs₀_sign w (Finset.mem_sdiff.mpr ⟨he_s₀ hwe, hw_notX⟩)
    have hOppEmpty : ((L_half (-ε)).filter (fun s => decide (e ⊆ s))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s' hs'_opp
      rw [decide_eq_true_eq]
      intro he_s'
      have hs'_sign : ∀ u ∈ s' \ X₀_sd, σ_sd u = -ε :=
        of_decide_eq_true (List.mem_filter.mp hs'_opp).2
      have hσw' : σ_sd w = -ε := hs'_sign w (Finset.mem_sdiff.mpr ⟨he_s' hwe, hw_notX⟩)
      rcases hε with rfl | rfl <;> omega
    have hSum := hHalfMultSum e
    refine ⟨hOppEmpty, ?_⟩
    rcases hε with rfl | rfl
    · have hneg1 : (-(-1 : ℤ)) = 1 := by norm_num
      rw [hneg1] at hOppEmpty
      rw [hOppEmpty, add_zero] at hSum
      exact hSum
    · have hneg2 : (-(1 : ℤ)) = -1 := by norm_num
      rw [hneg2] at hOppEmpty
      rw [hOppEmpty, zero_add] at hSum
      exact hSum

  have hEdges_union :
      surf2Edges N (L_half (-1)) ∪ surf2Edges N (L_half 1) = surf2Edges N L_full := by
    ext e
    simp only [Finset.mem_union, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hc, s, hs, hes⟩ | ⟨hc, s, hs, hes⟩)
      · exact ⟨hc, s, (List.mem_filter.mp hs).1, hes⟩
      · exact ⟨hc, s, (List.mem_filter.mp hs).1, hes⟩
    · rintro ⟨hc, s, hs, hes⟩
      rcases (hSignDich s hs).2.1 with hneg | hpos
      · exact Or.inl ⟨hc, s, List.mem_filter.mpr ⟨hs, decide_eq_true hneg⟩, hes⟩
      · exact Or.inr ⟨hc, s, List.mem_filter.mpr ⟨hs, decide_eq_true hpos⟩, hes⟩

  have hEdges_inter :
      surf2Edges N (L_half (-1)) ∩ surf2Edges N (L_half 1) = A_x.toFinset := by
    ext e
    simp only [Finset.mem_inter, List.mem_toFinset]
    constructor
    · rintro ⟨hem, hep⟩
      by_contra hnot
      have h0 := (hNonAx_mult 1 (Or.inr rfl) e hep hnot).1
      have hneg2 : (-(1 : ℤ)) = -1 := by norm_num
      rw [hneg2] at h0
      obtain ⟨_, _, s, hs, hes⟩ := Finset.mem_filter.mp hem
      have hmem_f : s ∈ (L_half (-1)).filter (fun s => decide (e ⊆ s)) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true hes⟩
      have hpos := List.length_pos_of_mem hmem_f
      exact (Nat.ne_of_gt hpos h0).elim
    · intro he
      obtain ⟨_, _, hbm, hbp⟩ := hAx_in_bdry e he
      exact ⟨(Finset.mem_filter.mp hbm).1, (Finset.mem_filter.mp hbp).1⟩

  have hVerts_union :
      surf2Verts N (L_half (-1)) ∪ surf2Verts N (L_half 1) = surf2Verts N L_full := by
    ext y
    simp only [Finset.mem_union, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨s, hs, hys⟩ | ⟨s, hs, hys⟩)
      · exact ⟨s, (List.mem_filter.mp hs).1, hys⟩
      · exact ⟨s, (List.mem_filter.mp hs).1, hys⟩
    · rintro ⟨s, hs, hys⟩
      rcases (hSignDich s hs).2.1 with hneg | hpos
      · exact Or.inl ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true hneg⟩, hys⟩
      · exact Or.inr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true hpos⟩, hys⟩

  have hVertFullX0 : surf2Verts N L_full ∩ X₀_sd = V_Ax := by
    ext y
    simp only [Finset.mem_inter, surf2Verts, V_Ax, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, hs, hys⟩, hyX⟩
      obtain ⟨_, hxs, t, ht, hxt, hs_eq⟩ := hLfull_mem s hs
      have hyx : y ≠ x := fun h => hxs (h ▸ hys)
      have hxy_sub : ({x, y} : Finset (Fin N)) ⊆ zhTetFinset t :=
        Finset.insert_subset_iff.mpr ⟨hxt, Finset.singleton_subset_iff.mpr ((hs_eq ▸ hys : y ∈ zhTetFinset t \ {x}) |> Finset.mem_sdiff.mp |>.1)⟩
      have hxy_E : ({x, y} : Finset (Fin N)) ∈ surf2Edges N trisS :=
        hEdgeFull {x, y} (Finset.card_pair hyx.symm)
          (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyX⟩)
          ⟨t, ht, hxy_sub⟩
      obtain ⟨_, _, f, hf, hxy_f⟩ := Finset.mem_filter.mp hxy_E
      have hxf : x ∈ f := hxy_f (Finset.mem_insert_self x {y})
      have hyf : y ∈ f := hxy_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      exact ⟨f \ {x}, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hxf⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hyf, Finset.notMem_singleton.mpr hyx⟩⟩
    · rintro ⟨e, he, hye⟩
      obtain ⟨_, _, heX⟩ := hAx_props e he
      have heE : e ∈ surf2Edges N (L_half 1) := (Finset.mem_filter.mp (hAx_in_bdry e he).2.2.2).1
      obtain ⟨_, _, s, hs, hes⟩ := Finset.mem_filter.mp heE
      exact ⟨⟨s, (List.mem_filter.mp hs).1, hes hye⟩, heX hye⟩

  have hVerts_inter :
      surf2Verts N (L_half (-1)) ∩ surf2Verts N (L_half 1) = V_Ax := by
    ext y
    constructor
    · intro hy
      obtain ⟨hym, hyp⟩ := Finset.mem_inter.mp hy
      obtain ⟨_, s₁, hs₁, hys₁⟩ := Finset.mem_filter.mp hym
      obtain ⟨_, s₂, hs₂, hys₂⟩ := Finset.mem_filter.mp hyp
      have hy_full : y ∈ surf2Verts N L_full :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₁, (List.mem_filter.mp hs₁).1, hys₁⟩
      have hyX : y ∈ X₀_sd := by
        by_contra hnotX
        have h1 : σ_sd y = -1 :=
          of_decide_eq_true (List.mem_filter.mp hs₁).2 y (Finset.mem_sdiff.mpr ⟨hys₁, hnotX⟩)
        have h2 : σ_sd y = 1 :=
          of_decide_eq_true (List.mem_filter.mp hs₂).2 y (Finset.mem_sdiff.mpr ⟨hys₂, hnotX⟩)
        omega
      rw [← hVertFullX0]
      exact Finset.mem_inter.mpr ⟨hy_full, hyX⟩
    · intro hyAx
      obtain ⟨_, e, he, hye⟩ := Finset.mem_filter.mp hyAx
      obtain ⟨_, _, hbm, hbp⟩ := hAx_in_bdry e he
      obtain ⟨_, _, sm, hsm, hesm⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hbm).1
      obtain ⟨_, _, sp, hsp, hesp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hbp).1
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, sm, hsm, hesm hye⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, sp, hsp, hesp hye⟩⟩

  have hChiSum :
      (((surf2Verts N (L_half (-1))).card : ℤ) - ((surf2Edges N (L_half (-1))).card : ℤ) +
        ((L_half (-1)).length : ℤ)) +
      (((surf2Verts N (L_half 1)).card : ℤ) - ((surf2Edges N (L_half 1)).card : ℤ) +
        ((L_half 1).length : ℤ)) = 2 := by
    have hV_ie := Finset.card_union_add_card_inter
      (surf2Verts N (L_half (-1))) (surf2Verts N (L_half 1))
    rw [hVerts_union, hVerts_inter] at hV_ie
    have hE_ie := Finset.card_union_add_card_inter
      (surf2Edges N (L_half (-1))) (surf2Edges N (L_half 1))
    rw [hEdges_union, hEdges_inter, List.toFinset_card_of_nodup hAx_nodup] at hE_ie
    have hAx_hs : ∑ u ∈ V_Ax, (A_x.filter (fun s => decide (u ∈ s))).length = 2 * A_x.length := by
      rw [hGraphHandshake A_x V_Ax hAx_nodup (fun e he => (hAx_props e he).1)
        (fun e he _ _ b hb _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hb⟩)]
      have hAllSub : A_x.toFinset.filter (fun d => d ⊆ V_Ax) = A_x.toFinset := by
        ext d
        simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]
        intro hd u hud
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, hud⟩
      rw [hAllSub, List.toFinset_card_of_nodup hAx_nodup]
    obtain ⟨_, hAx_bdry_deg, hAx_int_deg⟩ := hSurfVertLk x hx
    by_cases hbx_surf : ∃ e ∈ surf2BdryEdges N trisS, x ∈ e
    · have hbx_3d : ∃ F_b : Finset (Fin N), K_sd.isBdryFace F_b ∧ x ∈ F_b :=
        (hBdryVertIff x hx).mpr hbx_surf
      have hChi_full : ((surf2Verts N L_full).card : ℤ) - ((surf2Edges N L_full).card : ℤ) +
          (L_full.length : ℤ) = 1 := ((hVertLinks x).2 hbx_3d).1.2.2.2.2.2.2.2.2
      obtain ⟨hDeg1_card2, hDeg12⟩ := hAx_bdry_deg hbx_surf
      let degAx : Fin N → ℕ := fun u => (A_x.filter (fun s => decide (u ∈ s))).length
      have hSplitSum := Finset.sum_filter_add_sum_filter_not V_Ax (fun u => degAx u = 1) degAx
      have hS1 : ∑ u ∈ V_Ax.filter (fun u => degAx u = 1), degAx u = 2 := by
        have hEq1 : ∑ u ∈ V_Ax.filter (fun u => degAx u = 1), degAx u =
            ∑ _u ∈ V_Ax.filter (fun u => degAx u = 1), 1 :=
          Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        rw [hEq1, Finset.sum_const, smul_eq_mul, mul_one]
        exact hDeg1_card2
      have hS2 : ∑ u ∈ V_Ax.filter (fun u => ¬ degAx u = 1), degAx u =
          2 * (V_Ax.filter (fun u => ¬ degAx u = 1)).card := by
        have hEq2 : ∑ u ∈ V_Ax.filter (fun u => ¬ degAx u = 1), degAx u =
            ∑ _u ∈ V_Ax.filter (fun u => ¬ degAx u = 1), 2 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨huV, hnot1⟩ := Finset.mem_filter.mp hu
          rcases hDeg12 u huV with h1 | h2
          · exact (hnot1 h1).elim
          · exact h2
        rw [hEq2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hCardPart : (V_Ax.filter (fun u => degAx u = 1)).card +
          (V_Ax.filter (fun u => ¬ degAx u = 1)).card = V_Ax.card := by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.sum_filter_add_sum_filter_not V_Ax (fun u => degAx u = 1) (fun _ => (1 : ℕ))
      rw [hDeg1_card2] at hCardPart
      dsimp only [degAx] at hSplitSum hS1 hS2 hCardPart
      rw [hS1, hS2, hAx_hs] at hSplitSum
      omega
    · have hnbx_3d : ∀ F_b : Finset (Fin N), K_sd.isBdryFace F_b → x ∉ F_b := by
        intro F_b hFb hxFb
        exact hbx_surf ((hBdryVertIff x hx).mp ⟨F_b, hFb, hxFb⟩)
      have hChi_full : ((surf2Verts N L_full).card : ℤ) - ((surf2Edges N L_full).card : ℤ) +
          (L_full.length : ℤ) = 2 := ((hVertLinks x).1 hnbx_3d).2.2
      have hDeg2 := hAx_int_deg hbx_surf
      have hSum2 : ∑ u ∈ V_Ax, (A_x.filter (fun s => decide (u ∈ s))).length = 2 * V_Ax.card := by
        have hEq : ∑ u ∈ V_Ax, (A_x.filter (fun s => decide (u ∈ s))).length = ∑ _u ∈ V_Ax, 2 :=
          Finset.sum_congr rfl fun u hu => hDeg2 u hu
        rw [hEq, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hAx_hs] at hSum2
      omega

  have hHalfLocalAndDual : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      let L_ε := L_half ε
      L_ε ≠ [] ∧
      L_ε.Nodup ∧
      (∀ s ∈ L_ε, s.card = 3) ∧
      (∀ e ∈ surf2Edges N L_ε,
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 1 ∨
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 2) ∧
      (surf2BdryEdges N L_ε).Nonempty ∧
      (∀ y ∈ surf2Verts N L_ε,
        let lkEdges := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N L_ε, y ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N L_ε, y ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      IsSimpleGraphConn (surf2Verts N L_ε) L_ε ∧
      (∀ f₁ ∈ L_ε, ∀ f₂ ∈ L_ε,
        Relation.ReflTransGen (fun a b => a ∈ L_ε ∧ b ∈ L_ε ∧ (a ∩ b).card = 2) f₁ f₂) := by
    intro ε hε
    let L_ε := L_half ε
    obtain ⟨e_ax₀, he_ax₀⟩ := List.exists_mem_of_ne_nil A_x hAx_nonempty
    have he_ax₀_bdry : e_ax₀ ∈ surf2BdryEdges N L_ε := by
      rcases hε with rfl | rfl
      · exact (hAx_in_bdry e_ax₀ he_ax₀).2.2.1
      · exact (hAx_in_bdry e_ax₀ he_ax₀).2.2.2
    have hBdryNe_ε : (surf2BdryEdges N L_ε).Nonempty := ⟨e_ax₀, he_ax₀_bdry⟩
    have hNe_ε : L_ε ≠ [] := by
      obtain ⟨_, _, s₀, hs₀, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he_ax₀_bdry).1
      exact List.ne_nil_of_mem hs₀
    have hNodup_ε : L_ε.Nodup := hLfull_nodup.filter _
    have hCard3_ε : ∀ s ∈ L_ε, s.card = 3 :=
      fun s hs => (hLfull_mem s (List.mem_filter.mp hs).1).1
    have hMult_ε : ∀ e ∈ surf2Edges N L_ε,
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 1 ∨
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 2 := by
      intro e heE
      by_cases heAx : e ∈ A_x
      · left
        rcases hε with rfl | rfl
        · exact (hAx_in_bdry e heAx).1
        · exact (hAx_in_bdry e heAx).2.1
      · rw [(hNonAx_mult ε hε e heE heAx).2]
        have heE_full : e ∈ surf2Edges N L_full := by
          rw [← hEdges_union]
          rcases hε with rfl | rfl
          · exact Finset.mem_union_left _ heE
          · exact Finset.mem_union_right _ heE
        exact hLfull_mult e heE_full

    have hVlk_ε : ∀ y ∈ surf2Verts N L_ε,
        let lkEdges := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N L_ε, y ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N L_ε, y ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro y hy_ε
      obtain ⟨_, s_y0, hs_y0, hys_y0⟩ := Finset.mem_filter.mp hy_ε
      have hy_full : y ∈ surf2Verts N L_full :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_y0, (List.mem_filter.mp hs_y0).1, hys_y0⟩
      have hyx : y ≠ x := fun h =>
        (hLfull_mem s_y0 (List.mem_filter.mp hs_y0).1).2.1 (h ▸ hys_y0)

      by_cases hyX : y ∈ X₀_sd
      · have hyAx : y ∈ V_Ax := by
          rw [← hVertFullX0]
          exact Finset.mem_inter.mpr ⟨hy_full, hyX⟩
        obtain ⟨_, e_y0, he_y0_Ax, hye_y0⟩ := Finset.mem_filter.mp hyAx
        have he_y0_bdry : e_y0 ∈ surf2BdryEdges N L_ε := by
          rcases hε with rfl | rfl
          · exact (hAx_in_bdry e_y0 he_y0_Ax).2.2.1
          · exact (hAx_in_bdry e_y0 he_y0_Ax).2.2.2
        have hExBdry_y : ∃ e ∈ surf2BdryEdges N L_ε, y ∈ e := ⟨e_y0, he_y0_bdry, hye_y0⟩

        let G_full := (L_full.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let V_G := Finset.univ.filter (fun u => ∃ s ∈ G_full, u ∈ s)
        let G_ε := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let V_Gε := Finset.univ.filter (fun u => ∃ s ∈ G_ε, u ∈ s)

        have hSdiffY : ∀ s : Finset (Fin N), (s \ {y}) \ X₀_sd = s \ X₀_sd := by
          intro s; ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun ⟨⟨hus, _⟩, huX⟩ => ⟨hus, huX⟩,
            fun ⟨hus, huX⟩ => ⟨⟨hus, fun hEq => huX (hEq ▸ hyX)⟩, huX⟩⟩

        have hGε_eq_filt : G_ε = G_full.filter (P_sign ε) := by
          dsimp only [G_ε, G_full, L_ε, L_half]
          rw [List.filter_comm _ (P_sign ε), List.filter_map]
          congr 1
          apply List.filter_congr
          intro s _
          simp only [Function.comp_apply, P_sign, hSdiffY s]

        have hGε_nodup : G_ε.Nodup := by
          refine List.Nodup.map_on ?_ (hNodup_ε.filter _)
          intro s₁ hs₁ s₂ hs₂ hEq
          have hys₁ : y ∈ s₁ := of_decide_eq_true (List.mem_filter.mp hs₁).2
          have hys₂ : y ∈ s₂ := of_decide_eq_true (List.mem_filter.mp hs₂).2
          calc s₁ = insert y (s₁ \ {y}) := by ext u; simp; exact ⟨fun h => if huy : u = y then Or.inl huy else Or.inr ⟨h, huy⟩, fun h => h.elim (· ▸ hys₁) And.left⟩
            _ = insert y (s₂ \ {y}) := by rw [hEq]
            _ = s₂ := by ext u; simp; exact ⟨fun h => h.elim (· ▸ hys₂) And.left, fun h => if huy : u = y then Or.inl huy else Or.inr ⟨h, huy⟩⟩

        have hGε_card2 : ∀ d ∈ G_ε, d.card = 2 := by
          intro d hd
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
          obtain ⟨hs_ε, hys_dec⟩ := List.mem_filter.mp hs
          have hys : y ∈ s := of_decide_eq_true hys_dec
          have her : s \ {y} = s.erase y := by ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
          rw [her, Finset.card_erase_of_mem hys, hCard3_ε s hs_ε]

        have hVGε_sub_VG : V_Gε ⊆ V_G := by
          intro u hu
          obtain ⟨_, d, hd, hud⟩ := Finset.mem_filter.mp hu
          rw [hGε_eq_filt] at hd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, (List.mem_filter.mp hd).1, hud⟩

        have hVGε_offX_sign : ∀ u ∈ V_Gε, u ∉ X₀_sd → σ_sd u = ε := by
          intro u hu hu_notX
          obtain ⟨_, d, hd, hud⟩ := Finset.mem_filter.mp hu
          rw [hGε_eq_filt] at hd
          exact of_decide_eq_true (List.mem_filter.mp hd).2 u (Finset.mem_sdiff.mpr ⟨hud, hu_notX⟩)

        have hGfull_step_to_Gε : ∀ a ∈ V_Gε, a ∉ X₀_sd →
            ∀ c : Fin N, (∃ d ∈ G_full, a ∈ d ∧ c ∈ d) →
              (∃ d ∈ G_ε, a ∈ d ∧ c ∈ d) ∧ c ∈ V_Gε := by
          rintro a ha ha_notX c ⟨d, hd_full, had, hcd⟩
          have hσa : σ_sd a = ε := hVGε_offX_sign a ha ha_notX
          obtain ⟨s, hs_filt, rfl⟩ := List.mem_map.mp hd_full
          have hs_full : s ∈ L_full := (List.mem_filter.mp hs_filt).1
          have hPs : P_sign ε (s \ {y}) = true := by
            dsimp only [P_sign]
            rw [hSdiffY s, decide_eq_true_eq]
            rcases (hSignDich s hs_full).2.1 with hneg | hpos
            · have ha_sdiff : a ∈ s \ X₀_sd :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp had).1, ha_notX⟩
              have h1 := hneg a ha_sdiff
              rcases hε with rfl | rfl
              · exact hneg
              · omega
            · have ha_sdiff : a ∈ s \ X₀_sd :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp had).1, ha_notX⟩
              have h1 := hpos a ha_sdiff
              rcases hε with rfl | rfl
              · omega
              · exact hpos
          have hd_ε : s \ {y} ∈ G_ε := by
            rw [hGε_eq_filt]
            exact List.mem_filter.mpr ⟨hd_full, hPs⟩
          exact ⟨⟨s \ {y}, hd_ε, had, hcd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s \ {y}, hd_ε, hcd⟩⟩

        have hVG_X0_iff : ∀ z : Fin N,
            (z ∈ V_G ∧ z ∈ X₀_sd) ↔ (z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset (Fin N)) ∈ trisS) := by
          intro z
          constructor
          · rintro ⟨hzVG, hzX⟩
            obtain ⟨_, d, hd, hzd⟩ := Finset.mem_filter.mp hzVG
            obtain ⟨s, hs_filt, rfl⟩ := List.mem_map.mp hd
            obtain ⟨hs_full, hys_dec⟩ := List.mem_filter.mp hs_filt
            have hys : y ∈ s := of_decide_eq_true hys_dec
            obtain ⟨hzd_s, hzy_sing⟩ := Finset.mem_sdiff.mp hzd
            have hzy : z ≠ y := Finset.notMem_singleton.mp hzy_sing
            obtain ⟨_, hxs, t, ht, hxt, hs_eq⟩ := hLfull_mem s hs_full
            have hzx : z ≠ x := fun h => hxs (h ▸ hzd_s)
            have hxyz_sub : ({x, y, z} : Finset (Fin N)) ⊆ zhTetFinset t := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact hxt
              · exact (Finset.mem_sdiff.mp (hs_eq ▸ hys)).1
              · exact (Finset.mem_sdiff.mp (hs_eq ▸ hzd_s)).1
            have hxyz_card : ({x, y, z} : Finset (Fin N)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.symm]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hyx.symm, hzx.symm⟩
            have hxyz_X0 : ({x, y, z} : Finset (Fin N)) ⊆ X₀_sd := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            exact ⟨hzx, hzy, (hTrisS_iff {x, y, z}).mpr ⟨hxyz_X0, hxyz_card, t, ht, hxyz_sub⟩⟩
          · rintro ⟨hzx, hzy, hxyz_S⟩
            obtain ⟨hxyz_X0, _, _⟩ := (hTrisS_iff {x, y, z}).mp hxyz_S
            have hzX : z ∈ X₀_sd := hxyz_X0 (by simp)
            obtain ⟨_, _, t_pos, ht_pos, hsub_tpos, _⟩ := hSurf2Side {x, y, z} hxyz_S
            let s := zhTetFinset t_pos \ {x}
            have hs_full : s ∈ L_full :=
              List.mem_map.mpr ⟨t_pos, List.mem_filter.mpr
                ⟨ht_pos, decide_eq_true (hsub_tpos (by simp))⟩, rfl⟩
            have hys : y ∈ s :=
              Finset.mem_sdiff.mpr ⟨hsub_tpos (by simp), Finset.notMem_singleton.mpr hyx⟩
            have hzs_y : z ∈ s \ {y} :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hsub_tpos (by simp),
                Finset.notMem_singleton.mpr hzx⟩, Finset.notMem_singleton.mpr hzy⟩
            have hzVG : z ∈ V_G :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s \ {y},
                List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs_full, decide_eq_true hys⟩, rfl⟩, hzs_y⟩
            exact ⟨hzVG, hzX⟩

        have hDeg_inX0 : ∀ z : Fin N, z ∈ V_G → z ∈ X₀_sd →
            (G_ε.filter (fun d => decide (z ∈ d))).length = 1 ∧ z ∈ V_Gε := by
          intro z hzVG hzX
          obtain ⟨hzx, hzy, hxyz_S⟩ := (hVG_X0_iff z).mp ⟨hzVG, hzX⟩
          have hyz_Ax : ({y, z} : Finset (Fin N)) ∈ A_x := by
            rw [hMemAx]
            refine ⟨?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hyx.symm, hzx.symm⟩
            · exact hxyz_S
          have hMult1 : (L_ε.filter (fun s => decide (({y, z} : Finset (Fin N)) ⊆ s))).length = 1 := by
            rcases hε with rfl | rfl
            · exact (hAx_in_bdry {y, z} hyz_Ax).1
            · exact (hAx_in_bdry {y, z} hyz_Ax).2.1
          have hDeg1 : (G_ε.filter (fun d => decide (z ∈ d))).length = 1 := by
            dsimp only [G_ε]
            rw [hLkDegEqMult L_ε y z hzy, hMult1]
          have hz_mem : z ∈ V_Gε := by
            have hNeNil : G_ε.filter (fun d => decide (z ∈ d)) ≠ [] := by
              intro hNil; rw [hNil] at hDeg1; simp at hDeg1
            obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hNeNil
            obtain ⟨hd_G, hzd⟩ := List.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd_G, of_decide_eq_true hzd⟩
          exact ⟨hDeg1, hz_mem⟩

        have hDeg_offX0 : ∀ u ∈ V_Gε, u ∉ X₀_sd →
            (G_ε.filter (fun d => decide (u ∈ d))).length =
              (G_full.filter (fun d => decide (u ∈ d))).length := by
          intro u hu hu_notX
          have huy : u ≠ y := fun h => hu_notX (h ▸ hyX)
          obtain ⟨_, d₀, hd₀, hud₀⟩ := Finset.mem_filter.mp hu
          obtain ⟨s₀, hs₀_filt, rfl⟩ := List.mem_map.mp hd₀
          obtain ⟨hs₀_ε, hys₀_dec⟩ := List.mem_filter.mp hs₀_filt
          have hys₀ : y ∈ s₀ := of_decide_eq_true hys₀_dec
          have hyu_sub : ({y, u} : Finset (Fin N)) ⊆ s₀ :=
            Finset.insert_subset_iff.mpr ⟨hys₀, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hud₀).1⟩
          have hyu_E : ({y, u} : Finset (Fin N)) ∈ surf2Edges N L_ε :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huy.symm, s₀, hs₀_ε, hyu_sub⟩
          have hyu_notAx : ({y, u} : Finset (Fin N)) ∉ A_x := by
            intro hAx
            exact hu_notX ((hAx_props {y, u} hAx).2.2 (by simp))
          dsimp only [G_ε, G_full]
          rw [hLkDegEqMult L_ε y u huy, hLkDegEqMult L_full y u huy]
          exact (hNonAx_mult ε hε {y, u} hyu_E hyu_notAx).2

        have hBridgeXY :
            (∃ d ∈ surf2BdryEdges N L_full, y ∈ d) ↔
              ({x, y} : Finset (Fin N)) ∈ surf2BdryEdges N trisS := by
          rw [← hBdryEdgeIff {x, y} (Finset.card_pair hyx.symm)
            (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyX⟩)]
          constructor
          · rintro ⟨d, hdB, hyd⟩
            obtain ⟨_, _, hbf⟩ := (hLfull_bdry_iff d).mp hdB
            refine ⟨insert x d, hbf, ?_⟩
            exact Finset.insert_subset_iff.mpr
              ⟨Finset.mem_insert_self x d,
               Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hyd)⟩
          · rintro ⟨F_b, hFb, hxy_Fb⟩
            let d := F_b \ {x}
            have hxFb : x ∈ F_b := hxy_Fb (Finset.mem_insert_self x {y})
            have hyFb : y ∈ F_b := hxy_Fb (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            have hd_card2 : d.card = 2 := by
              have her : F_b \ {x} = F_b.erase x := by ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
              dsimp only [d]
              rw [her, Finset.card_erase_of_mem hxFb, hFb.1]
            have hInsEq : insert x d = F_b := by
              ext u; simp only [d, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
              exact ⟨fun h => h.elim (· ▸ hxFb) And.left,
                fun h => if hux : u = x then Or.inl hux else Or.inr ⟨h, hux⟩⟩
            have hdB : d ∈ surf2BdryEdges N L_full :=
              (hLfull_bdry_iff d).mpr ⟨hd_card2, by simp [d], hInsEq.symm ▸ hFb⟩
            exact ⟨d, hdB, Finset.mem_sdiff.mpr ⟨hyFb, Finset.notMem_singleton.mpr hyx⟩⟩

        have hxy_surfE : ({x, y} : Finset (Fin N)) ∈ surf2Edges N trisS := by
          obtain ⟨_, hxs_y0, t_y0, ht_y0, hxt_y0, hs_y0_eq⟩ :=
            hLfull_mem s_y0 (List.mem_filter.mp hs_y0).1
          exact hEdgeFull {x, y} (Finset.card_pair hyx.symm)
            (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyX⟩)
            ⟨t_y0, ht_y0, Finset.insert_subset_iff.mpr
              ⟨hxt_y0, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (hs_y0_eq ▸ hys_y0)).1⟩⟩

        obtain ⟨hConn_Gfull, hBdry_Gfull, hInt_Gfull⟩ := hLfull_vlk y hy_full
        let T_xy := trisS.filter (fun f => decide (({x, y} : Finset (Fin N)) ⊆ f))
        have hTxy_nodup : T_xy.Nodup := hTrisS_nodup.filter _

        by_cases hxy_bdryS : ({x, y} : Finset (Fin N)) ∈ surf2BdryEdges N trisS
        · have hTxy_len1 : T_xy.length = 1 := (Finset.mem_filter.mp hxy_bdryS).2
          have hTxy_card1 : T_xy.toFinset.card = 1 := by
            rw [List.toFinset_card_of_nodup hTxy_nodup, hTxy_len1]
          obtain ⟨f₁, hf₁_eq⟩ := Finset.card_eq_one.mp hTxy_card1
          have hf₁_Txy : f₁ ∈ T_xy := List.mem_toFinset.mp (by rw [hf₁_eq]; simp)
          obtain ⟨hf₁_S, hxy_f₁_dec⟩ := List.mem_filter.mp hf₁_Txy
          have hxy_f₁ : ({x, y} : Finset (Fin N)) ⊆ f₁ := of_decide_eq_true hxy_f₁_dec
          have hf₁_card3 : f₁.card = 3 := ((hTrisS_iff f₁).mp hf₁_S).2.1
          have hxf₁ : x ∈ f₁ := hxy_f₁ (by simp)
          have hy_er : y ∈ f₁.erase x :=
            Finset.mem_erase.mpr ⟨hyx, hxy_f₁ (by simp)⟩
          have hEr2Card : ((f₁.erase x).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxf₁, hf₁_card3]
          obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hEr2Card
          have hz₁_mem : z₁ ∈ (f₁.erase x).erase y := by rw [hz₁_eq]; simp
          obtain ⟨hz₁y, hz₁_erx⟩ := Finset.mem_erase.mp hz₁_mem
          obtain ⟨hz₁x, _⟩ := Finset.mem_erase.mp hz₁_erx
          have hf₁_triple : f₁ = {x, y, z₁} := by
            have h1 : f₁.erase x = {y, z₁} := by rw [← Finset.insert_erase hy_er, hz₁_eq]
            rw [← Finset.insert_erase hxf₁, h1]
          have hz₁_VG_X0 : z₁ ∈ V_G ∧ z₁ ∈ X₀_sd :=
            (hVG_X0_iff z₁).mpr ⟨hz₁x, hz₁y, hf₁_triple ▸ hf₁_S⟩
          have hUniqueZ : ∀ z : Fin N, (z ∈ V_G ∧ z ∈ X₀_sd) ↔ z = z₁ := by
            intro z
            constructor
            · intro hz
              obtain ⟨hzx, hzy, hxyz_S⟩ := (hVG_X0_iff z).mp hz
              have hmem : ({x, y, z} : Finset (Fin N)) ∈ T_xy.toFinset :=
                List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxyz_S, decide_eq_true (by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                  rcases hw with rfl | rfl <;> simp)⟩)
              rw [hf₁_eq, Finset.mem_singleton, hf₁_triple] at hmem
              have hz_in : z ∈ ({x, y, z₁} : Finset (Fin N)) := by rw [← hmem]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
              rcases hz_in with rfl | rfl | rfl
              · exact (hzx rfl).elim
              · exact (hzy rfl).elim
              · rfl
            · rintro rfl; exact hz₁_VG_X0

          obtain ⟨hz₁_deg1, hz₁_VGε⟩ := hDeg_inX0 z₁ hz₁_VG_X0.1 hz₁_VG_X0.2
          obtain ⟨hCard2_Gfull, hDeg12_Gfull⟩ := hBdry_Gfull (hBridgeXY.mpr hxy_bdryS)

          have hConn_Gε : IsSimpleGraphConn V_Gε G_ε := by
            refine ⟨⟨z₁, hz₁_VGε⟩, ?_⟩
            let R_Gε : Fin N → Fin N → Prop := fun a b => ∃ d ∈ G_ε, a ∈ d ∧ b ∈ d
            have hToZ1 : ∀ w ∈ V_Gε, Relation.ReflTransGen R_Gε w z₁ := by
              intro w hw
              have hw_full : Relation.ReflTransGen (fun a b => ∃ d ∈ G_full, a ∈ d ∧ b ∈ d) w z₁ :=
                hConn_Gfull.2 w (hVGε_sub_VG hw) z₁ hz₁_VG_X0.1
              exact hBarrier (fun a b => ∃ d ∈ G_full, a ∈ d ∧ b ∈ d) R_Gε
                (fun a => a ∈ V_Gε) (fun a => a = z₁) z₁
                (fun a ha => ha ▸ Relation.ReflTransGen.refl)
                (fun a c ha_dom ha_ne hab => by
                  have ha_notX : a ∉ X₀_sd := fun haX =>
                    ha_ne ((hUniqueZ a).mp ⟨hVGε_sub_VG ha_dom, haX⟩)
                  exact hGfull_step_to_Gε a ha_dom ha_notX c hab)
                w hw_full hw
            intro u hu v hv
            exact (hToZ1 u hu).trans
              (hRTSymm R_Gε (fun a b ⟨d, hd, ha, hb⟩ => ⟨d, hd, hb, ha⟩) v z₁ (hToZ1 v hv))

          have hDeg12_Gε : ∀ u ∈ V_Gε,
              (G_ε.filter (fun d => decide (u ∈ d))).length = 1 ∨
              (G_ε.filter (fun d => decide (u ∈ d))).length = 2 := by
            intro u hu
            by_cases huX : u ∈ X₀_sd
            · left; exact (hDeg_inX0 u (hVGε_sub_VG hu) huX).1
            · rw [hDeg_offX0 u hu huX]
              exact hDeg12_Gfull u (hVGε_sub_VG hu)

          let degGε : Fin N → ℕ := fun u => (G_ε.filter (fun d => decide (u ∈ d))).length
          let S_1 := V_Gε.filter (fun u => degGε u = 1)
          have hz₁_S1 : z₁ ∈ S_1 := Finset.mem_filter.mpr ⟨hz₁_VGε, hz₁_deg1⟩
          have hS1_ge1 : 1 ≤ S_1.card := Finset.card_pos.mpr ⟨z₁, hz₁_S1⟩
          have hEraseSub : S_1.erase z₁ ⊆
              V_G.filter (fun u => (G_full.filter (fun d => decide (u ∈ d))).length = 1) := by
            intro u hu
            obtain ⟨huz₁, huS1⟩ := Finset.mem_erase.mp hu
            obtain ⟨huVGε, hudeg1⟩ := Finset.mem_filter.mp huS1
            have hu_notX : u ∉ X₀_sd := fun huX =>
              huz₁ ((hUniqueZ u).mp ⟨hVGε_sub_VG huVGε, huX⟩)
            refine Finset.mem_filter.mpr ⟨hVGε_sub_VG huVGε, ?_⟩
            rw [← hDeg_offX0 u huVGε hu_notX]
            exact hudeg1
          have hS1_le3 : S_1.card ≤ 3 := by
            have hle2 : (S_1.erase z₁).card ≤ 2 :=
              (Finset.card_le_card hEraseSub).trans (le_of_eq hCard2_Gfull)
            have hadd := Finset.card_erase_add_one hz₁_S1
            omega
          have hHandshake_Gε : ∑ u ∈ V_Gε, degGε u = 2 * G_ε.length := by
            rw [hGraphHandshake G_ε V_Gε hGε_nodup hGε_card2
              (fun d hd _ _ b hb _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, hb⟩)]
            have hAll : G_ε.toFinset.filter (fun d => d ⊆ V_Gε) = G_ε.toFinset := by
              ext d; simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]
              intro hd u hud
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, hud⟩
            rw [hAll, List.toFinset_card_of_nodup hGε_nodup]
          have hSplit := Finset.sum_filter_add_sum_filter_not V_Gε (fun u => degGε u = 1) degGε
          have hSum1 : ∑ u ∈ S_1, degGε u = S_1.card := by
            have hEq : ∑ u ∈ S_1, degGε u = ∑ _u ∈ S_1, 1 :=
              Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
            rw [hEq, Finset.sum_const, smul_eq_mul, mul_one]
          have hSum2 : ∑ u ∈ V_Gε.filter (fun u => ¬ degGε u = 1), degGε u =
              2 * (V_Gε.filter (fun u => ¬ degGε u = 1)).card := by
            have hEq : ∑ u ∈ V_Gε.filter (fun u => ¬ degGε u = 1), degGε u =
                ∑ _u ∈ V_Gε.filter (fun u => ¬ degGε u = 1), 2 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              obtain ⟨huV, hnot1⟩ := Finset.mem_filter.mp hu
              rcases hDeg12_Gε u huV with h1 | h2
              · exact (hnot1 h1).elim
              · exact h2
            rw [hEq, Finset.sum_const, smul_eq_mul, mul_comm]
          dsimp only [S_1] at hSum1 hS1_ge1 hS1_le3
          rw [hSum1, hSum2, hHandshake_Gε] at hSplit
          have hS1_card2 : S_1.card = 2 := by
            dsimp only [S_1]
            omega
          exact ⟨hConn_Gε, fun _ => ⟨hS1_card2, hDeg12_Gε⟩, fun h => (h hExBdry_y).elim⟩

        · have hTxy_len2 : T_xy.length = 2 := by
            rcases hSurfEdgeMult {x, y} hxy_surfE with h1 | h2
            · exfalso; exact hxy_bdryS (Finset.mem_filter.mpr ⟨hxy_surfE, h1⟩)
            · exact h2
          have hTxy_card2 : T_xy.toFinset.card = 2 := by
            rw [List.toFinset_card_of_nodup hTxy_nodup, hTxy_len2]
          obtain ⟨f₁, f₂, hf12_ne, hTxy_eq⟩ := Finset.card_eq_two.mp hTxy_card2
          have hf₁_Txy : f₁ ∈ T_xy := List.mem_toFinset.mp (by rw [hTxy_eq]; simp)
          have hf₂_Txy : f₂ ∈ T_xy := List.mem_toFinset.mp (by rw [hTxy_eq]; simp)
          obtain ⟨hf₁_S, hxy_f₁_dec⟩ := List.mem_filter.mp hf₁_Txy
          obtain ⟨hf₂_S, hxy_f₂_dec⟩ := List.mem_filter.mp hf₂_Txy
          have hxy_f₁ : ({x, y} : Finset (Fin N)) ⊆ f₁ := of_decide_eq_true hxy_f₁_dec
          have hxy_f₂ : ({x, y} : Finset (Fin N)) ⊆ f₂ := of_decide_eq_true hxy_f₂_dec
          have hxf₁ : x ∈ f₁ := hxy_f₁ (by simp)
          have hy_er₁ : y ∈ f₁.erase x := Finset.mem_erase.mpr ⟨hyx, hxy_f₁ (by simp)⟩
          have hErCard₁ : ((f₁.erase x).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy_er₁, Finset.card_erase_of_mem hxf₁,
              ((hTrisS_iff f₁).mp hf₁_S).2.1]
          obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hErCard₁
          have hz₁_mem : z₁ ∈ (f₁.erase x).erase y := by rw [hz₁_eq]; simp
          obtain ⟨hz₁y, hz₁_erx⟩ := Finset.mem_erase.mp hz₁_mem
          obtain ⟨hz₁x, _⟩ := Finset.mem_erase.mp hz₁_erx
          have hf₁_triple : f₁ = {x, y, z₁} := by
            have h1 : f₁.erase x = {y, z₁} := by rw [← Finset.insert_erase hy_er₁, hz₁_eq]
            rw [← Finset.insert_erase hxf₁, h1]

          have hxf₂ : x ∈ f₂ := hxy_f₂ (by simp)
          have hy_er₂ : y ∈ f₂.erase x := Finset.mem_erase.mpr ⟨hyx, hxy_f₂ (by simp)⟩
          have hErCard₂ : ((f₂.erase x).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy_er₂, Finset.card_erase_of_mem hxf₂,
              ((hTrisS_iff f₂).mp hf₂_S).2.1]
          obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hErCard₂
          have hz₂_mem : z₂ ∈ (f₂.erase x).erase y := by rw [hz₂_eq]; simp
          obtain ⟨hz₂y, hz₂_erx⟩ := Finset.mem_erase.mp hz₂_mem
          obtain ⟨hz₂x, _⟩ := Finset.mem_erase.mp hz₂_erx
          have hf₂_triple : f₂ = {x, y, z₂} := by
            have h1 : f₂.erase x = {y, z₂} := by rw [← Finset.insert_erase hy_er₂, hz₂_eq]
            rw [← Finset.insert_erase hxf₂, h1]

          have hz12_ne : z₁ ≠ z₂ := fun hEq => hf12_ne (by rw [hf₁_triple, hf₂_triple, hEq])
          have hz₁_VG_X0 : z₁ ∈ V_G ∧ z₁ ∈ X₀_sd :=
            (hVG_X0_iff z₁).mpr ⟨hz₁x, hz₁y, hf₁_triple ▸ hf₁_S⟩
          have hz₂_VG_X0 : z₂ ∈ V_G ∧ z₂ ∈ X₀_sd :=
            (hVG_X0_iff z₂).mpr ⟨hz₂x, hz₂y, hf₂_triple ▸ hf₂_S⟩

          have hPairZ : ∀ z : Fin N, (z ∈ V_G ∧ z ∈ X₀_sd) ↔ (z = z₁ ∨ z = z₂) := by
            intro z
            constructor
            · intro hz
              obtain ⟨hzx, hzy, hxyz_S⟩ := (hVG_X0_iff z).mp hz
              have hmem : ({x, y, z} : Finset (Fin N)) ∈ T_xy.toFinset :=
                List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hxyz_S, decide_eq_true (by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                  rcases hw with rfl | rfl <;> simp)⟩)
              rw [hTxy_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · rw [hf₁_triple] at h1
                have hz_in : z ∈ ({x, y, z₁} : Finset (Fin N)) := by rw [← h1]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
                rcases hz_in with rfl | rfl | rfl
                · exact (hzx rfl).elim
                · exact (hzy rfl).elim
                · exact Or.inl rfl
              · rw [hf₂_triple] at h2
                have hz_in : z ∈ ({x, y, z₂} : Finset (Fin N)) := by rw [← h2]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
                rcases hz_in with rfl | rfl | rfl
                · exact (hzx rfl).elim
                · exact (hzy rfl).elim
                · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact hz₁_VG_X0
              · exact hz₂_VG_X0

          obtain ⟨hz₁_deg1, hz₁_VGε⟩ := hDeg_inX0 z₁ hz₁_VG_X0.1 hz₁_VG_X0.2
          obtain ⟨hz₂_deg1, hz₂_VGε⟩ := hDeg_inX0 z₂ hz₂_VG_X0.1 hz₂_VG_X0.2
          have hDeg2_Gfull := hInt_Gfull (fun hex => hxy_bdryS (hBridgeXY.mp hex))

          have hDeg_exact : ∀ u ∈ V_Gε,
              (u = z₁ ∨ u = z₂ → (G_ε.filter (fun d => decide (u ∈ d))).length = 1) ∧
              (u ≠ z₁ → u ≠ z₂ → (G_ε.filter (fun d => decide (u ∈ d))).length = 2) := by
            intro u hu
            refine ⟨?_, ?_⟩
            · rintro (rfl | rfl)
              · exact hz₁_deg1
              · exact hz₂_deg1
            · intro huz₁ huz₂
              have hu_notX : u ∉ X₀_sd := fun huX => by
                rcases (hPairZ u).mp ⟨hVGε_sub_VG hu, huX⟩ with rfl | rfl
                · exact huz₁ rfl
                · exact huz₂ rfl
              rw [hDeg_offX0 u hu hu_notX]
              exact hDeg2_Gfull u (hVGε_sub_VG hu)

          have hS1_eq_pair :
              V_Gε.filter (fun u => (G_ε.filter (fun d => decide (u ∈ d))).length = 1) =
                {z₁, z₂} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hu, h1⟩
              by_contra hnot
              push Not at hnot
              have h2 := (hDeg_exact u hu).2 hnot.1 hnot.2
              omega
            · rintro (rfl | rfl)
              · exact ⟨hz₁_VGε, hz₁_deg1⟩
              · exact ⟨hz₂_VGε, hz₂_deg1⟩

          have hS1_card2 :
              (V_Gε.filter (fun u => (G_ε.filter (fun d => decide (u ∈ d))).length = 1)).card = 2 := by
            rw [hS1_eq_pair, Finset.card_pair hz12_ne]

          have hDeg12_Gε : ∀ u ∈ V_Gε,
              (G_ε.filter (fun d => decide (u ∈ d))).length = 1 ∨
              (G_ε.filter (fun d => decide (u ∈ d))).length = 2 := by
            intro u hu
            by_cases huz : u = z₁ ∨ u = z₂
            · exact Or.inl ((hDeg_exact u hu).1 huz)
            · push Not at huz
              exact Or.inr ((hDeg_exact u hu).2 huz.1 huz.2)

          let R_Gε : Fin N → Fin N → Prop := fun a b => ∃ d ∈ G_ε, a ∈ d ∧ b ∈ d
          let U_ε : Finset (Fin N) :=
            @Finset.filter (Fin N) (fun u => Relation.ReflTransGen R_Gε z₁ u)
              (Classical.decPred _) V_Gε
          have hz₁_Uε : z₁ ∈ U_ε :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hz₁_VGε, Relation.ReflTransGen.refl⟩
          have hUε_closed : ∀ d ∈ G_ε, ∀ a ∈ d, ∀ b ∈ d, a ∈ U_ε → b ∈ U_ε := by
            intro d hd a had b hbd haU
            have haRel : Relation.ReflTransGen R_Gε z₁ a :=
              ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haU).2
            have hbVGε : b ∈ V_Gε := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, hbd⟩
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hbVGε, Relation.ReflTransGen.tail haRel ⟨d, hd, had, hbd⟩⟩
          have hz₂_Uε : z₂ ∈ U_ε := by
            by_contra hz₂_notU
            have hEven := hGraphHandshake G_ε U_ε hGε_nodup hGε_card2 hUε_closed
            have hEraseSum : ∑ u ∈ U_ε, (G_ε.filter (fun d => decide (u ∈ d))).length =
                1 + 2 * (U_ε.erase z₁).card := by
              rw [← Finset.add_sum_erase _ _ hz₁_Uε, hz₁_deg1]
              congr 1
              have hEq2 : ∑ u ∈ U_ε.erase z₁, (G_ε.filter (fun d => decide (u ∈ d))).length =
                  ∑ _u ∈ U_ε.erase z₁, 2 := by
                refine Finset.sum_congr rfl fun u hu => ?_
                obtain ⟨huz₁, huU⟩ := Finset.mem_erase.mp hu
                have huVGε : u ∈ V_Gε :=
                  ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp huU).1
                have huz₂ : u ≠ z₂ := fun h => hz₂_notU (h ▸ huU)
                exact (hDeg_exact u huVGε).2 huz₁ huz₂
              rw [hEq2, Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          have hz1_to_z2 : Relation.ReflTransGen R_Gε z₁ z₂ :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz₂_Uε).2
          have hz2_to_z1 : Relation.ReflTransGen R_Gε z₂ z₁ :=
            hRTSymm R_Gε (fun a b ⟨d, hd, ha, hb⟩ => ⟨d, hd, hb, ha⟩) z₁ z₂ hz1_to_z2

          have hConn_Gε : IsSimpleGraphConn V_Gε G_ε := by
            refine ⟨⟨z₁, hz₁_VGε⟩, ?_⟩
            have hToZ1 : ∀ w ∈ V_Gε, Relation.ReflTransGen R_Gε w z₁ := by
              intro w hw
              have hw_full : Relation.ReflTransGen (fun a b => ∃ d ∈ G_full, a ∈ d ∧ b ∈ d) w z₁ :=
                hConn_Gfull.2 w (hVGε_sub_VG hw) z₁ hz₁_VG_X0.1
              exact hBarrier (fun a b => ∃ d ∈ G_full, a ∈ d ∧ b ∈ d) R_Gε
                (fun a => a ∈ V_Gε) (fun a => a = z₁ ∨ a = z₂) z₁
                (fun a ha => ha.elim (fun h => h ▸ Relation.ReflTransGen.refl)
                  (fun h => h ▸ hz2_to_z1))
                (fun a c ha_dom ha_not12 hab => by
                  have ha_notX : a ∉ X₀_sd := fun haX =>
                    ha_not12 ((hPairZ a).mp ⟨hVGε_sub_VG ha_dom, haX⟩)
                  exact hGfull_step_to_Gε a ha_dom ha_notX c hab)
                w hw_full hw
            intro u hu v hv
            exact (hToZ1 u hu).trans
              (hRTSymm R_Gε (fun a b ⟨d, hd, ha, hb⟩ => ⟨d, hd, hb, ha⟩) v z₁ (hToZ1 v hv))

          exact ⟨hConn_Gε, fun _ => ⟨hS1_card2, hDeg12_Gε⟩, fun h => (h hExBdry_y).elim⟩

      · have hσy : σ_sd y = ε :=
          of_decide_eq_true (List.mem_filter.mp hs_y0).2 y (Finset.mem_sdiff.mpr ⟨hys_y0, hyX⟩)
        have hFiltEq : L_ε.filter (fun f => decide (y ∈ f)) =
            L_full.filter (fun f => decide (y ∈ f)) := by
          dsimp only [L_ε, L_half]
          rw [List.filter_filter]
          apply List.filter_congr
          intro s hs
          simp only [Bool.and_eq_left_iff_imp, decide_eq_true_eq]
          intro hys
          dsimp only [P_sign]
          rw [decide_eq_true_eq]
          rcases (hSignDich s hs).2.1 with hneg | hpos
          · have h1 := hneg y (Finset.mem_sdiff.mpr ⟨hys, hyX⟩)
            rcases hε with rfl | rfl
            · exact hneg
            · omega
          · have h1 := hpos y (Finset.mem_sdiff.mpr ⟨hys, hyX⟩)
            rcases hε with rfl | rfl
            · omega
            · exact hpos
        have hBdryY_iff :
            (∃ e ∈ surf2BdryEdges N L_ε, y ∈ e) ↔ (∃ e ∈ surf2BdryEdges N L_full, y ∈ e) := by
          constructor
          · rintro ⟨e, heB, hye⟩
            obtain ⟨heE, hlen1⟩ := Finset.mem_filter.mp heB
            have he_notAx : e ∉ A_x := fun hAx => hyX ((hAx_props e hAx).2.2 hye)
            rw [(hNonAx_mult ε hε e heE he_notAx).2] at hlen1
            have heE_full : e ∈ surf2Edges N L_full := by
              rw [← hEdges_union]
              rcases hε with rfl | rfl
              · exact Finset.mem_union_left _ heE
              · exact Finset.mem_union_right _ heE
            exact ⟨e, Finset.mem_filter.mpr ⟨heE_full, hlen1⟩, hye⟩
          · rintro ⟨e, heB, hye⟩
            obtain ⟨heE_full, hlen1⟩ := Finset.mem_filter.mp heB
            obtain ⟨_, he_card2, s, hs_full, hes⟩ := Finset.mem_filter.mp heE_full
            have hs_filt_y : s ∈ L_full.filter (fun f => decide (y ∈ f)) :=
              List.mem_filter.mpr ⟨hs_full, decide_eq_true (hes hye)⟩
            rw [← hFiltEq] at hs_filt_y
            have hs_ε : s ∈ L_ε := (List.mem_filter.mp hs_filt_y).1
            have heE_ε : e ∈ surf2Edges N L_ε :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s, hs_ε, hes⟩
            have he_notAx : e ∉ A_x := fun hAx => hyX ((hAx_props e hAx).2.2 hye)
            rw [← (hNonAx_mult ε hε e heE_ε he_notAx).2] at hlen1
            exact ⟨e, Finset.mem_filter.mpr ⟨heE_ε, hlen1⟩, hye⟩
        dsimp only
        rw [hFiltEq, hBdryY_iff]
        exact hLfull_vlk y hy_full

    have hConn_Lε : IsSimpleGraphConn (surf2Verts N L_ε) L_ε := by
      have hConn_Ax := (hSurfVertLk x hx).1
      obtain ⟨y₀, hy₀_Ax⟩ := hConn_Ax.1
      have hVAx_sub_VLε : V_Ax ⊆ surf2Verts N L_ε := by
        rw [← hVerts_inter]
        rcases hε with rfl | rfl
        · exact Finset.inter_subset_left
        · exact Finset.inter_subset_right
      let R_Lε : Fin N → Fin N → Prop := fun a b => ∃ s ∈ L_ε, a ∈ s ∧ b ∈ s
      have hAxStep_to_Lε : ∀ a b : Fin N, (∃ e ∈ A_x, a ∈ e ∧ b ∈ e) → R_Lε a b := by
        rintro a b ⟨e, heAx, hae, hbe⟩
        have heB : e ∈ surf2BdryEdges N L_ε := by
          rcases hε with rfl | rfl
          · exact (hAx_in_bdry e heAx).2.2.1
          · exact (hAx_in_bdry e heAx).2.2.2
        obtain ⟨_, _, s, hs, hes⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp heB).1
        exact ⟨s, hs, hes hae, hes hbe⟩
      have hAxRel_to_Lε : ∀ a b : Fin N,
          Relation.ReflTransGen (fun u w => ∃ e ∈ A_x, u ∈ e ∧ w ∈ e) a b →
            Relation.ReflTransGen R_Lε a b := by
        intro a b hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head u w huw _ ih =>
          exact Relation.ReflTransGen.head (hAxStep_to_Lε u w huw) ih
      have hAx_to_y0 : ∀ a ∈ V_Ax, Relation.ReflTransGen R_Lε a y₀ :=
        fun a ha => hAxRel_to_Lε a y₀ (hConn_Ax.2 a ha y₀ hy₀_Ax)
      have hToY0 : ∀ w ∈ surf2Verts N L_ε, Relation.ReflTransGen R_Lε w y₀ := by
        intro w hw
        have hw_full_V : w ∈ surf2Verts N L_full := by
          rw [← hVerts_union]
          rcases hε with rfl | rfl
          · exact Finset.mem_union_left _ hw
          · exact Finset.mem_union_right _ hw
        have hy₀_full_V : y₀ ∈ surf2Verts N L_full := by
          rw [← hVerts_union]
          rcases hε with rfl | rfl
          · exact Finset.mem_union_left _ (hVAx_sub_VLε hy₀_Ax)
          · exact Finset.mem_union_right _ (hVAx_sub_VLε hy₀_Ax)
        have hw_rel_full := hLfull_conn.2 w hw_full_V y₀ hy₀_full_V
        exact hBarrier (fun a b => ∃ s ∈ L_full, a ∈ s ∧ b ∈ s) R_Lε
          (fun a => a ∈ surf2Verts N L_ε) (fun a => a ∈ V_Ax) y₀
          hAx_to_y0
          (fun a c ha_dom ha_notAx ⟨s, hs_full, has, hcs⟩ => by
            have ha_full_V : a ∈ surf2Verts N L_full :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_full, has⟩
            have ha_notX : a ∉ X₀_sd := fun haX =>
              ha_notAx (hVertFullX0 ▸ Finset.mem_inter.mpr ⟨ha_full_V, haX⟩)
            obtain ⟨_, s_a, hs_a, has_a⟩ := Finset.mem_filter.mp ha_dom
            have hσa : σ_sd a = ε :=
              of_decide_eq_true (List.mem_filter.mp hs_a).2 a
                (Finset.mem_sdiff.mpr ⟨has_a, ha_notX⟩)
            have hs_ε : s ∈ L_ε := by
              refine List.mem_filter.mpr ⟨hs_full, decide_eq_true ?_⟩
              rcases (hSignDich s hs_full).2.1 with hneg | hpos
              · have h1 := hneg a (Finset.mem_sdiff.mpr ⟨has, ha_notX⟩)
                rcases hε with rfl | rfl
                · exact hneg
                · omega
              · have h1 := hpos a (Finset.mem_sdiff.mpr ⟨has, ha_notX⟩)
                rcases hε with rfl | rfl
                · omega
                · exact hpos
            exact ⟨⟨s, hs_ε, has, hcs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_ε, hcs⟩⟩)
          w hw_rel_full hw
      refine ⟨⟨y₀, hVAx_sub_VLε hy₀_Ax⟩, fun u hu v hv => ?_⟩
      exact (hToY0 u hu).trans
        (hRTSymm R_Lε (fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩) v y₀ (hToY0 v hv))

    let R_dual : Finset (Fin N) → Finset (Fin N) → Prop :=
      fun a b => a ∈ L_ε ∧ b ∈ L_ε ∧ (a ∩ b).card = 2
    have hShareEdgeDual : ∀ y u : Fin N, u ≠ y →
        ∀ h₁ ∈ L_ε, y ∈ h₁ → u ∈ h₁ → ∀ h₂ ∈ L_ε, y ∈ h₂ → u ∈ h₂ →
          Relation.ReflTransGen R_dual h₁ h₂ := by
      intro y u huy h₁ hh₁ hyh₁ huh₁ h₂ hh₂ hyh₂ huh₂
      by_cases hEq : h₁ = h₂
      · exact hEq ▸ Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        refine ⟨hh₁, hh₂, ?_⟩
        have hSub : ({y, u} : Finset (Fin N)) ⊆ h₁ ∩ h₂ := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hyh₁, hyh₂⟩
          · exact Finset.mem_inter.mpr ⟨huh₁, huh₂⟩
        have hGe2 : 2 ≤ (h₁ ∩ h₂).card := by
          rw [← Finset.card_pair huy.symm]
          exact Finset.card_le_card hSub
        have hLe3 : (h₁ ∩ h₂).card ≤ 3 := by
          rw [← hCard3_ε h₁ hh₁]
          exact Finset.card_le_card Finset.inter_subset_left
        have hNe3 : (h₁ ∩ h₂).card ≠ 3 := by
          intro h3
          have heq1 : h₁ ∩ h₂ = h₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard3_ε h₁ hh₁, h3])
          have heq2 : h₁ ∩ h₂ = h₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCard3_ε h₂ hh₂, h3])
          exact hEq (heq1.symm.trans heq2)
        omega

    have hStarDual : ∀ y : Fin N,
        ∀ f₁ ∈ L_ε, y ∈ f₁ → ∀ f₂ ∈ L_ε, y ∈ f₂ →
          Relation.ReflTransGen R_dual f₁ f₂ := by
      intro y f₁ hf₁ hyf₁ f₂ hf₂ hyf₂
      have hyV : y ∈ surf2Verts N L_ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hyf₁⟩
      have hConn_Gy := (hVlk_ε y hyV).1
      let lkEdges_y := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
      let lkVerts_y := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_y, u ∈ s)
      have hf₁_er_ne : (f₁.erase y).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hyf₁, hCard3_ε f₁ hf₁]
        omega
      have hf₂_er_ne : (f₂.erase y).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hyf₂, hCard3_ε f₂ hf₂]
        omega
      obtain ⟨u₁, hu₁_er⟩ := hf₁_er_ne
      obtain ⟨u₂, hu₂_er⟩ := hf₂_er_ne
      obtain ⟨hu₁y, hu₁f₁⟩ := Finset.mem_erase.mp hu₁_er
      obtain ⟨hu₂y, hu₂f₂⟩ := Finset.mem_erase.mp hu₂_er
      have hu₁_lkV : u₁ ∈ lkVerts_y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {y},
          List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hyf₁⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hu₁f₁, Finset.notMem_singleton.mpr hu₁y⟩⟩
      have hu₂_lkV : u₂ ∈ lkVerts_y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {y},
          List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hyf₂⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hu₂f₂, Finset.notMem_singleton.mpr hu₂y⟩⟩
      have hRelU := hConn_Gy.2 u₁ hu₁_lkV u₂ hu₂_lkV
      have hInd : ∀ a b : Fin N,
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges_y, p ∈ s ∧ q ∈ s) a b →
          a ≠ y → b ≠ y →
          ∀ h₁ ∈ L_ε, y ∈ h₁ → a ∈ h₁ → ∀ h₂ ∈ L_ε, y ∈ h₂ → b ∈ h₂ →
            Relation.ReflTransGen R_dual h₁ h₂ := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hby _ h₁ hh₁ hyh₁ hah₁ h₂ hh₂ hyh₂ hbh₂
          exact hShareEdgeDual y b hby h₁ hh₁ hyh₁ hah₁ h₂ hh₂ hyh₂ hbh₂
        | @head a c hstep _ ih =>
          intro hay hby h₁ hh₁ hyh₁ hah₁ h₂ hh₂ hyh₂ hbh₂
          obtain ⟨s_lk, hs_lk, has_lk, hcs_lk⟩ := hstep
          obtain ⟨h_mid, hh_mid_filt, rfl⟩ := List.mem_map.mp hs_lk
          obtain ⟨hh_mid, hy_mid_dec⟩ := List.mem_filter.mp hh_mid_filt
          have hy_mid : y ∈ h_mid := of_decide_eq_true hy_mid_dec
          obtain ⟨hah_mid, _⟩ := Finset.mem_sdiff.mp has_lk
          obtain ⟨hch_mid, hcy_sing⟩ := Finset.mem_sdiff.mp hcs_lk
          have hcy : c ≠ y := Finset.notMem_singleton.mp hcy_sing
          exact (hShareEdgeDual y a hay h₁ hh₁ hyh₁ hah₁ h_mid hh_mid hy_mid hah_mid).trans
            (ih hcy hby h_mid hh_mid hy_mid hch_mid h₂ hh₂ hyh₂ hbh₂)
      exact hInd u₁ u₂ hRelU hu₁y hu₂y f₁ hf₁ hyf₁ hu₁f₁ f₂ hf₂ hyf₂ hu₂f₂

    have hDualConn_ε : ∀ f₁ ∈ L_ε, ∀ f₂ ∈ L_ε, Relation.ReflTransGen R_dual f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨v₁, hv₁f₁⟩ := Finset.card_pos.mp (by rw [hCard3_ε f₁ hf₁]; omega)
      obtain ⟨v₂, hv₂f₂⟩ := Finset.card_pos.mp (by rw [hCard3_ε f₂ hf₂]; omega)
      have hv₁V : v₁ ∈ surf2Verts N L_ε := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hv₁f₁⟩
      have hv₂V : v₂ ∈ surf2Verts N L_ε := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hv₂f₂⟩
      have hRelV := hConn_Lε.2 v₁ hv₁V v₂ hv₂V
      have hIndV : ∀ a b : Fin N,
          Relation.ReflTransGen (fun p q => ∃ s ∈ L_ε, p ∈ s ∧ q ∈ s) a b →
          ∀ g₁ ∈ L_ε, a ∈ g₁ → ∀ g₂ ∈ L_ε, b ∈ g₂ →
            Relation.ReflTransGen R_dual g₁ g₂ := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro g₁ hg₁ hag₁ g₂ hg₂ hbg₂
          exact hStarDual b g₁ hg₁ hag₁ g₂ hg₂ hbg₂
        | @head a c hstep _ ih =>
          intro g₁ hg₁ hag₁ g₂ hg₂ hbg₂
          obtain ⟨s_mid, hs_mid, has_mid, hcs_mid⟩ := hstep
          exact (hStarDual a g₁ hg₁ hag₁ s_mid hs_mid has_mid).trans
            (ih s_mid hs_mid hcs_mid g₂ hg₂ hbg₂)
      exact hIndV v₁ v₂ hRelV f₁ hf₁ hv₁f₁ f₂ hf₂ hv₂f₂

    exact ⟨hNe_ε, hNodup_ε, hCard3_ε, hMult_ε, hBdryNe_ε, hVlk_ε, hConn_Lε, hDualConn_ε⟩

  
  obtain ⟨hNe_m, hNod_m, hC3_m, hMult_m, hBNe_m, hVlk_m, hConn_m, hDual_m⟩ :=
    hHalfLocalAndDual (-1) (Or.inl rfl)
  obtain ⟨hNe_p, hNod_p, hC3_p, hMult_p, hBNe_p, hVlk_p, hConn_p, hDual_p⟩ :=
    hHalfLocalAndDual 1 (Or.inr rfl)
  obtain ⟨hChiLe_m, hBdryConnImp_m⟩ :=
    hZMod2DiskHomology N (L_half (-1)) hNe_m hNod_m hC3_m hMult_m hBNe_m hConn_m hDual_m
  obtain ⟨hChiLe_p, hBdryConnImp_p⟩ :=
    hZMod2DiskHomology N (L_half 1) hNe_p hNod_p hC3_p hMult_p hBNe_p hConn_p hDual_p
  have hChiEq_m :
      ((surf2Verts N (L_half (-1))).card : ℤ) - ((surf2Edges N (L_half (-1))).card : ℤ) +
        ((L_half (-1)).length : ℤ) = 1 := by omega
  have hChiEq_p :
      ((surf2Verts N (L_half 1)).card : ℤ) - ((surf2Edges N (L_half 1)).card : ℤ) +
        ((L_half 1).length : ℤ) = 1 := by omega
  have hBdryConn_m :=
    hBdryConnImp_m hChiEq_m (fun v hv hb => ((hVlk_m v hv).2.1 hb).1)
  have hBdryConn_p :=
    hBdryConnImp_p hChiEq_p (fun v hv hb => ((hVlk_p v hv).2.1 hb).1)
  have hDisk_neg : IsCombDisk2 N (L_half (-1)) :=
    ⟨hNe_m, hNod_m, hC3_m, hMult_m, hVlk_m, hConn_m, hBNe_m, hBdryConn_m, hChiEq_m⟩
  have hDisk_pos : IsCombDisk2 N (L_half 1) :=
    ⟨hNe_p, hNod_p, hC3_p, hMult_p, hVlk_p, hConn_p, hBNe_p, hBdryConn_p, hChiEq_p⟩

  
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd

  have hInj_neg : Function.Injective emb_neg := Fin.castAdd_injective K_sd.n X₀_sd.card

  have hInj_pos : Function.Injective emb_pos := by
    intro w₁ w₂ hEq
    dsimp only [emb_pos, fc1s1EmbPos] at hEq
    by_cases hw₁ : w₁ ∈ X₀_sd <;> by_cases hw₂ : w₂ ∈ X₀_sd
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      exact Subtype.ext_iff.mp (X₀_sd.equivFin.injective (Fin.natAdd_injective _ _ hEq))
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      have hlt := w₂.isLt
      omega
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have hlt := w₁.isLt
      omega
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      exact Fin.castAdd_injective _ _ hEq

  have hPosX_ne_Neg : ∀ w : Fin K_sd.n, emb_pos x ≠ emb_neg w := by
    intro w hEq
    have hv := congrArg Fin.val hEq
    dsimp only [emb_pos, fc1s1EmbPos, emb_neg, fc1s1EmbNeg] at hv
    simp only [hx, ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd] at hv
    have hlt := w.isLt
    omega

  have hNegX_ne_Pos : ∀ w : Fin K_sd.n, emb_neg x ≠ emb_pos w := by
    intro w hEq
    dsimp only [emb_pos, fc1s1EmbPos, emb_neg, fc1s1EmbNeg] at hEq
    by_cases hw : w ∈ X₀_sd
    · simp only [hw, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have hlt := x.isLt
      omega
    · simp only [hw, ↓reduceDIte] at hEq
      have hxw : x = w := Fin.castAdd_injective _ _ hEq
      exact hw (hxw ▸ hx)

  have hMapTet4_finset : ∀ {m : ℕ} (g : Fin K_sd.n → Fin m)
      (t : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m g t
    ext u
    simp [zhTetFinset, fc1iMapTet4]

  have hImgSdiffSing : ∀ {m : ℕ} (g : Fin K_sd.n → Fin m), Function.Injective g →
      ∀ (s : Finset (Fin K_sd.n)) (v : Fin K_sd.n),
        s.image g \ {g v} = (s \ {v}).image g := by
    intro m g hg s v
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w, hws, rfl⟩, hne⟩
      exact ⟨w, ⟨hws, fun h => hne (congrArg g h)⟩, rfl⟩
    · rintro ⟨w, ⟨hws, hwv⟩, rfl⟩
      exact ⟨⟨w, hws, rfl⟩, fun h => hwv (hg h)⟩

  have hLk_neg_eq :
      fc1s1LkTris M_split (emb_neg x) = (L_half (-1)).map (fun s => s.image emb_neg) := by
    dsimp only [fc1s1LkTris, M_split, fc1s1BuildSplitMan, L_half, L_full, P_sign]
    rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.filter_filter]
    dsimp only [Function.comp]
    have hFilt : List.filter
          ((fun t => decide (emb_neg x ∈ zhTetFinset t)) ∘ fc1s1SplitTet K_sd X₀_sd σ_sd)
          K_sd.tets =
        List.filter
          (fun a => decide (∀ u ∈ (zhTetFinset a \ {x}) \ X₀_sd, σ_sd u = -1) &&
            decide (x ∈ zhTetFinset a))
          K_sd.tets := by
      apply List.filter_congr
      intro t ht
      dsimp only [Function.comp_apply]
      rw [hSdiffX (zhTetFinset t), Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases hC : (zhTetFinset t ∩ X₀_sd).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀_sd, σ_sd v = 1
      · have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_pos t := by
          dsimp only [fc1s1SplitTet]
          have hdec : @decide _ (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hC
          rw [hdec]
          rfl
        rw [hSplit, hMapTet4_finset emb_pos t]
        have hNotMem : emb_neg x ∉ (zhTetFinset t).image emb_pos := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro w _ hEq
          exact hNegX_ne_Pos w hEq.symm
        obtain ⟨_, v, hv_sdiff, hσv⟩ := hC
        have hNotAllNeg : ¬ (∀ u ∈ zhTetFinset t \ X₀_sd, σ_sd u = -1) := by
          intro hAll; have := hAll v hv_sdiff; omega
        exact ⟨fun h => (hNotMem h).elim, fun h => (hNotAllNeg h.1).elim⟩
      · have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_neg t := by
          dsimp only [fc1s1SplitTet]
          have hdec : @decide _ (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hC
          rw [hdec]
          rfl
        rw [hSplit, hMapTet4_finset emb_neg t]
        have hMemIff : emb_neg x ∈ (zhTetFinset t).image emb_neg ↔ x ∈ zhTetFinset t := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨w, hwt, hEq⟩ => hInj_neg hEq ▸ hwt, fun hxt => ⟨x, hxt, rfl⟩⟩
        rw [hMemIff]
        constructor
        · intro hxt
          have hNeInt : (zhTetFinset t ∩ X₀_sd).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
          refine ⟨?_, hxt⟩
          rcases hTetSign t ht hNeInt with hneg | hpos
          · exact hneg
          · exfalso
            obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoSub t ht)
            have hv₀_sd : v₀ ∈ zhTetFinset t \ X₀_sd := Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩
            exact hC ⟨hNeInt, v₀, hv₀_sd, hpos v₀ hv₀_sd⟩
        · exact And.right
    rw [hFilt]
    apply List.map_congr_left
    intro t ht_filt
    dsimp only [Function.comp_apply]
    obtain ⟨ht, hdec⟩ := List.mem_filter.mp ht_filt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
    have hNotC : ¬ ((zhTetFinset t ∩ X₀_sd).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀_sd, σ_sd v = 1) := by
      rintro ⟨_, v, hv_sd, hσv⟩
      rw [hSdiffX (zhTetFinset t)] at hdec
      have := hdec.1 v hv_sd
      omega
    have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_neg t := by
      dsimp only [fc1s1SplitTet]
      have hdecC : @decide _ (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hNotC
      rw [hdecC]
      rfl
    rw [hSplit, hMapTet4_finset emb_neg t, hImgSdiffSing emb_neg hInj_neg (zhTetFinset t) x]

  have hLk_pos_eq :
      fc1s1LkTris M_split (emb_pos x) = (L_half 1).map (fun s => s.image emb_pos) := by
    dsimp only [fc1s1LkTris, M_split, fc1s1BuildSplitMan, L_half, L_full, P_sign]
    rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.filter_filter]
    dsimp only [Function.comp]
    have hFilt : List.filter
          ((fun t => decide (emb_pos x ∈ zhTetFinset t)) ∘ fc1s1SplitTet K_sd X₀_sd σ_sd)
          K_sd.tets =
        List.filter
          (fun a => decide (∀ u ∈ (zhTetFinset a \ {x}) \ X₀_sd, σ_sd u = 1) &&
            decide (x ∈ zhTetFinset a))
          K_sd.tets := by
      apply List.filter_congr
      intro t ht
      dsimp only [Function.comp_apply]
      rw [hSdiffX (zhTetFinset t), Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases hC : (zhTetFinset t ∩ X₀_sd).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀_sd, σ_sd v = 1
      · have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_pos t := by
          dsimp only [fc1s1SplitTet]
          have hdec : @decide _ (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hC
          rw [hdec]
          rfl
        rw [hSplit, hMapTet4_finset emb_pos t]
        have hMemIff : emb_pos x ∈ (zhTetFinset t).image emb_pos ↔ x ∈ zhTetFinset t := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨w, hwt, hEq⟩ => hInj_pos hEq ▸ hwt, fun hxt => ⟨x, hxt, rfl⟩⟩
        rw [hMemIff]
        obtain ⟨hNeInt, v, hv_sd, hσv⟩ := hC
        have hAllPos : ∀ u ∈ zhTetFinset t \ X₀_sd, σ_sd u = 1 := by
          rcases hTetSign t ht hNeInt with hneg | hpos
          · have := hneg v hv_sd; omega
          · exact hpos
        exact ⟨fun hxt => ⟨hAllPos, hxt⟩, And.right⟩
      · have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_neg t := by
          dsimp only [fc1s1SplitTet]
          have hdec : @decide _ (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hC
          rw [hdec]
          rfl
        rw [hSplit, hMapTet4_finset emb_neg t]
        have hNotMem : emb_pos x ∉ (zhTetFinset t).image emb_neg := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro w _ hEq
          exact hPosX_ne_Neg w hEq.symm
        constructor
        · intro h; exact (hNotMem h).elim
        · rintro ⟨hAllPos, hxt⟩
          exfalso
          obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoSub t ht)
          have hv₀_sd : v₀ ∈ zhTetFinset t \ X₀_sd := Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩
          exact hC ⟨⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩, v₀, hv₀_sd, hAllPos v₀ hv₀_sd⟩
    rw [hFilt]
    apply List.map_congr_left
    intro t ht_filt
    dsimp only [Function.comp_apply]
    obtain ⟨ht, hdec⟩ := List.mem_filter.mp ht_filt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
    rw [hSdiffX (zhTetFinset t)] at hdec
    obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoSub t ht)
    have hv₀_sd : v₀ ∈ zhTetFinset t \ X₀_sd := Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩
    have hC : (zhTetFinset t ∩ X₀_sd).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀_sd, σ_sd v = 1 :=
      ⟨⟨x, Finset.mem_inter.mpr ⟨hdec.2, hx⟩⟩, v₀, hv₀_sd, hdec.1 v₀ hv₀_sd⟩
    have hSplit : fc1s1SplitTet K_sd X₀_sd σ_sd t = fc1iMapTet4 emb_pos t := by
      dsimp only [fc1s1SplitTet]
      have hdecC : @decide _ (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hC
      rw [hdecC]
      rfl
    rw [hSplit, hMapTet4_finset emb_pos t, hImgSdiffSing emb_pos hInj_pos (zhTetFinset t) x]

  rw [hLk_neg_eq, hLk_pos_eq]
  exact ⟨(hRelabel N M_split.n (L_half (-1)) emb_neg hInj_neg hDisk_neg).1,
    (hRelabel N M_split.n (L_half 1) emb_pos hInj_pos hDisk_pos).1⟩


theorem cut2sh_split_bdry_carrier_and_comp_sd1_bridge : ∀ (K K_sd : ZHCombMan3)
      (X₀ : Finset (Fin K.n))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (sOf : Fin K_sd.n → Finset (Fin K.n))
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let tris_neg := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg)
      let tris_pos := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos)
      Function.Injective sOf →
      (∀ u ∈ X₀_sd, (sOf u).Nonempty ∧ sOf u ⊆ X₀) →
      (∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ f ∈ fc1SurfTris K X₀, s ⊆ f) → ∃ u ∈ X₀_sd, sOf u = s) →
      (∀ F : Finset (Fin K_sd.n),
        F ∈ fc1SurfTris K_sd X₀_sd ↔
          ∃ f ∈ fc1SurfTris K X₀, ∃ x₀ x₁ x₂ : Fin K.n,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F.image sOf = {{x₀}, {x₀, x₁}, f}) →
      (∀ C ∈ fc1SurfComps K X₀,
        C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
        C_sd_of C ⊆ X₀_sd ∧
        ∀ u ∈ X₀_sd, u ∈ C_sd_of C ↔ sOf u ⊆ C) →
      (∀ u ∈ X₀_sd,
        (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) ↔
          ((sOf u).card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), sOf u ⊆ e) ∨
          ((sOf u).card = 2 ∧ sOf u ∈ surf2BdryEdges K.n (fc1SurfTris K X₀))) →
      (let trisX := fc1SurfTris K X₀
       surf2Verts K.n trisX = X₀ ∧
       (∀ e ∈ surf2Edges K.n trisX,
         (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
         (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
       (∀ v ∈ X₀,
         let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         ((∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
           (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
           ∀ u ∈ lkVerts,
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
         ((¬ ∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
           ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) →
      (∀ f' : Finset (Fin M_split.n),
        (f' ∈ tris_neg ∨ f' ∈ tris_pos) → M_split.isBdryFace f') →
      (∀ f' : Finset (Fin M_split.n),
        M_split.isBdryFace f' →
          (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
           (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
             (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos)))) →
      V_bdry_split = @Finset.filter (Fin M_split.n)
        (fun u : Fin M_split.n =>
          ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b)
        (Classical.decPred _) Finset.univ →
      ∀ C ∈ fc1SurfComps K X₀, ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
        let emb_side := if ε = 1 then emb_pos else emb_neg
        let trisC := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))
        let trisC_side := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))).map
          (fun f => f.image emb_side)
        let S_C_side := surf2Carrier M_split.n trisC_side
        let O_B := {z : Fin M_split.n → ℝ |
          1 / 2 < (∑ u ∈ (C_sd_of C).image emb_side, z u) ∧ (∑ u ∈ V_bdry_split, z u) < 1 / 4}
        O_B ∩ M_split.bdryCarrier = {z ∈ S_C_side | (∑ u ∈ V_bdry_split, z u) < 1 / 4} ∧
        ∃ bOf : Finset (Fin K.n) → Fin M_split.n,
          trisC.Nodup ∧
          (∀ f ∈ trisC, f.card = 3) ∧
          Set.InjOn bOf {s : Finset (Fin K.n) | s.Nonempty ∧ ∃ f ∈ trisC, s ⊆ f} ∧
          trisC_side.Nodup ∧
          (∀ T : Finset (Fin M_split.n),
            T ∈ trisC_side ↔
              ∃ f ∈ trisC, ∃ x₀ x₁ x₂ : Fin K.n,
                x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
                f = {x₀, x₁, x₂} ∧
                T = {bOf {x₀}, bOf {x₀, x₁}, bOf f}) ∧
          (∀ e ∈ surf2Edges K.n trisC,
            (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
            (trisC.filter (fun f => decide (e ⊆ f))).length = 2) ∧
          (∀ v ∈ surf2Verts K.n trisC,
            let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts,
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          (∀ s : Finset (Fin K.n),
            s.Nonempty → (∃ f ∈ trisC, s ⊆ f) →
              (bOf s ∈ V_bdry_split ↔ ∃ e ∈ surf2BdryEdges K.n trisC, s ⊆ e)) :=
by
  intro K K_sd X₀ X₀_sd σ_sd sOf C_sd_of V_bdry_split
    M_split emb_neg emb_pos tris_neg tris_pos
    hInj_sOf _hX0sd hSurj_X0sd hTrisSd hComp hBdryVert_sd hSurfLink_K
    hBdry_if hBdry_onlyif hVbdry C hC ε hε
    emb_side trisC trisC_side S_C_side O_B
  
  have hProj_neg : ∀ w : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_neg w) = w := by
    intro w
    simp [emb_neg, fc1s1EmbNeg, fc1s1ProjVert]
  have hProj_pos : ∀ w : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_pos w) = w := by
    intro w
    dsimp only [emb_pos, fc1s1EmbPos, fc1s1ProjVert]
    split_ifs with hw <;> simp
  have hProj_side : ∀ w : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_side w) = w := by
    intro w
    dsimp only [emb_side]
    split_ifs with hε1
    · exact hProj_pos w
    · exact hProj_neg w
  have hInj_neg : Function.Injective emb_neg := Function.LeftInverse.injective hProj_neg
  have hInj_pos : Function.Injective emb_pos := Function.LeftInverse.injective hProj_pos
  have hInj_side : Function.Injective emb_side := Function.LeftInverse.injective hProj_side
  have hDisj_sides : Disjoint (X₀_sd.image emb_neg) (X₀_sd.image emb_pos) := by
    rw [Finset.disjoint_left]
    intro y hy_neg hy_pos
    rcases Finset.mem_image.mp hy_neg with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy_pos with ⟨b, hb, hEq⟩
    have hval_neg : (emb_neg a).val = a.val := by
      simp [emb_neg, fc1s1EmbNeg]
    have hval_pos : (emb_pos b).val = K_sd.n + (X₀_sd.equivFin ⟨b, hb⟩).val := by
      simp [emb_pos, fc1s1EmbPos, hb]
    have hEq_val : (emb_pos b).val = (emb_neg a).val := congrArg Fin.val hEq
    have ha_lt : a.val < K_sd.n := a.isLt
    omega
  have hDisj_img : ∀ {s t : Finset (Fin K_sd.n)} {g : Fin K_sd.n → Fin M_split.n},
      Function.Injective g → Disjoint s t → Disjoint (s.image g) (t.image g) := by
    intro s t g hg hst
    rw [Finset.disjoint_left] at hst ⊢
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨b, hb, hab⟩
    exact hst ha (hg hab ▸ hb)
  
  have hSumOne : ∀ (A B : Finset (Fin (K_sd.n + X₀_sd.card))) (z : Fin M_split.n → ℝ),
      z ∈ zhSimplexCarrier M_split.n A → A ⊆ B → (∑ u ∈ B, z u) = 1 := by
    intro A B z hz hAB
    calc (∑ u ∈ B, z u)
        = ∑ u ∈ Finset.univ, z u := by
          refine Finset.sum_subset (Finset.subset_univ B) ?_
          intro u _ huB
          exact hz.2.2 u (fun huA => huB (hAB huA))
      _ = 1 := hz.2.1
  have hSumZero : ∀ (A B : Finset (Fin (K_sd.n + X₀_sd.card))) (z : Fin M_split.n → ℝ),
      z ∈ zhSimplexCarrier M_split.n A → Disjoint A B → (∑ u ∈ B, z u) = 0 := by
    intro A B z hz hDisj
    refine Finset.sum_eq_zero ?_
    intro u huB
    exact hz.2.2 u (Finset.disjoint_right.mp hDisj huB)
  obtain ⟨hCsd_comp, hCsd_sub, hCsd_iff⟩ := hComp C hC
  obtain ⟨u₀, hu₀_X0sd, hCsd_eq⟩ := Finset.mem_image.mp hCsd_comp
  letI : DecidablePred (fun u =>
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u₀ u) :=
    Classical.decPred _
  letI : DecidablePred (fun u : Fin M_split.n =>
      ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b) :=
    Classical.decPred _
  have hTrisSd_sub : ∀ F ∈ fc1SurfTris K_sd X₀_sd, F ⊆ X₀_sd ∧ F.card = 3 := by
    intro F hF
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hF).1)
  have hComp_disj_sd :
      ∀ F ∈ fc1SurfTris K_sd X₀_sd, ¬ (F ⊆ C_sd_of C) → Disjoint F (C_sd_of C) := by
    intro F hF hNotSub
    rw [Finset.disjoint_left]
    intro w hwF hwC
    apply hNotSub
    intro q hqF
    have hqX0 : q ∈ X₀_sd := (hTrisSd_sub F hF).1 hqF
    rw [← hCsd_eq] at hwC ⊢
    dsimp only [fc1CompVerts] at hwC ⊢
    have hw_rel : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u₀ w :=
      (Finset.mem_filter.mp hwC).2
    have hAdj : fc1SurfAdj (fc1SurfTris K_sd X₀_sd) w q := ⟨F, hF, hwF, hqF⟩
    exact Finset.mem_filter.mpr ⟨hqX0, hw_rel.tail hAdj⟩
  have hInter_OB :
      O_B ∩ M_split.bdryCarrier = {z ∈ S_C_side | (∑ u ∈ V_bdry_split, z u) < 1 / 4} := by
    ext z
    constructor
    · rintro ⟨⟨hz_C, hz_V⟩, ⟨f', hf'_bdry, hz_carr⟩⟩
      refine ⟨?_, hz_V⟩
      rcases hBdry_onlyif f' hf'_bdry with hf'_neg | hf'_pos | ⟨f_b, hf_b, hf'_img⟩
      · rcases List.mem_map.mp hf'_neg with ⟨F, hF, rfl⟩
        rcases hε with hε_neg1 | hε_pos1
        · have hSide : emb_side = emb_neg := by
            dsimp only [emb_side]; exact if_neg (by omega)
          by_cases hFC : F ⊆ C_sd_of C
          · refine ⟨F.image emb_side, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hF, by simpa using hFC⟩, rfl⟩
            · rw [hSide]; exact hz_carr
          · exfalso
            have hDisjF : Disjoint (F.image emb_neg) ((C_sd_of C).image emb_side) := by
              rw [hSide]
              exact hDisj_img hInj_neg (hComp_disj_sd F hF hFC)
            have h0 := hSumZero (F.image emb_neg) ((C_sd_of C).image emb_side) z hz_carr hDisjF
            rw [h0] at hz_C
            norm_num at hz_C
        · exfalso
          have hSide : emb_side = emb_pos := by
            dsimp only [emb_side]; exact if_pos hε_pos1
          have hDisjF : Disjoint (F.image emb_neg) ((C_sd_of C).image emb_side) := by
            rw [hSide]
            exact hDisj_sides.mono (Finset.image_subset_image (hTrisSd_sub F hF).1)
              (Finset.image_subset_image hCsd_sub)
          have h0 := hSumZero (F.image emb_neg) ((C_sd_of C).image emb_side) z hz_carr hDisjF
          rw [h0] at hz_C
          norm_num at hz_C
      · rcases List.mem_map.mp hf'_pos with ⟨F, hF, rfl⟩
        rcases hε with hε_neg1 | hε_pos1
        · exfalso
          have hSide : emb_side = emb_neg := by
            dsimp only [emb_side]; exact if_neg (by omega)
          have hDisjF : Disjoint (F.image emb_pos) ((C_sd_of C).image emb_side) := by
            rw [hSide]
            exact hDisj_sides.symm.mono (Finset.image_subset_image (hTrisSd_sub F hF).1)
              (Finset.image_subset_image hCsd_sub)
          have h0 := hSumZero (F.image emb_pos) ((C_sd_of C).image emb_side) z hz_carr hDisjF
          rw [h0] at hz_C
          norm_num at hz_C
        · have hSide : emb_side = emb_pos := by
            dsimp only [emb_side]; exact if_pos hε_pos1
          by_cases hFC : F ⊆ C_sd_of C
          · refine ⟨F.image emb_side, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hF, by simpa using hFC⟩, rfl⟩
            · rw [hSide]; exact hz_carr
          · exfalso
            have hDisjF : Disjoint (F.image emb_pos) ((C_sd_of C).image emb_side) := by
              rw [hSide]
              exact hDisj_img hInj_pos (hComp_disj_sd F hF hFC)
            have h0 := hSumZero (F.image emb_pos) ((C_sd_of C).image emb_side) z hz_carr hDisjF
            rw [h0] at hz_C
            norm_num at hz_C
      · exfalso
        have hf'_sub : f' ⊆ V_bdry_split := by
          intro u hu
          rw [hVbdry]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, f_b, hf_b, ?_⟩
          rcases hf'_img with rfl | rfl
          · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
            rw [hProj_neg w]
            exact hw
          · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
            rw [hProj_pos w]
            exact hw
        have h1 := hSumOne f' V_bdry_split z hz_carr hf'_sub
        rw [h1] at hz_V
        norm_num at hz_V
    · rintro ⟨⟨f', hf'_mem, hz_carr⟩, hz_V⟩
      rcases List.mem_map.mp hf'_mem with ⟨F, hF_filt, rfl⟩
      rcases List.mem_filter.mp hF_filt with ⟨hF, hFC_dec⟩
      have hFC : F ⊆ C_sd_of C := of_decide_eq_true hFC_dec
      have hSubC : F.image emb_side ⊆ (C_sd_of C).image emb_side :=
        Finset.image_subset_image hFC
      have h1 : (∑ u ∈ (C_sd_of C).image emb_side, z u) = 1 :=
        hSumOne (F.image emb_side) ((C_sd_of C).image emb_side) z hz_carr hSubC
      refine ⟨⟨by rw [h1]; norm_num, hz_V⟩, ⟨F.image emb_side, ?_, hz_carr⟩⟩
      apply hBdry_if
      rcases hε with hε_neg1 | hε_pos1
      · have hSide : emb_side = emb_neg := by
          dsimp only [emb_side]; exact if_neg (by omega)
        left
        rw [hSide]
        exact List.mem_map.mpr ⟨F, hF, rfl⟩
      · have hSide : emb_side = emb_pos := by
          dsimp only [emb_side]; exact if_pos hε_pos1
        right
        rw [hSide]
        exact List.mem_map.mpr ⟨F, hF, rfl⟩
  
  let trisX := fc1SurfTris K X₀
  have hNodup_X : trisX.Nodup := (Finset.nodup_toList _).filter _
  have hNodup_C : trisC.Nodup := hNodup_X.filter _
  have hTrisX_sub : ∀ f ∈ trisX, f ⊆ X₀ ∧ f.card = 3 := by
    intro f hf
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)
  have hCard3_C : ∀ f ∈ trisC, f.card = 3 := by
    intro f hf
    exact (hTrisX_sub f (List.mem_filter.mp hf).1).2
  obtain ⟨v₀, _, hC_eq⟩ := Finset.mem_image.mp hC
  letI : DecidablePred (fun u =>
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K X₀)) v₀ u) :=
    Classical.decPred _
  have hC_sub_X0 : C ⊆ X₀ := by
    intro x hx
    rw [← hC_eq] at hx
    dsimp only [fc1CompVerts] at hx
    exact (Finset.mem_filter.mp hx).1
  have hTouch_K : ∀ f ∈ trisX, ∀ w ∈ f, w ∈ C → f ⊆ C := by
    intro f hf w hwf hwC q hqf
    have hqX0 : q ∈ X₀ := (hTrisX_sub f hf).1 hqf
    rw [← hC_eq] at hwC ⊢
    dsimp only [fc1CompVerts] at hwC ⊢
    have hw_rel : Relation.ReflTransGen (fc1SurfAdj trisX) v₀ w :=
      (Finset.mem_filter.mp hwC).2
    have hAdj : fc1SurfAdj trisX w q := ⟨f, hf, hwf, hqf⟩
    exact Finset.mem_filter.mpr ⟨hqX0, hw_rel.tail hAdj⟩
  have hFiltSet : ∀ s : Finset (Fin K.n), (∃ w ∈ s, w ∈ C) →
      trisC.filter (fun f => decide (s ⊆ f)) = trisX.filter (fun f => decide (s ⊆ f)) := by
    rintro s ⟨w, hws, hwC⟩
    change (trisX.filter (fun f => decide (f ⊆ C))).filter (fun f => decide (s ⊆ f)) =
      trisX.filter (fun f => decide (s ⊆ f))
    rw [List.filter_comm]
    refine List.filter_eq_self.mpr ?_
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfX, hsf_dec⟩
    have hsf : s ⊆ f := of_decide_eq_true hsf_dec
    simpa using hTouch_K f hfX w (hsf hws) hwC
  have hFiltVert : ∀ v ∈ C,
      trisC.filter (fun f => decide (v ∈ f)) = trisX.filter (fun f => decide (v ∈ f)) := by
    intro v hvC
    change (trisX.filter (fun f => decide (f ⊆ C))).filter (fun f => decide (v ∈ f)) =
      trisX.filter (fun f => decide (v ∈ f))
    rw [List.filter_comm]
    refine List.filter_eq_self.mpr ?_
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hfX, hvf_dec⟩
    have hvf : v ∈ f := of_decide_eq_true hvf_dec
    simpa using hTouch_K f hfX v hvf hvC
  have hEdgeMult_C : ∀ e ∈ surf2Edges K.n trisC,
      (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card, f, hfC, hef⟩
    rcases List.mem_filter.mp hfC with ⟨hfX, hfC_dec⟩
    have hf_sub : f ⊆ C := of_decide_eq_true hfC_dec
    have he_X : e ∈ surf2Edges K.n trisX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f, hfX, hef⟩
    obtain ⟨w, hwe⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
    rw [hFiltSet e ⟨w, hwe, hf_sub (hef hwe)⟩]
    exact hSurfLink_K.2.1 e he_X
  have hBdryEdgeTouch : ∀ e : Finset (Fin K.n), (∃ w ∈ e, w ∈ C) →
      (e ∈ surf2BdryEdges K.n trisX ↔ e ∈ surf2BdryEdges K.n trisC) := by
    intro e ⟨w, hwe, hwC⟩
    constructor
    · intro heB
      rcases Finset.mem_filter.mp heB with ⟨heE, hlen⟩
      rcases (Finset.mem_filter.mp heE).2 with ⟨he_card, f, hfX, hef⟩
      have hf_sub : f ⊆ C := hTouch_K f hfX w (hef hwe) hwC
      have hfC : f ∈ trisC := List.mem_filter.mpr ⟨hfX, by simpa using hf_sub⟩
      have heE_C : e ∈ surf2Edges K.n trisC :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f, hfC, hef⟩
      refine Finset.mem_filter.mpr ⟨heE_C, ?_⟩
      rwa [hFiltSet e ⟨w, hwe, hwC⟩]
    · intro heB
      rcases Finset.mem_filter.mp heB with ⟨heE, hlen⟩
      rcases (Finset.mem_filter.mp heE).2 with ⟨he_card, f, hfC, hef⟩
      have hfX : f ∈ trisX := (List.mem_filter.mp hfC).1
      have heE_X : e ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f, hfX, hef⟩
      refine Finset.mem_filter.mpr ⟨heE_X, ?_⟩
      rwa [← hFiltSet e ⟨w, hwe, hwC⟩]
  have hVertLk_C : ∀ v ∈ surf2Verts K.n trisC,
      let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨f, hfC, hvf⟩
    have hf_sub : f ⊆ C := of_decide_eq_true (List.mem_filter.mp hfC).2
    have hvC : v ∈ C := hf_sub hvf
    have hvX0 : v ∈ X₀ := hC_sub_X0 hvC
    have hVBdry_iff : (∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e) ↔
        (∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) := by
      constructor
      · rintro ⟨e, heC, hve⟩
        exact ⟨e, (hBdryEdgeTouch e ⟨v, hve, hvC⟩).mpr heC, hve⟩
      · rintro ⟨e, heX, hve⟩
        exact ⟨e, (hBdryEdgeTouch e ⟨v, hve, hvC⟩).mp heX, hve⟩
    have hLkX := hSurfLink_K.2.2 v hvX0
    dsimp only at hLkX ⊢
    rw [hFiltVert v hvC, hVBdry_iff]
    exact hLkX
  
  let bOf : Finset (Fin K.n) → Fin M_split.n := fun s =>
    @dite _ (∃ u ∈ X₀_sd, sOf u = s) (Classical.propDecidable _)
      (fun h => emb_side (Classical.choose h))
      (fun _ => emb_side u₀)
  have hbOf_sOf : ∀ u ∈ X₀_sd, bOf (sOf u) = emb_side u := by
    intro u hu
    have hEx : ∃ u' ∈ X₀_sd, sOf u' = sOf u := ⟨u, hu, rfl⟩
    have hEq : bOf (sOf u) = emb_side (Classical.choose hEx) :=
      @dif_pos (∃ u' ∈ X₀_sd, sOf u' = sOf u) (Classical.propDecidable _) hEx _ _ _
    rw [hEq]
    exact congrArg emb_side (hInj_sOf (Classical.choose_spec hEx).2)
  have hLift_SC : ∀ s : Finset (Fin K.n),
      s.Nonempty → (∃ f ∈ trisC, s ⊆ f) →
      ∃ u ∈ X₀_sd, u ∈ C_sd_of C ∧ sOf u = s ∧ bOf s = emb_side u := by
    rintro s hs_ne ⟨f, hfC, hsf⟩
    rcases List.mem_filter.mp hfC with ⟨hfX, hfC_dec⟩
    have hf_sub : f ⊆ C := of_decide_eq_true hfC_dec
    obtain ⟨u, hu_X0sd, hu_eq⟩ := hSurj_X0sd s hs_ne ⟨f, hfX, hsf⟩
    have hu_Csd : u ∈ C_sd_of C :=
      (hCsd_iff u hu_X0sd).mpr (hu_eq.symm ▸ hsf.trans hf_sub)
    have hb_eq : bOf s = emb_side u := hu_eq ▸ hbOf_sOf u hu_X0sd
    exact ⟨u, hu_X0sd, hu_Csd, hu_eq, hb_eq⟩
  have hInj_bOf : Set.InjOn bOf {s : Finset (Fin K.n) | s.Nonempty ∧ ∃ f ∈ trisC, s ⊆ f} := by
    rintro s₁ ⟨hs₁_ne, hf₁⟩ s₂ ⟨hs₂_ne, hf₂⟩ hEq
    obtain ⟨u₁, _, _, hu₁_s, hu₁_b⟩ := hLift_SC s₁ hs₁_ne hf₁
    obtain ⟨u₂, _, _, hu₂_s, hu₂_b⟩ := hLift_SC s₂ hs₂_ne hf₂
    have hu_eq : u₁ = u₂ := hInj_side (hu₁_b.symm.trans (hEq.trans hu₂_b))
    exact hu₁_s.symm.trans (congrArg sOf hu_eq |>.trans hu₂_s)
  have hNodup_side : trisC_side.Nodup :=
    (((Finset.nodup_toList _).filter _).filter _).map (Finset.image_injective hInj_side)
  have hMem_side : ∀ T : Finset (Fin M_split.n),
      T ∈ trisC_side ↔
        ∃ f ∈ trisC, ∃ x₀ x₁ x₂ : Fin K.n,
          x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
          f = {x₀, x₁, x₂} ∧
          T = {bOf {x₀}, bOf {x₀, x₁}, bOf f} := by
    intro T
    constructor
    · intro hT
      rcases List.mem_map.mp hT with ⟨F, hF_filt, rfl⟩
      rcases List.mem_filter.mp hF_filt with ⟨hF, hFC_dec⟩
      have hFC : F ⊆ C_sd_of C := of_decide_eq_true hFC_dec
      obtain ⟨f, hfX, x₀, x₁, x₂, h01, h02, h12, hf_eq, hImg⟩ := (hTrisSd F).mp hF
      have hf_in_img : f ∈ F.image sOf := by
        rw [hImg]
        simp
      rcases Finset.mem_image.mp hf_in_img with ⟨u_f, hu_f_F, hu_f_eq⟩
      have hu_f_Csd : u_f ∈ C_sd_of C := hFC hu_f_F
      have hu_f_X0sd : u_f ∈ X₀_sd := hCsd_sub hu_f_Csd
      have hf_sub_C : f ⊆ C := hu_f_eq ▸ (hCsd_iff u_f hu_f_X0sd).mp hu_f_Csd
      have hfC : f ∈ trisC := List.mem_filter.mpr ⟨hfX, by simpa using hf_sub_C⟩
      have hT_eq : F.image emb_side = {bOf {x₀}, bOf {x₀, x₁}, bOf f} := by
        have hCongr : F.image emb_side = F.image (bOf ∘ sOf) := by
          refine Finset.image_congr ?_
          intro u hu
          exact (hbOf_sOf u (hCsd_sub (hFC hu))).symm
        rw [hCongr, ← Finset.image_image, hImg]
        simp only [Finset.image_insert, Finset.image_singleton]
        rfl
      exact ⟨f, hfC, x₀, x₁, x₂, h01, h02, h12, hf_eq, hT_eq⟩
    · rintro ⟨f, hfC, x₀, x₁, x₂, h01, h02, h12, hf_eq, rfl⟩
      have hfX : f ∈ trisX := (List.mem_filter.mp hfC).1
      have hs1_sub : ({x₀} : Finset (Fin K.n)) ⊆ f := by
        rw [hf_eq]; intro z hz; simp at hz ⊢; left; exact hz
      have hs2_sub : ({x₀, x₁} : Finset (Fin K.n)) ⊆ f := by
        rw [hf_eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl <;> simp
      have hs3_ne : f.Nonempty := by rw [hf_eq]; exact ⟨x₀, by simp⟩
      obtain ⟨u₁, _, hu₁_C, hu₁_s, hu₁_b⟩ :=
        hLift_SC {x₀} (Finset.singleton_nonempty x₀) ⟨f, hfC, hs1_sub⟩
      obtain ⟨u₂, _, hu₂_C, hu₂_s, hu₂_b⟩ :=
        hLift_SC {x₀, x₁} ⟨x₀, by simp⟩ ⟨f, hfC, hs2_sub⟩
      obtain ⟨u₃, _, hu₃_C, hu₃_s, hu₃_b⟩ :=
        hLift_SC f hs3_ne ⟨f, hfC, Finset.Subset.rfl⟩
      let F : Finset (Fin K_sd.n) := {u₁, u₂, u₃}
      have hF_sub : F ⊆ C_sd_of C := by
        intro u hu
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hF_img_sOf : F.image sOf = {{x₀}, {x₀, x₁}, f} := by
        simp only [F, Finset.image_insert, Finset.image_singleton, hu₁_s, hu₂_s, hu₃_s]
      have hF_mem : F ∈ fc1SurfTris K_sd X₀_sd :=
        (hTrisSd F).mpr ⟨f, hfX, x₀, x₁, x₂, h01, h02, h12, hf_eq, hF_img_sOf⟩
      have hF_filt : F ∈ (fc1SurfTris K_sd X₀_sd).filter (fun g => decide (g ⊆ C_sd_of C)) :=
        List.mem_filter.mpr ⟨hF_mem, by simpa using hF_sub⟩
      have hF_img_emb : F.image emb_side = {bOf {x₀}, bOf {x₀, x₁}, bOf f} := by
        simp only [F, Finset.image_insert, Finset.image_singleton, hu₁_b, hu₂_b, hu₃_b]
        rfl
      exact List.mem_map.mpr ⟨F, hF_filt, hF_img_emb⟩
  have hBdry_bOf : ∀ s : Finset (Fin K.n),
      s.Nonempty → (∃ f ∈ trisC, s ⊆ f) →
        (bOf s ∈ V_bdry_split ↔ ∃ e ∈ surf2BdryEdges K.n trisC, s ⊆ e) := by
    intro s hs_ne hEx
    rcases hEx with ⟨f, hfC, hsf⟩
    have hf_sub : f ⊆ C := of_decide_eq_true (List.mem_filter.mp hfC).2
    have hsC : s ⊆ C := hsf.trans hf_sub
    obtain ⟨w, hws⟩ := hs_ne
    have hwC : w ∈ C := hsC hws
    obtain ⟨u, hu_X0sd, _, hu_s, hu_b⟩ := hLift_SC s ⟨w, hws⟩ ⟨f, hfC, hsf⟩
    have hV_iff : bOf s ∈ V_bdry_split ↔
        ((s.card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n trisX, s ⊆ e) ∨
         (s.card = 2 ∧ s ∈ surf2BdryEdges K.n trisX)) := by
      rw [hu_b, hVbdry]
      constructor
      · intro hMem
        have hExFb := (Finset.mem_filter.mp hMem).2
        rw [hProj_side u] at hExFb
        have hDisj := (hBdryVert_sd u hu_X0sd).mp hExFb
        rwa [hu_s] at hDisj
      · intro hDisj
        rw [← hu_s] at hDisj
        have hExFb := (hBdryVert_sd u hu_X0sd).mpr hDisj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [hProj_side u]
    have hX_iff :
        (((s.card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n trisX, s ⊆ e) ∨
          (s.card = 2 ∧ s ∈ surf2BdryEdges K.n trisX)) ↔
         ∃ e ∈ surf2BdryEdges K.n trisX, s ⊆ e) := by
      constructor
      · rintro (⟨_, e, he, hse⟩ | ⟨_, hsB⟩)
        · exact ⟨e, he, hse⟩
        · exact ⟨s, hsB, Finset.Subset.rfl⟩
      · rintro ⟨e, heB, hse⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heB).1).2.1
        have hs_ge1 : 1 ≤ s.card := Finset.one_le_card.mpr ⟨w, hws⟩
        have hs_le2 : s.card ≤ 2 := he_card ▸ Finset.card_le_card hse
        have h12 : s.card = 1 ∨ s.card = 2 := by omega
        rcases h12 with h1 | h2
        · exact Or.inl ⟨h1, e, heB, hse⟩
        · have hs_eq : s = e := Finset.eq_of_subset_of_card_le hse (by omega)
          exact Or.inr ⟨h2, hs_eq ▸ heB⟩
    have hXC_iff :
        (∃ e ∈ surf2BdryEdges K.n trisX, s ⊆ e) ↔
        (∃ e ∈ surf2BdryEdges K.n trisC, s ⊆ e) := by
      constructor
      · rintro ⟨e, heX, hse⟩
        exact ⟨e, (hBdryEdgeTouch e ⟨w, hse hws, hwC⟩).mp heX, hse⟩
      · rintro ⟨e, heC, hse⟩
        exact ⟨e, (hBdryEdgeTouch e ⟨w, hse hws, hwC⟩).mpr heC, hse⟩
    exact hV_iff.trans (hX_iff.trans hXC_iff)
  exact ⟨hInter_OB, bOf, hNodup_C, hCard3_C, hInj_bOf, hNodup_side, hMem_side,
    hEdgeMult_C, hVertLk_C, hBdry_bOf⟩


theorem cut2sh_surf2_bdry_vert_link_path_and_sd1_fan : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    ∀ (N M : ℕ)
      (tris : List (Finset (Fin N)))
      (bOf : Finset (Fin N) → Fin M)
      (tris_sd : List (Finset (Fin M)))
      (V_bdry : Finset (Fin M)),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      Set.InjOn bOf {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f} →
      tris_sd.Nodup →
      (∀ T : Finset (Fin M),
        T ∈ tris_sd ↔
          ∃ f ∈ tris, ∃ x₀ x₁ x₂ : Fin N,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            T = {bOf {x₀}, bOf {x₀, x₁}, bOf f}) →
      (∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ surf2Verts N tris,
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      (∀ s : Finset (Fin N),
        s.Nonempty → (∃ f ∈ tris, s ⊆ f) →
          (bOf s ∈ V_bdry ↔ ∃ e ∈ surf2BdryEdges N tris, s ⊆ e)) →
      let V_verts := surf2Verts N tris
      let B_verts := V_verts.filter (fun v => ∃ e ∈ surf2BdryEdges N tris, v ∈ e)
      ∃ W_of : Fin N → List (Fin M),
        (∀ T ∈ tris_sd, ∃ v ∈ V_verts, bOf {v} ∈ T) ∧
        (∀ T ∈ tris_sd, ∀ v ∈ V_verts, v ∉ B_verts → bOf {v} ∈ T → Disjoint T V_bdry) ∧
        (∀ v ∈ B_verts,
          let W := W_of v
          let u_v := bOf {v}
          let starTris := (List.finRange (W.length - 1)).map (fun j =>
            ({u_v,
              W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
              W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
          3 ≤ W.length ∧
          W.Nodup ∧
          u_v ∉ W ∧
          u_v ∈ V_bdry ∧
          (∀ r : Fin W.length, W[r.val]'r.isLt ∈ V_bdry ↔ (r.val = 0 ∨ r.val = W.length - 1)) ∧
          (∀ T : Finset (Fin M), (T ∈ tris_sd ∧ u_v ∈ T) ↔ T ∈ starTris)) ∧
        (∀ T₁ ∈ tris_sd, ∀ T₂ ∈ tris_sd, ∀ v₁ ∈ V_verts, ∀ v₂ ∈ V_verts,
          v₁ ≠ v₂ → bOf {v₁} ∈ T₁ → bOf {v₂} ∈ T₂ →
          bOf {v₁} ∉ T₂ ∧ bOf {v₂} ∉ T₁ ∧
          (Disjoint (T₁ ∩ T₂) V_bdry ∨
           (v₁ ∈ B_verts ∧ v₂ ∈ B_verts ∧
            ∃ q_end q_adj : Fin M,
              q_end ≠ q_adj ∧
              T₁ ∩ T₂ = {q_end, q_adj} ∧
              ((∃ h0 : 0 < (W_of v₁).length, ∃ h1 : 1 < (W_of v₁).length,
                  (W_of v₁)[0]'h0 = q_end ∧ (W_of v₁)[1]'h1 = q_adj) ∨
               (∃ hL1 : (W_of v₁).length - 1 < (W_of v₁).length,
                ∃ hL2 : (W_of v₁).length - 2 < (W_of v₁).length,
                  (W_of v₁)[(W_of v₁).length - 1]'hL1 = q_end ∧
                  (W_of v₁)[(W_of v₁).length - 2]'hL2 = q_adj)) ∧
              ((∃ h0 : 0 < (W_of v₂).length, ∃ h1 : 1 < (W_of v₂).length,
                  (W_of v₂)[0]'h0 = q_end ∧ (W_of v₂)[1]'h1 = q_adj) ∨
               (∃ hL1 : (W_of v₂).length - 1 < (W_of v₂).length,
                ∃ hL2 : (W_of v₂).length - 2 < (W_of v₂).length,
                  (W_of v₂)[(W_of v₂).length - 1]'hL1 = q_end ∧
                  (W_of v₂)[(W_of v₂).length - 2]'hL2 = q_adj))))) :=
by
  intro hCycle N M tris bOf tris_sd V_bdry
    hNodup hCard3 hInj _hNodup_sd hMem_sd _hEdgeMult hVertLk hBdry_bOf
    V_verts B_verts
  
  let D : Set (Finset (Fin N)) := {s : Finset (Fin N) | s.Nonempty ∧ ∃ f ∈ tris, s ⊆ f}
  have hVertInD : ∀ v ∈ V_verts, ({v} : Finset (Fin N)) ∈ D := by
    intro v hv
    obtain ⟨_, f, hf, hvf⟩ := Finset.mem_filter.mp hv
    exact ⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩
  have hFlagInD : ∀ {f : Finset (Fin N)} {x₀ x₁ x₂ : Fin N},
      f ∈ tris → f = {x₀, x₁, x₂} →
      ({x₀} : Finset (Fin N)) ∈ D ∧ ({x₀, x₁} : Finset (Fin N)) ∈ D ∧ f ∈ D := by
    intro f x₀ x₁ x₂ hf hfeq
    refine ⟨⟨Finset.singleton_nonempty x₀, f, hf, ?_⟩,
      ⟨⟨x₀, by simp⟩, f, hf, ?_⟩,
      ⟨by rw [hfeq]; exact ⟨x₀, by simp⟩, f, hf, Finset.Subset.refl _⟩⟩
    · rw [hfeq]; exact Finset.singleton_subset_iff.mpr (by simp)
    · rw [hfeq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl <;> simp
  have hCardNeBOf : ∀ {s₁ s₂ : Finset (Fin N)},
      s₁ ∈ D → s₂ ∈ D → s₁.card ≠ s₂.card → bOf s₁ ≠ bOf s₂ := by
    intro s₁ s₂ hs₁ hs₂ hne hEq
    exact hne (congrArg Finset.card (hInj hs₁ hs₂ hEq))
  have hPinVert : ∀ {v x₀ x₁ x₂ : Fin N} {f : Finset (Fin N)},
      v ∈ V_verts → f ∈ tris → x₀ ≠ x₁ → f = {x₀, x₁, x₂} →
      bOf {v} ∈ ({bOf {x₀}, bOf {x₀, x₁}, bOf f} : Finset (Fin M)) → v = x₀ := by
    intro v x₀ x₁ x₂ f hv hf hx₀₁ hfeq hmem
    have hdv : ({v} : Finset (Fin N)) ∈ D := hVertInD v hv
    obtain ⟨hd1, hd2, hd3⟩ := hFlagInD hf hfeq
    have hcv : ({v} : Finset (Fin N)).card = 1 := Finset.card_singleton v
    have hc2 : ({x₀, x₁} : Finset (Fin N)).card = 2 := Finset.card_pair hx₀₁
    have hc3 : f.card = 3 := hCard3 f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact Finset.singleton_injective (hInj hdv hd1 h1)
    · exact absurd h2 (hCardNeBOf hdv hd2 (by omega))
    · exact absurd h3 (hCardNeBOf hdv hd3 (by omega))
  have hTriNotBdry : ∀ f ∈ tris, bOf f ∉ V_bdry := by
    intro f hf hmem
    have hcf : f.card = 3 := hCard3 f hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he_bdry, hsub⟩ := (hBdry_bOf f hf_ne ⟨f, hf, Finset.Subset.refl _⟩).mp hmem
    have he_c2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
    have hle : f.card ≤ e.card := Finset.card_le_card hsub
    omega
  
  have hPathWalk : ∀ (lkEdges : List (Finset (Fin N))),
      let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      lkEdges.Nodup →
      (∀ s ∈ lkEdges, s.card = 2) →
      IsSimpleGraphConn lkVerts lkEdges →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
      (∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
      ∃ W : List (Fin N),
        2 ≤ W.length ∧
        W.Nodup ∧
        (∀ u : Fin N, u ∈ W ↔ u ∈ lkVerts) ∧
        (∀ r : Fin W.length,
          (lkEdges.filter (fun s => decide (W[r.val]'r.isLt ∈ s))).length = 1 ↔
            (r.val = 0 ∨ r.val = W.length - 1)) ∧
        (∀ s : Finset (Fin N),
          s ∈ lkEdges ↔
            ∃ j : Fin (W.length - 1),
              s = {W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
                   W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)}) := by
    intro lkEdges lkVerts hlk_nd hlk_c2 hlk_conn hlk_d1 hlk_d12
    let E_lk : Finset (Finset (Fin N)) := lkEdges.toFinset
    have hDeg_eq : ∀ u : Fin N,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (E_lk.filter (fun s => u ∈ s)).card := by
      intro u
      rw [← List.toFinset_card_of_nodup (hlk_nd.filter _)]
      congr 1
      ext s
      simp [E_lk]
    obtain ⟨a, b, hab, hD1_eq⟩ := Finset.card_eq_two.mp hlk_d1
    have ha_D1 : a ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [hD1_eq]; exact Finset.mem_insert_self a {b}
    have hb_D1 : b ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [hD1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    obtain ⟨ha_V, ha_len⟩ := Finset.mem_filter.mp ha_D1
    obtain ⟨hb_V, hb_len⟩ := Finset.mem_filter.mp hb_D1
    have ha_deg : (E_lk.filter (fun s => a ∈ s)).card = 1 := (hDeg_eq a).symm.trans ha_len
    have hb_deg : (E_lk.filter (fun s => b ∈ s)).card = 1 := (hDeg_eq b).symm.trans hb_len
    have hDeg1_iff : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔ (u = a ∨ u = b) := by
      intro u hu
      have hmem : u ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
          (u = a ∨ u = b) := by
        rw [hD1_eq]
        simp
      rw [Finset.mem_filter] at hmem
      exact ⟨fun h => hmem.mp ⟨hu, h⟩, fun h => (hmem.mpr h).2⟩
    have hDeg2_other : ∀ u ∈ lkVerts, u ≠ a → u ≠ b → (E_lk.filter (fun s => u ∈ s)).card = 2 := by
      intro u hu hua hub
      rw [← hDeg_eq u]
      rcases hlk_d12 u hu with h1 | h2
      · exfalso
        rcases (hDeg1_iff u hu).mp h1 with rfl | rfl
        · exact hua rfl
        · exact hub rfl
      · exact h2
    let ω : Fin (N + 1) := Fin.last N
    let a' : Fin (N + 1) := a.castSucc
    let b' : Fin (N + 1) := b.castSucc
    have ha'b' : a' ≠ b' := fun h => hab (Fin.castSucc_injective N h)
    have ha'ω : a' ≠ ω := Fin.castSucc_ne_last a
    have hb'ω : b' ≠ ω := Fin.castSucc_ne_last b
    let E_base : Finset (Finset (Fin (N + 1))) := E_lk.image (fun s => s.image Fin.castSucc)
    let E_apex : Finset (Finset (Fin (N + 1))) := {{a', ω}, {b', ω}}
    let E_c : Finset (Finset (Fin (N + 1))) := E_base ∪ E_apex
    let V_c : Finset (Fin (N + 1)) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
    have hω_not_base : ∀ e ∈ E_base, ω ∉ e := by
      intro e he hωe
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨u, _, huω⟩ := Finset.mem_image.mp hωe
      exact Fin.castSucc_ne_last u huω
    have hω_in_apex : ∀ e ∈ E_apex, ω ∈ e := by
      intro e he
      simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
    have hDisj_ba : Disjoint E_base E_apex :=
      Finset.disjoint_left.mpr (fun e hb ha => hω_not_base e hb (hω_in_apex e ha))
    have hEc_ne : E_c.Nonempty :=
      ⟨{a', ω}, Finset.mem_union_right _ (by simp [E_apex])⟩
    have hEc_card2 : ∀ e ∈ E_c, e.card = 2 := by
      intro e he
      rcases Finset.mem_union.mp he with hb | ha
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.card_image_of_injective s (Fin.castSucc_injective N)]
        exact hlk_c2 s (List.mem_toFinset.mp hs)
      · simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.card_pair ha'ω
        · exact Finset.card_pair hb'ω
    have hVc_iff : ∀ x : Fin (N + 1), x ∈ V_c ↔ (x = ω ∨ ∃ u ∈ lkVerts, u.castSucc = x) := by
      intro x
      simp only [V_c, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, hxe⟩
        rcases Finset.mem_union.mp he with hb | ha
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hxe
          exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_toFinset.mp hs, hus⟩, rfl⟩
        · simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · rcases Finset.mem_insert.mp hxe with rfl | hxω
            · exact Or.inr ⟨a, ha_V, rfl⟩
            · exact Or.inl (Finset.mem_singleton.mp hxω)
          · rcases Finset.mem_insert.mp hxe with rfl | hxω
            · exact Or.inr ⟨b, hb_V, rfl⟩
            · exact Or.inl (Finset.mem_singleton.mp hxω)
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact ⟨{a', ω}, Finset.mem_union_right _ (by simp [E_apex]), by simp⟩
        · obtain ⟨_, s, hs, hus⟩ := Finset.mem_filter.mp hu
          refine ⟨s.image Fin.castSucc, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr hs, rfl⟩), ?_⟩
          exact Finset.mem_image_of_mem Fin.castSucc hus
    have hEc_conn : ∀ x ∈ V_c, ∀ y ∈ V_c,
        Relation.ReflTransGen (fun p q => ∃ e ∈ E_c, p ∈ e ∧ q ∈ e) x y := by
      let R_c := fun p q : Fin (N + 1) => ∃ e ∈ E_c, p ∈ e ∧ q ∈ e
      have hSym_rtg : ∀ {p q : Fin (N + 1)},
          Relation.ReflTransGen R_c p q → Relation.ReflTransGen R_c q p := by
        intro p q h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨e, he, h2, h1⟩ ih
      have hLift : ∀ {u v : Fin N},
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) u v →
          Relation.ReflTransGen R_c u.castSucc v.castSucc := by
        intro u v h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, hp, hq⟩
          refine ih.tail ⟨s.image Fin.castSucc,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr hs, rfl⟩),
            Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
      have hToω : ∀ x ∈ V_c, Relation.ReflTransGen R_c x ω := by
        intro x hx
        rcases (hVc_iff x).mp hx with rfl | ⟨u, hu, rfl⟩
        · exact .refl
        · exact (hLift (hlk_conn.2 u hu a ha_V)).tail
            ⟨{a', ω}, Finset.mem_union_right _ (by simp [E_apex]), by simp [a'], by simp⟩
      intro x hx y hy
      exact (hToω x hx).trans (hSym_rtg (hToω y hy))
    have hEc_reg : ∀ x ∈ V_c, (E_c.filter (fun e => x ∈ e)).card = 2 := by
      intro x hx
      have hSplit : (E_c.filter (fun e => x ∈ e)).card =
          (E_base.filter (fun e => x ∈ e)).card + (E_apex.filter (fun e => x ∈ e)).card := by
        dsimp only [E_c]
        rw [Finset.filter_union]
        exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDisj_ba)
      rw [hSplit]
      rcases (hVc_iff x).mp hx with rfl | ⟨u, hu, rfl⟩
      · have hB0 : E_base.filter (fun e => ω ∈ e) = ∅ :=
          Finset.filter_eq_empty_iff.mpr hω_not_base
        have hA2 : E_apex.filter (fun e => ω ∈ e) = E_apex :=
          Finset.filter_eq_self.mpr hω_in_apex
        have hPairNe : ({a', ω} : Finset (Fin (N + 1))) ≠ {b', ω} := by
          intro hEq
          have hm : a' ∈ ({a', ω} : Finset (Fin (N + 1))) := by simp
          rw [hEq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact ha'b' h1
          · exact ha'ω h2
        rw [hB0, hA2, Finset.card_empty, Finset.card_pair hPairNe]
      · have hBaseCard : (E_base.filter (fun e => u.castSucc ∈ e)).card =
            (E_lk.filter (fun s => u ∈ s)).card := by
          have hEqImg : E_base.filter (fun e => u.castSucc ∈ e) =
              (E_lk.filter (fun s => u ∈ s)).image (fun s => s.image Fin.castSucc) := by
            ext e
            simp only [E_base, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨s, hs, rfl⟩, hue⟩
              have hus : u ∈ s :=
                (Function.Injective.mem_finset_image (Fin.castSucc_injective N)).mp hue
              exact ⟨s, ⟨hs, hus⟩, rfl⟩
            · rintro ⟨s, ⟨hs, hus⟩, rfl⟩
              exact ⟨⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hus⟩
          rw [hEqImg]
          exact Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective N))
        rw [hBaseCard]
        have hu_ne_ω : u.castSucc ≠ ω := Fin.castSucc_ne_last u
        by_cases hua : u = a
        · subst hua
          have hApex_a : E_apex.filter (fun e => a' ∈ e) = {{a', ω}} := by
            ext e
            simp only [E_apex, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hm⟩
              · rfl
              · exfalso
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact ha'b' h1
                · exact ha'ω h2
            · rintro rfl
              exact ⟨Or.inl rfl, by simp⟩
          rw [ha_deg, hApex_a, Finset.card_singleton]
        · by_cases hub : u = b
          · subst hub
            have hApex_b : E_apex.filter (fun e => b' ∈ e) = {{b', ω}} := by
              ext e
              simp only [E_apex, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hm⟩
                · exfalso
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact ha'b' h1.symm
                  · exact hb'ω h2
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, by simp⟩
            rw [hb_deg, hApex_b, Finset.card_singleton]
          · have hApex_0 : E_apex.filter (fun e => u.castSucc ∈ e) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro e he hm
              simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact hua (Fin.castSucc_injective N h1)
                · exact hu_ne_ω h2
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · exact hub (Fin.castSucc_injective N h1)
                · exact hu_ne_ω h2
            rw [hDeg2_other u hu hua hub, hApex_0, Finset.card_empty]
    obtain ⟨cyc_raw, hL_raw, hNd_raw, hMem_raw, hEd_raw⟩ :=
      hCycle (N + 1) E_c hEc_ne hEc_card2 hEc_conn hEc_reg
    have hω_Vc : ω ∈ V_c := (hVc_iff ω).mpr (Or.inl rfl)
    have hω_raw : ω ∈ cyc_raw := (hMem_raw ω).mpr hω_Vc
    let idx : ℕ := cyc_raw.idxOf ω
    have hidx_lt : idx < cyc_raw.length := List.idxOf_lt_length_of_mem hω_raw
    let cyc : List (Fin (N + 1)) := cyc_raw.rotate idx
    let L : ℕ := cyc.length
    have hL_eq : L = cyc_raw.length := List.length_rotate cyc_raw idx
    have hL3 : 3 ≤ L := hL_eq ▸ hL_raw
    have hNd_cyc : cyc.Nodup := List.nodup_rotate.mpr hNd_raw
    have hMem_cyc : ∀ x : Fin (N + 1), x ∈ cyc ↔ x ∈ V_c :=
      fun x => List.mem_rotate.trans (hMem_raw x)
    have hcyc0 : cyc[0]'(by omega) = ω := by
      have hrot := List.getElem_rotate cyc_raw idx 0 (by rw [List.length_rotate]; omega)
      have hmod : (0 + idx) % cyc_raw.length = idx := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt hidx_lt
      dsimp only [cyc]
      rw [hrot]
      simp only [hmod]
      exact List.getElem_idxOf hidx_lt
    have hEd_cyc : ∀ k : Fin L,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % L]'(Nat.mod_lt _ (by omega))} : Finset (Fin (N + 1))) ∈ E_c := by
      intro k
      have hk1 : (k.val + 1) % L < cyc.length := Nat.mod_lt _ (by omega)
      have hr1 := List.getElem_rotate cyc_raw idx k.val k.isLt
      have hr2 := List.getElem_rotate cyc_raw idx ((k.val + 1) % L) hk1
      have hmod_aux : ∀ n : ℕ, ((n + 1) % L + idx) % cyc_raw.length =
          ((n + idx) % cyc_raw.length + 1) % cyc_raw.length := by
        intro n
        rw [hL_eq, Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod]
      have hmod_eq := hmod_aux k.val
      let k' : Fin cyc_raw.length := ⟨(k.val + idx) % cyc_raw.length, Nat.mod_lt _ (by omega)⟩
      have h1 : cyc[k.val]'k.isLt = cyc_raw[k'.val]'k'.isLt := hr1
      have h2 : cyc[(k.val + 1) % L]'hk1 =
          cyc_raw[(k'.val + 1) % cyc_raw.length]'(Nat.mod_lt _ (by omega)) := by
        rw [hr2]
        simp only [k', hmod_eq]
      rw [h1, h2]
      exact hEd_raw k'
    have hSat_cyc : ∀ e ∈ E_c, ∃ k : Fin L,
        e = {cyc[k.val]'k.isLt, cyc[(k.val + 1) % L]'(Nat.mod_lt _ (by omega))} := by
      intro e he
      have hc2 : e.card = 2 := hEc_card2 e he
      obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hx_Vc : x ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hxe⟩
      obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp ((hMem_cyc x).mpr hx_Vc)
      let kp : ℕ := (k + L - 1) % L
      let kn : ℕ := (k + 1) % L
      have hkp : kp < L := Nat.mod_lt _ (by omega)
      have hkn : kn < L := Nat.mod_lt _ (by omega)
      have hkp_next : (kp + 1) % L = k := by
        dsimp only [kp]
        rw [Nat.mod_add_mod, show k + L - 1 + 1 = k + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      let e_prev : Finset (Fin (N + 1)) := {cyc[kp]'hkp, cyc[k]'hk}
      let e_next : Finset (Fin (N + 1)) := {cyc[k]'hk, cyc[kn]'hkn}
      have hep_Ec : e_prev ∈ E_c := by
        have h := hEd_cyc ⟨kp, hkp⟩
        simpa only [e_prev, hkp_next] using h
      have hen_Ec : e_next ∈ E_c := hEd_cyc ⟨k, hk⟩
      have hkp_ne : kp ≠ k ∧ kp ≠ kn := by
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : kp = L - 1 := by
            dsimp only [kp]
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          have h2 : kn = 1 := by
            dsimp only [kn]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        · by_cases hkl : k + 1 < L
          · have h1 : kp = k - 1 := by
              dsimp only [kp]
              rw [show k + L - 1 = (k - 1) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : kn = k + 1 := Nat.mod_eq_of_lt hkl
            omega
          · have hkeq : k = L - 1 := by omega
            subst hkeq
            have h1 : kp = L - 2 := by
              dsimp only [kp]
              rw [show L - 1 + L - 1 = (L - 2) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : kn = 0 := by
              dsimp only [kn]
              rw [show L - 1 + 1 = L by omega, Nat.mod_self]
            omega
      have hc_kp_k : cyc[kp]'hkp ≠ cyc[k]'hk :=
        fun h => hkp_ne.1 ((hNd_cyc.getElem_inj_iff).mp h)
      have hc_kp_kn : cyc[kp]'hkp ≠ cyc[kn]'hkn :=
        fun h => hkp_ne.2 ((hNd_cyc.getElem_inj_iff).mp h)
      have he_pn_ne : e_prev ≠ e_next := by
        intro hEq
        have hm : cyc[kp]'hkp ∈ e_prev := by simp [e_prev]
        rw [hEq] at hm
        simp only [e_next, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · exact hc_kp_k h1
        · exact hc_kp_kn h2
      have hSub_filt : ({e_prev, e_next} : Finset (Finset (Fin (N + 1)))) ⊆
          E_c.filter (fun e' => x ∈ e') := by
        intro e' he'
        simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hep_Ec, by simp [e_prev, ← hck]⟩
        · exact Finset.mem_filter.mpr ⟨hen_Ec, by simp [e_next, ← hck]⟩
      have hEq_filt : ({e_prev, e_next} : Finset (Finset (Fin (N + 1)))) =
          E_c.filter (fun e' => x ∈ e') := by
        refine Finset.eq_of_subset_of_card_le hSub_filt ?_
        rw [hEc_reg x hx_Vc, Finset.card_pair he_pn_ne]
      have he_mem_pn : e ∈ ({e_prev, e_next} : Finset (Finset (Fin (N + 1)))) := by
        rw [hEq_filt]
        exact Finset.mem_filter.mpr ⟨he, hxe⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem_pn
      rcases he_mem_pn with rfl | rfl
      · refine ⟨⟨kp, hkp⟩, ?_⟩
        simp only [e_prev, hkp_next]
      · exact ⟨⟨k, hk⟩, rfl⟩
    have hNeω : ∀ i : Fin (L - 1), cyc[i.val + 1]'(by omega) ≠ ω := by
      intro i hEq
      rw [← hcyc0] at hEq
      have hinj := (hNd_cyc.getElem_inj_iff).mp hEq
      omega
    let W : List (Fin N) :=
      (List.finRange (L - 1)).map (fun i => (cyc[i.val + 1]'(by omega)).castPred (hNeω i))
    have hW_len : W.length = L - 1 := by simp [W]
    have hW2 : 2 ≤ W.length := by omega
    have hW_get : ∀ (r : ℕ) (hr : r < W.length),
        (W[r]'hr).castSucc = cyc[r + 1]'(by omega) := by
      intro r hr
      simp [W, Fin.castSucc_castPred]
    have hWNd : W.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro r₁ r₂ hEq
      have hc : (W[r₁.val]'r₁.isLt).castSucc = (W[r₂.val]'r₂.isLt).castSucc :=
        congrArg Fin.castSucc hEq
      rw [hW_get r₁.val r₁.isLt, hW_get r₂.val r₂.isLt] at hc
      have hinj := (hNd_cyc.getElem_inj_iff).mp hc
      exact Fin.ext (by omega)
    have hWMem : ∀ u : Fin N, u ∈ W ↔ u ∈ lkVerts := by
      intro u
      constructor
      · intro huW
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp huW
        have hc_mem : (W[r]'hr).castSucc ∈ cyc := by
          rw [hW_get r hr]
          exact List.getElem_mem _
        rcases (hVc_iff _).mp ((hMem_cyc _).mp hc_mem) with hω | ⟨u', hu', hu'eq⟩
        · exact absurd hω (Fin.castSucc_ne_last _)
        · rwa [← Fin.castSucc_injective N hu'eq]
      · intro huV
        have hc_Vc : u.castSucc ∈ V_c := (hVc_iff _).mpr (Or.inr ⟨u, huV, rfl⟩)
        obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp ((hMem_cyc _).mpr hc_Vc)
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          subst hk0
          rw [hcyc0] at hck
          exact Fin.castSucc_ne_last u hck.symm
        have hr_lt : k - 1 < W.length := by omega
        have hWr : W[k - 1]'hr_lt = u := by
          apply Fin.castSucc_injective N
          rw [hW_get (k - 1) hr_lt]
          simpa only [show k - 1 + 1 = k by omega] using hck
        rw [← hWr]
        exact List.getElem_mem _
    have hW0_ab : W[0]'(by omega) ∈ ({a, b} : Finset (Fin N)) := by
      have he0 := hEd_cyc ⟨0, by omega⟩
      have h1mod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
      have he0' : ({ω, (W[0]'(by omega)).castSucc} : Finset (Fin (N + 1))) ∈ E_c := by
        rw [hW_get 0 (by omega), ← hcyc0]
        simpa only [h1mod] using he0
      rcases Finset.mem_union.mp he0' with hb | ha
      · exact absurd (by simp : ω ∈ ({ω, (W[0]'(by omega)).castSucc} : Finset (Fin (N + 1))))
          (hω_not_base _ hb)
      · simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at ha
        have hm : (W[0]'(by omega)).castSucc ∈ ({ω, (W[0]'(by omega)).castSucc} : Finset (Fin (N + 1))) :=
          by simp
        rcases ha with hEq | hEq
        · rw [hEq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [Fin.castSucc_injective N h1]; simp
          · exact absurd h2 (Fin.castSucc_ne_last _)
        · rw [hEq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [Fin.castSucc_injective N h1]; simp
          · exact absurd h2 (Fin.castSucc_ne_last _)
    have hWL_ab : W[W.length - 1]'(by omega) ∈ ({a, b} : Finset (Fin N)) := by
      have heL := hEd_cyc ⟨L - 1, by omega⟩
      have hLmod : (L - 1 + 1) % L = 0 := by
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have heL' : ({(W[W.length - 1]'(by omega)).castSucc, ω} : Finset (Fin (N + 1))) ∈ E_c := by
        have hget := hW_get (W.length - 1) (by omega)
        have hidx_eq : W.length - 1 + 1 = L - 1 := by omega
        rw [hget, ← hcyc0]
        simpa only [hidx_eq, hLmod] using heL
      rcases Finset.mem_union.mp heL' with hb | ha
      · exact absurd (by simp : ω ∈ ({(W[W.length - 1]'(by omega)).castSucc, ω} : Finset (Fin (N + 1))))
          (hω_not_base _ hb)
      · simp only [E_apex, Finset.mem_insert, Finset.mem_singleton] at ha
        have hm : (W[W.length - 1]'(by omega)).castSucc ∈
            ({(W[W.length - 1]'(by omega)).castSucc, ω} : Finset (Fin (N + 1))) := by simp
        rcases ha with hEq | hEq
        · rw [hEq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [Fin.castSucc_injective N h1]; simp
          · exact absurd h2 (Fin.castSucc_ne_last _)
        · rw [hEq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [Fin.castSucc_injective N h1]; simp
          · exact absurd h2 (Fin.castSucc_ne_last _)
    have hEnds_eq : ({W[0]'(by omega), W[W.length - 1]'(by omega)} : Finset (Fin N)) = {a, b} := by
      have h0L_ne : W[0]'(by omega) ≠ W[W.length - 1]'(by omega) :=
        fun h => (by omega : (0 : ℕ) ≠ W.length - 1) ((hWNd.getElem_inj_iff).mp h)
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hW0_ab
        · exact hWL_ab
      · rw [Finset.card_pair hab, Finset.card_pair h0L_ne]
    have hWDeg1 : ∀ r : Fin W.length,
        (lkEdges.filter (fun s => decide (W[r.val]'r.isLt ∈ s))).length = 1 ↔
          (r.val = 0 ∨ r.val = W.length - 1) := by
      intro r
      have hr_V : W[r.val]'r.isLt ∈ lkVerts := (hWMem _).mp (List.getElem_mem _)
      rw [hDeg1_iff _ hr_V]
      have hmem_ab : (W[r.val]'r.isLt = a ∨ W[r.val]'r.isLt = b) ↔
          W[r.val]'r.isLt ∈ ({a, b} : Finset (Fin N)) := by simp
      rw [hmem_ab, ← hEnds_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, hWNd.getElem_inj_iff]
    have hWEd : ∀ s : Finset (Fin N),
        s ∈ lkEdges ↔
          ∃ j : Fin (W.length - 1),
            s = {W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
                 W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} := by
      intro s
      constructor
      · intro hs
        let e : Finset (Fin (N + 1)) := s.image Fin.castSucc
        have he_base : e ∈ E_base :=
          Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr hs, rfl⟩
        have he_Ec : e ∈ E_c := Finset.mem_union_left _ he_base
        have hω_ne : ω ∉ e := hω_not_base e he_base
        obtain ⟨k, hk_eq⟩ := hSat_cyc e he_Ec
        have hk_ne0 : k.val ≠ 0 := by
          intro hk0
          apply hω_ne
          rw [hk_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          rw [← hcyc0]
          congr 1
          exact hk0.symm
        have hk1_lt : k.val + 1 < L := by
          by_contra hge
          have hkeq : k.val + 1 = L := by omega
          apply hω_ne
          rw [hk_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          rw [← hcyc0]
          congr 1
          rw [hkeq, Nat.mod_self]
        have hk1_mod : (k.val + 1) % L = k.val + 1 := Nat.mod_eq_of_lt hk1_lt
        let j : Fin (W.length - 1) := ⟨k.val - 1, by omega⟩
        refine ⟨j, ?_⟩
        apply Finset.image_injective (Fin.castSucc_injective N)
        change e = ({W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin N)).image Fin.castSucc
        simp only [Finset.image_insert, Finset.image_singleton,
          hW_get j.val _, hW_get (j.val + 1) _]
        rw [hk_eq]
        have hj1 : j.val + 1 = k.val := by dsimp [j]; omega
        simp only [hj1, hk1_mod]
      · rintro ⟨j, rfl⟩
        have hj_lt : j.val < L - 2 := by omega
        have hej := hEd_cyc ⟨j.val + 1, by omega⟩
        have hj_mod : (j.val + 1 + 1) % L = j.val + 2 := Nat.mod_eq_of_lt (by omega)
        let s₀ : Finset (Fin N) :=
          {W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
           W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)}
        have hs₀_img : s₀.image Fin.castSucc ∈ E_c := by
          simp only [s₀, Finset.image_insert, Finset.image_singleton,
            hW_get j.val _, hW_get (j.val + 1) _]
          simpa only [hj_mod] using hej
        have hω_not_s₀ : ω ∉ s₀.image Fin.castSucc := by
          intro hωm
          obtain ⟨u, _, huω⟩ := Finset.mem_image.mp hωm
          exact Fin.castSucc_ne_last u huω
        rcases Finset.mem_union.mp hs₀_img with hb | ha
        · obtain ⟨s', hs', hImgEq⟩ := Finset.mem_image.mp hb
          have hs_eq : s' = s₀ :=
            Finset.image_injective (Fin.castSucc_injective N) hImgEq
          change s₀ ∈ lkEdges
          rw [← hs_eq]
          exact List.mem_toFinset.mp hs'
        · exact absurd (hω_in_apex _ ha) hω_not_s₀
    exact ⟨W, hW2, hWNd, hWMem, hWDeg1, hWEd⟩
  
  have hExW : ∀ v ∈ B_verts,
      ∃ W : List (Fin M),
        let u_v := bOf {v}
        let starTris := (List.finRange (W.length - 1)).map (fun j =>
          ({u_v,
            W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
            W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
        3 ≤ W.length ∧
        W.Nodup ∧
        u_v ∉ W ∧
        u_v ∈ V_bdry ∧
        (∀ r : Fin W.length, W[r.val]'r.isLt ∈ V_bdry ↔ (r.val = 0 ∨ r.val = W.length - 1)) ∧
        (∀ T : Finset (Fin M), (T ∈ tris_sd ∧ u_v ∈ T) ↔ T ∈ starTris) := by
    intro v hv_B
    obtain ⟨hv_V, e₀, he₀_bdry, hv_e₀⟩ := Finset.mem_filter.mp hv_B
    obtain ⟨_, f₀, hf₀, hv_f₀⟩ := Finset.mem_filter.mp hv_V
    let u_v : Fin M := bOf {v}
    have hdv : ({v} : Finset (Fin N)) ∈ D := hVertInD v hv_V
    have hc_v : ({v} : Finset (Fin N)).card = 1 := Finset.card_singleton v
    have hu_in_bdry : u_v ∈ V_bdry :=
      (hBdry_bOf {v} (Finset.singleton_nonempty v)
        ⟨f₀, hf₀, Finset.singleton_subset_iff.mpr hv_f₀⟩).mpr
        ⟨e₀, he₀_bdry, Finset.singleton_subset_iff.mpr hv_e₀⟩
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hlk_nd : lkEdges.Nodup := by
      refine (hNodup.filter _).map_on ?_
      intro f₁ hf₁ f₂ hf₂ hEq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      rw [← Finset.insert_sdiff_self_of_mem hv₁, hEq, Finset.insert_sdiff_self_of_mem hv₂]
    have hlk_c2 : ∀ s ∈ lkEdges, s.card = 2 := by
      intro s hs
      obtain ⟨f, hff, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hf_mem, hv_dec⟩ := List.mem_filter.mp hff
      have hvf : v ∈ f := of_decide_eq_true hv_dec
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf, hCard3 f hf_mem]
    have hVlk := hVertLk v hv_V
    have hlk_conn : IsSimpleGraphConn lkVerts lkEdges := hVlk.1
    obtain ⟨hlk_d1, hlk_d12⟩ := hVlk.2.1 ⟨e₀, he₀_bdry, hv_e₀⟩
    obtain ⟨P, hP2, hPNd, hPMem, hPDeg1, hPEd⟩ :=
      hPathWalk lkEdges hlk_nd hlk_c2 hlk_conn hlk_d1 hlk_d12
    have hv_not_P : v ∉ P := by
      intro hvP
      obtain ⟨_, s, hs, hvs⟩ := Finset.mem_filter.mp ((hPMem v).mp hvP)
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hs
      exact (Finset.mem_sdiff.mp hvs).2 (Finset.mem_singleton_self v)
    have hP_ne_v : ∀ (k : ℕ) (hk : k < P.length), v ≠ P[k]'hk :=
      fun k hk hEq => hv_not_P (hEq ▸ List.getElem_mem _)
    let m : ℕ := P.length - 1
    have hm1 : 1 ≤ m := by omega
    have hTri_P : ∀ (i : ℕ) (hi : i < m),
        ({v, P[i]'(by omega), P[i + 1]'(by omega)} : Finset (Fin N)) ∈ tris := by
      intro i hi
      have hs_lk : ({P[i]'(by omega), P[i + 1]'(by omega)} : Finset (Fin N)) ∈ lkEdges :=
        (hPEd _).mpr ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨f, hff, hf_sdiff⟩ := List.mem_map.mp hs_lk
      obtain ⟨hf_mem, hv_dec⟩ := List.mem_filter.mp hff
      have hvf : v ∈ f := of_decide_eq_true hv_dec
      have hf_eq : f = {v, P[i]'(by omega), P[i + 1]'(by omega)} := by
        calc f = insert v (f \ {v}) := (Finset.insert_sdiff_self_of_mem hvf).symm
          _ = _ := by rw [hf_sdiff]
      rwa [← hf_eq]
    have hPEdge_D : ∀ (k : ℕ) (hk : k < P.length),
        ({v, P[k]'hk} : Finset (Fin N)) ∈ surf2Edges N tris ∧
        ({v, P[k]'hk} : Finset (Fin N)) ∈ D := by
      intro k hk
      have hk_V : P[k]'hk ∈ lkVerts := (hPMem _).mp (List.getElem_mem _)
      obtain ⟨_, s₀, hs₀, hPk_s₀⟩ := Finset.mem_filter.mp hk_V
      obtain ⟨f_k, hfk_filt, rfl⟩ := List.mem_map.mp hs₀
      obtain ⟨hfk_mem, hv_fk_dec⟩ := List.mem_filter.mp hfk_filt
      have hv_fk : v ∈ f_k := of_decide_eq_true hv_fk_dec
      have hPk_fk : P[k]'hk ∈ f_k := (Finset.mem_sdiff.mp hPk_s₀).1
      have hsub_fk : ({v, P[k]'hk} : Finset (Fin N)) ⊆ f_k := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv_fk
        · exact hPk_fk
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (hP_ne_v k hk),
          f_k, hfk_mem, hsub_fk⟩,
        ⟨⟨v, by simp⟩, f_k, hfk_mem, hsub_fk⟩⟩
    have hPBdry : ∀ (k : ℕ) (hk : k < P.length),
        bOf {v, P[k]'hk} ∈ V_bdry ↔ (k = 0 ∨ k = m) := by
      intro k hk
      obtain ⟨hEdge_vk, hD_vk⟩ := hPEdge_D k hk
      have hne_vk : P[k]'hk ≠ v := (hP_ne_v k hk).symm
      have hc_vk : ({v, P[k]'hk} : Finset (Fin N)).card = 2 :=
        Finset.card_pair (hP_ne_v k hk)
      have hLen_eq : (lkEdges.filter (fun s => decide (P[k]'hk ∈ s))).length =
          (tris.filter (fun f => decide (({v, P[k]'hk} : Finset (Fin N)) ⊆ f))).length := by
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr ?_
        intro f _
        rw [Function.comp_apply, ← Bool.decide_and, decide_eq_decide]
        constructor
        · rintro ⟨hPk_sdiff, hvf⟩
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hvf
          · exact (Finset.mem_sdiff.mp hPk_sdiff).1
        · intro hsub
          refine ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), ?_⟩, hsub (by simp)⟩
          intro hmem_s
          exact hne_vk (Finset.mem_singleton.mp hmem_s)
      have hVbdry_iff : bOf {v, P[k]'hk} ∈ V_bdry ↔
          ({v, P[k]'hk} : Finset (Fin N)) ∈ surf2BdryEdges N tris := by
        rw [hBdry_bOf {v, P[k]'hk} hD_vk.1 hD_vk.2]
        constructor
        · rintro ⟨e, he, hsub⟩
          have he_c2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
          have heq : ({v, P[k]'hk} : Finset (Fin N)) = e :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rwa [heq]
        · intro hmem_b
          exact ⟨{v, P[k]'hk}, hmem_b, Finset.Subset.refl _⟩
      rw [hVbdry_iff]
      unfold surf2BdryEdges
      rw [Finset.mem_filter, and_iff_right hEdge_vk, ← hLen_eq]
      exact hPDeg1 ⟨k, hk⟩
    let wAt : Fin (2 * m + 1) → Fin M := fun r =>
      if h_ev : r.val % 2 = 0 then
        bOf {v, P[r.val / 2]'(by omega)}
      else
        bOf {v, P[r.val / 2]'(by omega), P[r.val / 2 + 1]'(by omega)}
    let W : List (Fin M) := (List.finRange (2 * m + 1)).map wAt
    have hW_len : W.length = 2 * m + 1 := by simp [W]
    have hW3 : 3 ≤ W.length := by omega
    have hW_get : ∀ (r : ℕ) (hr : r < W.length),
        W[r]'hr = wAt ⟨r, hW_len ▸ hr⟩ := by
      intro r hr
      simp [W]
    have hWNd : W.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro r₁ r₂ hEq
      dsimp only at hEq
      rw [hW_get r₁.val r₁.isLt, hW_get r₂.val r₂.isLt] at hEq
      dsimp only [wAt] at hEq
      have hr₁_bound : r₁.val < 2 * m + 1 := hW_len ▸ r₁.isLt
      have hr₂_bound : r₂.val < 2 * m + 1 := hW_len ▸ r₂.isLt
      by_cases h1 : r₁.val % 2 = 0 <;> by_cases h2 : r₂.val % 2 = 0
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hd₁ := (hPEdge_D (r₁.val / 2) (by omega)).2
        have hd₂ := (hPEdge_D (r₂.val / 2) (by omega)).2
        have hsEq := hInj hd₁ hd₂ hEq
        have hm1_in : P[r₁.val / 2]'(by omega) ∈ ({v, P[r₁.val / 2]'(by omega)} : Finset (Fin N)) :=
          by simp
        rw [hsEq] at hm1_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in
        rcases hm1_in with h_eq_v | h_eq_P
        · exact absurd h_eq_v.symm (hP_ne_v _ _)
        · have hk_eq : r₁.val / 2 = r₂.val / 2 := (hPNd.getElem_inj_iff).mp h_eq_P
          exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hd₁ := (hPEdge_D (r₁.val / 2) (by omega)).2
        have hf₂_mem := hTri_P (r₂.val / 2) (by omega)
        have hd₂ := (hFlagInD hf₂_mem rfl).2.2
        have hc₁ : ({v, P[r₁.val / 2]'(by omega)} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (hP_ne_v _ _)
        have hc₂ := hCard3 _ hf₂_mem
        exact absurd hEq (hCardNeBOf hd₁ hd₂ (by omega))
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hf₁_mem := hTri_P (r₁.val / 2) (by omega)
        have hd₁ := (hFlagInD hf₁_mem rfl).2.2
        have hd₂ := (hPEdge_D (r₂.val / 2) (by omega)).2
        have hc₁ := hCard3 _ hf₁_mem
        have hc₂ : ({v, P[r₂.val / 2]'(by omega)} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (hP_ne_v _ _)
        exact absurd hEq (hCardNeBOf hd₁ hd₂ (by omega))
      · simp only [h1, h2, ↓reduceDIte] at hEq
        let i₁ := r₁.val / 2
        let i₂ := r₂.val / 2
        have hi₁ : i₁ < m := by omega
        have hi₂ : i₂ < m := by omega
        have hf₁_mem := hTri_P i₁ hi₁
        have hf₂_mem := hTri_P i₂ hi₂
        have hd₁ := (hFlagInD hf₁_mem rfl).2.2
        have hd₂ := (hFlagInD hf₂_mem rfl).2.2
        have hfEq := hInj hd₁ hd₂ hEq
        have hv_not1 : v ∉ ({P[i₁]'(by omega), P[i₁ + 1]'(by omega)} : Finset (Fin N)) := by
          simp [hP_ne_v i₁ (by omega), hP_ne_v (i₁ + 1) (by omega)]
        have hv_not2 : v ∉ ({P[i₂]'(by omega), P[i₂ + 1]'(by omega)} : Finset (Fin N)) := by
          simp [hP_ne_v i₂ (by omega), hP_ne_v (i₂ + 1) (by omega)]
        have hpEq : ({P[i₁]'(by omega), P[i₁ + 1]'(by omega)} : Finset (Fin N)) =
            {P[i₂]'(by omega), P[i₂ + 1]'(by omega)} := by
          have hEr := congrArg (fun S => S.erase v) hfEq
          rwa [Finset.erase_insert hv_not1, Finset.erase_insert hv_not2] at hEr
        have hmA : P[i₁]'(by omega) ∈ ({P[i₂]'(by omega), P[i₂ + 1]'(by omega)} : Finset (Fin N)) := by
          rw [← hpEq]; simp
        have hmB : P[i₁ + 1]'(by omega) ∈ ({P[i₂]'(by omega), P[i₂ + 1]'(by omega)} : Finset (Fin N)) := by
          rw [← hpEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hPNd.getElem_inj_iff] at hmA hmB
        have hi_eq : i₁ = i₂ := by omega
        exact Fin.ext (by dsimp [i₁, i₂] at hi_eq; omega)
    have hu_not_W : u_v ∉ W := by
      intro huW
      obtain ⟨r, hr, hWr⟩ := List.mem_iff_getElem.mp huW
      rw [hW_get r hr] at hWr
      dsimp only [wAt] at hWr
      have hr_b : r < 2 * m + 1 := hW_len ▸ hr
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceDIte] at hWr
        have hd_e := (hPEdge_D (r / 2) (by omega)).2
        have hc_e : ({v, P[r / 2]'(by omega)} : Finset (Fin N)).card = 2 :=
          Finset.card_pair (hP_ne_v _ _)
        exact hCardNeBOf hd_e hdv (by omega) hWr
      · simp only [hev, ↓reduceDIte] at hWr
        have hf_r := hTri_P (r / 2) (by omega)
        have hd_f := (hFlagInD hf_r rfl).2.2
        have hc_f := hCard3 _ hf_r
        exact hCardNeBOf hd_f hdv (by omega) hWr
    refine ⟨W, hW3, hWNd, hu_not_W, hu_in_bdry, ?_, ?_⟩
    · intro r
      rw [hW_get r.val r.isLt]
      dsimp only [wAt]
      have hr_b : r.val < 2 * m + 1 := hW_len ▸ r.isLt
      by_cases hev : r.val % 2 = 0
      · simp only [hev, ↓reduceDIte]
        rw [hPBdry (r.val / 2) (by omega)]
        omega
      · simp only [hev, ↓reduceDIte]
        have hf_r := hTri_P (r.val / 2) (by omega)
        constructor
        · intro hbf
          exact absurd hbf (hTriNotBdry _ hf_r)
        · intro h_end
          omega
    · intro T
      constructor
      · rintro ⟨hT_sd, huT⟩
        obtain ⟨f, hf, y₀, y₁, y₂, hy₀₁, _, _, hfeq, hT_eq⟩ := (hMem_sd T).mp hT_sd
        have hvy₀ : v = y₀ := hPinVert hv_V hf hy₀₁ hfeq (hT_eq ▸ huT)
        subst hvy₀
        have hv_f : v ∈ f := by rw [hfeq]; simp
        have hs_lk : f \ {v} ∈ lkEdges :=
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hv_f⟩, rfl⟩
        obtain ⟨i, hi_eq⟩ := (hPEd _).mp hs_lk
        have hi_lt : i.val < m := i.isLt
        have hf_pi : f = {v, P[i.val]'(by omega), P[i.val + 1]'(by omega)} := by
          calc f = insert v (f \ {v}) := (Finset.insert_sdiff_self_of_mem hv_f).symm
            _ = _ := by rw [hi_eq]
        have hy₁_mem : y₁ ∈ ({P[i.val]'(by omega), P[i.val + 1]'(by omega)} : Finset (Fin N)) := by
          rw [← hi_eq]
          refine Finset.mem_sdiff.mpr ⟨by rw [hfeq]; simp, ?_⟩
          simp [hy₀₁.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_mem
        rcases hy₁_mem with hy₁_eq | hy₁_eq
        · let j : Fin (W.length - 1) := ⟨2 * i.val, by omega⟩
          refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
          rw [hW_get j.val _, hW_get (j.val + 1) _]
          have hj_ev : j.val % 2 = 0 := by dsimp [j]; omega
          have hj1_od : ¬ ((j.val + 1) % 2 = 0) := by dsimp [j]; omega
          have hj_div : j.val / 2 = i.val := by dsimp [j]; omega
          have hj1_div : (j.val + 1) / 2 = i.val := by dsimp [j]; omega
          dsimp only [wAt]
          simp only [hj_ev, hj1_od, ↓reduceDIte, hj_div, hj1_div]
          rw [hT_eq, hy₁_eq, hf_pi]
        · let j : Fin (W.length - 1) := ⟨2 * i.val + 1, by omega⟩
          refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
          rw [hW_get j.val _, hW_get (j.val + 1) _]
          have hj_od : ¬ (j.val % 2 = 0) := by dsimp [j]; omega
          have hj1_ev : (j.val + 1) % 2 = 0 := by dsimp [j]; omega
          have hj_div : j.val / 2 = i.val := by dsimp [j]; omega
          have hj1_div : (j.val + 1) / 2 = i.val + 1 := by dsimp [j]; omega
          dsimp only [wAt]
          simp only [hj_od, hj1_ev, ↓reduceDIte, hj_div, hj1_div]
          rw [hT_eq, hy₁_eq, hf_pi]
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
      · intro hT_star
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT_star
        have hj_lt : j.val < 2 * m := by omega
        let i : ℕ := j.val / 2
        have hi_lt : i < m := by omega
        let f_i : Finset (Fin N) := {v, P[i]'(by omega), P[i + 1]'(by omega)}
        have hf_i : f_i ∈ tris := hTri_P i hi_lt
        have hne_01 : v ≠ P[i]'(by omega) := hP_ne_v i (by omega)
        have hne_02 : v ≠ P[i + 1]'(by omega) := hP_ne_v (i + 1) (by omega)
        have hne_12 : P[i]'(by omega) ≠ P[i + 1]'(by omega) :=
          fun h => (by omega : i ≠ i + 1) ((hPNd.getElem_inj_iff).mp h)
        refine ⟨?_, by simp⟩
        rw [hW_get j.val _, hW_get (j.val + 1) _]
        dsimp only [wAt]
        by_cases hj_ev : j.val % 2 = 0
        · have hj1_od : ¬ ((j.val + 1) % 2 = 0) := by omega
          have hj_div : j.val / 2 = i := rfl
          have hj1_div : (j.val + 1) / 2 = i := by dsimp [i]; omega
          simp only [hj_ev, hj1_od, ↓reduceDIte, hj_div, hj1_div]
          exact (hMem_sd _).mpr ⟨f_i, hf_i, v, P[i]'(by omega), P[i + 1]'(by omega),
            hne_01, hne_02, hne_12, rfl, rfl⟩
        · have hj1_ev : (j.val + 1) % 2 = 0 := by omega
          have hj_div : j.val / 2 = i := rfl
          have hj1_div : (j.val + 1) / 2 = i + 1 := by dsimp [i]; omega
          simp only [hj_ev, hj1_ev, ↓reduceDIte, hj_div, hj1_div]
          have hf_i_swap : f_i = {v, P[i + 1]'(by omega), P[i]'(by omega)} := by
            ext z; simp [f_i]; tauto
          refine (hMem_sd _).mpr ⟨f_i, hf_i, v, P[i + 1]'(by omega), P[i]'(by omega),
            hne_02, hne_01, hne_12.symm, hf_i_swap, ?_⟩
          ext z
          simp only [f_i, Finset.mem_insert, Finset.mem_singleton]
          tauto
  
  let W_of : Fin N → List (Fin M) := fun v =>
    if hv : v ∈ B_verts then Classical.choose (hExW v hv) else []
  have hBdryFans : ∀ v ∈ B_verts,
      let W := W_of v
      let u_v := bOf {v}
      let starTris := (List.finRange (W.length - 1)).map (fun j =>
        ({u_v,
          W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
      3 ≤ W.length ∧
      W.Nodup ∧
      u_v ∉ W ∧
      u_v ∈ V_bdry ∧
      (∀ r : Fin W.length, W[r.val]'r.isLt ∈ V_bdry ↔ (r.val = 0 ∨ r.val = W.length - 1)) ∧
      (∀ T : Finset (Fin M), (T ∈ tris_sd ∧ u_v ∈ T) ↔ T ∈ starTris) := by
    intro v hv
    have hW_eq : W_of v = Classical.choose (hExW v hv) := by simp [W_of, hv]
    rw [hW_eq]
    exact Classical.choose_spec (hExW v hv)
  
  have hAnchor : ∀ T ∈ tris_sd, ∃ v ∈ V_verts, bOf {v} ∈ T := by
    intro T hT
    obtain ⟨f, hf, x₀, x₁, x₂, _, _, _, hfeq, rfl⟩ := (hMem_sd T).mp hT
    refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, by rw [hfeq]; simp⟩, by simp⟩
  have hType0 : ∀ T ∈ tris_sd, ∀ v ∈ V_verts, v ∉ B_verts → bOf {v} ∈ T → Disjoint T V_bdry := by
    intro T hT v hv hv_notB hv_T
    obtain ⟨f, hf, x₀, x₁, x₂, hx₀₁, _, _, hfeq, rfl⟩ := (hMem_sd T).mp hT
    have hvx₀ : v = x₀ := hPinVert hv hf hx₀₁ hfeq hv_T
    subst hvx₀
    have hv_no_bdry : ¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e :=
      fun hex => hv_notB (Finset.mem_filter.mpr ⟨hv, hex⟩)
    obtain ⟨hd1, hd2, _⟩ := hFlagInD hf hfeq
    rw [Finset.disjoint_left]
    intro q hqT hqB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
    rcases hqT with rfl | rfl | rfl
    · obtain ⟨e, he, hsub⟩ := (hBdry_bOf {v} hd1.1 hd1.2).mp hqB
      exact hv_no_bdry ⟨e, he, Finset.singleton_subset_iff.mp hsub⟩
    · obtain ⟨e, he, hsub⟩ := (hBdry_bOf {v, x₁} hd2.1 hd2.2).mp hqB
      exact hv_no_bdry ⟨e, he, hsub (by simp)⟩
    · exact hTriNotBdry f hf hqB
  have hCross : ∀ T₁ ∈ tris_sd, ∀ T₂ ∈ tris_sd, ∀ v₁ ∈ V_verts, ∀ v₂ ∈ V_verts,
      v₁ ≠ v₂ → bOf {v₁} ∈ T₁ → bOf {v₂} ∈ T₂ →
      bOf {v₁} ∉ T₂ ∧ bOf {v₂} ∉ T₁ ∧
      (Disjoint (T₁ ∩ T₂) V_bdry ∨
       (v₁ ∈ B_verts ∧ v₂ ∈ B_verts ∧
        ∃ q_end q_adj : Fin M,
          q_end ≠ q_adj ∧
          T₁ ∩ T₂ = {q_end, q_adj} ∧
          ((∃ h0 : 0 < (W_of v₁).length, ∃ h1 : 1 < (W_of v₁).length,
              (W_of v₁)[0]'h0 = q_end ∧ (W_of v₁)[1]'h1 = q_adj) ∨
           (∃ hL1 : (W_of v₁).length - 1 < (W_of v₁).length,
            ∃ hL2 : (W_of v₁).length - 2 < (W_of v₁).length,
              (W_of v₁)[(W_of v₁).length - 1]'hL1 = q_end ∧
              (W_of v₁)[(W_of v₁).length - 2]'hL2 = q_adj)) ∧
          ((∃ h0 : 0 < (W_of v₂).length, ∃ h1 : 1 < (W_of v₂).length,
              (W_of v₂)[0]'h0 = q_end ∧ (W_of v₂)[1]'h1 = q_adj) ∨
           (∃ hL1 : (W_of v₂).length - 1 < (W_of v₂).length,
            ∃ hL2 : (W_of v₂).length - 2 < (W_of v₂).length,
              (W_of v₂)[(W_of v₂).length - 1]'hL1 = q_end ∧
              (W_of v₂)[(W_of v₂).length - 2]'hL2 = q_adj)))) := by
    intro T₁ hT₁ T₂ hT₂ v₁ hv₁ v₂ hv₂ hv₁₂ hv₁_T₁ hv₂_T₂
    obtain ⟨f₁, hf₁, a₀, x₁, x₂, ha₀x₁, _, _, hf₁eq, hT₁eq⟩ := (hMem_sd T₁).mp hT₁
    have hv₁a₀ : v₁ = a₀ := hPinVert hv₁ hf₁ ha₀x₁ hf₁eq (hT₁eq ▸ hv₁_T₁)
    subst hv₁a₀
    obtain ⟨f₂, hf₂, b₀, y₁, y₂, hb₀y₁, _, _, hf₂eq, hT₂eq⟩ := (hMem_sd T₂).mp hT₂
    have hv₂b₀ : v₂ = b₀ := hPinVert hv₂ hf₂ hb₀y₁ hf₂eq (hT₂eq ▸ hv₂_T₂)
    subst hv₂b₀
    have hb1_not_T2 : bOf {v₁} ∉ T₂ :=
      fun hm => hv₁₂ (hPinVert hv₁ hf₂ hb₀y₁ hf₂eq (hT₂eq ▸ hm))
    have hb2_not_T1 : bOf {v₂} ∉ T₁ :=
      fun hm => hv₁₂.symm (hPinVert hv₂ hf₁ ha₀x₁ hf₁eq (hT₁eq ▸ hm))
    refine ⟨hb1_not_T2, hb2_not_T1, ?_⟩
    by_cases hDisj : Disjoint (T₁ ∩ T₂) V_bdry
    · exact Or.inl hDisj
    · right
      obtain ⟨q_end, hq_inter, hq_bdry⟩ := Finset.not_disjoint_iff.mp hDisj
      obtain ⟨hq_T1, hq_T2⟩ := Finset.mem_inter.mp hq_inter
      have hq_eq1 : q_end = bOf {v₁, x₁} := by
        rw [hT₁eq] at hq_T1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_T1
        rcases hq_T1 with rfl | h2 | rfl
        · exact absurd hq_T2 hb1_not_T2
        · exact h2
        · exact absurd hq_bdry (hTriNotBdry f₁ hf₁)
      have hq_eq2 : q_end = bOf {v₂, y₁} := by
        rw [hT₂eq] at hq_T2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_T2
        rcases hq_T2 with rfl | h2 | rfl
        · exact absurd hq_T1 hb2_not_T1
        · exact h2
        · exact absurd hq_bdry (hTriNotBdry f₂ hf₂)
      obtain ⟨_, hd_e1, hd_f1⟩ := hFlagInD hf₁ hf₁eq
      obtain ⟨_, hd_e2, _⟩ := hFlagInD hf₂ hf₂eq
      let e : Finset (Fin N) := {v₁, x₁}
      have he_eq : e = {v₂, y₁} := hInj hd_e1 hd_e2 (hq_eq1.symm.trans hq_eq2)
      have he_c2 : e.card = 2 := Finset.card_pair ha₀x₁
      have he_f1 : e ⊆ f₁ := by
        rw [hf₁eq]; intro z hz; simp [e] at hz ⊢; rcases hz with rfl | rfl <;> simp
      have he_f2 : e ⊆ f₂ := by
        rw [he_eq, hf₂eq]; intro z hz; simp at hz ⊢; rcases hz with rfl | rfl <;> simp
      have he_bdry : e ∈ surf2BdryEdges N tris := by
        obtain ⟨eb, heb, hsub⟩ :=
          (hBdry_bOf e ⟨v₁, by simp [e]⟩ ⟨f₁, hf₁, he_f1⟩).mp (hq_eq1 ▸ hq_bdry)
        have heb_c2 : eb.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp heb).1).2.1
        have heq_eb : e = eb := Finset.eq_of_subset_of_card_le hsub (by omega)
        rwa [heq_eb]
      have hv₁_e : v₁ ∈ e := by simp [e]
      have hv₂_e : v₂ ∈ e := by rw [he_eq]; simp
      have hv₁_B : v₁ ∈ B_verts := Finset.mem_filter.mpr ⟨hv₁, e, he_bdry, hv₁_e⟩
      have hv₂_B : v₂ ∈ B_verts := Finset.mem_filter.mpr ⟨hv₂, e, he_bdry, hv₂_e⟩
      have hf₁₂ : f₁ = f₂ := by
        have hlen1 : (tris.filter (fun f => decide (e ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp he_bdry).2
        obtain ⟨fe, hfe_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hm1 : f₁ ∈ [fe] := hfe_eq ▸ List.mem_filter.mpr ⟨hf₁, decide_eq_true he_f1⟩
        have hm2 : f₂ ∈ [fe] := hfe_eq ▸ List.mem_filter.mpr ⟨hf₂, decide_eq_true he_f2⟩
        rw [List.mem_singleton.mp hm1, List.mem_singleton.mp hm2]
      let q_adj : Fin M := bOf f₁
      have hq_ne : q_end ≠ q_adj := by
        intro hEq
        have hbf : bOf f₁ ∈ V_bdry := by
          change q_adj ∈ V_bdry
          rwa [← hEq]
        exact hTriNotBdry f₁ hf₁ hbf
      have hT₁_form : T₁ = {bOf {v₁}, q_end, q_adj} := by
        rw [hT₁eq, hq_eq1]
      have hT₂_form : T₂ = {bOf {v₂}, q_end, q_adj} := by
        rw [hT₂eq, hq_eq2, ← hf₁₂]
      have hInter_eq : T₁ ∩ T₂ = {q_end, q_adj} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz1, hz2⟩
          rw [hT₁_form] at hz1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | h1 | h2
          · exact absurd hz2 hb1_not_T2
          · exact Or.inl h1
          · exact Or.inr h2
        · rintro (rfl | rfl)
          · exact ⟨by rw [hT₁_form]; simp, by rw [hT₂_form]; simp⟩
          · exact ⟨by rw [hT₁_form]; simp, by rw [hT₂_form]; simp⟩
      have hPinSeam : ∀ {v : Fin N} {T : Finset (Fin M)},
          v ∈ B_verts → T ∈ tris_sd → T = {bOf {v}, q_end, q_adj} →
          ((∃ h0 : 0 < (W_of v).length, ∃ h1 : 1 < (W_of v).length,
              (W_of v)[0]'h0 = q_end ∧ (W_of v)[1]'h1 = q_adj) ∨
           (∃ hL1 : (W_of v).length - 1 < (W_of v).length,
            ∃ hL2 : (W_of v).length - 2 < (W_of v).length,
              (W_of v)[(W_of v).length - 1]'hL1 = q_end ∧
              (W_of v)[(W_of v).length - 2]'hL2 = q_adj)) := by
        intro v T hv_B hT_sd hT_form
        obtain ⟨hW3, hWNd, hu_not_W, _, hW_bdry, hW_star⟩ := hBdryFans v hv_B
        let W := W_of v
        let u := bOf {v}
        have hdv : ({v} : Finset (Fin N)) ∈ D := hVertInD v (Finset.mem_filter.mp hv_B).1
        have hcv : ({v} : Finset (Fin N)).card = 1 := Finset.card_singleton v
        have hc_v1x1 : ({v₁, x₁} : Finset (Fin N)).card = 2 := Finset.card_pair ha₀x₁
        have hcf1 : f₁.card = 3 := hCard3 f₁ hf₁
        have hu_ne_qend : u ≠ q_end := by
          rw [hq_eq1]
          exact hCardNeBOf hdv hd_e1 (by omega)
        have hu_ne_qadj : u ≠ q_adj :=
          hCardNeBOf hdv hd_f1 (by omega)
        have hu_not_qa : u ∉ ({q_end, q_adj} : Finset (Fin M)) := by
          simp [hu_ne_qend, hu_ne_qadj]
        have hu_in_T : u ∈ T := by rw [hT_form]; simp [u]
        have hT_in_star := (hW_star T).mp ⟨hT_sd, hu_in_T⟩
        obtain ⟨j, _, hj_map⟩ := List.mem_map.mp hT_in_star
        let w₀ := W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
        let w₁ := W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
        have hu_not_w : u ∉ ({w₀, w₁} : Finset (Fin M)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hu_not_W (by change u ∈ W; rw [h]; exact List.getElem_mem _),
            fun h => hu_not_W (by change u ∈ W; rw [h]; exact List.getElem_mem _)⟩
        have hInsEq : insert u ({w₀, w₁} : Finset (Fin M)) = insert u ({q_end, q_adj} : Finset (Fin M)) := by
          calc insert u ({w₀, w₁} : Finset (Fin M)) = T := hj_map
            _ = insert u ({q_end, q_adj} : Finset (Fin M)) := hT_form
        have hPairEq : ({w₀, w₁} : Finset (Fin M)) = {q_end, q_adj} := by
          have hEr := congrArg (fun S => S.erase u) hInsEq
          rwa [Finset.erase_insert hu_not_w, Finset.erase_insert hu_not_qa] at hEr
        have hqe_mem : q_end ∈ ({w₀, w₁} : Finset (Fin M)) := by
          rw [hPairEq]; simp
        have hqa_mem : q_adj ∈ ({w₀, w₁} : Finset (Fin M)) := by
          rw [hPairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqe_mem hqa_mem
        rcases hqe_mem with hqe0 | hqe1
        · have hw0_bdry : w₀ ∈ V_bdry := hqe0 ▸ hq_bdry
          have hj_ends : j.val = 0 ∨ j.val = W.length - 1 :=
            (hW_bdry ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩).mp hw0_bdry
          have hj0 : j.val = 0 := by
            have hj_lt : j.val < W.length - 1 := j.isLt
            omega
          have hqa1 : q_adj = w₁ := by
            rcases hqa_mem with h0 | h1
            · exact absurd (hqe0.trans h0.symm) hq_ne
            · exact h1
          left
          refine ⟨by omega, by omega, ?_, ?_⟩
          · simpa only [w₀, hj0] using hqe0.symm
          · simpa only [w₁, hj0, Nat.zero_add] using hqa1.symm
        · have hw1_bdry : w₁ ∈ V_bdry := hqe1 ▸ hq_bdry
          have hj1_ends : j.val + 1 = 0 ∨ j.val + 1 = W.length - 1 :=
            (hW_bdry ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩).mp hw1_bdry
          have hj_last : j.val = W.length - 2 := by omega
          have hj1_last : j.val + 1 = W.length - 1 := by omega
          have hqa0 : q_adj = w₀ := by
            rcases hqa_mem with h0 | h1
            · exact h0
            · exact absurd (hqe1.trans h1.symm) hq_ne
          right
          refine ⟨by omega, by omega, ?_, ?_⟩
          · simpa only [w₁, hj1_last] using hqe1.symm
          · simpa only [w₀, hj_last] using hqa0.symm
      exact ⟨hv₁_B, hv₂_B, q_end, q_adj, hq_ne, hInter_eq,
        hPinSeam hv₁_B hT₁ hT₁_form, hPinSeam hv₂_B hT₂ hT₂_form⟩
  exact ⟨W_of, hAnchor, hType0, hBdryFans, hCross⟩


theorem cut2sh_single_star_vfan_piece_spec : ∀ (M : ℕ) (u₀ : Fin M) (W : List (Fin M)) (V_bdry : Finset (Fin M)),
      3 ≤ W.length →
      W.Nodup →
      u₀ ∉ W →
      u₀ ∈ V_bdry →
      (∀ r : Fin W.length, W[r.val]'r.isLt ∈ V_bdry ↔ (r.val = 0 ∨ r.val = W.length - 1)) →
      let starTris : List (Finset (Fin M)) := (List.finRange (W.length - 1)).map (fun j =>
        ({u₀,
          W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
      let S_star := surf2Carrier M starTris
      ∃ F_fan : ℝ × (Fin M → ℝ) → (Fin M → ℝ),
        ContinuousOn F_fan (Set.Icc (0 : ℝ) 1 ×ˢ S_star) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star, F_fan (τ, z) ∈ S_star) ∧
        (∀ z ∈ S_star, F_fan (0, z) = z ∧ (∑ u ∈ V_bdry, F_fan (1, z) u) < 1 / 4) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          (∑ u ∈ V_bdry, F_fan (τ, z) u) ≤ ∑ u ∈ V_bdry, z u) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          z u₀ = 0 → (∀ u ∈ V_bdry, z u = 0) → F_fan (τ, z) = z) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ h0 : 0 < W.length, ∀ h1 : 1 < W.length,
            F_fan (τ, (1 - t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M → ℝ) +
              t • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M → ℝ)) =
              (1 - max τ t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M → ℝ) +
              (max τ t) • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M → ℝ)) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ hL1 : W.length - 1 < W.length, ∀ hL2 : W.length - 2 < W.length,
            F_fan (τ, (1 - t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M → ℝ) +
              t • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M → ℝ)) =
              (1 - max τ t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M → ℝ) +
              (max τ t) • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M → ℝ)) :=
by
  intro M u₀ W V_bdry hL3 hWNodup hu_not hu_in hW_bdry starTris S_star
  let L : ℕ := W.length
  have hL3' : 3 ≤ L := hL3
  let K : ℕ := L - 1
  have hK2 : 2 ≤ K := by omega
  have hKL : K + 1 = L := by omega
  have hKL_lt : K < L := by omega
  let e : Fin M → (Fin M → ℝ) := fun u => Pi.single u (1 : ℝ)
  let vOf : ℕ → Fin M := fun r => W.getD r u₀
  let eOf : ℕ → (Fin M → ℝ) := fun r => e (vOf r)
  have hvOf_eq : ∀ (r : ℕ) (hr : r < L), vOf r = W[r]'hr :=
    fun r hr => List.getD_eq_getElem W u₀ hr
  have hvOf_inj : ∀ {r₁ r₂ : ℕ}, r₁ < L → r₂ < L → (vOf r₁ = vOf r₂ ↔ r₁ = r₂) := by
    intro r₁ r₂ hr₁ hr₂
    rw [hvOf_eq r₁ hr₁, hvOf_eq r₂ hr₂]
    exact hWNodup.getElem_inj_iff
  have hu_ne_vOf : ∀ {r : ℕ}, r < L → u₀ ≠ vOf r := by
    intro r hr hEq
    rw [hvOf_eq r hr] at hEq
    exact hu_not (hEq ▸ List.getElem_mem hr)
  have hvOf_bdry : ∀ {r : ℕ}, r < L → (vOf r ∈ V_bdry ↔ (r = 0 ∨ r = K)) := by
    intro r hr
    rw [hvOf_eq r hr]
    exact hW_bdry ⟨r, hr⟩
  
  let δ : ℝ := if L = 3 then 0 else 1 / 8
  let ρ : ℝ := 1 - δ
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; split_ifs <;> norm_num
  have hδ_le : δ ≤ 1 / 8 := by dsimp [δ]; split_ifs <;> norm_num
  have hρ_ge : 7 / 8 ≤ ρ := by dsimp [ρ, δ]; split_ifs <;> norm_num
  have hρ_le_one : ρ ≤ 1 := by dsimp [ρ, δ]; split_ifs <;> norm_num
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hδρ : δ + ρ = 1 := by dsimp [ρ]; ring
  let ξ : ℕ → ℝ := fun r =>
    if r = 0 then -1
    else if r < K then -δ + 2 * δ * (((r - 1 : ℕ) : ℝ) / ((K - 2 : ℕ) : ℝ))
    else ((r - K : ℕ) : ℝ) + 1
  have hξ0 : ξ 0 = -1 := rfl
  have hξK : ξ K = 1 := by
    have hK_ne0 : K ≠ 0 := by omega
    simp [ξ, hK_ne0]
  have hξ1 : ξ 1 = -δ := by
    have h1_lt : 1 < K := by omega
    simp [ξ, h1_lt]
  have hξK1 : ξ (K - 1) = δ := by
    have hK1_ne0 : K - 1 ≠ 0 := by omega
    have hK1_lt : K - 1 < K := by omega
    dsimp only [ξ]
    simp only [hK1_ne0, hK1_lt, ↓reduceIte]
    by_cases hL_eq : L = 3
    · have hδ0 : δ = 0 := by simp [δ, hL_eq]
      rw [hδ0]; ring
    · have hK2_pos : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K - 2 by omega)
      have hsub : K - 1 - 1 = K - 2 := by omega
      rw [hsub, div_self (ne_of_gt hK2_pos)]
      ring
  have hξ_step : ∀ r : ℕ, ξ r < ξ (r + 1) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0
      rw [hξ0, hξ1]
      linarith
    · by_cases hr_lt : r < K
      · by_cases hr1_lt : r + 1 < K
        · have hL_ne3 : L ≠ 3 := by omega
          have hδ18 : δ = 1 / 8 := by simp [δ, hL_ne3]
          have hD_pos : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < K - 2 by omega)
          have hr1_ne0 : r + 1 ≠ 0 := by omega
          have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
          have hξr : ξ r = -δ + 2 * δ * (((r - 1 : ℕ) : ℝ) / ((K - 2 : ℕ) : ℝ)) := by
            dsimp only [ξ]; simp only [hr0, hr_lt, ↓reduceIte]
          have hξr1 : ξ (r + 1) = -δ + 2 * δ * ((((r - 1 : ℕ) : ℝ) + 1) / ((K - 2 : ℕ) : ℝ)) := by
            dsimp only [ξ]; simp only [hr1_ne0, hr1_lt, ↓reduceIte, hsub]; push_cast; rfl
          rw [hξr, hξr1, add_div, mul_add]
          have hpos : 0 < 2 * δ * (1 / ((K - 2 : ℕ) : ℝ)) := by
            rw [hδ18]
            exact mul_pos (by norm_num) (one_div_pos.mpr hD_pos)
          linarith
        · have hr_eq : r = K - 1 := by omega
          have hr1_eq : r + 1 = K := by omega
          rw [hr1_eq, hr_eq, hξK1, hξK]
          linarith
      · have hr1_ne0 : r + 1 ≠ 0 := by omega
        have hr1_nlt : ¬ (r + 1 < K) := by omega
        have hsub : r + 1 - K = (r - K) + 1 := by omega
        have hξr : ξ r = ((r - K : ℕ) : ℝ) + 1 := by
          dsimp only [ξ]; simp only [hr0, hr_lt, ↓reduceIte]
        have hξr1 : ξ (r + 1) = (((r - K : ℕ) : ℝ) + 1) + 1 := by
          dsimp only [ξ]; simp only [hr1_ne0, hr1_nlt, ↓reduceIte, hsub]; push_cast; rfl
        rw [hξr, hξr1]
        linarith
  have hξ_strict : StrictMono ξ := strictMono_nat_of_lt_succ hξ_step
  have hξ_mono : Monotone ξ := hξ_strict.monotone
  have hξ_diff_pos : ∀ j : ℕ, 0 < ξ (j + 1) - ξ j := fun j => sub_pos.mpr (hξ_step j)
  have hξ_int_abs : ∀ {r : ℕ}, 1 ≤ r → r ≤ K - 1 → |ξ r| ≤ δ := by
    intro r hr1 hrK1
    exact abs_le.mpr ⟨by linarith [hξ_mono hr1, hξ1], by linarith [hξ_mono hrK1, hξK1]⟩
  
  let θ : ℕ → ℝ × ℝ → ℝ := fun j q =>
    max 0 (min q.2 ((q.1 - ξ j * q.2) / (ξ (j + 1) - ξ j)))
  let Ψ_W : ℝ × ℝ → (Fin M → ℝ) := fun q =>
    (1 - q.2) • e u₀ + q.2 • eOf 0 +
      ∑ j ∈ Finset.range K, θ j q • (eOf (j + 1) - eOf j)
  let x : (Fin M → ℝ) → ℝ := fun z =>
    ∑ r ∈ Finset.range L, ξ r * z (vOf r)
  let y : (Fin M → ℝ) → ℝ := fun z => 1 - z u₀
  let c : ℝ → ℝ := fun τ => 1 - ρ * τ
  let x' : ℝ → (Fin M → ℝ) → ℝ := fun τ z => max (-c τ) (min (c τ) (x z))
  let y' : ℝ → (Fin M → ℝ) → ℝ := fun τ z => max (y z) (|x' τ z| + ρ * τ)
  let F_fan : ℝ × (Fin M → ℝ) → (Fin M → ℝ) := fun p => Ψ_W (x' p.1 p.2, y' p.1 p.2)
  have hCont_θ : ∀ j : ℕ, Continuous (θ j) := fun j =>
    continuous_const.max (continuous_snd.min
      ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const _))
  have hCont_Ψ : Continuous Ψ_W :=
    (((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_const)).add
      (continuous_finsetSum _ fun j _ => (hCont_θ j).smul continuous_const)
  have hCont_x : Continuous (fun p : ℝ × (Fin M → ℝ) => x p.2) :=
    continuous_finsetSum _ fun r _ =>
      continuous_const.mul ((continuous_apply (vOf r)).comp continuous_snd)
  have hCont_y : Continuous (fun p : ℝ × (Fin M → ℝ) => y p.2) :=
    continuous_const.sub ((continuous_apply u₀).comp continuous_snd)
  have hCont_c : Continuous (fun p : ℝ × (Fin M → ℝ) => c p.1) :=
    continuous_const.sub (continuous_const.mul continuous_fst)
  have hCont_x' : Continuous (fun p : ℝ × (Fin M → ℝ) => x' p.1 p.2) :=
    hCont_c.neg.max (hCont_c.min hCont_x)
  have hCont_y' : Continuous (fun p : ℝ × (Fin M → ℝ) => y' p.1 p.2) :=
    hCont_y.max (hCont_x'.abs.add (continuous_const.mul continuous_fst))
  have hCont_F : Continuous F_fan := hCont_Ψ.comp (hCont_x'.prodMk hCont_y')
  
  have hΨ_sector : ∀ (q : ℝ × ℝ) (j₀ : ℕ),
      0 ≤ q.2 → j₀ < K → ξ j₀ * q.2 ≤ q.1 → q.1 ≤ ξ (j₀ + 1) * q.2 →
      let μ := (q.1 - ξ j₀ * q.2) / (ξ (j₀ + 1) - ξ j₀)
      0 ≤ μ ∧ μ ≤ q.2 ∧
      Ψ_W q = (1 - q.2) • e u₀ + (q.2 - μ) • eOf j₀ + μ • eOf (j₀ + 1) := by
    intro q j₀ hq2 hj₀ hlo hhi μ
    have hΔ : 0 < ξ (j₀ + 1) - ξ j₀ := hξ_diff_pos j₀
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (le_of_lt hΔ)
    have hμq2 : μ ≤ q.2 := (div_le_iff₀ hΔ).mpr (by linarith)
    refine ⟨hμ0, hμq2, ?_⟩
    have hθ_eq : θ j₀ q = μ := by
      dsimp only [θ, μ]
      rw [min_eq_right hμq2, max_eq_right hμ0]
    have h_pre : ∑ j ∈ Finset.range j₀, θ j q • (eOf (j + 1) - eOf j) =
        q.2 • eOf j₀ - q.2 • eOf 0 := by
      have hcongr : ∀ j ∈ Finset.range j₀,
          θ j q • (eOf (j + 1) - eOf j) = q.2 • eOf (j + 1) - q.2 • eOf j := by
        intro j hj
        have hj1_le : j + 1 ≤ j₀ := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hξ_le : ξ (j + 1) * q.2 ≤ ξ j₀ * q.2 :=
          mul_le_mul_of_nonneg_right (hξ_mono hj1_le) hq2
        have hΔj : 0 < ξ (j + 1) - ξ j := hξ_diff_pos j
        have hq2_le : q.2 ≤ (q.1 - ξ j * q.2) / (ξ (j + 1) - ξ j) :=
          (le_div_iff₀ hΔj).mpr (by linarith)
        have hθj : θ j q = q.2 := by
          dsimp only [θ]
          rw [min_eq_left hq2_le, max_eq_right hq2]
        rw [hθj, smul_sub]
      rw [Finset.sum_congr rfl hcongr]
      exact Finset.sum_range_sub (fun j => q.2 • eOf j) j₀
    have h_suf : ∑ j ∈ Finset.Ico (j₀ + 1) K, θ j q • (eOf (j + 1) - eOf j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_ge : j₀ + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hξ_ge : ξ (j₀ + 1) * q.2 ≤ ξ j * q.2 :=
        mul_le_mul_of_nonneg_right (hξ_mono hj_ge) hq2
      have hΔj : 0 < ξ (j + 1) - ξ j := hξ_diff_pos j
      have hfrac_le : (q.1 - ξ j * q.2) / (ξ (j + 1) - ξ j) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hΔj)
      have hθj : θ j q = 0 := by
        dsimp only [θ]
        exact max_eq_left (le_trans (min_le_right _ _) hfrac_le)
      rw [hθj, zero_smul]
    dsimp only [Ψ_W]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj₀),
      Finset.sum_range_succ, h_pre, hθ_eq, h_suf]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  
  have hExists_sector : ∀ q : ℝ × ℝ,
      0 ≤ q.2 → |q.1| ≤ q.2 →
      ∃ j₀ < K, ξ j₀ * q.2 ≤ q.1 ∧ q.1 ≤ ξ (j₀ + 1) * q.2 := by
    intro q hq2 hq_abs
    obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hq_abs
    have hInd : ∀ m : ℕ, 1 ≤ m → q.1 ≤ ξ m * q.2 →
        ∃ j < m, ξ j * q.2 ≤ q.1 ∧ q.1 ≤ ξ (j + 1) * q.2 := by
      intro m
      induction m with
      | zero =>
        intro hm; omega
      | succ m ih =>
        intro _ hm1
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨0, Nat.zero_lt_one, by rw [hξ0]; linarith, hm1⟩
        · by_cases hle : q.1 ≤ ξ m * q.2
          · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hle
            exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, le_of_not_ge hle, hm1⟩
    exact hInd K (by omega) (by rw [hξK]; linarith)
  
  have hComb3_mem : ∀ (a b d : Fin M) (α₀ α₁ α₂ : ℝ),
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • e a + α₁ • e b + α₂ • e d ∈ simplexCarrier M {a, b, d} := by
    intro a b d α₀ α₁ α₂ h0 h1 h2 hsum
    have hSingle_nonneg : ∀ (v i : Fin M), 0 ≤ e v i := by
      intro v i; dsimp [e]; rw [Pi.single_apply]; split_ifs <;> norm_num
    have hSingle_sum : ∀ v : Fin M, ∑ i : Fin M, e v i = 1 :=
      fun v => Fintype.sum_pi_single' v (1 : ℝ)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg h0 (hSingle_nonneg a i))
        (mul_nonneg h1 (hSingle_nonneg b i))) (mul_nonneg h2 (hSingle_nonneg d i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingle_sum, mul_one]
      exact hsum
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hia, hib, hid⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e,
        Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hid, mul_zero, add_zero]
  have hStarTri_mem : ∀ {j : ℕ}, j < K →
      ({u₀, vOf j, vOf (j + 1)} : Finset (Fin M)) ∈ starTris := by
    intro j hj
    dsimp only [starTris]
    refine List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    have hj_lt : j < L := by omega
    have hj1_lt : j + 1 < L := by omega
    rw [hvOf_eq j hj_lt, hvOf_eq (j + 1) hj1_lt]
  have hΨ_mem : ∀ q : ℝ × ℝ, 0 ≤ q.2 → q.2 ≤ 1 → |q.1| ≤ q.2 → Ψ_W q ∈ S_star := by
    intro q hq0 hq1 hq_abs
    obtain ⟨j₀, hj₀, hlo, hhi⟩ := hExists_sector q hq0 hq_abs
    obtain ⟨hμ0, hμq2, hEq⟩ := hΨ_sector q j₀ hq0 hj₀ hlo hhi
    refine ⟨{u₀, vOf j₀, vOf (j₀ + 1)}, hStarTri_mem hj₀, ?_⟩
    rw [hEq]
    exact hComb3_mem u₀ (vOf j₀) (vOf (j₀ + 1)) _ _ _
      (by linarith) (by linarith) hμ0 (by ring)
  
  let bdrySum : (Fin M → ℝ) → ℝ := fun v => ∑ u ∈ V_bdry, v u
  have hBdry_e : ∀ w : Fin M, bdrySum (e w) = if w ∈ V_bdry then 1 else 0 :=
    fun w => Finset.sum_pi_single' w (1 : ℝ) V_bdry
  have hBdry_u0 : bdrySum (e u₀) = 1 := by rw [hBdry_e]; simp only [hu_in, ↓reduceIte]
  have hBdry_0 : bdrySum (eOf 0) = 1 := by
    have hmem : vOf 0 ∈ V_bdry := (hvOf_bdry (by omega)).mpr (Or.inl rfl)
    dsimp only [eOf]; rw [hBdry_e]; simp only [hmem, ↓reduceIte]
  have hBdry_K : bdrySum (eOf K) = 1 := by
    have hmem : vOf K ∈ V_bdry := (hvOf_bdry hKL_lt).mpr (Or.inr rfl)
    dsimp only [eOf]; rw [hBdry_e]; simp only [hmem, ↓reduceIte]
  have hBdry_int : ∀ {r : ℕ}, 1 ≤ r → r < K → bdrySum (eOf r) = 0 := by
    intro r hr1 hrK
    have hrL : r < L := by omega
    have hnot : vOf r ∉ V_bdry := by
      rw [hvOf_bdry hrL]; omega
    dsimp only [eOf]; rw [hBdry_e]; simp only [hnot, ↓reduceIte]
  have hΨ_bdry : ∀ q : ℝ × ℝ, 0 ≤ q.2 → |q.1| ≤ q.2 →
      bdrySum (Ψ_W q) = (1 - q.2) + max 0 ((|q.1| - δ * q.2) / ρ) := by
    intro q hq2 hq_abs
    obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hq_abs
    have hLin : bdrySum (Ψ_W q) = (1 - q.2) * bdrySum (e u₀) + q.2 * bdrySum (eOf 0) +
        ∑ j ∈ Finset.range K, θ j q * (bdrySum (eOf (j + 1)) - bdrySum (eOf j)) := by
      dsimp only [bdrySum, Ψ_W]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hRangeK : ∑ j ∈ Finset.range K, θ j q * (bdrySum (eOf (j + 1)) - bdrySum (eOf j)) =
        -θ 0 q + θ (K - 1) q := by
      have hK_eq : K = (K - 1) + 1 := by omega
      have hK1_pos : 0 < K - 1 := by omega
      rw [hK_eq, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hK1_pos]
      have hMid : ∑ j ∈ Finset.Ico 1 (K - 1),
          θ j q * (bdrySum (eOf (j + 1)) - bdrySum (eOf j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hj1, hjK1⟩ := Finset.mem_Ico.mp hj
        rw [hBdry_int (by omega) (by omega), hBdry_int hj1 (by omega), sub_self, mul_zero]
      rw [hMid, add_zero, ← hK_eq, hBdry_int le_rfl (by omega), hBdry_0,
        hBdry_K, hBdry_int (by omega) (by omega)]
      ring
    rw [hLin, hBdry_u0, hBdry_0, hRangeK]
    have hθ0 : θ 0 q = min q.2 ((q.1 + q.2) / ρ) := by
      have hsub0 : ξ 1 - ξ 0 = ρ := by rw [hξ1, hξ0]; dsimp [ρ]; ring
      have hnum0 : q.1 - ξ 0 * q.2 = q.1 + q.2 := by rw [hξ0]; ring
      have hdiv_nonneg : 0 ≤ (q.1 + q.2) / ρ := div_nonneg (by linarith) (le_of_lt hρ_pos)
      dsimp only [θ]
      rw [zero_add, hsub0, hnum0, max_eq_right (le_min hq2 hdiv_nonneg)]
    have hθK1 : θ (K - 1) q = max 0 ((q.1 - δ * q.2) / ρ) := by
      have hK1_succ : K - 1 + 1 = K := by omega
      have hsubK : ξ K - ξ (K - 1) = ρ := by rw [hξK, hξK1]
      have hdiv_le : (q.1 - δ * q.2) / ρ ≤ q.2 :=
        (div_le_iff₀ hρ_pos).mpr (by dsimp [ρ]; nlinarith)
      dsimp only [θ]
      rw [hK1_succ, hsubK, hξK1, min_eq_right hdiv_le]
    rw [hθ0, hθK1]
    rcases le_total q.1 0 with hq1_neg | hq1_pos
    · have habs : |q.1| = -q.1 := abs_of_nonpos hq1_neg
      have hK1_zero : max 0 ((q.1 - δ * q.2) / ρ) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hρ_pos))
      have hId : (-q.1 - δ * q.2) / ρ = q.2 - (q.1 + q.2) / ρ := by
        field_simp
        dsimp only [ρ]
        ring
      rw [habs, hK1_zero, hId]
      rcases le_total q.2 ((q.1 + q.2) / ρ) with hmin | hmin
      · rw [min_eq_left hmin, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hmin, max_eq_right (by linarith)]; ring
    · have habs : |q.1| = q.1 := abs_of_nonneg hq1_pos
      have hq2_le : q.2 ≤ (q.1 + q.2) / ρ :=
        (le_div_iff₀ hρ_pos).mpr (by nlinarith)
      rw [habs, min_eq_left hq2_le]
      ring
  
  have hUnpack_S : ∀ z ∈ S_star,
      ∃ j < K, z ∈ simplexCarrier M {u₀, vOf j, vOf (j + 1)} := by
    rintro z ⟨f, hf, hz⟩
    obtain ⟨jf, _, rfl⟩ := List.mem_map.mp hf
    refine ⟨jf.val, jf.isLt, ?_⟩
    have hj_lt : jf.val < L := by omega
    have hj1_lt : jf.val + 1 < L := by omega
    rwa [hvOf_eq jf.val hj_lt, hvOf_eq (jf.val + 1) hj1_lt]
  have hTri_coords : ∀ (j : ℕ) (z : Fin M → ℝ),
      j < K → z ∈ simplexCarrier M {u₀, vOf j, vOf (j + 1)} →
      let a := vOf j
      let b := vOf (j + 1)
      0 ≤ z u₀ ∧ 0 ≤ z a ∧ 0 ≤ z b ∧
      z u₀ + z a + z b = 1 ∧
      y z = z a + z b ∧
      0 ≤ y z ∧ y z ≤ 1 ∧
      z = z u₀ • e u₀ + z a • e a + z b • e b ∧
      x z = ξ j * z a + ξ (j + 1) * z b ∧
      ξ j * y z ≤ x z ∧ x z ≤ ξ (j + 1) * y z ∧
      |x z| ≤ y z := by
    intro j z hj ⟨hz_nonneg, hz_sum, hz_supp⟩ a b
    have hj_lt : j < L := by omega
    have hj1_lt : j + 1 < L := by omega
    have hu_a : u₀ ≠ a := hu_ne_vOf hj_lt
    have hu_b : u₀ ≠ b := hu_ne_vOf hj1_lt
    have ha_b : a ≠ b := mt (hvOf_inj hj_lt hj1_lt).mp (by omega)
    have hzu0 : 0 ≤ z u₀ := hz_nonneg u₀
    have hza : 0 ≤ z a := hz_nonneg a
    have hzb : 0 ≤ z b := hz_nonneg b
    have hsum3 : z u₀ + z a + z b = 1 := by
      have hsub : ∑ i ∈ ({u₀, a, b} : Finset (Fin M)), z i = ∑ i : Fin M, z i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz_supp i hi
      have hu_not_ab : u₀ ∉ ({a, b} : Finset (Fin M)) := by
        simp [hu_a, hu_b]
      have ha_not_b : a ∉ ({b} : Finset (Fin M)) := by
        simp [ha_b]
      rw [Finset.sum_insert hu_not_ab, Finset.sum_insert ha_not_b,
        Finset.sum_singleton, hz_sum] at hsub
      linarith
    have hy_eq : y z = z a + z b := by dsimp [y]; linarith
    have hy0 : 0 ≤ y z := by linarith
    have hy1 : y z ≤ 1 := by linarith
    have hz_decomp : z = z u₀ • e u₀ + z a • e a + z b • e b := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
      by_cases hi0 : i = u₀
      · subst hi0; simp [hu_a, hu_b]
      · by_cases hia : i = a
        · subst hia; simp [hi0, ha_b]
        · by_cases hib : i = b
          · subst hib; simp [hi0, hia]
          · have hi_out : i ∉ ({u₀, a, b} : Finset (Fin M)) := by simp [hi0, hia, hib]
            simp [hi0, hia, hib, hz_supp i hi_out]
    have hx_eq : x z = ξ j * z a + ξ (j + 1) * z b := by
      dsimp only [x]
      have hsub_r : ({j, j + 1} : Finset ℕ) ⊆ Finset.range L := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rw [Finset.mem_range]
        rcases hr with rfl | rfl <;> omega
      have hzero_r : ∀ r ∈ Finset.range L, r ∉ ({j, j + 1} : Finset ℕ) →
          ξ r * z (vOf r) = 0 := by
        intro r hr hnot
        have hr_lt : r < L := Finset.mem_range.mp hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hvr_u : vOf r ≠ u₀ := (hu_ne_vOf hr_lt).symm
        have hvr_a : vOf r ≠ a := mt (hvOf_inj hr_lt hj_lt).mp hnot.1
        have hvr_b : vOf r ≠ b := mt (hvOf_inj hr_lt hj1_lt).mp hnot.2
        have hvr_out : vOf r ∉ ({u₀, a, b} : Finset (Fin M)) := by
          simp [hvr_u, hvr_a, hvr_b]
        rw [hz_supp (vOf r) hvr_out, mul_zero]
      rw [← Finset.sum_subset hsub_r hzero_r, Finset.sum_pair (by omega)]
    have hx_lo : ξ j * y z ≤ x z := by
      rw [hx_eq, hy_eq, mul_add]
      linarith [mul_le_mul_of_nonneg_right (le_of_lt (hξ_step j)) hzb]
    have hx_hi : x z ≤ ξ (j + 1) * y z := by
      rw [hx_eq, hy_eq, mul_add]
      linarith [mul_le_mul_of_nonneg_right (le_of_lt (hξ_step j)) hza]
    have hx_abs : |x z| ≤ y z := by
      have hlo0 : -y z ≤ x z := by
        have h0j : ξ 0 * y z ≤ ξ j * y z :=
          mul_le_mul_of_nonneg_right (hξ_mono (Nat.zero_le j)) hy0
        rw [hξ0] at h0j; linarith
      have hhiK : x z ≤ y z := by
        have hjK : ξ (j + 1) * y z ≤ ξ K * y z :=
          mul_le_mul_of_nonneg_right (hξ_mono (Nat.succ_le_of_lt hj)) hy0
        rw [hξK] at hjK; linarith
      exact abs_le.mpr ⟨hlo0, hhiK⟩
    exact ⟨hzu0, hza, hzb, hsum3, hy_eq, hy0, hy1, hz_decomp, hx_eq, hx_lo, hx_hi, hx_abs⟩
  
  have hΨ_id : ∀ z ∈ S_star, Ψ_W (x z, y z) = z := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := hUnpack_S z hz
    obtain ⟨_, _, _, _, hy_eq, hy0, _, hz_decomp, hx_eq, hx_lo, hx_hi, _⟩ :=
      hTri_coords j z hj hzj
    obtain ⟨_, _, hEq⟩ := hΨ_sector (x z, y z) j hy0 hj hx_lo hx_hi
    have hΔ_ne : ξ (j + 1) - ξ j ≠ 0 := ne_of_gt (hξ_diff_pos j)
    have hμ_val : (x z - ξ j * y z) / (ξ (j + 1) - ξ j) = z (vOf (j + 1)) := by
      rw [hx_eq, hy_eq,
        show ξ j * z (vOf j) + ξ (j + 1) * z (vOf (j + 1)) -
            ξ j * (z (vOf j) + z (vOf (j + 1))) =
          (ξ (j + 1) - ξ j) * z (vOf (j + 1)) by ring,
        mul_div_cancel_left₀ _ hΔ_ne]
    rw [hEq, hμ_val]
    have h1y : 1 - y z = z u₀ := by dsimp [y]; ring
    have hy_sub : y z - z (vOf (j + 1)) = z (vOf j) := by linarith
    rw [h1y, hy_sub]
    exact hz_decomp.symm
  
  have hClamp : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
      0 ≤ c τ ∧
      |x' τ z| ≤ c τ ∧
      |x' τ z| ≤ |x z| ∧
      0 ≤ y z ∧
      y z ≤ y' τ z ∧
      0 ≤ y' τ z ∧
      y' τ z ≤ 1 ∧
      |x' τ z| ≤ y' τ z ∧
      |x z| ≤ y z := by
    intro τ ⟨hτ0, hτ1⟩ z hz
    obtain ⟨j, hj, hzj⟩ := hUnpack_S z hz
    obtain ⟨_, _, _, _, _, hy0, hy1, _, _, _, _, hx_abs⟩ := hTri_coords j z hj hzj
    have hc_nonneg : 0 ≤ c τ := by
      dsimp [c]; nlinarith
    have hx'_c : |x' τ z| ≤ c τ :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hx'_x : |x' τ z| ≤ |x z| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact le_trans (le_min (by linarith [abs_nonneg (x z)]) (neg_abs_le (x z)))
          (le_max_right _ _)
      · exact max_le (by linarith [abs_nonneg (x z)])
          (le_trans (min_le_right _ _) (le_abs_self (x z)))
    have hy_le_y' : y z ≤ y' τ z := le_max_left _ _
    have hy'_nonneg : 0 ≤ y' τ z := le_trans hy0 hy_le_y'
    have hy'_le1 : y' τ z ≤ 1 := by
      refine max_le hy1 ?_
      have h1 : c τ + ρ * τ = 1 := by dsimp [c]; ring
      linarith
    have hx'_le_y' : |x' τ z| ≤ y' τ z :=
      le_trans (by nlinarith) (le_max_right (y z) (|x' τ z| + ρ * τ))
    exact ⟨hc_nonneg, hx'_c, hx'_x, hy0, hy_le_y', hy'_nonneg, hy'_le1, hx'_le_y', hx_abs⟩
  
  refine ⟨F_fan, hCont_F.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro τ hτ z hz
    obtain ⟨_, _, _, _, _, hy'0, hy'1, hx'y', _⟩ := hClamp τ hτ z hz
    exact hΨ_mem (x' τ z, y' τ z) hy'0 hy'1 hx'y'
  · 
    intro z hz
    constructor
    · obtain ⟨j, hj, hzj⟩ := hUnpack_S z hz
      obtain ⟨_, _, _, _, _, _, hy1, _, _, _, _, hx_abs⟩ := hTri_coords j z hj hzj
      obtain ⟨hx_lo1, hx_hi1⟩ := abs_le.mp (le_trans hx_abs hy1)
      have hc0 : c 0 = 1 := by dsimp [c]; ring
      have hx'0 : x' 0 z = x z := by
        dsimp only [x']; rw [hc0, min_eq_right hx_hi1, max_eq_right hx_lo1]
      have hy'0 : y' 0 z = y z := by
        dsimp only [y']; rw [hx'0, mul_zero, add_zero, max_eq_left hx_abs]
      dsimp only [F_fan]
      rw [hx'0, hy'0]
      exact hΨ_id z hz
    · have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨_, hx'_c1, _, _, _, hy'0, _, hx'y', _⟩ := hClamp 1 h1_mem z hz
      have hc1 : c 1 = δ := by dsimp [c, ρ]; ring
      rw [hc1] at hx'_c1
      have hy'1_ge : |x' 1 z| + ρ ≤ y' 1 z := by
        have h : |x' 1 z| + ρ * 1 ≤ y' 1 z := le_max_right _ _
        linarith
      have hBdry1 := hΨ_bdry (x' 1 z, y' 1 z) hy'0 hx'y'
      have hnum_nonpos : |x' 1 z| - δ * y' 1 z ≤ 0 := by
        have h1 : δ * (|x' 1 z| + ρ) ≤ δ * y' 1 z :=
          mul_le_mul_of_nonneg_left hy'1_ge hδ_nonneg
        have h2 : |x' 1 z| - δ * (|x' 1 z| + ρ) = ρ * (|x' 1 z| - δ) := by
          dsimp [ρ]; ring
        nlinarith
      have hmax0 : max 0 ((|x' 1 z| - δ * y' 1 z) / ρ) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum_nonpos (le_of_lt hρ_pos))
      change bdrySum (Ψ_W (x' 1 z, y' 1 z)) < 1 / 4
      rw [hBdry1, hmax0, add_zero]
      have habs_nn : 0 ≤ |x' 1 z| := abs_nonneg _
      linarith
  · 
    intro τ hτ z hz
    obtain ⟨_, _, hx'_x, hy0, hy_le_y', hy'0, _, hx'y', hx_abs⟩ := hClamp τ hτ z hz
    have hz_bdry_eq : bdrySum z = bdrySum (Ψ_W (x z, y z)) := by rw [hΨ_id z hz]
    change bdrySum (Ψ_W (x' τ z, y' τ z)) ≤ bdrySum z
    rw [hz_bdry_eq, hΨ_bdry (x' τ z, y' τ z) hy'0 hx'y', hΨ_bdry (x z, y z) hy0 hx_abs]
    have hdiv_le : (|x' τ z| - δ * y' τ z) / ρ ≤ (|x z| - δ * y z) / ρ :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hρ_pos)
    exact add_le_add (by linarith) (max_le_max_left 0 hdiv_le)
  · 
    intro τ ⟨hτ0, hτ1⟩ z hz hzu0 hz_bdry
    obtain ⟨j, hj, hzj⟩ := hUnpack_S z hz
    obtain ⟨_, _, _, _, hy_eq, _, _, _, hx_eq, _, _, _⟩ := hTri_coords j z hj hzj
    have hy1_eq : y z = 1 := by dsimp [y]; linarith
    have hTerm_int : ∀ {r : ℕ}, r ≤ K → |ξ r * z (vOf r)| ≤ δ * z (vOf r) := by
      intro r hrK
      have hr_lt : r < L := by omega
      have hzr_nn : 0 ≤ z (vOf r) := hzj.1 (vOf r)
      by_cases hr0 : r = 0
      · subst hr0
        rw [hz_bdry (vOf 0) ((hvOf_bdry (by omega)).mpr (Or.inl rfl)), mul_zero, abs_zero, mul_zero]
      · by_cases hr_eqK : r = K
        · subst hr_eqK
          rw [hz_bdry (vOf K) ((hvOf_bdry hKL_lt).mpr (Or.inr rfl)), mul_zero, abs_zero, mul_zero]
        · rw [abs_mul, abs_of_nonneg hzr_nn]
          exact mul_le_mul_of_nonneg_right (hξ_int_abs (by omega) (by omega)) hzr_nn
    have hx_le_δ : |x z| ≤ δ := by
      calc |x z| = |ξ j * z (vOf j) + ξ (j + 1) * z (vOf (j + 1))| := by rw [hx_eq]
        _ ≤ |ξ j * z (vOf j)| + |ξ (j + 1) * z (vOf (j + 1))| := abs_add_le _ _
        _ ≤ δ * z (vOf j) + δ * z (vOf (j + 1)) :=
            add_le_add (hTerm_int (by omega)) (hTerm_int (by omega))
        _ = δ * y z := by rw [hy_eq]; ring
        _ = δ := by rw [hy1_eq, mul_one]
    have hδ_le_c : δ ≤ c τ := by dsimp [c, ρ]; nlinarith
    obtain ⟨hx_lo_c, hx_hi_c⟩ := abs_le.mp (le_trans hx_le_δ hδ_le_c)
    have hx'_eq : x' τ z = x z := by
      dsimp only [x']; rw [min_eq_right hx_hi_c, max_eq_right hx_lo_c]
    have hy'_eq : y' τ z = y z := by
      have hle1 : |x z| + ρ * τ ≤ y z := by rw [hy1_eq]; dsimp [ρ]; nlinarith
      dsimp only [y']; rw [hx'_eq, max_eq_left hle1]
    dsimp only [F_fan]
    rw [hx'_eq, hy'_eq]
    exact hΨ_id z hz
  · 
    intro τ ⟨hτ0, hτ1⟩ t ⟨ht0, ht1⟩ h0 h1
    let z_L : Fin M → ℝ := (1 - t) • e (W[0]'h0) + t • e (W[1]'h1)
    have hw0 : W[0]'h0 = vOf 0 := (hvOf_eq 0 h0).symm
    have hw1 : W[1]'h1 = vOf 1 := (hvOf_eq 1 h1).symm
    have hzL_form : z_L = (0 : ℝ) • e u₀ + (1 - t) • eOf 0 + t • eOf 1 := by
      dsimp only [z_L, eOf]; rw [hw0, hw1, zero_smul, zero_add]
    have hzL_mem : z_L ∈ simplexCarrier M {u₀, vOf 0, vOf 1} := by
      rw [hzL_form]
      exact hComb3_mem u₀ (vOf 0) (vOf 1) 0 (1 - t) t le_rfl (by linarith) ht0 (by ring)
    have hu_ne0 : u₀ ≠ vOf 0 := hu_ne_vOf h0
    have hu_ne1 : u₀ ≠ vOf 1 := hu_ne_vOf h1
    have h0_ne1 : vOf 0 ≠ vOf 1 := mt (hvOf_inj h0 h1).mp (by omega)
    have hzL_u0 : z_L u₀ = 0 := by
      dsimp only [z_L, e]; rw [hw0, hw1]
      simp [Pi.single_eq_of_ne hu_ne0, Pi.single_eq_of_ne hu_ne1]
    have hzL_v0 : z_L (vOf 0) = 1 - t := by
      dsimp only [z_L, e]; rw [hw0, hw1]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h0_ne1]
    have hzL_v1 : z_L (vOf 1) = t := by
      dsimp only [z_L, e]; rw [hw0, hw1]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h0_ne1.symm]
    obtain ⟨_, _, _, _, _, _, _, _, hx_zL, _, _, _⟩ :=
      hTri_coords 0 z_L (by omega) hzL_mem
    have hy_zL : y z_L = 1 := by dsimp [y]; rw [hzL_u0]; ring
    have hx_val : x z_L = -(1 - ρ * t) := by
      rw [hx_zL, zero_add, hξ0, hξ1, hzL_v0, hzL_v1]; dsimp [ρ]; ring
    let m : ℝ := max τ t
    have hm0 : 0 ≤ m := le_trans hτ0 (le_max_left τ t)
    have hm1 : m ≤ 1 := max_le hτ1 ht1
    have hx_le_c : x z_L ≤ c τ := by
      rw [hx_val]; dsimp [c, ρ]; nlinarith
    have hx'_val : x' τ z_L = -(1 - ρ * m) := by
      dsimp only [x']
      rw [min_eq_right hx_le_c, hx_val]
      dsimp only [c, m]
      rcases le_total τ t with hle | hle
      · rw [max_eq_right hle, max_eq_right (by nlinarith)]
      · rw [max_eq_left hle, max_eq_left (by nlinarith)]
    have habs_x' : |x' τ z_L| = 1 - ρ * m := by
      rw [hx'_val, abs_neg, abs_of_nonneg (by nlinarith)]
    have hy'_val : y' τ z_L = 1 := by
      have hτ_le_m : τ ≤ m := le_max_left τ t
      dsimp only [y']
      rw [hy_zL, habs_x', max_eq_left (by nlinarith)]
    have hsec_lo : ξ 0 * 1 ≤ -(1 - ρ * m) := by rw [hξ0]; nlinarith
    have hsec_hi : -(1 - ρ * m) ≤ ξ 1 * 1 := by rw [hξ1]; dsimp [ρ]; nlinarith
    obtain ⟨_, _, hEq⟩ := hΨ_sector (-(1 - ρ * m), 1) 0 (by norm_num) (by omega) hsec_lo hsec_hi
    have hμ_eq : (-(1 - ρ * m) - ξ 0 * 1) / (ξ 1 - ξ 0) = m := by
      rw [hξ0, hξ1]
      have hsub0 : -δ - -1 = ρ := by dsimp [ρ]; ring
      have hnum0 : -(1 - ρ * m) - -1 * 1 = ρ * m := by ring
      rw [hsub0, hnum0, mul_div_cancel_left₀ m hρ_ne]
    change Ψ_W (x' τ z_L, y' τ z_L) = (1 - m) • e (W[0]'h0) + m • e (W[1]'h1)
    rw [hx'_val, hy'_val, hEq, zero_add, hμ_eq, sub_self, zero_smul, zero_add]
    dsimp only [eOf]; rw [hw0, hw1]
  · 
    intro τ ⟨hτ0, hτ1⟩ t ⟨ht0, ht1⟩ hL1 hL2
    let z_R : Fin M → ℝ := (1 - t) • e (W[W.length - 1]'hL1) + t • e (W[W.length - 2]'hL2)
    have hWL1 : W[W.length - 1]'hL1 = vOf K := (hvOf_eq K hL1).symm
    have hL2_eq : W.length - 2 = K - 1 := by omega
    have hK1_lt : K - 1 < L := by omega
    have hWL2 : W[W.length - 2]'hL2 = vOf (K - 1) := by
      calc W[W.length - 2]'hL2 = vOf (W.length - 2) := (hvOf_eq (W.length - 2) hL2).symm
        _ = vOf (K - 1) := congrArg vOf hL2_eq
    have hK1_succ : K - 1 + 1 = K := by omega
    have hzR_form : z_R = (0 : ℝ) • e u₀ + t • eOf (K - 1) + (1 - t) • eOf (K - 1 + 1) := by
      dsimp only [z_R, eOf]
      rw [hWL1, hWL2, hK1_succ, zero_smul, zero_add, add_comm]
    have hzR_mem : z_R ∈ simplexCarrier M {u₀, vOf (K - 1), vOf (K - 1 + 1)} := by
      rw [hzR_form]
      exact hComb3_mem u₀ (vOf (K - 1)) (vOf (K - 1 + 1)) 0 t (1 - t)
        le_rfl ht0 (by linarith) (by ring)
    have hu_neK1 : u₀ ≠ vOf (K - 1) := hu_ne_vOf hK1_lt
    have hu_neK : u₀ ≠ vOf K := hu_ne_vOf hKL_lt
    have hK1_neK : vOf (K - 1) ≠ vOf K := mt (hvOf_inj hK1_lt hKL_lt).mp (by omega)
    have hzR_u0 : z_R u₀ = 0 := by
      dsimp only [z_R, e]; rw [hWL1, hWL2]
      simp [Pi.single_eq_of_ne hu_neK, Pi.single_eq_of_ne hu_neK1]
    have hzR_vK1 : z_R (vOf (K - 1)) = t := by
      dsimp only [z_R, e]; rw [hWL1, hWL2]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hK1_neK]
    have hzR_vK : z_R (vOf K) = 1 - t := by
      dsimp only [z_R, e]; rw [hWL1, hWL2]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hK1_neK.symm]
    obtain ⟨_, _, _, _, _, _, _, _, hx_zR, _, _, _⟩ :=
      hTri_coords (K - 1) z_R (by omega) hzR_mem
    have hy_zR : y z_R = 1 := by dsimp [y]; rw [hzR_u0]; ring
    have hx_val : x z_R = 1 - ρ * t := by
      rw [hx_zR, hK1_succ, hξK1, hξK, hzR_vK1, hzR_vK]; dsimp [ρ]; ring
    let m : ℝ := max τ t
    have hm0 : 0 ≤ m := le_trans hτ0 (le_max_left τ t)
    have hm1 : m ≤ 1 := max_le hτ1 ht1
    have hmin_val : min (c τ) (x z_R) = 1 - ρ * m := by
      rw [hx_val]
      dsimp only [c, m]
      rcases le_total τ t with hle | hle
      · rw [min_eq_right (by nlinarith), max_eq_right hle]
      · rw [min_eq_left (by nlinarith), max_eq_left hle]
    have hx'_val : x' τ z_R = 1 - ρ * m := by
      dsimp only [x']
      rw [hmin_val]
      exact max_eq_right (by dsimp [c, ρ]; nlinarith)
    have habs_x' : |x' τ z_R| = 1 - ρ * m := by
      rw [hx'_val, abs_of_nonneg (by nlinarith)]
    have hy'_val : y' τ z_R = 1 := by
      have hτ_le_m : τ ≤ m := le_max_left τ t
      dsimp only [y']
      rw [hy_zR, habs_x', max_eq_left (by nlinarith)]
    have hsec_lo : ξ (K - 1) * 1 ≤ 1 - ρ * m := by rw [hξK1]; dsimp [ρ]; nlinarith
    have hsec_hi : 1 - ρ * m ≤ ξ (K - 1 + 1) * 1 := by rw [hK1_succ, hξK]; nlinarith
    obtain ⟨_, _, hEq⟩ :=
      hΨ_sector (1 - ρ * m, 1) (K - 1) (by norm_num) (by omega) hsec_lo hsec_hi
    have hμ_eq : ((1 - ρ * m) - ξ (K - 1) * 1) / (ξ (K - 1 + 1) - ξ (K - 1)) = 1 - m := by
      rw [hK1_succ, hξK1, hξK]
      have hsubK : 1 - δ = ρ := rfl
      have hnumK : (1 - ρ * m) - δ * 1 = ρ * (1 - m) := by dsimp [ρ]; ring
      rw [hsubK, hnumK, mul_div_cancel_left₀ (1 - m) hρ_ne]
    change Ψ_W (x' τ z_R, y' τ z_R) =
      (1 - m) • e (W[W.length - 1]'hL1) + m • e (W[W.length - 2]'hL2)
    rw [hx'_val, hy'_val, hEq, hμ_eq, sub_self, zero_smul, zero_add,
      show 1 - (1 - m) = m by ring, hK1_succ]
    dsimp only [eOf]
    rw [hWL1, hWL2, add_comm]


theorem cut2sh_paste_star_vfans_on_surf2 : ∀ (N M : ℕ)
      (tris_sd : List (Finset (Fin M)))
      (V_verts B_verts : Finset (Fin N))
      (uOf : Fin N → Fin M)
      (W_of : Fin N → List (Fin M))
      (V_bdry : Finset (Fin M))
      (F_of : Fin N → ℝ × (Fin M → ℝ) → (Fin M → ℝ)),
      B_verts ⊆ V_verts →
      (∀ T ∈ tris_sd, ∃ v ∈ V_verts, uOf v ∈ T) →
      (∀ T ∈ tris_sd, ∀ v ∈ V_verts, v ∉ B_verts → uOf v ∈ T → Disjoint T V_bdry) →
      (∀ v ∈ B_verts,
        let W := W_of v
        let starTris := (List.finRange (W.length - 1)).map (fun j =>
          ({uOf v,
            W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
            W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
        3 ≤ W.length ∧
        W.Nodup ∧
        uOf v ∉ W ∧
        (∀ T : Finset (Fin M), (T ∈ tris_sd ∧ uOf v ∈ T) ↔ T ∈ starTris)) →
      (∀ T₁ ∈ tris_sd, ∀ T₂ ∈ tris_sd, ∀ v₁ ∈ V_verts, ∀ v₂ ∈ V_verts,
        v₁ ≠ v₂ → uOf v₁ ∈ T₁ → uOf v₂ ∈ T₂ →
        uOf v₁ ∉ T₂ ∧ uOf v₂ ∉ T₁ ∧
        (Disjoint (T₁ ∩ T₂) V_bdry ∨
         (v₁ ∈ B_verts ∧ v₂ ∈ B_verts ∧
          ∃ q_end q_adj : Fin M,
            q_end ≠ q_adj ∧
            T₁ ∩ T₂ = {q_end, q_adj} ∧
            ((∃ h0 : 0 < (W_of v₁).length, ∃ h1 : 1 < (W_of v₁).length,
                (W_of v₁)[0]'h0 = q_end ∧ (W_of v₁)[1]'h1 = q_adj) ∨
             (∃ hL1 : (W_of v₁).length - 1 < (W_of v₁).length,
              ∃ hL2 : (W_of v₁).length - 2 < (W_of v₁).length,
                (W_of v₁)[(W_of v₁).length - 1]'hL1 = q_end ∧
                (W_of v₁)[(W_of v₁).length - 2]'hL2 = q_adj)) ∧
            ((∃ h0 : 0 < (W_of v₂).length, ∃ h1 : 1 < (W_of v₂).length,
                (W_of v₂)[0]'h0 = q_end ∧ (W_of v₂)[1]'h1 = q_adj) ∨
             (∃ hL1 : (W_of v₂).length - 1 < (W_of v₂).length,
              ∃ hL2 : (W_of v₂).length - 2 < (W_of v₂).length,
                (W_of v₂)[(W_of v₂).length - 1]'hL1 = q_end ∧
                (W_of v₂)[(W_of v₂).length - 2]'hL2 = q_adj))))) →
      (∀ v ∈ B_verts,
        let W := W_of v
        let starTris := (List.finRange (W.length - 1)).map (fun j =>
          ({uOf v,
            W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
            W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
        let S_star := surf2Carrier M starTris
        ContinuousOn (F_of v) (Set.Icc (0 : ℝ) 1 ×ˢ S_star) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star, F_of v (τ, z) ∈ S_star) ∧
        (∀ z ∈ S_star, F_of v (0, z) = z ∧ (∑ u ∈ V_bdry, F_of v (1, z) u) < 1 / 4) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          (∑ u ∈ V_bdry, F_of v (τ, z) u) ≤ ∑ u ∈ V_bdry, z u) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          z (uOf v) = 0 → (∀ u ∈ V_bdry, z u = 0) → F_of v (τ, z) = z) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ h0 : 0 < W.length, ∀ h1 : 1 < W.length,
            F_of v (τ, (1 - t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M → ℝ) +
              t • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M → ℝ)) =
              (1 - max τ t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M → ℝ) +
              (max τ t) • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M → ℝ)) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ hL1 : W.length - 1 < W.length, ∀ hL2 : W.length - 2 < W.length,
            F_of v (τ, (1 - t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M → ℝ) +
              t • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M → ℝ)) =
              (1 - max τ t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M → ℝ) +
              (max τ t) • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M → ℝ))) →
      let S_all := surf2Carrier M tris_sd
      ∃ R : ℝ × (Fin M → ℝ) → (Fin M → ℝ),
        ContinuousOn R (Set.Icc (0 : ℝ) 1 ×ˢ S_all) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_all, R (τ, z) ∈ S_all) ∧
        (∀ z ∈ S_all, R (0, z) = z ∧ (∑ u ∈ V_bdry, R (1, z) u) < 1 / 4) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_all,
          (∑ u ∈ V_bdry, z u) < 1 / 4 → (∑ u ∈ V_bdry, R (τ, z) u) < 1 / 4) :=
by
  intro N M tris_sd V_verts B_verts uOf W_of V_bdry F_of
    hB_sub hAnchor hType0 hBdryFans hCross hF_spec S_all
  have hClosedSimp : ∀ s : Finset (Fin M), IsClosed (simplexCarrier M s) := by
    intro s
    have hEq : simplexCarrier M s =
        ((⋂ i : Fin M, {w : Fin M → ℝ | 0 ≤ w i}) ∩
         {w : Fin M → ℝ | ∑ i : Fin M, w i = 1}) ∩
        (⋂ i : Fin M, if i ∈ s then Set.univ else {w : Fin M → ℝ | w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun i => ?_⟩
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, h3 i hi]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun i hi => ?_⟩
        have h3i := h3 i
        simp [hi] at h3i
        exact h3i
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      exact isClosed_univ
    · simp only [hi, ↓reduceIte]
      exact isClosed_eq (continuous_apply i) continuous_const
  have hClosedSurf : ∀ L : List (Finset (Fin M)), IsClosed (surf2Carrier M L) := by
    intro L
    have hEq : surf2Carrier M L = ⋃ T ∈ L.toFinset, simplexCarrier M T := by
      ext w
      simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, List.mem_toFinset]
    rw [hEq]
    exact isClosed_biUnion_finset fun T _ => hClosedSimp T
  have hClosedCyl : ∀ L : List (Finset (Fin M)),
      IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ surf2Carrier M L) :=
    fun L => isClosed_Icc.prod (hClosedSurf L)
  have hTwoPtBary : ∀ {T₁ T₂ : Finset (Fin M)} {z : Fin M → ℝ} {q_end q_adj : Fin M},
      z ∈ simplexCarrier M T₁ →
      z ∈ simplexCarrier M T₂ →
      q_end ≠ q_adj →
      T₁ ∩ T₂ = {q_end, q_adj} →
      z q_adj ∈ Set.Icc (0 : ℝ) 1 ∧
      z = (1 - z q_adj) • (Pi.single q_end (1 : ℝ) : Fin M → ℝ) +
          (z q_adj) • (Pi.single q_adj (1 : ℝ) : Fin M → ℝ) := by
    intro T₁ T₂ z q_end q_adj hz₁ hz₂ hq_ne hInter
    have hz_zero : ∀ i : Fin M, i ∉ ({q_end, q_adj} : Finset (Fin M)) → z i = 0 := by
      intro i hi
      rw [← hInter] at hi
      by_cases hi₁ : i ∈ T₁
      · have hi₂ : i ∉ T₂ := fun h => hi (Finset.mem_inter.mpr ⟨hi₁, h⟩)
        exact hz₂.2.2 i hi₂
      · exact hz₁.2.2 i hi₁
    have hsum_pair : z q_end + z q_adj = 1 := by
      have hsub : ∑ i ∈ ({q_end, q_adj} : Finset (Fin M)), z i = ∑ i : Fin M, z i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_zero i hi)
      rw [Finset.sum_pair hq_ne, hz₁.2.1] at hsub
      exact hsub
    have h0_end : 0 ≤ z q_end := hz₁.1 q_end
    have h0_adj : 0 ≤ z q_adj := hz₁.1 q_adj
    refine ⟨⟨h0_adj, by linarith⟩, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : i = q_end
    · subst h1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hq_ne]
      linarith
    · by_cases h2 : i = q_adj
      · subst h2
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        have hi_not : i ∉ ({q_end, q_adj} : Finset (Fin M)) := by
          simp [h1, h2]
        rw [hz_zero i hi_not]
        ring
  let starTris : Fin N → List (Finset (Fin M)) := fun v =>
    (List.finRange ((W_of v).length - 1)).map (fun j =>
      ({uOf v,
        (W_of v)[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
        (W_of v)[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M)))
  let S_star : Fin N → Set (Fin M → ℝ) := fun v => surf2Carrier M (starTris v)
  let tris_int : List (Finset (Fin M)) :=
    tris_sd.filter (fun T => decide (∀ v ∈ B_verts, uOf v ∉ T))
  let S_int : Set (Fin M → ℝ) := surf2Carrier M tris_int
  have hDisj_int : ∀ T ∈ tris_int, Disjoint T V_bdry := by
    intro T hT
    obtain ⟨hT_sd, hT_dec⟩ := List.mem_filter.mp hT
    have hT_noB : ∀ v ∈ B_verts, uOf v ∉ T := of_decide_eq_true hT_dec
    obtain ⟨v, hv_V, hu_T⟩ := hAnchor T hT_sd
    have hv_notB : v ∉ B_verts := fun hv_B => hT_noB v hv_B hu_T
    exact hType0 T hT_sd v hv_V hv_notB hu_T
  have hSeamEval : ∀ v ∈ B_verts, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ q_end q_adj : Fin M,
        ((∃ h0 : 0 < (W_of v).length, ∃ h1 : 1 < (W_of v).length,
            (W_of v)[0]'h0 = q_end ∧ (W_of v)[1]'h1 = q_adj) ∨
         (∃ hL1 : (W_of v).length - 1 < (W_of v).length,
          ∃ hL2 : (W_of v).length - 2 < (W_of v).length,
            (W_of v)[(W_of v).length - 1]'hL1 = q_end ∧
            (W_of v)[(W_of v).length - 2]'hL2 = q_adj)) →
        F_of v (τ, (1 - t) • (Pi.single q_end (1 : ℝ) : Fin M → ℝ) +
          t • (Pi.single q_adj (1 : ℝ) : Fin M → ℝ)) =
          (1 - max τ t) • (Pi.single q_end (1 : ℝ) : Fin M → ℝ) +
          (max τ t) • (Pi.single q_adj (1 : ℝ) : Fin M → ℝ) := by
    intro v hv τ hτ t ht q_end q_adj hEnd
    rcases hEnd with ⟨h0, h1, he0, he1⟩ | ⟨hL1, hL2, heL1, heL2⟩
    · have h6 := (hF_spec v hv).2.2.2.2.2.1 τ hτ t ht h0 h1
      rw [he0, he1] at h6
      exact h6
    · have h7 := (hF_spec v hv).2.2.2.2.2.2 τ hτ t ht hL1 hL2
      rw [heL1, heL2] at h7
      exact h7
  have hStarAgree : ∀ v₁ ∈ B_verts, ∀ v₂ ∈ B_verts,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star v₁, z ∈ S_star v₂ →
        F_of v₁ (τ, z) = F_of v₂ (τ, z) := by
    intro v₁ hv₁ v₂ hv₂ τ hτ z hz₁_star hz₂_star
    by_cases hvv : v₁ = v₂
    · subst hvv
      rfl
    · obtain ⟨T₁, hT₁_star, hz₁⟩ := id hz₁_star
      obtain ⟨T₂, hT₂_star, hz₂⟩ := id hz₂_star
      obtain ⟨hT₁_sd, hu₁⟩ := ((hBdryFans v₁ hv₁).2.2.2 T₁).mpr hT₁_star
      obtain ⟨hT₂_sd, hu₂⟩ := ((hBdryFans v₂ hv₂).2.2.2 T₂).mpr hT₂_star
      obtain ⟨hu₁_not_T₂, hu₂_not_T₁, hCases⟩ :=
        hCross T₁ hT₁_sd T₂ hT₂_sd v₁ (hB_sub hv₁) v₂ (hB_sub hv₂) hvv hu₁ hu₂
      rcases hCases with hDisj | ⟨_, _, q_end, q_adj, hq_ne, hInter, hEnd₁, hEnd₂⟩
      · have hz_u₁ : z (uOf v₁) = 0 := hz₂.2.2 (uOf v₁) hu₁_not_T₂
        have hz_u₂ : z (uOf v₂) = 0 := hz₁.2.2 (uOf v₂) hu₂_not_T₁
        have hz_bdry : ∀ u ∈ V_bdry, z u = 0 := by
          intro u hu
          have hu_not : u ∉ T₁ ∩ T₂ := Finset.disjoint_right.mp hDisj hu
          by_cases hu₁_mem : u ∈ T₁
          · exact hz₂.2.2 u (fun hu₂_mem => hu_not (Finset.mem_inter.mpr ⟨hu₁_mem, hu₂_mem⟩))
          · exact hz₁.2.2 u hu₁_mem
        have hF₁ := (hF_spec v₁ hv₁).2.2.2.2.1 τ hτ z hz₁_star hz_u₁ hz_bdry
        have hF₂ := (hF_spec v₂ hv₂).2.2.2.2.1 τ hτ z hz₂_star hz_u₂ hz_bdry
        exact hF₁.trans hF₂.symm
      · obtain ⟨ht, hz_eq⟩ := hTwoPtBary hz₁ hz₂ hq_ne hInter
        rw [hz_eq]
        exact (hSeamEval v₁ hv₁ τ hτ (z q_adj) ht q_end q_adj hEnd₁).trans
          (hSeamEval v₂ hv₂ τ hτ (z q_adj) ht q_end q_adj hEnd₂).symm
  have hStarIntAgree : ∀ v₀ ∈ B_verts, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ S_star v₀, z ∈ S_int → F_of v₀ (τ, z) = z := by
    intro v₀ hv₀ τ hτ z hz_star hz_int
    obtain ⟨T₀, hT₀_int, hz₀⟩ := hz_int
    obtain ⟨_, hT₀_dec⟩ := List.mem_filter.mp hT₀_int
    have hT₀_noB : ∀ v ∈ B_verts, uOf v ∉ T₀ := of_decide_eq_true hT₀_dec
    have hz_u₀ : z (uOf v₀) = 0 := hz₀.2.2 (uOf v₀) (hT₀_noB v₀ hv₀)
    have hDisj₀ : Disjoint T₀ V_bdry := hDisj_int T₀ hT₀_int
    have hz_bdry : ∀ u ∈ V_bdry, z u = 0 :=
      fun u hu => hz₀.2.2 u (Finset.disjoint_right.mp hDisj₀ hu)
    exact (hF_spec v₀ hv₀).2.2.2.2.1 τ hτ z hz_star hz_u₀ hz_bdry
  let R : ℝ × (Fin M → ℝ) → (Fin M → ℝ) := fun p =>
    @dite (Fin M → ℝ) (∃ v ∈ B_verts, p.2 ∈ S_star v) (Classical.propDecidable _)
      (fun h => F_of (Classical.choose h) p)
      (fun _ => p.2)
  have hR_pos : ∀ (p : ℝ × (Fin M → ℝ)) (h : ∃ v ∈ B_verts, p.2 ∈ S_star v),
      R p = F_of (Classical.choose h) p := by
    intro p h
    dsimp only [R]
    cases Classical.propDecidable (∃ v ∈ B_verts, p.2 ∈ S_star v) with
    | isFalse hn => exact False.elim (hn h)
    | isTrue _ => rfl
  have hR_neg : ∀ (p : ℝ × (Fin M → ℝ)) (h : ¬ ∃ v ∈ B_verts, p.2 ∈ S_star v),
      R p = p.2 := by
    intro p h
    dsimp only [R]
    cases Classical.propDecidable (∃ v ∈ B_verts, p.2 ∈ S_star v) with
    | isFalse _ => rfl
    | isTrue hp => exact False.elim (h hp)
  let A_int : Set (ℝ × (Fin M → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ S_int
  let A_star : Fin N → Set (ℝ × (Fin M → ℝ)) := fun v => Set.Icc (0 : ℝ) 1 ×ˢ S_star v
  have hEqOn_star : ∀ v ∈ B_verts, Set.EqOn R (F_of v) (A_star v) := by
    intro v hv p hp
    have hex : ∃ v' ∈ B_verts, p.2 ∈ S_star v' := ⟨v, hv, hp.2⟩
    rw [hR_pos p hex]
    obtain ⟨hv₀, hp₂_v₀⟩ := Classical.choose_spec hex
    exact hStarAgree (Classical.choose hex) hv₀ v hv p.1 hp.1 p.2 hp₂_v₀ hp.2
  have hEqOn_int : Set.EqOn R Prod.snd A_int := by
    intro p hp
    rcases Classical.em (∃ v ∈ B_verts, p.2 ∈ S_star v) with hex | hnot
    · rw [hR_pos p hex]
      obtain ⟨hv₀, hp₂_v₀⟩ := Classical.choose_spec hex
      exact hStarIntAgree (Classical.choose hex) hv₀ p.1 hp.1 p.2 hp₂_v₀ hp.2
    · exact hR_neg p hnot
  have hStar_sub_all : ∀ v ∈ B_verts, S_star v ⊆ S_all := by
    intro v hv z ⟨T, hT_star, hzT⟩
    exact ⟨T, (((hBdryFans v hv).2.2.2 T).mpr hT_star).1, hzT⟩
  have hInt_sub_all : S_int ⊆ S_all := by
    intro z ⟨T, hT_int, hzT⟩
    exact ⟨T, (List.mem_filter.mp hT_int).1, hzT⟩
  have hCylCover : Set.Icc (0 : ℝ) 1 ×ˢ S_all = A_int ∪ ⋃ v ∈ B_verts, A_star v := by
    ext p
    constructor
    · rintro ⟨hp₁, T, hT_sd, hzT⟩
      rcases Classical.em (∃ v ∈ B_verts, uOf v ∈ T) with ⟨v, hv, huT⟩ | hnoB
      · right
        refine Set.mem_iUnion₂.mpr ⟨v, hv, ⟨hp₁, T, ?_, hzT⟩⟩
        exact ((hBdryFans v hv).2.2.2 T).mp ⟨hT_sd, huT⟩
      · left
        have hT_noB : ∀ v ∈ B_verts, uOf v ∉ T := fun v hv hu => hnoB ⟨v, hv, hu⟩
        exact ⟨hp₁, T, List.mem_filter.mpr ⟨hT_sd, decide_eq_true hT_noB⟩, hzT⟩
    · rintro (⟨hp₁, hz_int⟩ | hp_union)
      · exact ⟨hp₁, hInt_sub_all hz_int⟩
      · obtain ⟨v, hv, hp₁, hz_star⟩ := Set.mem_iUnion₂.mp hp_union
        exact ⟨hp₁, hStar_sub_all v hv hz_star⟩
  have hCont_int : ContinuousOn R A_int :=
    ContinuousOn.congr continuous_snd.continuousOn hEqOn_int
  have hCont_star : ∀ v ∈ B_verts, ContinuousOn R (A_star v) :=
    fun v hv => ContinuousOn.congr (hF_spec v hv).1 (hEqOn_star v hv)
  have hInd : ∀ s : Finset (Fin N), s ⊆ B_verts →
      IsClosed (A_int ∪ ⋃ v ∈ s, A_star v) ∧ ContinuousOn R (A_int ∪ ⋃ v ∈ s, A_star v) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      have hEmpty : (⋃ v ∈ (∅ : Finset (Fin N)), A_star v) = ∅ := by simp
      rw [hEmpty, Set.union_empty]
      exact ⟨hClosedCyl tris_int, hCont_int⟩
    · intro a s' _ ih hsub
      have ha : a ∈ B_verts := hsub (Finset.mem_insert_self a s')
      have hs' : s' ⊆ B_verts := (Finset.subset_insert a s').trans hsub
      obtain ⟨hClosed_prev, hCont_prev⟩ := ih hs'
      have hUnionEq : A_int ∪ (⋃ v ∈ insert a s', A_star v) =
          (A_int ∪ ⋃ v ∈ s', A_star v) ∪ A_star a := by
        rw [Finset.set_biUnion_insert, ← Set.union_assoc,
            Set.union_right_comm A_int (A_star a)]
      rw [hUnionEq]
      exact ⟨hClosed_prev.union (hClosedCyl (starTris a)),
        ContinuousOn.union_of_isClosed hCont_prev (hCont_star a ha)
          hClosed_prev (hClosedCyl (starTris a))⟩
  have hCont_R : ContinuousOn R (Set.Icc (0 : ℝ) 1 ×ˢ S_all) := by
    rw [hCylCover]
    exact (hInd B_verts Finset.Subset.rfl).2
  have hNonStarZero : ∀ z ∈ S_all, (¬ ∃ v ∈ B_verts, z ∈ S_star v) →
      ∑ u ∈ V_bdry, z u = 0 := by
    intro z ⟨T, hT_sd, hzT⟩ hnot
    obtain ⟨v, hv_V, hu_T⟩ := hAnchor T hT_sd
    have hv_notB : v ∉ B_verts := by
      intro hv_B
      have hT_star : T ∈ starTris v := ((hBdryFans v hv_B).2.2.2 T).mp ⟨hT_sd, hu_T⟩
      exact hnot ⟨v, hv_B, T, hT_star, hzT⟩
    have hDisj : Disjoint T V_bdry := hType0 T hT_sd v hv_V hv_notB hu_T
    exact Finset.sum_eq_zero fun u hu => hzT.2.2 u (Finset.disjoint_right.mp hDisj hu)
  refine ⟨R, hCont_R, ?_, ?_, ?_⟩
  · intro τ hτ z hz
    rcases Classical.em (∃ v ∈ B_verts, z ∈ S_star v) with hex | hnot
    · rw [hR_pos (τ, z) hex]
      obtain ⟨hv₀, hz₀⟩ := Classical.choose_spec hex
      exact hStar_sub_all _ hv₀ ((hF_spec _ hv₀).2.1 τ hτ z hz₀)
    · rw [hR_neg (τ, z) hnot]
      exact hz
  · intro z hz
    rcases Classical.em (∃ v ∈ B_verts, z ∈ S_star v) with hex | hnot
    · rw [hR_pos (0, z) hex, hR_pos (1, z) hex]
      obtain ⟨hv₀, hz₀⟩ := Classical.choose_spec hex
      exact (hF_spec _ hv₀).2.2.1 z hz₀
    · rw [hR_neg (0, z) hnot, hR_neg (1, z) hnot, hNonStarZero z hz hnot]
      exact ⟨rfl, by norm_num⟩
  · intro τ hτ z hz hlt
    rcases Classical.em (∃ v ∈ B_verts, z ∈ S_star v) with hex | hnot
    · rw [hR_pos (τ, z) hex]
      obtain ⟨hv₀, hz₀⟩ := Classical.choose_spec hex
      exact lt_of_le_of_lt ((hF_spec _ hv₀).2.2.2.1 τ hτ z hz₀) hlt
    · rw [hR_neg (τ, z) hnot]
      exact hlt


theorem cut2sh_bdry_star_open_and_monotone_vfan_retract : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    ∀ (K K_sd : ZHCombMan3)
      (X₀ : Finset (Fin K.n))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (sOf : Fin K_sd.n → Finset (Fin K.n))
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let tris_neg := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg)
      let tris_pos := (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos)
      Function.Injective sOf →
      (∀ u ∈ X₀_sd, (sOf u).Nonempty ∧ sOf u ⊆ X₀) →
      (∀ s : Finset (Fin K.n),
        s.Nonempty → (∃ f ∈ fc1SurfTris K X₀, s ⊆ f) → ∃ u ∈ X₀_sd, sOf u = s) →
      (∀ F : Finset (Fin K_sd.n),
        F ∈ fc1SurfTris K_sd X₀_sd ↔
          ∃ f ∈ fc1SurfTris K X₀, ∃ x₀ x₁ x₂ : Fin K.n,
            x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
            f = {x₀, x₁, x₂} ∧
            F.image sOf = {{x₀}, {x₀, x₁}, f}) →
      (∀ C ∈ fc1SurfComps K X₀,
        C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
        C_sd_of C ⊆ X₀_sd ∧
        ∀ u ∈ X₀_sd, u ∈ C_sd_of C ↔ sOf u ⊆ C) →
      (∀ u ∈ X₀_sd,
        (∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ u ∈ F_b) ↔
          ((sOf u).card = 1 ∧ ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), sOf u ⊆ e) ∨
          ((sOf u).card = 2 ∧ sOf u ∈ surf2BdryEdges K.n (fc1SurfTris K X₀))) →
      (let trisX := fc1SurfTris K X₀
       surf2Verts K.n trisX = X₀ ∧
       (∀ e ∈ surf2Edges K.n trisX,
         (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
         (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
       (∀ v ∈ X₀,
         let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         ((∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
           (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
           ∀ u ∈ lkVerts,
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
             (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
         ((¬ ∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
           ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2))) →
      (∀ f' : Finset (Fin M_split.n),
        (f' ∈ tris_neg ∨ f' ∈ tris_pos) → M_split.isBdryFace f') →
      (∀ f' : Finset (Fin M_split.n),
        M_split.isBdryFace f' →
          (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
           (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
             (f' = f_b.image emb_neg ∨ f' = f_b.image emb_pos)))) →
      V_bdry_split = @Finset.filter (Fin M_split.n)
        (fun u : Fin M_split.n =>
          ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b)
        (Classical.decPred _) Finset.univ →
      ∀ C ∈ fc1SurfComps K X₀, ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
        let emb_side := if ε = 1 then emb_pos else emb_neg
        let S_C_side := surf2Carrier M_split.n
          (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))).map
            (fun f => f.image emb_side))
        let O_B := {z : Fin M_split.n → ℝ |
          1 / 2 < (∑ u ∈ (C_sd_of C).image emb_side, z u) ∧ (∑ u ∈ V_bdry_split, z u) < 1 / 4}
        IsOpen O_B ∧
        O_B ∩ M_split.bdryCarrier = {z ∈ S_C_side | (∑ u ∈ V_bdry_split, z u) < 1 / 4} ∧
        ∃ R : ℝ × (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ),
          ContinuousOn R (Set.Icc (0 : ℝ) 1 ×ˢ S_C_side) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_C_side, R (τ, z) ∈ S_C_side) ∧
          (∀ z ∈ S_C_side, R (0, z) = z ∧ (∑ u ∈ V_bdry_split, R (1, z) u) < 1 / 4) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_C_side,
            (∑ u ∈ V_bdry_split, z u) < 1 / 4 → (∑ u ∈ V_bdry_split, R (τ, z) u) < 1 / 4) :=
by
  intro hCycle K K_sd X₀ X₀_sd σ_sd sOf C_sd_of V_bdry_split
    M_split emb_neg emb_pos tris_neg tris_pos
    hInj_sOf hX0sd hSurj_X0sd hTrisSd hComp hBdryVert_sd hSurfLink_K
    hBdry_if hBdry_onlyif hVbdry C hC ε hε emb_side S_C_side O_B
  have hOpen_OB : IsOpen O_B :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun u _ => continuous_apply u)).inter
      (isOpen_lt (continuous_finsetSum _ fun u _ => continuous_apply u) continuous_const)
  obtain ⟨hInter_OB, bOf, hNodup_C, hCard3_C, hInj_bOf, hNodup_side, hMem_side,
      hEdgeMult_C, hVertLk_C, hBdry_bOf⟩ :=
    cut2sh_split_bdry_carrier_and_comp_sd1_bridge K K_sd X₀ X₀_sd σ_sd sOf C_sd_of V_bdry_split
      hInj_sOf hX0sd hSurj_X0sd hTrisSd hComp hBdryVert_sd hSurfLink_K
      hBdry_if hBdry_onlyif hVbdry C hC ε hε
  let trisC := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))
  let trisC_side := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))).map
    (fun f => f.image emb_side)
  let V_verts := surf2Verts K.n trisC
  let B_verts := V_verts.filter (fun v => ∃ e ∈ surf2BdryEdges K.n trisC, v ∈ e)
  obtain ⟨W_of, hAnchor, hType0, hBdryFans, hCross⟩ :=
    cut2sh_surf2_bdry_vert_link_path_and_sd1_fan hCycle K.n M_split.n trisC bOf trisC_side
      V_bdry_split hNodup_C hCard3_C hInj_bOf hNodup_side hMem_side
      hEdgeMult_C hVertLk_C hBdry_bOf
  have hFanEx : ∀ v ∈ B_verts,
      let W := W_of v
      let starTris : List (Finset (Fin M_split.n)) := (List.finRange (W.length - 1)).map (fun j =>
        ({bOf {v},
          W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M_split.n)))
      let S_star := surf2Carrier M_split.n starTris
      ∃ F_fan : ℝ × (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ),
        ContinuousOn F_fan (Set.Icc (0 : ℝ) 1 ×ˢ S_star) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star, F_fan (τ, z) ∈ S_star) ∧
        (∀ z ∈ S_star, F_fan (0, z) = z ∧ (∑ u ∈ V_bdry_split, F_fan (1, z) u) < 1 / 4) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          (∑ u ∈ V_bdry_split, F_fan (τ, z) u) ≤ ∑ u ∈ V_bdry_split, z u) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
          z (bOf {v}) = 0 → (∀ u ∈ V_bdry_split, z u = 0) → F_fan (τ, z) = z) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ h0 : 0 < W.length, ∀ h1 : 1 < W.length,
            F_fan (τ, (1 - t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M_split.n → ℝ) +
              t • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M_split.n → ℝ)) =
              (1 - max τ t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M_split.n → ℝ) +
              (max τ t) • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M_split.n → ℝ)) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ hL1 : W.length - 1 < W.length, ∀ hL2 : W.length - 2 < W.length,
            F_fan (τ, (1 - t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M_split.n → ℝ) +
              t • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M_split.n → ℝ)) =
              (1 - max τ t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M_split.n → ℝ) +
              (max τ t) • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M_split.n → ℝ)) := by
    intro v hv
    obtain ⟨hL3, hWNodup, hu_not, hu_in, hW_bdry, _⟩ := hBdryFans v hv
    exact cut2sh_single_star_vfan_piece_spec M_split.n (bOf {v}) (W_of v) V_bdry_split
      hL3 hWNodup hu_not hu_in hW_bdry
  let F_of : Fin K.n → ℝ × (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun v =>
    if hv : v ∈ B_verts then Classical.choose (hFanEx v hv) else Prod.snd
  have hBdryFans_paste : ∀ v ∈ B_verts,
      let W := W_of v
      let starTris := (List.finRange (W.length - 1)).map (fun j =>
        ({bOf {v},
          W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M_split.n)))
      3 ≤ W.length ∧ W.Nodup ∧ bOf {v} ∉ W ∧
      (∀ T : Finset (Fin M_split.n), (T ∈ trisC_side ∧ bOf {v} ∈ T) ↔ T ∈ starTris) := by
    intro v hv
    obtain ⟨h1, h2, h3, _, _, h6⟩ := hBdryFans v hv
    exact ⟨h1, h2, h3, h6⟩
  have hF_of_spec : ∀ v ∈ B_verts,
      let W := W_of v
      let starTris := (List.finRange (W.length - 1)).map (fun j =>
        ({bOf {v},
          W[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
          W[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin M_split.n)))
      let S_star := surf2Carrier M_split.n starTris
      ContinuousOn (F_of v) (Set.Icc (0 : ℝ) 1 ×ˢ S_star) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star, F_of v (τ, z) ∈ S_star) ∧
      (∀ z ∈ S_star, F_of v (0, z) = z ∧ (∑ u ∈ V_bdry_split, F_of v (1, z) u) < 1 / 4) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
        (∑ u ∈ V_bdry_split, F_of v (τ, z) u) ≤ ∑ u ∈ V_bdry_split, z u) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_star,
        z (bOf {v}) = 0 → (∀ u ∈ V_bdry_split, z u = 0) → F_of v (τ, z) = z) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ h0 : 0 < W.length, ∀ h1 : 1 < W.length,
          F_of v (τ, (1 - t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M_split.n → ℝ) +
            t • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M_split.n → ℝ)) =
            (1 - max τ t) • (Pi.single (W[0]'h0) (1 : ℝ) : Fin M_split.n → ℝ) +
            (max τ t) • (Pi.single (W[1]'h1) (1 : ℝ) : Fin M_split.n → ℝ)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ hL1 : W.length - 1 < W.length, ∀ hL2 : W.length - 2 < W.length,
          F_of v (τ, (1 - t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M_split.n → ℝ) +
            t • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M_split.n → ℝ)) =
            (1 - max τ t) • (Pi.single (W[W.length - 1]'hL1) (1 : ℝ) : Fin M_split.n → ℝ) +
            (max τ t) • (Pi.single (W[W.length - 2]'hL2) (1 : ℝ) : Fin M_split.n → ℝ)) := by
    intro v hv
    simp only [F_of, hv, ↓reduceDIte]
    exact Classical.choose_spec (hFanEx v hv)
  obtain ⟨R, hR⟩ :=
    cut2sh_paste_star_vfans_on_surf2 K.n M_split.n trisC_side V_verts B_verts
      (fun v => bOf {v}) W_of V_bdry_split F_of
      (Finset.filter_subset _ _) hAnchor hType0 hBdryFans_paste hCross hF_of_spec
  exact ⟨hOpen_OB, hInter_OB, R, hR⟩


theorem cut2sh_sd1_direct_split_and_bdry_vfan_retract : ((∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
        Function.Injective g →
        let tris' := tris.map (fun f => f.image g)
        ((IsClosedCombSurf2 n tris ∧
          IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris' ∧
          IsSimpleGraphConn (surf2Verts m tris') tris' ∧
          ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris →
          IsCombDisk2 m tris' ∧
          ∀ e' : Finset (Fin m),
            e' ∈ surf2BdryEdges m tris' ↔
              ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) ∧
      (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
        p_a ≠ p_b →
        C ≠ [] →
        C.Nodup →
        (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) →
        let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s)
        let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s])
        IsSimpleGraphConn V_C C →
        (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) →
        IsClosedCombSurf2 m tris_susp ∧
        IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp ∧
        ((surf2Verts m tris_susp).card : ℤ) - ((surf2Edges m tris_susp).card : ℤ) +
          (tris_susp.length : ℤ) = 2)) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      ∃ (K_sd : ZHCombMan3)
        (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (X₀_sd : Finset (Fin K_sd.n))
        (σ_sd : Fin K_sd.n → ℤ)
        (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
        (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
        Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
          K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split :=
by
  intro hRelabelSusp
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  have hSlice' := hSlice
  obtain ⟨_, _, _, _, _, hFC1_K, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    hSurfVerts_K, _, _, _, _, _, _,
    ⟨h_K, hhK_X0, hhK_tet, hhK_surf⟩, hSurfEdgeMult_K, hSurfVertLk_K⟩ := hSlice'
  let D_K : CombMan3 := { n := K.n, pos := fun _ => 0, tets := K.tets, oldBdry := [] }
  let K_sd : ZHCombMan3 := { n := sdVertCard D_K, tets := sdTets D_K }
  let π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := sdInclusion D_K
  let sOf : Fin K_sd.n → Finset (Fin K.n) := sdSimplexDef D_K
  let X₀_sd : Finset (Fin K_sd.n) := Finset.univ.filter (fun u => sOf u ⊆ X₀)
  let σ_sd : Fin K_sd.n → ℤ := fun u =>
    @ite ℤ (c₁ < ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i)
      (Classical.propDecidable _) 1 (-1)
  let C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n) := fun C =>
    X₀_sd.filter (fun u => sOf u ⊆ C)
  let V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)) :=
    @Finset.filter (Fin (K_sd.n + X₀_sd.card))
      (fun u : Fin (K_sd.n + X₀_sd.card) =>
        ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b)
      (Classical.decPred _) Finset.univ
  obtain ⟨hSd3_inj, hSd3_u, hSd3_surj, hSd3_chain, hSd3_bdry, hFC1_Ksd,
      hSdPsi_left, hSdPsi_right, hInj_pisd, hImg_carr, hImg_bdry, hSd3_tet⟩ :=
    cut2sh_combman3_full_sd1_fc1_and_carrier hRelabelSusp
      (fun N m tris bOf tris_sd h1 h2 h3 h4 h5 =>
        let hAll := cut2sh_surf2_sd1_invariants N m tris bOf tris_sd h1 h2 h3 h4 h5
        And.intro hAll.1 hAll.2.1)
      K hFC1_K
  obtain ⟨hImp_Msplit, hTrisSd_iff, hSurfVerts_sd, hBdryVert_sd, hBdryEdge_sd,
      hAlphaSafe, hTetParent_sd, hNoSub_sd, hEdgeFull_sd, hTriFull_sd, hSurf2Side_sd,
      hMu_sd, hCompFwd_sd, hCompBwd_sd, ⟨hhK_X0sd, hhK_tetsd⟩,
      hInj_neg, hInj_pos, hDisj_X, hPi_single, hMu_split,
      hSplit_carr, hSplit_bdry, hSplit_Sneg, hSplit_Spos,
      hInj_Sneg, hInj_Spos, hInj_off, hImg_off, hTet_split,
      hBdry_if, hBdry_onlyif, hBdry_carr_iff, hSign_pin⟩ :=
    cut2sh_sd1_slice_fullness_and_direct_split_base hRelabelSusp.1
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K h_K
      hSlice hhK_X0 hhK_tet hhK_surf
      ⟨hSd3_inj, hSd3_u, hSd3_surj, hSd3_chain, hSd3_bdry, hFC1_Ksd,
        hSdPsi_left, hSdPsi_right, hSd3_tet⟩
  obtain ⟨t_def, ht_def⟩ := List.exists_mem_of_ne_nil K.tets hFC1_K.1
  have h_def_sub : ({t_def.1} : Finset (Fin K.n)) ⊆ zhTetFinset t_def :=
    Finset.singleton_subset_iff.mpr (by simp [zhTetFinset])
  obtain ⟨u_def, _⟩ :=
    hSd3_surj {t_def.1} (Finset.singleton_nonempty t_def.1) ⟨t_def, ht_def, h_def_sub⟩
  let bOf : Finset (Fin K.n) → Fin K_sd.n := fun s =>
    @dite (Fin K_sd.n) (s.Nonempty ∧ ∃ t ∈ K.tets, s ⊆ zhTetFinset t)
      (Classical.propDecidable _)
      (fun hs => Classical.choose (hSd3_surj s hs.1 hs.2))
      (fun _ => u_def)
  have hsOf_bOf : ∀ s : Finset (Fin K.n),
      s.Nonempty → (∃ t ∈ K.tets, s ⊆ zhTetFinset t) → sOf (bOf s) = s := by
    intro s hs₁ hs₂
    dsimp only [bOf]
    rw [dif_pos ⟨hs₁, hs₂⟩]
    exact Classical.choose_spec (hSd3_surj s hs₁ hs₂)
  have hbOf_sOf : ∀ u : Fin K_sd.n, bOf (sOf u) = u := by
    intro u
    obtain ⟨h_ne, h_ex, _⟩ := hSd3_u u
    exact hSd3_inj (hsOf_bOf (sOf u) h_ne h_ex)
  have hf_props : ∀ f ∈ fc1SurfTris K X₀,
      f ⊆ X₀ ∧ f.card = 3 ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro f hf
    dsimp [fc1SurfTris] at hf
    obtain ⟨hf_mem, hf_dec⟩ := List.mem_filter.mp hf
    obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_mem)
    exact ⟨hf_sub, hf_card, of_decide_eq_true hf_dec⟩
  have hNodup_trisX : (fc1SurfTris K X₀).Nodup :=
    (Finset.nodup_toList _).filter _
  have hCard3_trisX : ∀ f ∈ fc1SurfTris K X₀, f.card = 3 :=
    fun f hf => (hf_props f hf).2.1
  have hNodup_trisSd : (fc1SurfTris K_sd X₀_sd).Nodup :=
    (Finset.nodup_toList _).filter _
  have hInj_bOf : Set.InjOn bOf {s : Finset (Fin K.n) | s.Nonempty ∧ ∃ f ∈ fc1SurfTris K X₀, s ⊆ f} := by
    rintro s₁ ⟨hs₁_ne, f₁, hf₁, hs₁_f⟩ s₂ ⟨hs₂_ne, f₂, hf₂, hs₂_f⟩ hEq
    obtain ⟨_, _, t₁, ht₁, hf₁_t⟩ := hf_props f₁ hf₁
    obtain ⟨_, _, t₂, ht₂, hf₂_t⟩ := hf_props f₂ hf₂
    calc s₁ = sOf (bOf s₁) := (hsOf_bOf s₁ hs₁_ne ⟨t₁, ht₁, hs₁_f.trans hf₁_t⟩).symm
      _ = sOf (bOf s₂) := congrArg sOf hEq
      _ = s₂ := hsOf_bOf s₂ hs₂_ne ⟨t₂, ht₂, hs₂_f.trans hf₂_t⟩
  have hMem_trisSd_bOf : ∀ F : Finset (Fin K_sd.n),
      F ∈ fc1SurfTris K_sd X₀_sd ↔
        ∃ f ∈ fc1SurfTris K X₀, ∃ x₀ x₁ x₂ : Fin K.n,
          x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
          f = {x₀, x₁, x₂} ∧
          F = {bOf {x₀}, bOf {x₀, x₁}, bOf f} := by
    intro F
    rw [hTrisSd_iff F]
    constructor
    · rintro ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, hImg⟩
      refine ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, ?_⟩
      have hImg2 := congrArg (fun S => S.image bOf) hImg
      have hL : (F.image sOf).image bOf = F := by
        ext u
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa only [hbOf_sOf w] using hw
        · intro hu
          exact ⟨sOf u, ⟨u, hu, rfl⟩, hbOf_sOf u⟩
      rw [hL] at hImg2
      simpa only [Finset.image_insert, Finset.image_singleton] using hImg2
    · rintro ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, rfl⟩
      obtain ⟨_, _, t, ht, hft⟩ := hf_props f hf
      have hx₀_f : ({x₀} : Finset (Fin K.n)) ⊆ f := by
        rw [hf_eq]
        exact Finset.singleton_subset_iff.mpr (by simp)
      have hx₀₁_f : ({x₀, x₁} : Finset (Fin K.n)) ⊆ f := by
        rw [hf_eq]
        intro z hz
        simp at hz ⊢
        rcases hz with rfl | rfl <;> simp
      have hs1 : sOf (bOf {x₀}) = {x₀} :=
        hsOf_bOf {x₀} (Finset.singleton_nonempty x₀) ⟨t, ht, hx₀_f.trans hft⟩
      have hs2 : sOf (bOf {x₀, x₁}) = {x₀, x₁} :=
        hsOf_bOf {x₀, x₁} ⟨x₀, by simp⟩ ⟨t, ht, hx₀₁_f.trans hft⟩
      have hs3 : sOf (bOf f) = f :=
        hsOf_bOf f (hf_eq ▸ ⟨x₀, by simp⟩) ⟨t, ht, hft⟩
      refine ⟨f, hf, x₀, x₁, x₂, h01, h02, h12, hf_eq, ?_⟩
      change Finset.image sOf {bOf {x₀}, bOf {x₀, x₁}, bOf f} = {{x₀}, {x₀, x₁}, f}
      simp only [Finset.image_insert, Finset.image_singleton, hs1, hs2, hs3]
  have hSurfLink_K_arg :
      (∀ e ∈ surf2Edges K.n (fc1SurfTris K X₀),
        ((fc1SurfTris K X₀).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K X₀).filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ surf2Verts K.n (fc1SurfTris K X₀),
        let lkEdges := ((fc1SurfTris K X₀).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    refine ⟨hSurfEdgeMult_K, ?_⟩
    intro v hv
    rw [hSurfVerts_K] at hv
    dsimp only
    exact hSurfVertLk_K v hv
  have hSdSurf3 :=
    (cut2sh_surf2_sd1_invariants K.n K_sd.n (fc1SurfTris K X₀) bOf (fc1SurfTris K_sd X₀_sd)
      hNodup_trisX hCard3_trisX hInj_bOf hNodup_trisSd hMem_trisSd_bOf).2.2 hSurfLink_K_arg
  have hSurfEdgeMult_sd := hSdSurf3.1
  have hSurfBdry_sd_iff := hSdSurf3.2.1
  have hSurfVertLk_sd_raw := hSdSurf3.2.2
  have hBdryEdge_sd_surf : ∀ e : Finset (Fin K_sd.n), e.card = 2 → e ⊆ X₀_sd →
      ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ e ⊆ F_b) ↔
        e ∈ surf2BdryEdges K_sd.n (fc1SurfTris K_sd X₀_sd)) := by
    intro e he_card he_sub
    rw [hBdryEdge_sd e he_card he_sub, hSurfBdry_sd_iff e]
    constructor
    · rintro ⟨e₀, he₀, v, hv, hImg⟩
      refine ⟨e₀, he₀, v, hv, ?_⟩
      have hImg2 := congrArg (fun S => S.image bOf) hImg
      have hL : (e.image sOf).image bOf = e := by
        ext u
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa only [hbOf_sOf w] using hw
        · intro hu
          exact ⟨sOf u, ⟨u, hu, rfl⟩, hbOf_sOf u⟩
      rw [hL] at hImg2
      simpa only [Finset.image_insert, Finset.image_singleton] using hImg2
    · rintro ⟨e₀, he₀, v, hv, rfl⟩
      have he₀_edge : e₀ ∈ surf2Edges K.n (fc1SurfTris K X₀) := (Finset.mem_filter.mp he₀).1
      obtain ⟨_, ⟨_, f₀, hf₀, he₀_f⟩⟩ := Finset.mem_filter.mp he₀_edge
      obtain ⟨_, _, t₀_e, ht₀_e, hf₀_t⟩ := hf_props f₀ hf₀
      have hv_t : ({v} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_e :=
        (Finset.singleton_subset_iff.mpr hv).trans (he₀_f.trans hf₀_t)
      have he₀_t : e₀ ⊆ zhTetFinset t₀_e := he₀_f.trans hf₀_t
      have hsv : sOf (bOf {v}) = {v} :=
        hsOf_bOf {v} (Finset.singleton_nonempty v) ⟨t₀_e, ht₀_e, hv_t⟩
      have hse : sOf (bOf e₀) = e₀ :=
        hsOf_bOf e₀ ⟨v, hv⟩ ⟨t₀_e, ht₀_e, he₀_t⟩
      refine ⟨e₀, he₀, v, hv, ?_⟩
      change Finset.image sOf {bOf {v}, bOf e₀} = {{v}, e₀}
      simp only [Finset.image_insert, Finset.image_singleton, hsv, hse]
  have hBdryVert_sd_surf : ∀ x ∈ X₀_sd,
      ((∃ F_b : Finset (Fin K_sd.n), K_sd.isBdryFace F_b ∧ x ∈ F_b) ↔
        ∃ E' ∈ surf2BdryEdges K_sd.n (fc1SurfTris K_sd X₀_sd), x ∈ E') := by
    intro x hx
    rw [hBdryVert_sd x hx]
    constructor
    · rintro (⟨hcard1, e₀, he₀, hsub_e⟩ | ⟨hcard2, he₀⟩)
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
        have hv : v ∈ e₀ := Finset.singleton_subset_iff.mp (hv_eq ▸ hsub_e)
        have hx_eq : x = bOf {v} := by
          calc x = bOf (sOf x) := (hbOf_sOf x).symm
            _ = bOf {v} := congrArg bOf hv_eq
        refine ⟨{bOf {v}, bOf e₀}, (hSurfBdry_sd_iff _).mpr ⟨e₀, he₀, v, hv, rfl⟩, ?_⟩
        rw [hx_eq]
        exact Finset.mem_insert_self _ _
      · have hne : (sOf x).Nonempty := (hSd3_u x).1
        obtain ⟨v, hv⟩ := hne
        refine ⟨{bOf {v}, bOf (sOf x)}, (hSurfBdry_sd_iff _).mpr ⟨sOf x, he₀, v, hv, rfl⟩,
          Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hbOf_sOf x).symm))⟩
    · rintro ⟨E', hE', hxE'⟩
      obtain ⟨e₀, he₀, v, hv, rfl⟩ := (hSurfBdry_sd_iff E').mp hE'
      have he₀_edge : e₀ ∈ surf2Edges K.n (fc1SurfTris K X₀) := (Finset.mem_filter.mp he₀).1
      obtain ⟨_, he₀_card, f₀, hf₀, he₀_f⟩ := Finset.mem_filter.mp he₀_edge
      obtain ⟨_, _, t₀_e, ht₀_e, hf₀_t⟩ := hf_props f₀ hf₀
      have hv_t : ({v} : Finset (Fin K.n)) ⊆ zhTetFinset t₀_e :=
        (Finset.singleton_subset_iff.mpr hv).trans (he₀_f.trans hf₀_t)
      have he₀_t : e₀ ⊆ zhTetFinset t₀_e := he₀_f.trans hf₀_t
      have hsv : sOf (bOf {v}) = {v} :=
        hsOf_bOf {v} (Finset.singleton_nonempty v) ⟨t₀_e, ht₀_e, hv_t⟩
      have hse : sOf (bOf e₀) = e₀ :=
        hsOf_bOf e₀ ⟨v, hv⟩ ⟨t₀_e, ht₀_e, he₀_t⟩
      dsimp only [sOf, D_K] at hsv hse
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxE'
      rcases hxE' with rfl | rfl
      · left
        exact ⟨by simp [hsv], e₀, he₀, by rw [hsv]; exact Finset.singleton_subset_iff.mpr hv⟩
      · right
        exact ⟨by rw [hse]; exact he₀_card, by rw [hse]; exact he₀⟩
  have hTetSign_sd : ∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1) ∨
      (∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1) := by
    intro t_sd ht_sd hne
    rcases hhK_tetsd t_sd ht_sd hne with hneg | hpos
    · exact Or.inl (fun u hu => (hneg u hu).1)
    · exact Or.inr (fun u hu => (hpos u hu).1)
  have hSurfLink_sd :
      let trisS := fc1SurfTris K_sd X₀_sd
      surf2Verts K_sd.n trisS = X₀_sd ∧
      (∀ e ∈ surf2Edges K_sd.n trisS,
        (trisS.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisS.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ x ∈ X₀_sd,
        let lkEdges := (trisS.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K_sd.n trisS, x ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K_sd.n trisS, x ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    refine ⟨hSurfVerts_sd, hSurfEdgeMult_sd, ?_⟩
    intro x hx
    dsimp only [X₀_sd, sOf, D_K] at hx
    rw [← hSurfVerts_sd] at hx
    exact hSurfVertLk_sd_raw x hx
  have hHalfDisks :=
    cut2sh_direct_split_proper_half_link_is_disk2
      (fun n m tris g hg => (hRelabelSusp.1 n m tris g hg).2)
      K_sd X₀_sd σ_sd hFC1_Ksd hNoSub_sd hEdgeFull_sd hSurf2Side_sd
      hTetSign_sd hBdryEdge_sd_surf hBdryVert_sd_surf hSurfLink_sd
  have hFC1_Msplit : IsFC1CombMan3 (fc1s1BuildSplitMan K_sd X₀_sd σ_sd) :=
    hImp_Msplit hHalfDisks
  have hX0sd_sub : ∀ u ∈ X₀_sd, (sOf u).Nonempty ∧ sOf u ⊆ X₀ := by
    intro u hu
    exact ⟨(hSd3_u u).1, (Finset.mem_filter.mp hu).2⟩
  have hSurj_X0sd : ∀ s : Finset (Fin K.n),
      s.Nonempty → (∃ f ∈ fc1SurfTris K X₀, s ⊆ f) → ∃ u ∈ X₀_sd, sOf u = s := by
    rintro s hs_ne ⟨f, hf, hs_f⟩
    obtain ⟨hf_X0, _, t, ht, hf_t⟩ := hf_props f hf
    have hs_eq : sOf (bOf s) = s := hsOf_bOf s hs_ne ⟨t, ht, hs_f.trans hf_t⟩
    refine ⟨bOf s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs_eq⟩
    rw [hs_eq]
    exact hs_f.trans hf_X0
  have hComp_iff : ∀ C ∈ fc1SurfComps K X₀,
      C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
      C_sd_of C ⊆ X₀_sd ∧
      ∀ u ∈ X₀_sd, u ∈ C_sd_of C ↔ sOf u ⊆ C := by
    intro C hC
    obtain ⟨h1, h2, _⟩ := hCompFwd_sd C hC
    refine ⟨h1, h2, ?_⟩
    intro u hu
    dsimp only [C_sd_of]
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hu, h⟩⟩
  have hSurfLink_K_full :
      let trisX := fc1SurfTris K X₀
      surf2Verts K.n trisX = X₀ ∧
      (∀ e ∈ surf2Edges K.n trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ X₀,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    refine ⟨hSurfVerts_K, hSurfEdgeMult_K, ?_⟩
    intro v hv
    dsimp only
    exact hSurfVertLk_K v hv
  have hRetract :=
    cut2sh_bdry_star_open_and_monotone_vfan_retract
      pecs_two_regular_graph_cycle_walk
      K K_sd X₀ X₀_sd σ_sd sOf C_sd_of V_bdry_split
      hSd3_inj hX0sd_sub hSurj_X0sd hTrisSd_iff hComp_iff hBdryVert_sd
      hSurfLink_K_full
      hBdry_if hBdry_onlyif rfl
  refine ⟨K_sd, π_sd, X₀_sd, σ_sd, C_sd_of, V_bdry_split, ?_⟩
  exact ⟨hAlphaSafe, hFC1_Ksd, hInj_pisd, hImg_carr, hImg_bdry,
    hTetParent_sd, hNoSub_sd, hEdgeFull_sd, hTriFull_sd, hMu_sd,
    hCompFwd_sd, hCompBwd_sd,
    ⟨h_K, hhK_X0, hhK_X0sd,
      fun t ht hne => ⟨(hhK_tet t ht hne).1, (hhK_tet t ht hne).2.1⟩,
      hhK_tetsd⟩,
    hFC1_Msplit, hInj_neg, hInj_pos, hDisj_X, hPi_single, hMu_split,
    hSplit_carr, hSplit_bdry, hSplit_Sneg, hSplit_Spos,
    hInj_Sneg, hInj_Spos, hInj_off, hImg_off, hTet_split,
    hBdry_if, hBdry_onlyif, hBdry_carr_iff, hSign_pin,
    congrArg (fun inst => @Finset.filter _ _ inst Finset.univ) (Subsingleton.elim _ _),
    hRetract⟩


theorem cut2sh_square_cone_cap_and_carrier_paste : CombDisk2SquareParamProp →
    ((∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = p) ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1) ∧
     (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (α : ℝ → (Fin n_t → ℝ)),
        IsZHNullhomotopicLoopIn Y α →
        ∃ D : ℝ × ℝ → (Fin n_t → ℝ),
          ContinuousOn D (closedSquare2 1) ∧
          Set.MapsTo D (closedSquare2 1) Y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, D (sqPerimParam 1 (8 * t)) = α t) ∧
     (∀ (N n_t : ℕ) (S_sq : Set (Fin N → ℝ)) (geom_D : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (Y : Set (Fin n_t → ℝ)) (F_sq : (Fin N → ℝ) → (Fin n_t → ℝ)),
        IsCompact S_sq →
        Set.InjOn geom_D S_sq →
        geom_D '' S_sq = closedSquare2 1 →
        ContinuousOn F_sq S_sq →
        Set.MapsTo F_sq S_sq Y →
        ∃ D_sq : ℝ × ℝ → (Fin n_t → ℝ),
          ContinuousOn D_sq (closedSquare2 1) ∧
          Set.MapsTo D_sq (closedSquare2 1) Y ∧
          (∀ w ∈ S_sq, D_sq (geom_D w) = F_sq w) ∧
          IsZHNullhomotopicLoopIn Y (fun t => D_sq (sqPerimParam 1 (8 * t))))) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      ∃ ω : ℝ → (Fin N → ℝ),
        ContinuousOn ω (Set.Icc (0 : ℝ) 1) ∧
        ω 0 = ω 1 ∧
        ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N tris ∧
        surf2BdryCarrier N tris ⊆ surf2Carrier N tris ∧
        (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (f : (Fin N → ℝ) → (Fin n_t → ℝ)),
          IsZHNullhomotopicLoopIn Y (fun t => f (ω t)) →
          ∃ G : (Fin N → ℝ) → (Fin n_t → ℝ),
            ContinuousOn G (surf2Carrier N tris) ∧
            Set.MapsTo G (surf2Carrier N tris) Y ∧
            ∀ w ∈ surf2BdryCarrier N tris, G w = f w) ∧
        (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (G : (Fin N → ℝ) → (Fin n_t → ℝ)),
          ContinuousOn G (surf2Carrier N tris) →
          Set.MapsTo G (surf2Carrier N tris) Y →
          IsZHNullhomotopicLoopIn Y (fun t => G (ω t)))) ∧
    (∀ (N n_t : ℕ) (α_idx : Type) (tris_tot tris_base : List (Finset (Fin N)))
       (L : List α_idx) (tris_sub : α_idx → List (Finset (Fin N)))
       (Y : Set (Fin n_t → ℝ))
       (G_base : (Fin N → ℝ) → (Fin n_t → ℝ))
       (G_sub : Fin L.length → (Fin N → ℝ) → (Fin n_t → ℝ)),
      surf2Carrier N tris_tot =
        surf2Carrier N tris_base ∪ ⋃ a ∈ L, surf2Carrier N (tris_sub a) →
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (surf2Carrier N (tris_sub (L[i.val]'i.isLt)))
                 (surf2Carrier N (tris_sub (L[j.val]'j.isLt)))) →
      ContinuousOn G_base (surf2Carrier N tris_base) →
      Set.MapsTo G_base (surf2Carrier N tris_base) Y →
      (∀ i : Fin L.length,
        ContinuousOn (G_sub i) (surf2Carrier N (tris_sub (L[i.val]'i.isLt))) ∧
        Set.MapsTo (G_sub i) (surf2Carrier N (tris_sub (L[i.val]'i.isLt))) Y ∧
        ∀ w ∈ surf2Carrier N tris_base ∩ surf2Carrier N (tris_sub (L[i.val]'i.isLt)),
          G_sub i w = G_base w) →
      ∃ G : (Fin N → ℝ) → (Fin n_t → ℝ),
        ContinuousOn G (surf2Carrier N tris_tot) ∧
        Set.MapsTo G (surf2Carrier N tris_tot) Y ∧
        ∀ w ∈ surf2Carrier N tris_base, G w = G_base w) :=
by
  classical
  intro hDiskParam
  
  let perim01 : ℝ → ℝ × ℝ := fun t =>
    (max (-1 : ℝ) (min 1 (3 - 8 * t)) + max 0 (8 * t - 6),
     max (-1 : ℝ) (min 1 (-1 + 8 * t) - max 0 (8 * t - 4)))
  have hCont_perim01 : Continuous perim01 := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.max
        (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))).add
        (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
    · exact continuous_const.max
        ((continuous_const.min (continuous_const.add (continuous_const.mul continuous_id))).sub
          (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)))
  have hPerim_q1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → perim01 t = (1, -1 + 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 1 := min_eq_left (by linarith)
    have h2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = -1 + 8 * t := min_eq_right (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    have h6 : max (-1 : ℝ) (-1 + 8 * t - 0) = -1 + 8 * t := by
      rw [sub_zero]; exact max_eq_right (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6]
    exact Prod.ext (by ring) (by ring)
  have hPerim_q2 : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 → perim01 t = (3 - 8 * t, 1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = 3 - 8 * t := max_eq_right (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    have h6 : max (-1 : ℝ) (1 - 0) = 1 := by norm_num
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6]
    exact Prod.ext (by ring) (by ring)
  have hPerim_q3 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 3 / 4 → perim01 t = (-1, 5 - 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = -1 := max_eq_left (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    have h6 : max (-1 : ℝ) (1 - (8 * t - 4)) = 5 - 8 * t := by
      have : 1 - (8 * t - 4) = 5 - 8 * t := by ring
      rw [this]; exact max_eq_right (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6]
    exact Prod.ext (by ring) (by ring)
  have hPerim_q4 : ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 1 → perim01 t = (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = -1 := max_eq_left (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 8 * t - 6 := max_eq_right (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    have h6 : max (-1 : ℝ) (1 - (8 * t - 4)) = -1 := max_eq_left (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6]
    exact Prod.ext (by ring) (by ring)
  have hPerim_01_wrap : perim01 0 = perim01 1 := by
    rw [hPerim_q1 0 le_rfl (by norm_num), hPerim_q4 1 (by norm_num) le_rfl]
    norm_num
  have hSqPerim_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = perim01 t := by
    intro t ht
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
      have hfl : Int.floor t = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using ht_lt⟩
      unfold sqPerimParam
      rw [if_neg hr]
      dsimp only
      rw [hdiv, hfl]
      have hu : 8 * t - 8 * (1 : ℝ) * ((0 : ℤ) : ℝ) = 8 * t := by ring
      rw [hu]
      by_cases h2 : 8 * t < 2 * (1 : ℝ)
      · rw [if_pos h2, hPerim_q1 t ht.1 (by linarith)]
      · rw [if_neg h2]
        by_cases h4 : 8 * t < 4 * (1 : ℝ)
        · rw [if_pos h4, hPerim_q2 t (by linarith) (by linarith)]
          exact Prod.ext (by ring) rfl
        · rw [if_neg h4]
          by_cases h6 : 8 * t < 6 * (1 : ℝ)
          · rw [if_pos h6, hPerim_q3 t (by linarith) (by linarith)]
            exact Prod.ext rfl (by ring)
          · rw [if_neg h6, hPerim_q4 t (by linarith) (le_of_lt ht_lt)]
            exact Prod.ext (by ring) rfl
    · rw [hPerim_q4 1 (by norm_num) le_rfl]
      unfold sqPerimParam
      norm_num
  have hPerim_mem_01 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perim01 t ∈ closedSquare2 1 ∧ max (|(perim01 t).1|) (|(perim01 t).2|) = 1 := by
    intro t ht
    by_cases h1 : t ≤ 1 / 4
    · rw [hPerim_q1 t ht.1 h1]
      have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
      exact ⟨⟨by norm_num, habs⟩, by rw [abs_one, max_eq_left habs]⟩
    · by_cases h2 : t ≤ 1 / 2
      · rw [hPerim_q2 t (by linarith) h2]
        have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨habs, by norm_num⟩, by rw [abs_one, max_eq_right habs]⟩
      · by_cases h3 : t ≤ 3 / 4
        · rw [hPerim_q3 t (by linarith) h3]
          have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hm1 : |(-1 : ℝ)| = 1 := by norm_num
          exact ⟨⟨by norm_num, habs⟩, by dsimp; rw [hm1, max_eq_left habs]⟩
        · rw [hPerim_q4 t (by linarith) ht.2]
          have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩
          have hm1 : |(-1 : ℝ)| = 1 := by norm_num
          exact ⟨⟨habs, by norm_num⟩, by dsimp; rw [hm1, max_eq_right habs]⟩
  have hPerimMem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1 := by
    intro t ht
    rw [hSqPerim_eq t ht]
    exact hPerim_mem_01 t ht
  have hPer_cont : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) :=
    hCont_perim01.continuousOn.congr (fun t ht => hSqPerim_eq t ht)
  have hPer_01 : sqPerimParam 1 (8 * (0 : ℝ)) = sqPerimParam 1 (8 * (1 : ℝ)) := by
    rw [hSqPerim_eq 0 ⟨le_rfl, by norm_num⟩, hSqPerim_eq 1 ⟨by norm_num, le_rfl⟩, hPerim_01_wrap]

  
  let perimInv : ℝ × ℝ → ℝ := fun p =>
    if p.1 = 1 ∧ p.2 < 1 then (1 + p.2) / 8
    else if p.2 = 1 ∧ -1 < p.1 then (3 - p.1) / 8
    else if p.1 = -1 ∧ -1 < p.2 then (5 - p.2) / 8
    else (7 + p.1) / 8
  have hPerimInv_right : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      perimInv p ∈ Set.Ico (0 : ℝ) 1 ∧ perim01 (perimInv p) = p := by
    intro p hp hmax
    rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
    dsimp only [perimInv]
    by_cases hb1 : p.1 = 1 ∧ p.2 < 1
    · rw [if_pos hb1]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hPerim_q1 _ (by linarith) (by linarith)]
      exact Prod.ext hb1.1.symm (by ring)
    · rw [if_neg hb1]
      by_cases hb2 : p.2 = 1 ∧ -1 < p.1
      · rw [if_pos hb2]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_q2 _ (by linarith) (by linarith)]
        exact Prod.ext (by ring) hb2.1.symm
      · rw [if_neg hb2]
        by_cases hb3 : p.1 = -1 ∧ -1 < p.2
        · rw [if_pos hb3]
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q3 _ (by linarith) (by linarith)]
          exact Prod.ext hb3.1.symm (by ring)
        · rw [if_neg hb3]
          have hx_lt1 : p.1 < 1 := by
            rcases lt_or_eq_of_le hx_hi with hlt | heq
            · exact hlt
            · exfalso
              have hy_ge1 : 1 ≤ p.2 := not_lt.mp (fun hlt => hb1 ⟨heq, hlt⟩)
              have hy_eq1 : p.2 = 1 := le_antisymm hy_hi hy_ge1
              exact hb2 ⟨hy_eq1, by linarith⟩
          have hy_lt1 : p.2 < 1 := by
            rcases lt_or_eq_of_le hy_hi with hlt | heq
            · exact hlt
            · exfalso
              have hx_le_m1 : p.1 ≤ -1 := not_lt.mp (fun hgt => hb2 ⟨heq, hgt⟩)
              have hx_eq_m1 : p.1 = -1 := le_antisymm hx_le_m1 hx_lo
              exact hb3 ⟨hx_eq_m1, by linarith⟩
          have hy_eq_m1 : p.2 = -1 := by
            rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
            · rw [hm1] at hmax
              rcases eq_or_eq_neg_of_abs_eq hmax with hx1 | hxm1
              · linarith
              · have hy_le_m1 : p.2 ≤ -1 := not_lt.mp (fun hgt => hb3 ⟨hxm1, hgt⟩)
                exact le_antisymm hy_le_m1 hy_lo
            · rw [hm2] at hmax
              rcases eq_or_eq_neg_of_abs_eq hmax with hy1 | hym1
              · linarith
              · exact hym1
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerim_q4 _ (by linarith) (by linarith)]
          exact Prod.ext (by ring) hy_eq_m1.symm
  have hPerimSurj : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = p := by
    intro p hp hmax
    obtain ⟨ht_Ico, hper⟩ := hPerimInv_right p hp hmax
    have ht_Icc : perimInv p ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ico.1, le_of_lt ht_Ico.2⟩
    exact ⟨perimInv p, ht_Icc, (hSqPerim_eq _ ht_Icc).trans hper⟩
  have hPerimInv_left : ∀ t ∈ Set.Ico (0 : ℝ) 1, perimInv (perim01 t) = t := by
    intro t ⟨ht0, ht1⟩
    by_cases h1 : t < 1 / 4
    · rw [hPerim_q1 t ht0 (le_of_lt h1)]
      dsimp only [perimInv]
      rw [if_pos ⟨rfl, by linarith⟩]
      ring
    · by_cases h2 : t < 1 / 2
      · rw [hPerim_q2 t (by linarith) (le_of_lt h2)]
        dsimp only [perimInv]
        rw [if_neg (by intro h; linarith [h.2]), if_pos ⟨rfl, by linarith⟩]
        ring
      · by_cases h3 : t < 3 / 4
        · rw [hPerim_q3 t (by linarith) (le_of_lt h3)]
          dsimp only [perimInv]
          rw [if_neg (by intro h; norm_num at h),
              if_neg (by intro h; linarith [h.2]),
              if_pos ⟨rfl, by linarith⟩]
          ring
        · rw [hPerim_q4 t (by linarith) (le_of_lt ht1)]
          dsimp only [perimInv]
          rw [if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; norm_num at h),
              if_neg (by intro h; linarith [h.2])]
          ring
  have hPerimInv_one : perimInv (perim01 1) = 0 := by
    rw [hPerim_q4 1 (by norm_num) le_rfl]
    dsimp only [perimInv]
    rw [if_pos ⟨by ring, by norm_num⟩]
    ring

  
  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let q_sq : ℝ × ℝ → ℝ × ℝ := fun st =>
    ((1 - st.1) * (perim01 st.2).1, (1 - st.1) * (perim01 st.2).2)
  have hCont_q : Continuous q_sq :=
    Continuous.prodMk
      ((continuous_const.sub continuous_fst).mul (continuous_fst.comp (hCont_perim01.comp continuous_snd)))
      ((continuous_const.sub continuous_fst).mul (continuous_snd.comp (hCont_perim01.comp continuous_snd)))
  have hMulMax : ∀ c a b : ℝ, 0 ≤ c → max (c * a) (c * b) = c * max a b := by
    intro c a b hc
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hc)]
    · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hc)]
  have hq_norm : ∀ st ∈ Q_sq,
      q_sq st ∈ closedSquare2 1 ∧ max (|(q_sq st).1|) (|(q_sq st).2|) = 1 - st.1 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨hp_sq, hp_max⟩ := hPerim_mem_01 t ht
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have habs1 : |(1 - s) * (perim01 t).1| = (1 - s) * |(perim01 t).1| := by
      rw [abs_mul, abs_of_nonneg h1s]
    have habs2 : |(1 - s) * (perim01 t).2| = (1 - s) * |(perim01 t).2| := by
      rw [abs_mul, abs_of_nonneg h1s]
    have hle1 : |(1 - s) * (perim01 t).1| ≤ 1 := by
      rw [habs1]
      calc (1 - s) * |(perim01 t).1| ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hp_sq.1 h1s
        _ ≤ 1 := by linarith [hs.1]
    have hle2 : |(1 - s) * (perim01 t).2| ≤ 1 := by
      rw [habs2]
      calc (1 - s) * |(perim01 t).2| ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hp_sq.2 h1s
        _ ≤ 1 := by linarith [hs.1]
    refine ⟨⟨hle1, hle2⟩, ?_⟩
    dsimp only [q_sq]
    rw [habs1, habs2, hMulMax (1 - s) _ _ h1s, hp_max, mul_one]
  have hq_img : q_sq '' Q_sq = closedSquare2 1 := by
    ext z
    constructor
    · rintro ⟨st, hst, rfl⟩
      exact (hq_norm st hst).1
    · intro hz
      let r : ℝ := max (|z.1|) (|z.2|)
      have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
      have hr_le1 : r ≤ 1 := max_le hz.1 hz.2
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
      · have hz1 : z.1 = 0 := abs_eq_zero.mp (le_antisymm (hr0 ▸ le_max_left _ _) (abs_nonneg _))
        have hz2 : z.2 = 0 := abs_eq_zero.mp (le_antisymm (hr0 ▸ le_max_right _ _) (abs_nonneg _))
        refine ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
        dsimp only [q_sq]
        exact Prod.ext (by rw [hz1]; ring) (by rw [hz2]; ring)
      · have hr_ne : r ≠ 0 := hr_pos.ne'
        let u : ℝ × ℝ := (z.1 / r, z.2 / r)
        have hu_abs1 : |u.1| = r⁻¹ * |z.1| := by
          dsimp [u]; rw [abs_div, abs_of_pos hr_pos, div_eq_inv_mul]
        have hu_abs2 : |u.2| = r⁻¹ * |z.2| := by
          dsimp [u]; rw [abs_div, abs_of_pos hr_pos, div_eq_inv_mul]
        have hu_max : max (|u.1|) (|u.2|) = 1 := by
          rw [hu_abs1, hu_abs2, hMulMax r⁻¹ _ _ (inv_nonneg.mpr hr_pos.le)]
          exact inv_mul_cancel₀ hr_ne
        have hu_sq : u ∈ closedSquare2 1 := by
          refine ⟨?_, ?_⟩
          · rw [← hu_max]; exact le_max_left _ _
          · rw [← hu_max]; exact le_max_right _ _
        obtain ⟨ht_Ico, hper_u⟩ := hPerimInv_right u hu_sq hu_max
        refine ⟨(1 - r, perimInv u),
          ⟨⟨by linarith, by linarith⟩, ⟨ht_Ico.1, le_of_lt ht_Ico.2⟩⟩, ?_⟩
        dsimp only [q_sq]
        rw [hper_u]
        dsimp only [u]
        have h1mr : 1 - (1 - r) = r := by ring
        rw [h1mr]
        exact Prod.ext (mul_div_cancel₀ z.1 hr_ne) (mul_div_cancel₀ z.2 hr_ne)
  have hSqCap : ∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (α : ℝ → (Fin n_t → ℝ)),
      IsZHNullhomotopicLoopIn Y α →
      ∃ D : ℝ × ℝ → (Fin n_t → ℝ),
        ContinuousOn D (closedSquare2 1) ∧
        Set.MapsTo D (closedSquare2 1) Y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, D (sqPerimParam 1 (8 * t)) = α t := by
    intro n_t Y α ⟨H, p₀, _hp₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩
    let D : ℝ × ℝ → (Fin n_t → ℝ) := fun z =>
      let r := max (|z.1|) (|z.2|)
      if r = 0 then p₀ else H (1 - r, perimInv (z.1 / r, z.2 / r))
    have hDq : ∀ st ∈ Q_sq, D (q_sq st) = H st := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hr_eq : max (|(q_sq (s, t)).1|) (|(q_sq (s, t)).2|) = 1 - s :=
        (hq_norm (s, t) ⟨hs, ht⟩).2
      dsimp only [D]
      rw [hr_eq]
      by_cases hs0 : 1 - s = 0
      · rw [if_pos hs0]
        have hs1 : s = 1 := by linarith
        rw [hs1]
        exact ((hEnd_H t ht).2).symm
      · rw [if_neg hs0]
        have hdiv1 : (q_sq (s, t)).1 / (1 - s) = (perim01 t).1 := by
          dsimp only [q_sq]; exact mul_div_cancel_left₀ _ hs0
        have hdiv2 : (q_sq (s, t)).2 / (1 - s) = (perim01 t).2 := by
          dsimp only [q_sq]; exact mul_div_cancel_left₀ _ hs0
        have h1ms : 1 - (1 - s) = s := by ring
        have hpair : ((q_sq (s, t)).1 / (1 - s), (q_sq (s, t)).2 / (1 - s)) = perim01 t :=
          Prod.ext hdiv1 hdiv2
        rw [h1ms, hpair]
        rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
        · rw [hPerimInv_left t ⟨ht.1, ht_lt⟩]
        · rw [hPerimInv_one, hPer_H s hs]
    have hCont_D : ContinuousOn D (closedSquare2 1) := by
      rw [continuousOn_iff_isClosed]
      intro C hClosed_C
      obtain ⟨V, hClosed_V, hEq_V⟩ := continuousOn_iff_isClosed.mp hCont_H C hClosed_C
      let K_C : Set (ℝ × ℝ) := H ⁻¹' C ∩ Q_sq
      have hClosed_KC : IsClosed K_C := by
        dsimp only [K_C]
        rw [hEq_V]
        exact hClosed_V.inter (isClosed_Icc.prod isClosed_Icc)
      have hComp_KC : IsCompact K_C :=
        IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hClosed_KC Set.inter_subset_right
      refine ⟨q_sq '' K_C, (hComp_KC.image hCont_q).isClosed, ?_⟩
      ext z
      constructor
      · rintro ⟨hzC, hz_sq⟩
        rw [← hq_img] at hz_sq
        rcases hz_sq with ⟨st, hst, rfl⟩
        have hH_mem : H st ∈ C := by
          have : D (q_sq st) ∈ C := hzC
          rwa [hDq st hst] at this
        exact ⟨⟨st, ⟨hH_mem, hst⟩, rfl⟩, (hq_norm st hst).1⟩
      · rintro ⟨⟨st, ⟨hH_mem, hst⟩, rfl⟩, hz_sq⟩
        refine ⟨?_, hz_sq⟩
        change D (q_sq st) ∈ C
        rwa [hDq st hst]
    have hMaps_D : Set.MapsTo D (closedSquare2 1) Y := by
      intro z hz_sq
      rw [← hq_img] at hz_sq
      rcases hz_sq with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      rw [hDq (s, t) ⟨hs, ht⟩]
      exact hMaps_H s hs t ht
    have hPerim_D : ∀ t ∈ Set.Icc (0 : ℝ) 1, D (sqPerimParam 1 (8 * t)) = α t := by
      intro t ht
      have hq0 : sqPerimParam 1 (8 * t) = q_sq (0, t) := by
        rw [hSqPerim_eq t ht]
        dsimp only [q_sq]
        exact Prod.ext (by ring) (by ring)
      rw [hq0, hDq (0, t) ⟨⟨le_rfl, by norm_num⟩, ht⟩]
      exact (hEnd_H t ht).1
    exact ⟨D, hCont_D, hMaps_D, hPerim_D⟩
  have hSqContr : ∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (D : ℝ × ℝ → (Fin n_t → ℝ)),
      ContinuousOn D (closedSquare2 1) →
      Set.MapsTo D (closedSquare2 1) Y →
      IsZHNullhomotopicLoopIn Y (fun t => D (sqPerimParam 1 (8 * t))) := by
    intro n_t Y D hCont_D hMaps_D
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
    refine ⟨fun st => D (q_sq st), D (0, 0), hMaps_D h00,
      hCont_D.comp hCont_q.continuousOn (fun st hst => (hq_norm st hst).1),
      fun s hs t ht => hMaps_D (hq_norm (s, t) ⟨hs, ht⟩).1,
      fun s _hs => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · dsimp only [q_sq]
      rw [hPerim_01_wrap]
    · dsimp only
      congr 1
      rw [hSqPerim_eq t ht]
      dsimp only [q_sq]
      exact Prod.ext (by ring) (by ring)
    · dsimp only
      congr 1
      dsimp only [q_sq]
      exact Prod.ext (by ring) (by ring)

  
  have hInvCompact : ∀ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
      [T2Space X] [T2Space Z]
      (x₀ : X) (K : Set X) (S : Set Z) (φ : X → Z),
      IsCompact K →
      ContinuousOn φ K →
      Set.InjOn φ K →
      φ '' K = S →
      ∃ φ_inv : Z → X,
        ContinuousOn φ_inv S ∧
        Set.MapsTo φ_inv S K ∧
        ∀ x ∈ K, φ_inv (φ x) = x := by
    intro X Z _ _ _ _ x₀ K S φ hComp_K hCont_φ hInj_φ hImg
    let φ_inv : Z → X := fun z =>
      if hz : z ∈ φ '' K then Classical.choose hz else x₀
    have hLeft : ∀ x ∈ K, φ_inv (φ x) = x := by
      intro x hxK
      have hz : φ x ∈ φ '' K := ⟨x, hxK, rfl⟩
      have hdef : φ_inv (φ x) = Classical.choose hz := dif_pos hz
      rw [hdef]
      exact hInj_φ (Classical.choose_spec hz).1 hxK (Classical.choose_spec hz).2
    have hMaps : Set.MapsTo φ_inv S K := by
      intro z hzS
      have hz : z ∈ φ '' K := hImg.symm ▸ hzS
      have hdef : φ_inv z = Classical.choose hz := dif_pos hz
      rw [hdef]
      exact (Classical.choose_spec hz).1
    have hCont : ContinuousOn φ_inv S := by
      rw [← hImg, continuousOn_iff_isClosed]
      intro C hClosed_C
      have hClosed_KC : IsClosed (K ∩ C) := hComp_K.isClosed.inter hClosed_C
      have hComp_KC : IsCompact (K ∩ C) :=
        IsCompact.of_isClosed_subset hComp_K hClosed_KC Set.inter_subset_left
      let F : Set Z := φ '' (K ∩ C)
      have hClosed_F : IsClosed F :=
        (hComp_KC.image_of_continuousOn (hCont_φ.mono Set.inter_subset_left)).isClosed
      refine ⟨F, hClosed_F, ?_⟩
      ext z
      constructor
      · rintro ⟨hzC, ⟨x, hxK, rfl⟩⟩
        have hxC : x ∈ C := by
          have : φ_inv (φ x) ∈ C := hzC
          rwa [hLeft x hxK] at this
        exact ⟨⟨x, ⟨hxK, hxC⟩, rfl⟩, ⟨x, hxK, rfl⟩⟩
      · rintro ⟨⟨x, ⟨hxK, hxC⟩, rfl⟩, _⟩
        refine ⟨?_, ⟨x, hxK, rfl⟩⟩
        change φ_inv (φ x) ∈ C
        rwa [hLeft x hxK]
    exact ⟨φ_inv, hCont, hMaps, hLeft⟩
  have hSq_comp : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc
  have hBdry_sub_carrier : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
    rintro N tris w ⟨e, he_bdry, hw_e⟩
    have he_edges : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, _, f, hf_tris, he_sub⟩ := Finset.mem_filter.mp he_edges
    exact ⟨f, hf_tris, hw_e.1, hw_e.2.1, fun i hi => hw_e.2.2 i (fun hie => hi (he_sub hie))⟩

  
  have hClosed_simplex : ∀ (N : ℕ) (s : Finset (Fin N)), IsClosed (simplexCarrier N s) := by
    intro N s
    have hEq : simplexCarrier N s =
        ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
         {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1}) ∩
        (⋂ i : Fin N, if i ∈ s then Set.univ else {w : Fin N → ℝ | w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun i => ?_⟩
        by_cases his : i ∈ s
        · simp [his]
        · simp [his, h3 i his]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun i his => ?_⟩
        have hi := h3 i
        simpa [his] using hi
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases his : i ∈ s
    · simp [his, isClosed_univ]
    · simp [his, isClosed_eq (continuous_apply i) continuous_const]
  have hClosed_surf : ∀ (N : ℕ) (ts : List (Finset (Fin N))), IsClosed (surf2Carrier N ts) := by
    intro N ts
    have hEq : surf2Carrier N ts = ⋃ f ∈ ts.toFinset, simplexCarrier N f := by
      ext w
      simp [surf2Carrier]
    rw [hEq]
    exact isClosed_biUnion_finset fun f _ => hClosed_simplex N f

  
  refine ⟨⟨hPerimSurj, hPerimMem, hSqCap, ?_⟩, ?_, ?_⟩
  · 
    intro N n_t S_sq geom_D Y F_sq hComp_S hInj_geom hImg_geom hCont_F hMaps_F
    obtain ⟨geom_inv, hCont_inv, hMaps_inv, hLeft_inv⟩ :=
      hInvCompact (0 : Fin N → ℝ) S_sq (closedSquare2 1) geom_D
        hComp_S geom_D.continuous_of_finiteDimensional.continuousOn hInj_geom hImg_geom
    let D_sq : ℝ × ℝ → (Fin n_t → ℝ) := fun p => F_sq (geom_inv p)
    have hCont_Dsq : ContinuousOn D_sq (closedSquare2 1) := hCont_F.comp hCont_inv hMaps_inv
    have hMaps_Dsq : Set.MapsTo D_sq (closedSquare2 1) Y := hMaps_F.comp hMaps_inv
    refine ⟨D_sq, hCont_Dsq, hMaps_Dsq, fun w hw => ?_, hSqContr n_t Y D_sq hCont_Dsq hMaps_Dsq⟩
    dsimp only [D_sq]
    rw [hLeft_inv w hw]
  · 
    intro N tris cyc hDisk hWalk
    obtain ⟨_sqTris, Φ, _θ, _hSqT, hCont_Φ, hInj_Φ, hImg_Φ, _hAff, hProp_Φ, _⟩ :=
      hDiskParam N tris cyc hDisk hWalk
    obtain ⟨Φ_inv, hCont_Φinv, hMaps_Φinv, hLeft_Φinv⟩ :=
      hInvCompact ((0 : ℝ), (0 : ℝ)) (closedSquare2 1) (surf2Carrier N tris) Φ
        hSq_comp hCont_Φ hInj_Φ hImg_Φ
    have hBdry_sub : surf2BdryCarrier N tris ⊆ surf2Carrier N tris := hBdry_sub_carrier N tris
    let ω : ℝ → (Fin N → ℝ) := fun t => Φ (sqPerimParam 1 (8 * t))
    have hCont_ω : ContinuousOn ω (Set.Icc (0 : ℝ) 1) :=
      hCont_Φ.comp hPer_cont (fun t ht => (hPerimMem t ht).1)
    have hω_01 : ω 0 = ω 1 := congrArg Φ hPer_01
    have hω_img : ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N tris := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (hProp_Φ _ (hPerimMem t ht).1).mpr (hPerimMem t ht).2
      · intro hw_bdry
        have hw_car : w ∈ Φ '' closedSquare2 1 := hImg_Φ.symm ▸ hBdry_sub hw_bdry
        rcases hw_car with ⟨p, hp_sq, rfl⟩
        have hp_max : max (|p.1|) (|p.2|) = 1 := (hProp_Φ p hp_sq).mp hw_bdry
        obtain ⟨t, ht, hper_t⟩ := hPerimSurj p hp_sq hp_max
        exact ⟨t, ht, congrArg Φ hper_t⟩
    refine ⟨ω, hCont_ω, hω_01, hω_img, hBdry_sub, ?_, ?_⟩
    · intro n_t Y f hNull
      obtain ⟨D, hCont_D, hMaps_D, hPerim_D⟩ := hSqCap n_t Y (fun t => f (ω t)) hNull
      let G : (Fin N → ℝ) → (Fin n_t → ℝ) := fun w => D (Φ_inv w)
      refine ⟨G, hCont_D.comp hCont_Φinv hMaps_Φinv, hMaps_D.comp hMaps_Φinv, ?_⟩
      intro w hw_bdry
      rw [← hω_img] at hw_bdry
      rcases hw_bdry with ⟨t, ht, rfl⟩
      dsimp only [G, ω]
      rw [hLeft_Φinv (sqPerimParam 1 (8 * t)) (hPerimMem t ht).1, hPerim_D t ht]
    · intro n_t Y G hCont_G hMaps_G
      have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (surf2Carrier N tris) := by
        intro p hp
        rw [← hImg_Φ]
        exact ⟨p, hp, rfl⟩
      exact hSqContr n_t Y (fun p => G (Φ p))
        (hCont_G.comp hCont_Φ hMaps_Φ) (hMaps_G.comp hMaps_Φ)
  · 
    intro N n_t α_idx tris_tot tris_base L tris_sub Y G_base G_sub
      hTot hDisj hCont_base hMaps_base hSub
    let C_base : Set (Fin N → ℝ) := surf2Carrier N tris_base
    let C_sub : Fin L.length → Set (Fin N → ℝ) := fun i =>
      surf2Carrier N (tris_sub (L[i.val]'i.isLt))
    let U_sub : Set (Fin N → ℝ) := ⋃ i : Fin L.length, C_sub i
    have hU_eq : (⋃ a ∈ L, surf2Carrier N (tris_sub a)) = U_sub := by
      ext w
      simp only [Set.mem_iUnion, U_sub, C_sub]
      constructor
      · rintro ⟨a, haL, hw⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp haL
        exact ⟨⟨k, hk⟩, hw⟩
      · rintro ⟨i, hw⟩
        exact ⟨L[i.val]'i.isLt, List.getElem_mem i.isLt, hw⟩
    have hTot_eq : surf2Carrier N tris_tot = C_base ∪ U_sub := by
      rw [hTot, hU_eq]
    let G : (Fin N → ℝ) → (Fin n_t → ℝ) := fun w =>
      if hw : ∃ i : Fin L.length, w ∈ C_sub i then G_sub (Classical.choose hw) w else G_base w
    have hEq_sub : ∀ (i : Fin L.length), ∀ w ∈ C_sub i, G w = G_sub i w := by
      intro i w hw_i
      have hw : ∃ j : Fin L.length, w ∈ C_sub j := ⟨i, hw_i⟩
      have hdef : G w = G_sub (Classical.choose hw) w := dif_pos hw
      rw [hdef]
      have hj₀ : w ∈ C_sub (Classical.choose hw) := Classical.choose_spec hw
      have heq_idx : Classical.choose hw = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj (Classical.choose hw) i hne) hj₀ hw_i
      rw [heq_idx]
    have hEq_base : ∀ w ∈ C_base, G w = G_base w := by
      intro w hw_b
      by_cases hw : ∃ i : Fin L.length, w ∈ C_sub i
      · let i₀ := Classical.choose hw
        have hw_i0 : w ∈ C_sub i₀ := Classical.choose_spec hw
        rw [hEq_sub i₀ w hw_i0]
        exact (hSub i₀).2.2 w ⟨hw_b, hw_i0⟩
      · exact dif_neg hw
    have hCont_G_base : ContinuousOn G C_base :=
      hCont_base.congr (fun w hw => hEq_base w hw)
    have hCont_G_sub : ContinuousOn G U_sub := by
      rw [continuousOn_iff_isClosed]
      intro F hClosed_F
      have hClosed_Ki : ∀ i : Fin L.length, IsClosed ((G_sub i) ⁻¹' F ∩ C_sub i) := by
        intro i
        obtain ⟨V_i, hClosed_Vi, hEq_Vi⟩ := continuousOn_iff_isClosed.mp (hSub i).1 F hClosed_F
        rw [hEq_Vi]
        exact hClosed_Vi.inter (hClosed_surf N _)
      let K : Set (Fin N → ℝ) := ⋃ i : Fin L.length, ((G_sub i) ⁻¹' F ∩ C_sub i)
      have hClosed_K : IsClosed K := isClosed_iUnion_of_finite hClosed_Ki
      refine ⟨K, hClosed_K, ?_⟩
      ext w
      simp only [K, U_sub, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨hwF, ⟨i, hwi⟩⟩
        rw [hEq_sub i w hwi] at hwF
        exact ⟨⟨i, hwF, hwi⟩, ⟨i, hwi⟩⟩
      · rintro ⟨⟨i, hwF, hwi⟩, _⟩
        refine ⟨?_, ⟨i, hwi⟩⟩
        rwa [hEq_sub i w hwi]
    have hCont_G_tot : ContinuousOn G (surf2Carrier N tris_tot) := by
      rw [hTot_eq]
      exact hCont_G_base.union_of_isClosed hCont_G_sub
        (hClosed_surf N tris_base)
        (isClosed_iUnion_of_finite fun i => hClosed_surf N _)
    have hMaps_G_tot : Set.MapsTo G (surf2Carrier N tris_tot) Y := by
      intro w hw_tot
      rw [hTot_eq] at hw_tot
      rcases hw_tot with hw_b | hw_u
      · rw [hEq_base w hw_b]
        exact hMaps_base hw_b
      · rcases Set.mem_iUnion.mp hw_u with ⟨i, hwi⟩
        rw [hEq_sub i w hwi]
        exact (hSub i).2.1 hwi
    exact ⟨G, hCont_G_tot, hMaps_G_tot, hEq_base⟩

