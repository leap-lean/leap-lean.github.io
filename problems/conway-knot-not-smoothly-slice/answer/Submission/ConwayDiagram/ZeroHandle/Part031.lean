import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part029
import Submission.ConwayDiagram.ZeroHandle.Part030

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_bicolor_disk_zmod2_laminar_hierarchy : (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris → Surf2DiskF2BoundingAndLinkConst N tris) →
    (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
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
    ∀ (N_v : ℕ) (tris_white tris_black : List (Finset (Fin N_v))) (cyc_outer : List (Fin N_v)),
      let K := tris_white ++ tris_black
      let E_sep := surf2BdryEdges N_v tris_black
      let V_sep := Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ E_sep, v ∈ e)
      IsCombDisk2 N_v K →
      IsBdryCycleWalk2 N_v K cyc_outer →
      (∀ f : Finset (Fin N_v), ¬ (f ∈ tris_white ∧ f ∈ tris_black)) →
      (∀ v ∈ cyc_outer, ∀ fb ∈ tris_black, v ∉ fb) →
      (∀ e ∈ E_sep, (∃ fw ∈ tris_white, e ⊆ fw) ∧ (∃ fb ∈ tris_black, e ⊆ fb)) →
      (∀ e ∈ surf2Edges N_v K, e ∉ E_sep →
        (∀ f ∈ K, e ⊆ f → f ∈ tris_white) ∨ (∀ f ∈ K, e ⊆ f → f ∈ tris_black)) →
      (∀ v ∈ V_sep, (E_sep.filter (fun e => v ∈ e)).card = 2) →
      ∃ disks : List (List (Finset (Fin N_v)) × List (Fin N_v)),
        (disks.map (fun dc => dc.1.toFinset)).Nodup ∧
        (∀ dc ∈ disks,
          (∀ f ∈ dc.1, f ∈ K) ∧
          IsCombDisk2 N_v dc.1 ∧
          IsBdryCycleWalk2 N_v dc.1 dc.2 ∧
          surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_white ∧
          surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_black) ∧
        (∀ dc₁ ∈ disks, ∀ dc₂ ∈ disks,
          dc₁.1.toFinset ⊆ dc₂.1.toFinset ∨
          dc₂.1.toFinset ⊆ dc₁.1.toFinset ∨
          Disjoint (surf2Carrier N_v dc₁.1) (surf2Carrier N_v dc₂.1)) ∧
        (let maxRoots := disks.filter (fun dc =>
            decide (∀ dc' ∈ disks, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
         let tris_root := K.filter (fun f =>
            decide (∀ dc ∈ maxRoots, f ∉ dc.1))
         (∀ f ∈ tris_root, f ∈ tris_white) ∧
         (∀ t ∈ Set.Icc (0 : ℝ) 1, polyCycleLoop cyc_outer t ∈ surf2Carrier N_v tris_root) ∧
         surf2Carrier N_v K =
           surf2Carrier N_v tris_root ∪ (⋃ dc ∈ maxRoots, surf2Carrier N_v dc.1) ∧
         (∀ i j : Fin maxRoots.length, i ≠ j →
           Disjoint (surf2Carrier N_v maxRoots[i].1) (surf2Carrier N_v maxRoots[j].1)) ∧
         (∀ dc ∈ maxRoots,
           surf2Carrier N_v tris_root ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) ∧
        (∀ dc_star ∈ disks,
          let strictSubs := disks.filter (fun dc =>
            decide (dc.1.toFinset ⊂ dc_star.1.toFinset))
          let children := strictSubs.filter (fun dc =>
            decide (∀ dc' ∈ strictSubs, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
          let tris_A := dc_star.1.filter (fun f =>
            decide (∀ dc ∈ children, f ∉ dc.1))
          ((∀ f ∈ tris_A, f ∈ tris_white) ∨ (∀ f ∈ tris_A, f ∈ tris_black)) ∧
          surf2BdryCarrier N_v dc_star.1 ⊆ surf2Carrier N_v tris_A ∧
          surf2Carrier N_v dc_star.1 =
            surf2Carrier N_v tris_A ∪ (⋃ dc ∈ children, surf2Carrier N_v dc.1) ∧
          (∀ i j : Fin children.length, i ≠ j →
            Disjoint (surf2Carrier N_v children[i].1) (surf2Carrier N_v children[j].1)) ∧
          (∀ dc ∈ children,
            surf2Carrier N_v tris_A ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) :=
by
  
  
  
  have hZ2_01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hZ2_self : ∀ x : ZMod 2, x + x = 0 := by decide
  have hZ2_eq : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have hZ2_cancel : ∀ a b d : ZMod 2, (a + b) + (b + d) = a + d := by decide
  have hZ2_two : ((2 : ℕ) : ZMod 2) = 0 := by decide

  have hSymRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) →
      ∀ {a b : α}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSym a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hSym _ _ hstep)).trans ih

  have hFilterLen : ∀ {α : Type} [DecidableEq α] (L : List α) (hNodup : L.Nodup)
      (p : α → Prop) [DecidablePred p],
      (L.filter (fun x => decide (p x))).length = (L.toFinset.filter p).card := by
    intro α _ L hNodup p _
    have hEq : (L.filter (fun x => decide (p x))).toFinset = L.toFinset.filter p := by
      ext x
      simp
    rw [← List.toFinset_card_of_nodup (hNodup.filter _), hEq]

  have hMemClassFilt : ∀ {α : Type} (s : Finset α) (p : α → Prop) (x : α),
      x ∈ @Finset.filter α p (Classical.decPred p) s ↔ x ∈ s ∧ p x :=
    fun {_} s p x => @Finset.mem_filter _ p (Classical.decPred p) s x

  have hD2Zero : ∀ (N : ℕ) (K : List (Finset (Fin N))),
      IsCombDisk2 N K → Surf2DiskF2BoundingAndLinkConst N K →
      ∀ d : Finset (Fin N) → ZMod 2,
        (∀ e ∈ surf2Edges N K, (∑ f ∈ K.toFinset, if e ⊆ f then d f else 0) = 0) →
        ∀ f ∈ K, d f = 0 := by
    intro N K hDisk hHomK d hEdgeZero
    rcases hDisk with ⟨_, hNodup, hCard3, _, _, hSkelConn, hBdryNe, _, _⟩
    have hVertConst : ∀ v ∈ surf2Verts N K,
        ∀ f₁ ∈ K, ∀ f₂ ∈ K, v ∈ f₁ → v ∈ f₂ → d f₁ = d f₂ :=
      fun v hv => hHomK.2 d v hv (fun e he _ _ => hEdgeZero e he)
    have hWalkConst : ∀ {a b : Fin N},
        Relation.ReflTransGen (fun x y => ∃ g ∈ K, x ∈ g ∧ y ∈ g) a b →
        ∀ f_a ∈ K, a ∈ f_a → ∀ f_b ∈ K, b ∈ f_b → d f_a = d f_b := by
      intro a b hab
      induction hab with
      | refl =>
        intro f_a hf_a ha f_b hf_b hb
        have ha_V : a ∈ surf2Verts N K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_a, hf_a, ha⟩
        exact hVertConst a ha_V f_a hf_a f_b hf_b ha hb
      | @tail m b _ hstep ih =>
        intro f_a hf_a ha f_b hf_b hb
        rcases hstep with ⟨g, hg, hmg, hbg⟩
        have hb_V : b ∈ surf2Verts N K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hbg⟩
        exact (ih f_a hf_a ha g hg hmg).trans (hVertConst b hb_V g hg f_b hf_b hbg hb)
    obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
    rcases Finset.mem_filter.mp he₀_bdry with ⟨he₀_edge, he₀_len1⟩
    have he₀_card1 : (K.toFinset.filter (fun f => e₀ ⊆ f)).card = 1 := by
      rw [← hFilterLen K hNodup (fun f => e₀ ⊆ f)]
      exact he₀_len1
    obtain ⟨f₀, hf₀_sing⟩ := Finset.card_eq_one.mp he₀_card1
    have hf₀_filt : f₀ ∈ K.toFinset.filter (fun f => e₀ ⊆ f) := by rw [hf₀_sing]; simp
    have hf₀_mem : f₀ ∈ K := List.mem_toFinset.mp (Finset.mem_filter.mp hf₀_filt).1
    have hd_f₀ : d f₀ = 0 := by
      have h0 := hEdgeZero e₀ he₀_edge
      rw [← Finset.sum_filter, hf₀_sing, Finset.sum_singleton] at h0
      exact h0
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀_mem]; omega : 0 < f₀.card)
    have ha₀_V : a₀ ∈ surf2Verts N K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, ha₀⟩
    intro f hf
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hCard3 f hf]; omega : 0 < f.card)
    have ha_V : a ∈ surf2Verts N K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, ha⟩
    calc d f = d f₀ := hWalkConst (hSkelConn.2 a ha_V a₀ ha₀_V) f hf ha f₀ hf₀_mem ha₀
      _ = 0 := hd_f₀

  have hD2Inj : ∀ (N : ℕ) (K : List (Finset (Fin N))),
      IsCombDisk2 N K → Surf2DiskF2BoundingAndLinkConst N K →
      ∀ c₁ c₂ : Finset (Fin N) → ZMod 2,
        (∀ e ∈ surf2Edges N K,
          (∑ f ∈ K.toFinset, if e ⊆ f then c₁ f else 0) =
          (∑ f ∈ K.toFinset, if e ⊆ f then c₂ f else 0)) →
        ∀ f ∈ K, c₁ f = c₂ f := by
    intro N K hDisk hHomK c₁ c₂ hEqSum f hf
    have hZero := hD2Zero N K hDisk hHomK (fun g => c₁ g + c₂ g) ?_ f hf
    · exact hZ2_eq (c₁ f) (c₂ f) hZero
    · intro e he
      have hDist : (∑ g ∈ K.toFinset, if e ⊆ g then c₁ g + c₂ g else 0) =
          (∑ g ∈ K.toFinset, if e ⊆ g then c₁ g else 0) +
          (∑ g ∈ K.toFinset, if e ⊆ g then c₂ g else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> simp
      rw [hDist, hEqSum e he]
      exact hZ2_self _

  
  
  
  have hPolyLoopMem : ∀ (N : ℕ) (cyc : List (Fin N)) (L : List (Finset (Fin N))),
      3 ≤ cyc.length →
      (∀ k : Fin cyc.length, ∃ f ∈ L,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ⊆ f) →
      ∀ t : ℝ, polyCycleLoop cyc t ∈ surf2Carrier N L := by
    intro N cyc L hLen3 hEdges t
    let M : ℕ := cyc.length
    have hM_ne : cyc.length ≠ 0 := by omega
    have hM_pos : 0 < M := by omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let u : ℝ := t - (Int.floor t : ℝ)
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Int.floor_le t]
    have hu1 : u < 1 := by dsimp only [u]; linarith [Int.lt_floor_add_one t]
    let s : ℝ := (M : ℝ) * u
    have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hM_rpos) hu0
    have hsM : s < (M : ℝ) := by
      calc s = (M : ℝ) * u := rfl
        _ < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hu1 hM_rpos
        _ = (M : ℝ) := mul_one _
    have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hfl_lt : Int.floor s < (M : ℤ) := by
      apply Int.floor_lt.mpr
      exact_mod_cast hsM
    have htoNat_eq : ((Int.floor s).toNat : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
    have htoNat_le : (Int.floor s).toNat ≤ M - 1 := by omega
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    have hk_eq : k = (Int.floor s).toNat := Nat.min_eq_right htoNat_le
    have hk_lt : k < M := by omega
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by
      rw [hk_eq]
      exact_mod_cast htoNat_eq
    let α : ℝ := s - (k : ℝ)
    have hα0 : 0 ≤ α := by dsimp only [α]; rw [hk_real]; linarith [Int.floor_le s]
    have hα1 : α < 1 := by dsimp only [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s]
    have h1α0 : 0 ≤ 1 - α := by linarith
    obtain ⟨f_k, hf_k, he_sub⟩ := hEdges ⟨k, hk_lt⟩
    refine ⟨f_k, hf_k, ?_⟩
    have hLoopEq : polyCycleLoop cyc t = fun j : Fin N =>
        (if j = cyc[k]'hk_lt then 1 - α else 0) +
        (if j = cyc[(k + 1) % M]'(Nat.mod_lt _ hM_pos) then α else 0) := by
      simp only [polyCycleLoop, hM_ne, ↓reduceDIte]
      rfl
    rw [hLoopEq]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hA : 0 ≤ (if j = cyc[k]'hk_lt then 1 - α else 0) := by split_ifs <;> linarith
      have hB : 0 ≤ (if j = cyc[(k + 1) % M]'(Nat.mod_lt _ hM_pos) then α else 0) := by
        split_ifs <;> linarith
      linarith
    · rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · intro j hj_nf
      have hj_ne0 : j ≠ cyc[k]'hk_lt := fun hEq =>
        hj_nf (he_sub (hEq ▸ Finset.mem_insert_self _ _))
      have hj_ne1 : j ≠ cyc[(k + 1) % M]'(Nat.mod_lt _ hM_pos) := fun hEq =>
        hj_nf (he_sub (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      simp [hj_ne0, hj_ne1]

  have hDisjVertsCarrier : ∀ (N : ℕ) (L₁ L₂ : List (Finset (Fin N))),
      Disjoint (surf2Verts N L₁) (surf2Verts N L₂) →
      Disjoint (surf2Carrier N L₁) (surf2Carrier N L₂) := by
    intro N L₁ L₂ hDisj
    rw [Set.disjoint_left]
    rintro w ⟨f₁, hf₁, hw₁⟩ ⟨f₂, hf₂, hw₂⟩
    have hex : ∃ i : Fin N, w i ≠ 0 := by
      by_contra! hAll0
      have h0 : (∑ i : Fin N, w i) = 0 := Finset.sum_eq_zero fun i _ => hAll0 i
      linarith [hw₁.2.1]
    obtain ⟨i, hwi⟩ := hex
    have hi₁ : i ∈ f₁ := by by_contra hni; exact hwi (hw₁.2.2 i hni)
    have hi₂ : i ∈ f₂ := by by_contra hni; exact hwi (hw₂.2.2 i hni)
    exact Finset.disjoint_left.mp hDisj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hi₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hi₂⟩)

  have hSharedTriNotDisj : ∀ (N : ℕ) (L₁ L₂ : List (Finset (Fin N))) (f : Finset (Fin N)),
      f.card = 3 → f ∈ L₁ → f ∈ L₂ →
      ¬ Disjoint (surf2Carrier N L₁) (surf2Carrier N L₂) := by
    intro N L₁ L₂ f hCard3 hf₁ hf₂ hDisj
    let b : Fin N → ℝ := simpBarycenter N f
    have hb_mem : b ∈ simplexCarrier N f := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [b, simpBarycenter]
        rw [hCard3]
        split_ifs <;> norm_num
      · dsimp only [b, simpBarycenter]
        rw [hCard3, ← Finset.sum_filter]
        have hFilt : (Finset.univ : Finset (Fin N)).filter (fun i => i ∈ f) = f := by
          ext i; simp
        rw [hFilt, Finset.sum_const, nsmul_eq_mul, hCard3]
        norm_num
      · intro i hi
        dsimp only [b, simpBarycenter]
        simp [hi]
    exact Set.disjoint_left.mp hDisj ⟨f, hf₁, hb_mem⟩ ⟨f, hf₂, hb_mem⟩

  have hBdryLiftCarrier : ∀ (N : ℕ) (D L : List (Finset (Fin N))) (E_c : Finset (Finset (Fin N))),
      surf2BdryEdges N D = E_c →
      (∀ e ∈ E_c, ∃ g ∈ L, e ⊆ g) →
      surf2BdryCarrier N D ⊆ surf2Carrier N L := by
    rintro N D L E_c hBdryEq hLift w ⟨e, he_bdry, hw_e⟩
    rw [hBdryEq] at he_bdry
    obtain ⟨g, hg, heg⟩ := hLift e he_bdry
    exact ⟨g, hg, hw_e.1, hw_e.2.1, fun i hig => hw_e.2.2 i (fun hie => hig (heg hie))⟩

  have hCutBdrySupport : ∀ (N : ℕ) (K tris_out : List (Finset (Fin N)))
      (E_c : Finset (Finset (Fin N))) (c : Finset (Fin N) → ZMod 2),
      let D := K.filter (fun f => decide (c f = 1))
      IsCombDisk2 N K →
      Surf2DiskF2BoundingAndLinkConst N K →
      (∀ e ∈ surf2Edges N K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) = if e ∈ E_c then 1 else 0) →
      surf2BdryEdges N D = E_c →
      (∀ f ∈ tris_out, f ∈ K ∧ f ∉ D) →
      surf2Carrier N tris_out ∩ surf2Carrier N D ⊆ surf2BdryCarrier N D := by
    intro N K tris_out E_c c D hDiskK hHomK hBdryC hBdryDEq hOut w ⟨⟨f₀, hf₀_out, hw₀⟩, ⟨f₁, hf₁_D, hw₁⟩⟩
    rcases hOut f₀ hf₀_out with ⟨hf₀_K, hf₀_nD⟩
    have hf₁_K : f₁ ∈ K := (List.mem_filter.mp hf₁_D).1
    have hc₁ : c f₁ = 1 := of_decide_eq_true (List.mem_filter.mp hf₁_D).2
    have hc₀ : c f₀ = 0 := by
      rcases hZ2_01 (c f₀) with h0 | h1
      · exact h0
      · exfalso
        exact hf₀_nD (List.mem_filter.mpr ⟨hf₀_K, decide_eq_true h1⟩)
    have hf01_ne : f₀ ≠ f₁ := fun hEq => by rw [hEq, hc₁] at hc₀; exact one_ne_zero hc₀
    let σ : Finset (Fin N) :=
      @Finset.filter (Fin N) (fun v => w v ≠ 0) (Classical.decPred _) Finset.univ
    have hw_σ : w ∈ simplexCarrier N σ := by
      refine ⟨hw₀.1, hw₀.2.1, fun i hi => ?_⟩
      by_contra hne
      exact hi ((hMemClassFilt _ _ _).mpr ⟨Finset.mem_univ _, hne⟩)
    have hσ_ne : σ.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have h0 : (∑ i : Fin N, w i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_contra hne
        have hi : i ∈ σ := (hMemClassFilt _ _ _).mpr ⟨Finset.mem_univ _, hne⟩
        rw [hEmp] at hi
        exact Finset.notMem_empty i hi
      linarith [hw₀.2.1]
    have hσ_sub : σ ⊆ f₀ ∩ f₁ := by
      intro v hv
      have hwv : w v ≠ 0 := ((hMemClassFilt _ _ _).mp hv).2
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · by_contra hnv; exact hwv (hw₀.2.2 v hnv)
      · by_contra hnv; exact hwv (hw₁.2.2 v hnv)
    have hCardf₀ : f₀.card = 3 := hDiskK.2.2.1 f₀ hf₀_K
    have hInterLe2 : (f₀ ∩ f₁).card ≤ 2 := by
      have hle3 : (f₀ ∩ f₁).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hCardf₀)
      by_contra hgt2
      have heq3 : (f₀ ∩ f₁).card = 3 := by omega
      have hEq0 : f₀ ∩ f₁ = f₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hEq1 : f₀ ∩ f₁ = f₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hDiskK.2.2.1 f₁ hf₁_K]; omega)
      exact hf01_ne (hEq0.symm.trans hEq1)
    have hσ_le2 : σ.card ≤ 2 := (Finset.card_le_card hσ_sub).trans hInterLe2
    have hσ_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
    have hσ_cases : σ.card = 1 ∨ σ.card = 2 := by omega
    rcases hσ_cases with hC1 | hC2
    · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hC1
      have hv_σ : v ∈ σ := by rw [hv_eq]; simp
      rcases Finset.mem_inter.mp (hσ_sub hv_σ) with ⟨hv_f₀, hv_f₁⟩
      have hv_surf : v ∈ surf2Verts N K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_K, hv_f₀⟩
      have hex_e : ∃ e ∈ E_c, v ∈ e := by
        by_contra hNoE
        have hZeroStar : ∀ e ∈ surf2Edges N K, e ∉ surf2BdryEdges N K → v ∈ e →
            (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) = 0 := by
          intro e he _ hve
          rw [hBdryC e he]
          have hne_c : e ∉ E_c := fun hec => hNoE ⟨e, hec, hve⟩
          simp [hne_c]
        have hEq01 := hHomK.2 c v hv_surf hZeroStar f₀ hf₀_K f₁ hf₁_K hv_f₀ hv_f₁
        rw [hc₀, hc₁] at hEq01
        exact zero_ne_one hEq01
      obtain ⟨e, he_c, hv_e⟩ := hex_e
      refine ⟨e, by rwa [hBdryDEq], hw_σ.1, hw_σ.2.1, fun i hie => hw_σ.2.2 i ?_⟩
      rw [hv_eq]
      intro hi_v
      exact hie ((Finset.mem_singleton.mp hi_v) ▸ hv_e)
    · have hσ_sub0 : σ ⊆ f₀ := hσ_sub.trans Finset.inter_subset_left
      have hσ_sub1 : σ ⊆ f₁ := hσ_sub.trans Finset.inter_subset_right
      have hσ_edge : σ ∈ surf2Edges N K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2, f₀, hf₀_K, hσ_sub0⟩
      let S_σ := K.toFinset.filter (fun f => σ ⊆ f)
      have hPairSub : ({f₀, f₁} : Finset (Finset (Fin N))) ⊆ S_σ :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf₀_K, hσ_sub0⟩,
           Finset.singleton_subset_iff.mpr
             (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf₁_K, hσ_sub1⟩)⟩
      have hPairCard : ({f₀, f₁} : Finset (Finset (Fin N))).card = 2 := Finset.card_pair hf01_ne
      have hS_le2 : S_σ.card ≤ 2 := by
        have hL := hFilterLen K hDiskK.2.1 (fun f => σ ⊆ f)
        dsimp only [S_σ]
        rcases hDiskK.2.2.2.1 σ hσ_edge with h1 | h2 <;> omega
      have hS_eq : ({f₀, f₁} : Finset (Finset (Fin N))) = S_σ :=
        Finset.eq_of_subset_of_card_le hPairSub (by omega)
      have hSum1 := hBdryC σ hσ_edge
      rw [← Finset.sum_filter] at hSum1
      change (∑ f ∈ S_σ, c f) = if σ ∈ E_c then 1 else 0 at hSum1
      rw [← hS_eq, Finset.sum_pair hf01_ne, hc₀, hc₁, zero_add] at hSum1
      have hσ_in_Ec : σ ∈ E_c := by
        by_contra hn
        simp [hn] at hSum1
      exact ⟨σ, by rwa [hBdryDEq], hw_σ⟩

  
  
  
  have hS3 : ∀ (N : ℕ) (K : List (Finset (Fin N)))
      (E₁ E₂ : Finset (Finset (Fin N))) (c₁ c₂ : Finset (Fin N) → ZMod 2),
      let V₁ : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E₁, v ∈ e)
      let V₂ : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E₂, v ∈ e)
      let D₁ : List (Finset (Fin N)) := K.filter (fun f => decide (c₁ f = 1))
      let D₂ : List (Finset (Fin N)) := K.filter (fun f => decide (c₂ f = 1))
      IsCombDisk2 N K →
      Surf2DiskF2BoundingAndLinkConst N K →
      E₁.Nonempty → E₂.Nonempty →
      E₁ ⊆ surf2Edges N K → E₂ ⊆ surf2Edges N K →
      Disjoint V₁ V₂ →
      (∀ u ∈ V₁, ∀ v ∈ V₁, Relation.ReflTransGen (fun a b => ∃ e ∈ E₁, a ∈ e ∧ b ∈ e) u v) →
      (∀ u ∈ V₂, ∀ v ∈ V₂, Relation.ReflTransGen (fun a b => ∃ e ∈ E₂, a ∈ e ∧ b ∈ e) u v) →
      (∀ e ∈ surf2Edges N K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c₁ f else 0) = if e ∈ E₁ then 1 else 0) →
      (∀ e ∈ surf2Edges N K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c₂ f else 0) = if e ∈ E₂ then 1 else 0) →
      (∀ e ∈ surf2BdryEdges N K, ∀ f ∈ K, e ⊆ f → c₁ f = 0 ∧ c₂ f = 0) →
      (D₁.toFinset ⊆ D₂.toFinset ∨ D₂.toFinset ⊆ D₁.toFinset ∨
        Disjoint (surf2Verts N D₁) (surf2Verts N D₂)) ∧
      (D₁.toFinset ⊂ D₂.toFinset → ∀ v ∈ V₂, ∀ f ∈ K, v ∈ f → f ∉ D₁) := by
    intro N K E₁ E₂ c₁ c₂ V₁ V₂ D₁ D₂ hDiskK hHomK hE₁_ne hE₂_ne hE₁_sub hE₂_sub
      hDisjV hConn₁ hConn₂ hBdry₁ hBdry₂ hOutZero
    have hDisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have he_card : e.card = 2 := (Finset.mem_filter.mp (hE₁_sub he₁)).2.1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact Finset.disjoint_left.mp hDisjV
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he₁, hv⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he₂, hv⟩)
    obtain ⟨e₁₀, he₁₀⟩ := id hE₁_ne
    have hD₁_ne : ∃ f₁ ∈ D₁, True := by
      have hSum1 := hBdry₁ e₁₀ (hE₁_sub he₁₀)
      simp only [he₁₀, ↓reduceIte] at hSum1
      have hex : ∃ f ∈ K.toFinset, (if e₁₀ ⊆ f then c₁ f else 0) ≠ 0 := by
        by_contra! hAll0
        rw [Finset.sum_eq_zero hAll0] at hSum1
        exact zero_ne_one hSum1
      obtain ⟨f₁, hf₁_mem, hf₁_nz⟩ := hex
      split_ifs at hf₁_nz with hsub
      · rcases hZ2_01 (c₁ f₁) with h0 | h1
        · exact absurd h0 hf₁_nz
        · exact ⟨f₁, List.mem_filter.mpr ⟨List.mem_toFinset.mp hf₁_mem, decide_eq_true h1⟩, trivial⟩
      · exact absurd rfl hf₁_nz
    have hCrossConst : ∀ (EA EB : Finset (Finset (Fin N))) (cB : Finset (Fin N) → ZMod 2),
        let VA := Finset.univ.filter (fun v : Fin N => ∃ e ∈ EA, v ∈ e)
        let VB := Finset.univ.filter (fun v : Fin N => ∃ e ∈ EB, v ∈ e)
        EA.Nonempty → EA ⊆ surf2Edges N K → Disjoint VA VB →
        (∀ u ∈ VA, ∀ v ∈ VA, Relation.ReflTransGen (fun a b => ∃ e ∈ EA, a ∈ e ∧ b ∈ e) u v) →
        (∀ e ∈ surf2Edges N K,
          (∑ f ∈ K.toFinset, if e ⊆ f then cB f else 0) = if e ∈ EB then 1 else 0) →
        ∃ β : ZMod 2, ∀ v ∈ VA, ∀ f ∈ K, v ∈ f → cB f = β := by
      intro EA EB cB VA VB hEA_ne hEA_sub hDisjAB hConnA hBdryB
      have hStar : ∀ v ∈ VA, ∀ f ∈ K, ∀ g ∈ K, v ∈ f → v ∈ g → cB f = cB g := by
        intro v hv f hf g hg hvf hvg
        have hv_surf : v ∈ surf2Verts N K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hvf⟩
        refine hHomK.2 cB v hv_surf (fun e he _ hve => ?_) f hf g hg hvf hvg
        rw [hBdryB e he]
        have hneB : e ∉ EB := fun heB =>
          Finset.disjoint_left.mp hDisjAB hv
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heB, hve⟩)
        simp [hneB]
      have hWalk : ∀ {u v : Fin N},
          Relation.ReflTransGen (fun a b => ∃ e ∈ EA, a ∈ e ∧ b ∈ e) u v →
          u ∈ VA → ∀ f_u ∈ K, u ∈ f_u → ∀ f_v ∈ K, v ∈ f_v → cB f_u = cB f_v := by
        intro u v huv
        induction huv with
        | refl =>
          intro hu f_u hf_u hu_in f_v hf_v hv_in
          exact hStar u hu f_u hf_u f_v hf_v hu_in hv_in
        | @tail m v _ hstep ih =>
          intro hu f_u hf_u hu_in f_v hf_v hv_in
          rcases hstep with ⟨e, heA, hm_e, hv_e⟩
          rcases (Finset.mem_filter.mp (hEA_sub heA)).2 with ⟨_, h_e, hh_e, he_sub⟩
          have hv_VA : v ∈ VA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heA, hv_e⟩
          exact (ih hu f_u hf_u hu_in h_e hh_e (he_sub hm_e)).trans
            (hStar v hv_VA h_e hh_e f_v hf_v (he_sub hv_e) hv_in)
      obtain ⟨e₀, he₀⟩ := hEA_ne
      rcases (Finset.mem_filter.mp (hEA_sub he₀)).2 with ⟨he₀_card, f₀, hf₀, he₀_sub⟩
      obtain ⟨u₀, hu₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
      have hu₀_VA : u₀ ∈ VA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, he₀, hu₀_e⟩
      refine ⟨cB f₀, fun v hv f hf hvf => ?_⟩
      exact hWalk (hConnA v hv u₀ hu₀_VA) hv f hf hvf f₀ hf₀ (he₀_sub hu₀_e)
    obtain ⟨β₁₂, hβ₁₂⟩ := hCrossConst E₁ E₂ c₂ hE₁_ne hE₁_sub hDisjV hConn₁ hBdry₂
    obtain ⟨β₂₁, hβ₂₁⟩ := hCrossConst E₂ E₁ c₁ hE₂_ne hE₂_sub hDisjV.symm hConn₂ hBdry₁
    have hPolyZero : ∀ P : ZMod 2 → ZMod 2 → ZMod 2,
        P 0 0 = 0 →
        P 0 β₁₂ + P 1 β₁₂ = 0 →
        P β₂₁ 0 + P β₂₁ 1 = 0 →
        ∀ f ∈ K, P (c₁ f) (c₂ f) = 0 := by
      intro P hP00 hP1 hP2
      refine hD2Zero N K hDiskK hHomK (fun f => P (c₁ f) (c₂ f)) ?_
      intro e he
      let S_e := K.toFinset.filter (fun f => e ⊆ f)
      have hLenEq : (K.filter (fun f => decide (e ⊆ f))).length = S_e.card :=
        hFilterLen K hDiskK.2.1 (fun f => e ⊆ f)
      by_cases he_bdry : e ∈ surf2BdryEdges N K
      · have hCard1 : S_e.card = 1 := by
          have := (Finset.mem_filter.mp he_bdry).2
          omega
        obtain ⟨fb, hfb_eq⟩ := Finset.card_eq_one.mp hCard1
        have hfb_mem : fb ∈ S_e := by rw [hfb_eq]; simp
        rcases Finset.mem_filter.mp hfb_mem with ⟨hfb_K, he_fb⟩
        rcases hOutZero e he_bdry fb (List.mem_toFinset.mp hfb_K) he_fb with ⟨hc10, hc20⟩
        rw [← Finset.sum_filter]
        change (∑ f ∈ S_e, P (c₁ f) (c₂ f)) = 0
        rw [hfb_eq, Finset.sum_singleton, hc10, hc20, hP00]
      · have hCard2 : S_e.card = 2 := by
          rcases hDiskK.2.2.2.1 e he with h1 | h2
          · exfalso; exact he_bdry (Finset.mem_filter.mpr ⟨he, h1⟩)
          · omega
        obtain ⟨fa, fb, hfab, hSe_eq⟩ := Finset.card_eq_two.mp hCard2
        have hfa_S : fa ∈ S_e := by rw [hSe_eq]; simp
        have hfb_S : fb ∈ S_e := by rw [hSe_eq]; simp
        rcases Finset.mem_filter.mp hfa_S with ⟨hfa_K, he_fa⟩
        rcases Finset.mem_filter.mp hfb_S with ⟨hfb_K, he_fb⟩
        have hfa_mem : fa ∈ K := List.mem_toFinset.mp hfa_K
        have hfb_mem : fb ∈ K := List.mem_toFinset.mp hfb_K
        have hSum1 := hBdry₁ e he
        have hSum2 := hBdry₂ e he
        rw [← Finset.sum_filter] at hSum1 hSum2
        change (∑ f ∈ S_e, c₁ f) = _ at hSum1
        change (∑ f ∈ S_e, c₂ f) = _ at hSum2
        rw [hSe_eq, Finset.sum_pair hfab] at hSum1 hSum2
        rw [← Finset.sum_filter]
        change (∑ f ∈ S_e, P (c₁ f) (c₂ f)) = 0
        rw [hSe_eq, Finset.sum_pair hfab]
        have he_card2 : e.card = 2 := (Finset.mem_filter.mp he).2.1
        obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        by_cases he₁ : e ∈ E₁
        · simp only [he₁, ↓reduceIte] at hSum1
          have hv_V₁ : v ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he₁, hv_e⟩
          rw [hβ₁₂ v hv_V₁ fa hfa_mem (he_fa hv_e), hβ₁₂ v hv_V₁ fb hfb_mem (he_fb hv_e)]
          have h01 : (c₁ fa = 0 ∧ c₁ fb = 1) ∨ (c₁ fa = 1 ∧ c₁ fb = 0) := by
            revert hSum1; generalize c₁ fa = x; generalize c₁ fb = y; revert x y; decide
          rcases h01 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]; exact hP1
          · rw [hx, hy, add_comm]; exact hP1
        · simp only [he₁, ↓reduceIte] at hSum1
          have hc1_eq : c₁ fa = c₁ fb := hZ2_eq _ _ hSum1
          by_cases he₂ : e ∈ E₂
          · simp only [he₂, ↓reduceIte] at hSum2
            have hv_V₂ : v ∈ V₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he₂, hv_e⟩
            rw [hβ₂₁ v hv_V₂ fa hfa_mem (he_fa hv_e), hβ₂₁ v hv_V₂ fb hfb_mem (he_fb hv_e)]
            have h01 : (c₂ fa = 0 ∧ c₂ fb = 1) ∨ (c₂ fa = 1 ∧ c₂ fb = 0) := by
              revert hSum2; generalize c₂ fa = x; generalize c₂ fb = y; revert x y; decide
            rcases h01 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy]; exact hP2
            · rw [hx, hy, add_comm]; exact hP2
          · simp only [he₂, ↓reduceIte] at hSum2
            have hc2_eq : c₂ fa = c₂ fb := hZ2_eq _ _ hSum2
            rw [hc1_eq, hc2_eq]
            exact hZ2_self _
    rcases hZ2_01 β₁₂ with h12 | h12 <;> rcases hZ2_01 β₂₁ with h21 | h21
    · 
      have hProd := hPolyZero (fun x y => x * y) (by decide)
        (by rw [h12]; decide) (by rw [h21]; decide)
      refine ⟨Or.inr (Or.inr ?_), ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rcases (Finset.mem_filter.mp hv₁).2 with ⟨g₁, hg₁_D, hvg₁⟩
        rcases (Finset.mem_filter.mp hv₂).2 with ⟨g₂, hg₂_D, hvg₂⟩
        have hg₁_K : g₁ ∈ K := (List.mem_filter.mp hg₁_D).1
        have hc₁_g₁ : c₁ g₁ = 1 := of_decide_eq_true (List.mem_filter.mp hg₁_D).2
        have hg₂_K : g₂ ∈ K := (List.mem_filter.mp hg₂_D).1
        have hc₂_g₂ : c₂ g₂ = 1 := of_decide_eq_true (List.mem_filter.mp hg₂_D).2
        by_cases hv_V₁ : v ∈ V₁
        · have hc₂_0 := hβ₁₂ v hv_V₁ g₂ hg₂_K hvg₂
          rw [h12, hc₂_g₂] at hc₂_0
          exact one_ne_zero hc₂_0
        · have hv_surf : v ∈ surf2Verts N K :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁_K, hvg₁⟩
          have hc₁_eq := hHomK.2 c₁ v hv_surf (fun e he _ hve => by
            rw [hBdry₁ e he]
            have hne₁ : e ∉ E₁ := fun he₁ =>
              hv_V₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he₁, hve⟩)
            simp [hne₁]) g₁ hg₁_K g₂ hg₂_K hvg₁ hvg₂
          have h0 := hProd g₂ hg₂_K
          rw [← hc₁_eq, hc₁_g₁, hc₂_g₂] at h0
          exact one_ne_zero h0
      · intro _ v hv₂ f hf hvf hf_D₁
        have hc₁_f : c₁ f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D₁).2
        have hc₁_0 := hβ₂₁ v hv₂ f hf hvf
        rw [h21, hc₁_f] at hc₁_0
        exact one_ne_zero hc₁_0
    · 
      have hSub : D₂.toFinset ⊆ D₁.toFinset := by
        have hP := hPolyZero (fun x y => (1 + x) * y) (by decide)
          (by rw [h12]; decide) (by rw [h21]; decide)
        intro f hf
        have hf_D₂ : f ∈ D₂ := List.mem_toFinset.mp hf
        have hf_K : f ∈ K := (List.mem_filter.mp hf_D₂).1
        have hc₂_f : c₂ f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D₂).2
        have h0 := hP f hf_K
        rw [hc₂_f, mul_one] at h0
        have hc₁_f : c₁ f = 1 := by revert h0; generalize c₁ f = x; revert x; decide
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf_K, decide_eq_true hc₁_f⟩)
      exact ⟨Or.inr (Or.inl hSub), fun hss => absurd hSub hss.2⟩
    · 
      have hSub : D₁.toFinset ⊆ D₂.toFinset := by
        have hP := hPolyZero (fun x y => x * (1 + y)) (by decide)
          (by rw [h12]; decide) (by rw [h21]; decide)
        intro f hf
        have hf_D₁ : f ∈ D₁ := List.mem_toFinset.mp hf
        have hf_K : f ∈ K := (List.mem_filter.mp hf_D₁).1
        have hc₁_f : c₁ f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D₁).2
        have h0 := hP f hf_K
        rw [hc₁_f, one_mul] at h0
        have hc₂_f : c₂ f = 1 := by revert h0; generalize c₂ f = y; revert y; decide
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf_K, decide_eq_true hc₂_f⟩)
      refine ⟨Or.inl hSub, fun _ v hv₂ f hf hvf hf_D₁ => ?_⟩
      have hc₁_f : c₁ f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D₁).2
      have hc₁_0 := hβ₂₁ v hv₂ f hf hvf
      rw [h21, hc₁_f] at hc₁_0
      exact one_ne_zero hc₁_0
    · 
      exfalso
      have hP := hPolyZero (fun x y => x + y + x * y) (by decide)
        (by rw [h12]; decide) (by rw [h21]; decide)
      obtain ⟨f₁, hf₁_D₁, _⟩ := hD₁_ne
      have hf₁_K : f₁ ∈ K := (List.mem_filter.mp hf₁_D₁).1
      have hc₁_1 : c₁ f₁ = 1 := of_decide_eq_true (List.mem_filter.mp hf₁_D₁).2
      have h0 := hP f₁ hf₁_K
      rw [hc₁_1] at h0
      revert h0; generalize c₂ f₁ = y; revert y; decide

  
  
  
  have hS2 : ∀ (N : ℕ) (K : List (Finset (Fin N))) (cyc_outer : List (Fin N))
      (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      IsCombDisk2 N K →
      IsBdryCycleWalk2 N K cyc_outer →
      Surf2DiskF2BoundingAndLinkConst N K →
      E_c.Nonempty →
      E_c ⊆ surf2Edges N K →
      (∀ u ∈ V_c, ∀ v ∈ V_c, Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      (∀ v ∈ V_c, v ∉ cyc_outer) →
      ∃ c : Finset (Fin N) → ZMod 2,
        (∀ e ∈ surf2Edges N K,
          (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) = if e ∈ E_c then 1 else 0) ∧
        (∀ f ∈ K, (∃ v ∈ cyc_outer, v ∈ f) → c f = 0) ∧
        (let D := K.filter (fun f => decide (c f = 1))
         IsCombDisk2 N D ∧ surf2BdryEdges N D = E_c) := by
    intro N K cyc_outer E_c V_c hDiskK hWalkK hHomK hEc_ne hEc_sub hEc_conn hEc_deg2 hVc_no_out
    
    let z_c : Finset (Fin N) → ZMod 2 := fun e => if e ∈ E_c then 1 else 0
    have hz_cycle : ∀ v ∈ surf2Verts N K,
        (∑ e ∈ surf2Edges N K, if v ∈ e then z_c e else 0) = 0 := by
      intro v _
      have hCongr : ∀ e ∈ surf2Edges N K,
          (if v ∈ e then z_c e else (0 : ZMod 2)) = if e ∈ E_c ∧ v ∈ e then 1 else 0 := by
        intro e _
        dsimp only [z_c]
        by_cases hve : v ∈ e <;> by_cases hec : e ∈ E_c <;> simp [hve, hec]
      rw [Finset.sum_congr rfl hCongr, ← Finset.sum_filter]
      have hFiltEq : (surf2Edges N K).filter (fun e => e ∈ E_c ∧ v ∈ e) =
          E_c.filter (fun e => v ∈ e) := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hEc_sub h.1, h⟩⟩
      rw [hFiltEq, Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases hv_Vc : v ∈ V_c
      · rw [hEc_deg2 v hv_Vc]
        exact hZ2_two
      · have hEmp : E_c.filter (fun e => v ∈ e) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hec hve
          exact hv_Vc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hec, hve⟩)
        rw [hEmp, Finset.card_empty, Nat.cast_zero]
    obtain ⟨c_raw, hc_raw⟩ := hHomK.1 z_c hz_cycle
    let c : Finset (Fin N) → ZMod 2 := fun f => if f ∈ K.toFinset then c_raw f else 0
    have hc_bdry : ∀ e ∈ surf2Edges N K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) = if e ∈ E_c then 1 else 0 := by
      intro e he
      have hEq : (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) =
          ∑ f ∈ K.toFinset, if e ⊆ f then c_raw f else 0 := by
        refine Finset.sum_congr rfl fun f hf => ?_
        simp only [c, hf, ↓reduceIte]
      rw [hEq, ← hc_raw e he]
    let D : List (Finset (Fin N)) := K.filter (fun f => decide (c f = 1))

    
    have hBdryK_not_Ec : ∀ e ∈ surf2BdryEdges N K, e ∉ E_c := by
      intro e he_bdry he_c
      have he_card : e.card = 2 := (Finset.mem_filter.mp (hEc_sub he_c)).2.1
      obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hv_cyc : v ∈ cyc_outer := (hWalkK.2.2.1 v).mpr ⟨e, he_bdry, hv_e⟩
      have hv_Vc : v ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_c, hv_e⟩
      exact hVc_no_out v hv_Vc hv_cyc

    have hc_out_zero : ∀ f ∈ K, (∃ v ∈ cyc_outer, v ∈ f) → c f = 0 := by
      rintro f hf ⟨v, hv_cyc, hv_f⟩
      obtain ⟨e_b, he_b, hv_eb⟩ := (hWalkK.2.2.1 v).mp hv_cyc
      rcases Finset.mem_filter.mp he_b with ⟨he_b_edge, he_b_len1⟩
      have hCard1 : (K.toFinset.filter (fun g => e_b ⊆ g)).card = 1 := by
        rw [← hFilterLen K hDiskK.2.1 (fun g => e_b ⊆ g)]
        exact he_b_len1
      obtain ⟨f_b, hfb_sing⟩ := Finset.card_eq_one.mp hCard1
      have hfb_in : f_b ∈ K.toFinset.filter (fun g => e_b ⊆ g) := by rw [hfb_sing]; simp
      rcases Finset.mem_filter.mp hfb_in with ⟨hfb_K_fin, heb_sub⟩
      have hfb_K : f_b ∈ K := List.mem_toFinset.mp hfb_K_fin
      have hc_fb : c f_b = 0 := by
        have h0 := hc_bdry e_b he_b_edge
        simp only [hBdryK_not_Ec e_b he_b, ↓reduceIte] at h0
        rw [← Finset.sum_filter, hfb_sing, Finset.sum_singleton] at h0
        exact h0
      have hv_surf : v ∈ surf2Verts N K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hv_f⟩
      have hStar0 : ∀ e ∈ surf2Edges N K, e ∉ surf2BdryEdges N K → v ∈ e →
          (∑ g ∈ K.toFinset, if e ⊆ g then c g else 0) = 0 := by
        intro e he _ hve
        rw [hc_bdry e he]
        have hne : e ∉ E_c := fun hec =>
          hVc_no_out v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hec, hve⟩) hv_cyc
        simp [hne]
      exact (hHomK.2 c v hv_surf hStar0 f hf f_b hfb_K hv_f (heb_sub hv_eb)).trans hc_fb

    have hVertD_int : ∀ v ∈ surf2Verts N D, ¬ ∃ e ∈ surf2BdryEdges N K, v ∈ e := by
      rintro v hv_VD ⟨e_b, he_b, hv_eb⟩
      rcases (Finset.mem_filter.mp hv_VD).2 with ⟨f, hf_D, hv_f⟩
      have hf_K : f ∈ K := (List.mem_filter.mp hf_D).1
      have hc_1 : c f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D).2
      have hv_cyc : v ∈ cyc_outer := (hWalkK.2.2.1 v).mpr ⟨e_b, he_b, hv_eb⟩
      have hc_0 := hc_out_zero f hf_K ⟨v, hv_cyc, hv_f⟩
      rw [hc_1] at hc_0
      exact one_ne_zero hc_0

    have hNodup_D : D.Nodup := hDiskK.2.1.filter _
    have hSub_D : ∀ f ∈ D, f ∈ K := fun _ hf => (List.mem_filter.mp hf).1
    have hCard3_D : ∀ f ∈ D, f.card = 3 := fun f hf => hDiskK.2.2.1 f (hSub_D f hf)

    
    have hEdgeD_sub : surf2Edges N D ⊆ surf2Edges N K := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hcard, f, hf_D, he_f⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, f, hSub_D f hf_D, he_f⟩

    have hIntEdgeSpec : ∀ e ∈ surf2Edges N K, e ∉ surf2BdryEdges N K →
        (e ∈ E_c → e ∈ surf2Edges N D ∧ (D.filter (fun f => decide (e ⊆ f))).length = 1) ∧
        (e ∉ E_c → e ∈ surf2Edges N D → (D.filter (fun f => decide (e ⊆ f))).length = 2) := by
      intro e he_K he_nbK
      let S_K := K.toFinset.filter (fun f => e ⊆ f)
      have hCardSK : S_K.card = 2 := by
        have hL : (K.filter (fun f => decide (e ⊆ f))).length = S_K.card :=
          hFilterLen K hDiskK.2.1 (fun f => e ⊆ f)
        rcases hDiskK.2.2.2.1 e he_K with h1 | h2
        · exfalso; exact he_nbK (Finset.mem_filter.mpr ⟨he_K, h1⟩)
        · omega
      obtain ⟨f₁, f₂, hf12, hSK_eq⟩ := Finset.card_eq_two.mp hCardSK
      have hf₁_S : f₁ ∈ S_K := by rw [hSK_eq]; simp
      have hf₂_S : f₂ ∈ S_K := by rw [hSK_eq]; simp
      rcases Finset.mem_filter.mp hf₁_S with ⟨hf₁_Kf, he_f₁⟩
      rcases Finset.mem_filter.mp hf₂_S with ⟨hf₂_Kf, he_f₂⟩
      have hf₁_K : f₁ ∈ K := List.mem_toFinset.mp hf₁_Kf
      have hf₂_K : f₂ ∈ K := List.mem_toFinset.mp hf₂_Kf
      have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_K).2.1
      have hSum := hc_bdry e he_K
      rw [← Finset.sum_filter] at hSum
      change (∑ f ∈ S_K, c f) = _ at hSum
      rw [hSK_eq, Finset.sum_pair hf12] at hSum
      have hDFiltEq : D.toFinset.filter (fun f => e ⊆ f) =
          ({f₁, f₂} : Finset (Finset (Fin N))).filter (fun f => c f = 1) := by
        rw [← hSK_eq]
        ext f
        dsimp only [D, S_K]
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        tauto
      have hDLen : (D.filter (fun f => decide (e ⊆ f))).length =
          (({f₁, f₂} : Finset (Finset (Fin N))).filter (fun f => c f = 1)).card := by
        rw [hFilterLen D hNodup_D (fun f => e ⊆ f), hDFiltEq]
      refine ⟨?_, ?_⟩
      · intro he_c
        simp only [he_c, ↓reduceIte] at hSum
        have h01 : (c f₁ = 1 ∧ c f₂ = 0) ∨ (c f₁ = 0 ∧ c f₂ = 1) := by
          revert hSum; generalize c f₁ = x; generalize c f₂ = y; revert x y; decide
        rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hf₁_D : f₁ ∈ D := List.mem_filter.mpr ⟨hf₁_K, decide_eq_true h1⟩
          have hFilt1 : ({f₁, f₂} : Finset (Finset (Fin N))).filter (fun f => c f = 1) = {f₁} := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hcg⟩
              · rfl
              · rw [h2] at hcg; exact absurd hcg zero_ne_one
            · rintro rfl; exact ⟨Or.inl rfl, h1⟩
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, f₁, hf₁_D, he_f₁⟩,
            by rw [hDLen, hFilt1, Finset.card_singleton]⟩
        · have hf₂_D : f₂ ∈ D := List.mem_filter.mpr ⟨hf₂_K, decide_eq_true h2⟩
          have hFilt2 : ({f₁, f₂} : Finset (Finset (Fin N))).filter (fun f => c f = 1) = {f₂} := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hcg⟩
              · rw [h1] at hcg; exact absurd hcg zero_ne_one
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, h2⟩
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, f₂, hf₂_D, he_f₂⟩,
            by rw [hDLen, hFilt2, Finset.card_singleton]⟩
      · intro he_nc he_D
        simp only [he_nc, ↓reduceIte] at hSum
        have hc12 : c f₁ = c f₂ := hZ2_eq _ _ hSum
        rcases (Finset.mem_filter.mp he_D).2 with ⟨_, g, hg_D, he_g⟩
        have hg_S : g ∈ S_K := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hSub_D g hg_D), he_g⟩
        rw [hSK_eq] at hg_S
        have hcg1 : c g = 1 := of_decide_eq_true (List.mem_filter.mp hg_D).2
        have hBoth1 : c f₁ = 1 ∧ c f₂ = 1 := by
          rcases Finset.mem_insert.mp hg_S with rfl | hg2
          · exact ⟨hcg1, hc12.symm.trans hcg1⟩
          · rw [Finset.mem_singleton.mp hg2] at hcg1
            exact ⟨hc12.trans hcg1, hcg1⟩
        have hFiltBoth : ({f₁, f₂} : Finset (Finset (Fin N))).filter (fun f => c f = 1) = {f₁, f₂} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun hh => hh.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hBoth1.1⟩
            · exact ⟨Or.inr rfl, hBoth1.2⟩
        rw [hDLen, hFiltBoth, Finset.card_pair hf12]

    have hEdgeD_not_bdryK : ∀ e ∈ surf2Edges N D, e ∉ surf2BdryEdges N K := by
      intro e he_D he_bK
      rcases (Finset.mem_filter.mp he_D).2 with ⟨hcard, f, hf_D, he_f⟩
      obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hv_VD : v ∈ surf2Verts N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_D, he_f hv_e⟩
      exact hVertD_int v hv_VD ⟨e, he_bK, hv_e⟩

    have hEdgeMult_D : ∀ e ∈ surf2Edges N D,
        (D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (D.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he_D
      have hSpec := hIntEdgeSpec e (hEdgeD_sub he_D) (hEdgeD_not_bdryK e he_D)
      by_cases he_c : e ∈ E_c
      · exact Or.inl (hSpec.1 he_c).2
      · exact Or.inr (hSpec.2 he_c he_D)

    have hBdryD_eq : surf2BdryEdges N D = E_c := by
      ext e
      constructor
      · intro he_bD
        rcases Finset.mem_filter.mp he_bD with ⟨he_D, hlen1⟩
        by_contra he_nc
        have hlen2 := (hIntEdgeSpec e (hEdgeD_sub he_D) (hEdgeD_not_bdryK e he_D)).2 he_nc he_D
        omega
      · intro he_c
        have he_nbK : e ∉ surf2BdryEdges N K := fun hb => hBdryK_not_Ec e hb he_c
        rcases (hIntEdgeSpec e (hEc_sub he_c) he_nbK).1 he_c with ⟨he_D, hlen1⟩
        exact Finset.mem_filter.mpr ⟨he_D, hlen1⟩

    have hD_ne_nil : D ≠ [] := by
      obtain ⟨e₀, he₀_c⟩ := id hEc_ne
      have he₀_bD : e₀ ∈ surf2BdryEdges N D := hBdryD_eq.symm ▸ he₀_c
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bD).1).2 with ⟨_, f₀, hf₀_D, _⟩
      exact List.ne_nil_of_mem hf₀_D

    
    have hLkLenGen : ∀ (L : List (Finset (Fin N))) (v u : Fin N), u ≠ v →
        (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (L.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro L v u huv
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        exact Finset.insert_subset_iff.mpr
          ⟨h.2, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp h.1).1⟩
      · intro hsub
        exact ⟨by simp [hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv],
          hsub (Finset.mem_insert_self v {u})⟩

    have hLkNodupGen : ∀ (L : List (Finset (Fin N))) (v : Fin N), L.Nodup →
        ((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).Nodup := by
      intro L v hLNodup
      refine List.Nodup.map_on ?_ (hLNodup.filter _)
      intro f₁ hf₁ f₂ hf₂ hEq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [hv₁, hv₂]
      · have hiff : x ∈ f₁ \ {v} ↔ x ∈ f₂ \ {v} := by rw [hEq]
        simpa [hxv] using hiff

    have hVertLink_D : ∀ v ∈ surf2Verts N D,
        let lkEdges := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_VD
      let lkEdges_D := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_D := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges_D, u ∈ s)
      let lkEdges_K := (K.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_K := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges_K, u ∈ s)
      rcases (Finset.mem_filter.mp hv_VD).2 with ⟨f_v, hf_vD, hv_fv⟩
      have hv_VK : v ∈ surf2Verts N K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_v, hSub_D f_v hf_vD, hv_fv⟩
      have hv_nbK := hVertD_int v hv_VD
      have hLkConn_K : IsSimpleGraphConn lkVerts_K lkEdges_K :=
        (hDiskK.2.2.2.2.1 v hv_VK).1
      have hLkDeg2_K : ∀ u ∈ lkVerts_K,
          (lkEdges_K.filter (fun s => decide (u ∈ s))).length = 2 :=
        (hDiskK.2.2.2.2.1 v hv_VK).2.2 hv_nbK
      have hNodup_lkD : lkEdges_D.Nodup := hLkNodupGen D v hNodup_D
      have hNodup_lkK : lkEdges_K.Nodup := hLkNodupGen K v hDiskK.2.1

      have hDeg12_D : ∀ u ∈ lkVerts_D,
          (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_D, hvf_dec⟩
        have hv_f : v ∈ f := of_decide_eq_true hvf_dec
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_s).1
        have huv : u ≠ v := by simpa using (Finset.mem_sdiff.mp hu_s).2
        have he_D : ({v, u} : Finset (Fin N)) ∈ surf2Edges N D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_D,
            Finset.insert_subset_iff.mpr ⟨hv_f, Finset.singleton_subset_iff.mpr hu_f⟩⟩
        rw [hLkLenGen D v u huv]
        exact hEdgeMult_D {v, u} he_D

      let S₁ := lkVerts_D.filter (fun u =>
        (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 1)
      have hMemS₁_iff : ∀ u : Fin N, u ∈ S₁ ↔ ({v, u} : Finset (Fin N)) ∈ E_c := by
        intro u
        rw [← hBdryD_eq]
        constructor
        · intro hu_S₁
          rcases Finset.mem_filter.mp hu_S₁ with ⟨hu_lk, hlen1⟩
          rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs, hu_s⟩
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          rcases List.mem_filter.mp hf_filt with ⟨hf_D, hvf_dec⟩
          have hv_f : v ∈ f := of_decide_eq_true hvf_dec
          have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_s).1
          have huv : u ≠ v := by simpa using (Finset.mem_sdiff.mp hu_s).2
          have he_D : ({v, u} : Finset (Fin N)) ∈ surf2Edges N D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_D,
              Finset.insert_subset_iff.mpr ⟨hv_f, Finset.singleton_subset_iff.mpr hu_f⟩⟩
          rw [hLkLenGen D v u huv] at hlen1
          exact Finset.mem_filter.mpr ⟨he_D, hlen1⟩
        · intro hvu_bD
          rcases Finset.mem_filter.mp hvu_bD with ⟨hvu_D, hlen1⟩
          rcases (Finset.mem_filter.mp hvu_D).2 with ⟨hcard2, f, hf_D, hsub⟩
          have huv : u ≠ v := by intro hEq; subst hEq; simp at hcard2
          have hv_f : v ∈ f := hsub (Finset.mem_insert_self v {u})
          have hu_f : u ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          have hu_lk : u ∈ lkVerts_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
              List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_D, decide_eq_true hv_f⟩, rfl⟩,
              by simp [hu_f, huv]⟩
          refine Finset.mem_filter.mpr ⟨hu_lk, ?_⟩
          rw [hLkLenGen D v u huv]
          exact hlen1

      by_cases hv_bD : ∃ e ∈ surf2BdryEdges N D, v ∈ e
      · 
        have hv_Vc : v ∈ V_c := by
          rcases hv_bD with ⟨e, he_bD, hv_e⟩
          rw [hBdryD_eq] at he_bD
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_bD, hv_e⟩
        have hS₁_card : S₁.card = 2 := by
          have hInj : Set.InjOn (fun u : Fin N => ({v, u} : Finset (Fin N))) S₁ := by
            intro u₁ hu₁ u₂ _ hEq
            dsimp only at hEq
            have he₁ := (hMemS₁_iff u₁).mp hu₁
            have hcard2 : ({v, u₁} : Finset (Fin N)).card = 2 :=
              (Finset.mem_filter.mp (hEc_sub he₁)).2.1
            have hu₁_ne : u₁ ≠ v := by intro h; subst h; simp at hcard2
            have hu₁_in : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by
              rw [← hEq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
            rcases Finset.mem_insert.mp hu₁_in with hA | hB
            · exact absurd hA hu₁_ne
            · exact Finset.mem_singleton.mp hB
          have hImgEq : S₁.image (fun u : Fin N => ({v, u} : Finset (Fin N))) =
              E_c.filter (fun e => v ∈ e) := by
            ext e
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨u, hu_S₁, rfl⟩
              exact ⟨(hMemS₁_iff u).mp hu_S₁, Finset.mem_insert_self v {u}⟩
            · rintro ⟨he_c, hv_e⟩
              have he_card2 : e.card = 2 := (Finset.mem_filter.mp (hEc_sub he_c)).2.1
              have her_card1 : (e.erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hv_e, he_card2]
              obtain ⟨u, hu_er⟩ := Finset.card_eq_one.mp her_card1
              have he_pair : ({v, u} : Finset (Fin N)) = e := by
                rw [← hu_er, Finset.insert_erase hv_e]
              exact ⟨u, (hMemS₁_iff u).mpr (he_pair.symm ▸ he_c), he_pair⟩
          rw [← Finset.card_image_of_injOn hInj, hImgEq, hEc_deg2 v hv_Vc]

        have hLkConn_D : IsSimpleGraphConn lkVerts_D lkEdges_D := by
          have hNe : lkVerts_D.Nonempty := by
            have hpos : 0 < (f_v.erase v).card := by
              rw [Finset.card_erase_of_mem hv_fv, hCard3_D f_v hf_vD]; omega
            obtain ⟨u₀, hu₀_er⟩ := Finset.card_pos.mp hpos
            rcases Finset.mem_erase.mp hu₀_er with ⟨hu₀_ne, hu₀_f⟩
            exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_v \ {v},
              List.mem_map.mpr ⟨f_v, List.mem_filter.mpr ⟨hf_vD, decide_eq_true hv_fv⟩, rfl⟩,
              by simp [hu₀_f, hu₀_ne]⟩⟩
          refine ⟨hNe, fun w₁ hw₁ w₂ hw₂ => ?_⟩
          let AdjLkD : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkEdges_D, a ∈ s ∧ b ∈ s
          have hSymAdj : ∀ a b, AdjLkD a b → AdjLkD b a :=
            fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
          let C_lk : Fin N → Finset (Fin N) := fun w =>
            @Finset.filter (Fin N) (fun x => Relation.ReflTransGen AdjLkD w x)
              (Classical.decPred _) lkVerts_D
          have hClopen_s : ∀ (w : Fin N) {s : Finset (Fin N)}, s ∈ lkEdges_D →
              ∀ {x y : Fin N}, x ∈ C_lk w → x ∈ s → y ∈ s → y ∈ C_lk w := by
            intro w s hs x y hx_C hx_s hy_s
            have hy_lk : y ∈ lkVerts_D :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hy_s⟩
            have hPath : Relation.ReflTransGen AdjLkD w y :=
              ((hMemClassFilt _ _ _).mp hx_C).2.tail ⟨s, hs, hx_s, hy_s⟩
            exact (hMemClassFilt _ _ _).mpr ⟨hy_lk, hPath⟩
          have hEvenS₁ : ∀ w ∈ lkVerts_D, 2 ∣ ((C_lk w).filter (fun x => x ∈ S₁)).card := by
            intro w _
            let degD : Fin N → ℕ := fun x =>
              (lkEdges_D.filter (fun s => decide (x ∈ s))).length
            have hDegSum : (∑ x ∈ C_lk w, degD x) =
                ∑ s ∈ lkEdges_D.toFinset, ((C_lk w).filter (fun x => x ∈ s)).card := by
              have hEach : ∀ x : Fin N,
                  degD x = ∑ s ∈ lkEdges_D.toFinset, if x ∈ s then 1 else 0 := by
                intro x
                dsimp only [degD]
                rw [hFilterLen lkEdges_D hNodup_lkD (fun s => x ∈ s),
                  ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              simp_rw [hEach]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hDvdSum : 2 ∣ ∑ x ∈ C_lk w, degD x := by
              rw [hDegSum]
              refine Finset.dvd_sum fun s hs_fin => ?_
              have hs_lk : s ∈ lkEdges_D := List.mem_toFinset.mp hs_fin
              rcases List.mem_map.mp hs_lk with ⟨f, hf_filt, rfl⟩
              rcases List.mem_filter.mp hf_filt with ⟨hf_D, hvf_dec⟩
              have hs_card2 : (f \ {v}).card = 2 := by
                rw [← Finset.erase_eq, Finset.card_erase_of_mem (of_decide_eq_true hvf_dec),
                  hCard3_D f hf_D]
              by_cases hex : ∃ x ∈ C_lk w, x ∈ f \ {v}
              · rcases hex with ⟨x₀, hx₀_C, hx₀_s⟩
                have hEqS : (C_lk w).filter (fun x => x ∈ f \ {v}) = f \ {v} := by
                  ext y
                  simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun hy_s => ⟨hClopen_s w hs_lk hx₀_C hx₀_s hy_s, hy_s⟩⟩
                rw [hEqS, hs_card2]
              · have hEmpS : (C_lk w).filter (fun x => x ∈ f \ {v}) = ∅ := by
                  ext y
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hy_C hy_s
                  exact hex ⟨y, hy_C, hy_s⟩
                rw [hEmpS, Finset.card_empty]
                exact dvd_zero 2
            have hPtwise2 : ∀ x ∈ C_lk w, degD x + (if x ∈ S₁ then 1 else 0) = 2 := by
              intro x hx_C
              have hx_lk : x ∈ lkVerts_D := ((hMemClassFilt _ _ _).mp hx_C).1
              by_cases hx1 : x ∈ S₁
              · have hd1 : degD x = 1 := (Finset.mem_filter.mp hx1).2
                simp [hx1, hd1]
              · rcases hDeg12_D x hx_lk with hd1 | hd2
                · exact absurd (Finset.mem_filter.mpr ⟨hx_lk, hd1⟩) hx1
                · dsimp only [degD]
                  simp [hx1, hd2]
            have hAddEq : (∑ x ∈ C_lk w, degD x) + ((C_lk w).filter (fun x => x ∈ S₁)).card =
                (C_lk w).card * 2 := by
              have hCardF : ((C_lk w).filter (fun x => x ∈ S₁)).card =
                  ∑ x ∈ C_lk w, if x ∈ S₁ then 1 else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              rw [hCardF, ← Finset.sum_add_distrib, Finset.sum_congr rfl hPtwise2,
                Finset.sum_const, smul_eq_mul]
            obtain ⟨m, hm⟩ := hDvdSum
            exact ⟨(C_lk w).card - m, by omega⟩

          by_contra hNotConn
          have hDisjC : Disjoint (C_lk w₁) (C_lk w₂) := by
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            have hp₁ := ((hMemClassFilt _ _ _).mp hz₁).2
            have hp₂ := ((hMemClassFilt _ _ _).mp hz₂).2
            exact hNotConn (hp₁.trans (hSymRTG hSymAdj hp₂))
          let I₁ := (C_lk w₁).filter (fun x => x ∈ S₁)
          let I₂ := (C_lk w₂).filter (fun x => x ∈ S₁)
          have hDisjI : Disjoint I₁ I₂ := by
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            exact Finset.disjoint_left.mp hDisjC
              (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1
          have hSubI : I₁ ∪ I₂ ⊆ S₁ := by
            intro z hz
            rcases Finset.mem_union.mp hz with hz₁ | hz₂
            · exact (Finset.mem_filter.mp hz₁).2
            · exact (Finset.mem_filter.mp hz₂).2
          have hSumLe2 : I₁.card + I₂.card ≤ 2 := by
            rw [← Finset.card_union_of_disjoint hDisjI]
            exact (Finset.card_le_card hSubI).trans (le_of_eq hS₁_card)
          obtain ⟨k₁, hk₁⟩ := hEvenS₁ w₁ hw₁
          obtain ⟨k₂, hk₂⟩ := hEvenS₁ w₂ hw₂
          change I₁.card = 2 * k₁ at hk₁
          change I₂.card = 2 * k₂ at hk₂
          have hZeroOne : ∃ w₀ ∈ lkVerts_D, ((C_lk w₀).filter (fun x => x ∈ S₁)).card = 0 := by
            by_cases h0 : k₁ = 0
            · exact ⟨w₁, hw₁, by change I₁.card = 0; omega⟩
            · exact ⟨w₂, hw₂, by change I₂.card = 0; omega⟩
          obtain ⟨w₀, hw₀, hCard0⟩ := hZeroOne
          have hSubLK : lkEdges_D.toFinset ⊆ lkEdges_K.toFinset := by
            intro s hs
            rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨f, hf_filt, rfl⟩
            rcases List.mem_filter.mp hf_filt with ⟨hf_D, hvf⟩
            exact List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hSub_D f hf_D, hvf⟩, rfl⟩)
          have hSubVerts : lkVerts_D ⊆ lkVerts_K := by
            intro u hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s,
              List.mem_toFinset.mp (hSubLK (List.mem_toFinset.mpr hs)), hu_s⟩
          have hStepK : ∀ {x y : Fin N} {s : Finset (Fin N)},
              x ∈ C_lk w₀ → s ∈ lkEdges_K → x ∈ s → y ∈ s → y ∈ C_lk w₀ := by
            intro x y s hx_C hs_K hx_s hy_s
            have hx_lkD : x ∈ lkVerts_D := ((hMemClassFilt _ _ _).mp hx_C).1
            have hx_nS₁ : x ∉ S₁ := by
              intro hx1
              have hpos : 0 < ((C_lk w₀).filter (fun z => z ∈ S₁)).card :=
                Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_C, hx1⟩⟩
              omega
            have hdegD2 : (lkEdges_D.filter (fun t => decide (x ∈ t))).length = 2 := by
              rcases hDeg12_D x hx_lkD with h1 | h2
              · exact absurd (Finset.mem_filter.mpr ⟨hx_lkD, h1⟩) hx_nS₁
              · exact h2
            have hdegK2 : (lkEdges_K.filter (fun t => decide (x ∈ t))).length = 2 :=
              hLkDeg2_K x (hSubVerts hx_lkD)
            have hCardFD : (lkEdges_D.toFinset.filter (fun t => x ∈ t)).card = 2 := by
              rw [← hFilterLen lkEdges_D hNodup_lkD (fun t => x ∈ t)]
              exact hdegD2
            have hCardFK : (lkEdges_K.toFinset.filter (fun t => x ∈ t)).card = 2 := by
              rw [← hFilterLen lkEdges_K hNodup_lkK (fun t => x ∈ t)]
              exact hdegK2
            have hSubF : lkEdges_D.toFinset.filter (fun t => x ∈ t) ⊆
                lkEdges_K.toFinset.filter (fun t => x ∈ t) :=
              fun t ht => Finset.mem_filter.mpr
                ⟨hSubLK (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
            have hEqF := Finset.eq_of_subset_of_card_le hSubF (by omega)
            have hs_in_K : s ∈ lkEdges_K.toFinset.filter (fun t => x ∈ t) :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_K, hx_s⟩
            rw [← hEqF] at hs_in_K
            have hs_D : s ∈ lkEdges_D := List.mem_toFinset.mp (Finset.mem_filter.mp hs_in_K).1
            exact hClopen_s w₀ hs_D hx_C hx_s hy_s
          have hWalkK_in_C : ∀ {a b : Fin N},
              Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_K, x ∈ s ∧ y ∈ s) a b →
              a ∈ C_lk w₀ → b ∈ C_lk w₀ := by
            intro a b hab
            induction hab with
            | refl => exact id
            | tail _ hstep ih =>
              intro ha
              rcases hstep with ⟨s, hs_K, hm_s, hb_s⟩
              exact hStepK (ih ha) hs_K hm_s hb_s
          have hw₀_C : w₀ ∈ C_lk w₀ := (hMemClassFilt _ _ _).mpr ⟨hw₀, .refl⟩
          obtain ⟨u₁, hu₁_S₁⟩ := Finset.card_pos.mp (by rw [hS₁_card]; omega : 0 < S₁.card)
          have hu₁_lkD : u₁ ∈ lkVerts_D := (Finset.mem_filter.mp hu₁_S₁).1
          have hu₁_C : u₁ ∈ C_lk w₀ :=
            hWalkK_in_C (hLkConn_K.2 w₀ (hSubVerts hw₀) u₁ (hSubVerts hu₁_lkD)) hw₀_C
          have hpos : 0 < ((C_lk w₀).filter (fun x => x ∈ S₁)).card :=
            Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨hu₁_C, hu₁_S₁⟩⟩
          omega

        exact ⟨hLkConn_D, ⟨fun _ => ⟨hS₁_card, hDeg12_D⟩, fun hn => absurd hv_bD hn⟩⟩
      · 
        have hStarC1 : ∀ f ∈ K, v ∈ f → c f = 1 := by
          intro f hf hvf
          have hZeroStar : ∀ e ∈ surf2Edges N K, e ∉ surf2BdryEdges N K → v ∈ e →
              (∑ g ∈ K.toFinset, if e ⊆ g then c g else 0) = 0 := by
            intro e he _ hve
            rw [hc_bdry e he]
            have hne : e ∉ E_c := fun hec =>
              hv_bD ⟨e, hBdryD_eq.symm ▸ hec, hve⟩
            simp [hne]
          have hEq := hHomK.2 c v hv_VK hZeroStar f hf f_v (hSub_D f_v hf_vD) hvf hv_fv
          exact hEq.trans (of_decide_eq_true (List.mem_filter.mp hf_vD).2)
        have hFiltStarEq : D.filter (fun f => decide (v ∈ f)) =
            K.filter (fun f => decide (v ∈ f)) := by
          dsimp only [D]
          rw [List.filter_filter]
          refine List.filter_congr fun f hf => ?_
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h => h.1, fun hvf => ⟨hvf, hStarC1 f hf hvf⟩⟩
        have hEdgesEq : lkEdges_D = lkEdges_K := by
          dsimp only [lkEdges_D, lkEdges_K]
          rw [hFiltStarEq]
        have hVertsEq : lkVerts_D = lkVerts_K := by
          dsimp only [lkVerts_D, lkVerts_K]
          rw [hEdgesEq]
        refine ⟨?_, ⟨fun hb => absurd hb hv_bD, fun _ => ?_⟩⟩
        · change IsSimpleGraphConn lkVerts_D lkEdges_D
          rw [hVertsEq, hEdgesEq]
          exact hLkConn_K
        · change ∀ u ∈ lkVerts_D, (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 2
          rw [hVertsEq, hEdgesEq]
          exact hLkDeg2_K

    
    let DualAdj : Finset (Fin N) → Finset (Fin N) → Prop :=
      fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2
    have hStarDual : ∀ v ∈ surf2Verts N D, ∀ f₁ ∈ D, ∀ f₂ ∈ D, v ∈ f₁ → v ∈ f₂ →
        Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro v hv_VD
      let lkEdges_D := (D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_D := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges_D, u ∈ s)
      have hLkConn : IsSimpleGraphConn lkVerts_D lkEdges_D := (hVertLink_D v hv_VD).1
      have hSharePair : ∀ (x : Fin N), x ≠ v →
          ∀ h₁ ∈ D, v ∈ h₁ → x ∈ h₁ →
          ∀ h₂ ∈ D, v ∈ h₂ → x ∈ h₂ →
          Relation.ReflTransGen DualAdj h₁ h₂ := by
        intro x hxv h₁ hh₁ hv₁ hx₁ h₂ hh₂ hv₂ hx₂
        by_cases h12 : h₁ = h₂
        · subst h12; exact .refl
        · refine Relation.ReflTransGen.single ⟨hh₁, hh₂, ?_⟩
          have hPairSub : ({v, x} : Finset (Fin N)) ⊆ h₁ ∩ h₂ :=
            Finset.insert_subset_iff.mpr
              ⟨Finset.mem_inter.mpr ⟨hv₁, hv₂⟩,
               Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)⟩
          have hGe2 : 2 ≤ (h₁ ∩ h₂).card := by
            have := Finset.card_le_card hPairSub
            rw [Finset.card_pair hxv.symm] at this
            exact this
          have hLe3 : (h₁ ∩ h₂).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (hCard3_D h₁ hh₁))
          by_contra hne2
          have heq3 : (h₁ ∩ h₂).card = 3 := by omega
          have hEq1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hCard3_D h₁ hh₁, heq3])
          have hEq2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hCard3_D h₂ hh₂, heq3])
          exact h12 (hEq1.symm.trans hEq2)
      have hWalkLk : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_D, x ∈ s ∧ y ∈ s) a b →
          ∀ h_a ∈ D, v ∈ h_a → a ∈ h_a \ {v} →
          ∀ h_b ∈ D, v ∈ h_b → b ∈ h_b \ {v} →
          Relation.ReflTransGen DualAdj h_a h_b := by
        intro a b hab
        induction hab with
        | refl =>
          intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
          exact hSharePair a (by simpa using (Finset.mem_sdiff.mp ha_s).2)
            h_a hh_a hv_a (Finset.mem_sdiff.mp ha_s).1
            h_b hh_b hv_b (Finset.mem_sdiff.mp hb_s).1
        | @tail m b _ hstep ih =>
          intro h_a hh_a hv_a ha_s h_b hh_b hv_b hb_s
          rcases hstep with ⟨s, hs, hm_s, hb_s'⟩
          rcases List.mem_map.mp hs with ⟨g, hg_filt, rfl⟩
          rcases List.mem_filter.mp hg_filt with ⟨hg_D, hvg_dec⟩
          have hv_g : v ∈ g := of_decide_eq_true hvg_dec
          exact (ih h_a hh_a hv_a ha_s g hg_D hv_g hm_s).trans
            (hSharePair b (by simpa using (Finset.mem_sdiff.mp hb_s').2)
              g hg_D hv_g (Finset.mem_sdiff.mp hb_s').1
              h_b hh_b hv_b (Finset.mem_sdiff.mp hb_s).1)
      intro f₁ hf₁ f₂ hf₂ hv₁ hv₂
      obtain ⟨u₁, hu₁_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hv₁, hCard3_D f₁ hf₁]; omega : 0 < (f₁.erase v).card)
      obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hv₂, hCard3_D f₂ hf₂]; omega : 0 < (f₂.erase v).card)
      have hu₁_s : u₁ ∈ f₁ \ {v} := by rwa [← Finset.erase_eq]
      have hu₂_s : u₂ ∈ f₂ \ {v} := by rwa [← Finset.erase_eq]
      have hu₁_lk : u₁ ∈ lkVerts_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v},
          List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hv₁⟩, rfl⟩, hu₁_s⟩
      have hu₂_lk : u₂ ∈ lkVerts_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {v},
          List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hv₂⟩, rfl⟩, hu₂_s⟩
      exact hWalkLk (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) f₁ hf₁ hv₁ hu₁_s f₂ hf₂ hv₂ hu₂_s

    obtain ⟨f₀_D, hf₀_D⟩ := List.exists_mem_of_ne_nil D hD_ne_nil
    let D' : Finset (Finset (Fin N)) :=
      @Finset.filter (Finset (Fin N)) (fun f => Relation.ReflTransGen DualAdj f₀_D f)
        (Classical.decPred _) D.toFinset
    have hf₀_in_D' : f₀_D ∈ D' :=
      (hMemClassFilt _ _ _).mpr ⟨List.mem_toFinset.mpr hf₀_D, .refl⟩
    have hVClopen_D' : ∀ {f_a f_b : Finset (Fin N)} {v : Fin N},
        f_a ∈ D' → f_b ∈ D → v ∈ f_a → v ∈ f_b → f_b ∈ D' := by
      intro f_a f_b v hfa_D' hfb_D hv_a hv_b
      rcases (hMemClassFilt _ _ _).mp hfa_D' with ⟨hfa_Df, hPath⟩
      have hfa_D : f_a ∈ D := List.mem_toFinset.mp hfa_Df
      have hv_VD : v ∈ surf2Verts N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_a, hfa_D, hv_a⟩
      exact (hMemClassFilt _ _ _).mpr
        ⟨List.mem_toFinset.mpr hfb_D, hPath.trans (hStarDual v hv_VD f_a hfa_D f_b hfb_D hv_a hv_b)⟩

    have hD'_eq_all : D' = D.toFinset := by
      let c' : Finset (Fin N) → ZMod 2 := fun f => if f ∈ D' then 1 else 0
      have hc'_sub_K : D' ⊆ K.toFinset := fun f hf =>
        List.mem_toFinset.mpr (hSub_D f (List.mem_toFinset.mp ((hMemClassFilt _ _ _).mp hf).1))
      have hc'_sum_card : ∀ e : Finset (Fin N),
          (∑ f ∈ K.toFinset, if e ⊆ f then c' f else 0) = ((D'.filter (fun f => e ⊆ f)).card : ZMod 2) := by
        intro e
        have hCongr : ∀ f ∈ K.toFinset,
            (if e ⊆ f then c' f else (0 : ZMod 2)) = if f ∈ D' ∧ e ⊆ f then 1 else 0 := by
          intro f _
          dsimp only [c']
          by_cases hef : e ⊆ f <;> by_cases hfd : f ∈ D' <;> simp [hef, hfd]
        rw [Finset.sum_congr rfl hCongr, ← Finset.sum_filter]
        have hFEq : K.toFinset.filter (fun f => f ∈ D' ∧ e ⊆ f) = D'.filter (fun f => e ⊆ f) := by
          ext f
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hc'_sub_K h.1, h⟩⟩
        rw [hFEq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc'_nonEc : ∀ e ∈ surf2Edges N K, e ∉ E_c →
          (∑ f ∈ K.toFinset, if e ⊆ f then c' f else 0) = 0 := by
        intro e he_K he_nc
        rw [hc'_sum_card e]
        by_cases hex : ∃ f₁ ∈ D', e ⊆ f₁
        · rcases hex with ⟨f₁, hf₁_D', he_f₁⟩
          have hf₁_D : f₁ ∈ D := List.mem_toFinset.mp ((hMemClassFilt _ _ _).mp hf₁_D').1
          have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_K).2.1
          obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
          have he_D : e ∈ surf2Edges N D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, f₁, hf₁_D, he_f₁⟩
          have hEqFilt : D'.filter (fun f => e ⊆ f) = D.toFinset.filter (fun f => e ⊆ f) := by
            ext g
            simp only [Finset.mem_filter, List.mem_toFinset]
            exact ⟨fun h => ⟨List.mem_toFinset.mp ((hMemClassFilt _ _ _).mp h.1).1, h.2⟩,
              fun ⟨hg_D, he_g⟩ => ⟨hVClopen_D' hf₁_D' hg_D (he_f₁ hv_e) (he_g hv_e), he_g⟩⟩
          have hCard2 : (D.toFinset.filter (fun f => e ⊆ f)).card = 2 := by
            rw [← hFilterLen D hNodup_D (fun f => e ⊆ f)]
            exact (hIntEdgeSpec e he_K (hEdgeD_not_bdryK e he_D)).2 he_nc he_D
          rw [hEqFilt, hCard2]
          exact hZ2_two
        · have hEmp : D'.filter (fun f => e ⊆ f) = ∅ := by
            ext g
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hg_D' he_g
            exact hex ⟨g, hg_D', he_g⟩
          rw [hEmp, Finset.card_empty, Nat.cast_zero]
      let W' : Finset (Fin N) :=
        @Finset.filter (Fin N) (fun v => ∃ f ∈ D', v ∈ f) (Classical.decPred _) V_c
      have hEc_val : ∀ e ∈ E_c, ∀ v ∈ e,
          (∑ f ∈ K.toFinset, if e ⊆ f then c' f else 0) = (if v ∈ W' then 1 else 0) ∧
          ∀ u ∈ e, (v ∈ W' ↔ u ∈ W') := by
        intro e he_c v hv_e
        have he_bD : e ∈ surf2BdryEdges N D := hBdryD_eq.symm ▸ he_c
        rcases Finset.mem_filter.mp he_bD with ⟨_, hlen1⟩
        have hCard1 : (D.toFinset.filter (fun f => e ⊆ f)).card = 1 := by
          rw [← hFilterLen D hNodup_D (fun f => e ⊆ f)]
          exact hlen1
        obtain ⟨f_e, hfe_sing⟩ := Finset.card_eq_one.mp hCard1
        have hfe_in : f_e ∈ D.toFinset.filter (fun f => e ⊆ f) := by rw [hfe_sing]; simp
        rcases Finset.mem_filter.mp hfe_in with ⟨hfe_Df, he_fe⟩
        have hfe_D : f_e ∈ D := List.mem_toFinset.mp hfe_Df
        have hEndIff : ∀ z ∈ e, z ∈ W' ↔ f_e ∈ D' := by
          intro z hz_e
          have hz_Vc : z ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_c, hz_e⟩
          constructor
          · intro hz_W'
            rcases ((hMemClassFilt _ _ _).mp hz_W').2 with ⟨g, hg_D', hz_g⟩
            exact hVClopen_D' hg_D' hfe_D hz_g (he_fe hz_e)
          · intro hfe_D'
            exact (hMemClassFilt _ _ _).mpr ⟨hz_Vc, f_e, hfe_D', he_fe hz_e⟩
        refine ⟨?_, fun u hu_e => (hEndIff v hv_e).trans (hEndIff u hu_e).symm⟩
        rw [hc'_sum_card e]
        by_cases hfe_D' : f_e ∈ D'
        · have hv_W' : v ∈ W' := (hEndIff v hv_e).mpr hfe_D'
          have hFEq : D'.filter (fun f => e ⊆ f) = {f_e} := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hg_D', he_g⟩
              have hg_in : g ∈ D.toFinset.filter (fun f => e ⊆ f) :=
                Finset.mem_filter.mpr ⟨((hMemClassFilt _ _ _).mp hg_D').1, he_g⟩
              rw [hfe_sing] at hg_in
              exact Finset.mem_singleton.mp hg_in
            · rintro rfl; exact ⟨hfe_D', he_fe⟩
          rw [hFEq, Finset.card_singleton]
          simp [hv_W']
        · have hv_nW' : v ∉ W' := fun hw => hfe_D' ((hEndIff v hv_e).mp hw)
          have hFEmp : D'.filter (fun f => e ⊆ f) = ∅ := by
            ext g
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hg_D' he_g
            have hg_in : g ∈ D.toFinset.filter (fun f => e ⊆ f) :=
              Finset.mem_filter.mpr ⟨((hMemClassFilt _ _ _).mp hg_D').1, he_g⟩
            rw [hfe_sing] at hg_in
            exact hfe_D' ((Finset.mem_singleton.mp hg_in) ▸ hg_D')
          rw [hFEmp, Finset.card_empty]
          simp [hv_nW']
      have hWalkW' : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun x y => ∃ e ∈ E_c, x ∈ e ∧ y ∈ e) a b →
          a ∈ W' → b ∈ W' := by
        intro a b hab
        induction hab with
        | refl => exact id
        | tail _ hstep ih =>
          intro ha
          rcases hstep with ⟨e, he_c, hm_e, hb_e⟩
          exact ((hEc_val e he_c _ hm_e).2 _ hb_e).mp (ih ha)
      by_cases hW'_ne : W'.Nonempty
      · obtain ⟨u₀, hu₀_W'⟩ := hW'_ne
        have hu₀_Vc : u₀ ∈ V_c := ((hMemClassFilt _ _ _).mp hu₀_W').1
        have hAllW' : ∀ v ∈ V_c, v ∈ W' :=
          fun v hv => hWalkW' (hEc_conn u₀ hu₀_Vc v hv) hu₀_W'
        have hc'_eq_c : ∀ f ∈ K, c' f = c f := by
          refine hD2Inj N K hDiskK hHomK c' c fun e he_K => ?_
          rw [hc_bdry e he_K]
          by_cases he_c : e ∈ E_c
          · have hcard2 : e.card = 2 := (Finset.mem_filter.mp he_K).2.1
            obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
            have hv_Vc : v ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_c, hv_e⟩
            rw [(hEc_val e he_c v hv_e).1]
            simp [he_c, hAllW' v hv_Vc]
          · simp [he_c, hc'_nonEc e he_K he_c]
        ext f
        constructor
        · intro hf_D'
          exact ((hMemClassFilt _ _ _).mp hf_D').1
        · intro hf_Df
          have hf_D : f ∈ D := List.mem_toFinset.mp hf_Df
          have hc1 : c f = 1 := of_decide_eq_true (List.mem_filter.mp hf_D).2
          have hc'1 : c' f = 1 := (hc'_eq_c f (hSub_D f hf_D)).trans hc1
          dsimp only [c'] at hc'1
          by_contra hnf
          simp [hnf] at hc'1
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hW'_ne
        have hZeroAll : ∀ e ∈ surf2Edges N K,
            (∑ f ∈ K.toFinset, if e ⊆ f then c' f else 0) = 0 := by
          intro e he_K
          by_cases he_c : e ∈ E_c
          · have hcard2 : e.card = 2 := (Finset.mem_filter.mp he_K).2.1
            obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
            rw [(hEc_val e he_c v hv_e).1, hW'_ne]
            simp
          · exact hc'_nonEc e he_K he_c
        have hc'0 := hD2Zero N K hDiskK hHomK c' hZeroAll f₀_D (hSub_D f₀_D hf₀_D)
        dsimp only [c'] at hc'0
        simp [hf₀_in_D'] at hc'0

    have hSymDual : ∀ a b, DualAdj a b → DualAdj b a := by
      rintro a b ⟨ha, hb, hcard⟩
      exact ⟨hb, ha, by rwa [Finset.inter_comm]⟩
    have hDualConn : ∀ f₁ ∈ D, ∀ f₂ ∈ D, Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      have h₁ : f₁ ∈ D' := hD'_eq_all ▸ List.mem_toFinset.mpr hf₁
      have h₂ : f₂ ∈ D' := hD'_eq_all ▸ List.mem_toFinset.mpr hf₂
      exact (hSymRTG hSymDual ((hMemClassFilt _ _ _).mp h₁).2).trans
        ((hMemClassFilt _ _ _).mp h₂).2

    have hSkelConn_D : IsSimpleGraphConn (surf2Verts N D) D := by
      obtain ⟨v₀, hv₀_f₀⟩ := Finset.card_pos.mp (by rw [hCard3_D f₀_D hf₀_D]; omega : 0 < f₀_D.card)
      have hv₀_VD : v₀ ∈ surf2Verts N D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀_D, hf₀_D, hv₀_f₀⟩
      refine ⟨⟨v₀, hv₀_VD⟩, fun u hu v hv => ?_⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨f_u, hfu_D, hu_fu⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨f_v, hfv_D, hv_fv⟩
      have hWalkDual : ∀ {a b : Finset (Fin N)},
          Relation.ReflTransGen DualAdj a b →
          a ∈ D → b ∈ D → ∀ x ∈ a, ∀ y ∈ b,
          Relation.ReflTransGen (fun p q => ∃ f ∈ D, p ∈ f ∧ q ∈ f) x y := by
        intro a b hab
        induction hab with
        | refl =>
          intro ha _ x hx y hy
          exact Relation.ReflTransGen.single ⟨a, ha, hx, hy⟩
        | @tail m b _ hstep ih =>
          intro ha hb x hx y hy
          rcases hstep with ⟨hm, _, hcard2⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (m ∩ b).card)
          rcases Finset.mem_inter.mp hw with ⟨hw_m, hw_b⟩
          exact (ih ha hm x hx w hw_m).trans
            (Relation.ReflTransGen.single ⟨b, hb, hw_b, hy⟩)
      exact hWalkDual (hDualConn f_u hfu_D f_v hfv_D) hfu_D hfv_D u hu_fu v hv_fv

    
    have hEuler_D :
        ((surf2Verts N D).card : ℤ) - ((surf2Edges N D).card : ℤ) + (D.length : ℤ) = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let V_D : Finset (Fin N) := surf2Verts N D
      let E_D : Finset (Finset (Fin N)) := surf2Edges N D
      let F_D : Finset (Finset (Fin N)) := D.toFinset
      let eV : ↥V_D → (↥V_D → ZMod 2) := fun v u => if u = v then 1 else 0
      let d2 : (↥F_D → ZMod 2) →ₗ[ZMod 2] (↥E_D → ZMod 2) := {
        toFun := fun b e => ∑ f : ↥F_D, if e.1 ⊆ f.1 then b f else 0
        map_add' := fun b₁ b₂ => by
          funext e; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_; split_ifs <;> simp
        map_smul' := fun r b => by
          funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_; split_ifs <;> ring
      }
      let d1 : (↥E_D → ZMod 2) →ₗ[ZMod 2] (↥V_D → ZMod 2) := {
        toFun := fun w v => ∑ e : ↥E_D, if v.1 ∈ e.1 then w e else 0
        map_add' := fun w₁ w₂ => by
          funext v; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
        map_smul' := fun r w => by
          funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
      }
      let aug : Module.Dual (ZMod 2) (↥V_D → ZMod 2) := {
        toFun := fun x => ∑ v : ↥V_D, x v
        map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      }
      have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
        rintro _ ⟨b, rfl⟩
        rw [LinearMap.mem_ker]
        funext v
        change (∑ e : ↥E_D, if v.1 ∈ e.1 then (∑ f : ↥F_D, if e.1 ⊆ f.1 then b f else 0) else 0) = 0
        have hPush : ∀ e : ↥E_D,
            (if v.1 ∈ e.1 then (∑ f : ↥F_D, if e.1 ⊆ f.1 then b f else 0) else 0) =
              ∑ f : ↥F_D, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then b f else 0 := by
          intro e; by_cases hve : v.1 ∈ e.1 <;> simp [hve]
        simp_rw [hPush]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hf_D : f.1 ∈ D := List.mem_toFinset.mp f.2
        have hf_card : f.1.card = 3 := hCard3_D f.1 hf_D
        by_cases hvf : v.1 ∈ f.1
        · have her_card : (f.1.erase v.1).card = 2 := by
            rw [Finset.card_erase_of_mem hvf, hf_card]
          obtain ⟨u₁, u₂, hu12, hf_er⟩ := Finset.card_eq_two.mp her_card
          have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hf_er]; simp
          have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hf_er]; simp
          rcases Finset.mem_erase.mp hu₁_er with ⟨hu₁_ne, hu₁_f⟩
          rcases Finset.mem_erase.mp hu₂_er with ⟨hu₂_ne, hu₂_f⟩
          let e₁ : Finset (Fin N) := {v.1, u₁}
          let e₂ : Finset (Fin N) := {v.1, u₂}
          have he₁_sub : e₁ ⊆ f.1 :=
            Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₁_f⟩
          have he₂_sub : e₂ ⊆ f.1 :=
            Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hu₂_f⟩
          have he₁ : e₁ ∈ E_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm, f.1, hf_D, he₁_sub⟩
          have he₂ : e₂ ∈ E_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm, f.1, hf_D, he₂_sub⟩
          have he12_ne : (⟨e₁, he₁⟩ : ↥E_D) ≠ ⟨e₂, he₂⟩ := by
            intro hEq
            have hSetEq : e₁ = e₂ := Subtype.ext_iff.mp hEq
            have hu₁_in : u₁ ∈ e₂ := by
              rw [← hSetEq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
            rcases Finset.mem_insert.mp hu₁_in with h1 | h2
            · exact hu₁_ne h1
            · exact hu12 (Finset.mem_singleton.mp h2)
          have hFiltEq : (Finset.univ : Finset ↥E_D).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) =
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
              have he_ins : e.1 = {v.1, u} := by rw [← Finset.insert_erase hve, he_er]
              rcases Finset.mem_insert.mp hu_fer with rfl | hu2
              · exact Or.inl he_ins
              · rw [Finset.mem_singleton.mp hu2] at he_ins
                exact Or.inr he_ins
            · rintro (hEq1 | hEq2)
              · rw [hEq1]; exact ⟨Finset.mem_insert_self _ _, he₁_sub⟩
              · rw [hEq2]; exact ⟨Finset.mem_insert_self _ _, he₂_sub⟩
          rw [← Finset.sum_filter, hFiltEq, Finset.sum_pair he12_ne]
          exact hZ2_self (b f)
        · refine Finset.sum_eq_zero fun e _ => ?_
          have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
          simp [hnot]

      obtain ⟨v₀, hv₀⟩ := hSkelConn_D.1
      let vhat₀ : ↥V_D := ⟨v₀, hv₀⟩
      have hAugNe : aug ≠ 0 := by
        intro h0
        have hEval : aug (eV vhat₀) = 0 := by rw [h0]; rfl
        change (∑ v : ↥V_D, if v = vhat₀ then (1 : ZMod 2) else 0) = 0 at hEval
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
        exact one_ne_zero hEval
      have hKerAugCard : Module.finrank (ZMod 2) (LinearMap.ker aug) + 1 = V_D.card := by
        have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAugNe
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
      have hRange_d1_le : LinearMap.range d1 ≤ LinearMap.ker aug := by
        rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ v : ↥V_D, ∑ e : ↥E_D, if v.1 ∈ e.1 then w e else 0) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        rcases (Finset.mem_filter.mp e.2).2 with ⟨he_card, f, hf_D, he_sub⟩
        obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card
        have ha_e : a ∈ e.1 := by rw [he_eq]; simp
        have hb_e : b ∈ e.1 := by rw [he_eq]; simp
        have ha_V : a ∈ V_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_D, he_sub ha_e⟩
        have hb_V : b ∈ V_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_D, he_sub hb_e⟩
        have hab_sub : (⟨a, ha_V⟩ : ↥V_D) ≠ ⟨b, hb_V⟩ := fun h => hab (Subtype.ext_iff.mp h)
        have hFiltV : (Finset.univ : Finset ↥V_D).filter (fun v => v.1 ∈ e.1) =
            {⟨a, ha_V⟩, ⟨b, hb_V⟩} := by
          ext v; simp [he_eq, Subtype.ext_iff]
        rw [← Finset.sum_filter, hFiltV, Finset.sum_pair hab_sub]
        exact hZ2_self (w e)
      have hAdjPair : ∀ (a b : Fin N) (ha : a ∈ V_D) (hb : b ∈ V_D),
          a ≠ b → (∃ f ∈ D, a ∈ f ∧ b ∈ f) →
          eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
        intro a b ha hb hab ⟨f, hf, haf, hbf⟩
        let e : Finset (Fin N) := {a, b}
        have he_sub : e ⊆ f :=
          Finset.insert_subset_iff.mpr ⟨haf, Finset.singleton_subset_iff.mpr hbf⟩
        have he : e ∈ E_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f, hf, he_sub⟩
        refine ⟨fun e' => if e' = ⟨e, he⟩ then 1 else 0, ?_⟩
        funext u
        change (∑ e' : ↥E_D, if u.1 ∈ e'.1 then (if e' = ⟨e, he⟩ then (1 : ZMod 2) else 0) else 0) =
          (if u = ⟨a, ha⟩ then (1 : ZMod 2) else 0) + (if u = ⟨b, hb⟩ then (1 : ZMod 2) else 0)
        rw [Finset.sum_eq_single ⟨e, he⟩ (fun e' _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        change (if u.1 ∈ ({a, b} : Finset (Fin N)) then (1 : ZMod 2) else 0) = _
        by_cases hua : u.1 = a
        · have hu_eq : u = ⟨a, ha⟩ := Subtype.ext hua
          simp [hu_eq, hab]
        · have hu_nea : u ≠ ⟨a, ha⟩ := fun h => hua (Subtype.ext_iff.mp h)
          by_cases hub : u.1 = b
          · have hu_eq : u = ⟨b, hb⟩ := Subtype.ext hub
            simp [hu_eq, hab.symm]
          · have hu_neb : u ≠ ⟨b, hb⟩ := fun h => hub (Subtype.ext_iff.mp h)
            simp [hua, hub, hu_nea, hu_neb]
      have hDeltaMem : ∀ {u : Fin N},
          Relation.ReflTransGen (fun x y => ∃ f ∈ D, x ∈ f ∧ y ∈ f) v₀ u →
          ∀ hu : u ∈ V_D, eV vhat₀ + eV ⟨u, hu⟩ ∈ LinearMap.range d1 := by
        intro u hPath
        induction hPath with
        | refl =>
          intro hu
          have hEq : (⟨v₀, hu⟩ : ↥V_D) = vhat₀ := rfl
          rw [hEq]
          have hZero : eV vhat₀ + eV vhat₀ = 0 := funext fun _ => hZ2_self _
          rw [hZero]
          exact Submodule.zero_mem _
        | @tail m b _ hstep ih =>
          intro hb
          rcases hstep with ⟨f, hf, hmf, hbf⟩
          have hm : m ∈ V_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hmf⟩
          have hdm := ih hm
          by_cases hmb : m = b
          · subst hmb; exact hdm
          · have hSumMem := Submodule.add_mem _ hdm (hAdjPair m b hm hb hmb ⟨f, hf, hmf, hbf⟩)
            have hSumEq : (eV vhat₀ + eV ⟨m, hm⟩) + (eV ⟨m, hm⟩ + eV ⟨b, hb⟩) =
                eV vhat₀ + eV ⟨b, hb⟩ := funext fun _ => hZ2_cancel _ _ _
            rwa [hSumEq] at hSumMem
      have hKer_le_range_d1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        change (∑ v : ↥V_D, x v) = 0 at hx
        let S : ↥V_D → ZMod 2 := ∑ v : ↥V_D, x v • (eV vhat₀ + eV v)
        have hSMem : S ∈ LinearMap.range d1 :=
          Submodule.sum_mem _ fun v _ =>
            Submodule.smul_mem _ (x v) (hDeltaMem (hSkelConn_D.2 v₀ hv₀ v.1 v.2) v.2)
        have hSEq : S = x := by
          funext u
          simp only [S, eV, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          by_cases hu0 : u = vhat₀
          · simp only [hu0, ↓reduceIte, hx, zero_add]
          · simp only [hu0, ↓reduceIte, Finset.sum_const_zero, zero_add]
        rwa [hSEq] at hSMem
      have hRange_d1 : LinearMap.range d1 = LinearMap.ker aug :=
        le_antisymm hRange_d1_le hKer_le_range_d1
      have hKerD1Card :
          Module.finrank (ZMod 2) (LinearMap.ker d1) + (surf2Verts N D).card =
            (surf2Edges N D).card + 1 := by
        have hRN := LinearMap.finrank_range_add_finrank_ker d1
        rw [hRange_d1, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN
        have hVCard : V_D.card = (surf2Verts N D).card := rfl
        have hECard : E_D.card = (surf2Edges N D).card := rfl
        omega

      
      have hInj_d2 : Function.Injective d2 := by
        intro b₁ b₂ hEq
        let b₀ : ↥F_D → ZMod 2 := b₁ - b₂
        have hb₀ : d2 b₀ = 0 := by dsimp only [b₀]; rw [map_sub, hEq, sub_self]
        have hStepDual : ∀ {f_a f_b : Finset (Fin N)}
            (ha : f_a ∈ F_D) (hb : f_b ∈ F_D),
            DualAdj f_a f_b → b₀ ⟨f_a, ha⟩ = b₀ ⟨f_b, hb⟩ := by
          rintro f_a f_b ha hb ⟨ha_D, _, hcard2⟩
          have hab_ne : f_a ≠ f_b := fun hEqF => by
            subst hEqF
            rw [Finset.inter_self, hCard3_D f_a ha_D] at hcard2
            omega
          let e := f_a ∩ f_b
          have he_D : e ∈ E_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f_a, ha_D, Finset.inter_subset_left⟩
          have hSubPair : ({⟨f_a, ha⟩, ⟨f_b, hb⟩} : Finset ↥F_D) ⊆
              (Finset.univ : Finset ↥F_D).filter (fun f => e ⊆ f.1) := by
            refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right⟩
          have hSubCardLe2 : ((Finset.univ : Finset ↥F_D).filter (fun f => e ⊆ f.1)).card ≤ 2 := by
            have hCardEq : ((Finset.univ : Finset ↥F_D).filter (fun f => e ⊆ f.1)).card =
                (F_D.filter (fun f => e ⊆ f)).card := by
              apply Finset.card_bij (fun f _ => f.1)
              · intro f hf
                exact Finset.mem_filter.mpr ⟨f.2, (Finset.mem_filter.mp hf).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro g hg
                exact ⟨⟨g, (Finset.mem_filter.mp hg).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩, rfl⟩
            rw [hCardEq]
            dsimp only [F_D]
            rw [← hFilterLen D hNodup_D (fun f => e ⊆ f)]
            rcases hEdgeMult_D e he_D with h1 | h2 <;> omega
          have hab_sub_ne : (⟨f_a, ha⟩ : ↥F_D) ≠ ⟨f_b, hb⟩ := fun h => hab_ne (Subtype.ext_iff.mp h)
          have hEqPair := Finset.eq_of_subset_of_card_le hSubPair
            (by rw [Finset.card_pair hab_sub_ne]; exact hSubCardLe2)
          have hEval0 : (d2 b₀) ⟨e, he_D⟩ = 0 := by rw [hb₀]; rfl
          change (∑ f : ↥F_D, if e ⊆ f.1 then b₀ f else 0) = 0 at hEval0
          rw [← Finset.sum_filter, ← hEqPair, Finset.sum_pair hab_sub_ne] at hEval0
          exact hZ2_eq _ _ hEval0
        have hWalkDual0 : ∀ {f_a f_b : Finset (Fin N)},
            Relation.ReflTransGen DualAdj f_a f_b →
            ∀ (ha : f_a ∈ F_D) (hb : f_b ∈ F_D), b₀ ⟨f_a, ha⟩ = b₀ ⟨f_b, hb⟩ := by
          intro f_a f_b hPath
          induction hPath with
          | refl => intro ha hb; rfl
          | @tail m f_b _ hstep ih =>
            intro ha hb
            have hm : m ∈ F_D := List.mem_toFinset.mpr hstep.1
            exact (ih ha hm).trans (hStepDual hm hb hstep)
        obtain ⟨e₀, he₀_c⟩ := id hEc_ne
        have he₀_bD : e₀ ∈ surf2BdryEdges N D := hBdryD_eq.symm ▸ he₀_c
        rcases Finset.mem_filter.mp he₀_bD with ⟨he₀_D, hlen1⟩
        have hCard1 : (F_D.filter (fun f => e₀ ⊆ f)).card = 1 := by
          dsimp only [F_D]
          rw [← hFilterLen D hNodup_D (fun f => e₀ ⊆ f)]
          exact hlen1
        obtain ⟨f_e₀, hfe₀_sing⟩ := Finset.card_eq_one.mp hCard1
        have hfe₀_in : f_e₀ ∈ F_D.filter (fun f => e₀ ⊆ f) := by rw [hfe₀_sing]; simp
        rcases Finset.mem_filter.mp hfe₀_in with ⟨hfe₀_FD, he₀_sub⟩
        have hb₀_fe₀ : b₀ ⟨f_e₀, hfe₀_FD⟩ = 0 := by
          have h0 : (d2 b₀) ⟨e₀, he₀_D⟩ = 0 := by rw [hb₀]; rfl
          change (∑ f : ↥F_D, if e₀ ⊆ f.1 then b₀ f else 0) = 0 at h0
          have hSubSing : (Finset.univ : Finset ↥F_D).filter (fun f => e₀ ⊆ f.1) =
              {⟨f_e₀, hfe₀_FD⟩} := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Subtype.ext_iff]
            constructor
            · intro hf_sub
              have hf_in : f.1 ∈ F_D.filter (fun g => e₀ ⊆ g) :=
                Finset.mem_filter.mpr ⟨f.2, hf_sub⟩
              rw [hfe₀_sing] at hf_in
              exact Finset.mem_singleton.mp hf_in
            · rintro hEqF; rw [hEqF]; exact he₀_sub
          rw [← Finset.sum_filter, hSubSing, Finset.sum_singleton] at h0
          exact h0
        have hb₀_zero : b₀ = 0 := by
          funext f
          have hf_D : f.1 ∈ D := List.mem_toFinset.mp f.2
          have hfe₀_D : f_e₀ ∈ D := List.mem_toFinset.mp hfe₀_FD
          exact (hWalkDual0 (hDualConn f.1 hf_D f_e₀ hfe₀_D) f.2 hfe₀_FD).trans hb₀_fe₀
        exact sub_eq_zero.mp hb₀_zero

      have hRangeD2Card : Module.finrank (ZMod 2) (LinearMap.range d2) = D.length := by
        rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe]
        exact List.toFinset_card_of_nodup hNodup_D

      
      have hKer_le_range_d2 : LinearMap.ker d1 ≤ LinearMap.range d2 := by
        intro z_D hz_D
        let z_ext : Finset (Fin N) → ZMod 2 := fun e => if he : e ∈ E_D then z_D ⟨e, he⟩ else 0
        have hz_ext_cyc : ∀ v ∈ surf2Verts N K,
            (∑ e ∈ surf2Edges N K, if v ∈ e then z_ext e else 0) = 0 := by
          intro v _
          have hSubSum : (∑ e ∈ surf2Edges N K, if v ∈ e then z_ext e else 0) =
              ∑ e ∈ E_D, if v ∈ e then z_ext e else 0 := by
            refine (Finset.sum_subset hEdgeD_sub fun e _ hne => ?_).symm
            have hz0 : z_ext e = 0 := dif_neg hne
            rw [hz0, ite_self]
          rw [hSubSum]
          by_cases hv_VD : v ∈ V_D
          · rw [← Finset.sum_coe_sort E_D (fun e => if v ∈ e then z_ext e else 0)]
            have hCongr : (∑ e : ↥E_D, if v ∈ e.1 then z_ext e.1 else 0) =
                (d1 z_D) ⟨v, hv_VD⟩ := by
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [z_ext, e.2]
            rw [hCongr, LinearMap.mem_ker.mp hz_D]
            rfl
          · refine Finset.sum_eq_zero fun e he_D => ?_
            have hnv : v ∉ e := by
              intro hve
              rcases (Finset.mem_filter.mp he_D).2 with ⟨_, f, hf_D, he_f⟩
              exact hv_VD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_D, he_f hve⟩)
            simp [hnv]
        obtain ⟨b_K, hb_K⟩ := hHomK.1 z_ext hz_ext_cyc
        let b_D : ↥F_D → ZMod 2 := fun f => b_K f.1
        let w_D : ↥E_D → ZMod 2 := z_D + d2 b_D
        have hw_ker : w_D ∈ LinearMap.ker d1 :=
          Submodule.add_mem _ hz_D (hRange_le_ker ⟨b_D, rfl⟩)
        have hw_nonEc : ∀ e : ↥E_D, e.1 ∉ E_c → w_D e = 0 := by
          intro e he_nc
          have hCardFD2 : (F_D.filter (fun f => e.1 ⊆ f)).card = 2 := by
            dsimp only [F_D]
            rw [← hFilterLen D hNodup_D (fun f => e.1 ⊆ f)]
            exact (hIntEdgeSpec e.1 (hEdgeD_sub e.2) (hEdgeD_not_bdryK e.1 e.2)).2 he_nc e.2
          have hCardFKLe2 : (K.toFinset.filter (fun f => e.1 ⊆ f)).card ≤ 2 := by
            rw [← hFilterLen K hDiskK.2.1 (fun f => e.1 ⊆ f)]
            rcases hDiskK.2.2.2.1 e.1 (hEdgeD_sub e.2) with h1 | h2 <;> omega
          have hSubFK : F_D.filter (fun f => e.1 ⊆ f) ⊆ K.toFinset.filter (fun f => e.1 ⊆ f) :=
            fun f hf => Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hSub_D f (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)),
               (Finset.mem_filter.mp hf).2⟩
          have hEqFK := Finset.eq_of_subset_of_card_le hSubFK (by omega)
          have hd2_eq : (d2 b_D) e = z_D e := by
            change (∑ f : ↥F_D, if e.1 ⊆ f.1 then b_K f.1 else 0) = z_D e
            rw [Finset.sum_coe_sort F_D (fun f => if e.1 ⊆ f then b_K f else 0),
              ← Finset.sum_filter, hEqFK, Finset.sum_filter, ← hb_K e.1 (hEdgeD_sub e.2)]
            simp [z_ext, e.2]
          dsimp only [w_D, Pi.add_apply]
          rw [hd2_eq]
          exact hZ2_self _
        have hEc_sub_ED : E_c ⊆ E_D := by
          rw [← hBdryD_eq]
          exact Finset.filter_subset _ _
        let w_ext : Finset (Fin N) → ZMod 2 := fun e => if he : e ∈ E_D then w_D ⟨e, he⟩ else 0
        have hw_pair_eq : ∀ v ∈ V_c, ∀ e₁ ∈ E_c, ∀ e₂ ∈ E_c, v ∈ e₁ → v ∈ e₂ →
            w_ext e₁ = w_ext e₂ := by
          intro v hv_Vc e₁ he₁ e₂ he₂ hv₁ hv₂
          by_cases h12 : e₁ = e₂
          · rw [h12]
          · have hv_VD : v ∈ V_D := by
              rcases (Finset.mem_filter.mp (hEc_sub_ED he₁)).2 with ⟨_, f, hf_D, he₁_f⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_D, he₁_f hv₁⟩
            have h0 : (d1 w_D) ⟨v, hv_VD⟩ = 0 := by
              rw [LinearMap.mem_ker.mp hw_ker]; rfl
            change (∑ e : ↥E_D, if v ∈ e.1 then w_D e else 0) = 0 at h0
            have hSubEc : (∑ e : ↥E_D, if v ∈ e.1 then w_D e else 0) =
                ∑ e ∈ E_c, if v ∈ e then w_ext e else 0 := by
              have h1 := Finset.sum_coe_sort E_D (fun e => if v ∈ e then w_ext e else 0)
              have hCongr : (∑ e : ↥E_D, if v ∈ e.1 then w_D e else 0) =
                  ∑ e : ↥E_D, if v ∈ e.1 then w_ext e.1 else 0 := by
                refine Finset.sum_congr rfl fun e _ => ?_
                simp [w_ext, e.2]
              rw [hCongr, h1]
              refine (Finset.sum_subset hEc_sub_ED fun e he_ED hne_c => ?_).symm
              have hw0 : w_ext e = 0 := by
                dsimp only [w_ext]
                rw [dif_pos he_ED]
                exact hw_nonEc ⟨e, he_ED⟩ hne_c
              rw [hw0, ite_self]
            rw [hSubEc, ← Finset.sum_filter] at h0
            have hPairSub : ({e₁, e₂} : Finset (Finset (Fin N))) ⊆ E_c.filter (fun e => v ∈ e) :=
              Finset.insert_subset_iff.mpr
                ⟨Finset.mem_filter.mpr ⟨he₁, hv₁⟩,
                 Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨he₂, hv₂⟩)⟩
            have hEqPair := Finset.eq_of_subset_of_card_le hPairSub
              (by rw [Finset.card_pair h12, hEc_deg2 v hv_Vc])
            rw [← hEqPair, Finset.sum_pair h12] at h0
            exact hZ2_eq _ _ h0
        have hw_walk : ∀ {a b : Fin N},
            Relation.ReflTransGen (fun x y => ∃ e ∈ E_c, x ∈ e ∧ y ∈ e) a b →
            a ∈ V_c → ∀ e_a ∈ E_c, a ∈ e_a → ∀ e_b ∈ E_c, b ∈ e_b →
            w_ext e_a = w_ext e_b := by
          intro a b hab
          induction hab with
          | refl =>
            intro ha e_a he_a ha_in e_b he_b hb_in
            exact hw_pair_eq a ha e_a he_a e_b he_b ha_in hb_in
          | @tail m b _ hstep ih =>
            intro ha e_a he_a ha_in e_b he_b hb_in
            rcases hstep with ⟨e_m, he_m, hm_em, hb_em⟩
            have hb_Vc : b ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_m, he_m, hb_em⟩
            exact (ih ha e_a he_a ha_in e_m he_m hm_em).trans
              (hw_pair_eq b hb_Vc e_m he_m e_b he_b hb_em hb_in)
        obtain ⟨e₀, he₀_c⟩ := id hEc_ne
        have he₀_card2 : e₀.card = 2 := (Finset.mem_filter.mp (hEc_sub he₀_c)).2.1
        obtain ⟨u₀, hu₀_e₀⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
        have hu₀_Vc : u₀ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, he₀_c, hu₀_e₀⟩
        let κ : ZMod 2 := w_ext e₀
        have hw_eq_d2_const : w_D = d2 (fun _ => κ) := by
          funext e
          change w_D e = ∑ f : ↥F_D, if e.1 ⊆ f.1 then κ else 0
          rw [Finset.sum_coe_sort F_D (fun f => if e.1 ⊆ f then κ else 0),
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases he_c : e.1 ∈ E_c
          · have he_bD : e.1 ∈ surf2BdryEdges N D := hBdryD_eq.symm ▸ he_c
            have hCard1 : (F_D.filter (fun f => e.1 ⊆ f)).card = 1 := by
              dsimp only [F_D]
              rw [← hFilterLen D hNodup_D (fun f => e.1 ⊆ f)]
              exact (Finset.mem_filter.mp he_bD).2
            rw [hCard1, Nat.cast_one, one_mul]
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            obtain ⟨u, hu_e⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
            have hu_Vc : u ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, he_c, hu_e⟩
            have hwe : w_ext e.1 = w_D e := by simp [w_ext, e.2]
            rw [← hwe]
            exact hw_walk (hEc_conn u hu_Vc u₀ hu₀_Vc) hu_Vc e.1 he_c hu_e e₀ he₀_c hu₀_e₀
          · have hCard2 : (F_D.filter (fun f => e.1 ⊆ f)).card = 2 := by
              dsimp only [F_D]
              rw [← hFilterLen D hNodup_D (fun f => e.1 ⊆ f)]
              exact (hIntEdgeSpec e.1 (hEdgeD_sub e.2) (hEdgeD_not_bdryK e.1 e.2)).2 he_c e.2
            rw [hCard2, hZ2_two, zero_mul]
            exact hw_nonEc e he_c
        refine ⟨(fun _ => κ) + b_D, ?_⟩
        rw [map_add, ← hw_eq_d2_const]
        funext e
        dsimp only [w_D, Pi.add_apply]
        calc z_D e + (d2 b_D) e + (d2 b_D) e
            = z_D e + ((d2 b_D) e + (d2 b_D) e) := add_assoc _ _ _
          _ = z_D e + 0 := by rw [hZ2_self]
          _ = z_D e := add_zero _

      have hRangeEqKer : LinearMap.range d2 = LinearMap.ker d1 :=
        le_antisymm hRange_le_ker hKer_le_range_d2
      have hRankEq : D.length = Module.finrank (ZMod 2) (LinearMap.ker d1) := by
        rw [← hRangeD2Card, hRangeEqKer]
      omega

    have hBdryConn_D : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N D, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N D, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N D, a ∈ e ∧ b ∈ e) u v := by
      rw [hBdryD_eq]
      intro u hu v hv
      exact hEc_conn u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

    exact ⟨c, hc_bdry, hc_out_zero,
      ⟨⟨hD_ne_nil, hNodup_D, hCard3_D, hEdgeMult_D, hVertLink_D, hSkelConn_D,
        hBdryD_eq.symm ▸ hEc_ne, hBdryConn_D, hEuler_D⟩, hBdryD_eq⟩⟩

  
  
  
  intro hHom hWalk N_v tris_white tris_black cyc_outer K E_sep V_sep
    hDisk_K hWalk_K hDisj_wb hOuter_no_b hSep_both hNonSep_mono hSep_deg2
  have hHom_K : Surf2DiskF2BoundingAndLinkConst N_v K := hHom N_v K hDisk_K

  
  have hBdry1B : ∀ e ∈ surf2Edges N_v K,
      (∑ f ∈ K.toFinset, if e ⊆ f then (if f ∈ tris_black then (1 : ZMod 2) else 0) else 0) =
        if e ∈ E_sep then 1 else 0 := by
    intro e he_K
    let indB : Finset (Fin N_v) → ZMod 2 := fun f => if f ∈ tris_black then 1 else 0
    let S_e := K.toFinset.filter (fun f => e ⊆ f)
    have hLenS : (K.filter (fun f => decide (e ⊆ f))).length = S_e.card :=
      hFilterLen K hDisk_K.2.1 (fun f => e ⊆ f)
    have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_K).2.1
    rw [← Finset.sum_filter]
    change (∑ f ∈ S_e, indB f) = if e ∈ E_sep then 1 else 0
    by_cases he_sep : e ∈ E_sep
    · simp only [he_sep, ↓reduceIte]
      rcases hSep_both e he_sep with ⟨⟨fw, hfw, he_fw⟩, ⟨fb, hfb, he_fb⟩⟩
      have hfw_nB : fw ∉ tris_black := fun hb => hDisj_wb fw ⟨hfw, hb⟩
      have hw_ne_b : fw ≠ fb := fun hEq => hfw_nB (hEq ▸ hfb)
      have hfw_K : fw ∈ K := List.mem_append_left _ hfw
      have hfb_K : fb ∈ K := List.mem_append_right _ hfb
      have hPairSub : ({fw, fb} : Finset (Finset (Fin N_v))) ⊆ S_e :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfw_K, he_fw⟩,
           Finset.singleton_subset_iff.mpr
             (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfb_K, he_fb⟩)⟩
      have hS_le2 : S_e.card ≤ 2 := by
        rcases hDisk_K.2.2.2.1 e he_K with h1 | h2 <;> omega
      have hEqPair := Finset.eq_of_subset_of_card_le hPairSub
        (by rw [Finset.card_pair hw_ne_b]; exact hS_le2)
      rw [← hEqPair, Finset.sum_pair hw_ne_b]
      simp [indB, hfw_nB, hfb]
    · simp only [he_sep, ↓reduceIte]
      rcases hDisk_K.2.2.2.1 e he_K with h1 | h2
      · have hCard1 : S_e.card = 1 := by omega
        obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hCard1
        have hf₀_S : f₀ ∈ S_e := by rw [hf₀_eq]; simp
        rcases Finset.mem_filter.mp hf₀_S with ⟨_, he_f₀⟩
        obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hv_cyc : v ∈ cyc_outer :=
          (hWalk_K.2.2.1 v).mpr ⟨e, Finset.mem_filter.mpr ⟨he_K, h1⟩, hv_e⟩
        have hf₀_nB : f₀ ∉ tris_black := fun hb => hOuter_no_b v hv_cyc f₀ hb (he_f₀ hv_e)
        rw [hf₀_eq, Finset.sum_singleton]
        simp [indB, hf₀_nB]
      · have hCard2 : S_e.card = 2 := by omega
        obtain ⟨f₁, f₂, hf12, hSe_eq⟩ := Finset.card_eq_two.mp hCard2
        have hf₁_S : f₁ ∈ S_e := by rw [hSe_eq]; simp
        have hf₂_S : f₂ ∈ S_e := by rw [hSe_eq]; simp
        rcases Finset.mem_filter.mp hf₁_S with ⟨hf₁_Kf, he_f₁⟩
        rcases Finset.mem_filter.mp hf₂_S with ⟨hf₂_Kf, he_f₂⟩
        rw [hSe_eq, Finset.sum_pair hf12]
        rcases hNonSep_mono e he_K he_sep with hAllW | hAllB
        · have h1nB : f₁ ∉ tris_black :=
            fun hb => hDisj_wb f₁ ⟨hAllW f₁ (List.mem_toFinset.mp hf₁_Kf) he_f₁, hb⟩
          have h2nB : f₂ ∉ tris_black :=
            fun hb => hDisj_wb f₂ ⟨hAllW f₂ (List.mem_toFinset.mp hf₂_Kf) he_f₂, hb⟩
          simp [indB, h1nB, h2nB]
        · have h1B := hAllB f₁ (List.mem_toFinset.mp hf₁_Kf) he_f₁
          have h2B := hAllB f₂ (List.mem_toFinset.mp hf₂_Kf) he_f₂
          simp only [indB, h1B, h2B, ↓reduceIte]
          exact hZ2_self 1

  
  have hEsep_card2 : ∀ e ∈ E_sep, e.card = 2 :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
  have hEsep_subK : E_sep ⊆ surf2Edges N_v K := by
    intro e he
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨hcard, fb, hfb, he_fb⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, fb, List.mem_append_right _ hfb, he_fb⟩
  have hVsep_no_out : ∀ v ∈ V_sep, v ∉ cyc_outer := by
    intro v hv hv_cyc
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hv_e⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨_, fb, hfb, he_fb⟩
    exact hOuter_no_b v hv_cyc fb hfb (he_fb hv_e)

  let AdjSep : Fin N_v → Fin N_v → Prop := fun a b => ∃ e ∈ E_sep, a ∈ e ∧ b ∈ e
  have hSymSep : ∀ a b, AdjSep a b → AdjSep b a := fun _ _ ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩
  let compOf : Fin N_v → Finset (Fin N_v) := fun w =>
    @Finset.filter (Fin N_v) (fun u => Relation.ReflTransGen AdjSep w u) (Classical.decPred _) V_sep
  let compVerts : List (Finset (Fin N_v)) := (V_sep.image compOf).toList
  let edgesOf : Finset (Fin N_v) → Finset (Finset (Fin N_v)) :=
    fun W => E_sep.filter (fun e => e ⊆ W)
  let compEdges : List (Finset (Finset (Fin N_v))) := compVerts.map edgesOf

  have hCE_get : ∀ (i : ℕ) (hi : i < compEdges.length),
      compEdges[i]'hi = edgesOf (compVerts[i]'(by simpa [compEdges] using hi)) := by
    intro i hi
    dsimp only [compEdges]
    exact List.getElem_map _

  have hCV_nodup : compVerts.Nodup := Finset.nodup_toList _
  have hEdgeClopen : ∀ {w : Fin N_v}, w ∈ V_sep → ∀ {e : Finset (Fin N_v)}, e ∈ E_sep →
      (∃ u ∈ e, u ∈ compOf w) → e ⊆ compOf w := by
    rintro w _ e he ⟨u, hu_e, hu_W⟩
    intro z hz_e
    have hz_V : z ∈ V_sep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hz_e⟩
    have hPath : Relation.ReflTransGen AdjSep w z :=
      ((hMemClassFilt _ _ _).mp hu_W).2.tail ⟨e, he, hu_e, hz_e⟩
    exact (hMemClassFilt _ _ _).mpr ⟨hz_V, hPath⟩

  have hDisjCompOf : ∀ {w₁ w₂ : Fin N_v}, compOf w₁ ≠ compOf w₂ →
      Disjoint (compOf w₁) (compOf w₂) := by
    intro w₁ w₂ hNe
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hNe
    have hp₁ := ((hMemClassFilt _ _ _).mp hz₁).2
    have hp₂ := ((hMemClassFilt _ _ _).mp hz₂).2
    have h12 : Relation.ReflTransGen AdjSep w₁ w₂ := hp₁.trans (hSymRTG hSymSep hp₂)
    have h21 : Relation.ReflTransGen AdjSep w₂ w₁ := hSymRTG hSymSep h12
    ext u
    rw [hMemClassFilt, hMemClassFilt]
    exact ⟨fun ⟨hu, hp⟩ => ⟨hu, h21.trans hp⟩, fun ⟨hu, hp⟩ => ⟨hu, h12.trans hp⟩⟩

  have hCompVertEq : ∀ {W : Finset (Fin N_v)}, W ∈ compVerts →
      Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ edgesOf W, v ∈ e) = W := by
    intro W hW
    rcases Finset.mem_image.mp (Finset.mem_toList.mp hW) with ⟨w, hw_V, rfl⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he_W, hv_e⟩
      exact (Finset.mem_filter.mp he_W).2 hv_e
    · intro hv_W
      have hv_V : v ∈ V_sep := ((hMemClassFilt _ _ _).mp hv_W).1
      rcases (Finset.mem_filter.mp hv_V).2 with ⟨e, he_sep, hv_e⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨he_sep, hEdgeClopen hw_V he_sep ⟨v, hv_e, hv_W⟩⟩, hv_e⟩

  have hCE_nodup : compEdges.Nodup := by
    refine List.Nodup.map_on ?_ hCV_nodup
    intro W₁ hW₁ W₂ hW₂ hEq
    rw [← hCompVertEq hW₁, ← hCompVertEq hW₂, hEq]

  have hCompProps : ∀ i : Fin compEdges.length,
      let E_i := compEdges[i]
      let V_i := Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ E_i, v ∈ e)
      E_i.Nonempty ∧
      E_i ⊆ E_sep ∧
      E_i ⊆ surf2Edges N_v K ∧
      (∀ e ∈ E_i, e.card = 2) ∧
      (∀ u ∈ V_i, ∀ v ∈ V_i, Relation.ReflTransGen (fun a b => ∃ e ∈ E_i, a ∈ e ∧ b ∈ e) u v) ∧
      (∀ v ∈ V_i, (E_i.filter (fun e => v ∈ e)).card = 2) ∧
      (∀ v ∈ V_i, v ∉ cyc_outer) := by
    intro i
    have hi_cv : i.val < compVerts.length := by simpa [compEdges] using i.isLt
    let W := compVerts[i.val]'hi_cv
    have hW_mem : W ∈ compVerts := List.getElem_mem hi_cv
    have hEi_eq : compEdges[i] = edgesOf W := hCE_get i.val i.isLt
    rcases Finset.mem_image.mp (Finset.mem_toList.mp hW_mem) with ⟨w, hw_V, hw_eq⟩
    have hVi_eq : Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[i], v ∈ e) = W := by
      rw [hEi_eq]
      exact hCompVertEq hW_mem
    have hSubSep : compEdges[i] ⊆ E_sep := by rw [hEi_eq]; exact Finset.filter_subset _ _
    have hNe : (compEdges[i]).Nonempty := by
      rcases (Finset.mem_filter.mp hw_V).2 with ⟨e₀, he₀, hw_e₀⟩
      have hw_W : w ∈ compOf w := (hMemClassFilt _ _ _).mpr ⟨hw_V, .refl⟩
      refine ⟨e₀, ?_⟩
      rw [hEi_eq, ← hw_eq]
      exact Finset.mem_filter.mpr ⟨he₀, hEdgeClopen hw_V he₀ ⟨w, hw_e₀, hw_W⟩⟩
    have hConn_i : ∀ u ∈ W, ∀ v ∈ W,
        Relation.ReflTransGen (fun a b => ∃ e ∈ edgesOf W, a ∈ e ∧ b ∈ e) u v := by
      intro u hu_W v hv_W
      rw [← hw_eq] at hu_W hv_W
      have hp_u := ((hMemClassFilt _ _ _).mp hu_W).2
      have hp_v := ((hMemClassFilt _ _ _).mp hv_W).2
      have huv_sep : Relation.ReflTransGen AdjSep u v :=
        (hSymRTG hSymSep hp_u).trans hp_v
      have hLiftWalk : ∀ {a b : Fin N_v},
          Relation.ReflTransGen AdjSep a b → a ∈ compOf w →
          b ∈ compOf w ∧
          Relation.ReflTransGen (fun x y => ∃ e ∈ edgesOf (compOf w), x ∈ e ∧ y ∈ e) a b := by
        intro a b hab
        induction hab with
        | refl => intro ha; exact ⟨ha, .refl⟩
        | @tail m b _ hstep ih =>
          intro ha
          rcases ih ha with ⟨hm_W, hPath_m⟩
          rcases hstep with ⟨e, he_sep, hm_e, hb_e⟩
          have he_subW : e ⊆ compOf w := hEdgeClopen hw_V he_sep ⟨m, hm_e, hm_W⟩
          exact ⟨he_subW hb_e,
            hPath_m.tail ⟨e, Finset.mem_filter.mpr ⟨he_sep, he_subW⟩, hm_e, hb_e⟩⟩
      rw [← hw_eq]
      exact (hLiftWalk huv_sep hu_W).2
    have hDeg2_i : ∀ v ∈ W, ((edgesOf W).filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_W
      rw [← hw_eq] at hv_W ⊢
      have hv_V : v ∈ V_sep := ((hMemClassFilt _ _ _).mp hv_W).1
      have hFEq : (edgesOf (compOf w)).filter (fun e => v ∈ e) =
          E_sep.filter (fun e => v ∈ e) := by
        ext e
        simp only [edgesOf, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩,
          fun ⟨he_sep, hv_e⟩ => ⟨⟨he_sep, hEdgeClopen hw_V he_sep ⟨v, hv_e, hv_W⟩⟩, hv_e⟩⟩
      rw [hFEq]
      exact hSep_deg2 v hv_V
    refine ⟨hNe, hSubSep, hSubSep.trans hEsep_subK, fun e he => hEsep_card2 e (hSubSep he),
      ?_, ?_, ?_⟩
    · rw [hVi_eq, hEi_eq]
      exact hConn_i
    · rw [hVi_eq, hEi_eq]
      exact hDeg2_i
    · rw [hVi_eq, ← hw_eq]
      intro v hv_W
      exact hVsep_no_out v ((hMemClassFilt _ _ _).mp hv_W).1

  have hCompDisjV : ∀ i j : Fin compEdges.length, i ≠ j →
      Disjoint
        (Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[i], v ∈ e))
        (Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[j], v ∈ e)) := by
    intro i j hij
    have hi_cv : i.val < compVerts.length := by simpa [compEdges] using i.isLt
    have hj_cv : j.val < compVerts.length := by simpa [compEdges] using j.isLt
    have hVi : Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[i], v ∈ e) =
        compVerts[i.val]'hi_cv := by
      rw [show compEdges[i] = edgesOf (compVerts[i.val]'hi_cv) from hCE_get i.val i.isLt]
      exact hCompVertEq (List.getElem_mem hi_cv)
    have hVj : Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[j], v ∈ e) =
        compVerts[j.val]'hj_cv := by
      rw [show compEdges[j] = edgesOf (compVerts[j.val]'hj_cv) from hCE_get j.val j.isLt]
      exact hCompVertEq (List.getElem_mem hj_cv)
    rw [hVi, hVj]
    have hNeW : compVerts[i.val]'hi_cv ≠ compVerts[j.val]'hj_cv := fun hEq =>
      hij (Fin.ext ((hCV_nodup.getElem_inj_iff).mp hEq))
    rcases Finset.mem_image.mp (Finset.mem_toList.mp (List.getElem_mem hi_cv)) with ⟨w₁, _, hw₁⟩
    rcases Finset.mem_image.mp (Finset.mem_toList.mp (List.getElem_mem hj_cv)) with ⟨w₂, _, hw₂⟩
    rw [← hw₁, ← hw₂] at hNeW ⊢
    exact hDisjCompOf hNeW

  have hIndSum : ∀ e : Finset (Fin N_v),
      (if e ∈ E_sep then (1 : ZMod 2) else 0) =
        ∑ i : Fin compEdges.length, (if e ∈ compEdges[i] then (1 : ZMod 2) else 0) := by
    intro e
    by_cases he_sep : e ∈ E_sep
    · rw [if_pos he_sep]
      obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by rw [hEsep_card2 e he_sep]; omega : 0 < e.card)
      have hv_V : v ∈ V_sep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_sep, hv_e⟩
      have hMemCV : compOf v ∈ compVerts :=
        Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨v, hv_V, rfl⟩)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hMemCV
      have hidx_ce : idx < compEdges.length := by simpa [compEdges] using hidx_lt
      let i₀ : Fin compEdges.length := ⟨idx, hidx_ce⟩
      have he_i₀ : e ∈ compEdges[i₀] := by
        rw [show compEdges[i₀] = edgesOf (compVerts[idx]'hidx_lt) from hCE_get idx hidx_ce, hidx_eq]
        exact Finset.mem_filter.mpr
          ⟨he_sep, hEdgeClopen hv_V he_sep ⟨v, hv_e, (hMemClassFilt _ _ _).mpr ⟨hv_V, .refl⟩⟩⟩
      symm
      rw [Finset.sum_eq_single i₀]
      · exact if_pos he_i₀
      · intro i _ hne
        have hne_e : e ∉ compEdges[i] := by
          intro he_i
          exact Finset.disjoint_left.mp (hCompDisjV i i₀ hne)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_i, hv_e⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_i₀, hv_e⟩)
        exact if_neg hne_e
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [if_neg he_sep]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have hne_i : e ∉ compEdges[i] := fun he_i => he_sep ((hCompProps i).2.1 he_i)
      exact if_neg hne_i

  
  
  
  let r : ℕ := compEdges.length
  have hWalkEx : ∀ i : Fin r, ∃ cyc : List (Fin N_v),
      let E_i := compEdges[i]
      let V_i := Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ E_i, v ∈ e)
      3 ≤ cyc.length ∧
      cyc.Nodup ∧
      (∀ v : Fin N_v, v ∈ cyc ↔ v ∈ V_i) ∧
      (∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N_v)) ∈ E_i) :=
    fun i => hWalk N_v compEdges[i] (hCompProps i).1 (hCompProps i).2.2.2.1
      (hCompProps i).2.2.2.2.1 (hCompProps i).2.2.2.2.2.1

  have hDiskEx : ∀ i : Fin r, ∃ c : Finset (Fin N_v) → ZMod 2,
      (∀ e ∈ surf2Edges N_v K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c f else 0) = if e ∈ compEdges[i] then 1 else 0) ∧
      (∀ f ∈ K, (∃ v ∈ cyc_outer, v ∈ f) → c f = 0) ∧
      (let D := K.filter (fun f => decide (c f = 1))
       IsCombDisk2 N_v D ∧ surf2BdryEdges N_v D = compEdges[i]) :=
    fun i => hS2 N_v K cyc_outer compEdges[i] hDisk_K hWalk_K hHom_K
      (hCompProps i).1 (hCompProps i).2.2.1 (hCompProps i).2.2.2.2.1
      (hCompProps i).2.2.2.2.2.1 (hCompProps i).2.2.2.2.2.2

  let cyc_i : Fin r → List (Fin N_v) := fun i => Classical.choose (hWalkEx i)
  have hCycSpec : ∀ i : Fin r,
      3 ≤ (cyc_i i).length ∧
      (cyc_i i).Nodup ∧
      (∀ v : Fin N_v, v ∈ cyc_i i ↔ v ∈ Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[i], v ∈ e)) ∧
      (∀ k : Fin (cyc_i i).length,
        ({(cyc_i i)[k.val]'k.isLt,
          (cyc_i i)[(k.val + 1) % (cyc_i i).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N_v)) ∈ compEdges[i]) :=
    fun i => Classical.choose_spec (hWalkEx i)

  let c_i : Fin r → Finset (Fin N_v) → ZMod 2 := fun i => Classical.choose (hDiskEx i)
  let D_i : Fin r → List (Finset (Fin N_v)) := fun i => K.filter (fun f => decide (c_i i f = 1))
  have hCSpec : ∀ i : Fin r,
      (∀ e ∈ surf2Edges N_v K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c_i i f else 0) = if e ∈ compEdges[i] then 1 else 0) ∧
      (∀ f ∈ K, (∃ v ∈ cyc_outer, v ∈ f) → c_i i f = 0) ∧
      (IsCombDisk2 N_v (D_i i) ∧ surf2BdryEdges N_v (D_i i) = compEdges[i]) :=
    fun i => Classical.choose_spec (hDiskEx i)

  let disks : List (List (Finset (Fin N_v)) × List (Fin N_v)) :=
    (List.finRange r).map (fun i => (D_i i, cyc_i i))

  have hMemDisks : ∀ {dc}, dc ∈ disks ↔ ∃ i : Fin r, dc = (D_i i, cyc_i i) := by
    intro dc
    simp only [disks, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

  
  have hInjDi : Function.Injective (fun i : Fin r => (D_i i).toFinset) := by
    intro i j hEqFin
    dsimp only at hEqFin
    have hc_eq : ∀ f ∈ K.toFinset, c_i i f = c_i j f := by
      intro f hf_Kf
      have hf_K : f ∈ K := List.mem_toFinset.mp hf_Kf
      have hiff1 : c_i i f = 1 ↔ c_i j f = 1 := by
        have hm : f ∈ (D_i i).toFinset ↔ f ∈ (D_i j).toFinset := by rw [hEqFin]
        simpa only [D_i, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hf_K,
          true_and] using hm
      rcases hZ2_01 (c_i i f) with hi0 | hi1 <;> rcases hZ2_01 (c_i j f) with hj0 | hj1
      · rw [hi0, hj0]
      · exfalso; exact zero_ne_one (hi0 ▸ hiff1.mpr hj1)
      · exfalso; exact zero_ne_one (hj0 ▸ hiff1.mp hi1)
      · rw [hi1, hj1]
    have hEdgeEq : compEdges[i] = compEdges[j] := by
      ext e
      constructor
      · intro he_i
        have he_K : e ∈ surf2Edges N_v K := (hCompProps i).2.2.1 he_i
        have h1 := (hCSpec i).1 e he_K
        have h2 := (hCSpec j).1 e he_K
        have hSumEq : (∑ f ∈ K.toFinset, if e ⊆ f then c_i i f else 0) =
            (∑ f ∈ K.toFinset, if e ⊆ f then c_i j f else 0) :=
          Finset.sum_congr rfl fun f hf => by rw [hc_eq f hf]
        rw [hSumEq, h2, if_pos he_i] at h1
        by_contra hne_j
        rw [if_neg hne_j] at h1
        exact zero_ne_one h1
      · intro he_j
        have he_K : e ∈ surf2Edges N_v K := (hCompProps j).2.2.1 he_j
        have h1 := (hCSpec i).1 e he_K
        have h2 := (hCSpec j).1 e he_K
        have hSumEq : (∑ f ∈ K.toFinset, if e ⊆ f then c_i i f else 0) =
            (∑ f ∈ K.toFinset, if e ⊆ f then c_i j f else 0) :=
          Finset.sum_congr rfl fun f hf => by rw [hc_eq f hf]
        rw [hSumEq, h2, if_pos he_j] at h1
        by_contra hne_i
        rw [if_neg hne_i] at h1
        exact one_ne_zero h1
    exact Fin.ext ((hCE_nodup.getElem_inj_iff).mp hEdgeEq)

  have hNodup_disks : (disks.map (fun dc => dc.1.toFinset)).Nodup := by
    dsimp only [disks]
    rw [List.map_map]
    exact List.Nodup.map hInjDi (List.nodup_finRange r)

  
  have hDisksValid : ∀ dc ∈ disks,
      (∀ f ∈ dc.1, f ∈ K) ∧
      IsCombDisk2 N_v dc.1 ∧
      IsBdryCycleWalk2 N_v dc.1 dc.2 ∧
      surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_white ∧
      surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_black := by
    intro dc hdc
    rcases hMemDisks.mp hdc with ⟨i, rfl⟩
    dsimp only
    have hBdryEq_i : surf2BdryEdges N_v (D_i i) = compEdges[i] := (hCSpec i).2.2.2
    have hSubSep_i : compEdges[i] ⊆ E_sep := (hCompProps i).2.1
    refine ⟨fun f hf => (List.mem_filter.mp hf).1, (hCSpec i).2.2.1, ?_, ?_, ?_⟩
    · refine ⟨(hCycSpec i).1, (hCycSpec i).2.1, ?_, ?_⟩
      · intro v
        rw [hBdryEq_i, (hCycSpec i).2.2.1 v]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro k
        rw [hBdryEq_i]
        exact (hCycSpec i).2.2.2 k
    · exact hBdryLiftCarrier N_v (D_i i) tris_white compEdges[i] hBdryEq_i
        fun e he => (hSep_both e (hSubSep_i he)).1
    · exact hBdryLiftCarrier N_v (D_i i) tris_black compEdges[i] hBdryEq_i
        fun e he => (hSep_both e (hSubSep_i he)).2

  
  have hCi_bdryK_zero : ∀ (i : Fin r), ∀ e ∈ surf2BdryEdges N_v K, ∀ f ∈ K, e ⊆ f → c_i i f = 0 := by
    intro i e he_bK f hf_K he_f
    have he_card2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bK).1).2.1
    obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hv_cyc : v ∈ cyc_outer := (hWalk_K.2.2.1 v).mpr ⟨e, he_bK, hv_e⟩
    exact (hCSpec i).2.1 f hf_K ⟨v, hv_cyc, he_f hv_e⟩

  have hPairS3 : ∀ (i j : Fin r), i ≠ j →
      ((D_i i).toFinset ⊆ (D_i j).toFinset ∨
       (D_i j).toFinset ⊆ (D_i i).toFinset ∨
       Disjoint (surf2Carrier N_v (D_i i)) (surf2Carrier N_v (D_i j))) ∧
      ((D_i i).toFinset ⊂ (D_i j).toFinset →
        ∀ v ∈ Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ compEdges[j], v ∈ e),
          ∀ f ∈ K, v ∈ f → f ∉ D_i i) := by
    intro i j hij
    have hRes := hS3 N_v K compEdges[i] compEdges[j] (c_i i) (c_i j)
      hDisk_K hHom_K (hCompProps i).1 (hCompProps j).1
      (hCompProps i).2.2.1 (hCompProps j).2.2.1 (hCompDisjV i j hij)
      (hCompProps i).2.2.2.2.1 (hCompProps j).2.2.2.2.1
      (hCSpec i).1 (hCSpec j).1
      (fun e he f hf hef => ⟨hCi_bdryK_zero i e he f hf hef, hCi_bdryK_zero j e he f hf hef⟩)
    refine ⟨?_, hRes.2⟩
    rcases hRes.1 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hDisjVertsCarrier N_v (D_i i) (D_i j) h3))

  have hLaminar : ∀ dc₁ ∈ disks, ∀ dc₂ ∈ disks,
      dc₁.1.toFinset ⊆ dc₂.1.toFinset ∨
      dc₂.1.toFinset ⊆ dc₁.1.toFinset ∨
      Disjoint (surf2Carrier N_v dc₁.1) (surf2Carrier N_v dc₂.1) := by
    intro dc₁ hdc₁ dc₂ hdc₂
    rcases hMemDisks.mp hdc₁ with ⟨i, rfl⟩
    rcases hMemDisks.mp hdc₂ with ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij; exact Or.inl Finset.Subset.rfl
    · exact (hPairS3 i j hij).1

  
  have hDepthParity : ∀ f ∈ K,
      (if f ∈ tris_black then (1 : ZMod 2) else 0) = ∑ i : Fin r, c_i i f := by
    refine hD2Inj N_v K hDisk_K hHom_K
      (fun f => if f ∈ tris_black then 1 else 0)
      (fun f => ∑ i : Fin r, c_i i f) ?_
    intro e he_K
    rw [hBdry1B e he_K, hIndSum e]
    have hPush : ∀ f ∈ K.toFinset,
        (if e ⊆ f then (∑ i : Fin r, c_i i f) else 0) =
          ∑ i : Fin r, (if e ⊆ f then c_i i f else 0) := by
      intro f _
      by_cases hef : e ⊆ f <;> simp [hef]
    rw [Finset.sum_congr rfl hPush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((hCSpec i).1 e he_K).symm

  
  let maxOf : List (List (Finset (Fin N_v)) × List (Fin N_v)) →
      List (List (Finset (Fin N_v)) × List (Fin N_v)) :=
    fun L => L.filter (fun dc => decide (∀ dc' ∈ L, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))

  have hMaxDom : ∀ (L : List (List (Finset (Fin N_v)) × List (Fin N_v))) {dc₀},
      dc₀ ∈ L → ∃ dc_m ∈ maxOf L, dc₀.1.toFinset ⊆ dc_m.1.toFinset := by
    intro L dc₀ hdc₀
    let U := L.toFinset.filter (fun dc => dc₀.1.toFinset ⊆ dc.1.toFinset)
    have hU_ne : U.Nonempty :=
      ⟨dc₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdc₀, Finset.Subset.rfl⟩⟩
    obtain ⟨dc_m, hdc_mU, hMaxCard⟩ :=
      Finset.exists_max_image U (fun dc => dc.1.toFinset.card) hU_ne
    rcases Finset.mem_filter.mp hdc_mU with ⟨hdc_mL_fin, hSub₀⟩
    have hdc_mL : dc_m ∈ L := List.mem_toFinset.mp hdc_mL_fin
    have hNoStrict : ∀ dc' ∈ L, ¬ (dc_m.1.toFinset ⊂ dc'.1.toFinset) := by
      intro dc' hdc' hss
      have hdc'_U : dc' ∈ U :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hdc', hSub₀.trans hss.1⟩
      have hle := hMaxCard dc' hdc'_U
      have hlt := Finset.card_lt_card hss
      omega
    exact ⟨dc_m, List.mem_filter.mpr ⟨hdc_mL, decide_eq_true hNoStrict⟩, hSub₀⟩

  have hMaxDisj : ∀ (L : List (List (Finset (Fin N_v)) × List (Fin N_v))),
      (L.map (fun dc => dc.1.toFinset)).Nodup →
      (∀ dc ∈ L, dc ∈ disks) →
      ∀ a b : Fin (maxOf L).length, a ≠ b →
        Disjoint (surf2Carrier N_v (maxOf L)[a].1) (surf2Carrier N_v (maxOf L)[b].1) := by
    intro L hLNodup hLSub a b hab
    let M_L := maxOf L
    have hMNodup : (M_L.map (fun dc => dc.1.toFinset)).Nodup :=
      hLNodup.sublist (List.filter_sublist.map _)
    have ha_mem : M_L[a] ∈ M_L := List.getElem_mem a.isLt
    have hb_mem : M_L[b] ∈ M_L := List.getElem_mem b.isLt
    rcases List.mem_filter.mp ha_mem with ⟨ha_L, ha_max_dec⟩
    rcases List.mem_filter.mp hb_mem with ⟨hb_L, hb_max_dec⟩
    have ha_max := of_decide_eq_true ha_max_dec
    have hb_max := of_decide_eq_true hb_max_dec
    have hNeFin : M_L[a].1.toFinset ≠ M_L[b].1.toFinset := by
      intro hEq
      have ha_m : a.val < (M_L.map (fun dc => dc.1.toFinset)).length := by
        rw [List.length_map]; exact a.isLt
      have hb_m : b.val < (M_L.map (fun dc => dc.1.toFinset)).length := by
        rw [List.length_map]; exact b.isLt
      have hMapEq : (M_L.map (fun dc => dc.1.toFinset))[a.val]'ha_m =
          (M_L.map (fun dc => dc.1.toFinset))[b.val]'hb_m := by
        simpa using hEq
      exact hab (Fin.ext ((hMNodup.getElem_inj_iff).mp hMapEq))
    rcases hLaminar M_L[a] (hLSub _ ha_L) M_L[b] (hLSub _ hb_L) with hSub1 | hSub2 | hDisj
    · exact absurd (ssubset_of_subset_of_ne hSub1 hNeFin) (ha_max M_L[b] hb_L)
    · exact absurd (ssubset_of_subset_of_ne hSub2 hNeFin.symm) (hb_max M_L[a] ha_L)
    · exact hDisj

  have hRemUnion : ∀ (B_list : List (Finset (Fin N_v)))
      (M_L : List (List (Finset (Fin N_v)) × List (Fin N_v))),
      (∀ dc ∈ M_L, ∀ f ∈ dc.1, f ∈ B_list) →
      let tris_rem := B_list.filter (fun f => decide (∀ dc ∈ M_L, f ∉ dc.1))
      surf2Carrier N_v B_list =
        surf2Carrier N_v tris_rem ∪ (⋃ dc ∈ M_L, surf2Carrier N_v dc.1) := by
    intro B_list M_L hSubB tris_rem
    ext w
    constructor
    · rintro ⟨f, hf_B, hw⟩
      by_cases hall : ∀ dc ∈ M_L, f ∉ dc.1
      · exact Or.inl ⟨f, List.mem_filter.mpr ⟨hf_B, decide_eq_true hall⟩, hw⟩
      · push_neg at hall
        rcases hall with ⟨dc, hdc_M, hf_dc⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨dc, hdc_M, ⟨f, hf_dc, hw⟩⟩)
    · rintro (⟨f, hf_rem, hw⟩ | hw_U)
      · exact ⟨f, (List.mem_filter.mp hf_rem).1, hw⟩
      · rcases Set.mem_iUnion₂.mp hw_U with ⟨dc, hdc_M, ⟨f, hf_dc, hw⟩⟩
        exact ⟨f, hSubB dc hdc_M f hf_dc, hw⟩

  have hRemCutBdry : ∀ (B_list : List (Finset (Fin N_v)))
      (M_L : List (List (Finset (Fin N_v)) × List (Fin N_v))),
      (∀ f ∈ B_list, f ∈ K) →
      (∀ dc ∈ M_L, dc ∈ disks) →
      let tris_rem := B_list.filter (fun f => decide (∀ dc ∈ M_L, f ∉ dc.1))
      ∀ dc ∈ M_L,
        surf2Carrier N_v tris_rem ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1 := by
    intro B_list M_L hB_K hM_disks tris_rem dc hdc_M
    rcases hMemDisks.mp (hM_disks dc hdc_M) with ⟨i, rfl⟩
    refine hCutBdrySupport N_v K tris_rem compEdges[i] (c_i i)
      hDisk_K hHom_K (hCSpec i).1 (hCSpec i).2.2.2 ?_
    intro f hf_rem
    rcases List.mem_filter.mp hf_rem with ⟨hf_B, hall_dec⟩
    exact ⟨hB_K f hf_B, of_decide_eq_true hall_dec (D_i i, cyc_i i) hdc_M⟩

  
  have hConj4 :
      let maxRoots := disks.filter (fun dc =>
        decide (∀ dc' ∈ disks, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
      let tris_root := K.filter (fun f =>
        decide (∀ dc ∈ maxRoots, f ∉ dc.1))
      (∀ f ∈ tris_root, f ∈ tris_white) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, polyCycleLoop cyc_outer t ∈ surf2Carrier N_v tris_root) ∧
      surf2Carrier N_v K =
        surf2Carrier N_v tris_root ∪ (⋃ dc ∈ maxRoots, surf2Carrier N_v dc.1) ∧
      (∀ i j : Fin maxRoots.length, i ≠ j →
        Disjoint (surf2Carrier N_v maxRoots[i].1) (surf2Carrier N_v maxRoots[j].1)) ∧
      (∀ dc ∈ maxRoots,
        surf2Carrier N_v tris_root ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1) := by
    let maxRoots := maxOf disks
    let tris_root := K.filter (fun f => decide (∀ dc ∈ maxRoots, f ∉ dc.1))
    refine ⟨?_, ?_,
      hRemUnion K maxRoots (fun dc hdc => (hDisksValid dc (List.mem_filter.mp hdc).1).1),
      hMaxDisj disks hNodup_disks (fun _ h => h),
      hRemCutBdry K maxRoots (fun _ h => h) (fun _ h => (List.mem_filter.mp h).1)⟩
    · intro f hf_root
      rcases List.mem_filter.mp hf_root with ⟨hf_K, hall_dec⟩
      have hall := of_decide_eq_true hall_dec
      have hAllCi0 : ∀ i : Fin r, c_i i f = 0 := by
        intro i
        obtain ⟨dc_m, hdc_m, hSub_m⟩ := hMaxDom disks (hMemDisks.mpr ⟨i, rfl⟩)
        have hf_nm : f ∉ dc_m.1 := hall dc_m hdc_m
        have hf_nDi : f ∉ D_i i := fun hf_Di =>
          hf_nm (List.mem_toFinset.mp (hSub_m (List.mem_toFinset.mpr hf_Di)))
        rcases hZ2_01 (c_i i f) with h0 | h1
        · exact h0
        · exact absurd (List.mem_filter.mpr ⟨hf_K, decide_eq_true h1⟩) hf_nDi
      have hParity := hDepthParity f hf_K
      rw [Finset.sum_eq_zero (fun i _ => hAllCi0 i)] at hParity
      have hf_nB : f ∉ tris_black := fun hb => by simp [hb] at hParity
      rcases List.mem_append.mp hf_K with hfw | hfb
      · exact hfw
      · exact absurd hfb hf_nB
    · intro t _
      refine hPolyLoopMem N_v cyc_outer tris_root hWalk_K.1 (fun k => ?_) t
      have he_bK := hWalk_K.2.2.2 k
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bK).1).2 with ⟨_, f_k, hfk_K, he_fk⟩
      have hvk_cyc : cyc_outer[k.val]'k.isLt ∈ cyc_outer := List.getElem_mem k.isLt
      have hvk_fk : cyc_outer[k.val]'k.isLt ∈ f_k :=
        he_fk (Finset.mem_insert_self _ _)
      have hfk_no_root : ∀ dc ∈ maxRoots, f_k ∉ dc.1 := by
        intro dc hdc hf_dc
        rcases hMemDisks.mp (List.mem_filter.mp hdc).1 with ⟨i, rfl⟩
        have hc1 : c_i i f_k = 1 := of_decide_eq_true (List.mem_filter.mp hf_dc).2
        have hc0 := (hCSpec i).2.1 f_k hfk_K ⟨_, hvk_cyc, hvk_fk⟩
        rw [hc1] at hc0
        exact one_ne_zero hc0
      exact ⟨f_k, List.mem_filter.mpr ⟨hfk_K, decide_eq_true hfk_no_root⟩, he_fk⟩

  
  have hConj5 : ∀ dc_star ∈ disks,
      let strictSubs := disks.filter (fun dc =>
        decide (dc.1.toFinset ⊂ dc_star.1.toFinset))
      let children := strictSubs.filter (fun dc =>
        decide (∀ dc' ∈ strictSubs, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
      let tris_A := dc_star.1.filter (fun f =>
        decide (∀ dc ∈ children, f ∉ dc.1))
      ((∀ f ∈ tris_A, f ∈ tris_white) ∨ (∀ f ∈ tris_A, f ∈ tris_black)) ∧
      surf2BdryCarrier N_v dc_star.1 ⊆ surf2Carrier N_v tris_A ∧
      surf2Carrier N_v dc_star.1 =
        surf2Carrier N_v tris_A ∪ (⋃ dc ∈ children, surf2Carrier N_v dc.1) ∧
      (∀ i j : Fin children.length, i ≠ j →
        Disjoint (surf2Carrier N_v children[i].1) (surf2Carrier N_v children[j].1)) ∧
      (∀ dc ∈ children,
        surf2Carrier N_v tris_A ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1) := by
    intro dc_star hdc_star
    rcases hMemDisks.mp hdc_star with ⟨i_s, rfl⟩
    let strictSubs := disks.filter (fun dc =>
      decide (dc.1.toFinset ⊂ (D_i i_s).toFinset))
    let children := maxOf strictSubs
    let tris_A := (D_i i_s).filter (fun f => decide (∀ dc ∈ children, f ∉ dc.1))
    have hSub_ss_disks : ∀ dc ∈ strictSubs, dc ∈ disks := fun _ h => (List.mem_filter.mp h).1
    have hNodup_ss : (strictSubs.map (fun dc => dc.1.toFinset)).Nodup :=
      hNodup_disks.sublist (List.filter_sublist.map _)
    have hChild_sub_star : ∀ dc ∈ children, ∀ f ∈ dc.1, f ∈ D_i i_s := by
      intro dc hdc f hf_dc
      have hdc_ss : dc ∈ strictSubs := (List.mem_filter.mp hdc).1
      have hss : dc.1.toFinset ⊂ (D_i i_s).toFinset :=
        of_decide_eq_true (List.mem_filter.mp hdc_ss).2
      exact List.mem_toFinset.mp (hss.1 (List.mem_toFinset.mpr hf_dc))
    refine ⟨?_, ?_,
      hRemUnion (D_i i_s) children hChild_sub_star,
      hMaxDisj strictSubs hNodup_ss hSub_ss_disks,
      hRemCutBdry (D_i i_s) children (fun _ hf => (List.mem_filter.mp hf).1)
        (fun _ hdc => hSub_ss_disks _ (List.mem_filter.mp hdc).1)⟩
    · 
      let γ_s : ZMod 2 := ∑ i : Fin r, if (D_i i_s).toFinset ⊆ (D_i i).toFinset then 1 else 0
      have hConstIndB : ∀ f ∈ tris_A, (if f ∈ tris_black then (1 : ZMod 2) else 0) = γ_s := by
        intro f hf_A
        rcases List.mem_filter.mp hf_A with ⟨hf_Dis, hall_dec⟩
        have hall := of_decide_eq_true hall_dec
        have hf_K : f ∈ K := (List.mem_filter.mp hf_Dis).1
        have hf_card3 : f.card = 3 := hDisk_K.2.2.1 f hf_K
        rw [hDepthParity f hf_K]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hSub_i : (D_i i_s).toFinset ⊆ (D_i i).toFinset
        · simp only [hSub_i, ↓reduceIte]
          have hf_Di : f ∈ D_i i :=
            List.mem_toFinset.mp (hSub_i (List.mem_toFinset.mpr hf_Dis))
          exact of_decide_eq_true (List.mem_filter.mp hf_Di).2
        · simp only [hSub_i, ↓reduceIte]
          rcases hZ2_01 (c_i i f) with h0 | h1
          · exact h0
          · exfalso
            have hf_Di : f ∈ D_i i := List.mem_filter.mpr ⟨hf_K, decide_eq_true h1⟩
            have hNotDisj := hSharedTriNotDisj N_v (D_i i_s) (D_i i) f hf_card3 hf_Dis hf_Di
            have hTri := hLaminar (D_i i_s, cyc_i i_s) (hMemDisks.mpr ⟨i_s, rfl⟩)
              (D_i i, cyc_i i) (hMemDisks.mpr ⟨i, rfl⟩)
            have hSub_rev : (D_i i).toFinset ⊆ (D_i i_s).toFinset := by
              rcases hTri with hA | hB | hC
              · exact absurd hA hSub_i
              · exact hB
              · exact absurd hC hNotDisj
            have hNeFin : (D_i i).toFinset ≠ (D_i i_s).toFinset := fun hEq =>
              hSub_i (hEq ▸ Finset.Subset.rfl)
            have hss_i : (D_i i).toFinset ⊂ (D_i i_s).toFinset :=
              ssubset_of_subset_of_ne hSub_rev hNeFin
            have hi_ss : (D_i i, cyc_i i) ∈ strictSubs :=
              List.mem_filter.mpr ⟨hMemDisks.mpr ⟨i, rfl⟩, decide_eq_true hss_i⟩
            obtain ⟨dc_c, hdc_c, hSub_c⟩ := hMaxDom strictSubs hi_ss
            exact hall dc_c hdc_c
              (List.mem_toFinset.mp (hSub_c (List.mem_toFinset.mpr hf_Di)))
      rcases hZ2_01 γ_s with hγ0 | hγ1
      · refine Or.inl fun f hf_A => ?_
        have hf_K : f ∈ K := (List.mem_filter.mp (List.mem_filter.mp hf_A).1).1
        have h0 := (hConstIndB f hf_A).trans hγ0
        have hfnB : f ∉ tris_black := fun hb => by simp [hb] at h0
        rcases List.mem_append.mp hf_K with hfw | hfb
        · exact hfw
        · exact absurd hfb hfnB
      · refine Or.inr fun f hf_A => ?_
        have h1 := (hConstIndB f hf_A).trans hγ1
        by_contra hfnB
        simp [hfnB] at h1
    · 
      have hBdryEq_s : surf2BdryEdges N_v (D_i i_s) = compEdges[i_s] := (hCSpec i_s).2.2.2
      refine hBdryLiftCarrier N_v (D_i i_s) tris_A compEdges[i_s] hBdryEq_s fun e he_is => ?_
      have he_bD : e ∈ surf2BdryEdges N_v (D_i i_s) := hBdryEq_s.symm ▸ he_is
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bD).1).2 with ⟨hcard2, f_e, hfe_Dis, he_fe⟩
      obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hv_Vis : v ∈ Finset.univ.filter (fun u : Fin N_v => ∃ e' ∈ compEdges[i_s], u ∈ e') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he_is, hv_e⟩
      have hfe_K : f_e ∈ K := (List.mem_filter.mp hfe_Dis).1
      have hfe_no_child : ∀ dc ∈ children, f_e ∉ dc.1 := by
        intro dc hdc
        have hdc_ss : dc ∈ strictSubs := (List.mem_filter.mp hdc).1
        have hss : dc.1.toFinset ⊂ (D_i i_s).toFinset :=
          of_decide_eq_true (List.mem_filter.mp hdc_ss).2
        rcases hMemDisks.mp (hSub_ss_disks dc hdc_ss) with ⟨j, rfl⟩
        have hj_ne : j ≠ i_s := fun hEq => by subst hEq; exact irrefl _ hss
        exact (hPairS3 j i_s hj_ne).2 hss v hv_Vis f_e hfe_K (he_fe hv_e)
      exact ⟨f_e, List.mem_filter.mpr ⟨hfe_Dis, decide_eq_true hfe_no_child⟩, he_fe⟩

  exact ⟨disks, hNodup_disks, hDisksValid, hLaminar, hConj4, hConj5⟩


theorem pecs_grid_bicolor_separator_disks : ∀ (G : ℕ), 1 ≤ G → ∀ (col : GridVert G → Bool),
      (∀ u : GridVert G, isGridBdryVert G u → col u = true) →
      ∃ (N_v : ℕ)
        (geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_white tris_black : List (Finset (Fin N_v)))
        (cyc_outer : List (Fin N_v))
        (disks : List (List (Finset (Fin N_v)) × List (Fin N_v))),
        IsCombDisk2 N_v (tris_white ++ tris_black) ∧
        IsBdryCycleWalk2 N_v (tris_white ++ tris_black) cyc_outer ∧
        (disks.map (fun dc => dc.1.toFinset)).Nodup ∧
        Set.MapsTo geom2D (surf2Carrier N_v (tris_white ++ tris_black)) (closedSquare2 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, geom2D (polyCycleLoop cyc_outer t) = sqPerimParam 1 (8 * t)) ∧
        (∀ f ∈ tris_white, ∃ u : GridVert G, col u = true ∧
          ∀ w ∈ simplexCarrier N_v f,
            |(geom2D w).1 - (-1 + (u.1.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) ∧
            |(geom2D w).2 - (-1 + (u.2.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ)) ∧
        (∀ f ∈ tris_black, ∃ u : GridVert G, col u = false ∧
          ∀ w ∈ simplexCarrier N_v f,
            |(geom2D w).1 - (-1 + (u.1.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) ∧
            |(geom2D w).2 - (-1 + (u.2.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ)) ∧
        (∀ dc ∈ disks,
          (∀ f ∈ dc.1, f ∈ tris_white ++ tris_black) ∧
          IsCombDisk2 N_v dc.1 ∧
          IsBdryCycleWalk2 N_v dc.1 dc.2 ∧
          surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_white ∧
          surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_black) ∧
        (∀ dc₁ ∈ disks, ∀ dc₂ ∈ disks,
          dc₁.1.toFinset ⊆ dc₂.1.toFinset ∨
          dc₂.1.toFinset ⊆ dc₁.1.toFinset ∨
          Disjoint (surf2Carrier N_v dc₁.1) (surf2Carrier N_v dc₂.1)) ∧
        (let maxRoots := disks.filter (fun dc =>
            decide (∀ dc' ∈ disks, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
         let tris_root := (tris_white ++ tris_black).filter (fun f =>
            decide (∀ dc ∈ maxRoots, f ∉ dc.1))
         (∀ f ∈ tris_root, f ∈ tris_white) ∧
         (∀ t ∈ Set.Icc (0 : ℝ) 1, polyCycleLoop cyc_outer t ∈ surf2Carrier N_v tris_root) ∧
         surf2Carrier N_v (tris_white ++ tris_black) =
           surf2Carrier N_v tris_root ∪ (⋃ dc ∈ maxRoots, surf2Carrier N_v dc.1) ∧
         (∀ i j : Fin maxRoots.length, i ≠ j →
           Disjoint (surf2Carrier N_v maxRoots[i].1) (surf2Carrier N_v maxRoots[j].1)) ∧
         (∀ dc ∈ maxRoots,
           surf2Carrier N_v tris_root ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) ∧
        (∀ dc_star ∈ disks,
          let strictSubs := disks.filter (fun dc =>
            decide (dc.1.toFinset ⊂ dc_star.1.toFinset))
          let children := strictSubs.filter (fun dc =>
            decide (∀ dc' ∈ strictSubs, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
          let tris_A := dc_star.1.filter (fun f =>
            decide (∀ dc ∈ children, f ∉ dc.1))
          ((∀ f ∈ tris_A, f ∈ tris_white) ∨ (∀ f ∈ tris_A, f ∈ tris_black)) ∧
          surf2BdryCarrier N_v dc_star.1 ⊆ surf2Carrier N_v tris_A ∧
          surf2Carrier N_v dc_star.1 =
            surf2Carrier N_v tris_A ∪ (⋃ dc ∈ children, surf2Carrier N_v dc.1) ∧
          (∀ i j : Fin children.length, i ≠ j →
            Disjoint (surf2Carrier N_v children[i].1) (surf2Carrier N_v children[j].1)) ∧
          (∀ dc ∈ children,
            surf2Carrier N_v tris_A ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) :=
by
  intro G hG col hPerim
  obtain ⟨N₀, vGrid, uOf, pos₀, tris₀, cyc₀, _hu_left, hv_right, hpos₀_val,
    hDisk₀, hWalk₀, hCyc₀_bdry, hPerim_loop, hCell₀⟩ :=
    pecs_kuhn_grid0_comb_disk2_and_perim G hG
  let vCol : Fin N₀ → Bool := fun x => col (uOf x)
  have hVCol_cyc : ∀ x ∈ cyc₀, vCol x = true := by
    intro x hx
    exact hPerim (uOf x) (hCyc₀_bdry x hx)
  have hHom₁ : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris → Surf2DiskF2BoundingAndLinkConst N tris :=
    fun N tris h => (comb_disk2_f2_homology_and_bdry_spec N tris h).1
  obtain ⟨N_v, emb, geom2D, tris_white, tris_black,
    hGeom_emb, hDisk_K, hWalk_K, hMaps_sq, hWhite_cell, hBlack_cell,
    hDisj_wb, hOuter_no_b, hSep_both, hNonSep_mono, hSep_deg2⟩ :=
    pecs_bicolor_disk_midpoint_subdiv pecs_comb_disk2_interior_edge_subdiv hHom₁
      N₀ tris₀ cyc₀ vCol pos₀ (1 / (G : ℝ)) hDisk₀ hWalk₀ hVCol_cyc hCell₀
  let cyc_outer : List (Fin N_v) := cyc₀.map emb
  have hC5 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      geom2D (polyCycleLoop cyc_outer t) = sqPerimParam 1 (8 * t) :=
    hPerim_loop N_v emb geom2D hGeom_emb
  have hC6 : ∀ f ∈ tris_white, ∃ u : GridVert G, col u = true ∧
      ∀ w ∈ simplexCarrier N_v f,
        |(geom2D w).1 - (-1 + (u.1.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) ∧
        |(geom2D w).2 - (-1 + (u.2.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) := by
    intro f hf
    obtain ⟨x₀, hx₀_col, hx₀_bd⟩ := hWhite_cell f hf
    refine ⟨uOf x₀, hx₀_col, ?_⟩
    have hpos_eq : pos₀ x₀ =
        (-1 + ((uOf x₀).1.val : ℝ) / (G : ℝ), -1 + ((uOf x₀).2.val : ℝ) / (G : ℝ)) := by
      calc pos₀ x₀ = pos₀ (vGrid (uOf x₀)) := by rw [hv_right x₀]
        _ = (-1 + ((uOf x₀).1.val : ℝ) / (G : ℝ), -1 + ((uOf x₀).2.val : ℝ) / (G : ℝ)) :=
          hpos₀_val (uOf x₀)
    intro w hw
    simpa only [hpos_eq] using hx₀_bd w hw
  have hC7 : ∀ f ∈ tris_black, ∃ u : GridVert G, col u = false ∧
      ∀ w ∈ simplexCarrier N_v f,
        |(geom2D w).1 - (-1 + (u.1.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) ∧
        |(geom2D w).2 - (-1 + (u.2.val : ℝ) / (G : ℝ))| ≤ 1 / (G : ℝ) := by
    intro f hf
    obtain ⟨x₀, hx₀_col, hx₀_bd⟩ := hBlack_cell f hf
    refine ⟨uOf x₀, hx₀_col, ?_⟩
    have hpos_eq : pos₀ x₀ =
        (-1 + ((uOf x₀).1.val : ℝ) / (G : ℝ), -1 + ((uOf x₀).2.val : ℝ) / (G : ℝ)) := by
      calc pos₀ x₀ = pos₀ (vGrid (uOf x₀)) := by rw [hv_right x₀]
        _ = (-1 + ((uOf x₀).1.val : ℝ) / (G : ℝ), -1 + ((uOf x₀).2.val : ℝ) / (G : ℝ)) :=
          hpos₀_val (uOf x₀)
    intro w hw
    simpa only [hpos_eq] using hx₀_bd w hw
  obtain ⟨disks, hNodup_d, hDisks_p, hLam_p, hRoot_p, hChild_p⟩ :=
    pecs_bicolor_disk_zmod2_laminar_hierarchy hHom₁ pecs_two_regular_graph_cycle_walk
      N_v tris_white tris_black cyc_outer hDisk_K hWalk_K
      hDisj_wb hOuter_no_b hSep_both hNonSep_mono hSep_deg2
  exact ⟨N_v, geom2D, tris_white, tris_black, cyc_outer, disks,
    hDisk_K, hWalk_K, hNodup_d, hMaps_sq, hC5, hC6, hC7,
    hDisks_p, hLam_p, hRoot_p, hChild_p⟩


theorem pecs_laminar_disks_extract_collar_loop : CombDisk2SquareParamProp →
    PECSPunctured2SphereContractibleProp →
    (∀ S : PBTCCombSurf2,
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j₀ : Fin m)
      (α₀ : ℝ → (Fin (S_fam j₀).n → ℝ))
      (N_v : ℕ)
      (tris_white tris_black : List (Finset (Fin N_v)))
      (cyc_outer : List (Fin N_v))
      (disks : List (List (Finset (Fin N_v)) × List (Fin N_v)))
      (D_simp : (Fin N_v → ℝ) → (Fin N.n → ℝ)),
      let X_shell := {w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out}
      let O_bic := ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
      ContinuousOn α₀ (Set.Icc (0 : ℝ) 1) →
      α₀ 0 = α₀ 1 →
      Set.MapsTo α₀ (Set.Icc (0 : ℝ) 1) (S_fam j₀).carrier →
      ¬ IsZHNullhomotopicLoopIn (S_fam j₀).carrier α₀ →
      IsCombDisk2 N_v (tris_white ++ tris_black) →
      IsBdryCycleWalk2 N_v (tris_white ++ tris_black) cyc_outer →
      (disks.map (fun dc => dc.1.toFinset)).Nodup →
      (∀ dc ∈ disks,
        (∀ f ∈ dc.1, f ∈ tris_white ++ tris_black) ∧
        IsCombDisk2 N_v dc.1 ∧
        IsBdryCycleWalk2 N_v dc.1 dc.2 ∧
        surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_white ∧
        surf2BdryCarrier N_v dc.1 ⊆ surf2Carrier N_v tris_black) →
      (let maxRoots := disks.filter (fun dc =>
          decide (∀ dc' ∈ disks, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
       let tris_root := (tris_white ++ tris_black).filter (fun f =>
          decide (∀ dc ∈ maxRoots, f ∉ dc.1))
       (∀ f ∈ tris_root, f ∈ tris_white) ∧
       (∀ t ∈ Set.Icc (0 : ℝ) 1, polyCycleLoop cyc_outer t ∈ surf2Carrier N_v tris_root) ∧
       surf2Carrier N_v (tris_white ++ tris_black) =
         surf2Carrier N_v tris_root ∪ (⋃ dc ∈ maxRoots, surf2Carrier N_v dc.1) ∧
       (∀ i j : Fin maxRoots.length, i ≠ j →
         Disjoint (surf2Carrier N_v maxRoots[i].1) (surf2Carrier N_v maxRoots[j].1)) ∧
       (∀ dc ∈ maxRoots,
         surf2Carrier N_v tris_root ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) →
      (∀ dc_star ∈ disks,
        let strictSubs := disks.filter (fun dc =>
          decide (dc.1.toFinset ⊂ dc_star.1.toFinset))
        let children := strictSubs.filter (fun dc =>
          decide (∀ dc' ∈ strictSubs, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
        let tris_A := dc_star.1.filter (fun f =>
          decide (∀ dc ∈ children, f ∉ dc.1))
        ((∀ f ∈ tris_A, f ∈ tris_white) ∨ (∀ f ∈ tris_A, f ∈ tris_black)) ∧
        surf2BdryCarrier N_v dc_star.1 ⊆ surf2Carrier N_v tris_A ∧
        surf2Carrier N_v dc_star.1 =
          surf2Carrier N_v tris_A ∪ (⋃ dc ∈ children, surf2Carrier N_v dc.1) ∧
        (∀ i j : Fin children.length, i ≠ j →
          Disjoint (surf2Carrier N_v children[i].1) (surf2Carrier N_v children[j].1)) ∧
        (∀ dc ∈ children,
          surf2Carrier N_v tris_A ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1)) →
      ContinuousOn D_simp (surf2Carrier N_v (tris_white ++ tris_black)) →
      Set.MapsTo D_simp (surf2Carrier N_v (tris_white ++ tris_black)) X_shell →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, D_simp (polyCycleLoop cyc_outer t) = bic_fam j₀ (α₀ t, 3 / 2)) →
      Set.MapsTo D_simp (surf2Carrier N_v tris_white) (X_shell \ O_bic) →
      Set.MapsTo D_simp (surf2Carrier N_v tris_black)
        (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2)) →
      ∃ (j_a : Fin m) (σ : ℝ) (γ₀ : ℝ → (Fin N.n → ℝ)),
        (σ = -1 ∨ σ = 1) ∧
        0 < pecsSurfCompMu (S_fam j_a) ∧
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
        γ₀ 0 = γ₀ 1 ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) ∧
        ¬ IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) γ₀ ∧
        IsZHNullhomotopicLoopIn (X_shell \ O_bic) γ₀ :=
by
  intro hDiskParam hSphereContr hEulerLe2
    N B_in B_out m S_fam ι_fam bic_fam U_in U_out u_N c_in c_out j₀ α₀
    N_v tris_white tris_black cyc_outer disks D_simp
    X_shell O_bic
    hSep hBicShell
    hCont_α₀ hPer_α₀ hMaps_α₀ hNotNull_α₀
    hDisk_wb hWalk_wb _hNodup_disks hDisks_props hRoot_props hChild_props
    hCont_Dsimp _hMaps_Dsimp hOuter_Dsimp hWhite_Dsimp hBlack_Dsimp

  let B_open2 : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2)
  let S0_all : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)})

  
  have hQuotCont : ∀ {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      [TopologicalSpace γ] {Q : Set α} {q : α → β} {h : α → γ} {g : β → γ},
      IsCompact Q → IsClosed Q → ContinuousOn q Q → ContinuousOn h Q →
      (∀ a ∈ Q, g (q a) = h a) → ContinuousOn g (q '' Q) := by
    intro α β γ _ _ _ _ Q q h g hCompQ hClosedQ hCont_q hCont_h hEq
    rw [continuousOn_iff_isClosed]
    intro C hClosedC
    refine ⟨q '' (Q ∩ h ⁻¹' C), ?_, ?_⟩
    · have hClosedPre : IsClosed (Q ∩ h ⁻¹' C) :=
        hCont_h.preimage_isClosed_of_isClosed hClosedQ hClosedC
      exact ((hCompQ.of_isClosed_subset hClosedPre Set.inter_subset_left).image_of_continuousOn
        (hCont_q.mono Set.inter_subset_left)).isClosed
    · ext b
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hbC, a, haQ, rfl⟩
        refine ⟨⟨a, ⟨haQ, ?_⟩, rfl⟩, a, haQ, rfl⟩
        rwa [← hEq a haQ]
      · rintro ⟨⟨a, ⟨haQ, haC⟩, rfl⟩, _⟩
        rw [hEq a haQ]
        exact ⟨haC, a, haQ, rfl⟩

  have hCompSimp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (simplexCarrier n s) := by
    intro n s
    have hSub : simplexCarrier n s ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ k : Fin n, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hClosed : IsClosed (simplexCarrier n s) := by
      have hEq : simplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp [simplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hClosed hSub

  have hCompSurf2 : ∀ (n : ℕ) (tris : List (Finset (Fin n))), IsCompact (surf2Carrier n tris) := by
    intro n tris
    have hEq : surf2Carrier n tris = ⋃ k : Fin tris.length, simplexCarrier n tris[k] := by
      ext w
      simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_iff_getElem]
      constructor
      · rintro ⟨f, ⟨k, hk, rfl⟩, hw⟩
        exact ⟨⟨k, hk⟩, hw⟩
      · rintro ⟨⟨k, hk⟩, hw⟩
        exact ⟨tris[k], ⟨k, hk, rfl⟩, hw⟩
    rw [hEq]
    exact isCompact_iUnion fun k => hCompSimp n tris[k]

  have hCompSurfCarrier : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    have hEq : S.carrier = ⋃ k : Fin S.tris.length, simplexCarrier S.n (pbtcTriFinset S.tris[k]) := by
      ext w
      simp only [PBTCCombSurf2.carrier, zhSimplexCarrier, simplexCarrier,
        Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_iff_getElem]
      constructor
      · rintro ⟨f, ⟨k, hk, rfl⟩, hw⟩
        exact ⟨⟨k, hk⟩, hw⟩
      · rintro ⟨⟨k, hk⟩, hw⟩
        exact ⟨S.tris[k], ⟨k, hk, rfl⟩, hw⟩
    rw [hEq]
    exact isCompact_iUnion fun k => hCompSimp S.n (pbtcTriFinset S.tris[k])

  have hCongrNull : ∀ {α : Type} [TopologicalSpace α] {Y : Set α} {γ₁ γ₂ : ℝ → α},
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t) →
      IsZHNullhomotopicLoopIn Y γ₁ → IsZHNullhomotopicLoopIn Y γ₂ := by
    rintro α _ Y γ₁ γ₂ hEq ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndH⟩
    refine ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, fun t ht => ?_⟩
    rw [← hEq t ht]
    exact hEndH t ht

  have hPushNull : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      {A : Set α} {B : Set β} {f : α → β} {γ : ℝ → α},
      ContinuousOn f A → Set.MapsTo f A B →
      IsZHNullhomotopicLoopIn A γ → IsZHNullhomotopicLoopIn B (fun t => f (γ t)) := by
    rintro α β _ _ A B f γ hCont_f hMaps_f ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndH⟩
    refine ⟨fun st => f (H st), f p₀, hMaps_f hp₀,
      hCont_f.comp hContH (fun st hst => hMapsH st.1 hst.1 st.2 hst.2),
      fun s hs t ht => hMaps_f (hMapsH s hs t ht),
      fun s hs => congrArg f (hPerH s hs),
      fun t ht => ⟨congrArg f (hEndH t ht).1, congrArg f (hEndH t ht).2⟩⟩

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hCompQsq : IsCompact Q_sq := isCompact_Icc.prod isCompact_Icc
  have hClosedQsq : IsClosed Q_sq := hCompQsq.isClosed
  have hPreQsq : IsPreconnected Q_sq :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.prod (convex_Icc (0 : ℝ) 1).isPreconnected

  have hFreeConcat : ∀ {α : Type} [TopologicalSpace α] {Y : Set α} {γ₁ γ₂ : ℝ → α}
      (H_free : ℝ × ℝ → α),
      ContinuousOn H_free Q_sq →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H_free (s, t) ∈ Y) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H_free (s, 0) = H_free (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H_free (0, t) = γ₁ t ∧ H_free (1, t) = γ₂ t) →
      IsZHNullhomotopicLoopIn Y γ₂ → IsZHNullhomotopicLoopIn Y γ₁ := by
    rintro α _ Y γ₁ γ₂ H_free hContF hMapsF hPerF hEndF ⟨H_null, p₀, hp₀, hContN, hMapsN, hPerN, hEndN⟩
    let Q_lo : Set (ℝ × ℝ) := {st ∈ Q_sq | st.1 ≤ 1 / 2}
    let Q_hi : Set (ℝ × ℝ) := {st ∈ Q_sq | 1 / 2 ≤ st.1}
    let H_comb : ℝ × ℝ → α := fun st =>
      @ite _ (st.1 ≤ 1 / 2) (Classical.propDecidable _)
        (H_free (2 * st.1, st.2)) (H_null (2 * st.1 - 1, st.2))
    have hQ_union : Q_sq = Q_lo ∪ Q_hi := by
      ext st
      simp only [Q_lo, Q_hi, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h => (le_total st.1 (1 / 2)).elim (fun hle => Or.inl ⟨h, hle⟩)
        (fun hge => Or.inr ⟨h, hge⟩), fun h => h.elim And.left And.left⟩
    have hClosedLo : IsClosed Q_lo :=
      (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_const)
    have hClosedHi : IsClosed Q_hi :=
      (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_const continuous_fst)
    have hMapLo : Continuous (fun st : ℝ × ℝ => (2 * st.1, st.2)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    have hContLo : ContinuousOn H_comb Q_lo := by
      refine (hContF.comp hMapLo.continuousOn ?_).congr ?_
      · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hs_le⟩
        exact ⟨⟨by linarith [hs.1], by linarith⟩, ht⟩
      · rintro ⟨s, t⟩ ⟨_, hs_le⟩
        exact if_pos hs_le
    have hEqHi : ∀ st ∈ Q_hi, H_comb st = H_null (2 * st.1 - 1, st.2) := by
      rintro ⟨s, t⟩ ⟨⟨_, ht⟩, hs_ge⟩
      dsimp only [H_comb]
      by_cases hs_le : s ≤ 1 / 2
      · rw [if_pos hs_le]
        have hs_half : s = 1 / 2 := le_antisymm hs_le hs_ge
        subst hs_half
        norm_num
        rw [(hEndF t ht).2, (hEndN t ht).1]
      · exact if_neg hs_le
    have hMapHi : Continuous (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    have hContHi : ContinuousOn H_comb Q_hi := by
      refine (hContN.comp hMapHi.continuousOn ?_).congr hEqHi
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hs_ge⟩
      exact ⟨⟨by linarith, by linarith [hs.2]⟩, ht⟩
    refine ⟨H_comb, p₀, hp₀, ?_, ?_, ?_, ?_⟩
    · change ContinuousOn H_comb Q_sq
      rw [hQ_union]
      exact hContLo.union_of_isClosed hContHi hClosedLo hClosedHi
    · intro s hs t ht
      dsimp only [H_comb]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle]
        exact hMapsF (2 * s) ⟨by linarith [hs.1], by linarith⟩ t ht
      · rw [if_neg hle]
        exact hMapsN (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
    · intro s hs
      dsimp only [H_comb]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, if_pos hle]
        exact hPerF (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · rw [if_neg hle, if_neg hle]
        exact hPerN (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    · intro t ht
      constructor
      · dsimp only [H_comb]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
        exact (hEndF t ht).1
      · dsimp only [H_comb]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        norm_num
        exact (hEndN t ht).2

  
  let perim01 : ℝ → ℝ × ℝ := fun t =>
    (max (-1) (min 1 (3 - 8 * t)) + max 0 (8 * t - 6),
     max (-1) (min 1 (-1 + 8 * t) - max 0 (8 * t - 4)))
  have hContPerim01 : Continuous perim01 := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.max
        (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))).add
        (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
    · exact continuous_const.max
        ((continuous_const.min (continuous_const.add (continuous_const.mul continuous_id))).sub
          (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)))
  have hP_Q1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → perim01 t = (1, -1 + 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 1 := min_eq_left (by linarith)
    have h2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h3 : min (1 : ℝ) (-1 + 8 * t) = -1 + 8 * t := min_eq_right (by linarith)
    have h4 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    ext <;> dsimp only [perim01]
    · rw [h1, h2, max_eq_right (by norm_num), add_zero]
    · rw [h3, h4, sub_zero, max_eq_right (by linarith)]
  have hP_Q2 : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 → perim01 t = (3 - 8 * t, 1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h3 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h4 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    ext <;> dsimp only [perim01]
    · rw [h1, h2, max_eq_right (by linarith), add_zero]
    · rw [h3, h4, sub_zero, max_eq_right (by norm_num)]
  have hP_Q3 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 3 / 4 → perim01 t = (-1, 5 - 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h3 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h4 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    ext <;> dsimp only [perim01]
    · rw [h1, h2, max_eq_left (by linarith), add_zero]
    · rw [h3, h4, max_eq_right (by linarith)]; ring
  have hP_Q4 : ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 1 → perim01 t = (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (0 : ℝ) (8 * t - 6) = 8 * t - 6 := max_eq_right (by linarith)
    have h3 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h4 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    ext <;> dsimp only [perim01]
    · rw [h1, h2, max_eq_left (by linarith)]; ring
    · rw [h3, h4, max_eq_left (by linarith)]
  have hPerimSq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = perim01 t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · rw [hP_Q4 1 (by norm_num) le_rfl]
      simp [sqPerimParam]
      norm_num
    · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
      have hfl : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using ht.1, by simpa using ht_lt1⟩
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [sqPerimParam, h10, ↓reduceIte, hdiv, hfl, Int.cast_zero, mul_zero, sub_zero]
      by_cases h2 : 8 * t < 2 * 1
      · rw [if_pos h2, hP_Q1 t ht.1 (by linarith)]
      · rw [if_neg h2]
        by_cases h4 : 8 * t < 4 * 1
        · rw [if_pos h4, hP_Q2 t (by linarith) (by linarith)]
          ring_nf
        · rw [if_neg h4]
          by_cases h6 : 8 * t < 6 * 1
          · rw [if_pos h6, hP_Q3 t (by linarith) (by linarith)]
            ring_nf
          · rw [if_neg h6, hP_Q4 t (by linarith) ht.2]
            ring_nf
  have hPerimMax1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|(perim01 t).1|) (|(perim01 t).2|) = 1 := by
    intro t ht
    by_cases h1 : t ≤ 1 / 4
    · rw [hP_Q1 t ht.1 h1]
      dsimp only
      rw [abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)
    · by_cases h2 : t ≤ 1 / 2
      · rw [hP_Q2 t (by linarith) h2]
        dsimp only
        rw [abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · by_cases h3 : t ≤ 3 / 4
        · rw [hP_Q3 t (by linarith) h3]
          dsimp only
          rw [abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hP_Q4 t (by linarith) ht.2]
          dsimp only
          rw [abs_neg, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩)
  have hPerimInSq : ∀ t ∈ Set.Icc (0 : ℝ) 1, perim01 t ∈ closedSquare2 1 := by
    intro t ht
    have hm := hPerimMax1 t ht
    exact ⟨le_trans (le_max_left _ _) (le_of_eq hm), le_trans (le_max_right _ _) (le_of_eq hm)⟩
  have hPerimSurj : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, perim01 t = p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hmax
    rcases abs_le.mp hx with ⟨hx0, hx1⟩
    rcases abs_le.mp hy with ⟨hy0, hy1⟩
    have hor : |x| = 1 ∨ |y| = 1 := by
      rcases max_choice (|x|) (|y|) with h | h <;> [left; right] <;> linarith
    rcases hor with hx_abs | hy_abs
    · rcases eq_or_eq_neg_of_abs_eq hx_abs with rfl | rfl
      · refine ⟨(1 + y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hP_Q1 _ (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
      · refine ⟨(5 - y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hP_Q3 _ (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
    · rcases eq_or_eq_neg_of_abs_eq hy_abs with rfl | rfl
      · refine ⟨(3 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hP_Q2 _ (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
      · refine ⟨(7 + x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hP_Q4 _ (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
  have hPerimInjAux : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      a ≤ b → perim01 a = perim01 b → a = b ∨ (a = 0 ∧ b = 1) := by
    intro a b ha hb hab hEq
    have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (0 ≤ t ∧ t ≤ 1 / 4 ∧ perim01 t = (1, -1 + 8 * t)) ∨
        (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ perim01 t = (3 - 8 * t, 1)) ∨
        (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ perim01 t = (-1, 5 - 8 * t)) ∨
        (3 / 4 ≤ t ∧ t ≤ 1 ∧ perim01 t = (-7 + 8 * t, -1)) := by
      intro t ht
      by_cases h1 : t ≤ 1 / 4
      · exact Or.inl ⟨ht.1, h1, hP_Q1 t ht.1 h1⟩
      · by_cases h2 : t ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨by linarith, h2, hP_Q2 t (by linarith) h2⟩)
        · by_cases h3 : t ≤ 3 / 4
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3, hP_Q3 t (by linarith) h3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, ht.2, hP_Q4 t (by linarith) ht.2⟩))
    rcases hQ a ha with ⟨ha0, ha1, hpa⟩ | ⟨ha0, ha1, hpa⟩ | ⟨ha0, ha1, hpa⟩ | ⟨ha0, ha1, hpa⟩ <;>
    rcases hQ b hb with ⟨hb0, hb1, hpb⟩ | ⟨hb0, hb1, hpb⟩ | ⟨hb0, hb1, hpb⟩ | ⟨hb0, hb1, hpb⟩
    all_goals
      rw [hpa, hpb, Prod.mk.injEq] at hEq
      try { left; linarith [hEq.1, hEq.2] }
    · right; exact ⟨by linarith [hEq.2], by linarith [hEq.1]⟩

  let q_sq : ℝ × ℝ → ℝ × ℝ := fun st => (1 - st.1) • perim01 st.2
  have hCont_qsq : Continuous q_sq :=
    (continuous_const.sub continuous_fst).smul (hContPerim01.comp continuous_snd)
  have hMax_qsq : ∀ st ∈ Q_sq, max (|(q_sq st).1|) (|(q_sq st).2|) = 1 - st.1 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    dsimp only [q_sq]
    change max (|(1 - s) * (perim01 t).1|) (|(1 - s) * (perim01 t).2|) = 1 - s
    rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s, hPerimMax1 t ht, mul_one]
  have hImg_qsq : q_sq '' Q_sq = closedSquare2 1 := by
    ext z
    constructor
    · rintro ⟨st, hst, rfl⟩
      have hm := hMax_qsq st hst
      have hle1 : 1 - st.1 ≤ 1 := by linarith [hst.1.1]
      exact ⟨le_trans (le_max_left _ _) (hm.le.trans hle1),
             le_trans (le_max_right _ _) (hm.le.trans hle1)⟩
    · intro hz
      let r : ℝ := max (|z.1|) (|z.2|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
      have hr1 : r ≤ 1 := max_le hz.1 hz.2
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
      · refine ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
        have hz1 : |z.1| ≤ 0 := le_trans (le_max_left _ _) hr_eq.symm.le
        have hz2 : |z.2| ≤ 0 := le_trans (le_max_right _ _) hr_eq.symm.le
        have h1 : z.1 = 0 := abs_eq_zero.mp (le_antisymm hz1 (abs_nonneg _))
        have h2 : z.2 = 0 := abs_eq_zero.mp (le_antisymm hz2 (abs_nonneg _))
        ext <;> dsimp [q_sq] <;> [rw [h1]; rw [h2]] <;> ring
      · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        let p : ℝ × ℝ := (z.1 / r, z.2 / r)
        have hp_max : max (|p.1|) (|p.2|) = 1 := by
          dsimp only [p]
          rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
              ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hr0)]
          exact mul_inv_cancel₀ hr_ne
        have hp_sq : p ∈ closedSquare2 1 :=
          ⟨le_trans (le_max_left _ _) hp_max.le, le_trans (le_max_right _ _) hp_max.le⟩
        obtain ⟨t, ht, hpt⟩ := hPerimSurj p hp_sq hp_max
        refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
        dsimp only [q_sq]
        rw [hpt]
        ext <;> dsimp [p] <;> field_simp [hr_ne] <;> ring
  have hCompSq1 : IsCompact (closedSquare2 1) := by
    rw [← hImg_qsq]
    exact hCompQsq.image hCont_qsq
  have hClosedSq1 : IsClosed (closedSquare2 1) := hCompSq1.isClosed

  have hDiskCapContract : ∀ (tris : List (Finset (Fin N_v))) (cyc : List (Fin N_v)),
      IsCombDisk2 N_v tris →
      IsBdryCycleWalk2 N_v tris cyc →
      ∃ (Φ : ℝ × ℝ → (Fin N_v → ℝ)) (θ : ℝ → ℝ),
        let ω : ℝ → (Fin N_v → ℝ) := fun t => Φ (sqPerimParam 1 (8 * t))
        ContinuousOn ω (Set.Icc (0 : ℝ) 1) ∧
        ω 0 = ω 1 ∧
        ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_v tris ∧
        surf2BdryCarrier N_v tris ⊆ surf2Carrier N_v tris ∧
        ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
        θ 0 = 0 ∧
        θ 1 = 1 ∧
        Set.MapsTo θ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ω t = polyCycleLoop cyc (θ t)) ∧
        (∀ (Y : Set (Fin N.n → ℝ)) (f : (Fin N_v → ℝ) → (Fin N.n → ℝ)),
          IsZHNullhomotopicLoopIn Y (fun t => f (ω t)) →
          ∃ G : (Fin N_v → ℝ) → (Fin N.n → ℝ),
            ContinuousOn G (surf2Carrier N_v tris) ∧
            Set.MapsTo G (surf2Carrier N_v tris) Y ∧
            (∀ w ∈ surf2BdryCarrier N_v tris, G w = f w)) ∧
        (∀ (Y : Set (Fin N.n → ℝ)) (G : (Fin N_v → ℝ) → (Fin N.n → ℝ)),
          ContinuousOn G (surf2Carrier N_v tris) →
          Set.MapsTo G (surf2Carrier N_v tris) Y →
          IsZHNullhomotopicLoopIn Y (fun t => G (ω t))) := by
    intro tris cyc hDisk hWalk
    obtain ⟨sqTris, Φ, θ, _, hContΦ, hInjΦ, hImgΦ, _, hBdryΦ, hContθ, hθ0, hθ1, hMapsθ, hLoopΦ⟩ :=
      hDiskParam N_v tris cyc hDisk hWalk
    refine ⟨Φ, θ, ?_⟩
    dsimp only
    let ω : ℝ → (Fin N_v → ℝ) := fun t => Φ (sqPerimParam 1 (8 * t))
    have hω_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ω t = Φ (perim01 t) := by
      intro t ht
      dsimp only [ω]
      rw [hPerimSq t ht]
    have hCont_ω : ContinuousOn ω (Set.Icc (0 : ℝ) 1) :=
      (hContΦ.comp hContPerim01.continuousOn hPerimInSq).congr hω_eq
    have hω01 : ω 0 = ω 1 := by
      rw [hω_eq 0 ⟨le_rfl, by norm_num⟩, hω_eq 1 ⟨by norm_num, le_rfl⟩,
          hP_Q1 0 le_rfl (by norm_num), hP_Q4 1 (by norm_num) le_rfl]
      norm_num
    have hBdrySub : surf2BdryCarrier N_v tris ⊆ surf2Carrier N_v tris := by
      rintro w ⟨e, he, hw⟩
      have he_edge : e ∈ surf2Edges N_v tris := (Finset.mem_filter.mp he).1
      obtain ⟨_, f, hf, hef⟩ := (Finset.mem_filter.mp he_edge).2
      exact ⟨f, hf, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hie => hi (hef hie))⟩
    have hω_img : ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_v tris := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hω_eq t ht]
        exact (hBdryΦ (perim01 t) (hPerimInSq t ht)).mpr (hPerimMax1 t ht)
      · intro hw
        have hw_car : w ∈ Φ '' closedSquare2 1 := by
          rw [hImgΦ]
          exact hBdrySub hw
        rcases hw_car with ⟨p, hp, rfl⟩
        have hp_max : max (|p.1|) (|p.2|) = 1 := (hBdryΦ p hp).mp hw
        obtain ⟨t, ht, rfl⟩ := hPerimSurj p hp hp_max
        exact ⟨t, ht, hω_eq t ht⟩
    let Φ_inv : (Fin N_v → ℝ) → ℝ × ℝ := fun w =>
      @dite _ (∃ p ∈ closedSquare2 1, Φ p = w) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => (0, 0))
    have hΦ_left : ∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p := by
      intro p hp
      have hex : ∃ p' ∈ closedSquare2 1, Φ p' = Φ p := ⟨p, hp, rfl⟩
      dsimp only [Φ_inv]
      rw [dif_pos hex]
      exact hInjΦ (Classical.choose_spec hex).1 hp (Classical.choose_spec hex).2
    have hContΦ_inv : ContinuousOn Φ_inv (surf2Carrier N_v tris) := by
      rw [← hImgΦ]
      exact hQuotCont (q := Φ) (h := id) (g := Φ_inv)
        hCompSq1 hClosedSq1 hContΦ continuousOn_id hΦ_left
    have hMapsΦ_inv : Set.MapsTo Φ_inv (surf2Carrier N_v tris) (closedSquare2 1) := by
      rw [← hImgΦ]
      rintro _ ⟨p, hp, rfl⟩
      rw [hΦ_left p hp]
      exact hp
    refine ⟨hCont_ω, hω01, hω_img, hBdrySub, hContθ, hθ0, hθ1, hMapsθ, hLoopΦ, ?_, ?_⟩
    · intro Y f ⟨H, y₀, _, hContH, hMapsH, hPerH, hEndH⟩
      have hFibH : ∀ a₁ ∈ Q_sq, ∀ a₂ ∈ Q_sq, q_sq a₁ = q_sq a₂ → H a₁ = H a₂ := by
        rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ hqEq
        have hs_eq : s₁ = s₂ := by
          have hm1 := hMax_qsq (s₁, t₁) ⟨hs₁, ht₁⟩
          have hm2 := hMax_qsq (s₂, t₂) ⟨hs₂, ht₂⟩
          rw [hqEq] at hm1
          linarith
        subst hs_eq
        rcases eq_or_lt_of_le hs₁.2 with rfl | hs_lt
        · rw [(hEndH t₁ ht₁).2, (hEndH t₂ ht₂).2]
        · have h1s_ne : 1 - s₁ ≠ 0 := by linarith
          have hp_eq : perim01 t₁ = perim01 t₂ := by
            dsimp only [q_sq] at hqEq
            exact smul_right_injective (ℝ × ℝ) h1s_ne hqEq
          rcases le_total t₁ t₂ with hle | hle
          · rcases hPerimInjAux ht₁ ht₂ hle hp_eq with rfl | ⟨rfl, rfl⟩
            · rfl
            · exact hPerH s₁ hs₁
          · rcases hPerimInjAux ht₂ ht₁ hle hp_eq.symm with rfl | ⟨rfl, rfl⟩
            · rfl
            · exact (hPerH s₁ hs₁).symm
      let D_H : ℝ × ℝ → (Fin N.n → ℝ) := fun z =>
        @dite _ (∃ st ∈ Q_sq, q_sq st = z) (Classical.propDecidable _)
          (fun h => H (Classical.choose h)) (fun _ => y₀)
      have hDH_eq : ∀ st ∈ Q_sq, D_H (q_sq st) = H st := by
        intro st hst
        have hex : ∃ st' ∈ Q_sq, q_sq st' = q_sq st := ⟨st, hst, rfl⟩
        dsimp only [D_H]
        rw [dif_pos hex]
        exact hFibH _ (Classical.choose_spec hex).1 st hst (Classical.choose_spec hex).2
      have hContDH : ContinuousOn D_H (closedSquare2 1) := by
        rw [← hImg_qsq]
        exact hQuotCont (q := q_sq) (h := H) (g := D_H)
          hCompQsq hClosedQsq hCont_qsq.continuousOn hContH hDH_eq
      have hMapsDH : Set.MapsTo D_H (closedSquare2 1) Y := by
        rw [← hImg_qsq]
        rintro _ ⟨st, hst, rfl⟩
        rw [hDH_eq st hst]
        exact hMapsH st.1 hst.1 st.2 hst.2
      refine ⟨fun w => D_H (Φ_inv w), hContDH.comp hContΦ_inv hMapsΦ_inv,
        hMapsDH.comp hMapsΦ_inv, ?_⟩
      intro w hw
      rw [← hω_img] at hw
      rcases hw with ⟨t, ht, rfl⟩
      have hΦ_inv_ω : Φ_inv (ω t) = q_sq (0, t) := by
        rw [hω_eq t ht, hΦ_left (perim01 t) (hPerimInSq t ht)]
        ext <;> dsimp [q_sq] <;> ring
      dsimp only
      rw [hΦ_inv_ω, hDH_eq (0, t) ⟨⟨le_rfl, by norm_num⟩, ht⟩, (hEndH t ht).1]
    · intro Y G hContG hMapsG
      have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
      have hΦ00_car : Φ (0, 0) ∈ surf2Carrier N_v tris := by
        rw [← hImgΦ]
        exact ⟨(0, 0), h00_sq, rfl⟩
      have hMaps_qΦ : Set.MapsTo (fun st : ℝ × ℝ => Φ (q_sq st)) Q_sq (surf2Carrier N_v tris) := by
        intro st hst
        rw [← hImgΦ]
        refine ⟨q_sq st, ?_, rfl⟩
        rw [← hImg_qsq]
        exact ⟨st, hst, rfl⟩
      refine ⟨fun st => G (Φ (q_sq st)), G (Φ (0, 0)), hMapsG hΦ00_car, ?_, ?_, ?_, ?_⟩
      · refine hContG.comp (hContΦ.comp hCont_qsq.continuousOn ?_) hMaps_qΦ
        intro st hst
        rw [← hImg_qsq]
        exact ⟨st, hst, rfl⟩
      · intro s hs t ht
        exact hMapsG (hMaps_qΦ ⟨hs, ht⟩)
      · intro s _
        dsimp only [q_sq]
        rw [hP_Q1 0 le_rfl (by norm_num), hP_Q4 1 (by norm_num) le_rfl]
        norm_num
      · intro t ht
        constructor
        · dsimp only [q_sq]
          rw [sub_zero, one_smul, ← hω_eq t ht]
        · dsimp only [q_sq]
          rw [sub_self, zero_smul]
          rfl

  
  have hPaste : ∀ (tris_tot tris_B : List (Finset (Fin N_v)))
      (L : List (List (Finset (Fin N_v)) × List (Fin N_v)))
      (Y : Set (Fin N.n → ℝ))
      (G_B : (Fin N_v → ℝ) → (Fin N.n → ℝ))
      (G_sub : Fin L.length → (Fin N_v → ℝ) → (Fin N.n → ℝ)),
      surf2Carrier N_v tris_tot = surf2Carrier N_v tris_B ∪ (⋃ dc ∈ L, surf2Carrier N_v dc.1) →
      (∀ i j : Fin L.length, i ≠ j → Disjoint (surf2Carrier N_v L[i].1) (surf2Carrier N_v L[j].1)) →
      (∀ dc ∈ L, surf2Carrier N_v tris_B ∩ surf2Carrier N_v dc.1 ⊆ surf2BdryCarrier N_v dc.1) →
      ContinuousOn G_B (surf2Carrier N_v tris_B) →
      Set.MapsTo G_B (surf2Carrier N_v tris_B) Y →
      (∀ i : Fin L.length,
        ContinuousOn (G_sub i) (surf2Carrier N_v L[i].1) ∧
        Set.MapsTo (G_sub i) (surf2Carrier N_v L[i].1) Y ∧
        (∀ w ∈ surf2BdryCarrier N_v L[i].1, G_sub i w = G_B w)) →
      ∃ G : (Fin N_v → ℝ) → (Fin N.n → ℝ),
        ContinuousOn G (surf2Carrier N_v tris_tot) ∧
        Set.MapsTo G (surf2Carrier N_v tris_tot) Y ∧
        (∀ w ∈ surf2Carrier N_v tris_B, G w = G_B w) := by
    intro tris_tot tris_B L Y G_B G_sub hUnion hDisj hInter hContB hMapsB hSub
    let C_B := surf2Carrier N_v tris_B
    let C_sub : Fin L.length → Set (Fin N_v → ℝ) := fun i => surf2Carrier N_v L[i].1
    let U_sub : Set (Fin N_v → ℝ) := ⋃ i : Fin L.length, C_sub i
    have hUnionEq : surf2Carrier N_v tris_tot = C_B ∪ U_sub := by
      rw [hUnion]
      congr 1
      ext w
      simp only [U_sub, C_sub, Set.mem_iUnion, List.mem_iff_getElem]
      constructor
      · rintro ⟨dc, ⟨i, hi, rfl⟩, hw⟩
        exact ⟨⟨i, hi⟩, hw⟩
      · rintro ⟨⟨i, hi⟩, hw⟩
        exact ⟨L[i], ⟨i, hi, rfl⟩, hw⟩
    let G : (Fin N_v → ℝ) → (Fin N.n → ℝ) := fun w =>
      @dite _ (∃ i : Fin L.length, w ∈ C_sub i) (Classical.propDecidable _)
        (fun h => G_sub (Classical.choose h) w) (fun _ => G_B w)
    have hG_on_sub : ∀ (i : Fin L.length), ∀ w ∈ C_sub i, G w = G_sub i w := by
      intro i w hw
      have hex : ∃ k : Fin L.length, w ∈ C_sub k := ⟨i, hw⟩
      dsimp only [G]
      rw [dif_pos hex]
      have hk : Classical.choose hex = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj _ i hne) (Classical.choose_spec hex) hw
      rw [hk]
    have hG_on_B : ∀ w ∈ C_B, G w = G_B w := by
      intro w hw
      by_cases hex : ∃ i : Fin L.length, w ∈ C_sub i
      · let i := Classical.choose hex
        have hwi : w ∈ C_sub i := Classical.choose_spec hex
        rw [hG_on_sub i w hwi]
        have hw_bdry : w ∈ surf2BdryCarrier N_v L[i].1 :=
          hInter L[i] (List.getElem_mem i.isLt) ⟨hw, hwi⟩
        exact (hSub i).2.2 w hw_bdry
      · dsimp only [G]
        exact dif_neg hex
    have hClosedB : IsClosed C_B := (hCompSurf2 N_v tris_B).isClosed
    have hClosedSub : ∀ i : Fin L.length, IsClosed (C_sub i) :=
      fun i => (hCompSurf2 N_v L[i].1).isClosed
    have hClosedU : IsClosed U_sub := isClosed_iUnion_of_finite hClosedSub
    have hContG_B : ContinuousOn G C_B := hContB.congr hG_on_B
    have hContG_U : ContinuousOn G U_sub := by
      rw [continuousOn_iff_isClosed]
      intro F hClosedF
      refine ⟨⋃ i : Fin L.length, C_sub i ∩ G ⁻¹' F, ?_, ?_⟩
      · refine isClosed_iUnion_of_finite fun i => ?_
        have hCont_i : ContinuousOn G (C_sub i) := (hSub i).1.congr (hG_on_sub i)
        exact hCont_i.preimage_isClosed_of_isClosed (hClosedSub i) hClosedF
      · ext w
        simp only [U_sub, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
        constructor
        · rintro ⟨hwF, i, hwi⟩
          exact ⟨⟨i, hwi, hwF⟩, i, hwi⟩
        · rintro ⟨⟨i, hwi, hwF⟩, _⟩
          exact ⟨hwF, i, hwi⟩
    refine ⟨G, ?_, ?_, hG_on_B⟩
    · rw [hUnionEq]
      exact hContG_B.union_of_isClosed hContG_U hClosedB hClosedU
    · rw [hUnionEq]
      rintro w (hwB | hwU)
      · rw [hG_on_B w hwB]
        exact hMapsB hwB
      · rcases Set.mem_iUnion.mp hwU with ⟨i, hwi⟩
        rw [hG_on_sub i w hwi]
        exact (hSub i).2.1 hwi

  
  obtain ⟨_, _, _, _, _, _, _, _, _, hSurf_all, hDisjBic, _⟩ := hSep
  let Dom_j : (j : Fin m) → Set ((Fin (S_fam j).n → ℝ) × ℝ) :=
    fun j => (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2
  let K_j : Fin m → Set (Fin N.n → ℝ) := fun j => bic_fam j '' Dom_j j
  let K_all : Set (Fin N.n → ℝ) := ⋃ j : Fin m, K_j j
  let Slice_j : Fin m → ℝ → Set (Fin N.n → ℝ) :=
    fun j s => bic_fam j '' ((S_fam j).carrier ×ˢ {s})

  have hCompDom : ∀ j : Fin m, IsCompact (Dom_j j) :=
    fun j => (hCompSurfCarrier (S_fam j)).prod isCompact_Icc
  have hClosedDom : ∀ j : Fin m, IsClosed (Dom_j j) := fun j => (hCompDom j).isClosed
  have hCompKj : ∀ j : Fin m, IsCompact (K_j j) :=
    fun j => (hCompDom j).image_of_continuousOn (hSurf_all j).2.2.2.2.1
  have hClosedKj : ∀ j : Fin m, IsClosed (K_j j) := fun j => (hCompKj j).isClosed
  have hClosedSlice : ∀ (j : Fin m) (s : ℝ), s ∈ Set.Icc (-2 : ℝ) 2 → IsClosed (Slice_j j s) := by
    intro j s hs
    have hComp : IsCompact ((S_fam j).carrier ×ˢ ({s} : Set ℝ)) :=
      (hCompSurfCarrier (S_fam j)).prod isCompact_singleton
    refine (hComp.image_of_continuousOn ((hSurf_all j).2.2.2.2.1.mono ?_)).isClosed
    rintro ⟨u, s'⟩ ⟨hu, rfl⟩
    exact ⟨hu, hs⟩

  let bic_inv : (j : Fin m) → (Fin N.n → ℝ) → (Fin (S_fam j).n → ℝ) × ℝ :=
    fun j w =>
      @dite _ (∃ q ∈ Dom_j j, bic_fam j q = w) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => (0, 0))
  have hBicInv_left : ∀ (j : Fin m) {q}, q ∈ Dom_j j → bic_inv j (bic_fam j q) = q := by
    intro j q hq
    have hex : ∃ q' ∈ Dom_j j, bic_fam j q' = bic_fam j q := ⟨q, hq, rfl⟩
    dsimp only [bic_inv]
    rw [dif_pos hex]
    exact (hSurf_all j).2.2.2.2.2.1 (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
  have hBicInv_right : ∀ (j : Fin m) {w}, w ∈ K_j j →
      bic_inv j w ∈ Dom_j j ∧ bic_fam j (bic_inv j w) = w := by
    rintro j _ ⟨q, hq, rfl⟩
    rw [hBicInv_left j hq]
    exact ⟨hq, rfl⟩
  have hContBicInv : ∀ j : Fin m, ContinuousOn (bic_inv j) (K_j j) :=
    fun j => hQuotCont (q := bic_fam j) (h := id) (g := bic_inv j)
      (hCompDom j) (hClosedDom j) (hSurf_all j).2.2.2.2.1
      continuousOn_id (fun _ hq => hBicInv_left j hq)

  let Pi_zero : (Fin N.n → ℝ) → (Fin N.n → ℝ) := fun w =>
    @dite _ (∃ j : Fin m, w ∈ K_j j) (Classical.propDecidable _)
      (fun h =>
        let j := Classical.choose h
        bic_fam j ((bic_inv j w).1, 0))
      (fun _ => 0)
  have hPi0_on_Kj : ∀ (j : Fin m) {w}, w ∈ K_j j →
      Pi_zero w = bic_fam j ((bic_inv j w).1, 0) := by
    intro j w hw
    have hex : ∃ j' : Fin m, w ∈ K_j j' := ⟨j, hw⟩
    dsimp only [Pi_zero]
    rw [dif_pos hex]
    have hj_eq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisjBic _ j hne) (Classical.choose_spec hex) hw
    rcases hj_eq with rfl
    rfl
  have hPi0_eval : ∀ (j : Fin m) {u s}, u ∈ (S_fam j).carrier → s ∈ Set.Icc (-2 : ℝ) 2 →
      Pi_zero (bic_fam j (u, s)) = bic_fam j (u, 0) := by
    intro j u s hu hs
    have hq : (u, s) ∈ Dom_j j := ⟨hu, hs⟩
    have hw : bic_fam j (u, s) ∈ K_j j := ⟨(u, s), hq, rfl⟩
    rw [hPi0_on_Kj j hw, hBicInv_left j hq]
  have hContPi0_Kj : ∀ j : Fin m, ContinuousOn Pi_zero (K_j j) := by
    intro j
    have hPair0 : ContinuousOn (fun w : Fin N.n → ℝ => ((bic_inv j w).1, (0 : ℝ))) (K_j j) :=
      (continuous_fst.comp_continuousOn (hContBicInv j)).prodMk continuousOn_const
    refine ((hSurf_all j).2.2.2.2.1.comp hPair0 ?_).congr (fun _ hw => hPi0_on_Kj j hw)
    intro w hw
    exact ⟨(hBicInv_right j hw).1.1, by norm_num⟩
  have hContPi0_Kall : ContinuousOn Pi_zero K_all := by
    rw [continuousOn_iff_isClosed]
    intro C hClosedC
    refine ⟨⋃ j : Fin m, K_j j ∩ Pi_zero ⁻¹' C,
      isClosed_iUnion_of_finite fun j =>
        (hContPi0_Kj j).preimage_isClosed_of_isClosed (hClosedKj j) hClosedC, ?_⟩
    ext w
    simp only [K_all, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hwC, j, hwj⟩
      exact ⟨⟨j, hwj, hwC⟩, j, hwj⟩
    · rintro ⟨⟨j, hwj, hwC⟩, _⟩
      exact ⟨hwC, j, hwj⟩
  have hMapsPi0_Kall : Set.MapsTo Pi_zero K_all S0_all := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    rw [hPi0_eval j hu hs]
    exact Set.mem_iUnion.mpr ⟨j, (u, 0), ⟨hu, rfl⟩, rfl⟩
  have hBopen2_sub : B_open2 ⊆ K_all := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨j, q, ⟨hq1, hq2⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨j, q, ⟨hq1, Set.Ioo_subset_Icc_self hq2⟩, rfl⟩
  have hCont_Pi0 : ContinuousOn Pi_zero B_open2 := hContPi0_Kall.mono hBopen2_sub
  have hMaps_Pi0 : Set.MapsTo Pi_zero B_open2 S0_all := hMapsPi0_Kall.mono_left hBopen2_sub

  have hSliceMuPos : ∀ (j : Fin m) (s : ℝ), s ∈ Set.Icc (-2 : ℝ) 2 →
      ∀ γ : ℝ → (Fin N.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Slice_j j s) →
        ¬ IsZHNullhomotopicLoopIn (Slice_j j s) γ →
        0 < pecsSurfCompMu (S_fam j) := by
    intro j s hs γ hContγ hPerγ hMapsγ hNotNull
    by_contra hMu0
    have hMuEq0 : pecsSurfCompMu (S_fam j) = 0 := Nat.eq_zero_of_not_pos hMu0
    have hBetti0 : pecsSurfBetti1 (S_fam j) = 0 := by
      dsimp only [pecsSurfCompMu] at hMuEq0
      by_cases hb : pecsSurfBetti1 (S_fam j) = 0
      · exact hb
      · rw [if_neg hb] at hMuEq0
        omega
    have hGe2 : 2 ≤ pecsSurfEuler (S_fam j) := by
      dsimp only [pecsSurfBetti1] at hBetti0
      have hle0 : 2 - pecsSurfEuler (S_fam j) ≤ 0 := Int.toNat_eq_zero.mp hBetti0
      linarith
    have hLe2 : pecsSurfEuler (S_fam j) ≤ 2 :=
      hEulerLe2 (S_fam j) (hSurf_all j).1 (hSurf_all j).2.1
    have hSph : IsPBTCComb2Sphere (S_fam j) :=
      ⟨(hSurf_all j).1, (hSurf_all j).2.1, le_antisymm hLe2 hGe2⟩
    let projS : (Fin N.n → ℝ) → (Fin (S_fam j).n → ℝ) := fun w => (bic_inv j w).1
    have hSliceSubKj : Slice_j j s ⊆ K_j j := by
      rintro _ ⟨⟨u, s'⟩, ⟨hu, hs'⟩, rfl⟩
      dsimp only at hu hs'
      rw [Set.mem_singleton_iff.mp hs']
      exact ⟨(u, s), ⟨hu, hs⟩, rfl⟩
    have hContProj : ContinuousOn projS (Slice_j j s) :=
      (continuous_fst.comp_continuousOn (hContBicInv j)).mono hSliceSubKj
    have hMapsProj : Set.MapsTo projS (Slice_j j s) (S_fam j).carrier :=
      fun w hw => (hBicInv_right j (hSliceSubKj hw)).1.1
    let α_j : ℝ → (Fin (S_fam j).n → ℝ) := fun t => projS (γ t)
    have hNull_α : IsZHNullhomotopicLoopIn (S_fam j).carrier α_j :=
      (hSphereContr (S_fam j) hSph).1 α_j
        (hContProj.comp hContγ hMapsγ) (congrArg projS hPerγ) (hMapsProj.comp hMapsγ)
    let liftS : (Fin (S_fam j).n → ℝ) → (Fin N.n → ℝ) := fun u => bic_fam j (u, s)
    have hContLift : ContinuousOn liftS (S_fam j).carrier :=
      (hSurf_all j).2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        (fun u hu => ⟨hu, hs⟩)
    have hMapsLift : Set.MapsTo liftS (S_fam j).carrier (Slice_j j s) :=
      fun u hu => ⟨(u, s), ⟨hu, rfl⟩, rfl⟩
    have hNull_lift := hPushNull hContLift hMapsLift hNull_α
    refine hNotNull (hCongrNull ?_ hNull_lift)
    intro t ht
    rcases hMapsγ ht with ⟨⟨u, s'⟩, ⟨hu, hs'⟩, hEq_γ⟩
    dsimp only at hu hs'
    rw [Set.mem_singleton_iff.mp hs'] at hEq_γ
    dsimp only [α_j, projS, liftS]
    rw [← hEq_γ, hBicInv_left j ⟨hu, hs⟩]

  let I_half : Bool → Set ℝ := fun b => if b then Set.Icc (1 : ℝ) 2 else Set.Icc (-2 : ℝ) (-1)
  let K_half : Fin m → Bool → Set (Fin N.n → ℝ) :=
    fun j b => bic_fam j '' ((S_fam j).carrier ×ˢ I_half b)
  have hIhalf_sub : ∀ b : Bool, I_half b ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro b x hx
    cases b <;> dsimp only [I_half] at hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKhalf_subKj : ∀ (j : Fin m) (b : Bool), K_half j b ⊆ K_j j :=
    fun j b => Set.image_mono (Set.prod_mono_right (hIhalf_sub b))
  have hClosedKhalf : ∀ (j : Fin m) (b : Bool), IsClosed (K_half j b) := by
    intro j b
    have hCompI : IsCompact (I_half b) := by cases b <;> exact isCompact_Icc
    exact (((hCompSurfCarrier (S_fam j)).prod hCompI).image_of_continuousOn
      ((hSurf_all j).2.2.2.2.1.mono (Set.prod_mono_right (hIhalf_sub b)))).isClosed
  have hKhalf_ext : ∀ (j : Fin m) (b : Bool), K_half j b ⊆ X_shell \ O_bic := by
    rintro j b _ ⟨⟨u, s⟩, ⟨hu, hs_b⟩, rfl⟩
    have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := hIhalf_sub b hs_b
    have hq : (u, s) ∈ Dom_j j := ⟨hu, hs2⟩
    refine ⟨⟨((hSurf_all j).2.2.2.2.2.2.1 hq).1, hBicShell j (u, s) hq⟩, ?_⟩
    intro hw_bic
    rcases Set.mem_iUnion.mp hw_bic with ⟨j', ⟨u', s'⟩, ⟨hu', hs'⟩, hEq_bic⟩
    have hq' : (u', s') ∈ Dom_j j' := ⟨hu', ⟨by linarith [hs'.1], by linarith [hs'.2]⟩⟩
    have hj_eq : j' = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisjBic j' j hne)
        ⟨(u', s'), hq', rfl⟩ ⟨(u, s), hq, hEq_bic.symm⟩
    subst hj_eq
    have hpair_eq := (hSurf_all j').2.2.2.2.2.1 hq' hq hEq_bic
    have hs_eq : s' = s := congrArg Prod.snd hpair_eq
    subst hs_eq
    cases b <;> dsimp only [I_half] at hs_b <;> linarith [hs'.1, hs'.2, hs_b.1, hs_b.2]
  have hKhalf_disj : ∀ jb₁ jb₂ : Fin m × Bool, jb₁ ≠ jb₂ →
      Disjoint (K_half jb₁.1 jb₁.2) (K_half jb₂.1 jb₂.2) := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hne
    rw [Set.disjoint_left]
    dsimp only
    rintro _ ⟨⟨u₁, s₁⟩, ⟨hu₁, hs₁⟩, rfl⟩ ⟨⟨u₂, s₂⟩, ⟨hu₂, hs₂⟩, hEq⟩
    by_cases hj : j₁ = j₂
    · subst hj
      have hpair := (hSurf_all j₁).2.2.2.2.2.1
        ⟨hu₂, hIhalf_sub b₂ hs₂⟩ ⟨hu₁, hIhalf_sub b₁ hs₁⟩ hEq
      have hs_eq : s₂ = s₁ := congrArg Prod.snd hpair
      subst hs_eq
      cases b₁ <;> cases b₂
      · exact hne rfl
      · dsimp only [I_half] at hs₁ hs₂; linarith [hs₁.2, hs₂.1]
      · dsimp only [I_half] at hs₁ hs₂; linarith [hs₁.1, hs₂.2]
      · exact hne rfl
    · exact Set.disjoint_left.mp (hDisjBic j₁ j₂ hj)
        ⟨(u₁, s₁), ⟨hu₁, hIhalf_sub b₁ hs₁⟩, rfl⟩
        ⟨(u₂, s₂), ⟨hu₂, hIhalf_sub b₂ hs₂⟩, hEq⟩

  have hClassifyRim : ∀ (B : Set (Fin N_v → ℝ)) (ω : ℝ → (Fin N_v → ℝ)),
      B.Nonempty →
      IsPreconnected B →
      ContinuousOn ω (Set.Icc (0 : ℝ) 1) →
      ω 0 = ω 1 →
      Set.MapsTo ω (Set.Icc (0 : ℝ) 1) B →
      ContinuousOn D_simp B →
      Set.MapsTo D_simp B (X_shell \ O_bic) →
      Set.MapsTo D_simp B B_open2 →
      ∃ (j : Fin m) (σ : ℝ) (γ : ℝ → (Fin N.n → ℝ)),
        (σ = -1 ∨ σ = 1) ∧
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = γ 1 ∧
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Slice_j j σ) ∧
        Slice_j j σ ⊆ X_shell \ O_bic ∧
        (¬ IsZHNullhomotopicLoopIn (Slice_j j σ) γ → 0 < pecsSurfCompMu (S_fam j)) ∧
        (IsZHNullhomotopicLoopIn (Slice_j j σ) γ ↔
          IsZHNullhomotopicLoopIn S0_all (fun t => Pi_zero (D_simp (ω t)))) ∧
        (IsZHNullhomotopicLoopIn (X_shell \ O_bic) γ ↔
          IsZHNullhomotopicLoopIn (X_shell \ O_bic) (fun t => D_simp (ω t))) := by
    intro B ω hBne hPreB hContω hPerω hMapsω hContD hMapsExt hMapsOpen2
    have hDB_sub_union : D_simp '' B ⊆ ⋃ jb : Fin m × Bool, K_half jb.1 jb.2 := by
      rintro _ ⟨w, hwB, rfl⟩
      have hOpen := hMapsOpen2 hwB
      have hNotO := (hMapsExt hwB).2
      rcases Set.mem_iUnion.mp hOpen with ⟨j, ⟨u, s⟩, ⟨hu, hs_open⟩, hEq⟩
      have hOut1 : s ≤ -1 ∨ 1 ≤ s := by
        by_contra! hIn1
        exact hNotO (Set.mem_iUnion.mpr ⟨j, (u, s), ⟨hu, hIn1⟩, hEq⟩)
      rcases hOut1 with hle | hge
      · exact Set.mem_iUnion.mpr ⟨(j, false), (u, s), ⟨hu, le_of_lt hs_open.1, hle⟩, hEq⟩
      · exact Set.mem_iUnion.mpr ⟨(j, true), (u, s), ⟨hu, hge, le_of_lt hs_open.2⟩, hEq⟩
    obtain ⟨w₀, hw₀⟩ := hBne
    obtain ⟨⟨j, b⟩, hDw₀⟩ := Set.mem_iUnion.mp (hDB_sub_union ⟨w₀, hw₀, rfl⟩)
    let V_other : Set (Fin N.n → ℝ) :=
      ⋃ jb ∈ (Finset.univ : Finset (Fin m × Bool)).erase (j, b), K_half jb.1 jb.2
    have hClosedV : IsClosed V_other :=
      isClosed_biUnion_finset fun jb _ => hClosedKhalf jb.1 jb.2
    have hDisjUV : Disjoint (K_half j b) V_other := by
      rw [Set.disjoint_left]
      intro y hyU hyV
      rcases Set.mem_iUnion₂.mp hyV with ⟨jb, hjb_mem, hyjb⟩
      exact Set.disjoint_left.mp
        (hKhalf_disj (j, b) jb (Finset.ne_of_mem_erase hjb_mem).symm) hyU hyjb
    have hSubUV : D_simp '' B ⊆ K_half j b ∪ V_other := by
      intro y hy
      obtain ⟨jb, hyjb⟩ := Set.mem_iUnion.mp (hDB_sub_union hy)
      by_cases hEq_jb : jb = (j, b)
      · subst hEq_jb; exact Or.inl hyjb
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨jb, Finset.mem_erase.mpr ⟨hEq_jb, Finset.mem_univ _⟩, hyjb⟩)
    have hInterEmpty : (D_simp '' B) ∩ (K_half j b ∩ V_other) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisjUV, Set.inter_empty]
    have hPreDB : IsPreconnected (D_simp '' B) := hPreB.image D_simp hContD
    have hDB_in_jb : D_simp '' B ⊆ K_half j b := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreDB
          (K_half j b) V_other (hClosedKhalf j b) hClosedV hSubUV hInterEmpty with hL | hR
      · exact hL
      · exfalso
        exact Set.disjoint_left.mp hDisjUV hDw₀ (hR ⟨w₀, hw₀, rfl⟩)

    let σ : ℝ := if b then 1 else -1
    have hσ_or : σ = -1 ∨ σ = 1 := by cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ_in_Ihalf : σ ∈ I_half b := by cases b <;> simp [σ, I_half]
    have hσ_in_2 : σ ∈ Set.Icc (-2 : ℝ) 2 := hIhalf_sub b hσ_in_Ihalf
    have hSliceSubExt : Slice_j j σ ⊆ X_shell \ O_bic :=
      (Set.image_mono (Set.prod_mono_right fun _ hs => by
        rw [Set.mem_singleton_iff.mp hs]; exact hσ_in_Ihalf)).trans (hKhalf_ext j b)
    let q_ω : ℝ → (Fin (S_fam j).n → ℝ) × ℝ := fun t => bic_inv j (D_simp (ω t))
    have hDω_in_Khalf : ∀ t ∈ Set.Icc (0 : ℝ) 1, D_simp (ω t) ∈ K_half j b :=
      fun t ht => hDB_in_jb ⟨ω t, hMapsω ht, rfl⟩
    have hqω_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (q_ω t).1 ∈ (S_fam j).carrier ∧ (q_ω t).2 ∈ I_half b ∧
        bic_fam j (q_ω t) = D_simp (ω t) := by
      intro t ht
      rcases hDω_in_Khalf t ht with ⟨⟨u, s⟩, ⟨hu, hs⟩, hEq⟩
      have hinv : q_ω t = (u, s) := by
        dsimp only [q_ω]
        rw [← hEq, hBicInv_left j ⟨hu, hIhalf_sub b hs⟩]
      rw [hinv]
      exact ⟨hu, hs, hEq⟩
    have hCont_qω : ContinuousOn q_ω (Set.Icc (0 : ℝ) 1) :=
      (hContBicInv j).comp (hContD.comp hContω hMapsω)
        (fun t ht => hKhalf_subKj j b (hDω_in_Khalf t ht))
    let γ : ℝ → (Fin N.n → ℝ) := fun t => bic_fam j ((q_ω t).1, σ)
    have hContγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
      (hSurf_all j).2.2.2.2.1.comp
        ((continuous_fst.comp_continuousOn hCont_qω).prodMk continuousOn_const)
        (fun t ht => ⟨(hqω_spec t ht).1, hσ_in_2⟩)
    have hPerγ : γ 0 = γ 1 := by
      dsimp only [γ, q_ω]
      rw [hPerω]
    have hMapsγ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Slice_j j σ) :=
      fun t ht => ⟨((q_ω t).1, σ), ⟨(hqω_spec t ht).1, rfl⟩, rfl⟩

    refine ⟨j, σ, γ, hσ_or, hContγ, hPerγ, hMapsγ, hSliceSubExt,
      hSliceMuPos j σ hσ_in_2 γ hContγ hPerγ hMapsγ, ?_, ?_⟩
    · have hPi0_γ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Pi_zero (γ t) = Pi_zero (D_simp (ω t)) := by
        intro t ht
        obtain ⟨hu, hs, hEq⟩ := hqω_spec t ht
        dsimp only [γ]
        rw [hPi0_eval j hu hσ_in_2, ← hEq]
        exact (hPi0_eval j hu (hIhalf_sub b hs)).symm
      constructor
      · intro hNullSlice
        have hSliceSubKall : Slice_j j σ ⊆ K_all :=
          fun w hw => Set.mem_iUnion.mpr ⟨j, Set.image_mono (Set.prod_mono_right
            (fun _ hs => by rwa [Set.mem_singleton_iff.mp hs])) hw⟩
        exact hCongrNull hPi0_γ_eq
          (hPushNull (hContPi0_Kall.mono hSliceSubKall)
            (hMapsPi0_Kall.mono_left hSliceSubKall) hNullSlice)
      · rintro ⟨H₀, z₀, _, hContH₀, hMapsH₀, hPerH₀, hEndH₀⟩
        let U₀ : Set (Fin N.n → ℝ) := Slice_j j 0
        let V₀ : Set (Fin N.n → ℝ) :=
          ⋃ j' ∈ (Finset.univ : Finset (Fin m)).erase j, Slice_j j' 0
        have hClosedU₀ : IsClosed U₀ := hClosedSlice j 0 (by norm_num)
        have hClosedV₀ : IsClosed V₀ :=
          isClosed_biUnion_finset fun j' _ => hClosedSlice j' 0 (by norm_num)
        have hSliceSubKj0 : ∀ j' : Fin m, Slice_j j' 0 ⊆ K_j j' :=
          fun j' => Set.image_mono (Set.prod_mono_right fun _ hs => by
            rw [Set.mem_singleton_iff.mp hs]; norm_num)
        have hDisjU₀V₀ : Disjoint U₀ V₀ := by
          rw [Set.disjoint_left]
          intro y hyU hyV
          rcases Set.mem_iUnion₂.mp hyV with ⟨j', hj'_mem, hyj'⟩
          exact Set.disjoint_left.mp (hDisjBic j j' (Finset.ne_of_mem_erase hj'_mem).symm)
            (hSliceSubKj0 j hyU) (hSliceSubKj0 j' hyj')
        have hImgSub : H₀ '' Q_sq ⊆ U₀ ∪ V₀ := by
          rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
          rcases Set.mem_iUnion.mp (hMapsH₀ s hs t ht) with ⟨j', hyj'⟩
          by_cases hjj' : j' = j
          · subst hjj'; exact Or.inl hyj'
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j', Finset.mem_erase.mpr ⟨hjj', Finset.mem_univ _⟩, hyj'⟩)
        have hInter0 : (H₀ '' Q_sq) ∩ (U₀ ∩ V₀) = ∅ := by
          rw [Set.disjoint_iff_inter_eq_empty.mp hDisjU₀V₀, Set.inter_empty]
        have hH00_in_U₀ : H₀ (0, 0) ∈ U₀ := by
          have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
          rw [(hEndH₀ 0 ht0).1]
          dsimp only
          rw [← hPi0_γ_eq 0 ht0]
          dsimp only [γ]
          rw [hPi0_eval j (hqω_spec 0 ht0).1 hσ_in_2]
          exact ⟨((q_ω 0).1, 0), ⟨(hqω_spec 0 ht0).1, rfl⟩, rfl⟩
        have hImgInU₀ : H₀ '' Q_sq ⊆ U₀ := by
          rcases isPreconnected_iff_subset_of_disjoint_closed.mp
              (hPreQsq.image H₀ hContH₀) U₀ V₀ hClosedU₀ hClosedV₀ hImgSub hInter0 with hL | hR
          · exact hL
          · exfalso
            have h00_Q : ((0 : ℝ), (0 : ℝ)) ∈ Q_sq := ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
            exact Set.disjoint_left.mp hDisjU₀V₀ hH00_in_U₀ (hR ⟨(0, 0), h00_Q, rfl⟩)
        have hz₀_in_U₀ : z₀ ∈ U₀ := by
          have h10_Q : ((1 : ℝ), (0 : ℝ)) ∈ Q_sq := ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
          rw [← (hEndH₀ 0 ⟨le_rfl, by norm_num⟩).2]
          exact hImgInU₀ ⟨(1, 0), h10_Q, rfl⟩
        have hNullU₀ : IsZHNullhomotopicLoopIn U₀ (fun t => Pi_zero (D_simp (ω t))) :=
          ⟨H₀, z₀, hz₀_in_U₀, hContH₀, fun s hs t ht => hImgInU₀ ⟨(s, t), ⟨hs, ht⟩, rfl⟩,
            hPerH₀, hEndH₀⟩
        let shiftσ : (Fin N.n → ℝ) → (Fin N.n → ℝ) :=
          fun z => bic_fam j ((bic_inv j z).1, σ)
        have hContShift : ContinuousOn shiftσ U₀ :=
          (hSurf_all j).2.2.2.2.1.comp
            (((continuous_fst.comp_continuousOn (hContBicInv j)).mono (hSliceSubKj0 j)).prodMk
              continuousOn_const)
            (fun z hz => ⟨(hBicInv_right j (hSliceSubKj0 j hz)).1.1, hσ_in_2⟩)
        have hMapsShift : Set.MapsTo shiftσ U₀ (Slice_j j σ) :=
          fun z hz => ⟨((bic_inv j z).1, σ), ⟨(hBicInv_right j (hSliceSubKj0 j hz)).1.1, rfl⟩, rfl⟩
        refine hCongrNull ?_ (hPushNull hContShift hMapsShift hNullU₀)
        intro t ht
        rw [← hPi0_γ_eq t ht]
        dsimp only [γ, shiftσ]
        rw [hPi0_eval j (hqω_spec t ht).1 hσ_in_2,
            hBicInv_left j (q := ((q_ω t).1, 0)) ⟨(hqω_spec t ht).1, by norm_num⟩]
    · have hConvIhalf : Convex ℝ (I_half b) := by cases b <;> exact convex_Icc _ _
      have hCont_qω2 : ContinuousOn (fun ut : ℝ × ℝ => q_ω ut.2) Q_sq :=
        hCont_qω.comp continuous_snd.continuousOn (fun _ h => h.2)
      constructor
      · intro hNullγ
        let H_to_γ : ℝ × ℝ → (Fin N.n → ℝ) :=
          fun ut => bic_fam j ((q_ω ut.2).1, (1 - ut.1) * (q_ω ut.2).2 + ut.1 * σ)
        have hIn_to : ∀ ut ∈ Q_sq,
            ((q_ω ut.2).1, (1 - ut.1) * (q_ω ut.2).2 + ut.1 * σ) ∈
              (S_fam j).carrier ×ˢ I_half b := by
          rintro ⟨u, t⟩ ⟨hu, ht⟩
          refine ⟨(hqω_spec t ht).1, ?_⟩
          simpa only [smul_eq_mul] using
            hConvIhalf (hqω_spec t ht).2.1 hσ_in_Ihalf (by linarith [hu.2]) hu.1 (by ring)
        have hCont_to : ContinuousOn H_to_γ Q_sq :=
          (hSurf_all j).2.2.2.2.1.comp
            ((continuous_fst.comp_continuousOn hCont_qω2).prodMk
              (((continuousOn_const.sub continuous_fst.continuousOn).mul
                (continuous_snd.comp_continuousOn hCont_qω2)).add
                (continuous_fst.continuousOn.mul continuousOn_const)))
            (fun ut hut => Set.prod_mono_right (hIhalf_sub b) (hIn_to ut hut))
        refine hFreeConcat H_to_γ hCont_to
          (fun u hu t ht => hKhalf_ext j b ⟨_, hIn_to (u, t) ⟨hu, ht⟩, rfl⟩)
          (fun u _ => by dsimp only [H_to_γ, q_ω]; rw [hPerω])
          (fun t ht => ⟨?_, ?_⟩) hNullγ
        · dsimp only [H_to_γ]
          rw [sub_zero, one_mul, zero_mul, add_zero]
          exact (hqω_spec t ht).2.2
        · dsimp only [H_to_γ, γ]
          rw [sub_self, zero_mul, one_mul, zero_add]
      · intro hNullD
        let H_from_γ : ℝ × ℝ → (Fin N.n → ℝ) :=
          fun ut => bic_fam j ((q_ω ut.2).1, (1 - ut.1) * σ + ut.1 * (q_ω ut.2).2)
        have hIn_from : ∀ ut ∈ Q_sq,
            ((q_ω ut.2).1, (1 - ut.1) * σ + ut.1 * (q_ω ut.2).2) ∈
              (S_fam j).carrier ×ˢ I_half b := by
          rintro ⟨u, t⟩ ⟨hu, ht⟩
          refine ⟨(hqω_spec t ht).1, ?_⟩
          simpa only [smul_eq_mul] using
            hConvIhalf hσ_in_Ihalf (hqω_spec t ht).2.1 (by linarith [hu.2]) hu.1 (by ring)
        have hCont_from : ContinuousOn H_from_γ Q_sq :=
          (hSurf_all j).2.2.2.2.1.comp
            ((continuous_fst.comp_continuousOn hCont_qω2).prodMk
              (((continuousOn_const.sub continuous_fst.continuousOn).mul continuousOn_const).add
                (continuous_fst.continuousOn.mul
                  (continuous_snd.comp_continuousOn hCont_qω2))))
            (fun ut hut => Set.prod_mono_right (hIhalf_sub b) (hIn_from ut hut))
        refine hFreeConcat H_from_γ hCont_from
          (fun u hu t ht => hKhalf_ext j b ⟨_, hIn_from (u, t) ⟨hu, ht⟩, rfl⟩)
          (fun u _ => by dsimp only [H_from_γ, q_ω]; rw [hPerω])
          (fun t ht => ⟨?_, ?_⟩) hNullD
        · dsimp only [H_from_γ, γ]
          rw [sub_zero, one_mul, zero_mul, add_zero]
        · dsimp only [H_from_γ]
          rw [sub_self, zero_mul, one_mul, zero_add]
          exact (hqω_spec t ht).2.2

  
  have hSurf2Mono : ∀ {t₁ t₂ : List (Finset (Fin N_v))},
      (∀ f ∈ t₁, f ∈ t₂) → surf2Carrier N_v t₁ ⊆ surf2Carrier N_v t₂ :=
    fun hSub _ ⟨f, hf, hw⟩ => ⟨f, hSub f hf, hw⟩
  have hWhite_sub_wb : surf2Carrier N_v tris_white ⊆ surf2Carrier N_v (tris_white ++ tris_black) :=
    hSurf2Mono fun _ hf => List.mem_append_left _ hf
  have hBlack_sub_wb : surf2Carrier N_v tris_black ⊆ surf2Carrier N_v (tris_white ++ tris_black) :=
    hSurf2Mono fun _ hf => List.mem_append_right _ hf

  have hPerDisk : ∀ idx : Fin disks.length,
      ∃ (j : Fin m) (σ : ℝ) (γ : ℝ → (Fin N.n → ℝ)),
        (σ = -1 ∨ σ = 1) ∧
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = γ 1 ∧
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Slice_j j σ) ∧
        (¬ IsZHNullhomotopicLoopIn (Slice_j j σ) γ → 0 < pecsSurfCompMu (S_fam j)) ∧
        (IsZHNullhomotopicLoopIn (Slice_j j σ) γ →
          (∃ G_surf : (Fin N_v → ℝ) → (Fin N.n → ℝ),
            ContinuousOn G_surf (surf2Carrier N_v disks[idx].1) ∧
            Set.MapsTo G_surf (surf2Carrier N_v disks[idx].1) S0_all ∧
            (∀ w ∈ surf2BdryCarrier N_v disks[idx].1, G_surf w = Pi_zero (D_simp w))) ∧
          (∃ G_ext : (Fin N_v → ℝ) → (Fin N.n → ℝ),
            ContinuousOn G_ext (surf2Carrier N_v disks[idx].1) ∧
            Set.MapsTo G_ext (surf2Carrier N_v disks[idx].1) (X_shell \ O_bic) ∧
            (∀ w ∈ surf2BdryCarrier N_v disks[idx].1, G_ext w = D_simp w))) ∧
        ((∃ G_A : (Fin N_v → ℝ) → (Fin N.n → ℝ),
            ContinuousOn G_A (surf2Carrier N_v disks[idx].1) ∧
            Set.MapsTo G_A (surf2Carrier N_v disks[idx].1) S0_all ∧
            (∀ w ∈ surf2BdryCarrier N_v disks[idx].1, G_A w = Pi_zero (D_simp w))) →
          IsZHNullhomotopicLoopIn (Slice_j j σ) γ) ∧
        ((∃ G_A : (Fin N_v → ℝ) → (Fin N.n → ℝ),
            ContinuousOn G_A (surf2Carrier N_v disks[idx].1) ∧
            Set.MapsTo G_A (surf2Carrier N_v disks[idx].1) (X_shell \ O_bic) ∧
            (∀ w ∈ surf2BdryCarrier N_v disks[idx].1, G_A w = D_simp w)) →
          IsZHNullhomotopicLoopIn (X_shell \ O_bic) γ) := by
    intro idx
    let dc := disks[idx]
    have hdc : dc ∈ disks := List.getElem_mem idx.isLt
    obtain ⟨_, hdc_disk, hdc_walk, hdc_bdry_w, hdc_bdry_b⟩ := hDisks_props dc hdc
    obtain ⟨Φ, _, hCont_ω, hPer_ω, hImg_ω, _, _, _, _, _, _, hCap_dc, hContr_dc⟩ :=
      hDiskCapContract dc.1 dc.2 hdc_disk hdc_walk
    let ω : ℝ → (Fin N_v → ℝ) := fun t => Φ (sqPerimParam 1 (8 * t))
    let B_dc := surf2BdryCarrier N_v dc.1
    have hMaps_ω : Set.MapsTo ω (Set.Icc (0 : ℝ) 1) B_dc := by
      intro t ht
      dsimp only [B_dc]
      rw [← hImg_ω]
      exact ⟨t, ht, rfl⟩
    have hBne_dc : B_dc.Nonempty := ⟨ω 0, hMaps_ω ⟨le_rfl, by norm_num⟩⟩
    have hPreB_dc : IsPreconnected B_dc := by
      dsimp only [B_dc]
      rw [← hImg_ω]
      exact (convex_Icc (0 : ℝ) 1).isPreconnected.image ω hCont_ω
    obtain ⟨j, σ, γ, hσ_or, hContγ, hPerγ, hMapsγ, hSliceSubExt, hMuPos, hIffS0, hIffExt⟩ :=
      hClassifyRim B_dc ω hBne_dc hPreB_dc hCont_ω hPer_ω hMaps_ω
        (hCont_Dsimp.mono (hdc_bdry_w.trans hWhite_sub_wb))
        (hWhite_Dsimp.mono_left hdc_bdry_w)
        (hBlack_Dsimp.mono_left hdc_bdry_b)
    refine ⟨j, σ, γ, hσ_or, hContγ, hPerγ, hMapsγ, hMuPos, ?_, ?_, ?_⟩
    · intro hNullSlice
      refine ⟨hCap_dc S0_all (fun w => Pi_zero (D_simp w)) (hIffS0.mp hNullSlice), ?_⟩
      have hNullExtγ : IsZHNullhomotopicLoopIn (X_shell \ O_bic) γ :=
        hPushNull (f := id) continuousOn_id hSliceSubExt hNullSlice
      exact hCap_dc (X_shell \ O_bic) D_simp (hIffExt.mp hNullExtγ)
    · rintro ⟨G_A, hContGA, hMapsGA, hEqGA⟩
      exact hIffS0.mpr (hCongrNull (fun t ht => hEqGA (ω t) (hMaps_ω ht))
        (hContr_dc S0_all G_A hContGA hMapsGA))
    · rintro ⟨G_A, hContGA, hMapsGA, hEqGA⟩
      exact hIffExt.mpr (hCongrNull (fun t ht => hEqGA (ω t) (hMaps_ω ht))
        (hContr_dc (X_shell \ O_bic) G_A hContGA hMapsGA))

  let j_idx : Fin disks.length → Fin m := fun idx => Classical.choose (hPerDisk idx)
  let σ_idx : Fin disks.length → ℝ :=
    fun idx => Classical.choose (Classical.choose_spec (hPerDisk idx))
  let γ_idx : Fin disks.length → ℝ → (Fin N.n → ℝ) :=
    fun idx => Classical.choose (Classical.choose_spec (Classical.choose_spec (hPerDisk idx)))
  have hIdxSpec := fun idx : Fin disks.length =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPerDisk idx)))

  let IsEss : Fin disks.length → Prop :=
    fun idx => ¬ IsZHNullhomotopicLoopIn (Slice_j (j_idx idx) (σ_idx idx)) (γ_idx idx)
  letI : DecidablePred IsEss := Classical.decPred IsEss
  let E_idxs : Finset (Fin disks.length) := Finset.univ.filter IsEss
  have hNotMemE : ∀ {idx : Fin disks.length}, idx ∉ E_idxs →
      IsZHNullhomotopicLoopIn (Slice_j (j_idx idx) (σ_idx idx)) (γ_idx idx) := by
    intro idx hnE
    have hnEss : ¬ IsEss idx := fun hEss =>
      hnE (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hEss⟩)
    exact Classical.not_not.mp hnEss

  by_cases hE : E_idxs.Nonempty
  · 
    obtain ⟨idx_star, hMem_star, hMin_star⟩ :=
      Finset.exists_min_image E_idxs (fun idx => (disks[idx].1.toFinset).card) hE
    have hEss_star : IsEss idx_star := (Finset.mem_filter.mp hMem_star).2
    let dc_star := disks[idx_star]
    have hdc_star : dc_star ∈ disks := List.getElem_mem idx_star.isLt
    let strictSubs := disks.filter (fun dc => decide (dc.1.toFinset ⊂ dc_star.1.toFinset))
    let children := strictSubs.filter (fun dc =>
      decide (∀ dc' ∈ strictSubs, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
    let tris_A := dc_star.1.filter (fun f => decide (∀ dc ∈ children, f ∉ dc.1))
    obtain ⟨hMono_A, hBdry_in_A, hUnion_star, hDisj_child, hInter_child⟩ :=
      hChild_props dc_star hdc_star

    have hChildCaps : ∀ r : Fin children.length,
        (∃ G_s : (Fin N_v → ℝ) → (Fin N.n → ℝ),
          ContinuousOn G_s (surf2Carrier N_v children[r].1) ∧
          Set.MapsTo G_s (surf2Carrier N_v children[r].1) S0_all ∧
          (∀ w ∈ surf2BdryCarrier N_v children[r].1, G_s w = Pi_zero (D_simp w))) ∧
        (∃ G_e : (Fin N_v → ℝ) → (Fin N.n → ℝ),
          ContinuousOn G_e (surf2Carrier N_v children[r].1) ∧
          Set.MapsTo G_e (surf2Carrier N_v children[r].1) (X_shell \ O_bic) ∧
          (∀ w ∈ surf2BdryCarrier N_v children[r].1, G_e w = D_simp w)) := by
      intro r
      have hr_child : children[r] ∈ children := List.getElem_mem r.isLt
      have hr_strict : children[r] ∈ strictSubs := (List.mem_filter.mp hr_child).1
      obtain ⟨hr_disks, hr_dec⟩ := List.mem_filter.mp hr_strict
      have hr_ssub : children[r].1.toFinset ⊂ dc_star.1.toFinset := of_decide_eq_true hr_dec
      obtain ⟨k_r, hk_r, hEq_r⟩ := List.mem_iff_getElem.mp hr_disks
      let idx_r : Fin disks.length := ⟨k_r, hk_r⟩
      have hEq_idx : disks[idx_r] = children[r] := hEq_r
      have hCardLt : (disks[idx_r].1.toFinset).card < (disks[idx_star].1.toFinset).card := by
        rw [hEq_idx]
        exact Finset.card_lt_card hr_ssub
      have hnE_r : idx_r ∉ E_idxs := fun hInE =>
        Nat.not_le_of_gt hCardLt (hMin_star idx_r hInE)
      have hCaps := (hIdxSpec idx_r).2.2.2.2.2.1 (hNotMemE hnE_r)
      rwa [hEq_idx] at hCaps

    rcases hMono_A with hA_white | hA_black
    · 
      let G_child_ext : Fin children.length → (Fin N_v → ℝ) → (Fin N.n → ℝ) :=
        fun r => Classical.choose (hChildCaps r).2
      have hCarA_white : surf2Carrier N_v tris_A ⊆ surf2Carrier N_v tris_white :=
        hSurf2Mono hA_white
      obtain ⟨G_A, hContGA, hMapsGA, hEqGA⟩ :=
        hPaste dc_star.1 tris_A children (X_shell \ O_bic) D_simp G_child_ext
          hUnion_star hDisj_child hInter_child
          (hCont_Dsimp.mono (hCarA_white.trans hWhite_sub_wb))
          (hWhite_Dsimp.mono_left hCarA_white)
          (fun r => Classical.choose_spec (hChildCaps r).2)
      have hNullExt_star : IsZHNullhomotopicLoopIn (X_shell \ O_bic) (γ_idx idx_star) :=
        (hIdxSpec idx_star).2.2.2.2.2.2.2
          ⟨G_A, hContGA, hMapsGA, fun w hw => hEqGA w (hBdry_in_A hw)⟩
      exact ⟨j_idx idx_star, σ_idx idx_star, γ_idx idx_star,
        (hIdxSpec idx_star).1,
        (hIdxSpec idx_star).2.2.2.2.1 hEss_star,
        (hIdxSpec idx_star).2.1,
        (hIdxSpec idx_star).2.2.1,
        (hIdxSpec idx_star).2.2.2.1,
        hEss_star,
        hNullExt_star⟩
    · 
      exfalso
      let G_child_surf : Fin children.length → (Fin N_v → ℝ) → (Fin N.n → ℝ) :=
        fun r => Classical.choose (hChildCaps r).1
      have hCarA_black : surf2Carrier N_v tris_A ⊆ surf2Carrier N_v tris_black :=
        hSurf2Mono hA_black
      let f_B : (Fin N_v → ℝ) → (Fin N.n → ℝ) := fun w => Pi_zero (D_simp w)
      have hCont_fB : ContinuousOn f_B (surf2Carrier N_v tris_A) :=
        hCont_Pi0.comp (hCont_Dsimp.mono (hCarA_black.trans hBlack_sub_wb))
          (hBlack_Dsimp.mono_left hCarA_black)
      have hMaps_fB : Set.MapsTo f_B (surf2Carrier N_v tris_A) S0_all :=
        hMaps_Pi0.comp (hBlack_Dsimp.mono_left hCarA_black)
      obtain ⟨G_A, hContGA, hMapsGA, hEqGA⟩ :=
        hPaste dc_star.1 tris_A children S0_all f_B G_child_surf
          hUnion_star hDisj_child hInter_child hCont_fB hMaps_fB
          (fun r => Classical.choose_spec (hChildCaps r).1)
      have hNullSlice_star : IsZHNullhomotopicLoopIn (Slice_j (j_idx idx_star) (σ_idx idx_star))
          (γ_idx idx_star) :=
        (hIdxSpec idx_star).2.2.2.2.2.2.1
          ⟨G_A, hContGA, hMapsGA, fun w hw => hEqGA w (hBdry_in_A hw)⟩
      exact hEss_star hNullSlice_star

  · 
    let maxRoots := disks.filter (fun dc =>
      decide (∀ dc' ∈ disks, ¬ (dc.1.toFinset ⊂ dc'.1.toFinset)))
    let tris_root := (tris_white ++ tris_black).filter (fun f =>
      decide (∀ dc ∈ maxRoots, f ∉ dc.1))
    obtain ⟨hRoot_white, hOuter_in_root, hUnion_root, hDisj_root, hInter_root⟩ := hRoot_props

    have hRootCaps : ∀ r : Fin maxRoots.length,
        ∃ G_e : (Fin N_v → ℝ) → (Fin N.n → ℝ),
          ContinuousOn G_e (surf2Carrier N_v maxRoots[r].1) ∧
          Set.MapsTo G_e (surf2Carrier N_v maxRoots[r].1) (X_shell \ O_bic) ∧
          (∀ w ∈ surf2BdryCarrier N_v maxRoots[r].1, G_e w = D_simp w) := by
      intro r
      have hr_disks : maxRoots[r] ∈ disks :=
        (List.mem_filter.mp (List.getElem_mem r.isLt)).1
      obtain ⟨k_r, hk_r, hEq_r⟩ := List.mem_iff_getElem.mp hr_disks
      let idx_r : Fin disks.length := ⟨k_r, hk_r⟩
      have hEq_idx : disks[idx_r] = maxRoots[r] := hEq_r
      have hnE_r : idx_r ∉ E_idxs := fun hInE => hE ⟨idx_r, hInE⟩
      have hCap := ((hIdxSpec idx_r).2.2.2.2.2.1 (hNotMemE hnE_r)).2
      rwa [hEq_idx] at hCap

    let G_root_sub : Fin maxRoots.length → (Fin N_v → ℝ) → (Fin N.n → ℝ) :=
      fun r => Classical.choose (hRootCaps r)
    have hCarRoot_white : surf2Carrier N_v tris_root ⊆ surf2Carrier N_v tris_white :=
      hSurf2Mono hRoot_white
    obtain ⟨G_root, hContGroot, hMapsGroot, hEqGroot⟩ :=
      hPaste (tris_white ++ tris_black) tris_root maxRoots (X_shell \ O_bic) D_simp G_root_sub
        hUnion_root hDisj_root hInter_root
        (hCont_Dsimp.mono (hCarRoot_white.trans hWhite_sub_wb))
        (hWhite_Dsimp.mono_left hCarRoot_white)
        (fun r => Classical.choose_spec (hRootCaps r))

    obtain ⟨Φ_out, θ_out, _, _, _, _, hContθ_out, hθ0_out, hθ1_out, hMapsθ_out, hLoopΦ_out,
        _, hContr_out⟩ :=
      hDiskCapContract (tris_white ++ tris_black) cyc_outer hDisk_wb hWalk_wb
    have hNull_Gout := hContr_out (X_shell \ O_bic) G_root hContGroot hMapsGroot
    have hNull32 : IsZHNullhomotopicLoopIn (X_shell \ O_bic)
        (fun t => bic_fam j₀ (α₀ (θ_out t), 3 / 2)) := by
      refine hCongrNull ?_ hNull_Gout
      intro t ht
      have hθt : θ_out t ∈ Set.Icc (0 : ℝ) 1 := hMapsθ_out ht
      have hLoop_t : Φ_out (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc_outer (θ_out t) :=
        hLoopΦ_out t ht
      dsimp only
      rw [hLoop_t, hEqGroot _ (hOuter_in_root (θ_out t) hθt), hOuter_Dsimp (θ_out t) hθt]

    let γ₀ : ℝ → (Fin N.n → ℝ) := fun t => bic_fam j₀ (α₀ t, 1)
    have h1_in_2 : (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
    have hContγ₀ : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) :=
      (hSurf_all j₀).2.2.2.2.1.comp (hCont_α₀.prodMk continuousOn_const)
        (fun t ht => ⟨hMaps_α₀ ht, h1_in_2⟩)
    have hPerγ₀ : γ₀ 0 = γ₀ 1 := by dsimp only [γ₀]; rw [hPer_α₀]
    have hMapsγ₀ : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (Slice_j j₀ 1) :=
      fun t ht => ⟨(α₀ t, 1), ⟨hMaps_α₀ ht, rfl⟩, rfl⟩
    have hNotNullγ₀ : ¬ IsZHNullhomotopicLoopIn (Slice_j j₀ 1) γ₀ := by
      intro hNull
      have hSliceSub : Slice_j j₀ 1 ⊆ K_j j₀ :=
        Set.image_mono (Set.prod_mono_right fun _ hs => by
          rw [Set.mem_singleton_iff.mp hs]; exact h1_in_2)
      let proj₀ : (Fin N.n → ℝ) → (Fin (S_fam j₀).n → ℝ) := fun w => (bic_inv j₀ w).1
      have hContP : ContinuousOn proj₀ (Slice_j j₀ 1) :=
        (continuous_fst.comp_continuousOn (hContBicInv j₀)).mono hSliceSub
      have hMapsP : Set.MapsTo proj₀ (Slice_j j₀ 1) (S_fam j₀).carrier :=
        fun w hw => (hBicInv_right j₀ (hSliceSub hw)).1.1
      refine hNotNull_α₀ (hCongrNull ?_ (hPushNull hContP hMapsP hNull))
      intro t ht
      dsimp only [proj₀, γ₀]
      rw [hBicInv_left j₀ ⟨hMaps_α₀ ht, h1_in_2⟩]
    have hMuPos₀ : 0 < pecsSurfCompMu (S_fam j₀) :=
      hSliceMuPos j₀ 1 h1_in_2 γ₀ hContγ₀ hPerγ₀ hMapsγ₀ hNotNullγ₀
    let τ_slide : ℝ × ℝ → ℝ := fun ut => (1 - ut.1) * ut.2 + ut.1 * θ_out ut.2
    have hMapsτ : Set.MapsTo τ_slide Q_sq (Set.Icc (0 : ℝ) 1) := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      have hθt := hMapsθ_out ht
      simpa only [τ_slide, smul_eq_mul] using
        (convex_Icc (0 : ℝ) 1) ht hθt (by linarith [hu.2]) hu.1 (by ring)
    have hContτ : ContinuousOn τ_slide Q_sq :=
      ((continuousOn_const.sub continuous_fst.continuousOn).mul continuous_snd.continuousOn).add
        (continuous_fst.continuousOn.mul (hContθ_out.comp continuous_snd.continuousOn fun _ h => h.2))
    let H_slide : ℝ × ℝ → (Fin N.n → ℝ) :=
      fun ut => bic_fam j₀ (α₀ (τ_slide ut), 1 + (1 / 2 : ℝ) * ut.1)
    have hIn_slide : ∀ ut ∈ Q_sq,
        (α₀ (τ_slide ut), 1 + (1 / 2 : ℝ) * ut.1) ∈ (S_fam j₀).carrier ×ˢ I_half true := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      exact ⟨hMaps_α₀ (hMapsτ ⟨hu, ht⟩),
        by dsimp only [I_half]; constructor <;> linarith [hu.1, hu.2]⟩
    have hContSlide : ContinuousOn H_slide Q_sq :=
      (hSurf_all j₀).2.2.2.2.1.comp
        ((hCont_α₀.comp hContτ hMapsτ).prodMk
          (continuousOn_const.add (continuousOn_const.mul continuous_fst.continuousOn)))
        (fun ut hut => Set.prod_mono_right (hIhalf_sub true) (hIn_slide ut hut))
    refine ⟨j₀, 1, γ₀, Or.inr rfl, hMuPos₀, hContγ₀, hPerγ₀, hMapsγ₀, hNotNullγ₀, ?_⟩
    refine hFreeConcat H_slide hContSlide
      (fun u hu t ht => hKhalf_ext j₀ true ⟨_, hIn_slide (u, t) ⟨hu, ht⟩, rfl⟩)
      (fun u _ => ?_) (fun t _ => ⟨?_, ?_⟩) hNull32
    · dsimp only [H_slide, τ_slide]
      rw [hθ0_out, hθ1_out]
      have h0 : (1 - u) * 0 + u * 0 = (0 : ℝ) := by ring
      have h1 : (1 - u) * 1 + u * 1 = (1 : ℝ) := by ring
      rw [h0, h1, hPer_α₀]
    · dsimp only [H_slide, τ_slide, γ₀]
      have h0 : (1 - (0 : ℝ)) * t + 0 * θ_out t = t := by ring
      have h1 : (1 : ℝ) + 1 / 2 * 0 = 1 := by ring
      rw [h0, h1]
    · dsimp only [H_slide, τ_slide]
      have h0 : (1 - (1 : ℝ)) * t + 1 * θ_out t = θ_out t := by ring
      have h1 : (1 : ℝ) + 1 / 2 * 1 = 3 / 2 := by ring
      rw [h0, h1]


theorem non_sphere_surface_essential_loop_and_innermost_disk : PECSPunctured2SphereContractibleProp ∧
    (∀ (S : PBTCCombSurf2),
      IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) ∧
    (∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ))
      (Φ : (Fin N.n → ℝ) → Torus3)
      (u_N : Fin N.n → ℝ)
      (r_lo r_hi c_in c_out : ℝ),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      0 < pecsFamMu S_fam →
      ContinuousOn Φ N.carrier →
      Set.InjOn Φ N.carrier →
      (0 < r_lo ∧ r_lo ≤ r_hi ∧ r_hi < 1 / 4) →
      (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        pecsPunctureDist (Φ (bic_fam j q)) ∈ Set.Icc r_lo r_hi ∧
        pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
      ({p : Torus3 | pecsPunctureDist p ∈ Set.Icc r_lo r_hi} ⊆
        Φ '' {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out}) →
      ∃ (j_a : Fin m) (σ : ℝ) (γ₀ : ℝ → (Fin N.n → ℝ)),
        (σ = -1 ∨ σ = 1) ∧
        0 < pecsSurfCompMu (S_fam j_a) ∧
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
        γ₀ 0 = γ₀ 1 ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) ∧
        ¬ IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) γ₀ ∧
        IsZHNullhomotopicLoopIn
          ({w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} \
            (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)))
          γ₀) :=
by
  have hSphereContr : PECSPunctured2SphereContractibleProp :=
    pecs_comb_2sphere_puncture_contractible comb_disk2_square_pl_param
  obtain ⟨hEulerLe2, hExAlpha⟩ := pecs_surf2_euler_le_two_and_essential_loop
  refine ⟨hSphereContr, hEulerLe2, ?_⟩
  intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out Φ u_N r_lo r_hi c_in c_out
    _hStar hSep hMu hContΦ hInjΦ hr hBicShell hCover
  let X_shell : Set (Fin N.n → ℝ) :=
    {w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out}
  let O_bic : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)

  
  have hCompSimp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hClosed : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          ((⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
           {w : Fin n → ℝ | ∑ i : Fin n, w i = 1}) ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact and_assoc.symm
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hSet : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hSet]
        exact isClosed_univ
      · have hSet : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hSet]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw
    rw [Set.mem_univ_pi]
    intro i
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCompN : IsCompact N.carrier := by
    have hEq : N.carrier = ⋃ t ∈ N.tets.toFinset, zhSimplexCarrier N.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact N.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hCompSimp N.n (zhTetFinset t)

  have hCompS : ∀ j : Fin m, IsCompact (S_fam j).carrier := by
    intro j
    have hEq : (S_fam j).carrier =
        ⋃ f ∈ (S_fam j).tris.toFinset, zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) := by
      ext w
      simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact (S_fam j).tris.toFinset.finite_toSet.isCompact_biUnion fun f _ =>
      hCompSimp (S_fam j).n (pbtcTriFinset f)

  
  have hQuotCont : ∀ {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      [TopologicalSpace γ] {Q : Set α} {q : α → β} {h : α → γ} {g : β → γ},
      IsCompact Q → IsClosed Q → ContinuousOn q Q → ContinuousOn h Q →
      (∀ x ∈ Q, g (q x) = h x) → ContinuousOn g (q '' Q) := by
    intro α β γ _ _ _ _ Q q h g hCompQ hClosedQ hCont_q hCont_h hComm
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hClosedPre : IsClosed (Q ∩ h ⁻¹' C) :=
      hCont_h.preimage_isClosed_of_isClosed hClosedQ hC
    have hCompPre : IsCompact (Q ∩ h ⁻¹' C) :=
      hCompQ.of_isClosed_subset hClosedPre Set.inter_subset_left
    have hCompImg : IsCompact (q '' (Q ∩ h ⁻¹' C)) :=
      hCompPre.image_of_continuousOn (hCont_q.mono Set.inter_subset_left)
    refine ⟨q '' (Q ∩ h ⁻¹' C), hCompImg.isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy_mem, ⟨x, hxQ, rfl⟩⟩
      refine ⟨⟨x, ⟨hxQ, ?_⟩, rfl⟩, ⟨x, hxQ, rfl⟩⟩
      change h x ∈ C
      rw [← hComm x hxQ]
      exact hy_mem
    · rintro ⟨⟨x, ⟨hxQ, hxC⟩, rfl⟩, _⟩
      refine ⟨?_, ⟨x, hxQ, rfl⟩⟩
      change g (q x) ∈ C
      rw [hComm x hxQ]
      exact hxC

  
  have hSumNe : ∑ j : Fin m, pecsSurfCompMu (S_fam j) ≠ 0 := by
    dsimp only [pecsFamMu] at hMu
    omega
  obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
  have hEuler_j0 : pecsSurfEuler (S_fam j₀) < 2 := by
    by_contra hGe2
    apply hj₀_ne
    dsimp only [pecsSurfCompMu, pecsSurfBetti1]
    have hb0 : (2 - pecsSurfEuler (S_fam j₀)).toNat = 0 := by omega
    simp [hb0]
  have hSurf_j := hSep.2.2.2.2.2.2.2.2.2.1
  have hSurf_j0 := hSurf_j j₀
  obtain ⟨α₀, hCont_α₀, hLoop_α₀, hMaps_α₀, hNotNull_α₀⟩ :=
    hExAlpha (S_fam j₀) hSurf_j0.1 hSurf_j0.2.1 hEuler_j0

  let β₀ : ℝ → (Fin N.n → ℝ) := fun t => bic_fam j₀ (α₀ t, 3 / 2)
  have hMaps_pair0 : Set.MapsTo (fun t : ℝ => (α₀ t, (3 / 2 : ℝ))) (Set.Icc (0 : ℝ) 1)
      ((S_fam j₀).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
    intro t ht
    exact ⟨hMaps_α₀ ht, by norm_num, by norm_num⟩
  have hCont_β₀ : ContinuousOn β₀ (Set.Icc (0 : ℝ) 1) :=
    hSurf_j0.2.2.2.2.1.comp (hCont_α₀.prodMk continuousOn_const) hMaps_pair0
  have hLoop_β₀ : β₀ 0 = β₀ 1 := by
    dsimp only [β₀]
    rw [hLoop_α₀]
  have hMaps_β₀_K : Set.MapsTo β₀ (Set.Icc (0 : ℝ) 1) N.carrier := by
    intro t ht
    exact (hSurf_j0.2.2.2.2.2.2.1 (hMaps_pair0 ht)).1
  have hDist_β₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pecsPunctureDist (Φ (β₀ t)) ∈ Set.Icc r_lo r_hi := fun t ht =>
    (hBicShell j₀ (α₀ t, 3 / 2) (hMaps_pair0 ht)).1
  have hCover_X : {p : Torus3 | pecsPunctureDist p ∈ Set.Icc r_lo r_hi} ⊆ Φ '' X_shell := by
    refine hCover.trans (Set.image_mono ?_)
    rintro w ⟨⟨hwN, _⟩, hwEval⟩
    exact ⟨hwN, hwEval⟩
  have hNull_β₀ : IsZHNullhomotopicLoopIn X_shell β₀ :=
    pecs_punctured_shell_loop_nullhomotopic N.n N.carrier X_shell Φ r_lo r_hi β₀
      hCompN (fun _ hw => hw.1) hContΦ hInjΦ hr hCover_X
      hCont_β₀ hLoop_β₀ hMaps_β₀_K hDist_β₀
  rcases hNull_β₀ with ⟨H_shell, p_base, hp_base, hCont_H, hMaps_H, hPer_H, hEnd_H⟩

  
  let perim01 : ℝ → ℝ × ℝ := fun t =>
    (max (-1 : ℝ) (min 1 (3 - 8 * t)) + max 0 (8 * t - 6),
     max (-1 : ℝ) (min 1 (-1 + 8 * t) - max 0 (8 * t - 4)))
  have hCont_perim01 : Continuous perim01 := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_id)))).add
        (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
    · exact continuous_const.max ((continuous_const.min
        (continuous_const.add (continuous_const.mul continuous_id))).sub
        (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)))
  have hPerim_seg1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → perim01 t = (1, -1 + 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 1 := min_eq_left (by linarith)
    have h2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = -1 + 8 * t := min_eq_right (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    have h6 : max (-1 : ℝ) (-1 + 8 * t - 0) = -1 + 8 * t := by
      rw [sub_zero]; exact max_eq_right (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6, add_zero]
  have hPerim_seg2 : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 → perim01 t = (3 - 8 * t, 1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = 3 - 8 * t := max_eq_right (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
    have h6 : max (-1 : ℝ) (1 - 0) = 1 := by norm_num
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6, add_zero]
  have hPerim_seg3 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 3 / 4 → perim01 t = (-1, 5 - 8 * t) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = -1 := max_eq_left (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    have h6 : max (-1 : ℝ) (1 - (8 * t - 4)) = 5 - 8 * t := by
      rw [show (1 : ℝ) - (8 * t - 4) = 5 - 8 * t by ring]
      exact max_eq_right (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6, add_zero]
  have hPerim_seg4 : ∀ t : ℝ, 3 / 4 ≤ t → t ≤ 1 → perim01 t = (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have h1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
    have h2 : max (-1 : ℝ) (3 - 8 * t) = -1 := max_eq_left (by linarith)
    have h3 : max (0 : ℝ) (8 * t - 6) = 8 * t - 6 := max_eq_right (by linarith)
    have h4 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
    have h5 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
    have h6 : max (-1 : ℝ) (1 - (8 * t - 4)) = -1 := max_eq_left (by linarith)
    dsimp only [perim01]
    rw [h1, h2, h3, h4, h5, h6]
    ext <;> dsimp <;> ring

  have hPerim_eq_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, perim01 t = sqPerimParam 1 (8 * t) := by
    rintro t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt1 | rfl
    · have hfl : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [show (8 * t) / (8 * (1 : ℝ)) = t by ring, Int.floor_eq_iff]
        norm_num
        exact ⟨ht0, hlt1⟩
      by_cases h14 : t < 1 / 4
      · rw [hPerim_seg1 t ht0 (le_of_lt h14)]
        simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl,
          Int.cast_zero, mul_zero, sub_zero]
        rw [if_pos (by linarith)]
      · by_cases h12 : t < 1 / 2
        · rw [hPerim_seg2 t (not_lt.mp h14) (le_of_lt h12)]
          simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl,
            Int.cast_zero, mul_zero, sub_zero]
          rw [if_neg (by linarith), if_pos (by linarith)]
          ext <;> dsimp <;> ring
        · by_cases h34 : t < 3 / 4
          · rw [hPerim_seg3 t (not_lt.mp h12) (le_of_lt h34)]
            simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl,
              Int.cast_zero, mul_zero, sub_zero]
            rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
            ext <;> dsimp <;> ring
          · rw [hPerim_seg4 t (not_lt.mp h34) (le_of_lt hlt1)]
            simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl,
              Int.cast_zero, mul_zero, sub_zero]
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
            ext <;> dsimp <;> ring
    · rw [hPerim_seg4 1 (by norm_num) le_rfl]
      have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by norm_num
      simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl1, Int.cast_one]
      norm_num

  have hPerim_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      max (|(perim01 t).1|) (|(perim01 t).2|) = 1 := by
    rintro t ⟨ht0, ht1⟩
    by_cases h14 : t ≤ 1 / 4
    · rw [hPerim_seg1 t ht0 h14, abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · by_cases h12 : t ≤ 1 / 2
      · rw [hPerim_seg2 t (le_of_not_ge h14) h12, abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · by_cases h34 : t ≤ 3 / 4
        · rw [hPerim_seg3 t (le_of_not_ge h12) h34, abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hPerim_seg4 t (le_of_not_ge h34) ht1, abs_neg, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hPerim_inj : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      perim01 t₁ = perim01 t₂ →
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
    rintro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hEq
    have hCases : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (0 ≤ t ∧ t ≤ 1 / 4 ∧ perim01 t = (1, -1 + 8 * t)) ∨
        (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ perim01 t = (3 - 8 * t, 1)) ∨
        (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ perim01 t = (-1, 5 - 8 * t)) ∨
        (3 / 4 ≤ t ∧ t ≤ 1 ∧ perim01 t = (-7 + 8 * t, -1)) := by
      intro t h0 h1
      by_cases c1 : t ≤ 1 / 4
      · exact Or.inl ⟨h0, c1, hPerim_seg1 t h0 c1⟩
      · by_cases c2 : t ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨le_of_not_ge c1, c2, hPerim_seg2 t (le_of_not_ge c1) c2⟩)
        · by_cases c3 : t ≤ 3 / 4
          · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge c2, c3, hPerim_seg3 t (le_of_not_ge c2) c3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_ge c3, h1, hPerim_seg4 t (le_of_not_ge c3) h1⟩))
    rcases hCases t₁ ht₁0 ht₁1 with ⟨_, _, e1⟩ | ⟨_, _, e1⟩ | ⟨_, _, e1⟩ | ⟨_, _, e1⟩ <;>
    rcases hCases t₂ ht₂0 ht₂1 with ⟨_, _, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, e2⟩ <;>
    rw [e1, e2, Prod.mk.injEq] at hEq
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exfalso; linarith
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exfalso; linarith
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

  have hPerim_surj : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, perim01 t = p := by
    rintro ⟨x, y⟩ ⟨hx_abs, hy_abs⟩ hmax
    dsimp only at hx_abs hy_abs hmax
    rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
    rcases max_choice (|x|) (|y|) with hmx | hmy
    · rw [hmx] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with rfl | rfl
      · refine ⟨(1 + y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_seg1 ((1 + y) / 8) (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
      · refine ⟨(5 - y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_seg3 ((5 - y) / 8) (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
    · rw [hmy] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with rfl | rfl
      · refine ⟨(3 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_seg2 ((3 - x) / 8) (by linarith) (by linarith)]
        ext <;> dsimp <;> ring
      · refine ⟨(7 + x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim_seg4 ((7 + x) / 8) (by linarith) (by linarith)]
        ext <;> dsimp <;> ring

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let q_sq : ℝ × ℝ → ℝ × ℝ := fun st => (1 - st.1) • perim01 st.2
  have hCont_qsq : Continuous q_sq :=
    (continuous_const.sub continuous_fst).smul (hCont_perim01.comp continuous_snd)
  have hImg_qsq : q_sq '' Q_sq = closedSquare2 1 := by
    ext z
    constructor
    · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
      have h1s0 : 0 ≤ 1 - s := by linarith
      have hnorm := hPerim_norm t ht
      have hp1 : |(perim01 t).1| ≤ 1 := by linarith [le_max_left (|(perim01 t).1|) (|(perim01 t).2|)]
      have hp2 : |(perim01 t).2| ≤ 1 := by linarith [le_max_right (|(perim01 t).1|) (|(perim01 t).2|)]
      refine ⟨?_, ?_⟩
      · change |(1 - s) * (perim01 t).1| ≤ 1
        rw [abs_mul, abs_of_nonneg h1s0]
        nlinarith [abs_nonneg (perim01 t).1]
      · change |(1 - s) * (perim01 t).2| ≤ 1
        rw [abs_mul, abs_of_nonneg h1s0]
        nlinarith [abs_nonneg (perim01 t).2]
    · rintro ⟨hz1, hz2⟩
      let r : ℝ := max (|z.1|) (|z.2|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg z.1) (le_max_left _ _)
      have hr1 : r ≤ 1 := max_le hz1 hz2
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · have hz10 : z.1 = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_left _ _) hr_zero.symm.le) (abs_nonneg _))
        have hz20 : z.2 = 0 := abs_eq_zero.mp (le_antisymm
          (le_trans (le_max_right _ _) hr_zero.symm.le) (abs_nonneg _))
        refine ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
        dsimp only [q_sq]
        ext <;> simp [hz10, hz20]
      · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        let p_unit : ℝ × ℝ := (z.1 / r, z.2 / r)
        have hp_sq : p_unit ∈ closedSquare2 1 := by
          refine ⟨?_, ?_⟩
          · dsimp only [p_unit]
            rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            exact le_max_left _ _
          · dsimp only [p_unit]
            rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            exact le_max_right _ _
        have hp_max : max (|p_unit.1|) (|p_unit.2|) = 1 := by
          dsimp only [p_unit]
          rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
            ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr_pos))]
          exact mul_inv_cancel₀ hr_ne
        obtain ⟨t, ht, hpt⟩ := hPerim_surj p_unit hp_sq hp_max
        refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
        dsimp only [q_sq]
        rw [hpt]
        ext <;> dsimp [p_unit] <;> field_simp [hr_ne] <;> ring

  have hFiber_H : ∀ q₁ ∈ Q_sq, ∀ q₂ ∈ Q_sq, q_sq q₁ = q_sq q₂ → H_shell q₁ = H_shell q₂ := by
    rintro ⟨s₁, t₁⟩ ⟨⟨hs₁0, hs₁1⟩, ht₁⟩ ⟨s₂, t₂⟩ ⟨⟨hs₂0, hs₂1⟩, ht₂⟩ hEq
    have hmax_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        max (|(q_sq (s, t)).1|) (|(q_sq (s, t)).2|) = 1 - s := by
      intro s hs0 hs1 t ht
      have h1s : 0 ≤ 1 - s := by linarith
      change max (|(1 - s) * (perim01 t).1|) (|(1 - s) * (perim01 t).2|) = 1 - s
      rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s,
        hPerim_norm t ht, mul_one]
    have hs_eq : s₁ = s₂ := by
      have hm := congrArg (fun p : ℝ × ℝ => max (|p.1|) (|p.2|)) hEq
      rw [hmax_eq s₁ hs₁0 hs₁1 t₁ ht₁, hmax_eq s₂ hs₂0 hs₂1 t₂ ht₂] at hm
      linarith
    subst hs_eq
    rcases eq_or_lt_of_le hs₁1 with rfl | hslt
    · rw [(hEnd_H t₁ ht₁).2, (hEnd_H t₂ ht₂).2]
    · have h1s_ne : (1 : ℝ) - s₁ ≠ 0 := by linarith
      have hp_eq : perim01 t₁ = perim01 t₂ := by
        dsimp only [q_sq] at hEq
        exact smul_right_inj h1s_ne |>.mp hEq
      rcases hPerim_inj t₁ ht₁ t₂ ht₂ hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hPer_H s₁ ⟨hs₁0, le_of_lt hslt⟩
      · exact (hPer_H s₁ ⟨hs₁0, le_of_lt hslt⟩).symm

  let D₁ : ℝ × ℝ → (Fin N.n → ℝ) := fun z =>
    @dite _ (∃ q ∈ Q_sq, q_sq q = z) (Classical.propDecidable _)
      (fun hz => H_shell (Classical.choose hz)) (fun _ => p_base)
  have hD₁_comm : ∀ q ∈ Q_sq, D₁ (q_sq q) = H_shell q := by
    intro q hq
    have hex : ∃ q' ∈ Q_sq, q_sq q' = q_sq q := ⟨q, hq, rfl⟩
    dsimp only [D₁]
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact hFiber_H _ hspec.1 q hq hspec.2
  have hCont_D₁ : ContinuousOn D₁ (closedSquare2 1) := by
    rw [← hImg_qsq]
    exact hQuotCont (isCompact_Icc.prod isCompact_Icc) (isClosed_Icc.prod isClosed_Icc)
      hCont_qsq.continuousOn hCont_H hD₁_comm
  have hMaps_D₁ : Set.MapsTo D₁ (closedSquare2 1) X_shell := by
    intro z hz
    rw [← hImg_qsq] at hz
    rcases hz with ⟨⟨s, t⟩, hst, rfl⟩
    rw [hD₁_comm (s, t) hst]
    exact hMaps_H s hst.1 t hst.2
  have hBdry_D₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, D₁ (sqPerimParam 1 (8 * t)) = β₀ t := by
    intro t ht
    rw [← hPerim_eq_sq t ht]
    have hq0 : q_sq (0, t) = perim01 t := by simp [q_sq]
    rw [← hq0, hD₁_comm (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩]
    exact (hEnd_H t ht).1

  
  let Dom_j : (j : Fin m) → Set ((Fin (S_fam j).n → ℝ) × ℝ) :=
    fun j => (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2
  let K_j : Fin m → Set (Fin N.n → ℝ) := fun j => bic_fam j '' Dom_j j
  have hCompDom : ∀ j : Fin m, IsCompact (Dom_j j) :=
    fun j => (hCompS j).prod isCompact_Icc
  have hCompKj : ∀ j : Fin m, IsCompact (K_j j) :=
    fun j => (hCompDom j).image_of_continuousOn (hSurf_j j).2.2.2.2.1
  let s_abs_j : Fin m → (Fin N.n → ℝ) → ℝ := fun j w =>
    @dite _ (∃ q ∈ Dom_j j, bic_fam j q = w) (Classical.propDecidable _)
      (fun hw => |(Classical.choose hw).2|) (fun _ => 2)
  have hs_abs_eval : ∀ (j : Fin m) (q : (Fin (S_fam j).n → ℝ) × ℝ),
      q ∈ Dom_j j → s_abs_j j (bic_fam j q) = |q.2| := by
    intro j q hq
    have hex : ∃ q' ∈ Dom_j j, bic_fam j q' = bic_fam j q := ⟨q, hq, rfl⟩
    dsimp only [s_abs_j]
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    have hEq_q : Classical.choose hex = q :=
      (hSurf_j j).2.2.2.2.2.1 hspec.1 hq hspec.2
    rw [hEq_q]
  have hCont_sabs : ∀ j : Fin m, ContinuousOn (s_abs_j j) (K_j j) := by
    intro j
    exact hQuotCont (hCompDom j) (hCompDom j).isClosed (hSurf_j j).2.2.2.2.1
      (continuous_abs.comp continuous_snd).continuousOn (hs_abs_eval j)

  let ρ_amb : (Fin N.n → ℝ) → ℝ := fun w =>
    @dite _ (∃ j : Fin m, w ∈ K_j j) (Classical.propDecidable _)
      (fun hj => s_abs_j (Classical.choose hj) w) (fun _ => 2)
  have hDisjBic := hSep.2.2.2.2.2.2.2.2.2.2.1
  have hρ_on_Kj : ∀ (j : Fin m), ∀ w ∈ K_j j, ρ_amb w = s_abs_j j w := by
    intro j w hw
    have hex : ∃ j' : Fin m, w ∈ K_j j' := ⟨j, hw⟩
    dsimp only [ρ_amb]
    rw [dif_pos hex]
    have hj_spec : w ∈ K_j (Classical.choose hex) := Classical.choose_spec hex
    have hj_eq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisjBic (Classical.choose hex) j hne) hj_spec hw
    rw [hj_eq]
  have hρ_bic_eval : ∀ (j : Fin m) (q : (Fin (S_fam j).n → ℝ) × ℝ),
      q ∈ Dom_j j → ρ_amb (bic_fam j q) = |q.2| := by
    intro j q hq
    rw [hρ_on_Kj j (bic_fam j q) ⟨q, hq, rfl⟩, hs_abs_eval j q hq]

  let K_all : Set (Fin N.n → ℝ) := ⋃ j : Fin m, K_j j
  have hClosed_Kall : IsClosed K_all :=
    isClosed_iUnion_of_finite fun j => (hCompKj j).isClosed
  have hCont_ρ_Kall : ContinuousOn ρ_amb K_all := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    let F : Set (Fin N.n → ℝ) := ⋃ j : Fin m, (s_abs_j j ⁻¹' C ∩ K_j j)
    have hClosedF : IsClosed F :=
      isClosed_iUnion_of_finite fun j => by
        rw [Set.inter_comm]
        exact (hCont_sabs j).preimage_isClosed_of_isClosed (hCompKj j).isClosed hC
    refine ⟨F, hClosedF, ?_⟩
    ext w
    simp only [K_all, F, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨hwC, j, hwKj⟩
      rw [hρ_on_Kj j w hwKj] at hwC
      exact ⟨⟨j, hwC, hwKj⟩, ⟨j, hwKj⟩⟩
    · rintro ⟨⟨j, hwC, hwKj⟩, _⟩
      rw [hρ_on_Kj j w hwKj]
      exact ⟨hwC, j, hwKj⟩

  let F_far : Set (Fin N.n → ℝ) :=
    N.carrier \ (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2))
  have hClosed_Ffar : IsClosed F_far := by
    let O₂ : Fin m → Set (Fin N.n → ℝ) :=
      fun j => Classical.choose (hSurf_j j).2.2.2.2.2.2.2.2.2.1
    have hO₂_open : ∀ j : Fin m, IsOpen (O₂ j) :=
      fun j => (Classical.choose_spec (hSurf_j j).2.2.2.2.2.2.2.2.2.1).1
    have hO₂_inter : ∀ j : Fin m,
        O₂ j ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2) :=
      fun j => (Classical.choose_spec (hSurf_j j).2.2.2.2.2.2.2.2.2.1).2
    have hEq_Ffar : F_far = N.carrier ∩ (⋃ j : Fin m, O₂ j)ᶜ := by
      ext w
      simp only [F_far, Set.mem_diff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨hwN, hnot⟩
        refine ⟨hwN, ?_⟩
        rintro ⟨j, hwOj⟩
        apply hnot
        refine ⟨j, ?_⟩
        rw [← hO₂_inter j]
        exact ⟨hwOj, hwN⟩
      · rintro ⟨hwN, hnot⟩
        refine ⟨hwN, ?_⟩
        rintro ⟨j, hwImg⟩
        apply hnot
        rw [← hO₂_inter j] at hwImg
        exact ⟨j, hwImg.1⟩
    rw [hEq_Ffar]
    exact hCompN.isClosed.inter (isOpen_iUnion hO₂_open).isClosed_compl

  have hρ_on_Ffar : ∀ w ∈ F_far, ρ_amb w = 2 := by
    rintro w ⟨hwN, hnot⟩
    by_cases hex : ∃ j : Fin m, w ∈ K_j j
    · rcases hex with ⟨j, ⟨u, s⟩, ⟨hu, hs_lo, hs_hi⟩, rfl⟩
      rw [hρ_bic_eval j (u, s) ⟨hu, hs_lo, hs_hi⟩]
      have hs_not_oo : ¬ (-2 < s ∧ s < 2) := by
        intro h_oo
        exact hnot (Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, h_oo⟩, rfl⟩⟩)
      rcases lt_or_eq_of_le hs_lo with hgt | rfl
      · rcases lt_or_eq_of_le hs_hi with hlt | rfl
        · exfalso; exact hs_not_oo ⟨hgt, hlt⟩
        · norm_num
      · norm_num
    · dsimp only [ρ_amb]
      exact dif_neg hex

  have hCont_ρ_Ffar : ContinuousOn ρ_amb F_far :=
    continuousOn_const.congr fun w hw => hρ_on_Ffar w hw
  have hUnion_N : K_all ∪ F_far = N.carrier := by
    ext w
    constructor
    · rintro (hwK | hwF)
      · rcases Set.mem_iUnion.mp hwK with ⟨j, q, hq, rfl⟩
        exact ((hSurf_j j).2.2.2.2.2.2.1 hq).1
      · exact hwF.1
    · intro hwN
      by_cases hwK : w ∈ K_all
      · exact Or.inl hwK
      · refine Or.inr ⟨hwN, fun hwO => hwK ?_⟩
        rcases Set.mem_iUnion.mp hwO with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, Set.Ioo_subset_Icc_self hs⟩, rfl⟩⟩
  have hCont_ρ : ContinuousOn ρ_amb N.carrier := by
    rw [← hUnion_N]
    exact hCont_ρ_Kall.union_of_isClosed hCont_ρ_Ffar hClosed_Kall hClosed_Ffar

  
  have hCompSq : IsCompact (closedSquare2 1) := by
    have hEqSq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEqSq]
    exact isCompact_Icc.prod isCompact_Icc
  let f_ht : ℝ × ℝ → ℝ := fun p => ρ_amb (D₁ p)
  have hCont_fht : ContinuousOn f_ht (closedSquare2 1) :=
    hCont_ρ.comp hCont_D₁ fun p hp => (hMaps_D₁ hp).1
  have hUnif : UniformContinuousOn f_ht (closedSquare2 1) :=
    hCompSq.uniformContinuousOn_of_continuous hCont_fht
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hUnif (1 / 8) (by norm_num)

  let G : ℕ := Nat.ceil (1 / δ) + 1
  have hG : 1 ≤ G := Nat.le_add_left 1 _
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_step : 1 / (G : ℝ) < δ := by
    rw [div_lt_iff₀ hG_pos, ← div_lt_iff₀' hδ_pos]
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have hcast : (G : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by
      dsimp only [G]
      push_cast
      rfl
    linarith

  let gridPt : GridVert G → ℝ × ℝ :=
    fun u => (-1 + (u.1.val : ℝ) / (G : ℝ), -1 + (u.2.val : ℝ) / (G : ℝ))
  have hGridPt_mem : ∀ u : GridVert G, gridPt u ∈ closedSquare2 1 := by
    intro u
    have hu1 : (u.1.val : ℝ) ≤ 2 * (G : ℝ) := by
      have hlt := u.1.isLt
      exact_mod_cast Nat.le_of_lt_succ hlt
    have hu2 : (u.2.val : ℝ) ≤ 2 * (G : ℝ) := by
      have hlt := u.2.isLt
      exact_mod_cast Nat.le_of_lt_succ hlt
    have hu1_0 : (0 : ℝ) ≤ (u.1.val : ℝ) := Nat.cast_nonneg _
    have hu2_0 : (0 : ℝ) ≤ (u.2.val : ℝ) := Nat.cast_nonneg _
    have hd1_0 : 0 ≤ (u.1.val : ℝ) / (G : ℝ) := div_nonneg hu1_0 (le_of_lt hG_pos)
    have hd1_2 : (u.1.val : ℝ) / (G : ℝ) ≤ 2 := (div_le_iff₀ hG_pos).mpr (by linarith)
    have hd2_0 : 0 ≤ (u.2.val : ℝ) / (G : ℝ) := div_nonneg hu2_0 (le_of_lt hG_pos)
    have hd2_2 : (u.2.val : ℝ) / (G : ℝ) ≤ 2 := (div_le_iff₀ hG_pos).mpr (by linarith)
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  let col : GridVert G → Bool :=
    fun u => @decide ((5 / 4 : ℝ) ≤ f_ht (gridPt u)) (Classical.propDecidable _)
  have hPerim : ∀ u : GridVert G, isGridBdryVert G u → col u = true := by
    intro u hu_bdry
    have hp_sq : gridPt u ∈ closedSquare2 1 := hGridPt_mem u
    have hmax1 : max (|(gridPt u).1|) (|(gridPt u).2|) = 1 := by
      have hle1 : max (|(gridPt u).1|) (|(gridPt u).2|) ≤ 1 := max_le hp_sq.1 hp_sq.2
      have hge1 : 1 ≤ max (|(gridPt u).1|) (|(gridPt u).2|) := by
        rcases hu_bdry with h10 | h1top | h20 | h2top
        · refine le_trans ?_ (le_max_left _ _)
          dsimp only [gridPt]
          rw [h10]
          norm_num
        · refine le_trans ?_ (le_max_left _ _)
          dsimp only [gridPt]
          rw [h1top]
          push_cast
          rw [mul_div_cancel_right₀ 2 (ne_of_gt hG_pos)]
          norm_num
        · refine le_trans ?_ (le_max_right _ _)
          dsimp only [gridPt]
          rw [h20]
          norm_num
        · refine le_trans ?_ (le_max_right _ _)
          dsimp only [gridPt]
          rw [h2top]
          push_cast
          rw [mul_div_cancel_right₀ 2 (ne_of_gt hG_pos)]
          norm_num
      exact le_antisymm hle1 hge1
    obtain ⟨t, ht, hpt⟩ := hPerim_surj (gridPt u) hp_sq hmax1
    have hf_val : f_ht (gridPt u) = 3 / 2 := by
      dsimp only [f_ht]
      rw [← hpt, hPerim_eq_sq t ht, hBdry_D₁ t ht]
      dsimp only [β₀]
      rw [hρ_bic_eval j₀ (α₀ t, 3 / 2) (hMaps_pair0 ht)]
      norm_num
    dsimp only [col]
    rw [decide_eq_true_iff, hf_val]
    norm_num

  obtain ⟨N_v, geom2D, tris_white, tris_black, cyc_outer, disks,
    hDisk_wb, hWalk_wb, hNodup_disks, hMaps_geom, hOuter_geom,
    hWhite_cell, hBlack_cell, hDisks_props, _hLaminar, hRoot_props, hChild_props⟩ :=
    pecs_grid_bicolor_separator_disks G hG col hPerim

  let D_simp : (Fin N_v → ℝ) → (Fin N.n → ℝ) := fun w => D₁ (geom2D w)
  have hCont_Dsimp : ContinuousOn D_simp (surf2Carrier N_v (tris_white ++ tris_black)) :=
    hCont_D₁.comp geom2D.continuous_of_finiteDimensional.continuousOn hMaps_geom
  have hMaps_Dsimp : Set.MapsTo D_simp (surf2Carrier N_v (tris_white ++ tris_black)) X_shell :=
    hMaps_D₁.comp hMaps_geom
  have hOuter_Dsimp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      D_simp (polyCycleLoop cyc_outer t) = bic_fam j₀ (α₀ t, 3 / 2) := by
    intro t ht
    dsimp only [D_simp]
    rw [hOuter_geom t ht]
    exact hBdry_D₁ t ht

  have hWhite_Dsimp : Set.MapsTo D_simp (surf2Carrier N_v tris_white) (X_shell \ O_bic) := by
    rintro w ⟨f, hf_w, hw_f⟩
    have hw_wb : w ∈ surf2Carrier N_v (tris_white ++ tris_black) :=
      ⟨f, List.mem_append_left tris_black hf_w, hw_f⟩
    refine ⟨hMaps_Dsimp hw_wb, ?_⟩
    obtain ⟨u, hcol_u, hdist_u⟩ := hWhite_cell f hf_w
    obtain ⟨hdx, hdy⟩ := hdist_u w hw_f
    have hge_54 : (5 / 4 : ℝ) ≤ f_ht (gridPt u) := by
      dsimp only [col] at hcol_u
      exact of_decide_eq_true hcol_u
    have hdist_lt : dist (geom2D w) (gridPt u) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le hdx hdy) hG_step
    have hf_close : dist (f_ht (geom2D w)) (f_ht (gridPt u)) < 1 / 8 :=
      hδ_unif (geom2D w) (hMaps_geom hw_wb) (gridPt u) (hGridPt_mem u) hdist_lt
    rw [Real.dist_eq] at hf_close
    have hf_gt1 : 1 < f_ht (geom2D w) := by linarith [(abs_lt.mp hf_close).1]
    intro hw_bic
    rcases Set.mem_iUnion.mp hw_bic with ⟨j, ⟨u', s'⟩, ⟨hu', hs'⟩, hEq_bic⟩
    have hρ_lt1 : f_ht (geom2D w) < 1 := by
      change ρ_amb (D_simp w) < 1
      rw [← hEq_bic, hρ_bic_eval j (u', s') ⟨hu', ⟨by linarith [hs'.1], by linarith [hs'.2]⟩⟩]
      exact abs_lt.mpr hs'
    linarith

  have hBlack_Dsimp : Set.MapsTo D_simp (surf2Carrier N_v tris_black)
      (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2)) := by
    rintro w ⟨f, hf_b, hw_f⟩
    have hw_wb : w ∈ surf2Carrier N_v (tris_white ++ tris_black) :=
      ⟨f, List.mem_append_right tris_white hf_b, hw_f⟩
    obtain ⟨u, hcol_u, hdist_u⟩ := hBlack_cell f hf_b
    obtain ⟨hdx, hdy⟩ := hdist_u w hw_f
    have hlt_54 : f_ht (gridPt u) < 5 / 4 := by
      apply lt_of_not_ge
      intro hge
      have htrue : col u = true := by
        dsimp only [col]
        exact decide_eq_true hge
      rw [hcol_u] at htrue
      exact Bool.false_ne_true htrue
    have hdist_lt : dist (geom2D w) (gridPt u) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le hdx hdy) hG_step
    have hf_close : dist (f_ht (geom2D w)) (f_ht (gridPt u)) < 1 / 8 :=
      hδ_unif (geom2D w) (hMaps_geom hw_wb) (gridPt u) (hGridPt_mem u) hdist_lt
    rw [Real.dist_eq] at hf_close
    have hf_lt2 : f_ht (geom2D w) < 2 := by linarith [(abs_lt.mp hf_close).2]
    by_contra hnot_bic2
    have hw_far : D_simp w ∈ F_far := ⟨(hMaps_Dsimp hw_wb).1, hnot_bic2⟩
    have hf_eq2 : f_ht (geom2D w) = 2 := hρ_on_Ffar (D_simp w) hw_far
    linarith

  exact pecs_laminar_disks_extract_collar_loop
    comb_disk2_square_pl_param hSphereContr hEulerLe2
    N B_in B_out m S_fam ι_fam bic_fam U_in U_out u_N c_in c_out j₀ α₀
    N_v tris_white tris_black cyc_outer disks D_simp
    hSep (fun j q hq => (hBicShell j q hq).2)
    hCont_α₀ hLoop_α₀ hMaps_α₀ hNotNull_α₀
    hDisk_wb hWalk_wb hNodup_disks hDisks_props hRoot_props hChild_props
    hCont_Dsimp hMaps_Dsimp hOuter_Dsimp hWhite_Dsimp hBlack_Dsimp

