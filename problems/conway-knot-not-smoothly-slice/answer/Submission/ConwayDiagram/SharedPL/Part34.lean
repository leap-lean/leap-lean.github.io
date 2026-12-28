import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part32
import Submission.ConwayDiagram.SharedPL.Part33

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1k_dual_star_bicomplement_disk2 : ∀ (m : ℕ),
    2 ≤ m →
    IsCombDisk2 (fc1kND m) (fc1kTrisOf m Finset.univ) →
    (∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) →
    Surf2DiskF2BoundingAndLinkConst (fc1kND m) (fc1kTrisOf m Finset.univ) →
    (∀ (E_c : Finset (Finset (Fin (fc1kND m)))),
      let V_c : Finset (Fin (fc1kND m)) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin (fc1kND m)),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin (fc1kND m), v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin (fc1kND m))) ∈ E_c)) →
    (∀ (B : Finset (GridVert m)),
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      ∀ E : Finset (Fin (fc1kND m)),
        E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m B) ↔ IsFC1KDualBdryEdge m B E) ∧
    (∀ (B : Finset (GridVert m)),
      B.Nonempty →
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      (∀ u ∈ B, ∀ v ∈ B, Relation.ReflTransGen (fc1kAdjIn m B) u v) →
      (∀ u ∈ Finset.univ \ B, ∀ v ∈ Finset.univ \ B,
        Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ B)) u v) →
      IsCombDisk2 (fc1kND m) (fc1kTrisOf m B) ∧
      IsBdryCycleWalk2 (fc1kND m) (fc1kTrisOf m B) (fc1kCycOf m B)) :=
by
  have hEulerBounds :
      ∀ (N : ℕ) (tris : List (Finset (Fin N))),
        tris.Nodup →
        (∀ f ∈ tris, f.card = 3) →
        IsSimpleGraphConn (surf2Verts N tris) tris →
        (∀ c : Finset (Fin N) → ZMod 2,
          (∀ e ∈ surf2Edges N tris,
            (∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0) = 0) →
          ∀ f ∈ tris, c f = 0) →
        (((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1) ∧
        (∀ z : Finset (Fin N) → ZMod 2,
          (∀ v ∈ surf2Verts N tris,
            (∑ e ∈ surf2Edges N tris, if v ∈ e then z e else 0) = 0) →
          ¬ (∃ b : Finset (Fin N) → ZMod 2,
            ∀ e ∈ surf2Edges N tris,
              z e = ∑ f ∈ tris.toFinset, if e ⊆ f then b f else 0) →
          ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 0) := by
    intro N tris hNodup hCard3 hConn hKerD2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let V_K : Finset (Fin N) := surf2Verts N tris
    let E_K : Finset (Finset (Fin N)) := surf2Edges N tris
    let F_K : Finset (Finset (Fin N)) := tris.toFinset
    let d2 : (↥F_K → ZMod 2) →ₗ[ZMod 2] (↥E_K → ZMod 2) := {
      toFun := fun c e => ∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0
      map_add' := fun c₁ c₂ => by
        ext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r c => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp [mul_zero]
    }
    let d1 : (↥E_K → ZMod 2) →ₗ[ZMod 2] (↥V_K → ZMod 2) := {
      toFun := fun w v => ∑ e : ↥E_K, if v.1 ∈ e.1 then w e else 0
      map_add' := fun w₁ w₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r w => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp [mul_zero]
    }
    let aug : Module.Dual (ZMod 2) (↥V_K → ZMod 2) := {
      toFun := fun x => ∑ v : ↥V_K, x v
      map_add' := fun x₁ x₂ => by simp [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    }
    let eV : ↥V_K → (↥V_K → ZMod 2) := fun u y => if y = u then 1 else 0
    have hZ2_self : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
    have hRangeD2_le_KerD1 : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      simp only [Pi.zero_apply, d1, d2, LinearMap.coe_mk, AddHom.coe_mk]
      have hpull : ∀ e : ↥E_K,
          (if v.1 ∈ e.1 then (∑ f : ↥F_K, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥F_K, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hve : v.1 ∈ e.1
        · simp [hve]
        · simp [hve]
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3 f.1 hf_mem
      have hcoe : (∑ e : ↥E_K, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0) =
          ∑ e ∈ E_K, if v.1 ∈ e ∧ e ⊆ f.1 then c f else 0 := by
        simpa using (Finset.sum_coe_sort E_K (fun e => if v.1 ∈ e ∧ e ⊆ f.1 then c f else 0))
      rw [hcoe]
      by_cases hvf : v.1 ∈ f.1
      · have herase_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hf_card]
        obtain ⟨u₁, u₂, hu12, herase_eq⟩ := Finset.card_eq_two.mp herase_card
        have hu₁_mem_er : u₁ ∈ f.1.erase v.1 := by rw [herase_eq]; simp
        have hu₂_mem_er : u₂ ∈ f.1.erase v.1 := by rw [herase_eq]; simp
        have hv_ne_u₁ : v.1 ≠ u₁ := (Finset.mem_erase.mp hu₁_mem_er).1.symm
        have hv_ne_u₂ : v.1 ≠ u₂ := (Finset.mem_erase.mp hu₂_mem_er).1.symm
        have hu₁_in_f : u₁ ∈ f.1 := (Finset.mem_erase.mp hu₁_mem_er).2
        have hu₂_in_f : u₂ ∈ f.1 := (Finset.mem_erase.mp hu₂_mem_er).2
        let e₁ : Finset (Fin N) := {v.1, u₁}
        let e₂ : Finset (Fin N) := {v.1, u₂}
        have he₁_sub : e₁ ⊆ f.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvf
          · rw [Finset.mem_singleton.mp hx']; exact hu₁_in_f
        have he₂_sub : e₂ ⊆ f.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvf
          · rw [Finset.mem_singleton.mp hx']; exact hu₂_in_f
        have he₁_mem : e₁ ∈ E_K := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hv_ne_u₁, f.1, hf_mem, he₁_sub⟩
        have he₂_mem : e₂ ∈ E_K := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hv_ne_u₂, f.1, hf_mem, he₂_sub⟩
        have he12_ne : e₁ ≠ e₂ := by
          intro hEq
          have hu₁_e₂ : u₁ ∈ e₂ := hEq ▸ (by simp [e₁])
          rcases Finset.mem_insert.mp hu₁_e₂ with rfl | hu₁_eq
          · exact hv_ne_u₁ rfl
          · exact hu12 (Finset.mem_singleton.mp hu₁_eq)
        have hfilt_eq : E_K.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨heE, hve, he_sub⟩
            have he_card : e.card = 2 := (Finset.mem_filter.mp heE).2.1
            have her_card : (e.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her_card
            have hu_in_er : u ∈ f.1.erase v.1 := by
              have hu_e : u ∈ e.erase v.1 := by rw [hu_eq]; simp
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_e).1, he_sub (Finset.mem_erase.mp hu_e).2⟩
            rw [herase_eq] at hu_in_er
            have he_ins : e = insert v.1 (e.erase v.1) := (Finset.insert_erase hve).symm
            rw [he_ins, hu_eq]
            rcases Finset.mem_insert.mp hu_in_er with rfl | hu_s
            · left; rfl
            · right; rw [Finset.mem_singleton.mp hu_s]
          · rintro (rfl | rfl)
            · exact ⟨he₁_mem, by simp [e₁], he₁_sub⟩
            · exact ⟨he₂_mem, by simp [e₂], he₂_sub⟩
        rw [← Finset.sum_filter, hfilt_eq, Finset.sum_pair he12_ne]
        exact hZ2_self (c f)
      · refine Finset.sum_eq_zero fun e _ => ?_
        rw [if_neg]
        rintro ⟨hve, he_sub⟩
        exact hvf (he_sub hve)
    obtain ⟨v₀, hv₀⟩ := hConn.1
    let vhat₀ : ↥V_K := ⟨v₀, hv₀⟩
    have hAug_ne : aug ≠ 0 := by
      intro h0
      have hval : aug (eV vhat₀) = 0 := by rw [h0]; rfl
      have hval1 : aug (eV vhat₀) = 1 := by
        simp [aug, eV]
      rw [hval1] at hval
      exact one_ne_zero hval
    have hFinrankKerAug : Module.finrank (ZMod 2) ↥(LinearMap.ker aug) + 1 = V_K.card := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hAug_ne
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
      exact h1
    have hRangeD1_le_KerAug : LinearMap.range d1 ≤ LinearMap.ker aug := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ v : ↥V_K, ∑ e : ↥E_K, if v.1 ∈ e.1 then w e else 0) = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hcoe : (∑ v : ↥V_K, if v.1 ∈ e.1 then w e else 0) =
          ∑ v ∈ V_K, if v ∈ e.1 then w e else 0 := by
        simpa using (Finset.sum_coe_sort V_K (fun v => if v ∈ e.1 then w e else 0))
      rw [hcoe]
      obtain ⟨he_card, f, hf_mem, he_sub⟩ := (Finset.mem_filter.mp e.2).2
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card
      have ha_V : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub (by rw [he_eq]; simp)⟩
      have hb_V : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, he_sub (by rw [he_eq]; simp)⟩
      have hfilt : V_K.filter (fun v => v ∈ e.1) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, he_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha_V, Or.inl rfl⟩
          · exact ⟨hb_V, Or.inr rfl⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hab]
      exact hZ2_self (w e)
    have hStepRangeD1 : ∀ (a b : Fin N) (ha : a ∈ V_K) (hb : b ∈ V_K),
        (∃ f ∈ tris, a ∈ f ∧ b ∈ f) →
        eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 := by
      rintro a b ha hb ⟨f, hf, haf, hbf⟩
      by_cases hab : a = b
      · subst hab
        have hzero : eV ⟨a, ha⟩ + eV ⟨a, hb⟩ = 0 := by
          ext y; exact hZ2_self _
        rw [hzero]
        exact Submodule.zero_mem _
      · have he_mem : ({a, b} : Finset (Fin N)) ∈ E_K := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f, hf, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haf
          · rw [Finset.mem_singleton.mp hx']; exact hbf
        let ehat : ↥E_K := ⟨{a, b}, he_mem⟩
        refine ⟨fun e => if e = ehat then 1 else 0, ?_⟩
        ext y
        simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, eV]
        have hsum_single : (∑ e : ↥E_K, if y.1 ∈ e.1 then (if e = ehat then (1 : ZMod 2) else 0) else 0) =
            if y.1 ∈ ({a, b} : Finset (Fin N)) then 1 else 0 := by
          have hrew : ∀ e : ↥E_K,
              (if y.1 ∈ e.1 then (if e = ehat then (1 : ZMod 2) else 0) else 0) =
                if e = ehat then (if y.1 ∈ ehat.1 then 1 else 0) else 0 := by
            intro e
            by_cases he : e = ehat <;> simp [he]
          simp_rw [hrew]
          simp [ehat]
        rw [hsum_single]
        by_cases hya : y.1 = a
        · have hy_eq_a : y = ⟨a, ha⟩ := Subtype.ext hya
          have hy_ne_b : y ≠ ⟨b, hb⟩ := fun h => hab (hya.symm.trans (congrArg Subtype.val h))
          simp [hy_eq_a, hab]
        · by_cases hyb : y.1 = b
          · have hy_ne_a : y ≠ ⟨a, ha⟩ := fun h => hya (congrArg Subtype.val h)
            have hy_eq_b : y = ⟨b, hb⟩ := Subtype.ext hyb
            simp [hy_eq_b, Ne.symm hab]
          · have hy_ne_a : y ≠ ⟨a, ha⟩ := fun h => hya (congrArg Subtype.val h)
            have hy_ne_b : y ≠ ⟨b, hb⟩ := fun h => hyb (congrArg Subtype.val h)
            simp [hya, hyb, hy_ne_a, hy_ne_b]
    have hWalkRangeD1 : ∀ (u : ↥V_K), eV vhat₀ + eV u ∈ LinearMap.range d1 := by
      intro u
      have hrel := hConn.2 v₀ hv₀ u.1 u.2
      suffices hgen : ∀ (x : Fin N), Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) x u.1 →
          ∀ (hx : x ∈ V_K), eV ⟨x, hx⟩ + eV u ∈ LinearMap.range d1 by
        exact hgen v₀ hrel hv₀
      intro x hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hx
        have heq : (⟨u.1, hx⟩ : ↥V_K) = u := Subtype.ext rfl
        rw [heq]
        have hzero : eV u + eV u = 0 := by ext y; exact hZ2_self _
        rw [hzero]
        exact Submodule.zero_mem _
      | @head a b hstep _ ih =>
        intro ha
        rcases hstep with ⟨f, hf, haf, hbf⟩
        have hb : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hbf⟩
        have h1 : eV ⟨a, ha⟩ + eV ⟨b, hb⟩ ∈ LinearMap.range d1 :=
          hStepRangeD1 a b ha hb ⟨f, hf, haf, hbf⟩
        have h2 : eV ⟨b, hb⟩ + eV u ∈ LinearMap.range d1 := ih hb
        have hsum_eq : (eV ⟨a, ha⟩ + eV ⟨b, hb⟩) + (eV ⟨b, hb⟩ + eV u) = eV ⟨a, ha⟩ + eV u := by
          ext y
          simp only [Pi.add_apply]
          calc (eV ⟨a, ha⟩ y + eV ⟨b, hb⟩ y) + (eV ⟨b, hb⟩ y + eV u y)
              = eV ⟨a, ha⟩ y + (eV ⟨b, hb⟩ y + eV ⟨b, hb⟩ y) + eV u y := by ring
            _ = eV ⟨a, ha⟩ y + 0 + eV u y := by rw [hZ2_self]
            _ = eV ⟨a, ha⟩ y + eV u y := by simp
        rw [← hsum_eq]
        exact Submodule.add_mem _ h1 h2
    have hKerAug_le_RangeD1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx_sum : ∑ u : ↥V_K, x u = 0 := hx
      have hmem : ∑ u : ↥V_K, x u • (eV vhat₀ + eV u) ∈ LinearMap.range d1 :=
        Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (x u) (hWalkRangeD1 u)
      have hEq : (∑ u : ↥V_K, x u • (eV vhat₀ + eV u)) = x := by
        ext y
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        have h1 : (∑ u : ↥V_K, x u * eV vhat₀ y) = (∑ u : ↥V_K, x u) * eV vhat₀ y := by
          rw [Finset.sum_mul]
        have h2 : (∑ u : ↥V_K, x u * eV u y) = x y := by
          simp only [eV, mul_ite, mul_one, mul_zero]
          have hrew : ∀ u : ↥V_K, (if y = u then x u else 0) = (if u = y then x u else 0) := by
            intro u; by_cases h : y = u <;> simp [h, eq_comm]
          simp_rw [hrew]
          simp
        rw [h1, hx_sum, zero_mul, zero_add, h2]
      rwa [hEq] at hmem
    have hRangeD1_eq : LinearMap.range d1 = LinearMap.ker aug :=
      le_antisymm hRangeD1_le_KerAug hKerAug_le_RangeD1
    have hFinrankD1 : Module.finrank (ZMod 2) ↥(LinearMap.ker d1) + V_K.card = E_K.card + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker d1
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hRangeD1_eq] at hrn
      omega
    have hInjD2 : Function.Injective d2 := by
      intro c₁ c₂ hEq
      have h0 : d2 (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      let c₀ := c₁ - c₂
      let c_ext : Finset (Fin N) → ZMod 2 := fun f =>
        if hf : f ∈ F_K then c₀ ⟨f, hf⟩ else 0
      have h_ext_zero : ∀ e ∈ E_K, (∑ f ∈ F_K, if e ⊆ f then c_ext f else 0) = 0 := by
        intro e he
        have hcoe : (∑ f ∈ F_K, if e ⊆ f then c_ext f else 0) =
            ∑ f : ↥F_K, if e ⊆ f.1 then c_ext f.1 else 0 := by
          simpa using (Finset.sum_coe_sort F_K (fun f => if e ⊆ f then c_ext f else 0)).symm
        rw [hcoe]
        have hcongr : (∑ f : ↥F_K, if e ⊆ f.1 then c_ext f.1 else 0) = d2 c₀ ⟨e, he⟩ := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp [c_ext, f.2]
        rw [hcongr, h0, Pi.zero_apply]
      have hall_zero := hKerD2 c_ext h_ext_zero
      have hc₀_zero : c₀ = 0 := by
        ext f
        have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
        have hfz := hall_zero f.1 hf_tris
        simpa [c_ext, f.2] using hfz
      exact sub_eq_zero.mp hc₀_zero
    have hFinrankRangeD2 : Module.finrank (ZMod 2) ↥(LinearMap.range d2) = tris.length := by
      rw [LinearMap.finrank_range_of_inj hInjD2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, List.toFinset_card_of_nodup hNodup]
    have hVK_card : (surf2Verts N tris).card = V_K.card := rfl
    have hEK_card : (surf2Edges N tris).card = E_K.card := rfl
    have hLe1 : tris.length ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      rw [← hFinrankRangeD2]
      exact Submodule.finrank_mono hRangeD2_le_KerD1
    refine ⟨by rw [hVK_card, hEK_card]; omega, ?_⟩
    intro z hz_ker hz_nonb
    let z₀ : ↥E_K → ZMod 2 := fun e => z e.1
    have hz₀_ker : z₀ ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker]
      ext v
      simp only [Pi.zero_apply, d1, LinearMap.coe_mk, AddHom.coe_mk, z₀]
      have hcoe : (∑ e : ↥E_K, if v.1 ∈ e.1 then z e.1 else 0) =
          ∑ e ∈ E_K, if v.1 ∈ e then z e else 0 := by
        simpa using (Finset.sum_coe_sort E_K (fun e => if v.1 ∈ e then z e else 0))
      rw [hcoe]
      exact hz_ker v.1 v.2
    have hz₀_not_range : z₀ ∉ LinearMap.range d2 := by
      rintro ⟨b₀, hb₀⟩
      apply hz_nonb
      refine ⟨fun f => if hf : f ∈ F_K then b₀ ⟨f, hf⟩ else 0, ?_⟩
      intro e he
      have hb_at : d2 b₀ ⟨e, he⟩ = z e := congrFun hb₀ ⟨e, he⟩
      rw [← hb_at]
      simp only [d2, LinearMap.coe_mk, AddHom.coe_mk]
      have hcoe : (∑ f ∈ F_K, if e ⊆ f then (if hf : f ∈ F_K then b₀ ⟨f, hf⟩ else 0) else 0) =
          ∑ f : ↥F_K, if e ⊆ f.1 then (if hf : f.1 ∈ F_K then b₀ ⟨f.1, hf⟩ else 0) else 0 := by
        simpa using (Finset.sum_coe_sort F_K
          (fun f => if e ⊆ f then (if hf : f ∈ F_K then b₀ ⟨f, hf⟩ else 0) else 0)).symm
      rw [hcoe]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp [f.2]
    have hLtSub : LinearMap.range d2 < LinearMap.ker d1 := by
      refine lt_of_le_of_ne hRangeD2_le_KerD1 ?_
      intro hEq
      exact hz₀_not_range (hEq ▸ hz₀_ker)
    have hLtFinrank : tris.length < Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      rw [← hFinrankRangeD2]
      exact Submodule.finrank_lt_finrank_of_lt hLtSub
    rw [hVK_card, hEK_card]
    omega
  have hLocal :
      ∀ (m : ℕ),
        2 ≤ m →
        IsCombDisk2 (fc1kND m) (fc1kTrisOf m Finset.univ) →
        (∀ E : Finset (Fin (fc1kND m)),
          E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) →
        (∀ A : Finset (GridVert m),
          (fc1kTrisOf m A).Nodup ∧
          (∀ f ∈ fc1kTrisOf m A, f.card = 3) ∧
          (A.Nonempty →
            (∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (fc1kAdjIn m A) u v) →
            fc1kTrisOf m A ≠ [] ∧
            IsSimpleGraphConn (surf2Verts (fc1kND m) (fc1kTrisOf m A)) (fc1kTrisOf m A))) ∧
        (∀ B : Finset (GridVert m),
          (∀ u ∈ B, ¬ isGridBdryVert m u) →
          let N_D := fc1kND m
          let K₁ := fc1kTrisOf m B
          let Γ := surf2BdryEdges N_D K₁
          let V_Γ := (Finset.univ : Finset (Fin N_D)).filter (fun v => ∃ E ∈ Γ, v ∈ E)
          (∀ E : Finset (Fin N_D), E ∈ Γ ↔ IsFC1KDualBdryEdge m B E) ∧
          (∀ E ∈ surf2Edges N_D K₁,
            (K₁.filter (fun f => decide (E ⊆ f))).length = 1 ∨
            (K₁.filter (fun f => decide (E ⊆ f))).length = 2) ∧
          (∀ v ∈ surf2Verts N_D K₁,
            let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
            let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ e ∈ Γ, v ∈ e) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts,
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ e ∈ Γ, v ∈ e) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          (∀ v ∈ V_Γ, (Γ.filter (fun E => v ∈ E)).card = 2)) := by
    intro m hm hDiskAll hPerimIff
    let N_D := fc1kND m
    let K_all := fc1kTrisOf m Finset.univ
    have hKuhnCard3 : ∀ t : FC1KKuhnTriIdx m, (fc1kKuhnTri m t).card = 3 := by
      intro t
      unfold fc1kKuhnTri
      dsimp only
      by_cases hb : t.2.val = 0
      · rw [if_pos hb]
        refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega
      · rw [if_neg hb]
        refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
    have hSimpMem : ∀ (σ : Finset (GridVert m)) (t : FC1KKuhnTriIdx m),
        σ.Nonempty → σ ⊆ fc1kKuhnTri m t → σ ∈ fc1kSimplices m := by
      intro σ t hne hsub
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_erase.mpr ⟨Finset.Nonempty.ne_empty hne, Finset.mem_powerset.mpr hsub⟩⟩
    have hSimpOfMem : ∀ v : Fin N_D, fc1kSimpOf m v ∈ fc1kSimplices m :=
      fun v => ((fc1kEquiv m).symm v).2
    have hSimpOfInj : Function.Injective (fc1kSimpOf m) := by
      intro v₁ v₂ h
      exact (fc1kEquiv m).symm.injective (Subtype.ext h)
    have hSimpOfEquiv : ∀ (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m),
        fc1kSimpOf m (fc1kEquiv m ⟨σ, hσ⟩) = σ := by
      intro σ hσ
      unfold fc1kSimpOf
      rw [(fc1kEquiv m).symm_apply_apply]
    have hSimpBounds : ∀ σ ∈ fc1kSimplices m,
        (∃ t : FC1KKuhnTriIdx m, σ ⊆ fc1kKuhnTri m t) ∧ 1 ≤ σ.card ∧ σ.card ≤ 3 := by
      intro σ hσ
      rcases Finset.mem_biUnion.mp hσ with ⟨t, _, hmem⟩
      rcases Finset.mem_erase.mp hmem with ⟨hne, hpow⟩
      have hsub : σ ⊆ fc1kKuhnTri m t := Finset.mem_powerset.mp hpow
      have hpos : 0 < σ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle : σ.card ≤ 3 := (Finset.card_le_card hsub).trans (le_of_eq (hKuhnCard3 t))
      exact ⟨⟨t, hsub⟩, hpos, hle⟩
    have hMemAllFlags : ∀ z : GridVert m × Finset (GridVert m) × Finset (GridVert m),
        z ∈ fc1kAllFlags m ↔
          ∃ t : FC1KKuhnTriIdx m,
            z.2.2 = fc1kKuhnTri m t ∧ z.2.1 ⊆ z.2.2 ∧ z.2.1.card = 2 ∧ z.1 ∈ z.2.1 := by
      rintro ⟨u, e, τ⟩
      simp only [fc1kAllFlags, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨t, e', ⟨he'_sub, he'_card⟩, u', hu'_e, rfl, rfl, rfl⟩
        exact ⟨t, rfl, he'_sub, he'_card, hu'_e⟩
      · rintro ⟨t, rfl, he_sub, he_card, hu_e⟩
        exact ⟨t, e, ⟨he_sub, he_card⟩, u, hu_e, rfl, rfl, rfl⟩
    have hFlagCard3 : ∀ fl : {z // z ∈ fc1kAllFlags m}, (fc1kFlagTri m fl).card = 3 := by
      intro fl
      obtain ⟨t, hτ, he_sub, he_card, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      have h1 : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        hSimpMem _ t (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (hτ ▸ he_sub hu_e))
      have h2 : fl.1.2.1 ∈ fc1kSimplices m :=
        hSimpMem _ t ⟨fl.1.1, hu_e⟩ (hτ ▸ he_sub)
      have h3 : fl.1.2.2 ∈ fc1kSimplices m :=
        hSimpMem _ t ⟨fl.1.1, he_sub hu_e⟩ (hτ ▸ Finset.Subset.rfl)
      let v₁ := fc1kEquiv m ⟨{fl.1.1}, h1⟩
      let v₂ := fc1kEquiv m ⟨fl.1.2.1, h2⟩
      let v₃ := fc1kEquiv m ⟨fl.1.2.2, h3⟩
      have hc1 : (fc1kSimpOf m v₁).card = 1 := by rw [hSimpOfEquiv]; simp
      have hc2 : (fc1kSimpOf m v₂).card = 2 := by rw [hSimpOfEquiv]; exact he_card
      have hc3 : (fc1kSimpOf m v₃).card = 3 := by rw [hSimpOfEquiv, hτ]; exact hKuhnCard3 t
      change ({v₁, v₂, v₃} : Finset (Fin N_D)).card = 3
      refine Finset.card_eq_three.mpr ⟨v₁, v₂, v₃, ?_, ?_, ?_, rfl⟩
      · intro h; rw [h] at hc1; omega
      · intro h; rw [h] at hc1; omega
      · intro h; rw [h] at hc2; omega
    have hFlagVertSimp : ∀ (fl : {z // z ∈ fc1kAllFlags m}) (w : Fin N_D),
        w ∈ fc1kFlagTri m fl ↔
          fc1kSimpOf m w = {fl.1.1} ∨ fc1kSimpOf m w = fl.1.2.1 ∨ fc1kSimpOf m w = fl.1.2.2 := by
      intro fl w
      obtain ⟨t, hτ, he_sub, he_card, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      have h1 : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        hSimpMem _ t (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (hτ ▸ he_sub hu_e))
      have h2 : fl.1.2.1 ∈ fc1kSimplices m :=
        hSimpMem _ t ⟨fl.1.1, hu_e⟩ (hτ ▸ he_sub)
      have h3 : fl.1.2.2 ∈ fc1kSimplices m :=
        hSimpMem _ t ⟨fl.1.1, he_sub hu_e⟩ (hτ ▸ Finset.Subset.rfl)
      change w ∈ ({fc1kEquiv m ⟨{fl.1.1}, h1⟩, fc1kEquiv m ⟨fl.1.2.1, h2⟩,
        fc1kEquiv m ⟨fl.1.2.2, h3⟩} : Finset (Fin N_D)) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · left; exact hSimpOfEquiv _ _
        · right; left; exact hSimpOfEquiv _ _
        · right; right; exact hSimpOfEquiv _ _
      · rintro (hw1 | hw2 | hw3)
        · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
        · right; left; exact hSimpOfInj (hw2.trans (hSimpOfEquiv _ _).symm)
        · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
    have hFlagVertCard : ∀ (fl : {z // z ∈ fc1kAllFlags m}) (w : Fin N_D),
        w ∈ fc1kFlagTri m fl →
          ((fc1kSimpOf m w).card = 1 ↔ fc1kSimpOf m w = {fl.1.1}) ∧
          ((fc1kSimpOf m w).card = 2 ↔ fc1kSimpOf m w = fl.1.2.1) ∧
          ((fc1kSimpOf m w).card = 3 ↔ fc1kSimpOf m w = fl.1.2.2) := by
      intro fl w hw
      obtain ⟨t, hτ, _, he_card, _⟩ := (hMemAllFlags fl.1).mp fl.2
      have hτ_card : fl.1.2.2.card = 3 := hτ ▸ hKuhnCard3 t
      rcases (hFlagVertSimp fl w).mp hw with hw1 | hw2 | hw3
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw1] <;> simp <;> intro h <;>
          have hc := congrArg Finset.card h <;> simp [he_card, hτ_card] at hc
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw2]
        · simp [he_card]; intro h; have hc := congrArg Finset.card h; simp [he_card] at hc
        · simp [he_card]
        · simp [he_card]; intro h; have hc := congrArg Finset.card h; omega
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw3]
        · simp [hτ_card]; intro h; have hc := congrArg Finset.card h; simp [hτ_card] at hc
        · simp [hτ_card]; intro h; have hc := congrArg Finset.card h; omega
        · simp [hτ_card]
    have hFlagTriInj : Function.Injective (fc1kFlagTri m) := by
      intro fl₁ fl₂ hEq
      obtain ⟨t₁, hτ₁, he₁_sub, he₁_card, hu₁_e⟩ := (hMemAllFlags fl₁.1).mp fl₁.2
      have h1 : ({fl₁.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        hSimpMem _ t₁ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (hτ₁ ▸ he₁_sub hu₁_e))
      have h2 : fl₁.1.2.1 ∈ fc1kSimplices m := hSimpMem _ t₁ ⟨fl₁.1.1, hu₁_e⟩ (hτ₁ ▸ he₁_sub)
      have h3 : fl₁.1.2.2 ∈ fc1kSimplices m := hSimpMem _ t₁ ⟨fl₁.1.1, he₁_sub hu₁_e⟩ (hτ₁ ▸ Finset.Subset.rfl)
      let v₁ := fc1kEquiv m ⟨{fl₁.1.1}, h1⟩
      let v₂ := fc1kEquiv m ⟨fl₁.1.2.1, h2⟩
      let v₃ := fc1kEquiv m ⟨fl₁.1.2.2, h3⟩
      have hv₁_in2 : v₁ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₁).mpr (Or.inl (hSimpOfEquiv _ _))
      have hv₂_in2 : v₂ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₂).mpr (Or.inr (Or.inl (hSimpOfEquiv _ _)))
      have hv₃_in2 : v₃ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₃).mpr (Or.inr (Or.inr (hSimpOfEquiv _ _)))
      have eq1 : {fl₁.1.1} = ({fl₂.1.1} : Finset (GridVert m)) := by
        have hs := hSimpOfEquiv {fl₁.1.1} h1
        exact hs.symm.trans (((hFlagVertCard fl₂ v₁ hv₁_in2).1).mp (by rw [hs]; simp))
      have eq2 : fl₁.1.2.1 = fl₂.1.2.1 := by
        have hs := hSimpOfEquiv fl₁.1.2.1 h2
        exact hs.symm.trans (((hFlagVertCard fl₂ v₂ hv₂_in2).2.1).mp (by rw [hs]; exact he₁_card))
      have eq3 : fl₁.1.2.2 = fl₂.1.2.2 := by
        have hs := hSimpOfEquiv fl₁.1.2.2 h3
        exact hs.symm.trans (((hFlagVertCard fl₂ v₃ hv₃_in2).2.2).mp (by rw [hs, hτ₁]; exact hKuhnCard3 t₁))
      exact Subtype.ext (Prod.ext (Finset.singleton_injective eq1) (Prod.ext eq2 eq3))
    have hTrisNodup : ∀ A : Finset (GridVert m), (fc1kTrisOf m A).Nodup :=
      fun A => List.Nodup.map hFlagTriInj (Finset.nodup_toList _)
    have hMemTrisOf : ∀ (A : Finset (GridVert m)) (f : Finset (Fin N_D)),
        f ∈ fc1kTrisOf m A ↔ ∃ fl : {z // z ∈ fc1kAllFlags m}, fl.1.1 ∈ A ∧ fc1kFlagTri m fl = f := by
      intro A f
      simp [fc1kTrisOf, Finset.mem_toList, Finset.mem_filter]
    have hMultEqCard : ∀ (A : Finset (GridVert m)) (P : Finset (Fin N_D) → Prop) [DecidablePred P],
        ((fc1kTrisOf m A).filter (fun f => decide (P f))).length =
          ((fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ A ∧ P (fc1kFlagTri m fl))).card := by
      intro A P _
      unfold fc1kTrisOf
      rw [List.filter_map, List.length_map]
      dsimp only [Function.comp_def]
      let S := (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ A)
      have hnd : (S.toList.filter (fun fl => decide (P (fc1kFlagTri m fl)))).Nodup :=
        (Finset.nodup_toList S).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext fl
      simp [S]
    have hGridVertHasFlag : ∀ u : GridVert m,
        ∃ fl : {z // z ∈ fc1kAllFlags m}, fl.1.1 = u := by
      intro u
      have h2m : 0 < 2 * m := by omega
      let cx : Fin (2 * m) := ⟨min u.1.val (2 * m - 1), by omega⟩
      let cy : Fin (2 * m) := ⟨min u.2.val (2 * m - 1), by omega⟩
      have hex_t : ∃ t : FC1KKuhnTriIdx m, u ∈ fc1kKuhnTri m t := by
        have hux := u.1.isLt
        have huy := u.2.isLt
        by_cases hx : u.1.val < 2 * m
        · have hcx : cx.val = u.1.val := Nat.min_eq_left (by omega)
          by_cases hy : u.2.val < 2 * m
          · have hcy : cy.val = u.2.val := Nat.min_eq_left (by omega)
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            apply Finset.mem_insert.mpr; left
            exact Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)
          · have hcy : cy.val + 1 = u.2.val := by simp [cy]; omega
            refine ⟨((cx, cy), ⟨1, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_neg (by decide)]
            apply Finset.mem_insert.mpr; right; apply Finset.mem_insert.mpr; left
            exact Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)
        · have hcx : cx.val + 1 = u.1.val := by simp [cx]; omega
          by_cases hy : u.2.val < 2 * m
          · have hcy : cy.val = u.2.val := Nat.min_eq_left (by omega)
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            apply Finset.mem_insert.mpr; right; apply Finset.mem_insert.mpr; left
            exact Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)
          · have hcy : cy.val + 1 = u.2.val := by simp [cy]; omega
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            apply Finset.mem_insert.mpr; right; apply Finset.mem_insert.mpr; right
            apply Finset.mem_singleton.mpr
            exact Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)
      obtain ⟨t, hu_t⟩ := hex_t
      have her_pos : 0 < ((fc1kKuhnTri m t).erase u).card := by
        rw [Finset.card_erase_of_mem hu_t, hKuhnCard3 t]; decide
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp her_pos
      have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
      have hw_t : w ∈ fc1kKuhnTri m t := (Finset.mem_erase.mp hw_er).2
      have hfl_mem : (u, ({u, w} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m := by
        rw [hMemAllFlags]
        refine ⟨t, rfl, ?_, Finset.card_pair hwu.symm, by simp⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu_t
        · rw [Finset.mem_singleton.mp hz']; exact hw_t
      exact ⟨⟨(u, {u, w}, fc1kKuhnTri m t), hfl_mem⟩, rfl⟩
    have hSingletonSimp : ∀ u : GridVert m, ({u} : Finset (GridVert m)) ∈ fc1kSimplices m := by
      intro u
      obtain ⟨fl, hfl_u⟩ := hGridVertHasFlag u
      obtain ⟨t, hτ, he_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      exact hSimpMem {u} t (Finset.singleton_nonempty u)
        (Finset.singleton_subset_iff.mpr (hfl_u ▸ hτ ▸ he_sub hu_e))
    have hUnivA : ∀ A : Finset (GridVert m),
        (fc1kTrisOf m A).Nodup ∧
        (∀ f ∈ fc1kTrisOf m A, f.card = 3) ∧
        (A.Nonempty →
          (∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (fc1kAdjIn m A) u v) →
          fc1kTrisOf m A ≠ [] ∧
          IsSimpleGraphConn (surf2Verts N_D (fc1kTrisOf m A)) (fc1kTrisOf m A)) := by
      intro A
      refine ⟨hTrisNodup A, ?_, ?_⟩
      · intro f hf
        obtain ⟨fl, _, rfl⟩ := (hMemTrisOf A f).mp hf
        exact hFlagCard3 fl
      · intro hA_ne hA_conn
        obtain ⟨u₀, hu₀⟩ := hA_ne
        obtain ⟨fl₀, hfl₀⟩ := hGridVertHasFlag u₀
        have hf₀_mem : fc1kFlagTri m fl₀ ∈ fc1kTrisOf m A :=
          (hMemTrisOf A _).mpr ⟨fl₀, hfl₀.symm ▸ hu₀, rfl⟩
        have hne_list : fc1kTrisOf m A ≠ [] := List.ne_nil_of_mem hf₀_mem
        let vVert : GridVert m → Fin N_D := fun u => fc1kEquiv m ⟨{u}, hSingletonSimp u⟩
        have hvVertSimp : ∀ u, fc1kSimpOf m (vVert u) = {u} := fun u => hSimpOfEquiv _ _
        have hv₀_in : vVert u₀ ∈ surf2Verts N_D (fc1kTrisOf m A) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fc1kFlagTri m fl₀, hf₀_mem, ?_⟩
          rw [hFlagVertSimp, hvVertSimp, hfl₀]
          exact Or.inl rfl
        refine ⟨hne_list, ⟨vVert u₀, hv₀_in⟩, ?_⟩
        let R_A := fun a b : Fin N_D => ∃ f ∈ fc1kTrisOf m A, a ∈ f ∧ b ∈ f
        have hAdjStep : ∀ x y : GridVert m, fc1kAdjIn m A x y →
            Relation.ReflTransGen R_A (vVert x) (vVert y) := by
          rintro x y ⟨hxA, hyA, hxy_ne, t, hx_t, hy_t⟩
          have hfl_x : (x, ({x, y} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m := by
            rw [hMemAllFlags]
            refine ⟨t, rfl, ?_, Finset.card_pair hxy_ne, by simp⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_t
            · rw [Finset.mem_singleton.mp hz']; exact hy_t
          have hfl_y : (y, ({x, y} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m := by
            rw [hMemAllFlags]
            refine ⟨t, rfl, ?_, Finset.card_pair hxy_ne, by simp⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_t
            · rw [Finset.mem_singleton.mp hz']; exact hy_t
          let fx := fc1kFlagTri m ⟨(x, {x, y}, fc1kKuhnTri m t), hfl_x⟩
          let fy := fc1kFlagTri m ⟨(y, {x, y}, fc1kKuhnTri m t), hfl_y⟩
          have hfx : fx ∈ fc1kTrisOf m A := (hMemTrisOf A fx).mpr ⟨_, hxA, rfl⟩
          have hfy : fy ∈ fc1kTrisOf m A := (hMemTrisOf A fy).mpr ⟨_, hyA, rfl⟩
          have he_simp : ({x, y} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hSimpMem _ t ⟨x, by simp⟩ (by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hx_t
              · rw [Finset.mem_singleton.mp hz']; exact hy_t)
          let ve := fc1kEquiv m ⟨{x, y}, he_simp⟩
          have hve_simp : fc1kSimpOf m ve = {x, y} := hSimpOfEquiv _ _
          have hx_fx : vVert x ∈ fx := (hFlagVertSimp _ _).mpr (Or.inl (hvVertSimp x))
          have hve_fx : ve ∈ fx := (hFlagVertSimp _ _).mpr (Or.inr (Or.inl hve_simp))
          have hve_fy : ve ∈ fy := (hFlagVertSimp _ _).mpr (Or.inr (Or.inl hve_simp))
          have hy_fy : vVert y ∈ fy := (hFlagVertSimp _ _).mpr (Or.inl (hvVertSimp y))
          exact (Relation.ReflTransGen.single ⟨fx, hfx, hx_fx, hve_fx⟩).trans
            (Relation.ReflTransGen.single ⟨fy, hfy, hve_fy, hy_fy⟩)
        have hVertWalk : ∀ x y : GridVert m, Relation.ReflTransGen (fc1kAdjIn m A) x y →
            Relation.ReflTransGen R_A (vVert x) (vVert y) := by
          intro x y hxy
          induction hxy using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hstep _ ih => exact (hAdjStep _ _ hstep).trans ih
        intro z₁ hz₁ z₂ hz₂
        obtain ⟨_, f₁, hf₁, hz₁_f⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨_, f₂, hf₂, hz₂_f⟩ := Finset.mem_filter.mp hz₂
        obtain ⟨fl₁, hfl₁_A, rfl⟩ := (hMemTrisOf A f₁).mp hf₁
        obtain ⟨fl₂, hfl₂_A, rfl⟩ := (hMemTrisOf A f₂).mp hf₂
        have hv₁_f : vVert fl₁.1.1 ∈ fc1kFlagTri m fl₁ :=
          (hFlagVertSimp fl₁ _).mpr (Or.inl (hvVertSimp _))
        have hv₂_f : vVert fl₂.1.1 ∈ fc1kFlagTri m fl₂ :=
          (hFlagVertSimp fl₂ _).mpr (Or.inl (hvVertSimp _))
        exact (Relation.ReflTransGen.single ⟨fc1kFlagTri m fl₁, hf₁, hz₁_f, hv₁_f⟩).trans
          ((hVertWalk fl₁.1.1 fl₂.1.1 (hA_conn fl₁.1.1 hfl₁_A fl₂.1.1 hfl₂_A)).trans
            (Relation.ReflTransGen.single ⟨fc1kFlagTri m fl₂, hf₂, hv₂_f, hz₂_f⟩))
    refine ⟨hUnivA, ?_⟩
    intro B hB_int
    dsimp only
    let K₁ := fc1kTrisOf m B
    let Γ := surf2BdryEdges N_D K₁
    let V_Γ := (Finset.univ : Finset (Fin N_D)).filter (fun v => ∃ E ∈ Γ, v ∈ E)
    have hPerimEdgeCardAndBdry : ∀ e : Finset (GridVert m), IsFC1KPerimEdge0 m e →
        e.card = 2 ∧ ∀ w ∈ e, isGridBdryVert m w := by
      intro e hpe
      rcases hpe with ⟨ix, h0 | h2m⟩ | ⟨iy, h0 | h2m⟩
      · rw [h0]
        refine ⟨Finset.card_pair (fun h => by have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega), ?_⟩
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [Finset.mem_singleton.mp hw']; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h2m]
        refine ⟨Finset.card_pair (fun h => by have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega), ?_⟩
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Finset.mem_singleton.mp hw']; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [h0]
        refine ⟨Finset.card_pair (fun h => by have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega), ?_⟩
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hw']; exact Or.inl rfl
      · rw [h2m]
        refine ⟨Finset.card_pair (fun h => by have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega), ?_⟩
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inr (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hw']; exact Or.inr (Or.inl rfl)
    have hEdgeSubAll : ∀ E ∈ surf2Edges N_D K₁, E ∈ surf2Edges N_D K_all := by
      intro E hE
      obtain ⟨_, hcard, f, hf, hsub⟩ := Finset.mem_filter.mp hE
      obtain ⟨fl, _, rfl⟩ := (hMemTrisOf B f).mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, fc1kFlagTri m fl,
        (hMemTrisOf Finset.univ _).mpr ⟨fl, Finset.mem_univ _, rfl⟩, hsub⟩
    have hEdgeMultK1 : ∀ E ∈ surf2Edges N_D K₁,
        (K₁.filter (fun f => decide (E ⊆ f))).length = 1 ∨
        (K₁.filter (fun f => decide (E ⊆ f))).length = 2 := by
      intro E hE
      obtain ⟨_, _, f₀, hf₀, hsub₀⟩ := Finset.mem_filter.mp hE
      obtain ⟨fl₀, hfl₀_B, rfl⟩ := (hMemTrisOf B f₀).mp hf₀
      have hge1 : 1 ≤ (K₁.filter (fun f => decide (E ⊆ f))).length := by
        rw [hMultEqCard]
        exact Finset.card_pos.mpr ⟨fl₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfl₀_B, hsub₀⟩⟩
      have hle_all : (K₁.filter (fun f => decide (E ⊆ f))).length ≤
          (K_all.filter (fun f => decide (E ⊆ f))).length := by
        rw [hMultEqCard B, hMultEqCard Finset.univ]
        refine Finset.card_le_card fun fl hfl => ?_
        rcases Finset.mem_filter.mp hfl with ⟨hatt, _, hsub⟩
        exact Finset.mem_filter.mpr ⟨hatt, Finset.mem_univ _, hsub⟩
      have hall12 := hDiskAll.2.2.2.1 E (hEdgeSubAll E hE)
      change (K_all.filter (fun f => decide (E ⊆ f))).length = 1 ∨
        (K_all.filter (fun f => decide (E ⊆ f))).length = 2 at hall12
      omega
    have hEdgeTwoTris : ∀ (e : Finset (GridVert m)) (x : GridVert m),
        e ∈ fc1kSimplices m → e.card = 2 → x ∈ e → x ∈ B →
        ∃ (t₁ t₂ : FC1KKuhnTriIdx m),
          fc1kKuhnTri m t₁ ≠ fc1kKuhnTri m t₂ ∧
          e ⊆ fc1kKuhnTri m t₁ ∧ e ⊆ fc1kKuhnTri m t₂ ∧
          ∀ t : FC1KKuhnTriIdx m, e ⊆ fc1kKuhnTri m t →
            fc1kKuhnTri m t = fc1kKuhnTri m t₁ ∨ fc1kKuhnTri m t = fc1kKuhnTri m t₂ := by
      intro e x he_simp he_card hx_e hx_B
      obtain ⟨⟨t₀, he_sub₀⟩, _, _⟩ := hSimpBounds e he_simp
      let vx := fc1kEquiv m ⟨{x}, hSingletonSimp x⟩
      let ve := fc1kEquiv m ⟨e, he_simp⟩
      have hvx_simp : fc1kSimpOf m vx = {x} := hSimpOfEquiv _ _
      have hve_simp : fc1kSimpOf m ve = e := hSimpOfEquiv _ _
      have hvx_ne_ve : vx ≠ ve := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hvx_simp, hve_simp, he_card] at hc; simp at hc
      let Exe : Finset (Fin N_D) := {vx, ve}
      have hfl₀_mem : (x, e, fc1kKuhnTri m t₀) ∈ fc1kAllFlags m :=
        (hMemAllFlags _).mpr ⟨t₀, rfl, he_sub₀, he_card, hx_e⟩
      let fl₀ : {z // z ∈ fc1kAllFlags m} := ⟨(x, e, fc1kKuhnTri m t₀), hfl₀_mem⟩
      have hExe_sub₀ : Exe ⊆ fc1kFlagTri m fl₀ := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (hFlagVertSimp fl₀ vx).mpr (Or.inl hvx_simp)
        · rw [Finset.mem_singleton.mp hw']
          exact (hFlagVertSimp fl₀ ve).mpr (Or.inr (Or.inl hve_simp))
      have hExe_edge : Exe ∈ surf2Edges N_D K_all := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pair hvx_ne_ve, fc1kFlagTri m fl₀,
          (hMemTrisOf Finset.univ _).mpr ⟨fl₀, Finset.mem_univ _, rfl⟩, hExe_sub₀⟩
      have hExe_not_bdry : Exe ∉ surf2BdryEdges N_D K_all := by
        intro hbdry
        obtain ⟨v_u, v_e', u', e', hpe', _, hvu_s, hve'_s, hEqE⟩ := (hPerimIff Exe).mp hbdry
        obtain ⟨he'_card, he'_bdry⟩ := hPerimEdgeCardAndBdry e' hpe'
        have hve_in : ve ∈ ({v_u, v_e'} : Finset (Fin N_D)) := hEqE ▸ (by simp [Exe])
        rcases Finset.mem_insert.mp hve_in with h_eq_u | h_eq_e'
        · have hc := congrArg (fun v => (fc1kSimpOf m v).card) h_eq_u
          rw [hve_simp, hvu_s, he_card] at hc; simp at hc
        · have h_eq_e'' := Finset.mem_singleton.mp h_eq_e'
          have he_eq : e = e' := hve_simp.symm.trans ((congrArg (fc1kSimpOf m) h_eq_e'').trans hve'_s)
          exact hB_int x hx_B (he'_bdry x (he_eq ▸ hx_e))
      have hMult2 : (K_all.filter (fun f => decide (Exe ⊆ f))).length = 2 := by
        rcases hDiskAll.2.2.2.1 Exe hExe_edge with h1 | h2
        · exfalso; exact hExe_not_bdry (Finset.mem_filter.mpr ⟨hExe_edge, h1⟩)
        · exact h2
      rw [hMultEqCard] at hMult2
      obtain ⟨fl₁, fl₂, hfl12_ne, hFiltEq⟩ := Finset.card_eq_two.mp hMult2
      have hExeSubIff : ∀ fl : {z // z ∈ fc1kAllFlags m},
          Exe ⊆ fc1kFlagTri m fl ↔ fl.1.1 = x ∧ fl.1.2.1 = e := by
        intro fl
        constructor
        · intro hsub
          have hvx_in := hsub (Finset.mem_insert_self vx {ve})
          have hve_in := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self ve))
          have hx_eq : {x} = ({fl.1.1} : Finset (GridVert m)) :=
            hvx_simp.symm.trans (((hFlagVertCard fl vx hvx_in).1).mp (by rw [hvx_simp]; simp))
          have he_eq : e = fl.1.2.1 :=
            hve_simp.symm.trans (((hFlagVertCard fl ve hve_in).2.1).mp (by rw [hve_simp]; exact he_card))
          exact ⟨(Finset.singleton_injective hx_eq).symm, he_eq.symm⟩
        · rintro ⟨hx_eq, he_eq⟩ w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (hFlagVertSimp fl vx).mpr (Or.inl (hvx_simp.trans (hx_eq ▸ rfl)))
          · rw [Finset.mem_singleton.mp hw']
            exact (hFlagVertSimp fl ve).mpr (Or.inr (Or.inl (hve_simp.trans he_eq.symm)))
      have hfl₁_in : fl₁ ∈ (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ Finset.univ ∧ Exe ⊆ fc1kFlagTri m fl) := by
        rw [hFiltEq]; simp
      have hfl₂_in : fl₂ ∈ (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ Finset.univ ∧ Exe ⊆ fc1kFlagTri m fl) := by
        rw [hFiltEq]; simp
      obtain ⟨hx₁, he₁⟩ := (hExeSubIff fl₁).mp (Finset.mem_filter.mp hfl₁_in).2.2
      obtain ⟨hx₂, he₂⟩ := (hExeSubIff fl₂).mp (Finset.mem_filter.mp hfl₂_in).2.2
      obtain ⟨t₁, hτ₁, hsub₁, _, _⟩ := (hMemAllFlags fl₁.1).mp fl₁.2
      obtain ⟨t₂, hτ₂, hsub₂, _, _⟩ := (hMemAllFlags fl₂.1).mp fl₂.2
      have hτ12_ne : fc1kKuhnTri m t₁ ≠ fc1kKuhnTri m t₂ := by
        intro hτ_eq
        apply hfl12_ne
        exact Subtype.ext (Prod.ext (hx₁.trans hx₂.symm)
          (Prod.ext (he₁.trans he₂.symm) (hτ₁.trans (hτ_eq.trans hτ₂.symm))))
      refine ⟨t₁, t₂, hτ12_ne, he₁ ▸ hτ₁ ▸ hsub₁, he₂ ▸ hτ₂ ▸ hsub₂, ?_⟩
      intro t ht_sub
      have hflt_mem : (x, e, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemAllFlags _).mpr ⟨t, rfl, ht_sub, he_card, hx_e⟩
      let flt : {z // z ∈ fc1kAllFlags m} := ⟨(x, e, fc1kKuhnTri m t), hflt_mem⟩
      have hflt_filt : flt ∈ (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ Finset.univ ∧ Exe ⊆ fc1kFlagTri m fl) :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _, (hExeSubIff flt).mpr ⟨rfl, rfl⟩⟩
      rw [hFiltEq] at hflt_filt
      rcases Finset.mem_insert.mp hflt_filt with h_eq1 | h_eq2
      · left; exact (congrArg (fun fl : {z // z ∈ fc1kAllFlags m} => fl.1.2.2) h_eq1).trans hτ₁
      · right; exact (congrArg (fun fl : {z // z ∈ fc1kAllFlags m} => fl.1.2.2) (Finset.mem_singleton.mp h_eq2)).trans hτ₂
    have hDualIff : ∀ E : Finset (Fin N_D), E ∈ Γ ↔ IsFC1KDualBdryEdge m B E := by
      intro E
      constructor
      · intro hE
        obtain ⟨hE_edge, hE_mult1⟩ := Finset.mem_filter.mp hE
        obtain ⟨_, hE_card2, f₀, hf₀, hE_sub₀⟩ := Finset.mem_filter.mp hE_edge
        obtain ⟨fl₀, hx₀_B, rfl⟩ := (hMemTrisOf B f₀).mp hf₀
        obtain ⟨t₀, hτ₀, he₀_sub, he₀_card, hx₀_e⟩ := (hMemAllFlags fl₀.1).mp fl₀.2
        let x₀ := fl₀.1.1
        let e₀ := fl₀.1.2.1
        let τ₀ := fl₀.1.2.2
        have h1 : ({x₀} : Finset (GridVert m)) ∈ fc1kSimplices m := hSingletonSimp x₀
        have h2 : e₀ ∈ fc1kSimplices m := hSimpMem e₀ t₀ ⟨x₀, hx₀_e⟩ (hτ₀ ▸ he₀_sub)
        have h3 : τ₀ ∈ fc1kSimplices m := hSimpMem τ₀ t₀ ⟨x₀, he₀_sub hx₀_e⟩ (hτ₀ ▸ Finset.Subset.rfl)
        let v₁ := fc1kEquiv m ⟨{x₀}, h1⟩
        let v₂ := fc1kEquiv m ⟨e₀, h2⟩
        let v₃ := fc1kEquiv m ⟨τ₀, h3⟩
        have hv₁_not_E : v₁ ∉ E := by
          intro hv₁_E
          have hSameMult : (K₁.filter (fun f => decide (E ⊆ f))).length =
              (K_all.filter (fun f => decide (E ⊆ f))).length := by
            rw [hMultEqCard B, hMultEqCard Finset.univ]
            congr 1
            ext fl
            simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ]
            refine ⟨fun h => h.2, fun hsub => ⟨?_, hsub⟩⟩
            have hv₁_fl : v₁ ∈ fc1kFlagTri m fl := hsub hv₁_E
            have hs := hSimpOfEquiv {x₀} h1
            have hx_eq : {x₀} = ({fl.1.1} : Finset (GridVert m)) :=
              hs.symm.trans (((hFlagVertCard fl v₁ hv₁_fl).1).mp (by rw [hs]; simp))
            exact (Finset.singleton_injective hx_eq) ▸ hx₀_B
          have hE_bdry_all : E ∈ surf2BdryEdges N_D K_all :=
            Finset.mem_filter.mpr ⟨hEdgeSubAll E hE_edge, hSameMult.symm.trans hE_mult1⟩
          obtain ⟨v_u, v_e', u', e', hpe', hu'_e', hvu_s, hve'_s, hEqE⟩ := (hPerimIff E).mp hE_bdry_all
          obtain ⟨he'_card, he'_bdry⟩ := hPerimEdgeCardAndBdry e' hpe'
          have hv₁_in : v₁ ∈ ({v_u, v_e'} : Finset (Fin N_D)) := hEqE ▸ hv₁_E
          rcases Finset.mem_insert.mp hv₁_in with h_eq_u | h_eq_e'
          · have hx_eq : ({x₀} : Finset (GridVert m)) = {u'} :=
              (hSimpOfEquiv {x₀} h1).symm.trans ((congrArg (fc1kSimpOf m) h_eq_u).trans hvu_s)
            exact hB_int x₀ hx₀_B ((Finset.singleton_injective hx_eq) ▸ he'_bdry u' hu'_e')
          · have hc := congrArg (fun v => (fc1kSimpOf m v).card) (Finset.mem_singleton.mp h_eq_e')
            rw [hSimpOfEquiv, hve'_s, he'_card] at hc; simp at hc
        have hE_sub23 : E ⊆ ({v₂, v₃} : Finset (Fin N_D)) := by
          intro w hw
          have hw_f : w ∈ ({v₁, v₂, v₃} : Finset (Fin N_D)) := hE_sub₀ hw
          rcases Finset.mem_insert.mp hw_f with rfl | hw23
          · exact False.elim (hv₁_not_E hw)
          · exact hw23
        have hE_eq23 : E = {v₂, v₃} :=
          (Finset.eq_of_subset_of_card_le hE_sub23 (Finset.card_insert_le v₂ {v₃} |>.trans (by rw [hE_card2]; simp)))
        have her_card1 : (e₀.erase x₀).card = 1 := by
          rw [Finset.card_erase_of_mem hx₀_e, he₀_card]
        obtain ⟨y, hy_er⟩ := Finset.card_eq_one.mp her_card1
        have hy_mem_er : y ∈ e₀.erase x₀ := by rw [hy_er]; simp
        have hyx₀ : y ≠ x₀ := (Finset.mem_erase.mp hy_mem_er).1
        have he₀_eq : e₀ = {x₀, y} := by
          have hins := (Finset.insert_erase hx₀_e).symm
          rwa [hy_er] at hins
        have hy_not_B : y ∉ B := by
          intro hy_B
          have hfly_mem : (y, e₀, τ₀) ∈ fc1kAllFlags m :=
            (hMemAllFlags _).mpr ⟨t₀, hτ₀, he₀_sub, he₀_card, by rw [he₀_eq]; simp⟩
          let fl_y : {z // z ∈ fc1kAllFlags m} := ⟨(y, e₀, τ₀), hfly_mem⟩
          have hfl_ne : fl₀ ≠ fl_y := fun h => hyx₀.symm (congrArg (fun fl : {z // z ∈ fc1kAllFlags m} => fl.1.1) h)
          have hsub_y : E ⊆ fc1kFlagTri m fl_y := by
            rw [hE_eq23]
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact (hFlagVertSimp fl_y v₂).mpr (Or.inr (Or.inl (hSimpOfEquiv _ _)))
            · rw [Finset.mem_singleton.mp hw']
              exact (hFlagVertSimp fl_y v₃).mpr (Or.inr (Or.inr (hSimpOfEquiv _ _)))
          have h2le : 2 ≤ ((fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ B ∧ E ⊆ fc1kFlagTri m fl)).card := by
            have hpair : ({fl₀, fl_y} : Finset {z // z ∈ fc1kAllFlags m}) ⊆
                (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ B ∧ E ⊆ fc1kFlagTri m fl) := by
              intro fl hfl
              rcases Finset.mem_insert.mp hfl with rfl | hfl'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₀_B, hE_sub₀⟩
              · rw [Finset.mem_singleton.mp hfl']
                exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy_B, hsub_y⟩
            calc 2 = ({fl₀, fl_y} : Finset _).card := (Finset.card_pair hfl_ne).symm
              _ ≤ _ := Finset.card_le_card hpair
          rw [hMultEqCard] at hE_mult1
          omega
        exact ⟨v₂, v₃, x₀, y, t₀, hx₀_B, hy_not_B, (hSimpOfEquiv e₀ h2).trans he₀_eq,
          (hSimpOfEquiv τ₀ h3).trans hτ₀, he₀_eq ▸ hτ₀ ▸ he₀_sub, hE_eq23⟩
      · rintro ⟨v_e, v_t, x, y, t, hx_B, hy_not_B, hve_s, hvt_s, hxy_sub, rfl⟩
        have hxy_ne : x ≠ y := fun h => hy_not_B (h ▸ hx_B)
        have he_card : ({x, y} : Finset (GridVert m)).card = 2 := Finset.card_pair hxy_ne
        have hvet_ne : v_e ≠ v_t := by
          intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
          rw [hve_s, hvt_s, he_card, hKuhnCard3 t] at hc; omega
        have hfl₀_mem : (x, ({x, y} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemAllFlags _).mpr ⟨t, rfl, hxy_sub, he_card, by simp⟩
        let fl₀ : {z // z ∈ fc1kAllFlags m} := ⟨(x, {x, y}, fc1kKuhnTri m t), hfl₀_mem⟩
        have hsub₀ : ({v_e, v_t} : Finset (Fin N_D)) ⊆ fc1kFlagTri m fl₀ := by
          intro w hw; rcases Finset.mem_insert.mp hw with hw_e | hw'
          · rw [hw_e]; exact (hFlagVertSimp fl₀ v_e).mpr (Or.inr (Or.inl hve_s))
          · rw [Finset.mem_singleton.mp hw']
            exact (hFlagVertSimp fl₀ v_t).mpr (Or.inr (Or.inr hvt_s))
        have hEdge : ({v_e, v_t} : Finset (Fin N_D)) ∈ surf2Edges N_D K₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hvet_ne, fc1kFlagTri m fl₀,
            (hMemTrisOf B _).mpr ⟨fl₀, hx_B, rfl⟩, hsub₀⟩
        refine Finset.mem_filter.mpr ⟨hEdge, ?_⟩
        rw [hMultEqCard]
        have hSing : (fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ B ∧ ({v_e, v_t} : Finset (Fin N_D)) ⊆ fc1kFlagTri m fl) = {fl₀} := by
          ext fl
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hfl_B, hsub⟩
            have hve_fl := hsub (Finset.mem_insert_self v_e {v_t})
            have hvt_fl := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v_t))
            have he_eq : ({x, y} : Finset (GridVert m)) = fl.1.2.1 :=
              hve_s.symm.trans (((hFlagVertCard fl v_e hve_fl).2.1).mp (by rw [hve_s]; exact he_card))
            have ht_eq : fc1kKuhnTri m t = fl.1.2.2 :=
              hvt_s.symm.trans (((hFlagVertCard fl v_t hvt_fl).2.2).mp (by rw [hvt_s]; exact hKuhnCard3 t))
            obtain ⟨_, _, _, _, hu_in_e⟩ := (hMemAllFlags fl.1).mp fl.2
            rw [← he_eq] at hu_in_e
            have hu_eq : fl.1.1 = x := by
              rcases Finset.mem_insert.mp hu_in_e with h | h
              · exact h
              · exfalso; exact hy_not_B ((Finset.mem_singleton.mp h) ▸ hfl_B)
            exact Subtype.ext (Prod.ext hu_eq (Prod.ext he_eq.symm ht_eq.symm))
          · rintro rfl; exact ⟨hx_B, hsub₀⟩
        rw [hSing]; simp
    have hLkNodup : ∀ v : Fin N_D,
        ((K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).Nodup := by
      intro v
      refine List.Nodup.map_on ?_ ((hTrisNodup B).filter _)
      intro f₁ hf₁ f₂ hf₂ hEq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      ext z
      by_cases hzv : z = v
      · subst hzv; exact ⟨fun _ => hv₂, fun _ => hv₁⟩
      · constructor <;> intro hz
        · have hzs : z ∈ f₁ \ {v} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzv⟩
          exact (Finset.mem_sdiff.mp (hEq ▸ hzs)).1
        · have hzs : z ∈ f₂ \ {v} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzv⟩
          exact (Finset.mem_sdiff.mp (hEq.symm ▸ hzs)).1
    have hLkDegEqMult : ∀ (v u : Fin N_D), u ≠ v →
        (((K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (K₁.filter (fun f => decide (({v, u} : Finset (Fin N_D)) ⊆ f))).length := by
      intro v u huv
      rw [List.filter_map, List.length_map, List.filter_filter]
      dsimp only [Function.comp_def]
      congr 1
      refine List.filter_congr fun f _ => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨huf, _⟩, hvf⟩ z hz
        rcases Finset.mem_insert.mp hz with hzv | hz'
        · rw [hzv]; exact hvf
        · rw [Finset.mem_singleton.mp hz']; exact huf
      · intro hsub
        exact ⟨⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv⟩,
          hsub (Finset.mem_insert_self v {u})⟩
    have hLkBdryCardEq : ∀ v ∈ surf2Verts N_D K₁,
        let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        (Γ.filter (fun E => v ∈ E)).card =
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card := by
      intro v _
      dsimp only
      let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let S₁ := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hImgEq : Γ.filter (fun E => v ∈ E) = S₁.image (fun u => ({v, u} : Finset (Fin N_D))) := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hE_G, hvE⟩
          obtain ⟨hE_edge, hE_m1⟩ := Finset.mem_filter.mp hE_G
          obtain ⟨_, hE_card2, f, hf, hE_sub⟩ := Finset.mem_filter.mp hE_edge
          have her1 : (E.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvE, hE_card2]
          obtain ⟨u, hu_er⟩ := Finset.card_eq_one.mp her1
          have hu_mem : u ∈ E.erase v := by rw [hu_er]; simp
          have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
          have hE_eq : E = {v, u} := by
            have hins := (Finset.insert_erase hvE).symm
            rwa [hu_er] at hins
          refine ⟨u, ?_, hE_eq.symm⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine ⟨f \ {v}, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hE_sub hvE)⟩, rfl⟩, ?_⟩
            exact Finset.mem_sdiff.mpr ⟨hE_sub (Finset.mem_erase.mp hu_mem).2, Finset.notMem_singleton.mpr huv⟩
          · rw [hLkDegEqMult v u huv, ← hE_eq]; exact hE_m1
        · rintro ⟨u, hu_S1, rfl⟩
          obtain ⟨hu_lk, hu_deg1⟩ := Finset.mem_filter.mp hu_S1
          obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu_lk
          obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs_lk
          have hf_K1 : f ∈ K₁ := (List.mem_filter.mp hf_filt).1
          have hv_f : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
          have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_s).1
          have huv : u ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu_s).2
          have hvu_edge : ({v, u} : Finset (Fin N_D)) ∈ surf2Edges N_D K₁ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_K1, fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hv_f
              · rw [Finset.mem_singleton.mp hz']; exact hu_f⟩
          rw [hLkDegEqMult v u huv] at hu_deg1
          exact ⟨Finset.mem_filter.mpr ⟨hvu_edge, hu_deg1⟩, by simp⟩
      rw [hImgEq]
      refine Finset.card_image_of_injOn ?_
      intro u₁ hu₁ u₂ hu₂ hEq
      dsimp only at hEq
      have huv₁ : u₁ ≠ v := by
        obtain ⟨_, s, hs, hu⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hs
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu).2
      have hu₁_in : u₁ ∈ ({v, u₂} : Finset (Fin N_D)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      rcases Finset.mem_insert.mp hu₁_in with hu1_v | h_eq
      · exact False.elim (huv₁ hu1_v)
      · exact Finset.mem_singleton.mp h_eq
    have hLinkFullStar : ∀ v ∈ surf2Verts N_D K₁,
        (¬ ∃ E ∈ surf2BdryEdges N_D K_all, v ∈ E) →
        (∀ fl : {z // z ∈ fc1kAllFlags m}, v ∈ fc1kFlagTri m fl → fl.1.1 ∈ B) →
        let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ Γ, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ Γ, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_K1 hv_not_bdry_all hv_all_in_B
      dsimp only
      have hv_all : v ∈ surf2Verts N_D K_all := by
        obtain ⟨_, f, hf, hvf⟩ := Finset.mem_filter.mp hv_K1
        obtain ⟨fl, _, rfl⟩ := (hMemTrisOf B f).mp hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fc1kFlagTri m fl,
          (hMemTrisOf Finset.univ _).mpr ⟨fl, Finset.mem_univ _, rfl⟩, hvf⟩
      have hPermF : (K₁.filter (fun f => decide (v ∈ f))).Perm
          (K_all.filter (fun f => decide (v ∈ f))) := by
        refine List.perm_of_nodup_nodup_toFinset_eq ((hTrisNodup B).filter _)
          ((hTrisNodup Finset.univ).filter _) ?_
        ext f
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hf, hvf⟩
          obtain ⟨fl, _, rfl⟩ := (hMemTrisOf B f).mp hf
          exact ⟨(hMemTrisOf Finset.univ _).mpr ⟨fl, Finset.mem_univ _, rfl⟩, hvf⟩
        · rintro ⟨hf, hvf⟩
          obtain ⟨fl, _, rfl⟩ := (hMemTrisOf Finset.univ f).mp hf
          exact ⟨(hMemTrisOf B _).mpr ⟨fl, hv_all_in_B fl hvf, rfl⟩, hvf⟩
      let lk₁ := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lk_all := (K_all.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      have hPermLk : lk₁.Perm lk_all := hPermF.map _
      let lkV₁ := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lk₁, u ∈ s)
      let lkV_all := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lk_all, u ∈ s)
      have hEqV : lkV₁ = lkV_all := by
        ext u; simp only [lkV₁, lkV_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hPermLk.mem_iff.mp hs, hu⟩,
               fun ⟨s, hs, hu⟩ => ⟨s, hPermLk.mem_iff.mpr hs, hu⟩⟩
      obtain ⟨hConn_all, _, hDeg2_all⟩ := hDiskAll.2.2.2.2.1 v hv_all
      have hAllDeg2 := hDeg2_all hv_not_bdry_all
      have hDegEq : ∀ u : Fin N_D,
          (lk₁.filter (fun s => decide (u ∈ s))).length =
          (lk_all.filter (fun s => decide (u ∈ s))).length :=
        fun u => (hPermLk.filter _).length_eq
      have hTransRel : ∀ a b : Fin N_D,
          Relation.ReflTransGen (fun x y => ∃ s ∈ lk_all, x ∈ s ∧ y ∈ s) a b →
          Relation.ReflTransGen (fun x y => ∃ s ∈ lk₁, x ∈ s ∧ y ∈ s) a b := by
        intro a b hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact (Relation.ReflTransGen.single ⟨s, hPermLk.mem_iff.mpr hs, ha, hb⟩).trans ih
      have hConn₁ : IsSimpleGraphConn lkV₁ lk₁ := by
        refine ⟨hEqV.symm ▸ hConn_all.1, fun u₁ hu₁ u₂ hu₂ => ?_⟩
        have hu₁_all : u₁ ∈ lkV_all := hEqV ▸ hu₁
        have hu₂_all : u₂ ∈ lkV_all := hEqV ▸ hu₂
        exact hTransRel u₁ u₂ (hConn_all.2 u₁ hu₁_all u₂ hu₂_all)
      have hDeg2₁ : ∀ u ∈ lkV₁, (lk₁.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rw [hDegEq u]
        have hu_all : u ∈ lkV_all := hEqV ▸ hu
        exact hAllDeg2 u hu_all
      have hNotBdry₁ : ¬ ∃ e ∈ Γ, v ∈ e := by
        rintro ⟨E, hE, hvE⟩
        have hpos : 0 < (Γ.filter (fun E' => v ∈ E')).card :=
          Finset.card_pos.mpr ⟨E, Finset.mem_filter.mpr ⟨hE, hvE⟩⟩
        rw [hLkBdryCardEq v hv_K1] at hpos
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        obtain ⟨hu_V, hu_1⟩ := Finset.mem_filter.mp hu
        have hu_2 := hDeg2₁ u hu_V
        change (lk₁.filter (fun s => decide (u ∈ s))).length = 1 at hu_1
        rw [hu_2] at hu_1
        cases hu_1
      exact ⟨hConn₁, fun h => False.elim (hNotBdry₁ h), fun _ => hDeg2₁⟩
    have hLinkPath2 : ∀ (v p₀ p₁ p₂ : Fin N_D),
        v ∈ surf2Verts N_D K₁ →
        p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
        (∀ s : Finset (Fin N_D),
          s ∈ (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) ↔
            s = {p₀, p₁} ∨ s = {p₁, p₂}) →
        let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ Γ, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ Γ, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v p₀ p₁ p₂ hv_K1 hp01 hp02 hp12 hMemIff
      dsimp only
      let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let L₂ : List (Finset (Fin N_D)) := [{p₀, p₁}, {p₁, p₂}]
      have hs_ne : ({p₀, p₁} : Finset (Fin N_D)) ≠ {p₁, p₂} := by
        intro h; have hp₀_in : p₀ ∈ ({p₁, p₂} : Finset (Fin N_D)) := h ▸ (by simp)
        rcases Finset.mem_insert.mp hp₀_in with rfl | h'
        · exact hp01 rfl
        · exact hp02 (Finset.mem_singleton.mp h')
      have hL₂_nd : L₂.Nodup := by simp [L₂, hs_ne]
      have hPerm : lkEdges.Perm L₂ := by
        refine List.perm_of_nodup_nodup_toFinset_eq (hLkNodup v) hL₂_nd ?_
        ext s; simp only [List.mem_toFinset, L₂, List.mem_cons, List.not_mem_nil, or_false]
        exact hMemIff s
      have hDegEq : ∀ u : Fin N_D,
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (L₂.filter (fun s => decide (u ∈ s))).length :=
        fun u => (hPerm.filter _).length_eq
      have hVertsEq : lkVerts = {p₀, p₁, p₂} := by
        ext u
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and, hMemIff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨s, hs | hs, hu⟩
          · rw [hs] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu0 | hu1
            · exact Or.inl hu0
            · exact Or.inr (Or.inl hu1)
          · rw [hs] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu1 | hu2
            · exact Or.inr (Or.inl hu1)
            · exact Or.inr (Or.inr hu2)
        · rintro (hu | hu | hu)
          · rw [hu]; exact ⟨{p₀, p₁}, Or.inl rfl, by simp⟩
          · rw [hu]; exact ⟨{p₀, p₁}, Or.inl rfl, by simp⟩
          · rw [hu]; exact ⟨{p₁, p₂}, Or.inr rfl, by simp⟩
      have hDeg_p0 : (lkEdges.filter (fun s => decide (p₀ ∈ s))).length = 1 := by
        rw [hDegEq]; simp [L₂, hp01, hp02]
      have hDeg_p1 : (lkEdges.filter (fun s => decide (p₁ ∈ s))).length = 2 := by
        rw [hDegEq]; simp [L₂]
      have hDeg_p2 : (lkEdges.filter (fun s => decide (p₂ ∈ s))).length = 1 := by
        rw [hDegEq]; simp [L₂, hp02.symm, hp12.symm]
      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        have hs01 : ({p₀, p₁} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inl rfl)
        have hs12 : ({p₁, p₂} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inr rfl)
        have hToP1 : ∀ u ∈ lkVerts,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u p₁ := by
          intro u hu; rw [hVertsEq] at hu
          rcases Finset.mem_insert.mp hu with hu0 | hu'
          · rw [hu0]; exact Relation.ReflTransGen.single ⟨{p₀, p₁}, hs01, by simp, by simp⟩
          · rcases Finset.mem_insert.mp hu' with hu1 | hu''
            · rw [hu1]
            · rw [Finset.mem_singleton.mp hu'']
              exact Relation.ReflTransGen.single ⟨{p₁, p₂}, hs12, by simp, by simp⟩
        have hFromP1 : ∀ u ∈ lkVerts,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) p₁ u := by
          intro u hu; rw [hVertsEq] at hu
          rcases Finset.mem_insert.mp hu with hu0 | hu'
          · rw [hu0]; exact Relation.ReflTransGen.single ⟨{p₀, p₁}, hs01, by simp, by simp⟩
          · rcases Finset.mem_insert.mp hu' with hu1 | hu''
            · rw [hu1]
            · rw [Finset.mem_singleton.mp hu'']
              exact Relation.ReflTransGen.single ⟨{p₁, p₂}, hs12, by simp, by simp⟩
        exact ⟨⟨p₀, by rw [hVertsEq]; simp⟩, fun u₁ hu₁ u₂ hu₂ => (hToP1 u₁ hu₁).trans (hFromP1 u₂ hu₂)⟩
      have hFiltDeg1 : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = {p₀, p₂} := by
        ext u
        simp only [Finset.mem_filter, hVertsEq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu | hu | hu, h1⟩
          · exact Or.inl hu
          · rw [hu, hDeg_p1] at h1; cases h1
          · exact Or.inr hu
        · rintro (hu | hu)
          · rw [hu]; exact ⟨Or.inl rfl, hDeg_p0⟩
          · rw [hu]; exact ⟨Or.inr (Or.inr rfl), hDeg_p2⟩
      have hHasBdry : ∃ e ∈ Γ, v ∈ e := by
        have hcard2 : (Γ.filter (fun E => v ∈ E)).card = 2 := by
          rw [hLkBdryCardEq v hv_K1, hFiltDeg1]
          exact Finset.card_pair hp02
        obtain ⟨E, hE⟩ := Finset.card_pos.mp (by omega : 0 < (Γ.filter (fun E => v ∈ E)).card)
        exact ⟨E, (Finset.mem_filter.mp hE).1, (Finset.mem_filter.mp hE).2⟩
      refine ⟨hConn, fun _ => ⟨by rw [hFiltDeg1]; exact Finset.card_pair hp02, ?_⟩,
        fun hn => False.elim (hn hHasBdry)⟩
      intro u hu; change u ∈ lkVerts at hu; rw [hVertsEq] at hu
      rcases Finset.mem_insert.mp hu with hu0 | hu'
      · rw [hu0]; exact Or.inl hDeg_p0
      · rcases Finset.mem_insert.mp hu' with hu1 | hu''
        · rw [hu1]; exact Or.inr hDeg_p1
        · rw [Finset.mem_singleton.mp hu'']; exact Or.inl hDeg_p2
    have hLinkPath4 : ∀ (v p₀ p₁ p₂ p₃ p₄ : Fin N_D),
        v ∈ surf2Verts N_D K₁ →
        [p₀, p₁, p₂, p₃, p₄].Nodup →
        (∀ s : Finset (Fin N_D),
          s ∈ (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) ↔
            s = {p₀, p₁} ∨ s = {p₁, p₂} ∨ s = {p₂, p₃} ∨ s = {p₃, p₄}) →
        let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ Γ, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ Γ, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v p₀ p₁ p₂ p₃ p₄ hv_K1 hNodup5 hMemIff
      dsimp only
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hNodup5
      rcases hNodup5 with ⟨⟨hp01, hp02, hp03, hp04⟩, ⟨hp12, hp13, hp14⟩, ⟨hp23, hp24⟩, hp34⟩
      let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let L₄ : List (Finset (Fin N_D)) := [{p₀, p₁}, {p₁, p₂}, {p₂, p₃}, {p₃, p₄}]
      have hPairNe : ∀ {a b c d : Fin N_D}, a ∉ ({c, d} : Finset (Fin N_D)) →
          ({a, b} : Finset (Fin N_D)) ≠ {c, d} := by
        intro a b c d ha hEq
        exact ha (hEq ▸ by simp)
      have hL₄_nd : L₄.Nodup := by
        simp only [L₄, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hPairNe (by simp [hp01, hp02]), hPairNe (by simp [hp02, hp03]),
          hPairNe (by simp [hp03, hp04])⟩,
          ⟨hPairNe (by simp [hp12, hp13]), hPairNe (by simp [hp13, hp14])⟩,
          hPairNe (by simp [hp23, hp24])⟩
      have hPerm : lkEdges.Perm L₄ := by
        refine List.perm_of_nodup_nodup_toFinset_eq (hLkNodup v) hL₄_nd ?_
        ext s; simp only [List.mem_toFinset, L₄, List.mem_cons, List.not_mem_nil, or_false]
        exact hMemIff s
      have hDegEq : ∀ u : Fin N_D,
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (L₄.filter (fun s => decide (u ∈ s))).length :=
        fun u => (hPerm.filter _).length_eq
      have hVertsEq : lkVerts = {p₀, p₁, p₂, p₃, p₄} := by
        ext u
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and, hMemIff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨s, hs | hs | hs | hs, hu⟩
          · rw [hs] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu0 | hu1
            · exact Or.inl hu0
            · exact Or.inr (Or.inl hu1)
          · rw [hs] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu1 | hu2
            · exact Or.inr (Or.inl hu1)
            · exact Or.inr (Or.inr (Or.inl hu2))
          · rw [hs] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu2 | hu3
            · exact Or.inr (Or.inr (Or.inl hu2))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hu3)))
          · rw [hs] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu3 | hu4
            · exact Or.inr (Or.inr (Or.inr (Or.inl hu3)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hu4)))
        · rintro (hu | hu | hu | hu | hu)
          · rw [hu]; exact ⟨{p₀, p₁}, Or.inl rfl, by simp⟩
          · rw [hu]; exact ⟨{p₀, p₁}, Or.inl rfl, by simp⟩
          · rw [hu]; exact ⟨{p₁, p₂}, Or.inr (Or.inl rfl), by simp⟩
          · rw [hu]; exact ⟨{p₂, p₃}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
          · rw [hu]; exact ⟨{p₃, p₄}, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
      have hDeg_p0 : (lkEdges.filter (fun s => decide (p₀ ∈ s))).length = 1 := by
        rw [hDegEq]; simp [L₄, hp01, hp02, hp03, hp04]
      have hDeg_p1 : (lkEdges.filter (fun s => decide (p₁ ∈ s))).length = 2 := by
        rw [hDegEq]; simp [L₄, hp12, hp13, hp14]
      have hDeg_p2 : (lkEdges.filter (fun s => decide (p₂ ∈ s))).length = 2 := by
        rw [hDegEq]; simp [L₄, Ne.symm hp02, Ne.symm hp12, hp23, hp24]
      have hDeg_p3 : (lkEdges.filter (fun s => decide (p₃ ∈ s))).length = 2 := by
        rw [hDegEq]; simp [L₄, Ne.symm hp03, Ne.symm hp13, Ne.symm hp23, hp34]
      have hDeg_p4 : (lkEdges.filter (fun s => decide (p₄ ∈ s))).length = 1 := by
        rw [hDegEq]; simp [L₄, Ne.symm hp04, Ne.symm hp14, Ne.symm hp24, Ne.symm hp34]
      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        have hs01 : ({p₀, p₁} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inl rfl)
        have hs12 : ({p₁, p₂} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inr (Or.inl rfl))
        have hs23 : ({p₂, p₃} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hs34 : ({p₃, p₄} : Finset (Fin N_D)) ∈ lkEdges := (hMemIff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
        let R := fun a b : Fin N_D => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
        have h01 : Relation.ReflTransGen R p₀ p₁ := Relation.ReflTransGen.single ⟨_, hs01, by simp, by simp⟩
        have h10 : Relation.ReflTransGen R p₁ p₀ := Relation.ReflTransGen.single ⟨_, hs01, by simp, by simp⟩
        have h12 : Relation.ReflTransGen R p₁ p₂ := Relation.ReflTransGen.single ⟨_, hs12, by simp, by simp⟩
        have h21 : Relation.ReflTransGen R p₂ p₁ := Relation.ReflTransGen.single ⟨_, hs12, by simp, by simp⟩
        have h23 : Relation.ReflTransGen R p₂ p₃ := Relation.ReflTransGen.single ⟨_, hs23, by simp, by simp⟩
        have h32 : Relation.ReflTransGen R p₃ p₂ := Relation.ReflTransGen.single ⟨_, hs23, by simp, by simp⟩
        have h34 : Relation.ReflTransGen R p₃ p₄ := Relation.ReflTransGen.single ⟨_, hs34, by simp, by simp⟩
        have h43 : Relation.ReflTransGen R p₄ p₃ := Relation.ReflTransGen.single ⟨_, hs34, by simp, by simp⟩
        have hToP2 : ∀ u ∈ lkVerts, Relation.ReflTransGen R u p₂ := by
          intro u hu; rw [hVertsEq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with hu | hu | hu | hu | hu
          · rw [hu]; exact h01.trans h12
          · rw [hu]; exact h12
          · rw [hu]
          · rw [hu]; exact h32
          · rw [hu]; exact h43.trans h32
        have hFromP2 : ∀ u ∈ lkVerts, Relation.ReflTransGen R p₂ u := by
          intro u hu; rw [hVertsEq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with hu | hu | hu | hu | hu
          · rw [hu]; exact h21.trans h10
          · rw [hu]; exact h21
          · rw [hu]
          · rw [hu]; exact h23
          · rw [hu]; exact h23.trans h34
        exact ⟨⟨p₀, by rw [hVertsEq]; simp⟩, fun u₁ hu₁ u₂ hu₂ => (hToP2 u₁ hu₁).trans (hFromP2 u₂ hu₂)⟩
      have hFiltDeg1 : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = {p₀, p₄} := by
        ext u
        simp only [Finset.mem_filter, hVertsEq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu | hu | hu | hu | hu, h1⟩
          · exact Or.inl hu
          · rw [hu, hDeg_p1] at h1; cases h1
          · rw [hu, hDeg_p2] at h1; cases h1
          · rw [hu, hDeg_p3] at h1; cases h1
          · exact Or.inr hu
        · rintro (hu | hu)
          · rw [hu]; exact ⟨Or.inl rfl, hDeg_p0⟩
          · rw [hu]; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hDeg_p4⟩
      have hHasBdry : ∃ e ∈ Γ, v ∈ e := by
        have hcard2 : (Γ.filter (fun E => v ∈ E)).card = 2 := by
          rw [hLkBdryCardEq v hv_K1, hFiltDeg1]
          exact Finset.card_pair hp04
        obtain ⟨E, hE⟩ := Finset.card_pos.mp (by omega : 0 < (Γ.filter (fun E => v ∈ E)).card)
        exact ⟨E, (Finset.mem_filter.mp hE).1, (Finset.mem_filter.mp hE).2⟩
      refine ⟨hConn, fun _ => ⟨by rw [hFiltDeg1]; exact Finset.card_pair hp04, ?_⟩,
        fun hn => False.elim (hn hHasBdry)⟩
      intro u hu; change u ∈ lkVerts at hu; rw [hVertsEq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu
      · rw [hu]; exact Or.inl hDeg_p0
      · rw [hu]; exact Or.inr hDeg_p1
      · rw [hu]; exact Or.inr hDeg_p2
      · rw [hu]; exact Or.inr hDeg_p3
      · rw [hu]; exact Or.inl hDeg_p4
    have hVertLinks : ∀ v ∈ surf2Verts N_D K₁,
        let lkEdges := (K₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := (Finset.univ : Finset (Fin N_D)).filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ Γ, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ Γ, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv_K1
      let σ := fc1kSimpOf m v
      have hσ_mem : σ ∈ fc1kSimplices m := hSimpOfMem v
      obtain ⟨⟨t_v, hσ_sub_tv⟩, hσ_lo, hσ_hi⟩ := hSimpBounds σ hσ_mem
      obtain ⟨_, f_wit, hf_wit, hv_fwit⟩ := Finset.mem_filter.mp hv_K1
      obtain ⟨fl_wit, hx_wit_B, rfl⟩ := (hMemTrisOf B f_wit).mp hf_wit
      have hEraseMid3 : ∀ {a b c : Fin N_D}, a ≠ b → b ≠ c →
          ({a, b, c} : Finset (Fin N_D)) \ {b} = {a, c} := by
        intro a b c hab hbc
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzb⟩
          · exact Or.inl rfl
          · exact False.elim (hzb rfl)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hab⟩
          · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
      have hEraseLast3 : ∀ {a b c : Fin N_D}, a ≠ c → b ≠ c →
          ({a, b, c} : Finset (Fin N_D)) \ {c} = {a, b} := by
        intro a b c hac hbc
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzc⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hzc rfl)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hac⟩
          · exact ⟨Or.inr (Or.inl rfl), hbc⟩
      have hCardCases : (fc1kSimpOf m v).card = 1 ∨ (fc1kSimpOf m v).card = 2 ∨
          (fc1kSimpOf m v).card = 3 := by
        change σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3
        omega
      rcases hCardCases with hC1 | hC2 | hC3
      · have hσ_eq : σ = {fl_wit.1.1} := ((hFlagVertCard fl_wit v hv_fwit).1).mp hC1
        have hv_not_bdry : ¬ ∃ E ∈ surf2BdryEdges N_D K_all, v ∈ E := by
          rintro ⟨E, hE, hvE⟩
          obtain ⟨v_u, v_e', u', e', hpe', hu'_e', hvu_s, hve'_s, hEqE⟩ := (hPerimIff E).mp hE
          obtain ⟨he'_card, he'_bdry⟩ := hPerimEdgeCardAndBdry e' hpe'
          rw [hEqE] at hvE
          rcases Finset.mem_insert.mp hvE with hv_u | hv_e'
          · have hx_eq : fl_wit.1.1 = u' :=
              Finset.singleton_injective (hσ_eq.symm.trans ((congrArg (fc1kSimpOf m) hv_u).trans hvu_s))
            exact hB_int fl_wit.1.1 hx_wit_B (hx_eq ▸ he'_bdry u' hu'_e')
          · have hv_eq := Finset.mem_singleton.mp hv_e'
            have hc := hC1; rw [hv_eq, hve'_s, he'_card] at hc; omega
        refine hLinkFullStar v hv_K1 hv_not_bdry ?_
        intro fl hv_fl
        have h_eq : {fl_wit.1.1} = ({fl.1.1} : Finset (GridVert m)) :=
          hσ_eq.symm.trans (((hFlagVertCard fl v hv_fl).1).mp hC1)
        exact (Finset.singleton_injective h_eq) ▸ hx_wit_B
      · have hσ_eq : σ = fl_wit.1.2.1 := ((hFlagVertCard fl_wit v hv_fwit).2.1).mp hC2
        obtain ⟨_, _, _, _, hxw_in⟩ := (hMemAllFlags fl_wit.1).mp fl_wit.2
        have hx_in_σ : fl_wit.1.1 ∈ σ := hσ_eq ▸ hxw_in
        have hv_not_bdry : ¬ ∃ E ∈ surf2BdryEdges N_D K_all, v ∈ E := by
          rintro ⟨E, hE, hvE⟩
          obtain ⟨v_u, v_e', u', e', hpe', _, hvu_s, hve'_s, hEqE⟩ := (hPerimIff E).mp hE
          obtain ⟨_, he'_bdry⟩ := hPerimEdgeCardAndBdry e' hpe'
          rw [hEqE] at hvE
          rcases Finset.mem_insert.mp hvE with hv_u | hv_e'
          · have hc := hC2; rw [hv_u, hvu_s] at hc; simp at hc
          · have he_eq : σ = e' := (congrArg (fc1kSimpOf m) (Finset.mem_singleton.mp hv_e')).trans hve'_s
            exact hB_int fl_wit.1.1 hx_wit_B (he'_bdry fl_wit.1.1 (he_eq ▸ hx_in_σ))
        by_cases hSubB : σ ⊆ B
        · refine hLinkFullStar v hv_K1 hv_not_bdry ?_
          intro fl hv_fl
          have hfl_e : σ = fl.1.2.1 := ((hFlagVertCard fl v hv_fl).2.1).mp hC2
          obtain ⟨_, _, _, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
          exact hSubB (hfl_e.symm ▸ hu_e)
        · let x₀ := fl_wit.1.1
          have her1 : (σ.erase x₀).card = 1 := by rw [Finset.card_erase_of_mem hx_in_σ, hC2]
          obtain ⟨y₀, hy₀_er⟩ := Finset.card_eq_one.mp her1
          have hy₀_mem : y₀ ∈ σ.erase x₀ := by rw [hy₀_er]; simp
          have hyx₀ : y₀ ≠ x₀ := (Finset.mem_erase.mp hy₀_mem).1
          have hσ_pair : σ = {x₀, y₀} := by
            have hins := (Finset.insert_erase hx_in_σ).symm
            rwa [hy₀_er] at hins
          have hy₀_not_B : y₀ ∉ B := by
            intro hyB; apply hSubB; rw [hσ_pair]
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_wit_B
            · rw [Finset.mem_singleton.mp hz']; exact hyB
          obtain ⟨t₁, t₂, hτ12_ne, hσ_sub1, hσ_sub2, hOnly12⟩ :=
            hEdgeTwoTris σ x₀ hσ_mem hC2 hx_in_σ hx_wit_B
          let vx₀ := fc1kEquiv m ⟨{x₀}, hSingletonSimp x₀⟩
          have hτ₁_simp : fc1kKuhnTri m t₁ ∈ fc1kSimplices m :=
            hSimpMem _ t₁ ⟨x₀, hσ_sub1 hx_in_σ⟩ Finset.Subset.rfl
          have hτ₂_simp : fc1kKuhnTri m t₂ ∈ fc1kSimplices m :=
            hSimpMem _ t₂ ⟨x₀, hσ_sub2 hx_in_σ⟩ Finset.Subset.rfl
          let vτ₁ := fc1kEquiv m ⟨fc1kKuhnTri m t₁, hτ₁_simp⟩
          let vτ₂ := fc1kEquiv m ⟨fc1kKuhnTri m t₂, hτ₂_simp⟩
          have hvτ1_ne_x0 : vτ₁ ≠ vx₀ := by
            intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
            rw [hSimpOfEquiv, hSimpOfEquiv, hKuhnCard3 t₁] at hc; simp at hc
          have hvτ1_ne_vτ2 : vτ₁ ≠ vτ₂ := by
            intro h; apply hτ12_ne
            have hs := congrArg (fc1kSimpOf m) h
            rwa [hSimpOfEquiv, hSimpOfEquiv] at hs
          have hvx0_ne_vτ2 : vx₀ ≠ vτ₂ := by
            intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
            rw [hSimpOfEquiv, hSimpOfEquiv, hKuhnCard3 t₂] at hc; simp at hc
          refine hLinkPath2 v vτ₁ vx₀ vτ₂ hv_K1 hvτ1_ne_x0 hvτ1_ne_vτ2 hvx0_ne_vτ2 ?_
          intro s
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨f, ⟨hf_K1, hv_f⟩, rfl⟩
            obtain ⟨fl, hfl_B, rfl⟩ := (hMemTrisOf B f).mp hf_K1
            have hfl_e : fl.1.2.1 = σ := (((hFlagVertCard fl v hv_f).2.1).mp hC2).symm
            obtain ⟨t, hfl_τ, he_fl_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
            rw [hfl_e, hσ_pair] at hu_e
            have hfl_u : fl.1.1 = x₀ := by
              rcases Finset.mem_insert.mp hu_e with h | h
              · exact h
              · exfalso; exact hy₀_not_B ((Finset.mem_singleton.mp h) ▸ hfl_B)
            have hσ_sub_t : σ ⊆ fc1kKuhnTri m t := by
              rwa [← hfl_e, ← hfl_τ]
            have hv_eq_fl2 : fc1kEquiv m ⟨fl.1.2.1, hfl_e ▸ hσ_mem⟩ = v :=
              hSimpOfInj (by rw [hSimpOfEquiv, hfl_e])
            rcases hOnly12 t hσ_sub_t with hτ_eq1 | hτ_eq2
            · left
              have hTriEq : fc1kFlagTri m fl = {vx₀, v, vτ₁} := by
                ext w; rw [hFlagVertSimp]
                simp only [Finset.mem_insert, Finset.mem_singleton, hfl_u, hfl_e, hfl_τ, hτ_eq1]
                constructor
                · rintro (hw1 | hw2 | hw3)
                  · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
                  · right; left; exact hSimpOfInj hw2
                  · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
                · rintro (rfl | rfl | rfl)
                  · left; exact hSimpOfEquiv _ _
                  · right; left; rfl
                  · right; right; exact hSimpOfEquiv _ _
              rw [hTriEq, hEraseMid3 (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hSimpOfEquiv, hC2] at hc; simp at hc)
                (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hC2, hSimpOfEquiv, hKuhnCard3 t₁] at hc; omega),
                Finset.pair_comm]
            · right
              have hTriEq : fc1kFlagTri m fl = {vx₀, v, vτ₂} := by
                ext w; rw [hFlagVertSimp]
                simp only [Finset.mem_insert, Finset.mem_singleton, hfl_u, hfl_e, hfl_τ, hτ_eq2]
                constructor
                · rintro (hw1 | hw2 | hw3)
                  · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
                  · right; left; exact hSimpOfInj hw2
                  · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
                · rintro (rfl | rfl | rfl)
                  · left; exact hSimpOfEquiv _ _
                  · right; left; rfl
                  · right; right; exact hSimpOfEquiv _ _
              rw [hTriEq, hEraseMid3 (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hSimpOfEquiv, hC2] at hc; simp at hc)
                (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hC2, hSimpOfEquiv, hKuhnCard3 t₂] at hc; omega)]
          · rintro (rfl | rfl)
            · have hfl₁_mem : (x₀, σ, fc1kKuhnTri m t₁) ∈ fc1kAllFlags m :=
                (hMemAllFlags _).mpr ⟨t₁, rfl, hσ_sub1, hC2, hx_in_σ⟩
              let fl₁ : {z // z ∈ fc1kAllFlags m} := ⟨(x₀, σ, fc1kKuhnTri m t₁), hfl₁_mem⟩
              refine ⟨fc1kFlagTri m fl₁, ⟨(hMemTrisOf B _).mpr ⟨fl₁, hx_wit_B, rfl⟩,
                (hFlagVertSimp fl₁ v).mpr (Or.inr (Or.inl rfl))⟩, ?_⟩
              have hTriEq : fc1kFlagTri m fl₁ = {vx₀, v, vτ₁} := by
                ext w; rw [hFlagVertSimp]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (hw1 | hw2 | hw3)
                  · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
                  · right; left; exact hSimpOfInj hw2
                  · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
                · rintro (rfl | rfl | rfl)
                  · left; exact hSimpOfEquiv _ _
                  · right; left; rfl
                  · right; right; exact hSimpOfEquiv _ _
              rw [hTriEq, hEraseMid3 (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hSimpOfEquiv, hC2] at hc; simp at hc)
                (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hC2, hSimpOfEquiv, hKuhnCard3 t₁] at hc; omega),
                Finset.pair_comm]
            · have hfl₂_mem : (x₀, σ, fc1kKuhnTri m t₂) ∈ fc1kAllFlags m :=
                (hMemAllFlags _).mpr ⟨t₂, rfl, hσ_sub2, hC2, hx_in_σ⟩
              let fl₂ : {z // z ∈ fc1kAllFlags m} := ⟨(x₀, σ, fc1kKuhnTri m t₂), hfl₂_mem⟩
              refine ⟨fc1kFlagTri m fl₂, ⟨(hMemTrisOf B _).mpr ⟨fl₂, hx_wit_B, rfl⟩,
                (hFlagVertSimp fl₂ v).mpr (Or.inr (Or.inl rfl))⟩, ?_⟩
              have hTriEq : fc1kFlagTri m fl₂ = {vx₀, v, vτ₂} := by
                ext w; rw [hFlagVertSimp]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (hw1 | hw2 | hw3)
                  · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
                  · right; left; exact hSimpOfInj hw2
                  · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
                · rintro (rfl | rfl | rfl)
                  · left; exact hSimpOfEquiv _ _
                  · right; left; rfl
                  · right; right; exact hSimpOfEquiv _ _
              rw [hTriEq, hEraseMid3 (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hSimpOfEquiv, hC2] at hc; simp at hc)
                (by
                  intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
                  rw [hC2, hSimpOfEquiv, hKuhnCard3 t₂] at hc; omega)]
      · have hσ3 : σ.card = 3 := hC3
        have hσ_eq_tv : σ = fc1kKuhnTri m t_v :=
          Finset.eq_of_subset_of_card_le hσ_sub_tv (by rw [hKuhnCard3 t_v, hσ3])
        have hv_not_bdry : ¬ ∃ E ∈ surf2BdryEdges N_D K_all, v ∈ E := by
          rintro ⟨E, hE, hvE⟩
          obtain ⟨v_u, v_e', _, e', hpe', _, hvu_s, hve'_s, hEqE⟩ := (hPerimIff E).mp hE
          obtain ⟨he'_card, _⟩ := hPerimEdgeCardAndBdry e' hpe'
          rw [hEqE] at hvE
          rcases Finset.mem_insert.mp hvE with hv_u | hv_e'
          · have hc := hC3; rw [hv_u, hvu_s] at hc; simp at hc
          · have hv_eq := Finset.mem_singleton.mp hv_e'
            have hc := hC3; rw [hv_eq, hve'_s, he'_card] at hc; omega
        have hσ_eq_wit : σ = fl_wit.1.2.2 := ((hFlagVertCard fl_wit v hv_fwit).2.2).mp hC3
        obtain ⟨_, _, he_wit_sub, _, hx_wit_e⟩ := (hMemAllFlags fl_wit.1).mp fl_wit.2
        have hx_in_σ : fl_wit.1.1 ∈ σ := hσ_eq_wit ▸ he_wit_sub hx_wit_e
        by_cases hSubB : σ ⊆ B
        · refine hLinkFullStar v hv_K1 hv_not_bdry ?_
          intro fl hv_fl
          have hfl_τ : σ = fl.1.2.2 := ((hFlagVertCard fl v hv_fl).2.2).mp hC3
          obtain ⟨_, _, he_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
          exact hSubB (hfl_τ.symm ▸ he_sub hu_e)
        · have hInterPos : 0 < (σ ∩ B).card :=
            Finset.card_pos.mpr ⟨fl_wit.1.1, Finset.mem_inter.mpr ⟨hx_in_σ, hx_wit_B⟩⟩
          have hInterLt : (σ ∩ B).card < 3 := by
            have hle : (σ ∩ B).card ≤ σ.card := Finset.card_le_card Finset.inter_subset_left
            rcases lt_or_eq_of_le hle with hlt | heq
            · rwa [hσ3] at hlt
            · exfalso
              have hEqInter : σ ∩ B = σ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              exact hSubB (fun z hz => (Finset.mem_inter.mp (hEqInter ▸ hz)).2)
          have hFlagCutV : ∀ (u : GridVert m) (e : Finset (GridVert m))
              (he_sub : e ⊆ σ) (he_c2 : e.card = 2) (hu_e : u ∈ e),
              ∃ fl : {z // z ∈ fc1kAllFlags m},
                fl.1 = (u, e, σ) ∧
                fc1kFlagTri m fl \ {v} =
                  {fc1kEquiv m ⟨{u}, hSingletonSimp u⟩,
                   fc1kEquiv m ⟨e, hSimpMem e t_v ⟨u, hu_e⟩ (hσ_eq_tv ▸ he_sub)⟩} := by
            intro u e he_sub he_c2 hu_e
            have hfl_m : (u, e, σ) ∈ fc1kAllFlags m :=
              (hMemAllFlags _).mpr ⟨t_v, hσ_eq_tv, he_sub, he_c2, hu_e⟩
            let fl : {z // z ∈ fc1kAllFlags m} := ⟨(u, e, σ), hfl_m⟩
            let vu := fc1kEquiv m ⟨{u}, hSingletonSimp u⟩
            let ve := fc1kEquiv m ⟨e, hSimpMem e t_v ⟨u, hu_e⟩ (hσ_eq_tv ▸ he_sub)⟩
            have hTriEq : fc1kFlagTri m fl = {vu, ve, v} := by
              ext w; rw [hFlagVertSimp]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (hw1 | hw2 | hw3)
                · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
                · right; left; exact hSimpOfInj (hw2.trans (hSimpOfEquiv _ _).symm)
                · right; right; exact hSimpOfInj hw3
              · rintro (rfl | rfl | rfl)
                · left; exact hSimpOfEquiv _ _
                · right; left; exact hSimpOfEquiv _ _
                · right; right; rfl
            refine ⟨fl, rfl, ?_⟩
            rw [hTriEq]
            refine hEraseLast3 ?_ ?_
            · intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
              rw [hSimpOfEquiv, hC3] at hc; simp at hc
            · intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
              rw [hSimpOfEquiv, he_c2, hC3] at hc; omega
          have hInter12 : (σ ∩ B).card = 1 ∨ (σ ∩ B).card = 2 := by omega
          rcases hInter12 with hI1 | hI2
          · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hI1
            have hu₀_mem : u₀ ∈ σ ∩ B := by rw [hu₀_eq]; simp
            obtain ⟨hu₀_σ, hu₀_B⟩ := Finset.mem_inter.mp hu₀_mem
            have her2 : (σ.erase u₀).card = 2 := by rw [Finset.card_erase_of_mem hu₀_σ, hσ3]
            obtain ⟨u₁, u₂, hu12, her_eq⟩ := Finset.card_eq_two.mp her2
            have hu₁_er : u₁ ∈ σ.erase u₀ := by rw [her_eq]; simp
            have hu₂_er : u₂ ∈ σ.erase u₀ := by rw [her_eq]; simp
            have hu01 : u₀ ≠ u₁ := (Finset.mem_erase.mp hu₁_er).1.symm
            have hu02 : u₀ ≠ u₂ := (Finset.mem_erase.mp hu₂_er).1.symm
            have hu₁_σ : u₁ ∈ σ := (Finset.mem_erase.mp hu₁_er).2
            have hu₂_σ : u₂ ∈ σ := (Finset.mem_erase.mp hu₂_er).2
            let e₁ : Finset (GridVert m) := {u₀, u₁}
            let e₂ : Finset (GridVert m) := {u₀, u₂}
            have he₁_sub : e₁ ⊆ σ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu₀_σ
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_σ
            have he₂_sub : e₂ ⊆ σ := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu₀_σ
              · rw [Finset.mem_singleton.mp hz']; exact hu₂_σ
            let vu₀ := fc1kEquiv m ⟨{u₀}, hSingletonSimp u₀⟩
            let ve₁ := fc1kEquiv m ⟨e₁, hSimpMem e₁ t_v ⟨u₀, by simp [e₁]⟩ (hσ_eq_tv ▸ he₁_sub)⟩
            let ve₂ := fc1kEquiv m ⟨e₂, hSimpMem e₂ t_v ⟨u₀, by simp [e₂]⟩ (hσ_eq_tv ▸ he₂_sub)⟩
            have hve1_ne_vu0 : ve₁ ≠ vu₀ := by
              intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
              rw [hSimpOfEquiv, hSimpOfEquiv, Finset.card_pair hu01] at hc; simp at hc
            have hve1_ne_ve2 : ve₁ ≠ ve₂ := by
              intro h; have hs := congrArg (fc1kSimpOf m) h
              rw [hSimpOfEquiv, hSimpOfEquiv] at hs
              have hu₁_in : u₁ ∈ e₂ := hs ▸ (by simp [e₁])
              rcases Finset.mem_insert.mp hu₁_in with rfl | h'
              · exact hu01 rfl
              · exact hu12 (Finset.mem_singleton.mp h')
            have hvu0_ne_ve2 : vu₀ ≠ ve₂ := by
              intro h; have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
              rw [hSimpOfEquiv, hSimpOfEquiv, Finset.card_pair hu02] at hc; simp at hc
            refine hLinkPath2 v ve₁ vu₀ ve₂ hv_K1 hve1_ne_vu0 hve1_ne_ve2 hvu0_ne_ve2 ?_
            intro s
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨f, ⟨hf_K1, hv_f⟩, rfl⟩
              obtain ⟨fl, hfl_B, rfl⟩ := (hMemTrisOf B f).mp hf_K1
              have hfl_τ : fl.1.2.2 = σ := (((hFlagVertCard fl v hv_f).2.2).mp hC3).symm
              obtain ⟨_, _, he_sub, he_c2, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
              rw [hfl_τ] at he_sub
              have hfl_u : fl.1.1 = u₀ := by
                have hmem_int : fl.1.1 ∈ σ ∩ B := Finset.mem_inter.mpr ⟨he_sub hu_e, hfl_B⟩
                rwa [hu₀_eq, Finset.mem_singleton] at hmem_int
              rw [hfl_u] at hu_e
              have her_e1 : (fl.1.2.1.erase u₀).card = 1 := by
                rw [Finset.card_erase_of_mem hu_e, he_c2]
              obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp her_e1
              have hz_er_σ : z ∈ σ.erase u₀ := by
                have hz_er_e : z ∈ fl.1.2.1.erase u₀ := by rw [hz_eq]; simp
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_er_e).1,
                  he_sub (Finset.mem_erase.mp hz_er_e).2⟩
              have he_ins : fl.1.2.1 = insert u₀ {z} := by
                rw [← hz_eq]; exact (Finset.insert_erase hu_e).symm
              rw [her_eq] at hz_er_σ
              rcases Finset.mem_insert.mp hz_er_σ with rfl | hz_u2
              · left
                obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₁ he₁_sub (Finset.card_pair hu01) (by simp [e₁])
                have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hfl_u (Prod.ext he_ins hfl_τ)).trans hfl'_val.symm)
                rw [hfl_eq, hfl'_sdiff, Finset.pair_comm]
              · right
                rw [Finset.mem_singleton.mp hz_u2] at he_ins
                obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₂ he₂_sub (Finset.card_pair hu02) (by simp [e₂])
                have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hfl_u (Prod.ext he_ins hfl_τ)).trans hfl'_val.symm)
                rw [hfl_eq, hfl'_sdiff]
            · rintro (rfl | rfl)
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₁ he₁_sub (Finset.card_pair hu01) (by simp [e₁])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₀_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩,
                  hfl'_sdiff.trans (Finset.pair_comm _ _)⟩
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₂ he₂_sub (Finset.card_pair hu02) (by simp [e₂])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₀_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩, hfl'_sdiff⟩
          · obtain ⟨u₀, u₁, hu01, hInterEq⟩ := Finset.card_eq_two.mp hI2
            have hu₀_int : u₀ ∈ σ ∩ B := by rw [hInterEq]; simp
            have hu₁_int : u₁ ∈ σ ∩ B := by rw [hInterEq]; simp
            obtain ⟨hu₀_σ, hu₀_B⟩ := Finset.mem_inter.mp hu₀_int
            obtain ⟨hu₁_σ, hu₁_B⟩ := Finset.mem_inter.mp hu₁_int
            have hSdiffCard1 : (σ \ (σ ∩ B)).card = 1 := by
              have h := Finset.card_sdiff_add_card_inter σ B
              have heq_sd : σ \ (σ ∩ B) = σ \ B := by ext z; simp
              have hσ3 : σ.card = 3 := hC3
              rw [hI2, hσ3] at h
              rw [heq_sd]; omega
            obtain ⟨u₂, hu₂_sd⟩ := Finset.card_eq_one.mp hSdiffCard1
            have hu₂_mem : u₂ ∈ σ \ (σ ∩ B) := by rw [hu₂_sd]; simp
            have hu₂_σ : u₂ ∈ σ := (Finset.mem_sdiff.mp hu₂_mem).1
            have hu₂_not_int : u₂ ∉ σ ∩ B := (Finset.mem_sdiff.mp hu₂_mem).2
            have hu02 : u₀ ≠ u₂ := fun h => hu₂_not_int (h ▸ hu₀_int)
            have hu12 : u₁ ≠ u₂ := fun h => hu₂_not_int (h ▸ hu₁_int)
            have hσ_all3 : ∀ z ∈ σ, z = u₀ ∨ z = u₁ ∨ z = u₂ := by
              intro z hz
              by_cases hzB : z ∈ B
              · have hz_int : z ∈ σ ∩ B := Finset.mem_inter.mpr ⟨hz, hzB⟩
                rw [hInterEq] at hz_int
                rcases Finset.mem_insert.mp hz_int with hz0 | hz'
                · exact Or.inl hz0
                · exact Or.inr (Or.inl (Finset.mem_singleton.mp hz'))
              · have hz_sd : z ∈ σ \ (σ ∩ B) :=
                  Finset.mem_sdiff.mpr ⟨hz, fun h => hzB (Finset.mem_inter.mp h).2⟩
                rw [hu₂_sd] at hz_sd
                exact Or.inr (Or.inr (Finset.mem_singleton.mp hz_sd))
            let e₀₂ : Finset (GridVert m) := {u₀, u₂}
            let e₀₁ : Finset (GridVert m) := {u₀, u₁}
            let e₁₂ : Finset (GridVert m) := {u₁, u₂}
            have he₀₂_sub : e₀₂ ⊆ σ := fun z hz => by
              rcases Finset.mem_insert.mp hz with hz0 | hz'
              · rw [hz0]; exact hu₀_σ
              · rw [Finset.mem_singleton.mp hz']; exact hu₂_σ
            have he₀₁_sub : e₀₁ ⊆ σ := fun z hz => by
              rcases Finset.mem_insert.mp hz with hz0 | hz'
              · rw [hz0]; exact hu₀_σ
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_σ
            have he₁₂_sub : e₁₂ ⊆ σ := fun z hz => by
              rcases Finset.mem_insert.mp hz with hz1 | hz'
              · rw [hz1]; exact hu₁_σ
              · rw [Finset.mem_singleton.mp hz']; exact hu₂_σ
            let vu₀ := fc1kEquiv m ⟨{u₀}, hSingletonSimp u₀⟩
            let vu₁ := fc1kEquiv m ⟨{u₁}, hSingletonSimp u₁⟩
            let ve₀₂ := fc1kEquiv m ⟨e₀₂, hSimpMem e₀₂ t_v ⟨u₀, by simp [e₀₂]⟩ (hσ_eq_tv ▸ he₀₂_sub)⟩
            let ve₀₁ := fc1kEquiv m ⟨e₀₁, hSimpMem e₀₁ t_v ⟨u₀, by simp [e₀₁]⟩ (hσ_eq_tv ▸ he₀₁_sub)⟩
            let ve₁₂ := fc1kEquiv m ⟨e₁₂, hSimpMem e₁₂ t_v ⟨u₁, by simp [e₁₂]⟩ (hσ_eq_tv ▸ he₁₂_sub)⟩
            have hCardNe21 : ∀ (e : Finset (GridVert m)) (he : e ∈ fc1kSimplices m) (he2 : e.card = 2)
                (u : GridVert m), fc1kEquiv m ⟨e, he⟩ ≠ fc1kEquiv m ⟨{u}, hSingletonSimp u⟩ := by
              intro e he he2 u h
              have hc := congrArg (fun w => (fc1kSimpOf m w).card) h
              rw [hSimpOfEquiv, hSimpOfEquiv, he2] at hc; simp at hc
            have hNodup5 : [ve₀₂, vu₀, ve₀₁, vu₁, ve₁₂].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨hCardNe21 _ _ (Finset.card_pair hu02) _, ?_,
                hCardNe21 _ _ (Finset.card_pair hu02) _, ?_⟩,
                ⟨(hCardNe21 _ _ (Finset.card_pair hu01) _).symm, ?_,
                  (hCardNe21 _ _ (Finset.card_pair hu12) _).symm⟩,
                ⟨hCardNe21 _ _ (Finset.card_pair hu01) _, ?_⟩,
                (hCardNe21 _ _ (Finset.card_pair hu12) _).symm⟩
              · intro h; have hs := congrArg (fc1kSimpOf m) h; rw [hSimpOfEquiv, hSimpOfEquiv] at hs
                have : u₂ ∈ e₀₁ := hs ▸ (by simp [e₀₂])
                simp [e₀₁, hu02.symm, hu12.symm] at this
              · intro h; have hs := congrArg (fc1kSimpOf m) h; rw [hSimpOfEquiv, hSimpOfEquiv] at hs
                have : u₀ ∈ e₁₂ := hs ▸ (by simp [e₀₂])
                simp [e₁₂, hu01, hu02] at this
              · intro h; have hs := congrArg (fc1kSimpOf m) h; rw [hSimpOfEquiv, hSimpOfEquiv] at hs
                exact hu01 (Finset.singleton_injective hs)
              · intro h; have hs := congrArg (fc1kSimpOf m) h; rw [hSimpOfEquiv, hSimpOfEquiv] at hs
                have : u₀ ∈ e₁₂ := hs ▸ (by simp [e₀₁])
                simp [e₁₂, hu01, hu02] at this
            refine hLinkPath4 v ve₀₂ vu₀ ve₀₁ vu₁ ve₁₂ hv_K1 hNodup5 ?_
            intro s
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨f, ⟨hf_K1, hv_f⟩, rfl⟩
              obtain ⟨fl, hfl_B, rfl⟩ := (hMemTrisOf B f).mp hf_K1
              have hfl_τ : fl.1.2.2 = σ := (((hFlagVertCard fl v hv_f).2.2).mp hC3).symm
              obtain ⟨_, _, he_sub, he_c2, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
              rw [hfl_τ] at he_sub
              have hu_int : fl.1.1 ∈ σ ∩ B := Finset.mem_inter.mpr ⟨he_sub hu_e, hfl_B⟩
              rw [hInterEq] at hu_int
              rcases Finset.mem_insert.mp hu_int with hu_eq0 | hu_eq1
              · rw [hu_eq0] at hu_e
                have her1 : (fl.1.2.1.erase u₀).card = 1 := by
                  rw [Finset.card_erase_of_mem hu_e, he_c2]
                obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp her1
                have hz_er : z ∈ fl.1.2.1.erase u₀ := by rw [hz_eq]; simp
                have hzu0 : z ≠ u₀ := (Finset.mem_erase.mp hz_er).1
                have hz_σ : z ∈ σ := he_sub (Finset.mem_erase.mp hz_er).2
                have he_ins : fl.1.2.1 = {u₀, z} := by
                  rw [← Finset.insert_erase hu_e, hz_eq]
                rcases hσ_all3 z hz_σ with hz0 | hz1 | hz2
                · exact False.elim (hzu0 hz0)
                · right; left
                  rw [hz1] at he_ins
                  obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₀₁ he₀₁_sub (Finset.card_pair hu01) (by simp [e₀₁])
                  have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hu_eq0 (Prod.ext he_ins hfl_τ)).trans hfl'_val.symm)
                  rw [hfl_eq, hfl'_sdiff]
                · left
                  rw [hz2] at he_ins
                  obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₀₂ he₀₂_sub (Finset.card_pair hu02) (by simp [e₀₂])
                  have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hu_eq0 (Prod.ext he_ins hfl_τ)).trans hfl'_val.symm)
                  rw [hfl_eq, hfl'_sdiff, Finset.pair_comm]
              · have hu_eq1' := Finset.mem_singleton.mp hu_eq1
                rw [hu_eq1'] at hu_e
                have her1 : (fl.1.2.1.erase u₁).card = 1 := by
                  rw [Finset.card_erase_of_mem hu_e, he_c2]
                obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp her1
                have hz_er : z ∈ fl.1.2.1.erase u₁ := by rw [hz_eq]; simp
                have hzu1 : z ≠ u₁ := (Finset.mem_erase.mp hz_er).1
                have hz_σ : z ∈ σ := he_sub (Finset.mem_erase.mp hz_er).2
                have he_ins : fl.1.2.1 = {u₁, z} := by
                  rw [← Finset.insert_erase hu_e, hz_eq]
                rcases hσ_all3 z hz_σ with hz0 | hz1 | hz2
                · right; right; left
                  rw [hz0] at he_ins
                  have he_ins' : fl.1.2.1 = e₀₁ := he_ins.trans (Finset.pair_comm u₁ u₀)
                  obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₁ e₀₁ he₀₁_sub (Finset.card_pair hu01) (by simp [e₀₁])
                  have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hu_eq1' (Prod.ext he_ins' hfl_τ)).trans hfl'_val.symm)
                  rw [hfl_eq, hfl'_sdiff, Finset.pair_comm]
                · exact False.elim (hzu1 hz1)
                · right; right; right
                  rw [hz2] at he_ins
                  obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₁ e₁₂ he₁₂_sub (Finset.card_pair hu12) (by simp [e₁₂])
                  have hfl_eq : fl = fl' := Subtype.ext ((Prod.ext hu_eq1' (Prod.ext he_ins hfl_τ)).trans hfl'_val.symm)
                  rw [hfl_eq, hfl'_sdiff]
            · rintro (rfl | rfl | rfl | rfl)
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₀₂ he₀₂_sub (Finset.card_pair hu02) (by simp [e₀₂])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₀_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩,
                  hfl'_sdiff.trans (Finset.pair_comm _ _)⟩
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₀ e₀₁ he₀₁_sub (Finset.card_pair hu01) (by simp [e₀₁])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₀_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩, hfl'_sdiff⟩
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₁ e₀₁ he₀₁_sub (Finset.card_pair hu01) (by simp [e₀₁])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₁_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩,
                  hfl'_sdiff.trans (Finset.pair_comm _ _)⟩
              · obtain ⟨fl', hfl'_val, hfl'_sdiff⟩ := hFlagCutV u₁ e₁₂ he₁₂_sub (Finset.card_pair hu12) (by simp [e₁₂])
                have hfl'_B : fl'.1.1 ∈ B := by rw [congrArg Prod.fst hfl'_val]; exact hu₁_B
                have hv_fl' : v ∈ fc1kFlagTri m fl' := (hFlagVertSimp fl' v).mpr
                  (Or.inr (Or.inr (by rw [congrArg (fun p => p.2.2) hfl'_val])))
                exact ⟨fc1kFlagTri m fl', ⟨(hMemTrisOf B _).mpr ⟨fl', hfl'_B, rfl⟩, hv_fl'⟩, hfl'_sdiff⟩
    have hTwoReg : ∀ v ∈ V_Γ, (Γ.filter (fun E => v ∈ E)).card = 2 := by
      intro v hv_V
      obtain ⟨_, E, hE, hvE⟩ := Finset.mem_filter.mp hv_V
      obtain ⟨hE_edge, _⟩ := Finset.mem_filter.mp hE
      obtain ⟨_, _, f, hf, hE_sub⟩ := Finset.mem_filter.mp hE_edge
      have hv_K1 : v ∈ surf2Verts N_D K₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hE_sub hvE⟩
      rw [hLkBdryCardEq v hv_K1]
      exact ((hVertLinks v hv_K1).2.1 ⟨E, hE, hvE⟩).1
    exact ⟨hDualIff, hEdgeMultK1, hVertLinks, hTwoReg⟩
  have hCutHom :
      ∀ (m : ℕ) (B : Finset (GridVert m)),
        2 ≤ m →
        IsCombDisk2 (fc1kND m) (fc1kTrisOf m Finset.univ) →
        (∀ E : Finset (Fin (fc1kND m)),
          E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) →
        Surf2DiskF2BoundingAndLinkConst (fc1kND m) (fc1kTrisOf m Finset.univ) →
        B.Nonempty →
        (∀ u ∈ B, ¬ isGridBdryVert m u) →
        (∀ u ∈ B, ∀ v ∈ B, Relation.ReflTransGen (fc1kAdjIn m B) u v) →
        (∀ u ∈ Finset.univ \ B, ∀ v ∈ Finset.univ \ B,
          Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ B)) u v) →
        (∀ E : Finset (Fin (fc1kND m)),
          E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m B) ↔ IsFC1KDualBdryEdge m B E) →
        (∀ v ∈ (Finset.univ : Finset (Fin (fc1kND m))).filter
            (fun v => ∃ E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m B), v ∈ E),
          ((surf2BdryEdges (fc1kND m) (fc1kTrisOf m B)).filter (fun E => v ∈ E)).card = 2) →
        let N_D := fc1kND m
        let K₁ := fc1kTrisOf m B
        let K₂ := fc1kTrisOf m (Finset.univ \ B)
        let Γ := surf2BdryEdges N_D K₁
        (Finset.univ \ B).Nonempty ∧
        Γ.Nonempty ∧
        (∀ u : Fin N_D, (∃ E ∈ Γ, u ∈ E) →
          ∀ v : Fin N_D, (∃ E ∈ Γ, v ∈ E) →
            Relation.ReflTransGen (fun a b => ∃ E ∈ Γ, a ∈ E ∧ b ∈ E) u v) ∧
        (((surf2Verts N_D K₁).card : ℤ) - ((surf2Edges N_D K₁).card : ℤ) + (K₁.length : ℤ)) +
          (((surf2Verts N_D K₂).card : ℤ) - ((surf2Edges N_D K₂).card : ℤ) + (K₂.length : ℤ)) = 1 ∧
        (∀ c₁ : Finset (Fin N_D) → ZMod 2,
          (∀ E ∈ surf2Edges N_D K₁,
            (∑ f ∈ K₁.toFinset, if E ⊆ f then c₁ f else 0) = 0) →
          ∀ f ∈ K₁, c₁ f = 0) ∧
        (∀ c₂ : Finset (Fin N_D) → ZMod 2,
          (∀ E ∈ surf2Edges N_D K₂,
            (∑ f ∈ K₂.toFinset, if E ⊆ f then c₂ f else 0) = 0) →
          ∀ f ∈ K₂, c₂ f = 0) ∧
        (∀ v ∈ surf2Verts N_D K₂,
          (∑ E ∈ surf2Edges N_D K₂,
            if v ∈ E then (if E ∈ Γ then (1 : ZMod 2) else 0) else 0) = 0) ∧
        ¬ (∃ b₂ : Finset (Fin N_D) → ZMod 2,
          ∀ E ∈ surf2Edges N_D K₂,
            (if E ∈ Γ then (1 : ZMod 2) else 0) =
              ∑ f ∈ K₂.toFinset, if E ⊆ f then b₂ f else 0) := by
    intro m B hm hDiskAll hPerimIff hBound hB_ne hB_int hB_conn hBc_conn hDualIff hTwoReg
    dsimp only
    let N_D := fc1kND m
    let K_all := fc1kTrisOf m Finset.univ
    let K₁ := fc1kTrisOf m B
    let K₂ := fc1kTrisOf m (Finset.univ \ B)
    let Γ := surf2BdryEdges N_D K₁
    let V_all := surf2Verts N_D K_all
    let V₁ := surf2Verts N_D K₁
    let V₂ := surf2Verts N_D K₂
    let E_all := surf2Edges N_D K_all
    let E₁ := surf2Edges N_D K₁
    let E₂ := surf2Edges N_D K₂
    let V_Γ := (Finset.univ : Finset (Fin N_D)).filter (fun v => ∃ E ∈ Γ, v ∈ E)
    have hZ2_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    have hKuhnCard3 : ∀ t : FC1KKuhnTriIdx m, (fc1kKuhnTri m t).card = 3 := by
      intro t; unfold fc1kKuhnTri; dsimp only
      by_cases hb : t.2.val = 0
      · rw [if_pos hb]; refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega
      · rw [if_neg hb]; refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
        · intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp at this; omega
    have hSimpMem : ∀ (σ : Finset (GridVert m)) (t : FC1KKuhnTriIdx m),
        σ.Nonempty → σ ⊆ fc1kKuhnTri m t → σ ∈ fc1kSimplices m := by
      intro σ t hne hsub
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_erase.mpr ⟨Finset.Nonempty.ne_empty hne, Finset.mem_powerset.mpr hsub⟩⟩
    have hSimpOfMem : ∀ v : Fin N_D, fc1kSimpOf m v ∈ fc1kSimplices m :=
      fun v => ((fc1kEquiv m).symm v).2
    have hSimpOfInj : Function.Injective (fc1kSimpOf m) :=
      fun _ _ h => (fc1kEquiv m).symm.injective (Subtype.ext h)
    have hSimpOfEquiv : ∀ (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m),
        fc1kSimpOf m (fc1kEquiv m ⟨σ, hσ⟩) = σ := by
      intro σ hσ; unfold fc1kSimpOf; rw [(fc1kEquiv m).symm_apply_apply]
    have hSimpBounds : ∀ σ ∈ fc1kSimplices m,
        (∃ t : FC1KKuhnTriIdx m, σ ⊆ fc1kKuhnTri m t) ∧ 1 ≤ σ.card ∧ σ.card ≤ 3 := by
      intro σ hσ
      rcases Finset.mem_biUnion.mp hσ with ⟨t, _, hmem⟩
      rcases Finset.mem_erase.mp hmem with ⟨hne, hpow⟩
      have hsub : σ ⊆ fc1kKuhnTri m t := Finset.mem_powerset.mp hpow
      exact ⟨⟨t, hsub⟩, Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        (Finset.card_le_card hsub).trans (le_of_eq (hKuhnCard3 t))⟩
    have hMemAllFlags : ∀ z : GridVert m × Finset (GridVert m) × Finset (GridVert m),
        z ∈ fc1kAllFlags m ↔
          ∃ t : FC1KKuhnTriIdx m,
            z.2.2 = fc1kKuhnTri m t ∧ z.2.1 ⊆ z.2.2 ∧ z.2.1.card = 2 ∧ z.1 ∈ z.2.1 := by
      rintro ⟨u, e, τ⟩
      simp only [fc1kAllFlags, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨t, e', ⟨hs, hc⟩, u', hu, rfl, rfl, hτ⟩
        exact ⟨t, hτ.symm, hτ ▸ hs, hc, hu⟩
      · rintro ⟨t, rfl, hs, hc, hu⟩
        exact ⟨t, e, ⟨hs, hc⟩, u, hu, rfl, rfl, rfl⟩
    have hFlagVertSimp : ∀ (fl : {z // z ∈ fc1kAllFlags m}) (w : Fin N_D),
        w ∈ fc1kFlagTri m fl ↔
          fc1kSimpOf m w = {fl.1.1} ∨ fc1kSimpOf m w = fl.1.2.1 ∨ fc1kSimpOf m w = fl.1.2.2 := by
      intro fl w
      obtain ⟨t, hτ, he_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      have h1 : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        hSimpMem _ t (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (hτ ▸ he_sub hu_e))
      have h2 : fl.1.2.1 ∈ fc1kSimplices m := hSimpMem _ t ⟨fl.1.1, hu_e⟩ (hτ ▸ he_sub)
      have h3 : fl.1.2.2 ∈ fc1kSimplices m := hSimpMem _ t ⟨fl.1.1, he_sub hu_e⟩ (hτ ▸ Finset.Subset.rfl)
      change w ∈ ({fc1kEquiv m ⟨{fl.1.1}, h1⟩, fc1kEquiv m ⟨fl.1.2.1, h2⟩,
        fc1kEquiv m ⟨fl.1.2.2, h3⟩} : Finset (Fin N_D)) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · left; exact hSimpOfEquiv _ _
        · right; left; exact hSimpOfEquiv _ _
        · right; right; exact hSimpOfEquiv _ _
      · rintro (hw1 | hw2 | hw3)
        · left; exact hSimpOfInj (hw1.trans (hSimpOfEquiv _ _).symm)
        · right; left; exact hSimpOfInj (hw2.trans (hSimpOfEquiv _ _).symm)
        · right; right; exact hSimpOfInj (hw3.trans (hSimpOfEquiv _ _).symm)
    have hFlagVertCard : ∀ (fl : {z // z ∈ fc1kAllFlags m}) (w : Fin N_D),
        w ∈ fc1kFlagTri m fl →
          ((fc1kSimpOf m w).card = 1 ↔ fc1kSimpOf m w = {fl.1.1}) ∧
          ((fc1kSimpOf m w).card = 2 ↔ fc1kSimpOf m w = fl.1.2.1) ∧
          ((fc1kSimpOf m w).card = 3 ↔ fc1kSimpOf m w = fl.1.2.2) := by
      intro fl w hw
      obtain ⟨t, hτ, _, he_card, _⟩ := (hMemAllFlags fl.1).mp fl.2
      have hτ_card : fl.1.2.2.card = 3 := hτ ▸ hKuhnCard3 t
      rcases (hFlagVertSimp fl w).mp hw with hw1 | hw2 | hw3
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw1] <;> simp <;> intro h <;>
          have hc := congrArg Finset.card h <;> simp [he_card, hτ_card] at hc
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw2]
        · simp [he_card]; intro h; have hc := congrArg Finset.card h; simp [he_card] at hc
        · simp [he_card]
        · simp [he_card]; intro h; have hc := congrArg Finset.card h; omega
      · refine ⟨?_, ?_, ?_⟩ <;> rw [hw3]
        · simp [hτ_card]; intro h; have hc := congrArg Finset.card h; simp [hτ_card] at hc
        · simp [hτ_card]; intro h; have hc := congrArg Finset.card h; omega
        · simp [hτ_card]
    have hFlagTriInj : Function.Injective (fc1kFlagTri m) := by
      intro fl₁ fl₂ hEq
      obtain ⟨t₁, hτ₁, he₁_sub, he₁_card, hu₁_e⟩ := (hMemAllFlags fl₁.1).mp fl₁.2
      have h1 : ({fl₁.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        hSimpMem _ t₁ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (hτ₁ ▸ he₁_sub hu₁_e))
      have h2 : fl₁.1.2.1 ∈ fc1kSimplices m := hSimpMem _ t₁ ⟨fl₁.1.1, hu₁_e⟩ (hτ₁ ▸ he₁_sub)
      have h3 : fl₁.1.2.2 ∈ fc1kSimplices m := hSimpMem _ t₁ ⟨fl₁.1.1, he₁_sub hu₁_e⟩ (hτ₁ ▸ Finset.Subset.rfl)
      let v₁ := fc1kEquiv m ⟨{fl₁.1.1}, h1⟩
      let v₂ := fc1kEquiv m ⟨fl₁.1.2.1, h2⟩
      let v₃ := fc1kEquiv m ⟨fl₁.1.2.2, h3⟩
      have hv₁_in2 : v₁ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₁).mpr (Or.inl (hSimpOfEquiv _ _))
      have hv₂_in2 : v₂ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₂).mpr (Or.inr (Or.inl (hSimpOfEquiv _ _)))
      have hv₃_in2 : v₃ ∈ fc1kFlagTri m fl₂ := hEq ▸ (hFlagVertSimp fl₁ v₃).mpr (Or.inr (Or.inr (hSimpOfEquiv _ _)))
      have eq1 : {fl₁.1.1} = ({fl₂.1.1} : Finset (GridVert m)) :=
        (hSimpOfEquiv _ h1).symm.trans (((hFlagVertCard fl₂ v₁ hv₁_in2).1).mp (by rw [hSimpOfEquiv]; simp))
      have eq2 : fl₁.1.2.1 = fl₂.1.2.1 :=
        (hSimpOfEquiv _ h2).symm.trans (((hFlagVertCard fl₂ v₂ hv₂_in2).2.1).mp (by rw [hSimpOfEquiv]; exact he₁_card))
      have eq3 : fl₁.1.2.2 = fl₂.1.2.2 :=
        (hSimpOfEquiv _ h3).symm.trans (((hFlagVertCard fl₂ v₃ hv₃_in2).2.2).mp (by rw [hSimpOfEquiv, hτ₁]; exact hKuhnCard3 t₁))
      exact Subtype.ext (Prod.ext (Finset.singleton_injective eq1) (Prod.ext eq2 eq3))
    have hTrisNodup : ∀ A : Finset (GridVert m), (fc1kTrisOf m A).Nodup :=
      fun A => List.Nodup.map hFlagTriInj (Finset.nodup_toList _)
    have hMemTrisOf : ∀ (A : Finset (GridVert m)) (f : Finset (Fin N_D)),
        f ∈ fc1kTrisOf m A ↔ ∃ fl : {z // z ∈ fc1kAllFlags m}, fl.1.1 ∈ A ∧ fc1kFlagTri m fl = f := by
      intro A f; simp [fc1kTrisOf, Finset.mem_toList, Finset.mem_filter]
    have hGridVertHasFlag : ∀ u : GridVert m,
        ∃ fl : {z // z ∈ fc1kAllFlags m}, fl.1.1 = u := by
      intro u
      let cx : Fin (2 * m) := ⟨min u.1.val (2 * m - 1), by omega⟩
      let cy : Fin (2 * m) := ⟨min u.2.val (2 * m - 1), by omega⟩
      have hex_t : ∃ t : FC1KKuhnTriIdx m, u ∈ fc1kKuhnTri m t := by
        have hux := u.1.isLt; have huy := u.2.isLt
        by_cases hx : u.1.val < 2 * m
        · have hcx : cx.val = u.1.val := Nat.min_eq_left (by omega)
          by_cases hy : u.2.val < 2 * m
          · have hcy : cy.val = u.2.val := Nat.min_eq_left (by omega)
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)))
          · have hcy : cy.val + 1 = u.2.val := by simp [cy]; omega
            refine ⟨((cx, cy), ⟨1, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_neg (by decide)]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inl (Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)))))
        · have hcx : cx.val + 1 = u.1.val := by simp [cx]; omega
          by_cases hy : u.2.val < 2 * m
          · have hcy : cy.val = u.2.val := Nat.min_eq_left (by omega)
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inl (Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm)))))
          · have hcy : cy.val + 1 = u.2.val := by simp [cy]; omega
            refine ⟨((cx, cy), ⟨0, by decide⟩), ?_⟩
            unfold fc1kKuhnTri; dsimp only; rw [if_pos rfl]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Prod.ext (Fin.ext hcx.symm) (Fin.ext hcy.symm))))))
      obtain ⟨t, hu_t⟩ := hex_t
      have her_pos : 0 < ((fc1kKuhnTri m t).erase u).card := by
        rw [Finset.card_erase_of_mem hu_t, hKuhnCard3 t]; decide
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp her_pos
      have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
      have hw_t : w ∈ fc1kKuhnTri m t := (Finset.mem_erase.mp hw_er).2
      have hfl_mem : (u, ({u, w} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemAllFlags _).mpr ⟨t, rfl, fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu_t
          · rw [Finset.mem_singleton.mp hz']; exact hw_t,
          Finset.card_pair hwu.symm, by simp⟩
      exact ⟨⟨(u, {u, w}, fc1kKuhnTri m t), hfl_mem⟩, rfl⟩
    have hSingletonSimp : ∀ u : GridVert m, ({u} : Finset (GridVert m)) ∈ fc1kSimplices m := by
      intro u; obtain ⟨fl, hfl_u⟩ := hGridVertHasFlag u
      obtain ⟨t, hτ, he_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      exact hSimpMem {u} t (Finset.singleton_nonempty u)
        (Finset.singleton_subset_iff.mpr (hfl_u ▸ hτ ▸ he_sub hu_e))
    have hF_disj : Disjoint K₁.toFinset K₂.toFinset := by
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨fl₁, hB₁, rfl⟩ := (hMemTrisOf B f).mp (List.mem_toFinset.mp hf₁)
      obtain ⟨fl₂, hB₂, hEq⟩ := (hMemTrisOf (Finset.univ \ B) _).mp (List.mem_toFinset.mp hf₂)
      have hfl_eq := hFlagTriInj hEq
      subst hfl_eq
      exact (Finset.mem_sdiff.mp hB₂).2 hB₁
    have hF_iff : ∀ f : Finset (Fin N_D), f ∈ K_all ↔ f ∈ K₁ ∨ f ∈ K₂ := by
      intro f
      simp only [K_all, K₁, K₂, hMemTrisOf, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨fl, rfl⟩
        by_cases h : fl.1.1 ∈ B
        · exact Or.inl ⟨fl, h, rfl⟩
        · exact Or.inr ⟨fl, h, rfl⟩
      · rintro (⟨fl, _, rfl⟩ | ⟨fl, _, rfl⟩) <;> exact ⟨fl, rfl⟩
    have hF_union : K₁.toFinset ∪ K₂.toFinset = K_all.toFinset := by
      ext f; simp only [Finset.mem_union, List.mem_toFinset]; exact (hF_iff f).symm
    have hLenAdd : K₁.length + K₂.length = K_all.length := by
      rw [← List.toFinset_card_of_nodup (hTrisNodup B),
        ← List.toFinset_card_of_nodup (hTrisNodup (Finset.univ \ B)),
        ← List.toFinset_card_of_nodup (hTrisNodup Finset.univ),
        ← hF_union, Finset.card_union_of_disjoint hF_disj]
    have hV_union : V₁ ∪ V₂ = V_all := by
      ext v; simp only [V₁, V₂, V_all, surf2Verts, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨f, hf, hvf⟩ | ⟨f, hf, hvf⟩)
        · exact ⟨f, (hF_iff f).mpr (Or.inl hf), hvf⟩
        · exact ⟨f, (hF_iff f).mpr (Or.inr hf), hvf⟩
      · rintro ⟨f, hf, hvf⟩
        rcases (hF_iff f).mp hf with hf₁ | hf₂
        · exact Or.inl ⟨f, hf₁, hvf⟩
        · exact Or.inr ⟨f, hf₂, hvf⟩
    have hE_union : E₁ ∪ E₂ = E_all := by
      ext E; simp only [E₁, E₂, E_all, surf2Edges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hc, f, hf, hs⟩ | ⟨hc, f, hf, hs⟩)
        · exact ⟨hc, f, (hF_iff f).mpr (Or.inl hf), hs⟩
        · exact ⟨hc, f, (hF_iff f).mpr (Or.inr hf), hs⟩
      · rintro ⟨hc, f, hf, hs⟩
        rcases (hF_iff f).mp hf with hf₁ | hf₂
        · exact Or.inl ⟨hc, f, hf₁, hs⟩
        · exact Or.inr ⟨hc, f, hf₂, hs⟩
    have hFilterLenEqCard : ∀ (tris : List (Finset (Fin N_D))) (htris : tris.Nodup)
        (E : Finset (Fin N_D)),
        (tris.filter (fun f => decide (E ⊆ f))).length =
          (tris.toFinset.filter (fun f => E ⊆ f)).card := by
      intro tris htris E
      rw [← List.toFinset_card_of_nodup (htris.filter _)]
      congr 1; ext f; simp
    have hCutPair : ∀ E ∈ E₁ ∩ E₂,
        E ∈ Γ ∧ ∃ f₁ ∈ K₁, ∃ f₂ ∈ K₂,
          f₁ ≠ f₂ ∧ K_all.toFinset.filter (fun f => E ⊆ f) = {f₁, f₂} := by
      intro E hE12
      obtain ⟨hE1, hE2⟩ := Finset.mem_inter.mp hE12
      obtain ⟨_, _, f₁, hf₁, hsub₁⟩ := Finset.mem_filter.mp hE1
      obtain ⟨_, _, f₂, hf₂, hsub₂⟩ := Finset.mem_filter.mp hE2
      have hf12_ne : f₁ ≠ f₂ := fun h =>
        Finset.disjoint_left.mp hF_disj (List.mem_toFinset.mpr hf₁) (h ▸ List.mem_toFinset.mpr hf₂)
      have hE_all : E ∈ E_all := hE_union ▸ Finset.mem_union_left _ hE1
      have hCardLe2 : (K_all.toFinset.filter (fun f => E ⊆ f)).card ≤ 2 := by
        rw [← hFilterLenEqCard K_all (hTrisNodup Finset.univ) E]
        have h12 : (K_all.filter (fun f => decide (E ⊆ f))).length = 1 ∨
            (K_all.filter (fun f => decide (E ⊆ f))).length = 2 := hDiskAll.2.2.2.1 E hE_all
        rcases h12 with h1 | h2 <;> omega
      have hPairSub : ({f₁, f₂} : Finset (Finset (Fin N_D))) ⊆
          K_all.toFinset.filter (fun f => E ⊆ f) := by
        intro f hf; rcases Finset.mem_insert.mp hf with hEq | hf'
        · rw [hEq]
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hF_iff f₁).mpr (Or.inl hf₁)), hsub₁⟩
        · rw [Finset.mem_singleton.mp hf']
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hF_iff f₂).mpr (Or.inr hf₂)), hsub₂⟩
      have hFiltAllEq : K_all.toFinset.filter (fun f => E ⊆ f) = {f₁, f₂} :=
        (Finset.eq_of_subset_of_card_le hPairSub (hCardLe2.trans_eq (Finset.card_pair hf12_ne).symm)).symm
      have hFilt1Eq : K₁.toFinset.filter (fun f => E ⊆ f) = {f₁} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hfK1, hsub⟩
          have hfAll : f ∈ K_all.toFinset.filter (fun f => E ⊆ f) :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hF_iff f).mpr (Or.inl (List.mem_toFinset.mp hfK1))), hsub⟩
          rw [hFiltAllEq] at hfAll
          rcases Finset.mem_insert.mp hfAll with rfl | hf_eq2
          · rfl
          · exfalso
            exact Finset.disjoint_left.mp hF_disj hfK1 ((Finset.mem_singleton.mp hf_eq2) ▸ List.mem_toFinset.mpr hf₂)
        · rintro rfl; exact ⟨List.mem_toFinset.mpr hf₁, hsub₁⟩
      have hE_G : E ∈ Γ := by
        refine Finset.mem_filter.mpr ⟨hE1, ?_⟩
        rw [hFilterLenEqCard K₁ (hTrisNodup B) E, hFilt1Eq]; simp
      exact ⟨hE_G, f₁, hf₁, f₂, hf₂, hf12_ne, hFiltAllEq⟩
    have hE_inter : E₁ ∩ E₂ = Γ := by
      ext E; simp only [Finset.mem_inter]
      constructor
      · intro ⟨hE1, hE2⟩
        exact (hCutPair E (Finset.mem_inter.mpr ⟨hE1, hE2⟩)).1
      · intro hEG
        have hE1 : E ∈ E₁ := (Finset.mem_filter.mp hEG).1
        have hE_card2 : E.card = 2 := (Finset.mem_filter.mp hE1).2.1
        obtain ⟨v_e, v_t, x, y, t, hx, hy, hve, hvt, hsub_xy, hE_eq⟩ := (hDualIff E).mp hEG
        have hxy : x ≠ y := fun h => hy (h ▸ hx)
        have hz₂ : (y, ({x, y} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemAllFlags _).mpr ⟨t, rfl, hsub_xy, Finset.card_pair hxy, by simp⟩
        let fl₂ : {z // z ∈ fc1kAllFlags m} := ⟨_, hz₂⟩
        have hf₂ : fc1kFlagTri m fl₂ ∈ K₂ :=
          (hMemTrisOf (Finset.univ \ B) _).mpr ⟨fl₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, rfl⟩
        have hsub₂ : E ⊆ fc1kFlagTri m fl₂ := by
          intro w hw
          rw [hE_eq] at hw
          rcases Finset.mem_insert.mp hw with hw_eq | hw'
          · rw [hw_eq]; exact (hFlagVertSimp fl₂ v_e).mpr (Or.inr (Or.inl hve))
          · rw [Finset.mem_singleton.mp hw']; exact (hFlagVertSimp fl₂ v_t).mpr (Or.inr (Or.inr hvt))
        exact ⟨hE1, Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE_card2, _, hf₂, hsub₂⟩⟩
    have hVertContainsFlag0 : ∀ (fl : {z // z ∈ fc1kAllFlags m}) (w : Fin N_D),
        w ∈ fc1kFlagTri m fl → fl.1.1 ∈ fc1kSimpOf m w := by
      intro fl w hw
      obtain ⟨_, _, he_sub, _, hu_e⟩ := (hMemAllFlags fl.1).mp fl.2
      rcases (hFlagVertSimp fl w).mp hw with hw1 | hw2 | hw3
      · rw [hw1]; exact Finset.mem_singleton_self _
      · rw [hw2]; exact hu_e
      · rw [hw3]; exact he_sub hu_e
    have hV_inter : V₁ ∩ V₂ = V_Γ := by
      ext v; simp only [Finset.mem_inter, V_Γ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hv1, hv2⟩
        obtain ⟨_, ⟨f₁, hf₁, hv_f1⟩⟩ := Finset.mem_filter.mp hv1
        obtain ⟨_, ⟨f₂, hf₂, hv_f2⟩⟩ := Finset.mem_filter.mp hv2
        obtain ⟨fl₁, hx_B, rfl⟩ := (hMemTrisOf B f₁).mp hf₁
        obtain ⟨fl₂, hy_Bc, rfl⟩ := (hMemTrisOf (Finset.univ \ B) f₂).mp hf₂
        have hy_notB : fl₂.1.1 ∉ B := (Finset.mem_sdiff.mp hy_Bc).2
        have hx_v : fl₁.1.1 ∈ fc1kSimpOf m v := hVertContainsFlag0 fl₁ v hv_f1
        have hy_v : fl₂.1.1 ∈ fc1kSimpOf m v := hVertContainsFlag0 fl₂ v hv_f2
        have hxy : fl₁.1.1 ≠ fl₂.1.1 := fun h => hy_notB (h ▸ hx_B)
        have hxy_sub : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)) ⊆ fc1kSimpOf m v := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzx | hz'
          · rw [hzx]; exact hx_v
          · rw [Finset.mem_singleton.mp hz']; exact hy_v
        obtain ⟨⟨t, hσ_sub⟩, _, hσ_le3⟩ := hSimpBounds (fc1kSimpOf m v) (hSimpOfMem v)
        have hσ_ge2 : 2 ≤ (fc1kSimpOf m v).card := by
          have hcp : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)).card = 2 := Finset.card_pair hxy
          linarith [Finset.card_le_card hxy_sub]
        let v_e := fc1kEquiv m ⟨{fl₁.1.1, fl₂.1.1},
          hSimpMem _ t ⟨fl₁.1.1, by simp⟩ (hxy_sub.trans hσ_sub)⟩
        let v_t := fc1kEquiv m ⟨fc1kKuhnTri m t,
          hSimpMem _ t ⟨fl₁.1.1, hσ_sub hx_v⟩ Finset.Subset.rfl⟩
        have hEG : ({v_e, v_t} : Finset (Fin N_D)) ∈ Γ :=
          (hDualIff _).mpr ⟨v_e, v_t, fl₁.1.1, fl₂.1.1, t, hx_B, hy_notB,
            hSimpOfEquiv _ _, hSimpOfEquiv _ _, hxy_sub.trans hσ_sub, rfl⟩
        have h23 : (fc1kSimpOf m v).card = 2 ∨ (fc1kSimpOf m v).card = 3 := by omega
        rcases h23 with hc2 | hc3
        · have hEqSimp : {fl₁.1.1, fl₂.1.1} = fc1kSimpOf m v :=
            Finset.eq_of_subset_of_card_le hxy_sub (by rw [hc2, Finset.card_pair hxy])
          have hv_eq : v = v_e := hSimpOfInj (hEqSimp.symm.trans (hSimpOfEquiv _ _).symm)
          exact ⟨{v_e, v_t}, hEG, by rw [hv_eq]; simp⟩
        · have hEqSimp : fc1kSimpOf m v = fc1kKuhnTri m t :=
            Finset.eq_of_subset_of_card_le hσ_sub (by rw [hc3, hKuhnCard3 t])
          have hv_eq : v = v_t := hSimpOfInj (hEqSimp.trans (hSimpOfEquiv _ _).symm)
          exact ⟨{v_e, v_t}, hEG, by rw [hv_eq]; simp⟩
      · rintro ⟨E, hEG, hvE⟩
        have hE12 : E ∈ E₁ ∩ E₂ := hE_inter.symm ▸ hEG
        obtain ⟨hE1, hE2⟩ := Finset.mem_inter.mp hE12
        obtain ⟨_, _, f₁, hf₁, hsub₁⟩ := Finset.mem_filter.mp hE1
        obtain ⟨_, _, f₂, hf₂, hsub₂⟩ := Finset.mem_filter.mp hE2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₁, hf₁, hsub₁ hvE⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₂, hf₂, hsub₂ hvE⟩⟩
    have hVG_eq_G : V_Γ.card = Γ.card := by
      have hDbl1 : (∑ v ∈ V_Γ, ∑ E ∈ Γ, if v ∈ E then (1 : ℕ) else 0) = V_Γ.card * 2 := by
        have hrow : ∀ v ∈ V_Γ, (∑ E ∈ Γ, if v ∈ E then (1 : ℕ) else 0) = 2 := by
          intro v hv
          rw [Finset.sum_boole, Nat.cast_id]
          exact hTwoReg v hv
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
      have hDbl2 : (∑ v ∈ V_Γ, ∑ E ∈ Γ, if v ∈ E then (1 : ℕ) else 0) = Γ.card * 2 := by
        rw [Finset.sum_comm]
        have hcol : ∀ E ∈ Γ, (∑ v ∈ V_Γ, if v ∈ E then (1 : ℕ) else 0) = 2 := by
          intro E hEG
          rw [Finset.sum_boole, Nat.cast_id]
          have hFiltEq : V_Γ.filter (fun v => v ∈ E) = E := by
            ext v; simp only [Finset.mem_filter, V_Γ, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun hvE => ⟨⟨E, hEG, hvE⟩, hvE⟩⟩
          rw [hFiltEq]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hEG).1).2.1
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, smul_eq_mul]
      omega
    have hChiSum : (((surf2Verts N_D K₁).card : ℤ) - ((surf2Edges N_D K₁).card : ℤ) + (K₁.length : ℤ)) +
        (((surf2Verts N_D K₂).card : ℤ) - ((surf2Edges N_D K₂).card : ℤ) + (K₂.length : ℤ)) = 1 := by
      have hV_mv : V₁.card + V₂.card = V_all.card + Γ.card := by
        rw [← hV_union, ← hVG_eq_G, ← hV_inter]
        exact (Finset.card_union_add_card_inter V₁ V₂).symm
      have hE_mv : E₁.card + E₂.card = E_all.card + Γ.card := by
        rw [← hE_union, ← hE_inter]
        exact (Finset.card_union_add_card_inter E₁ E₂).symm
      have hChiAll : (V_all.card : ℤ) - (E_all.card : ℤ) + (K_all.length : ℤ) = 1 :=
        hDiskAll.2.2.2.2.2.2.2.2
      change ((V₁.card : ℤ) - (E₁.card : ℤ) + (K₁.length : ℤ)) +
        ((V₂.card : ℤ) - (E₂.card : ℤ) + (K₂.length : ℤ)) = 1
      omega
    have hPerimVertBdry : ∀ (e : Finset (GridVert m)) (u : GridVert m),
        IsFC1KPerimEdge0 m e → u ∈ e → isGridBdryVert m u := by
      intro e u he hu
      unfold isGridBdryVert
      rcases he with ⟨ix, he1 | he2⟩ | ⟨iy, he3 | he4⟩
      · rw [he1] at hu
        rcases Finset.mem_insert.mp hu with hu' | hu'
        · rw [hu']; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [Finset.mem_singleton.mp hu']; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [he2] at hu
        rcases Finset.mem_insert.mp hu with hu' | hu'
        · rw [hu']; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Finset.mem_singleton.mp hu']; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [he3] at hu
        rcases Finset.mem_insert.mp hu with hu' | hu'
        · rw [hu']; exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hu']; exact Or.inl rfl
      · rw [he4] at hu
        rcases Finset.mem_insert.mp hu with hu' | hu'
        · rw [hu']; exact Or.inr (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hu']; exact Or.inr (Or.inl rfl)
    obtain ⟨E_perim, hE_perim_bdry⟩ := hDiskAll.2.2.2.2.2.2.1
    have hE_perim_all : E_perim ∈ E_all := (Finset.mem_filter.mp hE_perim_bdry).1
    have hPerimDisjE1 : E_perim ∉ E₁ ∧ (Finset.univ \ B).Nonempty := by
      obtain ⟨v_u, v_e, u, e, he_p, hu_e, hvu, _, hE_eq⟩ := (hPerimIff E_perim).mp hE_perim_bdry
      have hu_bdry : isGridBdryVert m u := hPerimVertBdry e u he_p hu_e
      have hu_notB : u ∉ B := fun huB => hB_int u huB hu_bdry
      refine ⟨?_, ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notB⟩⟩⟩
      intro hE1
      obtain ⟨_, _, f₁, hf₁, hsub₁⟩ := Finset.mem_filter.mp hE1
      obtain ⟨fl₁, hfl₁_B, rfl⟩ := (hMemTrisOf B f₁).mp hf₁
      have hv_in : v_u ∈ fc1kFlagTri m fl₁ := hsub₁ (by rw [hE_eq]; simp)
      have hfl_u : fl₁.1.1 ∈ fc1kSimpOf m v_u := hVertContainsFlag0 fl₁ v_u hv_in
      rw [hvu] at hfl_u
      exact hu_notB ((Finset.mem_singleton.mp hfl_u) ▸ hfl₁_B)
    have hE_perim_notE1 : E_perim ∉ E₁ := hPerimDisjE1.1
    have hBc_ne : (Finset.univ \ B).Nonempty := hPerimDisjE1.2
    have hE_perim_notG : E_perim ∉ Γ := fun h => hE_perim_notE1 (Finset.mem_filter.mp h).1
    have hPerimUniqueTri : ∃ f_perim ∈ K₂,
        K_all.toFinset.filter (fun f => E_perim ⊆ f) = {f_perim} := by
      have hCard1 : (K_all.toFinset.filter (fun f => E_perim ⊆ f)).card = 1 := by
        rw [← hFilterLenEqCard K_all (hTrisNodup Finset.univ) E_perim]
        exact (Finset.mem_filter.mp hE_perim_bdry).2
      obtain ⟨f_p, hf_p_eq⟩ := Finset.card_eq_one.mp hCard1
      have hf_p_mem : f_p ∈ K_all.toFinset.filter (fun f => E_perim ⊆ f) := by rw [hf_p_eq]; simp
      obtain ⟨hf_p_all, hsub_p⟩ := Finset.mem_filter.mp hf_p_mem
      rcases (hF_iff f_p).mp (List.mem_toFinset.mp hf_p_all) with hf_p1 | hf_p2
      · exfalso
        have hcard2 : E_perim.card = 2 := (Finset.mem_filter.mp hE_perim_all).2.1
        exact hE_perim_notE1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f_p, hf_p1, hsub_p⟩)
      · exact ⟨f_p, hf_p2, hf_p_eq⟩
    obtain ⟨f_perim, hf_perim_K2, hFiltPerimEq⟩ := hPerimUniqueTri
    have hG_ne : Γ.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr ?_
      intro hG_empty
      have hV12_empty : V₁ ∩ V₂ = ∅ := by
        rw [hV_inter]
        ext v; simp [V_Γ, hG_empty]
      obtain ⟨x₀, hx₀_B⟩ := hB_ne
      obtain ⟨fl₀, hfl₀_x⟩ := hGridVertHasFlag x₀
      have hf₀_K1 : fc1kFlagTri m fl₀ ∈ K₁ :=
        (hMemTrisOf B _).mpr ⟨fl₀, hfl₀_x ▸ hx₀_B, rfl⟩
      let v_start := fc1kEquiv m ⟨{x₀}, hSingletonSimp x₀⟩
      have hv_start_f0 : v_start ∈ fc1kFlagTri m fl₀ :=
        (hFlagVertSimp fl₀ v_start).mpr (Or.inl (by rw [hSimpOfEquiv, hfl₀_x]))
      have hv_start_V1 : v_start ∈ V₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf₀_K1, hv_start_f0⟩
      have hEp_sub : E_perim ⊆ f_perim := by
        have hm : f_perim ∈ K_all.toFinset.filter (fun f => E_perim ⊆ f) := by rw [hFiltPerimEq]; simp
        exact (Finset.mem_filter.mp hm).2
      have hEp_ne : E_perim.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hE_perim_all).2.1]; decide)
      obtain ⟨v_end, hv_end_Ep⟩ := hEp_ne
      have hv_end_V2 : v_end ∈ V₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_perim, hf_perim_K2, hEp_sub hv_end_Ep⟩
      have hv_start_all : v_start ∈ V_all := hV_union ▸ Finset.mem_union_left _ hv_start_V1
      have hv_end_all : v_end ∈ V_all := hV_union ▸ Finset.mem_union_right _ hv_end_V2
      have hWalk := hDiskAll.2.2.2.2.2.1.2 v_start hv_start_all v_end hv_end_all
      have hNotV1 : ∀ a : Fin N_D,
          Relation.ReflTransGen (fun x y => ∃ f ∈ K_all, x ∈ f ∧ y ∈ f) a v_end → a ∉ V₁ := by
        intro a hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro ha1
          have hmem : v_end ∈ (∅ : Finset (Fin N_D)) := hV12_empty ▸ Finset.mem_inter.mpr ⟨ha1, hv_end_V2⟩
          exact Finset.notMem_empty v_end hmem
        | @head a b hstep _ ih =>
          intro ha1
          obtain ⟨f, hf_all, ha_f, hb_f⟩ := hstep
          rcases (hF_iff f).mp hf_all with hf1 | hf2
          · exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ b, f, hf1, hb_f⟩)
          · have ha2 : a ∈ V₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, f, hf2, ha_f⟩
            have hmem : a ∈ (∅ : Finset (Fin N_D)) := hV12_empty ▸ Finset.mem_inter.mpr ⟨ha1, ha2⟩
            exact Finset.notMem_empty a hmem
      exact hNotV1 v_start hWalk hv_start_V1
    have hNoCard1InG : ∀ w : Fin N_D, (fc1kSimpOf m w).card = 1 → ∀ E ∈ Γ, w ∉ E := by
      intro w hcard1 E hEG hwE
      obtain ⟨v_e, v_t, x, y, t, hx, hy, hve, hvt, _, hE_eq⟩ := (hDualIff E).mp hEG
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      rw [hE_eq] at hwE
      rcases Finset.mem_insert.mp hwE with hw_ve | hw'
      · rw [hw_ve, hve, Finset.card_pair hxy] at hcard1; omega
      · rw [Finset.mem_singleton.mp hw', hvt, hKuhnCard3 t] at hcard1; omega
    have hCutConst : ∀ c : Finset (Fin N_D) → ZMod 2,
        (∀ E ∈ E_all, E ∉ Γ → E ∉ surf2BdryEdges N_D K_all →
          (∑ f ∈ K_all.toFinset, if E ⊆ f then c f else 0) = 0) →
        (∀ f₁ ∈ K₁, ∀ f₂ ∈ K₁, c f₁ = c f₂) ∧
        (∀ f₁ ∈ K₂, ∀ f₂ ∈ K₂, c f₁ = c f₂) := by
      intro c hIntZero
      have hSameBaseVert : ∀ (u : GridVert m) (fl₁ fl₂ : {z // z ∈ fc1kAllFlags m}),
          fl₁.1.1 = u → fl₂.1.1 = u → c (fc1kFlagTri m fl₁) = c (fc1kFlagTri m fl₂) := by
        intro u fl₁ fl₂ hu1 hu2
        let v_u := fc1kEquiv m ⟨{u}, hSingletonSimp u⟩
        have hvu_simp : fc1kSimpOf m v_u = {u} := hSimpOfEquiv _ _
        have hvu_card1 : (fc1kSimpOf m v_u).card = 1 := by rw [hvu_simp]; simp
        have hv_in1 : v_u ∈ fc1kFlagTri m fl₁ :=
          (hFlagVertSimp fl₁ v_u).mpr (Or.inl (by rw [hvu_simp, hu1]))
        have hv_in2 : v_u ∈ fc1kFlagTri m fl₂ :=
          (hFlagVertSimp fl₂ v_u).mpr (Or.inl (by rw [hvu_simp, hu2]))
        have hf1_all : fc1kFlagTri m fl₁ ∈ K_all :=
          (hMemTrisOf Finset.univ _).mpr ⟨fl₁, Finset.mem_univ _, rfl⟩
        have hf2_all : fc1kFlagTri m fl₂ ∈ K_all :=
          (hMemTrisOf Finset.univ _).mpr ⟨fl₂, Finset.mem_univ _, rfl⟩
        have hvu_Vall : v_u ∈ V_all :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf1_all, hv_in1⟩
        exact hBound.2 c v_u hvu_Vall
          (fun E hE_all hE_notBdry hvE =>
            hIntZero E hE_all (fun hEG => hNoCard1InG v_u hvu_card1 E hEG hvE) hE_notBdry)
          _ hf1_all _ hf2_all hv_in1 hv_in2
      have hAdjStep : ∀ (S : Finset (GridVert m)), (S = B ∨ S = Finset.univ \ B) →
          ∀ u w : GridVert m, fc1kAdjIn m S u w →
            ∀ (fl₁ fl₂ : {z // z ∈ fc1kAllFlags m}),
              fl₁.1.1 = u → fl₂.1.1 = w → c (fc1kFlagTri m fl₁) = c (fc1kFlagTri m fl₂) := by
        intro S hS u w ⟨hu_S, hw_S, huw_ne, t, hu_t, hw_t⟩ fl₁ fl₂ hu1 hw2
        have hsub_uw : ({u, w} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t := by
          intro z hz; rcases Finset.mem_insert.mp hz with hzu | hz'
          · rw [hzu]; exact hu_t
          · rw [Finset.mem_singleton.mp hz']; exact hw_t
        let fl_u : {z // z ∈ fc1kAllFlags m} :=
          ⟨(u, {u, w}, fc1kKuhnTri m t),
            (hMemAllFlags _).mpr ⟨t, rfl, hsub_uw, Finset.card_pair huw_ne, by simp⟩⟩
        let fl_w : {z // z ∈ fc1kAllFlags m} :=
          ⟨(w, {u, w}, fc1kKuhnTri m t),
            (hMemAllFlags _).mpr ⟨t, rfl, hsub_uw, Finset.card_pair huw_ne, by simp⟩⟩
        let f_u := fc1kFlagTri m fl_u
        let f_w := fc1kFlagTri m fl_w
        have hEq1 : c (fc1kFlagTri m fl₁) = c f_u := hSameBaseVert u fl₁ fl_u hu1 rfl
        have hEq2 : c f_w = c (fc1kFlagTri m fl₂) := hSameBaseVert w fl_w fl₂ rfl hw2
        let v_uw := fc1kEquiv m ⟨{u, w}, hSimpMem {u, w} t ⟨u, by simp⟩ hsub_uw⟩
        let v_t := fc1kEquiv m ⟨fc1kKuhnTri m t, hSimpMem _ t ⟨u, hu_t⟩ Finset.Subset.rfl⟩
        have hv_ne : v_uw ≠ v_t := by
          intro hEq
          have hc := congrArg (fun v => (fc1kSimpOf m v).card) hEq
          dsimp only [v_uw, v_t] at hc
          rw [hSimpOfEquiv, hSimpOfEquiv, Finset.card_pair huw_ne, hKuhnCard3 t] at hc
          omega
        let E_uw : Finset (Fin N_D) := {v_uw, v_t}
        have hE_card2 : E_uw.card = 2 := Finset.card_pair hv_ne
        have hsub_fu : E_uw ⊆ f_u := by
          intro z hz; rcases Finset.mem_insert.mp hz with h1 | h2
          · rw [h1]; exact (hFlagVertSimp fl_u v_uw).mpr (Or.inr (Or.inl (hSimpOfEquiv _ _)))
          · rw [Finset.mem_singleton.mp h2]
            exact (hFlagVertSimp fl_u v_t).mpr (Or.inr (Or.inr (hSimpOfEquiv _ _)))
        have hsub_fw : E_uw ⊆ f_w := by
          intro z hz; rcases Finset.mem_insert.mp hz with h1 | h2
          · rw [h1]; exact (hFlagVertSimp fl_w v_uw).mpr (Or.inr (Or.inl (hSimpOfEquiv _ _)))
          · rw [Finset.mem_singleton.mp h2]
            exact (hFlagVertSimp fl_w v_t).mpr (Or.inr (Or.inr (hSimpOfEquiv _ _)))
        have hfu_ne_fw : f_u ≠ f_w := by
          intro hEq
          have hfl_eq := hFlagTriInj hEq
          have : u = w := congrArg (fun fl : {z // z ∈ fc1kAllFlags m} => fl.1.1) hfl_eq
          exact huw_ne this
        have hfu_all : f_u ∈ K_all := (hMemTrisOf Finset.univ _).mpr ⟨fl_u, Finset.mem_univ _, rfl⟩
        have hfw_all : f_w ∈ K_all := (hMemTrisOf Finset.univ _).mpr ⟨fl_w, Finset.mem_univ _, rfl⟩
        have hEuw_all : E_uw ∈ E_all :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_card2, f_u, hfu_all, hsub_fu⟩
        have hCardLe2 : (K_all.toFinset.filter (fun f => E_uw ⊆ f)).card ≤ 2 := by
          rw [← hFilterLenEqCard K_all (hTrisNodup Finset.univ) E_uw]
          have h12 : (K_all.filter (fun f => decide (E_uw ⊆ f))).length = 1 ∨
              (K_all.filter (fun f => decide (E_uw ⊆ f))).length = 2 := hDiskAll.2.2.2.1 E_uw hEuw_all
          rcases h12 with h1 | h2 <;> omega
        have hPairSub : ({f_u, f_w} : Finset (Finset (Fin N_D))) ⊆
            K_all.toFinset.filter (fun f => E_uw ⊆ f) := by
          intro f hf; rcases Finset.mem_insert.mp hf with hf1 | hf2
          · rw [hf1]; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfu_all, hsub_fu⟩
          · rw [Finset.mem_singleton.mp hf2]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfw_all, hsub_fw⟩
        have hFiltAll : K_all.toFinset.filter (fun f => E_uw ⊆ f) = {f_u, f_w} :=
          (Finset.eq_of_subset_of_card_le hPairSub (hCardLe2.trans_eq (Finset.card_pair hfu_ne_fw).symm)).symm
        have hEuw_notBdry : E_uw ∉ surf2BdryEdges N_D K_all := by
          intro hbdry
          have h1 := (Finset.mem_filter.mp hbdry).2
          rw [hFilterLenEqCard K_all (hTrisNodup Finset.univ) E_uw, hFiltAll,
            Finset.card_pair hfu_ne_fw] at h1
          omega
        have hEuw_notG : E_uw ∉ Γ := by
          intro hEG
          rcases hS with hSB | hSBc
          · rw [hSB] at hu_S hw_S
            have hfu_K1 : f_u ∈ K₁ := (hMemTrisOf B _).mpr ⟨fl_u, hu_S, rfl⟩
            have hfw_K1 : f_w ∈ K₁ := (hMemTrisOf B _).mpr ⟨fl_w, hw_S, rfl⟩
            have hPairSub1 : ({f_u, f_w} : Finset (Finset (Fin N_D))) ⊆
                K₁.toFinset.filter (fun f => E_uw ⊆ f) := by
              intro f hf; rcases Finset.mem_insert.mp hf with hf1 | hf2
              · rw [hf1]; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfu_K1, hsub_fu⟩
              · rw [Finset.mem_singleton.mp hf2]
                exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfw_K1, hsub_fw⟩
            have hle := Finset.card_le_card hPairSub1
            rw [Finset.card_pair hfu_ne_fw, ← hFilterLenEqCard K₁ (hTrisNodup B) E_uw,
              (Finset.mem_filter.mp hEG).2] at hle
            omega
          · rw [hSBc] at hu_S hw_S
            have hfu_K2 : f_u ∈ K₂ := (hMemTrisOf (Finset.univ \ B) _).mpr ⟨fl_u, hu_S, rfl⟩
            have hfw_K2 : f_w ∈ K₂ := (hMemTrisOf (Finset.univ \ B) _).mpr ⟨fl_w, hw_S, rfl⟩
            obtain ⟨_, _, f₁, hf₁, hsub₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hEG).1
            have hf₁_in : f₁ ∈ K_all.toFinset.filter (fun f => E_uw ⊆ f) :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hF_iff f₁).mpr (Or.inl hf₁)), hsub₁⟩
            rw [hFiltAll] at hf₁_in
            rcases Finset.mem_insert.mp hf₁_in with h1 | h2
            · exact Finset.disjoint_left.mp hF_disj (List.mem_toFinset.mpr hf₁)
                (h1 ▸ List.mem_toFinset.mpr hfu_K2)
            · exact Finset.disjoint_left.mp hF_disj (List.mem_toFinset.mpr hf₁)
                ((Finset.mem_singleton.mp h2) ▸ List.mem_toFinset.mpr hfw_K2)
        have hSumZero := hIntZero E_uw hEuw_all hEuw_notG hEuw_notBdry
        rw [← Finset.sum_filter, hFiltAll, Finset.sum_pair hfu_ne_fw] at hSumZero
        exact hEq1.trans ((hZ2_eq (c f_u) (c f_w) hSumZero).trans hEq2)
      have hWalkConst : ∀ (S : Finset (GridVert m)), (S = B ∨ S = Finset.univ \ B) →
          ∀ u w : GridVert m, Relation.ReflTransGen (fc1kAdjIn m S) u w →
            ∀ (fl₁ fl₂ : {z // z ∈ fc1kAllFlags m}),
              fl₁.1.1 = u → fl₂.1.1 = w → c (fc1kFlagTri m fl₁) = c (fc1kFlagTri m fl₂) := by
        intro S hS u w hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro fl₁ fl₂ hu1 hw2
          exact hSameBaseVert w fl₁ fl₂ hu1 hw2
        | @head a b hadj _ ih =>
          intro fl₁ fl₂ ha1 hw2
          obtain ⟨fl_b, hfl_b⟩ := hGridVertHasFlag b
          exact (hAdjStep S hS a b hadj fl₁ fl_b ha1 hfl_b).trans (ih fl_b fl₂ hfl_b hw2)
      refine ⟨?_, ?_⟩
      · intro f₁ hf₁ f₂ hf₂
        obtain ⟨fl₁, h1, rfl⟩ := (hMemTrisOf B f₁).mp hf₁
        obtain ⟨fl₂, h2, rfl⟩ := (hMemTrisOf B f₂).mp hf₂
        exact hWalkConst B (Or.inl rfl) fl₁.1.1 fl₂.1.1 (hB_conn _ h1 _ h2) fl₁ fl₂ rfl rfl
      · intro f₁ hf₁ f₂ hf₂
        obtain ⟨fl₁, h1, rfl⟩ := (hMemTrisOf (Finset.univ \ B) f₁).mp hf₁
        obtain ⟨fl₂, h2, rfl⟩ := (hMemTrisOf (Finset.univ \ B) f₂).mp hf₂
        exact hWalkConst (Finset.univ \ B) (Or.inr rfl) fl₁.1.1 fl₂.1.1
          (hBc_conn _ h1 _ h2) fl₁ fl₂ rfl rfl
    have hAnchorK2 : ∀ c : Finset (Fin N_D) → ZMod 2,
        (∀ f₁ ∈ K₂, ∀ f₂ ∈ K₂, c f₁ = c f₂) →
        (∑ f ∈ K_all.toFinset, if E_perim ⊆ f then c f else 0) = 0 →
        ∀ f ∈ K₂, c f = 0 := by
      intro c hConst2 hPerimZero f hf
      rw [← Finset.sum_filter, hFiltPerimEq, Finset.sum_singleton] at hPerimZero
      exact (hConst2 f hf f_perim hf_perim_K2).trans hPerimZero
    have hG_conn : ∀ u : Fin N_D, (∃ E ∈ Γ, u ∈ E) →
        ∀ v : Fin N_D, (∃ E ∈ Γ, v ∈ E) →
          Relation.ReflTransGen (fun a b => ∃ E ∈ Γ, a ∈ E ∧ b ∈ E) u v := by
      intro u₀ ⟨E_u, hEu_G, hu_Eu⟩ v₀ ⟨E_v, hEv_G, hv_Ev⟩
      let R_Γ := fun a b : Fin N_D => ∃ E ∈ Γ, a ∈ E ∧ b ∈ E
      let Γ₀ : Finset (Finset (Fin N_D)) :=
        @Finset.filter (Finset (Fin N_D))
          (fun E => ∃ w ∈ E, Relation.ReflTransGen R_Γ u₀ w)
          (Classical.decPred _) Γ
      have hMemG0 : ∀ E : Finset (Fin N_D),
          E ∈ Γ₀ ↔ E ∈ Γ ∧ ∃ w ∈ E, Relation.ReflTransGen R_Γ u₀ w := by
        intro E; exact @Finset.mem_filter _ _ (Classical.decPred _) Γ E
      have hG0_all_verts : ∀ E ∈ Γ₀, ∀ z ∈ E, Relation.ReflTransGen R_Γ u₀ z := by
        intro E hEG0 z hz
        obtain ⟨hEG, w, hwE, hwalk⟩ := (hMemG0 E).mp hEG0
        exact hwalk.trans (Relation.ReflTransGen.single ⟨E, hEG, hwE, hz⟩)
      have hz0_cycle : ∀ v ∈ V_all,
          (∑ E ∈ E_all, if v ∈ E then (if E ∈ Γ₀ then (1 : ZMod 2) else 0) else 0) = 0 := by
        intro v _
        have hSubG0 : Γ₀ ⊆ E_all := fun E hE =>
          hE_union ▸ Finset.mem_union_left _ (Finset.mem_filter.mp ((hMemG0 E).mp hE).1).1
        have hSumEq : (∑ E ∈ E_all, if v ∈ E then (if E ∈ Γ₀ then (1 : ZMod 2) else 0) else 0) =
            ∑ E ∈ Γ₀, if v ∈ E then (1 : ZMod 2) else 0 := by
          rw [← Finset.sum_subset hSubG0]
          · refine Finset.sum_congr rfl fun E hEG0 => ?_
            rw [if_pos hEG0]
          · intro E _ hnotG0
            simp [hnotG0]
        rw [hSumEq]
        by_cases hreach : Relation.ReflTransGen R_Γ u₀ v
        · by_cases hex : ∃ E ∈ Γ, v ∈ E
          · have hv_VG : v ∈ V_Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hex⟩
            have hFiltEq : Γ₀.filter (fun E => v ∈ E) = Γ.filter (fun E => v ∈ E) := by
              ext E; simp only [Finset.mem_filter, hMemG0]
              exact ⟨fun ⟨⟨hEG, _⟩, hvE⟩ => ⟨hEG, hvE⟩,
                fun ⟨hEG, hvE⟩ => ⟨⟨hEG, v, hvE, hreach⟩, hvE⟩⟩
            rw [Finset.sum_boole, hFiltEq, hTwoReg v hv_VG]
            decide
          · refine Finset.sum_eq_zero fun E hEG0 => ?_
            rw [if_neg (fun hvE => hex ⟨E, ((hMemG0 E).mp hEG0).1, hvE⟩)]
        · refine Finset.sum_eq_zero fun E hEG0 => ?_
          rw [if_neg (fun hvE => hreach (hG0_all_verts E hEG0 v hvE))]
      obtain ⟨c, hc⟩ := hBound.1 (fun E => if E ∈ Γ₀ then (1 : ZMod 2) else 0) hz0_cycle
      have hc_outsideG : ∀ E ∈ E_all, E ∉ Γ →
          (∑ f ∈ K_all.toFinset, if E ⊆ f then c f else 0) = 0 := by
        intro E hE_all hnotG
        have hnotG0 : E ∉ Γ₀ := fun h => hnotG ((hMemG0 E).mp h).1
        have h := hc E hE_all
        rw [if_neg hnotG0] at h
        exact h.symm
      obtain ⟨hConst1, hConst2⟩ := hCutConst c (fun E hE hnotG _ => hc_outsideG E hE hnotG)
      have hc_K2_zero : ∀ f ∈ K₂, c f = 0 :=
        hAnchorK2 c hConst2 (hc_outsideG E_perim hE_perim_all hE_perim_notG)
      have hEu_G0 : E_u ∈ Γ₀ := (hMemG0 E_u).mpr ⟨hEu_G, u₀, hu_Eu, Relation.ReflTransGen.refl⟩
      obtain ⟨_, f_u1, hf_u1, f_u2, hf_u2, hfu_ne, hFiltEu⟩ :=
        hCutPair E_u (hE_inter.symm ▸ hEu_G)
      have hEu_all : E_u ∈ E_all := hE_union ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hEu_G).1
      have hEvalEu := hc E_u hEu_all
      rw [if_pos hEu_G0, ← Finset.sum_filter, hFiltEu, Finset.sum_pair hfu_ne,
        hc_K2_zero f_u2 hf_u2, add_zero] at hEvalEu
      obtain ⟨_, f_v1, hf_v1, f_v2, hf_v2, hfv_ne, hFiltEv⟩ :=
        hCutPair E_v (hE_inter.symm ▸ hEv_G)
      have hEv_all : E_v ∈ E_all := hE_union ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hEv_G).1
      have hEvalEv := hc E_v hEv_all
      rw [← Finset.sum_filter, hFiltEv, Finset.sum_pair hfv_ne,
        hConst1 f_v1 hf_v1 f_u1 hf_u1, ← hEvalEu, hc_K2_zero f_v2 hf_v2, add_zero] at hEvalEv
      have hEv_G0 : E_v ∈ Γ₀ := by
        by_contra hnot
        rw [if_neg hnot] at hEvalEv
        exact absurd hEvalEv (by decide)
      exact hG0_all_verts E_v hEv_G0 v₀ hv_Ev
    have hKer2_K1 : ∀ c₁ : Finset (Fin N_D) → ZMod 2,
        (∀ E ∈ surf2Edges N_D K₁,
          (∑ f ∈ K₁.toFinset, if E ⊆ f then c₁ f else 0) = 0) →
        ∀ f ∈ K₁, c₁ f = 0 := by
      intro c₁ hc₁
      let c : Finset (Fin N_D) → ZMod 2 := fun f => if f ∈ K₁.toFinset then c₁ f else 0
      have hc_all_zero : ∀ E ∈ E_all,
          (∑ f ∈ K_all.toFinset, if E ⊆ f then c f else 0) = 0 := by
        intro E hE_all
        rw [← hF_union, Finset.sum_union hF_disj]
        have hSum2 : (∑ f ∈ K₂.toFinset, if E ⊆ f then c f else 0) = 0 := by
          refine Finset.sum_eq_zero fun f hf2 => ?_
          have hnot1 : f ∉ K₁.toFinset := Finset.disjoint_right.mp hF_disj hf2
          dsimp only [c]; rw [if_neg hnot1, ite_self]
        have hSum1 : (∑ f ∈ K₁.toFinset, if E ⊆ f then c f else 0) = 0 := by
          have hEq : (∑ f ∈ K₁.toFinset, if E ⊆ f then c f else 0) =
              ∑ f ∈ K₁.toFinset, if E ⊆ f then c₁ f else 0 := by
            refine Finset.sum_congr rfl fun f hf1 => ?_
            dsimp only [c]; rw [if_pos hf1]
          rw [hEq]
          by_cases hE1 : E ∈ E₁
          · exact hc₁ E hE1
          · refine Finset.sum_eq_zero fun f hf1 => ?_
            rw [if_neg]
            intro hsub
            exact hE1 (Finset.mem_filter.mpr ⟨Finset.mem_univ E,
              (Finset.mem_filter.mp hE_all).2.1, f, List.mem_toFinset.mp hf1, hsub⟩)
        rw [hSum1, hSum2, add_zero]
      obtain ⟨hConst1, _⟩ := hCutConst c (fun E hE _ _ => hc_all_zero E hE)
      obtain ⟨E₀, hE₀_G⟩ := hG_ne
      obtain ⟨_, f₁, hf₁, f₂, hf₂, hf12_ne, hFiltE0⟩ := hCutPair E₀ (hE_inter.symm ▸ hE₀_G)
      have hE₀_all : E₀ ∈ E_all := hE_union ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hE₀_G).1
      have hZeroE0 := hc_all_zero E₀ hE₀_all
      rw [← Finset.sum_filter, hFiltE0, Finset.sum_pair hf12_ne] at hZeroE0
      have hcf2 : c f₂ = 0 := by
        have hnot1 : f₂ ∉ K₁.toFinset :=
          Finset.disjoint_right.mp hF_disj (List.mem_toFinset.mpr hf₂)
        dsimp only [c]; exact if_neg hnot1
      rw [hcf2, add_zero] at hZeroE0
      intro f hf
      have hcf_eq : c f = c₁ f := if_pos (List.mem_toFinset.mpr hf)
      rw [← hcf_eq, hConst1 f hf f₁ hf₁, hZeroE0]
    have hKer2_K2 : ∀ c₂ : Finset (Fin N_D) → ZMod 2,
        (∀ E ∈ surf2Edges N_D K₂,
          (∑ f ∈ K₂.toFinset, if E ⊆ f then c₂ f else 0) = 0) →
        ∀ f ∈ K₂, c₂ f = 0 := by
      intro c₂ hc₂
      let c : Finset (Fin N_D) → ZMod 2 := fun f => if f ∈ K₂.toFinset then c₂ f else 0
      have hc_all_zero : ∀ E ∈ E_all,
          (∑ f ∈ K_all.toFinset, if E ⊆ f then c f else 0) = 0 := by
        intro E hE_all
        rw [← hF_union, Finset.sum_union hF_disj]
        have hSum1 : (∑ f ∈ K₁.toFinset, if E ⊆ f then c f else 0) = 0 := by
          refine Finset.sum_eq_zero fun f hf1 => ?_
          have hnot2 : f ∉ K₂.toFinset := Finset.disjoint_left.mp hF_disj hf1
          dsimp only [c]; rw [if_neg hnot2, ite_self]
        have hSum2 : (∑ f ∈ K₂.toFinset, if E ⊆ f then c f else 0) = 0 := by
          have hEq : (∑ f ∈ K₂.toFinset, if E ⊆ f then c f else 0) =
              ∑ f ∈ K₂.toFinset, if E ⊆ f then c₂ f else 0 := by
            refine Finset.sum_congr rfl fun f hf2 => ?_
            dsimp only [c]; rw [if_pos hf2]
          rw [hEq]
          by_cases hE2 : E ∈ E₂
          · exact hc₂ E hE2
          · refine Finset.sum_eq_zero fun f hf2 => ?_
            rw [if_neg]
            intro hsub
            exact hE2 (Finset.mem_filter.mpr ⟨Finset.mem_univ E,
              (Finset.mem_filter.mp hE_all).2.1, f, List.mem_toFinset.mp hf2, hsub⟩)
        rw [hSum1, hSum2, add_zero]
      obtain ⟨_, hConst2⟩ := hCutConst c (fun E hE _ _ => hc_all_zero E hE)
      have hc_K2_zero := hAnchorK2 c hConst2 (hc_all_zero E_perim hE_perim_all)
      intro f hf
      have hcf_eq : c f = c₂ f := if_pos (List.mem_toFinset.mpr hf)
      rw [← hcf_eq, hc_K2_zero f hf]
    have hG_cycle_K2 : ∀ v ∈ surf2Verts N_D K₂,
        (∑ E ∈ surf2Edges N_D K₂,
          if v ∈ E then (if E ∈ Γ then (1 : ZMod 2) else 0) else 0) = 0 := by
      intro v _
      have hSubG2 : Γ ⊆ E₂ := hE_inter ▸ Finset.inter_subset_right
      have hSumEq : (∑ E ∈ E₂, if v ∈ E then (if E ∈ Γ then (1 : ZMod 2) else 0) else 0) =
          ∑ E ∈ Γ, if v ∈ E then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset hSubG2]
        · refine Finset.sum_congr rfl fun E hEG => ?_
          rw [if_pos hEG]
        · intro E _ hnotG
          simp [hnotG]
      change (∑ E ∈ E₂, if v ∈ E then (if E ∈ Γ then (1 : ZMod 2) else 0) else 0) = 0
      rw [hSumEq]
      by_cases hex : ∃ E ∈ Γ, v ∈ E
      · have hv_VG : v ∈ V_Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hex⟩
        rw [Finset.sum_boole, hTwoReg v hv_VG]
        decide
      · refine Finset.sum_eq_zero fun E hEG => ?_
        rw [if_neg (fun hvE => hex ⟨E, hEG, hvE⟩)]
    have hG_not_bdry_K2 : ¬ (∃ b₂ : Finset (Fin N_D) → ZMod 2,
        ∀ E ∈ surf2Edges N_D K₂,
          (if E ∈ Γ then (1 : ZMod 2) else 0) =
            ∑ f ∈ K₂.toFinset, if E ⊆ f then b₂ f else 0) := by
      rintro ⟨b₂, hb₂⟩
      let c : Finset (Fin N_D) → ZMod 2 := fun f => if f ∈ K₂.toFinset then b₂ f else 0
      have hc_all : ∀ E ∈ E_all,
          (∑ f ∈ K_all.toFinset, if E ⊆ f then c f else 0) =
            if E ∈ Γ then (1 : ZMod 2) else 0 := by
        intro E hE_all
        rw [← hF_union, Finset.sum_union hF_disj]
        have hSum1 : (∑ f ∈ K₁.toFinset, if E ⊆ f then c f else 0) = 0 := by
          refine Finset.sum_eq_zero fun f hf1 => ?_
          have hnot2 : f ∉ K₂.toFinset := Finset.disjoint_left.mp hF_disj hf1
          dsimp only [c]; rw [if_neg hnot2, ite_self]
        have hEq2 : (∑ f ∈ K₂.toFinset, if E ⊆ f then c f else 0) =
            ∑ f ∈ K₂.toFinset, if E ⊆ f then b₂ f else 0 := by
          refine Finset.sum_congr rfl fun f hf2 => ?_
          dsimp only [c]; rw [if_pos hf2]
        rw [hSum1, zero_add, hEq2]
        by_cases hE2 : E ∈ E₂
        · exact (hb₂ E hE2).symm
        · have hnotG : E ∉ Γ := fun hEG => hE2 ((Finset.mem_inter.mp (hE_inter.symm ▸ hEG)).2)
          rw [if_neg hnotG]
          refine Finset.sum_eq_zero fun f hf2 => ?_
          rw [if_neg]
          intro hsub
          exact hE2 (Finset.mem_filter.mpr ⟨Finset.mem_univ E,
            (Finset.mem_filter.mp hE_all).2.1, f, List.mem_toFinset.mp hf2, hsub⟩)
      obtain ⟨_, hConst2⟩ := hCutConst c (fun E hE hnotG _ => by rw [hc_all E hE, if_neg hnotG])
      have hc_K2_zero := hAnchorK2 c hConst2 (by rw [hc_all E_perim hE_perim_all, if_neg hE_perim_notG])
      obtain ⟨E₀, hE₀_G⟩ := hG_ne
      obtain ⟨_, f₁, hf₁, f₂, hf₂, hf12_ne, hFiltE0⟩ := hCutPair E₀ (hE_inter.symm ▸ hE₀_G)
      have hE₀_all : E₀ ∈ E_all := hE_union ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hE₀_G).1
      have hEvalE0 := hc_all E₀ hE₀_all
      have hcf1 : c f₁ = 0 := by
        have hnot2 : f₁ ∉ K₂.toFinset :=
          Finset.disjoint_left.mp hF_disj (List.mem_toFinset.mpr hf₁)
        dsimp only [c]; exact if_neg hnot2
      rw [if_pos hE₀_G, ← Finset.sum_filter, hFiltE0, Finset.sum_pair hf12_ne,
        hcf1, hc_K2_zero f₂ hf₂, add_zero] at hEvalE0
      exact absurd hEvalE0 (by decide)
    exact ⟨hBc_ne, hG_ne, hG_conn, hChiSum, hKer2_K1, hKer2_K2, hG_cycle_K2, hG_not_bdry_K2⟩
  intro m hm hDiskAll hPerimIff hBound hCycWalk
  obtain ⟨hSubStar, hIntLocal⟩ := hLocal m hm hDiskAll hPerimIff
  refine ⟨?_, ?_⟩
  · intro B hB_int E
    exact (hIntLocal B hB_int).1 E
  · intro B hB_ne hB_int hB_conn hBc_conn
    have hIntRes := hIntLocal B hB_int
    dsimp only at hIntRes
    obtain ⟨hDualIff, hEdgeMult1, hLink1, hTwoReg⟩ := hIntRes
    obtain ⟨hK1_nd, hK1_card3, hK1_conn_imp⟩ := hSubStar B
    obtain ⟨hK1_ne, hK1_conn⟩ := hK1_conn_imp hB_ne hB_conn
    have hCutRes :=
      hCutHom m B hm hDiskAll hPerimIff hBound hB_ne hB_int hB_conn hBc_conn hDualIff hTwoReg
    dsimp only at hCutRes
    obtain ⟨hBc_ne, hG_ne, hG_conn, hChiSum, hKer2_K1, hKer2_K2, hG_cycle_K2, hG_not_bdry_K2⟩ :=
      hCutRes
    obtain ⟨hK2_nd, hK2_card3, hK2_conn_imp⟩ := hSubStar (Finset.univ \ B)
    obtain ⟨_, hK2_conn⟩ := hK2_conn_imp hBc_ne hBc_conn
    have hChi1_le : ((surf2Verts (fc1kND m) (fc1kTrisOf m B)).card : ℤ) -
        ((surf2Edges (fc1kND m) (fc1kTrisOf m B)).card : ℤ) +
        ((fc1kTrisOf m B).length : ℤ) ≤ 1 :=
      (hEulerBounds (fc1kND m) (fc1kTrisOf m B) hK1_nd hK1_card3 hK1_conn hKer2_K1).1
    have hChi2_le : ((surf2Verts (fc1kND m) (fc1kTrisOf m (Finset.univ \ B))).card : ℤ) -
        ((surf2Edges (fc1kND m) (fc1kTrisOf m (Finset.univ \ B))).card : ℤ) +
        ((fc1kTrisOf m (Finset.univ \ B)).length : ℤ) ≤ 0 :=
      (hEulerBounds (fc1kND m) (fc1kTrisOf m (Finset.univ \ B)) hK2_nd hK2_card3 hK2_conn hKer2_K2).2
        (fun E => if E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m B) then (1 : ZMod 2) else 0)
        hG_cycle_K2 hG_not_bdry_K2
    have hChi1_eq : ((surf2Verts (fc1kND m) (fc1kTrisOf m B)).card : ℤ) -
        ((surf2Edges (fc1kND m) (fc1kTrisOf m B)).card : ℤ) +
        ((fc1kTrisOf m B).length : ℤ) = 1 := by
      linarith
    have hDisk1 : IsCombDisk2 (fc1kND m) (fc1kTrisOf m B) :=
      ⟨hK1_ne, hK1_nd, hK1_card3, hEdgeMult1, hLink1, hK1_conn, hG_ne, hG_conn, hChi1_eq⟩
    have hExCyc : ∃ cyc : List (Fin (fc1kND m)),
        IsBdryCycleWalk2 (fc1kND m) (fc1kTrisOf m B) cyc := by
      let Γ := surf2BdryEdges (fc1kND m) (fc1kTrisOf m B)
      have hCard2 : ∀ e ∈ Γ, e.card = 2 :=
        fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      have hConnVc : ∀ u ∈ (Finset.univ : Finset (Fin (fc1kND m))).filter (fun v => ∃ e ∈ Γ, v ∈ e),
          ∀ v ∈ (Finset.univ : Finset (Fin (fc1kND m))).filter (fun v => ∃ e ∈ Γ, v ∈ e),
            Relation.ReflTransGen (fun a b => ∃ e ∈ Γ, a ∈ e ∧ b ∈ e) u v :=
        fun u hu v hv => hG_conn u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2
      obtain ⟨cyc, hlen, hnd, hmem, hwalk⟩ := hCycWalk Γ hG_ne hCard2 hConnVc hTwoReg
      refine ⟨cyc, hlen, hnd, ?_, hwalk⟩
      intro v
      exact (hmem v).trans (by simp [Γ, Finset.mem_filter])
    have hCycOf : IsBdryCycleWalk2 (fc1kND m) (fc1kTrisOf m B) (fc1kCycOf m B) := by
      unfold fc1kCycOf
      rw [dif_pos hExCyc]
      exact Classical.choose_spec hExCyc
    exact ⟨hDisk1, hCycOf⟩


theorem fc1k_laminar_poset_and_carrier_cuts : ∀ (m : ℕ) (Deep : Finset (GridVert m)),
    2 ≤ m →
    (∀ u ∈ Deep, ¬ isGridBdryVert m u) →
    (∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) →
    (∀ (B : Finset (GridVert m)),
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      ∀ E : Finset (Fin (fc1kND m)),
        E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m B) ↔ IsFC1KDualBdryEdge m B E) →
    let N_D := fc1kND m
    let tris_of := fc1kTrisOf m
    let comps := fc1kCompsOf m Deep
    let filled_of := fc1kFilledOf m
    let holes_of := fc1kHolesOf m
    let lam_bdry := fc1kLamBdry m
    let S_sq := surf2Carrier N_D (tris_of Finset.univ)
    comps.Nodup ∧
    (Deep.Nonempty → comps ≠ []) ∧
    (∀ U ∈ comps, U.Nonempty ∧ U ⊆ Deep ∧ U ⊆ filled_of U ∧
      ∀ u ∈ filled_of U, ¬ isGridBdryVert m u) ∧
    (let M_top := comps.filter
       (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
     let W_ext := Finset.univ \ (M_top.foldr (fun U acc => filled_of U ∪ acc) ∅)
     Disjoint W_ext Deep ∧
     (∀ i j : Fin M_top.length, i ≠ j →
       Disjoint (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt))))
                (surf2Carrier N_D (tris_of (filled_of (M_top[j.val]'j.isLt))))) ∧
     (∀ U ∈ M_top,
       surf2Carrier N_D (tris_of (filled_of U)) ∩ surf2Carrier N_D (tris_of W_ext) =
         surf2BdryCarrier N_D (tris_of (filled_of U))) ∧
     surf2BdryCarrier N_D (tris_of Finset.univ) ⊆ surf2Carrier N_D (tris_of W_ext) ∧
     S_sq = surf2Carrier N_D (tris_of W_ext) ∪
       ⋃ U ∈ M_top, surf2Carrier N_D (tris_of (filled_of U))) ∧
    (∀ U ∈ comps,
      let hs := holes_of U
      ((filled_of U).Nonempty ∧
        (∀ u ∈ filled_of U, ¬ isGridBdryVert m u) ∧
        (∀ u ∈ filled_of U, ∀ v ∈ filled_of U,
          Relation.ReflTransGen (fc1kAdjIn m (filled_of U)) u v) ∧
        (∀ u ∈ Finset.univ \ filled_of U, ∀ v ∈ Finset.univ \ filled_of U,
          Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ filled_of U)) u v)) ∧
      surf2BdryCarrier N_D (tris_of (filled_of U)) ⊆
        surf2Carrier N_D (tris_of U) ∩ surf2Carrier N_D (tris_of (Finset.univ \ Deep)) ∧
      hs.Nodup ∧
      (∀ i j : Fin hs.length, i ≠ j →
        Disjoint (surf2Carrier N_D (tris_of (hs[i.val]'i.isLt)))
                 (surf2Carrier N_D (tris_of (hs[j.val]'j.isLt)))) ∧
      surf2Carrier N_D (tris_of (filled_of U)) =
        surf2Carrier N_D (tris_of U) ∪ ⋃ H ∈ hs, surf2Carrier N_D (tris_of H) ∧
      (∀ H ∈ hs,
        let M_H := comps.filter (fun U' =>
          decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
        let W_H := H \ (M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅)
        (H.Nonempty ∧
          (∀ u ∈ H, ¬ isGridBdryVert m u) ∧
          (∀ u ∈ H, ∀ v ∈ H, Relation.ReflTransGen (fc1kAdjIn m H) u v) ∧
          (∀ u ∈ Finset.univ \ H, ∀ v ∈ Finset.univ \ H,
            Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ H)) u v)) ∧
        surf2Carrier N_D (tris_of U) ∩ surf2Carrier N_D (tris_of H) =
          surf2BdryCarrier N_D (tris_of H) ∧
        Disjoint (surf2Carrier N_D (tris_of H))
          (surf2BdryCarrier N_D (tris_of (filled_of U))) ∧
        (∀ U' ∈ M_H, (filled_of U').card < (filled_of U).card) ∧
        Disjoint W_H Deep ∧
        (∀ i j : Fin M_H.length, i ≠ j →
          Disjoint (surf2Carrier N_D (tris_of (filled_of (M_H[i.val]'i.isLt))))
                   (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt))))) ∧
        (∀ U' ∈ M_H,
          surf2Carrier N_D (tris_of (filled_of U')) ∩ surf2Carrier N_D (tris_of W_H) =
            surf2BdryCarrier N_D (tris_of (filled_of U'))) ∧
        surf2BdryCarrier N_D (tris_of H) ⊆ surf2Carrier N_D (tris_of W_H) ∧
        surf2Carrier N_D (tris_of H) = surf2Carrier N_D (tris_of W_H) ∪
          ⋃ U' ∈ M_H, surf2Carrier N_D (tris_of (filled_of U'))) ∧
      (∀ w ∈ surf2Carrier N_D (fc1kTrisIntOf m U), lam_bdry U w = 0) ∧
      (∀ w ∈ surf2BdryCarrier N_D (tris_of (filled_of U)), lam_bdry U w = 1) ∧
      (∀ H ∈ hs, ∀ w ∈ surf2BdryCarrier N_D (tris_of H), lam_bdry U w = 1)) :=
by
  intro m Deep hm hDeepInt hPerimIff hDualIff N_D tris_of comps filled_of holes_of lam_bdry S_sq

  
  
  
  let v00 : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
  have hv00_bdry : isGridBdryVert m v00 := Or.inl rfl

  have hAdjSymm : ∀ {u v : GridVert m}, fc1kAdj m u v → fc1kAdj m v u := by
    rintro u v ⟨hne, t, hu, hv⟩
    exact ⟨hne.symm, t, hv, hu⟩

  have hAdjInSymm : ∀ {S : Finset (GridVert m)} {u v : GridVert m},
      fc1kAdjIn m S u v → fc1kAdjIn m S v u := by
    rintro S u v ⟨hu, hv, hadj⟩
    exact ⟨hv, hu, hAdjSymm hadj⟩

  have hPathSymm : ∀ {S : Finset (GridVert m)} {u v : GridVert m},
      Relation.ReflTransGen (fc1kAdjIn m S) u v →
      Relation.ReflTransGen (fc1kAdjIn m S) v u := by
    intro S u v h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hAdjInSymm hstep) ih

  have hPathMono : ∀ {S₁ S₂ : Finset (GridVert m)} (hsub : S₁ ⊆ S₂) {u v : GridVert m},
      Relation.ReflTransGen (fc1kAdjIn m S₁) u v →
      Relation.ReflTransGen (fc1kAdjIn m S₂) u v := by
    intro S₁ S₂ hsub u v h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

  have hAdjHoriz : ∀ (ix iy : ℕ) (hix : ix < 2 * m) (hiy : iy < 2 * m + 1),
      fc1kAdj m (⟨ix, Nat.lt_succ_of_lt hix⟩, ⟨iy, hiy⟩)
                (⟨ix + 1, Nat.succ_lt_succ hix⟩, ⟨iy, hiy⟩) := by
    intro ix iy hix hiy
    refine ⟨fun h => ?_, ?_⟩
    · have hval := congrArg (fun p : GridVert m => p.1.val) h
      dsimp at hval; omega
    · by_cases hiy_lt : iy < 2 * m
      · refine ⟨((⟨ix, hix⟩, ⟨iy, hiy_lt⟩), ⟨0, by decide⟩), ?_, ?_⟩
        · simp [fc1kKuhnTri]
        · simp [fc1kKuhnTri]
      · have hm1 : 2 * m - 1 < 2 * m := by omega
        refine ⟨((⟨ix, hix⟩, ⟨2 * m - 1, hm1⟩), ⟨1, by decide⟩), ?_, ?_⟩
        · simp only [fc1kKuhnTri, Nat.one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))))
        · simp only [fc1kKuhnTri, Nat.one_ne_zero, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))))

  have hAdjVert : ∀ (ix iy : ℕ) (hix : ix < 2 * m + 1) (hiy : iy < 2 * m),
      fc1kAdj m (⟨ix, hix⟩, ⟨iy, Nat.lt_succ_of_lt hiy⟩)
                (⟨ix, hix⟩, ⟨iy + 1, Nat.succ_lt_succ hiy⟩) := by
    intro ix iy hix hiy
    refine ⟨fun h => ?_, ?_⟩
    · have hval := congrArg (fun p : GridVert m => p.2.val) h
      dsimp at hval; omega
    · by_cases hix_lt : ix < 2 * m
      · refine ⟨((⟨ix, hix_lt⟩, ⟨iy, hiy⟩), ⟨1, by decide⟩), ?_, ?_⟩
        · simp [fc1kKuhnTri]
        · simp [fc1kKuhnTri]
      · have hm1 : 2 * m - 1 < 2 * m := by omega
        refine ⟨((⟨2 * m - 1, hm1⟩, ⟨iy, hiy⟩), ⟨0, by decide⟩), ?_, ?_⟩
        · simp only [fc1kKuhnTri, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)))
        · simp only [fc1kKuhnTri, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)))

  have hHorizChain : ∀ (S : Finset (GridVert m)) (y : Fin (2 * m + 1))
      (k : ℕ) (hk : k < 2 * m + 1),
      (∀ (j : ℕ) (hj : j ≤ k), (⟨j, Nat.lt_of_le_of_lt hj hk⟩, y) ∈ S) →
      Relation.ReflTransGen (fc1kAdjIn m S) (⟨0, Nat.zero_lt_succ (2 * m)⟩, y) (⟨k, hk⟩, y) := by
    intro S y k
    induction k with
    | zero =>
      intro hk _
      exact .refl
    | succ k ih =>
      intro hk hS
      have hk_lt : k < 2 * m := by omega
      have hk1 : k < 2 * m + 1 := Nat.lt_succ_of_lt hk_lt
      have hprev := ih hk1 (fun j hj => hS j (Nat.le_succ_of_le hj))
      exact hprev.tail ⟨hS k (Nat.le_succ k), hS (k + 1) le_rfl, hAdjHoriz k y.val hk_lt y.isLt⟩

  have hVertChain : ∀ (S : Finset (GridVert m)) (x : Fin (2 * m + 1))
      (k : ℕ) (hk : k < 2 * m + 1),
      (∀ (j : ℕ) (hj : j ≤ k), (x, ⟨j, Nat.lt_of_le_of_lt hj hk⟩) ∈ S) →
      Relation.ReflTransGen (fc1kAdjIn m S) (x, ⟨0, Nat.zero_lt_succ (2 * m)⟩) (x, ⟨k, hk⟩) := by
    intro S x k
    induction k with
    | zero =>
      intro hk _
      exact .refl
    | succ k ih =>
      intro hk hS
      have hk_lt : k < 2 * m := by omega
      have hk1 : k < 2 * m + 1 := Nat.lt_succ_of_lt hk_lt
      have hprev := ih hk1 (fun j hj => hS j (Nat.le_succ_of_le hj))
      exact hprev.tail ⟨hS k (Nat.le_succ k), hS (k + 1) le_rfl, hAdjVert x.val k x.isLt hk_lt⟩

  have hUnivConn : ∀ u v : GridVert m,
      Relation.ReflTransGen (fc1kAdjIn m Finset.univ) u v := by
    have hv00_to : ∀ u : GridVert m, Relation.ReflTransGen (fc1kAdjIn m Finset.univ) v00 u := by
      rintro ⟨x, y⟩
      have h1 := hVertChain Finset.univ ⟨0, Nat.zero_lt_succ (2 * m)⟩ y.val y.isLt
        (fun _ _ => Finset.mem_univ _)
      have h2 := hHorizChain Finset.univ y x.val x.isLt
        (fun _ _ => Finset.mem_univ _)
      exact Relation.ReflTransGen.trans h1 h2
    intro u v
    exact Relation.ReflTransGen.trans (hPathSymm (hv00_to u)) (hv00_to v)

  have hBdryConn : ∀ (S : Finset (GridVert m)),
      (∀ b : GridVert m, isGridBdryVert m b → b ∈ S) →
      ∀ b : GridVert m, isGridBdryVert m b →
      Relation.ReflTransGen (fc1kAdjIn m S) v00 b := by
    intro S hS b hb
    rcases b with ⟨x, y⟩
    have hLeft : ∀ y' : Fin (2 * m + 1),
        Relation.ReflTransGen (fc1kAdjIn m S) v00 (⟨0, Nat.zero_lt_succ (2 * m)⟩, y') :=
      fun y' => hVertChain S ⟨0, Nat.zero_lt_succ (2 * m)⟩ y'.val y'.isLt
        (fun _ _ => hS _ (Or.inl rfl))
    have hBot : ∀ x' : Fin (2 * m + 1),
        Relation.ReflTransGen (fc1kAdjIn m S) v00 (x', ⟨0, Nat.zero_lt_succ (2 * m)⟩) :=
      fun x' => hHorizChain S ⟨0, Nat.zero_lt_succ (2 * m)⟩ x'.val x'.isLt
        (fun _ _ => hS _ (Or.inr (Or.inr (Or.inl rfl))))
    rcases hb with hx0 | hx2m | hy0 | hy2m
    · have hxeq : x = ⟨0, Nat.zero_lt_succ (2 * m)⟩ := Fin.ext hx0
      rw [hxeq]; exact hLeft y
    · have hxeq : x = ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ := Fin.ext hx2m
      rw [hxeq]
      exact Relation.ReflTransGen.trans (hBot ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)
        (hVertChain S ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ y.val y.isLt
          (fun _ _ => hS _ (Or.inr (Or.inl rfl))))
    · have hyeq : y = ⟨0, Nat.zero_lt_succ (2 * m)⟩ := Fin.ext hy0
      rw [hyeq]; exact hBot x
    · have hyeq : y = ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ := Fin.ext hy2m
      rw [hyeq]
      exact Relation.ReflTransGen.trans (hLeft ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)
        (hHorizChain S ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ x.val x.isLt
          (fun _ _ => hS _ (Or.inr (Or.inr (Or.inr rfl)))))

  have hPathExit : ∀ {S A : Finset (GridVert m)} {x z : GridVert m},
      Relation.ReflTransGen (fc1kAdjIn m S) x z →
      x ∈ S → x ∈ A → z ∉ A →
      ∃ w ∈ A ∩ S, ∃ y ∈ S, y ∉ A ∧
        Relation.ReflTransGen (fc1kAdjIn m (A ∩ S)) x w ∧ fc1kAdj m w y := by
    intro S A x z hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ hx hz
      exact absurd hx hz
    | @head a c hstep _ ih =>
      intro hxS hxA hzA
      by_cases hcA : c ∈ A
      · obtain ⟨w, hw, y, hyS, hyA, hcw, hadj⟩ := ih hstep.2.1 hcA hzA
        exact ⟨w, hw, y, hyS, hyA,
          Relation.ReflTransGen.head
            ⟨Finset.mem_inter.mpr ⟨hxA, hxS⟩, Finset.mem_inter.mpr ⟨hcA, hstep.2.1⟩, hstep.2.2⟩
            hcw,
          hadj⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨hxA, hxS⟩, c, hstep.2.1, hcA, .refl, hstep.2.2⟩

  have hFirstExit : ∀ (A : Finset (GridVert m)) (x z : GridVert m),
      x ∈ A → z ∉ A →
      ∃ w ∈ A, ∃ y, y ∉ A ∧
        Relation.ReflTransGen (fc1kAdjIn m A) x w ∧ fc1kAdj m w y := by
    intro A x z hx hz
    obtain ⟨w, hw, y, _, hyA, hxw, hadj⟩ :=
      hPathExit (hUnivConn x z) (Finset.mem_univ x) hx hz
    exact ⟨w, (Finset.mem_inter.mp hw).1, y, hyA,
      hPathMono Finset.inter_subset_left hxw, hadj⟩

  
  have hMemComp : ∀ (S : Finset (GridVert m)) (u v : GridVert m),
      v ∈ fc1kCompOf m S u ↔ v ∈ S ∧ Relation.ReflTransGen (fc1kAdjIn m S) u v :=
    fun S u v => @Finset.mem_filter _ _ (Classical.decPred _) S v

  have hCompSelf : ∀ {S : Finset (GridVert m)} {u : GridVert m},
      u ∈ S → u ∈ fc1kCompOf m S u :=
    fun hu => (hMemComp _ _ _).mpr ⟨hu, .refl⟩

  have hCompSub : ∀ (S : Finset (GridVert m)) (u : GridVert m),
      fc1kCompOf m S u ⊆ S :=
    fun S u _ hv => ((hMemComp S u _).mp hv).1

  have hCompClosed : ∀ {S : Finset (GridVert m)} {u x y : GridVert m},
      x ∈ fc1kCompOf m S u → y ∈ S → fc1kAdj m x y → y ∈ fc1kCompOf m S u := by
    intro S u x y hx hy hadj
    rcases (hMemComp S u x).mp hx with ⟨hxS, hux⟩
    exact (hMemComp S u y).mpr ⟨hy, hux.tail ⟨hxS, hy, hadj⟩⟩

  have hCompUpgrade : ∀ {S : Finset (GridVert m)} {u a b : GridVert m},
      Relation.ReflTransGen (fc1kAdjIn m S) a b →
      a ∈ fc1kCompOf m S u →
      b ∈ fc1kCompOf m S u ∧ Relation.ReflTransGen (fc1kAdjIn m (fc1kCompOf m S u)) a b := by
    intro S u a b hpath ha
    induction hpath with
    | refl => exact ⟨ha, .refl⟩
    | tail _ hstep ih =>
      have hd : _ ∈ fc1kCompOf m S u := hCompClosed ih.1 hstep.2.1 hstep.2.2
      exact ⟨hd, ih.2.tail ⟨ih.1, hd, hstep.2.2⟩⟩

  have hCompConn : ∀ {S : Finset (GridVert m)} {u x y : GridVert m},
      x ∈ fc1kCompOf m S u → y ∈ fc1kCompOf m S u →
      Relation.ReflTransGen (fc1kAdjIn m (fc1kCompOf m S u)) x y := by
    intro S u x y hx hy
    have hux := ((hMemComp S u x).mp hx).2
    have huy := ((hMemComp S u y).mp hy).2
    exact (hCompUpgrade (Relation.ReflTransGen.trans (hPathSymm hux) huy) hx).2

  have hCompEq : ∀ {S : Finset (GridVert m)} {u₁ u₂ z : GridVert m},
      z ∈ fc1kCompOf m S u₁ → z ∈ fc1kCompOf m S u₂ →
      fc1kCompOf m S u₁ = fc1kCompOf m S u₂ := by
    intro S u₁ u₂ z hz₁ hz₂
    have hu₁z := ((hMemComp S u₁ z).mp hz₁).2
    have hu₂z := ((hMemComp S u₂ z).mp hz₂).2
    ext w
    rw [hMemComp, hMemComp]
    constructor
    · rintro ⟨hwS, hu₁w⟩
      exact ⟨hwS, Relation.ReflTransGen.trans hu₂z
        (Relation.ReflTransGen.trans (hPathSymm hu₁z) hu₁w)⟩
    · rintro ⟨hwS, hu₂w⟩
      exact ⟨hwS, Relation.ReflTransGen.trans hu₁z
        (Relation.ReflTransGen.trans (hPathSymm hu₂z) hu₂w)⟩

  have hMemComps : ∀ (S C : Finset (GridVert m)),
      C ∈ fc1kCompsOf m S ↔ ∃ u ∈ S, fc1kCompOf m S u = C := by
    intro S C
    unfold fc1kCompsOf
    rw [Finset.mem_toList, Finset.mem_image]

  have hCompsNodup : ∀ (S : Finset (GridVert m)), (fc1kCompsOf m S).Nodup :=
    fun S => Finset.nodup_toList _

  have hCompsNe : ∀ {S : Finset (GridVert m)}, S.Nonempty → fc1kCompsOf m S ≠ [] := by
    rintro S ⟨u, hu⟩ hnil
    have hmem : fc1kCompOf m S u ∈ fc1kCompsOf m S := (hMemComps S _).mpr ⟨u, hu, rfl⟩
    rw [hnil] at hmem
    cases hmem

  have hCompsDisj : ∀ {S C₁ C₂ : Finset (GridVert m)},
      C₁ ∈ fc1kCompsOf m S → C₂ ∈ fc1kCompsOf m S → C₁ ≠ C₂ →
      Disjoint C₁ C₂ ∧ ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ fc1kAdj m x y := by
    intro S C₁ C₂ h1 h2 hne
    rcases (hMemComps S C₁).mp h1 with ⟨u₁, _, rfl⟩
    rcases (hMemComps S C₂).mp h2 with ⟨u₂, _, rfl⟩
    have hdisj : Disjoint (fc1kCompOf m S u₁) (fc1kCompOf m S u₂) :=
      Finset.disjoint_left.mpr (fun z hz1 hz2 => hne (hCompEq hz1 hz2))
    refine ⟨hdisj, fun x hx y hy hadj => ?_⟩
    exact Finset.disjoint_left.mp hdisj (hCompClosed hx (hCompSub S u₂ hy) hadj) hy

  have hMemFoldr : ∀ (L : List (Finset (GridVert m)))
      (g : Finset (GridVert m) → Finset (GridVert m)) (x : GridVert m),
      x ∈ L.foldr (fun X acc => g X ∪ acc) ∅ ↔ ∃ X ∈ L, x ∈ g X := by
    intro L g x
    induction L with
    | nil => simp
    | cons hd tl ih => simp [Finset.mem_union, ih]

  have hCompsFoldr : ∀ (S : Finset (GridVert m)),
      S = (fc1kCompsOf m S).foldr (fun C acc => C ∪ acc) ∅ := by
    intro S
    ext x
    rw [hMemFoldr (fc1kCompsOf m S) (fun C => C) x]
    constructor
    · intro hx
      exact ⟨fc1kCompOf m S x, (hMemComps S _).mpr ⟨x, hx, rfl⟩, hCompSelf hx⟩
    · rintro ⟨C, hC, hxC⟩
      rcases (hMemComps S C).mp hC with ⟨u, _, rfl⟩
      exact hCompSub S u hxC

  
  have hUProps : ∀ U ∈ comps,
      let hs := holes_of U
      U.Nonempty ∧
      U ⊆ Deep ∧
      U ⊆ filled_of U ∧
      (∀ u ∈ U, ∀ v ∈ U, Relation.ReflTransGen (fc1kAdjIn m U) u v) ∧
      (∀ x ∈ U, ∀ y ∈ Deep, fc1kAdj m x y → y ∈ U) ∧
      (∀ u ∈ filled_of U, ¬ isGridBdryVert m u) ∧
      (∀ x ∈ filled_of U, ∀ y, y ∉ filled_of U → fc1kAdj m x y → x ∈ U ∧ y ∉ Deep) ∧
      ((filled_of U).Nonempty ∧
        (∀ u ∈ filled_of U, ¬ isGridBdryVert m u) ∧
        (∀ u ∈ filled_of U, ∀ v ∈ filled_of U,
          Relation.ReflTransGen (fc1kAdjIn m (filled_of U)) u v) ∧
        (∀ u ∈ Finset.univ \ filled_of U, ∀ v ∈ Finset.univ \ filled_of U,
          Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ filled_of U)) u v)) ∧
      hs.Nodup ∧
      filled_of U = U ∪ hs.foldr (fun H acc => H ∪ acc) ∅ ∧
      (∀ i j : Fin hs.length, i ≠ j →
        Disjoint (hs[i.val]'i.isLt) (hs[j.val]'j.isLt) ∧
        ∀ x ∈ hs[i.val]'i.isLt, ∀ y ∈ hs[j.val]'j.isLt, ¬ fc1kAdj m x y) ∧
      (∀ H ∈ hs,
        H ⊆ filled_of U \ U ∧
        (∀ x ∈ H, ∀ y, y ∉ H → fc1kAdj m x y → y ∈ U) ∧
        (H.Nonempty ∧
          (∀ u ∈ H, ¬ isGridBdryVert m u) ∧
          (∀ u ∈ H, ∀ v ∈ H, Relation.ReflTransGen (fc1kAdjIn m H) u v) ∧
          (∀ u ∈ Finset.univ \ H, ∀ v ∈ Finset.univ \ H,
            Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ H)) u v))) := by
    intro U hU hs
    rcases (hMemComps Deep U).mp hU with ⟨u_U, hu_U_deep, hU_eq⟩
    have hUNe : U.Nonempty := ⟨u_U, hU_eq ▸ hCompSelf hu_U_deep⟩
    have hUSubDeep : U ⊆ Deep := hU_eq ▸ hCompSub Deep u_U
    have hUConn : ∀ u ∈ U, ∀ v ∈ U, Relation.ReflTransGen (fc1kAdjIn m U) u v := by
      rw [← hU_eq]; exact fun u hu v hv => hCompConn hu hv
    have hUClosed : ∀ x ∈ U, ∀ y ∈ Deep, fc1kAdj m x y → y ∈ U := by
      rw [← hU_eq]; exact fun x hx y hy hadj => hCompClosed hx hy hadj
    have hBdrySubUc : ∀ b : GridVert m, isGridBdryVert m b → b ∈ Finset.univ \ U := by
      intro b hb
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hbU => hDeepInt b (hUSubDeep hbU) hb⟩
    have hBdryInExt : ∀ b : GridVert m, isGridBdryVert m b → b ∈ fc1kExtOf m U := by
      intro b hb
      exact (hMemComp (Finset.univ \ U) v00 b).mpr
        ⟨hBdrySubUc b hb, hBdryConn (Finset.univ \ U) hBdrySubUc b hb⟩
    have hFillInt : ∀ u ∈ filled_of U, ¬ isGridBdryVert m u := by
      intro u hu hbu
      exact (Finset.mem_sdiff.mp hu).2 (hBdryInExt u hbu)
    have hv00_not_fill : v00 ∉ filled_of U := fun h => hFillInt v00 h hv00_bdry
    have hUSubFill : U ⊆ filled_of U := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxExt => ?_⟩
      exact (Finset.mem_sdiff.mp (hCompSub (Finset.univ \ U) v00 hxExt)).2 hx
    have hFillNe : (filled_of U).Nonempty := hUNe.mono hUSubFill
    have hComplEqExt : Finset.univ \ filled_of U = fc1kExtOf m U := by
      ext z
      simp [filled_of, fc1kFilledOf]
    have hFillComplConn : ∀ u ∈ Finset.univ \ filled_of U, ∀ v ∈ Finset.univ \ filled_of U,
        Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ filled_of U)) u v := by
      rw [hComplEqExt]
      exact fun u hu v hv => hCompConn hu hv
    have hExitFill : ∀ x ∈ filled_of U, ∀ y, y ∉ filled_of U → fc1kAdj m x y →
        x ∈ U ∧ y ∉ Deep := by
      intro x hx y hy hadj
      have hyExt : y ∈ fc1kExtOf m U := by
        by_contra hny
        exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hny⟩)
      have hxU : x ∈ U := by
        by_contra hnxU
        have hxUc : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnxU⟩
        exact (Finset.mem_sdiff.mp hx).2 (hCompClosed hyExt hxUc (hAdjSymm hadj))
      have hyDeep : y ∉ Deep := fun hyD => hy (hUSubFill (hUClosed x hxU y hyD hadj))
      exact ⟨hxU, hyDeep⟩
    have hFillConn : ∀ u ∈ filled_of U, ∀ v ∈ filled_of U,
        Relation.ReflTransGen (fc1kAdjIn m (filled_of U)) u v := by
      have hToU : ∀ x ∈ filled_of U,
          ∃ w ∈ U, Relation.ReflTransGen (fc1kAdjIn m (filled_of U)) x w := by
        intro x hx
        obtain ⟨w, hw, y, hy, hxw, hadj⟩ := hFirstExit (filled_of U) x v00 hx hv00_not_fill
        exact ⟨w, (hExitFill w hw y hy hadj).1, hxw⟩
      intro u hu v hv
      obtain ⟨w₁, hw₁, huw₁⟩ := hToU u hu
      obtain ⟨w₂, hw₂, hvw₂⟩ := hToU v hv
      have hw₁₂ := hPathMono hUSubFill (hUConn w₁ hw₁ w₂ hw₂)
      exact Relation.ReflTransGen.trans huw₁
        (Relation.ReflTransGen.trans hw₁₂ (hPathSymm hvw₂))
    have hHsNodup : hs.Nodup := hCompsNodup (filled_of U \ U)
    have hFillFoldr : filled_of U = U ∪ hs.foldr (fun H acc => H ∪ acc) ∅ := by
      change filled_of U = U ∪ (fc1kCompsOf m (filled_of U \ U)).foldr (fun H acc => H ∪ acc) ∅
      rw [← hCompsFoldr (filled_of U \ U), Finset.union_sdiff_of_subset hUSubFill]
    have hHsPair : ∀ i j : Fin hs.length, i ≠ j →
        Disjoint (hs[i.val]'i.isLt) (hs[j.val]'j.isLt) ∧
        ∀ x ∈ hs[i.val]'i.isLt, ∀ y ∈ hs[j.val]'j.isLt, ¬ fc1kAdj m x y := by
      intro i j hij
      have hne : hs[i.val]'i.isLt ≠ hs[j.val]'j.isLt :=
        (List.Nodup.getElem_inj_iff hHsNodup).not.mpr (Fin.val_ne_of_ne hij)
      exact hCompsDisj (List.getElem_mem _) (List.getElem_mem _) hne
    have hExitHoleAll : ∀ H ∈ hs, ∀ x ∈ H, ∀ y, y ∉ H → fc1kAdj m x y → y ∈ U := by
      intro H hH x hx y hy hadj
      rcases (hMemComps (filled_of U \ U) H).mp hH with ⟨u_H, _, rfl⟩
      have hxSub := Finset.mem_sdiff.mp (hCompSub (filled_of U \ U) u_H hx)
      have hyFill : y ∈ filled_of U := by
        by_contra hnyF
        exact hxSub.2 (hExitFill x hxSub.1 y hnyF hadj).1
      by_contra hnyU
      exact hy (hCompClosed hx (Finset.mem_sdiff.mpr ⟨hyFill, hnyU⟩) hadj)
    refine ⟨hUNe, hUSubDeep, hUSubFill, hUConn, hUClosed, hFillInt, hExitFill,
      ⟨hFillNe, hFillInt, hFillConn, hFillComplConn⟩,
      hHsNodup, hFillFoldr, hHsPair, ?_⟩
    intro H hH
    rcases (hMemComps (filled_of U \ U) H).mp hH with ⟨u_H, hu_H_mem, hH_eq⟩
    have hHSub : H ⊆ filled_of U \ U := hH_eq ▸ hCompSub (filled_of U \ U) u_H
    have hHNe : H.Nonempty := ⟨u_H, hH_eq ▸ hCompSelf hu_H_mem⟩
    have hHInt : ∀ u ∈ H, ¬ isGridBdryVert m u :=
      fun u hu => hFillInt u (Finset.mem_sdiff.mp (hHSub hu)).1
    have hHConn : ∀ u ∈ H, ∀ v ∈ H, Relation.ReflTransGen (fc1kAdjIn m H) u v := by
      rw [← hH_eq]; exact fun u hu v hv => hCompConn hu hv
    have hHcConn : ∀ u ∈ Finset.univ \ H, ∀ v ∈ Finset.univ \ H,
        Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ H)) u v := by
      let Hc := Finset.univ \ H
      have hv00_Ext : v00 ∈ fc1kExtOf m U := hBdryInExt v00 hv00_bdry
      have hExtSubHc : fc1kExtOf m U ⊆ Hc := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzH => ?_⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hHSub hzH)).1).2 hz
      have hUSubHc : U ⊆ Hc := by
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzH => (Finset.mem_sdiff.mp (hHSub hzH)).2 hz⟩
      have hExtToV00 : ∀ z ∈ fc1kExtOf m U, Relation.ReflTransGen (fc1kAdjIn m Hc) z v00 :=
        fun z hz => hPathMono hExtSubHc (hCompConn hz hv00_Ext)
      obtain ⟨w₀, hw₀F, y₀, hy₀F, _, hadj₀⟩ :=
        hFirstExit (filled_of U) u_U v00 (hUSubFill (hU_eq ▸ hCompSelf hu_U_deep)) hv00_not_fill
      have hw₀U : w₀ ∈ U := (hExitFill w₀ hw₀F y₀ hy₀F hadj₀).1
      have hy₀Ext : y₀ ∈ fc1kExtOf m U := by
        by_contra hny
        exact hy₀F (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, hny⟩)
      have hUToV00 : ∀ z ∈ U, Relation.ReflTransGen (fc1kAdjIn m Hc) z v00 := by
        intro z hz
        have h1 := hPathMono hUSubHc (hUConn z hz w₀ hw₀U)
        have h2 : fc1kAdjIn m Hc w₀ y₀ := ⟨hUSubHc hw₀U, hExtSubHc hy₀Ext, hadj₀⟩
        exact Relation.ReflTransGen.trans (h1.tail h2) (hExtToV00 y₀ hy₀Ext)
      have hAllToV00 : ∀ z ∈ Hc, Relation.ReflTransGen (fc1kAdjIn m Hc) z v00 := by
        intro z hz
        have hzNotH : z ∉ H := (Finset.mem_sdiff.mp hz).2
        by_cases hzF : z ∈ filled_of U
        · by_cases hzU : z ∈ U
          · exact hUToV00 z hzU
          · have hzDiff : z ∈ filled_of U \ U := Finset.mem_sdiff.mpr ⟨hzF, hzU⟩
            let H' := fc1kCompOf m (filled_of U \ U) z
            have hH'Mem : H' ∈ hs := (hMemComps (filled_of U \ U) H').mpr ⟨z, hzDiff, rfl⟩
            have hzH' : z ∈ H' := hCompSelf hzDiff
            have hH'Ne : H' ≠ H := fun heq => hzNotH (heq ▸ hzH')
            have hH'Disj : Disjoint H' H := (hCompsDisj hH'Mem hH hH'Ne).1
            have hH'SubHc : H' ⊆ Hc := fun a ha =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, Finset.disjoint_left.mp hH'Disj ha⟩
            have hv00_not_H' : v00 ∉ H' := fun hv =>
              hv00_not_fill (Finset.mem_sdiff.mp (hCompSub (filled_of U \ U) z hv)).1
            obtain ⟨w', hw', y', hy', hzw', hadj'⟩ := hFirstExit H' z v00 hzH' hv00_not_H'
            have hy'U : y' ∈ U := hExitHoleAll H' hH'Mem w' hw' y' hy' hadj'
            have h1 := hPathMono hH'SubHc hzw'
            have h2 : fc1kAdjIn m Hc w' y' := ⟨hH'SubHc hw', hUSubHc hy'U, hadj'⟩
            exact Relation.ReflTransGen.trans (h1.tail h2) (hUToV00 y' hy'U)
        · have hzExt : z ∈ fc1kExtOf m U := by
            by_contra hny
            exact hzF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hny⟩)
          exact hExtToV00 z hzExt
      intro u hu v hv
      exact Relation.ReflTransGen.trans (hAllToV00 u hu) (hPathSymm (hAllToV00 v hv))
    exact ⟨hHSub, hExitHoleAll H hH, hHNe, hHInt, hHConn, hHcConn⟩

  
  
  
  have hFillMono : ∀ {A B : Finset (GridVert m)},
      v00 ∉ A → A ⊆ filled_of B → filled_of A ⊆ filled_of B := by
    intro A B hv00A hAB
    have hExtSub : ∀ z, Relation.ReflTransGen (fc1kAdjIn m (Finset.univ \ B)) v00 z →
        z ∈ fc1kExtOf m A := by
      intro z hpath
      induction hpath with
      | refl =>
        exact hCompSelf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v00, hv00A⟩)
      | tail h_vw hstep ih =>
        have hzExtB : _ ∈ fc1kExtOf m B :=
          (hMemComp (Finset.univ \ B) v00 _).mpr ⟨hstep.2.1, h_vw.tail hstep⟩
        have hzNotA : _ ∉ A := fun hzA => (Finset.mem_sdiff.mp (hAB hzA)).2 hzExtB
        exact hCompClosed ih (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNotA⟩) hstep.2.2
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      fun hxB => (Finset.mem_sdiff.mp hx).2 (hExtSub x ((hMemComp (Finset.univ \ B) v00 x).mp hxB).2)⟩

  have hAntisym : ∀ {U₁ U₂ : Finset (GridVert m)},
      U₁ ∈ comps → U₂ ∈ comps → U₁ ≠ U₂ →
      U₁ ⊆ filled_of U₂ → U₂ ⊆ filled_of U₁ → False := by
    intro U₁ U₂ hU₁ hU₂ hne h12 h21
    have hDisj : Disjoint U₁ U₂ := (hCompsDisj hU₁ hU₂ hne).1
    obtain ⟨u₁, hu₁⟩ := (hUProps U₁ hU₁).1
    let A := Finset.univ \ (U₁ ∪ U₂)
    have hv00A : v00 ∈ A := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v00, fun hv => ?_⟩
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hDeepInt v00 ((hUProps U₁ hU₁).2.1 hv1) hv00_bdry
      · exact hDeepInt v00 ((hUProps U₂ hU₂).2.1 hv2) hv00_bdry
    have hu₁NotA : u₁ ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left U₂ hu₁)
    obtain ⟨w, hwA, y, hyNotA, hvw, hadj⟩ := hFirstExit A v00 u₁ hv00A hu₁NotA
    have hyUnion : y ∈ U₁ ∪ U₂ := by
      by_contra hny
      exact hyNotA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hny⟩)
    rcases Finset.mem_union.mp hyUnion with hy1 | hy2
    · have hyNot2 : y ∉ U₂ := Finset.disjoint_left.mp hDisj hy1
      have hASub2 : A ⊆ Finset.univ \ U₂ := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hz2 =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right U₁ hz2)⟩
      have hyExt2 : y ∈ fc1kExtOf m U₂ :=
        (hMemComp (Finset.univ \ U₂) v00 y).mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNot2⟩,
           (hPathMono hASub2 hvw).tail ⟨hASub2 hwA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNot2⟩, hadj⟩⟩
      exact (Finset.mem_sdiff.mp (h12 hy1)).2 hyExt2
    · have hyNot1 : y ∉ U₁ := Finset.disjoint_right.mp hDisj hy2
      have hASub1 : A ⊆ Finset.univ \ U₁ := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hz1 =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left U₂ hz1)⟩
      have hyExt1 : y ∈ fc1kExtOf m U₁ :=
        (hMemComp (Finset.univ \ U₁) v00 y).mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNot1⟩,
           (hPathMono hASub1 hvw).tail ⟨hASub1 hwA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNot1⟩, hadj⟩⟩
      exact (Finset.mem_sdiff.mp (h21 hy2)).2 hyExt1

  have hIncompSep : ∀ {U₁ U₂ : Finset (GridVert m)},
      U₁ ∈ comps → U₂ ∈ comps → U₁ ≠ U₂ →
      ¬ (U₁ ⊆ filled_of U₂) → ¬ (U₂ ⊆ filled_of U₁) →
      Disjoint (filled_of U₁) (filled_of U₂) ∧
      ∀ x ∈ filled_of U₁, ∀ y ∈ filled_of U₂, ¬ fc1kAdj m x y := by
    have hSubExt : ∀ {A B : Finset (GridVert m)},
        A ∈ comps → B ∈ comps → A ≠ B → ¬ (A ⊆ filled_of B) → A ⊆ fc1kExtOf m B := by
      intro A B hA hB hneAB hnSub a ha
      obtain ⟨a₀, ha₀A, ha₀NotF⟩ := Finset.not_subset.mp hnSub
      have ha₀Ext : a₀ ∈ fc1kExtOf m B := by
        by_contra hny
        exact ha₀NotF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a₀, hny⟩)
      have hDisjAB : Disjoint A B := (hCompsDisj hA hB hneAB).1
      have hASubBc : A ⊆ Finset.univ \ B := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.disjoint_left.mp hDisjAB hz⟩
      have hpath := hPathMono hASubBc ((hUProps A hA).2.2.2.1 a₀ ha₀A a ha)
      exact (hCompUpgrade hpath ha₀Ext).1
    intro U₁ U₂ hU₁ hU₂ hne hn12 hn21
    have hU2Ext1 : U₂ ⊆ fc1kExtOf m U₁ := hSubExt hU₂ hU₁ hne.symm hn21
    have hU1Ext2 : U₁ ⊆ fc1kExtOf m U₂ := hSubExt hU₁ hU₂ hne hn12
    have hF1SubU2c : filled_of U₁ ⊆ Finset.univ \ U₂ := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx2 => (Finset.mem_sdiff.mp hx).2 (hU2Ext1 hx2)⟩
    obtain ⟨u₁, hu₁⟩ := (hUProps U₁ hU₁).1
    have hDisjF : Disjoint (filled_of U₁) (filled_of U₂) := by
      refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
      have hu₁F1 : u₁ ∈ filled_of U₁ := (hUProps U₁ hU₁).2.2.1 hu₁
      have hpath := hPathMono hF1SubU2c ((hUProps U₁ hU₁).2.2.2.2.2.2.2.1.2.2.1 u₁ hu₁F1 x hx1)
      have hxExt2 : x ∈ fc1kExtOf m U₂ := (hCompUpgrade hpath (hU1Ext2 hu₁)).1
      exact (Finset.mem_sdiff.mp hx2).2 hxExt2
    refine ⟨hDisjF, fun x hx1 y hy2 hadj => ?_⟩
    have hyNot1 : y ∉ filled_of U₁ := Finset.disjoint_right.mp hDisjF hy2
    have hxNot2 : x ∉ filled_of U₂ := Finset.disjoint_left.mp hDisjF hx1
    have hyNotDeep : y ∉ Deep := ((hUProps U₁ hU₁).2.2.2.2.2.2.1 x hx1 y hyNot1 hadj).2
    have hyU2 : y ∈ U₂ := ((hUProps U₂ hU₂).2.2.2.2.2.2.1 y hy2 x hxNot2 (hAdjSymm hadj)).1
    exact hyNotDeep ((hUProps U₂ hU₂).2.1 hyU2)

  let M_top := comps.filter (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
  let F_top := M_top.foldr (fun U acc => filled_of U ∪ acc) ∅
  let W_ext := Finset.univ \ F_top

  have hMemMTop : ∀ {U : Finset (GridVert m)},
      U ∈ M_top ↔ U ∈ comps ∧ ∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U') := by
    intro U
    simp only [M_top, List.mem_filter, decide_eq_true_eq]

  have hWextDisjDeep : Disjoint W_ext Deep := by
    refine Finset.disjoint_left.mpr (fun v hvW hvD => ?_)
    let U₀ := fc1kCompOf m Deep v
    have hU₀Mem : U₀ ∈ comps := (hMemComps Deep U₀).mpr ⟨v, hvD, rfl⟩
    have hvU₀ : v ∈ U₀ := hCompSelf hvD
    let S₀ := comps.toFinset.filter (fun U' => U₀ ⊆ filled_of U')
    have hU₀S₀ : U₀ ∈ S₀ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hU₀Mem, (hUProps U₀ hU₀Mem).2.2.1⟩
    obtain ⟨U_m, hUmS₀, hUmMax⟩ :=
      Finset.exists_max_image S₀ (fun U' => (filled_of U').card) ⟨U₀, hU₀S₀⟩
    rcases Finset.mem_filter.mp hUmS₀ with ⟨hUmTf, hU₀SubUm⟩
    have hUmComps : U_m ∈ comps := List.mem_toFinset.mp hUmTf
    have hUmTop : U_m ∈ M_top := by
      refine hMemMTop.mpr ⟨hUmComps, fun U'' hU'' hne hSub => ?_⟩
      have hv00NotUm : v00 ∉ U_m := fun hv0 => hDeepInt v00 ((hUProps U_m hUmComps).2.1 hv0) hv00_bdry
      have hFSub : filled_of U_m ⊆ filled_of U'' := hFillMono hv00NotUm hSub
      have hU''S₀ : U'' ∈ S₀ :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hU'', Finset.Subset.trans hU₀SubUm hFSub⟩
      have hEqF : filled_of U_m = filled_of U'' :=
        Finset.eq_of_subset_of_card_le hFSub (hUmMax U'' hU''S₀)
      have hSubRev : U'' ⊆ filled_of U_m := hEqF ▸ (hUProps U'' hU'').2.2.1
      exact hAntisym hUmComps hU'' hne.symm hSub hSubRev
    have hvFtop : v ∈ F_top :=
      (hMemFoldr M_top filled_of v).mpr ⟨U_m, hUmTop, hU₀SubUm hvU₀⟩
    exact (Finset.mem_sdiff.mp hvW).2 hvFtop

  have hBdryInWext : ∀ b : GridVert m, isGridBdryVert m b → b ∈ W_ext := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hbF => ?_⟩
    rcases (hMemFoldr M_top filled_of b).mp hbF with ⟨U, hU, hbU⟩
    exact (hUProps U (hMemMTop.mp hU).1).2.2.2.2.2.1 b hbU hb

  have hUnivUnionTop : Finset.univ = W_ext ∪ F_top :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ F_top)).symm

  have hMTopPair : ∀ i j : Fin M_top.length, i ≠ j →
      Disjoint (filled_of (M_top[i.val]'i.isLt)) (filled_of (M_top[j.val]'j.isLt)) ∧
      ∀ x ∈ filled_of (M_top[i.val]'i.isLt), ∀ y ∈ filled_of (M_top[j.val]'j.isLt),
        ¬ fc1kAdj m x y := by
    have hNodupTop : M_top.Nodup := (hCompsNodup Deep).filter _
    intro i j hij
    have hne : M_top[i.val]'i.isLt ≠ M_top[j.val]'j.isLt :=
      (List.Nodup.getElem_inj_iff hNodupTop).not.mpr (Fin.val_ne_of_ne hij)
    obtain ⟨hc_i, hmax_i⟩ := hMemMTop.mp (List.getElem_mem i.isLt)
    obtain ⟨hc_j, hmax_j⟩ := hMemMTop.mp (List.getElem_mem j.isLt)
    exact hIncompSep hc_i hc_j hne (hmax_i _ hc_j hne.symm) (hmax_j _ hc_i hne)

  have hMTopCut : ∀ U ∈ M_top,
      Disjoint (filled_of U) W_ext ∧
      ∀ x ∈ filled_of U, ∀ y, y ∉ filled_of U → fc1kAdj m x y → y ∈ W_ext := by
    intro U hU
    refine ⟨Finset.disjoint_left.mpr (fun z hzF hzW =>
        (Finset.mem_sdiff.mp hzW).2 ((hMemFoldr M_top filled_of z).mpr ⟨U, hU, hzF⟩)),
      fun x hx y hy hadj => ?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyF => ?_⟩
    rcases (hMemFoldr M_top filled_of y).mp hyF with ⟨U', hU', hyU'⟩
    by_cases hEq : U' = U
    · exact hy (hEq ▸ hyU')
    · obtain ⟨hc_U, hmax_U⟩ := hMemMTop.mp hU
      obtain ⟨hc_U', hmax_U'⟩ := hMemMTop.mp hU'
      exact (hIncompSep hc_U hc_U' (Ne.symm hEq)
        (hmax_U U' hc_U' hEq) (hmax_U' U hc_U (Ne.symm hEq))).2 x hx y hyU' hadj

  have hHoleStrata : ∀ U ∈ comps, ∀ H ∈ holes_of U,
      let M_H := comps.filter (fun U' =>
        decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
      let F_H := M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅
      let W_H := H \ F_H
      (∀ U' ∈ M_H, U' ∈ comps ∧ (filled_of U').card < (filled_of U).card) ∧
      Disjoint W_H Deep ∧
      H = W_H ∪ F_H ∧
      (∀ i j : Fin M_H.length, i ≠ j →
        Disjoint (filled_of (M_H[i.val]'i.isLt)) (filled_of (M_H[j.val]'j.isLt)) ∧
        ∀ x ∈ filled_of (M_H[i.val]'i.isLt), ∀ y ∈ filled_of (M_H[j.val]'j.isLt),
          ¬ fc1kAdj m x y) ∧
      (∀ U' ∈ M_H,
        Disjoint (filled_of U') W_H ∧
        ∀ x ∈ filled_of U', ∀ y, y ∉ filled_of U' → fc1kAdj m x y → y ∈ W_H) ∧
      (∀ x ∈ H, ∀ y, y ∉ H → fc1kAdj m x y → x ∈ W_H ∧ y ∈ U) := by
    intro U hU H hH M_H F_H W_H
    obtain ⟨hUNe, hUSubDeep, hUSubFill, _, _, _, _, _, _, _, _, hPerH⟩ := hUProps U hU
    obtain ⟨hHSubDiff, hExitHole, _, hHInt, _, hHcConn⟩ := hPerH H hH
    have hMemMH : ∀ {U' : Finset (GridVert m)},
        U' ∈ M_H ↔ U' ∈ comps ∧ U' ⊆ H ∧
          ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'') := by
      intro U'
      simp only [M_H, List.mem_filter, decide_eq_true_eq]
    have hFillSubHole : ∀ {U' : Finset (GridVert m)},
        U' ∈ comps → U' ⊆ H → filled_of U' ⊆ H ∧ (filled_of U').card < (filled_of U).card := by
      intro U' _ hU'H
      have hv00Hc : v00 ∈ Finset.univ \ H :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v00, fun hv => hHInt v00 hv hv00_bdry⟩
      have hHcSubU'c : Finset.univ \ H ⊆ Finset.univ \ U' :=
        fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU' => (Finset.mem_sdiff.mp hz).2 (hU'H hzU')⟩
      have hSubH : filled_of U' ⊆ H := by
        intro x hxF'
        by_contra hxNotH
        have hxHc : x ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNotH⟩
        have hpath := hPathMono hHcSubU'c (hHcConn v00 hv00Hc x hxHc)
        have hxExt' : x ∈ fc1kExtOf m U' :=
          (hMemComp (Finset.univ \ U') v00 x).mpr ⟨hHcSubU'c hxHc, hpath⟩
        exact (Finset.mem_sdiff.mp hxF').2 hxExt'
      obtain ⟨u₀, hu₀U⟩ := hUNe
      have hSubF : filled_of U' ⊆ filled_of U :=
        Finset.Subset.trans hSubH (Finset.Subset.trans hHSubDiff Finset.sdiff_subset)
      have hNeF : filled_of U' ≠ filled_of U := by
        intro hEq
        have hu₀H : u₀ ∈ H := hSubH (hEq.symm ▸ hUSubFill hu₀U)
        exact (Finset.mem_sdiff.mp (hHSubDiff hu₀H)).2 hu₀U
      exact ⟨hSubH, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSubF, hNeF⟩)⟩
    have hMHCard : ∀ U' ∈ M_H, U' ∈ comps ∧ (filled_of U').card < (filled_of U).card := by
      intro U' hU'
      obtain ⟨hc', hsub', _⟩ := hMemMH.mp hU'
      exact ⟨hc', (hFillSubHole hc' hsub').2⟩
    have hWHDisjDeep : Disjoint W_H Deep := by
      refine Finset.disjoint_left.mpr (fun v hvW hvD => ?_)
      rcases Finset.mem_sdiff.mp hvW with ⟨hvH, hvNotFH⟩
      let U₀ := fc1kCompOf m Deep v
      have hU₀Comps : U₀ ∈ comps := (hMemComps Deep U₀).mpr ⟨v, hvD, rfl⟩
      have hvU₀ : v ∈ U₀ := hCompSelf hvD
      have hU₀NeU : U₀ ≠ U := fun hEq =>
        (Finset.mem_sdiff.mp (hHSubDiff hvH)).2 (hEq ▸ hvU₀)
      have hDisjU₀U : Disjoint U₀ U := (hCompsDisj hU₀Comps hU hU₀NeU).1
      have hU₀SubH : U₀ ⊆ H := by
        intro z hz
        by_contra hzNotH
        obtain ⟨a, haInt, b, hbU₀, hbNotH, _, hadj⟩ :=
          hPathExit ((hUProps U₀ hU₀Comps).2.2.2.1 v hvU₀ z hz) hvU₀ hvH hzNotH
        have hbU : b ∈ U := hExitHole a (Finset.mem_inter.mp haInt).1 b hbNotH hadj
        exact Finset.disjoint_left.mp hDisjU₀U hbU₀ hbU
      let S_H := comps.toFinset.filter (fun U' => U' ⊆ H ∧ U₀ ⊆ filled_of U')
      have hU₀SH : U₀ ∈ S_H := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hU₀Comps, hU₀SubH, (hUProps U₀ hU₀Comps).2.2.1⟩
      obtain ⟨U_m, hUmSH, hUmMax⟩ :=
        Finset.exists_max_image S_H (fun U' => (filled_of U').card) ⟨U₀, hU₀SH⟩
      rcases Finset.mem_filter.mp hUmSH with ⟨hUmTf, hUmSubH, hU₀SubUm⟩
      have hUmComps : U_m ∈ comps := List.mem_toFinset.mp hUmTf
      have hUmMH : U_m ∈ M_H := by
        refine hMemMH.mpr ⟨hUmComps, hUmSubH, fun U'' hU'' hU''SubH hne hSub => ?_⟩
        have hv00NotUm : v00 ∉ U_m := fun hv0 => hDeepInt v00 ((hUProps U_m hUmComps).2.1 hv0) hv00_bdry
        have hFSub : filled_of U_m ⊆ filled_of U'' := hFillMono hv00NotUm hSub
        have hU''SH : U'' ∈ S_H := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hU'', hU''SubH, Finset.Subset.trans hU₀SubUm hFSub⟩
        have hEqF : filled_of U_m = filled_of U'' :=
          Finset.eq_of_subset_of_card_le hFSub (hUmMax U'' hU''SH)
        have hSubRev : U'' ⊆ filled_of U_m := hEqF ▸ (hUProps U'' hU'').2.2.1
        exact hAntisym hUmComps hU'' hne.symm hSub hSubRev
      exact hvNotFH ((hMemFoldr M_H filled_of v).mpr ⟨U_m, hUmMH, hU₀SubUm hvU₀⟩)
    have hFHSubH : F_H ⊆ H := by
      intro z hz
      rcases (hMemFoldr M_H filled_of z).mp hz with ⟨U', hU', hzF'⟩
      obtain ⟨hc', hsub', _⟩ := hMemMH.mp hU'
      exact (hFillSubHole hc' hsub').1 hzF'
    have hHUnion : H = W_H ∪ F_H := (Finset.sdiff_union_of_subset hFHSubH).symm
    have hMHPair : ∀ i j : Fin M_H.length, i ≠ j →
        Disjoint (filled_of (M_H[i.val]'i.isLt)) (filled_of (M_H[j.val]'j.isLt)) ∧
        ∀ x ∈ filled_of (M_H[i.val]'i.isLt), ∀ y ∈ filled_of (M_H[j.val]'j.isLt),
          ¬ fc1kAdj m x y := by
      have hNodupMH : M_H.Nodup := (hCompsNodup Deep).filter _
      intro i j hij
      have hne : M_H[i.val]'i.isLt ≠ M_H[j.val]'j.isLt :=
        (List.Nodup.getElem_inj_iff hNodupMH).not.mpr (Fin.val_ne_of_ne hij)
      obtain ⟨hc_i, hs_i, hmax_i⟩ := hMemMH.mp (List.getElem_mem i.isLt)
      obtain ⟨hc_j, hs_j, hmax_j⟩ := hMemMH.mp (List.getElem_mem j.isLt)
      exact hIncompSep hc_i hc_j hne (hmax_i _ hc_j hs_j hne.symm) (hmax_j _ hc_i hs_i hne)
    have hMHCut : ∀ U' ∈ M_H,
        Disjoint (filled_of U') W_H ∧
        ∀ x ∈ filled_of U', ∀ y, y ∉ filled_of U' → fc1kAdj m x y → y ∈ W_H := by
      intro U' hU'
      obtain ⟨hc', hsub', hmax'⟩ := hMemMH.mp hU'
      refine ⟨Finset.disjoint_left.mpr (fun z hzF hzW =>
          (Finset.mem_sdiff.mp hzW).2 ((hMemFoldr M_H filled_of z).mpr ⟨U', hU', hzF⟩)),
        fun x hx y hy hadj => ?_⟩
      have hyNotDeep : y ∉ Deep := ((hUProps U' hc').2.2.2.2.2.2.1 x hx y hy hadj).2
      have hxH : x ∈ H := (hFillSubHole hc' hsub').1 hx
      have hyH : y ∈ H := by
        by_contra hyNotH
        exact hyNotDeep (hUSubDeep (hExitHole x hxH y hyNotH hadj))
      refine Finset.mem_sdiff.mpr ⟨hyH, fun hyFH => ?_⟩
      rcases (hMemFoldr M_H filled_of y).mp hyFH with ⟨U'', hU'', hyU''⟩
      by_cases hEq : U'' = U'
      · exact hy (hEq ▸ hyU'')
      · obtain ⟨hc'', hsub'', hmax''⟩ := hMemMH.mp hU''
        exact (hIncompSep hc' hc'' (Ne.symm hEq)
          (hmax' U'' hc'' hsub'' hEq) (hmax'' U' hc' hsub' (Ne.symm hEq))).2 x hx y hyU'' hadj
    have hHBdryCollar : ∀ x ∈ H, ∀ y, y ∉ H → fc1kAdj m x y → x ∈ W_H ∧ y ∈ U := by
      intro x hxH y hyNotH hadj
      have hyU : y ∈ U := hExitHole x hxH y hyNotH hadj
      refine ⟨Finset.mem_sdiff.mpr ⟨hxH, fun hxFH => ?_⟩, hyU⟩
      rcases (hMemFoldr M_H filled_of x).mp hxFH with ⟨U', hU', hxF'⟩
      obtain ⟨hc', hsub', _⟩ := hMemMH.mp hU'
      have hyNotF' : y ∉ filled_of U' := fun hyF' => hyNotH ((hFillSubHole hc' hsub').1 hyF')
      have hyNotDeep : y ∉ Deep := ((hUProps U' hc').2.2.2.2.2.2.1 x hxF' y hyNotF' hadj).2
      exact hyNotDeep (hUSubDeep hyU)
    exact ⟨hMHCard, hWHDisjDeep, hHUnion, hMHPair, hMHCut, hHBdryCollar⟩

  
  
  
  have hSimpEquiv : ∀ (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m),
      fc1kSimpOf m (fc1kEquiv m ⟨σ, hσ⟩) = σ := by
    intro σ hσ
    unfold fc1kSimpOf
    rw [Equiv.symm_apply_apply]

  have hSimpMem : ∀ (v : Fin N_D), fc1kSimpOf m v ∈ fc1kSimplices m :=
    fun v => ((fc1kEquiv m).symm v).2

  have hSimpInj : Function.Injective (fc1kSimpOf m) :=
    fun v₁ v₂ h => (fc1kEquiv m).symm.injective (Subtype.ext h)

  have hKuhnCard : ∀ (t : FC1KKuhnTriIdx m), (fc1kKuhnTri m t).card = 3 := by
    intro t
    unfold fc1kKuhnTri
    dsimp only
    split_ifs with ht
    · have h01 : ((⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
          ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
           ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.1.val) h; dsimp at hval; omega
      have h02 : ((⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
          ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
           ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.1.val) h; dsimp at hval; omega
      have h12 : ((⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
          ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
           ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.2.val) h; dsimp at hval; omega
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    · have h01 : ((⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
          ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
           ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.2.val) h; dsimp at hval; omega
      have h02 : ((⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
          ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
           ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.1.val) h; dsimp at hval; omega
      have h12 : ((⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩,
          ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) : GridVert m) ≠
          (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩,
           ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩) := by
        intro h; have hval := congrArg (fun p : GridVert m => p.1.val) h; dsimp at hval; omega
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

  have hFlagAnatomy : ∀ (fl : {x // x ∈ fc1kAllFlags m}),
      ∃ (a b c : Fin N_D) (t : FC1KKuhnTriIdx m),
        fc1kFlagTri m fl = {a, b, c} ∧
        fc1kSimpOf m a = {fl.1.1} ∧
        fc1kSimpOf m b = fl.1.2.1 ∧
        fc1kSimpOf m c = fl.1.2.2 ∧
        fl.1.1 ∈ fl.1.2.1 ∧
        fl.1.2.1 ⊆ fl.1.2.2 ∧
        fl.1.2.2 = fc1kKuhnTri m t ∧
        (fc1kSimpOf m a).card = 1 ∧
        (fc1kSimpOf m b).card = 2 ∧
        (fc1kSimpOf m c).card = 3 ∧
        (∀ v ∈ fc1kFlagTri m fl, fl.1.1 ∈ fc1kSimpOf m v ∧ fc1kSimpOf m v ⊆ fl.1.2.2) := by
    intro fl
    rcases Finset.mem_biUnion.mp fl.2 with ⟨t, ht_univ, h_e⟩
    rcases Finset.mem_biUnion.mp h_e with ⟨e, he_pow, h_u⟩
    rcases Finset.mem_image.mp h_u with ⟨u, hu_e, h_eq⟩
    have h1 : fl.1.1 = u := congrArg Prod.fst h_eq.symm
    have h2 : fl.1.2.1 = e := congrArg (fun p => p.2.1) h_eq.symm
    have h3 : fl.1.2.2 = fc1kKuhnTri m t := congrArg (fun p => p.2.2) h_eq.symm
    rcases Finset.mem_powersetCard.mp he_pow with ⟨he_sub, he_card⟩
    have h_s1 : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m := by
      rw [h1]
      exact Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.singleton_ne_empty u, Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (he_sub hu_e))⟩⟩
    have h_s2 : fl.1.2.1 ∈ fc1kSimplices m := by
      rw [h2]
      exact Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hu_e, Finset.mem_powerset.mpr he_sub⟩⟩
    have h_s3 : fl.1.2.2 ∈ fc1kSimplices m := by
      rw [h3]
      exact Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem (he_sub hu_e), Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩
    let a : Fin N_D := fc1kEquiv m ⟨{fl.1.1}, h_s1⟩
    let b : Fin N_D := fc1kEquiv m ⟨fl.1.2.1, h_s2⟩
    let c : Fin N_D := fc1kEquiv m ⟨fl.1.2.2, h_s3⟩
    have hft : fc1kFlagTri m fl = {a, b, c} := rfl
    have ha_s : fc1kSimpOf m a = {fl.1.1} := hSimpEquiv _ h_s1
    have hb_s : fc1kSimpOf m b = fl.1.2.1 := hSimpEquiv _ h_s2
    have hc_s : fc1kSimpOf m c = fl.1.2.2 := hSimpEquiv _ h_s3
    have hu_in : fl.1.1 ∈ fl.1.2.1 := by rw [h1, h2]; exact hu_e
    have he_in : fl.1.2.1 ⊆ fl.1.2.2 := by rw [h2, h3]; exact he_sub
    refine ⟨a, b, c, t, hft, ha_s, hb_s, hc_s, hu_in, he_in, h3,
      by rw [ha_s, Finset.card_singleton],
      by rw [hb_s, h2]; exact he_card,
      by rw [hc_s, h3]; exact hKuhnCard t,
      ?_⟩
    intro v hv
    rw [hft] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · rw [ha_s]
      exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr (he_in hu_in)⟩
    · rcases Finset.mem_insert.mp hv' with rfl | hvc
      · rw [hb_s]; exact ⟨hu_in, he_in⟩
      · rw [Finset.mem_singleton.mp hvc, hc_s]
        exact ⟨he_in hu_in, Finset.Subset.rfl⟩

  have hMemTrisOf : ∀ (A : Finset (GridVert m)) (f : Finset (Fin N_D)),
      f ∈ tris_of A ↔ ∃ fl : {q // q ∈ fc1kAllFlags m}, fl.1.1 ∈ A ∧ fc1kFlagTri m fl = f := by
    intro A f
    simp only [tris_of, fc1kTrisOf, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_attach, true_and]

  have hMemTrisInt : ∀ (U : Finset (GridVert m)) (f : Finset (Fin N_D)),
      f ∈ fc1kTrisIntOf m U ↔
        ∃ fl : {q // q ∈ fc1kAllFlags m}, (fl.1.1 ∈ U ∧ fl.1.2.2 ⊆ U) ∧ fc1kFlagTri m fl = f := by
    intro U f
    simp only [fc1kTrisIntOf, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_attach, true_and]

  have hSimpSub : ∀ {s₁ s₂ : Finset (Fin N_D)}, s₁ ⊆ s₂ →
      simplexCarrier N_D s₁ ⊆ simplexCarrier N_D s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs1 => hi (hsub hs1))⟩

  have hSimpInter : ∀ {s₁ s₂ : Finset (Fin N_D)} {w : Fin N_D → ℝ},
      w ∈ simplexCarrier N_D s₁ → w ∈ simplexCarrier N_D s₂ →
      w ∈ simplexCarrier N_D (s₁ ∩ s₂) ∧ (s₁ ∩ s₂).Nonempty := by
    intro s₁ s₂ w hw1 hw2
    have hmem : w ∈ simplexCarrier N_D (s₁ ∩ s₂) := by
      refine ⟨hw1.1, hw1.2.1, fun i hi => ?_⟩
      rw [Finset.mem_inter, not_and_or] at hi
      rcases hi with h1 | h2
      · exact hw1.2.2 i h1
      · exact hw2.2.2 i h2
    refine ⟨hmem, ?_⟩
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hsum0 : ∑ i : Fin N_D, w i = 0 :=
      Finset.sum_eq_zero (fun i _ => hmem.2.2 i (by rw [hEmpty]; exact Finset.notMem_empty i))
    linarith [hw1.2.1]

  have hCarrDisj : ∀ {A B : Finset (GridVert m)},
      Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ¬ fc1kAdj m x y) →
      Disjoint (surf2Carrier N_D (tris_of A)) (surf2Carrier N_D (tris_of B)) := by
    intro A B hDisj hNoAdj
    refine Set.disjoint_left.mpr (fun w hwA hwB => ?_)
    rcases hwA with ⟨f₁, hf₁, hw1⟩
    rcases hwB with ⟨f₂, hf₂, hw2⟩
    rcases (hMemTrisOf A f₁).mp hf₁ with ⟨fl₁, hxA, rfl⟩
    rcases (hMemTrisOf B f₂).mp hf₂ with ⟨fl₂, hyB, rfl⟩
    obtain ⟨_, ⟨v, hv⟩⟩ := hSimpInter hw1 hw2
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    have hx_v : fl₁.1.1 ∈ fc1kSimpOf m v :=
      ((hFlagAnatomy fl₁).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 v hv1).1
    have hy_v : fl₂.1.1 ∈ fc1kSimpOf m v :=
      ((hFlagAnatomy fl₂).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 v hv2).1
    rcases Finset.mem_biUnion.mp (hSimpMem v) with ⟨t, _, hv_pow⟩
    have hv_sub : fc1kSimpOf m v ⊆ fc1kKuhnTri m t :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp hv_pow).2
    have hxy_ne : fl₁.1.1 ≠ fl₂.1.1 :=
      fun heq => Finset.disjoint_left.mp hDisj hxA (heq ▸ hyB)
    exact hNoAdj fl₁.1.1 hxA fl₂.1.1 hyB ⟨hxy_ne, t, hv_sub hx_v, hv_sub hy_v⟩

  have hCarrUnion : ∀ (A B : Finset (GridVert m)) (L : List (Finset (GridVert m)))
      (g : Finset (GridVert m) → Finset (GridVert m)),
      A = B ∪ L.foldr (fun X acc => g X ∪ acc) ∅ →
      surf2Carrier N_D (tris_of A) =
        surf2Carrier N_D (tris_of B) ∪ ⋃ X ∈ L, surf2Carrier N_D (tris_of (g X)) := by
    intro A B L g hA
    ext w
    simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, hMemTrisOf]
    constructor
    · rintro ⟨f, ⟨fl, hflA, rfl⟩, hw⟩
      rw [hA, Finset.mem_union, hMemFoldr L g] at hflA
      rcases hflA with hB | ⟨X, hXL, hX⟩
      · exact Or.inl ⟨fc1kFlagTri m fl, ⟨fl, hB, rfl⟩, hw⟩
      · exact Or.inr ⟨X, hXL, fc1kFlagTri m fl, ⟨fl, hX, rfl⟩, hw⟩
    · rintro (⟨f, ⟨fl, hB, rfl⟩, hw⟩ | ⟨X, hXL, f, ⟨fl, hX, rfl⟩, hw⟩)
      · refine ⟨fc1kFlagTri m fl, ⟨fl, ?_, rfl⟩, hw⟩
        rw [hA, Finset.mem_union]
        exact Or.inl hB
      · refine ⟨fc1kFlagTri m fl, ⟨fl, ?_, rfl⟩, hw⟩
        rw [hA, Finset.mem_union, hMemFoldr L g]
        exact Or.inr ⟨X, hXL, hX⟩

  have hPerimSub : ∀ {W : Finset (GridVert m)},
      (∀ b : GridVert m, isGridBdryVert m b → b ∈ W) →
      surf2BdryCarrier N_D (tris_of Finset.univ) ⊆ surf2Carrier N_D (tris_of W) := by
    intro W hW w hw
    rcases hw with ⟨E, hE_bdry, hwE⟩
    have hE_edges : E ∈ surf2Edges N_D (tris_of Finset.univ) :=
      (Finset.mem_filter.mp hE_bdry).1
    rcases (Finset.mem_filter.mp hE_edges).2.2 with ⟨f, hf_univ, hE_sub_f⟩
    rcases (hMemTrisOf Finset.univ f).mp hf_univ with ⟨fl, _, rfl⟩
    rcases (hPerimIff E).mp hE_bdry with ⟨v_u, v_e, u, e, he_perim, hu_e, hvu_s, _, rfl⟩
    have hu_bdry : isGridBdryVert m u := by
      rcases he_perim with ⟨ix, rfl | rfl⟩ | ⟨iy, rfl | rfl⟩
      · rcases Finset.mem_insert.mp hu_e with rfl | hu2
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [Finset.mem_singleton.mp hu2]; exact Or.inr (Or.inr (Or.inl rfl))
      · rcases Finset.mem_insert.mp hu_e with rfl | hu2
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Finset.mem_singleton.mp hu2]; exact Or.inr (Or.inr (Or.inr rfl))
      · rcases Finset.mem_insert.mp hu_e with rfl | hu2
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp hu2]; exact Or.inl rfl
      · rcases Finset.mem_insert.mp hu_e with rfl | hu2
        · exact Or.inr (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hu2]; exact Or.inr (Or.inl rfl)
    have hvu_f : v_u ∈ fc1kFlagTri m fl := hE_sub_f (Finset.mem_insert_self v_u {v_e})
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_prop⟩ := hFlagAnatomy fl
    have hfl_in_vu : fl.1.1 ∈ fc1kSimpOf m v_u := (hv_prop v_u hvu_f).1
    rw [hvu_s, Finset.mem_singleton] at hfl_in_vu
    have hfl_W : fl.1.1 ∈ W := hfl_in_vu ▸ hW u hu_bdry
    exact ⟨fc1kFlagTri m fl, (hMemTrisOf W _).mpr ⟨fl, hfl_W, rfl⟩, hSimpSub hE_sub_f hwE⟩

  have hMkDualFlag : ∀ {D : Finset (GridVert m)} {v_e v_t : Fin N_D}
      {x y : GridVert m} {t : FC1KKuhnTriIdx m},
      x ∈ D → x ≠ y →
      fc1kSimpOf m v_e = {x, y} →
      fc1kSimpOf m v_t = fc1kKuhnTri m t →
      ({x, y} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t →
      ∃ f ∈ tris_of D, ({v_e, v_t} : Finset (Fin N_D)) ⊆ f := by
    intro D v_e v_t x y t hxD hxy hve hvt hsub
    have hfl_mem : (x, ({x, y} : Finset (GridVert m)), fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_biUnion.mpr ⟨{x, y},
          Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hxy⟩,
          Finset.mem_image.mpr ⟨x, Finset.mem_insert_self x {y}, rfl⟩⟩⟩
    let fl : {q // q ∈ fc1kAllFlags m} := ⟨(x, {x, y}, fc1kKuhnTri m t), hfl_mem⟩
    obtain ⟨a, b, c, _, hft, _, hb_s, hc_s, _, _, _, _, _, _, _⟩ := hFlagAnatomy fl
    have hve_b : v_e = b := hSimpInj (hve.trans hb_s.symm)
    have hvt_c : v_t = c := hSimpInj (hvt.trans hc_s.symm)
    refine ⟨fc1kFlagTri m fl, (hMemTrisOf D _).mpr ⟨fl, hxD, rfl⟩, ?_⟩
    intro z hz
    rw [hft]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rw [hve_b]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
    · rw [Finset.mem_singleton.mp hz', hvt_c]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))

  have hBdrySub : ∀ {B D₁ D₂ : Finset (GridVert m)},
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      (∀ x ∈ B, ∀ y, y ∉ B → fc1kAdj m x y → x ∈ D₁ ∧ y ∈ D₂) →
      surf2BdryCarrier N_D (tris_of B) ⊆
        surf2Carrier N_D (tris_of D₁) ∩ surf2Carrier N_D (tris_of D₂) := by
    intro B D₁ D₂ hBInt hStep w hw
    rcases hw with ⟨E, hE, hwE⟩
    rcases (hDualIff B hBInt E).mp hE with ⟨v_e, v_t, x, y, t, hxB, hyB, hve, hvt, hsub, rfl⟩
    have hxy : x ≠ y := fun heq => hyB (heq ▸ hxB)
    have hadj : fc1kAdj m x y :=
      ⟨hxy, t, hsub (Finset.mem_insert_self x {y}),
       hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
    obtain ⟨hxD₁, hyD₂⟩ := hStep x hxB y hyB hadj
    obtain ⟨f₁, hf₁, hsub1⟩ := hMkDualFlag hxD₁ hxy hve hvt hsub
    have hve' : fc1kSimpOf m v_e = {y, x} := hve.trans (Finset.pair_comm x y)
    have hsub' : ({y, x} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t :=
      Finset.pair_comm x y ▸ hsub
    obtain ⟨f₂, hf₂, hsub2⟩ := hMkDualFlag hyD₂ hxy.symm hve' hvt hsub'
    exact ⟨⟨f₁, hf₁, hSimpSub hsub1 hwE⟩, ⟨f₂, hf₂, hSimpSub hsub2 hwE⟩⟩

  have hDualCut : ∀ {B C : Finset (GridVert m)},
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      Disjoint B C →
      (∀ x ∈ B, ∀ y, y ∉ B → fc1kAdj m x y → y ∈ C) →
      surf2Carrier N_D (tris_of B) ∩ surf2Carrier N_D (tris_of C) =
        surf2BdryCarrier N_D (tris_of B) := by
    intro B C hBInt hDisjBC hStep
    refine Set.Subset.antisymm ?_ (hBdrySub hBInt (fun x hx y hy hadj => ⟨hx, hStep x hx y hy hadj⟩))
    rintro w ⟨⟨f₁, hf₁, hw1⟩, ⟨f₂, hf₂, hw2⟩⟩
    rcases (hMemTrisOf B f₁).mp hf₁ with ⟨fl₁, hxB, rfl⟩
    rcases (hMemTrisOf C f₂).mp hf₂ with ⟨fl₂, hyC, rfl⟩
    obtain ⟨hw_int, hne_int⟩ := hSimpInter hw1 hw2
    have hyNotB : fl₂.1.1 ∉ B := Finset.disjoint_right.mp hDisjBC hyC
    have hxy : fl₁.1.1 ≠ fl₂.1.1 := fun heq => hyNotB (heq ▸ hxB)
    obtain ⟨a₁, b₁, c₁, t₁, hft₁, ha₁_s, hb₁_s, hc₁_s, hx_e₁, he₁_sub, hτ₁_eq,
      ha₁_c, hb₁_c, hc₁_c, _⟩ := hFlagAnatomy fl₁
    obtain ⟨a₂, b₂, c₂, t₂, hft₂, ha₂_s, hb₂_s, hc₂_s, hy_e₂, he₂_sub, hτ₂_eq,
      ha₂_c, hb₂_c, hc₂_c, _⟩ := hFlagAnatomy fl₂
    have ha₁_not_f₂ : a₁ ∉ fc1kFlagTri m fl₂ := by
      rw [hft₂]
      intro ha_mem
      rcases Finset.mem_insert.mp ha_mem with rfl | ha'
      · have hseq : ({fl₁.1.1} : Finset (GridVert m)) = {fl₂.1.1} := ha₁_s.symm.trans ha₂_s
        exact hxy (Finset.singleton_injective hseq)
      · rcases Finset.mem_insert.mp ha' with hab | hac
        · subst hab; omega
        · rw [Finset.mem_singleton.mp hac] at ha₁_c; omega
    have hIntSubBC : fc1kFlagTri m fl₁ ∩ fc1kFlagTri m fl₂ ⊆ {b₁, c₁} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      rw [hft₁] at hv1
      rcases Finset.mem_insert.mp hv1 with rfl | hvbc
      · exact absurd hv2 ha₁_not_f₂
      · exact hvbc
    by_cases hb_eq : b₁ = b₂
    · have he_eq : fl₁.1.2.1 = fl₂.1.2.1 := hb₁_s.symm.trans (hb_eq ▸ hb₂_s)
      have hy_e₁ : fl₂.1.1 ∈ fl₁.1.2.1 := he_eq.symm ▸ hy_e₂
      have hpair_sub : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)) ⊆ fl₁.1.2.1 := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_e₁
        · rw [Finset.mem_singleton.mp hz']; exact hy_e₁
      have he₁_pair : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)) = fl₁.1.2.1 :=
        Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hxy, ← hb₁_s]; omega)
      have hE_dual : IsFC1KDualBdryEdge m B {b₁, c₁} :=
        ⟨b₁, c₁, fl₁.1.1, fl₂.1.1, t₁, hxB, hyNotB,
         hb₁_s.trans he₁_pair.symm, hc₁_s.trans hτ₁_eq,
         he₁_pair.symm ▸ (hτ₁_eq ▸ he₁_sub), rfl⟩
      exact ⟨{b₁, c₁}, (hDualIff B hBInt {b₁, c₁}).mpr hE_dual, hSimpSub hIntSubBC hw_int⟩
    · have hb₁_not_f₂ : b₁ ∉ fc1kFlagTri m fl₂ := by
        rw [hft₂]
        intro hb_mem
        rcases Finset.mem_insert.mp hb_mem with hba | hb'
        · subst hba; omega
        · rcases Finset.mem_insert.mp hb' with hbb | hbc
          · exact hb_eq hbb
          · rw [Finset.mem_singleton.mp hbc] at hb₁_c; omega
      have hIntSubC : fc1kFlagTri m fl₁ ∩ fc1kFlagTri m fl₂ ⊆ {c₁} := by
        intro v hv
        have hvbc := hIntSubBC hv
        rcases Finset.mem_insert.mp hvbc with rfl | hvc
        · exact absurd (Finset.mem_inter.mp hv).2 hb₁_not_f₂
        · exact hvc
      obtain ⟨v₀, hv₀⟩ := hne_int
      have hv₀_eq : v₀ = c₁ := Finset.mem_singleton.mp (hIntSubC hv₀)
      have hc₁_f₂ : c₁ ∈ fc1kFlagTri m fl₂ := hv₀_eq ▸ (Finset.mem_inter.mp hv₀).2
      have hc_eq : c₁ = c₂ := by
        rw [hft₂] at hc₁_f₂
        rcases Finset.mem_insert.mp hc₁_f₂ with hca | hc'
        · subst hca; omega
        · rcases Finset.mem_insert.mp hc' with hcb | hcc
          · subst hcb; omega
          · exact Finset.mem_singleton.mp hcc
      have hτ_eq : fc1kKuhnTri m t₁ = fc1kKuhnTri m t₂ :=
        hτ₁_eq.symm.trans (hc₁_s.symm.trans ((hc_eq ▸ hc₂_s).trans hτ₂_eq))
      have hx_t₁ : fl₁.1.1 ∈ fc1kKuhnTri m t₁ := hτ₁_eq ▸ he₁_sub hx_e₁
      have hy_t₁ : fl₂.1.1 ∈ fc1kKuhnTri m t₁ := hτ_eq.symm ▸ (hτ₂_eq ▸ he₂_sub hy_e₂)
      have hxy_sub_t₁ : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_t₁
        · rw [Finset.mem_singleton.mp hz']; exact hy_t₁
      have hxy_simp : ({fl₁.1.1, fl₂.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t₁, Finset.mem_univ t₁,
          Finset.mem_erase.mpr ⟨Finset.insert_ne_empty _ _, Finset.mem_powerset.mpr hxy_sub_t₁⟩⟩
      let v_xy : Fin N_D := fc1kEquiv m ⟨{fl₁.1.1, fl₂.1.1}, hxy_simp⟩
      have hE_dual : IsFC1KDualBdryEdge m B {v_xy, c₁} :=
        ⟨v_xy, c₁, fl₁.1.1, fl₂.1.1, t₁, hxB, hyNotB,
         hSimpEquiv _ hxy_simp, hc₁_s.trans hτ₁_eq, hxy_sub_t₁, rfl⟩
      have hSubE : fc1kFlagTri m fl₁ ∩ fc1kFlagTri m fl₂ ⊆ {v_xy, c₁} :=
        Finset.Subset.trans hIntSubC (fun z hz => Finset.mem_insert_of_mem hz)
      exact ⟨{v_xy, c₁}, (hDualIff B hBInt {v_xy, c₁}).mpr hE_dual, hSimpSub hSubE hw_int⟩

  have hBdryDisj : ∀ {A B : Finset (GridVert m)},
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      A ⊆ B →
      (∀ x ∈ A, ∀ y, y ∉ B → ¬ fc1kAdj m x y) →
      Disjoint (surf2Carrier N_D (tris_of A)) (surf2BdryCarrier N_D (tris_of B)) := by
    intro A B hBInt hAB hNoExit
    refine Set.disjoint_left.mpr (fun w hwA hwB => ?_)
    rcases hwA with ⟨f₁, hf₁, hw1⟩
    rcases (hMemTrisOf A f₁).mp hf₁ with ⟨fl₁, hx₁A, rfl⟩
    rcases hwB with ⟨E, hE, hw2⟩
    rcases (hDualIff B hBInt E).mp hE with ⟨v_e, v_t, x₂, y₂, t, _, hy₂NotB, hve, hvt, hsub, rfl⟩
    obtain ⟨_, ⟨v, hv⟩⟩ := hSimpInter hw1 hw2
    rcases Finset.mem_inter.mp hv with ⟨hv_f₁, hv_E⟩
    have hx₁_v : fl₁.1.1 ∈ fc1kSimpOf m v :=
      ((hFlagAnatomy fl₁).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 v hv_f₁).1
    have hv_sub_t : fc1kSimpOf m v ⊆ fc1kKuhnTri m t := by
      rcases Finset.mem_insert.mp hv_E with rfl | hv_t
      · rw [hve]; exact hsub
      · rw [Finset.mem_singleton.mp hv_t, hvt]
    have hx₁_ne_y₂ : fl₁.1.1 ≠ y₂ := fun heq => hy₂NotB (heq ▸ hAB hx₁A)
    have hy₂_t : y₂ ∈ fc1kKuhnTri m t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
    exact hNoExit fl₁.1.1 hx₁A y₂ hy₂NotB ⟨hx₁_ne_y₂, t, hv_sub_t hx₁_v, hy₂_t⟩

  have hLamInt0 : ∀ {U : Finset (GridVert m)},
      (∀ u ∈ U, ¬ isGridBdryVert m u) →
      ∀ w ∈ surf2Carrier N_D (fc1kTrisIntOf m U), lam_bdry U w = 0 := by
    intro U hUInt w hw
    rcases hw with ⟨f, hf, hwf⟩
    rcases (hMemTrisInt U f).mp hf with ⟨fl, ⟨_, hτU⟩, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_prop⟩ := hFlagAnatomy fl
    unfold lam_bdry fc1kLamBdry
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rcases (Finset.mem_filter.mp hv).2 with ⟨E, hE, hvE⟩
    rcases (hDualIff U hUInt E).mp hE with ⟨v_e, v_t, x, y, t, _, hyNotU, hve, hvt, hsub, rfl⟩
    have hy_in_v : y ∈ fc1kSimpOf m v := by
      rcases Finset.mem_insert.mp hvE with rfl | hvt'
      · rw [hve]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      · rw [Finset.mem_singleton.mp hvt', hvt]
        exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hv_not_f : v ∉ fc1kFlagTri m fl :=
      fun hvf => hyNotU (hτU ((hv_prop v hvf).2 hy_in_v))
    exact hwf.2.2 v hv_not_f

  have hLamBdry1 : ∀ {U B : Finset (GridVert m)},
      (∀ u ∈ U, ¬ isGridBdryVert m u) →
      (∀ u ∈ B, ¬ isGridBdryVert m u) →
      (∀ x ∈ B, ∀ y, y ∉ B → fc1kAdj m x y → (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)) →
      ∀ w ∈ surf2BdryCarrier N_D (tris_of B), lam_bdry U w = 1 := by
    intro U B hUInt hBInt hSide w hw
    rcases hw with ⟨E, hEB, hwE⟩
    rcases (hDualIff B hBInt E).mp hEB with ⟨v_e, v_t, x, y, t, hxB, hyNotB, hve, hvt, hsub, rfl⟩
    have hxy : x ≠ y := fun heq => hyNotB (heq ▸ hxB)
    have hadj : fc1kAdj m x y :=
      ⟨hxy, t, hsub (Finset.mem_insert_self x {y}),
       hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
    have hEU : ({v_e, v_t} : Finset (Fin N_D)) ∈ surf2BdryEdges N_D (tris_of U) := by
      rw [hDualIff U hUInt]
      rcases hSide x hxB y hyNotB hadj with ⟨hxU, hyNotU⟩ | ⟨hyU, hxNotU⟩
      · exact ⟨v_e, v_t, x, y, t, hxU, hyNotU, hve, hvt, hsub, rfl⟩
      · exact ⟨v_e, v_t, y, x, t, hyU, hxNotU,
          hve.trans (Finset.pair_comm x y), hvt, Finset.pair_comm x y ▸ hsub, rfl⟩
    unfold lam_bdry fc1kLamBdry
    let bdryV := (Finset.univ : Finset (Fin N_D)).filter
      (fun v => ∃ e ∈ surf2BdryEdges N_D (tris_of U), v ∈ e)
    have hSubBdryV : ({v_e, v_t} : Finset (Fin N_D)) ⊆ bdryV :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, {v_e, v_t}, hEU, hv⟩
    have hSumEq : ∑ v ∈ bdryV, w v = ∑ v ∈ Finset.univ, w v :=
      Finset.sum_subset (Finset.subset_univ bdryV)
        (fun v _ hv => hwE.2.2 v (fun hvE => hv (hSubBdryV hvE)))
    exact hSumEq.trans hwE.2.1

  
  
  
  refine ⟨hCompsNodup Deep, hCompsNe, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨hUNe, hUSubDeep, hUSubFill, _, _, hFillInt, _⟩ := hUProps U hU
    exact ⟨hUNe, hUSubDeep, hUSubFill, hFillInt⟩
  · refine ⟨hWextDisjDeep, ?_, ?_, hPerimSub hBdryInWext,
      hCarrUnion Finset.univ W_ext M_top filled_of hUnivUnionTop⟩
    · intro i j hij
      obtain ⟨hDisj_ij, hNoAdj_ij⟩ := hMTopPair i j hij
      exact hCarrDisj hDisj_ij hNoAdj_ij
    · intro U hU
      have hUComps : U ∈ comps := (hMemMTop.mp hU).1
      obtain ⟨hDisjUW, hStepUW⟩ := hMTopCut U hU
      exact hDualCut (hUProps U hUComps).2.2.2.2.2.1 hDisjUW hStepUW
  · intro U hU
    obtain ⟨_, hUSubDeep, _, _, _, hFillInt, hExitFill, hFillBicomp,
      hHsNodup, hFillFoldr, hHsPair, hPerH⟩ := hUProps U hU
    have hUInt : ∀ u ∈ U, ¬ isGridBdryVert m u := fun u hu => hDeepInt u (hUSubDeep hu)
    refine ⟨hFillBicomp, ?_, hHsNodup, ?_, ?_, ?_,
      hLamInt0 hUInt, ?_, ?_⟩
    · refine hBdrySub hFillInt (fun x hx y hy hadj => ?_)
      obtain ⟨hxU, hyNotDeep⟩ := hExitFill x hx y hy hadj
      exact ⟨hxU, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNotDeep⟩⟩
    · intro i j hij
      obtain ⟨hDisj_ij, hNoAdj_ij⟩ := hHsPair i j hij
      exact hCarrDisj hDisj_ij hNoAdj_ij
    · exact hCarrUnion (filled_of U) U (holes_of U) (fun H => H) hFillFoldr
    · intro H hH
      obtain ⟨hHSubDiff, hExitHole, hHBicomp⟩ := hPerH H hH
      obtain ⟨hMHCard, hWHDisjDeep, hHUnion, hMHPair, hMHCut, hHBdryCollar⟩ :=
        hHoleStrata U hU H hH
      have hDisjHU : Disjoint H U :=
        Finset.disjoint_left.mpr (fun z hzH hzU => (Finset.mem_sdiff.mp (hHSubDiff hzH)).2 hzU)
      have hHSubFill : H ⊆ filled_of U :=
        Finset.Subset.trans hHSubDiff Finset.sdiff_subset
      refine ⟨hHBicomp, ?_, ?_,
        fun U' hU' => (hMHCard U' hU').2,
        hWHDisjDeep, ?_, ?_, ?_, ?_⟩
      · rw [Set.inter_comm]
        exact hDualCut hHBicomp.2.1 hDisjHU hExitHole
      · refine hBdryDisj hFillInt hHSubFill (fun x hxH y hyNotF hadj => ?_)
        exact (Finset.mem_sdiff.mp (hHSubDiff hxH)).2 (hExitFill x (hHSubFill hxH) y hyNotF hadj).1
      · intro i j hij
        obtain ⟨hDisj_ij, hNoAdj_ij⟩ := hMHPair i j hij
        exact hCarrDisj hDisj_ij hNoAdj_ij
      · intro U' hU'
        have hU'Comps : U' ∈ comps := (hMHCard U' hU').1
        obtain ⟨hDisjU'W, hStepU'W⟩ := hMHCut U' hU'
        exact hDualCut (hUProps U' hU'Comps).2.2.2.2.2.1 hDisjU'W hStepU'W
      · exact Set.Subset.trans (hBdrySub hHBicomp.2.1 hHBdryCollar) Set.inter_subset_left
      · exact hCarrUnion H _ _ filled_of hHUnion
    · refine hLamBdry1 hUInt hFillInt (fun x hx y hy hadj => ?_)
      obtain ⟨hxU, hyNotDeep⟩ := hExitFill x hx y hy hadj
      exact Or.inl ⟨hxU, fun hyU => hyNotDeep (hUSubDeep hyU)⟩
    · intro H hH
      obtain ⟨hHSubDiff, hExitHole, hHBicomp⟩ := hPerH H hH
      refine hLamBdry1 hUInt hHBicomp.2.1 (fun x hxH y hyNotH hadj => ?_)
      exact Or.inr ⟨hExitHole x hxH y hyNotH hadj, (Finset.mem_sdiff.mp (hHSubDiff hxH)).2⟩


theorem fc1sc_kuhn_sd1_filled_disk_and_laminar_spec : (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    ∀ (m : ℕ) (Deep : Finset (GridVert m)),
      2 ≤ m →
      (∀ u ∈ Deep, ¬ isGridBdryVert m u) →
      ∃ (N_D : ℕ)
        (geom_D : (Fin N_D → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (cyc_of : Finset (GridVert m) → List (Fin N_D))
        (comps : List (Finset (GridVert m)))
        (filled_of : Finset (GridVert m) → Finset (GridVert m))
        (holes_of : Finset (GridVert m) → List (Finset (GridVert m)))
        (tris_int_of tris_col_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (lam_bdry : Finset (GridVert m) → (Fin N_D → ℝ) → ℝ),
        FC1SCKuhnSd1LaminarSpec m Deep N_D geom_D tris_of cyc_of
          comps filled_of holes_of tris_int_of tris_col_of lam_bdry :=
by
  intro hDiskHom m Deep hm hDeepInt
  obtain ⟨hDiskAll, hPerimIff⟩ := fc1k_full_sd1_comb_disk2 m hm
  have hBound : Surf2DiskF2BoundingAndLinkConst (fc1kND m) (fc1kTrisOf m Finset.univ) :=
    (hDiskHom (fc1kND m) (fc1kTrisOf m Finset.univ) hDiskAll).1
  obtain ⟨hDualIff, hSubDisk⟩ :=
    fc1k_dual_star_bicomplement_disk2 m hm hDiskAll hPerimIff hBound
      (pecs_two_regular_graph_cycle_walk (fc1kND m))
  obtain ⟨hInjGeom, hImgSq, hImgBdry, hAllA, hGeomU⟩ :=
    fc1k_geom_square_and_collar_spec m hm hPerimIff
  obtain ⟨hCompsNodup, hCompsNe, hCompsBasic, hTopSpec, hPerU⟩ :=
    fc1k_laminar_poset_and_carrier_cuts m Deep hm hDeepInt hPerimIff hDualIff
  refine ⟨fc1kND m, fc1kGeomD m, fc1kTrisOf m, fc1kCycOf m, fc1kCompsOf m Deep,
    fc1kFilledOf m, fc1kHolesOf m, fc1kTrisIntOf m, fc1kTrisColOf m, fc1kLamBdry m,
    hInjGeom, hImgSq, hImgBdry, hAllA, hCompsNodup, hCompsNe, hCompsBasic, hTopSpec, ?_⟩
  intro U hU
  obtain ⟨⟨hFillNe, hFillInt, hFillConn, hFillComplConn⟩,
    hFillBdrySub, hHsNodup, hHsDisj, hFillUnion, hPerH,
    hLamInt0, hLamFill1, hLamHole1⟩ := hPerU U hU
  obtain ⟨hCompInt, hCompCol, hUUnion, hContLam, hLamIcc, hColProx⟩ := hGeomU Deep U hU
  obtain ⟨hFillDisk, hFillCyc⟩ :=
    hSubDisk (fc1kFilledOf m U) hFillNe hFillInt hFillConn hFillComplConn
  refine ⟨hFillDisk, hFillCyc, hFillBdrySub, hHsNodup, hHsDisj, hFillUnion, ?_,
    hCompInt, hCompCol, hUUnion, hContLam, hLamIcc, hLamInt0, hLamFill1, hLamHole1, hColProx⟩
  intro H hH
  obtain ⟨⟨hHNe, hHInt, hHConn, hHComplConn⟩,
    hHInter, hHDisjFillBdry, hMHCardLt, hWHDisjDeep, hMHDisj, hMHCut, hHBdrySub, hHUnion⟩ :=
    hPerH H hH
  obtain ⟨hHDisk, hHCyc⟩ := hSubDisk H hHNe hHInt hHConn hHComplConn
  exact ⟨hHDisk, hHCyc, hHInter, hHDisjFillBdry, hMHCardLt, hWHDisjDeep, hMHDisj,
    hMHCut, hHBdrySub, hHUnion⟩


theorem clopen_component_and_pl_bdry_local_connectivity : ∀ (M : Set R3) (cells_M : List PolyCell3) (γ₀ : ℝ → R3),
      IsCompact M →
      IsPolyCellPartition M cells_M →
      IsPLManifoldWithBdry3 M →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (M \ interior M) →
      IsNullhomotopicLoopIn M γ₀ →
      ∃ (M₀ : Set R3) (cells_M₀ : List PolyCell3),
        M₀ ⊆ M ∧
        IsCompact M₀ ∧
        IsPreconnected M₀ ∧
        IsPolyCellPartition M₀ cells_M₀ ∧
        M₀ \ interior M₀ = M₀ ∩ (M \ interior M) ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (M₀ \ interior M₀) ∧
        IsNullhomotopicLoopIn M₀ γ₀ ∧
        (∀ y ∈ M₀ \ interior M₀, ∀ ρ : ℝ, 0 < ρ →
          ∃ V : Set R3,
            IsOpen V ∧
            y ∈ V ∧
            V ⊆ Metric.ball y ρ ∧
            (V ∩ interior M₀).Nonempty ∧
            IsPreconnected (V ∩ interior M₀) ∧
            (V \ M₀).Nonempty ∧
            IsPreconnected (V \ M₀)) ∧
        (∀ (W : Set R3) (lines : List (R3 × R3)),
          IsOpen W →
          IsPreconnected W →
          IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2})) :=
by
  classical
  intro M cells_M γ₀ hComp_M hPart_M hMan_M _hCont_γ hMaps_bdry hNull_M
  
  
  
  have hClosedCell : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
    intro C
    have hEq : polyCellSet C =
        ⋂ i : Fin C.length, {x : R3 | inner ℝ (C[i.val]'i.isLt).1 x ≤ (C[i.val]'i.isLt).2} := by
      ext x
      simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_iInter, List.mem_iff_getElem]
      constructor
      · intro h i
        exact h (C[i.val]'i.isLt) ⟨i.val, i.isLt, rfl⟩
      · rintro h p ⟨i, hi, rfl⟩
        exact h ⟨i, hi⟩
    rw [hEq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hConvCell : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
    intro C x hx y hy a b ha hb hab p hp
    change inner ℝ p.1 (a • x + b • y) ≤ p.2
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  
  
  
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγ0_M : γ₀ 0 ∈ M := (hMaps_bdry h0_mem).1
  have hγ0_ex : ∃ H ∈ cells_M, γ₀ 0 ∈ polyCellSet H := by
    rw [hPart_M.2.2] at hγ0_M
    exact hγ0_M
  obtain ⟨H₀, hH₀_mem, hγ0_H₀⟩ := hγ0_ex
  obtain ⟨n₀, hn₀, rfl⟩ := List.mem_iff_getElem.mp hH₀_mem
  let i₀ : Fin cells_M.length := ⟨n₀, hn₀⟩
  let P : Fin cells_M.length → Set R3 := fun j => polyCellSet (cells_M[j.val]'j.isLt)
  have hγ0_P : γ₀ 0 ∈ P i₀ := hγ0_H₀
  let adj : Fin cells_M.length → Fin cells_M.length → Prop :=
    fun i j => (P i ∩ P j).Nonempty
  let S₀ : Finset (Fin cells_M.length) :=
    Finset.univ.filter (fun j => Relation.ReflTransGen adj i₀ j)
  let idxList₀ : List (Fin cells_M.length) :=
    (List.finRange cells_M.length).filter (fun j => decide (j ∈ S₀))
  let cells_M₀ : List PolyCell3 :=
    idxList₀.map (fun j => cells_M[j.val]'j.isLt)
  let M₀ : Set R3 := {x : R3 | ∃ H ∈ cells_M₀, x ∈ polyCellSet H}
  let M₁ : Set R3 := ⋃ j ∈ Finset.univ \ S₀, P j
  have hi₀_S₀ : i₀ ∈ S₀ := by
    simp [S₀, Relation.ReflTransGen.refl]
  have hM₀_iff : ∀ x : R3, x ∈ M₀ ↔ ∃ j ∈ S₀, x ∈ P j := by
    intro x
    simp only [M₀, cells_M₀, idxList₀, Set.mem_ofPred_eq, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
      exact ⟨j, hj, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨cells_M[j.val]'j.isLt, ⟨j, hj, rfl⟩, hx⟩
  have hM₀_eq_biUnion : M₀ = ⋃ j ∈ S₀, P j := by
    ext x
    simp [hM₀_iff]
  have hP_sub_M₀ : ∀ {j : Fin cells_M.length}, j ∈ S₀ → P j ⊆ M₀ := by
    intro j hj x hx
    exact (hM₀_iff x).mpr ⟨j, hj, hx⟩
  have hM_union : M = M₀ ∪ M₁ := by
    ext x
    constructor
    · intro hx
      rw [hPart_M.2.2] at hx
      rcases hx with ⟨H, hH, hxH⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hH
      let jk : Fin cells_M.length := ⟨k, hk⟩
      by_cases hjk : jk ∈ S₀
      · exact Or.inl ((hM₀_iff x).mpr ⟨jk, hjk, hxH⟩)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ jk, hjk⟩) hxH)
    · rintro (hx₀ | hx₁)
      · rcases (hM₀_iff x).mp hx₀ with ⟨j, _, hxj⟩
        rw [hPart_M.2.2]
        exact ⟨cells_M[j.val]'j.isLt, List.getElem_mem _, hxj⟩
      · rcases Set.mem_iUnion₂.mp hx₁ with ⟨j, _, hxj⟩
        rw [hPart_M.2.2]
        exact ⟨cells_M[j.val]'j.isLt, List.getElem_mem _, hxj⟩
  have hM₀_sub : M₀ ⊆ M := by
    rw [hM_union]
    exact Set.subset_union_left
  have hDisj_M₀_M₁ : Disjoint M₀ M₁ := by
    rw [Set.disjoint_left]
    intro x hx₀ hx₁
    rcases (hM₀_iff x).mp hx₀ with ⟨j, hj, hxj⟩
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨k, hk, hxk⟩
    have hj_reach : Relation.ReflTransGen adj i₀ j := (Finset.mem_filter.mp hj).2
    have hk_not : k ∉ S₀ := (Finset.mem_sdiff.mp hk).2
    have hk_reach : Relation.ReflTransGen adj i₀ k :=
      Relation.ReflTransGen.tail hj_reach ⟨x, hxj, hxk⟩
    exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_reach⟩)
  have hClosed_M₀ : IsClosed M₀ := by
    rw [hM₀_eq_biUnion]
    exact S₀.finite_toSet.isClosed_biUnion fun j _ => hClosedCell _
  have hClosed_M₁ : IsClosed M₁ :=
    (Finset.univ \ S₀).finite_toSet.isClosed_biUnion fun j _ => hClosedCell _
  have hComp_M₀ : IsCompact M₀ :=
    hComp_M.of_isClosed_subset hClosed_M₀ hM₀_sub
  let U₀ : Set R3 := M₁ᶜ
  let U₁ : Set R3 := M₀ᶜ
  have hOpen_U₀ : IsOpen U₀ := hClosed_M₁.isOpen_compl
  have hOpen_U₁ : IsOpen U₁ := hClosed_M₀.isOpen_compl
  have hM₀_U₀ : M₀ ⊆ U₀ :=
    fun x hx₀ hx₁ => Set.disjoint_left.mp hDisj_M₀_M₁ hx₀ hx₁
  have hInter_U₀ : M ∩ U₀ = M₀ := by
    ext x
    constructor
    · rintro ⟨hxM, hxU₀⟩
      rw [hM_union] at hxM
      exact hxM.resolve_right hxU₀
    · intro hx₀
      exact ⟨hM₀_sub hx₀, hM₀_U₀ hx₀⟩
  have hReachPre : ∀ {j : Fin cells_M.length}, Relation.ReflTransGen adj i₀ j →
      ∃ T : Set R3, T ⊆ M₀ ∧ IsPreconnected T ∧ γ₀ 0 ∈ T ∧ P j ⊆ T := by
    intro j h_ij
    induction h_ij with
    | refl =>
      exact ⟨P i₀, hP_sub_M₀ hi₀_S₀, (hConvCell _).isPreconnected, hγ0_P, Set.Subset.rfl⟩
    | @tail b c h_ib hadj ih =>
      have hc_S₀ : c ∈ S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, Relation.ReflTransGen.tail h_ib hadj⟩
      obtain ⟨T, hT_sub, hT_pre, hγ_T, hPb_T⟩ := ih
      obtain ⟨z, hz_b, hz_c⟩ := hadj
      refine ⟨T ∪ P c, Set.union_subset hT_sub (hP_sub_M₀ hc_S₀), ?_,
        Or.inl hγ_T, Set.subset_union_right⟩
      exact hT_pre.union z (hPb_T hz_b) hz_c (hConvCell _).isPreconnected
  have hPre_M₀ : IsPreconnected M₀ := by
    intro A B hOpenA hOpenB hSubAB ⟨a, haM₀, haA⟩ ⟨b, hbM₀, hbB⟩
    rcases (hM₀_iff a).mp haM₀ with ⟨ja, hja, ha_P⟩
    rcases (hM₀_iff b).mp hbM₀ with ⟨jb, hjb, hb_P⟩
    obtain ⟨Ta, hTa_sub, hTa_pre, hγ_Ta, hPja_Ta⟩ := hReachPre (Finset.mem_filter.mp hja).2
    obtain ⟨Tb, hTb_sub, hTb_pre, hγ_Tb, hPjb_Tb⟩ := hReachPre (Finset.mem_filter.mp hjb).2
    have hTab_pre : IsPreconnected (Ta ∪ Tb) :=
      hTa_pre.union (γ₀ 0) hγ_Ta hγ_Tb hTb_pre
    have hTab_sub : Ta ∪ Tb ⊆ M₀ := Set.union_subset hTa_sub hTb_sub
    obtain ⟨w, hw_Tab, hw_AB⟩ := hTab_pre A B hOpenA hOpenB
      (Set.Subset.trans hTab_sub hSubAB)
      ⟨a, Or.inl (hPja_Ta ha_P), haA⟩
      ⟨b, Or.inr (hPjb_Tb hb_P), hbB⟩
    exact ⟨w, hTab_sub hw_Tab, hw_AB⟩
  have hNodup_idx : idxList₀.Nodup :=
    (List.nodup_finRange cells_M.length).filter _
  have hPart_M₀ : IsPolyCellPartition M₀ cells_M₀ := by
    refine ⟨?_, ?_, rfl⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨j, _, rfl⟩
      exact hPart_M.1 _ (List.getElem_mem _)
    · intro a b hab
      have ha_lt : a.val < idxList₀.length := by simpa [cells_M₀] using a.isLt
      have hb_lt : b.val < idxList₀.length := by simpa [cells_M₀] using b.isLt
      let ja : Fin cells_M.length := idxList₀[a.val]'ha_lt
      let jb : Fin cells_M.length := idxList₀[b.val]'hb_lt
      have hne_j : ja ≠ jb := by
        intro hEq
        have hval : a.val = b.val := (hNodup_idx.getElem_inj_iff).mp hEq
        exact hab (Fin.ext hval)
      change Disjoint (interior (polyCellSet (cells_M₀[a.val]'a.isLt)))
        (interior (polyCellSet (cells_M₀[b.val]'b.isLt)))
      simp only [cells_M₀, List.getElem_map]
      exact hPart_M.2.1 ja jb hne_j
  obtain ⟨H_hom, hCont_H, hMaps_H, hEnd_H, hPer_H⟩ := hNull_M
  let I_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let S_H : Set R3 := H_hom '' I_sq
  have hPre_SH : IsPreconnected S_H :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image H_hom hCont_H
  have hSH_M : S_H ⊆ M := by
    rintro y ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact hMaps_H s hs t ht
  have hSH_union : S_H ⊆ U₀ ∪ U₁ := by
    intro y hy
    have hyM : y ∈ M := hSH_M hy
    rw [hM_union] at hyM
    rcases hyM with hy₀ | hy₁
    · exact Or.inl (hM₀_U₀ hy₀)
    · exact Or.inr fun hy₀ => Set.disjoint_left.mp hDisj_M₀_M₁ hy₀ hy₁
  have hSH_no_both : ∀ y ∈ S_H, ¬ (y ∈ U₀ ∧ y ∈ U₁) := by
    intro y hy ⟨hyU₀, hyU₁⟩
    have hyM : y ∈ M := hSH_M hy
    rw [hM_union] at hyM
    rcases hyM with hy₀ | hy₁
    · exact hyU₁ hy₀
    · exact hyU₀ hy₁
  have hγ0_SH : γ₀ 0 ∈ S_H := by
    refine ⟨(0, 0), ⟨h0_mem, h0_mem⟩, ?_⟩
    exact (hEnd_H 0 h0_mem).1
  have hγ0_M₀ : γ₀ 0 ∈ M₀ := hP_sub_M₀ hi₀_S₀ hγ0_P
  have hSH_sub_U₀ : S_H ⊆ U₀ := by
    intro y hy
    by_contra hy_not_U₀
    have hy_U₁ : y ∈ U₁ := (hSH_union hy).resolve_left hy_not_U₀
    obtain ⟨z, hz_SH, hz_both⟩ := hPre_SH U₀ U₁ hOpen_U₀ hOpen_U₁ hSH_union
      ⟨γ₀ 0, hγ0_SH, hM₀_U₀ hγ0_M₀⟩ ⟨y, hy, hy_U₁⟩
    exact hSH_no_both z hz_SH hz_both
  have hSH_sub_M₀ : S_H ⊆ M₀ := by
    intro y hy
    rw [← hInter_U₀]
    exact ⟨hSH_M hy, hSH_sub_U₀ hy⟩
  have hNull_M₀ : IsNullhomotopicLoopIn M₀ γ₀ := by
    refine ⟨H_hom, hCont_H, ?_, hEnd_H, hPer_H⟩
    intro s hs t ht
    exact hSH_sub_M₀ ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hInt_M₀ : interior M₀ = M₀ ∩ interior M := by
    calc interior M₀
        = interior (M ∩ U₀) := by rw [← hInter_U₀]
      _ = interior M ∩ interior U₀ := interior_inter
      _ = interior M ∩ U₀ := by rw [hOpen_U₀.interior_eq]
      _ = (M ∩ U₀) ∩ interior M := by
          ext x
          constructor
          · rintro ⟨hxInt, hxU₀⟩
            exact ⟨⟨interior_subset hxInt, hxU₀⟩, hxInt⟩
          · rintro ⟨⟨_, hxU₀⟩, hxInt⟩
            exact ⟨hxInt, hxU₀⟩
      _ = M₀ ∩ interior M := by rw [hInter_U₀]
  have hBdry_M₀ : M₀ \ interior M₀ = M₀ ∩ (M \ interior M) := by
    rw [hInt_M₀]
    ext x
    constructor
    · rintro ⟨hxM₀, hxNot⟩
      exact ⟨hxM₀, hM₀_sub hxM₀, fun hxInt => hxNot ⟨hxM₀, hxInt⟩⟩
    · rintro ⟨hxM₀, _, hxNotInt⟩
      exact ⟨hxM₀, fun h => hxNotInt h.2⟩
  have hMaps_γ_M₀ : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (M₀ \ interior M₀) := by
    intro t ht
    rw [hBdry_M₀]
    refine ⟨?_, hMaps_bdry ht⟩
    have hEq : H_hom (0, t) = γ₀ t := (hEnd_H t ht).1
    rw [← hEq]
    exact hSH_sub_M₀ ⟨(0, t), ⟨h0_mem, ht⟩, rfl⟩

  
  
  
  have hClosedBallAvoid : ∀ (planes : List (R3 × ℝ)),
      (∀ p ∈ planes, p.1 ≠ 0) →
      ∀ (c : R3) (ρ : ℝ), 0 < ρ →
        ∃ (c' : R3) (ρ' : ℝ),
          0 < ρ' ∧
          Metric.closedBall c' ρ' ⊆ Metric.closedBall c ρ ∧
          ∀ p ∈ planes, ∀ x ∈ Metric.closedBall c' ρ', inner ℝ p.1 x ≠ p.2 := by
    intro planes
    induction planes with
    | nil =>
      intro _ c ρ hρ
      exact ⟨c, ρ, hρ, Set.Subset.rfl, by simp⟩
    | cons p rest ih =>
      intro hne_all c ρ hρ
      have hp_ne : p.1 ≠ 0 := hne_all p List.mem_cons_self
      have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
      have hp_step : ∃ (c₁ : R3) (ρ₁ : ℝ),
          0 < ρ₁ ∧
          Metric.closedBall c₁ ρ₁ ⊆ Metric.closedBall c ρ ∧
          ∀ x ∈ Metric.closedBall c₁ ρ₁, inner ℝ p.1 x ≠ p.2 := by
        by_cases hval : inner ℝ p.1 c = p.2
        · let s : ℝ := ρ / (2 * ‖p.1‖)
          let c₁ : R3 := c + s • p.1
          let ρ₁ : ℝ := ρ / 4
          have hs_pos : 0 < s := div_pos hρ (by linarith)
          have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
          refine ⟨c₁, ρ₁, hρ₁_pos, ?_, ?_⟩
          · intro x hx
            rw [Metric.mem_closedBall] at hx ⊢
            dsimp [ρ₁] at hx
            have hc₁_dist : dist c₁ c = ρ / 2 := by
              rw [dist_eq_norm, show c₁ - c = s • p.1 by dsimp [c₁]; abel,
                norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
              dsimp [s]
              field_simp [ne_of_gt hp_pos]
            linarith [dist_triangle x c₁ c]
          · intro x hx
            have hx_norm : ‖x - c₁‖ ≤ ρ / 4 := by
              simpa [Metric.mem_closedBall, dist_eq_norm, ρ₁] using hx
            have hc₁_in : inner ℝ p.1 c₁ = p.2 + (ρ / 2) * ‖p.1‖ := by
              dsimp [c₁, s]
              rw [inner_add_right, inner_smul_right, hval, real_inner_self_eq_norm_sq]
              field_simp [ne_of_gt hp_pos]
            have hdiff : |inner ℝ p.1 x - inner ℝ p.1 c₁| ≤ (ρ / 4) * ‖p.1‖ := by
              rw [← inner_sub_right]
              calc |inner ℝ p.1 (x - c₁)|
                  ≤ ‖p.1‖ * ‖x - c₁‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖p.1‖ * (ρ / 4) := mul_le_mul_of_nonneg_left hx_norm (le_of_lt hp_pos)
                _ = (ρ / 4) * ‖p.1‖ := by ring
            have hlo : -(ρ / 4) * ‖p.1‖ ≤ inner ℝ p.1 x - inner ℝ p.1 c₁ := by
              linarith [(abs_le.mp hdiff).1]
            have hgt : p.2 < inner ℝ p.1 x := by
              have hprod_pos : 0 < (ρ / 4) * ‖p.1‖ := mul_pos (by linarith) hp_pos
              linarith
            exact ne_of_gt hgt
        · let d : ℝ := |inner ℝ p.1 c - p.2|
          have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hval)
          let ρ₁ : ℝ := min ρ (d / (2 * ‖p.1‖))
          have hρ₁_pos : 0 < ρ₁ := lt_min hρ (div_pos hd_pos (by linarith))
          refine ⟨c, ρ₁, hρ₁_pos, Metric.closedBall_subset_closedBall (min_le_left _ _), ?_⟩
          intro x hx hEq
          have hx1 : ‖x - c‖ ≤ ρ₁ := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hx
            exact hx
          have hx_norm : ‖x - c‖ ≤ d / (2 * ‖p.1‖) := le_trans hx1 (min_le_right _ _)
          have hdiff : |inner ℝ p.1 x - inner ℝ p.1 c| ≤ d / 2 := by
            rw [← inner_sub_right]
            calc |inner ℝ p.1 (x - c)|
                ≤ ‖p.1‖ * ‖x - c‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖p.1‖ * (d / (2 * ‖p.1‖)) :=
                  mul_le_mul_of_nonneg_left hx_norm (le_of_lt hp_pos)
              _ = d / 2 := by field_simp [ne_of_gt hp_pos]
          have hEq_d : |inner ℝ p.1 x - inner ℝ p.1 c| = d := by
            rw [hEq, abs_sub_comm]
          linarith
      obtain ⟨c₁, ρ₁, hρ₁, hSub₁, hAvoid_p⟩ := hp_step
      obtain ⟨c', ρ', hρ', hSub', hAvoid_rest⟩ :=
        ih (fun q hq => hne_all q (List.mem_cons_of_mem p hq)) c₁ ρ₁ hρ₁
      refine ⟨c', ρ', hρ', Set.Subset.trans hSub' hSub₁, ?_⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hAvoid_p x (hSub' hx)
      · exact hAvoid_rest q hq_rest x hx
  have hAvoidPlanes : ∀ (planes : List (R3 × ℝ)),
      (∀ p ∈ planes, p.1 ≠ 0) →
      ∀ (c : R3) (r : ℝ), 0 < r →
        ∃ w ∈ Metric.ball c r, ∀ p ∈ planes, inner ℝ p.1 w ≠ p.2 := by
    intro planes hne c r hr
    obtain ⟨c', ρ', hρ', hSub, hAvoid⟩ := hClosedBallAvoid planes hne c (r / 2) (by linarith)
    have hc'_mem : c' ∈ Metric.closedBall c' ρ' := Metric.mem_closedBall_self (le_of_lt hρ')
    have hc'_ball : c' ∈ Metric.ball c r :=
      Metric.closedBall_subset_ball (by linarith) (hSub hc'_mem)
    exact ⟨c', hc'_ball, fun p hp => hAvoid p hp c' hc'_mem⟩
  have hCrossTriple : ∀ a b c : R3,
      crossR3 (crossR3 a b) c = (inner ℝ a c) • b - (inner ℝ b c) • a := by
    intro a b c
    ext i
    fin_cases i <;>
      simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three] <;>
      ring
  have hInnerCrossLeft : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
    intro a b
    simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hInnerCrossRight : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
    intro a b
    simp [crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  let perpVec : R3 → R3 := fun d =>
    if d 0 = 0 ∧ d 1 = 0 then BraidClosure.mkR3 1 0 0
    else BraidClosure.mkR3 (-d 1) (d 0) 0
  have hPerpNe : ∀ d : R3, perpVec d ≠ 0 := by
    intro d h0
    dsimp [perpVec] at h0
    split_ifs at h0 with hd01
    · have hval : (BraidClosure.mkR3 1 0 0 : R3) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
      simp [BraidClosure.mkR3] at hval
    · have hv0 : (BraidClosure.mkR3 (-d 1) (d 0) 0 : R3) 0 = (0 : R3) 0 :=
        congrArg (fun v : R3 => v 0) h0
      have hv1 : (BraidClosure.mkR3 (-d 1) (d 0) 0 : R3) 1 = (0 : R3) 1 :=
        congrArg (fun v : R3 => v 1) h0
      simp [BraidClosure.mkR3] at hv0 hv1
      exact hd01 ⟨hv1, hv0⟩
  have hPerpOrth : ∀ d : R3, inner ℝ (perpVec d) d = 0 := by
    intro d
    dsimp [perpVec]
    split_ifs with hd01
    · simp [BraidClosure.mkR3, PiLp.inner_apply, hd01.1]
    · simp [BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three]
      ring
  have hAvoidLinesBall : ∀ (c : R3) (r : ℝ) (lines : List (R3 × R3)),
      0 < r →
      (Metric.ball c r \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}).Nonempty := by
    intro c r lines hr
    let linePlanes : List (R3 × ℝ) :=
      lines.map (fun l => (perpVec l.2, inner ℝ (perpVec l.2) l.1))
    have hLP_ne : ∀ p ∈ linePlanes, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨l, _, rfl⟩
      exact hPerpNe l.2
    obtain ⟨w, hw_ball, hw_avoid⟩ := hAvoidPlanes linePlanes hLP_ne c r hr
    refine ⟨w, hw_ball, ?_⟩
    rintro ⟨l, hl, t, rfl⟩
    have hmem : (perpVec l.2, inner ℝ (perpVec l.2) l.1) ∈ linePlanes :=
      List.mem_map.mpr ⟨l, hl, rfl⟩
    have hne := hw_avoid (perpVec l.2, inner ℝ (perpVec l.2) l.1) hmem
    apply hne
    rw [inner_add_right, inner_smul_right, hPerpOrth l.2, mul_zero, add_zero]
  let avoidLineNormal : R3 → R3 × R3 → R3 := fun a l =>
    if crossR3 (a - l.1) l.2 = 0 then perpVec (a - l.1) else crossR3 (a - l.1) l.2
  have hAvoidNormalProps : ∀ (lines : List (R3 × R3)) (a : R3),
      a ∉ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2} →
      ∀ l ∈ lines,
        avoidLineNormal a l ≠ 0 ∧
        inner ℝ (avoidLineNormal a l) a = inner ℝ (avoidLineNormal a l) l.1 ∧
        inner ℝ (avoidLineNormal a l) l.2 = 0 := by
    intro lines a ha_not l hl
    dsimp [avoidLineNormal]
    split_ifs with hcr
    · refine ⟨hPerpNe _, ?_, ?_⟩
      · have hsub := hPerpOrth (a - l.1)
        rw [inner_sub_right] at hsub
        linarith
      · have hl2_zero : l.2 = 0 := by
          by_contra hl2_ne
          have hnorm_pos : 0 < inner ℝ l.2 l.2 := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr hl2_ne)
          have htrip := hCrossTriple (a - l.1) l.2 l.2
          rw [hcr, show crossR3 0 l.2 = 0 by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at htrip
          have hEqVec : (inner ℝ l.2 l.2) • (a - l.1) = (inner ℝ (a - l.1) l.2) • l.2 :=
            (sub_eq_zero.mp htrip.symm).symm
          let t₀ : ℝ := inner ℝ (a - l.1) l.2 / inner ℝ l.2 l.2
          have ha_eq : a = l.1 + t₀ • l.2 := by
            have h1 := congrArg (fun v : R3 => (inner ℝ l.2 l.2)⁻¹ • v) hEqVec
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hnorm_pos), one_smul, smul_smul] at h1
            have h2 : a - l.1 = t₀ • l.2 := by
              simpa [t₀, div_eq_inv_mul] using h1
            calc a = l.1 + (a - l.1) := by abel
              _ = l.1 + t₀ • l.2 := by rw [h2]
          exact ha_not ⟨l, hl, t₀, ha_eq⟩
        rw [hl2_zero, inner_zero_right]
    · refine ⟨hcr, ?_, hInnerCrossRight _ _⟩
      have hsub := hInnerCrossLeft (a - l.1) l.2
      rw [inner_sub_right] at hsub
      linarith
  have hBallPreconn : ∀ (c : R3) (r : ℝ) (lines : List (R3 × R3)),
      0 < r →
      IsPreconnected (Metric.ball c r \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}) := by
    intro c r lines hr
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}
    let B : Set R3 := Metric.ball c r
    intro O₁ O₂ hOpen₁ hOpen₂ hSubO ⟨a, haB, haO₁⟩ ⟨b, hbB, hbO₂⟩
    let segPlanes : List (R3 × ℝ) :=
      lines.map (fun l => (avoidLineNormal a l, inner ℝ (avoidLineNormal a l) l.1)) ++
      lines.map (fun l => (avoidLineNormal b l, inner ℝ (avoidLineNormal b l) l.1))
    have hSP_ne : ∀ p ∈ segPlanes, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_append.mp hp with hp_a | hp_b
      · rcases List.mem_map.mp hp_a with ⟨l, hl, rfl⟩
        exact (hAvoidNormalProps lines a haB.2 l hl).1
      · rcases List.mem_map.mp hp_b with ⟨l, hl, rfl⟩
        exact (hAvoidNormalProps lines b hbB.2 l hl).1
    obtain ⟨z, hzB, hz_avoid⟩ := hAvoidPlanes segPlanes hSP_ne c r hr
    have hSegAvoid : ∀ q ∈ B \ L_set,
        (∀ l ∈ lines, inner ℝ (avoidLineNormal q l) z ≠ inner ℝ (avoidLineNormal q l) l.1) →
        segment ℝ q z ⊆ B \ L_set := by
      intro q hq hz_q x hx_seg
      refine ⟨(convex_ball c r).segment_subset hq.1 hzB hx_seg, ?_⟩
      rintro ⟨l, hl, t, hx_line⟩
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨s, hs, hx_comb⟩
      dsimp only at hx_comb
      have hs_ne : s ≠ 0 := by
        rintro rfl
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hx_comb
        exact hq.2 ⟨l, hl, t, hx_comb.trans hx_line⟩
      obtain ⟨_, hqa_eq, hql2_zero⟩ := hAvoidNormalProps lines q hq.2 l hl
      let u : R3 := avoidLineNormal q l
      have hIn1 : inner ℝ u x = (1 - s) * inner ℝ u l.1 + s * inner ℝ u z := by
        rw [← hx_comb, inner_add_right, inner_smul_right, inner_smul_right, hqa_eq]
      have hIn2 : inner ℝ u x = inner ℝ u l.1 := by
        rw [hx_line, inner_add_right, inner_smul_right, hql2_zero, mul_zero, add_zero]
      have hdiff_zero : s * (inner ℝ u z - inner ℝ u l.1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff_zero with hs0 | hzeq
      · exact hs_ne hs0
      · exact hz_q l hl (sub_eq_zero.mp hzeq)
    have hSeg_az : segment ℝ a z ⊆ B \ L_set := by
      refine hSegAvoid a haB fun l hl =>
        hz_avoid (avoidLineNormal a l, inner ℝ (avoidLineNormal a l) l.1) ?_
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l, hl, rfl⟩))
    have hSeg_zb : segment ℝ z b ⊆ B \ L_set := by
      rw [segment_symm ℝ z b]
      refine hSegAvoid b hbB fun l hl =>
        hz_avoid (avoidLineNormal b l, inner ℝ (avoidLineNormal b l) l.1) ?_
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l, hl, rfl⟩))
    have hPath_pre : IsPreconnected (segment ℝ a z ∪ segment ℝ z b) :=
      (convex_segment a z).isPreconnected.union z
        (right_mem_segment ℝ a z) (left_mem_segment ℝ z b)
        (convex_segment z b).isPreconnected
    have hPath_sub : segment ℝ a z ∪ segment ℝ z b ⊆ B \ L_set :=
      Set.union_subset hSeg_az hSeg_zb
    obtain ⟨w, hw_path, hw_O12⟩ := hPath_pre O₁ O₂ hOpen₁ hOpen₂
      (Set.Subset.trans hPath_sub hSubO)
      ⟨a, Or.inl (left_mem_segment ℝ a z), haO₁⟩
      ⟨b, Or.inr (right_mem_segment ℝ z b), hbO₂⟩
    exact ⟨w, hPath_sub hw_path, hw_O12⟩
  have hAvoidLinesConn : ∀ (W : Set R3) (lines : List (R3 × R3)),
      IsOpen W →
      IsPreconnected W →
      IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}) := by
    intro W lines hOpenW hPreW O₁ O₂ hOpen₁ hOpen₂ hSubO ⟨a₁, ha₁W, ha₁O₁⟩ ⟨a₂, ha₂W, ha₂O₂⟩
    by_contra hNotNonempty
    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}
    let U₁ : Set R3 := {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O₁}
    let U₂ : Set R3 := {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O₂}
    have hOpenU : ∀ O : Set R3,
        IsOpen {w : R3 | ∃ r : ℝ, 0 < r ∧ Metric.ball w r ⊆ W ∧ Metric.ball w r \ L_set ⊆ O} := by
      intro O
      rw [Metric.isOpen_iff]
      rintro w ⟨r, hr, hBW, hBO⟩
      refine ⟨r / 2, by linarith, ?_⟩
      intro y hy
      have hSubBall : Metric.ball y (r / 2) ⊆ Metric.ball w r := by
        intro x hx
        rw [Metric.mem_ball] at hx hy ⊢
        linarith [dist_triangle x y w]
      exact ⟨r / 2, by linarith, Set.Subset.trans hSubBall hBW,
        fun x hx => hBO ⟨hSubBall hx.1, hx.2⟩⟩
    have hW_sub : W ⊆ U₁ ∪ U₂ := by
      intro w hw
      obtain ⟨r, hr, hBW⟩ := Metric.isOpen_iff.mp hOpenW w hw
      let S : Set R3 := Metric.ball w r \ L_set
      by_cases hS₁ : S ⊆ O₁
      · exact Or.inl ⟨r, hr, hBW, hS₁⟩
      · right
        refine ⟨r, hr, hBW, fun x hx => ?_⟩
        rcases hSubO ⟨hBW hx.1, hx.2⟩ with hx1 | hx2
        · exfalso
          obtain ⟨y, hyS, hynot1⟩ := Set.not_subset.mp hS₁
          have hy2 : y ∈ O₂ := (hSubO ⟨hBW hyS.1, hyS.2⟩).resolve_left hynot1
          have hPreS : IsPreconnected S := hBallPreconn w r lines hr
          obtain ⟨z, hzS, hz12⟩ := hPreS O₁ O₂ hOpen₁ hOpen₂
            (fun u hu => hSubO ⟨hBW hu.1, hu.2⟩)
            ⟨x, hx, hx1⟩ ⟨y, hyS, hy2⟩
          exact hNotNonempty ⟨z, ⟨hBW hzS.1, hzS.2⟩, hz12⟩
        · exact hx2
    obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp (hOpenW.inter hOpen₁) a₁ ⟨ha₁W.1, ha₁O₁⟩
    obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp (hOpenW.inter hOpen₂) a₂ ⟨ha₂W.1, ha₂O₂⟩
    have ha₁_U₁ : a₁ ∈ U₁ := ⟨r₁, hr₁, fun x hx => (hB₁ hx).1, fun x hx => (hB₁ hx.1).2⟩
    have ha₂_U₂ : a₂ ∈ U₂ := ⟨r₂, hr₂, fun x hx => (hB₂ hx).1, fun x hx => (hB₂ hx.1).2⟩
    obtain ⟨w_star, hw_W, ⟨r_a, hr_a, hBa_W, hBa_O₁⟩, ⟨r_b, hr_b, _, hBb_O₂⟩⟩ :=
      hPreW U₁ U₂ (hOpenU O₁) (hOpenU O₂) hW_sub ⟨a₁, ha₁W.1, ha₁_U₁⟩ ⟨a₂, ha₂W.1, ha₂_U₂⟩
    obtain ⟨x_star, hx_ball, hx_notL⟩ := hAvoidLinesBall w_star (min r_a r_b) lines (lt_min hr_a hr_b)
    have hx_a : x_star ∈ Metric.ball w_star r_a :=
      Metric.ball_subset_ball (min_le_left _ _) hx_ball
    have hx_b : x_star ∈ Metric.ball w_star r_b :=
      Metric.ball_subset_ball (min_le_right _ _) hx_ball
    exact hNotNonempty ⟨x_star, ⟨hBa_W hx_a, hx_notL⟩, hBa_O₁ ⟨hx_a, hx_notL⟩, hBb_O₂ ⟨hx_b, hx_notL⟩⟩

  
  
  
  have hPAOpen : ∀ (X : Set R3) (F : R3 → R3),
      IsPiecewiseAffineMapOn X F → Set.InjOn F X → IsOpen (F '' interior X) := by
    intro X F hPA hInj
    rw [Metric.isOpen_iff]
    rintro y₀ ⟨x₀, hx₀_int, rfl⟩
    obtain ⟨_hContF, cells, hPart, hAff⟩ := hPA
    let S_non : Set R3 :=
      ⋂ i : Fin cells.length,
        if x₀ ∈ polyCellSet (cells[i.val]'i.isLt) then Set.univ
        else (polyCellSet (cells[i.val]'i.isLt))ᶜ
    have hOpen_Snon : IsOpen S_non := by
      refine isOpen_iInter_of_finite fun i => ?_
      split_ifs
      · exact isOpen_univ
      · exact (hClosedCell _).isOpen_compl
    have hx₀_Snon : x₀ ∈ S_non := by
      simp only [S_non, Set.mem_iInter]
      intro i
      split_ifs with h
      · trivial
      · exact h
    let flatP : List (R3 × ℝ) := cells.flatten
    let S_slack : Set R3 :=
      ⋂ j : Fin flatP.length,
        if inner ℝ (flatP[j.val]'j.isLt).1 x₀ < (flatP[j.val]'j.isLt).2 then
          {x : R3 | inner ℝ (flatP[j.val]'j.isLt).1 x < (flatP[j.val]'j.isLt).2}
        else Set.univ
    have hOpen_Sslack : IsOpen S_slack := by
      refine isOpen_iInter_of_finite fun j => ?_
      split_ifs
      · exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
      · exact isOpen_univ
    have hx₀_Sslack : x₀ ∈ S_slack := by
      simp only [S_slack, Set.mem_iInter]
      intro j
      split_ifs with h
      · exact h
      · trivial
    let U_star : Set R3 := (interior X ∩ S_non) ∩ S_slack
    have hOpen_Ustar : IsOpen U_star := (isOpen_interior.inter hOpen_Snon).inter hOpen_Sslack
    have hx₀_Ustar : x₀ ∈ U_star := ⟨⟨hx₀_int, hx₀_Snon⟩, hx₀_Sslack⟩
    obtain ⟨r₀, hr₀, hBall_Ustar⟩ := Metric.isOpen_iff.mp hOpen_Ustar x₀ hx₀_Ustar
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hv_Ustar : ∀ v : R3, ‖v‖ ≤ r → x₀ + v ∈ U_star := by
      intro v hv
      apply hBall_Ustar
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + v - x₀ = v by abel]
      dsimp [r] at hv
      linarith
    have hCellBack : ∀ v : R3, ‖v‖ ≤ r → ∀ H ∈ cells,
        x₀ + v ∈ polyCellSet H → x₀ ∈ polyCellSet H := by
      intro v hv H hH hxv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hH
      have hmem := Set.mem_iInter.mp (hv_Ustar v hv).1.2 ⟨i, hi⟩
      dsimp only at hmem
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hmem
      exact hmem hxv
    have hSlackKeep : ∀ v : R3, ‖v‖ ≤ r → ∀ H ∈ cells, ∀ p ∈ H,
        inner ℝ p.1 x₀ < p.2 → inner ℝ p.1 (x₀ + v) < p.2 := by
      intro v hv H hH p hp hlt
      have hp_flat : p ∈ flatP := List.mem_flatten.mpr ⟨H, hH, hp⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp_flat
      have hmem := Set.mem_iInter.mp (hv_Ustar v hv).2 ⟨j, hj⟩
      dsimp only at hmem
      simp only [hlt, ↓reduceIte, Set.mem_ofPred_eq] at hmem
      exact hmem
    let planes₀ : List R3 :=
      (flatP.filter (fun p => decide (p.1 ≠ 0 ∧ inner ℝ p.1 x₀ = p.2))).map Prod.fst
    let N : ℕ := planes₀.length
    let qVec : Fin N → R3 := fun k => planes₀[k.val]'k.isLt
    have hq_ne : ∀ k : Fin N, qVec k ≠ 0 := by
      intro k
      have hmem : qVec k ∈ planes₀ := List.getElem_mem k.isLt
      rcases List.mem_map.mp hmem with ⟨p, hp_filt, hfst⟩
      rw [List.mem_filter, decide_eq_true_eq] at hp_filt
      rw [← hfst]
      exact hp_filt.2.1
    have hq_complete : ∀ H ∈ cells, ∀ p ∈ H, p.1 ≠ 0 → inner ℝ p.1 x₀ = p.2 →
        ∃ k : Fin N, qVec k = p.1 := by
      intro H hH p hp hp_ne hp_eq
      have hp_flat : p ∈ flatP := List.mem_flatten.mpr ⟨H, hH, hp⟩
      have hp_filt : p ∈ flatP.filter (fun q => decide (q.1 ≠ 0 ∧ inner ℝ q.1 x₀ = q.2)) :=
        List.mem_filter.mpr ⟨hp_flat, decide_eq_true ⟨hp_ne, hp_eq⟩⟩
      have hp_map : p.1 ∈ planes₀ := List.mem_map.mpr ⟨p, hp_filt, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp_map
      exact ⟨⟨k, hk⟩, hget⟩
    let sgnQ : (Fin N → Bool) → Fin N → R3 :=
      fun σ k => if σ k then qVec k else -qVec k
    have hsgnQ_ne : ∀ (σ : Fin N → Bool) (k : Fin N), sgnQ σ k ≠ 0 := by
      intro σ k
      dsimp [sgnQ]
      cases σ k
      · exact neg_ne_zero.mpr (hq_ne k)
      · exact hq_ne k
    let C_cone : (Fin N → Bool) → Set R3 :=
      fun σ => {v : R3 | ∀ k : Fin N, inner ℝ (sgnQ σ k) v ≤ 0}
    let S_cone : (Fin N → Bool) → Set R3 :=
      fun σ => {v : R3 | ∀ k : Fin N, inner ℝ (sgnQ σ k) v < 0}
    have hClosed_C : ∀ σ : Fin N → Bool, IsClosed (C_cone σ) := by
      intro σ
      have hEq : C_cone σ = ⋂ k : Fin N, {v : R3 | inner ℝ (sgnQ σ k) v ≤ 0} := by
        ext v; simp [C_cone]
      rw [hEq]
      exact isClosed_iInter fun k =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hOpen_S : ∀ σ : Fin N → Bool, IsOpen (S_cone σ) := by
      intro σ
      have hEq : S_cone σ = ⋂ k : Fin N, {v : R3 | inner ℝ (sgnQ σ k) v < 0} := by
        ext v; simp [S_cone]
      rw [hEq]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hInt_C : ∀ σ : Fin N → Bool, interior (C_cone σ) = S_cone σ := by
      intro σ
      refine Set.Subset.antisymm ?_ (interior_maximal (fun v hv k => le_of_lt (hv k)) (hOpen_S σ))
      intro v hv k
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
      let u : R3 := sgnQ σ k
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hsgnQ_ne σ k)
      let t_p : ℝ := ε / (2 * ‖u‖)
      have htp_pos : 0 < t_p := div_pos hε (by linarith)
      let v' : R3 := v + t_p • u
      have hv'_ball : v' ∈ Metric.ball v ε := by
        rw [Metric.mem_ball, dist_eq_norm, show v' - v = t_p • u by dsimp [v']; abel,
          norm_smul, Real.norm_of_nonneg (le_of_lt htp_pos)]
        have hEq : t_p * ‖u‖ = ε / 2 := by dsimp [t_p]; field_simp [ne_of_gt hu_pos]
        linarith
      have hv'_C : v' ∈ C_cone σ := interior_subset (hBall hv'_ball)
      have hle : inner ℝ u v' ≤ 0 := hv'_C k
      dsimp [v'] at hle
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos_term : 0 < t_p * ‖u‖ ^ 2 := mul_pos htp_pos (sq_pos_of_pos hu_pos)
      change inner ℝ u v < 0
      linarith
    have hScale_C : ∀ (σ : Fin N → Bool) {t : ℝ} {v : R3},
        0 ≤ t → v ∈ C_cone σ → t • v ∈ C_cone σ := by
      intro σ t v ht hv k
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hv k)
    have hScale_S : ∀ (σ : Fin N → Bool) {t : ℝ} {v : R3},
        0 < t → v ∈ S_cone σ → t • v ∈ S_cone σ := by
      intro σ t v ht hv k
      rw [inner_smul_right]
      exact mul_neg_of_pos_of_neg ht (hv k)
    let valid : Finset (Fin N → Bool) := Finset.univ.filter (fun σ => (S_cone σ).Nonempty)
    have hValid_ne : valid.Nonempty := by
      let zeroPlanes : List (R3 × ℝ) := planes₀.map (fun q => (q, (0 : ℝ)))
      have hZP_ne : ∀ p ∈ zeroPlanes, p.1 ≠ 0 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        exact hq_ne ⟨k, hk⟩
      obtain ⟨v₀, _, hv₀_avoid⟩ := hAvoidPlanes zeroPlanes hZP_ne 0 1 one_pos
      let σ₀ : Fin N → Bool := fun k => decide (inner ℝ (qVec k) v₀ ≤ 0)
      refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, ⟨v₀, ?_⟩⟩⟩
      intro k
      have hq_mem : (qVec k, (0 : ℝ)) ∈ zeroPlanes :=
        List.mem_map.mpr ⟨qVec k, List.getElem_mem k.isLt, rfl⟩
      have hne_zero : inner ℝ (qVec k) v₀ ≠ 0 := hv₀_avoid (qVec k, (0 : ℝ)) hq_mem
      dsimp [sgnQ, σ₀]
      by_cases hle : inner ℝ (qVec k) v₀ ≤ 0
      · simp only [hle, decide_true, ↓reduceIte]
        exact lt_of_le_of_ne hle hne_zero
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, inner_neg_left]
        have hgt : 0 < inner ℝ (qVec k) v₀ := not_le.mp hle
        linarith
    have hExistsE : ∀ σ : Fin N → Bool,
        ∃ E : R3 ≃L[ℝ] R3,
          σ ∈ valid → ∀ v ∈ C_cone σ, ‖v‖ ≤ r → F (x₀ + v) = F x₀ + E v := by
      intro σ
      by_cases hσ : σ ∈ valid
      · obtain ⟨v_in, hv_in⟩ := (Finset.mem_filter.mp hσ).2
        let s_in : ℝ := r / (2 * (‖v_in‖ + 1))
        have hsin_pos : 0 < s_in := div_pos hr_pos (by linarith [norm_nonneg v_in])
        let u₀ : R3 := s_in • v_in
        have hu₀_S : u₀ ∈ S_cone σ := hScale_S σ hsin_pos hv_in
        have hu₀_lt_r : ‖u₀‖ < r := by
          dsimp [u₀, s_in]
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsin_pos)]
          have hden : 0 < 2 * (‖v_in‖ + 1) := by linarith [norm_nonneg v_in]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [norm_nonneg v_in]
        have hx₀u₀_X : x₀ + u₀ ∈ X := interior_subset (hv_Ustar u₀ (le_of_lt hu₀_lt_r)).1.1
        rw [hPart.2.2] at hx₀u₀_X
        obtain ⟨H_σ, hH_mem, hu₀_H⟩ := hx₀u₀_X
        have hx₀_H : x₀ ∈ polyCellSet H_σ := hCellBack u₀ (le_of_lt hu₀_lt_r) H_σ hH_mem hu₀_H
        have hSubCell : ∀ v ∈ C_cone σ, ‖v‖ ≤ r → x₀ + v ∈ polyCellSet H_σ := by
          intro v hv_C hv_r p hp
          have hx₀_le : inner ℝ p.1 x₀ ≤ p.2 := hx₀_H p hp
          by_cases hp0 : p.1 = 0
          · simp [hp0] at hx₀_le ⊢
            exact hx₀_le
          · rcases lt_or_eq_of_le hx₀_le with hlt | heq
            · exact le_of_lt (hSlackKeep v hv_r H_σ hH_mem p hp hlt)
            · obtain ⟨k, hk_eq⟩ := hq_complete H_σ hH_mem p hp hp0 heq
              have hu₀_le : inner ℝ (qVec k) u₀ ≤ 0 := by
                have h1 : inner ℝ p.1 (x₀ + u₀) ≤ p.2 := hu₀_H p hp
                rw [inner_add_right, heq, ← hk_eq] at h1
                linarith
              have hσk_true : σ k = true := by
                cases hbk : σ k
                · exfalso
                  have hlt_u : inner ℝ (sgnQ σ k) u₀ < 0 := hu₀_S k
                  dsimp [sgnQ] at hlt_u
                  simp only [hbk, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hlt_u
                  linarith
                · rfl
              have hv_le : inner ℝ p.1 v ≤ 0 := by
                have h1 : inner ℝ (sgnQ σ k) v ≤ 0 := hv_C k
                dsimp [sgnQ] at h1
                simp only [hσk_true, ↓reduceIte, hk_eq] at h1
                exact h1
              change inner ℝ p.1 (x₀ + v) ≤ p.2
              rw [inner_add_right, heq]
              linarith
        obtain ⟨A_σ, hA_σ⟩ := hAff H_σ hH_mem
        let L_σ : R3 →ₗ[ℝ] R3 := A_σ.linear
        have hF_lin : ∀ v ∈ C_cone σ, ‖v‖ ≤ r → F (x₀ + v) = F x₀ + L_σ v := by
          intro v hv_C hv_r
          have hv_cell : x₀ + v ∈ polyCellSet H_σ := hSubCell v hv_C hv_r
          have hvadd : x₀ + v = v +ᵥ x₀ := by rw [vadd_eq_add, add_comm]
          calc F (x₀ + v)
              = A_σ (x₀ + v) := hA_σ hv_cell
            _ = A_σ (v +ᵥ x₀) := by rw [hvadd]
            _ = L_σ v +ᵥ A_σ x₀ := AffineMap.map_vadd A_σ x₀ v
            _ = F x₀ + L_σ v := by rw [vadd_eq_add, ← hA_σ hx₀_H, add_comm]
        have hInj_L : Function.Injective L_σ := by
          intro d₁ d₂ hLd
          let d : R3 := d₁ - d₂
          have hLd0 : L_σ d = 0 := by
            dsimp [d]
            rw [map_sub, hLd, sub_self]
          have hOpen_SB : IsOpen (S_cone σ ∩ Metric.ball (0 : R3) r) :=
            (hOpen_S σ).inter Metric.isOpen_ball
          have hu₀_SB : u₀ ∈ S_cone σ ∩ Metric.ball (0 : R3) r :=
            ⟨hu₀_S, by simpa [Metric.mem_ball] using hu₀_lt_r⟩
          obtain ⟨ε_u, hε_u, hBall_u⟩ := Metric.isOpen_iff.mp hOpen_SB u₀ hu₀_SB
          let t_d : ℝ := ε_u / (2 * (‖d‖ + 1))
          have htd_pos : 0 < t_d := div_pos hε_u (by linarith [norm_nonneg d])
          have hutd_ball : u₀ + t_d • d ∈ Metric.ball u₀ ε_u := by
            rw [Metric.mem_ball, dist_eq_norm, show u₀ + t_d • d - u₀ = t_d • d by abel,
              norm_smul, Real.norm_of_nonneg (le_of_lt htd_pos)]
            have hden : 0 < 2 * (‖d‖ + 1) := by linarith [norm_nonneg d]
            dsimp [t_d]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith [norm_nonneg d]
          obtain ⟨hutd_S, hutd_B⟩ := hBall_u hutd_ball
          have hutd_C : u₀ + t_d • d ∈ C_cone σ := fun k => le_of_lt (hutd_S k)
          have hutd_r : ‖u₀ + t_d • d‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hutd_B)
          have hu₀_C : u₀ ∈ C_cone σ := fun k => le_of_lt (hu₀_S k)
          have hu₀_r : ‖u₀‖ ≤ r := le_of_lt hu₀_lt_r
          have hFeq : F (x₀ + (u₀ + t_d • d)) = F (x₀ + u₀) := by
            rw [hF_lin _ hutd_C hutd_r, hF_lin _ hu₀_C hu₀_r,
              LinearMap.map_add, L_σ.map_smul t_d d, hLd0, smul_zero, add_zero]
          have hx1_X : x₀ + (u₀ + t_d • d) ∈ X := interior_subset (hv_Ustar _ hutd_r).1.1
          have hx2_X : x₀ + u₀ ∈ X := interior_subset (hv_Ustar _ hu₀_r).1.1
          have hEqPt : x₀ + (u₀ + t_d • d) = x₀ + u₀ := hInj hx1_X hx2_X hFeq
          have htd_zero : t_d • d = 0 := by
            have h1 : (x₀ + (u₀ + t_d • d)) - (x₀ + u₀) = 0 := sub_eq_zero.mpr hEqPt
            simpa [ show (x₀ + (u₀ + t_d • d)) - (x₀ + u₀) = t_d • d by abel ] using h1
          have hd0 : d = 0 := (smul_eq_zero.mp htd_zero).resolve_left (ne_of_gt htd_pos)
          exact sub_eq_zero.mp hd0
        let E_σ : R3 ≃L[ℝ] R3 := (LinearEquiv.ofInjectiveEndo L_σ hInj_L).toContinuousLinearEquiv
        refine ⟨E_σ, fun _ v hv_C hv_r => ?_⟩
        have hcoe : E_σ v = L_σ v := rfl
        rw [hcoe]
        exact hF_lin v hv_C hv_r
      · exact ⟨ContinuousLinearEquiv.refl ℝ R3, fun h => absurd h hσ⟩
    rcases Classical.axiomOfChoice hExistsE with ⟨E_map, hE_eq⟩
    let K_cone : (Fin N → Bool) → Set R3 := fun σ => (E_map σ) '' (C_cone σ)
    have hK_eq_pre : ∀ σ : Fin N → Bool, K_cone σ = (E_map σ).symm ⁻¹' (C_cone σ) := by
      intro σ
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        simp [hv]
      · intro hy
        exact ⟨(E_map σ).symm y, hy, (E_map σ).apply_symm_apply y⟩
    have hClosed_K : ∀ σ : Fin N → Bool, IsClosed (K_cone σ) := by
      intro σ
      rw [hK_eq_pre σ]
      exact (hClosed_C σ).preimage (E_map σ).symm.continuous
    have hInt_K : ∀ σ : Fin N → Bool, interior (K_cone σ) = (E_map σ) '' (S_cone σ) := by
      intro σ
      have hFnEq : (E_map σ : R3 → R3) = (E_map σ).toHomeomorph := rfl
      dsimp [K_cone]
      rw [hFnEq, ← (E_map σ).toHomeomorph.image_interior, hInt_C σ]
    let K_all : Set R3 := ⋃ σ ∈ valid, K_cone σ
    have hClosed_Kall : IsClosed K_all :=
      valid.finite_toSet.isClosed_biUnion fun σ _ => hClosed_K σ
    let lines_out : List (R3 × R3) :=
      ((0 : R3), (0 : R3)) ::
        valid.toList.flatMap (fun σ =>
          (List.finRange N).flatMap (fun k₁ =>
            (List.finRange N).map (fun k₂ =>
              ((0 : R3), E_map σ (crossR3 (qVec k₁) (qVec k₂))))))
    let L_out : Set R3 := {x : R3 | ∃ l ∈ lines_out, ∃ t : ℝ, x = l.1 + t • l.2}
    let W_star : Set R3 := Set.univ \ L_out
    have hPre_Wstar : IsPreconnected W_star :=
      hAvoidLinesConn Set.univ lines_out isOpen_univ isPreconnected_univ
    have hWallCross : ∀ w ∈ W_star ∩ K_all, w ∈ interior K_all := by
      rintro w ⟨hw_Wstar, hw_Kall⟩
      rcases Set.mem_iUnion₂.mp hw_Kall with ⟨σ, hσ, v_star, hv_C, rfl⟩
      by_cases hv_S : v_star ∈ S_cone σ
      · refine interior_mono (Set.subset_biUnion_of_mem hσ) ?_
        rw [hInt_K σ]
        exact ⟨v_star, hv_S, rfl⟩
      · have hw_ne : E_map σ v_star ≠ 0 := by
          intro h0
          exact hw_Wstar.2 ⟨((0 : R3), (0 : R3)), List.mem_cons_self, 0, by simp [h0]⟩
        have hex_zero : ∃ k₀ : Fin N, inner ℝ (sgnQ σ k₀) v_star = 0 := by
          by_contra hnone
          exact hv_S fun k => lt_of_le_of_ne (hv_C k) fun h0 => hnone ⟨k, h0⟩
        obtain ⟨k₀, hk₀_zero⟩ := hex_zero
        let q_star : R3 := sgnQ σ k₀
        have hqstar_ne : q_star ≠ 0 := hsgnQ_ne σ k₀
        have hqstar_pos : 0 < ‖q_star‖ := norm_pos_iff.mpr hqstar_ne
        have hqstar_sq_pos : 0 < ‖q_star‖ ^ 2 := sq_pos_of_pos hqstar_pos
        have hk₀_q_zero : inner ℝ (qVec k₀) v_star = 0 := by
          have h1 := hk₀_zero
          dsimp [sgnQ] at h1
          cases hbk₀ : σ k₀ <;> simp [hbk₀] at h1
          all_goals exact h1
        obtain ⟨v_in, hv_in⟩ := (Finset.mem_filter.mp hσ).2
        have hCollinear : ∀ k : Fin N, inner ℝ (qVec k) v_star = 0 →
            ∃ lam : ℝ, 0 < lam ∧ sgnQ σ k = lam • q_star := by
          intro k hk_zero
          let d : R3 := crossR3 (qVec k₀) (qVec k)
          have hd_zero : d = 0 := by
            by_contra hd_ne
            have hd_pos : 0 < inner ℝ d d := by
              rw [real_inner_self_eq_norm_sq]
              exact sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
            have hcr1 : crossR3 d v_star = 0 := by
              dsimp [d]
              rw [hCrossTriple, hk₀_q_zero, hk_zero, zero_smul, zero_smul, sub_self]
            have hcr2 := hCrossTriple d v_star d
            rw [hcr1, show crossR3 0 d = 0 by
              ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at hcr2
            have hEqVec : (inner ℝ d d) • v_star = (inner ℝ v_star d) • d :=
              sub_eq_zero.mp hcr2.symm
            let t_d : ℝ := inner ℝ v_star d / inner ℝ d d
            have hv_eq : v_star = t_d • d := by
              have h1 := congrArg (fun u : R3 => (inner ℝ d d)⁻¹ • u) hEqVec
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hd_pos), one_smul, smul_smul] at h1
              simpa [t_d, div_eq_inv_mul] using h1
            have hl_mem : ((0 : R3), E_map σ d) ∈ lines_out := by
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨σ, Finset.mem_toList.mpr hσ, ?_⟩)
              refine List.mem_flatMap.mpr ⟨k₀, List.mem_finRange k₀, ?_⟩
              exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
            apply hw_Wstar.2
            refine ⟨((0 : R3), E_map σ d), hl_mem, t_d, ?_⟩
            rw [hv_eq, map_smul, zero_add]
          have hqk₀_pos : 0 < inner ℝ (qVec k₀) (qVec k₀) := by
            rw [real_inner_self_eq_norm_sq]
            exact sq_pos_of_pos (norm_pos_iff.mpr (hq_ne k₀))
          have hcr_q := hCrossTriple (qVec k₀) (qVec k) (qVec k₀)
          rw [show crossR3 (qVec k₀) (qVec k) = 0 from hd_zero,
            show crossR3 0 (qVec k₀) = 0 by
              ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]] at hcr_q
          have hEqQ : (inner ℝ (qVec k₀) (qVec k₀)) • qVec k =
              (inner ℝ (qVec k) (qVec k₀)) • qVec k₀ :=
            sub_eq_zero.mp hcr_q.symm
          let c_raw : ℝ := inner ℝ (qVec k) (qVec k₀) / inner ℝ (qVec k₀) (qVec k₀)
          have hqk_eq : qVec k = c_raw • qVec k₀ := by
            have h1 := congrArg (fun u : R3 => (inner ℝ (qVec k₀) (qVec k₀))⁻¹ • u) hEqQ
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hqk₀_pos), one_smul, smul_smul] at h1
            simpa [c_raw, div_eq_inv_mul] using h1
          have hqk₀_qstar : qVec k₀ = (if σ k₀ then (1 : ℝ) else -1) • q_star := by
            dsimp [q_star, sgnQ]
            cases σ k₀ <;> simp
          have hsgn_qk : sgnQ σ k = (if σ k then (1 : ℝ) else -1) • qVec k := by
            dsimp [sgnQ]
            cases σ k <;> simp
          let lam : ℝ :=
            (if σ k then (1 : ℝ) else -1) * c_raw * (if σ k₀ then (1 : ℝ) else -1)
          have hlam_eq : sgnQ σ k = lam • q_star := by
            rw [hsgn_qk, hqk_eq, hqk₀_qstar, smul_smul, smul_smul]
          refine ⟨lam, ?_, hlam_eq⟩
          have hin1 : inner ℝ q_star v_in < 0 := hv_in k₀
          have hin2 : inner ℝ (sgnQ σ k) v_in < 0 := hv_in k
          rw [hlam_eq, real_inner_smul_left] at hin2
          nlinarith
        let O_slack : Set R3 :=
          ⋂ k : Fin N,
            if inner ℝ (qVec k) v_star = 0 then Set.univ
            else {z : R3 | inner ℝ (sgnQ σ k) z < 0}
        have hOpen_Oslack : IsOpen O_slack := by
          refine isOpen_iInter_of_finite fun k => ?_
          split_ifs
          · exact isOpen_univ
          · exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
        have hv_Oslack : v_star ∈ O_slack := by
          simp only [O_slack, Set.mem_iInter]
          intro k
          split_ifs with hz
          · trivial
          · have hsgn_ne : inner ℝ (sgnQ σ k) v_star ≠ 0 := by
              dsimp [sgnQ]
              cases σ k
              · simp [hz]
              · exact hz
            exact lt_of_le_of_ne (hv_C k) hsgn_ne
        obtain ⟨η, hη_pos, hBall_slack⟩ := Metric.isOpen_iff.mp hOpen_Oslack v_star hv_Oslack
        let B_star : Set R3 := Metric.ball v_star η
        let σ' : Fin N → Bool :=
          fun k => if decide (inner ℝ (qVec k) v_star = 0) then !σ k else σ k
        have hsgn_flip : ∀ k : Fin N, inner ℝ (qVec k) v_star = 0 →
            sgnQ σ' k = -sgnQ σ k := by
          intro k hz
          dsimp [sgnQ, σ']
          simp only [hz, decide_true, ↓reduceIte]
          cases σ k <;> simp
        have hsgn_keep : ∀ k : Fin N, inner ℝ (qVec k) v_star ≠ 0 →
            sgnQ σ' k = sgnQ σ k := by
          intro k hnz
          dsimp [sgnQ, σ']
          simp [hnz]
        have hB_to_C : ∀ z ∈ B_star, inner ℝ q_star z ≤ 0 → z ∈ C_cone σ := by
          intro z hz hle k
          by_cases hkz : inner ℝ (qVec k) v_star = 0
          · obtain ⟨lam, hlam_pos, hlam_eq⟩ := hCollinear k hkz
            rw [hlam_eq, real_inner_smul_left]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam_pos) hle
          · have hmem := Set.mem_iInter.mp (hBall_slack hz) k
            simp only [hkz, ↓reduceIte, Set.mem_ofPred_eq] at hmem
            exact le_of_lt hmem
        have hB_to_C' : ∀ z ∈ B_star, 0 ≤ inner ℝ q_star z → z ∈ C_cone σ' := by
          intro z hz hge k
          by_cases hkz : inner ℝ (qVec k) v_star = 0
          · obtain ⟨lam, hlam_pos, hlam_eq⟩ := hCollinear k hkz
            rw [hsgn_flip k hkz, hlam_eq, inner_neg_left, real_inner_smul_left]
            nlinarith
          · rw [hsgn_keep k hkz]
            have hmem := Set.mem_iInter.mp (hBall_slack hz) k
            simp only [hkz, ↓reduceIte, Set.mem_ofPred_eq] at hmem
            exact le_of_lt hmem
        have hB_to_S' : ∀ z ∈ B_star, 0 < inner ℝ q_star z → z ∈ S_cone σ' := by
          intro z hz hgt k
          by_cases hkz : inner ℝ (qVec k) v_star = 0
          · obtain ⟨lam, hlam_pos, hlam_eq⟩ := hCollinear k hkz
            rw [hsgn_flip k hkz, hlam_eq, inner_neg_left, real_inner_smul_left]
            nlinarith
          · rw [hsgn_keep k hkz]
            have hmem := Set.mem_iInter.mp (hBall_slack hz) k
            simp only [hkz, ↓reduceIte, Set.mem_ofPred_eq] at hmem
            exact hmem
        have hσ'_valid : σ' ∈ valid := by
          let s_p : ℝ := η / (2 * ‖q_star‖)
          have hsp_pos : 0 < s_p := div_pos hη_pos (by linarith)
          let z_pos : R3 := v_star + s_p • q_star
          have hz_B : z_pos ∈ B_star := by
            rw [Metric.mem_ball, dist_eq_norm, show z_pos - v_star = s_p • q_star by dsimp [z_pos]; abel,
              norm_smul, Real.norm_of_nonneg (le_of_lt hsp_pos)]
            have hEq : s_p * ‖q_star‖ = η / 2 := by dsimp [s_p]; field_simp [ne_of_gt hqstar_pos]
            linarith
          have hz_gt : 0 < inner ℝ q_star z_pos := by
            dsimp [z_pos]
            rw [inner_add_right, hk₀_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
            exact mul_pos hsp_pos hqstar_sq_pos
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ', ⟨z_pos, hB_to_S' z_pos hz_B hz_gt⟩⟩
        have hEq_on_inter : ∀ z ∈ C_cone σ ∩ C_cone σ', E_map σ z = E_map σ' z := by
          intro z ⟨hz_C, hz_C'⟩
          let s_z : ℝ := r / (‖z‖ + 1)
          have hsz_pos : 0 < s_z := div_pos hr_pos (by linarith [norm_nonneg z])
          have hsz_norm : ‖s_z • z‖ ≤ r := by
            dsimp [s_z]
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsz_pos)]
            have hden : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            nlinarith [le_of_lt hr_pos, norm_nonneg z]
          have h1 := hE_eq σ hσ (s_z • z) (hScale_C σ (le_of_lt hsz_pos) hz_C) hsz_norm
          have h2 := hE_eq σ' hσ'_valid (s_z • z) (hScale_C σ' (le_of_lt hsz_pos) hz_C') hsz_norm
          have hEqS : E_map σ (s_z • z) = E_map σ' (s_z • z) :=
            add_left_cancel (h1.symm.trans h2)
          rw [map_smul, map_smul] at hEqS
          have hsub : s_z • (E_map σ z - E_map σ' z) = 0 := by
            rw [smul_sub, hEqS, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hsz_pos))
        have hv_B : v_star ∈ B_star := Metric.mem_ball_self hη_pos
        have hv_eq_E : E_map σ v_star = E_map σ' v_star :=
          hEq_on_inter v_star ⟨hv_C, hB_to_C' v_star hv_B (le_of_eq hk₀_zero.symm)⟩
        have hEq_Pi : ∀ u : R3, inner ℝ q_star u = 0 → E_map σ u = E_map σ' u := by
          intro u hu_zero
          let t_u : ℝ := η / (2 * (‖u‖ + 1))
          have htu_pos : 0 < t_u := div_pos hη_pos (by linarith [norm_nonneg u])
          let z_u : R3 := v_star + t_u • u
          have hzu_B : z_u ∈ B_star := by
            rw [Metric.mem_ball, dist_eq_norm, show z_u - v_star = t_u • u by dsimp [z_u]; abel,
              norm_smul, Real.norm_of_nonneg (le_of_lt htu_pos)]
            have hden : 0 < 2 * (‖u‖ + 1) := by linarith [norm_nonneg u]
            dsimp [t_u]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith [norm_nonneg u]
          have hzu_zero : inner ℝ q_star z_u = 0 := by
            dsimp [z_u]
            rw [inner_add_right, hk₀_zero, inner_smul_right, hu_zero, mul_zero, add_zero]
          have hzu_eq : E_map σ z_u = E_map σ' z_u :=
            hEq_on_inter z_u ⟨hB_to_C z_u hzu_B (le_of_eq hzu_zero),
              hB_to_C' z_u hzu_B (le_of_eq hzu_zero.symm)⟩
          dsimp [z_u] at hzu_eq
          rw [map_add, map_add, map_smul, map_smul, hv_eq_E] at hzu_eq
          have htu_eq : t_u • E_map σ u = t_u • E_map σ' u := add_left_cancel hzu_eq
          have hsub : t_u • (E_map σ u - E_map σ' u) = 0 := by
            rw [smul_sub, htu_eq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt htu_pos))
        let φ_star : R3 → ℝ := fun y => inner ℝ q_star ((E_map σ).symm y)
        let α_star : ℝ := φ_star (E_map σ' q_star)
        have hφ_Eσ : ∀ z : R3, φ_star (E_map σ z) = inner ℝ q_star z := by
          intro z
          dsimp [φ_star]
          rw [(E_map σ).symm_apply_apply]
        have hφ_Eσ' : ∀ z' : R3,
            φ_star (E_map σ' z') = (α_star / ‖q_star‖ ^ 2) * inner ℝ q_star z' := by
          intro z'
          let c_z : ℝ := inner ℝ q_star z' / ‖q_star‖ ^ 2
          let u_z : R3 := z' - c_z • q_star
          have huz_zero : inner ℝ q_star u_z = 0 := by
            dsimp [u_z, c_z]
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
              div_mul_cancel₀ _ (ne_of_gt hqstar_sq_pos), sub_self]
          have hz'_decomp : z' = u_z + c_z • q_star := by dsimp [u_z]; abel
          calc φ_star (E_map σ' z')
              = φ_star (E_map σ' (u_z + c_z • q_star)) := by rw [← hz'_decomp]
            _ = inner ℝ q_star ((E_map σ).symm (E_map σ' u_z) +
                  c_z • (E_map σ).symm (E_map σ' q_star)) := by
                dsimp [φ_star]
                rw [map_add, map_smul, map_add, map_smul]
            _ = inner ℝ q_star ((E_map σ).symm (E_map σ u_z)) +
                  c_z * α_star := by
                rw [← hEq_Pi u_z huz_zero, inner_add_right, inner_smul_right]
            _ = (α_star / ‖q_star‖ ^ 2) * inner ℝ q_star z' := by
                rw [(E_map σ).symm_apply_apply, huz_zero, zero_add]
                dsimp [c_z]
                ring
        have hα_pos : 0 < α_star := by
          rcases lt_trichotomy 0 α_star with hpos | hzero | hneg
          · exact hpos
          · exfalso
            let u₀ : R3 := (E_map σ).symm (E_map σ' q_star)
            have hu₀_zero : inner ℝ q_star u₀ = 0 := hzero.symm
            have hEu₀ : E_map σ' u₀ = E_map σ' q_star := by
              rw [← hEq_Pi u₀ hu₀_zero]
              exact (E_map σ).apply_symm_apply _
            have hu₀_eq : u₀ = q_star := (E_map σ').injective hEu₀
            rw [hu₀_eq, real_inner_self_eq_norm_sq] at hu₀_zero
            linarith
          · exfalso
            let g_curve : ℝ → R3 := fun t => (E_map σ).symm (E_map σ' (v_star + t • q_star))
            have hg_cont : Continuous g_curve :=
              (E_map σ).symm.continuous.comp
                ((E_map σ').continuous.comp
                  (continuous_const.add (continuous_id.smul continuous_const)))
            have hg0 : g_curve 0 ∈ B_star := by
              dsimp [g_curve]
              rw [zero_smul, add_zero, ← hv_eq_E, (E_map σ).symm_apply_apply]
              exact hv_B
            obtain ⟨δ_t, hδ_t, hBall_t⟩ :=
              Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hg_cont) 0 hg0
            let t_s : ℝ := min (δ_t / 2) (η / (2 * ‖q_star‖))
            have hts_pos : 0 < t_s := lt_min (by linarith) (div_pos hη_pos (by linarith))
            let z' : R3 := v_star + t_s • q_star
            let z : R3 := g_curve t_s
            have hz'_B : z' ∈ B_star := by
              rw [Metric.mem_ball, dist_eq_norm, show z' - v_star = t_s • q_star by dsimp [z']; abel,
                norm_smul, Real.norm_of_nonneg (le_of_lt hts_pos)]
              have hle : t_s ≤ η / (2 * ‖q_star‖) := min_le_right _ _
              calc t_s * ‖q_star‖
                  ≤ (η / (2 * ‖q_star‖)) * ‖q_star‖ :=
                    mul_le_mul_of_nonneg_right hle (le_of_lt hqstar_pos)
                _ = η / 2 := by field_simp [ne_of_gt hqstar_pos]
                _ < η := by linarith
            have hz_B : z ∈ B_star := by
              apply hBall_t
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hts_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            have hz'_in : inner ℝ q_star z' = t_s * ‖q_star‖ ^ 2 := by
              dsimp [z']
              rw [inner_add_right, hk₀_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
            have hz'_gt : 0 < inner ℝ q_star z' := by
              rw [hz'_in]
              exact mul_pos hts_pos hqstar_sq_pos
            have hz_lt : inner ℝ q_star z < 0 := by
              have h1 : inner ℝ q_star z = φ_star (E_map σ' z') := rfl
              rw [h1, hφ_Eσ' z', hz'_in]
              have hEq : (α_star / ‖q_star‖ ^ 2) * (t_s * ‖q_star‖ ^ 2) = t_s * α_star := by
                field_simp [ne_of_gt hqstar_sq_pos]
              rw [hEq]
              exact mul_neg_of_pos_of_neg hts_pos hneg
            have hz'_C' : z' ∈ C_cone σ' := hB_to_C' z' hz'_B (le_of_lt hz'_gt)
            have hz_C : z ∈ C_cone σ := hB_to_C z hz_B (le_of_lt hz_lt)
            let s_sc : ℝ := r / (‖z‖ + ‖z'‖ + 1)
            have hssc_pos : 0 < s_sc :=
              div_pos hr_pos (by linarith [norm_nonneg z, norm_nonneg z'])
            have hden_pos : 0 < ‖z‖ + ‖z'‖ + 1 := by linarith [norm_nonneg z, norm_nonneg z']
            have hsz_r : ‖s_sc • z‖ ≤ r := by
              dsimp [s_sc]
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hssc_pos),
                div_mul_eq_mul_div, div_le_iff₀ hden_pos]
              nlinarith [le_of_lt hr_pos, norm_nonneg z, norm_nonneg z']
            have hsz'_r : ‖s_sc • z'‖ ≤ r := by
              dsimp [s_sc]
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hssc_pos),
                div_mul_eq_mul_div, div_le_iff₀ hden_pos]
              nlinarith [le_of_lt hr_pos, norm_nonneg z, norm_nonneg z']
            have hEz : E_map σ z = E_map σ' z' := (E_map σ).apply_symm_apply _
            have hFeq : F (x₀ + s_sc • z) = F (x₀ + s_sc • z') := by
              rw [hE_eq σ hσ _ (hScale_C σ (le_of_lt hssc_pos) hz_C) hsz_r,
                hE_eq σ' hσ'_valid _ (hScale_C σ' (le_of_lt hssc_pos) hz'_C') hsz'_r,
                map_smul, map_smul, hEz]
            have hx_z : x₀ + s_sc • z ∈ X := interior_subset (hv_Ustar _ hsz_r).1.1
            have hx_z' : x₀ + s_sc • z' ∈ X := interior_subset (hv_Ustar _ hsz'_r).1.1
            have hEqPt : x₀ + s_sc • z = x₀ + s_sc • z' := hInj hx_z hx_z' hFeq
            have hsz_eq : s_sc • (z - z') = 0 := by
              rw [smul_sub]
              exact sub_eq_zero.mpr (add_left_cancel hEqPt)
            have hzz' : z = z' :=
              sub_eq_zero.mp ((smul_eq_zero.mp hsz_eq).resolve_left (ne_of_gt hssc_pos))
            rw [hzz'] at hz_lt
            linarith
        let O_w : Set R3 := ((E_map σ) '' B_star) ∩ ((E_map σ') '' B_star)
        have hOpen_Ow : IsOpen O_w :=
          ((E_map σ).toHomeomorph.isOpenMap B_star Metric.isOpen_ball).inter
            ((E_map σ').toHomeomorph.isOpenMap B_star Metric.isOpen_ball)
        have hw_Ow : E_map σ v_star ∈ O_w :=
          ⟨⟨v_star, hv_B, rfl⟩, ⟨v_star, hv_B, hv_eq_E.symm⟩⟩
        have hOw_sub : O_w ⊆ K_all := by
          rintro y ⟨⟨z, hz_B, rfl⟩, ⟨z', hz'_B, hz'_eq⟩⟩
          by_cases hφ_le : φ_star (E_map σ z) ≤ 0
          · rw [hφ_Eσ z] at hφ_le
            exact Set.mem_biUnion hσ ⟨z, hB_to_C z hz_B hφ_le, rfl⟩
          · have hφ_gt : 0 < φ_star (E_map σ' z') := by
              rw [hz'_eq]
              exact not_le.mp hφ_le
            rw [hφ_Eσ' z'] at hφ_gt
            have hcoef_pos : 0 < α_star / ‖q_star‖ ^ 2 := div_pos hα_pos hqstar_sq_pos
            have hz'_pos : 0 < inner ℝ q_star z' := by nlinarith
            rw [← hz'_eq]
            exact Set.mem_biUnion hσ'_valid ⟨z', hB_to_C' z' hz'_B (le_of_lt hz'_pos), rfl⟩
        exact interior_maximal hOw_sub hOpen_Ow hw_Ow
    have hDisj_Kall : Disjoint (interior K_all) K_allᶜ :=
      disjoint_compl_right.mono_left interior_subset
    have hWstar_union : W_star ⊆ interior K_all ∪ K_allᶜ := by
      intro w hw
      by_cases hwK : w ∈ K_all
      · exact Or.inl (hWallCross w ⟨hw, hwK⟩)
      · exact Or.inr hwK
    have hWstar_hit : (W_star ∩ interior K_all).Nonempty := by
      obtain ⟨σ₀, hσ₀⟩ := hValid_ne
      obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hσ₀).2
      have hw₀_int : E_map σ₀ v₀ ∈ interior K_all := by
        refine interior_mono (Set.subset_biUnion_of_mem hσ₀) ?_
        rw [hInt_K σ₀]
        exact ⟨v₀, hv₀, rfl⟩
      obtain ⟨ε_w, hε_w, hBall_w⟩ := Metric.isOpen_iff.mp isOpen_interior _ hw₀_int
      obtain ⟨w_hit, hw_ball, hw_notL⟩ :=
        hAvoidLinesBall (E_map σ₀ v₀) ε_w lines_out hε_w
      exact ⟨w_hit, ⟨ trivial, hw_notL ⟩, hBall_w hw_ball⟩
    have hWstar_sub : W_star ⊆ K_all :=
      Set.Subset.trans
        (hPre_Wstar.subset_left_of_subset_union isOpen_interior hClosed_Kall.isOpen_compl
          hDisj_Kall hWstar_union hWstar_hit)
        interior_subset
    have hKall_univ : ∀ w : R3, w ∈ K_all := by
      intro w
      by_contra hw_not
      obtain ⟨ε_y, hε_y, hBall_y⟩ :=
        Metric.isOpen_iff.mp hClosed_Kall.isOpen_compl w hw_not
      obtain ⟨y_hit, hy_ball, hy_notL⟩ := hAvoidLinesBall w ε_y lines_out hε_y
      exact hBall_y hy_ball (hWstar_sub ⟨trivial, hy_notL⟩)
    have hExDelta : ∀ σ : Fin N → Bool,
        ∃ d : ℝ, 0 < d ∧ ∀ w : R3, ‖w‖ < d → ‖(E_map σ).symm w‖ < r := by
      intro σ
      obtain ⟨d, hd_pos, hd_cont⟩ :=
        Metric.continuous_iff.mp (E_map σ).symm.continuous 0 r hr_pos
      refine ⟨d, hd_pos, fun w hw => ?_⟩
      have hdist : dist w 0 < d := by rwa [dist_zero_right]
      have himg := hd_cont w hdist
      rwa [map_zero, dist_zero_right] at himg
    rcases Classical.axiomOfChoice hExDelta with ⟨δ_fn, hδ_fn⟩
    let δ : ℝ := valid.inf' hValid_ne δ_fn
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hValid_ne).mpr fun σ hσ => (hδ_fn σ).1
    refine ⟨δ, hδ_pos, ?_⟩
    intro y hy
    let w : R3 := y - F x₀
    have hw_lt : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, w] using hy
    rcases Set.mem_iUnion₂.mp (hKall_univ w) with ⟨σ, hσ, v, hv_C, hv_eq⟩
    have hv_symm : v = (E_map σ).symm w := by
      rw [← hv_eq, (E_map σ).symm_apply_apply]
    have hw_lt_σ : ‖w‖ < δ_fn σ := lt_of_lt_of_le hw_lt (Finset.inf'_le δ_fn hσ)
    have hv_lt_r : ‖v‖ < r := by
      rw [hv_symm]
      exact (hδ_fn σ).2 w hw_lt_σ
    refine ⟨x₀ + v, (hv_Ustar v (le_of_lt hv_lt_r)).1.1, ?_⟩
    rw [hE_eq σ hσ v hv_C (le_of_lt hv_lt_r), hv_eq]
    dsimp [w]
    abel

  
  
  
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hContCoord i).abs continuous_const
  have hIntCube1 : interior (closedCube3 1) = openCube3 1 := by
    refine Set.Subset.antisymm ?_
      (interior_maximal (fun x hx i => le_of_lt (hx i)) hOpenCube1)
    intro x hx i
    have hx_le : |x i| ≤ 1 := interior_subset hx i
    by_contra hnot_lt
    have hx_abs1 : |x i| = 1 := le_antisymm hx_le (not_lt.mp hnot_lt)
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let s : ℝ := if 0 ≤ x i then ε / 2 else -(ε / 2)
    let e_s : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then s else 0)
    have hes_norm : ‖e_s‖ < ε := by
      have hsq : ‖e_s‖ ^ 2 = s ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        fin_cases i <;> simp [e_s, Real.norm_eq_abs]
      have hs_sq : s ^ 2 = (ε / 2) ^ 2 := by
        dsimp [s]
        split_ifs <;> ring
      rw [hs_sq] at hsq
      nlinarith [norm_nonneg e_s]
    have hx'_ball : x + e_s ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show x + e_s - x = e_s by abel]
      exact hes_norm
    have hx'_le : |(x + e_s) i| ≤ 1 := interior_subset (hBall hx'_ball) i
    have hx'_coord : (x + e_s) i = x i + s := by
      change x i + (if i = i then s else 0) = x i + s
      simp
    rw [hx'_coord] at hx'_le
    dsimp [s] at hx'_le
    split_ifs at hx'_le with hnonneg
    · have hxi1 : x i = 1 := by rwa [abs_of_nonneg hnonneg] at hx_abs1
      rw [hxi1] at hx'_le
      linarith [(abs_le.mp hx'_le).2]
    · have hneg : x i < 0 := not_le.mp hnonneg
      have hxi1 : x i = -1 := by
        rw [abs_of_neg hneg] at hx_abs1
        linarith
      rw [hxi1] at hx'_le
      linarith [(abs_le.mp hx'_le).1]

  have hLocalBdry : ∀ y ∈ M₀ \ interior M₀, ∀ ρ : ℝ, 0 < ρ →
      ∃ V : Set R3,
        IsOpen V ∧
        y ∈ V ∧
        V ⊆ Metric.ball y ρ ∧
        (V ∩ interior M₀).Nonempty ∧
        IsPreconnected (V ∩ interior M₀) ∧
        (V \ M₀).Nonempty ∧
        IsPreconnected (V \ M₀) := by
    intro y hy_bdryM₀ ρ hρ
    rw [hBdry_M₀] at hy_bdryM₀
    obtain ⟨hy_M₀, hy_bdryM⟩ := hy_bdryM₀
    have hy_U₀ : y ∈ U₀ := hM₀_U₀ hy_M₀
    obtain ⟨U, φ, φ_inv, hy_intU, hPL, hChart_M⟩ := hMan_M y hy_bdryM
    obtain ⟨hPA_φ, hPA_φinv, hMaps_φ, hMaps_φinv, hLeft, hRight⟩ := hPL
    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ heq
      calc x₁ = φ_inv (φ x₁) := (hLeft x₁ hx₁).symm
        _ = φ_inv (φ x₂) := by rw [heq]
        _ = x₂ := hLeft x₂ hx₂
    have hInj_φinv : Set.InjOn φ_inv U := by
      intro z₁ hz₁ z₂ hz₂ heq
      calc z₁ = φ (φ_inv z₁) := (hRight z₁ hz₁).symm
        _ = φ (φ_inv z₂) := by rw [heq]
        _ = z₂ := hRight z₂ hz₂
    let x₀ : R3 := φ_inv y
    have hφ_x₀ : φ x₀ = y := hRight y (interior_subset hy_intU)
    have hOpen_invU : IsOpen (φ_inv '' interior U) := hPAOpen U φ_inv hPA_φinv hInj_φinv
    have hSub_invU : φ_inv '' interior U ⊆ openCube3 1 := by
      rw [← hIntCube1]
      refine interior_maximal ?_ hOpen_invU
      rintro x ⟨z, hz, rfl⟩
      exact hMaps_φinv (interior_subset hz)
    have hx₀_open : x₀ ∈ openCube3 1 := hSub_invU ⟨y, hy_intU, rfl⟩
    have hx₀_closed : x₀ ∈ closedCube3 1 := fun i => le_of_lt (hx₀_open i)
    have hOpen_img1 : IsOpen (φ '' openCube3 1) := by
      rw [← hIntCube1]
      exact hPAOpen (closedCube3 1) φ hPA_φ hInj_φ
    have hImg1_sub_U : φ '' openCube3 1 ⊆ U := by
      rintro z ⟨x, hx, rfl⟩
      exact hMaps_φ (fun i => le_of_lt (hx i))
    have hOpenImg : ∀ S : Set R3, S ⊆ openCube3 1 → IsOpen S → IsOpen (φ '' S) := by
      intro S hS_sub hOpenS
      have hCont_inv1 : ContinuousOn φ_inv (φ '' openCube3 1) := hPA_φinv.1.mono hImg1_sub_U
      have hEqS : φ '' S = (φ '' openCube3 1) ∩ φ_inv ⁻¹' S := by
        ext z
        constructor
        · rintro ⟨x, hxS, rfl⟩
          refine ⟨⟨x, hS_sub hxS, rfl⟩, ?_⟩
          rw [Set.mem_preimage, hLeft x (fun i => le_of_lt (hS_sub hxS i))]
          exact hxS
        · rintro ⟨⟨x, hx1, rfl⟩, hz_pre⟩
          rw [Set.mem_preimage, hLeft x (fun i => le_of_lt (hx1 i))] at hz_pre
          exact ⟨x, hz_pre, rfl⟩
      rw [hEqS]
      exact hCont_inv1.isOpen_inter_preimage hOpen_img1 hOpenS
    have hx₀_z0 : x₀ 2 = 0 := by
      have hy_UM : y ∈ U ∩ M := ⟨interior_subset hy_intU, hy_bdryM.1⟩
      rw [hChart_M] at hy_UM
      rcases hy_UM with ⟨x', ⟨hx'_cl, hx'_ge⟩, hx'_eq⟩
      have hx'_x₀ : x' = x₀ := hInj_φ hx'_cl hx₀_closed (hx'_eq.trans hφ_x₀.symm)
      rw [hx'_x₀] at hx'_ge
      refine le_antisymm ?_ hx'_ge
      by_contra hnot_le
      have hx₀_pos : 0 < x₀ 2 := not_le.mp hnot_le
      let G_pos : Set R3 := {x : R3 | x ∈ openCube3 1 ∧ 0 < x 2}
      have hOpen_G : IsOpen G_pos :=
        hOpenCube1.inter (isOpen_lt continuous_const (hContCoord 2))
      have hOpen_φG : IsOpen (φ '' G_pos) := hOpenImg G_pos (fun _ hx => hx.1) hOpen_G
      have hSub_φG : φ '' G_pos ⊆ M := by
        rintro z ⟨x, ⟨hx_op, hx_pos⟩, rfl⟩
        have hz_UM : φ x ∈ U ∩ M := by
          rw [hChart_M]
          exact ⟨x, ⟨fun i => le_of_lt (hx_op i), le_of_lt hx_pos⟩, rfl⟩
        exact hz_UM.2
      have hy_intM : y ∈ interior M :=
        interior_maximal hSub_φG hOpen_φG ⟨x₀, ⟨hx₀_open, hx₀_pos⟩, hφ_x₀⟩
      exact hy_bdryM.2 hy_intM
    let Ω_tgt : Set R3 := (Metric.ball y ρ ∩ U₀) ∩ interior U
    have hOpen_Ω : IsOpen Ω_tgt := (Metric.isOpen_ball.inter hOpen_U₀).inter isOpen_interior
    have hy_Ω : y ∈ Ω_tgt := ⟨⟨Metric.mem_ball_self hρ, hy_U₀⟩, hy_intU⟩
    obtain ⟨r_Ω, hr_Ω, hBall_Ω⟩ := Metric.isOpen_iff.mp hOpen_Ω y hy_Ω
    obtain ⟨δ_φ, hδ_φ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hPA_φ.1 x₀ hx₀_closed r_Ω hr_Ω
    let m₀ : ℝ := max (|x₀ 0|) (max (|x₀ 1|) (|x₀ 2|))
    have hm₀_lt1 : m₀ < 1 :=
      max_lt (hx₀_open 0) (max_lt (hx₀_open 1) (hx₀_open 2))
    let η : ℝ := min ((1 - m₀) / 2) (δ_φ / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_le1 : η ≤ (1 - m₀) / 2 := min_le_left _ _
    have hη_le2 : η ≤ δ_φ / 4 := min_le_right _ _
    let Q_open : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - x₀ i| < η}
    let Q_pos : Set R3 := {x : R3 | x ∈ Q_open ∧ 0 < x 2}
    let Q_neg : Set R3 := {x : R3 | x ∈ Q_open ∧ x 2 < 0}
    have hOpen_Q : IsOpen Q_open := by
      have hEq : Q_open = ⋂ i : Fin 3, {x : R3 | |x i - x₀ i| < η} := by
        ext x; simp [Q_open]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hContCoord i).sub continuous_const).abs continuous_const
    have hOpen_Qpos : IsOpen Q_pos :=
      hOpen_Q.inter (isOpen_lt continuous_const (hContCoord 2))
    have hQ_sub_open1 : Q_open ⊆ openCube3 1 := by
      intro x hx i
      have hx₀_le_m : |x₀ i| ≤ m₀ := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hdiff_lt : |x i - x₀ i| < η := hx i
      have htri : |x i| ≤ |x i - x₀ i| + |x₀ i| := by
        calc |x i| = |(x i - x₀ i) + x₀ i| := by ring_nf
          _ ≤ |x i - x₀ i| + |x₀ i| := abs_add_le _ _
      linarith
    have hQ_sub_closed1 : Q_open ⊆ closedCube3 1 :=
      fun x hx i => le_of_lt (hQ_sub_open1 hx i)
    have hQ_maps_Ω : ∀ x ∈ Q_open, φ x ∈ Ω_tgt := by
      intro x hx
      apply hBall_Ω
      rw [← hφ_x₀]
      refine hCont_δ x (hQ_sub_closed1 hx) ?_
      have hdist_sq : dist x x₀ ^ 2 < (2 * η) ^ 2 := by
        rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        have h0 : |x 0 - x₀ 0| < η := hx 0
        have h1 : |x 1 - x₀ 1| < η := hx 1
        have h2 : |x 2 - x₀ 2| < η := hx 2
        have hn0 : ‖(x - x₀).ofLp 0‖ ^ 2 = |x 0 - x₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
        have hn1 : ‖(x - x₀).ofLp 1‖ ^ 2 = |x 1 - x₀ 1| ^ 2 := by simp [Real.norm_eq_abs]
        have hn2 : ‖(x - x₀).ofLp 2‖ ^ 2 = |x 2 - x₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
        rw [hn0, hn1, hn2]
        nlinarith [abs_nonneg (x 0 - x₀ 0), abs_nonneg (x 1 - x₀ 1), abs_nonneg (x 2 - x₀ 2)]
      have hdist_lt : dist x x₀ < 2 * η := by nlinarith [dist_nonneg (x := x) (y := x₀)]
      linarith
    let V : Set R3 := φ '' Q_open
    have hOpen_V : IsOpen V := hOpenImg Q_open hQ_sub_open1 hOpen_Q
    have hx₀_Q : x₀ ∈ Q_open := by
      intro i
      simp [hη_pos]
    have hy_V : y ∈ V := ⟨x₀, hx₀_Q, hφ_x₀⟩
    have hV_ball : V ⊆ Metric.ball y ρ := by
      rintro z ⟨x, hx, rfl⟩
      exact (hQ_maps_Ω x hx).1.1
    have hφ_mem_M₀_iff : ∀ x ∈ Q_open, φ x ∈ M₀ ↔ 0 ≤ x 2 := by
      intro x hx
      have hΩx := hQ_maps_Ω x hx
      have hU₀x : φ x ∈ U₀ := hΩx.1.2
      have hUx : φ x ∈ U := interior_subset hΩx.2
      constructor
      · intro hM₀x
        have hUMx : φ x ∈ U ∩ M := ⟨hUx, hM₀_sub hM₀x⟩
        rw [hChart_M] at hUMx
        rcases hUMx with ⟨w, ⟨hw_cl, hw_ge⟩, hw_eq⟩
        have hwx : w = x := hInj_φ hw_cl (hQ_sub_closed1 hx) hw_eq
        rwa [← hwx]
      · intro hge
        have hUMx : φ x ∈ U ∩ M := by
          rw [hChart_M]
          exact ⟨x, ⟨hQ_sub_closed1 hx, hge⟩, rfl⟩
        rw [← hInter_U₀]
        exact ⟨hUMx.2, hU₀x⟩
    have hV_diff_eq : V \ M₀ = φ '' Q_neg := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hnot_M₀⟩
        have hlt : x 2 < 0 := not_le.mp fun hge => hnot_M₀ ((hφ_mem_M₀_iff x hx).mpr hge)
        exact ⟨x, ⟨hx, hlt⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun hM₀x => not_le_of_gt hlt ((hφ_mem_M₀_iff x hx).mp hM₀x)⟩
    have hV_int_eq : V ∩ interior M₀ = φ '' Q_pos := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro z ⟨⟨x, hx, rfl⟩, hz_int⟩
        have hx_ge : 0 ≤ x 2 := (hφ_mem_M₀_iff x hx).mp (interior_subset hz_int)
        rcases lt_or_eq_of_le hx_ge with hgt | heq
        · exact ⟨x, ⟨hx, hgt⟩, rfl⟩
        · exfalso
          obtain ⟨r_z, hr_z, hBall_z⟩ := Metric.isOpen_iff.mp isOpen_interior (φ x) hz_int
          obtain ⟨δ_z, hδ_z, hCont_z⟩ :=
            Metric.continuousOn_iff.mp hPA_φ.1 x (hQ_sub_closed1 hx) r_z hr_z
          let t_m : ℝ := min (η / 2) (δ_z / 2)
          have htm_pos : 0 < t_m := lt_min (by linarith) (by linarith)
          let x_t : R3 := BraidClosure.mkR3 (x 0) (x 1) (-t_m)
          have hxt_Q : x_t ∈ Q_open := by
            intro i
            fin_cases i
            · simpa [x_t, BraidClosure.mkR3] using hx 0
            · simpa [x_t, BraidClosure.mkR3] using hx 1
            · change |-t_m - x₀ 2| < η
              rw [hx₀_z0, sub_zero, abs_neg, abs_of_pos htm_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hdist_xt : dist x_t x < δ_z := by
            have hsq : dist x_t x ^ 2 = t_m ^ 2 := by
              rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
              have hc0 : (x_t - x).ofLp 0 = 0 := by simp [x_t, BraidClosure.mkR3]
              have hc1 : (x_t - x).ofLp 1 = 0 := by simp [x_t, BraidClosure.mkR3]
              have hc2 : (x_t - x).ofLp 2 = -t_m := by
                change -t_m - x 2 = -t_m
                rw [← heq]
                ring
              simp [hc0, hc1, hc2]
            have hlt_half : t_m < δ_z := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            nlinarith [dist_nonneg (x := x_t) (y := x)]
          have hφxt_int : φ x_t ∈ interior M₀ :=
            hBall_z (hCont_z x_t (hQ_sub_closed1 hxt_Q) hdist_xt)
          have hxt_ge : 0 ≤ x_t 2 := (hφ_mem_M₀_iff x_t hxt_Q).mp (interior_subset hφxt_int)
          have hxt_val : x_t 2 = -t_m := by simp [x_t, BraidClosure.mkR3]
          rw [hxt_val] at hxt_ge
          linarith
      · have hOpen_φpos : IsOpen (φ '' Q_pos) :=
          hOpenImg Q_pos (fun x hx => hQ_sub_open1 hx.1) hOpen_Qpos
        have hSub_φpos_M₀ : φ '' Q_pos ⊆ M₀ := by
          rintro z ⟨x, ⟨hx, hpos⟩, rfl⟩
          exact (hφ_mem_M₀_iff x hx).mpr (le_of_lt hpos)
        rintro z ⟨x, ⟨hx, hpos⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩,
          interior_maximal hSub_φpos_M₀ hOpen_φpos ⟨x, ⟨hx, hpos⟩, rfl⟩⟩
    have hConv_Q : Convex ℝ Q_open := by
      intro u hu v hv a b ha hb hab i
      have hEq : (a • u + b • v) i - x₀ i = a * (u i - x₀ i) + b * (v i - x₀ i) := by
        change a * u i + b * v i - x₀ i = a * (u i - x₀ i) + b * (v i - x₀ i)
        calc a * u i + b * v i - x₀ i
            = a * u i + b * v i - (a + b) * x₀ i := by rw [hab, one_mul]
          _ = a * (u i - x₀ i) + b * (v i - x₀ i) := by ring
      rw [hEq]
      have htri : |a * (u i - x₀ i) + b * (v i - x₀ i)| ≤
          a * |u i - x₀ i| + b * |v i - x₀ i| := by
        calc |a * (u i - x₀ i) + b * (v i - x₀ i)|
            ≤ |a * (u i - x₀ i)| + |b * (v i - x₀ i)| := abs_add_le _ _
          _ = a * |u i - x₀ i| + b * |v i - x₀ i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hu_i : |u i - x₀ i| < η := hu i
      have hv_i : |v i - x₀ i| < η := hv i
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        linarith
      · have h1 : a * |u i - x₀ i| < a * η := mul_lt_mul_of_pos_left hu_i ha_pos
        have h2 : b * |v i - x₀ i| ≤ b * η := mul_le_mul_of_nonneg_left (le_of_lt hv_i) hb
        calc |a * (u i - x₀ i) + b * (v i - x₀ i)|
            ≤ a * |u i - x₀ i| + b * |v i - x₀ i| := htri
          _ < a * η + b * η := add_lt_add_of_lt_of_le h1 h2
          _ = (a + b) * η := by ring
          _ = η := by rw [hab, one_mul]
    have hConv_Qpos : Convex ℝ Q_pos := by
      refine hConv_Q.inter ?_
      intro u hu v hv a b ha hb hab
      change 0 < a * u 2 + b * v 2
      have hu2 : 0 < u 2 := hu
      have hv2 : 0 < v 2 := hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    have hConv_Qneg : Convex ℝ Q_neg := by
      refine hConv_Q.inter ?_
      intro u hu v hv a b ha hb hab
      change a * u 2 + b * v 2 < 0
      have hu2 : u 2 < 0 := hu
      have hv2 : v 2 < 0 := hv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        linarith
      · nlinarith
    let x_plus : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) (η / 2)
    let x_minus : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) (-(η / 2))
    have hx_plus_Qpos : x_plus ∈ Q_pos := by
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · simp [x_plus, BraidClosure.mkR3, hη_pos]
        · simp [x_plus, BraidClosure.mkR3, hη_pos]
        · change |η / 2 - x₀ 2| < η
          rw [hx₀_z0, sub_zero, abs_of_pos (by linarith)]
          linarith
      · simp [x_plus, BraidClosure.mkR3]
        linarith
    have hx_minus_Qneg : x_minus ∈ Q_neg := by
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · simp [x_minus, BraidClosure.mkR3, hη_pos]
        · simp [x_minus, BraidClosure.mkR3, hη_pos]
        · change |-(η / 2) - x₀ 2| < η
          rw [hx₀_z0, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith
      · simp [x_minus, BraidClosure.mkR3]
        linarith
    refine ⟨V, hOpen_V, hy_V, hV_ball, ?_, ?_, ?_, ?_⟩
    · rw [hV_int_eq]
      exact ⟨φ x_plus, x_plus, hx_plus_Qpos, rfl⟩
    · rw [hV_int_eq]
      exact hConv_Qpos.isPreconnected.image φ
        (hPA_φ.1.mono fun x hx => hQ_sub_closed1 hx.1)
    · rw [hV_diff_eq]
      exact ⟨φ x_minus, x_minus, hx_minus_Qneg, rfl⟩
    · rw [hV_diff_eq]
      exact hConv_Qneg.isPreconnected.image φ
        (hPA_φ.1.mono fun x hx => hQ_sub_closed1 hx.1)

  
  
  
  exact ⟨M₀, cells_M₀, hM₀_sub, hComp_M₀, hPre_M₀, hPart_M₀, hBdry_M₀,
    hMaps_γ_M₀, hNull_M₀, hLocalBdry, hAvoidLinesConn⟩

