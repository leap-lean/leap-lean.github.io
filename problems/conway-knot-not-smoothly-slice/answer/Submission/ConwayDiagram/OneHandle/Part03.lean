import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bary_subdiv_oriented_surf_and_bdry_sep (K : List AnnTri3) (hK_ne : K ≠ []) (hK_ori : IsOrientedTriSurf2 K) :
    let K₁ := barySubdivSurf K
    IsBdrySeparatedSurf K₁ ∧
    annSurfCarrier K₁ = annSurfCarrier K ∧
    annBdryCarrier K₁ = annBdryCarrier K ∧
    (∀ e' ∈ annBdryEdges K₁, ∃ e ∈ annBdryEdges K,
      ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
        e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
        e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
        segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2) :=
by
  classical
  intro K₁
  obtain ⟨hNodupK, hDirNodupK, hNCK, hInterK, hFansK⟩ := hK_ori
  let triVertSet : AnnTri3 → Set R3 := fun t => ({t.1, t.2.1, t.2.2} : Set R3)
  let triBary : R3 → R3 → R3 → R3 := fun u v w => (1 / 3 : ℝ) • (u + v + w)
  let edgeMid : R3 → R3 → R3 := fun u v => (1 / 2 : ℝ) • (u + v)
  let sectorSet : R3 → R3 → R3 → Set R3 := fun u v w => ({triBary u v w, u, edgeMid u v} : Set R3)

  have hEdgeMid_comm : ∀ u v : R3, edgeMid u v = edgeMid v u := by
    intro u v
    dsimp only [edgeMid]
    rw [add_comm]

  have hEdgeMidInHull : ∀ {S : Set R3} {u w : R3},
      u ∈ S → w ∈ S → edgeMid u w ∈ convexHull ℝ S := by
    intro S u w hu hw
    have hEq : edgeMid u w = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w := by
      ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hEq]
    exact convex_convexHull ℝ S (subset_convexHull ℝ S hu) (subset_convexHull ℝ S hw)
      (by norm_num) (by norm_num) (by norm_num)

  have hEdgeMid_inj_left : ∀ v x₁ x₂ : R3, edgeMid v x₁ = edgeMid v x₂ → x₁ = x₂ := by
    intro v x₁ x₂ hEq
    ext i
    have hi := congr_arg (fun z : R3 => z i) hEq
    simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    linarith

  have hEdgeMid_inj_right : ∀ x₁ x₂ v : R3, edgeMid x₁ v = edgeMid x₂ v → x₁ = x₂ := by
    intro x₁ x₂ v hEq
    rw [hEdgeMid_comm x₁ v, hEdgeMid_comm x₂ v] at hEq
    exact hEdgeMid_inj_left v x₁ x₂ hEq

  have hTriBary_perm : ∀ a b c u v w : R3,
      (u = a ∧ v = b ∧ w = c ∨ u = b ∧ v = a ∧ w = c ∨
       u = b ∧ v = c ∧ w = a ∨ u = c ∧ v = b ∧ w = a ∨
       u = c ∧ v = a ∧ w = b ∨ u = a ∧ v = c ∧ w = b) →
      triBary u v w = triBary a b c := by
    intro a b c u v w hPerm
    rcases hPerm with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ |
      ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ <;>
    · subst u; subst v; subst w
      ext i
      simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      try ring

  
  have hNodupFlatMap : ∀ {α β : Type} {l : List α} {f : α → List β},
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) →
      (l.flatMap f).Nodup := by
    intro α β l f hl hfn hdisj
    induction l with
    | nil => simp
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfn a List.mem_cons_self, ih has_nodup (fun x hx => hfn x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy), ?_⟩
      intro z hz1 w hz2 hzw
      subst w
      rcases List.mem_flatMap.mp hz2 with ⟨y, hy, hzy⟩
      have hay : a ≠ y := fun hEq => ha_not (hEq ▸ hy)
      exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hy) hay z hz1 hzy

  have hDisjOfNodupFlatMap : ∀ {α β : Type} {l : List α} {f : α → List β},
      l.Nodup → (l.flatMap f).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y := by
    intro α β l f hl hflat
    induction l with
    | nil => intro x hx; cases hx
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rw [List.flatMap_cons, List.nodup_append] at hflat
      rcases hflat with ⟨_, has_flat, hdisj_head⟩
      intro x hx y hy hxy z hzx hzy
      rcases List.mem_cons.mp hx with hxa | hx_as
      · subst x
        rcases List.mem_cons.mp hy with hya | hy_as
        · exact hxy hya.symm
        · exact hdisj_head z hzx z (List.mem_flatMap.mpr ⟨y, hy_as, hzy⟩) rfl
      · rcases List.mem_cons.mp hy with hya | hy_as
        · subst y
          exact hdisj_head z hzy z (List.mem_flatMap.mpr ⟨x, hx_as, hzx⟩) rfl
        · exact ih has_nodup has_flat x hx_as y hy_as hxy z hzx hzy

  
  have hMemTriHull : ∀ (a b c y : R3),
      y ∈ convexHull ℝ ({a, b, c} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • a + w₁ • b + w₂ • c := by
    intro a b c y
    let S : Set R3 := {a, b, c}
    constructor
    · intro hy
      let C : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • a + w₁ • b + w₂ • c}
      have hSub : S ⊆ C := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ C := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum₁, rfl⟩
               z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          add_nonneg (mul_nonneg hu ha₀) (mul_nonneg hv hb₀),
          add_nonneg (mul_nonneg hu ha₁) (mul_nonneg hv hb₁),
          add_nonneg (mul_nonneg hu ha₂) (mul_nonneg hv hb₂),
          by linear_combination u * hsum₁ + v * hsum₂ + huv, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact convexHull_min hSub hConv hy
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have haS : a ∈ convexHull ℝ S := subset_convexHull ℝ S (Or.inl rfl)
      have hbS : b ∈ convexHull ℝ S := subset_convexHull ℝ S (Or.inr (Or.inl rfl))
      have hcS : c ∈ convexHull ℝ S := subset_convexHull ℝ S (Or.inr (Or.inr rfl))
      have hConvS : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hzero | hpos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using haS
      · let s12 : ℝ := w₁ + w₂
        have hs12_pos : 0 < s12 := hpos
        let q : R3 := (w₁ / s12) • b + (w₂ / s12) • c
        have hq : q ∈ convexHull ℝ S := by
          refine hConvS hbS hcS (div_nonneg hw₁ (le_of_lt hs12_pos))
            (div_nonneg hw₂ (le_of_lt hs12_pos)) ?_
          dsimp [s12]
          field_simp [ne_of_gt hs12_pos]
        have hEq : w₀ • a + w₁ • b + w₂ • c = w₀ • a + s12 • q := by
          dsimp [q, s12]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hne : w₁ + w₂ ≠ 0 := ne_of_gt hs12_pos
          field_simp [hne]
          ring
        rw [hEq]
        exact hConvS haS hq hw₀ (le_of_lt hs12_pos) (by dsimp [s12]; linarith)

  
  have hTriDistinct : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hNC
      have hSub : ({a, b, c} : Set R3) ⊆ {a, c} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl hEq.symm
        · exact Or.inr rfl
      exact (collinear_pair ℝ a c).subset hSub
    · intro hEq
      apply hNC
      have hSub : ({a, b, c} : Set R3) ⊆ {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hEq.symm
      exact (collinear_pair ℝ a b).subset hSub
    · intro hEq
      apply hNC
      have hSub : ({a, b, c} : Set R3) ⊆ {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hEq
      exact (collinear_pair ℝ a b).subset hSub

  have hBaryUnique : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • a + α₁ • b + α₂ • c = β₀ • a + β₁ • b + β₂ • c →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro a b c hNC α₀ α₁ α₂ β₀ β₁ β₂ hα hβ hEq
    obtain ⟨_, _, hca⟩ := hTriDistinct hNC
    by_cases h1 : α₁ = β₁
    · have h2 : α₂ = β₂ := by
        by_contra hne2
        have hca_eq : c = a := by
          ext i
          have hi := congr_arg (fun z : R3 => z i) hEq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
          have h0 : α₀ - β₀ = -(α₂ - β₂) := by linarith
          have hmul : (α₂ - β₂) * (c i - a i) = 0 := by linear_combination hi - h1 * b i - h0 * a i
          rcases mul_eq_zero.mp hmul with hdiff | hci
          · exact False.elim (hne2 (sub_eq_zero.mp hdiff))
          · linarith
        exact hca hca_eq
      exact ⟨by linarith, h1, h2⟩
    · exfalso
      apply hNC
      rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set R3) from Or.inl rfl)]
      refine ⟨c - a, ?_⟩
      intro p hp
      rcases hp with hpa | hpb | hpc
      · subst p; exact ⟨0, by simp⟩
      · subst p
        refine ⟨-(α₂ - β₂) / (α₁ - β₁), ?_⟩
        have hd : α₁ - β₁ ≠ 0 := sub_ne_zero.mpr h1
        ext i
        have hi := congr_arg (fun z : R3 => z i) hEq
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        have h0 : α₀ - β₀ = -(α₁ - β₁) - (α₂ - β₂) := by linarith
        have hlin : (α₁ - β₁) * (b i - a i) + (α₂ - β₂) * (c i - a i) = 0 := by
          linear_combination hi - h0 * a i
        field_simp [hd]
        linear_combination hlin
      · subst p
        refine ⟨1, ?_⟩
        ext i
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring

  
  have hMemSubHull : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {S : Set R3}, S ⊆ ({a, b, c} : Set R3) →
      ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      ((w₀ • a + w₁ • b + w₂ • c) ∈ convexHull ℝ S ↔
        (0 < w₀ → a ∈ S) ∧ (0 < w₁ → b ∈ S) ∧ (0 < w₂ → c ∈ S)) := by
    intro a b c hNC S hS w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    constructor
    · intro hy
      let C_S : Set R3 := {z : R3 | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        (0 < α₀ → a ∈ S) ∧ (0 < α₁ → b ∈ S) ∧ (0 < α₂ → c ∈ S) ∧
        z = α₀ • a + α₁ • b + α₂ • c}
      have hSubC : S ⊆ C_S := by
        intro x hx
        rcases hS hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => hx, fun h => by linarith, fun h => by linarith, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => by linarith, fun _ => hx, fun h => by linarith, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
            fun h => by linarith, fun h => by linarith, fun _ => hx, by simp⟩
      have hConvC : Convex ℝ C_S := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hs₁, hpa₁, hpb₁, hpc₁, rfl⟩
               z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hs₂, hpa₂, hpb₂, hpc₂, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          add_nonneg (mul_nonneg hu ha₀) (mul_nonneg hv hb₀),
          add_nonneg (mul_nonneg hu ha₁) (mul_nonneg hv hb₁),
          add_nonneg (mul_nonneg hu ha₂) (mul_nonneg hv hb₂),
          by linear_combination u * hs₁ + v * hs₂ + huv, ?_, ?_, ?_, ?_⟩
        · intro hp
          by_cases ha0_pos : 0 < a₀
          · exact hpa₁ ha0_pos
          · have hb0_pos : 0 < b₀ := by
              by_contra hb0_np
              have h1 : a₀ = 0 := by linarith
              have h2 : b₀ = 0 := by linarith
              rw [h1, h2] at hp; linarith
            exact hpa₂ hb0_pos
        · intro hp
          by_cases ha1_pos : 0 < a₁
          · exact hpb₁ ha1_pos
          · have hb1_pos : 0 < b₁ := by
              by_contra hb1_np
              have h1 : a₁ = 0 := by linarith
              have h2 : b₁ = 0 := by linarith
              rw [h1, h2] at hp; linarith
            exact hpb₂ hb1_pos
        · intro hp
          by_cases ha2_pos : 0 < a₂
          · exact hpc₁ ha2_pos
          · have hb2_pos : 0 < b₂ := by
              by_contra hb2_np
              have h1 : a₂ = 0 := by linarith
              have h2 : b₂ = 0 := by linarith
              rw [h1, h2] at hp; linarith
            exact hpc₂ hb2_pos
        · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨α₀, α₁, α₂, _, _, _, hsα, hpa, hpb, hpc, hEq⟩ := convexHull_min hSubC hConvC hy
      obtain ⟨rfl, rfl, rfl⟩ := hBaryUnique hNC hsum hsα hEq
      exact ⟨hpa, hpb, hpc⟩
    · rintro ⟨ha, hb, hc⟩
      have hNonempty : S.Nonempty := by
        by_cases h0 : 0 < w₀
        · exact ⟨a, ha h0⟩
        · by_cases h1 : 0 < w₁
          · exact ⟨b, hb h1⟩
          · have h2 : 0 < w₂ := by linarith
            exact ⟨c, hc h2⟩
      obtain ⟨p₀, hp₀⟩ := hNonempty
      let a' : R3 := if 0 < w₀ then a else p₀
      let b' : R3 := if 0 < w₁ then b else p₀
      let c' : R3 := if 0 < w₂ then c else p₀
      have hSub' : ({a', b', c'} : Set R3) ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · dsimp [a']; split_ifs with h
          · exact ha h
          · exact hp₀
        · dsimp [b']; split_ifs with h
          · exact hb h
          · exact hp₀
        · dsimp [c']; split_ifs with h
          · exact hc h
          · exact hp₀
      have hEq : w₀ • a + w₁ • b + w₂ • c = w₀ • a' + w₁ • b' + w₂ • c' := by
        have h0 : w₀ • a = w₀ • a' := by
          dsimp [a']; split_ifs with h
          · rfl
          · have hw₀0 : w₀ = 0 := by linarith
            simp [hw₀0]
        have h1 : w₁ • b = w₁ • b' := by
          dsimp [b']; split_ifs with h
          · rfl
          · have hw₁0 : w₁ = 0 := by linarith
            simp [hw₁0]
        have h2 : w₂ • c = w₂ • c' := by
          dsimp [c']; split_ifs with h
          · rfl
          · have hw₂0 : w₂ = 0 := by linarith
            simp [hw₂0]
        rw [h0, h1, h2]
      rw [hEq]
      exact convexHull_mono hSub' ((hMemTriHull a' b' c' _).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩)

  have hSubHullInter : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {S₁ S₂ : Set R3}, S₁ ⊆ ({a, b, c} : Set R3) → S₂ ⊆ ({a, b, c} : Set R3) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro a b c hNC S₁ S₂ hS₁ hS₂
    apply Set.Subset.antisymm
    · rintro y ⟨hy₁, hy₂⟩
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ :=
        (hMemTriHull a b c y).mp (convexHull_mono hS₁ hy₁)
      obtain ⟨ha₁, hb₁, hc₁⟩ := (hMemSubHull hNC hS₁ hw₀ hw₁ hw₂ hsum).mp hy₁
      obtain ⟨ha₂, hb₂, hc₂⟩ := (hMemSubHull hNC hS₂ hw₀ hw₁ hw₂ hsum).mp hy₂
      exact (hMemSubHull hNC (Set.inter_subset_left.trans hS₁) hw₀ hw₁ hw₂ hsum).mpr
        ⟨fun h => ⟨ha₁ h, ha₂ h⟩, fun h => ⟨hb₁ h, hb₂ h⟩, fun h => ⟨hc₁ h, hc₂ h⟩⟩
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  have hSubPairInter : ∀ {x y : R3}, x ≠ y →
      ∀ {A₁ A₂ : Set R3}, A₁ ⊆ ({x, y} : Set R3) → A₂ ⊆ ({x, y} : Set R3) →
      convexHull ℝ A₁ ∩ convexHull ℝ A₂ ⊆ convexHull ℝ (A₁ ∩ A₂) := by
    intro x y hxy A₁ A₂ hA₁ hA₂ z ⟨hz₁, hz₂⟩
    by_cases hx1 : x ∈ A₁
    · by_cases hy1 : y ∈ A₁
      · have hSub21 : A₂ ⊆ A₁ ∩ A₂ := fun q hq =>
          ⟨by rcases hA₂ hq with rfl | rfl; exact hx1; exact hy1, hq⟩
        exact convexHull_mono hSub21 hz₂
      · have hSub1 : A₁ ⊆ {x} := fun q hq => by
          rcases hA₁ hq with hqx | hqy
          · exact hqx
          · exact False.elim (hy1 (hqy ▸ hq))
        have hzx : z = x := by
          have hmem := convexHull_mono hSub1 hz₁
          rwa [convexHull_singleton, Set.mem_singleton_iff] at hmem
        subst z
        by_cases hx2 : x ∈ A₂
        · exact subset_convexHull ℝ (A₁ ∩ A₂) ⟨hx1, hx2⟩
        · exfalso
          have hSub2 : A₂ ⊆ {y} := fun q hq => by
            rcases hA₂ hq with hqx | hqy
            · exact False.elim (hx2 (hqx ▸ hq))
            · exact hqy
          have hmem := convexHull_mono hSub2 hz₂
          rw [convexHull_singleton, Set.mem_singleton_iff] at hmem
          exact hxy hmem
    · by_cases hy1 : y ∈ A₁
      · have hSub1 : A₁ ⊆ {y} := fun q hq => by
          rcases hA₁ hq with hqx | hqy
          · exact False.elim (hx1 (hqx ▸ hq))
          · exact hqy
        have hzy : z = y := by
          have hmem := convexHull_mono hSub1 hz₁
          rwa [convexHull_singleton, Set.mem_singleton_iff] at hmem
        subst z
        by_cases hy2 : y ∈ A₂
        · exact subset_convexHull ℝ (A₁ ∩ A₂) ⟨hy1, hy2⟩
        · exfalso
          have hSub2 : A₂ ⊆ {x} := fun q hq => by
            rcases hA₂ hq with hqx | hqy
            · exact hqx
            · exact False.elim (hy2 (hqy ▸ hq))
          have hmem := convexHull_mono hSub2 hz₂
          rw [convexHull_singleton, Set.mem_singleton_iff] at hmem
          exact hxy hmem.symm
      · exfalso
        have hSub1 : A₁ ⊆ ∅ := fun q hq => by
          rcases hA₁ hq with rfl | rfl; exact hx1 hq; exact hy1 hq
        have hmem := convexHull_mono hSub1 hz₁
        rw [convexHull_empty] at hmem
        exact hmem

  
  have hSectorNC : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      ¬ Collinear ℝ (sectorSet u v w) := by
    intro u v w hNC hCol
    apply hNC
    have hu_mem : u ∈ sectorSet u v w := Or.inr (Or.inl rfl)
    rw [collinear_iff_of_mem hu_mem] at hCol
    obtain ⟨d, hd⟩ := hCol
    obtain ⟨rg, hrg⟩ := hd (triBary u v w) (Or.inl rfl)
    obtain ⟨rm, hrm⟩ := hd (edgeMid u v) (Or.inr (Or.inr rfl))
    rw [collinear_iff_of_mem (show u ∈ ({u, v, w} : Set R3) from Or.inl rfl)]
    refine ⟨d, ?_⟩
    intro p hp
    rcases hp with hpu | hpv | hpw
    · subst p; exact ⟨0, by simp⟩
    · subst p
      refine ⟨2 * rm, ?_⟩
      ext i
      have hm := congr_arg (fun z : R3 => z i) hrm
      simp only [edgeMid, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
      linarith
    · subst p
      refine ⟨3 * rg - 2 * rm, ?_⟩
      ext i
      have hg := congr_arg (fun z : R3 => z i) hrg
      have hm := congr_arg (fun z : R3 => z i) hrm
      simp only [triBary, edgeMid, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hg hm ⊢
      linarith

  have hSectorSub : ∀ (u v w : R3),
      convexHull ℝ (sectorSet u v w) ⊆ convexHull ℝ ({u, v, w} : Set R3) := by
    intro u v w z hz
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hMemTriHull (triBary u v w) u (edgeMid u v) z).mp hz
    refine (hMemTriHull u v w _).mpr ⟨α / 3 + β + γ / 2, α / 3 + γ / 2, α / 3,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext i
    simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hSectorHullIff : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      ∀ {lu lv lw : ℝ}, lu + lv + lw = 1 →
      ((lu • u + lv • v + lw • w) ∈ convexHull ℝ (sectorSet u v w) ↔
        0 ≤ lw ∧ lw ≤ lv ∧ lv ≤ lu) := by
    intro u v w hNC lu lv lw hsum
    constructor
    · intro hz
      obtain ⟨α, β, γ, hα, hβ, hγ, hsα, hEq⟩ := (hMemTriHull (triBary u v w) u (edgeMid u v) _).mp hz
      have hRewrite : α • triBary u v w + β • u + γ • edgeMid u v =
          (α / 3 + β + γ / 2) • u + (α / 3 + γ / 2) • v + (α / 3) • w := by
        ext i; simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hRewrite] at hEq
      obtain ⟨hlu, hlv, hlw⟩ := hBaryUnique hNC hsum (by linarith) hEq
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩
      refine (hMemTriHull (triBary u v w) u (edgeMid u v) _).mpr
        ⟨3 * lw, lu - lv, 2 * (lv - lw), by linarith, by linarith, by linarith, by linarith, ?_⟩
      ext i
      simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  
  have hSubdivPerm : ∀ (t : AnnTri3), ∀ τ ∈ barySubdivTri t,
      ∃ u v w : R3,
        (u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 ∨ u = t.2.1 ∧ v = t.1 ∧ w = t.2.2 ∨
         u = t.2.1 ∧ v = t.2.2 ∧ w = t.1 ∨ u = t.2.2 ∧ v = t.2.1 ∧ w = t.1 ∨
         u = t.2.2 ∧ v = t.1 ∧ w = t.2.2 ∧ False ∨
         u = t.2.2 ∧ v = t.1 ∧ w = t.2.1 ∨ u = t.1 ∧ v = t.2.2 ∧ w = t.2.1) ∧
        τ.1 = triBary t.1 t.2.1 t.2.2 ∧
        triVertSet τ = sectorSet u v w := by
    intro ⟨a, b, c⟩ τ hτ
    simp only [barySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a, b, c, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · refine ⟨b, a, c, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl, ?_⟩
      have hg := hTriBary_perm a b c b a c (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hm := hEdgeMid_comm a b
      dsimp only [triVertSet, sectorSet, triBary, edgeMid] at hg hm ⊢
      rw [hg, hm]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨b, c, a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl, ?_⟩
      have hg := hTriBary_perm a b c b c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      dsimp only [triVertSet, sectorSet, triBary, edgeMid] at hg ⊢
      rw [hg]
    · refine ⟨c, b, a, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl, ?_⟩
      have hg := hTriBary_perm a b c c b a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      have hm := hEdgeMid_comm b c
      dsimp only [triVertSet, sectorSet, triBary, edgeMid] at hg hm ⊢
      rw [hg, hm]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨c, a, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))), rfl, ?_⟩
      have hg := hTriBary_perm a b c c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      dsimp only [triVertSet, sectorSet, triBary, edgeMid] at hg ⊢
      rw [hg]
    · refine ⟨a, c, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))), rfl, ?_⟩
      have hg := hTriBary_perm a b c a c b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
      have hm := hEdgeMid_comm c a
      dsimp only [triVertSet, sectorSet, triBary, edgeMid] at hg hm ⊢
      rw [hg, hm]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hPermSetEq : ∀ {a b c u v w : R3},
      (u = a ∧ v = b ∧ w = c ∨ u = b ∧ v = a ∧ w = c ∨
       u = b ∧ v = c ∧ w = a ∨ u = c ∧ v = b ∧ w = a ∨
       u = c ∧ v = a ∧ w = c ∧ False ∨
       u = c ∧ v = a ∧ w = b ∨ u = a ∧ v = c ∧ w = b) →
      ({u, v, w} : Set R3) = ({a, b, c} : Set R3) ∧ triBary u v w = triBary a b c := by
    intro a b c u v w hP
    rcases hP with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ |
      ⟨hu, hv, hw⟩ | ⟨_, _, _, hF⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
    · subst u; subst v; subst w; exact ⟨rfl, rfl⟩
    · subst u; subst v; subst w
      exact ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        hTriBary_perm a b c b a c (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · subst u; subst v; subst w
      exact ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        hTriBary_perm a b c b c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    · subst u; subst v; subst w
      exact ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        hTriBary_perm a b c c b a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
    · exact False.elim hF
    · subst u; subst v; subst w
      exact ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        hTriBary_perm a b c c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
    · subst u; subst v; subst w
      exact ⟨by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        hTriBary_perm a b c a c b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))⟩

  
  have hK₁_ne : K₁ ≠ [] := by
    rcases List.exists_mem_of_ne_nil K hK_ne with ⟨t, ht⟩
    intro hNil
    have hMem : (triBary t.1 t.2.1 t.2.2, t.1, edgeMid t.1 t.2.1) ∈ K₁ :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [barySubdivTri, triBary, edgeMid]⟩
    rw [hNil] at hMem
    exact List.not_mem_nil hMem

  have hSubTri_sub : ∀ {t : AnnTri3}, ∀ τ ∈ barySubdivTri t, annTriSet τ ⊆ annTriSet t := by
    intro t τ hτ
    obtain ⟨u, v, w, hP, _, hV⟩ := hSubdivPerm t τ hτ
    obtain ⟨hSet, _⟩ := hPermSetEq hP
    dsimp only [annTriSet]
    change convexHull ℝ (triVertSet τ) ⊆ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
    rw [hV, ← hSet]
    exact hSectorSub u v w

  have hNC₁ : ∀ τ ∈ K₁, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτt⟩
    obtain ⟨u, v, w, hP, _, hV⟩ := hSubdivPerm t τ hτt
    obtain ⟨hSet, _⟩ := hPermSetEq hP
    have hNC_uvw : ¬ Collinear ℝ ({u, v, w} : Set R3) := by
      rw [hSet]; exact hNCK t ht
    change ¬ Collinear ℝ (triVertSet τ)
    rw [hV]
    exact hSectorNC hNC_uvw

  have hCar₁ : annSurfCarrier K₁ = annSurfCarrier K := by
    ext y
    constructor
    · rintro ⟨τ, hτ, hy⟩
      rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτt⟩
      exact ⟨t, ht, hSubTri_sub τ hτt hy⟩
    · rintro ⟨⟨a, b, c⟩, ht, hy⟩
      have hNC_abc : ¬ Collinear ℝ ({a, b, c} : Set R3) := hNCK (a, b, c) ht
      obtain ⟨wa, wb, wc, hwa, hwb, hwc, hsum, rfl⟩ := (hMemTriHull a b c y).mp hy
      have hUse : ∀ (u v w : R3) (lu lv lw : ℝ) (τ : AnnTri3),
          τ ∈ barySubdivTri (a, b, c) →
          ({u, v, w} : Set R3) = ({a, b, c} : Set R3) →
          triVertSet τ = sectorSet u v w →
          wa • a + wb • b + wc • c = lu • u + lv • v + lw • w →
          lu + lv + lw = 1 → 0 ≤ lw → lw ≤ lv → lv ≤ lu →
          wa • a + wb • b + wc • c ∈ annSurfCarrier K₁ := by
        intro u v w lu lv lw τ hτ hSet hV hComb hls h0 h1 h2
        have hNC_u : ¬ Collinear ℝ ({u, v, w} : Set R3) := hSet.symm ▸ hNC_abc
        refine ⟨τ, List.mem_flatMap.mpr ⟨(a, b, c), ht, hτ⟩, ?_⟩
        change (wa • a + wb • b + wc • c) ∈ convexHull ℝ (triVertSet τ)
        rw [hV, hComb]
        exact (hSectorHullIff hNC_u hls).mpr ⟨h0, h1, h2⟩
      let g := triBary a b c
      let mab := edgeMid a b
      let mbc := edgeMid b c
      let mca := edgeMid c a
      rcases le_total wa wb with hab | hba
      · rcases le_total wb wc with hbc | hcb
        · 
          have hV : triVertSet (g, mbc, c) = sectorSet c b a := by
            have hg := hTriBary_perm a b c c b a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            have hm := hEdgeMid_comm b c
            dsimp only [triVertSet, sectorSet, g, mbc]; rw [hg, hm]
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hUse c b a wc wb wa (g, mbc, c)
            (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hV (by abel) (by linarith) hwa hab hbc
        · rcases le_total wa wc with hac | hca
          · 
            have hV : triVertSet (g, b, mbc) = sectorSet b c a := by
              have hg := hTriBary_perm a b c b c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
              dsimp only [triVertSet, sectorSet, g, mbc]; rw [hg]
            exact hUse b c a wb wc wa (g, b, mbc)
              (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
              (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hV (by abel) (by linarith) hwa hac hcb
          · 
            have hV : triVertSet (g, mab, b) = sectorSet b a c := by
              have hg := hTriBary_perm a b c b a c (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
              have hm := hEdgeMid_comm a b
              dsimp only [triVertSet, sectorSet, g, mab]; rw [hg, hm]
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact hUse b a c wb wa wc (g, mab, b)
              (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
              (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hV (by abel) (by linarith) hwc hca hab
      · rcases le_total wa wc with hac | hca
        · 
          have hV : triVertSet (g, c, mca) = sectorSet c a b := by
            have hg := hTriBary_perm a b c c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
            dsimp only [triVertSet, sectorSet, g, mca]; rw [hg]
          exact hUse c a b wc wa wb (g, c, mca)
            (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
            (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hV (by abel) (by linarith) hwb hba hac
        · rcases le_total wb wc with hbc | hcb
          · 
            have hV : triVertSet (g, mca, a) = sectorSet a c b := by
              have hg := hTriBary_perm a b c a c b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
              have hm := hEdgeMid_comm c a
              dsimp only [triVertSet, sectorSet, g, mca]; rw [hg, hm]
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact hUse a c b wa wc wb (g, mca, a)
              (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
              (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hV (by abel) (by linarith) hwb hbc hca
          · 
            exact hUse a b c wa wb wc (g, a, mab)
              (by dsimp only [barySubdivTri, g, mab, mbc, mca, triBary, edgeMid]; simp only [List.mem_cons, true_or, or_true])
              rfl rfl rfl hsum hwc hcb hba

  
  have hIntraInter : ∀ {t : AnnTri3}, ¬ Collinear ℝ (triVertSet t) →
      ∀ τ₁ ∈ barySubdivTri t, ∀ τ₂ ∈ barySubdivTri t,
      annTriSet τ₁ ∩ annTriSet τ₂ = convexHull ℝ (triVertSet τ₁ ∩ triVertSet τ₂) := by
    intro t hNC_t τ₁ hτ₁ τ₂ hτ₂
    apply Set.Subset.antisymm
    · rintro y ⟨hy₁, hy₂⟩
      obtain ⟨u₁, v₁, w₁, hP₁, hg₁, hV₁⟩ := hSubdivPerm t τ₁ hτ₁
      obtain ⟨u₂, v₂, w₂, hP₂, hg₂, hV₂⟩ := hSubdivPerm t τ₂ hτ₂
      obtain ⟨hSet₁, hBary₁⟩ := hPermSetEq hP₁
      obtain ⟨hSet₂, hBary₂⟩ := hPermSetEq hP₂
      have hNC₁_u : ¬ Collinear ℝ ({u₁, v₁, w₁} : Set R3) := hSet₁.symm ▸ hNC_t
      have hNC₂_u : ¬ Collinear ℝ ({u₂, v₂, w₂} : Set R3) := hSet₂.symm ▸ hNC_t
      obtain ⟨hu₁v₁, hv₁w₁, hw₁u₁⟩ := hTriDistinct hNC₁_u
      obtain ⟨hu₂v₂, hv₂w₂, hw₂u₂⟩ := hTriDistinct hNC₂_u
      have hSet12 : ({u₂, v₂, w₂} : Set R3) = ({u₁, v₁, w₁} : Set R3) := hSet₂.trans hSet₁.symm
      have hy_parent : y ∈ convexHull ℝ ({u₁, v₁, w₁} : Set R3) := by
        have h1 : y ∈ convexHull ℝ (sectorSet u₁ v₁ w₁) := by rwa [← hV₁]
        exact hSectorSub u₁ v₁ w₁ h1
      obtain ⟨lu, lv, lw, hlu0, hlv0, hlw0, hlsum, rfl⟩ := (hMemTriHull u₁ v₁ w₁ y).mp hy_parent
      have hOrd₁ : 0 ≤ lw ∧ lw ≤ lv ∧ lv ≤ lu := by
        refine (hSectorHullIff hNC₁_u hlsum).mp ?_
        rwa [← hV₁]
      have hg_eq : triBary u₁ v₁ w₁ = triBary u₂ v₂ w₂ := hBary₁.trans hBary₂.symm
      have hg_in : triBary u₁ v₁ w₁ ∈ triVertSet τ₁ ∩ triVertSet τ₂ := by
        rw [hV₁, hV₂]
        dsimp only [sectorSet]
        rw [← hg_eq]
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      have hu2_mem : u₂ ∈ ({u₁, v₁, w₁} : Set R3) := hSet12 ▸ Or.inl rfl
      have hv2_mem : v₂ ∈ ({u₁, v₁, w₁} : Set R3) := hSet12 ▸ Or.inr (Or.inl rfl)
      have hw2_mem : w₂ ∈ ({u₁, v₁, w₁} : Set R3) := hSet12 ▸ Or.inr (Or.inr rfl)
      have hCenterCase : lw = 1 / 3 → lv = 1 / 3 → lu = 1 / 3 →
          (lu • u₁ + lv • v₁ + lw • w₁) ∈ convexHull ℝ (triVertSet τ₁ ∩ triVertSet τ₂) := by
        intro hlw3 hlv3 hlu3
        have hEqG : lu • u₁ + lv • v₁ + lw • w₁ = triBary u₁ v₁ w₁ := by
          rw [hlw3, hlv3, hlu3]
          ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEqG]
        exact subset_convexHull ℝ _ hg_in
      rcases hu2_mem with hu2 | hu2 | hu2 <;>
      rcases hv2_mem with hv2 | hv2 | hv2 <;>
      rcases hw2_mem with hw2 | hw2 | hw2 <;>
      subst u₂ <;> subst v₂ <;> subst w₂
      
      all_goals try (exact False.elim (hu₂v₂ rfl))
      all_goals try (exact False.elim (hv₂w₂ rfl))
      all_goals try (exact False.elim (hw₂u₂ rfl))
      · 
        have hVeq : triVertSet τ₁ ∩ triVertSet τ₂ = triVertSet τ₁ := by rw [hV₁, hV₂, Set.inter_self]
        rw [hVeq]; exact hy₁
      · 
        have hOrd₂ : 0 ≤ lv ∧ lv ≤ lw ∧ lw ≤ lu := by
          refine (hSectorHullIff hNC₂_u (show lu + lw + lv = 1 by linarith)).mp ?_
          have hComb : lu • u₁ + lw • w₁ + lv • v₁ = lu • u₁ + lv • v₁ + lw • w₁ := by abel
          rw [hComb, ← hV₂]; exact hy₂
        have hlvw : lv = lw := by linarith
        have hu1_in : u₁ ∈ triVertSet τ₁ ∩ triVertSet τ₂ := by
          rw [hV₁, hV₂]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        have hEqSeg : lu • u₁ + lv • v₁ + lw • w₁ = (3 * lw) • triBary u₁ v₁ w₁ + (lu - lw) • u₁ := by
          rw [hlvw]; ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEqSeg]
        exact (convex_convexHull ℝ _ (subset_convexHull ℝ _ hg_in) (subset_convexHull ℝ _ hu1_in)
          (by linarith) (by linarith) (by linarith))
      · 
        have hOrd₂ : 0 ≤ lw ∧ lw ≤ lu ∧ lu ≤ lv := by
          refine (hSectorHullIff hNC₂_u (show lv + lu + lw = 1 by linarith)).mp ?_
          have hComb : lv • v₁ + lu • u₁ + lw • w₁ = lu • u₁ + lv • v₁ + lw • w₁ := by abel
          rw [hComb, ← hV₂]; exact hy₂
        have hluv : lu = lv := by linarith
        have hm_in : edgeMid u₁ v₁ ∈ triVertSet τ₁ ∩ triVertSet τ₂ := by
          rw [hV₁, hV₂]
          exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (hEdgeMid_comm u₁ v₁))⟩
        have hEqSeg : lu • u₁ + lv • v₁ + lw • w₁ =
            (3 * lw) • triBary u₁ v₁ w₁ + (2 * (lv - lw)) • edgeMid u₁ v₁ := by
          rw [hluv]; ext i; simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEqSeg]
        exact (convex_convexHull ℝ _ (subset_convexHull ℝ _ hg_in) (subset_convexHull ℝ _ hm_in)
          (by linarith) (by linarith) (by linarith))
      · 
        have hOrd₂ : 0 ≤ lu ∧ lu ≤ lw ∧ lw ≤ lv := by
          refine (hSectorHullIff hNC₂_u (show lv + lw + lu = 1 by linarith)).mp ?_
          have hComb : lv • v₁ + lw • w₁ + lu • u₁ = lu • u₁ + lv • v₁ + lw • w₁ := by abel
          rw [hComb, ← hV₂]; exact hy₂
        exact hCenterCase (by linarith) (by linarith) (by linarith)
      · 
        have hOrd₂ : 0 ≤ lv ∧ lv ≤ lu ∧ lu ≤ lw := by
          refine (hSectorHullIff hNC₂_u (show lw + lu + lv = 1 by linarith)).mp ?_
          have hComb : lw • w₁ + lu • u₁ + lv • v₁ = lu • u₁ + lv • v₁ + lw • w₁ := by abel
          rw [hComb, ← hV₂]; exact hy₂
        exact hCenterCase (by linarith) (by linarith) (by linarith)
      · 
        have hOrd₂ : 0 ≤ lu ∧ lu ≤ lv ∧ lv ≤ lw := by
          refine (hSectorHullIff hNC₂_u (show lw + lv + lu = 1 by linarith)).mp ?_
          have hComb : lw • w₁ + lv • v₁ + lu • u₁ = lu • u₁ + lv • v₁ + lw • w₁ := by abel
          rw [hComb, ← hV₂]; exact hy₂
        exact hCenterCase (by linarith) (by linarith) (by linarith)
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  
  have hThreeElemEq : ∀ {a b c x y z : R3},
      a ≠ b → b ≠ c → c ≠ a →
      ({a, b, c} : Set R3) ⊆ ({x, y, z} : Set R3) →
      ({a, b, c} : Set R3) = ({x, y, z} : Set R3) := by
    intro a b c x y z hab hbc hca hSub
    have ha := hSub (Or.inl rfl)
    have hb := hSub (Or.inr (Or.inl rfl))
    have hc := hSub (Or.inr (Or.inr rfl))
    apply Set.Subset.antisymm hSub
    intro q hq
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
    all_goals try (exact False.elim (hab rfl))
    all_goals try (exact False.elim (hbc rfl))
    all_goals try (exact False.elim (hca rfl))
    all_goals (rcases hq with rfl | rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])

  have hOldVertMem : ∀ {v : R3}, v ∈ annSurfVerts K → ∀ t' ∈ K,
      v ∈ annTriSet t' ↔ v ∈ triVertSet t' := by
    intro v hv t' ht'
    constructor
    · intro hvt'
      have hv_flat : v ∈ K.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
        simpa only [annSurfVerts, List.mem_dedup] using hv
      rcases List.mem_flatMap.mp hv_flat with ⟨t₀, ht₀, hvt₀⟩
      have hvt₀_set : v ∈ triVertSet t₀ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
        exact hvt₀
      have hInter : v ∈ convexHull ℝ (triVertSet t₀ ∩ triVertSet t') := by
        rw [← hInterK t₀ ht₀ t' ht']
        exact ⟨subset_convexHull ℝ _ hvt₀_set, hvt'⟩
      have hNC₀ := hNCK t₀ ht₀
      rcases hvt₀_set with rfl | rfl | rfl
      · have h := (hMemSubHull hNC₀ Set.inter_subset_left (show (0:ℝ) ≤ 1 by norm_num)
          (le_refl 0) (le_refl 0) (by norm_num)).mp (by simpa using hInter)
        exact (h.1 one_pos).2
      · have h := (hMemSubHull hNC₀ Set.inter_subset_left (le_refl 0)
          (show (0:ℝ) ≤ 1 by norm_num) (le_refl 0) (by norm_num)).mp (by simpa using hInter)
        exact (h.2.1 one_pos).2
      · have h := (hMemSubHull hNC₀ Set.inter_subset_left (le_refl 0) (le_refl 0)
          (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)).mp (by simpa using hInter)
        exact (h.2.2 one_pos).2
    · exact fun h => subset_convexHull ℝ _ h

  have hThirdVert : ∀ {t : AnnTri3} {u w : R3},
      ¬ Collinear ℝ (triVertSet t) → u ∈ triVertSet t → w ∈ triVertSet t → u ≠ w →
      ∃ r : R3, ({u, w, r} : Set R3) = triVertSet t := by
    intro ⟨a, b, c⟩ u w hNC hu hw huw
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct hNC
    rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> subst u <;> subst w
    all_goals try (exact False.elim (huw rfl))
    · exact ⟨c, rfl⟩
    · exact ⟨b, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨c, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨a, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨b, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨a, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩

  have hEdgeMidMem : ∀ {t : AnnTri3}, t ∈ K → ∀ {u w : R3},
      u ∈ triVertSet t → w ∈ triVertSet t → u ≠ w →
      ∀ t' ∈ K, edgeMid u w ∈ annTriSet t' ↔ u ∈ triVertSet t' ∧ w ∈ triVertSet t' := by
    intro t ht u w hu hw huw t' ht'
    constructor
    · intro hm'
      obtain ⟨r, hrSet⟩ := hThirdVert (hNCK t ht) hu hw huw
      have hNC_uwr : ¬ Collinear ℝ ({u, w, r} : Set R3) := hrSet.symm ▸ hNCK t ht
      have hm_t : edgeMid u w ∈ annTriSet t := hEdgeMidInHull hu hw
      have hm_inter : edgeMid u w ∈ convexHull ℝ (triVertSet t ∩ triVertSet t') := by
        rw [← hInterK t ht t' ht']; exact ⟨hm_t, hm'⟩
      have hm_comb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w + (0 : ℝ) • r = edgeMid u w := by
        ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hSub_uwr : triVertSet t ∩ triVertSet t' ⊆ ({u, w, r} : Set R3) :=
        hrSet ▸ Set.inter_subset_left
      rw [← hm_comb] at hm_inter
      obtain ⟨hu_in, hw_in, _⟩ := (hMemSubHull hNC_uwr hSub_uwr
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hm_inter
      exact ⟨(hu_in (by norm_num)).2, (hw_in (by norm_num)).2⟩
    · rintro ⟨hu', hw'⟩
      exact hEdgeMidInHull hu' hw'

  have hEdgeMidNotInTriVerts : ∀ {t : AnnTri3}, ¬ Collinear ℝ (triVertSet t) →
      ∀ {u w : R3}, u ∈ triVertSet t → w ∈ triVertSet t → u ≠ w →
      edgeMid u w ∉ triVertSet t := by
    intro t hNC u w hu hw huw hm_in
    obtain ⟨r, hrSet⟩ := hThirdVert hNC hu hw huw
    have hNC_uwr : ¬ Collinear ℝ ({u, w, r} : Set R3) := hrSet.symm ▸ hNC
    have hm_set : edgeMid u w ∈ ({u, w, r} : Set R3) := hrSet.symm ▸ hm_in
    have hm_comb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w + (0 : ℝ) • r = edgeMid u w := by
      ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rcases hm_set with hEq | hEq | hEq
    · have h := hBaryUnique hNC_uwr (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (1:ℝ) + 0 + 0 = 1 by norm_num) (by rw [hm_comb, hEq]; simp)
      linarith [h.1]
    · have h := hBaryUnique hNC_uwr (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (0:ℝ) + 1 + 0 = 1 by norm_num) (by rw [hm_comb, hEq]; simp)
      linarith [h.1]
    · have h := hBaryUnique hNC_uwr (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (0:ℝ) + 0 + 1 = 1 by norm_num) (by rw [hm_comb, hEq]; simp)
      linarith [h.1]

  have hEdgeMidNotOld : ∀ {t : AnnTri3}, t ∈ K → ∀ {u w : R3},
      u ∈ triVertSet t → w ∈ triVertSet t → u ≠ w →
      edgeMid u w ∉ annSurfVerts K := by
    intro t ht u w hu hw huw hOld
    have hm_t : edgeMid u w ∈ annTriSet t := (hEdgeMidMem ht hu hw huw t ht).mpr ⟨hu, hw⟩
    exact hEdgeMidNotInTriVerts (hNCK t ht) hu hw huw ((hOldVertMem hOld t ht).mp hm_t)

  have hEdgeMidEqIff : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K →
      ∀ {u₁ w₁ u₂ w₂ : R3},
      u₁ ∈ triVertSet t₁ → w₁ ∈ triVertSet t₁ → u₁ ≠ w₁ →
      u₂ ∈ triVertSet t₂ → w₂ ∈ triVertSet t₂ → u₂ ≠ w₂ →
      (edgeMid u₁ w₁ = edgeMid u₂ w₂ ↔ (u₁ = u₂ ∧ w₁ = w₂) ∨ (u₁ = w₂ ∧ w₁ = u₂)) := by
    intro t₁ t₂ ht₁ ht₂ u₁ w₁ u₂ w₂ hu₁ hw₁ huw₁ hu₂ hw₂ huw₂
    constructor
    · intro hEq
      have hm₂_in : edgeMid u₁ w₁ ∈ convexHull ℝ ({u₂, w₂} : Set R3) := by
        rw [hEq]
        exact hEdgeMidInHull (Or.inl rfl) (Or.inr rfl)
      have hSub₂ : ({u₂, w₂} : Set R3) ⊆ triVertSet t₂ := by
        intro x hx; rcases hx with rfl | rfl; exact hu₂; exact hw₂
      obtain ⟨hu₁_t2, hw₁_t2⟩ := (hEdgeMidMem ht₁ hu₁ hw₁ huw₁ t₂ ht₂).mp
        (convexHull_mono hSub₂ hm₂_in)
      obtain ⟨r₂, hr₂Set⟩ := hThirdVert (hNCK t₂ ht₂) hu₁_t2 hw₁_t2 huw₁
      have hNC₂ : ¬ Collinear ℝ ({u₁, w₁, r₂} : Set R3) := hr₂Set.symm ▸ hNCK t₂ ht₂
      have hm_comb : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • w₁ + (0 : ℝ) • r₂ = edgeMid u₁ w₁ := by
        ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← hm_comb] at hm₂_in
      obtain ⟨hu₁_pair, hw₁_pair, _⟩ := (hMemSubHull hNC₂ (hr₂Set ▸ hSub₂)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hm₂_in
      rcases hu₁_pair (by norm_num) with hu | hu <;>
      rcases hw₁_pair (by norm_num) with hw | hw <;>
      subst u₁ <;> subst w₁
      · exact False.elim (huw₁ rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (huw₁ rfl)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hEdgeMid_comm _ _

  have hCentroidMem : ∀ {t t' : AnnTri3}, t ∈ K → t' ∈ K →
      (triBary t.1 t.2.1 t.2.2 ∈ annTriSet t' ↔ triVertSet t = triVertSet t') := by
    intro t t' ht ht'
    let g := triBary t.1 t.2.1 t.2.2
    have hg_comb : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 = g := by
      ext i; simp only [g, triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hg_t : g ∈ annTriSet t :=
      (hMemTriHull t.1 t.2.1 t.2.2 g).mpr ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num,
        by norm_num, hg_comb.symm⟩
    constructor
    · intro hg_t'
      have hInter : g ∈ convexHull ℝ (triVertSet t ∩ triVertSet t') := by
        rw [← hInterK t ht t' ht']; exact ⟨hg_t, hg_t'⟩
      rw [← hg_comb] at hInter
      obtain ⟨h1, h2, h3⟩ := (hMemSubHull (hNCK t ht) Set.inter_subset_left
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hInter
      obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK t ht)
      refine hThreeElemEq hab hbc hca ?_
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact (h1 (by norm_num)).2
      · exact (h2 (by norm_num)).2
      · exact (h3 (by norm_num)).2
    · intro hEq
      dsimp only [annTriSet, triVertSet] at hEq hg_t ⊢
      rwa [← hEq]

  have hCentroidNotInTriVerts : ∀ {t : AnnTri3}, ¬ Collinear ℝ (triVertSet t) →
      triBary t.1 t.2.1 t.2.2 ∉ triVertSet t := by
    intro t hNC hg_in
    have hg_comb : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 =
        triBary t.1 t.2.1 t.2.2 := by
      ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rcases hg_in with hEq | hEq | hEq
    · have h := hBaryUnique hNC (show (1/3:ℝ) + 1/3 + 1/3 = 1 by norm_num)
        (show (1:ℝ) + 0 + 0 = 1 by norm_num) (by rw [hg_comb, hEq]; simp)
      linarith [h.1]
    · have h := hBaryUnique hNC (show (1/3:ℝ) + 1/3 + 1/3 = 1 by norm_num)
        (show (0:ℝ) + 1 + 0 = 1 by norm_num) (by rw [hg_comb, hEq]; simp)
      linarith [h.1]
    · have h := hBaryUnique hNC (show (1/3:ℝ) + 1/3 + 1/3 = 1 by norm_num)
        (show (0:ℝ) + 0 + 1 = 1 by norm_num) (by rw [hg_comb, hEq]; simp)
      linarith [h.1]

  have hCentroidNotOld : ∀ {t : AnnTri3}, t ∈ K → triBary t.1 t.2.1 t.2.2 ∉ annSurfVerts K := by
    intro t ht hOld
    have hg_t : triBary t.1 t.2.1 t.2.2 ∈ annTriSet t := (hCentroidMem ht ht).mpr rfl
    exact hCentroidNotInTriVerts (hNCK t ht) ((hOldVertMem hOld t ht).mp hg_t)

  have hCentroidNeEdgeMid : ∀ {t t' : AnnTri3}, t ∈ K → t' ∈ K →
      ∀ {u w : R3}, u ∈ triVertSet t' → w ∈ triVertSet t' → u ≠ w →
      triBary t.1 t.2.1 t.2.2 ≠ edgeMid u w := by
    intro t t' ht ht' u w hu hw huw hEq
    have hm_in : edgeMid u w ∈ convexHull ℝ ({u, w} : Set R3) :=
      hEdgeMidInHull (Or.inl rfl) (Or.inr rfl)
    have hSub' : ({u, w} : Set R3) ⊆ triVertSet t' := by
      intro x hx; rcases hx with rfl | rfl; exact hu; exact hw
    have hg_t' : triBary t.1 t.2.1 t.2.2 ∈ annTriSet t' := by
      rw [hEq]; exact convexHull_mono hSub' hm_in
    have hVeq : triVertSet t = triVertSet t' := (hCentroidMem ht ht').mp hg_t'
    have hSub_t : ({u, w} : Set R3) ⊆ triVertSet t := hVeq.symm ▸ hSub'
    have hg_comb : (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 =
        edgeMid u w := by
      rw [← hEq]; ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hg_comb] at hm_in
    obtain ⟨h1, h2, h3⟩ := (hMemSubHull (hNCK t ht) hSub_t
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hm_in
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK t ht)
    rcases h1 (by norm_num) with ha | ha <;>
    rcases h2 (by norm_num) with hb | hb <;>
    rcases h3 (by norm_num) with hc | hc
    all_goals try (exact hab (ha.trans hb.symm))
    all_goals try (exact hbc (hb.trans hc.symm))
    all_goals try (exact hca (hc.trans ha.symm))

  
  have hNoPillows : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K →
      triVertSet t₁ = triVertSet t₂ → t₁ = t₂ := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩ ht₁ ht₂ hVeq
    by_contra hne
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK (a, b, c) ht₁)
    obtain ⟨hxy, hyz, hzx⟩ := hTriDistinct (hNCK (x, y, z) ht₂)
    have hx_mem : x ∈ ({a, b, c} : Set R3) := by
      dsimp only [triVertSet] at hVeq; rw [hVeq]; exact Or.inl rfl
    have hy_mem : y ∈ ({a, b, c} : Set R3) := by
      dsimp only [triVertSet] at hVeq; rw [hVeq]; exact Or.inr (Or.inl rfl)
    have hz_mem : z ∈ ({a, b, c} : Set R3) := by
      dsimp only [triVertSet] at hVeq; rw [hVeq]; exact Or.inr (Or.inr rfl)
    have hDisjDir := hDisjOfNodupFlatMap hNodupK hDirNodupK (a, b, c) ht₁ (x, y, z) ht₂ hne
    have hOppFalse : (c, b) ∈ annLinkArrows K a → False := by
      intro hcb
      have ha_verts : a ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]
        exact ⟨(a, b, c), ht₁, by simp⟩
      have hbc_arr : (b, c) ∈ annLinkArrows K a := by
        simp only [annLinkArrows, List.mem_filterMap]
        exact ⟨(a, b, c), ht₁, by simp⟩
      obtain ⟨us, hus_nodup, _, hFanBranch⟩ := hFansK a ha_verts
      rcases hFanBranch with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
      · have hbc' := (hPerm.mem_iff).mp hbc_arr
        have hcb' := (hPerm.mem_iff).mp hcb
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hbc' hcb'
        rcases hbc' with ⟨i, hib, hic⟩
        rcases hcb' with ⟨j, hjc, hjb⟩
        have hij1 : (i.val + 1) % us.length = j.val :=
          (List.Nodup.getElem_inj_iff hus_nodup).mp (hic.trans hjc.symm)
        have hji1 : (j.val + 1) % us.length = i.val :=
          (List.Nodup.getElem_inj_iff hus_nodup).mp (hjb.trans hib.symm)
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases hi_wrap : i.val + 1 < us.length <;> by_cases hj_wrap : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi_wrap] at hij1
          rw [Nat.mod_eq_of_lt hj_wrap] at hji1
          omega
        · rw [Nat.mod_eq_of_lt hi_wrap] at hij1
          have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at hji1
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at hij1
          rw [Nat.mod_eq_of_lt hj_wrap] at hji1
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at hij1
          omega
      · have hbc' := (hPerm.mem_iff).mp hbc_arr
        have hcb' := (hPerm.mem_iff).mp hcb
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hbc' hcb'
        rcases hbc' with ⟨i, hib, hic⟩
        rcases hcb' with ⟨j, hjc, hjb⟩
        have hij1 : i.val + 1 = j.val :=
          (List.Nodup.getElem_inj_iff hus_nodup).mp (hic.trans hjc.symm)
        have hji1 : j.val + 1 = i.val :=
          (List.Nodup.getElem_inj_iff hus_nodup).mp (hjb.trans hib.symm)
        omega
    rcases hx_mem with hx | hx | hx <;>
    rcases hy_mem with hy | hy | hy <;>
    rcases hz_mem with hz | hz | hz <;>
    subst x <;> subst y <;> subst z
    all_goals try (exact hxy rfl)
    all_goals try (exact hyz rfl)
    all_goals try (exact hzx rfl)
    · exact hne rfl
    · 
      apply hOppFalse
      simp only [annLinkArrows, List.mem_filterMap]
      exact ⟨(a, c, b), ht₂, by simp⟩
    · 
      apply hOppFalse
      simp only [annLinkArrows, List.mem_filterMap]
      refine ⟨(b, a, c), ht₂, ?_⟩
      simp [hab]
    · 
      exact hDisjDir (a, b) (by simp) (by simp)
    · 
      exact hDisjDir (a, b) (by simp) (by simp)
    · 
      apply hOppFalse
      simp only [annLinkArrows, List.mem_filterMap]
      refine ⟨(c, b, a), ht₂, ?_⟩
      simp [hab, hca.symm]

  have hCentroidInj : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K →
      (triBary t₁.1 t₁.2.1 t₁.2.2 = triBary t₂.1 t₂.2.1 t₂.2.2 ↔ t₁ = t₂) := by
    intro t₁ t₂ ht₁ ht₂
    constructor
    · intro hEq
      have hg₂ : triBary t₁.1 t₁.2.1 t₁.2.2 ∈ annTriSet t₂ := by
        rw [hEq]; exact (hCentroidMem ht₂ ht₂).mpr rfl
      exact hNoPillows ht₁ ht₂ ((hCentroidMem ht₁ ht₂).mp hg₂)
    · rintro rfl; rfl

  
  have hSevenPtsNodup : ∀ {t : AnnTri3}, t ∈ K →
      ([triBary t.1 t.2.1 t.2.2, t.1, edgeMid t.1 t.2.1, t.2.1,
        edgeMid t.2.1 t.2.2, t.2.2, edgeMid t.2.2 t.1] : List R3).Nodup := by
    intro ⟨a, b, c⟩ ht
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK (a, b, c) ht)
    have ha_in : a ∈ triVertSet (a, b, c) := Or.inl rfl
    have hb_in : b ∈ triVertSet (a, b, c) := Or.inr (Or.inl rfl)
    have hc_in : c ∈ triVertSet (a, b, c) := Or.inr (Or.inr rfl)
    have hNC := hNCK (a, b, c) ht
    have hg_not_v := hCentroidNotInTriVerts hNC
    have hg_ne_a : triBary a b c ≠ a := fun h => hg_not_v (Or.inl h)
    have hg_ne_b : triBary a b c ≠ b := fun h => hg_not_v (Or.inr (Or.inl h))
    have hg_ne_c : triBary a b c ≠ c := fun h => hg_not_v (Or.inr (Or.inr h))
    have hg_ne_mab := hCentroidNeEdgeMid ht ht ha_in hb_in hab
    have hg_ne_mbc := hCentroidNeEdgeMid ht ht hb_in hc_in hbc
    have hg_ne_mca := hCentroidNeEdgeMid ht ht hc_in ha_in hca
    have hmab_not := hEdgeMidNotInTriVerts hNC ha_in hb_in hab
    have hmbc_not := hEdgeMidNotInTriVerts hNC hb_in hc_in hbc
    have hmca_not := hEdgeMidNotInTriVerts hNC hc_in ha_in hca
    have hmab_ne_mbc : edgeMid a b ≠ edgeMid b c := by
      intro hEq
      rcases (hEdgeMidEqIff ht ht ha_in hb_in hab hb_in hc_in hbc).mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hca h1.symm
    have hmab_ne_mca : edgeMid a b ≠ edgeMid c a := by
      intro hEq
      rcases (hEdgeMidEqIff ht ht ha_in hb_in hab hc_in ha_in hca).mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca h1.symm
      · exact hbc h2
    have hmbc_ne_mca : edgeMid b c ≠ edgeMid c a := by
      intro hEq
      rcases (hEdgeMidEqIff ht ht hb_in hc_in hbc hc_in ha_in hca).mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h1
      · exact hab h1.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hg_ne_a, hg_ne_mab, hg_ne_b, hg_ne_mbc, hg_ne_c, hg_ne_mca⟩,
            ⟨fun h => hmab_not (Or.inl h.symm), hab, fun h => hmbc_not (Or.inl h.symm), hca.symm,
              fun h => hmca_not (Or.inl h.symm)⟩,
            ⟨fun h => hmab_not (Or.inr (Or.inl h)), hmab_ne_mbc,
              fun h => hmab_not (Or.inr (Or.inr h)), hmab_ne_mca⟩,
            ⟨fun h => hmbc_not (Or.inr (Or.inl h.symm)), hbc,
              fun h => hmca_not (Or.inr (Or.inl h.symm))⟩,
            ⟨fun h => hmbc_not (Or.inr (Or.inr h)), hmbc_ne_mca⟩,
            fun h => hmca_not (Or.inr (Or.inr h.symm))⟩

  have hSubdivTriNodup : ∀ {t : AnnTri3}, t ∈ K →
      (barySubdivTri t).Nodup ∧ (annDirEdges (barySubdivTri t)).Nodup := by
    intro t ht
    let L : List R3 := [triBary t.1 t.2.1 t.2.2, t.1, edgeMid t.1 t.2.1, t.2.1,
      edgeMid t.2.1 t.2.2, t.2.2, edgeMid t.2.2 t.1]
    have hL : L.Nodup := hSevenPtsNodup ht
    have hLen : L.length = 7 := rfl
    let f : Fin 7 → R3 := fun k => L[k.val]'(hLen.symm ▸ k.isLt)
    have hf : Function.Injective f := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hL).mp hij)
    let idxTris : List (Fin 7 × Fin 7 × Fin 7) :=
      [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 1)]
    have hIdxTris : idxTris.Nodup := by decide
    have hMapTris : idxTris.map (fun q => (f q.1, f q.2.1, f q.2.2)) = barySubdivTri t := rfl
    have hInj3 : Function.Injective (fun q : Fin 7 × Fin 7 × Fin 7 => (f q.1, f q.2.1, f q.2.2)) := by
      rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext (hf hEq.1) (Prod.ext (hf hEq.2.1) (hf hEq.2.2))
    let idxEdges : List (Fin 7 × Fin 7) :=
      idxTris.flatMap (fun q => [(q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)])
    have hIdxEdges : idxEdges.Nodup := by decide
    have hMapEdges : idxEdges.map (fun e => (f e.1, f e.2)) = annDirEdges (barySubdivTri t) := rfl
    have hInj2 : Function.Injective (fun e : Fin 7 × Fin 7 => (f e.1, f e.2)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext (hf hEq.1) (hf hEq.2)
    exact ⟨hMapTris ▸ hIdxTris.map hInj3, hMapEdges ▸ hIdxEdges.map hInj2⟩

  have hNodup₁ : K₁.Nodup := by
    refine hNodupFlatMap hNodupK (fun t ht => (hSubdivTriNodup ht).1) ?_
    intro t₁ ht₁ t₂ ht₂ ht12 τ hτ₁ hτ₂
    obtain ⟨_, _, _, _, hg₁, _⟩ := hSubdivPerm t₁ τ hτ₁
    obtain ⟨_, _, _, _, hg₂, _⟩ := hSubdivPerm t₂ τ hτ₂
    exact ht12 ((hCentroidInj ht₁ ht₂).mp (hg₁.symm.trans hg₂))

  have hSubdivEdgeClass : ∀ {t : AnnTri3}, t ∈ K → ∀ e ∈ annDirEdges (barySubdivTri t),
      (e.1 = triBary t.1 t.2.1 t.2.2 ∨ e.2 = triBary t.1 t.2.1 t.2.2) ∨
      (∃ u w : R3, (u, w) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∧
        u ∈ triVertSet t ∧ w ∈ triVertSet t ∧ u ≠ w ∧ u ∈ annSurfVerts K ∧ w ∈ annSurfVerts K ∧
        (e = (u, edgeMid u w) ∨ e = (edgeMid u w, w))) := by
    intro ⟨a, b, c⟩ ht e he
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK (a, b, c) ht)
    have ha_old : a ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    have hb_old : b ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    have hc_old : c ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    simp only [annDirEdges, barySubdivTri, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨a, b, by simp, Or.inl rfl, Or.inr (Or.inl rfl), hab, ha_old, hb_old, Or.inl rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨a, b, by simp, Or.inl rfl, Or.inr (Or.inl rfl), hab, ha_old, hb_old, Or.inr rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨b, c, by simp, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc, hb_old, hc_old, Or.inl rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨b, c, by simp, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc, hb_old, hc_old, Or.inr rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨c, a, by simp, Or.inr (Or.inr rfl), Or.inl rfl, hca, hc_old, ha_old, Or.inl rfl⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨c, a, by simp, Or.inr (Or.inr rfl), Or.inl rfl, hca, hc_old, ha_old, Or.inr rfl⟩
    · exact Or.inl (Or.inr rfl)

  have hCentroidNotEndpoint : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K → t₁ ≠ t₂ →
      ∀ e ∈ annDirEdges (barySubdivTri t₂),
      e.1 ≠ triBary t₁.1 t₁.2.1 t₁.2.2 ∧ e.2 ≠ triBary t₁.1 t₁.2.1 t₁.2.2 := by
    intro t₁ t₂ ht₁ ht₂ ht12 e he₂
    
    have hEndIn : e.1 ∈ annTriSet t₂ ∧ e.2 ∈ annTriSet t₂ := by
      rcases List.mem_flatMap.mp he₂ with ⟨τ, hτ, heτ⟩
      have hSub := hSubTri_sub τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heτ
      rcases heτ with rfl | rfl | rfl
      · exact ⟨hSub (subset_convexHull ℝ _ (Or.inl rfl)),
               hSub (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hSub (subset_convexHull ℝ _ (Or.inr (Or.inl rfl))),
               hSub (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))⟩
      · exact ⟨hSub (subset_convexHull ℝ _ (Or.inr (Or.inr rfl))),
               hSub (subset_convexHull ℝ _ (Or.inl rfl))⟩
    refine ⟨fun h1 => ht12 (hNoPillows ht₁ ht₂ ((hCentroidMem ht₁ ht₂).mp (h1 ▸ hEndIn.1))),
            fun h2 => ht12 (hNoPillows ht₁ ht₂ ((hCentroidMem ht₁ ht₂).mp (h2 ▸ hEndIn.2)))⟩

  have hDirNodup₁ : (annDirEdges K₁).Nodup := by
    have hAssoc : annDirEdges K₁ = K.flatMap (fun t => annDirEdges (barySubdivTri t)) := by
      dsimp only [K₁, barySubdivSurf, annDirEdges]
      rw [List.flatMap_assoc]
    rw [hAssoc]
    refine hNodupFlatMap hNodupK (fun t ht => (hSubdivTriNodup ht).2) ?_
    intro t₁ ht₁ t₂ ht₂ ht12 e he₁ he₂
    rcases hSubdivEdgeClass ht₁ e he₁ with (hg1 | hg1) | ⟨u₁, w₁, huw₁_dir, hu₁, hw₁, huw₁_ne, hu₁_old, hw₁_old, he₁_form⟩
    · exact (hCentroidNotEndpoint ht₁ ht₂ ht12 e he₂).1 hg1
    · exact (hCentroidNotEndpoint ht₁ ht₂ ht12 e he₂).2 hg1
    · rcases hSubdivEdgeClass ht₂ e he₂ with (hg2 | hg2) | ⟨u₂, w₂, huw₂_dir, hu₂, hw₂, huw₂_ne, hu₂_old, _, he₂_form⟩
      · exact (hCentroidNotEndpoint ht₂ ht₁ ht12.symm e he₁).1 hg2
      · exact (hCentroidNotEndpoint ht₂ ht₁ ht12.symm e he₁).2 hg2
      · have hDisjK := hDisjOfNodupFlatMap hNodupK hDirNodupK t₁ ht₁ t₂ ht₂ ht12
        rcases he₁_form with rfl | rfl <;> rcases he₂_form with hEq | hEq
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨hu12, hmEq⟩
          subst u₂
          have hwEq := hEdgeMid_inj_left u₁ w₁ w₂ hmEq
          subst w₂
          exact hDisjK (u₁, w₁) huw₁_dir huw₂_dir
        · simp only [Prod.mk.injEq] at hEq
          exact hEdgeMidNotOld ht₂ hu₂ hw₂ huw₂_ne (hEq.1 ▸ hu₁_old)
        · simp only [Prod.mk.injEq] at hEq
          exact hEdgeMidNotOld ht₁ hu₁ hw₁ huw₁_ne (hEq.1.symm ▸ hu₂_old)
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨hmEq, hw12⟩
          subst w₂
          have huEq := hEdgeMid_inj_right u₁ u₂ w₁ hmEq
          subst u₂
          exact hDisjK (u₁, w₁) huw₁_dir huw₂_dir

  
  have hSubtriInterSubHull : ∀ {t : AnnTri3}, t ∈ K →
      ∀ {S : Set R3}, S ⊆ triVertSet t → ¬ (triVertSet t ⊆ S) →
      ∀ τ ∈ barySubdivTri t,
      annTriSet τ ∩ convexHull ℝ S ⊆ convexHull ℝ (triVertSet τ ∩ convexHull ℝ S) := by
    intro t ht S hS hNotFull τ hτ z ⟨hzτ, hzS⟩
    obtain ⟨u, v, w, hP, _, hV⟩ := hSubdivPerm t τ hτ
    obtain ⟨hSet, _⟩ := hPermSetEq hP
    have hNC_u : ¬ Collinear ℝ ({u, v, w} : Set R3) := hSet.symm ▸ hNCK t ht
    have hSu : S ⊆ ({u, v, w} : Set R3) := hSet.symm ▸ hS
    have hτ_sec : z ∈ convexHull ℝ (sectorSet u v w) := by
      dsimp only [annTriSet, triVertSet] at hzτ hV; rwa [hV] at hzτ
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ :=
      (hMemTriHull (triBary u v w) u (edgeMid u v) z).mp hτ_sec
    have hRewrite : α • triBary u v w + β • u + γ • edgeMid u v =
        (α / 3 + β + γ / 2) • u + (α / 3 + γ / 2) • v + (α / 3) • w := by
      ext i; simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hRewrite] at hzS
    obtain ⟨huS, hvS, hwS⟩ := (hMemSubHull hNC_u hSu
      (by linarith) (by linarith) (by linarith) (by linarith)).mp hzS
    have hα0 : α = 0 := by
      by_contra hα_ne
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα_ne)
      apply hNotFull
      dsimp only [triVertSet]
      rw [← hSet]
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact huS (by linarith)
      · exact hvS (by linarith)
      · exact hwS (by linarith)
    have hbg : β + γ = 1 := by linarith
    have hComb0 : α • triBary u v w + β • u + γ • edgeMid u v = β • u + γ • edgeMid u v := by
      rw [hα0, zero_smul, zero_add]
    rw [hComb0]
    by_cases hβ_pos : 0 < β
    · have hu_in : u ∈ triVertSet τ ∩ convexHull ℝ S :=
        ⟨hV ▸ Or.inr (Or.inl rfl), subset_convexHull ℝ S (huS (by linarith))⟩
      by_cases hγ_pos : 0 < γ
      · have hm_in : edgeMid u v ∈ triVertSet τ ∩ convexHull ℝ S :=
          ⟨hV ▸ Or.inr (Or.inr rfl), hEdgeMidInHull (huS (by linarith)) (hvS (by linarith))⟩
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu_in) (subset_convexHull ℝ _ hm_in)
          hβ hγ hbg
      · have hγ0 : γ = 0 := by linarith
        have hβ1 : β = 1 := by linarith
        rw [hβ1, hγ0, one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ _ hu_in
    · have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      have hγ_pos : 0 < γ := by linarith
      have hm_in : edgeMid u v ∈ triVertSet τ ∩ convexHull ℝ S :=
        ⟨hV ▸ Or.inr (Or.inr rfl), hEdgeMidInHull (huS (by linarith)) (hvS (by linarith))⟩
      rw [hβ0, hγ1, zero_smul, one_smul, zero_add]
      exact subset_convexHull ℝ _ hm_in

  have hSegMidInter : ∀ {p q : R3}, p ≠ q →
      segment ℝ p (edgeMid p q) ∩ segment ℝ (edgeMid p q) q ⊆ {edgeMid p q} := by
    intro p q hpq z ⟨hz₁, hz₂⟩
    rw [segment_eq_image₂] at hz₁ hz₂
    rcases hz₁ with ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁, hs₁⟩, rfl⟩
    rcases hz₂ with ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂, hs₂⟩, hEq⟩
    dsimp only at ha₁ hb₁ hs₁ ha₂ hb₂ hs₂ hEq ⊢
    have hb1_eq : b₁ = 1 ∧ a₂ = 1 := by
      by_contra hnot
      apply hpq
      ext i
      have hi := congr_arg (fun x : R3 => x i) hEq
      simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hcoef : (1 - b₁ / 2 - a₂ / 2) * (p i - q i) = 0 := by
        linear_combination -hi - hs₁ * p i + hs₂ * q i
      rcases mul_eq_zero.mp hcoef with hzero | hpi
      · exfalso
        apply hnot
        exact ⟨by linarith, by linarith⟩
      · linarith
    have ha1_0 : a₁ = 0 := by linarith [hb1_eq.1]
    rw [Set.mem_singleton_iff, ha1_0, hb1_eq.1, zero_smul, one_smul, zero_add]

  have hInter₁ : ∀ τ₁ ∈ K₁, ∀ τ₂ ∈ K₁,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    rcases List.mem_flatMap.mp hτ₁ with ⟨t₁, ht₁, hτ₁_in⟩
    rcases List.mem_flatMap.mp hτ₂ with ⟨t₂, ht₂, hτ₂_in⟩
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      exact hIntraInter (hNCK t₁ ht₁) τ₁ hτ₁_in τ₂ hτ₂_in
    · apply Set.Subset.antisymm
      · rintro z ⟨hz₁, hz₂⟩
        let S : Set R3 := triVertSet t₁ ∩ triVertSet t₂
        have hzS : z ∈ convexHull ℝ S := by
          rw [← hInterK t₁ ht₁ t₂ ht₂]
          exact ⟨hSubTri_sub τ₁ hτ₁_in hz₁, hSubTri_sub τ₂ hτ₂_in hz₂⟩
        obtain ⟨hab₁, hbc₁, hca₁⟩ := hTriDistinct (hNCK t₁ ht₁)
        obtain ⟨hab₂, hbc₂, hca₂⟩ := hTriDistinct (hNCK t₂ ht₂)
        have hNotFull₁ : ¬ (triVertSet t₁ ⊆ S) := fun hFull =>
          ht_eq (hNoPillows ht₁ ht₂ (hThreeElemEq hab₁ hbc₁ hca₁ (hFull.trans Set.inter_subset_right)))
        have hNotFull₂ : ¬ (triVertSet t₂ ⊆ S) := fun hFull =>
          ht_eq (hNoPillows ht₁ ht₂ (hThreeElemEq hab₂ hbc₂ hca₂ (hFull.trans Set.inter_subset_left)).symm)
        have hzA₁ := hSubtriInterSubHull ht₁ Set.inter_subset_left hNotFull₁ τ₁ hτ₁_in ⟨hz₁, hzS⟩
        have hzA₂ := hSubtriInterSubHull ht₂ Set.inter_subset_right hNotFull₂ τ₂ hτ₂_in ⟨hz₂, hzS⟩
        
        
        have hS_cases : (∃ p : R3, S ⊆ {p}) ∨ (∃ p q : R3, p ≠ q ∧ S = {p, q}) := by
          by_cases ha : t₁.1 ∈ S <;> by_cases hb : t₁.2.1 ∈ S <;> by_cases hc : t₁.2.2 ∈ S
          · exfalso; apply hNotFull₁; intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
          · refine Or.inr ⟨t₁.1, t₁.2.1, hab₁, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
            · rcases hx.1 with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact False.elim (hc hx)
            · rcases hx with rfl | rfl <;> assumption
          · refine Or.inr ⟨t₁.1, t₁.2.2, hca₁.symm, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
            · rcases hx.1 with rfl | rfl | rfl; exact Or.inl rfl; exact False.elim (hb hx); exact Or.inr rfl
            · rcases hx with rfl | rfl <;> assumption
          · refine Or.inl ⟨t₁.1, fun x hx => ?_⟩
            rcases hx.1 with rfl | rfl | rfl; rfl; exact False.elim (hb hx); exact False.elim (hc hx)
          · refine Or.inr ⟨t₁.2.1, t₁.2.2, hbc₁, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
            · rcases hx.1 with rfl | rfl | rfl; exact False.elim (ha hx); exact Or.inl rfl; exact Or.inr rfl
            · rcases hx with rfl | rfl <;> assumption
          · refine Or.inl ⟨t₁.2.1, fun x hx => ?_⟩
            rcases hx.1 with rfl | rfl | rfl; exact False.elim (ha hx); rfl; exact False.elim (hc hx)
          · refine Or.inl ⟨t₁.2.2, fun x hx => ?_⟩
            rcases hx.1 with rfl | rfl | rfl; exact False.elim (ha hx); exact False.elim (hb hx); rfl
          · refine Or.inl ⟨t₁.1, fun x hx => ?_⟩
            exfalso; rcases hx.1 with rfl | rfl | rfl <;> [exact ha hx; exact hb hx; exact hc hx]
        rcases hS_cases with ⟨p, hSp⟩ | ⟨p, q, hpq, hSpq⟩
        · have hSub1 : triVertSet τ₁ ∩ convexHull ℝ S ⊆ {p} := by
            intro x hx
            have hm := convexHull_mono hSp hx.2
            rwa [convexHull_singleton] at hm
          have hSub2 : triVertSet τ₂ ∩ convexHull ℝ S ⊆ {p} := by
            intro x hx
            have hm := convexHull_mono hSp hx.2
            rwa [convexHull_singleton] at hm
          have hzp : z = p := by
            have hm := convexHull_mono hSp hzS
            rwa [convexHull_singleton, Set.mem_singleton_iff] at hm
          subst z
          have hp1 : p ∈ triVertSet τ₁ := by
            by_contra hn1
            have hE : triVertSet τ₁ ∩ convexHull ℝ S ⊆ ∅ := fun x hx =>
              hn1 ((Set.mem_singleton_iff.mp (hSub1 hx)) ▸ hx.1)
            have hm := convexHull_mono hE hzA₁
            rwa [convexHull_empty] at hm
          have hp2 : p ∈ triVertSet τ₂ := by
            by_contra hn2
            have hE : triVertSet τ₂ ∩ convexHull ℝ S ⊆ ∅ := fun x hx =>
              hn2 ((Set.mem_singleton_iff.mp (hSub2 hx)) ▸ hx.1)
            have hm := convexHull_mono hE hzA₂
            rwa [convexHull_empty] at hm
          exact subset_convexHull ℝ _ ⟨hp1, hp2⟩
        · 
          let m := edgeMid p q
          have hpm : p ≠ m := fun h => hpq (by
            ext i; have hi := congr_arg (fun w : R3 => w i) h
            simp only [m, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith)
          have hmq : m ≠ q := fun h => hpq (by
            ext i; have hi := congr_arg (fun w : R3 => w i) h
            simp only [m, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith)
          have hHalfFor : ∀ {t : AnnTri3} {τ : AnnTri3}, t ∈ K → τ ∈ barySubdivTri t →
              ({p, q} : Set R3) ⊆ triVertSet t → ¬ (triVertSet t ⊆ ({p, q} : Set R3)) →
              triVertSet τ ∩ convexHull ℝ ({p, q} : Set R3) ⊆ {p, m} ∨
              triVertSet τ ∩ convexHull ℝ ({p, q} : Set R3) ⊆ {m, q} := by
            intro t τ ht hτ hpq_sub hNF
            obtain ⟨u, v, w, hP, _, hV⟩ := hSubdivPerm t τ hτ
            obtain ⟨hSet, hBary⟩ := hPermSetEq hP
            have hNC_u : ¬ Collinear ℝ ({u, v, w} : Set R3) := hSet.symm ▸ hNCK t ht
            obtain ⟨huv, _, _⟩ := hTriDistinct hNC_u
            have hpq_u : ({p, q} : Set R3) ⊆ ({u, v, w} : Set R3) := hSet.symm ▸ hpq_sub
            have hg_not : triBary u v w ∉ convexHull ℝ ({p, q} : Set R3) := by
              intro hg_in
              have hg_comb : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = triBary u v w := by
                ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [← hg_comb] at hg_in
              obtain ⟨h1, h2, h3⟩ := (hMemSubHull hNC_u hpq_u
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hg_in
              apply hNF; dsimp only [triVertSet]; rw [← hSet]
              intro x hx; rcases hx with rfl | rfl | rfl
              · exact h1 (by norm_num)
              · exact h2 (by norm_num)
              · exact h3 (by norm_num)
            have hu_iff : u ∈ convexHull ℝ ({p, q} : Set R3) → u ∈ ({p, q} : Set R3) := by
              intro hu_in
              have hu_comb : (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w = u := by simp
              rw [← hu_comb] at hu_in
              exact ((hMemSubHull hNC_u hpq_u (by norm_num) (le_refl 0) (le_refl 0)
                (by norm_num)).mp hu_in).1 one_pos
            have hm_eq : edgeMid u v ∈ convexHull ℝ ({p, q} : Set R3) → edgeMid u v = m := by
              intro hm_in
              have hm_comb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w = edgeMid u v := by
                ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              rw [← hm_comb] at hm_in
              obtain ⟨h1, h2, _⟩ := (hMemSubHull hNC_u hpq_u
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hm_in
              rcases h1 (by norm_num) with hu | hu <;> rcases h2 (by norm_num) with hv | hv
              · exact False.elim (huv (hu.trans hv.symm))
              · rw [hu, hv]
              · rw [hu, hv]; exact hEdgeMid_comm q p
              · exact False.elim (huv (hu.trans hv.symm))
            by_cases huq : u = q
            · refine Or.inr (fun x ⟨hxV, hxH⟩ => ?_)
              rw [hV] at hxV
              rcases hxV with hx | hx | hx <;> subst x
              · exact False.elim (hg_not hxH)
              · exact Or.inr huq
              · exact Or.inl (hm_eq hxH)
            · refine Or.inl (fun x ⟨hxV, hxH⟩ => ?_)
              rw [hV] at hxV
              rcases hxV with hx | hx | hx <;> subst x
              · exact False.elim (hg_not hxH)
              · rcases hu_iff hxH with hup | huq'
                · exact Or.inl hup
                · exact False.elim (huq huq')
              · exact Or.inr (hm_eq hxH)
          let A₁ := triVertSet τ₁ ∩ convexHull ℝ ({p, q} : Set R3)
          let A₂ := triVertSet τ₂ ∩ convexHull ℝ ({p, q} : Set R3)
          dsimp only [S] at hSpq hNotFull₁ hNotFull₂
          rw [hSpq] at hzA₁ hzA₂ hNotFull₁ hNotFull₂
          have hpq_sub₁ : ({p, q} : Set R3) ⊆ triVertSet t₁ := hSpq ▸ Set.inter_subset_left
          have hpq_sub₂ : ({p, q} : Set R3) ⊆ triVertSet t₂ := hSpq ▸ Set.inter_subset_right
          have hSubInter : A₁ ∩ A₂ ⊆ triVertSet τ₁ ∩ triVertSet τ₂ :=
            fun x ⟨hx₁, hx₂⟩ => ⟨hx₁.1, hx₂.1⟩
          change z ∈ convexHull ℝ (triVertSet τ₁ ∩ triVertSet τ₂)
          rcases hHalfFor ht₁ hτ₁_in hpq_sub₁ hNotFull₁ with hA₁_L | hA₁_R <;>
          rcases hHalfFor ht₂ hτ₂_in hpq_sub₂ hNotFull₂ with hA₂_L | hA₂_R
          · exact convexHull_mono hSubInter (hSubPairInter hpm hA₁_L hA₂_L ⟨hzA₁, hzA₂⟩)
          · have hz_seg₁ : z ∈ segment ℝ p m := by
              have hm := convexHull_mono hA₁_L hzA₁; rwa [convexHull_pair] at hm
            have hz_seg₂ : z ∈ segment ℝ m q := by
              have hm := convexHull_mono hA₂_R hzA₂; rwa [convexHull_pair] at hm
            have hzm : z = m := Set.mem_singleton_iff.mp (hSegMidInter hpq ⟨hz_seg₁, hz_seg₂⟩)
            subst z
            have hm1 : m ∈ A₁ := by
              by_contra hn1
              have hSub : A₁ ⊆ {p} := fun x hx => by
                rcases hA₁_L hx with hxp | hxm
                · exact hxp
                · exact False.elim (hn1 (hxm ▸ hx))
              have hm := convexHull_mono hSub hzA₁
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hpm hm.symm
            have hm2 : m ∈ A₂ := by
              by_contra hn2
              have hSub : A₂ ⊆ {q} := fun x hx => by
                rcases hA₂_R hx with hxm | hxq
                · exact False.elim (hn2 (hxm ▸ hx))
                · exact hxq
              have hm := convexHull_mono hSub hzA₂
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hmq hm
            exact subset_convexHull ℝ _ (hSubInter ⟨hm1, hm2⟩)
          · have hz_seg₁ : z ∈ segment ℝ m q := by
              have hm := convexHull_mono hA₁_R hzA₁; rwa [convexHull_pair] at hm
            have hz_seg₂ : z ∈ segment ℝ p m := by
              have hm := convexHull_mono hA₂_L hzA₂; rwa [convexHull_pair] at hm
            have hzm : z = m := Set.mem_singleton_iff.mp (hSegMidInter hpq ⟨hz_seg₂, hz_seg₁⟩)
            subst z
            have hm1 : m ∈ A₁ := by
              by_contra hn1
              have hSub : A₁ ⊆ {q} := fun x hx => by
                rcases hA₁_R hx with hxm | hxq
                · exact False.elim (hn1 (hxm ▸ hx))
                · exact hxq
              have hm := convexHull_mono hSub hzA₁
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hmq hm
            have hm2 : m ∈ A₂ := by
              by_contra hn2
              have hSub : A₂ ⊆ {p} := fun x hx => by
                rcases hA₂_L hx with hxp | hxm
                · exact hxp
                · exact False.elim (hn2 (hxm ▸ hx))
              have hm := convexHull_mono hSub hzA₂
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hpm hm.symm
            exact subset_convexHull ℝ _ (hSubInter ⟨hm1, hm2⟩)
          · exact convexHull_mono hSubInter (hSubPairInter hmq hA₁_R hA₂_R ⟨hzA₁, hzA₂⟩)
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

  
  
  
  have hFlatMapNil : ∀ {α β : Type} {l : List α} {f : α → List β},
      (∀ y ∈ l, f y = []) → l.flatMap f = [] := by
    intro α β l f hzero
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, hzero a List.mem_cons_self, List.nil_append]
      exact ih (fun y hy => hzero y (List.mem_cons_of_mem a hy))

  have hFlatMapUnique : ∀ {α β : Type} {l : List α} {f : α → List β} {x : α},
      l.Nodup → x ∈ l → (∀ y ∈ l, y ≠ x → f y = []) → l.flatMap f = f x := by
    intro α β l f x hl hx hzero
    induction l with
    | nil => cases hx
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hx with hxa | hx_as
      · subst a
        rw [hFlatMapNil (fun y hy =>
          hzero y (List.mem_cons_of_mem x hy) (fun hEq => ha_not (hEq ▸ hy))), List.append_nil]
      · have ha_ne : a ≠ x := fun hEq => ha_not (hEq ▸ hx_as)
        rw [hzero a List.mem_cons_self ha_ne, List.nil_append]
        exact ih has_nodup hx_as (fun y hy => hzero y (List.mem_cons_of_mem a hy))

  have hFlatMapTwo : ∀ {α β : Type} {l : List α} {f : α → List β} {x₁ x₂ : α},
      l.Nodup → x₁ ∈ l → x₂ ∈ l → x₁ ≠ x₂ →
      (∀ y ∈ l, y ≠ x₁ → y ≠ x₂ → f y = []) →
      (l.flatMap f).Perm (f x₁ ++ f x₂) := by
    intro α β l f x₁ x₂ hl hx₁ hx₂ h12 hzero
    induction l with
    | nil => cases hx₁
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rw [List.flatMap_cons]
      by_cases ha1 : a = x₁
      · subst a
        have hx₂_as : x₂ ∈ as := by
          rcases List.mem_cons.mp hx₂ with hEq | hmem
          · exact False.elim (h12 hEq.symm)
          · exact hmem
        have hRest : as.flatMap f = f x₂ :=
          hFlatMapUnique has_nodup hx₂_as (fun y hy hy2 =>
            hzero y (List.mem_cons_of_mem x₁ hy) (fun hy1 => ha_not (hy1 ▸ hy)) hy2)
        rw [hRest]
      · by_cases ha2 : a = x₂
        · subst a
          have hx₁_as : x₁ ∈ as := by
            rcases List.mem_cons.mp hx₁ with hEq | hmem
            · exact False.elim (ha1 hEq.symm)
            · exact hmem
          have hRest : as.flatMap f = f x₁ :=
            hFlatMapUnique has_nodup hx₁_as (fun y hy hy1 =>
              hzero y (List.mem_cons_of_mem x₂ hy) hy1 (fun hy2 => ha_not (hy2 ▸ hy)))
          rw [hRest]
          exact List.perm_append_comm
        · have hx₁_as : x₁ ∈ as := by
            rcases List.mem_cons.mp hx₁ with hEq | hmem
            · exact False.elim (ha1 hEq.symm)
            · exact hmem
          have hx₂_as : x₂ ∈ as := by
            rcases List.mem_cons.mp hx₂ with hEq | hmem
            · exact False.elim (ha2 hEq.symm)
            · exact hmem
          rw [hzero a List.mem_cons_self ha1 ha2, List.nil_append]
          exact ih has_nodup hx₁_as hx₂_as (fun y hy => hzero y (List.mem_cons_of_mem a hy))

  have hSingleTriArrow : ∀ (p0 p1 p2 z : R3),
      annLinkArrows [(p0, p1, p2)] z =
        if z = p0 then [(p1, p2)]
        else if z = p1 then [(p2, p0)]
        else if z = p2 then [(p0, p1)]
        else [] := by
    intro p0 p1 p2 z
    dsimp only [annLinkArrows, List.filterMap_cons, List.filterMap_nil]
    by_cases h0 : z = p0
    · rw [@decide_eq_true _ (Classical.propDecidable _) h0, if_pos h0]; rfl
    · rw [@decide_eq_false _ (Classical.propDecidable _) h0, if_neg h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : z = p1
      · rw [@decide_eq_true _ (Classical.propDecidable _) h1, if_pos h1]; rfl
      · rw [@decide_eq_false _ (Classical.propDecidable _) h1, if_neg h1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : z = p2
        · rw [@decide_eq_true _ (Classical.propDecidable _) h2, if_pos h2]; rfl
        · rw [@decide_eq_false _ (Classical.propDecidable _) h2, if_neg h2]; rfl

  have hLinkArrowsCons : ∀ (τ : AnnTri3) (rest : List AnnTri3) (z : R3),
      annLinkArrows (τ :: rest) z = annLinkArrows [τ] z ++ annLinkArrows rest z := by
    intro τ rest z
    dsimp only [annLinkArrows, List.filterMap_cons, List.filterMap_nil]
    cases (@decide (z = τ.1) (Classical.propDecidable _)) <;>
    cases (@decide (z = τ.2.1) (Classical.propDecidable _)) <;>
    cases (@decide (z = τ.2.2) (Classical.propDecidable _)) <;> rfl

  have hLinkArrowsSix : ∀ (τ₀ τ₁ τ₂ τ₃ τ₄ τ₅ : AnnTri3) (z : R3),
      annLinkArrows [τ₀, τ₁, τ₂, τ₃, τ₄, τ₅] z =
        annLinkArrows [τ₀] z ++ annLinkArrows [τ₁] z ++ annLinkArrows [τ₂] z ++
        annLinkArrows [τ₃] z ++ annLinkArrows [τ₄] z ++ annLinkArrows [τ₅] z := by
    intro τ₀ τ₁ τ₂ τ₃ τ₄ τ₅ z
    rw [hLinkArrowsCons τ₀ [τ₁, τ₂, τ₃, τ₄, τ₅],
        hLinkArrowsCons τ₁ [τ₂, τ₃, τ₄, τ₅],
        hLinkArrowsCons τ₂ [τ₃, τ₄, τ₅],
        hLinkArrowsCons τ₃ [τ₄, τ₅],
        hLinkArrowsCons τ₄ [τ₅]]
    simp only [List.append_assoc]

  have hLinkArrowsFlatSingleton : ∀ (L : List AnnTri3) (z : R3),
      annLinkArrows L z = L.flatMap (fun t => annLinkArrows [t] z) := by
    intro L z
    induction L with
    | nil => rfl
    | cons τ rest ih =>
      rw [hLinkArrowsCons, List.flatMap_cons, ih]

  let rotTri : AnnTri3 → AnnTri3 := fun t => (t.2.1, t.2.2, t.1)

  have hRotBarySubdivPerm : ∀ (t : AnnTri3), (barySubdivTri (rotTri t)).Perm (barySubdivTri t) := by
    intro ⟨a, b, c⟩
    have hg : (1 / 3 : ℝ) • (b + c + a) = (1 / 3 : ℝ) • (a + b + c) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    dsimp only [rotTri, barySubdivTri]
    rw [hg]
    let g : R3 := (1 / 3 : ℝ) • (a + b + c)
    let mab : R3 := (1 / 2 : ℝ) • (a + b)
    let mbc : R3 := (1 / 2 : ℝ) • (b + c)
    let mca : R3 := (1 / 2 : ℝ) • (c + a)
    change ([(g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)] ++ [(g, a, mab), (g, mab, b)]).Perm
      ([(g, a, mab), (g, mab, b)] ++ [(g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)])
    exact List.perm_append_comm

  have hRotArrowsPerm : ∀ (t : AnnTri3) (z : R3),
      (annLinkArrows (barySubdivTri (rotTri t)) z).Perm (annLinkArrows (barySubdivTri t) z) := by
    intro t z
    exact (hRotBarySubdivPerm t).filterMap _

  have hArrowsEmptyOfNotMem : ∀ (t' : AnnTri3) (z : R3),
      z ∉ annTriSet t' → annLinkArrows (barySubdivTri t') z = [] := by
    intro t' z hzNot
    by_contra hNe
    rcases List.exists_mem_of_ne_nil _ hNe with ⟨e, he⟩
    rw [hLinkArrowsFlatSingleton, List.mem_flatMap] at he
    rcases he with ⟨τ, hτ, heτ⟩
    have hSub := hSubTri_sub τ hτ
    rcases τ with ⟨p0, p1, p2⟩
    rw [hSingleTriArrow] at heτ
    by_cases h0 : z = p0
    · exact hzNot (hSub (subset_convexHull ℝ _ (Or.inl h0)))
    · rw [if_neg h0] at heτ
      by_cases h1 : z = p1
      · exact hzNot (hSub (subset_convexHull ℝ _ (Or.inr (Or.inl h1))))
      · rw [if_neg h1] at heτ
        by_cases h2 : z = p2
        · exact hzNot (hSub (subset_convexHull ℝ _ (Or.inr (Or.inr h2))))
        · rw [if_neg h2] at heτ
          exact List.not_mem_nil heτ

  
  have hSingleMidArrows : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      (annLinkArrows (barySubdivTri (u, v, w)) (edgeMid u v)).Perm
        [(v, triBary u v w), (triBary u v w, u)] := by
    intro u v w hNC
    let g := triBary u v w
    let muv := edgeMid u v
    let mvw := edgeMid v w
    let mwu := edgeMid w u
    have hmuv_not := hEdgeMidNotInTriVerts (t := (u, v, w)) hNC (Or.inl rfl) (Or.inr (Or.inl rfl)) (hTriDistinct hNC).1
    have hmuv_ne_u : muv ≠ u := fun h => hmuv_not (Or.inl h)
    have hmuv_ne_v : muv ≠ v := fun h => hmuv_not (Or.inr (Or.inl h))
    have hmuv_ne_w : muv ≠ w := fun h => hmuv_not (Or.inr (Or.inr h))
    have hmuv_ne_g : muv ≠ g := by
      intro hEq
      have hc1 : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w = muv := by
        ext i; simp only [muv, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc2 : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = g := by
        ext i; simp only [g, triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb := hBaryUnique hNC (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (1/3:ℝ) + 1/3 + 1/3 = 1 by norm_num) (by rw [hc1, hc2, hEq])
      linarith [hb.1]
    have hmuv_ne_mvw : muv ≠ mvw := by
      intro hEq
      have hc1 : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w = muv := by
        ext i; simp only [muv, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc2 : (0 : ℝ) • u + (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w = mvw := by
        ext i; simp only [mvw, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb := hBaryUnique hNC (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (0:ℝ) + 1/2 + 1/2 = 1 by norm_num) (by rw [hc1, hc2, hEq])
      linarith [hb.1]
    have hmuv_ne_mwu : muv ≠ mwu := by
      intro hEq
      have hc1 : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w = muv := by
        ext i; simp only [muv, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc2 : (1 / 2 : ℝ) • u + (0 : ℝ) • v + (1 / 2 : ℝ) • w = mwu := by
        ext i; simp only [mwu, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hb := hBaryUnique hNC (show (1/2:ℝ) + 1/2 + 0 = 1 by norm_num)
        (show (1/2:ℝ) + 0 + 1/2 = 1 by norm_num) (by rw [hc1, hc2, hEq])
      linarith [hb.2.1]
    have hEval : annLinkArrows (barySubdivTri (u, v, w)) muv = [(g, u), (v, g)] := by
      change annLinkArrows [(g, u, muv), (g, muv, v), (g, v, mvw), (g, mvw, w), (g, w, mwu), (g, mwu, u)] muv =
        [(g, u), (v, g)]
      rw [hLinkArrowsSix]
      simp only [hSingleTriArrow, hmuv_ne_g, hmuv_ne_u, hmuv_ne_v, hmuv_ne_w,
        hmuv_ne_mvw, hmuv_ne_mwu, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
    rw [hEval]
    exact List.Perm.swap (v, g) (g, u) []

  have hSingleOldArrows : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      annLinkArrows (barySubdivTri (u, v, w)) u =
        [(edgeMid u v, triBary u v w), (triBary u v w, edgeMid u w)] := by
    intro u v w hNC
    let g := triBary u v w
    let muv := edgeMid u v
    let mvw := edgeMid v w
    let mwu := edgeMid w u
    obtain ⟨huv, hvw, hwu⟩ := hTriDistinct hNC
    have hu_ne_g : u ≠ g := fun h => hCentroidNotInTriVerts (t := (u, v, w)) hNC (Or.inl h.symm)
    have hu_ne_muv : u ≠ muv := fun h =>
      hEdgeMidNotInTriVerts (t := (u, v, w)) hNC (Or.inl rfl) (Or.inr (Or.inl rfl)) huv (Or.inl h.symm)
    have hu_ne_mvw : u ≠ mvw := fun h =>
      hEdgeMidNotInTriVerts (t := (u, v, w)) hNC (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvw (Or.inl h.symm)
    have hu_ne_mwu : u ≠ mwu := fun h =>
      hEdgeMidNotInTriVerts (t := (u, v, w)) hNC (Or.inr (Or.inr rfl)) (Or.inl rfl) hwu (Or.inl h.symm)
    change annLinkArrows [(g, u, muv), (g, muv, v), (g, v, mvw), (g, mvw, w), (g, w, mwu), (g, mwu, u)] u =
      [(muv, g), (g, edgeMid u w)]
    rw [hLinkArrowsSix]
    simp only [hSingleTriArrow, hu_ne_g, huv, hwu.symm, hu_ne_muv, hu_ne_mvw, hu_ne_mwu,
      ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
    rw [show mwu = edgeMid u w from hEdgeMid_comm w u]

  
  have hDirTriMidArrows : ∀ {t' : AnnTri3}, t' ∈ K → ∀ {p q : R3},
      (p, q) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] →
      (annLinkArrows (barySubdivTri t') (edgeMid p q)).Perm
        [(q, triBary t'.1 t'.2.1 t'.2.2), (triBary t'.1 t'.2.1 t'.2.2, p)] := by
    intro ⟨a, b, c⟩ ht' p q hpq
    have hNC := hNCK (a, b, c) ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst p <;> subst q
    · exact hSingleMidArrows hNC
    · have hNC_rot : ¬ Collinear ℝ ({b, c, a} : Set R3) := by
        have hSet : ({b, c, a} : Set R3) = ({a, b, c} : Set R3) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hSet]
      have hg : triBary b c a = triBary a b c :=
        hTriBary_perm a b c b c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      rw [← hg]
      exact (hRotArrowsPerm (a, b, c) (edgeMid b c)).symm.trans (hSingleMidArrows hNC_rot)
    · have hNC_rot2 : ¬ Collinear ℝ ({c, a, b} : Set R3) := by
        have hSet : ({c, a, b} : Set R3) = ({a, b, c} : Set R3) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hSet]
      have hg : triBary c a b = triBary a b c :=
        hTriBary_perm a b c c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      rw [← hg]
      exact (hRotArrowsPerm (a, b, c) (edgeMid c a)).symm.trans
        ((hRotArrowsPerm (b, c, a) (edgeMid c a)).symm.trans (hSingleMidArrows hNC_rot2))

  have hPermFlatMap : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro α β l₁ l₂ f hp
    induction hp with
    | nil => exact List.Perm.nil
    | cons x _ ih =>
      simp only [List.flatMap_cons]
      exact (List.Perm.refl (f x)).append ih
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append (List.Perm.refl _)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  
  have hListEqOfGetElem : ∀ {α : Type} {l₁ l₂ : List α},
      l₁.length = l₂.length →
      (∀ (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k]'h₁ = l₂[k]'h₂) →
      l₁ = l₂ := by
    intro α l₁
    induction l₁ with
    | nil =>
      intro l₂ hlen _
      cases l₂
      · rfl
      · simp at hlen
    | cons a as ih =>
      intro l₂ hlen hget
      cases l₂ with
      | nil => simp at hlen
      | cons b bs =>
        have hab : a = b := hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hbs : as = bs := ih (Nat.succ.inj hlen) (fun k h₁ h₂ =>
          hget (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))
        rw [hab, hbs]

  let linPairs : List R3 → List (R3 × R3) := fun L => List.zipWith Prod.mk L L.tail

  have hLinPairsFinRange : ∀ (L : List R3),
      ((List.finRange (L.length - 1)).map fun i =>
        (L[i.val]'(by omega), L[i.val + 1]'(by omega))) = linPairs L := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
        have hStep : ((List.finRange ((a :: b :: bs).length - 1)).map fun i =>
            ((a :: b :: bs)[i.val]'(by omega), (a :: b :: bs)[i.val + 1]'(by omega))) =
            ((List.finRange (bs.length + 1)).map fun i =>
              ((a :: b :: bs)[i.val]'(Nat.lt_succ_of_lt i.isLt),
               (a :: b :: bs)[i.val + 1]'(Nat.succ_lt_succ i.isLt))) := rfl
        rw [hStep, List.finRange_succ, List.map_cons, List.map_map]
        change (a, b) :: ((List.finRange ((b :: bs).length - 1)).map fun i =>
          ((b :: bs)[i.val]'(by omega), (b :: bs)[i.val + 1]'(by omega))) =
          (a, b) :: linPairs (b :: bs)
        rw [ih]

  have hCycPairsFinRange : ∀ (u₀ : R3) (rest : List R3),
      ((List.finRange (u₀ :: rest).length).map fun i =>
        ((u₀ :: rest)[i.val]'i.isLt,
         (u₀ :: rest)[(i.val + 1) % (u₀ :: rest).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        linPairs ((u₀ :: rest) ++ [u₀]) := by
    intro u₀ rest
    let M := (u₀ :: rest) ++ [u₀]
    rw [← hLinPairsFinRange M]
    refine hListEqOfGetElem ?_ ?_
    · simp [M]
    · intro k hk1 hk2
      simp only [List.length_map, List.length_finRange] at hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hM_len : M.length = (u₀ :: rest).length + 1 := by simp [M]
      have hL_len : (u₀ :: rest).length = rest.length + 1 := rfl
      have h1 : M[k]'(by omega) = (u₀ :: rest)[k]'hk1 := List.getElem_append_left hk1
      have hGetZeroCons : ∀ (m : ℕ) (hm : m < (u₀ :: rest).length),
          m = 0 → (u₀ :: rest)[m]'hm = u₀ := by rintro _ _ rfl; rfl
      have hGetZeroSing : ∀ (m : ℕ) (hm : m < ([u₀] : List R3).length),
          m = 0 → ([u₀] : List R3)[m]'hm = u₀ := by rintro _ _ rfl; rfl
      have h2 : M[k + 1]'(by omega) =
          (u₀ :: rest)[(k + 1) % (u₀ :: rest).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk1)) := by
        by_cases hk_next : k + 1 < (u₀ :: rest).length
        · rw [List.getElem_append_left hk_next]
          congr 1
          exact (Nat.mod_eq_of_lt hk_next).symm
        · have hk_end : k + 1 = (u₀ :: rest).length := by omega
          have hmod0 : (k + 1) % (u₀ :: rest).length = 0 := by rw [hk_end, Nat.mod_self]
          have hSub0 : k + 1 - (u₀ :: rest).length = 0 := by omega
          have hSing_len : ([u₀] : List R3).length = 1 := rfl
          have hRight : M[k + 1]'(by omega) =
              ([u₀] : List R3)[k + 1 - (u₀ :: rest).length]'(by omega) :=
            List.getElem_append_right (by omega)
          rw [hRight, hGetZeroSing _ _ hSub0, hGetZeroCons _ _ hmod0]
      exact Prod.ext h1.symm h2.symm

  have hDropLastConcat : ∀ (M : List R3) (z : R3), (M ++ [z]).dropLast = M := by
    intro M z
    induction M with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
        change a :: ((b :: bs) ++ [z]).dropLast = a :: b :: bs
        rw [ih]

  have hGetLastConcat : ∀ (M : List R3) (z : R3) (h : M ++ [z] ≠ []),
      (M ++ [z]).getLast h = z := by
    intro M z
    induction M with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      cases as with
      | nil => rfl
      | cons b bs =>
        change ((b :: bs) ++ [z]).getLast (by simp) = z
        exact ih (by simp)

  have hDropLastAppendLast : ∀ (M : List R3) (h : M ≠ []), M.dropLast ++ [M.getLast h] = M := by
    intro M
    induction M with
    | nil => intro h; exact False.elim (h rfl)
    | cons a as ih =>
      intro h
      cases as with
      | nil => rfl
      | cons b bs =>
        change a :: ((b :: bs).dropLast ++ [(b :: bs).getLast (by simp)]) = a :: b :: bs
        rw [ih (by simp)]

  have hLinPairsMapFst : ∀ (L : List R3), (linPairs L).map Prod.fst = L.dropLast := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
        change a :: (linPairs (b :: bs)).map Prod.fst = a :: (b :: bs).dropLast
        rw [ih]

  
  have hFans₁ : ∀ v ∈ annSurfVerts K₁, IsValidVertexFan (annLinkArrows K₁ v) v := by
    intro v hv
    have hv_flat : v ∈ K₁.flatMap (fun τ => [τ.1, τ.2.1, τ.2.2]) := by
      simpa only [annSurfVerts, List.mem_dedup] using hv
    rcases List.mem_flatMap.mp hv_flat with ⟨τ₀, hτ₀_K₁, hv_τ₀⟩
    rcases List.mem_flatMap.mp hτ₀_K₁ with ⟨t₀, ht₀_K, hτ₀_sub⟩
    
    have hClass :
        (∃ t ∈ K, v = triBary t.1 t.2.1 t.2.2) ∨
        (∃ p q : R3, (p, q) ∈ annDirEdges K ∧ v = edgeMid p q) ∨
        (v ∈ annSurfVerts K) := by
      rcases t₀ with ⟨a, b, c⟩
      have ha_old : a ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht₀_K, by simp⟩
      have hb_old : b ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht₀_K, by simp⟩
      have hc_old : c ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht₀_K, by simp⟩
      have hab_dir : (a, b) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht₀_K, by simp⟩
      have hbc_dir : (b, c) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht₀_K, by simp⟩
      have hca_dir : (c, a) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht₀_K, by simp⟩
      simp only [barySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ₀_sub
      rcases hτ₀_sub with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ₀
        rcases hv_τ₀ with rfl | rfl | rfl
        all_goals first
          | exact Or.inl ⟨(a, b, c), ht₀_K, rfl⟩
          | exact Or.inr (Or.inr ha_old)
          | exact Or.inr (Or.inr hb_old)
          | exact Or.inr (Or.inr hc_old)
          | exact Or.inr (Or.inl ⟨a, b, hab_dir, rfl⟩)
          | exact Or.inr (Or.inl ⟨b, c, hbc_dir, rfl⟩)
          | exact Or.inr (Or.inl ⟨c, a, hca_dir, rfl⟩)
    have hArrowsFlat : annLinkArrows K₁ v = K.flatMap (fun t => annLinkArrows (barySubdivTri t) v) := by
      dsimp only [K₁, barySubdivSurf, annLinkArrows]
      rw [List.filterMap_flatMap]
    rcases hClass with ⟨⟨a, b, c⟩, ht, rfl⟩ | ⟨p, q, hpq_dir, rfl⟩ | hv_old
    · 
      let g := triBary a b c
      let mab := edgeMid a b
      let mbc := edgeMid b c
      let mca := edgeMid c a
      have hOnlyT : annLinkArrows K₁ g = annLinkArrows (barySubdivTri (a, b, c)) g := by
        rw [hArrowsFlat]
        refine hFlatMapUnique hNodupK ht ?_
        intro t' ht' hne
        exact hArrowsEmptyOfNotMem t' g (fun hg_in =>
          hne (hNoPillows ht ht' ((hCentroidMem ht ht').mp hg_in)).symm)
      have hEvalG : annLinkArrows (barySubdivTri (a, b, c)) g =
          [(a, mab), (mab, b), (b, mbc), (mbc, c), (c, mca), (mca, a)] := by
        change annLinkArrows [(g, a, mab), (g, mab, b), (g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)] g =
          [(a, mab), (mab, b), (b, mbc), (mbc, c), (c, mca), (mca, a)]
        rw [hLinkArrowsSix]
        simp only [hSingleTriArrow, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
      rcases List.nodup_cons.mp (hSevenPtsNodup ht) with ⟨hg_not_us, hus_nodup⟩
      refine ⟨[a, mab, b, mbc, c, mca], hus_nodup, hg_not_us, Or.inl ⟨by simp, ?_⟩⟩
      rw [hOnlyT, hEvalG, hCycPairsFinRange a [mab, b, mbc, c, mca]]
      exact List.Perm.refl _
    · 
      let m := edgeMid p q
      rcases List.mem_flatMap.mp hpq_dir with ⟨t_pos, ht_pos, hpq_tpos⟩
      have hp_in_pos : p ∈ triVertSet t_pos ∧ q ∈ triVertSet t_pos ∧ p ≠ q := by
        obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK t_pos ht_pos)
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_tpos
        rcases hpq_tpos with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst p <;> subst q
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, hca⟩
      obtain ⟨hp_pos, hq_pos, hpq_ne⟩ := hp_in_pos
      have hp_old : p ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]
        refine ⟨t_pos, ht_pos, ?_⟩
        dsimp only [triVertSet] at hp_pos
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false] at hp_pos ⊢
        exact hp_pos
      have hq_old : q ∈ annSurfVerts K := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]
        refine ⟨t_pos, ht_pos, ?_⟩
        dsimp only [triVertSet] at hq_pos
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false] at hq_pos ⊢
        exact hq_pos
      have hm_ne_p : m ≠ p := by
        intro h
        have hm_old : m ∈ annSurfVerts K := by rwa [h]
        exact hEdgeMidNotOld ht_pos hp_pos hq_pos hpq_ne hm_old
      have hm_ne_q : m ≠ q := by
        intro h
        have hm_old : m ∈ annSurfVerts K := by rwa [h]
        exact hEdgeMidNotOld ht_pos hp_pos hq_pos hpq_ne hm_old
      
      have hHitDir : ∀ {t' : AnnTri3}, t' ∈ K → annLinkArrows (barySubdivTri t') m ≠ [] →
          (p, q) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] ∨
          (q, p) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] := by
        intro ⟨x, y, z⟩ ht' hNe
        have hm_in : m ∈ annTriSet (x, y, z) := by
          by_contra hNot
          exact hNe (hArrowsEmptyOfNotMem (x, y, z) m hNot)
        obtain ⟨hp_xyz, hq_xyz⟩ := (hEdgeMidMem ht_pos hp_pos hq_pos hpq_ne (x, y, z) ht').mp hm_in
        dsimp only [triVertSet] at hp_xyz hq_xyz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_xyz hq_xyz
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hp_xyz with hp' | hp' | hp' <;> rcases hq_xyz with hq' | hq' | hq'
        · exact False.elim (hpq_ne (hp'.trans hq'.symm))
        · rw [hp', hq']; exact Or.inl (Or.inl rfl)
        · rw [hp', hq']; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hp', hq']; exact Or.inr (Or.inl rfl)
        · exact False.elim (hpq_ne (hp'.trans hq'.symm))
        · rw [hp', hq']; exact Or.inl (Or.inr (Or.inl rfl))
        · rw [hp', hq']; exact Or.inl (Or.inr (Or.inr rfl))
        · rw [hp', hq']; exact Or.inr (Or.inr (Or.inl rfl))
        · exact False.elim (hpq_ne (hp'.trans hq'.symm))
      let g_pos := triBary t_pos.1 t_pos.2.1 t_pos.2.2
      have hPerm_pos : (annLinkArrows (barySubdivTri t_pos) m).Perm [(q, g_pos), (g_pos, p)] :=
        hDirTriMidArrows ht_pos hpq_tpos
      have hgpos_ne_p : g_pos ≠ p := by
        intro h; have hg_old : g_pos ∈ annSurfVerts K := by rwa [h]
        exact hCentroidNotOld ht_pos hg_old
      have hgpos_ne_q : g_pos ≠ q := by
        intro h; have hg_old : g_pos ∈ annSurfVerts K := by rwa [h]
        exact hCentroidNotOld ht_pos hg_old
      have hm_ne_gpos : m ≠ g_pos := (hCentroidNeEdgeMid ht_pos ht_pos hp_pos hq_pos hpq_ne).symm
      by_cases hRev : (q, p) ∈ annDirEdges K
      · 
        rcases List.mem_flatMap.mp hRev with ⟨t_neg, ht_neg, hqp_tneg⟩
        have hpos_ne_neg : t_pos ≠ t_neg := by
          intro hEq
          subst t_neg
          obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK t_pos ht_pos)
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_tpos hqp_tneg
          rcases hpq_tpos with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩ <;>
          subst p <;> subst q <;>
          rcases hqp_tneg with ⟨hq2, hp2⟩ | ⟨hq2, hp2⟩ | ⟨hq2, hp2⟩
          all_goals try (exact hab hq2.symm)
          all_goals try (exact hab hq2)
          all_goals try (exact hab hp2.symm)
          all_goals try (exact hab hp2)
          all_goals try (exact hbc hq2.symm)
          all_goals try (exact hbc hq2)
          all_goals try (exact hbc hp2.symm)
          all_goals try (exact hbc hp2)
          all_goals try (exact hca hq2.symm)
          all_goals try (exact hca hq2)
          all_goals try (exact hca hp2.symm)
          all_goals try (exact hca hp2)
        let g_neg := triBary t_neg.1 t_neg.2.1 t_neg.2.2
        have hPerm_neg : (annLinkArrows (barySubdivTri t_neg) m).Perm [(p, g_neg), (g_neg, q)] := by
          have hm_comm : m = edgeMid q p := hEdgeMid_comm p q
          rw [hm_comm]
          exact hDirTriMidArrows ht_neg hqp_tneg
        have hTwo : (annLinkArrows K₁ m).Perm
            (annLinkArrows (barySubdivTri t_pos) m ++ annLinkArrows (barySubdivTri t_neg) m) := by
          rw [hArrowsFlat]
          refine hFlatMapTwo hNodupK ht_pos ht_neg hpos_ne_neg ?_
          intro t' ht' hne_pos hne_neg
          by_contra hNe
          rcases hHitDir ht' hNe with hpq' | hqp'
          · exact hDisjOfNodupFlatMap hNodupK hDirNodupK t' ht' t_pos ht_pos hne_pos (p, q) hpq' hpq_tpos
          · exact hDisjOfNodupFlatMap hNodupK hDirNodupK t' ht' t_neg ht_neg hne_neg (q, p) hqp' hqp_tneg
        have hgneg_ne_p : g_neg ≠ p := by
          intro h; have hg_old : g_neg ∈ annSurfVerts K := by rwa [h]
          exact hCentroidNotOld ht_neg hg_old
        have hgneg_ne_q : g_neg ≠ q := by
          intro h; have hg_old : g_neg ∈ annSurfVerts K := by rwa [h]
          exact hCentroidNotOld ht_neg hg_old
        have hm_ne_gneg : m ≠ g_neg := (hCentroidNeEdgeMid ht_neg ht_pos hp_pos hq_pos hpq_ne).symm
        have hgpos_ne_gneg : g_pos ≠ g_neg := fun h => hpos_ne_neg ((hCentroidInj ht_pos ht_neg).mp h)
        have hus_nodup : ([q, g_pos, p, g_neg] : List R3).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hgpos_ne_q.symm, hpq_ne.symm, hgneg_ne_q.symm⟩,
                 ⟨hgpos_ne_p, hgpos_ne_gneg⟩, hgneg_ne_p.symm⟩
        have hm_not_us : m ∉ ([q, g_pos, p, g_neg] : List R3) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hm_ne_q, hm_ne_gpos, hm_ne_p, hm_ne_gneg⟩
        refine ⟨[q, g_pos, p, g_neg], hus_nodup, hm_not_us, Or.inl ⟨by simp, ?_⟩⟩
        rw [hCycPairsFinRange q [g_pos, p, g_neg]]
        exact hTwo.trans (hPerm_pos.append hPerm_neg)
      · 
        have hOne : annLinkArrows K₁ m = annLinkArrows (barySubdivTri t_pos) m := by
          rw [hArrowsFlat]
          refine hFlatMapUnique hNodupK ht_pos ?_
          intro t' ht' hne_pos
          by_contra hNe
          rcases hHitDir ht' hNe with hpq' | hqp'
          · exact hDisjOfNodupFlatMap hNodupK hDirNodupK t' ht' t_pos ht_pos hne_pos (p, q) hpq' hpq_tpos
          · exact hRev (List.mem_flatMap.mpr ⟨t', ht', hqp'⟩)
        have hus_nodup : ([q, g_pos, p] : List R3).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hgpos_ne_q.symm, hpq_ne.symm⟩, hgpos_ne_p⟩
        have hm_not_us : m ∉ ([q, g_pos, p] : List R3) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hm_ne_q, hm_ne_gpos, hm_ne_p⟩
        refine ⟨[q, g_pos, p], hus_nodup, hm_not_us, Or.inr ⟨by simp, ?_⟩⟩
        rw [hLinPairsFinRange [q, g_pos, p], hOne]
        exact hPerm_pos
    · 
      let expandOldArrow : R3 × R3 → List (R3 × R3) :=
        fun e => [(edgeMid v e.1, triBary v e.1 e.2), (triBary v e.1 e.2, edgeMid v e.2)]
      have hOldTriExpand : ∀ t ∈ K,
          (annLinkArrows (barySubdivTri t) v).Perm ((annLinkArrows [t] v).flatMap expandOldArrow) := by
        intro ⟨a, b, c⟩ ht
        have hNC := hNCK (a, b, c) ht
        by_cases hva : v = a
        · subst a
          rw [hSingleTriArrow, if_pos rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hSingleOldArrows hNC]
        · by_cases hvb : v = b
          · subst b
            rw [hSingleTriArrow, if_neg hva, if_pos rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            have hNC_rot : ¬ Collinear ℝ ({v, c, a} : Set R3) := by
              have hSet : ({v, c, a} : Set R3) = ({a, v, c} : Set R3) := by
                ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hSet]
            exact (hRotArrowsPerm (a, v, c) v).symm.trans (by rw [hSingleOldArrows hNC_rot])
          · by_cases hvc : v = c
            · subst c
              rw [hSingleTriArrow, if_neg hva, if_neg hvb, if_pos rfl,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil]
              have hNC_rot2 : ¬ Collinear ℝ ({v, a, b} : Set R3) := by
                have hSet : ({v, a, b} : Set R3) = ({a, b, v} : Set R3) := by
                  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                rwa [hSet]
              exact (hRotArrowsPerm (a, b, v) v).symm.trans
                ((hRotArrowsPerm (b, v, a) v).symm.trans (by rw [hSingleOldArrows hNC_rot2]))
            · have hv_not_V : v ∉ triVertSet (a, b, c) := by
                dsimp only [triVertSet]
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨hva, hvb, hvc⟩
              have hv_not_set : v ∉ annTriSet (a, b, c) :=
                fun hin => hv_not_V ((hOldVertMem hv_old (a, b, c) ht).mp hin)
              rw [hArrowsEmptyOfNotMem (a, b, c) v hv_not_set, hSingleTriArrow,
                  if_neg hva, if_neg hvb, if_neg hvc, List.flatMap_nil]
      have hOldAllExpand : (annLinkArrows K₁ v).Perm ((annLinkArrows K v).flatMap expandOldArrow) := by
        rw [hArrowsFlat, hLinkArrowsFlatSingleton K v, List.flatMap_assoc]
        exact List.Perm.flatMap_left K hOldTriExpand
      
      have hArrowParent : ∀ {p : R3 × R3}, p ∈ annLinkArrows K v →
          ∃ t ∈ K, annLinkArrows [t] v = [p] ∧
            triBary v p.1 p.2 = triBary t.1 t.2.1 t.2.2 ∧
            v ∈ triVertSet t ∧ p.1 ∈ triVertSet t ∧ p.2 ∈ triVertSet t ∧
            v ≠ p.1 ∧ v ≠ p.2 := by
        intro p hp
        rw [hLinkArrowsFlatSingleton K v, List.mem_flatMap] at hp
        rcases hp with ⟨⟨a, b, c⟩, ht, hp_t⟩
        obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK (a, b, c) ht)
        rw [hSingleTriArrow] at hp_t
        by_cases hva : v = a
        · subst a
          rw [if_pos rfl, List.mem_singleton] at hp_t
          subst p
          refine ⟨(v, b, c), ht, by rw [hSingleTriArrow, if_pos rfl], rfl,
            Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hab, hca.symm⟩
        · rw [if_neg hva] at hp_t
          by_cases hvb : v = b
          · subst b
            rw [if_pos rfl, List.mem_singleton] at hp_t
            subst p
            refine ⟨(a, v, c), ht, by rw [hSingleTriArrow, if_neg hva, if_pos rfl],
              hTriBary_perm a v c v c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
              Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, hbc, hva⟩
          · rw [if_neg hvb] at hp_t
            by_cases hvc : v = c
            · subst c
              rw [if_pos rfl, List.mem_singleton] at hp_t
              subst p
              refine ⟨(a, b, v), ht, by rw [hSingleTriArrow, if_neg hva, if_neg hvb, if_pos rfl],
                hTriBary_perm a b v v a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
                Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), hva, hvb⟩
            · rw [if_neg hvc] at hp_t
              exact False.elim (List.not_mem_nil hp_t)
      let splicedOpen : List R3 → List R3 :=
        fun L => (linPairs L).flatMap (fun p => [edgeMid v p.1, triBary v p.1 p.2])
      have hSplicedChain : ∀ (L : List R3) (hL : L ≠ []),
          let z := L.getLast hL
          (∃ tail_s : List R3, splicedOpen L ++ [edgeMid v z] = edgeMid v (L.head hL) :: tail_s) ∧
          linPairs (splicedOpen L ++ [edgeMid v z]) = (linPairs L).flatMap expandOldArrow := by
        intro L
        induction L with
        | nil => intro hL; exact False.elim (hL rfl)
        | cons a as ih =>
          intro hL
          cases as with
          | nil =>
            exact ⟨⟨[], rfl⟩, rfl⟩
          | cons b bs =>
            have hbs_ne : b :: bs ≠ [] := by simp
            have hLastEq : (a :: b :: bs).getLast hL = (b :: bs).getLast hbs_ne := rfl
            obtain ⟨⟨tail_b, hHead_b⟩, hPairs_b⟩ := ih hbs_ne
            dsimp only [List.head_cons] at hHead_b
            have hExpand : splicedOpen (a :: b :: bs) ++ [edgeMid v ((a :: b :: bs).getLast hL)] =
                edgeMid v a :: triBary v a b :: edgeMid v b :: tail_b := by
              change edgeMid v a :: triBary v a b :: (splicedOpen (b :: bs) ++ [edgeMid v ((b :: bs).getLast hbs_ne)]) =
                edgeMid v a :: triBary v a b :: edgeMid v b :: tail_b
              rw [hHead_b]
            refine ⟨⟨triBary v a b :: edgeMid v b :: tail_b, hExpand⟩, ?_⟩
            rw [hExpand]
            change (edgeMid v a, triBary v a b) :: (triBary v a b, edgeMid v b) ::
              linPairs (edgeMid v b :: tail_b) =
              expandOldArrow (a, b) ++ (linPairs (b :: bs)).flatMap expandOldArrow
            rw [← hHead_b, hPairs_b]
            rfl
      have hSplicedOpenLen : ∀ (L : List R3), (splicedOpen L).length = 2 * (L.length - 1) := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih =>
          cases as with
          | nil => rfl
          | cons b bs =>
            change (splicedOpen (b :: bs)).length + 2 = 2 * (bs.length + 1)
            rw [ih]
            change 2 * bs.length + 2 = 2 * (bs.length + 1)
            omega
      have hSplicedOpenNodup : ∀ (L : List R3),
          L.dropLast.Nodup →
          (∀ p ∈ linPairs L, p ∈ annLinkArrows K v) →
          v ∉ splicedOpen L ∧ (splicedOpen L).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact ⟨by simp [splicedOpen, linPairs], List.nodup_nil⟩
        | cons a as ih =>
          cases as with
          | nil => intro _ _; exact ⟨by simp [splicedOpen, linPairs], List.nodup_nil⟩
          | cons b bs =>
            intro hDrop hPairs
            change (a :: (b :: bs).dropLast).Nodup at hDrop
            rcases List.nodup_cons.mp hDrop with ⟨ha_not_drop, hDrop_bs⟩
            have hab_arr : (a, b) ∈ annLinkArrows K v := hPairs (a, b) List.mem_cons_self
            have hPairs_bs : ∀ p ∈ linPairs (b :: bs), p ∈ annLinkArrows K v :=
              fun p hp => hPairs p (List.mem_cons_of_mem _ hp)
            obtain ⟨hv_not_bs, hNodup_bs⟩ := ih hDrop_bs hPairs_bs
            obtain ⟨t_ab, ht_ab, hArr_ab, hg_ab, hv_tab, ha_tab, _, hv_ne_a, _⟩ := hArrowParent hab_arr
            have hv_ne_mab : v ≠ edgeMid v a := fun h => hv_ne_a (by
              ext i; have hi := congr_arg (fun x : R3 => x i) h
              simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith)
            have hv_ne_gab : v ≠ triBary v a b := by
              rw [hg_ab]; exact fun h => hCentroidNotOld ht_ab (h ▸ hv_old)
            have hmab_ne_gab : edgeMid v a ≠ triBary v a b := by
              rw [hg_ab]; exact (hCentroidNeEdgeMid ht_ab ht_ab hv_tab ha_tab hv_ne_a).symm
            have hmab_not_bs : edgeMid v a ∉ splicedOpen (b :: bs) := by
              intro hmem
              rcases List.mem_flatMap.mp hmem with ⟨p, hp, hmp⟩
              obtain ⟨t_p, ht_p, _, hg_p, hv_tp, hp1_tp, _, hv_ne_p1, _⟩ := hArrowParent (hPairs_bs p hp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
              rcases hmp with hEq | hEq
              · have ha_eq : a = p.1 := hEdgeMid_inj_left v a p.1 hEq
                have hp1_in : p.1 ∈ (b :: bs).dropLast := by
                  rw [← hLinPairsMapFst (b :: bs)]
                  exact List.mem_map_of_mem hp
                exact ha_not_drop (ha_eq ▸ hp1_in)
              · rw [hg_p] at hEq
                exact hCentroidNeEdgeMid ht_p ht_ab hv_tab ha_tab hv_ne_a hEq.symm
            have hgab_not_bs : triBary v a b ∉ splicedOpen (b :: bs) := by
              intro hmem
              rcases List.mem_flatMap.mp hmem with ⟨p, hp, hgp⟩
              obtain ⟨t_p, ht_p, hArr_p, hg_p, hv_tp, hp1_tp, _, hv_ne_p1, _⟩ := hArrowParent (hPairs_bs p hp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hgp
              rcases hgp with hEq | hEq
              · rw [hg_ab] at hEq
                exact hCentroidNeEdgeMid ht_ab ht_p hv_tp hp1_tp hv_ne_p1 hEq
              · rw [hg_ab, hg_p] at hEq
                have ht_eq : t_ab = t_p := (hCentroidInj ht_ab ht_p).mp hEq
                subst t_p
                have hp_eq : (a, b) = p := List.singleton_inj.mp (hArr_ab.symm.trans hArr_p)
                have ha_eq : a = p.1 := congr_arg Prod.fst hp_eq
                have hp1_in : p.1 ∈ (b :: bs).dropLast := by
                  rw [← hLinPairsMapFst (b :: bs)]
                  exact List.mem_map_of_mem hp
                exact ha_not_drop (ha_eq ▸ hp1_in)
            change v ∉ edgeMid v a :: triBary v a b :: splicedOpen (b :: bs) ∧
              (edgeMid v a :: triBary v a b :: splicedOpen (b :: bs)).Nodup
            simp only [List.mem_cons, not_or, List.nodup_cons]
            exact ⟨⟨hv_ne_mab, hv_ne_gab, hv_not_bs⟩,
                   ⟨⟨hmab_ne_gab, hmab_not_bs⟩, hgab_not_bs, hNodup_bs⟩⟩
      
      obtain ⟨us, hus_nodup, hv_not_us, hFanK⟩ := hFansK v hv_old
      rcases hFanK with ⟨hk3, hPermK⟩ | ⟨hk2, hPermK⟩
      · 
        rcases us with _ | ⟨u₀, _ | ⟨u₁, rest⟩⟩
        · simp at hk3
        · simp at hk3
        · let us_c := u₀ :: u₁ :: rest
          let L := us_c ++ [u₀]
          let us' := splicedOpen L
          have hCycEq : ((List.finRange us_c.length).map fun i =>
              (us_c[i.val]'i.isLt,
               us_c[(i.val + 1) % us_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              linPairs L := hCycPairsFinRange u₀ (u₁ :: rest)
          have hDropL : L.dropLast = us_c := hDropLastConcat us_c u₀
          have hPairsL : ∀ p ∈ linPairs L, p ∈ annLinkArrows K v := by
            intro p hp
            rw [← hCycEq] at hp
            exact (hPermK.mem_iff).mpr hp
          obtain ⟨hv_not_us', hus'_nodup⟩ := hSplicedOpenNodup L (hDropL.symm ▸ hus_nodup) hPairsL
          have hus'_len : us'.length = 2 * us_c.length := by
            dsimp only [us', L]
            rw [hSplicedOpenLen, List.length_append, List.length_singleton]
            omega
          have hL_ne : L ≠ [] := by simp [L, us_c]
          have hLastL : L.getLast hL_ne = u₀ := hGetLastConcat us_c u₀ hL_ne
          have hHeadL : L.head hL_ne = u₀ := rfl
          obtain ⟨⟨tail_s, hHeadS⟩, hChainPairs⟩ := hSplicedChain L hL_ne
          rw [hLastL] at hHeadS hChainPairs
          rw [hHeadL] at hHeadS
          
          have hus'_cons : us' = edgeMid v u₀ :: (triBary v u₀ u₁ :: splicedOpen ((u₁ :: rest) ++ [u₀])) := rfl
          have hus'_ge3 : 3 ≤ us'.length := by
            dsimp only [us_c] at hus'_len
            omega
          refine ⟨us', hus'_nodup, hv_not_us', Or.inl ⟨hus'_ge3, ?_⟩⟩
          rw [hus'_cons, hCycPairsFinRange (edgeMid v u₀) _, ← hus'_cons, hChainPairs, ← hCycEq]
          exact hOldAllExpand.trans (hPermFlatMap expandOldArrow hPermK)
      · 
        have hus_ne : us ≠ [] := by
          intro hNil; rw [hNil] at hk2; simp at hk2
        let z := us.getLast hus_ne
        let us' := splicedOpen us ++ [edgeMid v z]
        have hLinEq : ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))) = linPairs us :=
          hLinPairsFinRange us
        have hPairsUs : ∀ p ∈ linPairs us, p ∈ annLinkArrows K v := by
          intro p hp
          rw [← hLinEq] at hp
          exact (hPermK.mem_iff).mpr hp
        have hSplitUs : us.dropLast ++ [z] = us := hDropLastAppendLast us hus_ne
        have hNodupSplit : (us.dropLast ++ [z]).Nodup := hSplitUs.symm ▸ hus_nodup
        rw [List.nodup_append] at hNodupSplit
        rcases hNodupSplit with ⟨hDropNodup, _, hDisjLast⟩
        have hz_not_drop : z ∉ us.dropLast := fun hz => hDisjLast z hz z (List.mem_singleton.mpr rfl) rfl
        obtain ⟨hv_not_open, hOpenNodup⟩ := hSplicedOpenNodup us hDropNodup hPairsUs
        
        have hz_in_arrow : ∃ x_prev : R3, (x_prev, z) ∈ linPairs us := by
          have hDrop_ne : us.dropLast ≠ [] := by
            intro hNil
            rw [hNil, List.nil_append] at hSplitUs
            rw [← hSplitUs] at hk2; simp at hk2
          let x_prev := us.dropLast.getLast hDrop_ne
          have hDropSplit := hDropLastAppendLast us.dropLast hDrop_ne
          have hus_two : us = us.dropLast.dropLast ++ [x_prev, z] := by
            calc us = us.dropLast ++ [z] := hSplitUs.symm
              _ = (us.dropLast.dropLast ++ [x_prev]) ++ [z] := by rw [hDropSplit]
              _ = us.dropLast.dropLast ++ [x_prev, z] := by simp
          
          have hMemPairAppend : ∀ (L₀ : List R3), (x_prev, z) ∈ linPairs (L₀ ++ [x_prev, z]) := by
            intro L₀
            induction L₀ with
            | nil => exact List.mem_cons_self
            | cons c cs ih =>
              cases cs with
              | nil => exact List.mem_cons_of_mem _ List.mem_cons_self
              | cons d ds =>
                exact List.mem_cons_of_mem _ ih
          refine ⟨x_prev, ?_⟩
          rw [hus_two]
          exact hMemPairAppend _
        rcases hz_in_arrow with ⟨x_prev, hxz_pair⟩
        obtain ⟨t_z, ht_z, _, _, hv_tz, _, hz_tz, _, hv_ne_z⟩ := hArrowParent (hPairsUs _ hxz_pair)
        have hv_ne_mz : v ≠ edgeMid v z := fun h => hv_ne_z (by
          ext i; have hi := congr_arg (fun x : R3 => x i) h
          simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith)
        have hmz_not_open : edgeMid v z ∉ splicedOpen us := by
          intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨p, hp, hmp⟩
          obtain ⟨t_p, ht_p, _, hg_p, _, _, _, _, _⟩ := hArrowParent (hPairsUs p hp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
          rcases hmp with hEq | hEq
          · have hz_eq : z = p.1 := hEdgeMid_inj_left v z p.1 hEq
            have hp1_in : p.1 ∈ us.dropLast := by
              rw [← hLinPairsMapFst us]
              exact List.mem_map_of_mem hp
            exact hz_not_drop (hz_eq ▸ hp1_in)
          · rw [hg_p] at hEq
            exact hCentroidNeEdgeMid ht_p ht_z hv_tz hz_tz hv_ne_z hEq.symm
        have hus'_nodup : us'.Nodup := by
          dsimp only [us']
          rw [List.nodup_append]
          refine ⟨hOpenNodup, List.nodup_singleton _, ?_⟩
          intro w hw y hy hwy
          rw [List.mem_singleton] at hy
          subst y; subst w
          exact hmz_not_open hw
        have hv_not_us' : v ∉ us' := by
          dsimp only [us']
          rw [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hv_not_open, hv_ne_mz⟩
        have hus'_len : 2 ≤ us'.length := by
          dsimp only [us']
          rw [List.length_append, hSplicedOpenLen, List.length_singleton]
          omega
        obtain ⟨_, hChainPairs⟩ := hSplicedChain us hus_ne
        refine ⟨us', hus'_nodup, hv_not_us', Or.inr ⟨hus'_len, ?_⟩⟩
        rw [hLinPairsFinRange us', hChainPairs, ← hLinEq]
        exact hOldAllExpand.trans (hPermFlatMap expandOldArrow hPermK)

  have hOri₁ : IsOrientedTriSurf2 K₁ := ⟨hNodup₁, hDirNodup₁, hNC₁, hInter₁, hFans₁⟩

  
  
  
  have hMemBdryEdges : ∀ {S : List AnnTri3} {e : R3 × R3},
      e ∈ annBdryEdges S ↔ e ∈ annDirEdges S ∧ (e.2, e.1) ∉ annDirEdges S := by
    intro S e
    dsimp only [annBdryEdges]
    rw [List.mem_filter]
    constructor
    · rintro ⟨he, hdec⟩
      exact ⟨he, @of_decide_eq_true _ (Classical.propDecidable _) hdec⟩
    · rintro ⟨he, hn⟩
      exact ⟨he, @decide_eq_true _ (Classical.propDecidable _) hn⟩

  have hDirEdgesK₁Assoc : annDirEdges K₁ = K.flatMap (fun t => annDirEdges (barySubdivTri t)) := by
    dsimp only [K₁, barySubdivSurf, annDirEdges]
    rw [List.flatMap_assoc]

  have hSpokeOrHalf : ∀ (t : AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges (barySubdivTri t) →
      (e.2, e.1) ∈ annDirEdges (barySubdivTri t) ∨
      (∃ u w : R3, (u, w) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∧
        (e = (u, edgeMid u w) ∨ e = (edgeMid u w, w))) := by
    intro ⟨a, b, c⟩ e he
    simp only [annDirEdges, barySubdivTri, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨a, b, Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨a, b, Or.inl rfl, Or.inr rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨b, c, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨b, c, Or.inr (Or.inl rfl), Or.inr rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨c, a, Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inl (by simp only [true_or, or_true])
    · exact Or.inr ⟨c, a, Or.inr (Or.inr rfl), Or.inr rfl⟩
    · exact Or.inl (by simp only [true_or, or_true])

  have hHalfEdgesInDir : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
      (u, edgeMid u w) ∈ annDirEdges K₁ ∧ (edgeMid u w, w) ∈ annDirEdges K₁ := by
    intro u w huw
    rw [hDirEdgesK₁Assoc]
    rcases List.mem_flatMap.mp huw with ⟨⟨a, b, c⟩, ht, huw_t⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huw_t
    rcases huw_t with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> subst u <;> subst w
    · exact ⟨List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩,
             List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩,
             List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩,
             List.mem_flatMap.mpr ⟨(a, b, c), ht,
        by simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons, List.flatMap_nil,
                      List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]⟩⟩

  have hDirEdgeProps : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
      ∃ t ∈ K, u ∈ triVertSet t ∧ w ∈ triVertSet t ∧ u ≠ w ∧
        u ∈ annSurfVerts K ∧ w ∈ annSurfVerts K := by
    intro u w huw
    rcases List.mem_flatMap.mp huw with ⟨⟨a, b, c⟩, ht, huw_t⟩
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (hNCK (a, b, c) ht)
    have ha_old : a ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    have hb_old : b ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    have hc_old : c ∈ annSurfVerts K := by
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨(a, b, c), ht, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huw_t
    rcases huw_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(u, w, c), ht, Or.inl rfl, Or.inr (Or.inl rfl), hab, ha_old, hb_old⟩
    · exact ⟨(a, u, w), ht, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc, hb_old, hc_old⟩
    · exact ⟨(w, b, u), ht, Or.inr (Or.inr rfl), Or.inl rfl, hca, hc_old, ha_old⟩

  have hRevHalfEdgeIff : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
      ((edgeMid u w, u) ∈ annDirEdges K₁ ↔ (w, u) ∈ annDirEdges K) ∧
      ((w, edgeMid u w) ∈ annDirEdges K₁ ↔ (w, u) ∈ annDirEdges K) := by
    intro u w huw
    obtain ⟨t, ht, hu_t, hw_t, huw_ne, hu_old, hw_old⟩ := hDirEdgeProps huw
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hRev
      rw [hDirEdgesK₁Assoc, List.mem_flatMap] at hRev
      rcases hRev with ⟨t', ht', hRev_t'⟩
      rcases hSubdivEdgeClass ht' _ hRev_t' with (hg1 | hg2) |
        ⟨u', w', huw'_dir, hu'_t', hw'_t', huw'_ne, hu'_old, _, hForm⟩
      · exact False.elim (hCentroidNeEdgeMid ht' ht hu_t hw_t huw_ne hg1.symm)
      · exact False.elim (hCentroidNotOld ht' (hg2 ▸ hu_old))
      · rcases hForm with hEq | hEq
        · simp only [Prod.mk.injEq] at hEq
          exact False.elim (hEdgeMidNotOld ht hu_t hw_t huw_ne (hEq.1.symm ▸ hu'_old))
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨hmEq, huEq⟩
          subst w'
          have hu'Eq : w = u' := hEdgeMid_inj_left u w u' (hmEq.trans (hEdgeMid_comm u' u))
          subst u'
          exact List.mem_flatMap.mpr ⟨t', ht', huw'_dir⟩
    · intro hwu
      rw [hEdgeMid_comm u w]
      exact (hHalfEdgesInDir hwu).2
    · intro hRev
      rw [hDirEdgesK₁Assoc, List.mem_flatMap] at hRev
      rcases hRev with ⟨t', ht', hRev_t'⟩
      rcases hSubdivEdgeClass ht' _ hRev_t' with (hg1 | hg2) |
        ⟨u', w', huw'_dir, hu'_t', hw'_t', huw'_ne, _, _, hForm⟩
      · exact False.elim (hCentroidNotOld ht' (hg1 ▸ hw_old))
      · exact False.elim (hCentroidNeEdgeMid ht' ht hu_t hw_t huw_ne hg2.symm)
      · rcases hForm with hEq | hEq
        · simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨hwEq, hmEq⟩
          subst u'
          have hw'Eq : u = w' := hEdgeMid_inj_left w u w' ((hEdgeMid_comm u w).symm.trans hmEq)
          subst w'
          exact List.mem_flatMap.mpr ⟨t', ht', huw'_dir⟩
        · simp only [Prod.mk.injEq] at hEq
          exact False.elim (hEdgeMidNotOld ht' hu'_t' hw'_t' huw'_ne (hEq.1 ▸ hw_old))
    · intro hwu
      rw [hEdgeMid_comm u w]
      exact (hHalfEdgesInDir hwu).1

  have hBdryEdgesK₁Iff : ∀ {e' : R3 × R3},
      e' ∈ annBdryEdges K₁ ↔
        ∃ e ∈ annBdryEdges K, e' = (e.1, edgeMid e.1 e.2) ∨ e' = (edgeMid e.1 e.2, e.2) := by
    intro e'
    rw [hMemBdryEdges]
    constructor
    · rintro ⟨he'_dir, he'_nrev⟩
      rw [hDirEdgesK₁Assoc, List.mem_flatMap] at he'_dir
      rcases he'_dir with ⟨t, ht, he'_t⟩
      rcases hSpokeOrHalf t e' he'_t with hSpokeRev | ⟨u, w, huw_t, hHalf⟩
      · exfalso
        apply he'_nrev
        rw [hDirEdgesK₁Assoc, List.mem_flatMap]
        exact ⟨t, ht, hSpokeRev⟩
      · have huw_dir : (u, w) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t, ht, huw_t⟩
        rcases hHalf with rfl | rfl
        · have hwu_ndir : (w, u) ∉ annDirEdges K :=
            fun hwu => he'_nrev (((hRevHalfEdgeIff huw_dir).1).mpr hwu)
          exact ⟨(u, w), hMemBdryEdges.mpr ⟨huw_dir, hwu_ndir⟩, Or.inl rfl⟩
        · have hwu_ndir : (w, u) ∉ annDirEdges K :=
            fun hwu => he'_nrev (((hRevHalfEdgeIff huw_dir).2).mpr hwu)
          exact ⟨(u, w), hMemBdryEdges.mpr ⟨huw_dir, hwu_ndir⟩, Or.inr rfl⟩
    · rintro ⟨⟨u, w⟩, huw_bdry, hHalf⟩
      obtain ⟨huw_dir, hwu_ndir⟩ := hMemBdryEdges.mp huw_bdry
      rcases hHalf with rfl | rfl
      · exact ⟨(hHalfEdgesInDir huw_dir).1, fun hRev => hwu_ndir (((hRevHalfEdgeIff huw_dir).1).mp hRev)⟩
      · exact ⟨(hHalfEdgesInDir huw_dir).2, fun hRev => hwu_ndir (((hRevHalfEdgeIff huw_dir).2).mp hRev)⟩

  have hEdgeMidMemSeg : ∀ (p q : R3), edgeMid p q ∈ segment ℝ p q := by
    intro p q
    rw [segment_eq_image₂]
    refine ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  have hSegSplitMid : ∀ (p q : R3),
      segment ℝ p q = segment ℝ p (edgeMid p q) ∪ segment ℝ (edgeMid p q) q := by
    intro p q
    apply Set.Subset.antisymm
    · intro y hy
      rw [segment_eq_image₂] at hy
      rcases hy with ⟨⟨a, b⟩, ⟨ha, hb, hs⟩, rfl⟩
      dsimp only at ha hb hs ⊢
      rcases le_total b (1 / 2) with hlo | hhi
      · left
        rw [segment_eq_image₂]
        refine ⟨(1 - 2 * b, 2 * b), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
        dsimp only
        ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -hs * p i
      · right
        rw [segment_eq_image₂]
        refine ⟨(2 - 2 * b, 2 * b - 1), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
        dsimp only
        ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -hs * p i
    · rintro y (hyL | hyR)
      · exact (convex_segment p q).segment_subset (left_mem_segment ℝ p q) (hEdgeMidMemSeg p q) hyL
      · exact (convex_segment p q).segment_subset (hEdgeMidMemSeg p q) (right_mem_segment ℝ p q) hyR

  have hBdryCar₁ : annBdryCarrier K₁ = annBdryCarrier K := by
    ext y
    constructor
    · rintro ⟨e', he', hy⟩
      obtain ⟨e, he, hHalf⟩ := hBdryEdgesK₁Iff.mp he'
      refine ⟨e, he, ?_⟩
      rw [hSegSplitMid e.1 e.2]
      rcases hHalf with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro ⟨e, he, hy⟩
      rw [hSegSplitMid e.1 e.2] at hy
      rcases hy with hyL | hyR
      · exact ⟨(e.1, edgeMid e.1 e.2), hBdryEdgesK₁Iff.mpr ⟨e, he, Or.inl rfl⟩, hyL⟩
      · exact ⟨(edgeMid e.1 e.2, e.2), hBdryEdgesK₁Iff.mpr ⟨e, he, Or.inr rfl⟩, hyR⟩

  have hSubseg₁ : ∀ e' ∈ annBdryEdges K₁, ∃ e ∈ annBdryEdges K,
      ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
        e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
        e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
        segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 := by
    intro e' he'
    obtain ⟨e, he, hHalf⟩ := hBdryEdgesK₁Iff.mp he'
    rcases hHalf with rfl | rfl
    · refine ⟨e, he, 0, ⟨le_refl 0, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
        by simp, ?_,
        (convex_segment e.1 e.2).segment_subset (left_mem_segment ℝ e.1 e.2) (hEdgeMidMemSeg e.1 e.2)⟩
      ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine ⟨e, he, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, le_refl 1⟩,
        ?_, by simp,
        (convex_segment e.1 e.2).segment_subset (hEdgeMidMemSeg e.1 e.2) (right_mem_segment ℝ e.1 e.2)⟩
      ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

  
  have hTriMemBdrySupport : ∀ {t : AnnTri3}, t ∈ K →
      ∀ {u w r : R3}, ({u, w, r} : Set R3) = triVertSet t →
      ∀ {lu lw lr : ℝ}, 0 ≤ lu → 0 ≤ lw → 0 ≤ lr → lu + lw + lr = 1 →
      (lu • u + lw • w + lr • r) ∈ annBdryCarrier K₁ →
      ∃ e ∈ annBdryEdges K,
        (0 < lu → u ∈ ({e.1, e.2} : Set R3)) ∧
        (0 < lw → w ∈ ({e.1, e.2} : Set R3)) ∧
        (0 < lr → r ∈ ({e.1, e.2} : Set R3)) := by
    intro t ht u w r hSet lu lw lr hlu hlw hlr hlsum hzBdry
    rw [hBdryCar₁] at hzBdry
    rcases hzBdry with ⟨⟨p, q⟩, hpq_bdry, hz_seg⟩
    obtain ⟨hpq_dir, _⟩ := hMemBdryEdges.mp hpq_bdry
    obtain ⟨t_e, ht_e, hp_te, hq_te, _, _, _⟩ := hDirEdgeProps hpq_dir
    have hpq_sub : ({p, q} : Set R3) ⊆ triVertSet t_e := by
      intro x hx; rcases hx with rfl | rfl; exact hp_te; exact hq_te
    have hz_hull_pq : (lu • u + lw • w + lr • r) ∈ convexHull ℝ ({p, q} : Set R3) := by
      rwa [convexHull_pair]
    have hz_t : (lu • u + lw • w + lr • r) ∈ annTriSet t := by
      dsimp only [annTriSet]
      change (lu • u + lw • w + lr • r) ∈ convexHull ℝ (triVertSet t)
      rw [← hSet]
      exact (hMemTriHull u w r _).mpr ⟨lu, lw, lr, hlu, hlw, hlr, hlsum, rfl⟩
    have hz_inter_te : (lu • u + lw • w + lr • r) ∈ convexHull ℝ (triVertSet t ∩ triVertSet t_e) := by
      rw [← hInterK t ht t_e ht_e]
      exact ⟨hz_t, convexHull_mono hpq_sub hz_hull_pq⟩
    have hz_both : (lu • u + lw • w + lr • r) ∈
        convexHull ℝ ((triVertSet t ∩ triVertSet t_e) ∩ ({p, q} : Set R3)) := by
      rw [← hSubHullInter (hNCK t_e ht_e) Set.inter_subset_right hpq_sub]
      exact ⟨hz_inter_te, hz_hull_pq⟩
    have hSub_tpq : (triVertSet t ∩ triVertSet t_e) ∩ ({p, q} : Set R3) ⊆ triVertSet t ∩ ({p, q} : Set R3) :=
      fun x ⟨⟨hxt, _⟩, hxpq⟩ => ⟨hxt, hxpq⟩
    have hz_tpq : (lu • u + lw • w + lr • r) ∈ convexHull ℝ (triVertSet t ∩ ({p, q} : Set R3)) :=
      convexHull_mono hSub_tpq hz_both
    have hNC_uwr : ¬ Collinear ℝ ({u, w, r} : Set R3) := hSet.symm ▸ hNCK t ht
    have hSub_uwr : triVertSet t ∩ ({p, q} : Set R3) ⊆ ({u, w, r} : Set R3) :=
      hSet ▸ Set.inter_subset_left
    obtain ⟨hu_in, hw_in, hr_in⟩ := (hMemSubHull hNC_uwr hSub_uwr hlu hlw hlr hlsum).mp hz_tpq
    exact ⟨(p, q), hpq_bdry,
      fun h => (hu_in h).2, fun h => (hw_in h).2, fun h => (hr_in h).2⟩

  
  have hSepBody₁ : ∀ τ ∈ K₁,
      τ.1 ∉ annBdryCarrier K₁ ∧
      annTriSet τ ∩ annBdryCarrier K₁ =
        convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁) ∧
      ((τ.2.1, τ.2.2) ∈ annBdryEdges K₁ ↔
        τ.2.1 ∈ annBdryCarrier K₁ ∧ τ.2.2 ∈ annBdryCarrier K₁) := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_sub⟩
    
    
    have hSubTriEdgeForm : ∃ u w r : R3,
        ({u, w, r} : Set R3) = triVertSet t ∧
        (u, w) ∈ annDirEdges K ∧
        τ.1 = triBary u w r ∧
        (τ = (triBary u w r, u, edgeMid u w) ∨ τ = (triBary u w r, edgeMid u w, w)) := by
      rcases t with ⟨a, b, c⟩
      have hab : (a, b) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
      have hbc : (b, c) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
      have hca : (c, a) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨(a, b, c), ht, by simp⟩
      have hg_bca := hTriBary_perm a b c b c a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      have hg_cab := hTriBary_perm a b c c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      simp only [barySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ_sub
      rcases hτ_sub with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, b, c, rfl, hab, rfl, Or.inl rfl⟩
      · exact ⟨a, b, c, rfl, hab, rfl, Or.inr rfl⟩
      · refine ⟨b, c, a, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          hbc, hg_bca.symm, Or.inl ?_⟩
        dsimp only [triBary, edgeMid] at hg_bca ⊢; rw [hg_bca]
      · refine ⟨b, c, a, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          hbc, hg_bca.symm, Or.inr ?_⟩
        dsimp only [triBary, edgeMid] at hg_bca ⊢; rw [hg_bca]
      · refine ⟨c, a, b, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          hca, hg_cab.symm, Or.inl ?_⟩
        dsimp only [triBary, edgeMid] at hg_cab ⊢; rw [hg_cab]
      · refine ⟨c, a, b, by dsimp only [triVertSet]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          hca, hg_cab.symm, Or.inr ?_⟩
        dsimp only [triBary, edgeMid] at hg_cab ⊢; rw [hg_cab]
    obtain ⟨u, w, r, hSet_uwr, huw_dir, hg_eq, hτ_form⟩ := hSubTriEdgeForm
    have hNC_uwr : ¬ Collinear ℝ ({u, w, r} : Set R3) := hSet_uwr.symm ▸ hNCK t ht
    obtain ⟨huw_ne, hwr_ne, hru_ne⟩ := hTriDistinct hNC_uwr
    
    have hForceBdryUW : ∀ {e : R3 × R3}, e ∈ annBdryEdges K →
        u ∈ ({e.1, e.2} : Set R3) → w ∈ ({e.1, e.2} : Set R3) →
        (u, w) ∈ annBdryEdges K := by
      rintro ⟨p, q⟩ hpq_bdry hu_pq hw_pq
      obtain ⟨_, hqp_ndir⟩ := hMemBdryEdges.mp hpq_bdry
      rcases hu_pq with hup | huq <;> rcases hw_pq with hwp | hwq
      · exact False.elim (huw_ne (hup.trans hwp.symm))
      · rw [hup, hwq]; exact hpq_bdry
      · exfalso
        rw [← hwp, ← huq] at hqp_ndir
        exact hqp_ndir huw_dir
      · exact False.elim (huw_ne (huq.trans hwq.symm))
    
    have hClause1 : τ.1 ∉ annBdryCarrier K₁ := by
      intro hg_bdry
      rw [hg_eq] at hg_bdry
      have hg_comb : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • w + (1 / 3 : ℝ) • r = triBary u w r := by
        ext i; simp only [triBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← hg_comb] at hg_bdry
      obtain ⟨⟨p, q⟩, _, hup, hwp, hrp⟩ := hTriMemBdrySupport ht hSet_uwr
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg_bdry
      rcases hup (by norm_num) with hu' | hu' <;>
      rcases hwp (by norm_num) with hw' | hw' <;>
      rcases hrp (by norm_num) with hr' | hr'
      all_goals try (exact huw_ne (hu'.trans hw'.symm))
      all_goals try (exact hwr_ne (hw'.trans hr'.symm))
      all_goals try (exact hru_ne (hr'.trans hu'.symm))
    
    have hClause3 : (τ.2.1, τ.2.2) ∈ annBdryEdges K₁ ↔
        τ.2.1 ∈ annBdryCarrier K₁ ∧ τ.2.2 ∈ annBdryCarrier K₁ := by
      constructor
      · intro he'
        exact ⟨⟨(τ.2.1, τ.2.2), he', left_mem_segment ℝ _ _⟩,
               ⟨(τ.2.1, τ.2.2), he', right_mem_segment ℝ _ _⟩⟩
      · rintro ⟨h1_bdry, h2_bdry⟩
        have hm_bdry : edgeMid u w ∈ annBdryCarrier K₁ := by
          rcases hτ_form with hEq | hEq <;> rw [hEq] at h1_bdry h2_bdry
          · exact h2_bdry
          · exact h1_bdry
        have hm_comb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w + (0 : ℝ) • r = edgeMid u w := by
          ext i; simp only [edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [← hm_comb] at hm_bdry
        obtain ⟨e, he_bdry, hu_e, hw_e, _⟩ := hTriMemBdrySupport ht hSet_uwr
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm_bdry
        have huw_bdry : (u, w) ∈ annBdryEdges K :=
          hForceBdryUW he_bdry (hu_e (by norm_num)) (hw_e (by norm_num))
        rcases hτ_form with hEq | hEq <;> rw [hEq]
        · exact hBdryEdgesK₁Iff.mpr ⟨(u, w), huw_bdry, Or.inl rfl⟩
        · exact hBdryEdgesK₁Iff.mpr ⟨(u, w), huw_bdry, Or.inr rfl⟩
    
    have hClause2 : annTriSet τ ∩ annBdryCarrier K₁ =
        convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁) := by
      let S_τ : Set R3 := ({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁
      apply Set.Subset.antisymm
      · rintro z ⟨hzτ, hzB⟩
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ :=
          (hMemTriHull τ.1 τ.2.1 τ.2.2 z).mp hzτ
        
        rcases hτ_form with hEq | hEq
        · rw [hEq] at hzB ⊢
          dsimp only at hzB ⊢
          have hComb : β₀ • triBary u w r + β₁ • u + β₂ • edgeMid u w =
              (β₀ / 3 + β₁ + β₂ / 2) • u + (β₀ / 3 + β₂ / 2) • w + (β₀ / 3) • r := by
            ext i; simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hComb] at hzB
          obtain ⟨e, he_bdry, hu_e, hw_e, hr_e⟩ := hTriMemBdrySupport ht hSet_uwr
            (by linarith) (by linarith) (by linarith) (by linarith) hzB
          have hβ₀_0 : β₀ = 0 := by
            by_contra hne
            have hpos : 0 < β₀ := lt_of_le_of_ne hβ₀ (Ne.symm hne)
            rcases hu_e (by linarith) with hu' | hu' <;>
            rcases hw_e (by linarith) with hw' | hw' <;>
            rcases hr_e (by linarith) with hr' | hr'
            all_goals try (exact huw_ne (hu'.trans hw'.symm))
            all_goals try (exact hwr_ne (hw'.trans hr'.symm))
            all_goals try (exact hru_ne (hr'.trans hu'.symm))
          rw [hβ₀_0, zero_smul, zero_add]
          by_cases hβ₂_pos : 0 < β₂
          · have huw_bdry : (u, w) ∈ annBdryEdges K :=
              hForceBdryUW he_bdry (hu_e (by linarith)) (hw_e (by linarith))
            have hHalf_bdry : (u, edgeMid u w) ∈ annBdryEdges K₁ :=
              hBdryEdgesK₁Iff.mpr ⟨(u, w), huw_bdry, Or.inl rfl⟩
            have hu_in : u ∈ ({u, edgeMid u w} : Set R3) ∩ annBdryCarrier K₁ :=
              ⟨Or.inl rfl, ⟨(u, edgeMid u w), hHalf_bdry, left_mem_segment ℝ _ _⟩⟩
            have hm_in : edgeMid u w ∈ ({u, edgeMid u w} : Set R3) ∩ annBdryCarrier K₁ :=
              ⟨Or.inr rfl, ⟨(u, edgeMid u w), hHalf_bdry, right_mem_segment ℝ _ _⟩⟩
            exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu_in)
              (subset_convexHull ℝ _ hm_in) hβ₁ hβ₂ (by linarith)
          · have hβ₂_0 : β₂ = 0 := by linarith
            have hβ₁_1 : β₁ = 1 := by linarith
            rw [hβ₁_1, hβ₂_0, one_smul, zero_smul, add_zero]
            have hu_bdry : u ∈ annBdryCarrier K₁ := by
              rw [hβ₀_0, hβ₁_1, hβ₂_0] at hzB
              simpa using hzB
            exact subset_convexHull ℝ _ ⟨Or.inl rfl, hu_bdry⟩
        · rw [hEq] at hzB ⊢
          dsimp only at hzB ⊢
          have hComb : β₀ • triBary u w r + β₁ • edgeMid u w + β₂ • w =
              (β₀ / 3 + β₁ / 2) • u + (β₀ / 3 + β₁ / 2 + β₂) • w + (β₀ / 3) • r := by
            ext i; simp only [triBary, edgeMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hComb] at hzB
          obtain ⟨e, he_bdry, hu_e, hw_e, hr_e⟩ := hTriMemBdrySupport ht hSet_uwr
            (by linarith) (by linarith) (by linarith) (by linarith) hzB
          have hβ₀_0 : β₀ = 0 := by
            by_contra hne
            have hpos : 0 < β₀ := lt_of_le_of_ne hβ₀ (Ne.symm hne)
            rcases hu_e (by linarith) with hu' | hu' <;>
            rcases hw_e (by linarith) with hw' | hw' <;>
            rcases hr_e (by linarith) with hr' | hr'
            all_goals try (exact huw_ne (hu'.trans hw'.symm))
            all_goals try (exact hwr_ne (hw'.trans hr'.symm))
            all_goals try (exact hru_ne (hr'.trans hu'.symm))
          rw [hβ₀_0, zero_smul, zero_add]
          by_cases hβ₁_pos : 0 < β₁
          · have huw_bdry : (u, w) ∈ annBdryEdges K :=
              hForceBdryUW he_bdry (hu_e (by linarith)) (hw_e (by linarith))
            have hHalf_bdry : (edgeMid u w, w) ∈ annBdryEdges K₁ :=
              hBdryEdgesK₁Iff.mpr ⟨(u, w), huw_bdry, Or.inr rfl⟩
            have hm_in : edgeMid u w ∈ ({edgeMid u w, w} : Set R3) ∩ annBdryCarrier K₁ :=
              ⟨Or.inl rfl, ⟨(edgeMid u w, w), hHalf_bdry, left_mem_segment ℝ _ _⟩⟩
            have hw_in : w ∈ ({edgeMid u w, w} : Set R3) ∩ annBdryCarrier K₁ :=
              ⟨Or.inr rfl, ⟨(edgeMid u w, w), hHalf_bdry, right_mem_segment ℝ _ _⟩⟩
            exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hm_in)
              (subset_convexHull ℝ _ hw_in) hβ₁ hβ₂ (by linarith)
          · have hβ₁_0 : β₁ = 0 := by linarith
            have hβ₂_1 : β₂ = 1 := by linarith
            rw [hβ₁_0, hβ₂_1, zero_smul, one_smul, zero_add]
            have hw_bdry : w ∈ annBdryCarrier K₁ := by
              rw [hβ₀_0, hβ₁_0, hβ₂_1] at hzB
              simpa using hzB
            exact subset_convexHull ℝ _ ⟨Or.inr rfl, hw_bdry⟩
      · refine Set.subset_inter (convexHull_mono ?_) ?_
        · intro x hx
          rcases hx.1 with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · intro z hz
          by_cases h1 : τ.2.1 ∈ annBdryCarrier K₁
          · by_cases h2 : τ.2.2 ∈ annBdryCarrier K₁
            · have he'_bdry : (τ.2.1, τ.2.2) ∈ annBdryEdges K₁ := hClause3.mpr ⟨h1, h2⟩
              have hSub : S_τ ⊆ {τ.2.1, τ.2.2} := Set.inter_subset_left
              have hz_seg : z ∈ segment ℝ τ.2.1 τ.2.2 := by
                have hm := convexHull_mono hSub hz; rwa [convexHull_pair] at hm
              exact ⟨(τ.2.1, τ.2.2), he'_bdry, hz_seg⟩
            · have hSub : S_τ ⊆ {τ.2.1} := fun x ⟨hx12, hxB⟩ => by
                rcases hx12 with hEq | hEq
                · exact hEq
                · exact False.elim (h2 (hEq ▸ hxB))
              have hm := convexHull_mono hSub hz
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hm ▸ h1
          · by_cases h2 : τ.2.2 ∈ annBdryCarrier K₁
            · have hSub : S_τ ⊆ {τ.2.2} := fun x ⟨hx12, hxB⟩ => by
                rcases hx12 with hEq | hEq
                · exact False.elim (h1 (hEq ▸ hxB))
                · exact hEq
              have hm := convexHull_mono hSub hz
              rw [convexHull_singleton, Set.mem_singleton_iff] at hm
              exact hm ▸ h2
            · have hSub : S_τ ⊆ ∅ := fun x ⟨hx12, hxB⟩ => by
                rcases hx12 with hEq | hEq
                · exact h1 (hEq ▸ hxB)
                · exact h2 (hEq ▸ hxB)
              have hm := convexHull_mono hSub hz
              rw [convexHull_empty] at hm
              exact False.elim hm
    exact ⟨hClause1, hClause2, hClause3⟩

  have hBdrySep₁ : IsBdrySeparatedSurf K₁ := ⟨hK₁_ne, hOri₁, hSepBody₁⟩
  exact ⟨hBdrySep₁, hCar₁, hBdryCar₁, hSubseg₁⟩


theorem seam_glue_insert_pts_bdry_sep_refinement (S B : Set R3) (V_pool : List R3) (L : List AnnTri3)
    (hClosed_S : IsClosed S)
    (hClosed_B : IsClosed B)
    (hDisj : Disjoint S B)
    (hSep : IsBdrySeparatedSurf L)
    (hBdry : annBdryCarrier L = S ∪ B)
    (hPool : ∀ v ∈ V_pool, v ∈ S) :
    let L' := sgFanSeamByPts S V_pool L
    IsBdrySeparatedSurf L' ∧
    annSurfCarrier L' = annSurfCarrier L ∧
    annBdryCarrier L' = annBdryCarrier L ∧
    (∀ v : R3, (v ∈ annSurfVerts L' ∧ v ∈ S) ↔ (v ∈ V_pool ∨ (v ∈ annSurfVerts L ∧ v ∈ S))) ∧
    (∀ e' : R3 × R3, (e' ∈ annBdryEdges L' ∧ e'.1 ∈ B) ↔ (e' ∈ annBdryEdges L ∧ e'.1 ∈ B)) ∧
    (∀ e' ∈ annBdryEdges L', e'.1 ∈ S →
      ∃ e ∈ annBdryEdges L, e.1 ∈ S ∧
        ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
          e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
          e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2) :=
by
  classical
  have h_nodup_app : ∀ {α : Type} {l₁ l₂ : List α},
      (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
    intro α l₁ l₂
    rw [List.nodup_append]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun x hx1 hx2 => h3 x hx1 x hx2 rfl⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha b hb hab => h3 a ha (hab ▸ hb)⟩⟩

  
  have h_noncoll_dist : ∀ {a b c : R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) → a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hnc
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      apply hnc
      refine (collinear_pair ℝ a c).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rintro rfl
      apply hnc
      refine (collinear_pair ℝ a b).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rintro rfl
      apply hnc
      refine (collinear_pair ℝ c b).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto

  have h_bary_iff : ∀ (t : AnnTri3) (y : R3),
      y ∈ annTriSet t ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    intro t y
    let S_b : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
    change y ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ↔ y ∈ S_b
    constructor
    · have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ S_b := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_b := by
        rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
               z ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
          add_nonneg (mul_nonneg hα hu₀) (mul_nonneg hβ hv₀),
          add_nonneg (mul_nonneg hα hu₁) (mul_nonneg hβ hv₁),
          add_nonneg (mul_nonneg hα hu₂) (mul_nonneg hβ hv₂),
          by nlinarith, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact fun hy => convexHull_min hSub hConv hy
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
      have hConvH : Convex ℝ (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
        convex_convexHull ℝ _
      have ht1 : t.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      rcases lt_or_eq_of_le (add_nonneg hw₁ hw₂) with hs_pos | hs_zero
      · let s : ℝ := w₁ + w₂
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let p : R3 := (w₁ / s) • t.2.1 + (w₂ / s) • t.2.2
        have hp : p ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
          hConvH ht2 ht3 (div_nonneg hw₁ (le_of_lt hs_pos)) (div_nonneg hw₂ (le_of_lt hs_pos))
            (by dsimp [s]; field_simp [hs_ne])
        have hEq : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 = w₀ • t.1 + s • p := by
          ext i
          simp only [p, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hs_ne]
          ring
        rw [hEq]
        exact hConvH ht1 hp hw₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using ht1

  have h_bary_uniq : ∀ {a b c : R3} {w₀ w₁ w₂ w₀' w₁' w₂' : ℝ},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      w₀ + w₁ + w₂ = 1 → w₀' + w₁' + w₂' = 1 →
      w₀ • a + w₁ • b + w₂ • c = w₀' • a + w₁' • b + w₂' • c →
      w₀ = w₀' ∧ w₁ = w₁' ∧ w₂ = w₂' := by
    intro a b c w₀ w₁ w₂ w₀' w₁' w₂' hnc hsum hsum' hEq
    let d₁ : ℝ := w₁ - w₁'
    let d₂ : ℝ := w₂ - w₂'
    have hCoord : ∀ i : Fin 3, d₁ * (b i - a i) + d₂ * (c i - a i) = 0 := by
      intro i
      have hi := congrArg (fun x : R3 => x i) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hd₀ : w₀ - w₀' = -(d₁ + d₂) := by dsimp [d₁, d₂]; linarith
      calc d₁ * (b i - a i) + d₂ * (c i - a i)
          = (w₀ * a i + w₁ * b i + w₂ * c i) - (w₀' * a i + w₁' * b i + w₂' * c i) -
            ((w₀ - w₀') + d₁ + d₂) * a i := by dsimp [d₁, d₂]; ring
        _ = 0 := by rw [hi, hd₀]; ring
    have hd₁0 : d₁ = 0 := by
      by_contra hd₁
      apply hnc
      have hb : b = (-d₂ / d₁) • (c - a) + a := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hci := hCoord i
        field_simp [hd₁]
        linarith
      refine (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))).mpr ⟨c - a, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨-d₂ / d₁, hb⟩
      · exact ⟨1, by simp⟩
    have hd₂0 : d₂ = 0 := by
      by_contra hd₂
      apply hnc
      have hc : c = (-d₁ / d₂) • (b - a) + a := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hci := hCoord i
        field_simp [hd₂]
        linarith
      refine (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))).mpr ⟨b - a, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-d₁ / d₂, hc⟩
    have hw₁_eq : w₁ = w₁' := by dsimp [d₁] at hd₁0; linarith
    have hw₂_eq : w₂ = w₂' := by dsimp [d₂] at hd₂0; linarith
    exact ⟨by linarith, hw₁_eq, hw₂_eq⟩

  have h_mem_verts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]

  have h_mem_dirEdges : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K ↔ ∃ t ∈ K, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
    intro K e
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

  have h_dirEdge_verts : ∀ {K : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro K e he
    rcases (h_mem_dirEdges K e).mp he with ⟨t, ht, rfl | rfl | rfl⟩
    · exact ⟨(h_mem_verts K t.1).mpr ⟨t, ht, Or.inl rfl⟩,
             (h_mem_verts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨(h_mem_verts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
             (h_mem_verts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨(h_mem_verts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
             (h_mem_verts K t.1).mpr ⟨t, ht, Or.inl rfl⟩⟩

  have h_mem_bdryEdges : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    simp only [annBdryEdges, List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩

  have h_openSeg_endpoints_ne : ∀ {u w q : R3},
      u ≠ w → q ∈ openSegment ℝ u w → q ≠ u ∧ q ≠ w := by
    intro u w q hne hq
    rw [openSegment_eq_image] at hq
    rcases hq with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
    refine ⟨?_, ?_⟩
    · intro hqu
      apply hne
      ext i
      have hi := congrArg (fun x : R3 => x i) (hq_eq.trans hqu)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hmul : α * (w i - u i) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · linarith
      · linarith
    · intro hqw
      apply hne
      ext i
      have hi := congrArg (fun x : R3 => x i) (hq_eq.trans hqw)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hmul : (1 - α) * (u i - w i) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · linarith
      · linarith

  have h_seg_open_of_ne : ∀ {u w q : R3},
      q ∈ segment ℝ u w → q ≠ u → q ≠ w → q ∈ openSegment ℝ u w := by
    intro u w q hseg hqu hqw
    rw [segment_eq_image] at hseg
    rcases hseg with ⟨θ, ⟨hθ0, hθ1⟩, hq_eq⟩
    rw [openSegment_eq_image]
    refine ⟨θ, ⟨?_, ?_⟩, hq_eq⟩
    · rcases lt_or_eq_of_le hθ0 with hlt | rfl
      · exact hlt
      · exfalso; apply hqu; simpa using hq_eq.symm
    · rcases lt_or_eq_of_le hθ1 with hlt | rfl
      · exact hlt
      · exfalso; apply hqw; simpa using hq_eq.symm

  
  have h_open_unique : ∀ {K : List AnnTri3} {τ₁ t₂ : AnnTri3} {y : R3},
      IsBdrySeparatedSurf K → τ₁ ∈ K → t₂ ∈ K →
      τ₁.2.1 ∈ annBdryCarrier K → τ₁.2.2 ∈ annBdryCarrier K →
      y ∈ openSegment ℝ τ₁.2.1 τ₁.2.2 → y ∈ annTriSet t₂ → t₂ = τ₁ := by
    intro K τ₁ t₂ y ⟨_, ⟨_, hDirNodup, hNonColl, hConf, _⟩, hSepK⟩ hτ₁ ht₂ hu₁B hw₁B hy_open hy_t₂
    let g₁ := τ₁.1; let u₁ := τ₁.2.1; let w₁ := τ₁.2.2
    have hnc₁ : ¬ Collinear ℝ ({g₁, u₁, w₁} : Set R3) := hNonColl τ₁ hτ₁
    have hdist₁ := h_noncoll_dist hnc₁
    have hy_open' : y ∈ openSegment ℝ u₁ w₁ := hy_open
    rw [openSegment_eq_image] at hy_open'
    rcases hy_open' with ⟨α, ⟨hα0, hα1⟩, hy_eq⟩
    have hy_τ₁ : y ∈ annTriSet τ₁ :=
      (h_bary_iff τ₁ y).mpr ⟨0, 1 - α, α, le_rfl, by linarith, le_of_lt hα0, by ring,
        by dsimp [u₁, w₁] at hy_eq; simpa using hy_eq.symm⟩
    have hy_inter : y ∈ convexHull ℝ (({g₁, u₁, w₁} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hConf τ₁ hτ₁ t₂ ht₂]
      exact ⟨hy_τ₁, hy_t₂⟩
    have hu₁_mem : u₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hnu
      have hSub : ({g₁, u₁, w₁} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ {g₁, w₁} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hnu hx2)
        · exact Or.inr rfl
      have hy_seg : y ∈ segment ℝ g₁ w₁ := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hy_inter
      rw [segment_eq_image] at hy_seg
      rcases hy_seg with ⟨θ, _, hy_seg_eq⟩
      have hEqBary : (0 : ℝ) • g₁ + (1 - α) • u₁ + α • w₁ =
          (1 - θ) • g₁ + (0 : ℝ) • u₁ + θ • w₁ := by
        calc (0 : ℝ) • g₁ + (1 - α) • u₁ + α • w₁
            = (1 - α) • u₁ + α • w₁ := by simp
          _ = y := hy_eq
          _ = (1 - θ) • g₁ + θ • w₁ := hy_seg_eq.symm
          _ = (1 - θ) • g₁ + (0 : ℝ) • u₁ + θ • w₁ := by simp
      have hUniq := h_bary_uniq hnc₁ (show (0 : ℝ) + (1 - α) + α = 1 by ring)
        (show (1 - θ) + 0 + θ = 1 by ring) hEqBary
      linarith [hUniq.2.1]
    have hw₁_mem : w₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hnw
      have hSub : ({g₁, u₁, w₁} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ {g₁, u₁} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hnw hx2)
      have hy_seg : y ∈ segment ℝ g₁ u₁ := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hy_inter
      rw [segment_eq_image] at hy_seg
      rcases hy_seg with ⟨θ, _, hy_seg_eq⟩
      have hEqBary : (0 : ℝ) • g₁ + (1 - α) • u₁ + α • w₁ =
          (1 - θ) • g₁ + θ • u₁ + (0 : ℝ) • w₁ := by
        calc (0 : ℝ) • g₁ + (1 - α) • u₁ + α • w₁
            = (1 - α) • u₁ + α • w₁ := by simp
          _ = y := hy_eq
          _ = (1 - θ) • g₁ + θ • u₁ := hy_seg_eq.symm
          _ = (1 - θ) • g₁ + θ • u₁ + (0 : ℝ) • w₁ := by simp
      have hUniq := h_bary_uniq hnc₁ (show (0 : ℝ) + (1 - α) + α = 1 by ring)
        (show (1 - θ) + θ + 0 = 1 by ring) hEqBary
      linarith [hUniq.2.2]
    have ht₂1_notB : t₂.1 ∉ annBdryCarrier K := (hSepK t₂ ht₂).1
    have hu₁_ne_t₂1 : u₁ ≠ t₂.1 := fun h => ht₂1_notB (h ▸ hu₁B)
    have hw₁_ne_t₂1 : w₁ ≠ t₂.1 := fun h => ht₂1_notB (h ▸ hw₁B)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁_mem hw₁_mem
    have hu₁_23 : u₁ = t₂.2.1 ∨ u₁ = t₂.2.2 := by tauto
    have hw₁_23 : w₁ = t₂.2.1 ∨ w₁ = t₂.2.2 := by tauto
    have huw_bdry : (u₁, w₁) ∈ annBdryEdges K := ((hSepK τ₁ hτ₁).2.2).mpr ⟨hu₁B, hw₁B⟩
    have hwu_not_dir : (w₁, u₁) ∉ annDirEdges K := ((h_mem_bdryEdges K (u₁, w₁)).mp huw_bdry).2
    have ht₂_dir : (t₂.2.1, t₂.2.2) ∈ annDirEdges K :=
      (h_mem_dirEdges K _).mpr ⟨t₂, ht₂, Or.inr (Or.inl rfl)⟩
    have ht₂_pair : t₂.2.1 = u₁ ∧ t₂.2.2 = w₁ := by
      rcases hu₁_23 with hu_eq | hu_eq <;> rcases hw₁_23 with hw_eq | hw_eq
      · exfalso; exact hdist₁.2.1 (hu_eq.trans hw_eq.symm)
      · exact ⟨hu_eq.symm, hw_eq.symm⟩
      · exfalso; apply hwu_not_dir; rwa [hw_eq, hu_eq]
      · exfalso; exact hdist₁.2.1 (hu_eq.trans hw_eq.symm)
    by_contra hne_t
    obtain ⟨s, r, hK_eq⟩ := List.append_of_mem hτ₁
    have ht₂_sr : t₂ ∈ s ∨ t₂ ∈ r := by
      rw [hK_eq, List.mem_append, List.mem_cons] at ht₂
      rcases ht₂ with hs | rfl | hr
      · exact Or.inl hs
      · exact False.elim (hne_t rfl)
      · exact Or.inr hr
    have hDir_eq : annDirEdges K =
        annDirEdges s ++ ([(g₁, u₁), (u₁, w₁), (w₁, g₁)] ++ annDirEdges r) := by
      rw [hK_eq]
      simp [annDirEdges, List.flatMap_append, g₁, u₁, w₁]
    rw [hDir_eq] at hDirNodup
    obtain ⟨_, hNodup_rest, hDisj_s⟩ := h_nodup_app.mp hDirNodup
    obtain ⟨_, _, hDisj_mid_r⟩ := h_nodup_app.mp hNodup_rest
    have huw_mid : (u₁, w₁) ∈ [(g₁, u₁), (u₁, w₁), (w₁, g₁)] := by simp
    rcases ht₂_sr with hs | hr
    · have huw_s : (u₁, w₁) ∈ annDirEdges s := by
        rw [← ht₂_pair.1, ← ht₂_pair.2]
        exact (h_mem_dirEdges s _).mpr ⟨t₂, hs, Or.inr (Or.inl rfl)⟩
      exact hDisj_s (u₁, w₁) huw_s (List.mem_append_left _ huw_mid)
    · have huw_r : (u₁, w₁) ∈ annDirEdges r := by
        rw [← ht₂_pair.1, ← ht₂_pair.2]
        exact (h_mem_dirEdges r _).mpr ⟨t₂, hr, Or.inr (Or.inl rfl)⟩
      exact hDisj_mid_r (u₁, w₁) huw_mid huw_r

  have h_seg_in_left : ∀ {A_set B_set : Set R3} {u w z₀ : R3},
      IsClosed A_set → IsClosed B_set → Disjoint A_set B_set →
      segment ℝ u w ⊆ A_set ∪ B_set → z₀ ∈ segment ℝ u w → z₀ ∈ A_set →
      segment ℝ u w ⊆ A_set := by
    intro A_set B_set u w z₀ hClA hClB hDisjAB hSub hz₀_seg hz₀_A y hy_seg
    by_contra hy_notA
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ B_setᶜ ∪ A_setᶜ := by
      intro x _
      by_cases hxA : x ∈ A_set
      · exact Or.inl (Set.disjoint_left.mp hDisjAB hxA)
      · exact Or.inr hxA
    obtain ⟨x, hx_seg, hx_notB, hx_notA⟩ :=
      hPre B_setᶜ A_setᶜ hClB.isOpen_compl hClA.isOpen_compl hSubUV
        ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisjAB hz₀_A⟩ ⟨y, hy_seg, hy_notA⟩
    rcases hSub hx_seg with hxA | hxB
    · exact hx_notA hxA
    · exact hx_notB hxB

  have h_insert_noop : ∀ (q : R3) (M : List AnnTri3),
      (∀ τ ∈ M, ¬ (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)) →
      sgInsertSeamPt S q M = M := by
    intro q M hNo
    induction M with
    | nil => rfl
    | cons τ τs ih =>
      have h1 : ¬ (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2) :=
        hNo τ List.mem_cons_self
      have hd : @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
          (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) h1
      simp only [sgInsertSeamPt, List.flatMap_cons, hd]
      exact congrArg (τ :: ·) (ih fun t ht => hNo t (List.mem_cons_of_mem τ ht))

  have h_s2 : ∀ (K : List AnnTri3) (q : R3),
      IsBdrySeparatedSurf K → annBdryCarrier K = S ∪ B → q ∈ S →
      (q ∈ annSurfVerts K ∧ sgInsertSeamPt S q K = K) ∨
      (q ∉ annSurfVerts K ∧ ∃ (A C : List AnnTri3) (τ₀ : AnnTri3),
        K = A ++ [τ₀] ++ C ∧
        sgInsertSeamPt S q K = A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C ∧
        τ₀.2.1 ∈ S ∧ τ₀.2.2 ∈ S ∧ q ∈ openSegment ℝ τ₀.2.1 τ₀.2.2) := by
    intro K q hSepK hBdryK hqS
    have hqBdry : q ∈ annBdryCarrier K := by rw [hBdryK]; exact Or.inl hqS
    by_cases hqV : q ∈ annSurfVerts K
    · left
      refine ⟨hqV, h_insert_noop q K ?_⟩
      rintro τ hτ ⟨hτ21, hτ22, hq_open⟩
      rcases (h_mem_verts K q).mp hqV with ⟨t₂, ht₂, hqt₂⟩
      have hq_tri : q ∈ annTriSet t₂ := by
        apply subset_convexHull ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact hqt₂
      have ht_eq : t₂ = τ := h_open_unique hSepK hτ ht₂
        (by rw [hBdryK]; exact Or.inl hτ21) (by rw [hBdryK]; exact Or.inl hτ22) hq_open hq_tri
      rw [ht_eq] at hqt₂
      have hdist := h_noncoll_dist (hSepK.2.1.2.2.1 τ hτ)
      have hne_end := h_openSeg_endpoints_ne hdist.2.1 hq_open
      rcases hqt₂ with rfl | h2 | h3
      · exact (hSepK.2.2 τ hτ).1 hqBdry
      · exact hne_end.1 h2
      · exact hne_end.2 h3
    · right
      refine ⟨hqV, ?_⟩
      rcases hqBdry with ⟨e, he_bdry, hq_seg⟩
      have he_dir : e ∈ annDirEdges K := ((h_mem_bdryEdges K e).mp he_bdry).1
      have he_sub_bdry : segment ℝ e.1 e.2 ⊆ annBdryCarrier K := fun z hz => ⟨e, he_bdry, hz⟩
      have he1_bdry : e.1 ∈ annBdryCarrier K := he_sub_bdry (left_mem_segment ℝ e.1 e.2)
      have he2_bdry : e.2 ∈ annBdryCarrier K := he_sub_bdry (right_mem_segment ℝ e.1 e.2)
      rcases (h_mem_dirEdges K e).mp he_dir with ⟨τ₀, hτ₀, he_cases⟩
      have hτ₀1_notB : τ₀.1 ∉ annBdryCarrier K := (hSepK.2.2 τ₀ hτ₀).1
      have he_eq : e = (τ₀.2.1, τ₀.2.2) := by
        rcases he_cases with rfl | rfl | rfl
        · exact False.elim (hτ₀1_notB he1_bdry)
        · rfl
        · exact False.elim (hτ₀1_notB he2_bdry)
      rw [he_eq] at hq_seg he_sub_bdry
      have hSeg_S : segment ℝ τ₀.2.1 τ₀.2.2 ⊆ S :=
        h_seg_in_left hClosed_S hClosed_B hDisj (hBdryK ▸ he_sub_bdry) hq_seg hqS
      have hu₀_S : τ₀.2.1 ∈ S := hSeg_S (left_mem_segment ℝ _ _)
      have hw₀_S : τ₀.2.2 ∈ S := hSeg_S (right_mem_segment ℝ _ _)
      have hq_ne_u : q ≠ τ₀.2.1 := fun h =>
        hqV (h ▸ (h_mem_verts K τ₀.2.1).mpr ⟨τ₀, hτ₀, Or.inr (Or.inl rfl)⟩)
      have hq_ne_w : q ≠ τ₀.2.2 := fun h =>
        hqV (h ▸ (h_mem_verts K τ₀.2.2).mpr ⟨τ₀, hτ₀, Or.inr (Or.inr rfl)⟩)
      have hq_open : q ∈ openSegment ℝ τ₀.2.1 τ₀.2.2 :=
        h_seg_open_of_ne hq_seg hq_ne_u hq_ne_w
      obtain ⟨A, C, hK_eq⟩ := List.append_of_mem hτ₀
      have hK_eq' : K = A ++ [τ₀] ++ C := by simpa [List.append_assoc] using hK_eq
      have hKNodup : K.Nodup := hSepK.2.1.1
      rw [hK_eq] at hKNodup
      obtain ⟨_, hNodup_cons, hDisj_AC⟩ := h_nodup_app.mp hKNodup
      obtain ⟨hτ₀_not_C, _⟩ := List.nodup_cons.mp hNodup_cons
      have hτ₀_not_A : τ₀ ∉ A := fun hA => hDisj_AC τ₀ hA List.mem_cons_self
      have hNoOther : ∀ t ∈ K, t ≠ τ₀ →
          ¬ (t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ q ∈ openSegment ℝ t.2.1 t.2.2) := by
        rintro t ht hne ⟨_, _, hq_open_t⟩
        have hq_tri_t : q ∈ annTriSet t := by
          have hsub : segment ℝ t.2.1 t.2.2 ⊆ annTriSet t :=
            (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          exact hsub (openSegment_subset_segment ℝ _ _ hq_open_t)
        exact hne (h_open_unique hSepK hτ₀ ht
          (by rw [hBdryK]; exact Or.inl hu₀_S) (by rw [hBdryK]; exact Or.inl hw₀_S) hq_open hq_tri_t)
      have hInsA : sgInsertSeamPt S q A = A :=
        h_insert_noop q A fun t ht => hNoOther t (by rw [hK_eq]; exact List.mem_append_left _ ht)
          (fun h => hτ₀_not_A (h ▸ ht))
      have hInsC : sgInsertSeamPt S q C = C :=
        h_insert_noop q C fun t ht => hNoOther t
          (by rw [hK_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem τ₀ ht))
          (fun h => hτ₀_not_C (h ▸ ht))
      have hd₀ : @decide (τ₀.2.1 ∈ S ∧ τ₀.2.2 ∈ S ∧ q ∈ openSegment ℝ τ₀.2.1 τ₀.2.2)
          (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨hu₀_S, hw₀_S, hq_open⟩
      have hInsK : sgInsertSeamPt S q K =
          A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C := by
        rw [hK_eq']
        simp only [sgInsertSeamPt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hd₀]
        change sgInsertSeamPt S q A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++
            sgInsertSeamPt S q C = _
        rw [hInsA, hInsC]
      exact ⟨A, C, τ₀, hK_eq', hInsK, hu₀_S, hw₀_S, hq_open⟩

  
  have h_s3 : ∀ (A C : List AnnTri3) (τ₀ : AnnTri3) (q : R3),
      IsBdrySeparatedSurf (A ++ [τ₀] ++ C) →
      q ∉ annSurfVerts (A ++ [τ₀] ++ C) →
      τ₀.2.1 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      τ₀.2.2 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      q ∈ openSegment ℝ τ₀.2.1 τ₀.2.2 →
      (let K := A ++ [τ₀] ++ C
       let K₁ := A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C
       K₁ ≠ [] ∧
       annSurfCarrier K₁ = annSurfCarrier K ∧
       (∀ v : R3, v ∈ annSurfVerts K₁ ↔ v = q ∨ v ∈ annSurfVerts K) ∧
       K₁.Nodup ∧
       (annDirEdges K₁).Nodup ∧
       (∀ t' ∈ K₁, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3)) ∧
       (∀ t₁' ∈ K₁, ∀ t₂' ∈ K₁,
         annTriSet t₁' ∩ annTriSet t₂' =
           convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
             ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)))) := by
    intro A C τ₀ q hSepK hqNotV hu₀B hw₀B hq_open
    let K := A ++ [τ₀] ++ C
    let g₀ := τ₀.1; let u₀ := τ₀.2.1; let w₀ := τ₀.2.2
    let τ_L : AnnTri3 := (g₀, u₀, q)
    let τ_R : AnnTri3 := (g₀, q, w₀)
    let K₁ := A ++ [τ_L, τ_R] ++ C
    obtain ⟨_, ⟨hKNodup, hDirNodup, hNonColl, hConf, _⟩, hSepCl⟩ := hSepK
    have hτ₀_mem : τ₀ ∈ K := by simp [K]
    have hnc₀ : ¬ Collinear ℝ ({g₀, u₀, w₀} : Set R3) := hNonColl τ₀ hτ₀_mem
    obtain ⟨hgu, huw, hwg⟩ := h_noncoll_dist hnc₀
    have hqg : q ≠ g₀ := fun h => hqNotV (h ▸ (h_mem_verts K g₀).mpr ⟨τ₀, hτ₀_mem, Or.inl rfl⟩)
    have hqu : q ≠ u₀ := fun h => hqNotV (h ▸ (h_mem_verts K u₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inl rfl)⟩)
    have hqw : q ≠ w₀ := fun h => hqNotV (h ▸ (h_mem_verts K w₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inr rfl)⟩)
    have hq_open' : q ∈ openSegment ℝ u₀ w₀ := hq_open
    rw [openSegment_eq_image] at hq_open'
    rcases hq_open' with ⟨α, ⟨hα0, hα1⟩, hq_eq_symm⟩
    have hq_eq : q = (1 - α) • u₀ + α • w₀ := hq_eq_symm.symm
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have h1α_pos : 0 < 1 - α := by linarith
    have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos

    have hNe₁ : K₁ ≠ [] := by simp [K₁]

    have hVerts₁ : ∀ v : R3, v ∈ annSurfVerts K₁ ↔ v = q ∨ v ∈ annSurfVerts K := by
      intro v
      rw [h_mem_verts K₁ v, h_mem_verts K v]
      simp only [K₁, K, τ_L, τ_R, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨t, (htA | rfl | rfl) | htC, hv⟩
        · exact Or.inr ⟨t, Or.inl (Or.inl htA), hv⟩
        · rcases hv with rfl | rfl | rfl
          · exact Or.inr ⟨τ₀, Or.inl (Or.inr rfl), Or.inl rfl⟩
          · exact Or.inr ⟨τ₀, Or.inl (Or.inr rfl), Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
        · rcases hv with rfl | rfl | rfl
          · exact Or.inr ⟨τ₀, Or.inl (Or.inr rfl), Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨τ₀, Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)⟩
        · exact Or.inr ⟨t, Or.inr htC, hv⟩
      · rintro (rfl | ⟨t, (htA | rfl) | htC, hv⟩)
        · exact ⟨τ_L, Or.inl (Or.inr (Or.inl rfl)), Or.inr (Or.inr rfl)⟩
        · exact ⟨t, Or.inl (Or.inl htA), hv⟩
        · rcases hv with rfl | rfl | rfl
          · exact ⟨τ_L, Or.inl (Or.inr (Or.inl rfl)), Or.inl rfl⟩
          · exact ⟨τ_L, Or.inl (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
          · exact ⟨τ_R, Or.inl (Or.inr (Or.inr rfl)), Or.inr (Or.inr rfl)⟩
        · exact ⟨t, Or.inr htC, hv⟩

    have hq_in_τ₀ : q ∈ annTriSet τ₀ :=
      (h_bary_iff τ₀ q).mpr ⟨0, 1 - α, α, le_rfl, le_of_lt h1α_pos, le_of_lt hα0, by ring,
        by simpa [u₀, w₀] using hq_eq⟩
    have hSub_L : annTriSet τ_L ⊆ annTriSet τ₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [τ_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [g₀])
      · exact subset_convexHull ℝ _ (by simp [u₀])
      · exact hq_in_τ₀
    have hSub_R : annTriSet τ_R ⊆ annTriSet τ₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [τ_R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [g₀])
      · exact hq_in_τ₀
      · exact subset_convexHull ℝ _ (by simp [w₀])
    have hTriUnion : annTriSet τ_L ∪ annTriSet τ_R = annTriSet τ₀ := by
      refine Set.Subset.antisymm (Set.union_subset hSub_L hSub_R) ?_
      intro y hy
      rcases (h_bary_iff τ₀ y).mp hy with ⟨β_g, β_u, β_w, hβg, hβu, hβw, hβsum, hy_bary⟩
      rcases le_total β_w (α * (β_u + β_w)) with hle | hge
      · left
        refine (h_bary_iff τ_L y).mpr ⟨β_g, (α * β_u - (1 - α) * β_w) / α, β_w / α,
          hβg, div_nonneg (by linarith) (le_of_lt hα0), div_nonneg hβw (le_of_lt hα0),
          by field_simp [hα_ne]; nlinarith, ?_⟩
        rw [hy_bary]
        dsimp only [τ_L]
        rw [hq_eq]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g₀, u₀, w₀]
        field_simp [hα_ne]
        ring
      · right
        refine (h_bary_iff τ_R y).mpr ⟨β_g, β_u / (1 - α), ((1 - α) * β_w - α * β_u) / (1 - α),
          hβg, div_nonneg hβu (le_of_lt h1α_pos), div_nonneg (by linarith) (le_of_lt h1α_pos),
          by field_simp [h1α_ne]; nlinarith, ?_⟩
        rw [hy_bary]
        dsimp only [τ_R]
        rw [hq_eq]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g₀, u₀, w₀]
        field_simp [h1α_ne]
        ring

    have hCar₁ : annSurfCarrier K₁ = annSurfCarrier K := by
      ext y
      simp only [annSurfCarrier, K₁, K, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, (htA | rfl | rfl) | htC, hy⟩
        · exact ⟨t, Or.inl (Or.inl htA), hy⟩
        · exact ⟨τ₀, Or.inl (Or.inr rfl), hSub_L hy⟩
        · exact ⟨τ₀, Or.inl (Or.inr rfl), hSub_R hy⟩
        · exact ⟨t, Or.inr htC, hy⟩
      · rintro ⟨t, (htA | rfl) | htC, hy⟩
        · exact ⟨t, Or.inl (Or.inl htA), hy⟩
        · rw [← hTriUnion] at hy
          rcases hy with hyL | hyR
          · exact ⟨τ_L, Or.inl (Or.inr (Or.inl rfl)), hyL⟩
          · exact ⟨τ_R, Or.inl (Or.inr (Or.inr rfl)), hyR⟩
        · exact ⟨t, Or.inr htC, hy⟩

    have hNodup₁ : K₁.Nodup := by
      have hKN : (A ++ ([τ₀] ++ C)).Nodup := by simpa [List.append_assoc] using hKNodup
      obtain ⟨hAN, hτCN, hDisj_A_τC⟩ := h_nodup_app.mp hKN
      obtain ⟨_, hCN⟩ := List.nodup_cons.mp hτCN
      have hDisj_AC : ∀ t ∈ A, t ∉ C := fun t htA htC =>
        hDisj_A_τC t htA (List.mem_cons_of_mem τ₀ htC)
      have hLR_not_K : ∀ t ∈ ([τ_L, τ_R] : List AnnTri3), t ∉ K := by
        rintro t ht hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hqNotV ((h_mem_verts K q).mpr ⟨τ_L, hmem, Or.inr (Or.inr rfl)⟩)
        · exact hqNotV ((h_mem_verts K q).mpr ⟨τ_R, hmem, Or.inr (Or.inl rfl)⟩)
      have hMidN : ([τ_L, τ_R] : List AnnTri3).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_singleton, τ_L, τ_R, Prod.mk.injEq]
        rintro ⟨_, huq, _⟩
        exact hqu huq.symm
      have hK₁_assoc : K₁ = A ++ ([τ_L, τ_R] ++ C) := by simp [K₁, List.append_assoc]
      rw [hK₁_assoc]
      refine h_nodup_app.mpr ⟨hAN, h_nodup_app.mpr ⟨hMidN, hCN, ?_⟩, ?_⟩
      · intro t ht htC
        exact hLR_not_K t ht (by simp [K, htC])
      · intro t htA htMC
        rcases List.mem_append.mp htMC with htM | htC
        · exact hLR_not_K t htM (by simp [K, htA])
        · exact hDisj_AC t htA htC

    have hDirNodup₁ : (annDirEdges K₁).Nodup := by
      have hDN := hDirNodup
      have hDK_eq : annDirEdges K =
          annDirEdges A ++ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] ++ annDirEdges C) := by
        simp [K, annDirEdges, List.flatMap_append, List.append_assoc, g₀, u₀, w₀]
      change (annDirEdges K).Nodup at hDN
      rw [hDK_eq] at hDN
      obtain ⟨hDAN, hRestN, hDisj_DA⟩ := h_nodup_app.mp hDN
      obtain ⟨_, hDCN, hDisj_MidC⟩ := h_nodup_app.mp hRestN
      let mid₁ : List (R3 × R3) := [(g₀, u₀), (u₀, q), (q, g₀), (g₀, q), (q, w₀), (w₀, g₀)]
      have hMid₁N : mid₁.Nodup := by
        dsimp only [mid₁]
        rw [List.nodup_cons]; refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact hgu h
          · exact hqg h.symm
          · exact hqu h.symm
          · exact hqg h.symm
          · exact hwg h.symm
        rw [List.nodup_cons]; refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact hqu h.symm
          · exact hgu h.symm
          · exact hqu h.symm
          · exact hqg h
        rw [List.nodup_cons]; refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact hqg h
          · exact hwg h.symm
          · exact hqw h
        rw [List.nodup_cons]; refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hqg h.symm
          · exact hqg h
        rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨h, _⟩
        exact hqw h
      have hq_edge_not_DK : ∀ e : R3 × R3, (e.1 = q ∨ e.2 = q) → e ∉ annDirEdges K := by
        rintro e hqe heK
        have hv := h_dirEdge_verts heK
        rcases hqe with h1 | h2
        · exact hqNotV (h1 ▸ hv.1)
        · exact hqNotV (h2 ▸ hv.2)
      have hgu_mid₀ : (g₀, u₀) ∈ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] : List (R3 × R3)) := by simp
      have hwg_mid₀ : (w₀, g₀) ∈ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] : List (R3 × R3)) := by simp
      have hMid₁_disj_A : ∀ e ∈ mid₁, e ∉ annDirEdges A := by
        intro e he heA
        have heK : e ∈ annDirEdges K := by
          rw [hDK_eq]; exact List.mem_append_left _ heA
        simp only [mid₁, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hDisj_DA _ heA (List.mem_append_left _ hgu_mid₀)
        · exact hq_edge_not_DK _ (Or.inr rfl) heK
        · exact hq_edge_not_DK _ (Or.inl rfl) heK
        · exact hq_edge_not_DK _ (Or.inr rfl) heK
        · exact hq_edge_not_DK _ (Or.inl rfl) heK
        · exact hDisj_DA _ heA (List.mem_append_left _ hwg_mid₀)
      have hMid₁_disj_C : ∀ e ∈ mid₁, e ∉ annDirEdges C := by
        intro e he heC
        have heK : e ∈ annDirEdges K := by
          rw [hDK_eq]; exact List.mem_append_right _ (List.mem_append_right _ heC)
        simp only [mid₁, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hDisj_MidC _ hgu_mid₀ heC
        · exact hq_edge_not_DK _ (Or.inr rfl) heK
        · exact hq_edge_not_DK _ (Or.inl rfl) heK
        · exact hq_edge_not_DK _ (Or.inr rfl) heK
        · exact hq_edge_not_DK _ (Or.inl rfl) heK
        · exact hDisj_MidC _ hwg_mid₀ heC
      have hDK₁_eq : annDirEdges K₁ = annDirEdges A ++ (mid₁ ++ annDirEdges C) := by
        simp [K₁, mid₁, τ_L, τ_R, annDirEdges, List.flatMap_append, List.append_assoc]
      rw [hDK₁_eq]
      refine h_nodup_app.mpr ⟨hDAN, h_nodup_app.mpr ⟨hMid₁N, hDCN, hMid₁_disj_C⟩, ?_⟩
      intro e heA heMC
      rcases List.mem_append.mp heMC with heM | heC
      · exact hMid₁_disj_A e heM heA
      · exact hDisj_DA e heA (List.mem_append_right _ heC)

    have hNC_L : ¬ Collinear ℝ ({g₀, u₀, q} : Set R3) := by
      intro hcol
      apply hnc₀
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : u₀ ∈ ({g₀, u₀, q} : Set R3))).mp hcol
      obtain ⟨r_g, hrg⟩ := hv g₀ (by simp)
      obtain ⟨r_q, hrq⟩ := hv q (by simp)
      rw [vadd_eq_add] at hrg hrq
      have hw₀_eq : w₀ = (r_q / α) • v + u₀ := by
        ext i
        have hi := congrArg (fun x : R3 => x i) (hq_eq.symm.trans hrq)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [hα_ne]
        linarith
      refine (collinear_iff_of_mem (by simp : u₀ ∈ ({g₀, u₀, w₀} : Set R3))).mpr ⟨v, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨r_g, hrg⟩
      · exact ⟨0, by simp⟩
      · exact ⟨r_q / α, hw₀_eq⟩

    have hNC_R : ¬ Collinear ℝ ({g₀, q, w₀} : Set R3) := by
      intro hcol
      apply hnc₀
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : w₀ ∈ ({g₀, q, w₀} : Set R3))).mp hcol
      obtain ⟨r_g, hrg⟩ := hv g₀ (by simp)
      obtain ⟨r_q, hrq⟩ := hv q (by simp)
      rw [vadd_eq_add] at hrg hrq
      have hu₀_eq : u₀ = (r_q / (1 - α)) • v + w₀ := by
        ext i
        have hi := congrArg (fun x : R3 => x i) (hq_eq.symm.trans hrq)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [h1α_ne]
        linarith
      refine (collinear_iff_of_mem (by simp : w₀ ∈ ({g₀, u₀, w₀} : Set R3))).mpr ⟨v, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact ⟨r_g, hrg⟩
      · exact ⟨r_q / (1 - α), hu₀_eq⟩
      · exact ⟨0, by simp⟩

    have hNonColl₁ : ∀ t' ∈ K₁, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      simp only [K₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with (htA | rfl | rfl) | htC
      · exact hNonColl t' (by simp [htA])
      · exact hNC_L
      · exact hNC_R
      · exact hNonColl t' (by simp [htC])

    have hNoBothUW : ∀ t : AnnTri3, (t ∈ A ∨ t ∈ C) →
        w₀ ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∨ u₀ ∉ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t htAC
      by_contra hboth
      have hw_in : w₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3) :=
        Classical.not_not.mp fun hnw => hboth (Or.inl hnw)
      have hu_in : u₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3) :=
        Classical.not_not.mp fun hnu => hboth (Or.inr hnu)
      have htK : t ∈ K := by rcases htAC with h | h <;> simp [K, h]
      have ht1_notB : t.1 ∉ annBdryCarrier K := (hSepCl t htK).1
      have hu_ne_t1 : u₀ ≠ t.1 := fun h => ht1_notB (h ▸ hu₀B)
      have hw_ne_t1 : w₀ ≠ t.1 := fun h => ht1_notB (h ▸ hw₀B)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in hw_in
      have hu_23 : u₀ = t.2.1 ∨ u₀ = t.2.2 := by tauto
      have hw_23 : w₀ = t.2.1 ∨ w₀ = t.2.2 := by tauto
      have huw_bdry : (u₀, w₀) ∈ annBdryEdges K := ((hSepCl τ₀ hτ₀_mem).2.2).mpr ⟨hu₀B, hw₀B⟩
      have hwu_not_dir : (w₀, u₀) ∉ annDirEdges K := ((h_mem_bdryEdges K (u₀, w₀)).mp huw_bdry).2
      have ht_dir : (t.2.1, t.2.2) ∈ annDirEdges K :=
        (h_mem_dirEdges K _).mpr ⟨t, htK, Or.inr (Or.inl rfl)⟩
      have ht_pair : t.2.1 = u₀ ∧ t.2.2 = w₀ := by
        rcases hu_23 with hu_eq | hu_eq <;> rcases hw_23 with hw_eq | hw_eq
        · exfalso; exact huw (hu_eq.trans hw_eq.symm)
        · exact ⟨hu_eq.symm, hw_eq.symm⟩
        · exfalso; apply hwu_not_dir; rwa [hw_eq, hu_eq]
        · exfalso; exact huw (hu_eq.trans hw_eq.symm)
      have hDN : (annDirEdges K).Nodup := hDirNodup
      have hDK_eq : annDirEdges K =
          annDirEdges A ++ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] ++ annDirEdges C) := by
        simp [K, annDirEdges, List.flatMap_append, List.append_assoc, g₀, u₀, w₀]
      rw [hDK_eq] at hDN
      obtain ⟨_, hRestN, hDisj_DA⟩ := h_nodup_app.mp hDN
      obtain ⟨_, _, hDisj_MidC⟩ := h_nodup_app.mp hRestN
      have huw_mid₀ : (u₀, w₀) ∈ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] : List (R3 × R3)) := by simp
      rcases htAC with htA | htC
      · have huw_A : (u₀, w₀) ∈ annDirEdges A := by
          rw [← ht_pair.1, ← ht_pair.2]
          exact (h_mem_dirEdges A _).mpr ⟨t, htA, Or.inr (Or.inl rfl)⟩
        exact hDisj_DA _ huw_A (List.mem_append_left _ huw_mid₀)
      · have huw_C : (u₀, w₀) ∈ annDirEdges C := by
          rw [← ht_pair.1, ← ht_pair.2]
          exact (h_mem_dirEdges C _).mpr ⟨t, htC, Or.inr (Or.inl rfl)⟩
        exact hDisj_MidC _ huw_mid₀ huw_C

    have hConf_LR : annTriSet τ_L ∩ annTriSet τ_R ⊆
        convexHull ℝ (({τ_L.1, τ_L.2.1, τ_L.2.2} : Set R3) ∩ {τ_R.1, τ_R.2.1, τ_R.2.2}) := by
      intro y ⟨hyL, hyR⟩
      rcases (h_bary_iff τ_L y).mp hyL with ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hyc⟩
      rcases (h_bary_iff τ_R y).mp hyR with ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, hdsum, hyd⟩
      have hyc' : y = c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ := by
        rw [hyc]; dsimp only [τ_L]; rw [hq_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hyd' : y = d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ := by
        rw [hyd]; dsimp only [τ_R]; rw [hq_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hUniq := h_bary_uniq hnc₀
        (show c₀ + (c₁ + (1 - α) * c₂) + α * c₂ = 1 by nlinarith)
        (show d₀ + (1 - α) * d₁ + (α * d₁ + d₂) = 1 by nlinarith)
        (hyc'.symm.trans hyd')
      have hc₁0 : c₁ = 0 := by
        have hcomb : α * c₁ + (1 - α) * d₂ = 0 := by nlinarith [hUniq.2.1, hUniq.2.2]
        nlinarith
      have hy_gq : y = c₀ • g₀ + c₂ • q := by
        rw [hyc, hc₁0]; simp [τ_L]
      rw [hy_gq]
      exact (convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [τ_L, τ_R]))
        (subset_convexHull ℝ _ (by simp [τ_L, τ_R])) hc₀ hc₂ (by linarith))

    have hConf_L_AC : ∀ t : AnnTri3, (t ∈ A ∨ t ∈ C) →
        annTriSet τ_L ∩ annTriSet t ⊆
          convexHull ℝ (({τ_L.1, τ_L.2.1, τ_L.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
      intro t htAC y ⟨hyL, hyt⟩
      have htK : t ∈ K := by rcases htAC with h | h <;> simp [K, h]
      have hy_inter₀ : y ∈ convexHull ℝ (({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
        rw [← hConf τ₀ hτ₀_mem t htK]
        exact ⟨hSub_L hyL, hyt⟩
      rcases hNoBothUW t htAC with hnw | hnu
      · refine convexHull_mono ?_ hy_inter₀
        intro x ⟨hx0, hxt⟩
        refine ⟨?_, hxt⟩
        simp only [τ_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
        rcases hx0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hnw hxt)
      · have hSub_gw : ({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {g₀, w₀} := by
          intro x ⟨hx0, hxt⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hnu hxt)
          · exact Or.inr rfl
        have hy_seg : y ∈ segment ℝ g₀ w₀ := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub_gw hy_inter₀
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨θ, _, hy_seg_eq⟩
        rcases (h_bary_iff τ_L y).mp hyL with ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hyc⟩
        have hyc' : y = c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ := by
          rw [hyc]; dsimp only [τ_L]; rw [hq_eq]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hEqBary : c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ =
            (1 - θ) • g₀ + (0 : ℝ) • u₀ + θ • w₀ := by
          calc c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ = y := hyc'.symm
            _ = (1 - θ) • g₀ + θ • w₀ := hy_seg_eq.symm
            _ = (1 - θ) • g₀ + (0 : ℝ) • u₀ + θ • w₀ := by simp
        have hUniq := h_bary_uniq hnc₀
          (show c₀ + (c₁ + (1 - α) * c₂) + α * c₂ = 1 by nlinarith)
          (show (1 - θ) + 0 + θ = 1 by ring) hEqBary
        have hc₁0 : c₁ = 0 := by nlinarith [hUniq.2.1]
        have hc₂0 : c₂ = 0 := by nlinarith [hUniq.2.1]
        have hc₀1 : c₀ = 1 := by linarith
        have hy_g₀ : y = g₀ := by rw [hyc, hc₀1, hc₁0, hc₂0]; simp [τ_L]
        have hg₀_in_t : g₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          by_contra hng
          have hSub_w : ({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {w₀} := by
            intro x ⟨hx0, hxt⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
            rcases hx0 with rfl | rfl | rfl
            · exact False.elim (hng hxt)
            · exact False.elim (hnu hxt)
            · rfl
          have hg_in_w : g₀ ∈ convexHull ℝ ({w₀} : Set R3) :=
            convexHull_mono hSub_w (hy_g₀ ▸ hy_inter₀)
          rw [convexHull_singleton] at hg_in_w
          exact hwg (Set.mem_singleton_iff.mp hg_in_w).symm
        rw [hy_g₀]
        exact subset_convexHull ℝ _ ⟨by simp [τ_L], hg₀_in_t⟩

    have hConf_R_AC : ∀ t : AnnTri3, (t ∈ A ∨ t ∈ C) →
        annTriSet τ_R ∩ annTriSet t ⊆
          convexHull ℝ (({τ_R.1, τ_R.2.1, τ_R.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
      intro t htAC y ⟨hyR, hyt⟩
      have htK : t ∈ K := by rcases htAC with h | h <;> simp [K, h]
      have hy_inter₀ : y ∈ convexHull ℝ (({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
        rw [← hConf τ₀ hτ₀_mem t htK]
        exact ⟨hSub_R hyR, hyt⟩
      rcases hNoBothUW t htAC with hnw | hnu
      · have hSub_gu : ({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {g₀, u₀} := by
          intro x ⟨hx0, hxt⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hnw hxt)
        have hy_seg : y ∈ segment ℝ g₀ u₀ := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub_gu hy_inter₀
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨θ, _, hy_seg_eq⟩
        rcases (h_bary_iff τ_R y).mp hyR with ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, hdsum, hyd⟩
        have hyd' : y = d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ := by
          rw [hyd]; dsimp only [τ_R]; rw [hq_eq]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hEqBary : d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ =
            (1 - θ) • g₀ + θ • u₀ + (0 : ℝ) • w₀ := by
          calc d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ = y := hyd'.symm
            _ = (1 - θ) • g₀ + θ • u₀ := hy_seg_eq.symm
            _ = (1 - θ) • g₀ + θ • u₀ + (0 : ℝ) • w₀ := by simp
        have hUniq := h_bary_uniq hnc₀
          (show d₀ + (1 - α) * d₁ + (α * d₁ + d₂) = 1 by nlinarith)
          (show (1 - θ) + θ + 0 = 1 by ring) hEqBary
        have hd₁0 : d₁ = 0 := by nlinarith [hUniq.2.2]
        have hd₂0 : d₂ = 0 := by nlinarith [hUniq.2.2]
        have hd₀1 : d₀ = 1 := by linarith
        have hy_g₀ : y = g₀ := by rw [hyd, hd₀1, hd₁0, hd₂0]; simp [τ_R]
        have hg₀_in_t : g₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          by_contra hng
          have hSub_u : ({g₀, u₀, w₀} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {u₀} := by
            intro x ⟨hx0, hxt⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
            rcases hx0 with rfl | rfl | rfl
            · exact False.elim (hng hxt)
            · rfl
            · exact False.elim (hnw hxt)
          have hg_in_u : g₀ ∈ convexHull ℝ ({u₀} : Set R3) :=
            convexHull_mono hSub_u (hy_g₀ ▸ hy_inter₀)
          rw [convexHull_singleton] at hg_in_u
          exact hgu (Set.mem_singleton_iff.mp hg_in_u)
        rw [hy_g₀]
        exact subset_convexHull ℝ _ ⟨by simp [τ_R], hg₀_in_t⟩
      · refine convexHull_mono ?_ hy_inter₀
        intro x ⟨hx0, hxt⟩
        refine ⟨?_, hxt⟩
        simp only [τ_R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
        rcases hx0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hnu hxt)
        · exact Or.inr (Or.inr rfl)

    have hConf₁ : ∀ t₁' ∈ K₁, ∀ t₂' ∈ K₁,
        annTriSet t₁' ∩ annTriSet t₂' =
          convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
            ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
      intro t₁' ht₁' t₂' ht₂'
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      have h1 : (t₁' ∈ A ∨ t₁' ∈ C) ∨ t₁' = τ_L ∨ t₁' = τ_R := by
        simp only [K₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht₁'
        tauto
      have h2 : (t₂' ∈ A ∨ t₂' ∈ C) ∨ t₂' = τ_L ∨ t₂' = τ_R := by
        simp only [K₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht₂'
        tauto
      rcases h1 with h1AC | rfl | rfl <;> rcases h2 with h2AC | rfl | rfl
      · have h1K : t₁' ∈ K := by rcases h1AC with h | h <;> simp [K, h]
        have h2K : t₂' ∈ K := by rcases h2AC with h | h <;> simp [K, h]
        rw [hConf t₁' h1K t₂' h2K]
      · rw [Set.inter_comm (annTriSet t₁'), Set.inter_comm ({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3)]
        exact hConf_L_AC t₁' h1AC
      · rw [Set.inter_comm (annTriSet t₁'), Set.inter_comm ({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3)]
        exact hConf_R_AC t₁' h1AC
      · exact hConf_L_AC t₂' h2AC
      · rw [Set.inter_self, Set.inter_self]; rfl
      · exact hConf_LR
      · exact hConf_R_AC t₂' h2AC
      · rw [Set.inter_comm (annTriSet τ_R), Set.inter_comm ({τ_R.1, τ_R.2.1, τ_R.2.2} : Set R3)]
        exact hConf_LR
      · rw [Set.inter_self, Set.inter_self]; rfl

    exact ⟨hNe₁, hCar₁, hVerts₁, hNodup₁, hDirNodup₁, hNonColl₁, hConf₁⟩

  
  let cycArrows : List R3 → List (R3 × R3) := fun us =>
    (List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  let linArrows : List R3 → List (R3 × R3) := fun us =>
    (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by omega), us[i.val + 1]'(by omega))
  let f_lk : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none

  have h_flk_1 : ∀ {v : R3} {t : AnnTri3}, v = t.1 → f_lk v t = some (t.2.1, t.2.2) := by
    intro v t h1
    dsimp only [f_lk]
    rw [@decide_eq_true _ (Classical.propDecidable _) h1]; rfl
  have h_flk_2 : ∀ {v : R3} {t : AnnTri3}, v ≠ t.1 → v = t.2.1 → f_lk v t = some (t.2.2, t.1) := by
    intro v t h1 h2
    dsimp only [f_lk]
    rw [@decide_eq_false _ (Classical.propDecidable _) h1,
        @decide_eq_true _ (Classical.propDecidable _) h2]; rfl
  have h_flk_3 : ∀ {v : R3} {t : AnnTri3},
      v ≠ t.1 → v ≠ t.2.1 → v = t.2.2 → f_lk v t = some (t.1, t.2.1) := by
    intro v t h1 h2 h3
    dsimp only [f_lk]
    rw [@decide_eq_false _ (Classical.propDecidable _) h1,
        @decide_eq_false _ (Classical.propDecidable _) h2,
        @decide_eq_true _ (Classical.propDecidable _) h3]; rfl
  have h_flk_none : ∀ {v : R3} {t : AnnTri3},
      v ≠ t.1 → v ≠ t.2.1 → v ≠ t.2.2 → f_lk v t = none := by
    intro v t h1 h2 h3
    dsimp only [f_lk]
    rw [@decide_eq_false _ (Classical.propDecidable _) h1,
        @decide_eq_false _ (Classical.propDecidable _) h2,
        @decide_eq_false _ (Classical.propDecidable _) h3]; rfl

  have h_flk_edges : ∀ {v : R3} {t : AnnTri3} {e : R3 × R3},
      f_lk v t = some e →
      (v, e.1) ∈ annDirEdges [t] ∧ e ∈ annDirEdges [t] ∧ (e.2, v) ∈ annDirEdges [t] := by
    intro v t e hf
    by_cases h1 : v = t.1
    · rw [h_flk_1 h1] at hf
      injection hf with hf'
      subst hf'; subst h1
      simp [annDirEdges]
    · by_cases h2 : v = t.2.1
      · rw [h_flk_2 h1 h2] at hf
        injection hf with hf'
        subst hf'; subst h2
        simp [annDirEdges]
      · by_cases h3 : v = t.2.2
        · rw [h_flk_3 h1 h2 h3] at hf
          injection hf with hf'
          subst hf'; subst h3
          simp [annDirEdges]
        · rw [h_flk_none h1 h2 h3] at hf
          cases hf

  have h_lk_edges : ∀ {K : List AnnTri3} {v : R3} {e : R3 × R3},
      e ∈ annLinkArrows K v →
      (v, e.1) ∈ annDirEdges K ∧ e ∈ annDirEdges K ∧ (e.2, v) ∈ annDirEdges K := by
    intro K v e he
    change e ∈ K.filterMap (f_lk v) at he
    rcases List.mem_filterMap.mp he with ⟨t, ht, hf⟩
    obtain ⟨h1, h2, h3⟩ := h_flk_edges hf
    simp only [annDirEdges, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 h3
    exact ⟨List.mem_flatMap.mpr ⟨t, ht, h1⟩,
           List.mem_flatMap.mpr ⟨t, ht, h2⟩,
           List.mem_flatMap.mpr ⟨t, ht, h3⟩⟩

  have h_dir_to_lk_in : ∀ {K : List AnnTri3} {x v : R3},
      (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
      (x, v) ∈ annDirEdges K →
      ∃ z : R3, (z, x) ∈ annLinkArrows K v := by
    intro K x v hNC hxv
    rcases (h_mem_dirEdges K (x, v)).mp hxv with ⟨t, ht, hcases⟩
    obtain ⟨h12, h23, h31⟩ := h_noncoll_dist (hNC t ht)
    change ∃ z : R3, (z, x) ∈ K.filterMap (f_lk v)
    rcases hcases with heq | heq | heq <;> injection heq with hx hv
    · subst hx; subst hv
      exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, h_flk_2 h12.symm rfl⟩⟩
    · subst hx; subst hv
      exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, h_flk_3 h31 h23.symm rfl⟩⟩
    · subst hx; subst hv
      exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, h_flk_1 rfl⟩⟩

  have h_nodup_lk : ∀ (K : List AnnTri3) (v : R3),
      (annDirEdges K).Nodup → (annLinkArrows K v).Nodup := by
    intro K v
    induction K with
    | nil => intro _; simp [annLinkArrows]
    | cons t ts ih =>
      intro hDN
      have hDN' : (annDirEdges [t] ++ annDirEdges ts).Nodup := by
        simpa [annDirEdges] using hDN
      obtain ⟨_, hDN_ts, hDisj⟩ := h_nodup_app.mp hDN'
      change ((t :: ts).filterMap (f_lk v)).Nodup
      rw [List.filterMap_cons]
      cases hf : f_lk v t with
      | none => exact ih hDN_ts
      | some e =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hDN_ts⟩
        intro he_ts
        exact hDisj e (h_flk_edges hf).2.1 (h_lk_edges he_ts).2.1

  have h_nodup_cyc : ∀ {us : List R3}, us.Nodup → (cycArrows us).Nodup := by
    intro us hus
    refine (List.nodup_finRange us.length).map ?_
    intro i₁ i₂ hEq
    exact Fin.ext (hus.getElem_inj_iff.mp (congrArg Prod.fst hEq))

  have h_nodup_lin : ∀ {us : List R3}, us.Nodup → (linArrows us).Nodup := by
    intro us hus
    refine (List.nodup_finRange (us.length - 1)).map ?_
    intro i₁ i₂ hEq
    exact Fin.ext (hus.getElem_inj_iff.mp (congrArg Prod.fst hEq))

  have h_fan_verts_sub : ∀ {K : List AnnTri3} {v : R3} {us : List R3},
      ((3 ≤ us.length ∧ (annLinkArrows K v).Perm (cycArrows us)) ∨
       (2 ≤ us.length ∧ (annLinkArrows K v).Perm (linArrows us))) →
      ∀ x ∈ us, x ∈ annSurfVerts K := by
    intro K v us hBr x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rcases hBr with ⟨_, hPerm⟩ | ⟨h2, hPerm⟩
    · have hmem : (us[i]'hi, us[(i + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) ∈
          cycArrows us :=
        List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
      exact (h_dirEdge_verts (h_lk_edges (hPerm.mem_iff.mpr hmem)).2.1).1
    · by_cases hi_lt : i < us.length - 1
      · have hmem : (us[i]'hi, us[i + 1]'(by omega)) ∈ linArrows us :=
          List.mem_map.mpr ⟨⟨i, hi_lt⟩, List.mem_finRange _, rfl⟩
        exact (h_dirEdge_verts (h_lk_edges (hPerm.mem_iff.mpr hmem)).2.1).1
      · have hi_eq : i = us.length - 1 := by omega
        have hj_lt : i - 1 < us.length - 1 := by omega
        have hmem : (us[i - 1]'(by omega), us[i]'hi) ∈ linArrows us := by
          refine List.mem_map.mpr ⟨⟨i - 1, hj_lt⟩, List.mem_finRange _, ?_⟩
          dsimp only
          have hidx : i - 1 + 1 = i := by omega
          simp only [hidx]
        exact (h_dirEdge_verts (h_lk_edges (hPerm.mem_iff.mpr hmem)).2.1).2

  have h_s4 : ∀ (A C : List AnnTri3) (τ₀ : AnnTri3) (q : R3),
      IsBdrySeparatedSurf (A ++ [τ₀] ++ C) →
      q ∉ annSurfVerts (A ++ [τ₀] ++ C) →
      τ₀.2.1 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      τ₀.2.2 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      (annDirEdges (A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C)).Nodup →
      (∀ v : R3, v ∈ annSurfVerts (A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C) ↔
        v = q ∨ v ∈ annSurfVerts (A ++ [τ₀] ++ C)) →
      ∀ v ∈ annSurfVerts (A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C),
        IsValidVertexFan (annLinkArrows (A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C) v) v := by
    intro A C τ₀ q hSepK hqNotV hu₀B hw₀B hDirNodup₁ hVerts₁
    let K := A ++ [τ₀] ++ C
    let g₀ := τ₀.1; let u₀ := τ₀.2.1; let w₀ := τ₀.2.2
    let τ_L : AnnTri3 := (g₀, u₀, q)
    let τ_R : AnnTri3 := (g₀, q, w₀)
    let K₁ := A ++ [τ_L, τ_R] ++ C
    obtain ⟨_, ⟨_, hDirNodup, hNonColl, _, hFan⟩, hSepCl⟩ := hSepK
    have hτ₀_mem : τ₀ ∈ K := by simp [K]
    obtain ⟨hgu, huw, hwg⟩ := h_noncoll_dist (hNonColl τ₀ hτ₀_mem)
    have hg₀V : g₀ ∈ annSurfVerts K := (h_mem_verts K g₀).mpr ⟨τ₀, hτ₀_mem, Or.inl rfl⟩
    have hu₀V : u₀ ∈ annSurfVerts K := (h_mem_verts K u₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inl rfl)⟩
    have hw₀V : w₀ ∈ annSurfVerts K := (h_mem_verts K w₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inr rfl)⟩
    have hqg : q ≠ g₀ := fun h => hqNotV (h ▸ hg₀V)
    have hqu : q ≠ u₀ := fun h => hqNotV (h ▸ hu₀V)
    have hqw : q ≠ w₀ := fun h => hqNotV (h ▸ hw₀V)
    have huw_bdry : (u₀, w₀) ∈ annBdryEdges K := ((hSepCl τ₀ hτ₀_mem).2.2).mpr ⟨hu₀B, hw₀B⟩
    have hwu_not_dir : (w₀, u₀) ∉ annDirEdges K := ((h_mem_bdryEdges K (u₀, w₀)).mp huw_bdry).2

    have h_lk_split : ∀ v : R3,
        annLinkArrows K v = annLinkArrows A v ++ [τ₀].filterMap (f_lk v) ++ annLinkArrows C v ∧
        annLinkArrows K₁ v =
          annLinkArrows A v ++ [τ_L, τ_R].filterMap (f_lk v) ++ annLinkArrows C v := by
      intro v
      exact ⟨by simp [K, annLinkArrows, f_lk, List.filterMap_append],
             by simp [K₁, annLinkArrows, f_lk, List.filterMap_append]⟩

    have h_replace_one : ∀ {lA lC : List (R3 × R3)} {e_old e_new : R3 × R3},
        (lA ++ [e_old] ++ lC).Nodup →
        ∀ e : R3 × R3, e ∈ lA ++ [e_new] ++ lC ↔
          e = e_new ∨ (e ∈ lA ++ [e_old] ++ lC ∧ e ≠ e_old) := by
      intro lA lC e_old e_new hN e
      have hN' : (lA ++ (e_old :: lC)).Nodup := by simpa [List.append_assoc] using hN
      obtain ⟨_, hConsN, hDisjA⟩ := h_nodup_app.mp hN'
      obtain ⟨he_not_C, _⟩ := List.nodup_cons.mp hConsN
      have he_not_A : e_old ∉ lA := fun hA => hDisjA e_old hA List.mem_cons_self
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((heA | rfl) | heC)
        · exact Or.inr ⟨Or.inl (Or.inl heA), fun h => he_not_A (h ▸ heA)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr heC, fun h => he_not_C (h ▸ heC)⟩
      · rintro (rfl | ⟨(heA | rfl) | heC, hne⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl heA)
        · exact False.elim (hne rfl)
        · exact Or.inr heC

    intro v hv₁
    by_cases hvq : v = q
    · 
      rw [hvq]
      have h_empty_of_not_verts : ∀ M : List AnnTri3,
          (∀ t ∈ M, t ∈ K) → M.filterMap (f_lk q) = [] := by
        intro M hSubM
        induction M with
        | nil => rfl
        | cons t ts ih =>
          have htK : t ∈ K := hSubM t List.mem_cons_self
          have h1 : q ≠ t.1 := fun h => hqNotV (h ▸ (h_mem_verts K t.1).mpr ⟨t, htK, Or.inl rfl⟩)
          have h2 : q ≠ t.2.1 := fun h =>
            hqNotV (h ▸ (h_mem_verts K t.2.1).mpr ⟨t, htK, Or.inr (Or.inl rfl)⟩)
          have h3 : q ≠ t.2.2 := fun h =>
            hqNotV (h ▸ (h_mem_verts K t.2.2).mpr ⟨t, htK, Or.inr (Or.inr rfl)⟩)
          rw [List.filterMap_cons, h_flk_none h1 h2 h3]
          exact ih fun t' ht' => hSubM t' (List.mem_cons_of_mem t ht')
      have hAq : annLinkArrows A q = [] := h_empty_of_not_verts A fun t ht => by simp [K, ht]
      have hCq : annLinkArrows C q = [] := h_empty_of_not_verts C fun t ht => by simp [K, ht]
      have h_lk_q : annLinkArrows K₁ q = [(g₀, u₀), (w₀, g₀)] := by
        rw [(h_lk_split q).2, hAq, hCq, List.nil_append, List.append_nil,
            List.filterMap_cons, h_flk_3 (t := τ_L) hqg hqu rfl,
            List.filterMap_cons, h_flk_2 (t := τ_R) hqg rfl, List.filterMap_nil]
      refine ⟨[w₀, g₀, u₀], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_cons.mpr ⟨List.mem_singleton.not.mpr hgu, List.nodup_singleton _⟩⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hwg, huw.symm⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hqw, hqg, hqu⟩
      · change (annLinkArrows K₁ q).Perm (linArrows [w₀, g₀, u₀])
        rw [h_lk_q]
        exact List.Perm.swap (w₀, g₀) (g₀, u₀) []

    · have hvK : v ∈ annSurfVerts K := by
        rcases (hVerts₁ v).mp hv₁ with rfl | hvK
        · exact False.elim (hvq rfl)
        · exact hvK
      by_cases hvg : v = g₀
      · 
        rw [hvg]
        have h_lk_g_K : annLinkArrows K g₀ =
            annLinkArrows A g₀ ++ [(u₀, w₀)] ++ annLinkArrows C g₀ := by
          rw [(h_lk_split g₀).1, List.filterMap_cons, h_flk_1 (t := τ₀) rfl, List.filterMap_nil]
        have h_lk_g_K₁ : annLinkArrows K₁ g₀ =
            annLinkArrows A g₀ ++ [(u₀, q), (q, w₀)] ++ annLinkArrows C g₀ := by
          rw [(h_lk_split g₀).2, List.filterMap_cons, h_flk_1 (t := τ_L) rfl,
              List.filterMap_cons, h_flk_1 (t := τ_R) rfl, List.filterMap_nil]
        have h_mem_lk₁ : ∀ e : R3 × R3, e ∈ annLinkArrows K₁ g₀ ↔
            e = (u₀, q) ∨ e = (q, w₀) ∨ (e ∈ annLinkArrows K g₀ ∧ e ≠ (u₀, w₀)) := by
          intro e
          have hNK : (annLinkArrows A g₀ ++ ((u₀, w₀) :: annLinkArrows C g₀)).Nodup := by
            have hN0 := h_nodup_lk K g₀ hDirNodup
            rw [h_lk_g_K] at hN0
            simpa [List.append_assoc] using hN0
          obtain ⟨_, hConsN, hDisjA⟩ := h_nodup_app.mp hNK
          obtain ⟨huw_not_C, _⟩ := List.nodup_cons.mp hConsN
          have huw_not_A : (u₀, w₀) ∉ annLinkArrows A g₀ :=
            fun hA => hDisjA _ hA List.mem_cons_self
          rw [h_lk_g_K₁, h_lk_g_K]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((heA | rfl | rfl) | heC)
            · exact Or.inr (Or.inr ⟨Or.inl (Or.inl heA), fun h => huw_not_A (h ▸ heA)⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨Or.inr heC, fun h => huw_not_C (h ▸ heC)⟩)
          · rintro (rfl | rfl | ⟨(heA | rfl) | heC, hne⟩)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inl (Or.inl heA)
            · exact False.elim (hne rfl)
            · exact Or.inr heC
        obtain ⟨us, hus_nodup, hg₀_not_us, hBranch⟩ := hFan g₀ hg₀V
        have hq_not_us : q ∉ us := fun hq_us =>
          hqNotV (h_fan_verts_sub hBranch q hq_us)
        rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
        · let n : ℕ := us.length
          have hn3 : 3 ≤ n := h3
          have huw_in_cyc : (u₀, w₀) ∈ cycArrows us :=
            hPerm_cyc.mem_iff.mp (by rw [h_lk_g_K]; simp)
          rcases List.mem_map.mp huw_in_cyc with ⟨k, _, hk_eq⟩
          have hk_lt : k.val < n := k.isLt
          have hk_u : us[k.val]'hk_lt = u₀ := congrArg Prod.fst hk_eq
          have hk_w : us[(k.val + 1) % n]'(Nat.mod_lt _ (by omega)) = w₀ :=
            congrArg Prod.snd hk_eq
          let us' : List R3 := us.take (k.val + 1) ++ [q] ++ us.drop (k.val + 1)
          have hPerm_us' : us'.Perm (q :: us) := by
            have h1 : (us.take (k.val + 1) ++ (q :: us.drop (k.val + 1))).Perm
                (q :: (us.take (k.val + 1) ++ us.drop (k.val + 1))) := List.perm_middle
            rw [List.take_append_drop] at h1
            simpa [us', List.append_assoc] using h1
          have hus'_nodup : us'.Nodup :=
            hPerm_us'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hq_not_us, hus_nodup⟩)
          have hg₀_not_us' : g₀ ∉ us' := fun hm => by
            rcases List.mem_cons.mp (hPerm_us'.mem_iff.mp hm) with hgq | hgus
            · exact hqg hgq.symm
            · exact hg₀_not_us hgus
          have hlen_take : (us.take (k.val + 1)).length = k.val + 1 := by
            simp [List.length_take]
          have hlen_tq : (us.take (k.val + 1) ++ [q]).length = k.val + 2 := by
            simp [hlen_take]
          have hlen_us' : us'.length = n + 1 := by
            simp only [us', List.length_append, hlen_tq, List.length_drop]
            omega
          have hus'_lo : ∀ (m : ℕ) (hm : m ≤ k.val),
              us'[m]'(by omega) = us[m]'(by omega) := by
            intro m hm
            dsimp only [us']
            rw [List.getElem_append_left (by omega : m < (us.take (k.val + 1) ++ [q]).length),
                List.getElem_append_left (by omega : m < (us.take (k.val + 1)).length),
                List.getElem_take]
          have hus'_mid : us'[k.val + 1]'(by omega) = q := by
            dsimp only [us']
            rw [List.getElem_append_left
                  (by omega : k.val + 1 < (us.take (k.val + 1) ++ [q]).length),
                List.getElem_append_right
                  (by omega : (us.take (k.val + 1)).length ≤ k.val + 1)]
            simp [hlen_take]
          have hus'_hi : ∀ (m : ℕ) (hm1 : k.val + 2 ≤ m) (hm2 : m < n + 1),
              us'[m]'(by omega) = us[m - 1]'(by omega) := by
            intro m hm1 hm2
            dsimp only [us']
            rw [List.getElem_append_right
                  (by omega : (us.take (k.val + 1) ++ [q]).length ≤ m),
                List.getElem_drop]
            congr 1; omega
          refine ⟨us', hus'_nodup, hg₀_not_us', Or.inl ⟨by omega, ?_⟩⟩
          rw [List.perm_ext_iff_of_nodup (h_nodup_lk K₁ g₀ hDirNodup₁) (h_nodup_cyc hus'_nodup)]
          intro e
          rw [h_mem_lk₁ e, hPerm_cyc.mem_iff]
          constructor
          · rintro (rfl | rfl | ⟨he_cyc, hne_uw⟩)
            · refine List.mem_map.mpr ⟨⟨k.val, by omega⟩, List.mem_finRange _, ?_⟩
              have hmod : (k.val + 1) % us'.length = k.val + 1 :=
                Nat.mod_eq_of_lt (by omega)
              simp only [Prod.mk.injEq]
              exact ⟨by rw [hus'_lo k.val le_rfl, hk_u],
                     by simp only [hmod]; exact hus'_mid⟩
            · refine List.mem_map.mpr ⟨⟨k.val + 1, by omega⟩, List.mem_finRange _, ?_⟩
              simp only [Prod.mk.injEq]
              refine ⟨hus'_mid, ?_⟩
              by_cases hk1 : k.val + 1 < n
              · have hmod' : (k.val + 1 + 1) % us'.length = k.val + 2 :=
                  Nat.mod_eq_of_lt (by omega)
                have hmod0 : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hk1
                simp only [hmod']
                rw [hus'_hi (k.val + 2) le_rfl (by omega)]
                simpa [hmod0] using hk_w
              · have hkeq : k.val + 1 = n := by omega
                have hmod' : (k.val + 1 + 1) % us'.length = 0 := by
                  have h1 : k.val + 1 + 1 = us'.length := by omega
                  rw [h1, Nat.mod_self]
                have hmod0 : (k.val + 1) % n = 0 := by rw [hkeq, Nat.mod_self]
                simp only [hmod']
                rw [hus'_lo 0 (by omega)]
                simpa [hmod0] using hk_w
            · rcases List.mem_map.mp he_cyc with ⟨r, _, rfl⟩
              have hr_lt : r.val < n := r.isLt
              have hr_ne_k : r.val ≠ k.val := by
                intro hrek
                apply hne_uw
                have hfin : r = k := Fin.ext hrek
                subst hfin
                exact hk_eq
              rcases lt_or_gt_of_ne hr_ne_k with hrk | hkr
              · refine List.mem_map.mpr ⟨⟨r.val, by omega⟩, List.mem_finRange _, ?_⟩
                have hmod' : (r.val + 1) % us'.length = r.val + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                have hmod0 : (r.val + 1) % us.length = r.val + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                dsimp only
                refine Prod.ext (hus'_lo r.val (by omega)) ?_
                simp only [hmod', hmod0]
                exact hus'_lo (r.val + 1) (by omega)
              · refine List.mem_map.mpr ⟨⟨r.val + 1, by omega⟩, List.mem_finRange _, ?_⟩
                dsimp only
                refine Prod.ext (hus'_hi (r.val + 1) (by omega) (by omega)) ?_
                by_cases hr1 : r.val + 1 < n
                · have hmod' : (r.val + 1 + 1) % us'.length = r.val + 2 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hmod0 : (r.val + 1) % us.length = r.val + 1 := Nat.mod_eq_of_lt hr1
                  simp only [hmod', hmod0]
                  exact hus'_hi (r.val + 2) (by omega) (by omega)
                · have hreq : r.val + 1 = us.length := by omega
                  have hmod' : (r.val + 1 + 1) % us'.length = 0 := by
                    have h1 : r.val + 1 + 1 = us'.length := by omega
                    rw [h1, Nat.mod_self]
                  have hmod0 : (r.val + 1) % us.length = 0 := by rw [hreq, Nat.mod_self]
                  simp only [hmod', hmod0]
                  exact hus'_lo 0 (by omega)
          · intro he_cyc'
            rcases List.mem_map.mp he_cyc' with ⟨m, _, rfl⟩
            have hm_lt : m.val < n + 1 := by have := m.isLt; omega
            by_cases hmk : m.val < k.val
            · right; right
              have hmod' : (m.val + 1) % us'.length = m.val + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hmod0 : (m.val + 1) % n = m.val + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hPair :
                  (us'[m.val]'m.isLt,
                   us'[(m.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
                  (us[m.val]'(by omega), us[(m.val + 1) % n]'(Nat.mod_lt _ (by omega))) := by
                simp only [Prod.mk.injEq, hmod', hmod0]
                exact ⟨hus'_lo m.val (by omega), hus'_lo (m.val + 1) (by omega)⟩
              rw [hPair]
              refine ⟨List.mem_map.mpr ⟨⟨m.val, by omega⟩, List.mem_finRange _, rfl⟩, ?_⟩
              intro hEq
              have h1 : us[m.val]'(by omega) = us[k.val]'hk_lt :=
                (congrArg Prod.fst hEq).trans hk_u.symm
              exact (ne_of_lt hmk) (hus_nodup.getElem_inj_iff.mp h1)
            · by_cases hmeqk : m.val = k.val
              · left
                have hmod' : (m.val + 1) % us'.length = k.val + 1 := by
                  rw [hmeqk]; exact Nat.mod_eq_of_lt (by omega)
                simp only [Prod.mk.injEq, hmod']
                exact ⟨by simp only [hmeqk]; rw [hus'_lo k.val le_rfl, hk_u], hus'_mid⟩
              · by_cases hmeqk1 : m.val = k.val + 1
                · right; left
                  simp only [Prod.mk.injEq]
                  refine ⟨by simp only [hmeqk1]; exact hus'_mid, ?_⟩
                  by_cases hk1 : k.val + 1 < n
                  · have hmod' : (m.val + 1) % us'.length = k.val + 2 := by
                      rw [hmeqk1]; exact Nat.mod_eq_of_lt (by omega)
                    have hmod0 : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hk1
                    simp only [hmod']
                    rw [hus'_hi (k.val + 2) le_rfl (by omega)]
                    simpa [hmod0] using hk_w
                  · have hkeq : k.val + 1 = n := by omega
                    have hmod' : (m.val + 1) % us'.length = 0 := by
                      have h1 : m.val + 1 = us'.length := by omega
                      rw [h1, Nat.mod_self]
                    have hmod0 : (k.val + 1) % n = 0 := by rw [hkeq, Nat.mod_self]
                    simp only [hmod']
                    rw [hus'_lo 0 (by omega)]
                    simpa [hmod0] using hk_w
                · right; right
                  have hm_ge : k.val + 2 ≤ m.val := by omega
                  let r_val : ℕ := m.val - 1
                  have hr_lt : r_val < n := by omega
                  have hr_gt_k : k.val < r_val := by omega
                  have hPair :
                      (us'[m.val]'m.isLt,
                       us'[(m.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
                      (us[r_val]'hr_lt, us[(r_val + 1) % n]'(Nat.mod_lt _ (by omega))) := by
                    simp only [Prod.mk.injEq]
                    refine ⟨hus'_hi m.val hm_ge hm_lt, ?_⟩
                    by_cases hm_lt_n : m.val < n
                    · have hmod' : (m.val + 1) % us'.length = m.val + 1 :=
                        Nat.mod_eq_of_lt (by omega)
                      have hmod0 : (r_val + 1) % n = m.val := by
                        have h1 : r_val + 1 = m.val := by omega
                        rw [h1]; exact Nat.mod_eq_of_lt hm_lt_n
                      simp only [hmod', hmod0]
                      exact hus'_hi (m.val + 1) (by omega) (by omega)
                    · have hmeq : m.val = n := by omega
                      have hmod' : (m.val + 1) % us'.length = 0 := by
                        have h1 : m.val + 1 = us'.length := by omega
                        rw [h1, Nat.mod_self]
                      have hmod0 : (r_val + 1) % n = 0 := by
                        have h1 : r_val + 1 = n := by omega
                        rw [h1, Nat.mod_self]
                      simp only [hmod', hmod0]
                      exact hus'_lo 0 (by omega)
                  rw [hPair]
                  refine ⟨List.mem_map.mpr ⟨⟨r_val, hr_lt⟩, List.mem_finRange _, rfl⟩, ?_⟩
                  intro hEq
                  have h1 : us[r_val]'hr_lt = us[k.val]'hk_lt :=
                    (congrArg Prod.fst hEq).trans hk_u.symm
                  exact (ne_of_gt hr_gt_k) (hus_nodup.getElem_inj_iff.mp h1)
        · 
          exfalso
          let x₀ : R3 := us[0]'(by omega)
          have hx₀_lin : (x₀, us[1]'(by omega)) ∈ linArrows us :=
            List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          have hg₀x₀_dir : (g₀, x₀) ∈ annDirEdges K :=
            (h_lk_edges (hPerm_lin.mem_iff.mpr hx₀_lin)).1
          have hx₀g₀_not_dir : (x₀, g₀) ∉ annDirEdges K := by
            intro hxg
            obtain ⟨z, hz_lk⟩ := h_dir_to_lk_in hNonColl hxg
            have hz_lin : (z, x₀) ∈ linArrows us := hPerm_lin.mem_iff.mp hz_lk
            rcases List.mem_map.mp hz_lin with ⟨j, _, hj_eq⟩
            have hj2 : us[j.val + 1]'(by omega) = us[0]'(by omega) := congrArg Prod.snd hj_eq
            have hj0 : j.val + 1 = 0 := hus_nodup.getElem_inj_iff.mp hj2
            omega
          have hg₀x₀_bdry : (g₀, x₀) ∈ annBdryEdges K :=
            (h_mem_bdryEdges K (g₀, x₀)).mpr ⟨hg₀x₀_dir, hx₀g₀_not_dir⟩
          exact (hSepCl τ₀ hτ₀_mem).1 ⟨(g₀, x₀), hg₀x₀_bdry, left_mem_segment ℝ g₀ x₀⟩

      · by_cases hvu : v = u₀
        · 
          rw [hvu]
          have h_lk_u_K : annLinkArrows K u₀ =
              annLinkArrows A u₀ ++ [(w₀, g₀)] ++ annLinkArrows C u₀ := by
            rw [(h_lk_split u₀).1, List.filterMap_cons,
                h_flk_2 (t := τ₀) hgu.symm rfl, List.filterMap_nil]
          have h_lk_u_K₁ : annLinkArrows K₁ u₀ =
              annLinkArrows A u₀ ++ [(q, g₀)] ++ annLinkArrows C u₀ := by
            rw [(h_lk_split u₀).2, List.filterMap_cons, h_flk_2 (t := τ_L) hgu.symm rfl,
                List.filterMap_cons, h_flk_none (t := τ_R) hgu.symm hqu.symm huw,
                List.filterMap_nil]
          have hNu_K : (annLinkArrows A u₀ ++ [(w₀, g₀)] ++ annLinkArrows C u₀).Nodup := by
            rw [← h_lk_u_K]; exact h_nodup_lk K u₀ hDirNodup
          have h_mem_lk₁ : ∀ e : R3 × R3, e ∈ annLinkArrows K₁ u₀ ↔
              e = (q, g₀) ∨ (e ∈ annLinkArrows K u₀ ∧ e ≠ (w₀, g₀)) := by
            intro e
            rw [h_lk_u_K₁, h_lk_u_K]
            exact h_replace_one hNu_K e
          have h_no_in_w₀ : ∀ e ∈ annLinkArrows K u₀, e.2 ≠ w₀ := by
            intro e he he2
            exact hwu_not_dir (he2 ▸ (h_lk_edges he).2.2)
          obtain ⟨us, hus_nodup, hu₀_not_us, hBranch⟩ := hFan u₀ hu₀V
          have hq_not_us : q ∉ us := fun hq_us =>
            hqNotV (h_fan_verts_sub hBranch q hq_us)
          rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
          · 
            exfalso
            have hwg_cyc : (w₀, g₀) ∈ cycArrows us :=
              hPerm_cyc.mem_iff.mp (by rw [h_lk_u_K]; simp)
            rcases List.mem_map.mp hwg_cyc with ⟨i, _, hi_eq⟩
            have hi_w : us[i.val]'i.isLt = w₀ := congrArg Prod.fst hi_eq
            let n := us.length
            let j_val : ℕ := if i.val = 0 then n - 1 else i.val - 1
            have hj_lt : j_val < n := by dsimp [j_val]; split_ifs <;> omega
            have hj_mod : (j_val + 1) % us.length = i.val := by
              dsimp [j_val, n]
              split_ifs with hi0
              · rw [hi0, show us.length - 1 + 1 = us.length by omega, Nat.mod_self]
              · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
            have hj_mem : (us[j_val]'hj_lt, w₀) ∈ cycArrows us := by
              refine List.mem_map.mpr ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, ?_⟩
              dsimp only
              simp only [hj_mod]
              exact Prod.ext rfl hi_w
            exact h_no_in_w₀ _ (hPerm_cyc.mem_iff.mpr hj_mem) rfl
          · 
            have hwg_lin : (w₀, g₀) ∈ linArrows us :=
              hPerm_lin.mem_iff.mp (by rw [h_lk_u_K]; simp)
            rcases List.mem_map.mp hwg_lin with ⟨i, _, hi_eq⟩
            have hi_w : us[i.val]'(by omega) = w₀ := congrArg Prod.fst hi_eq
            have hi_g : us[i.val + 1]'(by omega) = g₀ := congrArg Prod.snd hi_eq
            have hi0 : i.val = 0 := by
              by_contra hne0
              have hj_lt : i.val - 1 < us.length - 1 := by omega
              have hj_mem : (us[i.val - 1]'(by omega), w₀) ∈ linArrows us := by
                refine List.mem_map.mpr ⟨⟨i.val - 1, hj_lt⟩, List.mem_finRange _, ?_⟩
                dsimp only
                have hidx : i.val - 1 + 1 = i.val := by omega
                simp only [hidx]
                exact Prod.ext rfl hi_w
              exact h_no_in_w₀ _ (hPerm_lin.mem_iff.mpr hj_mem) rfl
            rcases us with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp at h2
            · simp at h2
            · simp only [hi0] at hi_w hi_g
              change a = w₀ at hi_w
              change b = g₀ at hi_g
              subst hi_w; subst hi_g
              obtain ⟨hw₀_not_tail, htail_nodup⟩ := List.nodup_cons.mp hus_nodup
              let us' : List R3 := q :: g₀ :: rest
              have hus'_nodup : us'.Nodup :=
                List.nodup_cons.mpr ⟨fun hm => hq_not_us (List.mem_cons_of_mem w₀ hm), htail_nodup⟩
              have hu₀_not_us' : u₀ ∉ us' := by
                intro hm
                rcases List.mem_cons.mp hm with h1 | hm'
                · exact hqu h1.symm
                · exact hu₀_not_us (List.mem_cons_of_mem w₀ hm')
              refine ⟨us', hus'_nodup, hu₀_not_us', Or.inr ⟨by simp [us'], ?_⟩⟩
              rw [List.perm_ext_iff_of_nodup (h_nodup_lk K₁ u₀ hDirNodup₁) (h_nodup_lin hus'_nodup)]
              intro e
              rw [h_mem_lk₁ e, hPerm_lin.mem_iff]
              constructor
              · rintro (rfl | ⟨he_lin, hne_wg⟩)
                · exact List.mem_map.mpr ⟨⟨0, by simp [us']⟩, List.mem_finRange _, rfl⟩
                · rcases List.mem_map.mp he_lin with ⟨j, _, rfl⟩
                  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
                  · exfalso
                    apply hne_wg
                    have hfin : j = ⟨0, by simp⟩ := Fin.ext hj0
                    subst hfin; rfl
                  · refine List.mem_map.mpr ⟨⟨j.val, j.isLt⟩, List.mem_finRange _, ?_⟩
                    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj_pos)
                    simp only [hk, us', List.getElem_cons_succ]
              · intro he_lin'
                rcases List.mem_map.mp he_lin' with ⟨j, _, rfl⟩
                rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
                · left
                  have hfin : j = ⟨0, by simp [us']⟩ := Fin.ext hj0
                  subst hfin; rfl
                · right
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj_pos)
                  have hjlt : j.val < rest.length + 1 := by
                    simpa [us'] using j.isLt
                  have hk_tail : k < (g₀ :: rest).length := by
                    simp only [List.length_cons]; omega
                  have hk_lt : k + 1 < (w₀ :: g₀ :: rest).length - 1 := by
                    simp only [List.length_cons]; omega
                  have hEqElem :
                      (us'[j.val]'(by simp only [us', List.length_cons]; omega),
                       us'[j.val + 1]'(by simp only [us', List.length_cons]; omega)) =
                      ((w₀ :: g₀ :: rest)[k + 1]'(by simp only [List.length_cons]; omega),
                       ((w₀ :: g₀ :: rest)[k + 2]'(by simp only [List.length_cons]; omega))) := by
                    simp only [hk, us', List.getElem_cons_succ]
                  rw [hEqElem]
                  refine ⟨List.mem_map.mpr ⟨⟨k + 1, hk_lt⟩, List.mem_finRange _, rfl⟩, ?_⟩
                  intro hEq
                  have hw_eq : (g₀ :: rest)[k]'hk_tail = w₀ := congrArg Prod.fst hEq
                  exact hw₀_not_tail (hw_eq ▸ List.getElem_mem _)

        · by_cases hvw : v = w₀
          · 
            rw [hvw]
            have h_lk_w_K : annLinkArrows K w₀ =
                annLinkArrows A w₀ ++ [(g₀, u₀)] ++ annLinkArrows C w₀ := by
              rw [(h_lk_split w₀).1, List.filterMap_cons,
                  h_flk_3 (t := τ₀) hwg huw.symm rfl, List.filterMap_nil]
            have h_lk_w_K₁ : annLinkArrows K₁ w₀ =
                annLinkArrows A w₀ ++ [(g₀, q)] ++ annLinkArrows C w₀ := by
              rw [(h_lk_split w₀).2, List.filterMap_cons,
                  h_flk_none (t := τ_L) hwg huw.symm hqw.symm,
                  List.filterMap_cons, h_flk_3 (t := τ_R) hwg hqw.symm rfl,
                  List.filterMap_nil]
            have hNw_K : (annLinkArrows A w₀ ++ [(g₀, u₀)] ++ annLinkArrows C w₀).Nodup := by
              rw [← h_lk_w_K]; exact h_nodup_lk K w₀ hDirNodup
            have h_mem_lk₁ : ∀ e : R3 × R3, e ∈ annLinkArrows K₁ w₀ ↔
                e = (g₀, q) ∨ (e ∈ annLinkArrows K w₀ ∧ e ≠ (g₀, u₀)) := by
              intro e
              rw [h_lk_w_K₁, h_lk_w_K]
              exact h_replace_one hNw_K e
            have h_no_out_u₀ : ∀ e ∈ annLinkArrows K w₀, e.1 ≠ u₀ := by
              intro e he he1
              exact hwu_not_dir (he1 ▸ (h_lk_edges he).1)
            obtain ⟨us, hus_nodup, hw₀_not_us, hBranch⟩ := hFan w₀ hw₀V
            have hq_not_us : q ∉ us := fun hq_us =>
              hqNotV (h_fan_verts_sub hBranch q hq_us)
            rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
            · 
              exfalso
              have hgu_cyc : (g₀, u₀) ∈ cycArrows us :=
                hPerm_cyc.mem_iff.mp (by rw [h_lk_w_K]; simp)
              rcases List.mem_map.mp hgu_cyc with ⟨i, _, hi_eq⟩
              let n := us.length
              let j_val : ℕ := (i.val + 1) % n
              have hj_lt : j_val < n := Nat.mod_lt _ (by omega)
              have hj_u : us[j_val]'hj_lt = u₀ := congrArg Prod.snd hi_eq
              have hj_mem : (u₀, us[(j_val + 1) % n]'(Nat.mod_lt _ (by omega))) ∈ cycArrows us := by
                refine List.mem_map.mpr ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, ?_⟩
                dsimp only
                exact Prod.ext hj_u rfl
              exact h_no_out_u₀ _ (hPerm_cyc.mem_iff.mpr hj_mem) rfl
            · 
              let n := us.length
              have hn2 : 2 ≤ n := h2
              have hgu_lin : (g₀, u₀) ∈ linArrows us :=
                hPerm_lin.mem_iff.mp (by rw [h_lk_w_K]; simp)
              rcases List.mem_map.mp hgu_lin with ⟨i, _, hi_eq⟩
              have hi_g : us[i.val]'(by omega) = g₀ := congrArg Prod.fst hi_eq
              have hi_u : us[i.val + 1]'(by omega) = u₀ := congrArg Prod.snd hi_eq
              have hi_last : i.val = n - 2 := by
                by_contra hne_last
                have hj_lt : i.val + 1 < n - 1 := by have := i.isLt; omega
                have hj_mem : (u₀, us[i.val + 2]'(by omega)) ∈ linArrows us := by
                  refine List.mem_map.mpr ⟨⟨i.val + 1, hj_lt⟩, List.mem_finRange _, ?_⟩
                  dsimp only
                  exact Prod.ext hi_u rfl
                exact h_no_out_u₀ _ (hPerm_lin.mem_iff.mpr hj_mem) rfl
              let us' : List R3 := us.take (n - 1) ++ [q]
              have hlen_take : (us.take (n - 1)).length = n - 1 := by
                simp [List.length_take]; omega
              have hlen_us' : us'.length = n := by
                simp [us', hlen_take]; omega
              have htake_nodup : (us.take (n - 1)).Nodup := by
                have htd : (us.take (n - 1) ++ us.drop (n - 1)).Nodup := by
                  rwa [List.take_append_drop]
                exact (h_nodup_app.mp htd).1
              have hus'_nodup : us'.Nodup := by
                refine h_nodup_app.mpr ⟨htake_nodup, List.nodup_singleton _, ?_⟩
                intro x hx hxq
                rw [List.mem_singleton] at hxq
                exact hq_not_us (hxq ▸ List.mem_of_mem_take hx)
              have hw₀_not_us' : w₀ ∉ us' := by
                intro hm
                rcases List.mem_append.mp hm with hmt | hmq
                · exact hw₀_not_us (List.mem_of_mem_take hmt)
                · exact hqw (List.mem_singleton.mp hmq).symm
              have hus'_lo : ∀ (m : ℕ) (hm : m < n - 1),
                  us'[m]'(by omega) = us[m]'(by omega) := by
                intro m hm
                dsimp only [us']
                rw [List.getElem_append_left (by omega : m < (us.take (n - 1)).length),
                    List.getElem_take]
              have hus'_last : us'[n - 1]'(by omega) = q := by
                dsimp only [us']
                rw [List.getElem_append_right (by omega : (us.take (n - 1)).length ≤ n - 1)]
                simp [hlen_take]
              refine ⟨us', hus'_nodup, hw₀_not_us', Or.inr ⟨by omega, ?_⟩⟩
              rw [List.perm_ext_iff_of_nodup (h_nodup_lk K₁ w₀ hDirNodup₁) (h_nodup_lin hus'_nodup)]
              intro e
              rw [h_mem_lk₁ e, hPerm_lin.mem_iff]
              constructor
              · rintro (rfl | ⟨he_lin, hne_gu⟩)
                · refine List.mem_map.mpr ⟨⟨n - 2, by omega⟩, List.mem_finRange _, ?_⟩
                  simp only [Prod.mk.injEq]
                  refine ⟨by rw [hus'_lo (n - 2) (by omega)]; simpa [hi_last] using hi_g, ?_⟩
                  have h1 : n - 2 + 1 = n - 1 := by omega
                  simp only [h1]
                  exact hus'_last
                · rcases List.mem_map.mp he_lin with ⟨j, _, rfl⟩
                  have hj_lt : j.val < n - 1 := j.isLt
                  have hj_ne : j.val ≠ n - 2 := by
                    intro hjeq
                    apply hne_gu
                    have hfin : j = i := Fin.ext (hjeq.trans hi_last.symm)
                    subst hfin
                    exact hi_eq
                  have hj_lt2 : j.val < n - 2 := by omega
                  refine List.mem_map.mpr ⟨⟨j.val, by omega⟩, List.mem_finRange _, ?_⟩
                  simp only [Prod.mk.injEq]
                  exact ⟨hus'_lo j.val (by omega), hus'_lo (j.val + 1) (by omega)⟩
              · intro he_lin'
                rcases List.mem_map.mp he_lin' with ⟨j, _, rfl⟩
                have hj_lt : j.val < n - 1 := by have := j.isLt; omega
                by_cases hjeq : j.val = n - 2
                · left
                  simp only [Prod.mk.injEq]
                  refine ⟨by simp only [hjeq]; rw [hus'_lo (n - 2) (by omega)]
                             simpa [hi_last] using hi_g, ?_⟩
                  have h1 : j.val + 1 = n - 1 := by omega
                  simp only [h1]
                  exact hus'_last
                · right
                  have hj_lt2 : j.val < n - 2 := by omega
                  have hPair :
                      (us'[j.val]'(by omega), us'[j.val + 1]'(by omega)) =
                      (us[j.val]'(by omega), us[j.val + 1]'(by omega)) := by
                    simp only [Prod.mk.injEq]
                    exact ⟨hus'_lo j.val (by omega), hus'_lo (j.val + 1) (by omega)⟩
                  rw [hPair]
                  refine ⟨List.mem_map.mpr ⟨⟨j.val, hj_lt⟩, List.mem_finRange _, rfl⟩, ?_⟩
                  intro hEq
                  have h1 : us[j.val]'(by omega) = us[i.val]'(by omega) :=
                    (congrArg Prod.fst hEq).trans hi_g.symm
                  exact hjeq ((hus_nodup.getElem_inj_iff.mp h1).trans hi_last)

          · 
            have h_eq_lk : annLinkArrows K₁ v = annLinkArrows K v := by
              rw [(h_lk_split v).2, (h_lk_split v).1,
                  List.filterMap_cons, h_flk_none (t := τ_L) hvg hvu hvq,
                  List.filterMap_cons, h_flk_none (t := τ_R) hvg hvq hvw,
                  List.filterMap_cons, h_flk_none (t := τ₀) hvg hvu hvw,
                  List.filterMap_nil]
            rw [h_eq_lk]
            exact hFan v hvK

  
  have h_s5 : ∀ (A C : List AnnTri3) (τ₀ : AnnTri3) (q : R3),
      IsBdrySeparatedSurf (A ++ [τ₀] ++ C) →
      q ∉ annSurfVerts (A ++ [τ₀] ++ C) →
      τ₀.2.1 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      τ₀.2.2 ∈ annBdryCarrier (A ++ [τ₀] ++ C) →
      q ∈ openSegment ℝ τ₀.2.1 τ₀.2.2 →
      (let K := A ++ [τ₀] ++ C
       let K₁ := A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C
       (∀ e : R3 × R3, e ∈ annBdryEdges K₁ ↔
         e = (τ₀.2.1, q) ∨ e = (q, τ₀.2.2) ∨ (e ∈ annBdryEdges K ∧ e ≠ (τ₀.2.1, τ₀.2.2))) ∧
       annBdryCarrier K₁ = annBdryCarrier K ∧
       (∀ τ' ∈ K₁,
         τ'.1 ∉ annBdryCarrier K₁ ∧
         annTriSet τ' ∩ annBdryCarrier K₁ =
           convexHull ℝ (({τ'.2.1, τ'.2.2} : Set R3) ∩ annBdryCarrier K₁) ∧
         ((τ'.2.1, τ'.2.2) ∈ annBdryEdges K₁ ↔
           τ'.2.1 ∈ annBdryCarrier K₁ ∧ τ'.2.2 ∈ annBdryCarrier K₁))) := by
    intro A C τ₀ q hSepK hqNotV hu₀B hw₀B hq_open
    let K := A ++ [τ₀] ++ C
    let g₀ := τ₀.1; let u₀ := τ₀.2.1; let w₀ := τ₀.2.2
    let τ_L : AnnTri3 := (g₀, u₀, q)
    let τ_R : AnnTri3 := (g₀, q, w₀)
    let K₁ := A ++ [τ_L, τ_R] ++ C
    obtain ⟨_, ⟨_, hDirNodup, hNonColl, _, _⟩, hSepCl⟩ := hSepK
    have hτ₀_mem : τ₀ ∈ K := by simp [K]
    have hnc₀ : ¬ Collinear ℝ ({g₀, u₀, w₀} : Set R3) := hNonColl τ₀ hτ₀_mem
    obtain ⟨hgu, huw, hwg⟩ := h_noncoll_dist hnc₀
    have hqg : q ≠ g₀ := fun h => hqNotV (h ▸ (h_mem_verts K g₀).mpr ⟨τ₀, hτ₀_mem, Or.inl rfl⟩)
    have hqu : q ≠ u₀ := fun h => hqNotV (h ▸ (h_mem_verts K u₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inl rfl)⟩)
    have hqw : q ≠ w₀ := fun h => hqNotV (h ▸ (h_mem_verts K w₀).mpr ⟨τ₀, hτ₀_mem, Or.inr (Or.inr rfl)⟩)
    have hq_open' : q ∈ openSegment ℝ u₀ w₀ := hq_open
    rw [openSegment_eq_image] at hq_open'
    rcases hq_open' with ⟨α, ⟨hα0, hα1⟩, hq_eq_symm⟩
    have hq_eq : q = (1 - α) • u₀ + α • w₀ := hq_eq_symm.symm
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have h1α_pos : 0 < 1 - α := by linarith
    have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
    have huw_bdry : (u₀, w₀) ∈ annBdryEdges K := ((hSepCl τ₀ hτ₀_mem).2.2).mpr ⟨hu₀B, hw₀B⟩
    have hwu_not_dir : (w₀, u₀) ∉ annDirEdges K := ((h_mem_bdryEdges K (u₀, w₀)).mp huw_bdry).2

    have hDK_eq : annDirEdges K =
        annDirEdges A ++ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] ++ annDirEdges C) := by
      simp [K, annDirEdges, List.flatMap_append, List.append_assoc, g₀, u₀, w₀]
    have hDK₁_eq : annDirEdges K₁ =
        annDirEdges A ++ ([(g₀, u₀), (u₀, q), (q, g₀), (g₀, q), (q, w₀), (w₀, g₀)] ++
          annDirEdges C) := by
      simp [K₁, τ_L, τ_R, annDirEdges, List.flatMap_append, List.append_assoc]
    have huw_not_AC : (u₀, w₀) ∉ annDirEdges A ∧ (u₀, w₀) ∉ annDirEdges C := by
      have hDN : (annDirEdges K).Nodup := hDirNodup
      rw [hDK_eq] at hDN
      obtain ⟨_, hRestN, hDisj_DA⟩ := h_nodup_app.mp hDN
      obtain ⟨_, _, hDisj_MidC⟩ := h_nodup_app.mp hRestN
      have huw_m : (u₀, w₀) ∈ ([(g₀, u₀), (u₀, w₀), (w₀, g₀)] : List (R3 × R3)) := by simp
      exact ⟨fun hA => hDisj_DA _ hA (List.mem_append_left _ huw_m),
             fun hC => hDisj_MidC _ huw_m hC⟩

    have h_dir₁_iff : ∀ e : R3 × R3, e ∈ annDirEdges K₁ ↔
        e = (u₀, q) ∨ e = (q, g₀) ∨ e = (g₀, q) ∨ e = (q, w₀) ∨
        (e ∈ annDirEdges K ∧ e ≠ (u₀, w₀)) := by
      intro e
      rw [hDK₁_eq, hDK_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (heA | (rfl | rfl | rfl | rfl | rfl | rfl) | heC)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl heA, fun h => huw_not_AC.1 (h ▸ heA)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl (Or.inl rfl)),
            fun h => hgu (congrArg Prod.fst h)⟩)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl (Or.inr (Or.inr rfl))),
            fun h => huw (congrArg Prod.fst h).symm⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr heC),
            fun h => huw_not_AC.2 (h ▸ heC)⟩)))
      · rintro (rfl | rfl | rfl | rfl | ⟨heA | (rfl | rfl | rfl) | heC, hne⟩)
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inl heA
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact False.elim (hne rfl)
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr heC)

    have hq_edge_not_DK : ∀ e : R3 × R3, (e.1 = q ∨ e.2 = q) → e ∉ annDirEdges K := by
      rintro e hqe heK
      have hv := h_dirEdge_verts heK
      rcases hqe with h1 | h2
      · exact hqNotV (h1 ▸ hv.1)
      · exact hqNotV (h2 ▸ hv.2)

    have hBdryEdges₁ : ∀ e : R3 × R3, e ∈ annBdryEdges K₁ ↔
        e = (u₀, q) ∨ e = (q, w₀) ∨ (e ∈ annBdryEdges K ∧ e ≠ (u₀, w₀)) := by
      intro e
      rw [h_mem_bdryEdges K₁ e, h_mem_bdryEdges K e, h_dir₁_iff e, h_dir₁_iff (e.2, e.1)]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | ⟨heK, hne⟩, hnot_rev⟩
        · exact Or.inl rfl
        · exfalso; exact hnot_rev (Or.inr (Or.inr (Or.inl rfl)))
        · exfalso; exact hnot_rev (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · right; right
          refine ⟨⟨heK, fun hrevK => hnot_rev (Or.inr (Or.inr (Or.inr (Or.inr ⟨hrevK, ?_⟩))))⟩, hne⟩
          intro hrev_uw
          have he_wu : e = (w₀, u₀) :=
            Prod.ext (congrArg Prod.snd hrev_uw) (congrArg Prod.fst hrev_uw)
          exact hwu_not_dir (he_wu ▸ heK)
      · rintro (rfl | rfl | ⟨⟨heK, hnot_revK⟩, hne⟩)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro (h | h | h | h | ⟨hK, _⟩)
          · exact hqu (congrArg Prod.fst h)
          · exact hgu (congrArg Prod.snd h).symm
          · exact hqg (congrArg Prod.fst h)
          · exact huw (congrArg Prod.snd h)
          · exact hq_edge_not_DK (q, u₀) (Or.inl rfl) hK
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
          rintro (h | h | h | h | ⟨hK, _⟩)
          · exact huw (congrArg Prod.fst h).symm
          · exact hqw (congrArg Prod.fst h).symm
          · exact hwg (congrArg Prod.fst h)
          · exact hqw (congrArg Prod.fst h).symm
          · exact hq_edge_not_DK (w₀, q) (Or.inr rfl) hK
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨heK, hne⟩))), ?_⟩
          have hv := h_dirEdge_verts heK
          rintro (h | h | h | h | ⟨hK, _⟩)
          · have h1 : e.1 = q := congrArg Prod.snd h; exact hqNotV (h1 ▸ hv.1)
          · have h2 : e.2 = q := congrArg Prod.fst h; exact hqNotV (h2 ▸ hv.2)
          · have h1 : e.1 = q := congrArg Prod.snd h; exact hqNotV (h1 ▸ hv.1)
          · have h2 : e.2 = q := congrArg Prod.fst h; exact hqNotV (h2 ▸ hv.2)
          · exact hnot_revK hK

    have hq_seg_uw : q ∈ segment ℝ u₀ w₀ := openSegment_subset_segment ℝ u₀ w₀ hq_open
    have hSegSplit : segment ℝ u₀ q ∪ segment ℝ q w₀ = segment ℝ u₀ w₀ := by
      refine Set.Subset.antisymm ?_ ?_
      · exact Set.union_subset
          ((convex_segment u₀ w₀).segment_subset (left_mem_segment ℝ u₀ w₀) hq_seg_uw)
          ((convex_segment u₀ w₀).segment_subset hq_seg_uw (right_mem_segment ℝ u₀ w₀))
      · intro z hz
        rw [segment_eq_image] at hz
        rcases hz with ⟨t, ⟨ht0, ht1⟩, hz_eq⟩
        rcases le_total t α with hle | hge
        · left
          rw [segment_eq_image]
          refine ⟨t / α, ⟨div_nonneg ht0 (le_of_lt hα0), (div_le_one hα0).mpr hle⟩, ?_⟩
          rw [← hz_eq, hq_eq]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hα_ne]
          ring
        · right
          rw [segment_eq_image]
          refine ⟨(t - α) / (1 - α),
            ⟨div_nonneg (by linarith) (le_of_lt h1α_pos),
             (div_le_one h1α_pos).mpr (by linarith)⟩, ?_⟩
          rw [← hz_eq, hq_eq]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h1α_ne]
          ring

    have hBdryCar₁ : annBdryCarrier K₁ = annBdryCarrier K := by
      ext z
      simp only [annBdryCarrier, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he₁, hz⟩
        rcases (hBdryEdges₁ e).mp he₁ with rfl | rfl | ⟨heK, _⟩
        · exact ⟨(u₀, w₀), huw_bdry, hSegSplit ▸ Or.inl hz⟩
        · exact ⟨(u₀, w₀), huw_bdry, hSegSplit ▸ Or.inr hz⟩
        · exact ⟨e, heK, hz⟩
      · rintro ⟨e, heK, hz⟩
        by_cases he_uw : e = (u₀, w₀)
        · rw [he_uw, ← hSegSplit] at hz
          rcases hz with hzL | hzR
          · exact ⟨(u₀, q), (hBdryEdges₁ (u₀, q)).mpr (Or.inl rfl), hzL⟩
          · exact ⟨(q, w₀), (hBdryEdges₁ (q, w₀)).mpr (Or.inr (Or.inl rfl)), hzR⟩
        · exact ⟨e, (hBdryEdges₁ e).mpr (Or.inr (Or.inr ⟨heK, he_uw⟩)), hz⟩

    have hqB : q ∈ annBdryCarrier K := ⟨(u₀, w₀), huw_bdry, hq_seg_uw⟩
    have hg₀_notB : g₀ ∉ annBdryCarrier K := (hSepCl τ₀ hτ₀_mem).1
    have hτ₀_inter_B : annTriSet τ₀ ∩ annBdryCarrier K = segment ℝ u₀ w₀ := by
      rw [(hSepCl τ₀ hτ₀_mem).2.1]
      have hEqSet : ({u₀, w₀} : Set R3) ∩ annBdryCarrier K = {u₀, w₀} := by
        refine Set.inter_eq_left.mpr ?_
        intro x hx
        rcases hx with rfl | rfl
        · exact hu₀B
        · exact hw₀B
      change convexHull ℝ (({u₀, w₀} : Set R3) ∩ annBdryCarrier K) = _
      rw [hEqSet, convexHull_pair]
    have hSub_L : annTriSet τ_L ⊆ annTriSet τ₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [τ_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [g₀])
      · exact subset_convexHull ℝ _ (by simp [u₀])
      · exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [u₀])) (subset_convexHull ℝ _ (by simp [w₀])) hq_seg_uw
    have hSub_R : annTriSet τ_R ⊆ annTriSet τ₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [τ_R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [g₀])
      · exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [u₀])) (subset_convexHull ℝ _ (by simp [w₀])) hq_seg_uw
      · exact subset_convexHull ℝ _ (by simp [w₀])

    have hSepCl₁ : ∀ τ' ∈ K₁,
        τ'.1 ∉ annBdryCarrier K₁ ∧
        annTriSet τ' ∩ annBdryCarrier K₁ =
          convexHull ℝ (({τ'.2.1, τ'.2.2} : Set R3) ∩ annBdryCarrier K₁) ∧
        ((τ'.2.1, τ'.2.2) ∈ annBdryEdges K₁ ↔
          τ'.2.1 ∈ annBdryCarrier K₁ ∧ τ'.2.2 ∈ annBdryCarrier K₁) := by
      intro τ' hτ'
      rw [hBdryCar₁]
      have hCases : (τ' ∈ A ∨ τ' ∈ C) ∨ τ' = τ_L ∨ τ' = τ_R := by
        simp only [K₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hτ'
        tauto
      rcases hCases with htAC | rfl | rfl
      · have htK : τ' ∈ K := by rcases htAC with h | h <;> simp [K, h]
        obtain ⟨h1, h2, h3⟩ := hSepCl τ' htK
        refine ⟨h1, h2, ?_⟩
        rw [hBdryEdges₁ (τ'.2.1, τ'.2.2)]
        have hne_uq : (τ'.2.1, τ'.2.2) ≠ (u₀, q) := by
          intro h
          have h2q : τ'.2.2 = q := congrArg Prod.snd h
          exact hqNotV (h2q ▸ (h_mem_verts K τ'.2.2).mpr ⟨τ', htK, Or.inr (Or.inr rfl)⟩)
        have hne_qw : (τ'.2.1, τ'.2.2) ≠ (q, w₀) := by
          intro h
          have h1q : τ'.2.1 = q := congrArg Prod.fst h
          exact hqNotV (h1q ▸ (h_mem_verts K τ'.2.1).mpr ⟨τ', htK, Or.inr (Or.inl rfl)⟩)
        have hne_uw : (τ'.2.1, τ'.2.2) ≠ (u₀, w₀) := by
          intro h
          rcases htAC with htA | htC
          · exact huw_not_AC.1 (h ▸ (h_mem_dirEdges A _).mpr ⟨τ', htA, Or.inr (Or.inl rfl)⟩)
          · exact huw_not_AC.2 (h ▸ (h_mem_dirEdges C _).mpr ⟨τ', htC, Or.inr (Or.inl rfl)⟩)
        constructor
        · rintro (h | h | ⟨hb, _⟩)
          · exact False.elim (hne_uq h)
          · exact False.elim (hne_qw h)
          · exact h3.mp hb
        · intro hB23
          exact Or.inr (Or.inr ⟨h3.mpr hB23, hne_uw⟩)
      · refine ⟨hg₀_notB, ?_, ?_⟩
        · have hSetEq : ({τ_L.2.1, τ_L.2.2} : Set R3) ∩ annBdryCarrier K = {u₀, q} := by
            dsimp only [τ_L]
            refine Set.inter_eq_left.mpr ?_
            intro x hx
            rcases hx with rfl | rfl
            · exact hu₀B
            · exact hqB
          rw [hSetEq, convexHull_pair]
          refine Set.Subset.antisymm ?_ ?_
          · intro y ⟨hyL, hyB⟩
            have hy_seg₀ : y ∈ segment ℝ u₀ w₀ := by
              rw [← hτ₀_inter_B]
              exact ⟨hSub_L hyL, hyB⟩
            rw [segment_eq_image] at hy_seg₀
            rcases hy_seg₀ with ⟨θ, _, hy_θ⟩
            rcases (h_bary_iff τ_L y).mp hyL with ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hyc⟩
            have hyc' : y = c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ := by
              rw [hyc]; dsimp only [τ_L]; rw [hq_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have hEqBary : c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ =
                (0 : ℝ) • g₀ + (1 - θ) • u₀ + θ • w₀ := by
              calc c₀ • g₀ + (c₁ + (1 - α) * c₂) • u₀ + (α * c₂) • w₀ = y := hyc'.symm
                _ = (1 - θ) • u₀ + θ • w₀ := hy_θ.symm
                _ = (0 : ℝ) • g₀ + (1 - θ) • u₀ + θ • w₀ := by simp
            have hUniq := h_bary_uniq hnc₀
              (show c₀ + (c₁ + (1 - α) * c₂) + α * c₂ = 1 by nlinarith)
              (show (0 : ℝ) + (1 - θ) + θ = 1 by ring) hEqBary
            have hc₀0 : c₀ = 0 := hUniq.1
            have hc₁_eq : c₁ = 1 - c₂ := by linarith
            rw [segment_eq_image]
            refine ⟨c₂, ⟨hc₂, by linarith⟩, ?_⟩
            rw [hyc, hc₀0, hc₁_eq]
            simp [τ_L]
          · intro y hy_uq
            refine ⟨?_, ?_⟩
            · exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [τ_L]))
                (subset_convexHull ℝ _ (by simp [τ_L])) hy_uq
            · rw [← hBdryCar₁]
              exact ⟨(u₀, q), (hBdryEdges₁ (u₀, q)).mpr (Or.inl rfl), hy_uq⟩
        · dsimp only [τ_L]
          exact ⟨fun _ => ⟨hu₀B, hqB⟩, fun _ => (hBdryEdges₁ (u₀, q)).mpr (Or.inl rfl)⟩
      · refine ⟨hg₀_notB, ?_, ?_⟩
        · have hSetEq : ({τ_R.2.1, τ_R.2.2} : Set R3) ∩ annBdryCarrier K = {q, w₀} := by
            dsimp only [τ_R]
            refine Set.inter_eq_left.mpr ?_
            intro x hx
            rcases hx with rfl | rfl
            · exact hqB
            · exact hw₀B
          rw [hSetEq, convexHull_pair]
          refine Set.Subset.antisymm ?_ ?_
          · intro y ⟨hyR, hyB⟩
            have hy_seg₀ : y ∈ segment ℝ u₀ w₀ := by
              rw [← hτ₀_inter_B]
              exact ⟨hSub_R hyR, hyB⟩
            rw [segment_eq_image] at hy_seg₀
            rcases hy_seg₀ with ⟨θ, _, hy_θ⟩
            rcases (h_bary_iff τ_R y).mp hyR with ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, hdsum, hyd⟩
            have hyd' : y = d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ := by
              rw [hyd]; dsimp only [τ_R]; rw [hq_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have hEqBary : d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ =
                (0 : ℝ) • g₀ + (1 - θ) • u₀ + θ • w₀ := by
              calc d₀ • g₀ + ((1 - α) * d₁) • u₀ + (α * d₁ + d₂) • w₀ = y := hyd'.symm
                _ = (1 - θ) • u₀ + θ • w₀ := hy_θ.symm
                _ = (0 : ℝ) • g₀ + (1 - θ) • u₀ + θ • w₀ := by simp
            have hUniq := h_bary_uniq hnc₀
              (show d₀ + (1 - α) * d₁ + (α * d₁ + d₂) = 1 by nlinarith)
              (show (0 : ℝ) + (1 - θ) + θ = 1 by ring) hEqBary
            have hd₀0 : d₀ = 0 := hUniq.1
            have hd₁_eq : d₁ = 1 - d₂ := by linarith
            rw [segment_eq_image]
            refine ⟨d₂, ⟨hd₂, by linarith⟩, ?_⟩
            rw [hyd, hd₀0, hd₁_eq]
            simp [τ_R]
          · intro y hy_qw
            refine ⟨?_, ?_⟩
            · exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [τ_R]))
                (subset_convexHull ℝ _ (by simp [τ_R])) hy_qw
            · rw [← hBdryCar₁]
              exact ⟨(q, w₀), (hBdryEdges₁ (q, w₀)).mpr (Or.inr (Or.inl rfl)), hy_qw⟩
        · dsimp only [τ_R]
          exact ⟨fun _ => ⟨hqB, hw₀B⟩, fun _ => (hBdryEdges₁ (q, w₀)).mpr (Or.inr (Or.inl rfl))⟩

    exact ⟨hBdryEdges₁, hBdryCar₁, hSepCl₁⟩

  
  have h_step : ∀ (K : List AnnTri3) (q : R3),
      IsBdrySeparatedSurf K → annBdryCarrier K = S ∪ B → q ∈ S →
      let K₁ := sgInsertSeamPt S q K
      IsBdrySeparatedSurf K₁ ∧
      annSurfCarrier K₁ = annSurfCarrier K ∧
      annBdryCarrier K₁ = annBdryCarrier K ∧
      (∀ v : R3, (v ∈ annSurfVerts K₁ ∧ v ∈ S) ↔ (v = q ∨ (v ∈ annSurfVerts K ∧ v ∈ S))) ∧
      (∀ e' : R3 × R3, (e' ∈ annBdryEdges K₁ ∧ e'.1 ∈ B) ↔ (e' ∈ annBdryEdges K ∧ e'.1 ∈ B)) ∧
      (∀ e' ∈ annBdryEdges K₁, e'.1 ∈ S →
        ∃ e ∈ annBdryEdges K, e.1 ∈ S ∧
          ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
            e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
            e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
            segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2) := by
    intro K q hSepK hBdryK hqS
    rcases h_s2 K q hSepK hBdryK hqS with ⟨hqV, hEqK⟩ |
      ⟨hqNotV, A, C, τ₀, hK_eq, hIns_eq, hu₀S, hw₀S, hq_open⟩
    · dsimp only
      rw [hEqK]
      refine ⟨hSepK, rfl, rfl, ?_, fun _ => Iff.rfl, ?_⟩
      · intro v
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun hv => hv ▸ ⟨hqV, hqS⟩) id⟩
      · intro e' he' he'S
        exact ⟨e', he', he'S, 0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩,
          by simp, by simp, Set.Subset.rfl⟩
    · dsimp only
      rw [hIns_eq]
      have hSepAC : IsBdrySeparatedSurf (A ++ [τ₀] ++ C) := hK_eq ▸ hSepK
      have hqNotVAC : q ∉ annSurfVerts (A ++ [τ₀] ++ C) := hK_eq ▸ hqNotV
      have hu₀BAC : τ₀.2.1 ∈ annBdryCarrier (A ++ [τ₀] ++ C) := by
        rw [← hK_eq, hBdryK]; exact Or.inl hu₀S
      have hw₀BAC : τ₀.2.2 ∈ annBdryCarrier (A ++ [τ₀] ++ C) := by
        rw [← hK_eq, hBdryK]; exact Or.inl hw₀S
      obtain ⟨hNe₁, hCar₁, hVerts₁, hNodup₁, hDirNodup₁, hNonColl₁, hConf₁⟩ :=
        h_s3 A C τ₀ q hSepAC hqNotVAC hu₀BAC hw₀BAC hq_open
      have hFan₁ := h_s4 A C τ₀ q hSepAC hqNotVAC hu₀BAC hw₀BAC hDirNodup₁ hVerts₁
      obtain ⟨hBdryEdges₁, hBdryCar₁, hSepCl₁⟩ :=
        h_s5 A C τ₀ q hSepAC hqNotVAC hu₀BAC hw₀BAC hq_open
      have hSep₁ : IsBdrySeparatedSurf (A ++ [(τ₀.1, τ₀.2.1, q), (τ₀.1, q, τ₀.2.2)] ++ C) :=
        ⟨hNe₁, ⟨hNodup₁, hDirNodup₁, hNonColl₁, hConf₁, hFan₁⟩, hSepCl₁⟩
      rw [hK_eq]
      refine ⟨hSep₁, hCar₁, hBdryCar₁, ?_, ?_, ?_⟩
      · intro v
        rw [hVerts₁ v]
        constructor
        · rintro ⟨ rfl | hvK, hvS ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hvK, hvS⟩
        · rintro (rfl | ⟨hvK, hvS⟩)
          · exact ⟨Or.inl rfl, hqS⟩
          · exact ⟨Or.inr hvK, hvS⟩
      · intro e'
        rw [hBdryEdges₁ e']
        have hu₀_notB : τ₀.2.1 ∉ B := Set.disjoint_left.mp hDisj hu₀S
        have hq_notB : q ∉ B := Set.disjoint_left.mp hDisj hqS
        constructor
        · rintro ⟨ rfl | rfl | ⟨he', _⟩, he'B ⟩
          · exact False.elim (hu₀_notB he'B)
          · exact False.elim (hq_notB he'B)
          · exact ⟨he', he'B⟩
        · rintro ⟨he', he'B⟩
          exact ⟨Or.inr (Or.inr ⟨he', fun h => hu₀_notB ((congrArg Prod.fst h) ▸ he'B)⟩), he'B⟩
      · intro e' he' he'S
        have hτ₀_mem : τ₀ ∈ A ++ [τ₀] ++ C := by simp
        have huw_bdry : (τ₀.2.1, τ₀.2.2) ∈ annBdryEdges (A ++ [τ₀] ++ C) :=
          ((hSepAC.2.2 τ₀ hτ₀_mem).2.2).mpr ⟨hu₀BAC, hw₀BAC⟩
        have hq_seg : q ∈ segment ℝ τ₀.2.1 τ₀.2.2 := openSegment_subset_segment ℝ _ _ hq_open
        rw [openSegment_eq_image] at hq_open
        rcases hq_open with ⟨α, ⟨hα0, hα1⟩, hq_eq_symm⟩
        have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hα0, le_of_lt hα1⟩
        rcases (hBdryEdges₁ e').mp he' with rfl | rfl | ⟨he'0, _⟩
        · refine ⟨(τ₀.2.1, τ₀.2.2), huw_bdry, hu₀S, 0, ⟨by norm_num, by norm_num⟩, α, hα_icc,
            by simp, hq_eq_symm.symm, ?_⟩
          exact (convex_segment τ₀.2.1 τ₀.2.2).segment_subset
            (left_mem_segment ℝ _ _) hq_seg
        · refine ⟨(τ₀.2.1, τ₀.2.2), huw_bdry, hu₀S, α, hα_icc, 1, ⟨by norm_num, by norm_num⟩,
            hq_eq_symm.symm, by simp, ?_⟩
          exact (convex_segment τ₀.2.1 τ₀.2.2).segment_subset
            hq_seg (right_mem_segment ℝ _ _)
        · exact ⟨e', he'0, he'S, 0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩,
            by simp, by simp, Set.Subset.rfl⟩

  have h_main : ∀ (pts : List R3) (K : List AnnTri3),
      IsBdrySeparatedSurf K →
      annBdryCarrier K = S ∪ B →
      (∀ v ∈ pts, v ∈ S) →
      let K' := sgFanSeamByPts S pts K
      IsBdrySeparatedSurf K' ∧
      annSurfCarrier K' = annSurfCarrier K ∧
      annBdryCarrier K' = annBdryCarrier K ∧
      (∀ v : R3, (v ∈ annSurfVerts K' ∧ v ∈ S) ↔ (v ∈ pts ∨ (v ∈ annSurfVerts K ∧ v ∈ S))) ∧
      (∀ e' : R3 × R3, (e' ∈ annBdryEdges K' ∧ e'.1 ∈ B) ↔ (e' ∈ annBdryEdges K ∧ e'.1 ∈ B)) ∧
      (∀ e' ∈ annBdryEdges K', e'.1 ∈ S →
        ∃ e ∈ annBdryEdges K, e.1 ∈ S ∧
          ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
            e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
            e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
            segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2) := by
    intro pts
    induction pts with
    | nil =>
      intro K hSepK _ _
      dsimp only [sgFanSeamByPts, List.foldl_nil]
      refine ⟨hSepK, rfl, rfl, ?_, fun _ => Iff.rfl, ?_⟩
      · intro v; simp
      · intro e' he' he'S
        exact ⟨e', he', he'S, 0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩,
          by simp, by simp, Set.Subset.rfl⟩
    | cons q qs ih =>
      intro K hSepK hBdryK hPts
      have hqS : q ∈ S := hPts q List.mem_cons_self
      have hqsS : ∀ v ∈ qs, v ∈ S := fun v hv => hPts v (List.mem_cons_of_mem q hv)
      let K₁ := sgInsertSeamPt S q K
      obtain ⟨hSep₁, hCar₁, hBdry₁, hVerts₁, hBEdges₁, hSEdges₁⟩ :=
        h_step K q hSepK hBdryK hqS
      obtain ⟨hSep', hCar', hBdry', hVerts', hBEdges', hSEdges'⟩ :=
        ih K₁ hSep₁ (hBdry₁.trans hBdryK) hqsS
      have hFold : sgFanSeamByPts S (q :: qs) K = sgFanSeamByPts S qs K₁ := rfl
      dsimp only
      rw [hFold]
      refine ⟨hSep', hCar'.trans hCar₁, hBdry'.trans hBdry₁, ?_, ?_, ?_⟩
      · intro v
        rw [hVerts' v, hVerts₁ v, List.mem_cons]
        tauto
      · intro e'
        exact (hBEdges' e').trans (hBEdges₁ e')
      · intro e' he' he'S
        obtain ⟨e₁, he₁, he₁S, β₁, hβ₁, β₂, hβ₂, he'1, he'2, hSeg'⟩ := hSEdges' e' he' he'S
        obtain ⟨e, he, heS, α₁, hα₁, α₂, hα₂, he₁1, he₁2, hSeg₁⟩ := hSEdges₁ e₁ he₁ he₁S
        let γ₁ : ℝ := (1 - β₁) * α₁ + β₁ * α₂
        let γ₂ : ℝ := (1 - β₂) * α₁ + β₂ * α₂
        have hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨add_nonneg (mul_nonneg (by linarith [hβ₁.2]) hα₁.1) (mul_nonneg hβ₁.1 hα₂.1),
           calc (1 - β₁) * α₁ + β₁ * α₂
               ≤ (1 - β₁) * 1 + β₁ * 1 :=
                 add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ₁.2]))
                   (mul_le_mul_of_nonneg_left hα₂.2 hβ₁.1)
             _ = 1 := by ring⟩
        have hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨add_nonneg (mul_nonneg (by linarith [hβ₂.2]) hα₁.1) (mul_nonneg hβ₂.1 hα₂.1),
           calc (1 - β₂) * α₁ + β₂ * α₂
               ≤ (1 - β₂) * 1 + β₂ * 1 :=
                 add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ₂.2]))
                   (mul_le_mul_of_nonneg_left hα₂.2 hβ₂.1)
             _ = 1 := by ring⟩
        refine ⟨e, he, heS, γ₁, hγ₁, γ₂, hγ₂, ?_, ?_, hSeg'.trans hSeg₁⟩
        · rw [he'1, he₁1, he₁2]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ₁]; ring
        · rw [he'2, he₁1, he₁2]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ₂]; ring

  exact h_main V_pool L hSep hBdry hPool

