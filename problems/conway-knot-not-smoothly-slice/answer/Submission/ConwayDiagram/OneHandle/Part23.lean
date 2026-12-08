import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tail_cup_plane_cut_and_pa_pushforward (c₁ c_cap : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (B_col : Set R3) (h_tilde : R3 → R3)
    (hc₁_pos : 0 < c₁)
    (hc₁_cap : c₁ < c_cap)
    (hr₀_pos : 0 < r₀)
    (hSub_tail : caps_tailDomSet c₁ c_cap p r₀ ⊆ B_col)
    (hPA_col : IsPiecewiseAffineMapOn B_col h_tilde)
    (hInj_ht : Function.Injective h_tilde) :
    ∃ K_tail : List AnnTri3,
      K_tail ≠ [] ∧
      caps_IsConfSurf2 K_tail ∧
      annSurfCarrier K_tail = h_tilde '' caps_tailDomSet c₁ c_cap p r₀ ∧
      annBdryCarrier K_tail =
        h_tilde '' {u : R3 | |u 0| = c₁ ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} :=
by
  
  have convexHull_three_iff : ∀ (a b c x : R3),
      x ∈ convexHull ℝ ({a, b, c} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          w₀ • a + w₁ • b + w₂ • c = x := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
    intro a b c x
    constructor
    · intro hx
      let T : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ w₀ • a + w₁ • b + w₂ • c = z}
      have hSub : ({a, b, c} : Set R3) ⊆ T := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ T := by
        rintro z₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
               z₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
          by nlinarith, by nlinarith, by nlinarith,
          by linear_combination α * husum + β * hvsum + hαβ, ?_⟩
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      exact convexHull_min hSub hConv hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
      let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
      let z : Fin 3 → R3 := ![a, b, c]
      have hmem : ∑ i : Fin 3, w i • z i ∈ convexHull ℝ ({a, b, c} : Set R3) := by
        refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
        · intro i _; fin_cases i <;> assumption
        · rw [Fin.sum_univ_three]; exact hwsum
        · intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp [z])
      simpa [Fin.sum_univ_three, w, z, add_assoc] using hmem
  have not_collinear_iff_crossR3_ne_zero : ∀ (a b c : R3),
      ¬ Collinear ℝ ({a, b, c} : Set R3) ↔ crossR3 (b - a) (c - a) ≠ 0 := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
    intro a b c
    constructor
    · intro hnc hc0
      have hc0_0 : (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc0
      have hc0_1 : (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc0
      have hc0_2 : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc0
      apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      by_cases hba : b = a
      · refine ⟨a, c - a, fun q hq => ?_⟩
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hba]⟩
        · exact ⟨1, by simp⟩
      · refine ⟨a, b - a, ?_⟩
        have hex_i : ∃ i : Fin 3, b i - a i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hba; ext i; linarith [hall i]
        rcases hex_i with ⟨i₀, hi₀⟩
        let lam : ℝ := (c i₀ - a i₀) / (b i₀ - a i₀)
        have hc_eq : c = lam • (b - a) +ᵥ a := by
          ext j
          change c j = lam * (b j - a j) + a j
          have hmul : (b i₀ - a i₀) * ((c j - a j) - lam * (b j - a j)) = 0 := by
            dsimp [lam]
            have hdiv : (b i₀ - a i₀) * ((c i₀ - a i₀) / (b i₀ - a i₀) * (b j - a j)) =
                (c i₀ - a i₀) * (b j - a j) := by field_simp [hi₀]
            rw [mul_sub, hdiv]
            fin_cases i₀ <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hi₀
          · linarith
        intro q hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨lam, hc_eq⟩
    · intro hCr hCol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
      rcases hCol with ⟨p₀, v, hLine⟩
      obtain ⟨ra, hra⟩ := hLine a (by simp)
      obtain ⟨rb, hrb⟩ := hLine b (by simp)
      obtain ⟨rc, hrc⟩ := hLine c (by simp)
      apply hCr
      have hba : b - a = (rb - ra) • v := by
        rw [hrb, hra]
        ext i; simp only [vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hca : c - a = (rc - ra) • v := by
        rw [hrc, hra]
        ext i; simp only [vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hba, hca]
      ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
  have exposed_zero_inter_tri : ∀ (t : AnnTri3) (w : R3) (c : ℝ),
      0 ≤ inner ℝ w t.1 + c →
      0 ≤ inner ℝ w t.2.1 + c →
      0 ≤ inner ℝ w t.2.2 + c →
      annTriSet t ∩ {x : R3 | inner ℝ w x + c = 0} =
        convexHull ℝ (({t.1, t.2.1, t.2.2} : Set R3) ∩ {x : R3 | inner ℝ w x + c = 0}) := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
    intro t w c h0 h1 h2
    apply Set.Subset.antisymm
    · rintro x ⟨hx_tri, hx_zero⟩
      change inner ℝ w x + c = 0 at hx_zero
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (convexHull_three_iff t.1 t.2.1 t.2.2 x).mp hx_tri
      have hlin : inner ℝ w (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) + c =
          α₀ * (inner ℝ w t.1 + c) + α₁ * (inner ℝ w t.2.1 + c) + α₂ * (inner ℝ w t.2.2 + c) := by
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right]
        linear_combination c * hsum.symm
      rw [hlin] at hx_zero
      have hm0 : α₀ * (inner ℝ w t.1 + c) = 0 := by nlinarith
      have hm1 : α₁ * (inner ℝ w t.2.1 + c) = 0 := by nlinarith
      have hm2 : α₂ * (inner ℝ w t.2.2 + c) = 0 := by nlinarith
      let Z : Set R3 := ({t.1, t.2.1, t.2.2} : Set R3) ∩ {z : R3 | inner ℝ w z + c = 0}
      have hex_z0 : ∃ z₀ ∈ Z, True := by
        by_cases hp0 : 0 < α₀
        · exact ⟨t.1, ⟨by simp, (mul_eq_zero.mp hm0).resolve_left (ne_of_gt hp0)⟩, trivial⟩
        · by_cases hp1 : 0 < α₁
          · exact ⟨t.2.1, ⟨by simp, (mul_eq_zero.mp hm1).resolve_left (ne_of_gt hp1)⟩, trivial⟩
          · have hp2 : 0 < α₂ := by linarith
            exact ⟨t.2.2, ⟨by simp, (mul_eq_zero.mp hm2).resolve_left (ne_of_gt hp2)⟩, trivial⟩
      rcases hex_z0 with ⟨z₀, hz₀, _⟩
      let q₀ : R3 := if inner ℝ w t.1 + c = 0 then t.1 else z₀
      let q₁ : R3 := if inner ℝ w t.2.1 + c = 0 then t.2.1 else z₀
      let q₂ : R3 := if inner ℝ w t.2.2 + c = 0 then t.2.2 else z₀
      have hq₀_Z : q₀ ∈ Z := by dsimp [q₀]; split_ifs with h; exact ⟨by simp, h⟩; exact hz₀
      have hq₁_Z : q₁ ∈ Z := by dsimp [q₁]; split_ifs with h; exact ⟨by simp, h⟩; exact hz₀
      have hq₂_Z : q₂ ∈ Z := by dsimp [q₂]; split_ifs with h; exact ⟨by simp, h⟩; exact hz₀
      have heq0 : α₀ • q₀ = α₀ • t.1 := by
        dsimp [q₀]; split_ifs with h; rfl; simp [(mul_eq_zero.mp hm0).resolve_right h]
      have heq1 : α₁ • q₁ = α₁ • t.2.1 := by
        dsimp [q₁]; split_ifs with h; rfl; simp [(mul_eq_zero.mp hm1).resolve_right h]
      have heq2 : α₂ • q₂ = α₂ • t.2.2 := by
        dsimp [q₂]; split_ifs with h; rfl; simp [(mul_eq_zero.mp hm2).resolve_right h]
      rw [← heq0, ← heq1, ← heq2]
      refine convexHull_mono (s := {q₀, q₁, q₂}) ?_
        ((convexHull_three_iff q₀ q₁ q₂ _).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩)
      rintro z (rfl | rfl | rfl) <;> assumption
    · refine Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_min (t := {x : R3 | inner ℝ w x + c = 0}) Set.inter_subset_right ?_)
      intro x hx y hy α β _ _ hαβ
      change inner ℝ w x + c = 0 at hx
      change inner ℝ w y + c = 0 at hy
      change inner ℝ w (α • x + β • y) + c = 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination α * hx + β * hy - c * hαβ
  have two_pt_hull_inter : ∀ (u w : R3), u ≠ w → ∀ (A₁ A₂ : Set R3),
      A₁ ⊆ ({u, w} : Set R3) → A₂ ⊆ ({u, w} : Set R3) →
      convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂) := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
    intro u w hne A₁ A₂ hA₁ hA₂
    apply Set.Subset.antisymm
    · rintro x ⟨hx₁, hx₂⟩
      by_cases hu₁ : u ∈ A₁
      · by_cases hw₁ : w ∈ A₁
        · have hEq : A₁ ∩ A₂ = A₂ := Set.inter_eq_right.mpr (fun z hz => by
            rcases hA₂ hz with rfl | rfl <;> assumption)
          rwa [hEq]
        · have hA₁_eq : A₁ = {u} := Set.Subset.antisymm
            (fun z hz => by rcases hA₁ hz with rfl | rfl; rfl; exact False.elim (hw₁ ‹_›))
            (Set.singleton_subset_iff.mpr hu₁)
          rw [hA₁_eq, convexHull_singleton] at hx₁
          have hxu : x = u := hx₁
          rw [hxu] at hx₂ ⊢
          by_cases hu₂ : u ∈ A₂
          · exact subset_convexHull ℝ _ ⟨hu₁, hu₂⟩
          · have hA₂_sub : A₂ ⊆ {w} := fun z hz => by
              rcases hA₂ hz with rfl | rfl; exact False.elim (hu₂ ‹_›); rfl
            have hmem_w : u ∈ ({w} : Set R3) := by
              rw [← convexHull_singleton (𝕜 := ℝ) w]
              exact convexHull_mono hA₂_sub hx₂
            exact False.elim (hne hmem_w)
      · by_cases hw₁ : w ∈ A₁
        · have hA₁_eq : A₁ = {w} := Set.Subset.antisymm
            (fun z hz => by rcases hA₁ hz with rfl | rfl; exact False.elim (hu₁ ‹_›); rfl)
            (Set.singleton_subset_iff.mpr hw₁)
          rw [hA₁_eq, convexHull_singleton] at hx₁
          have hxw : x = w := hx₁
          rw [hxw] at hx₂ ⊢
          by_cases hw₂ : w ∈ A₂
          · exact subset_convexHull ℝ _ ⟨hw₁, hw₂⟩
          · have hA₂_sub : A₂ ⊆ {u} := fun z hz => by
              rcases hA₂ hz with rfl | rfl; rfl; exact False.elim (hw₂ ‹_›)
            have hmem_u : w ∈ ({u} : Set R3) := by
              rw [← convexHull_singleton (𝕜 := ℝ) u]
              exact convexHull_mono hA₂_sub hx₂
            exact False.elim (hne hmem_u.symm)
        · have hA₁_eq : A₁ = ∅ := by
            ext z; simp only [Set.mem_empty_iff_false, iff_false]
            intro hz; rcases hA₁ hz with rfl | rfl <;> contradiction
          rw [hA₁_eq, convexHull_empty] at hx₁
          exact False.elim hx₁
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)
  
  have sign_def_conf_surf_pa_pushforward :
      ∀ (S : List AnnTri3) (cells : List PolyCell3) (f : R3 → R3),
        S ≠ [] →
        caps_IsConfSurf2 S →
        annSurfCarrier S ⊆ {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} →
        (∀ τ ∈ S, ∀ q ∈ cells.flatten,
          (∀ x ∈ annTriSet τ, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ annTriSet τ, q.2 ≤ inner ℝ q.1 x)) →
        (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (polyCellSet H)) →
        Function.Injective f →
        let K_img := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
        K_img ≠ [] ∧
        caps_IsConfSurf2 K_img ∧
        annSurfCarrier K_img = f '' annSurfCarrier S ∧
        annBdryCarrier K_img = f '' annBdryCarrier S := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
    intro S cells f hS_ne hConf hSub hSign hAff hInj
    classical
    let mapTri : AnnTri3 → AnnTri3 := fun t => (f t.1, f t.2.1, f t.2.2)
    change S.map mapTri ≠ [] ∧
      caps_IsConfSurf2 (S.map mapTri) ∧
      annSurfCarrier (S.map mapTri) = f '' annSurfCarrier S ∧
      annBdryCarrier (S.map mapTri) = f '' annBdryCarrier S
    have hMapInj : Function.Injective mapTri := by
      rintro ⟨a₁, b₁, c₁'⟩ ⟨a₂, b₂, c₂'⟩ hEq
      simp only [mapTri, Prod.mk.injEq] at hEq
      exact Prod.ext (hInj hEq.1) (Prod.ext (hInj hEq.2.1) (hInj hEq.2.2))
    have hCellCont : ∀ τ ∈ S, ∃ H ∈ cells, annTriSet τ ⊆ polyCellSet H := by
      intro τ hτ
      have hτ1_mem : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
      obtain ⟨H₀, hH₀_mem, _⟩ := hSub ⟨τ, hτ, hτ1_mem⟩
      have hm_pos : 0 < cells.length := List.length_pos_of_mem hH₀_mem
      have hm_rpos : (0 : ℝ) < (cells.length : ℝ) := Nat.cast_pos.mpr hm_pos
      by_contra hNone
      have hBad : ∀ i : Fin cells.length,
          ∃ q ∈ annTriSet τ, ∃ hp_pair ∈ cells[i.val]'i.isLt, hp_pair.2 < inner ℝ hp_pair.1 q := by
        intro i
        have hNotSub : ¬ annTriSet τ ⊆ polyCellSet (cells[i.val]'i.isLt) :=
          fun hSub_i => hNone ⟨cells[i.val]'i.isLt, List.getElem_mem i.isLt, hSub_i⟩
        obtain ⟨q, hq_tri, hq_not⟩ := Set.not_subset.mp hNotSub
        have hq_not' : ¬ ∀ hp_pair ∈ cells[i.val]'i.isLt, inner ℝ hp_pair.1 q ≤ hp_pair.2 := hq_not
        push Not at hq_not'
        rcases hq_not' with ⟨hp_pair, hp_mem, hp_lt⟩
        exact ⟨q, hq_tri, hp_pair, hp_mem, hp_lt⟩
      choose q_fn hq_tri p_fn hp_cell hp_lt using hBad
      have hp_ge_all : ∀ i : Fin cells.length, ∀ x ∈ annTriSet τ,
          (p_fn i).2 ≤ inner ℝ (p_fn i).1 x := by
        intro i x hx
        have hp_flat : p_fn i ∈ cells.flatten :=
          List.mem_flatten.mpr ⟨cells[i.val]'i.isLt, List.getElem_mem i.isLt, hp_cell i⟩
        rcases hSign τ hτ (p_fn i) hp_flat with hle | hge
        · exact False.elim (lt_irrefl _ (lt_of_lt_of_le (hp_lt i) (hle (q_fn i) (hq_tri i))))
        · exact hge x hx
      let w_unif : Fin cells.length → ℝ := fun _ => (1 : ℝ) / (cells.length : ℝ)
      let q_bar : R3 := ∑ j : Fin cells.length, w_unif j • q_fn j
      have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin cells.length)), 0 ≤ w_unif j :=
        fun _ _ => le_of_lt (div_pos one_pos hm_rpos)
      have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin cells.length)), w_unif j = 1 := by
        simp [w_unif, Finset.sum_const, nsmul_eq_mul, ne_of_gt hm_rpos]
      have hq_bar_tri : q_bar ∈ annTriSet τ :=
        (convex_convexHull ℝ _).sum_mem hw_nn hw_sum (fun j _ => hq_tri j)
      obtain ⟨H_star, hH_star_mem, hq_bar_H⟩ := hSub ⟨τ, hτ, hq_bar_tri⟩
      obtain ⟨k_star, hk_star, rfl⟩ := List.mem_iff_getElem.mp hH_star_mem
      let i_star : Fin cells.length := ⟨k_star, hk_star⟩
      have hle_bar : inner ℝ (p_fn i_star).1 q_bar ≤ (p_fn i_star).2 :=
        hq_bar_H (p_fn i_star) (hp_cell i_star)
      have hsum_eq : inner ℝ (p_fn i_star).1 q_bar =
          ∑ j ∈ (Finset.univ : Finset (Fin cells.length)),
            w_unif j * inner ℝ (p_fn i_star).1 (q_fn j) := by
        dsimp only [q_bar]
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
      have hconst_eq : (p_fn i_star).2 =
          ∑ j ∈ (Finset.univ : Finset (Fin cells.length)), w_unif j * (p_fn i_star).2 := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      have hw_pos : 0 < w_unif i_star := div_pos one_pos hm_rpos
      have hlt_sum : ∑ j ∈ (Finset.univ : Finset (Fin cells.length)), w_unif j * (p_fn i_star).2 <
          ∑ j ∈ (Finset.univ : Finset (Fin cells.length)),
            w_unif j * inner ℝ (p_fn i_star).1 (q_fn j) := by
        refine Finset.sum_lt_sum ?_ ⟨i_star, Finset.mem_univ i_star,
          mul_lt_mul_of_pos_left (hp_lt i_star) hw_pos⟩
        intro j _
        exact mul_le_mul_of_nonneg_left (hp_ge_all i_star (q_fn j) (hq_tri j)) (hw_nn j (Finset.mem_univ j))
      linarith
    have hTriAff : ∀ τ ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet τ) := by
      intro τ hτ
      obtain ⟨H, hH_mem, hSubH⟩ := hCellCont τ hτ
      obtain ⟨A, hEqA⟩ := hAff H hH_mem
      exact ⟨A, hEqA.mono hSubH⟩
    have hImgHullSub : ∀ τ ∈ S, ∀ I : Set R3, I ⊆ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
        f '' convexHull ℝ I = convexHull ℝ (f '' I) := by
      intro τ hτ I hI
      obtain ⟨A, hEqA⟩ := hTriAff τ hτ
      have hHullSub : convexHull ℝ I ⊆ annTriSet τ := convexHull_mono hI
      have hISub : I ⊆ annTriSet τ := Set.Subset.trans (subset_convexHull ℝ I) hHullSub
      rw [(hEqA.mono hHullSub).image_eq, AffineMap.image_convexHull, (hEqA.mono hISub).image_eq]
    have hImgTriSet : ∀ τ ∈ S, f '' annTriSet τ = annTriSet (mapTri τ) := by
      intro τ hτ
      have h := hImgHullSub τ hτ ({τ.1, τ.2.1, τ.2.2} : Set R3) Set.Subset.rfl
      simpa only [annTriSet, mapTri, Set.image_insert_eq, Set.image_singleton] using h
    have hSurfEq : annSurfCarrier (S.map mapTri) = f '' annSurfCarrier S := by
      ext y
      simp only [annSurfCarrier, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, hy⟩
        rw [← hImgTriSet τ hτ] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨τ, hτ, hx⟩, rfl⟩
      · rintro ⟨x, ⟨τ, hτ, hx⟩, rfl⟩
        exact ⟨mapTri τ, ⟨τ, hτ, rfl⟩, (hImgTriSet τ hτ) ▸ Set.mem_image_of_mem f hx⟩
    have hNonCol : ∀ t' ∈ S.map mapTri, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht' hCol_img
      rcases List.mem_map.mp ht' with ⟨τ, hτ, rfl⟩
      obtain ⟨A, hEqA⟩ := hTriAff τ hτ
      rcases τ with ⟨a, b, c⟩
      change Collinear ℝ ({f a, f b, f c} : Set R3) at hCol_img
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol_img
      rcases hCol_img with ⟨p₀, v, hLine⟩
      obtain ⟨ra, hra⟩ := hLine (f a) (by simp)
      obtain ⟨rb, hrb⟩ := hLine (f b) (by simp)
      obtain ⟨rc, hrc⟩ := hLine (f c) (by simp)
      have ha_mem : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hBetween : ∀ (x y z : R3) (rx ry rz : ℝ),
          x ∈ annTriSet (a, b, c) → y ∈ annTriSet (a, b, c) → z ∈ annTriSet (a, b, c) →
          f x = rx • v +ᵥ p₀ → f y = ry • v +ᵥ p₀ → f z = rz • v +ᵥ p₀ →
          rx ≤ ry → ry ≤ rz → Collinear ℝ ({x, y, z} : Set R3) := by
        intro x y z rx ry rz hx hy hz hfx hfy hfz hxy hyz
        rcases eq_or_lt_of_le (le_trans hxy hyz) with hxz_eq | hxz_lt
        · have hry : ry = rx := le_antisymm (hyz.trans hxz_eq.symm.le) hxy
          have hyx : y = x := hInj (by rw [hfy, hfx, hry])
          rw [hyx, Set.insert_eq_of_mem (by simp)]
          exact collinear_pair ℝ x z
        · let θ : ℝ := (ry - rx) / (rz - rx)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
          have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          let w_pt : R3 := AffineMap.lineMap x z θ
          have hw_eq : w_pt = (1 - θ) • x + θ • z := AffineMap.lineMap_apply_module x z θ
          have hw_mem : w_pt ∈ annTriSet (a, b, c) := by
            rw [hw_eq]
            exact (convex_convexHull ℝ _ ) hx hz (by linarith) hθ0 (by ring)
          have hAw : f w_pt = f y := by
            rw [hEqA hw_mem, AffineMap.apply_lineMap, ← hEqA hx, ← hEqA hz,
                AffineMap.lineMap_apply_module, hfx, hfz, hfy]
            change (1 - θ) • (rx • v + p₀) + θ • (rz • v + p₀) = ry • v + p₀
            have hlin : (1 - θ) * rx + θ * rz = ry := by
              dsimp [θ]
              have hne : rz - rx ≠ 0 := by linarith
              field_simp [hne]
              ring
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc (1 - θ) * (rx * v i + p₀ i) + θ * (rz * v i + p₀ i)
                = ((1 - θ) * rx + θ * rz) * v i + p₀ i := by ring
              _ = ry * v i + p₀ i := by rw [hlin]
          have hwy : w_pt = y := hInj hAw
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨x, z - x, fun q hq => ?_⟩
          rcases hq with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · refine ⟨θ, ?_⟩
            rw [← hwy, hw_eq]
            ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · exact ⟨1, by simp⟩
      have hPerm : ∀ (x y z : R3), ({x, y, z} : Set R3) = {a, b, c} →
          Collinear ℝ ({x, y, z} : Set R3) → False := by
        intro x y z hSet hC
        rw [hSet] at hC
        exact hConf.2.2.1 (a, b, c) hτ hC
      rcases le_total ra rb with hab | hba
      · rcases le_total rb rc with hbc | hcb
        · exact hPerm a b c rfl (hBetween a b c ra rb rc ha_mem hb_mem hc_mem hra hrb hrc hab hbc)
        · rcases le_total ra rc with hac | hca
          · exact hPerm a c b (by ext q; simp; tauto)
              (hBetween a c b ra rc rb ha_mem hc_mem hb_mem hra hrc hrb hac hcb)
          · exact hPerm c a b (by ext q; simp; tauto)
              (hBetween c a b rc ra rb hc_mem ha_mem hb_mem hrc hra hrb hca hab)
      · rcases le_total ra rc with hac | hca
        · exact hPerm b a c (by ext q; simp; tauto)
            (hBetween b a c rb ra rc hb_mem ha_mem hc_mem hrb hra hrc hba hac)
        · rcases le_total rb rc with hbc | hcb
          · exact hPerm b c a (by ext q; simp; tauto)
              (hBetween b c a rb rc ra hb_mem hc_mem ha_mem hrb hrc hra hbc hca)
          · exact hPerm c b a (by ext q; simp; tauto)
              (hBetween c b a rc rb ra hc_mem hb_mem ha_mem hrc hrb hra hcb hba)
    let mapEdge : R3 × R3 → R3 × R3 := fun e => (f e.1, f e.2)
    have hMapEdgeInj : Function.Injective mapEdge := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hEq
      simp only [mapEdge, Prod.mk.injEq] at hEq
      exact Prod.ext (hInj hEq.1) (hInj hEq.2)
    have hDirEdgesEq : annDirEdges (S.map mapTri) = (annDirEdges S).map mapEdge := by
      have hGen : ∀ L : List AnnTri3, annDirEdges (L.map mapTri) = (annDirEdges L).map mapEdge := by
        intro L
        induction L with
        | nil => rfl
        | cons t ts ih =>
          simp only [annDirEdges, List.map_cons, List.flatMap_cons, List.map_append]
          rw [← annDirEdges, ← annDirEdges, ih]
          rfl
      exact hGen S
    have hSwapMemIff : ∀ e : R3 × R3,
        (f e.2, f e.1) ∈ annDirEdges (S.map mapTri) ↔ (e.2, e.1) ∈ annDirEdges S := by
      intro e
      rw [hDirEdgesEq]
      change mapEdge (e.2, e.1) ∈ (annDirEdges S).map mapEdge ↔ (e.2, e.1) ∈ annDirEdges S
      exact List.mem_map_of_injective hMapEdgeInj
    have hBdryEdgesEq : annBdryEdges (S.map mapTri) = (annBdryEdges S).map mapEdge := by
      unfold annBdryEdges
      rw [hDirEdgesEq, List.filter_map]
      congr 1
      apply List.filter_congr
      intro e _
      simp only [Function.comp_apply, mapEdge, decide_eq_decide]
      rw [← hDirEdgesEq]
      exact not_congr (hSwapMemIff e)
    have hBdryEq : annBdryCarrier (S.map mapTri) = f '' annBdryCarrier S := by
      have hEdgeSeg : ∀ e ∈ annDirEdges S, f '' segment ℝ e.1 e.2 = segment ℝ (f e.1) (f e.2) := by
        intro e he
        rcases List.mem_flatMap.mp he with ⟨τ, hτ, he_τ⟩
        have hSubE : ({e.1, e.2} : Set R3) ⊆ {τ.1, τ.2.1, τ.2.2} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_τ
          rcases he_τ with rfl | rfl | rfl <;> intro x hx <;> simp at hx ⊢ <;> tauto
        rw [← convexHull_pair (𝕜 := ℝ) e.1 e.2, hImgHullSub τ hτ _ hSubE,
            Set.image_insert_eq, Set.image_singleton, convexHull_pair (𝕜 := ℝ)]
      ext y
      simp only [annBdryCarrier, hBdryEdgesEq, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨e, he_b, rfl⟩, hy_seg⟩
        have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he_b).1
        change y ∈ segment ℝ (f e.1) (f e.2) at hy_seg
        rw [← hEdgeSeg e he_dir] at hy_seg
        rcases hy_seg with ⟨x, hx_seg, rfl⟩
        exact ⟨x, ⟨e, he_b, hx_seg⟩, rfl⟩
      · rintro ⟨x, ⟨e, he_b, hx_seg⟩, rfl⟩
        have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he_b).1
        refine ⟨mapEdge e, ⟨e, he_b, rfl⟩, ?_⟩
        change f x ∈ segment ℝ (f e.1) (f e.2)
        rw [← hEdgeSeg e he_dir]
        exact Set.mem_image_of_mem f hx_seg
    refine ⟨fun hNil => hS_ne (List.map_eq_nil_iff.mp hNil), ?_, hSurfEq, hBdryEq⟩
    refine ⟨hConf.1.map hMapInj, ?_, hNonCol, ?_, ?_⟩
    · rw [hDirEdgesEq]
      exact hConf.2.1.map hMapEdgeInj
    · intro t₁ ht₁ t₂ ht₂ hne hSetEq
      rcases List.mem_map.mp ht₁ with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨τ₂, hτ₂, rfl⟩
      have hτ_ne : τ₁ ≠ τ₂ := fun h => hne (congrArg mapTri h)
      apply hConf.2.2.2.1 τ₁ hτ₁ τ₂ hτ₂ hτ_ne
      refine (Set.image_eq_image hInj).mp ?_
      simpa only [mapTri, Set.image_insert_eq, Set.image_singleton] using hSetEq
    · intro t₁ ht₁ t₂ ht₂
      rcases List.mem_map.mp ht₁ with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨τ₂, hτ₂, rfl⟩
      rw [← hImgTriSet τ₁ hτ₁, ← hImgTriSet τ₂ hτ₂, ← Set.image_inter hInj,
          hConf.2.2.2.2 τ₁ hτ₁ τ₂ hτ₂,
          hImgHullSub τ₁ hτ₁ _ Set.inter_subset_left,
          Set.image_inter hInj]
      simp only [mapTri, Set.image_insert_eq, Set.image_singleton]
  
  have domain_box_cups_conf_and_carriers :
      ∃ T_20 : List AnnTri3,
        T_20 ≠ [] ∧
        caps_IsConfSurf2 T_20 ∧
        annSurfCarrier T_20 = caps_tailDomSet c₁ c_cap p r₀ ∧
        annBdryCarrier T_20 =
          {u : R3 | |u 0| = c₁ ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
    clear hSub_tail hPA_col hInj_ht
    have parallelogram_tris_conf : ∀ (q00 q10 q11 q01 : R3),
        q00 + q11 = q10 + q01 →
        crossR3 (q10 - q00) (q11 - q00) ≠ 0 →
        annTriSet (q00, q10, q11) ∩ annTriSet (q00, q11, q01) =
          convexHull ℝ (({q00, q10, q11} : Set R3) ∩ ({q00, q11, q01} : Set R3)) := by
      clear hc₁_pos hc₁_cap hr₀_pos sign_def_conf_surf_pa_pushforward
      intro q00 q10 q11 q01 hPara hCr
      let d1 : R3 := q10 - q00
      let dd : R3 := q11 - q00
      let n : R3 := crossR3 d1 dd
      let w_sep : R3 := crossR3 dd n
      have hn_pos : 0 < n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        by_contra hle
        apply hCr; change n = 0; ext i
        have h0 : n 0 = 0 := by nlinarith
        have h1 : n 1 = 0 := by nlinarith
        have h2 : n 2 = 0 := by nlinarith
        fin_cases i; exact h0; exact h1; exact h2
      have hId_dd : inner ℝ w_sep dd = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change dd 0 * (dd 1 * n 2 - dd 2 * n 1) + dd 1 * (dd 2 * n 0 - dd 0 * n 2) +
          dd 2 * (dd 0 * n 1 - dd 1 * n 0) = 0
        ring
      have hId_d1 : inner ℝ w_sep d1 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hn0 : n 0 = d1 1 * dd 2 - d1 2 * dd 1 := rfl
        have hn1 : n 1 = d1 2 * dd 0 - d1 0 * dd 2 := rfl
        have hn2 : n 2 = d1 0 * dd 1 - d1 1 * dd 0 := rfl
        change d1 0 * (dd 1 * n 2 - dd 2 * n 1) + d1 1 * (dd 2 * n 0 - dd 0 * n 2) +
          d1 2 * (dd 0 * n 1 - dd 1 * n 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
        rw [hn0, hn1, hn2]; ring
      have hq01_sub : q01 - q00 = dd - d1 := by
        ext i
        have hi := congrArg (fun z : R3 => z i) hPara
        simp only [PiLp.add_apply, PiLp.sub_apply, dd, d1] at hi ⊢
        linarith
      have hId_01 : inner ℝ w_sep (q01 - q00) = -(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
        rw [hq01_sub, inner_sub_right, hId_dd, hId_d1]; ring
      let c_sep : ℝ := -inner ℝ w_sep q00
      have hEval : ∀ x : R3, inner ℝ w_sep x + c_sep = inner ℝ w_sep (x - q00) := by
        intro x; dsimp [c_sep]; rw [inner_sub_right]; ring
      have hNonneg1 : ∀ x ∈ annTriSet (q00, q10, q11), 0 ≤ inner ℝ w_sep x + c_sep := by
        refine convexHull_min (t := {x : R3 | 0 ≤ inner ℝ w_sep x + c_sep}) ?_ ?_
        · intro x hx
          change 0 ≤ inner ℝ w_sep x + c_sep; rw [hEval]
          rcases hx with rfl | rfl | rfl; simp; linarith [hId_d1, hn_pos]; linarith [hId_dd]
        · intro x hx y hy α β hα hβ hαβ
          change 0 ≤ inner ℝ w_sep x + c_sep at hx
          change 0 ≤ inner ℝ w_sep y + c_sep at hy
          change 0 ≤ inner ℝ w_sep (α • x + β • y) + c_sep
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hc : c_sep = (α + β) * c_sep := by rw [hαβ, one_mul]
          nlinarith
      have hLe2 : ∀ x ∈ annTriSet (q00, q11, q01), inner ℝ w_sep x + c_sep ≤ 0 := by
        refine convexHull_min (t := {x : R3 | inner ℝ w_sep x + c_sep ≤ 0}) ?_ ?_
        · intro x hx
          change inner ℝ w_sep x + c_sep ≤ 0; rw [hEval]
          rcases hx with rfl | rfl | rfl; simp; linarith [hId_dd]; linarith [hId_01, hn_pos]
        · intro x hx y hy α β hα hβ hαβ
          change inner ℝ w_sep x + c_sep ≤ 0 at hx
          change inner ℝ w_sep y + c_sep ≤ 0 at hy
          change inner ℝ w_sep (α • x + β • y) + c_sep ≤ 0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hc : c_sep = (α + β) * c_sep := by rw [hαβ, one_mul]
          nlinarith
      have hZeroEq := exposed_zero_inter_tri (q00, q10, q11) w_sep c_sep
        (by rw [hEval]; simp) (by rw [hEval]; linarith [hId_d1, hn_pos])
        (by rw [hEval]; linarith [hId_dd])
      have hInterZero : annTriSet (q00, q10, q11) ∩ annTriSet (q00, q11, q01) =
          annTriSet (q00, q10, q11) ∩ {x : R3 | inner ℝ w_sep x + c_sep = 0} := by
        apply Set.Subset.antisymm
        · rintro x ⟨hx1, hx2⟩
          exact ⟨hx1, le_antisymm (hLe2 x hx2) (hNonneg1 x hx1)⟩
        · intro x hx
          refine ⟨hx.1, ?_⟩
          rw [hZeroEq] at hx
          refine convexHull_mono ?_ hx
          rintro z ⟨hz_mem, hz_z⟩
          change inner ℝ w_sep z + c_sep = 0 at hz_z
          rcases hz_mem with rfl | rfl | rfl
          · simp
          · exfalso; rw [hEval, hId_d1] at hz_z; linarith
          · simp
      rw [hInterZero, hZeroEq]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz1, hz⟩
        rcases hz1 with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exfalso; rw [hEval, hId_d1] at hz; linarith
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · rintro ⟨hz1, h2⟩
        rcases hz1 with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, by rw [hEval]; simp⟩
        · rcases h2 with h | h | h
          · exfalso
            have hd0 : d1 = 0 := by dsimp [d1]; rw [h]; simp
            have : inner ℝ w_sep d1 = 0 := by rw [hd0, inner_zero_right]
            linarith [hId_d1, hn_pos]
          · exfalso
            have hd_eq : d1 = dd := by dsimp [d1, dd]; rw [h]
            linarith [hd_eq ▸ hId_d1, hId_dd, hn_pos]
          · exfalso
            have hd_eq : q01 - q00 = d1 := by dsimp [d1]; rw [← h]
            linarith [hd_eq ▸ hId_01, hId_d1, hn_pos]
        · exact ⟨Or.inr (Or.inr rfl), by rw [hEval]; linarith [hId_dd]⟩
    have parallelogram_tris_union : ∀ (q00 q10 q11 q01 : R3),
        q00 + q11 = q10 + q01 →
        annTriSet (q00, q10, q11) ∪ annTriSet (q00, q11, q01) =
          {x : R3 | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
            x = q00 + s • (q10 - q00) + t • (q01 - q00)} := by
      clear hc₁_pos hc₁_cap hr₀_pos sign_def_conf_surf_pa_pushforward parallelogram_tris_conf
      intro q00 q10 q11 q01 hPara
      ext x
      simp only [Set.mem_union, annTriSet, convexHull_three_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ | ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩)
        · refine ⟨w₁ + w₂, w₂, by linarith, by linarith, hw₂, by linarith, ?_⟩
          ext i
          have hi := congrArg (fun z : R3 => z i) hPara
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination q00 i * hsum + w₂ * hi
        · refine ⟨w₁, w₁ + w₂, hw₁, by linarith, by linarith, by linarith, ?_⟩
          ext i
          have hi := congrArg (fun z : R3 => z i) hPara
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination q00 i * hsum + w₁ * hi
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
        rcases le_total t s with hts | hst
        · left
          refine ⟨1 - s, s - t, t, by linarith, by linarith, ht0, by ring, ?_⟩
          ext i
          have hi := congrArg (fun z : R3 => z i) hPara
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination t * hi
        · right
          refine ⟨1 - t, s, t - s, by linarith, hs0, by linarith, by ring, ?_⟩
          ext i
          have hi := congrArg (fun z : R3 => z i) hPara
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination s * hi
    
    let cVec : Fin 8 → ℤ × ℤ × ℤ :=
      ![(0, -1, -1), (0, 1, -1), (0, 1, 1), (0, -1, 1),
        (1, -1, -1), (1, 1, -1), (1, 1, 1), (1, -1, 1)]
    have hcVec_inj : Function.Injective cVec := by decide
    let uIdxTris : List (Fin 8 × Fin 8 × Fin 8) :=
      [(4, 5, 6), (4, 6, 7),
       (0, 1, 5), (0, 5, 4),
       (1, 2, 6), (1, 6, 5),
       (2, 3, 7), (2, 7, 6),
       (3, 0, 4), (3, 4, 7)]
    have hIdxNodup : uIdxTris.Nodup := by decide
    let uIdxDir : List (Fin 8 × Fin 8) :=
      uIdxTris.flatMap fun q => [(q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)]
    have hIdxDirNodup : uIdxDir.Nodup := by decide
    let triMask : Fin 8 × Fin 8 × Fin 8 → List Bool := fun q =>
      List.ofFn fun x : Fin 8 => decide (x = q.1 ∨ x = q.2.1 ∨ x = q.2.2)
    have hMaskNodup : (uIdxTris.map triMask).Nodup := by decide
    have hIdxBdry : uIdxDir.filter (fun e => decide ((e.2, e.1) ∉ uIdxDir)) =
        [(0, 1), (1, 2), (2, 3), (3, 0)] := by decide
    let faceZeroB : Fin 5 → Fin 8 → Bool := fun f v =>
      match f.val with
      | 0 => decide ((cVec v).1 = 1)
      | 1 => decide ((cVec v).2.2 = -1)
      | 2 => decide ((cVec v).2.1 = 1)
      | 3 => decide ((cVec v).2.2 = 1)
      | _ => decide ((cVec v).2.1 = -1)
    have hTriOnFace : ∀ k : Fin 10,
        let q := uIdxTris[k.val]'k.isLt
        let f : Fin 5 := ⟨k.val / 2, by omega⟩
        faceZeroB f q.1 = true ∧ faceZeroB f q.2.1 = true ∧ faceZeroB f q.2.2 = true := by
      decide
    let bothVerts : Fin 5 → Fin 5 → List (Fin 8) := fun f₁ f₂ =>
      (List.finRange 8).filter (fun v => faceZeroB f₁ v && faceZeroB f₂ v)
    have hBothLen : ∀ f₁ f₂ : Fin 5, f₁ ≠ f₂ → (bothVerts f₁ f₂).length ≤ 2 := by
      decide
    have hCrossFaces : ∀ f₁ f₂ : Fin 5, f₁ ≠ f₂ →
        (∀ v : Fin 8, ¬ (faceZeroB f₁ v = true ∧ faceZeroB f₂ v = true)) ∨
        (∃ a b : Fin 8, a ≠ b ∧ ∀ v : Fin 8,
          (faceZeroB f₁ v = true ∧ faceZeroB f₂ v = true) → (v = a ∨ v = b)) := by
      intro f₁ f₂ hf_ne
      have hmem_both : ∀ v : Fin 8,
          (faceZeroB f₁ v = true ∧ faceZeroB f₂ v = true) ↔ v ∈ bothVerts f₁ f₂ := by
        intro v
        simp [bothVerts, List.mem_filter, List.mem_finRange]
      have hnd : (bothVerts f₁ f₂).Nodup := (List.nodup_finRange 8).filter _
      have hlen := hBothLen f₁ f₂ hf_ne
      match hb : bothVerts f₁ f₂ with
      | [] =>
        left
        intro v hv
        have := (hmem_both v).mp hv
        rw [hb] at this
        exact List.not_mem_nil this
      | [a] =>
        right
        refine ⟨a, if a = 0 then 1 else 0, ?_, ?_⟩
        · split_ifs with ha
          · rw [ha]; decide
          · exact ha
        · intro v hv
          have := (hmem_both v).mp hv
          rw [hb, List.mem_singleton] at this
          exact Or.inl this
      | [a, b] =>
        right
        rw [hb, List.nodup_cons, List.mem_singleton] at hnd
        refine ⟨a, b, hnd.1, ?_⟩
        intro v hv
        have := (hmem_both v).mp hv
        simpa [hb] using this
      | _ :: _ :: _ :: _ =>
        rw [hb] at hlen
        simp at hlen
    classical
    have r3_ext : ∀ {x y : R3}, (∀ i : Fin 3, x i = y i) → x = y := fun h => by ext i; exact h i
    have mkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun _ _ _ => rfl
    have mkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun _ _ _ => rfl
    have mkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun _ _ _ => rfl
    let uVert : Fin 8 → R3 :=
      ![BraidClosure.mkR3 0 ((0 : ℝ) - 1) ((0 : ℝ) - 1),
        BraidClosure.mkR3 0 ((0 : ℝ) + 1) ((0 : ℝ) - 1),
        BraidClosure.mkR3 0 ((0 : ℝ) + 1) ((0 : ℝ) + 1),
        BraidClosure.mkR3 0 ((0 : ℝ) - 1) ((0 : ℝ) + 1),
        BraidClosure.mkR3 1 ((0 : ℝ) - 1) ((0 : ℝ) - 1),
        BraidClosure.mkR3 1 ((0 : ℝ) + 1) ((0 : ℝ) - 1),
        BraidClosure.mkR3 1 ((0 : ℝ) + 1) ((0 : ℝ) + 1),
        BraidClosure.mkR3 1 ((0 : ℝ) - 1) ((0 : ℝ) + 1)]
    have huVert_coords : ∀ k : Fin 8,
        uVert k 0 = ((cVec k).1 : ℝ) ∧
        uVert k 1 = ((cVec k).2.1 : ℝ) ∧
        uVert k 2 = ((cVec k).2.2 : ℝ) := by
      intro k; fin_cases k <;> simp [uVert, cVec, mkR3_0, mkR3_1, mkR3_2]
    have huV0 : uVert 0 0 = 0 ∧ uVert 0 1 = -1 ∧ uVert 0 2 = -1 := by simpa [cVec] using huVert_coords 0
    have huV1 : uVert 1 0 = 0 ∧ uVert 1 1 = 1 ∧ uVert 1 2 = -1 := by simpa [cVec] using huVert_coords 1
    have huV2 : uVert 2 0 = 0 ∧ uVert 2 1 = 1 ∧ uVert 2 2 = 1 := by simpa [cVec] using huVert_coords 2
    have huV3 : uVert 3 0 = 0 ∧ uVert 3 1 = -1 ∧ uVert 3 2 = 1 := by simpa [cVec] using huVert_coords 3
    have huV4 : uVert 4 0 = 1 ∧ uVert 4 1 = -1 ∧ uVert 4 2 = -1 := by simpa [cVec] using huVert_coords 4
    have huV5 : uVert 5 0 = 1 ∧ uVert 5 1 = 1 ∧ uVert 5 2 = -1 := by simpa [cVec] using huVert_coords 5
    have huV6 : uVert 6 0 = 1 ∧ uVert 6 1 = 1 ∧ uVert 6 2 = 1 := by simpa [cVec] using huVert_coords 6
    have huV7 : uVert 7 0 = 1 ∧ uVert 7 1 = -1 ∧ uVert 7 2 = 1 := by simpa [cVec] using huVert_coords 7
    have huVert_inj : Function.Injective uVert := by
      intro i j hij
      apply hcVec_inj
      have h0 : ((cVec i).1 : ℝ) = ((cVec j).1 : ℝ) := by
        rw [← (huVert_coords i).1, ← (huVert_coords j).1, hij]
      have h1 : ((cVec i).2.1 : ℝ) = ((cVec j).2.1 : ℝ) := by
        rw [← (huVert_coords i).2.1, ← (huVert_coords j).2.1, hij]
      have h2 : ((cVec i).2.2 : ℝ) = ((cVec j).2.2 : ℝ) := by
        rw [← (huVert_coords i).2.2, ← (huVert_coords j).2.2, hij]
      exact Prod.ext (Int.cast_injective h0)
        (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2))
    let mapUV : Fin 8 × Fin 8 × Fin 8 → AnnTri3 := fun q => (uVert q.1, uVert q.2.1, uVert q.2.2)
    have hMapUV_inj : Function.Injective mapUV := by
      rintro ⟨a₁, b₁, c₁'⟩ ⟨a₂, b₂, c₂'⟩ h
      simp only [mapUV, Prod.mk.injEq] at h
      exact Prod.ext (huVert_inj h.1) (Prod.ext (huVert_inj h.2.1) (huVert_inj h.2.2))
    let U_cup : List AnnTri3 := caps_boxCupTris 0 1 (0, 0) 1
    have hU_eq_map : U_cup = uIdxTris.map mapUV := rfl
    let mapUEdge : Fin 8 × Fin 8 → R3 × R3 := fun e => (uVert e.1, uVert e.2)
    have hMapUEdge_inj : Function.Injective mapUEdge := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [mapUEdge, Prod.mk.injEq] at h
      exact Prod.ext (huVert_inj h.1) (huVert_inj h.2)
    have hUDirEq : annDirEdges U_cup = uIdxDir.map mapUEdge := by
      rw [hU_eq_map]; rfl
    have hUBdryEdges : annBdryEdges U_cup =
        [(uVert 0, uVert 1), (uVert 1, uVert 2), (uVert 2, uVert 3), (uVert 3, uVert 0)] := by
      have hSwapIff : ∀ e : Fin 8 × Fin 8,
          (uVert e.2, uVert e.1) ∈ annDirEdges U_cup ↔ (e.2, e.1) ∈ uIdxDir := by
        intro e; rw [hUDirEq]
        change mapUEdge (e.2, e.1) ∈ uIdxDir.map mapUEdge ↔ (e.2, e.1) ∈ uIdxDir
        exact List.mem_map_of_injective hMapUEdge_inj
      have hFilt : annBdryEdges U_cup =
          (uIdxDir.filter (fun e => decide ((e.2, e.1) ∉ uIdxDir))).map mapUEdge := by
        unfold annBdryEdges
        rw [hUDirEq, List.filter_map]
        congr 1
        apply List.filter_congr
        intro e _
        simp only [Function.comp_apply, mapUEdge, decide_eq_decide]
        rw [← hUDirEq]
        exact not_congr (hSwapIff e)
      rw [hFilt, hIdxBdry]
      rfl
    have hFaceCr : ∀ q ∈ ([(4, 5, 6), (0, 1, 5), (1, 2, 6), (2, 3, 7), (3, 0, 4)] :
        List (Fin 8 × Fin 8 × Fin 8)),
        crossR3 (uVert q.2.1 - uVert q.1) (uVert q.2.2 - uVert q.1) ≠ 0 := by
      intro q hq h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have := congrArg (fun z : R3 => z 0) h0
        simp only [crossR3, mkR3_0, PiLp.sub_apply, PiLp.zero_apply, huV4, huV5, huV6] at this
        norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV0, huV1, huV5] at this
        norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV1, huV2, huV6] at this
        norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV2, huV3, huV7] at this
        norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV3, huV0, huV4] at this
        norm_num at this
    have hUNonCol : ∀ t ∈ U_cup, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      rw [hU_eq_map]
      intro t ht
      rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
      refine (not_collinear_iff_crossR3_ne_zero _ _ _).mpr ?_
      simp only [uIdxTris, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h0
      · have := congrArg (fun z : R3 => z 0) h0
        simp only [crossR3, mapUV, mkR3_0, PiLp.sub_apply, PiLp.zero_apply, huV4, huV5, huV6] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 0) h0
        simp only [crossR3, mapUV, mkR3_0, PiLp.sub_apply, PiLp.zero_apply, huV4, huV6, huV7] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mapUV, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV0, huV1, huV5] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mapUV, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV0, huV5, huV4] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mapUV, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV1, huV2, huV6] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mapUV, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV1, huV6, huV5] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mapUV, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV2, huV3, huV7] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 2) h0
        simp only [crossR3, mapUV, mkR3_2, PiLp.sub_apply, PiLp.zero_apply, huV2, huV7, huV6] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mapUV, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV3, huV0, huV4] at this; norm_num at this
      · have := congrArg (fun z : R3 => z 1) h0
        simp only [crossR3, mapUV, mkR3_1, PiLp.sub_apply, PiLp.zero_apply, huV3, huV4, huV7] at this; norm_num at this
    let faceN : Fin 5 → R3 :=
      ![BraidClosure.mkR3 (-1) 0 0,
        BraidClosure.mkR3 0 0 1,
        BraidClosure.mkR3 0 (-1) 0,
        BraidClosure.mkR3 0 0 (-1),
        BraidClosure.mkR3 0 1 0]
    let faceC : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    have hFaceEval : ∀ (f : Fin 5) (v : Fin 8),
        0 ≤ inner ℝ (faceN f) (uVert v) + faceC f ∧
        (inner ℝ (faceN f) (uVert v) + faceC f = 0 ↔ faceZeroB f v = true) := by
      intro f v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      rw [(huVert_coords v).1, (huVert_coords v).2.1, (huVert_coords v).2.2]
      fin_cases f <;> fin_cases v <;>
        simp [faceN, faceC, faceZeroB, cVec, mkR3_0, mkR3_1, mkR3_2]
    have hParaFaces : ∀ f : Fin 5,
        let qA := uIdxTris[2 * f.val]'(by have := f.isLt; simp [uIdxTris]; omega)
        let qB := uIdxTris[2 * f.val + 1]'(by have := f.isLt; simp [uIdxTris]; omega)
        uVert qA.1 = uVert qB.1 ∧ uVert qA.2.2 = uVert qB.2.1 ∧
        uVert qA.1 + uVert qA.2.2 = uVert qA.2.1 + uVert qB.2.2 ∧
        crossR3 (uVert qA.2.1 - uVert qA.1) (uVert qA.2.2 - uVert qA.1) ≠ 0 := by
      intro f
      fin_cases f
      · refine ⟨rfl, rfl, ?_, hFaceCr (4, 5, 6) (by simp)⟩
        change uVert 4 + uVert 6 = uVert 5 + uVert 7
        apply r3_ext; intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, huV4, huV5, huV6, huV7] <;> norm_num
      · refine ⟨rfl, rfl, ?_, hFaceCr (0, 1, 5) (by simp)⟩
        change uVert 0 + uVert 5 = uVert 1 + uVert 4
        apply r3_ext; intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, huV0, huV1, huV5, huV4] <;> norm_num
      · refine ⟨rfl, rfl, ?_, hFaceCr (1, 2, 6) (by simp)⟩
        change uVert 1 + uVert 6 = uVert 2 + uVert 5
        apply r3_ext; intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, huV1, huV2, huV6, huV5] <;> norm_num
      · refine ⟨rfl, rfl, ?_, hFaceCr (2, 3, 7) (by simp)⟩
        change uVert 2 + uVert 7 = uVert 3 + uVert 6
        apply r3_ext; intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, huV2, huV3, huV7, huV6] <;> norm_num
      · refine ⟨rfl, rfl, ?_, hFaceCr (3, 0, 4) (by simp)⟩
        change uVert 3 + uVert 4 = uVert 0 + uVert 7
        apply r3_ext; intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, huV3, huV0, huV4, huV7] <;> norm_num
    have hUHullInter : ∀ t₁ ∈ U_cup, ∀ t₂ ∈ U_cup,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      rw [hU_eq_map]
      intro t₁ ht₁ t₂ ht₂
      obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
      simp only [List.length_map] at hk₁ hk₂
      have hk₁_10 : k₁ < 10 := hk₁
      have hk₂_10 : k₂ < 10 := hk₂
      simp only [List.getElem_map]
      by_cases hkeq : k₁ = k₂
      · subst hkeq
        simp [annTriSet]
      · by_cases hfeq : k₁ / 2 = k₂ / 2
        · let f : Fin 5 := ⟨k₁ / 2, by omega⟩
          obtain ⟨he1, he2, hP, hC⟩ := hParaFaces f
          have hf_val : f.val = k₁ / 2 := rfl
          have hCases : (k₁ = 2 * f.val ∧ k₂ = 2 * f.val + 1) ∨
              (k₁ = 2 * f.val + 1 ∧ k₂ = 2 * f.val) := by omega
          rcases hCases with ⟨hk1_e, hk2_e⟩ | ⟨hk1_e, hk2_e⟩
          · simp only [hk1_e, hk2_e, mapUV]
            rw [← he1, ← he2]
            exact parallelogram_tris_conf _ _ _ _ hP hC
          · simp only [hk1_e, hk2_e, mapUV]
            rw [← he1, ← he2, Set.inter_comm,
                parallelogram_tris_conf _ _ _ _ hP hC, Set.inter_comm]
        · let i₁ : Fin 10 := ⟨k₁, hk₁⟩
          let i₂ : Fin 10 := ⟨k₂, hk₂⟩
          let f₁ : Fin 5 := ⟨k₁ / 2, by omega⟩
          let f₂ : Fin 5 := ⟨k₂ / 2, by omega⟩
          have hf_ne : f₁ ≠ f₂ := fun h => hfeq (congrArg Fin.val h)
          let q₁ := uIdxTris[k₁]'hk₁
          let q₂ := uIdxTris[k₂]'hk₂
          let T₁ : AnnTri3 := mapUV q₁
          let T₂ : AnnTri3 := mapUV q₂
          change annTriSet T₁ ∩ annTriSet T₂ =
            convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ {T₂.1, T₂.2.1, T₂.2.2})
          let Z₁ : Set R3 := {x : R3 | inner ℝ (faceN f₁) x + faceC f₁ = 0}
          let Z₂ : Set R3 := {x : R3 | inner ℝ (faceN f₂) x + faceC f₂ = 0}
          have hT₁_on_Z₁ : ∀ x ∈ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3), x ∈ Z₁ := by
            have hB := hTriOnFace i₁
            rintro x (rfl | rfl | rfl)
            · exact (hFaceEval f₁ q₁.1).2.mpr hB.1
            · exact (hFaceEval f₁ q₁.2.1).2.mpr hB.2.1
            · exact (hFaceEval f₁ q₁.2.2).2.mpr hB.2.2
          have hT₂_on_Z₂ : ∀ x ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3), x ∈ Z₂ := by
            have hB := hTriOnFace i₂
            rintro x (rfl | rfl | rfl)
            · exact (hFaceEval f₂ q₂.1).2.mpr hB.1
            · exact (hFaceEval f₂ q₂.2.1).2.mpr hB.2.1
            · exact (hFaceEval f₂ q₂.2.2).2.mpr hB.2.2
          have hHull₁_Z₁ : annTriSet T₁ ⊆ Z₁ := by
            refine convexHull_min (t := Z₁) hT₁_on_Z₁ ?_
            intro x hx y hy α β _ _ hαβ
            change inner ℝ (faceN f₁) x + faceC f₁ = 0 at hx
            change inner ℝ (faceN f₁) y + faceC f₁ = 0 at hy
            change inner ℝ (faceN f₁) (α • x + β • y) + faceC f₁ = 0
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            linear_combination α * hx + β * hy - faceC f₁ * hαβ
          have hHull₂_Z₂ : annTriSet T₂ ⊆ Z₂ := by
            refine convexHull_min (t := Z₂) hT₂_on_Z₂ ?_
            intro x hx y hy α β _ _ hαβ
            change inner ℝ (faceN f₂) x + faceC f₂ = 0 at hx
            change inner ℝ (faceN f₂) y + faceC f₂ = 0 at hy
            change inner ℝ (faceN f₂) (α • x + β • y) + faceC f₂ = 0
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            linear_combination α * hx + β * hy - faceC f₂ * hαβ
          have hRew : annTriSet T₁ ∩ annTriSet T₂ =
              (annTriSet T₁ ∩ Z₂) ∩ (annTriSet T₂ ∩ Z₁) := by
            ext x
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hHull₂_Z₂ h2⟩, ⟨h2, hHull₁_Z₁ h1⟩⟩,
              fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩⟩
          rw [hRew,
              exposed_zero_inter_tri T₁ (faceN f₂) (faceC f₂)
                (hFaceEval f₂ q₁.1).1 (hFaceEval f₂ q₁.2.1).1 (hFaceEval f₂ q₁.2.2).1,
              exposed_zero_inter_tri T₂ (faceN f₁) (faceC f₁)
                (hFaceEval f₁ q₂.1).1 (hFaceEval f₁ q₂.2.1).1 (hFaceEval f₁ q₂.2.2).1]
          let A₁ : Set R3 := ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ Z₂
          let A₂ : Set R3 := ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∩ Z₁
          have hA_inter : A₁ ∩ A₂ = ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ {T₂.1, T₂.2.1, T₂.2.2} := by
            ext z
            exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨h1, hT₂_on_Z₂ z h2⟩, ⟨h2, hT₁_on_Z₁ z h1⟩⟩⟩
          have hMemBoth : ∀ z ∈ A₁ ∪ A₂, ∃ v : Fin 8, z = uVert v ∧
              faceZeroB f₁ v = true ∧ faceZeroB f₂ v = true := by
            rintro z (⟨hz1, hz2⟩ | ⟨hz2, hz1⟩)
            · have hz1' := hT₁_on_Z₁ z hz1
              rcases hz1 with rfl | rfl | rfl
              · exact ⟨q₁.1, rfl, (hFaceEval f₁ q₁.1).2.mp hz1', (hFaceEval f₂ q₁.1).2.mp hz2⟩
              · exact ⟨q₁.2.1, rfl, (hFaceEval f₁ q₁.2.1).2.mp hz1', (hFaceEval f₂ q₁.2.1).2.mp hz2⟩
              · exact ⟨q₁.2.2, rfl, (hFaceEval f₁ q₁.2.2).2.mp hz1', (hFaceEval f₂ q₁.2.2).2.mp hz2⟩
            · have hz2' := hT₂_on_Z₂ z hz2
              rcases hz2 with rfl | rfl | rfl
              · exact ⟨q₂.1, rfl, (hFaceEval f₁ q₂.1).2.mp hz1, (hFaceEval f₂ q₂.1).2.mp hz2'⟩
              · exact ⟨q₂.2.1, rfl, (hFaceEval f₁ q₂.2.1).2.mp hz1, (hFaceEval f₂ q₂.2.1).2.mp hz2'⟩
              · exact ⟨q₂.2.2, rfl, (hFaceEval f₁ q₂.2.2).2.mp hz1, (hFaceEval f₂ q₂.2.2).2.mp hz2'⟩
          rcases hCrossFaces f₁ f₂ hf_ne with hDisjF | ⟨va, vb, hvab, hEdgeF⟩
          · have hA₁_emp : A₁ = ∅ := by
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              intro hz
              obtain ⟨v, _, hb1, hb2⟩ := hMemBoth z (Or.inl hz)
              exact hDisjF v ⟨hb1, hb2⟩
            have hInter_emp : ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ {T₂.1, T₂.2.1, T₂.2.2} = ∅ := by
              rw [← hA_inter, hA₁_emp, Set.empty_inter]
            change convexHull ℝ A₁ ∩ convexHull ℝ A₂ = _
            rw [hA₁_emp, hInter_emp, convexHull_empty, Set.empty_inter]
          · change convexHull ℝ A₁ ∩ convexHull ℝ A₂ = _
            rw [two_pt_hull_inter (uVert va) (uVert vb) (fun h => hvab (huVert_inj h)) A₁ A₂ ?_ ?_,
                hA_inter]
            · intro z hz
              obtain ⟨v, rfl, hb1, hb2⟩ := hMemBoth z (Or.inl hz)
              rcases hEdgeF v ⟨hb1, hb2⟩ with rfl | rfl <;> simp
            · intro z hz
              obtain ⟨v, rfl, hb1, hb2⟩ := hMemBoth z (Or.inr hz)
              rcases hEdgeF v ⟨hb1, hb2⟩ with rfl | rfl <;> simp
    have hUConf : caps_IsConfSurf2 U_cup := by
      refine ⟨?_, ?_, hUNonCol, ?_, hUHullInter⟩
      · rw [hU_eq_map]; exact hIdxNodup.map hMapUV_inj
      · rw [hUDirEq]; exact hIdxDirNodup.map hMapUEdge_inj
      · rw [hU_eq_map]
        intro t₁ ht₁ t₂ ht₂ hne hSetEq
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
        simp only [List.length_map, List.getElem_map] at hk₁ hk₂ hne hSetEq
        have hk_ne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
        have hMaskEq : (uIdxTris.map triMask)[k₁]'(by simpa using hk₁) =
            (uIdxTris.map triMask)[k₂]'(by simpa using hk₂) := by
          simp only [List.getElem_map, triMask]
          congr 1
          funext x
          simp only [decide_eq_decide]
          have hMem : uVert x ∈ ({uVert (uIdxTris[k₁]'hk₁).1, uVert (uIdxTris[k₁]'hk₁).2.1,
              uVert (uIdxTris[k₁]'hk₁).2.2} : Set R3) ↔
            uVert x ∈ ({uVert (uIdxTris[k₂]'hk₂).1, uVert (uIdxTris[k₂]'hk₂).2.1,
              uVert (uIdxTris[k₂]'hk₂).2.2} : Set R3) := by
            rw [hSetEq]
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, huVert_inj.eq_iff] using hMem
        exact hk_ne ((List.Nodup.getElem_inj_iff hMaskNodup).mp hMaskEq)
    
    have hUSurf : annSurfCarrier U_cup =
        {v : R3 | (0 ≤ v 0 ∧ v 0 ≤ 1 ∧ max (|v 1|) (|v 2|) = 1) ∨
          (v 0 = 1 ∧ max (|v 1|) (|v 2|) ≤ 1)} := by
      have hGroup : annSurfCarrier U_cup =
          (annTriSet (uVert 4, uVert 5, uVert 6) ∪ annTriSet (uVert 4, uVert 6, uVert 7)) ∪
          (annTriSet (uVert 0, uVert 1, uVert 5) ∪ annTriSet (uVert 0, uVert 5, uVert 4)) ∪
          (annTriSet (uVert 1, uVert 2, uVert 6) ∪ annTriSet (uVert 1, uVert 6, uVert 5)) ∪
          (annTriSet (uVert 2, uVert 3, uVert 7) ∪ annTriSet (uVert 2, uVert 7, uVert 6)) ∪
          (annTriSet (uVert 3, uVert 0, uVert 4) ∪ annTriSet (uVert 3, uVert 4, uVert 7)) := by
        ext v
        rw [hU_eq_map]
        simp only [annSurfCarrier, uIdxTris, List.map_cons, List.map_nil, mapUV,
          List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      rw [hGroup,
          parallelogram_tris_union (uVert 4) (uVert 5) (uVert 6) (uVert 7) (hParaFaces 0).2.2.1,
          parallelogram_tris_union (uVert 0) (uVert 1) (uVert 5) (uVert 4) (hParaFaces 1).2.2.1,
          parallelogram_tris_union (uVert 1) (uVert 2) (uVert 6) (uVert 5) (hParaFaces 2).2.2.1,
          parallelogram_tris_union (uVert 2) (uVert 3) (uVert 7) (uVert 6) (hParaFaces 3).2.2.1,
          parallelogram_tris_union (uVert 3) (uVert 0) (uVert 4) (uVert 7) (hParaFaces 4).2.2.1]
      ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ((((⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ | ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩) |
                   ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩) | ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩) |
                  ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩)
        · right
          have hv0 : (uVert 4 + s • (uVert 5 - uVert 4) + t • (uVert 7 - uVert 4)) 0 = 1 := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV4, huV5, huV7]; ring
          have hv1 : (uVert 4 + s • (uVert 5 - uVert 4) + t • (uVert 7 - uVert 4)) 1 = -1 + 2 * s := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV4, huV5, huV7]; ring
          have hv2 : (uVert 4 + s • (uVert 5 - uVert 4) + t • (uVert 7 - uVert 4)) 2 = -1 + 2 * t := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV4, huV5, huV7]; ring
          refine ⟨hv0, max_le ?_ ?_⟩
          · rw [hv1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · rw [hv2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · left
          have hv0 : (uVert 0 + s • (uVert 1 - uVert 0) + t • (uVert 4 - uVert 0)) 0 = t := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1, huV4]; ring
          have hv1 : (uVert 0 + s • (uVert 1 - uVert 0) + t • (uVert 4 - uVert 0)) 1 = -1 + 2 * s := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1, huV4]; ring
          have hv2 : (uVert 0 + s • (uVert 1 - uVert 0) + t • (uVert 4 - uVert 0)) 2 = -1 := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1, huV4]; ring
          refine ⟨by rw [hv0]; exact ht0, by rw [hv0]; exact ht1, ?_⟩
          rw [hv1, hv2, show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · left
          have hv0 : (uVert 1 + s • (uVert 2 - uVert 1) + t • (uVert 5 - uVert 1)) 0 = t := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2, huV5]; ring
          have hv1 : (uVert 1 + s • (uVert 2 - uVert 1) + t • (uVert 5 - uVert 1)) 1 = 1 := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2, huV5]; ring
          have hv2 : (uVert 1 + s • (uVert 2 - uVert 1) + t • (uVert 5 - uVert 1)) 2 = -1 + 2 * s := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2, huV5]; ring
          refine ⟨by rw [hv0]; exact ht0, by rw [hv0]; exact ht1, ?_⟩
          rw [hv1, hv2, show |(1 : ℝ)| = 1 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · left
          have hv0 : (uVert 2 + s • (uVert 3 - uVert 2) + t • (uVert 6 - uVert 2)) 0 = t := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3, huV6]; ring
          have hv1 : (uVert 2 + s • (uVert 3 - uVert 2) + t • (uVert 6 - uVert 2)) 1 = 1 - 2 * s := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3, huV6]; ring
          have hv2 : (uVert 2 + s • (uVert 3 - uVert 2) + t • (uVert 6 - uVert 2)) 2 = 1 := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3, huV6]; ring
          refine ⟨by rw [hv0]; exact ht0, by rw [hv0]; exact ht1, ?_⟩
          rw [hv1, hv2, show |(1 : ℝ)| = 1 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · left
          have hv0 : (uVert 3 + s • (uVert 0 - uVert 3) + t • (uVert 7 - uVert 3)) 0 = t := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0, huV7]; ring
          have hv1 : (uVert 3 + s • (uVert 0 - uVert 3) + t • (uVert 7 - uVert 3)) 1 = -1 := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0, huV7]; ring
          have hv2 : (uVert 3 + s • (uVert 0 - uVert 3) + t • (uVert 7 - uVert 3)) 2 = 1 - 2 * s := by
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0, huV7]; ring
          refine ⟨by rw [hv0]; exact ht0, by rw [hv0]; exact ht1, ?_⟩
          rw [hv1, hv2, show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rintro (⟨hv0a, hv0b, hmax⟩ | ⟨hv0, hmax⟩)
        · have h1le : |v 1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
          have h2le : |v 2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
          rcases abs_le.mp h1le with ⟨hv1a, hv1b⟩
          rcases abs_le.mp h2le with ⟨hv2a, hv2b⟩
          rcases max_choice (|v 1|) (|v 2|) with hm1 | hm2
          · rw [hm1] at hmax
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hv1 | hv1
            · left; left; right
              refine ⟨(v 2 + 1) / 2, v 0, by linarith, by linarith, hv0a, hv0b, ?_⟩
              apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2, huV5, hv1]; ring)
            · right
              refine ⟨(1 - v 2) / 2, v 0, by linarith, by linarith, hv0a, hv0b, ?_⟩
              apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0, huV7, hv1]; ring)
          · rw [hm2] at hmax
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hv2 | hv2
            · left; right
              refine ⟨(1 - v 1) / 2, v 0, by linarith, by linarith, hv0a, hv0b, ?_⟩
              apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3, huV6, hv2]; ring)
            · left; left; left; right
              refine ⟨(v 1 + 1) / 2, v 0, by linarith, by linarith, hv0a, hv0b, ?_⟩
              apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1, huV4, hv2]; ring)
        · left; left; left; left
          have h1le : |v 1| ≤ 1 := le_trans (le_max_left _ _) hmax
          have h2le : |v 2| ≤ 1 := le_trans (le_max_right _ _) hmax
          rcases abs_le.mp h1le with ⟨hv1a, hv1b⟩
          rcases abs_le.mp h2le with ⟨hv2a, hv2b⟩
          refine ⟨(v 1 + 1) / 2, (v 2 + 1) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huV4, huV5, huV7, hv0]; ring)
    have hUBdry : annBdryCarrier U_cup = {v : R3 | v 0 = 0 ∧ max (|v 1|) (|v 2|) = 1} := by
      ext v
      simp only [annBdryCarrier, hUBdryEdges, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left, segment_eq_image, Set.mem_image, Set.mem_Icc,
        Set.mem_ofPred_eq]
      constructor
      · rintro (⟨θ, ⟨h0, h1⟩, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl⟩)
        · refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1]; ring, ?_⟩
          have hv1 : ((1 - θ) • uVert 0 + θ • uVert 1) 1 = -1 + 2 * θ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1]; ring
          have hv2 : ((1 - θ) • uVert 0 + θ • uVert 1) 2 = -1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1]; ring
          rw [hv1, hv2, show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2]; ring, ?_⟩
          have hv1 : ((1 - θ) • uVert 1 + θ • uVert 2) 1 = 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2]; ring
          have hv2 : ((1 - θ) • uVert 1 + θ • uVert 2) 2 = -1 + 2 * θ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2]; ring
          rw [hv1, hv2, show |(1 : ℝ)| = 1 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3]; ring, ?_⟩
          have hv1 : ((1 - θ) • uVert 2 + θ • uVert 3) 1 = 1 - 2 * θ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3]; ring
          have hv2 : ((1 - θ) • uVert 2 + θ • uVert 3) 2 = 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3]; ring
          rw [hv1, hv2, show |(1 : ℝ)| = 1 by norm_num]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0]; ring, ?_⟩
          have hv1 : ((1 - θ) • uVert 3 + θ • uVert 0) 1 = -1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0]; ring
          have hv2 : ((1 - θ) • uVert 3 + θ • uVert 0) 2 = 1 - 2 * θ := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0]; ring
          rw [hv1, hv2, show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rintro ⟨hv0, hmax⟩
        have h1le : |v 1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
        have h2le : |v 2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
        rcases abs_le.mp h1le with ⟨hv1a, hv1b⟩
        rcases abs_le.mp h2le with ⟨hv2a, hv2b⟩
        rcases max_choice (|v 1|) (|v 2|) with hm1 | hm2
        · rw [hm1] at hmax
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hv1 | hv1
          · right; left
            refine ⟨(v 2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV1, huV2, hv0, hv1]; ring)
          · right; right; right
            refine ⟨(1 - v 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV3, huV0, hv0, hv1]; ring)
        · rw [hm2] at hmax
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hv2 | hv2
          · right; right; left
            refine ⟨(1 - v 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV2, huV3, hv0, hv2]; ring)
          · left
            refine ⟨(v 1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huV0, huV1, hv0, hv2]; ring)
    
    have hPushCup : ∀ (x_rim x_cap : ℝ), x_rim ≠ x_cap →
        let T := caps_boxCupTris x_rim x_cap p r₀
        T ≠ [] ∧
        caps_IsConfSurf2 T ∧
        annSurfCarrier T =
          {u : R3 | (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ u 0 = x_rim + (x_cap - x_rim) * θ) ∧
            max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} ∪
          {u : R3 | u 0 = x_cap ∧ max (|u 1 - p.1|) (|u 2 - p.2|) ≤ r₀} ∧
        annBdryCarrier T =
          {u : R3 | u 0 = x_rim ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
      intro x_rim x_cap hx_ne
      let dx : ℝ := x_cap - x_rim
      have hdx : dx ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      let L_lin : R3 →ₗ[ℝ] R3 := {
        toFun := fun v => BraidClosure.mkR3 (dx * v 0) (r₀ * v 1) (r₀ * v 2)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [mkR3_0, mkR3_1, mkR3_2] <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp [mkR3_0, mkR3_1, mkR3_2] <;> ring
      }
      let Φ : R3 →ᵃ[ℝ] R3 :=
        L_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 x_rim p.1 p.2)
      let Φ_inv : R3 → R3 := fun u =>
        BraidClosure.mkR3 ((u 0 - x_rim) / dx) ((u 1 - p.1) / r₀) ((u 2 - p.2) / r₀)
      have hΦ_coords : ∀ v : R3,
          (Φ v) 0 = dx * v 0 + x_rim ∧ (Φ v) 1 = r₀ * v 1 + p.1 ∧ (Φ v) 2 = r₀ * v 2 + p.2 := by
        intro v
        simp [Φ, L_lin, mkR3_0, mkR3_1, mkR3_2]
      have hLeft : ∀ v : R3, Φ_inv (Φ v) = v := by
        intro v; apply r3_ext; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Φ_inv, mkR3_0, mkR3_1, mkR3_2,
            (hΦ_coords v).1, (hΦ_coords v).2.1, (hΦ_coords v).2.2]
        · field_simp [hdx]; ring
        · field_simp [hr₀_ne]; ring
        · field_simp [hr₀_ne]; ring
      have hRight : ∀ u : R3, Φ (Φ_inv u) = u := by
        intro u; apply r3_ext; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            (hΦ_coords (Φ_inv u)).1, (hΦ_coords (Φ_inv u)).2.1, (hΦ_coords (Φ_inv u)).2.2,
            Φ_inv, mkR3_0, mkR3_1, mkR3_2]
        · rw [mul_div_cancel₀ _ hdx]; ring
        · rw [mul_div_cancel₀ _ hr₀_ne]; ring
        · rw [mul_div_cancel₀ _ hr₀_ne]; ring
      have hInj_Φ : Function.Injective Φ := Function.LeftInverse.injective hLeft
      have hMapCup : caps_boxCupTris x_rim x_cap p r₀ =
          U_cup.map (fun t => (Φ t.1, Φ t.2.1, Φ t.2.2)) := by
        have hA00 : BraidClosure.mkR3 x_rim (p.1 - r₀) (p.2 - r₀) = Φ (uVert 0) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV0, dx]; ring)
        have hA10 : BraidClosure.mkR3 x_rim (p.1 + r₀) (p.2 - r₀) = Φ (uVert 1) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV1, dx]; ring)
        have hA11 : BraidClosure.mkR3 x_rim (p.1 + r₀) (p.2 + r₀) = Φ (uVert 2) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV2, dx]; ring)
        have hA01 : BraidClosure.mkR3 x_rim (p.1 - r₀) (p.2 + r₀) = Φ (uVert 3) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV3, dx]; ring)
        have hB00 : BraidClosure.mkR3 x_cap (p.1 - r₀) (p.2 - r₀) = Φ (uVert 4) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV4, dx]; ring)
        have hB10 : BraidClosure.mkR3 x_cap (p.1 + r₀) (p.2 - r₀) = Φ (uVert 5) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV5, dx]; ring)
        have hB11 : BraidClosure.mkR3 x_cap (p.1 + r₀) (p.2 + r₀) = Φ (uVert 6) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV6, dx]; ring)
        have hB01 : BraidClosure.mkR3 x_cap (p.1 - r₀) (p.2 + r₀) = Φ (uVert 7) := by
          apply r3_ext; intro i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkR3_0, mkR3_1, mkR3_2, (hΦ_coords _).1, (hΦ_coords _).2.1, (hΦ_coords _).2.2, huV7, dx]; ring)
        rw [hU_eq_map]
        dsimp only [caps_boxCupTris, uIdxTris, List.map_cons, List.map_nil, mapUV]
        rw [hA00, hA10, hA11, hA01, hB00, hB10, hB11, hB01]
        rfl
      have hSub_triv : annSurfCarrier U_cup ⊆ {x : R3 | ∃ H ∈ ([[]] : List PolyCell3), x ∈ polyCellSet H} := by
        intro x _; exact ⟨[], by simp, fun q hq => False.elim (List.not_mem_nil hq)⟩
      have hSign_triv : ∀ τ ∈ U_cup, ∀ q ∈ ([[]] : List PolyCell3).flatten,
          (∀ x ∈ annTriSet τ, inner ℝ q.1 x ≤ q.2) ∨ (∀ x ∈ annTriSet τ, q.2 ≤ inner ℝ q.1 x) := by
        intro _ _ q hq; simp at hq
      have hAff_triv : ∀ H ∈ ([[]] : List PolyCell3), ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ A (polyCellSet H) :=
        fun _ _ => ⟨Φ, fun _ _ => rfl⟩
      obtain ⟨hNe, hConfT, hSurfT, hBdryT⟩ :=
        sign_def_conf_surf_pa_pushforward U_cup [[]] Φ (by simp [U_cup, caps_boxCupTris])
          hUConf hSub_triv hSign_triv hAff_triv hInj_Φ
      rw [← hMapCup] at hNe hConfT hSurfT hBdryT
      have hMaxScale : ∀ u : R3,
          max (|(Φ_inv u) 1|) (|(Φ_inv u) 2|) = max (|u 1 - p.1|) (|u 2 - p.2|) / r₀ := by
        intro u
        have h1 : |(Φ_inv u) 1| = |u 1 - p.1| / r₀ := by
          simp only [Φ_inv, mkR3_1, abs_div, abs_of_pos hr₀_pos]
        have h2 : |(Φ_inv u) 2| = |u 2 - p.2| / r₀ := by
          simp only [Φ_inv, mkR3_2, abs_div, abs_of_pos hr₀_pos]
        rw [h1, h2, ← max_div_div_right (le_of_lt hr₀_pos)]
      refine ⟨hNe, hConfT, ?_, ?_⟩
      · rw [hSurfT, hUSurf]
        ext u
        constructor
        · rintro ⟨v, (⟨hv0a, hv0b, hvm⟩ | ⟨hv0, hvm⟩), rfl⟩
          · left
            refine ⟨⟨v 0, hv0a, hv0b, by rw [(hΦ_coords v).1]; dsimp [dx]; ring⟩, ?_⟩
            have h1 : |(Φ v) 1 - p.1| = r₀ * |v 1| := by
              rw [(hΦ_coords v).2.1, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
            have h2 : |(Φ v) 2 - p.2| = r₀ * |v 2| := by
              rw [(hΦ_coords v).2.2, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
            rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hr₀_pos), hvm, mul_one]
          · right
            refine ⟨by rw [(hΦ_coords v).1, hv0]; dsimp [dx]; ring, ?_⟩
            have h1 : |(Φ v) 1 - p.1| = r₀ * |v 1| := by
              rw [(hΦ_coords v).2.1, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
            have h2 : |(Φ v) 2 - p.2| = r₀ * |v 2| := by
              rw [(hΦ_coords v).2.2, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
            rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hr₀_pos)]
            nlinarith
        · intro hu
          refine ⟨Φ_inv u, ?_, hRight u⟩
          rcases hu with ⟨⟨θ, hθ0, hθ1, hu0⟩, hum⟩ | ⟨hu0, hum⟩
          · left
            have hv0 : (Φ_inv u) 0 = θ := by
              simp only [Φ_inv, mkR3_0, hu0, dx, add_sub_cancel_left]
              exact mul_div_cancel_left₀ θ hdx
            refine ⟨by linarith, by linarith, ?_⟩
            rw [hMaxScale, hum, div_self hr₀_ne]
          · right
            have hv0 : (Φ_inv u) 0 = 1 := by
              simp only [Φ_inv, mkR3_0, hu0, dx, div_self hdx]
            refine ⟨hv0, ?_⟩
            rw [hMaxScale, div_le_one hr₀_pos]
            exact hum
      · rw [hBdryT, hUBdry]
        ext u
        constructor
        · rintro ⟨v, ⟨hv0, hvm⟩, rfl⟩
          refine ⟨by rw [(hΦ_coords v).1, hv0]; ring, ?_⟩
          have h1 : |(Φ v) 1 - p.1| = r₀ * |v 1| := by
            rw [(hΦ_coords v).2.1, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
          have h2 : |(Φ v) 2 - p.2| = r₀ * |v 2| := by
            rw [(hΦ_coords v).2.2, add_sub_cancel_right, abs_mul, abs_of_pos hr₀_pos]
          rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hr₀_pos), hvm, mul_one]
        · rintro ⟨hu0, hum⟩
          refine ⟨Φ_inv u, ⟨?_, ?_⟩, hRight u⟩
          · simp only [Φ_inv, mkR3_0, hu0, sub_self, zero_div]
          · rw [hMaxScale, hum, div_self hr₀_ne]
    
    let T_top := caps_boxCupTris c₁ c_cap p r₀
    let T_bot := caps_boxCupTris (-c₁) (-c_cap) p r₀
    obtain ⟨hTop_ne, hTop_conf, hTop_surf, hTop_bdry⟩ := hPushCup c₁ c_cap (ne_of_lt hc₁_cap)
    obtain ⟨_, hBot_conf, hBot_surf, hBot_bdry⟩ := hPushCup (-c₁) (-c_cap) (by linarith)
    have hTop_pos : ∀ u ∈ annSurfCarrier T_top, c₁ ≤ u 0 := by
      rw [hTop_surf]
      rintro u (⟨⟨θ, hθ0, _, hu0⟩, _⟩ | ⟨hu0, _⟩)
      · rw [hu0]; nlinarith
      · linarith
    have hBot_neg : ∀ u ∈ annSurfCarrier T_bot, u 0 ≤ -c₁ := by
      rw [hBot_surf]
      rintro u (⟨⟨θ, hθ0, _, hu0⟩, _⟩ | ⟨hu0, _⟩)
      · rw [hu0]; nlinarith
      · linarith
    have hDisjSurf : Disjoint (annSurfCarrier T_top) (annSurfCarrier T_bot) := by
      rw [Set.disjoint_left]
      intro u hu_top hu_bot
      linarith [hTop_pos u hu_top, hBot_neg u hu_bot]
    have hVertMemSurf : ∀ (S : List AnnTri3) (t : AnnTri3), t ∈ S →
        ∀ z ∈ ({t.1, t.2.1, t.2.2} : Set R3), z ∈ annSurfCarrier S :=
      fun _ t ht z hz => ⟨t, ht, subset_convexHull ℝ _ hz⟩
    have hDisjVerts : ∀ t₁ ∈ T_top, ∀ t₂ ∈ T_bot,
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} = ∅ := by
      intro t₁ ht₁ t₂ ht₂
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz1, hz2⟩
      exact Set.disjoint_left.mp hDisjSurf (hVertMemSurf T_top t₁ ht₁ z hz1)
        (hVertMemSurf T_bot t₂ ht₂ z hz2)
    have hDirAppend : annDirEdges (T_top ++ T_bot) = annDirEdges T_top ++ annDirEdges T_bot := by
      unfold annDirEdges; exact List.flatMap_append
    have hEdgeCrossNe : ∀ e₁ ∈ annDirEdges T_top, ∀ e₂ ∈ annDirEdges T_bot,
        e₁ ≠ e₂ ∧ (e₁.2, e₁.1) ≠ e₂ ∧ (e₂.2, e₂.1) ≠ e₁ := by
      intro e₁ he₁ e₂ he₂
      rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁, he₁_t⟩
      rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂, he₂_t⟩
      have hv1 : e₁.1 ∈ annSurfCarrier T_top := by
        refine hVertMemSurf T_top t₁ ht₁ e₁.1 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁_t
        rcases he₁_t with rfl | rfl | rfl <;> simp
      have hv1' : e₁.2 ∈ annSurfCarrier T_top := by
        refine hVertMemSurf T_top t₁ ht₁ e₁.2 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁_t
        rcases he₁_t with rfl | rfl | rfl <;> simp
      have hv2 : e₂.1 ∈ annSurfCarrier T_bot := by
        refine hVertMemSurf T_bot t₂ ht₂ e₂.1 ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂_t
        rcases he₂_t with rfl | rfl | rfl <;> simp
      refine ⟨fun h => Set.disjoint_left.mp hDisjSurf hv1 (congrArg Prod.fst h ▸ hv2),
        fun h => ?_, fun h => ?_⟩
      · have hEq : e₁.2 = e₂.1 := congrArg Prod.fst h
        exact Set.disjoint_left.mp hDisjSurf hv1' (hEq ▸ hv2)
      · have hEq : e₂.1 = e₁.2 := congrArg Prod.snd h
        exact Set.disjoint_left.mp hDisjSurf hv1' (hEq.symm ▸ hv2)
    have hBdryEdgesAppend : annBdryEdges (T_top ++ T_bot) = annBdryEdges T_top ++ annBdryEdges T_bot := by
      unfold annBdryEdges
      rw [hDirAppend, List.filter_append]
      congr 1
      · apply List.filter_congr
        intro e he
        simp only [List.mem_append, decide_eq_decide]
        exact not_congr ⟨fun h => h.resolve_right (fun h2 => (hEdgeCrossNe e he _ h2).2.1 rfl), Or.inl⟩
      · apply List.filter_congr
        intro e he
        simp only [List.mem_append, decide_eq_decide]
        exact not_congr ⟨fun h => h.resolve_left (fun h1 => (hEdgeCrossNe _ h1 e he).2.2 rfl), Or.inr⟩
    refine ⟨T_top ++ T_bot, List.append_ne_nil_of_left_ne_nil hTop_ne T_bot, ?_, ?_, ?_⟩
    · refine ⟨List.nodup_append.mpr ⟨hTop_conf.1, hBot_conf.1, fun t₁ ht₁ t₂ ht₂ hEq => ?_⟩,
          ?_, ?_, ?_, ?_⟩
      · subst hEq
        have hEmp := hDisjVerts t₁ ht₁ t₁ ht₂
        have hmem : t₁.1 ∈ (∅ : Set R3) := hEmp ▸ ⟨by simp, by simp⟩
        exact hmem
      · rw [hDirAppend]
        exact List.nodup_append.mpr ⟨hTop_conf.2.1, hBot_conf.2.1,
          fun e₁ he₁ e₂ he₂ => (hEdgeCrossNe e₁ he₁ e₂ he₂).1⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hTop_conf.2.2.1 t ht
        · exact hBot_conf.2.2.1 t ht
      · intro t₁ ht₁ t₂ ht₂ hne hSetEq
        rcases List.mem_append.mp ht₁ with ht₁ | ht₁ <;>
          rcases List.mem_append.mp ht₂ with ht₂ | ht₂
        · exact hTop_conf.2.2.2.1 t₁ ht₁ t₂ ht₂ hne hSetEq
        · have hEmp := hDisjVerts t₁ ht₁ t₂ ht₂
          rw [hSetEq, Set.inter_self] at hEmp
          have hmem : t₂.1 ∈ (∅ : Set R3) := hEmp ▸ by simp
          exact hmem
        · have hEmp := hDisjVerts t₂ ht₂ t₁ ht₁
          rw [← hSetEq, Set.inter_self] at hEmp
          have hmem : t₁.1 ∈ (∅ : Set R3) := hEmp ▸ by simp
          exact hmem
        · exact hBot_conf.2.2.2.1 t₁ ht₁ t₂ ht₂ hne hSetEq
      · intro t₁ ht₁ t₂ ht₂
        rcases List.mem_append.mp ht₁ with ht₁ | ht₁ <;>
          rcases List.mem_append.mp ht₂ with ht₂ | ht₂
        · exact hTop_conf.2.2.2.2 t₁ ht₁ t₂ ht₂
        · rw [hDisjVerts t₁ ht₁ t₂ ht₂, convexHull_empty]
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hz1, hz2⟩
          exact Set.disjoint_left.mp hDisjSurf ⟨t₁, ht₁, hz1⟩ ⟨t₂, ht₂, hz2⟩
        · rw [Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), hDisjVerts t₂ ht₂ t₁ ht₁, convexHull_empty]
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hz1, hz2⟩
          exact Set.disjoint_left.mp hDisjSurf ⟨t₂, ht₂, hz2⟩ ⟨t₁, ht₁, hz1⟩
        · exact hBot_conf.2.2.2.2 t₁ ht₁ t₂ ht₂
    · have hSurfUnion : annSurfCarrier (T_top ++ T_bot) = annSurfCarrier T_top ∪ annSurfCarrier T_bot := by
        ext u; simp [annSurfCarrier, or_and_right, exists_or]
      rw [hSurfUnion, hTop_surf, hBot_surf]
      ext u
      simp only [caps_tailDomSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ((⟨⟨θ, hθ0, hθ1, hu0⟩, hum⟩ | ⟨hu0, hum⟩) | (⟨⟨θ, hθ0, hθ1, hu0⟩, hum⟩ | ⟨hu0, hum⟩))
        · left
          have hpos : 0 ≤ u 0 := by rw [hu0]; nlinarith
          rw [abs_of_nonneg hpos, hu0]
          exact ⟨by nlinarith, by nlinarith, hum⟩
        · right
          rw [hu0, abs_of_pos (lt_trans hc₁_pos hc₁_cap)]
          exact ⟨rfl, hum⟩
        · left
          have hneg : u 0 < 0 := by rw [hu0]; nlinarith
          rw [abs_of_neg hneg, hu0]
          exact ⟨by nlinarith, by nlinarith, hum⟩
        · right
          rw [hu0, abs_neg, abs_of_pos (lt_trans hc₁_pos hc₁_cap)]
          exact ⟨rfl, hum⟩
      · rintro (⟨hu0a, hu0b, hum⟩ | ⟨hu0, hum⟩)
        · by_cases hnn : 0 ≤ u 0
          · left; left
            rw [abs_of_nonneg hnn] at hu0a hu0b
            refine ⟨⟨(u 0 - c₁) / (c_cap - c₁), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), ?_⟩, hum⟩
            have hne : c_cap - c₁ ≠ 0 := by linarith
            field_simp [hne]; ring
          · right; left
            rw [abs_of_neg (lt_of_not_ge hnn)] at hu0a hu0b
            refine ⟨⟨(-c₁ - u 0) / (c_cap - c₁), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), ?_⟩, hum⟩
            have hne : c_cap - c₁ ≠ 0 := by linarith
            field_simp [hne]; ring
        · rcases abs_eq (le_of_lt (lt_trans hc₁_pos hc₁_cap)) |>.mp hu0 with hpos | hneg
          · left; right; exact ⟨hpos, hum⟩
          · right; right; exact ⟨hneg, hum⟩
    · have hBdryUnion : annBdryCarrier (T_top ++ T_bot) = annBdryCarrier T_top ∪ annBdryCarrier T_bot := by
        ext u; simp [annBdryCarrier, hBdryEdgesAppend, or_and_right, exists_or]
      rw [hBdryUnion, hTop_bdry, hBot_bdry]
      ext u
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hu0, hum⟩ | ⟨hu0, hum⟩)
        · exact ⟨by rw [hu0, abs_of_pos hc₁_pos], hum⟩
        · exact ⟨by rw [hu0, abs_neg, abs_of_pos hc₁_pos], hum⟩
      · rintro ⟨hu0, hum⟩
        rcases abs_eq (le_of_lt hc₁_pos) |>.mp hu0 with hpos | hneg
        · exact Or.inl ⟨hpos, hum⟩
        · exact Or.inr ⟨hneg, hum⟩
  
  have cut_surf_by_planes_preserves_conf_and_sign_def :
      ∀ (S : List AnnTri3) (planes : List (R3 × ℝ)),
        S ≠ [] →
        caps_IsConfSurf2 S →
        let S' := cutSurfByPlanes planes S
        S' ≠ [] ∧
        caps_IsConfSurf2 S' ∧
        annSurfCarrier S' = annSurfCarrier S ∧
        annBdryCarrier S' = annBdryCarrier S ∧
        (∀ τ ∈ S', ∃ t ∈ S, annTriSet τ ⊆ annTriSet t) ∧
        (∀ τ ∈ S', ∀ q ∈ planes,
          (∀ x ∈ annTriSet τ, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ annTriSet τ, q.2 ≤ inner ℝ q.1 x)) := by
    clear hc₁_pos hc₁_cap hr₀_pos hSub_tail hPA_col hInj_ht
      sign_def_conf_surf_pa_pushforward domain_box_cups_conf_and_carriers
    have lexLeR3_total : ∀ (p_pt q_pt : R3), lexLeR3 p_pt q_pt ∨ lexLeR3 q_pt p_pt := by
      intro p_pt q_pt
      unfold lexLeR3
      rcases lt_trichotomy (p_pt 0) (q_pt 0) with h0 | h0 | h0
      · exact Or.inl (Or.inl h0)
      · rcases lt_trichotomy (p_pt 1) (q_pt 1) with h1 | h1 | h1
        · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
        · rcases le_total (p_pt 2) (q_pt 2) with h2 | h2
          · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
          · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
      · exact Or.inr (Or.inl h0)
    have lexLeR3_antisymm : ∀ {p_pt q_pt : R3}, lexLeR3 p_pt q_pt → lexLeR3 q_pt p_pt → p_pt = q_pt := by
      intro p_pt q_pt hpq hqp
      unfold lexLeR3 at hpq hqp
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rcases hpq with h | ⟨h, _⟩ <;> rcases hqp with h' | ⟨h', _⟩ <;> linarith
      · rcases hpq with h0 | ⟨h0, h1 | ⟨h1, _⟩⟩ <;>
          rcases hqp with h0' | ⟨h0', h1' | ⟨h1', _⟩⟩ <;> linarith
      · rcases hpq with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩ <;>
          rcases hqp with h0' | ⟨h0', h1' | ⟨h1', h2'⟩⟩ <;> linarith
    have edgeRoot_symm : ∀ (w : R3) (b : ℝ) (p_pt q_pt : R3),
        edgeRoot w b p_pt q_pt = edgeRoot w b q_pt p_pt := by
      intro w b p_pt q_pt
      by_cases hpq_eq : p_pt = q_pt
      · subst hpq_eq; rfl
      · unfold edgeRoot
        by_cases h1 : @decide (lexLeR3 p_pt q_pt) (Classical.propDecidable _) = true
        · rw [if_pos h1]
          simp only [decide_eq_true_eq] at h1
          have hn2 : ¬ (@decide (lexLeR3 q_pt p_pt) (Classical.propDecidable _) = true) := by
            simp only [decide_eq_true_eq]
            exact fun h2 => hpq_eq (lexLeR3_antisymm h1 h2)
          rw [if_neg hn2]
        · rw [if_neg h1]
          simp only [decide_eq_true_eq] at h1
          have h2 : @decide (lexLeR3 q_pt p_pt) (Classical.propDecidable _) = true := by
            simp only [decide_eq_true_eq]
            exact (lexLeR3_total p_pt q_pt).resolve_left h1
          rw [if_pos h2]
    have edgeRoot_props : ∀ (w : R3) (b : ℝ) (p_pt q_pt : R3),
        (inner ℝ w p_pt - b) * (inner ℝ w q_pt - b) < 0 →
        let M := edgeRoot w b p_pt q_pt
        M ∈ openSegment ℝ p_pt q_pt ∧
        inner ℝ w M - b = 0 ∧
        M ≠ p_pt ∧ M ≠ q_pt ∧
        segment ℝ p_pt M ∪ segment ℝ M q_pt = segment ℝ p_pt q_pt ∧
        Disjoint (openSegment ℝ p_pt M) (openSegment ℝ M q_pt) ∧
        segment ℝ p_pt M ∩ segment ℝ M q_pt = {M} := by
      intro w b p_pt q_pt hsplit
      have hLinearRoot : ∀ (u v : R3), (inner ℝ w u - b) * (inner ℝ w v - b) < 0 →
          let hu := inner ℝ w u - b
          let hv := inner ℝ w v - b
          let lam := -hu / (hv - hu)
          let M := (1 - lam) • u + lam • v
          M ∈ openSegment ℝ u v ∧ inner ℝ w M - b = 0 := by
        intro u v huv
        dsimp only
        let hu := inner ℝ w u - b
        let hv := inner ℝ w v - b
        change hu * hv < 0 at huv
        have hdiff_ne : hv - hu ≠ 0 := by
          intro heq
          have hhv : hv = hu := sub_eq_zero.mp heq
          rw [hhv] at huv
          nlinarith [sq_nonneg hu]
        let lam := -hu / (hv - hu)
        have hlam0 : 0 < lam := by
          dsimp [lam]
          rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
          · exact div_pos_of_neg_of_neg (by nlinarith) hneg
          · exact div_pos (by nlinarith) hpos
        have hlam1 : lam < 1 := by
          dsimp [lam]
          rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
          · rw [div_lt_one_of_neg hneg]; nlinarith
          · rw [div_lt_one hpos]; nlinarith
        refine ⟨(openSegment_eq_image ℝ u v).symm ▸ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩, ?_⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1 : inner ℝ w u = hu + b := by dsimp [hu]; ring
        have h2 : inner ℝ w v = hv + b := by dsimp [hv]; ring
        have h3 : (1 - lam) * (hu + b) + lam * (hv + b) - b = 0 := by
          dsimp [lam]
          field_simp [hdiff_ne]
          ring
        linarith [h3]
      have hMemAndZero : edgeRoot w b p_pt q_pt ∈ openSegment ℝ p_pt q_pt ∧
          inner ℝ w (edgeRoot w b p_pt q_pt) - b = 0 := by
        unfold edgeRoot
        split_ifs with hdec
        · exact hLinearRoot p_pt q_pt hsplit
        · have hqp : (inner ℝ w q_pt - b) * (inner ℝ w p_pt - b) < 0 := by linarith
          obtain ⟨hmem, hzero⟩ := hLinearRoot q_pt p_pt hqp
          rw [openSegment_symm] at hmem
          exact ⟨hmem, hzero⟩
      rcases hMemAndZero with ⟨hM_open, hM_zero⟩
      let M := edgeRoot w b p_pt q_pt
      have hM_ne_p : M ≠ p_pt := by
        intro hEq
        have h0 : inner ℝ w M - b = 0 := hM_zero
        rw [hEq] at h0; rw [h0, zero_mul] at hsplit; exact lt_irrefl 0 hsplit
      have hM_ne_q : M ≠ q_pt := by
        intro hEq
        have h0 : inner ℝ w M - b = 0 := hM_zero
        rw [hEq] at h0; rw [h0, mul_zero] at hsplit; exact lt_irrefl 0 hsplit
      have hUnion : segment ℝ p_pt M ∪ segment ℝ M q_pt = segment ℝ p_pt q_pt := by
        apply Set.Subset.antisymm
        · have hM_seg : M ∈ segment ℝ p_pt q_pt := openSegment_subset_segment ℝ p_pt q_pt hM_open
          exact Set.union_subset
            ((convex_segment p_pt q_pt).segment_subset (left_mem_segment ℝ p_pt q_pt) hM_seg)
            ((convex_segment p_pt q_pt).segment_subset hM_seg (right_mem_segment ℝ p_pt q_pt))
        · rw [openSegment_eq_image] at hM_open
          rcases hM_open with ⟨lam, ⟨hlam0, hlam1⟩, hM_eq⟩
          change (1 - lam) • p_pt + lam • q_pt = M at hM_eq
          rw [segment_eq_image]
          rintro x ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          rcases le_total θ lam with hle | hge
          · left; rw [segment_eq_image]
            refine ⟨θ / lam, ⟨div_nonneg hθ0 (le_of_lt hlam0), (div_le_one hlam0).mpr hle⟩, ?_⟩
            rw [← hM_eq]
            have hne : lam ≠ 0 := ne_of_gt hlam0
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hne]; ring
          · right; rw [segment_eq_image]
            have h1lam : 0 < 1 - lam := by linarith
            refine ⟨(θ - lam) / (1 - lam), ⟨div_nonneg (by linarith) (le_of_lt h1lam),
              (div_le_one h1lam).mpr (by linarith)⟩, ?_⟩
            rw [← hM_eq]
            have hne : 1 - lam ≠ 0 := ne_of_gt h1lam
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hne]; ring
      have hSegInter : segment ℝ p_pt M ∩ segment ℝ M q_pt = {M} := by
        apply Set.Subset.antisymm
        · rintro x ⟨hxp, hxq⟩
          rw [segment_eq_image] at hxp hxq
          rcases hxp with ⟨s, ⟨hs0, hs1⟩, rfl⟩
          rcases hxq with ⟨t, ⟨ht0, ht1⟩, hxt⟩
          dsimp only at hxt
          have hEvalL : inner ℝ w ((1 - s) • p_pt + s • M) - b = (1 - s) * (inner ℝ w p_pt - b) := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            linear_combination s * hM_zero
          have hEvalR : inner ℝ w ((1 - t) • M + t • q_pt) - b = t * (inner ℝ w q_pt - b) := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            linear_combination (1 - t) * hM_zero
          have hEqH : (1 - s) * (inner ℝ w p_pt - b) = t * (inner ℝ w q_pt - b) := by
            rw [← hEvalL, ← hEvalR, hxt]
          have hp_ne : inner ℝ w p_pt - b ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsplit; exact lt_irrefl 0 hsplit
          have hp_sq : 0 < (inner ℝ w p_pt - b) ^ 2 := sq_pos_of_ne_zero hp_ne
          have h1s_zero : 1 - s = 0 := by
            have hmul : (1 - s) * (inner ℝ w p_pt - b) ^ 2 =
                t * ((inner ℝ w p_pt - b) * (inner ℝ w q_pt - b)) := by
              linear_combination (inner ℝ w p_pt - b) * hEqH
            have h1s_nn : 0 ≤ 1 - s := by linarith
            nlinarith
          have hs_eq1 : s = 1 := by linarith
          simp [hs_eq1]
        · intro x hx; rw [hx]
          exact ⟨right_mem_segment ℝ p_pt M, left_mem_segment ℝ M q_pt⟩
      have hDisjOpen : Disjoint (openSegment ℝ p_pt M) (openSegment ℝ M q_pt) := by
        rw [Set.disjoint_left]
        intro x hxp hxq
        have hx_eq : x = M := hSegInter.subset ⟨openSegment_subset_segment ℝ p_pt M hxp,
          openSegment_subset_segment ℝ M q_pt hxq⟩
        rw [hx_eq, openSegment_eq_image] at hxp
        rcases hxp with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
        have hdiff : (1 - s) • (p_pt - M) = 0 := by
          ext i
          have hi := congrArg (fun z : R3 => z i) hs_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
          linarith
        rcases smul_eq_zero.mp hdiff with h1s | hpm
        · linarith
        · exact hM_ne_p (sub_eq_zero.mp hpm).symm
      exact ⟨hM_open, hM_zero, hM_ne_p, hM_ne_q, hUnion, hDisjOpen, hSegInter⟩
    clear lexLeR3_total lexLeR3_antisymm
    have rotTri_props : ∀ (t : AnnTri3),
        ({(tcpp_rotTri t).1, (tcpp_rotTri t).2.1, (tcpp_rotTri t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} ∧
        annTriSet (tcpp_rotTri t) = annTriSet t ∧
        surfTriEdges (tcpp_rotTri t) = surfTriEdges t ∧
        surfTriOpen (tcpp_rotTri t) = surfTriOpen t ∧
        (¬ Collinear ℝ ({(tcpp_rotTri t).1, (tcpp_rotTri t).2.1, (tcpp_rotTri t).2.2} : Set R3) ↔
          ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) := by
      intro t
      have hVerts : ({(tcpp_rotTri t).1, (tcpp_rotTri t).2.1, (tcpp_rotTri t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
        ext x; simp [tcpp_rotTri]; tauto
      have hHull : annTriSet (tcpp_rotTri t) = annTriSet t := by
        simp only [annTriSet, hVerts]
      have hEdges : surfTriEdges (tcpp_rotTri t) = surfTriEdges t := by
        ext x; simp only [surfTriEdges, tcpp_rotTri, Set.mem_union]; tauto
      have hOpen : surfTriOpen (tcpp_rotTri t) = surfTriOpen t := by
        simp only [surfTriOpen, surfTriHull, surfTriVerts, hVerts, hEdges]
      exact ⟨hVerts, hHull, hEdges, hOpen, by rw [hVerts]⟩
    have tri_inward_edge_functional : ∀ (a b c : R3),
        ¬ Collinear ℝ ({a, b, c} : Set R3) →
        ∃ (w : R3) (d : ℝ),
          inner ℝ w a + d = 0 ∧
          inner ℝ w b + d = 0 ∧
          0 < inner ℝ w c + d ∧
          ∀ x ∈ annTriSet (a, b, c), 0 ≤ inner ℝ w x + d := by
      intro a b c hNC
      have hCr : crossR3 (b - a) (c - a) ≠ 0 := (not_collinear_iff_crossR3_ne_zero a b c).mp hNC
      let d1 : R3 := b - a
      let d2 : R3 := c - a
      let n : R3 := crossR3 d1 d2
      let w : R3 := crossR3 n d1
      have hn_pos : 0 < n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        by_contra hle
        apply hCr; change n = 0; ext i
        have h0 : n 0 = 0 := by nlinarith
        have h1 : n 1 = 0 := by nlinarith
        have h2 : n 2 = 0 := by nlinarith
        fin_cases i; exact h0; exact h1; exact h2
      have hIb : inner ℝ w d1 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change d1 0 * (n 1 * d1 2 - n 2 * d1 1) + d1 1 * (n 2 * d1 0 - n 0 * d1 2) +
          d1 2 * (n 0 * d1 1 - n 1 * d1 0) = 0
        ring
      have hIc : inner ℝ w d2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hn0 : n 0 = d1 1 * d2 2 - d1 2 * d2 1 := rfl
        have hn1 : n 1 = d1 2 * d2 0 - d1 0 * d2 2 := rfl
        have hn2 : n 2 = d1 0 * d2 1 - d1 1 * d2 0 := rfl
        change d2 0 * (n 1 * d1 2 - n 2 * d1 1) + d2 1 * (n 2 * d1 0 - n 0 * d1 2) +
          d2 2 * (n 0 * d1 1 - n 1 * d1 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
        rw [hn0, hn1, hn2]; ring
      let d : ℝ := -inner ℝ w a
      have hEv : ∀ x : R3, inner ℝ w x + d = inner ℝ w (x - a) := by
        intro x; dsimp [d]; rw [inner_sub_right]; ring
      refine ⟨w, d, by rw [hEv]; simp, by rw [hEv]; exact hIb, by rw [hEv]; linarith, ?_⟩
      refine convexHull_min (t := {x : R3 | 0 ≤ inner ℝ w x + d}) ?_ ?_
      · intro x hx; change 0 ≤ inner ℝ w x + d; rw [hEv]
        rcases hx with rfl | rfl | rfl; simp; linarith [hIb]; linarith [hIc, hn_pos]
      · intro x hx y hy α β hα hβ hαβ
        change 0 ≤ inner ℝ w x + d at hx
        change 0 ≤ inner ℝ w y + d at hy
        change 0 ≤ inner ℝ w (α • x + β • y) + d
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hd : d = (α + β) * d := by rw [hαβ, one_mul]
        nlinarith
    have pos_bary_mem_surfTriOpen : ∀ (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∀ (w₀ w₁ w₂ : ℝ), 0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
          w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 ∈ surfTriOpen t := by
      intro t hNC w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      have hNotEdge : ∀ (a b c : R3), ¬ Collinear ℝ ({a, b, c} : Set R3) →
          ∀ (u₀ u₁ u₂ : ℝ), 0 < u₀ → 0 < u₁ → 0 < u₂ → u₀ + u₁ + u₂ = 1 →
            u₀ • a + u₁ • b + u₂ • c ∉ segment ℝ a b := by
        intro a b c hnc u₀ u₁ u₂ hu₀ hu₁ hu₂ husum hseg
        obtain ⟨w, d, ha0, hb0, hc_pos, _⟩ := tri_inward_edge_functional a b c hnc
        let x := u₀ • a + u₁ • b + u₂ • c
        have hx_pos : 0 < inner ℝ w x + d := by
          dsimp [x]
          rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_smul_right]
          have hlin : u₀ * inner ℝ w a + u₁ * inner ℝ w b + u₂ * inner ℝ w c + d =
              u₀ * (inner ℝ w a + d) + u₁ * (inner ℝ w b + d) + u₂ * (inner ℝ w c + d) := by
            linear_combination d * husum.symm
          rw [hlin, ha0, hb0]
          nlinarith
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨θ, _, hθ_eq⟩
        have hθ_zero : inner ℝ w ((1 - θ) • a + θ • b) + d = 0 := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          linear_combination (1 - θ) * ha0 + θ * hb0
        change (1 - θ) • a + θ • b = x at hθ_eq
        rw [hθ_eq] at hθ_zero
        linarith
      refine ⟨(convexHull_three_iff t.1 t.2.1 t.2.2 _).mpr
        ⟨w₀, w₁, w₂, le_of_lt hw₀, le_of_lt hw₁, le_of_lt hw₂, hsum, rfl⟩, ?_⟩
      rintro ((hab | hbc) | hca)
      · exact hNotEdge t.1 t.2.1 t.2.2 hNC w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum hab
      · have hNC' : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) :=
          ((rotTri_props t).2.2.2.2).mpr hNC
        have hEq : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 = w₁ • t.2.1 + w₂ • t.2.2 + w₀ • t.1 := by abel
        rw [hEq] at hbc
        exact hNotEdge t.2.1 t.2.2 t.1 hNC' w₁ w₂ w₀ hw₁ hw₂ hw₀ (by linarith) hbc
      · have hNC' : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) :=
          ((rotTri_props (tcpp_rotTri t)).2.2.2.2).mpr (((rotTri_props t).2.2.2.2).mpr hNC)
        have hEq : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 = w₂ • t.2.2 + w₀ • t.1 + w₁ • t.2.1 := by abel
        rw [hEq] at hca
        exact hNotEdge t.2.2 t.1 t.2.1 hNC' w₂ w₀ w₁ hw₂ hw₀ hw₁ (by linarith) hca
    have centroid_mem_surfTriOpen : ∀ (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        triCentroid t ∈ surfTriOpen t := by
      intro t hNC
      have h := pos_bary_mem_surfTriOpen t hNC (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert h using 1
      unfold triCentroid; ext i; simp
    have subtri_inter_face : ∀ (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∀ (τ : AnnTri3), ({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ annTriSet t →
        ∀ (I : Set R3), I ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
        annTriSet τ ∩ convexHull ℝ I =
          convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ convexHull ℝ I) := by
      intro t hNC τ hSub I hI
      have hExFace : ∃ (w : R3) (d : ℝ),
          (∀ x ∈ annTriSet t, 0 ≤ inner ℝ w x + d) ∧
          annTriSet t ∩ {x : R3 | inner ℝ w x + d = 0} = convexHull ℝ I := by
        by_cases h1 : t.1 ∈ I <;> by_cases h2 : t.2.1 ∈ I <;> by_cases h3 : t.2.2 ∈ I
        · have hIEq : I = {t.1, t.2.1, t.2.2} := Set.Subset.antisymm hI (by
            rintro z (rfl | rfl | rfl) <;> assumption)
          refine ⟨0, 0, fun _ _ => by simp, ?_⟩
          rw [hIEq]; ext x; simp [annTriSet]
        · have hIEq : I = {t.1, t.2.1} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; simp; simp; exact False.elim (h3 ‹_›))
            (by rintro z (rfl | rfl) <;> assumption)
          obtain ⟨w, d, ha0, hb0, hc_pos, hnn⟩ := tri_inward_edge_functional t.1 t.2.1 t.2.2 hNC
          refine ⟨w, d, hnn, ?_⟩
          rw [hIEq, exposed_zero_inter_tri t w d (le_of_eq ha0.symm) (le_of_eq hb0.symm) (le_of_lt hc_pos)]
          congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hz0⟩ => by rcases hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; linarith,
            fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, ha0⟩; exact ⟨Or.inr (Or.inl rfl), hb0⟩⟩
        · have hIEq : I = {t.2.2, t.1} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; simp; exact False.elim (h2 ‹_›); simp)
            (by rintro z (rfl | rfl) <;> assumption)
          have hNC2 : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) :=
            ((rotTri_props (tcpp_rotTri t)).2.2.2.2).mpr (((rotTri_props t).2.2.2.2).mpr hNC)
          obtain ⟨w, d, hc0, ha0, hb_pos, hnn⟩ := tri_inward_edge_functional t.2.2 t.1 t.2.1 hNC2
          have hEqT : annTriSet (t.2.2, t.1, t.2.1) = annTriSet t :=
            ((rotTri_props (tcpp_rotTri t)).2.1).trans (rotTri_props t).2.1
          rw [hEqT] at hnn
          refine ⟨w, d, hnn, ?_⟩
          rw [hIEq, exposed_zero_inter_tri t w d (le_of_eq ha0.symm) (le_of_lt hb_pos) (le_of_eq hc0.symm)]
          congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hz0⟩ => by rcases hz with rfl | rfl | rfl; exact Or.inr rfl; linarith; exact Or.inl rfl,
            fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inr rfl), hc0⟩; exact ⟨Or.inl rfl, ha0⟩⟩
        · have hIEq : I = {t.1} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; rfl; exact False.elim (h2 ‹_›); exact False.elim (h3 ‹_›))
            (Set.singleton_subset_iff.mpr h1)
          obtain ⟨w1, d1, ha1, hb1, hc1, hnn1⟩ := tri_inward_edge_functional t.1 t.2.1 t.2.2 hNC
          have hNC2 : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) :=
            ((rotTri_props (tcpp_rotTri t)).2.2.2.2).mpr (((rotTri_props t).2.2.2.2).mpr hNC)
          obtain ⟨w2, d2, hc2, ha2, hb2, hnn2⟩ := tri_inward_edge_functional t.2.2 t.1 t.2.1 hNC2
          have hEqT : annTriSet (t.2.2, t.1, t.2.1) = annTriSet t :=
            ((rotTri_props (tcpp_rotTri t)).2.1).trans (rotTri_props t).2.1
          rw [hEqT] at hnn2
          refine ⟨w1 + w2, d1 + d2, fun x hx => ?_, ?_⟩
          · rw [inner_add_left]
            linarith [hnn1 x hx, hnn2 x hx]
          · have hev : ∀ z : R3, inner ℝ (w1 + w2) z + (d1 + d2) =
                (inner ℝ w1 z + d1) + (inner ℝ w2 z + d2) := fun z => by rw [inner_add_left]; ring
            rw [hIEq, exposed_zero_inter_tri t (w1 + w2) (d1 + d2)
                (by rw [hev]; linarith) (by rw [hev]; linarith) (by rw [hev]; linarith)]
            congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
            exact ⟨fun ⟨hz, hz0⟩ => by rw [hev] at hz0; rcases hz with rfl | rfl | rfl; rfl; linarith; linarith,
              fun hz => by rw [hz]; exact ⟨Or.inl rfl, by rw [hev]; linarith⟩⟩
        · have hIEq : I = {t.2.1, t.2.2} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; exact False.elim (h1 ‹_›); simp; simp)
            (by rintro z (rfl | rfl) <;> assumption)
          have hNC1 : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := ((rotTri_props t).2.2.2.2).mpr hNC
          obtain ⟨w, d, hb0, hc0, ha_pos, hnn⟩ := tri_inward_edge_functional t.2.1 t.2.2 t.1 hNC1
          have hEq1 : annTriSet (t.2.1, t.2.2, t.1) = annTriSet t := (rotTri_props t).2.1
          rw [hEq1] at hnn
          refine ⟨w, d, hnn, ?_⟩
          rw [hIEq, exposed_zero_inter_tri t w d (le_of_lt ha_pos) (le_of_eq hb0.symm) (le_of_eq hc0.symm)]
          congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hz0⟩ => by rcases hz with rfl | rfl | rfl; linarith; exact Or.inl rfl; exact Or.inr rfl,
            fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), hb0⟩; exact ⟨Or.inr (Or.inr rfl), hc0⟩⟩
        · have hIEq : I = {t.2.1} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; exact False.elim (h1 ‹_›); rfl; exact False.elim (h3 ‹_›))
            (Set.singleton_subset_iff.mpr h2)
          obtain ⟨w1, d1, ha1, hb1, hc1, hnn1⟩ := tri_inward_edge_functional t.1 t.2.1 t.2.2 hNC
          have hNC1 : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := ((rotTri_props t).2.2.2.2).mpr hNC
          obtain ⟨w2, d2, hb2, hc2, ha2, hnn2⟩ := tri_inward_edge_functional t.2.1 t.2.2 t.1 hNC1
          have hEq1 : annTriSet (t.2.1, t.2.2, t.1) = annTriSet t := (rotTri_props t).2.1
          rw [hEq1] at hnn2
          refine ⟨w1 + w2, d1 + d2, fun x hx => by rw [inner_add_left]; linarith [hnn1 x hx, hnn2 x hx], ?_⟩
          have hev : ∀ z : R3, inner ℝ (w1 + w2) z + (d1 + d2) =
              (inner ℝ w1 z + d1) + (inner ℝ w2 z + d2) := fun z => by rw [inner_add_left]; ring
          rw [hIEq, exposed_zero_inter_tri t (w1 + w2) (d1 + d2)
              (by rw [hev]; linarith) (by rw [hev]; linarith) (by rw [hev]; linarith)]
          congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hz0⟩ => by rw [hev] at hz0; rcases hz with rfl | rfl | rfl; linarith; rfl; linarith,
            fun hz => by rw [hz]; exact ⟨Or.inr (Or.inl rfl), by rw [hev]; linarith⟩⟩
        · have hIEq : I = {t.2.2} := Set.Subset.antisymm
            (fun z hz => by rcases hI hz with rfl | rfl | rfl; exact False.elim (h1 ‹_›); exact False.elim (h2 ‹_›); rfl)
            (Set.singleton_subset_iff.mpr h3)
          have hNC1 : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := ((rotTri_props t).2.2.2.2).mpr hNC
          obtain ⟨w1, d1, hb1, hc1, ha1, hnn1⟩ := tri_inward_edge_functional t.2.1 t.2.2 t.1 hNC1
          have hEq1 : annTriSet (t.2.1, t.2.2, t.1) = annTriSet t := (rotTri_props t).2.1
          rw [hEq1] at hnn1
          have hNC2 : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) := ((rotTri_props (tcpp_rotTri t)).2.2.2.2).mpr hNC1
          obtain ⟨w2, d2, hc2, ha2, hb2, hnn2⟩ := tri_inward_edge_functional t.2.2 t.1 t.2.1 hNC2
          have hEqT : annTriSet (t.2.2, t.1, t.2.1) = annTriSet t :=
            ((rotTri_props (tcpp_rotTri t)).2.1).trans (rotTri_props t).2.1
          rw [hEqT] at hnn2
          refine ⟨w1 + w2, d1 + d2, fun x hx => by rw [inner_add_left]; linarith [hnn1 x hx, hnn2 x hx], ?_⟩
          have hev : ∀ z : R3, inner ℝ (w1 + w2) z + (d1 + d2) =
              (inner ℝ w1 z + d1) + (inner ℝ w2 z + d2) := fun z => by rw [inner_add_left]; ring
          rw [hIEq, exposed_zero_inter_tri t (w1 + w2) (d1 + d2)
              (by rw [hev]; linarith) (by rw [hev]; linarith) (by rw [hev]; linarith)]
          congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz, hz0⟩ => by rw [hev] at hz0; rcases hz with rfl | rfl | rfl; linarith; linarith; rfl,
            fun hz => by rw [hz]; exact ⟨Or.inr (Or.inr rfl), by rw [hev]; linarith⟩⟩
        · have hIEq : I = ∅ := by
            ext z; simp only [Set.mem_empty_iff_false, iff_false]
            intro hz; rcases hI hz with rfl | rfl | rfl <;> contradiction
          refine ⟨0, 1, fun _ _ => by norm_num, ?_⟩
          rw [hIEq, convexHull_empty]
          ext z; simp
      obtain ⟨w, d, hnn, hFace⟩ := hExFace
      have hτ_sub : annTriSet τ ⊆ annTriSet t := convexHull_min hSub (convex_convexHull ℝ _)
      have hRew : annTriSet τ ∩ convexHull ℝ I = annTriSet τ ∩ {x : R3 | inner ℝ w x + d = 0} := by
        rw [← hFace]
        ext x; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hτ_sub h1, h2⟩⟩
      have hRewV : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ convexHull ℝ I =
          ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {x : R3 | inner ℝ w x + d = 0} := by
        rw [← hFace]
        ext x; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSub h1, h2⟩⟩
      rw [hRew, hRewV]
      exact exposed_zero_inter_tri τ w d
        (hnn τ.1 (hSub (by simp))) (hnn τ.2.1 (hSub (by simp))) (hnn τ.2.2 (hSub (by simp)))
    have subtri_open_subset : ∀ (t τ : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
        ({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ annTriSet t →
        surfTriOpen τ ⊆ surfTriOpen t := by
      intro t τ hNC_t hNC_τ hSub
      rintro x ⟨hx_hull, hx_not_edge⟩
      have hτ_sub : annTriSet τ ⊆ annTriSet t := convexHull_min hSub (convex_convexHull ℝ _)
      refine ⟨hτ_sub hx_hull, ?_⟩
      have hNotSeg : ∀ u v : R3, ({u, v} : Set R3) ⊆ {t.1, t.2.1, t.2.2} → x ∉ segment ℝ u v := by
        intro u v huv hx_uv
        rw [← convexHull_pair (𝕜 := ℝ) u v] at hx_uv
        have hx_mem : x ∈ annTriSet τ ∩ convexHull ℝ ({u, v} : Set R3) := ⟨hx_hull, hx_uv⟩
        rw [subtri_inter_face t hNC_t τ hSub {u, v} huv, convexHull_pair (𝕜 := ℝ)] at hx_mem
        have hNotAll : ¬ (({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ segment ℝ u v) := by
          intro hAll
          apply hNC_τ
          have hColSeg : Collinear ℝ (segment ℝ u v) := by
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨u, v - u, ?_⟩
            rw [segment_eq_image]
            rintro _ ⟨θ, _, rfl⟩
            refine ⟨θ, ?_⟩
            ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact hColSeg.subset hAll
        by_cases h1 : τ.1 ∈ segment ℝ u v
        · by_cases h2 : τ.2.1 ∈ segment ℝ u v
          · have h3 : τ.2.2 ∉ segment ℝ u v := fun h3 => hNotAll (by rintro z (rfl | rfl | rfl) <;> assumption)
            have hSubPair : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ u v ⊆ {τ.1, τ.2.1} := by
              rintro z ⟨rfl | rfl | rfl, hz⟩; simp; simp; exact False.elim (h3 hz)
            exact hx_not_edge (Or.inl (Or.inl (convexHull_pair (𝕜 := ℝ) τ.1 τ.2.1 ▸ convexHull_mono hSubPair hx_mem)))
          · have hSubPair : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ u v ⊆ {τ.2.2, τ.1} := by
              rintro z ⟨rfl | rfl | rfl, hz⟩; simp; exact False.elim (h2 hz); simp
            exact hx_not_edge (Or.inr (convexHull_pair (𝕜 := ℝ) τ.2.2 τ.1 ▸ convexHull_mono hSubPair hx_mem))
        · have hSubPair : ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ u v ⊆ {τ.2.1, τ.2.2} := by
            rintro z ⟨rfl | rfl | rfl, hz⟩; exact False.elim (h1 hz); simp; simp
          exact hx_not_edge (Or.inl (Or.inr (convexHull_pair (𝕜 := ℝ) τ.2.1 τ.2.2 ▸ convexHull_mono hSubPair hx_mem)))
      rintro ((hab | hbc) | hca)
      · exact hNotSeg t.1 t.2.1 (by intro z hz; simp at hz ⊢; tauto) hab
      · exact hNotSeg t.2.1 t.2.2 (by intro z hz; simp at hz ⊢; tauto) hbc
      · exact hNotSeg t.2.2 t.1 (by intro z hz; simp at hz ⊢; tauto) hca
    have vertexSplit_props : ∀ (q₀ q₁ q₂ M : R3),
        ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
        M ∈ openSegment ℝ q₁ q₂ →
        let τL : AnnTri3 := (q₀, q₁, M)
        let τR : AnnTri3 := (q₀, M, q₂)
        ¬ Collinear ℝ ({τL.1, τL.2.1, τL.2.2} : Set R3) ∧
        ¬ Collinear ℝ ({τR.1, τR.2.1, τR.2.2} : Set R3) ∧
        annTriSet τL ∪ annTriSet τR = annTriSet (q₀, q₁, q₂) ∧
        annTriSet τL ∩ annTriSet τR = convexHull ℝ ({q₀, M} : Set R3) ∧
        ({τL.1, τL.2.1, τL.2.2} : Set R3) ∩ {τR.1, τR.2.1, τR.2.2} = {q₀, M} ∧
        ({τL.1, τL.2.1, τL.2.2} : Set R3) ≠ {τR.1, τR.2.1, τR.2.2} ∧
        q₀ ≠ M ∧
        openSegment ℝ q₀ M ⊆ surfTriOpen (q₀, q₁, q₂) := by
      intro q₀ q₁ q₂ M hNC hM
      have hCr : crossR3 (q₁ - q₀) (q₂ - q₀) ≠ 0 := (not_collinear_iff_crossR3_ne_zero q₀ q₁ q₂).mp hNC
      rw [openSegment_eq_image] at hM
      rcases hM with ⟨lam, ⟨hlam0, hlam1⟩, hM_eq⟩
      change (1 - lam) • q₁ + lam • q₂ = M at hM_eq
      have hCrL : crossR3 (q₁ - q₀) (M - q₀) ≠ 0 := by
        have hEq : crossR3 (q₁ - q₀) (M - q₀) = lam • crossR3 (q₁ - q₀) (q₂ - q₀) := by
          rw [← hM_eq]
          ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [hEq]
        exact smul_ne_zero (ne_of_gt hlam0) hCr
      have hCrR : crossR3 (M - q₀) (q₂ - q₀) ≠ 0 := by
        have hEq : crossR3 (M - q₀) (q₂ - q₀) = (1 - lam) • crossR3 (q₁ - q₀) (q₂ - q₀) := by
          rw [← hM_eq]
          ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [hEq]
        exact smul_ne_zero (by linarith) hCr
      have hNCL : ¬ Collinear ℝ ({q₀, q₁, M} : Set R3) :=
        (not_collinear_iff_crossR3_ne_zero q₀ q₁ M).mpr hCrL
      have hNCR : ¬ Collinear ℝ ({q₀, M, q₂} : Set R3) :=
        (not_collinear_iff_crossR3_ne_zero q₀ M q₂).mpr hCrR
      have hM_tri : M ∈ annTriSet (q₀, q₁, q₂) := by
        rw [← hM_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) (le_of_lt hlam0) (by ring)
      have hUnion : annTriSet (q₀, q₁, M) ∪ annTriSet (q₀, M, q₂) = annTriSet (q₀, q₁, q₂) := by
        apply Set.Subset.antisymm
        · refine Set.union_subset
            (convexHull_min ?_ (convex_convexHull ℝ _))
            (convexHull_min ?_ (convex_convexHull ℝ _))
          · intro z hz
            rcases hz with hz | hz | hz <;> rw [hz]
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
            · exact hM_tri
          · intro z hz
            rcases hz with hz | hz | hz <;> rw [hz]
            · exact subset_convexHull ℝ _ (by simp)
            · exact hM_tri
            · exact subset_convexHull ℝ _ (by simp)
        · intro x hx
          obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (convexHull_three_iff q₀ q₁ q₂ x).mp hx
          rcases le_total α₂ (lam * (α₁ + α₂)) with hle | hge
          · left
            have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
            refine (convexHull_three_iff q₀ q₁ M _).mpr
              ⟨α₀, α₁ - (1 - lam) / lam * α₂, α₂ / lam, hα₀, ?_, div_nonneg hα₂ (le_of_lt hlam0),
               by field_simp [hlam_ne]; linear_combination lam * hsum, ?_⟩
            · have : (1 - lam) * α₂ ≤ α₁ * lam := by linarith
              exact sub_nonneg.mpr ((div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ hlam0).mpr this))
            · rw [← hM_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hlam_ne]; ring
          · right
            have h1lam : 0 < 1 - lam := by linarith
            have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam
            refine (convexHull_three_iff q₀ M q₂ _).mpr
              ⟨α₀, α₁ / (1 - lam), α₂ - lam / (1 - lam) * α₁, hα₀, div_nonneg hα₁ (le_of_lt h1lam),
               ?_, by field_simp [h1lam_ne]; linear_combination (1 - lam) * hsum, ?_⟩
            · have : lam * α₁ ≤ α₂ * (1 - lam) := by linarith
              exact sub_nonneg.mpr ((div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ h1lam).mpr this))
            · rw [← hM_eq]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1lam_ne]; ring
      let n : R3 := crossR3 (q₁ - q₀) (q₂ - q₀)
      let w_sep : R3 := crossR3 n (M - q₀)
      have hn_pos : 0 < n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        by_contra hle; apply hCr; change n = 0; ext i
        have h0 : n 0 = 0 := by nlinarith
        have h1 : n 1 = 0 := by nlinarith
        have h2 : n 2 = 0 := by nlinarith
        fin_cases i; exact h0; exact h1; exact h2
      have hIq0 : inner ℝ w_sep (q₀ - q₀) = 0 := by simp
      have hIM : inner ℝ w_sep (M - q₀) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        set dm := M - q₀
        change dm 0 * (n 1 * dm 2 - n 2 * dm 1) + dm 1 * (n 2 * dm 0 - n 0 * dm 2) +
          dm 2 * (n 0 * dm 1 - n 1 * dm 0) = 0
        ring
      have hIq1 : inner ℝ w_sep (q₁ - q₀) = -lam * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        set d1 := q₁ - q₀
        set d2 := q₂ - q₀
        have hn0 : n 0 = d1 1 * d2 2 - d1 2 * d2 1 := rfl
        have hn1 : n 1 = d1 2 * d2 0 - d1 0 * d2 2 := rfl
        have hn2 : n 2 = d1 0 * d2 1 - d1 1 * d2 0 := rfl
        have hdm : ∀ i : Fin 3, (M - q₀) i = (1 - lam) * d1 i + lam * d2 i := by
          intro i; rw [← hM_eq]; simp only [d1, d2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change d1 0 * (n 1 * (M - q₀) 2 - n 2 * (M - q₀) 1) +
          d1 1 * (n 2 * (M - q₀) 0 - n 0 * (M - q₀) 2) +
          d1 2 * (n 0 * (M - q₀) 1 - n 1 * (M - q₀) 0) = _
        rw [hdm 0, hdm 1, hdm 2, hn0, hn1, hn2]; ring
      have hIq2 : inner ℝ w_sep (q₂ - q₀) = (1 - lam) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        set d1 := q₁ - q₀
        set d2 := q₂ - q₀
        have hn0 : n 0 = d1 1 * d2 2 - d1 2 * d2 1 := rfl
        have hn1 : n 1 = d1 2 * d2 0 - d1 0 * d2 2 := rfl
        have hn2 : n 2 = d1 0 * d2 1 - d1 1 * d2 0 := rfl
        have hdm : ∀ i : Fin 3, (M - q₀) i = (1 - lam) * d1 i + lam * d2 i := by
          intro i; rw [← hM_eq]; simp only [d1, d2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change d2 0 * (n 1 * (M - q₀) 2 - n 2 * (M - q₀) 1) +
          d2 1 * (n 2 * (M - q₀) 0 - n 0 * (M - q₀) 2) +
          d2 2 * (n 0 * (M - q₀) 1 - n 1 * (M - q₀) 0) = _
        rw [hdm 0, hdm 1, hdm 2, hn0, hn1, hn2]; ring
      let d_sep : ℝ := -inner ℝ w_sep q₀
      have hEv : ∀ x : R3, inner ℝ w_sep x + d_sep = inner ℝ w_sep (x - q₀) := by
        intro x; dsimp [d_sep]; rw [inner_sub_right]; ring
      have hEvNeg : ∀ x : R3, inner ℝ (-w_sep) x + (-d_sep) = -(inner ℝ w_sep (x - q₀)) := by
        intro x; rw [inner_neg_left, ← hEv x]; ring
      have hq1_neg : inner ℝ w_sep (q₁ - q₀) < 0 := by nlinarith
      have hq2_pos : 0 < inner ℝ w_sep (q₂ - q₀) := by nlinarith
      have hLeL : ∀ x ∈ annTriSet (q₀, q₁, M), inner ℝ w_sep x + d_sep ≤ 0 := by
        refine convexHull_min (t := {x : R3 | inner ℝ w_sep x + d_sep ≤ 0}) ?_ ?_
        · intro x hx; change inner ℝ w_sep x + d_sep ≤ 0; rw [hEv]
          rcases hx with rfl | rfl | rfl; linarith [hIq0]; linarith; linarith [hIM]
        · intro x hx y hy α β hα hβ hαβ
          change inner ℝ w_sep x + d_sep ≤ 0 at hx
          change inner ℝ w_sep y + d_sep ≤ 0 at hy
          change inner ℝ w_sep (α • x + β • y) + d_sep ≤ 0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hd : d_sep = (α + β) * d_sep := by rw [hαβ, one_mul]
          nlinarith
      have hGeR : ∀ x ∈ annTriSet (q₀, M, q₂), 0 ≤ inner ℝ w_sep x + d_sep := by
        refine convexHull_min (t := {x : R3 | 0 ≤ inner ℝ w_sep x + d_sep}) ?_ ?_
        · intro x hx; change 0 ≤ inner ℝ w_sep x + d_sep; rw [hEv]
          rcases hx with rfl | rfl | rfl; linarith [hIq0]; linarith [hIM]; linarith
        · intro x hx y hy α β hα hβ hαβ
          change 0 ≤ inner ℝ w_sep x + d_sep at hx
          change 0 ≤ inner ℝ w_sep y + d_sep at hy
          change 0 ≤ inner ℝ w_sep (α • x + β • y) + d_sep
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hd : d_sep = (α + β) * d_sep := by rw [hαβ, one_mul]
          nlinarith
      have hInterHull : annTriSet (q₀, q₁, M) ∩ annTriSet (q₀, M, q₂) = convexHull ℝ ({q₀, M} : Set R3) := by
        apply Set.Subset.antisymm
        · rintro x ⟨hxL, hxR⟩
          have hx0 : inner ℝ (-w_sep) x + (-d_sep) = 0 := by
            have h := le_antisymm (hLeL x hxL) (hGeR x hxR)
            rw [inner_neg_left]; linarith
          have hZ := exposed_zero_inter_tri (q₀, q₁, M) (-w_sep) (-d_sep)
            (by rw [hEvNeg, hIq0]; norm_num) (by rw [hEvNeg]; linarith) (by rw [hEvNeg, hIM]; norm_num)
          have hx_mem : x ∈ annTriSet (q₀, q₁, M) ∩ {z : R3 | inner ℝ (-w_sep) z + (-d_sep) = 0} := ⟨hxL, hx0⟩
          rw [hZ] at hx_mem
          refine convexHull_mono ?_ hx_mem
          rintro z ⟨hz_v, hz_z⟩
          change inner ℝ (-w_sep) z + (-d_sep) = 0 at hz_z
          rw [hEvNeg] at hz_z
          rcases hz_v with rfl | rfl | rfl; simp; (exfalso; linarith); simp
        · exact Set.subset_inter
            (convexHull_mono (by rintro z (rfl | rfl) <;> simp))
            (convexHull_mono (by rintro z (rfl | rfl) <;> simp))
      have hVertInter : ({q₀, q₁, M} : Set R3) ∩ {q₀, M, q₂} = {q₀, M} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · rcases h2 with h | h | h
            · exfalso; rw [h] at hq1_neg; simp at hq1_neg
            · exfalso; rw [h] at hq1_neg; linarith [hIM]
            · exfalso; rw [h] at hq1_neg; linarith [hq2_pos]
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp
      have hVertNe : ({q₀, q₁, M} : Set R3) ≠ {q₀, M, q₂} := by
        intro hEq
        have hq1_in : q₁ ∈ ({q₀, M} : Set R3) := by
          rw [← hVertInter]; exact ⟨by simp, hEq ▸ by simp⟩
        rcases hq1_in with h | h
        · rw [h] at hq1_neg; simp at hq1_neg
        · rw [h] at hq1_neg; linarith [hIM]
      have hq0_ne_M : q₀ ≠ M := by
        intro hEq; apply hCrL; rw [← hEq, sub_self]; ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
      have hOpenSeg : openSegment ℝ q₀ M ⊆ surfTriOpen (q₀, q₁, q₂) := by
        rw [openSegment_eq_image]
        rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
        dsimp only
        have hEq : (1 - s) • q₀ + s • M =
            (1 - s) • q₀ + (s * (1 - lam)) • q₁ + (s * lam) • q₂ := by
          rw [← hM_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]
        exact pos_bary_mem_surfTriOpen (q₀, q₁, q₂) hNC (1 - s) (s * (1 - lam)) (s * lam)
          (by linarith) (mul_pos hs0 (by linarith)) (mul_pos hs0 hlam0) (by ring)
      exact ⟨hNCL, hNCR, hUnion, hInterHull, hVertInter, hVertNe, hq0_ne_M, hOpenSeg⟩
    have loneSplit_props : ∀ (q₀ q₁ q₂ M₁ M₂ : R3),
        ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
        M₁ ∈ openSegment ℝ q₀ q₁ →
        M₂ ∈ openSegment ℝ q₀ q₂ →
        let τ₁ : AnnTri3 := (q₀, M₁, M₂)
        let τ₂ : AnnTri3 := (M₁, q₁, q₂)
        let τ₃ : AnnTri3 := (M₁, q₂, M₂)
        let L : List AnnTri3 := [τ₁, τ₂, τ₃]
        L.Nodup ∧
        (∀ τ ∈ L, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
        annTriSet τ₁ ∪ annTriSet τ₂ ∪ annTriSet τ₃ = annTriSet (q₀, q₁, q₂) ∧
        (∀ τa ∈ L, ∀ τb ∈ L, τa ≠ τb →
          ({τa.1, τa.2.1, τa.2.2} : Set R3) ≠ {τb.1, τb.2.1, τb.2.2}) ∧
        (∀ τa ∈ L, ∀ τb ∈ L,
          annTriSet τa ∩ annTriSet τb =
            convexHull ℝ (({τa.1, τa.2.1, τa.2.2} : Set R3) ∩ {τb.1, τb.2.1, τb.2.2})) ∧
        M₁ ≠ M₂ ∧ q₂ ≠ M₁ ∧
        openSegment ℝ M₁ M₂ ⊆ surfTriOpen (q₀, q₁, q₂) ∧
        openSegment ℝ q₂ M₁ ⊆ surfTriOpen (q₀, q₁, q₂) := by
      intro q₀ q₁ q₂ M₁ M₂ hNC hM₁ hM₂
      have hNC_rot2 : ¬ Collinear ℝ ({q₂, q₀, q₁} : Set R3) :=
        ((rotTri_props (tcpp_rotTri (q₀, q₁, q₂))).2.2.2.2).mpr
          (((rotTri_props (q₀, q₁, q₂)).2.2.2.2).mpr hNC)
      have hHull_rot2 : annTriSet (q₂, q₀, q₁) = annTriSet (q₀, q₁, q₂) :=
        ((rotTri_props (tcpp_rotTri (q₀, q₁, q₂))).2.1).trans (rotTri_props (q₀, q₁, q₂)).2.1
      have hOpen_rot2 : surfTriOpen (q₂, q₀, q₁) = surfTriOpen (q₀, q₁, q₂) :=
        ((rotTri_props (tcpp_rotTri (q₀, q₁, q₂))).2.2.2.1).trans (rotTri_props (q₀, q₁, q₂)).2.2.2.1
      obtain ⟨hNC_TA0, hNC_TB0, hUnion1, hInter1, hVertInter1, _, hq2_ne_M1, hOpenSeg_q2M1⟩ :=
        vertexSplit_props q₂ q₀ q₁ M₁ hNC_rot2 hM₁
      rw [hHull_rot2] at hUnion1
      rw [hOpen_rot2] at hOpenSeg_q2M1
      have hNC_TA : ¬ Collinear ℝ ({M₁, q₂, q₀} : Set R3) :=
        ((rotTri_props (tcpp_rotTri (q₂, q₀, M₁))).2.2.2.2).mpr
          (((rotTri_props (q₂, q₀, M₁)).2.2.2.2).mpr hNC_TA0)
      have hHull_TA : annTriSet (M₁, q₂, q₀) = annTriSet (q₂, q₀, M₁) :=
        ((rotTri_props (tcpp_rotTri (q₂, q₀, M₁))).2.1).trans (rotTri_props (q₂, q₀, M₁)).2.1
      have hNC_τ₂ : ¬ Collinear ℝ ({M₁, q₁, q₂} : Set R3) :=
        ((rotTri_props (q₂, M₁, q₁)).2.2.2.2).mpr hNC_TB0
      have hHull_τ₂ : annTriSet (M₁, q₁, q₂) = annTriSet (q₂, M₁, q₁) :=
        (rotTri_props (q₂, M₁, q₁)).2.1
      have hM₂_symm : M₂ ∈ openSegment ℝ q₂ q₀ := by rwa [openSegment_symm]
      obtain ⟨hNC_τ₃, hNC_τ₁0, hUnion2, hInter2, hVertInter2, hVertNe_31, hM1_ne_M2, hOpenSeg_M1M2_TA⟩ :=
        vertexSplit_props M₁ q₂ q₀ M₂ hNC_TA hM₂_symm
      have hNC_τ₁ : ¬ Collinear ℝ ({q₀, M₁, M₂} : Set R3) :=
        ((rotTri_props (tcpp_rotTri (M₁, M₂, q₀))).2.2.2.2).mpr
          (((rotTri_props (M₁, M₂, q₀)).2.2.2.2).mpr hNC_τ₁0)
      have hHull_τ₁ : annTriSet (q₀, M₁, M₂) = annTriSet (M₁, M₂, q₀) :=
        ((rotTri_props (tcpp_rotTri (M₁, M₂, q₀))).2.1).trans (rotTri_props (M₁, M₂, q₀)).2.1
      have hOpenSeg_M1M2 : openSegment ℝ M₁ M₂ ⊆ surfTriOpen (q₀, q₁, q₂) := by
        refine Set.Subset.trans hOpenSeg_M1M2_TA ?_
        have hSub_TA : ({M₁, q₂, q₀} : Set R3) ⊆ annTriSet (q₀, q₁, q₂) := by
          rw [← hUnion1, ← hHull_TA]
          exact Set.Subset.trans (subset_convexHull ℝ _) Set.subset_union_left
        exact subtri_open_subset (q₀, q₁, q₂) (M₁, q₂, q₀) hNC hNC_TA hSub_TA
      have hUnionAll : annTriSet (q₀, M₁, M₂) ∪ annTriSet (M₁, q₁, q₂) ∪ annTriSet (M₁, q₂, M₂) =
          annTriSet (q₀, q₁, q₂) := by
        rw [hHull_τ₁, hHull_τ₂]
        calc annTriSet (M₁, M₂, q₀) ∪ annTriSet (q₂, M₁, q₁) ∪ annTriSet (M₁, q₂, M₂)
            = (annTriSet (M₁, q₂, M₂) ∪ annTriSet (M₁, M₂, q₀)) ∪ annTriSet (q₂, M₁, q₁) := by
                ext x; simp only [Set.mem_union]; tauto
          _ = annTriSet (q₂, q₀, M₁) ∪ annTriSet (q₂, M₁, q₁) := by rw [hUnion2, hHull_TA]
          _ = annTriSet (q₀, q₁, q₂) := hUnion1
      have hInter_13 : annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₂, M₂) =
          convexHull ℝ (({q₀, M₁, M₂} : Set R3) ∩ {M₁, q₂, M₂}) := by
        have hV : ({q₀, M₁, M₂} : Set R3) = {M₁, M₂, q₀} := by ext z; simp; tauto
        rw [hHull_τ₁, Set.inter_comm (annTriSet _), hInter2, hV,
            Set.inter_comm ({M₁, M₂, q₀} : Set R3), hVertInter2]
      have hM₂_not_seg_q2M1 : M₂ ∉ segment ℝ M₁ q₂ := by
        intro hmem
        have hSub2 : ({M₁, q₂, M₂} : Set R3) ⊆ segment ℝ M₁ q₂ := by
          intro z hz; rcases hz with hz | hz | hz <;> rw [hz]
          · exact left_mem_segment ℝ M₁ q₂
          · exact right_mem_segment ℝ M₁ q₂
          · exact hmem
        apply hNC_τ₃
        have hColSeg : Collinear ℝ (segment ℝ M₁ q₂) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨M₁, q₂ - M₁, ?_⟩
          rw [segment_eq_image]; rintro _ ⟨θ, _, rfl⟩; refine ⟨θ, ?_⟩
          ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact hColSeg.subset hSub2
      have hq0_not_seg_q2M1 : q₀ ∉ segment ℝ M₁ q₂ := by
        intro hmem
        have hSub2 : ({M₁, q₂, q₀} : Set R3) ⊆ segment ℝ M₁ q₂ := by
          intro z hz; rcases hz with hz | hz | hz <;> rw [hz]
          · exact left_mem_segment ℝ M₁ q₂
          · exact right_mem_segment ℝ M₁ q₂
          · exact hmem
        apply hNC_TA
        have hColSeg : Collinear ℝ (segment ℝ M₁ q₂) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨M₁, q₂ - M₁, ?_⟩
          rw [segment_eq_image]; rintro _ ⟨θ, _, rfl⟩; refine ⟨θ, ?_⟩
          ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact hColSeg.subset hSub2
      have hSub_τ₁_TA : ({q₀, M₁, M₂} : Set R3) ⊆ annTriSet (M₁, q₂, q₀) := by
        rw [← hUnion2]
        refine Set.Subset.trans ?_ (Set.Subset.trans (subset_convexHull ℝ _) Set.subset_union_right)
        intro z hz; simp at hz ⊢; tauto
      have hSub_τ₃_TA : ({M₁, q₂, M₂} : Set R3) ⊆ annTriSet (M₁, q₂, q₀) := by
        rw [← hUnion2]
        exact Set.Subset.trans (subset_convexHull ℝ _) Set.subset_union_left
      have hSegEqPair : convexHull ℝ ({q₂, M₁} : Set R3) = convexHull ℝ ({M₁, q₂} : Set R3) := by
        congr 1; ext z; simp [or_comm]
      have hInter_12 : annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₁, q₂) =
          convexHull ℝ (({q₀, M₁, M₂} : Set R3) ∩ {M₁, q₁, q₂}) := by
        have h1_in_TA : annTriSet (q₀, M₁, M₂) ⊆ annTriSet (q₂, q₀, M₁) :=
          hHull_TA ▸ convexHull_min hSub_τ₁_TA (convex_convexHull ℝ _)
        have hSubSeg : annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₁, q₂) ⊆ convexHull ℝ ({M₁, q₂} : Set R3) := by
          rw [← hSegEqPair, ← hInter1, hHull_τ₂]
          exact Set.inter_subset_inter_left _ h1_in_TA
        have hFace1 := subtri_inter_face (M₁, q₂, q₀) hNC_TA (q₀, M₁, M₂) hSub_τ₁_TA
          {M₁, q₂} (by intro z hz; simp at hz ⊢; tauto)
        have hV1_seg : ({q₀, M₁, M₂} : Set R3) ∩ convexHull ℝ ({M₁, q₂} : Set R3) = {M₁} := by
          rw [convexHull_pair (𝕜 := ℝ)]
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hz1, hz⟩
            rcases hz1 with hz1 | hz1 | hz1
            · rw [hz1] at hz; exact False.elim (hq0_not_seg_q2M1 hz)
            · exact hz1
            · rw [hz1] at hz; exact False.elim (hM₂_not_seg_q2M1 hz)
          · intro hz; rw [hz]; exact ⟨Or.inr (Or.inl rfl), left_mem_segment ℝ M₁ q₂⟩
        have hV12 : ({q₀, M₁, M₂} : Set R3) ∩ {M₁, q₁, q₂} = {M₁} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hz1, hz2⟩
            have hz_in : z ∈ annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₁, q₂) :=
              ⟨subset_convexHull ℝ _ hz1, subset_convexHull ℝ _ hz2⟩
            have hz_M1 : z ∈ annTriSet (q₀, M₁, M₂) ∩ convexHull ℝ ({M₁, q₂} : Set R3) :=
              ⟨subset_convexHull ℝ _ hz1, hSubSeg hz_in⟩
            rw [hFace1, hV1_seg, convexHull_singleton] at hz_M1
            exact hz_M1
          · intro hz; rw [hz]; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        rw [hV12, convexHull_singleton]
        apply Set.Subset.antisymm
        · intro x hx
          have hx' : x ∈ annTriSet (q₀, M₁, M₂) ∩ convexHull ℝ ({M₁, q₂} : Set R3) := ⟨hx.1, hSubSeg hx⟩
          rw [hFace1, hV1_seg, convexHull_singleton] at hx'
          exact hx'
        · intro x hx; rw [hx]
          exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
      have hInter_32 : annTriSet (M₁, q₂, M₂) ∩ annTriSet (M₁, q₁, q₂) =
          convexHull ℝ (({M₁, q₂, M₂} : Set R3) ∩ {M₁, q₁, q₂}) := by
        have h3_in_TA : annTriSet (M₁, q₂, M₂) ⊆ annTriSet (q₂, q₀, M₁) :=
          hHull_TA ▸ convexHull_min hSub_τ₃_TA (convex_convexHull ℝ _)
        have hSubSeg : annTriSet (M₁, q₂, M₂) ∩ annTriSet (M₁, q₁, q₂) ⊆ convexHull ℝ ({M₁, q₂} : Set R3) := by
          rw [← hSegEqPair, ← hInter1, hHull_τ₂]
          exact Set.inter_subset_inter_left _ h3_in_TA
        have hV32 : ({M₁, q₂, M₂} : Set R3) ∩ {M₁, q₁, q₂} = {M₁, q₂} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hz3, hz2⟩
            have hz_in : z ∈ annTriSet (M₁, q₂, M₂) ∩ annTriSet (M₁, q₁, q₂) :=
              ⟨subset_convexHull ℝ _ hz3, subset_convexHull ℝ _ hz2⟩
            rcases hz3 with hz3 | hz3 | hz3
            · exact Or.inl hz3
            · exact Or.inr hz3
            · exfalso
              have hz_seg := hSubSeg hz_in
              rw [hz3, convexHull_pair (𝕜 := ℝ)] at hz_seg
              exact hM₂_not_seg_q2M1 hz_seg
          · intro hz; rcases hz with hz | hz <;> rw [hz] <;> simp
        rw [hV32]
        apply Set.Subset.antisymm hSubSeg
        exact Set.subset_inter
          (convexHull_mono (by intro z hz; rcases hz with hz | hz <;> rw [hz] <;> simp))
          (convexHull_mono (by intro z hz; rcases hz with hz | hz <;> rw [hz] <;> simp))
      have hVertNe_12 : ({q₀, M₁, M₂} : Set R3) ≠ {M₁, q₁, q₂} := by
        intro hEq
        have hHullEq : annTriSet (q₀, M₁, M₂) = annTriSet (M₁, q₁, q₂) := by simp [annTriSet, hEq]
        have hcent := centroid_mem_surfTriOpen (q₀, M₁, M₂) hNC_τ₁
        have hInInter : triCentroid (q₀, M₁, M₂) ∈ annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₁, q₂) :=
          ⟨hcent.1, hHullEq ▸ hcent.1⟩
        rw [hInter_12] at hInInter
        have hSubEdge : ({q₀, M₁, M₂} : Set R3) ∩ {M₁, q₁, q₂} ⊆ {q₀, M₁} := by
          intro z hz
          have : z ∈ convexHull ℝ (({q₀, M₁, M₂} : Set R3) ∩ {M₁, q₁, q₂}) := subset_convexHull ℝ _ hz
          rw [← hInter_12] at this
          have hSubSeg : annTriSet (q₀, M₁, M₂) ∩ annTriSet (M₁, q₁, q₂) ⊆ convexHull ℝ ({M₁, q₂} : Set R3) := by
            rw [← hSegEqPair, ← hInter1, hHull_τ₂]
            exact Set.inter_subset_inter_left _ (hHull_TA ▸ convexHull_min hSub_τ₁_TA (convex_convexHull ℝ _))
          have hz_seg := hSubSeg this
          rw [convexHull_pair (𝕜 := ℝ)] at hz_seg
          rcases hz.1 with hz1 | hz1 | hz1 <;> rw [hz1] at hz_seg ⊢
          · simp
          · simp
          · exact False.elim (hM₂_not_seg_q2M1 hz_seg)
        exact hcent.2 (Or.inl (Or.inl (convexHull_pair (𝕜 := ℝ) q₀ M₁ ▸ convexHull_mono hSubEdge hInInter)))
      have hVertNe_23 : ({M₁, q₁, q₂} : Set R3) ≠ {M₁, q₂, M₂} := by
        intro hEq
        have hM2_in : M₂ ∈ ({M₁, q₁, q₂} : Set R3) := hEq.symm ▸ by simp
        have hM2_in_both : M₂ ∈ annTriSet (M₁, q₂, M₂) ∩ annTriSet (M₁, q₁, q₂) :=
          ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ hM2_in⟩
        have hSubSeg : annTriSet (M₁, q₂, M₂) ∩ annTriSet (M₁, q₁, q₂) ⊆ convexHull ℝ ({M₁, q₂} : Set R3) := by
          rw [← hSegEqPair, ← hInter1, hHull_τ₂]
          exact Set.inter_subset_inter_left _ (hHull_TA ▸ convexHull_min hSub_τ₃_TA (convex_convexHull ℝ _))
        have hseg := hSubSeg hM2_in_both
        rw [convexHull_pair (𝕜 := ℝ)] at hseg
        exact hM₂_not_seg_q2M1 hseg
      have hVertNe_13 : ({q₀, M₁, M₂} : Set R3) ≠ {M₁, q₂, M₂} := by
        intro hEq
        apply hVertNe_31
        dsimp only
        rw [← hEq]; ext z; simp; tauto
      let setOf3 : AnnTri3 → Set R3 := fun t => {t.1, t.2.1, t.2.2}
      have hNodup : ([(q₀, M₁, M₂), (M₁, q₁, q₂), (M₁, q₂, M₂)] : List AnnTri3).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h)
          · exact hVertNe_12 (congrArg setOf3 h)
          · exact hVertNe_13 (congrArg setOf3 h)
        · simp only [List.mem_singleton]
          exact fun h => hVertNe_23 (congrArg setOf3 h)
      refine ⟨hNodup, ?_, hUnionAll, ?_, ?_, hM1_ne_M2, hq2_ne_M1, hOpenSeg_M1M2, hOpenSeg_q2M1⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl; exact hNC_τ₁; exact hNC_τ₂; exact hNC_τ₃
      · intro τa hτa τb hτb hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτa hτb
        rcases hτa with rfl | rfl | rfl <;> rcases hτb with rfl | rfl | rfl
        all_goals try exact False.elim (hne rfl)
        · exact hVertNe_12
        · exact hVertNe_13
        · exact hVertNe_12.symm
        · exact hVertNe_23
        · exact hVertNe_13.symm
        · exact hVertNe_23.symm
      · intro τa hτa τb hτb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτa hτb
        rcases hτa with rfl | rfl | rfl <;> rcases hτb with rfl | rfl | rfl
        · simp [annTriSet]
        · exact hInter_12
        · exact hInter_13
        · rw [Set.inter_comm, hInter_12, Set.inter_comm]
        · simp [annTriSet]
        · rw [Set.inter_comm, hInter_32, Set.inter_comm]
        · rw [Set.inter_comm, hInter_13, Set.inter_comm]
        · exact hInter_32
        · simp [annTriSet]
    have CutTriSpec_rot : ∀ {w : R3} {b : ℝ} {t : AnnTri3} {L : List AnnTri3},
        tcpp_CutTriSpec w b (tcpp_rotTri t) L → tcpp_CutTriSpec w b t L := by
      intro w b t L h
      obtain ⟨hV, hH, _, hO, _⟩ := rotTri_props t
      rcases h with ⟨hNe, hNd, hNC, hU, hNo2, hInt, hSign, hProv, ⟨chords, hChNd, hChOpen, hPerm⟩⟩
      refine ⟨hNe, hNd, hNC, hU.trans hH, hNo2, hInt, hSign, ?_, ⟨chords, hChNd, ?_, ?_⟩⟩
      · intro τ hτ z hz
        rcases hProv τ hτ z hz with hzV | ⟨e, he, hsp, hze⟩
        · exact Or.inl (hV ▸ hzV)
        · right
          refine ⟨e, ?_, hsp, hze⟩
          simp only [tcpp_rotTri, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
          tauto
      · intro c hc
        exact ⟨(hChOpen c hc).1, hO ▸ (hChOpen c hc).2⟩
      · refine hPerm.trans (List.Perm.append_right _ ?_)
        simp only [tcpp_rotTri, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← List.append_assoc]
        exact List.perm_append_comm
    have signDef_of_verts : ∀ (w : R3) (b : ℝ) (τ : AnnTri3),
        ((inner ℝ w τ.1 ≤ b ∧ inner ℝ w τ.2.1 ≤ b ∧ inner ℝ w τ.2.2 ≤ b) ∨
         (b ≤ inner ℝ w τ.1 ∧ b ≤ inner ℝ w τ.2.1 ∧ b ≤ inner ℝ w τ.2.2)) →
        (∀ x ∈ annTriSet τ, inner ℝ w x ≤ b) ∨ (∀ x ∈ annTriSet τ, b ≤ inner ℝ w x) := by
      intro w b τ h
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left
        refine convexHull_min (t := {x : R3 | inner ℝ w x ≤ b}) ?_ ?_
        · intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
        · intro x hx y hy α β hα hβ hαβ
          change inner ℝ w x ≤ b at hx; change inner ℝ w y ≤ b at hy
          change inner ℝ w (α • x + β • y) ≤ b
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hb : b = (α + β) * b := by rw [hαβ, one_mul]
          nlinarith
      · right
        refine convexHull_min (t := {x : R3 | b ≤ inner ℝ w x}) ?_ ?_
        · intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
        · intro x hx y hy α β hα hβ hαβ
          change b ≤ inner ℝ w x at hx; change b ≤ inner ℝ w y at hy
          change b ≤ inner ℝ w (α • x + β • y)
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hb : b = (α + β) * b := by rw [hαβ, one_mul]
          nlinarith
    have CutTriSpec_vertexSplit : ∀ (w : R3) (b : ℝ) (q₀ q₁ q₂ : R3),
        ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
        inner ℝ w q₀ - b = 0 →
        (inner ℝ w q₁ - b) * (inner ℝ w q₂ - b) < 0 →
        let M := edgeRoot w b q₁ q₂
        tcpp_CutTriSpec w b (q₀, q₁, q₂) [(q₀, q₁, M), (q₀, M, q₂)] := by
      intro w b q₀ q₁ q₂ hNC hq0 h12
      let M := edgeRoot w b q₁ q₂
      obtain ⟨hM_open, hM_zero, _, _, _, _, _⟩ := edgeRoot_props w b q₁ q₂ h12
      obtain ⟨hNCL, hNCR, hUnion, hInter, hVInter, hVNe, hq0_ne_M, hOpenChord⟩ :=
        vertexSplit_props q₀ q₁ q₂ M hNC hM_open
      let setOf3 : AnnTri3 → Set R3 := fun t => {t.1, t.2.1, t.2.2}
      have hNeLR : ((q₀, q₁, M) : AnnTri3) ≠ (q₀, M, q₂) :=
        fun h => hVNe (congrArg setOf3 h)
      refine ⟨by simp,
        List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; exact hNeLR, List.nodup_singleton _⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl; exact hNCL; exact hNCR
      · rw [← hUnion]
        ext x
        simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
        exact ⟨fun ⟨τ, hτ, hx⟩ => by rcases hτ with rfl | rfl; exact Or.inl hx; exact Or.inr hx,
          fun h => by rcases h with h | h; exact ⟨_, Or.inl rfl, h⟩; exact ⟨_, Or.inr rfl, h⟩⟩
      · intro τ₁ hτ₁ τ₂ hτ₂ hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₁ hτ₂
        rcases hτ₁ with rfl | rfl <;> rcases hτ₂ with rfl | rfl
        · exact False.elim (hne rfl)
        · exact hVNe
        · exact hVNe.symm
        · exact False.elim (hne rfl)
      · intro τ₁ hτ₁ τ₂ hτ₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₁ hτ₂
        rcases hτ₁ with rfl | rfl <;> rcases hτ₂ with rfl | rfl
        · simp [annTriSet]
        · rw [hInter, hVInter]
        · rw [Set.inter_comm, hInter, Set.inter_comm ({q₀, M, q₂} : Set R3), hVInter]
        · simp [annTriSet]
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · apply signDef_of_verts
          rcases le_total (inner ℝ w q₁) b with hle | hge
          · exact Or.inl ⟨by linarith, hle, by linarith⟩
          · exact Or.inr ⟨by linarith, hge, by linarith⟩
        · apply signDef_of_verts
          rcases le_total (inner ℝ w q₂) b with hle | hge
          · exact Or.inl ⟨by linarith, by linarith, hle⟩
          · exact Or.inr ⟨by linarith, by linarith, hge⟩
      · intro τ hτ z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;> rcases hz with hz | hz | hz <;> rw [hz]
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(q₁, q₂), by simp, h12, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(q₁, q₂), by simp, h12, rfl⟩
        · exact Or.inl (by simp)
      · refine ⟨[(q₀, M)], ?_, ?_, ?_⟩
        · rw [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, List.nodup_singleton _⟩
          simp only [List.mem_singleton, Prod.swap, Prod.mk.injEq]
          exact fun h => hq0_ne_M h.1
        · intro c hc; simp only [List.mem_singleton] at hc; rw [hc]
          exact ⟨hq0_ne_M, hOpenChord⟩
        · have h01_n : ¬ ((inner ℝ w q₀ - b) * (inner ℝ w q₁ - b) < 0) := by rw [hq0]; norm_num
          have h20_n : ¬ ((inner ℝ w q₂ - b) * (inner ℝ w q₀ - b) < 0) := by rw [hq0]; norm_num
          have hs01 : tcpp_splitEdgeLocal w b (q₀, q₁) = [(q₀, q₁)] := by
            unfold tcpp_splitEdgeLocal; simp [h01_n]
          have hs12 : tcpp_splitEdgeLocal w b (q₁, q₂) = [(q₁, M), (M, q₂)] := by
            unfold tcpp_splitEdgeLocal; simp [h12, M]
          have hs20 : tcpp_splitEdgeLocal w b (q₂, q₀) = [(q₂, q₀)] := by
            unfold tcpp_splitEdgeLocal; simp [h20_n]
          simp only [annDirEdges, List.flatMap_cons, List.flatMap_nil, hs01, hs12, hs20,
            List.map_cons, List.map_nil, Prod.swap, List.cons_append, List.nil_append]
          refine List.Perm.cons _ (List.Perm.cons _ ?_)
          change ([(M, q₀), (q₀, M)] ++ [(M, q₂), (q₂, q₀)]).Perm
            ([(M, q₂), (q₂, q₀)] ++ [(q₀, M), (M, q₀)])
          exact List.perm_append_comm.trans (List.Perm.append_left _ (List.Perm.swap _ _ _))
    have CutTriSpec_loneSplit : ∀ (w : R3) (b : ℝ) (q₀ q₁ q₂ : R3),
        ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
        (inner ℝ w q₀ - b) * (inner ℝ w q₁ - b) < 0 →
        (inner ℝ w q₀ - b) * (inner ℝ w q₂ - b) < 0 →
        let M₁ := edgeRoot w b q₀ q₁
        let M₂ := edgeRoot w b q₀ q₂
        tcpp_CutTriSpec w b (q₀, q₁, q₂) [(q₀, M₁, M₂), (M₁, q₁, q₂), (M₁, q₂, M₂)] := by
      intro w b q₀ q₁ q₂ hNC h01 h02
      let M₁ := edgeRoot w b q₀ q₁
      let M₂ := edgeRoot w b q₀ q₂
      have h12_pos : 0 < (inner ℝ w q₁ - b) * (inner ℝ w q₂ - b) := by
        have hq0_ne : inner ℝ w q₀ - b ≠ 0 := fun h => by rw [h, zero_mul] at h01; exact lt_irrefl 0 h01
        have hq0_sq : 0 < (inner ℝ w q₀ - b) ^ 2 := sq_pos_of_ne_zero hq0_ne
        have hprod : 0 < ((inner ℝ w q₀ - b) * (inner ℝ w q₁ - b)) *
            ((inner ℝ w q₀ - b) * (inner ℝ w q₂ - b)) := mul_pos_of_neg_of_neg h01 h02
        have heq : ((inner ℝ w q₀ - b) * (inner ℝ w q₁ - b)) *
            ((inner ℝ w q₀ - b) * (inner ℝ w q₂ - b)) =
            (inner ℝ w q₀ - b) ^ 2 * ((inner ℝ w q₁ - b) * (inner ℝ w q₂ - b)) := by ring
        rw [heq] at hprod
        exact (mul_pos_iff_of_pos_left hq0_sq).mp hprod
      obtain ⟨hM₁_open, hM₁_zero, _, _, _, _, _⟩ := edgeRoot_props w b q₀ q₁ h01
      obtain ⟨hM₂_open, hM₂_zero, _, _, _, _, _⟩ := edgeRoot_props w b q₀ q₂ h02
      obtain ⟨hNd, hNC_L, hUnion, hNo2, hInter, hM1_ne_M2, hq2_ne_M1, hOpen_M1M2, hOpen_q2M1⟩ :=
        loneSplit_props q₀ q₁ q₂ M₁ M₂ hNC hM₁_open hM₂_open
      have hq2_ne_M2 : q₂ ≠ M₂ := by
        intro hEq
        have h0 : inner ℝ w M₂ - b = 0 := hM₂_zero
        rw [← hEq] at h0; rw [h0, mul_zero] at h02; exact lt_irrefl 0 h02
      refine ⟨by simp, hNd, hNC_L, ?_, hNo2, hInter, ?_, ?_, ?_⟩
      · rw [← hUnion]
        ext x
        simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
        exact ⟨fun ⟨τ, hτ, hx⟩ => by
            rcases hτ with rfl | rfl | rfl; exact Or.inl (Or.inl hx); exact Or.inl (Or.inr hx); exact Or.inr hx,
          fun h => by
            rcases h with (h | h) | h
            · exact ⟨_, Or.inl rfl, h⟩
            · exact ⟨_, Or.inr (Or.inl rfl), h⟩
            · exact ⟨_, Or.inr (Or.inr rfl), h⟩⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · apply signDef_of_verts
          rcases le_total (inner ℝ w q₀) b with hle | hge
          · exact Or.inl ⟨hle, by linarith, by linarith⟩
          · exact Or.inr ⟨hge, by linarith, by linarith⟩
        · apply signDef_of_verts
          rcases le_total (inner ℝ w q₁) b with hle | hge
          · have hq1_neg : inner ℝ w q₁ - b < 0 :=
              lt_of_le_of_ne (by linarith) (fun h0 => by rw [h0, zero_mul] at h12_pos; exact lt_irrefl 0 h12_pos)
            exact Or.inl ⟨by linarith, hle, by nlinarith⟩
          · have hq1_pos : 0 < inner ℝ w q₁ - b :=
              lt_of_le_of_ne (by linarith) (fun h0 => by rw [← h0, zero_mul] at h12_pos; exact lt_irrefl 0 h12_pos)
            exact Or.inr ⟨by linarith, hge, by nlinarith⟩
        · apply signDef_of_verts
          rcases le_total (inner ℝ w q₂) b with hle | hge
          · exact Or.inl ⟨by linarith, hle, by linarith⟩
          · exact Or.inr ⟨by linarith, hge, by linarith⟩
      · have h20 : (inner ℝ w q₂ - b) * (inner ℝ w q₀ - b) < 0 := by linarith
        have hM₂_symm : M₂ = edgeRoot w b q₂ q₀ := edgeRoot_symm w b q₀ q₂
        intro τ hτ z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl <;> rcases hz with hz | hz | hz <;> rw [hz]
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(q₀, q₁), by simp, h01, rfl⟩
        · exact Or.inr ⟨(q₂, q₀), by simp, h20, hM₂_symm⟩
        · exact Or.inr ⟨(q₀, q₁), by simp, h01, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(q₀, q₁), by simp, h01, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨(q₂, q₀), by simp, h20, hM₂_symm⟩
      · refine ⟨[(M₁, M₂), (q₂, M₁)], ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, Prod.swap, List.cons_append, List.nil_append]
          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_singleton]
          refine ⟨?_, ?_, ?_, trivial⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · exact hq2_ne_M1 h.symm
            · exact hM1_ne_M2 h
            · exact hq2_ne_M2 h.symm
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hq2_ne_M2 h
            · exact hq2_ne_M1 h
          · exact fun ⟨h, _⟩ => hM1_ne_M2 h.symm
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨hM1_ne_M2, hOpen_M1M2⟩
          · exact ⟨hq2_ne_M1, hOpen_q2M1⟩
        · have h12_n : ¬ ((inner ℝ w q₁ - b) * (inner ℝ w q₂ - b) < 0) := not_lt.mpr (le_of_lt h12_pos)
          have h20 : (inner ℝ w q₂ - b) * (inner ℝ w q₀ - b) < 0 := by linarith
          have hs01 : tcpp_splitEdgeLocal w b (q₀, q₁) = [(q₀, M₁), (M₁, q₁)] := by
            unfold tcpp_splitEdgeLocal; simp [h01, M₁]
          have hs12 : tcpp_splitEdgeLocal w b (q₁, q₂) = [(q₁, q₂)] := by
            unfold tcpp_splitEdgeLocal; simp [h12_n]
          have hs20 : tcpp_splitEdgeLocal w b (q₂, q₀) = [(q₂, M₂), (M₂, q₀)] := by
            unfold tcpp_splitEdgeLocal; simp [h20, edgeRoot_symm w b q₂ q₀, M₂]
          simp only [annDirEdges, List.flatMap_cons, List.flatMap_nil, hs01, hs12, hs20,
            List.map_cons, List.map_nil, Prod.swap, List.cons_append, List.nil_append]
          refine List.Perm.cons _ ?_
          let e1 := (M₁, M₂); let e2 := (M₂, q₀); let e3 := (M₁, q₁); let e4 := (q₁, q₂)
          let e5 := (q₂, M₁); let e6 := (M₁, q₂); let e7 := (q₂, M₂); let e8 := (M₂, M₁)
          change [e1, e2, e3, e4, e5, e6, e7, e8].Perm [e3, e4, e7, e2, e1, e5, e8, e6]
          have p1 : [e1, e2, e3, e4, e5, e6, e7, e8].Perm ([e3, e4] ++ [e1, e2, e5, e6, e7, e8]) := by
            change ([e1, e2] ++ ([e3, e4] ++ [e5, e6, e7, e8])).Perm
              ([e3, e4] ++ ([e1, e2] ++ [e5, e6, e7, e8]))
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          refine p1.trans (List.Perm.cons _ (List.Perm.cons _ ?_))
          have p2 : [e1, e2, e5, e6, e7, e8].Perm ([e7, e8] ++ [e1, e2, e5, e6]) := by
            change ([e1, e2, e5, e6] ++ [e7, e8]).Perm ([e7, e8] ++ [e1, e2, e5, e6])
            exact List.perm_append_comm
          refine p2.trans (List.Perm.cons _ ?_)
          have p3 : [e8, e1, e2, e5, e6].Perm [e1, e2, e5, e8, e6] := by
            change ([e8] ++ ([e1, e2, e5] ++ [e6])).Perm ([e1, e2, e5] ++ ([e8] ++ [e6]))
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact p3.trans (List.Perm.swap _ _ _)
    have cutTriByPlane_spec : ∀ (w : R3) (b : ℝ) (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        tcpp_CutTriSpec w b t (cutTriByPlane w b t) := by
      intro w b t hNC
      rcases t with ⟨p₀, p₁, p₂⟩
      unfold cutTriByPlane
      dsimp only
      split_ifs with hb1 hb2 hb3 hb4 hb5 hb6 <;>
        simp only [decide_eq_true_eq] at *
      · refine ⟨by simp, List.nodup_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hNC
        · ext x; simp
        · intro τ₁ hτ₁ τ₂ hτ₂ hne
          rw [List.mem_singleton.mp hτ₁, List.mem_singleton.mp hτ₂] at hne
          exact False.elim (hne rfl)
        · intro τ₁ hτ₁ τ₂ hτ₂
          rw [List.mem_singleton.mp hτ₁, List.mem_singleton.mp hτ₂]
          simp [annTriSet]
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          apply signDef_of_verts
          rcases hb1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
          · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
          · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
        · intro τ hτ z hz; rw [List.mem_singleton.mp hτ] at hz; exact Or.inl hz
        · refine ⟨[], by simp, fun _ hc => False.elim (List.not_mem_nil hc), ?_⟩
          have hn01 : ¬ ((inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0) := by
            rcases hb1 with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> intro hneg <;> nlinarith
          have hn12 : ¬ ((inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0) := by
            rcases hb1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> intro hneg <;> nlinarith
          have hn20 : ¬ ((inner ℝ w p₂ - b) * (inner ℝ w p₀ - b) < 0) := by
            rcases hb1 with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> intro hneg <;> nlinarith
          have hs01 : tcpp_splitEdgeLocal w b (p₀, p₁) = [(p₀, p₁)] := by
            unfold tcpp_splitEdgeLocal; simp [hn01]
          have hs12 : tcpp_splitEdgeLocal w b (p₁, p₂) = [(p₁, p₂)] := by
            unfold tcpp_splitEdgeLocal; simp [hn12]
          have hs20 : tcpp_splitEdgeLocal w b (p₂, p₀) = [(p₂, p₀)] := by
            unfold tcpp_splitEdgeLocal; simp [hn20]
          simp [annDirEdges, hs01, hs12, hs20]
      · have h12 : (inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0 := by
          by_contra hge; push Not at hge
          apply hb1
          rcases lt_trichotomy (inner ℝ w p₁ - b) 0 with h1n | h1z | h1p
          · right; exact ⟨by linarith, le_of_lt h1n, by nlinarith⟩
          · rcases le_total 0 (inner ℝ w p₂ - b) with h2p | h2n
            · left; exact ⟨by linarith, by linarith, h2p⟩
            · right; exact ⟨by linarith, by linarith, h2n⟩
          · left; exact ⟨by linarith, le_of_lt h1p, by nlinarith⟩
        exact CutTriSpec_vertexSplit w b p₀ p₁ p₂ hNC hb2 h12
      · have h20 : (inner ℝ w p₂ - b) * (inner ℝ w p₀ - b) < 0 := by
          by_contra hge; push Not at hge
          apply hb1
          rcases lt_trichotomy (inner ℝ w p₂ - b) 0 with h2n | h2z | h2p
          · right; exact ⟨by nlinarith, by linarith, le_of_lt h2n⟩
          · rcases le_total 0 (inner ℝ w p₀ - b) with h0p | h0n
            · left; exact ⟨h0p, by linarith, by linarith⟩
            · right; exact ⟨h0n, by linarith, by linarith⟩
          · left; exact ⟨by nlinarith, by linarith, le_of_lt h2p⟩
        have hNC1 : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) := ((rotTri_props (p₀, p₁, p₂)).2.2.2.2).mpr hNC
        exact CutTriSpec_rot (CutTriSpec_vertexSplit w b p₁ p₂ p₀ hNC1 hb3 h20)
      · have h01 : (inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0 := by
          by_contra hge; push Not at hge
          apply hb1
          rcases lt_trichotomy (inner ℝ w p₀ - b) 0 with h0n | h0z | h0p
          · right; exact ⟨le_of_lt h0n, by nlinarith, by linarith⟩
          · exact False.elim (hb2 h0z)
          · left; exact ⟨le_of_lt h0p, by nlinarith, by linarith⟩
        have hNC2 : ¬ Collinear ℝ ({p₂, p₀, p₁} : Set R3) :=
          ((rotTri_props (tcpp_rotTri (p₀, p₁, p₂))).2.2.2.2).mpr (((rotTri_props (p₀, p₁, p₂)).2.2.2.2).mpr hNC)
        exact CutTriSpec_rot (CutTriSpec_rot (CutTriSpec_vertexSplit w b p₂ p₀ p₁ hNC2 hb4 h01))
      · exact CutTriSpec_loneSplit w b p₀ p₁ p₂ hNC hb5.1 hb5.2
      · have hNC1 : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) := ((rotTri_props (p₀, p₁, p₂)).2.2.2.2).mpr hNC
        exact CutTriSpec_rot (CutTriSpec_loneSplit w b p₁ p₂ p₀ hNC1 hb6.1 hb6.2)
      · have h20_21 : (inner ℝ w p₂ - b) * (inner ℝ w p₀ - b) < 0 ∧
            (inner ℝ w p₂ - b) * (inner ℝ w p₁ - b) < 0 := by
          rcases lt_or_gt_of_ne hb2 with h0n | h0p <;>
            rcases lt_or_gt_of_ne hb3 with h1n | h1p <;>
            rcases lt_or_gt_of_ne hb4 with h2n | h2p
          · exact False.elim (hb1 (Or.inr ⟨le_of_lt h0n, le_of_lt h1n, le_of_lt h2n⟩))
          · exact ⟨mul_neg_of_pos_of_neg h2p h0n, mul_neg_of_pos_of_neg h2p h1n⟩
          · exact False.elim (hb6 ⟨mul_neg_of_pos_of_neg h1p h2n, mul_neg_of_pos_of_neg h1p h0n⟩)
          · exact False.elim (hb5 ⟨mul_neg_of_neg_of_pos h0n h1p, mul_neg_of_neg_of_pos h0n h2p⟩)
          · exact False.elim (hb5 ⟨mul_neg_of_pos_of_neg h0p h1n, mul_neg_of_pos_of_neg h0p h2n⟩)
          · exact False.elim (hb6 ⟨mul_neg_of_neg_of_pos h1n h2p, mul_neg_of_neg_of_pos h1n h0p⟩)
          · exact ⟨mul_neg_of_neg_of_pos h2n h0p, mul_neg_of_neg_of_pos h2n h1p⟩
          · exact False.elim (hb1 (Or.inl ⟨le_of_lt h0p, le_of_lt h1p, le_of_lt h2p⟩))
        have hNC2 : ¬ Collinear ℝ ({p₂, p₀, p₁} : Set R3) :=
          ((rotTri_props (tcpp_rotTri (p₀, p₁, p₂))).2.2.2.2).mpr (((rotTri_props (p₀, p₁, p₂)).2.2.2.2).mpr hNC)
        exact CutTriSpec_rot (CutTriSpec_rot (CutTriSpec_loneSplit w b p₂ p₀ p₁ hNC2 h20_21.1 h20_21.2))
    clear CutTriSpec_rot signDef_of_verts CutTriSpec_vertexSplit CutTriSpec_loneSplit loneSplit_props vertexSplit_props
    have three_distinct_of_not_collinear : ∀ (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t hNC
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply hNC; rw [h, Set.insert_eq_of_mem (by simp)]; exact collinear_pair ℝ _ _
      · intro h; apply hNC; rw [h, Set.insert_comm, Set.insert_eq_of_mem (by simp)]; exact collinear_pair ℝ _ _
      · intro h; apply hNC; rw [h]
        have hEq : ({t.1, t.2.1, t.1} : Set R3) = {t.1, t.2.1} := by ext z; simp; tauto
        rw [hEq]; exact collinear_pair ℝ _ _
    have three_distinct_subset_eq : ∀ {a b c d e f : R3},
        a ≠ b → b ≠ c → c ≠ a →
        ({a, b, c} : Set R3) ⊆ {d, e, f} →
        ({a, b, c} : Set R3) = {d, e, f} := by
      intro a b c d e f hab hbc hca hSub
      apply Set.Subset.antisymm hSub
      have ha : a = d ∨ a = e ∨ a = f := by simpa using hSub (by simp)
      have hb : b = d ∨ b = e ∨ b = f := by simpa using hSub (by simp)
      have hc : c = d ∨ c = e ∨ c = f := by simpa using hSub (by simp)
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
      all_goals try exact False.elim (hab (ha.trans hb.symm))
      all_goals try exact False.elim (hbc (hb.trans hc.symm))
      all_goals try exact False.elim (hca (hc.trans ha.symm))
      all_goals (intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; rw [ha, hb, hc]; tauto)
    have openSegment_mem_face_imp_endpoints : ∀ (t : AnnTri3),
        ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∀ (I : Set R3), I ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∀ (u v z : R3), u ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        z ∈ openSegment ℝ u v →
        z ∈ convexHull ℝ I →
        u ∈ I ∧ v ∈ I := by
      intro t hNC I hI u v z hu hv hz_open hz_hull
      have hOne : ∀ (x y : R3), x ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
          y ∈ ({t.1, t.2.1, t.2.2} : Set R3) → z ∈ openSegment ℝ x y → x ∈ I := by
        intro x y hx hy hzo
        by_contra hx_not
        rw [openSegment_eq_image] at hzo
        rcases hzo with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
        dsimp only at hθ_eq
        have hExOpp : ∃ (w_f : R3) (d_f : ℝ),
            0 < inner ℝ w_f x + d_f ∧
            0 ≤ inner ℝ w_f y + d_f ∧
            ∀ q ∈ I, inner ℝ w_f q + d_f = 0 := by
          rcases hx with hx | hx | hx
          · have hNC1 : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := ((rotTri_props t).2.2.2.2).mpr hNC
            obtain ⟨w_f, d_f, hb0, hc0, ha_pos, hnn⟩ := tri_inward_edge_functional t.2.1 t.2.2 t.1 hNC1
            have hEq1 : annTriSet (t.2.1, t.2.2, t.1) = annTriSet t := (rotTri_props t).2.1
            rw [hEq1] at hnn
            refine ⟨w_f, d_f, hx ▸ ha_pos, hnn y (subset_convexHull ℝ _ hy), fun q hq => ?_⟩
            rcases hI hq with hq1 | hq2 | hq3
            · exact False.elim (hx_not (hx.trans hq1.symm ▸ hq))
            · rw [hq2]; exact hb0
            · rw [hq3]; exact hc0
          · have hNC2 : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) :=
              ((rotTri_props (tcpp_rotTri t)).2.2.2.2).mpr (((rotTri_props t).2.2.2.2).mpr hNC)
            obtain ⟨w_f, d_f, hc0, ha0, hb_pos, hnn⟩ := tri_inward_edge_functional t.2.2 t.1 t.2.1 hNC2
            have hEq2 : annTriSet (t.2.2, t.1, t.2.1) = annTriSet t :=
              ((rotTri_props (tcpp_rotTri t)).2.1).trans (rotTri_props t).2.1
            rw [hEq2] at hnn
            refine ⟨w_f, d_f, hx ▸ hb_pos, hnn y (subset_convexHull ℝ _ hy), fun q hq => ?_⟩
            rcases hI hq with hq1 | hq2 | hq3
            · rw [hq1]; exact ha0
            · exact False.elim (hx_not (hx.trans hq2.symm ▸ hq))
            · rw [hq3]; exact hc0
          · obtain ⟨w_f, d_f, ha0, hb0, hc_pos, hnn⟩ := tri_inward_edge_functional t.1 t.2.1 t.2.2 hNC
            refine ⟨w_f, d_f, hx ▸ hc_pos, hnn y (subset_convexHull ℝ _ hy), fun q hq => ?_⟩
            rcases hI hq with hq1 | hq2 | hq3
            · rw [hq1]; exact ha0
            · rw [hq2]; exact hb0
            · exact False.elim (hx_not (hx.trans hq3.symm ▸ hq))
        obtain ⟨w_f, d_f, hx_pos, hy_nn, hI_zero⟩ := hExOpp
        have hz_zero : inner ℝ w_f z + d_f = 0 := by
          refine convexHull_min (t := {q : R3 | inner ℝ w_f q + d_f = 0}) hI_zero ?_ hz_hull
          intro q₁ hq₁ q₂ hq₂ α β _ _ hαβ
          change inner ℝ w_f q₁ + d_f = 0 at hq₁
          change inner ℝ w_f q₂ + d_f = 0 at hq₂
          change inner ℝ w_f (α • q₁ + β • q₂) + d_f = 0
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          linear_combination α * hq₁ + β * hq₂ - d_f * hαβ
        have hz_pos : 0 < inner ℝ w_f z + d_f := by
          rw [← hθ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hlin : (1 - θ) * inner ℝ w_f x + θ * inner ℝ w_f y + d_f =
              (1 - θ) * (inner ℝ w_f x + d_f) + θ * (inner ℝ w_f y + d_f) := by ring
          rw [hlin]
          have h1θ : 0 < 1 - θ := by linarith
          nlinarith
        linarith
      exact ⟨hOne u v hu hv hz_open, hOne v u hv hu (openSegment_symm ℝ u v ▸ hz_open)⟩
    have cutSurfByPlane_spec : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
        S ≠ [] → caps_IsConfSurf2 S →
        let S₁ := cutSurfByPlane w b S
        S₁ ≠ [] ∧
        caps_IsConfSurf2 S₁ ∧
        annSurfCarrier S₁ = annSurfCarrier S ∧
        annBdryCarrier S₁ = annBdryCarrier S ∧
        (∀ τ ∈ S₁, ∃ t ∈ S, annTriSet τ ⊆ annTriSet t) ∧
        (∀ τ ∈ S₁,
          (∀ x ∈ annTriSet τ, inner ℝ w x ≤ b) ∨
          (∀ x ∈ annTriSet τ, b ≤ inner ℝ w x)) := by
      intro w b S hS_ne hConf
      classical
      let S₁ := cutSurfByPlane w b S
      have hSpecT : ∀ t ∈ S, tcpp_CutTriSpec w b t (cutTriByPlane w b t) :=
        fun t ht => cutTriByPlane_spec w b t (hConf.2.2.1 t ht)
      have hS₁_ne : S₁ ≠ [] := by
        obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil S hS_ne
        obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil _ (hSpecT t₀ ht₀).1
        exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨t₀, ht₀, hτ₀⟩)
      have hSubParent : ∀ t ∈ S, ∀ τ ∈ cutTriByPlane w b t, annTriSet τ ⊆ annTriSet t := by
        intro t ht τ hτ x hx
        rw [← (hSpecT t ht).2.2.2.1]
        exact Set.mem_iUnion₂.mpr ⟨τ, hτ, hx⟩
      have hRef : ∀ τ ∈ S₁, ∃ t ∈ S, annTriSet τ ⊆ annTriSet t := by
        intro τ hτ
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_t⟩
        exact ⟨t, ht, hSubParent t ht τ hτ_t⟩
      have hSign : ∀ τ ∈ S₁,
          (∀ x ∈ annTriSet τ, inner ℝ w x ≤ b) ∨ (∀ x ∈ annTriSet τ, b ≤ inner ℝ w x) := by
        intro τ hτ
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_t⟩
        exact (hSpecT t ht).2.2.2.2.2.2.1 τ hτ_t
      have hSurfEq : annSurfCarrier S₁ = annSurfCarrier S := by
        ext x
        simp only [annSurfCarrier, S₁, cutSurfByPlane, List.mem_flatMap, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨τ, ⟨t, ht, hτ_t⟩, hx⟩
          exact ⟨t, ht, hSubParent t ht τ hτ_t hx⟩
        · rintro ⟨t, ht, hx⟩
          rw [← (hSpecT t ht).2.2.2.1] at hx
          obtain ⟨τ, hτ_t, hx_τ⟩ := Set.mem_iUnion₂.mp hx
          exact ⟨τ, ⟨t, ht, hτ_t⟩, hx_τ⟩
      have hProperInter : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
          ¬ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2}) := by
        intro t₁ ht₁ t₂ ht₂ hne hSub
        obtain ⟨hd1, hd2, hd3⟩ := three_distinct_of_not_collinear t₁ (hConf.2.2.1 t₁ ht₁)
        exact hConf.2.2.2.1 t₁ ht₁ t₂ ht₂ hne (three_distinct_subset_eq hd1 hd2 hd3 hSub)
      have hDisjOpenTri : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
          Disjoint (surfTriOpen t₁) (annTriSet t₂) := by
        intro t₁ ht₁ t₂ ht₂ hne
        rw [Set.disjoint_left]
        rintro x ⟨hx_hull1, hx_not_e1⟩ hx_hull2
        have hx_inter : x ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hx_hull1, hx_hull2⟩
        rw [hConf.2.2.2.2 t₁ ht₁ t₂ ht₂] at hx_inter
        let I := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}
        have hNotAll : ¬ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2}) :=
          hProperInter t₁ ht₁ t₂ ht₂ hne
        by_cases h1 : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
        · by_cases h2 : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
          · have h3 : t₁.2.2 ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
              fun h3 => hNotAll (by rintro z (rfl | rfl | rfl) <;> assumption)
            have hISub : I ⊆ {t₁.1, t₁.2.1} := by
              rintro z ⟨rfl | rfl | rfl, hz⟩; simp; simp; exact False.elim (h3 hz)
            exact hx_not_e1 (Or.inl (Or.inl (convexHull_pair (𝕜 := ℝ) t₁.1 t₁.2.1 ▸ convexHull_mono hISub hx_inter)))
          · have hISub : I ⊆ {t₁.2.2, t₁.1} := by
              rintro z ⟨rfl | rfl | rfl, hz⟩; simp; exact False.elim (h2 hz); simp
            exact hx_not_e1 (Or.inr (convexHull_pair (𝕜 := ℝ) t₁.2.2 t₁.1 ▸ convexHull_mono hISub hx_inter))
        · have hISub : I ⊆ {t₁.2.1, t₁.2.2} := by
            rintro z ⟨rfl | rfl | rfl, hz⟩; exact False.elim (h1 hz); simp; simp
          exact hx_not_e1 (Or.inl (Or.inr (convexHull_pair (𝕜 := ℝ) t₁.2.1 t₁.2.2 ▸ convexHull_mono hISub hx_inter)))
      have hCrossVertNe : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
          ∀ τ₁ ∈ cutTriByPlane w b t₁, ∀ τ₂ ∈ cutTriByPlane w b t₂,
            ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ≠ {τ₂.1, τ₂.2.1, τ₂.2.2} := by
        intro t₁ ht₁ t₂ ht₂ hne τ₁ hτ₁ τ₂ hτ₂ hSetEq
        have hNC_τ₁ := (hSpecT t₁ ht₁).2.2.1 τ₁ hτ₁
        have hSub₁ : ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ⊆ annTriSet t₁ :=
          Set.Subset.trans (subset_convexHull ℝ _) (hSubParent t₁ ht₁ τ₁ hτ₁)
        have hcent_open1 : triCentroid τ₁ ∈ surfTriOpen t₁ :=
          subtri_open_subset t₁ τ₁ (hConf.2.2.1 t₁ ht₁) hNC_τ₁ hSub₁
            (centroid_mem_surfTriOpen τ₁ hNC_τ₁)
        have hHullEq : annTriSet τ₁ = annTriSet τ₂ := by simp [annTriSet, hSetEq]
        have hcent_t2 : triCentroid τ₁ ∈ annTriSet t₂ :=
          hSubParent t₂ ht₂ τ₂ hτ₂ (hHullEq ▸ (centroid_mem_surfTriOpen τ₁ hNC_τ₁).1)
        exact Set.disjoint_left.mp (hDisjOpenTri t₁ ht₁ t₂ ht₂ hne) hcent_open1 hcent_t2
      have hS₁_nodup : S₁.Nodup := by
        dsimp [S₁, cutSurfByPlane]
        rw [List.nodup_flatMap]
        refine ⟨fun t ht => (hSpecT t ht).2.1, ?_⟩
        refine hConf.1.pairwise_of_forall_ne fun t₁ ht₁ t₂ ht₂ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro τ hτ₁ hτ₂
        exact hCrossVertNe t₁ ht₁ t₂ ht₂ hne τ hτ₁ τ hτ₂ rfl
      have hS₁_no2 : ∀ τ₁ ∈ S₁, ∀ τ₂ ∈ S₁, τ₁ ≠ τ₂ →
          ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ≠ {τ₂.1, τ₂.2.1, τ₂.2.2} := by
        intro τ₁ hτ₁ τ₂ hτ₂ hne
        rcases List.mem_flatMap.mp hτ₁ with ⟨t₁, ht₁, hτ₁_t⟩
        rcases List.mem_flatMap.mp hτ₂ with ⟨t₂, ht₂, hτ₂_t⟩
        by_cases ht_eq : t₁ = t₂
        · subst ht_eq
          exact (hSpecT t₁ ht₁).2.2.2.2.1 τ₁ hτ₁_t τ₂ hτ₂_t hne
        · exact hCrossVertNe t₁ ht₁ t₂ ht₂ ht_eq τ₁ hτ₁_t τ₂ hτ₂_t
      have hS₁_nonCol : ∀ τ ∈ S₁, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
        intro τ hτ
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_t⟩
        exact (hSpecT t ht).2.2.1 τ hτ_t
      have hVertOnSharedEdge : ∀ t ∈ S, ∀ τ ∈ cutTriByPlane w b t,
          ∀ u v : R3, u ≠ v → ({u, v} : Set R3) ⊆ {t.1, t.2.1, t.2.2} →
          ∀ z ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ u v,
            z = u ∨ z = v ∨ ((inner ℝ w u - b) * (inner ℝ w v - b) < 0 ∧ z = edgeRoot w b u v) := by
        intro t ht τ hτ_t u v huv huv_sub z ⟨hz_τ, hz_seg⟩
        have hNC_t := hConf.2.2.1 t ht
        rcases (hSpecT t ht).2.2.2.2.2.2.2.1 τ hτ_t z hz_τ with hz_orig | ⟨e, he, he_sp, hze⟩
        · by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzu, hzv, _⟩
          have hSub3 : ({u, v, z} : Set R3) ⊆ {t.1, t.2.1, t.2.2} := by
            intro q hq
            rcases hq with rfl | rfl | rfl
            · exact huv_sub (by simp)
            · exact huv_sub (by simp)
            · exact hz_orig
          have hEqT := three_distinct_subset_eq huv hzv.symm hzu hSub3
          apply hNC_t
          rw [← hEqT]
          have hColSeg : Collinear ℝ (segment ℝ u v) := by
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨u, v - u, ?_⟩
            rw [segment_eq_image]; rintro _ ⟨θ, _, rfl⟩; refine ⟨θ, ?_⟩
            ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          refine hColSeg.subset ?_
          intro q hq; rcases hq with hq | hq | hq <;> rw [hq]
          · exact left_mem_segment ℝ u v
          · exact right_mem_segment ℝ u v
          · exact hz_seg
        · obtain ⟨hz_open_e, _, _, _, _, _, _⟩ := edgeRoot_props w b e.1 e.2 he_sp
          rw [← hze] at hz_open_e
          have he_sub : ({e.1, e.2} : Set R3) ⊆ {t.1, t.2.1, t.2.2} := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> (intro q hq; simp at hq ⊢; tauto)
          have ⟨he1_uv, he2_uv⟩ := openSegment_mem_face_imp_endpoints t hNC_t {u, v} huv_sub
            e.1 e.2 z (he_sub (by simp)) (he_sub (by simp)) hz_open_e
            (convexHull_pair (𝕜 := ℝ) u v ▸ hz_seg)
          have he_ne : e.1 ≠ e.2 := fun h => by rw [h] at he_sp; nlinarith [sq_nonneg (inner ℝ w e.2 - b)]
          rcases he1_uv with h1 | h1 <;> rcases he2_uv with h2 | h2
          · exact False.elim (he_ne (h1.trans h2.symm))
          · right; right; rw [h1, h2] at he_sp hze; exact ⟨he_sp, hze⟩
          · right; right; rw [h1, h2] at he_sp hze
            exact ⟨by linarith, hze.trans (edgeRoot_symm w b v u)⟩
          · exact False.elim (he_ne (h1.trans h2.symm))
      have hS₁_inter : ∀ τ₁ ∈ S₁, ∀ τ₂ ∈ S₁,
          annTriSet τ₁ ∩ annTriSet τ₂ =
            convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) := by
        intro τ₁ hτ₁ τ₂ hτ₂
        rcases List.mem_flatMap.mp hτ₁ with ⟨t₁, ht₁, hτ₁_t⟩
        rcases List.mem_flatMap.mp hτ₂ with ⟨t₂, ht₂, hτ₂_t⟩
        by_cases ht_eq : t₁ = t₂
        · subst ht_eq
          exact (hSpecT t₁ ht₁).2.2.2.2.2.1 τ₁ hτ₁_t τ₂ hτ₂_t
        · let I : Set R3 := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}
          let F : Set R3 := convexHull ℝ I
          have hSub₁ : ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ⊆ annTriSet t₁ :=
            Set.Subset.trans (subset_convexHull ℝ _) (hSubParent t₁ ht₁ τ₁ hτ₁_t)
          have hSub₂ : ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ⊆ annTriSet t₂ :=
            Set.Subset.trans (subset_convexHull ℝ _) (hSubParent t₂ ht₂ τ₂ hτ₂_t)
          have hInterF : annTriSet τ₁ ∩ annTriSet τ₂ = (annTriSet τ₁ ∩ F) ∩ (annTriSet τ₂ ∩ F) := by
            have hF_eq : annTriSet t₁ ∩ annTriSet t₂ = F := hConf.2.2.2.2 t₁ ht₁ t₂ ht₂
            ext x
            exact ⟨fun ⟨hx1, hx2⟩ =>
              have hxF : x ∈ F := hF_eq ▸ ⟨hSubParent t₁ ht₁ τ₁ hτ₁_t hx1, hSubParent t₂ ht₂ τ₂ hτ₂_t hx2⟩
              ⟨⟨hx1, hxF⟩, ⟨hx2, hxF⟩⟩,
              fun ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ => ⟨hx1, hx2⟩⟩
          rw [hInterF,
              subtri_inter_face t₁ (hConf.2.2.1 t₁ ht₁) τ₁ hSub₁ I Set.inter_subset_left,
              subtri_inter_face t₂ (hConf.2.2.1 t₂ ht₂) τ₂ hSub₂ I Set.inter_subset_right]
          let A₁ : Set R3 := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ F
          let A₂ : Set R3 := ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ F
          have hA_inter : A₁ ∩ A₂ = ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2} := by
            have hF_eq : annTriSet t₁ ∩ annTriSet t₂ = F := hConf.2.2.2.2 t₁ ht₁ t₂ ht₂
            ext z
            exact ⟨fun ⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩ => ⟨hz1, hz2⟩,
              fun ⟨hz1, hz2⟩ =>
                have hzF : z ∈ F := hF_eq ▸ ⟨hSub₁ hz1, hSub₂ hz2⟩
                ⟨⟨hz1, hzF⟩, ⟨hz2, hzF⟩⟩⟩
          change convexHull ℝ A₁ ∩ convexHull ℝ A₂ = _
          rw [← hA_inter]
          have hNotAll := hProperInter t₁ ht₁ t₂ ht₂ ht_eq
          have hPairSub : ∃ u v : R3, u ≠ v ∧ I ⊆ ({u, v} : Set R3) := by
            obtain ⟨hd1, hd2, hd3⟩ := three_distinct_of_not_collinear t₁ (hConf.2.2.1 t₁ ht₁)
            by_cases hm1 : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
            · by_cases hm2 : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
              · have hm3 : t₁.2.2 ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
                  fun h3 => hNotAll (by rintro z (rfl | rfl | rfl) <;> assumption)
                exact ⟨t₁.1, t₁.2.1, hd1, fun z ⟨hz1, hz2⟩ => by
                  rcases hz1 with rfl | rfl | rfl; simp; simp; exact False.elim (hm3 hz2)⟩
              · exact ⟨t₁.2.2, t₁.1, hd3, fun z ⟨hz1, hz2⟩ => by
                  rcases hz1 with rfl | rfl | rfl; simp; exact False.elim (hm2 hz2); simp⟩
            · exact ⟨t₁.2.1, t₁.2.2, hd2, fun z ⟨hz1, hz2⟩ => by
                rcases hz1 with rfl | rfl | rfl; exact False.elim (hm1 hz2); simp; simp⟩
          obtain ⟨u₀, v₀, huv₀_ne, hI_uv₀⟩ := hPairSub
          by_cases hu₀ : u₀ ∈ I <;> by_cases hv₀ : v₀ ∈ I
          · have hIEq : I = {u₀, v₀} := Set.Subset.antisymm hI_uv₀ (by rintro z (rfl | rfl) <;> assumption)
            have hFEq : F = segment ℝ u₀ v₀ := by dsimp [F]; rw [hIEq, convexHull_pair (𝕜 := ℝ)]
            have huv_t1 : ({u₀, v₀} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := hIEq ▸ Set.inter_subset_left
            have huv_t2 : ({u₀, v₀} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := hIEq ▸ Set.inter_subset_right
            by_cases hsp : (inner ℝ w u₀ - b) * (inner ℝ w v₀ - b) < 0
            · let M := edgeRoot w b u₀ v₀
              obtain ⟨_, _, hM_ne_u, hM_ne_v, _, _, hSegInterM⟩ := edgeRoot_props w b u₀ v₀ hsp
              have hHalfSide : ∀ (t : AnnTri3) (ht : t ∈ S) (τ : AnnTri3) (hτ_t : τ ∈ cutTriByPlane w b t),
                  ({u₀, v₀} : Set R3) ⊆ {t.1, t.2.1, t.2.2} →
                  let A := ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ F
                  A ⊆ ({u₀, M} : Set R3) ∨ A ⊆ ({M, v₀} : Set R3) := by
                intro t ht τ hτ_t huv_sub A
                have hSub3 : A ⊆ {u₀, M, v₀} := by
                  intro z hz
                  have hz' : z ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ u₀ v₀ := by
                    simpa only [A, hFEq] using hz
                  rcases hVertOnSharedEdge t ht τ hτ_t u₀ v₀ huv₀_ne huv_sub z hz' with h | h | ⟨_, h⟩ <;>
                    rw [h] <;> simp [M]
                have hNotBoth : ¬ (u₀ ∈ A ∧ v₀ ∈ A) := by
                  rintro ⟨⟨hu_τ, _⟩, ⟨hv_τ, _⟩⟩
                  rcases (hSpecT t ht).2.2.2.2.2.2.1 τ hτ_t with hle | hge
                  · have h1 := hle u₀ (subset_convexHull ℝ _ hu_τ)
                    have h2 := hle v₀ (subset_convexHull ℝ _ hv_τ)
                    nlinarith
                  · have h1 := hge u₀ (subset_convexHull ℝ _ hu_τ)
                    have h2 := hge v₀ (subset_convexHull ℝ _ hv_τ)
                    nlinarith
                by_cases huA : u₀ ∈ A
                · have hvA : v₀ ∉ A := fun hvA => hNotBoth ⟨huA, hvA⟩
                  left; intro z hz
                  rcases hSub3 hz with rfl | rfl | rfl; simp; simp; exact False.elim (hvA hz)
                · right; intro z hz
                  rcases hSub3 hz with rfl | rfl | rfl; exact False.elim (huA hz); simp; simp
              have hSepHalf : ∀ (B₁ B₂ : Set R3), B₁ ⊆ ({u₀, M} : Set R3) → B₂ ⊆ ({M, v₀} : Set R3) →
                  convexHull ℝ B₁ ∩ convexHull ℝ B₂ = convexHull ℝ (B₁ ∩ B₂) := by
                intro B₁ B₂ hB₁ hB₂
                apply Set.Subset.antisymm
                · rintro x ⟨hx₁, hx₂⟩
                  have hx_M : x = M := by
                    have h1 : x ∈ segment ℝ u₀ M := convexHull_pair (𝕜 := ℝ) u₀ M ▸ convexHull_mono hB₁ hx₁
                    have h2 : x ∈ segment ℝ M v₀ := convexHull_pair (𝕜 := ℝ) M v₀ ▸ convexHull_mono hB₂ hx₂
                    exact hSegInterM.subset ⟨h1, h2⟩
                  rw [hx_M] at hx₁ hx₂ ⊢
                  have hM₁ : M ∈ B₁ := by
                    by_contra hnM
                    have hSubU : B₁ ⊆ {u₀} := fun z hz => by
                      rcases hB₁ hz with rfl | rfl; rfl; exact False.elim (hnM hz)
                    have : M ∈ ({u₀} : Set R3) := convexHull_singleton (𝕜 := ℝ) u₀ ▸ convexHull_mono hSubU hx₁
                    exact hM_ne_u this
                  have hM₂ : M ∈ B₂ := by
                    by_contra hnM
                    have hSubV : B₂ ⊆ {v₀} := fun z hz => by
                      rcases hB₂ hz with rfl | rfl; exact False.elim (hnM hz); rfl
                    have : M ∈ ({v₀} : Set R3) := convexHull_singleton (𝕜 := ℝ) v₀ ▸ convexHull_mono hSubV hx₂
                    exact hM_ne_v this
                  exact subset_convexHull ℝ _ ⟨hM₁, hM₂⟩
                · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
                    (convexHull_mono Set.inter_subset_right)
              rcases hHalfSide t₁ ht₁ τ₁ hτ₁_t huv_t1 with h1L | h1R <;>
                rcases hHalfSide t₂ ht₂ τ₂ hτ₂_t huv_t2 with h2L | h2R
              · exact two_pt_hull_inter u₀ M hM_ne_u.symm A₁ A₂ h1L h2L
              · exact hSepHalf A₁ A₂ h1L h2R
              · rw [Set.inter_comm, hSepHalf A₂ A₁ h2L h1R, Set.inter_comm]
              · exact two_pt_hull_inter M v₀ hM_ne_v A₁ A₂ h1R h2R
            · refine two_pt_hull_inter u₀ v₀ huv₀_ne A₁ A₂ ?_ ?_
              · intro z hz
                have hz' : z ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ segment ℝ u₀ v₀ := by
                  simpa only [A₁, hFEq] using hz
                rcases hVertOnSharedEdge t₁ ht₁ τ₁ hτ₁_t u₀ v₀ huv₀_ne huv_t1 z hz' with h | h | ⟨hsp', _⟩
                · rw [h]; simp
                · rw [h]; simp
                · exact False.elim (hsp hsp')
              · intro z hz
                have hz' : z ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ segment ℝ u₀ v₀ := by
                  simpa only [A₂, hFEq] using hz
                rcases hVertOnSharedEdge t₂ ht₂ τ₂ hτ₂_t u₀ v₀ huv₀_ne huv_t2 z hz' with h | h | ⟨hsp', _⟩
                · rw [h]; simp
                · rw [h]; simp
                · exact False.elim (hsp hsp')
          · have hISub : I ⊆ {u₀} := fun z hz => by
              rcases hI_uv₀ hz with h | h; exact h; exact False.elim (hv₀ (h ▸ hz))
            have hFSub : F ⊆ {u₀} := convexHull_singleton (𝕜 := ℝ) u₀ ▸ convexHull_mono hISub
            exact two_pt_hull_inter u₀ v₀ huv₀_ne A₁ A₂
              (fun z hz => Or.inl (hFSub hz.2)) (fun z hz => Or.inl (hFSub hz.2))
          · have hISub : I ⊆ {v₀} := fun z hz => by
              rcases hI_uv₀ hz with h | h; exact False.elim (hu₀ (h ▸ hz)); exact h
            have hFSub : F ⊆ {v₀} := convexHull_singleton (𝕜 := ℝ) v₀ ▸ convexHull_mono hISub
            exact two_pt_hull_inter u₀ v₀ huv₀_ne A₁ A₂
              (fun z hz => Or.inr (hFSub hz.2)) (fun z hz => Or.inr (hFSub hz.2))
          · have hIEmp : I = ∅ := by
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              intro hz; rcases hI_uv₀ hz with h | h
              · exact hu₀ (h ▸ hz)
              · exact hv₀ (h ▸ hz)
            have hFEmp : F = ∅ := by dsimp [F]; rw [hIEmp, convexHull_empty]
            exact two_pt_hull_inter u₀ v₀ huv₀_ne A₁ A₂
              (fun z hz => False.elim (by have h := hz.2; rw [hFEmp] at h; exact h))
              (fun z hz => False.elim (by have h := hz.2; rw [hFEmp] at h; exact h))
      let chordsOf : AnnTri3 → List (R3 × R3) := fun t =>
        if ht : t ∈ S then Classical.choose (hSpecT t ht).2.2.2.2.2.2.2.2 else []
      have hChordsSpec : ∀ t ∈ S,
          (chordsOf t ++ (chordsOf t).map Prod.swap).Nodup ∧
          (∀ c ∈ chordsOf t, c.1 ≠ c.2 ∧ openSegment ℝ c.1 c.2 ⊆ surfTriOpen t) ∧
          (annDirEdges (cutTriByPlane w b t)).Perm
            (([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].flatMap (tcpp_splitEdgeLocal w b)) ++
              (chordsOf t ++ (chordsOf t).map Prod.swap)) := by
        intro t ht
        have hspec := Classical.choose_spec (hSpecT t ht).2.2.2.2.2.2.2.2
        simpa only [chordsOf, dif_pos ht] using hspec
      let P_perim : List (R3 × R3) := (annDirEdges S).flatMap (tcpp_splitEdgeLocal w b)
      let P_chords : List (R3 × R3) := S.flatMap (fun t => chordsOf t ++ (chordsOf t).map Prod.swap)
      have hDirPerm : (annDirEdges S₁).Perm (P_perim ++ P_chords) := by
        have hFlat : ∀ L : List AnnTri3,
            annDirEdges (L.flatMap (cutTriByPlane w b)) =
              L.flatMap (fun t => annDirEdges (cutTriByPlane w b t)) := by
          intro L
          induction L with
          | nil => rfl
          | cons t ts ih =>
            simp only [List.flatMap_cons, annDirEdges, List.flatMap_append]
            exact congrArg _ ih
        dsimp only [S₁, cutSurfByPlane]
        rw [hFlat S]
        have hInd : ∀ L : List AnnTri3, (∀ t ∈ L, t ∈ S) →
            (L.flatMap (fun t => annDirEdges (cutTriByPlane w b t))).Perm
              (((annDirEdges L).flatMap (tcpp_splitEdgeLocal w b)) ++
                L.flatMap (fun t => chordsOf t ++ (chordsOf t).map Prod.swap)) := by
          intro L hL
          induction L with
          | nil => simp [annDirEdges]
          | cons t ts ih =>
            have ht_S : t ∈ S := hL t (by simp)
            have hPerm_t := (hChordsSpec t ht_S).2.2
            have hPerm_ts := ih (fun q hq => hL q (by simp [hq]))
            simp only [List.flatMap_cons, annDirEdges]
            rw [List.flatMap_append]
            set A1 := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].flatMap (tcpp_splitEdgeLocal w b)
            set B1 := chordsOf t ++ (chordsOf t).map Prod.swap
            set A2 := (ts.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]).flatMap (tcpp_splitEdgeLocal w b)
            set B2 := ts.flatMap fun t => chordsOf t ++ (chordsOf t).map Prod.swap
            have hPerm_ts' : (ts.flatMap fun t => annDirEdges (cutTriByPlane w b t)).Perm (A2 ++ B2) := hPerm_ts
            refine (hPerm_t.append hPerm_ts').trans ?_
            rw [List.append_assoc A1 B1 (A2 ++ B2), List.append_assoc A1 A2 (B1 ++ B2),
                ← List.append_assoc B1 A2 B2, ← List.append_assoc A2 B1 B2]
            exact List.Perm.append_left A1 (List.Perm.append_right B2 List.perm_append_comm)
        exact hInd S (fun _ h => h)
      have hChordOpen : ∀ c ∈ P_chords, ∃ t ∈ S, c.1 ≠ c.2 ∧ openSegment ℝ c.1 c.2 ⊆ surfTriOpen t := by
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨t, ht, hc_t⟩
        rcases List.mem_append.mp hc_t with hc_f | hc_s
        · obtain ⟨hne, hsub⟩ := (hChordsSpec t ht).2.1 c hc_f
          exact ⟨t, ht, hne, hsub⟩
        · rcases List.mem_map.mp hc_s with ⟨c₀, hc₀, rfl⟩
          obtain ⟨hne, hsub⟩ := (hChordsSpec t ht).2.1 c₀ hc₀
          exact ⟨t, ht, hne.symm, by simpa [Prod.swap, openSegment_symm] using hsub⟩
      have hOrigEdgeNe : ∀ e ∈ annDirEdges S, e.1 ≠ e.2 := by
        intro e he
        rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
        obtain ⟨hd1, hd2, hd3⟩ := three_distinct_of_not_collinear t (hConf.2.2.1 t ht)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
        rcases he_t with rfl | rfl | rfl <;> assumption
      have hSplitSubOpen : ∀ e ∈ annDirEdges S, ∀ d ∈ tcpp_splitEdgeLocal w b e,
          d.1 ≠ d.2 ∧ openSegment ℝ d.1 d.2 ⊆ openSegment ℝ e.1 e.2 := by
        intro e he d hd
        have he_ne := hOrigEdgeNe e he
        unfold tcpp_splitEdgeLocal at hd
        split_ifs at hd with hsp <;> simp only [decide_eq_true_eq] at hsp
        · obtain ⟨hM_open, _, hM_ne1, hM_ne2, _, _, _⟩ := edgeRoot_props w b e.1 e.2 hsp
          let M := edgeRoot w b e.1 e.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rw [openSegment_eq_image] at hM_open
          rcases hM_open with ⟨lam, ⟨hlam0, hlam1⟩, hM_eq⟩
          dsimp only at hM_eq
          rcases hd with rfl | rfl
          · refine ⟨hM_ne1.symm, ?_⟩
            rw [openSegment_eq_image]
            rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
            dsimp only
            rw [openSegment_eq_image]
            refine ⟨s * lam, ⟨mul_pos hs0 hlam0, by nlinarith⟩, ?_⟩
            dsimp only; rw [← hM_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · refine ⟨hM_ne2, ?_⟩
            rw [openSegment_eq_image]
            rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
            dsimp only
            rw [openSegment_eq_image]
            refine ⟨(1 - s) * lam + s, ⟨by nlinarith, by nlinarith⟩, ?_⟩
            dsimp only; rw [← hM_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · simp only [List.mem_singleton] at hd; rw [hd]
          exact ⟨he_ne, Set.Subset.rfl⟩
      have hPerimNotChord : ∀ d ∈ P_perim, ∀ c ∈ P_chords, d ≠ c := by
        intro d hd c hc hEq
        rcases List.mem_flatMap.mp hd with ⟨e, he, hd_e⟩
        rcases List.mem_flatMap.mp he with ⟨t_e, ht_e, he_te⟩
        obtain ⟨t_c, ht_c, _, hc_open⟩ := hChordOpen c hc
        let mid := midpoint ℝ d.1 d.2
        have hmid_d : mid ∈ openSegment ℝ d.1 d.2 := midpoint_mem_openSegment d.1 d.2
        have hmid_e : mid ∈ segment ℝ e.1 e.2 :=
          openSegment_subset_segment ℝ e.1 e.2 ((hSplitSubOpen e he d hd_e).2 hmid_d)
        have hmid_edges : mid ∈ surfTriEdges t_e := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_te
          rcases he_te with rfl | rfl | rfl
          · exact Or.inl (Or.inl hmid_e)
          · exact Or.inl (Or.inr hmid_e)
          · exact Or.inr hmid_e
        have hmid_c : mid ∈ surfTriOpen t_c := by
          have hm_eq : mid = midpoint ℝ c.1 c.2 := by dsimp [mid]; rw [hEq]
          rw [hm_eq]
          exact hc_open (midpoint_mem_openSegment c.1 c.2)
        by_cases hteq : t_c = t_e
        · subst hteq
          exact hmid_c.2 hmid_edges
        · have hmid_tri_e : mid ∈ annTriSet t_e := by
            rcases hmid_edges with (h | h) | h <;>
              exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h
          exact Set.disjoint_left.mp (hDisjOpenTri t_c ht_c t_e ht_e hteq) hmid_c hmid_tri_e
      have hChordsNodup : P_chords.Nodup := by
        dsimp [P_chords]
        rw [List.nodup_flatMap]
        refine ⟨fun t ht => (hChordsSpec t ht).1, ?_⟩
        refine hConf.1.pairwise_of_forall_ne fun t₁ ht₁ t₂ ht₂ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro c hc₁ hc₂
        have hSubOpen : ∀ (t : AnnTri3) (ht : t ∈ S), c ∈ chordsOf t ++ (chordsOf t).map Prod.swap →
            midpoint ℝ c.1 c.2 ∈ surfTriOpen t := by
          intro t ht hc_m
          rcases List.mem_append.mp hc_m with hcf | hcs
          · exact (hChordsSpec t ht).2.1 c hcf |>.2 (midpoint_mem_openSegment c.1 c.2)
          · rcases List.mem_map.mp hcs with ⟨c₀, hc₀, rfl⟩
            have hsub := (hChordsSpec t ht).2.1 c₀ hc₀ |>.2
            have hmid_sym : midpoint ℝ c₀.2 c₀.1 ∈ openSegment ℝ c₀.1 c₀.2 := by
              rw [openSegment_symm]; exact midpoint_mem_openSegment c₀.2 c₀.1
            exact hsub hmid_sym
        have hm1 := hSubOpen t₁ ht₁ hc₁
        have hm2 := hSubOpen t₂ ht₂ hc₂
        exact Set.disjoint_left.mp (hDisjOpenTri t₁ ht₁ t₂ ht₂ hne) hm1 hm2.1
      have hOpenSegDirEdges : ∀ e₁ ∈ annDirEdges S, ∀ e₂ ∈ annDirEdges S,
          (openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2).Nonempty →
          e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1) := by
        rintro e₁ he₁ e₂ he₂ ⟨z, hz₁, hz₂⟩
        rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁, he₁_t⟩
        rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂, he₂_t⟩
        have hSub1 : ({e₁.1, e₁.2} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁_t
          rcases he₁_t with rfl | rfl | rfl <;> (intro q hq; simp at hq ⊢; tauto)
        have hSub2 : ({e₂.1, e₂.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂_t
          rcases he₂_t with rfl | rfl | rfl <;> (intro q hq; simp at hq ⊢; tauto)
        have hz_in_inter : z ∈ annTriSet t₁ ∩ annTriSet t₂ := by
          refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (hSub1 (by simp)))
              (subset_convexHull ℝ _ (hSub1 (by simp))) (openSegment_subset_segment ℝ _ _ hz₁),
            (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (hSub2 (by simp)))
              (subset_convexHull ℝ _ (hSub2 (by simp))) (openSegment_subset_segment ℝ _ _ hz₂)⟩
        rw [hConf.2.2.2.2 t₁ ht₁ t₂ ht₂] at hz_in_inter
        have ⟨he2_1_I, he2_2_I⟩ := openSegment_mem_face_imp_endpoints t₂ (hConf.2.2.1 t₂ ht₂)
          (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) Set.inter_subset_right
          e₂.1 e₂.2 z (hSub2 (by simp)) (hSub2 (by simp)) hz₂ hz_in_inter
        have he2_in_t1 : ({e₂.1, e₂.2} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
          rintro q (rfl | rfl); exact he2_1_I.1; exact he2_2_I.1
        have hz_hull2 : z ∈ convexHull ℝ ({e₂.1, e₂.2} : Set R3) :=
          convexHull_pair (𝕜 := ℝ) e₂.1 e₂.2 ▸ openSegment_subset_segment ℝ _ _ hz₂
        have ⟨he1_1, he1_2⟩ := openSegment_mem_face_imp_endpoints t₁ (hConf.2.2.1 t₁ ht₁)
          {e₂.1, e₂.2} he2_in_t1 e₁.1 e₁.2 z (hSub1 (by simp)) (hSub1 (by simp)) hz₁ hz_hull2
        have hne1 := hOrigEdgeNe e₁ he₁
        rcases he1_1 with h1 | h1 <;> rcases he1_2 with h2 | h2
        · exact False.elim (hne1 (h1.trans h2.symm))
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
        · exact False.elim (hne1 (h1.trans h2.symm))
      have hSplitNodupSelf : ∀ e ∈ annDirEdges S, (tcpp_splitEdgeLocal w b e).Nodup ∧
          ∀ d ∈ tcpp_splitEdgeLocal w b e, (d.2, d.1) ∉ tcpp_splitEdgeLocal w b e := by
        intro e he
        have he_ne := hOrigEdgeNe e he
        unfold tcpp_splitEdgeLocal
        split_ifs with hsp <;> simp only [decide_eq_true_eq] at hsp
        · obtain ⟨_, _, hM1, hM2, _, _, _⟩ := edgeRoot_props w b e.1 e.2 hsp
          refine ⟨List.nodup_cons.mpr ⟨by simp [Prod.mk.injEq, hM1.symm], List.nodup_singleton _⟩, ?_⟩
          intro d hd hswap
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hswap
          rcases hd with rfl | rfl <;> rcases hswap with h | h <;>
            simp only [Prod.mk.injEq] at h
          · exact hM1 h.1
          · exact he_ne h.2
          · exact he_ne h.1.symm
          · exact hM2 h.2
        · refine ⟨List.nodup_singleton _, ?_⟩
          intro d hd hswap
          simp only [List.mem_singleton] at hd hswap
          rw [hd] at hswap
          exact he_ne (congrArg Prod.fst hswap).symm
      have hSplitDisjOther : ∀ e₁ ∈ annDirEdges S, ∀ e₂ ∈ annDirEdges S, e₁ ≠ e₂ →
          List.Disjoint (tcpp_splitEdgeLocal w b e₁) (tcpp_splitEdgeLocal w b e₂) := by
        intro e₁ he₁ e₂ he₂ hne
        rw [List.disjoint_left]
        intro d hd₁ hd₂
        have hm1 := (hSplitSubOpen e₁ he₁ d hd₁).2 (midpoint_mem_openSegment d.1 d.2)
        have hm2 := (hSplitSubOpen e₂ he₂ d hd₂).2 (midpoint_mem_openSegment d.1 d.2)
        rcases hOpenSegDirEdges e₁ he₁ e₂ he₂ ⟨_, hm1, hm2⟩ with heq | hswap_e
        · exact hne heq
        · have he₁_ne := hOrigEdgeNe e₁ he₁
          rcases e₂ with ⟨u, v⟩
          dsimp only at hswap_e
          subst hswap_e
          unfold tcpp_splitEdgeLocal at hd₁ hd₂
          by_cases hsp : (inner ℝ w u - b) * (inner ℝ w v - b) < 0
          · have hsp' : (inner ℝ w v - b) * (inner ℝ w u - b) < 0 := by linarith
            simp only [decide_eq_true_eq, hsp, hsp', ↓reduceIte, edgeRoot_symm w b v u,
              List.mem_cons, List.not_mem_nil, or_false] at hd₁ hd₂
            obtain ⟨_, _, hMu, hMv, _, _, _⟩ := edgeRoot_props w b u v hsp
            rcases hd₁ with rfl | rfl <;> rcases hd₂ with h | h <;> simp only [Prod.mk.injEq] at h
            · exact he₁_ne h.1
            · exact hMv h.2
            · exact hMu h.1
            · exact he₁_ne h.2.symm
          · have hsp' : ¬ ((inner ℝ w v - b) * (inner ℝ w u - b) < 0) := by intro hn; exact hsp (by linarith)
            simp only [decide_eq_true_eq, hsp, hsp', ↓reduceIte, List.mem_singleton] at hd₁ hd₂
            rw [hd₁] at hd₂
            exact he₁_ne (congrArg Prod.fst hd₂)
      have hPerimNodup : P_perim.Nodup := by
        dsimp [P_perim]
        rw [List.nodup_flatMap]
        exact ⟨fun e he => (hSplitNodupSelf e he).1,
          hConf.2.1.pairwise_of_forall_ne fun e₁ he₁ e₂ he₂ hne => hSplitDisjOther e₁ he₁ e₂ he₂ hne⟩
      have hDirS₁_nodup : (annDirEdges S₁).Nodup :=
        hDirPerm.nodup_iff.mpr (List.nodup_append.mpr ⟨hPerimNodup, hChordsNodup, hPerimNotChord⟩)
      have hSwapInChords : ∀ c ∈ P_chords, (c.2, c.1) ∈ P_chords := by
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨t, ht, hc_t⟩
        refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
        rcases List.mem_append.mp hc_t with hcf | hcs
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hcf, rfl⟩)
        · rcases List.mem_map.mp hcs with ⟨c₀, hc₀, rfl⟩
          exact List.mem_append_left _ hc₀
      have hBdryEdgesIff : ∀ d : R3 × R3,
          d ∈ annBdryEdges S₁ ↔ ∃ e ∈ annBdryEdges S, d ∈ tcpp_splitEdgeLocal w b e := by
        intro d
        simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq, hDirPerm.mem_iff, List.mem_append]
        constructor
        · rintro ⟨hd_in | hd_ch, hd_noswap⟩
          · rcases List.mem_flatMap.mp hd_in with ⟨e, he_dir, hd_e⟩
            refine ⟨e, ⟨he_dir, ?_⟩, hd_e⟩
            intro he_swap
            apply hd_noswap
            left
            refine List.mem_flatMap.mpr ⟨(e.2, e.1), he_swap, ?_⟩
            unfold tcpp_splitEdgeLocal at hd_e ⊢
            by_cases hsp : (inner ℝ w e.1 - b) * (inner ℝ w e.2 - b) < 0
            · have hsp' : (inner ℝ w e.2 - b) * (inner ℝ w e.1 - b) < 0 := by linarith
              simp only [decide_eq_true_eq, hsp, hsp', ↓reduceIte, edgeRoot_symm w b e.2 e.1,
                List.mem_cons, List.not_mem_nil, or_false] at hd_e ⊢
              rcases hd_e with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl rfl
            · have hsp' : ¬ ((inner ℝ w e.2 - b) * (inner ℝ w e.1 - b) < 0) :=
                fun hn => hsp (by linarith)
              simp only [decide_eq_true_eq, hsp, hsp', ↓reduceIte, List.mem_singleton] at hd_e ⊢
              rw [hd_e]
          · exact False.elim (hd_noswap (Or.inr (hSwapInChords d hd_ch)))
        · rintro ⟨e, ⟨he_dir, he_noswap⟩, hd_e⟩
          refine ⟨Or.inl (List.mem_flatMap.mpr ⟨e, he_dir, hd_e⟩), ?_⟩
          rintro (hswap_perim | hswap_ch)
          · rcases List.mem_flatMap.mp hswap_perim with ⟨e₂, he₂_dir, hd_swap_e2⟩
            have hm1 : midpoint ℝ d.1 d.2 ∈ openSegment ℝ e.1 e.2 :=
              (hSplitSubOpen e he_dir d hd_e).2 (midpoint_mem_openSegment d.1 d.2)
            have hm2 : midpoint ℝ d.1 d.2 ∈ openSegment ℝ e₂.1 e₂.2 := by
              have hm_sym : midpoint ℝ d.1 d.2 = midpoint ℝ (d.2, d.1).1 (d.2, d.1).2 :=
                midpoint_comm (R := ℝ) d.1 d.2
              rw [hm_sym]
              exact (hSplitSubOpen e₂ he₂_dir (d.2, d.1) hd_swap_e2).2 (midpoint_mem_openSegment d.2 d.1)
            rcases hOpenSegDirEdges e he_dir e₂ he₂_dir ⟨_, hm1, hm2⟩ with rfl | h_opp
            · exact (hSplitNodupSelf e he_dir).2 d hd_e hd_swap_e2
            · have he2_eq : e₂ = (e.2, e.1) := Prod.ext (congrArg Prod.snd h_opp).symm (congrArg Prod.fst h_opp).symm
              exact he_noswap (he2_eq ▸ he₂_dir)
          · exact hPerimNotChord _ (List.mem_flatMap.mpr ⟨e, he_dir, hd_e⟩) _ (hSwapInChords _ hswap_ch) rfl
      have hBdryCarrierEq : annBdryCarrier S₁ = annBdryCarrier S := by
        have hSplitSegUnion : ∀ e : R3 × R3,
            (⋃ d ∈ tcpp_splitEdgeLocal w b e, segment ℝ d.1 d.2) = segment ℝ e.1 e.2 := by
          intro e
          unfold tcpp_splitEdgeLocal
          split_ifs with hsp <;> simp only [decide_eq_true_eq] at hsp
          · obtain ⟨_, _, _, _, hSegU, _, _⟩ := edgeRoot_props w b e.1 e.2 hsp
            ext x
            simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
            rw [← hSegU]
            exact ⟨fun ⟨d, hd, hx⟩ => by rcases hd with rfl | rfl; exact Or.inl hx; exact Or.inr hx,
              fun h => by rcases h with h | h; exact ⟨_, Or.inl rfl, h⟩; exact ⟨_, Or.inr rfl, h⟩⟩
          · ext x; simp
        ext y
        simp only [annBdryCarrier, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨d, hd_b, hy_d⟩
          obtain ⟨e, he_b, hd_e⟩ := (hBdryEdgesIff d).mp hd_b
          refine ⟨e, he_b, ?_⟩
          rw [← hSplitSegUnion e]
          exact Set.mem_iUnion₂.mpr ⟨d, hd_e, hy_d⟩
        · rintro ⟨e, he_b, hy_e⟩
          rw [← hSplitSegUnion e] at hy_e
          obtain ⟨d, hd_e, hy_d⟩ := Set.mem_iUnion₂.mp hy_e
          exact ⟨d, (hBdryEdgesIff d).mpr ⟨e, he_b, hd_e⟩, hy_d⟩
      exact ⟨hS₁_ne, ⟨hS₁_nodup, hDirS₁_nodup, hS₁_nonCol, hS₁_no2, hS₁_inter⟩,
        hSurfEq, hBdryCarrierEq, hRef, hSign⟩
    clear edgeRoot_symm edgeRoot_props rotTri_props tri_inward_edge_functional
      pos_bary_mem_surfTriOpen centroid_mem_surfTriOpen subtri_inter_face subtri_open_subset
      cutTriByPlane_spec three_distinct_of_not_collinear three_distinct_subset_eq
      openSegment_mem_face_imp_endpoints
    intro S planes hS_ne hConf
    induction planes generalizing S with
    | nil =>
      refine ⟨hS_ne, hConf, rfl, rfl, fun τ hτ => ⟨τ, hτ, Set.Subset.rfl⟩, ?_⟩
      intro _ _ q hq
      exact False.elim (List.not_mem_nil hq)
    | cons q₀ qs ih =>
      change let S' := cutSurfByPlanes qs (cutSurfByPlane q₀.1 q₀.2 S)
        S' ≠ [] ∧ caps_IsConfSurf2 S' ∧ annSurfCarrier S' = annSurfCarrier S ∧
        annBdryCarrier S' = annBdryCarrier S ∧
        (∀ τ ∈ S', ∃ t ∈ S, annTriSet τ ⊆ annTriSet t) ∧
        (∀ τ ∈ S', ∀ q ∈ q₀ :: qs,
          (∀ x ∈ annTriSet τ, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ annTriSet τ, q.2 ≤ inner ℝ q.1 x))
      obtain ⟨hS₁_ne, hS₁_conf, hS₁_surf, hS₁_bdry, hS₁_ref, hS₁_sign⟩ :=
        cutSurfByPlane_spec q₀.1 q₀.2 S hS_ne hConf
      obtain ⟨hS'_ne, hS'_conf, hS'_surf, hS'_bdry, hS'_ref, hS'_sign⟩ :=
        ih (cutSurfByPlane q₀.1 q₀.2 S) hS₁_ne hS₁_conf
      refine ⟨hS'_ne, hS'_conf, hS'_surf.trans hS₁_surf, hS'_bdry.trans hS₁_bdry, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨τ₁, hτ₁, hSub₁⟩ := hS'_ref τ hτ
        obtain ⟨t, ht, hSub₀⟩ := hS₁_ref τ₁ hτ₁
        exact ⟨t, ht, Set.Subset.trans hSub₁ hSub₀⟩
      · intro τ hτ q hq
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · obtain ⟨τ₁, hτ₁, hSub₁⟩ := hS'_ref τ hτ
          rcases hS₁_sign τ₁ hτ₁ with hle | hge
          · exact Or.inl fun x hx => hle x (hSub₁ hx)
          · exact Or.inr fun x hx => hge x (hSub₁ hx)
        · exact hS'_sign τ hτ q hq_tl
  
  obtain ⟨_, cells_ht, ⟨_, _, hB_eq⟩, hAff_ht⟩ := hPA_col
  obtain ⟨T_dom, hT_ne, hT_conf, hT_surf, hT_bdry⟩ := domain_box_cups_conf_and_carriers
  obtain ⟨hS_ne, hS_conf, hS_surf, hS_bdry, _, hS_sign⟩ :=
    cut_surf_by_planes_preserves_conf_and_sign_def T_dom cells_ht.flatten hT_ne hT_conf
  have hSub_S : annSurfCarrier (cutSurfByPlanes cells_ht.flatten T_dom) ⊆
      {x : R3 | ∃ H ∈ cells_ht, x ∈ polyCellSet H} := by
    rw [hS_surf, hT_surf, ← hB_eq]
    exact hSub_tail
  obtain ⟨hK_ne, hK_conf, hK_surf, hK_bdry⟩ :=
    sign_def_conf_surf_pa_pushforward (cutSurfByPlanes cells_ht.flatten T_dom)
      cells_ht h_tilde hS_ne hS_conf hSub_S hS_sign hAff_ht hInj_ht
  rw [hS_surf, hT_surf] at hK_surf
  rw [hS_bdry, hT_bdry] at hK_bdry
  exact ⟨_, hK_ne, hK_conf, hK_surf, hK_bdry⟩


theorem sgrs_generic_tau_exists_and_proj_tri_geom (K : List AnnTri3)
    (hNonCol : ∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :
    ∃ τ : ℝ,
      sgrs_IsGenericTau K τ ∧
      (∀ t ∈ K,
        det2D ((sgrs_projTri τ t).2.1 - (sgrs_projTri τ t).1)
              ((sgrs_projTri τ t).2.2 - (sgrs_projTri τ t).1) ≠ 0 ∧
        IsOpen (triInt2D (sgrs_projTri τ t)) ∧
        IsClosed (triHull2D (sgrs_projTri τ t)) ∧
        Continuous (sgrs_triLift τ t) ∧
        Continuous (sgrs_triHeight τ t) ∧
        (∀ q : ℝ × ℝ, sgrs_proj τ (sgrs_triLift τ t q) = q) ∧
        (∀ q : ℝ × ℝ, q ∈ triHull2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ annTriSet t) ∧
        (∀ q : ℝ × ℝ, q ∈ triInt2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ surfTriOpen t) ∧
        (∀ z ∈ annTriSet t,
          sgrs_triLift τ t (sgrs_proj τ z) = z ∧
          sgrs_triHeight τ t (sgrs_proj τ z) = z 0 ∧
          sgrs_proj τ z ∈ triHull2D (sgrs_projTri τ t) ∧
          (z ∈ surfTriEdges t ↔ sgrs_proj τ z ∈ triEdges2D (sgrs_projTri τ t)) ∧
          (z ∈ surfTriOpen t ↔ sgrs_proj τ z ∈ triInt2D (sgrs_projTri τ t)))) ∧
      (∀ e ∈ annDirEdges K,
        e.1 ≠ e.2 ∧
        sgrs_proj τ e.1 ≠ sgrs_proj τ e.2 ∧
        Set.InjOn (sgrs_proj τ) (sgrs_edgeLine3D e)) ∧
      (∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
        (sgrs_sameLine3D e₁ e₂ → sgrs_edgeLine3D e₁ = sgrs_edgeLine3D e₂) ∧
        (¬ sgrs_sameLine3D e₁ e₂ →
          (sgrs_proj τ '' sgrs_edgeLine3D e₁ ∩ sgrs_proj τ '' sgrs_edgeLine3D e₂).Subsingleton)) :=
by
  classical
  have hMk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun _ _ _ => rfl

  have hInnerRay : ∀ (n : R3) (τ : ℝ),
      inner ℝ n (sgrs_rayVec τ) = n 0 + n 1 * τ + n 2 * τ ^ 2 := by
    intro n τ
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (n 0) (sgrs_rayVec τ 0) + inner ℝ (n 1) (sgrs_rayVec τ 1) +
        inner ℝ (n 2) (sgrs_rayVec τ 2) = n 0 + n 1 * τ + n 2 * τ ^ 2
    simp only [sgrs_rayVec, hMk0, hMk1, hMk2, RCLike.inner_apply, conj_trivial]
    ring

  have hCrossZero_iff_smul : ∀ (u w : R3), u ≠ 0 →
      (crossR3 u w = 0 ↔ ∃ κ : ℝ, w = κ • u) := by
    intro u w hu
    constructor
    · intro hc
      have hc0 : u 1 * w 2 - u 2 * w 1 = 0 := by
        simpa [crossR3, hMk0] using congrArg (fun v : R3 => v 0) hc
      have hc1 : u 2 * w 0 - u 0 * w 2 = 0 := by
        simpa [crossR3, hMk1] using congrArg (fun v : R3 => v 1) hc
      have hc2 : u 0 * w 1 - u 1 * w 0 = 0 := by
        simpa [crossR3, hMk2] using congrArg (fun v : R3 => v 2) hc
      have hprop : ∀ (a b c d : ℝ), a ≠ 0 → a * d - c * b = 0 → d = (b / a) * c := by
        intro a b c d ha hdet
        have hmul : a * (d - (b / a) * c) = 0 := by
          have h1 : a * ((b / a) * c) = b * c := by
            calc a * ((b / a) * c) = (a * (b / a)) * c := by ring
              _ = b * c := by rw [mul_div_cancel₀ _ ha]
          linarith
        rcases mul_eq_zero.mp hmul with h0 | hsub
        · exact absurd h0 ha
        · linarith
      by_cases hu0 : u 0 ≠ 0
      · refine ⟨w 0 / u 0, ?_⟩
        ext j
        fin_cases j
        · change w 0 = (w 0 / u 0) * u 0
          exact (div_mul_cancel₀ (w 0) hu0).symm
        · change w 1 = (w 0 / u 0) * u 1
          exact hprop (u 0) (w 0) (u 1) (w 1) hu0 (by linarith)
        · change w 2 = (w 0 / u 0) * u 2
          exact hprop (u 0) (w 0) (u 2) (w 2) hu0 (by linarith)
      · rw [not_not] at hu0
        by_cases hu1 : u 1 ≠ 0
        · refine ⟨w 1 / u 1, ?_⟩
          ext j
          fin_cases j
          · change w 0 = (w 1 / u 1) * u 0
            exact hprop (u 1) (w 1) (u 0) (w 0) hu1 (by linarith)
          · change w 1 = (w 1 / u 1) * u 1
            exact (div_mul_cancel₀ (w 1) hu1).symm
          · change w 2 = (w 1 / u 1) * u 2
            exact hprop (u 1) (w 1) (u 2) (w 2) hu1 (by linarith)
        · rw [not_not] at hu1
          have hu2 : u 2 ≠ 0 := by
            intro hu2
            apply hu
            ext j
            fin_cases j
            · exact hu0
            · exact hu1
            · exact hu2
          refine ⟨w 2 / u 2, ?_⟩
          ext j
          fin_cases j
          · change w 0 = (w 2 / u 2) * u 0
            exact hprop (u 2) (w 2) (u 0) (w 0) hu2 (by linarith)
          · change w 1 = (w 2 / u 2) * u 1
            exact hprop (u 2) (w 2) (u 1) (w 1) hu2 (by linarith)
          · change w 2 = (w 2 / u 2) * u 2
            exact (div_mul_cancel₀ (w 2) hu2).symm
    · rintro ⟨κ, rfl⟩
      ext i
      fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCrossNe : ∀ (a b c : R3),
      ¬ Collinear ℝ ({a, b, c} : Set R3) → crossR3 (b - a) (c - a) ≠ 0 := by
    intro a b c hnc hc
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hba : b = a
    · refine ⟨a, c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hba]⟩
      · exact ⟨1, by simp⟩
    · have hba_sub : b - a ≠ 0 := sub_ne_zero.mpr hba
      obtain ⟨κ, hκ⟩ := (hCrossZero_iff_smul (b - a) (c - a) hba_sub).mp hc
      refine ⟨a, b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · exact ⟨0, by rw [hp]; simp⟩
      · exact ⟨1, by rw [hp]; simp⟩
      · refine ⟨κ, ?_⟩
        rw [hp]
        change c = κ • (b - a) + a
        rw [← hκ, sub_add_cancel]

  let B : R3 → ℝ := fun n =>
    if n 2 ≠ 0 then 1 + (|n 0| + |n 1|) / |n 2|
    else if n 1 ≠ 0 then 1 + |n 0| / |n 1|
    else 1

  have hB_ge1 : ∀ n : R3, 1 ≤ B n := by
    intro n
    dsimp only [B]
    split_ifs
    · have hnn : 0 ≤ (|n 0| + |n 1|) / |n 2| :=
        div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      linarith
    · have hnn : 0 ≤ |n 0| / |n 1| := div_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    · linarith

  have hAvoid : ∀ (n : R3) (τ : ℝ), n ≠ 0 → B n < τ → inner ℝ n (sgrs_rayVec τ) ≠ 0 := by
    intro n τ hn hτ hZero
    have hτ1 : 1 < τ := lt_of_le_of_lt (hB_ge1 n) hτ
    have hτ0 : 0 < τ := by linarith
    have hPoly : n 0 + n 1 * τ + n 2 * τ ^ 2 = 0 := by
      rw [← hInnerRay n τ]
      exact hZero
    dsimp only [B] at hτ
    split_ifs at hτ with h2 h1
    · have hn2_pos : 0 < |n 2| := abs_pos.mpr h2
      have hdiv : (|n 0| + |n 1|) / |n 2| < τ - 1 := by linarith
      have hmul1 : |n 0| + |n 1| < (τ - 1) * |n 2| := (div_lt_iff₀ hn2_pos).mp hdiv
      have hlt_tau : |n 0| + |n 1| < |n 2| * τ := by linarith
      have hlt_sq : |n 0| + |n 1| * τ < |n 2| * τ ^ 2 := by
        nlinarith [abs_nonneg (n 0), abs_nonneg (n 1)]
      have heq_sq : n 2 * τ ^ 2 = -(n 0 + n 1 * τ) := by linarith
      have habs_sq : |n 2| * τ ^ 2 ≤ |n 0| + |n 1| * τ := by
        calc |n 2| * τ ^ 2
            = |n 2| * |τ ^ 2| := by rw [abs_of_pos (sq_pos_of_pos hτ0)]
          _ = |n 2 * τ ^ 2| := (abs_mul _ _).symm
          _ = |-(n 0 + n 1 * τ)| := by rw [heq_sq]
          _ = |n 0 + n 1 * τ| := abs_neg _
          _ ≤ |n 0| + |n 1 * τ| := abs_add_le _ _
          _ = |n 0| + |n 1| * |τ| := by rw [abs_mul]
          _ = |n 0| + |n 1| * τ := by rw [abs_of_pos hτ0]
      linarith
    · rw [not_not] at h2
      have hn1_pos : 0 < |n 1| := abs_pos.mpr h1
      have hdiv : |n 0| / |n 1| < τ - 1 := by linarith
      have hmul1 : |n 0| < (τ - 1) * |n 1| := (div_lt_iff₀ hn1_pos).mp hdiv
      have hlt_tau : |n 0| < |n 1| * τ := by linarith
      have heq_lin : n 1 * τ = -n 0 := by
        rw [h2] at hPoly
        linarith
      have habs_lin : |n 1| * τ = |n 0| := by
        calc |n 1| * τ
            = |n 1| * |τ| := by rw [abs_of_pos hτ0]
          _ = |n 1 * τ| := (abs_mul _ _).symm
          _ = |-n 0| := by rw [heq_lin]
          _ = |n 0| := abs_neg _
      linarith
    · rw [not_not] at h2 h1
      have hn0 : n 0 = 0 := by
        rw [h2, h1] at hPoly
        linarith
      apply hn
      ext i
      fin_cases i
      · exact hn0
      · exact h1
      · exact h2

  let E : List (R3 × R3) := annDirEdges K
  let triNorms : List R3 := K.map (fun t => crossR3 (t.2.1 - t.1) (t.2.2 - t.1))
  let edgeCross1 : List R3 := E.flatMap (fun e₁ => E.map (fun e₂ => crossR3 (e₁.2 - e₁.1) (e₂.2 - e₂.1)))
  let edgeCross2 : List R3 := E.flatMap (fun e₁ => E.map (fun e₂ => crossR3 (e₁.2 - e₁.1) (e₂.1 - e₁.1)))
  let allVecs : List R3 := triNorms ++ edgeCross1 ++ edgeCross2
  let τ : ℝ := 1 + (allVecs.map B).foldr max 1

  have hFoldrMax : ∀ (L : List ℝ) (x : ℝ), x ∈ L → x ≤ L.foldr max 1 := by
    intro L
    induction L with
    | nil => intro _ hx; cases hx
    | cons a as ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hmem
      · rw [hxa]
        exact le_max_left a (as.foldr max 1)
      · exact le_trans (ih x hmem) (le_max_right a (as.foldr max 1))

  have hB_lt_tau : ∀ n ∈ allVecs, B n < τ := by
    intro n hn
    have hle : B n ≤ (allVecs.map B).foldr max 1 :=
      hFoldrMax (allVecs.map B) (B n) (List.mem_map_of_mem hn)
    dsimp only [τ]
    linarith

  have hGen : sgrs_IsGenericTau K τ := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hn_ne : crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 :=
        hCrossNe t.1 t.2.1 t.2.2 (hNonCol t ht)
      have hn_mem : crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ∈ allVecs := by
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map_of_mem ht
      exact hAvoid _ τ hn_ne (hB_lt_tau _ hn_mem)
    · intro e₁ he₁ e₂ he₂ hne
      have hn_mem : crossR3 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ∈ allVecs := by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map_of_mem he₂⟩
      exact hAvoid _ τ hne (hB_lt_tau _ hn_mem)
    · intro e₁ he₁ e₂ he₂ hne
      have hn_mem : crossR3 (e₁.2 - e₁.1) (e₂.1 - e₁.1) ∈ allVecs := by
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨e₁, he₁, List.mem_map_of_mem he₂⟩
      exact hAvoid _ τ hne (hB_lt_tau _ hn_mem)

  have hProj_add : ∀ u w : R3, sgrs_proj τ (u + w) = sgrs_proj τ u + sgrs_proj τ w := by
    intro u w
    ext <;> dsimp [sgrs_proj] <;> ring

  have hProj_sub : ∀ u w : R3, sgrs_proj τ (u - w) = sgrs_proj τ u - sgrs_proj τ w := by
    intro u w
    ext <;> dsimp [sgrs_proj] <;> ring

  have hProj_smul : ∀ (c : ℝ) (u : R3), sgrs_proj τ (c • u) = c • sgrs_proj τ u := by
    intro c u
    ext <;> dsimp [sgrs_proj] <;> ring

  have hMasterDet : ∀ u w : R3,
      det2D (sgrs_proj τ u) (sgrs_proj τ w) = inner ℝ (crossR3 u w) (sgrs_rayVec τ) := by
    intro u w
    rw [hInnerRay]
    dsimp only [det2D, sgrs_proj, crossR3]
    rw [hMk0, hMk1, hMk2]
    ring

  have hThreeConv : ∀ {F : Type} [AddCommGroup F] [Module ℝ F]
      (v₀ v₁ v₂ : F) (α₀ α₁ α₂ : ℝ),
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • v₀ + α₁ • v₁ + α₂ • v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := by
    intro F _ _ v₀ v₁ v₂ α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    have hv₀ : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := subset_convexHull ℝ _ (by simp)
    have hv₁ : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := subset_convexHull ℝ _ (by simp)
    have hv₂ : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (convexHull ℝ ({v₀, v₁, v₂} : Set F)) := convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hα₁ hα₂) with hs0 | hs_pos
    · have h1 : α₁ = 0 := by linarith
      have h2 : α₂ = 0 := by linarith
      have h0 : α₀ = 1 := by linarith
      rw [h0, h1, h2]
      simpa using hv₀
    · let s : ℝ := α₁ + α₂
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
      have hm : (α₁ / s) • v₁ + (α₂ / s) • v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set F) := by
        refine hConv hv₁ hv₂ (div_nonneg hα₁ hs_nonneg) (div_nonneg hα₂ hs_nonneg) ?_
        dsimp only [s]
        field_simp [hs_ne]
      have hfull : α₀ • v₀ + s • ((α₁ / s) • v₁ + (α₂ / s) • v₂) ∈
          convexHull ℝ ({v₀, v₁, v₂} : Set F) := by
        refine hConv hv₀ hm hα₀ hs_nonneg ?_
        dsimp only [s]
        linarith
      have hEq : α₀ • v₀ + s • ((α₁ / s) • v₁ + (α₂ / s) • v₂) =
          α₀ • v₀ + α₁ • v₁ + α₂ • v₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
            ← add_assoc]
      rwa [hEq] at hfull

  have hTriGeom : ∀ t ∈ K,
      det2D ((sgrs_projTri τ t).2.1 - (sgrs_projTri τ t).1)
            ((sgrs_projTri τ t).2.2 - (sgrs_projTri τ t).1) ≠ 0 ∧
      IsOpen (triInt2D (sgrs_projTri τ t)) ∧
      IsClosed (triHull2D (sgrs_projTri τ t)) ∧
      Continuous (sgrs_triLift τ t) ∧
      Continuous (sgrs_triHeight τ t) ∧
      (∀ q : ℝ × ℝ, sgrs_proj τ (sgrs_triLift τ t q) = q) ∧
      (∀ q : ℝ × ℝ, q ∈ triHull2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ annTriSet t) ∧
      (∀ q : ℝ × ℝ, q ∈ triInt2D (sgrs_projTri τ t) → sgrs_triLift τ t q ∈ surfTriOpen t) ∧
      (∀ z ∈ annTriSet t,
        sgrs_triLift τ t (sgrs_proj τ z) = z ∧
        sgrs_triHeight τ t (sgrs_proj τ z) = z 0 ∧
        sgrs_proj τ z ∈ triHull2D (sgrs_projTri τ t) ∧
        (z ∈ surfTriEdges t ↔ sgrs_proj τ z ∈ triEdges2D (sgrs_projTri τ t)) ∧
        (z ∈ surfTriOpen t ↔ sgrs_proj τ z ∈ triInt2D (sgrs_projTri τ t))) := by
    intro t ht
    let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := sgrs_projTri τ t
    let Δ : ℝ := det2D (T.2.1 - T.1) (T.2.2 - T.1)
    have hΔ : Δ ≠ 0 := by
      change det2D (sgrs_proj τ t.2.1 - sgrs_proj τ t.1)
                   (sgrs_proj τ t.2.2 - sgrs_proj τ t.1) ≠ 0
      rw [← hProj_sub t.2.1 t.1, ← hProj_sub t.2.2 t.1, hMasterDet]
      exact hGen.1 t ht

    let l₀ : ℝ × ℝ → ℝ := fun q => (sgrs_bary2D T q).1
    let l₁ : ℝ × ℝ → ℝ := fun q => (sgrs_bary2D T q).2.1
    let l₂ : ℝ × ℝ → ℝ := fun q => (sgrs_bary2D T q).2.2

    have hl₁_mul : ∀ q : ℝ × ℝ, l₁ q * Δ = det2D (q - T.1) (T.2.2 - T.1) :=
      fun q => div_mul_cancel₀ _ hΔ

    have hl₂_mul : ∀ q : ℝ × ℝ, l₂ q * Δ = det2D (T.2.1 - T.1) (q - T.1) :=
      fun q => div_mul_cancel₀ _ hΔ

    have hl₀_eq : ∀ q : ℝ × ℝ, l₀ q = 1 - l₁ q - l₂ q := fun _ => rfl

    have hl_sum : ∀ q : ℝ × ℝ, l₀ q + l₁ q + l₂ q = 1 := by
      intro q
      rw [hl₀_eq]
      ring

    have hl_rec : ∀ q : ℝ × ℝ, l₀ q • T.1 + l₁ q • T.2.1 + l₂ q • T.2.2 = q := by
      intro q
      ext
      · apply mul_right_cancel₀ hΔ
        calc (l₀ q • T.1 + l₁ q • T.2.1 + l₂ q • T.2.2).1 * Δ
            = T.1.1 * Δ + (l₁ q * Δ) * (T.2.1.1 - T.1.1) +
                (l₂ q * Δ) * (T.2.2.1 - T.1.1) := by
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hl₀_eq]
                ring
          _ = q.1 * Δ := by
                rw [hl₁_mul, hl₂_mul]
                dsimp only [Δ, det2D]
                simp only [Prod.fst_sub, Prod.snd_sub]
                ring
      · apply mul_right_cancel₀ hΔ
        calc (l₀ q • T.1 + l₁ q • T.2.1 + l₂ q • T.2.2).2 * Δ
            = T.1.2 * Δ + (l₁ q * Δ) * (T.2.1.2 - T.1.2) +
                (l₂ q * Δ) * (T.2.2.2 - T.1.2) := by
                simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hl₀_eq]
                ring
          _ = q.2 * Δ := by
                rw [hl₁_mul, hl₂_mul]
                dsimp only [Δ, det2D]
                simp only [Prod.fst_sub, Prod.snd_sub]
                ring

    have hl_uniq : ∀ (α₀ α₁ α₂ : ℝ) (q : ℝ × ℝ),
        α₀ + α₁ + α₂ = 1 → q = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 →
        l₀ q = α₀ ∧ l₁ q = α₁ ∧ l₂ q = α₂ := by
      intro α₀ α₁ α₂ q hsum hq
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      subst hq
      subst hα₀
      have h1 : l₁ ((1 - α₁ - α₂) • T.1 + α₁ • T.2.1 + α₂ • T.2.2) = α₁ := by
        apply (div_eq_iff hΔ).mpr
        dsimp only [Δ, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h2 : l₂ ((1 - α₁ - α₂) • T.1 + α₁ • T.2.1 + α₂ • T.2.2) = α₂ := by
        apply (div_eq_iff hΔ).mpr
        dsimp only [Δ, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h0 : l₀ ((1 - α₁ - α₂) • T.1 + α₁ • T.2.1 + α₂ • T.2.2) = 1 - α₁ - α₂ := by
        have hs := hl_sum ((1 - α₁ - α₂) • T.1 + α₁ • T.2.1 + α₂ • T.2.2)
        linarith
      exact ⟨h0, h1, h2⟩

    have hl_aff : ∀ (α β : ℝ) (q₁ q₂ : ℝ × ℝ), α + β = 1 →
        l₀ (α • q₁ + β • q₂) = α * l₀ q₁ + β * l₀ q₂ ∧
        l₁ (α • q₁ + β • q₂) = α * l₁ q₁ + β * l₁ q₂ ∧
        l₂ (α • q₁ + β • q₂) = α * l₂ q₁ + β * l₂ q₂ := by
      intro α β q₁ q₂ hαβ
      have hβ : β = 1 - α := by linarith
      subst hβ
      have h1 : l₁ (α • q₁ + (1 - α) • q₂) = α * l₁ q₁ + (1 - α) * l₁ q₂ := by
        dsimp only [l₁, sgrs_bary2D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h2 : l₂ (α • q₁ + (1 - α) • q₂) = α * l₂ q₁ + (1 - α) * l₂ q₂ := by
        dsimp only [l₂, sgrs_bary2D, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h0 : l₀ (α • q₁ + (1 - α) • q₂) = α * l₀ q₁ + (1 - α) * l₀ q₂ := by
        rw [hl₀_eq, hl₀_eq, hl₀_eq, h1, h2]
        ring
      exact ⟨h0, h1, h2⟩

    have hl_qa : l₀ T.1 = 1 ∧ l₁ T.1 = 0 ∧ l₂ T.1 = 0 :=
      hl_uniq 1 0 0 T.1 (by norm_num) (by simp)
    have hl_qb : l₀ T.2.1 = 0 ∧ l₁ T.2.1 = 1 ∧ l₂ T.2.1 = 0 :=
      hl_uniq 0 1 0 T.2.1 (by norm_num) (by simp)
    have hl_qc : l₀ T.2.2 = 0 ∧ l₁ T.2.2 = 0 ∧ l₂ T.2.2 = 1 :=
      hl_uniq 0 0 1 T.2.2 (by norm_num) (by simp)

    have hHullIff : ∀ q : ℝ × ℝ, q ∈ triHull2D T ↔ 0 ≤ l₀ q ∧ 0 ≤ l₁ q ∧ 0 ≤ l₂ q := by
      intro q
      constructor
      · have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ {p | 0 ≤ l₀ p ∧ 0 ≤ l₁ p ∧ 0 ≤ l₂ p} := by
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨by linarith [hl_qa.1], by linarith [hl_qa.2.1], by linarith [hl_qa.2.2]⟩
          · exact ⟨by linarith [hl_qb.1], by linarith [hl_qb.2.1], by linarith [hl_qb.2.2]⟩
          · exact ⟨by linarith [hl_qc.1], by linarith [hl_qc.2.1], by linarith [hl_qc.2.2]⟩
        have hConvSet : Convex ℝ {p : ℝ × ℝ | 0 ≤ l₀ p ∧ 0 ≤ l₁ p ∧ 0 ≤ l₂ p} := by
          intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
          obtain ⟨ha0, ha1, ha2⟩ := hl_aff α β p₁ p₂ hαβ
          exact ⟨by rw [ha0]; exact add_nonneg (mul_nonneg hα hp₁.1) (mul_nonneg hβ hp₂.1),
                 by rw [ha1]; exact add_nonneg (mul_nonneg hα hp₁.2.1) (mul_nonneg hβ hp₂.2.1),
                 by rw [ha2]; exact add_nonneg (mul_nonneg hα hp₁.2.2) (mul_nonneg hβ hp₂.2.2)⟩
        exact fun hq => convexHull_min hSub hConvSet hq
      · rintro ⟨h0, h1, h2⟩
        have hmem := hThreeConv T.1 T.2.1 T.2.2 (l₀ q) (l₁ q) (l₂ q) h0 h1 h2 (hl_sum q)
        rwa [hl_rec q] at hmem

    have hSeg_ab : ∀ q : ℝ × ℝ, q ∈ segment ℝ T.1 T.2.1 ↔ 0 ≤ l₀ q ∧ 0 ≤ l₁ q ∧ l₂ q = 0 := by
      intro q
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hu := hl_uniq (1 - θ) θ 0 ((1 - θ) • T.1 + θ • T.2.1) (by ring) (by simp)
        exact ⟨by linarith [hu.1], by linarith [hu.2.1], hu.2.2⟩
      · rintro ⟨h0, h1, h2⟩
        have hsum := hl_sum q
        refine ⟨l₁ q, ⟨h1, by linarith⟩, ?_⟩
        have hrec := hl_rec q
        have hl0_eq : l₀ q = 1 - l₁ q := by linarith
        rw [hl0_eq, h2, zero_smul, add_zero] at hrec
        exact hrec

    have hSeg_bc : ∀ q : ℝ × ℝ, q ∈ segment ℝ T.2.1 T.2.2 ↔ l₀ q = 0 ∧ 0 ≤ l₁ q ∧ 0 ≤ l₂ q := by
      intro q
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hu := hl_uniq 0 (1 - θ) θ ((1 - θ) • T.2.1 + θ • T.2.2) (by ring) (by simp)
        exact ⟨hu.1, by linarith [hu.2.1], by linarith [hu.2.2]⟩
      · rintro ⟨h0, h1, h2⟩
        have hsum := hl_sum q
        refine ⟨l₂ q, ⟨h2, by linarith⟩, ?_⟩
        have hrec := hl_rec q
        have hl1_eq : l₁ q = 1 - l₂ q := by linarith
        rw [h0, hl1_eq, zero_smul, zero_add] at hrec
        exact hrec

    have hSeg_ca : ∀ q : ℝ × ℝ, q ∈ segment ℝ T.2.2 T.1 ↔ 0 ≤ l₀ q ∧ l₁ q = 0 ∧ 0 ≤ l₂ q := by
      intro q
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have hu := hl_uniq θ 0 (1 - θ) ((1 - θ) • T.2.2 + θ • T.1) (by ring) (by simp [add_comm])
        exact ⟨by linarith [hu.1], hu.2.1, by linarith [hu.2.2]⟩
      · rintro ⟨h0, h1, h2⟩
        have hsum := hl_sum q
        refine ⟨l₀ q, ⟨h0, by linarith⟩, ?_⟩
        have hrec := hl_rec q
        have hl2_eq : l₂ q = 1 - l₀ q := by linarith
        rw [h1, hl2_eq, zero_smul, add_zero] at hrec
        calc (1 - l₀ q) • T.2.2 + l₀ q • T.1 = l₀ q • T.1 + (1 - l₀ q) • T.2.2 := add_comm _ _
          _ = q := hrec

    have hIntIff : ∀ q : ℝ × ℝ, q ∈ triInt2D T ↔ 0 < l₀ q ∧ 0 < l₁ q ∧ 0 < l₂ q := by
      intro q
      change (q ∈ triHull2D T ∧ q ∉ triEdges2D T) ↔ _
      rw [hHullIff q]
      change (_ ∧ ¬ ((q ∈ segment ℝ T.1 T.2.1 ∨ q ∈ segment ℝ T.2.1 T.2.2) ∨
                      q ∈ segment ℝ T.2.2 T.1)) ↔ _
      rw [hSeg_ab q, hSeg_bc q, hSeg_ca q]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, hne⟩
        refine ⟨lt_of_le_of_ne h0 (fun e0 => hne (Or.inl (Or.inr ⟨e0.symm, h1, h2⟩))),
                lt_of_le_of_ne h1 (fun e1 => hne (Or.inr ⟨h0, e1.symm, h2⟩)),
                lt_of_le_of_ne h2 (fun e2 => hne (Or.inl (Or.inl ⟨h0, h1, e2.symm⟩)))⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
        rintro ((⟨_, _, e2⟩ | ⟨e0, _, _⟩) | ⟨_, e1, _⟩) <;> linarith

    have hCont_l1 : Continuous l₁ := by
      change Continuous (fun q : ℝ × ℝ =>
        ((q.1 - T.1.1) * (T.2.2.2 - T.1.2) - (q.2 - T.1.2) * (T.2.2.1 - T.1.1)) / Δ)
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _

    have hCont_l2 : Continuous l₂ := by
      change Continuous (fun q : ℝ × ℝ =>
        ((T.2.1.1 - T.1.1) * (q.2 - T.1.2) - (T.2.1.2 - T.1.2) * (q.1 - T.1.1)) / Δ)
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _

    have hCont_l0 : Continuous l₀ := by
      change Continuous (fun q : ℝ × ℝ => 1 - l₁ q - l₂ q)
      exact (continuous_const.sub hCont_l1).sub hCont_l2

    have hOpenInt : IsOpen (triInt2D T) := by
      have hEq : triInt2D T = {q | 0 < l₀ q} ∩ ({q | 0 < l₁ q} ∩ {q | 0 < l₂ q}) := by
        ext q
        exact hIntIff q
      rw [hEq]
      exact (isOpen_lt continuous_const hCont_l0).inter
        ((isOpen_lt continuous_const hCont_l1).inter (isOpen_lt continuous_const hCont_l2))

    have hClosedHull : IsClosed (triHull2D T) := by
      have hEq : triHull2D T = {q | 0 ≤ l₀ q} ∩ ({q | 0 ≤ l₁ q} ∩ {q | 0 ≤ l₂ q}) := by
        ext q
        exact hHullIff q
      rw [hEq]
      exact (isClosed_le continuous_const hCont_l0).inter
        ((isClosed_le continuous_const hCont_l1).inter (isClosed_le continuous_const hCont_l2))

    have hContLift : Continuous (sgrs_triLift τ t) := by
      change Continuous (fun q : ℝ × ℝ => l₀ q • t.1 + l₁ q • t.2.1 + l₂ q • t.2.2)
      exact ((hCont_l0.smul continuous_const).add (hCont_l1.smul continuous_const)).add
        (hCont_l2.smul continuous_const)

    have hContHt : Continuous (sgrs_triHeight τ t) := by
      change Continuous ((fun v : R3 => v.ofLp 0) ∘ sgrs_triLift τ t)
      exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hContLift

    have hRightInv : ∀ q : ℝ × ℝ, sgrs_proj τ (sgrs_triLift τ t q) = q := by
      intro q
      change sgrs_proj τ (l₀ q • t.1 + l₁ q • t.2.1 + l₂ q • t.2.2) = q
      rw [hProj_add, hProj_add, hProj_smul, hProj_smul, hProj_smul]
      exact hl_rec q

    have hLiftHull : ∀ q : ℝ × ℝ, q ∈ triHull2D T → sgrs_triLift τ t q ∈ annTriSet t := by
      intro q hq
      obtain ⟨h0, h1, h2⟩ := (hHullIff q).mp hq
      exact hThreeConv t.1 t.2.1 t.2.2 (l₀ q) (l₁ q) (l₂ q) h0 h1 h2 (hl_sum q)

    have hOnTriBase : ∀ z ∈ annTriSet t,
        sgrs_triLift τ t (sgrs_proj τ z) = z ∧ sgrs_proj τ z ∈ triHull2D T := by
      let S_good : Set R3 :=
        {z : R3 | sgrs_triLift τ t (sgrs_proj τ z) = z ∧ sgrs_proj τ z ∈ triHull2D T}
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ S_good := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · refine ⟨?_, subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [T, sgrs_projTri])⟩
          change l₀ T.1 • t.1 + l₁ T.1 • t.2.1 + l₂ T.1 • t.2.2 = t.1
          rw [hl_qa.1, hl_qa.2.1, hl_qa.2.2]
          simp
        · refine ⟨?_, subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [T, sgrs_projTri])⟩
          change l₀ T.2.1 • t.1 + l₁ T.2.1 • t.2.1 + l₂ T.2.1 • t.2.2 = t.2.1
          rw [hl_qb.1, hl_qb.2.1, hl_qb.2.2]
          simp
        · refine ⟨?_, subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [T, sgrs_projTri])⟩
          change l₀ T.2.2 • t.1 + l₁ T.2.2 • t.2.1 + l₂ T.2.2 • t.2.2 = t.2.2
          rw [hl_qc.1, hl_qc.2.1, hl_qc.2.2]
          simp
      have hConvGood : Convex ℝ S_good := by
        intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
        have hproj : sgrs_proj τ (α • z₁ + β • z₂) = α • sgrs_proj τ z₁ + β • sgrs_proj τ z₂ := by
          rw [hProj_add, hProj_smul, hProj_smul]
        refine ⟨?_, ?_⟩
        · obtain ⟨ha0, ha1, ha2⟩ := hl_aff α β (sgrs_proj τ z₁) (sgrs_proj τ z₂) hαβ
          change l₀ (sgrs_proj τ (α • z₁ + β • z₂)) • t.1 +
                 l₁ (sgrs_proj τ (α • z₁ + β • z₂)) • t.2.1 +
                 l₂ (sgrs_proj τ (α • z₁ + β • z₂)) • t.2.2 = α • z₁ + β • z₂
          rw [hproj, ha0, ha1, ha2]
          have hlin : (α * l₀ (sgrs_proj τ z₁) + β * l₀ (sgrs_proj τ z₂)) • t.1 +
              (α * l₁ (sgrs_proj τ z₁) + β * l₁ (sgrs_proj τ z₂)) • t.2.1 +
              (α * l₂ (sgrs_proj τ z₁) + β * l₂ (sgrs_proj τ z₂)) • t.2.2 =
              α • sgrs_triLift τ t (sgrs_proj τ z₁) + β • sgrs_triLift τ t (sgrs_proj τ z₂) := by
            change _ = α • (l₀ (sgrs_proj τ z₁) • t.1 + l₁ (sgrs_proj τ z₁) • t.2.1 + l₂ (sgrs_proj τ z₁) • t.2.2) +
                       β • (l₀ (sgrs_proj τ z₂) • t.1 + l₁ (sgrs_proj τ z₂) • t.2.1 + l₂ (sgrs_proj τ z₂) • t.2.2)
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hlin, hz₁.1, hz₂.1]
        · rw [hproj]
          exact convex_convexHull ℝ _ hz₁.2 hz₂.2 hα hβ hαβ
      exact fun z hz => convexHull_min hSub hConvGood hz

    have hSegIff : ∀ u ∈ annTriSet t, ∀ v ∈ annTriSet t, ∀ z ∈ annTriSet t,
        z ∈ segment ℝ u v ↔ sgrs_proj τ z ∈ segment ℝ (sgrs_proj τ u) (sgrs_proj τ v) := by
      intro u hu v hv z hz
      rw [segment_eq_image, segment_eq_image]
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨θ, hθ, by rw [hProj_add, hProj_smul, hProj_smul]⟩
      · rintro ⟨θ, hθ, hproj_eq⟩
        dsimp only at hproj_eq
        let w : R3 := (1 - θ) • u + θ • v
        have hw_seg : w ∈ segment ℝ u v := by
          rw [segment_eq_image]
          exact ⟨θ, hθ, rfl⟩
        have hw_tri : w ∈ annTriSet t :=
          (convex_convexHull ℝ _).segment_subset hu hv hw_seg
        have hw_proj : sgrs_proj τ w = sgrs_proj τ z := by
          dsimp only [w]
          rw [hProj_add, hProj_smul, hProj_smul, hproj_eq]
        have hz_eq_w : z = w := by
          calc z = sgrs_triLift τ t (sgrs_proj τ z) := (hOnTriBase z hz).1.symm
            _ = sgrs_triLift τ t (sgrs_proj τ w) := by rw [hw_proj]
            _ = w := (hOnTriBase w hw_tri).1
        exact ⟨θ, hθ, hz_eq_w.symm⟩

    have ha_tri : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hb_tri : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hc_tri : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)

    have hEdgesIff : ∀ z ∈ annTriSet t,
        z ∈ surfTriEdges t ↔ sgrs_proj τ z ∈ triEdges2D T := by
      intro z hz
      change (z ∈ segment ℝ t.1 t.2.1 ∨ z ∈ segment ℝ t.2.1 t.2.2) ∨ z ∈ segment ℝ t.2.2 t.1 ↔
          (sgrs_proj τ z ∈ segment ℝ (sgrs_proj τ t.1) (sgrs_proj τ t.2.1) ∨
           sgrs_proj τ z ∈ segment ℝ (sgrs_proj τ t.2.1) (sgrs_proj τ t.2.2)) ∨
          sgrs_proj τ z ∈ segment ℝ (sgrs_proj τ t.2.2) (sgrs_proj τ t.1)
      rw [hSegIff t.1 ha_tri t.2.1 hb_tri z hz,
          hSegIff t.2.1 hb_tri t.2.2 hc_tri z hz,
          hSegIff t.2.2 hc_tri t.1 ha_tri z hz]

    have hOpenIff : ∀ z ∈ annTriSet t,
        z ∈ surfTriOpen t ↔ sgrs_proj τ z ∈ triInt2D T := by
      intro z hz
      have hz_hull : z ∈ surfTriHull t := hz
      have hqz_hull : sgrs_proj τ z ∈ triHull2D T := (hOnTriBase z hz).2
      change (z ∈ surfTriHull t ∧ z ∉ surfTriEdges t) ↔
          (sgrs_proj τ z ∈ triHull2D T ∧ sgrs_proj τ z ∉ triEdges2D T)
      rw [hEdgesIff z hz]
      exact ⟨fun ⟨_, hne⟩ => ⟨hqz_hull, hne⟩, fun ⟨_, hne⟩ => ⟨hz_hull, hne⟩⟩

    have hLiftOpen : ∀ q : ℝ × ℝ, q ∈ triInt2D T → sgrs_triLift τ t q ∈ surfTriOpen t := by
      intro q hq
      have hz_tri : sgrs_triLift τ t q ∈ annTriSet t := hLiftHull q hq.1
      rw [hOpenIff _ hz_tri, hRightInv q]
      exact hq

    refine ⟨hΔ, hOpenInt, hClosedHull, hContLift, hContHt, hRightInv, hLiftHull, hLiftOpen, ?_⟩
    intro z hz
    obtain ⟨hLiftZ, hProjZ⟩ := hOnTriBase z hz
    exact ⟨hLiftZ, congrArg (fun v : R3 => v 0) hLiftZ, hProjZ, hEdgesIff z hz, hOpenIff z hz⟩

  have hEdgeInj : ∀ e ∈ annDirEdges K,
      e.1 ≠ e.2 ∧
      sgrs_proj τ e.1 ≠ sgrs_proj τ e.2 ∧
      Set.InjOn (sgrs_proj τ) (sgrs_edgeLine3D e) := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_tri⟩
    have hΔ : det2D (sgrs_proj τ t.2.1 - sgrs_proj τ t.1)
                    (sgrs_proj τ t.2.2 - sgrs_proj τ t.1) ≠ 0 := (hTriGeom t ht).1
    have hProjNe : sgrs_proj τ e.1 ≠ sgrs_proj τ e.2 := by
      intro hEq
      apply hΔ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_tri
      rcases he_tri with rfl | rfl | rfl
      · dsimp only [det2D]
        rw [hEq]
        simp
      · dsimp only [det2D]
        rw [hEq]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [det2D]
        rw [← hEq]
        simp
    have hNe : e.1 ≠ e.2 := fun h => hProjNe (congrArg (sgrs_proj τ) h)
    refine ⟨hNe, hProjNe, ?_⟩
    rintro x₁ ⟨μ₁, rfl⟩ x₂ ⟨μ₂, rfl⟩ hEqProj
    rw [hProj_add, hProj_smul, hProj_sub, hProj_add, hProj_smul, hProj_sub] at hEqProj
    have hsmul_zero : (μ₁ - μ₂) • (sgrs_proj τ e.2 - sgrs_proj τ e.1) = 0 := by
      ext
      · have h1 := congrArg Prod.fst hEqProj
        simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd hEqProj
        simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2 ⊢
        linarith
    have hdiff_ne : sgrs_proj τ e.2 - sgrs_proj τ e.1 ≠ 0 := sub_ne_zero.mpr hProjNe.symm
    rcases smul_eq_zero.mp hsmul_zero with hμ | hzero
    · have hμ_eq : μ₁ = μ₂ := sub_eq_zero.mp hμ
      rw [hμ_eq]
    · exact absurd hzero hdiff_ne

  have hPairLine : ∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
      (sgrs_sameLine3D e₁ e₂ → sgrs_edgeLine3D e₁ = sgrs_edgeLine3D e₂) ∧
      (¬ sgrs_sameLine3D e₁ e₂ →
        (sgrs_proj τ '' sgrs_edgeLine3D e₁ ∩ sgrs_proj τ '' sgrs_edgeLine3D e₂).Subsingleton) := by
    intro e₁ he₁ e₂ he₂
    let d₁ : R3 := e₁.2 - e₁.1
    let d₂ : R3 := e₂.2 - e₂.1
    have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr (hEdgeInj e₁ he₁).1.symm
    have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr (hEdgeInj e₂ he₂).1.symm
    constructor
    · rintro ⟨hc_dir, hc_off⟩
      obtain ⟨κ, hκ⟩ := (hCrossZero_iff_smul d₁ d₂ hd₁).mp hc_dir
      obtain ⟨μ₀, hμ₀⟩ := (hCrossZero_iff_smul d₁ (e₂.1 - e₁.1) hd₁).mp hc_off
      have hκ_ne : κ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hκ
        exact hd₂ hκ
      have he₂1 : e₂.1 = e₁.1 + μ₀ • d₁ := by
        rw [← hμ₀, add_sub_cancel]
      ext x
      constructor
      · rintro ⟨s₁, rfl⟩
        refine ⟨(s₁ - μ₀) / κ, ?_⟩
        change e₁.1 + s₁ • d₁ = e₂.1 + ((s₁ - μ₀) / κ) • d₂
        rw [he₂1, hκ, smul_smul, div_mul_cancel₀ _ hκ_ne, add_assoc, ← add_smul, add_sub_cancel]
      · rintro ⟨s₂, rfl⟩
        refine ⟨μ₀ + s₂ * κ, ?_⟩
        change e₂.1 + s₂ • d₂ = e₁.1 + (μ₀ + s₂ * κ) • d₁
        rw [he₂1, hκ, smul_smul, add_assoc, ← add_smul]
    · intro hNotSame
      by_cases hc_dir : crossR3 d₁ d₂ = 0
      · have hc_off : crossR3 d₁ (e₂.1 - e₁.1) ≠ 0 :=
          fun h => hNotSame ⟨hc_dir, h⟩
        obtain ⟨κ, hκ⟩ := (hCrossZero_iff_smul d₁ d₂ hd₁).mp hc_dir
        have hDetOff : det2D (sgrs_proj τ d₁) (sgrs_proj τ (e₂.1 - e₁.1)) ≠ 0 := by
          rw [hMasterDet]
          exact hGen.2.2 e₁ he₁ e₂ he₂ hc_off
        intro q hq
        exfalso
        rcases hq with ⟨⟨_, ⟨s₁, rfl⟩, hq₁⟩, ⟨_, ⟨s₂, rfl⟩, hq₂⟩⟩
        have hEq2D : sgrs_proj τ (e₁.1 + s₁ • d₁) = sgrs_proj τ (e₂.1 + s₂ • d₂) :=
          hq₁.trans hq₂.symm
        change sgrs_proj τ (e₁.1 + s₁ • d₁) = sgrs_proj τ (e₂.1 + s₂ • d₂) at hEq2D
        rw [hκ, hProj_add, hProj_smul, hProj_add, hProj_smul, hProj_smul] at hEq2D
        have hOffProp : sgrs_proj τ (e₂.1 - e₁.1) = (s₁ - s₂ * κ) • sgrs_proj τ d₁ := by
          rw [hProj_sub]
          ext
          · have h1 := congrArg Prod.fst hEq2D
            simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢
            linarith
          · have h2 := congrArg Prod.snd hEq2D
            simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢
            linarith
        apply hDetOff
        rw [hOffProp]
        dsimp only [det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · have hDet12 : det2D (sgrs_proj τ d₁) (sgrs_proj τ d₂) ≠ 0 := by
          rw [hMasterDet]
          exact hGen.2.1 e₁ he₁ e₂ he₂ hc_dir
        rintro q ⟨⟨_, ⟨s₁, rfl⟩, rfl⟩, ⟨_, ⟨s₂, rfl⟩, hq12⟩⟩
               q' ⟨⟨_, ⟨s₁', rfl⟩, rfl⟩, ⟨_, ⟨s₂', rfl⟩, hq12'⟩⟩
        change sgrs_proj τ (e₂.1 + s₂ • d₂) = sgrs_proj τ (e₁.1 + s₁ • d₁) at hq12
        change sgrs_proj τ (e₂.1 + s₂' • d₂) = sgrs_proj τ (e₁.1 + s₁' • d₁) at hq12'
        rw [hProj_add, hProj_smul, hProj_add, hProj_smul] at hq12 hq12'
        have hDiff : (s₁ - s₁') • sgrs_proj τ d₁ = (s₂ - s₂') • sgrs_proj τ d₂ := by
          ext
          · have h1 := congrArg Prod.fst hq12
            have h1' := congrArg Prod.fst hq12'
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 h1' ⊢
            linarith
          · have h2 := congrArg Prod.snd hq12
            have h2' := congrArg Prod.snd hq12'
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 h2' ⊢
            linarith
        have hDetZero : (s₁ - s₁') * det2D (sgrs_proj τ d₁) (sgrs_proj τ d₂) = 0 := by
          calc (s₁ - s₁') * det2D (sgrs_proj τ d₁) (sgrs_proj τ d₂)
              = det2D ((s₁ - s₁') • sgrs_proj τ d₁) (sgrs_proj τ d₂) := by
                  dsimp only [det2D]
                  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  ring
            _ = det2D ((s₂ - s₂') • sgrs_proj τ d₂) (sgrs_proj τ d₂) := by rw [hDiff]
            _ = 0 := by
                  dsimp only [det2D]
                  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  ring
        rcases mul_eq_zero.mp hDetZero with hs1 | hdet
        · have hs1_eq : s₁ = s₁' := sub_eq_zero.mp hs1
          change sgrs_proj τ (e₁.1 + s₁ • d₁) = sgrs_proj τ (e₁.1 + s₁' • d₁)
          rw [hs1_eq]
        · exact absurd hdet hDet12

  exact ⟨τ, hGen, hTriGeom, hEdgeInj, hPairLine⟩


theorem sgrs_seam_glued_open_tri_and_edge_incidence (K₁ K₂ : List AnnTri3)
    (hConf₁ : caps_IsConfSurf2 K₁)
    (hConf₂ : caps_IsConfSurf2 K₂)
    (hInter : annSurfCarrier K₁ ∩ annSurfCarrier K₂ = annBdryCarrier K₁)
    (hBdry_eq : annBdryCarrier K₂ = annBdryCarrier K₁) :
    let K_sig := K₁ ++ K₂
    K_sig.Nodup ∧
    (∀ t₀ ∈ K_sig, ∀ t ∈ K_sig, t ≠ t₀ → Disjoint (surfTriOpen t₀) (annTriSet t)) ∧
    (∀ z ∈ annSurfCarrier K_sig \ sgrs_allVerts K_sig,
      (∃ t₀ ∈ K_sig, z ∈ surfTriEdges t₀) →
      ∃ (t₁ t₂ : AnnTri3) (e₁ e₂ : R3 × R3) (κ : ℝ),
        t₁ ∈ K_sig ∧ t₂ ∈ K_sig ∧ t₁ ≠ t₂ ∧
        e₁ ∈ sgrs_triDirEdges t₁ ∧ e₂ ∈ sgrs_triDirEdges t₂ ∧ κ ≠ 0 ∧
        (∀ t ∈ K_sig, z ∈ annTriSet t ↔ (t = t₁ ∨ t = t₂)) ∧
        z ∈ openSegment ℝ e₁.1 e₁.2 ∧
        z ∈ openSegment ℝ e₂.1 e₂.2 ∧
        e₂.2 - e₂.1 = κ • (e₁.2 - e₁.1)) :=
by
  classical
  dsimp only
  let K_sig : List AnnTri3 := K₁ ++ K₂

  have hSet_bca : ∀ a b c : R3, ({b, c, a} : Set R3) = {a, b, c} := by
    intro a b c; ext q; simp; tauto
  have hSet_cab : ∀ a b c : R3, ({c, a, b} : Set R3) = {a, b, c} := by
    intro a b c; ext q; simp; tauto

  have hDistinctVerts : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    rintro ⟨p₀, p₁, p₂⟩ hNC
    dsimp only at hNC ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro h01; rw [h01] at hNC
      exact hNC (by
        have hEq : ({p₁, p₁, p₂} : Set R3) = {p₁, p₂} := by ext z; simp
        rw [hEq]; exact collinear_pair ℝ p₁ p₂)
    · intro h12; rw [h12] at hNC
      exact hNC (by
        have hEq : ({p₀, p₂, p₂} : Set R3) = {p₀, p₂} := by ext z; simp
        rw [hEq]; exact collinear_pair ℝ p₀ p₂)
    · intro h20; rw [h20] at hNC
      exact hNC (by
        have hEq : ({p₀, p₁, p₀} : Set R3) = {p₀, p₁} := by ext z; simp; tauto
        rw [hEq]; exact collinear_pair ℝ p₀ p₁)

  have hCrossPos : ∀ u v w : R3, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      0 < ‖crossR3 (v - u) (w - u)‖ ^ 2 := by
    intro u v w hnc
    by_contra hle
    have hnorm0 : ‖crossR3 (v - u) (w - u)‖ = 0 :=
      by nlinarith [le_of_not_gt hle, norm_nonneg (crossR3 (v - u) (w - u))]
    have hc0 : crossR3 (v - u) (w - u) = 0 := norm_eq_zero.mp hnorm0
    have hc0_0 : (v 1 - u 1) * (w 2 - u 2) - (v 2 - u 2) * (w 1 - u 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc0
    have hc0_1 : (v 2 - u 2) * (w 0 - u 0) - (v 0 - u 0) * (w 2 - u 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc0
    have hc0_2 : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc0
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hvu : v = u
    · refine ⟨u, w - u, fun q hq => ?_⟩
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hvu]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨u, v - u, ?_⟩
      have hex_i : ∃ i : Fin 3, v i - u i ≠ 0 := by
        by_contra hall
        apply hvu; ext i; linarith [show v i - u i = 0 from not_not.mp (not_exists.mp hall i)]
      rcases hex_i with ⟨i₀, hi₀⟩
      let lam : ℝ := (w i₀ - u i₀) / (v i₀ - u i₀)
      have hw_eq : w = lam • (v - u) + u := by
        ext j
        change w j = lam * (v j - u j) + u j
        have hmul : (v i₀ - u i₀) * ((w j - u j) - lam * (v j - u j)) = 0 := by
          dsimp [lam]
          have hdiv : (v i₀ - u i₀) * ((w i₀ - u i₀) / (v i₀ - u i₀) * (v j - u j)) =
              (w i₀ - u i₀) * (v j - u j) := by field_simp [hi₀]
          rw [mul_sub, hdiv]
          fin_cases i₀ <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hi₀
        · linarith
      intro q hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨lam, hw_eq⟩

  let oppFunc : R3 → R3 → R3 → R3 → ℝ := fun a' b' c' x =>
    inner ℝ (crossR3 (crossR3 (b' - a') (c' - a')) (b' - a')) (x - a')

  have hOpp_self : ∀ a' b' c' : R3, oppFunc a' b' c' a' = 0 := by
    intro a' b' c'
    dsimp [oppFunc]
    rw [sub_self, inner_zero_right]

  have hOpp_snd : ∀ a' b' c' : R3, oppFunc a' b' c' b' = 0 := by
    intro a' b' c'
    dsimp [oppFunc]
    set d₁ : R3 := b' - a'
    set n : R3 := crossR3 d₁ (c' - a')
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change d₁ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₁ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
      d₁ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = 0
    ring

  have hOpp_thd_pos : ∀ a' b' c' : R3, ¬ Collinear ℝ ({a', b', c'} : Set R3) →
      0 < oppFunc a' b' c' c' := by
    intro a' b' c' hnc
    dsimp [oppFunc]
    set d₁ : R3 := b' - a'
    set d₂ : R3 := c' - a'
    set n : R3 := crossR3 d₁ d₂
    have hn_pos : 0 < ‖n‖ ^ 2 := hCrossPos a' b' c' hnc
    have hn_sq : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hInner_c : inner ℝ (crossR3 n d₁) d₂ = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hn0 : n 0 = d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 := rfl
      have hn1 : n 1 = d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 := rfl
      have hn2 : n 2 = d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 := rfl
      change d₂ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₂ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
        d₂ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
      rw [hn0, hn1, hn2]; ring
    linarith

  have hOpp_aff2 : ∀ (a' b' c' x₁ x₂ : R3) (α β : ℝ), α + β = 1 →
      oppFunc a' b' c' (α • x₁ + β • x₂) =
        α * oppFunc a' b' c' x₁ + β * oppFunc a' b' c' x₂ := by
    intro a' b' c' x₁ x₂ α β hαβ
    dsimp [oppFunc]
    have hsub : (α • x₁ + β • x₂) - a' = α • (x₁ - a') + β • (x₂ - a') := by
      ext i
      change (α * x₁ i + β * x₂ i) - a' i = α * (x₁ i - a' i) + β * (x₂ i - a' i)
      calc (α * x₁ i + β * x₂ i) - a' i
          = (α * x₁ i + β * x₂ i) - (α + β) * a' i := by rw [hαβ, one_mul]
        _ = α * (x₁ i - a' i) + β * (x₂ i - a' i) := by ring
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]

  have hOpp_bary3 : ∀ (a' b' c' : R3) (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
      oppFunc a' b' c' (α₀ • a' + α₁ • b' + α₂ • c') = α₂ * oppFunc a' b' c' c' := by
    intro a' b' c' α₀ α₁ α₂ hsum
    have hsub : (α₀ • a' + α₁ • b' + α₂ • c') - a' = α₁ • (b' - a') + α₂ • (c' - a') := by
      ext i
      change (α₀ * a' i + α₁ * b' i + α₂ * c' i) - a' i =
        α₁ * (b' i - a' i) + α₂ * (c' i - a' i)
      calc (α₀ * a' i + α₁ * b' i + α₂ * c' i) - a' i
          = (α₀ * a' i + α₁ * b' i + α₂ * c' i) - (α₀ + α₁ + α₂) * a' i := by rw [hsum, one_mul]
        _ = α₁ * (b' i - a' i) + α₂ * (c' i - a' i) := by ring
    have h1 : oppFunc a' b' c' b' = 0 := hOpp_snd a' b' c'
    dsimp [oppFunc] at h1 ⊢
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, h1, mul_zero, zero_add]

  have hOpp_seg0 : ∀ (a' b' c' q : R3), q ∈ segment ℝ a' b' → oppFunc a' b' c' q = 0 := by
    intro a' b' c' q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨θ, _, rfl⟩
    dsimp only
    rw [hOpp_aff2 a' b' c' a' b' (1 - θ) θ (by ring), hOpp_self, hOpp_snd]
    ring

  have hVert_of_oppPos : ∀ (a' b' c' x : R3) (W : Set R3),
      W ⊆ {a', b', c'} → x ∈ convexHull ℝ W → 0 < oppFunc a' b' c' x → c' ∈ W := by
    intro a' b' c' x W hW hx hpos
    by_contra hc_not
    have hConvLe : Convex ℝ {y : R3 | oppFunc a' b' c' y ≤ 0} := by
      intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
      change oppFunc a' b' c' (α • y₁ + β • y₂) ≤ 0
      rw [hOpp_aff2 a' b' c' y₁ y₂ α β hαβ]
      have h1 : oppFunc a' b' c' y₁ ≤ 0 := hy₁
      have h2 : oppFunc a' b' c' y₂ ≤ 0 := hy₂
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα h1)
        (mul_nonpos_of_nonneg_of_nonpos hβ h2)
    have hSubLe : W ⊆ {y : R3 | oppFunc a' b' c' y ≤ 0} := by
      intro q hqW
      change oppFunc a' b' c' q ≤ 0
      have hq3 : q ∈ ({a', b', c'} : Set R3) := hW hqW
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq3
      rcases hq3 with rfl | rfl | rfl
      · rw [hOpp_self]
      · rw [hOpp_snd]
      · exact absurd hqW hc_not
    have hx_le : oppFunc a' b' c' x ≤ 0 := convexHull_min hSubLe hConvLe hx
    linarith

  have hHull3_weights : ∀ (a b c x : R3),
      x ∈ convexHull ℝ ({a, b, c} : Set R3) →
      ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        x = α₀ • a + α₁ • b + α₂ • c := by
    intro a b c x hx
    let B : Set R3 := {y : R3 | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ y = α₀ • a + α₁ • b + α₂ • c}
    have hConvB : Convex ℝ B := by
      rintro y₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩
             y₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, rfl⟩ u v hu hv huv
      refine ⟨u * α₀ + v * β₀, u * α₁ + v * β₁, u * α₂ + v * β₂,
        add_nonneg (mul_nonneg hu hα₀) (mul_nonneg hv hβ₀),
        add_nonneg (mul_nonneg hu hα₁) (mul_nonneg hv hβ₁),
        add_nonneg (mul_nonneg hu hα₂) (mul_nonneg hv hβ₂),
        by calc (u * α₀ + v * β₀) + (u * α₁ + v * β₁) + (u * α₂ + v * β₂)
            = u * (α₀ + α₁ + α₂) + v * (β₀ + β₁ + β₂) := by ring
          _ = u * 1 + v * 1 := by rw [hα_sum, hβ_sum]
          _ = 1 := by linarith,
        by ext i; simp; ring⟩
    have hSubB : ({a, b, c} : Set R3) ⊆ B := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hSubB hConvB hx

  have hCentroid_open : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      triCentroid t ∈ surfTriOpen t := by
    rintro ⟨a, b, c⟩ hNC
    dsimp only at hNC
    have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by rwa [hSet_bca]
    have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by rwa [hSet_cab]
    have hcent_hull : triCentroid (a, b, c) ∈ convexHull ℝ ({a, b, c} : Set R3) := by
      have h1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
      have h2 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c ∈
          convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp))
          (by norm_num) (by norm_num) (by norm_num)
      convert h2 using 1
      unfold triCentroid; ext i; simp; ring
    refine ⟨hcent_hull, ?_⟩
    rintro ((hab | hbc) | hca)
    · have h0 := hOpp_seg0 a b c _ hab
      have hcent_abc : triCentroid (a, b, c) =
          (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c := by
        unfold triCentroid; ext i; simp
      rw [hcent_abc, hOpp_bary3 a b c (1 / 3) (1 / 3) (1 / 3) (by norm_num)] at h0
      linarith [hOpp_thd_pos a b c hNC]
    · have h0 := hOpp_seg0 b c a _ hbc
      have hcent_bca : triCentroid (a, b, c) =
          (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c + (1 / 3 : ℝ) • a := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_bca, hOpp_bary3 b c a (1 / 3) (1 / 3) (1 / 3) (by norm_num)] at h0
      linarith [hOpp_thd_pos b c a hNC_bca]
    · have h0 := hOpp_seg0 c a b _ hca
      have hcent_cab : triCentroid (a, b, c) =
          (1 / 3 : ℝ) • c + (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_cab, hOpp_bary3 c a b (1 / 3) (1 / 3) (1 / 3) (by norm_num)] at h0
      linarith [hOpp_thd_pos c a b hNC_cab]

  have hOpen_forces_verts : ∀ (t : AnnTri3) (x : R3) (W : Set R3),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      x ∈ surfTriOpen t →
      W ⊆ {t.1, t.2.1, t.2.2} →
      x ∈ convexHull ℝ W →
      t.1 ∈ W ∧ t.2.1 ∈ W ∧ t.2.2 ∈ W := by
    rintro ⟨a, b, c⟩ x W hNC ⟨hx_hull, hx_not_edges⟩ hW hxW
    dsimp only at hNC hW
    have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by rwa [hSet_bca]
    have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by rwa [hSet_cab]
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hx_eq⟩ := hHull3_weights a b c x hx_hull
    have hα₀_pos : 0 < α₀ := by
      rcases eq_or_lt_of_le hα₀ with rfl | hpos
      · exfalso; apply hx_not_edges; left; right
        rw [segment_eq_image]
        refine ⟨α₂, ⟨hα₂, by linarith⟩, ?_⟩
        dsimp only
        have hα₁_eq : α₁ = 1 - α₂ := by linarith
        rw [hx_eq, hα₁_eq]; ext i; simp
      · exact hpos
    have hα₁_pos : 0 < α₁ := by
      rcases eq_or_lt_of_le hα₁ with rfl | hpos
      · exfalso; apply hx_not_edges; right
        rw [segment_eq_image]
        refine ⟨α₀, ⟨hα₀, by linarith⟩, ?_⟩
        dsimp only
        have hα₂_eq : α₂ = 1 - α₀ := by linarith
        rw [hx_eq, hα₂_eq]; ext i; simp; ring
      · exact hpos
    have hα₂_pos : 0 < α₂ := by
      rcases eq_or_lt_of_le hα₂ with rfl | hpos
      · exfalso; apply hx_not_edges; left; left
        rw [segment_eq_image]
        refine ⟨α₁, ⟨hα₁, by linarith⟩, ?_⟩
        dsimp only
        have hα₀_eq : α₀ = 1 - α₁ := by linarith
        rw [hx_eq, hα₀_eq]; ext i; simp
      · exact hpos
    have hW_bca : W ⊆ {b, c, a} := by rwa [hSet_bca]
    have hW_cab : W ⊆ {c, a, b} := by rwa [hSet_cab]
    refine ⟨?_, ?_, ?_⟩
    · refine hVert_of_oppPos b c a x W hW_bca hxW ?_
      have hx_bca : x = α₁ • b + α₂ • c + α₀ • a := by rw [hx_eq]; abel
      rw [hx_bca, hOpp_bary3 b c a α₁ α₂ α₀ (by linarith)]
      exact mul_pos hα₀_pos (hOpp_thd_pos b c a hNC_bca)
    · refine hVert_of_oppPos c a b x W hW_cab hxW ?_
      have hx_cab : x = α₂ • c + α₀ • a + α₁ • b := by rw [hx_eq]; abel
      rw [hx_cab, hOpp_bary3 c a b α₂ α₀ α₁ (by linarith)]
      exact mul_pos hα₁_pos (hOpp_thd_pos c a b hNC_cab)
    · refine hVert_of_oppPos a b c x W hW hxW ?_
      rw [hx_eq, hOpp_bary3 a b c α₀ α₁ α₂ hα_sum]
      exact mul_pos hα₂_pos (hOpp_thd_pos a b c hNC)

  have hOpenSeg_oppSigns : ∀ (a' b' c' z : R3),
      ¬ Collinear ℝ ({a', b', c'} : Set R3) →
      z ∈ openSegment ℝ a' b' →
      oppFunc a' b' c' z = 0 ∧ 0 < oppFunc b' c' a' z ∧ 0 < oppFunc c' a' b' z := by
    intro a' b' c' z hnc hz
    have hnc_bca : ¬ Collinear ℝ ({b', c', a'} : Set R3) := by rwa [hSet_bca]
    have hnc_cab : ¬ Collinear ℝ ({c', a', b'} : Set R3) := by rwa [hSet_cab]
    have hseg : z ∈ segment ℝ a' b' := openSegment_subset_segment ℝ a' b' hz
    rw [openSegment_eq_image] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, hz_eq⟩
    dsimp only at hz_eq
    refine ⟨hOpp_seg0 a' b' c' z hseg, ?_, ?_⟩
    · have hz_bca : z = θ • b' + (0 : ℝ) • c' + (1 - θ) • a' := by
        rw [← hz_eq]; ext i; simp; ring
      rw [hz_bca, hOpp_bary3 b' c' a' θ 0 (1 - θ) (by ring)]
      exact mul_pos (by linarith) (hOpp_thd_pos b' c' a' hnc_bca)
    · have hz_cab : z = (0 : ℝ) • c' + (1 - θ) • a' + θ • b' := by
        rw [← hz_eq]; ext i; simp
      rw [hz_cab, hOpp_bary3 c' a' b' 0 (1 - θ) θ (by ring)]
      exact mul_pos hθ0 (hOpp_thd_pos c' a' b' hnc_cab)

  have hOpenEdge_forces_verts : ∀ (t : AnnTri3) (e : R3 × R3) (z : R3) (W : Set R3),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      e ∈ sgrs_triDirEdges t →
      z ∈ openSegment ℝ e.1 e.2 →
      W ⊆ {t.1, t.2.1, t.2.2} →
      z ∈ convexHull ℝ W →
      e.1 ∈ W ∧ e.2 ∈ W := by
    rintro ⟨a, b, c⟩ e z W hNC he hz hW hzW
    dsimp only at hNC hW
    have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by rwa [hSet_bca]
    have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by rwa [hSet_cab]
    have hW_bca : W ⊆ {b, c, a} := by rwa [hSet_bca]
    have hW_cab : W ⊆ {c, a, b} := by rwa [hSet_cab]
    simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨_, hp1, hp2⟩ := hOpenSeg_oppSigns a b c z hNC hz
      exact ⟨hVert_of_oppPos b c a z W hW_bca hzW hp1,
        hVert_of_oppPos c a b z W hW_cab hzW hp2⟩
    · obtain ⟨_, hp1, hp2⟩ := hOpenSeg_oppSigns b c a z hNC_bca hz
      exact ⟨hVert_of_oppPos c a b z W hW_cab hzW hp1,
        hVert_of_oppPos a b c z W hW hzW hp2⟩
    · obtain ⟨_, hp1, hp2⟩ := hOpenSeg_oppSigns c a b z hNC_cab hz
      exact ⟨hVert_of_oppPos a b c z W hW hzW hp1,
        hVert_of_oppPos b c a z W hW_bca hzW hp2⟩

  have hOpenEdges_disj : ∀ (t : AnnTri3) (e₁ e₂ : R3 × R3) (z : R3),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      e₁ ∈ sgrs_triDirEdges t →
      e₂ ∈ sgrs_triDirEdges t →
      z ∈ openSegment ℝ e₁.1 e₁.2 →
      z ∈ openSegment ℝ e₂.1 e₂.2 →
      e₁ = e₂ := by
    rintro ⟨a, b, c⟩ e₁ e₂ z hNC he₁ he₂ hz₁ hz₂
    dsimp only at hNC
    have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by rwa [hSet_bca]
    have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by rwa [hSet_cab]
    simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    · rfl
    · linarith [(hOpenSeg_oppSigns a b c z hNC hz₁).2.1,
        (hOpenSeg_oppSigns b c a z hNC_bca hz₂).1]
    · linarith [(hOpenSeg_oppSigns a b c z hNC hz₁).2.2,
        (hOpenSeg_oppSigns c a b z hNC_cab hz₂).1]
    · linarith [(hOpenSeg_oppSigns b c a z hNC_bca hz₁).1,
        (hOpenSeg_oppSigns a b c z hNC hz₂).2.1]
    · rfl
    · linarith [(hOpenSeg_oppSigns b c a z hNC_bca hz₁).2.1,
        (hOpenSeg_oppSigns c a b z hNC_cab hz₂).1]
    · linarith [(hOpenSeg_oppSigns c a b z hNC_cab hz₁).1,
        (hOpenSeg_oppSigns a b c z hNC hz₂).2.2]
    · linarith [(hOpenSeg_oppSigns c a b z hNC_cab hz₁).2.2,
        (hOpenSeg_oppSigns b c a z hNC_bca hz₂).1]
    · rfl

  have hUniqueDirEdge : ∀ (L : List AnnTri3), L.Nodup → (annDirEdges L).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
        e ∈ sgrs_triDirEdges t₁ → e ∈ sgrs_triDirEdges t₂ → t₁ = t₂ := by
    intro L hNdL hNdE
    induction L with
    | nil => simp
    | cons u us ih =>
      rcases List.nodup_cons.mp hNdL with ⟨_, hus_nd⟩
      change (sgrs_triDirEdges u ++ annDirEdges us).Nodup at hNdE
      rcases List.nodup_append.mp hNdE with ⟨_, hus_ndE, hdisj⟩
      intro t₁ ht₁ t₂ ht₂ e he₁ he₂
      rcases List.mem_cons.mp ht₁ with rfl | ht₁'
      · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · rfl
        · exfalso
          exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂', he₂⟩) rfl
      · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · exfalso
          exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁', he₁⟩) rfl
        · exact ih hus_nd hus_ndE t₁ ht₁' t₂ ht₂' e he₁ he₂

  have hNoRevSelf : ∀ (t : AnnTri3) (e : R3 × R3),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      e ∈ sgrs_triDirEdges t →
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ sgrs_triDirEdges t := by
    rintro ⟨p₀, p₁, p₂⟩ e hNC he
    obtain ⟨h01, h12, h20⟩ := hDistinctVerts (p₀, p₁, p₂) hNC
    dsimp only at h01 h12 h20
    simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl
    · refine ⟨h01, ?_⟩
      rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
      · exact h01 h1.symm
      · exact h20 h2.symm
      · exact h12 h1
    · refine ⟨h12, ?_⟩
      rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
      · exact h20 h1
      · exact h12 h1.symm
      · exact h01 h2.symm
    · refine ⟨h20, ?_⟩
      rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
      · exact h12 h2.symm
      · exact h01 h1
      · exact h20 h1.symm

  have hTwoVerts_dirEdge : ∀ (t : AnnTri3) (a b : R3),
      a ≠ b →
      a ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      b ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      (a, b) ∈ sgrs_triDirEdges t ∨ (b, a) ∈ sgrs_triDirEdges t := by
    rintro ⟨p₀, p₁, p₂⟩ a b hab ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals try exact absurd rfl hab
    all_goals simp [sgrs_triDirEdges]

  have hEdges_sub_tri : ∀ t : AnnTri3, surfTriEdges t ⊆ annTriSet t := by
    rintro ⟨a, b, c⟩ x ((hab | hbc) | hca)
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hab
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hbc
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hca

  have hDirEdge_sub_edges : ∀ (t : AnnTri3) (e : R3 × R3),
      e ∈ sgrs_triDirEdges t → segment ℝ e.1 e.2 ⊆ surfTriEdges t := by
    rintro ⟨a, b, c⟩ e he x hx
    simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

  have hMem_bdryEdges : ∀ (S : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges S ↔ e ∈ annDirEdges S ∧ (e.2, e.1) ∉ annDirEdges S := by
    intro S e
    unfold annBdryEdges
    rw [List.mem_filter]
    exact and_congr_right fun _ =>
      @decide_eq_true_iff ((e.2, e.1) ∉ annDirEdges S) (Classical.propDecidable _)

  have hSingleOpenDisj : ∀ (S : List AnnTri3), caps_IsConfSurf2 S →
      ∀ t₀ ∈ S, ∀ t ∈ S, ∀ x : R3, x ∈ surfTriOpen t₀ → x ∈ annTriSet t → t = t₀ := by
    intro S hConf t₀ ht₀ t ht x hx_open hx_t
    by_contra hne
    have hx_inter : x ∈ annTriSet t₀ ∩ annTriSet t := ⟨hx_open.1, hx_t⟩
    rw [hConf.2.2.2.2 t₀ ht₀ t ht] at hx_inter
    have hSub : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆
        {t₀.1, t₀.2.1, t₀.2.2} := Set.inter_subset_left
    obtain ⟨hv1, hv2, hv3⟩ :=
      hOpen_forces_verts t₀ x _ (hConf.2.2.1 t₀ ht₀) hx_open hSub hx_inter
    obtain ⟨h01, h12, h20⟩ := hDistinctVerts t₀ (hConf.2.2.1 t₀ ht₀)
    have ha : t₀.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hv1.2
    have hb : t₀.2.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hv2.2
    have hc : t₀.2.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hv3.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    have hSetEq : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
      rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> rcases hc with h3 | h3 | h3
      all_goals try (exfalso; exact h01 (h1.trans h2.symm))
      all_goals try (exfalso; exact h12 (h2.trans h3.symm))
      all_goals try (exfalso; exact h20 (h3.trans h1.symm))
      all_goals (ext q; simp [h1, h2, h3]; try tauto)
    exact hConf.2.2.2.1 t₀ ht₀ t ht (Ne.symm hne) hSetEq

  have hOpenDisjBdry : ∀ (S : List AnnTri3), caps_IsConfSurf2 S →
      ∀ t₀ ∈ S, ∀ x : R3, x ∈ surfTriOpen t₀ → x ∉ annBdryCarrier S := by
    rintro S hConf t₀ ht₀ x hx_open ⟨e, he_bdry, hx_seg⟩
    have he_dir : e ∈ annDirEdges S := ((hMem_bdryEdges S e).mp he_bdry).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, he_t⟩
    have hx_edges_t : x ∈ surfTriEdges t := hDirEdge_sub_edges t e he_t hx_seg
    have ht_eq : t = t₀ :=
      hSingleOpenDisj S hConf t₀ ht₀ t ht x hx_open (hEdges_sub_tri t hx_edges_t)
    rw [ht_eq] at hx_edges_t
    exact hx_open.2 hx_edges_t

  have hSingleEdgeInc : ∀ (S : List AnnTri3), caps_IsConfSurf2 S →
      ∀ t₀ ∈ S, ∀ (a b : R3), (a, b) ∈ sgrs_triDirEdges t₀ →
      ∀ z ∈ openSegment ℝ a b, ∀ t ∈ S,
        z ∈ annTriSet t ↔ (t = t₀ ∨ (b, a) ∈ sgrs_triDirEdges t) := by
    intro S hConf t₀ ht₀ a b hab_dir z hz_open t ht
    have hz_seg : z ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hz_open
    have hz_t0 : z ∈ annTriSet t₀ :=
      hEdges_sub_tri t₀ (hDirEdge_sub_edges t₀ (a, b) hab_dir hz_seg)
    have hab_ne : a ≠ b := (hNoRevSelf t₀ (a, b) (hConf.2.2.1 t₀ ht₀) hab_dir).1
    constructor
    · intro hz_t
      have hz_inter : z ∈ annTriSet t₀ ∩ annTriSet t := ⟨hz_t0, hz_t⟩
      rw [hConf.2.2.2.2 t₀ ht₀ t ht] at hz_inter
      have hSub0 : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆
          {t₀.1, t₀.2.1, t₀.2.2} := Set.inter_subset_left
      obtain ⟨ha_in, hb_in⟩ :=
        hOpenEdge_forces_verts t₀ (a, b) z _ (hConf.2.2.1 t₀ ht₀) hab_dir hz_open hSub0 hz_inter
      rcases hTwoVerts_dirEdge t a b hab_ne ha_in.2 hb_in.2 with hab_t | hba_t
      · exact Or.inl (hUniqueDirEdge S hConf.1 hConf.2.1 t ht t₀ ht₀ (a, b) hab_t hab_dir)
      · exact Or.inr hba_t
    · rintro (rfl | hba_t)
      · exact hz_t0
      · have hz_symm : z ∈ segment ℝ b a :=
          openSegment_subset_segment ℝ b a ((openSegment_symm ℝ a b) ▸ hz_open)
        exact hEdges_sub_tri t (hDirEdge_sub_edges t (b, a) hba_t hz_symm)

  have hCrossOpen12 : ∀ t₀ ∈ K₁, ∀ t ∈ K₂, ∀ x : R3,
      x ∈ surfTriOpen t₀ → x ∉ annTriSet t := by
    intro t₀ ht₀ t ht x hx_open hx_t
    have hx_inter : x ∈ annSurfCarrier K₁ ∩ annSurfCarrier K₂ :=
      ⟨⟨t₀, ht₀, hx_open.1⟩, ⟨t, ht, hx_t⟩⟩
    rw [hInter] at hx_inter
    exact hOpenDisjBdry K₁ hConf₁ t₀ ht₀ x hx_open hx_inter

  have hCrossOpen21 : ∀ t₀ ∈ K₂, ∀ t ∈ K₁, ∀ x : R3,
      x ∈ surfTriOpen t₀ → x ∉ annTriSet t := by
    intro t₀ ht₀ t ht x hx_open hx_t
    have hx_inter : x ∈ annSurfCarrier K₁ ∩ annSurfCarrier K₂ :=
      ⟨⟨t, ht, hx_t⟩, ⟨t₀, ht₀, hx_open.1⟩⟩
    rw [hInter, ← hBdry_eq] at hx_inter
    exact hOpenDisjBdry K₂ hConf₂ t₀ ht₀ x hx_open hx_inter

  have hDisj_K12 : K₁.Disjoint K₂ := by
    intro t ht₁ ht₂
    have hc_open : triCentroid t ∈ surfTriOpen t :=
      hCentroid_open t (hConf₁.2.2.1 t ht₁)
    exact hCrossOpen12 t ht₁ t ht₂ (triCentroid t) hc_open hc_open.1

  have hNodup_sig : K_sig.Nodup :=
    List.Nodup.append hConf₁.1 hConf₂.1 hDisj_K12

  have hOpenDisj_sig : ∀ t₀ ∈ K_sig, ∀ t ∈ K_sig, t ≠ t₀ →
      Disjoint (surfTriOpen t₀) (annTriSet t) := by
    intro t₀ ht₀ t ht hne
    rw [Set.disjoint_left]
    intro x hx_open hx_t
    rcases List.mem_append.mp ht₀ with ht₀_1 | ht₀_2 <;>
      rcases List.mem_append.mp ht with ht_1 | ht_2
    · exact hne (hSingleOpenDisj K₁ hConf₁ t₀ ht₀_1 t ht_1 x hx_open hx_t)
    · exact hCrossOpen12 t₀ ht₀_1 t ht_2 x hx_open hx_t
    · exact hCrossOpen21 t₀ ht₀_2 t ht_1 x hx_open hx_t
    · exact hne (hSingleOpenDisj K₂ hConf₂ t₀ ht₀_2 t ht_2 x hx_open hx_t)

  have hSeg_to_openSeg : ∀ (u v z : R3),
      z ∈ segment ℝ u v → z ≠ u → z ≠ v → z ∈ openSegment ℝ u v := by
    intro u v z hz hzu hzv
    rw [segment_eq_image] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, hz_eq⟩
    dsimp only at hz_eq
    have hθ_gt0 : 0 < θ := by
      rcases eq_or_lt_of_le hθ0 with rfl | hpos
      · exfalso; apply hzu; rw [← hz_eq]; simp
      · exact hpos
    have hθ_lt1 : θ < 1 := by
      rcases lt_or_eq_of_le hθ1 with hlt | rfl
      · exact hlt
      · exfalso; apply hzv; rw [← hz_eq]; simp
    rw [openSegment_eq_image]
    exact ⟨θ, ⟨hθ_gt0, hθ_lt1⟩, hz_eq⟩

  have hDirEdge_verts : ∀ (S : List AnnTri3) (t : AnnTri3) (e : R3 × R3),
      t ∈ S → e ∈ sgrs_triDirEdges t →
      e.1 ∈ sgrs_allVerts S ∧ e.2 ∈ sgrs_allVerts S := by
    intro S t e ht he
    simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩

  have hEdges_to_openDirEdge : ∀ (S : List AnnTri3) (t : AnnTri3) (z : R3),
      t ∈ S → z ∉ sgrs_allVerts S → z ∈ surfTriEdges t →
      ∃ e ∈ sgrs_triDirEdges t, z ∈ openSegment ℝ e.1 e.2 := by
    intro S t z ht hz_notV hz_edges
    have hne1 : z ≠ t.1 := fun h => hz_notV ⟨t, ht, Or.inl h⟩
    have hne2 : z ≠ t.2.1 := fun h => hz_notV ⟨t, ht, Or.inr (Or.inl h)⟩
    have hne3 : z ≠ t.2.2 := fun h => hz_notV ⟨t, ht, Or.inr (Or.inr h)⟩
    rcases hz_edges with (h12 | h23) | h31
    · exact ⟨(t.1, t.2.1), by simp [sgrs_triDirEdges],
        hSeg_to_openSeg t.1 t.2.1 z h12 hne1 hne2⟩
    · exact ⟨(t.2.1, t.2.2), by simp [sgrs_triDirEdges],
        hSeg_to_openSeg t.2.1 t.2.2 z h23 hne2 hne3⟩
    · exact ⟨(t.2.2, t.1), by simp [sgrs_triDirEdges],
        hSeg_to_openSeg t.2.2 t.1 z h31 hne3 hne1⟩

  have hClosedSeg : ∀ u v : R3, IsClosed (segment ℝ u v) := by
    intro u v
    rw [← convexHull_pair]
    have hFin : ({u, v} : Set R3).Finite := (Set.finite_singleton v).insert u
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

  have hClosedOtherList : ∀ (e₁ : R3 × R3) (L : List (R3 × R3)),
      IsClosed {y : R3 | ∃ e' ∈ L, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} := by
    intro e₁ L
    induction L with
    | nil =>
      have hEq : {y : R3 | ∃ e' ∈ ([] : List (R3 × R3)), e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} = ∅ := by
        ext y; simp
      rw [hEq]; exact isClosed_empty
    | cons d ds ih =>
      by_cases hd : d = e₁
      · have hEq : {y : R3 | ∃ e' ∈ d :: ds, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} =
            {y : R3 | ∃ e' ∈ ds, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} := by
          ext y; simp [hd]
        rw [hEq]; exact ih
      · have hEq : {y : R3 | ∃ e' ∈ d :: ds, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} =
            segment ℝ d.1 d.2 ∪ {y : R3 | ∃ e' ∈ ds, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2} := by
          ext y
          simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
          constructor
          · rintro ⟨e', rfl | hmem, hne, hy⟩
            · exact Or.inl hy
            · exact Or.inr ⟨e', hmem, hne, hy⟩
          · rintro (hy | ⟨e', hmem, hne, hy⟩)
            · exact ⟨d, Or.inl rfl, hd, hy⟩
            · exact ⟨e', Or.inr hmem, hne, hy⟩
        rw [hEq]; exact (hClosedSeg d.1 d.2).union ih

  refine ⟨hNodup_sig, hOpenDisj_sig, ?_⟩
  rintro z ⟨_, hz_not_Vsig⟩ ⟨t₀, ht₀_sig, hz_edges₀⟩
  have hz_not_V1 : z ∉ sgrs_allVerts K₁ :=
    fun ⟨t, ht, hv⟩ => hz_not_Vsig ⟨t, List.mem_append_left K₂ ht, hv⟩
  have hz_not_V2 : z ∉ sgrs_allVerts K₂ :=
    fun ⟨t, ht, hv⟩ => hz_not_Vsig ⟨t, List.mem_append_right K₁ ht, hv⟩

  by_cases hz_bdry : z ∈ annBdryCarrier K₁
  · have hBdryPtUnique : ∀ (S : List AnnTri3), caps_IsConfSurf2 S →
        z ∉ sgrs_allVerts S → z ∈ annBdryCarrier S →
        ∃ t_s ∈ S, ∃ e_s ∈ annBdryEdges S,
          e_s ∈ sgrs_triDirEdges t_s ∧
          z ∈ openSegment ℝ e_s.1 e_s.2 ∧
          (∀ t ∈ S, z ∈ annTriSet t ↔ t = t_s) ∧
          (∀ e' ∈ annBdryEdges S, z ∈ segment ℝ e'.1 e'.2 → e' = e_s) := by
      intro S hConf hz_notVS ⟨e_s, he_s_bdry, hz_seg_s⟩
      obtain ⟨he_s_dir, he_s_norev⟩ := (hMem_bdryEdges S e_s).mp he_s_bdry
      rcases List.mem_flatMap.mp he_s_dir with ⟨t_s, ht_s, he_s_tri⟩
      obtain ⟨hv_s1, hv_s2⟩ := hDirEdge_verts S t_s e_s ht_s he_s_tri
      have hz_open_s : z ∈ openSegment ℝ e_s.1 e_s.2 :=
        hSeg_to_openSeg e_s.1 e_s.2 z hz_seg_s
          (fun h => hz_notVS (h ▸ hv_s1)) (fun h => hz_notVS (h ▸ hv_s2))
      have hTriIff : ∀ t ∈ S, z ∈ annTriSet t ↔ t = t_s := by
        intro t ht
        rw [hSingleEdgeInc S hConf t_s ht_s e_s.1 e_s.2 he_s_tri z hz_open_s t ht]
        exact ⟨fun h => h.elim id (fun hrev =>
          absurd (List.mem_flatMap.mpr ⟨t, ht, hrev⟩) he_s_norev),
          fun h => Or.inl h⟩
      refine ⟨t_s, ht_s, e_s, he_s_bdry, he_s_tri, hz_open_s, hTriIff, ?_⟩
      intro e' he'_bdry hz_seg'
      have he'_dir : e' ∈ annDirEdges S := ((hMem_bdryEdges S e').mp he'_bdry).1
      rcases List.mem_flatMap.mp he'_dir with ⟨t', ht', he'_tri⟩
      have hz_t' : z ∈ annTriSet t' :=
        hEdges_sub_tri t' (hDirEdge_sub_edges t' e' he'_tri hz_seg')
      have ht'_eq : t' = t_s := (hTriIff t' ht').mp hz_t'
      rw [ht'_eq] at he'_tri
      obtain ⟨hv'1, hv'2⟩ := hDirEdge_verts S t_s e' ht_s he'_tri
      have hz_open' : z ∈ openSegment ℝ e'.1 e'.2 :=
        hSeg_to_openSeg e'.1 e'.2 z hz_seg'
          (fun h => hz_notVS (h ▸ hv'1)) (fun h => hz_notVS (h ▸ hv'2))
      exact hOpenEdges_disj t_s e' e_s z (hConf.2.2.1 t_s ht_s) he'_tri he_s_tri hz_open' hz_open_s

    obtain ⟨t₁, ht₁_K1, e₁, he₁_bdry, he₁_tri, hz_open₁, hTriIff₁, hEdgeUniq₁⟩ :=
      hBdryPtUnique K₁ hConf₁ hz_not_V1 hz_bdry
    obtain ⟨t₂, ht₂_K2, e₂, he₂_bdry, he₂_tri, hz_open₂, hTriIff₂, _⟩ :=
      hBdryPtUnique K₂ hConf₂ hz_not_V2 (hBdry_eq.symm ▸ hz_bdry)

    have ht₁_sig : t₁ ∈ K_sig := List.mem_append_left K₂ ht₁_K1
    have ht₂_sig : t₂ ∈ K_sig := List.mem_append_right K₁ ht₂_K2
    have ht12_ne : t₁ ≠ t₂ := fun h => hDisj_K12 ht₁_K1 (h ▸ ht₂_K2)
    have hab₂_ne : e₂.1 ≠ e₂.2 := (hNoRevSelf t₂ e₂ (hConf₂.2.2.1 t₂ ht₂_K2) he₂_tri).1

    let E_other : Set R3 :=
      {y : R3 | ∃ e' ∈ annBdryEdges K₁, e' ≠ e₁ ∧ y ∈ segment ℝ e'.1 e'.2}
    have hClosed_Eother : IsClosed E_other := hClosedOtherList e₁ (annBdryEdges K₁)
    have hz_not_Eother : z ∉ E_other :=
      fun ⟨e', he'_b, hne, hz_s⟩ => hne (hEdgeUniq₁ e' he'_b hz_s)

    have hz_open₂_img : z ∈ (fun θ : ℝ => (1 - θ) • e₂.1 + θ • e₂.2) '' Set.Ioo (0 : ℝ) 1 := by
      rwa [← openSegment_eq_image]
    rcases hz_open₂_img with ⟨s₀, ⟨hs₀_0, hs₀_1⟩, hs₀_eq⟩
    let f : ℝ → R3 := fun s => (1 - s) • e₂.1 + s • e₂.2
    have hfs₀ : f s₀ = z := hs₀_eq
    have hCont_f : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)

    let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ f ⁻¹' (E_otherᶜ)
    have hOpen_U : IsOpen U :=
      isOpen_Ioo.inter ((isOpen_compl_iff.mpr hClosed_Eother).preimage hCont_f)
    have hs₀_U : s₀ ∈ U := ⟨⟨hs₀_0, hs₀_1⟩, by rw [Set.mem_preimage, hfs₀]; exact hz_not_Eother⟩
    obtain ⟨δ, hδ_pos, hBall_U⟩ := Metric.isOpen_iff.mp hOpen_U s₀ hs₀_U

    let s₁ : ℝ := s₀ + δ / 2
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hs₁_ball : s₁ ∈ Metric.ball s₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : s₁ - s₀ = δ / 2 := by dsimp [s₁]; ring
      rw [hsub, abs_of_pos hδ2_pos]
      linarith
    obtain ⟨⟨hs₁_0, hs₁_1⟩, hs₁_not_Eother⟩ := hBall_U hs₁_ball

    have hfs₁_seg₂ : f s₁ ∈ segment ℝ e₂.1 e₂.2 := by
      rw [segment_eq_image]
      exact ⟨s₁, ⟨le_of_lt hs₁_0, le_of_lt hs₁_1⟩, rfl⟩
    have hfs₁_bdry₁ : f s₁ ∈ annBdryCarrier K₁ := by
      rw [← hBdry_eq]
      exact ⟨e₂, he₂_bdry, hfs₁_seg₂⟩
    rcases hfs₁_bdry₁ with ⟨e'_hit, he'_hit_bdry, hfs₁_seg_hit⟩
    have he'_hit_eq : e'_hit = e₁ := by
      by_contra hne
      exact hs₁_not_Eother ⟨e'_hit, he'_hit_bdry, hne, hfs₁_seg_hit⟩
    rw [he'_hit_eq] at hfs₁_seg_hit

    have hfs₀_seg₁ : f s₀ ∈ segment ℝ e₁.1 e₁.2 := by
      rw [hfs₀]
      exact openSegment_subset_segment ℝ e₁.1 e₁.2 hz_open₁

    rw [segment_eq_image] at hfs₀_seg₁ hfs₁_seg_hit
    rcases hfs₀_seg₁ with ⟨lam₀, _, hlam₀⟩
    rcases hfs₁_seg_hit with ⟨lam₁, _, hlam₁⟩
    dsimp only at hlam₀ hlam₁

    let κ : ℝ := (lam₁ - lam₀) / (δ / 2)
    have hδ2_ne : δ / 2 ≠ 0 := ne_of_gt hδ2_pos
    have hcol_vec : e₂.2 - e₂.1 = κ • (e₁.2 - e₁.1) := by
      ext i
      change e₂.2 i - e₂.1 i = κ * (e₁.2 i - e₁.1 i)
      have h0i : (1 - lam₀) * e₁.1 i + lam₀ * e₁.2 i = (1 - s₀) * e₂.1 i + s₀ * e₂.2 i :=
        congrArg (fun x : R3 => x i) hlam₀
      have h1i : (1 - lam₁) * e₁.1 i + lam₁ * e₁.2 i =
          (1 - (s₀ + δ / 2)) * e₂.1 i + (s₀ + δ / 2) * e₂.2 i :=
        congrArg (fun x : R3 => x i) hlam₁
      have hdiff : (δ / 2) * (e₂.2 i - e₂.1 i) = (lam₁ - lam₀) * (e₁.2 i - e₁.1 i) := by
        calc (δ / 2) * (e₂.2 i - e₂.1 i)
            = ((1 - (s₀ + δ / 2)) * e₂.1 i + (s₀ + δ / 2) * e₂.2 i) -
                ((1 - s₀) * e₂.1 i + s₀ * e₂.2 i) := by ring
          _ = ((1 - lam₁) * e₁.1 i + lam₁ * e₁.2 i) - ((1 - lam₀) * e₁.1 i + lam₀ * e₁.2 i) := by
                rw [← h1i, ← h0i]
          _ = (lam₁ - lam₀) * (e₁.2 i - e₁.1 i) := by ring
      calc e₂.2 i - e₂.1 i
          = ((δ / 2) * (e₂.2 i - e₂.1 i)) / (δ / 2) := by field_simp [hδ2_ne]
        _ = ((lam₁ - lam₀) * (e₁.2 i - e₁.1 i)) / (δ / 2) := by rw [hdiff]
        _ = κ * (e₁.2 i - e₁.1 i) := by dsimp [κ]; ring

    have hκ_ne : κ ≠ 0 := by
      intro hκ0
      have hsub0 : e₂.2 - e₂.1 = 0 := by rw [hcol_vec, hκ0, zero_smul]
      exact hab₂_ne (sub_eq_zero.mp hsub0).symm

    refine ⟨t₁, t₂, e₁, e₂, κ, ht₁_sig, ht₂_sig, ht12_ne, he₁_tri, he₂_tri, hκ_ne,
      ?_, hz_open₁, hz_open₂, hcol_vec⟩
    intro t ht
    constructor
    · intro hz_t
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact Or.inl ((hTriIff₁ t ht1).mp hz_t)
      · exact Or.inr ((hTriIff₂ t ht2).mp hz_t)
    · rintro (ht_eq | ht_eq) <;> rw [ht_eq]
      · exact (hTriIff₁ t₁ ht₁_K1).mpr rfl
      · exact (hTriIff₂ t₂ ht₂_K2).mpr rfl

  · have hz_not_inter : z ∉ annSurfCarrier K₁ ∩ annSurfCarrier K₂ := by
      rwa [hInter]
    have hInteriorGlue : ∀ (S_in S_out : List AnnTri3),
        caps_IsConfSurf2 S_in →
        t₀ ∈ S_in →
        z ∉ sgrs_allVerts S_in →
        z ∉ annBdryCarrier S_in →
        z ∉ annSurfCarrier S_out →
        (∀ t ∈ S_in, t ∈ K_sig) →
        (∀ t ∈ K_sig, t ∈ S_in ∨ t ∈ S_out) →
        ∃ (t₁ t₂ : AnnTri3) (e₁ e₂ : R3 × R3) (κ : ℝ),
          t₁ ∈ K_sig ∧ t₂ ∈ K_sig ∧ t₁ ≠ t₂ ∧
          e₁ ∈ sgrs_triDirEdges t₁ ∧ e₂ ∈ sgrs_triDirEdges t₂ ∧ κ ≠ 0 ∧
          (∀ t ∈ K_sig, z ∈ annTriSet t ↔ (t = t₁ ∨ t = t₂)) ∧
          z ∈ openSegment ℝ e₁.1 e₁.2 ∧
          z ∈ openSegment ℝ e₂.1 e₂.2 ∧
          e₂.2 - e₂.1 = κ • (e₁.2 - e₁.1) := by
      intro S_in S_out hConf_in ht₀_in hz_not_Vin hz_not_Bin hz_not_Sout hSub_in hSplit_sig
      obtain ⟨e₁, he₁_tri, hz_open₁⟩ :=
        hEdges_to_openDirEdge S_in t₀ z ht₀_in hz_not_Vin hz_edges₀
      have he₁_dir : e₁ ∈ annDirEdges S_in := List.mem_flatMap.mpr ⟨t₀, ht₀_in, he₁_tri⟩
      have hrev_dir : (e₁.2, e₁.1) ∈ annDirEdges S_in := by
        by_contra hnot_rev
        have he₁_bdry : e₁ ∈ annBdryEdges S_in :=
          (hMem_bdryEdges S_in e₁).mpr ⟨he₁_dir, hnot_rev⟩
        exact hz_not_Bin ⟨e₁, he₁_bdry, openSegment_subset_segment ℝ e₁.1 e₁.2 hz_open₁⟩
      rcases List.mem_flatMap.mp hrev_dir with ⟨t₂, ht₂_in, he₂_tri⟩
      let e₂ : R3 × R3 := (e₁.2, e₁.1)
      have ht₁_ne_t₂ : t₀ ≠ t₂ := by
        intro hEq
        rw [← hEq] at he₂_tri
        exact (hNoRevSelf t₀ e₁ (hConf_in.2.2.1 t₀ ht₀_in) he₁_tri).2 he₂_tri
      have hz_open₂ : z ∈ openSegment ℝ e₂.1 e₂.2 :=
        (openSegment_symm ℝ e₁.1 e₁.2) ▸ hz_open₁
      have hcol : e₂.2 - e₂.1 = (-1 : ℝ) • (e₁.2 - e₁.1) := by
        dsimp [e₂]; ext i; simp
      refine ⟨t₀, t₂, e₁, e₂, -1, hSub_in t₀ ht₀_in, hSub_in t₂ ht₂_in, ht₁_ne_t₂,
        he₁_tri, he₂_tri, by norm_num, ?_, hz_open₁, hz_open₂, hcol⟩
      intro t ht
      constructor
      · intro hz_t
        rcases hSplit_sig t ht with ht_in | ht_out
        · rcases (hSingleEdgeInc S_in hConf_in t₀ ht₀_in e₁.1 e₁.2 he₁_tri z hz_open₁ t ht_in).mp hz_t
            with rfl | hrev_t
          · exact Or.inl rfl
          · exact Or.inr (hUniqueDirEdge S_in hConf_in.1 hConf_in.2.1 t ht_in t₂ ht₂_in
              (e₁.2, e₁.1) hrev_t he₂_tri)
        · exact absurd ⟨t, ht_out, hz_t⟩ hz_not_Sout
      · rintro (ht_eq | ht_eq) <;> rw [ht_eq]
        · exact (hSingleEdgeInc S_in hConf_in t₀ ht₀_in e₁.1 e₁.2 he₁_tri z hz_open₁ t₀ ht₀_in).mpr
            (Or.inl rfl)
        · exact (hSingleEdgeInc S_in hConf_in t₀ ht₀_in e₁.1 e₁.2 he₁_tri z hz_open₁ t₂ ht₂_in).mpr
            (Or.inr he₂_tri)

    rcases List.mem_append.mp ht₀_sig with ht₀_1 | ht₀_2
    · have hz_S1 : z ∈ annSurfCarrier K₁ := ⟨t₀, ht₀_1, hEdges_sub_tri t₀ hz_edges₀⟩
      have hz_not_S2 : z ∉ annSurfCarrier K₂ := fun hz_S2 => hz_not_inter ⟨hz_S1, hz_S2⟩
      exact hInteriorGlue K₁ K₂ hConf₁ ht₀_1 hz_not_V1 hz_bdry hz_not_S2
        (fun _ h => List.mem_append_left K₂ h) (fun _ h => List.mem_append.mp h)
    · have hz_S2 : z ∈ annSurfCarrier K₂ := ⟨t₀, ht₀_2, hEdges_sub_tri t₀ hz_edges₀⟩
      have hz_not_S1 : z ∉ annSurfCarrier K₁ := fun hz_S1 => hz_not_inter ⟨hz_S1, hz_S2⟩
      have hz_not_B2 : z ∉ annBdryCarrier K₂ := by rwa [hBdry_eq]
      exact hInteriorGlue K₂ K₁ hConf₂ ht₀_2 hz_not_V2 hz_not_B2 hz_not_S1
        (fun _ h => List.mem_append_right K₁ h)
        (fun _ h => (List.mem_append.mp h).symm)


theorem sgrs_planar_shadow_avoidance_and_detour : (∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))) (q₀ : ℝ × ℝ) (ρ : ℝ),
      0 < ρ →
      IsClosed {q : ℝ × ℝ | ∃ s ∈ segs, q ∈ segment ℝ s.1 s.2} ∧
      ∃ q' ∈ sgrs_openSq2 q₀ ρ, ∀ s ∈ segs, q' ∉ segment ℝ s.1 s.2) ∧
    (∀ (q₁ q₂ : ℝ × ℝ) (ρ : ℝ) (P_bad : Set (ℝ × ℝ)),
      q₁ ≠ q₂ →
      0 < ρ →
      P_bad.Finite →
      q₂ ∉ P_bad →
      ∃ w ∈ sgrs_openSq2 q₁ ρ,
        w ≠ q₂ ∧ ∀ p ∈ P_bad, det2D (w - q₂) (p - q₂) ≠ 0) :=
by
  constructor
  · intro segs q₀ ρ hρ
    have hClosedSeg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := by
      intro a b
      rw [← convexHull_pair a b]
      have hFinAB : ({a, b} : Set (ℝ × ℝ)).Finite := (Set.finite_singleton b).insert a
      exact (Set.Finite.isCompact_convexHull ℝ hFinAB).isClosed
    have hClosedUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ)),
        IsClosed {q : ℝ × ℝ | ∃ s ∈ L, q ∈ segment ℝ s.1 s.2} := by
      intro L
      induction L with
      | nil =>
        have hEq : {q : ℝ × ℝ | ∃ s ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ))), q ∈ segment ℝ s.1 s.2} = ∅ := by
          ext q
          simp
        rw [hEq]
        exact isClosed_empty
      | cons s ss ih =>
        have hEq : {q : ℝ × ℝ | ∃ s' ∈ s :: ss, q ∈ segment ℝ s'.1 s'.2} =
            segment ℝ s.1 s.2 ∪ {q : ℝ × ℝ | ∃ s' ∈ ss, q ∈ segment ℝ s'.1 s'.2} := by
          ext q
          simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact (hClosedSeg s.1 s.2).union ih
    refine ⟨hClosedUnion segs, ?_⟩
    let S_segs : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {s | s ∈ segs}
    have hFinS : S_segs.Finite := List.finite_toSet segs
    let Y_bad : Set ℝ := (fun s : (ℝ × ℝ) × (ℝ × ℝ) => s.1.2) '' S_segs
    have hFinY : Y_bad.Finite := hFinS.image (fun s => s.1.2)
    have hIoo2 : q₀.2 - ρ < q₀.2 + ρ := by linarith
    obtain ⟨c₂, hc₂_mem⟩ := ((Set.Ioo_infinite hIoo2).sdiff hFinY).nonempty
    rcases hc₂_mem with ⟨⟨hc₂_lo, hc₂_hi⟩, hc₂_not⟩
    let xHit : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
      fun s => (1 - (c₂ - s.1.2) / (s.2.2 - s.1.2)) * s.1.1 +
        ((c₂ - s.1.2) / (s.2.2 - s.1.2)) * s.2.1
    let X_bad : Set ℝ := xHit '' S_segs
    have hFinX : X_bad.Finite := hFinS.image xHit
    have hIoo1 : q₀.1 - ρ < q₀.1 + ρ := by linarith
    obtain ⟨c₁, hc₁_mem⟩ := ((Set.Ioo_infinite hIoo1).sdiff hFinX).nonempty
    rcases hc₁_mem with ⟨⟨hc₁_lo, hc₁_hi⟩, hc₁_not⟩
    refine ⟨(c₁, c₂), ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
    intro s hs hseg
    rw [segment_eq_image ℝ s.1 s.2] at hseg
    rcases hseg with ⟨θ, _, hθ_eq⟩
    have hx : (1 - θ) * s.1.1 + θ * s.2.1 = c₁ := by
      simpa using congrArg Prod.fst hθ_eq
    have hy : (1 - θ) * s.1.2 + θ * s.2.2 = c₂ := by
      simpa using congrArg Prod.snd hθ_eq
    have hy' : θ * (s.2.2 - s.1.2) = c₂ - s.1.2 := by linarith
    have h_dy : s.2.2 - s.1.2 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hy'
      have hs12 : s.1.2 = c₂ := by linarith
      exact hc₂_not ⟨s, hs, hs12⟩
    have hθ_val : θ = (c₂ - s.1.2) / (s.2.2 - s.1.2) := (eq_div_iff h_dy).mpr hy'
    have hxHit_eq : xHit s = c₁ := by
      dsimp [xHit]
      rw [← hθ_val]
      exact hx
    exact hc₁_not ⟨s, hs, hxHit_eq⟩
  · intro q₁ q₂ ρ P_bad hq12 hρ hFin hq2_not
    have hSqPos : ∀ u v : ℝ × ℝ, u ≠ v → 0 < (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 := by
      intro u v huv
      by_contra hnot
      have hle : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 0 := not_lt.mp hnot
      have h1_sq : (u.1 - v.1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
      have h2_sq : (u.2 - v.2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
      have h1 : u.1 = v.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1_sq)
      have h2 : u.2 = v.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2_sq)
      exact huv (Prod.ext h1 h2)
    let d : ℝ × ℝ := q₁ - q₂
    have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := hSqPos q₁ q₂ hq12
    let D_den : ℝ := |d.1| + |d.2| + 1
    have hD_pos : 0 < D_den := by
      dsimp [D_den]
      linarith [abs_nonneg d.1, abs_nonneg d.2]
    let θ_max : ℝ := ρ / D_den
    have hθ_max_pos : 0 < θ_max := div_pos hρ hD_pos
    let θBad : ℝ × ℝ → ℝ :=
      fun p => det2D d (p - q₂) / (d.1 * (p.1 - q₂.1) + d.2 * (p.2 - q₂.2))
    have hFinΘ : (θBad '' P_bad).Finite := hFin.image θBad
    have hIooΘ : -θ_max < θ_max := by linarith
    obtain ⟨θ, hθ_mem⟩ := ((Set.Ioo_infinite hIooΘ).sdiff hFinΘ).nonempty
    rcases hθ_mem with ⟨⟨hθ_lo, hθ_hi⟩, hθ_not⟩
    have hθ_abs : |θ| < θ_max := abs_lt.mpr ⟨hθ_lo, hθ_hi⟩
    have hθ_mul : |θ| * (|d.1| + |d.2| + 1) < ρ := (lt_div_iff₀ hD_pos).mp hθ_abs
    let w : ℝ × ℝ := (q₁.1 - θ * d.2, q₁.2 + θ * d.1)
    have hw_sq : w ∈ sgrs_openSq2 q₁ ρ := by
      refine ⟨?_, ?_⟩
      · change |(q₁.1 - θ * d.2) - q₁.1| < ρ
        have hsub1 : (q₁.1 - θ * d.2) - q₁.1 = -(θ * d.2) := by ring
        rw [hsub1, abs_neg, abs_mul]
        nlinarith [abs_nonneg θ, abs_nonneg d.1, abs_nonneg d.2]
      · change |(q₁.2 + θ * d.1) - q₁.2| < ρ
        have hsub2 : (q₁.2 + θ * d.1) - q₁.2 = θ * d.1 := by ring
        rw [hsub2, abs_mul]
        nlinarith [abs_nonneg θ, abs_nonneg d.1, abs_nonneg d.2]
    have hw_ne : w ≠ q₂ := by
      intro hw_eq
      have hdot : (w.1 - q₂.1) * d.1 + (w.2 - q₂.2) * d.2 = d.1 ^ 2 + d.2 ^ 2 := by
        change ((q₁.1 - θ * (q₁.2 - q₂.2)) - q₂.1) * (q₁.1 - q₂.1) +
          ((q₁.2 + θ * (q₁.1 - q₂.1)) - q₂.2) * (q₁.2 - q₂.2) =
          (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2
        ring
      rw [hw_eq] at hdot
      simp only [sub_self, zero_mul, add_zero] at hdot
      linarith
    refine ⟨w, hw_sq, hw_ne, ?_⟩
    intro p hp hdet0
    have hp_ne : p ≠ q₂ := by
      rintro rfl
      exact hq2_not hp
    have hv_pos : 0 < (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 := hSqPos p q₂ hp_ne
    let A : ℝ := d.1 * (p.1 - q₂.1) + d.2 * (p.2 - q₂.2)
    let B : ℝ := det2D d (p - q₂)
    have hdet_exp : det2D (w - q₂) (p - q₂) = B - θ * A := by
      change ((q₁.1 - θ * (q₁.2 - q₂.2)) - q₂.1) * (p.2 - q₂.2) -
        ((q₁.2 + θ * (q₁.1 - q₂.1)) - q₂.2) * (p.1 - q₂.1) =
        ((q₁.1 - q₂.1) * (p.2 - q₂.2) - (q₁.2 - q₂.2) * (p.1 - q₂.1)) -
        θ * ((q₁.1 - q₂.1) * (p.1 - q₂.1) + (q₁.2 - q₂.2) * (p.2 - q₂.2))
      ring
    have hθA : θ * A = B := by linarith
    have hBF : A ^ 2 + B ^ 2 = (d.1 ^ 2 + d.2 ^ 2) * ((p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2) := by
      change (d.1 * (p.1 - q₂.1) + d.2 * (p.2 - q₂.2)) ^ 2 +
        (d.1 * (p.2 - q₂.2) - d.2 * (p.1 - q₂.1)) ^ 2 =
        (d.1 ^ 2 + d.2 ^ 2) * ((p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2)
      ring
    have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
      rw [hBF]
      exact mul_pos hd_pos hv_pos
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hB0 : B = 0 := by
        rw [← hθA, hA0, mul_zero]
      rw [hA0, hB0] at hAB_pos
      norm_num at hAB_pos
    have hθ_eq : θ = θBad p := by
      dsimp [θBad]
      exact (eq_div_iff hA_ne).mpr hθA
    exact hθ_not ⟨p, hp, hθ_eq.symm⟩

