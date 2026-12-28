import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem hom_tet_collar_24tet_fc1_and_section : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (r₂ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      3 / 8 < r₂ →
      r₂ < 1 / 2 →
      ∃ (M_col : ZHCombMan3)
        (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
        (f_minus_col : Finset (Fin M_col.n))
        (w_r2 w_r1 : Fin 4 → Fin M_col.n),
        IsFC1CombMan3 M_col ∧
        IsPreconnected M_col.carrier ∧
        Set.InjOn ι_col M_col.carrier ∧
        ι_col '' M_col.carrier =
          zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) ∧
        IsClosed S_mid_col ∧
        IsClosed B_in_col ∧
        Disjoint S_mid_col B_in_col ∧
        M_col.bdryCarrier = S_mid_col ∪ B_in_col ∧
        ι_col '' B_in_col = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 ∧
        M_col.isBdryFace f_minus_col ∧
        zhSimplexCarrier M_col.n f_minus_col ⊆ B_in_col ∧
        ι_col '' zhSimplexCarrier M_col.n f_minus_col =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m_col : R3 →ᵃ[ℝ] (Fin M_col.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m_col u ∈ zhSimplexCarrier M_col.n f_minus_col ∧
            ι_col (A_m_col u) = zhStdTetEmbed W₁₁.n t₀ u) :=
by
  intro W₁₁ t₀ r₂ hW₁₁ ht₀ hr₂_gt hr₂_lt

  
  
  
  have hPart1 :
      IsFC1CombMan3 htcModelMan12 ∧
      IsClosed htcOuterBdryCarrier12 ∧
      IsClosed spcbInnerBdryCarrier12 ∧
      Disjoint htcOuterBdryCarrier12 spcbInnerBdryCarrier12 ∧
      htcModelMan12.bdryCarrier = htcOuterBdryCarrier12 ∪ spcbInnerBdryCarrier12 ∧
      htcModelMan12.isBdryFace (spcbInnerFace12 3) ∧
      zhSimplexCarrier 12 (spcbInnerFace12 3) ⊆ spcbInnerBdryCarrier12 ∧
      Function.Injective spcbVertV ∧
      Function.Injective spcbVertM ∧
      (∀ i j : Fin 4, spcbVertV i ≠ spcbVertM j) ∧
      (∀ pat ∈ wtShell12Pattern, htcPatTet12 pat ∈ htcModelMan12.tets) ∧
      (∀ t ∈ htcModelMan12.tets, (∃ j : Fin 4, spcbVertV j ∈ zhTetFinset t) →
        ∃ pat ∈ wtShell12Pattern, t = htcPatTet12 pat) := by
    clear W₁₁ t₀ r₂ hW₁₁ ht₀ hr₂_gt hr₂_lt
    have hBltIff : ∀ i j : Fin 12, Nat.blt i.val j.val = true ↔ i < j := by decide

    have hAnyBeq : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
        L.any (· == a) = true ↔ a ∈ L := by
      intro α _ L a
      rw [List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hxa⟩; exact (beq_iff_eq.mp hxa) ▸ hx
      · intro ha; exact ⟨a, ha, beq_self_eq_true a⟩

    have hFilterMap : ∀ {α β : Type} (L : List α) (g : α → β) (P : β → Bool),
        (L.map g).filter P = (L.filter (fun x => P (g x))).map g := by
      intro α β L g P
      induction L with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.filter_cons]
        cases P (g a) <;> simp [ih]

    have hNodupOfBool : ∀ {α : Type} [DecidableEq α] (L : List α),
        htcNoDupList L = true → L.Nodup := by
      intro α _ L
      induction L with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h
        simp only [htcNoDupList, Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hx
        have hany : xs.any (· == x) = true := (hAnyBeq xs x).mpr hx
        rw [h.1] at hany
        exact Bool.noConfusion hany

    have hNodupMapOn : ∀ {α β : Type} (L : List α) (f : α → β),
        L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup := by
      intro α β L f hnd hinj
      induction L with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
          hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
        rintro ⟨b, hb, hfb⟩
        have hba : b = a := hinj b (by simp [hb]) a (by simp) hfb
        exact hnd.1 (hba ▸ hb)

    have hOfNodupMap : ∀ {α β : Type} (L : List α) (f : α → β),
        (L.map f).Nodup → L.Nodup ∧ (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) := by
      intro α β L f hnd
      induction L with
      | nil => exact ⟨List.nodup_nil, fun _ hx => False.elim (List.not_mem_nil hx)⟩
      | cons a tl ih =>
        rw [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        obtain ⟨hnd_tl, hinj_tl⟩ := ih hnd.2
        refine ⟨List.nodup_cons.mpr ⟨fun ha => hnd.1 ⟨a, ha, rfl⟩, hnd_tl⟩, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact False.elim (hnd.1 ⟨y, hy, hxy.symm⟩)
        · exact False.elim (hnd.1 ⟨x, hx, hxy⟩)
        · exact hinj_tl x hx y hy hxy

    have hInTetIff : ∀ (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (x : Fin 12),
        spcbInTet t x = true ↔ x ∈ zhTetFinset t := by
      intro t x
      simp only [spcbInTet, zhTetFinset, Bool.or_eq_true, beq_iff_eq,
        Finset.mem_insert, Finset.mem_singleton, or_assoc]

    have hInTripleIff : ∀ (q : Fin 12 × Fin 12 × Fin 12) (x : Fin 12),
        htcInTriple12 q x = true ↔ x ∈ htcTripleFinset q := by
      intro q x
      simp only [htcInTriple12, htcTripleFinset, Bool.or_eq_true, beq_iff_eq,
        Finset.mem_insert, Finset.mem_singleton, or_assoc]

    have hTripleSubIff : ∀ (q : Fin 12 × Fin 12 × Fin 12)
        (t : Fin 12 × Fin 12 × Fin 12 × Fin 12),
        htcTripleSubTet12 q t = true ↔ htcTripleFinset q ⊆ zhTetFinset t := by
      intro q t
      simp only [htcTripleSubTet12, Bool.and_eq_true, hInTetIff, htcTripleFinset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro hsub
        exact ⟨⟨hsub (by simp), hsub (by simp)⟩, hsub (by simp)⟩

    have hOrdPairsMem : ∀ p : Fin 12 × Fin 12, p ∈ htcOrdPairs12 ↔ p.1 < p.2 := by
      intro p
      simp only [htcOrdPairs12, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, hBltIff]
      constructor
      · rintro ⟨i, j, hij, hpair⟩; cases hpair; exact hij
      · intro hp; exact ⟨p.1, p.2, hp, Prod.eta p⟩

    have hOrdPairsNodup : htcOrdPairs12.Nodup :=
      hNodupOfBool htcOrdPairs12 (rfl : htcNoDupList htcOrdPairs12 = true)

    have hPairFinsetInj : ∀ p₁ p₂ : Fin 12 × Fin 12,
        p₁.1 < p₁.2 → p₂.1 < p₂.2 → htcPairFinset p₁ = htcPairFinset p₂ → p₁ = p₂ := by
      intro p₁ p₂ h1 h2 heq
      have hm1 : p₁.1 ∈ htcPairFinset p₂ := heq ▸ (by simp [htcPairFinset])
      have hm2 : p₁.2 ∈ htcPairFinset p₂ := heq ▸ (by simp [htcPairFinset])
      have hm3 : p₂.1 ∈ htcPairFinset p₁ := heq.symm ▸ (by simp [htcPairFinset])
      have hm4 : p₂.2 ∈ htcPairFinset p₁ := heq.symm ▸ (by simp [htcPairFinset])
      simp only [htcPairFinset, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, Fin.lt_def] at h1 h2 hm1 hm2 hm3 hm4
      ext <;> omega

    have hCard2ToOrdPair : ∀ e : Finset (Fin 12),
        e.card = 2 → ∃ p ∈ htcOrdPairs12, e = htcPairFinset p := by
      intro e he
      rw [Finset.card_eq_two] at he
      rcases he with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), (hOrdPairsMem (x, y)).mpr hlt, rfl⟩
      · exact ⟨(y, x), (hOrdPairsMem (y, x)).mpr hgt, Finset.pair_comm x y⟩

    have hPerm3 : ∀ x y z a b c : Fin 12,
        a ∈ ({x, y, z} : Finset (Fin 12)) →
        b ∈ ({x, y, z} : Finset (Fin 12)) →
        c ∈ ({x, y, z} : Finset (Fin 12)) →
        x ∈ ({a, b, c} : Finset (Fin 12)) →
        y ∈ ({a, b, c} : Finset (Fin 12)) →
        z ∈ ({a, b, c} : Finset (Fin 12)) →
        ({x, y, z} : Finset (Fin 12)) = htcTripleFinset (a, b, c) := by
      intro x y z a b c ha hb hc hx hy hz
      ext w
      simp only [htcTripleFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hx hy hz ⊢
      constructor <;> (rintro (rfl | rfl | rfl) <;> assumption)

    have hCard3ToOrdTriple : ∀ f : Finset (Fin 12),
        f.card = 3 → ∃ a b c : Fin 12, a < b ∧ b < c ∧ f = htcTripleFinset (a, b, c) := by
      intro f hf
      rw [Finset.card_eq_three] at hf
      rcases hf with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;>
      rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      rcases lt_or_gt_of_ne hyz with hyz' | hzy'
      · exact ⟨x, y, z, hxy', hyz', rfl⟩
      · exact ⟨x, z, y, hxz', hzy', hPerm3 x y z x z y (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact absurd (lt_trans hzx' hxy') (lt_asymm hyz')
      · exact ⟨z, x, y, hzx', hxy', hPerm3 x y z z x y (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨y, x, z, hyx', hxz', hPerm3 x y z y x z (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact absurd (lt_trans hyx' hxz') (lt_asymm hzy')
      · exact ⟨y, z, x, hyz', hzx', hPerm3 x y z y z x (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨z, y, x, hzy', hyx', hPerm3 x y z z y x (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩

    have hForceBoolEq : ∀ {α : Type} (b : Bool) (k : Bool → α),
        htcForceBool b k = k b := by
      intro α b k; cases b <;> rfl

    have hForceMaskEq : ∀ {α : Type} (S : Fin 12 → Bool) (k : (Fin 12 → Bool) → α),
        htcForceMask12 S k = k S := by
      intro α S k
      simp only [htcForceMask12, hForceBoolEq]
      congr 1
      funext i
      fin_cases i <;> rfl

    have hIterMaskEq : ∀ (masks : List (Fin 12 → Bool)) (n : ℕ)
        (S : Fin 12 → Bool) (k : (Fin 12 → Bool) → Bool),
        htcIterMask12 masks n S k = k ((htcStepMask12 masks)^[n] S) := by
      intro masks n
      induction n with
      | zero => intro S k; rfl
      | succ n ih =>
        intro S k
        rw [htcIterMask12, hForceMaskEq, ih]
        rfl

    have hStepSound : ∀ {R : Fin 12 → Fin 12 → Prop} (masks : List (Fin 12 → Bool)),
        (∀ m ∈ masks, ∀ x y : Fin 12, m x = true → m y = true → R x y) →
        ∀ (u : Fin 12) (n : ℕ) (S : Fin 12 → Bool),
          (∀ z : Fin 12, S z = true → Relation.ReflTransGen R u z) →
          ∀ z : Fin 12, ((htcStepMask12 masks)^[n] S) z = true → Relation.ReflTransGen R u z := by
      intro R masks hmask u n
      induction n with
      | zero => intro S hS z hz; exact hS z hz
      | succ n ih =>
        intro S hS z hz
        apply ih (htcStepMask12 masks S) _ z hz
        intro y hy
        simp only [htcStepMask12, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          List.mem_finRange, true_and] at hy
        rcases hy with hSy | ⟨m, hm, hmy, x, hSx, hmx⟩
        · exact hS y hSy
        · exact Relation.ReflTransGen.tail (hS x hSx) (hmask m hm x y hmx hmy)

    have hConnMaskToGraphConn : ∀ (verts : Finset (Fin 12)) (cells : List (Finset (Fin 12)))
        (vMask : Fin 12 → Bool) (masks : List (Fin 12 → Bool)),
        (∀ x : Fin 12, x ∈ verts ↔ vMask x = true) →
        (∀ m ∈ masks, ∃ c ∈ cells, ∀ x : Fin 12, m x = true → x ∈ c) →
        htcConnMask12 vMask masks = true →
        IsSimpleGraphConn verts cells := by
      intro verts cells vMask masks hv hmc hconn
      simp only [htcConnMask12, Bool.and_eq_true] at hconn
      obtain ⟨w₀, _, hw₀⟩ := List.any_eq_true.mp hconn.1
      refine ⟨⟨w₀, (hv w₀).mpr hw₀⟩, ?_⟩
      intro u hu v hv_in
      have hu_b : vMask u = true := (hv u).mp hu
      have hv_b : vMask v = true := (hv v).mp hv_in
      have hu_step := List.all_eq_true.mp hconn.2 u (List.mem_finRange u)
      rw [hu_b, Bool.not_true, Bool.false_or, hIterMaskEq] at hu_step
      have hv_step := List.all_eq_true.mp hu_step v (List.mem_finRange v)
      rw [hv_b, Bool.not_true, Bool.false_or] at hv_step
      exact hStepSound masks
        (fun m hm x y hmx hmy =>
          let ⟨c, hc, hsub⟩ := hmc m hm
          ⟨c, hc, hsub x hmx, hsub y hmy⟩)
        u 12 (fun z => z == u)
        (fun z hz => (beq_iff_eq.mp hz) ▸ Relation.ReflTransGen.refl)
        v hv_step

    have hCardMask12 : ∀ (s : Finset (Fin 12)) (P : Fin 12 → Bool),
        (∀ x : Fin 12, x ∈ s ↔ P x = true) →
        s.card = ((List.finRange 12).filter P).length := by
      intro s P hs
      have hnd : ((List.finRange 12).filter P).Nodup := (List.nodup_finRange 12).filter P
      have htf : ((List.finRange 12).filter P).toFinset = s := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, hs]
      rw [← htf, List.toFinset_card_of_nodup hnd]

    have hTetsNonempty : htcModelMan12.tets ≠ [] := by decide

    have hMapNodup : (htcModelMan12.tets.map zhTetFinset).Nodup := by
      have hrec : ∀ L : List (Fin 12 × Fin 12 × Fin 12 × Fin 12),
          htcNoSameTetPair L = true → (L.map zhTetFinset).Nodup := by
        intro L
        induction L with
        | nil => intro _; exact List.nodup_nil
        | cons t ts ih =>
          intro h
          simp only [htcNoSameTetPair, Bool.and_eq_true] at h
          rw [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ih h.2⟩
          rintro ⟨τ, hτ, heq⟩
          have hnot := List.all_eq_true.mp h.1 τ hτ
          have hsame : spcbSameTetSet12 t τ = true := by
            simp only [spcbSameTetSet12, Bool.and_eq_true, hInTetIff]
            exact ⟨⟨⟨⟨⟨⟨⟨heq ▸ by simp [zhTetFinset], heq ▸ by simp [zhTetFinset]⟩,
              heq ▸ by simp [zhTetFinset]⟩, heq ▸ by simp [zhTetFinset]⟩,
              heq.symm ▸ by simp [zhTetFinset]⟩, heq.symm ▸ by simp [zhTetFinset]⟩,
              heq.symm ▸ by simp [zhTetFinset]⟩, heq.symm ▸ by simp [zhTetFinset]⟩
          rw [hsame] at hnot
          exact Bool.noConfusion hnot
      exact hrec spcbModelShell24 (rfl : htcNoSameTetPair spcbModelShell24 = true)

    obtain ⟨hTetsNodup, hTetSetInj⟩ := hOfNodupMap htcModelMan12.tets zhTetFinset hMapNodup

    have hTetCard4 : ∀ t ∈ htcModelMan12.tets, (zhTetFinset t).card = 4 := by
      have hb_dist : spcbModelShell24.all spcbAllDistinct4 = true := rfl
      intro t ht
      have hd := List.all_eq_true.mp hb_dist t ht
      clear hb_dist
      simp only [spcbAllDistinct4, Bool.and_eq_true, bne_iff_ne] at hd
      rcases hd with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
      simp [zhTetFinset, h01, h02, h03, h12, h13, h23]

    have hVertCov : ∀ v : Fin 12, ∃ t ∈ htcModelMan12.tets, v ∈ zhTetFinset t := by
      have hb_cov : ((List.finRange 12).all (fun v =>
          spcbModelShell24.any (fun t => spcbInTet t v))) = true := rfl
      intro v
      have hv := List.all_eq_true.mp hb_cov v (List.mem_finRange v)
      obtain ⟨t, ht, hin⟩ := List.any_eq_true.mp hv
      exact ⟨t, ht, (hInTetIff t v).mp hin⟩

    have hFacesBoth :
        (∀ a b c : Fin 12, a < b → b < c → htcCheckTripleCount12 (a, b, c) = true) ∧
        (∀ q ∈ htcBdryTriples12, q.1 < q.2.1 ∧ q.2.1 < q.2.2) := by
      have hb_faces : htcCheckFacesBool = true := rfl
      simp only [htcCheckFacesBool, Bool.and_eq_true] at hb_faces
      refine ⟨?_, ?_⟩
      · intro a b c hab hbc
        have h1 := List.all_eq_true.mp hb_faces.1 a (List.mem_finRange a)
        have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
        rw [(hBltIff a b).mpr hab, Bool.not_true, Bool.false_or] at h2
        have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
        rw [(hBltIff b c).mpr hbc, Bool.not_true, Bool.false_or] at h3
        exact h3
      · intro q hq
        have h := List.all_eq_true.mp hb_faces.2 q hq
        simp only [Bool.and_eq_true, hBltIff] at h
        exact h
    obtain ⟨hOrdTripleCheck, hBdryTripleSorted⟩ := hFacesBoth

    have hFilterTripleEq : ∀ q : Fin 12 × Fin 12 × Fin 12,
        htcModelMan12.tets.filter (fun t => decide (htcTripleFinset q ⊆ zhTetFinset t)) =
        spcbModelShell24.filter (fun t => htcTripleSubTet12 q t) := by
      intro q
      apply List.filter_congr
      intro t _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hTripleSubIff]

    have hTripleCountProps : ∀ q : Fin 12 × Fin 12 × Fin 12, q.1 < q.2.1 → q.2.1 < q.2.2 →
        let cnt := (htcModelMan12.tets.filter (fun t => decide (htcTripleFinset q ⊆ zhTetFinset t))).length
        (cnt = 0 ∨ cnt = 1 ∨ cnt = 2) ∧ (cnt = 1 ↔ q ∈ htcBdryTriples12) := by
      intro q h1 h2
      have hchk := hOrdTripleCheck q.1 q.2.1 q.2.2 h1 h2
      unfold htcCheckTripleCount12 at hchk
      dsimp only
      rw [hFilterTripleEq q]
      generalize (spcbModelShell24.filter (fun t => htcTripleSubTet12 q t)).length = n at hchk ⊢
      cases n with
      | zero =>
        change (!htcBdryTriples12.any (· == q)) = true at hchk
        rw [Bool.not_eq_true'] at hchk
        refine ⟨Or.inl rfl, ⟨fun h => by omega, fun hq => ?_⟩⟩
        have ha := (hAnyBeq htcBdryTriples12 q).mpr hq
        rw [hchk] at ha; exact Bool.noConfusion ha
      | succ n =>
        cases n with
        | zero =>
          change (htcBdryTriples12.any (· == q)) = true at hchk
          exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => (hAnyBeq htcBdryTriples12 q).mp hchk, fun _ => rfl⟩⟩
        | succ n =>
          cases n with
          | zero =>
            change (!htcBdryTriples12.any (· == q)) = true at hchk
            rw [Bool.not_eq_true'] at hchk
            refine ⟨Or.inr (Or.inr rfl), ⟨fun h => by omega, fun hq => ?_⟩⟩
            have ha := (hAnyBeq htcBdryTriples12 q).mpr hq
            rw [hchk] at ha; exact Bool.noConfusion ha
          | succ n =>
            exact False.elim (Bool.noConfusion hchk)

    have hFaceDeg12 : ∀ f : Finset (Fin 12), f.card = 3 →
        (∃ t ∈ htcModelMan12.tets, f ⊆ zhTetFinset t) →
        (htcModelMan12.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (htcModelMan12.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
      intro f hf ⟨t, ht, hsub⟩
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := hCard3ToOrdTriple f hf
      obtain ⟨h012, _⟩ := hTripleCountProps (a, b, c) hab hbc
      have hpos : 0 < (htcModelMan12.tets.filter
          (fun τ => decide (htcTripleFinset (a, b, c) ⊆ zhTetFinset τ))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩)
      rcases h012 with h0 | h1 | h2
      · omega
      · exact Or.inl h1
      · exact Or.inr h2

    have hIsBdryFaceIff : ∀ f : Finset (Fin 12),
        htcModelMan12.isBdryFace f ↔ ∃ q ∈ htcBdryTriples12, f = htcTripleFinset q := by
      intro f
      unfold ZHCombMan3.isBdryFace
      constructor
      · rintro ⟨hf3, hlen1⟩
        obtain ⟨a, b, c, hab, hbc, rfl⟩ := hCard3ToOrdTriple f hf3
        obtain ⟨_, hiff⟩ := hTripleCountProps (a, b, c) hab hbc
        exact ⟨(a, b, c), hiff.mp hlen1, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨h1, h2⟩ := hBdryTripleSorted q hq
        have hcard : (htcTripleFinset q).card = 3 := by
          simp [htcTripleFinset, ne_of_lt h1, ne_of_lt h2, ne_of_lt (lt_trans h1 h2)]
        exact ⟨hcard, (hTripleCountProps q h1 h2).2.mpr hq⟩

    have hVertBdryIff : ∀ v : Fin 12,
        (∃ f : Finset (Fin 12), htcModelMan12.isBdryFace f ∧ v ∈ f) ↔
        htcBdryTriples12.any (fun q => htcInTriple12 q v) = true := by
      intro v
      rw [List.any_eq_true]
      constructor
      · rintro ⟨f, hbf, hvf⟩
        obtain ⟨q, hq, rfl⟩ := (hIsBdryFaceIff f).mp hbf
        exact ⟨q, hq, (hInTripleIff q v).mpr hvf⟩
      · rintro ⟨q, hq, hvq⟩
        exact ⟨htcTripleFinset q, (hIsBdryFaceIff _).mpr ⟨q, hq, rfl⟩, (hInTripleIff q v).mp hvq⟩

    have hEvenCycleEq : ∀ x y z a b c : Fin 12,
        htcEvenCycle3Fin12 x y z a b c = zhEvenCycle3 x y z a b c := by
      intro x y z a b c
      rw [Bool.eq_iff_iff]
      simp only [htcEvenCycle3Fin12, zhEvenCycle3, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, and_assoc, or_assoc]

    have hHasOriEq : ∀ (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (a b c : Fin 12),
        htcHasOriFaceFin12 t a b c = zhTetHasOrientedFace t a b c := by
      intro t a b c
      simp only [htcHasOriFaceFin12, zhTetHasOrientedFace, hEvenCycleEq]

    have hOriCancel : ∀ t₁ ∈ htcModelMan12.tets, ∀ t₂ ∈ htcModelMan12.tets, t₁ ≠ t₂ →
        ∀ a b c : Fin 12,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
      have hb_ori : htcCheckOriCancelBool = true := rfl
      intro t₁ ht₁ t₂ ht₂ hne a b c ⟨ho1, ho2⟩
      have hc1 := List.all_eq_true.mp hb_ori t₁ ht₁
      clear hb_ori
      have hc2 := List.all_eq_true.mp hc1 t₂ ht₂
      clear hc1
      have hbeq : (t₁ == t₂) = false := beq_false_of_ne hne
      rw [hbeq, Bool.false_or] at hc2
      have hmem : (a, b, c) ∈ htcTetOriTriples t₁ := by
        clear hc2
        simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at ho1
        simp only [htcTetOriTriples, List.mem_cons, List.not_mem_nil, or_false]
        rcases ho1 with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
      have hc3 := List.all_eq_true.mp hc2 (a, b, c) hmem
      rw [hHasOriEq, ho2] at hc3
      exact Bool.noConfusion hc3

    have hVertLinks : ∀ v : Fin 12,
        let lkTris := (htcModelMan12.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        ((∀ f : Finset (Fin 12), htcModelMan12.isBdryFace f → v ∉ f) →
          IsClosedCombSurf2 12 lkTris ∧
          IsSimpleGraphConn (surf2Verts 12 lkTris) lkTris ∧
          ((surf2Verts 12 lkTris).card : ℤ) - ((surf2Edges 12 lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin 12), htcModelMan12.isBdryFace f ∧ v ∈ f) →
          IsCombDisk2 12 lkTris ∧
          (∀ e : Finset (Fin 12),
            e ∈ surf2BdryEdges 12 lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ htcModelMan12.isBdryFace (insert v e))) ∧
          htcModelMan12.closedStar v ∩ htcModelMan12.bdryCarrier =
            {w : Fin 12 → ℝ | ∃ f : Finset (Fin 12),
              htcModelMan12.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier 12 f}) := by
      intro v lkTris
      set tets_v := htcLkTets12 v
      have hTetsVEq : htcModelMan12.tets.filter (fun t => decide (v ∈ zhTetFinset t)) = tets_v := by
        apply List.filter_congr
        intro t _
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hInTetIff]
      have hLkTrisEq : lkTris = tets_v.map (fun t => zhTetFinset t \ {v}) := by
        dsimp only [lkTris]; rw [hTetsVEq]
      have hInLkTriIff : ∀ (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (x : Fin 12),
          htcInLkTri12 v t x = true ↔ x ∈ zhTetFinset t \ {v} := by
        intro t x
        simp only [htcInLkTri12, Bool.and_eq_true, hInTetIff, bne_iff_ne,
          Finset.mem_sdiff, Finset.mem_singleton]
      have hLkTrisNodup : lkTris.Nodup := by
        rw [hLkTrisEq]
        apply hNodupMapOn tets_v _ (hTetsNodup.filter _)
        intro t₁ ht₁ t₂ ht₂ hsdiff
        have hv1 : v ∈ zhTetFinset t₁ := (hInTetIff t₁ v).mp (List.mem_filter.mp ht₁).2
        have hv2 : v ∈ zhTetFinset t₂ := (hInTetIff t₂ v).mp (List.mem_filter.mp ht₂).2
        have hset : zhTetFinset t₁ = zhTetFinset t₂ := by
          ext x
          by_cases hxv : x = v
          · subst hxv; exact ⟨fun _ => hv2, fun _ => hv1⟩
          · have h1 : x ∈ zhTetFinset t₁ ↔ x ∈ zhTetFinset t₁ \ {v} := by simp [hxv]
            have h2 : x ∈ zhTetFinset t₂ ↔ x ∈ zhTetFinset t₂ \ {v} := by simp [hxv]
            rw [h1, hsdiff, ← h2]
        exact hTetSetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 hset
      have hLkTriCard3 : ∀ f ∈ lkTris, f.card = 3 := by
        intro f hf
        rw [hLkTrisEq, List.mem_map] at hf
        rcases hf with ⟨t, ht, rfl⟩
        have ht_mem : t ∈ htcModelMan12.tets := (List.mem_filter.mp ht).1
        have hv_in : v ∈ zhTetFinset t := (hInTetIff t v).mp (List.mem_filter.mp ht).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_in, hTetCard4 t ht_mem]
      have hSurfVertsIff : ∀ x : Fin 12,
          x ∈ surf2Verts 12 lkTris ↔ htcLkVertMask12 v x = true := by
        intro x
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
          hLkTrisEq, List.mem_map, htcLkVertMask12, List.any_eq_true, hInLkTriIff]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, hx⟩
        · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨t, ht, rfl⟩, hx⟩
      have hSurfVertsCard : (surf2Verts 12 lkTris).card =
          ((List.finRange 12).filter (htcLkVertMask12 v)).length :=
        hCardMask12 (surf2Verts 12 lkTris) (htcLkVertMask12 v) hSurfVertsIff
      have hPairSubTriIff : ∀ (p : Fin 12 × Fin 12) (t : Fin 12 × Fin 12 × Fin 12 × Fin 12),
          decide (htcPairFinset p ⊆ zhTetFinset t \ {v}) =
            (htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2) := by
        intro p t
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, hInLkTriIff, hInLkTriIff]
        simp only [htcPairFinset]
        exact ⟨fun h => ⟨h (by simp), h (by simp)⟩,
          fun ⟨h1, h2⟩ x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption⟩
      have hEdgeFilterLen : ∀ p : Fin 12 × Fin 12,
          (lkTris.filter (fun f => decide (htcPairFinset p ⊆ f))).length =
          (tets_v.filter (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)).length := by
        intro p
        rw [hLkTrisEq, hFilterMap, List.length_map]
        congr 1
        apply List.filter_congr
        intro t _; exact hPairSubTriIff p t
      have hSurfEdgesToFinset : ((htcLkEdgePairs12 v).map htcPairFinset).toFinset =
          surf2Edges 12 lkTris := by
        ext e
        simp only [List.mem_toFinset, List.mem_map, htcLkEdgePairs12, List.mem_filter,
          List.any_eq_true, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, ⟨hp_ord, t, ht, hp12⟩, rfl⟩
          have hlt : p.1 < p.2 := (hOrdPairsMem p).mp hp_ord
          have hsub : htcPairFinset p ⊆ zhTetFinset t \ {v} :=
            of_decide_eq_true ((hPairSubTriIff p t).trans hp12)
          refine ⟨Finset.card_pair (ne_of_lt hlt), zhTetFinset t \ {v}, ?_, hsub⟩
          rw [hLkTrisEq]; exact List.mem_map_of_mem ht
        · rintro ⟨he2, f, hf, hsub⟩
          obtain ⟨p, hp_ord, rfl⟩ := hCard2ToOrdPair e he2
          rw [hLkTrisEq, List.mem_map] at hf
          rcases hf with ⟨t, ht, rfl⟩
          have hp12 : (htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2) = true :=
            (hPairSubTriIff p t).symm.trans (decide_eq_true hsub)
          exact ⟨p, ⟨hp_ord, t, ht, hp12⟩, rfl⟩
      have hSurfEdgesCard : (surf2Edges 12 lkTris).card = (htcLkEdgePairs12 v).length := by
        have hnd_map : ((htcLkEdgePairs12 v).map htcPairFinset).Nodup := by
          apply hNodupMapOn _ _ (hOrdPairsNodup.filter _)
          intro p₁ hp₁ p₂ hp₂ heq
          exact hPairFinsetInj p₁ p₂
            ((hOrdPairsMem p₁).mp (List.mem_filter.mp hp₁).1)
            ((hOrdPairsMem p₂).mp (List.mem_filter.mp hp₂).1) heq
        rw [← hSurfEdgesToFinset, List.toFinset_card_of_nodup hnd_map, List.length_map]
      have hTriMasksCorr : ∀ m ∈ tets_v.map (htcInLkTri12 v),
          ∃ c ∈ lkTris, ∀ x : Fin 12, m x = true → x ∈ c := by
        intro m hm
        rw [List.mem_map] at hm
        rcases hm with ⟨t, ht, rfl⟩
        rw [hLkTrisEq]
        exact ⟨zhTetFinset t \ {v}, List.mem_map_of_mem ht, fun x hx => (hInLkTriIff t x).mp hx⟩

      have hOneLinkProps : ∀ w : Fin 12,
          let lkEdges := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          let tets_vw := tets_v.filter (fun t => htcInLkTri12 v t w)
          let eMasks := tets_vw.map (fun t x => htcInLkTri12 v t x && (x != w))
          let lkVMask : Fin 12 → Bool := fun u => tets_vw.any (fun t => htcInLkTri12 v t u && (u != w))
          lkEdges = tets_vw.map (fun t => (zhTetFinset t \ {v}) \ {w}) ∧
          (∀ u : Fin 12, u ∈ lkVerts ↔ lkVMask u = true) ∧
          (∀ u : Fin 12, (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length) ∧
          (∀ m ∈ eMasks, ∃ c ∈ lkEdges, ∀ x : Fin 12, m x = true → x ∈ c) := by
        intro w lkEdges lkVerts tets_vw eMasks lkVMask
        have hFiltW : lkTris.filter (fun f => decide (w ∈ f)) =
            tets_vw.map (fun t => zhTetFinset t \ {v}) := by
          rw [hLkTrisEq, hFilterMap]
          congr 1
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hInLkTriIff]
        have hLkEdgesEq : lkEdges = tets_vw.map (fun t => (zhTetFinset t \ {v}) \ {w}) := by
          dsimp only [lkEdges]; rw [hFiltW, List.map_map]; rfl
        have hIn1LkIff : ∀ (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (u : Fin 12),
            (htcInLkTri12 v t u && (u != w)) = true ↔ u ∈ (zhTetFinset t \ {v}) \ {w} := by
          intro t u
          simp only [Bool.and_eq_true, hInLkTriIff, bne_iff_ne,
            Finset.mem_sdiff, Finset.mem_singleton]
        have hVertsIff : ∀ u : Fin 12, u ∈ lkVerts ↔ lkVMask u = true := by
          intro u
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and,
            hLkEdgesEq, List.mem_map, lkVMask, List.any_eq_true, hIn1LkIff]
          constructor
          · rintro ⟨_, ⟨t, ht, rfl⟩, hu⟩; exact ⟨t, ht, hu⟩
          · rintro ⟨t, ht, hu⟩; exact ⟨_, ⟨t, ht, rfl⟩, hu⟩
        have hDegEq : ∀ u : Fin 12, (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tets_vw.filter (fun t => htcInLkTri12 v t u && (u != w))).length := by
          intro u
          rw [hLkEdgesEq, hFilterMap, List.length_map]
          congr 1
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hIn1LkIff]
        have hCorr : ∀ m ∈ eMasks, ∃ c ∈ lkEdges, ∀ x : Fin 12, m x = true → x ∈ c := by
          intro m hm
          dsimp only [eMasks] at hm
          rw [List.mem_map] at hm
          rcases hm with ⟨t, ht, rfl⟩
          rw [hLkEdgesEq]
          exact ⟨(zhTetFinset t \ {v}) \ {w}, List.mem_map_of_mem ht,
            fun x hx => (hIn1LkIff t x).mp hx⟩
        exact ⟨hLkEdgesEq, hVertsIff, hDegEq, hCorr⟩

      have hIntEulerArith : ∀ a b c : ℕ, a + c = b + 2 → (a : ℤ) - (b : ℤ) + (c : ℤ) = 2 := by
        intro a b c h; omega
      have hDiskEulerArith : ∀ a b c : ℕ, a + c = b + 1 → (a : ℤ) - (b : ℤ) + (c : ℤ) = 1 := by
        intro a b c h; omega
      have hv_link := List.all_eq_true.mp
        (rfl : ((List.finRange 12).all (fun u =>
          if htcBdryTriples12.any (fun q => htcInTriple12 q u) then
            htcCheckBdryLinkBool u
          else
            htcCheckIntLinkBool u)) = true) v (List.mem_finRange v)
      constructor
      · 
        intro hNoBdry
        have hv_not_bdry : ¬ (htcBdryTriples12.any (fun q => htcInTriple12 q v) = true) := by
          intro htrue
          obtain ⟨f, hbf, hvf⟩ := (hVertBdryIff v).mpr htrue
          exact hNoBdry f hbf hvf
        rw [if_neg hv_not_bdry] at hv_link
        unfold htcCheckIntLinkBool at hv_link
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at hv_link
        rcases hv_link with ⟨⟨⟨⟨htets_ne, hedges_deg2⟩, h1links⟩, hconn_surf⟩, heuler_nat⟩
        have hSurfConn : IsSimpleGraphConn (surf2Verts 12 lkTris) lkTris :=
          hConnMaskToGraphConn _ _ _ _ hSurfVertsIff hTriMasksCorr hconn_surf
        have hLkTrisNe : lkTris ≠ [] := by
          rw [hLkTrisEq]; intro hnil; exact htets_ne (List.map_eq_nil_iff.mp hnil)
        have hEulerInt : ((surf2Verts 12 lkTris).card : ℤ) - ((surf2Edges 12 lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2 := by
          rw [hSurfVertsCard, hSurfEdgesCard, hLkTrisEq, List.length_map]
          exact hIntEulerArith _ _ _ heuler_nat
        refine ⟨⟨hLkTrisNe, hLkTrisNodup, hLkTriCard3, ?_, ?_⟩, hSurfConn, hEulerInt⟩
        · intro e he
          rw [← hSurfEdgesToFinset, List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨p, hp, rfl⟩
          rw [hEdgeFilterLen p]
          exact beq_iff_eq.mp (List.all_eq_true.mp hedges_deg2 p hp)
        · intro w hw
          have hw_b : htcLkVertMask12 v w = true := (hSurfVertsIff w).mp hw
          have hw_chk := List.all_eq_true.mp h1links w (List.mem_finRange w)
          rw [hw_b, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hw_chk
          obtain ⟨_, h1VertsIff, h1DegEq, h1Corr⟩ := hOneLinkProps w
          refine ⟨hConnMaskToGraphConn _ _ _ _ h1VertsIff h1Corr hw_chk.1, ?_⟩
          intro u hu
          have hu_b := (h1VertsIff u).mp hu
          dsimp only [tets_v] at hu_b
          have hu_chk := List.all_eq_true.mp hw_chk.2 u (List.mem_finRange u)
          rw [hu_b, Bool.not_true, Bool.false_or] at hu_chk
          rw [h1DegEq u]
          exact beq_iff_eq.mp hu_chk

      · 
        intro hHasBdry
        have hv_is_bdry : htcBdryTriples12.any (fun q => htcInTriple12 q v) = true :=
          (hVertBdryIff v).mp hHasBdry
        rw [if_pos hv_is_bdry] at hv_link
        unfold htcCheckBdryLinkBool at hv_link
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv_link
        rcases hv_link with ⟨⟨⟨⟨⟨⟨⟨⟨htets_ne, hbedges_ne⟩, hedges_deg12⟩, h1links⟩,
          hconn_surf⟩, hconn_bdry⟩, heuler_nat⟩, hbedge_char⟩, hcollar_full⟩
        have hLkTrisNe : lkTris ≠ [] := by
          rw [hLkTrisEq]; intro hnil; exact htets_ne (List.map_eq_nil_iff.mp hnil)
        have hBdryEdgesIffPair : ∀ p ∈ htcOrdPairs12,
            htcPairFinset p ∈ surf2BdryEdges 12 lkTris ↔ p ∈ htcLkBdryPairs12 v := by
          intro p hp_ord
          simp only [surf2BdryEdges, Finset.mem_filter, ← hSurfEdgesToFinset, List.mem_toFinset,
            List.mem_map, hEdgeFilterLen, htcLkBdryPairs12, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨⟨p', hp'_in, heq⟩, hlen1⟩
            have hp'_ord := (List.mem_filter.mp hp'_in).1
            have hpp' := hPairFinsetInj p' p ((hOrdPairsMem p').mp hp'_ord)
              ((hOrdPairsMem p).mp hp_ord) heq
            subst hpp'
            exact ⟨hp'_ord, hlen1⟩
          · rintro ⟨_, hlen1⟩
            have ht_ex : (tets_v.any (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)) = true := by
              have hpos : 0 < (tets_v.filter
                  (fun t => htcInLkTri12 v t p.1 && htcInLkTri12 v t p.2)).length := by
                rw [hlen1]; exact Nat.zero_lt_one
              obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hpos
              exact List.any_eq_true.mpr ⟨t, (List.mem_filter.mp ht).1, (List.mem_filter.mp ht).2⟩
            exact ⟨⟨p, List.mem_filter.mpr ⟨hp_ord, ht_ex⟩, rfl⟩, hlen1⟩
        have hBdryEdgesMem : ∀ e : Finset (Fin 12),
            e ∈ surf2BdryEdges 12 lkTris ↔ ∃ p ∈ htcLkBdryPairs12 v, e = htcPairFinset p := by
          intro e
          constructor
          · intro he
            have he_ed : e ∈ surf2Edges 12 lkTris := (Finset.mem_filter.mp he).1
            have he2 : e.card = 2 := (Finset.mem_filter.mp he_ed).2.1
            obtain ⟨p, hp_ord, rfl⟩ := hCard2ToOrdPair e he2
            exact ⟨p, (hBdryEdgesIffPair p hp_ord).mp he, rfl⟩
          · rintro ⟨p, hp_b, rfl⟩
            exact (hBdryEdgesIffPair p (List.mem_filter.mp hp_b).1).mpr hp_b
        have hBdryVertIff : ∀ x : Fin 12,
            (∃ e ∈ surf2BdryEdges 12 lkTris, x ∈ e) ↔
            ((htcLkBdryPairs12 v).any (fun p => (x == p.1) || (x == p.2))) = true := by
          intro x
          simp only [hBdryEdgesMem, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
            simp only [htcPairFinset, Finset.mem_insert, Finset.mem_singleton] at hx
            exact ⟨p, hp, hx⟩
          · rintro ⟨p, hp, hx⟩
            exact ⟨htcPairFinset p, ⟨p, hp, rfl⟩, by simp [htcPairFinset, hx]⟩
        have hBdryEdgesNonempty : (surf2BdryEdges 12 lkTris).Nonempty := by
          cases hb_list : htcLkBdryPairs12 v with
          | nil => exact False.elim (hbedges_ne hb_list)
          | cons p ps =>
            exact ⟨htcPairFinset p, (hBdryEdgesMem _).mpr ⟨p, by simp [hb_list], rfl⟩⟩
        have hSurfConn : IsSimpleGraphConn (surf2Verts 12 lkTris) lkTris :=
          hConnMaskToGraphConn _ _ _ _ hSurfVertsIff hTriMasksCorr hconn_surf
        have hBdryCycConn : ∀ u : Fin 12, (∃ e ∈ surf2BdryEdges 12 lkTris, u ∈ e) →
            ∀ y : Fin 12, (∃ e ∈ surf2BdryEdges 12 lkTris, y ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges 12 lkTris, a ∈ e ∧ b ∈ e) u y := by
          let bVerts : Finset (Fin 12) := Finset.univ.filter (fun x => ∃ e ∈ surf2BdryEdges 12 lkTris, x ∈ e)
          let bCells : List (Finset (Fin 12)) := (htcLkBdryPairs12 v).map htcPairFinset
          have hbConn : IsSimpleGraphConn bVerts bCells := by
            apply hConnMaskToGraphConn bVerts bCells
              (fun x => (htcLkBdryPairs12 v).any (fun p => (x == p.1) || (x == p.2)))
              ((htcLkBdryPairs12 v).map (fun p x => (x == p.1) || (x == p.2)))
            · intro x; simp only [bVerts, Finset.mem_filter, Finset.mem_univ, true_and, hBdryVertIff]
            · intro m hm
              rw [List.mem_map] at hm
              rcases hm with ⟨p, hp, rfl⟩
              refine ⟨htcPairFinset p, List.mem_map_of_mem hp, ?_⟩
              intro x hx
              simp only [Bool.or_eq_true, beq_iff_eq] at hx
              simp [htcPairFinset, hx]
            · exact hconn_bdry
          intro u hu y hy
          have hrel := hbConn.2 u (by simp [bVerts, hu]) y (by simp [bVerts, hy])
          clear hbConn hu hy
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨c, hc, ha, hb⟩
            rw [List.mem_map] at hc
            rcases hc with ⟨p, hp, rfl⟩
            exact Relation.ReflTransGen.tail ih
              ⟨htcPairFinset p, (hBdryEdgesMem _).mpr ⟨p, hp, rfl⟩, ha, hb⟩
        have hEulerDisk : ((surf2Verts 12 lkTris).card : ℤ) - ((surf2Edges 12 lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 1 := by
          rw [hSurfVertsCard, hSurfEdgesCard, hLkTrisEq, List.length_map]
          exact hDiskEulerArith _ _ _ (beq_iff_eq.mp heuler_nat)

        refine ⟨?_, ?_, ?_⟩
        · refine ⟨hLkTrisNe, hLkTrisNodup, hLkTriCard3, ?_, ?_,
            hSurfConn, hBdryEdgesNonempty, hBdryCycConn, hEulerDisk⟩
          · intro e he
            rw [← hSurfEdgesToFinset, List.mem_toFinset, List.mem_map] at he
            rcases he with ⟨p, hp, rfl⟩
            rw [hEdgeFilterLen p]
            have h12 := List.all_eq_true.mp hedges_deg12 p hp
            simp only [Bool.or_eq_true, beq_iff_eq] at h12
            exact h12
          · intro w hw
            have hw_b : htcLkVertMask12 v w = true := (hSurfVertsIff w).mp hw
            have hw_chk := List.all_eq_true.mp h1links w (List.mem_finRange w)
            rw [hw_b, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hw_chk
            obtain ⟨_, h1VertsIff, h1DegEq, h1Corr⟩ := hOneLinkProps w
            refine ⟨hConnMaskToGraphConn _ _ _ _ h1VertsIff h1Corr hw_chk.1, ?_, ?_⟩
            · intro hw_bdry
              have hbw_true : ((htcLkBdryPairs12 v).any (fun p => (w == p.1) || (w == p.2))) = true :=
                (hBdryVertIff w).mp hw_bdry
              have hbr := hw_chk.2
              rw [if_pos hbw_true, Bool.and_eq_true, beq_iff_eq] at hbr
              refine ⟨?_, ?_⟩
              · rw [hCardMask12 _ (fun u =>
                  (tets_v.filter (fun t => htcInLkTri12 v t w)).any
                    (fun t => htcInLkTri12 v t u && (u != w)) &&
                  (((tets_v.filter (fun t => htcInLkTri12 v t w)).filter
                    (fun t => htcInLkTri12 v t u && (u != w))).length == 1))]
                · exact hbr.1
                · intro u
                  simp only [Finset.mem_filter, h1VertsIff, h1DegEq, Bool.and_eq_true, beq_iff_eq]
              · intro u hu
                have hu_b := (h1VertsIff u).mp hu
                dsimp only [tets_v] at hu_b
                have hu_chk := List.all_eq_true.mp hbr.2 u (List.mem_finRange u)
                rw [hu_b, Bool.not_true, Bool.false_or] at hu_chk
                simp only [Bool.or_eq_true, beq_iff_eq] at hu_chk
                rw [h1DegEq u]
                exact hu_chk
            · intro hw_not_bdry u hu
              have hbw_false : ¬ (((htcLkBdryPairs12 v).any (fun p => (w == p.1) || (w == p.2))) = true) :=
                fun ht => hw_not_bdry ((hBdryVertIff w).mpr ht)
              have hbr := hw_chk.2
              rw [if_neg hbw_false] at hbr
              have hu_b := (h1VertsIff u).mp hu
              dsimp only [tets_v] at hu_b
              have hu_chk := List.all_eq_true.mp hbr u (List.mem_finRange u)
              rw [hu_b, Bool.not_true, Bool.false_or] at hu_chk
              rw [h1DegEq u]
              exact beq_iff_eq.mp hu_chk

        · intro e
          by_cases he2 : e.card = 2
          · obtain ⟨p, hp_ord, rfl⟩ := hCard2ToOrdPair e he2
            have hp_lt : p.1 < p.2 := (hOrdPairsMem p).mp hp_ord
            have hp_chk := List.all_eq_true.mp hbedge_char p hp_ord
            rw [beq_iff_eq, Bool.eq_iff_iff] at hp_chk
            rw [hBdryEdgesIffPair p hp_ord, ← hAnyBeq (htcLkBdryPairs12 v) p, hp_chk]
            simp only [he2, true_and, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
              hInTripleIff, hIsBdryFaceIff, and_assoc]
            constructor
            · rintro ⟨hvp1, hvp2, q, hq, hvq, hp1q, hp2q⟩
              have hvn : v ∉ htcPairFinset p := by
                simp [htcPairFinset, hvp1, hvp2]
              refine ⟨hvn, q, hq, ?_⟩
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                simp only [htcPairFinset, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · obtain ⟨hq1, hq2⟩ := hBdryTripleSorted q hq
                have hcq : (htcTripleFinset q).card = 3 := by
                  simp [htcTripleFinset, ne_of_lt hq1, ne_of_lt hq2, ne_of_lt (lt_trans hq1 hq2)]
                rw [hcq, Finset.card_insert_of_notMem hvn, he2]
            · rintro ⟨hvn, q, hq, hins_eq⟩
              have hvp1 : v ≠ p.1 := fun h => hvn (h ▸ by simp [htcPairFinset])
              have hvp2 : v ≠ p.2 := fun h => hvn (h ▸ by simp [htcPairFinset])
              refine ⟨hvp1, hvp2, q, hq, ?_, ?_, ?_⟩
              · rw [← hins_eq]; simp
              · rw [← hins_eq]; simp [htcPairFinset]
              · rw [← hins_eq]; simp [htcPairFinset]
          · constructor
            · intro he_b
              have he_ed := (Finset.mem_filter.mp he_b).1
              exact False.elim (he2 (Finset.mem_filter.mp he_ed).2.1)
            · rintro ⟨hc2, _⟩; exact False.elim (he2 hc2)

        · ext w
          simp only [Set.mem_inter_iff, ZHCombMan3.closedStar, ZHCombMan3.bdryCarrier, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨t, ht, hvt, hw_t⟩, ⟨fb, hfb, hw_fb⟩⟩
            have ht_v : t ∈ tets_v := List.mem_filter.mpr ⟨ht, (hInTetIff t v).mpr hvt⟩
            obtain ⟨qb, hqb, rfl⟩ := (hIsBdryFaceIff fb).mp hfb
            rcases hw_t with ⟨hw_nn, hw_sum1, hw_supp_t⟩
            rcases hw_fb with ⟨_, _, hw_supp_fb⟩
            have hex_pos : ∃ u : Fin 12, w u ≠ 0 := by
              by_contra hall
              push_neg at hall
              have h0 : (∑ i : Fin 12, w i) = 0 := Finset.sum_eq_zero fun i _ => hall i
              rw [h0] at hw_sum1
              exact zero_ne_one hw_sum1
            obtain ⟨u₀, hu₀_ne⟩ := hex_pos
            have hu₀_t : u₀ ∈ zhTetFinset t := by
              by_contra hnot; exact hu₀_ne (hw_supp_t u₀ hnot)
            have hu₀_qb : u₀ ∈ htcTripleFinset qb := by
              by_contra hnot; exact hu₀_ne (hw_supp_fb u₀ hnot)
            have hany_u : ((List.finRange 12).any
                (fun u => spcbInTet t u && htcInTriple12 qb u)) = true :=
              List.any_eq_true.mpr ⟨u₀, List.mem_finRange u₀, by
                rw [(hInTetIff t u₀).mpr hu₀_t, (hInTripleIff qb u₀).mpr hu₀_qb]; rfl⟩
            have hc1 := List.all_eq_true.mp hcollar_full t ht_v
            have hc2 := List.all_eq_true.mp hc1 qb hqb
            rw [hany_u, Bool.not_true, Bool.false_or] at hc2
            obtain ⟨q', hq', hq'_props⟩ := List.any_eq_true.mp hc2
            rw [Bool.and_eq_true] at hq'_props
            refine ⟨htcTripleFinset q', (hIsBdryFaceIff _).mpr ⟨q', hq', rfl⟩,
              (hInTripleIff q' v).mp hq'_props.1, hw_nn, hw_sum1, ?_⟩
            intro i hi_not
            by_cases hit : i ∈ zhTetFinset t
            · by_cases hiqb : i ∈ htcTripleFinset qb
              · have hi_chk := List.all_eq_true.mp hq'_props.2 i (List.mem_finRange i)
                rw [(hInTetIff t i).mpr hit, (hInTripleIff qb i).mpr hiqb,
                    Bool.true_and, Bool.not_true, Bool.false_or] at hi_chk
                exact False.elim (hi_not ((hInTripleIff q' i).mp hi_chk))
              · exact hw_supp_fb i hiqb
            · exact hw_supp_t i hit
          · rintro ⟨f, hbf, hvf, hw_f⟩
            have hpos : 0 < (htcModelMan12.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
              rw [hbf.2]; exact Nat.zero_lt_one
            obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hpos
            have ht_mem : t ∈ htcModelMan12.tets := (List.mem_filter.mp ht_filt).1
            have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
            refine ⟨⟨t, ht_mem, hf_sub hvf, hw_f.1, hw_f.2.1,
              fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩, ⟨f, hbf, hw_f⟩⟩

    have hFC1 : IsFC1CombMan3 htcModelMan12 :=
      ⟨hTetsNonempty, hMapNodup, hTetCard4, hVertCov, hFaceDeg12, hOriCancel, hVertLinks⟩

    have hClosedSimplex : ∀ s : Finset (Fin 12), IsClosed (zhSimplexCarrier 12 s) := by
      intro s
      have heq : zhSimplexCarrier 12 s =
          (⋂ i : Fin 12, {w : Fin 12 → ℝ | 0 ≤ w i}) ∩
          ({w : Fin 12 → ℝ | (∑ i : Fin 12, w i) = 1} ∩
           (⋂ i : Fin 12, {w : Fin 12 → ℝ | i ∉ s → w i = 0})) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (IsClosed.inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
          (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · have hset : {w : Fin 12 → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hset]; exact isClosed_univ
      · have hset : {w : Fin 12 → ℝ | i ∉ s → w i = 0} = {w : Fin 12 → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hset]; exact isClosed_eq (continuous_apply i) continuous_const

    have hClosedOuter : IsClosed htcOuterBdryCarrier12 :=
      isClosed_iUnion_of_finite fun i => hClosedSimplex (htcOuterFace12 i)

    have hInnerEqUnion : spcbInnerBdryCarrier12 =
        ⋃ j : Fin 4, zhSimplexCarrier 12 (spcbInnerFace12 j) := by
      ext z; simp [spcbInnerBdryCarrier12]

    have hClosedInner : IsClosed spcbInnerBdryCarrier12 := by
      rw [hInnerEqUnion]
      exact isClosed_iUnion_of_finite fun j => hClosedSimplex (spcbInnerFace12 j)

    have hDisjFaceSets : ∀ (i j : Fin 4) (x : Fin 12),
        x ∈ htcOuterFace12 i → x ∉ spcbInnerFace12 j := by decide

    have hDisjCarriers : Disjoint htcOuterBdryCarrier12 spcbInnerBdryCarrier12 := by
      rw [Set.disjoint_left]
      intro z hz_out hz_in
      rw [htcOuterBdryCarrier12, Set.mem_iUnion] at hz_out
      rcases hz_out with ⟨i, _, hz_sum1, hz_supp_out⟩
      rcases hz_in with ⟨j, _, _, hz_supp_in⟩
      have hall0 : ∀ x : Fin 12, z x = 0 := by
        intro x
        by_cases hx : x ∈ htcOuterFace12 i
        · exact hz_supp_in x (hDisjFaceSets i j x hx)
        · exact hz_supp_out x hx
      have h0 : (∑ x : Fin 12, z x) = 0 := Finset.sum_eq_zero fun x _ => hall0 x
      rw [h0] at hz_sum1
      exact zero_ne_one hz_sum1

    have hOut0 : htcTripleFinset (1, 2, 3) = htcOuterFace12 0 := by ext x; fin_cases x <;> decide
    have hOut1 : htcTripleFinset (0, 2, 3) = htcOuterFace12 1 := by ext x; fin_cases x <;> decide
    have hOut2 : htcTripleFinset (0, 1, 3) = htcOuterFace12 2 := by ext x; fin_cases x <;> decide
    have hOut3 : htcTripleFinset (0, 1, 2) = htcOuterFace12 3 := by ext x; fin_cases x <;> decide
    have hIn0 : htcTripleFinset (9, 10, 11) = spcbInnerFace12 0 := by ext x; fin_cases x <;> decide
    have hIn1 : htcTripleFinset (8, 10, 11) = spcbInnerFace12 1 := by ext x; fin_cases x <;> decide
    have hIn2 : htcTripleFinset (8, 9, 11) = spcbInnerFace12 2 := by ext x; fin_cases x <;> decide
    have hIn3 : htcTripleFinset (8, 9, 10) = spcbInnerFace12 3 := by ext x; fin_cases x <;> decide

    have hBdryFaceSplit : ∀ f : Finset (Fin 12),
        htcModelMan12.isBdryFace f ↔
        (∃ i : Fin 4, f = htcOuterFace12 i) ∨ (∃ j : Fin 4, f = spcbInnerFace12 j) := by
      intro f
      rw [hIsBdryFaceIff]
      constructor
      · rintro ⟨q, hq, rfl⟩
        simp only [htcBdryTriples12, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨0, hOut0⟩
        · exact Or.inl ⟨1, hOut1⟩
        · exact Or.inl ⟨2, hOut2⟩
        · exact Or.inl ⟨3, hOut3⟩
        · exact Or.inr ⟨0, hIn0⟩
        · exact Or.inr ⟨1, hIn1⟩
        · exact Or.inr ⟨2, hIn2⟩
        · exact Or.inr ⟨3, hIn3⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · fin_cases i
          · exact ⟨(1, 2, 3), by simp [htcBdryTriples12], hOut0.symm⟩
          · exact ⟨(0, 2, 3), by simp [htcBdryTriples12], hOut1.symm⟩
          · exact ⟨(0, 1, 3), by simp [htcBdryTriples12], hOut2.symm⟩
          · exact ⟨(0, 1, 2), by simp [htcBdryTriples12], hOut3.symm⟩
        · fin_cases j
          · exact ⟨(9, 10, 11), by simp [htcBdryTriples12], hIn0.symm⟩
          · exact ⟨(8, 10, 11), by simp [htcBdryTriples12], hIn1.symm⟩
          · exact ⟨(8, 9, 11), by simp [htcBdryTriples12], hIn2.symm⟩
          · exact ⟨(8, 9, 10), by simp [htcBdryTriples12], hIn3.symm⟩

    have hBdryCarrierUnion :
        htcModelMan12.bdryCarrier = htcOuterBdryCarrier12 ∪ spcbInnerBdryCarrier12 := by
      ext w
      simp only [ZHCombMan3.bdryCarrier, hBdryFaceSplit, htcOuterBdryCarrier12,
        spcbInnerBdryCarrier12, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨f, (⟨i, rfl⟩ | ⟨j, rfl⟩), hw⟩
        · exact Or.inl ⟨i, hw⟩
        · exact Or.inr ⟨j, hw⟩
      · rintro (⟨i, hw⟩ | ⟨j, hw⟩)
        · exact ⟨htcOuterFace12 i, Or.inl ⟨i, rfl⟩, hw⟩
        · exact ⟨spcbInnerFace12 j, Or.inr ⟨j, rfl⟩, hw⟩

    have hIsBdryIn3 : htcModelMan12.isBdryFace (spcbInnerFace12 3) :=
      (hBdryFaceSplit _).mpr (Or.inr ⟨3, rfl⟩)

    have hSubIn3 : zhSimplexCarrier 12 (spcbInnerFace12 3) ⊆ spcbInnerBdryCarrier12 :=
      fun _ hw => ⟨3, hw⟩

    have hInjV : Function.Injective spcbVertV := by decide
    have hInjM : Function.Injective spcbVertM := by decide
    have hDisjVM : ∀ i j : Fin 4, spcbVertV i ≠ spcbVertM j := by decide

    have hPatBoth :
        (∀ pat ∈ wtShell12Pattern, htcPatTet12 pat ∈ htcModelMan12.tets) ∧
        (∀ t ∈ htcModelMan12.tets, (∃ j : Fin 4, spcbVertV j ∈ zhTetFinset t) →
          ∃ pat ∈ wtShell12Pattern, t = htcPatTet12 pat) := by
      have hb_pat : htcCheckShellPatBool = true := rfl
      simp only [htcCheckShellPatBool, Bool.and_eq_true] at hb_pat
      refine ⟨?_, ?_⟩
      · intro pat hpat
        exact (hAnyBeq spcbModelShell24 (htcPatTet12 pat)).mp
          (List.all_eq_true.mp hb_pat.1 pat hpat)
      · intro t ht ⟨j, hj⟩
        have hany_j : ((List.finRange 4).any (fun k => spcbInTet t (spcbVertV k))) = true :=
          List.any_eq_true.mpr ⟨j, List.mem_finRange j, (hInTetIff t (spcbVertV j)).mpr hj⟩
        have ht_chk := List.all_eq_true.mp hb_pat.2 t ht
        rw [hany_j, Bool.not_true, Bool.false_or] at ht_chk
        obtain ⟨pat, hpat, hbeq⟩ := List.any_eq_true.mp ht_chk
        exact ⟨pat, hpat, beq_iff_eq.mp hbeq⟩
    obtain ⟨hPatFwd, hPatRev⟩ := hPatBoth

    exact ⟨hFC1, hClosedOuter, hClosedInner, hDisjCarriers, hBdryCarrierUnion,
      hIsBdryIn3, hSubIn3, hInjV, hInjM, hDisjVM, hPatFwd, hPatRev⟩

  
  
  
  
  have hPart23 :
      Continuous (htcPsi12 r₂) ∧
      Set.MapsTo (htcGeom12 r₂) htcModelMan12.carrier
        (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) ∧
      Set.MapsTo (htcPsi12 r₂) (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4))
        htcModelMan12.carrier ∧
      (∀ w ∈ htcModelMan12.carrier, htcPsi12 r₂ (htcGeom12 r₂ w) = w) ∧
      (∀ u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4),
        htcGeom12 r₂ (htcPsi12 r₂ u) = u) ∧
      htcGeom12 r₂ '' spcbInnerBdryCarrier12 = wtBdryHomTet (1 / 4) ∧
      IsPreconnected (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) ∧
      htcGeom12 r₂ '' zhSimplexCarrier 12 (spcbInnerFace12 3) =
        convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
      (∃ A_m_col : R3 →ᵃ[ℝ] (Fin 12 → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m_col u ∈ zhSimplexCarrier 12 (spcbInnerFace12 3) ∧
          htcGeom12 r₂ (A_m_col u) = u) := by
    clear W₁₁ t₀ hW₁₁ ht₀ hPart1
    have hr₂_pos : 0 < r₂ := by linarith
    have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
    have hdiff_pos : 0 < r₂ - 5 / 16 := by linarith
    have hdiff_ne : r₂ - 5 / 16 ≠ 0 := ne_of_gt hdiff_pos

    
    have hContCoord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hContMin : Continuous spcbBaryMin := by
      unfold spcbBaryMin
      exact ((((continuous_const.sub (hContCoord 0)).sub (hContCoord 1)).sub (hContCoord 2)).min
        (hContCoord 0)).min ((hContCoord 1).min (hContCoord 2))
    have hContPref : ∀ m : Fin 5, Continuous (fun u : R3 => spcbPref u m) := by
      intro m
      fin_cases m <;> unfold spcbPref <;> dsimp <;> fun_prop
    have hContPsi : Continuous (htcPsi12 r₂) := by
      refine continuous_pi fun v => ?_
      unfold htcPsi12
      by_cases h4 : v.val < 4
      · simp only [h4, ↓reduceDIte]
        have h1 := hContPref 4
        have h2 := hContPref (⟨v.val, h4⟩ : Fin 4).succ
        have h3 := hContPref (⟨v.val, h4⟩ : Fin 4).castSucc
        fun_prop
      · by_cases h8 : v.val < 8
        · simp only [h4, h8, ↓reduceDIte]
          have h1 := hContPref 4
          have h2 := hContPref (⟨v.val - 4, by omega⟩ : Fin 4).succ
          have h3 := hContPref (⟨v.val - 4, by omega⟩ : Fin 4).castSucc
          fun_prop
        · simp only [h4, h8, ↓reduceDIte]
          have h1 := hContPref 4
          have h2 := hContPref (⟨v.val - 8, by omega⟩ : Fin 4).succ
          have h3 := hContPref (⟨v.val - 8, by omega⟩ : Fin 4).castSucc
          fun_prop

    
    have hBaryInj : ∀ u v : R3, (∀ k : Fin 4, spcbBary4 u k = spcbBary4 v k) → u = v := by
      intro u v h
      ext i
      fin_cases i
      · exact h 1
      · exact h 2
      · exact h 3
    have hBaryAffHom : ∀ (α : ℝ) (v : R3) (k : Fin 4),
        spcbBary4 ((1 - α) • wtBary3 + α • v) k = (1 - α) / 4 + α * spcbBary4 v k := by
      intro α v k
      fin_cases k <;>
        simp [spcbBary4, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;> ring
    have hMinIffLe : ∀ (u : R3) (c : ℝ), c ≤ spcbBaryMin u ↔ ∀ k : Fin 4, c ≤ spcbBary4 u k := by
      intro u c
      unfold spcbBaryMin
      simp only [le_min_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2, h3⟩ k
        fin_cases k <;> simpa [spcbBary4]
      · intro h
        exact ⟨⟨h 0, h 1⟩, h 2, h 3⟩
    have hMinIffLt : ∀ (u : R3) (c : ℝ), c < spcbBaryMin u ↔ ∀ k : Fin 4, c < spcbBary4 u k := by
      intro u c
      unfold spcbBaryMin
      simp only [lt_min_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2, h3⟩ k
        fin_cases k <;> simpa [spcbBary4]
      · intro h
        exact ⟨⟨h 0, h 1⟩, h 2, h 3⟩
    have hClosedHomIff : ∀ (α : ℝ), 0 < α → ∀ u : R3,
        u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ spcbBaryMin u := by
      intro α hα u
      rw [hMinIffLe]
      constructor
      · rintro ⟨v, hv, rfl⟩ k
        rw [hBaryAffHom]
        rcases hv with ⟨hv0, hv1, hv2, hvsum⟩
        have hvk : 0 ≤ spcbBary4 v k := by fin_cases k <;> simp [spcbBary4] <;> linarith
        nlinarith
      · intro hle
        refine ⟨α⁻¹ • (u - (1 - α) • wtBary3), ?_, ?_⟩
        · have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
          have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := hle 0
          have h1 : (1 - α) / 4 ≤ u 0 := hle 1
          have h2 : (1 - α) / 4 ≤ u 1 := hle 2
          have h3 : (1 - α) / 4 ≤ u 2 := hle 3
          have hc : ∀ i : Fin 3, (α⁻¹ • (u - (1 - α) • wtBary3)) i = α⁻¹ * (u i - (1 - α) / 4) := by
            intro i
            rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
            congr 1
            fin_cases i <;> simp [wtBary3, BraidClosure.mkR3] <;> ring
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hc 0]; exact mul_nonneg (le_of_lt hα_inv) (by linarith)
          · rw [hc 1]; exact mul_nonneg (le_of_lt hα_inv) (by linarith)
          · rw [hc 2]; exact mul_nonneg (le_of_lt hα_inv) (by linarith)
          · rw [hc 0, hc 1, hc 2]
            have hsub : α⁻¹ * (u 0 - (1 - α) / 4) + α⁻¹ * (u 1 - (1 - α) / 4) +
                α⁻¹ * (u 2 - (1 - α) / 4) = 1 - α⁻¹ * ((1 - u 0 - u 1 - u 2) - (1 - α) / 4) := by
              field_simp [ne_of_gt hα]; ring
            rw [hsub]
            linarith [mul_nonneg (le_of_lt hα_inv) (show 0 ≤ (1 - u 0 - u 1 - u 2) - (1 - α) / 4 by linarith)]
        · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα), one_smul, add_sub_cancel]
    have hOpenHomIff : ∀ (α : ℝ), 0 < α → ∀ u : R3,
        u ∈ wtOpenHomTet α ↔ (1 - α) / 4 < spcbBaryMin u := by
      intro α hα u
      rw [hMinIffLt]
      constructor
      · rintro ⟨v, hv, rfl⟩ k
        rw [hBaryAffHom]
        rcases hv with ⟨hv0, hv1, hv2, hvsum⟩
        have hvk : 0 < spcbBary4 v k := by fin_cases k <;> simp [spcbBary4] <;> linarith
        nlinarith
      · intro hlt
        refine ⟨α⁻¹ • (u - (1 - α) • wtBary3), ?_, ?_⟩
        · have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
          have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := hlt 0
          have h1 : (1 - α) / 4 < u 0 := hlt 1
          have h2 : (1 - α) / 4 < u 1 := hlt 2
          have h3 : (1 - α) / 4 < u 2 := hlt 3
          have hc : ∀ i : Fin 3, (α⁻¹ • (u - (1 - α) • wtBary3)) i = α⁻¹ * (u i - (1 - α) / 4) := by
            intro i
            rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
            congr 1
            fin_cases i <;> simp [wtBary3, BraidClosure.mkR3] <;> ring
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hc 0]; exact mul_pos hα_inv (by linarith)
          · rw [hc 1]; exact mul_pos hα_inv (by linarith)
          · rw [hc 2]; exact mul_pos hα_inv (by linarith)
          · rw [hc 0, hc 1, hc 2]
            have hsub : α⁻¹ * (u 0 - (1 - α) / 4) + α⁻¹ * (u 1 - (1 - α) / 4) +
                α⁻¹ * (u 2 - (1 - α) / 4) = 1 - α⁻¹ * ((1 - u 0 - u 1 - u 2) - (1 - α) / 4) := by
              field_simp [ne_of_gt hα]; ring
            rw [hsub]
            linarith [mul_pos hα_inv (show 0 < (1 - u 0 - u 1 - u 2) - (1 - α) / 4 by linarith)]
        · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα), one_smul, add_sub_cancel]

    have hCollarIff : ∀ u : R3,
        u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) ↔
          (1 - r₂) / 4 ≤ spcbBaryMin u ∧ spcbBaryMin u ≤ 3 / 16 := by
      intro u
      rw [Set.mem_diff, hClosedHomIff r₂ hr₂_pos, hOpenHomIff (1 / 4) (by norm_num), not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

    have hPrefDiff : ∀ (u : R3) (k : Fin 4),
        spcbPref u k.succ - spcbPref u k.castSucc = spcbBary4 u k - spcbBaryMin u := by
      intro u k
      fin_cases k <;> simp [spcbPref, spcbBary4] <;> ring
    have hPref0 : ∀ u : R3, spcbPref u 0 = 0 := fun u => rfl
    have hPref4 : ∀ u : R3, spcbPref u 4 = 1 - 4 * spcbBaryMin u := by
      intro u; simp [spcbPref]; ring
    have hPrefMonoStep : ∀ (u : R3) (k : Fin 4), spcbPref u k.castSucc ≤ spcbPref u k.succ := by
      intro u k
      have hle : spcbBaryMin u ≤ spcbBary4 u k := (hMinIffLe u (spcbBaryMin u)).mp le_rfl k
      linarith [hPrefDiff u k]
    have hPrefMono : ∀ u : R3, Monotone (spcbPref u) :=
      fun u => Fin.monotone_iff_le_succ.mpr fun k => hPrefMonoStep u k
    have hMinAchieved : ∀ u : R3, ∃ j₀ : Fin 4, spcbBary4 u j₀ = spcbBaryMin u := by
      intro u
      unfold spcbBaryMin
      rcases min_choice (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) with hL | hR
      · rcases min_choice (1 - u 0 - u 1 - u 2) (u 0) with h0 | h1
        · exact ⟨0, by rw [hL, h0]; rfl⟩
        · exact ⟨1, by rw [hL, h1]; rfl⟩
      · rcases min_choice (u 1) (u 2) with h2 | h3
        · exact ⟨2, by rw [hR, h2]; rfl⟩
        · exact ⟨3, by rw [hR, h3]; rfl⟩

    
    have hSum12Expand : ∀ g : Fin 12 → ℝ,
        (∑ v : Fin 12, g v) =
          g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 := by
      intro g
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + g 11)))))))))) = _
      ring
    have hSum12 : ∀ g : Fin 12 → ℝ,
        (∑ v : Fin 12, g v) =
          (∑ k : Fin 4, g (spcbVertV k)) +
          (∑ k : Fin 4, g (spcbVertM k)) +
          (∑ k : Fin 4, g (spcbVertI k)) := by
      intro g
      rw [hSum12Expand, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 =
        (g 0 + g 1 + g 2 + g 3) + (g 4 + g 5 + g 6 + g 7) + (g 8 + g 9 + g 10 + g 11)
      ring
    have hFin12Cases : ∀ v : Fin 12,
        (∃ k : Fin 4, v = spcbVertV k) ∨
        (∃ k : Fin 4, v = spcbVertM k) ∨
        (∃ k : Fin 4, v = spcbVertI k) := by decide
    have hPosV : ∀ k : Fin 4, htcPos12 r₂ (spcbVertV k) = wtHomTetVert r₂ k := by
      intro k; fin_cases k <;> simp [htcPos12, spcbVertV]
    have hPosM : ∀ k : Fin 4, htcPos12 r₂ (spcbVertM k) = wtHomTetVert (5 / 16) k := by
      intro k; fin_cases k <;> simp [htcPos12, spcbVertM]
    have hPosI : ∀ k : Fin 4, htcPos12 r₂ (spcbVertI k) = wtHomTetVert (1 / 4) k := by
      intro k; fin_cases k <;> (simp [htcPos12, spcbVertI, wtInnerTetVert, wtHomTetVert]; norm_num)
    have hBaryHomVert : ∀ (α : ℝ) (j k : Fin 4),
        spcbBary4 (wtHomTetVert α j) k = (1 - α) / 4 + (if k = j then α else 0) := by
      intro α j k
      fin_cases j <;> fin_cases k <;>
        simp [wtHomTetVert, spcbBary4, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;> ring
    have hGeomCoord : ∀ (w : Fin 12 → ℝ) (i : Fin 3),
        (htcGeom12 r₂ w) i = ∑ v : Fin 12, w v * (htcPos12 r₂ v) i := by
      intro w i
      have hFinSum : ∀ s : Finset (Fin 12),
          (∑ v ∈ s, w v • htcPos12 r₂ v) i = ∑ v ∈ s, w v * (htcPos12 r₂ v) i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
      exact hFinSum Finset.univ
    have hGeomBary : ∀ (w : Fin 12 → ℝ), (∑ v : Fin 12, w v) = 1 → ∀ k : Fin 4,
        let S_V := ∑ j : Fin 4, w (spcbVertV j)
        let S_M := ∑ j : Fin 4, w (spcbVertM j)
        let S_I := ∑ j : Fin 4, w (spcbVertI j)
        let R := r₂ * S_V + (5 / 16) * S_M + (1 / 4) * S_I
        spcbBary4 (htcGeom12 r₂ w) k =
          (1 - R) / 4 + (r₂ * w (spcbVertV k) + (5 / 16) * w (spcbVertM k) + (1 / 4) * w (spcbVertI k)) := by
      intro w hw1 k
      have hBarySum : spcbBary4 (htcGeom12 r₂ w) k =
          ∑ v : Fin 12, w v * spcbBary4 (htcPos12 r₂ v) k := by
        fin_cases k
        · simp only [spcbBary4, hGeomCoord]
          calc 1 - (∑ x, w x * htcPos12 r₂ x 0) - (∑ x, w x * htcPos12 r₂ x 1) -
                 (∑ x, w x * htcPos12 r₂ x 2)
              = (∑ x, w x) - (∑ x, w x * htcPos12 r₂ x 0) -
                  (∑ x, w x * htcPos12 r₂ x 1) - (∑ x, w x * htcPos12 r₂ x 2) := by rw [hw1]
            _ = ∑ x, w x * (1 - htcPos12 r₂ x 0 - htcPos12 r₂ x 1 - htcPos12 r₂ x 2) := by
                  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        · simpa [spcbBary4] using hGeomCoord w 0
        · simpa [spcbBary4] using hGeomCoord w 1
        · simpa [spcbBary4] using hGeomCoord w 2
      dsimp only
      rw [hBarySum, hSum12]
      simp only [hPosV, hPosM, hPosI, hBaryHomVert, Fin.sum_univ_four]
      have hw_split : (w (spcbVertV 0) + w (spcbVertV 1) + w (spcbVertV 2) + w (spcbVertV 3)) +
          (w (spcbVertM 0) + w (spcbVertM 1) + w (spcbVertM 2) + w (spcbVertM 3)) +
          (w (spcbVertI 0) + w (spcbVertI 1) + w (spcbVertI 2) + w (spcbVertI 3)) = 1 := by
        simpa only [Fin.sum_univ_four] using (hSum12 w).symm.trans hw1
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
        (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) k
      rcases hk_cases with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2),
          (by decide : (0 : Fin 4) ≠ 3)]
        linear_combination (1 / 4 : ℝ) * hw_split
      · simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0), (by decide : (1 : Fin 4) ≠ 2),
          (by decide : (1 : Fin 4) ≠ 3)]
        linear_combination (1 / 4 : ℝ) * hw_split
      · simp only [↓reduceIte, (by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 1),
          (by decide : (2 : Fin 4) ≠ 3)]
        linear_combination (1 / 4 : ℝ) * hw_split
      · simp only [↓reduceIte, (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1),
          (by decide : (3 : Fin 4) ≠ 2)]
        linear_combination (1 / 4 : ℝ) * hw_split

    
    have hClampDiff : ∀ {A B p q : ℝ}, A ≤ B → p ≤ q →
        max 0 (min B q - max A p) = htcClampAB A B q - htcClampAB A B p := by
      intro A B p q hAB hpq
      unfold htcClampAB
      rcases le_total q A with hqA | hAq
      · rw [max_eq_left hqA, min_eq_right (le_trans hqA hAB),
            max_eq_left (le_trans hpq hqA), min_eq_right hAB, sub_self, max_eq_left]
        linarith [min_le_right B q, le_max_left A p]
      · rcases le_total B p with hBp | hpB
        · rw [max_eq_right (le_trans hAB hBp), min_eq_left hBp,
              max_eq_right (le_trans (le_trans hAB hBp) hpq), min_eq_left (le_trans hBp hpq),
              sub_self, max_eq_left]
          linarith [min_le_left B q, le_max_right A p]
        · have h1 : min B (max A q) = min B q := by rw [max_eq_right hAq]
          have h2 : min B (max A p) = max A p := min_eq_right (max_le hAB hpB)
          rw [h1, h2, max_eq_right]
          linarith [le_min (max_le hAB hpB) (max_le hAq hpq)]
    have hClampSum3 : ∀ {C1 C2 r x : ℝ}, 0 ≤ C1 → C1 ≤ C2 → C2 ≤ r → 0 ≤ x → x ≤ r →
        htcClampAB 0 C1 x + htcClampAB C1 C2 x + htcClampAB C2 r x = x + C1 + C2 := by
      intro C1 C2 r x h01 h12 h2r h0x hxr
      unfold htcClampAB
      rcases le_total x C1 with hx1 | h1x
      · rw [max_eq_right h0x, min_eq_right hx1,
            max_eq_left hx1, min_eq_right h12,
            max_eq_left (le_trans hx1 h12), min_eq_right h2r]
      · rcases le_total x C2 with hx2 | h2x
        · rw [max_eq_right h0x, min_eq_left h1x,
              max_eq_right h1x, min_eq_right hx2,
              max_eq_left hx2, min_eq_right h2r]; ring
        · rw [max_eq_right h0x, min_eq_left (le_trans h12 h2x),
              max_eq_right (le_trans h12 h2x), min_eq_left h2x,
              max_eq_right h2x, min_eq_right hxr]; ring

    have hPsiV : ∀ (u : R3) (k : Fin 4),
        let P := spcbPref u; let r := P 4
        let C1 := max (0 : ℝ) (r₂ * (r - 5 / 16) / (r₂ - 5 / 16))
        htcPsi12 r₂ u (spcbVertV k) = r₂⁻¹ * max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := by
      intro u k; fin_cases k <;> rfl
    have hPsiM : ∀ (u : R3) (k : Fin 4),
        let P := spcbPref u; let r := P 4
        let C1 := max (0 : ℝ) (r₂ * (r - 5 / 16) / (r₂ - 5 / 16))
        let C2 := min r (max (0 : ℝ) (5 * r - 5 / 4))
        htcPsi12 r₂ u (spcbVertM k) = (16 / 5 : ℝ) * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := by
      intro u k; fin_cases k <;> rfl
    have hPsiI : ∀ (u : R3) (k : Fin 4),
        let P := spcbPref u; let r := P 4
        let C2 := min r (max (0 : ℝ) (5 * r - 5 / 4))
        htcPsi12 r₂ u (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := by
      intro u k; fin_cases k <;> rfl

    have hStairVM : ∀ j₀ m : Fin 4,
        ∃ τ ∈ spcbModelShell24, htcStairSupport spcbVertV spcbVertM j₀ m ⊆ zhTetFinset τ := by
      decide
    have hStairMI : ∀ j₀ m : Fin 4,
        ∃ τ ∈ spcbModelShell24, htcStairSupport spcbVertM spcbVertI j₀ m ⊆ zhTetFinset τ := by
      decide

    have hFindPivot : ∀ (P : Fin 5 → ℝ) (C : ℝ), P 0 ≤ C → C ≤ P 4 →
        ∃ m : Fin 4, P m.castSucc ≤ C ∧ C ≤ P m.succ := by
      intro P C h0 h4
      by_cases h1 : C ≤ P 1
      · exact ⟨0, h0, h1⟩
      · by_cases h2 : C ≤ P 2
        · exact ⟨1, le_of_not_ge h1, h2⟩
        · by_cases h3 : C ≤ P 3
          · exact ⟨2, le_of_not_ge h2, h3⟩
          · exact ⟨3, le_of_not_ge h3, h4⟩

    have hRightAndMapsPsi : ∀ u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4),
        htcPsi12 r₂ u ∈ htcModelMan12.carrier ∧ htcGeom12 r₂ (htcPsi12 r₂ u) = u := by
      intro u hu
      rcases (hCollarIff u).mp hu with ⟨hμ_lo, hμ_hi⟩
      set P := spcbPref u
      set r := P 4
      have hr_eq : r = 1 - 4 * spcbBaryMin u := hPref4 u
      have hr_lo : 1 / 4 ≤ r := by linarith
      have hr_hi : r ≤ r₂ := by linarith
      set C1 := max (0 : ℝ) (r₂ * (r - 5 / 16) / (r₂ - 5 / 16))
      set C2 := min r (max (0 : ℝ) (5 * r - 5 / 4))
      have hOrdC : 0 ≤ C1 ∧ C1 ≤ C2 ∧ C2 ≤ r ∧
          ((r ≤ 5 / 16 ∧ C1 = 0 ∧ C2 = 5 * r - 5 / 4) ∨
           (5 / 16 ≤ r ∧ C1 = r₂ * (r - 5 / 16) / (r₂ - 5 / 16) ∧ C2 = r)) := by
        rcases le_total r (5 / 16) with hr5 | h5r
        · have hquot_nonpos : r₂ * (r - 5 / 16) / (r₂ - 5 / 16) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₂_pos) (by linarith))
              (le_of_lt hdiff_pos)
          have hC1_0 : C1 = 0 := max_eq_left hquot_nonpos
          have hC2_eq : C2 = 5 * r - 5 / 4 := by
            dsimp [C2]
            rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          refine ⟨by linarith, by linarith, by linarith, Or.inl ⟨hr5, hC1_0, hC2_eq⟩⟩
        · have hquot_nonneg : 0 ≤ r₂ * (r - 5 / 16) / (r₂ - 5 / 16) :=
            div_nonneg (mul_nonneg (le_of_lt hr₂_pos) (by linarith)) (le_of_lt hdiff_pos)
          have hquot_le_r : r₂ * (r - 5 / 16) / (r₂ - 5 / 16) ≤ r := by
            rw [div_le_iff₀ hdiff_pos]
            nlinarith
          have hC1_eq : C1 = r₂ * (r - 5 / 16) / (r₂ - 5 / 16) := max_eq_right hquot_nonneg
          have hC2_r : C2 = r := by
            dsimp [C2]
            rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          refine ⟨by linarith, by linarith, by linarith, Or.inr ⟨h5r, hC1_eq, hC2_r⟩⟩
      rcases hOrdC with ⟨h0C1, hC1C2, hC2r, hSubcases⟩
      set w := htcPsi12 r₂ u
      have hw_nn : ∀ v : Fin 12, 0 ≤ w v := by
        intro v
        dsimp only [w]
        rcases hFin12Cases v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [hPsiV]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr₂_pos)) (le_max_left _ _)
        · rw [hPsiM]; exact mul_nonneg (by norm_num) (le_max_left _ _)
        · rw [hPsiI]; exact mul_nonneg (by norm_num) (le_max_left _ _)
      have hwV_clamp : ∀ k : Fin 4,
          w (spcbVertV k) = r₂⁻¹ * (htcClampAB 0 C1 (P k.succ) - htcClampAB 0 C1 (P k.castSucc)) := by
        intro k
        dsimp only [w, C1, r, P]
        rw [hPsiV, hClampDiff h0C1 (hPrefMonoStep u k)]
      have hwM_clamp : ∀ k : Fin 4,
          w (spcbVertM k) = (16 / 5 : ℝ) * (htcClampAB C1 C2 (P k.succ) - htcClampAB C1 C2 (P k.castSucc)) := by
        intro k
        dsimp only [w, C1, C2, r, P]
        rw [hPsiM, hClampDiff hC1C2 (hPrefMonoStep u k)]
      have hwI_clamp : ∀ k : Fin 4,
          w (spcbVertI k) = 4 * (htcClampAB C2 r (P k.succ) - htcClampAB C2 r (P k.castSucc)) := by
        intro k
        dsimp only [w, C2, r, P]
        rw [hPsiI, hClampDiff hC2r (hPrefMonoStep u k)]
      have hTelClamp : ∀ A B : ℝ, 0 ≤ A → A ≤ B → B ≤ r →
          (∑ k : Fin 4, (htcClampAB A B (P k.succ) - htcClampAB A B (P k.castSucc))) = B - A := by
        intro A B h0A hAB hBr
        rw [Fin.sum_univ_four]
        have hB_end : htcClampAB A B (P 4) = B := by
          change min B (max A r) = B
          rw [max_eq_right (le_trans hAB hBr), min_eq_left hBr]
        have hA_start : htcClampAB A B (P 0) = A := by
          have hP0_eq : P 0 = 0 := hPref0 u
          unfold htcClampAB; rw [hP0_eq, max_eq_left h0A, min_eq_right hAB]
        change (htcClampAB A B (P 1) - htcClampAB A B (P 0)) +
          (htcClampAB A B (P 2) - htcClampAB A B (P 1)) +
          (htcClampAB A B (P 3) - htcClampAB A B (P 2)) +
          (htcClampAB A B (P 4) - htcClampAB A B (P 3)) = B - A
        linarith
      have hSV : (∑ k : Fin 4, w (spcbVertV k)) = r₂⁻¹ * C1 := by
        simp only [hwV_clamp, ← Finset.mul_sum, hTelClamp 0 C1 le_rfl h0C1 (le_trans hC1C2 hC2r), sub_zero]
      have hSM : (∑ k : Fin 4, w (spcbVertM k)) = (16 / 5 : ℝ) * (C2 - C1) := by
        simp only [hwM_clamp, ← Finset.mul_sum, hTelClamp C1 C2 h0C1 hC1C2 hC2r]
      have hSI : (∑ k : Fin 4, w (spcbVertI k)) = 4 * (r - C2) := by
        simp only [hwI_clamp, ← Finset.mul_sum, hTelClamp C2 r (le_trans h0C1 hC1C2) hC2r le_rfl]
      have hw_sum1 : (∑ v : Fin 12, w v) = 1 := by
        rw [hSum12, hSV, hSM, hSI]
        rcases hSubcases with ⟨_, hC1_0, hC2_eq⟩ | ⟨_, hC1_eq, hC2_r⟩
        · rw [hC1_0, hC2_eq]; ring
        · rw [hC1_eq, hC2_r]
          have h16_ne : r₂ * 16 - 5 ≠ 0 := by linarith
          have h16_ne' : -5 + r₂ * 16 ≠ 0 := by linarith
          field_simp [hr₂_ne, hdiff_ne, h16_ne, h16_ne']; ring
      have hPk_bounds : ∀ m : Fin 5, 0 ≤ P m ∧ P m ≤ r := by
        intro m
        exact ⟨by rw [← hPref0 u]; exact hPrefMono u (Fin.zero_le m),
               hPrefMono u (Fin.le_last m)⟩
      have hDelta_k : ∀ k : Fin 4,
          r₂ * w (spcbVertV k) + (5 / 16) * w (spcbVertM k) + (1 / 4) * w (spcbVertI k) =
            spcbBary4 u k - spcbBaryMin u := by
        intro k
        rw [hwV_clamp, hwM_clamp, hwI_clamp]
        have h1 : r₂ * (r₂⁻¹ * (htcClampAB 0 C1 (P k.succ) - htcClampAB 0 C1 (P k.castSucc))) +
            (5 / 16) * ((16 / 5 : ℝ) * (htcClampAB C1 C2 (P k.succ) - htcClampAB C1 C2 (P k.castSucc))) +
            (1 / 4) * (4 * (htcClampAB C2 r (P k.succ) - htcClampAB C2 r (P k.castSucc))) =
            (htcClampAB 0 C1 (P k.succ) + htcClampAB C1 C2 (P k.succ) + htcClampAB C2 r (P k.succ)) -
            (htcClampAB 0 C1 (P k.castSucc) + htcClampAB C1 C2 (P k.castSucc) + htcClampAB C2 r (P k.castSucc)) := by
          field_simp [hr₂_ne]; ring
        rw [h1,
            hClampSum3 h0C1 hC1C2 hC2r (hPk_bounds k.succ).1 (hPk_bounds k.succ).2,
            hClampSum3 h0C1 hC1C2 hC2r (hPk_bounds k.castSucc).1 (hPk_bounds k.castSucc).2]
        linarith [hPrefDiff u k]
      have hRightInv_u : htcGeom12 r₂ w = u := by
        apply hBaryInj
        intro k
        rw [hGeomBary w hw_sum1 k]
        have hR_eq : r₂ * (∑ j : Fin 4, w (spcbVertV j)) +
            (5 / 16) * (∑ j : Fin 4, w (spcbVertM j)) +
            (1 / 4) * (∑ j : Fin 4, w (spcbVertI j)) = r := by
          rw [hSV, hSM, hSI]; field_simp [hr₂_ne]; ring
        rw [hR_eq, hDelta_k k, hr_eq]
        ring
      obtain ⟨j₀, hj₀⟩ := hMinAchieved u
      have hPj₀ : P j₀.succ = P j₀.castSucc := by linarith [hPrefDiff u j₀, hj₀]
      have hw_carr : w ∈ htcModelMan12.carrier := by
        have hP0_eq : P 0 = 0 := hPref0 u
        rcases hSubcases with ⟨_, hC1_0, _⟩ | ⟨_, _, hC2_r⟩
        · obtain ⟨m, hm_lo, hm_hi⟩ := hFindPivot P C2 (by rw [hP0_eq]; exact le_trans h0C1 hC1C2) hC2r
          obtain ⟨τ, hτ_mem, hτ_sub⟩ := hStairMI j₀ m
          refine ⟨τ, hτ_mem, hw_nn, hw_sum1, ?_⟩
          intro v hv_not
          have hv_not_stair : v ∉ htcStairSupport spcbVertM spcbVertI j₀ m :=
            fun h => hv_not (hτ_sub h)
          rcases hFin12Cases v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [hwV_clamp, hC1_0]; unfold htcClampAB
            rw [min_eq_left (le_max_left 0 _), min_eq_left (le_max_left 0 _), sub_self, mul_zero]
          · rw [hwM_clamp]
            by_cases hkj : k = j₀
            · subst hkj; rw [hPj₀, sub_self, mul_zero]
            · have hmk : m < k := by
                by_contra hle
                apply hv_not_stair
                rw [htcStairSupport, Finset.mem_union]
                exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle, hkj⟩, rfl⟩)
              have hC2_le : C2 ≤ P k.castSucc :=
                le_trans hm_hi (hPrefMono u (Fin.succ_le_castSucc_iff.mpr hmk))
              rw [hC1_0]; unfold htcClampAB
              rw [max_eq_right (hPk_bounds k.succ).1, max_eq_right (hPk_bounds k.castSucc).1,
                  min_eq_left (le_trans hC2_le (hPrefMonoStep u k)), min_eq_left hC2_le, sub_self, mul_zero]
          · rw [hwI_clamp]
            by_cases hkj : k = j₀
            · subst hkj; rw [hPj₀, sub_self, mul_zero]
            · have hkm : k < m := by
                by_contra hge
                apply hv_not_stair
                rw [htcStairSupport, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge, hkj⟩, rfl⟩)
              have hPk_le : P k.succ ≤ C2 :=
                le_trans (hPrefMono u (Fin.succ_le_castSucc_iff.mpr hkm)) hm_lo
              unfold htcClampAB
              rw [max_eq_left hPk_le, max_eq_left (le_trans (hPrefMonoStep u k) hPk_le),
                  min_eq_right hC2r, sub_self, mul_zero]
        · obtain ⟨m, hm_lo, hm_hi⟩ := hFindPivot P C1 (by rw [hP0_eq]; exact h0C1)
            (show C1 ≤ P 4 by linarith [hC1C2, hC2_r])
          obtain ⟨τ, hτ_mem, hτ_sub⟩ := hStairVM j₀ m
          refine ⟨τ, hτ_mem, hw_nn, hw_sum1, ?_⟩
          intro v hv_not
          have hv_not_stair : v ∉ htcStairSupport spcbVertV spcbVertM j₀ m :=
            fun h => hv_not (hτ_sub h)
          rcases hFin12Cases v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [hwV_clamp]
            by_cases hkj : k = j₀
            · subst hkj; rw [hPj₀, sub_self, mul_zero]
            · have hmk : m < k := by
                by_contra hle
                apply hv_not_stair
                rw [htcStairSupport, Finset.mem_union]
                exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle, hkj⟩, rfl⟩)
              have hC1_le : C1 ≤ P k.castSucc :=
                le_trans hm_hi (hPrefMono u (Fin.succ_le_castSucc_iff.mpr hmk))
              unfold htcClampAB
              rw [max_eq_right (hPk_bounds k.succ).1, max_eq_right (hPk_bounds k.castSucc).1,
                  min_eq_left (le_trans hC1_le (hPrefMonoStep u k)), min_eq_left hC1_le, sub_self, mul_zero]
          · rw [hwM_clamp]
            by_cases hkj : k = j₀
            · subst hkj; rw [hPj₀, sub_self, mul_zero]
            · have hkm : k < m := by
                by_contra hge
                apply hv_not_stair
                rw [htcStairSupport, Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge, hkj⟩, rfl⟩)
              have hPk_le : P k.succ ≤ C1 :=
                le_trans (hPrefMono u (Fin.succ_le_castSucc_iff.mpr hkm)) hm_lo
              rw [hC2_r]; unfold htcClampAB
              rw [max_eq_left hPk_le, max_eq_left (le_trans (hPrefMonoStep u k) hPk_le),
                  min_eq_right (show C1 ≤ r by linarith [hC1C2, hC2_r]), sub_self, mul_zero]
          · rw [hwI_clamp, hC2_r]; unfold htcClampAB
            rw [max_eq_left (hPk_bounds k.succ).2, max_eq_left (hPk_bounds k.castSucc).2, sub_self, mul_zero]
      exact ⟨hw_carr, hRightInv_u⟩

    
    have hLayerRecover : ∀ (P : Fin 5 → ℝ) (a b : Fin 4 → ℝ) (r_out r_in : ℝ) (m : Fin 4),
        0 < r_out → 0 < r_in →
        (∀ k : Fin 4, 0 ≤ a k) → (∀ k : Fin 4, 0 ≤ b k) →
        P 0 = 0 →
        (∀ k : Fin 4, P k.succ - P k.castSucc = r_out * a k + r_in * b k) →
        (∀ k : Fin 4, k < m → b k = 0) →
        (∀ k : Fin 4, m < k → a k = 0) →
        let C := r_out * (∑ j : Fin 4, a j)
        let r := P 4
        0 ≤ C ∧ C ≤ r ∧
        (∀ k : Fin 4, r_out⁻¹ * max 0 (min C (P k.succ) - max 0 (P k.castSucc)) = a k) ∧
        (∀ k : Fin 4, r_in⁻¹ * max 0 (min r (P k.succ) - max C (P k.castSucc)) = b k) := by
      intro P a b r_out r_in m hro hri ha hb hP0 hPdiff hb_lt ha_gt C r
      have hPmonoStep : ∀ k : Fin 4, P k.castSucc ≤ P k.succ := by
        intro k
        have hd : 0 ≤ r_out * a k + r_in * b k :=
          add_nonneg (mul_nonneg (le_of_lt hro) (ha k)) (mul_nonneg (le_of_lt hri) (hb k))
        linarith [hPdiff k]
      have hPmono : Monotone P := Fin.monotone_iff_le_succ.mpr hPmonoStep
      have hP_nn : ∀ i : Fin 5, 0 ≤ P i := fun i => hP0 ▸ hPmono (Fin.zero_le i)
      have hP_le_r : ∀ i : Fin 5, P i ≤ r := fun i => hPmono (Fin.le_last i)
      have hC_piv : C = P m.castSucc + r_out * a m ∧ P m.succ = C + r_in * b m := by
        have hd0 : P 1 - P 0 = r_out * a 0 + r_in * b 0 := hPdiff 0
        have hd1 : P 2 - P 1 = r_out * a 1 + r_in * b 1 := hPdiff 1
        have hd2 : P 3 - P 2 = r_out * a 2 + r_in * b 2 := hPdiff 2
        have hd3 : P 4 - P 3 = r_out * a 3 + r_in * b 3 := hPdiff 3
        have hC_def : C = r_out * a 0 + r_out * a 1 + r_out * a 2 + r_out * a 3 := by
          dsimp [C]; rw [Fin.sum_univ_four]; ring
        fin_cases m
        · have ha1 : a 1 = 0 := ha_gt 1 (by decide)
          have ha2 : a 2 = 0 := ha_gt 2 (by decide)
          have ha3 : a 3 = 0 := ha_gt 3 (by decide)
          simp only [ha1, ha2, ha3, mul_zero, add_zero, zero_add] at hC_def hd0 hd1 hd2 hd3
          change C = P 0 + r_out * a 0 ∧ P 1 = C + r_in * b 0
          constructor <;> linarith
        · have hb0 : b 0 = 0 := hb_lt 0 (by decide)
          have ha2 : a 2 = 0 := ha_gt 2 (by decide)
          have ha3 : a 3 = 0 := ha_gt 3 (by decide)
          simp only [hb0, ha2, ha3, mul_zero, add_zero, zero_add] at hC_def hd0 hd1 hd2 hd3
          change C = P 1 + r_out * a 1 ∧ P 2 = C + r_in * b 1
          constructor <;> linarith
        · have hb0 : b 0 = 0 := hb_lt 0 (by decide)
          have hb1 : b 1 = 0 := hb_lt 1 (by decide)
          have ha3 : a 3 = 0 := ha_gt 3 (by decide)
          simp only [hb0, hb1, ha3, mul_zero, add_zero, zero_add] at hC_def hd0 hd1 hd2 hd3
          change C = P 2 + r_out * a 2 ∧ P 3 = C + r_in * b 2
          constructor <;> linarith
        · have hb0 : b 0 = 0 := hb_lt 0 (by decide)
          have hb1 : b 1 = 0 := hb_lt 1 (by decide)
          have hb2 : b 2 = 0 := hb_lt 2 (by decide)
          simp only [hb0, hb1, hb2, mul_zero, add_zero] at hC_def hd0 hd1 hd2 hd3
          change C = P 3 + r_out * a 3 ∧ P 4 = C + r_in * b 3
          constructor <;> linarith
      have hPm_lo : P m.castSucc ≤ C := by
        linarith [hC_piv.1, mul_nonneg (le_of_lt hro) (ha m)]
      have hPm_hi : C ≤ P m.succ := by
        linarith [hC_piv.2, mul_nonneg (le_of_lt hri) (hb m)]
      have h0C : 0 ≤ C := le_trans (hP_nn m.castSucc) hPm_lo
      have hCr : C ≤ r := le_trans hPm_hi (hP_le_r m.succ)
      refine ⟨h0C, hCr, ?_, ?_⟩
      · intro k
        rw [hClampDiff h0C (hPmonoStep k)]
        unfold htcClampAB
        rcases lt_trichotomy k m with hlt | rfl | hgt
        · have hle : P k.succ ≤ C :=
            le_trans (hPmono (Fin.succ_le_castSucc_iff.mpr hlt)) hPm_lo
          rw [max_eq_right (hP_nn k.succ), min_eq_right hle,
              max_eq_right (hP_nn k.castSucc), min_eq_right (le_trans (hPmonoStep k) hle),
              hPdiff k, hb_lt k hlt]
          field_simp [ne_of_gt hro]; ring
        · rw [max_eq_right (hP_nn k.succ), min_eq_left hPm_hi,
              max_eq_right (hP_nn k.castSucc), min_eq_right hPm_lo, hC_piv.1]
          field_simp [ne_of_gt hro]; ring
        · have hge : C ≤ P k.castSucc :=
            le_trans hPm_hi (hPmono (Fin.succ_le_castSucc_iff.mpr hgt))
          rw [max_eq_right (hP_nn k.succ), min_eq_left (le_trans hge (hPmonoStep k)),
              max_eq_right (hP_nn k.castSucc), min_eq_left hge, sub_self, mul_zero, ha_gt k hgt]
      · intro k
        rw [hClampDiff hCr (hPmonoStep k)]
        unfold htcClampAB
        rcases lt_trichotomy k m with hlt | rfl | hgt
        · have hle : P k.succ ≤ C :=
            le_trans (hPmono (Fin.succ_le_castSucc_iff.mpr hlt)) hPm_lo
          rw [max_eq_left hle, max_eq_left (le_trans (hPmonoStep k) hle),
              min_eq_right hCr, sub_self, mul_zero, hb_lt k hlt]
        · rw [max_eq_right hPm_hi, min_eq_right (hP_le_r k.succ),
              max_eq_left hPm_lo, min_eq_right hCr, hC_piv.2]
          field_simp [ne_of_gt hri]; ring
        · have hge : C ≤ P k.castSucc :=
            le_trans hPm_hi (hPmono (Fin.succ_le_castSucc_iff.mpr hgt))
          rw [max_eq_right (le_trans hge (hPmonoStep k)), min_eq_right (hP_le_r k.succ),
              max_eq_right hge, min_eq_right (hP_le_r k.castSucc), hPdiff k, ha_gt k hgt]
          field_simp [ne_of_gt hri]; ring

    have hTetToStair : ∀ τ ∈ spcbModelShell24,
        (∃ j₀ m : Fin 4, zhTetFinset τ ⊆ htcStairSupport spcbVertV spcbVertM j₀ m) ∨
        (∃ j₀ m : Fin 4, zhTetFinset τ ⊆ htcStairSupport spcbVertM spcbVertI j₀ m) := by
      decide
    have hStairVM_props : ∀ (j₀ m : Fin 4),
        spcbVertV j₀ ∉ htcStairSupport spcbVertV spcbVertM j₀ m ∧
        spcbVertM j₀ ∉ htcStairSupport spcbVertV spcbVertM j₀ m ∧
        (∀ k : Fin 4, spcbVertI k ∉ htcStairSupport spcbVertV spcbVertM j₀ m) ∧
        (∀ k : Fin 4, k < m → spcbVertM k ∉ htcStairSupport spcbVertV spcbVertM j₀ m) ∧
        (∀ k : Fin 4, m < k → spcbVertV k ∉ htcStairSupport spcbVertV spcbVertM j₀ m) := by
      decide
    have hStairMI_props : ∀ (j₀ m : Fin 4),
        spcbVertM j₀ ∉ htcStairSupport spcbVertM spcbVertI j₀ m ∧
        spcbVertI j₀ ∉ htcStairSupport spcbVertM spcbVertI j₀ m ∧
        (∀ k : Fin 4, spcbVertV k ∉ htcStairSupport spcbVertM spcbVertI j₀ m) ∧
        (∀ k : Fin 4, k < m → spcbVertI k ∉ htcStairSupport spcbVertM spcbVertI j₀ m) ∧
        (∀ k : Fin 4, m < k → spcbVertM k ∉ htcStairSupport spcbVertM spcbVertI j₀ m) := by
      decide

    have hMapsGeomAndLeftInv : ∀ w ∈ htcModelMan12.carrier,
        htcGeom12 r₂ w ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) ∧
        htcPsi12 r₂ (htcGeom12 r₂ w) = w := by
      rintro w ⟨τ, hτ, hw_nn, hw_sum1, hw_supp⟩
      set u := htcGeom12 r₂ w
      set S_V := ∑ j : Fin 4, w (spcbVertV j)
      set S_M := ∑ j : Fin 4, w (spcbVertM j)
      set S_I := ∑ j : Fin 4, w (spcbVertI j)
      set R := r₂ * S_V + (5 / 16) * S_M + (1 / 4) * S_I
      have hSV_nn : 0 ≤ S_V := Finset.sum_nonneg fun j _ => hw_nn (spcbVertV j)
      have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun j _ => hw_nn (spcbVertM j)
      have hSI_nn : 0 ≤ S_I := Finset.sum_nonneg fun j _ => hw_nn (spcbVertI j)
      have hS_sum1 : S_V + S_M + S_I = 1 := by rw [← hSum12 w]; exact hw_sum1
      have hw_zero_of_not : ∀ (S : Finset (Fin 12)), zhTetFinset τ ⊆ S →
          ∀ x : Fin 12, x ∉ S → w x = 0 :=
        fun _ hsub x hx => hw_supp x (fun h => hx (hsub h))
      rcases hTetToStair τ hτ with ⟨j₀, m, hsub⟩ | ⟨j₀, m, hsub⟩
      · rcases hStairVM_props j₀ m with ⟨hVj₀, hMj₀, hI_all, hM_lt, hV_gt⟩
        have hc0 : ∀ k : Fin 4, w (spcbVertI k) = 0 := fun k => hw_zero_of_not _ hsub _ (hI_all k)
        have hSI_0 : S_I = 0 := Finset.sum_eq_zero fun k _ => hc0 k
        have hSVM1 : S_V + S_M = 1 := by linarith
        have hμ_u : spcbBaryMin u = (1 - R) / 4 := by
          apply le_antisymm
          · have hj₀_eq := hGeomBary w hw_sum1 j₀
            dsimp only at hj₀_eq
            rw [hw_zero_of_not _ hsub _ hVj₀, hw_zero_of_not _ hsub _ hMj₀, hc0 j₀] at hj₀_eq
            have hle : spcbBaryMin u ≤ spcbBary4 u j₀ := (hMinIffLe u (spcbBaryMin u)).mp le_rfl j₀
            dsimp only [u, R, S_V, S_M, S_I] at hj₀_eq hle ⊢
            linarith
          · rw [hMinIffLe]
            intro k
            have hk_eq := hGeomBary w hw_sum1 k
            dsimp only at hk_eq
            have hd_nn : 0 ≤ r₂ * w (spcbVertV k) + (5 / 16) * w (spcbVertM k) + (1 / 4) * w (spcbVertI k) := by
              nlinarith [hw_nn (spcbVertV k), hw_nn (spcbVertM k), hw_nn (spcbVertI k)]
            dsimp only [u, R, S_V, S_M, S_I] at hk_eq ⊢
            linarith
        have hR_lo : 5 / 16 ≤ R := by dsimp [R]; rw [hSI_0]; nlinarith
        have hR_hi : R ≤ r₂ := by dsimp [R]; rw [hSI_0]; nlinarith
        have hu_in : u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) := by
          rw [hCollarIff, hμ_u]; constructor <;> linarith
        have hPr_eq : spcbPref u 4 = R := by rw [hPref4 u, hμ_u]; ring
        have hPdiff_u : ∀ k : Fin 4,
            spcbPref u k.succ - spcbPref u k.castSucc = r₂ * w (spcbVertV k) + (5 / 16) * w (spcbVertM k) := by
          intro k
          rw [hPrefDiff u k]
          have hk_eq := hGeomBary w hw_sum1 k
          dsimp only at hk_eq
          rw [hμ_u]
          rw [hc0 k] at hk_eq
          dsimp only [u, R, S_V, S_M, S_I] at hk_eq ⊢
          linarith
        obtain ⟨_, _, hRecV, hRecM⟩ := hLayerRecover (spcbPref u) (fun k => w (spcbVertV k))
          (fun k => w (spcbVertM k)) r₂ (5 / 16) m hr₂_pos (by norm_num)
          (fun k => hw_nn _) (fun k => hw_nn _) (hPref0 u) hPdiff_u
          (fun k hk => hw_zero_of_not _ hsub _ (hM_lt k hk))
          (fun k hk => hw_zero_of_not _ hsub _ (hV_gt k hk))
        have hC1_eq : max (0 : ℝ) (r₂ * (spcbPref u 4 - 5 / 16) / (r₂ - 5 / 16)) = r₂ * S_V := by
          rw [hPr_eq]
          have h1 : r₂ * (R - 5 / 16) / (r₂ - 5 / 16) = r₂ * S_V := by
            have hR_sub : R - 5 / 16 = (r₂ - 5 / 16) * S_V := by
              dsimp [R]; rw [hSI_0]; linarith
            rw [hR_sub, mul_left_comm, mul_div_cancel_left₀ _ hdiff_ne]
          rw [h1, max_eq_right (mul_nonneg (le_of_lt hr₂_pos) hSV_nn)]
        have hC2_eq : min (spcbPref u 4) (max (0 : ℝ) (5 * spcbPref u 4 - 5 / 4)) = spcbPref u 4 := by
          rw [hPr_eq, max_eq_right (by linarith), min_eq_left (by linarith)]
        refine ⟨hu_in, ?_⟩
        ext v
        rcases hFin12Cases v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [hPsiV, hC1_eq]; exact hRecV k
        · rw [hPsiM, hC1_eq, hC2_eq]
          rw [show (16 / 5 : ℝ) = (5 / 16 : ℝ)⁻¹ by norm_num]
          exact hRecM k
        · rw [hPsiI, hC2_eq, hc0 k]
          have hle : min (spcbPref u 4) (spcbPref u k.succ) - max (spcbPref u 4) (spcbPref u k.castSucc) ≤ 0 := by
            linarith [min_le_left (spcbPref u 4) (spcbPref u k.succ),
                      le_max_left (spcbPref u 4) (spcbPref u k.castSucc)]
          rw [max_eq_left hle, mul_zero]
      · rcases hStairMI_props j₀ m with ⟨hMj₀, hIj₀, hV_all, hI_lt, hM_gt⟩
        have ha0 : ∀ k : Fin 4, w (spcbVertV k) = 0 := fun k => hw_zero_of_not _ hsub _ (hV_all k)
        have hSV_0 : S_V = 0 := Finset.sum_eq_zero fun k _ => ha0 k
        have hSMI1 : S_M + S_I = 1 := by linarith
        have hμ_u : spcbBaryMin u = (1 - R) / 4 := by
          apply le_antisymm
          · have hj₀_eq := hGeomBary w hw_sum1 j₀
            dsimp only at hj₀_eq
            rw [ha0 j₀, hw_zero_of_not _ hsub _ hMj₀, hw_zero_of_not _ hsub _ hIj₀] at hj₀_eq
            have hle : spcbBaryMin u ≤ spcbBary4 u j₀ := (hMinIffLe u (spcbBaryMin u)).mp le_rfl j₀
            dsimp only [u, R, S_V, S_M, S_I] at hj₀_eq hle ⊢
            linarith
          · rw [hMinIffLe]
            intro k
            have hk_eq := hGeomBary w hw_sum1 k
            dsimp only at hk_eq
            have hd_nn : 0 ≤ r₂ * w (spcbVertV k) + (5 / 16) * w (spcbVertM k) + (1 / 4) * w (spcbVertI k) := by
              nlinarith [hw_nn (spcbVertV k), hw_nn (spcbVertM k), hw_nn (spcbVertI k)]
            dsimp only [u, R, S_V, S_M, S_I] at hk_eq ⊢
            linarith
        have hR_lo : 1 / 4 ≤ R := by dsimp [R]; rw [hSV_0]; linarith
        have hR_hi : R ≤ 5 / 16 := by dsimp [R]; rw [hSV_0]; linarith
        have hu_in : u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) := by
          rw [hCollarIff, hμ_u]; constructor <;> linarith
        have hPr_eq : spcbPref u 4 = R := by rw [hPref4 u, hμ_u]; ring
        have hPdiff_u : ∀ k : Fin 4,
            spcbPref u k.succ - spcbPref u k.castSucc = (5 / 16) * w (spcbVertM k) + (1 / 4) * w (spcbVertI k) := by
          intro k
          rw [hPrefDiff u k]
          have hk_eq := hGeomBary w hw_sum1 k
          dsimp only at hk_eq
          rw [hμ_u]
          rw [ha0 k] at hk_eq
          dsimp only [u, R, S_V, S_M, S_I] at hk_eq ⊢
          linarith
        obtain ⟨_, _, hRecM, hRecI⟩ := hLayerRecover (spcbPref u) (fun k => w (spcbVertM k))
          (fun k => w (spcbVertI k)) (5 / 16) (1 / 4) m (by norm_num) (by norm_num)
          (fun k => hw_nn _) (fun k => hw_nn _) (hPref0 u) hPdiff_u
          (fun k hk => hw_zero_of_not _ hsub _ (hI_lt k hk))
          (fun k hk => hw_zero_of_not _ hsub _ (hM_gt k hk))
        have hC1_eq : max (0 : ℝ) (r₂ * (spcbPref u 4 - 5 / 16) / (r₂ - 5 / 16)) = 0 := by
          rw [hPr_eq]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₂_pos) (by linarith)) (le_of_lt hdiff_pos))
        have hC2_eq : min (spcbPref u 4) (max (0 : ℝ) (5 * spcbPref u 4 - 5 / 4)) = (5 / 16) * S_M := by
          rw [hPr_eq]
          have h5R : 5 * R - 5 / 4 = (5 / 16) * S_M := by dsimp [R]; rw [hSV_0]; linarith
          rw [h5R, max_eq_right (by linarith), min_eq_right (by dsimp [R]; rw [hSV_0]; linarith)]
        refine ⟨hu_in, ?_⟩
        ext v
        rcases hFin12Cases v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [hPsiV, hC1_eq, ha0 k]
          have hle : min 0 (spcbPref u k.succ) - max 0 (spcbPref u k.castSucc) ≤ 0 := by
            linarith [min_le_left 0 (spcbPref u k.succ), le_max_left 0 (spcbPref u k.castSucc)]
          rw [max_eq_left hle, mul_zero]
        · rw [hPsiM, hC1_eq, hC2_eq]
          rw [show (16 / 5 : ℝ) = (5 / 16 : ℝ)⁻¹ by norm_num]
          exact hRecM k
        · rw [hPsiI, hC2_eq]
          rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
          exact hRecI k

    
    have hBdry14Iff : ∀ u : R3, u ∈ wtBdryHomTet (1 / 4) ↔ spcbBaryMin u = 3 / 16 := by
      intro u
      rw [wtBdryHomTet, Set.mem_diff, hClosedHomIff (1 / 4) (by norm_num),
          hOpenHomIff (1 / 4) (by norm_num), not_lt]
      constructor
      · rintro ⟨h1, h2⟩; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    have hInnerFaceProps : ∀ j₀ : Fin 4,
        (∀ k : Fin 4, spcbVertV k ∉ spcbInnerFace12 j₀) ∧
        (∀ k : Fin 4, spcbVertM k ∉ spcbInnerFace12 j₀) ∧
        spcbVertI j₀ ∉ spcbInnerFace12 j₀ ∧
        (∀ v : Fin 12, v ∉ spcbInnerFace12 j₀ →
          (∃ k : Fin 4, v = spcbVertV k) ∨ (∃ k : Fin 4, v = spcbVertM k) ∨ v = spcbVertI j₀) := by
      decide
    have hInnerImg : htcGeom12 r₂ '' spcbInnerBdryCarrier12 = wtBdryHomTet (1 / 4) := by
      ext u
      rw [hBdry14Iff]
      constructor
      · rintro ⟨z, ⟨j₀, hz⟩, rfl⟩
        rcases hz with ⟨hz_nn, hz_sum1, hz_supp⟩
        rcases hInnerFaceProps j₀ with ⟨hV_out, hM_out, hIj₀_out, _⟩
        have hSV0 : (∑ j : Fin 4, z (spcbVertV j)) = 0 :=
          Finset.sum_eq_zero fun j _ => hz_supp _ (hV_out j)
        have hSM0 : (∑ j : Fin 4, z (spcbVertM j)) = 0 :=
          Finset.sum_eq_zero fun j _ => hz_supp _ (hM_out j)
        have hSI1 : (∑ j : Fin 4, z (spcbVertI j)) = 1 := by
          have h := hSum12 z; linarith
        have hR14 : r₂ * (∑ j : Fin 4, z (spcbVertV j)) +
            (5 / 16) * (∑ j : Fin 4, z (spcbVertM j)) +
            (1 / 4) * (∑ j : Fin 4, z (spcbVertI j)) = 1 / 4 := by
          rw [hSV0, hSM0, hSI1]; ring
        apply le_antisymm
        · have hj₀_eq := hGeomBary z hz_sum1 j₀
          dsimp only at hj₀_eq
          rw [hR14, hz_supp _ (hV_out j₀), hz_supp _ (hM_out j₀), hz_supp _ hIj₀_out] at hj₀_eq
          have hle : spcbBaryMin (htcGeom12 r₂ z) ≤ spcbBary4 (htcGeom12 r₂ z) j₀ :=
            (hMinIffLe _ _).mp le_rfl j₀
          linarith
        · rw [hMinIffLe]
          intro k
          rw [hGeomBary z hz_sum1 k, hR14]
          have hd_nn : 0 ≤ r₂ * z (spcbVertV k) + (5 / 16) * z (spcbVertM k) + (1 / 4) * z (spcbVertI k) := by
            nlinarith [hz_nn (spcbVertV k), hz_nn (spcbVertM k), hz_nn (spcbVertI k)]
          linarith
      · intro hμ316
        have hu_col : u ∈ wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) := by
          rw [hCollarIff, hμ316]; constructor <;> linarith
        obtain ⟨hz_carr, hz_geom⟩ := hRightAndMapsPsi u hu_col
        rcases hz_carr with ⟨_, _, hz_nn, hz_sum1, _⟩
        obtain ⟨j₀, hj₀⟩ := hMinAchieved u
        refine ⟨htcPsi12 r₂ u, ⟨j₀, hz_nn, hz_sum1, ?_⟩, hz_geom⟩
        have hr14 : spcbPref u 4 = 1 / 4 := by rw [hPref4 u, hμ316]; ring
        have hC1_0 : max (0 : ℝ) (r₂ * (spcbPref u 4 - 5 / 16) / (r₂ - 5 / 16)) = 0 := by
          rw [hr14]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₂_pos) (by norm_num)) (le_of_lt hdiff_pos))
        have hC2_0 : min (spcbPref u 4) (max (0 : ℝ) (5 * spcbPref u 4 - 5 / 4)) = 0 := by
          rw [hr14]; norm_num
        intro v hv_not
        rcases (hInnerFaceProps j₀).2.2.2 v hv_not with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
        · rw [hPsiV, hC1_0]
          have hle : min 0 (spcbPref u k.succ) - max 0 (spcbPref u k.castSucc) ≤ 0 := by
            linarith [min_le_left 0 (spcbPref u k.succ), le_max_left 0 (spcbPref u k.castSucc)]
          rw [max_eq_left hle, mul_zero]
        · rw [hPsiM, hC1_0, hC2_0]
          have hle : min 0 (spcbPref u k.succ) - max 0 (spcbPref u k.castSucc) ≤ 0 := by
            linarith [min_le_left 0 (spcbPref u k.succ), le_max_left 0 (spcbPref u k.castSucc)]
          rw [max_eq_left hle, mul_zero]
        · rw [hPsiI, hC2_0]
          have hPj₀ : spcbPref u j₀.succ = spcbPref u j₀.castSucc := by
            linarith [hPrefDiff u j₀, hj₀]
          have hPk_nn : 0 ≤ spcbPref u j₀.castSucc := by
            rw [← hPref0 u]; exact hPrefMono u (Fin.zero_le _)
          have hPk_hi : spcbPref u j₀.succ ≤ spcbPref u 4 := hPrefMono u (Fin.le_last _)
          rw [min_eq_right hPk_hi, max_eq_right hPk_nn, hPj₀, sub_self, max_self, mul_zero]

    
    let H_slab : Fin 4 → Set R3 := fun j =>
      {u : R3 | (∀ i : Fin 4, (1 - r₂) / 4 ≤ spcbBary4 u i) ∧ spcbBary4 u j ≤ 3 / 16}
    have hBaryConvComb : ∀ (x y : R3) (a b : ℝ) (i : Fin 4),
        a + b = 1 → spcbBary4 (a • x + b • y) i = a * spcbBary4 x i + b * spcbBary4 y i := by
      intro x y a b i hab
      fin_cases i <;>
        simp [spcbBary4, PiLp.add_apply, PiLp.smul_apply]
      linarith
    have hConvSlab : ∀ j : Fin 4, Convex ℝ (H_slab j) := by
      intro j x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · rw [hBaryConvComb x y a b i hab]
        calc (1 - r₂) / 4 = (a + b) * ((1 - r₂) / 4) := by rw [hab, one_mul]
          _ = a * ((1 - r₂) / 4) + b * ((1 - r₂) / 4) := by ring
          _ ≤ a * spcbBary4 x i + b * spcbBary4 y i :=
              add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
                (mul_le_mul_of_nonneg_left (hy.1 i) hb)
      · rw [hBaryConvComb x y a b j hab]
        calc a * spcbBary4 x j + b * spcbBary4 y j
            ≤ a * (3 / 16) + b * (3 / 16) :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
                (mul_le_mul_of_nonneg_left hy.2 hb)
          _ = (a + b) * (3 / 16) := by ring
          _ = 3 / 16 := by rw [hab, one_mul]
    have hp3_mem : wtHomTetVert r₂ 3 ∈ H_slab 0 ∧ wtHomTetVert r₂ 3 ∈ H_slab 1 ∧
        wtHomTetVert r₂ 3 ∈ H_slab 2 := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; rw [hBaryHomVert]; split_ifs <;> linarith
      · rw [hBaryHomVert]; simp; linarith
      · intro i; rw [hBaryHomVert]; split_ifs <;> linarith
      · rw [hBaryHomVert]; simp; linarith
      · intro i; rw [hBaryHomVert]; split_ifs <;> linarith
      · rw [hBaryHomVert]; simp; linarith
    have hp0_mem : wtHomTetVert r₂ 0 ∈ H_slab 1 ∧ wtHomTetVert r₂ 0 ∈ H_slab 3 := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; rw [hBaryHomVert]; split_ifs <;> linarith
      · rw [hBaryHomVert]; simp; linarith
      · intro i; rw [hBaryHomVert]; split_ifs <;> linarith
      · rw [hBaryHomVert]; simp; linarith
    have hPre01 : IsPreconnected (H_slab 0 ∪ H_slab 1) :=
      (hConvSlab 0).isPreconnected.union (wtHomTetVert r₂ 3) hp3_mem.1 hp3_mem.2.1
        (hConvSlab 1).isPreconnected
    have hPre012 : IsPreconnected ((H_slab 0 ∪ H_slab 1) ∪ H_slab 2) :=
      hPre01.union (wtHomTetVert r₂ 3) (Or.inl hp3_mem.1) hp3_mem.2.2
        (hConvSlab 2).isPreconnected
    have hPre0123 : IsPreconnected (((H_slab 0 ∪ H_slab 1) ∪ H_slab 2) ∪ H_slab 3) :=
      hPre012.union (wtHomTetVert r₂ 0) (Or.inl (Or.inr hp0_mem.1)) hp0_mem.2
        (hConvSlab 3).isPreconnected
    have hUnionSlabs : wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) =
        (((H_slab 0 ∪ H_slab 1) ∪ H_slab 2) ∪ H_slab 3) := by
      ext u
      rw [hCollarIff, hMinIffLe]
      simp only [H_slab, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hall, hmin_le⟩
        obtain ⟨j₀, hj₀⟩ := hMinAchieved u
        have hj₀_le : spcbBary4 u j₀ ≤ 3 / 16 := by linarith
        fin_cases j₀
        · left; left; left; exact ⟨hall, hj₀_le⟩
        · left; left; right; exact ⟨hall, hj₀_le⟩
        · left; right; exact ⟨hall, hj₀_le⟩
        · right; exact ⟨hall, hj₀_le⟩
      · have hFromSlab : ∀ j : Fin 4, u ∈ H_slab j →
            (∀ k : Fin 4, (1 - r₂) / 4 ≤ spcbBary4 u k) ∧ spcbBaryMin u ≤ 3 / 16 := by
          rintro j ⟨hall, hj⟩
          exact ⟨hall, le_trans ((hMinIffLe u (spcbBaryMin u)).mp le_rfl j) hj⟩
        rintro (((h0 | h1) | h2) | h3)
        · exact hFromSlab 0 h0
        · exact hFromSlab 1 h1
        · exact hFromSlab 2 h2
        · exact hFromSlab 3 h3
    have hPreCollar : IsPreconnected (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) := by
      rw [hUnionSlabs]; exact hPre0123

    
    let T_in : Set R3 :=
      {u : R3 | 3 / 16 ≤ u 0 ∧ 3 / 16 ≤ u 1 ∧ u 0 + u 1 ≤ 5 / 8 ∧ u 2 = 3 / 16}
    let L_m : R3 →ₗ[ℝ] (Fin 12 → ℝ) :=
      { toFun := fun u v =>
          if v = 8 then -4 * u 0 - 4 * u 1
          else if v = 9 then 4 * u 0
          else if v = 10 then 4 * u 1
          else 0
        map_add' := fun x y => by
          ext v; simp only [Pi.add_apply, PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun r x => by
          ext v; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    let c_m : Fin 12 → ℝ := fun v =>
      if v = 8 then 5 / 2
      else if v = 9 then -(3 / 4 : ℝ)
      else if v = 10 then -(3 / 4 : ℝ)
      else 0
    let A_m_col : R3 →ᵃ[ℝ] (Fin 12 → ℝ) := L_m.toAffineMap + AffineMap.const ℝ R3 c_m
    have hAm_apply : ∀ (u : R3) (v : Fin 12),
        A_m_col u v = L_m u v + c_m v := fun _ _ => rfl
    have hV_coords : ∀ c : Fin 3,
        wtInnerTetVert 0 c = 3 / 16 ∧
        wtInnerTetVert 1 c = (if c = 0 then 7 / 16 else 3 / 16) ∧
        wtInnerTetVert 2 c = (if c = 1 then 7 / 16 else 3 / 16) := by
      intro c
      fin_cases c <;>
        simp [wtInnerTetVert, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;> norm_num
    have hF3_eq : spcbInnerFace12 3 = ({8, 9, 10} : Finset (Fin 12)) := by decide
    have hAm_on_Tin : ∀ u ∈ T_in,
        A_m_col u ∈ zhSimplexCarrier 12 (spcbInnerFace12 3) ∧
        htcGeom12 r₂ (A_m_col u) = u ∧
        u = A_m_col u 8 • wtInnerTetVert 0 + A_m_col u 9 • wtInnerTetVert 1 +
            A_m_col u 10 • wtInnerTetVert 2 := by
      rintro u ⟨hu0, hu1, hu01, hu2⟩
      have hw_nn : ∀ v : Fin 12, 0 ≤ A_m_col u v := by
        intro v
        rw [hAm_apply]
        dsimp [L_m, c_m]
        by_cases h8 : v = 8
        · simp [h8]; linarith
        · by_cases h9 : v = 9
          · simp [h9]; linarith
          · by_cases h10 : v = 10
            · simp [h10]; linarith
            · simp [h8, h9, h10]
      have hw_supp : ∀ v : Fin 12, v ∉ spcbInnerFace12 3 → A_m_col u v = 0 := by
        rw [hF3_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        rw [hAm_apply]
        dsimp [L_m, c_m]
        simp [hv.1, hv.2.1, hv.2.2]
      have hw_sum1 : (∑ v : Fin 12, A_m_col u v) = 1 := by
        rw [hSum12Expand]
        simp only [hAm_apply]
        dsimp [L_m, c_m]
        norm_num
        ring
      have hCombEq : u = A_m_col u 8 • wtInnerTetVert 0 + A_m_col u 9 • wtInnerTetVert 1 +
          A_m_col u 10 • wtInnerTetVert 2 := by
        ext c
        have h8val : A_m_col u 8 = -4 * u 0 - 4 * u 1 + 5 / 2 := rfl
        have h9val : A_m_col u 9 = 4 * u 0 - 3 / 4 := by
          change L_m u 9 + c_m 9 = _; dsimp [L_m, c_m]; norm_num; ring
        have h10val : A_m_col u 10 = 4 * u 1 - 3 / 4 := by
          change L_m u 10 + c_m 10 = _; dsimp [L_m, c_m]; norm_num; ring
        rcases hV_coords c with ⟨hc0, hc1, hc2⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1, hc2, h8val, h9val, h10val]
        fin_cases c
        · simp; ring
        · simp; ring
        · simp [hu2]; ring
      have hGeomEq : htcGeom12 r₂ (A_m_col u) = u := by
        ext c
        rw [hGeomCoord, hSum12]
        have hSV0 : (∑ k : Fin 4, A_m_col u (spcbVertV k) * htcPos12 r₂ (spcbVertV k) c) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk : spcbVertV k ∉ spcbInnerFace12 3 := (hInnerFaceProps 3).1 k
          rw [hw_supp _ hk, zero_mul]
        have hSM0 : (∑ k : Fin 4, A_m_col u (spcbVertM k) * htcPos12 r₂ (spcbVertM k) c) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk : spcbVertM k ∉ spcbInnerFace12 3 := (hInnerFaceProps 3).2.1 k
          rw [hw_supp _ hk, zero_mul]
        have hI3 : A_m_col u (spcbVertI 3) = 0 := hw_supp _ (hInnerFaceProps 3).2.2.1
        rw [hSV0, hSM0, zero_add, zero_add, Fin.sum_univ_four, hI3, zero_mul, add_zero]
        have hPosI_inner : ∀ j : Fin 4, htcPos12 r₂ (spcbVertI j) = wtInnerTetVert j := by
          intro j; fin_cases j <;> simp [htcPos12, spcbVertI]
        rw [hPosI_inner 0, hPosI_inner 1, hPosI_inner 2]
        have h8eq : spcbVertI 0 = (8 : Fin 12) := rfl
        have h9eq : spcbVertI 1 = (9 : Fin 12) := rfl
        have h10eq : spcbVertI 2 = (10 : Fin 12) := rfl
        rw [h8eq, h9eq, h10eq]
        have hRhs := congrArg (fun x : R3 => x c) hCombEq
        simpa [PiLp.add_apply, PiLp.smul_apply] using hRhs.symm
      exact ⟨⟨hw_nn, hw_sum1, hw_supp⟩, hGeomEq, hCombEq⟩

    have hConvTin : Convex ℝ T_in := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hx1, hx01, hx2⟩
      rcases hy with ⟨hy0, hy1, hy01, hy2⟩
      simp only [T_in, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · rw [hx2, hy2]; linear_combination (3 / 16 : ℝ) * hab
    have hHullEqTin : convexHull ℝ ({wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} : Set R3) = T_in := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ hConvTin
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · rcases hV_coords 0 with ⟨h0, _, _⟩
          rcases hV_coords 1 with ⟨h1, _, _⟩
          rcases hV_coords 2 with ⟨h2, _, _⟩
          exact ⟨by linarith, by linarith, by linarith, h2⟩
        · rcases hV_coords 0 with ⟨_, h0, _⟩
          rcases hV_coords 1 with ⟨_, h1, _⟩
          rcases hV_coords 2 with ⟨_, h2, _⟩
          simp at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith, h2⟩
        · rcases hV_coords 0 with ⟨_, _, h0⟩
          rcases hV_coords 1 with ⟨_, _, h1⟩
          rcases hV_coords 2 with ⟨_, _, h2⟩
          simp at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith, h2⟩
      · intro u hu
        obtain ⟨hAm_mem, _, hComb⟩ := hAm_on_Tin u hu
        set b0 := A_m_col u 8
        set b1 := A_m_col u 9
        set b2 := A_m_col u 10
        have hb0 : 0 ≤ b0 := hAm_mem.1 8
        have hb1 : 0 ≤ b1 := hAm_mem.1 9
        have hb2 : 0 ≤ b2 := hAm_mem.1 10
        have hbsum : b0 + b1 + b2 = 1 := by
          have hsum := hAm_mem.2.1
          rw [hSum12Expand] at hsum
          have h0 := hAm_mem.2.2 0 (by decide); have h1 := hAm_mem.2.2 1 (by decide)
          have h2 := hAm_mem.2.2 2 (by decide); have h3 := hAm_mem.2.2 3 (by decide)
          have h4 := hAm_mem.2.2 4 (by decide); have h5 := hAm_mem.2.2 5 (by decide)
          have h6 := hAm_mem.2.2 6 (by decide); have h7 := hAm_mem.2.2 7 (by decide)
          have h11 := hAm_mem.2.2 11 (by decide)
          dsimp only [b0, b1, b2]
          linarith
        let S3 : Set R3 := {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2}
        have hV0 : wtInnerTetVert 0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
        have hV1 : wtInnerTetVert 1 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
        have hV2 : wtInnerTetVert 2 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
        rw [hComb]
        by_cases hb01 : b0 + b1 = 0
        · have hb0_0 : b0 = 0 := by linarith
          have hb1_0 : b1 = 0 := by linarith
          have hb2_1 : b2 = 1 := by linarith
          simpa [hb0_0, hb1_0, hb2_1] using hV2
        · have hb01_pos : 0 < b0 + b1 := lt_of_le_of_ne (by linarith) (Ne.symm hb01)
          have hq_mem : ((b0 / (b0 + b1)) • wtInnerTetVert 0 + (b1 / (b0 + b1)) • wtInnerTetVert 1) ∈
              convexHull ℝ S3 :=
            (convex_convexHull ℝ S3) hV0 hV1
              (div_nonneg hb0 (le_of_lt hb01_pos)) (div_nonneg hb1 (le_of_lt hb01_pos))
              (by field_simp [hb01])
          have hEqU : b0 • wtInnerTetVert 0 + b1 • wtInnerTetVert 1 + b2 • wtInnerTetVert 2 =
              (b0 + b1) • ((b0 / (b0 + b1)) • wtInnerTetVert 0 + (b1 / (b0 + b1)) • wtInnerTetVert 1) +
                b2 • wtInnerTetVert 2 := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hb01, mul_div_cancel₀ _ hb01]
          rw [hEqU]
          exact (convex_convexHull ℝ S3) hq_mem hV2 (by linarith) hb2 (by linarith)

    have hF3Img : htcGeom12 r₂ '' zhSimplexCarrier 12 (spcbInnerFace12 3) =
        convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
      rw [hHullEqTin]
      ext u
      constructor
      · rintro ⟨w, ⟨hw_nn, hw_sum1, hw_supp⟩, rfl⟩
        have hGeomF3 : ∀ c : Fin 3,
            htcGeom12 r₂ w c = w 8 * wtInnerTetVert 0 c + w 9 * wtInnerTetVert 1 c +
              w 10 * wtInnerTetVert 2 c := by
          intro c
          rw [hGeomCoord, hSum12]
          have hSV0 : (∑ k : Fin 4, w (spcbVertV k) * htcPos12 r₂ (spcbVertV k) c) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hw_supp _ ((hInnerFaceProps 3).1 k), zero_mul]
          have hSM0 : (∑ k : Fin 4, w (spcbVertM k) * htcPos12 r₂ (spcbVertM k) c) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hw_supp _ ((hInnerFaceProps 3).2.1 k), zero_mul]
          have hI3 : w (spcbVertI 3) = 0 := hw_supp _ (hInnerFaceProps 3).2.2.1
          rw [hSV0, hSM0, zero_add, zero_add, Fin.sum_univ_four, hI3, zero_mul, add_zero]
          have hPosI_inner : ∀ j : Fin 4, htcPos12 r₂ (spcbVertI j) = wtInnerTetVert j := by
            intro j; fin_cases j <;> simp [htcPos12, spcbVertI]
          rw [hPosI_inner 0, hPosI_inner 1, hPosI_inner 2]
          rfl
        have hw8910 : w 8 + w 9 + w 10 = 1 := by
          rw [hSum12Expand] at hw_sum1
          have h0 := hw_supp 0 (by decide); have h1 := hw_supp 1 (by decide)
          have h2 := hw_supp 2 (by decide); have h3 := hw_supp 3 (by decide)
          have h4 := hw_supp 4 (by decide); have h5 := hw_supp 5 (by decide)
          have h6 := hw_supp 6 (by decide); have h7 := hw_supp 7 (by decide)
          have h11 := hw_supp 11 (by decide)
          linarith
        rcases hV_coords 0 with ⟨h00, h10, h20⟩
        rcases hV_coords 1 with ⟨h01, h11, h21⟩
        rcases hV_coords 2 with ⟨h02, h12, h22⟩
        simp at h10 h20 h11 h21 h12 h22
        have hc0 := hGeomF3 0; rw [h00, h10, h20] at hc0
        have hc1 := hGeomF3 1; rw [h01, h11, h21] at hc1
        have hc2 := hGeomF3 2; rw [h02, h12, h22] at hc2
        have hw8 := hw_nn 8; have hw9 := hw_nn 9; have hw10 := hw_nn 10
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro hu
        obtain ⟨hAm_mem, hAm_geom, _⟩ := hAm_on_Tin u hu
        exact ⟨A_m_col u, hAm_mem, hAm_geom⟩

    refine ⟨hContPsi,
      fun w hw => (hMapsGeomAndLeftInv w hw).1,
      fun u hu => (hRightAndMapsPsi u hu).1,
      fun w hw => (hMapsGeomAndLeftInv w hw).2,
      fun u hu => (hRightAndMapsPsi u hu).2,
      hInnerImg,
      hPreCollar,
      hF3Img,
      ⟨A_m_col, fun u hu => ?_⟩⟩
    rw [hHullEqTin] at hu
    exact ⟨(hAm_on_Tin u hu).1, (hAm_on_Tin u hu).2.1⟩

  
  
  
  obtain ⟨hFC1, hClosedOuter, hClosedInner, hDisjCarriers, hBdryCarrierUnion,
    hIsBdryIn3, hSubIn3, hInjV, hInjM, hDisjVM, hPatFwd, hPatRev⟩ := hPart1
  obtain ⟨hContPsi, hMapsGeom, hMapsPsi, hLeftInv, hRightInv,
    hInnerImg, hPreconnCollar, hIn3Img, hSec⟩ := hPart23

  have ht₀_card4 : (zhTetFinset t₀).card = 4 := hW₁₁.2.2.1 t₀ ht₀
  let ι_col := htcEmbedCol W₁₁.n t₀ r₂
  let psi := htcPsi12 r₂

  have hCarrierEqPsiImg :
      htcModelMan12.carrier = psi '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) := by
    ext w
    constructor
    · intro hw
      exact ⟨htcGeom12 r₂ w, hMapsGeom hw, hLeftInv w hw⟩
    · rintro ⟨u, hu, rfl⟩
      exact hMapsPsi hu
  have hPreconnCarrier : IsPreconnected htcModelMan12.carrier := by
    rw [hCarrierEqPsiImg]
    exact hPreconnCollar.image psi hContPsi.continuousOn

  have hGeomCoord : ∀ (w : Fin 12 → ℝ) (i : Fin 3),
      (htcGeom12 r₂ w) i = ∑ v : Fin 12, w v * (htcPos12 r₂ v) i := by
    intro w i
    have hFinSum : ∀ s : Finset (Fin 12),
        (∑ v ∈ s, w v • htcPos12 r₂ v) i = ∑ v ∈ s, w v * (htcPos12 r₂ v) i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
    exact hFinSum Finset.univ

  have hFactorEmbed : ∀ w : Fin 12 → ℝ, (∑ v : Fin 12, w v) = 1 →
      ι_col w = zhStdTetEmbed W₁₁.n t₀ (htcGeom12 r₂ w) := by
    intro w hw1
    ext x
    let E0 : ℝ := (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) x
    let E1 : ℝ := (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) x
    let E2 : ℝ := (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) x
    let E3 : ℝ := (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) x
    have hEmbedEval : ∀ u : R3,
        (zhStdTetEmbed W₁₁.n t₀ u) x =
          (1 - u 0 - u 1 - u 2) * E0 + u 0 * E1 + u 1 * E2 + u 2 * E3 := fun _ => rfl
    change (∑ v : Fin 12, w v • zhStdTetEmbed W₁₁.n t₀ (htcPos12 r₂ v)) x =
      (zhStdTetEmbed W₁₁.n t₀ (htcGeom12 r₂ w)) x
    rw [Finset.sum_apply, hEmbedEval]
    simp only [Pi.smul_apply, smul_eq_mul, hEmbedEval, hGeomCoord]
    simp only [mul_add, mul_sub, mul_one, one_mul, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc]
    rw [hw1, one_mul]

  have hImageFactor : ∀ S : Set (Fin 12 → ℝ),
      (∀ w ∈ S, (∑ v : Fin 12, w v) = 1) →
      ι_col '' S = zhStdTetEmbed W₁₁.n t₀ '' (htcGeom12 r₂ '' S) := by
    intro S hS1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hwS, rfl⟩
      exact ⟨htcGeom12 r₂ w, ⟨w, hwS, rfl⟩, (hFactorEmbed w (hS1 w hwS)).symm⟩
    · rintro ⟨u, ⟨w, hwS, rfl⟩, rfl⟩
      exact ⟨w, hwS, hFactorEmbed w (hS1 w hwS)⟩

  have hCardLe3 : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (by simp))))

  have ht₀_01 : t₀.1 ≠ t₀.2.1 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega
  have ht₀_02 : t₀.1 ≠ t₀.2.2.1 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega
  have ht₀_03 : t₀.1 ≠ t₀.2.2.2 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.2.1 t₀.2.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega
  have ht₀_12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.1 t₀.2.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega
  have ht₀_13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.1 t₀.2.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega
  have ht₀_23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h
    have heq : zhTetFinset t₀ = {t₀.1, t₀.2.1, t₀.2.2.2} := by
      ext z; simp [zhTetFinset, h]
    have hle := hCardLe3 t₀.1 t₀.2.1 t₀.2.2.2
    rw [← heq, ht₀_card4] at hle; omega

  have hReadoutLeftInv : ∀ u : R3, fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    ext i
    fin_cases i <;>
      simp [fc1scTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        Pi.single_eq_same,
        Pi.single_eq_of_ne ht₀_01, Pi.single_eq_of_ne ht₀_01.symm,
        Pi.single_eq_of_ne ht₀_02, Pi.single_eq_of_ne ht₀_02.symm,
        Pi.single_eq_of_ne ht₀_03, Pi.single_eq_of_ne ht₀_03.symm,
        Pi.single_eq_of_ne ht₀_12, Pi.single_eq_of_ne ht₀_12.symm,
        Pi.single_eq_of_ne ht₀_13, Pi.single_eq_of_ne ht₀_13.symm,
        Pi.single_eq_of_ne ht₀_23, Pi.single_eq_of_ne ht₀_23.symm]

  have hCarrierSum1 : ∀ w ∈ htcModelMan12.carrier, (∑ v : Fin 12, w v) = 1 := by
    rintro w ⟨_, _, _, hw1, _⟩; exact hw1

  have hInjCol : Set.InjOn ι_col htcModelMan12.carrier := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hFactorEmbed w₁ (hCarrierSum1 w₁ hw₁), hFactorEmbed w₂ (hCarrierSum1 w₂ hw₂)] at heq
    have hgeom : htcGeom12 r₂ w₁ = htcGeom12 r₂ w₂ := by
      simpa only [hReadoutLeftInv] using congrArg (fc1scTetReadout t₀) heq
    rw [← hLeftInv w₁ hw₁, ← hLeftInv w₂ hw₂, hgeom]

  have hGeomCarrierImg :
      htcGeom12 r₂ '' htcModelMan12.carrier = wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4) := by
    ext u
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hMapsGeom hw
    · intro hu; exact ⟨psi u, hMapsPsi hu, hRightInv u hu⟩

  have hImgCarrier : ι_col '' htcModelMan12.carrier =
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) := by
    rw [hImageFactor htcModelMan12.carrier hCarrierSum1, hGeomCarrierImg]

  have hImgInner : ι_col '' spcbInnerBdryCarrier12 =
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    rw [hImageFactor spcbInnerBdryCarrier12 (by rintro z ⟨_, _, hz1, _⟩; exact hz1), hInnerImg]

  have hImgIn3 : ι_col '' zhSimplexCarrier 12 (spcbInnerFace12 3) =
      zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
        {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    rw [hImageFactor (zhSimplexCarrier 12 (spcbInnerFace12 3)) (fun _ hw => hw.2.1), hIn3Img]

  have hColSingle : ∀ v : Fin 12,
      ι_col (Pi.single v 1) = zhStdTetEmbed W₁₁.n t₀ (htcPos12 r₂ v) := by
    intro v
    change ∑ x : Fin 12, ((Pi.single v (1 : ℝ) : Fin 12 → ℝ) x) •
      zhStdTetEmbed W₁₁.n t₀ (htcPos12 r₂ x) = _
    rw [Finset.sum_eq_single v
      (fun b _ hbv => by rw [Pi.single_eq_of_ne hbv, zero_smul])
      (fun hv => False.elim (hv (Finset.mem_univ v))),
      Pi.single_eq_same, one_smul]

  have hPosV : ∀ j : Fin 4, htcPos12 r₂ (spcbVertV j) = wtHomTetVert r₂ j := by
    intro j; fin_cases j <;> simp [htcPos12, spcbVertV]
  have hPosM : ∀ j : Fin 4, htcPos12 r₂ (spcbVertM j) = wtHomTetVert (5 / 16) j := by
    intro j; fin_cases j <;> simp [htcPos12, spcbVertM]

  have hInnerShell12 : wtHasInnerShell12 W₁₁ htcModelMan12 t₀ ι_col htcOuterBdryCarrier12
      (5 / 16) r₂ spcbVertV spcbVertM := by
    refine ⟨hInjV, hInjM, hDisjVM,
      fun j => by rw [hColSingle, hPosV],
      fun j => by rw [hColSingle, hPosM],
      rfl, hPatFwd, hPatRev⟩

  obtain ⟨A_m, hAm⟩ := hSec
  have hSecCol : ∃ A_m_col : R3 →ᵃ[ℝ] (Fin 12 → ℝ),
      ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
        A_m_col u ∈ zhSimplexCarrier 12 (spcbInnerFace12 3) ∧
        ι_col (A_m_col u) = zhStdTetEmbed W₁₁.n t₀ u := by
    refine ⟨A_m, fun u hu => ?_⟩
    obtain ⟨hAm_mem, hAm_geom⟩ := hAm u hu
    exact ⟨hAm_mem, by rw [hFactorEmbed (A_m u) hAm_mem.2.1, hAm_geom]⟩

  exact ⟨htcModelMan12, ι_col, htcOuterBdryCarrier12, spcbInnerBdryCarrier12,
    spcbInnerFace12 3, spcbVertV, spcbVertM,
    hFC1, hPreconnCarrier, hInjCol, hImgCarrier, hClosedOuter, hClosedInner,
    hDisjCarriers, hBdryCarrierUnion, hImgInner, hInnerShell12,
    hIsBdryIn3, hSubIn3, hImgIn3, hSecCol⟩


theorem zh_linear_star_man3_to_orientable_pl : (∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
      0 < δ →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (K.closedStar v) →
      (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
      ((closedCube3 δ ⊆ L_v '' K.closedStar v →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
       ((L_v '' K.closedStar v ⊆ {x : R3 | 0 ≤ x 2} ∧
         {x : R3 | x ∈ closedCube3 δ ∧ 0 ≤ x 2} ⊆ L_v '' K.closedStar v ∧
         K.closedStar v ∩ K.bdryCarrier = {w ∈ K.closedStar v | (L_v w) 2 = 0}) →
        ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (K.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ K.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
          Set.MapsTo φ_v (K.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
          (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ K.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}))) →
    ∀ (K : ZHCombMan3)
      (isBdryV : Fin K.n → Prop)
      (B_set : Set (Fin K.n → ℝ))
      (L_star : Fin K.n → ((Fin K.n → ℝ) →ₗ[ℝ] R3)),
      IsOMFGMan3Core K →
      IsOMFGLinearStarSys K isBdryV B_set L_star →
      IsZHOrientablePLMan3 K ∧ K.bdryCarrier = B_set :=
by
  classical
  intro hStarCharts K isBdryV B_set L_star hCore hSys

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hSumR3Coord : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → R3) (k : Fin 3),
      (∑ u ∈ s, g u) k = ∑ u ∈ s, (g u) k := by
    intro α _ s g k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

  have hExpandOn : ∀ {m : ℕ} (s : Finset (Fin m)) (w : Fin m → ℝ),
      (∀ i : Fin m, i ∉ s → w i = 0) →
      w = ∑ u ∈ s, w u • Pi.single u (1 : ℝ) := by
    intro m s w hsupp
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · simp
      · intro u _ hne
        have hne' : j ≠ u := Ne.symm hne
        simp [Pi.single_apply, hne']
      · intro hns; exact False.elim (hns hj)
    · rw [hsupp j hj]
      refine (Finset.sum_eq_zero (fun u hu => ?_)).symm
      have hne : j ≠ u := fun h => hj (h ▸ hu)
      simp [Pi.single_apply, hne]

  have hMapExpandOn : ∀ {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] R3) (s : Finset (Fin m)) (w : Fin m → ℝ),
      (∀ i : Fin m, i ∉ s → w i = 0) →
      L w = ∑ u ∈ s, w u • L (Pi.single u (1 : ℝ)) := by
    intro m L s w hsupp
    calc L w = L (∑ u ∈ s, w u • Pi.single u (1 : ℝ)) := congrArg L (hExpandOn s w hsupp)
      _ = ∑ u ∈ s, L (w u • Pi.single u (1 : ℝ)) := map_sum L _ _
      _ = ∑ u ∈ s, w u • L (Pi.single u (1 : ℝ)) :=
          Finset.sum_congr rfl (fun u _ => map_smul L (w u) _)

  have hSingleNonneg : ∀ {m : ℕ} (x i : Fin m),
      0 ≤ (Pi.single x (1 : ℝ) : Fin m → ℝ) i := by
    intro m x i; by_cases h : i = x <;> simp [h]

  have hSingleSum : ∀ {m : ℕ} (x : Fin m),
      ∑ i : Fin m, (Pi.single x (1 : ℝ) : Fin m → ℝ) i = 1 :=
    fun _ => by simp

  have hSingleMemSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {u : Fin m},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s u hu
    refine ⟨fun i => hSingleNonneg u i, hSingleSum u, fun i hi => ?_⟩
    have hne : i ≠ u := fun h => hi (h ▸ hu)
    simp [Pi.single_apply, hne]

  have hSimpMono : ∀ {m : ℕ} {s₁ s₂ : Finset (Fin m)},
      s₁ ⊆ s₂ → zhSimplexCarrier m s₁ ⊆ zhSimplexCarrier m s₂ := by
    intro m s₁ s₂ hsub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun i hi => hws i (fun his => hi (hsub his))⟩

  have hComb3MemSimp : ∀ {m : ℕ} (a₀ a₁ a₂ : Fin m) (l₀ l₁ l₂ : ℝ),
      0 ≤ l₀ → 0 ≤ l₁ → 0 ≤ l₂ → l₀ + l₁ + l₂ = 1 →
      l₀ • Pi.single a₀ (1 : ℝ) + l₁ • Pi.single a₁ (1 : ℝ) +
        l₂ • Pi.single a₂ (1 : ℝ) ∈ zhSimplexCarrier m {a₀, a₁, a₂} := by
    intro m a₀ a₁ a₂ l₀ l₁ l₂ hl₀ hl₁ hl₂ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hSingleNonneg a₀ i, hSingleNonneg a₁ i, hSingleNonneg a₂ i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum]
      linarith
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hn0, hn1, hn2⟩
      simp [Pi.single_apply, hn0, hn1, hn2]

  have hComb4MemSimp : ∀ {m : ℕ} (a₀ a₁ a₂ a₃ : Fin m) (l₀ l₁ l₂ l₃ : ℝ),
      0 ≤ l₀ → 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ → l₀ + l₁ + l₂ + l₃ = 1 →
      l₀ • Pi.single a₀ (1 : ℝ) + l₁ • Pi.single a₁ (1 : ℝ) +
        l₂ • Pi.single a₂ (1 : ℝ) + l₃ • Pi.single a₃ (1 : ℝ) ∈
          zhSimplexCarrier m {a₀, a₁, a₂, a₃} := by
    intro m a₀ a₁ a₂ a₃ l₀ l₁ l₂ l₃ hl₀ hl₁ hl₂ hl₃ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hSingleNonneg a₀ i, hSingleNonneg a₁ i, hSingleNonneg a₂ i, hSingleNonneg a₃ i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum]
      linarith
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hn0, hn1, hn2, hn3⟩
      simp [Pi.single_apply, hn0, hn1, hn2, hn3]

  have hComp_simp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    let f_i : Fin m → (Fin m → ℝ) → ℝ := fun i w => w i
    have hf_cont : ∀ i : Fin m, Continuous (f_i i) := continuous_apply
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEqS : zhSimplexCarrier m s =
        (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ f_i i w}) ∩
        ({w : Fin m → ℝ | ∑ i : Fin m, f_i i w = 1} ∩
          (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → f_i i w = 0})) := by
      ext w; simp [zhSimplexCarrier, f_i]
    refine IsCompact.of_isClosed_subset hK ?_ ?_
    · rw [hEqS]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (hf_cont i)).inter ?_
      refine (isClosed_eq (continuous_finset_sum _ fun i _ => hf_cont i) continuous_const).inter ?_
      exact isClosed_iInter fun i =>
        isClosed_imp isOpen_const (isClosed_eq (hf_cont i) continuous_const)
    · rintro w ⟨hw0, hw1, _⟩ i _
      refine ⟨hw0 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith

  have hConv_simp : ∀ (m : ℕ) (s : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m s) := by
    rintro m s x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab
    refine ⟨fun i => by dsimp; nlinarith [hx0 i, hy0 i], ?_, fun i hi => by
      dsimp; rw [hxs i hi, hys i hi]; ring⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1, hy1]
    linarith

  have hCard3Le : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_of_eq (Finset.card_singleton z)))))

  have hDistinct4 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro m q hcard
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega

  have hDecomp3 : ∀ U V R : R3,
      let N := crossR3 U V
      let S : ℝ := N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2
      S • R = det3Vec U V R • N + det3Vec R V N • U + det3Vec U R N • V := by
    intro U V R
    ext i
    fin_cases i <;>
      simp [crossR3, det3Vec, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
      ring

  
  
  
  have hSimpDetNeZero : ∀ (n : ℕ) (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      Set.InjOn L (zhSimplexCarrier n (zhTetFinset t)) →
      pkstTetDetL L t ≠ 0 := by
    intro n L t hcard hInj hDet0
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t hcard
    let P₀ : R3 := L (Pi.single t.1 1)
    let P₁ : R3 := L (Pi.single t.2.1 1)
    let P₂ : R3 := L (Pi.single t.2.2.1 1)
    let P₃ : R3 := L (Pi.single t.2.2.2 1)
    let U₁ : R3 := P₁ - P₀
    let U₂ : R3 := P₂ - P₀
    let U₃ : R3 := P₃ - P₀
    have hDetU : det3Vec U₁ U₂ U₃ = 0 := hDet0
    let N : R3 := crossR3 U₁ U₂
    let S : ℝ := N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2
    let Q : ℝ := U₁ 0 ^ 2 + U₁ 1 ^ 2 + U₁ 2 ^ 2
    have hLinDep : ∃ c₁ c₂ c₃ : ℝ,
        (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • U₁ + c₂ • U₂ + c₃ • U₃ = 0 := by
      have hS_nn : 0 ≤ S := by dsimp [S]; positivity
      rcases lt_or_eq_of_le hS_nn with hS_pos | hS_zero
      · refine ⟨det3Vec U₃ U₂ N, det3Vec U₁ U₃ N, -S,
          Or.inr (Or.inr (neg_ne_zero.mpr (ne_of_gt hS_pos))), ?_⟩
        have hDec := hDecomp3 U₁ U₂ U₃
        dsimp only at hDec
        change S • U₃ = det3Vec U₁ U₂ U₃ • N + det3Vec U₃ U₂ N • U₁ + det3Vec U₁ U₃ N • U₂ at hDec
        rw [hDetU, zero_smul, zero_add] at hDec
        ext i
        have hDec_i := congrArg (fun x : R3 => x i) hDec
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hDec_i ⊢
        linarith
      · have hN0 : N 0 = 0 := by dsimp [S] at hS_zero; nlinarith
        have hN1 : N 1 = 0 := by dsimp [S] at hS_zero; nlinarith
        have hN2 : N 2 = 0 := by dsimp [S] at hS_zero; nlinarith
        have hCr0 : U₁ 1 * U₂ 2 - U₁ 2 * U₂ 1 = 0 := by
          simpa [N, crossR3, BraidClosure.mkR3] using hN0
        have hCr1 : U₁ 2 * U₂ 0 - U₁ 0 * U₂ 2 = 0 := by
          simpa [N, crossR3, BraidClosure.mkR3] using hN1
        have hCr2 : U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0 = 0 := by
          simpa [N, crossR3, BraidClosure.mkR3] using hN2
        have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
        rcases lt_or_eq_of_le hQ_nn with hQ_pos | hQ_zero
        · let D : ℝ := U₁ 0 * U₂ 0 + U₁ 1 * U₂ 1 + U₁ 2 * U₂ 2
          refine ⟨-D, Q, 0, Or.inr (Or.inl (ne_of_gt hQ_pos)), ?_⟩
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            have hId : -D * U₁ 0 + Q * U₂ 0 + 0 * U₃ 0 =
                - U₁ 1 * (U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0) +
                  U₁ 2 * (U₁ 2 * U₂ 0 - U₁ 0 * U₂ 2) := by
              dsimp [D, Q]; ring
            rw [hId, hCr2, hCr1]; ring
          · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            have hId : -D * U₁ 1 + Q * U₂ 1 + 0 * U₃ 1 =
                U₁ 0 * (U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0) -
                  U₁ 2 * (U₁ 1 * U₂ 2 - U₁ 2 * U₂ 1) := by
              dsimp [D, Q]; ring
            rw [hId, hCr2, hCr0]; ring
          · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            have hId : -D * U₁ 2 + Q * U₂ 2 + 0 * U₃ 2 =
                - U₁ 0 * (U₁ 2 * U₂ 0 - U₁ 0 * U₂ 2) +
                  U₁ 1 * (U₁ 1 * U₂ 2 - U₁ 2 * U₂ 1) := by
              dsimp [D, Q]; ring
            rw [hId, hCr1, hCr0]; ring
        · have hU1_0 : U₁ 0 = 0 := by dsimp [Q] at hQ_zero; nlinarith
          have hU1_1 : U₁ 1 = 0 := by dsimp [Q] at hQ_zero; nlinarith
          have hU1_2 : U₁ 2 = 0 := by dsimp [Q] at hQ_zero; nlinarith
          refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
          ext i
          fin_cases i
          · simp [hU1_0]
          · simp [hU1_1]
          · simp [hU1_2]
    obtain ⟨c₁, c₂, c₃, hc_ne, hc_eq⟩ := hLinDep
    let c₀ : ℝ := -(c₁ + c₂ + c₃)
    let M : ℝ := 1 + |c₀| + |c₁| + |c₂| + |c₃|
    have hM_pos : 0 < M := by
      dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
    let ε : ℝ := 1 / (8 * M)
    have hε_pos : 0 < ε := div_pos one_pos (by linarith)
    have hBnd : ∀ c : ℝ, |c| ≤ M → 0 ≤ 1 / 4 + ε * c := by
      intro c hcM
      have hAbs : |ε * c| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hε_pos]
        dsimp [ε]
        rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : 0 < 8 * M)]
        linarith
      linarith [(abs_le.mp hAbs).1]
    let w₀ : Fin n → ℝ :=
      (1 / 4 : ℝ) • Pi.single t.1 1 + (1 / 4 : ℝ) • Pi.single t.2.1 1 +
      (1 / 4 : ℝ) • Pi.single t.2.2.1 1 + (1 / 4 : ℝ) • Pi.single t.2.2.2 1
    let w₁ : Fin n → ℝ :=
      (1 / 4 + ε * c₀) • Pi.single t.1 1 + (1 / 4 + ε * c₁) • Pi.single t.2.1 1 +
      (1 / 4 + ε * c₂) • Pi.single t.2.2.1 1 + (1 / 4 + ε * c₃) • Pi.single t.2.2.2 1
    have hw₀_mem : w₀ ∈ zhSimplexCarrier n (zhTetFinset t) :=
      hComb4MemSimp t.1 t.2.1 t.2.2.1 t.2.2.2 (1 / 4) (1 / 4) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hw₁_mem : w₁ ∈ zhSimplexCarrier n (zhTetFinset t) := by
      refine hComb4MemSimp t.1 t.2.1 t.2.2.1 t.2.2.2
        (1 / 4 + ε * c₀) (1 / 4 + ε * c₁) (1 / 4 + ε * c₂) (1 / 4 + ε * c₃)
        (hBnd c₀ (by dsimp [M]; linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]))
        (hBnd c₁ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₂, abs_nonneg c₃]))
        (hBnd c₂ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₃]))
        (hBnd c₃ (by dsimp [M]; linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂])) ?_
      dsimp [c₀]; ring
    have hLw_eq : L w₁ = L w₀ := by
      have hSub : L w₁ - L w₀ = ε • (c₁ • U₁ + c₂ • U₂ + c₃ • U₃) := by
        dsimp [w₁, w₀, U₁, U₂, U₃, P₀, P₁, P₂, P₃, c₀]
        simp only [map_add, map_smul]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hc_eq, smul_zero] at hSub
      exact sub_eq_zero.mp hSub
    have hw_eq : w₁ = w₀ := hInj hw₁_mem hw₀_mem hLw_eq
    have hEval1 : w₁ t.2.1 = w₀ t.2.1 := congrFun hw_eq t.2.1
    have hEval2 : w₁ t.2.2.1 = w₀ t.2.2.1 := congrFun hw_eq t.2.2.1
    have hEval3 : w₁ t.2.2.2 = w₀ t.2.2.2 := congrFun hw_eq t.2.2.2
    have hc1_0 : c₁ = 0 := by
      dsimp [w₁, w₀] at hEval1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Ne.symm h01, h12, h13, ↓reduceIte] at hEval1
      have : ε * c₁ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hε_pos)
    have hc2_0 : c₂ = 0 := by
      dsimp [w₁, w₀] at hEval2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Ne.symm h02, Ne.symm h12, h23, ↓reduceIte] at hEval2
      have : ε * c₂ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hε_pos)
    have hc3_0 : c₃ = 0 := by
      dsimp [w₁, w₀] at hEval3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Ne.symm h03, Ne.symm h13, Ne.symm h23, ↓reduceIte] at hEval3
      have : ε * c₃ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hε_pos)
    rcases hc_ne with h1 | h2 | h3
    · exact h1 hc1_0
    · exact h2 hc2_0
    · exact h3 hc3_0

  have hDet : ∀ (v : Fin K.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      t ∈ K.tets → v ∈ zhTetFinset t → pkstTetDetL (L_star v) t ≠ 0 := by
    intro v t ht hvt
    refine hSimpDetNeZero K.n (L_star v) t (hCore.2.2.1 t ht) ?_
    exact ((hSys.2.2 v).2.1).mono (fun w hw => (⟨t, ht, hvt, hw⟩ : w ∈ K.closedStar v))

  
  
  
  have hFaceCore : ∀ (f : Finset (Fin K.n)) (v : Fin K.n)
      (t₀ : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      f.card = 3 →
      v ∈ f →
      t₀ ∈ K.tets →
      f ⊆ zhTetFinset t₀ →
      ((¬ isBdryV v →
          (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
       (isBdryV v →
          ((∀ u ∈ f, (L_star v (Pi.single u 1)) 2 = 0) →
              K.isBdryFace f ∧ zhSimplexCarrier K.n f ⊆ B_set) ∧
          (¬ (∀ u ∈ f, (L_star v (Pi.single u 1)) 2 = 0) →
              (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2))) := by
    intro f v t₀ hf_card hv_f ht₀ hf_t0
    have hExOther2 : ∃ u₁ u₂ : Fin K.n,
        v ≠ u₁ ∧ v ≠ u₂ ∧ u₁ ≠ u₂ ∧ f = {v, u₁, u₂} := by
      obtain ⟨a, b, c, hab, hac, hbc, hf_abc⟩ := Finset.card_eq_three.mp hf_card
      have hv_abc : v = a ∨ v = b ∨ v = c := by
        rw [hf_abc] at hv_f
        simpa [Finset.mem_insert, Finset.mem_singleton] using hv_f
      rcases hv_abc with rfl | rfl | rfl
      · exact ⟨b, c, hab, hac, hbc, hf_abc⟩
      · refine ⟨a, c, Ne.symm hab, hbc, hac, ?_⟩
        rw [hf_abc]; ext x; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨a, b, Ne.symm hac, Ne.symm hbc, hab, ?_⟩
        rw [hf_abc]; ext x; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨u₁, u₂, hvu₁, hvu₂, hu₁u₂, hf_eq⟩ := hExOther2
    have hu₁_f : u₁ ∈ f := by rw [hf_eq]; simp
    have hu₂_f : u₂ ∈ f := by rw [hf_eq]; simp
    let L := L_star v
    have hLv0 : L (Pi.single v 1) = 0 := (hSys.2.2 v).1
    have hInjL : Set.InjOn L (K.closedStar v) := (hSys.2.2 v).2.1
    let p₁ : R3 := L (Pi.single u₁ 1)
    let p₂ : R3 := L (Pi.single u₂ 1)
    let n_f : R3 := crossR3 p₁ p₂
    let S_f : ℝ := n_f 0 ^ 2 + n_f 1 ^ 2 + n_f 2 ^ 2

    
    have hFourthVert : ∀ t ∈ K.tets, f ⊆ zhTetFinset t →
        ∃ d : Fin K.n,
          d ∉ f ∧
          zhTetFinset t = {v, u₁, u₂, d} ∧
          det3Vec p₁ p₂ (L (Pi.single d 1)) ≠ 0 := by
      intro t ht hf_sub
      have hCardSdiff : (zhTetFinset t \ f).card = 1 := by
        have hAdd := Finset.card_sdiff_add_card_eq_card hf_sub
        have hCard4 := hCore.2.2.1 t ht
        omega
      obtain ⟨d, hd_sdiff⟩ := Finset.card_eq_one.mp hCardSdiff
      have hd_mem_sdiff : d ∈ zhTetFinset t \ f := by rw [hd_sdiff]; simp
      have hd_not_f : d ∉ f := (Finset.mem_sdiff.mp hd_mem_sdiff).2
      have hSetEq : zhTetFinset t = {v, u₁, u₂, d} := by
        have hUnion := Finset.sdiff_union_of_subset hf_sub
        rw [hd_sdiff, hf_eq] at hUnion
        rw [← hUnion]
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨d, hd_not_f, hSetEq, ?_⟩
      intro hδ0
      let p₃ : R3 := L (Pi.single d 1)
      have hDetSwap12 : ∀ a b c : R3, det3Vec b a c = - det3Vec a b c := by
        intro a b c; simp only [det3Vec]; ring
      have hDetSwap23 : ∀ a b c : R3, det3Vec a c b = - det3Vec a b c := by
        intro a b c; simp only [det3Vec]; ring
      have hDetZero3 : ∀ X₁ X₂ X₃ : R3,
          (X₁ = 0 ∨ X₁ = p₁ ∨ X₁ = p₂ ∨ X₁ = p₃) →
          (X₂ = 0 ∨ X₂ = p₁ ∨ X₂ = p₂ ∨ X₂ = p₃) →
          (X₃ = 0 ∨ X₃ = p₁ ∨ X₃ = p₂ ∨ X₃ = p₃) →
          det3Vec X₁ X₂ X₃ = 0 := by
        intro X₁ X₂ X₃ h1 h2 h3
        rcases h1 with rfl | h1'
        · simp [det3Vec]
        · rcases h2 with rfl | h2'
          · simp [det3Vec]
          · rcases h3 with rfl | h3'
            · simp [det3Vec]
            · rcases h1' with rfl | rfl | rfl <;>
                rcases h2' with rfl | rfl | rfl <;>
                rcases h3' with rfl | rfl | rfl
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · exact hδ0
              · simp [det3Vec]; ring
              · rw [hDetSwap23]; exact neg_eq_zero.mpr hδ0
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · rw [hDetSwap12]; exact neg_eq_zero.mpr hδ0
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · rw [hDetSwap23, hDetSwap12, neg_neg]; exact hδ0
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · rw [hDetSwap12, hDetSwap23, neg_neg]; exact hδ0
              · simp [det3Vec]; ring
              · rw [hDetSwap12, hDetSwap23, hDetSwap12, neg_neg]
                exact neg_eq_zero.mpr hδ0
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
              · simp [det3Vec]; ring
      have hVertIn4 : ∀ u ∈ zhTetFinset t,
          L (Pi.single u 1) = 0 ∨ L (Pi.single u 1) = p₁ ∨
          L (Pi.single u 1) = p₂ ∨ L (Pi.single u 1) = p₃ := by
        intro u hu
        rw [hSetEq] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl hLv0
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hExpandDet : pkstTetDetL L t =
          det3Vec (L (Pi.single t.2.1 1)) (L (Pi.single t.2.2.1 1)) (L (Pi.single t.2.2.2 1)) -
          det3Vec (L (Pi.single t.1 1)) (L (Pi.single t.2.2.1 1)) (L (Pi.single t.2.2.2 1)) +
          det3Vec (L (Pi.single t.1 1)) (L (Pi.single t.2.1 1)) (L (Pi.single t.2.2.2 1)) -
          det3Vec (L (Pi.single t.1 1)) (L (Pi.single t.2.1 1)) (L (Pi.single t.2.2.1 1)) := by
        simp only [pkstTetDetL, det3Vec, PiLp.sub_apply]
        ring
      have h0_in : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have h1_in : t.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have h2_in : t.2.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have h3_in : t.2.2.2 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hTet0 : pkstTetDetL L t = 0 := by
        rw [hExpandDet,
          hDetZero3 _ _ _ (hVertIn4 _ h1_in) (hVertIn4 _ h2_in) (hVertIn4 _ h3_in),
          hDetZero3 _ _ _ (hVertIn4 _ h0_in) (hVertIn4 _ h2_in) (hVertIn4 _ h3_in),
          hDetZero3 _ _ _ (hVertIn4 _ h0_in) (hVertIn4 _ h1_in) (hVertIn4 _ h3_in),
          hDetZero3 _ _ _ (hVertIn4 _ h0_in) (hVertIn4 _ h1_in) (hVertIn4 _ h2_in)]
        ring
      exact hDet v t ht (hf_sub hv_f) hTet0

    obtain ⟨d₀, hd₀_not_f, hSet_t0, hδ_t0_ne⟩ := hFourthVert t₀ ht₀ hf_t0
    have hSf_pos : 0 < S_f := by
      have hSf_nn : 0 ≤ S_f := by dsimp [S_f]; positivity
      rcases lt_or_eq_of_le hSf_nn with hlt | heq
      · exact hlt
      · exfalso
        have hn0 : n_f 0 = 0 := by dsimp [S_f] at heq; nlinarith
        have hn1 : n_f 1 = 0 := by dsimp [S_f] at heq; nlinarith
        have hn2 : n_f 2 = 0 := by dsimp [S_f] at heq; nlinarith
        have hDot : det3Vec p₁ p₂ (L (Pi.single d₀ 1)) =
            (L (Pi.single d₀ 1)) 0 * n_f 0 +
            (L (Pi.single d₀ 1)) 1 * n_f 1 +
            (L (Pi.single d₀ 1)) 2 * n_f 2 := by
          simp [n_f, crossR3, det3Vec, BraidClosure.mkR3]; ring
        rw [hn0, hn1, hn2] at hDot
        exact hδ_t0_ne (by linarith)

    
    have hSameSideUniq : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
        ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (d₁ d₂ : Fin K.n),
        t₁ ∈ K.tets → t₂ ∈ K.tets →
        d₁ ∉ f → d₂ ∉ f →
        zhTetFinset t₁ = {v, u₁, u₂, d₁} →
        zhTetFinset t₂ = {v, u₁, u₂, d₂} →
        0 < σ * det3Vec p₁ p₂ (L (Pi.single d₁ 1)) →
        0 < σ * det3Vec p₁ p₂ (L (Pi.single d₂ 1)) →
        t₁ = t₂ := by
      intro σ hσ t₁ t₂ d₁ d₂ ht₁ ht₂ hd₁_nf hd₂_nf hSet₁ hSet₂ hPos₁ hPos₂
      have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      let P₁ := L (Pi.single d₁ 1)
      let P₂ := L (Pi.single d₂ 1)
      let D₁ := σ * det3Vec p₁ p₂ P₁
      let D₂ := σ * det3Vec p₁ p₂ P₂
      let α₁ := det3Vec P₁ p₂ n_f
      let β₁ := det3Vec p₁ P₁ n_f
      let α₂ := det3Vec P₂ p₂ n_f
      let β₂ := det3Vec p₁ P₂ n_f
      let B_bd : ℝ := 1 + |α₁| + |β₁| + |α₂| + |β₂| + S_f
      have hB_pos : 0 < B_bd := by
        dsimp [B_bd]; linarith [abs_nonneg α₁, abs_nonneg β₁, abs_nonneg α₂, abs_nonneg β₂]
      let ε : ℝ := min (D₁ / (12 * B_bd)) (D₂ / (12 * B_bd))
      have hε_pos : 0 < ε :=
        lt_min (div_pos hPos₁ (by linarith)) (div_pos hPos₂ (by linarith))
      have hε_B1 : ε * B_bd ≤ D₁ / 12 := by
        have hle : ε ≤ D₁ / (12 * B_bd) := min_le_left _ _
        calc ε * B_bd ≤ (D₁ / (12 * B_bd)) * B_bd :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₁ / 12 := by field_simp [ne_of_gt hB_pos]
      have hε_B2 : ε * B_bd ≤ D₂ / 12 := by
        have hle : ε ≤ D₂ / (12 * B_bd) := min_le_right _ _
        calc ε * B_bd ≤ (D₂ / (12 * B_bd)) * B_bd :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₂ / 12 := by field_simp [ne_of_gt hB_pos]
      let mkW : ℝ → ℝ → ℝ → Fin K.n → (Fin K.n → ℝ) := fun D α β d =>
        let l1 := 1 / 3 - ε * α / D
        let l2 := 1 / 3 - ε * β / D
        let l3 := ε * S_f / D
        let l0 := 1 - l1 - l2 - l3
        l0 • Pi.single v 1 + l1 • Pi.single u₁ 1 + l2 • Pi.single u₂ 1 + l3 • Pi.single d 1
      have hMkProp : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (D α β : ℝ) (d : Fin K.n),
          t ∈ K.tets →
          zhTetFinset t = {v, u₁, u₂, d} →
          0 < D →
          D = σ * det3Vec p₁ p₂ (L (Pi.single d 1)) →
          α = det3Vec (L (Pi.single d 1)) p₂ n_f →
          β = det3Vec p₁ (L (Pi.single d 1)) n_f →
          |α| + |β| + S_f ≤ B_bd →
          ε * B_bd ≤ D / 12 →
          mkW D α β d ∈ K.closedStar v ∧
          L (mkW D α β d) = (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (ε * σ) • n_f := by
        intro t D α β d ht hSet hDp hDeq hαeq hβeq hBsum hεD
        have hD_ne : D ≠ 0 := ne_of_gt hDp
        let l1 := 1 / 3 - ε * α / D
        let l2 := 1 / 3 - ε * β / D
        let l3 := ε * S_f / D
        let l0 := 1 - l1 - l2 - l3
        have hAbs1 : |ε * α / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |α| ≤ ε * B_bd :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hAbs2 : |ε * β / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |β| ≤ ε * B_bd :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α]) (le_of_lt hε_pos)
          linarith
        have h3_le : l3 ≤ 1 / 12 := by
          dsimp [l3]; rw [div_le_iff₀ hDp]
          have : ε * S_f ≤ ε * B_bd :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α, abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hl3_pos : 0 < l3 := div_pos (mul_pos hε_pos hSf_pos) hDp
        have hl1_nn : 0 ≤ l1 := by dsimp [l1]; linarith [(abs_le.mp hAbs1).2]
        have hl2_nn : 0 ≤ l2 := by dsimp [l2]; linarith [(abs_le.mp hAbs2).2]
        have hl0_nn : 0 ≤ l0 := by
          dsimp [l0, l1, l2]; linarith [(abs_le.mp hAbs1).1, (abs_le.mp hAbs2).1, h3_le]
        have hSimp : mkW D α β d ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          rw [hSet]
          exact hComb4MemSimp v u₁ u₂ d l0 l1 l2 l3 hl0_nn hl1_nn hl2_nn
            (le_of_lt hl3_pos) (by dsimp [l0]; ring)
        have hv_in_t : v ∈ zhTetFinset t := by rw [hSet]; simp
        refine ⟨⟨t, ht, hv_in_t, hSimp⟩, ?_⟩
        have hMap : L (mkW D α β d) = l1 • p₁ + l2 • p₂ + l3 • L (Pi.single d 1) := by
          dsimp [mkW, p₁, p₂, l1, l2, l3]
          simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
        rw [hMap]
        have hDec := hDecomp3 p₁ p₂ (L (Pi.single d 1))
        dsimp only at hDec
        change S_f • L (Pi.single d 1) =
          det3Vec p₁ p₂ (L (Pi.single d 1)) • n_f +
          det3Vec (L (Pi.single d 1)) p₂ n_f • p₁ +
          det3Vec p₁ (L (Pi.single d 1)) n_f • p₂ at hDec
        have hDet_eq : det3Vec p₁ p₂ (L (Pi.single d 1)) = σ * D := by
          rw [hDeq, ← mul_assoc, hσ_sq, one_mul]
        rw [hDet_eq, ← hαeq, ← hβeq] at hDec
        ext i
        have hDec_i := congrArg (fun x : R3 => x i) hDec
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hDec_i ⊢
        dsimp [l1, l2, l3]
        have hMul : ε * S_f / D * (L (Pi.single d 1)) i =
            (ε / D) * (S_f * (L (Pi.single d 1)) i) := by ring
        rw [hMul, hDec_i]
        field_simp [hD_ne]
        ring
      obtain ⟨hStar₁, hImg₁⟩ := hMkProp t₁ D₁ α₁ β₁ d₁ ht₁ hSet₁ hPos₁ rfl rfl rfl
        (by dsimp [B_bd]; linarith [abs_nonneg α₂, abs_nonneg β₂]) hε_B1
      obtain ⟨hStar₂, hImg₂⟩ := hMkProp t₂ D₂ α₂ β₂ d₂ ht₂ hSet₂ hPos₂ rfl rfl rfl
        (by dsimp [B_bd]; linarith [abs_nonneg α₁, abs_nonneg β₁]) hε_B2
      have hEqW : mkW D₁ α₁ β₁ d₁ = mkW D₂ α₂ β₂ d₂ :=
        hInjL hStar₁ hStar₂ (hImg₁.trans hImg₂.symm)
      have hd₁_ne : d₁ ≠ v ∧ d₁ ≠ u₁ ∧ d₁ ≠ u₂ := by
        rw [hf_eq] at hd₁_nf
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hd₁_nf
      have hd_eq : d₁ = d₂ := by
        by_contra hd_ne
        have h1 : mkW D₁ α₁ β₁ d₁ d₁ = ε * S_f / D₁ := by
          dsimp [mkW]
          simp [Pi.single_apply, hd₁_ne.1, hd₁_ne.2.1, hd₁_ne.2.2]
        have h2 : mkW D₂ α₂ β₂ d₂ d₁ = 0 := by
          dsimp [mkW]
          simp [Pi.single_apply, hd₁_ne.1, hd₁_ne.2.1, hd₁_ne.2.2, hd_ne]
        rw [hEqW, h2] at h1
        have hpos : 0 < ε * S_f / D₁ := div_pos (mul_pos hε_pos hSf_pos) hPos₁
        linarith
      have hFinsetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        rw [hSet₁, hSet₂, hd_eq]
      exact List.inj_on_of_nodup_map hCore.2.1 ht₁ ht₂ hFinsetEq

    
    let L_filt := K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
    have hNodup_filt : L_filt.Nodup := (hCore.2.1.of_map zhTetFinset).filter _
    have hLen_eq_card : L_filt.length = L_filt.toFinset.card :=
      (List.toFinset_card_of_nodup hNodup_filt).symm
    let T_non :=
      (K.tets.filter (fun t => decide (v ∈ zhTetFinset t ∧ ¬ (f ⊆ zhTetFinset t)))).toFinset
    let K_non : Set R3 := ⋃ t ∈ T_non, L '' zhSimplexCarrier K.n (zhTetFinset t)
    have hCl_Knon : IsClosed K_non := by
      refine (T_non.isCompact_biUnion (fun t _ => ?_)).isClosed
      exact (hComp_simp K.n (zhTetFinset t)).image L.continuous_of_finiteDimensional

    
    
    have hTwoFromOpen : ∀ (r : ℝ), 0 < r →
        let s := min (1 / 4 : ℝ) (r / (4 * (1 + ‖p₁‖ + ‖p₂‖)))
        let c_s : R3 := s • p₁ + s • p₂
        c_s ∉ K_non ∧ ‖c_s‖ < r ∧
        (∀ U_open : Set R3, IsOpen U_open → c_s ∈ U_open →
          U_open ⊆ L '' K.closedStar v \ K_non →
          L_filt.length = 2) := by
      intro r hr
      let D_norm : ℝ := 1 + ‖p₁‖ + ‖p₂‖
      have hDn_pos : 0 < D_norm := by
        dsimp [D_norm]; linarith [norm_nonneg p₁, norm_nonneg p₂]
      let s : ℝ := min (1 / 4 : ℝ) (r / (4 * D_norm))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hr (by linarith))
      have hs_le14 : s ≤ 1 / 4 := min_le_left _ _
      have hs_leR : s ≤ r / (4 * D_norm) := min_le_right _ _
      let w_s : Fin K.n → ℝ :=
        (1 - 2 * s) • Pi.single v 1 + s • Pi.single u₁ 1 + s • Pi.single u₂ 1
      have hws_f : w_s ∈ zhSimplexCarrier K.n f := by
        rw [hf_eq]
        exact hComb3MemSimp v u₁ u₂ (1 - 2 * s) s s
          (by linarith) (le_of_lt hs_pos) (le_of_lt hs_pos) (by ring)
      have hws_star : w_s ∈ K.closedStar v :=
        ⟨t₀, ht₀, hf_t0 hv_f, hSimpMono hf_t0 hws_f⟩
      let c_s : R3 := s • p₁ + s • p₂
      have hL_ws : L w_s = c_s := by
        dsimp [w_s, c_s, p₁, p₂]
        simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
      have hcs_norm : ‖c_s‖ < r := by
        have htri : ‖s • p₁ + s • p₂‖ ≤ s * (‖p₁‖ + ‖p₂‖) := by
          calc ‖s • p₁ + s • p₂‖
              ≤ ‖s • p₁‖ + ‖s • p₂‖ := norm_add_le _ _
            _ = ‖s‖ * ‖p₁‖ + ‖s‖ * ‖p₂‖ := by rw [norm_smul, norm_smul]
            _ = s * (‖p₁‖ + ‖p₂‖) := by rw [Real.norm_of_nonneg (le_of_lt hs_pos)]; ring
        have hlt : s * (‖p₁‖ + ‖p₂‖) < s * D_norm :=
          mul_lt_mul_of_pos_left (by dsimp [D_norm]; linarith) hs_pos
        have hle : s * D_norm ≤ r / 4 := by
          calc s * D_norm ≤ (r / (4 * D_norm)) * D_norm :=
                mul_le_mul_of_nonneg_right hs_leR (le_of_lt hDn_pos)
            _ = r / 4 := by field_simp [ne_of_gt hDn_pos]
        dsimp [c_s]; linarith
      have hcs_not_Knon : c_s ∉ K_non := by
        intro hmem
        simp only [K_non, Set.mem_iUnion] at hmem
        rcases hmem with ⟨t, ht_non, w', hw'_t, hLw'⟩
        have ht_filt := List.mem_filter.mp (List.mem_toFinset.mp ht_non)
        have ht_in : t ∈ K.tets := ht_filt.1
        obtain ⟨hvt, hnot_sub⟩ := of_decide_eq_true ht_filt.2
        have hw'_eq : w' = w_s :=
          hInjL ⟨t, ht_in, hvt, hw'_t⟩ hws_star (hLw'.trans hL_ws.symm)
        apply hnot_sub
        intro x hx
        rw [hf_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        by_contra hx_not_t
        have hw'0 : w_s x = 0 := hw'_eq ▸ hw'_t.2.2 x hx_not_t
        rcases hx with rfl | rfl | rfl
        · dsimp [w_s] at hw'0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            hvu₁, hvu₂, ↓reduceIte] at hw'0
          linarith
        · dsimp [w_s] at hw'0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Ne.symm hvu₁, hu₁u₂, ↓reduceIte] at hw'0
          linarith
        · dsimp [w_s] at hw'0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Ne.symm hvu₂, Ne.symm hu₁u₂, ↓reduceIte] at hw'0
          linarith
      refine ⟨hcs_not_Knon, hcs_norm, ?_⟩
      intro U_open hOpenU hcs_U hSubU
      obtain ⟨η, hη_pos, hBall_U⟩ := Metric.isOpen_iff.mp hOpenU c_s hcs_U
      let ε : ℝ := η / (2 * (1 + ‖n_f‖))
      have h1nf_pos : 0 < 1 + ‖n_f‖ := by linarith [norm_nonneg n_f]
      have hε_pos : 0 < ε := div_pos hη_pos (by linarith)
      have hExtractSign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          ∃ t_σ ∈ K.tets, f ⊆ zhTetFinset t_σ ∧
            ∀ d : Fin K.n, d ∉ f → zhTetFinset t_σ = {v, u₁, u₂, d} →
              0 < σ * det3Vec p₁ p₂ (L (Pi.single d 1)) := by
        intro σ hσ
        let y_σ : R3 := c_s + (σ * ε) • n_f
        have hAbs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hy_ball : y_σ ∈ Metric.ball c_s η := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y_σ - c_s = (σ * ε) • n_f := by dsimp [y_σ]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hAbs_σ, one_mul, abs_of_pos hε_pos]
          have hle : ε * ‖n_f‖ < ε * (1 + ‖n_f‖) :=
            mul_lt_mul_of_pos_left (by linarith) hε_pos
          have heq : ε * (1 + ‖n_f‖) = η / 2 := by
            dsimp [ε]; field_simp [ne_of_gt h1nf_pos]
          linarith
        have hy_mem := hSubU (hBall_U hy_ball)
        rcases hy_mem.1 with ⟨w_σ, ⟨t_σ, ht_σ, hvt_σ, hw_σ⟩, hLw_σ⟩
        have hf_sub_σ : f ⊆ zhTetFinset t_σ := by
          by_contra hnot_f
          apply hy_mem.2
          simp only [K_non, Set.mem_iUnion]
          exact ⟨t_σ, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨ht_σ, decide_eq_true ⟨hvt_σ, hnot_f⟩⟩), w_σ, hw_σ, hLw_σ⟩
        refine ⟨t_σ, ht_σ, hf_sub_σ, ?_⟩
        intro d hd_nf hSet_σ
        have hd_ne : d ≠ v ∧ d ≠ u₁ ∧ d ≠ u₂ := by
          rw [hf_eq] at hd_nf
          simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hd_nf
        have hMap4 : L w_σ =
            w_σ u₁ • p₁ + w_σ u₂ • p₂ + w_σ d • L (Pi.single d 1) := by
          have hexp := hMapExpandOn L (zhTetFinset t_σ) w_σ hw_σ.2.2
          rw [hSet_σ] at hexp
          have hm0 : v ∉ ({u₁, u₂, d} : Finset (Fin K.n)) := by
            simp [hvu₁, hvu₂, Ne.symm hd_ne.1]
          have hm1 : u₁ ∉ ({u₂, d} : Finset (Fin K.n)) := by
            simp [hu₁u₂, Ne.symm hd_ne.2.1]
          have hm2 : u₂ ∉ ({d} : Finset (Fin K.n)) := by
            simp [Ne.symm hd_ne.2.2]
          rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
            Finset.sum_singleton, hLv0, smul_zero, zero_add] at hexp
          dsimp [p₁, p₂]; rw [hexp]; abel
        have hDetLHS : det3Vec p₁ p₂ (L w_σ) = w_σ d * det3Vec p₁ p₂ (L (Pi.single d 1)) := by
          rw [hMap4]
          simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hDetRHS : det3Vec p₁ p₂ y_σ = σ * ε * S_f := by
          dsimp [y_σ, c_s, S_f, n_f]
          simp [det3Vec, crossR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hLw_σ, hDetRHS] at hDetLHS
        have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hProd : w_σ d * (σ * det3Vec p₁ p₂ (L (Pi.single d 1))) = ε * S_f := by
          calc w_σ d * (σ * det3Vec p₁ p₂ (L (Pi.single d 1)))
              = σ * (w_σ d * det3Vec p₁ p₂ (L (Pi.single d 1))) := by ring
            _ = σ * (σ * ε * S_f) := by rw [hDetLHS]
            _ = (σ * σ) * (ε * S_f) := by ring
            _ = ε * S_f := by rw [hσ_sq, one_mul]
        have hεS_pos : 0 < ε * S_f := mul_pos hε_pos hSf_pos
        have hwd_nn : 0 ≤ w_σ d := hw_σ.1 d
        nlinarith
      obtain ⟨t_pos, ht_pos, hf_pos, hSign_pos⟩ := hExtractSign 1 (Or.inl rfl)
      obtain ⟨t_neg, ht_neg, hf_neg, hSign_neg⟩ := hExtractSign (-1) (Or.inr rfl)
      obtain ⟨d_pos, hd_pos_nf, hSet_pos, _⟩ := hFourthVert t_pos ht_pos hf_pos
      obtain ⟨d_neg, hd_neg_nf, hSet_neg, _⟩ := hFourthVert t_neg ht_neg hf_neg
      have hPos_d : 0 < 1 * det3Vec p₁ p₂ (L (Pi.single d_pos 1)) :=
        hSign_pos d_pos hd_pos_nf hSet_pos
      have hNeg_d : 0 < (-1) * det3Vec p₁ p₂ (L (Pi.single d_neg 1)) :=
        hSign_neg d_neg hd_neg_nf hSet_neg
      have ht_ne : t_pos ≠ t_neg := by
        intro hEq
        subst hEq
        have hd_eq : d_pos = d_neg := by
          by_contra hne_d
          have hmem : d_pos ∈ ({v, u₁, u₂, d_neg} : Finset (Fin K.n)) := by
            rw [← hSet_neg, hSet_pos]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | h
          · exact hd_pos_nf hv_f
          · exact hd_pos_nf hu₁_f
          · exact hd_pos_nf hu₂_f
          · exact hne_d h
        subst hd_eq
        linarith
      have hToFinsetEq : L_filt.toFinset = {t_pos, t_neg} := by
        ext t
        simp only [L_filt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hf_t⟩
          obtain ⟨d_t, hd_t_nf, hSet_t, hδ_ne⟩ := hFourthVert t ht hf_t
          rcases lt_or_gt_of_ne hδ_ne with hlt | hgt
          · right
            exact hSameSideUniq (-1) (Or.inr rfl) t t_neg d_t d_neg ht ht_neg
              hd_t_nf hd_neg_nf hSet_t hSet_neg (by linarith) hNeg_d
          · left
            exact hSameSideUniq 1 (Or.inl rfl) t t_pos d_t d_pos ht ht_pos
              hd_t_nf hd_pos_nf hSet_t hSet_pos (by linarith) hPos_d
        · rintro (rfl | rfl)
          · exact ⟨ht_pos, hf_pos⟩
          · exact ⟨ht_neg, hf_neg⟩
      rw [hLen_eq_card, hToFinsetEq, Finset.card_pair ht_ne]

    refine ⟨?_, ?_⟩
    · 
      intro hnotB
      obtain ⟨r, hr, hBall⟩ := (hSys.2.2 v).2.2.1 hnotB
      obtain ⟨hcs_not_K, hcs_lt_r, hRun⟩ := hTwoFromOpen r hr
      refine hRun (Metric.ball (0 : R3) r ∩ K_nonᶜ)
        (Metric.isOpen_ball.inter hCl_Knon.isOpen_compl)
        ⟨by rwa [Metric.mem_ball, dist_zero_right], hcs_not_K⟩ ?_
      rintro x ⟨hxB, hxK⟩
      exact ⟨hBall hxB, hxK⟩
    · 
      intro hv_bdry
      obtain ⟨hZ, r, hr, hHalfBall⟩ := (hSys.2.2 v).2.2.2 hv_bdry
      refine ⟨?_, ?_⟩
      · 
        intro hAllZ0
        have hp₁2 : p₁ 2 = 0 := hAllZ0 u₁ hu₁_f
        have hp₂2 : p₂ 2 = 0 := hAllZ0 u₂ hu₂_f
        have hnf0 : n_f 0 = 0 := by
          dsimp [n_f, crossR3, BraidClosure.mkR3]; rw [hp₁2, hp₂2]; ring
        have hnf1 : n_f 1 = 0 := by
          dsimp [n_f, crossR3, BraidClosure.mkR3]; rw [hp₁2, hp₂2]; ring
        have hnf2_ne : n_f 2 ≠ 0 := by
          intro hnf2
          have : S_f = 0 := by dsimp [S_f]; rw [hnf0, hnf1, hnf2]; ring
          linarith
        have hSignOf : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (d : Fin K.n),
            t ∈ K.tets → d ∉ f → zhTetFinset t = {v, u₁, u₂, d} →
            det3Vec p₁ p₂ (L (Pi.single d 1)) ≠ 0 →
            det3Vec p₁ p₂ (L (Pi.single d 1)) = (L (Pi.single d 1)) 2 * n_f 2 ∧
            0 < (L (Pi.single d 1)) 2 := by
          intro t d ht _ hSet hδ_ne
          have hDot : det3Vec p₁ p₂ (L (Pi.single d 1)) = (L (Pi.single d 1)) 2 * n_f 2 := by
            have h1 : det3Vec p₁ p₂ (L (Pi.single d 1)) =
                (L (Pi.single d 1)) 0 * n_f 0 +
                (L (Pi.single d 1)) 1 * n_f 1 +
                (L (Pi.single d 1)) 2 * n_f 2 := by
              simp [n_f, crossR3, det3Vec, BraidClosure.mkR3]; ring
            rw [h1, hnf0, hnf1]; ring
          have hd_star : Pi.single d (1 : ℝ) ∈ K.closedStar v :=
            ⟨t, ht, by rw [hSet]; simp, hSingleMemSimp (by rw [hSet]; simp)⟩
          have hd_nn : 0 ≤ (L (Pi.single d 1)) 2 := (hZ _ hd_star).1
          have hd_ne0 : (L (Pi.single d 1)) 2 ≠ 0 := by
            intro h0; rw [hDot, h0, zero_mul] at hδ_ne; exact hδ_ne rfl
          exact ⟨hDot, lt_of_le_of_ne hd_nn (Ne.symm hd_ne0)⟩
        have hToFinset1 : L_filt.toFinset = {t₀} := by
          ext t
          simp only [L_filt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_singleton]
          constructor
          · rintro ⟨ht, hf_t⟩
            obtain ⟨d_t, hd_t_nf, hSet_t, hδ_t_ne⟩ := hFourthVert t ht hf_t
            obtain ⟨hDot_t, hd_t_pos⟩ := hSignOf t d_t ht hd_t_nf hSet_t hδ_t_ne
            obtain ⟨hDot_0, hd_0_pos⟩ := hSignOf t₀ d₀ ht₀ hd₀_not_f hSet_t0 hδ_t0_ne
            rcases lt_or_gt_of_ne hnf2_ne with hnf_neg | hnf_pos
            · refine hSameSideUniq (-1) (Or.inr rfl) t t₀ d_t d₀ ht ht₀
                hd_t_nf hd₀_not_f hSet_t hSet_t0 ?_ ?_
              · rw [hDot_t]; nlinarith
              · rw [hDot_0]; nlinarith
            · refine hSameSideUniq 1 (Or.inl rfl) t t₀ d_t d₀ ht ht₀
                hd_t_nf hd₀_not_f hSet_t hSet_t0 ?_ ?_
              · rw [hDot_t]; nlinarith
              · rw [hDot_0]; nlinarith
          · rintro rfl
            exact ⟨ht₀, hf_t0⟩
        have hLen1 : L_filt.length = 1 := by
          rw [hLen_eq_card, hToFinset1, Finset.card_singleton]
        refine ⟨⟨hf_card, hLen1⟩, ?_⟩
        intro w hw_f
        have hw_star : w ∈ K.closedStar v :=
          ⟨t₀, ht₀, hf_t0 hv_f, hSimpMono hf_t0 hw_f⟩
        have hLw2 : (L w) 2 = 0 := by
          rw [hMapExpandOn L f w hw_f.2.2, hSumR3Coord]
          refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [PiLp.smul_apply, smul_eq_mul, hAllZ0 u hu, mul_zero]
        exact (hZ w hw_star).2.mp hLw2
      · 
        intro hNotAllZ0
        have hp1_nn : 0 ≤ p₁ 2 :=
          (hZ _ ⟨t₀, ht₀, hf_t0 hv_f, hSingleMemSimp (hf_t0 hu₁_f)⟩).1
        have hp2_nn : 0 ≤ p₂ 2 :=
          (hZ _ ⟨t₀, ht₀, hf_t0 hv_f, hSingleMemSimp (hf_t0 hu₂_f)⟩).1
        have hp_sum_pos : 0 < p₁ 2 + p₂ 2 := by
          by_contra hle
          apply hNotAllZ0
          intro u hu
          rw [hf_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · rw [hLv0]; rfl
          · change p₁ 2 = 0; linarith
          · change p₂ 2 = 0; linarith
        obtain ⟨hcs_not_K, hcs_lt_r, hRun⟩ := hTwoFromOpen r hr
        let s := min (1 / 4 : ℝ) (r / (4 * (1 + ‖p₁‖ + ‖p₂‖)))
        have hs_pos : 0 < s := by
          dsimp [s]
          exact lt_min (by norm_num)
            (div_pos hr (by linarith [norm_nonneg p₁, norm_nonneg p₂]))
        let c_s : R3 := s • p₁ + s • p₂
        have hcs2_pos : 0 < c_s 2 := by
          change 0 < (s • p₁ + s • p₂) 2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith
        let U_plus : Set R3 := (Metric.ball (0 : R3) r ∩ {x : R3 | 0 < x 2}) ∩ K_nonᶜ
        have hOpen_Uplus : IsOpen U_plus :=
          (Metric.isOpen_ball.inter (isOpen_lt continuous_const (hCont_coord 2))).inter
            hCl_Knon.isOpen_compl
        refine hRun U_plus hOpen_Uplus
          ⟨⟨by rwa [Metric.mem_ball, dist_zero_right], hcs2_pos⟩, hcs_not_K⟩ ?_
        rintro x ⟨⟨hxB, hx2⟩, hxK⟩
        exact ⟨hHalfBall ⟨hxB, le_of_lt hx2⟩, hxK⟩

  have hMult : ∀ f : Finset (Fin K.n), f.card = 3 → (∃ t ∈ K.tets, f ⊆ zhTetFinset t) →
      (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
    intro f hf_card ⟨t₀, ht₀, hf_t0⟩
    obtain ⟨v, hv_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
    obtain ⟨hInt, hBdry⟩ := hFaceCore f v t₀ hf_card hv_f ht₀ hf_t0
    by_cases hv : isBdryV v
    · by_cases hAll0 : ∀ u ∈ f, (L_star v (Pi.single u 1)) 2 = 0
      · exact Or.inl ((hBdry hv).1 hAll0).1.2
      · exact Or.inr ((hBdry hv).2 hAll0)
    · exact Or.inr (hInt hv)

  have hBdrySubB : K.bdryCarrier ⊆ B_set := by
    rintro w ⟨f, ⟨hf_card, hf_len1⟩, hw_f⟩
    have hLenPos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_len1]; decide
    obtain ⟨t₀, ht₀_filt⟩ := List.exists_mem_of_length_pos hLenPos
    rcases List.mem_filter.mp ht₀_filt with ⟨ht₀, hf_t0_b⟩
    have hf_t0 : f ⊆ zhTetFinset t₀ := of_decide_eq_true hf_t0_b
    obtain ⟨v, hv_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
    obtain ⟨hInt, hBdry⟩ := hFaceCore f v t₀ hf_card hv_f ht₀ hf_t0
    by_cases hv : isBdryV v
    · by_cases hAll0 : ∀ u ∈ f, (L_star v (Pi.single u 1)) 2 = 0
      · exact ((hBdry hv).1 hAll0).2 hw_f
      · have h2 := (hBdry hv).2 hAll0
        omega
    · have h2 := hInt hv
      omega

  
  
  
  have hLineAvoid2D : ∀ (lines : List (ℝ × ℝ)),
      (∀ p ∈ lines, p.1 ≠ 0 ∨ p.2 ≠ 0) →
      ∀ (q₀ q₁ ρ : ℝ), 0 < ρ →
      ∃ x₀ x₁ : ℝ,
        (x₀ - q₀) ^ 2 + (x₁ - q₁) ^ 2 < ρ ^ 2 ∧
        ∀ p ∈ lines, p.1 * x₀ + p.2 * x₁ ≠ 0 := by
    intro lines
    induction lines with
    | nil =>
        intro _ q₀ q₁ ρ hρ
        exact ⟨q₀, q₁, by nlinarith, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons hd tl ih =>
        intro hne q₀ q₁ ρ hρ
        rcases hd with ⟨a, b⟩
        have hab_ne : a ≠ 0 ∨ b ≠ 0 := hne (a, b) (List.mem_cons_self)
        have htl_ne : ∀ p ∈ tl, p.1 ≠ 0 ∨ p.2 ≠ 0 :=
          fun p hp => hne p (List.mem_cons_of_mem _ hp)
        have hab_sq_pos : 0 < a ^ 2 + b ^ 2 := by
          rcases hab_ne with ha | hb
          · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
            linarith [sq_nonneg b]
          · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
            linarith [sq_nonneg a]
        let M : ℝ := 1 + |a| + |b|
        have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg b]
        have hKeepNonzero : ∀ (p₀ p₁ ρ' : ℝ),
            0 < ρ' → a * p₀ + b * p₁ ≠ 0 → ρ' ≤ |a * p₀ + b * p₁| / (2 * M) →
            ∀ (x₀ x₁ : ℝ), (x₀ - p₀) ^ 2 + (x₁ - p₁) ^ 2 < ρ' ^ 2 →
            a * x₀ + b * x₁ ≠ 0 := by
          intro p₀ p₁ ρ' hρ' hc_ne hρ'_le x₀ x₁ hdist hax0
          let c₀ := a * p₀ + b * p₁
          have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc_ne
          have hdx : |x₀ - p₀| ≤ ρ' := by
            have hsq : |x₀ - p₀| ^ 2 < ρ' ^ 2 := by
              rw [sq_abs]; linarith [sq_nonneg (x₁ - p₁)]
            nlinarith [abs_nonneg (x₀ - p₀)]
          have hdy : |x₁ - p₁| ≤ ρ' := by
            have hsq : |x₁ - p₁| ^ 2 < ρ' ^ 2 := by
              rw [sq_abs]; linarith [sq_nonneg (x₀ - p₀)]
            nlinarith [abs_nonneg (x₁ - p₁)]
          have hEqC : c₀ = -(a * (x₀ - p₀) + b * (x₁ - p₁)) := by
            dsimp [c₀]; linarith
          have hBound : |c₀| ≤ (|a| + |b|) * ρ' := by
            calc |c₀|
                = |a * (x₀ - p₀) + b * (x₁ - p₁)| := by rw [hEqC, abs_neg]
              _ ≤ |a * (x₀ - p₀)| + |b * (x₁ - p₁)| := abs_add_le _ _
              _ = |a| * |x₀ - p₀| + |b| * |x₁ - p₁| := by rw [abs_mul, abs_mul]
              _ ≤ |a| * ρ' + |b| * ρ' :=
                  add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg a))
                    (mul_le_mul_of_nonneg_left hdy (abs_nonneg b))
              _ = (|a| + |b|) * ρ' := by ring
          have hStrict : (|a| + |b|) * ρ' < M * ρ' :=
            mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hρ'
          have hHalf : M * ρ' ≤ |c₀| / 2 := by
            calc M * ρ' ≤ M * (|c₀| / (2 * M)) :=
                  mul_le_mul_of_nonneg_left hρ'_le (le_of_lt hM_pos)
              _ = |c₀| / 2 := by field_simp [ne_of_gt hM_pos]
          linarith
        by_cases hc : a * q₀ + b * q₁ = 0
        · let t_sh : ℝ := ρ / (4 * M)
          have ht_pos : 0 < t_sh := div_pos hρ (by linarith)
          let q'₀ : ℝ := q₀ + t_sh * a
          let q'₁ : ℝ := q₁ + t_sh * b
          let c' : ℝ := a * q'₀ + b * q'₁
          have hc'_eq : c' = t_sh * (a ^ 2 + b ^ 2) := by
            dsimp [c', q'₀, q'₁]; linear_combination hc
          have hc'_pos : 0 < c' := by rw [hc'_eq]; exact mul_pos ht_pos hab_sq_pos
          let ρ' : ℝ := min (ρ / 4) (|c'| / (2 * M))
          have hρ'_pos : 0 < ρ' :=
            lt_min (by linarith) (div_pos (abs_pos.mpr (ne_of_gt hc'_pos)) (by linarith))
          obtain ⟨x₀, x₁, hdist', hAvoidTl⟩ := ih htl_ne q'₀ q'₁ ρ' hρ'_pos
          have hρ'_le4 : ρ' ≤ ρ / 4 := min_le_left _ _
          have hdist1 : (x₀ - q'₀) ^ 2 + (x₁ - q'₁) ^ 2 < (ρ / 4) ^ 2 := by
            have : ρ' ^ 2 ≤ (ρ / 4) ^ 2 := by nlinarith
            linarith
          have hab_lt_M2 : a ^ 2 + b ^ 2 < M ^ 2 := by
            have h1 : a ^ 2 + b ^ 2 = |a| ^ 2 + |b| ^ 2 := by rw [sq_abs, sq_abs]
            rw [h1]
            dsimp [M]
            nlinarith [abs_nonneg a, abs_nonneg b]
          have hdist2 : (q'₀ - q₀) ^ 2 + (q'₁ - q₁) ^ 2 < (ρ / 4) ^ 2 := by
            have h1 : (q'₀ - q₀) ^ 2 + (q'₁ - q₁) ^ 2 = t_sh ^ 2 * (a ^ 2 + b ^ 2) := by
              dsimp [q'₀, q'₁]; ring
            have h2 : t_sh ^ 2 * M ^ 2 = (ρ / 4) ^ 2 := by
              dsimp [t_sh]; field_simp [ne_of_gt hM_pos]
            rw [h1]
            nlinarith [sq_pos_of_pos ht_pos]
          have hdist_full : (x₀ - q₀) ^ 2 + (x₁ - q₁) ^ 2 < ρ ^ 2 := by
            have hquad : (x₀ - q₀) ^ 2 + (x₁ - q₁) ^ 2 ≤
                2 * ((x₀ - q'₀) ^ 2 + (x₁ - q'₁) ^ 2) +
                2 * ((q'₀ - q₀) ^ 2 + (q'₁ - q₁) ^ 2) := by
              have hq0 : 0 ≤ ((x₀ - q'₀) - (q'₀ - q₀)) ^ 2 := sq_nonneg _
              have hq1 : 0 ≤ ((x₁ - q'₁) - (q'₁ - q₁)) ^ 2 := sq_nonneg _
              linarith
            nlinarith [sq_pos_of_pos hρ]
          have hHeadNe : a * x₀ + b * x₁ ≠ 0 :=
            hKeepNonzero q'₀ q'₁ ρ' hρ'_pos (ne_of_gt hc'_pos) (min_le_right _ _) x₀ x₁ hdist'
          refine ⟨x₀, x₁, hdist_full, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hHeadNe
          · exact hAvoidTl p hptl
        · let ρ' : ℝ := min ρ (|a * q₀ + b * q₁| / (2 * M))
          have hρ'_pos : 0 < ρ' :=
            lt_min hρ (div_pos (abs_pos.mpr hc) (by linarith))
          obtain ⟨x₀, x₁, hdist', hAvoidTl⟩ := ih htl_ne q₀ q₁ ρ' hρ'_pos
          have hρ'_le : ρ' ≤ ρ := min_le_left _ _
          have hdist_full : (x₀ - q₀) ^ 2 + (x₁ - q₁) ^ 2 < ρ ^ 2 := by
            have : ρ' ^ 2 ≤ ρ ^ 2 := by nlinarith
            linarith
          have hHeadNe : a * x₀ + b * x₁ ≠ 0 :=
            hKeepNonzero q₀ q₁ ρ' hρ'_pos hc (min_le_right _ _) x₀ x₁ hdist'
          refine ⟨x₀, x₁, hdist_full, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hHeadNe
          · exact hAvoidTl p hptl

  have hBSubBdry : B_set ⊆ K.bdryCarrier := by
    intro w hw_B
    obtain ⟨t_w, ht_w, hw_tw⟩ := hSys.1 hw_B
    have hExPos : ∃ v : Fin K.n, 0 < w v := by
      by_contra hNone
      push_neg at hNone
      have hAll0 : ∀ i : Fin K.n, w i = 0 := fun i => le_antisymm (hNone i) (hw_tw.1 i)
      have hSum0 : ∑ i : Fin K.n, w i = 0 := Finset.sum_eq_zero (fun i _ => hAll0 i)
      linarith [hw_tw.2.1]
    obtain ⟨v, hwv_pos⟩ := hExPos
    have hvt_w : v ∈ zhTetFinset t_w := by
      by_contra hv_not
      linarith [hw_tw.2.2 v hv_not]
    have hw_star : w ∈ K.closedStar v := ⟨t_w, ht_w, hvt_w, hw_tw⟩
    have hv_bdry : isBdryV v := hSys.2.1 w hw_B v hwv_pos
    let L_v := L_star v
    have hLv0 : L_v (Pi.single v 1) = 0 := (hSys.2.2 v).1
    have hInjLv : Set.InjOn L_v (K.closedStar v) := (hSys.2.2 v).2.1
    obtain ⟨hZ, r, hr, hHalfBall⟩ := (hSys.2.2 v).2.2.2 hv_bdry
    have hw_z0 : (L_v w) 2 = 0 := (hZ w hw_star).2.mpr hw_B

    let Z_v : Finset (Fin K.n) :=
      Finset.univ.filter (fun u => decide ((L_v (Pi.single u 1)) 2 = 0))
    have hMemZv : ∀ u : Fin K.n, u ∈ Z_v ↔ (L_v (Pi.single u 1)) 2 = 0 := by
      intro u; simp [Z_v]
    have hv_Zv : v ∈ Z_v := (hMemZv v).mpr (by rw [hLv0]; rfl)

    have hZeroSliceTet : ∀ t ∈ K.tets, v ∈ zhTetFinset t →
        (zhTetFinset t ∩ Z_v).card ≤ 3 ∧
        (∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t),
          (L_v z) 2 = 0 → z ∈ zhSimplexCarrier K.n (zhTetFinset t ∩ Z_v)) := by
      intro t ht hvt
      refine ⟨?_, ?_⟩
      · by_contra hgt
        have h4 : 4 ≤ (zhTetFinset t ∩ Z_v).card := by omega
        have hEqSet : zhTetFinset t ∩ Z_v = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hCore.2.2.1 t ht]; exact h4)
        have hAll4 : ∀ u ∈ zhTetFinset t, (L_v (Pi.single u 1)) 2 = 0 := by
          intro u hu
          rw [← hEqSet] at hu
          exact (hMemZv u).mp (Finset.mem_inter.mp hu).2
        have h0_z := hAll4 t.1 (by simp [zhTetFinset])
        have h1_z := hAll4 t.2.1 (by simp [zhTetFinset])
        have h2_z := hAll4 t.2.2.1 (by simp [zhTetFinset])
        have h3_z := hAll4 t.2.2.2 (by simp [zhTetFinset])
        have hDet0 : pkstTetDetL L_v t = 0 := by
          simp only [pkstTetDetL, det3Vec, PiLp.sub_apply, h0_z, h1_z, h2_z, h3_z]
          ring
        exact hDet v t ht hvt hDet0
      · intro z hz hz0
        refine ⟨hz.1, hz.2.1, ?_⟩
        intro i hi
        by_cases hit : i ∈ zhTetFinset t
        · have hi_not_Z : i ∉ Z_v := fun hiZ => hi (Finset.mem_inter.mpr ⟨hit, hiZ⟩)
          have hzi_ne0 : (L_v (Pi.single i 1)) 2 ≠ 0 := fun h0 => hi_not_Z ((hMemZv i).mpr h0)
          have hSumZ : ∑ u ∈ zhTetFinset t, z u * (L_v (Pi.single u 1)) 2 = 0 := by
            have hexp := congrArg (fun x : R3 => x 2) (hMapExpandOn L_v (zhTetFinset t) z hz.2.2)
            rw [hz0, hSumR3Coord] at hexp
            simpa [PiLp.smul_apply, smul_eq_mul] using hexp.symm
          have hTermNN : ∀ u ∈ zhTetFinset t, 0 ≤ z u * (L_v (Pi.single u 1)) 2 := by
            intro u hu
            exact mul_nonneg (hz.1 u)
              ((hZ _ ⟨t, ht, hvt, hSingleMemSimp hu⟩).1)
          have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg hTermNN).mp hSumZ i hit
          exact (mul_eq_zero.mp hTerm0).resolve_right hzi_ne0
        · exact hz.2.2 i hit

    let p : R3 := L_v w
    let s : ℝ := min (1 / 2 : ℝ) (r / (4 * (1 + ‖p‖)))
    have h1p_pos : 0 < 1 + ‖p‖ := by linarith [norm_nonneg p]
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hr (by linarith))
    have hs_le12 : s ≤ 1 / 2 := min_le_left _ _
    let w_s : Fin K.n → ℝ := (1 - s) • Pi.single v 1 + s • w
    have hws_tw : w_s ∈ zhSimplexCarrier K.n (zhTetFinset t_w) :=
      hConv_simp K.n (zhTetFinset t_w) (hSingleMemSimp hvt_w) hw_tw
        (by linarith) (le_of_lt hs_pos) (by ring)
    have hws_star : w_s ∈ K.closedStar v := ⟨t_w, ht_w, hvt_w, hws_tw⟩
    let q : R3 := L_v w_s
    have hq_eq : q = s • p := by
      dsimp [q, w_s, p]; rw [map_add, map_smul, map_smul, hLv0, smul_zero, zero_add]
    have hq2 : q 2 = 0 := by
      rw [hq_eq, PiLp.smul_apply, smul_eq_mul, show p 2 = 0 from hw_z0, mul_zero]
    have hq_norm : ‖q‖ < r := by
      rw [hq_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
      have hlt : s * ‖p‖ < s * (1 + ‖p‖) := mul_lt_mul_of_pos_left (by linarith) hs_pos
      have hle : s * (1 + ‖p‖) ≤ r / 4 := by
        have hs_r : s ≤ r / (4 * (1 + ‖p‖)) := min_le_right _ _
        calc s * (1 + ‖p‖) ≤ (r / (4 * (1 + ‖p‖))) * (1 + ‖p‖) :=
              mul_le_mul_of_nonneg_right hs_r (le_of_lt h1p_pos)
          _ = r / 4 := by field_simp [ne_of_gt h1p_pos]
      linarith

    let T_A :=
      (K.tets.filter (fun t => decide (v ∈ zhTetFinset t ∧ (zhTetFinset t ∩ Z_v).card = 3))).toFinset
    let T_B :=
      (K.tets.filter (fun t => decide (v ∈ zhTetFinset t ∧ (zhTetFinset t ∩ Z_v).card ≤ 2))).toFinset
    let pickU : Finset (Fin K.n) → Fin K.n := fun S =>
      if h : (S.erase v).Nonempty then Classical.choose h else v
    let lineOf : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℝ × ℝ := fun t =>
      let u_t := pickU (zhTetFinset t ∩ Z_v)
      let d_t := L_v (Pi.single u_t 1)
      if d_t 0 = 0 ∧ d_t 1 = 0 then (1, 0) else (- d_t 1, d_t 0)
    have hLineNe : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
        (lineOf t).1 ≠ 0 ∨ (lineOf t).2 ≠ 0 := by
      intro t
      dsimp only [lineOf]
      split_ifs with h00
      · exact Or.inl one_ne_zero
      · by_cases h1 : (L_v (Pi.single (pickU (zhTetFinset t ∩ Z_v)) 1)) 1 = 0
        · right
          intro h0
          exact h00 ⟨h0, h1⟩
        · exact Or.inl (neg_ne_zero.mpr h1)
    have hLineAnnih : ∀ t ∈ T_B, ∀ z ∈ zhSimplexCarrier K.n (zhTetFinset t ∩ Z_v),
        (lineOf t).1 * (L_v z) 0 + (lineOf t).2 * (L_v z) 1 = 0 := by
      intro t ht_B z hz
      have ht_filt := List.mem_filter.mp (List.mem_toFinset.mp ht_B)
      obtain ⟨hvt, hcard2⟩ := of_decide_eq_true ht_filt.2
      let S_t := zhTetFinset t ∩ Z_v
      have hv_St : v ∈ S_t := Finset.mem_inter.mpr ⟨hvt, hv_Zv⟩
      have hCardErase : (S_t.erase v).card ≤ 1 := by
        have h1 := Finset.card_erase_of_mem hv_St
        dsimp [S_t] at h1 ⊢
        omega
      let u_t := pickU S_t
      have hSub2 : S_t ⊆ {v, u_t} := by
        intro x hx
        by_cases hxv : x = v
        · rw [hxv]; simp
        · have hx_er : x ∈ S_t.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          have hne_er : (S_t.erase v).Nonempty := ⟨x, hx_er⟩
          have hu_er : u_t ∈ S_t.erase v := by
            dsimp [u_t, pickU]; rw [dif_pos hne_er]; exact Classical.choose_spec hne_er
          have hxu : x = u_t := Finset.card_le_one.mp hCardErase x hx_er u_t hu_er
          rw [hxu]; simp
      have hz_supp2 : ∀ i : Fin K.n, i ∉ ({v, u_t} : Finset (Fin K.n)) → z i = 0 :=
        fun i hi => hz.2.2 i (fun his => hi (hSub2 his))
      have hLz : L_v z = z u_t • L_v (Pi.single u_t 1) := by
        by_cases huv : u_t = v
        · rw [huv] at hz_supp2 ⊢
          have hPair : ({v, v} : Finset (Fin K.n)) = {v} := by simp
          have hexp := hMapExpandOn L_v {v} z (fun i hi => hz_supp2 i (by rwa [hPair]))
          rw [Finset.sum_singleton] at hexp
          exact hexp
        · have hexp := hMapExpandOn L_v {v, u_t} z hz_supp2
          have hv_not : v ∉ ({u_t} : Finset (Fin K.n)) := by simp [Ne.symm huv]
          rw [Finset.sum_insert hv_not, Finset.sum_singleton, hLv0, smul_zero, zero_add] at hexp
          exact hexp
      change (lineOf t).1 * (L_v z) 0 + (lineOf t).2 * (L_v z) 1 = 0
      rw [hLz]
      simp only [PiLp.smul_apply, smul_eq_mul]
      dsimp only [lineOf, S_t, u_t]
      split_ifs with h00
      · rw [h00.1, h00.2]; ring
      · ring

    let A_union : Set R3 :=
      ⋃ t ∈ T_A, L_v '' zhSimplexCarrier K.n (zhTetFinset t ∩ Z_v)
    have hCl_A : IsClosed A_union := by
      refine (T_A.isCompact_biUnion (fun t _ => ?_)).isClosed
      exact (hComp_simp K.n (zhTetFinset t ∩ Z_v)).image L_v.continuous_of_finiteDimensional

    have hq_in_A : q ∈ A_union := by
      by_contra hq_not_A
      let U_q : Set R3 := Metric.ball (0 : R3) r ∩ A_unionᶜ
      have hOpen_Uq : IsOpen U_q := Metric.isOpen_ball.inter hCl_A.isOpen_compl
      have hq_Uq : q ∈ U_q := ⟨by rwa [Metric.mem_ball, dist_zero_right], hq_not_A⟩
      obtain ⟨ρ, hρ_pos, hBall_Uq⟩ := Metric.isOpen_iff.mp hOpen_Uq q hq_Uq
      let lines := T_B.toList.map lineOf
      have hLinesNe : ∀ p_l ∈ lines, p_l.1 ≠ 0 ∨ p_l.2 ≠ 0 := by
        intro p_l hp_l
        rcases List.mem_map.mp hp_l with ⟨t, _, rfl⟩
        exact hLineNe t
      obtain ⟨x₀, x₁, hdist_x, hAvoid_x⟩ := hLineAvoid2D lines hLinesNe (q 0) (q 1) ρ hρ_pos
      let x_star : R3 := BraidClosure.mkR3 x₀ x₁ 0
      have hx_coord : x_star 0 = x₀ ∧ x_star 1 = x₁ ∧ x_star 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> simp [x_star, BraidClosure.mkR3]
      have hx_ball : x_star ∈ Metric.ball q ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hnsq : ‖x_star - q‖ ^ 2 = ∑ i : Fin 3, ‖(x_star - q).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x_star - q)
        rw [Fin.sum_univ_three] at hnsq
        have h0' : ‖(x_star - q).ofLp 0‖ ^ 2 = (x₀ - q 0) ^ 2 := by
          change ‖x_star 0 - q 0‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs, hx_coord.1]
        have h1' : ‖(x_star - q).ofLp 1‖ ^ 2 = (x₁ - q 1) ^ 2 := by
          change ‖x_star 1 - q 1‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs, hx_coord.2.1]
        have h2' : ‖(x_star - q).ofLp 2‖ ^ 2 = 0 := by
          change ‖x_star 2 - q 2‖ ^ 2 = 0
          rw [hx_coord.2.2, hq2]; norm_num
        rw [h0', h1', h2'] at hnsq
        have hsq_lt : ‖x_star - q‖ ^ 2 < ρ ^ 2 := by linarith
        nlinarith [norm_nonneg (x_star - q)]
      have hx_Uq : x_star ∈ U_q := hBall_Uq hx_ball
      have hx_star_img : x_star ∈ L_v '' K.closedStar v :=
        hHalfBall ⟨hx_Uq.1, by rw [hx_coord.2.2]⟩
      rcases hx_star_img with ⟨z_star, ⟨t_star, ht_star, hvt_star, hz_star⟩, hLz_star⟩
      obtain ⟨hCard3_le, hLoc_star⟩ := hZeroSliceTet t_star ht_star hvt_star
      have hz_in_Z : z_star ∈ zhSimplexCarrier K.n (zhTetFinset t_star ∩ Z_v) :=
        hLoc_star z_star hz_star (by rw [hLz_star, hx_coord.2.2])
      by_cases hCard_le2 : (zhTetFinset t_star ∩ Z_v).card ≤ 2
      · have ht_in_TB : t_star ∈ T_B :=
          List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨ht_star, decide_eq_true ⟨hvt_star, hCard_le2⟩⟩)
        have hZeroLine := hLineAnnih t_star ht_in_TB z_star hz_in_Z
        rw [hLz_star, hx_coord.1, hx_coord.2.1] at hZeroLine
        have hMemLines : lineOf t_star ∈ lines :=
          List.mem_map.mpr ⟨t_star, Finset.mem_toList.mpr ht_in_TB, rfl⟩
        exact hAvoid_x (lineOf t_star) hMemLines hZeroLine
      · have hCard_eq3 : (zhTetFinset t_star ∩ Z_v).card = 3 := by omega
        have ht_in_TA : t_star ∈ T_A :=
          List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨ht_star, decide_eq_true ⟨hvt_star, hCard_eq3⟩⟩)
        apply hx_Uq.2
        simp only [A_union, Set.mem_iUnion]
        exact ⟨t_star, ht_in_TA, z_star, hz_in_Z, hLz_star⟩

    simp only [A_union, Set.mem_iUnion] at hq_in_A
    rcases hq_in_A with ⟨t_a, ht_TA, z_a, hz_a, hLz_a⟩
    have ht_filt := List.mem_filter.mp (List.mem_toFinset.mp ht_TA)
    have ht_a : t_a ∈ K.tets := ht_filt.1
    obtain ⟨hvt_a, hcard_a⟩ := of_decide_eq_true ht_filt.2
    let f_a := zhTetFinset t_a ∩ Z_v
    have hf_sub_a : f_a ⊆ zhTetFinset t_a := Finset.inter_subset_left
    have hv_fa : v ∈ f_a := Finset.mem_inter.mpr ⟨hvt_a, hv_Zv⟩
    have hz_a_star : z_a ∈ K.closedStar v :=
      ⟨t_a, ht_a, hvt_a, hSimpMono hf_sub_a hz_a⟩
    have hws_eq_za : w_s = z_a := hInjLv hws_star hz_a_star hLz_a.symm
    have hw_fa : w ∈ zhSimplexCarrier K.n f_a := by
      refine ⟨hw_tw.1, hw_tw.2.1, ?_⟩
      intro i hi
      have hza_i : w_s i = 0 := hws_eq_za ▸ hz_a.2.2 i hi
      change (1 - s) * (Pi.single v (1 : ℝ) : Fin K.n → ℝ) i + s * w i = 0 at hza_i
      have h1s_pos : 0 < 1 - s := by linarith
      have hps_nn : 0 ≤ (Pi.single v (1 : ℝ) : Fin K.n → ℝ) i := hSingleNonneg v i
      have hwi_nn : 0 ≤ w i := hw_tw.1 i
      nlinarith
    have hAll0_fa : ∀ u ∈ f_a, (L_v (Pi.single u 1)) 2 = 0 :=
      fun u hu => (hMemZv u).mp (Finset.mem_inter.mp hu).2
    have hbf_fa : K.isBdryFace f_a :=
      (((hFaceCore f_a v t_a hcard_a hv_fa ht_a hf_sub_a).2 hv_bdry).1 hAll0_fa).1
    exact ⟨f_a, hbf_fa, hw_fa⟩

  have hBdryEq : K.bdryCarrier = B_set := Set.Subset.antisymm hBdrySubB hBSubBdry

  
  
  
  have hBdryVertIff : ∀ v : Fin K.n,
      isBdryV v ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f := by
    intro v
    constructor
    · intro hv
      obtain ⟨t_v, ht_v, hvt_v⟩ := hCore.2.2.2.1 v
      have hev_star : Pi.single v (1 : ℝ) ∈ K.closedStar v :=
        ⟨t_v, ht_v, hvt_v, hSingleMemSimp hvt_v⟩
      have hLv2_0 : (L_star v (Pi.single v 1)) 2 = 0 := by
        rw [(hSys.2.2 v).1]; rfl
      have hev_B : Pi.single v (1 : ℝ) ∈ B_set :=
        (((hSys.2.2 v).2.2.2 hv).1 _ hev_star).2.mp hLv2_0
      rw [← hBdryEq] at hev_B
      rcases hev_B with ⟨f, hbf, hev_f⟩
      refine ⟨f, hbf, ?_⟩
      by_contra hv_not_f
      have h10 := hev_f.2.2 v hv_not_f
      simp at h10
    · rintro ⟨f, hbf, hv_f⟩
      have hev_bdry : Pi.single v (1 : ℝ) ∈ K.bdryCarrier :=
        ⟨f, hbf, hSingleMemSimp hv_f⟩
      rw [hBdryEq] at hev_bdry
      exact hSys.2.1 _ hev_bdry v (by simp)

  have hCubeSubBall : ∀ r : ℝ, 0 < r → closedCube3 (r / 2) ⊆ Metric.ball (0 : R3) r := by
    intro r hr x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (r / 2) ^ 2 := by
      intro i; have hi := hx i; nlinarith [abs_nonneg (x i)]
    have hnsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnsq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2'] at hnsq
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hlt : ‖x‖ ^ 2 < r ^ 2 := by
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    nlinarith [norm_nonneg x]

  refine ⟨⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hMult, hCore.2.2.2.2, ?_⟩, hBdryEq⟩
  intro v
  refine ⟨?_, ?_⟩
  · intro hNoBdryFace
    have hnotB : ¬ isBdryV v := by
      intro hv
      obtain ⟨f, hbf, hvf⟩ := (hBdryVertIff v).mp hv
      exact hNoBdryFace f hbf hvf
    obtain ⟨r, hr, hBall⟩ := (hSys.2.2 v).2.2.1 hnotB
    exact (hStarCharts K v (L_star v) (r / 2)
      hCore.2.1 hCore.2.2.1 (hCore.2.2.2.1 v) (by linarith)
      (hSys.2.2 v).1 (hSys.2.2 v).2.1 (hDet v)).1
      (Set.Subset.trans (hCubeSubBall r hr) hBall)
  · intro hExBdryFace
    have hv : isBdryV v := (hBdryVertIff v).mpr hExBdryFace
    obtain ⟨hZ, r, hr, hHalfBall⟩ := (hSys.2.2 v).2.2.2 hv
    refine (hStarCharts K v (L_star v) (r / 2)
      hCore.2.1 hCore.2.2.1 (hCore.2.2.2.1 v) (by linarith)
      (hSys.2.2 v).1 (hSys.2.2 v).2.1 (hDet v)).2 ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hZ w hw).1
    · rintro x ⟨hxC, hx2⟩
      exact hHalfBall ⟨hCubeSubBall r hr hxC, hx2⟩
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hBdryEq]
      exact ⟨fun ⟨hw, hb⟩ => ⟨hw, (hZ w hw).2.mpr hb⟩,
             fun ⟨hw, hz0⟩ => ⟨hw, (hZ w hw).2.mp hz0⟩⟩


theorem zh_ref_split_cells_and_subtet_mesh : (∀ (M : ZHCombMan3) (γ₀ : ℝ → (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier →
      IsZHNullhomotopicLoopIn M.carrier γ₀ →
      ∃ (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (C₀ : Set (Fin M.n → ℝ))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3),
        ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) ∧
        IsZHNullhomotopicLoopIn C₀ γ₀) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh ∧
      ZHRawStarRefinementSpec M C₀ δ_mesh (zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh)) →
    ∀ (M : ZHCombMan3)
      (extraPlanes : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (R3 × ℝ))
      (δ_mesh : ℝ),
      IsZHOrientablePLMan3 M →
      IsPreconnected M.carrier →
      M.bdryCarrier.Nonempty →
      0 < δ_mesh →
      ∃ (K_raw : ZHCombMan3)
        (ι_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
        (L_raw : Fin K_raw.n → ((Fin K_raw.n → ℝ) →ₗ[ℝ] R3)),
        IsOMFGMan3Core K_raw ∧
        Set.InjOn ι_raw K_raw.carrier ∧
        ι_raw '' K_raw.carrier = M.carrier ∧
        (∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
          ‖ι_raw (Pi.single u 1) - ι_raw (Pi.single v 1)‖ < δ_mesh) ∧
        (∀ u : Fin K_raw.n,
          let z_u := ι_raw (Pi.single u 1)
          L_raw u (Pi.single u 1) = 0 ∧
          Set.InjOn (L_raw u) (K_raw.closedStar u) ∧
          (z_u ∉ M.bdryCarrier →
            ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_raw u '' K_raw.closedStar u) ∧
          (z_u ∈ M.bdryCarrier →
            (∀ w ∈ K_raw.closedStar u,
              0 ≤ (L_raw u w) 2 ∧ ((L_raw u w) 2 = 0 ↔ ι_raw w ∈ M.bdryCarrier)) ∧
            ∃ r : ℝ, 0 < r ∧
              {x : R3 | x ∈ Metric.ball (0 : R3) r ∧ 0 ≤ x 2} ⊆ L_raw u '' K_raw.closedStar u)) ∧
        (∀ q ∈ K_raw.tets,
          ∃ (t_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (A_sub : R3 →ᵃ[ℝ] R3),
            t_M ∈ M.tets ∧
            Function.Injective A_sub ∧
            A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
            (∀ u ∈ stdTetSet3,
              ι_raw (zhStdTetEmbed K_raw.n q u) = zhStdTetEmbed M.n t_M (A_sub u)) ∧
            (∀ p ∈ extraPlanes t_M,
              (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
              (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u)))) :=
by
  classical
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    have hx_p := hx p hp
    have hy_p := hy p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_p ha) (mul_le_mul_of_nonneg_left hy_p hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p)⟩

  have hUnionClosed : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]
      exact isClosed_empty
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: Ls, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Ls, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      exact (hCellClosed H).union ih

  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hCA hA hB
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hNotSub : ¬ (interior (A ∪ B) ⊆ A) := by
      intro hSub
      have hzA : z ∈ interior A := interior_maximal hSub isOpen_interior hz
      rw [hA] at hzA
      exact hzA
    obtain ⟨w, hw_int, hw_notA⟩ := Set.not_subset.mp hNotSub
    have hSubB : interior (A ∪ B) \ A ⊆ B := by
      intro y hy
      exact (interior_subset hy.1).resolve_left hy.2
    have hwB : w ∈ interior B :=
      interior_maximal hSubB (isOpen_interior.sdiff hCA) ⟨hw_int, hw_notA⟩
    rw [hB] at hwB
    exact hwB

  have hEmptyCellsUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L hAll
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq, interior_empty]
    | cons H Ls ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: Ls, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ Ls, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      exact hEmptyIntUnion (hCellClosed H) (hAll H (by simp))
        (ih (fun H' hH' => hAll H' (by simp [hH'])))

  have hPartRegClosed : ∀ {X : Set R3} {L : List PolyCell3},
      IsPolyCellPartition X L → X ⊆ closure (interior X) := by
    intro X L hPart x hx
    have hx' : ∃ H ∈ L, x ∈ polyCellSet H := by
      rw [hPart.2.2] at hx
      exact hx
    rcases hx' with ⟨H, hH, hxH⟩
    have hSubH : polyCellSet H ⊆ X := by
      intro y hy
      rw [hPart.2.2]
      exact ⟨H, hH, hy⟩
    have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
      rw [(hCellConvex H).closure_interior_eq_closure_of_nonempty_interior (hPart.1 H hH),
        (hCellClosed H).closure_eq]
    exact closure_mono (interior_mono hSubH) (hClEq.symm ▸ hxH)

  let keepPred : PolyCell3 → Bool := fun H => decide (interior (polyCellSet H)).Nonempty

  have hFilterNonemptyEq : ∀ {X : Set R3} (L : List PolyCell3),
      X ⊆ closure (interior X) →
      X = {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} →
      X = {x : R3 | ∃ H ∈ L.filter keepPred, x ∈ polyCellSet H} := by
    intro X L hReg hCov
    let L_pos := L.filter keepPred
    let L_zero := L.filter (fun H => !keepPred H)
    let U_pos : Set R3 := {x : R3 | ∃ H ∈ L_pos, x ∈ polyCellSet H}
    let U_zero : Set R3 := {x : R3 | ∃ H ∈ L_zero, x ∈ polyCellSet H}
    have hPosSubX : U_pos ⊆ X := by
      rintro x ⟨H, hH, hxH⟩
      rw [hCov]
      exact ⟨H, (List.mem_filter.mp hH).1, hxH⟩
    have hXSubUnion : X ⊆ U_pos ∪ U_zero := by
      intro x hx
      have hx' : ∃ H ∈ L, x ∈ polyCellSet H := by
        rw [hCov] at hx
        exact hx
      rcases hx' with ⟨H, hH, hxH⟩
      cases hkp : keepPred H
      · right
        exact ⟨H, List.mem_filter.mpr ⟨hH, by simp [hkp]⟩, hxH⟩
      · left
        exact ⟨H, List.mem_filter.mpr ⟨hH, hkp⟩, hxH⟩
    have hZeroInt : interior U_zero = ∅ := by
      refine hEmptyCellsUnion L_zero (fun H hH => ?_)
      have hnot : (!keepPred H) = true := (List.mem_filter.mp hH).2
      have hfalse : keepPred H = false := by revert hnot; cases keepPred H <;> simp
      have hne : ¬ (interior (polyCellSet H)).Nonempty := by
        intro hne_pos
        have htrue : keepPred H = true := decide_eq_true hne_pos
        rw [htrue] at hfalse
        cases hfalse
      exact Set.not_nonempty_iff_eq_empty.mp hne
    have hIntSubPos : interior X ⊆ U_pos := by
      intro z hz
      by_contra hz_not
      have hSubZ : interior X \ U_pos ⊆ U_zero := by
        intro y hy
        exact (hXSubUnion (interior_subset hy.1)).resolve_left hy.2
      have hzZ : z ∈ interior U_zero :=
        interior_maximal hSubZ (isOpen_interior.sdiff (hUnionClosed L_pos)) ⟨hz, hz_not⟩
      rw [hZeroInt] at hzZ
      exact hzZ
    exact Set.Subset.antisymm (hReg.trans (closure_minimal hIntSubPos (hUnionClosed L_pos))) hPosSubX

  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))

  have hFinToPairwise : ∀ (L : List PolyCell3),
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) →
      L.Pairwise DisjInt := by
    intro L hFin
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [DisjInt] using hFin ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ne_of_val_ne (ne_of_lt hij))

  have hPairwiseToFin : ∀ (L : List PolyCell3),
      L.Pairwise DisjInt →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPw i j hij
    have hGet := List.pairwise_iff_getElem.mp hPw
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · simpa [DisjInt] using hGet i.val j.val i.isLt j.isLt hlt
    · exact False.elim (hij (Fin.ext heq))
    · simpa [DisjInt] using (hGet j.val i.val j.isLt i.isLt hgt).symm

  have hOppHalfDisj : ∀ (p : R3 × ℝ), p.1 ≠ 0 →
      Disjoint (interior {x : R3 | inner ℝ p.1 x ≤ p.2})
               (interior {x : R3 | inner ℝ (-p.1) x ≤ -p.2}) := by
    intro p hp_ne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle₁ := interior_subset hx₁
    change inner ℝ p.1 x ≤ p.2 at hle₁
    have hle₂ := interior_subset hx₂
    change inner ℝ (-p.1) x ≤ -p.2 at hle₂
    rw [inner_neg_left] at hle₂
    have hx_eq : inner ℝ p.1 x = p.2 := by linarith
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
    have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
    let ε : ℝ := r / (2 * ‖p.1‖)
    have hε_pos : 0 < ε := div_pos hr_pos (by linarith)
    let y : R3 := x + ε • p.1
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = ε • p.1 := by dsimp [y]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hEqR : ε * ‖p.1‖ = r / 2 := by
        dsimp [ε]
        field_simp [ne_of_gt hnorm_pos]
      linarith
    have hy_le := interior_subset (hBall hy_ball)
    change inner ℝ p.1 y ≤ p.2 at hy_le
    have hy_val : inner ℝ p.1 y = p.2 + ε * (‖p.1‖ ^ 2) := by
      dsimp [y]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_eq]
    have hpos_term : 0 < ε * (‖p.1‖ ^ 2) := mul_pos hε_pos (sq_pos_of_pos hnorm_pos)
    linarith

  let splitOne : (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun p L =>
      if p.1 = 0 then L
      else (L.map (fun H => H ++ [p]) ++ L.map (fun H => H ++ [(-p.1, -p.2)])).filter keepPred

  have hSplitOne : ∀ {X : Set R3} {L : List PolyCell3} (p : R3 × ℝ),
      IsPolyCellPartition X L →
      IsPolyCellPartition X (splitOne p L) ∧
      (∀ H' ∈ splitOne p L, ∃ H ∈ L, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ splitOne p L,
        (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x)) := by
    intro X L p hPart
    by_cases hp0 : p.1 = 0
    · have hEq : splitOne p L = L := by simp [splitOne, hp0]
      rw [hEq]
      refine ⟨hPart, fun H' hH' => ⟨H', hH', Set.Subset.rfl⟩, fun H' _ => ?_⟩
      rcases le_total (0 : ℝ) p.2 with h0le | hle0
      · left; intro x _; rw [hp0, inner_zero_left]; exact h0le
      · right; intro x _; rw [hp0, inner_zero_left]; exact hle0
    · have hEq : splitOne p L =
          (L.map (fun H => H ++ [p]) ++ L.map (fun H => H ++ [(-p.1, -p.2)])).filter keepPred := by
        simp [splitOne, hp0]
      let raw := L.map (fun H => H ++ [p]) ++ L.map (fun H => H ++ [(-p.1, -p.2)])
      have hSubApp : ∀ (H : PolyCell3) (q : R3 × ℝ),
          polyCellSet (H ++ [q]) ⊆ polyCellSet H := by
        intro H q
        rw [hCellAppend]
        exact Set.inter_subset_left
      have hSubRight : ∀ (H : PolyCell3) (q : R3 × ℝ),
          polyCellSet (H ++ [q]) ⊆ {x : R3 | inner ℝ q.1 x ≤ q.2} := by
        intro H q x hx
        exact hx q (by simp)
      have hPwL : L.Pairwise DisjInt := hFinToPairwise L hPart.2.1
      have hPwMap : ∀ q : R3 × ℝ, (L.map (fun H => H ++ [q])).Pairwise DisjInt := by
        intro q
        rw [List.pairwise_map]
        exact hPwL.imp (fun {H₁ H₂} hD =>
          hD.mono (interior_mono (hSubApp H₁ q)) (interior_mono (hSubApp H₂ q)))
      have hPwRaw : raw.Pairwise DisjInt := by
        dsimp [raw]
        rw [List.pairwise_append]
        refine ⟨hPwMap p, hPwMap (-p.1, -p.2), ?_⟩
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨H₁, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨H₂, _, rfl⟩
        exact (hOppHalfDisj p hp0).mono
          (interior_mono (hSubRight H₁ p))
          (interior_mono (hSubRight H₂ (-p.1, -p.2)))
      have hRawCov : X = {x : R3 | ∃ H' ∈ raw, x ∈ polyCellSet H'} := by
        ext x
        constructor
        · intro hx
          have hx' : ∃ H ∈ L, x ∈ polyCellSet H := by
            rw [hPart.2.2] at hx
            exact hx
          rcases hx' with ⟨H, hH, hxH⟩
          rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
          · refine ⟨H ++ [p], List.mem_append_left _ (List.mem_map.mpr ⟨H, hH, rfl⟩), ?_⟩
            rw [hCellAppend]
            exact ⟨hxH, fun q hq => by simp at hq; subst hq; exact hle⟩
          · refine ⟨H ++ [(-p.1, -p.2)],
              List.mem_append_right _ (List.mem_map.mpr ⟨H, hH, rfl⟩), ?_⟩
            rw [hCellAppend]
            refine ⟨hxH, fun q hq => ?_⟩
            simp at hq; subst hq
            dsimp
            rw [inner_neg_left]
            linarith
        · rintro ⟨H', hH', hxH'⟩
          rw [hPart.2.2]
          rcases List.mem_append.mp hH' with hm₁ | hm₂
          · rcases List.mem_map.mp hm₁ with ⟨H, hH, rfl⟩
            exact ⟨H, hH, hSubApp H p hxH'⟩
          · rcases List.mem_map.mp hm₂ with ⟨H, hH, rfl⟩
            exact ⟨H, hH, hSubApp H (-p.1, -p.2) hxH'⟩
      have hFiltCov : X = {x : R3 | ∃ H' ∈ raw.filter keepPred, x ∈ polyCellSet H'} :=
        hFilterNonemptyEq raw (hPartRegClosed hPart) hRawCov
      have hFiltPart : IsPolyCellPartition X (raw.filter keepPred) := by
        refine ⟨?_, hPairwiseToFin _ (List.Pairwise.filter keepPred hPwRaw), hFiltCov⟩
        intro H' hH'
        exact of_decide_eq_true (List.mem_filter.mp hH').2
      rw [hEq]
      refine ⟨hFiltPart, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_append.mp (List.mem_filter.mp hH').1 with hm₁ | hm₂
        · rcases List.mem_map.mp hm₁ with ⟨H, hH, rfl⟩
          exact ⟨H, hH, hSubApp H p⟩
        · rcases List.mem_map.mp hm₂ with ⟨H, hH, rfl⟩
          exact ⟨H, hH, hSubApp H (-p.1, -p.2)⟩
      · intro H' hH'
        rcases List.mem_append.mp (List.mem_filter.mp hH').1 with hm₁ | hm₂
        · rcases List.mem_map.mp hm₁ with ⟨H, _, rfl⟩
          exact Or.inl (fun x hx => hSubRight H p hx)
        · rcases List.mem_map.mp hm₂ with ⟨H, _, rfl⟩
          right
          intro x hx
          have hneg : inner ℝ (-p.1) x ≤ -p.2 := hSubRight H (-p.1, -p.2) hx
          rw [inner_neg_left] at hneg
          linarith

  let splitMany : List (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun ps L₀ => ps.foldr splitOne L₀

  have hSplitMany : ∀ {X : Set R3} {L₀ : List PolyCell3} (ps : List (R3 × ℝ)),
      IsPolyCellPartition X L₀ →
      IsPolyCellPartition X (splitMany ps L₀) ∧
      (∀ H' ∈ splitMany ps L₀, ∃ H ∈ L₀, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ p ∈ ps, ∀ H' ∈ splitMany ps L₀,
        (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x)) := by
    intro X L₀ ps hPart₀
    induction ps with
    | nil =>
      exact ⟨hPart₀, fun H' hH' => ⟨H', hH', Set.Subset.rfl⟩,
        fun p hp => by simp at hp⟩
    | cons p ps ih =>
      obtain ⟨hPartTail, hParentTail, hSignTail⟩ := ih
      obtain ⟨hPartHead, hParentHead, hSignHead⟩ := hSplitOne p hPartTail
      refine ⟨hPartHead, ?_, ?_⟩
      · intro H' hH'
        obtain ⟨H_mid, hH_mid, hSub₁⟩ := hParentHead H' hH'
        obtain ⟨H, hH, hSub₂⟩ := hParentTail H_mid hH_mid
        exact ⟨H, hH, hSub₁.trans hSub₂⟩
      · intro q hq H' hH'
        rcases List.mem_cons.mp hq with rfl | hq_tl
        · exact hSignHead H' hH'
        · obtain ⟨H_mid, hH_mid, hSub₁⟩ := hParentHead H' hH'
          rcases hSignTail q hq_tl H_mid hH_mid with hL | hR
          · exact Or.inl (fun x hx => hL x (hSub₁ hx))
          · exact Or.inr (fun x hx => hR x (hSub₁ hx))

  have hStdEmbedExpand : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      zhStdTetEmbed n t u =
        (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
        u 0 • Pi.single t.2.1 (1 : ℝ) +
        u 1 • Pi.single t.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t.2.2.2 (1 : ℝ) := by
    intro n t u
    simp [zhStdTetEmbed, zhTetBaryComb]

  intro hClopenStar hArrPoset hBuildRef M extraPlanes δ_mesh hMan hPre hBdryNe hδ
  obtain ⟨b₀, f_b, hf_b, hb₀_f⟩ := hBdryNe
  have hlen_fb : 0 < (M.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length := by
    rw [hf_b.2]; decide
  obtain ⟨t_b, ht_b_filt⟩ := List.exists_mem_of_length_pos hlen_fb
  have ht_b_M : t_b ∈ M.tets := (List.mem_filter.mp ht_b_filt).1
  have hf_b_sub : f_b ⊆ zhTetFinset t_b := of_decide_eq_true (List.mem_filter.mp ht_b_filt).2
  have hb₀_carr : b₀ ∈ M.carrier :=
    ⟨t_b, ht_b_M, hb₀_f.1, hb₀_f.2.1, fun i hi => hb₀_f.2.2 i (fun hif => hi (hf_b_sub hif))⟩
  let γ₀ : ℝ → (Fin M.n → ℝ) := fun _ => b₀
  have hNull₀ : IsZHNullhomotopicLoopIn M.carrier γ₀ :=
    ⟨fun _ => b₀, b₀, hb₀_carr, continuousOn_const,
      fun _ _ _ _ => hb₀_carr, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨T₀, C₀, φ_star, cells_vt, hClopen₀, hMaps₀, _⟩ :=
    hClopenStar M γ₀ hMan continuousOn_const (fun _ _ => ⟨f_b, hf_b, hb₀_f⟩) hNull₀
  have hb₀_C₀ : b₀ ∈ C₀ :=
    (hMaps₀ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).1
  rcases hClopen₀ with
    ⟨hT₀_ne, hT₀_nodup, hT₀_mem_card, hT₀_sat, hT₀_ori,
     hC₀_def, hC₀_sub, hC₀_comp, hC₀_pre, hCells_vt₀, hInj_φ, hBalls_φ⟩

  have hSimpClosed : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
    intro s
    have h1 : IsClosed {w : Fin M.n → ℝ | ∀ i : Fin M.n, 0 ≤ w i} := by
      have hEq : {w : Fin M.n → ℝ | ∀ i : Fin M.n, 0 ≤ w i} = ⋂ i : Fin M.n, {w | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have h2 : IsClosed {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
    have h3 : IsClosed {w : Fin M.n → ℝ | ∀ i : Fin M.n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin M.n → ℝ | ∀ i : Fin M.n, i ∉ s → w i = 0} =
          ⋂ i : Fin M.n, ⋂ (_ : i ∉ s), {w | w i = 0} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i =>
        isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const))
    exact h1.inter (h2.inter h3)

  have hTetListClosed : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      IsClosed {w : Fin M.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
    intro L
    induction L with
    | nil =>
      have hEq : {w : Fin M.n → ℝ |
          ∃ t ∈ ([] : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
            w ∈ zhSimplexCarrier M.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      rw [hEq]
      exact isClosed_empty
    | cons t ts ih =>
      have hEq : {w : Fin M.n → ℝ | ∃ t' ∈ t :: ts, w ∈ zhSimplexCarrier M.n (zhTetFinset t')} =
          zhSimplexCarrier M.n (zhTetFinset t) ∪
            {w : Fin M.n → ℝ | ∃ t' ∈ ts, w ∈ zhSimplexCarrier M.n (zhTetFinset t')} := by
        ext w; simp
      rw [hEq]
      exact (hSimpClosed (zhTetFinset t)).union ih

  let T₁ := M.tets.filter (fun t => decide (t ∉ T₀))
  let C₁ : Set (Fin M.n → ℝ) :=
    {w : Fin M.n → ℝ | ∃ t ∈ T₁, w ∈ zhSimplexCarrier M.n (zhTetFinset t)}
  have hCl_C₀ : IsClosed C₀ := hC₀_comp.isClosed
  have hCl_C₁ : IsClosed C₁ := hTetListClosed T₁
  have hSubUnion : M.carrier ⊆ C₀ ∪ C₁ := by
    rintro w ⟨t, ht, hw⟩
    by_cases ht₀ : t ∈ T₀
    · left; rw [hC₀_def]; exact ⟨t, ht₀, hw⟩
    · right; exact ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ht₀⟩, hw⟩
  have hDisj_C₀C₁ : M.carrier ∩ (C₀ ∩ C₁) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨_, hw₀_C, hw₁_C⟩
    rw [hC₀_def] at hw₀_C
    rcases hw₀_C with ⟨t₀, ht₀, hw₀⟩
    rcases hw₁_C with ⟨t₁, ht₁_filt, hw₁⟩
    have ht₁_M : t₁ ∈ M.tets := (List.mem_filter.mp ht₁_filt).1
    have ht₁_not : t₁ ∉ T₀ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
    have hExPos : ∃ v : Fin M.n, 0 < w v := by
      by_contra hAllLe
      have hZero : ∀ v : Fin M.n, w v = 0 :=
        fun v => le_antisymm (not_lt.mp (fun hv => hAllLe ⟨v, hv⟩)) (hw₀.1 v)
      have hSum0 : ∑ v : Fin M.n, w v = 0 := Finset.sum_eq_zero (fun v _ => hZero v)
      linarith [hw₀.2.1]
    rcases hExPos with ⟨v, hwv_pos⟩
    have hv₀ : v ∈ zhTetFinset t₀ := by
      by_contra hnv
      linarith [hw₀.2.2 v hnv]
    have hv₁ : v ∈ zhTetFinset t₁ := by
      by_contra hnv
      linarith [hw₁.2.2 v hnv]
    exact ht₁_not (hT₀_sat t₁ ht₁_M v hv₁ ⟨t₀, ht₀, hv₀⟩)
  have hC₀_eq_carr : C₀ = M.carrier := by
    refine Set.Subset.antisymm hC₀_sub ?_
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre)
        C₀ C₁ hCl_C₀ hCl_C₁ hSubUnion hDisj_C₀C₁ with hSub₀ | hSub₁
    · exact hSub₀
    · exfalso
      have hb₀_mem : b₀ ∈ M.carrier ∩ (C₀ ∩ C₁) := ⟨hb₀_carr, hb₀_C₀, hSub₁ hb₀_carr⟩
      rw [hDisj_C₀C₁] at hb₀_mem
      exact hb₀_mem

  have hEmbedAff4 : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (c₀ c₁ c₂ c₃ : ℝ) (Q₀ Q₁ Q₂ Q₃ : R3),
      c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • zhStdTetEmbed M.n t Q₀ + c₁ • zhStdTetEmbed M.n t Q₁ +
      c₂ • zhStdTetEmbed M.n t Q₂ + c₃ • zhStdTetEmbed M.n t Q₃ =
        zhStdTetEmbed M.n t (c₀ • Q₀ + c₁ • Q₁ + c₂ • Q₂ + c₃ • Q₃) := by
    intro t c₀ c₁ c₂ c₃ Q₀ Q₁ Q₂ Q₃ hc
    have hc0 : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
    rw [hc0, hStdEmbedExpand, hStdEmbedExpand, hStdEmbedExpand, hStdEmbedExpand, hStdEmbedExpand]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  let cells'_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3 :=
    fun v t => splitMany (extraPlanes t) (cells_vt v t)
  have hClopen' : ZHClopenStarChartSpec M T₀ C₀ φ_star cells'_vt := by
    refine ⟨hT₀_ne, hT₀_nodup, hT₀_mem_card, hT₀_sat, hT₀_ori,
      hC₀_def, hC₀_sub, hC₀_comp, hC₀_pre, ?_, hInj_φ, hBalls_φ⟩
    intro t ht v hv
    obtain ⟨hPart₀, hAff₀⟩ := hCells_vt₀ t ht v hv
    obtain ⟨hPart', hParent', _⟩ := hSplitMany (extraPlanes t) hPart₀
    refine ⟨hPart', ?_⟩
    intro H' hH'
    obtain ⟨H, hH, hSub⟩ := hParent' H' hH'
    obtain ⟨A, hEqA⟩ := hAff₀ H hH
    exact ⟨A, hEqA.mono hSub⟩

  obtain ⟨hGlue, hRef⟩ := hBuildRef M T₀ C₀ φ_star cells'_vt δ_mesh hClopen' hδ

  suffices hSealed :
      ∀ (M_grid : ℕ)
        (planes_of : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (R3 × ℝ))
        (ch_of : (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
          Finset (ArrSign (planes_of t).length))
        (K₀ : ZHLoopMan3 M.n)
        (idxOf : (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) → t ∈ T₀ →
          Fin (arrBuildCombMan3 (planes_of t) 2 (ch_of t)).n → Fin K₀.n),
        K₀.tets = T₀.attach.flatMap (fun ⟨t, ht⟩ =>
          (arrBuildCombMan3 (planes_of t) 2 (ch_of t)).tets.map (zhRefMapTet4 (idxOf t ht))) →
        (∀ t ∈ T₀, HasCubeGridPlanes (planes_of t) 2 (2 * M_grid)) →
        (∀ t ∈ T₀,
          (ch_of t).Nonempty ∧
          (∀ τ ∈ ch_of t,
            τ ∈ arrRealizable (planes_of t) 2 ∧
            arrRank (planes_of t) τ = 3 ∧
            arrBary (planes_of t) 2 τ ∈ wtOpenTet3 ∧
            arrClosedFace (planes_of t) 2 τ ⊆ stdTetSet3)) →
        (∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
           (v : Fin (arrBuildCombMan3 (planes_of t) 2 (ch_of t)).n),
          K₀.baseVert (idxOf t ht v) =
            zhStdTetEmbed M.n t ((arrBuildCombMan3 (planes_of t) 2 (ch_of t)).pos v)) →
        (∀ t ∈ T₀, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells'_vt v t, ∀ p ∈ H,
          p.1 ≠ 0 → p ∈ planes_of t) →
        ZHRawStarRefinementSpec M C₀ δ_mesh K₀ →
        ∃ (K_raw : ZHCombMan3)
          (ι_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
          (L_raw : Fin K_raw.n → ((Fin K_raw.n → ℝ) →ₗ[ℝ] R3)),
          IsOMFGMan3Core K_raw ∧
          Set.InjOn ι_raw K_raw.carrier ∧
          ι_raw '' K_raw.carrier = M.carrier ∧
          (∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
            ‖ι_raw (Pi.single u 1) - ι_raw (Pi.single v 1)‖ < δ_mesh) ∧
          (∀ u : Fin K_raw.n,
            let z_u := ι_raw (Pi.single u 1)
            L_raw u (Pi.single u 1) = 0 ∧
            Set.InjOn (L_raw u) (K_raw.closedStar u) ∧
            (z_u ∉ M.bdryCarrier →
              ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_raw u '' K_raw.closedStar u) ∧
            (z_u ∈ M.bdryCarrier →
              (∀ w ∈ K_raw.closedStar u,
                0 ≤ (L_raw u w) 2 ∧ ((L_raw u w) 2 = 0 ↔ ι_raw w ∈ M.bdryCarrier)) ∧
              ∃ r : ℝ, 0 < r ∧
                {x : R3 | x ∈ Metric.ball (0 : R3) r ∧ 0 ≤ x 2} ⊆ L_raw u '' K_raw.closedStar u)) ∧
          (∀ q ∈ K_raw.tets,
            ∃ (t_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (A_sub : R3 →ᵃ[ℝ] R3),
              t_M ∈ M.tets ∧
              Function.Injective A_sub ∧
              A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
              (∀ u ∈ stdTetSet3,
                ι_raw (zhStdTetEmbed K_raw.n q u) = zhStdTetEmbed M.n t_M (A_sub u)) ∧
              (∀ p ∈ extraPlanes t_M,
                (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
                (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u)))) by
    rcases hGlue with ⟨hG1, hG2, _, hG4, _, hG6⟩
    exact hSealed
      (zhRefGridM δ_mesh)
      (zhRefTetPlanes (zhRefGridM δ_mesh) (zhRefFuncList M.n (zhRefGridM δ_mesh) T₀ cells'_vt))
      (zhRefTetChambers (zhRefGridM δ_mesh) (zhRefFuncList M.n (zhRefGridM δ_mesh) T₀ cells'_vt))
      (zhRefBuildRaw M T₀ φ_star cells'_vt δ_mesh)
      (zhRefVertIdx (zhRefGridM δ_mesh) (zhRefFuncList M.n (zhRefGridM δ_mesh) T₀ cells'_vt) T₀)
      rfl
      hG1
      (fun t ht => ⟨(hG2 t ht).1, (hG2 t ht).2.1⟩)
      (fun t ht v => (hG4 t ht).2 v)
      hG6
      hRef

  intro M_grid planes_of ch_of K₀ idxOf hK₀_tets hG1 hG2 hG4 hG6 hRef
  rcases hRef with ⟨hR_ne, hR_nodup, hR_card, hR_cov, hR_ori, hR_inj, hR_img, hR_mesh, hR_star⟩
  let K_raw : ZHCombMan3 := { n := K₀.n, tets := K₀.tets }
  let ι_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) :=
    { toFun := K₀.baseMap
      map_add' := fun x y => by
        dsimp [ZHLoopMan3.baseMap]
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        dsimp [ZHLoopMan3.baseMap]
        simp only [mul_smul, Finset.smul_sum] }
  let L_raw : Fin K_raw.n → ((Fin K_raw.n → ℝ) →ₗ[ℝ] R3) := fun u =>
    { toFun := fun w => ∑ i : Fin K₀.n, (w i) • (K₀.starPos u i - K₀.starPos u u)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

  have hι_single : ∀ u : Fin K_raw.n, ι_raw (Pi.single u 1) = K₀.baseVert u := by
    intro u
    change ∑ i : Fin K₀.n, (Pi.single u (1 : ℝ) : Fin K₀.n → ℝ) i • K₀.baseVert i = K₀.baseVert u
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ u))

  have hL_single : ∀ u : Fin K_raw.n, L_raw u (Pi.single u 1) = 0 := by
    intro u
    change ∑ i : Fin K₀.n,
      (Pi.single u (1 : ℝ) : Fin K₀.n → ℝ) i • (K₀.starPos u i - K₀.starPos u u) = 0
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ u))

  have hL_on_star : ∀ (u : Fin K_raw.n) (w : Fin K_raw.n → ℝ),
      w ∈ K_raw.closedStar u → L_raw u w = K₀.starGeom u w - K₀.starPos u u := by
    rintro u w ⟨_, _, _, hw_simp⟩
    change (∑ i : Fin K₀.n, (w i) • (K₀.starPos u i - K₀.starPos u u)) =
      (∑ i : Fin K₀.n, (w i) • K₀.starPos u i) - K₀.starPos u u
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [hw_simp.2.1, one_smul]

  have hCore_raw : IsOMFGMan3Core K_raw :=
    ⟨hR_ne, hR_nodup, hR_card, hR_cov, hR_ori⟩

  have hInj_raw : Set.InjOn ι_raw K_raw.carrier := hR_inj

  have hImg_raw : ι_raw '' K_raw.carrier = M.carrier :=
    hR_img.trans hC₀_eq_carr

  have hMesh_raw : ∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
      ‖ι_raw (Pi.single u 1) - ι_raw (Pi.single v 1)‖ < δ_mesh := by
    intro q hq u hu v hv
    rw [hι_single u, hι_single v]
    exact hR_mesh q hq u hu v hv

  have hStar_raw : ∀ u : Fin K_raw.n,
      let z_u := ι_raw (Pi.single u 1)
      L_raw u (Pi.single u 1) = 0 ∧
      Set.InjOn (L_raw u) (K_raw.closedStar u) ∧
      (z_u ∉ M.bdryCarrier →
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_raw u '' K_raw.closedStar u) ∧
      (z_u ∈ M.bdryCarrier →
        (∀ w ∈ K_raw.closedStar u,
          0 ≤ (L_raw u w) 2 ∧ ((L_raw u w) 2 = 0 ↔ ι_raw w ∈ M.bdryCarrier)) ∧
        ∃ r : ℝ, 0 < r ∧
          {x : R3 | x ∈ Metric.ball (0 : R3) r ∧ 0 ≤ x 2} ⊆ L_raw u '' K_raw.closedStar u) := by
    intro u
    obtain ⟨hS_inj, hS_int, hS_bdry⟩ := hR_star u
    let p_u : R3 := K₀.starPos u u
    refine ⟨hL_single u, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [hL_on_star u w₁ hw₁, hL_on_star u w₂ hw₂] at hEq
      exact hS_inj hw₁ hw₂ (sub_left_inj.mp hEq)
    · intro hzn
      rw [hι_single u] at hzn
      obtain ⟨r, hr, hBall⟩ := hS_int hzn
      refine ⟨r, hr, ?_⟩
      intro x hx
      have hxp : x + p_u ∈ Metric.ball p_u r := by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        simpa using hx
      obtain ⟨w, hw, hw_eq⟩ := hBall hxp
      refine ⟨w, hw, ?_⟩
      rw [hL_on_star u w hw, hw_eq]
      abel
    · intro hzb
      rw [hι_single u] at hzb
      obtain ⟨hp_u2, hZ2_char, r, hr, hHalf⟩ := hS_bdry hzb
      refine ⟨?_, r, hr, ?_⟩
      · intro w hw
        have hL2 : (L_raw u w) 2 = (K₀.starGeom u w) 2 := by
          rw [hL_on_star u w hw, PiLp.sub_apply, hp_u2, sub_zero]
        rw [hL2]
        exact hZ2_char w hw
      · rintro x ⟨hx_ball, hx2⟩
        have hxp_ball : x + p_u ∈ Metric.ball p_u r := by
          rw [Metric.mem_ball, dist_eq_norm] at hx_ball ⊢
          simpa using hx_ball
        have hxp2 : 0 ≤ (x + p_u) 2 := by
          rw [PiLp.add_apply, hp_u2, add_zero]
          exact hx2
        obtain ⟨w, hw, hw_eq⟩ := hHalf ⟨hxp_ball, hxp2⟩
        refine ⟨w, hw, ?_⟩
        rw [hL_on_star u w hw, hw_eq]
        abel

  have hSub_raw : ∀ q ∈ K_raw.tets,
      ∃ (t_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (A_sub : R3 →ᵃ[ℝ] R3),
        t_M ∈ M.tets ∧
        Function.Injective A_sub ∧
        A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
        (∀ u ∈ stdTetSet3,
          ι_raw (zhStdTetEmbed K_raw.n q u) = zhStdTetEmbed M.n t_M (A_sub u)) ∧
        (∀ p ∈ extraPlanes t_M,
          (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
          (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u))) := by
    intro q hq
    have hq0 : q ∈ K₀.tets := hq
    rw [hK₀_tets, List.mem_flatMap] at hq0
    rcases hq0 with ⟨⟨t_M, ht_M⟩, _, hq_map⟩
    rw [List.mem_map] at hq_map
    rcases hq_map with ⟨q_loc, hq_loc, hq_eq⟩
    have ht_M_in : t_M ∈ M.tets := (hT₀_mem_card t_M ht_M).1
    let planes_t := planes_of t_M
    let ch_t := ch_of t_M
    let K_t := arrBuildCombMan3 planes_t 2 ch_t
    let idx := idxOf t_M ht_M
    obtain ⟨hChNe, hChProps⟩ := hG2 t_M ht_M
    have hSpec := hArrPoset planes_t 2 (2 * M_grid) (hG1 t_M ht_M)
    rcases hSpec with
      ⟨hRefl, hTrans, _, _, hClFaceIff, _, hConvFace, _, _, hBaryRel,
       _, _, _, _, _, _, _, _, _, _, hBuild⟩
    have hBuildInst := hBuild ch_t hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
    rcases hBuildInst with
      ⟨_, _, _, hVertPos, _, _, _, hDetPosAll, _, _, _, _, hTetFlags, _⟩
    have hMemFinset : tetFinset q_loc ∈ K_t.tets.map tetFinset :=
      List.mem_map.mpr ⟨q_loc, hq_loc, rfl⟩
    obtain ⟨_, F, hF_mem, hImgF⟩ := (hTetFlags (tetFinset q_loc)).mp hMemFinset
    have hFlag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
    rcases hFlag with
      ⟨hF0_real, hF1_real, hF2_real, hτ₃_ch, _, _, _, _, hLe01, hLe12, hLe23⟩
    let τ₃ := F.2.2.2
    obtain ⟨hτ₃_real, _, hb₃_open, hτ₃_sub_std⟩ := hChProps τ₃ hτ₃_ch

    have hVertInFace : ∀ v ∈ tetFinset q_loc, K_t.pos v ∈ arrClosedFace planes_t 2 τ₃ := by
      intro v hv
      let σ_v := arrVertOf planes_t 2 ch_t v
      have hσ_in : σ_v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hImgF]
        exact Finset.mem_image_of_mem _ hv
      have hσ_real_le : σ_v ∈ arrRealizable planes_t 2 ∧ arrSignLe σ_v τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_in
        rcases hσ_in with hEq | hEq | hEq | hEq <;> rw [hEq]
        · exact ⟨hF0_real, hTrans _ _ _ hLe01 (hTrans _ _ _ hLe12 hLe23)⟩
        · exact ⟨hF1_real, hTrans _ _ _ hLe12 hLe23⟩
        · exact ⟨hF2_real, hLe23⟩
        · exact ⟨hτ₃_real, hRefl _⟩
      have hPosEq : K_t.pos v = arrBary planes_t 2 σ_v := (hVertPos v).2
      have hBaryInRel : arrBary planes_t 2 σ_v ∈ arrRelInt planes_t 2 σ_v :=
        (hBaryRel σ_v hσ_real_le.1).2.2.1
      rw [hPosEq, hClFaceIff τ₃ hτ₃_real _ hBaryInRel.1, hBaryInRel.2]
      exact hσ_real_le.2

    let P₀ : R3 := K_t.pos q_loc.1
    let P₁ : R3 := K_t.pos q_loc.2.1
    let P₂ : R3 := K_t.pos q_loc.2.2.1
    let P₃ : R3 := K_t.pos q_loc.2.2.2
    let V₁ : R3 := P₁ - P₀
    let V₂ : R3 := P₂ - P₀
    let V₃ : R3 := P₃ - P₀
    have hDetPos : 0 < det3Vec V₁ V₂ V₃ := hDetPosAll q_loc hq_loc
    let L_sub : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u => u 0 • V₁ + u 1 • V₂ + u 2 • V₃
        map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r x => by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
    let A_sub : R3 →ᵃ[ℝ] R3 := L_sub.toAffineMap + AffineMap.const ℝ R3 P₀

    have hInj_A : Function.Injective A_sub := by
      intro u v hEq
      have hL_eq : L_sub u = L_sub v := add_right_cancel (show L_sub u + P₀ = L_sub v + P₀ from hEq)
      let d : R3 := u - v
      let W : R3 := L_sub d
      have hW0 : W = 0 := by
        dsimp [W, d]
        rw [map_sub, hL_eq, sub_self]
      have hc0 : det3Vec W V₂ V₃ = d 0 * det3Vec V₁ V₂ V₃ := by
        simp only [W, L_sub, LinearMap.coe_mk, AddHom.coe_mk, det3Vec, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      have hc1 : det3Vec V₁ W V₃ = d 1 * det3Vec V₁ V₂ V₃ := by
        simp only [W, L_sub, LinearMap.coe_mk, AddHom.coe_mk, det3Vec, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      have hc2 : det3Vec V₁ V₂ W = d 2 * det3Vec V₁ V₂ V₃ := by
        simp only [W, L_sub, LinearMap.coe_mk, AddHom.coe_mk, det3Vec, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hW0] at hc0 hc1 hc2
      simp only [det3Vec, PiLp.zero_apply, zero_mul, mul_zero, sub_zero, add_zero] at hc0 hc1 hc2
      have hD_ne : det3Vec V₁ V₂ V₃ ≠ 0 := ne_of_gt hDetPos
      have hd0 : d 0 = 0 := (mul_eq_zero.mp hc0.symm).resolve_right hD_ne
      have hd1 : d 1 = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hD_ne
      have hd2 : d 2 = 0 := (mul_eq_zero.mp hc2.symm).resolve_right hD_ne
      ext i
      fin_cases i
      · change u 0 = v 0; have : u 0 - v 0 = 0 := hd0; linarith
      · change u 1 = v 1; have : u 1 - v 1 = 0 := hd1; linarith
      · change u 2 = v 2; have : u 2 - v 2 = 0 := hd2; linarith

    have hA_bary : ∀ u : R3,
        A_sub u = (1 - u 0 - u 1 - u 2) • P₀ + u 0 • P₁ + u 1 • P₂ + u 2 • P₃ := by
      intro u
      change (u 0 • V₁ + u 1 • V₂ + u 2 • V₃) + P₀ = _
      ext i
      simp only [V₁, V₂, V₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hA_in_face : ∀ u ∈ stdTetSet3, A_sub u ∈ arrClosedFace planes_t 2 τ₃ := by
      rintro u ⟨hu0, hu1, hu2, hus⟩
      let w4 : Fin 4 → ℝ := fun k =>
        if k = 0 then 1 - u 0 - u 1 - u 2
        else if k = 1 then u 0
        else if k = 2 then u 1
        else u 2
      let p4 : Fin 4 → R3 := fun k =>
        if k = 0 then P₀
        else if k = 1 then P₁
        else if k = 2 then P₂
        else P₃
      have hMemSum : ∑ k : Fin 4, w4 k • p4 k ∈ arrClosedFace planes_t 2 τ₃ := by
        refine (hConvFace τ₃ hτ₃_real).2.2.1.sum_mem ?_ ?_ ?_
        · intro k _
          fin_cases k <;> simp [w4] <;> linarith
        · rw [Fin.sum_univ_four]
          simp [w4]
          ring
        · intro k _
          fin_cases k
          · exact hVertInFace q_loc.1 (by simp [tetFinset])
          · exact hVertInFace q_loc.2.1 (by simp [tetFinset])
          · exact hVertInFace q_loc.2.2.1 (by simp [tetFinset])
          · exact hVertInFace q_loc.2.2.2 (by simp [tetFinset])
      rw [Fin.sum_univ_four] at hMemSum
      have hSumEq : w4 0 • p4 0 + w4 1 • p4 1 + w4 2 • p4 2 + w4 3 • p4 3 = A_sub u := by
        rw [hA_bary u]
        simp [w4, p4]
      rwa [hSumEq] at hMemSum

    have hA_std : A_sub '' stdTetSet3 ⊆ stdTetSet3 := by
      rintro _ ⟨u, hu, rfl⟩
      exact hτ₃_sub_std (hA_in_face u hu)

    have hIntertwine : ∀ u ∈ stdTetSet3,
        ι_raw (zhStdTetEmbed K_raw.n q u) = zhStdTetEmbed M.n t_M (A_sub u) := by
      intro u _
      rw [← hq_eq, hStdEmbedExpand]
      dsimp [zhRefMapTet4]
      simp only [map_add, map_smul, hι_single, hG4 t_M ht_M]
      rw [hEmbedAff4 t_M (1 - u 0 - u 1 - u 2) (u 0) (u 1) (u 2) P₀ P₁ P₂ P₃ (by ring),
        ← hA_bary u]

    let v₀ : Fin M.n := t_M.1
    have hv₀ : v₀ ∈ zhTetFinset t_M := by simp [v₀, zhTetFinset]
    let b₃ : R3 := arrBary planes_t 2 τ₃
    have hb₃_std : b₃ ∈ stdTetSet3 :=
      ⟨le_of_lt hb₃_open.1, le_of_lt hb₃_open.2.1, le_of_lt hb₃_open.2.2.1, le_of_lt hb₃_open.2.2.2⟩
    have hb₃_rel : b₃ ∈ arrRelInt planes_t 2 τ₃ := (hBaryRel τ₃ hτ₃_real).2.2.1
    obtain ⟨hPart', _, hSign'⟩ := hSplitMany (extraPlanes t_M) (hCells_vt₀ t_M ht_M v₀ hv₀).1
    have hb₃_ex : ∃ H' ∈ cells'_vt v₀ t_M, b₃ ∈ polyCellSet H' := by
      have hb₃_mem := hb₃_std
      rw [hPart'.2.2] at hb₃_mem
      exact hb₃_mem
    rcases hb₃_ex with ⟨H', hH', hb₃_H'⟩

    have hFaceSubH' : arrClosedFace planes_t 2 τ₃ ⊆ polyCellSet H' := by
      intro x hx p' hp'
      by_cases hp'0 : p'.1 = 0
      · have hb_le : inner ℝ p'.1 b₃ ≤ p'.2 := hb₃_H' p' hp'
        rw [hp'0, inner_zero_left] at hb_le ⊢
        exact hb_le
      · have hp'_in : p' ∈ planes_t := hG6 t_M ht_M v₀ hv₀ H' hH' p' hp' hp'0
        obtain ⟨i_p, hi_p, hget_p⟩ := List.mem_iff_getElem.mp hp'_in
        let idx_p : Fin planes_t.length := ⟨i_p, hi_p⟩
        have hne2 : τ₃ idx_p ≠ 2 := by
          intro hEq2
          have hsgn : arrPtSign planes_t b₃ idx_p = 2 := hb₃_rel.2 ▸ hEq2
          dsimp [arrPtSign, idx_p] at hsgn
          rw [hget_p] at hsgn
          have hb_le : inner ℝ p'.1 b₃ ≤ p'.2 := hb₃_H' p' hp'
          split_ifs at hsgn with hlt heq
          · exact absurd hsgn (by decide)
          · exact absurd hsgn (by decide)
          · exact heq (le_antisymm hb_le (not_lt.mp hlt))
        have hx_le := (hx.2 idx_p).1 hne2
        dsimp [idx_p] at hx_le
        rwa [hget_p] at hx_le

    refine ⟨t_M, A_sub, ht_M_in, hInj_A, hA_std, hIntertwine, ?_⟩
    intro p hp
    rcases hSign' p hp H' hH' with hL | hR
    · exact Or.inl (fun u hu => hL (A_sub u) (hFaceSubH' (hA_in_face u hu)))
    · exact Or.inr (fun u hu => hR (A_sub u) (hFaceSubH' (hA_in_face u hu)))

  exact ⟨K_raw, ι_raw, L_raw, hCore_raw, hInj_raw, hImg_raw, hMesh_raw, hStar_raw, hSub_raw⟩

