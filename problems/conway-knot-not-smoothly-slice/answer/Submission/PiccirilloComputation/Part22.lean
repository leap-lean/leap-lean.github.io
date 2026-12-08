import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kh_fast_topo_and_uf_spec : TrieAndFracSpec → UfForestSpec → KhFastDataSpec → KhFastPrimSpec :=
by
  intro hTF _hUF hData
  rcases hTF with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hIntLe, hIntEq, _⟩
  rcases hData with ⟨_, hNatPing, _, _, _, hSpineNat, hSpinePair, _, hReifySmooth, _, _, hReifyPoly, hReifyPair, hFoldlOpt, _⟩

  have hReifyNat : ∀ n : ℕ, khReifyNat n = some n := fun n => (hNatPing n).1
  have hPingNat : ∀ n : ℕ, khPingBigNat n = some n := fun n => (hNatPing n).2
  have hInjOfId : ∀ {α : Type} (rf : α → Option α), (∀ a, rf a = some a) → ∀ x y, rf x = some y → y = x := by
    intro α rf hrf x y hxy
    rw [hrf x] at hxy
    exact (Option.some.inj hxy).symm
  have hReifyList : ∀ {α : Type} (ra : α → Option α), (∀ x, ra x = some x) → ∀ xs, khReifyList ra xs = some xs :=
    fun ra hra => (hReifyPoly ra hra).2.2.2
  have hApply2 : ∀ {α β γ : Type} (f g : List α → List β → γ) (r₁ r₂ : List α) (a₀ : List β),
      r₁ = r₂ →
      (∀ (rs : List α) (acc : List β), f rs acc = g rs acc) →
      f r₁ a₀ = g r₂ a₀ := by
    intro _ _ _ f g r₁ r₂ a₀ hr hfg
    subst hr
    exact hfg r₁ a₀
  have h_nat_add : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have h_nat_sub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have h_nat_mul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have h_nat_shl : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  have h_nat_shr : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have h_nat_land : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have h_beq_comm : ∀ a b : ℕ, Nat.beq a b = Nat.beq b a := by
    intro a b
    apply Bool.eq_iff_iff.mpr
    rw [Nat.beq_eq, Nat.beq_eq]
    exact eq_comm

  
  
  
  have h_ble_true : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_false : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_ble_true]; omega
  have h_blt_true : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq
  have h_ble_succ_blt : ∀ a b : ℕ, Nat.ble (Nat.add a 1) b = Nat.blt a b := by
    intro a b
    change Nat.ble (a + 1) b = Nat.blt a b
    apply Bool.eq_iff_iff.mpr
    rw [h_ble_true, h_blt_true]
    omega

  have hSortBundle :
      (∀ xs : List ℕ, sortNatListFast xs = sortNatList xs ∧ sortNatListSmall xs = sortNatList xs) ∧
      (∀ ps : List (ℕ × ℕ), khSortPairsNatFast ps = khSortPairsNat ps) := by
    let insGen {α : Type} (le : α → α → Bool) (x : α) : List α → List α :=
      fun ys => List.rec [x] (fun y ys ih => if le x y then x :: y :: ys else y :: ih) ys
    have h_ins_comm : ∀ {α : Type} (le : α → α → Bool),
        (∀ a b, le a b = true → le b a = true → a = b) →
        (∀ a b, le a b = false → le b a = true) →
        (∀ a b c, le a b = true → le b c = true → le a c = true) →
        ∀ (x y : α) (zs : List α), insGen le x (insGen le y zs) = insGen le y (insGen le x zs) := by
      intro α le h_anti h_tot h_trans x y zs
      induction zs with
      | nil =>
          dsimp only [insGen]
          cases hxy : le x y <;> cases hyx : le y x
          · exfalso; have := h_tot x y hxy; rw [hyx] at this; cases this
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · have heq := h_anti x y hxy hyx; subst heq; rfl
      | cons z zs ih =>
          dsimp only [insGen] at ih ⊢
          cases hxz : le x z <;> cases hyz : le y z
          · simp only [Bool.false_eq_true, ↓reduceIte, hxz, hyz, ih]
          · have hxy : le x y = false := by
              cases h : le x y
              · rfl
              · have := h_trans x y z h hyz; rw [hxz] at this; cases this
            simp only [Bool.false_eq_true, ↓reduceIte, hxz, hyz, hxy]
          · have hyx : le y x = false := by
              cases h : le y x
              · rfl
              · have := h_trans y x z h hxz; rw [hyz] at this; cases this
            simp only [Bool.false_eq_true, ↓reduceIte, hxz, hyz, hyx]
          · simp only [↓reduceIte, hxz, hyz]
            cases hxy : le x y <;> cases hyx : le y x
            · exfalso; have := h_tot x y hxy; rw [hyx] at this; cases this
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · have heq := h_anti x y hxy hyx; subst heq; rfl
    have h_foldl_eq_foldr : ∀ {α : Type} (le : α → α → Bool),
        (∀ a b, le a b = true → le b a = true → a = b) →
        (∀ a b, le a b = false → le b a = true) →
        (∀ a b c, le a b = true → le b c = true → le a c = true) →
        ∀ (xs : List α), xs.foldl (fun a y => insGen le y a) [] = xs.foldr (insGen le) [] := by
      intro α le h_anti h_tot h_trans
      have h_shift : ∀ (ys : List α) (acc : List α) (x : α),
          ys.foldl (fun a y => insGen le y a) (insGen le x acc) =
            insGen le x (ys.foldl (fun a y => insGen le y a) acc) := by
        intro ys
        induction ys with
        | nil => intro acc x; rfl
        | cons y ys ih =>
            intro acc x
            simp only [List.foldl_cons, h_ins_comm le h_anti h_tot h_trans y x acc, ih]
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.foldl_cons, List.foldr_cons]
          rw [h_shift xs [] x, ih]
    have h_insNat_eq : ∀ (x : ℕ) (ys : List ℕ),
        khInsertSortedNatFast x ys = insGen Nat.ble x ys ∧
        insertSortedNat x ys = insGen Nat.ble x ys := by
      intro x ys
      induction ys with
      | nil => exact ⟨rfl, rfl⟩
      | cons y ys ih =>
          unfold khInsertSortedNatFast insertSortedNat
          dsimp only [insGen] at ih ⊢
          cases Nat.ble x y <;> simp only [Bool.false_eq_true, ↓reduceIte, ih.1, ih.2, and_self]
    have h_sortNat_foldr : ∀ xs : List ℕ, sortNatList xs = xs.foldr (insGen Nat.ble) [] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          unfold sortNatList
          rw [ih, (h_insNat_eq x _).2]
          rfl
    have h_sortFastGo : ∀ (ys acc : List ℕ),
        sortNatListFastGo ys acc = ys.foldl (fun a y => insGen Nat.ble y a) acc ∧
        sortNatListSmallRaw ys acc = ys.foldl (fun a y => insGen Nat.ble y a) acc := by
      intro ys
      induction ys with
      | nil => intro acc; exact ⟨rfl, rfl⟩
      | cons y ys ih =>
          intro acc
          unfold sortNatListFastGo sortNatListSmallRaw
          dsimp only
          rw [hSpineNat (khInsertSortedNatFast y acc)]
          dsimp only
          rw [(h_insNat_eq y acc).1]
          exact ih (insGen Nat.ble y acc)
    have hSortNatAll : ∀ xs : List ℕ,
        sortNatListFast xs = sortNatList xs ∧ sortNatListSmall xs = sortNatList xs := by
      have h_fold := h_foldl_eq_foldr Nat.ble
        (fun a b h1 h2 => by rw [h_ble_true] at h1 h2; omega)
        (fun a b h1 => by rw [h_ble_false] at h1; rw [h_ble_true]; omega)
        (fun a b c h1 h2 => by rw [h_ble_true] at h1 h2 ⊢; omega)
      intro xs
      refine ⟨?_, ?_⟩
      · unfold sortNatListFast
        rw [(h_sortFastGo xs []).1, h_fold xs, h_sortNat_foldr xs]
      · unfold sortNatListSmall
        dsimp only
        rw [hSpineNat _, Option.getD_some, (h_sortFastGo xs []).2, h_fold xs, h_sortNat_foldr xs]
    let pairLe (p q : ℕ × ℕ) : Bool :=
      if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1
    have h_pairLe_iff : ∀ p q : ℕ × ℕ, pairLe p q = true ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
      intro p q
      dsimp [pairLe]
      cases h1 : Nat.beq p.1 q.1
      · have hne : p.1 ≠ q.1 := fun heq => by rw [Nat.beq_eq.mpr heq] at h1; cases h1
        simp only [Bool.false_eq_true, ↓reduceIte, h_ble_true]
        omega
      · have heq : p.1 = q.1 := Nat.beq_eq.mp h1
        simp only [↓reduceIte, h_ble_true]
        omega
    have h_insPair_eq : ∀ (p : ℕ × ℕ) (qs : List (ℕ × ℕ)),
        khInsertPairNatFast p qs = insGen pairLe p qs ∧
        khInsertPairNat p qs = insGen pairLe p qs := by
      intro p qs
      rcases p with ⟨p1, p2⟩
      induction qs with
      | nil => exact ⟨rfl, rfl⟩
      | cons q qs ih =>
          rcases q with ⟨q1, q2⟩
          unfold khInsertPairNatFast khInsertPairNat
          change (match (match Nat.beq p1 q1 with | true => Nat.ble p2 q2 | false => Nat.ble p1 q1) with
                  | true => (p1, p2) :: (q1, q2) :: qs
                  | false => (q1, q2) :: khInsertPairNatFast (p1, p2) qs) =
                 (if (if Nat.beq p1 q1 then Nat.ble p2 q2 else Nat.ble p1 q1) then (p1, p2) :: (q1, q2) :: qs
                  else (q1, q2) :: insGen pairLe (p1, p2) qs) ∧
                 (if (if Nat.beq p1 q1 then Nat.ble p2 q2 else Nat.ble p1 q1) then (p1, p2) :: (q1, q2) :: qs
                  else (q1, q2) :: khInsertPairNat (p1, p2) qs) =
                 (if (if Nat.beq p1 q1 then Nat.ble p2 q2 else Nat.ble p1 q1) then (p1, p2) :: (q1, q2) :: qs
                  else (q1, q2) :: insGen pairLe (p1, p2) qs)
          rw [ih.1, ih.2]
          cases Nat.beq p1 q1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · cases Nat.ble p1 q1 <;> simp only [Bool.false_eq_true, ↓reduceIte, and_self]
          · cases Nat.ble p2 q2 <;> simp only [Bool.false_eq_true, ↓reduceIte, and_self]
    have hSortPairsFast : ∀ ps : List (ℕ × ℕ), khSortPairsNatFast ps = khSortPairsNat ps := by
      have h_go : ∀ (qs acc : List (ℕ × ℕ)),
          khSortPairsNatFastGo qs acc = qs.foldl (fun a q => insGen pairLe q a) acc := by
        intro qs
        induction qs with
        | nil => intro acc; rfl
        | cons q qs ih =>
            intro acc
            unfold khSortPairsNatFastGo
            dsimp only
            rw [hSpinePair _, (h_insPair_eq q acc).1]
            exact ih (insGen pairLe q acc)
      have h_ref : ∀ ps : List (ℕ × ℕ), khSortPairsNat ps = ps.foldr (insGen pairLe) [] := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
            unfold khSortPairsNat
            rw [ih, (h_insPair_eq p _).2]
            rfl
      have h_fold := h_foldl_eq_foldr pairLe
        (fun a b h1 h2 => by
          rw [h_pairLe_iff] at h1 h2
          ext <;> omega)
        (fun a b h1 => by
          have hnot : ¬ (pairLe a b = true) := by rw [h1]; decide
          rw [h_pairLe_iff] at hnot ⊢
          omega)
        (fun a b c h1 h2 => by
          rw [h_pairLe_iff] at h1 h2 ⊢
          omega)
      intro ps
      unfold khSortPairsNatFast
      rw [h_go ps [], h_fold ps, h_ref ps]
    exact ⟨hSortNatAll, hSortPairsFast⟩
  have hSortNatAll := hSortBundle.1
  have hSortPairsFast := hSortBundle.2
  clear hSortBundle

  have hDedupFast : ∀ xs : List ℕ, khDedupSortedNatFast xs = khDedupSortedNat xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y rest =>
            unfold khDedupSortedNatFast khDedupSortedNat
            cases Nat.beq x y <;> simp [ih]

  have hPopcountFast : ∀ bits : ℕ, bits < 65536 → khPopcountFast bits = khPopcount bits := by
    have h_aux_eq : ∀ fuel n : ℕ, khPopcountAuxFast fuel n = khPopcountAux fuel n := by
      intro fuel
      induction fuel with
      | zero => intro n; rfl
      | succ fuel ih =>
          intro n
          unfold khPopcountAuxFast khPopcountAux
          cases Nat.beq n 0
          · change (n &&& 1) + khPopcountAuxFast fuel (n >>> 1) =
              (n &&& 1) + khPopcountAux fuel (n >>> 1)
            rw [ih]
          · rfl
    have h_stab : ∀ f₁ f₂ n : ℕ, n < 2 ^ f₁ → n < 2 ^ f₂ →
        khPopcountAux f₁ n = khPopcountAux f₂ n := by
      intro f₁
      induction f₁ with
      | zero =>
          intro f₂ n hf1 _
          have hn0 : n = 0 := by simp at hf1; omega
          subst hn0
          cases f₂ <;> rfl
      | succ f₁ ih =>
          intro f₂ n hf1 hf2
          by_cases hn0 : n = 0
          · subst hn0; cases f₂ <;> rfl
          · cases f₂ with
            | zero => simp at hf2; omega
            | succ f₂ =>
                have hbeq : Nat.beq n 0 = false :=
                  Bool.eq_false_iff.mpr (fun h => hn0 (Nat.beq_eq.mp h))
                unfold khPopcountAux
                rw [hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsh : n >>> 1 = n / 2 := by
                  rw [Nat.shiftRight_eq_div_pow]
                have h1' : n >>> 1 < 2 ^ f₁ := by
                  rw [hsh]; rw [Nat.pow_succ] at hf1; omega
                have h2' : n >>> 1 < 2 ^ f₂ := by
                  rw [hsh]; rw [Nat.pow_succ] at hf2; omega
                rw [ih f₂ (n >>> 1) h1' h2']
    intro bits hbits
    unfold khPopcountFast khPopcount
    rw [h_aux_eq]
    exact h_stab 16 bits bits (by omega) Nat.lt_two_pow_self

  
  
  
  have hMatchingEq : ∀ M1 M2 : KhMatching, khMatchingEq M1 M2 = true ↔ M1 = M2 := by
    have h_refl : ∀ M : KhMatching, khMatchingEq M M = true := by
      intro M
      induction M with
      | nil => rfl
      | cons p as ih =>
          rcases p with ⟨a1, a2⟩
          simp [khMatchingEq, ih]
    intro M1 M2
    constructor
    · induction M1 generalizing M2 with
      | nil =>
          intro h; cases M2 with | nil => rfl | cons _ _ => cases h
      | cons p1 as ih =>
          intro h
          cases M2 with
          | nil => cases h
          | cons p2 bs =>
              rcases p1 with ⟨a1, a2⟩
              rcases p2 with ⟨b1, b2⟩
              unfold khMatchingEq at h
              simp only [Bool.and_eq_true] at h
              rcases h with ⟨⟨h1, h2⟩, h3⟩
              rw [Nat.beq_eq.mp h1, Nat.beq_eq.mp h2, ih bs h3]
    · rintro rfl
      exact h_refl M1

  have hInsertIntSorted : ∀ (z : ℤ) (zs : List ℤ), List.Pairwise (· < ·) zs →
      List.Pairwise (· < ·) (khInsertIntSorted z zs) ∧
      ∀ w : ℤ, w ∈ khInsertIntSorted z zs ↔ (w = z ∨ w ∈ zs) := by
    intro z zs
    induction zs with
    | nil =>
        intro _
        simp [khInsertIntSorted]
    | cons x xs ih =>
        intro hpw
        obtain ⟨hx_lt, hpw_xs⟩ := List.pairwise_cons.mp hpw
        obtain ⟨ih_pw, ih_mem⟩ := ih hpw_xs
        unfold khInsertIntSorted
        cases heq : khIntEq z x
        · have hne : z ≠ x := fun h => by rw [(hIntEq z x).mpr h] at heq; cases heq
          cases hle : khIntLe z x
          · have hgt : x < z := by
              have hnot : ¬ (z ≤ x) := fun h => by rw [(hIntLe z x).mpr h] at hle; cases hle
              omega
            dsimp only
            have hmem : ∀ w : ℤ, w ∈ x :: khInsertIntSorted z xs ↔ (w = z ∨ w ∈ x :: xs) := by
              intro w
              rw [List.mem_cons, ih_mem, List.mem_cons]
              exact or_left_comm
            refine ⟨List.pairwise_cons.mpr ⟨?_, ih_pw⟩, hmem⟩
            intro y hy
            rcases (ih_mem y).mp hy with rfl | hy_xs
            · exact hgt
            · exact hx_lt y hy_xs
          · have hlt : z < x := by
              have := (hIntLe z x).mp hle
              omega
            dsimp only
            refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, fun w => List.mem_cons⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_xs
            · exact hlt
            · exact lt_trans hlt (hx_lt y hy_xs)
        · have hzx : z = x := (hIntEq z x).mp heq
          subst hzx
          dsimp only
          refine ⟨hpw, fun w => ?_⟩
          simp only [List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h2; exact Or.inl rfl; exact h2⟩

  have hStrictIncInt : ∀ zs : List ℤ, khIsStrictIncInt zs = true ↔ List.Pairwise (· < ·) zs := by
    intro zs
    induction zs with
    | nil => simp [khIsStrictIncInt]
    | cons a zs ih =>
        cases zs with
        | nil => simp [khIsStrictIncInt]
        | cons b rest =>
            unfold khIsStrictIncInt
            change (khIntLe (a + 1) b && khIsStrictIncInt (b :: rest)) = true ↔ _
            rw [Bool.and_eq_true, hIntLe, ih]
            constructor
            · rintro ⟨hab, hpw_brest⟩
              obtain ⟨hb_rest, _⟩ := List.pairwise_cons.mp hpw_brest
              refine List.pairwise_cons.mpr ⟨?_, hpw_brest⟩
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc_rest
              · omega
              · have := hb_rest c hc_rest; omega
            · intro hpw_all
              obtain ⟨ha_all, hpw_brest⟩ := List.pairwise_cons.mp hpw_all
              have hab : a < b := ha_all b List.mem_cons_self
              exact ⟨by omega, hpw_brest⟩

  have hSetDegFast : ∀ (degs : List KhTangleDeg) (h : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      khSetDegFast degs h objs diff = khSetDeg degs h objs diff := by
    intro degs h objs diff
    unfold khSetDegFast khSetDeg
    dsimp only
    cases (objs.isEmpty && diff.isEmpty) <;> rfl

  have hNatMemFast : ∀ (x : ℕ) (xs : List ℕ), khNatMemFast x xs = khNatMem x xs := by
    intro x xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        unfold khNatMemFast khNatMem
        cases Nat.beq x y <;> simp [ih]

  have hPartnerFast : ∀ (M : KhMatching) (x : ℕ), khPartnerFast M x = khPartner M x := by
    intro M x
    unfold khPartnerFast khPartner
    have hpred : (fun p : ℕ × ℕ => match p with | (u, v) => Nat.beq u x || Nat.beq v x) =
        (fun p : ℕ × ℕ => Nat.beq p.1 x || Nat.beq p.2 x) := by
      funext ⟨u, v⟩; rfl
    rw [hpred]
    cases M.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
    | none => rfl
    | some p =>
        rcases p with ⟨u, v⟩
        dsimp only
        cases Nat.beq u x <;> simp only [Bool.false_eq_true, ↓reduceIte]

  have hRfPairNat : ∀ p : ℕ × ℕ, khReifyPair khReifyNat khReifyNat p = some p :=
    hReifyPair khReifyNat khReifyNat hReifyNat hReifyNat
  have hRfPairList : ∀ ps : List (ℕ × ℕ),
      khReifyList (khReifyPair khReifyNat khReifyNat) ps = some ps :=
    hReifyList _ hRfPairNat

  have hSmoothFast : ∀ bPrev M c res,
      khSmoothCrossingFast bPrev M c res = khSmoothCrossing bPrev M c res := by
    have hWalkOpenFast : ∀ matchAdj glueAdj fuel cur vis,
        khWalkOpenFast matchAdj glueAdj fuel cur vis = khWalkOpenAux matchAdj glueAdj fuel cur vis := by
      intro matchAdj glueAdj fuel
      induction fuel with
      | zero => intro cur vis; rfl
      | succ fuel ih =>
          intro cur vis
          unfold khWalkOpenFast khWalkOpenAux
          dsimp only
          cases glueAdj (matchAdj cur) with
          | none => rfl
          | some nxtG => exact ih nxtG (cur :: matchAdj cur :: vis)
    have hWalkLoopFast : ∀ matchAdj glueAdj fuel cur acc,
        khWalkLoopFast matchAdj glueAdj fuel cur acc = khWalkLoopAux matchAdj glueAdj fuel cur acc := by
      intro matchAdj glueAdj fuel
      induction fuel with
      | zero => intro cur acc; rfl
      | succ fuel ih =>
          intro cur acc
          unfold khWalkLoopFast khWalkLoopAux
          rw [hNatMemFast]
          cases khNatMem cur acc with
          | true => rfl
          | false =>
              dsimp only
              cases glueAdj (matchAdj cur) with
              | none => rfl
              | some nxtG => exact ih nxtG (cur :: matchAdj cur :: acc)
    intro B M c res
    unfold khSmoothCrossingFast khSmoothCrossing
    dsimp only
    rw [(hSortNatAll (B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])).1, hDedupFast]
    have hRf1 : ∀ x, khReifyPair (khReifyList (khReifyPair khReifyNat khReifyNat))
        (khReifyList (khReifyPair khReifyNat khReifyNat)) x = some x :=
      hReifyPair _ _ hRfPairList hRfPairList
    rw [hFoldlOpt _ (hInjOfId _ hRf1)]
    let kB := B.length
    let nNodes := kB + 4
    let nodeLbl := B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
    let distinctLbls := khDedupSortedNat (sortNatList nodeLbl)
    let step1 : (List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
      fun (gs, ops) lbl =>
        let occs := (List.range nNodes).filter (fun nd => Nat.beq (nodeLbl.getD nd 0) lbl)
        match occs with
        | [n1, n2] => (gs ++ [(n1, n2)], ops)
        | [n1] => (gs, ops ++ [(lbl, n1)])
        | _ => (gs, ops)
    change (match distinctLbls.foldl step1 ([], []) with | (glues, openPairs) => _) =
           (match distinctLbls.foldl step1 ([], []) with | (glues, openPairs) => _)
    rcases distinctLbls.foldl step1 ([], []) with ⟨glues, openPairs⟩
    dsimp only
    have hRf2 : ∀ x, khReifyPair khForceListNatSpine (khReifyList (khReifyPair khReifyNat khReifyNat)) x = some x :=
      hReifyPair _ _ hSpineNat hRfPairList
    have hRf3 : ∀ x, khReifyPair khForceListNatSpine (khReifyList khForceListNatSpine) x = some x :=
      hReifyPair _ _ hSpineNat (hReifyList _ hSpineNat)
    have hSortFast1 : ∀ xs : List ℕ, sortNatListFast xs = sortNatList xs := fun xs => (hSortNatAll xs).1
    have h_ble_succ_blt' : ∀ a b : ℕ, Nat.ble (a + 1) b = Nat.blt a b := h_ble_succ_blt
    have h_ite_bool : ∀ {α : Type} (b : Bool) (t e : α),
        (if b = true then t else e) = (match b with | true => t | false => e) := by
      intro _ b _ _; cases b <;> rfl
    rw [hReifySmooth _, Option.getD_some]
    simp only [hFoldlOpt _ (hInjOfId _ hRf2), hFoldlOpt _ (hInjOfId _ hRf3),
      h_nat_add, h_nat_sub, h_ble_succ_blt', hPartnerFast,
      hNatMemFast, hWalkOpenFast, hWalkLoopFast, hSortFast1, hSortPairsFast, h_ite_bool]
    try rfl

  
  
  
  have hTestBitFast : ∀ m i : ℕ, khTestBitFast m i = khTestBit m i := fun _ _ => rfl

  have hSumNatFast : ∀ xs : List ℕ, khSumNatListFast xs = khSumNatList xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        unfold khSumNatListFast khSumNatList
        rw [ih]; rfl

  have hCycleIdxFast : ∀ cycs p, khCycleIdxOfPtFast cycs p = khCycleIdxOfPt cycs p := by
    intro cycs p
    unfold khCycleIdxOfPtFast khCycleIdxOfPt
    have hfn : (fun i => khNatMemFast p (cycs.getD i [])) = (fun i => khNatMem p (cycs.getD i [])) := by
      funext i; exact hNatMemFast p _
    rw [hfn]

  have hUfFindFast : ∀ par fuel x, khUfFindFast par fuel x = khUfFindAux par fuel x := by
    intro par fuel
    induction fuel with
    | zero => intro x; rfl
    | succ fuel ih =>
        intro x
        unfold khUfFindFast khUfFindAux
        dsimp only
        cases Nat.beq (par.getD x x) x
        · exact ih (par.getD x x)
        · rfl

  have hUfUnionFast : ∀ par x y, khUfUnionFast par x y = khUfUnion par x y := by
    intro par x y
    unfold khUfUnionFast khUfUnion
    dsimp only
    rw [hUfFindFast, hUfFindFast]
    cases Nat.beq (khUfFindAux par par.length x) (khUfFindAux par par.length y) <;> rfl

  have hBitTest : ∀ m x : ℕ, Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1 = m.testBit x := by
    intro m x
    let b := (m >>> x) &&& 1
    change Nat.beq b 1 = m.testBit x
    have hb_lt : b < 2 := by
      change (m >>> x) &&& (2 ^ 1 - 1) < 2
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hb_bit0 : b.testBit 0 = m.testBit x := by
      dsimp [b]
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
      have h10 : (1 : ℕ).testBit 0 = true := by decide
      rw [h10, Bool.and_true]
    rw [← hb_bit0]
    match b, hb_lt with
    | 0, _ => decide
    | 1, _ => decide

  have hShift1Test : ∀ a x : ℕ, ((1 : ℕ) <<< a).testBit x = Nat.beq x a := by
    intro a x
    rw [Nat.testBit_shiftLeft]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : Nat.beq x a = false :=
        Bool.eq_false_iff.mpr (fun h => hxa (Nat.beq_eq.mp h))
      rw [hbeq]
      by_cases hge : x ≥ a
      · have hpos : 1 ≤ x - a := by omega
        have h1f : (1 : ℕ).testBit (x - a) = false := by
          apply Nat.testBit_lt_two_pow
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (x - a) := Nat.pow_le_pow_right (by decide) hpos
        rw [h1f, Bool.and_false]
      · rw [decide_eq_false hge, Bool.false_and]
  have hCyclesFast : ∀ M0 M1 : KhMatching, khCyclesOfMatchingsFast M0 M1 = khCyclesOfMatchings M0 M1 := by
    have hMemIff : ∀ (x : ℕ) (xs : List ℕ), khNatMem x xs = true ↔ x ∈ xs := by
      intro x xs
      induction xs with
      | nil => simp [khNatMem]
      | cons y ys ih =>
          unfold khNatMem
          cases hxy : Nat.beq x y
          · have hne : x ≠ y := fun h => by rw [Nat.beq_eq.mpr h] at hxy; cases hxy
            simp [ih, hne]
          · have heq : x = y := Nat.beq_eq.mp hxy
            subst heq; simp
    have hMemSort : ∀ (x : ℕ) (xs : List ℕ), khNatMem x (sortNatList xs) = khNatMem x xs := by
      have h_ins_mem : ∀ (a z : ℕ) (ys : List ℕ), z ∈ insertSortedNat a ys ↔ z ∈ a :: ys := by
        intro a z ys
        induction ys with
        | nil => simp [insertSortedNat]
        | cons y ys ih =>
            unfold insertSortedNat
            cases Nat.ble a y <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, ih]
            exact or_left_comm
      have h_sort_mem : ∀ (z : ℕ) (xs : List ℕ), z ∈ sortNatList xs ↔ z ∈ xs := by
        intro z xs
        induction xs with
        | nil => simp [sortNatList]
        | cons a xs ih =>
            unfold sortNatList
            rw [h_ins_mem, List.mem_cons, ih, List.mem_cons]
      intro x xs
      apply Bool.eq_iff_iff.mpr
      rw [hMemIff, hMemIff, h_sort_mem]
    have hMemAppend : ∀ (x : ℕ) (a b : List ℕ),
        khNatMem x (a ++ b) = (khNatMem x a || khNatMem x b) := by
      intro x a b
      induction a with
      | nil => simp [khNatMem]
      | cons y ys ih =>
          simp only [List.cons_append, khNatMem]
          cases Nat.beq x y <;> simp [ih]
    intro M0 M1
    have h_trace : ∀ (f cur cycM : ℕ) (acc : List ℕ),
        (∀ x, cycM.testBit x = khNatMem x acc) →
        (khTraceCycleMask M0 M1 f cur cycM acc).2 = khTraceCycleAux M0 M1 f cur acc ∧
        (∀ x, (khTraceCycleMask M0 M1 f cur cycM acc).1.testBit x =
          khNatMem x (khTraceCycleAux M0 M1 f cur acc)) := by
      intro f
      induction f with
      | zero =>
          intro cur cycM acc hInv
          exact ⟨rfl, hInv⟩
      | succ f ih =>
          intro cur cycM acc hInv
          unfold khTraceCycleMask khTraceCycleAux
          rw [hBitTest cycM cur, hInv cur]
          cases hcur : khNatMem cur acc
          · dsimp only
            rw [hPartnerFast M0 cur, hPartnerFast M1 _, hPingNat _]
            dsimp only
            apply ih
            intro x
            let nxt := khPartner M0 cur
            change (cycM ||| ((1 <<< cur) ||| (1 <<< nxt))).testBit x =
              khNatMem x (cur :: nxt :: acc)
            rw [Nat.testBit_or, Nat.testBit_or, hInv x, hShift1Test, hShift1Test]
            simp only [khNatMem]
            cases Nat.beq x cur <;> cases Nat.beq x nxt <;> cases khNatMem x acc <;> decide
          · exact ⟨rfl, hInv⟩
    unfold khCyclesOfMatchingsFast
    have hflat : ∀ M : KhMatching,
        M.flatMap (fun p => match p with | (u, v) => [u, v]) = M.flatMap (fun p => [p.1, p.2]) :=
      fun _ => rfl
    dsimp only
    rw [hflat M0, hflat M1]
    cases ((M0.flatMap (fun p => [p.1, p.2])).all (fun x => Nat.ble x 511) &&
           (M1.flatMap (fun p => [p.1, p.2])).all (fun x => Nat.ble x 511))
    · rfl
    · dsimp only
      rw [hReifyList khForceListNatSpine hSpineNat _, Option.getD_some]
      let pts := sortNatList (M0.flatMap (fun p => [p.1, p.2]))
      let fuel := pts.length + 1
      let stepRef : (List ℕ × List (List ℕ)) → ℕ → (List ℕ × List (List ℕ)) :=
        fun (vis, acc) p =>
          if khNatMem p vis then (vis, acc)
          else
            let c := sortNatList (khTraceCycleAux M0 M1 fuel p [])
            (vis ++ c, acc ++ [c])
      have h_go : ∀ (goFn : List ℕ → ℕ → List (List ℕ) → List (List ℕ)),
          (∀ visM acc, goFn [] visM acc = acc.reverse) →
          (∀ p rest visM acc,
            goFn (p :: rest) visM acc =
              match Nat.beq (Nat.land (Nat.shiftRight visM p) 1) 1 with
              | true => goFn rest visM acc
              | false =>
                  match khTraceCycleMask M0 M1 (Nat.add pts.length 1) p 0 [] with
                  | (cycM, cRaw) =>
                      let c := sortNatListSmall cRaw
                      let visM' := Nat.lor visM cycM
                      match khPingBigNat visM' with
                      | some vmF => goFn rest vmF (c :: acc)
                      | none => goFn rest visM' (c :: acc)) →
          ∀ (rest : List ℕ) (visM : ℕ) (vis : List ℕ) (accRev : List (List ℕ)),
            (∀ x, visM.testBit x = khNatMem x vis) →
            goFn rest visM accRev = (rest.foldl stepRef (vis, accRev.reverse)).2 := by
        intro goFn hNil hCons rest
        induction rest with
        | nil =>
            intro visM vis accRev _
            rw [hNil]
            rfl
        | cons p rs ih =>
            intro visM vis accRev hVis
            rw [hCons, hBitTest visM p, hVis p]
            simp only [List.foldl_cons, stepRef]
            cases hp : khNatMem p vis
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hfuel_eq : Nat.add pts.length 1 = fuel := rfl
              rw [hfuel_eq]
              have htr := h_trace fuel p 0 [] (fun x => by simp [khNatMem, Nat.zero_testBit])
              rcases htm : khTraceCycleMask M0 M1 fuel p 0 [] with ⟨cycM, cRaw⟩
              rw [htm] at htr
              dsimp only at htr ⊢
              rw [htr.1, (hSortNatAll _).2, hPingNat _]
              dsimp only
              let c := sortNatList (khTraceCycleAux M0 M1 fuel p [])
              have hrev : (c :: accRev).reverse = accRev.reverse ++ [c] := List.reverse_cons
              rw [← hrev]
              apply ih _ (vis ++ c) (c :: accRev)
              intro x
              change (visM ||| cycM).testBit x = khNatMem x (vis ++ c)
              rw [Nat.testBit_or, hVis x, htr.2 x, hMemAppend, hMemSort x (khTraceCycleAux M0 M1 fuel p [])]
            · simp only [↓reduceIte]
              exact ih visM vis accRev hVis
      unfold khCyclesOfMatchings
      dsimp only
      conv_lhs => rw [show sortNatListSmall (M0.flatMap (fun p => [p.1, p.2])) = pts from (hSortNatAll _).2]
      exact h_go _ (fun _ _ => by simp only [khCyclesOfMatchingsFast.go]; try rfl)
        (fun p rest visM acc => by simp only [khCyclesOfMatchingsFast.go]; try rfl)
        pts 0 [] [] (fun x => by simp [khNatMem, Nat.zero_testBit])

  have hCycleIdxMasks : ∀ (cycs : List (List ℕ)) (p : ℕ),
      khCycleIdxFromMasks 0 (khRootMaskIndex cycs) p = khCycleIdxOfPt cycs p := by
    let maskOf (c : List ℕ) : ℕ := c.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) 0
    have h_mask_bit : ∀ (c : List ℕ) (m₀ p : ℕ),
        (c.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) m₀).testBit p =
          (m₀.testBit p || khNatMem p c) := by
      intro c
      induction c with
      | nil => intro m₀ p; simp [khNatMem]
      | cons x xs ih =>
          intro m₀ p
          simp only [List.foldl_cons, ih]
          change ((m₀ ||| (1 <<< x)).testBit p || khNatMem p xs) = _
          rw [Nat.testBit_or, hShift1Test]
          simp only [khNatMem]
          cases Nat.beq p x <;> cases m₀.testBit p <;> cases khNatMem p xs <;> decide
    have h_root_eq : ∀ cycs : List (List ℕ), khRootMaskIndex cycs = cycs.map maskOf := by
      intro cycs
      unfold khRootMaskIndex
      dsimp only
      rw [hReifyList khPingBigNat hPingNat _, Option.getD_some]
      congr 1
      funext c
      exact hFoldlOpt khPingBigNat (hInjOfId _ hPingNat) _ 0 c
    have h_loop : ∀ (cs : List (List ℕ)) (i p : ℕ),
        khCycleIdxFromMasks i (cs.map maskOf) p =
          match (List.range cs.length).find? (fun k => khNatMem p (cs.getD k [])) with
          | some k => i + k
          | none => 0 := by
      intro cs
      induction cs with
      | nil => intro i p; rfl
      | cons c rest ih =>
          intro i p
          simp only [List.map_cons, khCycleIdxFromMasks, List.length_cons, List.range_succ_eq_map]
          rw [hBitTest (maskOf c) p, h_mask_bit c 0 p, Nat.zero_testBit, Bool.false_or]
          have h0 : (c :: rest).getD 0 [] = c := rfl
          cases hmem : khNatMem p c
          · dsimp only [List.find?]
            rw [h0, hmem]
            dsimp only
            rw [ih (i + 1) p, List.find?_map]
            have hcomp : ((fun k => khNatMem p ((c :: rest).getD k [])) ∘ Nat.succ) =
                (fun k => khNatMem p (rest.getD k [])) := by
              funext k; rfl
            rw [hcomp]
            cases (List.range rest.length).find? (fun k => khNatMem p (rest.getD k [])) with
            | none => rfl
            | some k => dsimp only [Option.map]; change i + 1 + k = i + (k + 1); omega
          · simp only [List.find?, h0, hmem, Nat.add_zero]
    intro cycs p
    rw [h_root_eq, h_loop cycs 0 p]
    unfold khCycleIdxOfPt
    cases (List.range cycs.length).find? (fun i => khNatMem p (cycs.getD i [])) <;> simp

  
  let byteAt (w v : ℕ) : ℕ := Nat.land (Nat.shiftRight w (Nat.shiftLeft v 3)) 255

  have hByteUfSim : ∀ (nVerts : ℕ) (pairs : List (ℕ × ℕ)),
      nVerts ≤ 32 →
      (∀ e ∈ pairs, e.1 < nVerts ∧ e.2 < nVerts) →
      let parW := pairs.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) khInitParByte32
      let vRootW := khBuildVRootByte nVerts 0 parW 0
      let par := pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts)
      ∀ v < nVerts, byteAt vRootW v = khUfFindAux par nVerts v := by
    have h_sh3 : ∀ v : ℕ, Nat.shiftLeft v 3 = 8 * v := by
      intro v; change v <<< 3 = 8 * v; rw [Nat.shiftLeft_eq]; omega
    have h_byteAt_lt : ∀ w v : ℕ, byteAt w v < 256 := by
      intro w v
      change ((w >>> (v <<< 3)) &&& (2 ^ 8 - 1)) < 256
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have h_255_bit : ∀ b : ℕ, b < 8 → (255 : ℕ).testBit b = true := by decide
    have h_byteAt_bit : ∀ w v b : ℕ,
        (byteAt w v).testBit b = (decide (b < 8) && w.testBit (8 * v + b)) := by
      intro w v b
      by_cases hb : b < 8
      · rw [decide_eq_true hb, Bool.true_and]
        change (((w >>> (Nat.shiftLeft v 3)) &&& 255).testBit b) = _
        rw [Nat.testBit_and, Nat.testBit_shiftRight, h_sh3, h_255_bit b hb, Bool.and_true]
      · rw [decide_eq_false hb, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        calc byteAt w v < 2 ^ 8 := h_byteAt_lt w v
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h_byteAt_val : ∀ (w v y : ℕ), y < 256 →
        (∀ b < 8, w.testBit (8 * v + b) = y.testBit b) → byteAt w v = y := by
      intro w v y hy hbits
      apply Nat.eq_of_testBit_eq
      intro b
      rw [h_byteAt_bit]
      by_cases hb : b < 8
      · rw [decide_eq_true hb, Bool.true_and, hbits b hb]
      · rw [decide_eq_false hb, Bool.false_and]
        symm
        apply Nat.testBit_lt_two_pow
        calc y < 2 ^ 8 := hy
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h_byteAt_congr : ∀ (w₁ w₂ v : ℕ),
        (∀ b < 8, w₁.testBit (8 * v + b) = w₂.testBit (8 * v + b)) →
        byteAt w₁ v = byteAt w₂ v := by
      intro w₁ w₂ v hbits
      apply Nat.eq_of_testBit_eq
      intro b
      rw [h_byteAt_bit, h_byteAt_bit]
      by_cases hb : b < 8
      · rw [decide_eq_true hb, Bool.true_and, Bool.true_and, hbits b hb]
      · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
    have h_initByte : ∀ v : ℕ, v < 32 → byteAt khInitParByte32 v = v := by decide
    have h_maskAll : ∀ k : ℕ, k < 256 → khMaskAllBytes32.testBit k = true := by
      have hM : khMaskAllBytes32 = 2 ^ 256 - 1 := by decide
      intro k hk
      have hpow : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) hk
      have hand : (2 ^ k) &&& khMaskAllBytes32 = 2 ^ k := by
        rw [hM, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hpow]
      have htb : ((2 ^ k) &&& khMaskAllBytes32).testBit k = (2 ^ k).testBit k :=
        congrArg (fun n => n.testBit k) hand
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and] at htb
      exact htb
    let ByteUfCoupled (nVerts parW : ℕ) (par : List ℕ) : Prop :=
      nVerts ≤ 32 ∧ par.length = nVerts ∧
      ∀ v < nVerts, par.getD v v < nVerts ∧ byteAt parW v = par.getD v v
    have h_uf_find_coupled : ∀ (nVerts parW : ℕ) (par : List ℕ),
        ByteUfCoupled nVerts parW par →
        ∀ (fuel u : ℕ), u < nVerts →
          khUfFindByte parW fuel u = khUfFindAux par fuel u ∧ khUfFindAux par fuel u < nVerts := by
      intro nVerts parW par hC fuel
      induction fuel with
      | zero => intro u hu; exact ⟨rfl, hu⟩
      | succ fuel ih =>
          intro u hu
          obtain ⟨hpu_lt, hpu_eq⟩ := hC.2.2 u hu
          unfold khUfFindByte khUfFindAux
          change (match Nat.beq (byteAt parW u) u with
                  | true => u
                  | false => khUfFindByte parW fuel (byteAt parW u)) =
                 (if Nat.beq (par.getD u u) u = true then u else khUfFindAux par fuel (par.getD u u)) ∧
                 (if Nat.beq (par.getD u u) u = true then u else khUfFindAux par fuel (par.getD u u)) < nVerts
          rw [hpu_eq]
          cases hbeq : Nat.beq (par.getD u u) u
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (par.getD u u) hpu_lt
          · simp only [↓reduceIte]
            exact ⟨trivial, hu⟩
    have h_uf_union_coupled : ∀ (nVerts parW : ℕ) (par : List ℕ) (x y : ℕ),
        ByteUfCoupled nVerts parW par → x < nVerts → y < nVerts →
        ByteUfCoupled nVerts (khUfUnionByte parW nVerts x y) (khUfUnion par x y) := by
      intro nVerts parW par x y hC hx hy
      have ⟨hn32, hlen, hpar⟩ := hC
      obtain ⟨hrx_eq, hrx_lt⟩ := h_uf_find_coupled nVerts parW par hC nVerts x hx
      obtain ⟨hry_eq, hry_lt⟩ := h_uf_find_coupled nVerts parW par hC nVerts y hy
      unfold khUfUnionByte khUfUnion
      dsimp only
      rw [hlen, hrx_eq, hry_eq]
      let rx := khUfFindAux par nVerts x
      let ry := khUfFindAux par nVerts y
      cases heq : Nat.beq rx ry
      · dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hPingNat _, Option.getD_some]
        refine ⟨hn32, by rw [List.length_set, hlen], ?_⟩
        intro v hv
        have hset_getD : (par.set rx ry).getD v v = if v = rx then ry else par.getD v v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set]
          by_cases hvr : rx = v
          · subst hvr
            simp only [↓reduceIte, if_pos (by omega : rx < par.length), Option.getD_some]
          · have hvne : v ≠ rx := fun h => hvr h.symm
            rw [if_neg hvr, if_neg hvne, ← List.getD_eq_getElem?_getD]
        change (par.set rx ry).getD v v < nVerts ∧
          byteAt (Nat.lor (Nat.land parW (Nat.xor khMaskAllBytes32 (Nat.shiftLeft 255 (Nat.shiftLeft rx 3))))
            (Nat.shiftLeft (Nat.land ry 255) (Nat.shiftLeft rx 3))) v = (par.set rx ry).getD v v
        rw [hset_getD]
        have hry_256 : ry < 256 := by omega
        have hry_and : Nat.land ry 255 = ry := by
          change ry &&& (2 ^ 8 - 1) = ry
          rw [Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt hry_256
        rw [hry_and]
        let sh := Nat.shiftLeft rx 3
        let res := Nat.lor (Nat.land parW (Nat.xor khMaskAllBytes32 (Nat.shiftLeft 255 sh)))
                     (Nat.shiftLeft ry sh)
        have hsh : sh = 8 * rx := h_sh3 rx
        by_cases hv : v = rx
        · subst hv
          simp only [↓reduceIte]
          refine ⟨hry_lt, ?_⟩
          apply h_byteAt_val res rx ry hry_256
          intro b hb
          have hk256 : 8 * rx + b < 256 := by omega
          change (((parW &&& (khMaskAllBytes32 ^^^ (255 <<< sh))) ||| (ry <<< sh)).testBit (8 * rx + b)) =
            ry.testBit b
          rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
              Nat.testBit_shiftLeft, hsh, h_maskAll _ hk256]
          have hge : 8 * rx + b ≥ 8 * rx := by omega
          have hsub : 8 * rx + b - 8 * rx = b := by omega
          rw [decide_eq_true hge, Bool.true_and, Bool.true_and, hsub, h_255_bit b hb]
          simp
        · simp only [hv, ↓reduceIte]
          obtain ⟨hpv_lt, hpv_eq⟩ := hpar v ‹v < nVerts›
          refine ⟨hpv_lt, ?_⟩
          rw [← hpv_eq]
          apply h_byteAt_congr res parW v
          intro b hb
          have hk256 : 8 * v + b < 256 := by omega
          change (((parW &&& (khMaskAllBytes32 ^^^ (255 <<< sh))) ||| (ry <<< sh)).testBit (8 * v + b)) = _
          rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
              Nat.testBit_shiftLeft, hsh, h_maskAll _ hk256]
          by_cases hlt : v < rx
          · have hnge : ¬ (8 * v + b ≥ 8 * rx) := by omega
            rw [decide_eq_false hnge, Bool.false_and, Bool.false_and]
            simp
          · have hgt : rx < v := by omega
            have hge : 8 * v + b ≥ 8 * rx := by omega
            have hsub8 : 8 ≤ 8 * v + b - 8 * rx := by omega
            have h255_f : (255 : ℕ).testBit (8 * v + b - 8 * rx) = false := by
              apply Nat.testBit_lt_two_pow
              calc 255 < 2 ^ 8 := by decide
                _ ≤ 2 ^ (8 * v + b - 8 * rx) := Nat.pow_le_pow_right (by decide) hsub8
            have hry_f : ry.testBit (8 * v + b - 8 * rx) = false := by
              apply Nat.testBit_lt_two_pow
              calc ry < 2 ^ 8 := hry_256
                _ ≤ 2 ^ (8 * v + b - 8 * rx) := Nat.pow_le_pow_right (by decide) hsub8
            rw [decide_eq_true hge, Bool.true_and, Bool.true_and, h255_f, hry_f]
            simp
      · dsimp only
        simp only [↓reduceIte]
        exact hC
    have h_build_vroot : ∀ (rem v parW acc : ℕ),
        (∀ u ≥ v, ∀ b < 8, acc.testBit (8 * u + b) = false) →
        ∀ u < v + rem,
          byteAt (khBuildVRootByte rem v parW acc) u =
            if u < v then byteAt acc u else Nat.land (khUfFindByte parW (v + rem) u) 255 := by
      intro rem
      induction rem with
      | zero =>
          intro v parW acc _ u hu
          unfold khBuildVRootByte
          rw [hPingNat acc, Option.getD_some, if_pos (by omega)]
      | succ rem ih =>
          intro v parW acc hzero u hu
          unfold khBuildVRootByte
          dsimp only
          rw [hPingNat _, hReifyNat _]
          dsimp only
          let rv8 := Nat.land (khUfFindByte parW (v + (rem + 1)) v) 255
          let acc' := Nat.lor acc (Nat.shiftLeft rv8 (Nat.shiftLeft v 3))
          have hrv8_lt : rv8 < 256 := by
            change (_ &&& (2 ^ 8 - 1)) < 256
            rw [Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (by decide)
          have hzero' : ∀ u' ≥ v + 1, ∀ b < 8, acc'.testBit (8 * u' + b) = false := by
            intro u' hu' b hb
            change (acc ||| (rv8 <<< (Nat.shiftLeft v 3))).testBit (8 * u' + b) = false
            rw [Nat.testBit_or, hzero u' (by omega) b hb, Bool.false_or, Nat.testBit_shiftLeft, h_sh3]
            have hge : 8 * u' + b ≥ 8 * v := by omega
            rw [decide_eq_true hge, Bool.true_and]
            apply Nat.testBit_lt_two_pow
            calc rv8 < 2 ^ 8 := hrv8_lt
              _ ≤ 2 ^ (8 * u' + b - 8 * v) := Nat.pow_le_pow_right (by decide) (by omega)
          have h_step := ih (v + 1) parW acc' hzero' u (by omega)
          have hadd : (v + 1) + rem = v + (rem + 1) := by omega
          rw [hadd] at h_step
          change byteAt (khBuildVRootByte rem (v + 1) parW acc') u = _
          rw [h_step]
          by_cases huv : u < v
          · rw [if_pos (by omega), if_pos huv]
            apply h_byteAt_congr acc' acc u
            intro b hb
            change (acc ||| (rv8 <<< (Nat.shiftLeft v 3))).testBit (8 * u + b) = _
            rw [Nat.testBit_or, Nat.testBit_shiftLeft, h_sh3]
            have hnge : ¬ (8 * u + b ≥ 8 * v) := by omega
            rw [decide_eq_false hnge, Bool.false_and, Bool.or_false]
          · by_cases heq : u = v
            · subst heq
              rw [if_pos (by omega), if_neg (by omega)]
              apply h_byteAt_val acc' u rv8 hrv8_lt
              intro b hb
              change (acc ||| (rv8 <<< (Nat.shiftLeft u 3))).testBit (8 * u + b) = _
              rw [Nat.testBit_or, hzero u (le_refl u) b hb, Bool.false_or, Nat.testBit_shiftLeft, h_sh3]
              have hge : 8 * u + b ≥ 8 * u := by omega
              have hsub : 8 * u + b - 8 * u = b := by omega
              rw [decide_eq_true hge, Bool.true_and, hsub]
            · rw [if_neg (by omega), if_neg huv]
    intro nVerts pairs hn32 hpairs
    have h_init : ByteUfCoupled nVerts khInitParByte32 (List.range nVerts) := by
      refine ⟨hn32, List.length_range, ?_⟩
      intro v hv
      have hget : (List.range nVerts).getD v v = v := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_range hv]; rfl
      rw [hget]
      exact ⟨hv, h_initByte v (by omega)⟩
    have h_fold : ∀ (ps : List (ℕ × ℕ)) (w₀ : ℕ) (p₀ : List ℕ),
        ByteUfCoupled nVerts w₀ p₀ →
        (∀ e ∈ ps, e.1 < nVerts ∧ e.2 < nVerts) →
        ByteUfCoupled nVerts
          (ps.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) w₀)
          (ps.foldl (fun p e => khUfUnion p e.1 e.2) p₀) := by
      intro ps
      induction ps with
      | nil => intro w₀ p₀ hC _; exact hC
      | cons e es ih =>
          intro w₀ p₀ hC hes
          have he := hes e List.mem_cons_self
          exact ih _ _ (h_uf_union_coupled nVerts w₀ p₀ e.1 e.2 hC he.1 he.2)
            (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
    have hC_end := h_fold pairs khInitParByte32 (List.range nVerts) h_init hpairs
    dsimp only
    intro v hv
    have hb := h_build_vroot nVerts 0
      (pairs.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) khInitParByte32) 0
      (fun _ _ _ _ => Nat.zero_testBit _) v (by omega)
    simp only [Nat.zero_add, Nat.not_lt_zero, ↓reduceIte] at hb
    obtain ⟨hf_eq, hf_lt⟩ := h_uf_find_coupled nVerts _ _ hC_end nVerts v hv
    rw [hb, hf_eq]
    change (khUfFindAux _ nVerts v &&& (2 ^ 8 - 1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)

  
  
  
  have hCycIdxLt : ∀ (cycs : List (List ℕ)) (p : ℕ),
      1 ≤ cycs.length → khCycleIdxOfPt cycs p < cycs.length := by
    intro cycs p hpos
    unfold khCycleIdxOfPt
    cases hf : (List.range cycs.length).find? (fun i => khNatMem p (cycs.getD i [])) with
    | none => dsimp only [Option.getD]; omega
    | some k =>
        dsimp only [Option.getD]
        exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

  have hHorizSpec : ∀ bPrev c01 cOut sm0 sm1 mF res0 res1,
      khEvalHorizTopo (khBuildHorizTopo bPrev c01 cOut sm0 sm1 res0 res1) mF =
        khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res0 res1 := by
    let xCntFn (r0 r1 : Bool) : ℕ :=
      match Bool.beq r0 r1 with | true => 2 | false => 1
    let ndFn (B : List ℕ) (c01 : List (List ℕ)) (r0 r1 : Bool) (nd : ℕ) : ℕ :=
      match Nat.blt nd B.length with
      | true => khCycleIdxOfPt c01 (B.getD nd 0)
      | false =>
          match !r0 && !r1 with
          | true => match Nat.blt (nd - B.length) 2 with | true => c01.length | false => c01.length + 1
          | false =>
              match r0 && r1 with
              | true => match Nat.beq (nd - B.length) 0 || Nat.beq (nd - B.length) 3 with | true => c01.length | false => c01.length + 1
              | false => c01.length
    have h_boolEq : ∀ r0 r1 : Bool, khBoolEq r0 r1 = Bool.beq r0 r1 := by
      intro r0 r1; cases r0 <;> cases r1 <;> decide
    have h_ble_succ_blt' : ∀ a b : ℕ, Nat.ble (a + 1) b = Nat.blt a b := h_ble_succ_blt
    intro B c01 cOut sm0 sm1 mF res0 res1
    cases hguard : (res0 && !res1)
    · 
      let kB := B.length
      let nF := c01.length
      let xCnt := xCntFn res0 res1
      let nL0 := sm0.loops.length
      let nL1 := sm1.loops.length
      let nVerts := (nF + xCnt) + (nL0 + nL1)
      let nodeDiskRef : ℕ → ℕ := ndFn B c01 res0 res1
      let par0 := List.range nVerts
      let par1Ref := sm0.glues.foldl (fun p e => khUfUnion p (nodeDiskRef e.1) (nodeDiskRef e.2)) par0
      let par2Ref := (List.range nL0).foldl (fun p i =>
        (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + i) (nodeDiskRef nd)) p) par1Ref
      let par3Ref := (List.range nL1).foldl (fun p i =>
        (sm1.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + nL0 + i) (nodeDiskRef nd)) p) par2Ref
      let vRoot : List ℕ := (List.range nVerts).map (fun v => khUfFindAux par3Ref nVerts v)
      let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      let edges := sm0.glues.map (fun e => nodeDiskRef e.1)
      let ndOfLbl (lbl : ℕ) : ℕ :=
        ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
      let outRoots := cOut.map (fun cyc => nodeDiskRef (ndOfLbl (cyc.headD 0)))
      let mkHorizComp (r : ℕ) : Option KhHorizCompDesc :=
        let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
        let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
        let outIdxs := (List.range outRoots.length).filter (fun idx =>
          Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
        let kOut := outIdxs.length
        if Nat.ble (kOut + vCnt) (2 + eCnt) then
          let twoG := (2 + eCnt) - (kOut + vCnt)
          if Nat.beq (twoG &&& 1) 0 then
            let g := twoG >>> 1
            let wt := 1 <<< g
            let fIdxs := (List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)
            let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
            let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r)
            let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
            let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
            let extraOpts : List (ℕ × ℕ × ℕ) :=
              [(0, allCaps1, 0)] ++
              caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
              cups.map (fun j => (1, allCaps1, 1 <<< j))
            some (fIdxs, g, wt, kOut, allOut1, outIdxs, extraOpts)
          else none
        else none
      let horizBuildCanon : List ℕ → List KhHorizCompDesc → Option (List KhHorizCompDesc) :=
        fun rs => List.rec (fun acc => some acc.reverse)
          (fun r _ ih acc =>
            match mkHorizComp r with
            | none => none
            | some c => ih (c :: acc)) rs

      have h_nV_eq : (c01.length + xCnt) + (sm0.loops.length + sm1.loops.length) = nVerts := rfl
      have hxCnt_pos : 1 ≤ xCnt := by
        dsimp [xCnt, xCntFn]; cases res0 <;> cases res1 <;> decide
      have h_nd_lt : ∀ nd : ℕ, nodeDiskRef nd < nVerts := by
        intro nd
        dsimp only [nodeDiskRef, ndFn, nVerts, nF, nL0, nL1]
        cases Nat.blt nd B.length
        · cases res0 <;> cases res1
          · have hx2 : xCnt = 2 := by dsimp [xCnt, xCntFn]; decide
            rw [hx2]; dsimp [Bool.not, Bool.and]
            cases Nat.blt (nd - B.length) 2 <;> dsimp only <;> omega
          · have hx1 : xCnt = 1 := by dsimp [xCnt, xCntFn]; decide
            rw [hx1]; dsimp [Bool.not, Bool.and]; omega
          · cases hguard
          · have hx2 : xCnt = 2 := by dsimp [xCnt, xCntFn]; decide
            rw [hx2]; dsimp [Bool.not, Bool.and]
            cases (Nat.beq (nd - B.length) 0 || Nat.beq (nd - B.length) 3) <;> dsimp only <;> omega
        · dsimp only
          cases c01 with
          | nil =>
              have h0 : khCycleIdxOfPt [] (B.getD nd 0) = 0 := rfl
              rw [h0]; simp only [List.length_nil]; omega
          | cons hd tl =>
              have hlt := hCycIdxLt (hd :: tl) (B.getD nd 0) (by simp only [List.length_cons]; omega)
              omega

      have h_vRoot_getD : ∀ (v d : ℕ), v < nVerts → vRoot.getD v d = khUfFindAux par3Ref nVerts v := by
        intro v d hv
        dsimp [vRoot]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
        rfl

      have h_build_eq : khBuildHorizTopo B c01 cOut sm0 sm1 res0 res1 = horizBuildCanon roots [] := by
        unfold khBuildHorizTopo
        rw [hguard]
        dsimp only
        simp only [h_boolEq, h_nat_add, h_nat_sub, h_ble_succ_blt', hCycleIdxFast, hCycleIdxMasks]
        cases hfast : (Nat.ble ((c01.length + xCnt) + (sm0.loops.length + sm1.loops.length)) 32 &&
            B.all (fun x => Nat.ble x 511))
        · 
          dsimp only
          have hRfPar : ∀ xs : List ℕ, khReifyList khReifyNat xs = some xs := hReifyList _ hReifyNat
          simp only [hFoldlOpt _ (hInjOfId _ hRfPar), hUfUnionFast, hUfFindFast]
          change khBuildHorizTopo.buildCompsSlow nF xCnt nL0 nL1 nVerts vRoot edges outRoots roots [] =
            horizBuildCanon roots []
          suffices ∀ rs acc,
              khBuildHorizTopo.buildCompsSlow nF xCnt nL0 nL1 nVerts vRoot edges outRoots rs acc =
                horizBuildCanon rs acc from this roots []
          intro rs acc
          induction rs generalizing acc with
          | nil => simp only [khBuildHorizTopo.buildCompsSlow]; try rfl
          | cons r rs ih =>
              simp only [khBuildHorizTopo.buildCompsSlow, h_nat_add, h_nat_sub, h_nat_shl, h_nat_shr,
                h_nat_land, hSumNatFast]
              dsimp only [horizBuildCanon, mkHorizComp]
              cases Nat.ble ((List.length _) + (List.length _)) (2 + (List.length _))
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                cases Nat.beq (_ &&& 1) 0
                · simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]
                  exact ih _
        · 
          dsimp only
          have hn32 : nVerts ≤ 32 := by
            have hb1 := (Bool.and_eq_true _ _).mp hfast
            rw [h_nV_eq, h_ble_true] at hb1
            exact hb1.1
          let pairs1 := sm0.glues.map (fun e => (nodeDiskRef e.1, nodeDiskRef e.2))
          let pairs2 := (List.range nL0).flatMap (fun i =>
            (sm0.loops.getD i []).map (fun nd => (nF + xCnt + i, nodeDiskRef nd)))
          let pairs3 := (List.range nL1).flatMap (fun i =>
            (sm1.loops.getD i []).map (fun nd => (nF + xCnt + nL0 + i, nodeDiskRef nd)))
          let pairs := pairs1 ++ pairs2 ++ pairs3
          have hpairs_lt : ∀ e ∈ pairs, e.1 < nVerts ∧ e.2 < nVerts := by
            intro e he
            simp only [pairs, pairs1, pairs2, pairs3, List.mem_append, List.mem_map,
              List.mem_flatMap, List.mem_range] at he
            rcases he with (⟨g, _, rfl⟩ | ⟨i, hi, nd, _, rfl⟩) | ⟨i, hi, nd, _, rfl⟩
            · exact ⟨h_nd_lt g.1, h_nd_lt g.2⟩
            · exact ⟨by dsimp [nVerts]; omega, h_nd_lt nd⟩
            · exact ⟨by dsimp [nVerts]; omega, h_nd_lt nd⟩
          have h_par3_ref_eq : par3Ref = pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts) := by
            simp only [pairs, pairs1, pairs2, pairs3, List.foldl_append, List.foldl_flatMap, List.foldl_map]
            rfl
          let par3Fast :=
            khFoldlOpt khPingBigNat
              (fun p i => khFoldlOpt khPingBigNat
                (fun p' nd => khUfUnionByte p' nVerts (nF + xCnt + nL0 + i) (nodeDiskRef nd))
                p (sm1.loops.getD i []))
              (khFoldlOpt khPingBigNat
                (fun p i => khFoldlOpt khPingBigNat
                  (fun p' nd => khUfUnionByte p' nVerts (nF + xCnt + i) (nodeDiskRef nd))
                  p (sm0.loops.getD i []))
                (khFoldlOpt khPingBigNat
                  (fun p e => khUfUnionByte p nVerts (nodeDiskRef e.1) (nodeDiskRef e.2))
                  khInitParByte32 sm0.glues)
                (List.range nL0))
              (List.range nL1)
          have h_par3_fast_eq : par3Fast = pairs.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) khInitParByte32 := by
            dsimp only [par3Fast, pairs, pairs1, pairs2, pairs3]
            simp only [hFoldlOpt khPingBigNat (hInjOfId _ hPingNat),
              List.foldl_append, List.foldl_flatMap, List.foldl_map]
          let vRootW := khBuildVRootByte nVerts 0 par3Fast 0
          have h_getRoot : ∀ v < nVerts, byteAt vRootW v = khUfFindAux par3Ref nVerts v := by
            intro v hv
            dsimp [vRootW]
            rw [h_par3_fast_eq, h_par3_ref_eq]
            exact hByteUfSim nVerts pairs hn32 hpairs_lt v hv
          have h_roots_eq :
              (List.range nVerts).filter (fun r => Nat.beq (byteAt vRootW r) r) = roots := by
            apply List.filter_congr
            intro r hr
            have hr_lt := List.mem_range.mp hr
            rw [h_getRoot r hr_lt, h_vRoot_getD r r hr_lt]
          have hRfEO : ∀ xs : List (ℕ × ℕ × ℕ),
              khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat)) xs = some xs :=
            hReifyList _ (hReifyPair _ _ hReifyNat hRfPairNat)
          change khBuildHorizTopo.buildComps nF xCnt nL0 nL1 (byteAt vRootW) (List.range nVerts)
              (sm0.glues.map (fun e => byteAt vRootW (nodeDiskRef e.1)))
              (cOut.map (fun cyc => byteAt vRootW (nodeDiskRef (ndOfLbl (cyc.headD 0)))))
              (cOut.map (fun cyc => byteAt vRootW (nodeDiskRef (ndOfLbl (cyc.headD 0))))).length
              ((List.range nVerts).filter (fun r => Nat.beq (byteAt vRootW r) r)) [] =
            horizBuildCanon roots []
          apply hApply2
          · exact h_roots_eq
          · intro rs acc
            induction rs generalizing acc with
            | nil => simp only [khBuildHorizTopo.buildComps]; try rfl
            | cons r rs ih =>
                simp only [khBuildHorizTopo.buildComps, h_nat_add, h_nat_sub, h_nat_shl, h_nat_shr,
                  h_nat_land, hSumNatFast, hSpineNat, hRfEO, Option.getD_some]
                dsimp only [horizBuildCanon, mkHorizComp]
                have hvCnt_eq :
                    ((List.range nVerts).filter (fun v => Nat.beq (byteAt vRootW v) r)).length =
                      ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length := by
                  congr 1; apply List.filter_congr; intro v hv
                  have hv_lt := List.mem_range.mp hv
                  rw [h_getRoot v hv_lt, h_vRoot_getD v 0 hv_lt]
                have heCnt_eq :
                    ((sm0.glues.map (fun e => byteAt vRootW (nodeDiskRef e.1))).filter (Nat.beq r)).length =
                      (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length := by
                  have hmap : sm0.glues.map (fun e => byteAt vRootW (nodeDiskRef e.1)) =
                      edges.map (byteAt vRootW) := by
                    dsimp [edges]; rw [List.map_map]; rfl
                  rw [hmap, List.filter_map, List.length_map]
                  congr 1; apply List.filter_congr; intro e he
                  simp only [edges, List.mem_map] at he
                  obtain ⟨g, _, rfl⟩ := he
                  have hlt := h_nd_lt g.1
                  rw [Function.comp_apply, h_beq_comm, h_getRoot _ hlt, h_vRoot_getD _ 0 hlt]
                have hout_eq :
                    (List.range (cOut.map (fun cyc => byteAt vRootW (nodeDiskRef (ndOfLbl (cyc.headD 0))))).length).filter
                      (fun idx => Nat.beq ((cOut.map (fun cyc => byteAt vRootW (nodeDiskRef (ndOfLbl (cyc.headD 0))))).getD idx 256) r) =
                    (List.range outRoots.length).filter (fun idx => Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r) := by
                  have hmap_out : cOut.map (fun cyc => byteAt vRootW (nodeDiskRef (ndOfLbl (cyc.headD 0)))) =
                      outRoots.map (byteAt vRootW) := by
                    dsimp [outRoots]; rw [List.map_map]; rfl
                  rw [hmap_out, List.length_map]
                  apply List.filter_congr
                  intro idx hidx
                  have hidx_lt := List.mem_range.mp hidx
                  have hu_eq : outRoots[idx]? = some outRoots[idx] :=
                    List.getElem?_eq_some_iff.mpr ⟨hidx_lt, rfl⟩
                  have hu_mem : outRoots[idx] ∈ outRoots := List.mem_of_getElem? hu_eq
                  simp only [outRoots, List.mem_map] at hu_mem
                  obtain ⟨cyc, _, hcyc_eq⟩ := hu_mem
                  have hu_lt : outRoots[idx] < nVerts := by rw [← hcyc_eq]; exact h_nd_lt _
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hu_eq]
                  dsimp only [Option.map, Option.getD]
                  have hgd : outRoots.getD idx 0 = outRoots[idx] := by
                    rw [List.getD_eq_getElem?_getD, hu_eq]; rfl
                  rw [hgd, h_getRoot _ hu_lt, h_vRoot_getD _ 0 hu_lt]
                have hfIdxs_eq :
                    (List.range nF).filter (fun i => Nat.beq (byteAt vRootW i) r) =
                      (List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r) := by
                  apply List.filter_congr; intro i hi
                  have hi_lt : i < nVerts := by have := List.mem_range.mp hi; dsimp [nVerts]; omega
                  rw [h_getRoot i hi_lt, h_vRoot_getD i 0 hi_lt]
                have hcaps_eq :
                    (List.range nL0).filter (fun i => Nat.beq (byteAt vRootW (nF + xCnt + i)) r) =
                      (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r) := by
                  apply List.filter_congr; intro i hi
                  have hi_lt : nF + xCnt + i < nVerts := by have := List.mem_range.mp hi; dsimp [nVerts]; omega
                  rw [h_getRoot _ hi_lt, h_vRoot_getD _ 0 hi_lt]
                have hcups_eq :
                    (List.range nL1).filter (fun i => Nat.beq (byteAt vRootW (nF + xCnt + nL0 + i)) r) =
                      (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r) := by
                  apply List.filter_congr; intro i hi
                  have hi_lt : nF + xCnt + nL0 + i < nVerts := by have := List.mem_range.mp hi; dsimp [nVerts]; omega
                  rw [h_getRoot _ hi_lt, h_vRoot_getD _ 0 hi_lt]
                rw [hvCnt_eq, heCnt_eq, hout_eq]
                cases Nat.ble ((List.length _) + (List.length _)) (2 + (List.length _))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]
                  cases Nat.beq (_ &&& 1) 0
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                  · simp only [↓reduceIte]
                    rw [hfIdxs_eq, hcaps_eq, hcups_eq]
                    exact ih _

      
      rw [h_build_eq]
      unfold khHorizDeloopAllBits
      rw [hguard]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h_xCnt_ite : (if Bool.beq res0 res1 = true then 2 else 1) = xCnt := by
        dsimp [xCnt, xCntFn]; cases Bool.beq res0 res1 <;> rfl
      have h_nd_ite : ∀ nd : ℕ,
          (if Nat.blt nd B.length = true then khCycleIdxOfPt c01 (B.getD nd 0)
           else if (!res0 && !res1) = true then (if Nat.blt (nd - B.length) 2 = true then c01.length else c01.length + 1)
           else if (res0 && res1) = true then (if (Nat.beq (nd - B.length) 0 || Nat.beq (nd - B.length) 3) = true then c01.length else c01.length + 1)
           else c01.length) = nodeDiskRef nd := by
        intro nd; dsimp [nodeDiskRef, ndFn]
        cases Nat.blt nd B.length <;> simp only [Bool.false_eq_true, ↓reduceIte]
        cases !res0 && !res1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · cases res0 && res1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
          cases (Nat.beq (nd - B.length) 0 || Nat.beq (nd - B.length) 3) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · cases Nat.blt (nd - B.length) 2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      have hnF_f : c01.length = nF := rfl
      have hnL0_f : sm0.loops.length = nL0 := rfl
      have hnL1_f : sm1.loops.length = nL1 := rfl
      have h_nV_ref : nF + xCnt + nL0 + nL1 = nVerts := by dsimp [nVerts]; omega
      have h_glue_fold_fn :
          sm0.glues.foldl (fun p (n1, n2) => khUfUnion p (nodeDiskRef n1) (nodeDiskRef n2)) par0 = par1Ref := by
        first | (dsimp [par1Ref]; done) | (dsimp [par1Ref]; congr 1; funext p ⟨n1, n2⟩; try rfl)
      have h_glue_map_fn :
          sm0.glues.map (fun (n1, _) => nodeDiskRef n1) = edges := by
        first | (dsimp [edges]; done) | (dsimp [edges]; congr 1; funext ⟨n1, n2⟩; try rfl)
      simp only [h_xCnt_ite, h_nd_ite]
      simp only [hnF_f, hnL0_f, hnL1_f, h_nV_ref, h_glue_fold_fn, h_glue_map_fn]
      have h_dots_eq : ∀ (L : List ℕ) (P Q : ℕ → Bool),
          ((L.filter P).filter Q).length =
            khSumNatList (L.filterMap (fun i => if P i && Q i then some 1 else none)) := by
        intro L P Q
        induction L with
        | nil => rfl
        | cons x xs ih =>
            cases hP : P x <;> cases hQ : Q x <;>
              simp only [List.filter_cons, List.filterMap_cons, hP, hQ,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, khSumNatList, ih]
            omega
      let evalStep : List (ℕ × ℕ × ℕ × ℕ) → KhHorizCompDesc → List (ℕ × ℕ × ℕ × ℕ) :=
        fun acc comp =>
          match acc.isEmpty with
          | true => []
          | false =>
              match comp with
              | (fIdxs, g, wt, kOut, allOut1, outIdxs, extraOpts) =>
                  let baseDots := (fIdxs.filter (khTestBitFast mF)).length
                  let d0 := Nat.add baseDots g
                  let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
                    extraOpts.flatMap (fun eo =>
                      match eo with
                      | (exD, b0M, b1M) =>
                          let totD := Nat.add d0 exD
                          match Nat.beq kOut 0 with
                          | true => match Nat.beq totD 1 with | true => [(b0M, b1M, 0, wt)] | false => []
                          | false =>
                              match Nat.ble 2 totD with
                              | true => []
                              | false =>
                                  match Nat.beq totD 1 with
                                  | true => [(b0M, b1M, allOut1, wt)]
                                  | false => outIdxs.map (fun idx => (b0M, b1M, Nat.sub allOut1 (Nat.shiftLeft 1 idx), wt)))
                  match compChoices.isEmpty with
                  | true => []
                  | false =>
                      acc.flatMap (fun qA =>
                        match qA with
                        | (b0A, b1A, mA, wA) =>
                            compChoices.map (fun qC =>
                              match qC with
                              | (b0C, b1C, mC, wC) =>
                                  (Nat.add b0A b0C, Nat.add b1A b1C, Nat.add mA mC, Nat.mul wA wC)))
      let refStep : List (ℕ × ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ × ℕ) :=
        fun acc r =>
          if acc.isEmpty then []
          else
            let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
            let vCnt := vVerts.length
            let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
              if Nat.beq (vRoot.getD i 0) r && khTestBit mF i then some 1 else none))
            let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
            let outIdxs := (List.range outRoots.length).filter (fun idx =>
              Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
            let kOut := outIdxs.length
            if Nat.blt (2 + eCnt) (kOut + vCnt) then []
            else
              let twoG := (2 + eCnt) - (kOut + vCnt)
              if !Nat.beq (twoG &&& 1) 0 then []
              else
                let g := twoG >>> 1
                let d0 := baseDots + g
                let wt := 1 <<< g
                let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
                let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r)
                let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
                let extraOpts : List (ℕ × ℕ × ℕ) :=
                  [(0, allCaps1, 0)] ++
                  caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
                  cups.map (fun j => (1, allCaps1, 1 <<< j))
                let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
                  extraOpts.flatMap (fun (exD, b0M, b1M) =>
                    let totD := d0 + exD
                    if Nat.beq kOut 0 then
                      if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
                    else if Nat.ble 2 totD then []
                    else
                      let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                      if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                      else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
                if compChoices.isEmpty then []
                else
                  acc.flatMap (fun (b0A, b1A, mA, wA) =>
                    compChoices.map (fun (b0C, b1C, mC, wC) =>
                      (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))
      have h_ref_empty : ∀ rs : List ℕ, rs.foldl refStep [] = [] := by
        intro rs; induction rs with | nil => rfl | cons r rs ih => exact ih
      have h_step_match : ∀ (r : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
          match mkHorizComp r with
          | none => refStep acc r = []
          | some c => evalStep acc c = refStep acc r := by
        intro r acc
        dsimp only [mkHorizComp, evalStep, refStep]
        have h_ble_blt : ∀ a b : ℕ, Nat.blt b a = !Nat.ble a b := by
          intro a b
          cases h1 : Nat.ble a b <;> cases h2 : Nat.blt b a
          · rw [h_ble_false] at h1; have hnot : ¬ (b < a) := fun h => by rw [(h_blt_true b a).mpr h] at h2; cases h2
            omega
          · rfl
          · rfl
          · rw [h_ble_true] at h1; rw [h_blt_true] at h2; omega
        rw [h_ble_blt]
        cases Nat.ble (_ + _) (2 + _)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ite_self]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          cases Nat.beq (_ &&& 1) 0
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ite_self]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
            cases acc.isEmpty
            · dsimp only
              have h_bd : (((List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)).filter (khTestBitFast mF)).length =
                  khSumNatList ((List.range nF).filterMap (fun i =>
                    if Nat.beq (vRoot.getD i 0) r && khTestBit mF i then some 1 else none)) := by
                have htf : khTestBitFast mF = khTestBit mF := rfl
                rw [htf]
                exact h_dots_eq (List.range nF) _ _
              rw [h_bd]
              have h_choices_eq : ∀ (d0 wt kOut allOut1 : ℕ) (outIdxs : List ℕ) (extraOpts : List (ℕ × ℕ × ℕ)),
                  extraOpts.flatMap (fun eo =>
                    match eo with
                    | (exD, b0M, b1M) =>
                        let totD := Nat.add d0 exD
                        match Nat.beq kOut 0 with
                        | true => match Nat.beq totD 1 with | true => [(b0M, b1M, 0, wt)] | false => []
                        | false =>
                            match Nat.ble 2 totD with
                            | true => []
                            | false =>
                                match Nat.beq totD 1 with
                                | true => [(b0M, b1M, allOut1, wt)]
                                | false => outIdxs.map (fun idx => (b0M, b1M, Nat.sub allOut1 (Nat.shiftLeft 1 idx), wt))) =
                  extraOpts.flatMap (fun (exD, b0M, b1M) =>
                    let totD := d0 + exD
                    if Nat.beq kOut 0 then
                      if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
                    else if Nat.ble 2 totD then []
                    else if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                    else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt))) := by
                intro d0 wt kOut allOut1 outIdxs extraOpts
                congr 1; funext ⟨exD, b0M, b1M⟩
                dsimp only
                cases Nat.beq kOut 0
                · cases Nat.ble 2 (d0 + exD)
                  · cases Nat.beq (d0 + exD) 1 <;> rfl
                  · rfl
                · cases Nat.beq (d0 + exD) 1 <;> rfl
              rw [h_choices_eq]
              cases List.isEmpty _
              · simp only [Bool.false_eq_true, ↓reduceIte, h_nat_add, h_nat_mul]
              · rfl
            · rfl
      have hRfQuad : ∀ xs : List (ℕ × ℕ × ℕ × ℕ),
          khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))) xs = some xs :=
        hReifyList _ (hReifyPair _ _ hReifyNat (hReifyPair _ _ hReifyNat hRfPairNat))
      have h_eval_loop : ∀ (rs : List ℕ) (compAcc : List KhHorizCompDesc),
          match horizBuildCanon rs compAcc with
          | none => rs.foldl refStep (compAcc.reverse.foldl evalStep [(0, 0, 0, 1)]) = []
          | some comps =>
              comps.foldl evalStep [(0, 0, 0, 1)] =
                rs.foldl refStep (compAcc.reverse.foldl evalStep [(0, 0, 0, 1)]) := by
        intro rs
        induction rs with
        | nil =>
            intro compAcc
            dsimp [horizBuildCanon]
        | cons r rs ih =>
            intro compAcc
            dsimp [horizBuildCanon]
            have hsm := h_step_match r (compAcc.reverse.foldl evalStep [(0, 0, 0, 1)])
            cases hmc : mkHorizComp r with
            | none =>
                rw [hmc] at hsm
                simp only [hsm, h_ref_empty]
            | some c =>
                rw [hmc] at hsm
                have ih_c := ih (c :: compAcc)
                simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hsm] at ih_c
                exact ih_c
      have h_fin := h_eval_loop roots []
      unfold khEvalHorizTopo
      cases hb : horizBuildCanon roots [] with
      | none =>
          rw [hb] at h_fin
          exact h_fin.symm
      | some comps =>
          rw [hb] at h_fin
          dsimp only
          rw [hFoldlOpt _ (hInjOfId _ hRfQuad)]
          exact h_fin
    · 
      unfold khBuildHorizTopo khHorizDeloopAllBits
      rw [hguard]
      rfl

  have hComposeSpec : ∀ M0 m01 M1 m12 M2,
      khEvalComposeTopo (khBuildComposeTopo M0 M1 M2) m01 m12 =
        khComposeBasis M0 m01 M1 m12 M2 := by
    have h_m0_ne : ∀ M0 M1 : KhMatching, M0 ≠ [] → 1 ≤ (khCyclesOfMatchings M0 M1).length := by
      have h_ins_ne : ∀ (x : ℕ) (ys : List ℕ), insertSortedNat x ys ≠ [] := by
        intro x ys
        cases ys with
        | nil => simp [insertSortedNat]
        | cons y ys => unfold insertSortedNat; split_ifs <;> simp
      intro M0 M1 hne
      unfold khCyclesOfMatchings
      dsimp only
      have hpts_ne : sortNatList (M0.flatMap (fun p => [p.1, p.2])) ≠ [] := by
        cases M0 with
        | nil => exact absurd rfl hne
        | cons p0 rest =>
            simp only [List.flatMap_cons, List.cons_append, sortNatList]
            exact h_ins_ne p0.1 _
      cases hpts : sortNatList (M0.flatMap (fun p => [p.1, p.2])) with
      | nil => exact absurd hpts hpts_ne
      | cons a rest =>
          let fuel := (a :: rest).length + 1
          let stepCyc : (List ℕ × List (List ℕ)) → ℕ → (List ℕ × List (List ℕ)) :=
            fun (vis, acc) p =>
              if khNatMem p vis then (vis, acc)
              else
                let c := sortNatList (khTraceCycleAux M0 M1 fuel p [])
                (vis ++ c, acc ++ [c])
          have h_mono : ∀ (rs : List ℕ) (vis : List ℕ) (acc : List (List ℕ)),
              acc.length ≤ (rs.foldl stepCyc (vis, acc)).2.length := by
            intro rs
            induction rs with
            | nil => intro vis acc; exact le_refl _
            | cons p rs ih =>
                intro vis acc
                simp only [List.foldl_cons, stepCyc]
                split_ifs
                · exact ih vis acc
                · refine le_trans ?_ (ih _ _)
                  simp [List.length_append]
          change 1 ≤ ((a :: rest).foldl stepCyc ([], [])).2.length
          simp only [List.foldl_cons, stepCyc, khNatMem, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          have := h_mono rest (sortNatList (khTraceCycleAux M0 M1 fuel a []))
            [sortNatList (khTraceCycleAux M0 M1 fuel a [])]
          simpa using this

    intro M0 m01 M1 m12 M2
    let c01 := khCyclesOfMatchings M0 M1
    let c12 := khCyclesOfMatchings M1 M2
    let c02 := khCyclesOfMatchings M0 M2
    let n01 := c01.length
    let n12 := c12.length
    let nVerts := n01 + n12
    let parentRef := M1.foldl (fun par (u, _) =>
      khUfUnion par (khCycleIdxOfPt c01 u) (n01 + khCycleIdxOfPt c12 u)) (List.range nVerts)
    let vRoot : List ℕ := (List.range nVerts).map (fun v => khUfFindAux parentRef nVerts v)
    let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
    let edges := M1.map (fun (u, _) => khCycleIdxOfPt c01 u)
    let outRoots := c02.map (fun cyc => khCycleIdxOfPt c01 (cyc.headD 0))
    let mkCompDesc (r : ℕ) : Option KhCompSurfDesc :=
      let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      let outIdxs := (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
      let kOut := outIdxs.length
      if Nat.ble (kOut + vCnt) (2 + eCnt) then
        let twoG := (2 + eCnt) - (kOut + vCnt)
        if Nat.beq (twoG &&& 1) 0 then
          let g := twoG >>> 1
          let wt := 1 <<< g
          let i01s := (List.range n01).filter (fun i => Nat.beq (vRoot.getD i 0) r)
          let j12s := (List.range n12).filter (fun j => Nat.beq (vRoot.getD (n01 + j) 0) r)
          let allOnes := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
          some (i01s, j12s, g, wt, kOut, allOnes, outIdxs)
        else none
      else none
    let compBuildCanon : List ℕ → List KhCompSurfDesc → Option (List KhCompSurfDesc) :=
      fun rs => List.rec (fun acc => some acc.reverse)
        (fun r _ ih acc =>
          match mkCompDesc r with
          | none => none
          | some c => ih (c :: acc)) rs

    have h_vRoot_getD : ∀ (v d : ℕ), v < nVerts → vRoot.getD v d = khUfFindAux parentRef nVerts v := by
      intro v d hv
      dsimp [vRoot]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
      rfl

    have h_build_eq : khBuildComposeTopo M0 M1 M2 = compBuildCanon roots [] := by
      unfold khBuildComposeTopo
      dsimp only
      have hc01 : khCyclesOfMatchingsFast M0 M1 = c01 := hCyclesFast M0 M1
      have hc12 : khCyclesOfMatchingsFast M1 M2 = c12 := hCyclesFast M1 M2
      have hc02 : khCyclesOfMatchingsFast M0 M2 = c02 := hCyclesFast M0 M2
      have hn01_f : c01.length = n01 := rfl
      have hn12_f : c12.length = n12 := rfl
      have h_byteAt_fold : ∀ w v : ℕ, Nat.land (Nat.shiftRight w (Nat.shiftLeft v 3)) 255 = byteAt w v :=
        fun _ _ => rfl
      cases hfast : (Nat.ble (Nat.add (khCyclesOfMatchingsFast M0 M1).length (khCyclesOfMatchingsFast M1 M2).length) 30 &&
          (M1.isEmpty || (Nat.ble 1 (khCyclesOfMatchingsFast M0 M1).length && Nat.ble 1 (khCyclesOfMatchingsFast M1 M2).length)) &&
          M1.all (fun p => Nat.ble p.1 511 && Nat.ble p.2 511))
      · 
        dsimp only
        have hRfPar : ∀ xs : List ℕ, khReifyList khReifyNat xs = some xs := hReifyList _ hReifyNat
        have h_par_slow :
            khFoldlOpt (khReifyList khReifyNat)
              (fun par e => khUfUnionFast par (khCycleIdxOfPt c01 e.1) (n01 + khCycleIdxOfPt c12 e.1))
              (List.range nVerts) M1 = parentRef := by
          rw [hFoldlOpt _ (hInjOfId _ hRfPar)]
          dsimp [parentRef]
          congr 1; funext par ⟨u, v⟩
          exact hUfUnionFast _ _ _
        simp only [hc01, hc12, hc02, hn01_f, hn12_f, hCycleIdxFast, h_nat_add,
          show n01 + n12 = nVerts from rfl, h_par_slow, hUfFindFast]
        change khBuildComposeTopo.buildSlow n01 n12 nVerts vRoot edges outRoots roots [] =
          compBuildCanon roots []
        suffices ∀ rs acc,
            khBuildComposeTopo.buildSlow n01 n12 nVerts vRoot edges outRoots rs acc =
              compBuildCanon rs acc from this roots []
        intro rs acc
        induction rs generalizing acc with
        | nil => simp only [khBuildComposeTopo.buildSlow]; rfl
        | cons r rs ih =>
            simp only [khBuildComposeTopo.buildSlow, h_nat_add, h_nat_sub, h_nat_shl,
              h_nat_shr, h_nat_land, hSumNatFast]
            dsimp only [compBuildCanon, mkCompDesc]
            cases Nat.ble ((List.length _) + (List.length _)) (2 + (List.length _))
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
              cases Nat.beq (_ &&& 1) 0
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                exact ih _
      · 
        dsimp only
        rw [hc01, hc12] at hfast
        have hfast12 := (Bool.and_eq_true _ _).mp hfast
        have hfast1 := (Bool.and_eq_true _ _).mp hfast12.1
        have hn30 : nVerts ≤ 30 := (h_ble_true nVerts 30).mp hfast1.1
        let pairs := M1.map (fun e => (khCycleIdxOfPt c01 e.1, n01 + khCycleIdxOfPt c12 e.1))
        have hpairs_lt : ∀ pr ∈ pairs, pr.1 < nVerts ∧ pr.2 < nVerts := by
          intro pr hpr
          cases hM1 : M1 with
          | nil => simp [pairs, hM1] at hpr
          | cons _ _ =>
              have hor := hfast1.2
              rw [hM1] at hor
              simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, h_ble_true] at hor
              simp only [pairs, List.mem_map] at hpr
              obtain ⟨e, _, rfl⟩ := hpr
              have h1 := hCycIdxLt c01 e.1 hor.1
              have h2 := hCycIdxLt c12 e.1 hor.2
              dsimp [nVerts, n01, n12]; omega
        have h_par_ref_eq : parentRef = pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts) := by
          dsimp [parentRef, pairs]
          rw [List.foldl_map]
        let parentW := khFoldlOpt khPingBigNat (fun par e =>
          khUfUnionByte par nVerts (khCycleIdxOfPt c01 e.1) (n01 + khCycleIdxOfPt c12 e.1)) khInitParByte32 M1
        have h_par_fast_fold :
            khFoldlOpt khPingBigNat (fun par e =>
              khUfUnionByte par nVerts (khCycleIdxOfPt c01 e.1) (n01 + khCycleIdxOfPt c12 e.1)) khInitParByte32 M1 = parentW := rfl
        have h_par_fast_eq : parentW = pairs.foldl (fun w e => khUfUnionByte w nVerts e.1 e.2) khInitParByte32 := by
          dsimp [parentW, pairs]
          rw [hFoldlOpt khPingBigNat (hInjOfId _ hPingNat), List.foldl_map]
        let vRootW := khBuildVRootByte nVerts 0 parentW 0
        have h_vRootW_fold : khBuildVRootByte nVerts 0 parentW 0 = vRootW := rfl
        have h_getRoot : ∀ v < nVerts, byteAt vRootW v = khUfFindAux parentRef nVerts v := by
          intro v hv
          dsimp [vRootW]
          rw [h_par_fast_eq, h_par_ref_eq]
          exact hByteUfSim nVerts pairs (by omega) hpairs_lt v hv
        have h_roots_eq :
            (List.range nVerts).filter (fun r => Nat.beq (byteAt vRootW r) r) = roots := by
          apply List.filter_congr
          intro r hr
          have hr_lt := List.mem_range.mp hr
          rw [h_getRoot r hr_lt, h_vRoot_getD r r hr_lt]
        simp only [hc01, hc12, hc02, hn01_f, hn12_f, hCycleIdxMasks, h_byteAt_fold,
          h_nat_add, show n01 + n12 = nVerts from rfl, h_par_fast_fold, h_vRootW_fold]
        apply hApply2
        · exact h_roots_eq
        · intro rs acc
          induction rs generalizing acc with
          | nil => simp only [khBuildComposeTopo.build]; rfl
          | cons r rs ih =>
              simp only [khBuildComposeTopo.build, h_nat_add, h_nat_sub, h_nat_shl,
                h_nat_shr, h_nat_land, hSumNatFast, hSpineNat, Option.getD_some]
              dsimp only [compBuildCanon, mkCompDesc]
              have hvCnt_eq :
                  ((List.range nVerts).filter (fun v => Nat.beq (byteAt vRootW v) r)).length =
                    ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length := by
                congr 1; apply List.filter_congr; intro v hv
                have hv_lt := List.mem_range.mp hv
                rw [h_getRoot v hv_lt, h_vRoot_getD v 0 hv_lt]
              have heCnt_eq :
                  ((M1.map (fun e => byteAt vRootW (khCycleIdxOfPt c01 e.1))).filter (Nat.beq r)).length =
                    (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length := by
                cases hM1 : M1 with
                | nil => simp [edges, hM1]
                | cons hd tl =>
                    have hor := hfast1.2
                    rw [hM1] at hor
                    simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, h_ble_true] at hor
                    have hmap : (hd :: tl).map (fun e => byteAt vRootW (khCycleIdxOfPt c01 e.1)) =
                        (edges.map (byteAt vRootW)) := by
                      dsimp [edges]; rw [hM1, List.map_map]; rfl
                    rw [hmap, List.filter_map, List.length_map]
                    congr 1; apply List.filter_congr; intro u hu
                    simp only [edges, hM1, List.mem_map] at hu
                    obtain ⟨e, _, rfl⟩ := hu
                    have hu_lt : khCycleIdxOfPt c01 e.1 < nVerts := by
                      have := hCycIdxLt c01 e.1 hor.1; dsimp [nVerts, n01, n12]; omega
                    rw [Function.comp_apply, h_beq_comm, h_getRoot _ hu_lt, h_vRoot_getD _ 0 hu_lt]
              have hout_eq :
                  (List.range (c02.map (fun cyc => byteAt vRootW (khCycleIdxOfPt c01 (cyc.headD 0)))).length).filter
                    (fun idx => Nat.beq ((c02.map (fun cyc => byteAt vRootW (khCycleIdxOfPt c01 (cyc.headD 0)))).getD idx 256) r) =
                  (List.range outRoots.length).filter (fun idx => Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r) := by
                by_cases hM0 : M0 = []
                · have hc02_nil : c02 = [] := by dsimp [c02]; rw [hM0]; rfl
                  simp [outRoots, hc02_nil]
                · have hn01_pos : 1 ≤ c01.length := h_m0_ne M0 M1 hM0
                  have hmap_out : c02.map (fun cyc => byteAt vRootW (khCycleIdxOfPt c01 (cyc.headD 0))) =
                      outRoots.map (byteAt vRootW) := by
                    dsimp [outRoots]; rw [List.map_map]; rfl
                  rw [hmap_out, List.length_map]
                  apply List.filter_congr
                  intro idx hidx
                  have hidx_lt := List.mem_range.mp hidx
                  have hu_eq : outRoots[idx]? = some outRoots[idx] :=
                    List.getElem?_eq_some_iff.mpr ⟨hidx_lt, rfl⟩
                  have hu_mem : outRoots[idx] ∈ outRoots := List.mem_of_getElem? hu_eq
                  simp only [outRoots, List.mem_map] at hu_mem
                  obtain ⟨cyc, _, hcyc_eq⟩ := hu_mem
                  have hu_lt : outRoots[idx] < nVerts := by
                    rw [← hcyc_eq]
                    have := hCycIdxLt c01 (cyc.headD 0) hn01_pos; dsimp [nVerts, n01, n12]; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hu_eq]
                  dsimp only [Option.map, Option.getD]
                  have hgd : outRoots.getD idx 0 = outRoots[idx] := by
                    rw [List.getD_eq_getElem?_getD, hu_eq]; rfl
                  rw [hgd, h_getRoot _ hu_lt, h_vRoot_getD _ 0 hu_lt]
              have hi01_eq :
                  (List.range n01).filter (fun i => Nat.beq (byteAt vRootW i) r) =
                    (List.range n01).filter (fun i => Nat.beq (vRoot.getD i 0) r) := by
                apply List.filter_congr; intro i hi
                have hi_lt : i < nVerts := by have := List.mem_range.mp hi; dsimp [nVerts]; omega
                rw [h_getRoot i hi_lt, h_vRoot_getD i 0 hi_lt]
              have hj12_eq :
                  (List.range n12).filter (fun j => Nat.beq (byteAt vRootW (n01 + j)) r) =
                    (List.range n12).filter (fun j => Nat.beq (vRoot.getD (n01 + j) 0) r) := by
                apply List.filter_congr; intro j hj
                have hj_lt : n01 + j < nVerts := by have := List.mem_range.mp hj; dsimp [nVerts]; omega
                rw [h_getRoot _ hj_lt, h_vRoot_getD _ 0 hj_lt]
              rw [hvCnt_eq, heCnt_eq, hout_eq]
              cases Nat.ble ((List.length _) + (List.length _)) (2 + (List.length _))
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                cases Nat.beq (_ &&& 1) 0
                · simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]
                  rw [hi01_eq, hj12_eq]
                  exact ih _

    
    rw [h_build_eq]
    unfold khComposeBasis khEvalSurfaceComps
    dsimp only
    let dotsInit :=
      (List.range n01).map (fun i => if khTestBit m01 i then 1 else 0) ++
      (List.range n12).map (fun j => if khTestBit m12 j then 1 else 0)
    have h_sum_append : ∀ X Y : List ℕ, khSumNatList (X ++ Y) = khSumNatList X + khSumNatList Y := by
      intro X Y; induction X with
      | nil => simp [khSumNatList]
      | cons x xs ih => simp only [List.cons_append, khSumNatList, ih]; omega
    have h_sum_ite01 : ∀ (L : List ℕ) (P : ℕ → Bool),
        khSumNatList (L.map (fun x => if P x then 1 else 0)) = (L.filter P).length := by
      intro L P; induction L with
      | nil => rfl
      | cons x xs ih =>
          cases hP : P x <;> simp [List.map_cons, hP, khSumNatList, ih, Nat.add_comm]
    have h_dSum_eq : ∀ r : ℕ,
        (((List.range n01).filter (fun i => Nat.beq (vRoot.getD i 0) r)).filter (khTestBitFast m01)).length +
        (((List.range n12).filter (fun j => Nat.beq (vRoot.getD (n01 + j) 0) r)).filter (khTestBitFast m12)).length =
        khSumNatList (((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).map
          (fun v => dotsInit.getD v 0)) := by
      intro r
      have hrng : List.range nVerts = List.range n01 ++ (List.range n12).map (fun j => n01 + j) :=
        List.range_add
      rw [hrng, List.filter_append, List.filter_map, List.map_append, List.map_map, h_sum_append]
      let i01s := (List.range n01).filter (fun i => Nat.beq (vRoot.getD i 0) r)
      let j12s := (List.range n12).filter (fun j => Nat.beq (vRoot.getD (n01 + j) 0) r)
      have hA : i01s.map (fun v => dotsInit.getD v 0) =
          i01s.map (fun i => if khTestBit m01 i then 1 else 0) := by
        apply List.map_congr_left
        intro i hi
        have hi_lt : i < n01 := List.mem_range.mp (List.mem_filter.mp hi).1
        dsimp [dotsInit]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi_lt]),
            List.getElem?_map, List.getElem?_range hi_lt]
        rfl
      have hB : j12s.map ((fun v => dotsInit.getD v 0) ∘ (fun j => n01 + j)) =
          j12s.map (fun j => if khTestBit m12 j then 1 else 0) := by
        apply List.map_congr_left
        intro j hj
        have hj_lt : j < n12 := List.mem_range.mp (List.mem_filter.mp hj).1
        dsimp [dotsInit]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
            List.length_map, List.length_range, show n01 + j - n01 = j by omega,
            List.getElem?_map, List.getElem?_range hj_lt]
        rfl
      change (i01s.filter (khTestBit m01)).length + (j12s.filter (khTestBit m12)).length =
        khSumNatList (i01s.map (fun v => dotsInit.getD v 0)) +
        khSumNatList (j12s.map ((fun v => dotsInit.getD v 0) ∘ (fun j => n01 + j)))
      rw [hA, hB, h_sum_ite01, h_sum_ite01]
    let evalCStep : List (ℕ × ℕ) → KhCompSurfDesc → List (ℕ × ℕ) :=
      fun res comp =>
        match res.isEmpty with
        | true => []
        | false =>
            match comp with
            | (i01s, j12s, g, wt, kOut, allOnes, outIdxs) =>
                let dSum := Nat.add (i01s.filter (khTestBitFast m01)).length (j12s.filter (khTestBitFast m12)).length
                let totD := Nat.add dSum g
                match Nat.beq kOut 0 with
                | true =>
                    match Nat.beq totD 1 with
                    | false => []
                    | true => res.map (fun p => match p with | (m, c) => (m, Nat.mul c wt))
                | false =>
                    match Nat.ble 2 totD with
                    | true => []
                    | false =>
                        match Nat.beq totD 1 with
                        | true => res.map (fun p => match p with | (m, c) => (Nat.add m allOnes, Nat.mul c wt))
                        | false =>
                            outIdxs.flatMap (fun idx =>
                              let subMask := Nat.sub allOnes (Nat.shiftLeft 1 idx)
                              res.map (fun p => match p with | (m, c) => (Nat.add m subMask, Nat.mul c wt)))
    let refCStep : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) :=
      fun res r =>
        if res.isEmpty then []
        else
          let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
          let vCnt : ℕ := vVerts.length
          let dSum : ℕ := khSumNatList (vVerts.map (fun v => dotsInit.getD v 0))
          let eCnt : ℕ := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
          let outIdxs := (List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
          let kOut : ℕ := outIdxs.length
          if Nat.blt (2 + eCnt) (kOut + vCnt) then []
          else
            let twoG : ℕ := (2 + eCnt) - (kOut + vCnt)
            if !Nat.beq (twoG &&& 1) 0 then []
            else
              let g : ℕ := twoG >>> 1
              let totD : ℕ := dSum + g
              let wt : ℕ := 1 <<< g
              if Nat.beq kOut 0 then
                if !Nat.beq totD 1 then []
                else res.map (fun (m, c) => (m, c * wt))
              else if Nat.ble 2 totD then []
              else
                let allOnes : ℕ := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                if Nat.beq totD 1 then
                  res.map (fun (m, c) => (m + allOnes, c * wt))
                else
                  outIdxs.flatMap (fun idx =>
                    let subMask := allOnes - (1 <<< idx)
                    res.map (fun (m, c) => (m + subMask, c * wt)))
    have h_ref_empty : ∀ rs : List ℕ, rs.foldl refCStep [] = [] := by
      intro rs; induction rs with | nil => rfl | cons r rs ih => exact ih
    have h_step_match : ∀ (r : ℕ) (res : List (ℕ × ℕ)),
        match mkCompDesc r with
        | none => refCStep res r = []
        | some c => evalCStep res c = refCStep res r := by
      intro r res
      dsimp only [mkCompDesc, evalCStep, refCStep]
      have h_ble_blt : ∀ a b : ℕ, Nat.blt b a = !Nat.ble a b := by
        intro a b
        cases h1 : Nat.ble a b <;> cases h2 : Nat.blt b a
        · rw [h_ble_false] at h1; have hnot : ¬ (b < a) := fun h => by rw [(h_blt_true b a).mpr h] at h2; cases h2
          omega
        · rfl
        · rfl
        · rw [h_ble_true] at h1; rw [h_blt_true] at h2; omega
      rw [h_ble_blt]
      cases Nat.ble (_ + _) (2 + _)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ite_self]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (_ &&& 1) 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ite_self]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          cases res.isEmpty
          · simp only [Bool.false_eq_true, ↓reduceIte, h_nat_add, h_nat_sub, h_nat_mul, h_nat_shl, h_dSum_eq r]
            cases Nat.beq (List.length _) 0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases Nat.ble 2 _
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases Nat.beq _ 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
            · simp only [↓reduceIte]
              cases Nat.beq _ 1 <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte]
          · rfl
    have h_eval_loop : ∀ (rs : List ℕ) (compAcc : List KhCompSurfDesc),
        match compBuildCanon rs compAcc with
        | none => rs.foldl refCStep (compAcc.reverse.foldl evalCStep [(0, 1)]) = []
        | some comps =>
            comps.foldl evalCStep [(0, 1)] =
              rs.foldl refCStep (compAcc.reverse.foldl evalCStep [(0, 1)]) := by
      intro rs
      induction rs with
      | nil =>
          intro compAcc
          dsimp [compBuildCanon]
      | cons r rs ih =>
          intro compAcc
          dsimp [compBuildCanon]
          have hsm := h_step_match r (compAcc.reverse.foldl evalCStep [(0, 1)])
          cases hmc : mkCompDesc r with
          | none =>
              rw [hmc] at hsm
              simp only [hsm, h_ref_empty]
          | some c =>
              rw [hmc] at hsm
              have ih_c := ih (c :: compAcc)
              simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, hsm] at ih_c
              exact ih_c
    have h_fin := h_eval_loop roots []
    unfold khEvalComposeTopo
    cases hb : compBuildCanon roots [] with
    | none =>
        rw [hb] at h_fin
        exact h_fin.symm
    | some comps =>
        rw [hb] at h_fin
        dsimp only
        rw [hFoldlOpt _ (hInjOfId _ hRfPairList)]
        exact h_fin

  exact ⟨fun xs => ⟨(hSortNatAll xs).1, (hSortNatAll xs).2, hDedupFast xs⟩,
    hSortPairsFast, hPopcountFast, hMatchingEq, hInsertIntSorted, hStrictIncInt,
    hSetDegFast, hSmoothFast, hCyclesFast, hHorizSpec, hComposeSpec⟩


theorem khfa_ref_attach_spec : TrieAndFracSpec → KhFastDataSpec → KhFastPrimSpec →
    ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      WellFormedTangle5 T →
      khfaRefAttachSpec T c win (khAttachUnreducedStep T c win) :=
by
  intro hTF hData hPrim T c win hWf
  rcases hTF with ⟨hCanEmpty, hCanSet, hCanEmpty2, hCanSet2, hGetSet, hGetSet2, hGetSet4,
    _hGetSet5, hIsEmptyGet, hCanIsEmpty, hToList, hEncInj, hIntLe, hIntEq,
    _hIntNonneg, _hIntEven, _hPop0, _hPopRange,
    hWfZero, hWfOne, hWfNegOne, hWfWt, _hWfNorm, hIsZeroQ,
    hRatZero, hRatOne, hRatNegOne, hRatWt, hFracAdd, hFracMul,
    _hFracNeg, _hFracInv, hEvalTrie, _hAddLc, _hAddNat⟩
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hTrieExt, _, hNormRed, _⟩
  rcases hPrim with ⟨_, _, _, hMatchEq, _⟩
  rcases hWf with ⟨hPwT, _hNonEmpT, hDiffWfT⟩
  let B := T.frontier
  let h0 : ℤ := khfaH0 c
  let q0 : ℤ := khfaQ0 c
  let h1 : ℤ := khfaH1 c
  let q1 : ℤ := khfaQ1 c
  have hH1Eq : h1 = h0 + 1 := by
    change khfaH1 c = khfaH0 c + 1
    unfold khfaH1 khfaH0
    cases c.2.2.2.2 <;> decide
  let allMatchings := khmsAllMatchings T
  let khfrStepObjDegWin :
      (List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
       KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
       KhNatTrie (KhNatTrie ℕ)) →
      KhTangleDeg →
      (List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
       KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
       KhNatTrie (KhNatTrie ℕ)) :=
    fun (nMap, iTr, mTr) d =>
      let h := d.h
      let hEnc := khEncodeInt h
      (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := khmsMIdxOf allMatchings M
        let mT' := khTrieSet2 mT hEnc idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
          let nh := h + dh
          if !(khfaInWin win nh) then (nM2, iT2, mT2)
          else
            let sm := khmsGetSm T c mid res
            let lCnt := sm.loops.length
            let resKey := if res then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
              (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
        (nMap, iTr, mTr)
  let objSt := T.degs.foldl khfrStepObjDegWin ([], .empty, .empty)
  let newObjsRevMap := objSt.1
  let idxTrie := objSt.2.1
  let objMidTrie := objSt.2.2
  let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
    (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
  let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
    khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
  let diffAcc1 := (T.degs.foldl (khmsStepDiff1Deg T c h0 h1 getObjMid findNewIdx) ([], .empty)).1
  let diffAcc2 := (T.degs.foldl (khmsStepDiff2Deg T c h0 getObjMid findNewIdx) (diffAcc1, .empty)).1
  let collectHs := khmsCollectHs newObjsRevMap diffAcc2
  let sortedDegs := collectHs.foldl (fun degs nh =>
    khSetDeg degs nh (khmsOListOf newObjsRevMap nh) (khmsDListOf diffAcc2 nh)) []
  let allArcs := sortNatList (T.frontier ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
  let bNew := (khDedupSortedNat allArcs).filter (fun a =>
    Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
  let U : KhTangleComplex := { frontier := bNew, degs := sortedDegs }
  have hU_eq : khAttachUnreducedStep T c win = U := by
    change khAttachUnreducedStep T c win = { frontier := bNew, degs := sortedDegs }
    dsimp only [U, bNew, allArcs, sortedDegs, collectHs, diffAcc2, diffAcc1,
      findNewIdx, getObjMid, objMidTrie, idxTrie, newObjsRevMap, objSt,
      khfrStepObjDegWin, allMatchings, h0, q0, h1, q1]
    unfold khAttachUnreducedStep khfaH0 khfaQ0 khfaH1 khfaQ1
    cases c.2.2.2.2 <;> rfl
  rw [hU_eq]
  have hFoldSing : ∀ {α β : Type} (f : α → β → α) (a : α) (b : β), [b].foldl f a = f a b :=
    fun _ _ _ => rfl
  
  have hIntEqFalse : ∀ a b : ℤ, a ≠ b → khIntEq a b = false := by
    intro a b hab
    cases h : khIntEq a b with
    | false => rfl
    | true => exact False.elim (hab ((hIntEq a b).mp h))
  have hIntEqRefl : ∀ a : ℤ, khIntEq a a = true := fun a => (hIntEq a a).mpr rfl
  have hFindDeg : ∀ (ds : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      ∀ d ∈ ds, ds.find? (fun x => khIntEq x.h d.h) = some d := by
    intro ds hPw
    induction hPw with
    | nil => intro d hd; cases hd
    | @cons x xs hRel hPwXs ih =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hMem
        · simp [List.find?, hIntEqRefl]
        · have hlt : x.h < d.h := hRel d hMem
          have hne : x.h ≠ d.h := ne_of_lt hlt
          simp [List.find?, hIntEqFalse x.h d.h hne, ih d hMem]
  have hGetObjsMem : ∀ d ∈ T.degs, khGetObjs T d.h = d.objs := by
    intro d hd
    unfold khGetObjs
    rw [hFindDeg T.degs hPwT d hd]
  have hGetDiffMem : ∀ d ∈ T.degs, khGetDiff T d.h = d.diff := by
    intro d hd
    unfold khGetDiff
    rw [hFindDeg T.degs hPwT d hd]
  have hFindDegNone : ∀ (ds : List KhTangleDeg) (z : ℤ),
      (∀ d ∈ ds, d.h ≠ z) → ds.find? (fun d => khIntEq d.h z) = none := by
    intro ds z hNo
    rw [List.find?_eq_none]
    intro d hd
    rw [hIntEqFalse d.h z (hNo d hd)]
    decide
  have hGetObjsNone : ∀ z : ℤ, (∀ d ∈ T.degs, d.h ≠ z) → khGetObjs T z = [] := by
    intro z hNo
    unfold khGetObjs
    rw [hFindDegNone T.degs z hNo]
  have hGetDiffNone : ∀ z : ℤ, (∀ d ∈ T.degs, d.h ≠ z) → khGetDiff T z = [] := by
    intro z hNo
    unfold khGetDiff
    rw [hFindDegNone T.degs z hNo]
  have hExistsDegOfIdx : ∀ (z : ℤ) (idx : ℕ),
      idx < (khGetObjs T z).length → ∃ d ∈ T.degs, d.h = z := by
    intro z idx hlt
    by_contra hNo
    push Not at hNo
    rw [hGetObjsNone z hNo] at hlt
    simp at hlt
  let blockPrefix (r : ℕ) (objs : List (KhMatching × ℤ)) (resB : Bool) : List (Bool × ℕ × ℕ) :=
    (List.range r).flatMap (fun idx =>
      let M := (objs.getD idx ([], 0)).1
      let lCnt := (khSmoothCrossing B M c resB).loops.length
      (List.range (1 <<< lCnt)).map (fun bits => (resB, idx, bits)))
  have hBlockPrefixFull : ∀ objs resB, blockPrefix objs.length objs resB = khauBlockDescs B c objs resB :=
    fun _ _ => rfl
  have hMemBlockPrefix : ∀ r objs resB r' i' b',
      (r', i', b') ∈ blockPrefix r objs resB ↔
        r' = resB ∧ i' < r ∧ b' < (1 <<< (khSmoothCrossing B (objs.getD i' ([], 0)).1 c resB).loops.length) := by
    intro r objs resB r' i' b'
    simp only [blockPrefix, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨idx, hIdx, bits, hBits, hEq1, hEq2, hEq3⟩
      subst hEq1; subst hEq2; subst hEq3
      exact ⟨rfl, hIdx, hBits⟩
    · rintro ⟨rfl, hIdx, hBits⟩
      exact ⟨i', hIdx, b', hBits, rfl, rfl, rfl⟩
  have hNodupBlockPrefix : ∀ r objs resB, (blockPrefix r objs resB).Nodup := by
    intro r objs resB
    induction r with
    | zero => simp [blockPrefix]
    | succ r ih =>
        have hSucc : blockPrefix (r + 1) objs resB =
            blockPrefix r objs resB ++
              (List.range (1 <<< (khSmoothCrossing B (objs.getD r ([], 0)).1 c resB).loops.length)).map
                (fun bits => (resB, r, bits)) := by
          simp [blockPrefix, List.range_succ, List.flatMap_append]
        rw [hSucc, List.nodup_append]
        refine ⟨ih, ?_, ?_⟩
        · apply List.Nodup.map _ List.nodup_range
          intro b1 b2 hEq
          injection hEq with _ hEq2
          injection hEq2
        · intro x hx y hy hEq
          subst hEq
          rcases x with ⟨rx, ix, bx⟩
          have hx' := (hMemBlockPrefix r objs resB rx ix bx).mp hx
          simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hy
          rcases hy with ⟨bits, _, _, hIx, _⟩
          omega
  have hNodupDegDescs : ∀ nh : ℤ, (khfaDegDescs T c win nh).Nodup := by
    intro nh
    unfold khfaDegDescs
    cases khfaInWin win nh with
    | false => simp
    | true =>
        simp only [ite_true, khauDegDescs]
        rw [← hBlockPrefixFull, ← hBlockPrefixFull, List.nodup_append]
        refine ⟨hNodupBlockPrefix _ _ _, hNodupBlockPrefix _ _ _, ?_⟩
        intro x hx y hy hEq
        subst hEq
        rcases x with ⟨rx, ix, bx⟩
        have hx' := (hMemBlockPrefix _ _ true rx ix bx).mp hx
        have hy' := (hMemBlockPrefix _ _ false rx ix bx).mp hy
        have : true = false := hx'.1.symm.trans hy'.1
        cases this
  
  let stepM (ms' : List KhMatching) (p : KhMatching × ℤ) : List KhMatching :=
    if ms'.any (khMatchingEq p.1) then ms' else ms' ++ [p.1]
  have hStepMFold : ∀ (objs : List (KhMatching × ℤ)) (ms0 : List KhMatching),
      (∀ X ∈ ms0, X ∈ objs.foldl stepM ms0) ∧
      (∀ p ∈ objs, p.1 ∈ objs.foldl stepM ms0) := by
    intro objs
    induction objs with
    | nil =>
        intro ms0
        exact ⟨fun X hX => hX, fun p hp => nomatch hp⟩
    | cons hd tl ih =>
        intro ms0
        rcases hd with ⟨M, q⟩
        simp only [List.foldl_cons]
        have ihNext := ih (stepM ms0 (M, q))
        have hSub : ∀ X ∈ ms0, X ∈ stepM ms0 (M, q) := by
          intro X hX
          dsimp only [stepM]
          cases ms0.any (khMatchingEq M) with
          | true => exact hX
          | false => exact List.mem_append_left _ hX
        have hHead : M ∈ stepM ms0 (M, q) := by
          dsimp only [stepM]
          cases hAny : ms0.any (khMatchingEq M) with
          | true =>
              rw [List.any_eq_true] at hAny
              rcases hAny with ⟨Y, hY, hEqM⟩
              rw [(hMatchEq M Y).mp hEqM]
              exact hY
          | false =>
              exact List.mem_append_right _ (List.mem_singleton_self M)
        refine ⟨fun X hX => ihNext.1 X (hSub X hX), ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hTl
        · exact ihNext.1 M hHead
        · exact ihNext.2 p hTl
  have hDegMFold : ∀ (ds : List KhTangleDeg) (ms0 : List KhMatching),
      (∀ X ∈ ms0, X ∈ ds.foldl (fun ms d => d.objs.foldl stepM ms) ms0) ∧
      (∀ d ∈ ds, ∀ p ∈ d.objs, p.1 ∈ ds.foldl (fun ms d => d.objs.foldl stepM ms) ms0) := by
    intro ds
    induction ds with
    | nil =>
        intro ms0
        exact ⟨fun X hX => hX, fun d hd => nomatch hd⟩
    | cons d tl ih =>
        intro ms0
        simp only [List.foldl_cons]
        have h1M := hStepMFold d.objs ms0
        have h2M := ih (d.objs.foldl stepM ms0)
        refine ⟨fun X hX => h2M.1 X (h1M.1 X hX), ?_⟩
        intro d' hd' p hp
        rcases List.mem_cons.mp hd' with rfl | hTl
        · exact h2M.1 p.1 (h1M.2 p hp)
        · exact h2M.2 d' hTl p hp
  have hMemAllMatchings : ∀ d ∈ T.degs, ∀ p ∈ d.objs, p.1 ∈ allMatchings := by
    intro d hd p hp
    exact (hDegMFold T.degs []).2 d hd p hp
  have hMIdxSpec : ∀ M ∈ allMatchings,
      khmsMIdxOf allMatchings M < allMatchings.length ∧
      allMatchings.getD (khmsMIdxOf allMatchings M) [] = M := by
    intro M hM
    rcases List.mem_iff_getElem.mp hM with ⟨j, hj, hjEq⟩
    have hGetDj : allMatchings.getD j [] = M := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq]
    unfold khmsMIdxOf
    cases hOpt : (List.range allMatchings.length).find?
        (fun i => khMatchingEq (allMatchings.getD i []) M) with
    | none =>
        have hNone := (List.find?_eq_none.mp hOpt) j (List.mem_range.mpr hj)
        rw [hGetDj, (hMatchEq M M).mpr rfl] at hNone
        exact False.elim (hNone rfl)
    | some mid =>
        have hMemMid : mid ∈ List.range allMatchings.length := List.mem_of_find?_eq_some hOpt
        have hEqMid : khMatchingEq (allMatchings.getD mid []) M = true :=
          @List.find?_some _ (fun i => khMatchingEq (allMatchings.getD i []) M) _ _ hOpt
        exact ⟨List.mem_range.mp hMemMid, (hMatchEq _ M).mp hEqMid⟩
  have hSmTableFold : ∀ (r : ℕ) (k : ℕ),
      khTrieGet ((List.range r).foldl (fun tr i =>
        let M := allMatchings.getD i []
        let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing B M c false))
        khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing B M c true))) .empty) k =
        if k < 2 * r then some (khSmoothCrossing B (allMatchings.getD (k / 2) []) c (Nat.beq (k % 2) 1))
        else none := by
    intro r
    induction r with
    | zero =>
        intro k
        simp [khTrieGet]
    | succ r ih =>
        intro k
        rw [List.range_succ, List.foldl_append, hFoldSing]
        rw [hGetSet, hGetSet, ih]
        have hSh : r <<< 1 = 2 * r := by simp [Nat.shiftLeft_eq]; omega
        rw [hSh]
        by_cases hk1 : k = 2 * r + 1
        · subst hk1
          have hlt : 2 * r + 1 < 2 * (r + 1) := by omega
          have hdiv : (2 * r + 1) / 2 = r := by omega
          have hmod : Nat.beq ((2 * r + 1) % 2) 1 = true := by
            have hrem : (2 * r + 1) % 2 = 1 := by omega
            rw [hrem]; rfl
          rw [if_pos rfl, if_pos hlt, hdiv, hmod]
        · by_cases hk0 : k = 2 * r
          · subst hk0
            have hlt : 2 * r < 2 * (r + 1) := by omega
            have hdiv : (2 * r) / 2 = r := by omega
            have hmod : Nat.beq ((2 * r) % 2) 1 = false := by
              have hrem : (2 * r) % 2 = 0 := by omega
              rw [hrem]; rfl
            rw [if_neg hk1, if_pos rfl, if_pos hlt, hdiv, hmod]
          · rw [if_neg hk1, if_neg hk0]
            by_cases hlt : k < 2 * r
            · have hlt' : k < 2 * (r + 1) := by omega
              rw [if_pos hlt, if_pos hlt']
            · have hlt' : ¬(k < 2 * (r + 1)) := by omega
              rw [if_neg hlt, if_neg hlt']
  have hGetSmEq : ∀ (mid : ℕ) (res : Bool),
      mid < allMatchings.length →
      khmsGetSm T c mid res = khSmoothCrossing B (allMatchings.getD mid []) c res := by
    intro mid res hMid
    unfold khmsGetSm khmsSmTable
    rw [hSmTableFold allMatchings.length]
    have hSh : mid <<< 1 = 2 * mid := by simp [Nat.shiftLeft_eq]; omega
    rw [hSh]
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        have hlt : 2 * mid < 2 * allMatchings.length := by omega
        have hdiv : (2 * mid) / 2 = mid := by omega
        have hmod : Nat.beq ((2 * mid) % 2) 1 = false := by
          have hrem : (2 * mid) % 2 = 0 := by omega
          rw [hrem]; rfl
        rw [if_pos hlt, Option.getD_some, hdiv, hmod]
    | true =>
        simp only [ite_true]
        have hlt : 2 * mid + 1 < 2 * allMatchings.length := by omega
        have hdiv : (2 * mid + 1) / 2 = mid := by omega
        have hmod : Nat.beq ((2 * mid + 1) % 2) 1 = true := by
          have hrem : (2 * mid + 1) % 2 = 1 := by omega
          rw [hrem]; rfl
        rw [if_pos hlt, Option.getD_some, hdiv, hmod]
  
  let assocObj (nM : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (z : ℤ) : ℕ × List (KhMatching × ℤ) :=
    ((nM.find? (fun p => khIntEq p.1 z)).map Prod.snd).getD (0, [])
  have hFindFilter : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x, p x = true → q x = true) → (xs.filter q).find? p = xs.find? p := by
    intro α xs p q hpq
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        by_cases hpx : p x = true
        · have hqx : q x = true := hpq x hpx
          simp [List.filter, List.find?, hqx, hpx]
        · cases hqx : q x with
          | false =>
              have hpxF : p x = false := Bool.eq_false_iff.mpr hpx
              simp [List.filter, hqx, List.find?, hpxF, ih]
          | true =>
              have hpxF : p x = false := Bool.eq_false_iff.mpr hpx
              simp [List.filter, hqx, List.find?, hpxF, ih]
  have hAssocObjUpd : ∀ (nM : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (nh : ℤ)
      (val : ℕ × List (KhMatching × ℤ)) (z : ℤ),
      assocObj ((nh, val) :: nM.filter (fun p => !khIntEq p.1 nh)) z =
        if z = nh then val else assocObj nM z := by
    intro nM nh val z
    by_cases hz : z = nh
    · subst hz
      simp [assocObj, List.find?, hIntEqRefl]
    · have hne : nh ≠ z := fun h => hz h.symm
      simp only [hz, ite_false, assocObj, List.find?, hIntEqFalse nh z hne]
      rw [hFindFilter nM (fun p => khIntEq p.1 z) (fun p => !khIntEq p.1 nh)]
      intro p hp
      have hpz : p.1 = z := (hIntEq p.1 z).mp hp
      rw [hpz, hIntEqFalse z nh hz]
      rfl
  have hBitsFold : ∀ (R : ℕ) (nh : ℤ) (hEnc idx resKey lCnt : ℕ) (mNew : KhMatching) (q dq : ℤ)
      (nM0 : List (ℤ × (ℕ × List (KhMatching × ℤ))))
      (iT0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))))
      (mT0 : KhNatTrie (KhNatTrie ℕ)),
      let out := (List.range R).foldl (fun (nM3, iT3, mT3) bits =>
        let pop := khPopcount bits
        let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
        let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
        let nidx := curLen
        let nM4 := (nh, (curLen + 1, (mNew, nq) :: curRev)) ::
          nM3.filter (fun p => !khIntEq p.1 nh)
        let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
        (nM4, iT4, mT3)) (nM0, iT0, mT0)
      out.2.2 = mT0 ∧
      (∀ z : ℤ, assocObj out.1 z =
        if z = nh then
          ((assocObj nM0 nh).1 + R,
           ((List.range R).map (fun bits =>
             (mNew, q + dq + 2 * (khPopcount bits : ℤ) - (lCnt : ℤ)))).reverse ++ (assocObj nM0 nh).2)
        else assocObj nM0 z) ∧
      (∀ k1 k2 k3 k4 : ℕ, khTrieGet4 out.2.1 k1 k2 k3 k4 =
        if k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R then some ((assocObj nM0 nh).1 + k4)
        else khTrieGet4 iT0 k1 k2 k3 k4) := by
    intro R nh hEnc idx resKey lCnt mNew q dq nM0 iT0 mT0
    induction R with
    | zero =>
        refine ⟨rfl, ?_, ?_⟩
        · intro z
          by_cases hz : z = nh <;> simp [hz]
        · intro k1 k2 k3 k4
          simp
    | succ R ih =>
        rcases ih with ⟨ihM, ihA, ihI⟩
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨ihM, ?_, ?_⟩
        · intro z
          rw [hAssocObjUpd]
          by_cases hz : z = nh
          · subst hz
            have hPrev := ihA z
            simp only [ite_true] at hPrev ⊢
            change ((assocObj _ z).1 + 1, _ :: (assocObj _ z).2) = _
            rw [hPrev]
            simp [List.map_append, List.reverse_append, List.cons_append, Nat.add_assoc]
          · simp only [hz, ite_false]
            have hPrev := ihA z
            simp only [hz, ite_false] at hPrev
            exact hPrev
        · intro k1 k2 k3 k4
          rw [hGetSet4, ihI]
          have hPrevNh := ihA nh
          simp only [ite_true] at hPrevNh
          change (if k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 = R then
            some (assocObj _ nh).1 else _) = _
          rw [hPrevNh]
          by_cases hk : k1 = hEnc ∧ k2 = idx ∧ k3 = resKey
          · rcases hk with ⟨rfl, rfl, rfl⟩
            by_cases h4 : k4 = R
            · subst h4
              have hlt : k4 < k4 + 1 := Nat.lt_succ_self k4
              simp [hlt]
            · by_cases hlt : k4 < R
              · have hlt' : k4 < R + 1 := by omega
                simp [h4, hlt, hlt']
              · have hlt' : ¬(k4 < R + 1) := by omega
                simp [h4, hlt, hlt']
          · have hFalse1 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 = R) :=
              fun ⟨h1', h2', h3', _⟩ => hk ⟨h1', h2', h3'⟩
            have hFalse2 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R) :=
              fun ⟨h1', h2', h3', _⟩ => hk ⟨h1', h2', h3'⟩
            have hFalse3 : ¬(k1 = hEnc ∧ k2 = idx ∧ k3 = resKey ∧ k4 < R + 1) :=
              fun ⟨h1', h2', h3', _⟩ => hk ⟨h1', h2', h3'⟩
            rw [if_neg hFalse1, if_neg hFalse2, if_neg hFalse3]
  have hObjDescEq : ∀ d ∈ T.degs, ∀ idx < d.objs.length, ∀ (resB : Bool) (bits : ℕ),
      let (M, q) := d.objs.getD idx ([], 0)
      let sm := khSmoothCrossing B M c resB
      let dq := if resB then q1 else q0
      let nh := d.h + (if resB then h1 else h0)
      (sm.mNew, q + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)) =
        khauObjOfDesc B c T nh (resB, idx, bits) := by
    intro d hd idx _hIdx resB bits
    have hGetD : khGetObjs T d.h = d.objs := hGetObjsMem d hd
    dsimp only [khauObjOfDesc, B, h0, q0, h1, q1, khfaH0, khfaQ0, khfaH1, khfaQ1]
    cases resB <;> cases c.2.2.2.2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true]
    · have hs : d.h + -1 - -1 = d.h := by omega
      rw [hs, hGetD]
    · have hs : d.h + 0 - 0 = d.h := by omega
      rw [hs, hGetD]
    · have hs : d.h + 0 - -1 - 1 = d.h := by omega
      rw [hs, hGetD]
    · have hs : d.h + 1 - 0 - 1 = d.h := by omega
      rw [hs, hGetD]
  have hIdxFold : ∀ d ∈ T.degs, ∀ r ≤ d.objs.length,
      ∀ (nM0 : List (ℤ × (ℕ × List (KhMatching × ℤ))))
        (iT0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))))
        (mT0 : KhNatTrie (KhNatTrie ℕ)),
      let st := (List.range r).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := khmsMIdxOf allMatchings M
        let mT' := khTrieSet2 mT (khEncodeInt d.h) idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
          let nh := d.h + dh
          if !(khfaInWin win nh) then (nM2, iT2, mT2)
          else
            let sm := khmsGetSm T c mid res
            let lCnt := sm.loops.length
            let resKey := if res then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx resKey bits (some nidx)
              (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT')) (nM0, iT0, mT0)
      (∀ k1 k2 : ℕ, khTrieGet2 st.2.2 k1 k2 =
        if k1 = khEncodeInt d.h ∧ k2 < r then
          some (khmsMIdxOf allMatchings (d.objs.getD k2 ([], 0)).1)
        else khTrieGet2 mT0 k1 k2) ∧
      (∀ z : ℤ, assocObj st.1 z =
        if z = d.h + h0 ∧ khfaInWin win (d.h + h0) = true then
          ((assocObj nM0 z).1 + (blockPrefix r d.objs false).length,
           ((blockPrefix r d.objs false).map (khauObjOfDesc B c T z)).reverse ++ (assocObj nM0 z).2)
        else if z = d.h + h1 ∧ khfaInWin win (d.h + h1) = true then
          ((assocObj nM0 z).1 + (blockPrefix r d.objs true).length,
           ((blockPrefix r d.objs true).map (khauObjOfDesc B c T z)).reverse ++ (assocObj nM0 z).2)
        else assocObj nM0 z) ∧
      (∀ (k1 k2 : ℕ) (resB : Bool) (bits : ℕ),
        let nh := d.h + (if resB then h1 else h0)
        let lCnt := (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c resB).loops.length
        if k1 = khEncodeInt d.h ∧ k2 < r ∧ khfaInWin win nh = true ∧ bits < (1 <<< lCnt) then
          ∃ off < (blockPrefix r d.objs resB).length,
            khTrieGet4 st.2.1 k1 k2 (if resB then 1 else 0) bits = some ((assocObj nM0 nh).1 + off) ∧
            (blockPrefix r d.objs resB).getD off (false, 0, 0) = (resB, k2, bits)
        else
          khTrieGet4 st.2.1 k1 k2 (if resB then 1 else 0) bits =
            khTrieGet4 iT0 k1 k2 (if resB then 1 else 0) bits) := by
    intro d hd r hr nM0 iT0 mT0
    induction r with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro k1 k2; simp
        · intro z
          by_cases hz0 : z = d.h + h0 ∧ khfaInWin win (d.h + h0) = true
          · rcases hz0 with ⟨rfl, hw0⟩
            simp [hw0, blockPrefix]
          · by_cases hz1 : z = d.h + h1 ∧ khfaInWin win (d.h + h1) = true
            · rcases hz1 with ⟨rfl, hw1⟩
              simp [hw1, blockPrefix]
            · simp [hz0, hz1]
        · intro k1 k2 resB bits
          simp
    | succ r ih =>
        have hrLt : r < d.objs.length := Nat.lt_of_succ_le hr
        rcases ih (Nat.le_of_lt hrLt) with ⟨ihM, ihA, ihI⟩
        dsimp only
        rw [List.range_succ, List.foldl_append, hFoldSing]
        set prev := (List.range r).foldl _ (nM0, iT0, mT0)
        have hObjMem : d.objs.getD r ([], 0) ∈ d.objs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrLt, Option.getD_some]
          exact List.getElem_mem hrLt
        have hMInAll : (d.objs.getD r ([], 0)).1 ∈ allMatchings := hMemAllMatchings d hd _ hObjMem
        obtain ⟨hMidLt, hMidEq⟩ := hMIdxSpec _ hMInAll
        have hSmF : khmsGetSm T c (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1) false =
            khSmoothCrossing B (d.objs.getD r ([], 0)).1 c false := by
          rw [hGetSmEq _ false hMidLt, hMidEq]
        have hSmT : khmsGetSm T c (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1) true =
            khSmoothCrossing B (d.objs.getD r ([], 0)).1 c true := by
          rw [hGetSmEq _ true hMidLt, hMidEq]
        have hNe01 : d.h + h0 ≠ d.h + h1 := by omega
        
        let stepRes (resB : Bool) (dh dq : ℤ)
            (stIn : List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
              KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
              KhNatTrie (KhNatTrie ℕ)) :=
          let nh := d.h + dh
          if !(khfaInWin win nh) then stIn
          else
            let sm := khmsGetSm T c (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1) resB
            let lCnt := sm.loops.length
            let resKey := if resB then 1 else 0
            (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
              let pop := khPopcount bits
              let nq := (d.objs.getD r ([], 0)).2 + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
              let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
              let nidx := curLen
              let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
                nM3.filter (fun p => !khIntEq p.1 nh)
              let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) r resKey bits (some nidx)
              (nM4, iT4, mT3)) stIn
        let stMid0 : List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
            KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
            KhNatTrie (KhNatTrie ℕ) :=
          (prev.1, prev.2.1, khTrieSet2 prev.2.2 (khEncodeInt d.h) r
            (some (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1)))
        let stAfterF := stepRes false h0 q0 stMid0
        let stAfterT := stepRes true h1 q1 stAfterF
        
        have hBpSucc : ∀ resB : Bool,
            blockPrefix (r + 1) d.objs resB =
              blockPrefix r d.objs resB ++
                (List.range (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c resB).loops.length)).map
                  (fun bits => (resB, r, bits)) := by
          intro resB
          simp [blockPrefix, List.range_succ, List.flatMap_append]
        
        let smF := khmsGetSm T c (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1) false
        let smT := khmsGetSm T c (khmsMIdxOf allMatchings (d.objs.getD r ([], 0)).1) true
        let qR := (d.objs.getD r ([], 0)).2
        have hBitsF := hBitsFold (1 <<< smF.loops.length) (d.h + h0) (khEncodeInt d.h) r 0
          smF.loops.length smF.mNew qR q0 stMid0.1 stMid0.2.1 stMid0.2.2
        have hBitsT := hBitsFold (1 <<< smT.loops.length) (d.h + h1) (khEncodeInt d.h) r 1
          smT.loops.length smT.mNew qR q1 stAfterF.1 stAfterF.2.1 stAfterF.2.2
        have hF_mT : stAfterF.2.2 = stMid0.2.2 := by
          dsimp only [stAfterF, stepRes]
          cases khfaInWin win (d.h + h0) with
          | false => rfl
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ite_false]
              exact hBitsF.1
        have hT_mT : stAfterT.2.2 = stAfterF.2.2 := by
          dsimp only [stAfterT, stepRes]
          cases khfaInWin win (d.h + h1) with
          | false => rfl
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ite_false]
              exact hBitsT.1
        refine ⟨?_, ?_, ?_⟩
        · 
          intro k1 k2
          change khTrieGet2 stAfterT.2.2 k1 k2 = _
          rw [hT_mT, hF_mT]
          change khTrieGet2 (khTrieSet2 prev.2.2 (khEncodeInt d.h) r _) k1 k2 = _
          rw [hGetSet2, ihM]
          by_cases hk1 : k1 = khEncodeInt d.h
          · subst hk1
            by_cases hk2 : k2 = r
            · subst hk2
              have hlt : k2 < k2 + 1 := Nat.lt_succ_self k2
              simp [hlt]
            · by_cases hlt : k2 < r
              · have hlt' : k2 < r + 1 := by omega
                simp [hk2, hlt, hlt']
              · have hlt' : ¬(k2 < r + 1) := by omega
                simp [hk2, hlt, hlt']
          · simp [hk1]
        · 
          have hF_assoc : ∀ z : ℤ, assocObj stAfterF.1 z =
              if z = d.h + h0 ∧ khfaInWin win (d.h + h0) = true then
                ((assocObj prev.1 z).1 + (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c false).loops.length),
                 (((List.range (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c false).loops.length)).map
                   (fun bits => (false, r, bits))).map (khauObjOfDesc B c T z)).reverse ++ (assocObj prev.1 z).2)
              else assocObj prev.1 z := by
            intro z
            dsimp only [stAfterF, stepRes]
            cases hw0 : khfaInWin win (d.h + h0) with
            | false => simp [stMid0]
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                refine (hBitsF.2.1 z).trans ?_
                dsimp only [stMid0, smF, qR]
                by_cases hz : z = d.h + h0
                · subst hz
                  simp only [ite_true, and_true, hSmF, List.map_map]
                  congr 2
                  congr 1
                  apply List.map_congr_left
                  intro bits _
                  exact hObjDescEq d hd r hrLt false bits
                · simp [hz]
          have hT_assoc : ∀ z : ℤ, assocObj stAfterT.1 z =
              if z = d.h + h1 ∧ khfaInWin win (d.h + h1) = true then
                ((assocObj stAfterF.1 z).1 + (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c true).loops.length),
                 (((List.range (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c true).loops.length)).map
                   (fun bits => (true, r, bits))).map (khauObjOfDesc B c T z)).reverse ++ (assocObj stAfterF.1 z).2)
              else assocObj stAfterF.1 z := by
            intro z
            dsimp only [stAfterT, stepRes]
            cases hw1 : khfaInWin win (d.h + h1) with
            | false => simp
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                refine (hBitsT.2.1 z).trans ?_
                dsimp only [smT, qR]
                by_cases hz : z = d.h + h1
                · subst hz
                  simp only [ite_true, and_true, hSmT, List.map_map]
                  congr 2
                  congr 1
                  apply List.map_congr_left
                  intro bits _
                  exact hObjDescEq d hd r hrLt true bits
                · simp [hz]
          intro z
          change assocObj stAfterT.1 z = _
          rw [hT_assoc z, hF_assoc z]
          by_cases hz0 : z = d.h + h0 ∧ khfaInWin win (d.h + h0) = true
          · rcases hz0 with ⟨rfl, hw0⟩
            have hNot1 : ¬(d.h + h0 = d.h + h1 ∧ khfaInWin win (d.h + h1) = true) :=
              fun ⟨hEq, _⟩ => hNe01 hEq
            simp only [hNot1, ite_false, hw0, and_self, ite_true]
            have hPrev0 := ihA (d.h + h0)
            simp only [hw0, and_self, ite_true] at hPrev0
            rw [hPrev0, hBpSucc false]
            simp [List.length_append, List.map_append, List.reverse_append, List.append_assoc, Nat.add_assoc]
          · by_cases hz1 : z = d.h + h1 ∧ khfaInWin win (d.h + h1) = true
            · rcases hz1 with ⟨rfl, hw1⟩
              have hNot0 : ¬(d.h + h1 = d.h + h0 ∧ khfaInWin win (d.h + h0) = true) :=
                fun ⟨hEq, _⟩ => hNe01 hEq.symm
              simp only [hw1, and_self, ite_true, hNot0, ite_false]
              have hPrev1 := ihA (d.h + h1)
              simp only [hNot0, ite_false, hw1, and_self, ite_true] at hPrev1
              rw [hPrev1, hBpSucc true]
              simp [List.length_append, List.map_append, List.reverse_append, List.append_assoc, Nat.add_assoc]
            · simp only [hz1, hz0, ite_false]
              have hPrevZ := ihA z
              simp only [hz0, hz1, ite_false] at hPrevZ
              exact hPrevZ
        · 
          have hF_idx : ∀ k1 k2 k3 k4 : ℕ, khTrieGet4 stAfterF.2.1 k1 k2 k3 k4 =
              if khfaInWin win (d.h + h0) = true ∧ k1 = khEncodeInt d.h ∧ k2 = r ∧ k3 = 0 ∧
                 k4 < (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c false).loops.length) then
                some ((assocObj prev.1 (d.h + h0)).1 + k4)
              else khTrieGet4 prev.2.1 k1 k2 k3 k4 := by
            intro k1 k2 k3 k4
            dsimp only [stAfterF, stepRes]
            cases hw0 : khfaInWin win (d.h + h0) with
            | false => simp [stMid0]
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
                refine (hBitsF.2.2 k1 k2 k3 k4).trans ?_
                dsimp only [stMid0, smF]
                simp only [hSmF]
          have hF_assoc1 : khfaInWin win (d.h + h1) = true →
              assocObj stAfterF.1 (d.h + h1) = assocObj prev.1 (d.h + h1) := by
            intro _hw1
            dsimp only [stAfterF, stepRes]
            cases hw0 : khfaInWin win (d.h + h0) with
            | false => rfl
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false]
                refine (hBitsF.2.1 (d.h + h1)).trans ?_
                dsimp only [stMid0]
                simp [hNe01.symm]
          have hT_idx : ∀ k1 k2 k3 k4 : ℕ, khTrieGet4 stAfterT.2.1 k1 k2 k3 k4 =
              if khfaInWin win (d.h + h1) = true ∧ k1 = khEncodeInt d.h ∧ k2 = r ∧ k3 = 1 ∧
                 k4 < (1 <<< (khSmoothCrossing B (d.objs.getD r ([], 0)).1 c true).loops.length) then
                some ((assocObj prev.1 (d.h + h1)).1 + k4)
              else khTrieGet4 stAfterF.2.1 k1 k2 k3 k4 := by
            intro k1 k2 k3 k4
            dsimp only [stAfterT, stepRes]
            cases hw1 : khfaInWin win (d.h + h1) with
            | false => simp
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
                refine (hBitsT.2.2 k1 k2 k3 k4).trans ?_
                dsimp only [smT]
                simp only [hSmT, hF_assoc1 hw1]
          intro k1 k2 resB bits
          change (if _ then ∃ off < _, khTrieGet4 stAfterT.2.1 _ _ _ _ = _ ∧ _ else khTrieGet4 stAfterT.2.1 _ _ _ _ = _)
          rw [hT_idx, hF_idx]
          by_cases hk2r : k2 = r
          · subst hk2r
            have hNotLtR : ¬(k2 < k2) := Nat.lt_irrefl k2
            have hPrevNone := ihI k1 k2 resB bits
            simp only [hNotLtR, false_and, and_false, ite_false] at hPrevNone
            cases resB with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hNot1 : ¬(0 = 1) := by decide
                simp only [hNot1, and_false, false_and, ite_false]
                by_cases hCond : k1 = khEncodeInt d.h ∧ khfaInWin win (d.h + h0) = true ∧
                    bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c false).loops.length)
                · rcases hCond with ⟨rfl, hw0, hBits⟩
                  have hltSucc : k2 < k2 + 1 := Nat.lt_succ_self k2
                  simp only [hw0, hBits, hltSucc, and_self, ite_true]
                  have hPrevA := ihA (d.h + h0)
                  simp only [hw0, and_self, ite_true] at hPrevA
                  refine ⟨(blockPrefix k2 d.objs false).length + bits, ?_, ?_, ?_⟩
                  · rw [hBpSucc false, List.length_append, List.length_map, List.length_range]
                    exact Nat.add_lt_add_left hBits _
                  · rw [hPrevA]
                    simp [Nat.add_assoc]
                  · rw [hBpSucc false, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                    have hLtMap : bits < ((List.range (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c false).loops.length)).map
                        (fun b => (false, k2, b))).length := by
                      rw [List.length_map, List.length_range]; exact hBits
                    simp only [List.getElem?_eq_getElem hLtMap, Option.getD_some,
                      List.getElem_map, List.getElem_range]
                · have hNotFull : ¬(k1 = khEncodeInt d.h ∧ k2 < k2 + 1 ∧ khfaInWin win (d.h + h0) = true ∧
                      bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c false).loops.length)) := by
                    intro ⟨h1', _, hw0, hBits⟩
                    exact hCond ⟨h1', hw0, hBits⟩
                  have hNotBranch : ¬(khfaInWin win (d.h + h0) = true ∧ k1 = khEncodeInt d.h ∧ True ∧ True ∧
                      bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c false).loops.length)) := by
                    intro ⟨hw0, h1', _, _, hBits⟩
                    exact hCond ⟨h1', hw0, hBits⟩
                  rw [if_neg hNotFull, if_neg hNotBranch]
                  exact hPrevNone
            | true =>
                simp only [ite_true]
                have hNot0 : ¬(1 = 0) := by decide
                simp only [hNot0, and_false, false_and, ite_false]
                by_cases hCond : k1 = khEncodeInt d.h ∧ khfaInWin win (d.h + h1) = true ∧
                    bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c true).loops.length)
                · rcases hCond with ⟨rfl, hw1, hBits⟩
                  have hltSucc : k2 < k2 + 1 := Nat.lt_succ_self k2
                  simp only [hw1, hBits, hltSucc, and_self, ite_true]
                  have hPrevA := ihA (d.h + h1)
                  have hNot01 : ¬(d.h + h1 = d.h + h0 ∧ khfaInWin win (d.h + h0) = true) :=
                    fun ⟨hEq, _⟩ => hNe01 hEq.symm
                  simp only [hNot01, ite_false, hw1, and_self, ite_true] at hPrevA
                  refine ⟨(blockPrefix k2 d.objs true).length + bits, ?_, ?_, ?_⟩
                  · rw [hBpSucc true, List.length_append, List.length_map, List.length_range]
                    exact Nat.add_lt_add_left hBits _
                  · rw [hPrevA]
                    simp [Nat.add_assoc]
                  · rw [hBpSucc true, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                    have hLtMap : bits < ((List.range (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c true).loops.length)).map
                        (fun b => (true, k2, b))).length := by
                      rw [List.length_map, List.length_range]; exact hBits
                    simp only [List.getElem?_eq_getElem hLtMap, Option.getD_some,
                      List.getElem_map, List.getElem_range]
                · have hNotFull : ¬(k1 = khEncodeInt d.h ∧ k2 < k2 + 1 ∧ khfaInWin win (d.h + h1) = true ∧
                      bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c true).loops.length)) := by
                    intro ⟨h1', _, hw1, hBits⟩
                    exact hCond ⟨h1', hw1, hBits⟩
                  have hNotBranch : ¬(khfaInWin win (d.h + h1) = true ∧ k1 = khEncodeInt d.h ∧ True ∧ True ∧
                      bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c true).loops.length)) := by
                    intro ⟨hw1, h1', _, _, hBits⟩
                    exact hCond ⟨h1', hw1, hBits⟩
                  rw [if_neg hNotFull, if_neg hNotBranch]
                  exact hPrevNone
          · 
            simp only [hk2r, false_and, and_false, ite_false]
            have hPrevI := ihI k1 k2 resB bits
            by_cases hlt : k2 < r
            · have hlt' : k2 < r + 1 := by omega
              by_cases hCond : k1 = khEncodeInt d.h ∧ khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c resB).loops.length)
              · rcases hCond with ⟨hk1, hw, hBits⟩
                simp only [hk1, hlt, hlt', hw, hBits, and_self, ite_true] at hPrevI ⊢
                rcases hPrevI with ⟨off, hOffLt, hGet4, hGetD⟩
                refine ⟨off, ?_, hGet4, ?_⟩
                · rw [hBpSucc resB, List.length_append]
                  omega
                · rw [hBpSucc resB, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hOffLt, ← List.getD_eq_getElem?_getD]
                  exact hGetD
              · have hNot1 : ¬(k1 = khEncodeInt d.h ∧ k2 < r ∧
                    khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                    bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c resB).loops.length)) :=
                  fun ⟨h1', _, hw, hBits⟩ => hCond ⟨h1', hw, hBits⟩
                have hNot2 : ¬(k1 = khEncodeInt d.h ∧ k2 < r + 1 ∧
                    khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                    bits < (1 <<< (khSmoothCrossing B (d.objs.getD k2 ([], 0)).1 c resB).loops.length)) :=
                  fun ⟨h1', _, hw, hBits⟩ => hCond ⟨h1', hw, hBits⟩
                simp only [hNot1, hNot2, ite_false] at hPrevI ⊢
                exact hPrevI
            · have hlt' : ¬(k2 < r + 1) := by omega
              simp only [hlt, hlt', false_and, and_false, ite_false] at hPrevI ⊢
              exact hPrevI
  
  let partDescsWin (ds : List KhTangleDeg) (nh : ℤ) : List (Bool × ℕ × ℕ) :=
    if khfaInWin win nh = true then
      (@ite _ (∃ x ∈ ds, x.h = (nh - h0) - 1) (Classical.propDecidable _)
         (khauBlockDescs B c (khGetObjs T ((nh - h0) - 1)) true) []) ++
      (@ite _ (∃ x ∈ ds, x.h = nh - h0) (Classical.propDecidable _)
         (khauBlockDescs B c (khGetObjs T (nh - h0)) false) [])
    else []
  have hOuterFold : ∀ (ds : List KhTangleDeg),
      (∀ x ∈ ds, x ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let st := ds.foldl khfrStepObjDegWin ([], .empty, .empty)
      (∀ (h : ℤ) (idx : ℕ), (∃ x ∈ ds, x.h = h) → idx < (khGetObjs T h).length →
        khTrieGet2 st.2.2 (khEncodeInt h) idx =
          some (khmsMIdxOf allMatchings ((khGetObjs T h).getD idx ([], 0)).1)) ∧
      (∀ nh : ℤ, assocObj st.1 nh =
        ((partDescsWin ds nh).length, ((partDescsWin ds nh).map (khauObjOfDesc B c T nh)).reverse)) ∧
      (∀ (h : ℤ) (idx : ℕ) (resB : Bool) (bits : ℕ),
        let nh := h + (if resB then h1 else h0)
        let lCnt := (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length
        @ite _ ((∃ x ∈ ds, x.h = h) ∧ idx < (khGetObjs T h).length ∧
             khfaInWin win nh = true ∧ bits < (1 <<< lCnt)) (Classical.propDecidable _)
          (∃ k < (partDescsWin ds nh).length,
            khTrieGet4 st.2.1 (khEncodeInt h) idx (if resB then 1 else 0) bits = some k ∧
            (partDescsWin ds nh).getD k (false, 0, 0) = (resB, idx, bits))
          (khTrieGet4 st.2.1 (khEncodeInt h) idx (if resB then 1 else 0) bits = none)) := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨?_, ?_, ?_⟩
        · intro h idx ⟨x, hx, _⟩; cases hx
        · intro nh
          dsimp only [partDescsWin]
          cases hw : khfaInWin win nh with
          | false => simp [assocObj]
          | true =>
              have h1n : ¬∃ x ∈ ([] : List KhTangleDeg), x.h = (nh - h0) - 1 := by simp
              have h0n : ¬∃ x ∈ ([] : List KhTangleDeg), x.h = nh - h0 := by simp
              simp only [ite_true]
              rw [if_neg h1n, if_neg h0n]
              simp [assocObj]
        · intro h idx resB bits
          dsimp only
          have hNo : ¬((∃ x ∈ ([] : List KhTangleDeg), x.h = h) ∧ idx < (khGetObjs T h).length ∧
              khfaInWin win (h + if resB then h1 else h0) = true ∧
              bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length)) := by
            rintro ⟨⟨x, hx, _⟩, _⟩; cases hx
          rw [if_neg hNo]
          simp [khTrieGet4, khTrieGet2, khTrieGet]
    | append_singleton ds d ih =>
        intro hSub hPw
        have hSubDs : ∀ x ∈ ds, x ∈ T.degs := fun x hx => hSub x (List.mem_append_left _ hx)
        have hdInT : d ∈ T.degs := hSub d (List.mem_append_right _ (List.mem_singleton_self d))
        rw [List.pairwise_append] at hPw
        rcases hPw with ⟨hPwDs, _, hLtD⟩
        have hAllLt : ∀ x ∈ ds, x.h < d.h := fun x hx => hLtD x hx d (List.mem_singleton_self d)
        rcases ih hSubDs hPwDs with ⟨ihM, ihA, ihI⟩
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prev := ds.foldl khfrStepObjDegWin ([], .empty, .empty)
        have hStepD := hIdxFold d hdInT d.objs.length (Nat.le_refl _) prev.1 prev.2.1 prev.2.2
        rcases hStepD with ⟨hStepM, hStepA, hStepI⟩
        have hObjsD : khGetObjs T d.h = d.objs := hGetObjsMem d hdInT
        have hNoDInDs : ¬∃ x ∈ ds, x.h = d.h := by
          rintro ⟨x, hx, hEq⟩
          exact absurd hEq (ne_of_lt (hAllLt x hx))
        have hNoSuccInDs : ¬∃ x ∈ ds, x.h = d.h + 1 := by
          rintro ⟨x, hx, hEq⟩
          have := hAllLt x hx
          omega
        refine ⟨?_, ?_, ?_⟩
        · 
          intro h idx hEx hIdxLt
          rw [hStepM]
          by_cases hhd : h = d.h
          · subst hhd
            rw [hObjsD] at hIdxLt ⊢
            simp [hIdxLt]
          · have hEncNe : khEncodeInt h ≠ khEncodeInt d.h := fun hEq => hhd (hEncInj hEq)
            simp only [hEncNe, false_and, ite_false]
            rcases hEx with ⟨x, hx, rfl⟩
            rcases List.mem_append.mp hx with hxDs | hxSing
            · exact ihM x.h idx ⟨x, hxDs, rfl⟩ hIdxLt
            · rw [List.mem_singleton] at hxSing
              subst hxSing
              exact False.elim (hhd rfl)
        · 
          intro nh
          rw [hStepA nh]
          by_cases hz0 : nh = d.h + h0 ∧ khfaInWin win (d.h + h0) = true
          · rcases hz0 with ⟨rfl, hw0⟩
            simp only [hw0, and_self, ite_true]
            rw [ihA (d.h + h0)]
            have hSub0 : d.h + h0 - h0 = d.h := by omega
            have hEx0Ds : ¬∃ x ∈ ds, x.h = d.h + h0 - h0 := by
              rw [hSub0]; exact hNoDInDs
            have hEx0New : ∃ x ∈ ds ++ [d], x.h = d.h + h0 - h0 :=
              ⟨d, List.mem_append_right _ (List.mem_singleton_self d), by omega⟩
            have hPartEq : partDescsWin (ds ++ [d]) (d.h + h0) =
                partDescsWin ds (d.h + h0) ++ blockPrefix d.objs.length d.objs false := by
              dsimp only [partDescsWin]
              simp only [hw0, ite_true]
              rw [if_neg hEx0Ds, if_pos hEx0New, List.append_nil, hBlockPrefixFull, ← hObjsD, hSub0]
              by_cases h1d : ∃ x ∈ ds, x.h = d.h - 1
              · have h1d' : ∃ x ∈ ds ++ [d], x.h = d.h - 1 :=
                  let ⟨x, hx, he⟩ := h1d; ⟨x, List.mem_append_left _ hx, he⟩
                rw [if_pos h1d, if_pos h1d']
              · have h1d' : ¬∃ x ∈ ds ++ [d], x.h = d.h - 1 := by
                  rintro ⟨x, hx, he⟩
                  rcases List.mem_append.mp hx with hxDs | hxS
                  · exact h1d ⟨x, hxDs, he⟩
                  · rw [List.mem_singleton] at hxS; subst hxS; omega
                rw [if_neg h1d, if_neg h1d']
            rw [hPartEq]
            simp [List.length_append, List.map_append, List.reverse_append]
          · by_cases hz1 : nh = d.h + h1 ∧ khfaInWin win (d.h + h1) = true
            · rcases hz1 with ⟨rfl, hw1⟩
              simp only [hz0, ite_false, hw1, and_self, ite_true]
              rw [ihA (d.h + h1)]
              have hSub1 : (d.h + h1 - h0) - 1 = d.h := by omega
              have hSub0 : d.h + h1 - h0 = d.h + 1 := by omega
              have hEx1Ds : ¬∃ x ∈ ds, x.h = (d.h + h1 - h0) - 1 := by
                rw [hSub1]; exact hNoDInDs
              have hEx0Ds : ¬∃ x ∈ ds, x.h = d.h + h1 - h0 := by
                rw [hSub0]; exact hNoSuccInDs
              have hEx0New : ¬∃ x ∈ ds ++ [d], x.h = d.h + h1 - h0 := by
                rw [hSub0]
                rintro ⟨x, hx, he⟩
                rcases List.mem_append.mp hx with hxDs | hxS
                · exact hNoSuccInDs ⟨x, hxDs, he⟩
                · rw [List.mem_singleton] at hxS; subst hxS; omega
              have hEx1New : ∃ x ∈ ds ++ [d], x.h = (d.h + h1 - h0) - 1 :=
                ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub1.symm⟩
              have hPartPrevNil : partDescsWin ds (d.h + h1) = [] := by
                dsimp only [partDescsWin]
                rw [if_pos hw1, if_neg hEx1Ds, if_neg hEx0Ds]
                rfl
              have hPartNew : partDescsWin (ds ++ [d]) (d.h + h1) =
                  blockPrefix d.objs.length d.objs true := by
                dsimp only [partDescsWin]
                rw [if_pos hw1, if_pos hEx1New, if_neg hEx0New, List.append_nil,
                    hBlockPrefixFull, ← hObjsD, hSub1]
              rw [hPartPrevNil, hPartNew]
              simp
            · simp only [hz0, hz1, ite_false]
              rw [ihA nh]
              have hPartSame : partDescsWin (ds ++ [d]) nh = partDescsWin ds nh := by
                dsimp only [partDescsWin]
                cases hw : khfaInWin win nh with
                | false => rfl
                | true =>
                    simp only [ite_true]
                    have hSame1 : (∃ x ∈ ds ++ [d], x.h = (nh - h0) - 1) ↔ (∃ x ∈ ds, x.h = (nh - h0) - 1) := by
                      constructor
                      · rintro ⟨x, hx, he⟩
                        rcases List.mem_append.mp hx with hxDs | hxS
                        · exact ⟨x, hxDs, he⟩
                        · rw [List.mem_singleton] at hxS; rw [hxS] at he
                          have hnh : nh = d.h + h1 := by omega
                          subst hnh
                          exact False.elim (hz1 ⟨rfl, hw⟩)
                      · rintro ⟨x, hx, he⟩
                        exact ⟨x, List.mem_append_left _ hx, he⟩
                    have hSame0 : (∃ x ∈ ds ++ [d], x.h = nh - h0) ↔ (∃ x ∈ ds, x.h = nh - h0) := by
                      constructor
                      · rintro ⟨x, hx, he⟩
                        rcases List.mem_append.mp hx with hxDs | hxS
                        · exact ⟨x, hxDs, he⟩
                        · rw [List.mem_singleton] at hxS; rw [hxS] at he
                          have hnh : nh = d.h + h0 := by omega
                          subst hnh
                          exact False.elim (hz0 ⟨rfl, hw⟩)
                      · rintro ⟨x, hx, he⟩
                        exact ⟨x, List.mem_append_left _ hx, he⟩
                    congr 1
                    · by_cases he1 : ∃ x ∈ ds, x.h = (nh - h0) - 1
                      · rw [if_pos he1, if_pos (hSame1.mpr he1)]
                      · rw [if_neg he1, if_neg (fun h => he1 (hSame1.mp h))]
                    · by_cases he0 : ∃ x ∈ ds, x.h = nh - h0
                      · rw [if_pos he0, if_pos (hSame0.mpr he0)]
                      · rw [if_neg he0, if_neg (fun h => he0 (hSame0.mp h))]
              rw [hPartSame]
        · 
          intro h idx resB bits
          have hStepI' := hStepI (khEncodeInt h) idx resB bits
          dsimp only at hStepI'
          by_cases hhd : h = d.h
          · subst hhd
            have hExNew : ∃ x ∈ ds ++ [d], x.h = d.h :=
              ⟨d, List.mem_append_right _ (List.mem_singleton_self d), rfl⟩
            have hPrevNone := ihI d.h idx resB bits
            dsimp only at hPrevNone
            have hNotPrev : ¬((∃ x ∈ ds, x.h = d.h) ∧ idx < (khGetObjs T d.h).length ∧
                khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                bits < (1 <<< (khSmoothCrossing B ((khGetObjs T d.h).getD idx ([], 0)).1 c resB).loops.length)) :=
              fun ⟨hex, _⟩ => hNoDInDs hex
            rw [if_neg hNotPrev] at hPrevNone
            rw [hObjsD]
            by_cases hAct : idx < d.objs.length ∧
                khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length)
            · rcases hAct with ⟨hIdxLt, hw, hBits⟩
              have hCondPos : (∃ x ∈ ds ++ [d], x.h = d.h) ∧ idx < d.objs.length ∧
                  khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length) :=
                ⟨hExNew, hIdxLt, hw, hBits⟩
              rw [if_pos hCondPos]
              have hStepPos : khEncodeInt d.h = khEncodeInt d.h ∧ idx < d.objs.length ∧
                  khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length) :=
                ⟨rfl, hIdxLt, hw, hBits⟩
              rw [if_pos hStepPos] at hStepI'
              rcases hStepI' with ⟨off, hOffLt, hGet4, hGetD⟩
              rw [ihA (d.h + if resB then h1 else h0)] at hGet4
              cases resB with
              | false =>
                  simp only [Bool.false_eq_true, ite_false] at hw hBits hOffLt hGet4 hGetD ⊢
                  have hSub0 : d.h + h0 - h0 = d.h := by omega
                  have hEx0Ds : ¬∃ x ∈ ds, x.h = d.h + h0 - h0 := by rw [hSub0]; exact hNoDInDs
                  have hEx0New : ∃ x ∈ ds ++ [d], x.h = d.h + h0 - h0 :=
                    ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub0.symm⟩
                  have hPartEq : partDescsWin (ds ++ [d]) (d.h + h0) =
                      partDescsWin ds (d.h + h0) ++ blockPrefix d.objs.length d.objs false := by
                    dsimp only [partDescsWin]
                    simp only [hw, ite_true]
                    rw [if_neg hEx0Ds, if_pos hEx0New, List.append_nil, hBlockPrefixFull, ← hObjsD, hSub0]
                    by_cases h1d : ∃ x ∈ ds, x.h = d.h - 1
                    · have h1d' : ∃ x ∈ ds ++ [d], x.h = d.h - 1 :=
                        let ⟨x, hx, he⟩ := h1d; ⟨x, List.mem_append_left _ hx, he⟩
                      rw [if_pos h1d, if_pos h1d']
                    · have h1d' : ¬∃ x ∈ ds ++ [d], x.h = d.h - 1 := by
                        rintro ⟨x, hx, he⟩
                        rcases List.mem_append.mp hx with hxDs | hxS
                        · exact h1d ⟨x, hxDs, he⟩
                        · rw [List.mem_singleton] at hxS; subst hxS; omega
                      rw [if_neg h1d, if_neg h1d']
                  refine ⟨(partDescsWin ds (d.h + h0)).length + off, ?_, hGet4, ?_⟩
                  · rw [hPartEq, List.length_append]; omega
                  · rw [hPartEq, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_add_right _ _),
                      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
                    exact hGetD
              | true =>
                  simp only [ite_true] at hw hBits hOffLt hGet4 hGetD ⊢
                  have hSub1 : (d.h + h1 - h0) - 1 = d.h := by omega
                  have hSub0 : d.h + h1 - h0 = d.h + 1 := by omega
                  have hEx1Ds : ¬∃ x ∈ ds, x.h = (d.h + h1 - h0) - 1 := by rw [hSub1]; exact hNoDInDs
                  have hEx0Ds : ¬∃ x ∈ ds, x.h = d.h + h1 - h0 := by rw [hSub0]; exact hNoSuccInDs
                  have hEx0New : ¬∃ x ∈ ds ++ [d], x.h = d.h + h1 - h0 := by
                    rw [hSub0]
                    rintro ⟨x, hx, he⟩
                    rcases List.mem_append.mp hx with hxDs | hxS
                    · exact hNoSuccInDs ⟨x, hxDs, he⟩
                    · rw [List.mem_singleton] at hxS; subst hxS; omega
                  have hEx1New : ∃ x ∈ ds ++ [d], x.h = (d.h + h1 - h0) - 1 :=
                    ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub1.symm⟩
                  have hPartPrevNil : partDescsWin ds (d.h + h1) = [] := by
                    dsimp only [partDescsWin]
                    rw [if_pos hw, if_neg hEx1Ds, if_neg hEx0Ds]
                    rfl
                  have hPartNew : partDescsWin (ds ++ [d]) (d.h + h1) =
                      blockPrefix d.objs.length d.objs true := by
                    dsimp only [partDescsWin]
                    rw [if_pos hw, if_pos hEx1New, if_neg hEx0New, List.append_nil,
                        hBlockPrefixFull, ← hObjsD, hSub1]
                  rw [hPartPrevNil] at hGet4
                  simp only [List.length_nil, Nat.zero_add] at hGet4
                  refine ⟨off, ?_, hGet4, ?_⟩
                  · rw [hPartNew]; exact hOffLt
                  · rw [hPartNew]; exact hGetD
            · have hCondNeg : ¬((∃ x ∈ ds ++ [d], x.h = d.h) ∧ idx < d.objs.length ∧
                  khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length)) :=
                fun ⟨_, h1', h2', h3'⟩ => hAct ⟨h1', h2', h3'⟩
              rw [if_neg hCondNeg]
              have hNotStep : ¬(khEncodeInt d.h = khEncodeInt d.h ∧ idx < d.objs.length ∧
                  khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length)) :=
                fun ⟨_, h1', h2', h3'⟩ => hAct ⟨h1', h2', h3'⟩
              rw [if_neg hNotStep] at hStepI'
              rw [hStepI', hPrevNone]
          · 
            have hEncNe : khEncodeInt h ≠ khEncodeInt d.h := fun hEq => hhd (hEncInj hEq)
            have hNotStep : ¬(khEncodeInt h = khEncodeInt d.h ∧ idx < d.objs.length ∧
                khfaInWin win (d.h + if resB then h1 else h0) = true ∧
                bits < (1 <<< (khSmoothCrossing B (d.objs.getD idx ([], 0)).1 c resB).loops.length)) :=
              fun ⟨h1', _⟩ => hEncNe h1'
            rw [if_neg hNotStep] at hStepI'
            rw [hStepI']
            have hExEquiv : (∃ x ∈ ds ++ [d], x.h = h) ↔ (∃ x ∈ ds, x.h = h) := by
              constructor
              · rintro ⟨x, hx, he⟩
                rcases List.mem_append.mp hx with hxDs | hxS
                · exact ⟨x, hxDs, he⟩
                · rw [List.mem_singleton] at hxS; subst hxS
                  exact False.elim (hhd he.symm)
              · rintro ⟨x, hx, he⟩
                exact ⟨x, List.mem_append_left _ hx, he⟩
            have hPrevI := ihI h idx resB bits
            dsimp only at hPrevI
            by_cases hAct : (∃ x ∈ ds, x.h = h) ∧ idx < (khGetObjs T h).length ∧
                khfaInWin win (h + if resB then h1 else h0) = true ∧
                bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length)
            · have hActNew : (∃ x ∈ ds ++ [d], x.h = h) ∧ idx < (khGetObjs T h).length ∧
                  khfaInWin win (h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length) :=
                ⟨hExEquiv.mpr hAct.1, hAct.2⟩
              rw [if_pos hAct] at hPrevI
              rw [if_pos hActNew]
              rcases hPrevI with ⟨k, hkLt, hGet4, hGetD⟩
              
              rcases hAct with ⟨⟨x, hxDs, rfl⟩, _, hw, _⟩
              have hxLtD : x.h < d.h := hAllLt x hxDs
              cases resB with
              | false =>
                  simp only [Bool.false_eq_true, ite_false] at hw hkLt hGet4 hGetD ⊢
                  have hPartSame : partDescsWin (ds ++ [d]) (x.h + h0) = partDescsWin ds (x.h + h0) := by
                    dsimp only [partDescsWin]
                    simp only [hw, ite_true]
                    have hSame1 : (∃ y ∈ ds ++ [d], y.h = (x.h + h0 - h0) - 1) ↔ (∃ y ∈ ds, y.h = (x.h + h0 - h0) - 1) := by
                      constructor
                      · rintro ⟨y, hy, he⟩
                        rcases List.mem_append.mp hy with hyDs | hyS
                        · exact ⟨y, hyDs, he⟩
                        · rw [List.mem_singleton] at hyS; subst hyS; omega
                      · rintro ⟨y, hy, he⟩; exact ⟨y, List.mem_append_left _ hy, he⟩
                    have hSame0 : (∃ y ∈ ds ++ [d], y.h = x.h + h0 - h0) ↔ (∃ y ∈ ds, y.h = x.h + h0 - h0) := by
                      constructor
                      · rintro ⟨y, hy, he⟩
                        rcases List.mem_append.mp hy with hyDs | hyS
                        · exact ⟨y, hyDs, he⟩
                        · rw [List.mem_singleton] at hyS; subst hyS; omega
                      · rintro ⟨y, hy, he⟩; exact ⟨y, List.mem_append_left _ hy, he⟩
                    congr 1
                    · by_cases he1 : ∃ y ∈ ds, y.h = (x.h + h0 - h0) - 1
                      · rw [if_pos he1, if_pos (hSame1.mpr he1)]
                      · rw [if_neg he1, if_neg (fun h => he1 (hSame1.mp h))]
                    · by_cases he0 : ∃ y ∈ ds, y.h = x.h + h0 - h0
                      · rw [if_pos he0, if_pos (hSame0.mpr he0)]
                      · rw [if_neg he0, if_neg (fun h => he0 (hSame0.mp h))]
                  rw [hPartSame]
                  exact ⟨k, hkLt, hGet4, hGetD⟩
              | true =>
                  simp only [ite_true] at hw hkLt hGet4 hGetD ⊢
                  have hSub1 : (x.h + h1 - h0) - 1 = x.h := by omega
                  have hSub0 : x.h + h1 - h0 = x.h + 1 := by omega
                  have hEx1Ds : ∃ y ∈ ds, y.h = (x.h + h1 - h0) - 1 := ⟨x, hxDs, hSub1.symm⟩
                  have hEx1New : ∃ y ∈ ds ++ [d], y.h = (x.h + h1 - h0) - 1 :=
                    ⟨x, List.mem_append_left _ hxDs, hSub1.symm⟩
                  by_cases hAdj : x.h + 1 = d.h
                  · have hEx0Ds : ¬∃ y ∈ ds, y.h = x.h + h1 - h0 := by
                      rw [hSub0, hAdj]; exact hNoDInDs
                    have hEx0New : ∃ y ∈ ds ++ [d], y.h = x.h + h1 - h0 :=
                      ⟨d, List.mem_append_right _ (List.mem_singleton_self d), by omega⟩
                    have hPrefix : ∃ tail, partDescsWin (ds ++ [d]) (x.h + h1) =
                        partDescsWin ds (x.h + h1) ++ tail := by
                      refine ⟨khauBlockDescs B c (khGetObjs T (x.h + h1 - h0)) false, ?_⟩
                      dsimp only [partDescsWin]
                      simp only [hw, ite_true]
                      rw [if_pos hEx1Ds, if_pos hEx1New, if_neg hEx0Ds, if_pos hEx0New, List.append_nil]
                    rcases hPrefix with ⟨tail, hTail⟩
                    refine ⟨k, ?_, hGet4, ?_⟩
                    · rw [hTail, List.length_append]; omega
                    · rw [hTail, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left hkLt, ← List.getD_eq_getElem?_getD]
                      exact hGetD
                  · have hPartSame : partDescsWin (ds ++ [d]) (x.h + h1) = partDescsWin ds (x.h + h1) := by
                      dsimp only [partDescsWin]
                      simp only [hw, ite_true]
                      rw [if_pos hEx1Ds, if_pos hEx1New]
                      have hSame0 : (∃ y ∈ ds ++ [d], y.h = x.h + h1 - h0) ↔ (∃ y ∈ ds, y.h = x.h + h1 - h0) := by
                        constructor
                        · rintro ⟨y, hy, he⟩
                          rcases List.mem_append.mp hy with hyDs | hyS
                          · exact ⟨y, hyDs, he⟩
                          · rw [List.mem_singleton] at hyS; subst hyS; omega
                        · rintro ⟨y, hy, he⟩; exact ⟨y, List.mem_append_left _ hy, he⟩
                      congr 1
                      by_cases he0 : ∃ y ∈ ds, y.h = x.h + h1 - h0
                      · rw [if_pos he0, if_pos (hSame0.mpr he0)]
                      · rw [if_neg he0, if_neg (fun h => he0 (hSame0.mp h))]
                    rw [hPartSame]
                    exact ⟨k, hkLt, hGet4, hGetD⟩
            · have hNotNew : ¬((∃ x ∈ ds ++ [d], x.h = h) ∧ idx < (khGetObjs T h).length ∧
                  khfaInWin win (h + if resB then h1 else h0) = true ∧
                  bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c resB).loops.length)) :=
                fun ⟨hex, hrst⟩ => hAct ⟨hExEquiv.mp hex, hrst⟩
              rw [if_neg hAct] at hPrevI
              rw [if_neg hNotNew]
              exact hPrevI
  
  obtain ⟨hFullMid, hFullAssoc, hFullIdx⟩ := hOuterFold T.degs (fun x hx => hx) hPwT
  have hPartFullEq : ∀ nh : ℤ, partDescsWin T.degs nh = khfaDegDescs T c win nh := by
    intro nh
    dsimp only [partDescsWin, B]
    unfold khfaDegDescs khauDegDescs
    have h0Def : h0 = (if c.2.2.2.2 then 0 else -1) := rfl
    rw [← h0Def]
    cases hw : khfaInWin win nh with
    | false => simp
    | true =>
        simp only [ite_true]
        congr 1
        · by_cases h1e : ∃ x ∈ T.degs, x.h = (nh - h0) - 1
          · rw [if_pos h1e]
          · rw [if_neg h1e]
            push Not at h1e
            simp [hGetObjsNone _ h1e, khauBlockDescs]
        · by_cases h0e : ∃ x ∈ T.degs, x.h = nh - h0
          · rw [if_pos h0e]
          · rw [if_neg h0e]
            push Not at h0e
            simp [hGetObjsNone _ h0e, khauBlockDescs]
  have hOListSpec : ∀ nh : ℤ,
      khmsOListOf newObjsRevMap nh = (khfaDegDescs T c win nh).map (khauObjOfDesc B c T nh) := by
    intro nh
    have hAssocNh := hFullAssoc nh
    rw [hPartFullEq nh] at hAssocNh
    unfold khmsOListOf
    dsimp only [assocObj] at hAssocNh
    cases hFind : newObjsRevMap.find? (fun p => khIntEq p.1 nh) with
    | none =>
        rw [hFind] at hAssocNh
        simp only [Option.map_none, Option.getD_none] at hAssocNh ⊢
        have hRevNil : ((khfaDegDescs T c win nh).map (khauObjOfDesc B c T nh)).reverse = [] :=
          (congrArg Prod.snd hAssocNh).symm
        exact (List.reverse_eq_nil_iff.mp hRevNil).symm
    | some p =>
        rw [hFind] at hAssocNh
        simp only [Option.map_some, Option.getD_some] at hAssocNh ⊢
        have hRevEq : p.2.2 = ((khfaDegDescs T c win nh).map (khauObjOfDesc B c T nh)).reverse :=
          congrArg Prod.snd hAssocNh
        rw [hRevEq, List.reverse_reverse]
  have hGetObjMidSpec : ∀ (h : ℤ) (idx : ℕ),
      idx < (khGetObjs T h).length →
      getObjMid h idx < allMatchings.length ∧
      allMatchings.getD (getObjMid h idx) [] = ((khGetObjs T h).getD idx ([], 0)).1 ∧
      ∀ res : Bool, khmsGetSm T c (getObjMid h idx) res =
        khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res := by
    intro h idx hIdxLt
    obtain ⟨d, hdMem, rfl⟩ := hExistsDegOfIdx h idx hIdxLt
    have hMidOpt := hFullMid d.h idx ⟨d, hdMem, rfl⟩ hIdxLt
    have hGetMidEq : getObjMid d.h idx = khmsMIdxOf allMatchings ((khGetObjs T d.h).getD idx ([], 0)).1 := by
      dsimp only [getObjMid]
      rw [hMidOpt]
      rfl
    rw [hGetMidEq]
    have hObjsEq := hGetObjsMem d hdMem
    have hMemObj : (khGetObjs T d.h).getD idx ([], 0) ∈ d.objs := by
      rw [← hObjsEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
      exact List.getElem_mem hIdxLt
    have hInAll : ((khGetObjs T d.h).getD idx ([], 0)).1 ∈ allMatchings :=
      hMemAllMatchings d hdMem _ hMemObj
    obtain ⟨hLtAll, hGetDEq⟩ := hMIdxSpec _ hInAll
    refine ⟨hLtAll, hGetDEq, ?_⟩
    intro res
    rw [hGetSmEq _ res hLtAll, hGetDEq]
  have hFindNewIdxEq : ∀ (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ),
      findNewIdx h idx res bits = khfaFindIdx T c win h idx res bits := by
    intro h idx res bits
    have hIdxSpec := hFullIdx h idx res bits
    dsimp only at hIdxSpec
    rw [hPartFullEq] at hIdxSpec
    let nh := h + (if res then h1 else h0)
    let descs := khfaDegDescs T c win nh
    by_cases hAct : idx < (khGetObjs T h).length ∧ khfaInWin win nh = true ∧
        bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length)
    · obtain ⟨hIdxLt, hw, hBits⟩ := hAct
      have hEx : ∃ x ∈ T.degs, x.h = h := hExistsDegOfIdx h idx hIdxLt
      have hCondPos : (∃ x ∈ T.degs, x.h = h) ∧ idx < (khGetObjs T h).length ∧
          khfaInWin win nh = true ∧
          bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length) :=
        ⟨hEx, hIdxLt, hw, hBits⟩
      rw [if_pos hCondPos] at hIdxSpec
      rcases hIdxSpec with ⟨k, hkLt, hGet4, hGetDk⟩
      change khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits = _
      rw [hGet4]
      unfold khfaFindIdx
      change some k = (List.range descs.length).find? _
      cases hFindK : (List.range descs.length).find? (fun j =>
          match descs.getD j (false, 0, 0) with
          | (r, i, b) => (r == res) && Nat.beq i idx && Nat.beq b bits) with
      | none =>
          have hNoneK := (List.find?_eq_none.mp hFindK) k (List.mem_range.mpr hkLt)
          rw [hGetDk] at hNoneK
          simp at hNoneK
      | some j =>
          have hjLt : j < descs.length := List.mem_range.mp (List.mem_of_find?_eq_some hFindK)
          have hjPred := @List.find?_some _ (fun j =>
            match descs.getD j (false, 0, 0) with
            | (r, i, b) => (r == res) && Nat.beq i idx && Nat.beq b bits) _ _ hFindK
          dsimp only at hjPred
          rcases hDj : descs.getD j (false, 0, 0) with ⟨rj, ij, bj⟩
          rw [hDj] at hjPred
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at hjPred
          rcases hjPred with ⟨⟨hrj, hij⟩, hbj⟩
          subst rj; subst ij; subst bj
          have hElemJ : descs[j] = (res, idx, bits) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some] at hDj
            exact hDj
          have hElemK : descs[k] = (res, idx, bits) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt, Option.getD_some] at hGetDk
            exact hGetDk
          have hNodupD : descs.Nodup := hNodupDegDescs nh
          have hjk : j = k :=
            (List.Nodup.getElem_inj_iff hNodupD (i := j) (j := k) (hi := hjLt) (hj := hkLt)).mp
              (hElemJ.trans hElemK.symm)
          rw [hjk]
    · have hNotExAct : ¬((∃ x ∈ T.degs, x.h = h) ∧ idx < (khGetObjs T h).length ∧
          khfaInWin win nh = true ∧
          bits < (1 <<< (khSmoothCrossing B ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length)) :=
        fun ⟨_, hrst⟩ => hAct hrst
      rw [if_neg hNotExAct] at hIdxSpec
      change khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits = _
      rw [hIdxSpec]
      unfold khfaFindIdx
      symm
      rw [List.find?_eq_none]
      intro j hjMem
      have hjLt : j < descs.length := List.mem_range.mp hjMem
      intro hjPred
      rcases hDj : descs.getD j (false, 0, 0) with ⟨rj, ij, bj⟩
      rw [hDj] at hjPred
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at hjPred
      rcases hjPred with ⟨⟨hrj, hij⟩, hbj⟩
      subst rj; subst ij; subst bj
      have hMemD : (res, idx, bits) ∈ descs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some] at hDj
        rw [← hDj]
        exact List.getElem_mem hjLt
      dsimp only [descs] at hMemD
      unfold khfaDegDescs at hMemD
      cases hw : khfaInWin win nh with
      | false =>
          rw [hw] at hMemD; simp at hMemD
      | true =>
          rw [hw] at hMemD
          simp only [ite_true, khauDegDescs, List.mem_append] at hMemD
          have h0Def : (if c.2.2.2.2 then (0 : ℤ) else -1) = h0 := rfl
          rw [h0Def, ← hBlockPrefixFull, ← hBlockPrefixFull] at hMemD
          rcases hMemD with hMemT | hMemF
          · have hm := (hMemBlockPrefix _ _ true res idx bits).mp hMemT
            rcases hm with ⟨hResEq, hIdxLt, hBits⟩
            have hnhSub : (nh - h0) - 1 = h := by
              dsimp only [nh]
              rw [hResEq]
              simp only [ite_true, hH1Eq]
              omega
            rw [hnhSub] at hIdxLt hBits
            rw [← hResEq] at hBits
            exact hAct ⟨hIdxLt, hw, hBits⟩
          · have hm := (hMemBlockPrefix _ _ false res idx bits).mp hMemF
            rcases hm with ⟨hResEq, hIdxLt, hBits⟩
            have hnhSub : nh - h0 = h := by
              dsimp only [nh]
              rw [hResEq]
              simp only [Bool.false_eq_true, ite_false]
              omega
            rw [hnhSub] at hIdxLt hBits
            rw [← hResEq] at hBits
            exact hAct ⟨hIdxLt, hw, hBits⟩
  
  have hNonEmpList : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t → t ≠ .empty → khTrieToList t ≠ [] := by
    intro α t hCan hNe hNil
    apply hNe
    apply hTrieExt t .empty hCan hCanEmpty
    intro k
    cases hGet : khTrieGet t k with
    | none => rfl
    | some v =>
        have hMem : (k, v) ∈ khTrieToList t := (hToList t hCan).2 k v |>.mpr hGet
        rw [hNil] at hMem
        cases hMem
  have hNatBeqFalse : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
  have hRedWf : ∀ q : KhFrac, IsReducedPosFrac q → IsWfFrac q ∧ khFracIsZero q = false := by
    intro q ⟨h1q, h2q, _⟩
    refine ⟨h2q, ?_⟩
    unfold khFracIsZero
    rw [hNatBeqFalse]
    omega
  have hFracAddRed : ∀ a b : KhFrac,
      (khFracIsZero a = true ∨ IsReducedPosFrac a) →
      IsReducedPosFrac b →
      khFracIsZero (khFracAdd a b) = true ∨ IsReducedPosFrac (khFracAdd a b) := by
    intro a b ha hb
    rcases a with ⟨pa, na, da⟩
    rcases b with ⟨pb, nb, db⟩
    rcases hb with ⟨hnb, hdb, hgb⟩
    dsimp only at hnb hdb
    unfold khFracAdd
    by_cases hna0 : Nat.beq na 0 = true
    · simp only [hna0, ite_true]
      exact Or.inr ⟨hnb, hdb, hgb⟩
    · have hna0F : Nat.beq na 0 = false := Bool.eq_false_iff.mpr hna0
      have hnaPos : 1 ≤ na := by
        have : na ≠ 0 := (hNatBeqFalse na 0).mp hna0F
        omega
      have haRed : IsReducedPosFrac (pa, na, da) := by
        rcases ha with hz | hr
        · unfold khFracIsZero at hz
          dsimp only at hz
          rw [hna0F] at hz
          cases hz
        · exact hr
      have hdaPos : 1 ≤ da := haRed.2.1
      have hnb0F : Nat.beq nb 0 = false := (hNatBeqFalse nb 0).mpr (by omega)
      simp only [hna0F, hnb0F, Bool.false_eq_true, ite_false]
      have hBleFalse : ∀ x y : ℕ, Nat.ble x y = false → y < x := by
        intro x
        induction x with
        | zero => intro y h; cases h
        | succ x ih =>
            intro y h
            cases y with
            | zero => exact Nat.succ_pos x
            | succ y => exact Nat.succ_lt_succ (ih y h)
      have hSameSign : ∀ (p : Bool) (m1 m2 d : ℕ), 1 ≤ m1 → 1 ≤ d →
          khFracIsZero (khFracNormSigned p (m1 + m2) d) = true ∨
          IsReducedPosFrac (khFracNormSigned p (m1 + m2) d) :=
        fun p m1 m2 d hm1 hd => Or.inr (hNormRed p (m1 + m2) d (by omega) hd)
      have hOppSign : ∀ (p1 p2 : Bool) (m1 m2 d : ℕ), 1 ≤ m1 → 1 ≤ m2 → 1 ≤ d →
          (let x := if Nat.beq m1 m2 then khFracZero
             else if Nat.ble m2 m1 then khFracNormSigned p1 (m1 - m2) d
             else khFracNormSigned p2 (m2 - m1) d
           khFracIsZero x = true ∨ IsReducedPosFrac x) := by
        intro p1 p2 m1 m2 d hm1 hm2 hd
        dsimp only
        cases hEqM : Nat.beq m1 m2 with
        | true =>
            simp only [ite_true]
            exact Or.inl rfl
        | false =>
            have hNeM : m1 ≠ m2 := (hNatBeqFalse m1 m2).mp hEqM
            simp only [Bool.false_eq_true, ite_false]
            cases hBle : Nat.ble m2 m1 with
            | true =>
                have hLe : m2 ≤ m1 := Nat.le_of_ble_eq_true hBle
                simp only [ite_true]
                exact Or.inr (hNormRed p1 (m1 - m2) d (by omega) hd)
            | false =>
                have hLt : m1 < m2 := hBleFalse m2 m1 hBle
                simp only [Bool.false_eq_true, ite_false]
                exact Or.inr (hNormRed p2 (m2 - m1) d (by omega) hd)
      cases Nat.beq da db with
      | true =>
          cases pa <;> cases pb
          · exact hSameSign false na nb da hnaPos hdaPos
          · exact hOppSign false true na nb da hnaPos hnb hdaPos
          · exact hOppSign true false na nb da hnaPos hnb hdaPos
          · exact hSameSign true na nb da hnaPos hdaPos
      | false =>
          have hm1 : 1 ≤ na * db := Nat.mul_pos hnaPos hdb
          have hm2 : 1 ≤ nb * da := Nat.mul_pos hnb hdaPos
          have hd : 1 ≤ da * db := Nat.mul_pos hdaPos hdb
          cases pa <;> cases pb
          · exact hSameSign false (na * db) (nb * da) (da * db) hm1 hd
          · exact hOppSign false true (na * db) (nb * da) (da * db) hm1 hm2 hd
          · exact hOppSign true false (na * db) (nb * da) (da * db) hm1 hm2 hd
          · exact hSameSign true (na * db) (nb * da) (da * db) hm1 hd
  have hMulWtSpec : ∀ (scale : KhFrac) (wt : ℕ),
      IsReducedPosFrac scale →
      IsWfFrac (khFracMul scale (true, wt, 1)) ∧
      (khFracIsZero (khFracMul scale (true, wt, 1)) = true ∨
        IsReducedPosFrac (khFracMul scale (true, wt, 1))) ∧
      khFracToRat (khFracMul scale (true, wt, 1)) = khFracToRat scale * (wt : ℚ) := by
    intro scale wt hScale
    have hWfS : IsWfFrac scale := (hRedWf scale hScale).1
    obtain ⟨hWfM, hRatM⟩ := hFracMul scale (true, wt, 1) hWfS (hWfWt true wt)
    rw [hRatWt wt] at hRatM
    refine ⟨hWfM, ?_, hRatM⟩
    unfold khFracMul
    cases hZ : (Nat.beq scale.2.1 0 || Nat.beq wt 0) with
    | true =>
        simp only [ite_true]
        exact Or.inl rfl
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [Bool.or_eq_false_iff] at hZ
        have hWtNe : wt ≠ 0 := (hNatBeqFalse wt 0).mp hZ.2
        exact Or.inr (hNormRed _ _ _
          (Nat.mul_pos hScale.1 (Nat.pos_of_ne_zero hWtNe))
          (Nat.mul_pos hScale.2.1 Nat.zero_lt_one))
  let lenAt (nh : ℤ) : ℕ := (khfaDegDescs T c win nh).length
  let khfrEvalTrie3 (dTrie : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) (ns nt outM : ℕ) : ℚ :=
    match khTrieGet dTrie ns with
    | none => 0
    | some rTrie =>
        match khTrieGet rTrie nt with
        | none => 0
        | some cTrie => evalCobLc (khTrieToList cTrie) outM
  let KhfrValidDiffAcc (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) : Prop :=
    ∀ nh : ℤ,
      let dTrie := khmsGetDTrie acc nh
      IsCanonicalTrie3 dTrie ∧
      ∀ ns rTrie nt cTrie,
        khTrieGet dTrie ns = some rTrie →
        khTrieGet rTrie nt = some cTrie →
        ns < lenAt nh ∧
        nt < lenAt (nh + 1) ∧
        IsCanonicalCobLc (khTrieToList cTrie) ∧
        (∀ m v, khTrieGet cTrie m = some v → IsReducedPosFrac v)
  have hValidNil : KhfrValidDiffAcc [] := by
    intro nh
    refine ⟨⟨hCanEmpty, fun k1 t2 h => by simp [khmsGetDTrie, khTrieGet] at h⟩, ?_⟩
    intro ns rTrie nt cTrie h1 _
    simp [khmsGetDTrie, khTrieGet] at h1
  have hEvalNil : ∀ ns nt outM : ℕ, khfrEvalTrie3 .empty ns nt outM = 0 :=
    fun _ _ _ => rfl
  have hEvalTrie3Collapse : ∀ acc, KhfrValidDiffAcc acc →
      ∀ (nh : ℤ) (ns nt outM : ℕ),
      khfrEvalTrie3 (khmsGetDTrie acc nh) ns nt outM =
        khFracToRat ((khTrieGet ((khTrieGet ((khTrieGet (khmsGetDTrie acc nh) ns).getD .empty) nt).getD .empty) outM).getD khFracZero) := by
    intro acc hVal nh ns nt outM
    obtain ⟨hCan3, hSub⟩ := hVal nh
    dsimp only [khfrEvalTrie3]
    cases h1g : khTrieGet (khmsGetDTrie acc nh) ns with
    | none =>
        simp [khTrieGet, hRatZero]
    | some rTrie =>
        simp only [Option.getD_some]
        cases h2g : khTrieGet rTrie nt with
        | none =>
            simp [khTrieGet, hRatZero]
        | some cTrie =>
            simp only [Option.getD_some]
            have hCanR := (hCan3.2 ns rTrie h1g).1
            have hCanC := (hCanR.2 nt cTrie h2g).1
            have hRedC := (hSub ns rTrie nt cTrie h1g h2g).2.2.2
            have hWfCT : IsWfFracTrie cTrie :=
              ⟨hCanC, fun k v hkv => hRedWf v (hRedC k v hkv)⟩
            exact hEvalTrie cTrie hWfCT outM
  have hGetDTrieUpd : ∀ (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (nh : ℤ) (dTrie' : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) (z : ℤ),
      khmsGetDTrie ((nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)) z =
        if z = nh then dTrie' else khmsGetDTrie acc z := by
    intro acc nh dTrie' z
    by_cases hz : z = nh
    · subst hz
      simp [khmsGetDTrie, List.find?, hIntEqRefl]
    · have hne : nh ≠ z := fun h => hz h.symm
      simp only [hz, ite_false, khmsGetDTrie, List.find?, hIntEqFalse nh z hne]
      rw [hFindFilter acc (fun p => khIntEq p.1 z) (fun p => !khIntEq p.1 nh)]
      intro p hp
      have hpz : p.1 = z := (hIntEq p.1 z).mp hp
      rw [hpz, hIntEqFalse z nh hz]
      rfl
  have hAddSingleEdge : ∀ acc (nh : ℤ) (ns nt outM : ℕ) (val : KhFrac),
      KhfrValidDiffAcc acc →
      ns < lenAt nh →
      nt < lenAt (nh + 1) →
      IsWfFrac val →
      (khFracIsZero val = true ∨ IsReducedPosFrac val) →
      let acc' := khmsAddSingleEdge acc nh ns nt outM val
      KhfrValidDiffAcc acc' ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie acc' nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie acc nh') ns' nt' m' +
            (if nh' = nh ∧ ns' = ns ∧ nt' = nt ∧ m' = outM then khFracToRat val else 0) := by
    intro acc nh ns nt outM val hValAcc hNsLt hNtLt hWfVal hRedOrZ
    unfold khmsAddSingleEdge
    cases hZVal : khFracIsZero val with
    | true =>
        simp only [ite_true]
        have hValQ0 : khFracToRat val = 0 := (hIsZeroQ val hWfVal).mp hZVal
        refine ⟨hValAcc, ?_⟩
        intro nh' ns' nt' m'
        rw [hValQ0, ite_self, add_zero]
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hValRed : IsReducedPosFrac val := by
          rcases hRedOrZ with hz | hr
          · rw [hZVal] at hz; cases hz
          · exact hr
        set dTrie := khmsGetDTrie acc nh
        set rTrie := (khTrieGet dTrie ns).getD .empty
        set cTrie := (khTrieGet rTrie nt).getD .empty
        set cur := (khTrieGet cTrie outM).getD khFracZero
        set nv := khFracAdd cur val
        set cTrie' := if khFracIsZero nv then khTrieSet cTrie outM none else khTrieSet cTrie outM (some nv)
        set rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
        set dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
        set acc' := (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)
        obtain ⟨hCan3D, hSubD⟩ := hValAcc nh
        have hCan2R : IsCanonicalTrie2 rTrie := by
          dsimp only [rTrie]
          cases hg : khTrieGet dTrie ns with
          | none => exact hCanEmpty2
          | some rt => exact (hCan3D.2 ns rt hg).1
        have hCanC : IsCanonicalTrie cTrie := by
          dsimp only [cTrie]
          cases hg : khTrieGet rTrie nt with
          | none => exact hCanEmpty
          | some ct => exact (hCan2R.2 nt ct hg).1
        have hRedC : ∀ m v, khTrieGet cTrie m = some v → IsReducedPosFrac v := by
          intro m v hmv
          dsimp only [cTrie] at hmv
          cases hg1 : khTrieGet dTrie ns with
          | none =>
              dsimp only [rTrie] at hmv
              rw [hg1] at hmv
              simp [khTrieGet] at hmv
          | some rt =>
              dsimp only [rTrie] at hmv
              rw [hg1] at hmv
              simp only [Option.getD_some] at hmv
              cases hg2 : khTrieGet rt nt with
              | none =>
                  rw [hg2] at hmv
                  simp [khTrieGet] at hmv
              | some ct =>
                  rw [hg2] at hmv
                  simp only [Option.getD_some] at hmv
                  exact (hSubD ns rt nt ct hg1 hg2).2.2.2 m v hmv
        have hCurSpec : IsWfFrac cur ∧ (khFracIsZero cur = true ∨ IsReducedPosFrac cur) := by
          dsimp only [cur]
          cases hgc : khTrieGet cTrie outM with
          | none => exact ⟨hWfZero, Or.inl rfl⟩
          | some v =>
              have hr := hRedC outM v hgc
              exact ⟨(hRedWf v hr).1, Or.inr hr⟩
        obtain ⟨hWfNv, hRatNv⟩ := hFracAdd cur val hCurSpec.1 hWfVal
        have hRedNv : khFracIsZero nv = true ∨ IsReducedPosFrac nv :=
          hFracAddRed cur val hCurSpec.2 hValRed
        have hCanC' : IsCanonicalTrie cTrie' := by
          dsimp only [cTrie']
          cases khFracIsZero nv with
          | true => exact hCanSet cTrie outM none hCanC
          | false => exact hCanSet cTrie outM (some nv) hCanC
        have hRedC' : ∀ m v, khTrieGet cTrie' m = some v → IsReducedPosFrac v := by
          intro m v hmv
          dsimp only [cTrie'] at hmv
          cases hznv : khFracIsZero nv with
          | true =>
              rw [hznv] at hmv
              simp only [ite_true, hGetSet] at hmv
              by_cases hm : m = outM
              · simp [hm] at hmv
              · simp only [hm, ite_false] at hmv
                exact hRedC m v hmv
          | false =>
              rw [hznv] at hmv
              simp only [Bool.false_eq_true, ite_false, hGetSet] at hmv
              by_cases hm : m = outM
              · simp only [hm, ite_true, Option.some.injEq] at hmv
                subst hmv
                rcases hRedNv with hz | hr
                · rw [hznv] at hz; cases hz
                · exact hr
              · simp only [hm, ite_false] at hmv
                exact hRedC m v hmv
        have hCan2R' : IsCanonicalTrie2 rTrie' := by
          refine ⟨hCanSet rTrie nt _ hCan2R.1, ?_⟩
          intro nt' ct' hget
          dsimp only [rTrie'] at hget
          rw [hGetSet] at hget
          by_cases hnt : nt' = nt
          · subst hnt
            simp only [ite_true] at hget
            cases hEmpC : khTrieIsEmpty cTrie' with
            | true => rw [hEmpC] at hget; simp at hget
            | false =>
                rw [hEmpC] at hget
                simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hget
                subst hget
                refine ⟨hCanC', ?_⟩
                intro hEqE
                have := (hCanIsEmpty cTrie' hCanC').mpr hEqE
                rw [hEmpC] at this; cases this
          · simp only [hnt, ite_false] at hget
            exact hCan2R.2 nt' ct' hget
        have hCan3D' : IsCanonicalTrie3 dTrie' := by
          refine ⟨hCanSet dTrie ns _ hCan3D.1, ?_⟩
          intro ns' rt' hget
          dsimp only [dTrie'] at hget
          rw [hGetSet] at hget
          by_cases hns : ns' = ns
          · subst hns
            simp only [ite_true] at hget
            cases hEmpR : khTrieIsEmpty rTrie' with
            | true => rw [hEmpR] at hget; simp at hget
            | false =>
                rw [hEmpR] at hget
                simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hget
                subst hget
                refine ⟨hCan2R', ?_⟩
                intro hEqE
                have := (hCanIsEmpty rTrie' hCan2R'.1).mpr hEqE
                rw [hEmpR] at this; cases this
          · simp only [hns, ite_false] at hget
            exact hCan3D.2 ns' rt' hget
        have hValAcc' : KhfrValidDiffAcc acc' := by
          intro nh'
          rw [hGetDTrieUpd acc nh dTrie' nh']
          by_cases hnh : nh' = nh
          · subst hnh
            simp only [ite_true]
            refine ⟨hCan3D', ?_⟩
            intro ns' rt' nt' ct' hg1 hg2
            dsimp only [dTrie'] at hg1
            rw [hGetSet] at hg1
            by_cases hns : ns' = ns
            · subst hns
              simp only [ite_true] at hg1
              cases hEmpR : khTrieIsEmpty rTrie' with
              | true => rw [hEmpR] at hg1; simp at hg1
              | false =>
                  rw [hEmpR] at hg1
                  simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hg1
                  subst hg1
                  dsimp only [rTrie'] at hg2
                  rw [hGetSet] at hg2
                  by_cases hnt : nt' = nt
                  · subst hnt
                    simp only [ite_true] at hg2
                    cases hEmpC : khTrieIsEmpty cTrie' with
                    | true => rw [hEmpC] at hg2; simp at hg2
                    | false =>
                        rw [hEmpC] at hg2
                        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hg2
                        subst hg2
                        have hNeC' : cTrie' ≠ .empty := by
                          intro hEqE
                          have := (hCanIsEmpty cTrie' hCanC').mpr hEqE
                          rw [hEmpC] at this; cases this
                        exact ⟨hNsLt, hNtLt, ⟨hNonEmpList cTrie' hCanC' hNeC', ⟨cTrie', hCanC', hRedC', rfl⟩⟩, hRedC'⟩
                  · simp only [hnt, ite_false] at hg2
                    dsimp only [rTrie] at hg2
                    cases hg1Old : khTrieGet dTrie ns' with
                    | none =>
                        rw [hg1Old] at hg2
                        simp [khTrieGet] at hg2
                    | some rtOld =>
                        rw [hg1Old] at hg2
                        simp only [Option.getD_some] at hg2
                        exact hSubD ns' rtOld nt' ct' hg1Old hg2
            · simp only [hns, ite_false] at hg1
              exact hSubD ns' rt' nt' ct' hg1 hg2
          · simp only [hnh, ite_false]
            exact hValAcc nh'
        refine ⟨hValAcc', ?_⟩
        
        have hGetDR' : ∀ ns' : ℕ, (khTrieGet dTrie' ns').getD .empty =
            if ns' = ns then rTrie' else (khTrieGet dTrie ns').getD .empty := by
          intro ns'
          dsimp only [dTrie']
          rw [hGetSet]
          by_cases hns : ns' = ns
          · subst hns
            simp only [ite_true]
            cases hEmpR : khTrieIsEmpty rTrie' with
            | true =>
                simp only [ite_true, Option.getD_none]
                exact ((hCanIsEmpty rTrie' hCan2R'.1).mp hEmpR).symm
            | false => simp
          · simp [hns]
        have hGetDC' : ∀ nt' : ℕ, (khTrieGet rTrie' nt').getD .empty =
            if nt' = nt then cTrie' else (khTrieGet rTrie nt').getD .empty := by
          intro nt'
          dsimp only [rTrie']
          rw [hGetSet]
          by_cases hnt : nt' = nt
          · subst hnt
            simp only [ite_true]
            cases hEmpC : khTrieIsEmpty cTrie' with
            | true =>
                simp only [ite_true, Option.getD_none]
                exact ((hCanIsEmpty cTrie' hCanC').mp hEmpC).symm
            | false => simp
          · simp [hnt]
        have hRatC' : ∀ m' : ℕ, khFracToRat ((khTrieGet cTrie' m').getD khFracZero) =
            khFracToRat ((khTrieGet cTrie m').getD khFracZero) +
              (if m' = outM then khFracToRat val else 0) := by
          intro m'
          dsimp only [cTrie']
          by_cases hm : m' = outM
          · subst hm
            simp only [ite_true]
            cases hznv : khFracIsZero nv with
            | true =>
                have hNvQ0 : khFracToRat nv = 0 := (hIsZeroQ nv hWfNv).mp hznv
                simp only [ite_true, hGetSet, Option.getD_none, hRatZero]
                linarith
            | false =>
                simp only [Bool.false_eq_true, ite_false, hGetSet, ite_true, Option.getD_some]
                exact hRatNv
          · simp only [hm, ite_false, add_zero]
            cases khFracIsZero nv <;> simp [hGetSet, hm]
        intro nh' ns' nt' m'
        change khfrEvalTrie3 (khmsGetDTrie acc' nh') ns' nt' m' = _
        rw [hEvalTrie3Collapse acc' hValAcc' nh' ns' nt' m',
            hEvalTrie3Collapse acc hValAcc nh' ns' nt' m',
            hGetDTrieUpd acc nh dTrie' nh']
        by_cases hnh : nh' = nh
        · subst hnh
          simp only [ite_true, true_and, hGetDR']
          by_cases hns : ns' = ns
          · subst hns
            simp only [ite_true, true_and, hGetDC']
            by_cases hnt : nt' = nt
            · subst hnt
              simp only [ite_true, true_and]
              exact hRatC' m'
            · simp only [hnt, ite_false, false_and, add_zero]
              rfl
          · dsimp only [dTrie]
            simp only [hns, ite_false, false_and, add_zero]
        · simp only [hnh, ite_false, false_and, add_zero]
  
  have hFindIdxLt : ∀ (h : ℤ) (idx : ℕ) (res : Bool) (b k : ℕ),
      khfaFindIdx T c win h idx res b = some k →
      k < lenAt (h + if res then h1 else h0) := by
    intro h idx res b k hFind
    unfold khfaFindIdx at hFind
    exact List.mem_range.mp (List.mem_of_find?_eq_some hFind)
  have hQuadsFold : ∀ (quads : List (ℕ × ℕ × ℕ × ℕ)) (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (nh0 h_s : ℤ) (sIdx : ℕ) (res0 : Bool) (h_t : ℤ) (tIdx : ℕ) (res1 : Bool) (scale : KhFrac),
      KhfrValidDiffAcc acc0 →
      h_s + (if res0 then h1 else h0) = nh0 →
      h_t + (if res1 then h1 else h0) = nh0 + 1 →
      IsReducedPosFrac scale →
      let accOut := quads.foldl (fun accQ (b0, b1, outM, wt) =>
        match findNewIdx h_s sIdx res0 b0, findNewIdx h_t tIdx res1 b1 with
        | some ns, some nt =>
            khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul scale (true, wt, 1))
        | _, _ => accQ) acc0
      KhfrValidDiffAcc accOut ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie accOut nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie acc0 nh') ns' nt' m' +
            if nh' = nh0 then
              (quads.map (fun (b0, b1, m, wt) =>
                if khfaFindIdx T c win h_s sIdx res0 b0 == some ns' &&
                   khfaFindIdx T c win h_t tIdx res1 b1 == some nt' &&
                   Nat.beq m m' then
                  khFracToRat scale * (wt : ℚ)
                else 0)).sum
            else 0 := by
    intro quads
    induction quads with
    | nil =>
        intro acc0 nh0 h_s sIdx res0 h_t tIdx res1 scale hVal _ _ _
        refine ⟨hVal, ?_⟩
        intro nh' ns' nt' m'
        simp
    | cons qd tl ih =>
        intro acc0 nh0 h_s sIdx res0 h_t tIdx res1 scale hVal hEqS hEqT hRedS
        rcases qd with ⟨b0, b1, outM, wt⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [hFindNewIdxEq h_s sIdx res0 b0, hFindNewIdxEq h_t tIdx res1 b1]
        cases hFs : khfaFindIdx T c win h_s sIdx res0 b0 with
        | none =>
            obtain ⟨hValOut, hEvalOut⟩ := ih acc0 nh0 h_s sIdx res0 h_t tIdx res1 scale hVal hEqS hEqT hRedS
            refine ⟨hValOut, ?_⟩
            intro nh' ns' nt' m'
            rw [hEvalOut]
            simp
        | some ns =>
            cases hFt : khfaFindIdx T c win h_t tIdx res1 b1 with
            | none =>
                obtain ⟨hValOut, hEvalOut⟩ := ih acc0 nh0 h_s sIdx res0 h_t tIdx res1 scale hVal hEqS hEqT hRedS
                refine ⟨hValOut, ?_⟩
                intro nh' ns' nt' m'
                rw [hEvalOut]
                simp
            | some nt =>
                have hNsLt : ns < lenAt nh0 := hEqS ▸ hFindIdxLt h_s sIdx res0 b0 ns hFs
                have hNtLt : nt < lenAt (nh0 + 1) := hEqT ▸ hFindIdxLt h_t tIdx res1 b1 nt hFt
                obtain ⟨hWfMul, hRedMul, hRatMul⟩ := hMulWtSpec scale wt hRedS
                obtain ⟨hVal1, hEval1⟩ :=
                  hAddSingleEdge acc0 nh0 ns nt outM (khFracMul scale (true, wt, 1)) hVal hNsLt hNtLt hWfMul hRedMul
                obtain ⟨hValOut, hEvalOut⟩ :=
                  ih _ nh0 h_s sIdx res0 h_t tIdx res1 scale hVal1 hEqS hEqT hRedS
                refine ⟨hValOut, ?_⟩
                intro nh' ns' nt' m'
                rw [hEvalOut, hEval1, hRatMul]
                by_cases hnh : nh' = nh0
                · subst hnh
                  simp only [ite_true, true_and]
                  by_cases hc : ns' = ns ∧ nt' = nt ∧ m' = outM
                  · rcases hc with ⟨rfl, rfl, rfl⟩
                    simp only [and_self, ite_true, beq_self_eq_true, Nat.beq_refl, Bool.and_self]
                    ring
                  · have hcB : ((some ns == some ns' && some nt == some nt') && Nat.beq outM m') = false := by
                      rw [Bool.eq_false_iff]
                      intro hb
                      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Nat.beq_eq] at hb
                      exact hc ⟨hb.1.1.symm, hb.1.2.symm, hb.2.symm⟩
                    rw [if_neg hc, hcB]
                    simp only [Bool.false_eq_true, ite_false]
                    ring
                · simp [hnh]
  
  let WfHdCache (hdC : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))))) : Prop :=
    ∀ mid0 mid1 rk mF qds,
      khTrieGet4 hdC mid0 mid1 rk mF = some qds →
      let res := Nat.beq rk 1
      let M0 := allMatchings.getD mid0 []
      let M1 := allMatchings.getD mid1 []
      let sm0 := khmsGetSm T c mid0 res
      let sm1 := khmsGetSm T c mid1 res
      qds = khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
        (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
  have hWfHdEmpty : WfHdCache .empty := by
    intro mid0 mid1 rk mF qds h
    simp [khTrieGet4, khTrieGet2, khTrieGet] at h
  have hLcFold : ∀ (lc : KhCobLinComb) (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (hdC0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))))
      (h : ℤ) (sIdx tIdx : ℕ) (res : Bool),
      KhfrValidDiffAcc acc0 →
      WfHdCache hdC0 →
      sIdx < (khGetObjs T h).length →
      tIdx < (khGetObjs T (h + 1)).length →
      (∀ p ∈ lc, IsReducedPosFrac p.2) →
      let dh := if res then h1 else h0
      let nh0 := h + dh
      let mid0 := getObjMid h sIdx
      let mid1 := getObjMid (h + 1) tIdx
      let M0 := allMatchings.getD mid0 []
      let M1 := allMatchings.getD mid1 []
      let sm0 := khmsGetSm T c mid0 res
      let sm1 := khmsGetSm T c mid1 res
      let resKey := if res then 1 else 0
      let out := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
        let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
          | some qds => (qds, hdC4)
          | none =>
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res
              (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
        let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
          | some ns, some nt =>
              khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
          | _, _ => accQ) acc4
        (acc5, hdC5)) (acc0, hdC0)
      KhfrValidDiffAcc out.1 ∧ WfHdCache out.2 ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie out.1 nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie acc0 nh') ns' nt' m' +
            if nh' = nh0 then
              khfaHorizEdgeContribQ T c win res h sIdx tIdx lc ns' nt' m'
            else 0 := by
    intro lc
    induction lc with
    | nil =>
        intro acc0 hdC0 h sIdx tIdx res hVal hHd _ _ _
        refine ⟨hVal, hHd, ?_⟩
        intro nh' ns' nt' m'
        unfold khfaHorizEdgeContribQ
        simp
    | cons entry rest ih =>
        intro acc0 hdC0 h sIdx tIdx res hVal hHd hSLt hTLt hLcRed
        rcases entry with ⟨mF, coeff⟩
        have hCoeffRed : IsReducedPosFrac coeff := hLcRed (mF, coeff) (List.mem_cons.mpr (Or.inl rfl))
        have hRestRed : ∀ p ∈ rest, IsReducedPosFrac p.2 :=
          fun p hp => hLcRed p (List.mem_cons_of_mem _ hp)
        obtain ⟨_, hM0Eq, hSm0Eq⟩ := hGetObjMidSpec h sIdx hSLt
        obtain ⟨_, hM1Eq, hSm1Eq⟩ := hGetObjMidSpec (h + 1) tIdx hTLt
        set dh := if res then h1 else h0
        set nh0 := h + dh
        set mid0 := getObjMid h sIdx
        set mid1 := getObjMid (h + 1) tIdx
        set M0 := allMatchings.getD mid0 []
        set M1 := allMatchings.getD mid1 []
        set sm0 := khmsGetSm T c mid0 res
        set sm1 := khmsGetSm T c mid1 res
        set resKey := if res then 1 else 0
        set qdsExp := khHorizDeloopAllBits B (khCyclesOfMatchings M0 M1)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 mF res res
        have hRkBeq : Nat.beq resKey 1 = res := by cases res <;> decide
        have hCacheStep :
            let stepC := match khTrieGet4 hdC0 mid0 mid1 resKey mF with
              | some qds => (qds, hdC0)
              | none => (qdsExp, khTrieSet4 hdC0 mid0 mid1 resKey mF (some qdsExp))
            stepC.1 = qdsExp ∧ WfHdCache stepC.2 := by
          cases hg4 : khTrieGet4 hdC0 mid0 mid1 resKey mF with
          | some qds =>
              have hEqQ := hHd mid0 mid1 resKey mF qds hg4
              dsimp only at hEqQ
              rw [hRkBeq] at hEqQ
              exact ⟨hEqQ, hHd⟩
          | none =>
              refine ⟨rfl, ?_⟩
              intro m0' m1' rk' mF' qds' hg'
              rw [hGetSet4] at hg'
              by_cases hc4 : m0' = mid0 ∧ m1' = mid1 ∧ rk' = resKey ∧ mF' = mF
              · rcases hc4 with ⟨rfl, rfl, rfl, rfl⟩
                simp only [and_self, ite_true, Option.some.injEq] at hg'
                subst hg'
                dsimp only
                rw [hRkBeq]
              · simp only [hc4, ite_false] at hg'
                exact hHd m0' m1' rk' mF' qds' hg'
        simp only [List.foldl_cons]
        set stepC := match khTrieGet4 hdC0 mid0 mid1 resKey mF with
          | some qds => (qds, hdC0)
          | none => (qdsExp, khTrieSet4 hdC0 mid0 mid1 resKey mF (some qdsExp))
        have hEqT : (h + 1) + dh = nh0 + 1 := by dsimp only [nh0]; omega
        obtain ⟨hVal1, hEval1⟩ :=
          hQuadsFold stepC.1 acc0 nh0 h sIdx res (h + 1) tIdx res coeff hVal rfl hEqT hCoeffRed
        obtain ⟨hValOut, hHdOut, hEvalOut⟩ :=
          ih _ stepC.2 h sIdx tIdx res hVal1 hCacheStep.2 hSLt hTLt hRestRed
        refine ⟨hValOut, hHdOut, ?_⟩
        intro nh' ns' nt' m'
        rw [hEvalOut, hEval1, hCacheStep.1]
        dsimp only [nh0, dh]
        by_cases hnh : nh' = h + (if res = true then h1 else h0)
        · rw [if_pos hnh, if_pos hnh, if_pos hnh]
          unfold khfaHorizEdgeContribQ
          simp only [List.map_cons, List.sum_cons]
          have hQdsMatch : qdsExp = khHorizDeloopAllBits T.frontier
              (khCyclesOfMatchings ((khGetObjs T h).getD sIdx ([], 0)).1
                ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1)
              (khCyclesOfMatchings
                (khSmoothCrossing T.frontier ((khGetObjs T h).getD sIdx ([], 0)).1 c res).mNew
                (khSmoothCrossing T.frontier ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1 c res).mNew)
              (khSmoothCrossing T.frontier ((khGetObjs T h).getD sIdx ([], 0)).1 c res)
              (khSmoothCrossing T.frontier ((khGetObjs T (h + 1)).getD tIdx ([], 0)).1 c res)
              mF res res := by
            dsimp only [qdsExp, sm0, sm1, B]
            rw [hM0Eq, hM1Eq, hSm0Eq res, hSm1Eq res]
          rw [hQdsMatch]
          ring
        · rw [if_neg hnh, if_neg hnh, if_neg hnh]
          ring
  have hDiffEdgesFold : ∀ (edges : List ((ℕ × ℕ) × KhCobLinComb))
      (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (hdC0 : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))))
      (h : ℤ),
      KhfrValidDiffAcc acc0 →
      WfHdCache hdC0 →
      (∀ e ∈ edges,
        e.1.1 < (khGetObjs T h).length ∧
        e.1.2 < (khGetObjs T (h + 1)).length ∧
        IsCanonicalCobLc e.2) →
      let out := edges.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
        let mid0 := getObjMid h sIdx
        let mid1 := getObjMid (h + 1) tIdx
        let M0 := allMatchings.getD mid0 []
        let M1 := allMatchings.getD mid1 []
        [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
          let nh0 := h + dh
          let resKey := if res then 1 else 0
          let sm0 := khmsGetSm T c mid0 res
          let sm1 := khmsGetSm T c mid1 res
          lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
            let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
              | some qds => (qds, hdC4)
              | none =>
                  let c01 := khCyclesOfMatchings M0 M1
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res
                  (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
            let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc4
            (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc0, hdC0)
      KhfrValidDiffAcc out.1 ∧ WfHdCache out.2 ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie out.1 nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie acc0 nh') ns' nt' m' +
            (if nh' = h + h0 then
               (edges.map (fun ((sIdx, tIdx), lc) =>
                 khfaHorizEdgeContribQ T c win false h sIdx tIdx lc ns' nt' m')).sum
             else 0) +
            (if nh' = h + h1 then
               (edges.map (fun ((sIdx, tIdx), lc) =>
                 khfaHorizEdgeContribQ T c win true h sIdx tIdx lc ns' nt' m')).sum
             else 0) := by
    intro edges
    induction edges with
    | nil =>
        intro acc0 hdC0 h hVal hHd _
        refine ⟨hVal, hHd, ?_⟩
        intro nh' ns' nt' m'
        simp
    | cons edge rest ih =>
        intro acc0 hdC0 h hVal hHd hEdgesWf
        rcases edge with ⟨⟨sIdx, tIdx⟩, lc⟩
        obtain ⟨hSLt, hTLt, hCanLc⟩ := hEdgesWf ((sIdx, tIdx), lc) (List.mem_cons.mpr (Or.inl rfl))
        dsimp only at hSLt hTLt hCanLc
        rcases hCanLc with ⟨_, tr, hCanTr, hRedTr, hLcEq⟩
        have hLcRed : ∀ p ∈ lc, IsReducedPosFrac p.2 := by
          intro p hp
          rw [hLcEq] at hp
          exact hRedTr p.1 p.2 ((hToList tr hCanTr).2 p.1 p.2 |>.mp hp)
        let stF := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
          let (quads, hdC5) := match khTrieGet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) (if false then 1 else 0) mF with
            | some qds => (qds, hdC4)
            | none =>
                let c01 := khCyclesOfMatchings (allMatchings.getD (getObjMid h sIdx) []) (allMatchings.getD (getObjMid (h + 1) tIdx) [])
                let cOut := khCyclesOfMatchings (khmsGetSm T c (getObjMid h sIdx) false).mNew (khmsGetSm T c (getObjMid (h + 1) tIdx) false).mNew
                let qds := khHorizDeloopAllBits B c01 cOut (khmsGetSm T c (getObjMid h sIdx) false) (khmsGetSm T c (getObjMid (h + 1) tIdx) false) mF false false
                (qds, khTrieSet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) (if false then 1 else 0) mF (some qds))
          let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx false b0, findNewIdx (h + 1) tIdx false b1 with
            | some ns, some nt =>
                khmsAddSingleEdge accQ (h + if false then h1 else h0) ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          (acc5, hdC5)) (acc0, hdC0)
        let stT := lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
          let (quads, hdC5) := match khTrieGet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) (if true then 1 else 0) mF with
            | some qds => (qds, hdC4)
            | none =>
                let c01 := khCyclesOfMatchings (allMatchings.getD (getObjMid h sIdx) []) (allMatchings.getD (getObjMid (h + 1) tIdx) [])
                let cOut := khCyclesOfMatchings (khmsGetSm T c (getObjMid h sIdx) true).mNew (khmsGetSm T c (getObjMid (h + 1) tIdx) true).mNew
                let qds := khHorizDeloopAllBits B c01 cOut (khmsGetSm T c (getObjMid h sIdx) true) (khmsGetSm T c (getObjMid (h + 1) tIdx) true) mF true true
                (qds, khTrieSet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) (if true then 1 else 0) mF (some qds))
          let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx true b0, findNewIdx (h + 1) tIdx true b1 with
            | some ns, some nt =>
                khmsAddSingleEdge accQ (h + if true then h1 else h0) ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          (acc5, hdC5)) (stF.1, stF.2)
        obtain ⟨hValF, hHdF, hEvalF⟩ := hLcFold lc acc0 hdC0 h sIdx tIdx false hVal hHd hSLt hTLt hLcRed
        obtain ⟨hValT, hHdT, hEvalT⟩ := hLcFold lc stF.1 stF.2 h sIdx tIdx true hValF hHdF hSLt hTLt hLcRed
        obtain ⟨hValOut, hHdOut, hEvalOut⟩ :=
          ih stT.1 stT.2 h hValT hHdT (fun e he => hEdgesWf e (List.mem_cons_of_mem _ he))
        dsimp only
        rw [List.foldl_cons]
        have hStTEq : [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
          let nh0 := h + dh
          let resKey := if res then 1 else 0
          let sm0 := khmsGetSm T c (getObjMid h sIdx) res
          let sm1 := khmsGetSm T c (getObjMid (h + 1) tIdx) res
          lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
            let (quads, hdC5) := match khTrieGet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) resKey mF with
              | some qds => (qds, hdC4)
              | none =>
                  let c01 := khCyclesOfMatchings (allMatchings.getD (getObjMid h sIdx) []) (allMatchings.getD (getObjMid (h + 1) tIdx) [])
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res
                  (qds, khTrieSet4 hdC4 (getObjMid h sIdx) (getObjMid (h + 1) tIdx) resKey mF (some qds))
            let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc4
            (acc5, hdC5)) (acc3, hdC3)) (acc0, hdC0) = (stT.1, stT.2) := rfl
        rw [hStTEq]
        refine ⟨hValOut, hHdOut, ?_⟩
        intro nh' ns' nt' m'
        rw [hEvalOut, hEvalT, hEvalF]
        simp only [Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons]
        by_cases h0c : nh' = h + h0 <;> by_cases h1c : nh' = h + h1
        · repeat rw [if_pos h0c]
          repeat rw [if_pos h1c]
          ring
        · repeat rw [if_pos h0c]
          repeat rw [if_neg h1c]
          ring
        · repeat rw [if_neg h0c]
          repeat rw [if_pos h1c]
          ring
        · repeat rw [if_neg h0c]
          repeat rw [if_neg h1c]
          ring
  have hDiff1Prefix : ∀ (ds : List KhTangleDeg),
      (∀ x ∈ ds, x ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let st := ds.foldl (khmsStepDiff1Deg T c h0 h1 getObjMid findNewIdx) ([], .empty)
      KhfrValidDiffAcc st.1 ∧ WfHdCache st.2 ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie st.1 nh') ns' nt' m' =
          (@ite _ (∃ x ∈ ds, x.h = nh' - h0) (Classical.propDecidable _)
             (khfaHorizDegQ T c win false (nh' - h0) ns' nt' m') 0) +
          (@ite _ (∃ x ∈ ds, x.h = nh' - h1) (Classical.propDecidable _)
             (khfaHorizDegQ T c win true (nh' - h1) ns' nt' m') 0) := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨hValidNil, hWfHdEmpty, ?_⟩
        intro nh' ns' nt' m'
        have h0n : ¬∃ x ∈ ([] : List KhTangleDeg), x.h = nh' - h0 := by simp
        have h1n : ¬∃ x ∈ ([] : List KhTangleDeg), x.h = nh' - h1 := by simp
        rw [if_neg h0n, if_neg h1n]
        simp [khmsGetDTrie, hEvalNil]
    | append_singleton ds d ih =>
        intro hSub hPw
        have hSubDs : ∀ x ∈ ds, x ∈ T.degs := fun x hx => hSub x (List.mem_append_left _ hx)
        have hdInT : d ∈ T.degs := hSub d (List.mem_append_right _ (List.mem_singleton_self d))
        rw [List.pairwise_append] at hPw
        rcases hPw with ⟨hPwDs, _, hLtD⟩
        have hAllLt : ∀ x ∈ ds, x.h < d.h := fun x hx => hLtD x hx d (List.mem_singleton_self d)
        obtain ⟨ihVal, ihHd, ihEval⟩ := ih hSubDs hPwDs
        dsimp only
        rw [List.foldl_append, hFoldSing]
        set prev := ds.foldl (khmsStepDiff1Deg T c h0 h1 getObjMid findNewIdx) ([], .empty)
        have hObjsD : khGetObjs T d.h = d.objs := hGetObjsMem d hdInT
        have hDiffD : khGetDiff T d.h = d.diff := hGetDiffMem d hdInT
        have hEdgesWfD : ∀ e ∈ d.diff,
            e.1.1 < (khGetObjs T d.h).length ∧
            e.1.2 < (khGetObjs T (d.h + 1)).length ∧
            IsCanonicalCobLc e.2 := by
          intro e he
          rw [hObjsD]
          exact (hDiffWfT d hdInT).2 e he
        obtain ⟨hValOut, hHdOut, hEvalStep⟩ := hDiffEdgesFold d.diff prev.1 prev.2 d.h ihVal ihHd hEdgesWfD
        refine ⟨hValOut, hHdOut, ?_⟩
        intro nh' ns' nt' m'
        refine (hEvalStep nh' ns' nt' m').trans ?_
        rw [ihEval]
        have hNoD : ¬∃ x ∈ ds, x.h = d.h := by
          rintro ⟨x, hx, he⟩
          exact absurd he (ne_of_lt (hAllLt x hx))
        
        have hComp0 :
            (@ite _ (∃ x ∈ ds, x.h = nh' - h0) (Classical.propDecidable _)
               (khfaHorizDegQ T c win false (nh' - h0) ns' nt' m') 0) +
            (if nh' = d.h + h0 then
               (d.diff.map (fun ((sIdx, tIdx), lc) =>
                 khfaHorizEdgeContribQ T c win false d.h sIdx tIdx lc ns' nt' m')).sum else 0) =
            (@ite _ (∃ x ∈ ds ++ [d], x.h = nh' - h0) (Classical.propDecidable _)
               (khfaHorizDegQ T c win false (nh' - h0) ns' nt' m') 0) := by
          by_cases hc0 : nh' = d.h + h0
          · subst hc0
            have hSub0 : d.h + h0 - h0 = d.h := by omega
            have hExNew : ∃ x ∈ ds ++ [d], x.h = d.h + h0 - h0 :=
              ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub0.symm⟩
            have hExOld : ¬∃ x ∈ ds, x.h = d.h + h0 - h0 := by rw [hSub0]; exact hNoD
            rw [if_neg hExOld, if_pos rfl, if_pos hExNew, zero_add]
            unfold khfaHorizDegQ
            rw [hSub0, hDiffD]
          · rw [if_neg hc0, add_zero]
            have hSame0 : (∃ x ∈ ds ++ [d], x.h = nh' - h0) ↔ (∃ x ∈ ds, x.h = nh' - h0) := by
              constructor
              · rintro ⟨x, hx, he⟩
                rcases List.mem_append.mp hx with hxDs | hxS
                · exact ⟨x, hxDs, he⟩
                · rw [List.mem_singleton] at hxS; subst hxS; omega
              · rintro ⟨x, hx, he⟩; exact ⟨x, List.mem_append_left _ hx, he⟩
            by_cases he0 : ∃ x ∈ ds, x.h = nh' - h0
            · rw [if_pos he0, if_pos (hSame0.mpr he0)]
            · rw [if_neg he0, if_neg (fun h => he0 (hSame0.mp h))]
        have hComp1 :
            (@ite _ (∃ x ∈ ds, x.h = nh' - h1) (Classical.propDecidable _)
               (khfaHorizDegQ T c win true (nh' - h1) ns' nt' m') 0) +
            (if nh' = d.h + h1 then
               (d.diff.map (fun ((sIdx, tIdx), lc) =>
                 khfaHorizEdgeContribQ T c win true d.h sIdx tIdx lc ns' nt' m')).sum else 0) =
            (@ite _ (∃ x ∈ ds ++ [d], x.h = nh' - h1) (Classical.propDecidable _)
               (khfaHorizDegQ T c win true (nh' - h1) ns' nt' m') 0) := by
          by_cases hc1 : nh' = d.h + h1
          · subst hc1
            have hSub1 : d.h + h1 - h1 = d.h := by omega
            have hExNew : ∃ x ∈ ds ++ [d], x.h = d.h + h1 - h1 :=
              ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub1.symm⟩
            have hExOld : ¬∃ x ∈ ds, x.h = d.h + h1 - h1 := by rw [hSub1]; exact hNoD
            rw [if_neg hExOld, if_pos rfl, if_pos hExNew, zero_add]
            unfold khfaHorizDegQ
            rw [hSub1, hDiffD]
          · rw [if_neg hc1, add_zero]
            have hSame1 : (∃ x ∈ ds ++ [d], x.h = nh' - h1) ↔ (∃ x ∈ ds, x.h = nh' - h1) := by
              constructor
              · rintro ⟨x, hx, he⟩
                rcases List.mem_append.mp hx with hxDs | hxS
                · exact ⟨x, hxDs, he⟩
                · rw [List.mem_singleton] at hxS; subst hxS; omega
              · rintro ⟨x, hx, he⟩; exact ⟨x, List.mem_append_left _ hx, he⟩
            by_cases he1 : ∃ x ∈ ds, x.h = nh' - h1
            · rw [if_pos he1, if_pos (hSame1.mpr he1)]
            · rw [if_neg he1, if_neg (fun h => he1 (hSame1.mp h))]
        linarith
  obtain ⟨hValDiff1, _hHdDiff1, hEvalDiff1Raw⟩ := hDiff1Prefix T.degs (fun x hx => hx) hPwT
  have hEvalDiff1 : ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
      khfrEvalTrie3 (khmsGetDTrie diffAcc1 nh') ns' nt' m' =
        khfaHorizDegQ T c win false (nh' - h0) ns' nt' m' +
        khfaHorizDegQ T c win true (nh' - h1) ns' nt' m' := by
    intro nh' ns' nt' m'
    rw [hEvalDiff1Raw nh' ns' nt' m']
    congr 1
    · by_cases he0 : ∃ x ∈ T.degs, x.h = nh' - h0
      · rw [if_pos he0]
      · rw [if_neg he0]
        push Not at he0
        simp [khfaHorizDegQ, hGetDiffNone _ he0]
    · by_cases he1 : ∃ x ∈ T.degs, x.h = nh' - h1
      · rw [if_pos he1]
      · rw [if_neg he1]
        push Not at he1
        simp [khfaHorizDegQ, hGetDiffNone _ he1]
  
  let WfSadCache (sC : KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))) : Prop :=
    ∀ mid qds,
      khTrieGet sC mid = some qds →
      let M := allMatchings.getD mid []
      let sm0 := khmsGetSm T c mid false
      let sm1 := khmsGetSm T c mid true
      qds = khHorizDeloopAllBits B (khCyclesOfMatchings M M)
        (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true
  have hWfSadEmpty : WfSadCache .empty := by
    intro mid qds h
    simp [khTrieGet] at h
  have hSadRangeFold : ∀ d ∈ T.degs, ∀ r ≤ d.objs.length,
      ∀ (acc0 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (sC0 : KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))),
      KhfrValidDiffAcc acc0 →
      WfSadCache sC0 →
      let h := d.h
      let nh0 := h + h0
      let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
      let out := (List.range r).foldl (fun (acc2, sC2) idx =>
        let mid := getObjMid h idx
        let (quads, sC3) := match khTrieGet sC2 mid with
          | some qds => (qds, sC2)
          | none =>
              let M := allMatchings.getD mid []
              let sm0 := khmsGetSm T c mid false
              let sm1 := khmsGetSm T c mid true
              let c01 := khCyclesOfMatchings M M
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true
              (qds, khTrieSet sC2 mid (some qds))
        let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h idx false b0, findNewIdx h idx true b1 with
          | some ns, some nt =>
              khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc2
        (acc3, sC3)) (acc0, sC0)
      KhfrValidDiffAcc out.1 ∧ WfSadCache out.2 ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie out.1 nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie acc0 nh') ns' nt' m' +
            if nh' = nh0 then
              ((List.range r).map (fun idx => khfaSaddleObjContribQ T c win h idx ns' nt' m')).sum
            else 0 := by
    intro d hd r hr acc0 sC0 hVal hSad
    induction r with
    | zero =>
        refine ⟨hVal, hSad, ?_⟩
        intro nh' ns' nt' m'
        simp
    | succ r ih =>
        have hrLt : r < d.objs.length := Nat.lt_of_succ_le hr
        obtain ⟨ihVal, ihSad, ihEval⟩ := ih (Nat.le_of_lt hrLt)
        dsimp only
        rw [List.range_succ, List.foldl_append, hFoldSing]
        set prev := (List.range r).foldl _ (acc0, sC0)
        have hObjsD : khGetObjs T d.h = d.objs := hGetObjsMem d hd
        have hrLtObjs : r < (khGetObjs T d.h).length := by rw [hObjsD]; exact hrLt
        obtain ⟨_, hMEq, hSmEq⟩ := hGetObjMidSpec d.h r hrLtObjs
        set mid := getObjMid d.h r
        set M := allMatchings.getD mid []
        set sm0 := khmsGetSm T c mid false
        set sm1 := khmsGetSm T c mid true
        set qdsExp := khHorizDeloopAllBits B (khCyclesOfMatchings M M)
          (khCyclesOfMatchings sm0.mNew sm1.mNew) sm0 sm1 0 false true
        have hCacheStep :
            let stepS := match khTrieGet prev.2 mid with
              | some qds => (qds, prev.2)
              | none => (qdsExp, khTrieSet prev.2 mid (some qdsExp))
            stepS.1 = qdsExp ∧ WfSadCache stepS.2 := by
          cases hg : khTrieGet prev.2 mid with
          | some qds => exact ⟨ihSad mid qds hg, ihSad⟩
          | none =>
              refine ⟨rfl, ?_⟩
              intro m' qds' hg'
              rw [hGetSet] at hg'
              by_cases hm : m' = mid
              · subst hm
                simp only [ite_true, Option.some.injEq] at hg'
                subst hg'
                rfl
              · simp only [hm, ite_false] at hg'
                exact ihSad m' qds' hg'
        set stepS := match khTrieGet prev.2 mid with
          | some qds => (qds, prev.2)
          | none => (qdsExp, khTrieSet prev.2 mid (some qdsExp))
        let sgn : KhFrac := if khIntEven d.h then khFracOne else khFracNegOne
        have hSgnRed : IsReducedPosFrac sgn := by
          dsimp only [sgn]
          cases khIntEven d.h <;> simp [IsReducedPosFrac, khFracOne, khFracNegOne]
        have hSgnRat : khFracToRat sgn = (if khIntEven d.h then (1 : ℚ) else -1) := by
          dsimp only [sgn]
          cases khIntEven d.h with
          | true => exact hRatOne
          | false => exact hRatNegOne
        have hEqT : d.h + (if true then h1 else h0) = (d.h + h0) + 1 := by simp [hH1Eq]; omega
        obtain ⟨hValOut, hEvalStep⟩ :=
          hQuadsFold stepS.1 prev.1 (d.h + h0) d.h r false d.h r true sgn ihVal rfl hEqT hSgnRed
        refine ⟨hValOut, hCacheStep.2, ?_⟩
        intro nh' ns' nt' m'
        rw [hEvalStep, ihEval, hCacheStep.1, hSgnRat]
        by_cases hnh : nh' = d.h + h0
        · subst hnh
          simp only [ite_true, List.range_succ, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
          unfold khfaSaddleObjContribQ
          have hQdsMatch : qdsExp = khHorizDeloopAllBits T.frontier
              (khCyclesOfMatchings ((khGetObjs T d.h).getD r ([], 0)).1
                ((khGetObjs T d.h).getD r ([], 0)).1)
              (khCyclesOfMatchings
                (khSmoothCrossing T.frontier ((khGetObjs T d.h).getD r ([], 0)).1 c false).mNew
                (khSmoothCrossing T.frontier ((khGetObjs T d.h).getD r ([], 0)).1 c true).mNew)
              (khSmoothCrossing T.frontier ((khGetObjs T d.h).getD r ([], 0)).1 c false)
              (khSmoothCrossing T.frontier ((khGetObjs T d.h).getD r ([], 0)).1 c true)
              0 false true := by
            dsimp only [qdsExp, sm0, sm1, B]
            rw [hMEq, hSmEq false, hSmEq true]
          rw [hQdsMatch]
          ring
        · simp [hnh]
  have hDiff2Prefix : ∀ (ds : List KhTangleDeg),
      (∀ x ∈ ds, x ∈ T.degs) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
      let st := ds.foldl (khmsStepDiff2Deg T c h0 getObjMid findNewIdx) (diffAcc1, .empty)
      KhfrValidDiffAcc st.1 ∧ WfSadCache st.2 ∧
      ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
        khfrEvalTrie3 (khmsGetDTrie st.1 nh') ns' nt' m' =
          khfrEvalTrie3 (khmsGetDTrie diffAcc1 nh') ns' nt' m' +
          (@ite _ (∃ x ∈ ds, x.h = nh' - h0) (Classical.propDecidable _)
             (khfaSaddleDegQ T c win (nh' - h0) ns' nt' m') 0) := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨hValDiff1, hWfSadEmpty, ?_⟩
        intro nh' ns' nt' m'
        have h0n : ¬∃ x ∈ ([] : List KhTangleDeg), x.h = nh' - h0 := by simp
        rw [if_neg h0n, add_zero]
        rfl
    | append_singleton ds d ih =>
        intro hSub hPw
        have hSubDs : ∀ x ∈ ds, x ∈ T.degs := fun x hx => hSub x (List.mem_append_left _ hx)
        have hdInT : d ∈ T.degs := hSub d (List.mem_append_right _ (List.mem_singleton_self d))
        rw [List.pairwise_append] at hPw
        rcases hPw with ⟨hPwDs, _, hLtD⟩
        have hAllLt : ∀ x ∈ ds, x.h < d.h := fun x hx => hLtD x hx d (List.mem_singleton_self d)
        obtain ⟨ihVal, ihSad, ihEval⟩ := ih hSubDs hPwDs
        dsimp only
        rw [List.foldl_append, hFoldSing]
        set prev := ds.foldl (khmsStepDiff2Deg T c h0 getObjMid findNewIdx) (diffAcc1, .empty)
        have hObjsD : khGetObjs T d.h = d.objs := hGetObjsMem d hdInT
        obtain ⟨hValOut, hSadOut, hEvalStep⟩ :=
          hSadRangeFold d hdInT d.objs.length (Nat.le_refl _) prev.1 prev.2 ihVal ihSad
        refine ⟨hValOut, hSadOut, ?_⟩
        intro nh' ns' nt' m'
        refine (hEvalStep nh' ns' nt' m').trans ?_
        rw [ihEval]
        have hNoD : ¬∃ x ∈ ds, x.h = d.h := by
          rintro ⟨x, hx, he⟩
          exact absurd he (ne_of_lt (hAllLt x hx))
        by_cases hc0 : nh' = d.h + h0
        · subst hc0
          have hSub0 : d.h + h0 - h0 = d.h := by omega
          have hExNew : ∃ x ∈ ds ++ [d], x.h = d.h + h0 - h0 :=
            ⟨d, List.mem_append_right _ (List.mem_singleton_self d), hSub0.symm⟩
          have hExOld : ¬∃ x ∈ ds, x.h = d.h + h0 - h0 := by rw [hSub0]; exact hNoD
          rw [if_pos rfl, if_neg hExOld, if_pos hExNew]
          unfold khfaSaddleDegQ
          rw [hSub0, hObjsD]
          ring
        · rw [if_neg hc0, add_zero]
          have hSame0 : (∃ x ∈ ds ++ [d], x.h = nh' - h0) ↔ (∃ x ∈ ds, x.h = nh' - h0) := by
            constructor
            · rintro ⟨x, hx, he⟩
              rcases List.mem_append.mp hx with hxDs | hxS
              · exact ⟨x, hxDs, he⟩
              · rw [List.mem_singleton] at hxS; subst hxS; omega
            · rintro ⟨x, hx, he⟩; exact ⟨x, List.mem_append_left _ hx, he⟩
          by_cases he0 : ∃ x ∈ ds, x.h = nh' - h0
          · rw [if_pos he0, if_pos (hSame0.mpr he0)]
          · rw [if_neg he0, if_neg (fun h => he0 (hSame0.mp h))]
  obtain ⟨hValDiff2, _hSadDiff2, hEvalDiff2Raw⟩ := hDiff2Prefix T.degs (fun x hx => hx) hPwT
  have hEvalDiff2 : ∀ (nh' : ℤ) (ns' nt' m' : ℕ),
      khfrEvalTrie3 (khmsGetDTrie diffAcc2 nh') ns' nt' m' =
        khfaTotalDiffQ T c win nh' ns' nt' m' := by
    intro nh' ns' nt' m'
    rw [hEvalDiff2Raw nh' ns' nt' m', hEvalDiff1 nh' ns' nt' m']
    have hSadFull :
        (@ite _ (∃ x ∈ T.degs, x.h = nh' - h0) (Classical.propDecidable _)
           (khfaSaddleDegQ T c win (nh' - h0) ns' nt' m') 0) =
        khfaSaddleDegQ T c win (nh' - h0) ns' nt' m' := by
      by_cases he0 : ∃ x ∈ T.degs, x.h = nh' - h0
      · rw [if_pos he0]
      · rw [if_neg he0]
        push Not at he0
        simp [khfaSaddleDegQ, hGetObjsNone _ he0]
    rw [hSadFull]
    unfold khfaTotalDiffQ
    change khfaHorizDegQ T c win false (nh' - h0) ns' nt' m' +
        khfaHorizDegQ T c win true (nh' - h1) ns' nt' m' +
        khfaSaddleDegQ T c win (nh' - h0) ns' nt' m' =
      khfaHorizDegQ T c win true (nh' - h1) ns' nt' m' +
        khfaHorizDegQ T c win false (nh' - h0) ns' nt' m' +
        khfaSaddleDegQ T c win (nh' - h0) ns' nt' m'
    ring
  
  have hInsMem : ∀ (d0 : KhTangleDeg) (ys : List KhTangleDeg) (x : KhTangleDeg),
      x ∈ khInsertDeg d0 ys ↔ x = d0 ∨ x ∈ ys := by
    intro d0 ys
    induction ys with
    | nil => intro x; simp [khInsertDeg]
    | cons y ys ih =>
        intro x
        unfold khInsertDeg
        cases khIntLe d0.h y.h with
        | true => simp
        | false =>
            simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih x]
            constructor
            · rintro (rfl | rfl | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
            · rintro (rfl | rfl | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)
  have hInsPw : ∀ (d0 : KhTangleDeg) (ys : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) ys →
      (∀ y ∈ ys, y.h ≠ d0.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg d0 ys) := by
    intro d0 ys hPw
    induction hPw with
    | nil => intro _; simp [khInsertDeg]
    | @cons y ys hRel hPwYs ih =>
        intro hNe
        have hyNe : y.h ≠ d0.h := hNe y (List.mem_cons.mpr (Or.inl rfl))
        have hYsNe : ∀ w ∈ ys, w.h ≠ d0.h := fun w hw => hNe w (List.mem_cons_of_mem _ hw)
        unfold khInsertDeg
        cases hLe : khIntLe d0.h y.h with
        | true =>
            have hLeZ : d0.h ≤ y.h := (hIntLe d0.h y.h).mp hLe
            have hLtY : d0.h < y.h := lt_of_le_of_ne hLeZ hyNe.symm
            simp only [ite_true, List.pairwise_cons]
            refine ⟨?_, hRel, hPwYs⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hwYs
            · exact hLtY
            · exact lt_trans hLtY (hRel w hwYs)
        | false =>
            have hNotLe : ¬(d0.h ≤ y.h) := fun h => by
              rw [(hIntLe d0.h y.h).mpr h] at hLe; cases hLe
            have hGtY : y.h < d0.h := by omega
            simp only [Bool.false_eq_true, ite_false, List.pairwise_cons]
            refine ⟨?_, ih hYsNe⟩
            intro w hw
            rcases (hInsMem d0 ys w).mp hw with rfl | hwYs
            · exact hGtY
            · exact hRel w hwYs
  have hInsFindSame : ∀ (d0 : KhTangleDeg) (ys : List KhTangleDeg),
      (∀ y ∈ ys, khIntEq y.h d0.h = false) →
      (khInsertDeg d0 ys).find? (fun d => khIntEq d.h d0.h) = some d0 := by
    intro d0 ys
    induction ys with
    | nil => intro _; simp [khInsertDeg, hIntEqRefl]
    | cons y ys ih =>
        intro hNo
        unfold khInsertDeg
        cases khIntLe d0.h y.h with
        | true => simp [hIntEqRefl]
        | false =>
            have hyF : khIntEq y.h d0.h = false := hNo y (List.mem_cons.mpr (Or.inl rfl))
            have hYsF : ∀ w ∈ ys, khIntEq w.h d0.h = false :=
              fun w hw => hNo w (List.mem_cons_of_mem _ hw)
            simp [hyF, ih hYsF]
  have hInsFindOther : ∀ (d0 : KhTangleDeg) (ys : List KhTangleDeg) (z : ℤ),
      khIntEq d0.h z = false →
      (khInsertDeg d0 ys).find? (fun d => khIntEq d.h z) = ys.find? (fun d => khIntEq d.h z) := by
    intro d0 ys z hd0F
    induction ys with
    | nil => simp [khInsertDeg, List.find?, hd0F]
    | cons y ys ih =>
        unfold khInsertDeg
        cases khIntLe d0.h y.h with
        | true => simp [List.find?, hd0F]
        | false =>
            simp only [Bool.false_eq_true, ite_false, List.find?]
            cases khIntEq y.h z <;> simp [ih]
  have hSetDegLookup : ∀ (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)) (z : ℤ),
      khGetObjs ⟨bNew, khSetDeg degs k objs diff⟩ z =
        (if z = k then objs else khGetObjs ⟨bNew, degs⟩ z) ∧
      khGetDiff ⟨bNew, khSetDeg degs k objs diff⟩ z =
        (if z = k then diff else khGetDiff ⟨bNew, degs⟩ z) := by
    intro degs k objs diff z
    unfold khSetDeg
    set filtered := degs.filter (fun d => !khIntEq d.h k)
    by_cases hzk : z = k
    · subst hzk
      simp only [ite_true]
      have hFiltNone : filtered.find? (fun d => khIntEq d.h z) = none := by
        rw [List.find?_eq_none]
        intro d hd
        have hMemF := List.mem_filter.mp hd
        cases hEqB : khIntEq d.h z with
        | false => decide
        | true => rw [hEqB] at hMemF; simp at hMemF
      cases hEmp : (objs.isEmpty && diff.isEmpty) with
      | true =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmp
          rcases hEmp with ⟨rfl, rfl⟩
          simp [khGetObjs, khGetDiff, hFiltNone]
      | false =>
          have hNoF : ∀ y ∈ filtered, khIntEq y.h z = false := by
            intro y hy
            have hMemF := List.mem_filter.mp hy
            cases hEqB : khIntEq y.h z with
            | false => rfl
            | true => rw [hEqB] at hMemF; simp at hMemF
          simp only [Bool.false_eq_true, ite_false, khGetObjs, khGetDiff]
          rw [hInsFindSame (KhTangleDeg.mk z objs diff) filtered hNoF]
          exact ⟨rfl, rfl⟩
    · simp only [hzk, ite_false]
      have hFiltSame : filtered.find? (fun d => khIntEq d.h z) = degs.find? (fun d => khIntEq d.h z) := by
        apply hFindFilter degs (fun d => khIntEq d.h z) (fun d => !khIntEq d.h k)
        intro d hdEq
        have hdz : d.h = z := (hIntEq d.h z).mp hdEq
        rw [hdz, hIntEqFalse z k hzk]
        rfl
      cases hEmp : (objs.isEmpty && diff.isEmpty) with
      | true =>
          simp [khGetObjs, khGetDiff, hFiltSame]
      | false =>
          simp only [Bool.false_eq_true, ite_false, khGetObjs, khGetDiff]
          have hkzF : khIntEq k z = false := hIntEqFalse k z (fun h => hzk h.symm)
          rw [hInsFindOther (KhTangleDeg.mk k objs diff) filtered z hkzF, hFiltSame]
          exact ⟨rfl, rfl⟩
  have hSetDegWf : ∀ (degs : List KhTangleDeg) (k : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
      (∀ d ∈ degs, d.objs ≠ [] ∨ d.diff ≠ []) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khSetDeg degs k objs diff) ∧
      (∀ d ∈ khSetDeg degs k objs diff, d.objs ≠ [] ∨ d.diff ≠ []) := by
    intro degs k objs diff hPw hNonEmp
    unfold khSetDeg
    set filtered := degs.filter (fun d => !khIntEq d.h k)
    have hPwF : List.Pairwise (fun d1 d2 => d1.h < d2.h) filtered := hPw.filter _
    have hNonEmpF : ∀ d ∈ filtered, d.objs ≠ [] ∨ d.diff ≠ [] :=
      fun d hd => hNonEmp d (List.mem_of_mem_filter hd)
    cases hEmp : (objs.isEmpty && diff.isEmpty) with
    | true =>
        simp only [ite_true]
        exact ⟨hPwF, hNonEmpF⟩
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hNeK : ∀ y ∈ filtered, y.h ≠ k := by
          intro y hy hEq
          have hMemF := (List.mem_filter.mp hy).2
          rw [hEq, hIntEqRefl k] at hMemF
          simp at hMemF
        refine ⟨hInsPw (KhTangleDeg.mk k objs diff) filtered hPwF hNeK, ?_⟩
        intro d hd
        rcases (hInsMem (KhTangleDeg.mk k objs diff) filtered d).mp hd with rfl | hdF
        · simp only [Bool.and_eq_false_iff, List.isEmpty_eq_false_iff] at hEmp
          exact hEmp
        · exact hNonEmpF d hdF
  have hFoldSetDeg : ∀ (hs : List ℤ) (initDegs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) initDegs →
      (∀ d ∈ initDegs, d.objs ≠ [] ∨ d.diff ≠ []) →
      let outDegs := hs.foldl (fun degs nh =>
        khSetDeg degs nh (khmsOListOf newObjsRevMap nh) (khmsDListOf diffAcc2 nh)) initDegs
      List.Pairwise (fun d1 d2 => d1.h < d2.h) outDegs ∧
      (∀ d ∈ outDegs, d.objs ≠ [] ∨ d.diff ≠ []) ∧
      (∀ z : ℤ, khGetObjs ⟨bNew, outDegs⟩ z =
        if z ∈ hs then khmsOListOf newObjsRevMap z
        else khGetObjs ⟨bNew, initDegs⟩ z) ∧
      (∀ z : ℤ, khGetDiff ⟨bNew, outDegs⟩ z =
        if z ∈ hs then khmsDListOf diffAcc2 z
        else khGetDiff ⟨bNew, initDegs⟩ z) := by
    intro hs
    induction hs with
    | nil =>
        intro initDegs hPw hNE
        refine ⟨hPw, hNE, ?_, ?_⟩
        · intro z; simp
        · intro z; simp
    | cons k tl ih =>
        intro initDegs hPw hNE
        simp only [List.foldl_cons]
        obtain ⟨hPw1, hNE1⟩ :=
          hSetDegWf initDegs k (khmsOListOf newObjsRevMap k) (khmsDListOf diffAcc2 k) hPw hNE
        obtain ⟨hPwOut, hNEOut, hObjsOut, hDiffOut⟩ := ih _ hPw1 hNE1
        refine ⟨hPwOut, hNEOut, ?_, ?_⟩
        · intro z
          rw [hObjsOut z, (hSetDegLookup initDegs k _ _ z).1]
          by_cases hzTl : z ∈ tl
          · have hzCons : z ∈ k :: tl := List.mem_cons_of_mem k hzTl
            rw [if_pos hzTl, if_pos hzCons]
          · by_cases hzk : z = k
            · subst hzk
              have hzCons : z ∈ z :: tl := List.mem_cons.mpr (Or.inl rfl)
              rw [if_neg hzTl, if_pos rfl, if_pos hzCons]
            · have hzNotCons : z ∉ k :: tl := by simp [hzk, hzTl]
              rw [if_neg hzTl, if_neg hzk, if_neg hzNotCons]
        · intro z
          rw [hDiffOut z, (hSetDegLookup initDegs k _ _ z).2]
          by_cases hzTl : z ∈ tl
          · have hzCons : z ∈ k :: tl := List.mem_cons_of_mem k hzTl
            rw [if_pos hzTl, if_pos hzCons]
          · by_cases hzk : z = k
            · subst hzk
              have hzCons : z ∈ z :: tl := List.mem_cons.mpr (Or.inl rfl)
              rw [if_neg hzTl, if_pos rfl, if_pos hzCons]
            · have hzNotCons : z ∉ k :: tl := by simp [hzk, hzTl]
              rw [if_neg hzTl, if_neg hzk, if_neg hzNotCons]
  obtain ⟨hPwU, hNonEmpU, hObjsURaw, hDiffURaw⟩ :=
    hFoldSetDeg collectHs [] List.Pairwise.nil (fun _ h => nomatch h)
  
  have hCollectFold : ∀ (zs hs0 : List ℤ),
      let out := zs.foldl (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) hs0
      (∀ w ∈ hs0, w ∈ out) ∧ (∀ w ∈ zs, w ∈ out) := by
    intro zs
    induction zs with
    | nil => intro hs0; exact ⟨fun w hw => hw, fun _ hw => nomatch hw⟩
    | cons z tl ih =>
        intro hs0
        simp only [List.foldl_cons]
        set hs1 := if hs0.any (khIntEq z) then hs0 else hs0 ++ [z]
        obtain ⟨ihSub, ihTl⟩ := ih hs1
        have hSub1 : ∀ w ∈ hs0, w ∈ hs1 := by
          intro w hw
          dsimp only [hs1]
          cases hs0.any (khIntEq z) with
          | true => exact hw
          | false => exact List.mem_append_left _ hw
        have hHead1 : z ∈ hs1 := by
          dsimp only [hs1]
          cases hAny : hs0.any (khIntEq z) with
          | true =>
              rw [List.any_eq_true] at hAny
              rcases hAny with ⟨y, hy, hzy⟩
              rw [(hIntEq z y).mp hzy]
              exact hy
          | false => exact List.mem_append_right _ (List.mem_singleton_self z)
        refine ⟨fun w hw => ihSub w (hSub1 w hw), ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with hwEq | hwTl
        · rw [hwEq]; exact ihSub z hHead1
        · exact ihTl w hwTl
  have hCollectMem : ∀ z ∈ newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst, z ∈ collectHs :=
    (hCollectFold _ []).2
  have hUGetObjs : ∀ nh : ℤ,
      khGetObjs U nh = (khfaDegDescs T c win nh).map (khauObjOfDesc B c T nh) := by
    intro nh
    change khGetObjs ⟨bNew, sortedDegs⟩ nh = _
    rw [hObjsURaw nh, ← hOListSpec nh]
    by_cases hMem : nh ∈ collectHs
    · rw [if_pos hMem]
    · rw [if_neg hMem]
      have hNotInMap : ∀ p ∈ newObjsRevMap, p.1 ≠ nh := by
        intro p hp hEq
        apply hMem
        apply hCollectMem
        rw [← hEq]
        exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)
      have hFindNone : newObjsRevMap.find? (fun p => khIntEq p.1 nh) = none := by
        rw [List.find?_eq_none]
        intro p hp
        rw [hIntEqFalse p.1 nh (hNotInMap p hp)]
        decide
      simp [khGetObjs, khmsOListOf, hFindNone]
  have hUGetDiff : ∀ nh : ℤ, khGetDiff U nh = khmsDListOf diffAcc2 nh := by
    intro nh
    change khGetDiff ⟨bNew, sortedDegs⟩ nh = _
    rw [hDiffURaw nh]
    by_cases hMem : nh ∈ collectHs
    · rw [if_pos hMem]
    · rw [if_neg hMem]
      have hNotInAcc : ∀ p ∈ diffAcc2, p.1 ≠ nh := by
        intro p hp hEq
        apply hMem
        apply hCollectMem
        rw [← hEq]
        exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hp)
      have hFindNone : diffAcc2.find? (fun p => khIntEq p.1 nh) = none := by
        rw [List.find?_eq_none]
        intro p hp
        rw [hIntEqFalse p.1 nh (hNotInAcc p hp)]
        decide
      have hDTrieEmpty : khmsGetDTrie diffAcc2 nh = .empty := by
        unfold khmsGetDTrie
        rw [hFindNone]
        rfl
      have hToListEmpty : khTrieToList (.empty : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) = [] := rfl
      simp [khGetDiff, khmsDListOf, hDTrieEmpty, hToListEmpty]
  
  refine ⟨rfl, hPwU, ?_, hUGetObjs, ?_⟩
  · 
    intro nh
    constructor
    · intro hMemMap
      rcases List.mem_map.mp hMemMap with ⟨d, hdU, rfl⟩
      intro hDescsNil
      have hLen0 : lenAt d.h = 0 := by
        dsimp only [lenAt]
        rw [hDescsNil]
        rfl
      have hObjsDU : d.objs = khGetObjs U d.h := by
        unfold khGetObjs
        rw [hFindDeg U.degs hPwU d hdU]
      have hDiffDU : d.diff = khGetDiff U d.h := by
        unfold khGetDiff
        rw [hFindDeg U.degs hPwU d hdU]
      have hObjsNil : d.objs = [] := by
        rw [hObjsDU, hUGetObjs d.h, hDescsNil]
        rfl
      have hDTrieNil : khTrieToList (khmsGetDTrie diffAcc2 d.h) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        rintro ⟨ns, rTrie⟩ hMemD
        obtain ⟨hCan3, hSub⟩ := hValDiff2 d.h
        have hg1 : khTrieGet (khmsGetDTrie diffAcc2 d.h) ns = some rTrie :=
          (hToList _ hCan3.1).2 ns rTrie |>.mp hMemD
        obtain ⟨hCan2R, hNeR⟩ := hCan3.2 ns rTrie hg1
        have hRLstNe : khTrieToList rTrie ≠ [] := hNonEmpList rTrie hCan2R.1 hNeR
        cases hRLst : khTrieToList rTrie with
        | nil => exact hRLstNe hRLst
        | cons hdR _ =>
            rcases hdR with ⟨nt, cTrie⟩
            have hMemR : (nt, cTrie) ∈ khTrieToList rTrie := by
              rw [hRLst]; exact List.mem_cons.mpr (Or.inl rfl)
            have hg2 : khTrieGet rTrie nt = some cTrie :=
              (hToList rTrie hCan2R.1).2 nt cTrie |>.mp hMemR
            have hNsLt0 : ns < lenAt d.h := (hSub ns rTrie nt cTrie hg1 hg2).1
            rw [hLen0] at hNsLt0
            omega
      have hDiffNil : d.diff = [] := by
        rw [hDiffDU, hUGetDiff d.h]
        unfold khmsDListOf
        rw [hDTrieNil]
        rfl
      rcases hNonEmpU d hdU with hONe | hDNe
      · exact hONe hObjsNil
      · exact hDNe hDiffNil
    · intro hDescsNe
      have hObjsUNe : khGetObjs U nh ≠ [] := by
        rw [hUGetObjs nh]
        intro hMapNil
        exact hDescsNe (List.map_eq_nil_iff.mp hMapNil)
      unfold khGetObjs at hObjsUNe
      cases hFindU : U.degs.find? (fun d => khIntEq d.h nh) with
      | none =>
          rw [hFindU] at hObjsUNe
          exact False.elim (hObjsUNe rfl)
      | some d =>
          have hdMem : d ∈ U.degs := List.mem_of_find?_eq_some hFindU
          have hdEq : khIntEq d.h nh = true :=
            @List.find?_some _ (fun d : KhTangleDeg => khIntEq d.h nh) _ _ hFindU
          rw [← (hIntEq d.h nh).mp hdEq]
          exact List.mem_map_of_mem (f := KhTangleDeg.h) hdMem
  · 
    intro nh
    refine ⟨khmsGetDTrie diffAcc2 nh, (hValDiff2 nh).1, hUGetDiff nh, ?_, ?_⟩
    · intro ns rTrie nt cTrie hg1 hg2
      obtain ⟨hNsLt, hNtLt, hCanLc, _⟩ := (hValDiff2 nh).2 ns rTrie nt cTrie hg1 hg2
      have hLenEq0 : (khGetObjs U nh).length = lenAt nh := by
        rw [hUGetObjs nh, List.length_map]
      have hLenEq1 : (khGetObjs U (nh + 1)).length = lenAt (nh + 1) := by
        rw [hUGetObjs (nh + 1), List.length_map]
      rw [hLenEq0, hLenEq1]
      exact ⟨hNsLt, hNtLt, hCanLc⟩
    · intro ns nt outM
      exact hEvalDiff2 nh ns nt outM

