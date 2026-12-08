import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part04
import Submission.PiccirilloComputation.Assembly.Final01
import Submission.PiccirilloComputation.Part01
import Submission.PiccirilloComputation.Part05
import Submission.PiccirilloComputation.Part08
import Submission.PiccirilloComputation.Part09
import Submission.PiccirilloComputation.Part12
import Submission.PiccirilloComputation.Part13
import Submission.PiccirilloComputation.Part14

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem cpuc_unreduced_pair_to_cube_khovanov : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec →
    ∀ (crsL crsR : PlanarDiagram) (csign : List Bool) (q iMid : ℤ),
      isCheckerboardColoredBool (crsL ++ crsR) csign = true →
      CpucUnreducedSpec crsL (subFrontierCol crsL (csign.take crsL.length)) →
      CpucUnreducedSpec crsR (subFrontierCol crsR (csign.drop crsL.length)) →
      (CpucPairNonzeroCoh (khScanUnreduced crsL) (khScanUnreduced crsR) q iMid →
        HasNonzeroKhClass (crsL ++ crsR) iMid q) ∧
      (CpucPairExactAt (khScanUnreduced crsL) (khScanUnreduced crsR) q iMid →
        IsExactKhAt (crsL ++ crsR) iMid q) :=
by
  intro hTF hUF hCob crsL crsR csign q iMid h_cb hSpecL hSpecR
  let D := crsL ++ crsR
  let nL := crsL.length
  let nR := crsR.length
  let B := subFrontier crsL
  let colL := subFrontierCol crsL (csign.take nL)
  let colR := subFrontierCol crsR (csign.drop nL)
  let UL := khScanUnreduced crsL
  let UR := khScanUnreduced crsR

  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, objOfL, idxOfL, hL9, hL10, hL11⟩ := hSpecL
  have hDataL : CupkUnreducedData crsL colL objOfL idxOfL :=
    ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, objOfR, idxOfR, hR9, hR10, hR11⟩ := hSpecR
  have hDataR : CupkUnreducedData crsR colR objOfR idxOfR :=
    ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR10, hR11⟩
  have hFront : IsBipartiteFrontier B colL := hL8.2.1

  have hMatchSpec : CupkMatchingCycleAndBlockSpec B colL :=
    cupk_matching_cycles_and_pair_block hTF hUF hCob B colL hFront
  have hGlueSpec : CupkGluedOrbitAndGenSpec crsL crsR csign objOfL objOfR idxOfL idxOfR :=
    cupk_glued_orbits_and_gen_bijection hTF hCob crsL crsR csign objOfL objOfR idxOfL idxOfR
      h_cb hDataL hDataR hMatchSpec
  have hEntry := fun h : ℤ =>
    cupk_entrywise_diff_intertwining hTF hCob crsL crsR csign objOfL objOfR idxOfL idxOfR q h
      h_cb hDataL hDataR hMatchSpec hGlueSpec
  have hKhDeg : ∀ (i q' : ℤ) (z : LeeGen → ℚ),
      IsKhChain D i q' z → IsKhChain D (i + 1) q' (khDiff D z) :=
    fun i q' z hz => ((planar_lee_khovanov_bicomplex D csign h_cb).2 i q' z hz).1

  have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hDC, _, hUL_fr, _, _, _, _, hOrbits, hGenBijs⟩ := hGlueSpec
  have hAllValid_nd : (allValidLeeGens D).Nodup :=
    hDC.2.2.2.2.2.2.2.2.2.2.2.1
  have hAllValid_iff : ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true :=
    hDC.2.2.2.2.2.2.2.2.2.2.2.2

  have hMR_ML_symm : ∀ (hL : ℤ) (jL : ℕ) (hR : ℤ) (iR : ℕ),
      jL < (khGetObjs UL hL).length →
      iR < (khGetObjs UR hR).length →
      khCyclesOfMatchings (((khGetObjs UR hR).getD iR ([], 0)).1)
        (((khGetObjs UL hL).getD jL ([], 0)).1) =
      khCyclesOfMatchings (((khGetObjs UL hL).getD jL ([], 0)).1)
        (((khGetObjs UR hR).getD iR ([], 0)).1) := by
    intro hL jL hR iR hjL hiR
    obtain ⟨hSubL, _, _, hGetL⟩ := hL9 hL jL hjL
    obtain ⟨hSubR, _, _, hGetR⟩ := hR9 hR iR hiR
    rw [hGetL, hGetR]
    exact (hOrbits (objOfL hL jL).1 (objOfR hR iR).1 hSubL.1 hSubR.1).1

  let glue := cupkGlueGen crsL crsR objOfL objOfR
  let split := cupkSplitGen crsL crsR idxOfL idxOfR
  let Φ (x : CpucPairGen → ℚ) : LeeGen → ℚ :=
    fun g =>
      if (allValidLeeGens D).contains g && khIntEq (leeQuantumGrading D g) q then
        cupkEtaSign D g.1 * x (split g)
      else 0
  let Ψ (z : LeeGen → ℚ) : CpucPairGen → ℚ :=
    fun gp =>
      let (a, _, b, _, _) := gp
      if (cpucPairGenList UL UR q (a + b)).contains gp then
        let g := glue gp
        cupkEtaSign D g.1 * z g
      else 0

  have hEta_sq : ∀ v : List Bool, cupkEtaSign D v * cupkEtaSign D v = 1 := by
    intro v
    unfold cupkEtaSign
    dsimp only
    split_ifs <;> norm_num

  have hPhi_zero : Φ 0 = 0 := by
    funext g
    simp [Φ]

  have hPhi_ch : ∀ (h : ℤ) (x : CpucPairGen → ℚ),
      IsCpucPairChain UL UR q h x → IsKhChain D h q (Φ x) := by
    intro h x hx g hnz
    dsimp only [Φ] at hnz
    split_ifs at hnz with hcond
    · obtain ⟨hg_cont, hq_eq⟩ := Bool.and_eq_true_iff.mp hcond
      have hg_mem : g ∈ allValidLeeGens D := List.contains_iff_mem.mp hg_cont
      have hg_q : leeQuantumGrading D g = q := (hIntEq _ _).mp hq_eq
      have hx_sp : x (split g) ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
      have hsp_h : split g ∈ cpucPairGenList UL UR q h := hx (split g) hx_sp
      let h' := leeHomGrading D g.1
      have hsp_h' : split g ∈ cpucPairGenList UL UR q h' :=
        ((hGenBijs q h').2.2.2 g hg_mem rfl hg_q).1
      rcases hsp_eq : split g with ⟨a, iL, b, iR, bits⟩
      rw [hsp_eq] at hsp_h hsp_h'
      have hb_h : b = h - a := (((hGenBijs q h).2.1 (a, iL, b, iR, bits)).mp hsp_h).1
      have hb_h' : b = h' - a := (((hGenBijs q h').2.1 (a, iL, b, iR, bits)).mp hsp_h').1
      have hh : h' = h := by omega
      exact ⟨hg_cont, hh, hg_q⟩
    · exact absurd rfl hnz

  have hPsi_Phi : ∀ (h : ℤ) (x : CpucPairGen → ℚ),
      IsCpucPairChain UL UR q h x → Ψ (Φ x) = x := by
    intro h x hx
    funext ⟨a, iL, b, iR, bits⟩
    dsimp only [Ψ]
    by_cases hgp : (cpucPairGenList UL UR q (a + b)).contains (a, iL, b, iR, bits) = true
    · rw [if_pos hgp]
      have hgp_mem : (a, iL, b, iR, bits) ∈ cpucPairGenList UL UR q (a + b) :=
        List.contains_iff_mem.mp hgp
      obtain ⟨hg_mem, _, hg_q, _, _, _, hsp_inv⟩ :=
        (hGenBijs q (a + b)).2.2.1 (a, iL, b, iR, bits) hgp_mem
      have hcond : ((allValidLeeGens D).contains (glue (a, iL, b, iR, bits)) &&
          khIntEq (leeQuantumGrading D (glue (a, iL, b, iR, bits))) q) = true :=
        Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hg_mem, (hIntEq _ _).mpr hg_q⟩
      change split (glue (a, iL, b, iR, bits)) = (a, iL, b, iR, bits) at hsp_inv
      dsimp only [Φ]
      rw [if_pos hcond, hsp_inv, ← mul_assoc, hEta_sq, one_mul]
    · rw [if_neg hgp]
      symm
      by_contra hnz
      have h_in_h : (a, iL, b, iR, bits) ∈ cpucPairGenList UL UR q h := hx _ hnz
      have hb_eq : b = h - a := (((hGenBijs q h).2.1 (a, iL, b, iR, bits)).mp h_in_h).1
      have hab : h = a + b := by omega
      rw [hab] at h_in_h
      exact hgp (List.contains_iff_mem.mpr h_in_h)

  have hPsi_ch : ∀ (h : ℤ) (z : LeeGen → ℚ),
      IsKhChain D h q z → IsCpucPairChain UL UR q h (Ψ z) := by
    intro h z hz ⟨a, iL, b, iR, bits⟩ hnz
    dsimp only [Ψ] at hnz
    split_ifs at hnz with hgp
    · have hgp_mem : (a, iL, b, iR, bits) ∈ cpucPairGenList UL UR q (a + b) :=
        List.contains_iff_mem.mp hgp
      have hz_nz : z (glue (a, iL, b, iR, bits)) ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
      have hg_h1 : leeHomGrading D (glue (a, iL, b, iR, bits)).1 = h := (hz _ hz_nz).2.1
      have hg_h2 : leeHomGrading D (glue (a, iL, b, iR, bits)).1 = a + b :=
        ((hGenBijs q (a + b)).2.2.1 (a, iL, b, iR, bits) hgp_mem).2.1
      have hab : a + b = h := hg_h2.symm.trans hg_h1
      rwa [← hab]
    · exact absurd rfl hnz

  have hPhi_Psi : ∀ (h : ℤ) (z : LeeGen → ℚ),
      IsKhChain D h q z → Φ (Ψ z) = z := by
    intro h z hz
    funext g
    dsimp only [Φ]
    by_cases hcond : ((allValidLeeGens D).contains g && khIntEq (leeQuantumGrading D g) q) = true
    · rw [if_pos hcond]
      obtain ⟨hg_cont, hq_eq⟩ := Bool.and_eq_true_iff.mp hcond
      have hg_mem : g ∈ allValidLeeGens D := List.contains_iff_mem.mp hg_cont
      have hg_q : leeQuantumGrading D g = q := (hIntEq _ _).mp hq_eq
      let h' := leeHomGrading D g.1
      obtain ⟨hsp_mem, hgl_inv⟩ := (hGenBijs q h').2.2.2 g hg_mem rfl hg_q
      change split g ∈ cpucPairGenList UL UR q h' at hsp_mem
      change glue (split g) = g at hgl_inv
      rcases hsp_eq : split g with ⟨a, iL, b, iR, bits⟩
      rw [hsp_eq] at hsp_mem hgl_inv
      have hb_eq : b = h' - a := (((hGenBijs q h').2.1 (a, iL, b, iR, bits)).mp hsp_mem).1
      have hab : a + b = h' := by omega
      have hgp_cont : (cpucPairGenList UL UR q (a + b)).contains (a, iL, b, iR, bits) = true := by
        rw [hab]; exact List.contains_iff_mem.mpr hsp_mem
      dsimp only [Ψ]
      rw [if_pos hgp_cont]
      change cupkEtaSign D g.1 *
        (cupkEtaSign D (glue (a, iL, b, iR, bits)).1 * z (glue (a, iL, b, iR, bits))) = z g
      rw [hgl_inv, ← mul_assoc, hEta_sq, one_mul]
    · rw [if_neg hcond]
      symm
      by_contra hnz
      obtain ⟨hg_cont, _, hg_q⟩ := hz g hnz
      exact hcond (Bool.and_eq_true_iff.mpr ⟨hg_cont, (hIntEq _ _).mpr hg_q⟩)

  have hPairDiff_ch : ∀ (h : ℤ) (x : CpucPairGen → ℚ),
      IsCpucPairChain UL UR q h x → IsCpucPairChain UL UR q (h + 1) (cpucPairDiff UL UR q x) := by
    intro h x hx ⟨a', jL, b', jR, b1⟩ hnz
    unfold cpucPairDiff at hnz
    dsimp only at hnz
    by_cases hgp' : (cpucPairGenList UL UR q (a' + b')).contains (a', jL, b', jR, b1) = true
    · rw [if_pos hgp'] at hnz
      have hgp'_mem : (a', jL, b', jR, b1) ∈ cpucPairGenList UL UR q (a' + b') :=
        List.contains_iff_mem.mp hgp'
      have hab : a' + b' = h + 1 := by
        by_contra hne
        apply hnz
        have hsumL0 : ((List.range (khGetObjs UL (a' - 1)).length).map (fun iL =>
            let ML0 := ((khGetObjs UL (a' - 1)).getD iL ([], 0)).1
            let c0 := (khCyclesOfMatchings ML0 (((khGetObjs UR b').getD jR ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              x (a' - 1, iL, b', jR, b0) *
                closedPairMap UL.frontier ML0 (((khGetObjs UL a').getD jL ([], 0)).1)
                  (((khGetObjs UR b').getD jR ([], 0)).1)
                  (tangleDiffEntry UL (a' - 1) iL jL) b0 b1)).sum)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨iL, _, rfl⟩ := List.mem_map.mp hv
          apply List.sum_eq_zero
          intro w hw
          obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hw
          have hx0 : x (a' - 1, iL, b', jR, b0) = 0 := by
            by_contra hxnz
            have hm := hx _ hxnz
            have hb_eq := (((hGenBijs q h).2.1 (a' - 1, iL, b', jR, b0)).mp hm).1
            omega
          rw [hx0, zero_mul]
        have hsumR0 : ((List.range (khGetObjs UR (b' - 1)).length).map (fun iR =>
            let MR0 := ((khGetObjs UR (b' - 1)).getD iR ([], 0)).1
            let c0 := (khCyclesOfMatchings MR0 (((khGetObjs UL a').getD jL ([], 0)).1)).length
            ((List.range (1 <<< c0)).map (fun b0 =>
              (if khIntEven a' then (1 : ℚ) else -1) * x (a', jL, b' - 1, iR, b0) *
                closedPairMap UL.frontier MR0 (((khGetObjs UR b').getD jR ([], 0)).1)
                  (((khGetObjs UL a').getD jL ([], 0)).1)
                  (tangleDiffEntry UR (b' - 1) iR jR) b0 b1)).sum)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨iR, _, rfl⟩ := List.mem_map.mp hv
          apply List.sum_eq_zero
          intro w hw
          obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hw
          have hx0 : x (a', jL, b' - 1, iR, b0) = 0 := by
            by_contra hxnz
            have hm := hx _ hxnz
            have hb_eq := (((hGenBijs q h).2.1 (a', jL, b' - 1, iR, b0)).mp hm).1
            omega
          rw [hx0, mul_zero, zero_mul]
        rw [hsumL0, hsumR0, add_zero]
      rwa [← hab]
    · rw [if_neg hgp'] at hnz
      exact absurd rfl hnz

  have h_nodup_sum : ∀ {α : Type} [DecidableEq α] (l : List α) (f : α → ℚ),
      l.Nodup → (l.map f).sum = ∑ u ∈ l.toFinset, f u := by
    intro α _ l f hnd
    induction l with
    | nil => simp
    | cons u us ih =>
        obtain ⟨hu, hus⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (mt List.mem_toFinset.mp hu), ih hus]

  have h_range_sum : ∀ (k : ℕ) (f : ℕ → ℚ),
      ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    intro k f
    rw [h_nodup_sum (List.range k) f List.nodup_range, List.toFinset_range]

  have h_range_add_sum : ∀ (m₁ m₂ : ℕ) (f : ℕ → ℤ),
      ((List.range (m₁ + m₂)).map f).sum =
        ((List.range m₁).map f).sum + ((List.range m₂).map (fun k => f (m₁ + k))).sum := by
    intro m₁ m₂ f
    induction m₂ with
    | zero => simp
    | succ m₂ ih =>
        rw [Nat.add_succ, List.range_succ, List.map_append, List.sum_append, ih,
          List.range_succ, List.map_append, List.sum_append]
        simp [add_assoc]

  have hIntertwine : ∀ (h : ℤ) (x : CpucPairGen → ℚ),
      IsCpucPairChain UL UR q h x →
      khDiff D (Φ x) = Φ (cpucPairDiff UL UR q x) := by
    intro h x hx
    have hLHS_ch : IsKhChain D (h + 1) q (khDiff D (Φ x)) :=
      hKhDeg h q (Φ x) (hPhi_ch h x hx)
    have hRHS_ch : IsKhChain D (h + 1) q (Φ (cpucPairDiff UL UR q x)) :=
      hPhi_ch (h + 1) (cpucPairDiff UL UR q x) (hPairDiff_ch h x hx)
    funext g_tgt
    by_cases hg_ok :
        (allValidLeeGens D).contains g_tgt = true ∧
        leeHomGrading D g_tgt.1 = h + 1 ∧
        leeQuantumGrading D g_tgt = q
    · obtain ⟨hg_tgt_cont, hg_tgt_h, hg_tgt_q⟩ := hg_ok
      have hg_tgt_mem : g_tgt ∈ allValidLeeGens D := List.contains_iff_mem.mp hg_tgt_cont
      obtain ⟨hgp_tgt_mem, hgl_tgt⟩ :=
        (hGenBijs q (h + 1)).2.2.2 g_tgt hg_tgt_mem hg_tgt_h hg_tgt_q
      change split g_tgt ∈ cpucPairGenList UL UR q (h + 1) at hgp_tgt_mem
      change glue (split g_tgt) = g_tgt at hgl_tgt
      rcases hsp_tgt : split g_tgt with ⟨a', jL, b', jR, b1⟩
      let gp_tgt : CpucPairGen := (a', jL, b', jR, b1)
      have hgp_tgt_mem' : gp_tgt ∈ cpucPairGenList UL UR q (h + 1) := by
        rw [hsp_tgt] at hgp_tgt_mem; exact hgp_tgt_mem
      have hgl_tgt' : glue gp_tgt = g_tgt := by
        rw [hsp_tgt] at hgl_tgt; exact hgl_tgt
      obtain ⟨hb'_eq, hjL_lt, hjR_lt, _, _⟩ :=
        ((hGenBijs q (h + 1)).2.1 gp_tgt).mp hgp_tgt_mem'
      have hab' : a' + b' = h + 1 := by omega

      let G_all : Finset LeeGen := (allValidLeeGens D).toFinset
      let S_pair : Finset CpucPairGen := (cpucPairGenList UL UR q h).toFinset
      let G_img : Finset LeeGen := S_pair.image glue
      have hG_sub : G_img ⊆ G_all := by
        intro g hg
        obtain ⟨gp, hgp_s, rfl⟩ := Finset.mem_image.mp hg
        exact List.mem_toFinset.mpr
          ((hGenBijs q h).2.2.1 gp (List.mem_toFinset.mp hgp_s)).1
      have hG_zero : ∀ g ∈ G_all, g ∉ G_img →
          Φ x g * (khDiffCoeffInt D g g_tgt : ℚ) = 0 := by
        intro g _ hg_not
        by_contra hnz
        have hPhi_nz : Φ x g ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
        obtain ⟨hgc, hgh, hgq⟩ := hPhi_ch h x hx g hPhi_nz
        obtain ⟨hsp_in, hgl_in⟩ :=
          (hGenBijs q h).2.2.2 g (List.contains_iff_mem.mp hgc) hgh hgq
        exact hg_not (Finset.mem_image.mpr ⟨split g, List.mem_toFinset.mpr hsp_in, hgl_in⟩)
      have hG_inj : ∀ gp₁ ∈ S_pair, ∀ gp₂ ∈ S_pair, glue gp₁ = glue gp₂ → gp₁ = gp₂ := by
        intro gp₁ h₁ gp₂ h₂ heq
        have hs₁ := ((hGenBijs q h).2.2.1 gp₁ (List.mem_toFinset.mp h₁)).2.2.2.2.2.2
        have hs₂ := ((hGenBijs q h).2.2.1 gp₂ (List.mem_toFinset.mp h₂)).2.2.2.2.2.2
        change split (glue gp₁) = gp₁ at hs₁
        change split (glue gp₂) = gp₂ at hs₂
        rw [← hs₁, ← hs₂, heq]

      have hLHS_sum : khDiff D (Φ x) g_tgt =
          ∑ gp_src ∈ S_pair, Φ x (glue gp_src) * (khDiffCoeffInt D (glue gp_src) g_tgt : ℚ) := by
        unfold khDiff
        rw [if_pos hg_tgt_cont, h_nodup_sum _ _ hAllValid_nd,
            ← Finset.sum_subset hG_sub hG_zero, Finset.sum_image hG_inj]

      let ML1 := ((khGetObjs UL a').getD jL ([], 0)).1
      let MR1 := ((khGetObjs UR b').getD jR ([], 0)).1
      let sgnR : ℚ := if khIntEven a' then 1 else -1
      let termL (gp : CpucPairGen) : ℚ :=
        let (a, iL, b, iR, b0) := gp
        if a = a' - 1 ∧ b = b' ∧ iR = jR then
          closedPairMap B (((khGetObjs UL a).getD iL ([], 0)).1) ML1 MR1
            (tangleDiffEntry UL (a' - 1) iL jL) b0 b1
        else 0
      let termR (gp : CpucPairGen) : ℚ :=
        let (a, iL, b, iR, b0) := gp
        if a = a' ∧ b = b' - 1 ∧ iL = jL then
          sgnR * closedPairMap B (((khGetObjs UR b).getD iR ([], 0)).1) MR1 ML1
            (tangleDiffEntry UR (b' - 1) iR jR) b0 b1
        else 0

      have hTerm_eq : ∀ gp_src ∈ S_pair,
          Φ x (glue gp_src) * (khDiffCoeffInt D (glue gp_src) g_tgt : ℚ) =
            cupkEtaSign D g_tgt.1 * (x gp_src * termL gp_src) +
            cupkEtaSign D g_tgt.1 * (x gp_src * termR gp_src) := by
        intro gp_src hgp_s
        have hsrc_mem : gp_src ∈ cpucPairGenList UL UR q h := List.mem_toFinset.mp hgp_s
        obtain ⟨hg_src_mem, _, hg_src_q, _, _, _, hsp_src⟩ :=
          (hGenBijs q h).2.2.1 gp_src hsrc_mem
        change split (glue gp_src) = gp_src at hsp_src
        have hcond_src : ((allValidLeeGens D).contains (glue gp_src) &&
            khIntEq (leeQuantumGrading D (glue gp_src)) q) = true :=
          Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hg_src_mem, (hIntEq _ _).mpr hg_src_q⟩
        have hPhi_src : Φ x (glue gp_src) = cupkEtaSign D (glue gp_src).1 * x gp_src := by
          dsimp only [Φ]
          rw [if_pos hcond_src]
          change cupkEtaSign D (glue gp_src).1 * x (split (glue gp_src)) = _
          rw [hsp_src]
        have hg_src_val : isValidLeeGen D (glue gp_src) = true :=
          (hAllValid_iff _).mp hg_src_mem
        have hCoeff_split : (khDiffCoeffInt D (glue gp_src) g_tgt : ℚ) =
            (((List.range nL).map (fun r => khEdgeCoeffInt D (glue gp_src) (glue gp_tgt) r)).sum : ℚ) +
            (((List.range nR).map (fun rR =>
              khEdgeCoeffInt D (glue gp_src) (glue gp_tgt) (nL + rR))).sum : ℚ) := by
          rw [← hgl_tgt']
          unfold khDiffCoeffInt
          rw [if_pos hg_src_val]
          have hlenD : D.length = nL + nR := List.length_append
          rw [hlenD, h_range_add_sum nL nR]
          push_cast
          rfl
        rcases gp_src with ⟨a, iL, b, iR, b0⟩
        obtain ⟨hEL, hER⟩ := hEntry h (a, iL, b, iR, b0) hsrc_mem gp_tgt hgp_tgt_mem'
        change cupkEtaSign D (glue gp_tgt).1 * termL (a, iL, b, iR, b0) =
          cupkEtaSign D (glue (a, iL, b, iR, b0)).1 *
            (((List.range nL).map (fun r =>
              khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) (glue gp_tgt) r)).sum : ℚ) at hEL
        change cupkEtaSign D (glue gp_tgt).1 * termR (a, iL, b, iR, b0) =
          cupkEtaSign D (glue (a, iL, b, iR, b0)).1 *
            (((List.range nR).map (fun rR =>
              khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) (glue gp_tgt) (nL + rR))).sum : ℚ) at hER
        rw [hgl_tgt'] at hEL hER
        rw [hPhi_src, hCoeff_split]
        calc
          (cupkEtaSign D (glue (a, iL, b, iR, b0)).1 * x (a, iL, b, iR, b0)) *
              ((((List.range nL).map (fun r =>
                  khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) (glue gp_tgt) r)).sum : ℚ) +
               (((List.range nR).map (fun rR =>
                  khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) (glue gp_tgt) (nL + rR))).sum : ℚ))
            = x (a, iL, b, iR, b0) *
                (cupkEtaSign D (glue (a, iL, b, iR, b0)).1 *
                  (((List.range nL).map (fun r =>
                    khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) g_tgt r)).sum : ℚ)) +
              x (a, iL, b, iR, b0) *
                (cupkEtaSign D (glue (a, iL, b, iR, b0)).1 *
                  (((List.range nR).map (fun rR =>
                    khEdgeCoeffInt D (glue (a, iL, b, iR, b0)) g_tgt (nL + rR))).sum : ℚ)) := by
                rw [hgl_tgt']
                ring
          _ = x (a, iL, b, iR, b0) * (cupkEtaSign D g_tgt.1 * termL (a, iL, b, iR, b0)) +
              x (a, iL, b, iR, b0) * (cupkEtaSign D g_tgt.1 * termR (a, iL, b, iR, b0)) := by
                rw [← hEL, ← hER]
          _ = cupkEtaSign D g_tgt.1 * (x (a, iL, b, iR, b0) * termL (a, iL, b, iR, b0)) +
              cupkEtaSign D g_tgt.1 * (x (a, iL, b, iR, b0) * termR (a, iL, b, iR, b0)) := by
                ring

      let objsLm1 := khGetObjs UL (a' - 1)
      let c0L (iL : ℕ) : ℕ := (khCyclesOfMatchings ((objsLm1.getD iL ([], 0)).1) MR1).length
      let T_L : Finset CpucPairGen :=
        (Finset.range objsLm1.length).biUnion (fun iL =>
          (Finset.range (1 <<< c0L iL)).image (fun b0 => (a' - 1, iL, b', jR, b0)))
      let rawL (gp : CpucPairGen) : ℚ :=
        let (_, iL, _, _, b0) := gp
        x (a' - 1, iL, b', jR, b0) *
          closedPairMap B ((objsLm1.getD iL ([], 0)).1) ML1 MR1
            (tangleDiffEntry UL (a' - 1) iL jL) b0 b1

      have hSumL_bi : ((List.range objsLm1.length).map (fun iL =>
          ((List.range (1 <<< c0L iL)).map (fun b0 =>
            x (a' - 1, iL, b', jR, b0) *
              closedPairMap B ((objsLm1.getD iL ([], 0)).1) ML1 MR1
                (tangleDiffEntry UL (a' - 1) iL jL) b0 b1)).sum)).sum =
          ∑ gp ∈ T_L, rawL gp := by
        rw [h_range_sum]
        have hdisj : ∀ i₁ ∈ Finset.range objsLm1.length, ∀ i₂ ∈ Finset.range objsLm1.length,
            i₁ ≠ i₂ →
            Disjoint ((Finset.range (1 <<< c0L i₁)).image (fun b0 => (a' - 1, i₁, b', jR, b0)))
                     ((Finset.range (1 <<< c0L i₂)).image (fun b0 => (a' - 1, i₂, b', jR, b0))) := by
          intro i₁ _ i₂ _ hne
          rw [Finset.disjoint_left]
          intro gp h₁ h₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
          simp only [Prod.mk.injEq] at heq
          exact hne heq.2.1.symm
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl (fun iL _ => ?_)
        rw [h_range_sum, Finset.sum_image (fun b0₁ _ b0₂ _ heq => by
          simp only [Prod.mk.injEq] at heq; exact heq.2.2.2.2)]

      have hSumL_eq : ∑ gp ∈ S_pair, x gp * termL gp = ∑ gp ∈ T_L, rawL gp := by
        let I_L := S_pair ∩ T_L
        have h1 : ∑ gp ∈ S_pair, x gp * termL gp = ∑ gp ∈ I_L, x gp * termL gp := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun gp hgp_s hnot => ?_)
          rcases gp with ⟨a, iL, b, iR, b0⟩
          dsimp only [termL]
          split_ifs with hcondL
          · exfalso
            obtain ⟨ha_eq, hb_eq_b', hiR_eq⟩ := hcondL
            rw [ha_eq, hb_eq_b', hiR_eq] at hgp_s hnot
            have hm := List.mem_toFinset.mp hgp_s
            obtain ⟨_, hiL_lt, _, hb0_lt, _⟩ := ((hGenBijs q h).2.1 _).mp hm
            have h_in_T : (a' - 1, iL, b', jR, b0) ∈ T_L :=
              Finset.mem_biUnion.mpr ⟨iL, Finset.mem_range.mpr hiL_lt,
                Finset.mem_image.mpr ⟨b0, Finset.mem_range.mpr hb0_lt, rfl⟩⟩
            exact hnot (Finset.mem_inter.mpr ⟨hgp_s, h_in_T⟩)
          · exact mul_zero _
        have h2 : ∑ gp ∈ T_L, rawL gp = ∑ gp ∈ I_L, rawL gp := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right (fun gp hgp_t hnot => ?_)
          obtain ⟨iL, _, hb0_im⟩ := Finset.mem_biUnion.mp hgp_t
          obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hb0_im
          have hnot_s : (a' - 1, iL, b', jR, b0) ∉ cpucPairGenList UL UR q h :=
            fun hm => hnot (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hgp_t⟩)
          have hx0 : x (a' - 1, iL, b', jR, b0) = 0 := by
            by_contra hnz; exact hnot_s (hx _ hnz)
          dsimp only [rawL]
          rw [hx0, zero_mul]
        rw [h1, h2]
        refine Finset.sum_congr rfl (fun gp hgp => ?_)
        obtain ⟨_, hgp_t⟩ := Finset.mem_inter.mp hgp
        obtain ⟨iL, _, hb0_im⟩ := Finset.mem_biUnion.mp hgp_t
        obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hb0_im
        dsimp only [termL, rawL]
        rw [if_pos ⟨rfl, rfl, rfl⟩]

      let objsRm1 := khGetObjs UR (b' - 1)
      let c0R (iR : ℕ) : ℕ := (khCyclesOfMatchings ((objsRm1.getD iR ([], 0)).1) ML1).length
      let T_R : Finset CpucPairGen :=
        (Finset.range objsRm1.length).biUnion (fun iR =>
          (Finset.range (1 <<< c0R iR)).image (fun b0 => (a', jL, b' - 1, iR, b0)))
      let rawR (gp : CpucPairGen) : ℚ :=
        let (_, _, _, iR, b0) := gp
        sgnR * x (a', jL, b' - 1, iR, b0) *
          closedPairMap B ((objsRm1.getD iR ([], 0)).1) MR1 ML1
            (tangleDiffEntry UR (b' - 1) iR jR) b0 b1

      have hSumR_bi : ((List.range objsRm1.length).map (fun iR =>
          ((List.range (1 <<< c0R iR)).map (fun b0 =>
            sgnR * x (a', jL, b' - 1, iR, b0) *
              closedPairMap B ((objsRm1.getD iR ([], 0)).1) MR1 ML1
                (tangleDiffEntry UR (b' - 1) iR jR) b0 b1)).sum)).sum =
          ∑ gp ∈ T_R, rawR gp := by
        rw [h_range_sum]
        have hdisj : ∀ i₁ ∈ Finset.range objsRm1.length, ∀ i₂ ∈ Finset.range objsRm1.length,
            i₁ ≠ i₂ →
            Disjoint ((Finset.range (1 <<< c0R i₁)).image (fun b0 => (a', jL, b' - 1, i₁, b0)))
                     ((Finset.range (1 <<< c0R i₂)).image (fun b0 => (a', jL, b' - 1, i₂, b0))) := by
          intro i₁ _ i₂ _ hne
          rw [Finset.disjoint_left]
          intro gp h₁ h₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
          simp only [Prod.mk.injEq] at heq
          exact hne heq.2.2.2.1.symm
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl (fun iR _ => ?_)
        rw [h_range_sum, Finset.sum_image (fun b0₁ _ b0₂ _ heq => by
          simp only [Prod.mk.injEq] at heq; exact heq.2.2.2.2)]

      have hSumR_eq : ∑ gp ∈ S_pair, x gp * termR gp = ∑ gp ∈ T_R, rawR gp := by
        let I_R := S_pair ∩ T_R
        have h1 : ∑ gp ∈ S_pair, x gp * termR gp = ∑ gp ∈ I_R, x gp * termR gp := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun gp hgp_s hnot => ?_)
          rcases gp with ⟨a, iL, b, iR, b0⟩
          dsimp only [termR]
          split_ifs with hcondR
          · exfalso
            obtain ⟨ha_eq, hb_eq, hiL_eq⟩ := hcondR
            rw [ha_eq, hb_eq, hiL_eq] at hgp_s hnot
            have hm := List.mem_toFinset.mp hgp_s
            obtain ⟨_, _, hiR_lt, hb0_lt, _⟩ := ((hGenBijs q h).2.1 _).mp hm
            have hc_sym := hMR_ML_symm a' jL (b' - 1) iR hjL_lt hiR_lt
            have hb0_lt' : b0 < 1 <<< c0R iR := by
              dsimp only [c0R, objsRm1, ML1]
              rwa [hc_sym]
            have h_in_T : (a', jL, b' - 1, iR, b0) ∈ T_R :=
              Finset.mem_biUnion.mpr ⟨iR, Finset.mem_range.mpr hiR_lt,
                Finset.mem_image.mpr ⟨b0, Finset.mem_range.mpr hb0_lt', rfl⟩⟩
            exact hnot (Finset.mem_inter.mpr ⟨hgp_s, h_in_T⟩)
          · exact mul_zero _
        have h2 : ∑ gp ∈ T_R, rawR gp = ∑ gp ∈ I_R, rawR gp := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right (fun gp hgp_t hnot => ?_)
          obtain ⟨iR, _, hb0_im⟩ := Finset.mem_biUnion.mp hgp_t
          obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hb0_im
          have hnot_s : (a', jL, b' - 1, iR, b0) ∉ cpucPairGenList UL UR q h :=
            fun hm => hnot (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hgp_t⟩)
          have hx0 : x (a', jL, b' - 1, iR, b0) = 0 := by
            by_contra hnz; exact hnot_s (hx _ hnz)
          dsimp only [rawR]
          rw [hx0, mul_zero, zero_mul]
        rw [h1, h2]
        refine Finset.sum_congr rfl (fun gp hgp => ?_)
        obtain ⟨_, hgp_t⟩ := Finset.mem_inter.mp hgp
        obtain ⟨iR, _, hb0_im⟩ := Finset.mem_biUnion.mp hgp_t
        obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hb0_im
        dsimp only [termR, rawR]
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        ring

      have hRHS_eval : Φ (cpucPairDiff UL UR q x) g_tgt =
          cupkEtaSign D g_tgt.1 * (∑ gp ∈ T_L, rawL gp + ∑ gp ∈ T_R, rawR gp) := by
        have hcond_tgt : ((allValidLeeGens D).contains g_tgt &&
            khIntEq (leeQuantumGrading D g_tgt) q) = true :=
          Bool.and_eq_true_iff.mpr ⟨hg_tgt_cont, (hIntEq _ _).mpr hg_tgt_q⟩
        have hgp_tgt_cont : (cpucPairGenList UL UR q (a' + b')).contains gp_tgt = true := by
          rw [hab']; exact List.contains_iff_mem.mpr hgp_tgt_mem'
        dsimp only [Φ]
        rw [if_pos hcond_tgt, hsp_tgt]
        unfold cpucPairDiff
        dsimp only
        rw [if_pos hgp_tgt_cont, hUL_fr, hSumL_bi, hSumR_bi]

      rw [hLHS_sum, Finset.sum_congr rfl hTerm_eq, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hSumL_eq, hSumR_eq, ← mul_add, hRHS_eval]
    · have h1 : khDiff D (Φ x) g_tgt = 0 := by
        by_contra hnz; exact hg_ok (hLHS_ch g_tgt hnz)
      have h2 : Φ (cpucPairDiff UL UR q x) g_tgt = 0 := by
        by_contra hnz; exact hg_ok (hRHS_ch g_tgt hnz)
      rw [h1, h2]

  constructor
  · rintro ⟨x, hx_ch, hx_coc, hx_ncob⟩
    refine ⟨Φ x, hPhi_ch iMid x hx_ch, ?_, ?_⟩
    · rw [hIntertwine iMid x hx_ch, hx_coc, hPhi_zero]
    · rintro ⟨y', hy'_ch, hy'_eq⟩
      let y := Ψ y'
      have hy_ch : IsCpucPairChain UL UR q (iMid - 1) y := hPsi_ch (iMid - 1) y' hy'_ch
      have hPhi_y : Φ y = y' := hPhi_Psi (iMid - 1) y' hy'_ch
      have h_dy_eq : Φ (cpucPairDiff UL UR q y) = Φ x := by
        rw [← hIntertwine (iMid - 1) y hy_ch, hPhi_y, hy'_eq]
      have h_eq : cpucPairDiff UL UR q y = x := by
        have h_d1 : IsCpucPairChain UL UR q iMid (cpucPairDiff UL UR q y) := by
          have := hPairDiff_ch (iMid - 1) y hy_ch
          have hi : iMid - 1 + 1 = iMid := sub_add_cancel iMid 1
          rwa [hi] at this
        rw [← hPsi_Phi iMid (cpucPairDiff UL UR q y) h_d1, h_dy_eq, hPsi_Phi iMid x hx_ch]
      exact hx_ncob ⟨y, hy_ch, h_eq⟩
  · intro hEx w' hw'_ch hw'_coc
    let w := Ψ w'
    have hw_ch : IsCpucPairChain UL UR q iMid w := hPsi_ch iMid w' hw'_ch
    have hPhi_w : Φ w = w' := hPhi_Psi iMid w' hw'_ch
    have hw_coc : cpucPairDiff UL UR q w = 0 := by
      have h_dw_ch := hPairDiff_ch iMid w hw_ch
      have h_Phi_dw : Φ (cpucPairDiff UL UR q w) = Φ 0 := by
        rw [← hIntertwine iMid w hw_ch, hPhi_w, hw'_coc, hPhi_zero]
      have h0_ch : IsCpucPairChain UL UR q (iMid + 1) 0 := fun _ hnz => absurd rfl hnz
      rw [← hPsi_Phi (iMid + 1) (cpucPairDiff UL UR q w) h_dw_ch, h_Phi_dw,
          hPsi_Phi (iMid + 1) 0 h0_ch]
    obtain ⟨u, hu_ch, hu_eq⟩ := hEx w hw_ch hw_coc
    refine ⟨Φ u, hPhi_ch (iMid - 1) u hu_ch, ?_⟩
    rw [hIntertwine (iMid - 1) u hu_ch, hu_eq, hPhi_w]


theorem closed_pair_and_unreduced_cube_equiv : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec →
    ∀ (crsL crsR : PlanarDiagram) (csign : List Bool)
      (wLo wHi minHR maxHR q iMid : ℤ) (T_tildeL : KhTangleComplex),
      isCheckerboardColoredBool (crsL ++ crsR) csign = true →
      (∀ d ∈ (khScanTangle5 crsR none).degs, minHR ≤ d.h ∧ d.h ≤ maxHR) →
      wLo - 1 ≤ iMid - 1 - maxHR →
      iMid + 1 - minHR ≤ wHi + 1 →
      let B := subFrontier crsL
      let col := subFrontierCol crsL (csign.take crsL.length)
      TangleHomotopyEquiv B col T_tildeL (khScanUnreduced crsL) →
      TangleHomotopyEquiv B col (khScanTangle5 crsR none) (khScanUnreduced crsR) →
      (khScanTangle5 crsL (some (wLo, wHi))).frontier = T_tildeL.frontier →
      (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi + 1 →
        khGetObjs (khScanTangle5 crsL (some (wLo, wHi))) a = khGetObjs T_tildeL a) →
      (∀ a : ℤ, wLo - 1 ≤ a → a ≤ wHi →
        khGetDiff (khScanTangle5 crsL (some (wLo, wHi))) a = khGetDiff T_tildeL a) →
      let E := khClosedPairThreeTerm
        (khScanTangle5 crsL (some (wLo, wHi))) (wLo - 1) (wHi + 1)
        (khScanTangle5 crsR none) q iMid
      (KhThreeTermNonzeroCoh E → HasNonzeroKhClass (crsL ++ crsR) iMid q) ∧
      (KhThreeTermExact E → IsExactKhAt (crsL ++ crsR) iMid q) :=
by
  intro hTF hUF hCob crsL crsR csign wLo wHi minHR maxHR q iMid T_tildeL
    h_cb h_suppR h_winLo h_winHi B col hEqL hEqR hFrL hObjL hDiffL E
  let D := crsL ++ crsR
  let n := D.length
  let req := (List.range (2 * n)).map (fun k => k + 1)
  let csL := csign.take crsL.length
  let csR := csign.drop crsL.length

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have h_cb_in := h_cb
  unfold isCheckerboardColoredBool at h_cb_in
  dsimp only at h_cb_in
  have h_cb123 := (Bool.and_eq_true _ _).mp h_cb_in
  have h_cb12 := (Bool.and_eq_true _ _).mp h_cb123.1
  have h_cb1 := (Bool.and_eq_true _ _).mp h_cb12.1
  have h_len_cs : csign.length = D.length := beq_iff_eq.mp h_cb1.2
  have h_s_true : sortNatList (khColoredPortArcs D csign true) = req := beq_iff_eq.mp h_cb12.2
  have h_s_false : sortNatList (khColoredPortArcs D csign false) = req := beq_iff_eq.mp h_cb123.2

  have h_len_D : D.length = crsL.length + crsR.length := List.length_append
  have h_len_csL : csL.length = crsL.length :=
    List.length_take_of_le (by omega)
  have h_len_csR : csR.length = crsR.length := by
    simp only [csR, List.length_drop]
    omega
  have h_cs_split : csL ++ csR = csign := List.take_append_drop crsL.length csign

  have h_port_split : ∀ colB : Bool,
      khColoredPortArcs D csign colB =
        khColoredPortArcs crsL csL colB ++ khColoredPortArcs crsR csR colB := by
    intro colB
    change khColoredPortArcs (crsL ++ crsR) csign colB = _
    rw [← h_cs_split]
    unfold khColoredPortArcs
    rw [List.zip_append h_len_csL.symm, List.flatMap_append]

  have h_req_nodup : req.Nodup :=
    List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range

  have h_perm_true : (khColoredPortArcs D csign true).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign true)).symm
    rw [h_s_true] at hp
    exact hp

  have h_perm_false : (khColoredPortArcs D csign false).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign false)).symm
    rw [h_s_false] at hp
    exact hp

  have h_nodup_true_D : (khColoredPortArcs D csign true).Nodup :=
    h_perm_true.nodup_iff.mpr h_req_nodup
  have h_nodup_false_D : (khColoredPortArcs D csign false).Nodup :=
    h_perm_false.nodup_iff.mpr h_req_nodup

  rw [h_port_split true] at h_nodup_true_D
  rw [h_port_split false] at h_nodup_false_D
  have h_nd_t := List.nodup_append.mp h_nodup_true_D
  have h_nd_f := List.nodup_append.mp h_nodup_false_D

  have hSubL : IsSubCheckerboard crsL csL := ⟨h_len_csL, h_nd_t.1, h_nd_f.1⟩
  have hSubR : IsSubCheckerboard crsR csR := ⟨h_len_csR, h_nd_t.2.1, h_nd_f.2.1⟩

  have hStep2 := cpuc_windowed_three_term_transfer hTF hCob crsL (khScanTangle5 crsR none)
    T_tildeL B col wLo wHi minHR maxHR q iMid hEqL.1 hEqR.1 h_suppR h_winLo h_winHi
    hFrL hObjL hDiffL
  have hStep3 := cpuc_pair_homotopy_transfer hTF hCob B col
    T_tildeL (khScanUnreduced crsL) (khScanTangle5 crsR none) (khScanUnreduced crsR)
    q iMid hEqL hEqR
  have hSpecL : CpucUnreducedSpec crsL (subFrontierCol crsL csL) :=
    cpuc_unreduced_subtangle_characterization hTF hUF hCob crsL csL hSubL
  have hSpecR : CpucUnreducedSpec crsR (subFrontierCol crsR csR) :=
    cpuc_unreduced_subtangle_characterization hTF hUF hCob crsR csR hSubR
  have hStep5 := cpuc_unreduced_pair_to_cube_khovanov hTF hUF hCob crsL crsR csign q iMid
    h_cb hSpecL hSpecR

  exact ⟨fun hCoh => hStep5.1 (hStep3.1 (hStep2.1 hCoh)),
         fun hEx => hStep5.2 (hStep3.2 (hStep2.2 hEx))⟩


theorem ordered_tangle_split_soundness (crsL crsR : PlanarDiagram) (csign : List Bool)
    (wLo wHi minHR maxHR q iMid : ℤ)
    (h_cb : isCheckerboardColoredBool (crsL ++ crsR) csign = true)
    (h_suppR : ∀ d ∈ (khScanTangle5 crsR none).degs, minHR ≤ d.h ∧ d.h ≤ maxHR)
    (h_winLo : wLo - 1 ≤ iMid - 1 - maxHR)
    (h_winHi : iMid + 1 - minHR ≤ wHi + 1) :
    let TL := khScanTangle5 crsL (some (wLo, wHi))
    let TR := khScanTangle5 crsR none
    let E := khClosedPairThreeTerm TL (wLo - 1) (wHi + 1) TR q iMid
    (KhThreeTermNonzeroCoh E → HasNonzeroKhClass (crsL ++ crsR) iMid q) ∧
    (KhThreeTermExact E → IsExactKhAt (crsL ++ crsR) iMid q) :=
by
  let D := crsL ++ crsR
  let n := D.length
  let req := (List.range (2 * n)).map (fun k => k + 1)
  let csL := csign.take crsL.length
  let csR := csign.drop crsL.length

  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have h_ins_sorted : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys hpw
    induction ys with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortedNat
        cases hxy : Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hpw.2⟩
          have hz' := (h_ins_perm x ys).subset hz
          rcases List.mem_cons.mp hz' with hzx | hzy
          · have := (h_ble_f x y).mp hxy; omega
          · exact hpw.1 z hzy
        · simp only [↓reduceIte]
          rw [List.pairwise_cons]
          have hle : x ≤ y := (h_ble_t x y).mp hxy
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hle
          · exact le_trans hle (hpw.1 z hzy)

  have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact h_ins_sorted x (sortNatList xs) ih

  have h_dedup_spec : ∀ ys : List ℕ, List.Pairwise (· ≤ ·) ys →
      List.Pairwise (· < ·) (khDedupSortedNat ys) ∧
      ∀ a : ℕ, (a ∈ khDedupSortedNat ys ↔ a ∈ ys) := by
    intro ys
    induction ys with
    | nil =>
        intro _
        simp [khDedupSortedNat]
    | cons x rest ih =>
        intro hpw
        cases rest with
        | nil => simp [khDedupSortedNat]
        | cons y tl =>
            rw [List.pairwise_cons] at hpw
            obtain ⟨ih_lt, ih_mem⟩ := ih hpw.2
            have hxy_le : x ≤ y := hpw.1 y List.mem_cons_self
            unfold khDedupSortedNat
            cases hbeq : Nat.beq x y
            · have hne : x ≠ y := by
                intro h
                subst h
                simp at hbeq
              have hlt : x < y := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
              refine ⟨⟨fun z hz => ?_, ih_lt⟩, fun a => by simp only [List.mem_cons, ih_mem]⟩
              rw [ih_mem, List.mem_cons] at hz
              rcases hz with rfl | hztl
              · exact hlt
              · have hyz : y ≤ z := (List.pairwise_cons.mp hpw.2).1 z hztl
                omega
            · have heq : x = y := Nat.eq_of_beq_eq_true hbeq
              subst heq
              simp only [↓reduceIte]
              refine ⟨ih_lt, fun a => ?_⟩
              rw [ih_mem]
              simp only [List.mem_cons]
              exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => Or.inl h1) id⟩

  have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hmem
        cases l₂ with
        | nil => rfl
        | cons b bs =>
            cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l₂ hpw1 hpw2 hmem
        cases l₂ with
        | nil =>
            cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
              have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
              rcases List.mem_cons.mp ha with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hb with rfl | hbas
                · rfl
                · have h1 := hpw2.1 a habs
                  have h2 := hpw1.1 b hbas
                  omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa : a < x := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa : a < x := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  have h_subFrontier_spec : ∀ crs : PlanarDiagram,
      List.Pairwise (· < ·) (subFrontier crs) ∧
      ∀ a : ℕ, (a ∈ subFrontier crs ↔ (diagramAllArcsFlat crs).count a = 1) := by
    intro crs
    unfold subFrontier
    have h_dd := h_dedup_spec (sortNatList (diagramAllArcsFlat crs))
      (h_sort_sorted (diagramAllArcsFlat crs))
    refine ⟨h_dd.1.filter _, fun a => ?_⟩
    rw [List.mem_filter, h_dd.2, (h_sort_perm (diagramAllArcsFlat crs)).mem_iff]
    constructor
    · rintro ⟨_, hbeq⟩
      exact Nat.eq_of_beq_eq_true hbeq
    · intro hcnt
      refine ⟨List.count_pos_iff.mp (by omega), ?_⟩
      rw [hcnt]
      rfl

  have h_count_arcs : ∀ (crs : PlanarDiagram) (cs : List Bool),
      cs.length = crs.length →
      ∀ a : ℕ, (diagramAllArcsFlat crs).count a =
        (khColoredPortArcs crs cs true).count a + (khColoredPortArcs crs cs false).count a := by
    intro crs
    induction crs with
    | nil =>
        intro cs _ a
        simp [diagramAllArcsFlat, khColoredPortArcs]
    | cons c ds ih =>
        intro cs hlen a
        cases cs with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih_a := ih ss hlen a
            cases s
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]
              omega
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]
              omega

  have h_cb_in := h_cb
  unfold isCheckerboardColoredBool at h_cb_in
  dsimp only at h_cb_in
  have h_cb123 := (Bool.and_eq_true _ _).mp h_cb_in
  have h_cb12 := (Bool.and_eq_true _ _).mp h_cb123.1
  have h_cb1 := (Bool.and_eq_true _ _).mp h_cb12.1
  have h_len_cs : csign.length = D.length := beq_iff_eq.mp h_cb1.2
  have h_s_true : sortNatList (khColoredPortArcs D csign true) = req := beq_iff_eq.mp h_cb12.2
  have h_s_false : sortNatList (khColoredPortArcs D csign false) = req := beq_iff_eq.mp h_cb123.2

  have h_len_D : D.length = crsL.length + crsR.length := List.length_append
  have h_len_csL : csL.length = crsL.length :=
    List.length_take_of_le (by omega)
  have h_len_csR : csR.length = crsR.length := by
    simp only [csR, List.length_drop]
    omega
  have h_cs_split : csL ++ csR = csign := List.take_append_drop crsL.length csign

  have h_port_split : ∀ colB : Bool,
      khColoredPortArcs D csign colB =
        khColoredPortArcs crsL csL colB ++ khColoredPortArcs crsR csR colB := by
    intro colB
    change khColoredPortArcs (crsL ++ crsR) csign colB = _
    rw [← h_cs_split]
    unfold khColoredPortArcs
    rw [List.zip_append h_len_csL.symm, List.flatMap_append]

  have h_req_nodup : req.Nodup :=
    List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range

  have h_perm_true : (khColoredPortArcs D csign true).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign true)).symm
    rw [h_s_true] at hp
    exact hp

  have h_perm_false : (khColoredPortArcs D csign false).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign false)).symm
    rw [h_s_false] at hp
    exact hp

  have h_nodup_true_D : (khColoredPortArcs D csign true).Nodup :=
    h_perm_true.nodup_iff.mpr h_req_nodup
  have h_nodup_false_D : (khColoredPortArcs D csign false).Nodup :=
    h_perm_false.nodup_iff.mpr h_req_nodup

  rw [h_port_split true] at h_nodup_true_D
  rw [h_port_split false] at h_nodup_false_D
  have h_nd_t := List.nodup_append.mp h_nodup_true_D
  have h_nd_f := List.nodup_append.mp h_nodup_false_D

  have hSubL : IsSubCheckerboard crsL csL := ⟨h_len_csL, h_nd_t.1, h_nd_f.1⟩
  have hSubR : IsSubCheckerboard crsR csR := ⟨h_len_csR, h_nd_t.2.1, h_nd_f.2.1⟩

  have h_cnt_true : ∀ a : ℕ,
      (khColoredPortArcs crsL csL true).count a + (khColoredPortArcs crsR csR true).count a =
        req.count a := by
    intro a
    rw [← List.count_append, ← h_port_split true]
    exact h_perm_true.count_eq a

  have h_cnt_false : ∀ a : ℕ,
      (khColoredPortArcs crsL csL false).count a + (khColoredPortArcs crsR csR false).count a =
        req.count a := by
    intro a
    rw [← List.count_append, ← h_port_split false]
    exact h_perm_false.count_eq a

  have h_req_le1 : ∀ a : ℕ, req.count a ≤ 1 := by
    intro a
    rw [h_req_nodup.count]
    split_ifs <;> omega

  have hFrontEq : subFrontier crsL = subFrontier crsR := by
    apply h_strict_eq _ _ (h_subFrontier_spec crsL).1 (h_subFrontier_spec crsR).1
    intro a
    rw [(h_subFrontier_spec crsL).2, (h_subFrontier_spec crsR).2]
    have hcL := h_count_arcs crsL csL h_len_csL a
    have hcR := h_count_arcs crsR csR h_len_csR a
    have ht := h_cnt_true a
    have hf := h_cnt_false a
    have hr := h_req_le1 a
    omega

  have hColFlip : ∀ a ∈ subFrontier crsL,
      subFrontierCol crsR csR a = !subFrontierCol crsL csL a := by
    intro a ha
    have hcL1 : (diagramAllArcsFlat crsL).count a = 1 := (h_subFrontier_spec crsL).2 a |>.mp ha
    have hcL := h_count_arcs crsL csL h_len_csL a
    have ht := h_cnt_true a
    have hf := h_cnt_false a
    have hr := h_req_le1 a
    have h_sum1 : (khColoredPortArcs crsL csL true).count a +
        (khColoredPortArcs crsR csR true).count a = 1 := by omega
    unfold subFrontierCol
    cases hL : (khColoredPortArcs crsL csL true).contains a <;>
      cases hR : (khColoredPortArcs crsR csR true).contains a
    · exfalso
      have hnL : (khColoredPortArcs crsL csL true).count a = 0 := by
        by_contra hpos
        have hm : a ∈ khColoredPortArcs crsL csL true := List.count_pos_iff.mp (by omega)
        rw [List.contains_iff_mem.mpr hm] at hL
        cases hL
      have hnR : (khColoredPortArcs crsR csR true).count a = 0 := by
        by_contra hpos
        have hm : a ∈ khColoredPortArcs crsR csR true := List.count_pos_iff.mp (by omega)
        rw [List.contains_iff_mem.mpr hm] at hR
        cases hR
      omega
    · rfl
    · rfl
    · exfalso
      have hpL : 0 < (khColoredPortArcs crsL csL true).count a :=
        List.count_pos_iff.mpr (List.contains_iff_mem.mp hL)
      have hpR : 0 < (khColoredPortArcs crsR csR true).count a :=
        List.count_pos_iff.mpr (List.contains_iff_mem.mp hR)
      omega

  let B := subFrontier crsL
  let col := subFrontierCol crsL csL
  let colR := subFrontierCol crsR csR

  have h_valid_flip : ∀ T : KhTangleComplex,
      ValidTangleComplex B colR T → ValidTangleComplex B col T := by
    intro T ⟨hFr, ⟨hPwB, hLenColR⟩, hPwD, hNonEmp, hObjs, hDiff⟩
    have h_f1 : B.filter colR = B.filter (fun x => !col x) :=
      List.filter_congr (fun x hx => hColFlip x hx)
    have h_f2 : B.filter (fun x => !colR x) = B.filter col :=
      List.filter_congr (fun x hx => by dsimp only [colR, col]; rw [hColFlip x hx, Bool.not_not])
    rw [h_f1, h_f2] at hLenColR
    refine ⟨hFr, ⟨hPwB, hLenColR.symm⟩, hPwD, hNonEmp, ?_, hDiff⟩
    intro h obj hobj
    obtain ⟨hSortM, hFlatM, hPairsM⟩ := hObjs h obj hobj
    refine ⟨hSortM, hFlatM, ?_⟩
    intro p hp
    obtain ⟨hlt, hneq⟩ := hPairsM p hp
    have hp1_in : p.1 ∈ B := by
      rw [← hFlatM, (h_sort_perm _).mem_iff, List.mem_flatMap]
      exact ⟨p, hp, by simp⟩
    have hp2_in : p.2 ∈ B := by
      rw [← hFlatM, (h_sort_perm _).mem_iff, List.mem_flatMap]
      exact ⟨p, hp, by simp⟩
    dsimp only [colR] at hneq
    rw [hColFlip p.1 hp1_in, hColFlip p.2 hp2_in] at hneq
    exact ⟨hlt, fun heq => hneq (congrArg Bool.not heq)⟩

  have h_equiv_flip : ∀ T₁ T₂ : KhTangleComplex,
      TangleHomotopyEquiv B colR T₁ T₂ → TangleHomotopyEquiv B col T₁ T₂ := by
    intro T₁ T₂ ⟨hV1, hV2, hRest⟩
    exact ⟨h_valid_flip T₁ hV1, h_valid_flip T₂ hV2, hRest⟩

  obtain ⟨hTF, hUF⟩ := kh_trie_frac_and_uf_foundations
  have hCob : BipartiteCobordismSpec := bipartite_dotted_cobordism_algebra hTF hUF
  obtain ⟨T_tildeL, hEqL, hFrL, hObjL, hDiffL⟩ :=
    (tangle_scan_homotopy_and_window_commutation hTF hCob crsL csL hSubL).2 wLo wHi
  have hEqR_raw := (tangle_scan_homotopy_and_window_commutation hTF hCob crsR csR hSubR).1
  rw [← hFrontEq] at hEqR_raw
  have hEqR : TangleHomotopyEquiv B col (khScanTangle5 crsR none) (khScanUnreduced crsR) :=
    h_equiv_flip _ _ hEqR_raw

  exact closed_pair_and_unreduced_cube_equiv hTF hUF hCob crsL crsR csign
    wLo wHi minHR maxHR q iMid T_tildeL h_cb h_suppR h_winLo h_winHi
    hEqL hEqR hFrL hObjL hDiffL


theorem kh_wf_tangle5_preservation : TrieAndFracSpec →
    WellFormedTangle5 khEmptyTangle ∧
    (∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      WellFormedTangle5 T → WellFormedTangle5 (khAttachUnreducedStep T c win)) ∧
    (∀ (T : KhTangleComplex) (h : ℤ),
      WellFormedTangle5 T → WellFormedTangle5 (khGaussianEliminateDeg5 T h)) ∧
    (∀ (T : KhTangleComplex),
      WellFormedTangle5 T → khValidDiffSrcBool T = true) :=
by
  intro hTF
  rcases hTF with ⟨hCanEmpty, hCanSet, hCan2Empty, hCan2Set,
    hGetSet, hGet2Set2, hGet4Set4, _, _, _, hToList, hEncInj, hIntLe, hIntEq, _⟩

  have hFoldInv : ∀ {α σ : Type} (Inv : σ → Prop) (f : σ → α → σ) (xs : List α) (st : σ),
      Inv st → (∀ s x, x ∈ xs → Inv s → Inv (f s x)) → Inv (xs.foldl f st) := by
    intro α σ Inv f xs
    induction xs with
    | nil => intro st hst _; exact hst
    | cons x xs ih =>
        intro st hst hstep
        exact ih (f st x) (hstep st x List.mem_cons_self hst)
          (fun s y hy hs => hstep s y (List.mem_cons_of_mem x hy) hs)

  have hIntEqF : ∀ a b : ℤ, khIntEq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hIntEq]

  have hIntLeF : ∀ a b : ℤ, khIntLe a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, hIntLe]
    omega

  
  have hNorm : ∀ (pos : Bool) (n d : ℕ),
      khFracIsZero (khFracNormSigned pos n d) = true ∨
        IsReducedPosFrac (khFracNormSigned pos n d) := by
    intro pos n d
    unfold khFracNormSigned
    cases h0 : (Nat.beq n 0 || Nat.beq d 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Bool.or_eq_false_iff] at h0
      have hn0 : n ≠ 0 := fun h => by subst h; simp at h0
      have hd0 : d ≠ 0 := fun h => by subst h; simp at h0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      cases hd1 : Nat.beq d 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hg1 : Nat.beq (Nat.gcd n d) 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          right
          let g := Nat.gcd n d
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hn_pos
          have hgn : g ∣ n := Nat.gcd_dvd_left n d
          have hgd : g ∣ d := Nat.gcd_dvd_right n d
          have hng_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn_pos hgn) hg_pos
          have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hgd) hg_pos
          refine ⟨hng_pos, hdg_pos, ?_⟩
          let k := Nat.gcd (n / g) (d / g)
          have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left (d / g) hng_pos
          obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (n / g) (d / g)
          obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (n / g) (d / g)
          have hkn : k * g ∣ n := ⟨a, by
            have h1 := Nat.div_mul_cancel hgn
            rw [← h1, ha]
            ring⟩
          have hkd : k * g ∣ d := ⟨b, by
            have h1 := Nat.div_mul_cancel hgd
            rw [← h1, hb]
            ring⟩
          have hkg_le : k * g ≤ g := Nat.le_of_dvd hg_pos (Nat.dvd_gcd hkn hkd)
          nlinarith
        · simp only [↓reduceIte]
          right
          exact ⟨hn_pos, hd_pos, Nat.beq_eq.mp hg1⟩
      · simp only [↓reduceIte]
        right
        exact ⟨hn_pos, le_rfl, Nat.gcd_one_right n⟩
    · exact Or.inl rfl

  have hFracMul : ∀ a b : KhFrac,
      khFracIsZero (khFracMul a b) = true ∨ IsReducedPosFrac (khFracMul a b) := by
    intro a b
    unfold khFracMul
    cases (Nat.beq a.2.1 0 || Nat.beq b.2.1 0)
    · exact hNorm _ _ _
    · exact Or.inl rfl

  have hFracAdd : ∀ a b : KhFrac,
      (khFracIsZero a = true ∨ IsReducedPosFrac a) →
      (khFracIsZero b = true ∨ IsReducedPosFrac b) →
      (khFracIsZero (khFracAdd a b) = true ∨ IsReducedPosFrac (khFracAdd a b)) := by
    rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ha hb
    unfold khFracAdd
    try dsimp only
    cases hna : Nat.beq na 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hnb : Nat.beq nb 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> first | exact hNorm _ _ _ | exact Or.inl rfl
      · simp only [↓reduceIte]; exact ha
    · simp only [↓reduceIte]; exact hb

  let IsReducedPosFracTrie (t : KhNatTrie KhFrac) : Prop :=
    IsCanonicalTrie t ∧ ∀ m v, khTrieGet t m = some v → IsReducedPosFrac v

  have hRedEmpty : IsReducedPosFracTrie .empty :=
    ⟨hCanEmpty, fun _ _ h => by cases h⟩

  have hRedUpd : ∀ (t : KhNatTrie KhFrac) (m : ℕ) (nv : KhFrac),
      IsReducedPosFracTrie t →
      (khFracIsZero nv = true ∨ IsReducedPosFrac nv) →
      IsReducedPosFracTrie
        (if khFracIsZero nv then khTrieSet t m none else khTrieSet t m (some nv)) := by
    intro t m nv ht hnv
    cases hz : khFracIsZero nv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hred : IsReducedPosFrac nv := by
        rcases hnv with h | h
        · rw [hz] at h; cases h
        · exact h
      refine ⟨hCanSet t m (some nv) ht.1, fun k w hk => ?_⟩
      rw [hGetSet] at hk
      by_cases hkm : k = m
      · simp only [hkm, ↓reduceIte, Option.some.injEq] at hk
        rw [← hk]; exact hred
      · simp only [hkm, ↓reduceIte] at hk
        exact ht.2 k w hk
    · simp only [↓reduceIte]
      refine ⟨hCanSet t m none ht.1, fun k w hk => ?_⟩
      rw [hGetSet] at hk
      by_cases hkm : k = m
      · simp only [hkm, ↓reduceIte] at hk; cases hk
      · simp only [hkm, ↓reduceIte] at hk
        exact ht.2 k w hk

  have hAddLc : ∀ (t : KhNatTrie KhFrac) (items : KhCobLinComb) (scale : KhFrac),
      IsReducedPosFracTrie t → IsReducedPosFracTrie (khAddLinCombTrie t items scale) := by
    intro t items scale ht
    unfold khAddLinCombTrie
    cases khFracIsZero scale
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine hFoldInv IsReducedPosFracTrie _ items t ht ?_
      rintro acc ⟨m, v⟩ _ hacc
      have hcur : khFracIsZero ((khTrieGet acc m).getD khFracZero) = true ∨
          IsReducedPosFrac ((khTrieGet acc m).getD khFracZero) := by
        cases hg : khTrieGet acc m with
        | none => exact Or.inl rfl
        | some w => exact Or.inr (hacc.2 m w hg)
      exact hRedUpd acc m _ hacc (hFracAdd _ _ hcur (hFracMul scale v))
    · simp only [↓reduceIte]; exact ht

  have hCanLc : ∀ (t : KhNatTrie KhFrac),
      IsReducedPosFracTrie t → (khTrieToList t).isEmpty = false →
      IsCanonicalCobLc (khTrieToList t) := by
    intro t ht hne
    exact ⟨List.isEmpty_eq_false_iff.mp hne, t, ht.1, ht.2, rfl⟩

  have hFilterFind : ∀ {α : Type} (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = true → q x = true) → (xs.filter q).find? p = xs.find? p := by
    intro α xs p q
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro himp
        simp only [List.filter_cons]
        cases hq : q x
        · have hp : p x = false := by
            cases hpx : p x
            · rfl
            · have := himp x List.mem_cons_self hpx
              rw [hq] at this; cases this
          simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, hp]
          exact ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
        · simp only [↓reduceIte, List.find?_cons]
          cases p x
          · exact ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
          · rfl

  have hInsertMem : ∀ (dNew : KhTangleDeg) (xs : List KhTangleDeg) (y : KhTangleDeg),
      y ∈ khInsertDeg dNew xs → y = dNew ∨ y ∈ xs := by
    intro dNew xs
    induction xs with
    | nil =>
        intro y hy
        exact Or.inl (List.mem_singleton.mp hy)
    | cons x rest ih =>
        intro y hy
        unfold khInsertDeg at hy
        cases hle : khIntLe dNew.h x.h <;> rw [hle] at hy
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
          rcases hy with rfl | h2
          · exact Or.inr List.mem_cons_self
          · rcases ih y h2 with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem x hr)
        · simp only [↓reduceIte, List.mem_cons] at hy
          rcases hy with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mpr h2)

  have hInsertPw : ∀ (dNew : KhTangleDeg) (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      (∀ x ∈ xs, x.h ≠ dNew.h) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khInsertDeg dNew xs) := by
    intro dNew xs
    induction xs with
    | nil => intro _ _; exact List.pairwise_singleton _ _
    | cons x rest ih =>
        intro hpw hne
        rw [List.pairwise_cons] at hpw
        obtain ⟨hx_lt, hpw_rest⟩ := hpw
        unfold khInsertDeg
        cases hle : khIntLe dNew.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          have hlt : x.h < dNew.h := (hIntLeF dNew.h x.h).mp hle
          refine ⟨fun y hy => ?_, ih hpw_rest (fun y hy => hne y (List.mem_cons_of_mem x hy))⟩
          rcases hInsertMem dNew rest y hy with rfl | hr
          · exact hlt
          · exact hx_lt y hr
        · simp only [↓reduceIte, List.pairwise_cons]
          have hle' : dNew.h ≤ x.h := (hIntLe dNew.h x.h).mp hle
          have hne_x : x.h ≠ dNew.h := hne x List.mem_cons_self
          have hlt : dNew.h < x.h := by omega
          refine ⟨fun y hy => ?_, hx_lt, hpw_rest⟩
          rcases List.mem_cons.mp hy with rfl | hr
          · exact hlt
          · exact lt_trans hlt (hx_lt y hr)

  have hSetDegWf : ∀ (degs : List KhTangleDeg) (h : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) degs →
      (∀ d ∈ degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
      List.Pairwise (fun d1 d2 => d1.h < d2.h) (khSetDeg degs h objs diff) ∧
      (∀ d ∈ khSetDeg degs h objs diff, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) := by
    intro degs h objs diff hpw hne
    unfold khSetDeg
    try dsimp only
    let filtered := degs.filter (fun d => !khIntEq d.h h)
    have hpw_f : List.Pairwise (fun d1 d2 => d1.h < d2.h) filtered := hpw.filter _
    have hne_f : ∀ d ∈ filtered, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true) :=
      fun d hd => hne d (List.mem_filter.mp hd).1
    have hdh_f : ∀ d ∈ filtered, d.h ≠ h := by
      intro d hd
      have hb := (List.mem_filter.mp hd).2
      rw [Bool.not_eq_true'] at hb
      exact (hIntEqF d.h h).mp hb
    cases hemp : (objs.isEmpty && diff.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hInsertPw ⟨h, objs, diff⟩ filtered hpw_f hdh_f, fun d hd => ?_⟩
      rcases hInsertMem ⟨h, objs, diff⟩ filtered d hd with rfl | hf
      · rintro ⟨ho, hdf⟩
        try dsimp only at ho hdf
        rw [ho, hdf] at hemp; cases hemp
      · exact hne_f d hf
    · simp only [↓reduceIte]
      exact ⟨hpw_f, hne_f⟩

  have hInsertFindSame : ∀ (dNew : KhTangleDeg) (xs : List KhTangleDeg),
      (∀ x ∈ xs, khIntEq x.h dNew.h = false) →
      (khInsertDeg dNew xs).find? (fun d => khIntEq d.h dNew.h) = some dNew := by
    intro dNew xs
    induction xs with
    | nil =>
        intro _
        unfold khInsertDeg
        simp only [List.find?_cons, (hIntEq dNew.h dNew.h).mpr rfl]
    | cons x rest ih =>
        intro hall
        unfold khInsertDeg
        cases khIntLe dNew.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, hall x List.mem_cons_self]
          exact ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        · simp only [↓reduceIte, List.find?_cons, (hIntEq dNew.h dNew.h).mpr rfl]

  have hInsertFindDiff : ∀ (dNew : KhTangleDeg) (xs : List KhTangleDeg) (z : ℤ),
      z ≠ dNew.h →
      (khInsertDeg dNew xs).find? (fun d => khIntEq d.h z) =
        xs.find? (fun d => khIntEq d.h z) := by
    intro dNew xs z hzne
    have hdne : khIntEq dNew.h z = false := (hIntEqF dNew.h z).mpr (Ne.symm hzne)
    induction xs with
    | nil =>
        unfold khInsertDeg
        simp only [List.find?_cons, hdne, List.find?_nil]
    | cons x rest ih =>
        unfold khInsertDeg
        cases khIntLe dNew.h x.h
        · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
          cases khIntEq x.h z
          · exact ih
          · rfl
        · simp only [↓reduceIte, List.find?_cons, hdne]

  have hSetDegLookup : ∀ (B : List ℕ) (degs : List KhTangleDeg) (h z : ℤ)
      (objs : List (KhMatching × ℤ)) (diff : List ((ℕ × ℕ) × KhCobLinComb)),
      khGetObjs ⟨B, khSetDeg degs h objs diff⟩ z =
        (if z = h then objs else khGetObjs ⟨B, degs⟩ z) ∧
      khGetDiff ⟨B, khSetDeg degs h objs diff⟩ z =
        (if z = h then diff else khGetDiff ⟨B, degs⟩ z) := by
    intro B degs h z objs diff
    let filtered := degs.filter (fun d => !khIntEq d.h h)
    by_cases hzh : z = h
    · subst hzh
      simp only [↓reduceIte, khGetObjs, khGetDiff, khSetDeg]
      have hnone : ∀ x ∈ filtered, khIntEq x.h z = false := by
        intro x hx
        have hb := (List.mem_filter.mp hx).2
        rw [Bool.not_eq_true'] at hb
        exact hb
      cases hemp : (objs.isEmpty && diff.isEmpty)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf := hInsertFindSame ⟨z, objs, diff⟩ filtered hnone
        rw [hf]
        exact ⟨rfl, rfl⟩
      · simp only [↓reduceIte]
        obtain ⟨ho, hdf⟩ := (Bool.and_eq_true _ _).mp hemp
        rw [List.isEmpty_iff.mp ho, List.isEmpty_iff.mp hdf]
        have hf : filtered.find? (fun d => khIntEq d.h z) = none :=
          List.find?_eq_none.mpr (fun x hx => by rw [hnone x hx]; decide)
        rw [hf]
        exact ⟨rfl, rfl⟩
    · simp only [hzh, ↓reduceIte, khGetObjs, khGetDiff, khSetDeg]
      have hff : filtered.find? (fun d => khIntEq d.h z) =
          degs.find? (fun d => khIntEq d.h z) := by
        apply hFilterFind
        intro x _ hxz
        have hxh : x.h ≠ h := by
          have := (hIntEq x.h z).mp hxz
          omega
        rw [(hIntEqF x.h h).mpr hxh]
        rfl
      cases (objs.isEmpty && diff.isEmpty)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hInsertFindDiff ⟨h, objs, diff⟩ filtered z hzh, hff]
        exact ⟨rfl, rfl⟩
      · simp only [↓reduceIte]
        rw [hff]
        exact ⟨rfl, rfl⟩

  have hFindPw : ∀ (xs : List KhTangleDeg),
      List.Pairwise (fun d1 d2 => d1.h < d2.h) xs →
      ∀ d ∈ xs, xs.find? (fun x => khIntEq x.h d.h) = some d := by
    intro xs
    induction xs with
    | nil => intro _ d hd; cases hd
    | cons x rest ih =>
        intro hpw d hd
        rw [List.pairwise_cons] at hpw
        obtain ⟨hx_lt, hpw_rest⟩ := hpw
        simp only [List.find?_cons]
        rcases List.mem_cons.mp hd with rfl | hr
        · rw [(hIntEq d.h d.h).mpr rfl]
        · have hlt : x.h < d.h := hx_lt d hr
          have hne : khIntEq x.h d.h = false := (hIntEqF x.h d.h).mpr (by omega)
          rw [hne]
          exact ih hpw_rest d hr

  have hWfIff : ∀ T : KhTangleComplex,
      WellFormedTangle5 T ↔
        (List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs ∧
         (∀ d ∈ T.degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
         ∀ z : ℤ,
           ((khGetDiff T z).map Prod.fst).Nodup ∧
           ∀ e ∈ khGetDiff T z,
             e.1.1 < (khGetObjs T z).length ∧
             e.1.2 < (khGetObjs T (z + 1)).length ∧
             IsCanonicalCobLc e.2) := by
    intro T
    constructor
    · rintro ⟨hpw, hne, hdiff⟩
      refine ⟨hpw, hne, fun z => ?_⟩
      unfold khGetDiff khGetObjs
      cases hf : T.degs.find? (fun d => khIntEq d.h z) with
      | none =>
          exact ⟨List.nodup_nil, fun _ he => by cases he⟩
      | some d =>
          have hd_mem : d ∈ T.degs := List.mem_of_find?_eq_some hf
          have hdz : d.h = z := (hIntEq d.h z).mp (@List.find?_some _ (fun d : KhTangleDeg => khIntEq d.h z) _ _ hf)
          subst hdz
          exact hdiff d hd_mem
    · rintro ⟨hpw, hne, hall⟩
      refine ⟨hpw, hne, fun d hd => ?_⟩
      have hf := hFindPw T.degs hpw d hd
      have hz := hall d.h
      unfold khGetDiff khGetObjs at hz
      rw [hf] at hz
      exact hz

  have hNodup2D : ∀ {α β : Type} (rows : List (ℕ × α)) (cols : α → List (ℕ × β))
      (fS fT : ℕ → Option ℕ) (getLc : β → KhCobLinComb),
      (rows.map Prod.fst).Nodup →
      (∀ p ∈ rows, ((cols p.2).map Prod.fst).Nodup) →
      (∀ s1 s2 ns, fS s1 = some ns → fS s2 = some ns → s1 = s2) →
      (∀ t1 t2 nt, fT t1 = some nt → fT t2 = some nt → t1 = t2) →
      (((rows.flatMap (fun (s, r) =>
        match fS s with
        | none => []
        | some ns =>
            (cols r).filterMap (fun (t, b) =>
              match fT t with
              | some nt => if (getLc b).isEmpty then none else some ((ns, nt), getLc b)
              | none => none)))).map Prod.fst).Nodup := by
    intro α β rows cols fS fT getLc hndR hndC hinjS hinjT
    have hInner : ∀ (ns : ℕ) (cs : List (ℕ × β)),
        (cs.map Prod.fst).Nodup →
        (∀ kv ∈ ((cs.filterMap (fun (t, b) =>
            match fT t with
            | some nt => if (getLc b).isEmpty then none else some ((ns, nt), getLc b)
            | none => none)).map Prod.fst),
          kv.1 = ns ∧ ∃ t ∈ cs.map Prod.fst, fT t = some kv.2) ∧
        (((cs.filterMap (fun (t, b) =>
            match fT t with
            | some nt => if (getLc b).isEmpty then none else some ((ns, nt), getLc b)
            | none => none)).map Prod.fst).Nodup) := by
      intro ns cs
      induction cs with
      | nil =>
          intro _
          exact ⟨fun _ h => (by cases h), List.nodup_nil⟩
      | cons hd tl ih =>
          rcases hd with ⟨t, b⟩
          intro hnd
          rw [List.map_cons, List.nodup_cons] at hnd
          obtain ⟨ht_not, hnd_tl⟩ := hnd
          obtain ⟨ih_mem, ih_nd⟩ := ih hnd_tl
          constructor
          · intro kv hkv
            simp only [List.filterMap_cons] at hkv
            cases hft : fT t with
            | none =>
                rw [hft] at hkv
                obtain ⟨h1, t', ht', h2⟩ := ih_mem kv hkv
                exact ⟨h1, t', List.mem_cons_of_mem t ht', h2⟩
            | some nt =>
                rw [hft] at hkv
                try dsimp only at hkv
                cases hemp : (getLc b).isEmpty
                · rw [hemp] at hkv
                  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hkv
                  rcases hkv with rfl | htl
                  · exact ⟨rfl, t, List.mem_cons_self, hft⟩
                  · obtain ⟨h1, t', ht', h2⟩ := ih_mem kv htl
                    exact ⟨h1, t', List.mem_cons_of_mem t ht', h2⟩
                · rw [hemp] at hkv
                  simp only [↓reduceIte] at hkv
                  obtain ⟨h1, t', ht', h2⟩ := ih_mem kv hkv
                  exact ⟨h1, t', List.mem_cons_of_mem t ht', h2⟩
          · simp only [List.filterMap_cons]
            cases hft : fT t with
            | none => exact ih_nd
            | some nt =>
                try dsimp only
                cases hemp : (getLc b).isEmpty
                · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
                  refine ⟨?_, ih_nd⟩
                  intro hmem
                  obtain ⟨_, t', ht', hft'⟩ := ih_mem (ns, nt) hmem
                  have heq := hinjT t t' nt hft hft'
                  subst heq
                  exact ht_not ht'
                · simp only [↓reduceIte]; exact ih_nd
    induction rows with
    | nil => exact List.nodup_nil
    | cons rhd rtl ih =>
        rcases rhd with ⟨s, r⟩
        rw [List.map_cons, List.nodup_cons] at hndR
        obtain ⟨hs_not, hnd_tl⟩ := hndR
        have ih_tl := ih hnd_tl (fun p hp => hndC p (List.mem_cons_of_mem (s, r) hp))
        simp only [List.flatMap_cons, List.map_append]
        rw [List.nodup_append]
        cases hfs : fS s with
        | none =>
            exact ⟨List.nodup_nil, ih_tl, by simp⟩
        | some ns =>
            obtain ⟨hInMem, hInNd⟩ := hInner ns (cols r) (hndC (s, r) List.mem_cons_self)
            refine ⟨hInNd, ih_tl, ?_⟩
            intro kv hkv1 kv2 hkv2 hkv_eq
            subst hkv_eq
            have hns : kv.1 = ns := (hInMem kv hkv1).1
            rw [List.mem_map] at hkv2
            obtain ⟨e, he, rfl⟩ := hkv2
            rw [List.mem_flatMap] at he
            obtain ⟨⟨s', r'⟩, hsr', he'⟩ := he
            try dsimp only at he'
            cases hfs' : fS s' with
            | none => rw [hfs'] at he'; cases he'
            | some ns' =>
                rw [hfs'] at he'
                have hns' : e.1.1 = ns' := by
                  rw [List.mem_filterMap] at he'
                  obtain ⟨⟨t', b'⟩, _, htb⟩ := he'
                  try dsimp only at htb
                  cases hft' : fT t' with
                  | none => rw [hft'] at htb; cases htb
                  | some nt' =>
                      rw [hft'] at htb
                      try dsimp only at htb
                      cases hemp' : (getLc b').isEmpty
                      · rw [hemp'] at htb
                        simp only [Bool.false_eq_true, ↓reduceIte] at htb
                        rw [← Option.some.inj htb]
                      · rw [hemp'] at htb; simp at htb
                have hns_eq : ns = ns' := hns.symm.trans hns'
                rw [hns_eq] at hfs
                have hss := hinjS s s' ns' hfs hfs'
                subst hss
                exact hs_not (List.mem_map.mpr ⟨(s, r'), hsr', rfl⟩)

  
  have hAttach : ∀ (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)),
      WellFormedTangle5 T → WellFormedTangle5 (khAttachUnreducedStep T c win) := by
    intro T c win _
    let isPos := c.2.2.2.2
    let hqQuad : ℤ × ℤ × ℤ × ℤ := if isPos then (0, 1, 1, 2) else (-1, -2, 0, -1)
    let h0 : ℤ := hqQuad.1
    let q0 : ℤ := hqQuad.2.1
    let h1 : ℤ := hqQuad.2.2.1
    let q1 : ℤ := hqQuad.2.2.2
    have hh1 : h1 = h0 + 1 := by
      by_cases hc : c.2.2.2.2 = true <;> simp [h0, h1, hqQuad, isPos, hc]
    let bPrev := T.frontier
    let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    let bNew := (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
    let allMatchings : List KhMatching := T.degs.foldl (fun ms d =>
      d.objs.foldl (fun ms' (M, _) =>
        if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
    let mIdxOf (M : KhMatching) : ℕ :=
      ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0
    let smTable : KhNatTrie KhSmoothData :=
      (List.range allMatchings.length).foldl (fun tr i =>
        let M := allMatchings.getD i []
        let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
        khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
    let getSm (mid : ℕ) (res : Bool) : KhSmoothData :=
      (khTrieGet smTable ((mid <<< 1) + (if res then 1 else 0))).getD
        { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
    let initObjBuild :
        List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
        KhNatTrie (KhNatTrie ℕ) := ([], .empty, .empty)
    let objBuildRes := T.degs.foldl (fun (nMap, iTr, mTr) d =>
      let h := d.h
      let hEnc := khEncodeInt h
      (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
        let (M, q) := d.objs.getD idx ([], 0)
        let mid := mIdxOf M
        let mT' := khTrieSet2 mT hEnc idx (some mid)
        [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
          let nh := h + dh
          let inWin := match win with
            | none => true
            | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
          if !inWin then (nM2, iT2, mT2)
          else
            let sm := getSm mid res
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
        (nMap, iTr, mTr)) initObjBuild
    let newObjsRevMap := objBuildRes.1
    let idxTrie := objBuildRes.2.1
    let objMidTrie := objBuildRes.2.2
    let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
      (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
    let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
      khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
    let addSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
        List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
      if khFracIsZero val then acc
      else
        let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
        let rTrie := (khTrieGet dTrie ns).getD .empty
        let cTrie := (khTrieGet rTrie nt).getD .empty
        let cur := (khTrieGet cTrie outMask).getD khFracZero
        let nv := khFracAdd cur val
        let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
        let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
        let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
        (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)
    let initDiff1 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))) := ([], .empty)
    let diff1Res := T.degs.foldl (fun (acc, hdCache) (d : KhTangleDeg) =>
      let h := d.h
      d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
        let mid0 := getObjMid h sIdx
        let mid1 := getObjMid (h + 1) tIdx
        let M0 := allMatchings.getD mid0 []
        let M1 := allMatchings.getD mid1 []
        [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
          let nh0 := h + dh
          let resKey := if res then 1 else 0
          let sm0 := getSm mid0 res
          let sm1 := getSm mid1 res
          lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
            let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
              | some qds => (qds, hdC4)
              | none =>
                  let c01 := khCyclesOfMatchings M0 M1
                  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                  let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                  (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
            let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
              match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
              | some ns, some nt =>
                  addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
              | _, _ => accQ) acc4
            (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)) initDiff1
    let diffAcc1 := diff1Res.1
    let initDiff2 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
        KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)) := (diffAcc1, .empty)
    let diff2Res := T.degs.foldl (fun (acc, sadCache) (d : KhTangleDeg) =>
      let h := d.h
      let nh0 := h + h0
      let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
      (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
        let mid := getObjMid h idx
        let (quads, sC3) := match khTrieGet sC2 mid with
          | some qds => (qds, sC2)
          | none =>
              let M := allMatchings.getD mid []
              let sm0 := getSm mid false
              let sm1 := getSm mid true
              let c01 := khCyclesOfMatchings M M
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
              (qds, khTrieSet sC2 mid (some qds))
        let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h idx false b0, findNewIdx h idx true b1 with
          | some ns, some nt =>
              addSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
          | _, _ => accQ) acc2
        (acc3, sC3)) (acc, sadCache)) initDiff2
    let diffAcc2 := diff2Res.1
    let collectHs : List ℤ := (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst).foldl
      (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []
    let oListAt (nh : ℤ) : List (KhMatching × ℤ) :=
      ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []
    let dListAt (nh : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
      let dTrie := (diffAcc2.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
      (khTrieToList dTrie).flatMap (fun (ns, rTrie) =>
        (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
          let lc := khTrieToList cTrie
          if lc.isEmpty then none else some ((ns, nt), lc)))
    let sortedDegs := collectHs.foldl (fun degs nh => khSetDeg degs nh (oListAt nh) (dListAt nh)) []
    have hU_eq : khAttachUnreducedStep T c win = { frontier := bNew, degs := sortedDegs } := rfl
    rw [hU_eq, hWfIff]

    
    let getObjEntry (nM : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (z : ℤ) :
        ℕ × List (KhMatching × ℤ) :=
      ((nM.find? (fun p => khIntEq p.1 z)).map Prod.snd).getD (0, [])
    let ObjInv (st : List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
        KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) × KhNatTrie (KhNatTrie ℕ)) : Prop :=
      (∀ p ∈ st.1, p.2.1 = p.2.2.length) ∧
      (∀ (h : ℤ) (idx : ℕ) (res : Bool) (bits nidx : ℕ),
        khTrieGet4 st.2.1 (khEncodeInt h) idx (if res then 1 else 0) bits = some nidx →
        nidx < (getObjEntry st.1 (h + if res then h1 else h0)).1)
    have hObjInv : ObjInv objBuildRes := by
      refine hFoldInv ObjInv _ T.degs initObjBuild
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩ ?_
      rintro ⟨nMap, iTr, mTr⟩ d _ hInv0
      refine hFoldInv ObjInv _ (List.range d.objs.length) (nMap, iTr, mTr) hInv0 ?_
      rintro ⟨nM, iT, mT⟩ idx _ hInv1
      have hInv1' : ObjInv (nM, iT, khTrieSet2 mT (khEncodeInt d.h) idx
          (some (mIdxOf (d.objs.getD idx ([], 0)).1))) := hInv1
      refine hFoldInv ObjInv _ [(false, h0, q0), (true, h1, q1)] _ hInv1' ?_
      rintro ⟨nM2, iT2, mT2⟩ ⟨res0, dh0, dq0⟩ hmem2 hInv2
      have hdh0 : dh0 = (if res0 then h1 else h0) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem2
        rcases hmem2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl
      try dsimp only
      have hStep3 : ObjInv ((List.range (1 <<< (getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res0).loops.length)).foldl
          (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := (d.objs.getD idx ([], 0)).2 + dq0 + 2 * (pop : ℤ) -
              ((getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res0).loops.length : ℤ)
            let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 (d.h + dh0))).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (d.h + dh0, (curLen + 1, ((getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res0).mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 (d.h + dh0))
            let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx (if res0 then 1 else 0) bits (some nidx)
            (nM4, iT4, mT3)) (nM2, iT2, mT2)) := by
        refine hFoldInv ObjInv _ (List.range (1 <<< (getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res0).loops.length))
          (nM2, iT2, mT2) hInv2 ?_
        rintro ⟨nM3, iT3, mT3⟩ bits _ ⟨hLen3, hIdx3⟩
        try dsimp only
        let nh := d.h + dh0
        let curPair := getObjEntry nM3 nh
        let curLen := curPair.1
        let curRev := curPair.2
        have hcurEq : curLen = curRev.length := by
          dsimp only [curLen, curRev, curPair, getObjEntry]
          cases hf : nM3.find? (fun p => khIntEq p.1 nh) with
          | none => rfl
          | some p => exact hLen3 p (List.mem_of_find?_eq_some hf)
        let sm := getSm (mIdxOf (d.objs.getD idx ([], 0)).1) res0
        let nq := (d.objs.getD idx ([], 0)).2 + dq0 + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)
        let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
          nM3.filter (fun p => !khIntEq p.1 nh)
        let iT4 := khTrieSet4 iT3 (khEncodeInt d.h) idx (if res0 then 1 else 0) bits (some curLen)
        have hMono : ∀ z : ℤ,
            (if z = nh then curLen + 1 else (getObjEntry nM3 z).1) = (getObjEntry nM4 z).1 := by
          intro z
          dsimp only [getObjEntry, nM4]
          by_cases hzn : z = nh
          · subst hzn
            simp only [↓reduceIte, List.find?_cons, (hIntEq nh nh).mpr rfl]
            rfl
          · have hneq : khIntEq nh z = false := (hIntEqF nh z).mpr (Ne.symm hzn)
            simp only [hzn, ↓reduceIte, List.find?_cons, hneq]
            have hff : (nM3.filter (fun p => !khIntEq p.1 nh)).find? (fun p => khIntEq p.1 z) =
                nM3.find? (fun p => khIntEq p.1 z) := by
              apply hFilterFind
              intro p _ hpz
              have hpn : p.1 ≠ nh := by
                have := (hIntEq p.1 z).mp hpz
                omega
              rw [(hIntEqF p.1 nh).mpr hpn]
              rfl
            rw [hff]
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hf
          · change curLen + 1 = ((sm.mNew, nq) :: curRev).length
            rw [hcurEq, List.length_cons]
          · exact hLen3 p (List.mem_filter.mp hf).1
        · intro h' idx' res' bits' nidx' hg4
          change khTrieGet4 iT4 (khEncodeInt h') idx' (if res' then 1 else 0) bits' = some nidx' at hg4
          dsimp only [iT4] at hg4
          rw [hGet4Set4] at hg4
          by_cases hmatch :
            khEncodeInt h' = khEncodeInt d.h ∧ idx' = idx ∧
            (if res' then 1 else 0) = (if res0 then 1 else 0) ∧ bits' = bits
          · simp only [hmatch] at hg4
            rcases hmatch with ⟨hh_eq, _, hres_eq, _⟩
            have hh' : h' = d.h := hEncInj hh_eq
            have hres' : res' = res0 := by
              cases res' <;> cases res0 <;> simp at hres_eq <;> rfl
            subst hh' hres'
            have hnidx : nidx' = curLen := (Option.some.inj hg4).symm
            rw [hnidx, ← hdh0]
            have hm := hMono nh
            simp only [↓reduceIte] at hm
            change curLen < (getObjEntry nM4 nh).1
            omega
          · simp only [hmatch, ↓reduceIte] at hg4
            have hlt_old : nidx' < (getObjEntry nM3 (h' + if res' then h1 else h0)).1 :=
              hIdx3 h' idx' res' bits' nidx' hg4
            have hm := hMono (h' + if res' then h1 else h0)
            change nidx' < (getObjEntry nM4 (h' + if res' then h1 else h0)).1
            rw [← hm]
            by_cases heq_nh : h' + (if res' then h1 else h0) = nh
            · simp only [heq_nh, ↓reduceIte]
              rw [heq_nh] at hlt_old
              exact lt_of_lt_of_le hlt_old (by
                have : (getObjEntry nM3 nh).1 = curLen := rfl
                omega)
            · simp only [heq_nh, ↓reduceIte]
              exact hlt_old
      split
      · exact hStep3
      · split
        · exact hInv2
        · exact hStep3

    let lenAt (z : ℤ) : ℕ := (getObjEntry newObjsRevMap z).1
    have hOLen : ∀ z : ℤ, (oListAt z).length = lenAt z := by
      intro z
      dsimp only [oListAt, lenAt, getObjEntry]
      cases hf : newObjsRevMap.find? (fun p => khIntEq p.1 z) with
      | none => rfl
      | some p =>
          dsimp only [Option.map_some, Option.getD_some]
          rw [List.length_reverse, hObjInv.1 p (List.mem_of_find?_eq_some hf)]

    
    let IsValidDiffTrie3 (nSrc nTgt : ℕ) (dTrie : KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) : Prop :=
      IsCanonicalTrie dTrie ∧
      ∀ ns rTrie, khTrieGet dTrie ns = some rTrie →
        ns < nSrc ∧ IsCanonicalTrie rTrie ∧
        ∀ nt cTrie, khTrieGet rTrie nt = some cTrie →
          nt < nTgt ∧ IsReducedPosFracTrie cTrie
    let IsValidDiffAcc (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) : Prop :=
      ∀ p ∈ acc, IsValidDiffTrie3 (lenAt p.1) (lenAt (p.1 + 1)) p.2

    have hGetDTrieValid : ∀ (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) (z : ℤ),
        IsValidDiffAcc acc →
        IsValidDiffTrie3 (lenAt z) (lenAt (z + 1))
          (((acc.find? (fun p => khIntEq p.1 z)).map Prod.snd).getD .empty) := by
      intro acc z hAcc
      cases hf : acc.find? (fun p => khIntEq p.1 z) with
      | none =>
          exact ⟨hCanEmpty, fun _ _ h => by cases h⟩
      | some p =>
          have hp_mem : p ∈ acc := List.mem_of_find?_eq_some hf
          have hpz : p.1 = z := (hIntEq p.1 z).mp
            (@List.find?_some _ (fun p : ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) => khIntEq p.1 z) _ _ hf)
          rw [← hpz]
          exact hAcc p hp_mem

    have hAddEdge : ∀ (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
        (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac),
        IsValidDiffAcc acc →
        ns < lenAt nh →
        nt < lenAt (nh + 1) →
        (khFracIsZero val = true ∨ IsReducedPosFrac val) →
        IsValidDiffAcc (addSingleEdge acc nh ns nt outMask val) := by
      intro acc nh ns nt outMask val hAcc hns hnt hval
      dsimp only [addSingleEdge]
      cases hzv : khFracIsZero val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let dTrie := ((acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd).getD .empty
        have hdValid : IsValidDiffTrie3 (lenAt nh) (lenAt (nh + 1)) dTrie :=
          hGetDTrieValid acc nh hAcc
        let rTrie := (khTrieGet dTrie ns).getD .empty
        have hrValid : IsCanonicalTrie rTrie ∧
            ∀ nt' cTrie, khTrieGet rTrie nt' = some cTrie →
              nt' < lenAt (nh + 1) ∧ IsReducedPosFracTrie cTrie := by
          dsimp only [rTrie]
          cases hgr : khTrieGet dTrie ns with
          | none => exact ⟨hCanEmpty, fun _ _ h => by cases h⟩
          | some rt => exact (hdValid.2 ns rt hgr).2
        let cTrie := (khTrieGet rTrie nt).getD .empty
        have hcValid : IsReducedPosFracTrie cTrie := by
          dsimp only [cTrie]
          cases hgc : khTrieGet rTrie nt with
          | none => exact hRedEmpty
          | some ct => exact (hrValid.2 nt ct hgc).2
        let cur := (khTrieGet cTrie outMask).getD khFracZero
        have hcur : khFracIsZero cur = true ∨ IsReducedPosFrac cur := by
          dsimp only [cur]
          cases hgm : khTrieGet cTrie outMask with
          | none => exact Or.inl rfl
          | some w => exact Or.inr (hcValid.2 outMask w hgm)
        let nv := khFracAdd cur val
        let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
        have hcValid' : IsReducedPosFracTrie cTrie' :=
          hRedUpd cTrie outMask nv hcValid (hFracAdd cur val hcur hval)
        let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
        have hrValid' : IsCanonicalTrie rTrie' ∧
            ∀ nt' ct, khTrieGet rTrie' nt' = some ct →
              nt' < lenAt (nh + 1) ∧ IsReducedPosFracTrie ct := by
          refine ⟨hCanSet rTrie nt _ hrValid.1, fun nt' ct hg => ?_⟩
          dsimp only [rTrie'] at hg
          rw [hGetSet] at hg
          by_cases hnt_eq : nt' = nt
          · subst hnt_eq
            simp only [↓reduceIte] at hg
            cases hemp_c : khTrieIsEmpty cTrie' <;> rw [hemp_c] at hg
            · simp only [Bool.false_eq_true, ↓reduceIte] at hg
              rw [← Option.some.inj hg]; exact ⟨hnt, hcValid'⟩
            · simp only [↓reduceIte] at hg; cases hg
          · simp only [hnt_eq, ↓reduceIte] at hg
            exact hrValid.2 nt' ct hg
        let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
        have hdValid' : IsValidDiffTrie3 (lenAt nh) (lenAt (nh + 1)) dTrie' := by
          refine ⟨hCanSet dTrie ns _ hdValid.1, fun ns' rt hg => ?_⟩
          dsimp only [dTrie'] at hg
          rw [hGetSet] at hg
          by_cases hns_eq : ns' = ns
          · subst hns_eq
            simp only [↓reduceIte] at hg
            cases hemp_r : khTrieIsEmpty rTrie' <;> rw [hemp_r] at hg
            · simp only [Bool.false_eq_true, ↓reduceIte] at hg
              rw [← Option.some.inj hg]; exact ⟨hns, hrValid'.1, hrValid'.2⟩
            · simp only [↓reduceIte] at hg; cases hg
          · simp only [hns_eq, ↓reduceIte] at hg
            exact hdValid.2 ns' rt hg
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hf
        · exact hdValid'
        · exact hAcc p (List.mem_filter.mp hf).1
      · simp only [↓reduceIte]; exact hAcc

    have hDiffAcc1 : IsValidDiffAcc diffAcc1 := by
      change (fun st => IsValidDiffAcc st.1) diff1Res
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ T.degs initDiff1 (fun _ h => by cases h) ?_
      rintro ⟨acc, hdCache⟩ d _ hAcc0
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ d.diff (acc, hdCache) hAcc0 ?_
      rintro ⟨acc2, hdC2⟩ ⟨⟨sIdx, tIdx⟩, lc⟩ _ hAcc2
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ [(false, h0), (true, h1)] (acc2, hdC2) hAcc2 ?_
      rintro ⟨acc3, hdC3⟩ ⟨res, dh⟩ hmem hAcc3
      have hdh : dh = (if res then h1 else h0) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ lc (acc3, hdC3) hAcc3 ?_
      rintro ⟨acc4, hdC4⟩ ⟨mF, coeff⟩ _ hAcc4
      try dsimp only
      let qPair := match khTrieGet4 hdC4 (getObjMid d.h sIdx) (getObjMid (d.h + 1) tIdx) (if res then 1 else 0) mF with
        | some qds => (qds, hdC4)
        | none =>
            let M0 := allMatchings.getD (getObjMid d.h sIdx) []
            let M1 := allMatchings.getD (getObjMid (d.h + 1) tIdx) []
            let sm0 := getSm (getObjMid d.h sIdx) res
            let sm1 := getSm (getObjMid (d.h + 1) tIdx) res
            let c01 := khCyclesOfMatchings M0 M1
            let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
            let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
            (qds, khTrieSet4 hdC4 (getObjMid d.h sIdx) (getObjMid (d.h + 1) tIdx) (if res then 1 else 0) mF (some qds))
      refine hFoldInv IsValidDiffAcc _ qPair.1 acc4 hAcc4 ?_
      rintro accQ ⟨b0, b1, outM, wt⟩ _ hAccQ
      try dsimp only
      cases hf0 : findNewIdx d.h sIdx res b0 with
      | none => exact hAccQ
      | some ns =>
          cases hf1 : findNewIdx (d.h + 1) tIdx res b1 with
          | none => exact hAccQ
          | some nt =>
              have hns : ns < lenAt (d.h + dh) := by
                rw [hdh]
                exact hObjInv.2 d.h sIdx res b0 ns hf0
              have hnt : nt < lenAt (d.h + dh + 1) := by
                have hnt0 := hObjInv.2 (d.h + 1) tIdx res b1 nt hf1
                have heq : (d.h + 1) + (if res then h1 else h0) = d.h + dh + 1 := by
                  rw [hdh]; omega
                rw [heq] at hnt0
                exact hnt0
              exact hAddEdge accQ (d.h + dh) ns nt outM _ hAccQ hns hnt (hFracMul coeff (true, wt, 1))

    have hDiffAcc2 : IsValidDiffAcc diffAcc2 := by
      change (fun st => IsValidDiffAcc st.1) diff2Res
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ T.degs initDiff2 hDiffAcc1 ?_
      rintro ⟨acc, sadCache⟩ d _ hAcc0
      refine hFoldInv (fun st => IsValidDiffAcc st.1) _ (List.range d.objs.length) (acc, sadCache) hAcc0 ?_
      rintro ⟨acc2, sC2⟩ idx _ hAcc2
      try dsimp only
      let sgn : KhFrac := if khIntEven d.h then khFracOne else khFracNegOne
      let mid := getObjMid d.h idx
      let qPair := match khTrieGet sC2 mid with
        | some qds => (qds, sC2)
        | none =>
            let M := allMatchings.getD mid []
            let sm0 := getSm mid false
            let sm1 := getSm mid true
            let c01 := khCyclesOfMatchings M M
            let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
            let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
            (qds, khTrieSet sC2 mid (some qds))
      refine hFoldInv IsValidDiffAcc _ qPair.1 acc2 hAcc2 ?_
      rintro accQ ⟨b0, b1, outM, wt⟩ _ hAccQ
      try dsimp only
      cases hf0 : findNewIdx d.h idx false b0 with
      | none => exact hAccQ
      | some ns =>
          cases hf1 : findNewIdx d.h idx true b1 with
          | none => exact hAccQ
          | some nt =>
              have hns : ns < lenAt (d.h + h0) := hObjInv.2 d.h idx false b0 ns hf0
              have hnt : nt < lenAt (d.h + h0 + 1) := by
                have hnt0 := hObjInv.2 d.h idx true b1 nt hf1
                have heq : d.h + h1 = d.h + h0 + 1 := by omega
                simpa [heq] using hnt0
              exact hAddEdge accQ (d.h + h0) ns nt outM _ hAccQ hns hnt (hFracMul sgn (true, wt, 1))

    
    have hDedupMem : ∀ (src init : List ℤ),
        let res := src.foldl (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) init
        (∀ w ∈ init, w ∈ res) ∧ (∀ z ∈ src, z ∈ res) := by
      intro src
      induction src with
      | nil => intro init; exact ⟨fun _ h => h, fun _ h => by cases h⟩
      | cons z rest ih =>
          intro init
          simp only [List.foldl_cons]
          let init' := if init.any (khIntEq z) then init else init ++ [z]
          have hStep : (∀ w ∈ init, w ∈ init') ∧ z ∈ init' := by
            dsimp only [init']
            cases hany : init.any (khIntEq z)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun w hw => List.mem_append_left [z] hw,
                     List.mem_append_right init (List.mem_singleton.mpr rfl)⟩
            · simp only [↓reduceIte]
              obtain ⟨x, hx, hzx⟩ := List.any_eq_true.mp hany
              have hzeq : z = x := (hIntEq z x).mp hzx
              subst hzeq
              exact ⟨fun _ h => h, hx⟩
          obtain ⟨ih_init, ih_rest⟩ := ih init'
          exact ⟨fun w hw => ih_init w (hStep.1 w hw), fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hr
            · exact ih_init w hStep.2
            · exact ih_rest w hr⟩

    have hOutEmpty : ∀ z : ℤ, z ∉ collectHs → oListAt z = [] ∧ dListAt z = [] := by
      intro z hz_not
      have hSub := (hDedupMem (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst) []).2
      have hno : newObjsRevMap.find? (fun p => khIntEq p.1 z) = none := by
        apply List.find?_eq_none.mpr
        intro p hp hpez
        have hpz : p.1 = z := (hIntEq p.1 z).mp hpez
        subst hpz
        exact hz_not (hSub p.1 (List.mem_append_left _ (List.mem_map_of_mem hp)))
      have hnd : diffAcc2.find? (fun p => khIntEq p.1 z) = none := by
        apply List.find?_eq_none.mpr
        intro p hp hpez
        have hpz : p.1 = z := (hIntEq p.1 z).mp hpez
        subst hpz
        exact hz_not (hSub p.1 (List.mem_append_right _ (List.mem_map_of_mem hp)))
      refine ⟨?_, ?_⟩
      · dsimp only [oListAt]; rw [hno]; rfl
      · dsimp only [dListAt]; rw [hnd]; rfl

    have hBuildDegs : ∀ (hs : List ℤ) (accDegs : List KhTangleDeg),
        List.Pairwise (fun d1 d2 => d1.h < d2.h) accDegs →
        (∀ d ∈ accDegs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) →
        (∀ z : ℤ, z ∉ hs →
          khGetObjs ⟨bNew, accDegs⟩ z = oListAt z ∧
          khGetDiff ⟨bNew, accDegs⟩ z = dListAt z) →
        let out := hs.foldl (fun degs nh => khSetDeg degs nh (oListAt nh) (dListAt nh)) accDegs
        List.Pairwise (fun d1 d2 => d1.h < d2.h) out ∧
        (∀ d ∈ out, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
        (∀ z : ℤ,
          khGetObjs ⟨bNew, out⟩ z = oListAt z ∧
          khGetDiff ⟨bNew, out⟩ z = dListAt z) := by
      intro hs
      induction hs with
      | nil =>
          intro accDegs hpw hne hout
          exact ⟨hpw, hne, fun z => hout z (List.not_mem_nil)⟩
      | cons nh rest ih =>
          intro accDegs hpw hne hout
          simp only [List.foldl_cons]
          let acc' := khSetDeg accDegs nh (oListAt nh) (dListAt nh)
          obtain ⟨hpw', hne'⟩ := hSetDegWf accDegs nh (oListAt nh) (dListAt nh) hpw hne
          refine ih acc' hpw' hne' (fun z hz_rest => ?_)
          obtain ⟨hgo, hgd⟩ := hSetDegLookup bNew accDegs nh z (oListAt nh) (dListAt nh)
          rw [hgo, hgd]
          by_cases hzn : z = nh
          · subst hzn; simp only [↓reduceIte, and_self]
          · simp only [hzn, ↓reduceIte]
            apply hout z
            intro hmem
            rcases List.mem_cons.mp hmem with h1 | h2
            · exact hzn h1
            · exact hz_rest h2

    obtain ⟨hpwS, hneS, hLookS⟩ := hBuildDegs collectHs [] List.Pairwise.nil
      (fun _ h => by cases h)
      (fun z hz => by
        obtain ⟨ho, hd⟩ := hOutEmpty z hz
        rw [ho, hd]
        exact ⟨rfl, rfl⟩)

    refine ⟨hpwS, hneS, fun z => ?_⟩
    rw [(hLookS z).1, (hLookS z).2, (hLookS (z + 1)).1]
    let dTrie := ((diffAcc2.find? (fun p => khIntEq p.1 z)).map Prod.snd).getD .empty
    have hdV : IsValidDiffTrie3 (lenAt z) (lenAt (z + 1)) dTrie :=
      hGetDTrieValid diffAcc2 z hDiffAcc2
    have hndD : ((dListAt z).map Prod.fst).Nodup := by
      have hndTop := (hToList dTrie hdV.1).1
      have hndSub : ∀ p ∈ khTrieToList dTrie, ((khTrieToList p.2).map Prod.fst).Nodup := by
        rintro ⟨ns, rTrie⟩ hp
        have hgr := ((hToList dTrie hdV.1).2 ns rTrie).mp hp
        exact (hToList rTrie (hdV.2 ns rTrie hgr).2.1).1
      exact hNodup2D (khTrieToList dTrie) khTrieToList some some khTrieToList hndTop hndSub
        (fun _ _ _ h1 h2 => (Option.some.inj h1).trans (Option.some.inj h2).symm)
        (fun _ _ _ h1 h2 => (Option.some.inj h1).trans (Option.some.inj h2).symm)
    refine ⟨hndD, fun e he => ?_⟩
    dsimp only [dListAt] at he
    rw [List.mem_flatMap] at he
    obtain ⟨⟨ns, rTrie⟩, hns_mem, he_sub⟩ := he
    have hgr : khTrieGet dTrie ns = some rTrie := ((hToList dTrie hdV.1).2 ns rTrie).mp hns_mem
    obtain ⟨hns_lt, hrCan, hrSub⟩ := hdV.2 ns rTrie hgr
    rw [List.mem_filterMap] at he_sub
    obtain ⟨⟨nt, cTrie⟩, hnt_mem, hlc_eq⟩ := he_sub
    have hgc : khTrieGet rTrie nt = some cTrie := ((hToList rTrie hrCan).2 nt cTrie).mp hnt_mem
    obtain ⟨hnt_lt, hcRed⟩ := hrSub nt cTrie hgc
    try dsimp only at hlc_eq
    cases hemp : (khTrieToList cTrie).isEmpty
    · rw [hemp] at hlc_eq
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlc_eq
      rw [← hlc_eq, hOLen z, hOLen (z + 1)]
      exact ⟨hns_lt, hnt_lt, hCanLc cTrie hcRed hemp⟩
    · rw [hemp] at hlc_eq; simp at hlc_eq

  
  have hElim : ∀ (T : KhTangleComplex) (h : ℤ),
      WellFormedTangle5 T → WellFormedTangle5 (khGaussianEliminateDeg5 T h) := by
    intro T h hWfT
    obtain ⟨hpwT, hneT, hDegT⟩ := (hWfIff T).mp hWfT
    let oH := khGetObjs T h
    let oH1 := khGetObjs T (h + 1)
    let dH := khGetDiff T h
    let nS := oH.length
    let nT := oH1.length
    let msRes := khInternMatchings oH oH1
    let ms := msRes.1
    let idL1 := msRes.2.1
    let idL2 := msRes.2.2
    let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
    let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
    let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
    let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
    let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
    let outIn0 := dH.foldl (fun (oAcc, iAcc) ((s, t), lc) =>
      if lc.isEmpty then (oAcc, iAcc)
      else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))) (.empty, .empty)
    let out0 := outIn0.1
    let in0 := outIn0.2
    let elimRes := khElimLoopFast5 mTable idH idH1 (2 * min nS nT + 4) (List.range nS) aliveS0 aliveT0 out0 in0 .empty
    let aliveS := elimRes.1
    let aliveT := elimRes.2.1
    let outFinal := elimRes.2.2
    let survFold (objs : List (KhMatching × ℤ)) (alive : KhNatTrie Bool) (k : ℕ) :
        KhNatTrie ℕ × List (KhMatching × ℤ) :=
      (List.range k).foldl (fun (mp, lst) s =>
        if (khTrieGet alive s).getD false then
          match objs[s]? with
          | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
          | none => (mp, lst)
        else (mp, lst)) (.empty, [])
    let sPair := survFold oH aliveS nS
    let sMap := sPair.1
    let newOH := sPair.2.reverse
    let tPair := survFold oH1 aliveT nT
    let tMap := tPair.1
    let newOH1 := tPair.2.reverse
    let newDH := (khTrieToList outFinal).flatMap (fun (s, rTrie) =>
      match khTrieGet sMap s with
      | none => []
      | some ns =>
          (khTrieToList rTrie).filterMap (fun (t, lc) =>
            match khTrieGet tMap t with
            | some nt => if lc.isEmpty then none else some ((ns, nt), lc)
            | none => none))
    let dHm1 := (khGetDiff T (h - 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
    let dHp1 := (khGetDiff T (h + 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet tMap a).map (fun na => ((na, b), lc)))
    let degs1 := khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) dHm1
    let degs2 := khSetDeg degs1 h newOH newDH
    let degs3 := khSetDeg degs2 (h + 1) newOH1 dHp1
    let Y : KhTangleComplex := { T with degs := degs3 }
    have hElimEq : khGaussianEliminateDeg5 T h =
        if oH.isEmpty || oH1.isEmpty || dH.isEmpty then T else Y := rfl
    rw [hElimEq]
    cases hemp : (oH.isEmpty || oH1.isEmpty || dH.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let ElimOutInv (outF : KhNatTrie (KhNatTrie KhCobLinComb)) : Prop :=
        IsCanonicalTrie2 outF ∧ ∀ s t lc, khTrieGet2 outF s t = some lc → IsCanonicalCobLc lc

      have hElimSet2 : ∀ (oA : KhNatTrie (KhNatTrie KhCobLinComb)) (s t : ℕ)
          (valOpt : Option KhCobLinComb),
          ElimOutInv oA →
          (valOpt = none ∨ ∃ lc, valOpt = some lc ∧ IsCanonicalCobLc lc) →
          ElimOutInv (khTrieSet2 oA s t valOpt) := by
        intro oA s t valOpt hoA hval
        refine ⟨hCan2Set oA s t valOpt hoA.1, fun s' t' lc' hg2 => ?_⟩
        rw [hGet2Set2] at hg2
        split_ifs at hg2 with hst
        · rcases hval with rfl | ⟨lc, rfl, hlc⟩
          · cases hg2
          · rw [← Option.some.inj hg2]; exact hlc
        · exact hoA.2 s' t' lc' hg2

      have hElimDelRow : ∀ (outF : KhNatTrie (KhNatTrie KhCobLinComb)) (s0 : ℕ),
          ElimOutInv outF → ElimOutInv (khTrieSet outF s0 none) := by
        intro outF s0 houtF
        refine ⟨⟨hCanSet outF s0 none houtF.1.1, fun k1 t2 hg => ?_⟩, fun s t lc hg2 => ?_⟩
        · rw [hGetSet] at hg
          by_cases hks : k1 = s0
          · simp only [hks, ↓reduceIte] at hg; cases hg
          · simp only [hks, ↓reduceIte] at hg
            exact houtF.1.2 k1 t2 hg
        · unfold khTrieGet2 at hg2
          rw [hGetSet] at hg2
          by_cases hss : s = s0
          · simp only [hss, ↓reduceIte] at hg2; cases hg2
          · simp only [hss, ↓reduceIte] at hg2
            exact houtF.2 s t lc hg2

      have hLoopInv : ∀ (mTable : KhNatTrie KhMatching) (idH idH1 : KhNatTrie (ℕ × ℤ))
          (fuel : ℕ) (candS : List ℕ) (aliveS aliveT : KhNatTrie Bool)
          (outF inT : KhNatTrie (KhNatTrie KhCobLinComb))
          (compCache : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ))))))),
          ElimOutInv outF →
          ElimOutInv (khElimLoopFast5 mTable idH idH1 fuel candS aliveS aliveT outF inT compCache).2.2 := by
        intro mTable idH idH1 fuel
        induction fuel with
        | zero =>
            intro candS aliveS aliveT outF inT compCache houtF
            exact houtF
        | succ fuel ih =>
            intro candS aliveS aliveT outF inT compCache houtF
            unfold khElimLoopFast5
            try dsimp only
            cases hpiv : (khElimLoopFast5.pickFrom idH idH1 aliveS outF inT
              (if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS) none []).1 with
            | none =>
                try dsimp only
                cases candS.isEmpty
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ih [] aliveS aliveT outF inT compCache houtF
                · simp only [↓reduceIte]
                  exact houtF
            | some piv =>
                rcases piv with ⟨cost, s0, t0, phi⟩
                try dsimp only
                let outF1 := khTrieSet outF s0 none
                have houtF1 : ElimOutInv outF1 := hElimDelRow outF s0 houtF
                let colT0 := khTrieToList ((khTrieGet inT t0).getD .empty)
                let outF2 := colT0.foldl (fun acc (s, _) => khTrieSet2 acc s t0 none) outF1
                have houtF2 : ElimOutInv outF2 := by
                  refine hFoldInv ElimOutInv _ colT0 outF1 houtF1 ?_
                  rintro acc ⟨s, _⟩ _ hacc
                  exact hElimSet2 acc s t0 none hacc (Or.inl rfl)
                let rowS0 := khTrieToList ((khTrieGet outF s0).getD .empty)
                let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
                let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
                let inT1 := rowS0.foldl (fun acc (t, _) => khTrieSet2 acc t s0 none) inT
                let inT2 := khTrieSet inT1 t0 none
                let nextCands := (khElimLoopFast5.pickFrom idH idH1 aliveS outF inT
                  (if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS) none []).2
                let negInvPhi := khFracNeg (khFracInv phi)
                let midPiv := ((khTrieGet idH s0).getD (0, 0)).1
                let mPiv := (khTrieGet mTable midPiv).getD []
                have houtF3 : ElimOutInv (deltas.foldl (fun (oAcc, iAcc, cCache, tS) (s, dLc) =>
                    let midS := ((khTrieGet idH s).getD (0, 0)).1
                    let mS := (khTrieGet mTable midS).getD []
                    let (oAcc', iAcc', cCache') :=
                      gammas.foldl (fun (oA, iA, cC) (t, gLc) =>
                        let midT := ((khTrieGet idH1 t).getD (0, 0)).1
                        let mT := (khTrieGet mTable midT).getD []
                        let (corrTrie, cC') := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                          gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                            let (items, cc3) := match khTrieGet5 cc2 midS m01 midPiv midT m12 with
                              | some it => (it, cc2)
                              | none =>
                                  let it := khComposeBasis mS m01 mPiv m12 mT
                                  (it, khTrieSet5 cc2 midS m01 midPiv midT m12 (some it))
                            (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
                        let corr := khTrieToList corrTrie
                        if corr.isEmpty then (oA, iA, cC')
                        else
                          let curLc := (khTrieGet2 oA s t).getD []
                          let curTrie := khAddLinCombTrie .empty curLc khFracOne
                          let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
                          let valOpt := if newLc.isEmpty then none else some newLc
                          (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, cC'))
                        (oAcc, iAcc, cCache)
                    (oAcc', iAcc', cCache', s :: tS)) (outF2, inT2, compCache, nextCands)).1 := by
                  refine hFoldInv (fun st => ElimOutInv st.1) _ deltas
                    (outF2, inT2, compCache, nextCands) houtF2 ?_
                  rintro ⟨oAcc, iAcc, cCache, tS⟩ ⟨s, dLc⟩ _ hoAcc
                  try dsimp only
                  refine hFoldInv (fun st => ElimOutInv st.1) _ gammas
                    (oAcc, iAcc, cCache) hoAcc ?_
                  rintro ⟨oA, iA, cC⟩ ⟨t, gLc⟩ _ hoA
                  let midS := ((khTrieGet idH s).getD (0, 0)).1
                  let mS := (khTrieGet mTable midS).getD []
                  let midT := ((khTrieGet idH1 t).getD (0, 0)).1
                  let mT := (khTrieGet mTable midT).getD []
                  let corrPair := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                    gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                      let (items, cc3) := match khTrieGet5 cc2 midS m01 midPiv midT m12 with
                        | some it => (it, cc2)
                        | none =>
                            let it := khComposeBasis mS m01 mPiv m12 mT
                            (it, khTrieSet5 cc2 midS m01 midPiv midT m12 (some it))
                      (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
                  let corr := khTrieToList corrPair.1
                  let curLc := (khTrieGet2 oA s t).getD []
                  let curTrie := khAddLinCombTrie .empty curLc khFracOne
                  let newTrie := khAddLinCombTrie curTrie corr negInvPhi
                  let newLc := khTrieToList newTrie
                  let valOpt := if newLc.isEmpty then none else some newLc
                  change ElimOutInv (if corr.isEmpty then (oA, iA, corrPair.2)
                    else (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, corrPair.2)).1
                  cases hcorr : corr.isEmpty
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hRedNew : IsReducedPosFracTrie newTrie :=
                      hAddLc curTrie corr negInvPhi (hAddLc .empty curLc khFracOne hRedEmpty)
                    dsimp only [valOpt]
                    cases hnlc : newLc.isEmpty
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      exact hElimSet2 oA s t (some newLc) hoA (Or.inr ⟨newLc, rfl, hCanLc newTrie hRedNew hnlc⟩)
                    · simp only [↓reduceIte]
                      exact hElimSet2 oA s t none hoA (Or.inl rfl)
                  · simp only [↓reduceIte]
                    exact hoA
                exact ih _ _ _ _ _ _ houtF3

      have hout0 : ElimOutInv out0 := by
        change (fun st => ElimOutInv st.1) outIn0
        refine hFoldInv (fun st => ElimOutInv st.1) _ dH
          (KhNatTrie.empty, (KhNatTrie.empty : KhNatTrie (KhNatTrie KhCobLinComb)))
          ⟨hCan2Empty, fun _ _ _ hg => by cases hg⟩ ?_
        rintro ⟨oAcc, iAcc⟩ ⟨⟨s, t⟩, lc⟩ he hoAcc
        try dsimp only
        split_ifs
        · exact hoAcc
        · exact hElimSet2 oAcc s t (some lc) hoAcc (Or.inr ⟨lc, rfl, ((hDegT h).2 _ he).2.2⟩)

      have houtFinal : ElimOutInv outFinal :=
        hLoopInv mTable idH idH1 (2 * min nS nT + 4) (List.range nS) aliveS0 aliveT0 out0 in0 .empty hout0

      
      have hSurvMap : ∀ (objs : List (KhMatching × ℤ)) (alive : KhNatTrie Bool) (k : ℕ),
          (∀ i ni, khTrieGet (survFold objs alive k).1 i = some ni →
            i < k ∧ ni < (survFold objs alive k).2.length) ∧
          (∀ i1 i2 ni, khTrieGet (survFold objs alive k).1 i1 = some ni →
            khTrieGet (survFold objs alive k).1 i2 = some ni → i1 = i2) := by
        intro objs alive k
        induction k with
        | zero =>
            exact ⟨fun _ _ hg => (by cases hg), fun _ _ _ hg _ => (by cases hg)⟩
        | succ k ih =>
            have hstep : survFold objs alive (k + 1) =
                (let (mp, lst) := survFold objs alive k
                 if (khTrieGet alive k).getD false then
                   match objs[k]? with
                   | some obj => (khTrieSet mp k (some lst.length), obj :: lst)
                   | none => (mp, lst)
                 else (mp, lst)) := by
              dsimp only [survFold]
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hstep]
            rcases hprev : survFold objs alive k with ⟨mp, lst⟩
            rw [hprev] at ih
            obtain ⟨ih_bd, ih_inj⟩ := ih
            dsimp only at ih_bd ih_inj ⊢
            cases (khTrieGet alive k).getD false
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun i ni hg => ⟨(by have := (ih_bd i ni hg).1; omega), (ih_bd i ni hg).2⟩, ih_inj⟩
            · simp only [↓reduceIte]
              cases objs[k]? with
              | none =>
                  exact ⟨fun i ni hg => ⟨(by have := (ih_bd i ni hg).1; omega), (ih_bd i ni hg).2⟩, ih_inj⟩
              | some obj =>
                  dsimp only [List.length_cons]
                  refine ⟨?_, ?_⟩
                  · intro i ni hg
                    rw [hGetSet] at hg
                    by_cases hik : i = k
                    · subst hik
                      simp only [↓reduceIte, Option.some.injEq] at hg
                      omega
                    · simp only [hik, ↓reduceIte] at hg
                      obtain ⟨h1, h2⟩ := ih_bd i ni hg
                      omega
                  · intro i1 i2 ni hg1 hg2
                    rw [hGetSet] at hg1 hg2
                    by_cases h1k : i1 = k <;> by_cases h2k : i2 = k
                    · omega
                    · simp only [h1k, h2k, ↓reduceIte, Option.some.injEq] at hg1 hg2
                      have hlt := (ih_bd i2 ni hg2).2
                      omega
                    · simp only [h1k, h2k, ↓reduceIte, Option.some.injEq] at hg1 hg2
                      have hlt := (ih_bd i1 ni hg1).2
                      omega
                    · simp only [h1k, h2k, ↓reduceIte] at hg1 hg2
                      exact ih_inj i1 i2 ni hg1 hg2

      obtain ⟨hsBd0, hsInj⟩ := hSurvMap oH aliveS nS
      have hsBd : ∀ s ns, khTrieGet sMap s = some ns → ns < newOH.length := by
        intro s ns hg
        dsimp only [newOH]
        rw [List.length_reverse]
        exact (hsBd0 s ns hg).2

      obtain ⟨htBd0, htInj⟩ := hSurvMap oH1 aliveT nT
      have htBd : ∀ t nt, khTrieGet tMap t = some nt → nt < newOH1.length := by
        intro t nt hg
        dsimp only [newOH1]
        rw [List.length_reverse]
        exact (htBd0 t nt hg).2

      
      have hNodup1D : ∀ (es : List ((ℕ × ℕ) × KhCobLinComb))
          (fEdge : ((ℕ × ℕ) × KhCobLinComb) → Option ((ℕ × ℕ) × KhCobLinComb))
          (fKey : ℕ × ℕ → Option (ℕ × ℕ)),
          (∀ e e', fEdge e = some e' → fKey e.1 = some e'.1) →
          (∀ k1 k2 nk, fKey k1 = some nk → fKey k2 = some nk → k1 = k2) →
          (es.map Prod.fst).Nodup →
          ((es.filterMap fEdge).map Prod.fst).Nodup := by
        intro es fEdge fKey hfKey hinjK
        have hMem : ∀ (xs : List ((ℕ × ℕ) × KhCobLinComb)) (nk : ℕ × ℕ),
            nk ∈ (xs.filterMap fEdge).map Prod.fst →
            ∃ k ∈ xs.map Prod.fst, fKey k = some nk := by
          intro xs nk hnk
          rw [List.mem_map] at hnk
          obtain ⟨e', he', rfl⟩ := hnk
          rw [List.mem_filterMap] at he'
          obtain ⟨e, he_in, hfe⟩ := he'
          exact ⟨e.1, List.mem_map_of_mem he_in, hfKey e e' hfe⟩
        induction es with
        | nil => intro _; exact List.nodup_nil
        | cons e rest ih =>
            intro hnd
            rw [List.map_cons, List.nodup_cons] at hnd
            obtain ⟨he_not, hnd_rest⟩ := hnd
            simp only [List.filterMap_cons]
            cases hfe : fEdge e with
            | none => exact ih hnd_rest
            | some e' =>
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, ih hnd_rest⟩
                intro hmem
                obtain ⟨k2, hk2, hfk2⟩ := hMem rest e'.1 hmem
                have hkeq := hinjK e.1 k2 e'.1 (hfKey e e' hfe) hfk2
                subst hkeq
                exact he_not hk2

      rw [hWfIff]

      obtain ⟨hpw1, hne1⟩ := hSetDegWf T.degs (h - 1) (khGetObjs T (h - 1)) dHm1 hpwT hneT
      obtain ⟨hpw2, hne2⟩ := hSetDegWf degs1 h newOH newDH hpw1 hne1
      obtain ⟨hpw3, hne3⟩ := hSetDegWf degs2 (h + 1) newOH1 dHp1 hpw2 hne2

      have hYObjs : ∀ z : ℤ,
          khGetObjs Y z =
            if z = h + 1 then newOH1 else if z = h then newOH else khGetObjs T z := by
        intro z
        have h3 := (hSetDegLookup T.frontier degs2 (h + 1) z newOH1 dHp1).1
        have h2 := (hSetDegLookup T.frontier degs1 h z newOH newDH).1
        have h1 := (hSetDegLookup T.frontier T.degs (h - 1) z (khGetObjs T (h - 1)) dHm1).1
        change khGetObjs ⟨T.frontier, degs3⟩ z = _
        rw [h3, h2, h1]
        split_ifs with c1 c2 c3
        · rfl
        · rfl
        · subst c3; rfl
        · rfl

      have hYDiff : ∀ z : ℤ,
          khGetDiff Y z =
            if z = h + 1 then dHp1
            else if z = h then newDH
            else if z = h - 1 then dHm1
            else khGetDiff T z := by
        intro z
        have h3 := (hSetDegLookup T.frontier degs2 (h + 1) z newOH1 dHp1).2
        have h2 := (hSetDegLookup T.frontier degs1 h z newOH newDH).2
        have h1 := (hSetDegLookup T.frontier T.degs (h - 1) z (khGetObjs T (h - 1)) dHm1).2
        change khGetDiff ⟨T.frontier, degs3⟩ z = _
        rw [h3, h2, h1]

      refine ⟨hpw3, hne3, fun z => ?_⟩
      by_cases hz1 : z = h + 1
      · subst hz1
        have hne_a : h + 1 + 1 ≠ h + 1 := by omega
        have hne_b : h + 1 + 1 ≠ h := by omega
        rw [hYDiff (h + 1), hYObjs (h + 1), hYObjs (h + 1 + 1)]
        simp only [↓reduceIte, hne_a, hne_b]
        have hnd : (dHp1.map Prod.fst).Nodup := by
          refine hNodup1D (khGetDiff T (h + 1)) _ (fun (a, b) => (khTrieGet tMap a).map (fun na => (na, b)))
            ?_ ?_ (hDegT (h + 1)).1
          · rintro ⟨⟨a, b⟩, lc⟩ e' hfe
            try dsimp only at hfe ⊢
            cases hta : khTrieGet tMap a <;> rw [hta] at hfe
            · cases hfe
            · simp only [Option.map_some] at hfe ⊢
              rw [← Option.some.inj hfe]
          · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ nk h1 h2
            try dsimp only at h1 h2
            cases ht1 : khTrieGet tMap a1 <;> rw [ht1] at h1
            · cases h1
            · cases ht2 : khTrieGet tMap a2 <;> rw [ht2] at h2
              · cases h2
              · simp only [Option.map_some, Option.some.injEq] at h1 h2
                rw [← h1] at h2
                obtain ⟨hna, rfl⟩ := Prod.mk.inj h2
                subst hna
                exact Prod.ext (htInj a1 a2 _ ht1 ht2) rfl
        refine ⟨hnd, fun e he => ?_⟩
        dsimp only [dHp1] at he
        rw [List.mem_filterMap] at he
        obtain ⟨⟨⟨a, b⟩, lc⟩, hab_in, hfe⟩ := he
        try dsimp only at hfe
        cases hta : khTrieGet tMap a with
        | none => rw [hta] at hfe; cases hfe
        | some na =>
            rw [hta] at hfe
            simp only [Option.map_some, Option.some.injEq] at hfe
            rw [← hfe]
            obtain ⟨_, hb_lt, hlc⟩ := (hDegT (h + 1)).2 _ hab_in
            exact ⟨htBd a na hta, hb_lt, hlc⟩
      · by_cases hz0 : z = h
        · subst hz0
          have hne_a : z ≠ z + 1 := by omega
          rw [hYDiff z, hYObjs z, hYObjs (z + 1)]
          simp only [hne_a, ↓reduceIte]
          have hnd : (newDH.map Prod.fst).Nodup := by
            have hndTop := (hToList outFinal houtFinal.1.1).1
            have hndSub : ∀ p ∈ khTrieToList outFinal, ((khTrieToList p.2).map Prod.fst).Nodup := by
              rintro ⟨s, rTrie⟩ hp
              have hgr := ((hToList outFinal houtFinal.1.1).2 s rTrie).mp hp
              exact (hToList rTrie (houtFinal.1.2 s rTrie hgr).1).1
            exact hNodup2D (khTrieToList outFinal) khTrieToList (khTrieGet sMap) (khTrieGet tMap) id
              hndTop hndSub hsInj htInj
          refine ⟨hnd, fun e he => ?_⟩
          dsimp only [newDH] at he
          rw [List.mem_flatMap] at he
          obtain ⟨⟨s, rTrie⟩, hs_in, he_sub⟩ := he
          try dsimp only at he_sub
          cases hgs : khTrieGet sMap s with
          | none => rw [hgs] at he_sub; cases he_sub
          | some ns =>
              rw [hgs] at he_sub
              rw [List.mem_filterMap] at he_sub
              obtain ⟨⟨t, lc⟩, ht_in, hlc_eq⟩ := he_sub
              try dsimp only at hlc_eq
              cases hgt : khTrieGet tMap t with
              | none => rw [hgt] at hlc_eq; cases hlc_eq
              | some nt =>
                  rw [hgt] at hlc_eq
                  try dsimp only at hlc_eq
                  cases hlc_emp : lc.isEmpty
                  · rw [hlc_emp] at hlc_eq
                    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlc_eq
                    rw [← hlc_eq]
                    have hgr : khTrieGet outFinal s = some rTrie :=
                      ((hToList outFinal houtFinal.1.1).2 s rTrie).mp hs_in
                    have hrCan := (houtFinal.1.2 s rTrie hgr).1
                    have hgc : khTrieGet rTrie t = some lc :=
                      ((hToList rTrie hrCan).2 t lc).mp ht_in
                    have hg2 : khTrieGet2 outFinal s t = some lc := by
                      unfold khTrieGet2; rw [hgr]; exact hgc
                    exact ⟨hsBd s ns hgs, htBd t nt hgt, houtFinal.2 s t lc hg2⟩
                  · rw [hlc_emp] at hlc_eq; simp at hlc_eq
        · by_cases hzm1 : z = h - 1
          · subst hzm1
            have hc1 : h - 1 ≠ h + 1 := by omega
            have hc2 : h - 1 ≠ h := by omega
            have hc3 : h ≠ h + 1 := by omega
            have hc4 : h - 1 + 1 = h := by omega
            rw [hYDiff (h - 1), hYObjs (h - 1), hYObjs (h - 1 + 1)]
            simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
            have hnd : (dHm1.map Prod.fst).Nodup := by
              refine hNodup1D (khGetDiff T (h - 1)) _ (fun (a, b) => (khTrieGet sMap b).map (fun nb => (a, nb)))
                ?_ ?_ (hDegT (h - 1)).1
              · rintro ⟨⟨a, b⟩, lc⟩ e' hfe
                try dsimp only at hfe ⊢
                cases hsb : khTrieGet sMap b <;> rw [hsb] at hfe
                · cases hfe
                · simp only [Option.map_some] at hfe ⊢
                  rw [← Option.some.inj hfe]
              · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ nk h1 h2
                try dsimp only at h1 h2
                cases hs1 : khTrieGet sMap b1 <;> rw [hs1] at h1
                · cases h1
                · cases hs2 : khTrieGet sMap b2 <;> rw [hs2] at h2
                  · cases h2
                  · simp only [Option.map_some, Option.some.injEq] at h1 h2
                    rw [← h1] at h2
                    obtain ⟨rfl, hnb⟩ := Prod.mk.inj h2
                    subst hnb
                    exact Prod.ext rfl (hsInj b1 b2 _ hs1 hs2)
            refine ⟨hnd, fun e he => ?_⟩
            dsimp only [dHm1] at he
            rw [List.mem_filterMap] at he
            obtain ⟨⟨⟨a, b⟩, lc⟩, hab_in, hfe⟩ := he
            try dsimp only at hfe
            cases hsb : khTrieGet sMap b with
            | none => rw [hsb] at hfe; cases hfe
            | some nb =>
                rw [hsb] at hfe
                simp only [Option.map_some, Option.some.injEq] at hfe
                rw [← hfe]
                obtain ⟨ha_lt, _, hlc⟩ := (hDegT (h - 1)).2 _ hab_in
                exact ⟨ha_lt, hsBd b nb hsb, hlc⟩
          · have hc1 : z + 1 ≠ h + 1 := by omega
            have hc2 : z + 1 ≠ h := by omega
            rw [hYDiff z, hYObjs z, hYObjs (z + 1)]
            simp only [hz1, hz0, hzm1, hc1, hc2, ↓reduceIte]
            exact hDegT z
    · simp only [↓reduceIte]
      exact hWfT

  
  have hEmpty : WellFormedTangle5 khEmptyTangle := by
    unfold WellFormedTangle5 khEmptyTangle
    refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
    · intro d hd
      rw [List.mem_singleton] at hd
      subst hd
      simp
    · intro d hd
      rw [List.mem_singleton] at hd
      subst hd
      exact ⟨List.nodup_nil, fun _ he => by cases he⟩

  have hValid : ∀ (T : KhTangleComplex), WellFormedTangle5 T → khValidDiffSrcBool T = true := by
    rintro T ⟨_, _, hDiff⟩
    unfold khValidDiffSrcBool
    rw [List.all_eq_true]
    intro d hd
    rw [List.all_eq_true]
    rintro ⟨⟨srcIdx, tgtIdx⟩, lc⟩ he
    have hlt : srcIdx < d.objs.length := ((hDiff d hd).2 _ he).1
    rw [Nat.ble_eq]
    change srcIdx + 1 ≤ d.objs.length
    omega

  exact ⟨hEmpty, hAttach, hElim, hValid⟩

