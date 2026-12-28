import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part084

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tp_quotient_periodic_mesh_to_torus : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (L_a L_b : ℕ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      3 ≤ L_a →
      3 ≤ L_b →
      IsFC1TPUnitSqPeriodicMesh tris_ori L_a L_b mTris Ψ →
      ∃ (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ),
        IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf ∧
        IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ :=
by
 classical
 intro N₁ tris_ori L_a L_b mTris Ψ hOri₁ hNodup₁ hLa hLb hMesh
 have hBase : IsFC1TQLiftedMeshBase mTris Ψ := by
  rcases hMesh with ⟨hM_ne, hM_geom, hM_disj, _hM_conf, hM_cov, _hM_bdry, _hM_perm,
    _hΨ_cont, _hΨ_surj, _hΨ_inj, hΨ_perSN, hΨ_perWE, _hΨ_verts, _hΨ_aff⟩
  have hWrapCoord : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → x ≤ 1 / 2 →
      -(1 / 2 : ℝ) < (fc1tqWrapCoord x).1 ∧ (fc1tqWrapCoord x).1 ≤ 1 / 2 ∧
      (fc1tqWrapCoord x).1 + ((fc1tqWrapCoord x).2 : ℝ) = x := by
    intro x hlo hhi
    unfold fc1tqWrapCoord
    split_ifs with hx
    · subst hx; norm_num
    · exact ⟨lt_of_le_of_ne hlo (Ne.symm hx), hhi, by simp⟩
  have hWrapPt : ∀ p ∈ closedSquare2 (1 / 2),
      (fc1tqWrapPt p).1 ∈ fc1tpHalfFundSq ∧
      fc1tAddZ2 (fc1tqWrapPt p).1 (fc1tqWrapPt p).2 = p ∧
      Ψ (fc1tqWrapPt p).1 = Ψ p := by
    intro p hp
    rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
    obtain ⟨hwx1, hwx2, hwx_add⟩ := hWrapCoord p.1 hx_lo hx_hi
    obtain ⟨hwy1, hwy2, hwy_add⟩ := hWrapCoord p.2 hy_lo hy_hi
    refine ⟨⟨hwx1, hwx2, hwy1, hwy2⟩, Prod.ext hwx_add hwy_add, ?_⟩
    unfold fc1tqWrapPt fc1tqWrapCoord
    by_cases hx : p.1 = -(1 / 2 : ℝ) <;> by_cases hy : p.2 = -(1 / 2 : ℝ)
    · simp only [hx, hy, ↓reduceIte]
      calc Ψ (1 / 2, 1 / 2) = Ψ (1 / 2, -(1 / 2 : ℝ)) :=
            (hΨ_perSN (1 / 2) ⟨by norm_num, by norm_num⟩).symm
        _ = Ψ (-(1 / 2 : ℝ), -(1 / 2 : ℝ)) :=
            (hΨ_perWE (-(1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩).symm
        _ = Ψ p := congrArg Ψ (Prod.ext hx.symm hy.symm)
    · simp only [hx, hy, ↓reduceIte]
      calc Ψ (1 / 2, p.2) = Ψ (-(1 / 2 : ℝ), p.2) :=
            (hΨ_perWE p.2 ⟨hy_lo, hy_hi⟩).symm
        _ = Ψ p := congrArg Ψ (Prod.ext hx.symm rfl)
    · simp only [hx, hy, ↓reduceIte]
      calc Ψ (p.1, 1 / 2) = Ψ (p.1, -(1 / 2 : ℝ)) :=
            (hΨ_perSN p.1 ⟨hx_lo, hx_hi⟩).symm
        _ = Ψ p := congrArg Ψ (Prod.ext rfl hy.symm)
    · simp only [hx, hy, ↓reduceIte]
  have hTriVerts_sq : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ closedSquare2 (1 / 2) := by
    intro T hT q hq
    rw [hM_cov]
    exact ⟨T, hT, subset_convexHull ℝ (tri2Verts T) hq⟩
  have hHalf_inj : ∀ q₁ ∈ fc1tpHalfFundSq, ∀ q₂ ∈ fc1tpHalfFundSq, ∀ m₁ m₂ : ℤ × ℤ,
      fc1tAddZ2 q₁ m₁ = fc1tAddZ2 q₂ m₂ → q₁ = q₂ ∧ m₁ = m₂ := by
    intro q₁ hq₁ q₂ hq₂ m₁ m₂ hEq
    rcases Prod.mk.inj hEq with ⟨heq1, heq2⟩
    have hd1_lo : (-1 : ℝ) < ((m₂.1 - m₁.1 : ℤ) : ℝ) := by push_cast; linarith [hq₁.1, hq₂.2.1]
    have hd1_hi : ((m₂.1 - m₁.1 : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith [hq₁.2.1, hq₂.1]
    have hz1_lo : (-1 : ℤ) < m₂.1 - m₁.1 := by exact_mod_cast hd1_lo
    have hz1_hi : m₂.1 - m₁.1 < (1 : ℤ) := by exact_mod_cast hd1_hi
    have hm1 : m₁.1 = m₂.1 := by omega
    have hd2_lo : (-1 : ℝ) < ((m₂.2 - m₁.2 : ℤ) : ℝ) := by push_cast; linarith [hq₁.2.2.1, hq₂.2.2.2]
    have hd2_hi : ((m₂.2 - m₁.2 : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith [hq₁.2.2.2, hq₂.2.2.1]
    have hz2_lo : (-1 : ℤ) < m₂.2 - m₁.2 := by exact_mod_cast hd2_lo
    have hz2_hi : m₂.2 - m₁.2 < (1 : ℤ) := by exact_mod_cast hd2_hi
    have hm2 : m₁.2 = m₂.2 := by omega
    have hq_eq : q₁ = q₂ := by
      ext
      · rw [hm1] at heq1; linarith
      · rw [hm2] at heq2; linarith
    exact ⟨hq_eq, Prod.ext hm1 hm2⟩
  have hWrapEq_shift : ∀ q₁ ∈ closedSquare2 (1 / 2), ∀ q₂ ∈ closedSquare2 (1 / 2),
      (fc1tqWrapPt q₁).1 = (fc1tqWrapPt q₂).1 →
      ∃ d : ℤ × ℤ, q₂ = fc1tAddZ2 q₁ d := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have ha₁ := (hWrapPt q₁ hq₁).2.1
    have ha₂ := (hWrapPt q₂ hq₂).2.1
    have ha₁_1 : (fc1tqWrapPt q₁).1.1 + ((fc1tqWrapPt q₁).2.1 : ℝ) = q₁.1 := congrArg Prod.fst ha₁
    have ha₁_2 : (fc1tqWrapPt q₁).1.2 + ((fc1tqWrapPt q₁).2.2 : ℝ) = q₁.2 := congrArg Prod.snd ha₁
    have ha₂_1 : (fc1tqWrapPt q₂).1.1 + ((fc1tqWrapPt q₂).2.1 : ℝ) = q₂.1 := congrArg Prod.fst ha₂
    have ha₂_2 : (fc1tqWrapPt q₂).1.2 + ((fc1tqWrapPt q₂).2.2 : ℝ) = q₂.2 := congrArg Prod.snd ha₂
    have hEq1 : (fc1tqWrapPt q₁).1.1 = (fc1tqWrapPt q₂).1.1 := congrArg Prod.fst hEq
    have hEq2 : (fc1tqWrapPt q₁).1.2 = (fc1tqWrapPt q₂).1.2 := congrArg Prod.snd hEq
    refine ⟨((fc1tqWrapPt q₂).2.1 - (fc1tqWrapPt q₁).2.1,
             (fc1tqWrapPt q₂).2.2 - (fc1tqWrapPt q₁).2.2), ?_⟩
    ext
    · dsimp [fc1tAddZ2]; push_cast; linarith
    · dsimp [fc1tAddZ2]; push_cast; linarith
  have hShort_inj : ∀ q₁ ∈ closedSquare2 (1 / 2), ∀ q₂ ∈ closedSquare2 (1 / 2),
      |(q₂ - q₁).1| ≤ 1 / 4 → |(q₂ - q₁).2| ≤ 1 / 4 →
      (fc1tqWrapPt q₁).1 = (fc1tqWrapPt q₂).1 → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hd1 hd2 hEq
    obtain ⟨d, rfl⟩ := hWrapEq_shift q₁ hq₁ q₂ hq₂ hEq
    have h1 : |(d.1 : ℝ)| ≤ 1 / 4 := by
      simpa [fc1tAddZ2] using hd1
    have h2 : |(d.2 : ℝ)| ≤ 1 / 4 := by
      simpa [fc1tAddZ2] using hd2
    rcases abs_le.mp h1 with ⟨h1a, h1b⟩
    rcases abs_le.mp h2 with ⟨h2a, h2b⟩
    have hz1a : (-1 : ℤ) < d.1 := by exact_mod_cast (show (-1 : ℝ) < (d.1 : ℝ) by linarith)
    have hz1b : d.1 < (1 : ℤ) := by exact_mod_cast (show (d.1 : ℝ) < (1 : ℝ) by linarith)
    have hz2a : (-1 : ℤ) < d.2 := by exact_mod_cast (show (-1 : ℝ) < (d.2 : ℝ) by linarith)
    have hz2b : d.2 < (1 : ℤ) := by exact_mod_cast (show (d.2 : ℝ) < (1 : ℝ) by linarith)
    have hd01 : d.1 = 0 := by omega
    have hd02 : d.2 = 0 := by omega
    ext <;> simp [fc1tAddZ2, hd01, hd02]
  have hN₂_pos : 0 < fc1tqNumVerts mTris := by
    cases hm : mTris with
    | nil => exact absurd hm hM_ne
    | cons T₀ rest =>
      refine Finset.card_pos.mpr ⟨(fc1tqWrapPt T₀.1).1, ?_⟩
      unfold fc1tqFundVerts
      exact (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T₀, List.mem_cons_self, by simp⟩)
  have hTris₂_ne : fc1tqTris2 mTris ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [fc1tqTris2, List.length_map, List.length_attach, List.length_nil] at hlen
    exact hM_ne (List.eq_nil_of_length_eq_zero hlen)
  have hPFund_inj : Function.Injective (fc1tqPFund mTris) :=
    Subtype.val_injective.comp (fc1tqFundVerts mTris).equivFin.symm.injective
  have hPFund_orig : ∀ u : Fin (fc1tqNumVerts mTris),
      ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, (fc1tqWrapPt q).1 = fc1tqPFund mTris u := by
    intro u
    have hmem := ((fc1tqFundVerts mTris).equivFin.symm u).2
    unfold fc1tqFundVerts at hmem
    rcases List.mem_flatMap.mp ((@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mp hmem) with
      ⟨T, hT, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with heq | heq | heq
    · exact ⟨T, hT, T.1, Or.inl rfl, heq.symm⟩
    · exact ⟨T, hT, T.2.1, Or.inr (Or.inl rfl), heq.symm⟩
    · exact ⟨T, hT, T.2.2, Or.inr (Or.inr rfl), heq.symm⟩
  have hPFund_mem : ∀ u : Fin (fc1tqNumVerts mTris),
      fc1tqPFund mTris u ∈ fc1tpHalfFundSq := by
    intro u
    obtain ⟨T, hT, q, hq, heq⟩ := hPFund_orig u
    rw [← heq]
    exact (hWrapPt q (hTriVerts_sq T hT q hq)).1
  have hLattice_inj : ∀ u₁ u₂ : Fin (fc1tqNumVerts mTris), ∀ m₁ m₂ : ℤ × ℤ,
      fc1tAddZ2 (fc1tqPFund mTris u₁) m₁ = fc1tAddZ2 (fc1tqPFund mTris u₂) m₂ →
      u₁ = u₂ ∧ m₁ = m₂ := by
    intro u₁ u₂ m₁ m₂ hEq
    obtain ⟨hp_eq, hm_eq⟩ := hHalf_inj _ (hPFund_mem u₁) _ (hPFund_mem u₂) m₁ m₂ hEq
    exact ⟨hPFund_inj hp_eq, hm_eq⟩
  have hPFund_tri : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      let τ := fc1tqTriOfMem mTris T hT
      fc1tqPFund mTris τ.1 = (fc1tqWrapPt T.1).1 ∧
      fc1tqPFund mTris τ.2.1 = (fc1tqWrapPt T.2.1).1 ∧
      fc1tqPFund mTris τ.2.2 = (fc1tqWrapPt T.2.2).1 := by
    intro T hT
    exact ⟨by simp [fc1tqTriOfMem, fc1tqPFund],
           by simp [fc1tqTriOfMem, fc1tqPFund],
           by simp [fc1tqTriOfMem, fc1tqPFund]⟩
  have hTri_verts_dist : ∀ T ∈ mTris, T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.2.2 ≠ T.1 := by
    intro T hT
    have hdet := (hM_geom T hT).2.2.2.2.2.2
    refine ⟨?_, ?_, ?_⟩ <;> intro heq
    · rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    · rw [heq] at hdet; dsimp [det2D] at hdet; linarith
    · rw [← heq] at hdet; dsimp [det2D] at hdet; linarith
  have hTau_dist : ∀ τ ∈ fc1tqTris2 mTris,
      τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨T, hT⟩, _, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, _⟩ := hM_geom T hT
    obtain ⟨hd12, hd23, hd31⟩ := hTri_verts_dist T hT
    have hsq1 : T.1 ∈ closedSquare2 (1 / 2) := hTriVerts_sq T hT T.1 (Or.inl rfl)
    have hsq2 : T.2.1 ∈ closedSquare2 (1 / 2) := hTriVerts_sq T hT T.2.1 (Or.inr (Or.inl rfl))
    have hsq3 : T.2.2 ∈ closedSquare2 (1 / 2) := hTriVerts_sq T hT T.2.2 (Or.inr (Or.inr rfl))
    refine ⟨?_, ?_, ?_⟩ <;> intro heq
    · have hw := (congrArg (fc1tqPFund mTris) heq)
      rw [hp1, hp2] at hw
      exact hd12 (hShort_inj T.1 hsq1 T.2.1 hsq2 hg1 hg2 hw)
    · have hw := (congrArg (fc1tqPFund mTris) heq)
      rw [hp2, hp3] at hw
      exact hd23 (hShort_inj T.2.1 hsq2 T.2.2 hsq3 hg5 hg6 hw)
    · have hw := (congrArg (fc1tqPFund mTris) heq)
      rw [hp3, hp1] at hw
      have hg3' : |(T.1 - T.2.2).1| ≤ 1 / 4 := by
        dsimp at hg3 ⊢; rwa [abs_sub_comm]
      have hg4' : |(T.1 - T.2.2).2| ≤ 1 / 4 := by
        dsimp at hg4 ⊢; rwa [abs_sub_comm]
      exact hd31 (hShort_inj T.2.2 hsq3 T.1 hsq1 hg3' hg4' hw)
  have hPair_bound : ∀ T ∈ mTris, ∀ p ∈ tri2Verts T, ∀ q ∈ tri2Verts T,
      |(p - q).1| ≤ 1 / 4 ∧ |(p - q).2| ≤ 1 / 4 := by
    intro T hT p hp q hq
    obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, _⟩ := hM_geom T hT
    dsimp at hg1 hg2 hg3 hg4 hg5 hg6
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · simp
    · dsimp; rw [abs_sub_comm, abs_sub_comm (a := T.1.2)]; exact ⟨hg1, hg2⟩
    · dsimp; rw [abs_sub_comm, abs_sub_comm (a := T.1.2)]; exact ⟨hg3, hg4⟩
    · exact ⟨hg1, hg2⟩
    · simp
    · dsimp; rw [abs_sub_comm, abs_sub_comm (a := T.2.1.2)]; exact ⟨hg5, hg6⟩
    · exact ⟨hg3, hg4⟩
    · exact ⟨hg5, hg6⟩
    · simp
  have hSum3_lt : ∀ T ∈ mTris,
      |(T.1 + T.2.1 + T.2.2).1| < 3 / 2 ∧ |(T.1 + T.2.1 + T.2.2).2| < 3 / 2 := by
    intro T hT
    have hdet := (hM_geom T hT).2.2.2.2.2.2
    rcases abs_le.mp (hTriVerts_sq T hT T.1 (Or.inl rfl)).1 with ⟨x1a, x1b⟩
    rcases abs_le.mp (hTriVerts_sq T hT T.2.1 (Or.inr (Or.inl rfl))).1 with ⟨x2a, x2b⟩
    rcases abs_le.mp (hTriVerts_sq T hT T.2.2 (Or.inr (Or.inr rfl))).1 with ⟨x3a, x3b⟩
    rcases abs_le.mp (hTriVerts_sq T hT T.1 (Or.inl rfl)).2 with ⟨y1a, y1b⟩
    rcases abs_le.mp (hTriVerts_sq T hT T.2.1 (Or.inr (Or.inl rfl))).2 with ⟨y2a, y2b⟩
    rcases abs_le.mp (hTriVerts_sq T hT T.2.2 (Or.inr (Or.inr rfl))).2 with ⟨y3a, y3b⟩
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_contra hle
      have hx1 : T.1.1 = -(1 / 2) := by dsimp at hle; linarith
      have hx2 : T.2.1.1 = -(1 / 2) := by dsimp at hle; linarith
      have hx3 : T.2.2.1 = -(1 / 2) := by dsimp at hle; linarith
      have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
        simp [det2D, hx1, hx2, hx3]
      linarith
    · by_contra hge
      have hx1 : T.1.1 = 1 / 2 := by dsimp at hge; linarith
      have hx2 : T.2.1.1 = 1 / 2 := by dsimp at hge; linarith
      have hx3 : T.2.2.1 = 1 / 2 := by dsimp at hge; linarith
      have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
        simp [det2D, hx1, hx2, hx3]
      linarith
    · by_contra hle
      have hy1 : T.1.2 = -(1 / 2) := by dsimp at hle; linarith
      have hy2 : T.2.1.2 = -(1 / 2) := by dsimp at hle; linarith
      have hy3 : T.2.2.2 = -(1 / 2) := by dsimp at hle; linarith
      have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
        simp [det2D, hy1, hy2, hy3]
      linarith
    · by_contra hge
      have hy1 : T.1.2 = 1 / 2 := by dsimp at hge; linarith
      have hy2 : T.2.1.2 = 1 / 2 := by dsimp at hge; linarith
      have hy3 : T.2.2.2 = 1 / 2 := by dsimp at hge; linarith
      have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
        simp [det2D, hy1, hy2, hy3]
      linarith
  have hNodup_dTri : ((fc1tqTris2 mTris).map dTriFinset).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_m : i.val < mTris.length := by
      simpa [fc1tqTris2] using i.isLt
    have hj_m : j.val < mTris.length := by
      simpa [fc1tqTris2] using j.isLt
    let T₁ := mTris[i.val]'hi_m
    let T₂ := mTris[j.val]'hj_m
    have hT₁ : T₁ ∈ mTris := List.getElem_mem hi_m
    have hT₂ : T₂ ∈ mTris := List.getElem_mem hj_m
    let τ₁ := fc1tqTriOfMem mTris T₁ hT₁
    let τ₂ := fc1tqTriOfMem mTris T₂ hT₂
    have hEqFin : dTriFinset τ₁ = dTriFinset τ₂ := by
      simpa [fc1tqTris2, τ₁, τ₂, T₁, T₂] using hij
    have hτ₁_mem : τ₁ ∈ fc1tqTris2 mTris :=
      List.mem_map.mpr ⟨⟨T₁, hT₁⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨hdτ12, hdτ23, hdτ31⟩ := hTau_dist τ₁ hτ₁_mem
    obtain ⟨hp1_1, hp1_2, hp1_3⟩ := hPFund_tri T₁ hT₁
    obtain ⟨hp2_1, hp2_2, hp2_3⟩ := hPFund_tri T₂ hT₂
    have hMatch : ∀ u ∈ dTriFinset τ₁, ∃ b ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Finset (ℝ × ℝ)),
        (fc1tqWrapPt b).1 = fc1tqPFund mTris u := by
      intro u hu
      rw [hEqFin] at hu
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨T₂.1, by simp, hp2_1.symm⟩
      · exact ⟨T₂.2.1, by simp, hp2_2.symm⟩
      · exact ⟨T₂.2.2, by simp, hp2_3.symm⟩
    obtain ⟨b₀, hb₀_mem, hb₀_w⟩ := hMatch τ₁.1 (by simp [dTriFinset])
    obtain ⟨b₁, hb₁_mem, hb₁_w⟩ := hMatch τ₁.2.1 (by simp [dTriFinset])
    obtain ⟨b₂, hb₂_mem, hb₂_w⟩ := hMatch τ₁.2.2 (by simp [dTriFinset])
    have hb01 : b₀ ≠ b₁ := fun h => hdτ12 (hPFund_inj (by rw [← hb₀_w, ← hb₁_w, h]))
    have hb12 : b₁ ≠ b₂ := fun h => hdτ23 (hPFund_inj (by rw [← hb₁_w, ← hb₂_w, h]))
    have hb20 : b₂ ≠ b₀ := fun h => hdτ31 (hPFund_inj (by rw [← hb₂_w, ← hb₀_w, h]))
    obtain ⟨ht2_12, ht2_23, ht2_31⟩ := hTri_verts_dist T₂ hT₂
    have hSubB : ({b₀, b₁, b₂} : Finset (ℝ × ℝ)) ⊆ {T₂.1, T₂.2.1, T₂.2.2} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hCardB1 : ({b₀, b₁, b₂} : Finset (ℝ × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hb01, hb20.symm]),
          Finset.card_insert_of_notMem (by simp [hb12]), Finset.card_singleton]
    have hCardB2 : ({T₂.1, T₂.2.1, T₂.2.2} : Finset (ℝ × ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ht2_12, ht2_31.symm]),
          Finset.card_insert_of_notMem (by simp [ht2_23]), Finset.card_singleton]
    have hSetEqB : ({b₀, b₁, b₂} : Finset (ℝ × ℝ)) = {T₂.1, T₂.2.1, T₂.2.2} :=
      Finset.eq_of_subset_of_card_le hSubB (by omega)
    have hSumEqB : b₀ + b₁ + b₂ = T₂.1 + T₂.2.1 + T₂.2.2 := by
      have hs := congrArg (fun S : Finset (ℝ × ℝ) => ∑ x ∈ S, x) hSetEqB
      rw [Finset.sum_insert (by simp [hb01, hb20.symm]),
          Finset.sum_insert (by simp [hb12]), Finset.sum_singleton,
          Finset.sum_insert (by simp [ht2_12, ht2_31.symm]),
          Finset.sum_insert (by simp [ht2_23]), Finset.sum_singleton] at hs
      abel_nf at hs ⊢
      exact hs
    have hb₀_in : b₀ ∈ tri2Verts T₂ := by simpa [tri2Verts] using hb₀_mem
    have hb₁_in : b₁ ∈ tri2Verts T₂ := by simpa [tri2Verts] using hb₁_mem
    have hb₂_in : b₂ ∈ tri2Verts T₂ := by simpa [tri2Verts] using hb₂_mem
    obtain ⟨d₀, hd₀⟩ := hWrapEq_shift T₁.1 (hTriVerts_sq T₁ hT₁ T₁.1 (Or.inl rfl))
      b₀ (hTriVerts_sq T₂ hT₂ b₀ hb₀_in) (hp1_1.symm.trans hb₀_w.symm)
    obtain ⟨d₁, hd₁⟩ := hWrapEq_shift T₁.2.1 (hTriVerts_sq T₁ hT₁ T₁.2.1 (Or.inr (Or.inl rfl)))
      b₁ (hTriVerts_sq T₂ hT₂ b₁ hb₁_in) (hp1_2.symm.trans hb₁_w.symm)
    obtain ⟨d₂, hd₂⟩ := hWrapEq_shift T₁.2.2 (hTriVerts_sq T₁ hT₁ T₁.2.2 (Or.inr (Or.inr rfl)))
      b₂ (hTriVerts_sq T₂ hT₂ b₂ hb₂_in) (hp1_3.symm.trans hb₂_w.symm)
    have hd_same : ∀ (a b' : ℝ × ℝ) (d : ℤ × ℤ),
        a ∈ tri2Verts T₁ → b' ∈ tri2Verts T₂ → b' = fc1tAddZ2 a d → d = d₀ := by
      intro a b' d ha hb' hbd
      have hpa := hPair_bound T₁ hT₁ a ha T₁.1 (Or.inl rfl)
      have hpb := hPair_bound T₂ hT₂ b' hb' b₀ hb₀_in
      rcases abs_le.mp hpa.1 with ⟨a1a, a1b⟩
      rcases abs_le.mp hpa.2 with ⟨a2a, a2b⟩
      rcases abs_le.mp hpb.1 with ⟨b1a, b1b⟩
      rcases abs_le.mp hpb.2 with ⟨b2a, b2b⟩
      rw [hbd, hd₀] at b1a b1b b2a b2b
      dsimp [fc1tAddZ2] at a1a a1b a2a a2b b1a b1b b2a b2b
      have hz1a : (-1 : ℤ) < d.1 - d₀.1 := by
        exact_mod_cast (show (-1 : ℝ) < ((d.1 - d₀.1 : ℤ) : ℝ) by push_cast; linarith)
      have hz1b : d.1 - d₀.1 < (1 : ℤ) := by
        exact_mod_cast (show ((d.1 - d₀.1 : ℤ) : ℝ) < (1 : ℝ) by push_cast; linarith)
      have hz2a : (-1 : ℤ) < d.2 - d₀.2 := by
        exact_mod_cast (show (-1 : ℝ) < ((d.2 - d₀.2 : ℤ) : ℝ) by push_cast; linarith)
      have hz2b : d.2 - d₀.2 < (1 : ℤ) := by
        exact_mod_cast (show ((d.2 - d₀.2 : ℤ) : ℝ) < (1 : ℝ) by push_cast; linarith)
      exact Prod.ext (by omega) (by omega)
    have hd₁_eq : d₁ = d₀ := hd_same T₁.2.1 b₁ d₁ (Or.inr (Or.inl rfl)) hb₁_in hd₁
    have hd₂_eq : d₂ = d₀ := hd_same T₁.2.2 b₂ d₂ (Or.inr (Or.inr rfl)) hb₂_in hd₂
    rw [hd₁_eq] at hd₁
    rw [hd₂_eq] at hd₂
    obtain ⟨hS1_1, hS1_2⟩ := hSum3_lt T₁ hT₁
    obtain ⟨hS2_1, hS2_2⟩ := hSum3_lt T₂ hT₂
    rcases abs_lt.mp hS1_1 with ⟨s1x_lo, s1x_hi⟩
    rcases abs_lt.mp hS1_2 with ⟨s1y_lo, s1y_hi⟩
    rcases abs_lt.mp hS2_1 with ⟨s2x_lo, s2x_hi⟩
    rcases abs_lt.mp hS2_2 with ⟨s2y_lo, s2y_hi⟩
    have hSumRel1 : (T₂.1 + T₂.2.1 + T₂.2.2).1 = (T₁.1 + T₁.2.1 + T₁.2.2).1 + 3 * (d₀.1 : ℝ) := by
      have h1 := congrArg Prod.fst hSumEqB
      rw [hd₀, hd₁, hd₂] at h1
      dsimp [fc1tAddZ2] at h1 ⊢
      linarith
    have hSumRel2 : (T₂.1 + T₂.2.1 + T₂.2.2).2 = (T₁.1 + T₁.2.1 + T₁.2.2).2 + 3 * (d₀.2 : ℝ) := by
      have h2 := congrArg Prod.snd hSumEqB
      rw [hd₀, hd₁, hd₂] at h2
      dsimp [fc1tAddZ2] at h2 ⊢
      linarith
    have hd₀_1 : d₀.1 = 0 := by
      have ha : (-1 : ℤ) < d₀.1 := by
        exact_mod_cast (show (-1 : ℝ) < (d₀.1 : ℝ) by linarith)
      have hb : d₀.1 < (1 : ℤ) := by
        exact_mod_cast (show (d₀.1 : ℝ) < (1 : ℝ) by linarith)
      omega
    have hd₀_2 : d₀.2 = 0 := by
      have ha : (-1 : ℤ) < d₀.2 := by
        exact_mod_cast (show (-1 : ℝ) < (d₀.2 : ℝ) by linarith)
      have hb : d₀.2 < (1 : ℤ) := by
        exact_mod_cast (show (d₀.2 : ℝ) < (1 : ℝ) by linarith)
      omega
    have hd₀_eq : d₀ = (0, 0) := Prod.ext hd₀_1 hd₀_2
    have hb₀_eq : b₀ = T₁.1 := by rw [hd₀, hd₀_eq]; ext <;> simp [fc1tAddZ2]
    have hb₁_eq : b₁ = T₁.2.1 := by rw [hd₁, hd₀_eq]; ext <;> simp [fc1tAddZ2]
    have hb₂_eq : b₂ = T₁.2.2 := by rw [hd₂, hd₀_eq]; ext <;> simp [fc1tAddZ2]
    have hVertsEq : tri2Verts T₁ = tri2Verts T₂ := by
      have hcoe := congrArg (fun S : Finset (ℝ × ℝ) => (S : Set (ℝ × ℝ))) hSetEqB
      rw [hb₀_eq, hb₁_eq, hb₂_eq] at hcoe
      simpa [tri2Verts] using hcoe
    by_contra hne
    have hne' : (⟨i.val, hi_m⟩ : Fin mTris.length) ≠ ⟨j.val, hj_m⟩ := by
      intro h; exact hne (Fin.ext (Fin.mk.inj h))
    exact (hM_disj ⟨i.val, hi_m⟩ ⟨j.val, hj_m⟩ hne').1 hVertsEq
  have hIdx_inj : ∀ r s : Fin mTris.length,
      fc1tqTriOfMem mTris (mTris[r.val]'r.isLt) (List.getElem_mem r.isLt) =
        fc1tqTriOfMem mTris (mTris[s.val]'s.isLt) (List.getElem_mem s.isLt) → r = s := by
    intro r s hEq
    have hlen : ((fc1tqTris2 mTris).map dTriFinset).length = mTris.length := by
      simp [fc1tqTris2]
    have hr' : r.val < ((fc1tqTris2 mTris).map dTriFinset).length := hlen.symm ▸ r.isLt
    have hs' : s.val < ((fc1tqTris2 mTris).map dTriFinset).length := hlen.symm ▸ s.isLt
    let ir : Fin ((fc1tqTris2 mTris).map dTriFinset).length := ⟨r.val, hr'⟩
    let is_ : Fin ((fc1tqTris2 mTris).map dTriFinset).length := ⟨s.val, hs'⟩
    have hget : ((fc1tqTris2 mTris).map dTriFinset)[ir.val] =
        ((fc1tqTris2 mTris).map dTriFinset)[is_.val] := by
      simpa [fc1tqTris2, ir, is_] using congrArg dTriFinset hEq
    have hinj := (List.nodup_iff_injective_getElem.mp hNodup_dTri) (a₁ := ir) (a₂ := is_) hget
    exact Fin.ext (Fin.mk.inj hinj)
  have hTri_mem_inj : ∀ (T₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT₁ : T₁ ∈ mTris)
      (T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT₂ : T₂ ∈ mTris),
      fc1tqTriOfMem mTris T₁ hT₁ = fc1tqTriOfMem mTris T₂ hT₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ hEq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT₂
    have hij := hIdx_inj ⟨i, hi⟩ ⟨j, hj⟩ hEq
    exact congrArg (fun k : Fin mTris.length => mTris[k.val]'k.isLt) hij
  have hLift_eq : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris) (m : ℤ × ℤ),
      let τ := fc1tqTriOfMem mTris T hT
      let m₀ := (fc1tqWrapPt T.1).2
      fc1tLiftTri2D (fc1tqPFund mTris) (fc1tqSh1 mTris) (fc1tqSh2 mTris) τ m =
        fc1tqShiftTri T (m.1 - m₀.1, m.2 - m₀.2) := by
    intro T hT m
    let τ := fc1tqTriOfMem mTris T hT
    let pred : {x // x ∈ mTris} → Bool := fun x => decide (fc1tqTriOfMem mTris x.1 x.2 = τ)
    have hFind : ∃ hT' : T ∈ mTris, mTris.attach.find? pred = some ⟨T, hT'⟩ := by
      cases hOpt : mTris.attach.find? pred with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hOpt ⟨T, hT⟩ (List.mem_attach _ _)
        exact hnone (decide_eq_true rfl)
      | some x =>
        have hpred_b : pred x = true := List.find?_some hOpt
        rcases x with ⟨T', hT'⟩
        have hpred : fc1tqTriOfMem mTris T' hT' = τ := of_decide_eq_true hpred_b
        have hEqT : T' = T := hTri_mem_inj T' hT' T hT hpred
        subst hEqT
        exact ⟨hT', rfl⟩
    obtain ⟨hT', hFindEq⟩ := hFind
    have hSh1 : fc1tqSh1 mTris τ = ((fc1tqWrapPt T.2.1).2.1 - (fc1tqWrapPt T.1).2.1,
        (fc1tqWrapPt T.2.1).2.2 - (fc1tqWrapPt T.1).2.2) := by
      unfold fc1tqSh1; change (match mTris.attach.find? pred with | some ⟨T, _⟩ => _ | none => _) = _
      rw [hFindEq]
    have hSh2 : fc1tqSh2 mTris τ = ((fc1tqWrapPt T.2.2).2.1 - (fc1tqWrapPt T.1).2.1,
        (fc1tqWrapPt T.2.2).2.2 - (fc1tqWrapPt T.1).2.2) := by
      unfold fc1tqSh2; change (match mTris.attach.find? pred with | some ⟨T, _⟩ => _ | none => _) = _
      rw [hFindEq]
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    have hw1 := (hWrapPt T.1 (hTriVerts_sq T hT T.1 (Or.inl rfl))).2.1
    have hw2 := (hWrapPt T.2.1 (hTriVerts_sq T hT T.2.1 (Or.inr (Or.inl rfl)))).2.1
    have hw3 := (hWrapPt T.2.2 (hTriVerts_sq T hT T.2.2 (Or.inr (Or.inr rfl)))).2.1
    have hw1x := congrArg Prod.fst hw1; have hw1y := congrArg Prod.snd hw1
    have hw2x := congrArg Prod.fst hw2; have hw2y := congrArg Prod.snd hw2
    have hw3x := congrArg Prod.fst hw3; have hw3y := congrArg Prod.snd hw3
    dsimp only [fc1tLiftTri2D, fc1tqShiftTri]
    rw [hp1, hp2, hp3, hSh1, hSh2]
    dsimp only [fc1tAddZ2] at hw1x hw1y hw2x hw2y hw3x hw3y ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext <;> dsimp <;> push_cast <;> linarith
    · ext <;> dsimp <;> push_cast <;> linarith
    · ext <;> dsimp <;> push_cast <;> linarith
  have hGeom0 : ∀ τ ∈ fc1tqTris2 mTris,
      let T := fc1tLiftTri2D (fc1tqPFund mTris) (fc1tqSh1 mTris) (fc1tqSh2 mTris) τ (0, 0)
      |(T.2.1 - T.1).1| < 1 / 3 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
      |(T.2.2 - T.1).1| < 1 / 3 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
      |(T.2.2 - T.2.1).1| < 1 / 3 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨T₀, hT₀⟩, _, rfl⟩
    dsimp only
    rw [hLift_eq T₀ hT₀ (0, 0)]
    obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hdet⟩ := hM_geom T₀ hT₀
    have hd21 : (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).2.1 -
        (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).1 = T₀.2.1 - T₀.1 := by
      ext <;> dsimp [fc1tqShiftTri, fc1tAddZ2] <;> ring
    have hd31 : (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).2.2 -
        (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).1 = T₀.2.2 - T₀.1 := by
      ext <;> dsimp [fc1tqShiftTri, fc1tAddZ2] <;> ring
    have hd32 : (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).2.2 -
        (fc1tqShiftTri T₀ (0 - (fc1tqWrapPt T₀.1).2.1, 0 - (fc1tqWrapPt T₀.1).2.2)).2.1 = T₀.2.2 - T₀.2.1 := by
      ext <;> dsimp [fc1tqShiftTri, fc1tAddZ2] <;> ring
    rw [hd21, hd31, hd32]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hdet⟩
  have hCov : ∀ q : ℝ × ℝ, ∃ τ ∈ fc1tqTris2 mTris, ∃ m : ℤ × ℤ,
      q ∈ triHull2D (fc1tLiftTri2D (fc1tqPFund mTris) (fc1tqSh1 mTris) (fc1tqSh2 mTris) τ m) := by
    intro q
    let nx : ℤ := Int.floor (q.1 + (1 / 2 : ℝ))
    let ny : ℤ := Int.floor (q.2 + (1 / 2 : ℝ))
    let n : ℤ × ℤ := (nx, ny)
    let q' : ℝ × ℝ := (q.1 - (nx : ℝ), q.2 - (ny : ℝ))
    have hx_le : (nx : ℝ) ≤ q.1 + (1 / 2 : ℝ) := Int.floor_le (q.1 + (1 / 2 : ℝ))
    have hx_lt : q.1 + (1 / 2 : ℝ) < (nx : ℝ) + 1 := Int.lt_floor_add_one (q.1 + (1 / 2 : ℝ))
    have hy_le : (ny : ℝ) ≤ q.2 + (1 / 2 : ℝ) := Int.floor_le (q.2 + (1 / 2 : ℝ))
    have hy_lt : q.2 + (1 / 2 : ℝ) < (ny : ℝ) + 1 := Int.lt_floor_add_one (q.2 + (1 / 2 : ℝ))
    have hq'_sq : q' ∈ closedSquare2 (1 / 2) :=
      ⟨abs_le.mpr ⟨by dsimp [q']; linarith, by dsimp [q']; linarith⟩,
       abs_le.mpr ⟨by dsimp [q']; linarith, by dsimp [q']; linarith⟩⟩
    rw [hM_cov] at hq'_sq
    obtain ⟨T, hT, hq'_in⟩ := hq'_sq
    let τ := fc1tqTriOfMem mTris T hT
    let m₀ := (fc1tqWrapPt T.1).2
    let m : ℤ × ℤ := (m₀.1 + n.1, m₀.2 + n.2)
    have hτ_mem : τ ∈ fc1tqTris2 mTris :=
      List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
    refine ⟨τ, hτ_mem, m, ?_⟩
    rw [hLift_eq T hT m]
    have hmn : (m.1 - m₀.1, m.2 - m₀.2) = n := Prod.ext (by dsimp [m]; omega) (by dsimp [m]; omega)
    rw [hmn]
    let A_n : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
      AffineMap.id ℝ (ℝ × ℝ) + AffineMap.const ℝ (ℝ × ℝ) ((n.1 : ℝ), (n.2 : ℝ))
    have hImg : A_n '' triHull2D T = triHull2D (fc1tqShiftTri T n) := by
      unfold triHull2D
      rw [AffineMap.image_convexHull]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2])
        · exact Or.inr (Or.inl (by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2]))
        · exact Or.inr (Or.inr (by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨T.1, Or.inl rfl, by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2]⟩
        · exact ⟨T.2.1, Or.inr (Or.inl rfl), by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2]⟩
        · exact ⟨T.2.2, Or.inr (Or.inr rfl), by ext <;> simp [A_n, fc1tqShiftTri, fc1tAddZ2]⟩
    rw [← hImg]
    refine ⟨q', hq'_in, ?_⟩
    ext <;> dsimp [A_n, q'] <;> ring
  exact ⟨hWrapPt, hN₂_pos, hTris₂_ne, hTau_dist, hNodup_dTri, hPFund_inj, hPFund_mem,
    hLattice_inj, hPFund_orig, hPFund_tri, hIdx_inj, hLift_eq, hGeom0, hCov⟩
 have hConf : ∀ τ₁ ∈ fc1tqTris2 mTris, ∀ m₁ : ℤ × ℤ,
     ∀ τ₂ ∈ fc1tqTris2 mTris, ∀ m₂ : ℤ × ℤ,
       let T₁ := fc1tLiftTri2D (fc1tqPFund mTris) (fc1tqSh1 mTris) (fc1tqSh2 mTris) τ₁ m₁
       let T₂ := fc1tLiftTri2D (fc1tqPFund mTris) (fc1tqSh1 mTris) (fc1tqSh2 mTris) τ₂ m₂
       ((τ₁, m₁) ≠ (τ₂, m₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
       triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
  rcases hMesh with ⟨_hM_ne, hM_geom, hM_disj, hM_conf, hM_cov, hM_bdry, _hM_perm,
    _hΨ_cont, _hΨ_surj, _hΨ_inj, _hΨ_perSN, _hΨ_perWE, _hΨ_verts, _hΨ_aff⟩
  rcases hBase with ⟨_hWrapPt, _hN₂_pos, _hTris₂_ne, _hTau_dist, _hNodup_dTri,
    _hPFund_inj, _hPFund_mem, _hLattice_inj, _hPFund_orig, _hPFund_tri,
    hIdx_inj, hLift_eq, _hGeom0, _hCov⟩
  let shiftAff (n : ℤ × ℤ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    AffineMap.id ℝ (ℝ × ℝ) + AffineMap.const ℝ (ℝ × ℝ) ((n.1 : ℝ), (n.2 : ℝ))
  let shiftHomeo (n : ℤ × ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    Homeomorph.addRight ((n.1 : ℝ), (n.2 : ℝ))
  have hShiftAff_eq : ∀ (n : ℤ × ℤ) (p : ℝ × ℝ), shiftAff n p = fc1tAddZ2 p n := by
    intro n p; ext <;> simp [shiftAff, fc1tAddZ2]
  have hShiftHomeo_eq : ∀ (n : ℤ × ℤ) (p : ℝ × ℝ), shiftHomeo n p = fc1tAddZ2 p n := by
    intro n p; ext <;> simp [shiftHomeo, fc1tAddZ2]
  have hShift_inj : ∀ n : ℤ × ℤ, Function.Injective (fun p => fc1tAddZ2 p n) := by
    intro n p₁ p₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by linarith) (by linarith)
  have hShift_verts : ∀ T (n : ℤ × ℤ),
      tri2Verts (fc1tqShiftTri T n) = (fun p => fc1tAddZ2 p n) '' tri2Verts T := by
    intro T n
    ext x
    simp only [tri2Verts, fc1tqShiftTri, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨T.1, Or.inl rfl, rfl⟩
      · exact ⟨T.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨T.2.2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hShift_hull : ∀ T (n : ℤ × ℤ),
      triHull2D (fc1tqShiftTri T n) = (fun p => fc1tAddZ2 p n) '' triHull2D T := by
    intro T n
    change triHull2D (fc1tqShiftTri T n) = (shiftAff n) '' triHull2D T
    unfold triHull2D
    rw [AffineMap.image_convexHull]
    congr 1
    change tri2Verts (fc1tqShiftTri T n) = (shiftAff n) '' tri2Verts T
    simp only [hShiftAff_eq]
    exact hShift_verts T n
  have hShift_int : ∀ T (n : ℤ × ℤ),
      interior (triHull2D (fc1tqShiftTri T n)) =
        (fun p => fc1tAddZ2 p n) '' interior (triHull2D T) := by
    intro T n
    rw [hShift_hull T n]
    change interior ((shiftHomeo n) '' triHull2D T) = (shiftHomeo n) '' interior (triHull2D T)
    exact ((shiftHomeo n).image_interior (triHull2D T)).symm
  have hShift_zero : ∀ T, fc1tqShiftTri T (0, 0) = T := by
    intro T; rcases T with ⟨a, b, c⟩; ext <;> simp [fc1tqShiftTri, fc1tAddZ2]
  have hShift_add : ∀ T (n₁ n₂ : ℤ × ℤ),
      fc1tqShiftTri (fc1tqShiftTri T n₁) n₂ = fc1tqShiftTri T (n₁.1 + n₂.1, n₁.2 + n₂.2) := by
    intro T n₁ n₂
    rcases T with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext <;> dsimp [fc1tqShiftTri, fc1tAddZ2] <;> push_cast <;> ring)
  have hTriVerts_sq : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ closedSquare2 (1 / 2) := by
    intro T hT q hq
    rw [hM_cov]
    exact ⟨T, hT, subset_convexHull ℝ (tri2Verts T) hq⟩
  have hConv_sq : Convex ℝ (closedSquare2 (1 / 2)) := by
    intro x hx y hy a b ha hb hab
    rcases abs_le.mp hx.1 with ⟨hx1a, hx1b⟩
    rcases abs_le.mp hx.2 with ⟨hx2a, hx2b⟩
    rcases abs_le.mp hy.1 with ⟨hy1a, hy1b⟩
    rcases abs_le.mp hy.2 with ⟨hy2a, hy2b⟩
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp
    · calc -(1 / 2 : ℝ) = (a + b) * (-(1 / 2 : ℝ)) := by rw [hab, one_mul]
        _ = a * (-(1 / 2 : ℝ)) + b * (-(1 / 2 : ℝ)) := by ring
        _ ≤ a * x.1 + b * y.1 := add_le_add (mul_le_mul_of_nonneg_left hx1a ha) (mul_le_mul_of_nonneg_left hy1a hb)
    · calc a * x.1 + b * y.1 ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hx1b ha) (mul_le_mul_of_nonneg_left hy1b hb)
        _ = (a + b) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [hab, one_mul]
    · calc -(1 / 2 : ℝ) = (a + b) * (-(1 / 2 : ℝ)) := by rw [hab, one_mul]
        _ = a * (-(1 / 2 : ℝ)) + b * (-(1 / 2 : ℝ)) := by ring
        _ ≤ a * x.2 + b * y.2 := add_le_add (mul_le_mul_of_nonneg_left hx2a ha) (mul_le_mul_of_nonneg_left hy2a hb)
    · calc a * x.2 + b * y.2 ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hx2b ha) (mul_le_mul_of_nonneg_left hy2b hb)
        _ = (a + b) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [hab, one_mul]
  have hTriHull_sq : ∀ T ∈ mTris, triHull2D T ⊆ closedSquare2 (1 / 2) :=
    fun T hT => convexHull_min (hTriVerts_sq T hT) hConv_sq
  have hInt_sq : ∀ T ∈ mTris, ∀ p ∈ interior (triHull2D T), |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 := by
    intro T hT p hp
    have hp_int : p ∈ interior (closedSquare2 (1 / 2)) := interior_mono (hTriHull_sq T hT) hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
    have h1_hi : (p.1 + ε / 2, p.2) ∈ closedSquare2 (1 / 2) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by linarith)]
      exact max_lt (by linarith) hε
    have h1_lo : (p.1 - ε / 2, p.2) ∈ closedSquare2 (1 / 2) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hsub : p.1 - ε / 2 - p.1 = -(ε / 2) := by ring
      rw [hsub, sub_self, abs_neg, abs_zero, abs_of_pos (by linarith)]
      exact max_lt (by linarith) hε
    have h2_hi : (p.1, p.2 + ε / 2) ∈ closedSquare2 (1 / 2) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by linarith)]
      exact max_lt hε (by linarith)
    have h2_lo : (p.1, p.2 - ε / 2) ∈ closedSquare2 (1 / 2) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hsub : p.2 - ε / 2 - p.2 = -(ε / 2) := by ring
      rw [sub_self, hsub, abs_zero, abs_neg, abs_of_pos (by linarith)]
      exact max_lt hε (by linarith)
    exact ⟨abs_lt.mpr ⟨by linarith [(abs_le.mp h1_lo.1).1], by linarith [(abs_le.mp h1_hi.1).2]⟩,
           abs_lt.mpr ⟨by linarith [(abs_le.mp h2_lo.2).1], by linarith [(abs_le.mp h2_hi.2).2]⟩⟩
  have hCombo3_mem : ∀ {S : Set (ℝ × ℝ)} {v₀ v₁ v₂ : ℝ × ℝ} {α β γ : ℝ},
      Convex ℝ S → 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      (0 < α → v₀ ∈ S) → (0 < β → v₁ ∈ S) → (0 < γ → v₂ ∈ S) →
      α • v₀ + β • v₁ + γ • v₂ ∈ S := by
    intro S v₀ v₁ v₂ α β γ hConv hα hβ hγ hsum hv₀ hv₁ hv₂
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [zero_smul, zero_add]
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have hγ1 : γ = 1 := by linarith
        subst hγ1; simpa using hv₂ zero_lt_one
      · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · have hβ1 : β = 1 := by linarith
          subst hβ1; simpa using hv₁ zero_lt_one
        · exact hConv (hv₁ hβ_pos) (hv₂ hγ_pos) hβ hγ (by linarith)
    · by_cases hbg : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hv₀ zero_lt_one
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
        have hq_mem : (β / (β + γ)) • v₁ + (γ / (β + γ)) • v₂ ∈ S := by
          rcases eq_or_lt_of_le hβ with rfl | hβ_pos
          · have hγ_eq : γ / (0 + γ) = 1 := by rw [zero_add, div_self (by linarith)]
            rw [zero_div, zero_smul, zero_add, hγ_eq, one_smul]
            exact hv₂ (by linarith)
          · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
            · have hβ_eq : β / (β + 0) = 1 := by rw [add_zero, div_self (by linarith)]
              rw [zero_div, zero_smul, add_zero, hβ_eq, one_smul]
              exact hv₁ hβ_pos
            · exact hConv (hv₁ hβ_pos) (hv₂ hγ_pos)
                (div_nonneg hβ (le_of_lt hbg_pos)) (div_nonneg hγ (le_of_lt hbg_pos))
                (by rw [← add_div, div_self hbg])
        have hcomb := hConv (hv₀ hα_pos) hq_mem hα (le_of_lt hbg_pos) (by linarith)
        have heq : α • v₀ + (β + γ) • ((β / (β + γ)) • v₁ + (γ / (β + γ)) • v₂) =
            α • v₀ + β • v₁ + γ • v₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg, mul_div_cancel₀ _ hbg, add_assoc]
        rwa [heq] at hcomb
  have hTriHull_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
    intro T p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) := {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        x = α • T.1 + β • T.2.1 + γ • T.2.2}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ B := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
          a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> dsimp <;> ring
      exact convexHull_min hSub hConvB hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      exact hCombo3_mem (convex_convexHull ℝ _) hα hβ hγ hsum
        (fun _ => subset_convexHull ℝ _ (Or.inl rfl))
        (fun _ => subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
        (fun _ => subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  have hPairHull_bary : ∀ (u v p : ℝ × ℝ),
      p ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) ↔
        ∃ α ∈ Set.Icc (0 : ℝ) 1, p = (1 - α) • u + α • v := by
    intro u v p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) := {x | ∃ α ∈ Set.Icc (0 : ℝ) 1, x = (1 - α) • u + α • v}
      have hSub : ({u, v} : Set (ℝ × ℝ)) ⊆ B := by
        rintro x (rfl | rfl)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨α₁, ⟨hα₁a, hα₁b⟩, rfl⟩ y ⟨α₂, ⟨hα₂a, hα₂b⟩, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, ⟨by positivity, by nlinarith⟩, ?_⟩
        have h1 : 1 - (a * α₁ + b * α₂) = a * (1 - α₁) + b * (1 - α₂) := by linarith
        ext <;> dsimp <;> rw [h1] <;> ring
      exact convexHull_min hSub hConvB hp
    · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
      exact (convex_convexHull ℝ ({u, v} : Set (ℝ × ℝ)))
        (subset_convexHull ℝ _ (Or.inl rfl)) (subset_convexHull ℝ _ (Or.inr rfl))
        (by linarith) h0 (by ring)
  have hFaceRestrict : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ v ∈ tri2Verts T, f v ≤ c) →
      ∀ p ∈ triHull2D T, f p = c → p ∈ convexHull ℝ {v ∈ tri2Verts T | f v = c} := by
    intro T f c hle p hp hfp
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriHull_bary T p).mp hp
    have hf_lin : f (α • T.1 + β • T.2.1 + γ • T.2.2) = α * f T.1 + β * f T.2.1 + γ * f T.2.2 := by
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hf_lin] at hfp
    have h1 := hle T.1 (Or.inl rfl)
    have h2 := hle T.2.1 (Or.inr (Or.inl rfl))
    have h3 := hle T.2.2 (Or.inr (Or.inr rfl))
    have hm1 : 0 ≤ α * (c - f T.1) := mul_nonneg hα (by linarith)
    have hm2 : 0 ≤ β * (c - f T.2.1) := mul_nonneg hβ (by linarith)
    have hm3 : 0 ≤ γ * (c - f T.2.2) := mul_nonneg hγ (by linarith)
    have hzero : α * (c - f T.1) + β * (c - f T.2.1) + γ * (c - f T.2.2) = 0 := by
      linear_combination c * hsum - hfp
    exact hCombo3_mem (convex_convexHull ℝ _) hα hβ hγ hsum
      (fun hpos => subset_convexHull ℝ _ ⟨Or.inl rfl, by
        by_contra hne
        have : 0 < α * (c - f T.1) := mul_pos hpos (by linarith [lt_of_le_of_ne h1 hne])
        linarith⟩)
      (fun hpos => subset_convexHull ℝ _ ⟨Or.inr (Or.inl rfl), by
        by_contra hne
        have : 0 < β * (c - f T.2.1) := mul_pos hpos (by linarith [lt_of_le_of_ne h2 hne])
        linarith⟩)
      (fun hpos => subset_convexHull ℝ _ ⟨Or.inr (Or.inr rfl), by
        by_contra hne
        have : 0 < γ * (c - f T.2.2) := mul_pos hpos (by linarith [lt_of_le_of_ne h3 hne])
        linarith⟩)
  set M_a := 4 * L_a
  set M_b := 4 * L_b
  set Q4 := fc1tpSymmSqPoly M_a M_b
  have hMa_pos : 0 < M_a := by omega
  have hMb_pos : 0 < M_b := by omega
  have hBindCast : ∀ l : List ℕ,
      (do let a ← l; pure (a : ℝ)) = l.map (fun a : ℕ => (a : ℝ)) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => exact congrArg ((a : ℝ) :: ·) ih
  let qS : List (ℝ × ℝ) := (List.range M_a).map (fun k : ℕ => (-(1 / 2 : ℝ) + (k : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ)))
  let qE : List (ℝ × ℝ) := (List.range M_b).map (fun j : ℕ => ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (M_b : ℝ)))
  let qN : List (ℝ × ℝ) := (List.range M_a).map (fun k : ℕ => ((1 / 2 : ℝ) - (k : ℝ) / (M_a : ℝ), (1 / 2 : ℝ)))
  let qW : List (ℝ × ℝ) := (List.range M_b).map (fun j : ℕ => (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (j : ℝ) / (M_b : ℝ)))
  have hQ4_eq : Q4 = qS ++ qE ++ qN ++ qW := by
    dsimp only [Q4, fc1tpSymmSqPoly, qS, qE, qN, qW]
    simp only [hBindCast, List.map_map]
    rfl
  have hGetEq : ∀ {l₁ l₂ : List (ℝ × ℝ)} (heq : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
      l₁[i]'hi = l₂[i]'(heq ▸ hi) := by
    rintro l₁ _ rfl i hi; rfl
  have hQ4_len : Q4.length = 2 * M_a + 2 * M_b := by
    rw [hQ4_eq]
    simp only [qS, qE, qN, qW, List.length_append, List.length_map, List.length_range]
    omega
  have hQ4_get :
      (∀ k : ℕ, (hk : k < M_a) →
        Q4[k]'(by omega) = (-(1 / 2 : ℝ) + (k : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ))) ∧
      (∀ j : ℕ, (hj : j < M_b) →
        Q4[M_a + j]'(by omega) = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (M_b : ℝ))) ∧
      (∀ m : ℕ, (hm : m < M_a) →
        Q4[M_a + M_b + m]'(by omega) = ((1 / 2 : ℝ) - (m : ℝ) / (M_a : ℝ), (1 / 2 : ℝ))) ∧
      (∀ m : ℕ, (hm : m < M_b) →
        Q4[2 * M_a + M_b + m]'(by omega) = (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (m : ℝ) / (M_b : ℝ))) := by
    have hlenS : qS.length = M_a := by simp [qS]
    have hlenE : qE.length = M_b := by simp [qE]
    have hlenN : qN.length = M_a := by simp [qN]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hGetEq hQ4_eq,
          List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
          List.getElem_append_left (by simp [hlenS, hlenE]; omega),
          List.getElem_append_left (by simp [hlenS]; omega)]
      simp [qS]
    · intro j hj
      rw [hGetEq hQ4_eq,
          List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
          List.getElem_append_left (by simp [hlenS, hlenE]; omega),
          List.getElem_append_right (by simp [hlenS])]
      simp [qE, hlenS]
    · intro m hm
      rw [hGetEq hQ4_eq,
          List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
          List.getElem_append_right (by simp [hlenS, hlenE])]
      simp [qN, hlenS, hlenE]
    · intro m hm
      rw [hGetEq hQ4_eq,
          List.getElem_append_right (by simp [hlenS, hlenE, hlenN]; omega)]
      have hsub : 2 * M_a + M_b + m - (M_a + (M_b + M_a)) = m := by omega
      simp [qW, hlenS, hlenE, hlenN, hsub]
  have hSideConsec : ∀ (M : ℕ) (f g : (ℝ × ℝ) →ₗ[ℝ] ℝ) (γ : ℕ → ℝ × ℝ),
      0 < M →
      (∀ r : ℕ, f (γ r) = 1 / 2 ∧ g (γ r) = -(1 / 2 : ℝ) + (r : ℝ) / (M : ℝ)) →
      (∀ p ∈ closedSquare2 (1 / 2), f p ≤ 1 / 2 ∧ -(1 / 2 : ℝ) ≤ g p ∧ g p ≤ 1 / 2) →
      (∀ a b c : ℝ × ℝ, f a = 1 / 2 → f b = 1 / 2 → f c = 1 / 2 → det2D (b - a) (c - a) = 0) →
      (∀ p q : ℝ × ℝ, f p = 1 / 2 → f q = 1 / 2 → g p = g q → p = q) →
      (∀ j : ℕ, j < M → ∃ E ∈ mTris, γ j ∈ tri2Verts E ∧ γ (j + 1) ∈ tri2Verts E) →
      ∀ T ∈ mTris,
        let B := {v ∈ tri2Verts T | f v = 1 / 2}
        B = ∅ ∨ (∃ r ≤ M, B = {γ r}) ∨ (∃ r < M, B = {γ r, γ (r + 1)}) := by
    intro M f g γ hM hγ hfg_sq hColl hfg_inj hSegs
    have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
    have hγ_inj : Function.Injective γ := by
      intro r s hrs
      have hgr := (hγ r).2; have hgs := (hγ s).2
      have heq : -(1 / 2 : ℝ) + (r : ℝ) / (M : ℝ) = -(1 / 2 : ℝ) + (s : ℝ) / (M : ℝ) := by
        rw [← hgr, ← hgs, hrs]
      have hdiv : (r : ℝ) / (M : ℝ) = (s : ℝ) / (M : ℝ) := by linarith
      have hcast : (r : ℝ) = (s : ℝ) := by
        have := congrArg (· * (M : ℝ)) hdiv
        simpa [div_mul_cancel₀ _ hMR_ne] using this
      exact Nat.cast_injective hcast
    have hNoThree : ∀ T ∈ mTris, ∀ x y z : ℝ × ℝ,
        x ∈ tri2Verts T → f x = 1 / 2 →
        y ∈ tri2Verts T → f y = 1 / 2 →
        z ∈ tri2Verts T → f z = 1 / 2 →
        x ≠ y → y ≠ z → z ≠ x → False := by
      intro T hT x y z hx hfx hy hfy hz hfz hxy hyz hzx
      have hSub : ({x, y, z} : Finset (ℝ × ℝ)) ⊆ {T.1, T.2.1, T.2.2} := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simpa [tri2Verts]
      have hCard3 : ({x, y, z} : Finset (ℝ × ℝ)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have hCardT : ({T.1, T.2.1, T.2.2} : Finset (ℝ × ℝ)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      have hEqSet : ({x, y, z} : Finset (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} :=
        Finset.eq_of_subset_of_card_le hSub (by omega)
      have hfT : ∀ w ∈ ({T.1, T.2.1, T.2.2} : Finset (ℝ × ℝ)), f w = 1 / 2 := by
        intro w hw; rw [← hEqSet] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hdet0 := hColl T.1 T.2.1 T.2.2 (hfT T.1 (by simp)) (hfT T.2.1 (by simp)) (hfT T.2.2 (by simp))
      linarith [(hM_geom T hT).2.2.2.2.2.2]
    have hEj_face : ∀ j : ℕ, j < M → ∀ E ∈ mTris,
        γ j ∈ tri2Verts E → γ (j + 1) ∈ tri2Verts E →
        ∀ w ∈ tri2Verts E, f w = 1 / 2 → w = γ j ∨ w = γ (j + 1) := by
      intro j _ E hE hγj hγj1 w hw hfw
      by_contra hne
      rw [not_or] at hne
      have hj_ne : γ j ≠ γ (j + 1) := fun h => by have := hγ_inj h; omega
      exact hNoThree E hE (γ j) (γ (j + 1)) w hγj (hγ j).1 hγj1 (hγ (j + 1)).1 hw hfw
        hj_ne (Ne.symm hne.2) hne.1
    have hInter_face : ∀ T ∈ mTris, ∀ j : ℕ, j < M →
        ∀ p ∈ triHull2D T, f p = 1 / 2 →
        g (γ j) ≤ g p → g p ≤ g (γ (j + 1)) →
        p ∈ convexHull ℝ ({v ∈ tri2Verts T | f v = 1 / 2} ∩ {γ j, γ (j + 1)}) := by
      intro T hT j hj p hp hfp hg_lo hg_hi
      obtain ⟨E, hE, hγj, hγj1⟩ := hSegs j hj
      let α : ℝ := (g p - g (γ j)) * (M : ℝ)
      have hdiff_g : g (γ (j + 1)) - g (γ j) = 1 / (M : ℝ) := by
        rw [(hγ (j + 1)).2, (hγ j).2]; push_cast; field_simp [hMR_ne]; ring
      have hα0 : 0 ≤ α := mul_nonneg (by linarith) (le_of_lt hMR_pos)
      have hα1 : α ≤ 1 := by
        dsimp [α]
        calc (g p - g (γ j)) * (M : ℝ) ≤ (g (γ (j + 1)) - g (γ j)) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hMR_pos)
          _ = 1 := by rw [hdiff_g, one_div_mul_cancel hMR_ne]
      have hp_eq : p = (1 - α) • γ j + α • γ (j + 1) := by
        apply hfg_inj _ _ hfp
        · simp only [map_add, map_smul, smul_eq_mul, (hγ j).1, (hγ (j + 1)).1]; ring
        · simp only [map_add, map_smul, smul_eq_mul]
          have hcalc : (1 - α) * g (γ j) + α * g (γ (j + 1)) = g (γ j) + α * (g (γ (j + 1)) - g (γ j)) := by ring
          rw [hcalc, hdiff_g]
          dsimp [α]; field_simp [hMR_ne]; ring
      have hp_E : p ∈ triHull2D E := by
        have hp_pair : p ∈ convexHull ℝ ({γ j, γ (j + 1)} : Set (ℝ × ℝ)) :=
          (hPairHull_bary (γ j) (γ (j + 1)) p).mpr ⟨α, ⟨hα0, hα1⟩, hp_eq⟩
        exact convexHull_mono (by rintro x (rfl | rfl) <;> assumption) hp_pair
      have hp_inter : p ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts E) := by
        rw [← hM_conf T hT E hE]; exact ⟨hp, hp_E⟩
      let S := tri2Verts T ∩ tri2Verts E
      let K_good : Set (ℝ × ℝ) :=
        {x | f x ≤ 1 / 2 ∧ (f x = 1 / 2 → x ∈ convexHull ℝ ({v ∈ tri2Verts T | f v = 1 / 2} ∩ {γ j, γ (j + 1)}))}
      have hS_in_K : S ⊆ K_good := by
        intro w hw
        have hfw_le := (hfg_sq w (hTriVerts_sq T hT w hw.1)).1
        refine ⟨hfw_le, fun hfw_eq => subset_convexHull ℝ _ ⟨⟨hw.1, hfw_eq⟩, hEj_face j hj E hE hγj hγj1 w hw.2 hfw_eq⟩⟩
      have hConvK : Convex ℝ K_good := by
        rintro x ⟨hfx, hx_eq⟩ y ⟨hfy, hy_eq⟩ a b ha hb hab
        have hfab : f (a • x + b • y) = a * f x + b * f y := by simp [map_add, map_smul, smul_eq_mul]
        refine ⟨by rw [hfab]; nlinarith, fun heq => ?_⟩
        rw [hfab] at heq
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simp only [zero_smul, zero_add, one_smul]
          exact hy_eq (by linarith)
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; simp only [one_smul, zero_smul, add_zero]
            exact hx_eq (by linarith)
          · exact (convex_convexHull ℝ _) (hx_eq (by nlinarith)) (hy_eq (by nlinarith)) ha hb hab
      exact (convexHull_min hS_in_K hConvK hp_inter).2 hfp
    intro T hT
    dsimp only
    let B := {v ∈ tri2Verts T | f v = 1 / 2}
    have hInGrid : ∀ v ∈ B, ∃ r ≤ M, v = γ r := by
      intro v hv
      obtain ⟨_, hgv_lo, hgv_hi⟩ := hfg_sq v (hTriVerts_sq T hT v hv.1)
      rcases eq_or_lt_of_le hgv_hi with hgv_top | hgv_lt
      · refine ⟨M, le_rfl, hfg_inj _ _ hv.2 (hγ M).1 ?_⟩
        rw [hgv_top, (hγ M).2, div_self hMR_ne]; ring
      · let u_real : ℝ := (g v + 1 / 2) * (M : ℝ)
        have hu_nn : 0 ≤ u_real := mul_nonneg (by linarith) (le_of_lt hMR_pos)
        have hu_lt : u_real < (M : ℝ) := by
          dsimp [u_real]
          calc (g v + 1 / 2) * (M : ℝ) < (1 / 2 + 1 / 2) * (M : ℝ) :=
                mul_lt_mul_of_pos_right (by linarith) hMR_pos
            _ = (M : ℝ) := by ring
        let j : ℕ := (Int.floor u_real).toNat
        have hfl_nn : 0 ≤ Int.floor u_real := Int.floor_nonneg.mpr hu_nn
        have hj_int : (j : ℤ) = Int.floor u_real := Int.toNat_of_nonneg hfl_nn
        have hj_real : (j : ℝ) = (Int.floor u_real : ℝ) := by exact_mod_cast hj_int
        have hj_lt_M : j < M := by
          have h1 : (j : ℝ) ≤ u_real := hj_real ▸ Int.floor_le u_real
          exact_mod_cast lt_of_le_of_lt h1 hu_lt
        have hg_lo : g (γ j) ≤ g v := by
          rw [(hγ j).2]
          have h1 : (j : ℝ) ≤ (g v + 1 / 2) * (M : ℝ) := hj_real ▸ Int.floor_le u_real
          have h2 := (div_le_iff₀ hMR_pos).mpr h1
          linarith
        have hg_hi : g v ≤ g (γ (j + 1)) := by
          rw [(hγ (j + 1)).2]
          have h1 : (g v + 1 / 2) * (M : ℝ) < ((j + 1 : ℕ) : ℝ) := by
            push_cast
            exact hj_real ▸ Int.lt_floor_add_one u_real
          have h2 := (lt_div_iff₀ hMR_pos).mpr h1
          linarith
        have hv_hull := hInter_face T hT j hj_lt_M v (subset_convexHull ℝ _ hv.1) hv.2 hg_lo hg_hi
        by_cases hvj : v = γ j
        · exact ⟨j, le_of_lt hj_lt_M, hvj⟩
        · by_cases hvj1 : v = γ (j + 1)
          · exact ⟨j + 1, hj_lt_M, hvj1⟩
          · exfalso
            by_cases h1_in : γ j ∈ B <;> by_cases h2_in : γ (j + 1) ∈ B
            · have hj_ne : γ j ≠ γ (j + 1) := fun h => by have := hγ_inj h; omega
              exact hNoThree T hT (γ j) (γ (j + 1)) v h1_in.1 h1_in.2 h2_in.1 h2_in.2 hv.1 hv.2
                hj_ne (Ne.symm hvj1) hvj
            · have hSub1 : B ∩ {γ j, γ (j + 1)} ⊆ {γ j} := by
                rintro x ⟨hxB, rfl | rfl⟩
                · rfl
                · exact absurd hxB h2_in
              have := convexHull_mono hSub1 hv_hull
              rw [convexHull_singleton] at this
              exact hvj this
            · have hSub2 : B ∩ {γ j, γ (j + 1)} ⊆ {γ (j + 1)} := by
                rintro x ⟨hxB, rfl | rfl⟩
                · exact absurd hxB h1_in
                · rfl
              have := convexHull_mono hSub2 hv_hull
              rw [convexHull_singleton] at this
              exact hvj1 this
            · have hEmp : B ∩ {γ j, γ (j + 1)} = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hxB, rfl | rfl⟩
                · exact h1_in hxB
                · exact h2_in hxB
              rw [hEmp, convexHull_empty] at hv_hull
              exact hv_hull
    have hNoGap : ∀ r s : ℕ, r < s → s ≤ M → γ r ∈ B → γ s ∈ B → s = r + 1 := by
      intro r s hrs hsM hrB hsB
      by_contra hgap
      have hr1_lt_s : r + 1 < s := by omega
      have hr_lt_M : r < M := by omega
      let θ : ℝ := 1 / ((s : ℝ) - (r : ℝ))
      have hsr_pos : (0 : ℝ) < (s : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hrs
        linarith
      have hsr_gt1 : (1 : ℝ) < (s : ℝ) - (r : ℝ) := by
        have : (r : ℝ) + 1 < (s : ℝ) := by exact_mod_cast hr1_lt_s
        linarith
      have hθ0 : 0 ≤ θ := div_nonneg zero_le_one (le_of_lt hsr_pos)
      have hθ1 : θ ≤ 1 := le_of_lt ((div_lt_one hsr_pos).mpr hsr_gt1)
      have hγr1_eq : γ (r + 1) = (1 - θ) • γ r + θ • γ s := by
        apply hfg_inj _ _ (hγ (r + 1)).1
        · simp only [map_add, map_smul, smul_eq_mul, (hγ r).1, (hγ s).1]; ring
        · simp only [map_add, map_smul, smul_eq_mul, (hγ (r + 1)).2, (hγ r).2, (hγ s).2]
          dsimp [θ]
          have hsr_ne : (s : ℝ) - (r : ℝ) ≠ 0 := ne_of_gt hsr_pos
          push_cast; field_simp [hMR_ne, hsr_ne]; ring
      have hγr1_T : γ (r + 1) ∈ triHull2D T := by
        have hp := (hPairHull_bary (γ r) (γ s) (γ (r + 1))).mpr ⟨θ, ⟨hθ0, hθ1⟩, hγr1_eq⟩
        exact convexHull_mono (by rintro x (rfl | rfl); exact hrB.1; exact hsB.1) hp
      have hg1 : g (γ r) ≤ g (γ (r + 1)) := by
        rw [(hγ r).2, (hγ (r + 1)).2]; push_cast
        linarith [div_le_div_of_nonneg_right (show (r : ℝ) ≤ (r : ℝ) + 1 by linarith) (le_of_lt hMR_pos)]
      have hv_hull := hInter_face T hT r hr_lt_M (γ (r + 1)) hγr1_T (hγ (r + 1)).1 hg1 le_rfl
      have hr1_in_B : γ (r + 1) ∈ B := by
        by_contra hnot
        have hSub : B ∩ {γ r, γ (r + 1)} ⊆ {γ r} := by
          rintro x ⟨hxB, rfl | rfl⟩
          · rfl
          · exact absurd hxB hnot
        have hmem := convexHull_mono hSub hv_hull
        rw [convexHull_singleton] at hmem
        have := hγ_inj hmem; omega
      exact hNoThree T hT (γ r) (γ (r + 1)) (γ s) hrB.1 hrB.2 hr1_in_B.1 hr1_in_B.2 hsB.1 hsB.2
        (fun h => by have := hγ_inj h; omega)
        (fun h => by have := hγ_inj h; omega)
        (fun h => by have := hγ_inj h; omega)
    let S_idx : Finset ℕ := (Finset.range (M + 1)).filter (fun r => γ r ∈ B)
    by_cases hEmp : S_idx.Nonempty
    · let r₀ := S_idx.min' hEmp
      let r₁ := S_idx.max' hEmp
      have hr₀_mem : r₀ ∈ S_idx := Finset.min'_mem S_idx hEmp
      have hr₁_mem : r₁ ∈ S_idx := Finset.max'_mem S_idx hEmp
      obtain ⟨hr₀_lt, hr₀_B⟩ := Finset.mem_filter.mp hr₀_mem
      obtain ⟨hr₁_lt, hr₁_B⟩ := Finset.mem_filter.mp hr₁_mem
      have hr₀_le_r₁ : r₀ ≤ r₁ := Finset.min'_le S_idx r₁ hr₁_mem
      have hr₁_le_M : r₁ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁_lt)
      rcases eq_or_lt_of_le hr₀_le_r₁ with heq_mm | hlt_mm
      · right; left
        refine ⟨r₀, heq_mm ▸ hr₁_le_M, ?_⟩
        ext v; constructor
        · intro hv
          obtain ⟨s, hs_le, rfl⟩ := hInGrid v hv
          have hs_mem : s ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le), hv⟩
          have h1 : r₀ ≤ s := Finset.min'_le S_idx s hs_mem
          have h2 : s ≤ r₁ := Finset.le_max' S_idx s hs_mem
          have hs_eq : s = r₀ := by omega
          simp [hs_eq]
        · rintro rfl; exact hr₀_B
      · have hr₁_eq : r₁ = r₀ + 1 := hNoGap r₀ r₁ hlt_mm hr₁_le_M hr₀_B hr₁_B
        right; right
        refine ⟨r₀, by omega, ?_⟩
        ext v; constructor
        · intro hv
          obtain ⟨s, hs_le, rfl⟩ := hInGrid v hv
          have hs_mem : s ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le), hv⟩
          have h1 : r₀ ≤ s := Finset.min'_le S_idx s hs_mem
          have h2 : s ≤ r₁ := Finset.le_max' S_idx s hs_mem
          rcases (show s = r₀ ∨ s = r₀ + 1 by omega) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact hr₀_B
          · rwa [← hr₁_eq]
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      ext v; simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      obtain ⟨s, hs_le, rfl⟩ := hInGrid v hv
      have hs_mem : s ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le), hv⟩
      rw [hEmp] at hs_mem
      exact Finset.notMem_empty s hs_mem
  have hConsecInter : ∀ (M : ℕ) (f g : (ℝ × ℝ) →ₗ[ℝ] ℝ) (γ : ℕ → ℝ × ℝ),
      0 < M →
      (∀ r : ℕ, f (γ r) = 1 / 2 ∧ g (γ r) = -(1 / 2 : ℝ) + (r : ℝ) / (M : ℝ)) →
      (∀ p q : ℝ × ℝ, f p = 1 / 2 → f q = 1 / 2 → g p = g q → p = q) →
      ∀ (S₁ S₂ : Set (ℝ × ℝ)),
        (S₁ = ∅ ∨ (∃ r ≤ M, S₁ = {γ r}) ∨ (∃ r < M, S₁ = {γ r, γ (r + 1)})) →
        (S₂ = ∅ ∨ (∃ s ≤ M, S₂ = {γ s}) ∨ (∃ s < M, S₂ = {γ s, γ (s + 1)})) →
        ∀ p ∈ convexHull ℝ S₁ ∩ convexHull ℝ S₂, f p = 1 / 2 →
          p ∈ convexHull ℝ (S₁ ∩ S₂) := by
    intro M f g γ hM hγ hfg_inj S₁ S₂ hS₁ hS₂ p ⟨hp₁, hp₂⟩ hfp
    have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
    have hPairBounds : ∀ r : ℕ, ∀ x ∈ convexHull ℝ ({γ r, γ (r + 1)} : Set (ℝ × ℝ)),
        (r : ℝ) ≤ (g x + 1 / 2) * (M : ℝ) ∧ (g x + 1 / 2) * (M : ℝ) ≤ (r : ℝ) + 1 := by
      intro r x hx
      obtain ⟨α, ⟨hα0, hα1⟩, rfl⟩ := (hPairHull_bary (γ r) (γ (r + 1)) x).mp hx
      have hgx : g ((1 - α) • γ r + α • γ (r + 1)) = -(1 / 2 : ℝ) + ((r : ℝ) + α) / (M : ℝ) := by
        simp only [map_add, map_smul, smul_eq_mul, (hγ r).2, (hγ (r + 1)).2]
        push_cast; field_simp [hMR_ne]; ring
      rw [hgx]
      have hsimp : (-(1 / 2 : ℝ) + ((r : ℝ) + α) / (M : ℝ) + 1 / 2) * (M : ℝ) = (r : ℝ) + α := by
        field_simp [hMR_ne]; ring
      rw [hsimp]
      exact ⟨by linarith, by linarith⟩
    have hγ_coord : ∀ r : ℕ, (g (γ r) + 1 / 2) * (M : ℝ) = (r : ℝ) := by
      intro r; rw [(hγ r).2]; field_simp [hMR_ne]; ring
    rcases hS₁ with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · rw [convexHull_empty] at hp₁; exact False.elim hp₁
    · rw [convexHull_singleton] at hp₁; subst hp₁
      rcases hS₂ with rfl | ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
      · rw [convexHull_empty] at hp₂; exact False.elim hp₂
      · rw [convexHull_singleton] at hp₂
        exact subset_convexHull ℝ _ ⟨rfl, hp₂⟩
      · obtain ⟨hlo, hhi⟩ := hPairBounds s (γ r) hp₂
        rw [hγ_coord r] at hlo hhi
        have h1 : s ≤ r := by exact_mod_cast hlo
        have h2 : r ≤ s + 1 := by exact_mod_cast hhi
        rcases (show r = s ∨ r = s + 1 by omega) with rfl | rfl
        · exact subset_convexHull ℝ _ ⟨rfl, Or.inl rfl⟩
        · exact subset_convexHull ℝ _ ⟨rfl, Or.inr rfl⟩
    · rcases hS₂ with rfl | ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
      · rw [convexHull_empty] at hp₂; exact False.elim hp₂
      · rw [convexHull_singleton] at hp₂; subst hp₂
        obtain ⟨hlo, hhi⟩ := hPairBounds r (γ s) hp₁
        rw [hγ_coord s] at hlo hhi
        have h1 : r ≤ s := by exact_mod_cast hlo
        have h2 : s ≤ r + 1 := by exact_mod_cast hhi
        rcases (show s = r ∨ s = r + 1 by omega) with rfl | rfl
        · exact subset_convexHull ℝ _ ⟨Or.inl rfl, rfl⟩
        · exact subset_convexHull ℝ _ ⟨Or.inr rfl, rfl⟩
      · obtain ⟨hr_lo, hr_hi⟩ := hPairBounds r p hp₁
        obtain ⟨hs_lo, hs_hi⟩ := hPairBounds s p hp₂
        have h1 : r ≤ s + 1 := by exact_mod_cast (show (r : ℝ) ≤ (s : ℝ) + 1 by linarith)
        have h2 : s ≤ r + 1 := by exact_mod_cast (show (s : ℝ) ≤ (r : ℝ) + 1 by linarith)
        rcases (show r = s ∨ r = s + 1 ∨ s = r + 1 by omega) with rfl | rfl | rfl
        · rwa [Set.inter_self]
        · have hgp : g p = g (γ (s + 1)) := by
            have hc := hγ_coord (s + 1)
            push_cast at hr_lo hc
            have hmul_eq : (g p + 1 / 2) * (M : ℝ) = (g (γ (s + 1)) + 1 / 2) * (M : ℝ) := by linarith
            have := mul_right_cancel₀ hMR_ne hmul_eq
            linarith
          have hp_eq : p = γ (s + 1) := hfg_inj _ _ hfp (hγ (s + 1)).1 hgp
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨Or.inl rfl, Or.inr rfl⟩
        · have hgp : g p = g (γ (r + 1)) := by
            have hc := hγ_coord (r + 1)
            push_cast at hs_lo hc
            have hmul_eq : (g p + 1 / 2) * (M : ℝ) = (g (γ (r + 1)) + 1 / 2) * (M : ℝ) := by linarith
            have := mul_right_cancel₀ hMR_ne hmul_eq
            linarith
          have hp_eq : p = γ (r + 1) := hfg_inj _ _ hfp (hγ (r + 1)).1 hgp
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨Or.inr rfl, Or.inl rfl⟩
  let f_fst : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let f_neg_fst : (ℝ × ℝ) →ₗ[ℝ] ℝ := -LinearMap.fst ℝ ℝ ℝ
  let f_snd : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  let f_neg_snd : (ℝ × ℝ) →ₗ[ℝ] ℝ := -LinearMap.snd ℝ ℝ ℝ
  let γ_E (r : ℕ) : ℝ × ℝ := ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (M_b : ℝ))
  let γ_W (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (M_b : ℝ))
  let γ_N (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ) + (r : ℝ) / (M_a : ℝ), (1 / 2 : ℝ))
  let γ_S (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ) + (r : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ))
  have hQ4_idx : ∀ (a b : ℕ) (ha : a < Q4.length) (hb : b < Q4.length),
      a = b → Q4[a]'ha = Q4[b]'hb := by
    rintro a _ ha hb rfl; rfl
  have hEastSegs : ∀ j : ℕ, j < M_b → ∃ E ∈ mTris, γ_E j ∈ tri2Verts E ∧ γ_E (j + 1) ∈ tri2Verts E := by
    intro j hj
    have hi : M_a + j < Q4.length := by omega
    obtain ⟨E, hE, h1, h2⟩ := hM_bdry ⟨M_a + j, hi⟩
    have hq1 : Q4[M_a + j]'hi = γ_E j := hQ4_get.2.1 j hj
    have hq2 : Q4[(M_a + j + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_E (j + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj_eq
      · rw [hQ4_idx _ (M_a + (j + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        exact hQ4_get.2.1 (j + 1) hj1
      · rw [hQ4_idx _ (M_a + M_b + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hQ4_get.2.2.1 0 hMa_pos]
        have hMb_ne : (M_b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMb_pos)
        have hj_eq' : j + 1 = M_b := hj_eq
        refine Prod.ext ?_ ?_
        · dsimp [γ_E]; ring
        · dsimp [γ_E]; rw [hj_eq', div_self hMb_ne]; ring
    exact ⟨E, hE, hq1 ▸ h1, hq2 ▸ h2⟩
  have hWestSegs : ∀ j : ℕ, j < M_b → ∃ E ∈ mTris, γ_W j ∈ tri2Verts E ∧ γ_W (j + 1) ∈ tri2Verts E := by
    intro j hj
    let m := M_b - 1 - j
    have hm : m < M_b := by omega
    have hi : 2 * M_a + M_b + m < Q4.length := by omega
    obtain ⟨E, hE, h1, h2⟩ := hM_bdry ⟨2 * M_a + M_b + m, hi⟩
    have hMb_ne : (M_b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMb_pos)
    have hm_add : m + (j + 1) = M_b := by omega
    have hm_cast : (m : ℝ) = (M_b : ℝ) - ((j : ℝ) + 1) := by
      have : (m : ℝ) + ((j : ℝ) + 1) = (M_b : ℝ) := by exact_mod_cast hm_add
      linarith
    have hq1 : Q4[2 * M_a + M_b + m]'hi = γ_W (j + 1) := by
      rw [hQ4_get.2.2.2 m hm, hm_cast]
      refine Prod.ext rfl ?_
      dsimp [γ_W]; push_cast; field_simp [hMb_ne]; ring
    have hq2 : Q4[(2 * M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_W j := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · have hm_mod0 : (2 * M_a + M_b + m + 1) % Q4.length = 0 := by
          have hm_top : 2 * M_a + M_b + m + 1 = Q4.length := by omega
          rw [hm_top, Nat.mod_self]
        rw [hQ4_idx _ 0 _ (by omega) hm_mod0, hQ4_get.1 0 hMa_pos]
        refine Prod.ext ?_ ?_ <;> (dsimp [γ_W]; simp)
      · rw [hQ4_idx _ (2 * M_a + M_b + (m + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hQ4_get.2.2.2 (m + 1) (by omega)]
        refine Prod.ext rfl ?_
        dsimp [γ_W]; push_cast; rw [hm_cast]; field_simp [hMb_ne]; ring
    exact ⟨E, hE, hq2 ▸ h2, hq1 ▸ h1⟩
  have hSouthSegs : ∀ k : ℕ, k < M_a → ∃ E ∈ mTris, γ_S k ∈ tri2Verts E ∧ γ_S (k + 1) ∈ tri2Verts E := by
    intro k hk
    have hi : k < Q4.length := by omega
    obtain ⟨E, hE, h1, h2⟩ := hM_bdry ⟨k, hi⟩
    have hq1 : Q4[k]'hi = γ_S k := hQ4_get.1 k hk
    have hq2 : Q4[(k + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_S (k + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk_eq
      · rw [hQ4_idx _ (k + 1) _ (by omega) (Nat.mod_eq_of_lt (by omega))]
        exact hQ4_get.1 (k + 1) hk1
      · rw [hQ4_idx _ (M_a + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hQ4_get.2.1 0 hMb_pos]
        have hMa_ne : (M_a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMa_pos)
        have hk_eq' : k + 1 = M_a := hk_eq
        refine Prod.ext ?_ ?_
        · dsimp [γ_S]; rw [hk_eq', div_self hMa_ne]; ring
        · dsimp [γ_S]; ring
    exact ⟨E, hE, hq1 ▸ h1, hq2 ▸ h2⟩
  have hNorthSegs : ∀ k : ℕ, k < M_a → ∃ E ∈ mTris, γ_N k ∈ tri2Verts E ∧ γ_N (k + 1) ∈ tri2Verts E := by
    intro k hk
    let m := M_a - 1 - k
    have hm : m < M_a := by omega
    have hi : M_a + M_b + m < Q4.length := by omega
    obtain ⟨E, hE, h1, h2⟩ := hM_bdry ⟨M_a + M_b + m, hi⟩
    have hMa_ne : (M_a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMa_pos)
    have hm_add : m + (k + 1) = M_a := by omega
    have hm_cast : (m : ℝ) = (M_a : ℝ) - ((k : ℝ) + 1) := by
      have : (m : ℝ) + ((k : ℝ) + 1) = (M_a : ℝ) := by exact_mod_cast hm_add
      linarith
    have hq1 : Q4[M_a + M_b + m]'hi = γ_N (k + 1) := by
      rw [hQ4_get.2.2.1 m hm, hm_cast]
      refine Prod.ext ?_ rfl
      dsimp [γ_N]; push_cast; field_simp [hMa_ne]; ring
    have hq2 : Q4[(M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_N k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · rw [hQ4_idx _ (2 * M_a + M_b + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hQ4_get.2.2.2 0 hMb_pos]
        refine Prod.ext ?_ ?_ <;> (dsimp [γ_N]; simp)
      · rw [hQ4_idx _ (M_a + M_b + (m + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hQ4_get.2.2.1 (m + 1) (by omega)]
        refine Prod.ext ?_ rfl
        dsimp [γ_N]; push_cast; rw [hm_cast]; field_simp [hMa_ne]; ring
    exact ⟨E, hE, hq2 ▸ h2, hq1 ▸ h1⟩
  have hConsec_E := hSideConsec M_b f_fst f_snd γ_E hMb_pos
    (fun r => ⟨rfl, rfl⟩)
    (fun p hp => ⟨(abs_le.mp hp.1).2, (abs_le.mp hp.2).1, (abs_le.mp hp.2).2⟩)
    (fun a b c ha hb hc => by dsimp [f_fst] at ha hb hc; simp [det2D, ha, hb, hc])
    (fun p q hp hq hg => Prod.ext (hp.trans hq.symm) hg) hEastSegs
  have hConsec_W := hSideConsec M_b f_neg_fst f_snd γ_W hMb_pos
    (fun r => ⟨by dsimp [f_neg_fst, γ_W]; norm_num, rfl⟩)
    (fun p hp => ⟨by dsimp [f_neg_fst]; linarith [(abs_le.mp hp.1).1], (abs_le.mp hp.2).1, (abs_le.mp hp.2).2⟩)
    (fun a b c ha hb hc => by
      dsimp [f_neg_fst] at ha hb hc
      have ha' : a.1 = -(1 / 2) := by linarith
      have hb' : b.1 = -(1 / 2) := by linarith
      have hc' : c.1 = -(1 / 2) := by linarith
      simp [det2D, ha', hb', hc'])
    (fun p q hp hq hg => by
      dsimp [f_neg_fst] at hp hq
      exact Prod.ext (by linarith) hg) hWestSegs
  have hConsec_N := hSideConsec M_a f_snd f_fst γ_N hMa_pos
    (fun r => ⟨rfl, rfl⟩)
    (fun p hp => ⟨(abs_le.mp hp.2).2, (abs_le.mp hp.1).1, (abs_le.mp hp.1).2⟩)
    (fun a b c ha hb hc => by dsimp [f_snd] at ha hb hc; simp [det2D, ha, hb, hc])
    (fun p q hp hq hg => Prod.ext hg (hp.trans hq.symm)) hNorthSegs
  have hConsec_S := hSideConsec M_a f_neg_snd f_fst γ_S hMa_pos
    (fun r => ⟨by dsimp [f_neg_snd, γ_S]; norm_num, rfl⟩)
    (fun p hp => ⟨by dsimp [f_neg_snd]; linarith [(abs_le.mp hp.2).1], (abs_le.mp hp.1).1, (abs_le.mp hp.1).2⟩)
    (fun a b c ha hb hc => by
      dsimp [f_neg_snd] at ha hb hc
      have ha' : a.2 = -(1 / 2) := by linarith
      have hb' : b.2 = -(1 / 2) := by linarith
      have hc' : c.2 = -(1 / 2) := by linarith
      simp [det2D, ha', hb', hc'])
    (fun p q hp hq hg => by
      dsimp [f_neg_snd] at hp hq
      exact Prod.ext hg (by linarith)) hSouthSegs
  have hSeam10 : ∀ T_a ∈ mTris, ∀ T_b ∈ mTris,
      triHull2D T_a ∩ triHull2D (fc1tqShiftTri T_b (1, 0)) ⊆
        convexHull ℝ (tri2Verts T_a ∩ tri2Verts (fc1tqShiftTri T_b (1, 0))) := by
    intro T_a hTa T_b hTb p ⟨hpa, hpb'⟩
    rw [hShift_hull T_b (1, 0)] at hpb'
    rcases hpb' with ⟨q, hqb, rfl⟩
    have hpa_sq := hTriHull_sq T_a hTa hpa
    have hqb_sq := hTriHull_sq T_b hTb hqb
    have hqx : q.1 = -(1 / 2 : ℝ) := by
      have h1 := (abs_le.mp hpa_sq.1).2
      have h2 := (abs_le.mp hqb_sq.1).1
      dsimp [fc1tAddZ2] at h1
      linarith
    have hpx : (fc1tAddZ2 q (1, 0)).1 = 1 / 2 := by dsimp [fc1tAddZ2]; linarith
    let S₁ := {v ∈ tri2Verts T_a | f_fst v = 1 / 2}
    let B_W := {w ∈ tri2Verts T_b | f_neg_fst w = 1 / 2}
    let S₂ := (fun w => fc1tAddZ2 w (1, 0)) '' B_W
    have hp_S₁ : fc1tAddZ2 q (1, 0) ∈ convexHull ℝ S₁ :=
      hFaceRestrict T_a f_fst (1 / 2) (fun v hv => (abs_le.mp (hTriVerts_sq T_a hTa v hv).1).2) _ hpa hpx
    have hq_BW : q ∈ convexHull ℝ B_W :=
      hFaceRestrict T_b f_neg_fst (1 / 2)
        (fun w hw => by dsimp [f_neg_fst]; linarith [(abs_le.mp (hTriVerts_sq T_b hTb w hw).1).1])
        q hqb (by dsimp [f_neg_fst]; linarith)
    have hp_S₂ : fc1tAddZ2 q (1, 0) ∈ convexHull ℝ S₂ := by
      have hImg := AffineMap.image_convexHull (shiftAff (1, 0)) B_W
      simp only [hShiftAff_eq] at hImg
      rw [← hImg]; exact ⟨q, hq_BW, rfl⟩
    have hShiftW : ∀ r : ℕ, fc1tAddZ2 (γ_W r) (1, 0) = γ_E r := by
      intro r; ext <;> dsimp [fc1tAddZ2, γ_W, γ_E] <;> norm_num
    have hS₂_consec : S₂ = ∅ ∨ (∃ s ≤ M_b, S₂ = {γ_E s}) ∨ (∃ s < M_b, S₂ = {γ_E s, γ_E (s + 1)}) := by
      rcases hConsec_W T_b hTb with h0 | ⟨s, hs, h1⟩ | ⟨s, hs, h2⟩
      · left; dsimp [S₂, B_W]; rw [h0, Set.image_empty]
      · right; left; refine ⟨s, hs, ?_⟩
        dsimp [S₂, B_W]; rw [h1, Set.image_singleton, hShiftW]
      · right; right; refine ⟨s, hs, ?_⟩
        dsimp [S₂, B_W]; rw [h2, Set.image_pair, hShiftW, hShiftW]
    have hp_inter := hConsecInter M_b f_fst f_snd γ_E hMb_pos
      (fun r => ⟨rfl, rfl⟩) (fun a b ha hb hg => Prod.ext (ha.trans hb.symm) hg)
      S₁ S₂ (hConsec_E T_a hTa) hS₂_consec (fc1tAddZ2 q (1, 0)) ⟨hp_S₁, hp_S₂⟩ hpx
    refine convexHull_mono ?_ hp_inter
    rintro x ⟨hx1, w, hw, rfl⟩
    exact ⟨hx1.1, by rw [hShift_verts T_b (1, 0)]; exact ⟨w, hw.1, rfl⟩⟩
  have hSeam01 : ∀ T_a ∈ mTris, ∀ T_b ∈ mTris,
      triHull2D T_a ∩ triHull2D (fc1tqShiftTri T_b (0, 1)) ⊆
        convexHull ℝ (tri2Verts T_a ∩ tri2Verts (fc1tqShiftTri T_b (0, 1))) := by
    intro T_a hTa T_b hTb p ⟨hpa, hpb'⟩
    rw [hShift_hull T_b (0, 1)] at hpb'
    rcases hpb' with ⟨q, hqb, rfl⟩
    have hpa_sq := hTriHull_sq T_a hTa hpa
    have hqb_sq := hTriHull_sq T_b hTb hqb
    have hqy : q.2 = -(1 / 2 : ℝ) := by
      have h1 := (abs_le.mp hpa_sq.2).2
      have h2 := (abs_le.mp hqb_sq.2).1
      dsimp [fc1tAddZ2] at h1
      linarith
    have hpy : (fc1tAddZ2 q (0, 1)).2 = 1 / 2 := by dsimp [fc1tAddZ2]; linarith
    let S₁ := {v ∈ tri2Verts T_a | f_snd v = 1 / 2}
    let B_S := {w ∈ tri2Verts T_b | f_neg_snd w = 1 / 2}
    let S₂ := (fun w => fc1tAddZ2 w (0, 1)) '' B_S
    have hp_S₁ : fc1tAddZ2 q (0, 1) ∈ convexHull ℝ S₁ :=
      hFaceRestrict T_a f_snd (1 / 2) (fun v hv => (abs_le.mp (hTriVerts_sq T_a hTa v hv).2).2) _ hpa hpy
    have hq_BS : q ∈ convexHull ℝ B_S :=
      hFaceRestrict T_b f_neg_snd (1 / 2)
        (fun w hw => by dsimp [f_neg_snd]; linarith [(abs_le.mp (hTriVerts_sq T_b hTb w hw).2).1])
        q hqb (by dsimp [f_neg_snd]; linarith)
    have hp_S₂ : fc1tAddZ2 q (0, 1) ∈ convexHull ℝ S₂ := by
      have hImg := AffineMap.image_convexHull (shiftAff (0, 1)) B_S
      simp only [hShiftAff_eq] at hImg
      rw [← hImg]; exact ⟨q, hq_BS, rfl⟩
    have hShiftS : ∀ r : ℕ, fc1tAddZ2 (γ_S r) (0, 1) = γ_N r := by
      intro r; ext <;> dsimp [fc1tAddZ2, γ_S, γ_N] <;> norm_num
    have hS₂_consec : S₂ = ∅ ∨ (∃ s ≤ M_a, S₂ = {γ_N s}) ∨ (∃ s < M_a, S₂ = {γ_N s, γ_N (s + 1)}) := by
      rcases hConsec_S T_b hTb with h0 | ⟨s, hs, h1⟩ | ⟨s, hs, h2⟩
      · left; dsimp [S₂, B_S]; rw [h0, Set.image_empty]
      · right; left; refine ⟨s, hs, ?_⟩
        dsimp [S₂, B_S]; rw [h1, Set.image_singleton, hShiftS]
      · right; right; refine ⟨s, hs, ?_⟩
        dsimp [S₂, B_S]; rw [h2, Set.image_pair, hShiftS, hShiftS]
    have hp_inter := hConsecInter M_a f_snd f_fst γ_N hMa_pos
      (fun r => ⟨rfl, rfl⟩) (fun a b ha hb hg => Prod.ext hg (ha.trans hb.symm))
      S₁ S₂ (hConsec_N T_a hTa) hS₂_consec (fc1tAddZ2 q (0, 1)) ⟨hp_S₁, hp_S₂⟩ hpy
    refine convexHull_mono ?_ hp_inter
    rintro x ⟨hx1, w, hw, rfl⟩
    exact ⟨hx1.1, by rw [hShift_verts T_b (0, 1)]; exact ⟨w, hw.1, rfl⟩⟩
  have hCornerExtreme : ∀ T ∈ mTris, ∀ s₁ s₂ : ℝ,
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (s₁ / 2, s₂ / 2) ∈ triHull2D T → (s₁ / 2, s₂ / 2) ∈ tri2Verts T := by
    intro T hT s₁ s₂ hs₁ hs₂ hc
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ := (hTriHull_bary T (s₁ / 2, s₂ / 2)).mp hc
    have hBound : ∀ v ∈ tri2Verts T,
        s₁ * v.1 + s₂ * v.2 ≤ 1 ∧ (s₁ * v.1 + s₂ * v.2 = 1 → v = (s₁ / 2, s₂ / 2)) := by
      intro v hv
      obtain ⟨hvx, hvy⟩ := hTriVerts_sq T hT v hv
      rcases abs_le.mp hvx with ⟨vx_lo, vx_hi⟩
      rcases abs_le.mp hvy with ⟨vy_lo, vy_hi⟩
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact ⟨by linarith, fun h => Prod.ext (by linarith) (by linarith)⟩
      · exact ⟨by linarith, fun h => Prod.ext (by linarith) (by linarith)⟩
      · exact ⟨by linarith, fun h => Prod.ext (by linarith) (by linarith)⟩
      · exact ⟨by linarith, fun h => Prod.ext (by linarith) (by linarith)⟩
    obtain ⟨hb1, he1⟩ := hBound T.1 (Or.inl rfl)
    obtain ⟨hb2, he2⟩ := hBound T.2.1 (Or.inr (Or.inl rfl))
    obtain ⟨hb3, he3⟩ := hBound T.2.2 (Or.inr (Or.inr rfl))
    have hs1_sq : s₁ * (s₁ / 2) = 1 / 2 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs2_sq : s₂ * (s₂ / 2) = 1 / 2 := by rcases hs₂ with rfl | rfl <;> norm_num
    have hlin : α * (s₁ * T.1.1 + s₂ * T.1.2) + β * (s₁ * T.2.1.1 + s₂ * T.2.1.2) +
        γ * (s₁ * T.2.2.1 + s₂ * T.2.2.2) = 1 := by
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      dsimp at hx hy
      calc α * (s₁ * T.1.1 + s₂ * T.1.2) + β * (s₁ * T.2.1.1 + s₂ * T.2.1.2) +
            γ * (s₁ * T.2.2.1 + s₂ * T.2.2.2)
          = s₁ * (α * T.1.1 + β * T.2.1.1 + γ * T.2.2.1) +
            s₂ * (α * T.1.2 + β * T.2.1.2 + γ * T.2.2.2) := by ring
        _ = s₁ * (s₁ / 2) + s₂ * (s₂ / 2) := by rw [← hx, ← hy]
        _ = 1 := by linarith
    rcases lt_or_eq_of_le hα with hα_pos | rfl
    · exact he1 (by nlinarith) ▸ Or.inl rfl
    · rcases lt_or_eq_of_le hβ with hβ_pos | rfl
      · exact he2 (by nlinarith) ▸ Or.inr (Or.inl rfl)
      · have hγ_pos : 0 < γ := by linarith
        exact he3 (by nlinarith) ▸ Or.inr (Or.inr rfl)
  have hBaseShift : ∀ (T_a : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), T_a ∈ mTris →
      ∀ (T_b : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), T_b ∈ mTris →
      ∀ (d : ℤ × ℤ),
        triHull2D T_a ∩ triHull2D (fc1tqShiftTri T_b d) =
          convexHull ℝ (tri2Verts T_a ∩ tri2Verts (fc1tqShiftTri T_b d)) := by
    intro T_a hTa T_b hTb d
    have hSub : triHull2D T_a ∩ triHull2D (fc1tqShiftTri T_b d) ⊆
        convexHull ℝ (tri2Verts T_a ∩ tri2Verts (fc1tqShiftTri T_b d)) := by
      by_cases hd_far : d.1 ≤ -2 ∨ 2 ≤ d.1 ∨ d.2 ≤ -2 ∨ 2 ≤ d.2
      · rintro p ⟨hpa, hpb'⟩
        exfalso
        rw [hShift_hull T_b d] at hpb'
        rcases hpb' with ⟨q, hqb, rfl⟩
        rcases abs_le.mp (hTriHull_sq T_a hTa hpa).1 with ⟨px1, px2⟩
        rcases abs_le.mp (hTriHull_sq T_a hTa hpa).2 with ⟨py1, py2⟩
        rcases abs_le.mp (hTriHull_sq T_b hTb hqb).1 with ⟨qx1, qx2⟩
        rcases abs_le.mp (hTriHull_sq T_b hTb hqb).2 with ⟨qy1, qy2⟩
        dsimp [fc1tAddZ2] at px1 px2 py1 py2
        have hx_lo : (-1 : ℤ) ≤ d.1 := by exact_mod_cast (show (-1 : ℝ) ≤ (d.1 : ℝ) by linarith)
        have hx_hi : d.1 ≤ (1 : ℤ) := by exact_mod_cast (show (d.1 : ℝ) ≤ (1 : ℝ) by linarith)
        have hy_lo : (-1 : ℤ) ≤ d.2 := by exact_mod_cast (show (-1 : ℝ) ≤ (d.2 : ℝ) by linarith)
        have hy_hi : d.2 ≤ (1 : ℤ) := by exact_mod_cast (show (d.2 : ℝ) ≤ (1 : ℝ) by linarith)
        omega
      · have hd1_cases : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by omega
        have hd2_cases : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by omega
        rcases d with ⟨dx, dy⟩
        dsimp at hd1_cases hd2_cases
        rcases hd1_cases with rfl | rfl | rfl <;> rcases hd2_cases with rfl | rfl | rfl
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (-1, -1)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          dsimp only at hpa ⊢
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).1 with ⟨px1, _⟩
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).2 with ⟨py1, _⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).1 with ⟨_, qx2⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).2 with ⟨_, qy2⟩
          dsimp [fc1tAddZ2] at px1 py1
          have hq_eq : q = ((1 : ℝ) / 2, (1 : ℝ) / 2) := Prod.ext (by push_cast at px1; linarith) (by push_cast at py1; linarith)
          have hp_eq : fc1tAddZ2 q (-1, -1) = ((-1 : ℝ) / 2, (-1 : ℝ) / 2) := by
            rw [hq_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          rw [hp_eq] at hpa ⊢
          rw [hq_eq] at hqb
          have hv1 := hCornerExtreme T_a hTa (-1) (-1) (Or.inr rfl) (Or.inr rfl) hpa
          have hv2 := hCornerExtreme T_b hTb 1 1 (Or.inl rfl) (Or.inl rfl) hqb
          exact subset_convexHull ℝ _ ⟨hv1, by rw [hShift_verts]; exact ⟨(1 / 2, 1 / 2), hv2, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩⟩
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (-1, 0)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          have hq_inter : q ∈ triHull2D T_b ∩ triHull2D (fc1tqShiftTri T_a (1, 0)) := by
            refine ⟨hqb, ?_⟩
            rw [hShift_hull T_a (1, 0)]
            exact ⟨fc1tAddZ2 q (-1, 0), hpa, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩
          have hq_conv := hSeam10 T_b hTb T_a hTa hq_inter
          have hImg := AffineMap.image_convexHull (shiftAff (-1, 0))
            (tri2Verts T_b ∩ tri2Verts (fc1tqShiftTri T_a (1, 0)))
          simp only [hShiftAff_eq] at hImg
          have hp_mem : fc1tAddZ2 q (-1, 0) ∈ (fun x => fc1tAddZ2 x (-1, 0)) ''
              convexHull ℝ (tri2Verts T_b ∩ tri2Verts (fc1tqShiftTri T_a (1, 0))) := ⟨q, hq_conv, rfl⟩
          rw [hImg] at hp_mem
          refine convexHull_mono ?_ hp_mem
          rintro _ ⟨w, ⟨hwb, hwa'⟩, rfl⟩
          rw [hShift_verts T_a (1, 0)] at hwa'
          rcases hwa' with ⟨v, hva, hv_eq⟩
          have hvw : fc1tAddZ2 w (-1, 0) = v := by
            rw [← hv_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          exact ⟨by dsimp only; rwa [hvw], by rw [hShift_verts]; exact ⟨w, hwb, rfl⟩⟩
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (-1, 1)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          dsimp only at hpa ⊢
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).1 with ⟨px1, _⟩
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).2 with ⟨_, py2⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).1 with ⟨_, qx2⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).2 with ⟨qy1, _⟩
          dsimp [fc1tAddZ2] at px1 py2
          have hq_eq : q = ((1 : ℝ) / 2, (-1 : ℝ) / 2) := Prod.ext (by push_cast at px1; linarith) (by push_cast at py2; linarith)
          have hp_eq : fc1tAddZ2 q (-1, 1) = ((-1 : ℝ) / 2, (1 : ℝ) / 2) := by
            rw [hq_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          rw [hp_eq] at hpa ⊢
          rw [hq_eq] at hqb
          have hv1 := hCornerExtreme T_a hTa (-1) 1 (Or.inr rfl) (Or.inl rfl) hpa
          have hv2 := hCornerExtreme T_b hTb 1 (-1) (Or.inl rfl) (Or.inr rfl) hqb
          exact subset_convexHull ℝ _ ⟨hv1, by rw [hShift_verts]; exact ⟨(1 / 2, (-1 : ℝ) / 2), hv2, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩⟩
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (0, -1)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          have hq_inter : q ∈ triHull2D T_b ∩ triHull2D (fc1tqShiftTri T_a (0, 1)) := by
            refine ⟨hqb, ?_⟩
            rw [hShift_hull T_a (0, 1)]
            exact ⟨fc1tAddZ2 q (0, -1), hpa, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩
          have hq_conv := hSeam01 T_b hTb T_a hTa hq_inter
          have hImg := AffineMap.image_convexHull (shiftAff (0, -1))
            (tri2Verts T_b ∩ tri2Verts (fc1tqShiftTri T_a (0, 1)))
          simp only [hShiftAff_eq] at hImg
          have hp_mem : fc1tAddZ2 q (0, -1) ∈ (fun x => fc1tAddZ2 x (0, -1)) ''
              convexHull ℝ (tri2Verts T_b ∩ tri2Verts (fc1tqShiftTri T_a (0, 1))) := ⟨q, hq_conv, rfl⟩
          rw [hImg] at hp_mem
          refine convexHull_mono ?_ hp_mem
          rintro _ ⟨w, ⟨hwb, hwa'⟩, rfl⟩
          rw [hShift_verts T_a (0, 1)] at hwa'
          rcases hwa' with ⟨v, hva, hv_eq⟩
          have hvw : fc1tAddZ2 w (0, -1) = v := by
            rw [← hv_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          exact ⟨by dsimp only; rwa [hvw], by rw [hShift_verts]; exact ⟨w, hwb, rfl⟩⟩
        · rw [hShift_zero, hM_conf T_a hTa T_b hTb]
        · exact hSeam01 T_a hTa T_b hTb
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (1, -1)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          dsimp only at hpa ⊢
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).1 with ⟨_, px2⟩
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).2 with ⟨py1, _⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).1 with ⟨qx1, _⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).2 with ⟨_, qy2⟩
          dsimp [fc1tAddZ2] at px2 py1
          have hq_eq : q = ((-1 : ℝ) / 2, (1 : ℝ) / 2) := Prod.ext (by push_cast at px2; linarith) (by push_cast at py1; linarith)
          have hp_eq : fc1tAddZ2 q (1, -1) = ((1 : ℝ) / 2, (-1 : ℝ) / 2) := by
            rw [hq_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          rw [hp_eq] at hpa ⊢
          rw [hq_eq] at hqb
          have hv1 := hCornerExtreme T_a hTa 1 (-1) (Or.inl rfl) (Or.inr rfl) hpa
          have hv2 := hCornerExtreme T_b hTb (-1) 1 (Or.inr rfl) (Or.inl rfl) hqb
          exact subset_convexHull ℝ _ ⟨hv1, by rw [hShift_verts]; exact ⟨((-1 : ℝ) / 2, 1 / 2), hv2, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩⟩
        · exact hSeam10 T_a hTa T_b hTb
        · rintro p ⟨hpa, hpb'⟩
          rw [hShift_hull T_b (1, 1)] at hpb'
          rcases hpb' with ⟨q, hqb, rfl⟩
          dsimp only at hpa ⊢
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).1 with ⟨_, px2⟩
          rcases abs_le.mp (hTriHull_sq T_a hTa hpa).2 with ⟨_, py2⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).1 with ⟨qx1, _⟩
          rcases abs_le.mp (hTriHull_sq T_b hTb hqb).2 with ⟨qy1, _⟩
          dsimp [fc1tAddZ2] at px2 py2
          have hq_eq : q = ((-1 : ℝ) / 2, (-1 : ℝ) / 2) := Prod.ext (by push_cast at px2; linarith) (by push_cast at py2; linarith)
          have hp_eq : fc1tAddZ2 q (1, 1) = ((1 : ℝ) / 2, (1 : ℝ) / 2) := by
            rw [hq_eq]; ext <;> dsimp [fc1tAddZ2] <;> norm_num
          rw [hp_eq] at hpa ⊢
          rw [hq_eq] at hqb
          have hv1 := hCornerExtreme T_a hTa 1 1 (Or.inl rfl) (Or.inl rfl) hpa
          have hv2 := hCornerExtreme T_b hTb (-1) (-1) (Or.inr rfl) (Or.inr rfl) hqb
          exact subset_convexHull ℝ _ ⟨hv1, by rw [hShift_verts]; exact ⟨((-1 : ℝ) / 2, (-1 : ℝ) / 2), hv2, by ext <;> dsimp [fc1tAddZ2] <;> norm_num⟩⟩
    exact Set.Subset.antisymm hSub
      (Set.subset_inter (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  intro τ₁ hτ₁ m₁ τ₂ hτ₂ m₂
  dsimp only
  rcases List.mem_map.mp hτ₁ with ⟨⟨T_a, hTa⟩, _, rfl⟩
  rcases List.mem_map.mp hτ₂ with ⟨⟨T_b, hTb⟩, _, rfl⟩
  obtain ⟨r₁, hr₁, hTa_eq⟩ := List.getElem_of_mem hTa
  obtain ⟨r₂, hr₂, hTb_eq⟩ := List.getElem_of_mem hTb
  rw [hLift_eq T_a hTa m₁, hLift_eq T_b hTb m₂]
  set n₁ : ℤ × ℤ := (m₁.1 - (fc1tqWrapPt T_a.1).2.1, m₁.2 - (fc1tqWrapPt T_a.1).2.2)
  set n₂ : ℤ × ℤ := (m₂.1 - (fc1tqWrapPt T_b.1).2.1, m₂.2 - (fc1tqWrapPt T_b.1).2.2)
  let d : ℤ × ℤ := (n₂.1 - n₁.1, n₂.2 - n₁.2)
  have hTb_n₂ : fc1tqShiftTri T_b n₂ = fc1tqShiftTri (fc1tqShiftTri T_b d) n₁ := by
    rw [hShift_add]
    congr 1; exact Prod.ext (by dsimp [d]; omega) (by dsimp [d]; omega)
  refine ⟨?_, ?_⟩
  · intro hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rw [hShift_int T_a n₁] at hp₁
    rw [hTb_n₂, hShift_int (fc1tqShiftTri T_b d) n₁] at hp₂
    rcases hp₁ with ⟨x₁, hx₁, rfl⟩
    rcases hp₂ with ⟨x₂, hx₂, hx_eq⟩
    have hx12 : x₁ = x₂ := hShift_inj n₁ hx_eq.symm
    rw [← hx12] at hx₂
    by_cases hd0 : d = (0, 0)
    · rw [hd0, hShift_zero] at hx₂
      have hr_ne : (⟨r₁, hr₁⟩ : Fin mTris.length) ≠ ⟨r₂, hr₂⟩ := by
        intro hEqR
        apply hne
        have hT_eq : T_a = T_b := by
          rw [← hTa_eq, ← hTb_eq]
          exact congrArg (fun k : Fin mTris.length => mTris[k.val]'k.isLt) hEqR
        subst hT_eq
        have hn_eq : n₁ = n₂ := by
          have hd0_1 := congrArg Prod.fst hd0
          have hd0_2 := congrArg Prod.snd hd0
          dsimp [d] at hd0_1 hd0_2
          exact Prod.ext (by omega) (by omega)
        have hm_eq : m₁ = m₂ := by
          have hn1 := congrArg Prod.fst hn_eq
          have hn2 := congrArg Prod.snd hn_eq
          dsimp [n₁, n₂] at hn1 hn2
          exact Prod.ext (by omega) (by omega)
        exact Prod.ext rfl hm_eq
      have hDisj := (hM_disj ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hr_ne).2
      rw [hTa_eq, hTb_eq] at hDisj
      exact Set.disjoint_left.mp hDisj hx₁ hx₂
    · rw [hShift_int T_b d] at hx₂
      rcases hx₂ with ⟨y, hy, hy_eq⟩
      obtain ⟨hx1_a, hx1_b⟩ := hInt_sq T_a hTa x₁ hx₁
      obtain ⟨hy_a, hy_b⟩ := hInt_sq T_b hTb y hy
      rw [← hy_eq] at hx1_a hx1_b
      rcases abs_lt.mp hx1_a with ⟨a1, a2⟩
      rcases abs_lt.mp hx1_b with ⟨b1, b2⟩
      rcases abs_lt.mp hy_a with ⟨c1, c2⟩
      rcases abs_lt.mp hy_b with ⟨e1, e2⟩
      dsimp [fc1tAddZ2] at a1 a2 b1 b2
      have hdx_lo : (-1 : ℤ) < d.1 := by exact_mod_cast (show (-1 : ℝ) < (d.1 : ℝ) by linarith)
      have hdx_hi : d.1 < (1 : ℤ) := by exact_mod_cast (show (d.1 : ℝ) < (1 : ℝ) by linarith)
      have hdy_lo : (-1 : ℤ) < d.2 := by exact_mod_cast (show (-1 : ℝ) < (d.2 : ℝ) by linarith)
      have hdy_hi : d.2 < (1 : ℤ) := by exact_mod_cast (show (d.2 : ℝ) < (1 : ℝ) by linarith)
      exact hd0 (Prod.ext (by omega) (by omega))
  · rw [hTb_n₂, hShift_hull T_a n₁, hShift_hull (fc1tqShiftTri T_b d) n₁,
        ← Set.image_inter (hShift_inj n₁), hBaseShift T_a hTa T_b hTb d]
    have hImg := AffineMap.image_convexHull (shiftAff n₁)
      (tri2Verts T_a ∩ tri2Verts (fc1tqShiftTri T_b d))
    simp only [hShiftAff_eq] at hImg
    rw [hImg, hShift_verts T_a n₁, hShift_verts (fc1tqShiftTri T_b d) n₁,
        Set.image_inter (hShift_inj n₁)]
 have hOri₂ : IsClosedOriSurf2 (fc1tqNumVerts mTris) (fc1tqTris2 mTris) := by
  rcases hMesh with ⟨hM_ne, hM_geom, _hM_disj, hM_conf, hM_cov, _hM_bdry, hM_perm,
    _hΨ_cont, _hΨ_surj, _hΨ_inj, _hΨ_perSN, _hΨ_perWE, _hΨ_verts, _hΨ_aff⟩
  rcases hBase with ⟨_hWrapPt, hN₂_pos, hTris₂_ne, hTau_dist, hNodup_dTri, hPFund_inj,
    hPFund_mem, hLattice_inj, hPFund_orig, hPFund_tri, _hIdx_inj, hLift_eq, hGeom0, hCov⟩
  set N₂ := fc1tqNumVerts mTris
  set tris₂ := fc1tqTris2 mTris
  set pFund := fc1tqPFund mTris
  set sh₁ := fc1tqSh1 mTris
  set sh₂ := fc1tqSh2 mTris
  have hTris₂_nodup : tris₂.Nodup := hNodup_dTri.of_map dTriFinset
  have hMapInjOfNodup : ∀ {α β : Type} {l : List α} {f : α → β},
      (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
    intro α β l f hnd
    induction l with
    | nil => intro a ha; cases ha
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro a ha b hb hfab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hnd.1 (hfab ▸ List.mem_map_of_mem hb')
      · exfalso; exact hnd.1 (hfab.symm ▸ List.mem_map_of_mem ha')
      · exact ih hnd.2 a ha' b hb' hfab
  have hClosedHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
    intro T
    exact (Set.Finite.isCompact_convexHull ℝ
      (Set.Finite.insert T.1 (Set.Finite.insert T.2.1 (Set.finite_singleton T.2.2)))).isClosed
  have hClosedListUnion : ∀ {α : Type} (l : List α) (f : α → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ x ∈ l, triHull2D (f x)) := by
    intro α l f
    induction l with
    | nil => simp
    | cons hd tl ih =>
      have heq : (⋃ x ∈ hd :: tl, triHull2D (f x)) =
          triHull2D (f hd) ∪ (⋃ x ∈ tl, triHull2D (f x)) := by
        ext p; simp [List.mem_cons]
      rw [heq]
      exact (hClosedHull (f hd)).union ih
  have hPreClosedSplit : ∀ {S A B : Set (ℝ × ℝ)},
      IsPreconnected S → IsClosed A → IsClosed B → S ⊆ A ∪ B →
      Disjoint (S ∩ A) (S ∩ B) → S ⊆ A ∨ S ⊆ B := by
    intro S A B hPre hCA hCB hSub hDisj
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨p₁, hp₁S, hp₁nA⟩ := Set.not_subset.mp hnot.1
    obtain ⟨p₂, hp₂S, hp₂nB⟩ := Set.not_subset.mp hnot.2
    have hSubCompl : S ⊆ Aᶜ ∪ Bᶜ := by
      intro p hpS
      by_cases hpA : p ∈ A
      · right; exact fun hpB => Set.disjoint_left.mp hDisj ⟨hpS, hpA⟩ ⟨hpS, hpB⟩
      · left; exact hpA
    obtain ⟨w, hwS, hwnA, hwnB⟩ := hPre Aᶜ Bᶜ hCA.isOpen_compl hCB.isOpen_compl hSubCompl
      ⟨p₁, hp₁S, hp₁nA⟩ ⟨p₂, hp₂S, hp₂nB⟩
    rcases hSub hwS with hwA | hwB
    · exact hwnA hwA
    · exact hwnB hwB
  have hCombo3_mem : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) {α β γ : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triHull2D T := by
    intro T α β γ hα hβ hγ hsum
    have h0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inl rfl)
    have h1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have h2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with hab0 | hab_pos
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      subst hα0; subst hβ0; subst hγ1
      simpa using h2
    · have hq : (α / (α + β)) • T.1 + (β / (α + β)) • T.2.1 ∈ triHull2D T :=
        (convex_convexHull ℝ _) h0 h1
          (div_nonneg hα (le_of_lt hab_pos))
          (div_nonneg hβ (le_of_lt hab_pos))
          (by rw [← add_div, div_self (ne_of_gt hab_pos)])
      have hcomb : (α + β) • ((α / (α + β)) • T.1 + (β / (α + β)) • T.2.1) + γ • T.2.2
          ∈ triHull2D T :=
        (convex_convexHull ℝ _) hq h2 (le_of_lt hab_pos) hγ (by linarith)
      have heq : (α + β) • ((α / (α + β)) • T.1 + (β / (α + β)) • T.2.1) + γ • T.2.2 =
          α • T.1 + β • T.2.1 + γ • T.2.2 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hab_pos),
            mul_div_cancel₀ _ (ne_of_gt hab_pos)]
      rwa [heq] at hcomb
  have hPairHull_bary : ∀ (u v p : ℝ × ℝ),
      p ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, p = (1 - α) • u + α • v := by
    intro u v p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) := {x | ∃ α ∈ Set.Icc (0 : ℝ) 1, x = (1 - α) • u + α • v}
      have hSub : ({u, v} : Set (ℝ × ℝ)) ⊆ B := by
        rintro x (rfl | rfl)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨α₁, ⟨hα₁a, hα₁b⟩, rfl⟩ y ⟨α₂, ⟨hα₂a, hα₂b⟩, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, ⟨by positivity, by nlinarith⟩, ?_⟩
        have h1 : 1 - (a * α₁ + b * α₂) = a * (1 - α₁) + b * (1 - α₂) := by linarith
        ext <;> dsimp <;> rw [h1] <;> ring
      exact convexHull_min hSub hConvB hp
    · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
      exact (convex_convexHull ℝ ({u, v} : Set (ℝ × ℝ)))
        (subset_convexHull ℝ _ (Or.inl rfl)) (subset_convexHull ℝ _ (Or.inr rfl))
        (by linarith) h0 (by ring)
  let vIdxOfWrap (w : ℝ × ℝ) : Fin N₂ :=
    if hw : w ∈ fc1tqFundVerts mTris then
      (fc1tqFundVerts mTris).equivFin ⟨w, hw⟩
    else
      ⟨0, hN₂_pos⟩
  let vIdx (p : ℝ × ℝ) : Fin N₂ := vIdxOfWrap (fc1tqWrapPt p).1
  have hWrapCoord_neg : fc1tqWrapCoord (-(1 / 2 : ℝ)) = (1 / 2, -1) := by
    dsimp [fc1tqWrapCoord]
    split_ifs with h
    · rfl
    · exfalso; exact h rfl
  have hWrapCoord_pos : fc1tqWrapCoord (1 / 2 : ℝ) = (1 / 2, 0) := by
    dsimp [fc1tqWrapCoord]
    split_ifs with h
    · linarith
    · rfl
  have hvIdx_SN : ∀ x : ℝ, vIdx (x, -(1 / 2 : ℝ)) = vIdx (x, (1 / 2 : ℝ)) := by
    intro x; apply congrArg vIdxOfWrap
    dsimp [fc1tqWrapPt]; rw [hWrapCoord_neg, hWrapCoord_pos]
  have hvIdx_WE : ∀ y : ℝ, vIdx (-(1 / 2 : ℝ), y) = vIdx ((1 / 2 : ℝ), y) := by
    intro y; apply congrArg vIdxOfWrap
    dsimp [fc1tqWrapPt]; rw [hWrapCoord_neg, hWrapCoord_pos]
  have hPFund_vIdx : ∀ w : ℝ × ℝ, w ∈ fc1tqFundVerts mTris → pFund (vIdxOfWrap w) = w := by
    intro w hw
    have hif : vIdxOfWrap w = (fc1tqFundVerts mTris).equivFin ⟨w, hw⟩ :=
      dite_eq_left_of_eq_true (eq_true hw)
    rw [hif]
    simp [pFund, fc1tqPFund]
  have hTri_vIdx : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      fc1tqTriOfMem mTris T hT = (vIdx T.1, vIdx T.2.1, vIdx T.2.2) := by
    intro T hT
    have h0 : (fc1tqWrapPt T.1).1 ∈ fc1tqFundVerts mTris :=
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)
    have h1 : (fc1tqWrapPt T.2.1).1 ∈ fc1tqFundVerts mTris :=
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)
    have h2 : (fc1tqWrapPt T.2.2).1 ∈ fc1tqFundVerts mTris :=
      (@List.mem_toFinset (ℝ × ℝ) (Classical.decEq (ℝ × ℝ)) _ _).mpr
        (List.mem_flatMap.mpr ⟨T, hT, by simp⟩)
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    exact Prod.ext
      (hPFund_inj (hp1.trans (hPFund_vIdx _ h0).symm))
      (Prod.ext
        (hPFund_inj (hp2.trans (hPFund_vIdx _ h1).symm))
        (hPFund_inj (hp3.trans (hPFund_vIdx _ h2).symm)))
  have hTris2_map : tris₂ = mTris.map (fun T => (vIdx T.1, vIdx T.2.1, vIdx T.2.2)) := by
    apply List.ext_getElem
    · simp [tris₂, fc1tqTris2]
    · intro i hi1 hi2
      have hi' : i < mTris.length := by simpa [tris₂, fc1tqTris2] using hi1
      simp only [tris₂, fc1tqTris2, List.getElem_map, List.getElem_attach]
      exact hTri_vIdx (mTris[i]'hi') (List.getElem_mem hi')
  have hEdges_map : combDirEdges tris₂ = (triDirEdges mTris).map (Prod.map vIdx vIdx) := by
    rw [hTris2_map]
    have haux : ∀ l : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        combDirEdges (l.map (fun T => (vIdx T.1, vIdx T.2.1, vIdx T.2.2))) =
          (triDirEdges l).map (Prod.map vIdx vIdx) := by
      intro l; induction l with
      | nil => rfl
      | cons T tl ih =>
        dsimp [combDirEdges, triDirEdges] at ih ⊢
        simp [Prod.map, ih]
    exact haux mTris
  have hRevEdges : ∀ e ∈ combDirEdges tris₂, (e.2, e.1) ∈ combDirEdges tris₂ := by
    set M_a := 4 * L_a
    set M_b := 4 * L_b
    set Q4 := fc1tpSymmSqPoly M_a M_b
    have hMa_pos : 0 < M_a := by omega
    have hMb_pos : 0 < M_b := by omega
    have hBindCast : ∀ l : List ℕ,
        (do let a ← l; pure (a : ℝ)) = l.map (fun a : ℕ => (a : ℝ)) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => exact congrArg ((a : ℝ) :: ·) ih
    let qS : List (ℝ × ℝ) := (List.range M_a).map (fun k : ℕ => (-(1 / 2 : ℝ) + (k : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ)))
    let qE : List (ℝ × ℝ) := (List.range M_b).map (fun j : ℕ => ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (M_b : ℝ)))
    let qN : List (ℝ × ℝ) := (List.range M_a).map (fun k : ℕ => ((1 / 2 : ℝ) - (k : ℝ) / (M_a : ℝ), (1 / 2 : ℝ)))
    let qW : List (ℝ × ℝ) := (List.range M_b).map (fun j : ℕ => (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (j : ℝ) / (M_b : ℝ)))
    have hQ4_eq : Q4 = qS ++ qE ++ qN ++ qW := by
      dsimp only [Q4, fc1tpSymmSqPoly, qS, qE, qN, qW]
      simp only [hBindCast, List.map_map]
      rfl
    have hGetEq : ∀ {l₁ l₂ : List (ℝ × ℝ)} (heq : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
        l₁[i]'hi = l₂[i]'(heq ▸ hi) := by
      rintro l₁ _ rfl i hi; rfl
    have hQ4_len : Q4.length = 2 * M_a + 2 * M_b := by
      rw [hQ4_eq]
      simp only [qS, qE, qN, qW, List.length_append, List.length_map, List.length_range]
      omega
    have hQ4_get :
        (∀ k : ℕ, (hk : k < M_a) →
          Q4[k]'(by omega) = (-(1 / 2 : ℝ) + (k : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ))) ∧
        (∀ j : ℕ, (hj : j < M_b) →
          Q4[M_a + j]'(by omega) = ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (M_b : ℝ))) ∧
        (∀ m : ℕ, (hm : m < M_a) →
          Q4[M_a + M_b + m]'(by omega) = ((1 / 2 : ℝ) - (m : ℝ) / (M_a : ℝ), (1 / 2 : ℝ))) ∧
        (∀ m : ℕ, (hm : m < M_b) →
          Q4[2 * M_a + M_b + m]'(by omega) = (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (m : ℝ) / (M_b : ℝ))) := by
      have hlenS : qS.length = M_a := by simp [qS]
      have hlenE : qE.length = M_b := by simp [qE]
      have hlenN : qN.length = M_a := by simp [qN]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [hGetEq hQ4_eq,
            List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
            List.getElem_append_left (by simp [hlenS, hlenE]; omega),
            List.getElem_append_left (by simp [hlenS]; omega)]
        simp [qS]
      · intro j hj
        rw [hGetEq hQ4_eq,
            List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
            List.getElem_append_left (by simp [hlenS, hlenE]; omega),
            List.getElem_append_right (by simp [hlenS])]
        simp [qE, hlenS]
      · intro m hm
        rw [hGetEq hQ4_eq,
            List.getElem_append_left (by simp [hlenS, hlenE, hlenN]; omega),
            List.getElem_append_right (by simp [hlenS, hlenE])]
        simp [qN, hlenS, hlenE]
      · intro m hm
        rw [hGetEq hQ4_eq,
            List.getElem_append_right (by simp [hlenS, hlenE, hlenN]; omega)]
        have hsub : 2 * M_a + M_b + m - (M_a + (M_b + M_a)) = m := by omega
        simp [qW, hlenS, hlenE, hlenN, hsub]
    have hQ4_idx : ∀ (a b : ℕ) (ha : a < Q4.length) (hb : b < Q4.length),
        a = b → Q4[a]'ha = Q4[b]'hb := by
      rintro a _ ha hb rfl; rfl
    let γ_E (r : ℕ) : ℝ × ℝ := ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (M_b : ℝ))
    let γ_W (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ), -(1 / 2 : ℝ) + (r : ℝ) / (M_b : ℝ))
    let γ_N (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ) + (r : ℝ) / (M_a : ℝ), (1 / 2 : ℝ))
    let γ_S (r : ℕ) : ℝ × ℝ := (-(1 / 2 : ℝ) + (r : ℝ) / (M_a : ℝ), -(1 / 2 : ℝ))
    have hEdgeS : ∀ k : ℕ, (hk : k < M_a) →
        (Q4[k]'(by omega), Q4[(k + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_S k, γ_S (k + 1)) := by
      intro k hk
      have hq2 : Q4[(k + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_S (k + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk_eq
        · rw [hQ4_idx _ (k + 1) _ (by omega) (Nat.mod_eq_of_lt (by omega))]
          exact hQ4_get.1 (k + 1) hk1
        · rw [hQ4_idx _ (M_a + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hQ4_get.2.1 0 hMb_pos]
          have hMa_ne : (M_a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMa_pos)
          have hk_eq' : k + 1 = M_a := hk_eq
          refine Prod.ext ?_ ?_
          · dsimp [γ_S]; rw [hk_eq', div_self hMa_ne]; ring
          · dsimp [γ_S]; ring
      exact Prod.ext (hQ4_get.1 k hk) hq2
    have hEdgeE : ∀ j : ℕ, (hj : j < M_b) →
        (Q4[M_a + j]'(by omega), Q4[(M_a + j + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_E j, γ_E (j + 1)) := by
      intro j hj
      have hq2 : Q4[(M_a + j + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_E (j + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj_eq
        · rw [hQ4_idx _ (M_a + (j + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          exact hQ4_get.2.1 (j + 1) hj1
        · rw [hQ4_idx _ (M_a + M_b + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hQ4_get.2.2.1 0 hMa_pos]
          have hMb_ne : (M_b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMb_pos)
          have hj_eq' : j + 1 = M_b := hj_eq
          refine Prod.ext ?_ ?_
          · dsimp [γ_E]; ring
          · dsimp [γ_E]; rw [hj_eq', div_self hMb_ne]; ring
      exact Prod.ext (hQ4_get.2.1 j hj) hq2
    have hEdgeN : ∀ k : ℕ, (hk : k < M_a) →
        let m := M_a - 1 - k
        (Q4[M_a + M_b + m]'(by omega), Q4[(M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_N (k + 1), γ_N k) := by
      intro k hk m
      have hm : m < M_a := by omega
      have hMa_ne : (M_a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMa_pos)
      have hm_cast : (m : ℝ) = (M_a : ℝ) - ((k : ℝ) + 1) := by
        have hm_add : m + (k + 1) = M_a := by omega
        have : (m : ℝ) + ((k : ℝ) + 1) = (M_a : ℝ) := by exact_mod_cast hm_add
        linarith
      have hq1 : Q4[M_a + M_b + m]'(by omega) = γ_N (k + 1) := by
        rw [hQ4_get.2.2.1 m hm, hm_cast]
        refine Prod.ext ?_ rfl
        dsimp [γ_N]; push_cast; field_simp [hMa_ne]; ring
      have hq2 : Q4[(M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_N k := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · rw [hQ4_idx _ (2 * M_a + M_b + 0) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hQ4_get.2.2.2 0 hMb_pos]
          refine Prod.ext ?_ ?_ <;> (dsimp [γ_N]; simp)
        · rw [hQ4_idx _ (M_a + M_b + (m + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hQ4_get.2.2.1 (m + 1) (by omega)]
          refine Prod.ext ?_ rfl
          dsimp [γ_N]; push_cast; rw [hm_cast]; field_simp [hMa_ne]; ring
      exact Prod.ext hq1 hq2
    have hEdgeW : ∀ j : ℕ, (hj : j < M_b) →
        let m := M_b - 1 - j
        (Q4[2 * M_a + M_b + m]'(by omega), Q4[(2 * M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_W (j + 1), γ_W j) := by
      intro j hj m
      have hm : m < M_b := by omega
      have hMb_ne : (M_b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hMb_pos)
      have hm_cast : (m : ℝ) = (M_b : ℝ) - ((j : ℝ) + 1) := by
        have hm_add : m + (j + 1) = M_b := by omega
        have : (m : ℝ) + ((j : ℝ) + 1) = (M_b : ℝ) := by exact_mod_cast hm_add
        linarith
      have hq1 : Q4[2 * M_a + M_b + m]'(by omega) = γ_W (j + 1) := by
        rw [hQ4_get.2.2.2 m hm, hm_cast]
        refine Prod.ext rfl ?_
        dsimp [γ_W]; push_cast; field_simp [hMb_ne]; ring
      have hq2 : Q4[(2 * M_a + M_b + m + 1) % Q4.length]'(Nat.mod_lt _ (by omega)) = γ_W j := by
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
        · have hm_mod0 : (2 * M_a + M_b + m + 1) % Q4.length = 0 := by
            have hm_top : 2 * M_a + M_b + m + 1 = Q4.length := by omega
            rw [hm_top, Nat.mod_self]
          rw [hQ4_idx _ 0 _ (by omega) hm_mod0, hQ4_get.1 0 hMa_pos]
          refine Prod.ext ?_ ?_ <;> (dsimp [γ_W]; simp)
        · rw [hQ4_idx _ (2 * M_a + M_b + (m + 1)) _ (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hQ4_get.2.2.2 (m + 1) (by omega)]
          refine Prod.ext rfl ?_
          dsimp [γ_W]; push_cast; rw [hm_cast]; field_simp [hMb_ne]; ring
      exact Prod.ext hq1 hq2
    have hMemPoly : ∀ (idx : ℕ) (hidx : idx < Q4.length),
        (Q4[idx]'hidx, Q4[(idx + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) ∈ polyDirEdges Q4 := by
      intro idx hidx
      dsimp [polyDirEdges]
      exact List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
    obtain ⟨intEdges, hPerm⟩ := hM_perm
    intro e he
    rw [hEdges_map, List.mem_map] at he ⊢
    rcases he with ⟨pe, hpe_tri, rfl⟩
    have hpe_union := hPerm.mem_iff.mp hpe_tri
    rcases List.mem_append.mp hpe_union with hpe_left | hpe_swap
    · rcases List.mem_append.mp hpe_left with hpe_poly | hpe_int
      · dsimp [polyDirEdges] at hpe_poly
        rcases List.mem_map.mp hpe_poly with ⟨⟨idx, hidx⟩, _, rfl⟩
        by_cases h1 : idx < M_a
        · let m := M_a - 1 - idx
          have hmem := hMemPoly (M_a + M_b + m) (by omega)
          rw [hEdgeN idx h1] at hmem
          refine ⟨(γ_N (idx + 1), γ_N idx), hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hmem)), ?_⟩
          rw [hEdgeS idx h1]
          dsimp [Prod.map, γ_N, γ_S]
          rw [← hvIdx_SN, ← hvIdx_SN]
        · by_cases h2 : idx < M_a + M_b
          · let j := idx - M_a
            have hj : j < M_b := by omega
            have hidx_eq : idx = M_a + j := by omega
            let m := M_b - 1 - j
            have hmem := hMemPoly (2 * M_a + M_b + m) (by omega)
            rw [hEdgeW j hj] at hmem
            refine ⟨(γ_W (j + 1), γ_W j), hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hmem)), ?_⟩
            have hcur : (Q4[idx]'hidx, Q4[(idx + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_E j, γ_E (j + 1)) := by
              have := hEdgeE j hj
              exact Prod.ext ((hQ4_idx _ _ _ _ hidx_eq).trans ( congrArg Prod.fst this))
                ((hQ4_idx _ _ _ _ (by congr 1; omega)).trans (congrArg Prod.snd this))
            rw [hcur]
            dsimp [Prod.map, γ_W, γ_E]
            rw [← hvIdx_WE, ← hvIdx_WE]
          · by_cases h3 : idx < 2 * M_a + M_b
            · let m := idx - (M_a + M_b)
              let k := M_a - 1 - m
              have hk : k < M_a := by omega
              have hm_eq : M_a - 1 - k = m := by omega
              have hidx_eq : idx = M_a + M_b + (M_a - 1 - k) := by omega
              have hmem := hMemPoly k (by omega)
              rw [hEdgeS k hk] at hmem
              refine ⟨(γ_S k, γ_S (k + 1)), hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hmem)), ?_⟩
              have hcur : (Q4[idx]'hidx, Q4[(idx + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_N (k + 1), γ_N k) := by
                have := hEdgeN k hk
                exact Prod.ext ((hQ4_idx _ _ _ _ hidx_eq).trans (congrArg Prod.fst this))
                  ((hQ4_idx _ _ _ _ (by congr 1; omega)).trans (congrArg Prod.snd this))
              rw [hcur]
              dsimp [Prod.map, γ_N, γ_S]
              rw [hvIdx_SN, hvIdx_SN]
            · let m := idx - (2 * M_a + M_b)
              let j := M_b - 1 - m
              have hj : j < M_b := by omega
              have hidx_eq : idx = 2 * M_a + M_b + (M_b - 1 - j) := by omega
              have hmem := hMemPoly (M_a + j) (by omega)
              rw [hEdgeE j hj] at hmem
              refine ⟨(γ_E j, γ_E (j + 1)), hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hmem)), ?_⟩
              have hcur : (Q4[idx]'hidx, Q4[(idx + 1) % Q4.length]'(Nat.mod_lt _ (by omega))) = (γ_W (j + 1), γ_W j) := by
                have := hEdgeW j hj
                exact Prod.ext ((hQ4_idx _ _ _ _ hidx_eq).trans (congrArg Prod.fst this))
                  ((hQ4_idx _ _ _ _ (by congr 1; omega)).trans (congrArg Prod.snd this))
              rw [hcur]
              dsimp [Prod.map, γ_W, γ_E]
              rw [hvIdx_WE, hvIdx_WE]
      · refine ⟨pe.swap, hPerm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem hpe_int)), ?_⟩
        cases pe; rfl
    · rcases List.mem_map.mp hpe_swap with ⟨qe, hqe_int, rfl⟩
      refine ⟨qe, hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hqe_int)), ?_⟩
      cases qe; rfl
  have hTriOpenSub : ∀ (A B C : ℝ × ℝ),
      let D := det2D (B - A) (C - A)
      0 < D →
      {x : ℝ × ℝ | 0 < det2D (x - A) (C - A) / D ∧
        0 < det2D (B - A) (x - A) / D ∧
        det2D (x - A) (C - A) / D + det2D (B - A) (x - A) / D < 1} ⊆
        interior (triHull2D (A, B, C)) := by
    intro A B C D hD
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let fβ (x : ℝ × ℝ) : ℝ := det2D (x - A) (C - A) / D
    let fγ (x : ℝ × ℝ) : ℝ := det2D (B - A) (x - A) / D
    have hfβ_cont : Continuous fβ := by
      dsimp [fβ, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hfγ_cont : Continuous fγ := by
      dsimp [fγ, det2D]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
    have hOpen : IsOpen {x : ℝ × ℝ | 0 < fβ x ∧ 0 < fγ x ∧ fβ x + fγ x < 1} :=
      (isOpen_lt continuous_const hfβ_cont).inter
        ((isOpen_lt continuous_const hfγ_cont).inter
          (isOpen_lt (hfβ_cont.add hfγ_cont) continuous_const))
    refine interior_maximal ?_ hOpen
    rintro x ⟨hβ, hγ, hsum_lt⟩
    have hα : 0 ≤ 1 - fβ x - fγ x := by linarith
    have heq : (1 - fβ x - fγ x) • A + fβ x • B + fγ x • C = x := by
      have hpoly1 : (D - det2D (x - A) (C - A) - det2D (B - A) (x - A)) * A.1 +
          det2D (x - A) (C - A) * B.1 + det2D (B - A) (x - A) * C.1 = x.1 * D := by
        dsimp [D, det2D]; ring
      have hpoly2 : (D - det2D (x - A) (C - A) - det2D (B - A) (x - A)) * A.2 +
          det2D (x - A) (C - A) * B.2 + det2D (B - A) (x - A) * C.2 = x.2 * D := by
        dsimp [D, det2D]; ring
      refine Prod.ext ?_ ?_
      · dsimp [fβ, fγ]
        field_simp [hD_ne]; linarith [hpoly1]
      · dsimp [fβ, fγ]
        field_simp [hD_ne]; linarith [hpoly2]
    rw [← heq]
    exact hCombo3_mem (A, B, C) hα (le_of_lt hβ) (le_of_lt hγ) (by ring)
  have hEdgeLift : ∀ τ ∈ tris₂, ∀ u v : Fin N₂,
      (u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
      ∃ (m k : ℤ × ℤ) (C : ℝ × ℝ),
        let L := fc1tLiftTri2D pFund sh₁ sh₂ τ m
        let B := fc1tAddZ2 (pFund v) k
        triHull2D L = triHull2D (pFund u, B, C) ∧
        |(B - pFund u).1| < 1 / 3 ∧ |(B - pFund u).2| < 1 / 3 ∧
        0 < det2D (B - pFund u) (C - pFund u) := by
    intro τ hτ u v huv
    have hG := hGeom0 τ hτ
    let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with huv1 | huv2 | huv3
    · cases huv1
      refine ⟨(0, 0), sh₁ τ, T₀.2.2, ?_, ?_, ?_, ?_⟩
      · have hL0 : fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0) =
            (pFund τ.1, fc1tAddZ2 (pFund τ.2.1) (sh₁ τ), T₀.2.2) := by
          dsimp [T₀, fc1tLiftTri2D, fc1tAddZ2]
          ext <;> simp
        rw [hL0]
      · have h1 : fc1tAddZ2 (pFund τ.2.1) (sh₁ τ) - pFund τ.1 = T₀.2.1 - T₀.1 := by
          ext <;> dsimp [T₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        rw [h1]; exact hG.1
      · have h1 : fc1tAddZ2 (pFund τ.2.1) (sh₁ τ) - pFund τ.1 = T₀.2.1 - T₀.1 := by
          ext <;> dsimp [T₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        rw [h1]; exact hG.2.1
      · have h1 : fc1tAddZ2 (pFund τ.2.1) (sh₁ τ) - pFund τ.1 = T₀.2.1 - T₀.1 := by
          ext <;> dsimp [T₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        have h2 : T₀.2.2 - pFund τ.1 = T₀.2.2 - T₀.1 := by
          ext <;> dsimp [T₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        rw [h1, h2]; exact hG.2.2.2.2.2.2
    · cases huv2
      let m := (-(sh₁ τ).1, -(sh₁ τ).2)
      let k := ((sh₂ τ).1 - (sh₁ τ).1, (sh₂ τ).2 - (sh₁ τ).2)
      let C := fc1tAddZ2 (pFund τ.1) m
      refine ⟨m, k, C, ?_, ?_, ?_, ?_⟩
      · dsimp only [triHull2D]
        congr 1
        have hL1 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).1 = C := rfl
        have hL2 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.1 = pFund τ.2.1 := by
          ext <;> dsimp [m, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        have hL3 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.2 = fc1tAddZ2 (pFund τ.2.2) k := by
          ext <;> dsimp [m, k, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        rw [hL1, hL2, hL3]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hdiff : fc1tAddZ2 (pFund τ.2.2) k - pFund τ.2.1 = T₀.2.2 - T₀.2.1 := by
          ext <;> dsimp [k, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        rw [hdiff]; exact hG.2.2.2.2.1
      · have hdiff : fc1tAddZ2 (pFund τ.2.2) k - pFund τ.2.1 = T₀.2.2 - T₀.2.1 := by
          ext <;> dsimp [k, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        rw [hdiff]; exact hG.2.2.2.2.2.1
      · have hdet : det2D (fc1tAddZ2 (pFund τ.2.2) k - pFund τ.2.1) (C - pFund τ.2.1) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          dsimp [C, m, k, T₀, fc1tLiftTri2D, fc1tAddZ2, det2D]; push_cast; ring
        rw [hdet]; exact hG.2.2.2.2.2.2
    · cases huv3
      let m := (-(sh₂ τ).1, -(sh₂ τ).2)
      let C := fc1tAddZ2 (pFund τ.2.1) ((sh₁ τ).1 - (sh₂ τ).1, (sh₁ τ).2 - (sh₂ τ).2)
      refine ⟨m, m, C, ?_, ?_, ?_, ?_⟩
      · dsimp only [triHull2D]
        congr 1
        have hL1 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).1 = fc1tAddZ2 (pFund τ.1) m := rfl
        have hL2 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.1 = C := by
          ext <;> dsimp [C, m, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        have hL3 : (fc1tLiftTri2D pFund sh₁ sh₂ τ m).2.2 = pFund τ.2.2 := by
          ext <;> dsimp [m, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        rw [hL1, hL2, hL3]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hdiff : fc1tAddZ2 (pFund τ.1) m - pFund τ.2.2 = -(T₀.2.2 - T₀.1) := by
          ext <;> dsimp [m, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        rw [hdiff, Prod.fst_neg, abs_neg]; exact hG.2.2.1
      · have hdiff : fc1tAddZ2 (pFund τ.1) m - pFund τ.2.2 = -(T₀.2.2 - T₀.1) := by
          ext <;> dsimp [m, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> push_cast <;> ring
        rw [hdiff, Prod.snd_neg, abs_neg]; exact hG.2.2.2.1
      · have hdet : det2D (fc1tAddZ2 (pFund τ.1) m - pFund τ.2.2) (C - pFund τ.2.2) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          dsimp [C, m, T₀, fc1tLiftTri2D, fc1tAddZ2, det2D]; push_cast; ring
        rw [hdet]; exact hG.2.2.2.2.2.2
  have hEdgeUnique : ∀ τ₁ ∈ tris₂, ∀ τ₂ ∈ tris₂, ∀ e : Fin N₂ × Fin N₂,
      e ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
      e ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
      τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ ⟨u, v⟩ he₁ he₂
    obtain ⟨m₁, k₁, C₁, hHull₁, hb1_x, hb1_y, hD₁⟩ := hEdgeLift τ₁ hτ₁ u v he₁
    obtain ⟨m₂, k₂, C₂, hHull₂, hb2_x, hb2_y, hD₂⟩ := hEdgeLift τ₂ hτ₂ u v he₂
    let P_u := pFund u
    let B₁ := fc1tAddZ2 (pFund v) k₁
    let B₂ := fc1tAddZ2 (pFund v) k₂
    have hk_eq : k₁ = k₂ := by
      rcases abs_lt.mp hb1_x with ⟨x1a, x1b⟩
      rcases abs_lt.mp hb1_y with ⟨y1a, y1b⟩
      rcases abs_lt.mp hb2_x with ⟨x2a, x2b⟩
      rcases abs_lt.mp hb2_y with ⟨y2a, y2b⟩
      dsimp [fc1tAddZ2] at x1a x1b y1a y1b x2a x2b y2a y2b
      have hx_lo : (-1 : ℤ) < k₁.1 - k₂.1 := by
        exact_mod_cast (show (-1 : ℝ) < (k₁.1 : ℝ) - (k₂.1 : ℝ) by linarith)
      have hx_hi : k₁.1 - k₂.1 < (1 : ℤ) := by
        exact_mod_cast (show (k₁.1 : ℝ) - (k₂.1 : ℝ) < (1 : ℝ) by linarith)
      have hy_lo : (-1 : ℤ) < k₁.2 - k₂.2 := by
        exact_mod_cast (show (-1 : ℝ) < (k₁.2 : ℝ) - (k₂.2 : ℝ) by linarith)
      have hy_hi : k₁.2 - k₂.2 < (1 : ℤ) := by
        exact_mod_cast (show (k₁.2 : ℝ) - (k₂.2 : ℝ) < (1 : ℝ) by linarith)
      exact Prod.ext (by omega) (by omega)
    subst hk_eq
    let B := fc1tAddZ2 (pFund v) k₁
    let dB := B - P_u
    have hdB_sq_pos : 0 < dB.1 ^ 2 + dB.2 ^ 2 := by
      by_contra hle
      have hx0 : dB.1 = 0 := by nlinarith [sq_nonneg dB.1, sq_nonneg dB.2]
      have hy0 : dB.2 = 0 := by nlinarith [sq_nonneg dB.1, sq_nonneg dB.2]
      have hD0 : det2D dB (C₁ - P_u) = 0 := by dsimp [det2D]; rw [hx0, hy0]; ring
      linarith
    let n_perp : ℝ × ℝ := (-dB.2, dB.1)
    let D₁ := det2D dB (C₁ - P_u)
    let D₂ := det2D dB (C₂ - P_u)
    have hD₁_ne : D₁ ≠ 0 := ne_of_gt hD₁
    have hD₂_ne : D₂ ≠ 0 := ne_of_gt hD₂
    let K₁ := |det2D n_perp (C₁ - P_u) / D₁| + (dB.1 ^ 2 + dB.2 ^ 2) / D₁
    let K₂ := |det2D n_perp (C₂ - P_u) / D₂| + (dB.1 ^ 2 + dB.2 ^ 2) / D₂
    let M_bd : ℝ := 1 + K₁ + K₂
    have hK₁_nn : 0 ≤ K₁ := add_nonneg (abs_nonneg _) (div_nonneg (le_of_lt hdB_sq_pos) (le_of_lt hD₁))
    have hK₂_nn : 0 ≤ K₂ := add_nonneg (abs_nonneg _) (div_nonneg (le_of_lt hdB_sq_pos) (le_of_lt hD₂))
    have hM_pos : 0 < M_bd := by dsimp [M_bd]; linarith
    let δ : ℝ := 1 / (4 * M_bd)
    have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
    let q_pt : ℝ × ℝ := P_u + (1 / 2 : ℝ) • dB + δ • n_perp
    have hInBoth : ∀ (C : ℝ × ℝ),
        let D := det2D dB (C - P_u)
        0 < D →
        |det2D n_perp (C - P_u) / D| + (dB.1 ^ 2 + dB.2 ^ 2) / D ≤ M_bd →
        q_pt ∈ interior (triHull2D (P_u, B, C)) := by
      intro C D hD hKM
      have hD_ne : D ≠ 0 := ne_of_gt hD
      apply hTriOpenSub P_u B C hD
      have hβ_eq : det2D (q_pt - P_u) (C - P_u) / D = 1 / 2 + δ * (det2D n_perp (C - P_u) / D) := by
        have hnum : det2D (q_pt - P_u) (C - P_u) * 2 = D + 2 * δ * det2D n_perp (C - P_u) := by
          dsimp [q_pt, dB, D, det2D]; ring
        field_simp [hD_ne]; linarith [hnum]
      have hγ_eq : det2D dB (q_pt - P_u) / D = δ * ((dB.1 ^ 2 + dB.2 ^ 2) / D) := by
        dsimp [q_pt, n_perp, dB, det2D]; field_simp [hD_ne]; ring
      have hbound : δ * (|det2D n_perp (C - P_u) / D| + (dB.1 ^ 2 + dB.2 ^ 2) / D) ≤ 1 / 4 := by
        calc δ * (|det2D n_perp (C - P_u) / D| + (dB.1 ^ 2 + dB.2 ^ 2) / D)
            ≤ δ * M_bd := mul_le_mul_of_nonneg_left hKM (le_of_lt hδ_pos)
          _ = 1 / 4 := by dsimp [δ]; field_simp [ne_of_gt hM_pos]
      have habs := le_abs_self (det2D n_perp (C - P_u) / D)
      have hneg_abs := neg_le_abs (det2D n_perp (C - P_u) / D)
      have hmul_lo : -(δ * |det2D n_perp (C - P_u) / D|) ≤ δ * (det2D n_perp (C - P_u) / D) := by
        have := mul_le_mul_of_nonneg_left hneg_abs (le_of_lt hδ_pos)
        linarith
      have hmul_hi : δ * (det2D n_perp (C - P_u) / D) ≤ δ * |det2D n_perp (C - P_u) / D| :=
        mul_le_mul_of_nonneg_left habs (le_of_lt hδ_pos)
      have hγ_pos : 0 < δ * ((dB.1 ^ 2 + dB.2 ^ 2) / D) :=
        mul_pos hδ_pos (div_pos hdB_sq_pos hD)
      change 0 < det2D (q_pt - P_u) (C - P_u) / D ∧
        0 < det2D dB (q_pt - P_u) / D ∧
        det2D (q_pt - P_u) (C - P_u) / D + det2D dB (q_pt - P_u) / D < 1
      rw [hβ_eq, hγ_eq]
      exact ⟨by linarith, hγ_pos, by linarith⟩
    have hq₁ : q_pt ∈ interior (triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₁ m₁)) := by
      rw [hHull₁]; exact hInBoth C₁ hD₁ (by dsimp [M_bd]; linarith)
    have hq₂ : q_pt ∈ interior (triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₂ m₂)) := by
      rw [hHull₂]; exact hInBoth C₂ hD₂ (by dsimp [M_bd]; linarith)
    by_contra hne_tau
    have hDisj := (hConf τ₁ hτ₁ m₁ τ₂ hτ₂ m₂).1 (fun h => hne_tau (congrArg Prod.fst h))
    exact Set.disjoint_left.mp hDisj hq₁ hq₂
  have hEdges_nodup : (combDirEdges tris₂).Nodup := by
    have haux : ∀ l : List (CombTri N₂), l.Nodup → (∀ τ ∈ l, τ ∈ tris₂) → (combDirEdges l).Nodup := by
      intro l hnd hsub
      induction l with
      | nil => simp [combDirEdges]
      | cons τ tl ih =>
        rw [List.nodup_cons] at hnd
        have hτ_in := hsub τ (List.mem_cons_self ..)
        obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ_in
        have h3_nd : [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨fun h => hd1 h.1, fun h => hd3.symm h.1⟩, fun h => hd2 h.1⟩
        have htl_nd := ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        dsimp [combDirEdges]
        exact List.nodup_append.mpr ⟨h3_nd, htl_nd, fun e₁ he₁ e₂ he₂ heq => by
          subst heq
          rcases List.mem_flatMap.mp he₂ with ⟨τ', hτ'_tl, he₂'⟩
          have hEq := hEdgeUnique τ hτ_in τ' (hsub τ' (List.mem_cons_of_mem _ hτ'_tl)) e₁ he₁ he₂'
          exact hnd.1 (hEq ▸ hτ'_tl)⟩
    exact haux tris₂ hTris₂_nodup (fun _ h => h)
  have hLinkCycles : ∀ u : Fin N₂, ∃ us : List (Fin N₂), us.Nodup ∧ u ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro u
    let linkOpt (t : CombTri N₂) : Option (Fin N₂ × Fin N₂) :=
      if u = t.1 then some (t.2.1, t.2.2)
      else if u = t.2.1 then some (t.2.2, t.1)
      else if u = t.2.2 then some (t.1, t.2.1)
      else none
    let A_u := combLinkArrows tris₂ u
    have hAu_eq : A_u = tris₂.filterMap linkOpt := rfl
    have hLinkOpt_iff : ∀ τ ∈ tris₂, ∀ a b : Fin N₂,
        linkOpt τ = some (a, b) ↔ (τ = (u, a, b) ∨ τ = (b, u, a) ∨ τ = (a, b, u)) := by
      intro τ hτ a b
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ
      rcases τ with ⟨x, y, z⟩
      dsimp [linkOpt]
      constructor
      · intro h
        split_ifs at h with hux huy huz
        · cases h; subst hux; exact Or.inl rfl
        · cases h; subst huy; exact Or.inr (Or.inl rfl)
        · cases h; subst huz; exact Or.inr (Or.inr rfl)
      · rintro (h | h | h) <;> cases h
        · simp
        · simp only [Ne.symm hd1, ↓reduceIte]
        · simp only [hd3, Ne.symm hd2, ↓reduceIte]
    have hAu_mem_iff : ∀ a b : Fin N₂,
        (a, b) ∈ A_u ↔ ∃ τ ∈ tris₂, (τ = (u, a, b) ∨ τ = (b, u, a) ∨ τ = (a, b, u)) := by
      intro a b
      rw [hAu_eq, List.mem_filterMap]
      exact ⟨fun ⟨τ, hτ, hopt⟩ => ⟨τ, hτ, (hLinkOpt_iff τ hτ a b).mp hopt⟩,
             fun ⟨τ, hτ, hcases⟩ => ⟨τ, hτ, (hLinkOpt_iff τ hτ a b).mpr hcases⟩⟩
    have hAu_props : ∀ a b : Fin N₂, (a, b) ∈ A_u →
        u ≠ a ∧ u ≠ b ∧ a ≠ b ∧
        (u, a) ∈ combDirEdges tris₂ ∧ (b, u) ∈ combDirEdges tris₂ := by
      intro a b hab
      obtain ⟨τ, hτ, hcases⟩ := (hAu_mem_iff a b).mp hab
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ
      have he_mem : ∀ e ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)], e ∈ combDirEdges tris₂ :=
        fun e he => List.mem_flatMap.mpr ⟨τ, hτ, he⟩
      rcases hcases with rfl | rfl | rfl
      · exact ⟨hd1, hd3.symm, hd2, he_mem _ (by simp), he_mem _ (by simp)⟩
      · exact ⟨hd2, hd1.symm, hd3, he_mem _ (by simp), he_mem _ (by simp)⟩
      · exact ⟨hd3, hd2.symm, hd1, he_mem _ (by simp), he_mem _ (by simp)⟩
    have hDir_to_fst : ∀ a : Fin N₂, (u, a) ∈ combDirEdges tris₂ → ∃ b : Fin N₂, (a, b) ∈ A_u := by
      intro a hua
      rcases List.mem_flatMap.mp hua with ⟨τ, hτ, he⟩
      rcases τ with ⟨x, y, z⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h1 | h2 | h3
      · cases h1; exact ⟨z, (hAu_mem_iff a z).mpr ⟨(u, a, z), hτ, Or.inl rfl⟩⟩
      · cases h2; exact ⟨x, (hAu_mem_iff a x).mpr ⟨(x, u, a), hτ, Or.inr (Or.inl rfl)⟩⟩
      · cases h3; exact ⟨y, (hAu_mem_iff a y).mpr ⟨(a, y, u), hτ, Or.inr (Or.inr rfl)⟩⟩
    have hDir_to_snd : ∀ b : Fin N₂, (b, u) ∈ combDirEdges tris₂ → ∃ a : Fin N₂, (a, b) ∈ A_u := by
      intro b hbu
      rcases List.mem_flatMap.mp hbu with ⟨τ, hτ, he⟩
      rcases τ with ⟨x, y, z⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h1 | h2 | h3
      · cases h1; exact ⟨z, (hAu_mem_iff z b).mpr ⟨(b, u, z), hτ, Or.inr (Or.inl rfl)⟩⟩
      · cases h2; exact ⟨x, (hAu_mem_iff x b).mpr ⟨(x, b, u), hτ, Or.inr (Or.inr rfl)⟩⟩
      · cases h3; exact ⟨y, (hAu_mem_iff y b).mpr ⟨(u, y, b), hτ, Or.inl rfl⟩⟩
    have hFilterMap_nodup : ∀ {α β : Type} (l : List α) (g : α → Option β),
        l.Nodup → (∀ x₁ ∈ l, ∀ x₂ ∈ l, ∀ y : β, g x₁ = some y → g x₂ = some y → x₁ = x₂) →
        (l.filterMap g).Nodup := by
      intro α β l g hnd hinj
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2 (fun x₁ hx₁ x₂ hx₂ y =>
          hinj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂) y)
        dsimp [List.filterMap]
        cases hghd : g hd with
        | none => exact ih'
        | some y =>
          rw [List.nodup_cons]
          refine ⟨fun hy => ?_, ih'⟩
          rcases List.mem_filterMap.mp hy with ⟨x₂, hx₂, hgx₂⟩
          have heq := hinj hd (List.mem_cons_self ..) x₂ (List.mem_cons_of_mem _ hx₂) y hghd hgx₂
          exact hnd.1 (heq ▸ hx₂)
    have hAu_fst_nodup : (A_u.map Prod.fst).Nodup := by
      rw [hAu_eq, List.map_filterMap]
      refine hFilterMap_nodup tris₂ (Option.map Prod.fst ∘ linkOpt) hTris₂_nodup ?_
      intro τ₁ hτ₁ τ₂ hτ₂ a hg₁ hg₂
      dsimp [Function.comp] at hg₁ hg₂
      rcases h1 : linkOpt τ₁ with _ | ⟨a₁, b₁⟩ <;> rw [h1] at hg₁
      · cases hg₁
      · cases hg₁
        rcases h2 : linkOpt τ₂ with _ | ⟨a₂, b₂⟩ <;> rw [h2] at hg₂
        · cases hg₂
        · cases hg₂
          have he₁ : (u, a₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] := by
            rcases (hLinkOpt_iff τ₁ hτ₁ a₁ b₁).mp h1 with rfl | rfl | rfl <;> simp
          have he₂ : (u, a₁) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
            rcases (hLinkOpt_iff τ₂ hτ₂ a₁ b₂).mp h2 with rfl | rfl | rfl <;> simp
          exact hEdgeUnique τ₁ hτ₁ τ₂ hτ₂ (u, a₁) he₁ he₂
    have hAu_snd_nodup : (A_u.map Prod.snd).Nodup := by
      rw [hAu_eq, List.map_filterMap]
      refine hFilterMap_nodup tris₂ (Option.map Prod.snd ∘ linkOpt) hTris₂_nodup ?_
      intro τ₁ hτ₁ τ₂ hτ₂ b hg₁ hg₂
      dsimp [Function.comp] at hg₁ hg₂
      rcases h1 : linkOpt τ₁ with _ | ⟨a₁, b₁⟩ <;> rw [h1] at hg₁
      · cases hg₁
      · cases hg₁
        rcases h2 : linkOpt τ₂ with _ | ⟨a₂, b₂⟩ <;> rw [h2] at hg₂
        · cases hg₂
        · cases hg₂
          have he₁ : (b₁, u) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] := by
            rcases (hLinkOpt_iff τ₁ hτ₁ a₁ b₁).mp h1 with rfl | rfl | rfl <;> simp
          have he₂ : (b₁, u) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
            rcases (hLinkOpt_iff τ₂ hτ₂ a₂ b₁).mp h2 with rfl | rfl | rfl <;> simp
          exact hEdgeUnique τ₁ hτ₁ τ₂ hτ₂ (b₁, u) he₁ he₂
    have hAu_nodup : A_u.Nodup := hAu_fst_nodup.of_map Prod.fst
    have hAu_fst_uniq : ∀ x y₁ y₂ : Fin N₂, (x, y₁) ∈ A_u → (x, y₂) ∈ A_u → y₁ = y₂ := by
      intro x y₁ y₂ h₁ h₂
      have heq := hMapInjOfNodup hAu_fst_nodup (x, y₁) h₁ (x, y₂) h₂ rfl
      exact congrArg Prod.snd heq
    have hAu_snd_uniq : ∀ x₁ x₂ y : Fin N₂, (x₁, y) ∈ A_u → (x₂, y) ∈ A_u → x₁ = x₂ := by
      intro x₁ x₂ y h₁ h₂
      have heq := hMapInjOfNodup hAu_snd_nodup (x₁, y) h₁ (x₂, y) h₂ rfl
      exact congrArg Prod.fst heq
    have hAu_nonempty : ∃ e₀, e₀ ∈ A_u := by
      obtain ⟨T, hT, q, hq, hq_eq⟩ := hPFund_orig u
      let τ := fc1tqTriOfMem mTris T hT
      have hτ_in : τ ∈ tris₂ := List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
      rcases hq with rfl | rfl | rfl
      · have hu : τ.1 = u := hPFund_inj (hp1.trans hq_eq)
        exact ⟨(τ.2.1, τ.2.2), (hAu_mem_iff τ.2.1 τ.2.2).mpr ⟨τ, hτ_in, Or.inl (Prod.ext hu rfl)⟩⟩
      · have hu : τ.2.1 = u := hPFund_inj (hp2.trans hq_eq)
        exact ⟨(τ.2.2, τ.1), (hAu_mem_iff τ.2.2 τ.1).mpr ⟨τ, hτ_in, Or.inr (Or.inl (Prod.ext rfl (Prod.ext hu rfl)))⟩⟩
      · have hu : τ.2.2 = u := hPFund_inj (hp3.trans hq_eq)
        exact ⟨(τ.1, τ.2.1), (hAu_mem_iff τ.1 τ.2.1).mpr ⟨τ, hτ_in, Or.inr (Or.inr (Prod.ext rfl (Prod.ext rfl hu)))⟩⟩
    let N_u : Finset (Fin N₂) := (A_u.map Prod.fst).toFinset
    have hNu_iff : ∀ x : Fin N₂, x ∈ N_u ↔ ∃ y : Fin N₂, (x, y) ∈ A_u := by
      intro x
      simp only [N_u, List.mem_toFinset, List.mem_map, Prod.exists]
      exact ⟨fun ⟨_, y, h, heq⟩ => ⟨y, heq ▸ h⟩, fun ⟨y, h⟩ => ⟨x, y, h, rfl⟩⟩
    have hNu_snd : ∀ a b : Fin N₂, (a, b) ∈ A_u → b ∈ N_u := by
      intro a b hab
      have hbu := (hAu_props a b hab).2.2.2.2
      have hub := hRevEdges (b, u) hbu
      exact (hNu_iff b).mpr (hDir_to_fst b hub)
    let nextFn (x : ↥N_u) : ↥N_u :=
      let hy := (hNu_iff x.1).mp x.2
      ⟨Classical.choose hy, hNu_snd x.1 (Classical.choose hy) (Classical.choose_spec hy)⟩
    have hNext_mem : ∀ x : ↥N_u, (x.1, (nextFn x).1) ∈ A_u :=
      fun x => Classical.choose_spec ((hNu_iff x.1).mp x.2)
    have hNext_inj : Function.Injective nextFn := by
      intro x₁ x₂ heq
      have hval : (nextFn x₁).1 = (nextFn x₂).1 := congrArg Subtype.val heq
      have h1 := hNext_mem x₁
      have h2 := hNext_mem x₂
      rw [← hval] at h2
      exact Subtype.ext (hAu_snd_uniq x₁.1 x₂.1 _ h1 h2)
    let e_perm : Equiv.Perm ↥N_u := Equiv.ofBijective nextFn (Finite.injective_iff_bijective.mp hNext_inj)
    have he_perm_iff : ∀ x y : ↥N_u, e_perm x = y ↔ (x.1, y.1) ∈ A_u := by
      intro x y
      have happ : e_perm x = nextFn x := rfl
      rw [happ]
      constructor
      · rintro rfl; exact hNext_mem x
      · intro hxy
        exact Subtype.ext (hAu_fst_uniq x.1 (nextFn x).1 y.1 (hNext_mem x) hxy)
    have he_no1 : ∀ x : ↥N_u, e_perm x ≠ x := by
      intro x hx
      have := (he_perm_iff x x).mp hx
      exact (hAu_props x.1 x.1 this).2.2.1 rfl
    have he_no2 : ∀ x : ↥N_u, e_perm (e_perm x) ≠ x := by
      intro x hx
      let y := e_perm x
      have hxy : (x.1, y.1) ∈ A_u := (he_perm_iff x y).mp rfl
      have hyx : (y.1, x.1) ∈ A_u := (he_perm_iff y x).mp hx
      obtain ⟨hd_ux, hd_uy, hd_xy, _, _⟩ := hAu_props x.1 y.1 hxy
      obtain ⟨τ₁, hτ₁, hc₁⟩ := (hAu_mem_iff x.1 y.1).mp hxy
      obtain ⟨τ₂, hτ₂, hc₂⟩ := (hAu_mem_iff y.1 x.1).mp hyx
      have hdset₁ : dTriFinset τ₁ = {u, x.1, y.1} := by
        rcases hc₁ with rfl | rfl | rfl <;> (ext w; simp [dTriFinset]; try tauto)
      have hdset₂ : dTriFinset τ₂ = {u, x.1, y.1} := by
        rcases hc₂ with rfl | rfl | rfl <;> (ext w; simp [dTriFinset]; try tauto)
      have hτ_eq := hMapInjOfNodup hNodup_dTri τ₁ hτ₁ τ₂ hτ₂ (hdset₁.trans hdset₂.symm)
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with h2 | h2 | h2
      · exact hd_xy (congrArg (fun t => t.2.1) (hτ_eq.trans h2))
      · exact hd_ux (congrArg Prod.fst (hτ_eq.trans h2))
      · exact hd_uy (congrArg Prod.fst (hτ_eq.trans h2))
      · exact hd_uy.symm (congrArg Prod.fst (hτ_eq.trans h2))
      · exact hd_xy.symm (congrArg Prod.fst (hτ_eq.trans h2))
      · exact hd_ux (congrArg (fun t => t.2.1) (hτ_eq.trans h2))
      · exact hd_ux.symm (congrArg Prod.fst (hτ_eq.trans h2))
      · exact hd_uy.symm (congrArg (fun t => t.2.1) (hτ_eq.trans h2))
      · exact hd_xy (congrArg Prod.fst (hτ_eq.trans h2))
    obtain ⟨⟨a₀, b₀⟩, he₀_mem⟩ := hAu_nonempty
    let x₀ : ↥N_u := ⟨a₀, (hNu_iff a₀).mpr ⟨b₀, he₀_mem⟩⟩
    have hExPeriod : ∃ d : ℕ, 0 < d ∧ (e_perm^[d]) x₀ = x₀ := by
      let f_iter : Fin (Fintype.card ↥N_u + 1) → ↥N_u := fun k => (e_perm^[k.val]) x₀
      obtain ⟨k₁, k₂, hk_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_iter (by simp)
      have hval_ne : k₁.val ≠ k₂.val := fun h => hk_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨k₂.val - k₁.val, by omega, ?_⟩
        have hsum : k₂.val = k₁.val + (k₂.val - k₁.val) := by omega
        have heq' : (e_perm^[k₁.val]) ((e_perm^[k₂.val - k₁.val]) x₀) = (e_perm^[k₁.val]) x₀ := by
          rw [← Function.iterate_add_apply, ← hsum]; exact hk_eq.symm
        exact e_perm.injective.iterate k₁.val heq'
      · refine ⟨k₁.val - k₂.val, by omega, ?_⟩
        have hsum : k₁.val = k₂.val + (k₁.val - k₂.val) := by omega
        have heq' : (e_perm^[k₂.val]) ((e_perm^[k₁.val - k₂.val]) x₀) = (e_perm^[k₂.val]) x₀ := by
          rw [← Function.iterate_add_apply, ← hsum]; exact hk_eq
        exact e_perm.injective.iterate k₂.val heq'
    let d := Nat.find hExPeriod
    have hd_pos : 0 < d := (Nat.find_spec hExPeriod).1
    have hd_per : (e_perm^[d]) x₀ = x₀ := (Nat.find_spec hExPeriod).2
    have hd_min : ∀ m : ℕ, m < d → 0 < m → (e_perm^[m]) x₀ ≠ x₀ :=
      fun m hm hm_pos h => Nat.find_min hExPeriod hm ⟨hm_pos, h⟩
    have hd_ge3 : 3 ≤ d := by
      by_contra hlt3
      have hcases : d = 1 ∨ d = 2 := by omega
      rcases hcases with hd1 | hd2
      · rw [hd1] at hd_per; exact he_no1 x₀ hd_per
      · rw [hd2] at hd_per; exact he_no2 x₀ hd_per
    let C₀ : Set ↥N_u := {z : ↥N_u | ∃ r < d, (e_perm^[r]) x₀ = z}
    have hx₀_C₀ : x₀ ∈ C₀ := ⟨0, hd_pos, rfl⟩
    have hC₀_fwd : ∀ z : ↥N_u, z ∈ C₀ → e_perm z ∈ C₀ := by
      rintro z ⟨r, hr_lt, rfl⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hr1_lt | hr1_eq
      · exact ⟨r + 1, hr1_lt, Function.iterate_succ_apply' e_perm r x₀⟩
      · refine ⟨0, hd_pos, ?_⟩
        dsimp
        rw [← Function.iterate_succ_apply' e_perm r x₀, hr1_eq, hd_per]
    have hC₀_bwd : ∀ z : ↥N_u, e_perm z ∈ C₀ → z ∈ C₀ := by
      rintro z ⟨r, hr_lt, hr_eq⟩
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · refine ⟨d - 1, by omega, ?_⟩
        have hd_split : e_perm ((e_perm^[d - 1]) x₀) = x₀ := by
          have hsucc : (d - 1).succ = d := by omega
          rw [← Function.iterate_succ_apply' e_perm (d - 1) x₀, hsucc, hd_per]
        exact e_perm.injective (hd_split.trans hr_eq)
      · refine ⟨r - 1, by omega, ?_⟩
        have hr_split : e_perm ((e_perm^[r - 1]) x₀) = (e_perm^[r]) x₀ := by
          have hsucc : (r - 1).succ = r := by omega
          rw [← Function.iterate_succ_apply' e_perm (r - 1) x₀, hsucc]
        exact e_perm.injective (hr_split.trans hr_eq)
    let P₀ := pFund u
    have hP₀_sq : |P₀.1| ≤ 1 / 2 ∧ |P₀.2| ≤ 1 / 2 := by
      obtain ⟨h1, h2, h3, h4⟩ := hPFund_mem u
      exact ⟨abs_le.mpr ⟨by linarith, h2⟩, abs_le.mpr ⟨by linarith, h4⟩⟩
    have hTriHull_sq : ∀ T ∈ mTris, triHull2D T ⊆ closedSquare2 (1 / 2) := by
      intro T hT
      have hConvSq : Convex ℝ (closedSquare2 (1 / 2)) := by
        rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
        rcases abs_le.mp hx1 with ⟨x1a, x1b⟩; rcases abs_le.mp hx2 with ⟨x2a, x2b⟩
        rcases abs_le.mp hy1 with ⟨y1a, y1b⟩; rcases abs_le.mp hy2 with ⟨y2a, y2b⟩
        exact ⟨abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩,
               abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩
      refine convexHull_min ?_ hConvSq
      intro q hq
      have hcov_sub : {p : ℝ × ℝ | ∃ T' ∈ mTris, p ∈ triHull2D T'} ⊆ closedSquare2 (1 / 2) := by
        rw [hM_cov]
      exact hcov_sub ⟨T, hT, subset_convexHull ℝ _ hq⟩
    let shifts9 : List (ℤ × ℤ) :=
      [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
    let L_box : List (((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℤ × ℤ)) :=
      mTris.flatMap (fun T => shifts9.map (fun n => (T, n)))
    let L_avoid := L_box.filter (fun tn => decide (P₀ ∉ triHull2D (fc1tqShiftTri tn.1 tn.2)))
    let K_avoid : Set (ℝ × ℝ) := ⋃ tn ∈ L_avoid, triHull2D (fc1tqShiftTri tn.1 tn.2)
    have hClosed_avoid : IsClosed K_avoid :=
      hClosedListUnion L_avoid (fun tn => fc1tqShiftTri tn.1 tn.2)
    have hP₀_not_avoid : P₀ ∉ K_avoid := by
      simp only [K_avoid, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro tn htn
      have hdec := (List.mem_filter.mp htn).2
      simpa using hdec
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
      Metric.isOpen_iff.mp hClosed_avoid.isOpen_compl P₀ hP₀_not_avoid
    let r_star : ℝ := min r₀ (1 / 4)
    have hr_pos : 0 < r_star := lt_min hr₀_pos (by norm_num)
    have hr_lt_half : r_star < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨τ_ref, hτ_ref, hc_ref⟩ := (hAu_mem_iff a₀ b₀).mp he₀_mem
    let m_ref : ℤ × ℤ :=
      if u = τ_ref.1 then (0, 0)
      else if u = τ_ref.2.1 then (-(sh₁ τ_ref).1, -(sh₁ τ_ref).2)
      else (-(sh₂ τ_ref).1, -(sh₂ τ_ref).2)
    let L_ref := fc1tLiftTri2D pFund sh₁ sh₂ τ_ref m_ref
    have hP₀_in_Lref : P₀ ∈ tri2Verts L_ref ∧
        ∀ S ⊆ tri2Verts L_ref, P₀ ∈ convexHull ℝ S → P₀ ∈ S := by
      have hG_ref := hGeom0 τ_ref hτ_ref
      let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ_ref (0, 0)
      have hNotInPair : ∀ B C : ℝ × ℝ, 0 < det2D (B - P₀) (C - P₀) →
          P₀ ∉ convexHull ℝ ({B, C} : Set (ℝ × ℝ)) := by
        intro B C hdet hmem
        obtain ⟨α, _, hP₀_eq⟩ := (hPairHull_bary B C P₀).mp hmem
        have hzero : det2D (B - P₀) (C - P₀) = 0 := by
          rw [hP₀_eq]; dsimp [det2D]; ring
        linarith
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ_ref hτ_ref
      rcases hc_ref with rfl | rfl | rfl
      · have hm_eq : m_ref = (0, 0) := by dsimp [m_ref]; simp
        have hL_eq : L_ref = (P₀, T₀.2.1, T₀.2.2) := by
          dsimp [L_ref, T₀]; rw [hm_eq]
          ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        refine ⟨by rw [hL_eq]; exact Or.inl rfl, fun S hS hP₀_conv => ?_⟩
        by_contra hnot
        have hS_sub : S ⊆ {T₀.2.1, T₀.2.2} := by
          intro x hx; have hxL := hS hx; rw [hL_eq] at hxL
          rcases hxL with rfl | hx'
          · exact absurd hx hnot
          · exact hx'
        have hdet : 0 < det2D (T₀.2.1 - P₀) (T₀.2.2 - P₀) := by
          have hp0 : T₀.1 = P₀ := by ext <;> dsimp [T₀, P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
          rw [← hp0]; exact hG_ref.2.2.2.2.2.2
        exact hNotInPair T₀.2.1 T₀.2.2 hdet (convexHull_mono hS_sub hP₀_conv)
      · have hm_eq : m_ref = (-(sh₁ (b₀, u, a₀)).1, -(sh₁ (b₀, u, a₀)).2) := by
          dsimp [m_ref]; simp only [Ne.symm hd1, ↓reduceIte]
        have hL2 : L_ref.2.1 = P₀ := by
          dsimp [L_ref]; rw [hm_eq]; ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        refine ⟨Or.inr (Or.inl hL2.symm), fun S hS hP₀_conv => ?_⟩
        by_contra hnot
        have hS_sub : S ⊆ {L_ref.2.2, L_ref.1} := by
          intro x hx; rcases hS hx with rfl | hmid | rfl
          · exact Or.inr rfl
          · rw [hL2] at hmid; subst hmid; exact absurd hx hnot
          · exact Or.inl rfl
        have hdet : 0 < det2D (L_ref.2.2 - P₀) (L_ref.1 - P₀) := by
          have heq : det2D (L_ref.2.2 - P₀) (L_ref.1 - P₀) = det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
            dsimp [L_ref, T₀]; rw [hm_eq]
            dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2, det2D]; push_cast; ring
          rw [heq]; exact hG_ref.2.2.2.2.2.2
        exact hNotInPair L_ref.2.2 L_ref.1 hdet (convexHull_mono hS_sub hP₀_conv)
      · have hm_eq : m_ref = (-(sh₂ (a₀, b₀, u)).1, -(sh₂ (a₀, b₀, u)).2) := by
          dsimp [m_ref]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
        have hL3 : L_ref.2.2 = P₀ := by
          dsimp [L_ref]; rw [hm_eq]; ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
        refine ⟨Or.inr (Or.inr hL3.symm), fun S hS hP₀_conv => ?_⟩
        by_contra hnot
        have hS_sub : S ⊆ {L_ref.1, L_ref.2.1} := by
          intro x hx; rcases hS hx with rfl | rfl | hlast
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hL3] at hlast; subst hlast; exact absurd hx hnot
        have hdet : 0 < det2D (L_ref.1 - P₀) (L_ref.2.1 - P₀) := by
          have heq : det2D (L_ref.1 - P₀) (L_ref.2.1 - P₀) = det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
            dsimp [L_ref, T₀]; rw [hm_eq]
            dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2, det2D]; push_cast; ring
          rw [heq]; exact hG_ref.2.2.2.2.2.2
        exact hNotInPair L_ref.1 L_ref.2.1 hdet (convexHull_mono hS_sub hP₀_conv)
    let mStar (τ : CombTri N₂) : ℤ × ℤ :=
      if u = τ.1 then (0, 0)
      else if u = τ.2.1 then (-(sh₁ τ).1, -(sh₁ τ).2)
      else (-(sh₂ τ).1, -(sh₂ τ).2)
    let fstLink (τ : CombTri N₂) : Fin N₂ :=
      if u = τ.1 then τ.2.1 else if u = τ.2.1 then τ.2.2 else τ.1
    let sndLink (τ : CombTri N₂) : Fin N₂ :=
      if u = τ.1 then τ.2.2 else if u = τ.2.1 then τ.1 else τ.2.1
    have hStarVerts : ∀ τ ∈ tris₂, ∀ m : ℤ × ℤ,
        P₀ ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) →
        u ∈ dTriFinset τ ∧ m = mStar τ ∧
        (fstLink τ, sndLink τ) ∈ A_u ∧
        ∀ q ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m),
          q = P₀ ∨ (∃ k, q = fc1tAddZ2 (pFund (fstLink τ)) k) ∨
          (∃ k, q = fc1tAddZ2 (pFund (sndLink τ)) k) := by
      intro τ hτ m hP₀_v
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ
      have hP₀_z : P₀ = fc1tAddZ2 (pFund u) (0, 0) := by
        ext <;> dsimp [P₀, fc1tAddZ2] <;> simp
      rcases hP₀_v with h1 | h2 | h3
      · obtain ⟨hu_eq, hm0⟩ := hLattice_inj u τ.1 (0, 0) m (hP₀_z.symm.trans h1)
        subst hu_eq; subst hm0
        refine ⟨by simp [dTriFinset], by dsimp [mStar]; simp, ?_, ?_⟩
        · dsimp [fstLink, sndLink]; simp only [↓reduceIte]
          exact (hAu_mem_iff τ.2.1 τ.2.2).mpr ⟨τ, hτ, Or.inl rfl⟩
        · intro q hq
          dsimp [fstLink, sndLink]; simp only [↓reduceIte]
          rcases hq with rfl | rfl | rfl
          · exact Or.inl hP₀_z.symm
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · obtain ⟨hu_eq, hm_sum⟩ := hLattice_inj u τ.2.1 (0, 0) ((sh₁ τ).1 + m.1, (sh₁ τ).2 + m.2)
          (hP₀_z.symm.trans h2)
        have hm_eq : m = (-(sh₁ τ).1, -(sh₁ τ).2) := by
          have h1 := congrArg Prod.fst hm_sum; have h2 := congrArg Prod.snd hm_sum
          dsimp at h1 h2; exact Prod.ext (by omega) (by omega)
        subst hu_eq; subst hm_eq
        refine ⟨by simp [dTriFinset], by dsimp [mStar]; simp only [Ne.symm hd1, ↓reduceIte], ?_, ?_⟩
        · dsimp [fstLink, sndLink]; simp only [Ne.symm hd1, ↓reduceIte]
          exact (hAu_mem_iff τ.2.2 τ.1).mpr ⟨τ, hτ, Or.inr (Or.inl rfl)⟩
        · intro q hq
          dsimp [fstLink, sndLink]; simp only [Ne.symm hd1, ↓reduceIte]
          rcases hq with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
          · exact Or.inl h2.symm
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · obtain ⟨hu_eq, hm_sum⟩ := hLattice_inj u τ.2.2 (0, 0) ((sh₂ τ).1 + m.1, (sh₂ τ).2 + m.2)
          (hP₀_z.symm.trans h3)
        have hm_eq : m = (-(sh₂ τ).1, -(sh₂ τ).2) := by
          have h1 := congrArg Prod.fst hm_sum; have h2 := congrArg Prod.snd hm_sum
          dsimp at h1 h2; exact Prod.ext (by omega) (by omega)
        subst hu_eq; subst hm_eq
        refine ⟨by simp [dTriFinset], by dsimp [mStar]; simp only [hd3, Ne.symm hd2, ↓reduceIte], ?_, ?_⟩
        · dsimp [fstLink, sndLink]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
          exact (hAu_mem_iff τ.1 τ.2.1).mpr ⟨τ, hτ, Or.inr (Or.inr rfl)⟩
        · intro q hq
          dsimp [fstLink, sndLink]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
          rcases hq with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
          · exact Or.inl h3.symm
    let U_star : Set (ℝ × ℝ) := Metric.ball P₀ r_star \ {P₀}
    have hPreUnion : ∀ {A B : Set (ℝ × ℝ)} (z : ℝ × ℝ),
        z ∈ A → z ∈ B → IsPreconnected A → IsPreconnected B → IsPreconnected (A ∪ B) := by
      intro A B z hzA hzB hPA hPB u_op v_op hu hv hsub ⟨a, haAB, hau⟩ ⟨b, hbAB, hbv⟩
      rcases hsub (Or.inl hzA) with hzu | hzv
      · rcases hbAB with hbA | hbB
        · obtain ⟨w, hwA, hwuv⟩ := hPA u_op v_op hu hv
            (Set.Subset.trans Set.subset_union_left hsub) ⟨z, hzA, hzu⟩ ⟨b, hbA, hbv⟩
          exact ⟨w, Or.inl hwA, hwuv⟩
        · obtain ⟨w, hwB, hwuv⟩ := hPB u_op v_op hu hv
            (Set.Subset.trans Set.subset_union_right hsub) ⟨z, hzB, hzu⟩ ⟨b, hbB, hbv⟩
          exact ⟨w, Or.inr hwB, hwuv⟩
      · rcases haAB with haA | haB
        · obtain ⟨w, hwA, hwuv⟩ := hPA u_op v_op hu hv
            (Set.Subset.trans Set.subset_union_left hsub) ⟨a, haA, hau⟩ ⟨z, hzA, hzv⟩
          exact ⟨w, Or.inl hwA, hwuv⟩
        · obtain ⟨w, hwB, hwuv⟩ := hPB u_op v_op hu hv
            (Set.Subset.trans Set.subset_union_right hsub) ⟨a, haB, hau⟩ ⟨z, hzB, hzv⟩
          exact ⟨w, Or.inr hwB, hwuv⟩
    have hPreU : IsPreconnected U_star := by
      let p_ref : ℝ × ℝ := (P₀.1 + r_star / 2, P₀.2 + r_star / 2)
      have href_ball : p_ref ∈ Metric.ball P₀ r_star := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [p_ref]
        have hhalf : |P₀.1 + r_star / 2 - P₀.1| = r_star / 2 ∧
            |P₀.2 + r_star / 2 - P₀.2| = r_star / 2 := by
          refine ⟨?_, ?_⟩ <;> (ring_nf; exact abs_of_pos (by linarith))
        rw [hhalf.1, hhalf.2, max_self]; linarith
      have hConnToRef : ∀ p ∈ U_star, ∃ C ⊆ U_star, IsPreconnected C ∧ p ∈ C ∧ p_ref ∈ C := by
        rintro p ⟨hp_ball, hp_ne⟩
        rw [Set.mem_singleton_iff] at hp_ne
        have hp_dist : |p.1 - P₀.1| < r_star ∧ |p.2 - P₀.2| < r_star := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp_ball
          exact hp_ball
        have hp_coord_ne : p.1 ≠ P₀.1 ∨ p.2 ≠ P₀.2 := by
          by_contra hall
          rw [not_or, not_ne_iff, not_ne_iff] at hall
          exact hp_ne (Prod.ext hall.1 hall.2)
        rcases hp_coord_ne with hx_ne | hy_ne
        · let m_pt : ℝ × ℝ := (p.1, P₀.2 + r_star / 2)
          have hm_ball : m_pt ∈ Metric.ball P₀ r_star := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
            refine ⟨hp_dist.1, ?_⟩
            dsimp [m_pt]; ring_nf; rw [abs_of_pos (by linarith)]; linarith
          refine ⟨segment ℝ p m_pt ∪ segment ℝ m_pt p_ref, ?_, ?_,
            Or.inl (left_mem_segment ℝ p m_pt), Or.inr (right_mem_segment ℝ m_pt p_ref)⟩
          · rintro z (hz1 | hz2)
            · refine ⟨(convex_ball P₀ r_star).segment_subset hp_ball hm_ball hz1, ?_⟩
              rw [Set.mem_singleton_iff]
              rcases hz1 with ⟨a, b, ha, hb, hab, rfl⟩
              intro hz_eq
              have hfst := congrArg Prod.fst hz_eq
              dsimp [m_pt] at hfst
              have : a * p.1 + b * p.1 = p.1 := by linear_combination p.1 * hab
              exact hx_ne (this.symm.trans hfst)
            · refine ⟨(convex_ball P₀ r_star).segment_subset hm_ball href_ball hz2, ?_⟩
              rw [Set.mem_singleton_iff]
              rcases hz2 with ⟨a, b, ha, hb, hab, rfl⟩
              intro hz_eq
              have hsnd := congrArg Prod.snd hz_eq
              dsimp [m_pt, p_ref] at hsnd
              have : a * (P₀.2 + r_star / 2) + b * (P₀.2 + r_star / 2) = P₀.2 + r_star / 2 := by
                linear_combination (P₀.2 + r_star / 2) * hab
              linarith
          · exact hPreUnion m_pt (right_mem_segment ℝ p m_pt) (left_mem_segment ℝ m_pt p_ref)
              (convex_segment p m_pt).isPreconnected (convex_segment m_pt p_ref).isPreconnected
        · let m_pt : ℝ × ℝ := (P₀.1 + r_star / 2, p.2)
          have hm_ball : m_pt ∈ Metric.ball P₀ r_star := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
            refine ⟨?_, hp_dist.2⟩
            dsimp [m_pt]; ring_nf; rw [abs_of_pos (by linarith)]; linarith
          refine ⟨segment ℝ p m_pt ∪ segment ℝ m_pt p_ref, ?_, ?_,
            Or.inl (left_mem_segment ℝ p m_pt), Or.inr (right_mem_segment ℝ m_pt p_ref)⟩
          · rintro z (hz1 | hz2)
            · refine ⟨(convex_ball P₀ r_star).segment_subset hp_ball hm_ball hz1, ?_⟩
              rw [Set.mem_singleton_iff]
              rcases hz1 with ⟨a, b, ha, hb, hab, rfl⟩
              intro hz_eq
              have hsnd := congrArg Prod.snd hz_eq
              dsimp [m_pt] at hsnd
              have : a * p.2 + b * p.2 = p.2 := by linear_combination p.2 * hab
              exact hy_ne (this.symm.trans hsnd)
            · refine ⟨(convex_ball P₀ r_star).segment_subset hm_ball href_ball hz2, ?_⟩
              rw [Set.mem_singleton_iff]
              rcases hz2 with ⟨a, b, ha, hb, hab, rfl⟩
              intro hz_eq
              have hfst := congrArg Prod.fst hz_eq
              dsimp [m_pt, p_ref] at hfst
              have : a * (P₀.1 + r_star / 2) + b * (P₀.1 + r_star / 2) = P₀.1 + r_star / 2 := by
                linear_combination (P₀.1 + r_star / 2) * hab
              linarith
          · exact hPreUnion m_pt (right_mem_segment ℝ p m_pt) (left_mem_segment ℝ m_pt p_ref)
              (convex_segment p m_pt).isPreconnected (convex_segment m_pt p_ref).isPreconnected
      intro u_op v_op hu hv hsub ⟨p₁, hp₁U, hp₁u⟩ ⟨p₂, hp₂U, hp₂v⟩
      obtain ⟨C₁, hC₁_sub, hC₁_pre, hp₁C, hrefC₁⟩ := hConnToRef p₁ hp₁U
      obtain ⟨C₂, hC₂_sub, hC₂_pre, hp₂C, hrefC₂⟩ := hConnToRef p₂ hp₂U
      have hC12_pre := hPreUnion p_ref hrefC₁ hrefC₂ hC₁_pre hC₂_pre
      have hC12_sub : C₁ ∪ C₂ ⊆ U_star := Set.union_subset hC₁_sub hC₂_sub
      obtain ⟨w, hwC, hwuv⟩ := hC12_pre u_op v_op hu hv (Set.Subset.trans hC12_sub hsub)
        ⟨p₁, Or.inl hp₁C, hp₁u⟩ ⟨p₂, Or.inr hp₂C, hp₂v⟩
      exact ⟨w, hC12_sub hwC, hwuv⟩
    let C₀_val : Set (Fin N₂) := Subtype.val '' C₀
    let T_star := tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))
    let T_in := T_star.filter (fun τ => decide (fstLink τ ∈ C₀_val))
    let T_out := T_star.filter (fun τ => decide (fstLink τ ∉ C₀_val))
    let K_in : Set (ℝ × ℝ) := ⋃ τ ∈ T_in, triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ))
    let K_out : Set (ℝ × ℝ) := ⋃ τ ∈ T_out, triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ))
    have hClosed_in : IsClosed K_in :=
      hClosedListUnion T_in (fun τ => fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ))
    have hClosed_out : IsClosed K_out :=
      hClosedListUnion T_out (fun τ => fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ))
    have hBall_in_star : ∀ p ∈ Metric.ball P₀ r_star, ∀ τ ∈ tris₂, ∀ m : ℤ × ℤ,
        p ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ m) →
        P₀ ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) := by
      intro p hp_ball τ hτ m hp_hull
      rcases List.mem_map.mp hτ with ⟨⟨T, hT⟩, _, rfl⟩
      have hL := hLift_eq T hT m
      set n : ℤ × ℤ := (m.1 - (fc1tqWrapPt T.1).2.1, m.2 - (fc1tqWrapPt T.1).2.2)
      have hp_shift : p ∈ triHull2D (fc1tqShiftTri T n) := hL ▸ hp_hull
      have hq_ex : ∃ q ∈ triHull2D T, fc1tAddZ2 q n = p := by
        let shiftAff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
          AffineMap.id ℝ (ℝ × ℝ) + AffineMap.const ℝ (ℝ × ℝ) ((n.1 : ℝ), (n.2 : ℝ))
        have hAff_eq : (shiftAff : (ℝ × ℝ) → (ℝ × ℝ)) = fun x => fc1tAddZ2 x n := by
          ext x <;> simp [shiftAff, fc1tAddZ2]
        have hImg := AffineMap.image_convexHull shiftAff ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
        simp only [hAff_eq] at hImg
        have hSetEq : (fun x => fc1tAddZ2 x n) '' ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) =
            {fc1tAddZ2 T.1 n, fc1tAddZ2 T.2.1 n, fc1tAddZ2 T.2.2 n} := by
          ext x; simp
        rw [hSetEq] at hImg
        dsimp [triHull2D, fc1tqShiftTri] at hp_shift ⊢
        rwa [← hImg] at hp_shift
      obtain ⟨q, hq_hull, rfl⟩ := hq_ex
      have hp_ball_orig := hp_ball
      obtain ⟨hqx, hqy⟩ := hTriHull_sq T hT hq_hull
      rcases abs_le.mp hqx with ⟨qx1, qx2⟩; rcases abs_le.mp hqy with ⟨qy1, qy2⟩
      rcases abs_le.mp hP₀_sq.1 with ⟨P1a, P1b⟩; rcases abs_le.mp hP₀_sq.2 with ⟨P2a, P2b⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp_ball
      rcases abs_lt.mp hp_ball.1 with ⟨dx1, dx2⟩
      rcases abs_lt.mp hp_ball.2 with ⟨dy1, dy2⟩
      dsimp [fc1tAddZ2] at dx1 dx2 dy1 dy2
      have hnx_lo : (-2 : ℤ) < n.1 := by exact_mod_cast (show (-2 : ℝ) < (n.1 : ℝ) by linarith [hr_lt_half])
      have hnx_hi : n.1 < (2 : ℤ) := by exact_mod_cast (show (n.1 : ℝ) < (2 : ℝ) by linarith [hr_lt_half])
      have hny_lo : (-2 : ℤ) < n.2 := by exact_mod_cast (show (-2 : ℝ) < (n.2 : ℝ) by linarith [hr_lt_half])
      have hny_hi : n.2 < (2 : ℤ) := by exact_mod_cast (show (n.2 : ℝ) < (2 : ℝ) by linarith [hr_lt_half])
      have hn_mem : n ∈ shifts9 := by
        rcases n with ⟨nx, ny⟩
        dsimp at hnx_lo hnx_hi hny_lo hny_hi
        have h1 : nx = -1 ∨ nx = 0 ∨ nx = 1 := by omega
        have h2 : ny = -1 ∨ ny = 0 ∨ ny = 1 := by omega
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp [shifts9]
      have htn_box : (T, n) ∈ L_box :=
        List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr ⟨n, hn_mem, rfl⟩⟩
      have hP₀_shift : P₀ ∈ triHull2D (fc1tqShiftTri T n) := by
        by_contra hnot
        have htn_av : (T, n) ∈ L_avoid :=
          List.mem_filter.mpr ⟨htn_box, decide_eq_true hnot⟩
        have hp_av : fc1tAddZ2 q n ∈ K_avoid := Set.mem_biUnion htn_av hp_shift
        exact hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hp_ball_orig) hp_av
      have hτ_mem : fc1tqTriOfMem mTris T hT ∈ tris₂ :=
        List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
      have hP₀_L : P₀ ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ (fc1tqTriOfMem mTris T hT) m) :=
        hL.symm ▸ hP₀_shift
      have hInter : P₀ ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ (fc1tqTriOfMem mTris T hT) m) ∩
          triHull2D L_ref := ⟨hP₀_L, subset_convexHull ℝ _ hP₀_in_Lref.1⟩
      rw [(hConf _ hτ_mem m τ_ref hτ_ref m_ref).2] at hInter
      exact (hP₀_in_Lref.2 _ Set.inter_subset_right hInter).1
    have hP₀_mem_mStar : ∀ τ ∈ tris₂, u ∈ dTriFinset τ →
        P₀ ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ)) := by
      intro τ hτ hu_in
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with rfl | rfl | rfl
      · have hm : mStar τ = (0, 0) := by dsimp [mStar]; simp
        rw [hm]; left; ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
      · have hm : mStar τ = (-(sh₁ τ).1, -(sh₁ τ).2) := by
          dsimp [mStar]; simp only [Ne.symm hd1, ↓reduceIte]
        rw [hm]; right; left; ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
      · have hm : mStar τ = (-(sh₂ τ).1, -(sh₂ τ).2) := by
          dsimp [mStar]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
        rw [hm]; right; right; ext <;> dsimp [P₀, fc1tLiftTri2D, fc1tAddZ2] <;> simp
    have hU_sub : U_star ⊆ K_in ∪ K_out := by
      intro p hp
      obtain ⟨τ, hτ, m, hp_hull⟩ := hCov p
      have hP₀_v := hBall_in_star p hp.1 τ hτ m hp_hull
      obtain ⟨hu_in, rfl, _, _⟩ := hStarVerts τ hτ m hP₀_v
      have hτ_star : τ ∈ T_star := List.mem_filter.mpr ⟨hτ, decide_eq_true hu_in⟩
      by_cases hc : fstLink τ ∈ C₀_val
      · left; exact Set.mem_biUnion (List.mem_filter.mpr ⟨hτ_star, decide_eq_true hc⟩) hp_hull
      · right; exact Set.mem_biUnion (List.mem_filter.mpr ⟨hτ_star, decide_eq_true hc⟩) hp_hull
    have hKin_Kout_disj : Disjoint (U_star ∩ K_in) (U_star ∩ K_out) := by
      rw [Set.disjoint_left]
      rintro p ⟨hpU, hp_in⟩ ⟨_, hp_out⟩
      simp only [K_in, Set.mem_iUnion, exists_prop] at hp_in
      simp only [K_out, Set.mem_iUnion, exists_prop] at hp_out
      rcases hp_in with ⟨τ₁, hτ₁_in, hp₁⟩
      rcases hp_out with ⟨τ₂, hτ₂_out, hp₂⟩
      have hτ₁_star := (List.mem_filter.mp hτ₁_in).1
      have hτ₁_c : fstLink τ₁ ∈ C₀_val := of_decide_eq_true (List.mem_filter.mp hτ₁_in).2
      have hτ₁ : τ₁ ∈ tris₂ := (List.mem_filter.mp hτ₁_star).1
      have hu₁ : u ∈ dTriFinset τ₁ := of_decide_eq_true (List.mem_filter.mp hτ₁_star).2
      have hτ₂_star := (List.mem_filter.mp hτ₂_out).1
      have hτ₂_nc : fstLink τ₂ ∉ C₀_val := of_decide_eq_true (List.mem_filter.mp hτ₂_out).2
      have hτ₂ : τ₂ ∈ tris₂ := (List.mem_filter.mp hτ₂_star).1
      have hu₂ : u ∈ dTriFinset τ₂ := of_decide_eq_true (List.mem_filter.mp hτ₂_star).2
      obtain ⟨_, _, he₁, hv₁⟩ := hStarVerts τ₁ hτ₁ (mStar τ₁) (hP₀_mem_mStar τ₁ hτ₁ hu₁)
      obtain ⟨_, _, he₂, hv₂⟩ := hStarVerts τ₂ hτ₂ (mStar τ₂) (hP₀_mem_mStar τ₂ hτ₂ hu₂)
      have hsnd₁_c : sndLink τ₁ ∈ C₀_val := by
        rcases hτ₁_c with ⟨z, hzC, hzv⟩
        have hbNu : sndLink τ₁ ∈ N_u := hNu_snd _ _ he₁
        have he_eq : e_perm z = ⟨sndLink τ₁, hbNu⟩ :=
          (he_perm_iff z ⟨sndLink τ₁, hbNu⟩).mpr (hzv ▸ he₁)
        exact ⟨e_perm z, hC₀_fwd z hzC, congrArg Subtype.val he_eq⟩
      have hsnd₂_nc : sndLink τ₂ ∉ C₀_val := by
        rintro ⟨z, hzC, hzv⟩
        have haNu : fstLink τ₂ ∈ N_u := (hNu_iff _).mpr ⟨sndLink τ₂, he₂⟩
        have he_eq : e_perm ⟨fstLink τ₂, haNu⟩ = z := by
          apply (he_perm_iff ⟨fstLink τ₂, haNu⟩ z).mpr
          rw [hzv]; exact he₂
        exact hτ₂_nc ⟨⟨fstLink τ₂, haNu⟩, hC₀_bwd _ (he_eq.symm ▸ hzC), rfl⟩
      have hp_inter : p ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₁ (mStar τ₁)) ∩
          triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₂ (mStar τ₂)) := ⟨hp₁, hp₂⟩
      rw [(hConf τ₁ hτ₁ (mStar τ₁) τ₂ hτ₂ (mStar τ₂)).2] at hp_inter
      have hSubP₀ : tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ₁ (mStar τ₁)) ∩
          tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ₂ (mStar τ₂)) ⊆ {P₀} := by
        rintro q ⟨hq₁, hq₂⟩
        rcases hv₁ q hq₁ with rfl | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩
        · rfl
        · rcases hv₂ _ hq₂ with hP | ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
          · exact hP
          · exfalso; exact hτ₂_nc ((hLattice_inj _ _ k₁ k₂ hk₂).1 ▸ hτ₁_c)
          · exfalso; exact hsnd₂_nc ((hLattice_inj _ _ k₁ k₂ hk₂).1 ▸ hτ₁_c)
        · rcases hv₂ _ hq₂ with hP | ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
          · exact hP
          · exfalso; exact hτ₂_nc ((hLattice_inj _ _ k₁ k₂ hk₂).1 ▸ hsnd₁_c)
          · exfalso; exact hsnd₂_nc ((hLattice_inj _ _ k₁ k₂ hk₂).1 ▸ hsnd₁_c)
      have hp_eq := convexHull_mono hSubP₀ hp_inter
      rw [convexHull_singleton, Set.mem_singleton_iff] at hp_eq
      exact hpU.2 (Set.mem_singleton_iff.mpr hp_eq)
    have hRayInU : ∀ τ ∈ tris₂, u ∈ dTriFinset τ →
        ∃ p ∈ U_star, p ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ)) := by
      intro τ hτ hu_in
      let L := fc1tLiftTri2D pFund sh₁ sh₂ τ (mStar τ)
      have hP₀_v := hP₀_mem_mStar τ hτ hu_in
      obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ hτ
      have hExOther : ∃ Q ∈ tri2Verts L, Q ≠ P₀ := by
        rcases hP₀_v with h1 | h2 | h3
        · refine ⟨L.2.1, Or.inr (Or.inl rfl), fun h => ?_⟩
          exact hd1 (hLattice_inj _ _ _ _ (h1.symm.trans h.symm)).1
        · refine ⟨L.1, Or.inl rfl, fun h => ?_⟩
          exact hd1 (hLattice_inj _ _ _ _ (h.trans h2)).1
        · refine ⟨L.1, Or.inl rfl, fun h => ?_⟩
          exact hd3.symm (hLattice_inj _ _ _ _ (h.trans h3)).1
      obtain ⟨Q, hQv, hQ_ne⟩ := hExOther
      have hd_pos : 0 < dist Q P₀ := dist_pos.mpr hQ_ne
      let s : ℝ := min (1 / 2) (r_star / (2 * dist Q P₀))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hr_pos (by linarith))
      have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      let p_ray : ℝ × ℝ := (1 - s) • P₀ + s • Q
      have hp_hull : p_ray ∈ triHull2D L :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ hP₀_v) (subset_convexHull ℝ _ hQv)
          (by linarith) (le_of_lt hs_pos) (by ring)
      have hdist_eq : dist p_ray P₀ = s * dist Q P₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : p_ray - P₀ = s • (Q - P₀) := by ext <;> dsimp [p_ray] <;> ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hdist_lt : dist p_ray P₀ < r_star := by
        rw [hdist_eq]
        have hs_bd : s ≤ r_star / (2 * dist Q P₀) := min_le_right _ _
        calc s * dist Q P₀ ≤ (r_star / (2 * dist Q P₀)) * dist Q P₀ :=
              mul_le_mul_of_nonneg_right hs_bd (le_of_lt hd_pos)
          _ = r_star / 2 := by field_simp [ne_of_gt hd_pos]
          _ < r_star := by linarith
      have hp_ne : p_ray ≠ P₀ := by
        intro heq; rw [heq, dist_self] at hdist_eq
        linarith [mul_pos hs_pos hd_pos]
      exact ⟨p_ray, ⟨Metric.mem_ball.mpr hdist_lt, fun h => hp_ne (Set.mem_singleton_iff.mp h)⟩, hp_hull⟩
    have hU_sub_Kin : U_star ⊆ K_in := by
      rcases hPreClosedSplit hPreU hClosed_in hClosed_out hU_sub hKin_Kout_disj with h_in | h_out
      · exact h_in
      · exfalso
        obtain ⟨hu_ref, _, _, _⟩ := hStarVerts τ_ref hτ_ref m_ref hP₀_in_Lref.1
        have hfst_ref : fstLink τ_ref = a₀ := by
          obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ_ref hτ_ref
          rcases hc_ref with rfl | rfl | rfl
          · dsimp [fstLink]; simp
          · dsimp [fstLink]; simp only [Ne.symm hd1, ↓reduceIte]
          · dsimp [fstLink]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
        have hτ_ref_in : τ_ref ∈ T_in := by
          refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ_ref, decide_eq_true hu_ref⟩,
            decide_eq_true ⟨x₀, hx₀_C₀, hfst_ref.symm⟩⟩
        obtain ⟨p_ray, hpU, hp_hull⟩ := hRayInU τ_ref hτ_ref hu_ref
        have hp_in : p_ray ∈ K_in := Set.mem_biUnion hτ_ref_in hp_hull
        exact Set.disjoint_left.mp hKin_Kout_disj ⟨hpU, hp_in⟩ ⟨hpU, h_out hpU⟩
    have hC₀_all : ∀ z : ↥N_u, z ∈ C₀ := by
      intro z
      by_contra hz_not
      obtain ⟨b_z, hbz_mem⟩ := (hNu_iff z.1).mp z.2
      obtain ⟨τ_z, hτ_z, hc_z⟩ := (hAu_mem_iff z.1 b_z).mp hbz_mem
      have hu_z : u ∈ dTriFinset τ_z := by
        rcases hc_z with rfl | rfl | rfl <;> simp [dTriFinset]
      have hfst_z : fstLink τ_z = z.1 := by
        obtain ⟨hd1, hd2, hd3⟩ := hTau_dist τ_z hτ_z
        rcases hc_z with rfl | rfl | rfl
        · dsimp [fstLink]; simp
        · dsimp [fstLink]; simp only [Ne.symm hd1, ↓reduceIte]
        · dsimp [fstLink]; simp only [hd3, Ne.symm hd2, ↓reduceIte]
      have hz_not_val : fstLink τ_z ∉ C₀_val := by
        rw [hfst_z]
        rintro ⟨w, hwC, hwv⟩
        exact hz_not (Subtype.ext hwv ▸ hwC)
      have hτ_z_out : τ_z ∈ T_out :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hτ_z, decide_eq_true hu_z⟩,
          decide_eq_true hz_not_val⟩
      obtain ⟨p_ray, hpU, hp_hull⟩ := hRayInU τ_z hτ_z hu_z
      have hp_out : p_ray ∈ K_out := Set.mem_biUnion hτ_z_out hp_hull
      exact Set.disjoint_left.mp hKin_Kout_disj ⟨hpU, hU_sub_Kin hpU⟩ ⟨hpU, hp_out⟩
    let us : List (Fin N₂) := (List.range d).map (fun k => ((e_perm^[k]) x₀).1)
    have hus_len : us.length = d := by simp [us]
    have hus_get : ∀ (k : ℕ) (hk : k < us.length), us[k]'hk = ((e_perm^[k]) x₀).1 := by
      intro k hk; simp [us]
    have hus_inj : ∀ i j : Fin us.length, us[i.val]'i.isLt = us[j.val]'j.isLt → i = j := by
      intro i j hij
      rw [hus_get, hus_get] at hij
      have hsub_eq : (e_perm^[i.val]) x₀ = (e_perm^[j.val]) x₀ := Subtype.ext hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hsum : j.val = i.val + (j.val - i.val) := by omega
        have heq' : (e_perm^[i.val]) ((e_perm^[j.val - i.val]) x₀) = (e_perm^[i.val]) x₀ := by
          rw [← Function.iterate_add_apply, ← hsum]; exact hsub_eq.symm
        exact hd_min (j.val - i.val) (by omega) (by omega) (e_perm.injective.iterate i.val heq')
      · have hsum : i.val = j.val + (i.val - j.val) := by omega
        have heq' : (e_perm^[j.val]) ((e_perm^[i.val - j.val]) x₀) = (e_perm^[j.val]) x₀ := by
          rw [← Function.iterate_add_apply, ← hsum]; exact hsub_eq
        exact hd_min (i.val - j.val) (by omega) (by omega) (e_perm.injective.iterate j.val heq')
    have hus_nodup : us.Nodup :=
      List.nodup_iff_injective_getElem.mpr (fun i j hij => hus_inj i j hij)
    have hu_not_in_us : u ∉ us := by
      intro hu_mem
      rcases List.mem_map.mp hu_mem with ⟨k, _, hk_eq⟩
      obtain ⟨b, hb⟩ := (hNu_iff _).mp ((e_perm^[k]) x₀).2
      exact (hAu_props _ b hb).1 hk_eq.symm
    let R_cyc : List (Fin N₂ × Fin N₂) :=
      (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hR_nodup : R_cyc.Nodup := by
      apply List.nodup_iff_injective_getElem.mpr
      intro i j hij
      have hi_us : i.val < us.length := by simpa [R_cyc] using i.isLt
      have hj_us : j.val < us.length := by simpa [R_cyc] using j.isLt
      simp only [R_cyc, List.getElem_map, List.getElem_finRange] at hij
      have hfst := congrArg Prod.fst hij
      dsimp at hfst
      have hfin_eq := hus_inj ⟨i.val, hi_us⟩ ⟨j.val, hj_us⟩ hfst
      exact Fin.ext (congrArg (fun k : Fin us.length => k.val) hfin_eq)
    have hStep_us : ∀ i : Fin us.length,
        us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          (e_perm ((e_perm^[i.val]) x₀)).1 := by
      intro i
      have hi_lt : i.val < d := hus_len ▸ i.isLt
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi1 | hi_eq
      · have hmod : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hget : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            ((e_perm^[(i.val + 1) % us.length]) x₀).1 := hus_get _ _
        rw [hget, hmod, Function.iterate_succ_apply']
      · have hmod : (i.val + 1) % us.length = 0 := by
          have htop : i.val + 1 = us.length := by omega
          rw [htop, Nat.mod_self]
        have hget : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            ((e_perm^[(i.val + 1) % us.length]) x₀).1 := hus_get _ _
        rw [hget, hmod]
        dsimp
        have hx₀_per : x₀ = e_perm ((e_perm^[i.val]) x₀) := by
          rw [← Function.iterate_succ_apply' e_perm i.val x₀, hi_eq, hd_per]
        exact congrArg Subtype.val hx₀_per
    have hToFinset_eq : A_u.toFinset = R_cyc.toFinset := by
      ext ⟨a, b⟩
      simp only [List.mem_toFinset]
      constructor
      · intro hab
        have ha_Nu : a ∈ N_u := (hNu_iff a).mpr ⟨b, hab⟩
        have hb_Nu : b ∈ N_u := hNu_snd a b hab
        obtain ⟨r, hr_lt, har⟩ := hC₀_all ⟨a, ha_Nu⟩
        let i : Fin us.length := ⟨r, hus_len.symm ▸ hr_lt⟩
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        refine Prod.ext ?_ ?_
        · dsimp only; rw [hus_get, har]
        · dsimp only; rw [hStep_us i, har, (he_perm_iff ⟨a, ha_Nu⟩ ⟨b, hb_Nu⟩).mpr hab]
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨i, _, hi_eq⟩
        have ha : us[i.val]'i.isLt = a := congrArg Prod.fst hi_eq
        have hb : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = b :=
          congrArg Prod.snd hi_eq
        rw [hus_get] at ha
        rw [hStep_us i] at hb
        have hperm := (he_perm_iff ((e_perm^[i.val]) x₀) (e_perm ((e_perm^[i.val]) x₀))).mp rfl
        rwa [ha, hb] at hperm
    exact ⟨us, hus_nodup, hu_not_in_us, by omega,
      List.perm_of_nodup_nodup_toFinset_eq hAu_nodup hR_nodup hToFinset_eq⟩
  have hConn1Skel : ∀ u w : Fin N₂,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges tris₂ ∨ (y, x) ∈ combDirEdges tris₂) u w := by
    let adj (x y : Fin N₂) : Prop := (x, y) ∈ combDirEdges tris₂ ∨ (y, x) ∈ combDirEdges tris₂
    have hadj_symm : ∀ x y : Fin N₂, adj x y → adj y x := fun x y h => h.symm
    have hrtg_symm : ∀ x y : Fin N₂,
        Relation.ReflTransGen adj x y → Relation.ReflTransGen adj y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hadj_symm _ _ hbc) ih
    let u₀ : Fin N₂ := ⟨0, hN₂_pos⟩
    let R : Set (Fin N₂) := {w | Relation.ReflTransGen adj u₀ w}
    have hu₀_R : u₀ ∈ R := Relation.ReflTransGen.refl
    have hTri_R : ∀ T ∈ mTris,
        (vIdx T.1 ∈ R ↔ vIdx T.2.1 ∈ R) ∧ (vIdx T.1 ∈ R ↔ vIdx T.2.2 ∈ R) := by
      intro T hT
      have hτ_mem : (vIdx T.1, vIdx T.2.1, vIdx T.2.2) ∈ tris₂ := by
        rw [hTris2_map]; exact List.mem_map_of_mem hT
      have he1 : (vIdx T.1, vIdx T.2.1) ∈ combDirEdges tris₂ :=
        List.mem_flatMap.mpr ⟨_, hτ_mem, by simp⟩
      have he3 : (vIdx T.2.2, vIdx T.1) ∈ combDirEdges tris₂ :=
        List.mem_flatMap.mpr ⟨_, hτ_mem, by simp⟩
      refine ⟨⟨fun h => Relation.ReflTransGen.tail h (Or.inl he1),
               fun h => Relation.ReflTransGen.tail h (Or.inr he1)⟩,
              ⟨fun h => Relation.ReflTransGen.tail h (Or.inr he3),
               fun h => Relation.ReflTransGen.tail h (Or.inl he3)⟩⟩
    let M_in := mTris.filter (fun T => decide (vIdx T.1 ∈ R))
    let M_out := mTris.filter (fun T => decide (vIdx T.1 ∉ R))
    let S_in : Set (ℝ × ℝ) := ⋃ T ∈ M_in, triHull2D T
    let S_out : Set (ℝ × ℝ) := ⋃ T ∈ M_out, triHull2D T
    have hClosed_Sin : IsClosed S_in := hClosedListUnion M_in (fun T => T)
    have hClosed_Sout : IsClosed S_out := hClosedListUnion M_out (fun T => T)
    have hSq_sub : closedSquare2 (1 / 2) ⊆ S_in ∪ S_out := by
      intro p hp
      rw [hM_cov] at hp
      rcases hp with ⟨T, hT, hpT⟩
      by_cases hR : vIdx T.1 ∈ R
      · left; exact Set.mem_biUnion (List.mem_filter.mpr ⟨hT, decide_eq_true hR⟩) hpT
      · right; exact Set.mem_biUnion (List.mem_filter.mpr ⟨hT, decide_eq_true hR⟩) hpT
    have hSin_Sout_disj : Disjoint (closedSquare2 (1 / 2) ∩ S_in) (closedSquare2 (1 / 2) ∩ S_out) := by
      rw [Set.disjoint_left]
      rintro p ⟨_, hp_in⟩ ⟨_, hp_out⟩
      simp only [S_in, Set.mem_iUnion, exists_prop] at hp_in
      simp only [S_out, Set.mem_iUnion, exists_prop] at hp_out
      rcases hp_in with ⟨T₁, hT₁_f, hp₁⟩
      rcases hp_out with ⟨T₂, hT₂_f, hp₂⟩
      have hT₁ : T₁ ∈ mTris := (List.mem_filter.mp hT₁_f).1
      have hR₁ : vIdx T₁.1 ∈ R := of_decide_eq_true (List.mem_filter.mp hT₁_f).2
      have hT₂ : T₂ ∈ mTris := (List.mem_filter.mp hT₂_f).1
      have hR₂ : vIdx T₂.1 ∉ R := of_decide_eq_true (List.mem_filter.mp hT₂_f).2
      have hp_inter : p ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hp₁, hp₂⟩
      rw [hM_conf T₁ hT₁ T₂ hT₂] at hp_inter
      have hEmp : tri2Verts T₁ ∩ tri2Verts T₂ = ∅ := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hq₁, hq₂⟩
        have hqR₁ : vIdx q ∈ R := by
          rcases hq₁ with rfl | rfl | rfl
          · exact hR₁
          · exact (hTri_R T₁ hT₁).1.mp hR₁
          · exact (hTri_R T₁ hT₁).2.mp hR₁
        have hqR₂ : vIdx q ∉ R := by
          rcases hq₂ with rfl | rfl | rfl
          · exact hR₂
          · exact fun h => hR₂ ((hTri_R T₂ hT₂).1.mpr h)
          · exact fun h => hR₂ ((hTri_R T₂ hT₂).2.mpr h)
        exact hqR₂ hqR₁
      rw [hEmp, convexHull_empty] at hp_inter
      exact hp_inter
    have hConvSq : Convex ℝ (closedSquare2 (1 / 2)) := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      rcases abs_le.mp hx1 with ⟨x1a, x1b⟩; rcases abs_le.mp hx2 with ⟨x2a, x2b⟩
      rcases abs_le.mp hy1 with ⟨y1a, y1b⟩; rcases abs_le.mp hy2 with ⟨y2a, y2b⟩
      exact ⟨abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩,
             abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩
    have hvIdx_of_orig : ∀ w : Fin N₂, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, vIdx q = w := by
      intro w
      obtain ⟨T, hT, q, hq, hq_eq⟩ := hPFund_orig w
      refine ⟨T, hT, q, hq, ?_⟩
      obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
      have htri := hTri_vIdx T hT
      rcases hq with rfl | rfl | rfl
      · have hw : w = (fc1tqTriOfMem mTris T hT).1 := hPFund_inj (hq_eq.symm.trans hp1.symm)
        exact (congrArg Prod.fst htri).symm.trans hw.symm
      · have hw : w = (fc1tqTriOfMem mTris T hT).2.1 := hPFund_inj (hq_eq.symm.trans hp2.symm)
        exact (congrArg (fun t => t.2.1) htri).symm.trans hw.symm
      · have hw : w = (fc1tqTriOfMem mTris T hT).2.2 := hPFund_inj (hq_eq.symm.trans hp3.symm)
        exact (congrArg (fun t => t.2.2) htri).symm.trans hw.symm
    have hSq_sub_Sin : closedSquare2 (1 / 2) ⊆ S_in := by
      rcases hPreClosedSplit hConvSq.isPreconnected hClosed_Sin hClosed_Sout hSq_sub hSin_Sout_disj
          with h_in | h_out
      · exact h_in
      · exfalso
        obtain ⟨T₀, hT₀, q₀, hq₀, hvq₀⟩ := hvIdx_of_orig u₀
        have hT₀_R : vIdx T₀.1 ∈ R := by
          rcases hq₀ with rfl | rfl | rfl
          · rw [hvq₀]; exact hu₀_R
          · exact (hTri_R T₀ hT₀).1.mpr (hvq₀.symm ▸ hu₀_R)
          · exact (hTri_R T₀ hT₀).2.mpr (hvq₀.symm ▸ hu₀_R)
        have hq₀_hull : q₀ ∈ triHull2D T₀ := subset_convexHull ℝ _ hq₀
        have hq₀_sq : q₀ ∈ closedSquare2 (1 / 2) := by
          rw [hM_cov]; exact ⟨T₀, hT₀, hq₀_hull⟩
        have hq₀_in : q₀ ∈ S_in :=
          Set.mem_biUnion (List.mem_filter.mpr ⟨hT₀, decide_eq_true hT₀_R⟩) hq₀_hull
        exact Set.disjoint_left.mp hSin_Sout_disj ⟨hq₀_sq, hq₀_in⟩ ⟨hq₀_sq, h_out hq₀_sq⟩
    have hAll_R : ∀ w : Fin N₂, w ∈ R := by
      intro w
      obtain ⟨T, hT, q, hq, hvq⟩ := hvIdx_of_orig w
      by_contra hw_not
      have hT_not : vIdx T.1 ∉ R := by
        intro hT1
        apply hw_not; rw [← hvq]
        rcases hq with rfl | rfl | rfl
        · exact hT1
        · exact (hTri_R T hT).1.mp hT1
        · exact (hTri_R T hT).2.mp hT1
      have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ _ hq
      have hq_sq : q ∈ closedSquare2 (1 / 2) := by rw [hM_cov]; exact ⟨T, hT, hq_hull⟩
      have hq_out : q ∈ S_out :=
        Set.mem_biUnion (List.mem_filter.mpr ⟨hT, decide_eq_true hT_not⟩) hq_hull
      exact Set.disjoint_left.mp hSin_Sout_disj ⟨hq_sq, hSq_sub_Sin hq_sq⟩ ⟨hq_sq, hq_out⟩
    intro u w
    exact Relation.ReflTransGen.trans (hrtg_symm u₀ u (hAll_R u)) (hAll_R w)
  exact ⟨hN₂_pos, hTris₂_ne, hTris₂_nodup, hTau_dist, hEdges_nodup, hRevEdges, hLinkCycles, hConn1Skel⟩
 have hRef : IsFC1TSurfRefinement tris_ori (fc1tqNumVerts mTris) (fc1tqTris2 mTris)
     (fc1tqIotaSurf mTris Ψ) := by
  rcases hMesh with ⟨_hM_ne, hM_geom, _hM_disj, _hM_conf, hM_cov, _hM_bdry, _hM_perm,
    _hΨ_cont, hΨ_surj, hΨ_inj, _hΨ_perSN, _hΨ_perWE, hΨ_verts, hΨ_aff⟩
  rcases hBase with ⟨hWrapPt, _hN₂_pos, _hTris₂_ne, hTau_dist, hNodup_dTri, hPFund_inj,
    hPFund_mem, hLattice_inj, hPFund_orig, hPFund_tri, _hIdx_inj, hLift_eq, _hGeom0, _hCov⟩
  set N₂ := fc1tqNumVerts mTris
  set tris₂ := fc1tqTris2 mTris
  set pFund := fc1tqPFund mTris
  set sh₁ := fc1tqSh1 mTris
  set sh₂ := fc1tqSh2 mTris
  set ι_surf := fc1tqIotaSurf mTris Ψ
  let F₁_std := tris_ori.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  have hMapInjOfNodup : ∀ {α β : Type} {l : List α} {f : α → β},
      (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
    intro α β l f hnd
    induction l with
    | nil => intro a ha; cases ha
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro a ha b hb hfab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hnd.1 (hfab ▸ List.mem_map_of_mem hb')
      · exfalso; exact hnd.1 (hfab.symm ▸ List.mem_map_of_mem ha')
      · exact ih hnd.2 a ha' b hb' hfab
  have hConvSq : Convex ℝ (closedSquare2 (1 / 2)) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    rcases abs_le.mp hx1 with ⟨x1a, x1b⟩; rcases abs_le.mp hx2 with ⟨x2a, x2b⟩
    rcases abs_le.mp hy1 with ⟨y1a, y1b⟩; rcases abs_le.mp hy2 with ⟨y2a, y2b⟩
    exact ⟨abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩,
           abs_le.mpr ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩
  have hTriVerts_sq : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ closedSquare2 (1 / 2) := by
    intro T hT q hq
    have hsub : {p : ℝ × ℝ | ∃ T' ∈ mTris, p ∈ triHull2D T'} ⊆ closedSquare2 (1 / 2) := by
      rw [hM_cov]
    exact hsub ⟨T, hT, subset_convexHull ℝ _ hq⟩
  have hTriHull_sq : ∀ T ∈ mTris, triHull2D T ⊆ closedSquare2 (1 / 2) :=
    fun T hT => convexHull_min (hTriVerts_sq T hT) hConvSq
  have hCombo3_gen : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      {S : Set E} {v₀ v₁ v₂ : E} {α β γ : ℝ},
      Convex ℝ S → 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      v₀ ∈ S → v₁ ∈ S → v₂ ∈ S → α • v₀ + β • v₁ + γ • v₂ ∈ S := by
    intro E _ _ S v₀ v₁ v₂ α β γ hConv hα hβ hγ hsum hv₀ hv₁ hv₂
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with hab0 | hab_pos
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      have hγ1 : γ = 1 := by linarith
      subst hα0; subst hβ0; subst hγ1
      simpa using hv₂
    · have hq : (α / (α + β)) • v₀ + (β / (α + β)) • v₁ ∈ S :=
        hConv hv₀ hv₁ (div_nonneg hα (le_of_lt hab_pos)) (div_nonneg hβ (le_of_lt hab_pos))
          (by rw [← add_div, div_self (ne_of_gt hab_pos)])
      have hcomb : (α + β) • ((α / (α + β)) • v₀ + (β / (α + β)) • v₁) + γ • v₂ ∈ S :=
        hConv hq hv₂ (le_of_lt hab_pos) hγ (by linarith)
      have heq : (α + β) • ((α / (α + β)) • v₀ + (β / (α + β)) • v₁) + γ • v₂ =
          α • v₀ + β • v₁ + γ • v₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hab_pos),
            mul_div_cancel₀ _ (ne_of_gt hab_pos)]
      rwa [heq] at hcomb
  have hTriHull_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
    intro T p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) :=
        {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          x = α • T.1 + β • T.2.1 + γ • T.2.2}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ B := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
               y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> dsimp <;> ring
      exact convexHull_min hSub hConvB hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      exact hCombo3_gen (convex_convexHull ℝ _) hα hβ hγ hsum
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  have hBaryUniq : ∀ (A B C : ℝ × ℝ), 0 < det2D (B - A) (C - A) →
      ∀ (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
        α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
        α₁ • A + β₁ • B + γ₁ • C = α₂ • A + β₂ • B + γ₂ • C →
        α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
    intro A B C hdet α₁ β₁ γ₁ α₂ β₂ γ₂ hs₁ hs₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    have hα₁ : α₁ = 1 - β₁ - γ₁ := by linarith
    have hα₂ : α₂ = 1 - β₂ - γ₂ := by linarith
    rw [hα₁, hα₂] at h1 h2
    have hβ_det : (β₁ - β₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]; linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2
    have hγ_det : (γ₁ - γ₂) * det2D (B - A) (C - A) = 0 := by
      dsimp [det2D]; linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2
    have hβ_eq : β₁ = β₂ := by
      rcases mul_eq_zero.mp hβ_det with h | h <;> linarith
    have hγ_eq : γ₁ = γ₂ := by
      rcases mul_eq_zero.mp hγ_det with h | h <;> linarith
    exact ⟨by linarith, hβ_eq, hγ_eq⟩
  have hRotFinset : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, y, z} : Finset α) = {y, z, x} := by
    intro α _ x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hIota_single : ∀ u : Fin N₂, ι_surf (Pi.single u 1) = Ψ (pFund u) := by
    intro u
    change ∑ v : Fin N₂, ((Pi.single u 1 : Fin N₂ → ℝ) v) • Ψ (pFund v) = Ψ (pFund u)
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [Pi.single_eq_of_ne hvu, zero_smul]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hIota_tri : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      let τ := fc1tqTriOfMem mTris T hT
      ι_surf (Pi.single τ.1 1) = Ψ T.1 ∧
      ι_surf (Pi.single τ.2.1 1) = Ψ T.2.1 ∧
      ι_surf (Pi.single τ.2.2 1) = Ψ T.2.2 := by
    intro T hT
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    refine ⟨?_, ?_, ?_⟩
    · rw [hIota_single, hp1, (hWrapPt T.1 (hTriVerts_sq T hT T.1 (Or.inl rfl))).2.2]
    · rw [hIota_single, hp2, (hWrapPt T.2.1 (hTriVerts_sq T hT T.2.1 (Or.inr (Or.inl rfl)))).2.2]
    · rw [hIota_single, hp3, (hWrapPt T.2.2 (hTriVerts_sq T hT T.2.2 (Or.inr (Or.inr rfl)))).2.2]
  have hAff3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ)) (q₀ q₁ q₂ : ℝ × ℝ) (α β γ : ℝ),
      α + β + γ = 1 →
      A (α • q₀ + β • q₁ + γ • q₂) = α • A q₀ + β • A q₁ + γ • A q₂ := by
    intro A q₀ q₁ q₂ α β γ hsum
    have hq1 : A q₁ = A.linear (q₁ - q₀) + A q₀ := by
      have h := A.map_vadd q₀ (q₁ - q₀)
      simpa [vadd_eq_add] using h
    have hq2 : A q₂ = A.linear (q₂ - q₀) + A q₀ := by
      have h := A.map_vadd q₀ (q₂ - q₀)
      simpa [vadd_eq_add] using h
    have hcomb : α • q₀ + β • q₁ + γ • q₂ = (β • (q₁ - q₀) + γ • (q₂ - q₀)) +ᵥ q₀ := by
      have hα : α = 1 - β - γ := by linarith
      ext <;> simp [vadd_eq_add, hα] <;> ring
    rw [hcomb, A.map_vadd, vadd_eq_add, map_add, map_smul, map_smul]
    ext i
    have h1i := congrFun hq1 i
    have h2i := congrArg (fun f => f i) hq2
    dsimp at h1i h2i ⊢
    linear_combination -β * h1i - γ * h2i + (A q₀ i) * hsum.symm
  have hPsi_bary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris)
      (τ : CombTri N₂), fc1tqTriOfMem mTris T hT = τ →
      ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      Ψ (α • T.1 + β • T.2.1 + γ • T.2.2) =
        ι_surf (α • Pi.single τ.1 1 + β • Pi.single τ.2.1 1 + γ • Pi.single τ.2.2 1) := by
    rintro T hT _ rfl α β γ hα hβ hγ hsum
    obtain ⟨⟨A, hEqOn⟩, _⟩ := hΨ_aff T hT
    have hp_in : α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triHull2D T :=
      (hTriHull_bary T _).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have h0 : Ψ T.1 = A T.1 := hEqOn (subset_convexHull ℝ _ (Or.inl rfl))
    have h1 : Ψ T.2.1 = A T.2.1 := hEqOn (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    have h2 : Ψ T.2.2 = A T.2.2 := hEqOn (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    obtain ⟨hi0, hi1, hi2⟩ := hIota_tri T hT
    rw [hEqOn hp_in, hAff3 A T.1 T.2.1 T.2.2 α β γ hsum, ← h0, ← h1, ← h2, ← hi0, ← hi1, ← hi2]
    simp only [map_add, map_smul]
  have hSimplex3_decomp : ∀ {n : ℕ} (u₀ u₁ u₂ : Fin n),
      u₀ ≠ u₁ → u₁ ≠ u₂ → u₂ ≠ u₀ →
      ∀ w : Fin n → ℝ, w ∈ simplexCarrier n {u₀, u₁, u₂} ↔
        0 ≤ w u₀ ∧ 0 ≤ w u₁ ∧ 0 ≤ w u₂ ∧ w u₀ + w u₁ + w u₂ = 1 ∧
        w = w u₀ • Pi.single u₀ 1 + w u₁ • Pi.single u₁ 1 + w u₂ • Pi.single u₂ 1 := by
    intro n u₀ u₁ u₂ hd01 hd12 hd20 w
    constructor
    · rintro ⟨hnn, hsum, hzero⟩
      have hsub_sum : ∑ i : Fin n, w i = ∑ i ∈ ({u₀, u₁, u₂} : Finset (Fin n)), w i :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)).symm
      rw [hsub_sum, Finset.sum_insert (by simp [hd01, hd20.symm]),
          Finset.sum_insert (by simp [hd12]), Finset.sum_singleton] at hsum
      refine ⟨hnn u₀, hnn u₁, hnn u₂, by linarith, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = u₀
      · subst hi0; simp [hd01, hd20.symm]
      · by_cases hi1 : i = u₁
        · subst hi1; simp [hi0, hd12]
        · by_cases hi2 : i = u₂
          · subst hi2; simp [hi0, hi1]
          · have hnot : i ∉ ({u₀, u₁, u₂} : Finset (Fin n)) := by simp [hi0, hi1, hi2]
            rw [hzero i hnot]; simp [hi0, hi1, hi2]
    · rintro ⟨h0, h1, h2, hsum, hw_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i; rw [hw_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = u₀
        · subst hi0; simp [hd01, hd20.symm, h0]
        · by_cases hi1 : i = u₁
          · subst hi1; simp [hi0, hd12, h1]
          · by_cases hi2 : i = u₂
            · subst hi2; simp [hi0, hi1, h2]
            · simp [hi0, hi1, hi2]
      · have hzero : ∀ i : Fin n, i ∉ ({u₀, u₁, u₂} : Finset (Fin n)) → w i = 0 := by
          intro i hi; rw [hw_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2.1, hi.2.2]
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi),
            Finset.sum_insert (by simp [hd01, hd20.symm]),
            Finset.sum_insert (by simp [hd12]), Finset.sum_singleton]
        linarith
      · intro i hi; rw [hw_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2.1, hi.2.2]
  have hCombo3_simplex : ∀ {n : ℕ} (u₀ u₁ u₂ : Fin n),
      u₀ ≠ u₁ → u₁ ≠ u₂ → u₂ ≠ u₀ →
      ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • Pi.single u₀ (1 : ℝ) + β • Pi.single u₁ 1 + γ • Pi.single u₂ 1 ∈
          simplexCarrier n {u₀, u₁, u₂} := by
    intro n u₀ u₁ u₂ hd01 hd12 hd20 α β γ hα hβ hγ hsum
    let w := α • Pi.single u₀ (1 : ℝ) + β • Pi.single u₁ 1 + γ • Pi.single u₂ 1
    have hw0 : w u₀ = α := by dsimp [w]; simp [hd01, hd20.symm]
    have hw1 : w u₁ = β := by dsimp [w]; simp [hd01.symm, hd12]
    have hw2 : w u₂ = γ := by dsimp [w]; simp [hd20, hd12.symm]
    exact (hSimplex3_decomp u₀ u₁ u₂ hd01 hd12 hd20 w).mpr
      ⟨hw0 ▸ hα, hw1 ▸ hβ, hw2 ▸ hγ, by linarith, by rw [hw0, hw1, hw2]⟩
  have hSingle_mem_carrier2 : ∀ u : Fin N₂, Pi.single u (1 : ℝ) ∈ surf2Carrier N₂ F₂_std := by
    intro u
    obtain ⟨T, hT, q, hq, hq_eq⟩ := hPFund_orig u
    let τ := fc1tqTriOfMem mTris T hT
    have hτ_in : τ ∈ tris₂ := List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    have hu_in : u ∈ dTriFinset τ := by
      rcases hq with rfl | rfl | rfl
      · have : u = τ.1 := hPFund_inj (hq_eq.symm.trans hp1.symm); simp [dTriFinset, this]
      · have : u = τ.2.1 := hPFund_inj (hq_eq.symm.trans hp2.symm); simp [dTriFinset, this]
      · have : u = τ.2.2 := hPFund_inj (hq_eq.symm.trans hp3.symm); simp [dTriFinset, this]
    refine ⟨dTriFinset τ, List.mem_map_of_mem hτ_in, ?_⟩
    refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (fun h => by subst h; exact hi hu_in) _⟩
    · by_cases h : i = u
      · subst h; simp
      · simp [h]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv; simp [hv]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  have hClause4 : ι_surf '' (surf2Carrier N₂ F₂_std) = surf2Carrier N₁ F₁_std := by
    apply Set.Subset.antisymm
    · rintro y ⟨z, ⟨f, hf_mem, hz_sim⟩, rfl⟩
      rcases List.mem_map.mp hf_mem with ⟨τ, hτ_mem, rfl⟩
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_mem
      rcases List.mem_map.mp hτ_mem with ⟨⟨T, hT⟩, _, hτ_eq⟩
      dsimp only at hτ_eq
      obtain ⟨h0, h1, h2, hsum, hz_eq⟩ :=
        (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 z).mp hz_sim
      let p := z τ.1 • T.1 + z τ.2.1 • T.2.1 + z τ.2.2 • T.2.2
      have hp_sq : p ∈ closedSquare2 (1 / 2) :=
        hTriHull_sq T hT ((hTriHull_bary T p).mpr ⟨_, _, _, h0, h1, h2, hsum, rfl⟩)
      have hΨp := hPsi_bary T hT τ hτ_eq _ _ _ h0 h1 h2 hsum
      rw [← hz_eq] at hΨp
      rw [← hΨ_surj]
      exact ⟨p, hp_sq, hΨp⟩
    · intro y hy
      rw [← hΨ_surj] at hy
      rcases hy with ⟨p, hp_sq, rfl⟩
      rw [hM_cov] at hp_sq
      rcases hp_sq with ⟨T, hT, hp_hull⟩
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriHull_bary T p).mp hp_hull
      let τ := fc1tqTriOfMem mTris T hT
      have hτ_mem : τ ∈ tris₂ := List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_mem
      let z := α • (Pi.single τ.1 1 : Fin N₂ → ℝ) + β • Pi.single τ.2.1 1 + γ • Pi.single τ.2.2 1
      have hz_sim : z ∈ simplexCarrier N₂ (dTriFinset τ) :=
        hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 α β γ hα hβ hγ hsum
      exact ⟨z, ⟨dTriFinset τ, List.mem_map_of_mem hτ_mem, hz_sim⟩,
        (hPsi_bary T hT τ rfl α β γ hα hβ hγ hsum).symm⟩
  have hClause5 : ∀ v : Fin N₁, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 := by
    intro v
    obtain ⟨T, hT, q, hq_v, hq_half, hΨq⟩ := hΨ_verts v
    have hq_wrap : (fc1tqWrapPt q).1 = q := by
      obtain ⟨h1, _, h3, _⟩ := hq_half
      have hx : fc1tqWrapCoord q.1 = (q.1, 0) := by
        dsimp [fc1tqWrapCoord]; split_ifs with h
        · linarith
        · rfl
      have hy : fc1tqWrapCoord q.2 = (q.2, 0) := by
        dsimp [fc1tqWrapCoord]; split_ifs with h
        · linarith
        · rfl
      dsimp [fc1tqWrapPt]; rw [hx, hy]
    let τ := fc1tqTriOfMem mTris T hT
    obtain ⟨hp1, hp2, hp3⟩ := hPFund_tri T hT
    have hEx : ∃ u : Fin N₂, pFund u = q := by
      rcases hq_v with rfl | rfl | rfl
      · exact ⟨τ.1, hp1.trans hq_wrap⟩
      · exact ⟨τ.2.1, hp2.trans hq_wrap⟩
      · exact ⟨τ.2.2, hp3.trans hq_wrap⟩
    obtain ⟨u₀, hu₀_p⟩ := hEx
    refine ⟨u₀, ?_, ?_⟩
    · dsimp only
      rw [hIota_single, hu₀_p, hΨq]
    · intro u' hu'
      rw [hIota_single] at hu'
      have hΨ_eq : Ψ (pFund u') = Ψ (pFund u₀) := by rw [hu', hu₀_p, hΨq]
      exact hPFund_inj (hΨ_inj (hPFund_mem u') (hPFund_mem u₀) hΨ_eq)
  have hClause6 : ∀ τ ∈ tris₂, ∃ σ ∈ tris_ori,
      (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨⟨T, hT⟩, _, rfl⟩
    obtain ⟨_, σ, hσ_in, hverts_σ, hdet_σ⟩ := hΨ_aff T hT
    obtain ⟨hi0, hi1, hi2⟩ := hIota_tri T hT
    refine ⟨σ, hσ_in, ?_, ?_⟩
    · intro u hu
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [hi0]; exact hverts_σ T.1 (Or.inl rfl)
      · rw [hi1]; exact hverts_σ T.2.1 (Or.inr (Or.inl rfl))
      · rw [hi2]; exact hverts_σ T.2.2 (Or.inr (Or.inr rfl))
    · dsimp only
      rw [hi0, hi1, hi2]
      exact hdet_σ
  have hClause3 : Set.InjOn ι_surf (surf2Carrier N₂ F₂_std) := by
    intro z₁ hz₁ z₂ hz₂ hIota_eq
    rcases hz₁ with ⟨f₁, hf₁_mem, hz₁_sim⟩
    rcases hz₂ with ⟨f₂, hf₂_mem, hz₂_sim⟩
    rcases List.mem_map.mp hf₁_mem with ⟨τ₁, hτ₁_mem, rfl⟩
    rcases List.mem_map.mp hf₂_mem with ⟨τ₂, hτ₂_mem, rfl⟩
    obtain ⟨hd1_01, hd1_12, hd1_20⟩ := hTau_dist τ₁ hτ₁_mem
    obtain ⟨hd2_01, hd2_12, hd2_20⟩ := hTau_dist τ₂ hτ₂_mem
    rcases List.mem_map.mp hτ₁_mem with ⟨⟨T₁, hT₁⟩, _, hτ₁_eq⟩
    rcases List.mem_map.mp hτ₂_mem with ⟨⟨T₂, hT₂⟩, _, hτ₂_eq⟩
    dsimp only at hτ₁_eq hτ₂_eq
    obtain ⟨hα₁, hβ₁, hγ₁, hsum₁, hz₁_eq⟩ :=
      (hSimplex3_decomp τ₁.1 τ₁.2.1 τ₁.2.2 hd1_01 hd1_12 hd1_20 z₁).mp hz₁_sim
    obtain ⟨hα₂, hβ₂, hγ₂, hsum₂, hz₂_eq⟩ :=
      (hSimplex3_decomp τ₂.1 τ₂.2.1 τ₂.2.2 hd2_01 hd2_12 hd2_20 z₂).mp hz₂_sim
    set α₁ := z₁ τ₁.1; set β₁ := z₁ τ₁.2.1; set γ₁ := z₁ τ₁.2.2
    set α₂ := z₂ τ₂.1; set β₂ := z₂ τ₂.2.1; set γ₂ := z₂ τ₂.2.2
    let p₁ := α₁ • T₁.1 + β₁ • T₁.2.1 + γ₁ • T₁.2.2
    let p₂ := α₂ • T₂.1 + β₂ • T₂.2.1 + γ₂ • T₂.2.2
    have hp₁_sq : p₁ ∈ closedSquare2 (1 / 2) :=
      hTriHull_sq T₁ hT₁ ((hTriHull_bary T₁ p₁).mpr ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩)
    have hp₂_sq : p₂ ∈ closedSquare2 (1 / 2) :=
      hTriHull_sq T₂ hT₂ ((hTriHull_bary T₂ p₂).mpr ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩)
    have hΨ_p₁ : Ψ p₁ = ι_surf z₁ := by
      have h := hPsi_bary T₁ hT₁ τ₁ hτ₁_eq α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁
      rwa [← hz₁_eq] at h
    have hΨ_p₂ : Ψ p₂ = ι_surf z₂ := by
      have h := hPsi_bary T₂ hT₂ τ₂ hτ₂_eq α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂
      rwa [← hz₂_eq] at h
    obtain ⟨hw₁_mem, hw₁_add, hw₁_Ψ⟩ := hWrapPt p₁ hp₁_sq
    obtain ⟨hw₂_mem, hw₂_add, hw₂_Ψ⟩ := hWrapPt p₂ hp₂_sq
    have hp_tilde_eq : (fc1tqWrapPt p₁).1 = (fc1tqWrapPt p₂).1 :=
      hΨ_inj hw₁_mem hw₂_mem (by rw [hw₁_Ψ, hw₂_Ψ, hΨ_p₁, hΨ_p₂, hIota_eq])
    let p_tilde := (fc1tqWrapPt p₁).1
    let k₁ := (fc1tqWrapPt p₁).2
    let k₂ := (fc1tqWrapPt p₂).2
    let m₁ : ℤ × ℤ := ((fc1tqWrapPt T₁.1).2.1 - k₁.1, (fc1tqWrapPt T₁.1).2.2 - k₁.2)
    let m₂ : ℤ × ℤ := ((fc1tqWrapPt T₂.1).2.1 - k₂.1, (fc1tqWrapPt T₂.1).2.2 - k₂.2)
    let L₁ := fc1tLiftTri2D pFund sh₁ sh₂ τ₁ m₁
    let L₂ := fc1tLiftTri2D pFund sh₁ sh₂ τ₂ m₂
    have hL₁_shift : L₁ = fc1tqShiftTri T₁ (-k₁.1, -k₁.2) := by
      dsimp [L₁]; rw [← hτ₁_eq, hLift_eq T₁ hT₁ m₁]
      congr 1; exact Prod.ext (by dsimp [m₁]; omega) (by dsimp [m₁]; omega)
    have hL₂_shift : L₂ = fc1tqShiftTri T₂ (-k₂.1, -k₂.2) := by
      dsimp [L₂]; rw [← hτ₂_eq, hLift_eq T₂ hT₂ m₂]
      congr 1; exact Prod.ext (by dsimp [m₂]; omega) (by dsimp [m₂]; omega)
    have hp_tilde_L₁ : p_tilde = α₁ • L₁.1 + β₁ • L₁.2.1 + γ₁ • L₁.2.2 := by
      have hp1_eq : fc1tAddZ2 p_tilde k₁ = p₁ := hw₁_add
      have h1 := congrArg Prod.fst hp1_eq
      have h2 := congrArg Prod.snd hp1_eq
      rw [hL₁_shift]
      dsimp [p₁, fc1tqShiftTri, fc1tAddZ2] at h1 h2 ⊢
      refine Prod.ext ?_ ?_
      · push_cast
        have hk : (α₁ + β₁ + γ₁) * (k₁.1 : ℝ) = (k₁.1 : ℝ) := by rw [hsum₁, one_mul]
        have hexp : α₁ * (T₁.1.1 - (k₁.1 : ℝ)) + β₁ * (T₁.2.1.1 - (k₁.1 : ℝ)) + γ₁ * (T₁.2.2.1 - (k₁.1 : ℝ)) =
            (α₁ * T₁.1.1 + β₁ * T₁.2.1.1 + γ₁ * T₁.2.2.1) - (α₁ + β₁ + γ₁) * (k₁.1 : ℝ) := by ring
        linarith
      · push_cast
        have hk : (α₁ + β₁ + γ₁) * (k₁.2 : ℝ) = (k₁.2 : ℝ) := by rw [hsum₁, one_mul]
        have hexp : α₁ * (T₁.1.2 - (k₁.2 : ℝ)) + β₁ * (T₁.2.1.2 - (k₁.2 : ℝ)) + γ₁ * (T₁.2.2.2 - (k₁.2 : ℝ)) =
            (α₁ * T₁.1.2 + β₁ * T₁.2.1.2 + γ₁ * T₁.2.2.2) - (α₁ + β₁ + γ₁) * (k₁.2 : ℝ) := by ring
        linarith
    have hp_tilde_L₂ : p_tilde = α₂ • L₂.1 + β₂ • L₂.2.1 + γ₂ • L₂.2.2 := by
      have hp2_eq : fc1tAddZ2 p_tilde k₂ = p₂ := by
        dsimp [p_tilde]; rw [hp_tilde_eq]; exact hw₂_add
      have h1 := congrArg Prod.fst hp2_eq
      have h2 := congrArg Prod.snd hp2_eq
      rw [hL₂_shift]
      dsimp [p₂, fc1tqShiftTri, fc1tAddZ2] at h1 h2 ⊢
      refine Prod.ext ?_ ?_
      · push_cast
        have hk : (α₂ + β₂ + γ₂) * (k₂.1 : ℝ) = (k₂.1 : ℝ) := by rw [hsum₂, one_mul]
        have hexp : α₂ * (T₂.1.1 - (k₂.1 : ℝ)) + β₂ * (T₂.2.1.1 - (k₂.1 : ℝ)) + γ₂ * (T₂.2.2.1 - (k₂.1 : ℝ)) =
            (α₂ * T₂.1.1 + β₂ * T₂.2.1.1 + γ₂ * T₂.2.2.1) - (α₂ + β₂ + γ₂) * (k₂.1 : ℝ) := by ring
        linarith
      · push_cast
        have hk : (α₂ + β₂ + γ₂) * (k₂.2 : ℝ) = (k₂.2 : ℝ) := by rw [hsum₂, one_mul]
        have hexp : α₂ * (T₂.1.2 - (k₂.2 : ℝ)) + β₂ * (T₂.2.1.2 - (k₂.2 : ℝ)) + γ₂ * (T₂.2.2.2 - (k₂.2 : ℝ)) =
            (α₂ * T₂.1.2 + β₂ * T₂.2.1.2 + γ₂ * T₂.2.2.2) - (α₂ + β₂ + γ₂) * (k₂.2 : ℝ) := by ring
        linarith
    have hdet_L₁ : 0 < det2D (L₁.2.1 - L₁.1) (L₁.2.2 - L₁.1) := by
      have heq : det2D (L₁.2.1 - L₁.1) (L₁.2.2 - L₁.1) = det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) := by
        rw [hL₁_shift]; dsimp [fc1tqShiftTri, fc1tAddZ2, det2D]; ring
      rw [heq]; exact (hM_geom T₁ hT₁).2.2.2.2.2.2
    have hdet_L₂ : 0 < det2D (L₂.2.1 - L₂.1) (L₂.2.2 - L₂.1) := by
      have heq : det2D (L₂.2.1 - L₂.1) (L₂.2.2 - L₂.1) = det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) := by
        rw [hL₂_shift]; dsimp [fc1tqShiftTri, fc1tAddZ2, det2D]; ring
      rw [heq]; exact (hM_geom T₂ hT₂).2.2.2.2.2.2
    let S := tri2Verts L₁ ∩ tri2Verts L₂
    have hp_tilde_S : p_tilde ∈ convexHull ℝ S := by
      rw [← (hConf τ₁ hτ₁_mem m₁ τ₂ hτ₂_mem m₂).2]
      exact ⟨(hTriHull_bary L₁ p_tilde).mpr ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp_tilde_L₁⟩,
             (hTriHull_bary L₂ p_tilde).mpr ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp_tilde_L₂⟩⟩
    have hSupp₁ : (L₁.1 ∉ S → α₁ = 0) ∧ (L₁.2.1 ∉ S → β₁ = 0) ∧ (L₁.2.2 ∉ S → γ₁ = 0) := by
      let C_S : Set (ℝ × ℝ) :=
        {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
          (L₁.1 ∉ S → a = 0) ∧ (L₁.2.1 ∉ S → b = 0) ∧ (L₁.2.2 ∉ S → c = 0) ∧
          x = a • L₁.1 + b • L₁.2.1 + c • L₁.2.2}
      have hSubC : S ⊆ C_S := by
        intro q hq
        rcases hq.1 with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            fun h => absurd hq h, fun _ => rfl, fun _ => rfl, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            fun _ => rfl, fun h => absurd hq h, fun _ => rfl, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
            fun _ => rfl, fun _ => rfl, fun h => absurd hq h, by simp⟩
      have hConvC : Convex ℝ C_S := by
        rintro x ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, h0₁, h1₁, h2₁, rfl⟩
               y ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, h0₂, h1₂, h2₂, rfl⟩ t₁ t₂ ht₁ ht₂ hts
        refine ⟨t₁ * a₁ + t₂ * a₂, t₁ * b₁ + t₂ * b₂, t₁ * c₁ + t₂ * c₂,
          by positivity, by positivity, by positivity, by nlinarith,
          fun h => by rw [h0₁ h, h0₂ h]; ring,
          fun h => by rw [h1₁ h, h1₂ h]; ring,
          fun h => by rw [h2₁ h, h2₂ h]; ring, ?_⟩
        ext <;> dsimp <;> ring
      obtain ⟨a, b, c, _, _, _, hs_abc, ha0, hb0, hc0, hp_abc⟩ :=
        convexHull_min hSubC hConvC hp_tilde_S
      obtain ⟨rfl, rfl, rfl⟩ :=
        hBaryUniq L₁.1 L₁.2.1 L₁.2.2 hdet_L₁ α₁ β₁ γ₁ a b c hsum₁ hs_abc
          (hp_tilde_L₁.symm.trans hp_abc)
      exact ⟨ha0, hb0, hc0⟩
    have hL₂_dist : L₂.1 ≠ L₂.2.1 ∧ L₂.2.1 ≠ L₂.2.2 ∧ L₂.2.2 ≠ L₂.1 := by
      refine ⟨fun h => hd2_01 (hLattice_inj _ _ _ _ h).1,
              fun h => hd2_12 (hLattice_inj _ _ _ _ h).1,
              fun h => hd2_20 (hLattice_inj _ _ _ _ h).1⟩
    let w_pt (q : ℝ × ℝ) : ℝ :=
      (if q = L₁.1 then α₁ else 0) +
      (if q = L₁.2.1 then β₁ else 0) +
      (if q = L₁.2.2 then γ₁ else 0)
    have hSlotContrib : ∀ (Q : ℝ × ℝ) (wt : ℝ),
        Q ∈ tri2Verts L₁ → (Q ∉ S → wt = 0) →
        ((if L₂.1 = Q then wt else 0) + (if L₂.2.1 = Q then wt else 0) +
          (if L₂.2.2 = Q then wt else 0) = wt) ∧
        ((if L₂.1 = Q then wt else 0) • L₂.1 + (if L₂.2.1 = Q then wt else 0) • L₂.2.1 +
          (if L₂.2.2 = Q then wt else 0) • L₂.2.2 = wt • Q) := by
      intro Q wt hQ_L₁ hwt0
      obtain ⟨hne01, hne12, hne20⟩ := hL₂_dist
      by_cases hQ_L₂ : Q ∈ tri2Verts L₂
      · rcases hQ_L₂ with rfl | rfl | rfl
        · simp [hne01.symm, hne20]
        · simp [hne01, hne12.symm]
        · simp [hne20.symm, hne12]
      · have hwt_eq0 : wt = 0 := hwt0 (fun hS => hQ_L₂ hS.2)
        subst hwt_eq0; simp
    obtain ⟨hc1_s, hc1_v⟩ := hSlotContrib L₁.1 α₁ (Or.inl rfl) hSupp₁.1
    obtain ⟨hc2_s, hc2_v⟩ := hSlotContrib L₁.2.1 β₁ (Or.inr (Or.inl rfl)) hSupp₁.2.1
    obtain ⟨hc3_s, hc3_v⟩ := hSlotContrib L₁.2.2 γ₁ (Or.inr (Or.inr rfl)) hSupp₁.2.2
    have hw_sum : w_pt L₂.1 + w_pt L₂.2.1 + w_pt L₂.2.2 = 1 := by
      dsimp [w_pt]; linarith
    have hw_vec : w_pt L₂.1 • L₂.1 + w_pt L₂.2.1 • L₂.2.1 + w_pt L₂.2.2 • L₂.2.2 = p_tilde := by
      have heq : w_pt L₂.1 • L₂.1 + w_pt L₂.2.1 • L₂.2.1 + w_pt L₂.2.2 • L₂.2.2 =
          α₁ • L₁.1 + β₁ • L₁.2.1 + γ₁ • L₁.2.2 := by
        dsimp [w_pt]
        have h1x := congrArg Prod.fst hc1_v; have h1y := congrArg Prod.snd hc1_v
        have h2x := congrArg Prod.fst hc2_v; have h2y := congrArg Prod.snd hc2_v
        have h3x := congrArg Prod.fst hc3_v; have h3y := congrArg Prod.snd hc3_v
        dsimp at h1x h1y h2x h2y h3x h3y
        refine Prod.ext ?_ ?_ <;> (dsimp; linarith)
      exact heq.trans hp_tilde_L₁.symm
    obtain ⟨hw_α₂, hw_β₂, hw_γ₂⟩ :=
      hBaryUniq L₂.1 L₂.2.1 L₂.2.2 hdet_L₂ (w_pt L₂.1) (w_pt L₂.2.1) (w_pt L₂.2.2)
        α₂ β₂ γ₂ hw_sum hsum₂ (hw_vec.trans hp_tilde_L₂)
    have hSlotMatch : ∀ (u_slot : Fin N₂) (k_slot : ℤ × ℤ),
        let Q_slot := fc1tAddZ2 (pFund u_slot) k_slot
        Q_slot ∈ tri2Verts L₂ →
        (∀ q ∈ tri2Verts L₂, q ≠ Q_slot → ∀ k', q ≠ fc1tAddZ2 (pFund u_slot) k') →
        w_pt Q_slot = z₁ u_slot := by
      intro u_slot k_slot Q_slot hQ_in hOther
      have hterm1 : (if Q_slot = L₁.1 then α₁ else 0) = if u_slot = τ₁.1 then α₁ else 0 := by
        by_cases hu : u_slot = τ₁.1
        · subst hu; simp only [↓reduceIte]
          by_cases hα0 : α₁ = 0
          · simp [hα0]
          · have hS1 : L₁.1 ∈ S := by by_contra hn; exact hα0 (hSupp₁.1 hn)
            have hEqQ : Q_slot = L₁.1 := by
              by_contra hne
              exact hOther L₁.1 hS1.2 (Ne.symm hne) m₁ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.1 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      have hterm2 : (if Q_slot = L₁.2.1 then β₁ else 0) = if u_slot = τ₁.2.1 then β₁ else 0 := by
        by_cases hu : u_slot = τ₁.2.1
        · subst hu; simp only [↓reduceIte]
          by_cases hβ0 : β₁ = 0
          · simp [hβ0]
          · have hS2 : L₁.2.1 ∈ S := by by_contra hn; exact hβ0 (hSupp₁.2.1 hn)
            have hEqQ : Q_slot = L₁.2.1 := by
              by_contra hne
              exact hOther L₁.2.1 hS2.2 (Ne.symm hne) _ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.2.1 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      have hterm3 : (if Q_slot = L₁.2.2 then γ₁ else 0) = if u_slot = τ₁.2.2 then γ₁ else 0 := by
        by_cases hu : u_slot = τ₁.2.2
        · subst hu; simp only [↓reduceIte]
          by_cases hγ0 : γ₁ = 0
          · simp [hγ0]
          · have hS3 : L₁.2.2 ∈ S := by by_contra hn; exact hγ0 (hSupp₁.2.2 hn)
            have hEqQ : Q_slot = L₁.2.2 := by
              by_contra hne
              exact hOther L₁.2.2 hS3.2 (Ne.symm hne) _ rfl
            simp only [hEqQ, ↓reduceIte]
        · have hneQ : Q_slot ≠ L₁.2.2 := fun hEq => hu (hLattice_inj _ _ _ _ hEq).1
          simp only [hu, hneQ, ↓reduceIte]
      dsimp [w_pt]
      rw [hterm1, hterm2, hterm3, hz₁_eq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    ext u
    by_cases hu0 : u = τ₂.1
    · subst hu0
      have hz2_u : z₂ τ₂.1 = α₂ := rfl
      rw [hz2_u, ← hw_α₂]
      symm
      refine hSlotMatch τ₂.1 m₂ (Or.inl rfl) ?_
      intro q hq hne k' hqk
      rcases hq with h0 | h1 | h2
      · exact hne h0
      · exact hd2_01.symm (hLattice_inj _ _ _ _ (h1.symm.trans hqk)).1
      · exact hd2_20 (hLattice_inj _ _ _ _ (h2.symm.trans hqk)).1
    · by_cases hu1 : u = τ₂.2.1
      · subst hu1
        have hz2_u : z₂ τ₂.2.1 = β₂ := rfl
        rw [hz2_u, ← hw_β₂]
        symm
        refine hSlotMatch τ₂.2.1 ((sh₁ τ₂).1 + m₂.1, (sh₁ τ₂).2 + m₂.2) (Or.inr (Or.inl rfl)) ?_
        intro q hq hne k' hqk
        rcases hq with h0 | h1 | h2
        · exact hd2_01 (hLattice_inj _ _ _ _ (h0.symm.trans hqk)).1
        · exact hne h1
        · exact hd2_12.symm (hLattice_inj _ _ _ _ (h2.symm.trans hqk)).1
      · by_cases hu2 : u = τ₂.2.2
        · subst hu2
          have hz2_u : z₂ τ₂.2.2 = γ₂ := rfl
          rw [hz2_u, ← hw_γ₂]
          symm
          refine hSlotMatch τ₂.2.2 ((sh₂ τ₂).1 + m₂.1, (sh₂ τ₂).2 + m₂.2) (Or.inr (Or.inr rfl)) ?_
          intro q hq hne k' hqk
          rcases hq with h0 | h1 | h2
          · exact hd2_20.symm (hLattice_inj _ _ _ _ (h0.symm.trans hqk)).1
          · exact hd2_12 (hLattice_inj _ _ _ _ (h1.symm.trans hqk)).1
          · exact hne h2
        · have hz2_u : z₂ u = 0 :=
            hz₂_sim.2.2 u (by simp [dTriFinset, hu0, hu1, hu2])
          rw [hz2_u]
          have hNotLiftL₂ : ∀ k', fc1tAddZ2 (pFund u) k' ∉ tri2Verts L₂ := by
            rintro k' (h0 | h1 | h2)
            · exact hu0 (hLattice_inj _ _ _ _ h0).1
            · exact hu1 (hLattice_inj _ _ _ _ h1).1
            · exact hu2 (hLattice_inj _ _ _ _ h2).1
          by_cases h1 : u = τ₁.1
          · subst h1
            exact hSupp₁.1 (fun hS => hNotLiftL₂ m₁ hS.2)
          · by_cases h2 : u = τ₁.2.1
            · subst h2
              exact hSupp₁.2.1 (fun hS => hNotLiftL₂ _ hS.2)
            · by_cases h3 : u = τ₁.2.2
              · subst h3
                exact hSupp₁.2.2 (fun hS => hNotLiftL₂ _ hS.2)
              · exact hz₁_sim.2.2 u (by simp [dTriFinset, h1, h2, h3])
  have hClause7 : ∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
      ∃ ch : List (Fin N₂),
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
          (u₀, u₁) ∈ combDirEdges tris₂) ∧
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ F₂_std,
          (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
    intro a b hab_edge
    rcases List.mem_flatMap.mp hab_edge with ⟨σ₀, hσ₀_in, he_σ₀⟩
    obtain ⟨hs01, hs12, hs20⟩ := hOri₁.2.2.2.1 σ₀ hσ₀_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_σ₀
    have hExC : ∃ c : Fin N₁, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        dTriFinset σ₀ = {a, b, c} ∧
        (σ₀ = (a, b, c) ∨ σ₀ = (c, a, b) ∨ σ₀ = (b, c, a)) := by
      rcases σ₀ with ⟨x, y, z⟩
      rcases he_σ₀ with h1 | h2 | h3
      · cases h1
        exact ⟨z, hs01, hs12, hs20, rfl, Or.inl rfl⟩
      · cases h2
        refine ⟨x, hs12, hs20, hs01, ?_, Or.inr (Or.inl rfl)⟩
        ext w; simp [dTriFinset]; tauto
      · cases h3
        refine ⟨y, hs20, hs01, hs12, ?_, Or.inr (Or.inr rfl)⟩
        ext w; simp [dTriFinset]; tauto
    obtain ⟨c, hab_ne, hbc_ne, hca_ne, hdσ₀_eq, hσ₀_cyc⟩ := hExC
    have hDetCyclic : ∀ p0 p1 p2 : Fin N₁ → ℝ,
        p0 ∈ simplexCarrier N₁ (dTriFinset σ₀) →
        p1 ∈ simplexCarrier N₁ (dTriFinset σ₀) →
        p2 ∈ simplexCarrier N₁ (dTriFinset σ₀) →
        det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
              (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) =
        det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
      intro p0 p1 p2 hp0 hp1 hp2
      rw [hdσ₀_eq] at hp0 hp1 hp2
      have h0s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p0).mp hp0).2.2.2.1
      have h1s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p1).mp hp1).2.2.2.1
      have h2s := ((hSimplex3_decomp a b c hab_ne hbc_ne hca_ne p2).mp hp2).2.2.2.1
      have hd1a : p1 a - p0 a = -((p1 b - p0 b) + (p1 c - p0 c)) := by linarith
      have hd2a : p2 a - p0 a = -((p2 b - p0 b) + (p2 c - p0 c)) := by linarith
      rcases hσ₀_cyc with rfl | rfl | rfl
      · rfl
      · dsimp [det2D]; rw [hd1a, hd2a]; ring
      · dsimp [det2D]; rw [hd1a, hd2a]; ring
    have hSimplex2_decomp : ∀ y : Fin N₁ → ℝ,
        y ∈ simplexCarrier N₁ {a, b} ↔
        0 ≤ y b ∧ y b ≤ 1 ∧ y = (1 - y b) • Pi.single a 1 + y b • Pi.single b 1 := by
      intro y
      constructor
      · rintro ⟨hnn, hsum, hzero⟩
        have hsub : ∑ i : Fin N₁, y i = ∑ i ∈ ({a, b} : Finset (Fin N₁)), y i :=
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)).symm
        rw [hsub, Finset.sum_insert (by simp [hab_ne]), Finset.sum_singleton] at hsum
        have hya : y a = 1 - y b := by linarith
        refine ⟨hnn b, by linarith [hnn a], ?_⟩
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hia : i = a
        · subst hia; simp [hab_ne, hya]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · rw [hzero i (by simp [hia, hib])]; simp [hia, hib]
      · rintro ⟨hb0, hb1, hy_eq⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i; rw [hy_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hia : i = a
          · subst hia; simp [hab_ne]; linarith
          · by_cases hib : i = b
            · subst hib; simp [hia, hb0]
            · simp [hia, hib]
        · have hzero : ∀ i : Fin N₁, i ∉ ({a, b} : Finset (Fin N₁)) → y i = 0 := by
            intro i hi; rw [hy_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi),
              Finset.sum_insert (by simp [hab_ne]), Finset.sum_singleton]
          have hya : y a = 1 - y b := by
            conv_lhs => rw [hy_eq]; simp [hab_ne]
          linarith
        · intro i hi; rw [hy_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
    let t_val (u : Fin N₂) : ℝ := ι_surf (Pi.single u 1) b
    obtain ⟨V_ab, hVab_iff⟩ : ∃ V_ab : Finset (Fin N₂),
        ∀ u : Fin N₂, u ∈ V_ab ↔ ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b} :=
      ⟨Finset.univ.filter (fun u => decide (ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b})),
       fun u => by simp⟩
    have ht_inj_on_Vab : ∀ u₁ ∈ V_ab, ∀ u₂ ∈ V_ab, t_val u₁ = t_val u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ ht_eq
      obtain ⟨_, _, hy₁⟩ := (hSimplex2_decomp _).mp ((hVab_iff u₁).mp hu₁)
      obtain ⟨_, _, hy₂⟩ := (hSimplex2_decomp _).mp ((hVab_iff u₂).mp hu₂)
      have hIota_eq : ι_surf (Pi.single u₁ 1) = ι_surf (Pi.single u₂ 1) := by
        rw [hy₁, hy₂]; dsimp [t_val] at ht_eq; rw [ht_eq]
      have hSingle_eq := hClause3 (hSingle_mem_carrier2 u₁) (hSingle_mem_carrier2 u₂) hIota_eq
      by_contra hne
      have h1 := congrFun hSingle_eq u₁
      simp [hne] at h1
    let rel_b (u v : Fin N₂) : Prop := t_val u < t_val v ∨ (t_val u = t_val v ∧ u ≤ v)
    obtain ⟨ch, hch_nodup, hch_mem, hch_pw⟩ :
        ∃ ch : List (Fin N₂), ch.Nodup ∧ (∀ u : Fin N₂, u ∈ ch ↔ u ∈ V_ab) ∧ ch.Pairwise rel_b := by
      let instDec : DecidableRel rel_b := Classical.decRel rel_b
      have hTrans : IsTrans (Fin N₂) rel_b := ⟨by
        rintro u v w (huv | ⟨huv_eq, huv_le⟩) (hvw | ⟨hvw_eq, hvw_le⟩)
        · exact Or.inl (lt_trans huv hvw)
        · exact Or.inl (hvw_eq ▸ huv)
        · exact Or.inl (huv_eq.symm ▸ hvw)
        · exact Or.inr ⟨huv_eq.trans hvw_eq, le_trans huv_le hvw_le⟩⟩
      have hAntisymm : Std.Antisymm rel_b := ⟨by
        rintro u v (huv | ⟨huv_eq, huv_le⟩) (hvu | ⟨_, hvu_le⟩)
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
        · exact le_antisymm huv_le hvu_le⟩
      have hTotal : Std.Total rel_b := ⟨by
        intro u v
        rcases lt_trichotomy (t_val u) (t_val v) with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · rcases le_total u v with hle | hge
          · exact Or.inl (Or.inr ⟨heq, hle⟩)
          · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
        · exact Or.inr (Or.inl hgt)⟩
      exact ⟨@Finset.sort _ V_ab rel_b instDec hTrans hAntisymm hTotal,
             @Finset.sort_nodup _ V_ab rel_b instDec hTrans hAntisymm hTotal,
             fun u => @Finset.mem_sort _ V_ab rel_b instDec hTrans hAntisymm hTotal u,
             @Finset.pairwise_sort _ V_ab rel_b instDec hTrans hAntisymm hTotal⟩
    have hch_strict_mono : ∀ i j : ℕ, (hi : i < ch.length) → (hj : j < ch.length) →
        i < j → t_val (ch[i]'hi) < t_val (ch[j]'hj) := by
      intro i j hi hj hij
      have hrel := List.pairwise_iff_getElem.mp hch_pw i j hi hj hij
      rcases hrel with hlt | ⟨heq_t, _⟩
      · exact hlt
      · exfalso
        have hu_in : ch[i]'hi ∈ V_ab := (hch_mem _).mp (List.getElem_mem hi)
        have hv_in : ch[j]'hj ∈ V_ab := (hch_mem _).mp (List.getElem_mem hj)
        have heq_u := ht_inj_on_Vab _ hu_in _ hv_in heq_t
        have hinj := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq_u
        exact (ne_of_lt hij) (congrArg Fin.val hinj)
    obtain ⟨u_a, hu_a_eq, _⟩ := hClause5 a
    obtain ⟨u_b, hu_b_eq, _⟩ := hClause5 b
    have hua_Vab : u_a ∈ V_ab := by
      rw [hVab_iff, hu_a_eq, hSimplex2_decomp]
      exact ⟨by simp [hab_ne.symm], by simp [hab_ne.symm], by simp [hab_ne.symm]⟩
    have hub_Vab : u_b ∈ V_ab := by
      rw [hVab_iff, hu_b_eq, hSimplex2_decomp]
      exact ⟨by simp, by simp, by simp⟩
    have hta_0 : t_val u_a = 0 := by dsimp [t_val]; rw [hu_a_eq]; simp [hab_ne.symm]
    have htb_1 : t_val u_b = 1 := by dsimp [t_val]; rw [hu_b_eq]; simp
    have huab_ne : u_a ≠ u_b := fun h => by have := h ▸ hta_0; linarith
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ((hch_mem u_a).mpr hua_Vab)
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem ((hch_mem u_b).mpr hub_Vab)
    have hch_len_ge2 : 2 ≤ ch.length := by
      have hne_idx : ia ≠ ib := fun h => by
        subst h; exact huab_ne (hia_eq.symm.trans hib_eq)
      omega
    have hia_0 : ia = 0 := by
      by_contra hne0
      have h0_lt : 0 < ia := Nat.pos_of_ne_zero hne0
      have hlt := hch_strict_mono 0 ia (by omega) hia_lt h0_lt
      rw [hia_eq, hta_0] at hlt
      have h0_in : ch[0]'(by omega) ∈ V_ab := (hch_mem _).mp (List.getElem_mem _)
      have hnn := ((hSimplex2_decomp _).mp ((hVab_iff _).mp h0_in)).1
      dsimp [t_val] at hlt; linarith
    have hib_last : ib = ch.length - 1 := by
      by_contra hneL
      have hlt_L : ib < ch.length - 1 := by omega
      have hlt := hch_strict_mono ib (ch.length - 1) hib_lt (by omega) hlt_L
      rw [hib_eq, htb_1] at hlt
      have hL_in : ch[ch.length - 1]'(by omega) ∈ V_ab := (hch_mem _).mp (List.getElem_mem _)
      have hle1 := ((hSimplex2_decomp _).mp ((hVab_iff _).mp hL_in)).2.1
      dsimp [t_val] at hlt; linarith
    have hZeroChord : ∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} := by
      intro e he hSub_ab
      obtain ⟨_, hcard2, f, hf_mem, he_sub_f⟩ := Finset.mem_filter.mp he
      obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hu_ch : u ∈ ch := (hch_mem u).mpr ((hVab_iff u).mpr (hSub_ab u (by simp)))
      have hv_ch : v ∈ ch := (hch_mem v).mpr ((hVab_iff v).mpr (hSub_ab v (by simp)))
      obtain ⟨ru, hru, hru_eq⟩ := List.getElem_of_mem hu_ch
      obtain ⟨rv, hrv, hrv_eq⟩ := List.getElem_of_mem hv_ch
      have hruv_ne : ru ≠ rv := fun h => huv_ne (by subst h; exact hru_eq.symm.trans hrv_eq)
      have hConsecPair : ∀ (i j : ℕ) (hi : i < ch.length) (hj : j < ch.length),
          i < j → ({ch[i]'hi, ch[j]'hj} : Finset (Fin N₂)) ⊆ f → j = i + 1 := by
        intro i j hi hj hij hpair_f
        by_contra hgap
        have hi1_lt_j : i + 1 < j := by omega
        have hi1_len : i + 1 < ch.length := by omega
        let w_mid := ch[i + 1]'hi1_len
        have ht_lo : t_val (ch[i]'hi) < t_val w_mid := hch_strict_mono i (i + 1) hi hi1_len (by omega)
        have ht_hi : t_val w_mid < t_val (ch[j]'hj) := hch_strict_mono (i + 1) j hi1_len hj hi1_lt_j
        let denom := t_val (ch[j]'hj) - t_val (ch[i]'hi)
        have hden_pos : 0 < denom := by dsimp [denom]; linarith
        let θ : ℝ := (t_val w_mid - t_val (ch[i]'hi)) / denom
        have hθ0 : 0 < θ := div_pos (by linarith) hden_pos
        have hθ1 : θ < 1 := (div_lt_one hden_pos).mpr (by dsimp [denom]; linarith)
        let z₁ : Fin N₂ → ℝ := Pi.single w_mid 1
        let z₂ : Fin N₂ → ℝ := (1 - θ) • Pi.single (ch[i]'hi) 1 + θ • Pi.single (ch[j]'hj) 1
        have hz₁_car : z₁ ∈ surf2Carrier N₂ F₂_std := hSingle_mem_carrier2 w_mid
        have hz₂_car : z₂ ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨f, hf_mem, ?_⟩
          have hi_f : ch[i]'hi ∈ f := hpair_f (by simp)
          have hj_f : ch[j]'hj ∈ f := hpair_f (by simp)
          have hij_u_ne : ch[i]'hi ≠ ch[j]'hj := fun h => by
            have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
            exact (ne_of_lt hij) (congrArg Fin.val this)
          refine ⟨?_, ?_, ?_⟩
          · intro x; dsimp [z₂]
            by_cases hx1 : x = ch[i]'hi
            · subst hx1; simp [hij_u_ne]; linarith
            · by_cases hx2 : x = ch[j]'hj
              · subst hx2; simp [hx1]; linarith
              · simp [hx1, hx2]
          · have hzero : ∀ x : Fin N₂, x ∉ ({ch[i]'hi, ch[j]'hj} : Finset (Fin N₂)) → z₂ x = 0 := by
              intro x hx; dsimp [z₂]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [hx.1, hx.2]
            rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hzero x hx),
                Finset.sum_insert (by simp [hij_u_ne]), Finset.sum_singleton]
            dsimp [z₂]; simp [hij_u_ne, hij_u_ne.symm]
          · intro x hx; dsimp [z₂]
            have hx1 : x ≠ ch[i]'hi := fun h => hx (h ▸ hi_f)
            have hx2 : x ≠ ch[j]'hj := fun h => hx (h ▸ hj_f)
            simp [hx1, hx2]
        have hIota_z12 : ι_surf z₁ = ι_surf z₂ := by
          have hw_ab := (hVab_iff w_mid).mp ((hch_mem w_mid).mp (List.getElem_mem hi1_len))
          have hi_ab := (hVab_iff _).mp ((hch_mem _).mp (List.getElem_mem hi))
          have hj_ab := (hVab_iff _).mp ((hch_mem _).mp (List.getElem_mem hj))
          obtain ⟨_, _, hyw⟩ := (hSimplex2_decomp _).mp hw_ab
          obtain ⟨_, _, hyi⟩ := (hSimplex2_decomp _).mp hi_ab
          obtain ⟨_, _, hyj⟩ := (hSimplex2_decomp _).mp hj_ab
          dsimp [z₁, z₂]
          rw [map_add, map_smul, map_smul, hyw, hyi, hyj]
          have hcalc : (1 - θ) * t_val (ch[i]'hi) + θ * t_val (ch[j]'hj) = t_val w_mid := by
            dsimp [θ]; field_simp [ne_of_gt hden_pos]; dsimp [denom]; ring
          ext idx
          let ea : Fin N₁ → ℝ := Pi.single a 1
          let eb : Fin N₁ → ℝ := Pi.single b 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 - t_val w_mid) * ea idx + t_val w_mid * eb idx =
            (1 - θ) * ((1 - t_val (ch[i]'hi)) * ea idx + t_val (ch[i]'hi) * eb idx) +
            θ * ((1 - t_val (ch[j]'hj)) * ea idx + t_val (ch[j]'hj) * eb idx)
          linear_combination (ea idx - eb idx) * hcalc
        have hz_eq := hClause3 hz₁_car hz₂_car hIota_z12
        have hw_ne_i : w_mid ≠ ch[i]'hi := fun h => by
          have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i + 1, hi1_len⟩) (a₂ := ⟨i, hi⟩) h
          have hv := congrArg Fin.val this; dsimp at hv; omega
        have hw_ne_j : w_mid ≠ ch[j]'hj := fun h => by
          have := List.nodup_iff_injective_getElem.mp hch_nodup (a₁ := ⟨i + 1, hi1_len⟩) (a₂ := ⟨j, hj⟩) h
          have hv := congrArg Fin.val this; dsimp at hv; omega
        have heval := congrFun hz_eq w_mid
        dsimp [z₁, z₂] at heval
        simp [hw_ne_i, hw_ne_j] at heval
      rcases lt_or_gt_of_ne hruv_ne with hlt | hgt
      · have hj_eq := hConsecPair ru rv hru hrv hlt (by rwa [hru_eq, hrv_eq])
        subst hj_eq
        exact ⟨ru, hrv, by rw [hru_eq, hrv_eq]⟩
      · have hpair_swap : ({ch[rv]'hrv, ch[ru]'hru} : Finset (Fin N₂)) ⊆ f := by
          rw [hru_eq, hrv_eq, Finset.pair_comm]; exact he_sub_f
        have hi_eq := hConsecPair rv ru hrv hru hgt hpair_swap
        subst hi_eq
        exact ⟨rv, hru, by rw [hru_eq, hrv_eq, Finset.pair_comm]⟩
    have hClosedIotaSimplex : ∀ τ ∈ tris₂,
        IsClosed (ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
      intro τ hτ
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      have hEqConv : ι_surf '' simplexCarrier N₂ (dTriFinset τ) =
          convexHull ℝ ({p0, p1, p2} : Set (Fin N₁ → ℝ)) := by
        apply Set.Subset.antisymm
        · rintro y ⟨w, hw, rfl⟩
          obtain ⟨h0, h1, h2, hsum, hw_eq⟩ :=
            (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 w).mp hw
          rw [hw_eq, map_add, map_add, map_smul, map_smul, map_smul]
          exact hCombo3_gen (convex_convexHull ℝ _) h0 h1 h2 hsum
            (subset_convexHull ℝ _ (Or.inl rfl))
            (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
            (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
        · refine convexHull_min ?_ ?_
          · rintro y (rfl | rfl | rfl)
            · refine ⟨Pi.single τ.1 1, ?_, rfl⟩
              dsimp only [N₂, dTriFinset]
              simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
            · refine ⟨Pi.single τ.2.1 1, ?_, rfl⟩
              dsimp only [N₂, dTriFinset]
              simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
            · refine ⟨Pi.single τ.2.2 1, ?_, rfl⟩
              dsimp only [N₂, dTriFinset]
              simpa using hCombo3_simplex τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
          · rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩ α β hα hβ hab
            refine ⟨α • w₁ + β • w₂, ?_, by simp [map_add, map_smul]⟩
            refine ⟨fun i => add_nonneg (mul_nonneg hα (hw₁.1 i)) (mul_nonneg hβ (hw₂.1 i)), ?_,
              fun i hi => by simp [hw₁.2.2 i hi, hw₂.2.2 i hi]⟩
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
            linarith
      rw [hEqConv]
      exact (Set.Finite.isCompact_convexHull ℝ
        (Set.Finite.insert p0 (Set.Finite.insert p1 (Set.finite_singleton p2)))).isClosed
    let goodPred (τ : CombTri N₂) : Prop :=
        (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b, c}) ∧
        let p0 := ι_surf (Pi.single τ.1 1)
        let p1 := ι_surf (Pi.single τ.2.1 1)
        let p2 := ι_surf (Pi.single τ.2.2 1)
        0 < det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c)
    obtain ⟨K_good, hClosed_Kgood, hKgood_iff⟩ :
        ∃ K_good : Set (Fin N₁ → ℝ), IsClosed K_good ∧
          (∀ y : Fin N₁ → ℝ, y ∈ K_good ↔
            ∃ τ ∈ tris₂, goodPred τ ∧ y ∈ ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
      let T_good := tris₂.filter (fun τ => decide (goodPred τ))
      refine ⟨⋃ τ ∈ T_good, ι_surf '' simplexCarrier N₂ (dTriFinset τ), ?_, ?_⟩
      · have haux : ∀ l : List (CombTri N₂), (∀ τ ∈ l, τ ∈ tris₂) →
            IsClosed (⋃ τ ∈ l, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
          intro l hsub
          induction l with
          | nil => simp
          | cons hd tl ih =>
            have heq : (⋃ τ ∈ hd :: tl, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) =
                (ι_surf '' simplexCarrier N₂ (dTriFinset hd)) ∪
                (⋃ τ ∈ tl, ι_surf '' simplexCarrier N₂ (dTriFinset τ)) := by
              ext y; simp [List.mem_cons]
            rw [heq]
            exact (hClosedIotaSimplex hd (hsub hd (List.mem_cons_self ..))).union
              (ih (fun τ hτ => hsub τ (List.mem_cons_of_mem _ hτ)))
        exact haux T_good (fun τ hτ => (List.mem_filter.mp hτ).1)
      · intro y
        simp only [T_good, Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, exists_prop]
        exact ⟨fun ⟨τ, ⟨hτ, hg⟩, hy⟩ => ⟨τ, hτ, hg, hy⟩,
               fun ⟨τ, hτ, hg, hy⟩ => ⟨τ, ⟨hτ, hg⟩, hy⟩⟩
    have hStepDir : ∀ (k : ℕ) (hk : k + 1 < ch.length),
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        t_val u₀ < t_val u₁ ∧ (u₀, u₁) ∈ combDirEdges tris₂ := by
      intro k hk
      let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
      let u₁ := ch[k + 1]'hk
      have hlt_01 : t_val u₀ < t_val u₁ :=
        hch_strict_mono k (k + 1) (Nat.lt_of_succ_lt hk) hk (by omega)
      refine ⟨hlt_01, ?_⟩
      let t_mid : ℝ := (t_val u₀ + t_val u₁) / 2
      have hu₀_ab := (hVab_iff u₀).mp ((hch_mem u₀).mp (List.getElem_mem _))
      have hu₁_ab := (hVab_iff u₁).mp ((hch_mem u₁).mp (List.getElem_mem _))
      have ht₀_nn : 0 ≤ t_val u₀ := ((hSimplex2_decomp _).mp hu₀_ab).1
      have ht₁_le1 : t_val u₁ ≤ 1 := ((hSimplex2_decomp _).mp hu₁_ab).2.1
      have ht_mid_pos : 0 < t_mid := by dsimp [t_mid]; linarith
      have ht_mid_lt1 : t_mid < 1 := by dsimp [t_mid]; linarith
      have ht_mid_avoid : ∀ u ∈ V_ab, t_val u ≠ t_mid := by
        intro u hu ht_eq
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem ((hch_mem u).mpr hu)
        rcases le_or_gt r k with hr_le | hr_gt
        · rcases eq_or_lt_of_le hr_le with rfl | hr_lt_k
          · dsimp [t_mid, u₀] at ht_eq; linarith
          · have := hch_strict_mono r k hr_lt (Nat.lt_of_succ_lt hk) hr_lt_k
            dsimp [t_mid, u₀] at ht_eq; linarith
        · have hr_ge : k + 1 ≤ r := hr_gt
          rcases eq_or_lt_of_le hr_ge with rfl | hk1_lt_r
          · dsimp [t_mid, u₁] at ht_eq; linarith
          · have := hch_strict_mono (k + 1) r hk hr_lt hk1_lt_r
            dsimp [t_mid, u₁] at ht_eq; linarith
      let y_mid : Fin N₁ → ℝ := (1 - t_mid) • Pi.single a 1 + t_mid • Pi.single b 1
      let ε_m (m : ℕ) : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 1)
      let y_seq (m : ℕ) : Fin N₁ → ℝ := (1 - ε_m m) • y_mid + ε_m m • Pi.single c 1
      have hSeq_in_Kgood : ∀ m : ℕ, y_seq m ∈ K_good := by
        intro m
        have hε_pos : 0 < ε_m m := by dsimp [ε_m]; positivity
        have hε_lt1 : ε_m m < 1 := by
          dsimp [ε_m]
          have hge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          exact (div_lt_one (by linarith)).mpr (by linarith)
        have hy_eq3 : y_seq m =
            ((1 - ε_m m) * (1 - t_mid)) • Pi.single a 1 +
            ((1 - ε_m m) * t_mid) • Pi.single b 1 +
            ε_m m • Pi.single c 1 := by
          ext i; dsimp [y_seq, y_mid]; ring
        have ha_pos : 0 < (1 - ε_m m) * (1 - t_mid) := mul_pos (by linarith) (by linarith)
        have hb_pos : 0 < (1 - ε_m m) * t_mid := mul_pos (by linarith) ht_mid_pos
        have hy_sim : y_seq m ∈ simplexCarrier N₁ (dTriFinset σ₀) := by
          rw [hdσ₀_eq, hy_eq3]
          exact hCombo3_simplex a b c hab_ne hbc_ne hca_ne _ _ _
            (le_of_lt ha_pos) (le_of_lt hb_pos) (le_of_lt hε_pos) (by ring)
        have hy_car1 : y_seq m ∈ surf2Carrier N₁ F₁_std :=
          ⟨dTriFinset σ₀, List.mem_map_of_mem hσ₀_in, hy_sim⟩
        rw [← hClause4] at hy_car1
        rcases hy_car1 with ⟨w_m, ⟨f_m, hf_m, hw_m_sim⟩, hw_m_eq⟩
        rcases List.mem_map.mp hf_m with ⟨τ_m, hτ_m, rfl⟩
        obtain ⟨σ_m, hσ_m_in, hverts_m, hdet_m⟩ := hClause6 τ_m hτ_m
        have hSupp_σm : ∀ i : Fin N₁, i ∉ dTriFinset σ_m → y_seq m i = 0 := by
          intro i hi_not
          obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ_m hτ_m
          obtain ⟨_, _, _, _, hwm_decomp⟩ :=
            (hSimplex3_decomp τ_m.1 τ_m.2.1 τ_m.2.2 hd01 hd12 hd20 w_m).mp hw_m_sim
          rw [← hw_m_eq, hwm_decomp, map_add, map_add, map_smul, map_smul, map_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [(hverts_m τ_m.1 (by simp [dTriFinset])).2.2 i hi_not,
              (hverts_m τ_m.2.1 (by simp [dTriFinset])).2.2 i hi_not,
              (hverts_m τ_m.2.2 (by simp [dTriFinset])).2.2 i hi_not]
          ring
        have habc_sub : ({a, b, c} : Finset (Fin N₁)) ⊆ dTriFinset σ_m := by
          intro i hi
          by_contra hi_not
          have hz := hSupp_σm i hi_not
          rw [hy_eq3] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp [hab_ne, hca_ne.symm] at hz; rcases hz with hz | hz <;> linarith
          · simp [hab_ne.symm, hbc_ne] at hz; rcases hz with hz | hz <;> linarith
          · simp [hca_ne, hbc_ne.symm] at hz; linarith
        have hcard3 : ({a, b, c} : Finset (Fin N₁)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
              Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
        have hcard_σm : (dTriFinset σ_m).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have hdset_eq : dTriFinset σ_m = dTriFinset σ₀ := by
          rw [hdσ₀_eq]
          exact (Finset.eq_of_subset_of_card_le habc_sub (by omega)).symm
        have hσ_eq : σ_m = σ₀ := hMapInjOfNodup hNodup₁ σ_m hσ_m_in σ₀ hσ₀_in hdset_eq
        subst hσ_eq
        have hgood_m : goodPred τ_m := by
          refine ⟨fun u hu => hdσ₀_eq ▸ hverts_m u hu, ?_⟩
          dsimp only
          rw [← hDetCyclic _ _ _
            (hverts_m τ_m.1 (by simp [dTriFinset]))
            (hverts_m τ_m.2.1 (by simp [dTriFinset]))
            (hverts_m τ_m.2.2 (by simp [dTriFinset]))]
          exact hdet_m
        exact (hKgood_iff _).mpr ⟨τ_m, hτ_m, hgood_m, ⟨w_m, hw_m_sim, hw_m_eq⟩⟩
      have hTendsto : Filter.Tendsto y_seq Filter.atTop (nhds y_mid) := by
        have hε_tend : Filter.Tendsto ε_m Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        rw [tendsto_pi_nhds]
        intro i
        have hlim : (1 - (0 : ℝ)) * y_mid i + 0 * (Pi.single c 1 : Fin N₁ → ℝ) i = y_mid i := by ring
        rw [← hlim]
        exact ((tendsto_const_nhds.sub hε_tend).mul tendsto_const_nhds).add
          (hε_tend.mul tendsto_const_nhds)
      have hymid_in : y_mid ∈ K_good :=
        hClosed_Kgood.mem_of_tendsto hTendsto (Filter.Eventually.of_forall hSeq_in_Kgood)
      obtain ⟨τ, hτ_in, ⟨hverts_abc, hdet_bc⟩, w_star, hw_star_sim, hw_star_eq⟩ :=
        (hKgood_iff y_mid).mp hymid_in
      obtain ⟨hd01, hd12, hd20⟩ := hTau_dist τ hτ_in
      obtain ⟨hα, hβ, hγ, hsum_w, hw_decomp⟩ :=
        (hSimplex3_decomp τ.1 τ.2.1 τ.2.2 hd01 hd12 hd20 w_star).mp hw_star_sim
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      have hp_comb : w_star τ.1 • p0 + w_star τ.2.1 • p1 + w_star τ.2.2 • p2 = y_mid := by
        rw [← hw_star_eq]
        conv_rhs => rw [hw_decomp]
        simp only [map_add, map_smul, p0, p1, p2]
      have hymid_c : y_mid c = 0 := by dsimp [y_mid]; simp [hca_ne, hbc_ne.symm]
      have hymid_b : y_mid b = t_mid := by dsimp [y_mid]; simp [hab_ne.symm]
      have hp0_c_nn : 0 ≤ p0 c := (hverts_abc τ.1 (by simp [dTriFinset])).1 c
      have hp1_c_nn : 0 ≤ p1 c := (hverts_abc τ.2.1 (by simp [dTriFinset])).1 c
      have hp2_c_nn : 0 ≤ p2 c := (hverts_abc τ.2.2 (by simp [dTriFinset])).1 c
      have hc_sum0 : w_star τ.1 * p0 c + w_star τ.2.1 * p1 c + w_star τ.2.2 * p2 c = 0 := by
        have := congrFun hp_comb c
        simpa [hymid_c] using this
      have hNotAllC0 : ¬ (p0 c = 0 ∧ p1 c = 0 ∧ p2 c = 0) := by
        rintro ⟨hc0, hc1, hc2⟩
        dsimp at hdet_bc
        have hzero : det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) = 0 := by
          dsimp [det2D]; rw [hc0, hc1, hc2]; ring
        linarith
      have hVertInVabOfC0 : ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) c = 0 → u ∈ V_ab := by
        intro u hu huc0
        rw [hVab_iff]
        have hu_abc := hverts_abc u hu
        refine ⟨hu_abc.1, hu_abc.2.1, fun i hi => ?_⟩
        by_cases hic : i = c
        · subst hic; exact huc0
        · exact hu_abc.2.2 i (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
            exact ⟨hi.1, hi.2, hic⟩)
      have hFinishEdge : ∀ (x y z : Fin N₂) (lx ly : ℝ),
          (x, y) ∈ combDirEdges tris₂ →
          x ∈ dTriFinset τ → y ∈ dTriFinset τ → z ∈ dTriFinset τ →
          x ≠ y → dTriFinset τ = {x, y, z} →
          0 ≤ lx → 0 ≤ ly → lx + ly = 1 →
          lx • ι_surf (Pi.single x 1) + ly • ι_surf (Pi.single y 1) = y_mid →
          0 < det2D (ι_surf (Pi.single y 1) b - ι_surf (Pi.single x 1) b,
                     ι_surf (Pi.single y 1) c - ι_surf (Pi.single x 1) c)
                    (ι_surf (Pi.single z 1) b - ι_surf (Pi.single x 1) b,
                     ι_surf (Pi.single z 1) c - ι_surf (Pi.single x 1) c) →
          (u₀, u₁) ∈ combDirEdges tris₂ := by
        intro x y z lx ly hxy_dir hx_τ hy_τ hz_τ hxy_ne hdτ_xyz hlx0 hly0 hlxy_sum hcomb_xy hdet_xyz
        let px := ι_surf (Pi.single x 1)
        let py := ι_surf (Pi.single y 1)
        let pz := ι_surf (Pi.single z 1)
        have hpx_c_nn : 0 ≤ px c := (hverts_abc x hx_τ).1 c
        have hpy_c_nn : 0 ≤ py c := (hverts_abc y hy_τ).1 c
        have hpz_c_nn : 0 ≤ pz c := (hverts_abc z hz_τ).1 c
        have hc_xy0 : lx * px c + ly * py c = 0 := by
          have := congrFun hcomb_xy c; simpa [hymid_c] using this
        have hlx_pos : 0 < lx := by
          rcases eq_or_lt_of_le hlx0 with rfl | hpos
          · exfalso
            have hly1 : ly = 1 := by linarith
            subst hly1; simp only [zero_smul, zero_add, one_smul] at hcomb_xy
            have hy_Vab : y ∈ V_ab := hVertInVabOfC0 y hy_τ (by rw [hcomb_xy]; exact hymid_c)
            exact ht_mid_avoid y hy_Vab (by dsimp [t_val]; rw [hcomb_xy]; exact hymid_b)
          · exact hpos
        have hly_pos : 0 < ly := by
          rcases eq_or_lt_of_le hly0 with rfl | hpos
          · exfalso
            have hlx1 : lx = 1 := by linarith
            subst hlx1; simp only [one_smul, zero_smul, add_zero] at hcomb_xy
            have hx_Vab : x ∈ V_ab := hVertInVabOfC0 x hx_τ (by rw [hcomb_xy]; exact hymid_c)
            exact ht_mid_avoid x hx_Vab (by dsimp [t_val]; rw [hcomb_xy]; exact hymid_b)
          · exact hpos
        have hpx_c0 : px c = 0 := by
          by_contra hne
          have : 0 < lx * px c := mul_pos hlx_pos (lt_of_le_of_ne hpx_c_nn (Ne.symm hne))
          nlinarith
        have hpy_c0 : py c = 0 := by
          by_contra hne
          have : 0 < ly * py c := mul_pos hly_pos (lt_of_le_of_ne hpy_c_nn (Ne.symm hne))
          nlinarith
        have hpz_c_pos : 0 < pz c := by
          rcases eq_or_lt_of_le hpz_c_nn with hzc0 | hpos
          · exfalso
            have hdet0 : det2D (py b - px b, py c - px c) (pz b - px b, pz c - px c) = 0 := by
              dsimp [det2D]; rw [hpx_c0, hpy_c0, ← hzc0]; ring
            linarith
          · exact hpos
        have hx_Vab : x ∈ V_ab := hVertInVabOfC0 x hx_τ hpx_c0
        have hy_Vab : y ∈ V_ab := hVertInVabOfC0 y hy_τ hpy_c0
        have he_surf : ({x, y} : Finset (Fin N₂)) ∈ surf2Edges N₂ F₂_std := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy_ne,
            dTriFinset τ, List.mem_map_of_mem hτ_in, ?_⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        obtain ⟨r, hr_lt, hpair_eq⟩ := hZeroChord {x, y} he_surf (by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (hVab_iff w).mp hx_Vab
          · exact (hVab_iff w).mp hy_Vab)
        have htx_lt_ty : t_val x < t_val y := by
          have hdet_eval : det2D (py b - px b, py c - px c) (pz b - px b, pz c - px c) =
              (t_val y - t_val x) * pz c := by
            change (py b - px b) * (pz c - px c) - (py c - px c) * (pz b - px b) =
              (py b - px b) * pz c
            rw [hpx_c0, hpy_c0]; ring
          rw [hdet_eval] at hdet_xyz
          by_contra hge
          have : (t_val y - t_val x) * pz c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpz_c_pos)
          linarith
        have hx_mem_pair : x ∈ ({ch[r]'(Nat.lt_of_succ_lt hr_lt), ch[r + 1]'hr_lt} : Finset (Fin N₂)) := by
          rw [← hpair_eq]; simp
        have hy_mem_pair : y ∈ ({ch[r]'(Nat.lt_of_succ_lt hr_lt), ch[r + 1]'hr_lt} : Finset (Fin N₂)) := by
          rw [← hpair_eq]; simp
        have hchr_lt : t_val (ch[r]'(Nat.lt_of_succ_lt hr_lt)) < t_val (ch[r + 1]'hr_lt) :=
          hch_strict_mono r (r + 1) (Nat.lt_of_succ_lt hr_lt) hr_lt (by omega)
        have hxy_ord : x = ch[r]'(Nat.lt_of_succ_lt hr_lt) ∧ y = ch[r + 1]'hr_lt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem_pair hy_mem_pair
          rcases hx_mem_pair with hxr | hxr1 <;> rcases hy_mem_pair with hyr | hyr1
          · exfalso; exact hxy_ne (hxr.trans hyr.symm)
          · exact ⟨hxr, hyr1⟩
          · exfalso; rw [hxr1, hyr] at htx_lt_ty; linarith
          · exfalso; exact hxy_ne (hxr1.trans hyr1.symm)
        have hb_comb : lx * t_val x + ly * t_val y = t_mid := by
          have := congrFun hcomb_xy b
          simpa [hymid_b, px, py, t_val] using this
        have htmid_gt_r : t_val (ch[r]'(Nat.lt_of_succ_lt hr_lt)) < t_mid := by
          rw [← hxy_ord.1]
          calc t_val x = (lx + ly) * t_val x := by rw [hlxy_sum, one_mul]
            _ < lx * t_val x + ly * t_val y := by nlinarith
            _ = t_mid := hb_comb
        have htmid_lt_r1 : t_mid < t_val (ch[r + 1]'hr_lt) := by
          rw [← hxy_ord.2]
          calc t_mid = lx * t_val x + ly * t_val y := hb_comb.symm
            _ < (lx + ly) * t_val y := by nlinarith
            _ = t_val y := by rw [hlxy_sum, one_mul]
        have hr_eq_k : r = k := by
          rcases lt_trichotomy r k with hrk | rfl | hkr
          · exfalso
            have hr1_le_k : r + 1 ≤ k := hrk
            rcases eq_or_lt_of_le hr1_le_k with heq_rk | hlt_rk
            · have : ch[r + 1]'hr_lt = u₀ := by dsimp [u₀]; congr 1
              rw [this] at htmid_lt_r1; dsimp [t_mid] at htmid_lt_r1; linarith
            · have := hch_strict_mono (r + 1) k hr_lt (Nat.lt_of_succ_lt hk) hlt_rk
              dsimp [t_mid, u₀] at htmid_lt_r1; linarith
          · rfl
          · exfalso
            have hk1_le_r : k + 1 ≤ r := hkr
            rcases eq_or_lt_of_le hk1_le_r with heq_kr | hlt_kr
            · have : ch[r]'(Nat.lt_of_succ_lt hr_lt) = u₁ := by dsimp [u₁]; congr 1; omega
              rw [this] at htmid_gt_r; dsimp [t_mid] at htmid_gt_r; linarith
            · have := hch_strict_mono (k + 1) r hk (Nat.lt_of_succ_lt hr_lt) hlt_kr
              dsimp [t_mid, u₁] at htmid_gt_r; linarith
        subst hr_eq_k
        dsimp only [u₀, u₁]
        rw [← hxy_ord.1, ← hxy_ord.2]
        exact hxy_dir
      rcases eq_or_lt_of_le hγ with hγ0 | hγ_pos
      · refine hFinishEdge τ.1 τ.2.1 τ.2.2 (w_star τ.1) (w_star τ.2.1)
          (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
          (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
          hd01 rfl hα hβ (by linarith) ?_ hdet_bc
        rw [← hp_comb, ← hγ0, zero_smul, add_zero]
      · rcases eq_or_lt_of_le hα with hα0 | hα_pos
        · refine hFinishEdge τ.2.1 τ.2.2 τ.1 (w_star τ.2.1) (w_star τ.2.2)
            (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
            (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
            hd12 (hRotFinset τ.1 τ.2.1 τ.2.2) hβ hγ (by linarith) ?_ ?_
          · rw [← hp_comb, ← hα0, zero_smul, zero_add]
          · have hrot : det2D (p2 b - p1 b, p2 c - p1 c) (p0 b - p1 b, p0 c - p1 c) =
                det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
              dsimp [det2D]; ring
            rw [hrot]; exact hdet_bc
        · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
          · refine hFinishEdge τ.2.2 τ.1 τ.2.1 (w_star τ.2.2) (w_star τ.1)
              (List.mem_flatMap.mpr ⟨τ, hτ_in, by simp⟩)
              (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
              hd20 (hRotFinset τ.2.2 τ.1 τ.2.1).symm hγ hα (by linarith) ?_ ?_
            · dsimp only [p0, p1, p2] at hp_comb
              rw [← hp_comb, ← hβ0, zero_smul]; abel
            · have hrot : det2D (p0 b - p2 b, p0 c - p2 c) (p1 b - p2 b, p1 c - p2 c) =
                  det2D (p1 b - p0 b, p1 c - p0 c) (p2 b - p0 b, p2 c - p0 c) := by
                dsimp [det2D]; ring
              rw [hrot]; exact hdet_bc
          · exfalso
            have hc0 : p0 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.1 * p0 c := mul_pos hα_pos (lt_of_le_of_ne hp0_c_nn (Ne.symm hne))
              nlinarith
            have hc1 : p1 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.2.1 * p1 c := mul_pos hβ_pos (lt_of_le_of_ne hp1_c_nn (Ne.symm hne))
              nlinarith
            have hc2 : p2 c = 0 := by
              by_contra hne
              have : 0 < w_star τ.2.2 * p2 c := mul_pos hγ_pos (lt_of_le_of_ne hp2_c_nn (Ne.symm hne))
              nlinarith
            exact hNotAllC0 ⟨hc0, hc1, hc2⟩
    refine ⟨ch, hch_len_ge2, hch_nodup, ?_, ?_, hStepDir,
      fun u => ⟨fun h => (hch_mem u).mpr ((hVab_iff u).mpr h),
                fun h => (hVab_iff u).mp ((hch_mem u).mp h)⟩,
      hZeroChord⟩
    · intro h0
      have hch0 : ch[0]'h0 = u_a := by
        have hia' := hia_eq; subst hia_0; exact hia'
      rw [hch0, hu_a_eq]
    · intro hL
      have hchL : ch[ch.length - 1]'hL = u_b := by
        have hib' : ch[ib]'hib_lt = u_b := hib_eq
        have hidx : (⟨ch.length - 1, hL⟩ : Fin ch.length) = ⟨ib, hib_lt⟩ :=
          Fin.ext hib_last.symm
        exact (congrArg (fun idx : Fin ch.length => ch[idx.val]'idx.isLt) hidx).trans hib'
      rw [hchL, hu_b_eq]
  exact ⟨hOri₂, hNodup_dTri, hClause3, hClause4, hClause5, hClause6, hClause7⟩
 rcases hBase with ⟨_, _, _, _, hNodup₂, hPFund_inj, hPFund_mem, _, _, _, _, _, hGeom0, hCov⟩
 exact ⟨fc1tqNumVerts mTris, fc1tqTris2 mTris, fc1tqIotaSurf mTris Ψ,
   fc1tqPFund mTris, fc1tqSh1 mTris, fc1tqSh2 mTris, hRef,
   ⟨hOri₂, hNodup₂, hPFund_inj, hPFund_mem, hGeom0, hConf, hCov⟩⟩


theorem fc1t_torus_periodic_square_triangulation : CombDisk2SquareParamProp →
    ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      (N₁ : ℤ) - ((combUndirEdges N₁ tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 →
      ∃ (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
        (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ),
        IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf ∧
        IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ :=
by
  intro _hDiskParam N₁ tris_ori hOri hNodup hChi
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hBase3 := (square_boundary_poly_and_perim_reparam hWind).1
  have hShell : ∀ k : ℕ, ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)),
      tris.length = k →
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N tris cyc Q pTris Φ := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih N tris cyc Q hk hDisk hWalk hWeak hQLen
    have hTrisNe : tris ≠ [] := hDisk.1
    have hk_pos : 0 < k := by
      rw [← hk]
      exact List.length_pos_of_ne_nil hTrisNe
    obtain ⟨hDich1, hDich2⟩ := comb_disk2_shelling_dichotomy_and_peel N tris cyc hDisk hWalk
    by_cases hk1 : k = 1
    · have hTrisLen1 : tris.length = 1 := hk.trans hk1
      obtain ⟨h3, hTrisEq⟩ := hDich1 hTrisLen1
      exact hBase3 N tris cyc Q h3 hTrisEq hDisk hWalk hWeak (hQLen.trans h3)
    · have hk2 : 2 ≤ tris.length := by omega
      rcases hDich2 hk2 with ⟨i, f₀, w, hPeel⟩ | ⟨i₁, i₂, f₁, f₂, hne, hEar₁, hEar₂⟩
      · have hM_pos : 0 < cyc.length := Nat.zero_lt_of_lt i.isLt
        have hiQ : i.val < Q.length := by omega
        have hjQ : (i.val + 1) % cyc.length < Q.length := by
          rw [hQLen]
          exact Nat.mod_lt _ hM_pos
        obtain ⟨hWeak', hStep⟩ :=
          convex_poly_interior_apex_perturb_step hWind N tris cyc Q i f₀ w
            hDisk hWalk hWeak hQLen hPeel hiQ hjQ
        rcases hPeel with ⟨_, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let m_i : ℝ × ℝ :=
          ((1 / 2 : ℝ) • (Q[i.val]'hiQ) + (1 / 2 : ℝ) • (Q[(i.val + 1) % cyc.length]'hjQ))
        let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
        let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
        have hQLen' : Q'.length = cyc'.length := by
          simp only [Q', cyc', List.length_append, List.length_take, List.length_drop,
            List.length_singleton, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc' Q' rfl hDisk' hWalk' hWeak' hQLen'
        exact hStep pTris' Φ' hData'
      · obtain ⟨i, f₀, hChoice, hWeak_sub, hStep⟩ :=
          convex_poly_ear_chop_and_median_step hWind N tris cyc Q i₁ i₂ f₁ f₂
            hDisk hWalk hWeak hQLen hne hEar₁ hEar₂
        have hEar : IsEarPeel N tris cyc i f₀ := by
          rcases hChoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hEar₁
          · exact hEar₂
        rcases hEar with ⟨_, _, _, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
        let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
        have hQLen_sub : Q_sub.length = cyc_sub.length := by
          simp only [Q_sub, cyc_sub, List.length_append, List.length_take, List.length_drop, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc_sub Q_sub rfl
            hDisk' hWalk' hWeak_sub hQLen_sub
        exact hStep pTris' Φ' hData'
  obtain ⟨N_sd, tris_sd, ι_sd, α, β, hCut⟩ :=
    fc1tp_bary_subdiv_and_transverse_cut_cycles N₁ tris_ori hOri hNodup hChi
  obtain ⟨N_D, tris_D, cyc_D, π_gl, hDiskPer⟩ :=
    fc1tp_slit_torus_to_periodic_comb_disk N₁ tris_ori N_sd tris_sd ι_sd α β hOri hNodup hCut
  have hLa : 3 ≤ α.length := hDiskPer.1
  have hLb : 3 ≤ β.length := hDiskPer.2.1
  have hCycLen : cyc_D.length = 2 * α.length + 2 * β.length := hDiskPer.2.2.1
  have hDiskD : IsCombDisk2 N_D tris_D := hDiskPer.2.2.2.1
  have hWalkD : IsBdryCycleWalk2 N_D tris_D cyc_D := hDiskPer.2.2.2.2.1
  obtain ⟨hWeakSymm, hSymmLen⟩ := fc1tp_symm_square_mid2_mesh.1 hWind α.length β.length hLa hLb
  obtain ⟨pTris₀, Φ, hConvData⟩ :=
    hShell tris_D.length N_D tris_D cyc_D (fc1tpSymmSqPoly α.length β.length) rfl
      hDiskD hWalkD hWeakSymm (hSymmLen.trans hCycLen.symm)
  obtain ⟨mTris, Ψ, hUnitMesh⟩ :=
    fc1tp_symm_square_mid2_mesh.2 N₁ tris_ori α.length β.length N_D tris_D cyc_D π_gl pTris₀ Φ
      hOri hNodup hDiskPer hConvData
  exact fc1tp_quotient_periodic_mesh_to_torus N₁ tris_ori α.length β.length mTris Ψ
    hOri hNodup hLa hLb hUnitMesh


theorem fc1tpd_patch_partition_and_carrier : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      (∀ τ ∈ tris₂, ∃! σ : CombTri N₁, σ ∈ tris_ori ∧ τ ∈ fc1tpPatchTris σ tris₂ ι_surf) ∧
      (∀ σ ∈ tris_ori,
        let P_σ := fc1tpPatchTris σ tris₂ ι_surf
        let P_std := P_σ.map dTriFinset
        P_σ ≠ [] ∧
        ι_surf '' (surf2Carrier N₂ P_std) = simplexCarrier N₁ (dTriFinset σ) ∧
        IsSimpleGraphConn (surf2Verts N₂ P_std) P_std ∧
        (∀ v : Fin N₂,
          v ∈ surf2Verts N₂ P_std ↔ ι_surf (Pi.single v 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
        (∀ v ∈ surf2Verts N₂ P_std,
          (∀ x ∈ dTriFinset σ, 0 < ι_surf (Pi.single v 1) x) →
          ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ) ∧
        (∀ τ ∈ P_σ,
          let p0 := ι_surf (Pi.single τ.1 1)
          let p1 := ι_surf (Pi.single τ.2.1 1)
          let p2 := ι_surf (Pi.single τ.2.2 1)
          0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                    (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2))) :=
by
  intro N₁ tris_ori N₂ tris₂ ι_surf hOri₁ hNodup₁ hRef
  
  have hMemPatch : ∀ (σ : CombTri N₁) (τ : CombTri N₂),
      τ ∈ fc1tpPatchTris σ tris₂ ι_surf ↔
        τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ) := by
    intro σ τ
    simp only [fc1tpPatchTris, List.mem_filter, decide_eq_true_eq]
    have hSingleEq : ∀ u : Fin N₂,
        @Pi.single (Fin N₂) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u 1 =
        Pi.single u 1 := by
      intro u
      ext i
      by_cases h : i = u <;> simp [h]
    simp only [hSingleEq]
  have hSubPatch : ∀ σ : CombTri N₁, (fc1tpPatchTris σ tris₂ ι_surf).Sublist tris₂ := by
    intro σ
    dsimp only [fc1tpPatchTris]
    exact List.filter_sublist
  have hCard3_ori : ∀ σ ∈ tris_ori, (dTriFinset σ).card = 3 := by
    intro σ hσ
    obtain ⟨h12, h23, h31⟩ := hOri₁.2.2.2.1 σ hσ
    exact Finset.card_eq_three.mpr ⟨σ.1, σ.2.1, σ.2.2, h12, h31.symm, h23, rfl⟩
  have hSum_ori : ∀ σ ∈ tris_ori, ∀ w : Fin N₁ → ℝ,
      w ∈ simplexCarrier N₁ (dTriFinset σ) →
      w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
    intro σ hσ w hw
    obtain ⟨h12, h23, h31⟩ := hOri₁.2.2.2.1 σ hσ
    have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hpair : (∑ i ∈ ({σ.2.1, σ.2.2} : Finset (Fin N₁)), w i) = w σ.2.1 + w σ.2.2 :=
      Finset.sum_pair h23
    have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by
      simp [h12, h31.symm]
    have hins : (∑ i ∈ dTriFinset σ, w i) = w σ.1 + (w σ.2.1 + w σ.2.2) := by
      dsimp only [dTriFinset]
      rw [Finset.sum_insert hnot1, hpair]
    linarith [hw.2.1, hsub, hins]
  
  have hCoarseEq : ∀ σ₁ ∈ tris_ori, ∀ σ₂ ∈ tris_ori,
      dTriFinset σ₁ ⊆ dTriFinset σ₂ → σ₁ = σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂ hsub
    have hc1 := hCard3_ori σ₁ hσ₁
    have hc2 := hCard3_ori σ₂ hσ₂
    have hEqSet : dTriFinset σ₁ = dTriFinset σ₂ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact List.inj_on_of_nodup_map hNodup₁ hσ₁ hσ₂ hEqSet
  
  have hUniq : ∀ τ ∈ tris₂,
      ∃! σ : CombTri N₁, σ ∈ tris_ori ∧ τ ∈ fc1tpPatchTris σ tris₂ ι_surf := by
    intro τ hτ
    obtain ⟨σ₀, hσ₀_mem, hσ₀_verts, hσ₀_det⟩ := hRef.2.2.2.2.2.1 τ hτ
    set p0 : Fin N₁ → ℝ := ι_surf (Pi.single τ.1 1)
    set p1 : Fin N₁ → ℝ := ι_surf (Pi.single τ.2.1 1)
    set p2 : Fin N₁ → ℝ := ι_surf (Pi.single τ.2.2 1)
    have hp0_mem : p0 ∈ simplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.1 (by simp [dTriFinset])
    have hp1_mem : p1 ∈ simplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.2.1 (by simp [dTriFinset])
    have hp2_mem : p2 ∈ simplexCarrier N₁ (dTriFinset σ₀) :=
      hσ₀_verts τ.2.2 (by simp [dTriFinset])
    have hPosSum : ∀ x ∈ dTriFinset σ₀, 0 < p0 x + p1 x + p2 x := by
      intro x hx
      by_contra hle
      have h0_nn : 0 ≤ p0 x := hp0_mem.1 x
      have h1_nn : 0 ≤ p1 x := hp1_mem.1 x
      have h2_nn : 0 ≤ p2 x := hp2_mem.1 x
      have hp0_x : p0 x = 0 := by linarith
      have hp1_x : p1 x = 0 := by linarith
      have hp2_x : p2 x = 0 := by linarith
      have hx_cases : x = σ₀.1 ∨ x = σ₀.2.1 ∨ x = σ₀.2.2 := by
        simpa [dTriFinset] using hx
      have hdet_pos : 0 < det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                                (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) := hσ₀_det
      rcases hx_cases with rfl | rfl | rfl
      · have hs0 := hSum_ori σ₀ hσ₀_mem p0 hp0_mem
        have hs1 := hSum_ori σ₀ hσ₀_mem p1 hp1_mem
        have hs2 := hSum_ori σ₀ hσ₀_mem p2 hp2_mem
        have heq0 : p0 σ₀.2.2 = 1 - p0 σ₀.2.1 := by linarith
        have heq1 : p1 σ₀.2.2 = 1 - p1 σ₀.2.1 := by linarith
        have heq2 : p2 σ₀.2.2 = 1 - p2 σ₀.2.1 := by linarith
        have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          dsimp only [det2D]
          rw [heq0, heq1, heq2]
          ring
        linarith
      · have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          dsimp only [det2D]
          rw [hp0_x, hp1_x, hp2_x]
          ring
        linarith
      · have hdet_zero : det2D (p1 σ₀.2.1 - p0 σ₀.2.1, p1 σ₀.2.2 - p0 σ₀.2.2)
                               (p2 σ₀.2.1 - p0 σ₀.2.1, p2 σ₀.2.2 - p0 σ₀.2.2) = 0 := by
          dsimp only [det2D]
          rw [hp0_x, hp1_x, hp2_x]
          ring
        linarith
    refine ⟨σ₀, ⟨hσ₀_mem, (hMemPatch σ₀ τ).mpr ⟨hτ, hσ₀_verts⟩⟩, ?_⟩
    rintro σ' ⟨hσ'_mem, hτ_patch'⟩
    have hσ'_verts := ((hMemPatch σ' τ).mp hτ_patch').2
    have hp0' : p0 ∈ simplexCarrier N₁ (dTriFinset σ') :=
      hσ'_verts τ.1 (by simp [dTriFinset])
    have hp1' : p1 ∈ simplexCarrier N₁ (dTriFinset σ') :=
      hσ'_verts τ.2.1 (by simp [dTriFinset])
    have hp2' : p2 ∈ simplexCarrier N₁ (dTriFinset σ') :=
      hσ'_verts τ.2.2 (by simp [dTriFinset])
    have hSub : dTriFinset σ₀ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have z0 : p0 x = 0 := hp0'.2.2 x hx_not
      have z1 : p1 x = 0 := hp1'.2.2 x hx_not
      have z2 : p2 x = 0 := hp2'.2.2 x hx_not
      linarith [hPosSum x hx]
    exact (hCoarseEq σ₀ hσ₀_mem σ' hσ'_mem hSub).symm
  
  have hSingleSimp : ∀ (n : ℕ) (s : Finset (Fin n)) (u : Fin n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ simplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · subst hiu; simp
      · simp [hiu]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hbu; simp [hbu]
      · intro habs; exact False.elim (habs (Finset.mem_univ u))
    · intro i hi
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      simp [hne]
  have hConvSimp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (simplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1, mul_one, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx.2.2 i hi, hy.2.2 i hi, mul_zero, mul_zero, add_zero]
  have hLinSimp : ∀ (f : Finset (Fin N₂)) (g : Finset (Fin N₁)) (z : Fin N₂ → ℝ),
      z ∈ simplexCarrier N₂ f →
      (∀ u ∈ f, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ g) →
      ι_surf z ∈ simplexCarrier N₁ g := by
    intro f g z hz h_u
    have hz_exp : z = ∑ u ∈ f, z u • Pi.single u (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ f
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi
          have hne : i ≠ b := hbi.symm
          simp [Pi.smul_apply, smul_eq_mul, hne]
        · intro habs
          exact False.elim (habs hi)
      · rw [hz.2.2 i hi, eq_comm]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : i ≠ b := fun h => hi (h ▸ hb)
        simp [Pi.smul_apply, smul_eq_mul, hne]
    have hι_exp : ι_surf z = ∑ u ∈ f, z u • ι_surf (Pi.single u 1) := by
      conv_lhs => rw [hz_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul]
    rw [hι_exp]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun u hu => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hz.1 u) ((h_u u hu).1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ f,
          (∑ j : Fin N₁, z u * ι_surf (Pi.single u 1) j) = z u := by
        intro u hu
        rw [← Finset.mul_sum, (h_u u hu).2.1, mul_one]
      rw [Finset.sum_congr rfl hinner]
      have hsub : ∑ u ∈ f, z u = ∑ u : Fin N₂, z u :=
        Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz.2.2 u hu)
      rw [hsub, hz.2.1]
    · intro j hj
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(h_u u hu).2.2 j hj, mul_zero]
  have hIntPull : ∀ σ ∈ tris_ori, ∀ q ∈ simplexCarrier N₁ (dTriFinset σ),
      (∀ x ∈ dTriFinset σ, 0 < q x) →
      ∃ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
        ∃ z ∈ simplexCarrier N₂ (dTriFinset τ), ι_surf z = q := by
    intro σ hσ q hq hq_pos
    have hq_surf1 : q ∈ surf2Carrier N₁ (tris_ori.map dTriFinset) :=
      ⟨dTriFinset σ, List.mem_map_of_mem hσ, hq⟩
    rw [← hRef.2.2.2.1] at hq_surf1
    rcases hq_surf1 with ⟨z, ⟨f, hf_map, hz⟩, hιz⟩
    rcases List.mem_map.mp hf_map with ⟨τ, hτ, rfl⟩
    obtain ⟨σ', ⟨hσ'_mem, hτ_patch'⟩, _⟩ := hUniq τ hτ
    have hσ'_verts := ((hMemPatch σ' τ).mp hτ_patch').2
    have hq_in_σ' : q ∈ simplexCarrier N₁ (dTriFinset σ') := by
      rw [← hιz]
      exact hLinSimp (dTriFinset τ) (dTriFinset σ') z hz hσ'_verts
    have hSub : dTriFinset σ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have hzero : q x = 0 := hq_in_σ'.2.2 x hx_not
      linarith [hq_pos x hx]
    have hEq : σ = σ' := hCoarseEq σ hσ σ' hσ'_mem hSub
    rw [← hEq] at hτ_patch'
    exact ⟨τ, hτ_patch', z, hz, hιz⟩
  
  have hCompSimp : ∀ (m : ℕ) (f : Finset (Fin m)), IsCompact (simplexCarrier m f) := by
    intro m f
    let box : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (simplexCarrier m f) := by
      have hEq : simplexCarrier m f =
          ((⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = 1}) ∩
          (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ f → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact and_assoc.symm
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hif : i ∈ f
      · have hUniv : {w : Fin m → ℝ | i ∉ f → w i = 0} = Set.univ := by
          ext w; simp [hif]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin m → ℝ | i ∉ f → w i = 0} = {w : Fin m → ℝ | w i = 0} := by
          ext w; simp [hif]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin m, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2.1]
  have hCompCarrier : ∀ (m : ℕ) (L : List (Finset (Fin m))), IsCompact (surf2Carrier m L) := by
    intro m L
    have hEq : surf2Carrier m L = ⋃ f ∈ ({f : Finset (Fin m) | f ∈ L}), simplexCarrier m f := by
      ext w
      simp [surf2Carrier]
    rw [hEq]
    exact (Set.toFinite _).isCompact_biUnion (fun f _ => hCompSimp m f)
  
  have hVertInF2 : ∀ v : Fin N₂, Pi.single v (1 : ℝ) ∈ surf2Carrier N₂ (tris₂.map dTriFinset) := by
    intro v
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hRef.1.2.2.2.2.2.2.1 v
    have hus_pos : 0 < us.length := by omega
    let i0 : Fin us.length := ⟨0, hus_pos⟩
    have hmem_rhs :
        (us[i0.val]'i0.isLt,
          us[(i0.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i0.isLt))) ∈
        (List.finRange us.length).map (fun i =>
          (us[i.val]'i.isLt,
            us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      List.mem_map_of_mem (List.mem_finRange i0)
    have hmem_lhs := hPerm.mem_iff.mpr hmem_rhs
    unfold combLinkArrows at hmem_lhs
    rcases List.mem_filterMap.mp hmem_lhs with ⟨τ_v, hτ_v, h_opt⟩
    have hv_in : v ∈ dTriFinset τ_v := by
      by_cases h1 : v = τ_v.1
      · simp [dTriFinset, h1]
      · by_cases h2 : v = τ_v.2.1
        · simp [dTriFinset, h2]
        · by_cases h3 : v = τ_v.2.2
          · simp [dTriFinset, h3]
          · simp [h1, h2, h3] at h_opt
    exact ⟨dTriFinset τ_v, List.mem_map_of_mem hτ_v, hSingleSimp N₂ (dTriFinset τ_v) v hv_in⟩
  
  refine ⟨hUniq, ?_⟩
  intro σ hσ
  let P_σ := fc1tpPatchTris σ tris₂ ι_surf
  let P_std := P_σ.map dTriFinset
  obtain ⟨h12, h23, h31⟩ := hOri₁.2.2.2.1 σ hσ
  
  let b_σ : Fin N₁ → ℝ :=
    (1 / 3 : ℝ) • Pi.single σ.1 1 +
    (1 / 3 : ℝ) • Pi.single σ.2.1 1 +
    (1 / 3 : ℝ) • Pi.single σ.2.2 1
  have hb_mem : b_σ ∈ simplexCarrier N₁ (dTriFinset σ) := by
    have he1 : Pi.single σ.1 (1 : ℝ) ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp N₁ (dTriFinset σ) σ.1 (by simp [dTriFinset])
    have he2 : Pi.single σ.2.1 (1 : ℝ) ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp N₁ (dTriFinset σ) σ.2.1 (by simp [dTriFinset])
    have he3 : Pi.single σ.2.2 (1 : ℝ) ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hSingleSimp N₁ (dTriFinset σ) σ.2.2 (by simp [dTriFinset])
    have hm12 : (1 / 2 : ℝ) • Pi.single σ.1 1 + (1 / 2 : ℝ) • Pi.single σ.2.1 1 ∈
        simplexCarrier N₁ (dTriFinset σ) :=
      hConvSimp N₁ (dTriFinset σ) he1 he2 (by norm_num) (by norm_num) (by norm_num)
    have hm123 :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Pi.single σ.1 1 + (1 / 2 : ℝ) • Pi.single σ.2.1 1) +
          (1 / 3 : ℝ) • Pi.single σ.2.2 1 ∈ simplexCarrier N₁ (dTriFinset σ) :=
      hConvSimp N₁ (dTriFinset σ) hm12 he3 (by norm_num) (by norm_num) (by norm_num)
    have hEq_b : b_σ =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Pi.single σ.1 1 + (1 / 2 : ℝ) • Pi.single σ.2.1 1) +
          (1 / 3 : ℝ) • Pi.single σ.2.2 1 := by
      ext i
      dsimp only [b_σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEq_b]
    exact hm123
  have hb_pos : ∀ x ∈ dTriFinset σ, 0 < b_σ x := by
    intro x hx
    have hx_cases : x = σ.1 ∨ x = σ.2.1 ∨ x = σ.2.2 := by
      simpa [dTriFinset] using hx
    rcases hx_cases with rfl | rfl | rfl
    · have hval : b_σ σ.1 = 1 / 3 := by
        dsimp only [b_σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [h12, h31.symm]
      linarith
    · have hval : b_σ σ.2.1 = 1 / 3 := by
        dsimp only [b_σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [h12.symm, h23]
      linarith
    · have hval : b_σ σ.2.2 = 1 / 3 := by
        dsimp only [b_σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp [h31, h23.symm]
      linarith
  
  obtain ⟨τ_0, hτ_0_mem, _, _, _⟩ := hIntPull σ hσ b_σ hb_mem hb_pos
  have hP_ne : P_σ ≠ [] := List.ne_nil_of_mem hτ_0_mem
  
  have hCont_ι : Continuous ι_surf := ι_surf.continuous_of_finiteDimensional
  have hComp_P : IsCompact (surf2Carrier N₂ P_std) := hCompCarrier N₂ P_std
  have hClosed_img : IsClosed (ι_surf '' (surf2Carrier N₂ P_std)) :=
    (hComp_P.image hCont_ι).isClosed
  have hCarr_fwd : ι_surf '' (surf2Carrier N₂ P_std) ⊆ simplexCarrier N₁ (dTriFinset σ) := by
    rintro y ⟨z, ⟨f, hf_std, hz⟩, rfl⟩
    rcases List.mem_map.mp hf_std with ⟨τ, hτ_P, rfl⟩
    exact hLinSimp (dTriFinset τ) (dTriFinset σ) z hz (((hMemPatch σ τ).mp hτ_P).2)
  have hCarr_bwd : simplexCarrier N₁ (dTriFinset σ) ⊆ ι_surf '' (surf2Carrier N₂ P_std) := by
    intro q hq
    let γ : ℝ → (Fin N₁ → ℝ) := fun t => (1 - t) • q + t • b_σ
    let t_seq : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
    have hMem_seq : ∀ n : ℕ, γ (t_seq n) ∈ ι_surf '' (surf2Carrier N₂ P_std) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn_pos
      have hdiv_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      have ht_pos : 0 < t_seq n := by
        dsimp only [t_seq]
        linarith
      have ht_le : t_seq n ≤ 1 / 2 := by
        dsimp only [t_seq]
        linarith
      have hγn_mem : γ (t_seq n) ∈ simplexCarrier N₁ (dTriFinset σ) :=
        hConvSimp N₁ (dTriFinset σ) hq hb_mem (by linarith) (le_of_lt ht_pos) (by ring)
      have hγn_pos : ∀ x ∈ dTriFinset σ, 0 < γ (t_seq n) x := by
        intro x hx
        dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ (1 - t_seq n) * q x := mul_nonneg (by linarith) (hq.1 x)
        have h2 : 0 < t_seq n * b_σ x := mul_pos ht_pos (hb_pos x hx)
        linarith
      obtain ⟨τ_n, hτ_n, z_n, hz_n, hι_zn⟩ := hIntPull σ hσ (γ (t_seq n)) hγn_mem hγn_pos
      exact ⟨z_n, ⟨dTriFinset τ_n, List.mem_map_of_mem hτ_n, hz_n⟩, hι_zn⟩
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have ht_tendsto : Filter.Tendsto t_seq Filter.atTop (nhds 0) := by
      have h0 : (1 / 2 : ℝ) * 0 = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hγ0 : γ 0 = q := by
      dsimp only [γ]
      simp
    have hγ_tendsto : Filter.Tendsto (fun n => γ (t_seq n)) Filter.atTop (nhds q) := by
      rw [← hγ0]
      exact (hCont_γ.tendsto 0).comp ht_tendsto
    exact hClosed_img.mem_of_tendsto hγ_tendsto (Filter.Eventually.of_forall hMem_seq)
  have hCarr : ι_surf '' (surf2Carrier N₂ P_std) = simplexCarrier N₁ (dTriFinset σ) :=
    Set.Subset.antisymm hCarr_fwd hCarr_bwd
  
  have hSub_carr : surf2Carrier N₂ P_std ⊆ surf2Carrier N₂ (tris₂.map dTriFinset) := by
    rintro z ⟨f, hf, hz⟩
    exact ⟨f, ((hSubPatch σ).map dTriFinset).subset hf, hz⟩
  have hInj_P : Set.InjOn ι_surf (surf2Carrier N₂ P_std) :=
    hRef.2.2.1.mono hSub_carr
  
  have hVerts : ∀ v : Fin N₂,
      v ∈ surf2Verts N₂ P_std ↔ ι_surf (Pi.single v 1) ∈ simplexCarrier N₁ (dTriFinset σ) := by
    intro v
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_std, hv_f⟩
      rcases List.mem_map.mp hf_std with ⟨τ, hτ_P, rfl⟩
      exact ((hMemPatch σ τ).mp hτ_P).2 v hv_f
    · intro hι_v
      rw [← hCarr] at hι_v
      rcases hι_v with ⟨z, hz_P, hEq_ι⟩
      have hz_eq : z = Pi.single v (1 : ℝ) :=
        hRef.2.2.1 (hSub_carr hz_P) (hVertInF2 v) hEq_ι
      rw [hz_eq] at hz_P
      rcases hz_P with ⟨f, hf_std, hv_simp⟩
      have hv_f : v ∈ f := by
        by_contra hv_not
        have hzero := hv_simp.2.2 v hv_not
        simp at hzero
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf_std, hv_f⟩
  
  have hIntStar : ∀ v ∈ surf2Verts N₂ P_std,
      (∀ x ∈ dTriFinset σ, 0 < ι_surf (Pi.single v 1) x) →
      ∀ τ ∈ tris₂, v ∈ dTriFinset τ → τ ∈ P_σ := by
    intro v _ hv_pos τ hτ hv_τ
    obtain ⟨σ', ⟨hσ'_mem, hτ_patch'⟩, _⟩ := hUniq τ hτ
    have hv_in_σ' : ι_surf (Pi.single v 1) ∈ simplexCarrier N₁ (dTriFinset σ') :=
      ((hMemPatch σ' τ).mp hτ_patch').2 v hv_τ
    have hSub : dTriFinset σ ⊆ dTriFinset σ' := by
      intro x hx
      by_contra hx_not
      have hzero : ι_surf (Pi.single v 1) x = 0 := hv_in_σ'.2.2 x hx_not
      linarith [hv_pos x hx]
    have hEq : σ = σ' := hCoarseEq σ hσ σ' hσ'_mem hSub
    rw [← hEq] at hτ_patch'
    exact hτ_patch'
  
  let S₂ : Set (Fin N₂ → ℝ) := surf2Carrier N₂ P_std
  let S₁ : Set (Fin N₁ → ℝ) := simplexCarrier N₁ (dTriFinset σ)
  have hPre_S₂ : IsPreconnected S₂ := by
    let f_sub : ↥S₂ → ↥S₁ := fun x =>
      ⟨ι_surf x.1, by
        change ι_surf x.1 ∈ simplexCarrier N₁ (dTriFinset σ)
        rw [← hCarr]
        exact Set.mem_image_of_mem ι_surf x.2⟩
    have hBij_f : Function.Bijective f_sub := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        apply Subtype.ext
        exact hInj_P x.2 y.2 (congrArg Subtype.val hxy)
      · intro y
        have hy_img : y.1 ∈ ι_surf '' S₂ := by
          dsimp only [S₂]
          rw [hCarr]
          exact y.2
        rcases hy_img with ⟨z, hz, hιz⟩
        exact ⟨⟨z, hz⟩, Subtype.ext hιz⟩
    let e_P : ↥S₂ ≃ ↥S₁ := Equiv.ofBijective f_sub hBij_f
    have hCont_e : Continuous e_P :=
      (hCont_ι.comp continuous_subtype_val).subtype_mk _
    have : CompactSpace ↥S₂ := isCompact_iff_compactSpace.mp hComp_P
    have hCont_symm : Continuous e_P.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    have hPre_S₁ : IsPreconnected S₁ :=
      (hConvSimp N₁ (dTriFinset σ)).isPreconnected
    have : PreconnectedSpace ↥S₁ := isPreconnected_iff_preconnectedSpace.mp hPre_S₁
    let g_sub : ↥S₁ → (Fin N₂ → ℝ) := fun y => (e_P.symm y).1
    have hCont_g : Continuous g_sub := continuous_subtype_val.comp hCont_symm
    have hPre_img : IsPreconnected (g_sub '' Set.univ) :=
      isPreconnected_univ.image g_sub hCont_g.continuousOn
    have hImg_eq : g_sub '' Set.univ = S₂ := by
      ext z
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (e_P.symm y).2
      · intro hz
        refine ⟨e_P ⟨z, hz⟩, Set.mem_univ _, ?_⟩
        dsimp only [g_sub]
        rw [e_P.symm_apply_apply]
    rwa [hImg_eq] at hPre_img
  
  have hConn : IsSimpleGraphConn (surf2Verts N₂ P_std) P_std := by
    let f₀ : Finset (Fin N₂) := dTriFinset τ_0
    let u₀ : Fin N₂ := τ_0.1
    have hf₀_std : f₀ ∈ P_std := List.mem_map_of_mem hτ_0_mem
    have hu₀_f₀ : u₀ ∈ f₀ := by simp [f₀, u₀, dTriFinset]
    have hu₀_verts : u₀ ∈ surf2Verts N₂ P_std :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀, hf₀_std, hu₀_f₀⟩
    let R : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ c ∈ P_std, a ∈ c ∧ b ∈ c
    let Reach : Fin N₂ → Prop := fun v => Relation.ReflTransGen R u₀ v
    have hR_symm : ∀ {a b : Fin N₂}, R a b → R b a := by
      rintro a b ⟨c, hc, ha, hb⟩
      exact ⟨c, hc, hb, ha⟩
    have hRT_symm : ∀ {x y : Fin N₂},
        Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hR_symm hbc) ih
    let T_A : List (Finset (Fin N₂)) :=
      P_std.filter (fun f => @decide (∃ v ∈ f, Reach v) (Classical.propDecidable _))
    let T_B : List (Finset (Fin N₂)) :=
      P_std.filter (fun f => @decide (¬ ∃ v ∈ f, Reach v) (Classical.propDecidable _))
    let C_A : Set (Fin N₂ → ℝ) := surf2Carrier N₂ T_A
    let C_B : Set (Fin N₂ → ℝ) := surf2Carrier N₂ T_B
    have hUnif_A : ∀ f ∈ T_A, ∀ v ∈ f, Reach v := by
      intro f hf v hv
      have hf_filt := List.mem_filter.mp hf
      have hf_std : f ∈ P_std := hf_filt.1
      have hex : ∃ v₀ ∈ f, Reach v₀ :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hf_filt.2
      rcases hex with ⟨v₀, hv₀_f, hv₀_reach⟩
      exact Relation.ReflTransGen.tail hv₀_reach ⟨f, hf_std, hv₀_f, hv⟩
    have hClosed_A : IsClosed C_A := (hCompCarrier N₂ T_A).isClosed
    have hClosed_B : IsClosed C_B := (hCompCarrier N₂ T_B).isClosed
    have hCover_AB : S₂ ⊆ C_A ∪ C_B := by
      rintro w ⟨f, hf_std, hw⟩
      by_cases h : ∃ v ∈ f, Reach v
      · left
        exact ⟨f, List.mem_filter.mpr ⟨hf_std,
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h⟩, hw⟩
      · right
        exact ⟨f, List.mem_filter.mpr ⟨hf_std,
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h⟩, hw⟩
    have hDisj_AB : Disjoint C_A C_B := by
      rw [Set.disjoint_left]
      rintro w ⟨f_A, hf_A, hw_A⟩ ⟨f_B, hf_B, hw_B⟩
      have hex_nz : ∃ i₀ : Fin N₂, w i₀ ≠ 0 := by
        by_contra h_all_z
        have hsum_z : (∑ i : Fin N₂, w i) = 0 :=
          Finset.sum_eq_zero (fun i _ => not_not.mp fun hnz => h_all_z ⟨i, hnz⟩)
        linarith [hw_A.2.1]
      rcases hex_nz with ⟨i₀, hi₀_nz⟩
      have hi₀_A : i₀ ∈ f_A := by
        by_contra hnot
        exact hi₀_nz (hw_A.2.2 i₀ hnot)
      have hi₀_B : i₀ ∈ f_B := by
        by_contra hnot
        exact hi₀_nz (hw_B.2.2 i₀ hnot)
      have hReach_i₀ : Reach i₀ := hUnif_A f_A hf_A i₀ hi₀_A
      have hnot_B : ¬ ∃ v ∈ f_B, Reach v :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (List.mem_filter.mp hf_B).2
      exact hnot_B ⟨i₀, hi₀_B, hReach_i₀⟩
    have hDich :=
      (isPreconnected_iff_subset_of_fully_disjoint_closed hComp_P.isClosed).mp hPre_S₂
        C_A C_B hClosed_A hClosed_B hCover_AB hDisj_AB
    have hf₀_TA : f₀ ∈ T_A :=
      List.mem_filter.mpr ⟨hf₀_std,
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr
          ⟨u₀, hu₀_f₀, Relation.ReflTransGen.refl⟩⟩
    have hu₀_S₂ : Pi.single u₀ (1 : ℝ) ∈ S₂ :=
      ⟨f₀, hf₀_std, hSingleSimp N₂ f₀ u₀ hu₀_f₀⟩
    have hu₀_CA : Pi.single u₀ (1 : ℝ) ∈ C_A :=
      ⟨f₀, hf₀_TA, hSingleSimp N₂ f₀ u₀ hu₀_f₀⟩
    have hSub_CA : S₂ ⊆ C_A := by
      rcases hDich with hA | hB
      · exact hA
      · exfalso
        exact Set.disjoint_left.mp hDisj_AB hu₀_CA (hB hu₀_S₂)
    have hAllReach : ∀ v ∈ surf2Verts N₂ P_std, Reach v := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_std, hv_f⟩
      have hv_S₂ : Pi.single v (1 : ℝ) ∈ S₂ :=
        ⟨f, hf_std, hSingleSimp N₂ f v hv_f⟩
      rcases hSub_CA hv_S₂ with ⟨f_A, hf_A, hv_fA_simp⟩
      have hv_fA : v ∈ f_A := by
        by_contra hv_not
        have hzero := hv_fA_simp.2.2 v hv_not
        simp at hzero
      exact hUnif_A f_A hf_A v hv_fA
    refine ⟨⟨u₀, hu₀_verts⟩, ?_⟩
    intro u hu v hv
    exact Relation.ReflTransGen.trans (hRT_symm (hAllReach u hu)) (hAllReach v hv)
  
  have hDet : ∀ τ ∈ P_σ,
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro τ hτ_P
    have hτ : τ ∈ tris₂ := ((hMemPatch σ τ).mp hτ_P).1
    obtain ⟨σ₀, hσ₀_mem, hσ₀_verts, hσ₀_det⟩ := hRef.2.2.2.2.2.1 τ hτ
    obtain ⟨σ_u, _, hσ_u_uniq⟩ := hUniq τ hτ
    have h1 : σ = σ_u := hσ_u_uniq σ ⟨hσ, hτ_P⟩
    have h2 : σ₀ = σ_u := hσ_u_uniq σ₀ ⟨hσ₀_mem, (hMemPatch σ₀ τ).mpr ⟨hτ, hσ₀_verts⟩⟩
    have hEq : σ = σ₀ := h1.trans h2.symm
    rw [hEq]
    exact hσ₀_det
  exact ⟨hP_ne, hCarr, hConn, hVerts, hIntStar, hDet⟩

