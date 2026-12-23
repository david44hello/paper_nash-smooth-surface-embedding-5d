-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.ClosedStarting.Curvature
public import SurfaceEmbedding.Proofs.ClosedStarting.Stability
public import SurfaceEmbedding.Proofs.ClosedStarting.Wave

@[expose] public section

/-!
# Bumps at finitely many points

The bump is added to one extra coordinate near a point `p`. The lift stays embedded and strictly
short, and the residual metric gets negative curvature at `p`. Bumps at finitely many points are
added one after the other, each away from the other points.
-/

namespace SurfaceEmbedding.ClosedStarting

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] {k : ℕ}

/-- The residual tensor `g - dw·dw`. -/
noncomputable def resT (g : Met M) (w : M → E k) : Ten M := fun p => g.inner p - gam w p

/-- The curvature of the residual tensor is negative at `p`. -/
def NegAt (g : Met M) (w : M → E k) (p : M) : Prop :=
  curvLocal (tenMat (resT g w) (chartAt (E 2) p)) (chartAt (E 2) p p) < 0

/-- Admissible extra coordinates for `F`. -/
def Good (g : Met M) (F : M → E 4) (w : M → E k) : Prop :=
  Smooth w ∧ LiftEmb w F ∧ Short g fun p => join (F p) (w p)

/-- A smooth map to the plane that is a chart centred at `p` near `p` and vanishes off a
neighbourhood. -/
theorem exists_local_coord [T2Space M] (p : M) {C : Set M} (hC : C ∈ 𝓝 p) :
    ∃ ψ : M → E 2, Smooth ψ ∧ (∀ q ∉ C, ψ q = 0) ∧
      ∀ᶠ q in 𝓝 p, ψ q = chartAt (E 2) p q - chartAt (E 2) p p := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) p).mem_iff.mp hC
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun q => chartAt (E 2) p q - chartAt (E 2) p p)
      (chartAt (E 2) p).source := contMDiffOn_chart.sub contMDiffOn_const
  refine ⟨fun q => f q • (chartAt (E 2) p q - chartAt (E 2) p p), f.contMDiff_smul h1,
    fun q hq => ?_, ?_⟩
  · have h2 : f q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hf h)
    simp [h2]
  · filter_upwards [f.eventuallyEq_one] with q hq
    simp [hq]

/-- The matrix of a positive definite tensor is positive definite. -/
theorem tenMat_posDef {T : Ten M} (hs : ∀ p v v', T p v v' = T p v' v) (hpos : IsPos T)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) : (tenMat T φ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
    fun c hc => ?_
  · rw [star_trivial]
    exact hs _ _ _
  · have h1 := hpos _ _ (coordVec_combination_ne_zero hφ hx hc)
    rw [star_trivial]
    refine h1.trans_eq ?_
    simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, dotProduct,
      Matrix.mulVec, tenMat, Matrix.of_apply, smul_eq_mul]
    ring

theorem resT_symm (g : Met M) (w : M → E k) (p : M) (v v' : TangentSpace (𝓡 2) p) :
    resT g w p v v' = resT g w p v' v := by
  have h : ∀ v v' : TangentSpace (𝓡 2) p,
      resT g w p v v' = g.inner p v v' - inner ℝ (dmap w p v) (dmap w p v') := fun _ _ => rfl
  rw [h, h, g.symm p v v', real_inner_comm]

theorem resT_self (g : Met M) (w : M → E k) (p : M) (v : TangentSpace (𝓡 2) p) :
    resT g w p v v = g.inner p v v - ‖dmap w p v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

theorem Good.lt_resT {g : Met M} {F : M → E 4} {w : M → E k} (h : Good g F w) {p : M}
    {v : TangentSpace (𝓡 2) p} (hv : v ≠ 0) : ‖dmap F p v‖ ^ 2 < resT g w p v v := by
  have h1 := (short_join_iff h.2.1.1.1 h.1).mp h.2.2 p v hv
  rw [resT_self]
  linarith

theorem Good.isPos {g : Met M} {F : M → E 4} {w : M → E k} (h : Good g F w) : IsPos (resT g w) :=
  fun _ _ hv => (sq_nonneg _).trans_lt (h.lt_resT hv)

/-- The residual tensor in a chart. -/
theorem tenMat_resT (g : Met M) {w : M → E k} (hw : Smooth w) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    tenMat (resT g w) φ x =
      residM (tenMat (fun p => g.inner p : Ten M) φ) (w ∘ φ.symm) x := by
  ext i j
  have h1 := tenMat_gam hw hφ hx i j
  have h2 : tenMat (resT g w) φ x i j =
      tenMat (fun p => g.inner p : Ten M) φ x i j - tenMat (gam w) φ x i j := rfl
  rw [h2, h1, residM, Matrix.sub_apply, Matrix.mul_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  exact mul_comm _ _

/-- Negative curvature at a point depends only on the map near the point. -/
theorem NegAt.congr {g : Met M} {w w' : M → E k} {p : M} (h : NegAt g w p) (hw : w' =ᶠ[𝓝 p] w) :
    NegAt g w' p := by
  set φ := chartAt (E 2) p with hφ
  have hx : φ p ∈ φ.target := mem_chart_target _ p
  have h1 : tenMat (resT g w') φ =ᶠ[𝓝 (φ p)] tenMat (resT g w) φ := by
    have h2 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
      have h3 := φ.continuousAt_symm hx
      rwa [ContinuousAt, φ.left_inv (mem_chart_source _ p)] at h3
    filter_upwards [h2.eventually hw.eventuallyEq_nhds] with x hx
    have h4 : dmap w' (φ.symm x) = dmap w (φ.symm x) := hx.mfderiv_eq
    ext i j
    simp only [tenMat, resT, gam, h4]
  rw [NegAt, curvLocal_congr h1]
  exact h

/-- One bump. -/
theorem exists_bump [T2Space M] [CompactSpace M] {g : Met M} (hk : 1 ≤ k) {F : M → E 4}
    {w : M → E k} (hw : Good g F w) (p : M) {C : Set M} (hC : C ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' : M → E k, Good g F w' ∧ (∀ q, dist (w' q) (w q) < ε) ∧ (∀ q ∉ C, w' q = w q) ∧
      NegAt g w' p := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_local_coord p hC
  obtain ⟨C₂, hC₂, hb⟩ := exists_bound_of_compact g (isSmoothSym_gam hψ)
  obtain ⟨δ₁, hδ₁, hemb⟩ := exists_liftEmb_of_close hw.2.1
  obtain ⟨δ₂, hδ₂, hsh⟩ := exists_short_of_close hw.2.1.1.1 hw.1 hw.2.2
  set φ := chartAt (E 2) p with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hx : φ p ∈ φ.target := mem_chart_target _ p
  set a : E k := EuclideanSpace.single ⟨0, hk⟩ 1 with ha
  have ha1 : ‖a‖ = 1 := by simp [ha]
  have hgs := isSmoothSym_met g
  obtain ⟨t, ht, hneg⟩ := exists_curv_neg (u := w ∘ φ.symm) (a := a) φ.open_target
    (hgs.2 φ hφ) (fun x hx => tenMat_posDef hgs.1 (fun p v hv => g.pos p v hv) hφ hx) hx
    (tenMat_resT g hw.1 hφ hx ▸ tenMat_posDef (resT_symm g w) hw.isPos hφ hx)
    (norm_ne_zero_iff.mp (by rw [ha1]; exact one_ne_zero))
  obtain ⟨N, hN, hN1, hN2⟩ := exists_large t C₂ (lt_min hε hδ₁) (pow_pos hδ₂ 2)
  set w' : M → E k := fun q => w q + wave t N (ψ q) • a with hw'd
  have hw's : Smooth w' := smooth_add_wave hw.1 hψ a
  have hdist : ∀ q, dist (w' q) (w q) < min ε δ₁ := fun q =>
    (dist_wave_le ht.le ha1 q).trans_lt hN1
  have hgood : Good g F w' := by
    refine ⟨hw's, hemb w' hw's fun q => (hdist q).trans_le (min_le_right _ _), hsh w' hw's ?_⟩
    intro q v
    have hg : 0 ≤ g.inner q v v := by
      rcases eq_or_ne v 0 with h | h
      · simp [h]
      · exact (g.pos q v h).le
    have h1 : ‖dmap ψ q v‖ ^ 2 ≤ C₂ * g.inner q v v := by
      rw [← real_inner_self_eq_norm_sq]
      exact (le_abs_self _).trans (hb q v)
    calc _ ≤ (2 * t / N) ^ 2 * ‖dmap ψ q v‖ ^ 2 := norm_dmap_wave_le ht.le hN hw.1 hψ ha1 q v
      _ ≤ (2 * t / N) ^ 2 * (C₂ * g.inner q v v) := by gcongr
      _ = (2 * t / N) ^ 2 * C₂ * g.inner q v v := by ring
      _ ≤ δ₂ ^ 2 * g.inner q v v := by gcongr
  refine ⟨w', hgood, fun q => (hdist q).trans_le (min_le_left _ _), fun q hq => ?_, ?_⟩
  · have h0 : wave t N 0 = 0 := by
      simp only [wave, PiLp.zero_apply, mul_zero, Real.cos_zero]
      norm_num
    simp [hw'd, hψ0 q hq, h0]
  · have h1 : w' ∘ φ.symm =ᶠ[𝓝 (φ p)] fun x =>
        (w ∘ φ.symm) x + wave t N (x - φ p) • a := by
      have h2 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
        have h3 := φ.continuousAt_symm hx
        rwa [ContinuousAt, φ.left_inv (mem_chart_source _ p)] at h3
      filter_upwards [h2.eventually hψ1, φ.open_target.mem_nhds hx] with x hx1 hx2
      simp only [hw'd, Function.comp_apply, hx1, φ.right_inv hx2]
    have hjet := jet_add_wave hN.ne'
      ((Oblique.contDiffOn_read hw.1 hφ).contDiffAt (φ.open_target.mem_nhds hx)) h1
    have h4 := hneg (w' ∘ φ.symm) (Oblique.contDiffOn_read hw's hφ) hjet.1 hjet.2 fun y hy =>
      tenMat_resT g hw's hφ hy ▸ tenMat_posDef (resT_symm g w') hgood.isPos hφ hy
    have h5 : tenMat (resT g w') φ =ᶠ[𝓝 (φ p)]
        residM (tenMat (fun p => g.inner p : Ten M) φ) (w' ∘ φ.symm) := by
      filter_upwards [φ.open_target.mem_nhds hx] with y hy using tenMat_resT g hw's hφ hy
    rw [NegAt, curvLocal_congr h5]
    exact h4

/-- Bumps at finitely many points. -/
theorem exists_bumps [T2Space M] [CompactSpace M] {g : Met M} (hk : 1 ≤ k) {F : M → E 4}
    {w : M → E k} (hw : Good g F w) (S : Finset M) :
    ∀ ε > 0, ∃ w' : M → E k, Good g F w' ∧ (∀ q, dist (w' q) (w q) < ε) ∧
      ∀ p ∈ S, NegAt g w' p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun ε hε => ⟨w, hw, fun q => by simpa using hε, by simp⟩
  | insert p S hp ih =>
    intro ε hε
    obtain ⟨w₁, h1, h2, h3⟩ := ih (ε / 2) (by positivity)
    have hS : (S : Set M)ᶜ ∈ 𝓝 p := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
    obtain ⟨C, hC, hCc, hCS⟩ := exists_mem_nhds_isClosed_subset hS
    obtain ⟨w', h4, h5, h6, h7⟩ := exists_bump hk h1 p hC (half_pos hε)
    refine ⟨w', h4, fun q => ?_, fun q hq => ?_⟩
    · linarith [dist_triangle (w' q) (w₁ q) (w q), h2 q, h5 q]
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact h7
      · refine (h3 q hq).congr ?_
        filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hCS h hq] with r hr using h6 r hr

omit [IsManifold (𝓡 2) ∞ M] in
/-- A finite set that meets every component of a closed surface. -/
theorem exists_finset_components [CompactSpace M] :
    ∃ S : Finset M, ∀ p, ∃ q ∈ S, q ∈ connectedComponent p := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E 2) M
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun p : M => connectedComponent p)
    (fun _ => isOpen_connectedComponent) fun p _ => mem_iUnion.mpr ⟨p, mem_connectedComponent⟩
  refine ⟨S, fun p => ?_⟩
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp (hS (mem_univ p))
  exact ⟨q, hq, connectedComponent_eq h ▸ mem_connectedComponent⟩

end SurfaceEmbedding.ClosedStarting
