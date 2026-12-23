-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Realization
public import SurfaceEmbedding.Proofs.RealizationCq.Global

@[expose] public section

/-!
# Realization of velocity loops with convergence in `C^q` on the exterior

The theorem follows from two printed results, stated in `Defs/All.lean`, the small increment and the
exact correction in a prescribed norm, and from the finite periodic expansion (`Proofs/Expansion.lean`):

1. `RealizationCq/Bounds.lean`, `Operators.lean`, `Transfer.lean`: weighted derivative bounds, for operators
   that are polynomial above order two and for the extension by zero to all charts.
2. `SlowFamily.lean`, `SlowSteps.lean`, `SlowInduction.lean`: finitely many small increments correct the mean
   error along a slow family that converges to `F` in `C^q`.
3. `FastTerms.lean`, `FastMap.lean`, `Asymptotics.lean`: the first and second derivatives of the fast map.
4. `Normal.lean`, `SecondLower.lean`: the lower bound of the second fundamental form.
5. `Global.lean`: the exterior, the derivative bounds and the metric defect of the fast map.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

namespace RealizationCq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {F : M → E 4}
  {a : M → ℝ} {f f' : ℝ → M → E 4} {q : ℕ}

theorem target_metric [IsManifold (𝓡 2) ∞ M] [T2Space M] (hF : Imm F) (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (h0 : ∀ p ∉ d.carrier, a p = 0) :
    IsSmoothSym (gam F + d.sq fun p => a p ^ 2) ∧ IsPos (gam F + d.sq fun p => a p ^ 2) := by
  refine ⟨(isSmoothSym_gam hF.1).add (isSmoothSym_sq d (ha.pow 2) fun p hp => ?_), fun p v hv => ?_⟩
  · simp [h0 p hp]
  · have h1 := hF.isPos_gam p v hv
    have h2 : 0 ≤ a p ^ 2 * (d.dxL p v * d.dxL p v) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    exact add_pos_of_pos_of_nonneg h1 h2

theorem ten_add_sub (S T : Ten M) : S = T + (S - T) :=
  funext fun p => (add_sub_cancel (T p) (S p)).symm

/-- The exact correction is small in `C^q` in the coordinates of the disk. -/
theorem correction_small {K : Set (E 2)} (hK : K ⊆ d.coord.target) (hKc : IsCompact K)
    (h : MapBound q (fun _ z => z ^ 4) fun z => f' z - f z) {k : ℕ} (hk : k ≤ q) :
    TendstoUniformlyOn (fun z x => iteratedFDeriv ℝ k (fun y => f' z (d.coord.symm y) -
      f z (d.coord.symm y)) x) 0 (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ := h d.coord d.coord_mem K hK hKc k (by exact_mod_cast hk)
  have h1 : Tendsto (fun z : ℝ => C * z ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_pw (a := (4 : ℕ)) (by norm_num)).const_mul C
    simpa only [pw_natCast, mul_zero] using h2
  exact unif_of_le (g := fun z => C * z ^ 4) hC h1

theorem unif_smul {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set α} {w : ℝ → α → X}
    (h : TendstoUniformlyOn w 0 (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun z x => z • w z x) 0 (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, eventually_unit] with z h1 hz x hx
  have h2 := h1 x hx
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h2 ⊢
  rw [norm_smul, Real.norm_of_nonneg hz.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.2.le).trans_lt h2

/-- The asymptotics pass to a family that is close in `C^q`, with `q ≥ 2`. -/
theorem realizes_of_near [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] (hF : Imm F)
    (hnz : NonzeroOn F univ) (V : VelocityLoop F d a) (hq : 2 ≤ q)
    (hf : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z)) (hf' : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f' z))
    (hm : ∀ᶠ z in 𝓝[>] (0 : ℝ), gam (f' z) = gam F + d.sq fun p => a p ^ 2)
    (h : MapBound q (fun _ z => z ^ 4) fun z => f' z - f z)
    (hx : TendstoUniformlyOn (fun z x => pdv 0 (d.read (f z)) x - V.lead x (x 0 / z)) 0 (𝓝[>] 0)
      (d.coord '' d.closedDisk))
    (hy : TendstoUniformlyOn (fun z x => pdv 1 (d.read (f z)) x - pdv 1 (d.read F) x) 0 (𝓝[>] 0)
      (d.coord '' d.closedDisk))
    (hyy : TendstoUniformlyOn (fun z x => pdv 1 (pdv 1 (d.read (f z))) x - pdv 1 (pdv 1 (d.read F)) x) 0
      (𝓝[>] 0) (d.coord '' d.closedDisk))
    (hxy : TendstoUniformlyOn (fun z x => pdv 0 (pdv 1 (d.read (f z))) x - V.leadY x (x 0 / z)) 0
      (𝓝[>] 0) (d.coord '' d.closedDisk))
    (hxx : TendstoUniformlyOn (fun z x => z • pdv 0 (pdv 0 (d.read (f z))) x -
      deriv (V.along x) (x 0 / z)) 0 (𝓝[>] 0) (d.coord '' d.closedDisk))
    (hext : TendstoCq q f F d.carrierᶜ) : Realizes F d a V q f' := by
  have hs' : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f' z) := hf'.mono fun _ hz => hz.1
  have hK := Oblique.coord_image_subset d
  have hKc := Oblique.isCompact_coord_image d
  have hsub : d.coord '' d.carrier ⊆ d.coord '' d.closedDisk := image_mono (Oblique.carrier_subset d)
  have h1 := fun i => unif_pdv hK hs' hf (correction_small hK hKc h (by omega : 1 ≤ q)) i
  have h2 := fun i k => unif_pdv_pdv hK hs' hf (correction_small hK hKc h hq) i k
  have dx := ((unif_add (h1 0) hx).congr (.of_forall fun z x _ =>
    sub_add_sub_cancel (pdv 0 (d.read (f' z)) x) (pdv 0 (d.read (f z)) x) _)).mono hsub
  have dy := ((unif_add (h1 1) hy).congr (.of_forall fun z x _ =>
    sub_add_sub_cancel (pdv 1 (d.read (f' z)) x) (pdv 1 (d.read (f z)) x) _)).mono hsub
  have dyy := ((unif_add (h2 1 1) hyy).congr (.of_forall fun z x _ =>
    sub_add_sub_cancel (pdv 1 (pdv 1 (d.read (f' z))) x) (pdv 1 (pdv 1 (d.read (f z))) x) _)).mono hsub
  have dxy := ((unif_add (h2 1 0) hxy).congr (.of_forall fun z x _ =>
    sub_add_sub_cancel (pdv 0 (pdv 1 (d.read (f' z))) x) (pdv 0 (pdv 1 (d.read (f z))) x) _)).mono hsub
  have dxx := ((unif_add (unif_smul (h2 0 0)) hxx).congr (.of_forall fun z x _ => by
    simp only [smul_sub]
    exact sub_add_sub_cancel (z • pdv 0 (pdv 0 (d.read (f' z))) x)
      (z • pdv 0 (pdv 0 (d.read (f z))) x) _)).mono hsub
  have ext' : TendstoCq q f' F d.carrierᶜ := by
    have hU : MFam q (fun _ z => z ^ 4) fun z p => f' z p - f z p := by
      refine mfam_of_bound ?_ h
      filter_upwards [hs', hf] with z h3 h4 using h3.sub h4
    have h5 := tendstoCq_add hext hF.1 hf hU le_rfl fun k _ => by
      exact (tendsto_pw (a := (4 : ℕ)) (by norm_num)).congr fun z => pw_natCast 4 z
    have h7 : (fun z p => f z p + (f' z p - f z p)) = f' := by
      funext z p
      exact add_sub_cancel _ _
    rwa [h7] at h5
  exact
    { imm := hf'
      metric := hm
      deriv_x := dx
      deriv_y := dy
      deriv_yy := dyy
      deriv_xy := dxy
      deriv_xx := dxx
      exterior := ext'
      second := secondLower_of_asymptotics hF hnz V hf' dx dy dyy
        fun φ hφ K hK hKc k hk => ext' φ hφ K hK hKc k (hk.trans hq) }

/-- The metric defect of the fast map is `O(z^(L + 1))` in `C^R`. -/
theorem defect_bound [IsManifold (𝓡 2) ∞ M] [T2Space M] {V : VelocityLoop F d a}
    {U : ℕ → JetOp d V.N (E 4)} {A W : ℕ → JetOp d V.N (Fin 2 → Fin 2 → ℝ)} {n Q R L : ℕ} {σ D μ : ℝ}
    {G : ℝ → M → E 4} {T : ℝ → Ten M} (hF : Imm F) (hσ : 0 < σ) (B : Box d V.N F)
    (hS : Stage F A (n - 1) Q σ D μ G T) (hn : L + 1 + R + 1 ≤ n) (hD : (L + 2 : ℝ) ≤ D)
    (hR : σ * (R + ∑ r ∈ Finset.Icc n (2 * n), excess (W r) : ℕ) ≤ 1)
    (hexp : ∀ G : M → E 4, Smooth G →
      (∀ p ∈ d.closedDisk, (d.coord p, jet (d.read G) (d.coord p)) ∈ V.N) →
        ∀ z > 0, gam (fastMap U n z G) = (d.sq fun p => a p ^ 2) + pertMetric A (n - 1) z G +
          ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((W r).ext G (d.phase z))) :
    TFam R (fun _ z => z ^ (L + 1)) fun z =>
      gam (fastMap U n z (G z)) - (gam F + d.sq fun p => a p ^ 2) := by
  have hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ _ : ℕ, 0 ≤ z ^ (L + 1) :=
    eventually_unit.mono fun z hz _ => (pow_pos hz.1 _).le
  have hσR : σ * R ≤ 1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right _ _) hσ.le).trans
    hR
  have h1 := bound_mean (R := R) (L := L + 1) hF.1 hσ.le hS.smooth hS.pos hS.small hσR
    (by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have h2 : TFam R (fun _ z => z ^ (L + 1)) fun z =>
      ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((W r).ext (G z) (d.phase z)) := by
    refine TFam.sum hb fun r hr => ?_
    refine bound_remainder hF.1 V.isOpen_N hσ hS.slow B (W r)
      (hn.trans (Finset.mem_Icc.1 hr).1) (le_trans ?_ hR)
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    exact_mod_cast Nat.add_le_add_left (Finset.single_le_sum (f := fun r => excess (W r))
      (fun _ _ => Nat.zero_le _) hr) R
  refine (h1.add h2).congr ?_
  filter_upwards [eventually_unit, hS.slow.smooth, hS.slow.near hF.1 B, hS.eq] with z hz hs hnr heq
  rw [hexp (G z) hs (fun p hp => B.Q_subset (hnr _ (B.mem hp))) z hz.1, heq]
  funext p
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  set S := ∑ r ∈ Finset.Icc n (2 * n), z ^ r • d.toTen ((W r).ext (G z) (d.phase z))
  change d.sq (fun p => a p ^ 2) p v w + (gam F p v w - pw (2 * D) z * (gam F p v w + T z p v w)) +
    S p v w - (gam F p v w + d.sq (fun p => a p ^ 2) p v w) =
      -pw (2 * D) z * (gam F p v w + T z p v w) + S p v w
  ring

end RealizationCq

open RealizationCq in
/-- **Realization of velocity loops with convergence in `C^q` on the exterior**, for every `q ≥ 2`, from the
small increment, the finite periodic expansion and the exact correction in a prescribed norm. -/
theorem realizationAt (hI : SmallIncrement.{u}) (hP : PeriodicExpansion.{u}) (hC : ExactCorrection.{u})
    {q : ℕ} (hq : 2 ≤ q) : RealizationAt.{u} q := by
  intro M _ _ _ _ _ _ F d a V hF hnz ha hpos hzero
  obtain ⟨hhs, hhp⟩ := target_metric (d := d) hF ha hzero
  -- the orders `R`, `L` of the correction, and the length `n` of the expansion
  obtain ⟨R, L, hX⟩ := hC q hq M _ hhs hhp
  set n := L + R + 3 with hn
  obtain ⟨U, A, W, hA, hfirst, hexp⟩ := hP M F d a V hF hnz ha hpos hzero n (by omega)
  obtain ⟨B⟩ := exists_box hF.1 V.isOpen_N V.jet_mem
  -- the scale `z^σ`
  obtain ⟨σ₀, hσ₀, hslow⟩ := exists_slow (Q := max q 3) hI hF hnz V.isOpen_N V.N_subset V.jet_mem B hA
    (n - 1) (hq.trans (le_max_left _ _)) (L + 2)
  set S := total U n + (∑ r ∈ Finset.Icc n (2 * n), excess (W r)) + R + 4 with hSdef
  have hSpos : (0 : ℝ) < S := by
    have : 0 < S := by omega
    exact_mod_cast this
  set σ := min σ₀ (1 / (2 * S)) with hσdef
  have hσ : 0 < σ := lt_min hσ₀ (by positivity)
  have hσS : σ * S < 1 := by
    have h1 : σ * S ≤ 1 / (2 * S) * S := mul_le_mul_of_nonneg_right (min_le_right _ _) hSpos.le
    have h2 : 1 / (2 * S) * S = (1 : ℝ) / 2 := by field_simp
    linarith
  have hσk : ∀ k ≤ S, σ * (k : ℝ) < 1 := fun k hk =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hσ.le).trans_lt hσS
  have hσ1 : σ ≤ 1 := by
    have h1 := hσk 1 (by omega)
    rw [Nat.cast_one, mul_one] at h1
    exact h1.le
  -- the slow family and the fast map
  obtain ⟨D, hD, μ, G, T, hSt⟩ := hslow σ hσ (min_le_left _ _)
  have hData : FastData V U n σ G :=
    { smoothF := hF.1
      one_le := by omega
      pos := hσ
      slow := hSt.slow
      conv := fun φ hφ K hK hKc k hk => hSt.conv φ hφ K hK hKc k (hk.trans (le_max_right _ _))
      first := hfirst
      small := hσk _ (by omega) }
  set f : ℝ → M → E 4 := fun z => fastMap U n z (G z) with hf
  have hfs : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z) := smooth_fastMap hF.1 V.isOpen_N hσ hSt.slow B
  have hext : TendstoCq q f F d.carrierᶜ := exterior_fastMap hF.1 V.isOpen_N hσ hSt.slow B
    fun φ hφ K hK hKc k hk => hSt.conv φ hφ K hK hKc k (hk.trans (le_max_left _ _))
  have hdef := defect_bound (W := W) (L := L) (R := R) hF hσ B hSt (by omega) hD
    (hσk _ (by omega)).le hexp
  have hten : TenTendsto (fun z => gam (f z)) (gam F + d.sq fun p => a p ^ 2) := by
    refine tenTendsto_of_bound hdef.bound ?_ (.of_forall fun z => ten_add_sub _ _)
    exact (tendsto_pw (a := (L + 1 : ℕ)) (by exact_mod_cast Nat.succ_pos L)).congr
      fun z => pw_natCast (L + 1) z
  have hfi : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z) := eventually_imm hfs hhs hhp hten
  have hsub : d.coord '' d.carrier ⊆ d.coord '' d.closedDisk := image_mono (Oblique.carrier_subset d)
  have hlow : SecondLower f := secondLower_of_asymptotics hF hnz V hfi ((hData.deriv_x B).mono hsub)
    ((hData.deriv_y B).mono hsub) ((hData.deriv_yy B).mono hsub)
    fun φ hφ K hK hKc k hk => hext φ hφ K hK hKc k (hk.trans hq)
  -- the exact correction
  obtain ⟨f', hf', hnear⟩ := hX f hfi
    (bound_fastMap hF.1 V.isOpen_N hσ hSt.slow B (hσk _ (by omega)).le hσ1)
    ((hdef.mono (A := fun _ => 1) le_rfl fun k _ => by
      filter_upwards [eventually_unit] with z hz
      refine ⟨(pow_pos hz.1 _).le, ?_⟩
      rw [one_mul]
      exact pow_le_pow_of_le_one hz.1.le hz.2.le (Nat.le_succ L)).bound) hlow
  exact ⟨f', realizes_of_near hF hnz V hq hfs (hf'.mono fun _ hz => hz.1) (hf'.mono fun _ hz => hz.2)
    hnear (hData.deriv_x B) (hData.deriv_y B) (hData.deriv_yy B) (hData.deriv_xy B) (hData.deriv_xx B)
    hext⟩

/-- The source's statement, with convergence in `C²` on the exterior. -/
theorem velocityLoopRealization (hI : SmallIncrement.{u}) (hP : PeriodicExpansion.{u})
    (hC : ExactCorrection.{u}) : VelocityLoopRealization.{u} := realizationAt hI hP hC le_rfl

end SurfaceEmbedding
