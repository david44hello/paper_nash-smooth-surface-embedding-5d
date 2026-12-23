-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.Asymptotics
public import SurfaceEmbedding.Proofs.RealizationCq.SlowInduction

@[expose] public section

/-!
# The fast map on the whole surface

Off the open disk the fast map has the same derivatives as the slow map, so it converges to `F` in `C^q`
there. Its derivatives of order `k` are `O(z⁻ᵏ)`, and its metric differs from `γ(F) + a² dx²` by `O(z^N)` in
`C^R`.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M} {F : M → E 4}

section Boundary

/-- Every point off the open disk is a limit of points off the closed disk. -/
theorem frequently_off (d : CoordDisk M) {p : M} (hp : p ∉ d.carrier) :
    ∃ᶠ q in 𝓝 p, q ∉ d.closedDisk := by
  by_cases hpc : p ∈ d.closedDisk
  swap
  · intro h
    exact h.self_of_nhds hpc
  obtain ⟨x, hx, rfl⟩ := hpc
  have hxs : x ∉ Metric.ball d.center d.radius := fun h => hp (mem_image_of_mem _ h)
  have hxt : x ∈ d.round.target := d.closedBall_subset hx
  have h1 : x ∈ closure (Metric.closedBall d.center d.radius)ᶜ := by
    rw [closure_compl, interior_closedBall _ d.radius_pos.ne']
    exact hxs
  have h2 : ∃ᶠ y in 𝓝 x, y ∉ Metric.closedBall d.center d.radius := mem_closure_iff_frequently.1 h1
  have h3 := (h2.and_eventually (d.round.open_target.mem_nhds hxt)).mono
    (q := fun y => d.round.symm y ∉ d.closedDisk) fun y hy => by
      rintro ⟨z, hz, hzy⟩
      exact hy.1 (d.round.symm.injOn (d.closedBall_subset hz) hy.2 hzy ▸ hz)
  exact (d.round.continuousAt_symm hxt).frequently h3

/-- A smooth function that vanishes off the closed disk has vanishing derivatives off the open disk. -/
theorem deriv_eq_zero_off [T2Space M] {n : ℕ} {f : M → E n} (hf : Smooth f)
    (h0 : ∀ p ∉ d.closedDisk, f p = 0) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target)
    (hxd : φ.symm x ∉ d.carrier) (k : ℕ) : iteratedFDeriv ℝ k (fun y => f (φ.symm y)) x = 0 := by
  have hc : ContinuousAt (iteratedFDeriv ℝ k fun y => f (φ.symm y)) x :=
    continuousAt_iteratedFDeriv (contDiffAt_read hf hφ hx) k
  have h1 : ∃ᶠ y in 𝓝 x, y ∈ φ.target ∧ φ.symm y ∉ d.closedDisk := by
    have hxs := φ.map_target hx
    have h2 := (frequently_off d hxd).and_eventually (φ.open_source.mem_nhds hxs)
    have h3 : ContinuousAt φ (φ.symm x) := φ.continuousAt hxs
    rw [ContinuousAt, φ.right_inv hx] at h3
    refine h3.frequently (h2.mono fun q hq => ?_)
    exact ⟨φ.map_source hq.2, by rw [φ.left_inv hq.2]; exact hq.1⟩
  have h4 : ∃ᶠ y in 𝓝 x, iteratedFDeriv ℝ k (fun y => f (φ.symm y)) y = 0 := by
    refine h1.mono fun y hy => ?_
    have h5 : (fun y => f (φ.symm y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(φ.continuousAt_symm hy.1).eventually
        ((Oblique.isCompact_closedDisk d).isClosed.isOpen_compl.mem_nhds hy.2)] with w hw using h0 _ hw
    rw [(h5.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  by_contra hne
  exact h4 (hc.eventually_ne hne)

end Boundary

section Weights

/-- The weights of a function with the fast phase. -/
noncomputable def fw (σ : ℝ) (T k : ℕ) (z : ℝ) : ℝ := sw (pw σ) T k z * z⁻¹ ^ k

theorem fw_eq (σ : ℝ) (T k : ℕ) {z : ℝ} (hz : 0 < z) : fw σ T k z = pw (-(σ * (k + T : ℕ)) - k) z := by
  rw [fw, sw, pw_pow _ _ hz, pw_sub _ _ hz, pw_neg _ hz, pw_natCast, inv_pow, div_eq_mul_inv]

theorem mono_fw {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) : Mono (fw σ T) := by
  filter_upwards [eventually_unit] with z hz
  refine ⟨fun k => by rw [fw_eq _ _ _ hz.1]; exact (pw_pos _ hz.1).le, fun i j hij => ?_⟩
  rw [fw_eq _ _ _ hz.1, fw_eq _ _ _ hz.1]
  refine pw_le ?_ hz.1 hz.2.le
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
  push_cast
  nlinarith

theorem norm_withPhase_le {z : ℝ} (hz : 0 < z ∧ z < 1) : ‖withPhase z‖ ≤ 2 * z⁻¹ := by
  have h1 : 1 ≤ z⁻¹ := (one_le_inv₀ hz.1).2 hz.2.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [withPhase_apply, Prod.norm_mk]
  have h2 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg x]
  · rw [norm_div, Real.norm_of_nonneg hz.1.le, div_eq_inv_mul]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hz.1.le)
    nlinarith [norm_nonneg x]

/-- The substitution of the fast phase. -/
theorem fam_phase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : ℝ} (hσ : 0 ≤ σ) {T : ℕ}
    {K : Set (E 2)} {g : ℝ → E 2 × ℝ → X} (h : Fam ⊤ (sw (pw σ) T) (K ×ˢ (univ : Set ℝ)) g) :
    Fam ⊤ (fw σ T) K fun z x => g z (x, x 0 / z) := by
  have h1 := h.comp (S := K) (ψ := fun z => withPhase z) (r := fun z => z⁻¹) (mono_sw (scale_pw hσ) T)
    (eventually_unit.mono fun _ hz => inv_nonneg.2 hz.1.le)
    (.of_forall fun z x hx => ⟨(withPhase z).contDiff.contDiffAt, by
      rw [withPhase_apply]; exact ⟨hx, mem_univ _⟩⟩)
    fun i hi _ => ⟨2, eventually_unit.mono fun z hz x _ => by
      refine ((norm_iteratedFDeriv_clm_le (withPhase z) hi x).trans (norm_withPhase_le hz)).trans ?_
      have h2 : 1 ≤ z⁻¹ := (one_le_inv₀ hz.1).2 hz.2.le
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ h2 (by omega)) (by norm_num)⟩
  simp only [withPhase_apply] at h1
  exact h1

end Weights

section Fast

variable {N : Set PosJet} {U : ℕ → JetOp d N (E 4)} {n : ℕ} {σ : ℝ} {G : ℝ → M → E 4}

/-- The fast part of the map in the coordinates of the disk. -/
noncomputable def fastPart (U : ℕ → JetOp d N (E 4)) (n : ℕ) (G : ℝ → M → E 4) (z : ℝ) (x : E 2) : E 4 :=
  ∑ j ∈ Finset.Icc 1 n, z ^ j • corr U G j z (x, x 0 / z)

theorem fastMap_eq (z : ℝ) : fastMap U n z (G z) = fun p => G z p + cut d (fastPart U n G z) p := by
  funext p
  rw [fastMap]
  congr 1
  by_cases hp : p ∈ d.closedDisk
  · simp only [ext_phase, cut, ite_eq_left hp]
    rfl
  · simp [ext_phase, cut, hp]

variable (hF : Smooth F) (hN : IsOpen N) (hσ : 0 < σ) (hG : SlowFam F (pw σ) G) (B : Box d N F)

include hF hN hσ hG B

theorem fam_corr {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    Fam ⊤ (sw (pw σ) (total U n)) (B.K ×ˢ (univ : Set ℝ)) (corr U G j) :=
  (hG.eval hF hN B (scale_pw hσ.le) (U j)).sw_mono (scale_pw hσ.le)
    (Finset.single_le_sum (f := fun j => excess (U j)) (fun _ _ => Nat.zero_le _) hj)

theorem fam_fastPart : Fam ⊤ (fw σ (total U n)) B.K (fastPart U n G) := by
  have hb := mono_fw hσ.le (total U n)
  refine Fam.sum (hb.mono fun _ hz => hz.1) fun j hj => ?_
  refine ((fam_phase hσ.le (fam_corr hF hN hσ hG B hj)).smul fun z => z ^ j).mono (A := fun _ => 1)
    le_rfl subset_rfl fun k _ => ?_
  filter_upwards [hb, eventually_unit] with z h1 hz
  refine ⟨mul_nonneg (abs_nonneg _) (h1.1 k), mul_le_mul_of_nonneg_right ?_ (h1.1 k)⟩
  exact (abs_pow_le hz (Finset.mem_Icc.1 hj).1).trans hz.2.le

omit hN hσ in
theorem fastPart_zero : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier →
    fastPart U n G z x = 0 := by
  filter_upwards [hG.near hF B] with z hz x hx hxd
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [corr, eval_eq_zero _ (B.Q_subset (hz x hx)) hxd, smul_zero]

variable [T2Space M]

theorem smooth_fastCut : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (cut d (fastPart U n G z) : M → E 4) := by
  filter_upwards [(fam_fastPart (U := U) (n := n) hF hN hσ hG B).smooth,
    fastPart_zero (U := U) (n := n) hF hG B] with z h1 h2 using smooth_cut B h1 h2

theorem smooth_fastMap : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (fastMap U n z (G z)) := by
  filter_upwards [hG.smooth, smooth_fastCut (U := U) (n := n) hF hN hσ hG B] with z h1 h2
  rw [fastMap_eq]
  exact h1.add h2

/-- **Convergence in `C^q` off the open disk.** -/
theorem exterior_fastMap {q : ℕ} (hc : TendstoCq q G F univ) :
    TendstoCq q (fun z => fastMap U n z (G z)) F d.carrierᶜ := by
  intro φ hφ K hK hKc k hk
  refine ((hc φ hφ K hK hKc k hk).mono (inter_subset_inter_right K (subset_univ _))).congr ?_
  filter_upwards [hG.smooth, smooth_fastCut (U := U) (n := n) hF hN hσ hG B] with z h1 h2 x hx
  have h3 : (fun y => fastMap U n z (G z) (φ.symm y) - F (φ.symm y)) =
      fun y => (G z (φ.symm y) - F (φ.symm y)) + cut d (fastPart U n G z) (φ.symm y) := by
    funext y
    rw [fastMap_eq]
    exact add_sub_right_comm _ _ _
  have h4 : ContDiffAt ℝ ∞ (fun y => G z (φ.symm y) - F (φ.symm y)) x :=
    (contDiffAt_read h1 hφ (hK hx.1)).sub (contDiffAt_read hF hφ (hK hx.1))
  have h5 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) (h4.of_le (by exact_mod_cast le_top))
    ((contDiffAt_read h2 hφ (hK hx.1)).of_le (by exact_mod_cast le_top))
  have h6 := deriv_eq_zero_off (d := d) h2 (fun p hp => ite_eq_right hp) hφ (hK hx.1) hx.2 k
  simp only [h3]
  rw [h6, add_zero] at h5
  exact h5.symm

/-- **The derivatives of the fast map** of order `k ≤ m` are `O(z⁻ᵏ)`. -/
theorem bound_fastMap {m : ℕ} (hm : σ * (m + total U n : ℕ) ≤ 1) (hσ1 : σ ≤ 1) :
    MapBound m (wt id fun _ => 1) fun z => fastMap U n z (G z) := by
  have hb := mono_fw hσ.le (total U n)
  have h1 : MFam (m : ℕ∞) (wt id fun _ => 1) G := by
    refine (mfam_of_bound hG.smooth hG.bound).mono (A := fun _ => 1) le_top fun k _ => ?_
    filter_upwards [eventually_unit] with z hz
    have h2 := pw_pos σ hz.1
    rw [jetWt, wt, one_mul]
    refine ⟨div_nonneg zero_le_one (pow_nonneg h2.le _), ?_⟩
    refine one_div_le_one_div_of_le (pow_pos hz.1 k) ?_
    have h3 : z ≤ pw σ z := by
      have := pw_le hσ1 hz.1 hz.2.le
      rwa [pw_one] at this
    calc z ^ k ≤ z ^ (k - 2) := pow_le_pow_of_le_one hz.1.le hz.2.le (Nat.sub_le _ _)
      _ ≤ pw σ z ^ (k - 2) := pow_le_pow_left₀ hz.1.le h3 _
  have h4 : ∀ j ∈ Finset.Icc 1 n, Fam (m : ℕ∞) (wt id fun _ => 1) B.K
      fun z x => z ^ j • corr U G j z (x, x 0 / z) := by
    intro j hj
    refine ((fam_phase hσ.le (fam_corr hF hN hσ hG B hj)).smul fun z => z ^ j).mono (A := fun _ => 1)
      le_top subset_rfl fun k hk => ?_
    have hk' : k ≤ m := by exact_mod_cast hk
    filter_upwards [hb, eventually_unit] with z h1 hz
    refine ⟨mul_nonneg (abs_nonneg _) (h1.1 k), ?_⟩
    refine (mul_le_mul_of_nonneg_right (abs_pow_le hz (Finset.mem_Icc.1 hj).1) (h1.1 k)).trans ?_
    have h5 : wt id (fun _ => (1 : ℝ)) k z = pw (-k) z := by
      rw [wt, pw_neg _ hz.1, pw_natCast, one_div]
      rfl
    have h6 : z * fw σ (total U n) k z = pw (1 + (-(σ * (k + total U n : ℕ)) - k)) z := by
      rw [fw_eq _ _ _ hz.1, pw_add _ _ hz.1, pw_one]
      rfl
    rw [one_mul, h5, h6]
    refine pw_le ?_ hz.1 hz.2.le
    have h7 : σ * ((k + total U n : ℕ) : ℝ) ≤ σ * ((m + total U n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hk' _) hσ.le
    linarith
  have hw : Mono (wt id fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_unit] with z hz
    refine ⟨fun k => div_nonneg zero_le_one (pow_nonneg hz.1.le k), fun i j hij => ?_⟩
    exact one_div_le_one_div_of_le (pow_pos hz.1 j) (pow_le_pow_of_le_one hz.1.le hz.2.le hij)
  have h5 : MFam (m : ℕ∞) (wt id fun _ => 1) fun z => (cut d (fastPart U n G z) : M → E 4) :=
    mfam_cut B hw (Fam.sum (hw.mono fun _ hz => hz.1) h4) (fastPart_zero hF hG B)
  simp only [fastMap_eq]
  exact (h1.add h5).bound

/-- **A remainder of the metric** with a factor `z^r` is `O(z^L)` in `C^R` if `r ≥ L + R + 1`. -/
theorem bound_remainder [IsManifold (𝓡 2) ∞ M] (A : JetOp d N (Fin 2 → Fin 2 → ℝ)) {R L r : ℕ}
    (hr : L + R + 1 ≤ r) (hR : σ * (R + excess A : ℕ) ≤ 1) :
    TFam R (fun _ z => z ^ L) fun z => z ^ r • d.toTen (A.ext (G z) (d.phase z)) := by
  simp only [ext_phase]
  have hb := mono_fw hσ.le (excess A)
  have h1 : Fam ⊤ (fw σ (excess A)) B.K fun z x => A.eval (d.read (G z)) x (x 0 / z) :=
    fam_phase (g := fun z (w : E 2 × ℝ) => A.eval (d.read (G z)) w.1 w.2) hσ.le
      (hG.eval hF hN B (scale_pw hσ.le) A)
  have h2 := tfam_cut B hb h1 ((hG.vanish hF B A).mono fun z hz x hx hxd => hz x hx hxd _)
  refine (h2.smul fun z => z ^ r).mono (A := fun _ => 1) le_top fun k hk => ?_
  have hk' : k ≤ R := by exact_mod_cast hk
  filter_upwards [hb, eventually_unit] with z h3 hz
  refine ⟨mul_nonneg (abs_nonneg _) (h3.1 k), ?_⟩
  rw [abs_of_pos (pow_pos hz.1 r), one_mul, fw_eq _ _ _ hz.1, ← pw_natCast, ← pw_natCast,
    ← pw_add _ _ hz.1]
  refine pw_le ?_ hz.1 hz.2.le
  have h7 : σ * ((k + excess A : ℕ) : ℝ) ≤ σ * ((R + excess A : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hk' _) hσ.le
  have h8 : (L : ℝ) + R + 1 ≤ r := by exact_mod_cast hr
  have h9 : (k : ℝ) ≤ R := by exact_mod_cast hk'
  linarith

end Fast

/-- The mean error of the last stage is `O(z^L)` in `C^R`. -/
theorem bound_mean [IsManifold (𝓡 2) ∞ M] {σ D μ : ℝ} {T : ℝ → Ten M} (hF : Smooth F) (hσ : 0 ≤ σ)
    (hT : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (T z)) (hμ : 0 < μ) (h : TenBound ⊤ (wt (pw σ) (pw μ)) T)
    {R L : ℕ} (hR : σ * R ≤ 1) (hD : (L + 1 : ℝ) ≤ 2 * D) :
    TFam R (fun _ z => z ^ L) fun z => (-pw (2 * D) z) • (gam F + T z) := by
  have hs := scale_pw hσ
  have h1 : TFam ⊤ (wt (pw σ) fun _ => 1) fun z => gam F + T z := by
    refine ((tfam_fixed (isSmoothSym_gam hF)).mono (A := fun _ => 1) le_rfl fun k _ => ?_).add
      ((tfam_of_bound hT h).mono (A := fun _ => 1) le_rfl fun k _ => ?_)
    · filter_upwards [hs] with z hz
      rw [one, wt, one_mul]
      exact ⟨zero_le_one, (one_le_div (pow_pos hz.1 _)).2 (pow_le_one₀ hz.1.le hz.2)⟩
    · refine wt_le hs (.of_forall fun _ => le_rfl) ?_ k
      filter_upwards [scale_pw hμ.le] with z hz
      exact ⟨hz.1.le, by rw [one_mul]; exact hz.2⟩
  refine (h1.smul fun z => -pw (2 * D) z).mono (A := fun _ => 1) le_top fun k hk => ?_
  have hk' : k ≤ R := by exact_mod_cast hk
  filter_upwards [eventually_unit] with z hz
  have h2 := pw_pos (2 * D) hz.1
  rw [abs_neg, abs_of_pos h2, wt, one_mul, mul_one_div, pw_pow _ _ hz.1, ← pw_sub _ _ hz.1,
    ← pw_natCast]
  refine ⟨(pw_pos _ hz.1).le, pw_le ?_ hz.1 hz.2.le⟩
  have h3 : σ * (k : ℝ) ≤ σ * R := mul_le_mul_of_nonneg_left (by exact_mod_cast hk') hσ
  linarith

end SurfaceEmbedding.RealizationCq
