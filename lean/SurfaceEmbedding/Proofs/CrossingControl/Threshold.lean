-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Exterior
public import SurfaceEmbedding.Proofs.CrossingControl.Interior

@[expose] public section

/-!
# The turn threshold and the conditions on the open disk

The threshold depends on a bound for the curvature term of the new metric, on bounds for the coordinates
of the fields `Y_i` along the later circles and on the bound for the normal data. It does not depend on the
loop. Above the threshold the later circles satisfy the boundary conditions in the open disk for small
`z`, up to the choice of the normal at the crossings.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {N : ℕ} {F n : M → E 4}
  {d : Fin (N + 1) → CoordDisk M} {P : Set M} {a : M → ℝ}

theorem circle_subset (d : CoordDisk M) : d.circle ⊆ d.closedDisk :=
  image_mono Metric.sphere_subset_closedBall

theorem isCompact_circle (d : CoordDisk M) : IsCompact d.circle :=
  (isCompact_sphere d.center d.radius).image_of_continuousOn
    (d.round.continuousOn_symm.mono (Metric.sphere_subset_closedBall.trans d.closedBall_subset))

theorem circle_source (d : CoordDisk M) {p : M} (hp : p ∈ d.circle) : p ∈ d.coord.source :=
  d.image_subset (circle_subset d hp)

omit [ChartedSpace (E 2) M] in
/-- A finite family of continuous functions on compact sets is bounded. -/
theorem exists_family_bound {ι : Type*} [Finite ι] {K : ι → Set M} {g : ι → M → ℝ}
    (hK : ∀ i, IsCompact (K i)) (hg : ∀ i, ContinuousOn (g i) (K i)) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ p ∈ K i, |g i p| ≤ C := by
  cases nonempty_fintype ι
  choose B hB using fun i => (hK i).exists_bound_of_continuousOn (hg i)
  refine ⟨∑ i, |B i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i p hp => ?_⟩
  exact ((hB i p hp).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- Bounds for the fixed data on the closed first disk. -/
structure DiskBounds (F : M → E 4) (d : Fin (N + 1) → CoordDisk M) (a : M → ℝ) (K₀ B m : ℝ) :
    Prop where
  K_nonneg : 0 ≤ K₀
  B_nonneg : 0 ≤ B
  m_pos : 0 < m
  curv : ∀ p ∈ (d 0).closedDisk, |(d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p)| ≤ K₀
  coef_le : ∀ i : Fin N, ∀ p ∈ (d i.succ).circle ∩ (d 0).closedDisk, ∀ j,
    |coef (d 0) (d i.succ) p j| ≤ B
  le_coef : ∀ i j : Fin N, i ≠ j → ∀ p ∈ (d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk,
    m ≤ |coef (d 0) (d i.succ) p 0|

variable [IsManifold (𝓡 2) ∞ M]

theorem continuousOn_coef (d d' : CoordDisk M) (j : Fin 2) :
    ContinuousOn (fun p => coef d d' p j) (d.coord.source ∩ d'.coord.source) := fun _ hp =>
  ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp
    (continuousAt_coef hp.1 hp.2)).continuousWithinAt

omit [IsManifold (𝓡 2) ∞ M] in
theorem crossing_coef_ne (h : PrimitiveData F n d P a) {i j : Fin N} (hij : i ≠ j) {p : M}
    (hp : p ∈ (d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk) :
    coef (d 0) (d i.succ) p 0 ≠ 0 :=
  h.position.crossing 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_pos j)
    (fun h => hij (Fin.succ_injective _ h)) p hp

theorem exists_diskBounds [T2Space M] (h : PrimitiveData F n d P a) :
    ∃ K₀ B m, DiskBounds F d a K₀ B m := by
  have hc := (d 0).isCompact_closedDisk
  have h1 : ContinuousOn (fun p => (d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p))
      (d 0).closedDisk :=
    (continuousOn_curvDet h.imm h.smooth h.zero).comp ((d 0).coord.continuousOn.mono (d 0).image_subset)
      fun p hp => (d 0).coord.map_source ((d 0).image_subset hp)
  obtain ⟨K₀, hK₀, hK⟩ := exists_family_bound (ι := Unit) (fun _ => hc) (fun _ => h1)
  obtain ⟨B, hB₀, hB⟩ := exists_family_bound (ι := Fin N × Fin 2)
    (K := fun i => (d i.1.succ).circle ∩ (d 0).closedDisk)
    (g := fun i p => coef (d 0) (d i.1.succ) p i.2)
    (fun i => (isCompact_circle _).inter hc)
    (fun i => (continuousOn_coef (d 0) (d i.1.succ) i.2).mono fun p hp =>
      ⟨(d 0).image_subset hp.2, circle_source _ hp.1⟩)
  obtain ⟨C, hC₀, hC⟩ := exists_family_bound (ι := {i : Fin N × Fin N // i.1 ≠ i.2})
    (K := fun i => (d i.1.1.succ).circle ∩ (d i.1.2.succ).circle ∩ (d 0).closedDisk)
    (g := fun i p => (coef (d 0) (d i.1.1.succ) p 0)⁻¹)
    (fun i => ((isCompact_circle _).inter (isCompact_circle _)).inter hc)
    (fun i => ((continuousOn_coef (d 0) (d i.1.1.succ) 0).mono fun _ hp =>
      ⟨(d 0).image_subset hp.2, circle_source _ hp.1.1⟩).inv₀ fun p hp => crossing_coef_ne h i.2 hp)
  refine ⟨K₀, B, (C + 1)⁻¹, hK₀, hB₀, by positivity, fun p hp => hK () p hp,
    fun i p hp j => hB (i, j) p hp, fun i j hij p hp => ?_⟩
  have h2 := hC ⟨(i, j), hij⟩ p hp
  have h3 := abs_pos.2 (crossing_coef_ne h hij hp)
  rw [abs_inv] at h2
  rw [inv_le_comm₀ (by positivity) h3]
  linarith

/-- The threshold for the cross term at the turns. -/
noncomputable def threshold (c₀ K₀ B m : ℝ) : ℝ :=
  K₀ + 2 * c₀ * B ^ 3 / m ^ 3 * (1 + (2 * c₀ + 1 + K₀)) + 1

section Turn

variable {c₀ K₀ B m : ℝ} {L : VelocityLoop F (d 0) a}

omit [IsManifold (𝓡 2) ∞ M] in
theorem lt_threshold (hc₀ : 0 < c₀) (hb : DiskBounds F d a K₀ B m) :
    K₀ + 1 ≤ threshold c₀ K₀ B m := by
  have h1 := hb.K_nonneg
  have h2 := hb.B_nonneg
  have h3 := hb.m_pos
  have : 0 ≤ 2 * c₀ * B ^ 3 / m ^ 3 * (1 + (2 * c₀ + 1 + K₀)) := by positivity
  rw [threshold]
  linarith

omit [IsManifold (𝓡 2) ∞ M] in
theorem pure_pos (hc₀ : 0 < c₀) {T : ℝ} (hC : LoopControl F d a L c₀ T) {p : M}
    (hp : p ∈ (d 0).closedDisk) (θ : ℝ) : 0 < ‖L.pureVec ((d 0).coord p) θ‖ :=
  (inv_pos.2 hc₀).trans_le (hC.pure_lower p hp θ)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The limit of `⟨B(Y, Y), B(∂_y, ∂_y)⟩` in terms of the normal data. -/
theorem quad_eq {d : CoordDisk M} (L : VelocityLoop F d a) {x : E 2} {θ : ℝ}
    (h : gramDet (L.lead x θ) (pdv 1 (d.read F) x) ≠ 0) (hpos : L.pureVec x θ ≠ 0) (k b c : ℝ) :
    quad (mixedVec L x θ) (L.pureVec x θ) k b c =
      (L.mixedPure x θ * b + ‖L.pureVec x θ‖ * c) ^ 2 + (k + L.mixedCross x θ ^ 2) * b ^ 2 := by
  rw [quad, norm_mixedVec_sq L h hpos, inner_mixedVec L h]
  ring

variable {p : M} {θ : ℝ}

/-- At a turn over a later circle the limit of `⟨B(Y, Y), B(∂_y, ∂_y)⟩` is positive. -/
theorem quad_pos_of_control (hc₀ : 0 < c₀) (hb : DiskBounds F d a K₀ B m)
    (hC : LoopControl F d a L c₀ (threshold c₀ K₀ B m)) {i : Fin N}
    (hp : p ∈ (d i.succ).circle ∩ (d 0).closedDisk)
    (hgr : gramDet (L.lead ((d 0).coord p) θ) (pdv 1 ((d 0).read F) ((d 0).coord p)) ≠ 0)
    (hV : deriv (L.along ((d 0).coord p)) θ = 0) :
    0 < quad (mixedVec L ((d 0).coord p) θ) (L.pureVec ((d 0).coord p) θ)
      ((d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p)) (coef (d 0) (d i.succ) p 0)
      (coef (d 0) (d i.succ) p 1) := by
  have hS := pure_pos hc₀ hC hp.2 θ
  rw [quad_eq L hgr (norm_pos_iff.1 hS)]
  obtain ⟨W, hWo, hW0, hW1, hW2, hW3⟩ := hC.collar
  by_cases hpW : p ∈ W
  · have h1 : 0 < (L.mixedPure ((d 0).coord p) θ * coef (d 0) (d i.succ) p 0 +
        ‖L.pureVec ((d 0).coord p) θ‖ * coef (d 0) (d i.succ) p 1) ^ 2 +
        (d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p) * coef (d 0) (d i.succ) p 0 ^ 2 :=
      hW2 i p ⟨hp, hpW⟩ θ
    nlinarith [mul_nonneg (sq_nonneg (L.mixedCross ((d 0).coord p) θ))
      (sq_nonneg (coef (d 0) (d i.succ) p 0))]
  · have h1 := hW3 i p ⟨hp, hpW⟩ θ hV
    have h2 := lt_threshold hc₀ hb
    have h3 := neg_le_of_abs_le (hb.curv p hp.2)
    have h4 := hb.K_nonneg
    have h5 : 0 < (d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p) +
        L.mixedCross ((d 0).coord p) θ ^ 2 := by nlinarith
    rcases eq_or_ne (coef (d 0) (d i.succ) p 0) 0 with hb0 | hb0
    · have hc := (coef_ne_zero' ((d 0).image_subset hp.2) (circle_source _ hp.1)).resolve_left
        (not_not.2 hb0)
      rw [hb0]
      have := mul_ne_zero hS.ne' hc
      have h6 : 0 < (‖L.pureVec ((d 0).coord p) θ‖ * coef (d 0) (d i.succ) p 1) ^ 2 := by positivity
      simpa using h6
    · have h6 := mul_pos h5 (sq_pos_of_ne_zero hb0)
      have h7 := sq_nonneg (L.mixedPure ((d 0).coord p) θ * coef (d 0) (d i.succ) p 0 +
        ‖L.pureVec ((d 0).coord p) θ‖ * coef (d 0) (d i.succ) p 1)
      linarith

omit [IsManifold (𝓡 2) ∞ M] in
/-- At a turn over a crossing of two later circles the pure vector is long. -/
theorem turn_of_control (hc₀ : 0 < c₀) (hb : DiskBounds F d a K₀ B m)
    (hC : LoopControl F d a L c₀ (threshold c₀ K₀ B m)) {i j : Fin N} (hij : i ≠ j)
    (hp : p ∈ (d i.succ).circle ∩ (d j.succ).circle ∩ (d 0).closedDisk)
    (hgr : gramDet (L.lead ((d 0).coord p) θ) (pdv 1 ((d 0).read F) ((d 0).coord p)) ≠ 0)
    (hV : deriv (L.along ((d 0).coord p)) θ = 0) {b c b' c' k : ℝ}
    (hbe : b = coef (d 0) (d i.succ) p 0) (hce : c = coef (d 0) (d i.succ) p 1)
    (hbe' : b' = coef (d 0) (d j.succ) p 0) (hce' : c' = coef (d 0) (d j.succ) p 1)
    (hke : k = (d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p)) :
    |b * c' - c * b'| * (‖b • mixedVec L ((d 0).coord p) θ + c • L.pureVec ((d 0).coord p) θ‖ +
        |b| * (1 + |k|)) <
      |b'| * (quad (mixedVec L ((d 0).coord p) θ) (L.pureVec ((d 0).coord p) θ) k b c /
        ‖L.pureVec ((d 0).coord p) θ‖) := by
  have hS : 0 < ‖L.pureVec ((d 0).coord p) θ‖ :=
    (inv_pos.2 hc₀).trans_le (hC.pure_lower p hp.2 θ)
  have hpi : p ∈ (d i.succ).circle ∩ (d 0).closedDisk := ⟨hp.1.1, hp.2⟩
  have hpj : p ∈ (d j.succ).circle ∩ (d 0).closedDisk := ⟨hp.1.2, hp.2⟩
  obtain ⟨W, hWo, hW0, hW1, hW2, hW3⟩ := hC.collar
  have hpW : p ∉ W := fun h => Set.disjoint_left.1 (hW1 i j hij) hp h
  have h1 := hW3 i p ⟨hpi, hpW⟩ θ hV
  have h2 := turn_inequality (k := k) (D := L.mixedPure ((d 0).coord p) θ)
    (b := b) (c := c) (b' := b') (c' := c') hb.m_pos hb.B_nonneg hc₀ hb.K_nonneg h1 hS
    (hC.pure_upper p hp.2 θ) (hC.mixed_le p hp.2 θ) (hke ▸ hb.curv p hp.2)
    (hbe ▸ hb.le_coef i j hij p hp) (hbe' ▸ hb.le_coef j i hij.symm p ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (hbe ▸ hb.coef_le i p hpi 0) (hce ▸ hb.coef_le i p hpi 1) (hbe' ▸ hb.coef_le j p hpj 0)
    (hce' ▸ hb.coef_le j p hpj 1)
  have hN : 0 ≤ L.mixedCross ((d 0).coord p) θ := norm_nonneg _
  have h3 : ‖mixedVec L ((d 0).coord p) θ‖ ≤
      |L.mixedPure ((d 0).coord p) θ| + L.mixedCross ((d 0).coord p) θ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_mixedVec_sq L hgr (norm_pos_iff.1 hS), add_sq, sq_abs]
    have : 0 ≤ 2 * |L.mixedPure ((d 0).coord p) θ| * L.mixedCross ((d 0).coord p) θ := by positivity
    linarith
  have h4 : ‖b • mixedVec L ((d 0).coord p) θ + c • L.pureVec ((d 0).coord p) θ‖ ≤
      |b| * (|L.mixedPure ((d 0).coord p) θ| + L.mixedCross ((d 0).coord p) θ) +
        |c| * ‖L.pureVec ((d 0).coord p) θ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have h5 : b ^ 2 * (k + L.mixedCross ((d 0).coord p) θ ^ 2) ≤
      quad (mixedVec L ((d 0).coord p) θ) (L.pureVec ((d 0).coord p) θ) k b c := by
    rw [quad_eq L hgr (norm_pos_iff.1 hS)]
    nlinarith [sq_nonneg (L.mixedPure ((d 0).coord p) θ * b + ‖L.pureVec ((d 0).coord p) θ‖ * c)]
  calc _ ≤ |b * c' - c * b'| * (|b| * (|L.mixedPure ((d 0).coord p) θ| +
        L.mixedCross ((d 0).coord p) θ) + |c| * ‖L.pureVec ((d 0).coord p) θ‖ + |b| * (1 + |k|)) := by
        gcongr
    _ < _ := h2
    _ ≤ _ := by gcongr

end Turn

section Conditions

variable [T2Space M] {c₀ K₀ B m : ℝ} {L : VelocityLoop F (d 0) a} {q : ℕ} {f : ℝ → M → E 4}

/-- The data that are fixed while `z` tends to zero. -/
structure Setup (F n : M → E 4) (d : Fin (N + 1) → CoordDisk M) (P : Set M) (a : M → ℝ)
    (L : VelocityLoop F (d 0) a) (q : ℕ) (f : ℝ → M → E 4) (c₀ K₀ B m : ℝ) : Prop where
  data : PrimitiveData F n d P a
  c_pos : 0 < c₀
  bounds : DiskBounds F d a K₀ B m
  control : LoopControl F d a L c₀ (threshold c₀ K₀ B m)
  two_le : 2 ≤ q
  real : Realizes F (d 0) a L q f

theorem Setup.exists_frameLim (h : Setup F n d P a L q f c₀ K₀ B m) (𝒰 : Ultrafilter (ℝ × M))
    (hle : (𝒰 : Filter (ℝ × M)) ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 (d 0).carrier) :
    ∃ p₀ θ₀, IntLim (d 0) 𝒰 p₀ θ₀ ∧
      gramDet (L.lead ((d 0).coord p₀) θ₀) (pdv 1 ((d 0).read F) ((d 0).coord p₀)) ≠ 0 ∧
      FrameLim 𝒰 Prod.fst (fun s => hessAt (f s.1) (d 0) 0 0 s.2)
        (fun s => hessAt (f s.1) (d 0) 0 1 s.2) (fun s => hessAt (f s.1) (d 0) 1 1 s.2)
        (mixedVec L ((d 0).coord p₀) θ₀) (L.pureVec ((d 0).coord p₀) θ₀)
        (deriv (L.along ((d 0).coord p₀)) θ₀)
        ((d 0).curvDet (plusMetric F (d 0) a) ((d 0).coord p₀)) := by
  obtain ⟨p₀, θ₀, h1⟩ := exists_intLim (d 0) 𝒰 hle
  have hp := pure_pos h.c_pos h.control h1.mem θ₀
  exact ⟨p₀, θ₀, h1, (h1.gramDet_pos h.data.imm h.data.smooth h.data.zero h.real).ne',
    h1.frameLim h.data.imm h.data.smooth h.data.zero h.real (norm_pos_iff.1 hp)⟩

/-- The pure vector of the first disk does not vanish. -/
theorem Setup.eventually_ne (h : Setup F n d P a L q f c₀ K₀ B m) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d 0).carrier, hessAt (f z) (d 0) 1 1 p ≠ 0 := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, θ₀, -, -, h2⟩ := h.exists_frameLim 𝒰 hle
  exact h2.tA.eventually_ne h2.ne

omit [T2Space M] in
/-- The second form on the field of a later circle in the open disk, along a filter. -/
theorem Setup.eventually_form (h : Setup F n d P a L q f c₀ K₀ B m) {l : Filter (ℝ × M)}
    (hle : l ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 (d 0).carrier) :
    ∀ᶠ s in l, ∀ d₁ d₂ : CoordDisk M, secondForm (f s.1) s.2 (d₁.Y s.2) (d₂.Y s.2) =
      form (hessAt (f s.1) (d 0) 0 0 s.2) (hessAt (f s.1) (d 0) 0 1 s.2)
        (hessAt (f s.1) (d 0) 1 1 s.2) (coef (d 0) d₁ s.2 0) (coef (d 0) d₁ s.2 1)
        (coef (d 0) d₂ s.2 0) (coef (d 0) d₂ s.2 1) := by
  filter_upwards [(tendsto_fst_of_le hle).eventually h.real.imm, eventually_mem_of_le hle]
    with s h1 h2 d₁ d₂
  exact secondForm_Y h1 (d 0) d₁ d₂ ((d 0).image_subset ((d 0).carrier_subset h2))

/-- Along the later circles in the open disk the pure vector is not a nonpositive multiple of the pure
vector of the first disk. -/
theorem Setup.not_opposite (h : Setup F n d P a L q f c₀ K₀ B m) (i : Fin N) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d 0).carrier, p ∈ (d i.succ).circle → ¬ ∃ s : ℝ, 0 ≤ s ∧
      secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p) = -(s • hessAt (f z) (d 0) 1 1 p) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, θ₀, h1, hgr, h2⟩ := h.exists_frameLim 𝒰 hle
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hcon' : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ (d i.succ).circle ∧ ∃ t : ℝ, 0 ≤ t ∧
      secondForm (f s.1) s.2 ((d i.succ).Y s.2) ((d i.succ).Y s.2) =
        -(t • hessAt (f s.1) (d 0) 1 1 s.2) := by
    filter_upwards [hcon] with s hs
    by_contra h3
    exact hs fun h4 h5 => h3 ⟨h4, h5⟩
  have hp₀ : p₀ ∈ (d i.succ).circle := (isCompact_circle _).isClosed.mem_of_tendsto h1.lim
    (hcon'.mono fun s hs => hs.1)
  have hs := circle_source _ hp₀
  refine h2.not_opposite (tendsto_coef h1.source hs h1.lim 0) (tendsto_coef h1.source hs h1.lim 1)
    (coef_ne_zero' h1.source hs)
    (fun hV => quad_pos_of_control h.c_pos h.bounds h.control ⟨hp₀, h1.mem⟩ hgr hV) ?_
  filter_upwards [hcon', h.eventually_form hle] with s hs hform
  rw [← hform]
  exact hs.2

/-- At the crossings of later circles in the open disk some vector has positive products with all pure
vectors. -/
theorem Setup.exists_test (h : Setup F n d P a L q f c₀ K₀ B m) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d 0).carrier,
      (∃ i j : Fin N, i ≠ j ∧ p ∈ (d i.succ).circle ∩ (d j.succ).circle) →
      ∃ u : E 4, 0 < inner ℝ u (hessAt (f z) (d 0) 1 1 p) ∧ ∀ i : Fin N, p ∈ (d i.succ).circle →
        0 < inner ℝ u (secondForm (f z) p ((d i.succ).Y p) ((d i.succ).Y p)) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, θ₀, h1, hgr, h2⟩ := h.exists_frameLim 𝒰 hle
  obtain ⟨u, hu1, hu2⟩ := h2.exists_test
  have key : ∀ i j : Fin N, i ≠ j → ∀ᶠ s in (𝒰 : Filter (ℝ × M)),
      s.2 ∈ (d i.succ).circle ∩ (d j.succ).circle →
        0 < inner ℝ (u s) (secondForm (f s.1) s.2 ((d i.succ).Y s.2) ((d i.succ).Y s.2)) := by
    intro i j hij
    by_cases hin : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ (d i.succ).circle ∩ (d j.succ).circle
    · have hp₀ : p₀ ∈ (d i.succ).circle ∩ (d j.succ).circle :=
        ((isCompact_circle _).isClosed.inter (isCompact_circle _).isClosed).mem_of_tendsto h1.lim hin
      have hs := circle_source _ hp₀.1
      filter_upwards [hu2 _ _ _ _ (tendsto_coef h1.source hs h1.lim 0)
        (tendsto_coef h1.source hs h1.lim 1) (crossing_coef_ne h.data hij ⟨hp₀, h1.mem⟩)
        (fun hV => quad_pos_of_control h.c_pos h.bounds h.control ⟨hp₀.1, h1.mem⟩ hgr hV),
        h.eventually_form hle] with s hs hform _
      rw [hform]
      exact hs
    · filter_upwards [Ultrafilter.eventually_not.2 hin] with s hs h3 using absurd h3 hs
  have key' : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), ∀ i j : Fin N, i ≠ j →
      s.2 ∈ (d i.succ).circle ∩ (d j.succ).circle →
        0 < inner ℝ (u s) (secondForm (f s.1) s.2 ((d i.succ).Y s.2) ((d i.succ).Y s.2)) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun s h => absurd hij h
    · exact (key i j hij).mono fun s hs _ => hs
  filter_upwards [hu1, key'] with s hs1 hs2 ⟨i, j, hij, hsi, hsj⟩
  refine ⟨u s, hs1, fun k hk => ?_⟩
  by_cases hki : k = i
  · exact hs2 k j (hki ▸ hij) ⟨hk, hsj⟩
  · exact hs2 k i hki ⟨hk, hsi⟩

/-- At the crossings of later circles in the open disk the crossing test is positive. -/
theorem Setup.crossTest_pos (h : Setup F n d P a L q f c₀ K₀ B m) {i j : Fin N} (hij : i ≠ j) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ p ∈ (d 0).carrier, p ∈ (d i.succ).circle ∩ (d j.succ).circle →
      0 < crossTest (f z) p ((d i.succ).Y p) ((d j.succ).Y p) := by
  refine eventually_forall_of_ultrafilter fun 𝒰 hle => ?_
  obtain ⟨p₀, θ₀, h1, hgr, h2⟩ := h.exists_frameLim 𝒰 hle
  by_cases hin : ∀ᶠ s in (𝒰 : Filter (ℝ × M)), s.2 ∈ (d i.succ).circle ∩ (d j.succ).circle
  · have hp₀ : p₀ ∈ (d i.succ).circle ∩ (d j.succ).circle :=
      ((isCompact_circle _).isClosed.inter (isCompact_circle _).isClosed).mem_of_tendsto h1.lim hin
    have hs := circle_source _ hp₀.1
    have hs' := circle_source _ hp₀.2
    filter_upwards [h2.eventually_crossVal_pos (tendsto_coef h1.source hs h1.lim 0)
      (tendsto_coef h1.source hs h1.lim 1) (tendsto_coef h1.source hs' h1.lim 0)
      (tendsto_coef h1.source hs' h1.lim 1) (crossing_coef_ne h.data hij ⟨hp₀, h1.mem⟩)
      (crossing_coef_ne h.data hij.symm ⟨⟨hp₀.2, hp₀.1⟩, h1.mem⟩)
      (fun hV => turn_of_control h.c_pos h.bounds h.control hij ⟨hp₀, h1.mem⟩ hgr hV rfl rfl rfl rfl rfl),
      h.eventually_form hle] with s hs hform _
    rw [crossTest_eq, hform, hform, hform]
    exact hs
  · filter_upwards [Ultrafilter.eventually_not.2 hin] with s hs h3 using absurd h3 hs

end Conditions

end SurfaceEmbedding.CrossingControl
